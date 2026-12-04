/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import PaperLib.Topology.Dimension.CoveringDimension

import PaperLib.Topology.Dimension.TotallyNormal
import PaperLib.Topology.Dimension.ZeroDimensional

/-!
# Haver's Property C

This module develops the foundational theory of Haver's property $C$ ($C$-spaces) in dimension
theory: inheritance under closed embeddings and homeomorphisms, countable, locally finite, and
$\sigma$-locally finite closed sum theorems on metrizable spaces, Hattori–Yamada's closed
finite-fiber preservation theorem, ultraparacompactness and property $C$ for metrizable
zero-dimensional spaces and their countable unions, and concrete Euclidean witnesses
($\mathbb{R}^n$, $\mathbb{R}$, and $[0, 1]$).

All results are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main definitions

- `HasPropertyC`: Haver's property $C$ — every sequence of open covers of `X` admits a sequence of
  pairwise disjoint open refinements whose total union covers `X`.

## Main results

- `hasPropertyC_def`, `hasPropertyC_iff`, `HasPropertyC.elim_indexed`: definitional and
  indexed-cover characterizations of `HasPropertyC`.
- `hasPropertyC_of_isEmpty`, `hasPropertyC_of_countable`,
  `Topology.IsClosedEmbedding.hasPropertyC`, `IsClosed.hasPropertyC`,
  `Homeomorph.hasPropertyC_iff`, `Homeomorph.hasPropertyC`: elementary classes and permanence under
  closed embeddings, closed subspaces, and homeomorphisms.
- `hasPropertyC_of_countable_isClosed_cover`, `LocallyFinite.hasPropertyC_of_isClosed_cover`,
  `hasPropertyC_of_sigmaLocallyFinite_isClosed_cover`: countable, locally finite, and
  $\sigma$-locally finite closed sum theorems on metrizable spaces.
- `HasPropertyC.of_isClosedMap_finite_fibers`: Hattori–Yamada's preservation theorem under closed
  continuous maps with finite fibers from Hausdorff spaces.
- `hasPropertyC_of_hasCoveringDimLE_zero_of_metrizable`,
  `hasPropertyC_of_countable_iUnion_hasCoveringDimLE_zero`: metrizable zero-dimensional spaces and
  their countable unions have property $C$.
- `hasPropertyC_euclideanSpace`, `hasPropertyC_real`, `hasPropertyC_unitInterval`: concrete
  witnesses for $\mathbb{R}^n$, $\mathbb{R}$, and $[0, 1]$.

## References

- W. E. Haver, *A covering property for metric spaces*, Topology Conference (Virginia Polytechnic
  Institute and State University, 1973), Lecture Notes in Mathematics 375, Springer-Verlag, Berlin,
  1974, pp. 108–113, doi:10.1007/bfb0064016.
- D. F. Addis and J. H. Gresham, *A class of infinite-dimensional spaces. Part I: Dimension theory
  and Alexandrof's problem*, Fundamenta Mathematicae 101 (1978), 195–205,
  doi:10.4064/fm-101-3-195-205.
- Y. Hattori and K. Yamada, *Closed pre-images of $C$-spaces*, Mathematica Japonica 34 (1989),
  555–561.
- R. Engelking, *Theory of Dimensions, Finite and Infinite*, Sigma Series in Pure Mathematics 10,
  Heldermann Verlag, Lemgo, 1995, ISBN 3-88538-010-2.
- A. N. Dranishnikov and J. Dydak, *Extension theory of separable metrizable spaces with
  applications to dimension theory*, Transactions of the American Mathematical Society 353 (2000),
  133–156, doi:10.1090/s0002-9947-00-02536-8.
- V. Gutev and V. Valov, *Continuous selections and $C$-spaces*, Proceedings of the American
  Mathematical Society 130 (2002), 233–242, doi:10.1090/S0002-9939-01-06024-5.

## Tags

Haver's property C, C-space, covering dimension, closed sum theorem, Hattori-Yamada theorem,
zero-dimensional space
-/

public section

open Function Order Set Filter Topology TopologicalSpace

noncomputable section

section CorePropertyC

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

variable (X) in
/-- A topological space $X$ has Haver's property $C$ if for every sequence
$G : \mathbb{N} \to \mathrm{Set}(\mathrm{Set}\,X)$ of open covers of $X$, there exists a sequence
$H : \mathbb{N} \to \mathrm{Set}(\mathrm{Set}\,X)$ of families of pairwise disjoint open subsets
of $X$ such that each $H\,i$ refines $G\,i$ and $\bigcup_{i \in \mathbb{N}} \bigcup_0 H\,i = X$. -/
@[expose] def HasPropertyC : Prop :=
  ∀ G : ℕ → Set (Set X),
    (∀ i, (∀ U ∈ G i, IsOpen U) ∧ ⋃₀ G i = univ) →
    ∃ H : ℕ → Set (Set X),
      (∀ i, (∀ V ∈ H i, IsOpen V) ∧ (H i).Pairwise Disjoint ∧
        ∀ V ∈ H i, ∃ U ∈ G i, V ⊆ U) ∧
      (⋃ i, ⋃₀ H i) = univ

variable (X) in
/-- Definitional characterization of `HasPropertyC`. -/
theorem hasPropertyC_def :
    HasPropertyC X =
      ∀ G : ℕ → Set (Set X),
        (∀ i, (∀ U ∈ G i, IsOpen U) ∧ ⋃₀ G i = univ) →
        ∃ H : ℕ → Set (Set X),
          (∀ i, (∀ V ∈ H i, IsOpen V) ∧ (H i).Pairwise Disjoint ∧
            ∀ V ∈ H i, ∃ U ∈ G i, V ⊆ U) ∧
          (⋃ i, ⋃₀ H i) = univ := rfl

/-- Equivalence characterization of `HasPropertyC`. -/
@[simp, grind =]
theorem hasPropertyC_iff :
    HasPropertyC X ↔
      ∀ G : ℕ → Set (Set X),
        (∀ i, (∀ U ∈ G i, IsOpen U) ∧ ⋃₀ G i = univ) →
        ∃ H : ℕ → Set (Set X),
          (∀ i, (∀ V ∈ H i, IsOpen V) ∧ (H i).Pairwise Disjoint ∧
            ∀ V ∈ H i, ∃ U ∈ G i, V ⊆ U) ∧
          (⋃ i, ⋃₀ H i) = univ := Iff.rfl

/-- Elimination principle for `HasPropertyC` applied to a sequence of indexed open covers
$G : \mathbb{N} \to \iota \to \mathrm{Set}\,X$. -/
theorem HasPropertyC.elim_indexed (hX : HasPropertyC X) {ι : Type*} (G : ℕ → ι → Set X)
    (hG_open : ∀ i a, IsOpen (G i a)) (hG_cov : ∀ i, (⋃ a, G i a) = univ) :
    ∃ H : ℕ → Set (Set X),
      (∀ i, (∀ V ∈ H i, IsOpen V) ∧ (H i).Pairwise Disjoint ∧
        ∀ V ∈ H i, ∃ a : ι, V ⊆ G i a) ∧
      (⋃ i, ⋃₀ H i) = univ := by
  obtain ⟨H, hH, hHcov⟩ := hX (fun i ↦ range (G i)) fun i ↦
    ⟨by rintro _ ⟨a, rfl⟩; exact hG_open i a, by rw [sUnion_range]; exact hG_cov i⟩
  refine ⟨H, fun i ↦ ⟨(hH i).1, (hH i).2.1, fun V hV ↦ ?_⟩, hHcov⟩
  obtain ⟨U, ⟨a, rfl⟩, hVU⟩ := (hH i).2.2 V hV
  exact ⟨a, hVU⟩

universe w in
private lemma hasPropertyC_of_exists_indexed_refinement
    (h : ∀ G : ℕ → Set (Set X),
      (∀ i, (∀ U ∈ G i, IsOpen U) ∧ ⋃₀ G i = univ) →
      ∃ (κ : ℕ → Type w) (V : ∀ i, κ i → Set X),
        (∀ i k, IsOpen (V i k)) ∧
        (∀ i, Pairwise (Disjoint on V i)) ∧
        (∀ i k, ∃ U ∈ G i, V i k ⊆ U) ∧
        (⋃ i, ⋃ k, V i k) = univ) :
    HasPropertyC X := by
  intro G hG
  obtain ⟨κ, V, hVo, hVdisj, hVref, hVcov⟩ := h G hG
  refine ⟨fun i ↦ range (V i), fun i ↦ ⟨?_, ?_, ?_⟩, ?_⟩
  · rintro _ ⟨k, rfl⟩; exact hVo i k
  · rintro _ ⟨k₁, rfl⟩ _ ⟨k₂, rfl⟩ hne
    exact hVdisj i fun hk ↦ hne (congrArg (V i) hk)
  · rintro _ ⟨k, rfl⟩; exact hVref i k
  · simp only [sUnion_range]; exact hVcov

end CorePropertyC

section Permanence

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- Every empty topological space has Haver's property $C$. -/
theorem hasPropertyC_of_isEmpty [IsEmpty X] : HasPropertyC X := by
  intro _ _
  refine ⟨fun _ ↦ ∅, fun _ ↦ ⟨by simp, pairwise_empty _, by simp⟩, ?_⟩
  ext x
  exact IsEmpty.elim ‹IsEmpty X› x

/-- Every countable topological space has Haver's property $C$. -/
theorem hasPropertyC_of_countable [Countable X] : HasPropertyC X := by
  cases isEmpty_or_nonempty X with
  | inl _ => exact hasPropertyC_of_isEmpty
  | inr _ =>
    obtain ⟨e, he⟩ := exists_surjective_nat X
    intro G hG
    choose U hUG heU using fun i : ℕ ↦ by
      have hx : e i ∈ ⋃₀ G i := by rw [(hG i).2]; exact mem_univ _
      exact mem_sUnion.mp hx
    refine ⟨fun i ↦ {U i}, fun i ↦ ⟨?_, pairwise_singleton _ _, ?_⟩, ?_⟩
    · intro V hV; rw [mem_singleton_iff.mp hV]; exact (hG i).1 (U i) (hUG i)
    · intro V hV; rw [mem_singleton_iff.mp hV]; exact ⟨U i, hUG i, Subset.rfl⟩
    · ext x
      simp only [mem_iUnion, sUnion_singleton, mem_univ, iff_true]
      obtain ⟨i, rfl⟩ := he x
      exact ⟨i, heU i⟩

/-- Haver's property $C$ is inherited along closed embeddings. -/
theorem Topology.IsClosedEmbedding.hasPropertyC {f : Y → X} (hf : IsClosedEmbedding f)
    (hX : HasPropertyC X) : HasPropertyC Y := by
  intro G hG
  let G' : ℕ → Set (Set X) := fun i ↦
    {W : Set X | IsOpen W ∧ f ⁻¹' W ∈ G i} ∪ {(range f)ᶜ}
  obtain ⟨H', hH', hH'cov⟩ := hX G' fun i ↦ by
    refine ⟨?_, ?_⟩
    · intro W hW
      rcases hW with ⟨hWo, _⟩ | rfl
      · exact hWo
      · exact hf.isClosed_range.isOpen_compl
    · ext x
      simp only [mem_sUnion, G', mem_union, mem_ofPred_eq, mem_singleton_iff, mem_univ, iff_true]
      by_cases hx : ∃ y, f y = x
      · obtain ⟨y, rfl⟩ := hx
        have hy : y ∈ ⋃₀ G i := by rw [(hG i).2]; exact mem_univ _
        obtain ⟨U, hUG, hyU⟩ := mem_sUnion.mp hy
        obtain ⟨W, hWo, hWU⟩ := hf.isInducing.isOpen_iff.mp ((hG i).1 U hUG)
        have hfyW : f y ∈ W := show y ∈ f ⁻¹' W by rw [hWU]; exact hyU
        exact ⟨W, Or.inl ⟨hWo, hWU ▸ hUG⟩, hfyW⟩
      · exact ⟨(range f)ᶜ, Or.inr rfl, hx⟩
  let H : ℕ → Set (Set Y) := fun i ↦
    (fun W ↦ f ⁻¹' W) '' {W ∈ H' i | (f ⁻¹' W).Nonempty}
  refine ⟨H, fun i ↦ ⟨?_, ?_, ?_⟩, ?_⟩
  · rintro _ ⟨W, ⟨hWH', _⟩, rfl⟩
    exact ((hH' i).1 W hWH').preimage hf.continuous
  · rintro _ ⟨W₁, ⟨hW₁H', _⟩, rfl⟩ _ ⟨W₂, ⟨hW₂H', _⟩, rfl⟩ hne
    have hWne : W₁ ≠ W₂ := fun h ↦ hne (congrArg (fun W ↦ f ⁻¹' W) h)
    exact Disjoint.preimage f ((hH' i).2.1 hW₁H' hW₂H' hWne)
  · rintro _ ⟨W, ⟨hWH', hWne⟩, rfl⟩
    obtain ⟨U', hU'G', hWU'⟩ := (hH' i).2.2 W hWH'
    rcases hU'G' with ⟨_, hU'G⟩ | rfl
    · exact ⟨f ⁻¹' U', hU'G, preimage_mono hWU'⟩
    · exfalso
      obtain ⟨y, hy⟩ := hWne
      exact hWU' hy ⟨y, rfl⟩
  · ext y
    simp only [mem_iUnion, mem_sUnion, H, mem_image, mem_ofPred_eq, mem_univ, iff_true]
    have hfy : f y ∈ ⋃ i, ⋃₀ H' i := by rw [hH'cov]; exact mem_univ _
    obtain ⟨i, hi⟩ := mem_iUnion.mp hfy
    obtain ⟨W, hWH', hfyW⟩ := mem_sUnion.mp hi
    exact ⟨i, f ⁻¹' W, ⟨W, ⟨hWH', ⟨y, hfyW⟩⟩, rfl⟩, hfyW⟩

/-- Closed subspaces of a space with Haver's property $C$ inherit property $C$. -/
theorem IsClosed.hasPropertyC {s : Set X} (hs : IsClosed s) (hX : HasPropertyC X) :
    HasPropertyC s :=
  hs.isClosedEmbedding_subtypeVal.hasPropertyC hX

/-- Haver's property $C$ is invariant under homeomorphisms. -/
theorem Homeomorph.hasPropertyC_iff (e : X ≃ₜ Y) : HasPropertyC X ↔ HasPropertyC Y :=
  ⟨fun h ↦ e.symm.isClosedEmbedding.hasPropertyC h,
   fun h ↦ e.isClosedEmbedding.hasPropertyC h⟩

/-- Transport Haver's property $C$ forward along a homeomorphism. -/
theorem Homeomorph.hasPropertyC (e : X ≃ₜ Y) (hX : HasPropertyC X) : HasPropertyC Y :=
  e.hasPropertyC_iff.mp hX

end Permanence

section ClosedSums

variable {X : Type*} [TopologicalSpace X]

private lemma hasPropertyC_elim_preimage_subtype {Z : Type*} [TopologicalSpace Z]
    {s : Set Z} (hs : HasPropertyC s) {G : ℕ → Set (Set Z)}
    (hG : ∀ i, (∀ U ∈ G i, IsOpen U) ∧ ⋃₀ G i = univ) :
    ∃ H : ℕ → Set (Set s),
      (∀ i, (∀ C ∈ H i, IsOpen C) ∧ (H i).Pairwise Disjoint ∧
        ∀ C ∈ H i, ∃ U ∈ G i, C ⊆ (Subtype.val : s → Z) ⁻¹' U) ∧
      (⋃ i, ⋃₀ H i) = univ := by
  obtain ⟨H, hH, hHcov⟩ := hs (fun i ↦ (fun U ↦ (Subtype.val : s → Z) ⁻¹' U) '' G i) fun i ↦ by
    refine ⟨?_, ?_⟩
    · rintro _ ⟨U, hUG, rfl⟩
      exact ((hG i).1 U hUG).preimage continuous_subtype_val
    · ext z
      simp only [mem_sUnion, mem_image, mem_univ, iff_true]
      have hz : z.1 ∈ ⋃₀ G i := by rw [(hG i).2]; exact mem_univ _
      obtain ⟨U, hUG, hzU⟩ := mem_sUnion.mp hz
      exact ⟨(Subtype.val : s → Z) ⁻¹' U, ⟨U, hUG, rfl⟩, hzU⟩
  refine ⟨H, fun i ↦ ⟨(hH i).1, (hH i).2.1, fun C hCH ↦ ?_⟩, hHcov⟩
  obtain ⟨_, ⟨U, hUG, rfl⟩, hCU⟩ := (hH i).2.2 C hCH
  exact ⟨U, hUG, hCU⟩

private lemma hasPropertyC_preimage_subtype_of_isClosed {Z : Type*} [TopologicalSpace Z]
    {A B C : Set Z} (hA : IsClosed A) (hB : IsClosed B) (hBC : B ⊆ C) (hC : HasPropertyC C) :
    HasPropertyC ((Subtype.val : A → Z) ⁻¹' B) := by
  let φ : ((Subtype.val : A → Z) ⁻¹' B : Set A) → C := fun w ↦ ⟨w.1.1, hBC w.2⟩
  have hφ_ind : IsInducing φ := ⟨by
    simp only [φ, instTopologicalSpaceSubtype, induced_compose]
    rfl⟩
  have hφ_inj : Function.Injective φ := fun a b h ↦
    Subtype.ext (Subtype.ext (Subtype.mk.inj h))
  have hφ_range : range φ = (Subtype.val : C → Z) ⁻¹' (A ∩ B) := by
    ext u
    simp only [mem_range, Subtype.exists, mem_preimage, mem_inter_iff, φ]
    refine ⟨?_, fun ⟨huA, huB⟩ ↦ ⟨u.1, huA, huB, Subtype.ext rfl⟩⟩
    rintro ⟨x, hxA, hxB, hxu⟩
    have hux : u.1 = x := Subtype.mk.inj hxu.symm
    exact hux ▸ ⟨hxA, hxB⟩
  have hφ_closed : IsClosedEmbedding φ := by
    refine ⟨⟨hφ_ind, hφ_inj⟩, ?_⟩
    rw [hφ_range]
    exact (hA.inter hB).preimage continuous_subtype_val
  exact hφ_closed.hasPropertyC hC

private lemma exists_pairwiseDisjoint_isOpen_of_separated_of_metric
    {M : Type*} [PseudoMetricSpace M] {α : Type*} {A U : α → Set M}
    (hAU : ∀ a, A a ⊆ U a) (hUo : ∀ a, IsOpen (U a))
    (hsep : ∀ a, ∀ x ∈ A a, x ∉ closure (⋃ b ≠ a, A b)) :
    ∃ W : α → Set M, (∀ a, IsOpen (W a)) ∧ (∀ a, A a ⊆ W a ∧ W a ⊆ U a) ∧
      Pairwise (Disjoint on W) := by
  let B : α → Set M := fun a ↦ ⋃ b ≠ a, A b
  let W : α → Set M := fun a ↦
    {_x : M | (A a).Nonempty} ∩ U a ∩
      ({_x : M | B a = ∅} ∪ {x : M | Metric.infDist x (A a) < Metric.infDist x (B a)})
  refine ⟨W, fun a ↦ ?_, fun a ↦ ⟨?_, fun _ hx ↦ hx.1.2⟩, fun a b hab ↦ ?_⟩
  · exact (isOpen_const.inter (hUo a)).inter
      (isOpen_const.union (isOpen_lt (Metric.continuous_infDist_pt (A a))
        (Metric.continuous_infDist_pt (B a))))
  · intro x hx
    refine ⟨⟨⟨x, hx⟩, hAU a hx⟩, ?_⟩
    rcases eq_empty_or_nonempty (B a) with hB | hB
    · exact Or.inl hB
    · right
      rw [mem_ofPred_eq, Metric.infDist_zero_of_mem hx]
      obtain ⟨ε, hε, hdist⟩ := Metric.mem_nhds_iff.mp
        ((isClosed_closure.isOpen_compl).mem_nhds (hsep a x hx))
      have hle : ε ≤ Metric.infDist x (B a) := by
        refine (Metric.le_infDist hB).mpr fun y hy ↦ ?_
        by_contra hlt
        push Not at hlt
        have hy_ball : y ∈ Metric.ball x ε := by simpa [dist_comm] using hlt
        exact hdist hy_ball (subset_closure hy)
      exact lt_of_lt_of_le hε hle
  · rw [Function.onFun, Set.disjoint_left]
    intro x hxa hxb
    have hAa : (A a).Nonempty := hxa.1.1
    have hAb : (A b).Nonempty := hxb.1.1
    have hAb_sub : A b ⊆ B a :=
      subset_iUnion_of_subset b (subset_iUnion (fun (_ : b ≠ a) ↦ A b) hab.symm)
    have hAa_sub : A a ⊆ B b :=
      subset_iUnion_of_subset a (subset_iUnion (fun (_ : a ≠ b) ↦ A a) hab)
    have hBa_ne : (B a).Nonempty := hAb.mono hAb_sub
    have hBb_ne : (B b).Nonempty := hAa.mono hAa_sub
    have hlt_a : Metric.infDist x (A a) < Metric.infDist x (B a) :=
      hxa.2.resolve_left hBa_ne.ne_empty
    have hlt_b : Metric.infDist x (A b) < Metric.infDist x (B b) :=
      hxb.2.resolve_left hBb_ne.ne_empty
    have hle_a : Metric.infDist x (B a) ≤ Metric.infDist x (A b) :=
      Metric.infDist_le_infDist_of_subset hAb_sub hAb
    have hle_b : Metric.infDist x (B b) ≤ Metric.infDist x (A a) :=
      Metric.infDist_le_infDist_of_subset hAa_sub hAa
    linarith

private lemma hasPropertyC_of_countable_iUnion_hasPropertyC_of_metric
    {M : Type*} [MetricSpace M] {ι : Type*} [Countable ι] {E : ι → Set M}
    (hE_cov : (⋃ k, E k) = univ) (hE_propC : ∀ k, HasPropertyC (E k)) :
    HasPropertyC M := by
  cases isEmpty_or_nonempty ι with
  | inl _ =>
    have : IsEmpty M := ⟨fun x ↦ by
      have hx : x ∈ (univ : Set M) := mem_univ x
      rw [← hE_cov, mem_iUnion] at hx
      obtain ⟨k, _⟩ := hx
      exact IsEmpty.elim ‹IsEmpty ι› k⟩
    exact hasPropertyC_of_isEmpty
  | inr _ =>
    -- Step 1: Enumerate `ι` by `e : ℕ → ι` and apply property C to each `E (e m)`
    -- along the paired subsequence of covers `j ↦ G (Nat.pair m j)`.
    obtain ⟨e, he⟩ := exists_surjective_nat ι
    refine hasPropertyC_of_exists_indexed_refinement fun G hG ↦ ?_
    choose H' hH' hH'cov using fun m : ℕ ↦
      hasPropertyC_elim_preimage_subtype (hE_propC (e m)) (fun j ↦ hG (Nat.pair m j))
    -- Step 2: Swell the pairwise disjoint relatively open families at `n = Nat.pair m j`
    -- into pairwise disjoint open subsets of `M` refining `G n` via metric separation.
    let κ : ℕ → Type _ := fun n ↦
      {C : Set (E (e (Nat.unpair n).1)) // C ∈ H' (Nat.unpair n).1 (Nat.unpair n).2}
    have hex_n (n : ℕ) :
        ∃ W : κ n → Set M,
          (∀ a, IsOpen (W a)) ∧
          Pairwise (Disjoint on W) ∧
          (∀ a, ∃ U ∈ G n, W a ⊆ U) ∧
          (∀ a : κ n, (Subtype.val : E (e (Nat.unpair n).1) → M) '' a.1 ⊆ W a) := by
      have hpair : Nat.pair (Nat.unpair n).1 (Nat.unpair n).2 = n := Nat.pair_unpair n
      let Z := E (e (Nat.unpair n).1)
      let A : κ n → Set M := fun a ↦ (Subtype.val : Z → M) '' a.1
      choose U₀ hU₀G hU₀sub using fun a : κ n ↦ by
        have h := (hH' (Nat.unpair n).1 (Nat.unpair n).2).2.2 a.1 a.2
        rwa [hpair] at h
      choose O₀ hO₀_open hO₀_pre using fun a : κ n ↦
        isOpen_induced_iff.mp ((hH' (Nat.unpair n).1 (Nat.unpair n).2).1 a.1 a.2)
      let U' : κ n → Set M := fun a ↦ U₀ a ∩ O₀ a
      obtain ⟨W, hWo, hWsub, hWdisj⟩ := exists_pairwiseDisjoint_isOpen_of_separated_of_metric
        (A := A) (U := U')
        (fun a x hx ↦ by
          obtain ⟨z, hz, rfl⟩ := hx
          refine ⟨hU₀sub a hz, ?_⟩
          rw [← hO₀_pre a] at hz
          exact hz)
        (fun a ↦ ((hG n).1 (U₀ a) (hU₀G a)).inter (hO₀_open a))
        (fun a x hx hcl ↦ by
          obtain ⟨z, hz, rfl⟩ := hx
          have hzO : z.1 ∈ O₀ a := by rw [← hO₀_pre a] at hz; exact hz
          obtain ⟨y, hyO, hyB⟩ := mem_closure_iff.mp hcl (O₀ a) (hO₀_open a) hzO
          simp only [mem_iUnion] at hyB
          obtain ⟨b, hba, w, hw, rfl⟩ := hyB
          have hw_a : w ∈ a.1 := by rw [← hO₀_pre a]; exact hyO
          have hdisj := (hH' (Nat.unpair n).1 (Nat.unpair n).2).2.1 a.2 b.2
            (Subtype.coe_ne_coe.mpr hba.symm)
          exact Set.disjoint_left.mp hdisj hw_a hw)
      exact ⟨W, hWo, hWdisj, fun a ↦ ⟨U₀ a, hU₀G a, (hWsub a).2.trans inter_subset_left⟩,
        fun a ↦ (hWsub a).1⟩
    choose W hWo hWdisj hWref hWsup using hex_n
    -- Step 3: Verify that the swelled families cover `M` as `n = Nat.pair m j` varies.
    refine ⟨κ, W, hWo, hWdisj, hWref, ?_⟩
    ext x
    simp only [mem_iUnion, mem_univ, iff_true]
    have hx : x ∈ ⋃ k, E k := by rw [hE_cov]; exact mem_univ x
    obtain ⟨k, hxk⟩ := mem_iUnion.mp hx
    obtain ⟨m, rfl⟩ := he k
    have hz : (⟨x, hxk⟩ : E (e m)) ∈ ⋃ j, ⋃₀ H' m j := by
      rw [hH'cov m]; exact mem_univ _
    obtain ⟨j, hj⟩ := mem_iUnion.mp hz
    obtain ⟨C, hCH', hzC⟩ := mem_sUnion.mp hj
    let n := Nat.pair m j
    have hunp : Nat.unpair n = (m, j) := Nat.unpair_pair m j
    have hstep : ∀ (m' j' : ℕ), Nat.unpair n = (m', j') →
        ∀ C' ∈ H' m' j', ∀ (hxk' : x ∈ E (e m')), (⟨x, hxk'⟩ : E (e m')) ∈ C' →
        ∃ a : κ n, x ∈ (Subtype.val : E (e (Nat.unpair n).1) → M) '' a.1 := by
      rintro m' j' h C' hCH'' hxk' hzC'
      have hm' : (Nat.unpair n).1 = m' := congrArg Prod.fst h
      have hj' : (Nat.unpair n).2 = j' := congrArg Prod.snd h
      subst hm'
      subst hj'
      exact ⟨⟨C', hCH''⟩, ⟨x, hxk'⟩, hzC', rfl⟩
    obtain ⟨a, hxA⟩ := hstep m j hunp C hCH' hxk hzC
    exact ⟨n, a, hWsup n a hxA⟩

/-- **Countable closed sum theorem** for Haver's property $C$ on metrizable spaces: if a
metrizable space $X$ is covered by countably many closed subsets each having property $C$, then $X$
has property $C$. -/
theorem hasPropertyC_of_countable_isClosed_cover [MetrizableSpace X]
    {ι : Type*} [Countable ι] {F : ι → Set X}
    (_hF_closed : ∀ i, IsClosed (F i)) (hF_cov : (⋃ i, F i) = univ)
    (hF_propC : ∀ i, HasPropertyC (F i)) : HasPropertyC X := by
  let : MetricSpace X := TopologicalSpace.metrizableSpaceMetric X
  exact hasPropertyC_of_countable_iUnion_hasPropertyC_of_metric hF_cov hF_propC

private lemma hasPropertyC_of_locallyFinite_pairwiseDisjoint_isClosed_cover
    {Y : Type*} [TopologicalSpace Y] {α : Type*} {F : α → Set Y}
    (hF_lf : LocallyFinite F) (hF_closed : ∀ a, IsClosed (F a))
    (hF_disj : Pairwise (Disjoint on F)) (hF_cov : (⋃ a, F a) = univ)
    (hF_propC : ∀ a, HasPropertyC (F a)) : HasPropertyC Y := by
  have hF_open (a : α) : IsOpen (F a) := by
    have hcompl : (F a)ᶜ = ⋃ b : {b : α // b ≠ a}, F b.1 := by
      ext y
      simp only [mem_compl_iff, mem_iUnion, Subtype.exists, exists_prop]
      refine ⟨fun hya ↦ ?_, fun ⟨b, hba, hyb⟩ hya ↦ Set.disjoint_left.mp (hF_disj hba) hyb hya⟩
      have hy : y ∈ ⋃ b, F b := by rw [hF_cov]; exact mem_univ y
      obtain ⟨b, hyb⟩ := mem_iUnion.mp hy
      exact ⟨b, fun hba ↦ hya (hba ▸ hyb), hyb⟩
    rw [← isClosed_compl_iff, hcompl]
    exact (hF_lf.comp_injective Subtype.val_injective).isClosed_iUnion fun b ↦ hF_closed b.1
  intro G hG
  choose H_a hH_a hH_acov using fun a : α ↦
    hasPropertyC_elim_preimage_subtype (hF_propC a) hG
  let H : ℕ → Set (Set Y) := fun i ↦
    ⋃ a : α, (fun C ↦ (Subtype.val : F a → Y) '' C) '' H_a a i
  refine ⟨H, fun i ↦ ⟨?_, ?_, ?_⟩, ?_⟩
  · intro V hV
    simp only [H, mem_iUnion, mem_image] at hV
    obtain ⟨a, C, hCH, rfl⟩ := hV
    exact (hF_open a).isOpenMap_subtype_val C ((hH_a a i).1 C hCH)
  · intro V₁ hV₁ V₂ hV₂ hne
    simp only [H, mem_iUnion, mem_image] at hV₁ hV₂
    obtain ⟨a₁, C₁, hC₁H, rfl⟩ := hV₁
    obtain ⟨a₂, C₂, hC₂H, rfl⟩ := hV₂
    by_cases ha : a₁ = a₂
    · subst ha
      have hCne : C₁ ≠ C₂ := fun h ↦ hne (congrArg _ h)
      rw [Set.disjoint_left]
      rintro _ ⟨z₁, hz₁, rfl⟩ ⟨z₂, hz₂, heq⟩
      obtain rfl := Subtype.ext heq
      exact Set.disjoint_left.mp ((hH_a a₁ i).2.1 hC₁H hC₂H hCne) hz₁ hz₂
    · exact (hF_disj ha).mono (Subtype.coe_image_subset (F a₁) C₁)
        (Subtype.coe_image_subset (F a₂) C₂)
  · intro V hV
    simp only [H, mem_iUnion, mem_image] at hV
    obtain ⟨a, C, hCH, rfl⟩ := hV
    obtain ⟨U, hUG, hCU⟩ := (hH_a a i).2.2 C hCH
    exact ⟨U, hUG, image_subset_iff.mpr hCU⟩
  · ext y
    simp only [mem_iUnion, mem_sUnion, H, mem_image, mem_univ, iff_true]
    have hy : y ∈ ⋃ a, F a := by rw [hF_cov]; exact mem_univ y
    obtain ⟨a, hya⟩ := mem_iUnion.mp hy
    have hz : (⟨y, hya⟩ : F a) ∈ ⋃ i, ⋃₀ H_a a i := by
      rw [hH_acov a]; exact mem_univ _
    obtain ⟨i, hi⟩ := mem_iUnion.mp hz
    obtain ⟨C, hCH, hzC⟩ := mem_sUnion.mp hi
    exact ⟨i, (Subtype.val : F a → Y) '' C, ⟨a, C, hCH, rfl⟩, ⟨⟨y, hya⟩, hzC, rfl⟩⟩

private lemma locallyFinite_hasPropertyC_of_isClosed_cover_metric
    {M : Type*} [MetricSpace M] {ι : Type*} {F : ι → Set M} (hF_lf : LocallyFinite F)
    (hF_closed : ∀ i, IsClosed (F i)) (hF_cov : (⋃ i, F i) = univ)
    (hF_propC : ∀ i, HasPropertyC (F i)) : HasPropertyC M := by
  classical
  -- Step 1: Show the multiplicity sublevel sets `K n = {x | |{i | x ∈ F i}| ≤ n}` are open.
  let K : ℕ → Set M := fun n ↦ {x : M | {i : ι | x ∈ F i}.ncard ≤ n}
  have hK_open (n : ℕ) : IsOpen (K n) := by
    rw [isOpen_iff_mem_nhds]
    intro x hx
    obtain ⟨U, hU_nhds, hU_fin⟩ := hF_lf x
    let S₀ : Finset ι := hU_fin.toFinset
    let T : Finset ι := S₀.filter (fun i ↦ x ∉ F i)
    have hV_nhds : (U ∩ ⋂ i ∈ T, (F i)ᶜ) ∈ 𝓝 x := by
      refine Filter.inter_mem hU_nhds ((Filter.biInter_finset_mem T).mpr fun i hi ↦ ?_)
      exact (hF_closed i).isOpen_compl.mem_nhds (Finset.mem_filter.mp hi).2
    refine Filter.mem_of_superset hV_nhds fun y hy ↦ ?_
    have hsub : {i : ι | y ∈ F i} ⊆ {i : ι | x ∈ F i} := by
      intro i hyi
      have hiS₀ : i ∈ S₀ := hU_fin.mem_toFinset.mpr ⟨y, ⟨hyi, hy.1⟩⟩
      by_contra hxi
      have hiT : i ∈ T := Finset.mem_filter.mpr ⟨hiS₀, hxi⟩
      exact mem_iInter₂.mp hy.2 i hiT hyi
    exact (Set.ncard_le_ncard hsub (hF_lf.point_finite x)).trans hx
  -- Step 2: Write each open `K (n + 1)` as a countable union of closed sets `A n m`,
  -- yielding closed exact-multiplicity pieces `Y (n, m) = A n m \ K n`.
  choose A hA_closed hA_union using fun n : ℕ ↦ (hK_open (n + 1)).exists_iUnion_isClosed
  let Y : ℕ × ℕ → Set M := fun p ↦ A p.1 p.2 \ K p.1
  have hY_closed (p : ℕ × ℕ) : IsClosed (Y p) :=
    (hA_closed p.1 p.2).sdiff (hK_open p.1)
  have hY_ncard (p : ℕ × ℕ) {x : M} (hx : x ∈ Y p) : {i : ι | x ∈ F i}.ncard = p.1 + 1 := by
    have hxA : x ∈ K (p.1 + 1) := by
      rw [← (hA_union p.1).2.1]
      exact mem_iUnion.mpr ⟨p.2, hx.1⟩
    have hle : {i : ι | x ∈ F i}.ncard ≤ p.1 + 1 := hxA
    have hnot : ¬ ({i : ι | x ∈ F i}.ncard ≤ p.1) := hx.2
    omega
  -- Step 3: Partition each `Y p` into a locally finite pairwise disjoint closed family indexed
  -- by `(p.1 + 1)`-element subsets `S` of `ι`, so each `Y p` has property C.
  have hY_propC (p : ℕ × ℕ) : HasPropertyC (Y p) := by
    let α := {S : Finset ι // S.card = p.1 + 1}
    let P : α → Set (Y p) := fun S ↦
      (Subtype.val : Y p → M) ⁻¹' (⋂ i ∈ S.1, F i)
    refine hasPropertyC_of_locallyFinite_pairwiseDisjoint_isClosed_cover (F := P) ?_ ?_ ?_ ?_ ?_
    · intro z
      obtain ⟨U, hU_nhds, hU_fin⟩ := hF_lf z.1
      refine ⟨(Subtype.val : Y p → M) ⁻¹' U,
        continuous_subtype_val.continuousAt.preimage_mem_nhds hU_nhds, ?_⟩
      let S₀ : Finset ι := hU_fin.toFinset
      have hsub : {S : α | (P S ∩ (Subtype.val : Y p → M) ⁻¹' U).Nonempty} ⊆
          Subtype.val ⁻¹' (S₀.powerset : Set (Finset ι)) := by
        rintro S ⟨w, hwP, hwU⟩
        rw [mem_preimage, Finset.mem_coe, Finset.mem_powerset]
        intro i hiS
        rw [mem_preimage, mem_iInter₂] at hwP
        exact hU_fin.mem_toFinset.mpr ⟨w.1, hwP i hiS, hwU⟩
      exact (S₀.powerset.finite_toSet.preimage Subtype.val_injective.injOn).subset hsub
    · intro S
      exact (isClosed_biInter fun i _ ↦ hF_closed i).preimage continuous_subtype_val
    · intro S₁ S₂ hne
      rw [Function.onFun, Set.disjoint_left]
      intro z hz₁ hz₂
      apply hne
      have hfin := hF_lf.point_finite z.1
      have hsub₁ : (S₁.1 : Set ι) ⊆ {j : ι | z.1 ∈ F j} := fun j hj ↦
        mem_iInter₂.mp hz₁ j hj
      have hsub₂ : (S₂.1 : Set ι) ⊆ {j : ι | z.1 ∈ F j} := fun j hj ↦
        mem_iInter₂.mp hz₂ j hj
      have heq₁ : (S₁.1 : Set ι) = {j : ι | z.1 ∈ F j} :=
        Set.eq_of_subset_of_ncard_le hsub₁
          (by rw [Set.ncard_coe_finset, S₁.2, hY_ncard p z.2]) hfin
      have heq₂ : (S₂.1 : Set ι) = {j : ι | z.1 ∈ F j} :=
        Set.eq_of_subset_of_ncard_le hsub₂
          (by rw [Set.ncard_coe_finset, S₂.2, hY_ncard p z.2]) hfin
      have hset : (S₁.1 : Set ι) = (S₂.1 : Set ι) := heq₁.trans heq₂.symm
      exact Subtype.ext (Finset.coe_inj.mp hset)
    · ext z
      simp only [mem_iUnion, mem_univ, iff_true]
      have hfin := hF_lf.point_finite z.1
      let S : Finset ι := hfin.toFinset
      have hScard : S.card = p.1 + 1 := by
        rw [← Set.ncard_coe_finset, Finite.coe_toFinset]
        exact hY_ncard p z.2
      refine ⟨⟨S, hScard⟩, mem_preimage.mpr (mem_iInter₂.mpr fun i hi ↦ ?_)⟩
      exact (hfin.mem_toFinset.mp hi : z.1 ∈ F i)
    · intro S
      have hSpos : 0 < S.1.card := by omega
      obtain ⟨i₀, hi₀⟩ := Finset.card_pos.mp hSpos
      exact hasPropertyC_preimage_subtype_of_isClosed (hY_closed p)
        (isClosed_biInter fun i _ ↦ hF_closed i) (biInter_subset_of_mem hi₀) (hF_propC i₀)
  -- Step 4: Conclude by the countable union theorem since `⋃ p, Y p = univ`.
  refine hasPropertyC_of_countable_iUnion_hasPropertyC_of_metric (E := Y) ?_ hY_propC
  ext x
  simp only [mem_iUnion, Prod.exists, Y, Set.mem_sdiff, mem_univ, iff_true]
  have hx : x ∈ ⋃ i, F i := by rw [hF_cov]; exact mem_univ x
  obtain ⟨i, hxi⟩ := mem_iUnion.mp hx
  have hfin := hF_lf.point_finite x
  have hpos : 0 < {j : ι | x ∈ F j}.ncard :=
    (Set.ncard_pos hfin).mpr ⟨i, hxi⟩
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
  have hxK : x ∈ K (n + 1) := by simp only [K, mem_ofPred_eq, hn, le_rfl]
  rw [← (hA_union n).2.1] at hxK
  obtain ⟨m, hxm⟩ := mem_iUnion.mp hxK
  refine ⟨n, m, hxm, ?_⟩
  simp only [K, mem_ofPred_eq, hn]
  omega

/-- **Locally finite closed sum theorem** for Haver's property $C$ on metrizable spaces
(Gutev–Valov 2002): if a metrizable space $X$ is covered by a locally finite family of closed
subsets each having property $C$, then $X$ has property $C$. -/
theorem LocallyFinite.hasPropertyC_of_isClosed_cover [MetrizableSpace X]
    {ι : Type*} {F : ι → Set X} (hF_lf : LocallyFinite F)
    (hF_closed : ∀ i, IsClosed (F i)) (hF_cov : (⋃ i, F i) = univ)
    (hF_propC : ∀ i, HasPropertyC (F i)) : HasPropertyC X := by
  let : MetricSpace X := TopologicalSpace.metrizableSpaceMetric X
  exact locallyFinite_hasPropertyC_of_isClosed_cover_metric hF_lf hF_closed hF_cov hF_propC

/-- **$\sigma$-locally finite closed sum theorem** for Haver's property $C$ on metrizable
spaces: if a metrizable space $X$ is covered by countably many locally finite families of closed
subsets each having property $C$, then $X$ has property $C$. -/
theorem hasPropertyC_of_sigmaLocallyFinite_isClosed_cover [MetrizableSpace X]
    {ι : Type*} {F : ℕ → ι → Set X}
    (hF_lf : ∀ n, LocallyFinite (F n)) (hF_closed : ∀ n i, IsClosed (F n i))
    (hF_cov : (⋃ n, ⋃ i, F n i) = univ) (hF_propC : ∀ n i, HasPropertyC (F n i)) :
    HasPropertyC X := by
  let Z : ℕ → Set X := fun n ↦ ⋃ i, F n i
  have hZ_closed (n : ℕ) : IsClosed (Z n) :=
    (hF_lf n).isClosed_iUnion (hF_closed n)
  have hZ_propC (n : ℕ) : HasPropertyC (Z n) := by
    let F' : ι → Set (Z n) := fun i ↦ (Subtype.val : Z n → X) ⁻¹' F n i
    have hF'_lf : LocallyFinite F' := by
      intro z
      obtain ⟨U, hU_nhds, hU_fin⟩ := hF_lf n z.1
      refine ⟨(Subtype.val : Z n → X) ⁻¹' U,
        continuous_subtype_val.continuousAt.preimage_mem_nhds hU_nhds, hU_fin.subset ?_⟩
      rintro i ⟨w, hwF, hwU⟩
      exact ⟨w.1, hwF, hwU⟩
    exact LocallyFinite.hasPropertyC_of_isClosed_cover (F := F') hF'_lf
      (fun i ↦ (hF_closed n i).preimage continuous_subtype_val)
      (by
        ext z
        simp only [F', mem_iUnion, mem_preimage, mem_univ, iff_true]
        exact mem_iUnion.mp z.2)
      (fun i ↦ hasPropertyC_preimage_subtype_of_isClosed (hZ_closed n) (hF_closed n i)
        Subset.rfl (hF_propC n i))
  exact hasPropertyC_of_countable_isClosed_cover hZ_closed hF_cov hZ_propC

end ClosedSums

section HattoriYamada

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

private lemma exists_pairwiseDisjoint_isOpen_of_t2 [T2Space X]
    {m : ℕ} (x : Fin m → X) (hx : Function.Injective x) :
    ∃ W : Fin m → Set X, (∀ i, IsOpen (W i)) ∧ (∀ i, x i ∈ W i) ∧
      Pairwise (Disjoint on W) := by
  induction m with
  | zero => exact ⟨Fin.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0⟩
  | succ m ih =>
    obtain ⟨W', hW'o, hW'mem, hW'disj⟩ :=
      ih (fun j : Fin m ↦ x j.succ) (hx.comp (Fin.succ_injective m))
    choose U V hUo hVo hxU hxV hUVdisj using fun j : Fin m ↦
      t2_separation (hx.ne (Fin.succ_ne_zero j).symm)
    refine ⟨Fin.cases (⋂ j : Fin m, U j) (fun j ↦ W' j ∩ V j),
      Fin.cases (isOpen_iInter_of_finite hUo) (fun j ↦ (hW'o j).inter (hVo j)),
      Fin.cases (mem_iInter.mpr hxU) (fun j ↦ ⟨hW'mem j, hxV j⟩),
      Fin.cases ?_ ?_⟩
    · refine Fin.cases (fun h ↦ (h rfl).elim) fun j _ ↦ ?_
      exact (hUVdisj j).mono (iInter_subset U j) inter_subset_right
    · intro i
      refine Fin.cases (fun _ ↦ ?_) (fun j hij ↦ ?_)
      · exact (hUVdisj i).symm.mono inter_subset_right (iInter_subset U i)
      · have hij' : i ≠ j := fun h ↦ hij (congrArg Fin.succ h)
        exact (hW'disj hij').mono inter_subset_left inter_subset_left

/-- **Hattori–Yamada closed finite-fiber theorem** (Hattori–Yamada 1989): if $f : X \to Y$ is a
closed continuous map with finite fibers from a Hausdorff space $X$ to a space $Y$ with Haver's
property $C$, then $X$ has property $C$. -/
theorem HasPropertyC.of_isClosedMap_finite_fibers [T2Space X] {f : X → Y}
    (hf_cont : Continuous f) (hf_closed : IsClosedMap f)
    (hf_fin : ∀ y : Y, (f ⁻¹' {y}).Finite) (hY : HasPropertyC Y) :
    HasPropertyC X := by
  classical
  refine hasPropertyC_of_exists_indexed_refinement fun G hG ↦ ?_
  -- Step 1: Separate each finite fiber `f ⁻¹' {y}` by pairwise disjoint open sets refining `G n`.
  have hex_fiber (n : ℕ) (y : Y) :
      ∃ W : (f ⁻¹' {y}) → Set X,
        (∀ x, IsOpen (W x)) ∧
        (∀ x, x.1 ∈ W x) ∧
        Pairwise (Disjoint on W) ∧
        (∀ x, ∃ U ∈ G n, W x ⊆ U) := by
    let : Fintype (f ⁻¹' {y}) := (hf_fin y).fintype
    let e : Fin (Fintype.card (f ⁻¹' {y})) ≃ (f ⁻¹' {y}) :=
      (Fintype.equivFin (f ⁻¹' {y})).symm
    obtain ⟨W₀, hW₀o, hW₀mem, hW₀disj⟩ := exists_pairwiseDisjoint_isOpen_of_t2
      (fun i ↦ (e i).1) (Subtype.val_injective.comp e.injective)
    choose U hUG hxU using fun x : f ⁻¹' {y} ↦ by
      have hx : x.1 ∈ ⋃₀ G n := by rw [(hG n).2]; exact mem_univ _
      exact mem_sUnion.mp hx
    refine ⟨fun x ↦ W₀ (e.symm x) ∩ U x,
      fun x ↦ (hW₀o (e.symm x)).inter ((hG n).1 (U x) (hUG x)),
      fun x ↦ ⟨by simpa using hW₀mem (e.symm x), hxU x⟩,
      fun x₁ x₂ hne ↦ ?_,
      fun x ↦ ⟨U x, hUG x, inter_subset_right⟩⟩
    exact (hW₀disj (e.symm.injective.ne hne)).mono inter_subset_left inter_subset_left
  choose W hWo hWmem hWdisj hWref using hex_fiber
  -- Step 2: Build open neighborhoods `O n y` of `y` via closedness of `f` and apply property C
  -- on `Y` to obtain pairwise disjoint open refinements `H_Y`.
  let O : ℕ → Y → Set Y := fun n y ↦ (f '' (⋃ x : f ⁻¹' {y}, W n y x)ᶜ)ᶜ
  have hO_open (n : ℕ) (y : Y) : IsOpen (O n y) :=
    (hf_closed _ (isOpen_iUnion (hWo n y)).isClosed_compl).isOpen_compl
  have hyO (n : ℕ) (y : Y) : y ∈ O n y := by
    simp only [O, mem_compl_iff, mem_image, not_exists, not_and]
    intro z hz hfz
    exact hz (mem_iUnion.mpr
      ⟨⟨z, show z ∈ f ⁻¹' {y} from hfz⟩, hWmem n y ⟨z, show z ∈ f ⁻¹' {y} from hfz⟩⟩)
  obtain ⟨H_Y, hHY, hHYcov⟩ := hY.elim_indexed O hO_open fun n ↦
    eq_univ_of_forall fun y ↦ mem_iUnion.mpr ⟨y, hyO n y⟩
  -- Step 3: Pull back `H_Y` and intersect with fiber neighborhoods to cover `X`.
  choose y_of hy_of using fun n (V : H_Y n) ↦ (hHY n).2.2 V.1 V.2
  let κ : ℕ → Type _ := fun n ↦ Σ V : H_Y n, f ⁻¹' {y_of n V}
  let V_X : ∀ n, κ n → Set X := fun n p ↦ f ⁻¹' p.1.1 ∩ W n (y_of n p.1) p.2
  refine ⟨κ, V_X, fun n p ↦ ?_, fun n p₁ p₂ hne ↦ ?_, fun n p ↦ ?_, ?_⟩
  · exact ((hHY n).1 p.1.1 p.1.2).preimage hf_cont |>.inter (hWo n (y_of n p.1) p.2)
  · by_cases hV : p₁.1 = p₂.1
    · rcases p₁ with ⟨V₁, x₁⟩
      rcases p₂ with ⟨V₂, x₂⟩
      dsimp only at hV
      subst hV
      have hxne : x₁ ≠ x₂ := fun hx ↦ hne (by rw [hx])
      exact (hWdisj n (y_of n V₁) hxne).mono inter_subset_right inter_subset_right
    · have hVne : p₁.1.1 ≠ p₂.1.1 := Subtype.coe_ne_coe.mpr hV
      exact (Disjoint.preimage f ((hHY n).2.1 p₁.1.2 p₂.1.2 hVne)).mono
        inter_subset_left inter_subset_left
  · obtain ⟨U, hUG, hWU⟩ := hWref n (y_of n p.1) p.2
    exact ⟨U, hUG, inter_subset_right.trans hWU⟩
  · ext z
    simp only [mem_iUnion, mem_univ, iff_true]
    have hfz : f z ∈ ⋃ n, ⋃₀ H_Y n := by rw [hHYcov]; exact mem_univ _
    obtain ⟨n, hn⟩ := mem_iUnion.mp hfz
    obtain ⟨V, hVH, hfzV⟩ := mem_sUnion.mp hn
    let V' : H_Y n := ⟨V, hVH⟩
    have hnot_img : f z ∉ f '' (⋃ x : f ⁻¹' {y_of n V'}, W n (y_of n V') x)ᶜ := hy_of n V' hfzV
    have hzW : z ∈ ⋃ x : f ⁻¹' {y_of n V'}, W n (y_of n V') x := by
      by_contra hnot
      exact hnot_img ⟨z, hnot, rfl⟩
    obtain ⟨x, hzx⟩ := mem_iUnion.mp hzW
    exact ⟨n, ⟨V', x⟩, hfzV, hzx⟩

end HattoriYamada

section ZeroDimensionalAndWitnesses

variable {X : Type*} [TopologicalSpace X]

private lemma hasPropertyC_of_hasCoveringDimLE_zero_metric
    {M : Type*} [MetricSpace M] (h : HasCoveringDimLE M 0) : HasPropertyC M := by
  classical
  have hultra : UltranormalSpace M := hasCoveringDimLE_zero_iff_ultranormalSpace.mp h
  refine hasPropertyC_of_exists_indexed_refinement fun G hG ↦ ?_
  -- Step 1: Refine each `G n` to a locally finite clopen cover `E`, then disjointify along a
  -- well-order on the index type to obtain a pairwise disjoint open partition `O`.
  have hex_n (n : ℕ) :
      ∃ (α : Type _) (O : α → Set M),
        (∀ a, IsOpen (O a)) ∧
        Pairwise (Disjoint on O) ∧
        (∀ a, ∃ U ∈ G n, O a ⊆ U) ∧
        (⋃ a, O a) = univ := by
    obtain ⟨α, V, hVo, hVcov, hVlf, hVref⟩ :=
      ParacompactSpace.locallyFinite_refinement (α := {U : Set M // U ∈ G n})
        (fun p ↦ p.1) (fun p ↦ (hG n).1 p.1 p.2)
        (by rw [iUnion_coe_set, ← sUnion_eq_biUnion]; exact (hG n).2)
    obtain ⟨W, -, -, hWcov, -, hWcl⟩ :=
      exists_pointFinite_open_closure_subset hVo hVlf.point_finite hVcov
    choose E hEclopen hWE hEdisj using fun a : α ↦
      hultra.1 isClosed_closure (hVo a).isClosed_compl
        (disjoint_compl_right.mono_left (hWcl a))
    have hEV : ∀ a, E a ⊆ V a := fun a _ hxE ↦
      by_contra fun hxV ↦ Set.disjoint_left.mp (hEdisj a) hxE hxV
    have hElf : LocallyFinite E := hVlf.subset hEV
    let : LinearOrder α := linearOrderOfSTO WellOrderingRel
    let : WellFoundedLT α := WellOrderingRel.isWellOrder.wf
    let O : α → Set M := fun a ↦ E a \ ⋃ (b : α) (_ : b < a), E b
    refine ⟨α, O, fun a ↦ ?_, fun a b hab ↦ ?_, fun a ↦ ?_, ?_⟩
    · have hclosed : IsClosed (⋃ b : {b : α // b < a}, E b.1) :=
        (hElf.comp_injective Subtype.val_injective).isClosed_iUnion fun b ↦ (hEclopen b.1).isClosed
      have heq : (⋃ (b : α) (_ : b < a), E b) = ⋃ b : {b : α // b < a}, E b.1 := by
        ext x; simp [Subtype.exists]
      dsimp only [O]
      rw [heq]
      exact (hEclopen a).isOpen.sdiff hclosed
    · rw [Function.onFun, Set.disjoint_left]
      intro x hxa hxb
      rcases lt_or_gt_of_ne hab with hlt | hgt
      · exact hxb.2 (mem_iUnion₂.mpr ⟨a, hlt, hxa.1⟩)
      · exact hxa.2 (mem_iUnion₂.mpr ⟨b, hgt, hxb.1⟩)
    · obtain ⟨p, hp⟩ := hVref a
      exact ⟨p.1, p.2, sdiff_subset.trans ((hEV a).trans hp)⟩
    · ext x
      simp only [mem_iUnion, mem_univ, iff_true]
      have hxW : x ∈ ⋃ a, W a := by rw [hWcov]; exact mem_univ x
      obtain ⟨a₀, hxa₀⟩ := mem_iUnion.mp hxW
      have hne : {a : α | x ∈ E a}.Nonempty := ⟨a₀, hWE a₀ (subset_closure hxa₀)⟩
      let a_min := WellFounded.min wellFounded_lt {a : α | x ∈ E a} hne
      refine ⟨a_min, WellFounded.min_mem wellFounded_lt {a : α | x ∈ E a} hne, ?_⟩
      simp only [mem_iUnion, exists_prop, not_exists, not_and]
      intro b hlt hxb
      exact WellFounded.not_lt_min wellFounded_lt {a : α | x ∈ E a} hxb hlt
  -- Step 2: Already index `0` covers `M`.
  choose α O hOo hOdisj hOref hOcov using hex_n
  refine ⟨α, O, hOo, hOdisj, hOref, ?_⟩
  ext x
  simp only [mem_iUnion, mem_univ, iff_true]
  refine ⟨0, ?_⟩
  have hx : x ∈ ⋃ a, O 0 a := by rw [hOcov 0]; exact mem_univ x
  exact mem_iUnion.mp hx

/-- Every metrizable space of Lebesgue covering dimension at most $0$ has Haver's property $C$
(in fact, is ultraparacompact). -/
theorem hasPropertyC_of_hasCoveringDimLE_zero_of_metrizable [MetrizableSpace X]
    (h : HasCoveringDimLE X 0) : HasPropertyC X := by
  let : MetricSpace X := TopologicalSpace.metrizableSpaceMetric X
  exact hasPropertyC_of_hasCoveringDimLE_zero_metric h

/-- **Countable zero-dimensional union theorem** for Haver's property $C$ on metrizable spaces:
if a metrizable space $X$ is a countable union of subspaces of covering dimension at most $0$,
then $X$ has property $C$. -/
theorem hasPropertyC_of_countable_iUnion_hasCoveringDimLE_zero [MetrizableSpace X]
    {ι : Type*} [Countable ι] {E : ι → Set X}
    (hE_cov : (⋃ k, E k) = univ) (hE_dim : ∀ k, HasCoveringDimLE (E k) 0) :
    HasPropertyC X := by
  let : MetricSpace X := TopologicalSpace.metrizableSpaceMetric X
  exact hasPropertyC_of_countable_iUnion_hasPropertyC_of_metric hE_cov fun k ↦
    hasPropertyC_of_hasCoveringDimLE_zero_metric (hE_dim k)

/-- Every finite-dimensional Euclidean space $\mathbb{R}^n$ has Haver's property $C$. -/
theorem hasPropertyC_euclideanSpace (n : ℕ) : HasPropertyC (EuclideanSpace ℝ (Fin n)) :=
  hasPropertyC_of_countable_iUnion_hasCoveringDimLE_zero
    (iUnion_rationalCoordStratum_eq_univ n)
    fun k ↦ hasCoveringDimLE_rationalCoordStratum n k.1

/-- The real line $\mathbb{R}$ has Haver's property $C$. -/
theorem hasPropertyC_real : HasPropertyC ℝ := by
  let e : EuclideanSpace ℝ (Fin 1) ≃ₜ ℝ :=
    (EuclideanSpace.equiv (Fin 1) ℝ).toHomeomorph.trans (Homeomorph.funUnique (Fin 1) ℝ)
  exact e.hasPropertyC (hasPropertyC_euclideanSpace 1)

/-- The closed unit interval $[0, 1]$ has Haver's property $C$. -/
theorem hasPropertyC_unitInterval : HasPropertyC (Set.Icc (0 : ℝ) 1) :=
  isClosed_Icc.hasPropertyC hasPropertyC_real

end ZeroDimensionalAndWitnesses

end
