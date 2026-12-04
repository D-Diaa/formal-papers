/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Dynamics.SymbolicDynamics.TopologicalPartition
public import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Directional Coding, Side-Partition Refinement, and Ball-Cylinder Criteria

This module develops directional symbolic coding `SR^γ` along one-parameter perturbation families
`γ : ℝ → M → M` for topological partitions, canonical side-partition refinement into a Wang tile
partition, the equivalence between arbitrary finite-window cylinder intersections and sequential
square norm-ball cylinders on `ℤ × ℤ`, and a sharp single-atom version of Labbé's minimality
criterion.

## Main definitions

* `PaperLib.Dynamics.TopologicalPartition.IsDirectionallyResolved` and
  `PaperLib.Dynamics.TopologicalPartition.directionalCoding`: directional resolution of a
  topological partition along a perturbation family `γ : ℝ → M → M` and the induced coding map
  `M → (G → ι)`.
* `PaperLib.Dynamics.TopologicalPartition.refineSidePartitions` and
  `PaperLib.Dynamics.TopologicalPartition.sideRefinementProtoset`: canonical four-way refinement
  of right, left, top, and bottom side partitions into a Wang tile partition and its nonempty-atom
  protoset.
* `PaperLib.Dynamics.TopologicalPartition.ballCylinder`: sequential square norm-ball cylinders
  `[-n, n]²` on `ℤ × ℤ`.

## Main results

* `PaperLib.Dynamics.TopologicalPartition.directionalCoding_mem_symbolicSubshift`,
  `PaperLib.Dynamics.TopologicalPartition.symbolicFactorMap_directionalCoding`,
  `PaperLib.Dynamics.TopologicalPartition.injective_directionalCoding`, and
  `PaperLib.Dynamics.TopologicalPartition.closure_range_directionalCoding_eq`: membership in the
  symbolic subshift, right-inverse property for the factor map, injectivity on all of `M`, and
  density of the directional coding image in `P.symbolicSubshift G`.
* `PaperLib.Dynamics.TopologicalPartition.directionalCoding_mem_wangShift` and
  `PaperLib.Dynamics.TopologicalPartition.injective_directionalCoding_wangShift`: specialization to
  partitions whose symbolic subshift embeds into a Wang shift.
* `PaperLib.Dynamics.TopologicalPartition.isRegularOpen_refineSidePartitions` and
  `PaperLib.Dynamics.TopologicalPartition.refineSidePartitions_symbolicSubshift_le_wangShift`:
  preservation of regular openness and induced embedding into the corresponding Wang shift.
* `PaperLib.Dynamics.TopologicalPartition.iInter_closure_ballCylinder_eq` and
  `PaperLib.Dynamics.TopologicalPartition.givesSymbolicRepresentation_iff_ballCylinder`:
  equivalence between finite-window and sequential square norm-ball cylinder intersections.
* `PaperLib.Dynamics.TopologicalPartition.givesSymbolicRepresentation_of_isMinimal_atom`:
  single-atom refinement of Labbé's minimality criterion requiring regularity only for the
  distinguished atom.

## References

* Sébastien Labbé, *Markov partitions for toral $\mathbb{Z}^2$-rotations featuring Jeandel–Rao
  Wang shift and model sets*, Annales Henri Lebesgue **4** (2021), 283–324,
  doi:10.5802/ahl.73.
* Roy Adler, *Symbolic dynamics and Markov partitions*, Bulletin of the American Mathematical
  Society **35** (1998), no. 1, 1–56, doi:10.1090/s0273-0979-98-00737-x.
* Rufus Bowen, *Markov partitions for Axiom A diffeomorphisms*, American Journal of Mathematics
  **92** (1970), no. 3, 725–747, doi:10.2307/2373370.
* Michael Baake and Uwe Grimm, *Aperiodic Order. Vol. 1: A Mathematical Invitation*,
  Encyclopedia of Mathematics and Its Applications **149**, Cambridge University Press, 2013,
  doi:10.1017/cbo9781139025256.
* Douglas Lind and Brian Marcus, *An Introduction to Symbolic Dynamics and Coding*, Cambridge
  University Press, 1995, doi:10.1017/9781108899727.

## Tags

symbolic dynamics, topological partition, directional coding, Wang shift, Markov partition
-/

public section

open Set Function Filter _root_.SymbolicDynamics _root_.SymbolicDynamics.FullShift
  PaperLib.SymbolicDynamics.FullShift
open scoped Topology
open PaperLib.Dynamics (TopologicalPartition)

universe u v w

namespace PaperLib.Dynamics.TopologicalPartition

/-! ### Directional coding along perturbation families -/

section DirectionalCoding

variable {M : Type u} {ι : Type v} [TopologicalSpace M]

/-- A topological partition `P` is directionally resolved along a perturbation family
`γ : ℝ → M → M` if for every point `x : M`, the perturbed trajectory `γ ε x` eventually stays
inside a single open atom `P.sets i` as `ε → 0⁺`. -/
def IsDirectionallyResolved (P : TopologicalPartition M ι) (γ : ℝ → M → M) : Prop :=
  ∀ x : M, ∃ i : ι, ∃ δ : ℝ, 0 < δ ∧ ∀ ε ∈ Set.Ioo (0 : ℝ) δ, γ ε x ∈ P.sets i

/-- Characterization of directional resolution in terms of explicit open-interval bounds. -/
theorem isDirectionallyResolved_iff {P : TopologicalPartition M ι} {γ : ℝ → M → M} :
    IsDirectionallyResolved P γ ↔
      ∀ x : M, ∃ i : ι, ∃ δ : ℝ, 0 < δ ∧ ∀ ε, 0 < ε → ε < δ → γ ε x ∈ P.sets i := by
  simp [IsDirectionallyResolved]

/-- Directional symbolic coding `SR^γ(x) : G → ι` of `x : M` along a perturbation family
`γ : ℝ → M → M`, assigning to `g : G` the unique atom `i` containing `γ ε (g +ᵥ x)` for all
sufficiently small `ε > 0`, or a default symbol if none exists. -/
noncomputable def directionalCoding (G : Type w) [AddMonoid G] [AddAction G M]
    (P : TopologicalPartition M ι) [Nonempty ι] (γ : ℝ → M → M) (x : M) (g : G) : ι :=
  @dite _ (∃ i : ι, ∃ δ : ℝ, 0 < δ ∧ ∀ ε ∈ Set.Ioo (0 : ℝ) δ, γ ε (g +ᵥ x) ∈ P.sets i)
    (Classical.propDecidable _)
    (fun h ↦ Classical.choose h)
    (fun _ ↦ Classical.arbitrary ι)

private theorem eq_of_eventually_mem_sets (P : TopologicalPartition M ι) {γ : ℝ → M → M}
    {y : M} {i₁ i₂ : ι} {δ₁ δ₂ : ℝ} (hδ₁ : 0 < δ₁) (hδ₂ : 0 < δ₂)
    (h₁ : ∀ ε ∈ Set.Ioo (0 : ℝ) δ₁, γ ε y ∈ P.sets i₁)
    (h₂ : ∀ ε ∈ Set.Ioo (0 : ℝ) δ₂, γ ε y ∈ P.sets i₂) : i₁ = i₂ := by
  by_contra hne
  let ε : ℝ := min δ₁ δ₂ / 2
  have hmin : 0 < min δ₁ δ₂ := lt_min hδ₁ hδ₂
  have hε_pos : 0 < ε := half_pos hmin
  have hε₁ : ε ∈ Set.Ioo (0 : ℝ) δ₁ :=
    ⟨hε_pos, lt_of_lt_of_le (half_lt_self hmin) (min_le_left δ₁ δ₂)⟩
  have hε₂ : ε ∈ Set.Ioo (0 : ℝ) δ₂ :=
    ⟨hε_pos, lt_of_lt_of_le (half_lt_self hmin) (min_le_right δ₁ δ₂)⟩
  exact (P.pairwise_disjoint hne).le_bot ⟨h₁ ε hε₁, h₂ ε hε₂⟩

/-- If `γ ε (g +ᵥ x) ∈ P.sets i` for all `ε ∈ (0, δ)` with `δ > 0`, then
`directionalCoding G P γ x g = i`. -/
theorem directionalCoding_eq_of_eventually_mem {G : Type w} [AddMonoid G] [AddAction G M]
    (P : TopologicalPartition M ι) [Nonempty ι] {γ : ℝ → M → M} {x : M} {g : G} {i : ι}
    {δ : ℝ} (hδ : 0 < δ) (hmem : ∀ ε ∈ Set.Ioo (0 : ℝ) δ, γ ε (g +ᵥ x) ∈ P.sets i) :
    directionalCoding G P γ x g = i := by
  have hex : ∃ j : ι, ∃ δ' : ℝ, 0 < δ' ∧ ∀ ε ∈ Set.Ioo (0 : ℝ) δ', γ ε (g +ᵥ x) ∈ P.sets j :=
    ⟨i, δ, hδ, hmem⟩
  rw [directionalCoding, dite_eq_left hex]
  rcases Classical.choose_spec hex with ⟨δ', hδ', hmem'⟩
  exact eq_of_eventually_mem_sets P hδ' hδ hmem' hmem

/-- Under directional resolution, `γ ε (g +ᵥ x)` lies in `P.sets (directionalCoding G P γ x g)`
for all sufficiently small `ε > 0`. -/
theorem eventually_mem_sets_directionalCoding {G : Type w} [AddMonoid G] [AddAction G M]
    (P : TopologicalPartition M ι) [Nonempty ι] {γ : ℝ → M → M}
    (hRes : IsDirectionallyResolved P γ) (x : M) (g : G) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ ε ∈ Set.Ioo (0 : ℝ) δ, γ ε (g +ᵥ x) ∈ P.sets (directionalCoding G P γ x g) := by
  rcases hRes (g +ᵥ x) with ⟨i, δ, hδ, hmem⟩
  refine ⟨δ, hδ, ?_⟩
  rw [directionalCoding_eq_of_eventually_mem P hδ hmem]
  exact hmem

/-- Away from the orbit boundary, directional coding coincides with canonical coding whenever
`γ ε (g +ᵥ x) → g +ᵥ x` as `ε → 0⁺`. -/
theorem directionalCoding_eq_canonicalCoding {G : Type w} [AddMonoid G] [AddAction G M]
    (P : TopologicalPartition M ι) [Nonempty ι] {γ : ℝ → M → M} {x : M} {g : G}
    (hLim : Tendsto (fun ε ↦ γ ε (g +ᵥ x)) (𝓝[>] (0 : ℝ)) (𝓝 (g +ᵥ x)))
    (hx : x ∉ P.orbitBoundary G) :
    directionalCoding G P γ x g = P.canonicalCoding G x g := by
  have hmem : g +ᵥ x ∈ P.sets (P.canonicalCoding G x g) := P.vadd_mem_sets_canonicalCoding hx g
  have hnhds : (fun ε ↦ γ ε (g +ᵥ x)) ⁻¹' P.sets (P.canonicalCoding G x g) ∈ 𝓝[>] (0 : ℝ) :=
    hLim ((P.isOpen_sets _).mem_nhds hmem)
  rcases mem_nhdsGT_iff_exists_Ioo_subset.mp hnhds with ⟨δ, hδ, hsub⟩
  exact directionalCoding_eq_of_eventually_mem P hδ fun ε hε ↦ hsub hε

/-- Directional coding intertwines the `G`-action on `M` with the shift action on `G → ι`. -/
theorem shift_directionalCoding {G : Type w} [AddCommMonoid G] [AddAction G M]
    (P : TopologicalPartition M ι) [Nonempty ι] (γ : ℝ → M → M) (g : G) (x : M) :
    FullShift.shift g (directionalCoding G P γ x) = directionalCoding G P γ (g +ᵥ x) := by
  ext k
  have hv : (g + k) +ᵥ x = k +ᵥ (g +ᵥ x) := by
    rw [add_comm g k, add_vadd]
  simp only [FullShift.shift_apply, directionalCoding]
  exact congrArg
    (fun y : M ↦ @dite _ (∃ i : ι, ∃ δ : ℝ, 0 < δ ∧ ∀ ε ∈ Set.Ioo (0 : ℝ) δ, γ ε y ∈ P.sets i)
      (Classical.propDecidable _) (fun h ↦ Classical.choose h) (fun _ ↦ Classical.arbitrary ι)) hv

private theorem exists_delta_ball_mem_sets {G : Type w} [AddCommGroup G] [AddAction G M]
    (P : TopologicalPartition M ι) [Nonempty ι] {γ : ℝ → M → M}
    (hRes : IsDirectionallyResolved P γ) (x : M) (n : G) (S : Finset G) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ k ∈ S, ∀ ε ∈ Set.Ioo (0 : ℝ) δ,
      γ ε ((n + k) +ᵥ x) ∈ P.sets (directionalCoding G P γ x (n + k)) := by
  by_cases hS : S.Nonempty
  · choose δ hδ_pos hδ_mem using
      fun k : G ↦ eventually_mem_sets_directionalCoding P hRes x (n + k)
    refine ⟨S.inf' hS δ, (Finset.lt_inf'_iff hS).mpr fun k _ ↦ hδ_pos k, ?_⟩
    intro k hk ε hε
    exact hδ_mem k ε ⟨hε.1, lt_of_lt_of_le hε.2 (Finset.inf'_le δ hk)⟩
  · refine ⟨1, zero_lt_one, fun k hk ↦ ?_⟩
    exact (hS ⟨k, hk⟩).elim

/-- If `P` is directionally resolved along a `G`-equivariant perturbation family `γ`, then every
point `x : M` has its directional coding inside `P.symbolicSubshift G`. -/
theorem directionalCoding_mem_symbolicSubshift {G : Type w} [AddCommGroup G] [AddAction G M]
    [TopologicalSpace ι] [DiscreteTopology ι] [Nonempty ι]
    (P : TopologicalPartition M ι) (γ : ℝ → M → M)
    (hRes : IsDirectionallyResolved P γ)
    (hComm : ∀ (g : G) (ε : ℝ) (x : M), g +ᵥ γ ε x = γ ε (g +ᵥ x))
    (x : M) :
    directionalCoding G P γ x ∈ P.symbolicSubshift G := by
  rw [mem_symbolicSubshift_iff]
  intro n S
  rcases exists_delta_ball_mem_sets P hRes x n S with ⟨δ, hδ, hmem⟩
  refine ⟨⟨γ (δ / 2) (n +ᵥ x), mem_iInter.mpr fun k ↦ ?_⟩⟩
  have hε : δ / 2 ∈ Set.Ioo (0 : ℝ) δ := ⟨half_pos hδ, half_lt_self hδ⟩
  have hk := hmem k.1 k.2 (δ / 2) hε
  have hv : k.1 +ᵥ γ (δ / 2) (n +ᵥ x) = γ (δ / 2) ((n + k.1) +ᵥ x) := by
    rw [hComm, ← add_vadd, add_comm k.1 n]
  simpa [FullShift.shift_apply, hv] using hk

/-- When `P` gives a symbolic representation and `γ ε x → x` as `ε → 0⁺`, directional coding is a
right inverse to `P.symbolicFactorMap`. -/
theorem symbolicFactorMap_directionalCoding {G : Type w} [AddCommGroup G] [AddAction G M]
    [TopologicalSpace ι] [DiscreteTopology ι] [Nonempty ι]
    (P : TopologicalPartition M ι) (γ : ℝ → M → M)
    (hRep : P.GivesSymbolicRepresentation G)
    (hRes : IsDirectionallyResolved P γ)
    (hComm : ∀ (g : G) (ε : ℝ) (x : M), g +ᵥ γ ε x = γ ε (g +ᵥ x))
    (hLim : ∀ x : M, Tendsto (fun ε ↦ γ ε x) (𝓝[>] (0 : ℝ)) (𝓝 x))
    (x : M) :
    P.symbolicFactorMap G hRep
      ⟨directionalCoding G P γ x, directionalCoding_mem_symbolicSubshift P γ hRes hComm x⟩ = x := by
  refine P.symbolicFactorMap_eq_of_mem_iInter hRep _ (mem_iInter.mpr fun S ↦ ?_)
  rcases exists_delta_ball_mem_sets P hRes x 0 S with ⟨δ, hδ, hmem⟩
  have hev : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      γ ε x ∈ P.cylinderAt G S (directionalCoding G P γ x) := by
    refine Filter.mem_of_superset (Ioo_mem_nhdsGT hδ) fun ε hε ↦
      mem_cylinderAt_iff.mpr fun k hk ↦ ?_
    have hmk := hmem k hk ε hε
    rw [zero_add] at hmk
    rwa [hComm]
  exact mem_closure_of_tendsto (hLim x) hev

/-- Under the hypotheses of `symbolicFactorMap_directionalCoding`, the directional coding map
`directionalCoding G P γ : M → (G → ι)` is injective. -/
theorem injective_directionalCoding {G : Type w} [AddCommGroup G] [AddAction G M]
    [TopologicalSpace ι] [DiscreteTopology ι] [Nonempty ι]
    (P : TopologicalPartition M ι) (γ : ℝ → M → M)
    (hRep : P.GivesSymbolicRepresentation G)
    (hRes : IsDirectionallyResolved P γ)
    (hComm : ∀ (g : G) (ε : ℝ) (x : M), g +ᵥ γ ε x = γ ε (g +ᵥ x))
    (hLim : ∀ x : M, Tendsto (fun ε ↦ γ ε x) (𝓝[>] (0 : ℝ)) (𝓝 x)) :
    Function.Injective (directionalCoding G P γ) := by
  intro x y hxy
  have hsub : (⟨directionalCoding G P γ x,
      directionalCoding_mem_symbolicSubshift P γ hRes hComm x⟩ : P.symbolicSubshift G) =
      ⟨directionalCoding G P γ y,
        directionalCoding_mem_symbolicSubshift P γ hRes hComm y⟩ :=
    Subtype.ext hxy
  have hmap := congrArg (P.symbolicFactorMap G hRep) hsub
  rwa [symbolicFactorMap_directionalCoding P γ hRep hRes hComm hLim x,
    symbolicFactorMap_directionalCoding P γ hRep hRes hComm hLim y] at hmap

/-- When `(P.orbitBoundary G)ᶜ` is dense in `M`, the closure of the range of directional coding
equals both the closure of the range of canonical coding and the full symbolic subshift
`P.symbolicSubshift G`. -/
theorem closure_range_directionalCoding_eq {G : Type w} [AddCommGroup G] [AddAction G M]
    [ContinuousConstVAdd G M] [TopologicalSpace ι] [DiscreteTopology ι] [Nonempty ι]
    (P : TopologicalPartition M ι) (γ : ℝ → M → M)
    (hRes : IsDirectionallyResolved P γ)
    (hComm : ∀ (g : G) (ε : ℝ) (x : M), g +ᵥ γ ε x = γ ε (g +ᵥ x))
    (hLim : ∀ x : M, Tendsto (fun ε ↦ γ ε x) (𝓝[>] (0 : ℝ)) (𝓝 x))
    (hdense : Dense (P.orbitBoundary G)ᶜ) :
    closure (Set.range (directionalCoding G P γ)) =
        closure (Set.range fun x : ↑(P.orbitBoundary G)ᶜ ↦ P.canonicalCoding G x.1) ∧
      closure (Set.range (directionalCoding G P γ)) = (P.symbolicSubshift G : Set (G → ι)) := by
  have hcan_eq := P.closure_range_canonicalCoding_eq hdense
  have hsub₁ : closure (Set.range (directionalCoding G P γ)) ⊆
      (P.symbolicSubshift G : Set (G → ι)) := by
    refine (P.symbolicSubshift G).isClosed.closure_subset_iff.mpr ?_
    rintro _ ⟨x, rfl⟩
    exact directionalCoding_mem_symbolicSubshift P γ hRes hComm x
  have hsub₂ : (Set.range fun x : ↑(P.orbitBoundary G)ᶜ ↦ P.canonicalCoding G x.1) ⊆
      Set.range (directionalCoding G P γ) := by
    rintro _ ⟨x, rfl⟩
    refine ⟨x.1, funext fun g ↦ ?_⟩
    exact directionalCoding_eq_canonicalCoding P (hLim (g +ᵥ x.1)) x.2
  have hdir_eq : closure (Set.range (directionalCoding G P γ)) =
      (P.symbolicSubshift G : Set (G → ι)) :=
    Subset.antisymm hsub₁ (hcan_eq ▸ closure_mono hsub₂)
  exact ⟨hdir_eq.trans hcan_eq.symm, hdir_eq⟩

/-- If `P.symbolicSubshift (ℤ × ℤ) ≤ wangProtosetShift T`, then every directional coding of `P`
lies in `wangProtosetShift T`. -/
theorem directionalCoding_mem_wangShift {V : Type v} {H : Type w}
    [AddAction (ℤ × ℤ) M]
    [TopologicalSpace V] [TopologicalSpace H] [DiscreteTopology V] [DiscreteTopology H]
    [Nonempty (WangTile V H)]
    (T : Finset (WangTile V H))
    (P : TopologicalPartition M (WangTile V H))
    (hSub : P.symbolicSubshift (ℤ × ℤ) ≤ wangProtosetShift T)
    (γ : ℝ → M → M)
    (hRes : IsDirectionallyResolved P γ)
    (hComm : ∀ (g : ℤ × ℤ) (ε : ℝ) (x : M), g +ᵥ γ ε x = γ ε (g +ᵥ x))
    (x : M) :
    directionalCoding (ℤ × ℤ) P γ x ∈ wangProtosetShift T :=
  hSub (directionalCoding_mem_symbolicSubshift P γ hRes hComm x)

/-- If `P` gives a symbolic representation and `P.symbolicSubshift (ℤ × ℤ) ≤ wangProtosetShift T`,
then directional coding embeds `M` injectively into `wangProtosetShift T`. -/
theorem injective_directionalCoding_wangShift {V : Type v} {H : Type w}
    [AddAction (ℤ × ℤ) M]
    [TopologicalSpace V] [TopologicalSpace H] [DiscreteTopology V] [DiscreteTopology H]
    [Nonempty (WangTile V H)]
    (T : Finset (WangTile V H))
    (P : TopologicalPartition M (WangTile V H))
    (hSub : P.symbolicSubshift (ℤ × ℤ) ≤ wangProtosetShift T)
    (γ : ℝ → M → M)
    (hRep : P.GivesSymbolicRepresentation (ℤ × ℤ))
    (hRes : IsDirectionallyResolved P γ)
    (hComm : ∀ (g : ℤ × ℤ) (ε : ℝ) (x : M), g +ᵥ γ ε x = γ ε (g +ᵥ x))
    (hLim : ∀ x : M, Tendsto (fun ε ↦ γ ε x) (𝓝[>] (0 : ℝ)) (𝓝 x)) :
    Function.Injective (fun x : M ↦
      (⟨directionalCoding (ℤ × ℤ) P γ x,
        directionalCoding_mem_wangShift T P hSub γ hRes hComm x⟩ : wangProtosetShift T)) := by
  intro x y hxy
  exact injective_directionalCoding P γ hRep hRes hComm hLim (congrArg Subtype.val hxy)

end DirectionalCoding

/-! ### Canonical side-partition refinement -/

section SideRefinement

variable {M : Type u} {V : Type v} {H : Type w} [TopologicalSpace M]

private theorem exists_inter_nonempty_of_iUnion_closure_eq_univ {ι : Type*}
    (P : TopologicalPartition M ι) {U : Set M} (hU : IsOpen U) (hUne : U.Nonempty) :
    ∃ i : ι, (U ∩ P.sets i).Nonempty := by
  rcases hUne with ⟨x, hx⟩
  have hxuniv : x ∈ ⋃ i : ι, closure (P.sets i) := by
    rw [P.iUnion_closure_eq_univ]
    exact mem_univ x
  rcases mem_iUnion.mp hxuniv with ⟨i, hxi⟩
  exact ⟨i, mem_closure_iff.mp hxi U hU hx⟩

private theorem interior_closure_inter_eq {A B : Set M}
    (hAopen : IsOpen A) (hBopen : IsOpen B)
    (hA : interior (closure A) = A) (hB : interior (closure B) = B) :
    interior (closure (A ∩ B)) = A ∩ B := by
  refine Subset.antisymm ?_ (interior_maximal subset_closure (hAopen.inter hBopen))
  intro x hx
  refine ⟨?_, ?_⟩
  · rw [← hA]
    exact interior_mono (closure_mono inter_subset_left) hx
  · rw [← hB]
    exact interior_mono (closure_mono inter_subset_right) hx

/-- The canonical four-way refinement of right, left, top, and bottom side partitions into a
topological partition indexed by `WangTile V H`. -/
def refineSidePartitions [Finite V] [Finite H]
    (Pr Pl : TopologicalPartition M V) (Pt Pb : TopologicalPartition M H) :
    TopologicalPartition M (WangTile V H) where
  sets τ := Pr.sets τ.right ∩ Pt.sets τ.top ∩ Pl.sets τ.left ∩ Pb.sets τ.bottom
  isOpen_sets τ :=
    (((Pr.isOpen_sets τ.right).inter (Pt.isOpen_sets τ.top)).inter
      (Pl.isOpen_sets τ.left)).inter (Pb.isOpen_sets τ.bottom)
  pairwise_disjoint := by
    intro τ₁ τ₂ hne
    dsimp only [Function.onFun]
    rw [disjoint_left]
    rintro x ⟨⟨⟨h1r, h1t⟩, h1l⟩, h1b⟩ ⟨⟨⟨h2r, h2t⟩, h2l⟩, h2b⟩
    apply hne
    ext
    · by_contra h
      exact (Pr.pairwise_disjoint h).le_bot ⟨h1r, h2r⟩
    · by_contra h
      exact (Pt.pairwise_disjoint h).le_bot ⟨h1t, h2t⟩
    · by_contra h
      exact (Pl.pairwise_disjoint h).le_bot ⟨h1l, h2l⟩
    · by_contra h
      exact (Pb.pairwise_disjoint h).le_bot ⟨h1b, h2b⟩
  iUnion_closure_eq_univ := by
    rw [← closure_iUnion_of_finite]
    rw [← dense_iff_closure_eq, dense_iff_inter_open]
    intro U hU hUne
    rcases exists_inter_nonempty_of_iUnion_closure_eq_univ Pr hU hUne with ⟨r, hr⟩
    have hUr : IsOpen (U ∩ Pr.sets r) := hU.inter (Pr.isOpen_sets r)
    rcases exists_inter_nonempty_of_iUnion_closure_eq_univ Pt hUr hr with ⟨t, ht⟩
    have hUrt : IsOpen (U ∩ Pr.sets r ∩ Pt.sets t) := hUr.inter (Pt.isOpen_sets t)
    rcases exists_inter_nonempty_of_iUnion_closure_eq_univ Pl hUrt ht with ⟨l, hl⟩
    have hUrtl : IsOpen (U ∩ Pr.sets r ∩ Pt.sets t ∩ Pl.sets l) := hUrt.inter (Pl.isOpen_sets l)
    rcases exists_inter_nonempty_of_iUnion_closure_eq_univ Pb hUrtl hl with ⟨b, ⟨x, hxb⟩⟩
    rcases hxb with ⟨⟨⟨⟨hxU, hxr⟩, hxt⟩, hxl⟩, hxb'⟩
    exact ⟨x, hxU, mem_iUnion.mpr ⟨⟨r, t, l, b⟩, ⟨⟨⟨hxr, hxt⟩, hxl⟩, hxb'⟩⟩⟩

/-- Each atom of `refineSidePartitions Pr Pl Pt Pb` is the four-way intersection of the
corresponding side-partition atoms. -/
@[simp]
theorem refineSidePartitions_sets [Finite V] [Finite H]
    (Pr Pl : TopologicalPartition M V) (Pt Pb : TopologicalPartition M H)
    (τ : WangTile V H) :
    (refineSidePartitions Pr Pl Pt Pb).sets τ =
      Pr.sets τ.right ∩ Pt.sets τ.top ∩ Pl.sets τ.left ∩ Pb.sets τ.bottom := by
  rfl

/-- Regular openness is preserved by `refineSidePartitions`. -/
theorem isRegularOpen_refineSidePartitions [Finite V] [Finite H]
    (Pr Pl : TopologicalPartition M V) (Pt Pb : TopologicalPartition M H)
    (hPr : Pr.IsRegularOpen) (hPl : Pl.IsRegularOpen)
    (hPt : Pt.IsRegularOpen) (hPb : Pb.IsRegularOpen) :
    (refineSidePartitions Pr Pl Pt Pb).IsRegularOpen := by
  refine ⟨fun τ ↦ ?_⟩
  rw [refineSidePartitions_sets]
  have h1 := interior_closure_inter_eq (Pr.isOpen_sets τ.right) (Pt.isOpen_sets τ.top)
    (hPr.interior_closure_eq τ.right) (hPt.interior_closure_eq τ.top)
  have h2 := interior_closure_inter_eq ((Pr.isOpen_sets τ.right).inter (Pt.isOpen_sets τ.top))
    (Pl.isOpen_sets τ.left) h1 (hPl.interior_closure_eq τ.left)
  exact interior_closure_inter_eq
    (((Pr.isOpen_sets τ.right).inter (Pt.isOpen_sets τ.top)).inter (Pl.isOpen_sets τ.left))
    (Pb.isOpen_sets τ.bottom) h2 (hPb.interior_closure_eq τ.bottom)

/-- The finite Wang tile protoset of nonempty atoms of `refineSidePartitions Pr Pl Pt Pb`. -/
noncomputable def sideRefinementProtoset [Fintype V] [Fintype H]
    (Pr Pl : TopologicalPartition M V) (Pt Pb : TopologicalPartition M H) :
    Finset (WangTile V H) :=
  @Finset.filter _ (fun τ ↦ ((refineSidePartitions Pr Pl Pt Pb).sets τ).Nonempty)
    (Classical.decPred _) Finset.univ

/-- Membership characterization of `sideRefinementProtoset`. -/
@[simp]
theorem mem_sideRefinementProtoset [Fintype V] [Fintype H]
    (Pr Pl : TopologicalPartition M V) (Pt Pb : TopologicalPartition M H)
    (τ : WangTile V H) :
    τ ∈ sideRefinementProtoset Pr Pl Pt Pb ↔
      (Pr.sets τ.right ∩ Pt.sets τ.top ∩ Pl.sets τ.left ∩ Pb.sets τ.bottom).Nonempty := by
  simp [sideRefinementProtoset]

/-- When `Pl` and `Pb` are the unit-shifted copies of `Pr` and `Pt`, the symbolic subshift of
`refineSidePartitions Pr Pl Pt Pb` embeds into
`wangProtosetShift (sideRefinementProtoset Pr Pl Pt Pb)`. -/
theorem refineSidePartitions_symbolicSubshift_le_wangShift
    [AddAction (ℤ × ℤ) M] [Fintype V] [Fintype H]
    [TopologicalSpace V] [TopologicalSpace H] [DiscreteTopology V] [DiscreteTopology H]
    (Pr Pl : TopologicalPartition M V) (Pt Pb : TopologicalPartition M H)
    (hPl : ∀ r : V, Pl.sets r = (((1 : ℤ), (0 : ℤ)) +ᵥ ·) '' (Pr.sets r))
    (hPb : ∀ t : H, Pb.sets t = (((0 : ℤ), (1 : ℤ)) +ᵥ ·) '' (Pt.sets t)) :
    (refineSidePartitions Pr Pl Pt Pb).symbolicSubshift (ℤ × ℤ) ≤
      wangProtosetShift (sideRefinementProtoset Pr Pl Pt Pb) :=
  symbolicSubshift_le_wangShift (sideRefinementProtoset Pr Pl Pt Pb) Pr Pl Pt Pb hPl hPb
    (refineSidePartitions Pr Pl Pt Pb)
    (fun t ht ↦ (mem_sideRefinementProtoset Pr Pl Pt Pb t).mpr ht)
    (fun _ ↦ Subset.rfl)

end SideRefinement

/-! ### Sequential square norm-ball cylinders -/

section BallCylinder

variable {M : Type u} {ι : Type v} [TopologicalSpace M]

/-- The square norm-ball cylinder of radius `n : ℕ` on `ℤ × ℤ`, i.e. the cylinder over
`[-n, n] × [-n, n]`. -/
def ballCylinder [AddAction (ℤ × ℤ) M] (P : TopologicalPartition M ι) (w : ℤ × ℤ → ι)
    (n : ℕ) : Set M :=
  P.cylinderAt (ℤ × ℤ) (Finset.Icc (-(n : ℤ)) n ×ˢ Finset.Icc (-(n : ℤ)) n) w

/-- Expression of `ballCylinder` as a finite-window cylinder on `[-n, n] × [-n, n]`. -/
theorem ballCylinder_def [AddAction (ℤ × ℤ) M] (P : TopologicalPartition M ι) (w : ℤ × ℤ → ι)
    (n : ℕ) :
    ballCylinder P w n =
      P.cylinderAt (ℤ × ℤ) (Finset.Icc (-(n : ℤ)) n ×ˢ Finset.Icc (-(n : ℤ)) n) w := by
  rfl

/-- Square norm-ball cylinders decrease as the radius increases. -/
theorem ballCylinder_anti [AddAction (ℤ × ℤ) M] (P : TopologicalPartition M ι)
    (w : ℤ × ℤ → ι) : Antitone (ballCylinder P w) := by
  intro m n hmn
  refine P.cylinderAt_anti ?_ w
  intro p hp
  simp only [Finset.mem_product, Finset.mem_Icc] at hp ⊢
  have hmn' : (m : ℤ) ≤ (n : ℤ) := Int.ofNat_le.mpr hmn
  exact ⟨⟨le_trans (neg_le_neg hmn') hp.1.1, le_trans hp.1.2 hmn'⟩,
    ⟨le_trans (neg_le_neg hmn') hp.2.1, le_trans hp.2.2 hmn'⟩⟩

/-- The intersection of closures of all square norm-ball cylinders equals the intersection of
closures of all finite-window cylinders on `ℤ × ℤ`. -/
theorem iInter_closure_ballCylinder_eq [AddAction (ℤ × ℤ) M]
    (P : TopologicalPartition M ι) (w : ℤ × ℤ → ι) :
    (⋂ n : ℕ, closure (ballCylinder P w n)) =
      ⋂ S : Finset (ℤ × ℤ), closure (P.cylinderAt (ℤ × ℤ) S w) := by
  apply Subset.antisymm
  · intro x hx
    rw [mem_iInter] at hx ⊢
    intro S
    let n : ℕ := S.sup fun p ↦ max p.1.natAbs p.2.natAbs
    have hsub : S ⊆ Finset.Icc (-(n : ℤ)) n ×ˢ Finset.Icc (-(n : ℤ)) n := by
      intro p hp
      have hle : max p.1.natAbs p.2.natAbs ≤ n :=
        Finset.le_sup (f := fun q : ℤ × ℤ ↦ max q.1.natAbs q.2.natAbs) hp
      have h1 : (p.1.natAbs : ℤ) ≤ (n : ℤ) := Int.ofNat_le.mpr (le_trans (le_max_left _ _) hle)
      have h2 : (p.2.natAbs : ℤ) ≤ (n : ℤ) := Int.ofNat_le.mpr (le_trans (le_max_right _ _) hle)
      rw [Int.natCast_natAbs, abs_le] at h1 h2
      simp only [Finset.mem_product, Finset.mem_Icc]
      exact ⟨h1, h2⟩
    exact closure_mono (P.cylinderAt_anti hsub w) (hx n)
  · intro x hx
    rw [mem_iInter] at hx ⊢
    intro n
    exact hx (Finset.Icc (-(n : ℤ)) n ×ˢ Finset.Icc (-(n : ℤ)) n)

/-- A topological partition gives a symbolic representation for a `ℤ × ℤ`-action if and only if
every configuration in `P.symbolicSubshift (ℤ × ℤ)` has a unique point in the intersection of
closures of its square norm-ball cylinders. -/
theorem givesSymbolicRepresentation_iff_ballCylinder [AddAction (ℤ × ℤ) M]
    [TopologicalSpace ι] [DiscreteTopology ι] (P : TopologicalPartition M ι) :
    P.GivesSymbolicRepresentation (ℤ × ℤ) ↔
      ∀ w ∈ P.symbolicSubshift (ℤ × ℤ), ∃! m : M, m ∈ ⋂ n : ℕ, closure (ballCylinder P w n) := by
  rw [givesSymbolicRepresentation_iff]
  simp only [iInter_closure_ballCylinder_eq]

end BallCylinder

/-! ### Sharp single-atom Labbé minimality criterion -/

section SingleAtomLabbe

private theorem vadd_mem_closure_sets_of_mem_iInter_cylinderAt
    {M : Type u} {ι : Type v} {G : Type w}
    [AddCommGroup M] [TopologicalSpace M] [ContinuousAdd M]
    [AddCommGroup G] [AddAction G M]
    (ρ : G → M) (hvadd : ∀ (g : G) (x : M), g +ᵥ x = ρ g + x)
    (P : TopologicalPartition M ι) (w : G → ι) {a : M}
    (ha : a ∈ ⋂ S : Finset G, closure (P.cylinderAt G S w)) (g : G) :
    ρ g + a ∈ closure (P.sets (w g)) := by
  have haS : a ∈ closure (P.cylinderAt G {g} w) := mem_iInter.mp ha {g}
  have hcyl : P.cylinderAt G {g} w = (ρ g + ·) ⁻¹' (P.sets (w g)) := by
    ext y
    simp only [mem_cylinderAt_iff, Finset.mem_singleton, forall_eq, mem_preimage, hvadd]
  rw [hcyl] at haS
  exact closure_mono (image_preimage_subset (ρ g + ·) (P.sets (w g)))
    (image_closure_subset_closure_image (continuous_const_add (ρ g)) ⟨a, haS, rfl⟩)

private theorem add_sub_mem_sets_of_mem_iInter_cylinderAt
    {M : Type u} {ι : Type v} {G : Type w}
    [AddCommGroup M] [TopologicalSpace M] [IsTopologicalAddGroup M]
    [AddCommGroup G] [AddAction G M]
    (ρ : G → M) (hvadd : ∀ (g : G) (x : M), g +ᵥ x = ρ g + x)
    (hMin : AddAction.IsMinimal G M)
    (P : TopologicalPartition M ι) (w : G → ι)
    (i₀ : ι) (hReg₀ : interior (closure (P.sets i₀)) = P.sets i₀)
    {a b : M}
    (ha : a ∈ ⋂ S : Finset G, closure (P.cylinderAt G S w))
    (hb : b ∈ ⋂ S : Finset G, closure (P.cylinderAt G S w)) :
    ∀ x ∈ P.sets i₀, x + (b - a) ∈ P.sets i₀ := by
  have hsub_cl : (· + (b - a)) '' P.sets i₀ ⊆ closure (P.sets i₀) := by
    rintro _ ⟨x, hx, rfl⟩
    rw [mem_closure_iff]
    intro V hV hxV
    have hU : IsOpen (P.sets i₀ ∩ (· + (b - a)) ⁻¹' V) :=
      (P.isOpen_sets i₀).inter (hV.preimage (continuous_id.add continuous_const))
    rcases hU.exists_vadd_mem (M := G) a ⟨x, hx, hxV⟩ with ⟨g, hga, hgb⟩
    have hga' : ρ g + a ∈ P.sets i₀ := by rwa [hvadd] at hga
    have hgb' : ρ g + b ∈ V := by
      have hgb_add : (ρ g + a) + (b - a) ∈ V := by rwa [hvadd] at hgb
      rwa [add_assoc, add_sub_cancel] at hgb_add
    have ha_g : ρ g + a ∈ closure (P.sets (w g)) :=
      vadd_mem_closure_sets_of_mem_iInter_cylinderAt ρ hvadd P w ha g
    have hwg : w g = i₀ := by
      by_contra hne
      have hdisj : Disjoint (P.sets i₀) (P.sets (w g)) := P.pairwise_disjoint (Ne.symm hne)
      rcases mem_closure_iff.mp ha_g (P.sets i₀) (P.isOpen_sets i₀) hga' with ⟨z, hz₀, hzg⟩
      exact hdisj.le_bot ⟨hz₀, hzg⟩
    have hb_g : ρ g + b ∈ closure (P.sets i₀) :=
      hwg ▸ vadd_mem_closure_sets_of_mem_iInter_cylinderAt ρ hvadd P w hb g
    exact mem_closure_iff.mp hb_g V hV hgb'
  have hopen_img : IsOpen ((· + (b - a)) '' P.sets i₀) :=
    (Homeomorph.addRight (b - a)).isOpenMap _ (P.isOpen_sets i₀)
  have hsub_int : (· + (b - a)) '' P.sets i₀ ⊆ interior (closure (P.sets i₀)) :=
    interior_maximal hsub_cl hopen_img
  rw [hReg₀] at hsub_int
  exact fun x hx ↦ hsub_int ⟨x, hx, rfl⟩

/-- **Sharp single-atom Labbé minimality criterion**: if a minimal translation action of `G` on a
compact topological abelian group `M` admits a topological partition `P` having a single regular
open atom `P.sets i₀` whose translation stabilizer in `M` is trivial, then `P` gives a symbolic
representation of `(M, G)`. -/
theorem givesSymbolicRepresentation_of_isMinimal_atom
    {M : Type u} {ι : Type v} {G : Type w}
    [AddCommGroup M] [TopologicalSpace M] [IsTopologicalAddGroup M]
    [CompactSpace M]
    [AddCommGroup G] [AddAction G M]
    [TopologicalSpace ι] [DiscreteTopology ι]
    (ρ : G → M) (hvadd : ∀ (g : G) (x : M), g +ᵥ x = ρ g + x)
    (hMin : AddAction.IsMinimal G M)
    (P : TopologicalPartition M ι)
    (i₀ : ι) (hReg₀ : interior (closure (P.sets i₀)) = P.sets i₀)
    (hStab : ∀ g : M, (∀ x ∈ P.sets i₀, x + g ∈ P.sets i₀) → g = 0) :
    P.GivesSymbolicRepresentation G := by
  rw [givesSymbolicRepresentation_iff]
  intro w hw
  rcases P.nonempty_iInter_closure_cylinderAt hw with ⟨m₀, hm₀⟩
  refine ⟨m₀, hm₀, fun m₁ hm₁ ↦ ?_⟩
  have hdiff : m₀ - m₁ = 0 :=
    hStab (m₀ - m₁)
      (add_sub_mem_sets_of_mem_iInter_cylinderAt ρ hvadd hMin P w i₀ hReg₀ hm₁ hm₀)
  exact (sub_eq_zero.mp hdiff).symm

end SingleAtomLabbe

end PaperLib.Dynamics.TopologicalPartition
