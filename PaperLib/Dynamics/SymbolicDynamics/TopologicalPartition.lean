module

public import Mathlib.Dynamics.Minimal
public import Mathlib.Topology.Algebra.Group.Basic
public import PaperLib.Dynamics.SymbolicDynamics.WangShift.Defs

import Mathlib.Topology.Baire.LocallyCompactRegular

/-!
# Topological Partitions, Symbolic Representations, and Markov Partitions

This module formalizes topological partitions of compact spaces equipped with group actions,
allowed patterns, the induced symbolic subshift
`PaperLib.Dynamics.TopologicalPartition.symbolicSubshift`, cylinder intersections, symbolic
representations, Markov partitions, Labbé's minimality criterion for symbolic representations,
the continuous equivariant factor map onto the base space, transfer of minimality and
aperiodicity, and the side-partition refinement embedding into a Wang shift under standard Lean
axioms.

## Main definitions

* `PaperLib.Dynamics.TopologicalPartition`: partition of a topological space `M` into pairwise
  disjoint open atoms `{P_i}_{i ∈ ι}` whose closures cover `M`.
* `PaperLib.Dynamics.TopologicalPartition.IsRegularOpen`: predicate asserting
  `interior (closure (P_i)) = P_i` for every atom.
* `PaperLib.Dynamics.TopologicalPartition.boundary` and
  `PaperLib.Dynamics.TopologicalPartition.orbitBoundary`: the union of atom frontiers and its
  orbit preimage under a group action.
* `PaperLib.Dynamics.TopologicalPartition.IsAllowedPattern` and
  `PaperLib.Dynamics.TopologicalPartition.symbolicSubshift`: allowed finite patterns and the
  symbolic subshift `𝒳_{𝒫, R}`.
* `PaperLib.Dynamics.TopologicalPartition.cylinderAt`,
  `PaperLib.Dynamics.TopologicalPartition.GivesSymbolicRepresentation`, and
  `PaperLib.Dynamics.TopologicalPartition.IsMarkovPartition`: cylinder intersections, unique
  point coding, and Markov partitions.
* `PaperLib.Dynamics.TopologicalPartition.canonicalCoding` and
  `PaperLib.Dynamics.TopologicalPartition.symbolicFactorMap`: canonical coding off boundary
  orbits and the continuous, equivariant, surjective factor map `𝒳_{𝒫, R} → M`.

## Main results

* `PaperLib.Dynamics.TopologicalPartition.dense_compl_orbitBoundary`: Baire residuality and
  density of the complement of the orbit boundary for finite partitions and countable actions.
* `PaperLib.Dynamics.TopologicalPartition.givesSymbolicRepresentation_of_isMinimal`: Labbé's
  minimality criterion ensuring a symbolic representation when an atom has trivial translation
  stabilizer.
* `PaperLib.Dynamics.TopologicalPartition.continuous_symbolicFactorMap`,
  `PaperLib.Dynamics.TopologicalPartition.surjective_symbolicFactorMap`, and
  `PaperLib.Dynamics.TopologicalPartition.injOn_symbolicFactorMap`: continuity, surjectivity,
  and injectivity off boundary orbits for the symbolic factor map.
* `PaperLib.Dynamics.TopologicalPartition.isMinimalSubshift_symbolicSubshift` and
  `PaperLib.Dynamics.TopologicalPartition.isAperiodicSubshift_symbolicSubshift`: inheritance of
  minimality and freeness from `(M, G)` to `𝒳_{𝒫, R}`.
* `PaperLib.Dynamics.TopologicalPartition.symbolicSubshift_le_wangShift`: inclusion
  `𝒳_{𝒫, R} ≤ Ω_T` when `𝒫` refines four shifted side partitions.

## References

* Roy Adler, *Symbolic dynamics and Markov partitions*, Bull. Amer. Math. Soc. **35** (1998),
  no. 1, 1–56, doi:10.1090/s0273-0979-98-00737-x.
* Rufus Bowen, *Markov partitions for Axiom A diffeomorphisms*, Amer. J. Math. **92** (1970),
  no. 3, 725–747, doi:10.2307/2373370.
* Ya. G. Sinai, *Markov partitions and C-diffeomorphisms*, Funct. Anal. Appl. **2** (1968),
  no. 1, 61–82, doi:10.1007/bf01075361.
* Sébastien Labbé, *Markov partitions for toral $\mathbb{Z}^2$-rotations featuring Jeandel–Rao
  Wang shift and model sets*, Ann. Henri Lebesgue **4** (2021), 283–324, doi:10.5802/ahl.73.
* Anatole Katok and Boris Hasselblatt, *Introduction to the Modern Theory of Dynamical Systems*,
  Cambridge University Press, 1995, doi:10.1017/cbo9780511809187.
* Douglas Lind and Brian Marcus, *An Introduction to Symbolic Dynamics and Coding*, Cambridge
  University Press, 1995, doi:10.1017/9781108899727.
* Michael Baake and Uwe Grimm, *Aperiodic Order. Vol. 1: A Mathematical Invitation*, Cambridge
  University Press, 2013, doi:10.1017/cbo9781139025256.

## Tags

symbolic dynamics, topological partition, symbolic representation, Markov partition, Wang shift,
minimal subshift, aperiodic subshift
-/

public section

noncomputable section

open Set Function _root_.SymbolicDynamics.FullShift PaperLib.SymbolicDynamics.FullShift

universe u v w

namespace PaperLib.Dynamics

/-! ### Topological partitions and boundaries -/

/-- A topological partition of a topological space `M` indexed by `ι` consists of pairwise disjoint
open sets whose closures cover `M`. -/
@[ext]
structure TopologicalPartition (M : Type u) (ι : Type v) [TopologicalSpace M] where
  /-- The open atoms of the partition. -/
  sets : ι → Set M
  /-- Every atom is open in `M`. -/
  isOpen_sets : ∀ i : ι, IsOpen (sets i)
  /-- Distinct atoms are pairwise disjoint. -/
  pairwise_disjoint : Pairwise (Disjoint on sets)
  /-- The closures of all atoms cover `M`. -/
  iUnion_closure_eq_univ : (⋃ i : ι, closure (sets i)) = Set.univ

namespace TopologicalPartition

section Boundary

variable {M : Type u} {ι : Type v} [TopologicalSpace M]

/-- A topological partition is regular open if each atom equals the interior of its closure. -/
class IsRegularOpen (P : TopologicalPartition M ι) : Prop where
  /-- Each atom equals `interior (closure (P.sets i))`. -/
  interior_closure_eq : ∀ i : ι, interior (closure (P.sets i)) = P.sets i

theorem isRegularOpen_iff {P : TopologicalPartition M ι} :
    IsRegularOpen P ↔ ∀ i : ι, interior (closure (P.sets i)) = P.sets i :=
  ⟨fun h ↦ h.interior_closure_eq, fun h ↦ ⟨h⟩⟩

/-- The boundary `Δ = ⋃ i, frontier (P.sets i)` of a topological partition. -/
def boundary (P : TopologicalPartition M ι) : Set M :=
  ⋃ i : ι, frontier (P.sets i)

theorem boundary_def (P : TopologicalPartition M ι) :
    P.boundary = ⋃ i : ι, frontier (P.sets i) := by
  rfl

theorem frontier_sets_eq (P : TopologicalPartition M ι) (i : ι) :
    frontier (P.sets i) = closure (P.sets i) \ P.sets i :=
  (P.isOpen_sets i).frontier_eq

theorem interior_frontier_sets (P : TopologicalPartition M ι) (i : ι) :
    interior (frontier (P.sets i)) = ∅ := by
  rw [eq_empty_iff_forall_notMem]
  intro x hx
  have hsub : interior (frontier (P.sets i)) ⊆ frontier (P.sets i) := interior_subset
  have hmem := hsub hx
  rw [frontier_sets_eq] at hmem
  have hdisj : Disjoint (interior (frontier (P.sets i))) (P.sets i) := by
    rw [disjoint_left]
    intro y hy hyi
    have := hsub hy
    rw [frontier_sets_eq] at this
    exact this.2 hyi
  exact ((hdisj.closure_right isOpen_interior).le_bot ⟨hx, hmem.1⟩).elim

private theorem interior_union_eq_empty_of_isClosed {F G : Set M}
    (hF : IsClosed F) (hF0 : interior F = ∅) (hG0 : interior G = ∅) :
    interior (F ∪ G) = ∅ := by
  rw [eq_empty_iff_forall_notMem]
  intro x hx
  have hsub : interior (F ∪ G) \ F ⊆ G := by
    rintro y ⟨hy, hyF⟩
    rcases interior_subset hy with hy1 | hy2
    · exact (hyF hy1).elim
    · exact hy2
  have hopen : IsOpen (interior (F ∪ G) \ F) := isOpen_interior.sdiff hF
  have hsubG : interior (F ∪ G) \ F ⊆ interior G := interior_maximal hsub hopen
  rw [hG0] at hsubG
  have hsubF : interior (F ∪ G) ⊆ interior F := by
    refine interior_maximal (fun y hy ↦ ?_) isOpen_interior
    by_contra hyF
    exact hsubG ⟨hy, hyF⟩
  rw [hF0] at hsubF
  exact hsubF hx

theorem isClosed_boundary [Finite ι] (P : TopologicalPartition M ι) :
    IsClosed P.boundary :=
  isClosed_iUnion_of_finite fun _ ↦ isClosed_frontier

theorem interior_boundary_eq_empty [Finite ι] (P : TopologicalPartition M ι) :
    interior P.boundary = ∅ := by
  cases nonempty_fintype ι
  classical
  have heq : P.boundary = ⋃ i ∈ (Finset.univ : Finset ι), frontier (P.sets i) := by
    simp [boundary]
  rw [heq]
  induction (Finset.univ : Finset ι) using Finset.induction_on with
  | empty => simp
  | @insert a s _ ih =>
    rw [Finset.set_biUnion_insert]
    exact interior_union_eq_empty_of_isClosed isClosed_frontier (P.interior_frontier_sets a) ih

theorem exists_unique_mem_sets_of_notMem_boundary (P : TopologicalPartition M ι) {x : M}
    (hx : x ∉ P.boundary) : ∃! i : ι, x ∈ P.sets i := by
  have hxuniv : x ∈ ⋃ i : ι, closure (P.sets i) := by
    rw [P.iUnion_closure_eq_univ]
    exact mem_univ x
  rcases mem_iUnion.mp hxuniv with ⟨i, hxi⟩
  have hnotfr : x ∉ frontier (P.sets i) := fun hfr ↦ hx (mem_iUnion.mpr ⟨i, hfr⟩)
  rw [frontier_sets_eq] at hnotfr
  have hmem : x ∈ P.sets i := by
    by_contra hnot
    exact hnotfr ⟨hxi, hnot⟩
  refine ⟨i, hmem, fun j hj ↦ ?_⟩
  by_contra hne
  exact (P.pairwise_disjoint hne).le_bot ⟨hj, hmem⟩

/-- The set `Δ_{𝒫, R}` of points whose `G`-orbit intersects `P.boundary`. -/
def orbitBoundary (G : Type w) [AddMonoid G] [AddAction G M]
    (P : TopologicalPartition M ι) : Set M :=
  ⋃ g : G, (g +ᵥ ·) ⁻¹' P.boundary

theorem orbitBoundary_def (G : Type w) [AddMonoid G] [AddAction G M]
    (P : TopologicalPartition M ι) :
    P.orbitBoundary G = ⋃ g : G, (g +ᵥ ·) ⁻¹' P.boundary := by
  rfl

theorem mem_orbitBoundary_iff {G : Type w} [AddMonoid G] [AddAction G M]
    {P : TopologicalPartition M ι} {x : M} :
    x ∈ P.orbitBoundary G ↔ ∃ g : G, g +ᵥ x ∈ P.boundary :=
  mem_iUnion

theorem dense_compl_orbitBoundary (G : Type w) [AddCommGroup G] [AddAction G M]
    [ContinuousConstVAdd G M] [CompactSpace M] [T2Space M] [Finite ι] [Countable G]
    (P : TopologicalPartition M ι) :
    Dense (P.orbitBoundary G)ᶜ := by
  have hcompl : (P.orbitBoundary G)ᶜ = ⋂ g : G, ((g +ᵥ ·) ⁻¹' P.boundary)ᶜ := by
    ext x
    simp [orbitBoundary]
  rw [hcompl]
  refine dense_iInter_of_isOpen
    (fun g ↦ (P.isClosed_boundary.preimage (continuous_const_vadd g)).isOpen_compl)
    (fun g ↦ ?_)
  rw [dense_iff_closure_eq, closure_compl, ← compl_empty, compl_inj_iff]
  have hpre : (g +ᵥ ·) ⁻¹' P.boundary = (Homeomorph.vadd g) ⁻¹' P.boundary := rfl
  rw [hpre, ← Homeomorph.preimage_interior, P.interior_boundary_eq_empty, preimage_empty]

theorem exists_unique_mem_sets_of_notMem_orbitBoundary {G : Type w} [AddMonoid G] [AddAction G M]
    (P : TopologicalPartition M ι) {x : M} (hx : x ∉ P.orbitBoundary G) (g : G) :
    ∃! i : ι, g +ᵥ x ∈ P.sets i :=
  P.exists_unique_mem_sets_of_notMem_boundary fun hmem ↦
    hx (mem_orbitBoundary_iff.mpr ⟨g, hmem⟩)

end Boundary

/-! ### Allowed patterns, symbolic subshift, and symbolic representations -/

section SymbolicDynamics

variable {M : Type u} {ι : Type v} {G : Type w} [TopologicalSpace M]

/-- A pattern `w : S → ι` on a finite subset `S : Finset G` is allowed for `(P, G)` if the
corresponding cylinder `⋂ k : S, (k +ᵥ ·) ⁻¹' P.sets (w k)` is nonempty. -/
class IsAllowedPattern (G : Type w) [AddMonoid G] [AddAction G M] (P : TopologicalPartition M ι)
    (S : Finset G) (w : S → ι) : Prop where
  /-- The cylinder of `w` is nonempty. -/
  nonempty : (⋂ k : S, (k.1 +ᵥ ·) ⁻¹' (P.sets (w k))).Nonempty

theorem isAllowedPattern_iff {G : Type w} [AddMonoid G] [AddAction G M]
    {P : TopologicalPartition M ι} {S : Finset G} {w : S → ι} :
    IsAllowedPattern G P S w ↔ (⋂ k : S, (k.1 +ᵥ ·) ⁻¹' (P.sets (w k))).Nonempty :=
  ⟨fun h ↦ h.nonempty, fun h ↦ ⟨h⟩⟩

/-- The symbolic subshift `𝒳_{𝒫, R} ⊆ ι^G` consisting of configurations whose shifted finite
restrictions are all allowed patterns. -/
def symbolicSubshift (G : Type w) [AddCommGroup G] [AddAction G M]
    [TopologicalSpace ι] [DiscreteTopology ι] (P : TopologicalPartition M ι) :
    Subshift ι G where
  carrier := {x : G → ι | ∀ (n : G) (S : Finset G),
    P.IsAllowedPattern G S (fun k ↦ shift n x k.1)}
  isClosed := by
    classical
    have heq : {x : G → ι | ∀ (n : G) (S : Finset G),
        P.IsAllowedPattern G S (fun k ↦ shift n x k.1)} =
        ⋂ (n : G) (S : Finset G),
          {x : G → ι | P.IsAllowedPattern G S (fun k ↦ shift n x k.1)} := by
      ext x
      simp
    rw [heq]
    refine isClosed_iInter fun n ↦ isClosed_iInter fun S ↦ ?_
    rw [← isOpen_compl_iff, isOpen_pi_iff]
    intro x hx
    refine ⟨S.image (n + ·), fun a ↦ ({x a} : Set ι),
      fun a _ ↦ ⟨isOpen_discrete _, mem_singleton _⟩, ?_⟩
    intro y hy
    have hagree : ∀ k : S, shift n y k.1 = shift n x k.1 := by
      intro k
      have hkmem : n + k.1 ∈ S.image (n + ·) := Finset.mem_image.mpr ⟨k.1, k.2, rfl⟩
      have hyk := hy (n + k.1) hkmem
      simpa [shift_apply, Set.mem_singleton_iff] using hyk
    have hfun : (fun k : S ↦ shift n y k.1) = (fun k : S ↦ shift n x k.1) :=
      funext hagree
    intro hallow
    have hallow' : P.IsAllowedPattern G S (fun k ↦ shift n y k.1) := hallow
    rw [hfun] at hallow'
    exact hx hallow'
  mapsTo m x hx n S := by
    have hshift : (fun k : S ↦ shift n (shift m x) k.1) =
        (fun k : S ↦ shift (m + n) x k.1) := by
      ext k
      simp [shift_apply, add_assoc]
    rw [hshift]
    exact hx (m + n) S

theorem symbolicSubshift_def (G : Type w) [AddCommGroup G] [AddAction G M]
    [TopologicalSpace ι] [DiscreteTopology ι]
    (P : TopologicalPartition M ι) :
    (P.symbolicSubshift G : Set (G → ι)) =
      {x : G → ι | ∀ (n : G) (S : Finset G),
        P.IsAllowedPattern G S (fun k ↦ shift n x k.1)} := by
  rfl

theorem mem_symbolicSubshift_iff {G : Type w} [AddCommGroup G] [AddAction G M]
    [TopologicalSpace ι] [DiscreteTopology ι]
    {P : TopologicalPartition M ι} {x : G → ι} :
    x ∈ P.symbolicSubshift G ↔ ∀ (n : G) (S : Finset G),
      P.IsAllowedPattern G S (fun k ↦ shift n x k.1) := by
  rfl

/-- The cylinder set `D_S(w) = ⋂ k ∈ S, (k +ᵥ ·) ⁻¹' P.sets (w k)` in `M`. -/
def cylinderAt (G : Type w) [AddMonoid G] [AddAction G M] (P : TopologicalPartition M ι)
    (S : Finset G) (w : G → ι) : Set M :=
  ⋂ k ∈ S, (k +ᵥ ·) ⁻¹' (P.sets (w k))

theorem cylinderAt_def (G : Type w) [AddMonoid G] [AddAction G M] (P : TopologicalPartition M ι)
    (S : Finset G) (w : G → ι) :
    P.cylinderAt G S w = ⋂ k ∈ S, (k +ᵥ ·) ⁻¹' (P.sets (w k)) := by
  rfl

theorem mem_cylinderAt_iff {G : Type w} [AddMonoid G] [AddAction G M] {P : TopologicalPartition M ι}
    {S : Finset G} {w : G → ι} {m : M} :
    m ∈ P.cylinderAt G S w ↔ ∀ k ∈ S, k +ᵥ m ∈ P.sets (w k) := by
  simp [cylinderAt]

theorem cylinderAt_anti {G : Type w} [AddMonoid G] [AddAction G M] (P : TopologicalPartition M ι)
    {S₁ S₂ : Finset G} (hS : S₁ ⊆ S₂) (w : G → ι) :
    P.cylinderAt G S₂ w ⊆ P.cylinderAt G S₁ w := by
  intro m hm
  rw [mem_cylinderAt_iff] at hm ⊢
  exact fun k hk ↦ hm k (hS hk)

theorem nonempty_cylinderAt_of_mem_symbolicSubshift [AddCommGroup G] [AddAction G M]
    [TopologicalSpace ι] [DiscreteTopology ι]
    {P : TopologicalPartition M ι} {w : G → ι} (hw : w ∈ P.symbolicSubshift G)
    (S : Finset G) :
    (P.cylinderAt G S w).Nonempty := by
  have hall := (mem_symbolicSubshift_iff.mp hw 0 S).nonempty
  rcases hall with ⟨m, hm⟩
  refine ⟨m, mem_cylinderAt_iff.mpr fun k hk ↦ ?_⟩
  have hmk := mem_iInter.mp hm ⟨k, hk⟩
  simpa [shift_apply] using hmk

theorem nonempty_iInter_closure_cylinderAt [AddCommGroup G] [AddAction G M]
    [CompactSpace M] [TopologicalSpace ι] [DiscreteTopology ι]
    {P : TopologicalPartition M ι} {w : G → ι} (hw : w ∈ P.symbolicSubshift G) :
    (⋂ S : Finset G, closure (P.cylinderAt G S w)).Nonempty := by
  classical
  refine IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed
    (fun S ↦ closure (P.cylinderAt G S w)) ?_ ?_ ?_ ?_
  · intro S₁ S₂
    refine ⟨S₁ ∪ S₂, ?_, ?_⟩
    · exact closure_mono (P.cylinderAt_anti Finset.subset_union_left w)
    · exact closure_mono (P.cylinderAt_anti Finset.subset_union_right w)
  · intro S
    exact (P.nonempty_cylinderAt_of_mem_symbolicSubshift hw S).closure
  · intro S
    exact isClosed_closure.isCompact
  · intro S
    exact isClosed_closure

/-- A topological partition `P` gives a symbolic representation of `(M, G)` if for every
`w ∈ P.symbolicSubshift G`, the intersection `⋂ S : Finset G, closure (P.cylinderAt G S w)`
consists of a unique point of `M`. -/
def GivesSymbolicRepresentation (G : Type w) [AddCommGroup G] [AddAction G M]
    [TopologicalSpace ι] [DiscreteTopology ι]
    (P : TopologicalPartition M ι) : Prop :=
  ∀ w ∈ P.symbolicSubshift G, ∃! m : M, m ∈ ⋂ S : Finset G, closure (P.cylinderAt G S w)

theorem givesSymbolicRepresentation_iff {G : Type w} [AddCommGroup G] [AddAction G M]
    [TopologicalSpace ι] [DiscreteTopology ι]
    {P : TopologicalPartition M ι} :
    P.GivesSymbolicRepresentation G ↔
      ∀ w ∈ P.symbolicSubshift G, ∃! m : M, m ∈ ⋂ S : Finset G, closure (P.cylinderAt G S w) := by
  rfl

/-- A topological partition `P` is a Markov partition if it gives a symbolic representation and its
symbolic subshift `P.symbolicSubshift G` is a shift of finite type. -/
class IsMarkovPartition (G : Type w) [AddCommGroup G] [AddAction G M]
    [TopologicalSpace ι] [DiscreteTopology ι] [Inhabited ι]
    (P : TopologicalPartition M ι) : Prop where
  /-- `P` gives a symbolic representation of `(M, G)`. -/
  givesSymbolicRepresentation : P.GivesSymbolicRepresentation G
  /-- `P.symbolicSubshift G` is a shift of finite type. -/
  isOfFiniteType : (P.symbolicSubshift G).IsOfFiniteType

theorem isMarkovPartition_iff {G : Type w} [AddCommGroup G] [AddAction G M]
    [TopologicalSpace ι] [DiscreteTopology ι] [Inhabited ι]
    {P : TopologicalPartition M ι} :
    P.IsMarkovPartition G ↔
      P.GivesSymbolicRepresentation G ∧ (P.symbolicSubshift G).IsOfFiniteType :=
  ⟨fun h ↦ ⟨h.givesSymbolicRepresentation, h.isOfFiniteType⟩, fun h ↦ ⟨h.1, h.2⟩⟩

end SymbolicDynamics

/-! ### Labbé's minimality criterion -/

section LabbeCriterion

/-- **Labbé's minimality criterion**: if a minimal translation action of `G` on a compact
Hausdorff topological abelian group `M` admits a regular-open topological partition `P` having at
least one atom `P.sets i₀` invariant only under the zero translation, then `P` gives a symbolic
representation of `(M, G)`. -/
theorem givesSymbolicRepresentation_of_isMinimal
    {M : Type u} {ι : Type v} {G : Type w}
    [AddCommGroup M] [TopologicalSpace M] [IsTopologicalAddGroup M]
    [CompactSpace M]
    [AddCommGroup G] [AddAction G M]
    [TopologicalSpace ι] [DiscreteTopology ι]
    (ρ : G →+ M) (hvadd : ∀ (g : G) (x : M), g +ᵥ x = ρ g + x)
    (hMin : AddAction.IsMinimal G M)
    (P : TopologicalPartition M ι) (hReg : P.IsRegularOpen)
    (i₀ : ι) (hStab : ∀ g : M, (∀ x ∈ P.sets i₀, x + g ∈ P.sets i₀) → g = 0) :
    P.GivesSymbolicRepresentation G := by
  intro w hw
  rcases P.nonempty_iInter_closure_cylinderAt hw with ⟨m₀, hm₀⟩
  refine ⟨m₀, hm₀, fun m₁ hm₁ ↦ ?_⟩
  have hshift_sub : ∀ (a b : M),
      a ∈ (⋂ S : Finset G, closure (P.cylinderAt G S w)) →
      b ∈ (⋂ S : Finset G, closure (P.cylinderAt G S w)) →
      ∀ x ∈ P.sets i₀, x + (b - a) ∈ P.sets i₀ := by
    intro a b ha hb
    have hsub_cl : (· + (b - a)) '' P.sets i₀ ⊆ closure (P.sets i₀) := by
      rintro _ ⟨x, hx, rfl⟩
      rw [mem_closure_iff]
      intro V hV hxV
      have hU : IsOpen (P.sets i₀ ∩ (· + (b - a)) ⁻¹' V) :=
        (P.isOpen_sets i₀).inter (hV.preimage (continuous_id.add continuous_const))
      rcases hU.exists_vadd_mem (M := G) a ⟨x, hx, hxV⟩ with ⟨g, hga, hgb⟩
      have hga' : ρ g + a ∈ P.sets i₀ := by rwa [hvadd] at hga
      have hgb'' : ρ g + b ∈ V := by
        have hgb' : (ρ g + a) + (b - a) ∈ V := by rwa [hvadd] at hgb
        rwa [add_assoc, add_sub_cancel] at hgb'
      have ha_g : ρ g + a ∈ closure (P.sets (w g)) := by
        have haS := mem_iInter.mp ha {g}
        have hcyl : P.cylinderAt G {g} w = (ρ g + ·) ⁻¹' (P.sets (w g)) := by
          ext y
          simp [cylinderAt, hvadd]
        rw [hcyl] at haS
        exact closure_mono (image_preimage_subset (ρ g + ·) (P.sets (w g)))
          (image_closure_subset_closure_image (continuous_const_add (ρ g)) ⟨a, haS, rfl⟩)
      have hwg : w g = i₀ := by
        by_contra hne
        have hdisj : Disjoint (P.sets i₀) (P.sets (w g)) := P.pairwise_disjoint (Ne.symm hne)
        rcases mem_closure_iff.mp ha_g (P.sets i₀) (P.isOpen_sets i₀) hga' with ⟨z, hz₀, hzg⟩
        exact hdisj.le_bot ⟨hz₀, hzg⟩
      have hb_g : ρ g + b ∈ closure (P.sets i₀) := by
        rw [← hwg]
        have hbS := mem_iInter.mp hb {g}
        have hcyl : P.cylinderAt G {g} w = (ρ g + ·) ⁻¹' (P.sets (w g)) := by
          ext y
          simp [cylinderAt, hvadd]
        rw [hcyl] at hbS
        exact closure_mono (image_preimage_subset (ρ g + ·) (P.sets (w g)))
          (image_closure_subset_closure_image (continuous_const_add (ρ g)) ⟨b, hbS, rfl⟩)
      rw [mem_closure_iff] at hb_g
      exact hb_g V hV hgb''
    have hopen_img : IsOpen ((· + (b - a)) '' P.sets i₀) :=
      (Homeomorph.addRight (b - a)).isOpenMap _ (P.isOpen_sets i₀)
    have hsub_int : (· + (b - a)) '' P.sets i₀ ⊆ interior (closure (P.sets i₀)) :=
      interior_maximal hsub_cl hopen_img
    rw [hReg.interior_closure_eq i₀] at hsub_int
    exact fun x hx ↦ hsub_int ⟨x, hx, rfl⟩
  have hdiff : m₀ - m₁ = 0 := hStab (m₀ - m₁) (hshift_sub m₁ m₀ hm₁ hm₀)
  exact (sub_eq_zero.mp hdiff).symm

end LabbeCriterion

/-! ### Canonical coding, factor map, and minimality/aperiodicity transfer -/

section FactorMap

variable {M : Type u} {ι : Type v} {G : Type w} [TopologicalSpace M]

/-- Canonical symbolic coding `SR(x) : G → ι` for a point `x ∉ P.orbitBoundary G`, assigning to
each `g : G` the unique atom index `i` such that `g +ᵥ x ∈ P.sets i`. -/
noncomputable def canonicalCoding (G : Type w) [AddMonoid G] [AddAction G M]
    (P : TopologicalPartition M ι) [Nonempty ι] (x : M) (g : G) : ι :=
  @dite _ (x ∉ P.orbitBoundary G) (Classical.propDecidable _)
    (fun hx ↦ Classical.choose (P.exists_unique_mem_sets_of_notMem_orbitBoundary hx g))
    (fun _ ↦ Classical.arbitrary ι)

theorem vadd_mem_sets_canonicalCoding {G : Type w} [AddMonoid G] [AddAction G M]
    (P : TopologicalPartition M ι) [Nonempty ι] {x : M} (hx : x ∉ P.orbitBoundary G) (g : G) :
    g +ᵥ x ∈ P.sets (P.canonicalCoding G x g) := by
  simp only [canonicalCoding, dite_eq_left hx]
  exact (Classical.choose_spec (P.exists_unique_mem_sets_of_notMem_orbitBoundary hx g)).1

theorem canonicalCoding_eq_of_vadd_mem {G : Type w} [AddMonoid G] [AddAction G M]
    (P : TopologicalPartition M ι) [Nonempty ι] {x : M} (hx : x ∉ P.orbitBoundary G)
    {g : G} {i : ι} (hmem : g +ᵥ x ∈ P.sets i) :
    P.canonicalCoding G x g = i :=
  (P.exists_unique_mem_sets_of_notMem_orbitBoundary hx g).unique
    (P.vadd_mem_sets_canonicalCoding hx g) hmem

theorem canonicalCoding_mem_symbolicSubshift [AddCommGroup G] [AddAction G M]
    [TopologicalSpace ι] [DiscreteTopology ι] [Nonempty ι]
    (P : TopologicalPartition M ι) {x : M} (hx : x ∉ P.orbitBoundary G) :
    P.canonicalCoding G x ∈ P.symbolicSubshift G := by
  rw [mem_symbolicSubshift_iff]
  intro n S
  refine ⟨⟨n +ᵥ x, mem_iInter.mpr fun k ↦ ?_⟩⟩
  have hmem := P.vadd_mem_sets_canonicalCoding hx (k.1 + n)
  simpa [shift_apply, add_comm n k.1, add_vadd] using hmem

theorem closure_range_canonicalCoding_eq [AddCommGroup G] [AddAction G M]
    [ContinuousConstVAdd G M] [TopologicalSpace ι] [DiscreteTopology ι] [Nonempty ι]
    (P : TopologicalPartition M ι) (hdense : Dense (P.orbitBoundary G)ᶜ) :
    closure (range fun x : ↑(P.orbitBoundary G)ᶜ ↦ P.canonicalCoding G x.1) =
      (P.symbolicSubshift G : Set (G → ι)) := by
  apply Subset.antisymm
  · refine (P.symbolicSubshift G).isClosed.closure_subset_iff.mpr ?_
    rintro _ ⟨x, rfl⟩
    exact P.canonicalCoding_mem_symbolicSubshift x.2
  · intro w hw
    rw [mem_closure_iff]
    intro U hU hwU
    rw [isOpen_pi_iff] at hU
    rcases hU w hwU with ⟨S, V, hVopen, hVsub⟩
    have hcyl_open : IsOpen (P.cylinderAt G S w) := by
      have heq : P.cylinderAt G S w = ⋂ k ∈ S, (k +ᵥ ·) ⁻¹' (P.sets (w k)) := rfl
      rw [heq]
      exact isOpen_biInter_finset fun k _ ↦ (P.isOpen_sets (w k)).preimage (continuous_const_vadd k)
    have hcyl_ne := P.nonempty_cylinderAt_of_mem_symbolicSubshift hw S
    rcases hdense.inter_open_nonempty (P.cylinderAt G S w) hcyl_open hcyl_ne with
      ⟨x, hx_cyl, hx_compl⟩
    refine ⟨P.canonicalCoding G x, hVsub ?_, ⟨⟨x, hx_compl⟩, rfl⟩⟩
    intro k hk
    have hkx : k +ᵥ x ∈ P.sets (w k) := (mem_cylinderAt_iff.mp hx_cyl) k hk
    rw [P.canonicalCoding_eq_of_vadd_mem hx_compl hkx]
    exact (hVopen k hk).2

/-- The factor map `f : 𝒳_{𝒫, R} → M` sending a symbolic configuration `w` to the unique point
in `⋂ S : Finset G, closure (P.cylinderAt G S w)`. -/
noncomputable def symbolicFactorMap (G : Type w) [AddCommGroup G] [AddAction G M]
    [TopologicalSpace ι] [DiscreteTopology ι]
    (P : TopologicalPartition M ι) (hRep : P.GivesSymbolicRepresentation G)
    (w : P.symbolicSubshift G) : M :=
  Classical.choose (hRep w.1 w.2)

theorem symbolicFactorMap_mem_iInter [AddCommGroup G] [AddAction G M]
    [TopologicalSpace ι] [DiscreteTopology ι]
    (P : TopologicalPartition M ι) (hRep : P.GivesSymbolicRepresentation G)
    (w : P.symbolicSubshift G) :
    P.symbolicFactorMap G hRep w ∈ ⋂ S : Finset G, closure (P.cylinderAt G S w.1) :=
  (Classical.choose_spec (hRep w.1 w.2)).1

theorem symbolicFactorMap_eq_of_mem_iInter [AddCommGroup G] [AddAction G M]
    [TopologicalSpace ι] [DiscreteTopology ι]
    (P : TopologicalPartition M ι) (hRep : P.GivesSymbolicRepresentation G)
    (w : P.symbolicSubshift G) {m : M}
    (hm : m ∈ ⋂ S : Finset G, closure (P.cylinderAt G S w.1)) :
    P.symbolicFactorMap G hRep w = m :=
  ((Classical.choose_spec (hRep w.1 w.2)).2 m hm).symm

/-- Equivariance of `symbolicFactorMap`: `f (σ^g w) = g +ᵥ f w`. -/
theorem symbolicFactorMap_shift [AddCommGroup G] [AddAction G M]
    [ContinuousConstVAdd G M] [TopologicalSpace ι] [DiscreteTopology ι]
    (P : TopologicalPartition M ι) (hRep : P.GivesSymbolicRepresentation G)
    (g : G) (w : P.symbolicSubshift G) :
    P.symbolicFactorMap G hRep ((P.symbolicSubshift G).restrictShift g w) =
      g +ᵥ P.symbolicFactorMap G hRep w := by
  classical
  refine P.symbolicFactorMap_eq_of_mem_iInter hRep ((P.symbolicSubshift G).restrictShift g w) ?_
  rw [mem_iInter]
  intro S
  have hf := mem_iInter.mp (P.symbolicFactorMap_mem_iInter hRep w) (S.image (g + ·))
  have himg : (g +ᵥ ·) '' P.cylinderAt G (S.image (g + ·)) w.1 ⊆
      P.cylinderAt G S (((P.symbolicSubshift G).restrictShift g w).1) := by
    rintro _ ⟨m, hm, rfl⟩
    rw [mem_cylinderAt_iff] at hm ⊢
    intro k hk
    have hgk := hm (g + k) (Finset.mem_image.mpr ⟨k, hk, rfl⟩)
    have hgk' : k +ᵥ (g +ᵥ m) ∈ P.sets (w.1 (g + k)) := by
      rw [← add_vadd, add_comm k g]
      exact hgk
    simpa [Subshift.coe_restrictShift, shift_apply] using hgk'
  exact closure_mono himg
    (image_closure_subset_closure_image (continuous_const_vadd g)
      ⟨P.symbolicFactorMap G hRep w, hf, rfl⟩)

/-- Continuity of `symbolicFactorMap` when `M` is compact Hausdorff. -/
theorem continuous_symbolicFactorMap [AddCommGroup G] [AddAction G M]
    [CompactSpace M]
    [TopologicalSpace ι] [DiscreteTopology ι]
    (P : TopologicalPartition M ι) (hRep : P.GivesSymbolicRepresentation G) :
    Continuous (P.symbolicFactorMap G hRep) := by
  classical
  rw [continuous_iff_continuousAt]
  intro w U hU
  rcases mem_nhds_iff.mp hU with ⟨V, hVU, hVopen, hwV⟩
  have hinter : (⋂ S : Finset G, closure (P.cylinderAt G S w.1)) ⊆ V := by
    intro m hm
    have heq := P.symbolicFactorMap_eq_of_mem_iInter hRep w hm
    rwa [← heq]
  have hcov : Vᶜ ⊆ ⋃ S : Finset G, (closure (P.cylinderAt G S w.1))ᶜ := by
    intro m hmV
    by_contra hnot
    simp only [mem_iUnion, mem_compl_iff, not_exists, Classical.not_not] at hnot
    exact hmV (hinter (mem_iInter.mpr hnot))
  rcases hVopen.isClosed_compl.isCompact.elim_finite_subcover
    (fun S : Finset G ↦ (closure (P.cylinderAt G S w.1))ᶜ)
    (fun _ ↦ isClosed_closure.isOpen_compl) hcov with ⟨ℱ, hℱ⟩
  let S₀ : Finset G := ℱ.biUnion id
  have hS₀_sub : closure (P.cylinderAt G S₀ w.1) ⊆ V := by
    intro m hm
    by_contra hmV
    have hmemU := hℱ hmV
    simp only [mem_iUnion, mem_compl_iff, exists_prop] at hmemU
    rcases hmemU with ⟨S, hSℱ, hnotS⟩
    exact hnotS (closure_mono (P.cylinderAt_anti (Finset.subset_biUnion_of_mem id hSℱ) w.1) hm)
  have hopen_cyl : IsOpen {w' : P.symbolicSubshift G | ∀ k ∈ S₀, w'.1 k = w.1 k} := by
    have heq : {w' : P.symbolicSubshift G | ∀ k ∈ S₀, w'.1 k = w.1 k} =
        Subtype.val ⁻¹' (cylinder S₀ w.1) := by
      ext w'
      simp [mem_cylinder]
    rw [heq]
    exact (isOpen_cylinder S₀ w.1).preimage continuous_subtype_val
  refine Filter.mem_map.mpr (Filter.mem_of_superset (hopen_cyl.mem_nhds fun _ _ ↦ rfl) ?_)
  intro w' hw'
  apply hVU
  apply hS₀_sub
  have hcyl_eq : P.cylinderAt G S₀ w'.1 = P.cylinderAt G S₀ w.1 := by
    ext m
    simp only [mem_cylinderAt_iff]
    exact forall₂_congr fun k hk ↦ by rw [hw' k hk]
  rw [← hcyl_eq]
  exact mem_iInter.mp (P.symbolicFactorMap_mem_iInter hRep w') S₀

theorem symbolicFactorMap_canonicalCoding [AddCommGroup G] [AddAction G M]
    [TopologicalSpace ι] [DiscreteTopology ι] [Nonempty ι]
    (P : TopologicalPartition M ι) (hRep : P.GivesSymbolicRepresentation G)
    {x : M} (hx : x ∉ P.orbitBoundary G) :
    P.symbolicFactorMap G hRep ⟨P.canonicalCoding G x, P.canonicalCoding_mem_symbolicSubshift hx⟩ =
      x := by
  refine P.symbolicFactorMap_eq_of_mem_iInter hRep _ (mem_iInter.mpr fun S ↦ subset_closure ?_)
  rw [mem_cylinderAt_iff]
  exact fun k _ ↦ P.vadd_mem_sets_canonicalCoding hx k

/-- Surjectivity of `symbolicFactorMap` when `M` is compact Hausdorff, `ι` is compact, and
`(P.orbitBoundary G)ᶜ` is dense in `M`. -/
theorem surjective_symbolicFactorMap [AddCommGroup G] [AddAction G M]
    [CompactSpace M] [T2Space M]
    [TopologicalSpace ι] [DiscreteTopology ι] [CompactSpace ι] [Nonempty ι]
    (P : TopologicalPartition M ι) (hRep : P.GivesSymbolicRepresentation G)
    (hdense : Dense (P.orbitBoundary G)ᶜ) :
    Function.Surjective (P.symbolicFactorMap G hRep) := by
  have hclosed : IsClosed (range (P.symbolicFactorMap G hRep)) :=
    (isCompact_range (P.continuous_symbolicFactorMap hRep)).isClosed
  have hsub : (P.orbitBoundary G)ᶜ ⊆ range (P.symbolicFactorMap G hRep) := by
    intro x hx
    exact ⟨⟨P.canonicalCoding G x, P.canonicalCoding_mem_symbolicSubshift hx⟩,
      P.symbolicFactorMap_canonicalCoding hRep hx⟩
  rw [← range_eq_univ, ← hclosed.closure_eq]
  exact eq_univ_of_univ_subset (hdense.closure_eq ▸ closure_mono hsub)

/-- `symbolicFactorMap` is injective on the preimage of `(P.orbitBoundary G)ᶜ`. -/
theorem injOn_symbolicFactorMap [AddCommGroup G] [AddAction G M]
    [ContinuousConstVAdd G M] [TopologicalSpace ι] [DiscreteTopology ι]
    (P : TopologicalPartition M ι) (hRep : P.GivesSymbolicRepresentation G) :
    Set.InjOn (P.symbolicFactorMap G hRep)
      {w : P.symbolicSubshift G | P.symbolicFactorMap G hRep w ∉ P.orbitBoundary G} := by
  intro w₁ hw₁ w₂ _hw₂ heq
  ext g
  have h1 : g +ᵥ P.symbolicFactorMap G hRep w₁ ∈ closure (P.sets (w₁.1 g)) := by
    rw [← P.symbolicFactorMap_shift hRep g w₁]
    have hmem := mem_iInter.mp
      (P.symbolicFactorMap_mem_iInter hRep ((P.symbolicSubshift G).restrictShift g w₁)) {0}
    simpa [cylinderAt, Subshift.coe_restrictShift, shift_apply] using hmem
  have h2 : g +ᵥ P.symbolicFactorMap G hRep w₁ ∈ closure (P.sets (w₂.1 g)) := by
    rw [heq, ← P.symbolicFactorMap_shift hRep g w₂]
    have hmem := mem_iInter.mp
      (P.symbolicFactorMap_mem_iInter hRep ((P.symbolicSubshift G).restrictShift g w₂)) {0}
    simpa [cylinderAt, Subshift.coe_restrictShift, shift_apply] using hmem
  have hnotbd : g +ᵥ P.symbolicFactorMap G hRep w₁ ∉ P.boundary :=
    fun hbd ↦ hw₁ (mem_orbitBoundary_iff.mpr ⟨g, hbd⟩)
  have hmem_of_cl : ∀ i : ι, g +ᵥ P.symbolicFactorMap G hRep w₁ ∈ closure (P.sets i) →
      g +ᵥ P.symbolicFactorMap G hRep w₁ ∈ P.sets i := by
    intro i hcl
    by_contra hnot
    apply hnotbd
    refine mem_iUnion.mpr ⟨i, ?_⟩
    rw [frontier_sets_eq]
    exact ⟨hcl, hnot⟩
  rcases P.exists_unique_mem_sets_of_notMem_orbitBoundary hw₁ g with ⟨i, _, hunique⟩
  exact (hunique (w₁.1 g) (hmem_of_cl _ h1)).trans (hunique (w₂.1 g) (hmem_of_cl _ h2)).symm

/-! ### Minimality and aperiodicity transfer -/

/-- If `(M, G)` is minimal and `(P.orbitBoundary G)ᶜ` is dense, then any topological partition `P`
giving a symbolic representation induces a minimal symbolic subshift `P.symbolicSubshift G`. -/
theorem isMinimalSubshift_symbolicSubshift [AddCommGroup G] [AddAction G M]
    [ContinuousConstVAdd G M] [CompactSpace M] [T2Space M] [Nonempty M]
    [TopologicalSpace ι] [DiscreteTopology ι] [CompactSpace ι] [Nonempty ι]
    (P : TopologicalPartition M ι) (hRep : P.GivesSymbolicRepresentation G)
    (hdense : Dense (P.orbitBoundary G)ᶜ) (hMin : AddAction.IsMinimal G M) :
    IsMinimalSubshift (P.symbolicSubshift G) := by
  rcases hdense.nonempty with ⟨x₀, hx₀⟩
  refine ⟨⟨P.canonicalCoding G x₀, P.canonicalCoding_mem_symbolicSubshift hx₀⟩, fun Y hYX ↦ ?_⟩
  by_cases hYne : (Y : Set (G → ι)).Nonempty
  · right
    let f := P.symbolicFactorMap G hRep
    have hf_cont : Continuous f := P.continuous_symbolicFactorMap hRep
    let S : Set M := f '' {w : P.symbolicSubshift G | w.1 ∈ Y}
    have hSne : S.Nonempty := by
      rcases hYne with ⟨y, hy⟩
      exact ⟨f ⟨y, hYX hy⟩, ⟨y, hYX hy⟩, hy, rfl⟩
    have hScomp : IsCompact S := by
      have hYcomp : IsCompact {w : P.symbolicSubshift G | w.1 ∈ Y} := by
        have heq : {w : P.symbolicSubshift G | w.1 ∈ Y} = Subtype.val ⁻¹' (Y : Set (G → ι)) := rfl
        rw [heq]
        exact IsClosed.isCompact (Y.isClosed.preimage continuous_subtype_val)
      exact hYcomp.image hf_cont
    have hSinv : ∀ g : G, (g +ᵥ ·) '' S ⊆ S := by
      rintro g _ ⟨_, ⟨w, hwY, rfl⟩, rfl⟩
      refine ⟨(P.symbolicSubshift G).restrictShift g w, Y.mapsTo g hwY, ?_⟩
      exact P.symbolicFactorMap_shift hRep g w
    have hSuniv : S = Set.univ := by
      rcases eq_empty_or_univ_of_vadd_invariant_closed (M := G) hScomp.isClosed hSinv with
        hemp | huniv
      · rw [hemp] at hSne
        simp at hSne
      · exact huniv
    have hrange_sub : (range fun x : ↑(P.orbitBoundary G)ᶜ ↦ P.canonicalCoding G x.1) ⊆
        (Y : Set (G → ι)) := by
      rintro _ ⟨⟨x, hx⟩, rfl⟩
      have hxS : x ∈ S := by rw [hSuniv]; exact mem_univ x
      rcases hxS with ⟨w, hwY, hfw⟩
      have hw_notbd : f w ∉ P.orbitBoundary G := by rwa [hfw]
      have hcod_notbd : f ⟨P.canonicalCoding G x, P.canonicalCoding_mem_symbolicSubshift hx⟩ ∉
          P.orbitBoundary G := by
        dsimp only [f]
        rw [P.symbolicFactorMap_canonicalCoding hRep hx]
        exact hx
      have heq_sub : w = ⟨P.canonicalCoding G x, P.canonicalCoding_mem_symbolicSubshift hx⟩ :=
        P.injOn_symbolicFactorMap hRep hw_notbd hcod_notbd
          (hfw.trans (P.symbolicFactorMap_canonicalCoding hRep hx).symm)
      have hval : w.1 = P.canonicalCoding G x := congrArg Subtype.val heq_sub
      dsimp only
      rwa [← hval]
    ext z
    refine ⟨fun hz ↦ hYX hz, fun hz ↦ ?_⟩
    have hz_cl : z ∈ closure (range fun x : ↑(P.orbitBoundary G)ᶜ ↦ P.canonicalCoding G x.1) := by
      rw [P.closure_range_canonicalCoding_eq hdense]
      exact hz
    exact Y.isClosed.closure_subset_iff.mpr hrange_sub hz_cl
  · left
    ext z
    exact ⟨fun hz ↦ (hYne ⟨z, hz⟩).elim, fun hz ↦ False.elim hz⟩

/-- If `G` acts freely on `M` and `P` gives a symbolic representation, then `P.symbolicSubshift G`
is aperiodic. -/
theorem isAperiodicSubshift_symbolicSubshift [AddCommGroup G] [AddAction G M]
    [ContinuousConstVAdd G M] [TopologicalSpace ι] [DiscreteTopology ι]
    (P : TopologicalPartition M ι) (hRep : P.GivesSymbolicRepresentation G)
    (hFree : ∀ (x : M) (g : G), g +ᵥ x = x → g = 0) :
    IsAperiodicSubshift (P.symbolicSubshift G) := by
  refine ⟨fun w hw g hg ↦ ?_⟩
  have hshift_sub : (P.symbolicSubshift G).restrictShift g ⟨w, hw⟩ = ⟨w, hw⟩ :=
    Subtype.ext hg
  have hfix : g +ᵥ P.symbolicFactorMap G hRep ⟨w, hw⟩ = P.symbolicFactorMap G hRep ⟨w, hw⟩ := by
    rw [← P.symbolicFactorMap_shift hRep g ⟨w, hw⟩, hshift_sub]
  exact hFree _ g hfix

end FactorMap

/-! ### Side-partition refinement and Wang shifts -/

section SidePartitions

variable {M : Type u} {V : Type v} {H : Type w} [TopologicalSpace M]

/-- If a topological partition `P` indexed by `WangTile V H` is supported on a finite protoset `T`
and refines right, top, left, and bottom side partitions satisfying `P_l(r) = (1, 0) +ᵥ P_r(r)` and
`P_b(t) = (0, 1) +ᵥ P_t(t)`, then `P.symbolicSubshift (ℤ × ℤ) ≤ wangProtosetShift T`. -/
theorem symbolicSubshift_le_wangShift
    [AddAction (ℤ × ℤ) M]
    [TopologicalSpace V] [TopologicalSpace H] [DiscreteTopology V] [DiscreteTopology H]
    (T : Finset (WangTile V H))
    (Pr Pl : TopologicalPartition M V) (Pt Pb : TopologicalPartition M H)
    (hPl : ∀ r : V, Pl.sets r = (((1 : ℤ), (0 : ℤ)) +ᵥ ·) '' (Pr.sets r))
    (hPb : ∀ t : H, Pb.sets t = (((0 : ℤ), (1 : ℤ)) +ᵥ ·) '' (Pt.sets t))
    (P : TopologicalPartition M (WangTile V H))
    (hsupp : ∀ t : WangTile V H, (P.sets t).Nonempty → t ∈ T)
    (href : ∀ t : WangTile V H,
      P.sets t ⊆ Pr.sets t.right ∩ Pt.sets t.top ∩ Pl.sets t.left ∩ Pb.sets t.bottom) :
    P.symbolicSubshift (ℤ × ℤ) ≤ wangProtosetShift T := by
  intro w hw
  rw [mem_wangProtosetShift_iff]
  have hzero : ∀ n : ℤ × ℤ, n + ((0 : ℤ), (0 : ℤ)) = n := fun ⟨a, b⟩ ↦ by simp
  refine ⟨fun n ↦ ?_, ⟨fun n ↦ ?_, fun n ↦ ?_⟩⟩
  · rcases (mem_symbolicSubshift_iff.mp hw n {0}).nonempty with ⟨m, hm⟩
    have hm0 := mem_iInter.mp hm ⟨0, Finset.mem_singleton_self 0⟩
    simp only [shift_apply, add_zero] at hm0
    exact hsupp (w n) ⟨(0 : ℤ × ℤ) +ᵥ m, hm0⟩
  · rcases (mem_symbolicSubshift_iff.mp hw n {((0 : ℤ), (0 : ℤ)), ((1 : ℤ), (0 : ℤ))}).nonempty with
      ⟨m, hm⟩
    have hm0 := mem_iInter.mp hm ⟨((0 : ℤ), (0 : ℤ)), by simp⟩
    have hm1 := mem_iInter.mp hm ⟨((1 : ℤ), (0 : ℤ)), by simp⟩
    simp only [shift_apply, hzero] at hm0 hm1
    have h0r : ((0 : ℤ), (0 : ℤ)) +ᵥ m ∈ Pr.sets (w n).right :=
      ((href (w n) hm0).1).1.1
    have h1l : ((1 : ℤ), (0 : ℤ)) +ᵥ m ∈ Pl.sets (w (n + ((1 : ℤ), (0 : ℤ)))).left :=
      ((href (w (n + ((1 : ℤ), (0 : ℤ)))) hm1).1).2
    have h1r : ((1 : ℤ), (0 : ℤ)) +ᵥ m ∈ Pl.sets (w n).right := by
      rw [hPl]
      refine ⟨((0 : ℤ), (0 : ℤ)) +ᵥ m, h0r, ?_⟩
      dsimp only
      rw [← add_vadd]
      have h10 : ((1 : ℤ), (0 : ℤ)) + ((0 : ℤ), (0 : ℤ)) = ((1 : ℤ), (0 : ℤ)) := by simp
      rw [h10]
    by_contra hne
    exact (Pl.pairwise_disjoint hne).le_bot ⟨h1r, h1l⟩
  · rcases (mem_symbolicSubshift_iff.mp hw n {((0 : ℤ), (0 : ℤ)), ((0 : ℤ), (1 : ℤ))}).nonempty with
      ⟨m, hm⟩
    have hm0 := mem_iInter.mp hm ⟨((0 : ℤ), (0 : ℤ)), by simp⟩
    have hm1 := mem_iInter.mp hm ⟨((0 : ℤ), (1 : ℤ)), by simp⟩
    simp only [shift_apply, hzero] at hm0 hm1
    have h0t : ((0 : ℤ), (0 : ℤ)) +ᵥ m ∈ Pt.sets (w n).top :=
      ((href (w n) hm0).1).1.2
    have h1b : ((0 : ℤ), (1 : ℤ)) +ᵥ m ∈ Pb.sets (w (n + ((0 : ℤ), (1 : ℤ)))).bottom :=
      (href (w (n + ((0 : ℤ), (1 : ℤ)))) hm1).2
    have h1t : ((0 : ℤ), (1 : ℤ)) +ᵥ m ∈ Pb.sets (w n).top := by
      rw [hPb]
      refine ⟨((0 : ℤ), (0 : ℤ)) +ᵥ m, h0t, ?_⟩
      dsimp only
      rw [← add_vadd]
      have h01 : ((0 : ℤ), (1 : ℤ)) + ((0 : ℤ), (0 : ℤ)) = ((0 : ℤ), (1 : ℤ)) := by simp
      rw [h01]
    by_contra hne
    exact (Pb.pairwise_disjoint hne).le_bot ⟨h1t, h1b⟩

end SidePartitions

end TopologicalPartition

end PaperLib.Dynamics
