module

public import PaperLib.Dynamics.TopologicalAnosovRigidity.Shadowing.Basic
public import PaperLib.Dynamics.TopologicalAnosovRigidity.Shadowing.BowenWalters
public import PaperLib.Dynamics.TopologicalAnosovRigidity.Shadowing.OneManifold

/-!
# Local Smale Brackets, Proper Topological Rectangles, and Markov Partitions

This module develops the geometric building blocks of Bowen–Sinai Markov partitions on metric
spaces: the `ε`-local Smale bracket `[x, y]_{f, ε}`, Smale bracket scale pairs `(ε, δ)` and their
existence on compact topological Anosov spaces, rectangular-band identities, rectangle slices, the
slice product homeomorphism `W^u_ε(f, p, R) × W^s_ε(f, p, R) ≃ₜ R`, interior closure under the
local Smale bracket, Markov partitions, transition relations, partition boundaries, dense `G_δ`
residual interior cores on Baire spaces, single-step interior plaque propagation, and nontrivial
positive full-shift cylinder and negative connected-identity witnesses.

## Main declarations

- `Dynamics.localBracket`, `Dynamics.IsSmaleBracketScale`,
  `Dynamics.IsTwoSidedExpansiveWith.exists_isSmaleBracketScale`,
  `Dynamics.IsTopologicalAnosov.exists_isSmaleBracketScale`: local Smale bracket, scale pairs,
  inversion duality, and existence on compact topological Anosov spaces.
- `Dynamics.rectStableSlice`, `Dynamics.rectUnstableSlice`, `Dynamics.IsMarkovRectangle`,
  `Dynamics.IsProperMarkovRectangle`, `Dynamics.IsMarkovRectangle.rectSliceProdHomeomorph`,
  `Dynamics.IsMarkovRectangle.localBracket_mem_interior`: rectangle slices, topological and proper
  rectangles, rectangular-band identities, slice product homeomorphism, and interior closure.
- `Dynamics.IsMarkovPartition`, `Dynamics.markovTransitionRel`, `Dynamics.markovPartitionBoundary`,
  `Dynamics.markovResidualCore`, `Dynamics.dense_markovResidualCore`,
  `Dynamics.IsMarkovPartition.apply_mem_interior_and_rectStableSlice`: Markov partitions,
  transition relations, partition boundaries, dense residual cores, and plaque propagation.
- `Dynamics.shiftZeroCylinder`, `Dynamics.isSmaleBracketScale_twoSidedShift_half`,
  `Dynamics.isMarkovPartition_shiftZeroCylinder`, `Dynamics.not_exists_isSmaleBracketScale_refl`,
  `Dynamics.not_isProperMarkovRectangle_singleton_refl`,
  `Dynamics.not_isMarkovRectangle_const_pair_twoSidedShift`,
  `Dynamics.not_isMarkovPartition_const_univ_twoSidedShift`: full-shift cylinder partition and
  connected-identity / shift non-witnesses.
-/

@[expose] public section

namespace Dynamics

open Filter Function Metric Set Topology

/-! ### 1. Local Smale bracket and Smale bracket scale pairs -/

section LocalSmaleBracket

variable {X : Type*} [MetricSpace X]

/-- The `ε`-local Smale bracket `[x, y]_{f, ε}` of `x` and `y` under `f : X ≃ₜ X`, choosing a
point in `W^s_ε(f, x) ∩ W^u_ε(f, y)` when nonempty and defaulting to `x` otherwise. -/
noncomputable def localBracket (f : X ≃ₜ X) (ε : ℝ) (x y : X) : X := by
  classical exact if h : (localStableSet f ε x ∩ localUnstableSet f ε y).Nonempty then h.some else x

lemma localBracket_def (f : X ≃ₜ X) (ε : ℝ) (x y : X) : localBracket f ε x y = by
    classical exact
      if h : (localStableSet f ε x ∩ localUnstableSet f ε y).Nonempty then h.some else x := rfl

/-- When `W^s_ε(f, x) ∩ W^u_ε(f, y)` is nonempty, `[x, y]_{f, ε}` belongs to that intersection. -/
theorem localBracket_mem_of_nonempty {f : X ≃ₜ X} {ε : ℝ} {x y : X}
    (h : (localStableSet f ε x ∩ localUnstableSet f ε y).Nonempty) :
    localBracket f ε x y ∈ localStableSet f ε x ∩ localUnstableSet f ε y := by
  classical rw [localBracket_def, dite_eq_left h]; exact h.some_mem

/-- Whenever `W^s_ε(f, x) ∩ W^u_ε(f, y)` is nonempty, `[x, y]_{f, ε} ∈ W^s_ε(f, x)`. -/
theorem mem_localStableSet_localBracket_of_nonempty {f : X ≃ₜ X} {ε : ℝ} {x y : X}
    (h : (localStableSet f ε x ∩ localUnstableSet f ε y).Nonempty) :
    localBracket f ε x y ∈ localStableSet f ε x := (localBracket_mem_of_nonempty h).1

/-- Whenever `W^s_ε(f, x) ∩ W^u_ε(f, y)` is nonempty, `[x, y]_{f, ε} ∈ W^u_ε(f, y)`. -/
theorem mem_localUnstableSet_localBracket_of_nonempty {f : X ≃ₜ X} {ε : ℝ} {x y : X}
    (h : (localStableSet f ε x ∩ localUnstableSet f ε y).Nonempty) :
    localBracket f ε x y ∈ localUnstableSet f ε y := (localBracket_mem_of_nonempty h).2

/-- If `W^s_ε(f, x) ∩ W^u_ε(f, y) = {z}`, then `z = [x, y]_{f, ε}`. -/
theorem eq_localBracket_of_inter_eq_singleton {f : X ≃ₜ X} {ε : ℝ} {x y z : X}
    (h : localStableSet f ε x ∩ localUnstableSet f ε y = {z}) : z = localBracket f ε x y := by
  have hmem := localBracket_mem_of_nonempty (h ▸ singleton_nonempty z)
  rwa [h, mem_singleton_iff, eq_comm] at hmem

/-- Unique intersection `∃! z, z ∈ W^s_ε(f, x) ∩ W^u_ε(f, y)` characterizes the intersection as
`{[x, y]_{f, ε}}`. -/
theorem localStableSet_inter_localUnstableSet_eq_singleton_of_unique {f : X ≃ₜ X} {ε : ℝ}
    {x y : X} (h : ∃! z : X, z ∈ localStableSet f ε x ∩ localUnstableSet f ε y) :
    localStableSet f ε x ∩ localUnstableSet f ε y = {localBracket f ε x y} := by
  obtain ⟨z, hz, huniq⟩ := h
  have hsingle : localStableSet f ε x ∩ localUnstableSet f ε y = {z} :=
    Set.ext fun w ↦ ⟨fun hw ↦ mem_singleton_iff.mpr (huniq w hw), fun hw ↦ hw.symm ▸ hz⟩
  rw [← eq_localBracket_of_inter_eq_singleton hsingle, hsingle]

private lemma localStableSet_symm_inter_localUnstableSet_symm (f : X ≃ₜ X) (ε : ℝ) (x y : X) :
    localStableSet f.symm ε x ∩ localUnstableSet f.symm ε y =
      localStableSet f ε y ∩ localUnstableSet f ε x := by
  rw [← localUnstableSet_eq_localStableSet_symm,
    localUnstableSet_eq_localStableSet_symm f.symm ε y, Homeomorph.symm_symm, Set.inter_comm]

private lemma localBracket_symm_of_nonempty {f : X ≃ₜ X} {ε : ℝ} {x y : X}
    (h : (localStableSet f ε y ∩ localUnstableSet f ε x).Nonempty) :
    localBracket f.symm ε x y = localBracket f ε y x := by
  classical
  have h' := (localStableSet_symm_inter_localUnstableSet_symm f ε x y) ▸ h
  simp only [localBracket_def, dite_eq_left h, dite_eq_left h']
  congr 1; exact localStableSet_symm_inter_localUnstableSet_symm f ε x y

/-- A pair `(ε, δ)` is a Smale bracket scale pair for `f : X ≃ₜ X` if `0 < δ ≤ ε`, every pair of
points within distance `< δ` has a unique intersection point in `W^s_ε(f, x) ∩ W^u_ε(f, y)`, and
`localBracket f ε` is continuous on `{p : X × X | dist p.1 p.2 < δ}`. -/
def IsSmaleBracketScale (f : X ≃ₜ X) (ε δ : ℝ) : Prop :=
  0 < δ ∧ δ ≤ ε ∧
    (∀ ⦃x y : X⦄, dist x y < δ → ∃! z : X, z ∈ localStableSet f ε x ∩ localUnstableSet f ε y) ∧
    ContinuousOn (fun p : X × X ↦ localBracket f ε p.1 p.2) {p : X × X | dist p.1 p.2 < δ}

lemma isSmaleBracketScale_def (f : X ≃ₜ X) (ε δ : ℝ) :
    IsSmaleBracketScale f ε δ = (0 < δ ∧ δ ≤ ε ∧
      (∀ ⦃x y : X⦄, dist x y < δ → ∃! z : X, z ∈ localStableSet f ε x ∩ localUnstableSet f ε y) ∧
      ContinuousOn (fun p : X × X ↦ localBracket f ε p.1 p.2) {p : X × X | dist p.1 p.2 < δ}) :=
  rfl

@[simp, grind =] lemma isSmaleBracketScale_iff {f : X ≃ₜ X} {ε δ : ℝ} :
    IsSmaleBracketScale f ε δ ↔ 0 < δ ∧ δ ≤ ε ∧
      (∀ ⦃x y : X⦄, dist x y < δ → ∃! z : X, z ∈ localStableSet f ε x ∩ localUnstableSet f ε y) ∧
      ContinuousOn (fun p : X × X ↦ localBracket f ε p.1 p.2) {p : X × X | dist p.1 p.2 < δ} :=
  Iff.rfl

/-- Positivity `0 < δ` of the bracket neighborhood radius in a Smale bracket scale pair. -/
theorem IsSmaleBracketScale.delta_pos {f : X ≃ₜ X} {ε δ : ℝ} (h : IsSmaleBracketScale f ε δ) :
    0 < δ := h.1

/-- Bound `δ ≤ ε` in a Smale bracket scale pair. -/
theorem IsSmaleBracketScale.delta_le {f : X ≃ₜ X} {ε δ : ℝ} (h : IsSmaleBracketScale f ε δ) :
    δ ≤ ε := h.2.1

/-- Positivity `0 < ε` of the plaque radius in a Smale bracket scale pair. -/
theorem IsSmaleBracketScale.eps_pos {f : X ≃ₜ X} {ε δ : ℝ} (h : IsSmaleBracketScale f ε δ) :
    0 < ε := h.delta_pos.trans_le h.delta_le

private lemma IsSmaleBracketScale.inter_eq_singleton {f : X ≃ₜ X} {ε δ : ℝ}
    (h : IsSmaleBracketScale f ε δ) {x y : X} (hxy : dist x y < δ) :
    localStableSet f ε x ∩ localUnstableSet f ε y = {localBracket f ε x y} :=
  localStableSet_inter_localUnstableSet_eq_singleton_of_unique (h.2.2.1 hxy)

/-- Under `IsSmaleBracketScale f ε δ` and `dist x y < δ`, `[x, y]_{f, ε} ∈ W^s_ε(f, x)`. -/
theorem IsSmaleBracketScale.mem_localStableSet {f : X ≃ₜ X} {ε δ : ℝ}
    (h : IsSmaleBracketScale f ε δ) {x y : X} (hxy : dist x y < δ) :
    localBracket f ε x y ∈ localStableSet f ε x :=
  (h.inter_eq_singleton hxy ▸ mem_singleton (localBracket f ε x y)).1

/-- Under `IsSmaleBracketScale f ε δ` and `dist x y < δ`, `[x, y]_{f, ε} ∈ W^u_ε(f, y)`. -/
theorem IsSmaleBracketScale.mem_localUnstableSet {f : X ≃ₜ X} {ε δ : ℝ}
    (h : IsSmaleBracketScale f ε δ) {x y : X} (hxy : dist x y < δ) :
    localBracket f ε x y ∈ localUnstableSet f ε y :=
  (h.inter_eq_singleton hxy ▸ mem_singleton (localBracket f ε x y)).2

/-- Characterization of `[x, y]_{f, ε}` when `dist x y < δ`. -/
theorem IsSmaleBracketScale.eq_localBracket_iff {f : X ≃ₜ X} {ε δ : ℝ}
    (h : IsSmaleBracketScale f ε δ) {x y z : X} (hxy : dist x y < δ) :
    z = localBracket f ε x y ↔ z ∈ localStableSet f ε x ∩ localUnstableSet f ε y := by
  rw [h.inter_eq_singleton hxy, mem_singleton_iff]

/-- Idempotence `[x, x]_{f, ε} = x` under `IsSmaleBracketScale f ε δ`. -/
theorem IsSmaleBracketScale.localBracket_self {f : X ≃ₜ X} {ε δ : ℝ}
    (h : IsSmaleBracketScale f ε δ) (x : X) : localBracket f ε x x = x :=
  ((h.eq_localBracket_iff (by simpa only [dist_self] using h.delta_pos)).mpr
    ⟨mem_localStableSet_self h.eps_pos.le x, mem_localUnstableSet_self h.eps_pos.le x⟩).symm

/-- If `dist x y < δ` and `x ∈ W^s_ε(f, y)`, then `[y, x]_{f, ε} = x`. -/
theorem IsSmaleBracketScale.localBracket_eq_left_of_mem_localStableSet {f : X ≃ₜ X} {ε δ : ℝ}
    (h : IsSmaleBracketScale f ε δ) {x y : X} (hxy : dist x y < δ)
    (hx : x ∈ localStableSet f ε y) : localBracket f ε y x = x :=
  ((h.eq_localBracket_iff (dist_comm x y ▸ hxy)).mpr
    ⟨hx, mem_localUnstableSet_self h.eps_pos.le x⟩).symm

/-- If `dist x y < δ` and `y ∈ W^u_ε(f, x)`, then `[x, y]_{f, ε} = x`. -/
theorem IsSmaleBracketScale.localBracket_eq_right_of_mem_localUnstableSet {f : X ≃ₜ X} {ε δ : ℝ}
    (h : IsSmaleBracketScale f ε δ) {x y : X} (hxy : dist x y < δ)
    (hy : y ∈ localUnstableSet f ε x) : localBracket f ε x y = x :=
  ((h.eq_localBracket_iff hxy).mpr
    ⟨mem_localStableSet_self h.eps_pos.le x, mem_localUnstableSet_comm.mp hy⟩).symm

/-- Pointwise continuity of `(x, y) ↦ [x, y]_{f, ε}` at any `(x, y)` with `dist x y < δ`. -/
theorem IsSmaleBracketScale.continuousAt_localBracket {f : X ≃ₜ X} {ε δ : ℝ}
    (h : IsSmaleBracketScale f ε δ) {x y : X} (hxy : dist x y < δ) :
    ContinuousAt (fun p : X × X ↦ localBracket f ε p.1 p.2) (x, y) :=
  h.2.2.2.continuousAt ((isOpen_lt (continuous_fst.dist continuous_snd) continuous_const).mem_nhds
    hxy)

/-- Inversion formula `[x, y]_{f⁻¹, ε} = [y, x]_{f, ε}` whenever `dist x y < δ`. -/
theorem IsSmaleBracketScale.localBracket_symm {f : X ≃ₜ X} {ε δ : ℝ}
    (h : IsSmaleBracketScale f ε δ) {x y : X} (hxy : dist x y < δ) :
    localBracket f.symm ε x y = localBracket f ε y x :=
  localBracket_symm_of_nonempty
    ⟨localBracket f ε y x, h.mem_localStableSet (dist_comm x y ▸ hxy),
      h.mem_localUnstableSet (dist_comm x y ▸ hxy)⟩

/-- Inversion symmetry: if `(ε, δ)` is a Smale bracket scale pair for `f`, then `(ε, δ)` is also a
Smale bracket scale pair for `f⁻¹`. -/
theorem IsSmaleBracketScale.symm {f : X ≃ₜ X} {ε δ : ℝ} (h : IsSmaleBracketScale f ε δ) :
    IsSmaleBracketScale f.symm ε δ := by
  refine ⟨h.delta_pos, h.delta_le, fun x y hxy ↦ ?_, ?_⟩
  · rw [localStableSet_symm_inter_localUnstableSet_symm]
    exact h.2.2.1 (dist_comm x y ▸ hxy)
  · have hswap : MapsTo Prod.swap {p : X × X | dist p.1 p.2 < δ} {p : X × X | dist p.1 p.2 < δ} :=
      fun p hp ↦ by simpa only [Set.mem_ofPred_eq, Prod.fst_swap, Prod.snd_swap, dist_comm] using hp
    exact (h.2.2.2.comp continuous_swap.continuousOn hswap).congr fun _ hp ↦ h.localBracket_symm hp

end LocalSmaleBracket

section CompactSmaleBracketScale

variable {M : Type*} [MetricSpace M] [CompactSpace M]

/-- **Existence of Smale bracket scale pairs on compact expansive spaces with canonical
coordinates**: if `f : M ≃ₜ M` is two-sided expansive with constant `c` and has canonical
coordinates on a compact metric space `M`, then for every `ε` with `0 < ε` and `2 * ε ≤ c` there
exists `δ` such that `IsSmaleBracketScale f ε δ`. -/
theorem IsTwoSidedExpansiveWith.exists_isSmaleBracketScale {c : ℝ} {f : M ≃ₜ M}
    (hf : IsTwoSidedExpansiveWith c f) (hcc : HasCanonicalCoordinates f) {ε : ℝ} (hε : 0 < ε)
    (h2ε : 2 * ε ≤ c) : ∃ δ : ℝ, IsSmaleBracketScale f ε δ := by
  obtain ⟨δ₀, hδ₀_pos, hcoord⟩ := hcc ε hε
  let δ : ℝ := min δ₀ ε
  have huniq : ∀ ⦃x y : M⦄, dist x y < δ →
      ∃! z : M, z ∈ localStableSet f ε x ∩ localUnstableSet f ε y := fun x y hxy ↦ by
    obtain ⟨z, hz⟩ := hcoord x y (hxy.trans_le (min_le_left δ₀ ε))
    exact ⟨z, hz, fun w hw ↦ hf.eq_of_mem_localStableSet_inter_localUnstableSet h2ε hw hz⟩
  refine ⟨δ, lt_min hδ₀_pos hε, min_le_right δ₀ ε, huniq, ?_⟩
  rw [continuousOn_iff_continuous_domRestrict, continuous_iff_seqContinuous]
  intro u q huq
  refine tendsto_of_subseq_tendsto fun ns hns ↦ ?_
  obtain ⟨z, -, ms, hms_mono, hms⟩ := isCompact_univ.tendsto_subseq
    (x := fun k : ℕ ↦ localBracket f ε (u (ns k)).1.1 (u (ns k)).1.2) (fun _ ↦ mem_univ _)
  have hu_sub : Tendsto (fun k : ℕ ↦ (u (ns (ms k))).1) atTop (nhds q.1) :=
    (continuous_subtype_val.continuousAt.tendsto.comp huq).comp (hns.comp hms_mono.tendsto_atTop)
  have hfst := continuous_fst.continuousAt.tendsto.comp hu_sub
  have hsnd := continuous_snd.continuousAt.tendsto.comp hu_sub
  have hz_mem : z ∈ localStableSet f ε q.1.1 ∩ localUnstableSet f ε q.1.2 :=
    ⟨fun n ↦ le_of_tendsto ((((f ^ (n : ℤ)).continuous.continuousAt.tendsto.comp hfst).dist
        ((f ^ (n : ℤ)).continuous.continuousAt.tendsto.comp hms)))
        (Eventually.of_forall fun k ↦ (localBracket_mem_of_nonempty
          (hcoord _ _ ((u (ns (ms k))).2.trans_le (min_le_left δ₀ ε)))).1 n),
      fun n ↦ le_of_tendsto ((((f ^ (-(n : ℤ))).continuous.continuousAt.tendsto.comp hsnd).dist
        ((f ^ (-(n : ℤ))).continuous.continuousAt.tendsto.comp hms)))
        (Eventually.of_forall fun k ↦ (localBracket_mem_of_nonempty
          (hcoord _ _ ((u (ns (ms k))).2.trans_le (min_le_left δ₀ ε)))).2 n)⟩
  have hz_eq : z = localBracket f ε q.1.1 q.1.2 := by
    have hsingle := localStableSet_inter_localUnstableSet_eq_singleton_of_unique (huniq q.2)
    rwa [hsingle, mem_singleton_iff] at hz_mem
  refine ⟨ms, ?_⟩
  change Tendsto (fun n : ℕ ↦ localBracket f ε (u (ns (ms n))).1.1 (u (ns (ms n))).1.2)
    atTop (nhds (localBracket f ε q.1.1 q.1.2))
  rwa [← hz_eq]

/-- On a compact metric space, if `f` is topological Anosov and two-sided expansive with constant
`c`, then for every `ε` with `0 < ε` and `2 * ε ≤ c` there exists `δ` with
`IsSmaleBracketScale f ε δ`. -/
theorem IsTopologicalAnosov.exists_isSmaleBracketScale {c : ℝ} {f : M ≃ₜ M}
    (hf : IsTopologicalAnosov f) (hexp : IsTwoSidedExpansiveWith c f) {ε : ℝ} (hε : 0 < ε)
    (h2ε : 2 * ε ≤ c) : ∃ δ : ℝ, IsSmaleBracketScale f ε δ :=
  hexp.exists_isSmaleBracketScale hf.hasTwoSidedShadowing.hasCanonicalCoordinates hε h2ε

end CompactSmaleBracketScale

/-! ### 2. Topological rectangles, rectangular-band algebra, slice product, and interior closure -/

section Rectangles

variable {X : Type*} [MetricSpace X]

/-- The rectangle stable slice `W^s_ε(f, x, R) := W^s_ε(f, x) ∩ R` of `R` through `x`. -/
def rectStableSlice (f : X ≃ₜ X) (ε : ℝ) (x : X) (R : Set X) : Set X := localStableSet f ε x ∩ R

lemma rectStableSlice_def (f : X ≃ₜ X) (ε : ℝ) (x : X) (R : Set X) :
    rectStableSlice f ε x R = localStableSet f ε x ∩ R := rfl

@[simp, grind =] lemma mem_rectStableSlice_iff {f : X ≃ₜ X} {ε : ℝ} {x y : X} {R : Set X} :
    y ∈ rectStableSlice f ε x R ↔ y ∈ localStableSet f ε x ∧ y ∈ R := Iff.rfl

/-- For `ε ≥ 0` and `x ∈ R`, `x` belongs to `rectStableSlice f ε x R`. -/
theorem mem_rectStableSlice_self {f : X ≃ₜ X} {ε : ℝ} (hε : 0 ≤ ε) {x : X} {R : Set X}
    (hx : x ∈ R) : x ∈ rectStableSlice f ε x R := ⟨mem_localStableSet_self hε x, hx⟩

/-- The rectangle unstable slice `W^u_ε(f, x, R) := W^u_ε(f, x) ∩ R` of `R` through `x`. -/
def rectUnstableSlice (f : X ≃ₜ X) (ε : ℝ) (x : X) (R : Set X) : Set X :=
  localUnstableSet f ε x ∩ R

lemma rectUnstableSlice_def (f : X ≃ₜ X) (ε : ℝ) (x : X) (R : Set X) :
    rectUnstableSlice f ε x R = localUnstableSet f ε x ∩ R := rfl

@[simp, grind =] lemma mem_rectUnstableSlice_iff {f : X ≃ₜ X} {ε : ℝ} {x y : X} {R : Set X} :
    y ∈ rectUnstableSlice f ε x R ↔ y ∈ localUnstableSet f ε x ∧ y ∈ R := Iff.rfl

/-- For `ε ≥ 0` and `x ∈ R`, `x` belongs to `rectUnstableSlice f ε x R`. -/
theorem mem_rectUnstableSlice_self {f : X ≃ₜ X} {ε : ℝ} (hε : 0 ≤ ε) {x : X} {R : Set X}
    (hx : x ∈ R) : x ∈ rectUnstableSlice f ε x R := ⟨mem_localUnstableSet_self hε x, hx⟩

/-- Rectangle unstable slices of `f` coincide with rectangle stable slices of `f⁻¹`. -/
theorem rectUnstableSlice_eq_rectStableSlice_symm (f : X ≃ₜ X) (ε : ℝ) (x : X) (R : Set X) :
    rectUnstableSlice f ε x R = rectStableSlice f.symm ε x R := by
  rw [rectUnstableSlice_def, rectStableSlice_def, localUnstableSet_eq_localStableSet_symm]

/-- Rectangle stable slices of `f` coincide with rectangle unstable slices of `f⁻¹`. -/
theorem rectStableSlice_eq_rectUnstableSlice_symm (f : X ≃ₜ X) (ε : ℝ) (x : X) (R : Set X) :
    rectStableSlice f ε x R = rectUnstableSlice f.symm ε x R := by
  rw [rectUnstableSlice_eq_rectStableSlice_symm, Homeomorph.symm_symm]

/-- A subset `R ⊆ X` is an `ε`-rectangle for `f : X ≃ₜ X` if for all `x, y ∈ R`, the plaque
intersection `W^s_ε(f, x) ∩ W^u_ε(f, y)` is nonempty and `[x, y]_{f, ε} ∈ R`. -/
def IsMarkovRectangle (f : X ≃ₜ X) (ε : ℝ) (R : Set X) : Prop :=
  ∀ ⦃x y : X⦄, x ∈ R → y ∈ R →
    (localStableSet f ε x ∩ localUnstableSet f ε y).Nonempty ∧ localBracket f ε x y ∈ R

lemma isMarkovRectangle_def (f : X ≃ₜ X) (ε : ℝ) (R : Set X) :
    IsMarkovRectangle f ε R = (∀ ⦃x y : X⦄, x ∈ R → y ∈ R →
      (localStableSet f ε x ∩ localUnstableSet f ε y).Nonempty ∧ localBracket f ε x y ∈ R) := rfl

@[simp, grind =] lemma isMarkovRectangle_iff {f : X ≃ₜ X} {ε : ℝ} {R : Set X} :
    IsMarkovRectangle f ε R ↔ ∀ ⦃x y : X⦄, x ∈ R → y ∈ R →
      (localStableSet f ε x ∩ localUnstableSet f ε y).Nonempty ∧ localBracket f ε x y ∈ R :=
  Iff.rfl

/-- Every `ε`-rectangle for `f` is also an `ε`-rectangle for `f⁻¹`. -/
theorem IsMarkovRectangle.symm {f : X ≃ₜ X} {ε : ℝ} {R : Set X} (hR : IsMarkovRectangle f ε R) :
    IsMarkovRectangle f.symm ε R := fun x y hx hy ↦
  ⟨(localStableSet_symm_inter_localUnstableSet_symm f ε x y) ▸ (hR hy hx).1,
    (localBracket_symm_of_nonempty (hR hy hx).1).symm ▸ (hR hy hx).2⟩

/-- A subset `R ⊆ X` is a proper `ε`-rectangle for `f : X ≃ₜ X` if `R` is closed, equals
`closure (interior R)`, and is an `ε`-rectangle for `f`. -/
def IsProperMarkovRectangle (f : X ≃ₜ X) (ε : ℝ) (R : Set X) : Prop :=
  IsClosed R ∧ closure (interior R) = R ∧ IsMarkovRectangle f ε R

lemma isProperMarkovRectangle_def (f : X ≃ₜ X) (ε : ℝ) (R : Set X) :
    IsProperMarkovRectangle f ε R =
      (IsClosed R ∧ closure (interior R) = R ∧ IsMarkovRectangle f ε R) := rfl

@[simp, grind =] lemma isProperMarkovRectangle_iff {f : X ≃ₜ X} {ε : ℝ} {R : Set X} :
    IsProperMarkovRectangle f ε R ↔
      IsClosed R ∧ closure (interior R) = R ∧ IsMarkovRectangle f ε R := Iff.rfl

/-- Every nonempty proper `ε`-rectangle has nonempty interior. -/
theorem IsProperMarkovRectangle.interior_nonempty {f : X ≃ₜ X} {ε : ℝ} {R : Set X}
    (hR : IsProperMarkovRectangle f ε R) (hne : R.Nonempty) : (interior R).Nonempty := by
  rwa [← closure_nonempty_iff, hR.2.1]

/-- The topological frontier of any proper `ε`-rectangle has empty interior. -/
theorem IsProperMarkovRectangle.interior_frontier_eq_empty {f : X ≃ₜ X} {ε : ℝ} {R : Set X}
    (hR : IsProperMarkovRectangle f ε R) : interior (frontier R) = ∅ := interior_frontier hR.1

/-- Every proper `ε`-rectangle for `f` is also a proper `ε`-rectangle for `f⁻¹`. -/
theorem IsProperMarkovRectangle.symm {f : X ≃ₜ X} {ε : ℝ} {R : Set X}
    (hR : IsProperMarkovRectangle f ε R) : IsProperMarkovRectangle f.symm ε R :=
  ⟨hR.1, hR.2.1, hR.2.2.symm⟩

/-- Idempotence `[x, x]_{f, ε} = x` for `x ∈ R` under two-sided `c`-expansivity (`2 * ε ≤ c`). -/
theorem IsMarkovRectangle.localBracket_self_of_mem {c ε : ℝ} {f : X ≃ₜ X} {R : Set X}
    (hR : IsMarkovRectangle f ε R) (hf : IsTwoSidedExpansiveWith c f) (h2ε : 2 * ε ≤ c)
    {x : X} (hx : x ∈ R) : localBracket f ε x x = x := by
  have hmem := localBracket_mem_of_nonempty (hR hx hx).1
  have hε0 : 0 ≤ ε := dist_nonneg.trans (hmem.1 0)
  exact hf.eq_of_mem_localStableSet_inter_localUnstableSet h2ε hmem
    ⟨mem_localStableSet_self hε0 x, mem_localUnstableSet_self hε0 x⟩

/-- Left rectangular-band law `[[x, y]_{f, ε}, z]_{f, ε} = [x, z]_{f, ε}` on `R` (`4 * ε ≤ c`). -/
theorem IsMarkovRectangle.localBracket_localBracket_left {c ε : ℝ} {f : X ≃ₜ X} {R : Set X}
    (hR : IsMarkovRectangle f ε R) (hf : IsTwoSidedExpansiveWith c f) (h4ε : 4 * ε ≤ c)
    {x y z : X} (hx : x ∈ R) (hy : y ∈ R) (hz : z ∈ R) :
    localBracket f ε (localBracket f ε x y) z = localBracket f ε x z := by
  let u : X := localBracket f ε x y
  let w : X := localBracket f ε u z
  have hu_mem := localBracket_mem_of_nonempty (hR hx hy).1
  have hw_mem := localBracket_mem_of_nonempty (hR (hR hx hy).2 hz).1
  have hxz_mem := localBracket_mem_of_nonempty (hR hx hz).1
  have hε0 : 0 ≤ ε := dist_nonneg.trans (hu_mem.1 0)
  have hw_2ε : w ∈ localStableSet f (2 * ε) x ∩ localUnstableSet f (2 * ε) z :=
    ⟨fun n ↦ by linarith [dist_triangle ((f ^ (n : ℤ)) x) ((f ^ (n : ℤ)) u) ((f ^ (n : ℤ)) w),
        hu_mem.1 n, hw_mem.1 n],
      localUnstableSet_mono (by linarith) z hw_mem.2⟩
  have hxz_2ε : localBracket f ε x z ∈ localStableSet f (2 * ε) x ∩ localUnstableSet f (2 * ε) z :=
    ⟨localStableSet_mono (by linarith) x hxz_mem.1,
      localUnstableSet_mono (by linarith) z hxz_mem.2⟩
  exact hf.eq_of_mem_localStableSet_inter_localUnstableSet (by linarith) hw_2ε hxz_2ε

/-- Right rectangular-band law `[x, [y, z]_{f, ε}]_{f, ε} = [x, z]_{f, ε}` on `R` (`4 * ε ≤ c`). -/
theorem IsMarkovRectangle.localBracket_localBracket_right {c ε : ℝ} {f : X ≃ₜ X} {R : Set X}
    (hR : IsMarkovRectangle f ε R) (hf : IsTwoSidedExpansiveWith c f) (h4ε : 4 * ε ≤ c)
    {x y z : X} (hx : x ∈ R) (hy : y ∈ R) (hz : z ∈ R) :
    localBracket f ε x (localBracket f ε y z) = localBracket f ε x z := by
  have hsymm := hR.symm.localBracket_localBracket_left (isTwoSidedExpansiveWith_symm_iff.mpr hf)
    h4ε hz hy hx
  rwa [localBracket_symm_of_nonempty (hR hy hz).1,
    localBracket_symm_of_nonempty (hR hx (hR hy hz).2).1,
    localBracket_symm_of_nonempty (hR hx hz).1] at hsymm

/-- Four-point band law `[[x, y]_{f, ε}, [z, w]_{f, ε}]_{f, ε} = [x, w]_{f, ε}` on `R`. -/
theorem IsMarkovRectangle.localBracket_pair {c ε : ℝ} {f : X ≃ₜ X} {R : Set X}
    (hR : IsMarkovRectangle f ε R) (hf : IsTwoSidedExpansiveWith c f) (h4ε : 4 * ε ≤ c)
    {x y z w : X} (hx : x ∈ R) (hy : y ∈ R) (hz : z ∈ R) (hw : w ∈ R) :
    localBracket f ε (localBracket f ε x y) (localBracket f ε z w) = localBracket f ε x w :=
  (hR.localBracket_localBracket_left hf h4ε hx hy (hR hz hw).2).trans
    (hR.localBracket_localBracket_right hf h4ε hx hz hw)

/-- **Rectangle slice product homeomorphism**: for an `ε`-rectangle `R` of strict diameter `< δ`
under two-sided `c`-expansivity (`4 * ε ≤ c`) and `IsSmaleBracketScale f ε δ`, and any `p ∈ R`,
`(x, y) ↦ [x, y]_{f, ε}` defines `W^u_ε(f, p, R) × W^s_ε(f, p, R) ≃ₜ R` with inverse
`w ↦ ([w, p]_{f, ε}, [p, w]_{f, ε})`. -/
noncomputable def IsMarkovRectangle.rectSliceProdHomeomorph {c ε δ : ℝ} {f : X ≃ₜ X} {R : Set X}
    (hR : IsMarkovRectangle f ε R) (hf : IsTwoSidedExpansiveWith c f)
    (hscale : IsSmaleBracketScale f ε δ) (h4ε : 4 * ε ≤ c)
    (hdiam : ∀ ⦃x y : X⦄, x ∈ R → y ∈ R → dist x y < δ) {p : X} (hp : p ∈ R) :
    (↥(rectUnstableSlice f ε p R) × ↥(rectStableSlice f ε p R)) ≃ₜ ↥R where
  toFun q := ⟨localBracket f ε q.1.1 q.2.1, (hR q.1.2.2 q.2.2.2).2⟩
  invFun w :=
    (⟨localBracket f ε w.1 p,
        ⟨mem_localUnstableSet_localBracket_of_nonempty (hR w.2 hp).1, (hR w.2 hp).2⟩⟩,
      ⟨localBracket f ε p w.1,
        ⟨mem_localStableSet_localBracket_of_nonempty (hR hp w.2).1, (hR hp w.2).2⟩⟩)
  left_inv q :=
    Prod.ext
      (Subtype.ext ((hR.localBracket_localBracket_left hf h4ε q.1.2.2 q.2.2.2 hp).trans
        (hscale.localBracket_eq_right_of_mem_localUnstableSet (hdiam q.1.2.2 hp)
          (mem_localUnstableSet_comm.mp q.1.2.1))))
      (Subtype.ext ((hR.localBracket_localBracket_right hf h4ε hp q.1.2.2 q.2.2.2).trans
        (hscale.localBracket_eq_left_of_mem_localStableSet (hdiam q.2.2.2 hp) q.2.2.1)))
  right_inv w :=
    Subtype.ext <| (hR.localBracket_pair hf h4ε w.2 hp hp w.2).trans (hscale.localBracket_self w.1)
  continuous_toFun :=
    Continuous.subtype_mk
      (hscale.2.2.2.comp_continuous
        ((continuous_subtype_val.comp continuous_fst).prodMk
          (continuous_subtype_val.comp continuous_snd))
        fun q ↦ hdiam q.1.2.2 q.2.2.2) _
  continuous_invFun :=
    Continuous.prodMk
      (Continuous.subtype_mk
        (hscale.2.2.2.comp_continuous (continuous_subtype_val.prodMk continuous_const)
          fun w ↦ hdiam w.2 hp) _)
      (Continuous.subtype_mk
        (hscale.2.2.2.comp_continuous (continuous_const.prodMk continuous_subtype_val)
          fun w ↦ hdiam hp w.2) _)

@[simp, grind =]
lemma IsMarkovRectangle.coe_rectSliceProdHomeomorph_apply {c ε δ : ℝ} {f : X ≃ₜ X} {R : Set X}
    (hR : IsMarkovRectangle f ε R) (hf : IsTwoSidedExpansiveWith c f)
    (hscale : IsSmaleBracketScale f ε δ) (h4ε : 4 * ε ≤ c)
    (hdiam : ∀ ⦃x y : X⦄, x ∈ R → y ∈ R → dist x y < δ) {p : X} (hp : p ∈ R)
    (q : ↥(rectUnstableSlice f ε p R) × ↥(rectStableSlice f ε p R)) :
    (hR.rectSliceProdHomeomorph hf hscale h4ε hdiam hp q : X) = localBracket f ε q.1.1 q.2.1 :=
  rfl

lemma IsMarkovRectangle.rectSliceProdHomeomorph_apply {c ε δ : ℝ} {f : X ≃ₜ X} {R : Set X}
    (hR : IsMarkovRectangle f ε R) (hf : IsTwoSidedExpansiveWith c f)
    (hscale : IsSmaleBracketScale f ε δ) (h4ε : 4 * ε ≤ c)
    (hdiam : ∀ ⦃x y : X⦄, x ∈ R → y ∈ R → dist x y < δ) {p : X} (hp : p ∈ R)
    (q : ↥(rectUnstableSlice f ε p R) × ↥(rectStableSlice f ε p R)) :
    hR.rectSliceProdHomeomorph hf hscale h4ε hdiam hp q =
      ⟨localBracket f ε q.1.1 q.2.1, (hR q.1.2.2 q.2.2.2).2⟩ := rfl

@[simp, grind =]
lemma IsMarkovRectangle.rectSliceProdHomeomorph_symm_apply {c ε δ : ℝ} {f : X ≃ₜ X} {R : Set X}
    (hR : IsMarkovRectangle f ε R) (hf : IsTwoSidedExpansiveWith c f)
    (hscale : IsSmaleBracketScale f ε δ) (h4ε : 4 * ε ≤ c)
    (hdiam : ∀ ⦃x y : X⦄, x ∈ R → y ∈ R → dist x y < δ) {p : X} (hp : p ∈ R) (w : ↥R) :
    (hR.rectSliceProdHomeomorph hf hscale h4ε hdiam hp).symm w =
      (⟨localBracket f ε w.1 p,
          ⟨mem_localUnstableSet_localBracket_of_nonempty (hR w.2 hp).1, (hR w.2 hp).2⟩⟩,
        ⟨localBracket f ε p w.1,
          ⟨mem_localStableSet_localBracket_of_nonempty (hR hp w.2).1, (hR hp w.2).2⟩⟩) := rfl

/-- **Interior closure under the local Smale bracket**: for an `ε`-rectangle `R` of strict diameter
`< δ` under two-sided `c`-expansivity (`4 * ε ≤ c`) and `IsSmaleBracketScale f ε δ`, whenever
`x ∈ interior R` and `y ∈ interior R`, `[x, y]_{f, ε} ∈ interior R`. -/
theorem IsMarkovRectangle.localBracket_mem_interior {c ε δ : ℝ} {f : X ≃ₜ X} {R : Set X}
    (hR : IsMarkovRectangle f ε R) (hf : IsTwoSidedExpansiveWith c f)
    (hscale : IsSmaleBracketScale f ε δ) (h4ε : 4 * ε ≤ c)
    (hdiam : ∀ ⦃x y : X⦄, x ∈ R → y ∈ R → dist x y < δ)
    {x y : X} (hx : x ∈ interior R) (hy : y ∈ interior R) :
    localBracket f ε x y ∈ interior R := by
  have hxR : x ∈ R := interior_subset hx
  have hyR : y ∈ R := interior_subset hy
  let u : X := localBracket f ε x y
  have huR : u ∈ R := (hR hxR hyR).2
  have hux_eq : localBracket f ε u x = x :=
    (hR.localBracket_localBracket_left hf h4ε hxR hyR hxR).trans (hscale.localBracket_self x)
  have hyu_eq : localBracket f ε y u = y :=
    (hR.localBracket_localBracket_right hf h4ε hyR hxR hyR).trans (hscale.localBracket_self y)
  have hcont₁ : ContinuousAt (fun w : X ↦ localBracket f ε w x) u :=
    ContinuousAt.comp (g := fun p : X × X ↦ localBracket f ε p.1 p.2) (f := fun w : X ↦ (w, x))
      (hscale.continuousAt_localBracket (hdiam huR hxR))
      (continuous_id.prodMk continuous_const).continuousAt
  have hcont₂ : ContinuousAt (fun w : X ↦ localBracket f ε y w) u :=
    ContinuousAt.comp (g := fun p : X × X ↦ localBracket f ε p.1 p.2) (f := fun w : X ↦ (y, w))
      (hscale.continuousAt_localBracket (hdiam hyR huR))
      (continuous_const.prodMk continuous_id).continuousAt
  refine mem_interior_iff_mem_nhds.mpr ?_
  filter_upwards [hcont₁.preimage_mem_nhds (hux_eq.symm ▸ isOpen_interior.mem_nhds hx),
    hcont₂.preimage_mem_nhds (hyu_eq.symm ▸ isOpen_interior.mem_nhds hy),
    Metric.isOpen_ball.mem_nhds (Metric.mem_ball.mpr (hdiam huR hxR)),
    Metric.isOpen_ball.mem_nhds (Metric.mem_ball.mpr (hdiam huR hyR))] with w hw₁ hw₂ hw₃ hw₄
  have hw'R : localBracket f ε w x ∈ R := interior_subset hw₁
  have hw''R : localBracket f ε y w ∈ R := interior_subset hw₂
  have hw_eq : w = localBracket f ε (localBracket f ε w x) (localBracket f ε y w) :=
    (hscale.eq_localBracket_iff (hdiam hw'R hw''R)).mpr
      ⟨mem_localStableSet_comm.mp (hscale.mem_localStableSet (Metric.mem_ball.mp hw₃)),
        mem_localUnstableSet_comm.mp
          (hscale.mem_localUnstableSet (dist_comm w y ▸ Metric.mem_ball.mp hw₄))⟩
  exact hw_eq ▸ (hR hw'R hw''R).2

end Rectangles

/-! ### 3. Markov partitions, transition relations, residual cores, and plaque propagation -/

section MarkovPartitions

variable {X : Type*} [MetricSpace X] {ι : Type*}

/-- An indexed family `R : ι → Set X` is a Markov partition for `f : X ≃ₜ X` at scale `ε` if
`0 < ε`, each `R i` is a nonempty proper `ε`-rectangle for `f`, `⋃ i, R i = Set.univ`, the open
cores `interior (R i)` are pairwise disjoint, and for all `x ∈ interior (R i) ∩ f⁻¹(interior (R j))`
the stable and unstable slices satisfy forward/backward plaque invariance. -/
def IsMarkovPartition (f : X ≃ₜ X) (ε : ℝ) (R : ι → Set X) : Prop :=
  0 < ε ∧ (∀ i, (R i).Nonempty ∧ IsProperMarkovRectangle f ε (R i)) ∧
    (⋃ i, R i) = Set.univ ∧ Pairwise (Function.onFun Disjoint fun i ↦ interior (R i)) ∧
    ∀ i j, ∀ x ∈ interior (R i) ∩ ⇑f ⁻¹' interior (R j),
      ⇑f '' rectStableSlice f ε x (R i) ⊆ rectStableSlice f ε (f x) (R j) ∧
        ⇑f.symm '' rectUnstableSlice f ε (f x) (R j) ⊆ rectUnstableSlice f ε x (R i)

lemma isMarkovPartition_def (f : X ≃ₜ X) (ε : ℝ) (R : ι → Set X) :
    IsMarkovPartition f ε R =
      (0 < ε ∧ (∀ i, (R i).Nonempty ∧ IsProperMarkovRectangle f ε (R i)) ∧
        (⋃ i, R i) = Set.univ ∧ Pairwise (Function.onFun Disjoint fun i ↦ interior (R i)) ∧
        ∀ i j, ∀ x ∈ interior (R i) ∩ ⇑f ⁻¹' interior (R j),
          ⇑f '' rectStableSlice f ε x (R i) ⊆ rectStableSlice f ε (f x) (R j) ∧
            ⇑f.symm '' rectUnstableSlice f ε (f x) (R j) ⊆ rectUnstableSlice f ε x (R i)) := rfl

@[simp, grind =] lemma isMarkovPartition_iff {f : X ≃ₜ X} {ε : ℝ} {R : ι → Set X} :
    IsMarkovPartition f ε R ↔
      0 < ε ∧ (∀ i, (R i).Nonempty ∧ IsProperMarkovRectangle f ε (R i)) ∧
        (⋃ i, R i) = Set.univ ∧ Pairwise (Function.onFun Disjoint fun i ↦ interior (R i)) ∧
        ∀ i j, ∀ x ∈ interior (R i) ∩ ⇑f ⁻¹' interior (R j),
          ⇑f '' rectStableSlice f ε x (R i) ⊆ rectStableSlice f ε (f x) (R j) ∧
            ⇑f.symm '' rectUnstableSlice f ε (f x) (R j) ⊆ rectUnstableSlice f ε x (R i) :=
  Iff.rfl

/-- Positivity `0 < ε` of the plaque scale in a Markov partition. -/
theorem IsMarkovPartition.eps_pos {f : X ≃ₜ X} {ε : ℝ} {R : ι → Set X}
    (h : IsMarkovPartition f ε R) : 0 < ε := h.1

/-- Nonemptiness of every rectangle `R i` in a Markov partition. -/
theorem IsMarkovPartition.nonempty {f : X ≃ₜ X} {ε : ℝ} {R : ι → Set X}
    (h : IsMarkovPartition f ε R) (i : ι) : (R i).Nonempty := (h.2.1 i).1

/-- Properness of every rectangle `R i` in a Markov partition. -/
theorem IsMarkovPartition.isProperMarkovRectangle {f : X ≃ₜ X} {ε : ℝ} {R : ι → Set X}
    (h : IsMarkovPartition f ε R) (i : ι) : IsProperMarkovRectangle f ε (R i) := (h.2.1 i).2

/-- Ambient covering identity `(⋃ i, R i) = Set.univ` of a Markov partition. -/
theorem IsMarkovPartition.iUnion_eq_univ {f : X ≃ₜ X} {ε : ℝ} {R : ι → Set X}
    (h : IsMarkovPartition f ε R) : (⋃ i, R i) = Set.univ := h.2.2.1

/-- Pairwise disjointness of the open rectangle interiors `interior (R i)`. -/
theorem IsMarkovPartition.pairwise_disjoint_interior {f : X ≃ₜ X} {ε : ℝ} {R : ι → Set X}
    (h : IsMarkovPartition f ε R) :
    Pairwise (Function.onFun Disjoint fun i ↦ interior (R i)) := h.2.2.2.1

/-- Inversion symmetry: every Markov partition for `f` at scale `ε` is also a Markov partition for
`f⁻¹` at scale `ε`. -/
theorem IsMarkovPartition.symm {f : X ≃ₜ X} {ε : ℝ} {R : ι → Set X}
    (h : IsMarkovPartition f ε R) : IsMarkovPartition f.symm ε R := by
  refine ⟨h.eps_pos, fun i ↦ ⟨h.nonempty i, (h.isProperMarkovRectangle i).symm⟩,
    h.iUnion_eq_univ, h.pairwise_disjoint_interior, fun i j y hy ↦ ?_⟩
  have hx : f.symm y ∈ interior (R j) ∩ ⇑f ⁻¹' interior (R i) :=
    ⟨hy.2, by simpa only [mem_preimage, f.apply_symm_apply] using hy.1⟩
  obtain ⟨h2, h1⟩ := h.2.2.2.2 j i (f.symm y) hx
  rw [f.apply_symm_apply, rectUnstableSlice_eq_rectStableSlice_symm,
    rectUnstableSlice_eq_rectStableSlice_symm] at h1
  rw [f.apply_symm_apply, rectStableSlice_eq_rectUnstableSlice_symm,
    rectStableSlice_eq_rectUnstableSlice_symm] at h2
  exact ⟨h1, by simpa only [Homeomorph.symm_symm] using h2⟩

/-- The Markov transition relation `T^∘_{f, R}(i, j)` recording whether `interior (R i)` intersects
`f⁻¹(interior (R j))`. -/
def markovTransitionRel (f : X ≃ₜ X) (R : ι → Set X) (i j : ι) : Prop :=
  (interior (R i) ∩ ⇑f ⁻¹' interior (R j)).Nonempty

lemma markovTransitionRel_def (f : X ≃ₜ X) (R : ι → Set X) (i j : ι) :
    markovTransitionRel f R i j = (interior (R i) ∩ ⇑f ⁻¹' interior (R j)).Nonempty := rfl

@[simp, grind =] lemma markovTransitionRel_iff {f : X ≃ₜ X} {R : ι → Set X} {i j : ι} :
    markovTransitionRel f R i j ↔ (interior (R i) ∩ ⇑f ⁻¹' interior (R j)).Nonempty := Iff.rfl

/-- Passing from `f` to `f⁻¹` transposes the Markov transition relation. -/
theorem markovTransitionRel_symm_iff {f : X ≃ₜ X} {R : ι → Set X} {i j : ι} :
    markovTransitionRel f.symm R i j ↔ markovTransitionRel f R j i :=
  ⟨fun ⟨y, hyi, hyj⟩ ↦ ⟨f.symm y, hyj, by simpa only [mem_preimage, f.apply_symm_apply] using hyi⟩,
    fun ⟨x, hxj, hxi⟩ ↦ ⟨f x, hxi, by simpa only [mem_preimage, f.symm_apply_apply] using hxj⟩⟩

/-- The partition boundary `∂R := ⋃ i, frontier (R i)` of an indexed family `R : ι → Set X`. -/
def markovPartitionBoundary (R : ι → Set X) : Set X := ⋃ i, frontier (R i)

lemma markovPartitionBoundary_def (R : ι → Set X) :
    markovPartitionBoundary R = ⋃ i, frontier (R i) := rfl

@[simp, grind =] lemma mem_markovPartitionBoundary_iff {R : ι → Set X} {x : X} :
    x ∈ markovPartitionBoundary R ↔ ∃ i, x ∈ frontier (R i) := mem_iUnion

/-- The residual interior core `X^∘_{f, R} := ⋂ n : ℤ, (f ^ n)⁻¹(⋃ i, interior (R i))` consisting
of points whose full bilateral `f`-orbits stay inside the union of open rectangle interiors. -/
def markovResidualCore (f : X ≃ₜ X) (R : ι → Set X) : Set X :=
  ⋂ n : ℤ, ⇑(f ^ n) ⁻¹' (⋃ i, interior (R i))

lemma markovResidualCore_def (f : X ≃ₜ X) (R : ι → Set X) :
    markovResidualCore f R = ⋂ n : ℤ, ⇑(f ^ n) ⁻¹' (⋃ i, interior (R i)) := rfl

@[simp, grind =] lemma mem_markovResidualCore_iff {f : X ≃ₜ X} {R : ι → Set X} {x : X} :
    x ∈ markovResidualCore f R ↔ ∀ n : ℤ, ∃ i, (f ^ n) x ∈ interior (R i) := by
  simp only [markovResidualCore_def, mem_iInter, mem_preimage, mem_iUnion]

/-- For any Markov partition `R`, `(⋃ i, interior (R i)) = (markovPartitionBoundary R)ᶜ`. -/
theorem iUnion_interior_eq_compl_markovPartitionBoundary
    {f : X ≃ₜ X} {ε : ℝ} {R : ι → Set X} (h : IsMarkovPartition f ε R) :
    (⋃ i, interior (R i)) = (markovPartitionBoundary R)ᶜ := by
  ext x; simp only [mem_iUnion, mem_compl_iff, mem_markovPartitionBoundary_iff]
  refine ⟨fun ⟨i, hxi⟩ ⟨j, hxj⟩ ↦ ?_, fun hx ↦ ?_⟩
  · have hxj_cl : x ∈ closure (interior (R j)) := by
      rw [(h.isProperMarkovRectangle j).2.1]
      exact ((h.isProperMarkovRectangle j).1.frontier_eq ▸ hxj).1
    obtain ⟨z, hzi, hzj⟩ := mem_closure_iff.mp hxj_cl (interior (R i)) isOpen_interior hxi
    have hij : i = j := by
      by_contra hne; exact Set.disjoint_left.mp (h.pairwise_disjoint_interior hne) hzi hzj
    subst hij; exact hxj.2 hxi
  · obtain ⟨i, hxi⟩ := mem_iUnion.mp (h.iUnion_eq_univ.symm ▸ mem_univ x)
    refine ⟨i, by_contra fun hnot ↦ hx ⟨i, ?_⟩⟩
    rw [(h.isProperMarkovRectangle i).1.frontier_eq]; exact ⟨hxi, hnot⟩

/-- When the index type `ι` is finite, `markovPartitionBoundary R` is closed. -/
theorem isClosed_markovPartitionBoundary [Finite ι] (R : ι → Set X) :
    IsClosed (markovPartitionBoundary R) := isClosed_iUnion_of_finite fun _ ↦ isClosed_frontier

/-- For a finite-index Markov partition, `markovPartitionBoundary R` has empty interior. -/
theorem interior_markovPartitionBoundary_eq_empty [Finite ι]
    {f : X ≃ₜ X} {ε : ℝ} {R : ι → Set X} (h : IsMarkovPartition f ε R) :
    interior (markovPartitionBoundary R) = ∅ :=
  (isClosed_markovPartitionBoundary R).isNowhereDense_iff.mp <| IsNowhereDense.iUnion fun i ↦
    isClosed_frontier.isNowhereDense_iff.mpr
      (h.isProperMarkovRectangle i).interior_frontier_eq_empty

/-- For a finite-index Markov partition, `⋃ i, interior (R i)` is dense in `X`. -/
theorem dense_iUnion_interior_of_isMarkovPartition [Finite ι]
    {f : X ≃ₜ X} {ε : ℝ} {R : ι → Set X} (h : IsMarkovPartition f ε R) :
    Dense (⋃ i, interior (R i)) := by
  rw [iUnion_interior_eq_compl_markovPartitionBoundary h, ← interior_eq_empty_iff_dense_compl]
  exact interior_markovPartitionBoundary_eq_empty h

/-- On a Baire metric space, `markovResidualCore f R` of any finite-index Markov partition is
dense in `X`. -/
theorem dense_markovResidualCore [BaireSpace X] [Finite ι]
    {f : X ≃ₜ X} {ε : ℝ} {R : ι → Set X} (h : IsMarkovPartition f ε R) :
    Dense (markovResidualCore f R) := by
  refine dense_iInter_of_isOpen
    (fun n : ℤ ↦ (isOpen_iUnion fun _ ↦ isOpen_interior).preimage (f ^ n).continuous)
    (fun n : ℤ ↦ dense_iff_inter_open.mpr fun U hU_open ⟨x, hxU⟩ ↦ ?_)
  obtain ⟨_, ⟨z, hzU, rfl⟩, hy_core⟩ :=
    dense_iff_inter_open.mp (dense_iUnion_interior_of_isMarkovPartition h) (⇑(f ^ n) '' U)
      ((f ^ n).isOpenMap U hU_open) ⟨(f ^ n) x, ⟨x, hxU, rfl⟩⟩
  exact ⟨z, hzU, hy_core⟩

/-- Forward invariance of `markovResidualCore f R` under `f`. -/
theorem mapsTo_markovResidualCore (f : X ≃ₜ X) (R : ι → Set X) :
    MapsTo (⇑f) (markovResidualCore f R) (markovResidualCore f R) := fun x hx ↦ by
  rw [mem_markovResidualCore_iff] at hx ⊢; intro n
  rw [show (f ^ n) (f x) = (f ^ (n + 1)) x by rw [homeomorph_zpow_add_apply, zpow_one]]
  exact hx (n + 1)

/-- Strict invariance of `markovResidualCore f R` under every integer iterate `f ^ m`. -/
theorem preimage_zpow_markovResidualCore (f : X ≃ₜ X) (R : ι → Set X) (m : ℤ) :
    ⇑(f ^ m) ⁻¹' markovResidualCore f R = markovResidualCore f R := by
  ext x; simp only [mem_preimage, mem_markovResidualCore_iff]
  refine ⟨fun hx n ↦ ?_, fun hx n ↦ ?_⟩
  · rw [show (f ^ n) x = (f ^ (n - m)) ((f ^ m) x) by
      rw [← homeomorph_zpow_add_apply, sub_add_cancel]]
    exact hx (n - m)
  · rw [← homeomorph_zpow_add_apply]; exact hx (n + m)

/-- Every `x ∈ markovResidualCore f R` of a Markov partition has, at each integer time `n : ℤ`, a
unique index `i : ι` with `(f ^ n) x ∈ interior (R i)`. -/
theorem existsUnique_mem_interior_of_mem_markovResidualCore
    {f : X ≃ₜ X} {ε : ℝ} {R : ι → Set X} (h : IsMarkovPartition f ε R)
    {x : X} (hx : x ∈ markovResidualCore f R) (n : ℤ) :
    ∃! i : ι, (f ^ n) x ∈ interior (R i) := by
  obtain ⟨i, hi⟩ := (mem_markovResidualCore_iff.mp hx) n
  exact ⟨i, hi, fun j hj ↦ by_contra fun hne ↦
    Set.disjoint_left.mp (h.pairwise_disjoint_interior hne) hj hi⟩

/-- **Single-step interior plaque propagation**: given `IsSmaleBracketScale f ε δ`, a Markov
partition `R` at scale `ε` of strict rectangle diameter `< δ`, and
`y ∈ interior (R i) ∩ f⁻¹(interior (R j))`, every `u ∈ interior (R i) ∩ W^s_ε(f, y, R i)` maps
forward to `f u ∈ interior (R j) ∩ W^s_ε(f, f y, R j)`. -/
theorem IsMarkovPartition.apply_mem_interior_and_rectStableSlice
    {ε δ : ℝ} {f : X ≃ₜ X} {R : ι → Set X}
    (hpart : IsMarkovPartition f ε R) (hscale : IsSmaleBracketScale f ε δ)
    (hdiam : ∀ i, ∀ ⦃x y : X⦄, x ∈ R i → y ∈ R i → dist x y < δ)
    {i j : ι} {y u : X} (hy : y ∈ interior (R i) ∩ ⇑f ⁻¹' interior (R j))
    (hu : u ∈ interior (R i) ∩ rectStableSlice f ε y (R i)) :
    f u ∈ interior (R j) ∩ rectStableSlice f ε (f y) (R j) := by
  have hslice := (hpart.2.2.2.2 i j y hy).1
  have hfu_slice : f u ∈ rectStableSlice f ε (f y) (R j) := hslice ⟨u, hu.2, rfl⟩
  refine ⟨?_, hfu_slice⟩
  have hfy_R : f y ∈ R j := interior_subset hy.2
  have hfu_R : f u ∈ R j := hfu_slice.2
  let V₀ : Set X := interior (R i) ∩ Metric.ball y ε
  have hfu_fV₀ : f u ∈ ⇑f '' V₀ :=
    ⟨u, ⟨hu.1, Metric.mem_ball.mpr
      (dist_comm y u ▸ (hdiam i (interior_subset hy.1) hu.2.2).trans_le hscale.delta_le)⟩, rfl⟩
  have hbr_fy_fu : localBracket f ε (f y) (f u) = f u :=
    hscale.localBracket_eq_left_of_mem_localStableSet (hdiam j hfu_R hfy_R) hfu_slice.1
  have hbr_fu_fy : localBracket f ε (f u) (f y) = f y :=
    hscale.localBracket_eq_left_of_mem_localStableSet (hdiam j hfy_R hfu_R)
      (mem_localStableSet_comm.mp hfu_slice.1)
  have hcont₁ : ContinuousAt (fun q : X ↦ localBracket f ε (f y) q) (f u) :=
    ContinuousAt.comp (g := fun p : X × X ↦ localBracket f ε p.1 p.2) (f := fun q : X ↦ (f y, q))
      (hscale.continuousAt_localBracket (hdiam j hfy_R hfu_R))
      (continuous_const.prodMk continuous_id).continuousAt
  have hcont₂ : ContinuousAt (fun q : X ↦ localBracket f ε q (f y)) (f u) :=
    ContinuousAt.comp (g := fun p : X × X ↦ localBracket f ε p.1 p.2) (f := fun q : X ↦ (q, f y))
      (hscale.continuousAt_localBracket (hdiam j hfu_R hfy_R))
      (continuous_id.prodMk continuous_const).continuousAt
  refine mem_interior_iff_mem_nhds.mpr ?_
  filter_upwards [hcont₁.preimage_mem_nhds
      (hbr_fy_fu.symm ▸ (f.isOpenMap V₀ (isOpen_interior.inter Metric.isOpen_ball)).mem_nhds
        hfu_fV₀),
    hcont₂.preimage_mem_nhds (hbr_fu_fy.symm ▸ isOpen_interior.mem_nhds hy.2),
    Metric.isOpen_ball.mem_nhds (Metric.mem_ball.mpr (hdiam j hfu_R hfy_R))] with q hq₁ hq₂ hq₃
  have hdist_q_fy : dist q (f y) < δ := Metric.mem_ball.mp hq₃
  have hdist_fy_q : dist (f y) q < δ := dist_comm q (f y) ▸ hdist_q_fy
  obtain ⟨w, hw_V₀, hfw_eq⟩ : ∃ w ∈ V₀, f w = localBracket f ε (f y) q := hq₁
  have hw_slice : w ∈ rectStableSlice f ε y (R i) := by
    refine ⟨fun n ↦ ?_, interior_subset hw_V₀.1⟩
    cases n with
    | zero =>
      simp only [Nat.cast_zero, zpow_zero, Homeomorph.one_apply]
      rw [dist_comm]; exact (Metric.mem_ball.mp hw_V₀.2).le
    | succ m =>
      have hstep : ∀ z : X, (f ^ ((m + 1 : ℕ) : ℤ)) z = (f ^ (m : ℤ)) (f z) := fun z ↦ by
        rw [Nat.cast_add, Nat.cast_one, homeomorph_zpow_add_apply, zpow_one]
      rw [hstep y, hstep w, hfw_eq]; exact hscale.mem_localStableSet hdist_fy_q m
  have hv_Rj : localBracket f ε (f y) q ∈ R j := (hslice ⟨w, hw_slice, hfw_eq⟩).2
  have hv'_Rj : localBracket f ε q (f y) ∈ R j := interior_subset hq₂
  have hq_eq : q = localBracket f ε (localBracket f ε q (f y)) (localBracket f ε (f y) q) :=
    (hscale.eq_localBracket_iff (hdiam j hv'_Rj hv_Rj)).mpr
      ⟨mem_localStableSet_comm.mp (hscale.mem_localStableSet hdist_q_fy),
        mem_localUnstableSet_comm.mp (hscale.mem_localUnstableSet hdist_fy_q)⟩
  exact hq_eq ▸ ((hpart.isProperMarkovRectangle j).2.2 hv'_Rj hv_Rj).2

end MarkovPartitions

/-! ### 4. Full-shift zero-cylinder Markov partition and connected-identity non-witnesses -/

section ShiftWitnesses

/-- The time-zero single-symbol cylinder `{ω : ℤ → A | ω 0 = a}` in the bilateral full shift. -/
def shiftZeroCylinder (A : Type*) (a : A) : Set (ℤ → A) := {ω : ℤ → A | ω 0 = a}

lemma shiftZeroCylinder_def (A : Type*) (a : A) :
    shiftZeroCylinder A a = {ω : ℤ → A | ω 0 = a} := rfl

@[simp, grind =] lemma mem_shiftZeroCylinder_iff {A : Type*} {a : A} {ω : ℤ → A} :
    ω ∈ shiftZeroCylinder A a ↔ ω 0 = a := Iff.rfl

section FullShiftPartition

variable (A : Type*) [TopologicalSpace A] [DiscreteTopology A]

attribute [local instance] twoSidedShiftMetricSpace

private lemma isClopen_shiftZeroCylinder (a : A) : IsClopen (shiftZeroCylinder A a) := by
  change IsClopen ((fun ω : ℤ → A ↦ ω 0) ⁻¹' ({a} : Set A))
  exact ⟨isClosed_singleton.preimage (continuous_apply 0),
    (isOpen_discrete ({a} : Set A)).preimage (continuous_apply 0)⟩

private lemma interior_shiftZeroCylinder (a : A) :
    interior (shiftZeroCylinder A a) = shiftZeroCylinder A a :=
  (isClopen_shiftZeroCylinder A a).isOpen.interior_eq

private lemma dist_twoSidedShift_le_half_iff {x y : ℤ → A} :
    dist x y ≤ (1 / 2 : ℝ) ↔ x 0 = y 0 := by
  let _ : MetricSpace (ℕ → A) := oneSidedShiftMetricSpace A
  let φ : (ℤ → A) → (ℕ → A) := fun z m ↦ z (intNatEquiv.symm m)
  have hd : dist x y = dist (φ x) (φ y) := rfl
  rw [hd, show (1 / 2 : ℝ) = (1 / 2 : ℝ) ^ 1 from (pow_one _).symm,
    ← PiNat.mem_cylinder_iff_dist_le, PiNat.mem_cylinder_iff]
  refine ⟨fun h ↦ by simpa only [φ, intNatEquiv_symm_zero] using h 0 zero_lt_one, fun h m hm ↦ ?_⟩
  obtain rfl : m = 0 := Nat.lt_one_iff.mp hm
  simpa only [φ, intNatEquiv_symm_zero] using h

private lemma mem_localStableSet_twoSidedShift_half_iff {x z : ℤ → A} :
    z ∈ localStableSet (twoSidedShift A) (1 / 2) x ↔ ∀ n : ℕ, z (n : ℤ) = x (n : ℤ) := by
  simp only [mem_localStableSet_iff, dist_twoSidedShift_le_half_iff, twoSidedShift_zpow_apply,
    zero_add, eq_comm]

private lemma mem_localUnstableSet_twoSidedShift_half_iff {y z : ℤ → A} :
    z ∈ localUnstableSet (twoSidedShift A) (1 / 2) y ↔
      ∀ n : ℕ, z (-(n : ℤ)) = y (-(n : ℤ)) := by
  simp only [mem_localUnstableSet_iff, dist_twoSidedShift_le_half_iff, twoSidedShift_zpow_apply,
    zero_add, eq_comm]

private lemma mem_inter_plaques_twoSidedShift_half_iff {x y w : ℤ → A} (h0 : x 0 = y 0) :
    w ∈ localStableSet (twoSidedShift A) (1 / 2) x ∩
        localUnstableSet (twoSidedShift A) (1 / 2) y ↔
      w = fun k : ℤ ↦ if 0 ≤ k then x k else y k := by
  rw [mem_inter_iff, mem_localStableSet_twoSidedShift_half_iff,
    mem_localUnstableSet_twoSidedShift_half_iff]
  refine ⟨fun hw ↦ funext fun k ↦ ?_, fun hw ↦ ?_⟩
  · cases k with
    | ofNat n => rw [Int.ofNat_eq_natCast, ite_eq_left (Nat.cast_nonneg n)]; exact hw.1 n
    | negSucc m => rw [ite_eq_right (by omega : ¬ (0 : ℤ) ≤ Int.negSucc m)]; exact hw.2 (m + 1)
  · subst hw; refine ⟨fun n ↦ ite_eq_left (Nat.cast_nonneg n), fun n ↦ ?_⟩
    cases n with
    | zero => simpa only [Nat.cast_zero, neg_zero, le_refl, ite_true] using h0
    | succ m => exact ite_eq_right (by omega : ¬ (0 : ℤ) ≤ -((m + 1 : ℕ) : ℤ))

private lemma localBracket_twoSidedShift_half_of_apply_zero_eq {x y : ℤ → A} (h0 : x 0 = y 0) :
    localBracket (twoSidedShift A) (1 / 2) x y = fun k : ℤ ↦ if 0 ≤ k then x k else y k :=
  (eq_localBracket_of_inter_eq_singleton
    (Set.ext fun _ ↦ (mem_inter_plaques_twoSidedShift_half_iff A h0).trans
      mem_singleton_iff.symm)).symm

/-- Over any discrete alphabet `A`, `(1 / 2, 1 / 2)` is a Smale bracket scale pair for
`twoSidedShift A`. -/
theorem isSmaleBracketScale_twoSidedShift_half :
    IsSmaleBracketScale (twoSidedShift A) (1 / 2) (1 / 2) := by
  refine ⟨by norm_num, le_rfl, fun x y hxy ↦ ?_, ?_⟩
  · have h0 := (dist_twoSidedShift_le_half_iff A).mp hxy.le
    exact ⟨fun k : ℤ ↦ if 0 ≤ k then x k else y k,
      (mem_inter_plaques_twoSidedShift_half_iff A h0).mpr rfl,
      fun w hw ↦ (mem_inter_plaques_twoSidedShift_half_iff A h0).mp hw⟩
  · have hcont : Continuous (fun p : (ℤ → A) × (ℤ → A) ↦
        fun k : ℤ ↦ if 0 ≤ k then p.1 k else p.2 k) :=
      continuous_pi fun k ↦ by
        by_cases hk : 0 ≤ k
        · rw [show (fun p : (ℤ → A) × (ℤ → A) ↦ if 0 ≤ k then p.1 k else p.2 k) = fun p ↦ p.1 k
            from funext fun _ ↦ ite_eq_left hk]
          exact (continuous_apply k).comp continuous_fst
        · rw [show (fun p : (ℤ → A) × (ℤ → A) ↦ if 0 ≤ k then p.1 k else p.2 k) = fun p ↦ p.2 k
            from funext fun _ ↦ ite_eq_right hk]
          exact (continuous_apply k).comp continuous_snd
    exact hcont.continuousOn.congr fun p hp ↦
      localBracket_twoSidedShift_half_of_apply_zero_eq A
        ((dist_twoSidedShift_le_half_iff A).mp hp.le)

/-- Over any discrete alphabet `A`, `shiftZeroCylinder A` is a clopen Markov partition for
`twoSidedShift A` at scale `1 / 2`. -/
theorem isMarkovPartition_shiftZeroCylinder :
    IsMarkovPartition (twoSidedShift A) (1 / 2) (shiftZeroCylinder A) := by
  refine ⟨by norm_num, fun a ↦ ⟨⟨fun _ ↦ a, rfl⟩, ?_⟩, ?_, ?_, fun a b x hx ↦ ?_⟩
  · refine ⟨(isClopen_shiftZeroCylinder A a).isClosed, ?_, fun u v hu hv ↦ ?_⟩
    · rw [interior_shiftZeroCylinder, (isClopen_shiftZeroCylinder A a).isClosed.closure_eq]
    · have h0 : u 0 = v 0 := hu.trans hv.symm
      refine ⟨⟨fun k : ℤ ↦ if 0 ≤ k then u k else v k,
        (mem_inter_plaques_twoSidedShift_half_iff A h0).mpr rfl⟩, ?_⟩
      rw [mem_shiftZeroCylinder_iff, localBracket_twoSidedShift_half_of_apply_zero_eq A h0]
      exact (ite_eq_left (le_refl (0 : ℤ))).trans (mem_shiftZeroCylinder_iff.mp hu)
  · ext ω; exact ⟨fun _ ↦ mem_univ ω, fun _ ↦ mem_iUnion.mpr ⟨ω 0, rfl⟩⟩
  · intro a b hab
    rw [Function.onFun, interior_shiftZeroCylinder, interior_shiftZeroCylinder]
    exact disjoint_left.mpr fun ω hωa hωb ↦ hab (hωa.symm.trans hωb)
  · rw [interior_shiftZeroCylinder, mem_inter_iff, mem_preimage, interior_shiftZeroCylinder,
      mem_shiftZeroCylinder_iff, mem_shiftZeroCylinder_iff, twoSidedShift_apply, zero_add] at hx
    refine ⟨?_, ?_⟩
    · rintro _ ⟨y, ⟨hys, -⟩, rfl⟩
      rw [mem_localStableSet_twoSidedShift_half_iff] at hys
      refine ⟨(mem_localStableSet_twoSidedShift_half_iff A).mpr fun n ↦ ?_, (hys 1).trans hx.2⟩
      have hstep := hys (n + 1); rw [Nat.cast_add, Nat.cast_one] at hstep; exact hstep
    · rintro _ ⟨y, ⟨hyu, -⟩, rfl⟩
      rw [mem_localUnstableSet_twoSidedShift_half_iff] at hyu
      refine ⟨(mem_localUnstableSet_twoSidedShift_half_iff A).mpr fun n ↦ ?_, ?_⟩
      · simpa only [twoSidedShift_symm_apply, twoSidedShift_apply,
          show -(n : ℤ) - 1 = -((n + 1 : ℕ) : ℤ) by omega,
          show -((n + 1 : ℕ) : ℤ) + 1 = -(n : ℤ) by omega] using hyu (n + 1)
      · rw [mem_shiftZeroCylinder_iff, twoSidedShift_symm_apply]
        simpa only [twoSidedShift_apply, Nat.cast_one, zero_sub, neg_add_cancel] using
          (hyu 1).trans hx.1

/-- On `twoSidedShift A`, every symbol pair `(a, b)` satisfies `markovTransitionRel`. -/
theorem markovTransitionRel_shiftZeroCylinder (a b : A) :
    markovTransitionRel (twoSidedShift A) (shiftZeroCylinder A) a b := by
  rw [markovTransitionRel_iff, interior_shiftZeroCylinder, interior_shiftZeroCylinder]
  exact ⟨fun k : ℤ ↦ if k = 0 then a else b, by simp [shiftZeroCylinder]⟩

end FullShiftPartition

private lemma not_isOpen_singleton_of_connectedSpace {M : Type*} [MetricSpace M] [ConnectedSpace M]
    [Nontrivial M] (x : M) : ¬ IsOpen ({x} : Set M) := fun hopen ↦ by
  obtain ⟨y, hy⟩ := exists_ne x
  rcases isClopen_iff.mp ⟨isClosed_singleton, hopen⟩ with hempty | huniv
  · exact singleton_ne_empty x hempty
  · exact hy (mem_singleton_iff.mp (huniv ▸ mem_univ y))

/-- On any nontrivial connected metric space `M`, `Homeomorph.refl M` admits no Smale bracket
scale pair `(ε, δ)`. -/
theorem not_exists_isSmaleBracketScale_refl {M : Type*} [MetricSpace M] [ConnectedSpace M]
    [Nontrivial M] (ε : ℝ) :
    ¬ ∃ δ : ℝ, IsSmaleBracketScale (Homeomorph.refl M) ε δ := by
  rintro ⟨δ, hscale⟩
  have hex_near : ∃ w : M, w ≠ Classical.arbitrary M ∧ dist (Classical.arbitrary M) w < δ := by
    by_contra! hall
    have hball : Metric.ball (Classical.arbitrary M) δ = {Classical.arbitrary M} :=
      Set.ext fun w ↦ ⟨fun hw ↦ by
        by_contra hne; linarith [Metric.mem_ball.mp hw, dist_comm w (Classical.arbitrary M),
          hall w hne],
        fun hwx ↦ by simpa only [mem_singleton_iff.mp hwx, Metric.mem_ball, dist_self]
          using hscale.delta_pos⟩
    exact not_isOpen_singleton_of_connectedSpace (Classical.arbitrary M)
      (hball ▸ Metric.isOpen_ball)
  obtain ⟨w, hwx, hdist⟩ := hex_near
  set x : M := Classical.arbitrary M
  have hrefl : Homeomorph.refl M = (1 : M ≃ₜ M) := rfl
  have hx_mem : x ∈ localStableSet (Homeomorph.refl M) ε x ∩
      localUnstableSet (Homeomorph.refl M) ε w :=
    ⟨mem_localStableSet_self hscale.eps_pos.le x, fun n ↦ by
      rw [hrefl, one_zpow, Homeomorph.one_apply, Homeomorph.one_apply, dist_comm]
      exact hdist.le.trans hscale.delta_le⟩
  have hw_mem : w ∈ localStableSet (Homeomorph.refl M) ε x ∩
      localUnstableSet (Homeomorph.refl M) ε w :=
    ⟨fun n ↦ by
        rw [hrefl, one_zpow, Homeomorph.one_apply, Homeomorph.one_apply]
        exact hdist.le.trans hscale.delta_le,
      mem_localUnstableSet_self hscale.eps_pos.le w⟩
  obtain ⟨_, -, huniq⟩ := hscale.2.2.1 hdist
  exact hwx ((huniq w hw_mem).trans (huniq x hx_mem).symm)

/-- On any nontrivial connected metric space `M`, no singleton `{x₀}` is a proper `ε`-rectangle
for `Homeomorph.refl M`. -/
theorem not_isProperMarkovRectangle_singleton_refl {M : Type*} [MetricSpace M] [ConnectedSpace M]
    [Nontrivial M] (ε : ℝ) (x₀ : M) :
    ¬ IsProperMarkovRectangle (Homeomorph.refl M) ε ({x₀} : Set M) := fun hprop ↦ by
  obtain ⟨y, hy⟩ := hprop.interior_nonempty (singleton_nonempty x₀)
  obtain rfl : y = x₀ := mem_singleton_iff.mp (interior_subset hy)
  exact not_isOpen_singleton_of_connectedSpace y
    ((Subset.antisymm interior_subset (singleton_subset_iff.mpr hy)) ▸ isOpen_interior)

/-- Non-vacuity witness: there exists a nontrivial compact metric space carrying a homeomorphism
with a Smale bracket scale pair and a finite clopen Markov partition (`twoSidedShift Bool` and
`shiftZeroCylinder Bool` at scale `1 / 2`). -/
theorem exists_nontrivial_isMarkovPartition :
    ∃ (M : Type) (_ : MetricSpace M) (ι : Type) (_ : Fintype ι), CompactSpace M ∧ Nontrivial M ∧
      Nontrivial ι ∧ ∃ f : M ≃ₜ M, ∃ R : ι → Set M,
        IsSmaleBracketScale f (1 / 2) (1 / 2) ∧ IsMarkovPartition f (1 / 2) R :=
  ⟨ℤ → Bool, twoSidedShiftMetricSpace Bool, Bool, inferInstance, inferInstance,
    ⟨fun _ ↦ false, fun _ ↦ true, fun h ↦ Bool.false_ne_true (congrFun h 0)⟩,
    inferInstance, twoSidedShift Bool, shiftZeroCylinder Bool,
    @isSmaleBracketScale_twoSidedShift_half Bool _ _,
    @isMarkovPartition_shiftZeroCylinder Bool _ _⟩

/-- Non-tautology witness: on `ℝ`, `Homeomorph.refl ℝ` admits no Smale bracket scale pair and `{0}`
is not a proper Markov rectangle. -/
theorem exists_nontrivial_not_isProperMarkovRectangle :
    ∃ (M : Type) (_ : MetricSpace M), ConnectedSpace M ∧ Nontrivial M ∧
      ∃ (f : M ≃ₜ M) (R : Set M), R.Nonempty ∧
        (∀ ε : ℝ, ¬ ∃ δ : ℝ, IsSmaleBracketScale f ε δ) ∧
        (∀ ε : ℝ, ¬ IsProperMarkovRectangle f ε R) :=
  ⟨ℝ, inferInstance, inferInstance, inferInstance, Homeomorph.refl ℝ, {(0 : ℝ)},
    singleton_nonempty 0, fun ε ↦ not_exists_isSmaleBracketScale_refl ε,
    fun ε ↦ not_isProperMarkovRectangle_singleton_refl ε 0⟩

/-- Negative witness for `Dynamics.IsMarkovRectangle`: on `twoSidedShift Bool`, the two-point set
of constant sequences fails rectangle bracket closure. -/
theorem not_isMarkovRectangle_const_pair_twoSidedShift :
    ¬ @IsMarkovRectangle _ (twoSidedShiftMetricSpace Bool) (twoSidedShift Bool) (1 / 2)
      {(fun _ : ℤ ↦ false), (fun _ : ℤ ↦ true)} := by
  let _ : MetricSpace (ℤ → Bool) := twoSidedShiftMetricSpace Bool
  intro hR
  obtain ⟨hne, hmem⟩ := hR (Or.inl rfl) (Or.inr rfl)
  obtain ⟨hzs, hzu⟩ := localBracket_mem_of_nonempty hne
  set z := localBracket (twoSidedShift Bool) (1 / 2) (fun _ : ℤ ↦ false) (fun _ : ℤ ↦ true)
  have hz0 : z 0 = false := by
    have h := (mem_localStableSet_twoSidedShift_half_iff Bool).mp hzs 0
    simpa [Nat.cast_zero] using h
  have hz_neg1 : z (-1) = true := by
    have h := (mem_localUnstableSet_twoSidedShift_half_iff Bool).mp hzu 1
    simpa using h
  rcases hmem with hzF | hzT
  · exact Bool.false_ne_true (hz_neg1.symm.trans (congrFun hzF (-1))).symm
  · exact Bool.false_ne_true (hz0.symm.trans (congrFun hzT 0))

/-- Negative witness for `Dynamics.IsMarkovPartition`: covering `ℤ → Bool` by two identical copies
of `Set.univ` violates disjointness of open interiors. -/
theorem not_isMarkovPartition_const_univ_twoSidedShift :
    ¬ @IsMarkovPartition (ℤ → Bool) (twoSidedShiftMetricSpace Bool) (Fin 2)
      (twoSidedShift Bool) (1 / 2) (fun _ : Fin 2 ↦ Set.univ) := by
  let _ : MetricSpace (ℤ → Bool) := twoSidedShiftMetricSpace Bool
  intro hP
  have hdisj := hP.pairwise_disjoint_interior (Fin.zero_ne_one : (0 : Fin 2) ≠ 1)
  rw [Function.onFun, interior_univ] at hdisj
  exact Set.disjoint_iff_forall_ne.mp hdisj
    (mem_univ (fun _ : ℤ ↦ false)) (mem_univ (fun _ : ℤ ↦ false)) rfl

end ShiftWitnesses

end Dynamics
