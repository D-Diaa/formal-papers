module

public import Mathlib.Order.Partition.Finpartition
public import Mathlib.Topology.MetricSpace.Defs
public import Mathlib.Topology.MetricSpace.Ultra.Basic

/-! # Equidistant Phylogenetic Trees, Ultrametrics, and Coarse Types

Equidistant phylogenetic trees on a finite taxon type `X` via laminar clade hierarchies, internal
node depths, and leaf height (`PhylogeneticTree.CladeEquidistantTree X`), the three-point condition
(`PhylogeneticTree.IsThreePoint`), the Semple–Steel correspondence, internal depth extrema
(`PhylogeneticTree.CladeEquidistantTree.minInnerDepth`,
`PhylogeneticTree.CladeEquidistantTree.maxInnerDepth`), and the coarse type partition
(`PhylogeneticTree.CladeEquidistantTree.coarseType`). External edges may be negative while internal
edges are strictly positive (`depth_strict_mono`).

## Main declarations

- `PhylogeneticTree.IsThreePoint`, `PhylogeneticTree.isThreePoint_iff_max_le`,
  `PhylogeneticTree.shiftDist`, `PhylogeneticTree.IsThreePoint.shiftDist`,
  `PhylogeneticTree.isThreePoint_iff_ultrametric_of_nonneg`,
  `PhylogeneticTree.IsThreePoint.toPseudoMetricSpace`,
  `PhylogeneticTree.IsThreePoint.toMetricSpace`,
  `PhylogeneticTree.IsThreePoint.toIsUltrametricDist`, `PhylogeneticTree.isThreePoint_dist`.
- `PhylogeneticTree.CladeEquidistantTree`, `PhylogeneticTree.CladeEquidistantTree.lca`,
  `PhylogeneticTree.CladeEquidistantTree.treeDist`,
  `PhylogeneticTree.CladeEquidistantTree.treeDist_isThreePoint`,
  `PhylogeneticTree.CladeEquidistantTree.maxProperSubclades`,
  `PhylogeneticTree.CladeEquidistantTree.maxProperSubcladesPartition`,
  `PhylogeneticTree.CladeEquidistantTree.IsBinary`,
  `PhylogeneticTree.CladeEquidistantTree.shiftHeight`,
  `PhylogeneticTree.CladeEquidistantTree.ofThreePoint`,
  `PhylogeneticTree.CladeEquidistantTree.equivThreePoint`,
  `PhylogeneticTree.CladeEquidistantTree.shiftSetoid`,
  `PhylogeneticTree.CladeEquidistantTree.distShiftSetoid`,
  `PhylogeneticTree.CladeEquidistantTree.shiftQuotEquiv`.
- `PhylogeneticTree.CladeEquidistantTree.nonRootInnerClades`,
  `PhylogeneticTree.CladeEquidistantTree.innerClades`,
  `PhylogeneticTree.CladeEquidistantTree.minInnerDepth`,
  `PhylogeneticTree.CladeEquidistantTree.maxInnerDepth`,
  `PhylogeneticTree.CladeEquidistantTree.coarseType`,
  `PhylogeneticTree.CladeEquidistantTree.coarseTypePartition`,
  `PhylogeneticTree.CladeEquidistantTree.le_coarseTypePartition`,
  `PhylogeneticTree.CladeEquidistantTree.eq_coarseType_of_treeDist_split`,
  `PhylogeneticTree.CladeEquidistantTree.parts_eq_coarseType_iff`.
- `PhylogeneticTree.CladeEquidistantTree.caterpillarFourTree`,
  `PhylogeneticTree.CladeEquidistantTree.caterpillarFourTree_height`,
  `PhylogeneticTree.CladeEquidistantTree.starTreeThree`,
  `PhylogeneticTree.CladeEquidistantTree.not_isThreePoint_pathThree`,
  `PhylogeneticTree.CladeEquidistantTree.exists_isThreePoint_neg_offDiag`. -/

@[expose] public section

open Finset

namespace PhylogeneticTree

/-! ### 1. Three-Point Condition, Shift Invariance, and Ultrametrics -/

section ThreePoint

/-- `d : X → X → ℝ` satisfies the *three-point condition* if it is symmetric, vanishes on the
diagonal, and on every distinct triple `a, b, c` the maximum of `{d a b, d a c, d b c}` is
attained at least twice (negative off-diagonal values allowed). -/
def IsThreePoint {X : Type*} (d : X → X → ℝ) : Prop :=
  (∀ a b, d a b = d b a) ∧ (∀ a, d a a = 0) ∧ ∀ a b c : X, a ≠ b → a ≠ c → b ≠ c →
    (d a b = max (d a b) (max (d a c) (d b c)) ∧ d a c = max (d a b) (max (d a c) (d b c))) ∨
    (d a b = max (d a b) (max (d a c) (d b c)) ∧ d b c = max (d a b) (max (d a c) (d b c))) ∨
    (d a c = max (d a b) (max (d a c) (d b c)) ∧ d b c = max (d a b) (max (d a c) (d b c)))

theorem isThreePoint_def {X : Type*} (d : X → X → ℝ) : IsThreePoint d =
    ((∀ a b, d a b = d b a) ∧ (∀ a, d a a = 0) ∧ ∀ a b c : X, a ≠ b → a ≠ c → b ≠ c →
      (d a b = max (d a b) (max (d a c) (d b c)) ∧ d a c = max (d a b) (max (d a c) (d b c))) ∨
      (d a b = max (d a b) (max (d a c) (d b c)) ∧ d b c = max (d a b) (max (d a c) (d b c))) ∨
      (d a c = max (d a b) (max (d a c) (d b c)) ∧ d b c = max (d a b) (max (d a c) (d b c)))) :=
  rfl

@[simp, grind =] theorem isThreePoint_iff {X : Type*} (d : X → X → ℝ) : IsThreePoint d ↔
    (∀ a b, d a b = d b a) ∧ (∀ a, d a a = 0) ∧ ∀ a b c : X, a ≠ b → a ≠ c → b ≠ c →
      (d a b = max (d a b) (max (d a c) (d b c)) ∧ d a c = max (d a b) (max (d a c) (d b c))) ∨
      (d a b = max (d a b) (max (d a c) (d b c)) ∧ d b c = max (d a b) (max (d a c) (d b c))) ∨
      (d a c = max (d a b) (max (d a c) (d b c)) ∧ d b c = max (d a b) (max (d a c) (d b c))) :=
  Iff.rfl

namespace IsThreePoint
variable {X : Type*} {d : X → X → ℝ}
theorem symm (hd : IsThreePoint d) (a b : X) : d a b = d b a := hd.1 a b

theorem diag (hd : IsThreePoint d) (a : X) : d a a = 0 := hd.2.1 a

/-- Strong triangle inequality on pairwise distinct triples from `IsThreePoint d`. -/
theorem max_le_of_ne (hd : IsThreePoint d) {a b c : X}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) : d a c ≤ max (d a b) (d b c) := by
  have hm : d a c ≤ max (d a b) (max (d a c) (d b c)) := (le_max_left _ _).trans (le_max_right _ _)
  rcases hd.2.2 a b c hab hac hbc with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, h2⟩
  · exact hm.trans (by rw [← h1]; exact le_max_left _ _)
  · exact hm.trans (by rw [← h1]; exact le_max_left _ _)
  · exact (h1.trans h2.symm).le.trans (le_max_right _ _)
end IsThreePoint

private lemma threePoint_of_max_le {X : Type*} {d : X → X → ℝ} (hsym : ∀ a b, d a b = d b a)
    (htri : ∀ a b c : X, a ≠ b → a ≠ c → b ≠ c → d a c ≤ max (d a b) (d b c))
    {a b c : X} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    (d a b = max (d a b) (max (d a c) (d b c)) ∧ d a c = max (d a b) (max (d a c) (d b c))) ∨
    (d a b = max (d a b) (max (d a c) (d b c)) ∧ d b c = max (d a b) (max (d a c) (d b c))) ∨
    (d a c = max (d a b) (max (d a c) (d b c)) ∧ d b c = max (d a b) (max (d a c) (d b c))) := by
  set m := max (d a b) (max (d a c) (d b c)); have h1 : d a b ≤ m := le_max_left _ _
  have h2 : d a c ≤ m := (le_max_left _ _).trans (le_max_right _ _)
  have h3 : d b c ≤ m := (le_max_right _ _).trans (le_max_right _ _)
  rcases max_choice (d a b) (max (d a c) (d b c)) with hm | hm
  · exact (le_max_iff.mp (hm.le.trans (by simpa [hsym c b] using htri a c b hac hab hbc.symm))).elim
      (fun h ↦ Or.inl ⟨hm.symm, le_antisymm h2 h⟩)
      fun h ↦ Or.inr (Or.inl ⟨hm.symm, le_antisymm h3 h⟩)
  · rcases max_choice (d a c) (d b c) with hm' | hm'
    · have hm2 : d a c = m := (hm.trans hm').symm
      exact (le_max_iff.mp (hm2.symm.le.trans (htri a b c hab hac hbc))).elim
        (fun h ↦ Or.inl ⟨le_antisymm h1 h, hm2⟩) fun h ↦ Or.inr (Or.inr ⟨hm2, le_antisymm h3 h⟩)
    · have hm3 : d b c = m := (hm.trans hm').symm
      have hle := htri b a c hab.symm hbc hac; rw [hsym b a] at hle
      exact (le_max_iff.mp (hm3.symm.le.trans hle)).elim
        (fun h ↦ Or.inr (Or.inl ⟨le_antisymm h1 h, hm3⟩))
        fun h ↦ Or.inr (Or.inr ⟨le_antisymm h2 h, hm3⟩)

/-- Equivalence between `IsThreePoint d` and the distinct-triple strong triangle inequality. -/
theorem isThreePoint_iff_max_le {X : Type*} (d : X → X → ℝ) :
    IsThreePoint d ↔ (∀ a b, d a b = d b a) ∧ (∀ a, d a a = 0) ∧
      (∀ a b c : X, a ≠ b → a ≠ c → b ≠ c → d a c ≤ max (d a b) (d b c)) :=
  ⟨fun hd ↦ ⟨hd.symm, hd.diag, fun _ _ _ hab hac hbc ↦ hd.max_le_of_ne hab hac hbc⟩,
    fun ⟨hs, hd, ht⟩ ↦ (isThreePoint_iff d).mpr ⟨hs, hd, fun _ _ _ ↦ threePoint_of_max_le hs ht⟩⟩

/-- Shift all off-diagonal values of `d` by `c : ℝ`, preserving `0` on the diagonal. -/
def shiftDist {X : Type*} [DecidableEq X] (d : X → X → ℝ) (c : ℝ) (a b : X) : ℝ :=
  if a = b then 0 else d a b + c

theorem shiftDist_def {X : Type*} [DecidableEq X] (d : X → X → ℝ) (c : ℝ) (a b : X) :
    shiftDist d c a b = if a = b then 0 else d a b + c := rfl

@[simp, grind =] theorem shiftDist_self {X : Type*} [DecidableEq X] (d : X → X → ℝ) (c : ℝ)
    (a : X) : shiftDist d c a a = 0 := by simp [shiftDist]

@[simp, grind =] theorem shiftDist_of_ne {X : Type*} [DecidableEq X] (d : X → X → ℝ) (c : ℝ)
    {a b : X} (hab : a ≠ b) : shiftDist d c a b = d a b + c := by simp [shiftDist, hab]

theorem shiftDist_zero {X : Type*} [DecidableEq X] {d : X → X → ℝ} (hdiag : ∀ a, d a a = 0) :
    shiftDist d 0 = d := by ext a b; by_cases hab : a = b <;> simp [hab, hdiag]

theorem shiftDist_shiftDist {X : Type*} [DecidableEq X] (d : X → X → ℝ) (c₁ c₂ : ℝ) :
    shiftDist (shiftDist d c₁) c₂ = shiftDist d (c₁ + c₂) := by
  ext a b; by_cases hab : a = b <;> simp [hab, add_assoc]

/-- `IsThreePoint` is invariant under shifting all off-diagonal distances by `c : ℝ`. -/
theorem IsThreePoint.shiftDist {X : Type*} [DecidableEq X] {d : X → X → ℝ}
    (hd : IsThreePoint d) (c : ℝ) : IsThreePoint (PhylogeneticTree.shiftDist d c) := by
  rw [isThreePoint_iff_max_le]
  refine ⟨fun a b ↦ ?_, fun a ↦ shiftDist_self d c a, fun a b c' hab hac hbc ↦ ?_⟩
  · by_cases hab : a = b <;> simp [hab, Ne.symm, hd.symm a b]
  · simp only [shiftDist_of_ne _ _ hab, shiftDist_of_ne _ _ hac, shiftDist_of_ne _ _ hbc,
      max_add_add_right]; have hle := hd.max_le_of_ne hab hac hbc; gcongr

theorem isThreePoint_shiftDist_iff {X : Type*} [DecidableEq X] (d : X → X → ℝ) (c : ℝ)
    (hdiag : ∀ a, d a a = 0) : IsThreePoint (shiftDist d c) ↔ IsThreePoint d :=
  ⟨fun h ↦ by have h0 := h.shiftDist (-c); rwa [shiftDist_shiftDist, add_neg_cancel,
    shiftDist_zero hdiag] at h0, fun hd ↦ hd.shiftDist c⟩

theorem IsThreePoint.triangle_max_of_nonneg {X : Type*} {d : X → X → ℝ} (hd : IsThreePoint d)
    (hnn : ∀ a b, 0 ≤ d a b) (a b c : X) : d a c ≤ max (d a b) (d b c) := by
  by_cases hab : a = b; · subst hab; simp
  by_cases hac : a = c; · subst hac; rw [hd.diag]; exact le_max_of_le_left (hnn a b)
  by_cases hbc : b = c; · subst hbc; simp
  exact hd.max_le_of_ne hab hac hbc

/-- For nonnegative symmetric functions vanishing on the diagonal, `IsThreePoint` is equivalent
to the unrestricted ultrametric inequality. -/
theorem isThreePoint_iff_ultrametric_of_nonneg {X : Type*} {d : X → X → ℝ}
    (hsym : ∀ a b, d a b = d b a) (hdiag : ∀ a, d a a = 0) (hnn : ∀ a b, 0 ≤ d a b) :
    IsThreePoint d ↔ ∀ a b c : X, d a c ≤ max (d a b) (d b c) :=
  ⟨fun hd ↦ hd.triangle_max_of_nonneg hnn,
    fun htri ↦ (isThreePoint_iff_max_le d).mpr ⟨hsym, hdiag, fun a b c _ _ _ ↦ htri a b c⟩⟩

theorem isThreePoint_and_nonneg_iff {X : Type*} (d : X → X → ℝ) :
    (IsThreePoint d ∧ ∀ a b, 0 ≤ d a b) ↔
      (∀ a b, d a b = d b a) ∧ (∀ a, d a a = 0) ∧ (∀ a b c : X, d a c ≤ max (d a b) (d b c)) := by
  refine ⟨fun ⟨hd, hnn⟩ ↦ ⟨hd.symm, hd.diag, hd.triangle_max_of_nonneg hnn⟩, fun ⟨hs, hd, ht⟩ ↦ ?_⟩
  have hnn : ∀ a b, 0 ≤ d a b := fun a b ↦ by have h := ht a b a; rwa [hd, hs b a, max_self] at h
  exact ⟨(isThreePoint_iff_ultrametric_of_nonneg hs hd hnn).mpr ht, hnn⟩

/-- Nonnegative three-point functions induce a `PseudoMetricSpace` on `X`. -/
@[instance_reducible] noncomputable def IsThreePoint.toPseudoMetricSpace {X : Type*}
    {d : X → X → ℝ} (hd : IsThreePoint d) (hnn : ∀ a b, 0 ≤ d a b) : PseudoMetricSpace X where
  dist := d; dist_self := hd.diag; dist_comm := hd.symm
  dist_triangle x y z := (hd.triangle_max_of_nonneg hnn x y z).trans
    (max_le (le_add_of_nonneg_right (hnn y z)) (le_add_of_nonneg_left (hnn x y)))

@[simp] theorem IsThreePoint.toPseudoMetricSpace_dist {X : Type*} {d : X → X → ℝ}
    (hd : IsThreePoint d) (hnn : ∀ a b, 0 ≤ d a b) (a b : X) :
    @dist X (hd.toPseudoMetricSpace hnn).toDist a b = d a b := rfl

theorem IsThreePoint.toIsUltrametricDist {X : Type*} {d : X → X → ℝ} (hd : IsThreePoint d)
    (hnn : ∀ a b, 0 ≤ d a b) : @IsUltrametricDist X (hd.toPseudoMetricSpace hnn).toDist :=
  @IsUltrametricDist.mk X (hd.toPseudoMetricSpace hnn).toDist (hd.triangle_max_of_nonneg hnn)

/-- Nonnegative positive-definite three-point functions induce a `MetricSpace` on `X`. -/
@[instance_reducible] noncomputable def IsThreePoint.toMetricSpace {X : Type*} {d : X → X → ℝ}
    (hd : IsThreePoint d) (hnn : ∀ a b, 0 ≤ d a b) (hpos : ∀ a b, d a b = 0 → a = b) :
    MetricSpace X := { hd.toPseudoMetricSpace hnn with eq_of_dist_eq_zero := @hpos }

@[simp] theorem IsThreePoint.toMetricSpace_dist {X : Type*} {d : X → X → ℝ} (hd : IsThreePoint d)
    (hnn : ∀ a b, 0 ≤ d a b) (hpos : ∀ a b, d a b = 0 → a = b) (a b : X) :
    @dist X (hd.toMetricSpace hnn hpos).toDist a b = d a b := rfl

theorem IsThreePoint.toIsUltrametricDist_of_posDef {X : Type*} {d : X → X → ℝ}
    (hd : IsThreePoint d) (hnn : ∀ a b, 0 ≤ d a b) (hpos : ∀ a b, d a b = 0 → a = b) :
    @IsUltrametricDist X (hd.toMetricSpace hnn hpos).toDist :=
  @IsUltrametricDist.mk X (hd.toMetricSpace hnn hpos).toDist (hd.triangle_max_of_nonneg hnn)

/-- The distance function of any ultrametric `PseudoMetricSpace` satisfies `IsThreePoint`. -/
theorem isThreePoint_dist {X : Type*} [PseudoMetricSpace X] [IsUltrametricDist X] :
    IsThreePoint (dist : X → X → ℝ) := ((isThreePoint_and_nonneg_iff (dist : X → X → ℝ)).mpr
  ⟨dist_comm, dist_self, IsUltrametricDist.dist_triangle_max⟩).1

end ThreePoint

/-! ### 2. Equidistant Phylogenetic Trees via Laminar Clades -/

/-- An equidistant phylogenetic tree on a finite taxon type `X`, modeled via leaf height, laminar
clade hierarchy, and internal clade depths (`0` outside internal clades). -/
@[ext] structure CladeEquidistantTree (X : Type*) [Fintype X] [DecidableEq X] where
  /-- Common depth of every leaf from the root. -/
  height : ℝ
  /-- Laminar hierarchy of clades (leaf sets of subtrees). -/
  clades : Finset (Finset X)
  /-- Depth of each internal clade from the root (`0` outside internal clades). -/
  innerDepth : Finset X → ℝ
  /-- The full set of taxa is the root clade. -/
  univ_mem : Finset.univ ∈ clades
  /-- Every single taxon forms a leaf clade. -/
  singleton_mem : ∀ x : X, {x} ∈ clades
  /-- Every clade is nonempty. -/
  nonempty_of_mem : ∀ C ∈ clades, C.Nonempty
  /-- Any two clades are comparable by inclusion or disjoint. -/
  laminar : ∀ C₁ ∈ clades, ∀ C₂ ∈ clades, C₁ ⊆ C₂ ∨ C₂ ⊆ C₁ ∨ Disjoint C₁ C₂
  /-- Every internal clade has at least two distinct proper subclades. -/
  non_unary : ∀ C ∈ clades, 1 < C.card → ∃ C₁ ∈ clades, ∃ C₂ ∈ clades, C₁ ⊂ C ∧ C₂ ⊂ C ∧ C₁ ≠ C₂
  /-- The root clade has depth `0`. -/
  depth_univ : innerDepth Finset.univ = 0
  /-- Clade depth strictly decreases on strictly larger clades. -/
  depth_strict_mono : ∀ C₁ ∈ clades, ∀ C₂ ∈ clades, 1 < C₁.card → C₁ ⊂ C₂ →
    innerDepth C₂ < innerDepth C₁
  /-- Internal depth vanishes on non-clades and singleton clades. -/
  depth_default : ∀ C, (C ∉ clades ∨ C.card ≤ 1) → innerDepth C = 0

namespace CladeEquidistantTree

section Basic
variable {X : Type*} [Fintype X] [DecidableEq X]

theorem nonempty_taxon (t : CladeEquidistantTree X) : Nonempty X :=
  let ⟨x, _⟩ := t.nonempty_of_mem _ t.univ_mem; ⟨x⟩

theorem innerDepth_nonneg (t : CladeEquidistantTree X) (C : Finset X) : 0 ≤ t.innerDepth C := by
  by_cases hmem : C ∈ t.clades
  · by_cases hcard : 1 < C.card
    · by_cases huniv : C = Finset.univ; · rw [huniv, t.depth_univ]
      have hlt := t.depth_strict_mono C hmem Finset.univ t.univ_mem hcard
        (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ C, huniv⟩)
      rw [t.depth_univ] at hlt; exact hlt.le
    · rw [t.depth_default C (Or.inr (Nat.le_of_not_lt hcard))]
  · rw [t.depth_default C (Or.inl hmem)]

theorem innerDepth_pos_of_mem (t : CladeEquidistantTree X) {C : Finset X} (hC : C ∈ t.clades)
    (hcard : 1 < C.card) (hne : C ≠ Finset.univ) : 0 < t.innerDepth C := by
  have hlt := t.depth_strict_mono C hC Finset.univ t.univ_mem hcard
    (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ C, hne⟩); rwa [t.depth_univ] at hlt

theorem innerDepth_le_of_subset (t : CladeEquidistantTree X) {C₁ C₂ : Finset X} (h₁ : C₁ ∈ t.clades)
    (h₂ : C₂ ∈ t.clades) (hcard : 1 < C₁.card) (hsub : C₁ ⊆ C₂) :
    t.innerDepth C₂ ≤ t.innerDepth C₁ := by
  by_cases heq : C₁ = C₂; · rw [heq]
  exact (t.depth_strict_mono C₁ h₁ C₂ h₂ hcard (Finset.ssubset_iff_subset_ne.mpr ⟨hsub, heq⟩)).le

omit [Fintype X] in
private lemma mem_inf'_of_chain {S : Finset (Finset X)} (hS : S.Nonempty)
    (hchain : ∀ C₁ ∈ S, ∀ C₂ ∈ S, C₁ ⊆ C₂ ∨ C₂ ⊆ C₁) : S.inf' hS id ∈ S := by
  induction hS using Finset.Nonempty.cons_induction with
  | singleton C => simp
  | cons C s hcs hs ih =>
    have hm := ih fun C₁ h₁ C₂ h₂ ↦ hchain C₁ (Finset.mem_cons_of_mem h₁) C₂
      (Finset.mem_cons_of_mem h₂); rw [Finset.inf'_cons hs]
    rcases hchain C (Finset.mem_cons_self _ _) (s.inf' hs id) (Finset.mem_cons_of_mem hm) with h | h
    · exact Finset.mem_cons.mpr (Or.inl (Finset.inter_eq_left.mpr h))
    · exact Finset.mem_cons.mpr (Or.inr (by rwa [id_eq, Finset.inter_eq_right.mpr h]))

/-- Lowest common ancestor clade of two taxa `a, b : X`. -/
def lca (t : CladeEquidistantTree X) (a b : X) : Finset X :=
    (t.clades.filter fun C ↦ a ∈ C ∧ b ∈ C).inf'
  ⟨Finset.univ, Finset.mem_filter.mpr ⟨t.univ_mem, Finset.mem_univ a, Finset.mem_univ b⟩⟩ id

theorem lca_def (t : CladeEquidistantTree X) (a b : X) : t.lca a b =
    (t.clades.filter fun C ↦ a ∈ C ∧ b ∈ C).inf' ⟨Finset.univ, Finset.mem_filter.mpr
      ⟨t.univ_mem, Finset.mem_univ a, Finset.mem_univ b⟩⟩ id := rfl

private theorem lca_mem_filter (t : CladeEquidistantTree X) (a b : X) :
    t.lca a b ∈ t.clades.filter fun C ↦ a ∈ C ∧ b ∈ C := by
  refine mem_inf'_of_chain _ fun C₁ h₁ C₂ h₂ ↦ ?_; simp only [Finset.mem_filter] at h₁ h₂
  rcases t.laminar C₁ h₁.1 C₂ h₂.1 with h12 | h21 | hdisj
  · exact Or.inl h12
  · exact Or.inr h21
  · exact False.elim (Finset.disjoint_left.mp hdisj h₁.2.1 h₂.2.1)

theorem lca_mem_clades (t : CladeEquidistantTree X) (a b : X) : t.lca a b ∈ t.clades :=
  (Finset.mem_filter.mp (t.lca_mem_filter a b)).1

@[simp] theorem left_mem_lca (t : CladeEquidistantTree X) (a b : X) : a ∈ t.lca a b :=
  (Finset.mem_filter.mp (t.lca_mem_filter a b)).2.1

@[simp] theorem right_mem_lca (t : CladeEquidistantTree X) (a b : X) : b ∈ t.lca a b :=
  (Finset.mem_filter.mp (t.lca_mem_filter a b)).2.2

theorem lca_subset_of_mem (t : CladeEquidistantTree X) {a b : X} {C : Finset X} (hC : C ∈ t.clades)
    (ha : a ∈ C) (hb : b ∈ C) : t.lca a b ⊆ C :=
  Finset.inf'_le id (Finset.mem_filter.mpr ⟨hC, ha, hb⟩)

theorem lca_comm (t : CladeEquidistantTree X) (a b : X) : t.lca a b = t.lca b a :=
  Finset.Subset.antisymm
    (t.lca_subset_of_mem (t.lca_mem_clades b a) (t.right_mem_lca b a) (t.left_mem_lca b a))
    (t.lca_subset_of_mem (t.lca_mem_clades a b) (t.right_mem_lca a b) (t.left_mem_lca a b))

@[simp, grind =] theorem lca_self (t : CladeEquidistantTree X) (a : X) : t.lca a a = {a} :=
  Finset.Subset.antisymm (t.lca_subset_of_mem (t.singleton_mem a) (Finset.mem_singleton_self a)
    (Finset.mem_singleton_self a)) (Finset.singleton_subset_iff.mpr (t.left_mem_lca a a))

theorem one_lt_card_lca_of_ne (t : CladeEquidistantTree X) {a b : X} (hab : a ≠ b) :
    1 < (t.lca a b).card :=
  Finset.one_lt_card.mpr ⟨a, t.left_mem_lca a b, b, t.right_mem_lca a b, hab⟩

theorem lca_subset_or_subset (t : CladeEquidistantTree X) (a b c : X) :
    t.lca a c ⊆ t.lca a b ∨ t.lca a c ⊆ t.lca b c := by
  rcases t.laminar (t.lca a b) (t.lca_mem_clades a b)
    (t.lca b c) (t.lca_mem_clades b c) with h | h | d
  · exact Or.inr (t.lca_subset_of_mem (t.lca_mem_clades b c)
      (h (t.left_mem_lca a b)) (t.right_mem_lca b c))
  · exact Or.inl (t.lca_subset_of_mem (t.lca_mem_clades a b)
      (t.left_mem_lca a b) (h (t.right_mem_lca b c)))
  · exact False.elim (Finset.disjoint_left.mp d (t.right_mem_lca a b) (t.left_mem_lca b c))

/-- Tree distance between taxa `a` and `b` in an equidistant tree `t`. -/
noncomputable def treeDist (t : CladeEquidistantTree X) (a b : X) : ℝ :=
  if a = b then 0 else 2 * (t.height - t.innerDepth (t.lca a b))

theorem treeDist_def (t : CladeEquidistantTree X) (a b : X) :
    t.treeDist a b = if a = b then 0 else 2 * (t.height - t.innerDepth (t.lca a b)) := rfl

@[simp, grind =] theorem treeDist_self (t : CladeEquidistantTree X) (a : X) : t.treeDist a a =
  0 := by
  simp [treeDist]

@[simp, grind =] theorem treeDist_of_ne (t : CladeEquidistantTree X) {a b : X} (hab : a ≠ b) :
    t.treeDist a b = 2 * (t.height - t.innerDepth (t.lca a b)) := by simp [treeDist, hab]

theorem treeDist_comm (t : CladeEquidistantTree X) (a b : X) : t.treeDist a b = t.treeDist b a := by
  by_cases hab : a = b <;> simp [hab, Ne.symm, t.lca_comm a b]

theorem treeDist_le_two_mul_height (t : CladeEquidistantTree X) {a b : X} (hab : a ≠ b) :
    t.treeDist a b ≤ 2 * t.height := by
  rw [t.treeDist_of_ne hab]; linarith [t.innerDepth_nonneg (t.lca a b)]

/-- The tree distance induced by any equidistant phylogenetic tree satisfies `IsThreePoint`. -/
theorem treeDist_isThreePoint (t : CladeEquidistantTree X) : IsThreePoint t.treeDist := by
  rw [isThreePoint_iff_max_le]
  refine ⟨t.treeDist_comm, t.treeDist_self, fun a b c hab hac hbc ↦ ?_⟩
  rw [t.treeDist_of_ne hac, t.treeDist_of_ne hab, t.treeDist_of_ne hbc]
  rcases t.lca_subset_or_subset a b c with hsub | hsub
  · have hle := t.innerDepth_le_of_subset (t.lca_mem_clades a c) (t.lca_mem_clades a b)
      (t.one_lt_card_lca_of_ne hac) hsub; exact le_max_of_le_left (by linarith)
  · have hle := t.innerDepth_le_of_subset (t.lca_mem_clades a c) (t.lca_mem_clades b c)
      (t.one_lt_card_lca_of_ne hac) hsub; exact le_max_of_le_right (by linarith)

/-- Maximal proper subclades of a clade `C` in `t.clades`. -/
def maxProperSubclades (t : CladeEquidistantTree X) (C : Finset X) : Finset (Finset X) :=
  t.clades.filter fun D ↦ D ⊂ C ∧ ∀ E ∈ t.clades, E ⊂ C → D ⊆ E → E = D

theorem maxProperSubclades_def (t : CladeEquidistantTree X) (C : Finset X)
    : t.maxProperSubclades C =
    t.clades.filter fun D ↦ D ⊂ C ∧ ∀ E ∈ t.clades, E ⊂ C → D ⊆ E → E = D := rfl

@[simp, grind =] theorem mem_maxProperSubclades {t : CladeEquidistantTree X} {C D : Finset X} :
    D ∈ t.maxProperSubclades C ↔
      D ∈ t.clades ∧ D ⊂ C ∧ ∀ E ∈ t.clades, E ⊂ C → D ⊆ E → E = D := by simp [maxProperSubclades]

theorem exists_mem_maxProperSubclades_of_ssubset (t : CladeEquidistantTree X) {C D : Finset X}
    (hD : D ∈ t.clades) (hDC : D ⊂ C) : ∃ M ∈ t.maxProperSubclades C, D ⊆ M := by
  let S := t.clades.filter fun E ↦ E ⊂ C ∧ D ⊆ E
  obtain ⟨M, hMS, hmax⟩ := Finset.exists_mem_eq_sup'
    (⟨D, Finset.mem_filter.mpr ⟨hD, hDC, Finset.Subset.rfl⟩⟩ : S.Nonempty) Finset.card
  simp only [Finset.mem_filter, S] at hMS
  refine ⟨M, mem_maxProperSubclades.mpr ⟨hMS.1, hMS.2.1, fun E hE hEC hME ↦ ?_⟩, hMS.2.2⟩
  exact (Finset.eq_of_subset_of_card_le hME (hmax ▸ Finset.le_sup' Finset.card
    (Finset.mem_filter.mpr ⟨hE, hEC, hMS.2.2.trans hME⟩))).symm

theorem exists_mem_maxProperSubclades_of_mem (t : CladeEquidistantTree X) {C : Finset X}
    (hcard : 1 < C.card) {x : X} (hx : x ∈ C) : ∃ M ∈ t.maxProperSubclades C, x ∈ M := by
  obtain ⟨M, hM, hxM⟩ := t.exists_mem_maxProperSubclades_of_ssubset (t.singleton_mem x)
    (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.singleton_subset_iff.mpr hx,
      fun h ↦ by rw [← h, Finset.card_singleton] at hcard; omega⟩)
  exact ⟨M, hM, Finset.singleton_subset_iff.mp hxM⟩

theorem pairwiseDisjoint_maxProperSubclades (t : CladeEquidistantTree X) (C : Finset X) :
    (t.maxProperSubclades C : Set (Finset X)).PairwiseDisjoint id := by
  intro M₁ h₁ M₂ h₂ hne; simp only [Finset.mem_coe, mem_maxProperSubclades] at h₁ h₂
  rcases t.laminar M₁ h₁.1 M₂ h₂.1 with hsub | hsub | hdisj
  · exact absurd (h₁.2.2 M₂ h₂.1 h₂.2.1 hsub).symm hne
  · exact absurd (h₂.2.2 M₁ h₁.1 h₁.2.1 hsub) hne
  · exact hdisj

/-- The maximal proper subclades of an internal clade `C` form a `Finpartition C`. -/
def maxProperSubcladesPartition (t : CladeEquidistantTree X) {C : Finset X} (hcard : 1 < C.card) :
    Finpartition C where
  parts := t.maxProperSubclades C; supIndep := (t.pairwiseDisjoint_maxProperSubclades C).supIndep
  sup_parts := Finset.Subset.antisymm (fun _ hx ↦ let ⟨_, hM, hxM⟩ := Finset.mem_sup.mp hx
    (mem_maxProperSubclades.mp hM).2.1.subset hxM) fun _ hx ↦
    let ⟨M, hM, hxM⟩ := t.exists_mem_maxProperSubclades_of_mem hcard hx
    Finset.mem_sup.mpr ⟨M, hM, hxM⟩
  bot_notMem h := Finset.not_nonempty_empty (t.nonempty_of_mem ∅ (mem_maxProperSubclades.mp h).1)

theorem two_le_card_maxProperSubclades (t : CladeEquidistantTree X) {C : Finset X}
    (hcard : 1 < C.card) : 2 ≤ (t.maxProperSubclades C).card := by
  obtain ⟨x, hx⟩ := Finset.card_pos.mp (by omega : 0 < C.card)
  obtain ⟨M₁, hM₁, _⟩ := t.exists_mem_maxProperSubclades_of_mem hcard hx
  obtain ⟨y, hyC, hyM₁⟩ := Finset.exists_of_ssubset (mem_maxProperSubclades.mp hM₁).2.1
  obtain ⟨M₂, hM₂, hyM₂⟩ := t.exists_mem_maxProperSubclades_of_mem hcard hyC
  exact Finset.one_lt_card.mpr ⟨M₁, hM₁, M₂, hM₂, fun heq ↦ hyM₁ (heq ▸ hyM₂)⟩

theorem exists_lca_eq_of_mem_clades (t : CladeEquidistantTree X) {C : Finset X} (hC : C ∈ t.clades)
    (hcard : 1 < C.card) : ∃ a ∈ C, ∃ b ∈ C, a ≠ b ∧ t.lca a b = C := by
  obtain ⟨x, hx⟩ := Finset.card_pos.mp (by omega : 0 < C.card)
  obtain ⟨M, hM, hxM⟩ := t.exists_mem_maxProperSubclades_of_mem hcard hx
  obtain ⟨y, hyC, hyM⟩ := Finset.exists_of_ssubset (mem_maxProperSubclades.mp hM).2.1
  refine ⟨x, hx, y, hyC, fun heq ↦ hyM (heq ▸ hxM),
    Finset.Subset.antisymm (t.lca_subset_of_mem hC hx hyC) ?_⟩; by_contra hnsub
  obtain ⟨M', hM', hsub'⟩ := t.exists_mem_maxProperSubclades_of_ssubset (t.lca_mem_clades x y)
    (Finset.ssubset_iff_subset_ne.mpr ⟨t.lca_subset_of_mem hC hx hyC, fun h ↦ hnsub h.symm.subset⟩)
  have hMM' : M = M' := by
    by_contra hne
    exact Finset.disjoint_left.mp (t.pairwiseDisjoint_maxProperSubclades C hM hM' hne)
      hxM (hsub' (t.left_mem_lca x y))
  exact hyM (hMM' ▸ hsub' (t.right_mem_lca x y))

/-- An equidistant tree is *binary* if every internal clade has two maximal proper subclades. -/
def IsBinary (t : CladeEquidistantTree X) : Prop :=
  ∀ C ∈ t.clades, 1 < C.card → (t.maxProperSubclades C).card = 2

theorem isBinary_def (t : CladeEquidistantTree X) :
    t.IsBinary = (∀ C ∈ t.clades, 1 < C.card → (t.maxProperSubclades C).card = 2) := rfl

@[simp, grind =] theorem isBinary_iff (t : CladeEquidistantTree X) :
    t.IsBinary ↔ ∀ C ∈ t.clades, 1 < C.card → (t.maxProperSubclades C).card = 2 := Iff.rfl

/-- Shift leaf height by `lam / 2` (adding `lam` off-diagonal), preserving clades and depths. -/
noncomputable def shiftHeight (t : CladeEquidistantTree X) (lam : ℝ) : CladeEquidistantTree X where
  height := t.height + lam / 2; clades := t.clades; innerDepth := t.innerDepth
  univ_mem := t.univ_mem; singleton_mem := t.singleton_mem; nonempty_of_mem := t.nonempty_of_mem
  laminar := t.laminar; non_unary := t.non_unary; depth_univ := t.depth_univ
  depth_strict_mono := t.depth_strict_mono; depth_default := t.depth_default

@[simp, grind =] theorem shiftHeight_height (t : CladeEquidistantTree X) (lam : ℝ) :
    (t.shiftHeight lam).height = t.height + lam / 2 := rfl

@[simp, grind =] theorem shiftHeight_clades (t : CladeEquidistantTree X) (lam : ℝ) :
    (t.shiftHeight lam).clades = t.clades := rfl

@[simp, grind =] theorem shiftHeight_innerDepth (t : CladeEquidistantTree X) (lam : ℝ) :
    (t.shiftHeight lam).innerDepth = t.innerDepth := rfl

@[simp, grind =] theorem shiftHeight_lca (t : CladeEquidistantTree X) (lam : ℝ) (a b : X) :
    (t.shiftHeight lam).lca a b = t.lca a b := rfl

@[simp, grind =] theorem shiftHeight_maxProperSubclades (t : CladeEquidistantTree X) (lam : ℝ)
    (C : Finset X) : (t.shiftHeight lam).maxProperSubclades C = t.maxProperSubclades C := rfl

@[simp] theorem shiftHeight_zero (t : CladeEquidistantTree X) : t.shiftHeight 0 = t := by
  ext <;> simp

theorem shiftHeight_shiftHeight (t : CladeEquidistantTree X) (lam₁ lam₂ : ℝ) :
    (t.shiftHeight lam₁).shiftHeight lam₂ = t.shiftHeight (lam₁ + lam₂) := by
  ext <;> simp [add_assoc, add_div]

@[simp] theorem shiftHeight_treeDist (t : CladeEquidistantTree X) (lam : ℝ) :
    (t.shiftHeight lam).treeDist = shiftDist t.treeDist lam := by
  ext a b; by_cases hab : a = b; · subst hab; simp
  simp only [treeDist_of_ne _ hab, shiftHeight_height, shiftHeight_innerDepth, shiftHeight_lca,
    shiftDist_of_ne _ _ hab]; ring

theorem isBinary_shiftHeight_iff (t : CladeEquidistantTree X) (lam : ℝ) :
    (t.shiftHeight lam).IsBinary ↔ t.IsBinary := by simp [isBinary_iff]
end Basic

/-! ### 3. Semple–Steel Correspondence -/

section SempleSteel
variable {X : Type*} [Fintype X] [DecidableEq X]

/-- Closed dissimilarity ball centered at `a` of radius `r`, always containing `a`. -/
noncomputable def threePointBall (d : X → X → ℝ) (a : X) (r : ℝ) : Finset X :=
  Finset.univ.filter fun x ↦ x = a ∨ d a x ≤ r

@[simp] theorem mem_threePointBall {d : X → X → ℝ} {a x : X} {r : ℝ} :
    x ∈ threePointBall d a r ↔ x = a ∨ d a x ≤ r := by simp [threePointBall]

private lemma ball_mono {d : X → X → ℝ} (a : X) {r₁ r₂ : ℝ} (hr : r₁ ≤ r₂) :
    threePointBall d a r₁ ⊆ threePointBall d a r₂ := fun _ hx ↦
  (mem_threePointBall.mp hx).elim (fun h ↦ h ▸ mem_threePointBall.mpr (Or.inl rfl))
    fun hle ↦ mem_threePointBall.mpr (Or.inr (hle.trans hr))

private lemma ball_eq_of_mem {d : X → X → ℝ} (hd : IsThreePoint d) {a x : X} {r : ℝ}
    (hx : x ∈ threePointBall d a r) : threePointBall d a r = threePointBall d x r := by
  rcases mem_threePointBall.mp hx with rfl | hax; · rfl
  by_cases hxa : x = a; · rw [hxa]
  ext z; simp only [mem_threePointBall]
  by_cases hza : z = a; · rw [hza]; exact ⟨fun _ ↦ Or.inr (hd.symm x a ▸ hax), fun _ ↦ Or.inl rfl⟩
  by_cases hzx : z = x; · rw [hzx]; exact ⟨fun _ ↦ Or.inl rfl, fun _ ↦ Or.inr hax⟩
  refine ⟨fun h ↦ Or.inr ?_, fun h ↦ Or.inr ?_⟩
  · rcases h with hza' | haz; · exact absurd hza' hza
    exact (hd.max_le_of_ne hxa (Ne.symm hzx) (Ne.symm hza)).trans (max_le (hd.symm x a ▸ hax) haz)
  · rcases h with hzx' | hxz; · exact absurd hzx' hzx
    exact (hd.max_le_of_ne (Ne.symm hxa) (Ne.symm hza) (Ne.symm hzx)).trans (max_le hax hxz)

private lemma ball_laminar {d : X → X → ℝ} (hd : IsThreePoint d) (a₁ a₂ : X) (r₁ r₂ : ℝ) :
    threePointBall d a₁ r₁ ⊆ threePointBall d a₂ r₂ ∨
      threePointBall d a₂ r₂ ⊆ threePointBall d a₁ r₁ ∨
      Disjoint (threePointBall d a₁ r₁) (threePointBall d a₂ r₂) := by
  wlog hrs : r₁ ≤ r₂ generalizing a₁ a₂ r₁ r₂
  · rcases this a₂ a₁ r₂ r₁ (le_of_not_ge hrs) with h1 | h2 | hdisj
    · exact Or.inr (Or.inl h1)
    · exact Or.inl h2
    · exact Or.inr (Or.inr hdisj.symm)
  by_cases hdisj : Disjoint (threePointBall d a₁ r₁) (threePointBall d a₂ r₂)
  · exact Or.inr (Or.inr hdisj)
  obtain ⟨y, hy₁, hy₂⟩ := Finset.not_disjoint_iff.mp hdisj; have hsub1 := ball_mono (d := d) a₁ hrs
  exact Or.inl
    (hsub1.trans ((ball_eq_of_mem hd (hsub1 hy₁)).trans (ball_eq_of_mem hd hy₂).symm).subset)

omit [Fintype X] [DecidableEq X] in
/-- Maximum off-diagonal dissimilarity over a finset `C` (`0` if `C.card ≤ 1`). -/
noncomputable def pairDiam (d : X → X → ℝ) (C : Finset X) : ℝ :=
  if h : C.offDiag.Nonempty then C.offDiag.sup' h fun p ↦ d p.1 p.2 else 0

omit [Fintype X] [DecidableEq X] in
private lemma pairDiam_le_of_forall (d : X → X → ℝ) {C : Finset X} {r : ℝ} (h : C.offDiag.Nonempty)
    (hle : ∀ x ∈ C, ∀ y ∈ C, x ≠ y → d x y ≤ r) : pairDiam d C ≤ r := by
  simp only [pairDiam, h, ↓reduceDIte]; exact Finset.sup'_le h _ fun p hp ↦
    let ⟨hx, hy, hxy⟩ := Finset.mem_offDiag.mp hp; hle p.1 hx p.2 hy hxy

omit [Fintype X] [DecidableEq X] in
private lemma le_pairDiam (d : X → X → ℝ) {C : Finset X} {x y : X}
    (hx : x ∈ C) (hy : y ∈ C) (hxy : x ≠ y) : d x y ≤ pairDiam d C := by
  have hmem : (x, y) ∈ C.offDiag := Finset.mem_offDiag.mpr ⟨hx, hy, hxy⟩
  have hne : C.offDiag.Nonempty := ⟨(x, y), hmem⟩
  simp only [pairDiam, hne, ↓reduceDIte]; exact Finset.le_sup' (fun p : X × X ↦ d p.1 p.2) hmem

private lemma pairDiam_ball_eq {d : X → X → ℝ} (hd : IsThreePoint d) {a b : X} (hab : a ≠ b) :
    pairDiam d (threePointBall d a (d a b)) = d a b := by
  have ha : a ∈ threePointBall d a (d a b) := mem_threePointBall.mpr (Or.inl rfl)
  have hb : b ∈ threePointBall d a (d a b) := mem_threePointBall.mpr (Or.inr le_rfl)
  apply le_antisymm _ (le_pairDiam d ha hb hab)
  refine pairDiam_le_of_forall d ⟨(a, b), Finset.mem_offDiag.mpr ⟨ha, hb, hab⟩⟩ fun
    x hx y hy hxy ↦ ?_
  rcases mem_threePointBall.mp hx with rfl | hax
  · exact (mem_threePointBall.mp hy).elim (fun hya ↦ absurd hya hxy.symm) id
  rcases mem_threePointBall.mp hy with rfl | hay; · exact hd.symm y x ▸ hax
  by_cases hxa : x = a; · rw [hxa]; exact hay
  by_cases hya : y = a; · rw [hya, hd.symm x a]; exact hax
  exact (hd.max_le_of_ne hxa hxy (Ne.symm hya)).trans (max_le (hd.symm x a ▸ hax) hay)

/-- Canonical clade family generated by singletons and pairwise closed balls of `d`. -/
noncomputable def threePointClades (d : X → X → ℝ) : Finset (Finset X) :=
  (Finset.univ.image fun a : X ↦ ({a} : Finset X)) ∪
    Finset.univ.offDiag.image fun p : X × X ↦ threePointBall d p.1 (d p.1 p.2)

omit [Fintype X] [DecidableEq X] in
private lemma singleton_ssubset_of_mem {C : Finset X} {x : X} (hx : x ∈ C) (hc : 1 < C.card) :
    ({x} : Finset X) ⊂ C := Finset.ssubset_iff_subset_ne.mpr
  ⟨Finset.singleton_subset_iff.mpr hx, fun h ↦ by rw [← h, Finset.card_singleton] at hc; omega⟩

/-- Reconstruct a `CladeEquidistantTree X` from a three-point dissimilarity function
`d : X → X → ℝ`. -/
noncomputable def ofThreePoint [Nonempty X] (d : X → X → ℝ) (hd : IsThreePoint d) :
    CladeEquidistantTree X where
  height := pairDiam d Finset.univ / 2; clades := threePointClades d
  innerDepth C := if C ∈ threePointClades d ∧ 1 < C.card then
    (pairDiam d Finset.univ - pairDiam d C) / 2 else 0
  univ_mem := by
    by_cases hne : (Finset.univ : Finset X).offDiag.Nonempty
    · obtain ⟨⟨a, b⟩, hp, hmax⟩ := Finset.exists_mem_eq_sup' hne fun q : X × X ↦ d q.1 q.2
      have hball : threePointBall d a (d a b) = Finset.univ := by
        ext x; simp only [Finset.mem_univ, iff_true, mem_threePointBall]
        by_cases hxp : x = a; · exact Or.inl hxp
        have hmem : (a, x) ∈ (Finset.univ : Finset X).offDiag :=
          Finset.mem_offDiag.mpr ⟨Finset.mem_univ a, Finset.mem_univ x, Ne.symm hxp⟩
        exact Or.inr ((Finset.le_sup' (fun q : X × X ↦ d q.1 q.2) hmem).trans hmax.le)
      exact hball ▸ Finset.mem_union_right _ (Finset.mem_image_of_mem _ hp)
    · obtain ⟨a⟩ := ‹Nonempty X›
      have huniv : (Finset.univ : Finset X) = {a} := by
        ext x; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]; by_contra hne_xa
        exact hne ⟨(x, a), Finset.mem_offDiag.mpr ⟨Finset.mem_univ _, Finset.mem_univ _, hne_xa⟩⟩
      exact huniv ▸ Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ a))
  singleton_mem a := Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ a))
  nonempty_of_mem C hC := by
    rcases Finset.mem_union.mp hC with h1 | h2
    · obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp h1; exact Finset.singleton_nonempty a
    · obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp h2; exact ⟨p.1, mem_threePointBall.mpr (Or.inl rfl)⟩
  laminar C₁ h₁ C₂ h₂ := by
    rcases Finset.mem_union.mp h₁ with hs₁ | hb₁
    · obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hs₁; by_cases ha : a ∈ C₂
      · exact Or.inl (Finset.singleton_subset_iff.mpr ha)
      · exact Or.inr (Or.inr (Finset.disjoint_singleton_left.mpr ha))
    · rcases Finset.mem_union.mp h₂ with hs₂ | hb₂
      · obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp hs₂; by_cases hb : b ∈ C₁
        · exact Or.inr (Or.inl (Finset.singleton_subset_iff.mpr hb))
        · exact Or.inr (Or.inr (Finset.disjoint_singleton_right.mpr hb))
      · obtain ⟨p₁, _, rfl⟩ := Finset.mem_image.mp hb₁
        obtain ⟨p₂, _, rfl⟩ := Finset.mem_image.mp hb₂
        exact ball_laminar hd p₁.1 p₂.1 (d p₁.1 p₁.2) (d p₂.1 p₂.2)
  non_unary C hC hcard := by
    rcases Finset.mem_union.mp hC with hs | hb
    · obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hs; simp at hcard
    · obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hb
      exact ⟨{p.1}, Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ _)),
        {p.2}, Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ _)),
        singleton_ssubset_of_mem (mem_threePointBall.mpr (Or.inl rfl)) hcard,
        singleton_ssubset_of_mem (mem_threePointBall.mpr (Or.inr le_rfl)) hcard,
        fun h ↦ (Finset.mem_offDiag.mp hp).2.2 (Finset.singleton_injective h)⟩
  depth_univ := by by_cases hcard : 1 < (Finset.univ : Finset X).card <;> simp
  depth_strict_mono C₁ h₁ C₂ h₂ hcard hss := by
    have hcard₂ : 1 < C₂.card := hcard.trans (Finset.card_lt_card hss)
    simp only [h₁, h₂, hcard, hcard₂, and_self, ↓reduceIte]
    have hball : ∃ a b, a ≠ b ∧ C₁ = threePointBall d a (d a b) := by
      rcases Finset.mem_union.mp h₁ with hs | hb
      · obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hs; simp at hcard
      · obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hb
        exact ⟨p.1, p.2, (Finset.mem_offDiag.mp hp).2.2, rfl⟩
    obtain ⟨a, b, hab, rfl⟩ := hball; obtain ⟨z, hzC₂, hzC₁⟩ := Finset.exists_of_ssubset hss
    have haC₂ : a ∈ C₂ := hss.subset (mem_threePointBall.mpr (Or.inl rfl))
    have hza : z ≠ a := fun h ↦ hzC₁ (h ▸ mem_threePointBall.mpr (Or.inl rfl))
    have hlt : d a b < d a z := by
      by_contra hle; exact hzC₁ (mem_threePointBall.mpr (Or.inr (le_of_not_gt hle)))
    linarith [pairDiam_ball_eq hd hab, le_pairDiam d haC₂ hzC₂ hza.symm]
  depth_default C hC := by
    rcases hC with hmem | hle; · simp [hmem]
    have hnc : ¬ 1 < C.card := Nat.not_lt.mpr hle; simp [hnc]

@[simp] theorem ofThreePoint_height [Nonempty X] (d : X → X → ℝ) (hd : IsThreePoint d) :
    (ofThreePoint d hd).height = pairDiam d Finset.univ / 2 := rfl

@[simp] theorem ofThreePoint_clades [Nonempty X] (d : X → X → ℝ) (hd : IsThreePoint d) :
    (ofThreePoint d hd).clades = threePointClades d := rfl

private lemma lca_ofThreePoint [Nonempty X] {d : X → X → ℝ} (hd : IsThreePoint d)
    {a b : X} (hab : a ≠ b) : (ofThreePoint d hd).lca a b = threePointBall d a (d a b) := by
  have hp : (a, b) ∈ (Finset.univ : Finset X).offDiag :=
    Finset.mem_offDiag.mpr ⟨Finset.mem_univ _, Finset.mem_univ _, hab⟩
  apply Finset.Subset.antisymm ((ofThreePoint d hd).lca_subset_of_mem
    (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hp))
    (mem_threePointBall.mpr (Or.inl rfl)) (mem_threePointBall.mpr (Or.inr le_rfl)))
  have hlca := (ofThreePoint d hd).lca_mem_clades a b
  have hcard := (ofThreePoint d hd).one_lt_card_lca_of_ne hab; rw [ofThreePoint_clades] at hlca
  rcases Finset.mem_union.mp hlca with hs | hb
  · obtain ⟨x, _, hx⟩ := Finset.mem_image.mp hs; rw [← hx, Finset.card_singleton] at hcard; omega
  · obtain ⟨p, _, heq⟩ := Finset.mem_image.mp hb
    have ha_in : a ∈ threePointBall d p.1 (d p.1 p.2) := heq ▸ (ofThreePoint d hd).left_mem_lca a b
    have hb_in : b ∈ threePointBall d p.1 (d p.1 p.2) := heq ▸ (ofThreePoint d hd).right_mem_lca a b
    rw [← heq, ball_eq_of_mem hd ha_in]; rw [ball_eq_of_mem hd ha_in] at hb_in
    exact (mem_threePointBall.mp hb_in).elim (fun hba ↦ absurd hba.symm hab) (ball_mono a)

/-- The tree distance of `ofThreePoint d hd` recovers `d` exactly. -/
@[simp] theorem ofThreePoint_treeDist [Nonempty X] (d : X → X → ℝ) (hd : IsThreePoint d) :
    (ofThreePoint d hd).treeDist = d := by
  ext a b; by_cases hab : a = b; · subst hab; simp [hd.diag]
  have hmem := (ofThreePoint d hd).lca_mem_clades a b
  have hcard := (ofThreePoint d hd).one_lt_card_lca_of_ne hab
  rw [ofThreePoint_clades, lca_ofThreePoint hd hab] at hmem; rw [lca_ofThreePoint hd hab] at hcard
  rw [treeDist_of_ne _ hab, ofThreePoint_height]
  change 2 * (pairDiam d Finset.univ / 2 - (if (ofThreePoint d hd).lca a b ∈ threePointClades d ∧
    1 < ((ofThreePoint d hd).lca a b).card then
    (pairDiam d Finset.univ - pairDiam d ((ofThreePoint d hd).lca a b)) / 2 else 0)) = d a b
  rw [lca_ofThreePoint hd hab]; simp only [hmem, hcard, and_self, ↓reduceIte,
    pairDiam_ball_eq hd hab]; ring

private lemma ball_treeDist_eq_lca (t : CladeEquidistantTree X) {a b : X} (hab : a ≠ b) :
    threePointBall t.treeDist a (t.treeDist a b) = t.lca a b := by
  ext x; simp only [mem_threePointBall]
  by_cases hxa : x = a; · rw [hxa]; exact ⟨fun _ ↦ t.left_mem_lca a b, fun _ ↦ Or.inl rfl⟩
  refine ⟨fun h ↦ ?_, fun hx ↦ Or.inr ?_⟩
  · rcases h with hxa' | hle; · exact absurd hxa' hxa
    by_contra hxnot; rcases t.laminar (t.lca a b) (t.lca_mem_clades a b) (t.lca a x)
      (t.lca_mem_clades a x) with hsub | hsub | hdisj
    · have hss : t.lca a b ⊂ t.lca a x := Finset.ssubset_iff_subset_ne.mpr
        ⟨hsub, fun heq ↦ hxnot (heq ▸ t.right_mem_lca a x)⟩
      have hlt := t.depth_strict_mono (t.lca a b) (t.lca_mem_clades a b) (t.lca a x)
        (t.lca_mem_clades a x) (t.one_lt_card_lca_of_ne hab) hss
      rw [t.treeDist_of_ne (Ne.symm hxa), t.treeDist_of_ne hab] at hle; linarith
    · exact hxnot (hsub (t.right_mem_lca a x))
    · exact Finset.disjoint_left.mp hdisj (t.left_mem_lca a b) (t.left_mem_lca a x)
  · rw [t.treeDist_of_ne (Ne.symm hxa), t.treeDist_of_ne hab]
    linarith [t.innerDepth_le_of_subset (t.lca_mem_clades a x) (t.lca_mem_clades a b)
      (t.one_lt_card_lca_of_ne (Ne.symm hxa))
      (t.lca_subset_of_mem (t.lca_mem_clades a b) (t.left_mem_lca a b) hx)]

private lemma pairDiam_treeDist_eq (t : CladeEquidistantTree X) {C : Finset X} (hC : C ∈ t.clades)
    (hcard : 1 < C.card) : pairDiam t.treeDist C = 2 * (t.height - t.innerDepth C) := by
  obtain ⟨a, ha, b, hb, hab, hlca⟩ := t.exists_lca_eq_of_mem_clades hC hcard; apply le_antisymm
  · refine pairDiam_le_of_forall t.treeDist ⟨(a, b), Finset.mem_offDiag.mpr ⟨ha, hb, hab⟩⟩ fun
      x hx y hy hxy ↦ ?_
    rw [t.treeDist_of_ne hxy]; linarith [t.innerDepth_le_of_subset (t.lca_mem_clades x y) hC
      (t.one_lt_card_lca_of_ne hxy) (t.lca_subset_of_mem hC hx hy)]
  · have hle := le_pairDiam t.treeDist ha hb hab; rwa [t.treeDist_of_ne hab, hlca] at hle

/-- Every equidistant tree `t` is reconstructed up to a leaf-height shift by `ofThreePoint`. -/
theorem ofThreePoint_treeDist_eq_shiftHeight [Nonempty X] (t : CladeEquidistantTree X) :
    ofThreePoint t.treeDist t.treeDist_isThreePoint = t.shiftHeight
      (2 * ((ofThreePoint t.treeDist t.treeDist_isThreePoint).height - t.height)) := by
  have hclades : threePointClades t.treeDist = t.clades := by
    apply Finset.Subset.antisymm
    · intro C hC; rcases Finset.mem_union.mp hC with hs | hb
      · obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hs; exact t.singleton_mem a
      · obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hb
        rw [ball_treeDist_eq_lca t (Finset.mem_offDiag.mp hp).2.2]; exact t.lca_mem_clades p.1 p.2
    · intro C hC; rcases Nat.lt_trichotomy C.card 1 with h0 | h1 | hgt
      · exfalso; have hpos := Finset.Nonempty.card_pos (t.nonempty_of_mem C hC); omega
      · obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp h1
        exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ a))
      · obtain ⟨a, _, b, _, hab, hlca⟩ := t.exists_lca_eq_of_mem_clades hC hgt
        rw [← hlca, ← ball_treeDist_eq_lca t hab]
        exact Finset.mem_union_right _ (Finset.mem_image.mpr
          ⟨(a, b), Finset.mem_offDiag.mpr ⟨Finset.mem_univ a, Finset.mem_univ b, hab⟩, rfl⟩)
  ext C; · simp
  · simp [hclades]
  · change (if C ∈ threePointClades t.treeDist ∧ 1 < C.card then
      (pairDiam t.treeDist Finset.univ - pairDiam t.treeDist C) / 2 else 0) = t.innerDepth C
    by_cases hmem : C ∈ t.clades
    · by_cases hcard : 1 < C.card
      · have hdiam_univ : pairDiam t.treeDist Finset.univ = 2 * t.height := by
          rw [pairDiam_treeDist_eq t t.univ_mem (lt_of_lt_of_le hcard (Finset.card_le_univ C)),
            t.depth_univ, sub_zero]
        have hmem' : C ∈ threePointClades t.treeDist := hclades ▸ hmem
        simp only [hmem', hcard, and_self, ↓reduceIte, hdiam_univ,
          pairDiam_treeDist_eq t hmem hcard]; ring
      · simp only [hcard, and_false, ↓reduceIte]
        rw [t.depth_default C (Or.inr (Nat.le_of_not_lt hcard))]
    · have hmem' : C ∉ threePointClades t.treeDist := fun hm ↦ hmem (hclades ▸ hm)
      simp only [hmem', false_and, ↓reduceIte]; rw [t.depth_default C (Or.inl hmem)]

/-- Semple–Steel reconstruction: for `2 ≤ Fintype.card X`, `t` is uniquely determined by
`t.treeDist`. -/
@[simp] theorem ofThreePoint_treeDist_eq [Nonempty X] (t : CladeEquidistantTree X)
    (hcard : 2 ≤ Fintype.card X) : ofThreePoint t.treeDist t.treeDist_isThreePoint = t := by
  have hht : (ofThreePoint t.treeDist t.treeDist_isThreePoint).height = t.height := by
    have huniv : 1 < (Finset.univ : Finset X).card := by rw [Finset.card_univ]; omega
    rw [ofThreePoint_height, pairDiam_treeDist_eq t t.univ_mem huniv, t.depth_univ, sub_zero]; ring
  have hshift := ofThreePoint_treeDist_eq_shiftHeight t
  rwa [hht, sub_self, mul_zero, shiftHeight_zero] at hshift

/-- Semple–Steel correspondence: when `2 ≤ Fintype.card X`, equidistant trees on `X` are in
bijection with three-point dissimilarity maps on `X`. -/
noncomputable def equivThreePoint (hcard : 2 ≤ Fintype.card X) :
    CladeEquidistantTree X ≃ {d : X → X → ℝ // IsThreePoint d} where
  toFun t := ⟨t.treeDist, t.treeDist_isThreePoint⟩
  invFun d := @ofThreePoint X _ _ (Fintype.card_pos_iff.mp (by omega)) d.1 d.2
  left_inv t := @ofThreePoint_treeDist_eq X _ _ (Fintype.card_pos_iff.mp (by omega)) t hcard
  right_inv d := Subtype.ext (@ofThreePoint_treeDist X _ _
    (Fintype.card_pos_iff.mp (by omega)) d.1 d.2)

@[simp] theorem equivThreePoint_apply (hcard : 2 ≤ Fintype.card X) (t : CladeEquidistantTree X) :
    (equivThreePoint hcard t).1 = t.treeDist := rfl

@[simp] theorem equivThreePoint_symm_apply [Nonempty X] (hcard : 2 ≤ Fintype.card X)
    (d : {d : X → X → ℝ // IsThreePoint d}) :
    (equivThreePoint hcard).symm d = ofThreePoint d.1 d.2 := rfl
end SempleSteel
section QuotientEquiv
/-- Setoid on `CladeEquidistantTree X` identifying trees differing by a leaf-height shift. -/
noncomputable def shiftSetoid (X : Type*) [Fintype X] [DecidableEq X] :
    Setoid (CladeEquidistantTree X) where
  r t₁ t₂ := ∃ lam : ℝ, t₁.shiftHeight lam = t₂
  iseqv := ⟨fun t ↦ ⟨0, t.shiftHeight_zero⟩, fun ⟨lam, h⟩ ↦ ⟨-lam, by
    rw [← h, CladeEquidistantTree.shiftHeight_shiftHeight, add_neg_cancel,
      CladeEquidistantTree.shiftHeight_zero]⟩, fun ⟨lam₁, h₁⟩ ⟨lam₂, h₂⟩ ↦ ⟨lam₁ + lam₂, by
    rw [← h₂, ← h₁, CladeEquidistantTree.shiftHeight_shiftHeight]⟩⟩

/-- Setoid on three-point functions identifying maps differing by an off-diagonal constant. -/
def distShiftSetoid (X : Type*) [DecidableEq X] :
    Setoid {d : X → X → ℝ // IsThreePoint d} where
  r d₁ d₂ := ∃ lam : ℝ, d₂.1 = shiftDist d₁.1 lam
  iseqv := ⟨fun d ↦ ⟨0, (shiftDist_zero d.2.diag).symm⟩, fun {d₁ _} ⟨lam, h⟩ ↦ ⟨-lam, by
    rw [h, shiftDist_shiftDist, add_neg_cancel, shiftDist_zero d₁.2.diag]⟩,
    fun ⟨lam₁, h₁⟩ ⟨lam₂, h₂⟩ ↦ ⟨lam₁ + lam₂, by rw [h₂, h₁, shiftDist_shiftDist]⟩⟩

/-- Quotient Semple–Steel correspondence modulo constant leaf-height shifts. -/
noncomputable def shiftQuotEquiv (X : Type*) [Fintype X] [DecidableEq X] [Nonempty X] :
    Quotient (shiftSetoid X) ≃ Quotient (distShiftSetoid X) where
  toFun := Quotient.lift
    (fun t ↦ Quotient.mk (distShiftSetoid X) ⟨t.treeDist, t.treeDist_isThreePoint⟩)
    fun t₁ t₂ ⟨lam, h⟩ ↦ Quotient.sound ⟨lam, by
      change t₂.treeDist = shiftDist t₁.treeDist lam
      rw [← h, CladeEquidistantTree.shiftHeight_treeDist]⟩
  invFun := Quotient.lift
    (fun d ↦ Quotient.mk (shiftSetoid X) (CladeEquidistantTree.ofThreePoint d.1 d.2))
    fun d₁ d₂ ⟨lam, h⟩ ↦ by
      rcases d₂ with ⟨d₂, hd₂⟩; apply Quotient.sound
      let t₁ := (CladeEquidistantTree.ofThreePoint d₁.1 d₁.2).shiftHeight lam
      have htree : t₁.treeDist = d₂ := by
        simp only [t₁, CladeEquidistantTree.shiftHeight_treeDist,
          CladeEquidistantTree.ofThreePoint_treeDist, ← h]
      have hsame := congrArg (fun p : {d : X → X → ℝ // IsThreePoint d} ↦
        CladeEquidistantTree.ofThreePoint p.1 p.2) (Subtype.ext htree.symm :
        (⟨d₂, hd₂⟩ : {d : X → X → ℝ // IsThreePoint d}) = ⟨t₁.treeDist, t₁.treeDist_isThreePoint⟩)
      dsimp only at hsame; rw [hsame, CladeEquidistantTree.ofThreePoint_treeDist_eq_shiftHeight t₁,
        CladeEquidistantTree.shiftHeight_shiftHeight]; exact ⟨_, rfl⟩
  left_inv := Quotient.ind fun t ↦ Quotient.sound
    ((shiftSetoid X).symm ⟨_, (CladeEquidistantTree.ofThreePoint_treeDist_eq_shiftHeight t).symm⟩)
  right_inv := Quotient.ind fun d ↦ Quotient.sound ⟨0, by simp [shiftDist_zero d.2.diag]⟩
end QuotientEquiv

/-! ### 4. Internal Node Depths and Coarse Type -/

section CoarseType
variable {X : Type*} [Fintype X] [DecidableEq X]

/-- Non-root internal clades of an equidistant tree (`1 < C.card` and `C ≠ Finset.univ`). -/
def nonRootInnerClades (t : CladeEquidistantTree X) : Finset (Finset X) :=
  t.clades.filter fun C ↦ 1 < C.card ∧ C ≠ Finset.univ

theorem nonRootInnerClades_def (t : CladeEquidistantTree X) :
    t.nonRootInnerClades = t.clades.filter fun C ↦ 1 < C.card ∧ C ≠ Finset.univ := rfl

@[simp, grind =] theorem mem_nonRootInnerClades {t : CladeEquidistantTree X} {C : Finset X} :
    C ∈ t.nonRootInnerClades ↔ C ∈ t.clades ∧ 1 < C.card ∧ C ≠ Finset.univ := by
  simp [nonRootInnerClades]

/-- All internal clades of an equidistant tree (`1 < C.card`). -/
def innerClades (t : CladeEquidistantTree X) : Finset (Finset X) :=
    t.clades.filter fun C ↦ 1 < C.card

theorem innerClades_def (t : CladeEquidistantTree X) :
    t.innerClades = t.clades.filter fun C ↦ 1 < C.card := rfl

@[simp, grind =] theorem mem_innerClades {t : CladeEquidistantTree X} {C : Finset X} :
    C ∈ t.innerClades ↔ C ∈ t.clades ∧ 1 < C.card := by simp [innerClades]

theorem nonRootInnerClades_subset_innerClades (t : CladeEquidistantTree X) :
    t.nonRootInnerClades ⊆ t.innerClades := fun _ hC ↦
  mem_innerClades.mpr ⟨(mem_nonRootInnerClades.mp hC).1, (mem_nonRootInnerClades.mp hC).2.1⟩

theorem three_le_card_of_nonRootInnerClades_nonempty {t : CladeEquidistantTree X}
    (h : t.nonRootInnerClades.Nonempty) : 3 ≤ Fintype.card X := by
  obtain ⟨C, hC⟩ := h; rw [mem_nonRootInnerClades] at hC
  have hlt := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ C, hC.2.2⟩)
  rw [Finset.card_univ] at hlt; omega

/-- Minimum depth $\nu(t)$ among non-root internal clades (`0` when there are none). -/
noncomputable def minInnerDepth (t : CladeEquidistantTree X) : ℝ :=
  if h : t.nonRootInnerClades.Nonempty then t.nonRootInnerClades.inf' h t.innerDepth else 0

theorem minInnerDepth_def (t : CladeEquidistantTree X) : t.minInnerDepth =
    if h : t.nonRootInnerClades.Nonempty then t.nonRootInnerClades.inf' h t.innerDepth else 0 := rfl

theorem minInnerDepth_pos (t : CladeEquidistantTree X) (h : t.nonRootInnerClades.Nonempty) :
    0 < t.minInnerDepth := by
  simp only [minInnerDepth, h, ↓reduceDIte, Finset.lt_inf'_iff]
  intro C hC; rcases mem_nonRootInnerClades.mp hC with ⟨hm, hc, hn⟩
  exact t.innerDepth_pos_of_mem hm hc hn

theorem minInnerDepth_le (t : CladeEquidistantTree X) {C : Finset X} (hC : C ∈ t.nonRootInnerClades)
    :
    t.minInnerDepth ≤ t.innerDepth C := by
  have hne : t.nonRootInnerClades.Nonempty := ⟨C, hC⟩
  simp only [minInnerDepth, hne, ↓reduceDIte]; exact Finset.inf'_le t.innerDepth hC

/-- Maximum depth $\eta(t)$ among all internal clades (`0` when there are none). -/
noncomputable def maxInnerDepth (t : CladeEquidistantTree X) : ℝ :=
  if h : t.innerClades.Nonempty then t.innerClades.sup' h t.innerDepth else 0

theorem maxInnerDepth_def (t : CladeEquidistantTree X) : t.maxInnerDepth =
    if h : t.innerClades.Nonempty then t.innerClades.sup' h t.innerDepth else 0 := rfl

theorem maxInnerDepth_nonneg (t : CladeEquidistantTree X) : 0 ≤ t.maxInnerDepth := by
  by_cases h : t.innerClades.Nonempty
  · simp only [maxInnerDepth, h, ↓reduceDIte]
    obtain ⟨C, hC⟩ := h; exact (t.innerDepth_nonneg C).trans (Finset.le_sup' t.innerDepth hC)
  · simp [maxInnerDepth, h]

theorem le_maxInnerDepth (t : CladeEquidistantTree X) {C : Finset X} (hC : C ∈ t.innerClades) :
    t.innerDepth C ≤ t.maxInnerDepth := by
  have hne : t.innerClades.Nonempty := ⟨C, hC⟩
  simp only [maxInnerDepth, hne, ↓reduceDIte]; exact Finset.le_sup' t.innerDepth hC

theorem minInnerDepth_le_maxInnerDepth (t : CladeEquidistantTree X)
    (h : t.nonRootInnerClades.Nonempty) : t.minInnerDepth ≤ t.maxInnerDepth :=
  let ⟨_, hC⟩ := h; (t.minInnerDepth_le hC).trans
    (t.le_maxInnerDepth (t.nonRootInnerClades_subset_innerClades hC))

theorem maxInnerDepth_pos (t : CladeEquidistantTree X) (h : t.nonRootInnerClades.Nonempty) :
    0 < t.maxInnerDepth := (t.minInnerDepth_pos h).trans_le (t.minInnerDepth_le_maxInnerDepth h)

@[simp] theorem shiftHeight_nonRootInnerClades (t : CladeEquidistantTree X) (lam : ℝ) :
    (t.shiftHeight lam).nonRootInnerClades = t.nonRootInnerClades := rfl

@[simp] theorem shiftHeight_innerClades (t : CladeEquidistantTree X) (lam : ℝ) :
    (t.shiftHeight lam).innerClades = t.innerClades := rfl

@[simp, grind =] theorem shiftHeight_minInnerDepth (t : CladeEquidistantTree X) (lam : ℝ) :
    (t.shiftHeight lam).minInnerDepth = t.minInnerDepth := rfl

@[simp, grind =] theorem shiftHeight_maxInnerDepth (t : CladeEquidistantTree X) (lam : ℝ) :
    (t.shiftHeight lam).maxInnerDepth = t.maxInnerDepth := rfl

/-- The *coarse type* of an equidistant tree `t`: maximal proper subclades of `Finset.univ`. -/
def coarseType (t : CladeEquidistantTree X) : Finset (Finset X) := t.maxProperSubclades Finset.univ

theorem coarseType_def (t : CladeEquidistantTree X) : t.coarseType =
    t.maxProperSubclades Finset.univ :=
  rfl

@[simp, grind =] theorem mem_coarseType {t : CladeEquidistantTree X} {P : Finset X} :
    P ∈ t.coarseType ↔
      P ∈ t.clades ∧ P ⊂ Finset.univ ∧ ∀ E ∈ t.clades, E ⊂ Finset.univ → P ⊆ E → E = P :=
  mem_maxProperSubclades

theorem mem_coarseType_nonempty (t : CladeEquidistantTree X) {P : Finset X} (hP : P ∈ t.coarseType)
    :
    P.Nonempty := t.nonempty_of_mem P (mem_coarseType.mp hP).1

theorem pairwiseDisjoint_coarseType (t : CladeEquidistantTree X) :
    (t.coarseType : Set (Finset X)).PairwiseDisjoint id :=
  t.pairwiseDisjoint_maxProperSubclades Finset.univ

theorem biUnion_coarseType (t : CladeEquidistantTree X) (hcard : 2 ≤ Fintype.card X) :
    t.coarseType.biUnion id = Finset.univ :=
  (t.maxProperSubcladesPartition (by rw [Finset.card_univ]; omega)).biUnion_parts

/-- The coarse type of an equidistant tree with at least two taxa as a `Finpartition`. -/
def coarseTypePartition (t : CladeEquidistantTree X) (hcard : 2 ≤ Fintype.card X) :
    Finpartition (Finset.univ : Finset X) :=
  t.maxProperSubcladesPartition (by rw [Finset.card_univ]; omega)

@[simp] theorem parts_coarseTypePartition (t : CladeEquidistantTree X) (hcard : 2 ≤
  Fintype.card X) :
    (t.coarseTypePartition hcard).parts = t.coarseType := rfl

@[simp, grind =] theorem shiftHeight_coarseType (t : CladeEquidistantTree X) (lam : ℝ) :
    (t.shiftHeight lam).coarseType = t.coarseType := rfl

theorem card_coarseType_of_isBinary (t : CladeEquidistantTree X) (hb : t.IsBinary)
    (hcard : 2 ≤ Fintype.card X) : t.coarseType.card = 2 :=
  hb Finset.univ t.univ_mem (by rw [Finset.card_univ]; omega)

theorem mem_coarseType_singleton_or_depth_ge (t : CladeEquidistantTree X) {P : Finset X}
    (hP : P ∈ t.coarseType) :
    P.card = 1 ∨ ∃ C ∈ t.clades, P ⊆ C ∧ t.minInnerDepth ≤ t.innerDepth C := by
  have hmem := (mem_coarseType.mp hP).1; have hss := (mem_coarseType.mp hP).2.1
  have hpos := Finset.Nonempty.card_pos (t.nonempty_of_mem P hmem)
  by_cases h1 : P.card = 1; · exact Or.inl h1
  exact Or.inr ⟨P, hmem, Finset.Subset.rfl,
    t.minInnerDepth_le (mem_nonRootInnerClades.mpr ⟨hmem, by omega, hss.ne⟩)⟩

/-- Coarsest-partition property of `coarseType`. -/
theorem le_coarseTypePartition (t : CladeEquidistantTree X) (h : t.nonRootInnerClades.Nonempty)
    (Q : Finpartition (Finset.univ : Finset X))
    (hQ : ∀ P ∈ Q.parts, P.card = 1 ∨ ∃ C ∈ t.clades, P ⊆ C ∧ t.minInnerDepth ≤ t.innerDepth C) :
    Q ≤ t.coarseTypePartition
      (by have := three_le_card_of_nonRootInnerClades_nonempty h; omega) := by
  have hcard : 2 ≤ Fintype.card X := by
    have := three_le_card_of_nonRootInnerClades_nonempty h; omega
  intro P hP; rcases hQ P hP with h1 | ⟨C, hC, hPC, hdepth⟩
  · obtain ⟨x, rfl⟩ := Finset.card_eq_one.mp h1
    obtain ⟨M, hM, hxM⟩ := (t.coarseTypePartition hcard).exists_mem (Finset.mem_univ x)
    exact ⟨M, hM, Finset.singleton_subset_iff.mpr hxM⟩
  · have hCne : C ≠ Finset.univ := fun huniv ↦ by
      rw [huniv, t.depth_univ] at hdepth; exact (t.minInnerDepth_pos h).not_ge hdepth
    obtain ⟨M, hM, hCM⟩ := t.exists_mem_maxProperSubclades_of_ssubset hC
      (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ C, hCne⟩); exact ⟨M, hM, hPC.trans hCM⟩

private lemma eq_of_mem_coarseType (t : CladeEquidistantTree X) {P Q : Finset X}
    (hP : P ∈ t.coarseType) (hQ : Q ∈ t.coarseType) {a : X} (haP : a ∈ P) (haQ : a ∈ Q) :
    P = Q := by
  by_contra hne; exact Finset.disjoint_left.mp (t.pairwiseDisjoint_coarseType hP hQ hne) haP haQ

theorem lca_eq_univ_of_mem_coarseType_ne (t : CladeEquidistantTree X) {P Q : Finset X}
    (hP : P ∈ t.coarseType) (hQ : Q ∈ t.coarseType) (hPQ : P ≠ Q)
    {a b : X} (ha : a ∈ P) (hb : b ∈ Q) : t.lca a b = Finset.univ := by
  by_contra hne
  obtain ⟨R, hR, hsub⟩ := t.exists_mem_maxProperSubclades_of_ssubset (t.lca_mem_clades a b)
    (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ _, hne⟩)
  exact hPQ ((t.eq_of_mem_coarseType hP hR ha (hsub (t.left_mem_lca a b))).trans
    (t.eq_of_mem_coarseType hQ hR hb (hsub (t.right_mem_lca a b))).symm)

theorem treeDist_lt_of_mem_coarseType (t : CladeEquidistantTree X) (ht : 0 < t.height)
    {P : Finset X} (hP : P ∈ t.coarseType) {a b : X} (ha : a ∈ P) (hb : b ∈ P) :
    t.treeDist a b < 2 * t.height := by
  by_cases hab : a = b; · subst hab; rw [treeDist_self]; linarith
  have hmemP := (mem_coarseType.mp hP).1; have hssP := (mem_coarseType.mp hP).2.1
  have hdepthP := t.innerDepth_pos_of_mem hmemP (Finset.one_lt_card.mpr ⟨a, ha, b, hb, hab⟩) hssP.ne
  have hle := t.innerDepth_le_of_subset (t.lca_mem_clades a b) hmemP
    (t.one_lt_card_lca_of_ne hab) (t.lca_subset_of_mem hmemP ha hb)
  rw [t.treeDist_of_ne hab]; linarith

theorem treeDist_eq_of_mem_coarseType_ne (t : CladeEquidistantTree X) {P Q : Finset X}
    (hP : P ∈ t.coarseType) (hQ : Q ∈ t.coarseType) (hPQ : P ≠ Q)
    {a b : X} (ha : a ∈ P) (hb : b ∈ Q) : t.treeDist a b = 2 * t.height := by
  have hab : a ≠ b := fun heq ↦
    Finset.disjoint_left.mp (t.pairwiseDisjoint_coarseType hP hQ hPQ) ha (heq ▸ hb)
  rw [t.treeDist_of_ne hab, t.lca_eq_univ_of_mem_coarseType_ne hP hQ hPQ ha hb, t.depth_univ,
    sub_zero]

/-- Normalized height-$\eta(t)$ within-part strict bound. -/
theorem treeDist_shifted_lt_of_mem_coarseType (t : CladeEquidistantTree X)
    (h : t.nonRootInnerClades.Nonempty) {P : Finset X} (hP : P ∈ t.coarseType)
    {a b : X} (ha : a ∈ P) (hb : b ∈ P) :
    (t.shiftHeight (2 * (t.maxInnerDepth - t.height))).treeDist a b < 2 * t.maxInnerDepth := by
  have hht : 0 < (t.shiftHeight (2 * (t.maxInnerDepth - t.height))).height := by
    simp only [shiftHeight_height]; linarith [t.maxInnerDepth_pos h]
  have hlt := (t.shiftHeight (2 * (t.maxInnerDepth - t.height))).treeDist_lt_of_mem_coarseType
    hht (by rw [shiftHeight_coarseType]; exact hP) ha hb; rw [shiftHeight_height] at hlt; linarith

/-- Normalized height-$\eta(t)$ cross-part equality. -/
theorem treeDist_shifted_eq_of_mem_coarseType_ne (t : CladeEquidistantTree X) {P Q : Finset X}
    (hP : P ∈ t.coarseType) (hQ : Q ∈ t.coarseType) (hPQ : P ≠ Q)
    {a b : X} (ha : a ∈ P) (hb : b ∈ Q) :
    (t.shiftHeight (2 * (t.maxInnerDepth - t.height))).treeDist a b = 2 * t.maxInnerDepth := by
  have heq := (t.shiftHeight (2 * (t.maxInnerDepth - t.height))).treeDist_eq_of_mem_coarseType_ne
    (by rw [shiftHeight_coarseType]; exact hP) (by rw [shiftHeight_coarseType]; exact hQ) hPQ ha hb
  rw [shiftHeight_height] at heq; linarith

private lemma coarse_block_subset_of_cross (t : CladeEquidistantTree X)
    (π : Finpartition (Finset.univ : Finset X))
    (hcross : ∀ P ∈ π.parts, ∀ Q ∈ π.parts, P ≠ Q → ∀ a ∈ P, ∀ b ∈ Q,
      t.treeDist a b = 2 * t.height)
    {M P : Finset X} (hM : M ∈ t.coarseType) (hP : P ∈ π.parts)
    {a : X} (haP : a ∈ P) (haM : a ∈ M) : M ⊆ P := by
  intro b hbM; by_contra hbP; obtain ⟨Q, hQ, hbQ⟩ := π.exists_mem (Finset.mem_univ b)
  have hPQ : P ≠ Q := fun heq ↦ hbP (heq ▸ hbQ); have hab : a ≠ b := fun heq ↦ hbP (heq ▸ haP)
  have hmemM := (mem_coarseType.mp hM).1; have hssM := (mem_coarseType.mp hM).2.1
  have hdepthM :=
    t.innerDepth_pos_of_mem hmemM (Finset.one_lt_card.mpr ⟨a, haM, b, hbM, hab⟩) hssM.ne
  have hdepth_le := t.innerDepth_le_of_subset (t.lca_mem_clades a b) hmemM
    (t.one_lt_card_lca_of_ne hab) (t.lca_subset_of_mem hmemM haM hbM)
  have hcross_eq := hcross P hP Q hQ hPQ a haP b hbQ; rw [t.treeDist_of_ne hab] at hcross_eq
  linarith

/-- Converse of the coarse-type split characterization. -/
theorem eq_coarseType_of_treeDist_split (t : CladeEquidistantTree X) (hcard : 2 ≤ Fintype.card X)
    (π : Finpartition (Finset.univ : Finset X)) (hπ : 2 ≤ π.parts.card) (h : ℝ)
    (hwithin : ∀ P ∈ π.parts, ∀ a ∈ P, ∀ b ∈ P, t.treeDist a b < 2 * h)
    (hcross : ∀ P ∈ π.parts, ∀ Q ∈ π.parts, P ≠ Q → ∀ a ∈ P, ∀ b ∈ Q, t.treeDist a b = 2 * h) :
    π.parts = t.coarseType ∧ h = t.height := by
  have hle_height : h ≤ t.height := by
    obtain ⟨P, hP, Q, hQ, hPQ⟩ := Finset.one_lt_card.mp hπ
    obtain ⟨a, ha⟩ := π.nonempty_of_mem_parts hP; obtain ⟨b, hb⟩ := π.nonempty_of_mem_parts hQ
    have hab : a ≠ b := fun heq ↦ Finset.disjoint_left.mp (π.disjoint hP hQ hPQ) ha (heq ▸ hb)
    linarith [hcross P hP Q hQ hPQ a ha b hb, t.treeDist_le_two_mul_height hab]
  have hle_part : π ≤ t.coarseTypePartition hcard := by
    intro P hP; by_contra hnot; obtain ⟨a, haP⟩ := π.nonempty_of_mem_parts hP
    obtain ⟨M, hM, haM⟩ := (t.coarseTypePartition hcard).exists_mem (Finset.mem_univ a)
    obtain ⟨b, hbP, hbM⟩ := Finset.not_subset.mp fun hsub ↦ hnot ⟨M, hM, hsub⟩
    obtain ⟨N, hN, hbN⟩ := (t.coarseTypePartition hcard).exists_mem (Finset.mem_univ b)
    have hMN : M ≠ N := fun heq ↦ hbM (heq ▸ hbN); rw [parts_coarseTypePartition] at hM hN
    linarith [t.treeDist_eq_of_mem_coarseType_ne hM hN hMN haM hbN, hwithin P hP a haP b hbP]
  have hh : h = t.height := by
    obtain ⟨M, hM, N, hN, hMN⟩ := Finset.one_lt_card.mp
      (t.two_le_card_maxProperSubclades (by rw [Finset.card_univ]; omega) : 2 ≤ t.coarseType.card)
    obtain ⟨a, haM⟩ := t.mem_coarseType_nonempty hM; obtain ⟨b, hbN⟩ := t.mem_coarseType_nonempty hN
    obtain ⟨P, hP, haP⟩ := π.exists_mem (Finset.mem_univ a)
    obtain ⟨Q, hQ, hbQ⟩ := π.exists_mem (Finset.mem_univ b)
    have hPQ : P ≠ Q := by
      rintro rfl; obtain ⟨R, hR, hPR⟩ := hle_part hP; rw [parts_coarseTypePartition] at hR
      exact hMN ((t.eq_of_mem_coarseType hM hR haM (hPR haP)).trans
        (t.eq_of_mem_coarseType hN hR hbN (hPR hbQ)).symm)
    linarith [hcross P hP Q hQ hPQ a haP b hbQ,
      t.treeDist_eq_of_mem_coarseType_ne hM hN hMN haM hbN]
  have hcross' : ∀ P ∈ π.parts, ∀ Q ∈ π.parts, P ≠ Q → ∀ a ∈ P, ∀ b ∈ Q,
      t.treeDist a b = 2 * t.height := fun P hP Q hQ hPQ a ha b hb ↦
    (hcross P hP Q hQ hPQ a ha b hb).trans (by rw [hh])
  refine ⟨Finset.Subset.antisymm ?_ ?_, hh⟩
  · intro P hP; obtain ⟨M, hM, hPM⟩ := hle_part hP; rw [parts_coarseTypePartition] at hM
    obtain ⟨a, haP⟩ := π.nonempty_of_mem_parts hP; exact (Finset.Subset.antisymm hPM
      (t.coarse_block_subset_of_cross π hcross' hM hP haP (hPM haP))) ▸ hM
  · intro M hM; obtain ⟨a, haM⟩ := t.mem_coarseType_nonempty hM
    obtain ⟨P, hP, haP⟩ := π.exists_mem (Finset.mem_univ a)
    obtain ⟨M', hM', hPM'⟩ := hle_part hP; rw [parts_coarseTypePartition] at hM'
    obtain rfl : M = M' := t.eq_of_mem_coarseType hM hM' haM (hPM' haP)
    exact (Finset.Subset.antisymm hPM'
      (t.coarse_block_subset_of_cross π hcross' hM hP haP haM)) ▸ hP

/-- Normalized height-$\eta(t)$ converse of the coarse-type split characterization. -/
theorem eq_coarseType_of_shifted_treeDist_split (t : CladeEquidistantTree X)
    (hcard : 2 ≤ Fintype.card X) (π : Finpartition (Finset.univ : Finset X))
    (hπ : 2 ≤ π.parts.card) (h : ℝ)
    (hwithin : ∀ P ∈ π.parts, ∀ a ∈ P, ∀ b ∈ P,
      (t.shiftHeight (2 * (t.maxInnerDepth - t.height))).treeDist a b < 2 * h)
    (hcross : ∀ P ∈ π.parts, ∀ Q ∈ π.parts, P ≠ Q → ∀ a ∈ P, ∀ b ∈ Q,
      (t.shiftHeight (2 * (t.maxInnerDepth - t.height))).treeDist a b = 2 * h) :
    π.parts = t.coarseType ∧ h = t.maxInnerDepth := by
  have res := (t.shiftHeight (2 * (t.maxInnerDepth - t.height))).eq_coarseType_of_treeDist_split
    hcard π hπ h hwithin hcross
  rw [shiftHeight_coarseType, shiftHeight_height] at res; exact ⟨res.1, by linarith [res.2]⟩

/-- Full characterization of `π.parts = t.coarseType` via the height-split condition. -/
theorem parts_eq_coarseType_iff (t : CladeEquidistantTree X) (hcard : 2 ≤ Fintype.card X)
    (ht : 0 < t.height) (π : Finpartition (Finset.univ : Finset X)) (hπ : 2 ≤ π.parts.card) :
    π.parts = t.coarseType ↔ ∃ h : ℝ,
        (∀ P ∈ π.parts, ∀ a ∈ P, ∀ b ∈ P, t.treeDist a b < 2 * h) ∧
        (∀ P ∈ π.parts, ∀ Q ∈ π.parts, P ≠ Q → ∀ a ∈ P, ∀ b ∈ Q, t.treeDist a b = 2 * h) := by
  refine ⟨fun heq ↦ ⟨t.height, fun P hP a ha b hb ↦ ?_, fun P hP Q hQ hPQ a ha b hb ↦ ?_⟩,
    fun ⟨h, hwithin, hcross⟩ ↦ (t.eq_coarseType_of_treeDist_split hcard π hπ h hwithin hcross).1⟩
  · rw [heq] at hP; exact t.treeDist_lt_of_mem_coarseType ht hP ha hb
  · rw [heq] at hP hQ; exact t.treeDist_eq_of_mem_coarseType_ne hP hQ hPQ ha hb
end CoarseType

/-! ### 5. Concrete Nontrivial Witnesses -/

section Witnesses

/-- Pairwise distance matrix `(2, 4, 6, 4, 6, 6)` on `Fin 4` over `ℕ`. -/
def caterpillarFourNatDist (a b : Fin 4) : ℕ :=
  if a = b then 0 else if a.val < 2 ∧ b.val < 2 then 2 else if a.val < 3 ∧ b.val < 3 then 4 else 6

/-- Three-point property for the `(2, 4, 6, 4, 6, 6)` distance matrix on `Fin 4`. -/
theorem caterpillarFourDist_isThreePoint :
    IsThreePoint (fun a b : Fin 4 ↦ (caterpillarFourNatDist a b : ℝ)) := by
  rw [isThreePoint_iff_max_le]
  refine ⟨fun a b ↦ ?_, fun a ↦ by simp [caterpillarFourNatDist], fun a b c hab hac hbc ↦ ?_⟩
  · have h : caterpillarFourNatDist a b = caterpillarFourNatDist b a := by
      dsimp [caterpillarFourNatDist]; by_cases he : a = b; · subst he; simp
      simp only [he, Ne.symm he, ↓reduceIte]
      by_cases h1 : a.val < 2 <;> by_cases h2 : b.val < 2 <;>
        by_cases h3 : a.val < 3 <;> by_cases h4 : b.val < 3 <;> simp [h1, h2, h3, h4]
    exact congrArg Nat.cast h
  · have h : caterpillarFourNatDist a c ≤
        max (caterpillarFourNatDist a b) (caterpillarFourNatDist b c) := by
      dsimp [caterpillarFourNatDist]; simp only [hab, hac, hbc, ↓reduceIte]
      by_cases ha3 : a.val < 3 <;> by_cases hb3 : b.val < 3 <;> by_cases hc3 : c.val < 3
      · by_cases ha2 : a.val < 2 <;> by_cases hb2 : b.val < 2 <;> by_cases hc2 : c.val < 2 <;>
          (split_ifs <;> omega)
      all_goals (split_ifs <;> omega)
    exact_mod_cast h

/-- Concrete 4-taxon binary caterpillar tree of height `3` with distances `(2, 4, 6, 4, 6, 6)`. -/
noncomputable def caterpillarFourTree : CladeEquidistantTree (Fin 4) :=
  ofThreePoint (fun a b : Fin 4 ↦ (caterpillarFourNatDist a b : ℝ))
    caterpillarFourDist_isThreePoint

/-- The leaf height of `caterpillarFourTree` is `3`. -/
theorem caterpillarFourTree_height : caterpillarFourTree.height = 3 := by
  change pairDiam (fun a b : Fin 4 ↦ (caterpillarFourNatDist a b : ℝ)) Finset.univ / 2 = 3
  have hdiam : pairDiam (fun a b : Fin 4 ↦ (caterpillarFourNatDist a b : ℝ)) Finset.univ = 6 := by
    apply le_antisymm
    · refine pairDiam_le_of_forall _
        ⟨((0 : Fin 4), (3 : Fin 4)),
          Finset.mem_offDiag.mpr ⟨Finset.mem_univ _, Finset.mem_univ _, by decide⟩⟩
        fun x _ y _ _ ↦ ?_
      fin_cases x <;> fin_cases y <;> norm_num [caterpillarFourNatDist]
    · exact (by norm_num [caterpillarFourNatDist] :
          (6 : ℝ) ≤ (caterpillarFourNatDist (0 : Fin 4) (3 : Fin 4) : ℝ)).trans
        (le_pairDiam (fun a b : Fin 4 ↦ (caterpillarFourNatDist a b : ℝ))
          (Finset.mem_univ (0 : Fin 4)) (Finset.mem_univ (3 : Fin 4)) (by decide))
  rw [hdiam]; norm_num

/-- Exact pairwise distance vector `(2, 4, 6, 4, 6, 6)` for `caterpillarFourTree`. -/
theorem caterpillarFourTree_treeDist :
    caterpillarFourTree.treeDist 0 1 = 2 ∧ caterpillarFourTree.treeDist 0 2 = 4 ∧
    caterpillarFourTree.treeDist 0 3 = 6 ∧ caterpillarFourTree.treeDist 1 2 = 4 ∧
    caterpillarFourTree.treeDist 1 3 = 6 ∧ caterpillarFourTree.treeDist 2 3 = 6 := by
  have h := ofThreePoint_treeDist (fun a b : Fin 4 ↦ (caterpillarFourNatDist a b : ℝ))
    caterpillarFourDist_isThreePoint
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
  · rw [show caterpillarFourTree.treeDist = _ from h]; norm_num [caterpillarFourNatDist]

/-- Shifting `caterpillarFourTree` by `-5` produces negative off-diagonal distances while preserving
`IsThreePoint`. -/
theorem caterpillarFourTree_shifted_negative :
    (caterpillarFourTree.shiftHeight (-5)).treeDist 0 1 < 0 ∧
    IsThreePoint (caterpillarFourTree.shiftHeight (-5)).treeDist := by
  refine ⟨?_, (caterpillarFourTree.shiftHeight (-5)).treeDist_isThreePoint⟩
  rw [shiftHeight_treeDist, shiftDist_of_ne _ _ (by decide), caterpillarFourTree_treeDist.1]
  norm_num

private lemma laminar_singleton_left {X : Type*} (x : X) (C : Finset X) :
    {x} ⊆ C ∨ C ⊆ {x} ∨ Disjoint {x} C := by
  classical
  by_cases hx : x ∈ C
  · exact Or.inl (Finset.singleton_subset_iff.mpr hx)
  · exact Or.inr (Or.inr (Finset.disjoint_singleton_left.mpr hx))

private lemma fin3_singleton_ssubset_univ (x : Fin 3) : ({x} : Finset (Fin 3)) ⊂ Finset.univ := by
  fin_cases x <;> exact Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ _, fun h ↦ by
    first
    | (have hm : (1 : Fin 3) ∈ ({0} : Finset (Fin 3)) := h ▸ Finset.mem_univ 1; simp at hm)
    | (have hm : (0 : Fin 3) ∈ ({1} : Finset (Fin 3)) := h ▸ Finset.mem_univ 0; simp at hm)
    | (have hm : (0 : Fin 3) ∈ ({2} : Finset (Fin 3)) := h ▸ Finset.mem_univ 0; simp at hm)⟩

/-- Concrete 3-taxon star tree on `Fin 3` of height `1`. -/
def starTreeThree : CladeEquidistantTree (Fin 3) where
  height := 1; clades := {Finset.univ, {0}, {1}, {2}}; innerDepth _ := 0
  univ_mem := by simp
  singleton_mem x := by fin_cases x <;> simp
  nonempty_of_mem C hC := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hC
    rcases hC with rfl | rfl | rfl | rfl
    · exact ⟨0, Finset.mem_univ _⟩
    · exact ⟨0, Finset.mem_singleton_self _⟩
    · exact ⟨1, Finset.mem_singleton_self _⟩
    · exact ⟨2, Finset.mem_singleton_self _⟩
  laminar C₁ h₁ _ _ := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at h₁
    rcases h₁ with rfl | rfl | rfl | rfl
    · exact Or.inr (Or.inl (Finset.subset_univ _))
    all_goals exact laminar_singleton_left _ _
  non_unary C hC hcard := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hC
    rcases hC with rfl | rfl | rfl | rfl
    · exact ⟨{0}, by simp, {1}, by simp, fin3_singleton_ssubset_univ 0,
        fin3_singleton_ssubset_univ 1, by decide⟩
    all_goals simp at hcard
  depth_univ := rfl
  depth_strict_mono C₁ h₁ C₂ _ hcard hss := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at h₁
    rcases h₁ with rfl | rfl | rfl | rfl
    · exact absurd (Finset.card_le_card (Finset.subset_univ C₂))
        (not_le_of_gt (Finset.card_lt_card hss))
    all_goals simp at hcard
  depth_default _ _ := rfl

private lemma starTreeThree_singleton_coarse (x : Fin 3) :
    ({x} : Finset (Fin 3)) ∈ starTreeThree.coarseType := by
  rw [coarseType_def, mem_maxProperSubclades]
  refine ⟨starTreeThree.singleton_mem x, fin3_singleton_ssubset_univ x, fun E hE hss hsub ↦ ?_⟩
  simp only [starTreeThree, Finset.mem_insert, Finset.mem_singleton] at hE
  rcases hE with rfl | rfl | rfl | rfl; · exact absurd rfl hss.ne
  all_goals fin_cases x <;> first | rfl |
    (exfalso; simp only [Finset.singleton_subset_iff, Finset.mem_singleton] at hsub; revert hsub
     decide)

/-- `starTreeThree` is not binary, has empty `nonRootInnerClades`, zero depth extrema, and
coarse type `{{0}, {1}, {2}}` of cardinality `3`. -/
theorem starTreeThree_invariants :
    ¬ starTreeThree.IsBinary ∧ starTreeThree.nonRootInnerClades = ∅ ∧
    starTreeThree.minInnerDepth = 0 ∧ starTreeThree.maxInnerDepth = 0 ∧
    starTreeThree.coarseType = {{0}, {1}, {2}} ∧ starTreeThree.coarseType.card = 3 := by
  have hcoarse : starTreeThree.coarseType = {{0}, {1}, {2}} := by
    ext D; simp only [Finset.mem_insert, Finset.mem_singleton]; constructor
    · intro hD; have hmem := (mem_coarseType.mp hD).1; have hss := (mem_coarseType.mp hD).2.1
      simp only [starTreeThree, Finset.mem_insert, Finset.mem_singleton] at hmem
      rcases hmem with rfl | rfl | rfl | rfl; · exact absurd rfl hss.ne
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
    · rintro (rfl | rfl | rfl) <;> exact starTreeThree_singleton_coarse _
  have hnonroot : starTreeThree.nonRootInnerClades = ∅ := by
    ext C
    simp only [mem_nonRootInnerClades, starTreeThree, Finset.mem_insert, Finset.mem_singleton,
      Finset.notMem_empty, iff_false, not_and]
    rintro (rfl | rfl | rfl | rfl) hcard hne; · exact hne rfl
    all_goals simp at hcard
  have hnotbin : ¬ starTreeThree.IsBinary := fun hb ↦ by
    have hc : starTreeThree.coarseType.card = 2 := hb Finset.univ starTreeThree.univ_mem (by decide)
    rw [hcoarse] at hc; revert hc; decide
  have hmin : starTreeThree.minInnerDepth = 0 := by
    simp only [minInnerDepth, hnonroot, Finset.not_nonempty_empty, ↓reduceDIte]
  have hmax : starTreeThree.maxInnerDepth = 0 := by
    have huniv : Finset.univ ∈ starTreeThree.innerClades :=
      mem_innerClades.mpr ⟨starTreeThree.univ_mem, by decide⟩
    have hne : starTreeThree.innerClades.Nonempty := ⟨Finset.univ, huniv⟩
    simp only [maxInnerDepth, hne, ↓reduceDIte]
    exact le_antisymm (Finset.sup'_le hne _ fun _ _ ↦ rfl.le)
      (Finset.le_sup' starTreeThree.innerDepth huniv)
  exact ⟨hnotbin, hnonroot, hmin, hmax, hcoarse, by rw [hcoarse]; decide⟩

/-- Negative witness: the path metric on `Fin 3` (`0 - 1 - 2` with `d 0 2 = 2`) fails
`IsThreePoint`. -/
theorem not_isThreePoint_pathThree :
    ¬ IsThreePoint (fun a b : Fin 3 ↦ |(a : ℝ) - (b : ℝ)|) := by
  intro h; have hle := h.max_le_of_ne (by decide : (0 : Fin 3) ≠ 1) (by decide : (0 : Fin 3) ≠ 2)
    (by decide : (1 : Fin 3) ≠ 2); norm_num at hle

/-- Sharpness witness: nonnegativity is essential for the unrestricted ultrametric inequality. -/
theorem exists_isThreePoint_neg_offDiag :
    ∃ d : Fin 2 → Fin 2 → ℝ,
      IsThreePoint d ∧ ¬ (∀ a b c : Fin 2, d a c ≤ max (d a b) (d b c)) := by
  refine ⟨fun a b ↦ if a = b then 0 else -2, ?_, fun h ↦ ?_⟩
  · rw [isThreePoint_iff_max_le]; refine ⟨fun a b ↦ by fin_cases a <;> fin_cases b <;> simp,
      fun a ↦ by simp, fun a b c hab hac hbc ↦ by omega⟩
  · have h0 := h 0 1 0; simp at h0; norm_num at h0
end Witnesses
end CladeEquidistantTree

end PhylogeneticTree

end
