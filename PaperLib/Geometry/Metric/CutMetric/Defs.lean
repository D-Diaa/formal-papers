module

public import PaperLib.Combinatorics.Hypergraph.Defs
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Analysis.Normed.Lp.PiLp

/-!
# Cut Pseudometrics, Rectilinear Embeddability, Nesting Hypergraphs, and Two-Distance Graph Spaces

This module defines the foundational geometric and combinatorial structures for rectilinear
($\ell_1$) embeddability of finite metric and pseudometric spaces:

- **Cuts and cut pseudometrics** (`PaperLib.Metric.Cut`, `PaperLib.Metric.Cut.mk'`,
  `PaperLib.Metric.Cut.cutDist`, `PaperLib.Metric.cutSumDist`): nontrivial bipartitions
  $\{S, S^c\}$ represented as unordered pairs in `Sym2 (Set X)`, their $\{0, 1\}$-valued cut
  pseudometrics, and weighted sums.
- **Cut decompositions, the cut cone, and $\ell_1$-dimension**
  (`PaperLib.Metric.HasCutDecomposition`, `PaperLib.Metric.InCutCone`,
  `PaperLib.Metric.IsRectilinearEmbeddable`, `PaperLib.Metric.l1Dim`): positive cut decompositions,
  membership in the cut cone $\mathrm{CUT}_n$, isometric embeddability into finite-dimensional
  rectilinear spaces `PiLp 1 (fun _ : Fin m ↦ ℝ)`, and the minimal rectilinear dimension `l1Dim`.
- **Incompatibility, asteroid triplets, and the nesting hypergraph**
  (`PaperLib.Metric.Cut.Incompatible`, `PaperLib.Metric.Cut.IsAsteroidTriplet`,
  `PaperLib.Metric.nestingHypergraph`): crossing cut pairs, pairwise disjoint asteroid triplets,
  and the Bandelt--Chepoi--Laurent nesting hypergraph $\Gamma(\mathcal{C})$.
- **Two-distance graph metric spaces** (`PaperLib.SimpleGraph.TwoDistSpace`): the metric space on
  the vertices of a simple graph $G$ assigning distance $b$ to adjacent pairs and $a$ to
  nonadjacent distinct pairs when $0 < a \le b \le 2a$, together with diameter and
  independent-set / clique characterizations.

## Main definitions

- `PaperLib.Metric.Cut`, `PaperLib.Metric.Cut.mk'`, `PaperLib.Metric.Cut.cutDist`,
  `PaperLib.Metric.cutSumDist`.
- `PaperLib.Metric.HasCutDecomposition`, `PaperLib.Metric.InCutCone`,
  `PaperLib.Metric.IsRectilinearEmbeddable`, `PaperLib.Metric.l1Dim`.
- `PaperLib.Metric.Cut.Incompatible`, `PaperLib.Metric.Cut.IsAsteroidTriplet`,
  `PaperLib.Metric.nestingHypergraph`.
- `PaperLib.SimpleGraph.TwoDistSpace`, `PaperLib.SimpleGraph.TwoDistSpace.equiv`,
  `PaperLib.SimpleGraph.TwoDistSpace.instMetricSpace`.

## Main results

- `PaperLib.Metric.Cut.cutDist_triangle`, `PaperLib.Metric.Cut.not_incompatible_iff_exists_subset`,
  `PaperLib.Metric.cutSumDist_triangle`.
- `PaperLib.Metric.not_incompatible_of_isProperColoring_eq`,
  `PaperLib.Metric.not_isAsteroidTriplet_of_isProperColoring_eq`.
- `PaperLib.SimpleGraph.TwoDistSpace.diam_univ_eq_b`,
  `PaperLib.SimpleGraph.TwoDistSpace.diam_univ_eq_a`,
  `PaperLib.SimpleGraph.TwoDistSpace.isIndepSet_iff_diam_lt_b`,
  `PaperLib.SimpleGraph.TwoDistSpace.isClique_iff_diam_lt_b`,
  `PaperLib.SimpleGraph.TwoDistSpace.isClique_iff_diam_compl_lt_b`.

## References

- Michel Marie Deza and Monique Laurent, *Geometry of Cuts and Metrics*, Algorithms and
  Combinatorics 15, Springer, Berlin, 1997, `doi:10.1007/978-3-642-04295-9`.
- David Avis and Michel Deza, *The cut cone, $L^1$ embeddability, complexity, and multicommodity
  flows*, Networks 21 (1991), 595--617, `doi:10.1002/net.3230210602`.
- Jiří Matoušek, *Lectures on Discrete Geometry*, Graduate Texts in Mathematics 212, Springer,
  New York, 2002, `doi:10.1007/978-1-4613-0039-7`.
-/

public section

open scoped BigOperators

namespace PaperLib.Metric

section Cuts

variable {X : Type*}

/-- A nontrivial *cut* of `X`: an unordered pair `s(S, Sᶜ)` of nonempty complementary subsets of
`X`. -/
@[ext]
structure Cut (X : Type*) where
  /-- The unordered pair `{S, Sᶜ}` of complementary nonempty sides. -/
  sides : Sym2 (Set X)
  /-- Every side of a cut is nonempty. -/
  nonempty_of_mem : ∀ S ∈ sides, S.Nonempty
  /-- The two sides of a cut are complements of each other. -/
  compl_of_mem : ∀ S T, sides = s(S, T) → T = Sᶜ

namespace Cut

/-- Membership of a subset `S : Set X` as one of the two sides of a cut `c : Cut X`. -/
instance : Membership (Set X) (Cut X) :=
  ⟨fun c S ↦ S ∈ c.sides⟩

@[simp]
theorem mem_sides_iff {c : Cut X} {S : Set X} : S ∈ c.sides ↔ S ∈ c :=
  Iff.rfl

/-- Construct a `Cut X` from a nonempty proper subset `S` (so `S` and `Sᶜ` are both nonempty). -/
def mk' (S : Set X) (hS : S.Nonempty) (hSc : Sᶜ.Nonempty) : Cut X where
  sides := s(S, Sᶜ)
  nonempty_of_mem T hT := by
    rcases Sym2.mem_iff.mp hT with rfl | rfl <;> assumption
  compl_of_mem A B h := by
    rcases Sym2.eq_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rfl
    · exact (compl_compl S).symm

@[simp]
theorem mem_mk'_iff {S T : Set X} {hS : S.Nonempty} {hSc : Sᶜ.Nonempty} :
    T ∈ mk' S hS hSc ↔ T = S ∨ T = Sᶜ :=
  Sym2.mem_iff

/-- Replacing a side `S` by its complement `Sᶜ` yields the same cut. -/
theorem mk'_compl (S : Set X) (hS : S.Nonempty) (hSc : Sᶜ.Nonempty) :
    mk' Sᶜ hSc (by simpa using hS) = mk' S hS hSc := by
  apply Cut.ext
  change s(Sᶜ, Sᶜᶜ) = s(S, Sᶜ)
  rw [compl_compl, Sym2.eq_swap]

/-- Two `mk'` cuts are equal if and only if their defining subsets are equal or complementary. -/
theorem mk'_eq_mk'_iff {S T : Set X} {hS : S.Nonempty} {hSc : Sᶜ.Nonempty}
    {hT : T.Nonempty} {hTc : Tᶜ.Nonempty} :
    mk' S hS hSc = mk' T hT hTc ↔ S = T ∨ S = Tᶜ := by
  rw [Cut.ext_iff]
  change s(S, Sᶜ) = s(T, Tᶜ) ↔ S = T ∨ S = Tᶜ
  rw [Sym2.eq_iff]
  constructor
  · rintro (⟨h1, -⟩ | ⟨h1, -⟩)
    · exact Or.inl h1
    · exact Or.inr h1
  · rintro (rfl | rfl)
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr ⟨rfl, compl_compl T⟩

/-- Every cut possesses at least one side. -/
theorem exists_mem (c : Cut X) : ∃ S : Set X, S ∈ c :=
  ⟨c.sides.out.1, Sym2.out_fst_mem c.sides⟩

/-- The complement of any side of a cut is again a side of the same cut. -/
theorem compl_mem {c : Cut X} {S : Set X} (hS : S ∈ c) : Sᶜ ∈ c := by
  obtain ⟨T, hT⟩ := Sym2.mem_iff_exists.mp hS
  have hTc : T = Sᶜ := c.compl_of_mem S T hT
  rw [← mem_sides_iff, hT, hTc]
  exact Sym2.mem_mk_right S Sᶜ

/-- Every side of a cut is nonempty. -/
theorem nonempty_of_mem_cut {c : Cut X} {S : Set X} (hS : S ∈ c) : S.Nonempty :=
  c.nonempty_of_mem S hS

/-- Every side of a cut is a proper subset of `X`. -/
theorem ne_univ_of_mem {c : Cut X} {S : Set X} (hS : S ∈ c) : S ≠ Set.univ := by
  intro h
  have hSc : (Sᶜ).Nonempty := c.nonempty_of_mem_cut (c.compl_mem hS)
  simp [h] at hSc

/-- Any two sides of the same cut are either equal or complementary. -/
theorem eq_or_eq_compl_of_mem {c : Cut X} {S T : Set X} (hS : S ∈ c) (hT : T ∈ c) :
    T = S ∨ T = Sᶜ := by
  obtain ⟨U, hU⟩ := Sym2.mem_iff_exists.mp hS
  have hUc : U = Sᶜ := c.compl_of_mem S U hU
  have hTm : T ∈ s(S, Sᶜ) := by
    rw [← hUc, ← hU]
    exact hT
  exact Sym2.mem_iff.mp hTm

/-- Membership characterization for a cut given one of its sides. -/
theorem mem_iff_eq_or_eq_compl {c : Cut X} {S : Set X} (hS : S ∈ c) {T : Set X} :
    T ∈ c ↔ T = S ∨ T = Sᶜ :=
  ⟨c.eq_or_eq_compl_of_mem hS, fun h ↦ h.elim (fun h1 ↦ h1 ▸ hS) (fun h2 ↦ h2 ▸ c.compl_mem hS)⟩

/-- Any cut equals `Cut.mk'` constructed from either of its sides. -/
theorem eq_mk'_of_mem {c : Cut X} {S : Set X} (hS : S ∈ c) :
    c = mk' S (c.nonempty_of_mem_cut hS) (c.nonempty_of_mem_cut (c.compl_mem hS)) := by
  obtain ⟨T, hT⟩ := Sym2.mem_iff_exists.mp hS
  have hTc : T = Sᶜ := c.compl_of_mem S T hT
  apply Cut.ext
  change c.sides = s(S, Sᶜ)
  rw [hT, hTc]

/-- Finiteness of `Cut X` when the ground type `X` is finite. -/
instance [Finite X] : Finite (Cut X) :=
  Finite.of_injective Cut.sides (fun _ _ h ↦ Cut.ext h)

/-- `Fintype` instance for `Cut X` when the ground type `X` is a `Fintype`. -/
noncomputable instance [Fintype X] : Fintype (Cut X) :=
  Fintype.ofFinite (Cut X)

/-- The *cut pseudometric* associated with a cut `c : Cut X`: equal to `1` if `x` and `y` lie on
opposite sides of `c`, and `0` otherwise. -/
noncomputable def cutDist (c : Cut X) (x y : X) : ℝ :=
  @ite ℝ (∃ S ∈ c, x ∈ S ∧ y ∉ S) (Classical.propDecidable _) 1 0

/-- Definitional unfolding of `PaperLib.Metric.Cut.cutDist`. -/
theorem cutDist_def (c : Cut X) (x y : X) :
    c.cutDist x y = @ite ℝ (∃ S ∈ c, x ∈ S ∧ y ∉ S) (Classical.propDecidable _) 1 0 := by
  rfl

@[simp]
theorem cutDist_self (c : Cut X) (x : X) : c.cutDist x x = 0 := by
  classical
  simp [cutDist_def]

/-- Symmetry of the cut pseudometric `c.cutDist`. -/
theorem cutDist_comm (c : Cut X) (x y : X) : c.cutDist x y = c.cutDist y x := by
  classical
  have hiff : (∃ S ∈ c, x ∈ S ∧ y ∉ S) ↔ (∃ S ∈ c, y ∈ S ∧ x ∉ S) :=
    ⟨fun ⟨S, hS, hx, hy⟩ ↦ ⟨Sᶜ, c.compl_mem hS, hy, not_not.mpr hx⟩,
      fun ⟨S, hS, hy, hx⟩ ↦ ⟨Sᶜ, c.compl_mem hS, hx, not_not.mpr hy⟩⟩
  simp [cutDist_def, hiff]

/-- Nonnegativity of `c.cutDist`. -/
theorem cutDist_nonneg (c : Cut X) (x y : X) : 0 ≤ c.cutDist x y := by
  classical
  rw [cutDist_def]
  split_ifs <;> norm_num

/-- Upper bound `c.cutDist x y ≤ 1`. -/
theorem cutDist_le_one (c : Cut X) (x y : X) : c.cutDist x y ≤ 1 := by
  classical
  rw [cutDist_def]
  split_ifs <;> norm_num

/-- Characterization of `c.cutDist x y = 1`. -/
theorem cutDist_eq_one_iff (c : Cut X) (x y : X) :
    c.cutDist x y = 1 ↔ ∃ S ∈ c, x ∈ S ∧ y ∉ S := by
  classical
  rw [cutDist_def]
  split_ifs with h
  · simp [h]
  · simp [h]

/-- Characterization of `c.cutDist x y = 0`. -/
theorem cutDist_eq_zero_iff (c : Cut X) (x y : X) :
    c.cutDist x y = 0 ↔ ¬ ∃ S ∈ c, x ∈ S ∧ y ∉ S := by
  classical
  rw [cutDist_def]
  split_ifs with h
  · simp [h]
  · simp [h]

/-- Characterization of `c.cutDist x y = 0` as both points lying in the exact same sides of `c`. -/
theorem cutDist_eq_zero_iff_mem_iff (c : Cut X) (x y : X) :
    c.cutDist x y = 0 ↔ ∀ S ∈ c, (x ∈ S ↔ y ∈ S) := by
  rw [cutDist_eq_zero_iff]
  constructor
  · intro h S hS
    constructor
    · intro hx
      by_contra hy
      exact h ⟨S, hS, hx, hy⟩
    · intro hy
      by_contra hx
      exact h ⟨Sᶜ, c.compl_mem hS, hx, not_not.mpr hy⟩
  · rintro h ⟨S, hS, hx, hy⟩
    exact hy ((h S hS).mp hx)

@[simp]
theorem cutDist_mk' (S : Set X) (hS : S.Nonempty) (hSc : Sᶜ.Nonempty) (x y : X) :
    (mk' S hS hSc).cutDist x y = @ite ℝ (x ∈ S ↔ y ∈ S) (Classical.propDecidable _) 0 1 := by
  classical
  rw [cutDist_def]
  by_cases hx : x ∈ S <;> by_cases hy : y ∈ S <;> simp [hx, hy]

/-- Triangle inequality for the cut pseudometric `c.cutDist`. -/
theorem cutDist_triangle (c : Cut X) (x y z : X) :
    c.cutDist x z ≤ c.cutDist x y + c.cutDist y z := by
  classical
  rw [cutDist_def]
  split_ifs with h
  · obtain ⟨S, hS, hx, hz⟩ := h
    by_cases hy : y ∈ S
    · have hyz : c.cutDist y z = 1 := (c.cutDist_eq_one_iff y z).mpr ⟨S, hS, hy, hz⟩
      linarith [c.cutDist_nonneg x y]
    · have hxy : c.cutDist x y = 1 := (c.cutDist_eq_one_iff x y).mpr ⟨S, hS, hx, hy⟩
      linarith [c.cutDist_nonneg y z]
  · exact add_nonneg (c.cutDist_nonneg x y) (c.cutDist_nonneg y z)

/-- Two cuts `c₁, c₂ : Cut X` are *incompatible* (or crossing) if every side of `c₁` meets
every side of `c₂`. -/
def Incompatible (c₁ c₂ : Cut X) : Prop :=
  ∀ S ∈ c₁, ∀ T ∈ c₂, (S ∩ T).Nonempty

/-- Definitional unfolding of `PaperLib.Metric.Cut.Incompatible`. -/
theorem incompatible_def (c₁ c₂ : Cut X) :
    c₁.Incompatible c₂ ↔ ∀ S ∈ c₁, ∀ T ∈ c₂, (S ∩ T).Nonempty :=
  Iff.rfl

/-- Logical characterization of `PaperLib.Metric.Cut.Incompatible`. -/
@[grind =]
theorem incompatible_iff {c₁ c₂ : Cut X} :
    c₁.Incompatible c₂ ↔ ∀ S ∈ c₁, ∀ T ∈ c₂, (S ∩ T).Nonempty :=
  Iff.rfl

/-- Symmetry of cut incompatibility. -/
theorem Incompatible.symm {c₁ c₂ : Cut X} (h : c₁.Incompatible c₂) : c₂.Incompatible c₁ :=
  fun T hT S hS ↦ Set.inter_comm S T ▸ h S hS T hT

/-- No cut is incompatible with itself. -/
theorem Incompatible.irrefl (c : Cut X) : ¬ c.Incompatible c := by
  intro h
  obtain ⟨S, hS⟩ := c.exists_mem
  have hne := h S hS Sᶜ (c.compl_mem hS)
  simp at hne

/-- Incompatible cuts are distinct. -/
theorem Incompatible.ne {c₁ c₂ : Cut X} (h : c₁.Incompatible c₂) : c₁ ≠ c₂ :=
  fun heq ↦ Incompatible.irrefl c₁ (heq ▸ h)

/-- Characterization of incompatibility in terms of `Cut.mk'`. -/
theorem incompatible_mk' {S T : Set X} {hS : S.Nonempty} {hSc : Sᶜ.Nonempty}
    {hT : T.Nonempty} {hTc : Tᶜ.Nonempty} :
    (mk' S hS hSc).Incompatible (mk' T hT hTc) ↔
      (S ∩ T).Nonempty ∧ (S ∩ Tᶜ).Nonempty ∧ (Sᶜ ∩ T).Nonempty ∧ (Sᶜ ∩ Tᶜ).Nonempty := by
  rw [incompatible_iff]
  simp only [mem_mk'_iff, or_imp, forall_and, forall_eq, and_assoc]
  tauto

/-- Two cuts are compatible (not incompatible) if and only if they possess disjoint sides. -/
theorem not_incompatible_iff_exists_disjoint {c₁ c₂ : Cut X} :
    ¬ c₁.Incompatible c₂ ↔ ∃ S ∈ c₁, ∃ T ∈ c₂, Disjoint S T := by
  rw [incompatible_iff]
  simp only [not_forall, Set.not_nonempty_iff_eq_empty, ← Set.disjoint_iff_inter_eq_empty]
  exact ⟨fun ⟨S, hS, T, hT, h⟩ ↦ ⟨S, hS, T, hT, h⟩, fun ⟨S, hS, T, hT, h⟩ ↦ ⟨S, hS, T, hT, h⟩⟩

/-- Two cuts are compatible (not incompatible) if and only if some side of `c₁` is contained in
some side of `c₂`. -/
theorem not_incompatible_iff_exists_subset {c₁ c₂ : Cut X} :
    ¬ c₁.Incompatible c₂ ↔ ∃ S ∈ c₁, ∃ T ∈ c₂, S ⊆ T := by
  rw [not_incompatible_iff_exists_disjoint]
  constructor
  · rintro ⟨S, hS, T, hT, hdisj⟩
    exact ⟨S, hS, Tᶜ, c₂.compl_mem hT, hdisj.subset_compl_right⟩
  · rintro ⟨S, hS, T, hT, hsub⟩
    exact ⟨S, hS, Tᶜ, c₂.compl_mem hT, _root_.disjoint_compl_right.mono_left hsub⟩

/-- Three cuts `c₁, c₂, c₃ : Cut X` form an *asteroid triplet* if they are pairwise distinct and
admit pairwise disjoint sides `S₁ ∈ c₁`, `S₂ ∈ c₂`, `S₃ ∈ c₃`. -/
def IsAsteroidTriplet (c₁ c₂ c₃ : Cut X) : Prop :=
  c₁ ≠ c₂ ∧ c₂ ≠ c₃ ∧ c₁ ≠ c₃ ∧
    ∃ S₁ ∈ c₁, ∃ S₂ ∈ c₂, ∃ S₃ ∈ c₃,
      Disjoint S₁ S₂ ∧ Disjoint S₂ S₃ ∧ Disjoint S₁ S₃

/-- Definitional unfolding of `PaperLib.Metric.Cut.IsAsteroidTriplet`. -/
theorem isAsteroidTriplet_def (c₁ c₂ c₃ : Cut X) :
    IsAsteroidTriplet c₁ c₂ c₃ ↔
      c₁ ≠ c₂ ∧ c₂ ≠ c₃ ∧ c₁ ≠ c₃ ∧
        ∃ S₁ ∈ c₁, ∃ S₂ ∈ c₂, ∃ S₃ ∈ c₃,
          Disjoint S₁ S₂ ∧ Disjoint S₂ S₃ ∧ Disjoint S₁ S₃ :=
  Iff.rfl

/-- Unfolding characterization of `PaperLib.Metric.Cut.IsAsteroidTriplet`. -/
@[grind =]
theorem isAsteroidTriplet_iff (c₁ c₂ c₃ : Cut X) :
    IsAsteroidTriplet c₁ c₂ c₃ ↔
      c₁ ≠ c₂ ∧ c₂ ≠ c₃ ∧ c₁ ≠ c₃ ∧
        ∃ S₁ ∈ c₁, ∃ S₂ ∈ c₂, ∃ S₃ ∈ c₃,
          Disjoint S₁ S₂ ∧ Disjoint S₂ S₃ ∧ Disjoint S₁ S₃ :=
  Iff.rfl

/-- Any three cuts possessing pairwise disjoint sides automatically form a pairwise distinct
asteroid triplet. -/
theorem isAsteroidTriplet_of_disjoint {c₁ c₂ c₃ : Cut X} {S₁ S₂ S₃ : Set X}
    (h₁ : S₁ ∈ c₁) (h₂ : S₂ ∈ c₂) (h₃ : S₃ ∈ c₃)
    (h₁₂ : Disjoint S₁ S₂) (h₂₃ : Disjoint S₂ S₃) (h₁₃ : Disjoint S₁ S₃) :
    IsAsteroidTriplet c₁ c₂ c₃ := by
  have ne_of_mem_disj : ∀ {a b c : Cut X} {A B C : Set X},
      A ∈ a → B ∈ b → C ∈ c → Disjoint A B → Disjoint B C → Disjoint A C → a ≠ b := by
    intro a b c A B C ha hb hc hab hbc hac heq
    subst heq
    rcases a.eq_or_eq_compl_of_mem ha hb with rfl | hcompl
    · exact (a.nonempty_of_mem_cut ha).ne_empty (_root_.disjoint_self.mp hab)
    · obtain ⟨x, hx⟩ := c.nonempty_of_mem_cut hc
      have hxAB : x ∈ A ∪ B := by rw [hcompl, Set.union_compl_self]; trivial
      rcases hxAB with hA | hB
      · exact Set.disjoint_left.mp hac hA hx
      · exact Set.disjoint_left.mp hbc hB hx
  refine ⟨ne_of_mem_disj h₁ h₂ h₃ h₁₂ h₂₃ h₁₃, ne_of_mem_disj h₂ h₃ h₁ h₂₃ h₁₃.symm h₁₂.symm,
    ne_of_mem_disj h₁ h₃ h₂ h₁₃ h₂₃.symm h₁₂, S₁, h₁, S₂, h₂, S₃, h₃, h₁₂, h₂₃, h₁₃⟩

/-- Swapping the first two cuts preserves `IsAsteroidTriplet`. -/
theorem IsAsteroidTriplet.swap_left {c₁ c₂ c₃ : Cut X} (h : IsAsteroidTriplet c₁ c₂ c₃) :
    IsAsteroidTriplet c₂ c₁ c₃ := by
  rcases h with ⟨h₁₂, h₂₃, h₁₃, S₁, m₁, S₂, m₂, S₃, m₃, d₁₂, d₂₃, d₁₃⟩
  exact ⟨h₁₂.symm, h₁₃, h₂₃, S₂, m₂, S₁, m₁, S₃, m₃, d₁₂.symm, d₁₃, d₂₃⟩

/-- Swapping the last two cuts preserves `IsAsteroidTriplet`. -/
theorem IsAsteroidTriplet.swap_right {c₁ c₂ c₃ : Cut X} (h : IsAsteroidTriplet c₁ c₂ c₃) :
    IsAsteroidTriplet c₁ c₃ c₂ := by
  rcases h with ⟨h₁₂, h₂₃, h₁₃, S₁, m₁, S₂, m₂, S₃, m₃, d₁₂, d₂₃, d₁₃⟩
  exact ⟨h₁₃, h₂₃.symm, h₁₂, S₁, m₁, S₃, m₃, S₂, m₂, d₁₃, d₂₃.symm, d₁₂⟩

/-- Cyclic permutation preserves `IsAsteroidTriplet`. -/
theorem IsAsteroidTriplet.cycle {c₁ c₂ c₃ : Cut X} (h : IsAsteroidTriplet c₁ c₂ c₃) :
    IsAsteroidTriplet c₂ c₃ c₁ :=
  h.swap_left.swap_right

/-- Swapping the outer cuts preserves `IsAsteroidTriplet`. -/
theorem IsAsteroidTriplet.symm_outer {c₁ c₂ c₃ : Cut X} (h : IsAsteroidTriplet c₁ c₂ c₃) :
    IsAsteroidTriplet c₃ c₂ c₁ :=
  h.swap_right.swap_left.swap_right

/-- The first two cuts of an asteroid triplet are compatible. -/
theorem IsAsteroidTriplet.not_incompatible_left {c₁ c₂ c₃ : Cut X}
    (h : IsAsteroidTriplet c₁ c₂ c₃) : ¬ c₁.Incompatible c₂ := by
  rcases h with ⟨-, -, -, S₁, m₁, S₂, m₂, -, -, d₁₂, -, -⟩
  exact not_incompatible_iff_exists_disjoint.mpr ⟨S₁, m₁, S₂, m₂, d₁₂⟩

/-- The last two cuts of an asteroid triplet are compatible. -/
theorem IsAsteroidTriplet.not_incompatible_right {c₁ c₂ c₃ : Cut X}
    (h : IsAsteroidTriplet c₁ c₂ c₃) : ¬ c₂.Incompatible c₃ :=
  h.cycle.not_incompatible_left

/-- The outer two cuts of an asteroid triplet are compatible. -/
theorem IsAsteroidTriplet.not_incompatible_outer {c₁ c₂ c₃ : Cut X}
    (h : IsAsteroidTriplet c₁ c₂ c₃) : ¬ c₁.Incompatible c₃ :=
  h.swap_right.not_incompatible_left

end Cut

end Cuts

section CutConeAndDimension

variable {X : Type*}

/-- Weighted sum of cut pseudometrics over a finite cut family `C : Finset (Cut X)` with weight
function `w : Cut X → ℝ`. -/
noncomputable def cutSumDist (C : Finset (Cut X)) (w : Cut X → ℝ) (x y : X) : ℝ :=
  ∑ c ∈ C, w c * c.cutDist x y

/-- Definitional unfolding of `PaperLib.Metric.cutSumDist`. -/
theorem cutSumDist_def (C : Finset (Cut X)) (w : Cut X → ℝ) (x y : X) :
    cutSumDist C w x y = ∑ c ∈ C, w c * c.cutDist x y := by
  rfl

@[simp]
theorem cutSumDist_empty (w : Cut X → ℝ) (x y : X) : cutSumDist ∅ w x y = 0 := by
  simp [cutSumDist_def]

@[simp]
theorem cutSumDist_self (C : Finset (Cut X)) (w : Cut X → ℝ) (x : X) :
    cutSumDist C w x x = 0 := by
  simp [cutSumDist_def]

/-- Symmetry of `PaperLib.Metric.cutSumDist`. -/
theorem cutSumDist_comm (C : Finset (Cut X)) (w : Cut X → ℝ) (x y : X) :
    cutSumDist C w x y = cutSumDist C w y x := by
  simp_rw [cutSumDist_def, Cut.cutDist_comm]

/-- Nonnegativity of `PaperLib.Metric.cutSumDist` under nonnegative cut weights. -/
theorem cutSumDist_nonneg {C : Finset (Cut X)} {w : Cut X → ℝ} (hw : ∀ c ∈ C, 0 ≤ w c)
    (x y : X) : 0 ≤ cutSumDist C w x y :=
  Finset.sum_nonneg fun c hc ↦ mul_nonneg (hw c hc) (c.cutDist_nonneg x y)

/-- Triangle inequality for `PaperLib.Metric.cutSumDist` under nonnegative cut weights. -/
theorem cutSumDist_triangle {C : Finset (Cut X)} {w : Cut X → ℝ} (hw : ∀ c ∈ C, 0 ≤ w c)
    (x y z : X) : cutSumDist C w x z ≤ cutSumDist C w x y + cutSumDist C w y z := by
  simp only [cutSumDist_def, ← Finset.sum_add_distrib, ← mul_add]
  exact Finset.sum_le_sum fun c hc ↦ mul_le_mul_of_nonneg_left (c.cutDist_triangle x y z) (hw c hc)

/-- A pseudometric space `X` admits a *positive cut decomposition* `(C, w)` if `w c > 0` for all
`c ∈ C` and `dist x y = cutSumDist C w x y` for all `x, y : X`. -/
def HasCutDecomposition (X : Type*) [PseudoMetricSpace X] (C : Finset (Cut X))
    (w : Cut X → ℝ) : Prop :=
  (∀ c ∈ C, 0 < w c) ∧ ∀ x y : X, dist x y = cutSumDist C w x y

/-- Definitional unfolding of `PaperLib.Metric.HasCutDecomposition`. -/
theorem hasCutDecomposition_def (X : Type*) [PseudoMetricSpace X] (C : Finset (Cut X))
    (w : Cut X → ℝ) :
    HasCutDecomposition X C w ↔ (∀ c ∈ C, 0 < w c) ∧ ∀ x y : X, dist x y = cutSumDist C w x y :=
  Iff.rfl

/-- Logical characterization of `PaperLib.Metric.HasCutDecomposition`. -/
@[grind =]
theorem hasCutDecomposition_iff {X : Type*} [PseudoMetricSpace X] {C : Finset (Cut X)}
    {w : Cut X → ℝ} :
    HasCutDecomposition X C w ↔ (∀ c ∈ C, 0 < w c) ∧ ∀ x y : X, dist x y = cutSumDist C w x y :=
  Iff.rfl

/-- Every cut in a positive cut decomposition carries strictly positive weight. -/
theorem HasCutDecomposition.pos_of_mem {X : Type*} [PseudoMetricSpace X] {C : Finset (Cut X)}
    {w : Cut X → ℝ} (h : HasCutDecomposition X C w) {c : Cut X} (hc : c ∈ C) : 0 < w c :=
  h.1 c hc

/-- Every positive cut decomposition recovers the metric `dist` identically. -/
theorem HasCutDecomposition.dist_eq {X : Type*} [PseudoMetricSpace X] {C : Finset (Cut X)}
    {w : Cut X → ℝ} (h : HasCutDecomposition X C w) (x y : X) :
    dist x y = cutSumDist C w x y :=
  h.2 x y

/-- A pseudometric space `X` lies in the *cut cone* (`InCutCone X`) if its pseudometric admits a
positive cut decomposition. -/
def InCutCone (X : Type*) [PseudoMetricSpace X] : Prop :=
  ∃ (C : Finset (Cut X)) (w : Cut X → ℝ), HasCutDecomposition X C w

/-- Definitional unfolding of `PaperLib.Metric.InCutCone`. -/
theorem inCutCone_def (X : Type*) [PseudoMetricSpace X] :
    InCutCone X ↔ ∃ (C : Finset (Cut X)) (w : Cut X → ℝ), HasCutDecomposition X C w :=
  Iff.rfl

/-- Logical characterization of `PaperLib.Metric.InCutCone`. -/
@[grind =]
theorem inCutCone_iff {X : Type*} [PseudoMetricSpace X] :
    InCutCone X ↔ ∃ (C : Finset (Cut X)) (w : Cut X → ℝ), HasCutDecomposition X C w :=
  Iff.rfl

/-- A pseudometric space `X` is *`m`-embeddable into rectilinear space* (`ℝ^m_1`) if there exists
an isometric embedding `f : X → PiLp 1 (fun _ : Fin m ↦ ℝ)`. -/
def IsRectilinearEmbeddable (X : Type*) [PseudoMetricSpace X] (m : ℕ) : Prop :=
  ∃ f : X → PiLp 1 (fun _ : Fin m ↦ ℝ), Isometry f

/-- Definitional unfolding of `PaperLib.Metric.IsRectilinearEmbeddable`. -/
theorem isRectilinearEmbeddable_def (X : Type*) [PseudoMetricSpace X] (m : ℕ) :
    IsRectilinearEmbeddable X m ↔ ∃ f : X → PiLp 1 (fun _ : Fin m ↦ ℝ), Isometry f :=
  Iff.rfl

/-- Logical characterization of `PaperLib.Metric.IsRectilinearEmbeddable`. -/
@[grind =]
theorem isRectilinearEmbeddable_iff {X : Type*} [PseudoMetricSpace X] {m : ℕ} :
    IsRectilinearEmbeddable X m ↔ ∃ f : X → PiLp 1 (fun _ : Fin m ↦ ℝ), Isometry f :=
  Iff.rfl

/-- Monotonicity of `m`-embeddability into rectilinear space with respect to ambient dimension. -/
theorem IsRectilinearEmbeddable.mono {X : Type*} [PseudoMetricSpace X] {m n : ℕ} (hmn : m ≤ n)
    (hm : IsRectilinearEmbeddable X m) : IsRectilinearEmbeddable X n := by
  obtain ⟨f, hf⟩ := hm
  let g : X → PiLp 1 (fun _ : Fin n ↦ ℝ) := fun x ↦
    WithLp.toLp 1 (fun i : Fin n ↦ if hi : i.1 < m then f x ⟨i.1, hi⟩ else 0)
  refine ⟨g, isometry_iff_dist_eq.mpr fun x y ↦ ?_⟩
  rw [PiLp.dist_eq_of_L1]
  let e : Fin (m + (n - m)) ≃ Fin n := finCongr (Nat.add_sub_of_le hmn)
  have hsum : (∑ i : Fin n, dist (g x i) (g y i)) =
      ∑ i : Fin (m + (n - m)), dist (g x (e i)) (g y (e i)) :=
    (e.sum_comp (fun i ↦ dist (g x i) (g y i))).symm
  rw [hsum, Fin.sum_univ_add]
  have h1 : (∑ i : Fin m, dist (g x (e (Fin.castAdd (n - m) i)))
      (g y (e (Fin.castAdd (n - m) i)))) = dist x y := by
    rw [← hf.dist_eq x y, PiLp.dist_eq_of_L1]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hi : (e (Fin.castAdd (n - m) i)).1 < m := by simp [e]
    simp only [g, dite_eq_left hi]
    rfl
  have h2 : (∑ i : Fin (n - m), dist (g x (e (Fin.natAdd m i)))
      (g y (e (Fin.natAdd m i)))) = 0 := by
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    have hi : ¬ (e (Fin.natAdd m i)).1 < m := by simp [e]
    simp [g, dite_eq_right hi]
  rw [h1, h2, add_zero]

/-- Characterization of `0`-dimensional rectilinear embeddability for a pseudometric space. -/
theorem isRectilinearEmbeddable_zero_iff {X : Type*} [PseudoMetricSpace X] :
    IsRectilinearEmbeddable X 0 ↔ ∀ x y : X, dist x y = 0 := by
  constructor
  · rintro ⟨f, hf⟩ x y
    rw [← hf.dist_eq x y, Subsingleton.elim (f x) (f y), dist_self]
  · intro h
    refine ⟨fun _ ↦ 0, isometry_iff_dist_eq.mpr fun x y ↦ ?_⟩
    simp [h x y]

/-- Every subsingleton pseudometric space embeds isometrically into `ℝ^m_1` for any `m : ℕ`. -/
theorem isRectilinearEmbeddable_of_subsingleton {X : Type*} [PseudoMetricSpace X] [Subsingleton X]
    (m : ℕ) : IsRectilinearEmbeddable X m :=
  (isRectilinearEmbeddable_zero_iff.mpr fun x y ↦ by
    rw [Subsingleton.elim x y, dist_self]).mono (Nat.zero_le m)

/-- The *$\ell_1$-dimension* of a pseudometric space `X`: the infimum of all dimensions `m : ℕ`
such that `X` embeds isometrically into `ℝ^m_1` (equal to `⊤` if no finite rectilinear embedding
exists). -/
noncomputable def l1Dim (X : Type*) [PseudoMetricSpace X] : ℕ∞ :=
  ⨅ (m : ℕ) (_ : IsRectilinearEmbeddable X m), (m : ℕ∞)

/-- Definitional unfolding of `PaperLib.Metric.l1Dim`. -/
theorem l1Dim_def (X : Type*) [PseudoMetricSpace X] :
    l1Dim X = ⨅ (m : ℕ) (_ : IsRectilinearEmbeddable X m), (m : ℕ∞) := by
  rfl

/-- Characterization of upper bounds `l1Dim X ≤ k` in terms of `k`-embeddability. -/
theorem l1Dim_le_iff {X : Type*} [PseudoMetricSpace X] {k : ℕ} :
    l1Dim X ≤ k ↔ IsRectilinearEmbeddable X k := by
  constructor
  · intro hle
    by_contra hk
    have hlow : ((k + 1 : ℕ) : ℕ∞) ≤ l1Dim X := by
      refine le_iInf₂ fun m hm ↦ Nat.cast_le.mpr ?_
      by_contra hlt
      exact hk (hm.mono (by omega))
    have hcontr : ((k + 1 : ℕ) : ℕ∞) ≤ (k : ℕ∞) := hlow.trans hle
    exact absurd (Nat.cast_le.mp hcontr) (by omega)
  · intro hk
    exact iInf₂_le k hk

/-- Characterization of lower bounds `k ≤ l1Dim X`. -/
theorem le_l1Dim_iff {X : Type*} [PseudoMetricSpace X] {k : ℕ} :
    (k : ℕ∞) ≤ l1Dim X ↔ ∀ m : ℕ, IsRectilinearEmbeddable X m → k ≤ m := by
  simp [l1Dim_def]

/-- Every subsingleton pseudometric space has $\ell_1$-dimension `0`. -/
theorem l1Dim_eq_zero_of_subsingleton {X : Type*} [PseudoMetricSpace X] [Subsingleton X] :
    l1Dim X = 0 :=
  le_antisymm (l1Dim_le_iff.mpr (isRectilinearEmbeddable_of_subsingleton 0)) bot_le

/-- Any pseudometric space with a pair of points at positive distance has $\ell_1$-dimension at
least `1`. -/
theorem one_le_l1Dim_of_exists_dist_pos {X : Type*} [PseudoMetricSpace X]
    (h : ∃ x y : X, 0 < dist x y) : 1 ≤ l1Dim X := by
  rw [← Nat.cast_one, le_l1Dim_iff]
  intro m hm
  by_contra hm0
  have hz : m = 0 := by omega
  subst hz
  obtain ⟨x, y, hxy⟩ := h
  exact absurd (isRectilinearEmbeddable_zero_iff.mp hm x y) hxy.ne'

/-- `l1Dim X ≠ ⊤` if and only if `X` embeds isometrically into some finite-dimensional rectilinear
space. -/
theorem l1Dim_ne_top_iff {X : Type*} [PseudoMetricSpace X] :
    l1Dim X ≠ ⊤ ↔ ∃ m : ℕ, IsRectilinearEmbeddable X m := by
  constructor
  · intro hne
    obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.mp hne
    exact ⟨m, l1Dim_le_iff.mp hm.symm.le⟩
  · rintro ⟨m, hm⟩
    exact ne_top_of_le_ne_top (ENat.natCast_ne_top m) (l1Dim_le_iff.mpr hm)

end CutConeAndDimension

section NestingHypergraph

variable {X : Type*}

/-- The *nesting hypergraph* $\Gamma(\mathcal{C})$ of a cut family `C : Set (Cut X)`: vertex set
`C` and hyperedges consisting of all incompatible cut pairs `{c₁, c₂}` and all asteroid triplets
`{c₁, c₂, c₃}` within `C`. -/
def nestingHypergraph (C : Set (Cut X)) : Hypergraph (Cut X) where
  vertexSet := C
  edgeSet :=
    {e | (∃ c₁ ∈ C, ∃ c₂ ∈ C, c₁.Incompatible c₂ ∧ e = {c₁, c₂}) ∨
      (∃ c₁ ∈ C, ∃ c₂ ∈ C, ∃ c₃ ∈ C, Cut.IsAsteroidTriplet c₁ c₂ c₃ ∧ e = {c₁, c₂, c₃})}
  subset_vertexSet_of_mem_edgeSet' := by
    rintro e (⟨c₁, hc₁, c₂, hc₂, -, rfl⟩ | ⟨c₁, hc₁, c₂, hc₂, c₃, hc₃, -, rfl⟩)
    · exact Set.pair_subset hc₁ hc₂
    · exact Set.insert_subset hc₁ (Set.pair_subset hc₂ hc₃)

@[simp]
theorem nestingHypergraph_vertexSet (C : Set (Cut X)) :
    (nestingHypergraph C).vertexSet = C := by
  rfl

/-- Membership characterization for hyperedges of `PaperLib.Metric.nestingHypergraph C`. -/
@[grind =]
theorem mem_nestingHypergraph_edgeSet_iff {C : Set (Cut X)} {e : Set (Cut X)} :
    e ∈ (nestingHypergraph C).edgeSet ↔
      (∃ c₁ ∈ C, ∃ c₂ ∈ C, c₁.Incompatible c₂ ∧ e = {c₁, c₂}) ∨
      (∃ c₁ ∈ C, ∃ c₂ ∈ C, ∃ c₃ ∈ C, Cut.IsAsteroidTriplet c₁ c₂ c₃ ∧ e = {c₁, c₂, c₃}) :=
  Iff.rfl

/-- Characterization of proper colorings of the nesting hypergraph
`PaperLib.Metric.nestingHypergraph C`: no incompatible cut pair in `C` is monochromatic, and no
asteroid triplet in `C` is monochromatic. -/
theorem isProperColoring_nestingHypergraph_iff {α : Type*} {C : Set (Cut X)}
    {col : Cut X → α} :
    (nestingHypergraph C).IsProperColoring col ↔
      (∀ c₁ ∈ C, ∀ c₂ ∈ C, c₁.Incompatible c₂ → col c₁ ≠ col c₂) ∧
      (∀ c₁ ∈ C, ∀ c₂ ∈ C, ∀ c₃ ∈ C, Cut.IsAsteroidTriplet c₁ c₂ c₃ →
        ¬ (col c₁ = col c₂ ∧ col c₂ = col c₃)) := by
  rw [Hypergraph.isProperColoring_def]
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · intro c₁ hc₁ c₂ hc₂ hinc
      have he : ({c₁, c₂} : Set (Cut X)) ∈ (nestingHypergraph C).edgeSet :=
        mem_nestingHypergraph_edgeSet_iff.mpr (Or.inl ⟨c₁, hc₁, c₂, hc₂, hinc, rfl⟩)
      obtain ⟨u, hu, v, hv, huv⟩ := h {c₁, c₂} he
      rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
      · exact (huv rfl).elim
      · exact huv
      · exact huv.symm
      · exact (huv rfl).elim
    · intro c₁ hc₁ c₂ hc₂ c₃ hc₃ hast ⟨h12, h23⟩
      have he : ({c₁, c₂, c₃} : Set (Cut X)) ∈ (nestingHypergraph C).edgeSet :=
        mem_nestingHypergraph_edgeSet_iff.mpr
          (Or.inr ⟨c₁, hc₁, c₂, hc₂, c₃, hc₃, hast, rfl⟩)
      obtain ⟨u, hu, v, hv, huv⟩ := h {c₁, c₂, c₃} he
      rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl <;>
        simp_all
  · rintro ⟨hpair, hast⟩ e he
    rcases mem_nestingHypergraph_edgeSet_iff.mp he with
      ⟨c₁, hc₁, c₂, hc₂, hinc, rfl⟩ | ⟨c₁, hc₁, c₂, hc₂, c₃, hc₃, hat, rfl⟩
    · exact ⟨c₁, Set.mem_insert _ _, c₂, Set.mem_insert_of_mem _ rfl, hpair c₁ hc₁ c₂ hc₂ hinc⟩
    · have hne := hast c₁ hc₁ c₂ hc₂ c₃ hc₃ hat
      by_cases h12 : col c₁ = col c₂
      · refine ⟨c₂, Set.mem_insert_of_mem _ (Set.mem_insert _ _), c₃, ?_,
          fun h23 ↦ hne ⟨h12, h23⟩⟩
        exact Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ rfl)
      · exact ⟨c₁, Set.mem_insert _ _, c₂, Set.mem_insert_of_mem _ (Set.mem_insert _ _), h12⟩

/-- Within any single color class of a proper coloring of `nestingHypergraph C`, no two cuts are
incompatible. -/
theorem not_incompatible_of_isProperColoring_eq {α : Type*} {C : Set (Cut X)}
    {col : Cut X → α} (hcol : (nestingHypergraph C).IsProperColoring col)
    {c₁ c₂ : Cut X} (hc₁ : c₁ ∈ C) (hc₂ : c₂ ∈ C) (heq : col c₁ = col c₂) :
    ¬ c₁.Incompatible c₂ :=
  fun hinc ↦ (isProperColoring_nestingHypergraph_iff.mp hcol).1 c₁ hc₁ c₂ hc₂ hinc heq

/-- Within any single color class of a proper coloring of `nestingHypergraph C`, no three cuts form
an asteroid triplet. -/
theorem not_isAsteroidTriplet_of_isProperColoring_eq {α : Type*} {C : Set (Cut X)}
    {col : Cut X → α} (hcol : (nestingHypergraph C).IsProperColoring col)
    {c₁ c₂ c₃ : Cut X} (hc₁ : c₁ ∈ C) (hc₂ : c₂ ∈ C) (hc₃ : c₃ ∈ C)
    (h12 : col c₁ = col c₂) (h23 : col c₂ = col c₃) :
    ¬ Cut.IsAsteroidTriplet c₁ c₂ c₃ :=
  fun hat ↦ (isProperColoring_nestingHypergraph_iff.mp hcol).2 c₁ hc₁ c₂ hc₂ c₃ hc₃ hat ⟨h12, h23⟩

end NestingHypergraph

end PaperLib.Metric

namespace PaperLib.SimpleGraph

section TwoDistSpace

/-- The *two-distance graph metric space* associated with a simple graph `G : SimpleGraph V` and
real parameters `a, b : ℝ`: vertices carry `dist x y = b` when adjacent in `G` and `dist x y = a`
when distinct and nonadjacent (which forms a metric space whenever `0 < a ≤ b ≤ 2 * a`). -/
@[ext]
structure TwoDistSpace {V : Type*} (G : SimpleGraph V) (a b : ℝ) where
  /-- The underlying vertex in `V`. -/
  val : V

namespace TwoDistSpace

variable {V : Type*} {G : SimpleGraph V} {a b : ℝ}

/-- Canonical equivalence between `TwoDistSpace G a b` and the vertex type `V`. -/
def equiv : TwoDistSpace G a b ≃ V where
  toFun := TwoDistSpace.val
  invFun := TwoDistSpace.mk
  left_inv _ := rfl
  right_inv _ := rfl

@[simp]
theorem equiv_apply (x : TwoDistSpace G a b) : equiv x = x.val := by
  rfl

@[simp]
theorem equiv_symm_apply (v : V) :
    (equiv (G := G) (a := a) (b := b)).symm v = mk v := by
  rfl

@[simp]
theorem val_mk (v : V) : (TwoDistSpace.mk (G := G) (a := a) (b := b) v).val = v :=
  rfl

@[simp]
theorem mk_val (x : TwoDistSpace G a b) : TwoDistSpace.mk (G := G) (a := a) (b := b) x.val = x :=
  rfl

/-- `Fintype` instance on `TwoDistSpace G a b` transferred from `V`. -/
instance [Fintype V] : Fintype (TwoDistSpace G a b) :=
  Fintype.ofEquiv V equiv.symm

/-- `DecidableEq` instance on `TwoDistSpace G a b` transferred from `V`. -/
instance [DecidableEq V] : DecidableEq (TwoDistSpace G a b) :=
  equiv.decidableEq

/-- `Nonempty` instance on `TwoDistSpace G a b` transferred from `V`. -/
instance [Nonempty V] : Nonempty (TwoDistSpace G a b) :=
  ⟨equiv.symm (Classical.arbitrary V)⟩

/-- `Subsingleton` instance on `TwoDistSpace G a b` transferred from `V`. -/
instance [Subsingleton V] : Subsingleton (TwoDistSpace G a b) :=
  equiv.injective.subsingleton

/-- `Nontrivial` instance on `TwoDistSpace G a b` transferred from `V`. -/
instance [Nontrivial V] : Nontrivial (TwoDistSpace G a b) :=
  equiv.symm.injective.nontrivial

/-- `Finite` instance on `TwoDistSpace G a b` transferred from `V`. -/
instance [Finite V] : Finite (TwoDistSpace G a b) :=
  Finite.of_equiv V equiv.symm

/-- Metric space structure on `TwoDistSpace G a b` when `0 < a ≤ b ≤ 2 * a`, assigning distance
`b` to `G`-adjacent vertices and `a` to distinct nonadjacent vertices. -/
noncomputable instance instMetricSpace [Fact (0 < a)] [Fact (a ≤ b)] [Fact (b ≤ 2 * a)] :
    MetricSpace (TwoDistSpace G a b) where
  dist x y := @ite ℝ (x = y) (Classical.propDecidable _) 0
    (@ite ℝ (G.Adj x.val y.val) (Classical.propDecidable _) b a)
  dist_self x := by simp
  dist_comm x y := by
    classical
    by_cases hxy : x = y
    · subst hxy; simp
    · have hyx : y ≠ x := Ne.symm hxy
      simp [hxy, hyx, G.adj_comm]
  dist_triangle x y z := by
    classical
    have ha : 0 < a := Fact.out
    have hab : a ≤ b := Fact.out
    have hba : b ≤ 2 * a := Fact.out
    by_cases hxz : x = z
    · subst hxz
      simp only [↓reduceIte]
      have hpos : ∀ u v : TwoDistSpace G a b,
          0 ≤ @ite ℝ (u = v) (Classical.propDecidable _) 0
            (@ite ℝ (G.Adj u.val v.val) (Classical.propDecidable _) b a) := fun u v ↦ by
        split_ifs <;> linarith
      exact add_nonneg (hpos x y) (hpos y x)
    · by_cases hxy : x = y
      · subst hxy
        simp
      · by_cases hyz : y = z
        · subst hyz
          simp
        · simp only [hxz, ↓reduceIte, hxy, hyz]
          split_ifs <;> linarith
  eq_of_dist_eq_zero {x y} h := by
    classical
    have ha : 0 < a := Fact.out
    have hab : a ≤ b := Fact.out
    by_contra hne
    simp only [hne, ↓reduceIte] at h
    split_ifs at h <;> linarith

/-- Compactness of `TwoDistSpace G a b` when the vertex type `V` is finite. -/
instance [Finite V] [Fact (0 < a)] [Fact (a ≤ b)] [Fact (b ≤ 2 * a)] :
    CompactSpace (TwoDistSpace G a b) :=
  Finite.compactSpace

section MetricProperties

variable [Fact (0 < a)] [Fact (a ≤ b)] [Fact (b ≤ 2 * a)]

/-- Explicit piecewise formula for `dist` on `TwoDistSpace G a b`. -/
theorem dist_eq_ite (x y : TwoDistSpace G a b) :
    Dist.dist x y = @ite ℝ (x = y) (Classical.propDecidable _) 0
      (@ite ℝ (G.Adj x.val y.val) (Classical.propDecidable _) b a) :=
  rfl

/-- Adjacent vertices in `G` have distance `b` in `TwoDistSpace G a b`. -/
theorem dist_eq_b_of_adj {x y : TwoDistSpace G a b} (hadj : G.Adj x.val y.val) :
    Dist.dist x y = b := by
  classical
  have hne : x ≠ y := fun h ↦ G.ne_of_adj hadj (congrArg val h)
  simp [dist_eq_ite, hne, hadj]

/-- Distinct nonadjacent vertices in `G` have distance `a` in `TwoDistSpace G a b`. -/
theorem dist_eq_a_of_not_adj {x y : TwoDistSpace G a b} (hne : x ≠ y)
    (hnadj : ¬ G.Adj x.val y.val) : Dist.dist x y = a := by
  classical
  simp [dist_eq_ite, hne, hnadj]

private theorem dist_le_b (x y : TwoDistSpace G a b) : Dist.dist x y ≤ b := by
  classical
  have ha : 0 < a := Fact.out
  have hab : a ≤ b := Fact.out
  rw [dist_eq_ite]
  split_ifs <;> linarith

private theorem isBounded_subset (s : Set (TwoDistSpace G a b)) : Bornology.IsBounded s :=
  (Metric.isBounded_iff.mpr ⟨b, fun x _ y _ ↦ dist_le_b x y⟩).subset (Set.subset_univ _)

/-- The metric diameter of `TwoDistSpace G a b` is at most `b`. -/
theorem diam_univ_le_b : Metric.diam (Set.univ : Set (TwoDistSpace G a b)) ≤ b := by
  have ha : 0 < a := Fact.out
  have hab : a ≤ b := Fact.out
  exact Metric.diam_le_of_forall_dist_le (by linarith) fun x _ y _ ↦ dist_le_b x y

/-- If `G` contains at least one edge, then `TwoDistSpace G a b` has diameter `b`. -/
theorem diam_univ_eq_b (hadj : ∃ u v : V, G.Adj u v) :
    Metric.diam (Set.univ : Set (TwoDistSpace G a b)) = b := by
  obtain ⟨u, v, huv⟩ := hadj
  refine le_antisymm diam_univ_le_b ?_
  calc
    b = Dist.dist (mk (G := G) (a := a) (b := b) u) (mk v) := (dist_eq_b_of_adj huv).symm
    _ ≤ Metric.diam (Set.univ : Set (TwoDistSpace G a b)) :=
      Metric.dist_le_diam_of_mem (isBounded_subset Set.univ) (Set.mem_univ _) (Set.mem_univ _)

/-- If `G` is edgeless (`⊥`) and `V` is nontrivial, then `TwoDistSpace G a b` has diameter `a`. -/
theorem diam_univ_eq_a [Nontrivial V] (hbot : G = ⊥) :
    Metric.diam (Set.univ : Set (TwoDistSpace G a b)) = a := by
  have ha : 0 < a := Fact.out
  have hle : Metric.diam (Set.univ : Set (TwoDistSpace G a b)) ≤ a := by
    refine Metric.diam_le_of_forall_dist_le ha.le fun x _ y _ ↦ ?_
    by_cases hxy : x = y
    · subst hxy; simp [ha.le]
    · rw [dist_eq_a_of_not_adj hxy (by subst hbot; simp)]
  obtain ⟨u, v, huv⟩ := exists_pair_ne V
  have hge : a ≤ Metric.diam (Set.univ : Set (TwoDistSpace G a b)) := by
    have hne : (mk (G := G) (a := a) (b := b) u) ≠ mk v := fun h ↦ huv (congrArg val h)
    calc
      a = Dist.dist (mk (G := G) (a := a) (b := b) u) (mk v) :=
        (dist_eq_a_of_not_adj hne (by subst hbot; simp)).symm
      _ ≤ Metric.diam (Set.univ : Set (TwoDistSpace G a b)) :=
        Metric.dist_le_diam_of_mem (isBounded_subset Set.univ) (Set.mem_univ _) (Set.mem_univ _)
  exact le_antisymm hle hge

/-- When `a < b`, a vertex subset `S : Set V` is an independent set of `G` if and only if its
image in `TwoDistSpace G a b` has diameter strictly less than `b`. -/
theorem isIndepSet_iff_diam_lt_b (hab : a < b) (S : Set V) :
    G.IsIndepSet S ↔ Metric.diam ((TwoDistSpace.mk (G := G) (a := a) (b := b)) '' S) < b := by
  have ha : 0 < a := Fact.out
  rw [SimpleGraph.isIndepSet_iff]
  constructor
  · intro hS
    have hle : Metric.diam ((TwoDistSpace.mk (G := G) (a := a) (b := b)) '' S) ≤ a := by
      refine Metric.diam_le_of_forall_dist_le ha.le ?_
      rintro _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩
      by_cases huv : u = v
      · subst huv; simp [ha.le]
      · have hne : (mk (G := G) (a := a) (b := b) u) ≠ mk v := fun h ↦ huv (congrArg val h)
        rw [dist_eq_a_of_not_adj hne (hS hu hv huv)]
    exact lt_of_le_of_lt hle hab
  · intro hdiam u hu v hv _ hadj
    have hle : Dist.dist (mk (G := G) (a := a) (b := b) u) (mk v) ≤
        Metric.diam ((TwoDistSpace.mk (G := G) (a := a) (b := b)) '' S) :=
      Metric.dist_le_diam_of_mem (isBounded_subset _) ⟨u, hu, rfl⟩ ⟨v, hv, rfl⟩
    rw [dist_eq_b_of_adj hadj] at hle
    exact absurd (lt_of_le_of_lt hle hdiam) (lt_irrefl b)

/-- When `a < b`, a vertex subset `S : Set V` is a clique in `Gᶜ` if and only if its image in
`TwoDistSpace G a b` has diameter strictly less than `b`. -/
theorem compl_isClique_iff_diam_lt_b (hab : a < b) (S : Set V) :
    Gᶜ.IsClique S ↔ Metric.diam ((TwoDistSpace.mk (G := G) (a := a) (b := b)) '' S) < b := by
  rw [← isIndepSet_iff_diam_lt_b hab S, SimpleGraph.isIndepSet_iff, SimpleGraph.isClique_iff]
  simp only [Set.Pairwise, SimpleGraph.compl_adj]
  refine forall₂_congr fun u _ ↦ forall₂_congr fun v _ ↦ ?_
  constructor
  · intro h hne
    exact (h hne).2
  · intro h hne
    exact ⟨hne, h hne⟩

/-- When `a < b`, a vertex subset `S : Set V` is a clique in `G` if and only if its image in the
complement two-distance space `TwoDistSpace Gᶜ a b` has diameter strictly less than `b`. -/
theorem isClique_iff_diam_lt_b (hab : a < b) (S : Set V) :
    G.IsClique S ↔ Metric.diam ((TwoDistSpace.mk (G := Gᶜ) (a := a) (b := b)) '' S) < b := by
  simpa using compl_isClique_iff_diam_lt_b (G := Gᶜ) hab S

/-- Synonym of `isClique_iff_diam_lt_b` emphasizing the complement graph `Gᶜ`. -/
theorem isClique_iff_diam_compl_lt_b (hab : a < b) (S : Set V) :
    G.IsClique S ↔ Metric.diam ((TwoDistSpace.mk (G := Gᶜ) (a := a) (b := b)) '' S) < b :=
  isClique_iff_diam_lt_b hab S

end MetricProperties

end TwoDistSpace

end TwoDistSpace

end PaperLib.SimpleGraph
