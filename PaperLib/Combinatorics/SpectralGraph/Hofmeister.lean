/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.SpectralGraph.SpectralRadius
public import PaperLib.Combinatorics.TopologicalIndex.Degree
public import Mathlib.Combinatorics.SimpleGraph.Bipartite

import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Hofmeister's Quadratic-Mean Degree Bound and Equality Characterization

Formalizes Hofmeister's (1988) quadratic-mean degree lower bound on the adjacency spectral radius of
a finite simple graph, `√((∑ v, d(v) ^ 2) / |V|) ≤ G.adjSpectralRadius` (equivalently
`((1 / |V|) * ∑ v, d(v) ^ 2) ^ (1 / 2) ≤ G.adjSpectralRadius`), and the Hofmeister / Yu–Lu–Tian
(2004) characterization of equality for connected finite simple graphs: equality holds if and only
if `G` is regular or semi-regular bipartite.

## Main declarations

- **Semi-regular bipartite graphs**: `SimpleGraph.IsSemiRegularBipartiteWith`,
  `SimpleGraph.IsSemiRegularBipartite`, `SimpleGraph.IsSemiRegularBipartiteWith.symm`,
  `SimpleGraph.IsSemiRegularBipartiteWith.isBipartite`,
  `SimpleGraph.IsSemiRegularBipartiteWith.sum_sq_degree_eq`,
  `SimpleGraph.IsSemiRegularBipartiteWith.quadMeanDegree_eq`,
  `SimpleGraph.IsSemiRegularBipartiteWith.adjSpectralRadius_eq`,
  `SimpleGraph.IsSemiRegularBipartite.adjSpectralRadius_eq_quadMeanDegree`.
- **Degree vector & quadratic-mean degree**: `SimpleGraph.degreeVec`,
  `SimpleGraph.adjMatrix_mulVec_one`, `SimpleGraph.dotProduct_degreeVec_self`,
  `SimpleGraph.quadMeanDegree`, `SimpleGraph.quadMeanDegree_eq_rpow_one_div_card_mul_sum_sq_degree`,
  `SimpleGraph.IsRegularOfDegree.quadMeanDegree_eq`,
  `SimpleGraph.IsRegularOfDegree.adjSpectralRadius_eq`.
- **Rayleigh polarization & Hofmeister's bound**:
  `SimpleGraph.dotProduct_adjMatrix_mulVec_self_le_adjSpectralRadius_sq`,
  `SimpleGraph.dotProduct_adjMatrix_mulVec_self_eq_adjSpectralRadius_sq_iff`,
  `SimpleGraph.adjMatrix_mulVec_add_eq_of_dotProduct_sq`,
  `SimpleGraph.adjMatrix_mulVec_sub_eq_of_dotProduct_sq`,
  `SimpleGraph.sum_sq_degree_le_card_mul_adjSpectralRadius_sq`,
  `SimpleGraph.quadMeanDegree_le_adjSpectralRadius`,
  `SimpleGraph.rpow_one_div_card_mul_sum_sq_degree_le_adjSpectralRadius`.
- **Equality characterization & `[Nontrivial]` witnesses**:
  `SimpleGraph.IsRegular.adjSpectralRadius_eq_quadMeanDegree`,
  `SimpleGraph.adjSpectralRadius_eq_quadMeanDegree_of_isRegular_or_isSemiRegularBipartite`,
  `SimpleGraph.adjSpectralRadius_eq_quadMeanDegree_iff`,
  `SimpleGraph.adjSpectralRadius_eq_rpow_one_div_card_mul_sum_sq_degree_iff`,
  `SimpleGraph.Connected.adjSpectralRadius_eq_quadMeanDegree_iff`,
  `SimpleGraph.Connected.adjSpectralRadius_eq_rpow_one_div_card_mul_sum_sq_degree_iff`,
  `SimpleGraph.pathGraph_three_isSemiRegularBipartite`, `SimpleGraph.pathGraph_three_not_isRegular`,
  `SimpleGraph.completeGraph_fin_three_isRegular`,
  `SimpleGraph.completeGraph_fin_three_not_isSemiRegularBipartite`,
  `SimpleGraph.pathGraph_four_quadMeanDegree_lt_adjSpectralRadius`.
-/

@[expose] public section

open scoped Finset Matrix

namespace SimpleGraph

section DegreeVecAndQuadMean

variable {V : Type*}

/-- The real degree vector `v ↦ (G.degree v : ℝ)` of a locally finite simple graph `G`. -/
def degreeVec (G : SimpleGraph V) [G.LocallyFinite] : V → ℝ := fun v ↦ (G.degree v : ℝ)

theorem degreeVec_def (G : SimpleGraph V) [G.LocallyFinite] :
    G.degreeVec = fun v ↦ (G.degree v : ℝ) := rfl

@[simp, grind =]
theorem degreeVec_apply (G : SimpleGraph V) [G.LocallyFinite] (v : V) :
    G.degreeVec v = (G.degree v : ℝ) := rfl

theorem degreeVec_nonneg (G : SimpleGraph V) [G.LocallyFinite] (v : V) : 0 ≤ G.degreeVec v :=
  Nat.cast_nonneg _

variable [Fintype V]

/-- Multiplying `G.adjMatrix ℝ` by the all-ones vector `1` produces `G.degreeVec`. -/
theorem adjMatrix_mulVec_one (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.adjMatrix ℝ *ᵥ (1 : V → ℝ) = G.degreeVec := by ext v; simp [degreeVec_apply]

/-- The squared Euclidean norm `G.degreeVec ⬝ᵥ G.degreeVec` equals `∑ v, (G.degree v : ℝ) ^ 2`. -/
theorem dotProduct_degreeVec_self (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.degreeVec ⬝ᵥ G.degreeVec = ∑ v : V, (G.degree v : ℝ) ^ 2 := by
  simp [dotProduct, degreeVec_apply, sq]

/-- The **quadratic-mean degree** `√((∑ v : V, (G.degree v : ℝ) ^ 2) / |V|)` of a finite simple
graph `G` (equal to `0` on an empty vertex type). -/
noncomputable def quadMeanDegree (G : SimpleGraph V) [DecidableRel G.Adj] : ℝ :=
  Real.sqrt ((∑ v : V, (G.degree v : ℝ) ^ 2) / Fintype.card V)

theorem quadMeanDegree_def (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.quadMeanDegree = Real.sqrt ((∑ v : V, (G.degree v : ℝ) ^ 2) / Fintype.card V) := rfl

theorem quadMeanDegree_nonneg (G : SimpleGraph V) [DecidableRel G.Adj] : 0 ≤ G.quadMeanDegree :=
  Real.sqrt_nonneg _

@[simp]
theorem quadMeanDegree_isEmpty [IsEmpty V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.quadMeanDegree = 0 := by simp [quadMeanDegree_def]

theorem sq_quadMeanDegree (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.quadMeanDegree ^ 2 = (∑ v : V, (G.degree v : ℝ) ^ 2) / Fintype.card V :=
  Real.sq_sqrt <| div_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Nat.cast_nonneg _)

/-- Equivalent real-power form of `SimpleGraph.quadMeanDegree`. -/
theorem quadMeanDegree_eq_rpow_one_div_card_mul_sum_sq_degree (G : SimpleGraph V)
    [DecidableRel G.Adj] : G.quadMeanDegree =
      ((1 / (Fintype.card V : ℝ)) * ∑ v : V, (G.degree v : ℝ) ^ 2) ^ ((1 : ℝ) / 2) := by
  rw [quadMeanDegree_def, Real.sqrt_eq_rpow, one_div_mul_eq_div]

/-- Graph isomorphisms preserve `SimpleGraph.quadMeanDegree`. -/
theorem Iso.quadMeanDegree_eq {W : Type*} [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
    [DecidableRel G.Adj] [DecidableRel H.Adj] (e : G ≃g H) :
    G.quadMeanDegree = H.quadMeanDegree := by
  rw [quadMeanDegree_def, quadMeanDegree_def, Fintype.card_congr e.toEquiv]; congr 2
  exact Fintype.sum_equiv e.toEquiv _ _ fun v ↦ by
    change (G.degree v : ℝ) ^ 2 = (H.degree (e v) : ℝ) ^ 2; rw [e.degree_eq v]

/-- For a `d`-regular finite simple graph on a nonempty vertex type, `G.quadMeanDegree = d`. -/
theorem IsRegularOfDegree.quadMeanDegree_eq [Nonempty V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {d : ℕ} (hd : G.IsRegularOfDegree d) : G.quadMeanDegree = d := by
  have hcard : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hsum : (∑ v : V, (G.degree v : ℝ) ^ 2) = (Fintype.card V : ℝ) * (d : ℝ) ^ 2 := by
    simp [hd.degree_eq, Finset.sum_const, nsmul_eq_mul]
  rw [quadMeanDegree_def, hsum, mul_div_cancel_left₀ _ hcard, Real.sqrt_sq (Nat.cast_nonneg d)]

/-- For a `d`-regular finite simple graph on a nonempty vertex type, `G.adjSpectralRadius = d`. -/
theorem IsRegularOfDegree.adjSpectralRadius_eq [Nonempty V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {d : ℕ} (hd : G.IsRegularOfDegree d) : G.adjSpectralRadius = d := by
  have hnn : ∀ i j : V, 0 ≤ G.adjMatrix ℝ i j := fun i j ↦ by
    simp only [adjMatrix_apply]; split_ifs <;> norm_num
  have hAv : G.adjMatrix ℝ *ᵥ (1 : V → ℝ) = (d : ℝ) • (1 : V → ℝ) := by
    ext v; rw [adjMatrix_mulVec_one, degreeVec_apply, hd v]; simp
  exact Matrix.realSpectralRadius_eq_of_mulVec_eq_smul hnn (fun _ ↦ zero_lt_one) hAv

end DegreeVecAndQuadMean

section SemiRegularBipartite

variable {V : Type*}

/-- A locally finite simple graph `G` is **semi-regular bipartite with** bipartition `(A, B)` and
part degrees `(d₁, d₂)` if `A` and `B` partition `Set.univ` into two nonempty disjoint independent
sets with constant vertex degrees `d₁` on `A` and `d₂` on `B`. -/
def IsSemiRegularBipartiteWith (G : SimpleGraph V) [G.LocallyFinite] (A B : Set V)
    (d₁ d₂ : ℕ) : Prop :=
  A.Nonempty ∧ B.Nonempty ∧ Disjoint A B ∧ A ∪ B = Set.univ ∧
    (∀ u v, G.Adj u v → (u ∈ A ∧ v ∈ B) ∨ (u ∈ B ∧ v ∈ A)) ∧
    (∀ v ∈ A, G.degree v = d₁) ∧ (∀ v ∈ B, G.degree v = d₂)

theorem isSemiRegularBipartiteWith_def (G : SimpleGraph V) [G.LocallyFinite] (A B : Set V)
    (d₁ d₂ : ℕ) : G.IsSemiRegularBipartiteWith A B d₁ d₂ ↔
      A.Nonempty ∧ B.Nonempty ∧ Disjoint A B ∧ A ∪ B = Set.univ ∧
        (∀ u v, G.Adj u v → (u ∈ A ∧ v ∈ B) ∨ (u ∈ B ∧ v ∈ A)) ∧
        (∀ v ∈ A, G.degree v = d₁) ∧ (∀ v ∈ B, G.degree v = d₂) := Iff.rfl

@[simp, grind =]
theorem isSemiRegularBipartiteWith_iff (G : SimpleGraph V) [G.LocallyFinite] (A B : Set V)
    (d₁ d₂ : ℕ) : G.IsSemiRegularBipartiteWith A B d₁ d₂ ↔
      A.Nonempty ∧ B.Nonempty ∧ Disjoint A B ∧ A ∪ B = Set.univ ∧
        (∀ u v, G.Adj u v → (u ∈ A ∧ v ∈ B) ∨ (u ∈ B ∧ v ∈ A)) ∧
        (∀ v ∈ A, G.degree v = d₁) ∧ (∀ v ∈ B, G.degree v = d₂) := Iff.rfl

/-- A locally finite simple graph `G` is **semi-regular bipartite** if there exist `A, B, d₁, d₂`
satisfying `G.IsSemiRegularBipartiteWith A B d₁ d₂`. -/
def IsSemiRegularBipartite (G : SimpleGraph V) [G.LocallyFinite] : Prop :=
  ∃ A B d₁ d₂, G.IsSemiRegularBipartiteWith A B d₁ d₂

theorem isSemiRegularBipartite_def (G : SimpleGraph V) [G.LocallyFinite] :
    G.IsSemiRegularBipartite ↔ ∃ A B d₁ d₂, G.IsSemiRegularBipartiteWith A B d₁ d₂ := Iff.rfl

@[simp, grind =]
theorem isSemiRegularBipartite_iff (G : SimpleGraph V) [G.LocallyFinite] :
    G.IsSemiRegularBipartite ↔ ∃ A B d₁ d₂, G.IsSemiRegularBipartiteWith A B d₁ d₂ := Iff.rfl

/-- Swapping `(A, B)` and `(d₁, d₂)` preserves `SimpleGraph.IsSemiRegularBipartiteWith`. -/
theorem IsSemiRegularBipartiteWith.symm {G : SimpleGraph V} [G.LocallyFinite] {A B : Set V}
    {d₁ d₂ : ℕ} (h : G.IsSemiRegularBipartiteWith A B d₁ d₂) :
    G.IsSemiRegularBipartiteWith B A d₂ d₁ :=
  let ⟨hA, hB, hdisj, hunion, hadj, hdegA, hdegB⟩ := h
  ⟨hB, hA, hdisj.symm, Set.union_comm A B ▸ hunion, fun u v huv ↦ (hadj u v huv).symm, hdegB, hdegA⟩

/-- Every `IsSemiRegularBipartiteWith` witness yields a Mathlib `IsBipartiteWith` witness. -/
theorem IsSemiRegularBipartiteWith.isBipartiteWith {G : SimpleGraph V} [G.LocallyFinite]
    {A B : Set V} {d₁ d₂ : ℕ} (h : G.IsSemiRegularBipartiteWith A B d₁ d₂) :
    G.IsBipartiteWith A B := ⟨h.2.2.1, fun _ _ huv ↦ h.2.2.2.2.1 _ _ huv⟩

/-- Every graph satisfying `IsSemiRegularBipartiteWith` is bipartite. -/
theorem IsSemiRegularBipartiteWith.isBipartite {G : SimpleGraph V} [G.LocallyFinite]
    {A B : Set V} {d₁ d₂ : ℕ} (h : G.IsSemiRegularBipartiteWith A B d₁ d₂) : G.IsBipartite :=
  h.isBipartiteWith.isBipartite

/-- Every semi-regular bipartite graph is bipartite. -/
theorem IsSemiRegularBipartite.isBipartite {G : SimpleGraph V} [G.LocallyFinite]
    (h : G.IsSemiRegularBipartite) : G.IsBipartite :=
  let ⟨_, _, _, _, hsr⟩ := h; hsr.isBipartite

private lemma iso_isSemiRegularBipartite_imp {W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    [G.LocallyFinite] [H.LocallyFinite] (f : G ≃g H) (h : G.IsSemiRegularBipartite) :
    H.IsSemiRegularBipartite := by
  rcases h with ⟨A, B, d₁, d₂, hA, hB, hdisj, hunion, hadj, hdegA, hdegB⟩
  refine ⟨f '' A, f '' B, d₁, d₂, hA.image f, hB.image f,
    Set.disjoint_image_of_injective f.injective hdisj,
    by rw [← Set.image_union, hunion, Set.image_univ_of_surjective f.surjective], fun u v huv ↦ ?_,
    by rintro _ ⟨v, hv, rfl⟩; exact (f.degree_eq v).trans (hdegA v hv),
    by rintro _ ⟨v, hv, rfl⟩; exact (f.degree_eq v).trans (hdegB v hv)⟩
  have huv' : G.Adj (f.symm u) (f.symm v) := by
    simpa [f.apply_symm_apply] using f.symm.map_adj_iff.mpr huv
  exact (hadj _ _ huv').imp
    (fun ⟨hu, hv⟩ ↦ ⟨⟨f.symm u, hu, f.apply_symm_apply u⟩, ⟨f.symm v, hv, f.apply_symm_apply v⟩⟩)
    (fun ⟨hu, hv⟩ ↦ ⟨⟨f.symm u, hu, f.apply_symm_apply u⟩, ⟨f.symm v, hv, f.apply_symm_apply v⟩⟩)

/-- Graph isomorphisms preserve `SimpleGraph.IsSemiRegularBipartite`. -/
theorem Iso.isSemiRegularBipartite_iff {W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    [G.LocallyFinite] [H.LocallyFinite] (e : G ≃g H) :
    G.IsSemiRegularBipartite ↔ H.IsSemiRegularBipartite :=
  ⟨iso_isSemiRegularBipartite_imp e, iso_isSemiRegularBipartite_imp e.symm⟩

section FiniteSemiRegular

variable [Fintype V]

/-- Double-counting edge balance (`|A| * d₁ = |B| * d₂`) for a finite semi-regular bipartite
graph. -/
theorem IsSemiRegularBipartiteWith.card_mul_degree_eq {G : SimpleGraph V} [DecidableRel G.Adj]
    {A B : Set V} {d₁ d₂ : ℕ} (h : G.IsSemiRegularBipartiteWith A B d₁ d₂)
    [DecidablePred (· ∈ A)] [DecidablePred (· ∈ B)] :
    #(Finset.univ.filter (· ∈ A)) * d₁ = #(Finset.univ.filter (· ∈ B)) * d₂ := by
  rcases h with ⟨_, _, hdisj, _, hadj, hdegA, hdegB⟩
  have hbip : G.IsBipartiteWith ↑(Finset.univ.filter (· ∈ A)) ↑(Finset.univ.filter (· ∈ B)) :=
    ⟨by simpa using hdisj, fun u v huv ↦ by simpa using hadj u v huv⟩
  have hsum := isBipartiteWith_sum_degrees_eq hbip
  rwa [Finset.sum_congr rfl fun v hv ↦ hdegA v (Finset.mem_filter.mp hv).2,
    Finset.sum_congr rfl fun v hv ↦ hdegB v (Finset.mem_filter.mp hv).2,
    Finset.sum_const, Finset.sum_const, smul_eq_mul, smul_eq_mul] at hsum

/-- In a finite semi-regular bipartite graph with part degrees `(d₁, d₂)`,
`∑ v, (G.degree v : ℝ) ^ 2 = |V| * d₁ * d₂`. -/
theorem IsSemiRegularBipartiteWith.sum_sq_degree_eq {G : SimpleGraph V} [DecidableRel G.Adj]
    {A B : Set V} {d₁ d₂ : ℕ} (h : G.IsSemiRegularBipartiteWith A B d₁ d₂) :
    ∑ v : V, (G.degree v : ℝ) ^ 2 = (Fintype.card V : ℝ) * (d₁ : ℝ) * (d₂ : ℝ) := by
  classical
  have hbal_nat := h.card_mul_degree_eq
  rcases h with ⟨_, _, hdisj, hunion, _, hdegA, hdegB⟩
  let sA : Finset V := Finset.univ.filter (· ∈ A)
  let sB : Finset V := Finset.univ.filter (· ∈ B)
  have hbal : (#sA : ℝ) * d₁ = (#sB : ℝ) * d₂ := by exact_mod_cast hbal_nat
  have hsdisj : Disjoint sA sB := Finset.disjoint_left.mpr fun v hvA hvB ↦
    Set.disjoint_left.mp hdisj (Finset.mem_filter.mp hvA).2 (Finset.mem_filter.mp hvB).2
  have hsunion : sA ∪ sB = Finset.univ := Finset.ext fun v ↦ by
    have hv : v ∈ A ∪ B := by rw [hunion]; trivial
    simpa [sA, sB] using hv
  have hcard : (#sA : ℝ) + (#sB : ℝ) = Fintype.card V := by
    exact_mod_cast (Finset.card_union_of_disjoint hsdisj).symm.trans
      (by rw [hsunion, Finset.card_univ])
  have hsumA : ∑ v ∈ sA, (G.degree v : ℝ) ^ 2 = (#sA : ℝ) * (d₁ : ℝ) ^ 2 := by
    rw [Finset.sum_congr rfl fun v hv ↦ by rw [hdegA v (Finset.mem_filter.mp hv).2],
      Finset.sum_const, nsmul_eq_mul]
  have hsumB : ∑ v ∈ sB, (G.degree v : ℝ) ^ 2 = (#sB : ℝ) * (d₂ : ℝ) ^ 2 := by
    rw [Finset.sum_congr rfl fun v hv ↦ by rw [hdegB v (Finset.mem_filter.mp hv).2],
      Finset.sum_const, nsmul_eq_mul]
  rw [← hsunion, Finset.sum_union hsdisj, hsumA, hsumB, ← hcard]; nlinarith [hbal]

/-- In a finite semi-regular bipartite graph with part degrees `(d₁, d₂)`,
`G.quadMeanDegree = √(d₁ * d₂)`. -/
theorem IsSemiRegularBipartiteWith.quadMeanDegree_eq {G : SimpleGraph V} [DecidableRel G.Adj]
    {A B : Set V} {d₁ d₂ : ℕ} (h : G.IsSemiRegularBipartiteWith A B d₁ d₂) :
    G.quadMeanDegree = Real.sqrt ((d₁ : ℝ) * (d₂ : ℝ)) := by
  have : Nonempty V := let ⟨a, _⟩ := h.1; ⟨a⟩
  have hcard : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [quadMeanDegree_def, h.sum_sq_degree_eq, mul_assoc, mul_div_cancel_left₀ _ hcard]

/-- In a finite semi-regular bipartite graph with part degrees `(d₁, d₂)` (no connectivity assumed),
`G.adjSpectralRadius = √(d₁ * d₂)`. -/
theorem IsSemiRegularBipartiteWith.adjSpectralRadius_eq {G : SimpleGraph V} [DecidableRel G.Adj]
    {A B : Set V} {d₁ d₂ : ℕ} (h : G.IsSemiRegularBipartiteWith A B d₁ d₂) :
    G.adjSpectralRadius = Real.sqrt ((d₁ : ℝ) * (d₂ : ℝ)) := by
  classical
  have hbal := h.card_mul_degree_eq
  rcases h with ⟨⟨a₀, ha₀⟩, ⟨b₀, hb₀⟩, hdisj, hunion, hadj, hdegA, hdegB⟩
  have : Nonempty V := ⟨a₀⟩
  have hmem : ∀ v : V, v ∈ A ∨ v ∈ B := fun v ↦ by rw [← Set.mem_union, hunion]; trivial
  by_cases hd₁ : d₁ = 0
  · have hd₂ : d₂ = 0 := by
      have hBpos : 0 < #(Finset.univ.filter (· ∈ B)) :=
        Finset.card_pos.mpr ⟨b₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb₀⟩⟩
      rw [hd₁, mul_zero] at hbal; exact (Nat.mul_eq_zero.mp hbal.symm).resolve_left hBpos.ne'
    have hmat : G.adjMatrix ℝ = 0 := Matrix.ext fun u v ↦ by
      simp only [adjMatrix_apply, Matrix.zero_apply, ite_eq_right_iff, one_ne_zero, imp_false]
      intro huv
      have hpos : 0 < G.degree u := G.card_neighborFinset_eq_degree u ▸
        Finset.card_pos.mpr ⟨v, (G.mem_neighborFinset u v).mpr huv⟩
      rcases hmem u with huA | huB
      · rw [hdegA u huA, hd₁] at hpos; exact Nat.lt_irrefl 0 hpos
      · rw [hdegB u huB, hd₂] at hpos; exact Nat.lt_irrefl 0 hpos
    rw [adjSpectralRadius_def, hmat, Matrix.realSpectralRadius_zero, hd₁, Nat.cast_zero, zero_mul,
      Real.sqrt_zero]
  · have hd₂ : d₂ ≠ 0 := fun hd₂ ↦ by
      have hApos : 0 < #(Finset.univ.filter (· ∈ A)) :=
        Finset.card_pos.mpr ⟨a₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha₀⟩⟩
      rw [hd₂, mul_zero] at hbal; exact hd₁ ((Nat.mul_eq_zero.mp hbal).resolve_left hApos.ne')
    have hd₁_pos : (0 : ℝ) < d₁ := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hd₁)
    have hd₂_pos : (0 : ℝ) < d₂ := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hd₂)
    let w : V → ℝ := fun v ↦ if v ∈ A then Real.sqrt (d₁ : ℝ) else Real.sqrt (d₂ : ℝ)
    have hw_pos : ∀ v, 0 < w v := fun v ↦ by
      dsimp only [w]; split_ifs; exacts [Real.sqrt_pos.mpr hd₁_pos, Real.sqrt_pos.mpr hd₂_pos]
    have hnn : ∀ i j : V, 0 ≤ G.adjMatrix ℝ i j := fun i j ↦ by
      simp only [adjMatrix_apply]; split_ifs <;> norm_num
    have hAw : G.adjMatrix ℝ *ᵥ w = Real.sqrt ((d₁ : ℝ) * (d₂ : ℝ)) • w := by
      ext v; rw [adjMatrix_mulVec_apply, Pi.smul_apply, smul_eq_mul]
      by_cases hvA : v ∈ A
      · have hnbr : ∀ u ∈ G.neighborFinset v, w u = Real.sqrt (d₂ : ℝ) := fun u hu ↦ by
          have huB : u ∈ B := (hadj v u ((G.mem_neighborFinset v u).mp hu)).elim And.right
            fun ⟨hvB, _⟩ ↦ absurd hvB (Set.disjoint_left.mp hdisj hvA)
          simp [w, Set.disjoint_right.mp hdisj huB]
        rw [Finset.sum_congr rfl hnbr, Finset.sum_const, G.card_neighborFinset_eq_degree,
          hdegA v hvA, nsmul_eq_mul]
        simp only [w, hvA, ↓reduceIte, Real.sqrt_mul hd₁_pos.le]
        have hsq := Real.mul_self_sqrt hd₁_pos.le; linear_combination -Real.sqrt (d₂ : ℝ) * hsq
      · have hvB : v ∈ B := (hmem v).resolve_left hvA
        have hnbr : ∀ u ∈ G.neighborFinset v, w u = Real.sqrt (d₁ : ℝ) := fun u hu ↦ by
          have huA : u ∈ A := (hadj v u ((G.mem_neighborFinset v u).mp hu)).elim
            (fun ⟨hvA', _⟩ ↦ absurd hvA' hvA) And.right
          simp [w, huA]
        rw [Finset.sum_congr rfl hnbr, Finset.sum_const, G.card_neighborFinset_eq_degree,
          hdegB v hvB, nsmul_eq_mul]
        simp only [w, hvA, ↓reduceIte, Real.sqrt_mul hd₁_pos.le]
        have hsq := Real.mul_self_sqrt hd₂_pos.le; linear_combination -Real.sqrt (d₁ : ℝ) * hsq
    exact Matrix.realSpectralRadius_eq_of_mulVec_eq_smul hnn hw_pos hAw

/-- Every finite semi-regular bipartite graph attains Hofmeister's bound:
`G.adjSpectralRadius = G.quadMeanDegree`. -/
theorem IsSemiRegularBipartite.adjSpectralRadius_eq_quadMeanDegree {G : SimpleGraph V}
    [DecidableRel G.Adj] (h : G.IsSemiRegularBipartite) :
    G.adjSpectralRadius = G.quadMeanDegree := by
  obtain ⟨_, _, _, _, hsr⟩ := h; rw [hsr.adjSpectralRadius_eq, hsr.quadMeanDegree_eq]

end FiniteSemiRegular

end SemiRegularBipartite

section HofmeisterBound

variable {V : Type*} [Fintype V]

/-- Operator-norm Rayleigh bound: `(A *ᵥ x) ⬝ᵥ (A *ᵥ x) ≤ ρ(G) ^ 2 * (x ⬝ᵥ x)` for all `x`. -/
theorem dotProduct_adjMatrix_mulVec_self_le_adjSpectralRadius_sq (G : SimpleGraph V)
    [DecidableRel G.Adj] (x : V → ℝ) :
    (G.adjMatrix ℝ *ᵥ x) ⬝ᵥ (G.adjMatrix ℝ *ᵥ x) ≤ G.adjSpectralRadius ^ 2 * (x ⬝ᵥ x) := by
  let A : Matrix V V ℝ := G.adjMatrix ℝ
  have hA : A.IsSymm := G.isSymm_adjMatrix (α := ℝ)
  have hsym_sq : (A *ᵥ x) ⬝ᵥ (A *ᵥ x) = x ⬝ᵥ ((A * A) *ᵥ x) := by
    rw [← Matrix.mulVec_mulVec, dotProduct_comm, hA.dotProduct_mulVec_comm]
  have hA2 : (A * A).IsSymm := by rw [Matrix.IsSymm, Matrix.transpose_mul, hA.eq]
  change (A *ᵥ x) ⬝ᵥ (A *ᵥ x) ≤ G.adjSpectralRadius ^ 2 * (x ⬝ᵥ x)
  rcases isEmpty_or_nonempty V with hV | hV
  · simp
  refine hsym_sq.trans_le ((hA2.dotProduct_mulVec_le_maxEigenvalue_mul x).trans
    (mul_le_mul_of_nonneg_right ?_
      (by simpa [dotProduct, sq] using Finset.sum_nonneg fun i _ ↦ sq_nonneg (x i))))
  obtain ⟨v, hv1, heig2⟩ := hA2.exists_unit_eigenvector_maxEigenvalue
  have hv_ne : v ≠ 0 := fun h0 ↦ by simp [h0] at hv1
  have hv_eq : (A *ᵥ v) ⬝ᵥ (A *ᵥ v) = hA2.maxEigenvalue := by
    rw [← Matrix.mulVec_mulVec] at heig2
    rw [dotProduct_comm, hA.dotProduct_mulVec_comm, heig2, dotProduct_smul, smul_eq_mul, hv1,
      mul_one]
  by_cases hw : A *ᵥ v = 0
  · rw [← hv_eq, hw, dotProduct_zero]; exact sq_nonneg _
  · have hww_pos : 0 < (A *ᵥ v) ⬝ᵥ (A *ᵥ v) := by
      simpa only [star_trivial] using (Matrix.dotProduct_self_star_pos_iff (v := A *ᵥ v)).mpr hw
    let s : ℝ := Real.sqrt ((A *ᵥ v) ⬝ᵥ (A *ᵥ v))
    have hs_pos : 0 < s := Real.sqrt_pos.mpr hww_pos
    have hs_sq : s ^ 2 = (A *ᵥ v) ⬝ᵥ (A *ᵥ v) := Real.sq_sqrt hww_pos.le
    have hAAv : A *ᵥ (A *ᵥ v) = s ^ 2 • v := by
      rw [hs_sq, hv_eq]; simpa only [Matrix.mulVec_mulVec] using heig2
    let u : V → ℝ := s • v + A *ᵥ v
    have hu_eig : A *ᵥ u = s • u := by
      simp only [u, Matrix.mulVec_add, Matrix.mulVec_smul, hAAv, smul_add, smul_smul, ← sq,
        add_comm]
    have habs_s : s ≤ G.adjSpectralRadius := by
      rw [adjSpectralRadius_def]
      by_cases hu0 : u = 0
      · have hAv_eq : A *ᵥ v = (-s) • v := funext fun i ↦ by
          have hi : s * v i + (A *ᵥ v) i = 0 := by simpa [u] using congrFun hu0 i
          simp; linarith
        have hle := Matrix.abs_le_realSpectralRadius_of_mulVec_eq_smul hv_ne hAv_eq
        rwa [abs_neg, abs_of_pos hs_pos] at hle
      · have hle := Matrix.abs_le_realSpectralRadius_of_mulVec_eq_smul hu0 hu_eig
        rwa [abs_of_pos hs_pos] at hle
    rw [← hv_eq, ← hs_sq]; exact pow_le_pow_left₀ hs_pos.le habs_s 2

/-- Equality characterization for the operator-norm Rayleigh bound:
`(A *ᵥ x) ⬝ᵥ (A *ᵥ x) = ρ(G) ^ 2 * (x ⬝ᵥ x) ↔ A *ᵥ (A *ᵥ x) = ρ(G) ^ 2 • x`. -/
theorem dotProduct_adjMatrix_mulVec_self_eq_adjSpectralRadius_sq_iff (G : SimpleGraph V)
    [DecidableRel G.Adj] (x : V → ℝ) :
    (G.adjMatrix ℝ *ᵥ x) ⬝ᵥ (G.adjMatrix ℝ *ᵥ x) = G.adjSpectralRadius ^ 2 * (x ⬝ᵥ x) ↔
      G.adjMatrix ℝ *ᵥ (G.adjMatrix ℝ *ᵥ x) = G.adjSpectralRadius ^ 2 • x := by
  let A : Matrix V V ℝ := G.adjMatrix ℝ
  have hA : A.IsSymm := G.isSymm_adjMatrix (α := ℝ)
  have hsym_sq : ∀ u v : V → ℝ, (A *ᵥ u) ⬝ᵥ (A *ᵥ v) = u ⬝ᵥ (A *ᵥ (A *ᵥ v)) := fun u v ↦ by
    rw [dotProduct_comm, hA.dotProduct_mulVec_comm]
  refine ⟨fun heq ↦ ?_, fun hAAx ↦ ?_⟩
  · rcases isEmpty_or_nonempty V with hV | hV
    · ext i; exact isEmptyElim i
    by_cases hx0 : x = 0
    · simp [hx0]
    have hA2 : (A * A).IsSymm := by rw [Matrix.IsSymm, Matrix.transpose_mul, hA.eq]
    have hx_pos : 0 < x ⬝ᵥ x := by
      simpa only [star_trivial] using (Matrix.dotProduct_self_star_pos_iff (v := x)).mpr hx0
    have hmax_le : hA2.maxEigenvalue ≤ G.adjSpectralRadius ^ 2 :=
      hA2.maxEigenvalue_le_of_forall_le_dotProduct fun c ↦ by
        rw [← Matrix.mulVec_mulVec, ← hsym_sq c c]
        exact G.dotProduct_adjMatrix_mulVec_self_le_adjSpectralRadius_sq c
    have hx_ray : x ⬝ᵥ ((A * A) *ᵥ x) = G.adjSpectralRadius ^ 2 * (x ⬝ᵥ x) := by
      rw [← Matrix.mulVec_mulVec, ← hsym_sq x x]; exact heq
    have hmax_eq : hA2.maxEigenvalue = G.adjSpectralRadius ^ 2 :=
      le_antisymm hmax_le (le_of_mul_le_mul_right
        (hx_ray.symm.trans_le (hA2.dotProduct_mulVec_le_maxEigenvalue_mul x)) hx_pos)
    have heig := hA2.mulVec_eq_maxEigenvalue_smul_of_dotProduct (hmax_eq.symm ▸ hx_ray)
    rwa [← Matrix.mulVec_mulVec, hmax_eq] at heig
  · dsimp only [A] at hsym_sq; rw [hsym_sq x x, hAAx, dotProduct_smul, smul_eq_mul]

/-- Spectral polarization (`+ρ` eigenspace): if `(A *ᵥ x) ⬝ᵥ (A *ᵥ x) = ρ(G) ^ 2 * (x ⬝ᵥ x)`,
then `ρ(G) • x + A *ᵥ x` satisfies the `+ρ(G)` eigenvector equation. -/
theorem adjMatrix_mulVec_add_eq_of_dotProduct_sq {G : SimpleGraph V} [DecidableRel G.Adj]
    {x : V → ℝ}
    (hx : (G.adjMatrix ℝ *ᵥ x) ⬝ᵥ (G.adjMatrix ℝ *ᵥ x) = G.adjSpectralRadius ^ 2 * (x ⬝ᵥ x)) :
    G.adjMatrix ℝ *ᵥ (G.adjSpectralRadius • x + G.adjMatrix ℝ *ᵥ x) =
      G.adjSpectralRadius • (G.adjSpectralRadius • x + G.adjMatrix ℝ *ᵥ x) := by
  have hAAx := (G.dotProduct_adjMatrix_mulVec_self_eq_adjSpectralRadius_sq_iff x).mp hx
  rw [Matrix.mulVec_add, Matrix.mulVec_smul, hAAx, smul_add, smul_smul, ← sq, add_comm]

/-- Spectral polarization (`-ρ` eigenspace): if `(A *ᵥ x) ⬝ᵥ (A *ᵥ x) = ρ(G) ^ 2 * (x ⬝ᵥ x)`,
then `ρ(G) • x - A *ᵥ x` satisfies the `-ρ(G)` eigenvector equation. -/
theorem adjMatrix_mulVec_sub_eq_of_dotProduct_sq {G : SimpleGraph V} [DecidableRel G.Adj]
    {x : V → ℝ}
    (hx : (G.adjMatrix ℝ *ᵥ x) ⬝ᵥ (G.adjMatrix ℝ *ᵥ x) = G.adjSpectralRadius ^ 2 * (x ⬝ᵥ x)) :
    G.adjMatrix ℝ *ᵥ (G.adjSpectralRadius • x - G.adjMatrix ℝ *ᵥ x) =
      (-G.adjSpectralRadius) • (G.adjSpectralRadius • x - G.adjMatrix ℝ *ᵥ x) := by
  have hAAx := (G.dotProduct_adjMatrix_mulVec_self_eq_adjSpectralRadius_sq_iff x).mp hx
  ext v; simp only [Matrix.mulVec_sub, Matrix.mulVec_smul, hAAx, Pi.sub_apply, Pi.smul_apply,
    smul_eq_mul]; ring

/-- **Hofmeister's inequality (sum-of-squares form)**: for every finite simple graph `G` (including
empty vertex sets), `∑ v, (G.degree v : ℝ) ^ 2 ≤ |V| * G.adjSpectralRadius ^ 2`. -/
theorem sum_sq_degree_le_card_mul_adjSpectralRadius_sq (G : SimpleGraph V) [DecidableRel G.Adj] :
    ∑ v : V, (G.degree v : ℝ) ^ 2 ≤ (Fintype.card V : ℝ) * G.adjSpectralRadius ^ 2 := by
  have h := G.dotProduct_adjMatrix_mulVec_self_le_adjSpectralRadius_sq (1 : V → ℝ)
  have hone : (1 : V → ℝ) ⬝ᵥ (1 : V → ℝ) = Fintype.card V := by simp [dotProduct]
  rwa [G.adjMatrix_mulVec_one, G.dotProduct_degreeVec_self, hone, mul_comm] at h

/-- **Hofmeister's quadratic-mean degree lower bound (1988)**: `G.quadMeanDegree ≤ ρ(G)`. -/
theorem quadMeanDegree_le_adjSpectralRadius (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.quadMeanDegree ≤ G.adjSpectralRadius := by
  rcases isEmpty_or_nonempty V with hV | hV
  · rw [quadMeanDegree_isEmpty, adjSpectralRadius_isEmpty]
  have hcard : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr Fintype.card_pos
  have hdiv : (∑ v : V, (G.degree v : ℝ) ^ 2) / Fintype.card V ≤ G.adjSpectralRadius ^ 2 :=
    (div_le_iff₀ hcard).mpr
      (by simpa [mul_comm] using G.sum_sq_degree_le_card_mul_adjSpectralRadius_sq)
  exact (Real.sqrt_le_sqrt hdiv).trans_eq (Real.sqrt_sq G.adjSpectralRadius_nonneg)

/-- **Hofmeister's inequality (`rpow` form)**:
`((1 / |V|) * ∑ v, (G.degree v : ℝ) ^ 2) ^ (1 / 2) ≤ G.adjSpectralRadius`. -/
theorem rpow_one_div_card_mul_sum_sq_degree_le_adjSpectralRadius (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    ((1 / (Fintype.card V : ℝ)) * ∑ v : V, (G.degree v : ℝ) ^ 2) ^ ((1 : ℝ) / 2) ≤
      G.adjSpectralRadius :=
  G.quadMeanDegree_eq_rpow_one_div_card_mul_sum_sq_degree ▸ G.quadMeanDegree_le_adjSpectralRadius

end HofmeisterBound

section EqualityCharacterization

variable {V : Type*} [Fintype V]

/-- Every finite regular simple graph attains Hofmeister's bound:
`G.adjSpectralRadius = G.quadMeanDegree`. -/
theorem IsRegular.adjSpectralRadius_eq_quadMeanDegree {G : SimpleGraph V} [DecidableRel G.Adj]
    (h : G.IsRegular) : G.adjSpectralRadius = G.quadMeanDegree := by
  rcases isEmpty_or_nonempty V with hV | hV
  · rw [adjSpectralRadius_isEmpty, quadMeanDegree_isEmpty]
  obtain ⟨d, hd⟩ := h; rw [hd.adjSpectralRadius_eq, hd.quadMeanDegree_eq]

/-- Sufficiency without connectedness: regular and semi-regular bipartite graphs attain equality. -/
theorem adjSpectralRadius_eq_quadMeanDegree_of_isRegular_or_isSemiRegularBipartite
    {G : SimpleGraph V} [DecidableRel G.Adj] (h : G.IsRegular ∨ G.IsSemiRegularBipartite) :
    G.adjSpectralRadius = G.quadMeanDegree :=
  h.elim IsRegular.adjSpectralRadius_eq_quadMeanDegree
    IsSemiRegularBipartite.adjSpectralRadius_eq_quadMeanDegree

private lemma connected_degree_pos_of_nontrivial [Nontrivial V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.Connected) (u : V) : 0 < G.degree u := by
  obtain ⟨v, huv⟩ := exists_ne u; obtain ⟨w⟩ := hG u v
  cases w with
  | nil => exact absurd rfl huv.symm
  | @cons _ b _ hab _ =>
    exact G.card_neighborFinset_eq_degree u ▸
      Finset.card_pos.mpr ⟨b, (G.mem_neighborFinset u b).mpr hab⟩

private lemma connected_eq_smul_of_adjMatrix_mulVec_eq_smul {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.Connected) {p y : V → ℝ} (hp_pos : ∀ v, 0 < p v)
    (hp_eig : G.adjMatrix ℝ *ᵥ p = G.adjSpectralRadius • p)
    (hy_eig : G.adjMatrix ℝ *ᵥ y = G.adjSpectralRadius • y) : ∃ c : ℝ, y = c • p := by
  have : Nonempty V := hG.nonempty
  obtain ⟨v₀, -, hv₀_max⟩ :=
    Finset.exists_max_image Finset.univ (fun v : V ↦ y v / p v) Finset.univ_nonempty
  let z : V → ℝ := (y v₀ / p v₀) • p - y
  have hz_nn : ∀ v, 0 ≤ z v := fun v ↦
    sub_nonneg.mpr ((div_le_iff₀ (hp_pos v)).mp (hv₀_max v (Finset.mem_univ v)))
  have hz_v0 : z v₀ = 0 := by
    simp only [z, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, div_mul_cancel₀ _ (hp_pos v₀).ne',
      sub_self]
  have hz_eig : G.adjMatrix ℝ *ᵥ z = G.adjSpectralRadius • z := by
    dsimp only [z]; rw [Matrix.mulVec_sub, Matrix.mulVec_smul, hp_eig, hy_eig, smul_sub, smul_comm]
  have hz_zero : z = 0 := by
    by_contra hz_ne; linarith [hG.pos_of_adjMatrix_mulVec_eq_smul hz_nn hz_ne hz_eig v₀]
  exact ⟨y v₀ / p v₀, (sub_eq_zero.mp hz_zero).symm⟩

private lemma connected_neg_eigenvector_const_ratio {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.Connected) {p w : V → ℝ} (hp_pos : ∀ v, 0 < p v)
    (hp_eig : G.adjMatrix ℝ *ᵥ p = G.adjSpectralRadius • p)
    (hw_eig : G.adjMatrix ℝ *ᵥ w = (-G.adjSpectralRadius) • w) (hw_ne : w ≠ 0) :
    ∃ α : ℝ, 0 < α ∧ (∀ v, |w v| = α * p v) ∧
      (∀ u v, G.Adj u v → (w u = α * p u ∧ w v = -(α * p v)) ∨
        (w u = -(α * p u) ∧ w v = α * p v)) := by
  let a : V → ℝ := fun v ↦ |w v|
  have ha_ne : a ≠ 0 :=
    let ⟨u, hu⟩ := Function.ne_iff.mp hw_ne; Function.ne_iff.mpr ⟨u, abs_ne_zero.mpr hu⟩
  have hrho_le_Aa : ∀ v, G.adjSpectralRadius * a v ≤ (G.adjMatrix ℝ *ᵥ a) v := fun v ↦ by
    have hrow : (G.adjMatrix ℝ *ᵥ w) v = -G.adjSpectralRadius * w v := by
      simpa [Pi.smul_apply, smul_eq_mul] using congrFun hw_eig v
    calc G.adjSpectralRadius * a v
        = |∑ u ∈ G.neighborFinset v, w u| := by
            rw [← adjMatrix_mulVec_apply, hrow, abs_mul, abs_neg,
              abs_of_nonneg G.adjSpectralRadius_nonneg]
      _ ≤ ∑ u ∈ G.neighborFinset v, |w u| := Finset.abs_sum_le_sum_abs _ _
      _ = (G.adjMatrix ℝ *ᵥ a) v := by rw [adjMatrix_mulVec_apply]
  have hsum_zero : ∑ v : V, p v * ((G.adjMatrix ℝ *ᵥ a) v - G.adjSpectralRadius * a v) = 0 := by
    have hsym : p ⬝ᵥ (G.adjMatrix ℝ *ᵥ a) = (G.adjMatrix ℝ *ᵥ p) ⬝ᵥ a := by
      rw [(G.isSymm_adjMatrix (α := ℝ)).dotProduct_mulVec_comm, dotProduct_comm]
    calc ∑ v : V, p v * ((G.adjMatrix ℝ *ᵥ a) v - G.adjSpectralRadius * a v)
        = p ⬝ᵥ (G.adjMatrix ℝ *ᵥ a) - G.adjSpectralRadius * (p ⬝ᵥ a) := by
            simp only [dotProduct, Finset.mul_sum, ← Finset.sum_sub_distrib]
            exact Finset.sum_congr rfl fun v _ ↦ by ring
      _ = 0 := by rw [hsym, hp_eig, smul_dotProduct, smul_eq_mul, sub_self]
  have ha_eig : G.adjMatrix ℝ *ᵥ a = G.adjSpectralRadius • a := by
    have hterm := (Finset.sum_eq_zero_iff_of_nonneg fun v _ ↦
      mul_nonneg (hp_pos v).le (sub_nonneg.mpr (hrho_le_Aa v))).mp hsum_zero
    ext v; simpa [Pi.smul_apply, smul_eq_mul] using
      sub_eq_zero.mp ((mul_eq_zero.mp (hterm v (Finset.mem_univ v))).resolve_left (hp_pos v).ne')
  obtain ⟨α, hα_eq⟩ := connected_eq_smul_of_adjMatrix_mulVec_eq_smul hG hp_pos hp_eig ha_eig
  have hwa : ∀ v, |w v| = α * p v := fun v ↦ by simpa [a] using congrFun hα_eq v
  have hα_pos : 0 < α := by
    obtain ⟨v₀⟩ := hG.nonempty
    have hav₀ : 0 < a v₀ :=
      hG.pos_of_adjMatrix_mulVec_eq_smul (fun _ ↦ abs_nonneg _) ha_ne ha_eig v₀
    exact pos_of_mul_pos_left ((hwa v₀) ▸ hav₀) (hp_pos v₀).le
  refine ⟨α, hα_pos, hwa, fun u v huv ↦ ?_⟩
  have hrow_u : (G.adjMatrix ℝ *ᵥ w) u = -G.adjSpectralRadius * w u := by
    simpa [Pi.smul_apply, smul_eq_mul] using congrFun hw_eig u
  have hrow_a : (G.adjMatrix ℝ *ᵥ a) u = G.adjSpectralRadius * a u := by
    simpa [Pi.smul_apply, smul_eq_mul] using congrFun ha_eig u
  have hsum_abs : ∑ t ∈ G.neighborFinset u, |w t| = |∑ t ∈ G.neighborFinset u, w t| := by
    rw [← adjMatrix_mulVec_apply G u a, hrow_a,
      show G.adjSpectralRadius * a u = |-G.adjSpectralRadius * w u| by
        rw [abs_mul, abs_neg, abs_of_nonneg G.adjSpectralRadius_nonneg],
      ← hrow_u, adjMatrix_mulVec_apply]
  have hwu_ne : w u ≠ 0 := fun h0 ↦
    (mul_pos hα_pos (hp_pos u)).ne' (by simpa [h0] using (hwa u).symm)
  have hprod : w v * w u ≤ 0 := by
    have hv_mem := (G.mem_neighborFinset u v).mpr huv
    rcases lt_or_gt_of_ne hwu_ne with hwu_neg | hwu_pos
    · have hsum_nn : 0 ≤ ∑ s ∈ G.neighborFinset u, w s := by
        rw [← adjMatrix_mulVec_apply, hrow_u]
        exact mul_nonneg_of_nonpos_of_nonpos
          (neg_nonpos.mpr G.adjSpectralRadius_nonneg) hwu_neg.le
      have hdiff_s : ∑ s ∈ G.neighborFinset u, (|w s| - w s) = 0 := by
        rw [Finset.sum_sub_distrib, hsum_abs, abs_of_nonneg hsum_nn, sub_self]
      have hts := (Finset.sum_eq_zero_iff_of_nonneg fun s _ ↦
        sub_nonneg.mpr (le_abs_self (w s))).mp hdiff_s v hv_mem
      exact mul_nonpos_of_nonneg_of_nonpos (by linarith [abs_nonneg (w v)]) hwu_neg.le
    · have hsum_np : ∑ s ∈ G.neighborFinset u, w s ≤ 0 := by
        rw [← adjMatrix_mulVec_apply, hrow_u]
        exact mul_nonpos_of_nonpos_of_nonneg
          (neg_nonpos.mpr G.adjSpectralRadius_nonneg) hwu_pos.le
      have hdiff_s : ∑ s ∈ G.neighborFinset u, (|w s| + w s) = 0 := by
        rw [Finset.sum_add_distrib, hsum_abs, abs_of_nonpos hsum_np, neg_add_cancel]
      have hts := (Finset.sum_eq_zero_iff_of_nonneg fun s _ ↦ by
        linarith [neg_abs_le (w s)]).mp hdiff_s v hv_mem
      exact mul_nonpos_of_nonpos_of_nonneg (by linarith [abs_nonneg (w v)]) hwu_pos.le
  have hpu_pos : 0 < α * p u := mul_pos hα_pos (hp_pos u)
  have hpv_pos : 0 < α * p v := mul_pos hα_pos (hp_pos v)
  rcases eq_or_eq_neg_of_abs_eq (hwa u) with hu | hu <;>
    rcases eq_or_eq_neg_of_abs_eq (hwa v) with hv | hv
  · exfalso; rw [hu, hv] at hprod; linarith [mul_pos hpv_pos hpu_pos]
  · exact Or.inl ⟨hu, hv⟩
  · exact Or.inr ⟨hu, hv⟩
  · exfalso; rw [hu, hv] at hprod; nlinarith [mul_pos hpv_pos hpu_pos]

/-- **Hofmeister / Yu–Lu–Tian equality characterization (2004)**: for a connected finite simple
graph `G`, `G.adjSpectralRadius = G.quadMeanDegree` holds if and only if `G` is regular or
semi-regular bipartite. -/
theorem adjSpectralRadius_eq_quadMeanDegree_iff {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.Connected) :
    G.adjSpectralRadius = G.quadMeanDegree ↔ G.IsRegular ∨ G.IsSemiRegularBipartite := by
  refine ⟨fun heq ↦ ?_, adjSpectralRadius_eq_quadMeanDegree_of_isRegular_or_isSemiRegularBipartite⟩
  have : Nonempty V := hG.nonempty
  rcases subsingleton_or_nontrivial V with hsub | hnt
  · exact Or.inl ⟨0, fun v ↦ G.card_neighborFinset_eq_degree v ▸ Finset.card_eq_zero.mpr
      (Finset.eq_empty_iff_forall_notMem.mpr fun u hu ↦
        G.ne_of_adj ((G.mem_neighborFinset v u).mp hu) (Subsingleton.elim v u))⟩
  obtain ⟨v₀⟩ := hG.nonempty
  have hdv₀ : (0 : ℝ) < G.degree v₀ := Nat.cast_pos.mpr (connected_degree_pos_of_nontrivial hG v₀)
  have hrho_pos : 0 < G.adjSpectralRadius := by
    have hsq_pos : (0 : ℝ) < ∑ x : V, (G.degree x : ℝ) ^ 2 :=
      lt_of_lt_of_le (sq_pos_of_pos hdv₀)
        (Finset.single_le_sum (f := fun x : V ↦ (G.degree x : ℝ) ^ 2)
          (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ v₀))
    exact (Real.sqrt_pos.mpr (div_pos hsq_pos (Nat.cast_pos.mpr Fintype.card_pos))).trans_le
      G.quadMeanDegree_le_adjSpectralRadius
  have hdot_eq :
      (G.adjMatrix ℝ *ᵥ (1 : V → ℝ)) ⬝ᵥ (G.adjMatrix ℝ *ᵥ (1 : V → ℝ)) =
        G.adjSpectralRadius ^ 2 * ((1 : V → ℝ) ⬝ᵥ (1 : V → ℝ)) := by
    have hcard : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    have hsq : G.adjSpectralRadius ^ 2 = (∑ v : V, (G.degree v : ℝ) ^ 2) / Fintype.card V := by
      rw [heq, G.sq_quadMeanDegree]
    have hone : (1 : V → ℝ) ⬝ᵥ (1 : V → ℝ) = Fintype.card V := by simp [dotProduct]
    rw [G.adjMatrix_mulVec_one, G.dotProduct_degreeVec_self, hone, ((eq_div_iff hcard).mp hsq).symm]
  let y : V → ℝ := G.adjSpectralRadius • (1 : V → ℝ) + G.adjMatrix ℝ *ᵥ (1 : V → ℝ)
  let w : V → ℝ := G.adjSpectralRadius • (1 : V → ℝ) - G.adjMatrix ℝ *ᵥ (1 : V → ℝ)
  have hy_eig := adjMatrix_mulVec_add_eq_of_dotProduct_sq hdot_eq
  have hw_eig := adjMatrix_mulVec_sub_eq_of_dotProduct_sq hdot_eq
  have hy_pos : ∀ v, 0 < y v := fun v ↦ by
    have hv : y v = G.adjSpectralRadius + (G.degree v : ℝ) := by
      simp [y, G.adjMatrix_mulVec_one, degreeVec_apply]
    linarith [Nat.cast_nonneg (α := ℝ) (G.degree v)]
  by_cases hw0 : w = 0
  · left
    have hdeg_eq : ∀ v : V, (G.degree v : ℝ) = G.adjSpectralRadius := fun v ↦ by
      have hv := congrFun hw0 v
      simp only [w, Pi.sub_apply, Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one,
        G.adjMatrix_mulVec_one, degreeVec_apply, Pi.zero_apply] at hv
      linarith
    exact ⟨G.degree v₀, fun v ↦ by exact_mod_cast (hdeg_eq v).trans (hdeg_eq v₀).symm⟩
  · right
    obtain ⟨α, hα_pos, hwa, hadj_sign⟩ :=
      connected_neg_eigenvector_const_ratio hG hy_pos hy_eig hw_eig hw0
    have hα_lt_one : α < 1 := by
      have habs_lt : |w v₀| < y v₀ := by
        simp only [y, w, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Pi.one_apply, smul_eq_mul,
          mul_one, G.adjMatrix_mulVec_one, degreeVec_apply, abs_lt]
        constructor <;> linarith
      rw [hwa v₀] at habs_lt; nlinarith [hy_pos v₀]
    let A : Set V := {v | w v = α * y v}
    let B : Set V := {v | w v = -(α * y v)}
    have hcover : A ∪ B = Set.univ := Set.ext fun v ↦ by
      simpa only [Set.mem_union, Set.mem_univ, iff_true, A, B, Set.mem_ofPred_eq] using
        eq_or_eq_neg_of_abs_eq (hwa v)
    have hdisj : Disjoint A B := Set.disjoint_left.mpr fun v hvA hvB ↦ by
      simp only [A, B, Set.mem_ofPred_eq] at hvA hvB
      exact (mul_pos hα_pos (hy_pos v)).ne' (by linarith)
    have hadj_AB : ∀ u v, G.Adj u v → (u ∈ A ∧ v ∈ B) ∨ (u ∈ B ∧ v ∈ A) := fun u v huv ↦ by
      simpa only [A, B, Set.mem_ofPred_eq] using hadj_sign u v huv
    have hA_ne : A.Nonempty := by
      obtain ⟨u, v, huv⟩ := exists_pair_ne V; obtain ⟨wk⟩ := hG u v
      cases wk with
      | nil => exact absurd rfl huv
      | @cons _ b _ hab _ =>
        exact (hadj_AB u b hab).elim (fun ⟨huA, _⟩ ↦ ⟨u, huA⟩) (fun ⟨_, hbA⟩ ↦ ⟨b, hbA⟩)
    have hB_ne : B.Nonempty := by
      obtain ⟨a, ha⟩ := hA_ne; obtain ⟨u, hu⟩ := exists_ne a; obtain ⟨wk⟩ := hG a u
      cases wk with
      | nil => exact absurd rfl hu.symm
      | @cons _ b _ hab _ =>
        exact (hadj_AB a b hab).elim (fun ⟨_, hbB⟩ ↦ ⟨b, hbB⟩)
          fun ⟨haB, _⟩ ↦ absurd haB (Set.disjoint_left.mp hdisj ha)
    have hdeg_on_A : ∀ v ∈ A, (G.degree v : ℝ) = ((1 - α) / (1 + α)) * G.adjSpectralRadius := by
      intro v hvA; have hvw : w v = α * y v := hvA
      simp only [y, w, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Pi.one_apply, smul_eq_mul,
        mul_one, G.adjMatrix_mulVec_one, degreeVec_apply] at hvw
      have h1α : (1 : ℝ) + α ≠ 0 := by linarith
      field_simp [h1α]; linarith
    have hdeg_on_B : ∀ v ∈ B, (G.degree v : ℝ) = ((1 + α) / (1 - α)) * G.adjSpectralRadius := by
      intro v hvB; have hvw : w v = -(α * y v) := hvB
      simp only [y, w, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Pi.one_apply, smul_eq_mul,
        mul_one, G.adjMatrix_mulVec_one, degreeVec_apply] at hvw
      have h1α : (1 : ℝ) - α ≠ 0 := by linarith
      field_simp [h1α]; linarith
    obtain ⟨a₀, ha₀⟩ := hA_ne; obtain ⟨b₀, hb₀⟩ := hB_ne
    exact ⟨A, B, G.degree a₀, G.degree b₀, ⟨a₀, ha₀⟩, ⟨b₀, hb₀⟩, hdisj, hcover, hadj_AB,
      fun v hv ↦ by exact_mod_cast (hdeg_on_A v hv).trans (hdeg_on_A a₀ ha₀).symm,
      fun v hv ↦ by exact_mod_cast (hdeg_on_B v hv).trans (hdeg_on_B b₀ hb₀).symm⟩

/-- Dot-notation alias for `SimpleGraph.adjSpectralRadius_eq_quadMeanDegree_iff`. -/
theorem Connected.adjSpectralRadius_eq_quadMeanDegree_iff {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.Connected) :
    G.adjSpectralRadius = G.quadMeanDegree ↔ G.IsRegular ∨ G.IsSemiRegularBipartite :=
  SimpleGraph.adjSpectralRadius_eq_quadMeanDegree_iff hG

/-- **Hofmeister / Yu–Lu–Tian equality characterization (`rpow` form)**. -/
theorem adjSpectralRadius_eq_rpow_one_div_card_mul_sum_sq_degree_iff {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.Connected) :
    G.adjSpectralRadius =
        ((1 / (Fintype.card V : ℝ)) * ∑ v : V, (G.degree v : ℝ) ^ 2) ^ ((1 : ℝ) / 2) ↔
      G.IsRegular ∨ G.IsSemiRegularBipartite :=
  G.quadMeanDegree_eq_rpow_one_div_card_mul_sum_sq_degree ▸
    SimpleGraph.adjSpectralRadius_eq_quadMeanDegree_iff hG

/-- Dot-notation alias for
`SimpleGraph.adjSpectralRadius_eq_rpow_one_div_card_mul_sum_sq_degree_iff`. -/
theorem Connected.adjSpectralRadius_eq_rpow_one_div_card_mul_sum_sq_degree_iff {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.Connected) :
    G.adjSpectralRadius =
        ((1 / (Fintype.card V : ℝ)) * ∑ v : V, (G.degree v : ℝ) ^ 2) ^ ((1 : ℝ) / 2) ↔
      G.IsRegular ∨ G.IsSemiRegularBipartite :=
  SimpleGraph.adjSpectralRadius_eq_rpow_one_div_card_mul_sum_sq_degree_iff hG

end EqualityCharacterization

section Witnesses

/-- On `Fin 3`, `pathGraph 3` (star $K_{1, 2}$) is semi-regular bipartite with parts `{0, 2}`
(degree `1`) and `{1}` (degree `2`). -/
theorem pathGraph_three_isSemiRegularBipartite : (pathGraph 3).IsSemiRegularBipartite := by
  refine ⟨{0, 2}, {1}, 1, 2, ⟨0, by simp⟩, ⟨1, by simp⟩, ?_, ?_, ?_, ?_, ?_⟩
  · rw [Set.disjoint_left]; rintro v (rfl | rfl) hv2 <;> simp at hv2
  · ext v
    simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_univ, iff_true]
    fin_cases v <;> simp
  · intro u v huv; rw [pathGraph_adj] at huv; fin_cases u <;> fin_cases v <;> simp_all
  · rintro v (rfl | rfl) <;> decide
  · rintro v rfl; decide

/-- On `Fin 3`, `pathGraph 3` is not regular (degree `1 ≠ 2`). -/
theorem pathGraph_three_not_isRegular : ¬ (pathGraph 3).IsRegular := by
  rintro ⟨d, hd⟩
  have h0 : (pathGraph 3).degree 0 = 1 := by decide
  have h1 : (pathGraph 3).degree 1 = 2 := by decide
  have hd0 := hd 0; have hd1 := hd 1; omega

/-- On `Fin 3`, `completeGraph (Fin 3)` ($K_3$) is regular (of degree `2`). -/
theorem completeGraph_fin_three_isRegular : (completeGraph (Fin 3)).IsRegular := isRegular_top

/-- On `Fin 3`, `completeGraph (Fin 3)` ($K_3$) is not semi-regular bipartite. -/
theorem completeGraph_fin_three_not_isSemiRegularBipartite :
    ¬ (completeGraph (Fin 3)).IsSemiRegularBipartite := by
  rintro ⟨A, B, _, _, _, _, hdisj, _, hadj, _, _⟩
  rcases hadj 0 1 (by decide) with ⟨h0A, h1B⟩ | ⟨h0B, h1A⟩ <;>
    rcases hadj 1 2 (by decide) with ⟨h1A', h2B⟩ | ⟨h1B', h2A⟩ <;>
    rcases hadj 0 2 (by decide) with ⟨h0A', h2B'⟩ | ⟨h0B', h2A'⟩
  · exact Set.disjoint_left.mp hdisj h1A' h1B
  · exact Set.disjoint_left.mp hdisj h1A' h1B
  · exact Set.disjoint_left.mp hdisj h2A h2B'
  · exact Set.disjoint_left.mp hdisj h0A h0B'
  · exact Set.disjoint_left.mp hdisj h0A' h0B
  · exact Set.disjoint_left.mp hdisj h2A' h2B
  · exact Set.disjoint_left.mp hdisj h1A h1B'
  · exact Set.disjoint_left.mp hdisj h1A h1B'

/-- Concrete semi-regular bipartite equality witness on `Fin 3`. -/
theorem pathGraph_three_adjSpectralRadius_eq_quadMeanDegree :
    (pathGraph 3).adjSpectralRadius = (pathGraph 3).quadMeanDegree :=
  pathGraph_three_isSemiRegularBipartite.adjSpectralRadius_eq_quadMeanDegree

/-- Concrete regular equality witness on `Fin 3`. -/
theorem completeGraph_fin_three_adjSpectralRadius_eq_quadMeanDegree :
    (completeGraph (Fin 3)).adjSpectralRadius = (completeGraph (Fin 3)).quadMeanDegree :=
  completeGraph_fin_three_isRegular.adjSpectralRadius_eq_quadMeanDegree

/-- Concrete strict-inequality witness on `Fin 4`: `pathGraph 4` satisfies
`(pathGraph 4).quadMeanDegree < (pathGraph 4).adjSpectralRadius`. -/
theorem pathGraph_four_quadMeanDegree_lt_adjSpectralRadius :
    (pathGraph 4).quadMeanDegree < (pathGraph 4).adjSpectralRadius := by
  refine lt_of_le_of_ne (pathGraph 4).quadMeanDegree_le_adjSpectralRadius fun heq ↦ ?_
  have hconn : (pathGraph 4).Connected := connected_pathGraph_add_one 3
  rcases (hconn.adjSpectralRadius_eq_quadMeanDegree_iff).mp heq.symm with
    ⟨d, hd⟩ | ⟨A, B, d₁, d₂, _, _, hdisj, _, hadj, hdegA, hdegB⟩
  · have h0 : (pathGraph 4).degree 0 = 1 := by decide
    have h1 : (pathGraph 4).degree 1 = 2 := by decide
    have hd0 : (pathGraph 4).degree 0 = d := hd 0
    have hd1 : (pathGraph 4).degree 1 = d := hd 1; omega
  · have hd0 : (pathGraph 4).degree 0 = 1 := by decide
    have hd2 : (pathGraph 4).degree 2 = 2 := by decide
    rcases hadj 0 1 (by simp [pathGraph_adj]) with ⟨h0A, h1B⟩ | ⟨h0B, h1A⟩ <;>
      rcases hadj 1 2 (by simp [pathGraph_adj]) with ⟨h1A', _⟩ | ⟨h1B', h2A⟩
    · exact Set.disjoint_left.mp hdisj h1A' h1B
    · have := hdegA 0 h0A; have := hdegA 2 h2A; omega
    · rename_i h2B; have := hdegB 0 h0B; have := hdegB 2 h2B; omega
    · exact Set.disjoint_left.mp hdisj h1A h1B'

end Witnesses

end SimpleGraph
