/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Dynamics.SymbolicDynamics.Basic
public import PaperLib.SetTheory.Descriptive.BorelGraph

import PaperLib.SetTheory.Descriptive.BoundedDegreeColoring

/-!
# Borel Maximal Independent Sets, Multiplicative Bernoulli Free Part, and Orbit Quotients

This module develops three foundational tools for Borel graph combinatorics and group actions on
standard Borel spaces under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Borel maximal independent and $r$-discrete sets (`PaperLib.SimpleGraph`)**:
   - `PaperLib.SimpleGraph.IsBorelGraph.exists_isBorelMaximalIndepSet_subset` (and the ambient
     special case `PaperLib.SimpleGraph.IsBorelGraph.exists_isBorelMaximalIndepSet`): every
     bounded-degree Borel graph `G` on a standard Borel space `X` admits, inside any Borel vertex
     set `D`, a Borel maximal independent subset `I ⊆ D` via greedy stagewise selection along the
     Kechris–Solecki–Todorcevic `(d + 1)`-coloring `G.kstColoring d`.
   - `PaperLib.SimpleGraph.distanceGraph`: the distance-`r` graph of `G : SimpleGraph Y`
     connecting distinct vertices at extended graph distance at most `r`, with bounded-degree
     estimate `(d + 1) ^ (r + 1)` and Borelness for bounded-degree Borel graphs.
   - `PaperLib.SimpleGraph.IsBorelGraph.exists_isBorelMaximalDiscreteSet_subset`: every
     bounded-degree Borel graph on a standard Borel space admits, inside any Borel subset `D`, a
     Borel maximal `r`-discrete subset `B ⊆ D` (pairwise at distance `> r`, and `r`-dense in `D`).
2. **Multiplicative Bernoulli free part (`PaperLib.Descriptive`)**:
   - `PaperLib.Descriptive.mulFreePart A Γ` for an arbitrary (possibly non-abelian) group `Γ`, the
     inverse left-shift action `PaperLib.Descriptive.mulFreeShift`
     (`MulAction Γ (mulFreePart A Γ)`), conjugation invariance, $G_\delta$, Polish, and standard
     Borel space properties for countable `Γ`, continuity and measurability of shifts, and
     non-vacuity and constant-map witnesses.
3. **Borel orbit quotient by a finite normal subgroup (`PaperLib.Descriptive`)**:
   - `PaperLib.Descriptive.borelOrbitQuotient Δ X`, selecting the `BorelLE`-minimal representative
     of each `Δ`-orbit for a finite subgroup `Δ : Subgroup Γ` acting Borel measurably on a standard
     Borel space `X`, together with its Borel measurable selector
     `PaperLib.Descriptive.borelOrbitRep Δ` and the induced quotient map
     `PaperLib.Descriptive.borelOrbitSmul Δ` of `Γ ⧸ Δ` (giving a free measurable
     `Γ ⧸ Δ`-action when `[Δ.Normal]`).

## Main definitions

- `PaperLib.SimpleGraph.distanceGraph`: distance-`r` graph of a simple graph.
- `PaperLib.Descriptive.mulFreePart`, `PaperLib.Descriptive.mulFreeShift`,
  `PaperLib.Descriptive.instMulActionMulFreePart`: free part of the multiplicative Bernoulli shift
  and its left `MulAction`.
- `PaperLib.Descriptive.borelOrbitQuotient`, `PaperLib.Descriptive.borelOrbitRep`,
  `PaperLib.Descriptive.borelOrbitSmul`: `BorelLE`-minimal orbit transversal, canonical Borel
  selector, and induced quotient map for a finite subgroup.

## Main results

- `PaperLib.SimpleGraph.IsBorelGraph.exists_isBorelMaximalIndepSet_subset`,
  `PaperLib.SimpleGraph.IsBorelGraph.exists_isBorelMaximalIndepSet`,
  `PaperLib.SimpleGraph.distanceGraph_zero_eq`, `PaperLib.SimpleGraph.distanceGraph_one_eq`,
  `PaperLib.SimpleGraph.IsBorelGraph.isBorelGraph_distanceGraph`,
  `PaperLib.SimpleGraph.HasBoundedDegree.hasBoundedDegree_distanceGraph`,
  `PaperLib.SimpleGraph.IsBorelGraph.exists_isBorelMaximalDiscreteSet_subset`.
- `PaperLib.Descriptive.isOpen_mulShift_ne`, `PaperLib.Descriptive.isGδ_mulFreePart`,
  `PaperLib.Descriptive.polishSpace_mulFreePart`,
  `PaperLib.Descriptive.standardBorelSpace_mulFreePart`,
  `PaperLib.Descriptive.measurableSet_mulFreePart`, `PaperLib.Descriptive.continuous_mulFreeShift`,
  `PaperLib.Descriptive.measurable_mulFreeShift`, `PaperLib.Descriptive.mulFreePart_bool_nonempty`,
  `PaperLib.Descriptive.nontrivial_mulFreePart_bool`,
  `PaperLib.Descriptive.const_notMem_mulFreePart`.
- `PaperLib.Descriptive.measurableSet_borelOrbitQuotient`,
  `PaperLib.Descriptive.standardBorelSpace_borelOrbitQuotient`,
  `PaperLib.Descriptive.exists_smul_eq_borelOrbitRep`,
  `PaperLib.Descriptive.borelOrbitRep_smul_eq_self`, `PaperLib.Descriptive.borelOrbitRep_eq_self`,
  `PaperLib.Descriptive.borelOrbitRep_eq_iff`, `PaperLib.Descriptive.measurable_borelOrbitRep`,
  `PaperLib.Descriptive.borelOrbitSmul_mk`, `PaperLib.Descriptive.borelOrbitSmul_one`,
  `PaperLib.Descriptive.borelOrbitSmul_mul`, `PaperLib.Descriptive.borelOrbitRep_smul`,
  `PaperLib.Descriptive.measurable_borelOrbitSmul`,
  `PaperLib.Descriptive.eq_one_of_borelOrbitSmul_eq`.

## References

- A. S. Kechris, S. Solecki, and S. Todorčević, *Borel Chromatic Numbers*, Adv. Math. **141**
  (1999), 1–44, `doi:10.1006/aima.1998.1771`, Proposition 4.2.
- S. Jackson, A. S. Kechris, and A. Louveau, *Countable Borel Equivalence Relations*, J. Math.
  Logic **2** (2002), 1–80, `doi:10.1142/s0219061302000138`.
- A. S. Kechris, *Topics in Orbit Equivalence*, Lecture Notes in Mathematics **1852**, Springer,
  2004, `doi:10.1007/b99421`.
- S. Gao, *Invariant Descriptive Set Theory*, Chapman & Hall/CRC, 2008,
  `doi:10.1201/9781584887942`.

## Tags

Borel graph, maximal independent set, discrete set, Bernoulli shift, free part, orbit quotient,
standard Borel space
-/

public section

/-! ### 1. Borel maximal independent and $r$-discrete sets -/

namespace PaperLib.SimpleGraph

open _root_.SimpleGraph MeasureTheory Set

section BorelMaximalIndependent

private noncomputable def indepStage {X : Type*} [MeasurableSpace X] [StandardBorelSpace X]
    [Nonempty X] (G : SimpleGraph X) (d : ℕ) (D : Set X) : ℕ → Set X
  | 0 => ∅
  | n + 1 =>
    indepStage G d D n ∪
      {x : X | x ∈ D ∧ (G.kstColoring d x).1 = n ∧
        ∀ i : Fin d, G.Adj x (G.borelNeighborFn d i x) →
          G.borelNeighborFn d i x ∉ indepStage G d D n}

private lemma indepStage_mono {X : Type*} [MeasurableSpace X] [StandardBorelSpace X]
    [Nonempty X] (G : SimpleGraph X) (d : ℕ) (D : Set X) {m n : ℕ} (hmn : m ≤ n) :
    indepStage G d D m ⊆ indepStage G d D n := by
  induction hmn with
  | refl => exact Subset.rfl
  | step _ ih => exact ih.trans subset_union_left

private lemma indepStage_subset {X : Type*} [MeasurableSpace X] [StandardBorelSpace X]
    [Nonempty X] (G : SimpleGraph X) (d : ℕ) (D : Set X) (n : ℕ) :
    indepStage G d D n ⊆ D := by
  induction n with
  | zero => exact empty_subset D
  | succ n ih =>
    rintro x (hx | ⟨hxD, _, _⟩)
    · exact ih hx
    · exact hxD

private lemma measurableSet_indepStage {X : Type*} [MeasurableSpace X] [StandardBorelSpace X]
    [Nonempty X] {G : SimpleGraph X} (hG : G.IsBorelGraph) {d : ℕ}
    (hd : G.HasBoundedDegree d) {D : Set X} (hD : MeasurableSet D) (n : ℕ) :
    MeasurableSet (indepStage G d D n) := by
  have hc : G.IsBorelProperColoring (G.kstColoring d) :=
    hG.isBorelProperColoring_kstColoring hd
  have hc_val : Measurable (fun x : X ↦ (G.kstColoring d x).1) :=
    (measurable_of_countable Fin.val).comp hc.measurable
  induction n with
  | zero => exact MeasurableSet.empty
  | succ n ih =>
    refine ih.union ?_
    have hset : {x : X | x ∈ D ∧ (G.kstColoring d x).1 = n ∧
        ∀ i : Fin d, G.Adj x (G.borelNeighborFn d i x) →
          G.borelNeighborFn d i x ∉ indepStage G d D n} =
        D ∩ ((fun x : X ↦ (G.kstColoring d x).1) ⁻¹' {n}) ∩
          ⋂ i : Fin d,
            ({x : X | G.Adj x (G.borelNeighborFn d i x)} ∩
              (G.borelNeighborFn d i ⁻¹' indepStage G d D n))ᶜ := by
      ext x
      simp only [mem_ofPred_eq, mem_inter_iff, mem_preimage, mem_singleton_iff, mem_iInter,
        mem_compl_iff, not_and, and_assoc]
    rw [hset]
    refine (hD.inter (hc_val (measurableSet_singleton n))).inter (MeasurableSet.iInter fun i ↦ ?_)
    have hfi : Measurable (G.borelNeighborFn d i) :=
      hG.measurable_borelNeighborFn hd.encard_neighborSet_le i
    exact (((measurable_id.prodMk hfi) hG.measurableSet_adj).inter (hfi ih)).compl

private lemma isIndepSet_indepStage {X : Type*} [MeasurableSpace X] [StandardBorelSpace X]
    [Nonempty X] {G : SimpleGraph X} (hG : G.IsBorelGraph) {d : ℕ}
    (hd : G.HasBoundedDegree d) (D : Set X) (n : ℕ) :
    G.IsIndepSet (indepStage G d D n) := by
  have hc : G.IsBorelProperColoring (G.kstColoring d) :=
    hG.isBorelProperColoring_kstColoring hd
  rw [isIndepSet_iff]
  induction n with
  | zero => exact pairwise_empty _
  | succ n ih =>
    intro x hx y hy hxy hadj
    rcases hx with hx | ⟨_, hcx, hnx⟩ <;> rcases hy with hy | ⟨_, hcy, hny⟩
    · exact ih hx hy hxy hadj
    · have hmem : x ∈ range (fun i : Fin d ↦ G.borelNeighborFn d i y) := by
        rw [range_borelNeighborFn_eq_neighborSet hd.encard_neighborSet_le ⟨x, hadj.symm⟩]
        exact hadj.symm
      rcases hmem with ⟨i, rfl⟩
      exact hny i hadj.symm hx
    · have hmem : y ∈ range (fun i : Fin d ↦ G.borelNeighborFn d i x) := by
        rw [range_borelNeighborFn_eq_neighborSet hd.encard_neighborSet_le ⟨y, hadj⟩]
        exact hadj
      rcases hmem with ⟨i, rfl⟩
      exact hnx i hadj hy
    · exact hc.ne_of_adj hadj (Fin.ext (hcx.trans hcy.symm))

/-- **Kechris–Solecki–Todorcevic Borel maximal independent set theorem**: every bounded-degree
Borel graph `G` on a standard Borel space `X` admits, inside any Borel vertex set `D`, a Borel
maximal independent subset `I ⊆ D`. -/
theorem IsBorelGraph.exists_isBorelMaximalIndepSet_subset
    {X : Type*} [MeasurableSpace X] [StandardBorelSpace X]
    {G : SimpleGraph X} (hG : G.IsBorelGraph) {d : ℕ} (hd : G.HasBoundedDegree d)
    {D : Set X} (hD : MeasurableSet D) :
    ∃ I : Set X, MeasurableSet I ∧ I ⊆ D ∧ G.IsIndepSet I ∧
      ∀ x ∈ D, x ∉ I → ∃ y ∈ I, G.Adj x y := by
  by_cases hne : Nonempty X
  · refine ⟨indepStage G d D (d + 1), measurableSet_indepStage hG hd hD (d + 1),
      indepStage_subset G d D (d + 1), isIndepSet_indepStage hG hd D (d + 1), ?_⟩
    intro x hxD hxI
    let n : ℕ := (G.kstColoring d x).1
    have hn_lt : n < d + 1 := (G.kstColoring d x).2
    have hnot : x ∉ indepStage G d D (n + 1) :=
      fun h ↦ hxI (indepStage_mono G d D hn_lt h)
    have hnot_new : ¬ (x ∈ D ∧ (G.kstColoring d x).1 = n ∧
        ∀ i : Fin d, G.Adj x (G.borelNeighborFn d i x) →
          G.borelNeighborFn d i x ∉ indepStage G d D n) :=
      fun h ↦ hnot (Or.inr h)
    push Not at hnot_new
    obtain ⟨i, hadj, hy⟩ := hnot_new hxD rfl
    exact ⟨G.borelNeighborFn d i x, indepStage_mono G d D hn_lt.le hy, hadj⟩
  · refine ⟨∅, MeasurableSet.empty, empty_subset D, (isIndepSet_iff G).mpr (pairwise_empty _), ?_⟩
    intro x
    exact False.elim (hne ⟨x⟩)

/-- Every bounded-degree Borel graph `G` on a standard Borel space `X` admits a Borel maximal
independent set `I : Set X`. -/
theorem IsBorelGraph.exists_isBorelMaximalIndepSet
    {X : Type*} [MeasurableSpace X] [StandardBorelSpace X]
    {G : SimpleGraph X} (hG : G.IsBorelGraph) {d : ℕ} (hd : G.HasBoundedDegree d) :
    ∃ I : Set X, MeasurableSet I ∧ G.IsIndepSet I ∧ ∀ x : X, x ∉ I → ∃ y ∈ I, G.Adj x y := by
  obtain ⟨I, hIm, -, hIind, hImax⟩ :=
    IsBorelGraph.exists_isBorelMaximalIndepSet_subset hG hd MeasurableSet.univ
  exact ⟨I, hIm, hIind, fun x hx ↦ hImax x (mem_univ x) hx⟩

end BorelMaximalIndependent

section DistanceGraph

/-- The distance-`r` graph `distanceGraph G r` on `Y`, joining distinct vertices `x ≠ y` at
extended graph distance `G.edist x y ≤ r`. -/
def distanceGraph {Y : Type*} (G : SimpleGraph Y) (r : ℕ) : SimpleGraph Y where
  Adj x y := x ≠ y ∧ G.edist x y ≤ (r : ℕ)
  symm := ⟨fun _ _ ⟨hne, hle⟩ ↦ ⟨hne.symm, by rwa [edist_comm]⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩

/-- Adjacency characterization for `PaperLib.SimpleGraph.distanceGraph`. -/
@[simp, grind =]
theorem distanceGraph_adj {Y : Type*} {G : SimpleGraph Y} {r : ℕ} {x y : Y} :
    (distanceGraph G r).Adj x y ↔ x ≠ y ∧ G.edist x y ≤ (r : ℕ) := Iff.rfl

/-- At radius `0`, `distanceGraph G 0` is the empty graph `⊥`. -/
@[simp]
theorem distanceGraph_zero_eq {Y : Type*} (G : SimpleGraph Y) :
    distanceGraph G 0 = ⊥ := by
  ext x y
  simp [nonpos_iff_eq_zero, G.edist_eq_zero_iff]

/-- At radius `1`, `distanceGraph G 1` coincides with `G`. -/
@[simp]
theorem distanceGraph_one_eq {Y : Type*} (G : SimpleGraph Y) :
    distanceGraph G 1 = G := by
  ext x y
  simp only [distanceGraph_adj, Nat.cast_one, G.edist_le_one_iff_adj_or_eq]
  exact ⟨fun ⟨hne, h⟩ ↦ h.elim id fun heq ↦ False.elim (hne heq),
    fun hadj ↦ ⟨G.ne_of_adj hadj, Or.inl hadj⟩⟩

/-- For any bounded-degree Borel graph `G` on a standard Borel space `X` and radius `r : ℕ`,
`distanceGraph G r` is a Borel graph. -/
theorem IsBorelGraph.isBorelGraph_distanceGraph
    {X : Type*} [MeasurableSpace X] [StandardBorelSpace X]
    {G : SimpleGraph X} (hG : G.IsBorelGraph) {d : ℕ} (hd : G.HasBoundedDegree d) (r : ℕ) :
    (distanceGraph G r).IsBorelGraph := by
  rw [isBorelGraph_iff]
  have heq : {p : X × X | (distanceGraph G r).Adj p.1 p.2} =
      {p : X × X | p.1 = p.2}ᶜ ∩ {p : X × X | G.edist p.1 p.2 ≤ (r : ℕ)} := by
    ext p
    simp [distanceGraph_adj]
  rw [heq]
  exact (Measurable.measurableSet_eq_of_standardBorel measurable_fst measurable_snd).compl.inter
    (hG.measurableSet_edist_le hd.encard_neighborSet_le r)

/-- If `G` has bounded degree `d`, then `distanceGraph G r` has bounded degree
`(d + 1) ^ (r + 1)`. -/
theorem HasBoundedDegree.hasBoundedDegree_distanceGraph
    {Y : Type*} {G : SimpleGraph Y} {d : ℕ} (hd : G.HasBoundedDegree d) (r : ℕ) :
    (distanceGraph G r).HasBoundedDegree ((d + 1) ^ (r + 1)) := by
  intro x
  refine (encard_le_encard fun y hy ↦ ?_).trans
    (G.encard_verticalSection_edist_le hd.encard_neighborSet_le r x)
  rw [mem_neighborSet, distanceGraph_adj] at hy
  exact hy.2

/-- **Borel maximal `r`-discrete set theorem**: every bounded-degree Borel graph `G` on a standard
Borel space `X` admits, inside any Borel set `D`, a Borel subset `B ⊆ D` whose distinct elements
lie at extended graph distance strictly greater than `r` and whose closed `r`-neighborhood covers
`D`. -/
theorem IsBorelGraph.exists_isBorelMaximalDiscreteSet_subset
    {X : Type*} [MeasurableSpace X] [StandardBorelSpace X]
    {G : SimpleGraph X} (hG : G.IsBorelGraph) {d : ℕ} (hd : G.HasBoundedDegree d) (r : ℕ)
    {D : Set X} (hD : MeasurableSet D) :
    ∃ B : Set X, MeasurableSet B ∧ B ⊆ D ∧
      (∀ x ∈ B, ∀ y ∈ B, x ≠ y → (r : ℕ∞) < G.edist x y) ∧
      ∀ x ∈ D, ∃ y ∈ B, G.edist x y ≤ (r : ℕ) := by
  obtain ⟨B, hBm, hBD, hBind, hBmax⟩ :=
    IsBorelGraph.exists_isBorelMaximalIndepSet_subset
      (IsBorelGraph.isBorelGraph_distanceGraph hG hd r)
      (HasBoundedDegree.hasBoundedDegree_distanceGraph hd r) hD
  refine ⟨B, hBm, hBD, fun x hx y hy hne ↦ ?_, fun x hxD ↦ ?_⟩
  · exact not_le.mp fun hle ↦ hBind hx hy hne ⟨hne, hle⟩
  · by_cases hxB : x ∈ B
    · exact ⟨x, hxB, by simp⟩
    · obtain ⟨y, hyB, hadj⟩ := hBmax x hxD hxB
      exact ⟨y, hyB, (distanceGraph_adj.mp hadj).2⟩

end DistanceGraph

end PaperLib.SimpleGraph

namespace PaperLib.Descriptive

open _root_.Descriptive _root_.SimpleGraph Function MeasureTheory Set SymbolicDynamics.FullShift

/-! ### 2. Multiplicative Bernoulli free part -/

section MulFreePart

/-- The free part `mulFreePart A Γ ⊆ (Γ → A)` of the multiplicative Bernoulli shift on an
arbitrary group `Γ`: configurations `x : Γ → A` whose stabilizer under
`SymbolicDynamics.FullShift.mulShift` is trivial. -/
def mulFreePart (A Γ : Type*) [Group Γ] : Set (Γ → A) :=
  {x | ∀ g : Γ, g ≠ 1 → mulShift g x ≠ x}

variable {A Γ : Type*} [Group Γ]

/-- Membership characterization for `PaperLib.Descriptive.mulFreePart`. -/
@[grind =]
lemma mem_mulFreePart_iff {x : Γ → A} :
    x ∈ mulFreePart A Γ ↔ ∀ g : Γ, g ≠ 1 → mulShift g x ≠ x := Iff.rfl

/-- Any group element fixing a point of `PaperLib.Descriptive.mulFreePart` under `mulShift` is
`1`. -/
lemma eq_one_of_mulShift_eq {x : Γ → A} (hx : x ∈ mulFreePart A Γ) {g : Γ}
    (hg : mulShift g x = x) : g = 1 := by
  by_contra hne
  exact hx g hne hg

/-- Conjugation invariance: `PaperLib.Descriptive.mulFreePart A Γ` is preserved by `mulShift g`. -/
lemma mulFreePart_mulShift_mem (g : Γ) {x : Γ → A} (hx : x ∈ mulFreePart A Γ) :
    mulShift g x ∈ mulFreePart A Γ := by
  intro h hh heq
  have hconj : g * h * g⁻¹ ≠ 1 := by
    intro h1
    apply hh
    have h2 : g⁻¹ * (g * h * g⁻¹) * g = g⁻¹ * 1 * g := by rw [h1]
    simpa [mul_assoc] using h2
  apply hx (g * h * g⁻¹) hconj
  ext t
  have ht := congr_fun heq (g⁻¹ * t)
  simpa [mulShift_apply, mul_assoc] using ht

/-- Shifting preserves membership in `PaperLib.Descriptive.mulFreePart`. -/
lemma mulFreePart_mulShift_mem_iff (g : Γ) {x : Γ → A} :
    mulShift g x ∈ mulFreePart A Γ ↔ x ∈ mulFreePart A Γ := by
  refine ⟨fun h ↦ ?_, mulFreePart_mulShift_mem g⟩
  have h' := mulFreePart_mulShift_mem g⁻¹ h
  have h0 : mulShift g⁻¹ (mulShift g x) = x := by
    ext t
    simp [mulShift_apply]
  rwa [h0] at h'

/-- The inverse left-shift action `PaperLib.Descriptive.mulFreeShift g x` on
`PaperLib.Descriptive.mulFreePart A Γ`, using `mulShift g⁻¹` so that
`(g₁ * g₂) • x = g₁ • (g₂ • x)` for non-abelian groups `Γ`. -/
def mulFreeShift (g : Γ) (x : mulFreePart A Γ) : mulFreePart A Γ :=
  ⟨mulShift g⁻¹ x.1, mulFreePart_mulShift_mem g⁻¹ x.2⟩

/-- Underlying configuration of `PaperLib.Descriptive.mulFreeShift`. -/
@[simp, grind =]
lemma val_mulFreeShift (g : Γ) (x : mulFreePart A Γ) :
    (mulFreeShift g x).1 = mulShift g⁻¹ x.1 := by rfl

/-- Shifting by `1` acts as the identity on `PaperLib.Descriptive.mulFreePart A Γ`. -/
@[simp, grind =]
lemma mulFreeShift_one (x : mulFreePart A Γ) :
    mulFreeShift (1 : Γ) x = x := by
  ext h
  simp

/-- Multiplication law for `PaperLib.Descriptive.mulFreeShift`. -/
lemma mulFreeShift_mul (g₁ g₂ : Γ) (x : mulFreePart A Γ) :
    mulFreeShift (g₁ * g₂) x = mulFreeShift g₁ (mulFreeShift g₂ x) := by
  ext h
  simp [mulShift_apply, mul_assoc]

/-- Left inverse law for `PaperLib.Descriptive.mulFreeShift`. -/
@[simp, grind =]
lemma mulFreeShift_inv_mul (g : Γ) (x : mulFreePart A Γ) :
    mulFreeShift g⁻¹ (mulFreeShift g x) = x := by
  rw [← mulFreeShift_mul, inv_mul_cancel, mulFreeShift_one]

/-- Right inverse law for `PaperLib.Descriptive.mulFreeShift`. -/
@[simp, grind =]
lemma mulFreeShift_mul_inv (g : Γ) (x : mulFreePart A Γ) :
    mulFreeShift g (mulFreeShift g⁻¹ x) = x := by
  rw [← mulFreeShift_mul, mul_inv_cancel, mulFreeShift_one]

/-- Every shift map `PaperLib.Descriptive.mulFreeShift g` is injective. -/
lemma mulFreeShift_injective (g : Γ) :
    Injective (mulFreeShift (A := A) g) := by
  intro x y hxy
  have h := congr_arg (mulFreeShift g⁻¹) hxy
  simpa using h

/-- Every shift map `PaperLib.Descriptive.mulFreeShift g` is surjective. -/
lemma mulFreeShift_surjective (g : Γ) :
    Surjective (mulFreeShift (A := A) g) :=
  fun y ↦ ⟨mulFreeShift g⁻¹ y, mulFreeShift_mul_inv g y⟩

/-- Every shift map `PaperLib.Descriptive.mulFreeShift g` is bijective. -/
lemma mulFreeShift_bijective (g : Γ) :
    Bijective (mulFreeShift (A := A) g) :=
  ⟨mulFreeShift_injective g, mulFreeShift_surjective g⟩

/-- Freeness of `PaperLib.Descriptive.mulFreeShift`: any `g : Γ` fixing `x : mulFreePart A Γ` is
`1`. -/
lemma eq_one_of_mulFreeShift_eq {g : Γ} {x : mulFreePart A Γ}
    (hg : mulFreeShift g x = x) : g = 1 :=
  inv_eq_one.mp (eq_one_of_mulShift_eq x.2 (congr_arg Subtype.val hg))

/-- Two shifts of a point in `PaperLib.Descriptive.mulFreePart A Γ` coincide iff the group elements
are equal. -/
lemma mulFreeShift_eq_iff_eq {g₁ g₂ : Γ} {x : mulFreePart A Γ} :
    mulFreeShift g₁ x = mulFreeShift g₂ x ↔ g₁ = g₂ := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ rfl⟩
  have hsub : mulFreeShift (g₁⁻¹ * g₂) x = x := by
    rw [mulFreeShift_mul, ← h, mulFreeShift_inv_mul]
  exact eq_of_inv_mul_eq_one (eq_one_of_mulFreeShift_eq hsub)

/-- The canonical left `MulAction` of `Γ` on `PaperLib.Descriptive.mulFreePart A Γ` given by
`PaperLib.Descriptive.mulFreeShift`. -/
instance instMulActionMulFreePart : MulAction Γ (mulFreePart A Γ) where
  smul := mulFreeShift
  one_smul := mulFreeShift_one
  mul_smul := mulFreeShift_mul

/-- Evaluation of `•` on `PaperLib.Descriptive.mulFreePart A Γ` as
`PaperLib.Descriptive.mulFreeShift`. -/
@[simp, grind =]
lemma smul_mulFreePart_eq_mulFreeShift (g : Γ) (x : mulFreePart A Γ) :
    g • x = mulFreeShift g x := rfl

/-- For any `g : Γ` and Hausdorff alphabet `A`, `{x : Γ → A | mulShift g x ≠ x}` is open in
the product topology on `Γ → A`. -/
theorem isOpen_mulShift_ne [TopologicalSpace A] [T2Space A] (g : Γ) :
    IsOpen {x : Γ → A | mulShift g x ≠ x} :=
  isOpen_ne_fun (continuous_mulShift g) continuous_id

/-- For a countable group `Γ` and Hausdorff alphabet `A`, `PaperLib.Descriptive.mulFreePart A Γ`
is a $G_\delta$ subset of `Γ → A`. -/
theorem isGδ_mulFreePart [Countable Γ] [TopologicalSpace A] [T2Space A] :
    IsGδ (mulFreePart A Γ) := by
  have heq : mulFreePart A Γ =
      ⋂ g ∈ ({g : Γ | g ≠ 1} : Set Γ), {x : Γ → A | mulShift g x ≠ x} := by
    ext x
    simp [mem_mulFreePart_iff]
  rw [heq]
  exact IsGδ.biInter_of_isOpen (to_countable _) fun g _ ↦ isOpen_mulShift_ne g

/-- For a countable group `Γ` and Polish alphabet `A`, `PaperLib.Descriptive.mulFreePart A Γ` is a
Polish space. -/
theorem polishSpace_mulFreePart [Countable Γ] [TopologicalSpace A] [PolishSpace A] :
    PolishSpace (mulFreePart A Γ) :=
  (isGδ_mulFreePart (A := A) (Γ := Γ)).polishSpace

/-- For a countable group `Γ` and Polish Borel alphabet `A`,
`PaperLib.Descriptive.mulFreePart A Γ` is a `StandardBorelSpace`. -/
theorem standardBorelSpace_mulFreePart [Countable Γ] [TopologicalSpace A] [PolishSpace A]
    [MeasurableSpace A] [BorelSpace A] :
    StandardBorelSpace (mulFreePart A Γ) :=
  let _ : PolishSpace (mulFreePart A Γ) := polishSpace_mulFreePart
  inferInstance

/-- For a countable group `Γ` and Polish Borel alphabet `A`,
`PaperLib.Descriptive.mulFreePart A Γ` is a measurable subset of `Γ → A`. -/
@[measurability]
theorem measurableSet_mulFreePart [Countable Γ] [TopologicalSpace A] [PolishSpace A]
    [MeasurableSpace A] [BorelSpace A] :
    MeasurableSet (mulFreePart A Γ) :=
  (isGδ_mulFreePart (A := A) (Γ := Γ)).measurableSet

/-- Each shift map `PaperLib.Descriptive.mulFreeShift g` is continuous. -/
@[fun_prop]
lemma continuous_mulFreeShift [TopologicalSpace A] (g : Γ) :
    Continuous (mulFreeShift (A := A) g) :=
  ((continuous_mulShift g⁻¹).comp continuous_subtype_val).subtype_mk _

/-- Each shift map `PaperLib.Descriptive.mulFreeShift g` is measurable. -/
@[fun_prop]
lemma measurable_mulFreeShift [MeasurableSpace A] (g : Γ) :
    Measurable (mulFreeShift (A := A) g) := by
  change Measurable (fun x : mulFreePart A Γ ↦
    (⟨mulShift g⁻¹ x.1, mulFreePart_mulShift_mem g⁻¹ x.2⟩ : mulFreePart A Γ))
  refine Measurable.subtype_mk ?_
  rw [measurable_pi_iff]
  intro h
  exact (measurable_pi_apply (g⁻¹ * h)).comp measurable_subtype_coe

/-- The indicator configuration of `1 : Γ` belongs to `PaperLib.Descriptive.mulFreePart Bool Γ`.
-/
theorem mulFreePart_bool_nonempty [DecidableEq Γ] :
    (fun h : Γ ↦ decide (h = 1)) ∈ mulFreePart Bool Γ := by
  intro g hg heq
  have hval := congr_fun heq 1
  simp only [mulShift_apply, mul_one, decide_true, decide_eq_true_eq] at hval
  exact hg hval

/-- When `Γ` is nontrivial, `PaperLib.Descriptive.mulFreePart Bool Γ` is nontrivial. -/
theorem nontrivial_mulFreePart_bool [Nontrivial Γ] : Nontrivial (mulFreePart Bool Γ) := by
  classical
  let x₀ : mulFreePart Bool Γ := ⟨fun h ↦ decide (h = 1), mulFreePart_bool_nonempty⟩
  obtain ⟨g, hg⟩ := exists_ne (1 : Γ)
  refine ⟨⟨x₀, mulFreeShift g x₀, fun heq ↦ ?_⟩⟩
  exact hg (eq_one_of_mulFreeShift_eq heq.symm)

/-- When `Γ` is nontrivial, no constant configuration belongs to
`PaperLib.Descriptive.mulFreePart A Γ`. -/
theorem const_notMem_mulFreePart [Nontrivial Γ] (a : A) :
    (fun _ : Γ ↦ a) ∉ mulFreePart A Γ := by
  intro h
  obtain ⟨g, hg⟩ := exists_ne (1 : Γ)
  exact h g hg rfl

end MulFreePart

/-! ### 3. Borel orbit quotient by a finite normal subgroup -/

section BorelOrbitQuotient

variable {Γ : Type*} [Group Γ]

/-- Borel transversal `borelOrbitQuotient Δ X ⊆ X` consisting of the `BorelLE`-minimal
elements of the `Δ`-orbits in `X`. -/
def borelOrbitQuotient (Δ : Subgroup Γ) (X : Type*) [MeasurableSpace X] [StandardBorelSpace X]
    [MulAction Γ X] : Set X :=
  {x : X | ∀ d : Δ, BorelLE x ((d : Γ) • x)}

variable (Δ : Subgroup Γ)
variable {X : Type*} [MeasurableSpace X] [StandardBorelSpace X] [MulAction Γ X]

/-- Membership characterization for `PaperLib.Descriptive.borelOrbitQuotient`. -/
@[grind =]
lemma mem_borelOrbitQuotient_iff {x : X} :
    x ∈ borelOrbitQuotient Δ X ↔ ∀ d : Δ, BorelLE x ((d : Γ) • x) := Iff.rfl

/-- If a finite subgroup `Δ : Subgroup Γ` acts Borel measurably on a standard Borel space `X`,
then `PaperLib.Descriptive.borelOrbitQuotient Δ X` is a measurable subset of `X`. -/
@[measurability]
theorem measurableSet_borelOrbitQuotient [Finite Δ]
    (hmeas : ∀ d : Δ, Measurable (fun x : X ↦ (d : Γ) • x)) :
    MeasurableSet (borelOrbitQuotient Δ X) := by
  have heq : borelOrbitQuotient Δ X = ⋂ d : Δ, {x : X | BorelLE x ((d : Γ) • x)} := by
    ext x
    simp [mem_borelOrbitQuotient_iff]
  rw [heq]
  exact MeasurableSet.iInter fun d ↦ measurable_id.measurableSet_borelLE (hmeas d)

/-- If a finite subgroup `Δ : Subgroup Γ` acts Borel measurably on a standard Borel space `X`,
then `PaperLib.Descriptive.borelOrbitQuotient Δ X` is a `StandardBorelSpace`. -/
theorem standardBorelSpace_borelOrbitQuotient [Finite Δ]
    (hmeas : ∀ d : Δ, Measurable (fun x : X ↦ (d : Γ) • x)) :
    StandardBorelSpace (borelOrbitQuotient Δ X) :=
  (measurableSet_borelOrbitQuotient Δ hmeas).standardBorel

/-- Canonical Borel representative `borelOrbitRep Δ x` in
`PaperLib.Descriptive.borelOrbitQuotient Δ X`, picking the `BorelLE`-least point in the finite
`Δ`-orbit of `x`. -/
noncomputable def borelOrbitRep [Finite Δ] (x : X) : borelOrbitQuotient Δ X :=
  have : Nonempty X := ⟨x⟩
  let S : Set X := range fun d : Δ ↦ (d : Γ) • x
  have hne : S.Nonempty := ⟨x, ⟨1, one_smul Γ x⟩⟩
  have hfin : S.Finite := finite_range _
  ⟨borelMin S, by
    intro d
    obtain ⟨d₀, hd₀⟩ := borelMin_mem hne hfin
    refine borelLE_borelMin hne hfin ⟨d * d₀, ?_⟩
    simp only [Subgroup.coe_mul, mul_smul, hd₀]⟩

/-- Underlying value of `PaperLib.Descriptive.borelOrbitRep`. -/
lemma val_borelOrbitRep [Finite Δ] (x : X) :
    (borelOrbitRep Δ x).1 =
      @borelMin X _ _ ⟨x⟩ (range fun d : Δ ↦ (d : Γ) • x) := by rfl

/-- Underlying value of `PaperLib.Descriptive.borelOrbitRep` when `[Nonempty X]` is available. -/
lemma val_borelOrbitRep_eq [Finite Δ] [Nonempty X] (x : X) :
    (borelOrbitRep Δ x).1 = borelMin (range fun d : Δ ↦ (d : Γ) • x) := by rfl

/-- The representative `borelOrbitRep Δ x` lies in the `Δ`-orbit of `x`. -/
theorem exists_smul_eq_borelOrbitRep [Finite Δ] (x : X) :
    ∃ d : Δ, (d : Γ) • x = (borelOrbitRep Δ x).1 := by
  have : Nonempty X := ⟨x⟩
  rw [val_borelOrbitRep_eq]
  exact borelMin_mem (s := range fun d : Δ ↦ (d : Γ) • x) ⟨x, ⟨1, one_smul Γ x⟩⟩ (finite_range _)

private lemma borelOrbitRep_eq_of_mem_orbit [Finite Δ] {x : X} {y : borelOrbitQuotient Δ X}
    {d : Δ} (hd : (d : Γ) • x = y.1) : borelOrbitRep Δ x = y := by
  have : Nonempty X := ⟨x⟩
  refine Subtype.ext ?_
  rw [val_borelOrbitRep_eq]
  refine borelMin_eq_of_mem_of_forall_borelLE ⟨d, hd⟩ ?_
  rintro _ ⟨d', rfl⟩
  dsimp only
  have heq : ((d' * d⁻¹ : Δ) : Γ) • y.1 = (d' : Γ) • x := by
    rw [← hd, Subgroup.coe_mul, Subgroup.coe_inv, ← mul_smul, inv_mul_cancel_right]
  rw [← heq]
  exact y.2 (d' * d⁻¹)

/-- Acting by `d : Δ` does not change `borelOrbitRep Δ`. -/
theorem borelOrbitRep_smul_eq_self [Finite Δ] (d : Δ) (x : X) :
    borelOrbitRep Δ ((d : Γ) • x) = borelOrbitRep Δ x := by
  obtain ⟨d₀, hd₀⟩ := exists_smul_eq_borelOrbitRep Δ x
  refine borelOrbitRep_eq_of_mem_orbit Δ (d := d₀ * d⁻¹) ?_
  rw [Subgroup.coe_mul, Subgroup.coe_inv, ← mul_smul, inv_mul_cancel_right, hd₀]

/-- `borelOrbitRep Δ` restricts to the identity on `borelOrbitQuotient Δ X`. -/
theorem borelOrbitRep_eq_self [Finite Δ] (y : borelOrbitQuotient Δ X) :
    borelOrbitRep Δ y.1 = y :=
  borelOrbitRep_eq_of_mem_orbit Δ (d := 1) (one_smul Γ y.1)

/-- Two points have the same `borelOrbitRep Δ` iff they lie in the same `Δ`-orbit. -/
theorem borelOrbitRep_eq_iff [Finite Δ] {x₁ x₂ : X} :
    borelOrbitRep Δ x₁ = borelOrbitRep Δ x₂ ↔ ∃ d : Δ, (d : Γ) • x₁ = x₂ := by
  refine ⟨fun h ↦ ?_, fun ⟨d, hd⟩ ↦ hd ▸ (borelOrbitRep_smul_eq_self Δ d x₁).symm⟩
  obtain ⟨d₁, hd₁⟩ := exists_smul_eq_borelOrbitRep Δ x₁
  obtain ⟨d₂, hd₂⟩ := exists_smul_eq_borelOrbitRep Δ x₂
  refine ⟨d₂⁻¹ * d₁, ?_⟩
  rw [Subgroup.coe_mul, Subgroup.coe_inv, mul_smul, hd₁, h, ← hd₂, inv_smul_smul]

/-- If a finite subgroup `Δ : Subgroup Γ` acts Borel measurably on a standard Borel space `X`,
then `PaperLib.Descriptive.borelOrbitRep Δ : X → borelOrbitQuotient Δ X` is measurable. -/
@[fun_prop]
theorem measurable_borelOrbitRep [Finite Δ]
    (hmeas : ∀ d : Δ, Measurable (fun x : X ↦ (d : Γ) • x)) :
    Measurable (borelOrbitRep Δ (X := X)) := by
  refine Measurable.subtype_mk ?_
  by_cases hne : Nonempty X
  · let R : Set (X × X) := ⋃ d : Δ, {p : X × X | (d : Γ) • p.1 = p.2}
    have hR : MeasurableSet R := MeasurableSet.iUnion fun d ↦
      ((hmeas d).comp measurable_fst).measurableSet_eq_of_standardBorel measurable_snd
    let : Fintype Δ := Fintype.ofFinite Δ
    have hM : ∀ x : X, (verticalSection R x).encard ≤ Fintype.card Δ := fun x ↦ by
      have hsec : verticalSection R x = range fun d : Δ ↦ (d : Γ) • x := by
        ext y
        simp [R, mem_verticalSection]
      rw [hsec, ← image_univ]
      exact (encard_image_le _ univ).trans (by simp)
    have hsel : Measurable (borelSectionSelector R) := hR.measurable_borelSectionSelector hM
    have heq : (fun x : X ↦ borelMin (range fun d : Δ ↦ (d : Γ) • x)) =
        borelSectionSelector R := by
      ext x
      rw [borelSectionSelector_def]
      congr 1
      ext y
      simp [R, mem_verticalSection]
    change Measurable (fun x : X ↦ borelMin (range fun d : Δ ↦ (d : Γ) • x))
    rw [heq]
    exact hsel
  · intro B _
    convert MeasurableSet.empty
    ext x
    exact False.elim (hne ⟨x⟩)

/-- Induced quotient map `borelOrbitSmul Δ q y` of `Γ ⧸ Δ` on
`PaperLib.Descriptive.borelOrbitQuotient Δ X` via coset representatives (a `Γ ⧸ Δ`-action when
`[Δ.Normal]`). -/
noncomputable def borelOrbitSmul [Finite Δ] (q : Γ ⧸ Δ) (y : borelOrbitQuotient Δ X) :
    borelOrbitQuotient Δ X :=
  borelOrbitRep Δ (Quotient.out q • y.1)

/-- If `Γ` acts Borel measurably on `X`, then each `PaperLib.Descriptive.borelOrbitSmul Δ q` is
measurable. -/
@[fun_prop]
theorem measurable_borelOrbitSmul [Finite Δ]
    (hmeas : ∀ g : Γ, Measurable (fun x : X ↦ g • x)) (q : Γ ⧸ Δ) :
    Measurable (borelOrbitSmul Δ (X := X) q) :=
  (measurable_borelOrbitRep Δ fun d ↦ hmeas d).comp
    ((hmeas (Quotient.out q)).comp measurable_subtype_coe)

section NormalQuotientAction

variable [Finite Δ] [Δ.Normal]

private lemma borelOrbitRep_smul_eq_of_mk_eq {g₁ g₂ : Γ}
    (hmk : (QuotientGroup.mk g₁ : Γ ⧸ Δ) = QuotientGroup.mk g₂) (x : X) :
    borelOrbitRep Δ (g₁ • x) = borelOrbitRep Δ (g₂ • x) := by
  have hmem : g₁⁻¹ * g₂ ∈ Δ := QuotientGroup.eq.mp hmk
  have hconj : g₁ * (g₁⁻¹ * g₂) * g₁⁻¹ ∈ Δ := Subgroup.Normal.conj_mem _ hmem g₁
  have heq : (⟨g₁ * (g₁⁻¹ * g₂) * g₁⁻¹, hconj⟩ : Δ).1 • (g₁ • x) = g₂ • x := by
    change (g₁ * (g₁⁻¹ * g₂) * g₁⁻¹) • (g₁ • x) = g₂ • x
    rw [← mul_smul, mul_assoc (g₁ * (g₁⁻¹ * g₂)) g₁⁻¹ g₁, inv_mul_cancel, mul_one,
      ← mul_assoc g₁ g₁⁻¹ g₂, mul_inv_cancel, one_mul]
  rw [← heq]
  exact (borelOrbitRep_smul_eq_self Δ ⟨g₁ * (g₁⁻¹ * g₂) * g₁⁻¹, hconj⟩ (g₁ • x)).symm

private lemma borelOrbitRep_smul_sub_smul (g : Γ) (d : Δ) (x : X) :
    borelOrbitRep Δ (g • ((d : Γ) • x)) = borelOrbitRep Δ (g • x) := by
  have hconj : g * (d : Γ) * g⁻¹ ∈ Δ := Subgroup.Normal.conj_mem (d : Γ) d.2 g
  have heq : (⟨g * (d : Γ) * g⁻¹, hconj⟩ : Δ).1 • (g • x) = g • ((d : Γ) • x) := by
    change (g * (d : Γ) * g⁻¹) • (g • x) = g • ((d : Γ) • x)
    rw [← mul_smul, mul_assoc (g * (d : Γ)) g⁻¹ g, inv_mul_cancel, mul_one, mul_smul]
  rw [← heq]
  exact borelOrbitRep_smul_eq_self Δ ⟨g * (d : Γ) * g⁻¹, hconj⟩ (g • x)

/-- Evaluation of `PaperLib.Descriptive.borelOrbitSmul` on a coset `QuotientGroup.mk g`. -/
@[simp, grind =]
theorem borelOrbitSmul_mk (g : Γ) (y : borelOrbitQuotient Δ X) :
    borelOrbitSmul Δ (QuotientGroup.mk g) y = borelOrbitRep Δ (g • y.1) :=
  borelOrbitRep_smul_eq_of_mk_eq Δ (QuotientGroup.out_eq' (QuotientGroup.mk g)) y.1

/-- The identity coset acts trivially under `PaperLib.Descriptive.borelOrbitSmul`. -/
@[simp, grind =]
theorem borelOrbitSmul_one (y : borelOrbitQuotient Δ X) :
    borelOrbitSmul Δ (1 : Γ ⧸ Δ) y = y := by
  rw [← QuotientGroup.mk_one, borelOrbitSmul_mk, one_smul, borelOrbitRep_eq_self]

/-- Group multiplication law for `PaperLib.Descriptive.borelOrbitSmul`. -/
theorem borelOrbitSmul_mul (q₁ q₂ : Γ ⧸ Δ) (y : borelOrbitQuotient Δ X) :
    borelOrbitSmul Δ (q₁ * q₂) y = borelOrbitSmul Δ q₁ (borelOrbitSmul Δ q₂ y) := by
  induction q₁ using QuotientGroup.induction_on with | _ g₁ =>
  induction q₂ using QuotientGroup.induction_on with | _ g₂ =>
  rw [← QuotientGroup.mk_mul, borelOrbitSmul_mk, borelOrbitSmul_mk, borelOrbitSmul_mk, mul_smul]
  obtain ⟨d, hd⟩ := exists_smul_eq_borelOrbitRep Δ (g₂ • y.1)
  rw [← hd, borelOrbitRep_smul_sub_smul]

/-- Left inverse law for `PaperLib.Descriptive.borelOrbitSmul`. -/
@[simp, grind =]
theorem borelOrbitSmul_inv_mul (q : Γ ⧸ Δ) (y : borelOrbitQuotient Δ X) :
    borelOrbitSmul Δ q⁻¹ (borelOrbitSmul Δ q y) = y := by
  rw [← borelOrbitSmul_mul, inv_mul_cancel, borelOrbitSmul_one]

/-- Right inverse law for `PaperLib.Descriptive.borelOrbitSmul`. -/
@[simp, grind =]
theorem borelOrbitSmul_mul_inv (q : Γ ⧸ Δ) (y : borelOrbitQuotient Δ X) :
    borelOrbitSmul Δ q (borelOrbitSmul Δ q⁻¹ y) = y := by
  rw [← borelOrbitSmul_mul, mul_inv_cancel, borelOrbitSmul_one]

/-- Each quotient action map `PaperLib.Descriptive.borelOrbitSmul Δ q` is injective. -/
theorem borelOrbitSmul_injective (q : Γ ⧸ Δ) :
    Injective (borelOrbitSmul Δ (X := X) q) := by
  intro y₁ y₂ h
  have h' := congr_arg (borelOrbitSmul Δ q⁻¹) h
  simpa using h'

/-- Each quotient action map `PaperLib.Descriptive.borelOrbitSmul Δ q` is bijective. -/
theorem borelOrbitSmul_bijective (q : Γ ⧸ Δ) :
    Bijective (borelOrbitSmul Δ (X := X) q) :=
  ⟨borelOrbitSmul_injective Δ q, fun y ↦ ⟨borelOrbitSmul Δ q⁻¹ y, borelOrbitSmul_mul_inv Δ q y⟩⟩

/-- Equivariance of `PaperLib.Descriptive.borelOrbitRep` under the `Γ`-action and quotient
`Γ ⧸ Δ`-action. -/
theorem borelOrbitRep_smul (g : Γ) (x : X) :
    borelOrbitRep Δ (g • x) = borelOrbitSmul Δ (QuotientGroup.mk g) (borelOrbitRep Δ x) := by
  rw [borelOrbitSmul_mk]
  obtain ⟨d, hd⟩ := exists_smul_eq_borelOrbitRep Δ x
  rw [← hd, borelOrbitRep_smul_sub_smul]

/-- Freeness transfer: if `Γ` acts freely on `X`, then `PaperLib.Descriptive.borelOrbitSmul Δ` is
a free `Γ ⧸ Δ`-action on `PaperLib.Descriptive.borelOrbitQuotient Δ X`. -/
theorem eq_one_of_borelOrbitSmul_eq (hfree : ∀ (g : Γ) (x : X), g • x = x → g = 1)
    {q : Γ ⧸ Δ} {y : borelOrbitQuotient Δ X} (hq : borelOrbitSmul Δ q y = y) :
    q = 1 := by
  induction q using QuotientGroup.induction_on with | _ g =>
  rw [borelOrbitSmul_mk] at hq
  have hrep : borelOrbitRep Δ (g • y.1) = borelOrbitRep Δ y.1 :=
    hq.trans (borelOrbitRep_eq_self Δ y).symm
  obtain ⟨d, hd⟩ := (borelOrbitRep_eq_iff Δ).mp hrep
  rw [← mul_smul] at hd
  have h1 : (d : Γ) * g = 1 := hfree ((d : Γ) * g) y.1 hd
  have hg : g = (d : Γ)⁻¹ := eq_inv_of_mul_eq_one_right h1
  rw [QuotientGroup.eq_one_iff, hg]
  exact inv_mem d.2

end NormalQuotientAction

end BorelOrbitQuotient

/-! ### 4. Domain-authentic concrete witnesses -/

section ConcreteWitnesses

open PaperLib.SimpleGraph

private theorem exists_isBorelMaximalIndepSet_matchingGraph :
    ∃ I : Set ℕ, MeasurableSet I ∧ matchingGraph.IsIndepSet I ∧
      (∀ n : ℕ, n ∉ I → ∃ m ∈ I, matchingGraph.Adj n m) ∧
      I.Nonempty ∧ I ≠ Set.univ := by
  obtain ⟨I, hIm, hIind, hImax⟩ :=
    IsBorelGraph.exists_isBorelMaximalIndepSet
      isBorelGraph_matchingGraph hasBoundedDegree_matchingGraph
  have hadj01 : matchingGraph.Adj 0 1 := by simp [matchingGraph_adj]
  refine ⟨I, hIm, hIind, hImax, ?_, ?_⟩
  · by_cases h0 : (0 : ℕ) ∈ I
    · exact ⟨0, h0⟩
    · obtain ⟨m, hm, _⟩ := hImax 0 h0
      exact ⟨m, hm⟩
  · intro huniv
    have h0 : (0 : ℕ) ∈ I := huniv.symm ▸ mem_univ 0
    have h1 : (1 : ℕ) ∈ I := huniv.symm ▸ mem_univ 1
    exact hIind h0 h1 (by decide) hadj01

private theorem not_isIndepSet_univ_matchingGraph : ¬ matchingGraph.IsIndepSet Set.univ :=
  fun h ↦ h (mem_univ 0) (mem_univ 1) (by decide) (by simp [matchingGraph_adj])

private theorem exists_isBorelMaximalDiscreteSet_intShift :
    let G : SimpleGraph ℤ := functionalGraph fun z : ℤ ↦ z + 1
    ∃ B : Set ℤ, MeasurableSet B ∧
      (∀ x ∈ B, ∀ y ∈ B, x ≠ y → (2 : ℕ∞) < G.edist x y) ∧
      (∀ x : ℤ, ∃ y ∈ B, G.edist x y ≤ (2 : ℕ)) ∧
      B.Nonempty ∧ B ≠ Set.univ := by
  let f : ℤ → ℤ := fun z ↦ z + 1
  let G : SimpleGraph ℤ := functionalGraph f
  have hf_meas : Measurable f := measurable_of_countable f
  have hf_inj : Injective f := fun _ _ h ↦ by dsimp [f] at h; omega
  have hG : G.IsBorelGraph := isBorelGraph_functionalGraph hf_meas
  have hd : G.HasBoundedDegree 2 := hasBoundedDegree_two_functionalGraph_of_injective hf_inj
  obtain ⟨B, hBm, -, hBsep, hBcov⟩ :=
    IsBorelGraph.exists_isBorelMaximalDiscreteSet_subset hG hd 2 MeasurableSet.univ
  have hBcov' : ∀ x : ℤ, ∃ y ∈ B, G.edist x y ≤ (2 : ℕ) := fun x ↦ hBcov x (mem_univ x)
  have hadj01 : G.Adj 0 1 := by simp [G, f, functionalGraph_adj]
  refine ⟨B, hBm, hBsep, hBcov', ?_, ?_⟩
  · obtain ⟨y, hyB, _⟩ := hBcov' 0
    exact ⟨y, hyB⟩
  · intro huniv
    have h0 : (0 : ℤ) ∈ B := huniv.symm ▸ mem_univ 0
    have h1 : (1 : ℤ) ∈ B := huniv.symm ▸ mem_univ 1
    have hlt := hBsep 0 h0 1 h1 (by decide)
    have hle : G.edist 0 1 ≤ (2 : ℕ∞) :=
      (G.edist_le_one_iff_adj_or_eq.mpr (Or.inl hadj01)).trans (by norm_num)
    exact (not_le_of_gt hlt) hle

private theorem standardBorelSpace_mulFreePart_bool_zmod_two_prod_int :
    StandardBorelSpace (mulFreePart Bool (Multiplicative (ZMod 2) × Multiplicative ℤ)) := by
  have : Countable (Multiplicative (ZMod 2)) := Multiplicative.toAdd.injective.countable
  have : Countable (Multiplicative ℤ) := Multiplicative.toAdd.injective.countable
  exact standardBorelSpace_mulFreePart

private theorem exists_nontrivial_borelOrbitQuotient_free_action :
    let Γ := Multiplicative (ZMod 2) × Multiplicative ℤ
    let Δ : Subgroup Γ := Subgroup.prod ⊤ ⊥
    ∃ (_ : StandardBorelSpace (mulFreePart Bool Γ)) (_ : Finite Δ) (_ : Δ.Normal)
      (_ : Nontrivial Δ) (_ : Nontrivial (Γ ⧸ Δ)),
      StandardBorelSpace (borelOrbitQuotient Δ (mulFreePart Bool Γ)) ∧
      Nontrivial (borelOrbitQuotient Δ (mulFreePart Bool Γ)) ∧
      borelOrbitQuotient Δ (mulFreePart Bool Γ) ≠ Set.univ ∧
      (∀ q : Γ ⧸ Δ, Measurable (borelOrbitSmul Δ (X := mulFreePart Bool Γ) q)) ∧
      (∀ (q : Γ ⧸ Δ) (y : borelOrbitQuotient Δ (mulFreePart Bool Γ)),
        borelOrbitSmul Δ q y = y → q = 1) := by
  let Γ := Multiplicative (ZMod 2) × Multiplicative ℤ
  let Δ : Subgroup Γ := Subgroup.prod ⊤ ⊥
  let X := mulFreePart Bool Γ
  -- Step 1: Verify `X` is standard Borel and `Δ` is finite, normal, nontrivial with `Γ ⧸ Δ ≠ 1`.
  have hXsb : StandardBorelSpace X := standardBorelSpace_mulFreePart_bool_zmod_two_prod_int
  have hΔfin : Finite Δ := by
    refine Finite.of_injective (fun d : Δ ↦ Multiplicative.toAdd d.1.1) fun d₁ d₂ h ↦ ?_
    have h1 : d₁.1.2 = 1 := Subgroup.mem_bot.mp d₁.2.2
    have h2 : d₂.1.2 = 1 := Subgroup.mem_bot.mp d₂.2.2
    exact Subtype.ext (Prod.ext (Multiplicative.toAdd.injective h) (h1.trans h2.symm))
  have hΔnorm : Δ.Normal :=
    ⟨fun _ hn _ ↦ by rwa [mul_right_comm, mul_inv_cancel, one_mul]⟩
  let d₀ : Δ := ⟨(Multiplicative.ofAdd (1 : ZMod 2), 1), trivial, rfl⟩
  have hd₀_ne : d₀ ≠ 1 := by
    intro h
    have h1 := congrArg (fun d : Δ ↦ Multiplicative.toAdd d.1.1) h
    simp [d₀] at h1
  have hΔnontriv : Nontrivial Δ := ⟨⟨d₀, 1, hd₀_ne⟩⟩
  let g₁ : Γ := (1, Multiplicative.ofAdd (1 : ℤ))
  have hq₁_ne : (QuotientGroup.mk g₁ : Γ ⧸ Δ) ≠ 1 := by
    intro hmem
    rw [QuotientGroup.eq_one_iff] at hmem
    have hbot : Multiplicative.ofAdd (1 : ℤ) = 1 := Subgroup.mem_bot.mp hmem.2
    have h1 := congrArg Multiplicative.toAdd hbot
    simp at h1
  have hqnontriv : Nontrivial (Γ ⧸ Δ) := ⟨⟨QuotientGroup.mk g₁, 1, hq₁_ne⟩⟩
  -- Step 2: Establish measurability and freeness of the shift action on `X`.
  have hmeas : ∀ g : Γ, Measurable (fun x : X ↦ g • x) := fun g ↦ measurable_mulFreeShift g
  have hfree : ∀ (g : Γ) (x : X), g • x = x → g = 1 :=
    fun _ _ hg ↦ eq_one_of_mulFreeShift_eq hg
  -- Step 3: Show `borelOrbitQuotient Δ X` is nontrivial and a proper subset of `X`.
  let x₀ : X := ⟨fun h ↦ decide (h = 1), mulFreePart_bool_nonempty⟩
  let y₀ : borelOrbitQuotient Δ X := borelOrbitRep Δ x₀
  let y₁ : borelOrbitQuotient Δ X := borelOrbitSmul Δ (QuotientGroup.mk g₁) y₀
  have hy_ne : y₁ ≠ y₀ := fun h ↦ hq₁_ne (eq_one_of_borelOrbitSmul_eq Δ hfree h)
  have hnot_univ : borelOrbitQuotient Δ X ≠ Set.univ := by
    intro huniv
    have hd₀y : (d₀ : Γ) • y₀.1 ∈ borelOrbitQuotient Δ X :=
      Set.eq_univ_iff_forall.mp huniv _
    have hle1 : BorelLE y₀.1 ((d₀ : Γ) • y₀.1) := y₀.2 d₀
    have hle2 : BorelLE ((d₀ : Γ) • y₀.1) y₀.1 := by
      have h2 := hd₀y d₀⁻¹
      rwa [Subgroup.coe_inv, inv_smul_smul] at h2
    have heq : (d₀ : Γ) • y₀.1 = y₀.1 := borelLE_antisymm hle2 hle1
    exact hd₀_ne (Subtype.ext (hfree (d₀ : Γ) y₀.1 heq))
  exact ⟨hXsb, hΔfin, hΔnorm, hΔnontriv, hqnontriv,
    standardBorelSpace_borelOrbitQuotient Δ fun d ↦ hmeas d,
    ⟨⟨y₁, y₀, hy_ne⟩⟩, hnot_univ, measurable_borelOrbitSmul Δ hmeas,
    fun _ _ hq ↦ eq_one_of_borelOrbitSmul_eq Δ hfree hq⟩

end ConcreteWitnesses

end PaperLib.Descriptive
