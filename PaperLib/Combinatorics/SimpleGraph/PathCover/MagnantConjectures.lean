module

public import PaperLib.Combinatorics.SimpleGraph.PathCover.Defs
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Basic.Real.Basic

import PaperLib.Combinatorics.SimpleGraph.PathCover.Basic

/-!
# Magnant–Martin and Magnant–Wang–Yuan Path Partition Conjectures

Formalizes the Magnant–Martin (2009) and Magnant–Wang–Yuan (2016) path partition conjectures
for finite simple graphs under standard Lean axioms, together with the vertex-cut component lower
bound, unconditional base regimes, disjoint-copy operations, and exact tightness families.

## Main definitions

- `PaperLib.SimpleGraph.SatisfiesMagnantMartinBound`,
  `PaperLib.SimpleGraph.MagnantMartinConjecture`: the Magnant–Martin path partition bound
  `(d + 1) * pp(G) ≤ |V|` for `d`-regular finite simple graphs and the corresponding open
  conjecture.
- `PaperLib.SimpleGraph.magnantWangYuanBound`,
  `PaperLib.SimpleGraph.SatisfiesMagnantWangYuanBound`,
  `PaperLib.SimpleGraph.MagnantWangYuanConjecture`: the Magnant–Wang–Yuan bound
  `max (n / (δ + 1)) (((Δ - δ) * n) / (Δ + δ))` and the corresponding open conjecture.
- `PaperLib.SimpleGraph.disjointCopiesGraph`: the disjoint union `mH` of `m` copies of a simple
  graph `H`.

## Main results

- `PaperLib.SimpleGraph.satisfiesMagnantMartinBound_iff_real`,
  `PaperLib.SimpleGraph.Iso.satisfiesMagnantMartinBound_iff`,
  `PaperLib.SimpleGraph.magnantMartinConjecture_iff_forall_fintype`: real-valued equivalence,
  isomorphism invariance, and universe-polymorphic lifting of the Magnant–Martin conjecture.
- `PaperLib.SimpleGraph.div_add_one_le_sub_div_add_iff`,
  `PaperLib.SimpleGraph.magnantWangYuanBound_eq_right_of_add_two_le`,
  `PaperLib.SimpleGraph.magnantWangYuanBound_eq_left_of_le_add_one`,
  `PaperLib.SimpleGraph.Iso.satisfiesMagnantWangYuanBound_iff`,
  `PaperLib.SimpleGraph.magnantWangYuanConjecture_iff_forall_fintype`,
  `PaperLib.SimpleGraph.magnantWangYuanConjecture_imp_magnantMartinConjecture`: branch thresholds,
  isomorphism invariance, universe lifting, and reduction from Magnant–Wang–Yuan to
  Magnant–Martin.
- `PaperLib.SimpleGraph.card_connectedComponent_induce_compl_le_pathPartitionNum_add_card`:
  vertex-cut component lower bound `c(G - S) ≤ pp(G) + |S|`.
- `PaperLib.SimpleGraph.satisfiesMagnantWangYuanBound_of_isEmpty`,
  `PaperLib.SimpleGraph.satisfiesMagnantWangYuanBound_of_minDegree_eq_zero`,
  `PaperLib.SimpleGraph.satisfiesMagnantMartinBound_bot`,
  `PaperLib.SimpleGraph.pathPartitionNum_top_eq_one`,
  `PaperLib.SimpleGraph.satisfiesMagnantMartinBound_top`: unconditional base regimes.
- `PaperLib.SimpleGraph.pathPartitionNum_disjointCopiesGraph`,
  `PaperLib.SimpleGraph.degree_disjointCopiesGraph`,
  `PaperLib.SimpleGraph.minDegree_disjointCopiesGraph`,
  `PaperLib.SimpleGraph.maxDegree_disjointCopiesGraph`,
  `PaperLib.SimpleGraph.isRegularOfDegree_disjointCopiesGraph`: path partition number and degree
  invariants of disjoint copies.
- `PaperLib.SimpleGraph.disjointCopies_complete_tightness`,
  `PaperLib.SimpleGraph.disjointCopies_completeBipartite_tightness`: exact tightness on `m K_{d+1}`
  and `m K_{δ,Δ}`.

## References

* U. Feige and E. Fuchs, "On the path partition number of 6-regular graphs", *J. Graph Theory*
  (2022), `doi:10.1002/jgt.22830`.
* B. Reed, "Paths, Stars and the Number Three", *Combin. Probab. Comput.* (1996),
  `doi:10.1017/s0963548300002042`.
* I. Ben-Arroyo Hartman, "Variations on the Gallai–Milgram theorem", *Discrete Math.* (1988),
  `doi:10.1016/0012-365x(88)90063-5`.
* J. A. Bondy and U. S. R. Murty, *Graph Theory*, Graduate Texts in Mathematics, Springer, London,
  2008, `doi:10.1007/978-1-84628-970-5`.
* B. Bollobás, *Modern Graph Theory*, Graduate Texts in Mathematics, Springer, New York, 1998,
  `doi:10.1007/978-1-4612-0619-4`.

## Tags

simple graph, path partition, Magnant–Martin conjecture, Magnant–Wang–Yuan conjecture,
vertex cut, disjoint union, tightness
-/

public section

namespace PaperLib.SimpleGraph

open _root_.SimpleGraph

universe u

/-! ### 1. Magnant–Martin Path Partition Conjecture -/

private lemma Iso.isRegularOfDegree_iff {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} [DecidableRel G₁.Adj] [DecidableRel G₂.Adj]
    (e : G₁ ≃g G₂) (d : ℕ) : G₁.IsRegularOfDegree d ↔ G₂.IsRegularOfDegree d :=
  ⟨fun h w ↦ by have hd := e.degree_eq (e.symm w); rw [e.apply_symm_apply] at hd
                exact hd.trans (h (e.symm w)),
    fun h v ↦ (e.degree_eq v).symm.trans (h (e v))⟩

/-- A finite graph `G` satisfies the Magnant–Martin bound for `d` if `d`-regularity implies
`(d + 1) * pathPartitionNum G ≤ Fintype.card V`. -/
@[expose] def SatisfiesMagnantMartinBound {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (d : ℕ) : Prop :=
  G.IsRegularOfDegree d → (d + 1) * pathPartitionNum G ≤ Fintype.card V

/-- Definitional expansion of `PaperLib.SimpleGraph.SatisfiesMagnantMartinBound`. -/
theorem satisfiesMagnantMartinBound_def {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (d : ℕ) : SatisfiesMagnantMartinBound G d =
      (G.IsRegularOfDegree d → (d + 1) * pathPartitionNum G ≤ Fintype.card V) := by rfl

/-- Simplification of `PaperLib.SimpleGraph.SatisfiesMagnantMartinBound`. -/
@[simp, grind =]
theorem satisfiesMagnantMartinBound_iff {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {d : ℕ} : SatisfiesMagnantMartinBound G d ↔
      (G.IsRegularOfDegree d → (d + 1) * pathPartitionNum G ≤ Fintype.card V) := Iff.rfl

/-- Real-valued form of `PaperLib.SimpleGraph.SatisfiesMagnantMartinBound`:
`pp(G) ≤ |V| / (d + 1)`. -/
theorem satisfiesMagnantMartinBound_iff_real {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (d : ℕ) : SatisfiesMagnantMartinBound G d ↔
      (G.IsRegularOfDegree d →
        (pathPartitionNum G : ℝ) ≤ (Fintype.card V : ℝ) / ((d : ℝ) + 1)) := by
  rw [satisfiesMagnantMartinBound_iff]
  refine forall_congr' fun _ ↦ ?_
  rw [le_div_iff₀ (by positivity), mul_comm, ← Nat.cast_le (α := ℝ)]; push_cast; rfl

/-- Graph isomorphisms preserve `PaperLib.SimpleGraph.SatisfiesMagnantMartinBound`. -/
theorem Iso.satisfiesMagnantMartinBound_iff {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} [DecidableRel G₁.Adj] [DecidableRel G₂.Adj]
    (e : G₁ ≃g G₂) (d : ℕ) :
    SatisfiesMagnantMartinBound G₁ d ↔ SatisfiesMagnantMartinBound G₂ d := by
  simp only [PaperLib.SimpleGraph.satisfiesMagnantMartinBound_iff, Iso.isRegularOfDegree_iff e d,
    Iso.pathPartitionNum_eq e, e.card_eq]

/-- **Magnant–Martin Conjecture (2009)**: every finite `d`-regular simple graph on `n` vertices
can be partitioned into at most `n / (d + 1)` vertex-disjoint paths. -/
@[expose] def MagnantMartinConjecture : Prop :=
  ∀ (n d : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj], SatisfiesMagnantMartinBound G d

/-- Definitional expansion of `PaperLib.SimpleGraph.MagnantMartinConjecture`. -/
theorem magnantMartinConjecture_def : MagnantMartinConjecture =
    (∀ (n d : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
      SatisfiesMagnantMartinBound G d) := by rfl

/-- Universe-polymorphic equivalence for `PaperLib.SimpleGraph.MagnantMartinConjecture`. -/
theorem magnantMartinConjecture_iff_forall_fintype : MagnantMartinConjecture ↔
    ∀ {V : Type u} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ),
      SatisfiesMagnantMartinBound G d := by
  refine ⟨fun h V _ G _ d ↦ ?_, fun h n d G _ ↦ ?_⟩
  · have : DecidableRel (G.overFin (rfl : Fintype.card V = Fintype.card V)).Adj :=
      Classical.decRel _
    exact (Iso.satisfiesMagnantMartinBound_iff (G.overFinIso rfl) d).mpr (h _ d _)
  · let G' := G.comap (Equiv.ulift : ULift.{u} (Fin n) ≃ Fin n)
    have : DecidableRel G'.Adj := Classical.decRel _
    exact (Iso.satisfiesMagnantMartinBound_iff
      (_root_.SimpleGraph.Iso.comap Equiv.ulift G) d).mp (h G' d)

/-! ### 2. Magnant–Wang–Yuan Bound and Conjecture -/

/-- The Magnant–Wang–Yuan path partition bound `max (n / (δ + 1)) (((Δ - δ) * n) / (Δ + δ))`
(with the second branch set to `0` when `Δ + δ = 0`). -/
noncomputable def magnantWangYuanBound (n δ Δ : ℕ) : ℝ :=
  max ((n : ℝ) / ((δ : ℝ) + 1))
    (if Δ + δ = 0 then 0 else (((Δ : ℝ) - (δ : ℝ)) * (n : ℝ)) / ((Δ : ℝ) + (δ : ℝ)))

/-- Definitional expansion of `PaperLib.SimpleGraph.magnantWangYuanBound`. -/
theorem magnantWangYuanBound_def (n δ Δ : ℕ) : magnantWangYuanBound n δ Δ =
    max ((n : ℝ) / ((δ : ℝ) + 1))
      (if Δ + δ = 0 then 0 else (((Δ : ℝ) - (δ : ℝ)) * (n : ℝ)) / ((Δ : ℝ) + (δ : ℝ))) := by rfl

/-- Positivity simplification removing the `Δ + δ = 0` guard in `magnantWangYuanBound`. -/
@[simp]
theorem magnantWangYuanBound_eq_max_of_pos (n : ℕ) {δ Δ : ℕ} (h : 0 < Δ + δ) :
    magnantWangYuanBound n δ Δ = max ((n : ℝ) / ((δ : ℝ) + 1))
      ((((Δ : ℝ) - (δ : ℝ)) * (n : ℝ)) / ((Δ : ℝ) + (δ : ℝ))) := by
  rw [magnantWangYuanBound_def]; split_ifs with h0 <;> first | omega | rfl

/-- Exact threshold between the two branches of `magnantWangYuanBound` for `1 ≤ δ`. -/
theorem div_add_one_le_sub_div_add_iff {δ Δ : ℕ} (hδ : 1 ≤ δ) :
    (1 : ℝ) / ((δ : ℝ) + 1) ≤ ((Δ : ℝ) - (δ : ℝ)) / ((Δ : ℝ) + (δ : ℝ)) ↔ δ + 2 ≤ Δ := by
  have hδr : (1 : ℝ) ≤ (δ : ℝ) := by exact_mod_cast hδ
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  refine ⟨fun hle ↦ ?_, fun hle ↦ ?_⟩
  · have hmul : (δ : ℝ) * ((δ : ℝ) + 2) ≤ (δ : ℝ) * (Δ : ℝ) := by nlinarith
    exact_mod_cast le_of_mul_le_mul_left hmul (by linarith)
  · have : (δ : ℝ) + 2 ≤ (Δ : ℝ) := by exact_mod_cast hle;
    nlinarith

/-- When `1 ≤ δ` and `δ + 2 ≤ Δ`, `magnantWangYuanBound` equals `((Δ - δ) * n) / (Δ + δ)`. -/
theorem magnantWangYuanBound_eq_right_of_add_two_le (n : ℕ) {δ Δ : ℕ} (hδ : 1 ≤ δ)
    (h : δ + 2 ≤ Δ) :
    magnantWangYuanBound n δ Δ = (((Δ : ℝ) - (δ : ℝ)) * (n : ℝ)) / ((Δ : ℝ) + (δ : ℝ)) := by
  rw [magnantWangYuanBound_eq_max_of_pos n (by omega)]; refine max_eq_right ?_
  simpa [one_div, inv_mul_eq_div, div_mul_eq_mul_div] using
    mul_le_mul_of_nonneg_right ((div_add_one_le_sub_div_add_iff hδ).mpr h) (Nat.cast_nonneg n)

/-- When `2 ≤ δ` and `2 * δ ≤ Δ`, `magnantWangYuanBound` equals `((Δ - δ) * n) / (Δ + δ)`. -/
theorem magnantWangYuanBound_eq_right_of_two_mul_le (n : ℕ) {δ Δ : ℕ} (hδ : 2 ≤ δ)
    (h : 2 * δ ≤ Δ) :
    magnantWangYuanBound n δ Δ = (((Δ : ℝ) - (δ : ℝ)) * (n : ℝ)) / ((Δ : ℝ) + (δ : ℝ)) :=
  magnantWangYuanBound_eq_right_of_add_two_le n (by omega) (by omega)

/-- When `δ = 0`, `PaperLib.SimpleGraph.magnantWangYuanBound n 0 Δ = n`. -/
theorem magnantWangYuanBound_zero_left (n Δ : ℕ) : magnantWangYuanBound n 0 Δ = (n : ℝ) := by
  rw [magnantWangYuanBound_def]; simp only [Nat.cast_zero, zero_add, div_one, add_zero, sub_zero]
  split_ifs with h0
  · exact max_eq_left (Nat.cast_nonneg n)
  · rw [mul_div_cancel_left₀ (n : ℝ) (Nat.cast_ne_zero.mpr h0), max_self]

/-- When `Δ ≤ δ + 1`, `PaperLib.SimpleGraph.magnantWangYuanBound` equals `n / (δ + 1)`. -/
theorem magnantWangYuanBound_eq_left_of_le_add_one (n : ℕ) {δ Δ : ℕ} (h : Δ ≤ δ + 1) :
    magnantWangYuanBound n δ Δ = (n : ℝ) / ((δ : ℝ) + 1) := by
  rcases Nat.eq_zero_or_pos δ with rfl | hδ
  · simpa using magnantWangYuanBound_zero_left n Δ
  · rw [magnantWangYuanBound_eq_max_of_pos n (by omega)]
    have hlt : ((Δ : ℝ) - (δ : ℝ)) / ((Δ : ℝ) + (δ : ℝ)) < (1 : ℝ) / ((δ : ℝ) + 1) := by
      rw [← not_le]; exact fun hle ↦ by have := (div_add_one_le_sub_div_add_iff hδ).mp hle; omega
    refine max_eq_left ?_
    simpa [one_div, inv_mul_eq_div, div_mul_eq_mul_div] using
      mul_le_mul_of_nonneg_right hlt.le (Nat.cast_nonneg n)

/-- A finite graph `G` satisfies the Magnant–Wang–Yuan bound if
`(pathPartitionNum G : ℝ) ≤ magnantWangYuanBound (Fintype.card V) G.minDegree G.maxDegree`. -/
@[expose] def SatisfiesMagnantWangYuanBound {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : Prop :=
  (pathPartitionNum G : ℝ) ≤ magnantWangYuanBound (Fintype.card V) G.minDegree G.maxDegree

/-- Definitional expansion of `PaperLib.SimpleGraph.SatisfiesMagnantWangYuanBound`. -/
theorem satisfiesMagnantWangYuanBound_def {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : SatisfiesMagnantWangYuanBound G =
      ((pathPartitionNum G : ℝ) ≤
        magnantWangYuanBound (Fintype.card V) G.minDegree G.maxDegree) := by rfl

/-- Simplification of `PaperLib.SimpleGraph.SatisfiesMagnantWangYuanBound`. -/
@[simp, grind =]
theorem satisfiesMagnantWangYuanBound_iff {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] : SatisfiesMagnantWangYuanBound G ↔
      (pathPartitionNum G : ℝ) ≤
        magnantWangYuanBound (Fintype.card V) G.minDegree G.maxDegree := Iff.rfl

/-- Graph isomorphisms preserve `PaperLib.SimpleGraph.SatisfiesMagnantWangYuanBound`. -/
theorem Iso.satisfiesMagnantWangYuanBound_iff {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} [DecidableRel G₁.Adj] [DecidableRel G₂.Adj]
    (e : G₁ ≃g G₂) : SatisfiesMagnantWangYuanBound G₁ ↔ SatisfiesMagnantWangYuanBound G₂ := by
  simp only [PaperLib.SimpleGraph.satisfiesMagnantWangYuanBound_iff, Iso.pathPartitionNum_eq e,
    e.card_eq, e.minDegree_eq, e.maxDegree_eq]

/-- **Magnant–Wang–Yuan Conjecture (2016)**: every finite simple graph `G` satisfies
`pp(G) ≤ magnantWangYuanBound |V| G.minDegree G.maxDegree`. -/
@[expose] def MagnantWangYuanConjecture : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj], SatisfiesMagnantWangYuanBound G

/-- Definitional expansion of `PaperLib.SimpleGraph.MagnantWangYuanConjecture`. -/
theorem magnantWangYuanConjecture_def : MagnantWangYuanConjecture =
    (∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
      SatisfiesMagnantWangYuanBound G) := by rfl

/-- Universe-polymorphic equivalence for `PaperLib.SimpleGraph.MagnantWangYuanConjecture`. -/
theorem magnantWangYuanConjecture_iff_forall_fintype : MagnantWangYuanConjecture ↔
    ∀ {V : Type u} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
      SatisfiesMagnantWangYuanBound G := by
  refine ⟨fun h V _ G _ ↦ ?_, fun h n G _ ↦ ?_⟩
  · have : DecidableRel (G.overFin (rfl : Fintype.card V = Fintype.card V)).Adj :=
      Classical.decRel _
    exact (Iso.satisfiesMagnantWangYuanBound_iff (G.overFinIso rfl)).mpr (h _ _)
  · let G' := G.comap (Equiv.ulift : ULift.{u} (Fin n) ≃ Fin n)
    have : DecidableRel G'.Adj := Classical.decRel _
    exact (Iso.satisfiesMagnantWangYuanBound_iff
      (_root_.SimpleGraph.Iso.comap Equiv.ulift G)).mp (h G')

/-- Every `d`-regular graph satisfying the Magnant–Wang–Yuan bound satisfies the
Magnant–Martin bound for `d`. -/
theorem SatisfiesMagnantWangYuanBound.satisfiesMagnantMartinBound {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ}
    (hMWY : SatisfiesMagnantWangYuanBound G) : SatisfiesMagnantMartinBound G d := by
  rw [satisfiesMagnantMartinBound_iff_real]; intro hreg
  by_cases hV : IsEmpty V
  · simp [pathPartitionNum_of_isEmpty, Fintype.card_eq_zero]
  · rw [not_isEmpty_iff] at hV
    simpa [satisfiesMagnantWangYuanBound_iff, hreg.minDegree_eq, hreg.maxDegree_eq,
      magnantWangYuanBound_eq_left_of_le_add_one _ (Nat.le_succ d)] using hMWY

/-- The Magnant–Wang–Yuan conjecture implies the Magnant–Martin conjecture. -/
theorem magnantWangYuanConjecture_imp_magnantMartinConjecture
    (h : MagnantWangYuanConjecture) : MagnantMartinConjecture :=
  fun n _ G _ ↦ (h n G).satisfiesMagnantMartinBound

/-! ### 3. Vertex-Cut Component Lower Bound -/

private lemma card_comps_meet_path_le {V : Type*} [Fintype V] {G : SimpleGraph V}
    (S : Finset V) {H : G.Subgraph} (hH : IsPathSubgraph G H)
    [Fintype (G.induce (Sᶜ : Set V)).ConnectedComponent]
    [DecidablePred fun c : (G.induce (Sᶜ : Set V)).ConnectedComponent ↦
      ∃ x : (Sᶜ : Set V), x ∈ c.supp ∧ x.1 ∈ H.verts]
    [DecidablePred fun v : V ↦ v ∈ S ∧ v ∈ H.verts] :
    (Finset.univ.filter fun c : (G.induce (Sᶜ : Set V)).ConnectedComponent ↦
      ∃ x : (Sᶜ : Set V), x ∈ c.supp ∧ x.1 ∈ H.verts).card ≤
        1 + (Finset.univ.filter fun v : V ↦ v ∈ S ∧ v ∈ H.verts).card := by
  classical
  let G' := G.induce (Sᶜ : Set V)
  let C_H := Finset.univ.filter fun c : G'.ConnectedComponent ↦
    ∃ x : (Sᶜ : Set V), x ∈ c.supp ∧ x.1 ∈ H.verts
  obtain ⟨n, ⟨e⟩⟩ := hH
  let v : Fin (n + 1) → V := fun i ↦ (e.symm i).1
  let S_idx : Finset (Fin (n + 1)) := Finset.univ.filter fun i ↦ v i ∈ S
  have hS_idx_card : S_idx.card = (Finset.univ.filter fun w : V ↦ w ∈ S ∧ w ∈ H.verts).card :=
    Finset.card_bij (fun i _ ↦ v i)
      (fun i hi ↦ Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2, (e.symm i).2⟩)
      (fun _ _ _ _ h ↦ e.symm.injective (Subtype.ext h))
      (fun w hw ↦ ⟨e ⟨w, (Finset.mem_filter.mp hw).2.2⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          simpa [v, e.symm_apply_apply] using (Finset.mem_filter.mp hw).2.1⟩,
        by simp [v, e.symm_apply_apply]⟩)
  let T_of (c : C_H) : Finset (Fin (n + 1)) :=
    Finset.univ.filter fun i ↦ ∃ hi : v i ∈ (Sᶜ : Set V), G'.connectedComponentMk ⟨v i, hi⟩ = c.1
  have hT_ne : ∀ c : C_H, (T_of c).Nonempty := by
    rintro ⟨c, hc⟩; obtain ⟨⟨w, hwS⟩, hwc, hwH⟩ := (Finset.mem_filter.mp hc).2
    have hveq : v (e ⟨w, hwH⟩) = w := congrArg Subtype.val (e.symm_apply_apply _)
    refine ⟨e ⟨w, hwH⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (by rw [hveq]; exact hwS), ?_⟩⟩
    rw [ConnectedComponent.mem_supp_iff] at hwc; convert hwc using 2; exact Subtype.ext hveq
  let idxMin (c : C_H) : Fin (n + 1) := (T_of c).min' (hT_ne c)
  have hidx_mem : ∀ c : C_H, idxMin c ∈ T_of c := fun c ↦ Finset.min'_mem _ (hT_ne c)
  have hpred_mem : ∀ (c : C_H) (_ : 0 < (idxMin c).val),
      (⟨(idxMin c).val - 1, by omega⟩ : Fin (n + 1)) ∈ S_idx := fun c hpos ↦ by
    let j : Fin (n + 1) := ⟨(idxMin c).val - 1, by omega⟩
    simp only [S_idx, Finset.mem_filter, Finset.mem_univ, true_and]; by_contra hj_notS
    obtain ⟨hi_compl, hi_eq⟩ := (Finset.mem_filter.mp (hidx_mem c)).2
    have hadj : G'.Adj ⟨v j, hj_notS⟩ ⟨v (idxMin c), hi_compl⟩ :=
      H.adj_sub (e.symm.map_adj_iff.mpr (pathGraph_adj.mpr (Or.inl (by dsimp [j]; omega))))
    have hj_le : idxMin c ≤ j := Finset.min'_le _ j (Finset.mem_filter.mpr ⟨Finset.mem_univ j,
      hj_notS, (ConnectedComponent.connectedComponentMk_eq_of_adj hadj).trans hi_eq⟩)
    change (idxMin c).val ≤ j.val at hj_le; dsimp [j] at hj_le; omega
  let f : C_H → Option S_idx := fun c ↦ if hpos : 0 < (idxMin c).val then
    some ⟨⟨(idxMin c).val - 1, by omega⟩, hpred_mem c hpos⟩ else none
  have hf_inj : Function.Injective f := fun c₁ c₂ heq ↦ by
    have hidx_eq : idxMin c₁ = idxMin c₂ := by
      dsimp [f] at heq
      by_cases h1 : 0 < (idxMin c₁).val <;> by_cases h2 : 0 < (idxMin c₂).val <;>
        simp [h1, h2, Fin.ext_iff] at heq
      all_goals exact Fin.ext (by omega)
    obtain ⟨_, h1_eq⟩ := (Finset.mem_filter.mp (hidx_mem c₁)).2
    obtain ⟨_, h2_eq⟩ := (Finset.mem_filter.mp (hidx_mem c₂)).2
    exact Subtype.ext (by rw [← h1_eq, ← h2_eq]; congr 1; exact Subtype.ext (congrArg v hidx_eq))
  calc C_H.card = Fintype.card C_H := (Fintype.card_coe C_H).symm
    _ ≤ Fintype.card (Option S_idx) := Fintype.card_le_of_injective f hf_inj
    _ = 1 + S_idx.card := by simp [Fintype.card_option, add_comm]
    _ = 1 + (Finset.univ.filter fun w : V ↦ w ∈ S ∧ w ∈ H.verts).card := by rw [hS_idx_card]

/-- For every vertex subset `S : Finset V` of a finite simple graph `G`, the number of connected
components of `G - S` is at most `pathPartitionNum G + S.card`. -/
theorem card_connectedComponent_induce_compl_le_pathPartitionNum_add_card {V : Type*}
    [Finite V] (G : SimpleGraph V) (S : Finset V) :
    Nat.card (G.induce (Sᶜ : Set V)).ConnectedComponent ≤ pathPartitionNum G + S.card := by
  classical
  have : Fintype V := Fintype.ofFinite V
  let G' := G.induce (Sᶜ : Set V)
  have : Fintype G'.ConnectedComponent := Fintype.ofFinite _
  rw [Nat.card_eq_fintype_card]
  obtain ⟨P, hP, hcard⟩ := exists_isSubgraphPartition_card_eq (exists_isPathPartition G)
  let comps (H : G.Subgraph) : Finset G'.ConnectedComponent :=
    Finset.univ.filter fun c : G'.ConnectedComponent ↦
      ∃ x : (Sᶜ : Set V), x ∈ c.supp ∧ x.1 ∈ H.verts
  let S_part (H : G.Subgraph) : Finset V := Finset.univ.filter fun v : V ↦ v ∈ S ∧ v ∈ H.verts
  have hcov : (Finset.univ : Finset G'.ConnectedComponent) ⊆ P.biUnion comps := fun c _ ↦ by
    obtain ⟨x, hx⟩ := c.nonempty_supp; obtain ⟨H, hHP, hxH⟩ := hP.1.1 x.1
    exact Finset.mem_biUnion.mpr ⟨H, hHP, Finset.mem_filter.mpr ⟨Finset.mem_univ c, x, hx, hxH⟩⟩
  have hdisj : (P : Set G.Subgraph).PairwiseDisjoint S_part := fun H₁ hH₁ H₂ hH₂ hne ↦
    Finset.disjoint_left.mpr fun v hv₁ hv₂ ↦ Set.disjoint_left.mp (hP.2 hH₁ hH₂ hne)
      (Finset.mem_filter.mp hv₁).2.2 (Finset.mem_filter.mp hv₂).2.2
  have hS_sum : ∑ H ∈ P, (S_part H).card ≤ S.card := by
    rw [← Finset.card_biUnion hdisj]
    exact Finset.card_le_card fun v hv ↦
      let ⟨_, _, hvH⟩ := Finset.mem_biUnion.mp hv; (Finset.mem_filter.mp hvH).2.1
  calc Fintype.card G'.ConnectedComponent = (Finset.univ : Finset G'.ConnectedComponent).card :=
        (Finset.card_univ).symm
    _ ≤ (P.biUnion comps).card := Finset.card_le_card hcov
    _ ≤ ∑ H ∈ P, (comps H).card := Finset.card_biUnion_le
    _ ≤ ∑ H ∈ P, (1 + (S_part H).card) :=
        Finset.sum_le_sum fun H hHP ↦ card_comps_meet_path_le S (hP.1.2 H hHP)
    _ = P.card + ∑ H ∈ P, (S_part H).card := by simp [Finset.sum_add_distrib]
    _ ≤ pathPartitionNum G + S.card := by
        rw [pathPartitionNum_def, hcard]; exact Nat.add_le_add_left hS_sum _

/-! ### 4. Unconditional Regimes -/

/-- Every empty graph satisfies the Magnant–Wang–Yuan bound. -/
theorem satisfiesMagnantWangYuanBound_of_isEmpty {V : Type*} [Fintype V] [IsEmpty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] : SatisfiesMagnantWangYuanBound G := by
  rw [satisfiesMagnantWangYuanBound_iff, pathPartitionNum_of_isEmpty, Fintype.card_eq_zero,
    minDegree_of_subsingleton, maxDegree_of_subsingleton, magnantWangYuanBound_zero_left]

/-- Every finite graph with minimum degree `0` satisfies the Magnant–Wang–Yuan bound. -/
theorem satisfiesMagnantWangYuanBound_of_minDegree_eq_zero {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (h : G.minDegree = 0) :
    SatisfiesMagnantWangYuanBound G := by
  rw [satisfiesMagnantWangYuanBound_iff, h, magnantWangYuanBound_zero_left]
  exact_mod_cast (pathPartitionNum_le_natCard G).trans_eq Nat.card_eq_fintype_card

/-- Every edgeless graph `⊥` satisfies the Magnant–Martin bound for every degree `d`. -/
theorem satisfiesMagnantMartinBound_bot {V : Type*} [Fintype V] (d : ℕ) :
    SatisfiesMagnantMartinBound (⊥ : SimpleGraph V) d := by
  rw [satisfiesMagnantMartinBound_iff]; intro hreg
  by_cases hV : IsEmpty V
  · simp [pathPartitionNum_of_isEmpty, Fintype.card_eq_zero]
  · obtain ⟨v₀⟩ := not_isEmpty_iff.mp hV
    have hd : d = 0 := (hreg v₀).symm.trans (bot_degree v₀)
    subst hd; rw [zero_add, one_mul]
    exact (pathPartitionNum_le_natCard _).trans_eq Nat.card_eq_fintype_card

/-- Every nonempty finite complete graph has `pathPartitionNum = 1`. -/
theorem pathPartitionNum_top_eq_one {V : Type*} [Finite V] [Nonempty V] :
    pathPartitionNum (⊤ : SimpleGraph V) = 1 := by
  have : Fintype V := Fintype.ofFinite V
  let n := Fintype.card V
  have hle : pathPartitionNum (⊤ : SimpleGraph (Fin n)) ≤ 1 :=
    (pathPartitionNum_le_of_le (le_top : pathGraph n ≤ ⊤)).trans_eq
      (pathPartitionNum_pathGraph Fintype.card_pos)
  rw [Iso.pathPartitionNum_eq (_root_.SimpleGraph.Iso.completeGraph (Fintype.equivFin V))]
  exact le_antisymm hle (one_le_pathPartitionNum _)

/-- Every finite complete graph `⊤` satisfies the Magnant–Martin bound for every degree `d`. -/
theorem satisfiesMagnantMartinBound_top {V : Type*} [Fintype V] [DecidableEq V] (d : ℕ) :
    SatisfiesMagnantMartinBound (⊤ : SimpleGraph V) d := by
  rw [satisfiesMagnantMartinBound_iff]; intro hreg
  by_cases hV : IsEmpty V
  · simp [pathPartitionNum_of_isEmpty, Fintype.card_eq_zero]
  · obtain ⟨v₀⟩ := not_isEmpty_iff.mp hV; have : Nonempty V := ⟨v₀⟩
    have hd : d = Fintype.card V - 1 := (hreg v₀).symm.trans (complete_graph_degree v₀)
    rw [pathPartitionNum_top_eq_one, mul_one, hd, Nat.sub_add_cancel Fintype.card_pos]

/-! ### 5. Disjoint Copies and Exact Tightness Families -/

/-- The disjoint union of `m` copies of `H : SimpleGraph W` on `Fin m × W`. -/
@[expose] def disjointCopiesGraph (m : ℕ) {W : Type*} (H : SimpleGraph W) :
    SimpleGraph (Fin m × W) where
  Adj u v := u.1 = v.1 ∧ H.Adj u.2 v.2
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h ↦ H.loopless.irrefl _ h.2⟩

/-- Definitional expansion of adjacency in `PaperLib.SimpleGraph.disjointCopiesGraph`. -/
theorem disjointCopiesGraph_def (m : ℕ) {W : Type*} (H : SimpleGraph W) :
    (disjointCopiesGraph m H).Adj = fun u v ↦ u.1 = v.1 ∧ H.Adj u.2 v.2 := by rfl

/-- Adjacency characterization in `PaperLib.SimpleGraph.disjointCopiesGraph`. -/
@[simp, grind =]
theorem disjointCopiesGraph_adj {m : ℕ} {W : Type*} {H : SimpleGraph W} {u v : Fin m × W} :
    (disjointCopiesGraph m H).Adj u v ↔ u.1 = v.1 ∧ H.Adj u.2 v.2 := Iff.rfl

/-- Decidability of adjacency in `PaperLib.SimpleGraph.disjointCopiesGraph`. -/
instance instDecidableRelDisjointCopiesGraphAdj (m : ℕ) {W : Type*} (H : SimpleGraph W)
    [DecidableRel H.Adj] : DecidableRel (disjointCopiesGraph m H).Adj :=
  fun u v ↦ inferInstanceAs (Decidable (u.1 = v.1 ∧ H.Adj u.2 v.2))

private def sliceIso {m : ℕ} {W : Type*} (H : SimpleGraph W) (i : Fin m) :
    (disjointCopiesGraph m H).induce {u : Fin m × W | u.1 = i} ≃g H where
  toFun u := u.1.2
  invFun w := ⟨(i, w), rfl⟩
  left_inv := by rintro ⟨⟨j, w⟩, hj⟩; change j = i at hj; subst hj; rfl
  right_inv _ := rfl
  map_rel_iff' := by
    rintro ⟨⟨j₁, w₁⟩, hj₁⟩ ⟨⟨j₂, w₂⟩, hj₂⟩
    change j₁ = i at hj₁; change j₂ = i at hj₂; subst hj₁ hj₂; simp

private lemma fst_eq_of_walk_disjointCopies {m : ℕ} {W : Type*} {H : SimpleGraph W}
    {a b : Fin m × W} (w : (disjointCopiesGraph m H).Walk a b) : a.1 = b.1 := by
  induction w with | nil => rfl | cons hadj _ ih => exact hadj.1.trans ih

private def projSliceSubgraph {m : ℕ} {W : Type*} {H : SimpleGraph W} (i : Fin m)
    (K : (disjointCopiesGraph m H).Subgraph) : H.Subgraph where
  verts := {w : W | (i, w) ∈ K.verts}
  Adj w₁ w₂ := K.Adj (i, w₁) (i, w₂)
  adj_sub hadj := (K.adj_sub hadj).2
  edge_vert hadj := K.edge_vert hadj
  symm := ⟨fun _ _ hadj ↦ K.adj_symm hadj⟩

private noncomputable def projSliceSubgraphIso {m : ℕ} {W : Type*} {H : SimpleGraph W}
    (i : Fin m) (K : (disjointCopiesGraph m H).Subgraph) (hK : ∀ u ∈ K.verts, u.1 = i) :
    (projSliceSubgraph i K).coe ≃g K.coe where
  toFun w := ⟨(i, w.1), w.2⟩
  invFun u := ⟨u.1.2, by
    have hi : u.1.1 = i := hK u.1 u.2; change (i, u.1.2) ∈ K.verts; rw [← hi]; exact u.2⟩
  left_inv _ := rfl
  right_inv u := Subtype.ext (Prod.ext (hK u.1 u.2).symm rfl)
  map_rel_iff' := Iff.rfl

/-- The path partition number of `m` disjoint copies of `H` is `m * pathPartitionNum H`. -/
theorem pathPartitionNum_disjointCopiesGraph (m : ℕ) {W : Type*} [Finite W]
    (H : SimpleGraph W) :
    pathPartitionNum (disjointCopiesGraph m H) = m * pathPartitionNum H := by
  classical
  let G := disjointCopiesGraph m H
  let X : Fin m → Set (Fin m × W) := fun i ↦ {u : Fin m × W | u.1 = i}
  have hcov : (⋃ i ∈ (Finset.univ : Finset (Fin m)), X i) = Set.univ := by ext ⟨i, w⟩; simp [X]
  have hdisj : ((Finset.univ : Finset (Fin m)) : Set (Fin m)).PairwiseDisjoint X :=
    fun i _ j _ hij ↦ Set.disjoint_left.mpr fun ⟨k, _⟩ hki hkj ↦ hij <|
      (show k = i from hki).symm.trans (show k = j from hkj)
  have hup : pathPartitionNum G ≤ m * pathPartitionNum H :=
    calc pathPartitionNum G ≤ ∑ i : Fin m, pathPartitionNum (G.induce (X i)) :=
          pathPartitionNum_le_sum_induce G Finset.univ X hcov hdisj
      _ = ∑ _i : Fin m, pathPartitionNum H :=
          Finset.sum_congr rfl fun i _ ↦ Iso.pathPartitionNum_eq (sliceIso H i)
      _ = m * pathPartitionNum H := by simp
  have hlow : m * pathPartitionNum H ≤ pathPartitionNum G := by
    obtain ⟨P, hP, hcard⟩ := exists_isSubgraphPartition_card_eq (exists_isPathPartition G)
    let P_slice (i : Fin m) : Finset G.Subgraph := P.filter fun K ↦ ∀ u ∈ K.verts, u.1 = i
    have hK_slice : ∀ K ∈ P, ∃! i : Fin m, K ∈ P_slice i := fun K hKP ↦ by
      obtain ⟨k, ⟨e⟩⟩ := hP.1.2 K hKP; let u₀ : K.verts := e.symm 0
      refine ⟨u₀.1.1, Finset.mem_filter.mpr ⟨hKP, fun u hu ↦ ?_⟩,
        fun j hj ↦ ((Finset.mem_filter.mp hj).2 u₀.1 u₀.2).symm⟩
      obtain ⟨q⟩ := (connected_pathGraph_add_one k).preconnected (e ⟨u, hu⟩) 0
      exact fst_eq_of_walk_disjointCopies
        (((q.map e.symm.toHom).copy (e.symm_apply_apply ⟨u, hu⟩) rfl).map K.hom)
    have hsum_P : ∑ i : Fin m, (P_slice i).card = P.card := by
      have hdisjP : ((Finset.univ : Finset (Fin m)) : Set (Fin m)).PairwiseDisjoint P_slice :=
        fun i _ j _ hij ↦ Finset.disjoint_left.mpr fun K hKi hKj ↦ hij <| by
          obtain ⟨_, _, huniq⟩ := hK_slice K (Finset.mem_filter.mp hKi).1
          exact (huniq i hKi).trans (huniq j hKj).symm
      rw [← Finset.card_biUnion hdisjP]; congr 1; ext K
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and]
      exact ⟨fun ⟨_, hi⟩ ↦ (Finset.mem_filter.mp hi).1,
        fun hKP ↦ let ⟨i, hi, _⟩ := hK_slice K hKP; ⟨i, hi⟩⟩
    have hslice_le : ∀ i : Fin m, pathPartitionNum H ≤ (P_slice i).card := fun i ↦ by
      let Q : Finset H.Subgraph := (P_slice i).image (projSliceSubgraph i)
      have hQ : IsPathSubgraphPartition H Q := by
        refine ⟨⟨fun w ↦ ?_, fun L hL ↦ ?_⟩, fun L₁ hL₁ L₂ hL₂ hne ↦ ?_⟩
        · obtain ⟨K, hKP, hwK⟩ := hP.1.1 (i, w)
          refine ⟨projSliceSubgraph i K, Finset.mem_image_of_mem _ (Finset.mem_filter.mpr
            ⟨hKP, fun u hu ↦ ?_⟩), hwK⟩
          obtain ⟨_, hj, _⟩ := hK_slice K hKP
          exact ((Finset.mem_filter.mp hj).2 u hu).trans
            ((Finset.mem_filter.mp hj).2 (i, w) hwK).symm
        · obtain ⟨K, hKi, rfl⟩ := Finset.mem_image.mp hL
          obtain ⟨hKP, hKu⟩ := Finset.mem_filter.mp hKi; obtain ⟨k, ⟨e⟩⟩ := hP.1.2 K hKP
          exact ⟨k, ⟨(projSliceSubgraphIso i K hKu).trans e⟩⟩
        · obtain ⟨K₁, hK₁, rfl⟩ := Finset.mem_image.mp hL₁
          obtain ⟨K₂, hK₂, rfl⟩ := Finset.mem_image.mp hL₂
          exact Set.disjoint_left.mpr fun w hw₁ hw₂ ↦ Set.disjoint_left.mp
            (hP.2 (Finset.mem_filter.mp hK₁).1 (Finset.mem_filter.mp hK₂).1
              fun h ↦ hne (h ▸ rfl)) hw₁ hw₂
      exact (pathPartitionNum_le_of_isPathPartition hQ).trans Finset.card_image_le
    calc m * pathPartitionNum H = ∑ _i : Fin m, pathPartitionNum H := by simp
      _ ≤ ∑ i : Fin m, (P_slice i).card := Finset.sum_le_sum fun i _ ↦ hslice_le i
      _ = P.card := hsum_P
      _ = pathPartitionNum G := by rw [pathPartitionNum_def, hcard]
  exact le_antisymm hup hlow

/-- Vertex degrees in `PaperLib.SimpleGraph.disjointCopiesGraph` coincide with vertex degrees in
`H`. -/
theorem degree_disjointCopiesGraph {m : ℕ} {W : Type*} [Fintype W] (H : SimpleGraph W)
    [DecidableRel H.Adj] (i : Fin m) (w : W) :
    (disjointCopiesGraph m H).degree (i, w) = H.degree w := by
  classical
  have hnf : (disjointCopiesGraph m H).neighborFinset (i, w) =
      (H.neighborFinset w).map ⟨Prod.mk i, Prod.mk_right_injective i⟩ := by
    ext ⟨j, u⟩; simp [and_comm, eq_comm]
  rw [← card_neighborFinset_eq_degree, ← H.card_neighborFinset_eq_degree, hnf, Finset.card_map]

/-- For `1 ≤ m`, the minimum degree of `disjointCopiesGraph m H` equals `H.minDegree`. -/
theorem minDegree_disjointCopiesGraph {m : ℕ} (hm : 1 ≤ m) {W : Type*} [Fintype W]
    (H : SimpleGraph W) [DecidableRel H.Adj] :
    (disjointCopiesGraph m H).minDegree = H.minDegree := by
  by_cases hW : IsEmpty W
  · simp
  · rw [not_isEmpty_iff] at hW; have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
    exact le_antisymm (H.le_minDegree_of_forall_le_degree _ fun w ↦
      degree_disjointCopiesGraph H ⟨0, hm⟩ w ▸
        (disjointCopiesGraph m H).minDegree_le_degree (⟨0, hm⟩, w))
      ((disjointCopiesGraph m H).le_minDegree_of_forall_le_degree _
        fun ⟨i, w⟩ ↦ (degree_disjointCopiesGraph H i w).symm ▸ H.minDegree_le_degree w)

/-- For `1 ≤ m`, the maximum degree of `disjointCopiesGraph m H` equals `H.maxDegree`. -/
theorem maxDegree_disjointCopiesGraph {m : ℕ} (hm : 1 ≤ m) {W : Type*} [Fintype W]
    (H : SimpleGraph W) [DecidableRel H.Adj] :
    (disjointCopiesGraph m H).maxDegree = H.maxDegree := by
  by_cases hW : IsEmpty W
  · simp
  · rw [not_isEmpty_iff] at hW; have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
    refine le_antisymm ((disjointCopiesGraph m H).maxDegree_le_of_forall_degree_le _
      fun ⟨i, w⟩ ↦ (degree_disjointCopiesGraph H i w).symm ▸ H.degree_le_maxDegree w) ?_
    obtain ⟨w, hw⟩ := H.exists_maximal_degree_vertex
    rw [hw, ← degree_disjointCopiesGraph H ⟨0, hm⟩ w]
    exact (disjointCopiesGraph m H).degree_le_maxDegree (⟨0, hm⟩, w)

/-- For `1 ≤ m`, `disjointCopiesGraph m H` is `d`-regular iff `H` is `d`-regular. -/
theorem isRegularOfDegree_disjointCopiesGraph {m : ℕ} (hm : 1 ≤ m) {W : Type*} [Fintype W]
    (H : SimpleGraph W) [DecidableRel H.Adj] (d : ℕ) :
    (disjointCopiesGraph m H).IsRegularOfDegree d ↔ H.IsRegularOfDegree d :=
  ⟨fun h w ↦ (degree_disjointCopiesGraph H ⟨0, hm⟩ w).symm.trans (h (⟨0, hm⟩, w)),
    fun h ⟨i, w⟩ ↦ (degree_disjointCopiesGraph H i w).trans (h w)⟩

/-- Exact tightness for the Magnant–Martin and Magnant–Wang–Yuan conjectures on `m` disjoint
copies of `K_{d+1}` (`1 ≤ m`). -/
theorem disjointCopies_complete_tightness (m d : ℕ) (hm : 1 ≤ m) :
    (disjointCopiesGraph m (⊤ : SimpleGraph (Fin (d + 1)))).IsRegularOfDegree d ∧
      pathPartitionNum (disjointCopiesGraph m (⊤ : SimpleGraph (Fin (d + 1)))) = m ∧
      (pathPartitionNum (disjointCopiesGraph m (⊤ : SimpleGraph (Fin (d + 1)))) : ℝ) =
        (Fintype.card (Fin m × Fin (d + 1)) : ℝ) / ((d : ℝ) + 1) ∧
      (pathPartitionNum (disjointCopiesGraph m (⊤ : SimpleGraph (Fin (d + 1)))) : ℝ) =
        magnantWangYuanBound (Fintype.card (Fin m × Fin (d + 1)))
          (disjointCopiesGraph m (⊤ : SimpleGraph (Fin (d + 1)))).minDegree
          (disjointCopiesGraph m (⊤ : SimpleGraph (Fin (d + 1)))).maxDegree ∧
      SatisfiesMagnantMartinBound (disjointCopiesGraph m (⊤ : SimpleGraph (Fin (d + 1)))) d ∧
      SatisfiesMagnantWangYuanBound
        (disjointCopiesGraph m (⊤ : SimpleGraph (Fin (d + 1)))) := by
  let G := disjointCopiesGraph m (⊤ : SimpleGraph (Fin (d + 1)))
  have hK_reg : (⊤ : SimpleGraph (Fin (d + 1))).IsRegularOfDegree d := by
    simpa [Fintype.card_fin] using (IsRegularOfDegree.top (V := Fin (d + 1)))
  have hG_reg : G.IsRegularOfDegree d := (isRegularOfDegree_disjointCopiesGraph hm _ d).mpr hK_reg
  have hG_pp : pathPartitionNum G = m := by
    change pathPartitionNum (disjointCopiesGraph m (⊤ : SimpleGraph (Fin (d + 1)))) = m
    rw [pathPartitionNum_disjointCopiesGraph, pathPartitionNum_top_eq_one, mul_one]
  have hreal_mm : (pathPartitionNum G : ℝ) =
      (Fintype.card (Fin m × Fin (d + 1)) : ℝ) / ((d : ℝ) + 1) := by
    rw [hG_pp, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
    push_cast; exact (mul_div_cancel_right₀ (m : ℝ) (by positivity)).symm
  have : Nonempty (Fin m × Fin (d + 1)) := ⟨(⟨0, hm⟩, 0)⟩
  have hreal_mwy : (pathPartitionNum G : ℝ) =
      magnantWangYuanBound (Fintype.card (Fin m × Fin (d + 1))) G.minDegree G.maxDegree := by
    rw [hG_reg.minDegree_eq, hG_reg.maxDegree_eq,
      magnantWangYuanBound_eq_left_of_le_add_one _ (Nat.le_succ d)]
    exact hreal_mm
  exact ⟨hG_reg, hG_pp, hreal_mm, hreal_mwy,
    (satisfiesMagnantMartinBound_iff_real G d).mpr fun _ ↦ hreal_mm.le, hreal_mwy.le⟩

private lemma pathPartitionNum_completeBipartiteGraph_le {δ Δ : ℕ} (hδΔ : δ < Δ) :
    pathPartitionNum (completeBipartiteGraph (Fin δ) (Fin Δ)) ≤ Δ - δ := by
  classical
  let K := completeBipartiteGraph (Fin δ) (Fin Δ)
  let f : Fin (2 * δ + 1) → Fin δ ⊕ Fin Δ := fun t ↦
    if ht : t.val % 2 = 0 then .inr ⟨t.val / 2, by omega⟩ else .inl ⟨t.val / 2, by omega⟩
  have hf_inj : Function.Injective f := fun a b hab ↦ by
    dsimp [f] at hab; split_ifs at hab with ha hb
    · have := Fin.mk.inj (Sum.inr.inj hab); exact Fin.ext (by omega)
    · have := Fin.mk.inj (Sum.inl.inj hab); exact Fin.ext (by omega)
  let fHom : pathGraph (2 * δ + 1) →g K :=
    { toFun := f
      map_rel' := fun {a b} hab ↦ by
        rw [pathGraph_adj] at hab; dsimp [f]; split_ifs <;> simp [K] <;> omega }
  let H₀ : K.Subgraph := (⊤ : (pathGraph (2 * δ + 1)).Subgraph).map fHom
  have hH₀_path : IsPathSubgraph K H₀ :=
    ⟨2 * δ, ⟨(subgraphMapIsoOfInjective fHom hf_inj ⊤).symm.trans Subgraph.topIso⟩⟩
  have hcoe : ∀ t, fHom t = f t := fun _ ↦ rfl
  have hH₀_inl : ∀ a : Fin δ, (.inl a : Fin δ ⊕ Fin Δ) ∈ H₀.verts := fun a ↦ by
    simp only [H₀, Subgraph.map_verts, Subgraph.verts_top, Set.image_univ, Set.mem_range, hcoe]
    refine ⟨⟨2 * a.val + 1, by omega⟩, ?_⟩
    dsimp [f]; split_ifs <;> first | omega | exact congrArg Sum.inl (Fin.ext (by dsimp; omega))
  have hH₀_inr : ∀ b : Fin Δ, b.val ≤ δ → (.inr b : Fin δ ⊕ Fin Δ) ∈ H₀.verts := fun b hb ↦ by
    simp only [H₀, Subgraph.map_verts, Subgraph.verts_top, Set.image_univ, Set.mem_range, hcoe]
    refine ⟨⟨2 * b.val, by omega⟩, ?_⟩
    dsimp [f]; split_ifs <;> first | exact congrArg Sum.inr (Fin.ext (by dsimp; omega)) | omega
  let rest : Finset (Fin Δ) := Finset.univ.filter fun b : Fin Δ ↦ δ + 1 ≤ b.val
  let P : Finset K.Subgraph := insert H₀ (rest.image fun b ↦ K.singletonSubgraph (.inr b))
  have hdisj_sing : ∀ {b : Fin Δ}, b ∈ rest →
      Disjoint H₀.verts (K.singletonSubgraph (.inr b)).verts := fun {b} hb ↦ by
    have hb_ge : δ + 1 ≤ b.val := (Finset.mem_filter.mp hb).2
    refine Set.disjoint_left.mpr fun w hw₁ hw₂ ↦ ?_
    rw [singletonSubgraph_verts, Set.mem_singleton_iff] at hw₂; subst hw₂
    simp only [H₀, Subgraph.map_verts, Subgraph.verts_top, Set.image_univ, Set.mem_range,
      hcoe] at hw₁
    obtain ⟨t, ht⟩ := hw₁; dsimp [f] at ht; split_ifs at ht with h0
    have := congrArg Fin.val (Sum.inr.inj ht); dsimp at this; omega
  have hP : IsPathSubgraphPartition K P := by
    refine ⟨⟨fun v ↦ ?_, fun H hH ↦ ?_⟩, fun H₁ hH₁ H₂ hH₂ hne ↦ ?_⟩
    · rcases v with a | b
      · exact ⟨H₀, Finset.mem_insert_self _ _, hH₀_inl a⟩
      · by_cases hb : b.val ≤ δ
        · exact ⟨H₀, Finset.mem_insert_self _ _, hH₀_inr b hb⟩
        · exact ⟨K.singletonSubgraph (.inr b), Finset.mem_insert_of_mem
            (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_univ b, by omega⟩)),
            by simp⟩
    · rcases Finset.mem_insert.mp hH with rfl | hH'
      · exact hH₀_path
      · obtain ⟨b, -, rfl⟩ := Finset.mem_image.mp hH'; exact isPathSubgraph_singletonSubgraph _
    · rcases Finset.mem_insert.mp hH₁ with rfl | hH₁' <;>
        rcases Finset.mem_insert.mp hH₂ with rfl | hH₂'
      · exact absurd rfl hne
      · obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hH₂'; exact hdisj_sing hb
      · obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hH₁'; exact (hdisj_sing hb).symm
      · obtain ⟨b₁, -, rfl⟩ := Finset.mem_image.mp hH₁'
        obtain ⟨b₂, -, rfl⟩ := Finset.mem_image.mp hH₂'
        have hbne : b₁ ≠ b₂ := fun h ↦ hne (h ▸ rfl)
        change Disjoint (K.singletonSubgraph (.inr b₁)).verts
          (K.singletonSubgraph (.inr b₂)).verts
        simp [singletonSubgraph_verts, hbne]
  have hrest_card : rest.card = Δ - (δ + 1) := by
    rw [← Fintype.card_coe rest, ← Fintype.card_fin (Δ - (δ + 1))]
    exact Fintype.card_congr
      { toFun := fun b ↦ ⟨b.1.val - (δ + 1), by have := (Finset.mem_filter.mp b.2).2; omega⟩
        invFun := fun k ↦ ⟨⟨k.val + (δ + 1), by omega⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩⟩
        left_inv := fun b ↦ Subtype.ext (Fin.ext (by
          have := (Finset.mem_filter.mp b.2).2; dsimp; omega))
        right_inv := fun k ↦ Fin.ext (by dsimp; omega) }
  have hP_card : P.card ≤ Δ - δ :=
    calc P.card ≤ (rest.image fun b ↦ K.singletonSubgraph (.inr b)).card + 1 :=
          Finset.card_insert_le _ _
      _ ≤ rest.card + 1 := Nat.add_le_add_right Finset.card_image_le 1
      _ = Δ - δ := by rw [hrest_card]; omega
  exact (pathPartitionNum_le_of_isPathPartition hP).trans hP_card

/-- Exact tightness for the Magnant–Wang–Yuan conjecture on `m` disjoint copies of `K_{δ,Δ}`
(`1 ≤ m`, `1 ≤ δ`, `δ + 2 ≤ Δ`). -/
theorem disjointCopies_completeBipartite_tightness (m δ Δ : ℕ) (hm : 1 ≤ m) (hδ : 1 ≤ δ)
    (hδΔ : δ + 2 ≤ Δ) [DecidableRel (completeBipartiteGraph (Fin δ) (Fin Δ)).Adj] :
    (disjointCopiesGraph m (completeBipartiteGraph (Fin δ) (Fin Δ))).minDegree = δ ∧
      (disjointCopiesGraph m (completeBipartiteGraph (Fin δ) (Fin Δ))).maxDegree = Δ ∧
      pathPartitionNum (disjointCopiesGraph m (completeBipartiteGraph (Fin δ) (Fin Δ))) =
        m * (Δ - δ) ∧
      (pathPartitionNum (disjointCopiesGraph m
          (completeBipartiteGraph (Fin δ) (Fin Δ))) : ℝ) =
        magnantWangYuanBound
          (Fintype.card (Fin m × (Fin δ ⊕ Fin Δ)))
          (disjointCopiesGraph m (completeBipartiteGraph (Fin δ) (Fin Δ))).minDegree
          (disjointCopiesGraph m (completeBipartiteGraph (Fin δ) (Fin Δ))).maxDegree ∧
      SatisfiesMagnantWangYuanBound
        (disjointCopiesGraph m (completeBipartiteGraph (Fin δ) (Fin Δ))) := by
  classical
  let K := completeBipartiteGraph (Fin δ) (Fin Δ)
  let G := disjointCopiesGraph m K
  have hdeg_inl : ∀ a : Fin δ, K.degree (.inl a) = Δ := fun a ↦ by
    have hnf : K.neighborFinset (.inl a) = Finset.univ.map ⟨Sum.inr, Sum.inr_injective⟩ := by
      ext w; rcases w with a' | b <;> simp [K]
    rw [← card_neighborFinset_eq_degree, hnf, Finset.card_map, Finset.card_univ, Fintype.card_fin]
  have hdeg_inr : ∀ b : Fin Δ, K.degree (.inr b) = δ := fun b ↦ by
    have hnf : K.neighborFinset (.inr b) = Finset.univ.map ⟨Sum.inl, Sum.inl_injective⟩ := by
      ext w; rcases w with a | b' <;> simp [K]
    rw [← card_neighborFinset_eq_degree, hnf, Finset.card_map, Finset.card_univ, Fintype.card_fin]
  have : Nonempty (Fin δ ⊕ Fin Δ) := ⟨.inl ⟨0, hδ⟩⟩
  have hG_min : G.minDegree = δ := (minDegree_disjointCopiesGraph hm K).trans <| le_antisymm
    ((K.minDegree_le_degree (.inr ⟨0, by omega⟩)).trans_eq (hdeg_inr _))
    (K.le_minDegree_of_forall_le_degree _ fun v ↦ by
      rcases v with a | b; exacts [(hdeg_inl a).symm ▸ by omega, (hdeg_inr b).symm ▸ le_rfl])
  have hG_max : G.maxDegree = Δ := (maxDegree_disjointCopiesGraph hm K).trans <| le_antisymm
    (K.maxDegree_le_of_forall_degree_le _ fun v ↦ by
      rcases v with a | b; exacts [(hdeg_inl a).symm ▸ le_rfl, (hdeg_inr b).symm ▸ by omega])
    ((hdeg_inl ⟨0, hδ⟩).symm.trans_le (K.degree_le_maxDegree _))
  let S : Finset (Fin m × (Fin δ ⊕ Fin Δ)) :=
    Finset.univ.image fun p : Fin m × Fin δ ↦ (p.1, Sum.inl p.2)
  have hS_card : S.card = m * δ := by
    rw [Finset.card_image_of_injective _ (fun (p₁ p₂ : Fin m × Fin δ)
        (h : (p₁.1, (Sum.inl p₁.2 : Fin δ ⊕ Fin Δ)) = (p₂.1, Sum.inl p₂.2)) ↦
      Prod.ext (Prod.mk.inj h).1 (Sum.inl.inj (Prod.mk.inj h).2))]; simp
  have hcompl_card : Nat.card (G.induce (Sᶜ : Set _)).ConnectedComponent = m * Δ := by
    let φ : Fin m × Fin Δ → (G.induce (Sᶜ : Set _)).ConnectedComponent :=
      fun ⟨i, b⟩ ↦ (G.induce (Sᶜ : Set _)).connectedComponentMk ⟨(i, .inr b), by simp [S]⟩
    have hbot : G.induce (Sᶜ : Set _) = ⊥ := by
      ext ⟨⟨i₁, a₁ | b₁⟩, h₁⟩ ⟨⟨i₂, a₂ | b₂⟩, h₂⟩
      · exact absurd (Finset.mem_image_of_mem _ (Finset.mem_univ (i₁, a₁))) h₁
      · exact absurd (Finset.mem_image_of_mem _ (Finset.mem_univ (i₁, a₁))) h₁
      · exact absurd (Finset.mem_image_of_mem _ (Finset.mem_univ (i₂, a₂))) h₂
      · simp [G, K]
    have hbij : Function.Bijective φ := ⟨fun ⟨i₁, b₁⟩ ⟨i₂, b₂⟩ h ↦ by
        obtain ⟨w⟩ := ConnectedComponent.exact h
        cases w with | nil => rfl | cons hadj _ => rw [hbot] at hadj; exact False.elim hadj,
      Quot.ind fun ⟨⟨i, w⟩, hw⟩ ↦ match w, hw with
        | .inl a, hw => absurd (Finset.mem_image_of_mem _ (Finset.mem_univ (i, a))) hw
        | .inr b, _ => ⟨(i, b), rfl⟩⟩
    rw [← Nat.card_congr (Equiv.ofBijective φ hbij), Nat.card_prod,
      Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_fin, Fintype.card_fin]
  have hcut := card_connectedComponent_induce_compl_le_pathPartitionNum_add_card G S
  rw [hcompl_card, hS_card] at hcut
  have hG_low : m * (Δ - δ) ≤ pathPartitionNum G := by rw [Nat.mul_sub_left_distrib]; omega
  have hG_up : pathPartitionNum G ≤ m * (Δ - δ) := by
    change pathPartitionNum (disjointCopiesGraph m K) ≤ m * (Δ - δ)
    rw [pathPartitionNum_disjointCopiesGraph]
    exact Nat.mul_le_mul_left m (pathPartitionNum_completeBipartiteGraph_le (by omega))
  have hG_pp : pathPartitionNum G = m * (Δ - δ) := le_antisymm hG_up hG_low
  have hreal_eq : (pathPartitionNum G : ℝ) = magnantWangYuanBound
      (Fintype.card (Fin m × (Fin δ ⊕ Fin Δ))) G.minDegree G.maxDegree := by
    rw [hG_pp, hG_min, hG_max, Fintype.card_prod, Fintype.card_sum, Fintype.card_fin,
      Fintype.card_fin, Fintype.card_fin, magnantWangYuanBound_eq_right_of_add_two_le _ hδ hδΔ]
    have hsum_ne : (Δ : ℝ) + (δ : ℝ) ≠ 0 := by
      have : (1 : ℝ) ≤ (δ : ℝ) := by exact_mod_cast hδ
      linarith
    rw [Nat.cast_mul, Nat.cast_sub (by omega : δ ≤ Δ), Nat.cast_mul, Nat.cast_add]
    field_simp [hsum_ne]; ring
  exact ⟨hG_min, hG_max, hG_pp, hreal_eq, hreal_eq.le⟩

end PaperLib.SimpleGraph
