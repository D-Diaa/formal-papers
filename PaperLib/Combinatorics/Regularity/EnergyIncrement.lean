module

public import Mathlib.Combinatorics.SimpleGraph.Regularity.Energy
public import TauCeti.Combinatorics.Regularity.Graph.FriezeKannan
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.Linarith

/-!
# Weighted vs. Unweighted Partition Energy, Extremal Bounds, and Cut-Discrepancy Stability

This module develops the orthogonal decomposition of size-weighted graph partition energy into
off-diagonal and diagonal components, exact-equipartition comparison with Mathlib's unweighted
off-diagonal Szemerédi index `Finpartition.energy`, global sandwich and Popoviciu energy-gap
bounds between the indiscrete partition `⊤` and the singleton partition `⊥`, additivity and
global conservation of stepped edge predictions, refinement stability of Frieze–Kannan cut
discrepancy under bounded energy increments, and sharpness witnesses on `SimpleGraph (Fin 2)`.

## Main declarations

* `SimpleGraph.offDiagWeightedEnergy`: off-diagonal size-weighted partition energy
  `∑ (A, B) ∈ P.parts.offDiag, (|A||B| / |V|²) · d_G(A, B)²`.
* `SimpleGraph.diagWeightedEnergy`: diagonal size-weighted partition energy
  `∑ A ∈ P.parts, (|A|² / |V|²) · d_G(A, A)²`.
* `SimpleGraph.weightedEnergy_eq_offDiagWeightedEnergy_add_diagWeightedEnergy`: orthogonal split of
  size-weighted partition energy into off-diagonal and diagonal components.
* `SimpleGraph.diagWeightedEnergy_le_of_card_le`: diagonal energy bound `m / |V|` when all parts
  have size at most `m`.
* `SimpleGraph.offDiagWeightedEnergy_eq_energy_of_card_mul_eq`,
  `SimpleGraph.weightedEnergy_sub_energy_eq_diagWeightedEnergy_of_card_mul_eq`,
  `SimpleGraph.weightedEnergy_sub_energy_le_inv_card_parts_of_card_mul_eq`: exact-equipartition
  identities and `1 / |P|` bound comparing `SimpleGraph.weightedEnergy` with `Finpartition.energy`.
* `SimpleGraph.weightedEnergy_top`, `SimpleGraph.weightedEnergy_bot`,
  `SimpleGraph.edgeDensity_univ_sq_le_weightedEnergy`,
  `SimpleGraph.weightedEnergy_le_edgeDensity_univ`,
  `SimpleGraph.weightedEnergy_bot_sub_weightedEnergy_top_le_quarter`,
  `SimpleGraph.weightedEnergy_sub_le_quarter`: extremal evaluations, global sandwich bounds, and
  Popoviciu `1 / 4` energy-gap bounds.
* `SimpleGraph.steppedCount_union_left`, `SimpleGraph.steppedCount_union_right`,
  `SimpleGraph.steppedCount_univ_univ`: disjoint-union additivity and global edge conservation for
  stepped edge counts.
* `SimpleGraph.abs_card_interedges_sub_steppedCount_le_of_refines`,
  `SimpleGraph.cutDiscrepancy_le_add_of_refines`,
  `SimpleGraph.cutDiscrepancy_refinement_le_add`,
  `SimpleGraph.abs_cutDiscrepancy_sub_le_of_refines`,
  `SimpleGraph.abs_card_interedges_sub_edgeDensity_univ_le_cutDiscrepancy_top`: refinement
  stability and top-partition rectangle bound for `SimpleGraph.cutDiscrepancy`.
* `SimpleGraph.edgeDensity_univ_top_fin2`, `SimpleGraph.weightedEnergy_top_fin2`,
  `SimpleGraph.weightedEnergy_bot_fin2`, `SimpleGraph.weightedEnergy_bot_sub_top_fin2`,
  `SimpleGraph.half_le_cutDiscrepancy_top_fin2`,
  `SimpleGraph.cutDiscrepancy_bot_lt_cutDiscrepancy_top_fin2`: concrete sharpness witnesses on the
  complete graph on `Fin 2`.
-/

public section

open Finset Finpartition

namespace SimpleGraph

section General

variable {V : Type*}

private lemma edgeDensity_singleton_sq (G : SimpleGraph V) [DecidableRel G.Adj] (x y : V) :
    (G.edgeDensity {x} {y} : ℝ) ^ 2 = G.edgeDensity {x} {y} := by
  by_cases h : G.Adj x y
  · have hinter : G.interedges {x} {y} = {(x, y)} := by
      ext ⟨a, b⟩
      simp only [mem_interedges_iff, mem_singleton, Prod.mk.injEq]
      exact ⟨fun ⟨rfl, rfl, _⟩ ↦ ⟨rfl, rfl⟩, fun ⟨rfl, rfl⟩ ↦ ⟨rfl, rfl, h⟩⟩
    simp [edgeDensity_def, hinter]
  · have hinter : G.interedges {x} {y} = ∅ := by
      ext ⟨a, b⟩
      simp only [mem_interedges_iff, mem_singleton, notMem_empty, iff_false, not_and]
      rintro rfl rfl hab
      exact h hab
    simp [edgeDensity_def, hinter]

variable [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-! ### Section 1: Off-Diagonal and Diagonal Size-Weighted Partition Energies -/

/-- The **off-diagonal size-weighted energy** of a vertex partition `P` of `G`:
`∑ (A, B) ∈ P.parts.offDiag, (|A||B| / |V|²) · d_G(A, B)²`. -/
noncomputable def offDiagWeightedEnergy (P : Finpartition (univ : Finset V)) : ℝ :=
  ∑ uv ∈ P.parts.offDiag,
    (#uv.1 * #uv.2 / (Fintype.card V : ℝ) ^ 2) * (G.edgeDensity uv.1 uv.2 : ℝ) ^ 2

/-- Unfolding lemma for `SimpleGraph.offDiagWeightedEnergy`. -/
theorem offDiagWeightedEnergy_def (P : Finpartition (univ : Finset V)) :
    G.offDiagWeightedEnergy P = ∑ uv ∈ P.parts.offDiag,
      (#uv.1 * #uv.2 / (Fintype.card V : ℝ) ^ 2) * (G.edgeDensity uv.1 uv.2 : ℝ) ^ 2 :=
  (rfl)

/-- The off-diagonal size-weighted energy is nonnegative. -/
theorem offDiagWeightedEnergy_nonneg (P : Finpartition (univ : Finset V)) :
    0 ≤ G.offDiagWeightedEnergy P :=
  sum_nonneg fun _ _ ↦ by positivity

/-- On the edgeless graph `⊥`, the off-diagonal size-weighted energy of any partition is `0`. -/
@[simp]
theorem offDiagWeightedEnergy_bot_graph (P : Finpartition (univ : Finset V)) :
    (⊥ : SimpleGraph V).offDiagWeightedEnergy P = 0 := by
  simp [offDiagWeightedEnergy_def, edgeDensity_def, interedges_def]

/-- At the indiscrete partition `⊤`, the off-diagonal size-weighted energy vanishes because there
are no distinct pairs of parts. -/
@[simp]
theorem offDiagWeightedEnergy_top_partition : G.offDiagWeightedEnergy ⊤ = 0 := by
  have hsub : (⊤ : Finpartition (univ : Finset V)).parts.offDiag = ∅ := by
    rw [eq_empty_iff_forall_notMem]
    rintro ⟨A, B⟩ hAB
    obtain ⟨hA, hB, hne⟩ := mem_offDiag.1 hAB
    exact hne (parts_top_subsingleton _ hA hB)
  simp [offDiagWeightedEnergy_def, hsub]

/-- The **diagonal size-weighted energy** of a vertex partition `P` of `G`:
`∑ A ∈ P.parts, (|A|² / |V|²) · d_G(A, A)²`. -/
noncomputable def diagWeightedEnergy (P : Finpartition (univ : Finset V)) : ℝ :=
  ∑ A ∈ P.parts, ((#A : ℝ) ^ 2 / (Fintype.card V : ℝ) ^ 2) * (G.edgeDensity A A : ℝ) ^ 2

/-- Unfolding lemma for `SimpleGraph.diagWeightedEnergy`. -/
theorem diagWeightedEnergy_def (P : Finpartition (univ : Finset V)) :
    G.diagWeightedEnergy P = ∑ A ∈ P.parts,
      ((#A : ℝ) ^ 2 / (Fintype.card V : ℝ) ^ 2) * (G.edgeDensity A A : ℝ) ^ 2 :=
  (rfl)

/-- The diagonal size-weighted energy is nonnegative. -/
theorem diagWeightedEnergy_nonneg (P : Finpartition (univ : Finset V)) :
    0 ≤ G.diagWeightedEnergy P :=
  sum_nonneg fun _ _ ↦ by positivity

/-- On the edgeless graph `⊥`, the diagonal size-weighted energy of any partition is `0`. -/
@[simp]
theorem diagWeightedEnergy_bot_graph (P : Finpartition (univ : Finset V)) :
    (⊥ : SimpleGraph V).diagWeightedEnergy P = 0 := by
  simp [diagWeightedEnergy_def, edgeDensity_def, interedges_def]

/-- At the singleton partition `⊥`, the diagonal size-weighted energy vanishes because a simple
graph has no self-loops. -/
@[simp]
theorem diagWeightedEnergy_bot_partition : G.diagWeightedEnergy ⊥ = 0 := by
  rw [diagWeightedEnergy_def]
  refine sum_eq_zero fun A hA ↦ ?_
  obtain ⟨x, -, rfl⟩ := mem_bot_iff.1 hA
  have h0 : G.interedges {x} {x} = ∅ := by
    ext ⟨a, b⟩
    simp only [mem_interedges_iff, mem_singleton, notMem_empty, iff_false, not_and]
    rintro rfl rfl h
    exact G.loopless.irrefl _ h
  simp [edgeDensity_def, h0]

/-! ### Section 2: Orthogonal Energy Decomposition and Exact-Equipartition Comparison -/

/-- **Orthogonal decomposition of size-weighted energy.** The size-weighted partition energy splits
into the sum of its off-diagonal and diagonal size-weighted components. -/
theorem weightedEnergy_eq_offDiagWeightedEnergy_add_diagWeightedEnergy
    (P : Finpartition (univ : Finset V)) :
    G.weightedEnergy P = G.offDiagWeightedEnergy P + G.diagWeightedEnergy P := by
  rw [weightedEnergy_def, ← sum_product', ← diag_union_offDiag,
    sum_union (disjoint_diag_offDiag P.parts), add_comm, offDiagWeightedEnergy_def,
    diagWeightedEnergy_def, diag, sum_map]
  congr 2
  ext A
  simp [sq]

/-- The off-diagonal size-weighted energy is at most the full size-weighted energy. -/
theorem offDiagWeightedEnergy_le_weightedEnergy (P : Finpartition (univ : Finset V)) :
    G.offDiagWeightedEnergy P ≤ G.weightedEnergy P := by
  rw [G.weightedEnergy_eq_offDiagWeightedEnergy_add_diagWeightedEnergy P]
  linarith [G.diagWeightedEnergy_nonneg P]

/-- The diagonal size-weighted energy is at most the full size-weighted energy. -/
theorem diagWeightedEnergy_le_weightedEnergy (P : Finpartition (univ : Finset V)) :
    G.diagWeightedEnergy P ≤ G.weightedEnergy P := by
  rw [G.weightedEnergy_eq_offDiagWeightedEnergy_add_diagWeightedEnergy P]
  linarith [G.offDiagWeightedEnergy_nonneg P]

/-- The diagonal size-weighted energy is bounded by the sum of relative squared part sizes
`∑ A ∈ P.parts, |A|² / |V|²`. -/
theorem diagWeightedEnergy_le_sum_sq_div (P : Finpartition (univ : Finset V)) :
    G.diagWeightedEnergy P ≤ ∑ A ∈ P.parts, (#A : ℝ) ^ 2 / (Fintype.card V : ℝ) ^ 2 := by
  rw [diagWeightedEnergy_def]
  refine sum_le_sum fun A _ ↦ ?_
  have h0 : (0 : ℝ) ≤ G.edgeDensity A A := mod_cast G.edgeDensity_nonneg A A
  have h1 : (G.edgeDensity A A : ℝ) ≤ 1 := mod_cast G.edgeDensity_le_one A A
  exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ h0 h1)

/-- If every part of `P` has cardinality at most `m`, then the diagonal size-weighted energy is at
most `m / |V|`. -/
theorem diagWeightedEnergy_le_of_card_le (P : Finpartition (univ : Finset V)) {m : ℕ}
    (hm : ∀ A ∈ P.parts, #A ≤ m) :
    G.diagWeightedEnergy P ≤ (m : ℝ) / Fintype.card V := by
  refine (G.diagWeightedEnergy_le_sum_sq_div P).trans ?_
  rw [← sum_div]
  have hsum : (∑ A ∈ P.parts, (#A : ℝ) ^ 2) ≤ (m : ℝ) * Fintype.card V := by
    have hnat := P.sum_sq_card_parts_le hm
    rw [card_univ] at hnat
    exact_mod_cast hnat
  calc (∑ A ∈ P.parts, (#A : ℝ) ^ 2) / (Fintype.card V : ℝ) ^ 2
      ≤ ((m : ℝ) * Fintype.card V) / (Fintype.card V : ℝ) ^ 2 :=
        div_le_div_of_nonneg_right hsum (by positivity)
    _ ≤ (m : ℝ) / Fintype.card V := by
        rcases eq_or_ne (Fintype.card V : ℝ) 0 with hn | hn
        · simp [hn]
        · rw [sq, mul_div_mul_right _ _ hn]

/-- When all parts of `P` have equal size (`|A| · |P| = |V|`), the off-diagonal size-weighted
energy coincides with Mathlib's unweighted off-diagonal energy `P.energy G`. -/
theorem offDiagWeightedEnergy_eq_energy_of_card_mul_eq (P : Finpartition (univ : Finset V))
    (hP : ∀ A ∈ P.parts, #A * #P.parts = Fintype.card V) :
    G.offDiagWeightedEnergy P = (P.energy G : ℝ) := by
  rw [offDiagWeightedEnergy_def, coe_energy, sum_div]
  refine sum_congr rfl fun uv huv ↦ ?_
  obtain ⟨hu, hv, -⟩ := mem_offDiag.1 huv
  have hu' : (#uv.1 : ℝ) * #P.parts = Fintype.card V := mod_cast hP uv.1 hu
  have hv' : (#uv.2 : ℝ) * #P.parts = Fintype.card V := mod_cast hP uv.2 hv
  have huv' : (#uv.1 : ℝ) * #uv.2 * (#P.parts : ℝ) ^ 2 = (Fintype.card V : ℝ) ^ 2 := by
    calc (#uv.1 : ℝ) * #uv.2 * (#P.parts : ℝ) ^ 2
        = ((#uv.1 : ℝ) * #P.parts) * ((#uv.2 : ℝ) * #P.parts) := by ring
      _ = (Fintype.card V : ℝ) ^ 2 := by rw [hu', hv', sq]
  rcases eq_or_ne (#P.parts : ℝ) 0 with hp0 | hp0
  · simp [hp0] at hu'
    simp [hp0, ← hu']
  · have hu0 : (#uv.1 : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (P.nonempty_of_mem_parts hu).card_pos.ne'
    have hv0 : (#uv.2 : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (P.nonempty_of_mem_parts hv).card_pos.ne'
    rw [← huv']
    field_simp

/-- When all parts of `P` have equal size (`|A| · |P| = |V|`), the difference between the
size-weighted energy and the unweighted off-diagonal energy is exactly the diagonal size-weighted
energy. -/
theorem weightedEnergy_sub_energy_eq_diagWeightedEnergy_of_card_mul_eq
    (P : Finpartition (univ : Finset V)) (hP : ∀ A ∈ P.parts, #A * #P.parts = Fintype.card V) :
    G.weightedEnergy P - (P.energy G : ℝ) = G.diagWeightedEnergy P := by
  rw [G.weightedEnergy_eq_offDiagWeightedEnergy_add_diagWeightedEnergy P,
    G.offDiagWeightedEnergy_eq_energy_of_card_mul_eq P hP, add_sub_cancel_left]

/-- When all parts of `P` have equal size (`|A| · |P| = |V|`), the unweighted off-diagonal energy
is at most the size-weighted energy. -/
theorem energy_le_weightedEnergy_of_card_mul_eq (P : Finpartition (univ : Finset V))
    (hP : ∀ A ∈ P.parts, #A * #P.parts = Fintype.card V) :
    (P.energy G : ℝ) ≤ G.weightedEnergy P := by
  rw [← sub_nonneg, G.weightedEnergy_sub_energy_eq_diagWeightedEnergy_of_card_mul_eq P hP]
  exact G.diagWeightedEnergy_nonneg P

/-- On a nonempty vertex set, when all parts of `P` have equal size (`|A| · |P| = |V|`), the
difference between the size-weighted energy and the unweighted off-diagonal energy is at most
`1 / |P|`. -/
theorem weightedEnergy_sub_energy_le_inv_card_parts_of_card_mul_eq [Nonempty V]
    (P : Finpartition (univ : Finset V)) (hP : ∀ A ∈ P.parts, #A * #P.parts = Fintype.card V) :
    G.weightedEnergy P - (P.energy G : ℝ) ≤ 1 / (#P.parts : ℝ) := by
  rw [G.weightedEnergy_sub_energy_eq_diagWeightedEnergy_of_card_mul_eq P hP]
  refine (G.diagWeightedEnergy_le_sum_sq_div P).trans ?_
  obtain ⟨x⟩ := ‹Nonempty V›
  obtain ⟨A₀, hA₀, -⟩ := P.exists_mem (mem_univ x)
  have hp : (#P.parts : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Finset.card_pos.2 ⟨A₀, hA₀⟩).ne'
  have hterm (A : Finset V) (hA : A ∈ P.parts) :
      (#A : ℝ) ^ 2 / (Fintype.card V : ℝ) ^ 2 = 1 / (#P.parts : ℝ) ^ 2 := by
    have hA0 : (#A : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (P.nonempty_of_mem_parts hA).card_pos.ne'
    have hA' : (#A : ℝ) * #P.parts = Fintype.card V := mod_cast hP A hA
    rw [← hA']
    field_simp
  rw [sum_congr rfl hterm, sum_const, nsmul_eq_mul]
  field_simp
  exact le_rfl

/-! ### Section 3: Extremal Partition Energies and Popoviciu Energy-Gap Bound -/

/-- On the edgeless graph `⊥`, the size-weighted energy of any partition is `0`. -/
@[simp]
theorem weightedEnergy_bot_graph (P : Finpartition (univ : Finset V)) :
    (⊥ : SimpleGraph V).weightedEnergy P = 0 := by
  simp [weightedEnergy_def, edgeDensity_def, interedges_def]

/-- At the indiscrete partition `⊤`, the size-weighted energy equals the squared global edge
density `d_G(V, V)²`. -/
@[simp]
theorem weightedEnergy_top :
    G.weightedEnergy ⊤ = (G.edgeDensity univ univ : ℝ) ^ 2 := by
  cases isEmpty_or_nonempty V
  · simp [weightedEnergy_def, univ_eq_empty]
  · have hn : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
    have htop : (⊤ : Finpartition (univ : Finset V)).parts = {univ} :=
      parts_top univ_nonempty.ne_empty
    rw [weightedEnergy_def, htop, sum_singleton, sum_singleton, card_univ]
    field_simp

/-- At the singleton partition `⊥`, the size-weighted energy equals the global edge density
`d_G(V, V)`. -/
@[simp]
theorem weightedEnergy_bot :
    G.weightedEnergy ⊥ = (G.edgeDensity univ univ : ℝ) := by
  rw [weightedEnergy_eq_sum_part]
  have hsum : (∑ x : V, ∑ y : V, (G.edgeDensity ((⊥ : Finpartition (univ : Finset V)).part x)
      ((⊥ : Finpartition (univ : Finset V)).part y) : ℝ) ^ 2) =
      G.steppedCount ⊥ univ univ := by
    rw [steppedCount_eq_sum_edgeDensity_part]
    refine sum_congr rfl fun x hx ↦ sum_congr rfl fun y hy ↦ ?_
    rw [part_bot hx, part_bot hy, edgeDensity_singleton_sq]
  rw [hsum, steppedCount_bot, edgeDensity_def]
  push_cast
  simp [sq]

/-- **Lower sandwich bound on partition energy.** Every vertex partition `P` has size-weighted
energy at least `d_G(V, V)²`. -/
theorem edgeDensity_univ_sq_le_weightedEnergy (P : Finpartition (univ : Finset V)) :
    (G.edgeDensity univ univ : ℝ) ^ 2 ≤ G.weightedEnergy P := by
  rw [← G.weightedEnergy_top]
  exact G.weightedEnergy_mono_of_refines le_top

/-- **Upper sandwich bound on partition energy.** Every vertex partition `P` has size-weighted
energy at most `d_G(V, V)`. -/
theorem weightedEnergy_le_edgeDensity_univ (P : Finpartition (univ : Finset V)) :
    G.weightedEnergy P ≤ (G.edgeDensity univ univ : ℝ) := by
  rw [← G.weightedEnergy_bot]
  exact G.weightedEnergy_mono_of_refines bot_le

/-- The total energy range between `⊥` and `⊤` is `d_G(V, V) · (1 - d_G(V, V))`. -/
theorem weightedEnergy_bot_sub_weightedEnergy_top :
    G.weightedEnergy ⊥ - G.weightedEnergy ⊤ =
      (G.edgeDensity univ univ : ℝ) * (1 - (G.edgeDensity univ univ : ℝ)) := by
  rw [weightedEnergy_bot, weightedEnergy_top]
  ring

/-- **Popoviciu bound on total energy range.** The energy difference between the singleton
partition `⊥` and the indiscrete partition `⊤` is at most `1 / 4`. -/
theorem weightedEnergy_bot_sub_weightedEnergy_top_le_quarter :
    G.weightedEnergy ⊥ - G.weightedEnergy ⊤ ≤ 1 / 4 := by
  rw [weightedEnergy_bot_sub_weightedEnergy_top]
  linarith [sq_nonneg ((G.edgeDensity univ univ : ℝ) - 1 / 2)]

/-- For any two vertex partitions `P` and `Q`, the energy difference
`G.weightedEnergy Q - G.weightedEnergy P` is at most `1 / 4`. -/
theorem weightedEnergy_sub_le_quarter (P Q : Finpartition (univ : Finset V)) :
    G.weightedEnergy Q - G.weightedEnergy P ≤ 1 / 4 := by
  have hQ : G.weightedEnergy Q ≤ G.weightedEnergy ⊥ := G.weightedEnergy_mono_of_refines bot_le
  have hP : G.weightedEnergy ⊤ ≤ G.weightedEnergy P := G.weightedEnergy_mono_of_refines le_top
  linarith [G.weightedEnergy_bot_sub_weightedEnergy_top_le_quarter]

/-! ### Section 4: Additivity and Global Conservation of Stepped Edge Counts -/

/-- On the edgeless graph `⊥`, the stepped edge prediction on any rectangle is `0`. -/
@[simp]
theorem steppedCount_bot_graph (P : Finpartition (univ : Finset V)) (A B : Finset V) :
    (⊥ : SimpleGraph V).steppedCount P A B = 0 := by
  simp [steppedCount_def, edgeDensity_def, interedges_def]

/-- On the edgeless graph `⊥`, the cut discrepancy of any partition is `0`. -/
@[simp]
theorem cutDiscrepancy_bot_graph (P : Finpartition (univ : Finset V)) :
    (⊥ : SimpleGraph V).cutDiscrepancy P = 0 := by
  refine le_antisymm (cutDiscrepancy_le_iff.2 fun A B ↦ ?_)
    ((⊥ : SimpleGraph V).cutDiscrepancy_nonneg P)
  simp [interedges_def]

/-- Stepped edge predictions are additive over disjoint unions in the first argument. -/
theorem steppedCount_union_left (P : Finpartition (univ : Finset V)) {A₁ A₂ : Finset V}
    (h : Disjoint A₁ A₂) (B : Finset V) :
    G.steppedCount P (A₁ ∪ A₂) B = G.steppedCount P A₁ B + G.steppedCount P A₂ B := by
  simp_rw [G.steppedCount_eq_sum_edgeDensity_part P, sum_union h]

/-- Stepped edge predictions are additive over disjoint unions in the second argument. -/
theorem steppedCount_union_right (P : Finpartition (univ : Finset V)) (A : Finset V)
    {B₁ B₂ : Finset V} (h : Disjoint B₁ B₂) :
    G.steppedCount P A (B₁ ∪ B₂) = G.steppedCount P A B₁ + G.steppedCount P A B₂ := by
  simp_rw [G.steppedCount_eq_sum_edgeDensity_part P, sum_union h, sum_add_distrib]

/-- **Global edge conservation.** On `(univ, univ)`, the stepped edge prediction of any partition
equals the total number of ordered edges `#(G.interedges univ univ)`. -/
@[simp]
theorem steppedCount_univ_univ (P : Finpartition (univ : Finset V)) :
    G.steppedCount P univ univ = #(G.interedges univ univ) :=
  G.steppedCount_eq_card_interedges P (fun _ _ ↦ Or.inl (subset_univ _))
    (fun _ _ ↦ Or.inl (subset_univ _))

/-! ### Section 5: Refinement Stability and Top-Partition Formula for Cut Discrepancy -/

/-- If `Q ≤ P` has energy gap at most `ε`, then on every rectangle `(A, B)` the coarse stepped
prediction `G.steppedCount P A B` is within `G.cutDiscrepancy Q + √ε * |V|²` of the true edge
count `#(G.interedges A B)`. -/
theorem abs_card_interedges_sub_steppedCount_le_of_refines
    {P Q : Finpartition (univ : Finset V)} (h : Q ≤ P) {ε : ℝ}
    (hgap : G.weightedEnergy Q - G.weightedEnergy P ≤ ε) (A B : Finset V) :
    |(#(G.interedges A B) : ℝ) - G.steppedCount P A B| ≤
      G.cutDiscrepancy Q + √ε * (Fintype.card V : ℝ) ^ 2 := by
  calc |(#(G.interedges A B) : ℝ) - G.steppedCount P A B|
      ≤ |(#(G.interedges A B) : ℝ) - G.steppedCount Q A B| +
          |G.steppedCount Q A B - G.steppedCount P A B| :=
        abs_sub_le _ _ _
    _ ≤ G.cutDiscrepancy Q + √ε * (Fintype.card V : ℝ) ^ 2 :=
        add_le_add (G.abs_card_interedges_sub_steppedCount_le_cutDiscrepancy Q A B)
          (G.abs_steppedCount_sub_steppedCount_le h hgap A B)

/-- If `Q ≤ P` has energy gap at most `ε`, the coarse cut discrepancy `G.cutDiscrepancy P` exceeds
the fine cut discrepancy `G.cutDiscrepancy Q` by at most `√ε * |V|²`. -/
theorem cutDiscrepancy_le_add_of_refines {P Q : Finpartition (univ : Finset V)} (h : Q ≤ P)
    {ε : ℝ} (hgap : G.weightedEnergy Q - G.weightedEnergy P ≤ ε) :
    G.cutDiscrepancy P ≤ G.cutDiscrepancy Q + √ε * (Fintype.card V : ℝ) ^ 2 :=
  cutDiscrepancy_le_iff.2 (G.abs_card_interedges_sub_steppedCount_le_of_refines h hgap)

/-- If `Q ≤ P` has energy gap at most `ε`, the fine cut discrepancy `G.cutDiscrepancy Q` exceeds
the coarse cut discrepancy `G.cutDiscrepancy P` by at most `√ε * |V|²`. -/
theorem cutDiscrepancy_refinement_le_add {P Q : Finpartition (univ : Finset V)} (h : Q ≤ P)
    {ε : ℝ} (hgap : G.weightedEnergy Q - G.weightedEnergy P ≤ ε) :
    G.cutDiscrepancy Q ≤ G.cutDiscrepancy P + √ε * (Fintype.card V : ℝ) ^ 2 := by
  refine cutDiscrepancy_le_iff.2 fun A B ↦ ?_
  calc |(#(G.interedges A B) : ℝ) - G.steppedCount Q A B|
      ≤ |(#(G.interedges A B) : ℝ) - G.steppedCount P A B| +
          |G.steppedCount P A B - G.steppedCount Q A B| :=
        abs_sub_le _ _ _
    _ = |(#(G.interedges A B) : ℝ) - G.steppedCount P A B| +
          |G.steppedCount Q A B - G.steppedCount P A B| := by
        rw [abs_sub_comm (G.steppedCount P A B)]
    _ ≤ G.cutDiscrepancy P + √ε * (Fintype.card V : ℝ) ^ 2 :=
        add_le_add (G.abs_card_interedges_sub_steppedCount_le_cutDiscrepancy P A B)
          (G.abs_steppedCount_sub_steppedCount_le h hgap A B)

/-- **Refinement stability of cut discrepancy.** If `Q ≤ P` has energy gap at most `ε`, then the
cut discrepancies of `Q` and `P` differ by at most `√ε * |V|²`. -/
theorem abs_cutDiscrepancy_sub_le_of_refines {P Q : Finpartition (univ : Finset V)} (h : Q ≤ P)
    {ε : ℝ} (hgap : G.weightedEnergy Q - G.weightedEnergy P ≤ ε) :
    |G.cutDiscrepancy Q - G.cutDiscrepancy P| ≤ √ε * (Fintype.card V : ℝ) ^ 2 := by
  rw [abs_sub_le_iff]
  exact ⟨sub_le_iff_le_add'.2 (G.cutDiscrepancy_refinement_le_add h hgap),
    sub_le_iff_le_add'.2 (G.cutDiscrepancy_le_add_of_refines h hgap)⟩

/-- At the indiscrete partition `⊤`, the deviation of `#(G.interedges A B)` from the uniform
prediction `d_G(V, V) · |A| · |B|` on any rectangle `(A, B)` is bounded by `G.cutDiscrepancy ⊤`. -/
theorem abs_card_interedges_sub_edgeDensity_univ_le_cutDiscrepancy_top (A B : Finset V) :
    |(#(G.interedges A B) : ℝ) - G.edgeDensity univ univ * #A * #B| ≤ G.cutDiscrepancy ⊤ := by
  rw [← G.steppedCount_top A B]
  exact G.abs_card_interedges_sub_steppedCount_le_cutDiscrepancy ⊤ A B

end General

/-! ### Section 6: Sharpness Witness on Two Vertices -/

section WitnessFin2

/-- On `Fin 2`, the complete graph `⊤` has global edge density `1 / 2`. -/
theorem edgeDensity_univ_top_fin2 :
    ((⊤ : SimpleGraph (Fin 2)).edgeDensity univ univ : ℝ) = 1 / 2 := by
  have h1 : #((⊤ : SimpleGraph (Fin 2)).interedges univ univ) = 2 := by
    rw [interedges_def]
    decide
  rw [edgeDensity_def, h1]
  norm_num

/-- On `Fin 2`, the complete graph `⊤` has indiscrete partition energy `1 / 4`. -/
theorem weightedEnergy_top_fin2 :
    (⊤ : SimpleGraph (Fin 2)).weightedEnergy ⊤ = 1 / 4 := by
  rw [weightedEnergy_top, edgeDensity_univ_top_fin2]
  norm_num

/-- On `Fin 2`, the complete graph `⊤` has singleton partition energy `1 / 2`. -/
theorem weightedEnergy_bot_fin2 :
    (⊤ : SimpleGraph (Fin 2)).weightedEnergy ⊥ = 1 / 2 := by
  rw [weightedEnergy_bot, edgeDensity_univ_top_fin2]

/-- On `Fin 2`, the complete graph `⊤` attains the Popoviciu upper bound `1 / 4` on the total
energy gap between `⊥` and `⊤`. -/
theorem weightedEnergy_bot_sub_top_fin2 :
    (⊤ : SimpleGraph (Fin 2)).weightedEnergy ⊥ - (⊤ : SimpleGraph (Fin 2)).weightedEnergy ⊤ =
      1 / 4 := by
  rw [weightedEnergy_bot_fin2, weightedEnergy_top_fin2]
  norm_num

/-- On `Fin 2`, the cut discrepancy of the indiscrete partition `⊤` for the complete graph `⊤` is
at least `1 / 2`. -/
theorem half_le_cutDiscrepancy_top_fin2 :
    (1 / 2 : ℝ) ≤ (⊤ : SimpleGraph (Fin 2)).cutDiscrepancy ⊤ := by
  have hle := (⊤ : SimpleGraph (Fin 2)).abs_card_interedges_sub_steppedCount_le_cutDiscrepancy
    ⊤ {0} {1}
  rw [(⊤ : SimpleGraph (Fin 2)).steppedCount_top {0} {1}, edgeDensity_univ_top_fin2] at hle
  have hcard : #((⊤ : SimpleGraph (Fin 2)).interedges {0} {1}) = 1 := by
    rw [interedges_def]
    decide
  rw [hcard] at hle
  norm_num at hle ⊢
  exact hle

/-- On `Fin 2`, the singleton partition `⊥` has strictly smaller cut discrepancy than the
indiscrete partition `⊤` for the complete graph `⊤`. -/
theorem cutDiscrepancy_bot_lt_cutDiscrepancy_top_fin2 :
    (⊤ : SimpleGraph (Fin 2)).cutDiscrepancy ⊥ < (⊤ : SimpleGraph (Fin 2)).cutDiscrepancy ⊤ := by
  rw [cutDiscrepancy_bot]
  linarith [half_le_cutDiscrepancy_top_fin2]

/-- On any finite nontrivial vertex type `V`, the complete graph `⊤` has strictly positive global
edge density and singleton partition energy. -/
theorem weightedEnergy_bot_top_pos_of_nontrivial {V : Type*} [Fintype V] [DecidableEq V]
    [Nontrivial V] :
    0 < (⊤ : SimpleGraph V).weightedEnergy ⊥ := by
  rw [weightedEnergy_bot, edgeDensity_def]
  obtain ⟨x, y, hxy⟩ := exists_pair_ne V
  have hmem : (x, y) ∈ (⊤ : SimpleGraph V).interedges univ univ :=
    ((⊤ : SimpleGraph V).mem_interedges_iff).2 ⟨mem_univ x, mem_univ y, hxy⟩
  have hcard : 0 < #((⊤ : SimpleGraph V).interedges univ univ) := card_pos.2 ⟨(x, y), hmem⟩
  have hV : 0 < #(univ : Finset V) := card_pos.2 ⟨x, mem_univ x⟩
  positivity

/-- On any finite nontrivial vertex type `V`, the complete graph `⊤` has strictly positive
off-diagonal size-weighted energy at the singleton partition `⊥`. -/
theorem offDiagWeightedEnergy_bot_top_pos_of_nontrivial {V : Type*} [Fintype V] [DecidableEq V]
    [Nontrivial V] :
    0 < (⊤ : SimpleGraph V).offDiagWeightedEnergy ⊥ := by
  have h := (⊤ : SimpleGraph V).weightedEnergy_eq_offDiagWeightedEnergy_add_diagWeightedEnergy ⊥
  rw [(⊤ : SimpleGraph V).diagWeightedEnergy_bot_partition, add_zero] at h
  rw [← h]
  exact weightedEnergy_bot_top_pos_of_nontrivial

/-- On any finite nontrivial vertex type `V`, the complete graph `⊤` has strictly positive diagonal
size-weighted energy at the indiscrete partition `⊤`. -/
theorem diagWeightedEnergy_top_top_pos_of_nontrivial {V : Type*} [Fintype V] [DecidableEq V]
    [Nontrivial V] :
    0 < (⊤ : SimpleGraph V).diagWeightedEnergy ⊤ := by
  have h := (⊤ : SimpleGraph V).weightedEnergy_eq_offDiagWeightedEnergy_add_diagWeightedEnergy ⊤
  rw [(⊤ : SimpleGraph V).offDiagWeightedEnergy_top_partition, zero_add, weightedEnergy_top] at h
  rw [← h]
  have hpos : 0 < ((⊤ : SimpleGraph V).edgeDensity univ univ : ℝ) := by
    rw [← weightedEnergy_bot]
    exact weightedEnergy_bot_top_pos_of_nontrivial
  positivity

end WitnessFin2

end SimpleGraph
