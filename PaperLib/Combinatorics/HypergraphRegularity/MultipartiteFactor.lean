/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.HypergraphRegularity.MultipartiteTiling

/-!
# Spanning Multipartite `K_k`-Factors and Edge-Disjoint Factor Packings

Proves the Keevash–Mycroft / Lo–Markström / BKLOT multipartite `K_k`-factor theorem at minimum
cross-degree `(1 - 1 / (k + 1) + α) m` for `2 ≤ k`, together with greedy extraction of
`T ≤ (α / 2) m` pairwise edge-disjoint spanning `K_k`-factors.

## Main declarations

* `SimpleGraph.exists_clique_factor_of_multipartiteMinDegree`: spanning `K_k`-factor theorem.
* `SimpleGraph.exists_many_edgeDisjoint_clique_factors`: `T ≤ (α / 2) m` pairwise edge-disjoint
  spanning `K_k`-factors.
-/

namespace SimpleGraph

section VertexAbsorber

/-- A `k × k` array `c : Fin k → Fin k → Fin m` is a valid absorber base in `G` if its columns
are injective, every row forms a `K_k`, and its main diagonal forms a `K_k`. -/
private def IsValidAbsorberArray {k m : ℕ} (G : SimpleGraph (Fin k × Fin m))
    (c : Fin k → Fin k → Fin m) : Prop :=
  (∀ col r₁ r₂, r₁ ≠ r₂ → c r₁ col ≠ c r₂ col) ∧
  (∀ row i j, i ≠ j → G.Adj (i, c row i) (j, c row j)) ∧
  (∀ i j, i ≠ j → G.Adj (i, c i i) (j, c j j))

/-- A valid absorber array `c` absorbs the `k`-tuple `x : Fin k → Fin m` if replacing the diagonal
entry `(row, c row row)` by `(row, x row)` in every row still yields a `K_k`. -/
private def ArrayAbsorbs {k m : ℕ} (G : SimpleGraph (Fin k × Fin m))
    (c : Fin k → Fin k → Fin m) (x : Fin k → Fin m) : Prop :=
  IsValidAbsorberArray G c ∧
  ∀ row col, row ≠ col → G.Adj (row, x row) (col, c row col)

/-- Two `k × k` arrays share a vertex in some part `col`. -/
private def ArraysOverlap {k m : ℕ} (c₁ c₂ : Fin k → Fin k → Fin m) : Prop :=
  ∃ col r₁ r₂, c₁ r₁ col = c₂ r₂ col

/-- Counting valid absorber arrays for any fixed tuple `x` above `(1 - 1 / (k + 1) + α) m`. -/
private lemma card_absorbers_for_tuple_ge {k m : ℕ} (hk : 2 ≤ k)
    {α : ℝ} (hα : 0 < α) (hm_α : 1 / α ≤ (m : ℝ)) (hm_k : 2 * (k + 1) ≤ m)
    {G : SimpleGraph (Fin k × Fin m)} [DecidableRel G.Adj]
    (hmin : (1 - 1 / ((k + 1 : ℕ) : ℝ) + α) * (m : ℝ) ≤
      (G.multipartiteMinDegree (multipartitePart k m) : ℝ))
    (x : Fin k → Fin m) [DecidablePred (ArrayAbsorbs G · x)] :
    ((1 / (2 * ((k + 1 : ℕ) : ℝ))) ^ (k * k)) * (m : ℝ) ^ (k * k) ≤
      ((Finset.univ.filter fun c : Fin k → Fin k → Fin m ↦ ArrayAbsorbs G c x).card : ℝ) := by
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  classical
  have hk'_pos : 1 ≤ k' := by omega
  let c : ℕ := m / (k' + 2)
  have hc_le : (c : ℝ) ≤ (m : ℝ) / ((k' + 1 + 1 : ℕ) : ℝ) := by
    have hmul : c * (k' + 2) ≤ m := Nat.div_mul_le_self m (k' + 2)
    have hR : (c : ℝ) * ((k' + 1 + 1 : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast hmul
    exact (le_div_iff₀ (by positivity)).mpr hR
  have hc_ge : (m : ℝ) / (2 * ((k' + 1 + 1 : ℕ) : ℝ)) ≤ (c : ℝ) := by
    have hc1 : 1 ≤ c := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
    have hlt : m < (c + 1) * (k' + 2) := by
      dsimp only [c]
      have := Nat.div_add_mod m (k' + 2)
      have := Nat.mod_lt m (by omega : 0 < k' + 2)
      nlinarith
    have hle : m ≤ 2 * c * (k' + 2) := by nlinarith
    have hR : (m : ℝ) ≤ (c : ℝ) * (2 * ((k' + 1 + 1 : ℕ) : ℝ)) := by
      have h1 : (m : ℝ) ≤ ((2 * c * (k' + 2) : ℕ) : ℝ) := by exact_mod_cast hle
      have h2 : ((2 * c * (k' + 2) : ℕ) : ℝ) = (c : ℝ) * (2 * ((k' + 1 + 1 : ℕ) : ℝ)) := by
        push_cast; ring
      linarith
    exact (div_le_iff₀ (by positivity)).mpr hR
  let P_diag (t : ℕ) (d : Fin t → Fin m) : Prop :=
    ∀ a b : Fin t, a.1 ≠ b.1 →
      G.Adj (⟨a.1 % (k' + 1), Nat.mod_lt _ (by omega)⟩, d a)
        (⟨b.1 % (k' + 1), Nat.mod_lt _ (by omega)⟩, d b)
  have hdiag_card : c ^ (k' + 1) ≤
      (Finset.univ.filter fun d : Fin (k' + 1) → Fin m ↦ P_diag (k' + 1) d).card := by
    refine card_filter_pi_ge_pow (k' + 1) c P_diag (fun t ht d hd ↦ ?_) (fun a ↦ Fin.elim0 a)
    let col : Fin (k' + 1) := ⟨t, ht⟩
    let S : Finset (Fin (k' + 1) × Fin m) :=
      Finset.univ.image fun a : Fin t ↦ ((⟨a.1 % (k' + 1), Nat.mod_lt _ (by omega)⟩ :
        Fin (k' + 1)), d a)
    have hS_out : ∀ u ∈ S, u.1 ≠ col := fun u hu ↦ by
      rcases Finset.mem_image.mp hu with ⟨a, _, rfl⟩
      intro heq
      have hval := congrArg Fin.val heq
      dsimp only [col] at hval
      rw [Nat.mod_eq_of_lt (by omega : a.1 < k' + 1)] at hval
      omega
    have hS_le : S.card ≤ k' := by
      calc S.card ≤ (Finset.univ : Finset (Fin t)).card := Finset.card_image_le
        _ = t := by simp
        _ ≤ k' := by omega
    have hsub : (Finset.univ.filter fun v : Fin m ↦ v ∉ (∅ : Finset (Fin m)) ∧
        ∀ u ∈ S, G.Adj u (col, v)) ⊆
        Finset.univ.filter fun v : Fin m ↦ P_diag (t + 1) (Fin.snoc d v) := by
      intro v hv
      have hadj := (Finset.mem_filter.mp hv).2.2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun a b hab ↦ ?_⟩
      revert hab
      refine Fin.lastCases ?_ ?_ a
      · refine Fin.lastCases (fun h ↦ absurd rfl h) (fun b' _ ↦ ?_) b
        simp only [Fin.snoc_last, Fin.snoc_castSucc, Fin.val_last, Fin.val_castSucc]
        have hcol_eq : (⟨t % (k' + 1), Nat.mod_lt _ (by omega)⟩ : Fin (k' + 1)) = col :=
          Fin.ext (Nat.mod_eq_of_lt ht)
        rw [hcol_eq]
        exact (hadj _ (Finset.mem_image.mpr ⟨b', Finset.mem_univ _, rfl⟩)).symm
      · intro a'
        refine Fin.lastCases (fun _ ↦ ?_) (fun b' hab' ↦ ?_) b
        · simp only [Fin.snoc_last, Fin.snoc_castSucc, Fin.val_last, Fin.val_castSucc]
          have hcol_eq : (⟨t % (k' + 1), Nat.mod_lt _ (by omega)⟩ : Fin (k' + 1)) = col :=
            Fin.ext (Nat.mod_eq_of_lt ht)
          rw [hcol_eq]
          exact hadj _ (Finset.mem_image.mpr ⟨a', Finset.mem_univ _, rfl⟩)
        · simp only [Fin.snoc_castSucc, Fin.val_castSucc] at hab' ⊢
          exact hd a' b' hab'
    have hcnt := card_common_neighbors_avoiding_ge hmin col S hS_out ∅
    have hle_good : (c : ℝ) ≤
        ((Finset.univ.filter fun v : Fin m ↦ P_diag (t + 1) (Fin.snoc d v)).card : ℝ) := by
      have h1m : 1 - (1 - 1 / ((k' + 1 + 1 : ℕ) : ℝ) + α) =
          1 / ((k' + 1 + 1 : ℕ) : ℝ) - α := by ring
      have hS_term : (S.card : ℝ) * ((1 - (1 - 1 / ((k' + 1 + 1 : ℕ) : ℝ) + α)) * (m : ℝ)) ≤
          (((k' + 1 : ℕ) : ℝ) / ((k' + 1 + 1 : ℕ) : ℝ)) * (m : ℝ) := by
        rw [h1m]
        have hle_k : (S.card : ℝ) ≤ ((k' + 1 : ℕ) : ℝ) := by
          exact_mod_cast (by omega : S.card ≤ k' + 1)
        have hsub_le : (1 / ((k' + 1 + 1 : ℕ) : ℝ) - α) * (m : ℝ) ≤
            (1 / ((k' + 1 + 1 : ℕ) : ℝ)) * (m : ℝ) := by
          have := mul_le_mul_of_nonneg_right hα.le (Nat.cast_nonneg m)
          linarith
        have hpos_rhs : 0 ≤ (1 / ((k' + 1 + 1 : ℕ) : ℝ)) * (m : ℝ) := by positivity
        calc (S.card : ℝ) * ((1 / ((k' + 1 + 1 : ℕ) : ℝ) - α) * (m : ℝ))
            ≤ (S.card : ℝ) * ((1 / ((k' + 1 + 1 : ℕ) : ℝ)) * (m : ℝ)) :=
              mul_le_mul_of_nonneg_left hsub_le (Nat.cast_nonneg _)
          _ ≤ ((k' + 1 : ℕ) : ℝ) * ((1 / ((k' + 1 + 1 : ℕ) : ℝ)) * (m : ℝ)) :=
              mul_le_mul_of_nonneg_right hle_k hpos_rhs
          _ = (((k' + 1 : ℕ) : ℝ) / ((k' + 1 + 1 : ℕ) : ℝ)) * (m : ℝ) := by ring
      have hdiff : (m : ℝ) / ((k' + 1 + 1 : ℕ) : ℝ) ≤
          (m : ℝ) - (((k' + 1 : ℕ) : ℝ) / ((k' + 1 + 1 : ℕ) : ℝ)) * (m : ℝ) := by
        have hk1 : ((k' + 1 + 1 : ℕ) : ℝ) ≠ 0 := by positivity
        have : (m : ℝ) / ((k' + 1 + 1 : ℕ) : ℝ) =
            (m : ℝ) - (((k' + 1 : ℕ) : ℝ) / ((k' + 1 + 1 : ℕ) : ℝ)) * (m : ℝ) := by
          push_cast at hk1 ⊢; field_simp [hk1]; ring
        linarith
      have hcard_mono : ((Finset.univ.filter fun v : Fin m ↦ v ∉ (∅ : Finset (Fin m)) ∧
          ∀ u ∈ S, G.Adj u (col, v)).card : ℝ) ≤
          ((Finset.univ.filter fun v : Fin m ↦ P_diag (t + 1) (Fin.snoc d v)).card : ℝ) := by
        exact_mod_cast Finset.card_le_card hsub
      simp only [Finset.card_empty, Nat.cast_zero, sub_zero] at hcnt
      linarith
    exact_mod_cast hle_good
  let rowOf (idx : ℕ) : Fin (k' + 1) := ⟨(idx / k') % (k' + 1), Nat.mod_lt _ (by omega)⟩
  let posOf (idx : ℕ) : Fin k' := ⟨idx % k', Nat.mod_lt _ (by omega)⟩
  let colOf (idx : ℕ) : Fin (k' + 1) := (rowOf idx).succAbove (posOf idx)
  have hrc_ne : ∀ idx, rowOf idx ≠ colOf idx := fun idx ↦
    (Fin.succAbove_ne (rowOf idx) (posOf idx)).symm
  have hoff_bij : ∀ (r col : Fin (k' + 1)), r ≠ col →
      ∃ idx : Fin ((k' + 1) * k'), rowOf idx.1 = r ∧ colOf idx.1 = col := fun r col hne ↦ by
    obtain ⟨p, hp⟩ := Fin.exists_succAbove_eq hne.symm
    let idxVal : ℕ := r.1 * k' + p.1
    have hlt : idxVal < (k' + 1) * k' := by
      have hp1 : p.1 < k' := p.2
      have hr1 : r.1 + 1 ≤ k' + 1 := r.2
      calc r.1 * k' + p.1 < r.1 * k' + k' := by omega
        _ = (r.1 + 1) * k' := by ring
        _ ≤ (k' + 1) * k' := Nat.mul_le_mul_right _ hr1
    have hrow : rowOf idxVal = r := Fin.ext (by
      dsimp only [rowOf, idxVal]
      rw [mul_comm r.1 k', Nat.mul_add_div (by omega), Nat.div_eq_of_lt p.2, add_zero,
        Nat.mod_eq_of_lt r.2])
    have hpos : posOf idxVal = p := Fin.ext (by
      dsimp only [posOf, idxVal]
      rw [mul_comm r.1 k', Nat.mul_add_mod, Nat.mod_eq_of_lt p.2])
    refine ⟨⟨idxVal, hlt⟩, hrow, ?_⟩
    dsimp only [colOf]
    rw [hrow, hpos, hp]
  have hoff_inj : ∀ a b : Fin ((k' + 1) * k'),
      rowOf a.1 = rowOf b.1 → colOf a.1 = colOf b.1 → a = b := fun a b hr hc ↦ by
    have hdiv_a : a.1 / k' < k' + 1 := (Nat.div_lt_iff_lt_mul (by omega)).mpr a.2
    have hdiv_b : b.1 / k' < k' + 1 := (Nat.div_lt_iff_lt_mul (by omega)).mpr b.2
    have hq : a.1 / k' = b.1 / k' := by
      have := congrArg Fin.val hr
      dsimp only [rowOf] at this
      rwa [Nat.mod_eq_of_lt hdiv_a, Nat.mod_eq_of_lt hdiv_b] at this
    have hp : posOf a.1 = posOf b.1 := by
      dsimp only [colOf] at hc
      rw [hr] at hc
      exact Fin.succAbove_right_injective hc
    have hrem : a.1 % k' = b.1 % k' := congrArg Fin.val hp
    refine Fin.ext ?_
    have ea := Nat.div_add_mod a.1 k'
    have eb := Nat.div_add_mod b.1 k'
    rw [← ea, ← eb, hq, hrem]
  let P_off (d : Fin (k' + 1) → Fin m) (t : ℕ) (off : Fin t → Fin m) : Prop :=
    (∀ a : Fin t, G.Adj (rowOf a.1, d (rowOf a.1)) (colOf a.1, off a) ∧
      G.Adj (rowOf a.1, x (rowOf a.1)) (colOf a.1, off a) ∧
      off a ≠ d (colOf a.1)) ∧
    (∀ a b : Fin t, a ≠ b → rowOf a.1 = rowOf b.1 →
      G.Adj (colOf a.1, off a) (colOf b.1, off b)) ∧
    (∀ a b : Fin t, a ≠ b → colOf a.1 = colOf b.1 → off a ≠ off b)
  have hoff_card : ∀ d : Fin (k' + 1) → Fin m,
      c ^ ((k' + 1) * k') ≤
        (Finset.univ.filter fun off : Fin ((k' + 1) * k') → Fin m ↦
          P_off d ((k' + 1) * k') off).card := fun d ↦ by
    refine card_filter_pi_ge_pow ((k' + 1) * k') c (P_off d) (fun t ht off hoff ↦ ?_)
      ⟨fun a ↦ Fin.elim0 a, fun a ↦ Fin.elim0 a, fun a ↦ Fin.elim0 a⟩
    let r : Fin (k' + 1) := rowOf t
    let col : Fin (k' + 1) := colOf t
    let SameRow : Finset (Fin t) := Finset.univ.filter fun a : Fin t ↦ rowOf a.1 = r
    let SameCol : Finset (Fin t) := Finset.univ.filter fun a : Fin t ↦ colOf a.1 = col
    let S : Finset (Fin (k' + 1) × Fin m) :=
      {(r, d r), (r, x r)} ∪ SameRow.image fun a ↦ (colOf a.1, off a)
    let F : Finset (Fin m) := {d col} ∪ SameCol.image off
    have hSameRow_card : SameRow.card ≤ k' - 1 := by
      have hinj : Set.InjOn (fun a : Fin t ↦ posOf a.1) SameRow := fun a ha b hb heq ↦ by
        dsimp only at heq
        have h1 := (Finset.mem_filter.mp ha).2
        have h2 := (Finset.mem_filter.mp hb).2
        have hcol : colOf a.1 = colOf b.1 := by
          dsimp only [colOf]; rw [h1.trans h2.symm, heq]
        have hEq := hoff_inj ⟨a.1, by omega⟩ ⟨b.1, by omega⟩ (h1.trans h2.symm) hcol
        exact Fin.ext (Fin.mk.inj hEq)
      have hsub_img : SameRow.image (fun a : Fin t ↦ posOf a.1) ⊆
          (Finset.univ : Finset (Fin k')).erase (posOf t) := by
        intro p hp
        rcases Finset.mem_image.mp hp with ⟨a, ha, rfl⟩
        refine Finset.mem_erase.mpr ⟨fun heq ↦ ?_, Finset.mem_univ _⟩
        have hrow : rowOf a.1 = rowOf t := (Finset.mem_filter.mp ha).2
        have hcol : colOf a.1 = colOf t := by dsimp only [colOf]; rw [hrow, heq]
        have hEq := hoff_inj ⟨a.1, by omega⟩ ⟨t, ht⟩ hrow hcol
        have : a.1 = t := congrArg Fin.val hEq
        omega
      calc SameRow.card = (SameRow.image (fun a : Fin t ↦ posOf a.1)).card :=
            (Finset.card_image_of_injOn hinj).symm
        _ ≤ ((Finset.univ : Finset (Fin k')).erase (posOf t)).card :=
            Finset.card_le_card hsub_img
        _ = k' - 1 := by
            rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
    have hSameCol_card : SameCol.card ≤ k' - 1 := by
      have hinj : Set.InjOn (fun a : Fin t ↦ rowOf a.1) SameCol := fun a ha b hb heq ↦ by
        dsimp only at heq
        have h1 := (Finset.mem_filter.mp ha).2
        have h2 := (Finset.mem_filter.mp hb).2
        have hEq := hoff_inj ⟨a.1, by omega⟩ ⟨b.1, by omega⟩ heq (h1.trans h2.symm)
        exact Fin.ext (Fin.mk.inj hEq)
      have hsub_img : SameCol.image (fun a : Fin t ↦ rowOf a.1) ⊆
          ((Finset.univ : Finset (Fin (k' + 1))).erase col).erase r := by
        intro r' hr'
        rcases Finset.mem_image.mp hr' with ⟨a, ha, rfl⟩
        have hca : colOf a.1 = col := (Finset.mem_filter.mp ha).2
        refine Finset.mem_erase.mpr ⟨fun heq ↦ ?_, Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩⟩
        · have hEq := hoff_inj ⟨a.1, by omega⟩ ⟨t, ht⟩ heq hca
          have : a.1 = t := congrArg Fin.val hEq
          omega
        · exact hca ▸ hrc_ne a.1
      have hcard_er : (((Finset.univ : Finset (Fin (k' + 1))).erase col).erase r).card =
          k' - 1 := by
        rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hrc_ne t, Finset.mem_univ _⟩),
          Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
        omega
      calc SameCol.card = (SameCol.image (fun a : Fin t ↦ rowOf a.1)).card :=
            (Finset.card_image_of_injOn hinj).symm
        _ ≤ (((Finset.univ : Finset (Fin (k' + 1))).erase col).erase r).card :=
            Finset.card_le_card hsub_img
        _ = k' - 1 := hcard_er
    have hS_card : S.card ≤ k' + 1 := by
      calc S.card ≤ ({(r, d r), (r, x r)} : Finset _).card +
            (SameRow.image fun a ↦ (colOf a.1, off a)).card := Finset.card_union_le _ _
        _ ≤ 2 + SameRow.card := Nat.add_le_add Finset.card_le_two Finset.card_image_le
        _ ≤ k' + 1 := by omega
    have hF_card : F.card ≤ k' := by
      calc F.card ≤ ({d col} : Finset _).card + (SameCol.image off).card :=
            Finset.card_union_le _ _
        _ ≤ 1 + SameCol.card := Nat.add_le_add (by simp) Finset.card_image_le
        _ ≤ k' := by omega
    have hS_out : ∀ u ∈ S, u.1 ≠ col := fun u hu ↦ by
      rcases Finset.mem_union.mp hu with hu1 | hu2
      · rcases Finset.mem_insert.mp hu1 with rfl | hu1'
        · exact hrc_ne t
        · rw [Finset.mem_singleton.mp hu1']; exact hrc_ne t
      · rcases Finset.mem_image.mp hu2 with ⟨a, ha, rfl⟩
        intro hcol
        have hEq := hoff_inj ⟨a.1, by omega⟩ ⟨t, ht⟩ (Finset.mem_filter.mp ha).2 hcol
        have : a.1 = t := congrArg Fin.val hEq
        omega
    have hsub : (Finset.univ.filter fun v : Fin m ↦ v ∉ F ∧ ∀ u ∈ S, G.Adj u (col, v)) ⊆
        Finset.univ.filter fun v : Fin m ↦ P_off d (t + 1) (Fin.snoc off v) := by
      intro v hv
      rcases (Finset.mem_filter.mp hv).2 with ⟨hvF, hvS⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_, ?_⟩
      · intro a
        refine Fin.lastCases ?_ ?_ a
        · simp only [Fin.snoc_last, Fin.val_last]
          exact ⟨hvS _ (Finset.mem_union_left _ (Finset.mem_insert_self _ _)),
            hvS _ (Finset.mem_union_left _
              (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))),
            fun h ↦ hvF (Finset.mem_union_left _ (Finset.mem_singleton.mpr h))⟩
        · intro a'; simpa using hoff.1 a'
      · intro a b hab hrow
        revert hab hrow
        refine Fin.lastCases ?_ ?_ a
        · refine Fin.lastCases (fun h _ ↦ absurd rfl h) (fun b' _ hrow' ↦ ?_) b
          simp only [Fin.snoc_last, Fin.snoc_castSucc, Fin.val_last, Fin.val_castSucc] at hrow' ⊢
          have hb_sr : b' ∈ SameRow := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hrow'.symm⟩
          exact (hvS _ (Finset.mem_union_right _
            (Finset.mem_image.mpr ⟨b', hb_sr, rfl⟩))).symm
        · intro a'
          refine Fin.lastCases (fun _ hrow' ↦ ?_) (fun b' hab' hrow' ↦ ?_) b
          · simp only [Fin.snoc_last, Fin.snoc_castSucc, Fin.val_last, Fin.val_castSucc] at hrow' ⊢
            have ha_sr : a' ∈ SameRow := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hrow'⟩
            exact hvS _ (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨a', ha_sr, rfl⟩))
          · simp only [Fin.snoc_castSucc, Fin.val_castSucc] at hrow' ⊢
            exact hoff.2.1 a' b' (fun h ↦ hab' (congrArg Fin.castSucc h)) hrow'
      · intro a b hab hcol
        revert hab hcol
        refine Fin.lastCases ?_ ?_ a
        · refine Fin.lastCases (fun h _ ↦ absurd rfl h) (fun b' _ hcol' ↦ ?_) b
          simp only [Fin.snoc_last, Fin.snoc_castSucc, Fin.val_last, Fin.val_castSucc] at hcol' ⊢
          intro heq
          have hb_sc : b' ∈ SameCol := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcol'.symm⟩
          exact hvF (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨b', hb_sc, heq.symm⟩))
        · intro a'
          refine Fin.lastCases (fun _ hcol' ↦ ?_) (fun b' hab' hcol' ↦ ?_) b
          · simp only [Fin.snoc_last, Fin.snoc_castSucc, Fin.val_last, Fin.val_castSucc] at hcol' ⊢
            intro heq
            have ha_sc : a' ∈ SameCol := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcol'⟩
            exact hvF (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨a', ha_sc, heq⟩))
          · simp only [Fin.snoc_castSucc, Fin.val_castSucc] at hcol' ⊢
            exact hoff.2.2 a' b' (fun h ↦ hab' (congrArg Fin.castSucc h)) hcol'
    have hcnt := card_common_neighbors_avoiding_ge hmin col S hS_out F
    have hle_good : (c : ℝ) ≤
        ((Finset.univ.filter fun v : Fin m ↦ P_off d (t + 1) (Fin.snoc off v)).card : ℝ) := by
      have h1m : 1 - (1 - 1 / ((k' + 1 + 1 : ℕ) : ℝ) + α) =
          1 / ((k' + 1 + 1 : ℕ) : ℝ) - α := by ring
      have hS_tight : (S.card : ℝ) * ((1 / ((k' + 1 + 1 : ℕ) : ℝ) - α) * (m : ℝ)) +
          (F.card : ℝ) ≤ ((k' + 1 : ℕ) : ℝ) * ((1 / ((k' + 1 + 1 : ℕ) : ℝ)) * (m : ℝ)) := by
        have hαm : 1 ≤ α * (m : ℝ) := by
          have := (div_le_iff₀ hα).mp hm_α; linarith
        have hF_le : (F.card : ℝ) ≤ ((k' + 1 : ℕ) : ℝ) - 1 := by
          have h1 : (F.card : ℝ) ≤ (k' : ℝ) := by exact_mod_cast hF_card
          push_cast; linarith
        by_cases hneg : 1 / ((k' + 1 + 1 : ℕ) : ℝ) - α ≤ 0
        · have hS0 : (S.card : ℝ) * ((1 / ((k' + 1 + 1 : ℕ) : ℝ) - α) * (m : ℝ)) ≤ 0 :=
            mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _)
              (mul_nonpos_of_nonpos_of_nonneg hneg (Nat.cast_nonneg _))
          have hk_ge : ((k' + 1 : ℕ) : ℝ) - 1 ≤
              ((k' + 1 : ℕ) : ℝ) * ((1 / ((k' + 1 + 1 : ℕ) : ℝ)) * (m : ℝ)) := by
            have hm_ge2 : (2 : ℝ) * ((k' + 1 + 1 : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_k
            have hpos : (0 : ℝ) < ((k' + 1 + 1 : ℕ) : ℝ) := by positivity
            have hdiv : (2 : ℝ) ≤ (m : ℝ) / ((k' + 1 + 1 : ℕ) : ℝ) :=
              (le_div_iff₀ hpos).mpr hm_ge2
            have hdiv' : (2 : ℝ) ≤ (1 / ((k' + 1 + 1 : ℕ) : ℝ)) * (m : ℝ) := by
              rw [one_div_mul_eq_div]; exact hdiv
            have hk_nn : (0 : ℝ) ≤ ((k' + 1 : ℕ) : ℝ) := by positivity
            have hmul := mul_le_mul_of_nonneg_left hdiv' hk_nn
            linarith
          linarith
        · push Not at hneg
          have h1 : (S.card : ℝ) * ((1 / ((k' + 1 + 1 : ℕ) : ℝ) - α) * (m : ℝ)) ≤
              ((k' + 1 : ℕ) : ℝ) * ((1 / ((k' + 1 + 1 : ℕ) : ℝ) - α) * (m : ℝ)) :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast hS_card)
              (mul_nonneg hneg.le (Nat.cast_nonneg _))
          have h2 : ((k' + 1 : ℕ) : ℝ) - 1 ≤ ((k' + 1 : ℕ) : ℝ) * (α * (m : ℝ)) := by
            have hmul := mul_le_mul_of_nonneg_left hαm
              (by positivity : (0 : ℝ) ≤ ((k' + 1 : ℕ) : ℝ))
            linarith
          linarith
      have hdiff : (m : ℝ) / ((k' + 1 + 1 : ℕ) : ℝ) ≤
          (m : ℝ) - ((k' + 1 : ℕ) : ℝ) * ((1 / ((k' + 1 + 1 : ℕ) : ℝ)) * (m : ℝ)) := by
        have hk1 : ((k' + 1 + 1 : ℕ) : ℝ) ≠ 0 := by positivity
        have : (m : ℝ) / ((k' + 1 + 1 : ℕ) : ℝ) =
            (m : ℝ) - ((k' + 1 : ℕ) : ℝ) * (1 / ((k' + 1 + 1 : ℕ) : ℝ) * (m : ℝ)) := by
          push_cast at hk1 ⊢; field_simp [hk1]; ring
        linarith
      have hcard_mono : ((Finset.univ.filter fun v : Fin m ↦ v ∉ F ∧
          ∀ u ∈ S, G.Adj u (col, v)).card : ℝ) ≤
          ((Finset.univ.filter fun v : Fin m ↦ P_off d (t + 1) (Fin.snoc off v)).card : ℝ) := by
        exact_mod_cast Finset.card_le_card hsub
      rw [h1m] at hcnt
      linarith
    exact_mod_cast hle_good
  let Dset : Finset (Fin (k' + 1) → Fin m) := Finset.univ.filter (P_diag (k' + 1))
  let Oset (d : Fin (k' + 1) → Fin m) : Finset (Fin ((k' + 1) * k') → Fin m) :=
    Finset.univ.filter (P_off d ((k' + 1) * k'))
  let mkArr (p : Σ _d : Fin (k' + 1) → Fin m, Fin ((k' + 1) * k') → Fin m) :
      Fin (k' + 1) → Fin (k' + 1) → Fin m :=
    fun r col ↦ if h : r = col then p.1 r else p.2 (Classical.choose (hoff_bij r col h))
  have hmk_off : ∀ p (idx : Fin ((k' + 1) * k')),
      mkArr p (rowOf idx.1) (colOf idx.1) = p.2 idx := fun p idx ↦ by
    dsimp only [mkArr]
    rw [dite_eq_right_of_eq_false (eq_false (hrc_ne idx.1))]
    have hsp := Classical.choose_spec (hoff_bij (rowOf idx.1) (colOf idx.1) (hrc_ne idx.1))
    exact congrArg p.2 (hoff_inj _ idx hsp.1 hsp.2)
  have hcard_le : (Dset.sigma Oset).card ≤
      (Finset.univ.filter fun c : Fin (k' + 1) → Fin (k' + 1) → Fin m ↦
        ArrayAbsorbs G c x).card := by
    refine Finset.card_le_card_of_injOn mkArr (fun p hp ↦ ?_) (fun p₁ _ p₂ _ heq ↦ ?_)
    · rcases Finset.mem_sigma.mp hp with ⟨hd, hoff⟩
      have hd' := (Finset.mem_filter.mp hd).2
      have hoff' := (Finset.mem_filter.mp hoff).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨?_, ?_, ?_⟩, ?_⟩
      · intro col r₁ r₂ hne
        by_cases h1 : r₁ = col
        · subst h1
          obtain ⟨idx, hr, hc⟩ := hoff_bij r₂ r₁ hne.symm
          have hmk2 : mkArr p r₂ r₁ = p.2 idx := by rw [← hr, ← hc]; exact hmk_off p idx
          have hmk1 : mkArr p r₁ r₁ = p.1 r₁ := by simp [mkArr]
          rw [hmk1, hmk2]
          exact hc ▸ (hoff'.1 idx).2.2.symm
        · by_cases h2 : r₂ = col
          · subst h2
            obtain ⟨idx, hr, hc⟩ := hoff_bij r₁ r₂ h1
            have hmk1 : mkArr p r₁ r₂ = p.2 idx := by rw [← hr, ← hc]; exact hmk_off p idx
            have hmk2 : mkArr p r₂ r₂ = p.1 r₂ := by simp [mkArr]
            rw [hmk1, hmk2]
            exact hc ▸ (hoff'.1 idx).2.2
          · obtain ⟨idx₁, hr1, hc1⟩ := hoff_bij r₁ col h1
            obtain ⟨idx₂, hr2, hc2⟩ := hoff_bij r₂ col h2
            have hmk1 : mkArr p r₁ col = p.2 idx₁ := by rw [← hr1, ← hc1]; exact hmk_off p idx₁
            have hmk2 : mkArr p r₂ col = p.2 idx₂ := by rw [← hr2, ← hc2]; exact hmk_off p idx₂
            rw [hmk1, hmk2]
            exact hoff'.2.2 idx₁ idx₂ (fun h ↦ hne (hr1.symm.trans (h ▸ hr2))) (hc1.trans hc2.symm)
      · intro row i j hij
        by_cases hi : row = i
        · subst hi
          obtain ⟨idx, hr, hc⟩ := hoff_bij row j hij
          have hmkj : mkArr p row j = p.2 idx := by rw [← hr, ← hc]; exact hmk_off p idx
          have hmki : mkArr p row row = p.1 row := by simp [mkArr]
          rw [hmki, hmkj, ← hr, ← hc]
          exact (hoff'.1 idx).1
        · by_cases hj : row = j
          · subst hj
            obtain ⟨idx, hr, hc⟩ := hoff_bij row i (Ne.symm hij)
            have hmki : mkArr p row i = p.2 idx := by rw [← hr, ← hc]; exact hmk_off p idx
            have hmkj : mkArr p row row = p.1 row := by simp [mkArr]
            rw [hmki, hmkj, ← hr, ← hc]
            exact (hoff'.1 idx).1.symm
          · obtain ⟨idx₁, hr1, hc1⟩ := hoff_bij row i hi
            obtain ⟨idx₂, hr2, hc2⟩ := hoff_bij row j hj
            have hmki : mkArr p row i = p.2 idx₁ := by rw [← hr1, ← hc1]; exact hmk_off p idx₁
            have hmkj : mkArr p row j = p.2 idx₂ := by rw [← hr2, ← hc2]; exact hmk_off p idx₂
            rw [hmki, hmkj, ← hc1, ← hc2]
            exact hoff'.2.1 idx₁ idx₂ (fun h ↦ hij (hc1.symm.trans (h ▸ hc2))) (hr1.trans hr2.symm)
      · intro i j hij
        have hmki : mkArr p i i = p.1 i := by simp [mkArr]
        have hmkj : mkArr p j j = p.1 j := by simp [mkArr]
        rw [hmki, hmkj]
        have hi_mod : (⟨i.1 % (k' + 1), Nat.mod_lt _ (by omega)⟩ : Fin (k' + 1)) = i :=
          Fin.ext (Nat.mod_eq_of_lt i.2)
        have hj_mod : (⟨j.1 % (k' + 1), Nat.mod_lt _ (by omega)⟩ : Fin (k' + 1)) = j :=
          Fin.ext (Nat.mod_eq_of_lt j.2)
        have h := hd' i j (fun h ↦ hij (Fin.ext h))
        rwa [hi_mod, hj_mod] at h
      · intro row col hne
        obtain ⟨idx, hr, hc⟩ := hoff_bij row col hne
        have hmk : mkArr p row col = p.2 idx := by rw [← hr, ← hc]; exact hmk_off p idx
        rw [hmk, ← hr, ← hc]
        exact (hoff'.1 idx).2.1
    · have h1 : p₁.1 = p₂.1 := funext fun r ↦ by
        have := congrFun (congrFun heq r) r
        simpa [mkArr] using this
      have h2 : p₁.2 = p₂.2 := funext fun idx ↦ by
        have := congrFun (congrFun heq (rowOf idx.1)) (colOf idx.1)
        rwa [hmk_off p₁ idx, hmk_off p₂ idx] at this
      exact Sigma.ext h1 (heq_of_eq h2)
  have hsig_ge : c ^ ((k' + 1) * (k' + 1)) ≤ (Dset.sigma Oset).card := by
    rw [Finset.card_sigma]
    have hsum_ge : Dset.card * c ^ ((k' + 1) * k') ≤ ∑ d ∈ Dset, (Oset d).card := by
      calc Dset.card * c ^ ((k' + 1) * k') = ∑ _d ∈ Dset, c ^ ((k' + 1) * k') := by simp
        _ ≤ ∑ d ∈ Dset, (Oset d).card := Finset.sum_le_sum fun d _ ↦ hoff_card d
    have hkk : (k' + 1) + (k' + 1) * k' = (k' + 1) * (k' + 1) := by ring
    calc c ^ ((k' + 1) * (k' + 1)) = c ^ (k' + 1) * c ^ ((k' + 1) * k') := by rw [← pow_add, hkk]
      _ ≤ Dset.card * c ^ ((k' + 1) * k') := Nat.mul_le_mul_right _ hdiag_card
      _ ≤ ∑ d ∈ Dset, (Oset d).card := hsum_ge
  have hpowR : ((1 / (2 * ((k' + 1 + 1 : ℕ) : ℝ))) ^ ((k' + 1) * (k' + 1))) *
      (m : ℝ) ^ ((k' + 1) * (k' + 1)) ≤ ((c ^ ((k' + 1) * (k' + 1)) : ℕ) : ℝ) := by
    rw [Nat.cast_pow, ← mul_pow]
    refine pow_le_pow_left₀ (by positivity) ?_ ((k' + 1) * (k' + 1))
    simpa [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using hc_ge
  exact hpowR.trans (by exact_mod_cast hsig_ge.trans hcard_le)

/-- **Probabilistic vertex-absorber pool** above `(1 - 1 / (k + 1) + α) m`: returns a small
pairwise vertex-disjoint family of valid `k × k` absorber arrays such that every `k`-tuple `x` is
absorbed by at least `γ_abs * m` arrays in the family. -/
private theorem exists_vertex_clique_absorber {k : ℕ} (hk : 2 ≤ k)
    {α γ_A : ℝ} (hα : 0 < α) (hγA : 0 < γ_A) :
    ∃ (γ_abs : ℝ) (N₀ : ℕ), 0 < γ_abs ∧
      ∀ {m : ℕ}, N₀ ≤ m →
        ∀ (G : SimpleGraph (Fin k × Fin m)) [DecidableRel G.Adj],
          (1 - 1 / ((k + 1 : ℕ) : ℝ) + α) * (m : ℝ) ≤
            (G.multipartiteMinDegree (multipartitePart k m) : ℝ) →
          ∃ S : Finset (Fin k → Fin k → Fin m),
            ((k * S.card : ℕ) : ℝ) ≤ γ_A * (m : ℝ) ∧
            (∀ c ∈ S, IsValidAbsorberArray G c) ∧
            (∀ c₁ ∈ S, ∀ c₂ ∈ S, c₁ ≠ c₂ → ¬ ArraysOverlap c₁ c₂) ∧
            (∀ x : Fin k → Fin m, ∃ T ⊆ S,
              (∀ c ∈ T, ArrayAbsorbs G c x) ∧ γ_abs * (m : ℝ) ≤ (T.card : ℝ)) := by
  let c₀ : ℝ := (1 / (2 * ((k + 1 : ℕ) : ℝ))) ^ (k * k)
  have hc₀_pos : 0 < c₀ := pow_pos (by positivity) (k * k)
  have hc₀_le : c₀ ≤ 1 := pow_le_one₀ (by positivity) (by
    rw [div_le_one (by positivity)]; exact_mod_cast (by omega : 1 ≤ 2 * (k + 1)))
  let β : ℝ := min (γ_A / (5 * (k : ℝ))) (c₀ / (20 * (k : ℝ) ^ 3))
  have hβ_pos : 0 < β := lt_min (div_pos hγA (by positivity)) (div_pos hc₀_pos (by positivity))
  have hβ_le1 : β ≤ 1 := by
    have h1 : β ≤ c₀ / (20 * (k : ℝ) ^ 3) := min_le_right _ _
    have h2 : c₀ / (20 * (k : ℝ) ^ 3) ≤ 1 := by
      rw [div_le_one (by positivity)]
      have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 1 ≤ k)
      have hk3 : (1 : ℝ) ≤ (k : ℝ) ^ 3 := one_le_pow₀ hk1
      linarith
    exact h1.trans h2
  have h5kβ : 5 * (k : ℝ) * β ≤ γ_A := by
    have h1 : β ≤ γ_A / (5 * (k : ℝ)) := min_le_left _ _
    have h2 := (le_div_iff₀ (by positivity : (0 : ℝ) < 5 * (k : ℝ))).mp h1
    linarith
  have h5k3β : 5 * (k : ℝ) ^ 3 * β ≤ c₀ / 4 := by
    have h1 : β ≤ c₀ / (20 * (k : ℝ) ^ 3) := min_le_right _ _
    have h2 := (le_div_iff₀ (by positivity : (0 : ℝ) < 20 * (k : ℝ) ^ 3)).mp h1
    linarith
  let γ_abs : ℝ := c₀ * β / 4
  have hγabs_pos : 0 < γ_abs := by positivity
  obtain ⟨N_exp, hN_exp⟩ := exists_poly_exp_lt k (c := c₀ * β / 20) (ε := 1 / 4)
    (by positivity) (by norm_num)
  let N₀ : ℕ := max N_exp (max (2 * (k + 1)) (Nat.ceil (1 / α) + 1))
  refine ⟨γ_abs, N₀, hγabs_pos, fun {m} hm G _ hmin ↦ ?_⟩
  classical
  have hm_exp : N_exp ≤ m := (le_max_left _ _).trans hm
  have hm_k : 2 * (k + 1) ≤ m := ((le_max_left _ _).trans (le_max_right _ _)).trans hm
  have hm_α : 1 / α ≤ (m : ℝ) := by
    have h1 : 1 / α ≤ (Nat.ceil (1 / α) : ℝ) := Nat.le_ceil _
    have h2 : Nat.ceil (1 / α) ≤ m := by
      have := ((le_max_right _ _).trans (le_max_right _ _)).trans hm; omega
    exact h1.trans (by exact_mod_cast h2)
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hkk_pos : 1 ≤ k * k := Nat.mul_pos (by omega) (by omega)
  have hkk1 : k * k = (k * k - 1) + 1 := by omega
  let M : ℕ := Fintype.card (Fin k → Fin k → Fin m)
  let e : (Fin k → Fin k → Fin m) ≃ Fin M := Fintype.equivFin (Fin k → Fin k → Fin m)
  have hM_eq : M = m ^ (k * k) := by
    dsimp only [M]
    simp [← pow_mul]
  let p : ℝ := β / (m : ℝ) ^ (k * k - 1)
  have hp0 : 0 ≤ p := div_nonneg hβ_pos.le (pow_nonneg hm_pos.le _)
  have hp1 : p ≤ 1 := by
    rw [div_le_one (pow_pos hm_pos _)]
    have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : 1 ≤ m)
    exact hβ_le1.trans (one_le_pow₀ hm1)
  have hMp : (M : ℝ) * p = β * (m : ℝ) := by
    rw [hM_eq, Nat.cast_pow]
    dsimp only [p]
    conv_lhs => arg 1; rw [hkk1, pow_succ]
    field_simp [(pow_pos hm_pos (k * k - 1)).ne']
  let q : Fin M → ℝ := fun _ ↦ p
  let w : ∀ _ : Fin M, Bool → ℝ := fun i ↦ bernoulliBoolWeight (q i)
  have hw0 : ∀ i b, 0 ≤ w i b := fun _ b ↦ bernoulliBoolWeight_nonneg hp0 hp1 b
  have hw1 : ∀ i, ∑ b : Bool, w i b = 1 := fun _ ↦ sum_bernoulliBoolWeight p
  let fX (ω : Fin M → Bool) : ℝ := ∑ i : Fin M, if ω i then (1 : ℝ) else 0
  let OvPairs : Finset (Fin M × Fin M) :=
    Finset.univ.filter fun pq : Fin M × Fin M ↦
      pq.1 ≠ pq.2 ∧ ArraysOverlap (e.symm pq.1) (e.symm pq.2)
  let fY (ω : Fin M → Bool) : ℝ := ∑ pq ∈ OvPairs, if ω pq.1 ∧ ω pq.2 then (1 : ℝ) else 0
  let GoodIdx (x : Fin k → Fin m) : Finset (Fin M) :=
    Finset.univ.filter fun i : Fin M ↦ ArrayAbsorbs G (e.symm i) x
  let fZ (x : Fin k → Fin m) (ω : Fin M → Bool) : ℝ :=
    ∑ i ∈ GoodIdx x, if ω i then (1 : ℝ) else 0
  have hGood_card : ∀ x : Fin k → Fin m, c₀ * (m : ℝ) ^ (k * k) ≤ ((GoodIdx x).card : ℝ) :=
    fun x ↦ by
      have hbij : (GoodIdx x).card =
          (Finset.univ.filter fun c : Fin k → Fin k → Fin m ↦ ArrayAbsorbs G c x).card := by
        refine Finset.card_bij (fun i _ ↦ e.symm i) (fun i hi ↦ ?_)
          (fun _ _ _ _ h ↦ e.symm.injective h) (fun c hc ↦ ?_)
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩
        · refine ⟨e c, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, by simp⟩
          simpa using (Finset.mem_filter.mp hc).2
      rw [hbij]
      exact card_absorbers_for_tuple_ge hk hα hm_α hm_k hmin x
  have hOv_card : (OvPairs.card : ℝ) ≤ (k : ℝ) ^ 3 * (m : ℝ) ^ (2 * (k * k) - 1) := by
    let Fiber (col r₁ r₂ : Fin k) : Finset (Fin M × Fin M) :=
      Finset.univ.filter fun pq : Fin M × Fin M ↦ e.symm pq.1 r₁ col = e.symm pq.2 r₂ col
    have hsub : OvPairs ⊆
        (Finset.univ : Finset (Fin k × Fin k × Fin k)).biUnion
          fun t ↦ Fiber t.1 t.2.1 t.2.2 := fun pq hpq ↦ by
      rcases (Finset.mem_filter.mp hpq).2.2 with ⟨col, r₁, r₂, heq⟩
      exact Finset.mem_biUnion.mpr
        ⟨(col, r₁, r₂), Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_univ _, heq⟩⟩
    have hfib_card : ∀ col r₁ r₂ : Fin k, (Fiber col r₁ r₂).card = m ^ (2 * (k * k) - 1) := by
      intro col r₁ r₂
      have hbij : (Fiber col r₁ r₂).card =
          ∑ c₁ : Fin k → Fin k → Fin m,
            (Finset.univ.filter fun c₂ : Fin k → Fin k → Fin m ↦ c₂ r₂ col = c₁ r₁ col).card := by
        rw [← Finset.card_sigma]
        refine Finset.card_bij (fun pq _ ↦ ⟨e.symm pq.1, e.symm pq.2⟩) (fun pq hpq ↦ ?_)
          (fun pq₁ _ pq₂ _ h ↦ ?_) (fun p hp ↦ ?_)
        · exact Finset.mem_sigma.mpr ⟨Finset.mem_univ _,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hpq).2.symm⟩⟩
        · rcases Sigma.mk.inj_iff.mp h with ⟨h1, h2⟩
          exact Prod.ext (e.symm.injective h1) (e.symm.injective (eq_of_heq h2))
        · refine ⟨(e p.1, e p.2), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, by simp⟩
          simpa using (Finset.mem_filter.mp (Finset.mem_sigma.mp hp).2).2.symm
      have hinner : ∀ v : Fin m,
          (Finset.univ.filter fun c₂ : Fin k → Fin k → Fin m ↦ c₂ r₂ col = v).card * m =
            m ^ (k * k) := fun v ↦ by
        have hpart : ∑ v' : Fin m,
            (Finset.univ.filter fun c₂ : Fin k → Fin k → Fin m ↦ c₂ r₂ col = v').card =
            m ^ (k * k) := by
          have := Finset.card_eq_sum_card_fiberwise
            (f := fun c₂ : Fin k → Fin k → Fin m ↦ c₂ r₂ col)
            (s := Finset.univ) (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _)
          rw [Finset.card_univ] at this
          simpa [← pow_mul] using this.symm
        have hconst : ∀ v' : Fin m,
            (Finset.univ.filter fun c₂ : Fin k → Fin k → Fin m ↦ c₂ r₂ col = v').card =
            (Finset.univ.filter fun c₂ : Fin k → Fin k → Fin m ↦ c₂ r₂ col = v).card := fun v' ↦ by
          let sw : Equiv.Perm (Fin m) := Equiv.swap v' v
          refine Finset.card_bij (fun c₂ _ r c ↦ sw (c₂ r c)) (fun c₂ hc₂ ↦ ?_)
            (fun a _ b _ h ↦ funext fun r ↦ funext fun c ↦ sw.injective (congrFun (congrFun h r) c))
            (fun c₂ hc₂ ↦ ?_)
          · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
            dsimp only
            rw [(Finset.mem_filter.mp hc₂).2]
            simp [sw]
          · refine ⟨fun r c ↦ sw.symm (c₂ r c), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
            · dsimp only
              rw [(Finset.mem_filter.mp hc₂).2]
              simp [sw]
            · ext r c; simp
        simp_rw [hconst] at hpart
        simpa [Finset.sum_const, smul_eq_mul, mul_comm] using hpart
      have hinner_eq : ∀ v : Fin m,
          (Finset.univ.filter fun c₂ : Fin k → Fin k → Fin m ↦ c₂ r₂ col = v).card =
            m ^ (k * k - 1) := fun v ↦ by
        have h := hinner v
        rw [hkk1, pow_succ] at h
        exact Nat.eq_of_mul_eq_mul_right (by omega : 0 < m) h
      rw [hbij]
      simp_rw [hinner_eq]
      rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
      have hcard1 : Fintype.card (Fin k → Fin k → Fin m) = m ^ (k * k) := hM_eq
      rw [hcard1, ← pow_add]
      congr 1
      omega
    have hcard_nat : OvPairs.card ≤ k ^ 3 * m ^ (2 * (k * k) - 1) := by
      calc OvPairs.card
          ≤ ((Finset.univ : Finset (Fin k × Fin k × Fin k)).biUnion
              fun t ↦ Fiber t.1 t.2.1 t.2.2).card := Finset.card_le_card hsub
        _ ≤ ∑ t : Fin k × Fin k × Fin k, (Fiber t.1 t.2.1 t.2.2).card := Finset.card_biUnion_le
        _ = (k * (k * k)) * m ^ (2 * (k * k) - 1) := by
            simp_rw [hfib_card]
            simp [Finset.sum_const, smul_eq_mul]
        _ = k ^ 3 * m ^ (2 * (k * k) - 1) := by ring
    exact_mod_cast hcard_nat
  have hEX : ∑ ω : Fin M → Bool, prodDistWeight w ω * fX ω = β * (m : ℝ) := by
    have := sum_prodDistWeight_bernoulli_sum q Finset.univ (fun _ ↦ (1 : ℝ))
    simpa [fX, w, q, Finset.sum_const, nsmul_eq_mul, hMp] using this
  have hEY : ∑ ω : Fin M → Bool, prodDistWeight w ω * fY ω ≤
      (k : ℝ) ^ 3 * β ^ 2 * (m : ℝ) := by
    have hsum_eq : ∑ ω : Fin M → Bool, prodDistWeight w ω * fY ω =
        (OvPairs.card : ℝ) * (p * p) := by
      simp_rw [fY, Finset.mul_sum]
      rw [Finset.sum_comm]
      have hpt : ∀ pq ∈ OvPairs,
          ∑ ω : Fin M → Bool, prodDistWeight w ω * (if ω pq.1 ∧ ω pq.2 then (1 : ℝ) else 0) =
            p * p := fun pq hpq ↦
        sum_prodDistWeight_bernoulli_pair q (Finset.mem_filter.mp hpq).2.1
      rw [Finset.sum_congr rfl hpt, Finset.sum_const, nsmul_eq_mul]
    rw [hsum_eq]
    have hpp : (m : ℝ) ^ (2 * (k * k) - 1) * (p * p) = β ^ 2 * (m : ℝ) := by
      have hexp : 2 * (k * k) - 1 = 2 * (k * k - 1) + 1 := by omega
      dsimp only [p]
      rw [hexp, pow_succ, pow_mul]
      field_simp [(pow_pos hm_pos (k * k - 1)).ne']
      ring
    calc (OvPairs.card : ℝ) * (p * p)
        ≤ ((k : ℝ) ^ 3 * (m : ℝ) ^ (2 * (k * k) - 1)) * (p * p) :=
          mul_le_mul_of_nonneg_right hOv_card (mul_nonneg hp0 hp0)
      _ = (k : ℝ) ^ 3 * ((m : ℝ) ^ (2 * (k * k) - 1) * (p * p)) := by ring
      _ = (k : ℝ) ^ 3 * β ^ 2 * (m : ℝ) := by rw [hpp]; ring
  let Bad : Option (Option (Fin k → Fin m)) → (Fin M → Bool) → Prop
    | none => fun ω ↦ 5 * β * (m : ℝ) ≤ fX ω
    | some none => fun ω ↦ 5 * (k : ℝ) ^ 3 * β ^ 2 * (m : ℝ) ≤ fY ω
    | some (some x) => fun ω ↦
        ((GoodIdx x).card : ℝ) * p / 2 ≤ |fZ x ω - ((GoodIdx x).card : ℝ) * p|
  have hProbX : ∑ ω ∈ Finset.univ.filter (Bad none), prodDistWeight w ω ≤ 1 / 5 := by
    have hT : 0 < 5 * β * (m : ℝ) := by positivity
    have hM := prob_markov hw0 fX (fun ω ↦ Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> norm_num) hT
    rw [hEX] at hM
    refine hM.trans_eq ?_
    field_simp [hβ_pos.ne', hm_pos.ne']
  have hProbY : ∑ ω ∈ Finset.univ.filter (Bad (some none)), prodDistWeight w ω ≤ 1 / 5 := by
    have hT : 0 < 5 * (k : ℝ) ^ 3 * β ^ 2 * (m : ℝ) := by positivity
    have hM := prob_markov hw0 fY (fun ω ↦ Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> norm_num) hT
    have hdiv : (∑ ω, prodDistWeight w ω * fY ω) / (5 * (k : ℝ) ^ 3 * β ^ 2 * (m : ℝ)) ≤
        ((k : ℝ) ^ 3 * β ^ 2 * (m : ℝ)) / (5 * (k : ℝ) ^ 3 * β ^ 2 * (m : ℝ)) :=
      div_le_div_of_nonneg_right hEY hT.le
    refine (hM.trans hdiv).trans_eq ?_
    field_simp [(by positivity : (0 : ℝ) < (k : ℝ) ^ 3).ne', (pow_pos hβ_pos 2).ne', hm_pos.ne']
  have hProbZ : ∀ x : Fin k → Fin m,
      ∑ ω ∈ Finset.univ.filter (Bad (some (some x))), prodDistWeight w ω ≤
        2 * Real.exp (-(c₀ * β / 20) * (m : ℝ)) := fun x ↦ by
    let μx : ℝ := ((GoodIdx x).card : ℝ) * p
    have hμx_ge : c₀ * β * (m : ℝ) ≤ μx := by
      have h1 := mul_le_mul_of_nonneg_right (hGood_card x) hp0
      have h2 : c₀ * (m : ℝ) ^ (k * k) * p = c₀ * β * (m : ℝ) := by
        dsimp only [p]
        conv_lhs => arg 1; arg 2; rw [hkk1, pow_succ]
        field_simp [(pow_pos hm_pos (k * k - 1)).ne']
      linarith
    have hμx_pos : 0 < μx := lt_of_lt_of_le (by positivity) hμx_ge
    have hEZ : ∑ ω : Fin M → Bool, prodDistWeight w ω * fZ x ω = μx := by
      have := sum_prodDistWeight_bernoulli_sum q (GoodIdx x) (fun _ ↦ (1 : ℝ))
      simpa [fZ, w, q, μx, Finset.sum_const, nsmul_eq_mul] using this
    let cx (i : Fin M) : ℝ := if i ∈ GoodIdx x then 1 else 0
    have htail := bernoulliBool_abs_tail (q := q) (fun _ ↦ hp0) (fun _ ↦ hp1) (fZ x) cx
      (b := 1) (V := μx) (u := μx / 2)
      (fun i ↦ by dsimp only [cx]; split_ifs <;> norm_num)
      (fun i ↦ by dsimp only [cx]; split_ifs <;> norm_num) (by norm_num)
      (by
        have hsum : ∑ i : Fin M, q i * (cx i) ^ 2 = μx := by
          simp only [q, cx, μx]
          have hite : ∑ i : Fin M, p * (if i ∈ GoodIdx x then (1 : ℝ) else 0) ^ 2 =
              ∑ i : Fin M, if i ∈ GoodIdx x then p else 0 :=
            Finset.sum_congr rfl fun i _ ↦ by split_ifs <;> simp
          rw [hite, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
            Finset.sum_const, nsmul_eq_mul]
        exact hsum.le)
      (by linarith)
      (fun i ω ↦ by
        have hdiff : fZ x (Function.update ω i true) - fZ x (Function.update ω i false) = cx i := by
          dsimp only [fZ, cx]
          rw [← Finset.sum_sub_distrib]
          by_cases hi : i ∈ GoodIdx x
          · rw [← Finset.add_sum_erase _ _ hi]
            have hrest : ∑ j ∈ (GoodIdx x).erase i,
                ((if Function.update ω i true j then (1 : ℝ) else 0) -
                 (if Function.update ω i false j then (1 : ℝ) else 0)) = 0 :=
              Finset.sum_eq_zero fun j hj ↦ by
                have hji : j ≠ i := (Finset.mem_erase.mp hj).1
                simp [Function.update_of_ne hji]
            rw [hrest, add_zero]
            simp [hi]
          · have hrest : ∑ j ∈ GoodIdx x,
                ((if Function.update ω i true j then (1 : ℝ) else 0) -
                 (if Function.update ω i false j then (1 : ℝ) else 0)) = 0 :=
              Finset.sum_eq_zero fun j hj ↦ by
                have hji : j ≠ i := fun h ↦ hi (h ▸ hj)
                simp [Function.update_of_ne hji]
            rw [hrest]
            simp [hi]
        rw [hdiff, abs_of_nonneg (by dsimp only [cx]; split_ifs <;> norm_num)])
      (by linarith)
    dsimp only at htail
    rw [hEZ] at htail
    refine htail.trans ?_
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num)
    have heq : -(μx / 2) ^ 2 / (4 * μx + 2 * 1 * (μx / 2)) = -μx / 20 := by
      field_simp [hμx_pos.ne']; ring
    rw [heq]
    linarith
  have hsum_lt : ∑ j : Option (Option (Fin k → Fin m)),
      ∑ ω ∈ Finset.univ.filter (Bad j), prodDistWeight w ω < 1 := by
    rw [Fintype.sum_option, Fintype.sum_option]
    have hZ_sum : ∑ x : Fin k → Fin m,
        ∑ ω ∈ Finset.univ.filter (Bad (some (some x))), prodDistWeight w ω < 1 / 2 := by
      calc ∑ x : Fin k → Fin m,
            ∑ ω ∈ Finset.univ.filter (Bad (some (some x))), prodDistWeight w ω
          ≤ ∑ _x : Fin k → Fin m, (2 * Real.exp (-(c₀ * β / 20) * (m : ℝ))) :=
            Finset.sum_le_sum fun x _ ↦ hProbZ x
        _ = 2 * ((m : ℝ) ^ k * Real.exp (-(c₀ * β / 20) * (m : ℝ))) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_pi_const, Fintype.card_fin,
              nsmul_eq_mul, Nat.cast_pow]; ring
        _ < 2 * (1 / 4) := mul_lt_mul_of_pos_left (hN_exp m hm_exp) (by norm_num)
        _ = 1 / 2 := by norm_num
    linarith
  obtain ⟨ω, hω⟩ := exists_good_of_prodDist_sum_lt_one hw0 hw1 Finset.univ Bad hsum_lt
  let Raw : Finset (Fin M) := Finset.univ.filter fun i ↦ ω i = true
  let CleanIdx : Finset (Fin M) := Raw.filter fun i ↦
    IsValidAbsorberArray G (e.symm i) ∧
    ∀ j ∈ Raw, j ≠ i → ¬ ArraysOverlap (e.symm i) (e.symm j)
  let S : Finset (Fin k → Fin k → Fin m) := CleanIdx.image e.symm
  have hRaw_card : (Raw.card : ℝ) < 5 * β * (m : ℝ) := by
    have hlt := not_le.mp (hω none (Finset.mem_univ _))
    have hEq : fX ω = (Raw.card : ℝ) := by
      simp [fX, Raw, Finset.sum_boole]
    linarith
  have hS_card : ((k * S.card : ℕ) : ℝ) ≤ γ_A * (m : ℝ) := by
    have hle : S.card ≤ Raw.card :=
      (Finset.card_image_of_injective _ e.symm.injective).le.trans
        (Finset.card_le_card (Finset.filter_subset _ _))
    have h1 : (S.card : ℝ) ≤ 5 * β * (m : ℝ) :=
      (by exact_mod_cast hle : (_ : ℝ) ≤ _).trans hRaw_card.le
    calc ((k * S.card : ℕ) : ℝ) = (k : ℝ) * (S.card : ℝ) := by push_cast; ring
      _ ≤ (k : ℝ) * (5 * β * (m : ℝ)) := mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg k)
      _ = (5 * (k : ℝ) * β) * (m : ℝ) := by ring
      _ ≤ γ_A * (m : ℝ) := mul_le_mul_of_nonneg_right h5kβ (Nat.cast_nonneg m)
  have hBadDrop : ((Raw.filter fun i ↦ ∃ j ∈ Raw, j ≠ i ∧
      ArraysOverlap (e.symm i) (e.symm j)).card : ℝ) < 5 * (k : ℝ) ^ 3 * β ^ 2 * (m : ℝ) := by
    have hlt := not_le.mp (hω (some none) (Finset.mem_univ _))
    have hle_nat : (Raw.filter fun i ↦ ∃ j ∈ Raw, j ≠ i ∧
        ArraysOverlap (e.symm i) (e.symm j)).card ≤
        (OvPairs.filter fun pq ↦ ω pq.1 = true ∧ ω pq.2 = true).card := by
      refine Finset.card_le_card_of_injOn
        (fun i ↦ (i, if h : ∃ j ∈ Raw, j ≠ i ∧ ArraysOverlap (e.symm i) (e.symm j)
          then Classical.choose h else i))
        (fun i hi ↦ ?_) (fun i₁ _ i₂ _ h ↦ (Prod.mk.inj h).1)
      have hiR : i ∈ Raw := (Finset.mem_filter.mp hi).1
      have hEx := (Finset.mem_filter.mp hi).2
      dsimp only
      rw [dite_eq_left_of_eq_true (eq_true hEx)]
      obtain ⟨hjR, hne, hov⟩ := Classical.choose_spec hEx
      exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne.symm, hov⟩,
        (Finset.mem_filter.mp hiR).2, (Finset.mem_filter.mp hjR).2⟩
    have hY_eq : fY ω = ((OvPairs.filter fun pq ↦ ω pq.1 = true ∧ ω pq.2 = true).card : ℝ) := by
      simp [fY, Finset.sum_boole]
    have hleR : ((Raw.filter fun i ↦ ∃ j ∈ Raw, j ≠ i ∧
        ArraysOverlap (e.symm i) (e.symm j)).card : ℝ) ≤ fY ω := by
      rw [hY_eq]; exact_mod_cast hle_nat
    linarith
  refine ⟨S, hS_card, ?_, ?_, ?_⟩
  · intro c hc
    rcases Finset.mem_image.mp hc with ⟨i, hi, rfl⟩
    exact (Finset.mem_filter.mp hi).2.1
  · intro c₁ hc₁ c₂ hc₂ hne
    rcases Finset.mem_image.mp hc₁ with ⟨i₁, hi1, rfl⟩
    rcases Finset.mem_image.mp hc₂ with ⟨i₂, hi2, rfl⟩
    exact (Finset.mem_filter.mp hi1).2.2 i₂ (Finset.mem_filter.mp hi2).1
      (fun h ↦ hne (congrArg e.symm h.symm))
  · intro x
    let T : Finset (Fin k → Fin k → Fin m) := S.filter fun c ↦ ArrayAbsorbs G c x
    refine ⟨T, Finset.filter_subset _ _, fun c hc ↦ (Finset.mem_filter.mp hc).2, ?_⟩
    let Drop : Finset (Fin M) :=
      Raw.filter fun i ↦ ∃ j ∈ Raw, j ≠ i ∧ ArraysOverlap (e.symm i) (e.symm j)
    have hsub : (GoodIdx x ∩ Raw) \ Drop ⊆ CleanIdx.filter fun i ↦ ArrayAbsorbs G (e.symm i) x := by
      intro i hi
      rcases Finset.mem_sdiff.mp hi with ⟨hGR, hnotD⟩
      rcases Finset.mem_inter.mp hGR with ⟨hG, hR⟩
      have habs : ArrayAbsorbs G (e.symm i) x := (Finset.mem_filter.mp hG).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hR, habs.1, fun j hj hji hov ↦ ?_⟩, habs⟩
      exact hnotD (Finset.mem_filter.mpr ⟨hR, j, hj, hji, hov⟩)
    have hbij : (CleanIdx.filter fun i ↦ ArrayAbsorbs G (e.symm i) x).card = T.card := by
      refine Finset.card_bij (fun i _ ↦ e.symm i) (fun i hi ↦ ?_)
        (fun _ _ _ _ h ↦ e.symm.injective h) (fun c hc ↦ ?_)
      · rcases Finset.mem_filter.mp hi with ⟨hiC, habs⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨i, hiC, rfl⟩, habs⟩
      · rcases Finset.mem_filter.mp hc with ⟨hcS, habs⟩
        rcases Finset.mem_image.mp hcS with ⟨i, hiC, rfl⟩
        exact ⟨i, Finset.mem_filter.mpr ⟨hiC, habs⟩, rfl⟩
    have hGR_eq : fZ x ω = ((GoodIdx x ∩ Raw).card : ℝ) := by
      have h1 : GoodIdx x ∩ Raw = (GoodIdx x).filter fun i ↦ ω i = true := by
        ext i; simp [Raw]
      rw [h1]
      simp [fZ, Finset.sum_boole]
    have hGR_ge : (c₀ * β / 2) * (m : ℝ) ≤ ((GoodIdx x ∩ Raw).card : ℝ) := by
      have hlt := not_le.mp (hω (some (some x)) (Finset.mem_univ _))
      have hlow : ((GoodIdx x).card : ℝ) * p / 2 < fZ x ω := by
        have := (abs_lt.mp hlt).1; linarith
      have hμ_ge : c₀ * β * (m : ℝ) ≤ ((GoodIdx x).card : ℝ) * p := by
        have h1 := mul_le_mul_of_nonneg_right (hGood_card x) hp0
        have h2 : c₀ * (m : ℝ) ^ (k * k) * p = c₀ * β * (m : ℝ) := by
          dsimp only [p]
          conv_lhs => arg 1; arg 2; rw [hkk1, pow_succ]
          field_simp [(pow_pos hm_pos (k * k - 1)).ne']
        linarith
      linarith [hGR_eq]
    have hsdiff_ge : ((GoodIdx x ∩ Raw).card : ℝ) - (Drop.card : ℝ) ≤
        (((GoodIdx x ∩ Raw) \ Drop).card : ℝ) := by
      have h1 : (GoodIdx x ∩ Raw).card ≤ ((GoodIdx x ∩ Raw) \ Drop).card + Drop.card := by
        have := Finset.card_sdiff_add_card_inter (GoodIdx x ∩ Raw) Drop
        have := Finset.card_le_card (Finset.inter_subset_right (s₁ := GoodIdx x ∩ Raw) (s₂ := Drop))
        omega
      have hR : ((GoodIdx x ∩ Raw).card : ℝ) ≤
          (((GoodIdx x ∩ Raw) \ Drop).card : ℝ) + (Drop.card : ℝ) := by exact_mod_cast h1
      linarith
    have hmono : (((GoodIdx x ∩ Raw) \ Drop).card : ℝ) ≤ (T.card : ℝ) := by
      rw [← hbij]; exact_mod_cast Finset.card_le_card hsub
    have hβm : 5 * (k : ℝ) ^ 3 * β ^ 2 * (m : ℝ) ≤ (c₀ * β / 4) * (m : ℝ) := by
      have := mul_le_mul_of_nonneg_right h5k3β (mul_nonneg hβ_pos.le (Nat.cast_nonneg m))
      linarith
    have hDrop_lt : (Drop.card : ℝ) < 5 * (k : ℝ) ^ 3 * β ^ 2 * (m : ℝ) := hBadDrop
    dsimp only [γ_abs]
    linarith

end VertexAbsorber

public section

section SpanningFactors

/-- **Spanning multipartite `K_k`-factor theorem** (`2 ≤ k`) above minimum cross-degree
`(1 - 1 / (k + 1) + α) m`. -/
theorem exists_clique_factor_of_multipartiteMinDegree {k : ℕ} (hk : 2 ≤ k)
    {α : ℝ} (hα : 0 < α) :
    ∃ N₀ : ℕ, ∀ {m : ℕ}, N₀ ≤ m →
      ∀ (G : SimpleGraph (Fin k × Fin m)) [DecidableRel G.Adj],
        (1 - 1 / ((k + 1 : ℕ) : ℝ) + α) * (m : ℝ) ≤
          (G.multipartiteMinDegree (multipartitePart k m) : ℝ) →
        ∃ π : Fin k → Equiv.Perm (Fin m), IsSpanningCliqueFactor G π := by
  let γ_A : ℝ := min (α / 2) (1 / 2)
  have hγA_pos : 0 < γ_A := lt_min (by linarith) (by norm_num)
  have hγA_le_α : γ_A ≤ α / 2 := min_le_left _ _
  have hγA_half : γ_A ≤ 1 / 2 := min_le_right _ _
  obtain ⟨γ_abs, N_abs, hγabs_pos, habs⟩ := exists_vertex_clique_absorber hk hα hγA_pos
  obtain ⟨N_tile, htile⟩ := exists_almost_spanning_clique_tiling hk (α := α / 2) (γ := γ_abs)
    (by linarith) hγabs_pos
  let N₀ : ℕ := max N_abs (2 * N_tile + 2)
  refine ⟨N₀, fun {m} hm G _ hmin ↦ ?_⟩
  classical
  obtain ⟨S, hS_card, hS_valid, hS_disj, hS_abs⟩ := habs ((le_max_left _ _).trans hm) G hmin
  let A (col : Fin k) : Finset (Fin m) :=
    S.biUnion fun c ↦ Finset.univ.image fun r : Fin k ↦ c r col
  have hA_card : ∀ col : Fin k, (A col).card = k * S.card := fun col ↦ by
    rw [Finset.card_biUnion]
    · have hrow : ∀ c ∈ S, (Finset.univ.image fun r : Fin k ↦ c r col).card = k := fun c hc ↦ by
        rw [Finset.card_image_of_injective _ (fun r₁ r₂ heq ↦ by
          by_contra hne; exact (hS_valid c hc).1 col r₁ r₂ hne heq),
          Finset.card_univ, Fintype.card_fin]
      rw [Finset.sum_congr rfl hrow, Finset.sum_const, smul_eq_mul, mul_comm]
    · intro c₁ hc₁ c₂ hc₂ hne
      refine Finset.disjoint_left.mpr fun v hv1 hv2 ↦ ?_
      rcases Finset.mem_image.mp hv1 with ⟨r₁, _, rfl⟩
      rcases Finset.mem_image.mp hv2 with ⟨r₂, _, heq⟩
      exact hS_disj c₁ hc₁ c₂ hc₂ hne ⟨col, r₁, r₂, heq.symm⟩
  have hkS_le : k * S.card ≤ m / 2 := by
    have hR : ((k * S.card : ℕ) : ℝ) ≤ (1 / 2) * (m : ℝ) :=
      hS_card.trans (mul_le_mul_of_nonneg_right hγA_half (Nat.cast_nonneg m))
    have h2 : 2 * (k * S.card) ≤ m := by
      have hcast : ((2 * (k * S.card) : ℕ) : ℝ) = 2 * ((k * S.card : ℕ) : ℝ) := by
        rw [Nat.cast_mul]; norm_num
      have : ((2 * (k * S.card) : ℕ) : ℝ) ≤ (m : ℝ) := by linarith
      exact_mod_cast this
    omega
  let m' : ℕ := m - k * S.card
  have hm'_ge : N_tile ≤ m' := by
    have : 2 * N_tile + 2 ≤ m := (le_max_right _ _).trans hm
    omega
  have hm'_pos : 1 ≤ m' := by
    have : 2 * N_tile + 2 ≤ m := (le_max_right _ _).trans hm
    omega
  have hRem_card : ∀ col : Fin k, (Finset.univ \ A col).card = m' := fun col ↦ by
    have hsd := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ (A col))
    rw [Finset.card_univ, Fintype.card_fin, hA_card col] at hsd
    omega
  let emb (col : Fin k) : Fin m' ≃ {v : Fin m // v ∈ Finset.univ \ A col} :=
    ((Finset.univ \ A col).equivFinOfCardEq (hRem_card col)).symm
  let G' : SimpleGraph (Fin k × Fin m') := {
    Adj u v := G.Adj (u.1, (emb u.1 u.2).1) (v.1, (emb v.1 v.2).1)
    symm := ⟨fun _ _ h ↦ h.symm⟩
    loopless := ⟨fun _ h ↦ G.loopless.irrefl _ h⟩
  }
  have hG'_min : (1 - 1 / (k : ℝ) + α / 2) * (m' : ℝ) ≤
      (G'.multipartiteMinDegree (multipartitePart k m') : ℝ) := by
    refine real_le_multipartiteMinDegree_factor hk hm'_pos G' fun i j hij u hu ↦ ?_
    rcases u with ⟨i', x'⟩
    have hi' : i' = i := mem_multipartitePart_iff.mp hu
    subst i'
    have horig := crossDegree_ge_of_real_minDegree hmin hij (emb i x').1
    have hdeg_le : G.crossDegree (multipartitePart k m j) (i, (emb i x').1) ≤
        G'.crossDegree (multipartitePart k m' j) (i, x') + k * S.card := by
      have hcov : G.crossNeighbors (multipartitePart k m j) (i, (emb i x').1) ⊆
          ((G'.crossNeighbors (multipartitePart k m' j) (i, x')).image
            fun w ↦ (j, (emb j w.2).1)) ∪ ((A j).image fun v ↦ (j, v)) := by
        intro w hw
        rcases (G.mem_crossNeighbors_iff _ _ _).mp hw with ⟨hwP, hadj⟩
        rcases w with ⟨j', v⟩
        have hj' : j' = j := mem_multipartitePart_iff.mp hwP
        subst j'
        by_cases hvA : v ∈ A j
        · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨v, hvA, rfl⟩)
        · have hvR : v ∈ Finset.univ \ A j := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hvA⟩
          let y' : Fin m' := (emb j).symm ⟨v, hvR⟩
          have hy'_eq : (emb j y').1 = v := congrArg Subtype.val ((emb j).apply_symm_apply ⟨v, hvR⟩)
          refine Finset.mem_union_left _ (Finset.mem_image.mpr ⟨(j, y'), ?_, by simp [hy'_eq]⟩)
          exact (G'.mem_crossNeighbors_iff _ _ _).mpr
            ⟨mem_multipartitePart_iff.mpr rfl, by simpa [G', hy'_eq] using hadj⟩
      rw [crossDegree_def, crossDegree_def]
      calc (G.crossNeighbors (multipartitePart k m j) (i, (emb i x').1)).card
          ≤ (((G'.crossNeighbors (multipartitePart k m' j) (i, x')).image
              fun w ↦ (j, (emb j w.2).1)) ∪ ((A j).image fun v ↦ (j, v))).card :=
            Finset.card_le_card hcov
        _ ≤ ((G'.crossNeighbors (multipartitePart k m' j) (i, x')).image
              fun w ↦ (j, (emb j w.2).1)).card + ((A j).image fun v ↦ (j, v)).card :=
            Finset.card_union_le _ _
        _ ≤ (G'.crossNeighbors (multipartitePart k m' j) (i, x')).card + (A j).card :=
            Nat.add_le_add Finset.card_image_le Finset.card_image_le
        _ = (G'.crossNeighbors (multipartitePart k m' j) (i, x')).card + k * S.card := by
            rw [hA_card j]
    have hdegR : (G.crossDegree (multipartitePart k m j) (i, (emb i x').1) : ℝ) ≤
        (G'.crossDegree (multipartitePart k m' j) (i, x') : ℝ) + ((k * S.card : ℕ) : ℝ) := by
      exact_mod_cast hdeg_le
    have hinv_lt : (1 : ℝ) / ((k + 1 : ℕ) : ℝ) ≤ 1 / (k : ℝ) :=
      one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.le_succ k)
    have hcoeff : (1 - 1 / (k : ℝ) + α / 2) * (m' : ℝ) ≤
        (1 - 1 / ((k + 1 : ℕ) : ℝ) + α) * (m : ℝ) - γ_A * (m : ℝ) := by
      have hm'_le : (m' : ℝ) ≤ (m : ℝ) := by exact_mod_cast Nat.sub_le m (k * S.card)
      have h1 : (1 - 1 / (k : ℝ) + α / 2) * (m' : ℝ) ≤
          (1 - 1 / (k : ℝ) + α / 2) * (m : ℝ) := by
        have hpos : 0 ≤ 1 - 1 / (k : ℝ) + α / 2 := by
          have : (1 : ℝ) / (k : ℝ) ≤ 1 := div_le_one_of_le₀
            (by exact_mod_cast (by omega : 1 ≤ k)) (by positivity)
          linarith
        exact mul_le_mul_of_nonneg_left hm'_le hpos
      have h2 : (1 - 1 / (k : ℝ) + α / 2) * (m : ℝ) ≤
          (1 - 1 / ((k + 1 : ℕ) : ℝ) + α - γ_A) * (m : ℝ) :=
        mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg m)
      linarith
    linarith
  obtain ⟨t, f', ht_le, hrem_le, hf'_disj, hf'_adj⟩ := htile hm'_ge G' hG'_min
  let u : ℕ := m' - t
  have hu_le : (u : ℝ) ≤ γ_abs * (m : ℝ) := by
    have hm'_le : (m' : ℝ) ≤ (m : ℝ) := by exact_mod_cast Nat.sub_le m (k * S.card)
    exact hrem_le.trans (mul_le_mul_of_nonneg_left hm'_le hγabs_pos.le)
  let Tiled (col : Fin k) : Finset (Fin m') := Finset.univ.image fun a : Fin t ↦ f' a col
  have hTiled_card : ∀ col, (Tiled col).card = t := fun col ↦ by
    rw [Finset.card_image_of_injective _ (fun a b h ↦ by
      by_contra hne; exact hf'_disj a b hne col h), Finset.card_univ, Fintype.card_fin]
  have hLeft_card : ∀ col, (Finset.univ \ Tiled col).card = u := fun col ↦ by
    have hsd := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ (Tiled col))
    rw [Finset.card_univ, Fintype.card_fin, hTiled_card col] at hsd
    dsimp only [u]; omega
  let leftEmb (col : Fin k) : Fin u ≃ {x' : Fin m' // x' ∈ Finset.univ \ Tiled col} :=
    ((Finset.univ \ Tiled col).equivFinOfCardEq (hLeft_card col)).symm
  let xTuple (a : Fin u) (col : Fin k) : Fin m := (emb col (leftEmb col a).1).1
  have hmatch : ∀ (n : ℕ) (hn : n ≤ u),
      ∃ φ : Fin n → Fin k → Fin k → Fin m,
        (∀ a : Fin n, φ a ∈ S ∧ ArrayAbsorbs G (φ a) (xTuple ⟨a.1, lt_of_lt_of_le a.2 hn⟩)) ∧
        Function.Injective φ := by
    intro n
    induction n with
    | zero => intro _; exact ⟨Fin.elim0, fun a ↦ Fin.elim0 a, fun a ↦ Fin.elim0 a⟩
    | succ n ih =>
      intro hn
      obtain ⟨φ₀, hφ₀_abs, hφ₀_inj⟩ := ih (by omega)
      let UsedS : Finset (Fin k → Fin k → Fin m) := Finset.univ.image φ₀
      obtain ⟨Cand, hCand_sub, hCand_abs, hCand_card⟩ := hS_abs (xTuple ⟨n, by omega⟩)
      have hUsed_lt : UsedS.card < Cand.card := by
        have h1 : (UsedS.card : ℝ) ≤ (n : ℝ) := by
          have : UsedS.card ≤ n := Finset.card_image_le.trans (by simp)
          exact_mod_cast this
        have h2 : (n : ℝ) < (u : ℝ) := by exact_mod_cast (by omega : n < u)
        have hltR : (UsedS.card : ℝ) < (Cand.card : ℝ) := by linarith
        exact_mod_cast hltR
      obtain ⟨c_new, hc_mem⟩ := Finset.card_pos.mp (by
        have hsd := Finset.card_sdiff_add_card_inter Cand UsedS
        have hinter : (Cand ∩ UsedS).card ≤ UsedS.card :=
          Finset.card_le_card Finset.inter_subset_right
        omega : 0 < (Cand \ UsedS).card)
      rcases Finset.mem_sdiff.mp hc_mem with ⟨hc_cand, hc_not⟩
      refine ⟨Fin.snoc φ₀ c_new, fun a ↦ ?_, fun a b hab ↦ ?_⟩
      · refine Fin.lastCases ?_ ?_ a
        · simpa using ⟨hCand_sub hc_cand, hCand_abs c_new hc_cand⟩
        · intro a'; simpa using hφ₀_abs a'
      · revert hab
        refine Fin.lastCases ?_ ?_ a
        · refine Fin.lastCases (fun _ ↦ rfl) (fun b' hab' ↦ ?_) b
          simp only [Fin.snoc_last, Fin.snoc_castSucc] at hab'
          exact absurd (hab' ▸ Finset.mem_image.mpr ⟨b', Finset.mem_univ _, rfl⟩) hc_not
        · intro a'
          refine Fin.lastCases (fun hab' ↦ ?_) (fun b' hab' ↦ ?_) b
          · simp only [Fin.snoc_last, Fin.snoc_castSucc] at hab'
            exact absurd (hab'.symm ▸ Finset.mem_image.mpr ⟨a', Finset.mem_univ _, rfl⟩) hc_not
          · simp only [Fin.snoc_castSucc] at hab'
            exact congrArg Fin.castSucc (hφ₀_inj hab')
  obtain ⟨φ, hφ_abs, hφ_inj⟩ := hmatch u le_rfl
  let MatchedS : Finset (Fin k → Fin k → Fin m) := Finset.univ.image φ
  have hMatched_sub : MatchedS ⊆ S := fun c hc ↦ by
    rcases Finset.mem_image.mp hc with ⟨a, _, rfl⟩
    exact (hφ_abs a).1
  have hMatched_card : MatchedS.card = u := by
    rw [Finset.card_image_of_injective _ hφ_inj, Finset.card_univ, Fintype.card_fin]
  let UnmatchedS : Finset (Fin k → Fin k → Fin m) := S \ MatchedS
  let s_un : ℕ := UnmatchedS.card
  have hUn_card : s_un + u = S.card := by
    have := Finset.card_sdiff_add_card_eq_card hMatched_sub
    rw [hMatched_card] at this
    exact this
  let unEmb : Fin s_un ≃ {c // c ∈ UnmatchedS} := (UnmatchedS.equivFinOfCardEq rfl).symm
  let cliques1 : List (Fin k → Fin m) :=
    List.ofFn fun a : Fin t ↦ fun col ↦ (emb col (f' a col)).1
  let cliques2 : List (Fin k → Fin m) :=
    List.ofFn fun a : Fin u ↦ fun col ↦ φ a col col
  let cliques3 : List (Fin k → Fin m) :=
    List.ofFn fun idx : Fin (u * k) ↦
      let p := finProdFinEquiv.symm idx
      fun col ↦ if col = p.2 then xTuple p.1 col else φ p.1 p.2 col
  let cliques4 : List (Fin k → Fin m) :=
    List.ofFn fun idx : Fin (s_un * k) ↦
      let p := finProdFinEquiv.symm idx
      fun col ↦ (unEmb p.1).1 p.2 col
  let allCliques : List (Fin k → Fin m) := cliques1 ++ cliques2 ++ cliques3 ++ cliques4
  have hlen : allCliques.length = m := by
    have h1 : cliques1.length = t := by simp [cliques1]
    have h2 : cliques2.length = u := by simp [cliques2]
    have h3 : cliques3.length = u * k := by simp [cliques3]
    have h4 : cliques4.length = s_un * k := by simp [cliques4]
    have hsum : t + u + u * k + s_un * k = m := by
      have htu : t + u = m' := by omega
      have hsu : (u + s_un) * k = k * S.card := by
        rw [Nat.add_comm u s_un, hUn_card, mul_comm]
      have hm'eq : m' + k * S.card = m := Nat.sub_add_cancel (by omega)
      nlinarith
    simp only [allCliques, List.length_append, h1, h2, h3, h4]
    exact hsum
  have hall_adj : ∀ q ∈ allCliques, ∀ i j : Fin k, i ≠ j → G.Adj (i, q i) (j, q j) := by
    intro q hq i j hij
    simp only [allCliques, List.mem_append, cliques1, cliques2, cliques3, cliques4,
      List.mem_ofFn] at hq
    rcases hq with (((⟨a, rfl⟩ | ⟨a, rfl⟩) | ⟨idx, rfl⟩) | ⟨idx, rfl⟩)
    · exact hf'_adj a i j hij
    · exact (hφ_abs a).2.1.2.2 i j hij
    · let p := finProdFinEquiv.symm idx
      change G.Adj (i, if i = p.2 then xTuple p.1 i else φ p.1 p.2 i)
        (j, if j = p.2 then xTuple p.1 j else φ p.1 p.2 j)
      by_cases hi : i = p.2
      · have hjne : j ≠ p.2 := fun hj ↦ hij (hi.trans hj.symm)
        simp only [hi, hjne, ↓reduceIte]
        exact (hφ_abs p.1).2.2 p.2 j hjne.symm
      · by_cases hj : j = p.2
        · simp only [hi, hj, ↓reduceIte]
          exact ((hφ_abs p.1).2.2 p.2 i (Ne.symm hi)).symm
        · simp only [hi, hj, ↓reduceIte]
          exact (hφ_abs p.1).2.1.2.1 p.2 i j hij
    · let p := finProdFinEquiv.symm idx
      exact (hS_valid (unEmb p.1).1 (Finset.mem_sdiff.mp (unEmb p.1).2).1).2.1 p.2 i j hij
  have hsurj_col : ∀ col : Fin k, ∀ v : Fin m, ∃ q ∈ allCliques, q col = v := fun col v ↦ by
    by_cases hvA : v ∈ A col
    · rcases Finset.mem_biUnion.mp hvA with ⟨c, hcS, hv_img⟩
      rcases Finset.mem_image.mp hv_img with ⟨r, _, rfl⟩
      by_cases hcM : c ∈ MatchedS
      · rcases Finset.mem_image.mp hcM with ⟨a, _, rfl⟩
        by_cases hrc : col = r
        · subst hrc
          refine ⟨fun col' ↦ φ a col' col', ?_, rfl⟩
          simp [allCliques, cliques2]
        · refine ⟨fun col' ↦ if col' = r then xTuple a col' else φ a r col', ?_, by simp [hrc]⟩
          simp only [allCliques, List.mem_append, cliques3, List.mem_ofFn]
          exact Or.inl (Or.inr ⟨finProdFinEquiv (a, r), by simp⟩)
      · have hcU : c ∈ UnmatchedS := Finset.mem_sdiff.mpr ⟨hcS, hcM⟩
        let idx : Fin s_un := unEmb.symm ⟨c, hcU⟩
        have hidx : (unEmb idx).1 = c := congrArg Subtype.val (unEmb.apply_symm_apply ⟨c, hcU⟩)
        refine ⟨fun col' ↦ (unEmb idx).1 r col', ?_, by rw [hidx]⟩
        simp only [allCliques, List.mem_append, cliques4, List.mem_ofFn]
        exact Or.inr ⟨finProdFinEquiv (idx, r), by simp⟩
    · have hvR : v ∈ Finset.univ \ A col := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hvA⟩
      let x' : Fin m' := (emb col).symm ⟨v, hvR⟩
      have hx' : (emb col x').1 = v := congrArg Subtype.val ((emb col).apply_symm_apply ⟨v, hvR⟩)
      by_cases hxT : x' ∈ Tiled col
      · rcases Finset.mem_image.mp hxT with ⟨a, _, ha⟩
        refine ⟨fun col' ↦ (emb col' (f' a col')).1, ?_, by dsimp only; rw [ha, hx']⟩
        simp [allCliques, cliques1]
      · have hxL : x' ∈ Finset.univ \ Tiled col := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hxT⟩
        let a : Fin u := (leftEmb col).symm ⟨x', hxL⟩
        have ha : (leftEmb col a).1 = x' :=
          congrArg Subtype.val ((leftEmb col).apply_symm_apply ⟨x', hxL⟩)
        refine ⟨fun col' ↦ if col' = col then xTuple a col' else φ a col col', ?_, by
          simp [xTuple, ha, hx']⟩
        simp only [allCliques, List.mem_append, cliques3, List.mem_ofFn]
        exact Or.inl (Or.inr ⟨finProdFinEquiv (a, col), by simp⟩)
  let toClique (idx : Fin m) : Fin k → Fin m := allCliques.get (idx.cast hlen.symm)
  have hbij_col : ∀ col : Fin k, Function.Bijective fun idx : Fin m ↦ toClique idx col := fun col ↦
    Finite.surjective_iff_bijective.mp fun v ↦ by
      rcases hsurj_col col v with ⟨q, hq, hqv⟩
      rcases List.mem_iff_get.mp hq with ⟨i, rfl⟩
      exact ⟨i.cast hlen, by simpa [toClique] using hqv⟩
  let π : Fin k → Equiv.Perm (Fin m) := fun col ↦ Equiv.ofBijective _ (hbij_col col)
  refine ⟨π, fun t i j hij ↦ ?_⟩
  exact hall_adj (toClique t) (List.get_mem _ _) i j hij

/-- **Greedy extraction of `T ≤ (α / 2) m` pairwise edge-disjoint spanning `K_k`-factors** above
minimum cross-degree `(1 - 1 / (k + 1) + α) m`. -/
theorem exists_many_edgeDisjoint_clique_factors {k : ℕ} (hk : 2 ≤ k)
    {α : ℝ} (hα : 0 < α) :
    ∃ N₀ : ℕ, ∀ {m : ℕ}, N₀ ≤ m →
      ∀ (G : SimpleGraph (Fin k × Fin m)) [DecidableRel G.Adj],
        (1 - 1 / ((k + 1 : ℕ) : ℝ) + α) * (m : ℝ) ≤
          (G.multipartiteMinDegree (multipartitePart k m) : ℝ) →
        ∀ T : ℕ, (T : ℝ) ≤ (α / 2) * (m : ℝ) →
          ∃ π : Fin T → Fin k → Equiv.Perm (Fin m),
            (∀ t, IsSpanningCliqueFactor G (π t)) ∧
            (∀ t₁ t₂, t₁ ≠ t₂ → Disjoint (factorGraph (π t₁)) (factorGraph (π t₂))) := by
  obtain ⟨N₁, hfac⟩ := exists_clique_factor_of_multipartiteMinDegree hk (α := α / 2) (by linarith)
  refine ⟨max N₁ 1, fun {m} hm G _ hmin T ↦ ?_⟩
  have hmN : N₁ ≤ m := (le_max_left _ _).trans hm
  have hm1 : 1 ≤ m := (le_max_right _ _).trans hm
  induction T with
  | zero =>
    intro _
    exact ⟨Fin.elim0, fun t ↦ Fin.elim0 t, fun t ↦ Fin.elim0 t⟩
  | succ T ih =>
    intro hT
    classical
    have hT_le : (T : ℝ) ≤ (α / 2) * (m : ℝ) := by
      have : (T : ℝ) ≤ ((T + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ T
      linarith
    obtain ⟨π₀, hπ₀_fac, hπ₀_disj⟩ := ih hT_le
    let H : SimpleGraph (Fin k × Fin m) := Finset.univ.sup fun t : Fin T ↦ factorGraph (π₀ t)
    have hH_le : H ≤ G :=
      Finset.sup_le fun t _ ↦ factorGraph_le_iff.mpr (hπ₀_fac t)
    have hH_deg : ∀ (i j : Fin k), i ≠ j → ∀ v ∈ multipartitePart k m i,
        H.crossDegree (multipartitePart k m j) v = T := fun i j hij v hv ↦ by
      have hind : ∀ s : Finset (Fin T),
          (s.sup fun t ↦ factorGraph (π₀ t)).crossDegree (multipartitePart k m j) v = s.card := by
        intro s
        induction s using Finset.induction with
        | empty =>
          simp only [Finset.sup_empty, Finset.card_empty, crossDegree_def]
          have hempty : (⊥ : SimpleGraph (Fin k × Fin m)).crossNeighbors
              (multipartitePart k m j) v = ∅ := by
            ext w; simp [mem_crossNeighbors_iff]
          rw [hempty, Finset.card_empty]
        | insert a s ha ihs =>
          rw [Finset.sup_insert, Finset.card_insert_of_notMem ha]
          have hdisj : Disjoint (factorGraph (π₀ a)) (s.sup fun t ↦ factorGraph (π₀ t)) := by
            rw [disjoint_iff_not_adj]
            intro u w ⟨h1, h2⟩
            rw [finsetSup_adj] at h2
            rcases h2 with ⟨b, hb, h2b⟩
            have hab : a ≠ b := fun h ↦ ha (h ▸ hb)
            exact (disjoint_iff_not_adj.mp (hπ₀_disj a b hab)) u w ⟨h1, h2b⟩
          have hcd := crossDegree_sup_of_disjoint hdisj (multipartitePart k m j) v
          convert hcd.trans (by rw [factorGraph_crossDegree (π₀ a) hij hv, ihs, add_comm])
      simpa [H] using hind Finset.univ
    let G' : SimpleGraph (Fin k × Fin m) := G \ H
    have hG'_min : (1 - 1 / ((k + 1 : ℕ) : ℝ) + α / 2) * (m : ℝ) ≤
        (G'.multipartiteMinDegree (multipartitePart k m) : ℝ) := by
      refine real_le_multipartiteMinDegree_factor hk hm1 G' fun i j hij v hv ↦ ?_
      have hdeg := crossDegree_ge_of_real_minDegree hmin hij v.2
      have hveq : (i, v.2) = v := Prod.ext (mem_multipartitePart_iff.mp hv).symm rfl
      rw [hveq] at hdeg
      have hsdiff := crossDegree_sdiff_of_le hH_le (multipartitePart k m j) v
      rw [hH_deg i j hij v hv] at hsdiff
      have hH_le_deg : T ≤ G.crossDegree (multipartitePart k m j) v := by
        have hleR : (T : ℝ) ≤ (G.crossDegree (multipartitePart k m j) v : ℝ) := by
          have : 0 ≤ 1 - 1 / ((k + 1 : ℕ) : ℝ) := by
            have : (1 : ℝ) / ((k + 1 : ℕ) : ℝ) ≤ 1 :=
              div_le_one_of_le₀ (by exact_mod_cast (by omega : 1 ≤ k + 1)) (by positivity)
            linarith
          nlinarith
        exact_mod_cast hleR
      have hsdiffR : (G'.crossDegree (multipartitePart k m j) v : ℝ) =
          (G.crossDegree (multipartitePart k m j) v : ℝ) - (T : ℝ) := by
        have : G'.crossDegree (multipartitePart k m j) v + T =
            G.crossDegree (multipartitePart k m j) v := by
          rw [hsdiff]; exact Nat.sub_add_cancel hH_le_deg
        have hR : (G'.crossDegree (multipartitePart k m j) v : ℝ) + (T : ℝ) =
            (G.crossDegree (multipartitePart k m j) v : ℝ) := by exact_mod_cast this
        linarith
      linarith
    obtain ⟨π_new, hπ_new⟩ := hfac hmN G' hG'_min
    have hnew_le : factorGraph π_new ≤ G \ H := factorGraph_le_iff.mpr hπ_new
    refine ⟨Fin.snoc π₀ π_new, fun t ↦ ?_, fun t₁ t₂ hne ↦ ?_⟩
    · refine Fin.lastCases ?_ ?_ t
      · simp only [Fin.snoc_last]
        exact factorGraph_le_iff.mp (hnew_le.trans sdiff_le)
      · intro t'; simpa using hπ₀_fac t'
    · revert hne
      refine Fin.lastCases ?_ ?_ t₁
      · refine Fin.lastCases (fun h ↦ absurd rfl h) (fun t₂' _ ↦ ?_) t₂
        simp only [Fin.snoc_last, Fin.snoc_castSucc]
        rw [disjoint_iff_not_adj]
        intro u v ⟨h1, h2⟩
        have h1' := hnew_le h1
        exact h1'.2 (finsetSup_adj Finset.univ (fun t ↦ factorGraph (π₀ t)) u v |>.mpr
          ⟨t₂', Finset.mem_univ _, h2⟩)
      · intro t₁'
        refine Fin.lastCases (fun _ ↦ ?_) (fun t₂' hne' ↦ ?_) t₂
        · simp only [Fin.snoc_last, Fin.snoc_castSucc]
          rw [disjoint_iff_not_adj]
          intro u v ⟨h1, h2⟩
          have h2' := hnew_le h2
          exact h2'.2 (finsetSup_adj Finset.univ (fun t ↦ factorGraph (π₀ t)) u v |>.mpr
            ⟨t₁', Finset.mem_univ _, h1⟩)
        · simp only [Fin.snoc_castSucc]
          exact hπ₀_disj t₁' t₂' (fun h ↦ hne' (congrArg Fin.castSucc h))

end SpanningFactors

end

end SimpleGraph
