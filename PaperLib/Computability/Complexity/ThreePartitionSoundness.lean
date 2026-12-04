module

public import PaperLib.Computability.Complexity.ThreePartitionDecode

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import all PaperLib.Computability.Complexity.ThreePartitionReduction
import all PaperLib.Computability.Complexity.ThreePartitionDecode

/-!
# Soundness of the 3-SAT to Restricted 3-Partition Reduction

Proves soundness of `Computability.threeSATToRestrictedThreePartition`: if the reduced list
belongs to `restrictedThreePartitionLanguage`, then the input `ThreeSATInstance` belongs to
`threeSATLanguage`.

## Main declarations

- `Computability.threeSATToRestrictedThreePartition_sound`: soundness of the closed-form reduction
  from `threeSATLanguage` to `restrictedThreePartitionLanguage`.
-/

public section

namespace Computability

/-! ### Section 1: Low-Digit Parity and Vertex-Chunk Uniqueness -/

private lemma mod_twenty_lItem (V m c t : ℕ) (b : Bool) :
    lItem V m c t b % 20 = if b then 2 else if c = 0 then 4 else 1 := by
  rw [lItem_def, digitPack_def]
  set d0v := if b then 2 else if c = 0 then 4 else 1
  have hd0 : d0v < 20 := by dsimp [d0v]; split_ifs <;> omega
  have hf : clsVal c * (20 * (15 * m + 5) * (15 * m ^ 2 + 5) * (10 * V + 5) * (10 * V ^ 2 + 5)) +
      2 * V ^ 2 * (20 * (15 * m + 5) * (15 * m ^ 2 + 5) * (10 * V + 5)) +
      2 * V * (20 * (15 * m + 5) * (15 * m ^ 2 + 5)) +
      (if c < 2 then 3 * m ^ 2 + (t + 1) ^ 2 else 3 * m ^ 2 - 2 * (t + 1) ^ 2) *
        (20 * (15 * m + 5)) +
      (if c < 2 then 3 * m + (t + 1) else 3 * m - 2 * (t + 1)) * 20 + d0v =
      d0v + 20 * ((if c < 2 then 3 * m + (t + 1) else 3 * m - 2 * (t + 1)) +
        (15 * m + 5) * ((if c < 2 then 3 * m ^ 2 + (t + 1) ^ 2
          else 3 * m ^ 2 - 2 * (t + 1) ^ 2) +
        (15 * m ^ 2 + 5) * (2 * V + (10 * V + 5) * (2 * V ^ 2 + (10 * V ^ 2 + 5) * clsVal c)))) :=
    by ring
  rw [hf, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hd0]

private lemma mod_twenty_p0 (V m c u dt : ℕ) (hdt : dt < 20) :
    pItem0 V m c u dt % 20 = dt := by
  rw [pItem0_def, digitPack_def]
  have hf : clsVal (if c = 0 then 1 else 0) * (20 * (15 * m + 5) * (15 * m ^ 2 + 5) *
      (10 * V + 5) * (10 * V ^ 2 + 5)) +
      (2 * V ^ 2 + (u + 1) ^ 2) * (20 * (15 * m + 5) * (15 * m ^ 2 + 5) * (10 * V + 5)) +
      (2 * V + (u + 1)) * (20 * (15 * m + 5) * (15 * m ^ 2 + 5)) +
      3 * m ^ 2 * (20 * (15 * m + 5)) + 3 * m * 20 + dt =
      dt + 20 * (3 * m + (15 * m + 5) * (3 * m ^ 2 + (15 * m ^ 2 + 5) *
        ((2 * V + (u + 1)) + (10 * V + 5) *
          ((2 * V ^ 2 + (u + 1) ^ 2) + (10 * V ^ 2 + 5) * clsVal (if c = 0 then 1 else 0))))) :=
    by ring
  rw [hf, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hdt]

private lemma mod_twenty_pDiff (V m c u e0 e1 dt : ℕ) (hdt : dt < 20) :
    pItemDiff V m c u e0 e1 dt % 20 = dt := by
  rw [pItemDiff_def, digitPack_def]
  have hf : clsVal (if c = 0 then 1 else 0) * (20 * (15 * m + 5) * (15 * m ^ 2 + 5) *
      (10 * V + 5) * (10 * V ^ 2 + 5)) +
      (2 * V ^ 2 + (u + 1) ^ 2) * (20 * (15 * m + 5) * (15 * m ^ 2 + 5) * (10 * V + 5)) +
      (2 * V + (u + 1)) * (20 * (15 * m + 5) * (15 * m ^ 2 + 5)) +
      (if c < 2 then 3 * m ^ 2 + (e0 + 1) ^ 2 - (e1 + 1) ^ 2
        else 3 * m ^ 2 + 2 * (e1 + 1) ^ 2 - 2 * (e0 + 1) ^ 2) * (20 * (15 * m + 5)) +
      (if c < 2 then 3 * m + (e0 + 1) - (e1 + 1)
        else 3 * m + 2 * (e1 + 1) - 2 * (e0 + 1)) * 20 + dt =
      dt + 20 * ((if c < 2 then 3 * m + (e0 + 1) - (e1 + 1)
          else 3 * m + 2 * (e1 + 1) - 2 * (e0 + 1)) +
        (15 * m + 5) * ((if c < 2 then 3 * m ^ 2 + (e0 + 1) ^ 2 - (e1 + 1) ^ 2
          else 3 * m ^ 2 + 2 * (e1 + 1) ^ 2 - 2 * (e0 + 1) ^ 2) +
        (15 * m ^ 2 + 5) * ((2 * V + (u + 1)) + (10 * V + 5) *
          ((2 * V ^ 2 + (u + 1) ^ 2) + (10 * V ^ 2 + 5) * clsVal (if c = 0 then 1 else 0))))) :=
    by ring
  rw [hf, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hdt]

private lemma mod_twenty_qItem (V m c u e dt : ℕ) (hdt : dt < 20) :
    qItem V m c u e dt % 20 = dt := by
  rw [qItem_def, digitPack_def]
  have hf : clsVal (if c = 2 then 1 else 2) * (20 * (15 * m + 5) * (15 * m ^ 2 + 5) *
      (10 * V + 5) * (10 * V ^ 2 + 5)) +
      (2 * V ^ 2 - (u + 1) ^ 2) * (20 * (15 * m + 5) * (15 * m ^ 2 + 5) * (10 * V + 5)) +
      (2 * V - (u + 1)) * (20 * (15 * m + 5) * (15 * m ^ 2 + 5)) +
      (if c < 2 then 3 * m ^ 2 - (e + 1) ^ 2 else 3 * m ^ 2 + 2 * (e + 1) ^ 2) *
        (20 * (15 * m + 5)) +
      (if c < 2 then 3 * m - (e + 1) else 3 * m + 2 * (e + 1)) * 20 + dt =
      dt + 20 * ((if c < 2 then 3 * m - (e + 1) else 3 * m + 2 * (e + 1)) +
        (15 * m + 5) * ((if c < 2 then 3 * m ^ 2 - (e + 1) ^ 2
          else 3 * m ^ 2 + 2 * (e + 1) ^ 2) +
        (15 * m ^ 2 + 5) * ((2 * V - (u + 1)) + (10 * V + 5) *
          ((2 * V ^ 2 - (u + 1) ^ 2) + (10 * V ^ 2 + 5) * clsVal (if c = 2 then 1 else 2))))) :=
    by ring
  rw [hf, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hdt]


private lemma deg3_edges_props {Φ : ThreeSATInstance} {u : ℕ} (hu : u < numVerts Φ)
    (hd3 : (vertEdgeInfo Φ u).1 = true) :
    (vertEdgeInfo Φ u).2.1 < numTriples Φ ∧ (vertEdgeInfo Φ u).2.2.1 < numTriples Φ ∧
    (vertEdgeInfo Φ u).2.2.2 < numTriples Φ ∧
    (vertEdgeInfo Φ u).2.1 ≠ (vertEdgeInfo Φ u).2.2.1 ∧
    (vertEdgeInfo Φ u).2.1 ≠ (vertEdgeInfo Φ u).2.2.2 ∧
    (vertEdgeInfo Φ u).2.2.1 ≠ (vertEdgeInfo Φ u).2.2.2 := by
  have ⟨hnd, _, hbd⟩ := vertInc_props hu
  have hi0 : (vertEdgeInfo Φ u).2.1 ∈ vertInc Φ u := by rw [vertInc_def]; simp [hd3]
  have hi1 : (vertEdgeInfo Φ u).2.2.1 ∈ vertInc Φ u := by rw [vertInc_def]; simp [hd3]
  have hi2 : (vertEdgeInfo Φ u).2.2.2 ∈ vertInc Φ u := by rw [vertInc_def]; simp [hd3]
  rw [vertInc_def] at hnd
  simp only [hd3, ↓reduceIte, List.nodup_cons, List.mem_cons,
    List.not_mem_nil, or_false, not_or] at hnd
  exact ⟨hbd _ hi0, hbd _ hi1, hbd _ hi2, hnd.1.1, hnd.1.2, hnd.2.1⟩

private lemma vertChunk_mod_twenty_sum {Φ : ThreeSATInstance} {u : ℕ} (_hu : u < numVerts Φ) :
    let c := vcls Φ.numVars Φ.clauses.length u; let d := (vertInc Φ u).length
    ((vertChunk Φ u).map (· % 20)).sum = d * (if c = 0 then 2 else 5) + (if c = 0 then 2 else 0) -
      (if c = 0 then 0 else 1) := by
  dsimp only []; rw [vertChunk_def, vertInc_def]; dsimp only []
  rcases hinfo : (vertEdgeInfo Φ u).1 with _ | _
  · simp only [Bool.false_eq_true, ↓reduceIte, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, add_zero, List.length_cons, List.length_nil]
    rw [mod_twenty_p0 _ _ _ _ _ (by split_ifs <;> omega), mod_twenty_p0 _ _ _ _ _ (by omega),
      mod_twenty_qItem _ _ _ _ _ _ (by omega), mod_twenty_qItem _ _ _ _ _ _ (by omega)]
    by_cases hc0 : vcls Φ.numVars Φ.clauses.length u = 0 <;> simp [hc0]
  · simp only [↓reduceIte, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      add_zero, List.length_cons, List.length_nil]
    rw [mod_twenty_p0 _ _ _ _ _ (by split_ifs <;> omega),
      mod_twenty_p0 _ _ _ _ _ (by split_ifs <;> omega),
      mod_twenty_pDiff _ _ _ _ _ _ _ (by split_ifs <;> omega),
      mod_twenty_qItem _ _ _ _ _ _ (by split_ifs <;> omega),
      mod_twenty_qItem _ _ _ _ _ _ (by split_ifs <;> omega),
      mod_twenty_qItem _ _ _ _ _ _ (by split_ifs <;> omega)]
    by_cases hc0 : vcls Φ.numVars Φ.clauses.length u = 0 <;> simp [hc0]

private lemma vertChunk_nodup {Φ : ThreeSATInstance} {u : ℕ} (hu : u < numVerts Φ) :
    (vertChunk Φ u).Nodup := by
  have ⟨hnd_e, _, hbd_e⟩ := vertInc_props hu
  rw [vertChunk_def]; dsimp only []; rcases hinfo : (vertEdgeInfo Φ u).1 with _ | _
  · have he0 : (vertEdgeInfo Φ u).2.1 < numTriples Φ := hbd_e _ (by rw [vertInc_def]; simp [hinfo])
    have he1 : (vertEdgeInfo Φ u).2.2.1 < numTriples Φ :=
      hbd_e _ (by rw [vertInc_def]; simp [hinfo])
    have hne : (vertEdgeInfo Φ u).2.1 ≠ (vertEdgeInfo Φ u).2.2.1 := by
      rw [vertInc_def] at hnd_e; simpa [hinfo] using hnd_e
    simp only [Bool.false_eq_true, ↓reduceIte, List.nodup_cons, List.mem_cons,
      List.not_mem_nil, or_false, not_or, not_false_eq_true, List.nodup_nil, and_true]
    refine ⟨⟨p0_ne_p0 hu (by split_ifs <;> omega) (by omega) (by split_ifs <;> omega),
      p0_ne_q hu he0 (by split_ifs <;> omega) (by omega),
      p0_ne_q hu he1 (by split_ifs <;> omega) (by omega)⟩,
      ⟨p0_ne_q hu he0 (by omega) (by omega), p0_ne_q hu he1 (by omega) (by omega)⟩,
      q_ne_q_e hu he0 he1 (by omega) (by omega) hne⟩
  · obtain ⟨he0, he1, he2, h012⟩ := deg3_edges_props hu hinfo
    simp only [↓reduceIte, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false,
      not_or, not_false_eq_true, List.nodup_nil, and_true]
    refine ⟨⟨p0_ne_p0 hu ?_ ?_ ?_, p0_ne_pD hu he0 he1 ?_ ?_ h012.1, p0_ne_q hu he2 ?_ ?_,
      p0_ne_q hu he0 ?_ ?_, p0_ne_q hu he0 ?_ ?_⟩,
      ⟨p0_ne_pD hu he0 he1 ?_ ?_ h012.1, p0_ne_q hu he2 ?_ ?_, p0_ne_q hu he0 ?_ ?_,
       p0_ne_q hu he0 ?_ ?_⟩,
      ⟨pD_ne_q hu he0 he1 he2 ?_ ?_, pD_ne_q hu he0 he1 he0 ?_ ?_,
       pD_ne_q hu he0 he1 he0 ?_ ?_⟩,
      ⟨q_ne_q_e hu he2 he0 ?_ ?_ h012.2.1.symm, q_ne_q_e hu he2 he0 ?_ ?_ h012.2.1.symm⟩,
      q_ne_q_dt hu he0 ?_ ?_ ?_⟩ <;> (split_ifs <;> omega)

private lemma vertChunk_pDiff_unique {Φ : ThreeSATInstance} {u : ℕ} (hu : u < numVerts Φ)
    {x₁ x₂ : ℕ} (hx1 : x₁ ∈ vertChunk Φ u) (hx2 : x₂ ∈ vertChunk Φ u)
    (hp1 : ∀ dt ≤ 5, x₁ ≠ pItem0 (numVerts Φ) (numTriples Φ)
      (vcls Φ.numVars Φ.clauses.length u) u dt)
    (hp2 : ∀ dt ≤ 5, x₂ ≠ pItem0 (numVerts Φ) (numTriples Φ)
      (vcls Φ.numVars Φ.clauses.length u) u dt)
    (hq1 : ∀ e < numTriples Φ, ∀ dt ≤ 5, x₁ ≠ qItem (numVerts Φ) (numTriples Φ)
      (vcls Φ.numVars Φ.clauses.length u) u e dt)
    (hq2 : ∀ e < numTriples Φ, ∀ dt ≤ 5, x₂ ≠ qItem (numVerts Φ) (numTriples Φ)
      (vcls Φ.numVars Φ.clauses.length u) u e dt) : x₁ = x₂ := by
  have ⟨_, _, hbd_e⟩ := vertInc_props hu
  rw [vertChunk_def] at hx1 hx2; rcases hinfo : (vertEdgeInfo Φ u).1 with _ | _
  · have he0 : (vertEdgeInfo Φ u).2.1 < numTriples Φ := hbd_e _ (by rw [vertInc_def]; simp [hinfo])
    have he1 : (vertEdgeInfo Φ u).2.2.1 < numTriples Φ :=
      hbd_e _ (by rw [vertInc_def]; simp [hinfo])
    simp only [hinfo, Bool.false_eq_true, ↓reduceIte, List.mem_cons, List.not_mem_nil,
      or_false] at hx1
    rcases hx1 with rfl | rfl | rfl | rfl
    · exact absurd rfl (hp1 _ (by split_ifs <;> omega))
    · exact absurd rfl (hp1 2 (by omega))
    · exact absurd rfl (hq1 _ he0 2 (by omega))
    · exact absurd rfl (hq1 _ he1 2 (by omega))
  · have he0 : (vertEdgeInfo Φ u).2.1 < numTriples Φ := hbd_e _ (by rw [vertInc_def]; simp [hinfo])
    have he1 : (vertEdgeInfo Φ u).2.2.1 < numTriples Φ :=
      hbd_e _ (by rw [vertInc_def]; simp [hinfo])
    have he2 : (vertEdgeInfo Φ u).2.2.2 < numTriples Φ :=
      hbd_e _ (by rw [vertInc_def]; simp [hinfo])
    have extract {x : ℕ} (hx : x ∈ vertChunk Φ u)
        (hp : ∀ dt ≤ 5, x ≠ pItem0 (numVerts Φ) (numTriples Φ)
          (vcls Φ.numVars Φ.clauses.length u) u dt)
        (hq : ∀ e < numTriples Φ, ∀ dt ≤ 5, x ≠ qItem (numVerts Φ) (numTriples Φ)
          (vcls Φ.numVars Φ.clauses.length u) u e dt) :
        x = pItemDiff (numVerts Φ) (numTriples Φ) (vcls Φ.numVars Φ.clauses.length u) u
          (vertEdgeInfo Φ u).2.1 (vertEdgeInfo Φ u).2.2.1
          (if vcls Φ.numVars Φ.clauses.length u = 0 then 2 else 0) := by
      rw [vertChunk_def] at hx
      simp only [hinfo, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
      · exact absurd rfl (hp _ (by split_ifs <;> omega))
      · exact absurd rfl (hp _ (by split_ifs <;> omega))
      · rfl
      · exact absurd rfl (hq _ he2 _ (by split_ifs <;> omega))
      · exact absurd rfl (hq _ he0 _ (by split_ifs <;> omega))
      · exact absurd rfl (hq _ he0 _ (by split_ifs <;> omega))
    exact (extract hx1 hp1 hq1).trans (extract hx2 hp2 hq2).symm

private lemma hq_not_e1_aux {Φ : ThreeSATInstance} {u : ℕ} (hu : u < numVerts Φ)
    {t dt : ℕ} (hdt : dt ≤ 5) (hd3 : (vertEdgeInfo Φ u).1 = true)
    (hte1 : t = (vertEdgeInfo Φ u).2.2.1)
    (hq : qItem (numVerts Φ) (numTriples Φ) (vcls Φ.numVars Φ.clauses.length u) u t dt ∈
      vertChunk Φ u) : False := by
  rw [hte1] at hq
  obtain ⟨he0, he1, he2, h012⟩ := deg3_edges_props hu hd3
  rw [vertChunk_def] at hq
  simp only [hd3, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with h | h | h | h | h | h
  · exact absurd h.symm (p0_ne_q hu he1 (by split_ifs <;> omega) hdt)
  · exact absurd h.symm (p0_ne_q hu he1 (by split_ifs <;> omega) hdt)
  · exact absurd h.symm (pD_ne_q hu he0 he1 he1 (by split_ifs <;> omega) hdt)
  · exact absurd h (q_ne_q_e (c := vcls Φ.numVars Φ.clauses.length u)
      (d₂ := if vcls Φ.numVars Φ.clauses.length u = 0 then 2 else 4)
      hu he1 he2 hdt (by split_ifs <;> omega) h012.2.2)
  · exact absurd h (q_ne_q_e (c := vcls Φ.numVars Φ.clauses.length u)
      (d₂ := if vcls Φ.numVars Φ.clauses.length u = 0 then 2 else 4)
      hu he1 he0 hdt (by split_ifs <;> omega) h012.1.symm)
  · exact absurd h (q_ne_q_e (c := vcls Φ.numVars Φ.clauses.length u)
      (d₂ := if vcls Φ.numVars Φ.clauses.length u = 0 then 0 else 5)
      hu he1 he0 hdt (by split_ifs <;> omega) h012.1.symm)

private lemma vertChunk_q_no_e2_dup {Φ : ThreeSATInstance} {u : ℕ} (hu : u < numVerts Φ)
    (hd3 : (vertEdgeInfo Φ u).1 = true)
    {x₁ x₂ : ℕ} (hx1 : x₁ ∈ vertChunk Φ u) (hx2 : x₂ ∈ vertChunk Φ u)
    {dt₁ dt₂ : ℕ} (hdt1 : dt₁ ≤ 5) (hdt2 : dt₂ ≤ 5)
    (hq1 : x₁ = qItem (numVerts Φ) (numTriples Φ)
      (vcls Φ.numVars Φ.clauses.length u) u (vertEdgeInfo Φ u).2.2.2 dt₁)
    (hq2 : x₂ = qItem (numVerts Φ) (numTriples Φ)
      (vcls Φ.numVars Φ.clauses.length u) u (vertEdgeInfo Φ u).2.2.2 dt₂) : x₁ = x₂ := by
  have ⟨hnd_e, _, hbd_e⟩ := vertInc_props hu
  have he0 : (vertEdgeInfo Φ u).2.1 < numTriples Φ := hbd_e _ (by rw [vertInc_def]; simp [hd3])
  have he1 : (vertEdgeInfo Φ u).2.2.1 < numTriples Φ := hbd_e _ (by rw [vertInc_def]; simp [hd3])
  have he2 : (vertEdgeInfo Φ u).2.2.2 < numTriples Φ := hbd_e _ (by rw [vertInc_def]; simp [hd3])
  have h02 : (vertEdgeInfo Φ u).2.1 ≠ (vertEdgeInfo Φ u).2.2.2 := by
    have hnd' := hnd_e
    rw [vertInc_def] at hnd'
    simp only [hd3, ↓reduceIte, List.nodup_cons, List.mem_cons,
      List.not_mem_nil, or_false, not_or] at hnd'
    exact hnd'.1.2
  have extract {x dt : ℕ} (hx : x ∈ vertChunk Φ u) (hdt : dt ≤ 5)
      (hq : x = qItem (numVerts Φ) (numTriples Φ)
        (vcls Φ.numVars Φ.clauses.length u) u (vertEdgeInfo Φ u).2.2.2 dt) :
      x = qItem (numVerts Φ) (numTriples Φ) (vcls Φ.numVars Φ.clauses.length u) u
        (vertEdgeInfo Φ u).2.2.2 (if vcls Φ.numVars Φ.clauses.length u = 0 then 2 else 4) := by
    rw [vertChunk_def] at hx
    simp only [hd3, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    · exact absurd hq (p0_ne_q hu he2 (by split_ifs <;> omega) hdt)
    · exact absurd hq (p0_ne_q hu he2 (by split_ifs <;> omega) hdt)
    · exact absurd hq (pD_ne_q hu he0 he1 he2 (by split_ifs <;> omega) hdt)
    · rfl
    · exact absurd hq (q_ne_q_e (c := vcls Φ.numVars Φ.clauses.length u)
        (d₁ := if vcls Φ.numVars Φ.clauses.length u = 0 then 2 else 4)
        hu he0 he2 (by split_ifs <;> omega) hdt h02)
    · exact absurd hq (q_ne_q_e (c := vcls Φ.numVars Φ.clauses.length u)
        (d₁ := if vcls Φ.numVars Φ.clauses.length u = 0 then 0 else 5)
        hu he0 he2 (by split_ifs <;> omega) hdt h02)
  exact (extract hx1 hdt1 hq1).trans (extract hx2 hdt2 hq2).symm

private lemma vertChunk_q_e0_or_e2 {Φ : ThreeSATInstance} {u : ℕ} (hu : u < numVerts Φ)
    (hd3 : (vertEdgeInfo Φ u).1 = true) {t dt : ℕ} (ht : t < numTriples Φ)
    {x : ℕ} (hx : x ∈ vertChunk Φ u) (hdt : dt ≤ 5)
    (hq : x = qItem (numVerts Φ) (numTriples Φ)
      (vcls Φ.numVars Φ.clauses.length u) u t dt) :
    t = (vertEdgeInfo Φ u).2.1 ∨ t = (vertEdgeInfo Φ u).2.2.2 := by
  have ⟨_, _, hbd_e⟩ := vertInc_props hu
  have he0 : (vertEdgeInfo Φ u).2.1 < numTriples Φ := hbd_e _ (by rw [vertInc_def]; simp [hd3])
  have he1 : (vertEdgeInfo Φ u).2.2.1 < numTriples Φ := hbd_e _ (by rw [vertInc_def]; simp [hd3])
  have he2 : (vertEdgeInfo Φ u).2.2.2 < numTriples Φ := hbd_e _ (by rw [vertInc_def]; simp [hd3])
  rw [vertChunk_def] at hx
  simp only [hd3, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
  · exact absurd hq (p0_ne_q hu ht (by split_ifs <;> omega) hdt)
  · exact absurd hq (p0_ne_q hu ht (by split_ifs <;> omega) hdt)
  · exact absurd hq (pD_ne_q hu he0 he1 ht (by split_ifs <;> omega) hdt)
  · right; by_contra hne2
    exact q_ne_q_e (c := vcls Φ.numVars Φ.clauses.length u)
      (d₁ := if vcls Φ.numVars Φ.clauses.length u = 0 then 2 else 4)
      hu he2 ht (by split_ifs <;> omega) hdt (Ne.symm hne2) hq
  · left; by_contra hne0
    exact q_ne_q_e (c := vcls Φ.numVars Φ.clauses.length u)
      (d₁ := if vcls Φ.numVars Φ.clauses.length u = 0 then 2 else 4)
      hu he0 ht (by split_ifs <;> omega) hdt (Ne.symm hne0) hq
  · left; by_contra hne0
    exact q_ne_q_e (c := vcls Φ.numVars Φ.clauses.length u)
      (d₁ := if vcls Φ.numVars Φ.clauses.length u = 0 then 0 else 5)
      hu he0 ht (by split_ifs <;> omega) hdt (Ne.symm hne0) hq

private lemma vertChunk_no_pDiff_with_e0 {Φ : ThreeSATInstance} {u : ℕ} (hu : u < numVerts Φ)
    (hd3 : (vertEdgeInfo Φ u).1 = true)
    (he0_inc : (vertEdgeInfo Φ u).2.1 ∈ vertInc Φ u)
    {xp xq : ℕ} (hxp : xp ∈ vertChunk Φ u) (hxq : xq ∈ vertChunk Φ u)
    {dtp dtq : ℕ} (hdtp : dtp ≤ 5) (hdtq : dtq ≤ 5)
    (hpD : xp = pItemDiff (numVerts Φ) (numTriples Φ)
      (vcls Φ.numVars Φ.clauses.length u) u
      (vertEdgeInfo Φ u).2.1 (vertEdgeInfo Φ u).2.2.1 dtp)
    (hq : xq = qItem (numVerts Φ) (numTriples Φ)
      (vcls Φ.numVars Φ.clauses.length u) u (vertEdgeInfo Φ u).2.1 dtq)
    {b : Bool} (hsum : xp + xq + lItem (numVerts Φ) (numTriples Φ)
      (vcls Φ.numVars Φ.clauses.length u) (vertEdgeInfo Φ u).2.1 b =
      targetT (numVerts Φ) (numTriples Φ)) : False := by
  obtain ⟨he0, he1, _, h01, _, _⟩ := deg3_edges_props hu hd3
  rw [hpD, hq] at hsum
  obtain ⟨_, _, _, hs1, _, _⟩ := bucket_digit_sums
    (.pDiff u _ _ dtp hu hd3 rfl rfl he0 he1 h01 hdtp (hpD ▸ hxp))
    (.q u _ dtq hu he0_inc he0 hdtq (hq ▸ hxq))
    (.l _ (vertEdgeInfo Φ u).2.1 b (vcls_lt_three _ _ u) he0) hsum
  simp only [XsItem.linZ_pDiff, XsItem.linZ_q, XsItem.linZ_l, tValZ_def] at hs1
  split_ifs at hs1 <;> omega

private lemma vertChunk_no_pDiff_with_e2 {Φ : ThreeSATInstance} {u : ℕ} (hu : u < numVerts Φ)
    (hd3 : (vertEdgeInfo Φ u).1 = true)
    (he2_inc : (vertEdgeInfo Φ u).2.2.2 ∈ vertInc Φ u)
    {xp xq : ℕ} (hxp : xp ∈ vertChunk Φ u) (hxq : xq ∈ vertChunk Φ u)
    {dtp dtq : ℕ} (hdtp : dtp ≤ 5) (hdtq : dtq ≤ 5)
    (hpD : xp = pItemDiff (numVerts Φ) (numTriples Φ)
      (vcls Φ.numVars Φ.clauses.length u) u
      (vertEdgeInfo Φ u).2.1 (vertEdgeInfo Φ u).2.2.1 dtp)
    (hq : xq = qItem (numVerts Φ) (numTriples Φ)
      (vcls Φ.numVars Φ.clauses.length u) u (vertEdgeInfo Φ u).2.2.2 dtq)
    {b : Bool} (hsum : xp + xq + lItem (numVerts Φ) (numTriples Φ)
      (vcls Φ.numVars Φ.clauses.length u) (vertEdgeInfo Φ u).2.2.2 b =
      targetT (numVerts Φ) (numTriples Φ)) : False := by
  obtain ⟨he0, he1, he2, h01, _, _⟩ := deg3_edges_props hu hd3
  rw [hpD, hq] at hsum
  obtain ⟨_, _, _, hs1, hs2, _⟩ := bucket_digit_sums
    (.pDiff u _ _ dtp hu hd3 rfl rfl he0 he1 h01 hdtp (hpD ▸ hxp))
    (.q u _ dtq hu he2_inc he2 hdtq (hq ▸ hxq))
    (.l _ (vertEdgeInfo Φ u).2.2.2 b (vcls_lt_three _ _ u) he2) hsum
  simp only [XsItem.linZ_pDiff, XsItem.linZ_q, XsItem.linZ_l, tValZ_def] at hs1
  simp only [XsItem.sqZ_pDiff, XsItem.sqZ_q, XsItem.sqZ_l, tSqZ_def] at hs2
  have hcs' := cs_pair_cancel (t := ((vertEdgeInfo Φ u).2.2.2 : ℤ) + 1)
    (e0 := ((vertEdgeInfo Φ u).2.1 : ℤ) + 1)
    (e1 := ((vertEdgeInfo Φ u).2.2.1 : ℤ) + 1)
    (e2 := ((vertEdgeInfo Φ u).2.2.2 : ℤ) + 1)
    (by split_ifs at hs1 <;> linarith) (by split_ifs at hs2 <;> linarith)
  omega

private lemma vertChunk_q_three_distinct_false {Φ : ThreeSATInstance} {u : ℕ}
    (hu : u < numVerts Φ) (hd3 : (vertEdgeInfo Φ u).1 = true)
    {x₁ x₂ x₃ : ℕ} (hx1 : x₁ ∈ vertChunk Φ u) (hx2 : x₂ ∈ vertChunk Φ u)
    (hx3 : x₃ ∈ vertChunk Φ u) (h12 : x₁ ≠ x₂) (h13 : x₁ ≠ x₃) (h23 : x₂ ≠ x₃)
    {dt₁ dt₂ dt₃ : ℕ} (hdt1 : dt₁ ≤ 5) (hdt2 : dt₂ ≤ 5) (hdt3 : dt₃ ≤ 5)
    (hq1 : x₁ = qItem (numVerts Φ) (numTriples Φ)
      (vcls Φ.numVars Φ.clauses.length u) u (vertEdgeInfo Φ u).2.1 dt₁)
    (hq2 : x₂ = qItem (numVerts Φ) (numTriples Φ)
      (vcls Φ.numVars Φ.clauses.length u) u (vertEdgeInfo Φ u).2.1 dt₂)
    (hq3 : x₃ = qItem (numVerts Φ) (numTriples Φ)
      (vcls Φ.numVars Φ.clauses.length u) u (vertEdgeInfo Φ u).2.1 dt₃) : False := by
  have ⟨hnd_e, _, hbd_e⟩ := vertInc_props hu
  have he0 : (vertEdgeInfo Φ u).2.1 < numTriples Φ := hbd_e _ (by rw [vertInc_def]; simp [hd3])
  have he1 : (vertEdgeInfo Φ u).2.2.1 < numTriples Φ := hbd_e _ (by rw [vertInc_def]; simp [hd3])
  have he2 : (vertEdgeInfo Φ u).2.2.2 < numTriples Φ := hbd_e _ (by rw [vertInc_def]; simp [hd3])
  have h02 : (vertEdgeInfo Φ u).2.1 ≠ (vertEdgeInfo Φ u).2.2.2 := by
    have hnd' := hnd_e
    rw [vertInc_def] at hnd'
    simp only [hd3, ↓reduceIte, List.nodup_cons, List.mem_cons,
      List.not_mem_nil, or_false, not_or] at hnd'
    exact hnd'.1.2
  have h2vals : ∀ x dt (hdt : dt ≤ 5), x ∈ vertChunk Φ u →
      x = qItem (numVerts Φ) (numTriples Φ)
        (vcls Φ.numVars Φ.clauses.length u) u (vertEdgeInfo Φ u).2.1 dt →
      x = qItem (numVerts Φ) (numTriples Φ) (vcls Φ.numVars Φ.clauses.length u) u
        (vertEdgeInfo Φ u).2.1
        (if vcls Φ.numVars Φ.clauses.length u = 0 then 2 else 4) ∨
      x = qItem (numVerts Φ) (numTriples Φ) (vcls Φ.numVars Φ.clauses.length u) u
        (vertEdgeInfo Φ u).2.1
        (if vcls Φ.numVars Φ.clauses.length u = 0 then 0 else 5) := by
    intro x dt hdt hx hxq; rw [vertChunk_def] at hx
    simp only [hd3, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with h | h | h | h | h | h
    · exact absurd (hxq.symm.trans h) (p0_ne_q hu he0 (by split_ifs <;> omega) hdt).symm
    · exact absurd (hxq.symm.trans h) (p0_ne_q hu he0 (by split_ifs <;> omega) hdt).symm
    · exact absurd (hxq.symm.trans h)
        (pD_ne_q hu he0 he1 he0 (by split_ifs <;> omega) hdt).symm
    · exact absurd (hxq.symm.trans h)
        (q_ne_q_e (c := vcls Φ.numVars Φ.clauses.length u)
          (d₁ := if vcls Φ.numVars Φ.clauses.length u = 0 then 2 else 4)
          hu he2 he0 (by split_ifs <;> omega) hdt h02.symm).symm
    · exact Or.inl h
    · exact Or.inr h
  rcases h2vals _ dt₁ hdt1 hx1 hq1 with c1 | c1 <;>
    rcases h2vals _ dt₂ hdt2 hx2 hq2 with c2 | c2 <;>
    rcases h2vals _ dt₃ hdt3 hx3 hq3 with c3 | c3
  all_goals first | exact h12 (c1.trans c2.symm) | exact h13 (c1.trans c3.symm) |
    exact h23 (c2.trans c3.symm)

private lemma vertChunk_mod_twenty_le_five {Φ : ThreeSATInstance} {u x : ℕ}
    (_hu : u < numVerts Φ) (hx : x ∈ vertChunk Φ u) : x % 20 ≤ 5 := by
  rw [vertChunk_def] at hx; rcases hinfo : (vertEdgeInfo Φ u).1 with _ | _
  · simp only [hinfo, Bool.false_eq_true, ↓reduceIte, List.mem_cons, List.not_mem_nil,
      or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · rw [mod_twenty_p0 _ _ _ _ _ (by split_ifs <;> omega)]; split_ifs <;> omega
    · rw [mod_twenty_p0 _ _ _ _ _ (by omega)]; omega
    · rw [mod_twenty_qItem _ _ _ _ _ _ (by omega)]; omega
    · rw [mod_twenty_qItem _ _ _ _ _ _ (by omega)]; omega
  · simp only [hinfo, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    · rw [mod_twenty_p0 _ _ _ _ _ (by split_ifs <;> omega)]; split_ifs <;> omega
    · rw [mod_twenty_p0 _ _ _ _ _ (by split_ifs <;> omega)]; split_ifs <;> omega
    · rw [mod_twenty_pDiff _ _ _ _ _ _ _ (by split_ifs <;> omega)]; split_ifs <;> omega
    · rw [mod_twenty_qItem _ _ _ _ _ _ (by split_ifs <;> omega)]; split_ifs <;> omega
    · rw [mod_twenty_qItem _ _ _ _ _ _ (by split_ifs <;> omega)]; split_ifs <;> omega
    · rw [mod_twenty_qItem _ _ _ _ _ _ (by split_ifs <;> omega)]; split_ifs <;> omega

private lemma vertChunk_q_deg2_unique {Φ : ThreeSATInstance} {u : ℕ} (hu : u < numVerts Φ)
    (hd2 : (vertEdgeInfo Φ u).1 = false) {t : ℕ} (hlt_m : t < numTriples Φ)
    {x₁ x₂ : ℕ} (hx1 : x₁ ∈ vertChunk Φ u) (hx2 : x₂ ∈ vertChunk Φ u)
    {dt₁ dt₂ : ℕ} (hdt1 : dt₁ ≤ 5) (hdt2 : dt₂ ≤ 5)
    (hq1 : x₁ = qItem (numVerts Φ) (numTriples Φ)
      (vcls Φ.numVars Φ.clauses.length u) u t dt₁)
    (hq2 : x₂ = qItem (numVerts Φ) (numTriples Φ)
      (vcls Φ.numVars Φ.clauses.length u) u t dt₂) : x₁ = x₂ := by
  have ⟨_, _, hbd_e⟩ := vertInc_props hu
  have he0 : (vertEdgeInfo Φ u).2.1 < numTriples Φ := hbd_e _ (by rw [vertInc_def]; simp [hd2])
  have he1 : (vertEdgeInfo Φ u).2.2.1 < numTriples Φ := hbd_e _ (by rw [vertInc_def]; simp [hd2])
  have extract {x dt : ℕ} (hx : x ∈ vertChunk Φ u) (hdt : dt ≤ 5)
      (hq : x = qItem (numVerts Φ) (numTriples Φ)
        (vcls Φ.numVars Φ.clauses.length u) u t dt) :
      x = qItem (numVerts Φ) (numTriples Φ)
        (vcls Φ.numVars Φ.clauses.length u) u t 2 := by
    rw [vertChunk_def] at hx
    simp only [hd2, Bool.false_eq_true, ↓reduceIte, List.mem_cons, List.not_mem_nil,
      or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact absurd hq (p0_ne_q hu hlt_m (by split_ifs <;> omega) hdt)
    · exact absurd hq (p0_ne_q hu hlt_m (by omega) hdt)
    · have hte : t = (vertEdgeInfo Φ u).2.1 := by
        by_contra hne
        exact q_ne_q_e (c := vcls Φ.numVars Φ.clauses.length u) (d₁ := 2)
          hu he0 hlt_m (by omega) hdt (Ne.symm hne) hq
      subst hte; rfl
    · have hte : t = (vertEdgeInfo Φ u).2.2.1 := by
        by_contra hne
        exact q_ne_q_e (c := vcls Φ.numVars Φ.clauses.length u) (d₁ := 2)
          hu he1 hlt_m (by omega) hdt (Ne.symm hne) hq
      subst hte; rfl
  exact (extract hx1 hdt1 hq1).trans (extract hx2 hdt2 hq2).symm

private lemma vertChunk_no_two_q_with_l {Φ : ThreeSATInstance} {u : ℕ} (hu : u < numVerts Φ)
    {e₁ e₂ t : ℕ} (he1_inc : e₁ ∈ vertInc Φ u) (he2_inc : e₂ ∈ vertInc Φ u)
    (he1 : e₁ < numTriples Φ) (he2 : e₂ < numTriples Φ) (ht : t < numTriples Φ)
    {dt₁ dt₂ : ℕ} (hdt1 : dt₁ ≤ 5) (hdt2 : dt₂ ≤ 5)
    (hq1_mem : qItem (numVerts Φ) (numTriples Φ)
      (vcls Φ.numVars Φ.clauses.length u) u e₁ dt₁ ∈ vertChunk Φ u)
    (hq2_mem : qItem (numVerts Φ) (numTriples Φ)
      (vcls Φ.numVars Φ.clauses.length u) u e₂ dt₂ ∈ vertChunk Φ u)
    {b : Bool}
    (hsum : qItem (numVerts Φ) (numTriples Φ) (vcls Φ.numVars Φ.clauses.length u) u e₁ dt₁ +
      qItem (numVerts Φ) (numTriples Φ) (vcls Φ.numVars Φ.clauses.length u) u e₂ dt₂ +
      lItem (numVerts Φ) (numTriples Φ) (vcls Φ.numVars Φ.clauses.length u) t b =
      targetT (numVerts Φ) (numTriples Φ)) : False := by
  obtain ⟨_, hs3, _, _, _, _⟩ := bucket_digit_sums
    (.q u e₁ dt₁ hu he1_inc he1 hdt1 hq1_mem)
    (.q u e₂ dt₂ hu he2_inc he2 hdt2 hq2_mem)
    (.l _ t b (vcls_lt_three _ _ u) ht) hsum
  simp only [XsItem.d3Z_q, XsItem.d3Z_l] at hs3; omega

/-! ### Section 2: Soundness of `threeSATToRestrictedThreePartition` -/

private lemma hvert_tJ_inj_aux {Φ : ThreeSATInstance} (hpos : 0 < Φ.clauses.length)
    {N : ℕ} (S : Fin N → Finset ℕ)
    (hdisj : Pairwise fun j₁ j₂ ↦ Disjoint (S j₁) (S j₂))
    (hcs : ∀ j, (S j).card = 3 ∧
      (S j).sum id = RestrictedThreePartition.targetSum (threeSATToRestrictedThreePartition Φ))
    {u : ℕ} (hu : u < numVerts Φ) (J : Finset (Fin N))
    (hJ_card : J.card = (vertInc Φ u).length)
    (tJ : (j : Fin N) → j ∈ J → ℕ)
    (bJ : (j : Fin N) → j ∈ J → Bool)
    (xpJ xqJ : (j : Fin N) → j ∈ J → ℕ)
    (htJ : ∀ j (hj : j ∈ J), tJ j hj ∈ vertInc Φ u)
    (hxpJ : ∀ j (hj : j ∈ J), xpJ j hj ∈ vertChunk Φ u)
    (hxqJ : ∀ j (hj : j ∈ J), xqJ j hj ∈ vertChunk Φ u)
    (hxp_ne_xq : ∀ j (hj : j ∈ J), xpJ j hj ≠ xqJ j hj)
    (hSj : ∀ j (hj : j ∈ J), S j = {xpJ j hj, xqJ j hj,
      lItem (numVerts Φ) (numTriples Φ) (vcls Φ.numVars Φ.clauses.length u) (tJ j hj) (bJ j hj)})
    (hxq_or_pDiff : ∀ j (hj : j ∈ J),
      (∃ dt ≤ 5, xqJ j hj = qItem (numVerts Φ) (numTriples Φ)
        (vcls Φ.numVars Φ.clauses.length u) u (tJ j hj) dt) ∨
      ((vertEdgeInfo Φ u).1 = true ∧ tJ j hj = (vertEdgeInfo Φ u).2.2.1 ∧
        ∃ dtq ≤ 5, xqJ j hj = qItem (numVerts Φ) (numTriples Φ)
          (vcls Φ.numVars Φ.clauses.length u) u (vertEdgeInfo Φ u).2.1 dtq ∧
        ∃ dtp ≤ 5, xpJ j hj = pItemDiff (numVerts Φ) (numTriples Φ)
          (vcls Φ.numVars Φ.clauses.length u) u
          (vertEdgeInfo Φ u).2.1 (vertEdgeInfo Φ u).2.2.1 dtp))
    {j₁ : Fin N} (hj1 : j₁ ∈ J) {j₂ : Fin N} (hj2 : j₂ ∈ J)
    (hteq : tJ j₁ hj1 = tJ j₂ hj2) : j₁ = j₂ := by
  have hT_eq := targetSum_xs_eq hpos
  by_contra hne
  have hdisj12 := hdisj hne
  have hxp_ne : xpJ j₁ hj1 ≠ xpJ j₂ hj2 := fun h ↦
    Finset.disjoint_left.mp hdisj12
      (show xpJ j₁ hj1 ∈ S j₁ by rw [hSj j₁ hj1]; simp)
      (show xpJ j₁ hj1 ∈ S j₂ by rw [hSj j₂ hj2]; simp [h])
  have hxq_ne : xqJ j₁ hj1 ≠ xqJ j₂ hj2 := fun h ↦
    Finset.disjoint_left.mp hdisj12
      (show xqJ j₁ hj1 ∈ S j₁ by rw [hSj j₁ hj1]; simp)
      (show xqJ j₁ hj1 ∈ S j₂ by rw [hSj j₂ hj2]; simp [h])
  have hq_not_e1 : ∀ j (hj : j ∈ J) dt (hdt : dt ≤ 5), (vertEdgeInfo Φ u).1 = true →
      tJ j hj = (vertEdgeInfo Φ u).2.2.1 →
      xqJ j hj = qItem (numVerts Φ) (numTriples Φ)
        (vcls Φ.numVars Φ.clauses.length u) u (tJ j hj) dt → False :=
    fun j hj dt hdt hd3 hte1 hq ↦ hq_not_e1_aux hu hdt hd3 hte1 (hq ▸ hxqJ j hj)
  rcases hxq_or_pDiff j₁ hj1 with ⟨dt1, hdt1, hq1⟩ | ⟨hd3, ht1_eq, _, _, _, dtp1, hdtp1, hp1⟩ <;>
    rcases hxq_or_pDiff j₂ hj2 with ⟨dt2, hdt2, hq2⟩ | ⟨hd32, ht2_eq, _, _, _, dtp2, hdtp2, hp2⟩
  · have hlt_m := (vertInc_props hu).2.2 _ (htJ j₁ hj1)
    rcases hinfo : (vertEdgeInfo Φ u).1 with _ | _
    · exact hxq_ne (vertChunk_q_deg2_unique hu hinfo hlt_m (hxqJ j₁ hj1) (hxqJ j₂ hj2)
        hdt1 hdt2 hq1 (hteq ▸ hq2))
    · have ⟨_, _, hbd_e⟩ := vertInc_props hu
      obtain ⟨he0, he1, he2, h012⟩ := deg3_edges_props hu hinfo
      rcases vertChunk_q_e0_or_e2 hu hinfo hlt_m (hxqJ j₁ hj1) hdt1 hq1 with ht_e0 | ht_e2
      · have hJ3 : J.card = 3 := by rw [hJ_card]; rw [vertInc_def]; simp [hinfo]
        obtain ⟨a, b, c, hab, hac, hbc_ne, hJ_eq⟩ := Finset.card_eq_three.mp hJ3
        have h3_ex : ∃ j₃ ∈ J, j₃ ≠ j₁ ∧ j₃ ≠ j₂ := by
          by_cases ha1 : a = j₁
          · by_cases hb2 : b = j₂
            · exact ⟨c, hJ_eq ▸ by simp, ha1 ▸ hac.symm, hb2 ▸ hbc_ne.symm⟩
            · exact ⟨b, hJ_eq ▸ by simp, ha1 ▸ hab.symm, hb2⟩
          · by_cases ha2 : a = j₂
            · by_cases hb1 : b = j₁
              · exact ⟨c, hJ_eq ▸ by simp, hb1 ▸ hbc_ne.symm, ha2 ▸ hac.symm⟩
              · exact ⟨b, hJ_eq ▸ by simp, hb1, ha2 ▸ hab.symm⟩
            · exact ⟨a, hJ_eq ▸ by simp, ha1, ha2⟩
        obtain ⟨j₃, hj3, h31, h32⟩ := h3_ex
        have hxp_ne_13 : xpJ j₁ hj1 ≠ xpJ j₃ hj3 := fun h ↦
          Finset.disjoint_left.mp (hdisj h31.symm)
            (show xpJ j₁ hj1 ∈ S j₁ by rw [hSj j₁ hj1]; simp)
            (show xpJ j₁ hj1 ∈ S j₃ by rw [hSj j₃ hj3]; simp [h])
        have hxp_ne_23 : xpJ j₂ hj2 ≠ xpJ j₃ hj3 := fun h ↦
          Finset.disjoint_left.mp (hdisj h32.symm)
            (show xpJ j₂ hj2 ∈ S j₂ by rw [hSj j₂ hj2]; simp)
            (show xpJ j₂ hj2 ∈ S j₃ by rw [hSj j₃ hj3]; simp [h])
        have hxq_ne_13 : xqJ j₁ hj1 ≠ xqJ j₃ hj3 := fun h ↦
          Finset.disjoint_left.mp (hdisj h31.symm)
            (show xqJ j₁ hj1 ∈ S j₁ by rw [hSj j₁ hj1]; simp)
            (show xqJ j₁ hj1 ∈ S j₃ by rw [hSj j₃ hj3]; simp [h])
        have hxq_ne_23 : xqJ j₂ hj2 ≠ xqJ j₃ hj3 := fun h ↦
          Finset.disjoint_left.mp (hdisj h32.symm)
            (show xqJ j₂ hj2 ∈ S j₂ by rw [hSj j₂ hj2]; simp)
            (show xqJ j₂ hj2 ∈ S j₃ by rw [hSj j₃ hj3]; simp [h])
        have hbucket_sum : ∀ j (hj : j ∈ J),
            xpJ j hj + xqJ j hj + lItem (numVerts Φ) (numTriples Φ)
              (vcls Φ.numVars Φ.clauses.length u) (tJ j hj) (bJ j hj) =
            targetT (numVerts Φ) (numTriples Φ) := by
          intro j hj
          have hT := (hcs j).2.trans hT_eq
          rw [hSj j hj] at hT
          have hxl : xpJ j hj ≠ lItem (numVerts Φ) (numTriples Φ)
              (vcls Φ.numVars Φ.clauses.length u) (tJ j hj) (bJ j hj) :=
            fun heq ↦ lItem_d3_ne_pq hu ((vertInc_props hu).2.2 _ (htJ j hj)) (bJ j hj)
              (hxpJ j hj) heq.symm
          have hql : xqJ j hj ≠ lItem (numVerts Φ) (numTriples Φ)
              (vcls Φ.numVars Φ.clauses.length u) (tJ j hj) (bJ j hj) :=
            fun heq ↦ lItem_d3_ne_pq hu ((vertInc_props hu).2.2 _ (htJ j hj)) (bJ j hj)
              (hxqJ j hj) heq.symm
          rw [Finset.sum_insert (by simp [hxp_ne_xq j hj, hxl]),
            Finset.sum_insert (by simp [hql]), Finset.sum_singleton] at hT
          dsimp only [id_eq] at hT
          exact (Nat.add_assoc (xpJ j hj) (xqJ j hj) (lItem (numVerts Φ) (numTriples Φ)
            (vcls Φ.numVars Φ.clauses.length u) (tJ j hj) (bJ j hj))).trans hT
        have hxp_not_q : ∀ j (hj : j ∈ J) {e dt : ℕ}, e ∈ vertInc Φ u → dt ≤ 5 →
            xpJ j hj ≠ qItem (numVerts Φ) (numTriples Φ)
              (vcls Φ.numVars Φ.clauses.length u) u e dt := by
          intro j hj e dt he_inc hdt heq
          have he := hbd_e _ he_inc
          have hlt_j := (vertInc_props hu).2.2 _ (htJ j hj)
          rcases hxq_or_pDiff j hj with ⟨dtq, hdtq, hq⟩ | ⟨_, _, dtq, hdtq, hq, _, _, _⟩
          · exact vertChunk_no_two_q_with_l hu he_inc (htJ j hj) he hlt_j hlt_j hdt hdtq
              (heq ▸ hxpJ j hj) (hq ▸ hxqJ j hj) (heq ▸ hq ▸ hbucket_sum j hj)
          · exact vertChunk_no_two_q_with_l hu he_inc
              (by rw [vertInc_def]; simp [hinfo]) he he0 hlt_j
              hdt hdtq (heq ▸ hxpJ j hj) (hq ▸ hxqJ j hj) (heq ▸ hq ▸ hbucket_sum j hj)
        have hnot_pD : ∀ j (hj : j ∈ J), tJ j hj = (vertEdgeInfo Φ u).2.1 →
            ∀ dtp ≤ 5, xpJ j hj ≠ pItemDiff (numVerts Φ) (numTriples Φ)
              (vcls Φ.numVars Φ.clauses.length u) u
              (vertEdgeInfo Φ u).2.1 (vertEdgeInfo Φ u).2.2.1 dtp := by
          intro j hj htj dtp hdtp hpD
          rcases hxq_or_pDiff j hj with ⟨dt, hdt, hq⟩ | ⟨_, ht_e1, _, _, _, _, _, _⟩
          · exact vertChunk_no_pDiff_with_e0 hu hinfo (htj ▸ htJ j hj) (hxpJ j hj) (hxqJ j hj)
              hdtp hdt hpD (htj ▸ hq) (htj ▸ hbucket_sum j hj)
          · exact h012.1 (htj.symm.trans ht_e1)
        have hp_is_p0 : ∀ j (hj : j ∈ J), tJ j hj = (vertEdgeInfo Φ u).2.1 →
            xpJ j hj = pItem0 (numVerts Φ) (numTriples Φ)
              (vcls Φ.numVars Φ.clauses.length u) u
              (if vcls Φ.numVars Φ.clauses.length u = 0 then 0 else 1) ∨
            xpJ j hj = pItem0 (numVerts Φ) (numTriples Φ)
              (vcls Φ.numVars Φ.clauses.length u) u
              (if vcls Φ.numVars Φ.clauses.length u = 0 then 2 else 0) := by
          intro j hj htj
          have hpV := hxpJ j hj
          rw [vertChunk_def] at hpV
          simp only [hinfo, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hpV
          have hdt_split : (if vcls Φ.numVars Φ.clauses.length u = 0 then 2 else 0) ≤ 5 ∧
              (if vcls Φ.numVars Φ.clauses.length u = 0 then 2 else 4) ≤ 5 ∧
              (if vcls Φ.numVars Φ.clauses.length u = 0 then 0 else 5) ≤ 5 := by
            by_cases hc0 : vcls Φ.numVars Φ.clauses.length u = 0 <;> simp [hc0]
          have he2_in : (vertEdgeInfo Φ u).2.2.2 ∈ vertInc Φ u := by rw [vertInc_def]; simp [hinfo]
          have he0_in : (vertEdgeInfo Φ u).2.1 ∈ vertInc Φ u := by rw [vertInc_def]; simp [hinfo]
          rcases hpV with h | h | h | h | h | h
          · exact Or.inl h
          · exact Or.inr h
          · exact absurd h (hnot_pD j hj htj _ hdt_split.1)
          · exact absurd h (hxp_not_q j hj he2_in hdt_split.2.1)
          · exact absurd h (hxp_not_q j hj he0_in hdt_split.2.1)
          · exact absurd h (hxp_not_q j hj he0_in hdt_split.2.2)
        have hp3_pD : xpJ j₃ hj3 = pItemDiff (numVerts Φ) (numTriples Φ)
            (vcls Φ.numVars Φ.clauses.length u) u
            (vertEdgeInfo Φ u).2.1 (vertEdgeInfo Φ u).2.2.1
            (if vcls Φ.numVars Φ.clauses.length u = 0 then 2 else 0) := by
          have hpV := hxpJ j₃ hj3
          rw [vertChunk_def] at hpV
          simp only [hinfo, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hpV
          have hdt_split : (if vcls Φ.numVars Φ.clauses.length u = 0 then 2 else 4) ≤ 5 ∧
              (if vcls Φ.numVars Φ.clauses.length u = 0 then 0 else 5) ≤ 5 := by
            by_cases hc0 : vcls Φ.numVars Φ.clauses.length u = 0 <;> simp [hc0]
          have he2_in : (vertEdgeInfo Φ u).2.2.2 ∈ vertInc Φ u := by rw [vertInc_def]; simp [hinfo]
          have he0_in : (vertEdgeInfo Φ u).2.1 ∈ vertInc Φ u := by rw [vertInc_def]; simp [hinfo]
          have h1_p0 := hp_is_p0 j₁ hj1 ht_e0
          have h2_p0 := hp_is_p0 j₂ hj2 (hteq.symm.trans ht_e0)
          rcases hpV with h | h | h | h | h | h
          · exfalso
            rcases h1_p0 with h1 | h1 <;> rcases h2_p0 with h2 | h2
            · exact hxp_ne (h1.trans h2.symm)
            · exact hxp_ne_13 (h1.trans h.symm)
            · exact hxp_ne_23 (h2.trans h.symm)
            · exact hxp_ne (h1.trans h2.symm)
          · exfalso
            rcases h1_p0 with h1 | h1 <;> rcases h2_p0 with h2 | h2
            · exact hxp_ne (h1.trans h2.symm)
            · exact hxp_ne_23 (h2.trans h.symm)
            · exact hxp_ne_13 (h1.trans h.symm)
            · exact hxp_ne (h1.trans h2.symm)
          · exact h
          · exact absurd h (hxp_not_q j₃ hj3 he2_in hdt_split.1)
          · exact absurd h (hxp_not_q j₃ hj3 he0_in hdt_split.1)
          · exact absurd h (hxp_not_q j₃ hj3 he0_in hdt_split.2)
        have hex3 : ∃ dt3 ≤ 5, xqJ j₃ hj3 = qItem (numVerts Φ) (numTriples Φ)
            (vcls Φ.numVars Φ.clauses.length u) u (vertEdgeInfo Φ u).2.1 dt3 := by
          rcases hxq_or_pDiff j₃ hj3 with ⟨dt3, hdt3, hq3⟩ | ⟨_, _, dtq3, hdtq3, hq3_e0, _, _, _⟩
          · rcases vertChunk_q_e0_or_e2 hu hinfo ((vertInc_props hu).2.2 _ (htJ j₃ hj3))
                (hxqJ j₃ hj3) hdt3 hq3 with he0_3 | he2_3
            · exact ⟨dt3, hdt3, he0_3 ▸ hq3⟩
            · exfalso
              have hdtp3 : (if vcls Φ.numVars Φ.clauses.length u = 0 then 2 else 0) ≤ 5 := by
                by_cases hc0 : vcls Φ.numVars Φ.clauses.length u = 0 <;> simp [hc0]
              exact vertChunk_no_pDiff_with_e2 hu hinfo (he2_3 ▸ htJ j₃ hj3)
                (hxpJ j₃ hj3) (hxqJ j₃ hj3) hdtp3 hdt3 hp3_pD
                (he2_3 ▸ hq3) (he2_3 ▸ hbucket_sum j₃ hj3)
          · exact ⟨dtq3, hdtq3, hq3_e0⟩
        obtain ⟨dt3', hdt3', hq3_e0⟩ := hex3
        exact vertChunk_q_three_distinct_false hu hinfo (hxqJ j₁ hj1) (hxqJ j₂ hj2) (hxqJ j₃ hj3)
          hxq_ne hxq_ne_13 hxq_ne_23 hdt1 hdt2 hdt3'
          (ht_e0 ▸ hq1) ((hteq.symm.trans ht_e0) ▸ hq2) hq3_e0
      · exact hxq_ne (vertChunk_q_no_e2_dup hu hinfo (hxqJ j₁ hj1) (hxqJ j₂ hj2)
          hdt1 hdt2 (ht_e2 ▸ hq1) ((hteq.symm.trans ht_e2) ▸ hq2))
  · exact absurd hq1 (hq_not_e1 j₁ hj1 dt1 hdt1 hd32 (hteq.trans ht2_eq))
  · exact absurd hq2 (hq_not_e1 j₂ hj2 dt2 hdt2 hd3 (hteq.symm.trans ht1_eq))
  · obtain ⟨he0, he1, _, h01, _, _⟩ := deg3_edges_props hu hd3
    exact hxp_ne (vertChunk_pDiff_unique hu (hxpJ j₁ hj1) (hxpJ j₂ hj2)
      (fun dt hdt h ↦ p0_ne_pD hu he0 he1 hdt hdtp1 h01 (h.symm.trans hp1))
      (fun dt hdt h ↦ p0_ne_pD hu he0 he1 hdt hdtp2 h01 (h.symm.trans hp2))
      (fun e he dt hdt h ↦ pD_ne_q hu he0 he1 he hdtp1 hdt (hp1.symm.trans h))
      (fun e he dt hdt h ↦ pD_ne_q hu he0 he1 he hdtp2 hdt (hp2.symm.trans h)))

private lemma hvert_deg_one_aux {Φ : ThreeSATInstance} (hpos : 0 < Φ.clauses.length)
    (S : Fin ((threeSATToRestrictedThreePartition Φ).length / 3) → Finset ℕ)
    (hdisj : Pairwise fun j₁ j₂ ↦ Disjoint (S j₁) (S j₂))
    (hcs : ∀ j, (S j).card = 3 ∧
      (S j).sum id = RestrictedThreePartition.targetSum (threeSATToRestrictedThreePartition Φ))
    (hcov : ∀ a, a ∈ threeSATToRestrictedThreePartition Φ ↔ ∃ j, a ∈ S j)
    (bc : Fin ((threeSATToRestrictedThreePartition Φ).length / 3) → BucketClass Φ)
    (hbc : ∀ j, S j = (bc j).toFinset)
    (chosen : ℕ → Bool)
    (hchosen_spec : ∀ t, chosen t = true ↔
      ∃ (j : Fin ((threeSATToRestrictedThreePartition Φ).length / 3)) (c : ℕ), c < 3 ∧
        lItem (numVerts Φ) (numTriples Φ) c t true ∈ S j ∧
        ∀ t' ht' b', bc j ≠ .lTriple t' ht' b')
    (u : ℕ) (hu : u < numVerts Φ) :
    ((vertInc Φ u).filter fun t ↦ chosen t).length = 1 := by
  have hT_eq := targetSum_xs_eq hpos
  let J := (Finset.univ : Finset (Fin ((threeSATToRestrictedThreePartition Φ).length / 3))).filter
    fun j ↦ ∃ a ∈ S j, a ∈ vertChunk Φ u
  have hJ_props : ∀ j ∈ J, ∃ (t : ℕ) (b : Bool) (xp xq : ℕ) (ht : t ∈ vertInc Φ u)
      (hxp : xp ∈ vertChunk Φ u) (hxq : xq ∈ vertChunk Φ u) (hpair : _),
      bc j = .pql u hu t b xp xq ht hxp hxq hpair := by
    intro j hj; obtain ⟨a, haSj, haV⟩ := (Finset.mem_filter.mp hj).2; rw [hbc j] at haSj
    rcases hbcj : bc j with ⟨t, ht, b⟩ | ⟨u', hu', t, b, xp, xq, ht, hxp, hxq, hpair⟩
    · simp only [hbcj, BucketClass.toFinset_lTriple,
        Finset.mem_insert, Finset.mem_singleton] at haSj
      rcases haSj with rfl | rfl | rfl <;> exact absurd rfl (lItem_d3_ne_pq hu ht b haV)
    · simp only [hbcj, BucketClass.toFinset_pql,
        Finset.mem_insert, Finset.mem_singleton] at haSj
      have hu_eq : u' = u := by
        rcases haSj with rfl | rfl | haSj
        · exact vertChunk_d3_inj hu' hu hxp haV
        · exact vertChunk_d3_inj hu' hu hxq haV
        · exact absurd haSj.symm (lItem_d3_ne_pq hu
            ((vertInc_props hu').2.2 t ht) b haV)
      subst hu_eq; exact ⟨t, b, xp, xq, ht, hxp, hxq, hpair, rfl⟩
  choose tJ bJ xpJ xqJ htJ hxpJ hxqJ hpairJ hbcJ using hJ_props
  have hV_sub : (vertChunk Φ u).toFinset ⊆ J.biUnion fun j ↦ S j ∩ (vertChunk Φ u).toFinset := by
    intro x hx; have hxV : x ∈ vertChunk Φ u := List.mem_toFinset.mp hx
    have hxs : x ∈ threeSATToRestrictedThreePartition Φ := by
      have hm0 : Φ.clauses.length ≠ 0 := Nat.ne_of_gt hpos
      rw [threeSATToRestrictedThreePartition_eq]
      simp only [hm0, ↓reduceIte, List.mem_append,
        List.mem_flatMap, List.mem_range]; exact Or.inr ⟨u, hu, hxV⟩
    obtain ⟨j, hj⟩ := (hcov x).mp hxs
    exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨x, hj, hxV⟩⟩,
      Finset.mem_inter.mpr ⟨hj, hx⟩⟩
  have hpart_V : J.biUnion (fun j ↦ S j ∩ (vertChunk Φ u).toFinset) = (vertChunk Φ u).toFinset :=
    Finset.Subset.antisymm (Finset.biUnion_subset.mpr fun _ _ ↦ Finset.inter_subset_right) hV_sub
  have hdisj_V : (J : Set _).PairwiseDisjoint fun j ↦ S j ∩ (vertChunk Φ u).toFinset :=
    fun j₁ _ j₂ _ hne ↦ Disjoint.mono Finset.inter_subset_left Finset.inter_subset_left (hdisj hne)
  have hmem_J : ∀ j, (∃ a ∈ S j, a ∈ vertChunk Φ u) → j ∈ J :=
    fun _ h ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩
  clear_value J
  have hSj : ∀ j (hj : j ∈ J), S j = {xpJ j hj, xqJ j hj,
      lItem (numVerts Φ) (numTriples Φ) (vcls Φ.numVars Φ.clauses.length u) (tJ j hj) (bJ j hj)} :=
    fun j hj ↦ by rw [hbc j, hbcJ j hj]; rfl
  have hslice_eq : ∀ (j : Fin ((threeSATToRestrictedThreePartition Φ).length / 3)) (hj : j ∈ J),
      S j ∩ (vertChunk Φ u).toFinset = {xpJ j hj, xqJ j hj} := by
    intro j hj; ext x
    simp only [Finset.mem_inter, List.mem_toFinset, hSj j hj,
      Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨rfl | rfl | rfl, hxV⟩
      · exact Or.inl rfl
      · exact Or.inr rfl
      · exfalso; exact lItem_d3_ne_pq hu ((vertInc_props hu).2.2 _ (htJ j hj)) (bJ j hj) hxV rfl
    · rintro (rfl | rfl)
      · exact ⟨Or.inl rfl, hxpJ j hj⟩
      · exact ⟨Or.inr (Or.inl rfl), hxqJ j hj⟩
  have hxp_ne_xq : ∀ j (hj : j ∈ J), xpJ j hj ≠ xqJ j hj := by
    intro j hj heq; have hc := (hcs j).1
    rw [hSj j hj, heq, Finset.insert_idem] at hc
    have hle := Finset.card_insert_le (xqJ j hj)
      ({lItem (numVerts Φ) (numTriples Φ) (vcls Φ.numVars Φ.clauses.length u) (tJ j hj) (bJ j hj)} :
        Finset ℕ)
    simp only [Finset.card_singleton] at hle; omega
  have hJ_card : J.card = (vertInc Φ u).length := by
    have hc1 : (vertChunk Φ u).toFinset.card = 2 * J.card := by
      rw [← hpart_V, Finset.card_biUnion hdisj_V]
      calc ∑ j ∈ J, (S j ∩ (vertChunk Φ u).toFinset).card
          = ∑ j ∈ J, 2 := Finset.sum_congr rfl fun j hj ↦ by
              rw [hslice_eq j hj, Finset.card_pair (hxp_ne_xq j hj)]
        _ = 2 * J.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
    rw [List.toFinset_card_of_nodup (vertChunk_nodup hu)] at hc1
    have hvc : (vertChunk Φ u).length = 2 * (vertInc Φ u).length := by
      rw [vertChunk_def, vertInc_def]; dsimp only []
      rcases hinfo : (vertEdgeInfo Φ u).1 with _ | _ <;> simp
    omega
  have hsum_d0_V : (∑ x ∈ (vertChunk Φ u).toFinset, x % 20) = ((vertChunk Φ u).map (· % 20)).sum :=
    by rw [← List.sum_toFinset _ (vertChunk_nodup hu)]
  have hsum_d0_J : (∑ x ∈ (vertChunk Φ u).toFinset, x % 20) =
      ∑ j ∈ J.attach, (xpJ j.1 j.2 % 20 + xqJ j.1 j.2 % 20) := by
    rw [← hpart_V, Finset.sum_biUnion hdisj_V, ← Finset.sum_attach]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hslice_eq j.1 j.2, Finset.sum_pair (hxp_ne_xq j.1 j.2)]
  have hbucket_d0 : ∀ j (hj : j ∈ J), xpJ j hj % 20 + xqJ j hj % 20 +
      lItem (numVerts Φ) (numTriples Φ) (vcls Φ.numVars Φ.clauses.length u)
        (tJ j hj) (bJ j hj) % 20 = 6 := by
    intro j hj; have hT := (hcs j).2.trans hT_eq
    rw [hSj j hj] at hT
    have hxl : xpJ j hj ≠ lItem (numVerts Φ) (numTriples Φ)
        (vcls Φ.numVars Φ.clauses.length u) (tJ j hj) (bJ j hj) :=
      fun heq ↦ lItem_d3_ne_pq hu ((vertInc_props hu).2.2 _ (htJ j hj)) (bJ j hj)
        (hxpJ j hj) heq.symm
    have hql : xqJ j hj ≠ lItem (numVerts Φ) (numTriples Φ)
        (vcls Φ.numVars Φ.clauses.length u) (tJ j hj) (bJ j hj) :=
      fun heq ↦ lItem_d3_ne_pq hu ((vertInc_props hu).2.2 _ (htJ j hj)) (bJ j hj)
        (hxqJ j hj) heq.symm
    rw [Finset.sum_insert (by simp [hxp_ne_xq j hj, hxl]),
      Finset.sum_insert (by simp [hql]), Finset.sum_singleton] at hT
    dsimp only [id_eq] at hT; have hm := congrArg (· % 20) hT
    have hTmod : targetT (numVerts Φ) (numTriples Φ) % 20 = 6 := by
      rw [targetT_def, digitPack_def]
      have hf : 19 * (20 * (15 * numTriples Φ + 5) * (15 * numTriples Φ ^ 2 + 5) *
          (10 * numVerts Φ + 5) * (10 * numVerts Φ ^ 2 + 5)) +
          6 * numVerts Φ ^ 2 * (20 * (15 * numTriples Φ + 5) * (15 * numTriples Φ ^ 2 + 5) *
            (10 * numVerts Φ + 5)) +
          6 * numVerts Φ * (20 * (15 * numTriples Φ + 5) * (15 * numTriples Φ ^ 2 + 5)) +
          9 * numTriples Φ ^ 2 * (20 * (15 * numTriples Φ + 5)) + 9 * numTriples Φ * 20 + 6 =
          6 + 20 * (9 * numTriples Φ + (15 * numTriples Φ + 5) * (9 * numTriples Φ ^ 2 +
            (15 * numTriples Φ ^ 2 + 5) * (6 * numVerts Φ + (10 * numVerts Φ + 5) *
              (6 * numVerts Φ ^ 2 + (10 * numVerts Φ ^ 2 + 5) * 19)))) := by ring
      rw [hf, Nat.add_mul_mod_self_left]
    rw [hTmod] at hm
    have h1 : xpJ j hj % 20 ≤ 5 := vertChunk_mod_twenty_le_five hu (hxpJ j hj)
    have h2 : xqJ j hj % 20 ≤ 5 := vertChunk_mod_twenty_le_five hu (hxqJ j hj)
    have h3 : lItem (numVerts Φ) (numTriples Φ)
        (vcls Φ.numVars Φ.clauses.length u) (tJ j hj) (bJ j hj) % 20 ≤ 4 := by
      rw [mod_twenty_lItem]; by_cases hb : bJ j hj = true <;>
        by_cases hc : vcls Φ.numVars Φ.clauses.length u = 0 <;> simp [hb, hc]
    have hlt20 : xpJ j hj % 20 + (xqJ j hj % 20 + lItem (numVerts Φ) (numTriples Φ)
        (vcls Φ.numVars Φ.clauses.length u) (tJ j hj) (bJ j hj) % 20) < 20 := by omega
    have hm' : (xpJ j hj % 20 + (xqJ j hj % 20 + lItem (numVerts Φ) (numTriples Φ)
        (vcls Φ.numVars Φ.clauses.length u) (tJ j hj) (bJ j hj) % 20)) % 20 = 6 := by
      simpa [Nat.add_mod] using hm
    rw [Nat.mod_eq_of_lt hlt20] at hm'
    omega
  have htrue_cnt : (J.attach.filter fun j ↦ bJ j.1 j.2 = true).card = 1 := by
    have hsum_all : (∑ j ∈ J.attach, (xpJ j.1 j.2 % 20 + xqJ j.1 j.2 % 20)) +
        (∑ j ∈ J.attach, lItem (numVerts Φ) (numTriples Φ)
          (vcls Φ.numVars Φ.clauses.length u) (tJ j.1 j.2) (bJ j.1 j.2) % 20) =
        6 * J.card := by
      rw [← Finset.sum_add_distrib]
      calc ∑ j ∈ J.attach, (xpJ j.1 j.2 % 20 + xqJ j.1 j.2 % 20 +
            lItem (numVerts Φ) (numTriples Φ)
              (vcls Φ.numVars Φ.clauses.length u) (tJ j.1 j.2) (bJ j.1 j.2) % 20)
          = ∑ _j ∈ J.attach, 6 := Finset.sum_congr rfl fun j _ ↦ hbucket_d0 j.1 j.2
        _ = 6 * J.card := by simp [mul_comm]
    have h1 : (∑ j ∈ J.attach, (xpJ j.1 j.2 % 20 + xqJ j.1 j.2 % 20)) =
        ((vertChunk Φ u).map (· % 20)).sum := hsum_d0_J.symm.trans hsum_d0_V
    have hv := vertChunk_mod_twenty_sum hu
    by_cases hc0 : vcls Φ.numVars Φ.clauses.length u = 0
    · have hpt0 : ∀ j ∈ J.attach, lItem (numVerts Φ) (numTriples Φ)
          (vcls Φ.numVars Φ.clauses.length u) (tJ j.1 j.2) (bJ j.1 j.2) % 20 =
          4 - (if bJ j.1 j.2 = true then 2 else 0) := by
        intro j _; rw [mod_twenty_lItem]; cases bJ j.1 j.2 <;> simp [hc0]
      have hsub_sum : (∑ j ∈ J.attach, (4 - if bJ j.1 j.2 = true then 2 else 0)) +
          (∑ j ∈ J.attach, if bJ j.1 j.2 = true then 2 else 0) = 4 * J.card := by
        rw [← Finset.sum_add_distrib]
        calc ∑ j ∈ J.attach, ((4 - if bJ j.1 j.2 = true then 2 else 0) +
              (if bJ j.1 j.2 = true then 2 else 0))
            = ∑ _j ∈ J.attach, 4 := Finset.sum_congr rfl fun j _ ↦ by
                cases bJ j.1 j.2 <;> simp
          _ = 4 * J.card := by simp [mul_comm]
      have h2sum : (∑ j ∈ J.attach, if bJ j.1 j.2 = true then 2 else 0) =
          2 * (J.attach.filter fun j ↦ bJ j.1 j.2 = true).card := by
        rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_comm]
      rw [h1, Finset.sum_congr rfl hpt0, hJ_card] at hsum_all
      simp only [hc0, ↓reduceIte] at hv hsum_all; omega
    · have hpt1 : ∀ j ∈ J.attach, lItem (numVerts Φ) (numTriples Φ)
          (vcls Φ.numVars Φ.clauses.length u) (tJ j.1 j.2) (bJ j.1 j.2) % 20 =
          1 + (if bJ j.1 j.2 = true then 1 else 0) := by
        intro j _; rw [mod_twenty_lItem]; cases bJ j.1 j.2 <;> simp [hc0]
      rw [h1, Finset.sum_congr rfl hpt1, Finset.sum_add_distrib, Finset.sum_const,
        Finset.card_attach, smul_eq_mul, mul_one, ← Finset.sum_filter, Finset.sum_const,
        smul_eq_mul, mul_one, hJ_card] at hsum_all
      simp only [hc0, ↓reduceIte] at hv hsum_all
      have hpos_d : 0 < (vertInc Φ u).length := by
        rcases (vertInc_props hu).2.1 with h | h <;> omega
      omega
  have htJ_inj : ∀ j₁ (hj1 : j₁ ∈ J) j₂ (hj2 : j₂ ∈ J),
      tJ j₁ hj1 = tJ j₂ hj2 → j₁ = j₂ := fun _ hj1 _ hj2 hteq ↦
    hvert_tJ_inj_aux hpos S hdisj hcs hu J hJ_card tJ bJ xpJ xqJ htJ hxpJ hxqJ
      hxp_ne_xq hSj hpairJ hj1 hj2 hteq
  have hchosen_eq : ∀ j (hj : j ∈ J), chosen (tJ j hj) = bJ j hj := by
    intro j hj
    have hlt_j := (vertInc_props hu).2.2 _ (htJ j hj)
    have hlt_c := vcls_lt_three Φ.numVars Φ.clauses.length u
    rw [Bool.eq_iff_iff, hchosen_spec]
    constructor
    · rintro ⟨j', c', hc', hl_in_j', hnot_lTriple⟩
      by_contra hbf
      have hbf' : bJ j hj = false := Bool.eq_false_iff.mpr hbf
      have hl_true_mem : lItem (numVerts Φ) (numTriples Φ) (vcls Φ.numVars Φ.clauses.length u)
          (tJ j hj) true ∈ threeSATToRestrictedThreePartition Φ := by
        have hm0 : Φ.clauses.length ≠ 0 := Nat.ne_of_gt hpos
        rw [threeSATToRestrictedThreePartition_eq]
        simp only [hm0, ↓reduceIte, List.mem_append, List.mem_flatMap, List.mem_range]
        left; refine ⟨tJ j hj, hlt_j, ?_⟩
        rcases (by omega : vcls Φ.numVars Φ.clauses.length u = 0 ∨
            vcls Φ.numVars Φ.clauses.length u = 1 ∨
            vcls Φ.numVars Φ.clauses.length u = 2) with hc | hc | hc <;>
          (rw [lChunk_def]; simp [hc])
      obtain ⟨j_t, hj_t⟩ := (hcov _).mp hl_true_mem
      rcases hbc_jt : bc j_t with ⟨t0, ht0, b0⟩ |
          ⟨u_t, hu_t, t_t, b_t, xp_t, xq_t, ht_t, hxp_t, hxq_t, _⟩
      · have hj_t' := hj_t
        rw [hbc j_t, hbc_jt] at hj_t'
        simp only [BucketClass.toFinset_lTriple] at hj_t'
        simp only [Finset.mem_insert, Finset.mem_singleton] at hj_t'
        have htb : tJ j hj = t0 ∧ b0 = true := by
          rcases hj_t' with h0 | h0 | h0
          · have he := (lItem_eq_iff hlt_c (by omega) hlt_j ht0).mp h0; exact ⟨he.2.1, he.2.2.symm⟩
          · have he := (lItem_eq_iff hlt_c (by omega) hlt_j ht0).mp h0; exact ⟨he.2.1, he.2.2.symm⟩
          · have he := (lItem_eq_iff hlt_c (by omega) hlt_j ht0).mp h0; exact ⟨he.2.1, he.2.2.symm⟩
        have hc'_in_jt : lItem (numVerts Φ) (numTriples Φ) c' (tJ j hj) true ∈ S j_t := by
          rw [hbc j_t, hbc_jt]
          rw [BucketClass.toFinset_lTriple]
          rw [← htb.1, htb.2]
          rcases (by omega : c' = 0 ∨ c' = 1 ∨ c' = 2) with rfl | rfl | rfl <;> simp
        have hjj : j' = j_t := by
          by_contra hne_jj
          exact Finset.disjoint_left.mp (hdisj hne_jj) hl_in_j' hc'_in_jt
        exact hnot_lTriple t0 ht0 b0 (hjj ▸ hbc_jt)
      · have hj_t' := hj_t
        rw [hbc j_t, hbc_jt] at hj_t'
        simp only [BucketClass.toFinset_pql] at hj_t'
        simp only [Finset.mem_insert, Finset.mem_singleton] at hj_t'
        have hl_eq : lItem (numVerts Φ) (numTriples Φ) (vcls Φ.numVars Φ.clauses.length u)
            (tJ j hj) true =
            lItem (numVerts Φ) (numTriples Φ) (vcls Φ.numVars Φ.clauses.length u_t) t_t b_t := by
          rcases hj_t' with h0 | h0 | h0
          · exact absurd h0 (lItem_d3_ne_pq hu_t hlt_j true hxp_t)
          · exact absurd h0 (lItem_d3_ne_pq hu_t hlt_j true hxq_t)
          · exact h0
        have he := (lItem_eq_iff hlt_c (vcls_lt_three _ _ u_t) hlt_j
          ((vertInc_props hu_t).2.2 _ ht_t)).mp hl_eq
        have hu_eq : u_t = u := by
          have h1 := (mem_vertInc_iff hu_t hlt_j).mp (he.2.1 ▸ ht_t)
          have h2 := (mem_vertInc_iff hu hlt_j).mp (htJ j hj)
          rw [← he.1, h2] at h1
          exact h1.symm
        subst hu_eq
        have hjt_in_J : j_t ∈ J :=
          hmem_J j_t ⟨xp_t, by rw [hbc j_t, hbc_jt]; simp [BucketClass.toFinset_pql], hxp_t⟩
        have ht_jt_eq : tJ j_t hjt_in_J = tJ j hj := by
          have h1 := hbcJ j_t hjt_in_J; rw [hbc_jt] at h1; injection h1 with _ ht_eq
          exact ht_eq.symm.trans he.2.1.symm
        have hj_eq : j_t = j := htJ_inj j_t hjt_in_J j hj ht_jt_eq
        subst hj_eq
        have h1 := hbcJ j_t hj; rw [hbc_jt] at h1; injection h1 with _ _ hb_eq
        have : true = false := he.2.2.trans (hb_eq.trans hbf')
        exact Bool.noConfusion this
    · intro hb
      refine ⟨j, vcls Φ.numVars Φ.clauses.length u, hlt_c, ?_, ?_⟩
      · rw [hSj j hj, hb]; simp
      · intro t' ht' b' hbad
        rw [hbcJ j hj] at hbad; nomatch hbad
  have himg_eq : J.attach.image (fun j ↦ tJ j.1 j.2) = (vertInc Φ u).toFinset := by
    refine Finset.eq_of_subset_of_card_le
      (fun x hx ↦ by
        obtain ⟨j, _, hjx⟩ := Finset.mem_image.mp hx
        exact hjx ▸ List.mem_toFinset.mpr (htJ j.1 j.2)) ?_
    rw [Finset.card_image_of_injOn (fun j₁ _ j₂ _ h ↦ Subtype.ext (htJ_inj j₁.1 j₁.2 j₂.1 j₂.2 h)),
      Finset.card_attach, hJ_card, List.toFinset_card_of_nodup (vertInc_props hu).1]
  have hflt_img : (J.attach.filter fun j ↦ bJ j.1 j.2 = true).image (fun j ↦ tJ j.1 j.2) =
      ((vertInc Φ u).filter fun t ↦ chosen t).toFinset := by
    ext t
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_attach, true_and,
      List.mem_toFinset, List.mem_filter]
    constructor
    · rintro ⟨j, hb, rfl⟩; exact ⟨htJ j.1 j.2, by rw [hchosen_eq j.1 j.2, hb]⟩
    · rintro ⟨ht_mem, hch⟩
      have ht_img : t ∈ J.attach.image (fun j ↦ tJ j.1 j.2) :=
        himg_eq ▸ List.mem_toFinset.mpr ht_mem
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp ht_img
      exact ⟨j, by rw [← hchosen_eq j.1 j.2]; exact hch, rfl⟩
  have hflt_nodup : ((vertInc Φ u).filter fun t ↦ chosen t).Nodup :=
    (vertInc_props hu).1.filter _
  rw [← List.toFinset_card_of_nodup hflt_nodup, ← hflt_img,
    Finset.card_image_of_injOn (fun j₁ _ j₂ _ h ↦ Subtype.ext (htJ_inj j₁.1 j₁.2 j₂.1 j₂.2 h)),
    htrue_cnt]

/-- Soundness of `threeSATToRestrictedThreePartition`: if the reduced list is a yes-instance of
`Restricted-3-Partition`, then `Φ` is satisfiable. -/
public theorem threeSATToRestrictedThreePartition_sound (Φ : ThreeSATInstance)
    (h : threeSATToRestrictedThreePartition Φ ∈ restrictedThreePartitionLanguage) :
    Φ ∈ threeSATLanguage := by
  rw [mem_threeSATLanguage_iff, ThreeSATInstance.isSatisfiable_iff]
  rcases Nat.eq_zero_or_pos Φ.clauses.length with hm0 | hpos
  · exact ⟨fun _ ↦ false, fun c hc ↦ absurd (List.length_pos_of_mem hc) (by omega)⟩
  rw [mem_restrictedThreePartitionLanguage_iff] at h
  obtain ⟨_, S, hdisj, hcs, hcov⟩ := h
  have hT_eq := targetSum_xs_eq hpos
  have hdec : ∀ j : Fin ((threeSATToRestrictedThreePartition Φ).length / 3),
      ∃ bc : BucketClass Φ, S j = bc.toFinset := fun j ↦
    decode_bucket hpos (fun x hx ↦ List.mem_toFinset.mpr ((hcov x).mpr ⟨j, hx⟩))
      (hcs j).1 ((hcs j).2.trans hT_eq)
  choose bc hbc using hdec
  classical
  let chosen (t : ℕ) : Bool := decide
    (∃ (j : Fin ((threeSATToRestrictedThreePartition Φ).length / 3))
      (c : ℕ), c < 3 ∧ lItem (numVerts Φ) (numTriples Φ) c t true ∈ S j ∧
      ∀ t' ht' b', bc j ≠ .lTriple t' ht' b')
  have hvert_deg_one : ∀ u < numVerts Φ,
      ((vertInc Φ u).filter fun t ↦ chosen t).length = 1 :=
    hvert_deg_one_aux hpos S hdisj hcs hcov bc hbc chosen (fun _ ↦ by simp [chosen])
  let nE := ringHalf Φ; let E := edgeCnt Φ
  have hE_eq : E = 3 * Φ.clauses.length := rfl
  have hE_pos : 0 < E := by omega
  have hvar_alt : ∀ (v : Fin Φ.numVars) (e : ℕ) (he : e < E),
      chosen (2 * (v.1 * E + e) + 1) = !chosen (2 * (v.1 * E + e)) ∧
      chosen (2 * (v.1 * E + (if e = 0 then E - 1 else e - 1)) + 1) =
        !chosen (2 * (v.1 * E + e)) := by
    intro v e he
    have hu1 : nE + (v.1 * E + e) < numVerts Φ := by
      rw [numVerts_eq]; have := mul_edge_lt_ringHalf v.2 he; dsimp [nE, E] at *; omega
    have h1 := hvert_deg_one (nE + (v.1 * E + e)) hu1
    rw [vertInc_r1 (by omega) (by have := mul_edge_lt_ringHalf v.2 he; dsimp [nE, E] at *; omega),
      show nE + (v.1 * E + e) - nE = v.1 * E + e by omega] at h1
    have hp1 : chosen (2 * (v.1 * E + e) + 1) = !chosen (2 * (v.1 * E + e)) := by
      simp only [List.filter_cons, List.filter_nil] at h1
      cases hc0 : chosen (2 * (v.1 * E + e)) <;> cases hc1 : chosen (2 * (v.1 * E + e) + 1) <;>
        simp only [hc0, hc1, Bool.false_eq_true, ↓reduceIte, List.length_cons,
          List.length_nil] at h1 <;> first | rfl | omega
    have hu0 : v.1 * E + e < nE := mul_edge_lt_ringHalf v.2 he
    have hu0_V : v.1 * E + e < numVerts Φ := by
      rw [numVerts_eq]; dsimp [nE, E] at *; omega
    have h0 := hvert_deg_one (v.1 * E + e) hu0_V
    rw [vertInc_r0 hu0] at h0
    have hdm := div_mod_mul_left (a := v.1) he
    rw [hdm.1, hdm.2] at h0
    have hp0 : chosen (2 * (v.1 * E + (if e = 0 then E - 1 else e - 1)) + 1) =
        !chosen (2 * (v.1 * E + e)) := by
      dsimp only [E] at h0 ⊢; rw [edgeCnt_def] at h0 ⊢
      simp only [List.filter_cons, List.filter_nil] at h0
      cases hc0 : chosen (2 * (v.1 * (3 * Φ.clauses.length) + e)) <;>
        cases hc1 : chosen (2 * (v.1 * (3 * Φ.clauses.length) +
          if e = 0 then 3 * Φ.clauses.length - 1 else e - 1) + 1) <;>
        simp only [hc0, hc1, Bool.false_eq_true, ↓reduceIte, List.length_cons,
          List.length_nil] at h0 <;> first | rfl | omega
    exact ⟨hp1, hp0⟩
  have hvar_const : ∀ (v : Fin Φ.numVars) (e : ℕ) (he : e < E),
      chosen (2 * (v.1 * E + e)) = chosen (2 * (v.1 * E)) := by
    intro v e he; induction e with
    | zero => simp
    | succ k ih =>
      have hk : k < E := by omega
      have h1 := (hvar_alt v (k + 1) he).2
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel] at h1
      have h2 := (hvar_alt v k hk).1
      cases hb1 : chosen (2 * (v.1 * E + (k + 1))) <;>
        cases hb0 : chosen (2 * (v.1 * E + k)) <;> simp_all
  refine ⟨fun v ↦ chosen (2 * (v.1 * E)), fun c hc ↦ ?_⟩
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hc
  by_contra hnot_sat
  let cb := 2 * nE + 16 * j
  let p : Fin 16 → Bool := fun r ↦ chosen (cb + r.1)
  have hslot_forced : ∀ s : Fin 3,
      ((clauseIncLocal (2 * s.1)).filter
        fun r ↦ if hr : r < 16 then p ⟨r, hr⟩ else false).length = 1 ∧
      ((clauseIncLocal (2 * s.1 + 1)).filter
        fun r ↦ if hr : r < 16 then p ⟨r, hr⟩ else false).length = 0 := by
    intro s; let e := 3 * j + s.1; have he : e < E := by omega
    let v := slotVar Φ e; have hv : v < Φ.numVars := slotVar_lt he
    have hu2 : 2 * nE + (v * E + e) < numVerts Φ := by
      rw [numVerts_eq]; have := mul_edge_lt_ringHalf hv he; dsimp [nE, E] at *; omega
    have hu3 : 3 * nE + e < numVerts Φ := by rw [numVerts_eq]; dsimp [nE, E] at *; omega
    have h2 := hvert_deg_one (2 * nE + (v * E + e)) hu2
    have h3 := hvert_deg_one (3 * nE + e) hu3
    have hdm := div_mod_mul_left (a := v) he
    have hsub2 : 2 * nE + (v * E + e) - 2 * nE = v * E + e := by omega
    rw [vertInc_r2_eq (by omega) (by have := mul_edge_lt_ringHalf hv he; dsimp [nE, E] at *; omega)
      (by rw [hsub2, hdm.1, hdm.2]), hsub2, hdm.2] at h2
    have he_div : e / 3 = j := by dsimp [e]; omega
    have he_mod : e % 3 = s.1 := by dsimp [e]; omega
    rw [he_div, he_mod, List.filter_cons, List.filter_map] at h2
    rw [vertInc_r3 (by omega) (by omega),
      show 3 * ringHalf Φ + e - 3 * ringHalf Φ = e by omega,
      he_div, he_mod, List.filter_cons, List.filter_map] at h3
    have h2_filt : ((clauseIncLocal (2 * s.1)).filter
          (chosen ∘ fun r ↦ 2 * ringHalf Φ + 16 * j + r)) =
        ((clauseIncLocal (2 * s.1)).filter
          fun r ↦ if hr : r < 16 then p ⟨r, hr⟩ else false) := by
      refine List.filter_congr fun r hr ↦ ?_
      have hr16 : r < 16 := (clauseIncLocal_props ⟨2 * s.1, by omega⟩).2.1 r hr
      simp [p, cb, nE, hr16]
    have h3_filt : ((clauseIncLocal (2 * s.1 + 1)).filter
          (chosen ∘ fun r ↦ 2 * ringHalf Φ + 16 * j + r)) =
        ((clauseIncLocal (2 * s.1 + 1)).filter
          fun r ↦ if hr : r < 16 then p ⟨r, hr⟩ else false) := by
      refine List.filter_congr fun r hr ↦ ?_
      have hr16 : r < 16 := (clauseIncLocal_props ⟨2 * s.1 + 1, by omega⟩).2.1 r hr
      simp [p, cb, nE, hr16]
    rw [h2_filt] at h2; rw [h3_filt] at h3
    have htau_v : chosen (2 * (v * E + e)) = chosen (2 * (v * E)) := hvar_const ⟨v, hv⟩ e he
    have htau_v1 : chosen (2 * (v * E + e) + 1) = !chosen (2 * (v * E)) := by
      rw [(hvar_alt ⟨v, hv⟩ e he).1, htau_v]
    have hnot_lit : chosen (2 * (v * E)) ≠ slotPol Φ e := fun heq ↦
      hnot_sat ((slot_eval_eq_satisfies j hj _).mpr ⟨s, heq⟩)
    dsimp only [v, E] at htau_v htau_v1 h2 h3 hnot_lit
    cases hpol : slotPol Φ e <;> cases hcv : chosen (2 * (slotVar Φ e * edgeCnt Φ))
    · exact absurd (hcv.trans hpol.symm) hnot_lit
    · simp only [hpol, Bool.false_eq_true, ↓reduceIte, htau_v1, hcv, Bool.not_true,
        List.length_map] at h2
      simp only [hpol, Bool.false_eq_true, ↓reduceIte, add_zero, htau_v, hcv, List.length_cons,
        List.length_map] at h3
      exact ⟨h2, by omega⟩
    · simp only [hpol, ↓reduceIte, add_zero, htau_v, hcv, Bool.false_eq_true,
        List.length_map] at h2
      simp only [hpol, ↓reduceIte, htau_v1, hcv, Bool.not_false, List.length_cons,
        List.length_map] at h3
      exact ⟨h2, by omega⟩
    · exact absurd (hcv.trans hpol.symm) hnot_lit
  have h6_p : ∀ k : Fin 21, 6 ≤ k.1 →
      ((clauseIncLocal k.1).filter fun r ↦
        if hr : r < 16 then p ⟨r, hr⟩ else false).length = 1 := by
    intro k hk
    have hu_lt : localVertToGlobal Φ j k.1 < numVerts Φ := (localVertToGlobal_props hj k.2).1
    have h1 := hvert_deg_one (localVertToGlobal Φ j k.1) hu_lt
    have hu_ge : 3 * ringHalf Φ + edgeCnt Φ ≤ localVertToGlobal Φ j k.1 := by
      rw [localVertToGlobal_def]; simp only [show ¬k.1 < 6 by omega, ↓reduceIte]; omega
    rw [vertInc_r4 hu_ge] at h1
    have hk_eq : 6 + (localVertToGlobal Φ j k.1 - (3 * ringHalf Φ + edgeCnt Φ)) % 15 = k.1 := by
      rw [localVertToGlobal_def]; simp only [show ¬k.1 < 6 by omega, ↓reduceIte]
      have hdm := div_mod_mul_left (a := j) (show k.1 - 6 < 15 by omega)
      rw [show 3 * ringHalf Φ + edgeCnt Φ + 15 * j + (k.1 - 6) -
        (3 * ringHalf Φ + edgeCnt Φ) = j * 15 + (k.1 - 6) by omega, hdm.2]; omega
    have hj_eq : (localVertToGlobal Φ j k.1 - (3 * ringHalf Φ + edgeCnt Φ)) / 15 = j := by
      rw [localVertToGlobal_def]; simp only [show ¬k.1 < 6 by omega, ↓reduceIte]
      have hdm := div_mod_mul_left (a := j) (show k.1 - 6 < 15 by omega)
      rw [show 3 * ringHalf Φ + edgeCnt Φ + 15 * j + (k.1 - 6) -
        (3 * ringHalf Φ + edgeCnt Φ) = j * 15 + (k.1 - 6) by omega, hdm.1]
    rw [hk_eq, hj_eq, List.filter_map, List.length_map] at h1
    convert h1 using 2; refine List.filter_congr fun r hr ↦ ?_
    simp [(clauseIncLocal_props k).2.1 r hr, p, cb, nE]
  exfalso; exact clause_gadget_sound p h6_p (hslot_forced ⟨0, by decide⟩).1
    (hslot_forced ⟨0, by decide⟩).2 (hslot_forced ⟨1, by decide⟩).2
    (hslot_forced ⟨2, by decide⟩).1 (hslot_forced ⟨2, by decide⟩).2

end Computability
