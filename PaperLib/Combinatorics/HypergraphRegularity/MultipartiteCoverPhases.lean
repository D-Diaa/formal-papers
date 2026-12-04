/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.HypergraphRegularity.MultipartiteCoverSample
public import PaperLib.Combinatorics.HypergraphRegularity.MultipartiteNibble
public import PaperLib.Combinatorics.HypergraphRegularity.MultipartiteLinkFactor

import PaperLib.Combinatorics.HypergraphRegularity.MultipartiteBalance

/-!
# Cover-Down Phase Lemmas

Modularized, parameter-decoupled phase lemmas for iterative multipartite `K_r`-cover-down
constructions (`PaperLib.SimpleGraph`), proved under standard Lean axioms:

1. `PaperLib.SimpleGraph.bip_crossDegree_eq_right`,
   `PaperLib.SimpleGraph.bip_crossDegree_eq_left`,
   `PaperLib.SimpleGraph.bip_crossDegree_zero_of_notMem`: cross-degree restriction identities for
   bipartite graphs between disjoint vertex finsets.
2. `PaperLib.SimpleGraph.cover_down_nibble_phase`: balances `G \ (H_cd ⊔ restrictGraph G B)` and
   extracts an approximate `K_r`-decomposition `D_nib` with bounded leftover cross-degree.
3. `PaperLib.SimpleGraph.cover_down_cleanup_phase`: absorbs residual `A`-internal edges into
   edge-disjoint `r`-cliques using `H_cd` and `restrictGraph G B_clean`, capping degree load in
   `B_clean` at `D_cap`.
4. `PaperLib.SimpleGraph.cover_down_link_hypotheses`: derives all degree, codegree, reserve-part,
   link-graph minimum-degree, and exponential potential-function bounds for adaptive link-graph
   factor covering.
-/

namespace PaperLib.SimpleGraph

open _root_.SimpleGraph

public section

/-- Cross-degree of an `A`–`B'` bipartite graph from `x ∈ A` to `S` equals its cross-degree to
`B' ∩ S`. -/
lemma bip_crossDegree_eq_right {V : Type*} [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj]
    (A B' S : Finset V) (hdisj : Disjoint A B')
    (hH_bip : ∀ u v, H.Adj u v → (u ∈ A ∧ v ∈ B') ∨ (u ∈ B' ∧ v ∈ A))
    {x : V} (hx : x ∈ A) :
    H.crossDegree S x = H.crossDegree (B' ∩ S) x := by
  rw [crossDegree_def, crossDegree_def]; congr 1; ext w
  simp only [mem_crossNeighbors_iff, Finset.mem_inter]
  exact ⟨fun ⟨hw, hH⟩ ↦ ⟨⟨(hH_bip x w hH).elim (fun h ↦ h.2)
      (fun h ↦ (Finset.disjoint_left.mp hdisj hx h.1).elim), hw⟩, hH⟩,
    fun ⟨⟨_, hw⟩, hH⟩ ↦ ⟨hw, hH⟩⟩

/-- Cross-degree of an `A`–`B'` bipartite graph from `v ∈ B'` to `S` equals its cross-degree to
`A ∩ S`. -/
lemma bip_crossDegree_eq_left {V : Type*} [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj]
    (A B' S : Finset V) (hdisj : Disjoint A B')
    (hH_bip : ∀ u v, H.Adj u v → (u ∈ A ∧ v ∈ B') ∨ (u ∈ B' ∧ v ∈ A))
    {v : V} (hv : v ∈ B') :
    H.crossDegree S v = H.crossDegree (A ∩ S) v :=
  bip_crossDegree_eq_right H B' A S hdisj.symm
    (fun u w h ↦ (hH_bip u w h).symm) hv

/-- Cross-degree of an `A`–`B'` bipartite graph from any vertex outside `A ∪ B'` is `0`. -/
lemma bip_crossDegree_zero_of_notMem {V : Type*}
    (H : SimpleGraph V) [DecidableRel H.Adj]
    (A B' S : Finset V)
    (hH_bip : ∀ u v, H.Adj u v → (u ∈ A ∧ v ∈ B') ∨ (u ∈ B' ∧ v ∈ A))
    {v : V} (hvA : v ∉ A) (hvB : v ∉ B') :
    H.crossDegree S v = 0 := by
  rw [crossDegree_def, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro u hu
  rcases hH_bip v u ((mem_crossNeighbors_iff _ _ _ _).mp hu).2 with ⟨hvA', _⟩ | ⟨hvB', _⟩
  · exact hvA hvA'
  · exact hvB hvB'

/-- Phase 1 of cover-down: balances `G \ (H_cd ⊔ restrictGraph G B)` via
`PaperLib.SimpleGraph.exists_disjoint_balancing_subgraphs` and runs an approximate
`K_r`-decomposition nibble to obtain `D_nib ≤ G \ (H_cd ⊔ restrictGraph G B)` with sparse leftover
cross-degree. -/
lemma cover_down_nibble_phase {r n m Δ : ℕ} (hr : 3 ≤ r)
    (hΔ_pos : 1 ≤ Δ) (hn_bal : 20 * (17 * Δ + 1) ≤ n)
    {η_in η_out q ε_A ε_B ε_G ε_nib : ℝ}
    (hη_out : 0 ≤ η_out) (hq0 : 0 ≤ q) (hεG0 : 0 ≤ ε_G)
    (hm_le_n : m ≤ n)
    (hmin_gap : (m : ℝ) + (q + ε_G) * (n : ℝ) + (17 * (Δ : ℝ) + 1) ≤ (η_in - η_out) * (n : ℝ))
    (hΔ_B : 2 * (1 + q) * ε_B * (m : ℝ) + 2 * ε_G * (n : ℝ) ≤ (Δ : ℝ))
    (hΔ_A : 2 * q * ε_A * (m : ℝ) + 2 * ε_G * (m : ℝ) ≤ (Δ : ℝ))
    (B B_clean : Finset (Fin r × Fin n)) (hBc_sub : B_clean ⊆ B)
    (hBcard : ∀ i : Fin r, (B ∩ multipartitePart r n i).card = m)
    (G H_cd : SimpleGraph (Fin r × Fin n)) [DecidableRel G.Adj] [DecidableRel H_cd.Adj]
    (hdiv : G.IsCliqueDivisibleMultipartite (multipartitePart r n))
    (hmin : (fractionalCliqueDecompThreshold r + η_in) * (n : ℝ) ≤
      (G.multipartiteMinDegree (multipartitePart r n) : ℝ))
    (hB_bal : ∀ v ∈ B, ∀ a b : Fin r, a ≠ v.1 → b ≠ v.1 →
      |(G.crossDegree (B ∩ multipartitePart r n a) v : ℝ) -
        (G.crossDegree (B ∩ multipartitePart r n b) v : ℝ)| ≤ 2 * ε_B * (m : ℝ))
    (hA_bal : ∀ x ∈ Finset.univ \ B, ∀ a b : Fin r, a ≠ x.1 → b ≠ x.1 →
      |(G.crossDegree (B_clean ∩ multipartitePart r n a) x : ℝ) -
        (G.crossDegree (B_clean ∩ multipartitePart r n b) x : ℝ)| ≤ 2 * ε_A * (m : ℝ))
    (hH_le : H_cd ≤ G)
    (hH_bip : ∀ u v, H_cd.Adj u v →
      (u ∈ Finset.univ \ B ∧ v ∈ B_clean) ∨ (u ∈ B_clean ∧ v ∈ Finset.univ \ B))
    (hH_degA : ∀ x ∈ Finset.univ \ B, ∀ c : Fin r, c ≠ x.1 →
      |(H_cd.crossDegree (B_clean ∩ multipartitePart r n c) x : ℝ) -
        q * (G.crossDegree (B_clean ∩ multipartitePart r n c) x : ℝ)| < ε_G * (m : ℝ))
    (hH_degB : ∀ v ∈ B_clean, ∀ a : Fin r, a ≠ v.1 →
      |(H_cd.crossDegree ((Finset.univ \ B) ∩ multipartitePart r n a) v : ℝ) -
        q * (G.crossDegree ((Finset.univ \ B) ∩ multipartitePart r n a) v : ℝ)| < ε_G * (n : ℝ))
    (hNib_n : ∀ (G₂ : SimpleGraph (Fin r × Fin n)) [DecidableRel G₂.Adj],
      G₂.IsCliqueDivisibleMultipartite (multipartitePart r n) →
      (fractionalCliqueDecompThreshold r + η_out) * (n : ℝ) ≤
        (G₂.multipartiteMinDegree (multipartitePart r n) : ℝ) →
      ∃ D : SimpleGraph (Fin r × Fin n),
        D ≤ G₂ ∧ D.HasPureCliqueDecomp r ∧
        ∀ [DecidableRel (G₂ \ D).Adj] (i j : Fin r), j ≠ i → ∀ u : Fin n,
          ((G₂ \ D).crossDegree (multipartitePart r n j) (i, u) : ℝ) ≤ ε_nib * (n : ℝ)) :
    ∃ D_nib : SimpleGraph (Fin r × Fin n),
      D_nib ≤ G \ (H_cd ⊔ restrictGraph G B) ∧ D_nib.HasPureCliqueDecomp r ∧
      (∀ [DecidableRel ((G \ (H_cd ⊔ restrictGraph G B)) \ D_nib).Adj],
        ∀ x : Fin r × Fin n, ∀ j : Fin r, j ≠ x.1 →
          ((G \ (H_cd ⊔ restrictGraph G B)) \ D_nib).crossDegree (multipartitePart r n j) x ≤
            17 * Δ + 1 + Nat.floor (ε_nib * (n : ℝ))) := by
  classical
  let A : Finset (Fin r × Fin n) := Finset.univ \ B
  let G_B0 : SimpleGraph (Fin r × Fin n) := restrictGraph G B
  let G_1 : SimpleGraph (Fin r × Fin n) := G \ (H_cd ⊔ G_B0)
  have hdisj_AB : Disjoint A B_clean :=
    Finset.disjoint_left.mpr fun z hzA hzBc ↦ (Finset.mem_sdiff.mp hzA).2 (hBc_sub hzBc)
  have hn_pos_nat : 0 < n := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn_pos_nat
  have hm_le_nR : (m : ℝ) ≤ (n : ℝ) := by exact_mod_cast hm_le_n
  have hδ_34 : (3 / 4 : ℝ) ≤ fractionalCliqueDecompThreshold r := by
    have h1 := one_sub_inv_succ_le_fractionalCliqueDecompThreshold hr
    have hrR : (3 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
    have hinv : 1 / ((r : ℝ) + 1) ≤ 1 / 4 :=
      div_le_div_of_nonneg_left zero_le_one (by norm_num) (by linarith)
    linarith
  have hG_mp : ∀ u v, G.Adj u v → u.1 ≠ v.1 := fun u v huv heq ↦
    hdiv.1.2.2 u.1 u (mem_multipartitePart_iff.mpr rfl) v
      (mem_multipartitePart_iff.mpr heq.symm) huv
  have hGB0_le : G_B0 ≤ G := fun _ _ h ↦ h.1
  have hH_le_G : H_cd ⊔ G_B0 ≤ G := sup_le hH_le hGB0_le
  have hdisj_H_B0 : Disjoint H_cd G_B0 :=
    disjoint_iff_not_adj.mpr fun u v ⟨hH, hB⟩ ↦ by
      rcases hH_bip u v hH with ⟨huA, _⟩ | ⟨_, hvA⟩
      · exact (Finset.mem_sdiff.mp huA).2 hB.2.1
      · exact (Finset.mem_sdiff.mp hvA).2 hB.2.2
  have hH_degA_ub : ∀ x ∈ A, ∀ c : Fin r, c ≠ x.1 →
      (H_cd.crossDegree (multipartitePart r n c) x : ℝ) ≤ (q + ε_G) * (m : ℝ) := by
    intro x hx c hcx
    rw [bip_crossDegree_eq_right H_cd A B_clean (multipartitePart r n c) hdisj_AB hH_bip hx]
    have hconc := (abs_lt.mp (hH_degA x hx c hcx)).2
    have hG_le_m : (G.crossDegree (B_clean ∩ multipartitePart r n c) x : ℝ) ≤ (m : ℝ) := by
      rw [crossDegree_def, ← hBcard c]
      exact_mod_cast Finset.card_le_card fun w hw ↦
        Finset.mem_inter.mpr ⟨hBc_sub (Finset.mem_inter.mp
          ((mem_crossNeighbors_iff _ _ _ _).mp hw).1).1,
          (Finset.mem_inter.mp ((mem_crossNeighbors_iff _ _ _ _).mp hw).1).2⟩
    nlinarith only [hconc, hG_le_m, hq0]
  have hH_degB_ub : ∀ v ∈ B, ∀ a : Fin r, a ≠ v.1 →
      (H_cd.crossDegree (multipartitePart r n a) v : ℝ) ≤ (q + ε_G) * (n : ℝ) := by
    intro v hv a hav
    by_cases hvBc : v ∈ B_clean
    · rw [bip_crossDegree_eq_left H_cd A B_clean (multipartitePart r n a) hdisj_AB hH_bip hvBc]
      have hconc := (abs_lt.mp (hH_degB v hvBc a hav)).2
      have hG_le_n : (G.crossDegree (A ∩ multipartitePart r n a) v : ℝ) ≤ (n : ℝ) := by
        rw [crossDegree_def]
        exact_mod_cast (Finset.card_le_card fun u hu ↦
          (Finset.mem_inter.mp ((mem_crossNeighbors_iff _ _ _ _).mp hu).1).2).trans
          (le_of_eq (card_multipartitePart r n a))
      nlinarith only [hconc, hG_le_n, hq0]
    · have hvA : v ∉ A := fun h ↦ (Finset.mem_sdiff.mp h).2 hv
      rw [bip_crossDegree_zero_of_notMem H_cd A B_clean (multipartitePart r n a) hH_bip hvA hvBc]
      simp only [CharP.cast_eq_zero]; positivity
  have hB0_zero : ∀ x ∉ B, ∀ c : Fin r, G_B0.crossDegree (multipartitePart r n c) x = 0 :=
    fun x hxB c ↦ by
      rw [crossDegree_def, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro w hw; exact hxB ((mem_crossNeighbors_iff _ _ _ _).mp hw).2.2.1
  have hG1_sub : ∀ (x : Fin r × Fin n) (c : Fin r),
      (G_1.crossDegree (multipartitePart r n c) x : ℝ) =
        (G.crossDegree (multipartitePart r n c) x : ℝ) -
          (H_cd.crossDegree (multipartitePart r n c) x : ℝ) -
          (G_B0.crossDegree (multipartitePart r n c) x : ℝ) := fun x c ↦ by
    have hle_c : (H_cd ⊔ G_B0).crossDegree (multipartitePart r n c) x ≤
        G.crossDegree (multipartitePart r n c) x := by
      rw [crossDegree_def, crossDegree_def]
      exact Finset.card_le_card fun w hw ↦
        (mem_crossNeighbors_iff _ _ _ _).mpr
          ⟨((mem_crossNeighbors_iff _ _ _ _).mp hw).1,
           hH_le_G ((mem_crossNeighbors_iff _ _ _ _).mp hw).2⟩
    rw [crossDegree_sdiff_of_le hH_le_G, Nat.cast_sub hle_c,
      crossDegree_sup_of_disjoint hdisj_H_B0, Nat.cast_add]; ring
  have hG1_deg_lo : ∀ x : Fin r × Fin n, ∀ j : Fin r, j ≠ x.1 →
      (fractionalCliqueDecompThreshold r + η_out) * (n : ℝ) + (17 * (Δ : ℝ) + 1) ≤
        (G_1.crossDegree (multipartitePart r n j) x : ℝ) := fun x j hjx ↦ by
    have hGx : (fractionalCliqueDecompThreshold r + η_in) * (n : ℝ) ≤
        (G.crossDegree (multipartitePart r n j) x : ℝ) := by
      refine hmin.trans ?_
      exact_mod_cast multipartiteMinDegree_le_crossDegree G (multipartitePart r n)
        hjx.symm (mem_multipartitePart_iff.mpr rfl)
    rw [hG1_sub x j]
    by_cases hxB : x ∈ B
    · have hB0_le : (G_B0.crossDegree (multipartitePart r n j) x : ℝ) ≤ (m : ℝ) := by
        rw [crossDegree_def, ← hBcard j]
        exact_mod_cast Finset.card_le_card fun w hw ↦ by
          have hw' := (mem_crossNeighbors_iff _ _ _ _).mp hw
          exact Finset.mem_inter.mpr ⟨hw'.2.2.2, hw'.1⟩
      have hH_le_n := hH_degB_ub x hxB j hjx
      linarith only [hGx, hB0_le, hH_le_n, hmin_gap]
    · have hxA : x ∈ A := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hxB⟩
      have hH_le_m := hH_degA_ub x hxA j hjx
      have hH_le_n : (H_cd.crossDegree (multipartitePart r n j) x : ℝ) ≤ (q + ε_G) * (n : ℝ) :=
        hH_le_m.trans (mul_le_mul_of_nonneg_left hm_le_nR (by positivity))
      rw [hB0_zero x hxB j, Nat.cast_zero]
      have hm_nn : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
      linarith only [hGx, hH_le_n, hmin_gap, hm_nn]
  have hG1_min_1320 : 13 * n ≤ 20 * G_1.multipartiteMinDegree (multipartitePart r n) := by
    have hle_min : (13 * n + 19) / 20 ≤ G_1.multipartiteMinDegree (multipartitePart r n) := by
      refine le_multipartiteMinDegree_of_forall (by omega) hn_pos_nat _
        (card_multipartitePart r n) fun i j hij v hv ↦ ?_
      obtain rfl : v.1 = i := mem_multipartitePart_iff.mp hv
      have hR := hG1_deg_lo v j hij.symm
      have hnat : 13 * n ≤ 20 * G_1.crossDegree (multipartitePart r n j) v := by
        have hΔ_nn : (0 : ℝ) ≤ 17 * (Δ : ℝ) + 1 := by positivity
        exact_mod_cast (show (13 : ℝ) * (n : ℝ) ≤
          20 * (G_1.crossDegree (multipartitePart r n j) v : ℝ) by
            nlinarith only [hR, hδ_34, hη_out, hn_pos, hΔ_nn])
      omega
    omega
  have hG1_diff : ∀ (i : Fin r) (u : Fin n) (j k : Fin r), j ≠ i → k ≠ i →
      G_1.crossDegree (multipartitePart r n j) (i, u) ≤
        G_1.crossDegree (multipartitePart r n k) (i, u) + Δ := by
    intro i u j k hji hki
    let x : Fin r × Fin n := (i, u)
    have hGeq : G.crossDegree (multipartitePart r n j) x =
        G.crossDegree (multipartitePart r n k) x :=
      hdiv.2 i j k hji.symm hki.symm x (mem_multipartitePart_iff.mpr rfl)
    have hR : (G_1.crossDegree (multipartitePart r n j) x : ℝ) -
        (G_1.crossDegree (multipartitePart r n k) x : ℝ) ≤ (Δ : ℝ) := by
      rw [hG1_sub x j, hG1_sub x k, hGeq]
      by_cases hxB : x ∈ B
      · have hB0_eq : ∀ c : Fin r,
            G_B0.crossDegree (multipartitePart r n c) x =
              G.crossDegree (B ∩ multipartitePart r n c) x := fun c ↦ by
          rw [crossDegree_def, crossDegree_def]; congr 1; ext w
          simp only [mem_crossNeighbors_iff, Finset.mem_inter, G_B0, restrictGraph_adj]
          exact ⟨fun ⟨hw, hG, _, hwB⟩ ↦ ⟨⟨hwB, hw⟩, hG⟩,
            fun ⟨⟨hwB, hw⟩, hG⟩ ↦ ⟨hw, hG, hxB, hwB⟩⟩
        rw [hB0_eq j, hB0_eq k]
        have hB_abs := hB_bal x hxB k j hki hji
        have hH_diff : |(H_cd.crossDegree (multipartitePart r n k) x : ℝ) -
            (H_cd.crossDegree (multipartitePart r n j) x : ℝ)| ≤
              2 * q * ε_B * (m : ℝ) + 2 * ε_G * (n : ℝ) := by
          by_cases hxBc : x ∈ B_clean
          · rw [bip_crossDegree_eq_left H_cd A B_clean (multipartitePart r n k)
                hdisj_AB hH_bip hxBc,
              bip_crossDegree_eq_left H_cd A B_clean (multipartitePart r n j)
                hdisj_AB hH_bip hxBc]
            have hck := abs_lt.mp (hH_degB x hxBc k hki)
            have hcj := abs_lt.mp (hH_degB x hxBc j hji)
            have hsplit : ∀ c : Fin r,
                G.crossDegree (A ∩ multipartitePart r n c) x +
                  G.crossDegree (B ∩ multipartitePart r n c) x =
                  G.crossDegree (multipartitePart r n c) x := fun c ↦ by
              rw [crossDegree_def, crossDegree_def, crossDegree_def,
                ← Finset.card_union_of_disjoint]
              · congr 1; ext w
                simp only [Finset.mem_union, mem_crossNeighbors_iff, Finset.mem_inter, A,
                  Finset.mem_sdiff, Finset.mem_univ, true_and]
                constructor
                · rintro (⟨⟨_, hw⟩, hG⟩ | ⟨⟨_, hw⟩, hG⟩) <;> exact ⟨hw, hG⟩
                · rintro ⟨hw, hG⟩
                  by_cases hwB : w ∈ B
                  · exact Or.inr ⟨⟨hwB, hw⟩, hG⟩
                  · exact Or.inl ⟨⟨hwB, hw⟩, hG⟩
              · exact Finset.disjoint_left.mpr fun w h1 h2 ↦
                  (Finset.mem_sdiff.mp (Finset.mem_inter.mp
                    ((mem_crossNeighbors_iff _ _ _ _).mp h1).1).1).2
                  (Finset.mem_inter.mp ((mem_crossNeighbors_iff _ _ _ _).mp h2).1).1
            have hGA_diff : (G.crossDegree (A ∩ multipartitePart r n k) x : ℝ) -
                (G.crossDegree (A ∩ multipartitePart r n j) x : ℝ) =
                (G.crossDegree (B ∩ multipartitePart r n j) x : ℝ) -
                  (G.crossDegree (B ∩ multipartitePart r n k) x : ℝ) := by
              have h1 : (G.crossDegree (A ∩ multipartitePart r n k) x : ℝ) +
                  (G.crossDegree (B ∩ multipartitePart r n k) x : ℝ) =
                  (G.crossDegree (multipartitePart r n k) x : ℝ) := by exact_mod_cast hsplit k
              have h2 : (G.crossDegree (A ∩ multipartitePart r n j) x : ℝ) +
                  (G.crossDegree (B ∩ multipartitePart r n j) x : ℝ) =
                  (G.crossDegree (multipartitePart r n j) x : ℝ) := by exact_mod_cast hsplit j
              have h3 : (G.crossDegree (multipartitePart r n j) x : ℝ) =
                  (G.crossDegree (multipartitePart r n k) x : ℝ) := by exact_mod_cast hGeq
              linarith
            have hB_abs' := abs_le.mp hB_abs
            rw [abs_le]; constructor <;>
              nlinarith only [hck.1, hck.2, hcj.1, hcj.2, hGA_diff, hB_abs'.1, hB_abs'.2, hq0]
          · have hxA : x ∉ A := fun h ↦ (Finset.mem_sdiff.mp h).2 hxB
            rw [bip_crossDegree_zero_of_notMem H_cd A B_clean (multipartitePart r n k) hH_bip hxA
                hxBc,
              bip_crossDegree_zero_of_notMem H_cd A B_clean (multipartitePart r n j) hH_bip hxA
                hxBc]
            simp only [CharP.cast_eq_zero, sub_self, abs_zero]
            have hB_nn : 0 ≤ 2 * ε_B * (m : ℝ) := (abs_nonneg _).trans hB_abs
            have hm_nn : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
            have hεB_m_nn : 0 ≤ ε_B * (m : ℝ) := by linarith only [hB_nn]
            have hqεB_nn : 0 ≤ 2 * q * (ε_B * (m : ℝ)) := mul_nonneg (by positivity) hεB_m_nn
            nlinarith only [hqεB_nn, hεG0, hn_pos]
        have h1 := (abs_le.mp hB_abs).2
        have h2 := (abs_le.mp hH_diff).2
        linarith only [h1, h2, hΔ_B]
      · have hxA : x ∈ A := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hxB⟩
        rw [hB0_zero x hxB j, hB0_zero x hxB k,
          bip_crossDegree_eq_right H_cd A B_clean (multipartitePart r n j) hdisj_AB hH_bip hxA,
          bip_crossDegree_eq_right H_cd A B_clean (multipartitePart r n k) hdisj_AB hH_bip hxA]
        have hck := abs_lt.mp (hH_degA x hxA k hki)
        have hcj := abs_lt.mp (hH_degA x hxA j hji)
        have hA_abs := abs_le.mp (hA_bal x hxA k j hki hji)
        nlinarith only [hck.2, hcj.1, hA_abs.2, hq0, hΔ_A]
    exact_mod_cast (show (G_1.crossDegree (multipartitePart r n j) x : ℝ) ≤
      (G_1.crossDegree (multipartitePart r n k) x : ℝ) + (Δ : ℝ) by linarith)
  have hG1_Dlo : ∀ (i : Fin r) (u : Fin n) (j : Fin r), j ≠ i →
      20 * Δ ≤ G_1.crossDegree (multipartitePart r n j) (i, u) := fun i u j hji ↦ by
    have hlo := hG1_deg_lo (i, u) j hji
    have hn_balR : 20 * (17 * (Δ : ℝ) + 1) ≤ (n : ℝ) := by exact_mod_cast hn_bal
    have h20Δ : (20 : ℝ) * (Δ : ℝ) ≤ (3 / 4 : ℝ) * (n : ℝ) := by linarith only [hn_balR]
    have hΔ_nn : (0 : ℝ) ≤ 17 * (Δ : ℝ) + 1 := by positivity
    exact_mod_cast (show (20 : ℝ) * (Δ : ℝ) ≤
      (G_1.crossDegree (multipartitePart r n j) (i, u) : ℝ) by
        nlinarith only [hlo, hδ_34, hη_out, hn_pos, h20Δ, hΔ_nn])
  have hcond_bal :
      (n - G_1.multipartiteMinDegree (multipartitePart r n) + 1 * (15 * Δ + 2 * Δ)) *
        (15 * Δ + 2 * Δ) <
      (G_1.multipartiteMinDegree (multipartitePart r n) - 1 * (15 * Δ + 2 * Δ)) * (15 * Δ) := by
    let dG := G_1.multipartiteMinDegree (multipartitePart r n)
    have hdG_min : 13 * n ≤ 20 * dG := hG1_min_1320
    have hdG_le_n : dG ≤ n := multipartiteMinDegree_le_of_card_eq G_1 (card_multipartitePart r n)
    have hU_le_n : 20 * (1 * (15 * Δ + 2 * Δ)) ≤ n := by omega
    have hLHS20 : 20 * (n - dG + 1 * (15 * Δ + 2 * Δ)) ≤ 8 * n := by
      rw [mul_add, Nat.mul_sub_left_distrib]
      omega
    have hRHS20 : 12 * n ≤ 20 * (dG - 1 * (15 * Δ + 2 * Δ)) := by
      rw [Nat.mul_sub_left_distrib]
      omega
    have h1 : 20 * ((n - dG + 1 * (15 * Δ + 2 * Δ)) * (15 * Δ + 2 * Δ)) ≤ 136 * (n * Δ) := by
      calc 20 * ((n - dG + 1 * (15 * Δ + 2 * Δ)) * (15 * Δ + 2 * Δ))
          = (20 * (n - dG + 1 * (15 * Δ + 2 * Δ))) * (17 * Δ) := by ring
        _ ≤ (8 * n) * (17 * Δ) := Nat.mul_le_mul_right (17 * Δ) hLHS20
        _ = 136 * (n * Δ) := by ring
    have h2 : 180 * (n * Δ) ≤ 20 * ((dG - 1 * (15 * Δ + 2 * Δ)) * (15 * Δ)) := by
      calc 180 * (n * Δ) = (12 * n) * (15 * Δ) := by ring
        _ ≤ (20 * (dG - 1 * (15 * Δ + 2 * Δ))) * (15 * Δ) :=
          Nat.mul_le_mul_right (15 * Δ) hRHS20
        _ = 20 * ((dG - 1 * (15 * Δ + 2 * Δ)) * (15 * Δ)) := by ring
    have hnΔ : 1 ≤ n * Δ := Nat.mul_pos hn_pos_nat hΔ_pos
    have hlt : 20 * ((n - dG + 1 * (15 * Δ + 2 * Δ)) * (15 * Δ + 2 * Δ)) <
        20 * ((dG - 1 * (15 * Δ + 2 * Δ)) * (15 * Δ)) := by omega
    exact Nat.lt_of_mul_lt_mul_left hlt
  obtain ⟨F_arr, hF_le, _, hF_deg, hF_bal⟩ :=
    exists_disjoint_balancing_subgraphs (M := 1) (Δ := Δ) (L := 15 * Δ)
      (dG := G_1.multipartiteMinDegree (multipartitePart r n)) hr G_1 le_rfl
      (fun i u j ↦ G_1.crossDegree (multipartitePart r n j) (i, u)) (fun _ ↦ 0)
      (fun i j _ ↦ by
        simp only [add_zero]
        have hsum : ∀ a b : Fin r,
            ∑ u : Fin n, G_1.crossDegree (multipartitePart r n b) (a, u) =
              ∑ v ∈ multipartitePart r n a, G_1.crossDegree (multipartitePart r n b) v :=
          fun a b ↦ by
            rw [show multipartitePart r n a = Finset.univ.image (fun u : Fin n ↦ (a, u)) from
              multipartitePart_def r n a, Finset.sum_image (fun _ _ _ _ h ↦ (Prod.mk.inj h).2)]
        rw [hsum i j, hsum j i, sum_crossDegree_symm])
      hG1_diff (fun i u j hji ↦ by have := hG1_Dlo i u j hji; omega) hcond_bal
  let F_bal : SimpleGraph (Fin r × Fin n) := F_arr ⟨0, by omega⟩
  have hFbal_le : F_bal ≤ G_1 := hF_le ⟨0, by omega⟩
  let G_2 : SimpleGraph (Fin r × Fin n) := G_1 \ F_bal
  have hG2_div : G_2.IsCliqueDivisibleMultipartite (multipartitePart r n) := by
    refine ⟨isMultipartiteWith_of_not_adj_fst_eq fun u v heq h ↦ hG_mp u v h.1.1 heq,
      fun i j k hij hik v hv ↦ ?_⟩
    obtain ⟨u, rfl⟩ : ∃ u : Fin n, (i, u) = v :=
      ⟨v.2, Prod.ext (mem_multipartitePart_iff.mp hv).symm rfl⟩
    rw [crossDegree_sdiff_of_le hFbal_le, crossDegree_sdiff_of_le hFbal_le]
    exact hF_bal ⟨0, by omega⟩ i u j k hij.symm hik.symm
  have hG2_min : (fractionalCliqueDecompThreshold r + η_out) * (n : ℝ) ≤
      (G_2.multipartiteMinDegree (multipartitePart r n) : ℝ) := by
    have hnat : Nat.ceil ((fractionalCliqueDecompThreshold r + η_out) * (n : ℝ)) ≤
        G_2.multipartiteMinDegree (multipartitePart r n) := by
      refine le_multipartiteMinDegree_of_forall (by omega) hn_pos_nat _
        (card_multipartitePart r n) fun i j hij v hv ↦ ?_
      obtain ⟨u, rfl⟩ : ∃ u : Fin n, (i, u) = v :=
        ⟨v.2, Prod.ext (mem_multipartitePart_iff.mp hv).symm rfl⟩
      have h1 := hG1_deg_lo (i, u) j hij.symm
      have h2 : (F_bal.crossDegree (multipartitePart r n j) (i, u) : ℝ) ≤ 17 * (Δ : ℝ) + 1 := by
        exact_mod_cast (hF_deg ⟨0, by omega⟩ i u j hij.symm).2.trans
          (by omega : 15 * Δ + 2 * Δ ≤ 17 * Δ + 1)
      have hsub : (G_2.crossDegree (multipartitePart r n j) (i, u) : ℝ) =
          (G_1.crossDegree (multipartitePart r n j) (i, u) : ℝ) -
            (F_bal.crossDegree (multipartitePart r n j) (i, u) : ℝ) := by
        rw [crossDegree_sdiff_of_le hFbal_le,
          Nat.cast_sub (hF_deg ⟨0, by omega⟩ i u j hij.symm).1]
      exact Nat.ceil_le.mpr (by linarith only [h1, h2, hsub])
    exact (Nat.le_ceil _).trans (by exact_mod_cast hnat)
  obtain ⟨D_nib, hDnib_le, hDnib_dec, hDnib_rem⟩ := hNib_n G_2 hG2_div hG2_min
  refine ⟨D_nib, hDnib_le.trans sdiff_le, hDnib_dec, ?_⟩
  intro dL x j hjx
  have hle_sup : G_1 \ D_nib ≤ F_bal ⊔ (G_2 \ D_nib) := fun u v ⟨hG1, hDn⟩ ↦ by
    by_cases hF : F_bal.Adj u v
    · exact Or.inl hF
    · exact Or.inr ⟨⟨hG1, hF⟩, hDn⟩
  have hdisj_F : Disjoint F_bal (G_2 \ D_nib) :=
    disjoint_iff_not_adj.mpr fun _ _ ⟨hF, ⟨⟨_, hnF⟩, _⟩⟩ ↦ hnF hF
  have hcard_le : (G_1 \ D_nib).crossDegree (multipartitePart r n j) x ≤
      F_bal.crossDegree (multipartitePart r n j) x +
        (G_2 \ D_nib).crossDegree (multipartitePart r n j) x := by
    rw [← crossDegree_sup_of_disjoint hdisj_F, crossDegree_def, crossDegree_def]
    exact Finset.card_le_card fun w hw ↦
      (mem_crossNeighbors_iff _ _ _ _).mpr
        ⟨((mem_crossNeighbors_iff _ _ _ _).mp hw).1,
         hle_sup ((mem_crossNeighbors_iff _ _ _ _).mp hw).2⟩
  have h1 : F_bal.crossDegree (multipartitePart r n j) x ≤ 17 * Δ + 1 :=
    (hF_deg ⟨0, by omega⟩ x.1 x.2 j hjx).2.trans (by omega)
  have h2 : (G_2 \ D_nib).crossDegree (multipartitePart r n j) x ≤ Nat.floor (ε_nib * (n : ℝ)) :=
    Nat.le_floor (hDnib_rem x.1 j hjx x.2)
  exact hcard_le.trans (Nat.add_le_add h1 h2)

/-- Phase 2 of cover-down: greedily absorbs every remaining edge of `L_A` (supported in `A`) into
edge-disjoint `r`-cliques using `H_cd` (`A`–`B_clean`) and `restrictGraph G B_clean`, keeping
degree load in `B_clean` bounded by `D_cap`. -/
lemma cover_down_cleanup_phase {r n m_B Δ_L D_cap : ℕ} (hr : 3 ≤ r)
    (hDcap_pos : 1 ≤ D_cap)
    {η q ε_conc : ℝ} (hη : 0 < η) (hη_r : η ≤ 1 / ((r : ℝ) + 1))
    (hε_conc : ε_conc ≤ (1 / 8 : ℝ) * q ^ 2 * η * (m_B : ℝ))
    (hΔL_edge_ub : (r : ℝ) ^ 2 * (n : ℝ) * (Δ_L : ℝ) ≤
      (1 / 2 : ℝ) * q ^ 2 * η * (m_B : ℝ) * (D_cap : ℝ))
    (hslack_deg : 2 * ((r - 1 : ℕ) : ℝ) * (Δ_L : ℝ) +
      ((r - 3 : ℕ) : ℝ) * (D_cap : ℝ) + (r : ℝ) ≤ q ^ 2 * η * (m_B : ℝ))
    (A B_clean : Finset (Fin r × Fin n)) (hdisj_AB : Disjoint A B_clean)
    (hBc_card : ∀ i : Fin r, (B_clean ∩ multipartitePart r n i).card = m_B)
    (G H_cd L_A : SimpleGraph (Fin r × Fin n))
    [DecidableRel G.Adj] [DecidableRel H_cd.Adj] [DecidableRel L_A.Adj]
    (hG_mp : ∀ u v, G.Adj u v → u.1 ≠ v.1)
    (hLA_le_G : L_A ≤ G)
    (hLA_supp : ∀ u v, L_A.Adj u v → u ∈ A ∧ v ∈ A)
    (hLA_deg : ∀ x ∈ A, ∀ j : Fin r, j ≠ x.1 →
      L_A.crossDegree (multipartitePart r n j) x ≤ Δ_L)
    (hH_bip : ∀ u v, H_cd.Adj u v → (u ∈ A ∧ v ∈ B_clean) ∨ (u ∈ B_clean ∧ v ∈ A))
    (hBclean_min : ∀ x : Fin r × Fin n, ∀ b : Fin r, b ≠ x.1 →
      (fractionalCliqueDecompThreshold r + η) * (m_B : ℝ) ≤
        (G.crossDegree (B_clean ∩ multipartitePart r n b) x : ℝ))
    (hH_codeg : ∀ u ∈ A, ∀ v ∈ A, u ≠ v →
      ∀ c : Fin r, c ≠ u.1 → c ≠ v.1 →
        |(((B_clean ∩ multipartitePart r n c).filter fun w ↦
            H_cd.Adj u w ∧ H_cd.Adj v w).card : ℝ) -
          q ^ 2 * (((B_clean ∩ multipartitePart r n c).filter fun w ↦
            G.Adj u w ∧ G.Adj v w).card : ℝ)| < ε_conc)
    (hH_nonnbr : ∀ u ∈ A, ∀ v ∈ A, u ≠ v →
      ∀ w' ∈ B_clean, ∀ c : Fin r, c ≠ u.1 → c ≠ v.1 → c ≠ w'.1 →
        |(((B_clean ∩ multipartitePart r n c).filter fun w ↦
            H_cd.Adj u w ∧ H_cd.Adj v w ∧ ¬ G.Adj w' w).card : ℝ) -
          q ^ 2 * (((B_clean ∩ multipartitePart r n c).filter fun w ↦
            G.Adj u w ∧ G.Adj v w ∧ ¬ G.Adj w' w).card : ℝ)| < ε_conc) :
    ∃ D_A : SimpleGraph (Fin r × Fin n),
      D_A ≤ L_A ⊔ H_cd ⊔ restrictGraph G B_clean ∧
      L_A ≤ D_A ∧
      D_A.HasPureCliqueDecomp r ∧
      (∀ u v, D_A.Adj u v → u ∈ A ∪ B_clean ∧ v ∈ A ∪ B_clean) ∧
      (∀ [DecidableRel D_A.Adj], ∀ x ∈ A, ∀ k : Fin r, k ≠ x.1 →
        D_A.crossDegree (B_clean ∩ multipartitePart r n k) x ≤ (r - 1) * Δ_L) ∧
      (∀ [DecidableRel D_A.Adj], ∀ v ∈ B_clean, ∀ k : Fin r, k ≠ v.1 →
        D_A.crossDegree (multipartitePart r n k) v ≤ D_cap) := by
  classical
  let G_Bclean : SimpleGraph (Fin r × Fin n) := restrictGraph G B_clean
  have hrR : (3 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have hδ_lo : 1 - 1 / ((r : ℝ) + 1) ≤ fractionalCliqueDecompThreshold r :=
    one_sub_inv_succ_le_fractionalCliqueDecompThreshold hr
  have hmB_nn : (0 : ℝ) ≤ (m_B : ℝ) := Nat.cast_nonneg m_B
  have hDcap_posR : (0 : ℝ) < (D_cap : ℝ) := by exact_mod_cast (show 0 < D_cap by omega)
  let N_cn : ℕ := Nat.floor (q ^ 2 * (1 - 2 / ((r : ℝ) + 1) + (15 / 8 : ℝ) * η) * (m_B : ℝ))
  let N_nn : ℕ := Nat.ceil (q ^ 2 * (1 / ((r : ℝ) + 1) - (7 / 8 : ℝ) * η) * (m_B : ℝ))
  have hH_cn_cond : ∀ u ∈ A, ∀ v ∈ A, L_A.Adj u v → ∀ k : Fin r, k ≠ u.1 → k ≠ v.1 →
      N_cn ≤ ((B_clean ∩ multipartitePart r n k).filter
        fun w ↦ H_cd.Adj u w ∧ H_cd.Adj v w).card := by
    intro u huA v hvA huv k hku hkv
    have hconc := (abs_lt.mp (hH_codeg u huA v hvA huv.ne k hku hkv)).1
    have hGu : (fractionalCliqueDecompThreshold r + η) * (m_B : ℝ) ≤
        (G.crossDegree (B_clean ∩ multipartitePart r n k) u : ℝ) := hBclean_min u k hku
    have hGv : (fractionalCliqueDecompThreshold r + η) * (m_B : ℝ) ≤
        (G.crossDegree (B_clean ∩ multipartitePart r n k) v : ℝ) := hBclean_min v k hkv
    have hnat := common_neighbors_card_ge G (B_clean ∩ multipartitePart r n k) u v
    rw [hBc_card k] at hnat
    have hR : (G.crossDegree (B_clean ∩ multipartitePart r n k) u : ℝ) +
        (G.crossDegree (B_clean ∩ multipartitePart r n k) v : ℝ) ≤
        (m_B : ℝ) + (((B_clean ∩ multipartitePart r n k).filter
          fun w ↦ G.Adj u w ∧ G.Adj v w).card : ℝ) := by exact_mod_cast hnat
    have hG_cn : (1 - 2 / ((r : ℝ) + 1) + 2 * η) * (m_B : ℝ) ≤
        (((B_clean ∩ multipartitePart r n k).filter
          fun w ↦ G.Adj u w ∧ G.Adj v w).card : ℝ) := by
      have h2div : 2 / ((r : ℝ) + 1) = 2 * (1 / ((r : ℝ) + 1)) := by ring
      rw [h2div]
      nlinarith only [hGu, hGv, hR, hδ_lo, hmB_nn]
    have hq2 := mul_le_mul_of_nonneg_left hG_cn (sq_nonneg q)
    rw [← mul_assoc] at hq2
    have hdiff : q ^ 2 * (1 - 2 / ((r : ℝ) + 1) + (15 / 8 : ℝ) * η) * (m_B : ℝ) +
        (1 / 8 : ℝ) * q ^ 2 * η * (m_B : ℝ) =
        q ^ 2 * (1 - 2 / ((r : ℝ) + 1) + 2 * η) * (m_B : ℝ) := by ring
    exact Nat.floor_le_of_le (by linarith only [hconc, hq2, hε_conc, hdiff])
  have hG_nn_cond : ∀ u ∈ A, ∀ v ∈ A, L_A.Adj u v → ∀ k : Fin r, k ≠ u.1 → k ≠ v.1 →
      ∀ w' ∈ B_clean, w'.1 ≠ k →
        ((B_clean ∩ multipartitePart r n k).filter
          fun w ↦ H_cd.Adj u w ∧ H_cd.Adj v w ∧ ¬ G_Bclean.Adj w' w).card ≤ N_nn := by
    intro u huA v hvA huv k hku hkv w' hw'Bc hw'k
    have hfilt_eq : (B_clean ∩ multipartitePart r n k).filter
        (fun w ↦ H_cd.Adj u w ∧ H_cd.Adj v w ∧ ¬ G_Bclean.Adj w' w) =
        (B_clean ∩ multipartitePart r n k).filter
        (fun w ↦ H_cd.Adj u w ∧ H_cd.Adj v w ∧ ¬ G.Adj w' w) := by
      ext w; simp only [Finset.mem_filter, Finset.mem_inter, G_Bclean, restrictGraph_adj]
      exact ⟨fun ⟨⟨hwBc, hwk⟩, h1, h2, hnG⟩ ↦
          ⟨⟨hwBc, hwk⟩, h1, h2, fun hG ↦ hnG ⟨hG, hw'Bc, hwBc⟩⟩,
        fun ⟨⟨hwBc, hwk⟩, h1, h2, hnG⟩ ↦ ⟨⟨hwBc, hwk⟩, h1, h2, fun hG ↦ hnG hG.1⟩⟩
    rw [hfilt_eq]
    have hconc := (abs_lt.mp (hH_nonnbr u huA v hvA huv.ne w' hw'Bc k hku hkv hw'k.symm)).2
    have hG_nn_ub : (((B_clean ∩ multipartitePart r n k).filter
        fun w ↦ G.Adj u w ∧ G.Adj v w ∧ ¬ G.Adj w' w).card : ℝ) ≤
        (1 / ((r : ℝ) + 1) - η) * (m_B : ℝ) := by
      let S := B_clean ∩ multipartitePart r n k
      have hsub : (S.filter fun w ↦ G.Adj u w ∧ G.Adj v w ∧ ¬ G.Adj w' w).card ≤
          (S.filter fun w ↦ ¬ G.Adj w' w).card :=
        Finset.card_le_card fun w hw ↦ by
          simp only [Finset.mem_filter] at hw ⊢; exact ⟨hw.1, hw.2.2.2⟩
      have hcomp : (S.filter fun w ↦ G.Adj w' w).card + (S.filter fun w ↦ ¬ G.Adj w' w).card =
          m_B := by rw [Finset.card_filter_add_card_filter_not, hBc_card k]
      have hcd : (S.filter fun w ↦ G.Adj w' w).card = G.crossDegree S w' := by
        rw [crossDegree_def]; rfl
      have hlo : (fractionalCliqueDecompThreshold r + η) * (m_B : ℝ) ≤
          (G.crossDegree S w' : ℝ) := hBclean_min w' k hw'k.symm
      have h1 : (G.crossDegree S w' : ℝ) + ((S.filter fun w ↦ ¬ G.Adj w' w).card : ℝ) =
          (m_B : ℝ) := by exact_mod_cast (hcd ▸ hcomp)
      have hsubR : ((S.filter fun w ↦ G.Adj u w ∧ G.Adj v w ∧ ¬ G.Adj w' w).card : ℝ) ≤
          ((S.filter fun w ↦ ¬ G.Adj w' w).card : ℝ) := by exact_mod_cast hsub
      nlinarith only [hlo, hδ_lo, h1, hsubR, hmB_nn]
    have hq2 := mul_le_mul_of_nonneg_left hG_nn_ub (sq_nonneg q)
    rw [← mul_assoc] at hq2
    have hdiff : q ^ 2 * (1 / ((r : ℝ) + 1) - η) * (m_B : ℝ) +
        (1 / 8 : ℝ) * q ^ 2 * η * (m_B : ℝ) =
        q ^ 2 * (1 / ((r : ℝ) + 1) - (7 / 8 : ℝ) * η) * (m_B : ℝ) := by ring
    have hle : (((B_clean ∩ multipartitePart r n k).filter
        fun w ↦ H_cd.Adj u w ∧ H_cd.Adj v w ∧ ¬ G.Adj w' w).card : ℝ) ≤
        q ^ 2 * (1 / ((r : ℝ) + 1) - (7 / 8 : ℝ) * η) * (m_B : ℝ) := by
      linarith only [hconc, hq2, hε_conc, hdiff]
    exact Nat.cast_le (α := ℝ).mp (hle.trans (Nat.le_ceil _))
  have hslack : L_A.edgeFinset.card / D_cap + 2 * (r - 1) * Δ_L +
      (r - 3) * (N_nn + D_cap) < N_cn := by
    have hLA_edges : (L_A.edgeFinset.card : ℝ) ≤ (r : ℝ) ^ 2 * (n : ℝ) * (Δ_L : ℝ) := by
      exact_mod_cast card_edgeFinset_le_of_support L_A A
        (fun u v h ↦ hG_mp u v (hLA_le_G h)) hLA_supp hLA_deg
    have hdiv_ub : ((L_A.edgeFinset.card / D_cap : ℕ) : ℝ) ≤
        (1 / 2 : ℝ) * q ^ 2 * η * (m_B : ℝ) := by
      have h1 : ((L_A.edgeFinset.card / D_cap : ℕ) : ℝ) ≤
          (L_A.edgeFinset.card : ℝ) / (D_cap : ℝ) := Nat.cast_div_le
      have h2 : (L_A.edgeFinset.card : ℝ) / (D_cap : ℝ) ≤ (1 / 2 : ℝ) * q ^ 2 * η * (m_B : ℝ) :=
        (div_le_iff₀ hDcap_posR).mpr (hLA_edges.trans hΔL_edge_ub)
      exact h1.trans h2
    have hNnn_ub : (N_nn : ℝ) ≤ q ^ 2 * (1 / ((r : ℝ) + 1) - (7 / 8 : ℝ) * η) * (m_B : ℝ) + 1 :=
      (Nat.ceil_lt_add_one (by
        have hpos : 0 ≤ 1 / ((r : ℝ) + 1) - (7 / 8 : ℝ) * η := by linarith only [hη_r, hη]
        positivity)).le
    have hNcn_lb : q ^ 2 * (1 - 2 / ((r : ℝ) + 1) + (15 / 8 : ℝ) * η) * (m_B : ℝ) - 1 <
        (N_cn : ℝ) := by
      have hfl := Nat.lt_floor_add_one
        (q ^ 2 * (1 - 2 / ((r : ℝ) + 1) + (15 / 8 : ℝ) * η) * (m_B : ℝ))
      dsimp only [N_cn]; linarith only [hfl]
    have hr3_cast : ((r - 3 : ℕ) : ℝ) = (r : ℝ) - 3 := Nat.cast_sub hr
    have hgap : (3 / 2 : ℝ) * q ^ 2 * η * (m_B : ℝ) ≤
        q ^ 2 * (1 - 2 / ((r : ℝ) + 1) + (15 / 8 : ℝ) * η) * (m_B : ℝ) -
          ((r : ℝ) - 3) * (q ^ 2 * (1 / ((r : ℝ) + 1) - (7 / 8 : ℝ) * η) * (m_B : ℝ)) := by
      have hid : (1 - 2 / ((r : ℝ) + 1) + (15 / 8 : ℝ) * η) -
          ((r : ℝ) - 3) * (1 / ((r : ℝ) + 1) - (7 / 8 : ℝ) * η) =
          2 / ((r : ℝ) + 1) + ((7 * (r : ℝ) - 6) / 8) * η := by
        field_simp [(show (r : ℝ) + 1 ≠ 0 by linarith only [hrR])]; ring
      have hge : (3 / 2 : ℝ) * η ≤ 2 / ((r : ℝ) + 1) + ((7 * (r : ℝ) - 6) / 8) * η := by
        have hpos : 0 < 2 / ((r : ℝ) + 1) := by positivity
        nlinarith only [hrR, hη, hpos]
      have hmul := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hge hmB_nn)
        (sq_nonneg q)
      calc (3 / 2 : ℝ) * q ^ 2 * η * (m_B : ℝ)
          = q ^ 2 * ((3 / 2 : ℝ) * η * (m_B : ℝ)) := by ring
        _ ≤ q ^ 2 * ((2 / ((r : ℝ) + 1) + ((7 * (r : ℝ) - 6) / 8) * η) * (m_B : ℝ)) := hmul
        _ = q ^ 2 * (((1 - 2 / ((r : ℝ) + 1) + (15 / 8 : ℝ) * η) -
              ((r : ℝ) - 3) * (1 / ((r : ℝ) + 1) - (7 / 8 : ℝ) * η)) * (m_B : ℝ)) := by rw [← hid]
        _ = _ := by ring
    have hlt_R : ((L_A.edgeFinset.card / D_cap + 2 * (r - 1) * Δ_L +
        (r - 3) * (N_nn + D_cap) : ℕ) : ℝ) < (N_cn : ℝ) := by
      push_cast
      have h1 : ((r - 3 : ℕ) : ℝ) * (N_nn : ℝ) ≤
          ((r : ℝ) - 3) * (q ^ 2 * (1 / ((r : ℝ) + 1) - (7 / 8 : ℝ) * η) * (m_B : ℝ)) +
            ((r : ℝ) - 3) := by
        have hr3_nn : 0 ≤ (r : ℝ) - 3 := by linarith only [hrR]
        rw [hr3_cast]; nlinarith only [hNnn_ub, hr3_nn]
      have h2 : ((r - 3 : ℕ) : ℝ) * ((N_nn : ℝ) + (D_cap : ℝ)) =
          ((r - 3 : ℕ) : ℝ) * (N_nn : ℝ) + ((r - 3 : ℕ) : ℝ) * (D_cap : ℝ) := by ring
      rw [h2]; linarith only [hdiv_ub, hslack_deg, h1, hgap, hNcn_lb]
    exact_mod_cast hlt_R
  obtain ⟨D_A, hDA_le, hLA_le_DA, hDA_dec, hDA_supp, _, hDA_degA, hDA_degB⟩ :=
    exists_greedy_clique_cleanup hr A B_clean hdisj_AB
      L_A H_cd G_Bclean (fun u v h ↦ hG_mp u v (hLA_le_G h)) hLA_supp
      hH_bip (fun _ _ h ↦ h.2) hDcap_pos hLA_deg hH_cn_cond hG_nn_cond hslack
  exact ⟨D_A, hDA_le, hLA_le_DA, hDA_dec, hDA_supp, hDA_degA, hDA_degB⟩

/-- Link-graph minimum-degree lower bound for Phase 3 of cover-down. -/
private lemma cover_down_link_deg_bound {r n m_B Δ_L D_cap : ℕ} (hr : 3 ≤ r)
    {η_B α q ε_Am B_1 : ℝ}
    (hη_B : 0 ≤ η_B) (hq0 : 0 ≤ q) (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hα_le : α ≤ η_B)
    (hεAm0 : 0 ≤ ε_Am)
    (hlink_err : B_1 + 3 * ε_Am + (((r - 1) * Δ_L : ℕ) : ℝ) + 2 * (Δ_L : ℝ) + (D_cap : ℝ) ≤
      (η_B - α) * (1 - 1 / ((r : ℝ) + 1) + η_B) * q * (m_B : ℝ))
    (B C : Finset (Fin r × Fin n))
    (hBc_card : ∀ i : Fin r, ((B \ C) ∩ multipartitePart r n i).card = m_B)
    (G H_cd L_AB D_A R G_B : SimpleGraph (Fin r × Fin n))
    [DecidableRel G.Adj] [DecidableRel H_cd.Adj] [DecidableRel L_AB.Adj]
    [DecidableRel D_A.Adj] [DecidableRel R.Adj] [DecidableRel (deleteInside G_B C).Adj]
    (hR_eq : R = (H_cd \ D_A) ⊔ L_AB) (hGB_eq : G_B = restrictGraph G B \ D_A)
    (hBclean_min : ∀ x : Fin r × Fin n, ∀ b : Fin r, b ≠ x.1 →
      (fractionalCliqueDecompThreshold r + η_B) * (m_B : ℝ) ≤
        (G.crossDegree ((B \ C) ∩ multipartitePart r n b) x : ℝ))
    (hH_bip : ∀ u v, H_cd.Adj u v →
      (u ∈ Finset.univ \ B ∧ v ∈ B \ C) ∨ (u ∈ B \ C ∧ v ∈ Finset.univ \ B))
    (hH_degA : ∀ x ∈ Finset.univ \ B, ∀ c : Fin r, c ≠ x.1 →
      |(H_cd.crossDegree ((B \ C) ∩ multipartitePart r n c) x : ℝ) -
        q * (G.crossDegree ((B \ C) ∩ multipartitePart r n c) x : ℝ)| < ε_Am)
    (hH_link : ∀ x ∈ Finset.univ \ B, ∀ v ∈ B, ∀ c : Fin r, c ≠ x.1 → c ≠ v.1 →
      |((((B \ C) ∩ multipartitePart r n c).filter fun w ↦
          H_cd.Adj x w ∧ G.Adj v w).card : ℝ) -
        q * ((((B \ C) ∩ multipartitePart r n c).filter fun w ↦
          G.Adj x w ∧ G.Adj v w).card : ℝ)| < ε_Am)
    (hLAB_deg : ∀ x : Fin r × Fin n, ∀ j : Fin r, j ≠ x.1 →
      L_AB.crossDegree (multipartitePart r n j) x ≤ Δ_L)
    (hDA_degA : ∀ x ∈ Finset.univ \ B, ∀ k : Fin r, k ≠ x.1 →
      D_A.crossDegree ((B \ C) ∩ multipartitePart r n k) x ≤ (r - 1) * Δ_L)
    (hDA_degB_le : ∀ v ∈ B, ∀ c : Fin r, c ≠ v.1 →
      D_A.crossDegree (multipartitePart r n c) v ≤ D_cap) :
    ∀ x ∈ Finset.univ \ B, ∀ v ∈ B, R.Adj x v → ∀ c : Fin r, c ≠ x.1 → c ≠ v.1 →
      (1 - 1 / (r : ℝ) + α) * (R.crossDegree (multipartitePart r n c) x : ℝ) + B_1 ≤
        (((deleteInside G_B C).crossNeighbors
          (R.crossNeighbors (multipartitePart r n c) x) v).card : ℝ) := by
  classical
  let B_clean : Finset (Fin r × Fin n) := B \ C
  have hrR : (3 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have hmB_nn : (0 : ℝ) ≤ (m_B : ℝ) := Nat.cast_nonneg m_B
  have hδ_lo : 1 - 1 / ((r : ℝ) + 1) ≤ fractionalCliqueDecompThreshold r :=
    one_sub_inv_succ_le_fractionalCliqueDecompThreshold hr
  intro x hxA v hvB _ c hcx hcv
  let S_good := (B_clean ∩ multipartitePart r n c).filter fun w ↦ H_cd.Adj x w ∧ G.Adj v w
  let S_bad := D_A.crossNeighbors (B_clean ∩ multipartitePart r n c) x ∪
    D_A.crossNeighbors (multipartitePart r n c) v
  have hsub : S_good \ S_bad ⊆
      (deleteInside G_B C).crossNeighbors (R.crossNeighbors (multipartitePart r n c) x) v := by
    intro w hw
    rcases Finset.mem_sdiff.mp hw with ⟨hg, hnb⟩
    rcases Finset.mem_filter.mp hg with ⟨hwBcP, hHxw, hGvw⟩
    have hwBc : w ∈ B_clean := (Finset.mem_inter.mp hwBcP).1
    have hwc : w ∈ multipartitePart r n c := (Finset.mem_inter.mp hwBcP).2
    have hnDAx : ¬ D_A.Adj x w := fun hD ↦ hnb (Finset.mem_union_left _
      ((mem_crossNeighbors_iff _ _ _ _).mpr ⟨hwBcP, hD⟩))
    have hnDAv : ¬ D_A.Adj v w := fun hD ↦ hnb (Finset.mem_union_right _
      ((mem_crossNeighbors_iff _ _ _ _).mpr ⟨hwc, hD⟩))
    have hRxw : R.Adj x w := hR_eq ▸ Or.inl ⟨hHxw, hnDAx⟩
    have hGBvw : G_B.Adj v w := hGB_eq ▸ ⟨⟨hGvw, hvB, (Finset.mem_sdiff.mp hwBc).1⟩, hnDAv⟩
    refine (mem_crossNeighbors_iff _ _ _ _).mpr
      ⟨(mem_crossNeighbors_iff _ _ _ _).mpr ⟨hwc, hRxw⟩,
       ⟨hGBvw, fun ⟨_, hwC⟩ ↦ (Finset.mem_sdiff.mp hwBc).2 hwC⟩⟩
  have hcard_lb : (S_good.card : ℝ) - (((r - 1) * Δ_L : ℕ) : ℝ) - (D_cap : ℝ) ≤
      (((deleteInside G_B C).crossNeighbors
        (R.crossNeighbors (multipartitePart r n c) x) v).card : ℝ) := by
    have h1 : S_good.card - S_bad.card ≤
        ((deleteInside G_B C).crossNeighbors
          (R.crossNeighbors (multipartitePart r n c) x) v).card :=
      (Finset.le_card_sdiff _ _).trans (Finset.card_le_card hsub)
    have h2 : S_bad.card ≤ (r - 1) * Δ_L + D_cap :=
      (Finset.card_union_le _ _).trans (Nat.add_le_add
        (by rw [← crossDegree_def]; exact hDA_degA x hxA c hcx)
        (by rw [← crossDegree_def]; exact hDA_degB_le v hvB c hcv))
    have h3 := (Nat.sub_le_sub_left h2 _).trans h1
    by_cases hle : (r - 1) * Δ_L + D_cap ≤ S_good.card
    · have hR : ((S_good.card - ((r - 1) * Δ_L + D_cap) : ℕ) : ℝ) ≤
          (((deleteInside G_B C).crossNeighbors
            (R.crossNeighbors (multipartitePart r n c) x) v).card : ℝ) := by exact_mod_cast h3
      rw [Nat.cast_sub hle, Nat.cast_add] at hR; linarith
    · have hlt : (S_good.card : ℝ) < (((r - 1) * Δ_L : ℕ) : ℝ) + (D_cap : ℝ) := by
        exact_mod_cast (show S_good.card < (r - 1) * Δ_L + D_cap by omega)
      linarith [Nat.cast_nonneg (α := ℝ) ((deleteInside G_B C).crossNeighbors
        (R.crossNeighbors (multipartitePart r n c) x) v).card]
  let d_x : ℝ := (G.crossDegree (B_clean ∩ multipartitePart r n c) x : ℝ)
  have hdx_lo : (1 - 1 / ((r : ℝ) + 1) + η_B) * (m_B : ℝ) ≤ d_x := by
    have h : (fractionalCliqueDecompThreshold r + η_B) * (m_B : ℝ) ≤ d_x := hBclean_min x c hcx
    nlinarith only [h, hδ_lo, hmB_nn]
  have hdx_hi : d_x ≤ (m_B : ℝ) := by
    dsimp only [d_x]; rw [crossDegree_def, ← hBc_card c]
    exact_mod_cast Finset.card_le_card fun w hw ↦ ((mem_crossNeighbors_iff _ _ _ _).mp hw).1
  have hG_link : (1 - 1 / (r : ℝ) + η_B) * d_x ≤
      (((B_clean ∩ multipartitePart r n c).filter
        fun w ↦ G.Adj x w ∧ G.Adj v w).card : ℝ) := by
    have hnat := common_neighbors_card_ge G (B_clean ∩ multipartitePart r n c) x v
    rw [hBc_card c] at hnat
    have hR : d_x + (G.crossDegree (B_clean ∩ multipartitePart r n c) v : ℝ) ≤
        (m_B : ℝ) + (((B_clean ∩ multipartitePart r n c).filter
          fun w ↦ G.Adj x w ∧ G.Adj v w).card : ℝ) := by
      dsimp only [d_x]; exact_mod_cast hnat
    have hGv : (fractionalCliqueDecompThreshold r + η_B) * (m_B : ℝ) ≤
        (G.crossDegree (B_clean ∩ multipartitePart r n c) v : ℝ) := hBclean_min v c hcv
    have hratio : (1 / ((r : ℝ) + 1)) * (m_B : ℝ) ≤ (1 / (r : ℝ)) * d_x := by
      have h1 : (r : ℝ) / ((r : ℝ) + 1) * (m_B : ℝ) ≤ d_x := by
        have heq : 1 - 1 / ((r : ℝ) + 1) = (r : ℝ) / ((r : ℝ) + 1) := by
          field_simp [(show (r : ℝ) + 1 ≠ 0 by linarith)]; ring
        nlinarith only [hdx_lo, heq, hη_B, hmB_nn]
      have h2 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 1 / (r : ℝ) by positivity)
      have hsimp : 1 / (r : ℝ) * ((r : ℝ) / ((r : ℝ) + 1) * (m_B : ℝ)) =
          (1 / ((r : ℝ) + 1)) * (m_B : ℝ) := by
        field_simp [(show (r : ℝ) ≠ 0 by linarith), (show (r : ℝ) + 1 ≠ 0 by linarith)]
      linarith
    nlinarith only [hR, hGv, hδ_lo, hratio, hdx_hi, hη_B, hmB_nn]
  have hSgood_lb : (1 - 1 / (r : ℝ) + η_B) * (q * d_x) - ε_Am ≤ (S_good.card : ℝ) := by
    have hconc := (abs_lt.mp (hH_link x hxA v hvB c hcx hcv)).1
    have hmul := mul_le_mul_of_nonneg_left hG_link hq0
    have heq : (1 - 1 / (r : ℝ) + η_B) * (q * d_x) =
        q * ((1 - 1 / (r : ℝ) + η_B) * d_x) := by ring
    dsimp only [S_good, B_clean] at hmul ⊢; linarith
  have hRx_ub : (R.crossDegree (multipartitePart r n c) x : ℝ) ≤
      q * d_x + ε_Am + (Δ_L : ℝ) := by
    have hle : R.crossDegree (multipartitePart r n c) x ≤
        H_cd.crossDegree (B_clean ∩ multipartitePart r n c) x +
          L_AB.crossDegree (multipartitePart r n c) x := by
      rw [crossDegree_def, crossDegree_def, crossDegree_def]
      refine (Finset.card_le_card fun w hw ↦ ?_).trans (Finset.card_union_le _ _)
      rcases (mem_crossNeighbors_iff _ _ _ _).mp hw with ⟨hwc, hRw⟩
      rw [hR_eq] at hRw
      rcases hRw with ⟨hH, _⟩ | hL
      · have hwBc : w ∈ B_clean := (hH_bip x w hH).elim (fun h ↦ h.2)
          (fun h ↦ ((Finset.mem_sdiff.mp hxA).2 (Finset.mem_sdiff.mp h.1).1).elim)
        exact Finset.mem_union_left _
          ((mem_crossNeighbors_iff _ _ _ _).mpr ⟨Finset.mem_inter.mpr ⟨hwBc, hwc⟩, hH⟩)
      · exact Finset.mem_union_right _ ((mem_crossNeighbors_iff _ _ _ _).mpr ⟨hwc, hL⟩)
    have hconc := (abs_lt.mp (hH_degA x hxA c hcx)).2
    have hL : (L_AB.crossDegree (multipartitePart r n c) x : ℝ) ≤ (Δ_L : ℝ) := by
      exact_mod_cast hLAB_deg x c hcx
    have hleR : (R.crossDegree (multipartitePart r n c) x : ℝ) ≤
        (H_cd.crossDegree (B_clean ∩ multipartitePart r n c) x : ℝ) +
          (L_AB.crossDegree (multipartitePart r n c) x : ℝ) := by exact_mod_cast hle
    dsimp only [d_x, B_clean] at hleR ⊢; linarith
  have hcoeff_nn : 0 ≤ 1 - 1 / (r : ℝ) + α := by
    have hinv : 1 / (r : ℝ) ≤ 1 / 3 :=
      div_le_div_of_nonneg_left zero_le_one (by norm_num) hrR
    linarith
  have hcoeff_le2 : 1 - 1 / (r : ℝ) + α ≤ 2 := by
    have hinv : 0 ≤ 1 / (r : ℝ) := by positivity
    linarith
  have hmul_Rx : (1 - 1 / (r : ℝ) + α) * (R.crossDegree (multipartitePart r n c) x : ℝ) ≤
      (1 - 1 / (r : ℝ) + α) * (q * d_x) + 2 * (ε_Am + (Δ_L : ℝ)) := by
    have h1 := mul_le_mul_of_nonneg_left hRx_ub hcoeff_nn
    have hnn : 0 ≤ ε_Am + (Δ_L : ℝ) := by positivity
    nlinarith only [h1, hcoeff_le2, hnn]
  have hgap_qdx : (η_B - α) * (1 - 1 / ((r : ℝ) + 1) + η_B) * q * (m_B : ℝ) ≤
      (η_B - α) * (q * d_x) := by
    have hηα : 0 ≤ (η_B - α) * q := mul_nonneg (sub_nonneg.mpr hα_le) hq0
    have h1 := mul_le_mul_of_nonneg_left hdx_lo hηα
    linarith only [h1]
  linarith [hcard_lb, hSgood_lb, hmul_Rx, hlink_err, hgap_qdx]

/-- Phase 3 hypotheses for `SimpleGraph.exists_link_factor_cover`: derives all degree, codegree,
`C`-degree, link-graph minimum-degree, and exponential potential-function bounds for
`R = (H_cd \ D_A) ⊔ L_AB` and `deleteInside G_B C`. -/
lemma cover_down_link_hypotheses {r n m_B d_lo T Δ_B codeg_max Δ_L D_cap : ℕ} (hr : 3 ≤ r)
    (hT_pos : 0 < T)
    {η_B α q ε_Am ε_Bn B_1 B_3 c₁ c₃ : ℝ}
    (B C : Finset (Fin r × Fin n))
    (hη_B : 0 ≤ η_B) (hq0 : 0 ≤ q) (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hα_le : α ≤ η_B)
    (hεAm0 : 0 ≤ ε_Am) (hεBn0 : 0 ≤ ε_Bn)
    (hd_lo_ub : (d_lo : ℝ) ≤ (1 - 1 / ((r : ℝ) + 1) + η_B) * q * (m_B : ℝ) -
      ε_Am - (((r - 1) * Δ_L : ℕ) : ℝ))
    (hΔB_lb : q * (n : ℝ) + ε_Bn + (Δ_L : ℝ) ≤ (Δ_B : ℝ))
    (hcodeg_lb : q ^ 2 * (m_B : ℝ) + ε_Am + 2 * (Δ_L : ℝ) ≤ (codeg_max : ℝ))
    (hlink_err : B_1 + 3 * ε_Am + (((r - 1) * Δ_L : ℕ) : ℝ) + 2 * (Δ_L : ℝ) + (D_cap : ℝ) ≤
      (η_B - α) * (1 - 1 / ((r : ℝ) + 1) + η_B) * q * (m_B : ℝ))
    (hpot1_rate : 2 * (((r - 1 : ℕ) : ℝ) * (Δ_B : ℝ) * (codeg_max : ℝ)) +
      c₁ * (n : ℝ) * (T : ℝ) ≤ B_1 * (T : ℝ))
    (hN_pot1_n : (n : ℝ) ^ 2 * Real.exp (-c₁ * (n : ℝ)) <
      1 / (2 * (r : ℝ) ^ 3 * Real.exp 2))
    (hpot3_rate : C.Nonempty → 2 * (((r - 1 : ℕ) : ℝ) * (Δ_B : ℝ) * (Δ_L : ℝ)) +
      c₃ * (n : ℝ) * (T : ℝ) ≤ B_3 * (T : ℝ))
    (hN_pot3_n : C.Nonempty → (n : ℝ) * Real.exp (-c₃ * (n : ℝ)) <
      1 / (2 * (r : ℝ) ^ 2))
    (hBc_card : ∀ i : Fin r, ((B \ C) ∩ multipartitePart r n i).card = m_B)
    (G H_cd L_AB D_A R G_B : SimpleGraph (Fin r × Fin n))
    [DecidableRel G.Adj] [DecidableRel H_cd.Adj] [DecidableRel L_AB.Adj]
    [DecidableRel D_A.Adj] [DecidableRel R.Adj] [DecidableRel (deleteInside G_B C).Adj]
    (hR_eq : R = (H_cd \ D_A) ⊔ L_AB) (hGB_eq : G_B = restrictGraph G B \ D_A)
    (hBclean_min : ∀ x : Fin r × Fin n, ∀ b : Fin r, b ≠ x.1 →
      (fractionalCliqueDecompThreshold r + η_B) * (m_B : ℝ) ≤
        (G.crossDegree ((B \ C) ∩ multipartitePart r n b) x : ℝ))
    (hH_bip : ∀ u v, H_cd.Adj u v →
      (u ∈ Finset.univ \ B ∧ v ∈ B \ C) ∨ (u ∈ B \ C ∧ v ∈ Finset.univ \ B))
    (hH_degA : ∀ x ∈ Finset.univ \ B, ∀ c : Fin r, c ≠ x.1 →
      |(H_cd.crossDegree ((B \ C) ∩ multipartitePart r n c) x : ℝ) -
        q * (G.crossDegree ((B \ C) ∩ multipartitePart r n c) x : ℝ)| < ε_Am)
    (hH_degB : ∀ v ∈ B \ C, ∀ a : Fin r, a ≠ v.1 →
      |(H_cd.crossDegree ((Finset.univ \ B) ∩ multipartitePart r n a) v : ℝ) -
        q * (G.crossDegree ((Finset.univ \ B) ∩ multipartitePart r n a) v : ℝ)| < ε_Bn)
    (hH_link : ∀ x ∈ Finset.univ \ B, ∀ v ∈ B, ∀ c : Fin r, c ≠ x.1 → c ≠ v.1 →
      |((((B \ C) ∩ multipartitePart r n c).filter fun w ↦
          H_cd.Adj x w ∧ G.Adj v w).card : ℝ) -
        q * ((((B \ C) ∩ multipartitePart r n c).filter fun w ↦
          G.Adj x w ∧ G.Adj v w).card : ℝ)| < ε_Am)
    (hH_codeg : ∀ u ∈ Finset.univ \ B, ∀ v ∈ Finset.univ \ B, u ≠ v →
      ∀ c : Fin r, c ≠ u.1 → c ≠ v.1 →
        |((((B \ C) ∩ multipartitePart r n c).filter fun w ↦
            H_cd.Adj u w ∧ H_cd.Adj v w).card : ℝ) -
          q ^ 2 * ((((B \ C) ∩ multipartitePart r n c).filter fun w ↦
            G.Adj u w ∧ G.Adj v w).card : ℝ)| < ε_Am)
    (hLAB_deg : ∀ x : Fin r × Fin n, ∀ j : Fin r, j ≠ x.1 →
      L_AB.crossDegree (multipartitePart r n j) x ≤ Δ_L)
    (hDA_degA : ∀ x ∈ Finset.univ \ B, ∀ k : Fin r, k ≠ x.1 →
      D_A.crossDegree ((B \ C) ∩ multipartitePart r n k) x ≤ (r - 1) * Δ_L)
    (hDA_degB_le : ∀ v ∈ B, ∀ c : Fin r, c ≠ v.1 →
      D_A.crossDegree (multipartitePart r n c) v ≤ D_cap) :
    (∀ x ∈ Finset.univ \ B, ∀ j : Fin r, j ≠ x.1 →
      d_lo ≤ R.crossDegree (multipartitePart r n j) x) ∧
    (∀ v ∈ B, ∀ a : Fin r, a ≠ v.1 → R.crossDegree (multipartitePart r n a) v ≤ Δ_B) ∧
    (∀ x ∈ Finset.univ \ B, ∀ x' ∈ Finset.univ \ B, x ≠ x' →
      ∀ c : Fin r, c ≠ x.1 → c ≠ x'.1 →
        (R.crossNeighbors (multipartitePart r n c) x ∩
          R.crossNeighbors (multipartitePart r n c) x').card ≤ codeg_max) ∧
    (∀ x ∈ Finset.univ \ B, ∀ c : Fin r, c ≠ x.1 →
      (R.crossNeighbors (C ∩ multipartitePart r n c) x).card ≤ Δ_L) ∧
    (∀ x ∈ Finset.univ \ B, ∀ v ∈ B, R.Adj x v → ∀ c : Fin r, c ≠ x.1 → c ≠ v.1 →
      (1 - 1 / (r : ℝ) + α) * (R.crossDegree (multipartitePart r n c) x : ℝ) + B_1 ≤
        (((deleteInside G_B C).crossNeighbors
          (R.crossNeighbors (multipartitePart r n c) x) v).card : ℝ)) ∧
    (((r : ℝ) ^ 3 * (n : ℝ) ^ 2) *
      Real.exp (2 * (1 + ((r - 1 : ℕ) : ℝ) * (Δ_B : ℝ) * (codeg_max : ℝ) / (T : ℝ)) - B_1) <
      1 / 2) ∧
    (C.Nonempty → ((r : ℝ) ^ 2 * (n : ℝ)) *
      Real.exp (2 * (((r - 1 : ℕ) : ℝ) * (Δ_B : ℝ) * (Δ_L : ℝ) / (T : ℝ)) - B_3) < 1 / 2) := by
  classical
  let A : Finset (Fin r × Fin n) := Finset.univ \ B
  let B_clean : Finset (Fin r × Fin n) := B \ C
  have hdisj_AB : Disjoint A B_clean :=
    Finset.disjoint_left.mpr fun z hzA hzBc ↦
      (Finset.mem_sdiff.mp hzA).2 (Finset.mem_sdiff.mp hzBc).1
  have hrR : (3 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have hmB_nn : (0 : ℝ) ≤ (m_B : ℝ) := Nat.cast_nonneg m_B
  have hT_posR : (0 : ℝ) < (T : ℝ) := by exact_mod_cast hT_pos
  have hδ_lo : 1 - 1 / ((r : ℝ) + 1) ≤ fractionalCliqueDecompThreshold r :=
    one_sub_inv_succ_le_fractionalCliqueDecompThreshold hr
  have hR_deg_lo : ∀ x ∈ A, ∀ j : Fin r, j ≠ x.1 →
      d_lo ≤ R.crossDegree (multipartitePart r n j) x := fun x hxA j hjx ↦ by
    have hsub : H_cd.crossNeighbors (B_clean ∩ multipartitePart r n j) x \
        D_A.crossNeighbors (B_clean ∩ multipartitePart r n j) x ⊆
        R.crossNeighbors (multipartitePart r n j) x := fun w hw ↦ by
      rcases Finset.mem_sdiff.mp hw with ⟨hH, hnDA⟩
      have hH' := (mem_crossNeighbors_iff _ _ _ _).mp hH
      exact (mem_crossNeighbors_iff _ _ _ _).mpr ⟨(Finset.mem_inter.mp hH'.1).2,
        hR_eq ▸ Or.inl ⟨hH'.2, fun hD ↦ hnDA ((mem_crossNeighbors_iff _ _ _ _).mpr ⟨hH'.1, hD⟩)⟩⟩
    have hcard : H_cd.crossDegree (B_clean ∩ multipartitePart r n j) x -
        D_A.crossDegree (B_clean ∩ multipartitePart r n j) x ≤
        R.crossDegree (multipartitePart r n j) x := by
      rw [crossDegree_def, crossDegree_def, crossDegree_def]
      exact (Finset.le_card_sdiff _ _).trans (Finset.card_le_card hsub)
    have hconc := (abs_lt.mp (hH_degA x hxA j hjx)).1
    have hGlo : (fractionalCliqueDecompThreshold r + η_B) * (m_B : ℝ) ≤
        (G.crossDegree (B_clean ∩ multipartitePart r n j) x : ℝ) := hBclean_min x j hjx
    have hDA_R : (D_A.crossDegree (B_clean ∩ multipartitePart r n j) x : ℝ) ≤
        (((r - 1) * Δ_L : ℕ) : ℝ) := by exact_mod_cast hDA_degA x hxA j hjx
    have hcardR : (H_cd.crossDegree (B_clean ∩ multipartitePart r n j) x : ℝ) -
        (D_A.crossDegree (B_clean ∩ multipartitePart r n j) x : ℝ) ≤
        (R.crossDegree (multipartitePart r n j) x : ℝ) := by
      by_cases hle : D_A.crossDegree (B_clean ∩ multipartitePart r n j) x ≤
          H_cd.crossDegree (B_clean ∩ multipartitePart r n j) x
      · rw [← Nat.cast_sub hle]; exact_mod_cast hcard
      · have hltR : (H_cd.crossDegree (B_clean ∩ multipartitePart r n j) x : ℝ) <
            (D_A.crossDegree (B_clean ∩ multipartitePart r n j) x : ℝ) := by
          exact_mod_cast (show H_cd.crossDegree (B_clean ∩ multipartitePart r n j) x <
            D_A.crossDegree (B_clean ∩ multipartitePart r n j) x by omega)
        linarith only [hltR, Nat.cast_nonneg (α := ℝ) (R.crossDegree (multipartitePart r n j) x)]
    have hqG : (1 - 1 / ((r : ℝ) + 1) + η_B) * q * (m_B : ℝ) ≤
        q * (G.crossDegree (B_clean ∩ multipartitePart r n j) x : ℝ) := by
      have h1 : (1 - 1 / ((r : ℝ) + 1) + η_B) * (m_B : ℝ) ≤
          (G.crossDegree (B_clean ∩ multipartitePart r n j) x : ℝ) := by
        nlinarith only [hGlo, hδ_lo, hmB_nn]
      have h2 := mul_le_mul_of_nonneg_left h1 hq0
      linarith only [h2]
    exact Nat.cast_le (α := ℝ).mp (by
      dsimp only [B_clean] at hcardR hqG hDA_R ⊢
      linarith only [hd_lo_ub, hcardR, hconc, hqG, hDA_R])
  have hR_deg_B : ∀ v ∈ B, ∀ a : Fin r, a ≠ v.1 →
      R.crossDegree (multipartitePart r n a) v ≤ Δ_B := fun v hvB a hav ↦ by
    have hle : R.crossDegree (multipartitePart r n a) v ≤
        H_cd.crossDegree (multipartitePart r n a) v +
          L_AB.crossDegree (multipartitePart r n a) v := by
      rw [crossDegree_def, crossDegree_def, crossDegree_def]
      refine (Finset.card_le_card fun u hu ↦ ?_).trans (Finset.card_union_le _ _)
      rcases (mem_crossNeighbors_iff _ _ _ _).mp hu with ⟨huP, hRu⟩
      rw [hR_eq] at hRu
      rcases hRu with ⟨hH, _⟩ | hL
      · exact Finset.mem_union_left _ ((mem_crossNeighbors_iff _ _ _ _).mpr ⟨huP, hH⟩)
      · exact Finset.mem_union_right _ ((mem_crossNeighbors_iff _ _ _ _).mpr ⟨huP, hL⟩)
    have hH_ub : (H_cd.crossDegree (multipartitePart r n a) v : ℝ) ≤ q * (n : ℝ) + ε_Bn := by
      by_cases hvBc : v ∈ B_clean
      · rw [bip_crossDegree_eq_left H_cd A B_clean (multipartitePart r n a) hdisj_AB hH_bip hvBc]
        have hconc := (abs_lt.mp (hH_degB v hvBc a hav)).2
        have hG_le : (G.crossDegree (A ∩ multipartitePart r n a) v : ℝ) ≤ (n : ℝ) := by
          rw [crossDegree_def]
          exact_mod_cast (Finset.card_le_card fun u hu ↦
            (Finset.mem_inter.mp ((mem_crossNeighbors_iff _ _ _ _).mp hu).1).2).trans
            (le_of_eq (card_multipartitePart r n a))
        nlinarith only [hconc, hG_le, hq0]
      · have hvA : v ∉ A := fun h ↦ (Finset.mem_sdiff.mp h).2 hvB
        rw [bip_crossDegree_zero_of_notMem H_cd A B_clean (multipartitePart r n a) hH_bip hvA hvBc]
        simp only [CharP.cast_eq_zero]; positivity
    have h2 : (L_AB.crossDegree (multipartitePart r n a) v : ℝ) ≤ (Δ_L : ℝ) := by
      exact_mod_cast hLAB_deg v a hav
    have hleR : (R.crossDegree (multipartitePart r n a) v : ℝ) ≤
        (H_cd.crossDegree (multipartitePart r n a) v : ℝ) +
          (L_AB.crossDegree (multipartitePart r n a) v : ℝ) := by exact_mod_cast hle
    exact Nat.cast_le (α := ℝ).mp (by linarith only [hleR, hH_ub, h2, hΔB_lb])
  have hR_codeg : ∀ x ∈ A, ∀ x' ∈ A, x ≠ x' → ∀ c : Fin r, c ≠ x.1 → c ≠ x'.1 →
      (R.crossNeighbors (multipartitePart r n c) x ∩
        R.crossNeighbors (multipartitePart r n c) x').card ≤ codeg_max := by
    intro x hxA x' hx'A hxx' c hcx hcx'
    let SH := (B_clean ∩ multipartitePart r n c).filter fun w ↦ H_cd.Adj x w ∧ H_cd.Adj x' w
    have hsub : R.crossNeighbors (multipartitePart r n c) x ∩
        R.crossNeighbors (multipartitePart r n c) x' ⊆
        SH ∪ (L_AB.crossNeighbors (multipartitePart r n c) x ∪
          L_AB.crossNeighbors (multipartitePart r n c) x') := fun w hw ↦ by
      rcases Finset.mem_inter.mp hw with ⟨h1, h2⟩
      rcases (mem_crossNeighbors_iff _ _ _ _).mp h1 with ⟨hwc, hR1⟩
      rcases (mem_crossNeighbors_iff _ _ _ _).mp h2 with ⟨_, hR2⟩
      rw [hR_eq] at hR1 hR2
      rcases hR1 with ⟨hHx, _⟩ | hLx
      · rcases hR2 with ⟨hHx', _⟩ | hLx'
        · have hwBc : w ∈ B_clean := (hH_bip x w hHx).elim (fun h ↦ h.2)
            (fun h ↦ ((Finset.mem_sdiff.mp hxA).2 (Finset.mem_sdiff.mp h.1).1).elim)
          exact Finset.mem_union_left _
            (Finset.mem_filter.mpr ⟨Finset.mem_inter.mpr ⟨hwBc, hwc⟩, hHx, hHx'⟩)
        · exact Finset.mem_union_right _
            (Finset.mem_union_right _ ((mem_crossNeighbors_iff _ _ _ _).mpr ⟨hwc, hLx'⟩))
      · exact Finset.mem_union_right _
          (Finset.mem_union_left _ ((mem_crossNeighbors_iff _ _ _ _).mpr ⟨hwc, hLx⟩))
    have hcard : (R.crossNeighbors (multipartitePart r n c) x ∩
        R.crossNeighbors (multipartitePart r n c) x').card ≤
        SH.card + L_AB.crossDegree (multipartitePart r n c) x +
          L_AB.crossDegree (multipartitePart r n c) x' := by
      have h1 := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
      have h2 := Finset.card_union_le (L_AB.crossNeighbors (multipartitePart r n c) x)
        (L_AB.crossNeighbors (multipartitePart r n c) x')
      rw [crossDegree_def, crossDegree_def]; omega
    have hSH_ub : (SH.card : ℝ) ≤ q ^ 2 * (m_B : ℝ) + ε_Am := by
      have hconc := (abs_lt.mp (hH_codeg x hxA x' hx'A hxx' c hcx hcx')).2
      have hG_le : (((B_clean ∩ multipartitePart r n c).filter
          fun w ↦ G.Adj x w ∧ G.Adj x' w).card : ℝ) ≤ (m_B : ℝ) := by
        exact_mod_cast (Finset.card_filter_le _ _).trans (le_of_eq (hBc_card c))
      dsimp only [SH, B_clean] at hG_le ⊢
      nlinarith only [hconc, hG_le, sq_nonneg q]
    have hcR : ((R.crossNeighbors (multipartitePart r n c) x ∩
        R.crossNeighbors (multipartitePart r n c) x').card : ℝ) ≤
        (SH.card : ℝ) + (L_AB.crossDegree (multipartitePart r n c) x : ℝ) +
          (L_AB.crossDegree (multipartitePart r n c) x' : ℝ) := by exact_mod_cast hcard
    have h1 : (L_AB.crossDegree (multipartitePart r n c) x : ℝ) ≤ (Δ_L : ℝ) := by
      exact_mod_cast hLAB_deg x c hcx
    have h2 : (L_AB.crossDegree (multipartitePart r n c) x' : ℝ) ≤ (Δ_L : ℝ) := by
      exact_mod_cast hLAB_deg x' c hcx'
    exact Nat.cast_le (α := ℝ).mp (by linarith only [hcR, hSH_ub, h1, h2, hcodeg_lb])
  have hR_degC : ∀ x ∈ A, ∀ c : Fin r, c ≠ x.1 →
      (R.crossNeighbors (C ∩ multipartitePart r n c) x).card ≤ Δ_L := fun x hxA c hcx ↦ by
    have hsub : R.crossNeighbors (C ∩ multipartitePart r n c) x ⊆
        L_AB.crossNeighbors (multipartitePart r n c) x := fun w hw ↦ by
      rcases (mem_crossNeighbors_iff _ _ _ _).mp hw with ⟨hwCP, hRw⟩
      rw [hR_eq] at hRw
      rcases hRw with ⟨hH, _⟩ | hL
      · exfalso
        have hwBc : w ∈ B_clean := (hH_bip x w hH).elim (fun h ↦ h.2)
          (fun h ↦ ((Finset.mem_sdiff.mp hxA).2 (Finset.mem_sdiff.mp h.1).1).elim)
        exact (Finset.mem_sdiff.mp hwBc).2 (Finset.mem_inter.mp hwCP).1
      · exact (mem_crossNeighbors_iff _ _ _ _).mpr ⟨(Finset.mem_inter.mp hwCP).2, hL⟩
    exact (Finset.card_le_card hsub).trans (by rw [← crossDegree_def]; exact hLAB_deg x c hcx)
  have hR_link := cover_down_link_deg_bound hr hη_B hq0 hα0 hα1 hα_le hεAm0
    hlink_err B C hBc_card G H_cd L_AB D_A R G_B hR_eq hGB_eq hBclean_min hH_bip hH_degA hH_link
    hLAB_deg hDA_degA hDA_degB_le
  have hpot1 : ((r : ℝ) ^ 3 * (n : ℝ) ^ 2) *
      Real.exp (2 * (1 + ((r - 1 : ℕ) : ℝ) * (Δ_B : ℝ) * (codeg_max : ℝ) / (T : ℝ)) - B_1) <
      1 / 2 := by
    have hquot : 2 * (((r - 1 : ℕ) : ℝ) * (Δ_B : ℝ) * (codeg_max : ℝ) / (T : ℝ)) - B_1 ≤
        -c₁ * (n : ℝ) := by
      have hdiv : 2 * (((r - 1 : ℕ) : ℝ) * (Δ_B : ℝ) * (codeg_max : ℝ)) / (T : ℝ) ≤
          B_1 - c₁ * (n : ℝ) := (div_le_iff₀ hT_posR).mpr (by linarith only [hpot1_rate])
      linarith only [hdiv, show 2 * (((r - 1 : ℕ) : ℝ) * (Δ_B : ℝ) * (codeg_max : ℝ) / (T : ℝ)) =
        2 * (((r - 1 : ℕ) : ℝ) * (Δ_B : ℝ) * (codeg_max : ℝ)) / (T : ℝ) by ring]
    have hexp : Real.exp (2 * (1 + ((r - 1 : ℕ) : ℝ) * (Δ_B : ℝ) * (codeg_max : ℝ) / (T : ℝ)) -
        B_1) ≤ Real.exp 2 * Real.exp (-c₁ * (n : ℝ)) := by
      rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith only [hquot])
    have hden : 0 < 2 * (r : ℝ) ^ 3 * Real.exp 2 := by positivity
    calc ((r : ℝ) ^ 3 * (n : ℝ) ^ 2) *
          Real.exp (2 * (1 + ((r - 1 : ℕ) : ℝ) * (Δ_B : ℝ) * (codeg_max : ℝ) / (T : ℝ)) - B_1)
        ≤ ((r : ℝ) ^ 3 * Real.exp 2) * ((n : ℝ) ^ 2 * Real.exp (-c₁ * (n : ℝ))) := by
          have := mul_le_mul_of_nonneg_left hexp (show 0 ≤ (r : ℝ) ^ 3 * (n : ℝ) ^ 2 by positivity)
          linarith
      _ < ((r : ℝ) ^ 3 * Real.exp 2) * (1 / (2 * (r : ℝ) ^ 3 * Real.exp 2)) :=
          mul_lt_mul_of_pos_left hN_pot1_n (by positivity)
      _ = 1 / 2 := by field_simp [hden.ne']
  have hpot3 : C.Nonempty → ((r : ℝ) ^ 2 * (n : ℝ)) *
      Real.exp (2 * (((r - 1 : ℕ) : ℝ) * (Δ_B : ℝ) * (Δ_L : ℝ) / (T : ℝ)) - B_3) < 1 / 2 := by
    intro hCne
    have hquot : 2 * (((r - 1 : ℕ) : ℝ) * (Δ_B : ℝ) * (Δ_L : ℝ) / (T : ℝ)) - B_3 ≤
        -c₃ * (n : ℝ) := by
      have hdiv : 2 * (((r - 1 : ℕ) : ℝ) * (Δ_B : ℝ) * (Δ_L : ℝ)) / (T : ℝ) ≤
          B_3 - c₃ * (n : ℝ) := (div_le_iff₀ hT_posR).mpr (by linarith only [hpot3_rate hCne])
      linarith only [hdiv, show 2 * (((r - 1 : ℕ) : ℝ) * (Δ_B : ℝ) * (Δ_L : ℝ) / (T : ℝ)) =
        2 * (((r - 1 : ℕ) : ℝ) * (Δ_B : ℝ) * (Δ_L : ℝ)) / (T : ℝ) by ring]
    have hexp : Real.exp (2 * (((r - 1 : ℕ) : ℝ) * (Δ_B : ℝ) * (Δ_L : ℝ) / (T : ℝ)) - B_3) ≤
        Real.exp (-c₃ * (n : ℝ)) := Real.exp_le_exp.mpr hquot
    have hden : 0 < 2 * (r : ℝ) ^ 2 := by positivity
    calc ((r : ℝ) ^ 2 * (n : ℝ)) *
          Real.exp (2 * (((r - 1 : ℕ) : ℝ) * (Δ_B : ℝ) * (Δ_L : ℝ) / (T : ℝ)) - B_3)
        ≤ (r : ℝ) ^ 2 * ((n : ℝ) * Real.exp (-c₃ * (n : ℝ))) := by
          have := mul_le_mul_of_nonneg_left hexp (show 0 ≤ (r : ℝ) ^ 2 * (n : ℝ) by positivity)
          linarith
      _ < (r : ℝ) ^ 2 * (1 / (2 * (r : ℝ) ^ 2)) :=
          mul_lt_mul_of_pos_left (hN_pot3_n hCne) (by positivity)
      _ = 1 / 2 := by field_simp [hden.ne']
  exact ⟨hR_deg_lo, hR_deg_B, hR_codeg, hR_degC, hR_link, hpot1, hpot3⟩

end

end PaperLib.SimpleGraph
