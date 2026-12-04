/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.HypergraphRegularity.MultipartiteVortex
public import PaperLib.Combinatorics.HypergraphRegularity.MultipartiteCoverDown
public import PaperLib.Combinatorics.HypergraphRegularity.MultipartiteAbsorber

/-!
# Proof of the Barber–Kühn–Lo–Osthus–Taylor Multipartite Clique Decomposition Theorem

Combines `SimpleGraph.exists_vortex_chain`, `SimpleGraph.exists_exclusive_absorber`, and
`SimpleGraph.exists_cover_down` to prove the canonical and general-type
Barber–Kühn–Lo–Osthus–Taylor multipartite clique decomposition theorem.
-/

namespace SimpleGraph

public section

/-- Canonical-type proof of Barber–Kühn–Lo–Osthus–Taylor on `Fin r × Fin n`. -/
private theorem exists_clique_decomp_canonical {r : ℕ} (hr : 3 ≤ r) {η : ℝ} (hη : 0 < η) :
    ∃ N₀ : ℕ, ∀ {n : ℕ}, N₀ ≤ n →
      ∀ (G : SimpleGraph (Fin r × Fin n)) [DecidableRel G.Adj],
        G.IsCliqueDivisibleMultipartite (multipartitePart r n) →
        (fractionalCliqueDecompThreshold r + η) * (n : ℝ) ≤
          (G.multipartiteMinDegree (multipartitePart r n) : ℝ) →
        G.HasPureCliqueDecomp r := by
  classical
  let η' : ℝ := min η (1 / 4)
  have hη'0 : 0 < η' := lt_min hη (by norm_num)
  have hη'4 : η' ≤ 1 / 4 := min_le_right _ _
  have hη'_le : η' ≤ η := min_le_left _ _
  let p : ℝ := η' / 32
  have hp0 : 0 < p := by positivity
  have hp128 : p ≤ 1 / 128 := by dsimp only [p]; linarith only [hη'4]
  obtain ⟨ε_loss, ε_G, N_cd, hεl0, hεG0, hεl_le, hεG_le, hCD⟩ :=
    exists_cover_down hr hη'0 hη'4 hp0 (le_refl p)
  obtain ⟨N_abs, hAbs⟩ := exists_exclusive_absorber hr (show 0 < η' / 2 by positivity)
  have hεG_le1 : ε_G / 2 ≤ 1 := by linarith only [hεG_le, hεl_le, hη'4]
  obtain ⟨M_min, M_max, N_v, hM_cd, hM_4, hM_mm, _, hVortex⟩ :=
    exists_vortex_chain hr hp0 hp128 (show 0 < ε_G / 2 by positivity) hεG_le1 N_cd
  let M_abs : ℕ := 2 ^ ((r * M_max) ^ 2) * (15 * r ^ 4 * M_max ^ 2)
  let N₀ : ℕ := max (max N_v (2 * N_abs + 2))
    (max (Nat.ceil (100 * ((M_abs : ℝ) + (M_max : ℝ)) / η') + 1)
      (Nat.ceil (2 * (M_max : ℝ) / (p * ε_loss)) + 1))
  refine ⟨N₀, fun {n} hn G _ hdiv hmin ↦ ?_⟩
  have hn_v : N_v ≤ n := (le_trans (le_max_left _ _) (le_max_left _ _)).trans hn
  have hn_abs : 2 * N_abs + 2 ≤ n := (le_trans (le_max_right _ _) (le_max_left _ _)).trans hn
  have hn_loss0 : 100 * ((M_abs : ℝ) + (M_max : ℝ)) ≤ η' * (n : ℝ) := by
    have hle : Nat.ceil (100 * ((M_abs : ℝ) + (M_max : ℝ)) / η') + 1 ≤ n :=
      (le_trans (le_max_left _ _) (le_max_right _ _)).trans hn
    have hR : 100 * ((M_abs : ℝ) + (M_max : ℝ)) / η' ≤ (n : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast (by omega :
        Nat.ceil (100 * ((M_abs : ℝ) + (M_max : ℝ)) / η') ≤ n))
    have hmul := (div_le_iff₀ hη'0).mp hR
    linarith only [hmul]
  have hn_Mmax : 2 * (M_max : ℝ) ≤ p * ε_loss * (n : ℝ) := by
    have hle : Nat.ceil (2 * (M_max : ℝ) / (p * ε_loss)) + 1 ≤ n :=
      (le_trans (le_max_right _ _) (le_max_right _ _)).trans hn
    have hR : 2 * (M_max : ℝ) / (p * ε_loss) ≤ (n : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast (by omega :
        Nat.ceil (2 * (M_max : ℝ) / (p * ε_loss)) ≤ n))
    have hmul := (div_le_iff₀ (show 0 < p * ε_loss by positivity)).mp hR
    linarith only [hmul]
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hmin' : (fractionalCliqueDecompThreshold r + η') * (n : ℝ) ≤
      (G.multipartiteMinDegree (multipartitePart r n) : ℝ) :=
    (mul_le_mul_of_nonneg_right (by linarith only [hη'_le]) hn_pos.le).trans hmin
  have hG_mp : ∀ u v, G.Adj u v → u.1 ≠ v.1 := fun u v huv heq ↦
    hdiv.1.2.2 u.1 u (mem_multipartitePart_iff.mpr rfl) v
      (mem_multipartitePart_iff.mpr heq.symm) huv
  obtain ⟨ℓ, m, U, hℓ1, hm0, hmℓ_lo, hmℓ_hi, hU0, hm_step, hUsub, hUcard, hUdeg⟩ :=
    hVortex hn_v G
  have hU_anti : ∀ {a b : ℕ}, a ≤ b → b ≤ ℓ → U b ⊆ U a := by
    intro a b hab hb
    induction b with
    | zero =>
      obtain rfl : a = 0 := by omega
      exact Finset.Subset.rfl
    | succ b ih =>
      by_cases ha : a = b + 1
      · subst ha; exact Finset.Subset.rfl
      · exact (hUsub b (by omega)).trans (ih (by omega) (by omega))
  have hm_ge_Mmin : ∀ k ≤ ℓ, M_min ≤ m k := by
    intro k hk
    have hsub := hU_anti hk (le_refl ℓ)
    have i0 : Fin r := ⟨0, by omega⟩
    rw [← hUcard k hk i0]
    exact hmℓ_lo.trans (by
      rw [← hUcard ℓ (le_refl ℓ) i0]
      exact Finset.card_le_card (Finset.inter_subset_inter_right hsub))
  have hm_pos : ∀ k ≤ ℓ, (0 : ℝ) < (m k : ℝ) := fun k hk ↦ by
    have := hm_ge_Mmin k hk; exact_mod_cast (show 0 < m k by omega)
  have hU_deg_mul : ∀ k ≤ ℓ, ∀ x ∈ U (k - 2), ∀ b : Fin r,
      |(G.crossDegree (U k ∩ multipartitePart r n b) x : ℝ) -
        ((G.crossDegree (multipartitePart r n b) x : ℝ) / (n : ℝ)) * (m k : ℝ)| ≤
        (ε_G / 4) * (m k : ℝ) := by
    intro k hk x hx b
    have h1 := hUdeg k hk x hx b
    have hmk : (0 : ℝ) < (m k : ℝ) := hm_pos k hk
    have heq : (G.crossDegree (U k ∩ multipartitePart r n b) x : ℝ) -
        ((G.crossDegree (multipartitePart r n b) x : ℝ) / (n : ℝ)) * (m k : ℝ) =
        ((G.crossDegree (U k ∩ multipartitePart r n b) x : ℝ) / (m k : ℝ) -
          (G.crossDegree (multipartitePart r n b) x : ℝ) / (n : ℝ)) * (m k : ℝ) := by
      field_simp [hmk.ne']
    rw [heq, abs_mul, abs_of_pos hmk]
    have hmul := mul_le_mul_of_nonneg_right h1 hmk.le
    linarith only [hmul]
  have hG_deg_lo : ∀ x : Fin r × Fin n, ∀ b : Fin r, b ≠ x.1 →
      fractionalCliqueDecompThreshold r + η' ≤
        (G.crossDegree (multipartitePart r n b) x : ℝ) / (n : ℝ) := fun x b hbx ↦ by
    rw [le_div_iff₀ hn_pos]
    exact hmin'.trans (Nat.cast_le (α := ℝ).mpr (multipartiteMinDegree_le_crossDegree G
      (multipartitePart r n) hbx.symm (mem_multipartitePart_iff.mpr rfl)))
  -- Step 1: Reserve exclusive absorber `A ≤ G` on `V_abs := U 0 \ (U 1 \ U ℓ)` with `U = F = U ℓ`.
  let V_abs : Finset (Fin r × Fin n) := Finset.univ \ (U 1 \ U ℓ)
  have hUℓ_sub_U1 : U ℓ ⊆ U 1 := hU_anti hℓ1 (le_refl ℓ)
  have hUℓ_sub_Vabs : U ℓ ⊆ V_abs := fun v hv ↦
    Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun h ↦ (Finset.mem_sdiff.mp h).2 hv⟩
  have hmℓ_le_m1 : m ℓ ≤ m 1 := by
    have i0 : Fin r := ⟨0, by omega⟩
    rw [← hUcard ℓ (le_refl ℓ) i0, ← hUcard 1 hℓ1 i0]
    exact Finset.card_le_card (Finset.inter_subset_inter_right hUℓ_sub_U1)
  have hm1_le_n : m 1 ≤ n := by
    have h1 := (hm_step 0 (by omega)).2; rw [hm0] at h1
    exact_mod_cast (show (m 1 : ℝ) ≤ (n : ℝ) by nlinarith only [h1, hp0, hp128, hn_pos])
  let n_abs : ℕ := n - (m 1 - m ℓ)
  have hVabs_card : ∀ i : Fin r, (V_abs ∩ multipartitePart r n i).card = n_abs := fun i ↦ by
    have h1 : (U 1 \ U ℓ) ∩ multipartitePart r n i =
        (U 1 ∩ multipartitePart r n i) \ (U ℓ ∩ multipartitePart r n i) := by
      ext v; simp only [Finset.mem_inter, Finset.mem_sdiff]; tauto
    have h2 : ((U 1 \ U ℓ) ∩ multipartitePart r n i).card = m 1 - m ℓ := by
      rw [h1, Finset.card_sdiff,
        Finset.inter_eq_left.mpr (Finset.inter_subset_inter_right hUℓ_sub_U1),
        hUcard 1 hℓ1 i, hUcard ℓ (le_refl ℓ) i]
    have h3 : V_abs ∩ multipartitePart r n i =
        multipartitePart r n i \ ((U 1 \ U ℓ) ∩ multipartitePart r n i) := by
      ext v; simp only [V_abs, Finset.mem_inter, Finset.mem_sdiff, Finset.mem_univ, true_and]; tauto
    rw [h3, Finset.card_sdiff, Finset.inter_eq_left.mpr Finset.inter_subset_right,
      card_multipartitePart, h2]
  have hnabs_ge : (n : ℝ) / 2 ≤ (n_abs : ℝ) := by
    have h1 := (hm_step 0 (by omega)).2; rw [hm0] at h1
    have hcast : (n_abs : ℝ) = (n : ℝ) - ((m 1 : ℝ) - (m ℓ : ℝ)) := by
      dsimp only [n_abs]; rw [Nat.cast_sub (by omega), Nat.cast_sub hmℓ_le_m1]
    rw [hcast]; nlinarith only [h1, hp0, hp128, hn_pos, Nat.cast_nonneg (α := ℝ) (m ℓ)]
  have hnabs_le : (n_abs : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.sub_le n (m 1 - m ℓ)
  obtain ⟨e_abs, he_abs⟩ := exists_partEquiv V_abs hVabs_card
  let G_abs : SimpleGraph (Fin r × Fin n_abs) := pullGraph e_abs G
  have hGabs_min : (1 - 1 / ((r : ℝ) + 1) + η' / 2) * (n_abs : ℝ) ≤
      (G_abs.multipartiteMinDegree (multipartitePart r n_abs) : ℝ) := by
    have hδ := one_sub_inv_succ_le_fractionalCliqueDecompThreshold hr
    have hpos_coef : 0 ≤ 1 - 1 / ((r : ℝ) + 1) + η' / 2 := by
      have hrR : (3 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
      have hinv : 1 / ((r : ℝ) + 1) ≤ 1 / 4 :=
        div_le_div_of_nonneg_left zero_le_one (by norm_num) (by linarith only [hrR])
      linarith only [hinv, hη'0]
    have hnat : Nat.ceil ((1 - 1 / ((r : ℝ) + 1) + η' / 2) * (n_abs : ℝ)) ≤
        G_abs.multipartiteMinDegree (multipartitePart r n_abs) := by
      refine le_multipartiteMinDegree_of_forall (by omega)
        (by exact_mod_cast (show (0 : ℝ) < (n_abs : ℝ) by linarith only [hnabs_ge, hn_pos])) G_abs
        (card_multipartitePart r n_abs) ?_
      intro i j hij x hx
      rw [crossDegree_pullGraph_part e_abs he_abs G j x]
      have hsub : G.crossNeighbors (multipartitePart r n j) (e_abs x).1 \
          (U 1 ∩ multipartitePart r n j) ⊆
          G.crossNeighbors (V_abs ∩ multipartitePart r n j) (e_abs x).1 := fun w hw ↦ by
        rcases Finset.mem_sdiff.mp hw with ⟨hG, hnU1⟩
        rcases (mem_crossNeighbors_iff _ _ _ _).mp hG with ⟨hwj, hGw⟩
        refine (mem_crossNeighbors_iff _ _ _ _).mpr ⟨Finset.mem_inter.mpr ⟨?_, hwj⟩, hGw⟩
        exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun h ↦
          hnU1 (Finset.mem_inter.mpr ⟨(Finset.mem_sdiff.mp h).1, hwj⟩)⟩
      have hcard : G.crossDegree (multipartitePart r n j) (e_abs x).1 - m 1 ≤
          G.crossDegree (V_abs ∩ multipartitePart r n j) (e_abs x).1 := by
        rw [crossDegree_def, crossDegree_def, ← hUcard 1 hℓ1 j]
        exact (Finset.le_card_sdiff _ _).trans (Finset.card_le_card hsub)
      have hx_fst : (e_abs x).1.1 = i := (he_abs x).trans (mem_multipartitePart_iff.mp hx)
      have hGx : (fractionalCliqueDecompThreshold r + η') * (n : ℝ) ≤
          (G.crossDegree (multipartitePart r n j) (e_abs x).1 : ℝ) :=
        hmin'.trans (Nat.cast_le (α := ℝ).mpr (multipartiteMinDegree_le_crossDegree G
          (multipartitePart r n) hij (mem_multipartitePart_iff.mpr hx_fst)))
      have hm1_ub : (m 1 : ℝ) ≤ p * (n : ℝ) := by
        have h := (hm_step 0 (by omega)).2; rwa [hm0] at h
      have hle_m1 : m 1 ≤ G.crossDegree (multipartitePart r n j) (e_abs x).1 := by
        exact_mod_cast (show (m 1 : ℝ) ≤ (G.crossDegree (multipartitePart r n j) (e_abs x).1 : ℝ) by
          have hδ0 : (0 : ℝ) ≤ fractionalCliqueDecompThreshold r := by
            have hrR : (3 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
            have hinv : 1 / ((r : ℝ) + 1) ≤ 1 / 4 :=
              div_le_div_of_nonneg_left zero_le_one (by norm_num) (by linarith only [hrR])
            linarith only [hδ, hinv]
          dsimp only [p] at hm1_ub
          nlinarith only [hm1_ub, hGx, hδ0, hη'0, hn_pos])
      have hcardR : (G.crossDegree (multipartitePart r n j) (e_abs x).1 : ℝ) - (m 1 : ℝ) ≤
          (G.crossDegree (V_abs ∩ multipartitePart r n j) (e_abs x).1 : ℝ) := by
        rw [← Nat.cast_sub hle_m1]; exact_mod_cast hcard
      exact Nat.ceil_le.mpr (by
        dsimp only [p] at hm1_ub
        nlinarith only [hcardR, hGx, hm1_ub, hδ, hnabs_le, hη'0, hn_pos, hpos_coef])
    exact (Nat.le_ceil _).trans (by exact_mod_cast hnat)
  let U_abs : Finset (Fin r × Fin n_abs) := pullSet e_abs (U ℓ)
  have hUabs_card : ∀ k : Fin r, (U_abs ∩ multipartitePart r n_abs k).card ≤ M_max := fun k ↦ by
    rw [pullSet_inter_part e_abs he_abs (U ℓ) k,
      card_pullSet e_abs (Finset.inter_subset_left.trans hUℓ_sub_Vabs), hUcard ℓ (le_refl ℓ) k]
    exact hmℓ_hi
  obtain ⟨A_abs, W_abs, hAabs_le, hWabs_disj, hWabs_card, hAabs_supp, hAabs_dec, hAabs_absorb⟩ :=
    hAbs (by exact_mod_cast (show (N_abs : ℝ) ≤ (n_abs : ℝ) by
      have h2N : (2 * N_abs + 2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_abs
      linarith only [h2N, hnabs_ge])) G_abs hGabs_min U_abs U_abs Finset.Subset.rfl hUabs_card
      (fun k ↦ by
      have hk : ((U_abs ∩ multipartitePart r n_abs k).card : ℝ) ≤ (M_max : ℝ) := by
        exact_mod_cast hUabs_card k
      change ((U_abs ∩ multipartitePart r n_abs k).card : ℝ) + (M_abs : ℝ) ≤
        ((η' / 2) / 2) * (n_abs : ℝ)
      nlinarith only [hk, hn_loss0, hnabs_ge, hη'0])
  let A : SimpleGraph (Fin r × Fin n) := liftGraph e_abs A_abs
  have hA_le : A ≤ G := liftGraph_le e_abs hAabs_le
  have hA_dec : A.HasPureCliqueDecomp r := hasPureCliqueDecomp_liftGraph e_abs hAabs_dec
  have hA_no_U1 : ∀ u ∈ U 1, ∀ v ∈ U 1, ¬ A.Adj u v := by
    intro u hu1 v hv1 ⟨huV, hvV, hAdj⟩
    have hnotW : ∀ z ∈ U 1, ∀ hzV : z ∈ V_abs, e_abs.symm ⟨z, hzV⟩ ∉ W_abs := by
      intro z hz1 hzV hzW
      have hzUℓ : z ∈ U ℓ := by
        by_contra hnot
        exact (Finset.mem_sdiff.mp hzV).2 (Finset.mem_sdiff.mpr ⟨hz1, hnot⟩)
      have hzUabs : e_abs.symm ⟨z, hzV⟩ ∈ U_abs := by
        simp [U_abs, mem_pullSet, hzUℓ]
      exact Finset.disjoint_left.mp hWabs_disj hzW hzUabs
    rcases (hAabs_supp _ _ hAdj).1 with hW | hW
    · exact hnotW u hu1 huV hW
    · exact hnotW v hv1 hvV hW
  have hA_deg_U0 : ∀ v : Fin r × Fin n, ∀ c : Fin r,
      (A.crossDegree (multipartitePart r n c) v : ℝ) ≤ (η' / 100) * (n : ℝ) := fun v c ↦ by
    by_cases hvV : v ∈ V_abs
    · have hsub : A.crossNeighbors (multipartitePart r n c) v ⊆
          A.crossNeighbors (V_abs ∩ multipartitePart r n c) v := fun w hw ↦ by
        rcases (mem_crossNeighbors_iff _ _ _ _).mp hw with ⟨hwc, hAw⟩
        exact (mem_crossNeighbors_iff _ _ _ _).mpr ⟨Finset.mem_inter.mpr ⟨hAw.2.1, hwc⟩, hAw⟩
      have hcard : A.crossDegree (multipartitePart r n c) v ≤
          A_abs.crossDegree (multipartitePart r n_abs c) (e_abs.symm ⟨v, hvV⟩) := by
        have h1 : A.crossDegree (multipartitePart r n c) v ≤
            A.crossDegree (V_abs ∩ multipartitePart r n c) v := by
          rw [crossDegree_def, crossDegree_def]; exact Finset.card_le_card hsub
        rw [crossDegree_liftGraph e_abs A_abs Finset.inter_subset_left hvV,
          ← pullSet_inter_part e_abs he_abs V_abs c, pullSet_self, Finset.univ_inter] at h1
        exact h1
      have h2 : A_abs.crossDegree (multipartitePart r n_abs c) (e_abs.symm ⟨v, hvV⟩) ≤
          M_abs + M_max := by
        rw [crossDegree_def]
        have hsub2 : A_abs.crossNeighbors (multipartitePart r n_abs c) (e_abs.symm ⟨v, hvV⟩) ⊆
            (W_abs ∩ multipartitePart r n_abs c) ∪ (U_abs ∩ multipartitePart r n_abs c) :=
          fun z hz ↦ by
            rcases (mem_crossNeighbors_iff _ _ _ _).mp hz with ⟨hzc, hAz⟩
            rcases Finset.mem_union.mp (hAabs_supp _ _ hAz).2.2 with hzW | hzU
            · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hzW, hzc⟩)
            · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hzU, hzc⟩)
        exact (Finset.card_le_card hsub2).trans ((Finset.card_union_le _ _).trans
          (Nat.add_le_add (hWabs_card c) (hUabs_card c)))
      have hR : (A.crossDegree (multipartitePart r n c) v : ℝ) ≤ (M_abs : ℝ) + (M_max : ℝ) := by
        exact_mod_cast hcard.trans h2
      linarith only [hR, hn_loss0]
    · have hz : A.crossDegree (multipartitePart r n c) v = 0 := by
        rw [crossDegree_def, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
        intro w hw; exact hvV ((mem_crossNeighbors_iff _ _ _ _).mp hw).2.1
      rw [hz, Nat.cast_zero]; positivity
  have hA_deg_U1 : ∀ v : Fin r × Fin n, ∀ c : Fin r,
      (A.crossDegree (U 1 ∩ multipartitePart r n c) v : ℝ) ≤ ε_loss * (m 1 : ℝ) := fun v c ↦ by
    have hsub : A.crossNeighbors (U 1 ∩ multipartitePart r n c) v ⊆
        U ℓ ∩ multipartitePart r n c := fun w hw ↦ by
      rcases (mem_crossNeighbors_iff _ _ _ _).mp hw with ⟨hw1c, hAw⟩
      rcases Finset.mem_inter.mp hw1c with ⟨hw1, hwc⟩
      have hwℓ : w ∈ U ℓ := by
        by_contra hnot
        exact (Finset.mem_sdiff.mp hAw.2.1).2 (Finset.mem_sdiff.mpr ⟨hw1, hnot⟩)
      exact Finset.mem_inter.mpr ⟨hwℓ, hwc⟩
    have hcard : A.crossDegree (U 1 ∩ multipartitePart r n c) v ≤ M_max := by
      rw [crossDegree_def]
      exact (Finset.card_le_card hsub).trans (by rw [hUcard ℓ (le_refl ℓ) c]; exact hmℓ_hi)
    have hR : (A.crossDegree (U 1 ∩ multipartitePart r n c) v : ℝ) ≤ (M_max : ℝ) := by
      exact_mod_cast hcard
    have hm1_lo : (p / 2) * (n : ℝ) ≤ (m 1 : ℝ) := by
      have h := (hm_step 0 (by omega)).1; rwa [hm0] at h
    have hmul := mul_le_mul_of_nonneg_left hm1_lo hεl0.le
    linarith only [hR, hn_Mmax, hmul]
  -- Step 2: Vortex cover-down induction from `j = 0` to `j = ℓ`.
  have hvortex_ind : ∀ j ≤ ℓ,
      ∃ D_cov : SimpleGraph (Fin r × Fin n),
        D_cov ≤ G ∧ Disjoint A D_cov ∧ D_cov.HasPureCliqueDecomp r ∧
        (∀ u v, (G \ (A ⊔ D_cov)).Adj u v → u ∈ U j ∧ v ∈ U j) ∧
        (j + 1 ≤ ℓ → ∀ u ∈ U (j + 1), ∀ v ∈ U (j + 1), ¬ (A ⊔ D_cov).Adj u v) ∧
        (∀ [DecidableRel (A ⊔ D_cov).Adj], ∀ v ∈ U j, ∀ c : Fin r, c ≠ v.1 →
          ((A ⊔ D_cov).crossDegree (U j ∩ multipartitePart r n c) v : ℝ) ≤
            (η' / 100) * (m j : ℝ)) ∧
        (j + 1 ≤ ℓ → ∀ [DecidableRel (A ⊔ D_cov).Adj], ∀ v ∈ U j, ∀ c : Fin r, c ≠ v.1 →
          ((A ⊔ D_cov).crossDegree (U (j + 1) ∩ multipartitePart r n c) v : ℝ) ≤
            ε_loss * (m (j + 1) : ℝ)) := by
    intro j hj
    induction j with
    | zero =>
      refine ⟨⊥, bot_le, disjoint_bot_right, hasPureCliqueDecomp_bot r, ?_, ?_, ?_, ?_⟩
      · intro u v _; simp [hU0]
      · intro _ u hu v hv h
        exact hA_no_U1 u hu v hv (h.elim id False.elim)
      · intro dD v _ c _
        rw [crossDegree_congr_dec (A ⊔ ⊥) dD (Classical.decRel _), hU0, Finset.univ_inter, hm0]
        simpa using hA_deg_U0 v c
      · intro _ dD v _ c _
        rw [crossDegree_congr_dec (A ⊔ ⊥) dD (Classical.decRel _)]
        simpa using hA_deg_U1 v c
    | succ j ih =>
      obtain ⟨D_cov, hDcov_le, hA_disj, hDcov_dec, hGj_supp, hDj_noB, hDj_degU, hDj_degB⟩ :=
        ih (by omega)
      have hj_lt : j < ℓ := by omega
      let D_j : SimpleGraph (Fin r × Fin n) := A ⊔ D_cov
      have hDj_le : D_j ≤ G := sup_le hA_le hDcov_le
      have hDj_dec : D_j.HasPureCliqueDecomp r :=
        hasPureCliqueDecomp_sup_of_disjoint hA_dec hDcov_dec hA_disj
      have hDj_div : D_j.IsCliqueDivisibleMultipartite (multipartitePart r n) :=
        ((hasPureCliqueDecomp_iff_hasCliqueDecomposition).mp hDj_dec).isCliqueDivisibleMultipartite
          (isMultipartiteWith_of_not_adj_fst_eq fun u v heq h ↦ hG_mp u v (hDj_le h) heq)
      let G_j : SimpleGraph (Fin r × Fin n) := G \ D_j
      have hGj_div : G_j.IsCliqueDivisibleMultipartite (multipartitePart r n) :=
        isCliqueDivisibleMultipartite_sdiff hDj_le hdiv hDj_div
      have hGj_sdiff_deg : ∀ (S : Finset (Fin r × Fin n)) (x : Fin r × Fin n),
          (G_j.crossDegree S x : ℝ) = (G.crossDegree S x : ℝ) - (D_j.crossDegree S x : ℝ) :=
        fun S x ↦ by
          rw [crossDegree_sdiff_of_le hDj_le, Nat.cast_sub]
          rw [crossDegree_def, crossDegree_def]
          exact Finset.card_le_card fun w hw ↦
            (mem_crossNeighbors_iff _ _ _ _).mpr
              ⟨((mem_crossNeighbors_iff _ _ _ _).mp hw).1,
               hDj_le ((mem_crossNeighbors_iff _ _ _ _).mp hw).2⟩
      obtain ⟨e_j, he_j⟩ := exists_partEquiv (U j) (hUcard j (by omega))
      let G_sub : SimpleGraph (Fin r × Fin (m j)) := pullGraph e_j G_j
      let B_orig : Finset (Fin r × Fin n) := U (j + 1)
      let C_orig : Finset (Fin r × Fin n) := if j + 2 ≤ ℓ then U (j + 2) else ∅
      let m_C : ℕ := if j + 2 ≤ ℓ then m (j + 2) else 0
      have hB_sub_U : B_orig ⊆ U j := hUsub j hj_lt
      have hC_sub_B : C_orig ⊆ B_orig := by
        dsimp only [C_orig, B_orig]; split_ifs with h2
        · exact hUsub (j + 1) (by omega)
        · exact Finset.empty_subset _
      let B_sub : Finset (Fin r × Fin (m j)) := pullSet e_j B_orig
      let C_sub : Finset (Fin r × Fin (m j)) := pullSet e_j C_orig
      have hCB_sub : C_sub ⊆ B_sub := fun z hz ↦ by
        simp only [C_sub, B_sub, mem_pullSet] at hz ⊢
        exact hC_sub_B hz
      have hBsub_card : ∀ i : Fin r, (B_sub ∩ multipartitePart r (m j) i).card = m (j + 1) :=
        fun i ↦ by
          rw [pullSet_inter_part e_j he_j B_orig i,
            card_pullSet e_j (Finset.inter_subset_left.trans hB_sub_U), hUcard (j + 1) hj i]
      have hCsub_card : ∀ i : Fin r, (C_sub ∩ multipartitePart r (m j) i).card = m_C := fun i ↦ by
        rw [pullSet_inter_part e_j he_j C_orig i,
          card_pullSet e_j (Finset.inter_subset_left.trans (hC_sub_B.trans hB_sub_U))]
        dsimp only [C_orig, m_C]; split_ifs with h2
        · exact hUcard (j + 2) h2 i
        · simp
      have hmC_cond : m_C = 0 ∨ ((p / 2) * (m (j + 1) : ℝ) ≤ (m_C : ℝ) ∧
          (m_C : ℝ) ≤ p * (m (j + 1) : ℝ)) := by
        dsimp only [m_C]; split_ifs with h2
        · exact Or.inr (hm_step (j + 1) (by omega))
        · exact Or.inl rfl
      have hGsub_div : G_sub.IsCliqueDivisibleMultipartite (multipartitePart r (m j)) :=
        isCliqueDivisible_pullGraph e_j he_j hGj_div hGj_supp
      have hGsub_min : (fractionalCliqueDecompThreshold r + (7 / 8 : ℝ) * η') * (m j : ℝ) ≤
          (G_sub.multipartiteMinDegree (multipartitePart r (m j)) : ℝ) := by
        have hnat : Nat.ceil ((fractionalCliqueDecompThreshold r + (7 / 8 : ℝ) * η') * (m j : ℝ)) ≤
            G_sub.multipartiteMinDegree (multipartitePart r (m j)) := by
          refine le_multipartiteMinDegree_of_forall (by omega)
            (by have := hm_ge_Mmin j (by omega); omega) G_sub
            (card_multipartitePart r (m j)) ?_
          intro a b hab x hx
          rw [crossDegree_pullGraph_part e_j he_j G_j b x]
          have hvU : (e_j x).1 ∈ U j := (e_j x).2
          have hv_fst : (e_j x).1.1 = a := (he_j x).trans (mem_multipartitePart_iff.mp hx)
          have hbv : b ≠ (e_j x).1.1 := by rw [hv_fst]; exact hab.symm
          have hv_obs : (e_j x).1 ∈ U (j - 2) := hU_anti (by omega) (by omega) hvU
          have h1 := (abs_le.mp (hU_deg_mul j (by omega) (e_j x).1 hv_obs b)).1
          have h2 := hG_deg_lo (e_j x).1 b hbv
          have h3 : (D_j.crossDegree (U j ∩ multipartitePart r n b) (e_j x).1 : ℝ) ≤
              (η' / 100) * (m j : ℝ) := hDj_degU (e_j x).1 hvU b hbv
          have hmj_pos := hm_pos j (by omega)
          have h2' := mul_le_mul_of_nonneg_right h2 hmj_pos.le
          have hεG_η : ε_G ≤ η' / 800 := by linarith only [hεG_le, hεl_le]
          refine Nat.ceil_le.mpr ?_
          rw [hGj_sdiff_deg]
          nlinarith only [h1, h2', h3, hεG_η, hmj_pos]
        exact (Nat.le_ceil _).trans (by exact_mod_cast hnat)
      have hGsub_Bclean : ∀ x : Fin r × Fin (m j), ∀ b : Fin r, b ≠ x.1 →
          (fractionalCliqueDecompThreshold r + (7 / 8 : ℝ) * η') * ((m (j + 1) - m_C : ℕ) : ℝ) ≤
            (G_sub.crossDegree ((B_sub \ C_sub) ∩ multipartitePart r (m j) b) x : ℝ) := by
        intro x b hbx
        rw [← pullSet_sdiff e_j B_orig C_orig, pullSet_inter_part e_j he_j (B_orig \ C_orig) b,
          crossDegree_pullGraph e_j G_j
            (Finset.inter_subset_left.trans (Finset.sdiff_subset.trans hB_sub_U)) x]
        have hvU : (e_j x).1 ∈ U j := (e_j x).2
        have hbv : b ≠ (e_j x).1.1 := by rw [he_j x]; exact hbx
        have hGlo := hG_deg_lo (e_j x).1 b hbv
        have hD_ub : (D_j.crossDegree ((B_orig \ C_orig) ∩ multipartitePart r n b) (e_j x).1 : ℝ) ≤
            ε_loss * (m (j + 1) : ℝ) := by
          have hle : D_j.crossDegree ((B_orig \ C_orig) ∩ multipartitePart r n b) (e_j x).1 ≤
              D_j.crossDegree (B_orig ∩ multipartitePart r n b) (e_j x).1 := by
            rw [crossDegree_def, crossDegree_def]
            exact Finset.card_le_card fun w hw ↦
              (mem_crossNeighbors_iff _ _ _ _).mpr
                ⟨Finset.inter_subset_inter_right Finset.sdiff_subset
                  ((mem_crossNeighbors_iff _ _ _ _).mp hw).1,
                 ((mem_crossNeighbors_iff _ _ _ _).mp hw).2⟩
          exact (show (D_j.crossDegree ((B_orig \ C_orig) ∩ multipartitePart r n b) (e_j x).1 : ℝ) ≤
            (D_j.crossDegree (B_orig ∩ multipartitePart r n b) (e_j x).1 : ℝ) by
            exact_mod_cast hle).trans (hDj_degB hj (e_j x).1 hvU b hbv)
        have hG_Bclean : (fractionalCliqueDecompThreshold r + η' - ε_G) *
            ((m (j + 1) - m_C : ℕ) : ℝ) ≤
            (G.crossDegree ((B_orig \ C_orig) ∩ multipartitePart r n b) (e_j x).1 : ℝ) := by
          dsimp only [C_orig, m_C]; split_ifs with h2
          · have hsplit : G.crossDegree ((B_orig \ U (j + 2)) ∩ multipartitePart r n b) (e_j x).1 +
                G.crossDegree (U (j + 2) ∩ multipartitePart r n b) (e_j x).1 =
                G.crossDegree (B_orig ∩ multipartitePart r n b) (e_j x).1 := by
              rw [crossDegree_def, crossDegree_def, crossDegree_def,
                ← Finset.card_union_of_disjoint]
              · congr 1; ext w
                simp only [Finset.mem_union, mem_crossNeighbors_iff, Finset.mem_inter,
                  Finset.mem_sdiff]
                constructor
                · rintro (⟨⟨⟨hwB, _⟩, hwb⟩, hG⟩ | ⟨⟨hwC, hwb⟩, hG⟩)
                  · exact ⟨⟨hwB, hwb⟩, hG⟩
                  · exact ⟨⟨hUsub (j + 1) (by omega) hwC, hwb⟩, hG⟩
                · rintro ⟨⟨hwB, hwb⟩, hG⟩
                  by_cases hwC : w ∈ U (j + 2)
                  · exact Or.inr ⟨⟨hwC, hwb⟩, hG⟩
                  · exact Or.inl ⟨⟨⟨hwB, hwC⟩, hwb⟩, hG⟩
              · exact Finset.disjoint_left.mpr fun w h1 h2 ↦
                  (Finset.mem_sdiff.mp (Finset.mem_inter.mp
                    ((mem_crossNeighbors_iff _ _ _ _).mp h1).1).1).2
                  (Finset.mem_inter.mp ((mem_crossNeighbors_iff _ _ _ _).mp h2).1).1
            have h1 := (abs_le.mp (hU_deg_mul (j + 1) hj (e_j x).1
              (hU_anti (by omega) (by omega) hvU) b)).1
            have h2c := (abs_le.mp (hU_deg_mul (j + 2) h2 (e_j x).1
              (by rw [Nat.add_sub_cancel]; exact hvU) b)).2
            have hm_le2 : (m (j + 2) : ℝ) ≤ p * (m (j + 1) : ℝ) := (hm_step (j + 1) (by omega)).2
            have hm1_pos := hm_pos (j + 1) hj
            have hm_nat : m (j + 2) ≤ m (j + 1) := by
              exact_mod_cast (show (m (j + 2) : ℝ) ≤ (m (j + 1) : ℝ) by
                nlinarith only [hm_le2, hp0, hp128, hm1_pos])
            have hcast : ((m (j + 1) - m (j + 2) : ℕ) : ℝ) = (m (j + 1) : ℝ) - (m (j + 2) : ℝ) :=
              Nat.cast_sub hm_nat
            have hspR : (G.crossDegree ((B_orig \ U (j + 2)) ∩ multipartitePart r n b)
                (e_j x).1 : ℝ) +
                (G.crossDegree (U (j + 2) ∩ multipartitePart r n b) (e_j x).1 : ℝ) =
                (G.crossDegree (B_orig ∩ multipartitePart r n b) (e_j x).1 : ℝ) := by
              exact_mod_cast hsplit
            have hm_diff_nn : 0 ≤ (m (j + 1) : ℝ) - (m (j + 2) : ℝ) := by
              nlinarith only [hm_le2, hp0, hp128, hm1_pos]
            have hGlo_mul := mul_le_mul_of_nonneg_right hGlo hm_diff_nn
            have hsum_le : (m (j + 1) : ℝ) + (m (j + 2) : ℝ) ≤
                4 * ((m (j + 1) : ℝ) - (m (j + 2) : ℝ)) := by
              nlinarith only [hm_le2, hp0, hp128, hm1_pos]
            rw [hcast]
            nlinarith only [h1, h2c, hspR, hGlo_mul, hsum_le, hεG0]
          · simp only [Finset.sdiff_empty, Nat.sub_zero]
            have h1 := (abs_le.mp (hU_deg_mul (j + 1) hj (e_j x).1
              (hU_anti (by omega) (by omega) hvU) b)).1
            have hm1_pos := hm_pos (j + 1) hj
            have hGlo_mul := mul_le_mul_of_nonneg_right hGlo hm1_pos.le
            nlinarith only [h1, hGlo_mul, hεG0, hm1_pos]
        have hm_sub_ge : (1 / 2 : ℝ) * (m (j + 1) : ℝ) ≤ ((m (j + 1) - m_C : ℕ) : ℝ) := by
          rcases hmC_cond with hm0' | ⟨_, hmhi'⟩
          · rw [hm0', Nat.sub_zero]; linarith only [hm_pos (j + 1) hj]
          · have hm1_pos := hm_pos (j + 1) hj
            have hm_nat : m_C ≤ m (j + 1) := by
              exact_mod_cast (show (m_C : ℝ) ≤ (m (j + 1) : ℝ) by
                nlinarith only [hmhi', hp0, hp128, hm1_pos])
            rw [Nat.cast_sub hm_nat]; nlinarith only [hmhi', hp0, hp128, hm1_pos]
        rw [hGj_sdiff_deg]
        nlinarith only [hG_Bclean, hD_ub, hm_sub_ge, hεl_le, hεG_le, hεl0, hη'0, hm_pos (j + 1) hj]
      have hGsub_Bbal : ∀ v ∈ B_sub, ∀ a b : Fin r, a ≠ v.1 → b ≠ v.1 →
          |(G_sub.crossDegree (B_sub ∩ multipartitePart r (m j) a) v : ℝ) -
            (G_sub.crossDegree (B_sub ∩ multipartitePart r (m j) b) v : ℝ)| ≤
            2 * ε_G * (m (j + 1) : ℝ) := by
        intro v hvB a b hav hbv
        rw [pullSet_inter_part e_j he_j B_orig a, pullSet_inter_part e_j he_j B_orig b,
          crossDegree_pullGraph e_j G_j (Finset.inter_subset_left.trans hB_sub_U) v,
          crossDegree_pullGraph e_j G_j (Finset.inter_subset_left.trans hB_sub_U) v]
        have hvU1 : (e_j v).1 ∈ U (j + 1) := (Finset.mem_filter.mp hvB).2
        have hGj_eq_G : ∀ c : Fin r,
            G_j.crossDegree (B_orig ∩ multipartitePart r n c) (e_j v).1 =
              G.crossDegree (B_orig ∩ multipartitePart r n c) (e_j v).1 := fun c ↦ by
          rw [crossDegree_def, crossDegree_def]; congr 1; ext w
          simp only [G_j, mem_crossNeighbors_iff, sdiff_adj]
          exact ⟨fun ⟨hw, hG, _⟩ ↦ ⟨hw, hG⟩,
            fun ⟨hw, hG⟩ ↦ ⟨hw, hG, hDj_noB hj (e_j v).1 hvU1 w (Finset.mem_inter.mp hw).1⟩⟩
        rw [hGj_eq_G a, hGj_eq_G b]
        have hv_obs : (e_j v).1 ∈ U (j + 1 - 2) := hU_anti (by omega) hj hvU1
        have ha := hU_deg_mul (j + 1) hj (e_j v).1 hv_obs a
        have hb := hU_deg_mul (j + 1) hj (e_j v).1 hv_obs b
        have hGeq : G.crossDegree (multipartitePart r n a) (e_j v).1 =
            G.crossDegree (multipartitePart r n b) (e_j v).1 :=
          hdiv.2 (e_j v).1.1 a b (by rw [he_j v]; exact hav.symm)
            (by rw [he_j v]; exact hbv.symm) (e_j v).1 (mem_multipartitePart_iff.mpr rfl)
        rw [hGeq] at ha
        have htri := abs_sub_le
          (G.crossDegree (B_orig ∩ multipartitePart r n a) (e_j v).1 : ℝ)
          (((G.crossDegree (multipartitePart r n b) (e_j v).1 : ℝ) / (n : ℝ)) * (m (j + 1) : ℝ))
          (G.crossDegree (B_orig ∩ multipartitePart r n b) (e_j v).1 : ℝ)
        rw [abs_sub_comm (((G.crossDegree (multipartitePart r n b) (e_j v).1 : ℝ) / (n : ℝ)) *
          (m (j + 1) : ℝ))] at htri
        nlinarith only [htri, ha, hb, hεG0, hm_pos (j + 1) hj]
      have hGsub_Abal : ∀ x ∈ Finset.univ \ B_sub, ∀ a b : Fin r, a ≠ x.1 → b ≠ x.1 →
          |(G_sub.crossDegree ((B_sub \ C_sub) ∩ multipartitePart r (m j) a) x : ℝ) -
            (G_sub.crossDegree ((B_sub \ C_sub) ∩ multipartitePart r (m j) b) x : ℝ)| ≤
            2 * ε_loss * (m (j + 1) : ℝ) := by
        intro x _ a b hax hbx
        rw [← pullSet_sdiff e_j B_orig C_orig, pullSet_inter_part e_j he_j (B_orig \ C_orig) a,
          pullSet_inter_part e_j he_j (B_orig \ C_orig) b,
          crossDegree_pullGraph e_j G_j
            (Finset.inter_subset_left.trans (Finset.sdiff_subset.trans hB_sub_U)) x,
          crossDegree_pullGraph e_j G_j
            (Finset.inter_subset_left.trans (Finset.sdiff_subset.trans hB_sub_U)) x,
          hGj_sdiff_deg, hGj_sdiff_deg]
        have hxU : (e_j x).1 ∈ U j := (e_j x).2
        have hGeq : G.crossDegree (multipartitePart r n a) (e_j x).1 =
            G.crossDegree (multipartitePart r n b) (e_j x).1 :=
          hdiv.2 (e_j x).1.1 a b (by rw [he_j x]; exact hax.symm)
            (by rw [he_j x]; exact hbx.symm) (e_j x).1 (mem_multipartitePart_iff.mpr rfl)
        have hD_bound : ∀ c : Fin r, c ≠ x.1 →
            (D_j.crossDegree ((B_orig \ C_orig) ∩ multipartitePart r n c) (e_j x).1 : ℝ) ≤
              ε_loss * (m (j + 1) : ℝ) := fun c hcx ↦ by
          have hle : D_j.crossDegree ((B_orig \ C_orig) ∩ multipartitePart r n c) (e_j x).1 ≤
              D_j.crossDegree (B_orig ∩ multipartitePart r n c) (e_j x).1 := by
            rw [crossDegree_def, crossDegree_def]
            exact Finset.card_le_card fun w hw ↦
              (mem_crossNeighbors_iff _ _ _ _).mpr
                ⟨Finset.inter_subset_inter_right Finset.sdiff_subset
                  ((mem_crossNeighbors_iff _ _ _ _).mp hw).1,
                 ((mem_crossNeighbors_iff _ _ _ _).mp hw).2⟩
          exact (show (D_j.crossDegree ((B_orig \ C_orig) ∩ multipartitePart r n c) (e_j x).1 : ℝ) ≤
            (D_j.crossDegree (B_orig ∩ multipartitePart r n c) (e_j x).1 : ℝ) by
            exact_mod_cast hle).trans (hDj_degB hj (e_j x).1 hxU c (by rw [he_j x]; exact hcx))
        have hG_diff : |(G.crossDegree ((B_orig \ C_orig) ∩ multipartitePart r n a) (e_j x).1 : ℝ) -
            (G.crossDegree ((B_orig \ C_orig) ∩ multipartitePart r n b) (e_j x).1 : ℝ)| ≤
            ε_G * (m (j + 1) : ℝ) := by
          have hB_diff : |(G.crossDegree (B_orig ∩ multipartitePart r n a) (e_j x).1 : ℝ) -
              (G.crossDegree (B_orig ∩ multipartitePart r n b) (e_j x).1 : ℝ)| ≤
              (ε_G / 2) * (m (j + 1) : ℝ) := by
            have ha := hU_deg_mul (j + 1) hj (e_j x).1 (hU_anti (by omega) (by omega) hxU) a
            have hb := hU_deg_mul (j + 1) hj (e_j x).1 (hU_anti (by omega) (by omega) hxU) b
            rw [hGeq] at ha
            have htri := abs_sub_le
              (G.crossDegree (B_orig ∩ multipartitePart r n a) (e_j x).1 : ℝ)
              (((G.crossDegree (multipartitePart r n b) (e_j x).1 : ℝ) / (n : ℝ)) *
                (m (j + 1) : ℝ))
              (G.crossDegree (B_orig ∩ multipartitePart r n b) (e_j x).1 : ℝ)
            rw [abs_sub_comm (((G.crossDegree (multipartitePart r n b) (e_j x).1 : ℝ) / (n : ℝ)) *
              (m (j + 1) : ℝ))] at htri
            linarith only [htri, ha, hb]
          dsimp only [C_orig]; split_ifs with h2
          · have hsplit : ∀ c : Fin r,
                (G.crossDegree ((B_orig \ U (j + 2)) ∩ multipartitePart r n c) (e_j x).1 : ℝ) =
                (G.crossDegree (B_orig ∩ multipartitePart r n c) (e_j x).1 : ℝ) -
                (G.crossDegree (U (j + 2) ∩ multipartitePart r n c) (e_j x).1 : ℝ) := fun c ↦ by
              have hnat : G.crossDegree ((B_orig \ U (j + 2)) ∩ multipartitePart r n c) (e_j x).1 +
                  G.crossDegree (U (j + 2) ∩ multipartitePart r n c) (e_j x).1 =
                  G.crossDegree (B_orig ∩ multipartitePart r n c) (e_j x).1 := by
                rw [crossDegree_def, crossDegree_def, crossDegree_def,
                  ← Finset.card_union_of_disjoint]
                · congr 1; ext w
                  simp only [Finset.mem_union, mem_crossNeighbors_iff, Finset.mem_inter,
                    Finset.mem_sdiff]
                  constructor
                  · rintro (⟨⟨⟨hwB, _⟩, hwc⟩, hG⟩ | ⟨⟨hwC, hwc⟩, hG⟩)
                    · exact ⟨⟨hwB, hwc⟩, hG⟩
                    · exact ⟨⟨hUsub (j + 1) (by omega) hwC, hwc⟩, hG⟩
                  · rintro ⟨⟨hwB, hwc⟩, hG⟩
                    by_cases hwC : w ∈ U (j + 2)
                    · exact Or.inr ⟨⟨hwC, hwc⟩, hG⟩
                    · exact Or.inl ⟨⟨⟨hwB, hwC⟩, hwc⟩, hG⟩
                · exact Finset.disjoint_left.mpr fun w h1 h2 ↦
                    (Finset.mem_sdiff.mp (Finset.mem_inter.mp
                      ((mem_crossNeighbors_iff _ _ _ _).mp h1).1).1).2
                    (Finset.mem_inter.mp ((mem_crossNeighbors_iff _ _ _ _).mp h2).1).1
              have hR : (G.crossDegree ((B_orig \ U (j + 2)) ∩ multipartitePart r n c)
                  (e_j x).1 : ℝ) +
                  (G.crossDegree (U (j + 2) ∩ multipartitePart r n c) (e_j x).1 : ℝ) =
                  (G.crossDegree (B_orig ∩ multipartitePart r n c) (e_j x).1 : ℝ) := by
                exact_mod_cast hnat
              linarith only [hR]
            have ha := hU_deg_mul (j + 2) h2 (e_j x).1 (by rw [Nat.add_sub_cancel]; exact hxU) a
            have hb := hU_deg_mul (j + 2) h2 (e_j x).1 (by rw [Nat.add_sub_cancel]; exact hxU) b
            rw [hGeq] at ha
            have hC_diff : |(G.crossDegree (U (j + 2) ∩ multipartitePart r n a) (e_j x).1 : ℝ) -
                (G.crossDegree (U (j + 2) ∩ multipartitePart r n b) (e_j x).1 : ℝ)| ≤
                (ε_G / 2) * (m (j + 2) : ℝ) := by
              have htri := abs_sub_le
                (G.crossDegree (U (j + 2) ∩ multipartitePart r n a) (e_j x).1 : ℝ)
                (((G.crossDegree (multipartitePart r n b) (e_j x).1 : ℝ) / (n : ℝ)) *
                  (m (j + 2) : ℝ))
                (G.crossDegree (U (j + 2) ∩ multipartitePart r n b) (e_j x).1 : ℝ)
              rw [abs_sub_comm (((G.crossDegree (multipartitePart r n b) (e_j x).1 : ℝ) / (n : ℝ)) *
                (m (j + 2) : ℝ))] at htri
              linarith only [htri, ha, hb]
            have hm2_le : (m (j + 2) : ℝ) ≤ (m (j + 1) : ℝ) := by
              have h := (hm_step (j + 1) (by omega)).2
              nlinarith only [h, hp0, hp128, hm_pos (j + 1) hj]
            rw [hsplit a, hsplit b]
            have hB' := abs_le.mp hB_diff
            have hC' := abs_le.mp hC_diff
            rw [abs_le]; constructor <;>
              nlinarith only [hB'.1, hB'.2, hC'.1, hC'.2, hm2_le, hεG0]
          · simp only [Finset.sdiff_empty]
            nlinarith only [hB_diff, hεG0, hm_pos (j + 1) hj]
        have hDa := hD_bound a hax
        have hDb := hD_bound b hbx
        have hG' := abs_le.mp hG_diff
        have hDa0 : (0 : ℝ) ≤
            (D_j.crossDegree ((B_orig \ C_orig) ∩ multipartitePart r n a) (e_j x).1 : ℝ) :=
          Nat.cast_nonneg _
        have hDb0 : (0 : ℝ) ≤
            (D_j.crossDegree ((B_orig \ C_orig) ∩ multipartitePart r n b) (e_j x).1 : ℝ) :=
          Nat.cast_nonneg _
        rw [abs_le]; constructor <;>
          nlinarith only [hG'.1, hG'.2, hDa, hDb, hDa0, hDb0, hεG_le, hεl0, hm_pos (j + 1) hj]
      obtain ⟨D_sub, hDsub_le, hDsub_dec, hDsub_cov, hDsub_noC, hDsub_degB, hDsub_degC⟩ :=
        hCD (hM_cd.trans (hm_ge_Mmin j (by omega)))
          (hm_step j hj_lt).1 (hm_step j hj_lt).2 hmC_cond B_sub C_sub hCB_sub
          hBsub_card hCsub_card G_sub hGsub_div hGsub_min hGsub_Bclean hGsub_Bbal hGsub_Abal
      let D_step : SimpleGraph (Fin r × Fin n) := liftGraph e_j D_sub
      have hDstep_le_Gj : D_step ≤ G_j := liftGraph_le e_j hDsub_le
      have hDstep_le_G : D_step ≤ G := hDstep_le_Gj.trans sdiff_le
      have hDstep_dec : D_step.HasPureCliqueDecomp r := hasPureCliqueDecomp_liftGraph e_j hDsub_dec
      have hDstep_disj_Dj : Disjoint D_j D_step :=
        disjoint_iff_not_adj.mpr fun _ _ ⟨h1, h2⟩ ↦ (hDstep_le_Gj h2).2 h1
      have hA_disj_next : Disjoint A (D_cov ⊔ D_step) :=
        disjoint_sup_right.mpr ⟨hA_disj, (disjoint_sup_left.mp hDstep_disj_Dj).1⟩
      have hDcov_disj_step : Disjoint D_cov D_step := (disjoint_sup_left.mp hDstep_disj_Dj).2
      have hDnext_eq : A ⊔ (D_cov ⊔ D_step) = D_j ⊔ D_step := by
        dsimp only [D_j]; rw [sup_assoc]
      refine ⟨D_cov ⊔ D_step, sup_le hDcov_le hDstep_le_G, hA_disj_next,
        hasPureCliqueDecomp_sup_of_disjoint hDcov_dec hDstep_dec hDcov_disj_step,
        ?_, ?_, ?_, ?_⟩
      · intro u v ⟨hG, hnot⟩
        have hGj_uv : G_j.Adj u v := ⟨hG, fun h ↦ hnot (hDnext_eq ▸ Or.inl h)⟩
        have ⟨huU, hvU⟩ := hGj_supp u v hGj_uv
        have hsub_rem : (G_sub \ D_sub).Adj (e_j.symm ⟨u, huU⟩) (e_j.symm ⟨v, hvU⟩) :=
          ⟨by simpa [G_sub, pullGraph_adj] using hGj_uv,
           fun hD ↦ hnot (hDnext_eq ▸ Or.inr ⟨huU, hvU, hD⟩)⟩
        have ⟨huB, hvB⟩ := hDsub_cov _ _ hsub_rem
        exact ⟨by simpa [B_sub, mem_pullSet] using huB, by simpa [B_sub, mem_pullSet] using hvB⟩
      · intro hj2 u hu2 v hv2 hD
        rw [hDnext_eq] at hD
        have huB : u ∈ U (j + 1) := hUsub (j + 1) (by omega) hu2
        have hvB : v ∈ U (j + 1) := hUsub (j + 1) (by omega) hv2
        rcases hD with hDj | ⟨huU, hvU, hDsub⟩
        · exact hDj_noB hj u huB v hvB hDj
        · exact hDsub_noC (e_j.symm ⟨u, huU⟩) (by simp [C_sub, mem_pullSet, C_orig, hj2, hu2])
            (e_j.symm ⟨v, hvU⟩) (by simp [C_sub, mem_pullSet, C_orig, hj2, hv2]) hDsub
      · intro _ v hvB c hcv
        have hsum : (A ⊔ (D_cov ⊔ D_step)).crossDegree (U (j + 1) ∩ multipartitePart r n c) v =
            D_j.crossDegree (B_orig ∩ multipartitePart r n c) v +
              D_step.crossDegree (B_orig ∩ multipartitePart r n c) v := by
          have heq : (A ⊔ (D_cov ⊔ D_step)).crossDegree (U (j + 1) ∩ multipartitePart r n c) v =
              (D_j ⊔ D_step).crossDegree (B_orig ∩ multipartitePart r n c) v := by
            rw [crossDegree_def, crossDegree_def]; congr 1; ext w
            simp only [mem_crossNeighbors_iff, hDnext_eq, B_orig]
          rw [heq, crossDegree_sup_of_disjoint hDstep_disj_Dj]
        have hDj_z : D_j.crossDegree (B_orig ∩ multipartitePart r n c) v = 0 := by
          rw [crossDegree_def, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
          intro w hw
          exact hDj_noB hj v hvB w
            (Finset.mem_inter.mp ((mem_crossNeighbors_iff _ _ _ _).mp hw).1).1
            ((mem_crossNeighbors_iff _ _ _ _).mp hw).2
        rw [hsum, hDj_z, zero_add]
        have hvU : v ∈ U j := hB_sub_U hvB
        rw [crossDegree_liftGraph e_j D_sub (Finset.inter_subset_left.trans hB_sub_U) hvU,
          ← pullSet_inter_part e_j he_j B_orig c]
        have hcv' : c ≠ (e_j.symm ⟨v, hvU⟩).1 := by
          have h := he_j (e_j.symm ⟨v, hvU⟩)
          simp only [Equiv.apply_symm_apply] at h; rw [← h]
          exact hcv
        exact hDsub_degB (e_j.symm ⟨v, hvU⟩) (by simp [B_sub, B_orig, mem_pullSet, hvB]) c hcv'
      · intro hj2 _ v hvB c hcv
        have hC_eq : C_orig = U (j + 1 + 1) := by simp [C_orig, hj2]
        have hmC_eq : m_C = m (j + 1 + 1) := by simp [m_C, hj2]
        have hsum : (A ⊔ (D_cov ⊔ D_step)).crossDegree (U (j + 1 + 1) ∩ multipartitePart r n c) v =
            D_j.crossDegree (U (j + 1 + 1) ∩ multipartitePart r n c) v +
              D_step.crossDegree (U (j + 1 + 1) ∩ multipartitePart r n c) v := by
          have heq : (A ⊔ (D_cov ⊔ D_step)).crossDegree
                (U (j + 1 + 1) ∩ multipartitePart r n c) v =
              (D_j ⊔ D_step).crossDegree (U (j + 1 + 1) ∩ multipartitePart r n c) v := by
            rw [crossDegree_def, crossDegree_def]; congr 1; ext w
            simp only [mem_crossNeighbors_iff, hDnext_eq]
          rw [heq, crossDegree_sup_of_disjoint hDstep_disj_Dj]
        have hDj_z : D_j.crossDegree (U (j + 1 + 1) ∩ multipartitePart r n c) v = 0 := by
          rw [crossDegree_def, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
          intro w hw
          exact hDj_noB hj v hvB w
            (hUsub (j + 1) (by omega)
              (Finset.mem_inter.mp ((mem_crossNeighbors_iff _ _ _ _).mp hw).1).1)
            ((mem_crossNeighbors_iff _ _ _ _).mp hw).2
        rw [hsum, hDj_z, zero_add]
        have hvU : v ∈ U j := hB_sub_U hvB
        rw [← hC_eq, crossDegree_liftGraph e_j D_sub
          (Finset.inter_subset_left.trans (hC_sub_B.trans hB_sub_U)) hvU,
          ← pullSet_inter_part e_j he_j C_orig c, ← hmC_eq]
        have hcv' : c ≠ (e_j.symm ⟨v, hvU⟩).1 := by
          have h := he_j (e_j.symm ⟨v, hvU⟩)
          simp only [Equiv.apply_symm_apply] at h; rw [← h]
          exact hcv
        have hCne : C_sub.Nonempty := by
          have i0 : Fin r := ⟨0, by omega⟩
          have hpos : 0 < (C_sub ∩ multipartitePart r (m j) i0).card := by
            rw [hCsub_card i0, hmC_eq]; have := hm_ge_Mmin (j + 1 + 1) hj2; omega
          obtain ⟨z, hz⟩ := Finset.card_pos.mp hpos
          exact ⟨z, (Finset.mem_inter.mp hz).1⟩
        exact hDsub_degC (e_j.symm ⟨v, hvU⟩) (by simp [B_sub, B_orig, mem_pullSet, hvB]) c hcv' hCne
  -- Step 3: Absorb the terminal leftover `G_ℓ` supported inside `U ℓ` into `A`.
  obtain ⟨D_cov, hDcov_le, hA_disj, hDcov_dec, hGℓ_supp, _, _, _⟩ := hvortex_ind ℓ (le_refl ℓ)
  let G_ℓ : SimpleGraph (Fin r × Fin n) := G \ (A ⊔ D_cov)
  have hD_tot_le : A ⊔ D_cov ≤ G := sup_le hA_le hDcov_le
  have hD_tot_dec : (A ⊔ D_cov).HasPureCliqueDecomp r :=
    hasPureCliqueDecomp_sup_of_disjoint hA_dec hDcov_dec hA_disj
  have hD_tot_div : (A ⊔ D_cov).IsCliqueDivisibleMultipartite (multipartitePart r n) :=
    ((hasPureCliqueDecomp_iff_hasCliqueDecomposition).mp hD_tot_dec).isCliqueDivisibleMultipartite
      (isMultipartiteWith_of_not_adj_fst_eq fun u v heq h ↦ hG_mp u v (hD_tot_le h) heq)
  have hGℓ_div : G_ℓ.IsCliqueDivisibleMultipartite (multipartitePart r n) :=
    isCliqueDivisibleMultipartite_sdiff hD_tot_le hdiv hD_tot_div
  let L_abs : SimpleGraph (Fin r × Fin n_abs) := pullGraph e_abs G_ℓ
  have hLabs_le : L_abs ≤ G_abs := fun _ _ h ↦ h.1
  have hLabs_div : L_abs.IsCliqueDivisibleMultipartite (multipartitePart r n_abs) :=
    isCliqueDivisible_pullGraph e_abs he_abs hGℓ_div
      (fun u v h ↦ ⟨hUℓ_sub_Vabs (hGℓ_supp u v h).1, hUℓ_sub_Vabs (hGℓ_supp u v h).2⟩)
  have hLabs_supp : ∀ x y, L_abs.Adj x y → x ∈ U_abs ∧ y ∈ U_abs := fun x y h ↦
    ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hGℓ_supp _ _ h).1⟩,
     Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hGℓ_supp _ _ h).2⟩⟩
  obtain ⟨_, hAL_abs_dec⟩ := hAabs_absorb L_abs hLabs_le hLabs_div hLabs_supp
  have hAL_eq : liftGraph e_abs (A_abs ⊔ L_abs) = A ⊔ G_ℓ := by
    ext u v
    simp only [A, L_abs, liftGraph_adj, pullGraph_adj, sup_adj]
    constructor
    · rintro ⟨hu, hv, hA | hL⟩
      · exact Or.inl ⟨hu, hv, hA⟩
      · exact Or.inr (by simpa using hL)
    · rintro (⟨hu, hv, hA⟩ | hGℓ)
      · exact ⟨hu, hv, Or.inl hA⟩
      · have huV : u ∈ V_abs := hUℓ_sub_Vabs (hGℓ_supp u v hGℓ).1
        have hvV : v ∈ V_abs := hUℓ_sub_Vabs (hGℓ_supp u v hGℓ).2
        exact ⟨huV, hvV, Or.inr (by simpa using hGℓ)⟩
  have hAL_dec : (A ⊔ G_ℓ).HasPureCliqueDecomp r :=
    hAL_eq ▸ hasPureCliqueDecomp_liftGraph e_abs hAL_abs_dec
  have hdisj_final : Disjoint (A ⊔ G_ℓ) D_cov :=
    disjoint_sup_left.mpr ⟨hA_disj,
      disjoint_iff_not_adj.mpr fun _ _ ⟨h1, h2⟩ ↦ h1.2 (Or.inr h2)⟩
  have hG_eq : G = (A ⊔ G_ℓ) ⊔ D_cov := by
    ext u v; simp only [G_ℓ, sup_adj, sdiff_adj]
    exact ⟨fun hG ↦ by
        by_cases hD : D_cov.Adj u v
        · exact Or.inr hD
        · by_cases hA : A.Adj u v
          · exact Or.inl (Or.inl hA)
          · exact Or.inl (Or.inr ⟨hG, fun h ↦ h.elim hA hD⟩),
      fun h ↦ h.elim (fun h' ↦ h'.elim (fun hA ↦ hA_le hA) (fun h1 ↦ h1.1))
        (fun hD ↦ hDcov_le hD)⟩
  rw [hG_eq]
  exact hasPureCliqueDecomp_sup_of_disjoint hAL_dec hDcov_dec hdisj_final

/-- **Full proof of the Barber–Kühn–Lo–Osthus–Taylor Multipartite Clique Decomposition Theorem**
for arbitrary finite vertex types `V : Type u`. -/
theorem barber_kuhn_lo_osthus_taylor_clique_decomp_proof.{u}
    {r : ℕ} (hr : 3 ≤ r) {η : ℝ} (hη : 0 < η) :
    ∃ N₀ : ℕ, ∀ {V : Type u} [Fintype V] [DecidableEq V] {n : ℕ}, N₀ ≤ n →
      ∀ (G : SimpleGraph V) [DecidableRel G.Adj] (P : Fin r → Finset V),
        (∀ i : Fin r, (P i).card = n) →
        G.IsCliqueDivisibleMultipartite P →
        (fractionalCliqueDecompThreshold r + η) * (n : ℝ) ≤ (G.multipartiteMinDegree P : ℝ) →
        G.HasCliqueDecomposition r := by
  classical
  obtain ⟨N₀, hN₀⟩ := exists_clique_decomp_canonical hr hη
  refine ⟨N₀, fun {V} _ _ {n} hn G _ P hcard hdiv hmin ↦ ?_⟩
  obtain ⟨e, he⟩ := hdiv.1.exists_equiv_multipartitePart hcard
  let G' : SimpleGraph (Fin r × Fin n) :=
    { Adj := fun x y ↦ G.Adj (e x) (e y)
      symm := ⟨fun _ _ h ↦ h.symm⟩
      loopless := ⟨fun x h ↦ G.loopless.irrefl (e x) h⟩ }
  let φ : G' ≃g G :=
    { toEquiv := e
      map_rel_iff' := Iff.rfl }
  have hP_eq : (fun i : Fin r ↦ (multipartitePart r n i).map φ.toEquiv.toEmbedding) = P :=
    funext he
  have hdiv' : G'.IsCliqueDivisibleMultipartite (multipartitePart r n) :=
    (φ.isCliqueDivisibleMultipartite_map (multipartitePart r n)).mp (hP_eq.symm ▸ hdiv)
  have hmin' : (fractionalCliqueDecompThreshold r + η) * (n : ℝ) ≤
      (G'.multipartiteMinDegree (multipartitePart r n) : ℝ) := by
    have hdeg := φ.multipartiteMinDegree_map (multipartitePart r n)
    rw [hP_eq] at hdeg
    rwa [← hdeg]
  have hdec' : G'.HasCliqueDecomposition r :=
    hasPureCliqueDecomp_iff_hasCliqueDecomposition.mp (hN₀ hn G' hdiv' hmin')
  exact (φ.hasCliqueDecomposition_iff_of_iso r).mp hdec'

end

end SimpleGraph
