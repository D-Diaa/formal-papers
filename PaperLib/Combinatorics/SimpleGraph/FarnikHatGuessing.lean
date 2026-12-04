module

public import PaperLib.Combinatorics.SimpleGraph.HatGuessing
public import Mathlib.Analysis.SpecialFunctions.Exp

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

/-!
# Farnik's Maximum-Degree Upper Bound for Hat Guessing

This module proves Farnik's Lovász-local-lemma upper bound `HG(G) < e * Δ(G)` for the ordinary
hat guessing number on finite simple graphs with maximum degree `Δ(G) ≥ 1`, together with its
ceiling corollary and boundary sharpness witnesses on edgeless graphs and `K_1`.

## Main declarations

- `SimpleGraph.hatGuessingNumber_lt_exp_mul_maxDegree`:
  For any finite simple graph `G` with `1 ≤ G.maxDegree`, `(G.hatGuessingNumber : ℝ) < e * Δ(G)`.
- `SimpleGraph.hatGuessingNumber_add_one_le_ceil_exp_mul_maxDegree`:
  Integral ceiling corollary `G.hatGuessingNumber + 1 ≤ ⌈e * Δ(G)⌉₊`.
- `SimpleGraph.hatGuessingNumber_top_fin_one`:
  Exact value `(⊤ : SimpleGraph (Fin 1)).hatGuessingNumber = 1`.
- `SimpleGraph.not_hatGuessingNumber_lt_exp_mul_maxDegree_bot`:
  Boundary sharpness showing `1 ≤ G.maxDegree` cannot be omitted on nonempty edgeless graphs.
-/

public section

open scoped Finset

namespace SimpleGraph

section FarnikBound

variable {V : Type*}

private lemma one_lt_exp_one_sub_pow (m : ℕ) (hm : 1 ≤ m) :
    (1 : ℝ) < Real.exp 1 * (1 - 1 / (m + 1 : ℝ)) ^ m := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hm1_pos : (0 : ℝ) < m + 1 := by linarith
  have h1 : 1 - 1 / (m + 1 : ℝ) = (m : ℝ) / (m + 1 : ℝ) := by field_simp; ring
  rw [h1]
  have hbound : 1 + 1 / (m : ℝ) < Real.exp (1 / (m : ℝ)) := by
    linarith [Real.add_one_lt_exp (show (1 / (m : ℝ)) ≠ 0 by positivity)]
  have hpow : (1 + 1 / (m : ℝ)) ^ m < Real.exp 1 := by
    calc (1 + 1 / (m : ℝ)) ^ m < (Real.exp (1 / (m : ℝ))) ^ m :=
          pow_lt_pow_left₀ hbound (by positivity) (Nat.ne_of_gt hm)
      _ = Real.exp ((1 / (m : ℝ)) * m) := by rw [← Real.exp_nat_mul]; ring_nf
      _ = Real.exp 1 := by field_simp
  have hinv : ((m : ℝ) / (m + 1 : ℝ)) ^ m * (1 + 1 / (m : ℝ)) ^ m = 1 := by
    rw [← mul_pow]
    have hprod : ((m : ℝ) / (m + 1 : ℝ)) * (1 + 1 / (m : ℝ)) = 1 := by field_simp
    rw [hprod, one_pow]
  have hpow_pos : (0 : ℝ) < ((m : ℝ) / (m + 1 : ℝ)) ^ m := pow_pos (by positivity) m
  nlinarith

private lemma exists_boundary_mem_of_connected [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hconn : G.Connected)
    {S : Finset V} (hSne : S.Nonempty) (hSsub : S ⊂ Finset.univ) :
    ∃ v ∈ S, #(S ∩ G.neighborFinset v) < G.degree v := by
  obtain ⟨w, hwS⟩ := Finset.exists_of_ssubset hSsub
  obtain ⟨u, huS⟩ := hSne
  obtain ⟨p⟩ := hconn u w
  have hex : ∀ {a b : V}, G.Walk a b → a ∈ S → b ∉ S →
      ∃ x ∈ S, ∃ y ∉ S, G.Adj x y := by
    intro a b q
    induction q with
    | nil => intro ha hb; exact (hb ha).elim
    | @cons x y z hxy r ih =>
      intro hxS hzS
      by_cases hyS : y ∈ S
      · exact ih hyS hzS
      · exact ⟨x, hxS, y, hyS, hxy⟩
  obtain ⟨v, hvS, y, hyS, hvy⟩ := hex p huS hwS.2
  refine ⟨v, hvS, ?_⟩
  rw [← G.card_neighborFinset_eq_degree v]
  refine Finset.card_lt_card ⟨Finset.inter_subset_right, fun hsub ↦ hyS ?_⟩
  exact (Finset.mem_inter.mp (hsub ((mem_neighborFinset G v y).mpr hvy))).1

private lemma farnik_connected_not_isWinning [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hconn : G.Connected)
    {d q : ℕ} (hd2 : 2 ≤ d) (hdeg : ∀ v : V, G.degree v ≤ d)
    (hq_ge : Real.exp 1 * d ≤ (q : ℝ)) (f : G.HatStrategy (Fin q)) :
    ¬ f.IsWinning := by
  classical
  let x : ℝ := 1 / (d : ℝ)
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  have hd_ge2 : (2 : ℝ) ≤ d := by exact_mod_cast hd2
  have hx0 : 0 < x := by positivity
  have hx1 : x < 1 := by
    dsimp [x]
    rw [div_lt_one hd_pos]
    linarith
  have h1x_pos : 0 < 1 - x := by linarith
  have h1x_le_one : 1 - x ≤ 1 := by linarith
  have hexp_gt : (2 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have hq_gt4 : (4 : ℝ) < (q : ℝ) := by nlinarith
  have hq5 : 5 ≤ q := by
    have : 4 < q := by exact_mod_cast hq_gt4
    omega
  have hq_pos : 0 < q := by omega
  have h1_step : 1 - 1 / (d : ℝ) = 1 - 1 / (((d - 1 : ℕ) : ℝ) + 1) := by
    have : ((d - 1 : ℕ) : ℝ) + 1 = (d : ℝ) := by
      have : (d - 1) + 1 = d := by omega
      exact_mod_cast this
    rw [this]
  have hlll_key : (1 : ℝ) < Real.exp 1 * (1 - x) ^ (d - 1) := by
    dsimp [x]
    rw [h1_step]
    exact one_lt_exp_one_sub_pow (d - 1) (by omega)
  have hinvq_le : 1 / (q : ℝ) ≤ x * (1 - x) ^ (d - 1) := by
    have hqx : (1 : ℝ) ≤ (q : ℝ) * x * (1 - x) ^ (d - 1) := by
      have h1 : Real.exp 1 ≤ (q : ℝ) * x := by
        dsimp [x]
        rw [mul_one_div, le_div_iff₀ hd_pos]
        exact hq_ge
      nlinarith [pow_pos h1x_pos (d - 1)]
    rw [div_le_iff₀ (Nat.cast_pos.mpr hq_pos)]
    linarith
  have hinvq_lt_full : 1 / (q : ℝ) < (1 - x) ^ d := by
    have hd_eq : d = (d - 1) + 1 := by omega
    have hpow_eq : (1 - x) ^ d = (1 - x) * (1 - x) ^ (d - 1) := by
      conv_lhs => rw [hd_eq, pow_succ']
    rw [hpow_eq, div_lt_iff₀ (Nat.cast_pos.mpr hq_pos)]
    have h1x_val : 1 - x = ((d - 1 : ℕ) : ℝ) / (d : ℝ) := by
      dsimp [x]
      have : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by
        have : (d - 1) + 1 = d := by omega
        have hcast : (((d - 1) + 1 : ℕ) : ℝ) = (d : ℝ) := by exact_mod_cast this
        push_cast at hcast
        linarith
      rw [this]
      field_simp
    have hd1_ge1 : (1 : ℝ) ≤ ((d - 1 : ℕ) : ℝ) := by
      have : 1 ≤ d - 1 := by omega
      exact_mod_cast this
    have hprod_gt : (1 : ℝ) < ((d - 1 : ℕ) : ℝ) * (Real.exp 1 * (1 - x) ^ (d - 1)) := by
      nlinarith
    have hcalc : ((d - 1 : ℕ) : ℝ) * (Real.exp 1 * (1 - x) ^ (d - 1)) ≤
        ((1 - x) * (1 - x) ^ (d - 1)) * (q : ℝ) := by
      have hqd : Real.exp 1 ≤ (q : ℝ) / (d : ℝ) := (le_div_iff₀ hd_pos).mpr hq_ge
      have hnonneg : 0 ≤ ((d - 1 : ℕ) : ℝ) * (1 - x) ^ (d - 1) :=
        mul_nonneg (Nat.cast_nonneg _) (pow_pos h1x_pos _).le
      calc ((d - 1 : ℕ) : ℝ) * (Real.exp 1 * (1 - x) ^ (d - 1))
          = Real.exp 1 * (((d - 1 : ℕ) : ℝ) * (1 - x) ^ (d - 1)) := by ring
        _ ≤ ((q : ℝ) / (d : ℝ)) * (((d - 1 : ℕ) : ℝ) * (1 - x) ^ (d - 1)) :=
            mul_le_mul_of_nonneg_right hqd hnonneg
        _ = (((d - 1 : ℕ) : ℝ) / (d : ℝ) * (1 - x) ^ (d - 1)) * (q : ℝ) := by ring
        _ = ((1 - x) * (1 - x) ^ (d - 1)) * (q : ℝ) := by rw [← h1x_val]
    linarith
  let countGood : Finset V → ℕ := fun A ↦
    #(Finset.univ.filter fun c : V → Fin q ↦ ∀ u ∈ A, f.guess u (fun w ↦ c w.1) ≠ c u)
  -- Helper: bound `countGood (S.erase v) - countGood S` in terms of `countGood R`
  have hstep_lemma : ∀ (S : Finset V) (v : V), v ∈ S →
      let R := (S.erase v) \ G.neighborFinset v
      (countGood (S.erase v) : ℝ) ≤
        (countGood S : ℝ) + (1 / (q : ℝ)) * (countGood R : ℝ) := by
    intro S v hvS R
    let badV : Finset (V → Fin q) := Finset.univ.filter fun c ↦
      (∀ u ∈ R, f.guess u (fun w ↦ c w.1) ≠ c u) ∧ f.guess v (fun w ↦ c w.1) = c v
    have hdiff_sub : (Finset.univ.filter fun c : V → Fin q ↦
        ∀ u ∈ S.erase v, f.guess u (fun w ↦ c w.1) ≠ c u) \
        (Finset.univ.filter fun c : V → Fin q ↦
          ∀ u ∈ S, f.guess u (fun w ↦ c w.1) ≠ c u) ⊆ badV := by
      intro c hc
      simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and] at hc
      simp only [badV, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨fun u huR ↦ hc.1 u (Finset.sdiff_subset huR), ?_⟩
      by_contra hne
      exact hc.2 fun u huS ↦ by
        by_cases huv : u = v
        · exact huv ▸ hne
        · exact hc.1 u (Finset.mem_erase.mpr ⟨huv, huS⟩)
    have hdiff_card : countGood (S.erase v) ≤ countGood S + #badV := by
      have hsub_le : countGood (S.erase v) - countGood S ≤ #badV := by
        calc countGood (S.erase v) - countGood S
            ≤ #((Finset.univ.filter fun c : V → Fin q ↦
                  ∀ u ∈ S.erase v, f.guess u (fun w ↦ c w.1) ≠ c u) \
                (Finset.univ.filter fun c : V → Fin q ↦
                  ∀ u ∈ S, f.guess u (fun w ↦ c w.1) ≠ c u)) := Finset.le_card_sdiff _ _
          _ ≤ #badV := Finset.card_le_card hdiff_sub
      omega
    have hbadV_bound : q * #badV ≤ countGood R := by
      let proj : (V → Fin q) → ({z : V // z ≠ v} → Fin q) := fun c z ↦ c z.1
      have hR_indep : ∀ (c₁ c₂ : V → Fin q), proj c₁ = proj c₂ →
          ((∀ u ∈ R, f.guess u (fun w ↦ c₁ w.1) ≠ c₁ u) ↔
           (∀ u ∈ R, f.guess u (fun w ↦ c₂ w.1) ≠ c₂ u)) := by
        intro c₁ c₂ hp
        have hagree : ∀ z ≠ v, c₁ z = c₂ z := fun z hz ↦ congrFun hp ⟨z, hz⟩
        suffices h : ∀ (a b : V → Fin q), (∀ z ≠ v, a z = b z) →
            (∀ u ∈ R, f.guess u (fun w ↦ a w.1) ≠ a u) →
            (∀ u ∈ R, f.guess u (fun w ↦ b w.1) ≠ b u) from
          ⟨h c₁ c₂ hagree, h c₂ c₁ fun z hz ↦ (hagree z hz).symm⟩
        intro a b hab ha u huR
        have huv : u ≠ v := (Finset.mem_erase.mp (Finset.mem_sdiff.mp huR).1).1
        have hnot_adj : ¬ G.Adj v u := by
          rw [← mem_neighborFinset]
          exact (Finset.mem_sdiff.mp huR).2
        have hobs : (fun w : G.neighborSet u ↦ a w.1) = (fun w : G.neighborSet u ↦ b w.1) := by
          ext w
          exact congrArg Fin.val (hab w.1 fun hwv ↦ hnot_adj (hwv ▸ w.2.symm))
        rw [← hobs, ← hab u huv]
        exact ha u huR
      have hfib_bad : ∀ g : {z : V // z ≠ v} → Fin q,
          #(badV.filter fun c ↦ proj c = g) ≤ 1 := by
        intro g
        rw [Finset.card_le_one]
        intro c₁ hc₁ c₂ hc₂
        simp only [badV, Finset.mem_filter, Finset.mem_univ, true_and] at hc₁ hc₂
        ext z
        by_cases hzv : z = v
        · subst hzv
          have hobs : (fun w : G.neighborSet z ↦ c₁ w.1) =
              (fun w : G.neighborSet z ↦ c₂ w.1) := by
            ext w
            have hw : w.1 ≠ z := (G.ne_of_adj w.2).symm
            exact congrArg Fin.val (congrFun (hc₁.2.trans hc₂.2.symm) ⟨w.1, hw⟩)
          rw [← hc₁.1.2, ← hc₂.1.2, hobs]
        · exact congrArg Fin.val (congrFun (hc₁.2.trans hc₂.2.symm) ⟨z, hzv⟩)
      have hfib_R : ∀ g : {z : V // z ≠ v} → Fin q,
          (∃ c ∈ badV, proj c = g) →
          #((Finset.univ.filter fun c : V → Fin q ↦
              ∀ u ∈ R, f.guess u (fun w ↦ c w.1) ≠ c u).filter fun c ↦ proj c = g) = q := by
        intro g ⟨c₀, hc₀_bad, hc₀_proj⟩
        simp only [badV, Finset.mem_filter, Finset.mem_univ, true_and] at hc₀_bad
        have hsub_all : ((Finset.univ : Finset (V → Fin q)).filter fun c ↦ proj c = g) =
            ((Finset.univ.filter fun c : V → Fin q ↦
              ∀ u ∈ R, f.guess u (fun w ↦ c w.1) ≠ c u).filter fun c ↦ proj c = g) := by
          ext c
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          refine ⟨fun hcg ↦ ⟨(hR_indep c₀ c (hc₀_proj.trans hcg.symm)).mp hc₀_bad.1, hcg⟩,
            fun h ↦ h.2⟩
        rw [← hsub_all]
        refine Finset.card_eq_of_bijective
          (fun (a : ℕ) (ha : a < q) z ↦ if hz : z = v then (⟨a, ha⟩ : Fin q) else g ⟨z, hz⟩)
          ?_ ?_ ?_
        · intro c hc
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc
          refine ⟨(c v).val, (c v).isLt, ?_⟩
          ext z
          by_cases hzv : z = v
          · subst hzv; simp
          · simp only [hzv, ↓reduceDIte]
            exact congrArg Fin.val (congrFun hc ⟨z, hzv⟩).symm
        · intro a ha
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          ext ⟨z, hzv⟩
          simp [proj, hzv]
        · intro a₁ a₂ ha₁ ha₂ heq
          have h := congrFun heq v
          simp only [↓reduceDIte] at h
          exact congrArg Fin.val h
      let img : Finset ({z : V // z ≠ v} → Fin q) := badV.image proj
      have hbad_sum : #badV = ∑ g ∈ img, #(badV.filter fun c ↦ proj c = g) := by
        rw [← Finset.card_biUnion]
        · congr 1
          ext c
          simp only [img, Finset.mem_biUnion, Finset.mem_image, Finset.mem_filter]
          exact ⟨fun hc ↦ ⟨proj c, ⟨c, hc, rfl⟩, hc, rfl⟩, fun ⟨_, _, hc, _⟩ ↦ hc⟩
        · intro g₁ _ g₂ _ hne
          exact Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ hne (h1.symm.trans h2)
      have hR_ge_sum : ∑ g ∈ img,
          #((Finset.univ.filter fun c : V → Fin q ↦
              ∀ u ∈ R, f.guess u (fun w ↦ c w.1) ≠ c u).filter fun c ↦ proj c = g) ≤
          countGood R := by
        rw [← Finset.card_biUnion]
        · refine Finset.card_le_card fun c hc ↦ ?_
          obtain ⟨g, _, hcg⟩ := Finset.mem_biUnion.mp hc
          exact (Finset.mem_filter.mp hcg).1
        · intro g₁ _ g₂ _ hne
          exact Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ hne (h1.symm.trans h2)
      calc q * #badV = q * ∑ g ∈ img, #(badV.filter fun c ↦ proj c = g) := by rw [hbad_sum]
        _ ≤ q * ∑ _g ∈ img, 1 :=
            Nat.mul_le_mul_left q (Finset.sum_le_sum fun g _ ↦ hfib_bad g)
        _ = ∑ _g ∈ img, q := by simp [Finset.sum_const, smul_eq_mul, mul_comm]
        _ = ∑ g ∈ img, #((Finset.univ.filter fun c : V → Fin q ↦
              ∀ u ∈ R, f.guess u (fun w ↦ c w.1) ≠ c u).filter fun c ↦ proj c = g) := by
            refine Finset.sum_congr rfl fun g hg ↦ ?_
            obtain ⟨c₀, hc₀, hpg⟩ := Finset.mem_image.mp hg
            exact (hfib_R g ⟨c₀, hc₀, hpg⟩).symm
        _ ≤ countGood R := hR_ge_sum
    have hqR : (q : ℝ) * (#badV : ℝ) ≤ (countGood R : ℝ) := by exact_mod_cast hbadV_bound
    have hbadV_real : (#badV : ℝ) ≤ (1 / (q : ℝ)) * (countGood R : ℝ) := by
      rw [one_div, inv_mul_eq_div, le_div_iff₀ (Nat.cast_pos.mpr hq_pos)]
      linarith
    have hdiff_real : (countGood (S.erase v) : ℝ) ≤ (countGood S : ℝ) + (#badV : ℝ) := by
      exact_mod_cast hdiff_card
    linarith
  -- Induction on `k < Fintype.card V` for all proper subsets `S ⊂ Finset.univ`
  have hind : ∀ (k : ℕ), k < Fintype.card V →
      (∀ (S : Finset V), #S = k → ∀ u ∈ S, #(S ∩ G.neighborFinset u) ≤ d - 1 →
        (1 - x) * (countGood (S.erase u) : ℝ) ≤ (countGood S : ℝ)) ∧
      (∀ (S : Finset V), #S = k → 0 < countGood S) := by
    intro k
    induction k using Nat.strongRecOn with
    | ind k ih =>
      intro hk_lt
      have hpart1 : ∀ (S : Finset V), #S = k → ∀ u ∈ S,
          #(S ∩ G.neighborFinset u) ≤ d - 1 →
          (1 - x) * (countGood (S.erase u) : ℝ) ≤ (countGood S : ℝ) := by
        intro S hkS u huS hNu_le
        let N_u := (S.erase u) ∩ G.neighborFinset u
        let R_u := (S.erase u) \ G.neighborFinset u
        have hNR_union : R_u ∪ N_u = S.erase u := Finset.sdiff_union_inter _ _
        have hNR_disj : Disjoint R_u N_u := Finset.disjoint_sdiff_inter _ _
        have hNu_card : #N_u ≤ d - 1 :=
          (Finset.card_le_card (Finset.inter_subset_inter_right (Finset.erase_subset u S))).trans
            hNu_le
        have hchain : ∀ (m : ℕ) (M : Finset V), #M = m → M ⊆ N_u →
            (1 - x) ^ m * (countGood R_u : ℝ) ≤ (countGood (R_u ∪ M) : ℝ) := by
          intro m
          induction m with
          | zero =>
            intro M hM _
            rw [Finset.card_eq_zero.mp hM, Finset.union_empty, pow_zero, one_mul]
          | succ m' ihm =>
            intro M hM hMN
            obtain ⟨w, hwM⟩ := Finset.card_pos.mp (by omega : 0 < #M)
            have hMer : #(M.erase w) = m' := by
              rw [Finset.card_erase_of_mem hwM, hM]; omega
            have hwR : w ∉ R_u := fun hwR' ↦
              Finset.disjoint_left.mp hNR_disj hwR' (hMN hwM)
            have hRM_erase : (R_u ∪ M).erase w = R_u ∪ M.erase w := by
              ext z
              simp only [Finset.mem_erase, Finset.mem_union]
              constructor
              · rintro ⟨hzw, hzR | hzM⟩
                · exact Or.inl hzR
                · exact Or.inr ⟨hzw, hzM⟩
              · rintro (hzR | ⟨hzw, hzM⟩)
                · exact ⟨fun h ↦ hwR (h ▸ hzR), Or.inl hzR⟩
                · exact ⟨hzw, Or.inr hzM⟩
            have hRM_sub : R_u ∪ M ⊆ S.erase u := by
              rw [← hNR_union]
              exact Finset.union_subset_union_right hMN
            have hRM_lt : #(R_u ∪ M) < k := by
              have := Finset.card_le_card hRM_sub
              have := hkS ▸ Finset.card_erase_lt_of_mem huS
              omega
            have hwu_adj : G.Adj w u :=
              ((mem_neighborFinset G u w).mp (Finset.mem_inter.mp (hMN hwM)).2).symm
            have hu_not_RM : u ∉ R_u ∪ M := fun huRM ↦
              Finset.notMem_erase u S (hRM_sub huRM)
            have hNw_le : #((R_u ∪ M) ∩ G.neighborFinset w) ≤ d - 1 := by
              have hsub : insert u ((R_u ∪ M) ∩ G.neighborFinset w) ⊆ G.neighborFinset w := by
                intro z hz
                rcases Finset.mem_insert.mp hz with hzu | hz'
                · rw [hzu]; exact (mem_neighborFinset G w u).mpr hwu_adj
                · exact (Finset.mem_inter.mp hz').2
              have hu_not_in : u ∉ (R_u ∪ M) ∩ G.neighborFinset w := fun hm ↦
                hu_not_RM (Finset.mem_inter.mp hm).1
              have hc := Finset.card_le_card hsub
              rw [Finset.card_insert_of_notMem hu_not_in, G.card_neighborFinset_eq_degree w] at hc
              have := hdeg w
              omega
            have hstep_w :=
              (ih #(R_u ∪ M) hRM_lt (by omega)).1 (R_u ∪ M) rfl w
                (Finset.mem_union_right _ hwM) hNw_le
            rw [hRM_erase] at hstep_w
            calc (1 - x) ^ (m' + 1) * (countGood R_u : ℝ)
                = (1 - x) * ((1 - x) ^ m' * (countGood R_u : ℝ)) := by ring
              _ ≤ (1 - x) * (countGood (R_u ∪ M.erase w) : ℝ) :=
                  mul_le_mul_of_nonneg_left (ihm (M.erase w) hMer
                    ((Finset.erase_subset w M).trans hMN)) h1x_pos.le
              _ ≤ (countGood (R_u ∪ M) : ℝ) := hstep_w
        have hR_to_Ser : (1 - x) ^ (d - 1) * (countGood R_u : ℝ) ≤
            (countGood (S.erase u) : ℝ) := by
          calc (1 - x) ^ (d - 1) * (countGood R_u : ℝ)
              ≤ (1 - x) ^ #N_u * (countGood R_u : ℝ) :=
                mul_le_mul_of_nonneg_right
                  (pow_le_pow_of_le_one h1x_pos.le h1x_le_one hNu_card) (Nat.cast_nonneg _)
            _ ≤ (countGood (R_u ∪ N_u) : ℝ) := hchain #N_u N_u rfl (Finset.Subset.refl N_u)
            _ = (countGood (S.erase u) : ℝ) := by rw [hNR_union]
        have hdiff_u := hstep_lemma S u huS
        dsimp only at hdiff_u
        have hbad_le : (1 / (q : ℝ)) * (countGood R_u : ℝ) ≤ x * (countGood (S.erase u) : ℝ) := by
          calc (1 / (q : ℝ)) * (countGood R_u : ℝ)
              ≤ (x * (1 - x) ^ (d - 1)) * (countGood R_u : ℝ) :=
                mul_le_mul_of_nonneg_right hinvq_le (Nat.cast_nonneg _)
            _ = x * ((1 - x) ^ (d - 1) * (countGood R_u : ℝ)) := by ring
            _ ≤ x * (countGood (S.erase u) : ℝ) :=
                mul_le_mul_of_nonneg_left hR_to_Ser hx0.le
        linarith
      refine ⟨hpart1, ?_⟩
      intro S hkS
      by_cases hS : S = ∅
      · subst hS
        have huniv : countGood ∅ = q ^ Fintype.card V := by simp [countGood]
        change 0 < countGood ∅
        rw [huniv]
        exact Nat.pow_pos hq_pos
      · have hS_ssub : S ⊂ Finset.univ :=
          Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ S, fun h ↦ by
            have := congrArg Finset.card h; rw [hkS, Finset.card_univ] at this; omega⟩
        obtain ⟨v, hvS, hvdeg⟩ := exists_boundary_mem_of_connected hconn
          (Finset.nonempty_iff_ne_empty.mpr hS) hS_ssub
        have hNv_le : #(S ∩ G.neighborFinset v) ≤ d - 1 := by
          have := hdeg v
          omega
        have her_lt : #(S.erase v) < k := hkS ▸ Finset.card_erase_lt_of_mem hvS
        have hpos_er : 0 < (countGood (S.erase v) : ℝ) :=
          Nat.cast_pos.mpr ((ih #(S.erase v) her_lt (by omega)).2 (S.erase v) rfl)
        have hpos_S : 0 < (countGood S : ℝ) :=
          lt_of_lt_of_le (mul_pos h1x_pos hpos_er) (hpart1 S hkS v hvS hNv_le)
        exact Nat.cast_pos.mp hpos_S
  -- Final step on `S = Finset.univ`
  intro hf
  obtain ⟨v⟩ := hconn.nonempty
  let S : Finset V := Finset.univ
  have hvS : v ∈ S := Finset.mem_univ v
  let N := (S.erase v) ∩ G.neighborFinset v
  let R := (S.erase v) \ G.neighborFinset v
  have hNR_union : R ∪ N = S.erase v := Finset.sdiff_union_inter _ _
  have hNR_disj : Disjoint R N := Finset.disjoint_sdiff_inter _ _
  have hN_card : #N ≤ d := by
    calc #N ≤ #(G.neighborFinset v) := Finset.card_le_card Finset.inter_subset_right
      _ = G.degree v := G.card_neighborFinset_eq_degree v
      _ ≤ d := hdeg v
  have hchain : ∀ (m : ℕ) (M : Finset V), #M = m → M ⊆ N →
      (1 - x) ^ m * (countGood R : ℝ) ≤ (countGood (R ∪ M) : ℝ) := by
    intro m
    induction m with
    | zero =>
      intro M hM _
      rw [Finset.card_eq_zero.mp hM, Finset.union_empty, pow_zero, one_mul]
    | succ m' ihm =>
      intro M hM hMN
      obtain ⟨w, hwM⟩ := Finset.card_pos.mp (by omega : 0 < #M)
      have hMer : #(M.erase w) = m' := by
        rw [Finset.card_erase_of_mem hwM, hM]; omega
      have hwR : w ∉ R := fun hwR' ↦
        Finset.disjoint_left.mp hNR_disj hwR' (hMN hwM)
      have hRM_erase : (R ∪ M).erase w = R ∪ M.erase w := by
        ext z
        simp only [Finset.mem_erase, Finset.mem_union]
        constructor
        · rintro ⟨hzw, hzR | hzM⟩
          · exact Or.inl hzR
          · exact Or.inr ⟨hzw, hzM⟩
        · rintro (hzR | ⟨hzw, hzM⟩)
          · exact ⟨fun h ↦ hwR (h ▸ hzR), Or.inl hzR⟩
          · exact ⟨hzw, Or.inr hzM⟩
      have hRM_sub : R ∪ M ⊆ S.erase v := by
        rw [← hNR_union]
        exact Finset.union_subset_union_right hMN
      have hRM_lt : #(R ∪ M) < Fintype.card V := by
        have := Finset.card_le_card hRM_sub
        have := Finset.card_erase_lt_of_mem hvS
        rw [Finset.card_univ] at this
        omega
      have hwv_adj : G.Adj w v :=
        ((mem_neighborFinset G v w).mp (Finset.mem_inter.mp (hMN hwM)).2).symm
      have hv_not_RM : v ∉ R ∪ M := fun hvRM ↦
        Finset.notMem_erase v S (hRM_sub hvRM)
      have hNw_le : #((R ∪ M) ∩ G.neighborFinset w) ≤ d - 1 := by
        have hsub : insert v ((R ∪ M) ∩ G.neighborFinset w) ⊆ G.neighborFinset w := by
          intro z hz
          rcases Finset.mem_insert.mp hz with hzv | hz'
          · rw [hzv]; exact (mem_neighborFinset G w v).mpr hwv_adj
          · exact (Finset.mem_inter.mp hz').2
        have hv_not_in : v ∉ (R ∪ M) ∩ G.neighborFinset w := fun hm ↦
          hv_not_RM (Finset.mem_inter.mp hm).1
        have hc := Finset.card_le_card hsub
        rw [Finset.card_insert_of_notMem hv_not_in, G.card_neighborFinset_eq_degree w] at hc
        have := hdeg w
        omega
      have hstep_w :=
        (hind #(R ∪ M) hRM_lt).1 (R ∪ M) rfl w (Finset.mem_union_right _ hwM) hNw_le
      rw [hRM_erase] at hstep_w
      calc (1 - x) ^ (m' + 1) * (countGood R : ℝ)
          = (1 - x) * ((1 - x) ^ m' * (countGood R : ℝ)) := by ring
        _ ≤ (1 - x) * (countGood (R ∪ M.erase w) : ℝ) :=
            mul_le_mul_of_nonneg_left (ihm (M.erase w) hMer
              ((Finset.erase_subset w M).trans hMN)) h1x_pos.le
        _ ≤ (countGood (R ∪ M) : ℝ) := hstep_w
  have hR_to_Ser : (1 - x) ^ d * (countGood R : ℝ) ≤ (countGood (S.erase v) : ℝ) := by
    calc (1 - x) ^ d * (countGood R : ℝ)
        ≤ (1 - x) ^ #N * (countGood R : ℝ) :=
          mul_le_mul_of_nonneg_right
            (pow_le_pow_of_le_one h1x_pos.le h1x_le_one hN_card) (Nat.cast_nonneg _)
      _ ≤ (countGood (R ∪ N) : ℝ) := hchain #N N rfl (Finset.Subset.refl N)
      _ = (countGood (S.erase v) : ℝ) := by rw [hNR_union]
  have hR_lt : #R < Fintype.card V := by
    have h1 : #R ≤ #(S.erase v) := Finset.card_le_card Finset.sdiff_subset
    have h2 : #(S.erase v) < Fintype.card V := by
      simpa [S] using Finset.card_erase_lt_of_mem hvS
    omega
  have hR_pos : 0 < (countGood R : ℝ) :=
    Nat.cast_pos.mpr ((hind #R hR_lt).2 R rfl)
  have hdiff_v := hstep_lemma S v hvS
  dsimp only at hdiff_v
  have hstrict : (1 / (q : ℝ)) * (countGood R : ℝ) < (countGood (S.erase v) : ℝ) := by
    calc (1 / (q : ℝ)) * (countGood R : ℝ)
        < (1 - x) ^ d * (countGood R : ℝ) := mul_lt_mul_of_pos_right hinvq_lt_full hR_pos
      _ ≤ (countGood (S.erase v) : ℝ) := hR_to_Ser
  have huniv_pos : 0 < (countGood S : ℝ) := by linarith
  obtain ⟨c, hc⟩ := Finset.card_pos.mp (Nat.cast_pos.mp huniv_pos)
  have hc_good := (Finset.mem_filter.mp hc).2
  obtain ⟨u, hu⟩ := hf c
  rw [HatStrategy.eval_def] at hu
  exact hc_good u (Finset.mem_univ u) hu

/-- **Farnik's Theorem (2015)**: For any finite simple graph `G` with maximum degree
`Δ(G) ≥ 1`, the ordinary hat guessing number satisfies `HG(G) < e * Δ(G)`. -/
theorem hatGuessingNumber_lt_exp_mul_maxDegree [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hΔ : 1 ≤ G.maxDegree) :
    (G.hatGuessingNumber : ℝ) < Real.exp 1 * G.maxDegree := by
  classical
  by_contra hle
  push Not at hle
  have hΔ_pos : (0 : ℝ) < G.maxDegree := Nat.cast_pos.mpr hΔ
  have hΔ_ge1 : (1 : ℝ) ≤ G.maxDegree := by exact_mod_cast hΔ
  have hexp_gt : (2 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have hgt2_real : (2 : ℝ) < (G.hatGuessingNumber : ℝ) := by nlinarith
  have hgt2 : 2 < G.hatGuessingNumber := by exact_mod_cast hgt2_real
  have hq3 : 3 ≤ G.hatGuessingNumber := Nat.succ_le_of_lt hgt2
  have hV : Nonempty V := by
    by_contra hV0
    rw [not_nonempty_iff] at hV0
    simp at hq3
  obtain ⟨_, f, hf⟩ := hasWinningStrategy_iff_pos_le.mpr
    ⟨by omega, le_rfl (a := G.hatGuessingNumber)⟩
  by_cases hΔ1 : G.maxDegree = 1
  · -- When `Δ(G) = 1`, every connected component has at most 2 vertices, so `HG(G) ≤ 2`
    have hcomp_le2 : ∀ C : G.ConnectedComponent, Fintype.card C.supp ≤ 2 := by
      intro C
      by_contra hgt
      push Not at hgt
      obtain ⟨v₀_val, hv₀⟩ := C.nonempty_supp
      let v₀ : C.supp := ⟨v₀_val, hv₀⟩
      let H := G.induce C.supp
      have hHconn : H.Connected := C.connected_toSimpleGraph
      have hHdeg : ∀ x : C.supp, H.degree x ≤ 1 := fun x ↦ by
        calc H.degree x ≤ G.degree x.1 := by
              refine Finset.card_le_card_of_injOn Subtype.val
                (fun u hu ↦ Finset.mem_coe.mpr
                  ((mem_neighborFinset G x.1 u.1).mpr ((mem_neighborFinset H x u).mp hu)))
                (fun _ _ _ _ h ↦ Subtype.ext h)
          _ ≤ G.maxDegree := G.degree_le_maxDegree x.1
          _ = 1 := hΔ1
      have hex_ne : ∃ y : C.supp, y ≠ v₀ ∧ ¬ H.Adj v₀ y := by
        by_contra hall
        push Not at hall
        have hsub : Finset.univ.erase v₀ ⊆ H.neighborFinset v₀ := fun z hz ↦
          (mem_neighborFinset H v₀ z).mpr (hall z (Finset.mem_erase.mp hz).1)
        have hc := Finset.card_le_card hsub
        rw [Finset.card_erase_of_mem (Finset.mem_univ v₀), Finset.card_univ,
          H.card_neighborFinset_eq_degree v₀] at hc
        have := hHdeg v₀
        omega
      obtain ⟨y, hyv₀, hnadj⟩ := hex_ne
      obtain ⟨p, hp⟩ := hHconn.exists_isPath v₀ y
      cases p with
      | nil => exact hyv₀ rfl
      | @cons _ w _ hv₀w q =>
        cases q with
        | nil => exact hnadj hv₀w
        | @cons _ z _ hwz q' =>
          have hne_zv₀ : z ≠ v₀ := fun h ↦ by
            have hnd := (List.nodup_cons.mp hp.support_nodup).1
            rw [← h] at hnd
            exact hnd (List.mem_cons_of_mem w (Walk.start_mem_support q'))
          have hsub : ({v₀, z} : Finset C.supp) ⊆ H.neighborFinset w := by
            intro u hu
            rcases Finset.mem_insert.mp hu with hzv | hu'
            · rw [hzv]; exact (mem_neighborFinset H w v₀).mpr hv₀w.symm
            · rw [Finset.mem_singleton.mp hu']
              exact (mem_neighborFinset H w z).mpr hwz
          have hc := Finset.card_le_card hsub
          rw [Finset.card_pair hne_zv₀.symm, H.card_neighborFinset_eq_degree w] at hc
          have := hHdeg w
          omega
    -- Construct a coloring on which `f` fails by picking a bad coloring on each component
    have hcomp_bad : ∀ C : G.ConnectedComponent,
        ∃ cC : C.supp → Fin G.hatGuessingNumber,
          ∀ v : C.supp, f.guess v.1 (fun u ↦
            if hu : G.connectedComponentMk u.1 = C then cC ⟨u.1, hu⟩
            else ⟨0, by omega⟩) ≠ cC v := by
      intro C
      let fC : (G.induce C.supp).HatStrategy (Fin G.hatGuessingNumber) :=
        ⟨fun v obs ↦ f.guess v.1 fun u ↦ obs ⟨⟨u.1, (C.mem_supp_congr_adj u.2).mp v.2⟩, u.2⟩⟩
      have hnotC : ¬ fC.IsWinning := fun hC ↦ by
        have hle2 := (hasWinningStrategy_iff_pos_le.mp ⟨by omega, fC, hC⟩).2.trans
          (hatGuessingNumber_le_card (G.induce C.supp))
        have := hcomp_le2 C
        omega
      simp only [HatStrategy.isWinning_iff, HatStrategy.eval_def] at hnotC
      push Not at hnotC
      obtain ⟨cC, hcC⟩ := hnotC
      refine ⟨cC, fun v hv ↦ hcC v ?_⟩
      dsimp only [fC]
      have harg : (fun u : G.neighborSet v.1 ↦
          if hu : G.connectedComponentMk u.1 = C then cC ⟨u.1, hu⟩ else ⟨0, by omega⟩) =
          (fun u ↦ cC ⟨u.1, (C.mem_supp_congr_adj u.2).mp v.2⟩) := by
        funext u
        have huC : G.connectedComponentMk u.1 = C := (C.mem_supp_congr_adj u.2).mp v.2
        simp [huC]
      rw [← harg]
      exact hv
    choose cComp hcComp using hcomp_bad
    have hcomp_congr : ∀ {C₁ C₂ : G.ConnectedComponent} (hC : C₁ = C₂) (x : C₁.supp),
        cComp C₁ x = cComp C₂ ⟨x.1, hC ▸ x.2⟩ := by
      rintro C _ rfl x; rfl
    let cAll : V → Fin G.hatGuessingNumber := fun v ↦
      cComp (G.connectedComponentMk v) ⟨v, rfl⟩
    obtain ⟨v, hv⟩ := hf cAll
    rw [HatStrategy.eval_def] at hv
    refine hcComp (G.connectedComponentMk v) ⟨v, rfl⟩ ?_
    have harg : (fun u : G.neighborSet v ↦
        if hu : G.connectedComponentMk u.1 = G.connectedComponentMk v then
          cComp (G.connectedComponentMk v) ⟨u.1, hu⟩
        else ⟨0, by omega⟩) = (fun u : G.neighborSet v ↦ cAll u.1) := by
      funext u
      have huC : G.connectedComponentMk u.1 = G.connectedComponentMk v :=
        ConnectedComponent.sound u.2.symm.reachable
      simp only [huC, ↓reduceDIte]
      exact hcomp_congr huC.symm ⟨u.1, huC⟩
    rw [harg]
    exact hv
  · -- When `Δ(G) ≥ 2`, apply `farnik_connected_not_isWinning` to each connected component
    have hd2 : 2 ≤ G.maxDegree := by omega
    have hcomp_bad : ∀ C : G.ConnectedComponent,
        ∃ cC : C.supp → Fin G.hatGuessingNumber,
          ∀ v : C.supp, f.guess v.1 (fun u ↦
            if hu : G.connectedComponentMk u.1 = C then cC ⟨u.1, hu⟩
            else ⟨0, by omega⟩) ≠ cC v := by
      intro C
      let fC : (G.induce C.supp).HatStrategy (Fin G.hatGuessingNumber) :=
        ⟨fun v obs ↦ f.guess v.1 fun u ↦ obs ⟨⟨u.1, (C.mem_supp_congr_adj u.2).mp v.2⟩, u.2⟩⟩
      have hCdeg : ∀ x : C.supp, (G.induce C.supp).degree x ≤ G.maxDegree := fun x ↦ by
        calc (G.induce C.supp).degree x ≤ G.degree x.1 := by
              refine Finset.card_le_card_of_injOn Subtype.val
                (fun u hu ↦ Finset.mem_coe.mpr
                  ((mem_neighborFinset G x.1 u.1).mpr
                    ((mem_neighborFinset (G.induce C.supp) x u).mp hu)))
                (fun _ _ _ _ h ↦ Subtype.ext h)
          _ ≤ G.maxDegree := G.degree_le_maxDegree x.1
      have hconnC : (G.induce C.supp).Connected := C.connected_toSimpleGraph
      have hnotC := farnik_connected_not_isWinning (G := G.induce C.supp) hconnC hd2 hCdeg hle fC
      simp only [HatStrategy.isWinning_iff, HatStrategy.eval_def] at hnotC
      push Not at hnotC
      obtain ⟨cC, hcC⟩ := hnotC
      refine ⟨cC, fun v hv ↦ hcC v ?_⟩
      dsimp only [fC]
      have harg : (fun u : G.neighborSet v.1 ↦
          if hu : G.connectedComponentMk u.1 = C then cC ⟨u.1, hu⟩ else ⟨0, by omega⟩) =
          (fun u ↦ cC ⟨u.1, (C.mem_supp_congr_adj u.2).mp v.2⟩) := by
        funext u
        have huC : G.connectedComponentMk u.1 = C := (C.mem_supp_congr_adj u.2).mp v.2
        simp [huC]
      rw [← harg]
      exact hv
    choose cComp hcComp using hcomp_bad
    have hcomp_congr : ∀ {C₁ C₂ : G.ConnectedComponent} (hC : C₁ = C₂) (x : C₁.supp),
        cComp C₁ x = cComp C₂ ⟨x.1, hC ▸ x.2⟩ := by
      rintro C _ rfl x; rfl
    let cAll : V → Fin G.hatGuessingNumber := fun v ↦
      cComp (G.connectedComponentMk v) ⟨v, rfl⟩
    obtain ⟨v, hv⟩ := hf cAll
    rw [HatStrategy.eval_def] at hv
    refine hcComp (G.connectedComponentMk v) ⟨v, rfl⟩ ?_
    have harg : (fun u : G.neighborSet v ↦
        if hu : G.connectedComponentMk u.1 = G.connectedComponentMk v then
          cComp (G.connectedComponentMk v) ⟨u.1, hu⟩
        else ⟨0, by omega⟩) = (fun u : G.neighborSet v ↦ cAll u.1) := by
      funext u
      have huC : G.connectedComponentMk u.1 = G.connectedComponentMk v :=
        ConnectedComponent.sound u.2.symm.reachable
      simp only [huC, ↓reduceDIte]
      exact hcomp_congr huC.symm ⟨u.1, huC⟩
    rw [harg]
    exact hv

/-- Integral ceiling corollary of Farnik's theorem: `HG(G) + 1 ≤ ⌈e * Δ(G)⌉₊` for
`Δ(G) ≥ 1`. -/
theorem hatGuessingNumber_add_one_le_ceil_exp_mul_maxDegree [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hΔ : 1 ≤ G.maxDegree) :
    G.hatGuessingNumber + 1 ≤ ⌈Real.exp 1 * G.maxDegree⌉₊ := by
  have hlt := hatGuessingNumber_lt_exp_mul_maxDegree G hΔ
  have hceil : G.hatGuessingNumber < ⌈Real.exp 1 * G.maxDegree⌉₊ := by
    by_contra h
    push Not at h
    have := Nat.ceil_le.mp h
    linarith
  omega

/-- Small complete graph witness: `HG(K_1) = 1`. -/
@[simp]
theorem hatGuessingNumber_top_fin_one :
    (⊤ : SimpleGraph (Fin 1)).hatGuessingNumber = 1 :=
  le_antisymm ((hatGuessingNumber_le_card _).trans_eq (Fintype.card_fin 1))
    (hatGuessingNumber_pos _)

/-- Sharpness of the `1 ≤ G.maxDegree` hypothesis in Farnik's theorem: on any nonempty finite
edgeless graph `⊥`, `Δ(⊥) = 0` while `HG(⊥) = 1`, so `HG(⊥) < e * Δ(⊥)` fails. -/
theorem not_hatGuessingNumber_lt_exp_mul_maxDegree_bot
    [Fintype V] [Nonempty V] [DecidableRel (⊥ : SimpleGraph V).Adj] :
    ¬ (((⊥ : SimpleGraph V).hatGuessingNumber : ℝ) <
        Real.exp 1 * (⊥ : SimpleGraph V).maxDegree) := by
  have hdeg : (⊥ : SimpleGraph V).maxDegree = 0 :=
    Nat.eq_zero_of_le_zero ((⊥ : SimpleGraph V).maxDegree_le_of_forall_degree_le 0 fun v ↦ by
      simp [degree])
  rw [hatGuessingNumber_bot, hdeg]
  simp

end FarnikBound

end SimpleGraph
