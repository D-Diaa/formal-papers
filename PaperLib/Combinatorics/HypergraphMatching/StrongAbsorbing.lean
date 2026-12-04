/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.HypergraphMatching.AbsorberCounting

/-!
# Hàn–Person–Schacht Strong Absorbing Lemma

This module completes the proof of the Hàn–Person–Schacht Strong Absorbing Lemma by combining the
`k × k` link-switch absorber counting bound from `AbsorberCounting` with deterministic
exponential-potential minimization (`(9 / 10) ^ c(S)`) and greedy chunk-by-chunk absorption.

## Main declarations

* `TauCeti.UniformHypergraph.exists_strong_absorbing_matching`: strong absorbing matching lemma for
  `k`-uniform hypergraphs with minimum `d`-degree at least `(1 / 2 + 2 γ) \binom{n - d}{k - d}`.
-/

public section

open Finset PaperLib.UniformHypergraph

namespace TauCeti.UniformHypergraph

section StrongAbsorbing

private lemma sum_potNext_le {k : ℕ} [NeZero k] {V : Type*} [Fintype V] [DecidableEq V]
    (hk : 2 ≤ k) {γ : ℝ} (hγ : 0 < γ) (hγ4 : γ ≤ 1 / 4) {H : UniformHypergraph k V}
    (hdeg1 : (1 / 2 + 2 * γ) * ((Fintype.card V - 1).choose (k - 1) : ℝ) ≤ (H.minDDegree 1 : ℝ))
    (hn_big1 : 8 * (k : ℝ) ^ 3 / γ ≤ (Fintype.card V : ℝ))
    {U_s : Finset V} (hU_s_le : (#U_s : ℝ) ≤ γ ^ k * (Fintype.card V : ℝ))
    (wS : Finset V → ℝ) (hwS : ∀ S, 0 ≤ wS S) :
    let p_k : ℝ := (3 ^ k / 2 : ℝ) * γ ^ k
    let P_sets := (univ : Finset V).powersetCard k
    let Valid := univ.filter fun a : Fin k → Fin k → V ↦
      Disjoint (absVerts a) U_s ∧ IsAbsGrid H a
    ∑ a ∈ Valid, (∑ S ∈ P_sets, wS S * (if AbsorbsSet H a S then (9 / 10 : ℝ) else 1)) ≤
      (#Valid : ℝ) * ((1 - p_k / 10) * ∑ S ∈ P_sets, wS S) := by
  intro p_k P_sets Valid
  let n := Fintype.card V
  have hp_k_pos : 0 < p_k := by dsimp only [p_k]; positivity
  have hValid_le : (#Valid : ℝ) ≤ (n : ℝ) ^ (k * k) := by
    have hle := card_le_univ Valid
    have hcard_u : Fintype.card (Fin k → Fin k → V) = n ^ (k * k) := by
      rw [Fintype.card_fun, Fintype.card_fun, Fintype.card_fin, ← pow_mul, Nat.mul_comm]
    rw [hcard_u] at hle; exact_mod_cast hle
  rw [sum_comm]
  have hterm : ∀ S ∈ P_sets,
      ∑ a ∈ Valid, wS S * (if AbsorbsSet H a S then (9 / 10 : ℝ) else 1) ≤
        (#Valid : ℝ) * ((1 - p_k / 10) * wS S) := fun S hSP ↦ by
    rw [← mul_sum]
    have hsplit : ∑ a ∈ Valid, (if AbsorbsSet H a S then (9 / 10 : ℝ) else 1) =
        (#Valid : ℝ) - (1 / 10 : ℝ) * (#(Valid.filter fun a ↦ AbsorbsSet H a S) : ℝ) := by
      have h1 : ∀ a ∈ Valid, (if AbsorbsSet H a S then (9 / 10 : ℝ) else 1) =
          1 - (if AbsorbsSet H a S then (1 / 10 : ℝ) else 0) := fun _ _ ↦ by
        split_ifs <;> norm_num
      rw [sum_congr rfl h1, sum_sub_distrib, sum_const, nsmul_eq_mul, mul_one,
        ← sum_filter, sum_const, nsmul_eq_mul]; ring
    rw [hsplit]
    have hfilt_eq : Valid.filter (fun a ↦ AbsorbsSet H a S) =
        univ.filter fun a ↦ Disjoint (absVerts a) U_s ∧ AbsorbsSet H a S := by
      ext a; simp only [Valid, mem_filter, mem_univ, true_and]
      exact ⟨fun ⟨⟨hd, _⟩, hab⟩ ↦ ⟨hd, hab⟩, fun ⟨hd, hab⟩ ↦ ⟨⟨hd, hab.isAbsGrid⟩, hab⟩⟩
    have hcnt : p_k * (#Valid : ℝ) ≤ (#(Valid.filter fun a ↦ AbsorbsSet H a S) : ℝ) := by
      rw [hfilt_eq]
      exact (mul_le_mul_of_nonneg_left hValid_le hp_k_pos.le).trans
        (card_absorbers_for_set_ge hk hγ hγ4 hdeg1 hn_big1 (mem_powersetCard.mp hSP).2 hU_s_le)
    have hw0 := hwS S
    nlinarith
  calc ∑ S ∈ P_sets, ∑ a ∈ Valid, wS S * (if AbsorbsSet H a S then (9 / 10 : ℝ) else 1)
      ≤ ∑ S ∈ P_sets, (#Valid : ℝ) * ((1 - p_k / 10) * wS S) := sum_le_sum hterm
    _ = (#Valid : ℝ) * ((1 - p_k / 10) * ∑ S ∈ P_sets, wS S) := by rw [← mul_sum, ← mul_sum]

private lemma exists_absorber_family {k : ℕ} [NeZero k] {V : Type*} [Fintype V] [DecidableEq V]
    (hk : 2 ≤ k) {γ : ℝ} (hγ : 0 < γ) (hγ4 : γ ≤ 1 / 4)
    {H : UniformHypergraph k V} (hkn : k ≤ Fintype.card V)
    (hdeg1 : (1 / 2 + 2 * γ) * ((Fintype.card V - 1).choose (k - 1) : ℝ) ≤ (H.minDDegree 1 : ℝ))
    (hn_big1 : 8 * (k : ℝ) ^ 3 / γ ≤ (Fintype.card V : ℝ))
    {t_steps : ℕ}
    (ht_le : (t_steps : ℝ) * (k : ℝ) ^ 2 ≤ (4 / 5 : ℝ) * γ ^ k * (Fintype.card V : ℝ))
    (s : ℕ) (hs : s ≤ t_steps) :
    let p_k : ℝ := (3 ^ k / 2 : ℝ) * γ ^ k
    let P_sets := (univ : Finset V).powersetCard k
    ∃ A : Fin s → (Fin k → Fin k → V),
      (∀ j : Fin s, IsAbsGrid H (A j)) ∧
      (Pairwise fun j₁ j₂ : Fin s ↦ Disjoint (absVerts (A j₁)) (absVerts (A j₂))) ∧
      ∑ S ∈ P_sets, (9 / 10 : ℝ) ^
          #(univ.filter fun j : Fin s ↦ AbsorbsSet H (A j) S) ≤
        (#P_sets : ℝ) * (1 - p_k / 10) ^ s := by
  intro p_k P_sets
  have hp_k_pos : 0 < p_k := by dsimp only [p_k]; positivity
  let n := Fintype.card V
  revert hs
  induction s with
  | zero =>
    intro _; refine ⟨Fin.elim0, fun j ↦ j.elim0, fun j ↦ j.elim0, ?_⟩
    simp [sum_const]
  | succ s ih =>
    intro hs
    rcases ih (Nat.le_of_succ_le hs) with ⟨A₀, hgrid₀, hpw₀, hpot₀⟩
    let U_s : Finset V := univ.biUnion fun j : Fin s ↦ absVerts (A₀ j)
    have hU_s_le : (#U_s : ℝ) ≤ γ ^ k * (n : ℝ) := by
      have hc : #U_s ≤ s * (k * k) :=
        card_biUnion_le.trans ((sum_le_sum (g := fun _ : Fin s ↦ k * k) fun j _ ↦ by
          rw [absVerts_def]
          exact card_image_le.trans
            (by rw [card_univ, Fintype.card_prod, Fintype.card_fin])).trans
          (by rw [sum_const, card_fin, smul_eq_mul]))
      have hcr : (#U_s : ℝ) ≤ (s : ℝ) * (k : ℝ) ^ 2 := by
        have hkk : ((s * (k * k) : ℕ) : ℝ) = (s : ℝ) * (k : ℝ) ^ 2 := by push_cast; ring
        exact (Nat.cast_le.mpr hc).trans_eq hkk
      have hs_le : (s : ℝ) ≤ (t_steps : ℝ) := by exact_mod_cast (Nat.le_of_succ_le hs)
      have hst : (s : ℝ) * (k : ℝ) ^ 2 ≤ (t_steps : ℝ) * (k : ℝ) ^ 2 :=
        mul_le_mul_of_nonneg_right hs_le (by positivity)
      linarith
    let Valid := univ.filter fun a : Fin k → Fin k → V ↦
      Disjoint (absVerts a) U_s ∧ IsAbsGrid H a
    have hP_ne : P_sets.Nonempty :=
      powersetCard_nonempty.mpr (by simpa [n] using hkn)
    rcases hP_ne with ⟨S₀, hS₀P⟩
    have hValid_pos : 0 < #Valid := by
      have hge := card_absorbers_for_set_ge hk hγ hγ4 hdeg1 hn_big1
        (mem_powersetCard.mp hS₀P).2 hU_s_le
      have hsub : (univ.filter fun a : Fin k → Fin k → V ↦
          Disjoint (absVerts a) U_s ∧ AbsorbsSet H a S₀) ⊆ Valid :=
        fun a ha ↦ mem_filter.mpr ⟨mem_univ a, (mem_filter.mp ha).2.1,
          (mem_filter.mp ha).2.2.isAbsGrid⟩
      have hp_pos : (0 : ℝ) < (3 ^ k / 2 : ℝ) * γ ^ k * (n : ℝ) ^ (k * k) := by
        have hn_pos : (0 : ℝ) < (n : ℝ) := by
          linarith [hn_big1, (by positivity : 0 < 8 * (k : ℝ) ^ 3 / γ)]
        positivity
      have h1 : (0 : ℝ) < (#Valid : ℝ) :=
        hp_pos.trans_le (hge.trans (by exact_mod_cast card_le_card hsub))
      exact_mod_cast h1
    let wS (S : Finset V) : ℝ :=
      (9 / 10 : ℝ) ^ #(univ.filter fun j : Fin s ↦ AbsorbsSet H (A₀ j) S)
    let potNext (a : Fin k → Fin k → V) : ℝ :=
      ∑ S ∈ P_sets, wS S * (if AbsorbsSet H a S then (9 / 10 : ℝ) else 1)
    rcases Valid.exists_min_image potNext (Finset.card_pos.mp hValid_pos) with
      ⟨a_min, ha_minV, hmin_pot⟩
    have hsum_valid : ∑ a ∈ Valid, potNext a ≤
        (#Valid : ℝ) * ((1 - p_k / 10) * ∑ S ∈ P_sets, wS S) :=
      sum_potNext_le hk hγ hγ4 hdeg1 hn_big1 hU_s_le wS (fun _ ↦ by dsimp only [wS]; positivity)
    have hmin_le : potNext a_min ≤ (1 - p_k / 10) * ∑ S ∈ P_sets, wS S := by
      have h1 : (#Valid : ℝ) * potNext a_min ≤ ∑ a ∈ Valid, potNext a := by
        have := sum_le_sum fun a ha ↦ hmin_pot a ha
        rwa [sum_const, nsmul_eq_mul] at this
      have hV_rpos : (0 : ℝ) < (#Valid : ℝ) := by exact_mod_cast hValid_pos
      exact le_of_mul_le_mul_left (h1.trans hsum_valid) hV_rpos
    -- Form `A' := Fin.snoc A₀ a_min`:
    let A' : Fin (s + 1) → (Fin k → Fin k → V) :=
      Fin.snoc (α := fun _ ↦ Fin k → Fin k → V) A₀ a_min
    rcases (mem_filter.mp ha_minV).2 with ⟨ha_disj, ha_grid⟩
    refine ⟨A', ?_, ?_, ?_⟩
    · intro j; refine Fin.lastCases ?_ (fun j₀ ↦ ?_) j
      · simpa [A'] using ha_grid
      · simpa [A'] using hgrid₀ j₀
    · intro j₁ j₂ hne
      refine Fin.lastCases (fun hne' ↦ ?_) (fun s₁ hne' ↦ ?_) j₁ hne
      · refine Fin.lastCases (fun h ↦ (h rfl).elim) (fun s₂ _ ↦ ?_) j₂ hne'
        simpa [A'] using disjoint_of_subset_right
          (subset_biUnion_of_mem (fun j : Fin s ↦ absVerts (A₀ j)) (mem_univ s₂)) ha_disj
      · refine Fin.lastCases (fun _ ↦ ?_) (fun s₂ hne'' ↦ ?_) j₂ hne'
        · simpa [A'] using (disjoint_of_subset_right
            (subset_biUnion_of_mem (fun j : Fin s ↦ absVerts (A₀ j)) (mem_univ s₁))
              ha_disj).symm
        · simpa [A'] using hpw₀ (fun h ↦ hne'' (congrArg Fin.castSucc h))
    · have hpot_eq : (∑ S ∈ P_sets, (9 / 10 : ℝ) ^
          #(univ.filter fun j : Fin (s + 1) ↦ AbsorbsSet H (A' j) S)) = potNext a_min := by
        refine sum_congr rfl fun S _ ↦ ?_
        have hcnt_eq : #(univ.filter fun j : Fin (s + 1) ↦ AbsorbsSet H (A' j) S) =
            #(univ.filter fun j : Fin s ↦ AbsorbsSet H (A₀ j) S) +
              if AbsorbsSet H a_min S then 1 else 0 := by
          have huniv_eq : (univ : Finset (Fin (s + 1))) =
              univ.map Fin.castSuccEmb ∪ {Fin.last s} := by
            ext j; refine Fin.lastCases (by simp) (fun i ↦ by simp) j
          rw [huniv_eq, filter_union]
          have hd_u : Disjoint ((univ.map Fin.castSuccEmb).filter fun j ↦ AbsorbsSet H (A' j) S)
              (({Fin.last s} : Finset (Fin (s + 1))).filter fun j ↦ AbsorbsSet H (A' j) S) :=
            Disjoint.mono (filter_subset _ _) (filter_subset _ _)
              (disjoint_singleton_right.mpr (by simp))
          rw [card_union_of_disjoint hd_u]
          congr 1
          · rw [filter_map, card_map]
            congr 1; ext j₀; simp [A', Function.comp_def]
          · rw [filter_singleton]
            by_cases hlast : AbsorbsSet H a_min S
            · have hlast' : AbsorbsSet H (A' (Fin.last s)) S := by simpa [A'] using hlast
              simp [hlast, hlast']
            · have hlast' : ¬ AbsorbsSet H (A' (Fin.last s)) S := by simpa [A'] using hlast
              simp [hlast, hlast']
        rw [hcnt_eq]; dsimp only [wS]
        split_ifs <;> [rw [pow_add, pow_one]; rw [add_zero, mul_one]]
      have h1p_nn : 0 ≤ 1 - p_k / 10 := by
        have : p_k ≤ (3 ^ k / 2 : ℝ) * (1 / 4 : ℝ) ^ k :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hγ.le hγ4 k) (by positivity)
        have h34 : (3 / 4 : ℝ) ^ k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
        have hp_le1 : p_k ≤ 1 / 2 := by
          calc p_k ≤ (3 ^ k / 2 : ℝ) * (1 / 4 : ℝ) ^ k := this
            _ = (1 / 2 : ℝ) * ((3 : ℝ) ^ k * (1 / 4 : ℝ) ^ k) := by ring
            _ = (1 / 2 : ℝ) * (3 / 4 : ℝ) ^ k := by rw [← mul_pow]; norm_num
            _ ≤ 1 / 2 := by linarith
        linarith
      rw [hpot_eq, pow_succ']
      exact (hmin_le.trans (mul_le_mul_of_nonneg_left hpot₀ h1p_nn)).trans_eq (mul_left_comm _ _ _)

private lemma absorber_family_exceeds_cap {k : ℕ} [NeZero k] {V : Type*} [Fintype V] [DecidableEq V]
    (hk : 2 ≤ k) {γ : ℝ} (hγ : 0 < γ) (hγ4 : γ ≤ 1 / 4)
    {H : UniformHypergraph k V}
    (hn_big1 : 8 * (k : ℝ) ^ 3 / γ ≤ (Fintype.card V : ℝ))
    {δ_gap : ℝ} (hgap_def : δ_gap = ((27 * (3 : ℝ) ^ k - 80 * (k : ℝ)) / (720 * (k : ℝ) ^ 2)) *
      γ ^ (2 * k)) (hgap_pos : 0 < δ_gap)
    (hn_big3 : 8 * ((k : ℝ) + 2) ^ 2 / δ_gap ^ 2 < (Fintype.card V : ℝ))
    {t_steps : ℕ}
    (ht_ge : (3 / 4 : ℝ) * γ ^ k * (Fintype.card V : ℝ) / ((k : ℝ) ^ 2) ≤ (t_steps : ℝ))
    {A : Fin t_steps → (Fin k → Fin k → V)}
    (hA_pot : ∑ S ∈ (univ : Finset V).powersetCard k, (9 / 10 : ℝ) ^
        #(univ.filter fun j : Fin t_steps ↦ AbsorbsSet H (A j) S) ≤
      (#((univ : Finset V).powersetCard k) : ℝ) * (1 - ((3 ^ k / 2 : ℝ) * γ ^ k) / 10) ^ t_steps)
    {S : Finset V} (hSP : S ∈ (univ : Finset V).powersetCard k) :
    Nat.floor (γ ^ (2 * k) * (Fintype.card V : ℝ) / (k : ℝ)) + 1 ≤
      #(univ.filter fun j : Fin t_steps ↦ AbsorbsSet H (A j) S) := by
  let n := Fintype.card V
  let p_k : ℝ := (3 ^ k / 2 : ℝ) * γ ^ k
  let P_sets := (univ : Finset V).powersetCard k
  let r_cap : ℕ := Nat.floor (γ ^ (2 * k) * (n : ℝ) / (k : ℝ))
  by_contra! hlt
  have hk_r : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hle_rcap : #(univ.filter fun j : Fin t_steps ↦ AbsorbsSet H (A j) S) ≤ r_cap :=
    Nat.lt_succ_iff.mp hlt
  have hterm_ge : (9 / 10 : ℝ) ^ r_cap ≤
      (9 / 10 : ℝ) ^ #(univ.filter fun j : Fin t_steps ↦ AbsorbsSet H (A j) S) :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) hle_rcap
  have hsingle : (9 / 10 : ℝ) ^ r_cap ≤
      ∑ T ∈ P_sets, (9 / 10 : ℝ) ^ #(univ.filter fun j : Fin t_steps ↦ AbsorbsSet H (A j) T) :=
    hterm_ge.trans (single_le_sum
      (f := fun T ↦ (9 / 10 : ℝ) ^ #(univ.filter fun j : Fin t_steps ↦ AbsorbsSet H (A j) T))
      (fun _ _ ↦ by positivity) hSP)
  -- Upper bound `(#P_sets) * (1 - p_k / 10) ^ t_steps < (9 / 10) ^ r_cap`:
  have h910_ge : Real.exp (-(r_cap : ℝ) / 9) ≤ (9 / 10 : ℝ) ^ r_cap := by
    have h1 : (10 / 9 : ℝ) ≤ Real.exp (1 / 9) := by
      linarith [Real.add_one_le_exp (1 / 9 : ℝ)]
    have h2 : Real.exp (-1 / 9) ≤ 9 / 10 := by
      rw [show (-1 / 9 : ℝ) = -(1 / 9 : ℝ) by ring, Real.exp_neg]
      exact (inv_le_comm₀ (Real.exp_pos _) (by norm_num)).mpr (by simpa using h1)
    calc Real.exp (-(r_cap : ℝ) / 9)
        = (Real.exp (-1 / 9)) ^ r_cap := by
            rw [← Real.exp_nat_mul]; congr 1; ring
      _ ≤ (9 / 10 : ℝ) ^ r_cap := pow_le_pow_left₀ (Real.exp_nonneg _) h2 r_cap
  have h1p_exp : (1 - p_k / 10) ^ t_steps ≤ Real.exp (-(t_steps : ℝ) * (p_k / 10)) := by
    have h1p_nn : 0 ≤ 1 - p_k / 10 := by
      have : p_k ≤ (1 / 2 : ℝ) * (3 / 4 : ℝ) ^ k := by
        calc p_k ≤ (3 ^ k / 2 : ℝ) * (1 / 4 : ℝ) ^ k :=
              mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hγ.le hγ4 k) (by positivity)
          _ = (1 / 2 : ℝ) * ((3 : ℝ) ^ k * (1 / 4 : ℝ) ^ k) := by ring
          _ = (1 / 2 : ℝ) * (3 / 4 : ℝ) ^ k := by rw [← mul_pow]; norm_num
      have h34 : (3 / 4 : ℝ) ^ k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      linarith
    calc (1 - p_k / 10) ^ t_steps
        ≤ (Real.exp (-p_k / 10)) ^ t_steps :=
          pow_le_pow_left₀ h1p_nn (by linarith [Real.add_one_le_exp (-p_k / 10)]) t_steps
      _ = Real.exp (-(t_steps : ℝ) * (p_k / 10)) := by
          rw [← Real.exp_nat_mul]; congr 1; ring
  have hP_le_exp : (#P_sets : ℝ) ≤ Real.exp ((k : ℝ) * Real.log (n : ℝ)) := by
    have hc : #P_sets ≤ n ^ k := by
      rw [card_powersetCard, card_univ]
      exact Nat.choose_le_pow _ _
    have hn_pos : (0 : ℝ) < (n : ℝ) := by
      linarith [hn_big1, (by positivity : 0 < 8 * (k : ℝ) ^ 3 / γ)]
    calc (#P_sets : ℝ) ≤ ((n ^ k : ℕ) : ℝ) := by exact_mod_cast hc
      _ = (n : ℝ) ^ k := Nat.cast_pow n k
      _ = (Real.exp (Real.log (n : ℝ))) ^ k := by rw [Real.exp_log hn_pos]
      _ = Real.exp ((k : ℝ) * Real.log (n : ℝ)) := (Real.exp_nat_mul _ k).symm
  -- Compare exponents via `log n ≤ 2 * sqrt n` (`log x ≤ x - 1` applied to `sqrt n`):
  have hn_pos : (0 : ℝ) < (n : ℝ) := by
    linarith [hn_big1, (by positivity : 0 < 8 * (k : ℝ) ^ 3 / γ)]
  have hlog_le : (k : ℝ) * Real.log (n : ℝ) < δ_gap * (n : ℝ) := by
    have hsq_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
    have hln_sq : Real.log (n : ℝ) ≤ 2 * Real.sqrt (n : ℝ) := by
      have h1 := Real.log_le_sub_one_of_pos hsq_pos
      have h2 : Real.log (n : ℝ) = 2 * Real.log (Real.sqrt (n : ℝ)) := by
        conv_lhs => rw [← Real.sq_sqrt hn_pos.le]
        rw [Real.log_pow]; norm_num
      linarith
    have hsq_lt : 2 * (k : ℝ) * Real.sqrt (n : ℝ) < δ_gap * (n : ℝ) := by
      have h1 : 8 * ((k : ℝ) + 2) ^ 2 < (n : ℝ) * δ_gap ^ 2 :=
        (div_lt_iff₀ (by positivity)).mp hn_big3
      have h2 : 4 * (k : ℝ) ^ 2 * (n : ℝ) < (δ_gap * (n : ℝ)) ^ 2 := by nlinarith
      have h3 := Real.sqrt_lt_sqrt (by positivity) h2
      rwa [Real.sqrt_sq (by positivity),
        show 4 * (k : ℝ) ^ 2 * (n : ℝ) = (2 * (k : ℝ) * Real.sqrt (n : ℝ)) ^ 2 by
          rw [mul_pow, Real.sq_sqrt hn_pos.le]; ring,
        Real.sqrt_sq (by positivity)] at h3
    nlinarith
  have hrcap_le : (r_cap : ℝ) ≤ γ ^ (2 * k) * (n : ℝ) / (k : ℝ) :=
    Nat.floor_le (by positivity)
  have htpk_ge : ((3 * (3 : ℝ) ^ k) / (80 * (k : ℝ) ^ 2)) * γ ^ (2 * k) * (n : ℝ) ≤
      (t_steps : ℝ) * (p_k / 10) := by
    have hm := mul_le_mul_of_nonneg_right ht_ge (by positivity : 0 ≤ p_k / 10)
    calc ((3 * (3 : ℝ) ^ k) / (80 * (k : ℝ) ^ 2)) * γ ^ (2 * k) * (n : ℝ)
        = ((3 / 4 : ℝ) * γ ^ k * (n : ℝ) / ((k : ℝ) ^ 2)) * (p_k / 10) := by
            dsimp only [p_k]; rw [pow_mul']; ring
      _ ≤ (t_steps : ℝ) * (p_k / 10) := hm
  have hexp_strict : (k : ℝ) * Real.log (n : ℝ) - (t_steps : ℝ) * (p_k / 10) <
      -(r_cap : ℝ) / 9 := by
    have hident : ((3 * (3 : ℝ) ^ k) / (80 * (k : ℝ) ^ 2)) * γ ^ (2 * k) * (n : ℝ) -
        (γ ^ (2 * k) * (n : ℝ) / (k : ℝ)) / 9 = δ_gap * (n : ℝ) := by
      rw [hgap_def]; field_simp; ring
    linarith
  have hprod_lt : (#P_sets : ℝ) * (1 - p_k / 10) ^ t_steps < (9 / 10 : ℝ) ^ r_cap := by
    calc (#P_sets : ℝ) * (1 - p_k / 10) ^ t_steps
        ≤ Real.exp ((k : ℝ) * Real.log (n : ℝ)) * Real.exp (-(t_steps : ℝ) * (p_k / 10)) :=
          mul_le_mul hP_le_exp h1p_exp (pow_nonneg (by
            have : p_k ≤ 1 / 2 := by
              have h34 : (3 / 4 : ℝ) ^ k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
              calc p_k ≤ (3 ^ k / 2 : ℝ) * (1 / 4 : ℝ) ^ k :=
                    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hγ.le hγ4 k) (by positivity)
                _ = (1 / 2 : ℝ) * ((3 : ℝ) ^ k * (1 / 4 : ℝ) ^ k) := by ring
                _ = (1 / 2 : ℝ) * (3 / 4 : ℝ) ^ k := by rw [← mul_pow]; norm_num
                _ ≤ 1 / 2 := by linarith
            linarith) _) (Real.exp_nonneg _)
      _ = Real.exp ((k : ℝ) * Real.log (n : ℝ) - (t_steps : ℝ) * (p_k / 10)) := by
          rw [← Real.exp_add]; ring_nf
      _ < Real.exp (-(r_cap : ℝ) / 9) := Real.exp_lt_exp.mpr hexp_strict
      _ ≤ (9 / 10 : ℝ) ^ r_cap := h910_ge
  linarith [hsingle, hA_pot]

private lemma exists_absorbed_chunks {k t_steps r_cap : ℕ} [NeZero k] {V : Type*}
    [Fintype V] [DecidableEq V] {H : UniformHypergraph k V}
    {A : Fin t_steps → (Fin k → Fin k → V)}
    (hA_pw : Pairwise fun j₁ j₂ : Fin t_steps ↦ Disjoint (absVerts (A j₁)) (absVerts (A j₂)))
    (hall_abs : ∀ S ∈ (univ : Finset V).powersetCard k,
      r_cap + 1 ≤ #(univ.filter fun j : Fin t_steps ↦ AbsorbsSet H (A j) S))
    {M_abs : Finset (Finset V)}
    (hMabs_verts : matchingVerts M_abs = univ.biUnion fun j : Fin t_steps ↦ absVerts (A j))
    (m : ℕ) (W' : Finset V) (hW'card : #W' = k * m) (hm_rc : m ≤ r_cap)
    (hW'disj : Disjoint W' (matchingVerts M_abs)) :
    ∃ (U_used : Finset (Fin t_steps)) (M_used : Finset (Finset V)),
      #U_used = m ∧ H.IsMatching M_used ∧
      matchingVerts M_used = (U_used.biUnion fun j ↦ absVerts (A j)) ∪ W' := by
  let P_sets := (univ : Finset V).powersetCard k
  revert W' hm_rc
  induction m with
  | zero =>
    intro W' hW'0 _ _
    simp only [Nat.mul_zero, card_eq_zero] at hW'0; subst hW'0
    exact ⟨∅, ∅, card_empty, H.isMatching_empty, by simp [matchingVerts_empty]⟩
  | succ m ih =>
    intro W' hW'card hm_rc hW'disj
    rcases exists_subset_card_eq
        (show k ≤ #W' by rw [hW'card]; exact Nat.le_mul_of_pos_right k (Nat.succ_pos m)) with
      ⟨S₀, hS₀W, hS₀k⟩
    let W'' := W' \ S₀
    have hW''card : #W'' = k * m := by
      rw [card_sdiff_of_subset hS₀W, hW'card, hS₀k, Nat.mul_succ, Nat.add_sub_cancel]
    rcases ih W'' hW''card (by omega) (disjoint_of_subset_left sdiff_subset hW'disj) with
      ⟨U₀, M₀, hU₀_card, hM₀_match, hM₀_verts⟩
    -- Since `#U₀ = m ≤ r_cap < #(absorbers for S₀)`, pick `j_new ∉ U₀`:
    have hS₀P : S₀ ∈ P_sets := mem_powersetCard.mpr ⟨subset_univ _, hS₀k⟩
    have hlt_abs : #U₀ < #(univ.filter fun j : Fin t_steps ↦ AbsorbsSet H (A j) S₀) := by
      have := hall_abs S₀ hS₀P; omega
    rcases exists_mem_notMem_of_card_lt_card hlt_abs with ⟨j_new, hj_abs, hj_not⟩
    rcases exists_absMatch (mem_filter.mp hj_abs).2 with ⟨M_new, hMnew_m, hMnew_v⟩
    have hdisj_verts : Disjoint (matchingVerts M₀) (matchingVerts M_new) := by
      rw [hM₀_verts, hMnew_v, disjoint_union_left, disjoint_union_right, disjoint_union_right]
      refine ⟨⟨disjoint_left.mpr fun v hv1 hv2 ↦ by
          rcases mem_biUnion.mp hv1 with ⟨j, hj, hvj⟩
          exact disjoint_left.mp (hA_pw (fun hEq : j = j_new ↦ hj_not (hEq ▸ hj))) hvj hv2, ?_⟩,
        ⟨?_, ?_⟩⟩
      · refine (Disjoint.mono hS₀W ?_ hW'disj).symm
        rw [hMabs_verts]
        exact fun v hv ↦ by
          rcases mem_biUnion.mp hv with ⟨j, _, hvj⟩
          exact mem_biUnion.mpr ⟨j, mem_univ j, hvj⟩
      · refine Disjoint.mono (sdiff_subset : W'' ⊆ W') ?_ hW'disj
        rw [hMabs_verts]
        exact subset_biUnion_of_mem (fun i : Fin t_steps ↦ absVerts (A i)) (mem_univ _)
      · exact sdiff_disjoint
    have hM₀_d := (H.isMatching_def _).mp hM₀_match
    have hMnew_d := (H.isMatching_def _).mp hMnew_m
    refine ⟨insert j_new U₀, M₀ ∪ M_new, by rw [card_insert_of_notMem hj_not, hU₀_card],
      (H.isMatching_def _).mpr
        ⟨fun e he ↦ by rcases mem_union.mp he with h1 | h2
                       · exact hM₀_d.1 h1
                       · exact hMnew_d.1 h2,
         fun e₁ he₁ e₂ he₂ hne ↦ ?_⟩, ?_⟩
    · rcases mem_union.mp (mem_coe.mp he₁) with h1 | h1 <;>
        rcases mem_union.mp (mem_coe.mp he₂) with h2 | h2
      · exact hM₀_d.2 h1 h2 hne
      · change Disjoint e₁ e₂
        exact Disjoint.mono
          (fun v hv ↦ mem_matchingVerts_iff.mpr ⟨e₁, h1, hv⟩)
          (fun v hv ↦ mem_matchingVerts_iff.mpr ⟨e₂, h2, hv⟩) hdisj_verts
      · change Disjoint e₁ e₂
        exact (Disjoint.mono
          (fun v hv ↦ mem_matchingVerts_iff.mpr ⟨e₂, h2, hv⟩)
          (fun v hv ↦ mem_matchingVerts_iff.mpr ⟨e₁, h1, hv⟩) hdisj_verts).symm
      · exact hMnew_d.2 h1 h2 hne
    · have hm_union : matchingVerts (M₀ ∪ M_new) =
          matchingVerts M₀ ∪ matchingVerts M_new := by
        ext v; simp only [mem_matchingVerts_iff, mem_union]
        exact ⟨by rintro ⟨e, h1 | h2, hv⟩
                  · exact Or.inl ⟨e, h1, hv⟩
                  · exact Or.inr ⟨e, h2, hv⟩,
          by rintro (⟨e, h1, hv⟩ | ⟨e, h2, hv⟩)
             · exact ⟨e, Or.inl h1, hv⟩
             · exact ⟨e, Or.inr h2, hv⟩⟩
      rw [hm_union, hM₀_verts, hMnew_v, biUnion_insert]
      ext v; dsimp only [W'']; simp only [mem_union, mem_sdiff]
      constructor
      · rintro ((hU | ⟨hW, hnS⟩) | (hj | hS))
        · exact Or.inl (Or.inr hU)
        · exact Or.inr hW
        · exact Or.inl (Or.inl hj)
        · exact Or.inr (hS₀W hS)
      · rintro ((hj | hU) | hW)
        · exact Or.inr (Or.inl hj)
        · exact Or.inl (Or.inl hU)
        · by_cases hvS : v ∈ S₀
          · exact Or.inr (Or.inr hvS)
          · exact Or.inl (Or.inr ⟨hW, hvS⟩)

private lemma unabsMatch_biUnion_props {k t : ℕ} [NeZero k] {V : Type*} [DecidableEq V]
    {H : UniformHypergraph k V} {A : Fin t → (Fin k → Fin k → V)}
    (hA_grid : ∀ j : Fin t, IsAbsGrid H (A j))
    (hA_pw : Pairwise fun j₁ j₂ : Fin t ↦ Disjoint (absVerts (A j₁)) (absVerts (A j₂)))
    (J : Finset (Fin t)) :
    H.IsMatching (J.biUnion fun j ↦ unabsMatch (A j)) ∧
      matchingVerts (J.biUnion fun j ↦ unabsMatch (A j)) = J.biUnion fun j ↦ absVerts (A j) := by
  refine ⟨(H.isMatching_def _).mpr ⟨fun e he ↦ ?_, fun e₁ he₁ e₂ he₂ hne ↦ ?_⟩, ?_⟩
  · rcases mem_biUnion.mp he with ⟨j, _, hej⟩
    exact ((H.isMatching_def _).mp (unabsMatch_props (hA_grid j)).1).1 hej
  · rcases mem_biUnion.mp (mem_coe.mp he₁) with ⟨j₁, _, hej₁⟩
    rcases mem_biUnion.mp (mem_coe.mp he₂) with ⟨j₂, _, hej₂⟩
    by_cases hj : j₁ = j₂
    · subst hj; exact ((H.isMatching_def _).mp (unabsMatch_props (hA_grid j₁)).1).2 hej₁ hej₂ hne
    · change Disjoint e₁ e₂
      exact Disjoint.mono
        (fun v hv ↦ (unabsMatch_props (hA_grid j₁)).2.2 ▸
          mem_matchingVerts_iff.mpr ⟨e₁, hej₁, hv⟩)
        (fun v hv ↦ (unabsMatch_props (hA_grid j₂)).2.2 ▸
          mem_matchingVerts_iff.mpr ⟨e₂, hej₂, hv⟩) (hA_pw hj)
  · ext v; simp only [mem_matchingVerts_iff, mem_biUnion]
    exact ⟨by rintro ⟨e, ⟨j, hjJ, hej⟩, hv⟩
              exact ⟨j, hjJ, (unabsMatch_props (hA_grid j)).2.2 ▸
                mem_matchingVerts_iff.mpr ⟨e, hej, hv⟩⟩,
      by rintro ⟨j, hjJ, hv⟩
         rw [← (unabsMatch_props (hA_grid j)).2.2, mem_matchingVerts_iff] at hv
         rcases hv with ⟨e, hej, hve⟩; exact ⟨e, ⟨j, hjJ, hej⟩, hve⟩⟩

private lemma eighty_mul_lt_twenty_seven_mul_pow_three {k : ℕ} (hk : 2 ≤ k) :
    80 * k < 27 * 3 ^ k := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 2 := ⟨k - 2, by omega⟩
  induction m with
  | zero => decide
  | succ r ih => have : 3 ^ (r + 1 + 2) = 3 * 3 ^ (r + 2) := pow_succ' 3 (r + 2); omega

/-- **Hàn–Person–Schacht Strong Absorbing Lemma**:
for every `0 < d < k` and `γ > 0`, there exists `n₀ ≥ k` such that every `k`-uniform hypergraph
`H` on `n > n₀` vertices with `δ_d(H) ≥ (1 / 2 + 2 * γ) \binom{n - d}{k - d}` contains a matching
`M_abs` with `#M_abs < γ ^ k * n / k` that absorbs every `k`-divisible `W ⊆ V \ matchingVerts M_abs`
of size `#W ≤ γ ^ (2 * k) * n` into a matching covering `matchingVerts M_abs ∪ W`. -/
theorem exists_strong_absorbing_matching.{u} {k d : ℕ} (hd : 0 < d) (hdk : d < k)
    {γ : ℝ} (hγ : 0 < γ) :
    ∃ n₀ : ℕ, k ≤ n₀ ∧
      ∀ {V : Type u} [Fintype V] [DecidableEq V] (H : UniformHypergraph k V),
        n₀ < Fintype.card V →
        (1 / 2 + 2 * γ) * ((Fintype.card V - d).choose (k - d) : ℝ) ≤
          (H.minDDegree d : ℝ) →
        ∃ M_abs : Finset (Finset V),
          H.IsMatching M_abs ∧
          (#M_abs : ℝ) < γ ^ k * (Fintype.card V : ℝ) / (k : ℝ) ∧
          ∀ W : Finset V, Disjoint W (matchingVerts M_abs) →
            (#W : ℝ) ≤ γ ^ (2 * k) * (Fintype.card V : ℝ) →
            k ∣ #W →
            ∃ M : Finset (Finset V),
              H.IsMatching M ∧ matchingVerts M = matchingVerts M_abs ∪ W := by
  have hk : 2 ≤ k := by omega
  have : NeZero k := ⟨by omega⟩
  have hk_r : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  by_cases hγ4 : 1 / 4 < γ
  · refine ⟨k, le_rfl, fun {V} _ _ H hn hdeg ↦ ?_⟩
    exfalso
    have hch_pos : 0 < (Fintype.card V - d).choose (k - d) := Nat.choose_pos (by omega)
    have hch_rpos : (0 : ℝ) < ((Fintype.card V - d).choose (k - d) : ℝ) := by
      exact_mod_cast hch_pos
    have hle : (H.minDDegree d : ℝ) ≤ ((Fintype.card V - d).choose (k - d) : ℝ) := by
      exact_mod_cast minDDegree_le_choose H hdk.le hn.le
    nlinarith
  · push Not at hγ4
    -- Choose `n₀` large enough that sequential potential minimization beats `(9 / 10) ^ (r + 1)`:
    let p_k : ℝ := (3 ^ k / 2 : ℝ) * γ ^ k
    have hp_k_pos : 0 < p_k := by dsimp only [p_k]; positivity
    let δ_gap : ℝ := ((27 * (3 : ℝ) ^ k - 80 * (k : ℝ)) / (720 * (k : ℝ) ^ 2)) * γ ^ (2 * k)
    have hgap_pos : 0 < δ_gap := by
      dsimp only [δ_gap]
      have h80 : (80 * (k : ℝ)) < 27 * (3 : ℝ) ^ k := by
        exact_mod_cast eighty_mul_lt_twenty_seven_mul_pow_three hk
      exact mul_pos (div_pos (by linarith) (by positivity)) (by positivity)
    let N_real : ℝ := max (8 * (k : ℝ) ^ 3 / γ)
      (max (20 * (k : ℝ) ^ 2 / γ ^ k) (8 * ((k : ℝ) + 2) ^ 2 / δ_gap ^ 2))
    refine ⟨max k (Nat.ceil N_real), le_max_left _ _, fun {V} _ _ H hn hdeg ↦ ?_⟩
    let n := Fintype.card V
    have hn_N : N_real < (n : ℝ) :=
      (Nat.le_ceil N_real).trans_lt (by exact_mod_cast (le_max_right k _).trans_lt hn)
    have hn_big1 : 8 * (k : ℝ) ^ 3 / γ ≤ (n : ℝ) := (le_max_left _ _).trans hn_N.le
    have hn_big2 : 20 * (k : ℝ) ^ 2 / γ ^ k ≤ (n : ℝ) :=
      ((le_max_left _ _).trans (le_max_right _ _)).trans hn_N.le
    have hn_big3 : 8 * ((k : ℝ) + 2) ^ 2 / δ_gap ^ 2 < (n : ℝ) :=
      ((le_max_right _ _).trans (le_max_right _ _)).trans_lt hn_N
    have hdeg1 : (1 / 2 + 2 * γ) * ((n - 1).choose (k - 1) : ℝ) ≤ (H.minDDegree 1 : ℝ) :=
      H.minDDegree_ge_mul_choose_of_ge hd hdk.le ((le_max_left k _).trans hn.le) hdeg
    let t_steps : ℕ := Nat.floor ((4 / 5 : ℝ) * γ ^ k * (n : ℝ) / ((k : ℝ) ^ 2))
    have ht_le : (t_steps : ℝ) * (k : ℝ) ^ 2 ≤ (4 / 5 : ℝ) * γ ^ k * (n : ℝ) := by
      exact (le_div_iff₀ (by positivity)).mp (Nat.floor_le (by positivity))
    have ht_ge : (3 / 4 : ℝ) * γ ^ k * (n : ℝ) / ((k : ℝ) ^ 2) ≤ (t_steps : ℝ) := by
      have hlt := Nat.lt_floor_add_one ((4 / 5 : ℝ) * γ ^ k * (n : ℝ) / ((k : ℝ) ^ 2))
      have h1 : 1 ≤ (1 / 20 : ℝ) * γ ^ k * (n : ℝ) / ((k : ℝ) ^ 2) := by
        have := (div_le_iff₀ (by positivity : 0 < γ ^ k)).mp hn_big2
        rw [le_div_iff₀ (by positivity)]; linarith
      have hsub_eq : (4 / 5 : ℝ) * γ ^ k * (n : ℝ) / ((k : ℝ) ^ 2) -
          (1 / 20 : ℝ) * γ ^ k * (n : ℝ) / ((k : ℝ) ^ 2) =
          (3 / 4 : ℝ) * γ ^ k * (n : ℝ) / ((k : ℝ) ^ 2) := by ring
      linarith
    have hkn : k ≤ n := (le_max_left k _).trans hn.le
    rcases exists_absorber_family hk hγ hγ4 hkn hdeg1 hn_big1 ht_le t_steps le_rfl with
      ⟨A, hA_grid, hA_pw, hA_pot⟩
    let r_cap : ℕ := Nat.floor (γ ^ (2 * k) * (n : ℝ) / (k : ℝ))
    have hall_abs : ∀ S ∈ (univ : Finset V).powersetCard k,
        r_cap + 1 ≤ #(univ.filter fun j : Fin t_steps ↦ AbsorbsSet H (A j) S) :=
      fun S hSP ↦ absorber_family_exceeds_cap hk hγ hγ4 hn_big1 rfl hgap_pos hn_big3
        ht_ge hA_pot hSP
    -- Assemble `M_abs := univ.biUnion (fun j ↦ unabsMatch (A j))`:
    let M_abs : Finset (Finset V) := univ.biUnion fun j : Fin t_steps ↦ unabsMatch (A j)
    rcases unabsMatch_biUnion_props hA_grid hA_pw univ with ⟨hMabs_match, hMabs_verts⟩
    have hMabs_card : (#M_abs : ℝ) < γ ^ k * (n : ℝ) / (k : ℝ) := by
      have hc : #M_abs ≤ t_steps * k :=
        card_biUnion_le.trans ((sum_le_sum fun j _ ↦
          ((unabsMatch_props (hA_grid j)).2.1).le).trans
            (by rw [sum_const, card_fin, smul_eq_mul]))
      have hcr : (#M_abs : ℝ) ≤ (t_steps : ℝ) * (k : ℝ) := by exact_mod_cast hc
      have hmul : (#M_abs : ℝ) * (k : ℝ) ≤ (4 / 5 : ℝ) * γ ^ k * (n : ℝ) := by
        calc (#M_abs : ℝ) * (k : ℝ) ≤ ((t_steps : ℝ) * (k : ℝ)) * (k : ℝ) :=
              mul_le_mul_of_nonneg_right hcr (by positivity)
          _ = (t_steps : ℝ) * (k : ℝ) ^ 2 := by ring
          _ ≤ (4 / 5 : ℝ) * γ ^ k * (n : ℝ) := ht_le
      rw [lt_div_iff₀ (by positivity)]
      have hpos : 0 < γ ^ k * (n : ℝ) := by
        have : (0 : ℝ) < (n : ℝ) := by linarith [hn_big1, (by positivity : 0 < 8 * (k : ℝ) ^ 3 / γ)]
        positivity
      linarith
    refine ⟨M_abs, hMabs_match, hMabs_card, fun W hW_disj hW_le ⟨m_chunks, hW_div⟩ ↦ ?_⟩
    -- Greedily assign distinct absorbers to a `k`-partition of `W`:
    have hm_le_rcap : m_chunks ≤ r_cap := by
      have hm_r : (m_chunks : ℝ) ≤ γ ^ (2 * k) * (n : ℝ) / (k : ℝ) := by
        rw [le_div_iff₀ (by positivity)]
        have hW_r : (#W : ℝ) = (k : ℝ) * (m_chunks : ℝ) := by exact_mod_cast hW_div
        linarith
      exact Nat.le_floor hm_r
    rcases exists_absorbed_chunks hA_pw hall_abs hMabs_verts m_chunks W hW_div
      hm_le_rcap hW_disj with ⟨U_used, M_used, _, hMused_m, hMused_v⟩
    -- Combine `M_used` with `unabsMatch (A j)` for `j ∈ univ \ U_used`:
    let M_rest : Finset (Finset V) := (univ \ U_used).biUnion fun j ↦ unabsMatch (A j)
    rcases unabsMatch_biUnion_props hA_grid hA_pw (univ \ U_used) with ⟨hMrest_m, hMrest_v⟩
    have hdisj_final : Disjoint (matchingVerts M_used) (matchingVerts M_rest) := by
      rw [hMused_v, hMrest_v, disjoint_union_left]
      refine ⟨disjoint_left.mpr fun v hv1 hv2 ↦ ?_,
        disjoint_of_subset_right (fun v hv ↦ ?_) hW_disj⟩
      · rcases mem_biUnion.mp hv1 with ⟨j₁, hj₁, hvj₁⟩
        rcases mem_biUnion.mp hv2 with ⟨j₂, hj₂, hvj₂⟩
        exact disjoint_left.mp
          (hA_pw (fun hEq : j₁ = j₂ ↦ (mem_sdiff.mp hj₂).2 (hEq ▸ hj₁))) hvj₁ hvj₂
      rw [hMabs_verts]
      rcases mem_biUnion.mp hv with ⟨j, _, hvj⟩
      exact mem_biUnion.mpr ⟨j, mem_univ j, hvj⟩
    refine ⟨M_used ∪ M_rest, ⟨fun e he ↦ by
        rcases mem_union.mp he with h1 | h2
        · exact hMused_m.1 h1
        · exact hMrest_m.1 h2,
      fun e₁ he₁ e₂ he₂ hne ↦ ?_⟩, ?_⟩
    · rcases mem_union.mp he₁ with h1 | h1 <;> rcases mem_union.mp he₂ with h2 | h2
      · exact hMused_m.2 h1 h2 hne
      · exact Disjoint.mono
          (fun v hv ↦ mem_matchingVerts_iff.mpr ⟨e₁, h1, hv⟩)
          (fun v hv ↦ mem_matchingVerts_iff.mpr ⟨e₂, h2, hv⟩) hdisj_final
      · exact (Disjoint.mono
          (fun v hv ↦ mem_matchingVerts_iff.mpr ⟨e₂, h2, hv⟩)
          (fun v hv ↦ mem_matchingVerts_iff.mpr ⟨e₁, h1, hv⟩) hdisj_final).symm
      · exact hMrest_m.2 h1 h2 hne
    · have hm_u : matchingVerts (M_used ∪ M_rest) =
          matchingVerts M_used ∪ matchingVerts M_rest := by
        ext v; simp only [mem_matchingVerts_iff, mem_union]
        exact ⟨by rintro ⟨e, h1 | h2, hv⟩
                  · exact Or.inl ⟨e, h1, hv⟩
                  · exact Or.inr ⟨e, h2, hv⟩,
          by rintro (⟨e, h1, hv⟩ | ⟨e, h2, hv⟩)
             · exact ⟨e, Or.inl h1, hv⟩
             · exact ⟨e, Or.inr h2, hv⟩⟩
      rw [hm_u, hMused_v, hMrest_v, hMabs_verts]
      ext v; simp only [mem_union, mem_biUnion, mem_sdiff, mem_univ, true_and]
      constructor
      · rintro ((⟨j, _, hv⟩ | hvW) | ⟨j, _, hv⟩)
        · exact Or.inl ⟨j, hv⟩
        · exact Or.inr hvW
        · exact Or.inl ⟨j, hv⟩
      · rintro (⟨j, hv⟩ | hvW)
        · by_cases hj : j ∈ U_used
          · exact Or.inl (Or.inl ⟨j, hj, hv⟩)
          · exact Or.inr ⟨j, hj, hv⟩
        · exact Or.inl (Or.inr hvW)

end StrongAbsorbing

end TauCeti.UniformHypergraph
