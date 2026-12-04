module

public import PaperLib.Dynamics.AverageShadowing.ChainFactors
public import PaperLib.Dynamics.AverageShadowing.SpecificationHierarchy
public import PaperLib.Dynamics.AverageShadowing.VagueSpecification

import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Specification Properties Imply Asymptotic Average Shadowing

Implications from specification-type properties to the asymptotic average shadowing property (AASP)
on compact pseudometric spaces, together with concrete positive shift and negative witnesses:

1. **Specification implications**:
   - `Dynamics.HasAlmostWeakSpecification.hasAsymptoticAvgShadowing`,
   - `Dynamics.HasSpecification.hasAsymptoticAvgShadowing`,
   - `Dynamics.HasAlmostSpecification.hasAsymptoticAvgShadowing`.
2. **Concrete positive shift and negative witnesses**:
   - `Dynamics.hasAlmostSpecification_twoSidedShift_weighted`,
   - `Dynamics.hasAlmostSpecification_twoSidedShift_bool_weighted`,
   - `Dynamics.hasAsymptoticAvgShadowing_twoSidedShift_bool_weighted`,
   - `Dynamics.hasVagueSpecification_twoSidedShift_bool_weighted`,
   - `Dynamics.hasAvgShadowing_twoSidedShift_bool_weighted`,
   - `Dynamics.isChainMixing_twoSidedShift_bool_weighted`,
   - `Dynamics.isBesicovitchComplete_twoSidedShift_bool_weighted`,
   - `Dynamics.not_hasVagueSpecification_not_bool`.
-/

@[expose] public section

namespace Dynamics

open PaperLib.Dynamics
open Filter
open scoped Topology

/-! ### Private stage-indexing and telescoping helpers -/

section Helpers

private lemma stage_mem_find {A : ℕ → ℕ} (hA0 : A 0 = 0) (hA : StrictMono A) (j : ℕ) :
    ∃ m : ℕ, A m ≤ j ∧ j < A (m + 1) := by
  classical
  have hex : ∃ m : ℕ, j < A (m + 1) :=
    ⟨j, lt_of_lt_of_le (Nat.lt_succ_self j) (hA.id_le (j + 1))⟩
  have hspec := Nat.find_spec hex; generalize hm : Nat.find hex = m at hspec ⊢
  cases m with
  | zero => exact ⟨0, by rw [hA0]; exact Nat.zero_le j, hspec⟩
  | succ m' => exact ⟨m' + 1, Nat.le_of_not_lt (Nat.find_min hex (by rw [hm]; omega)), hspec⟩

private lemma stage_unique {A : ℕ → ℕ} (hA : StrictMono A) {j m₁ m₂ : ℕ}
    (h1 : A m₁ ≤ j ∧ j < A (m₁ + 1)) (h2 : A m₂ ≤ j ∧ j < A (m₂ + 1)) : m₁ = m₂ := by
  rcases lt_trichotomy m₁ m₂ with h | rfl | h
  · exact absurd (lt_of_lt_of_le h1.2 (hA.monotone (Nat.succ_le_of_lt h))) (not_lt_of_ge h2.1)
  · rfl
  · exact absurd (lt_of_lt_of_le h2.2 (hA.monotone (Nat.succ_le_of_lt h))) (not_lt_of_ge h1.1)

private lemma sum_Ico_one_div_two_pow_le (m₀ k : ℕ) :
    ∑ t ∈ Finset.Ico m₀ k, (1 / 2 : ℝ) ^ (t + 2) ≤ (1 / 2 : ℝ) ^ (m₀ + 1) := by
  have hstep : ∀ a b : ℕ, ∑ i ∈ Finset.range b, (1 / 2 : ℝ) ^ (a + i + 2) =
      (1 / 2 : ℝ) ^ (a + 1) - (1 / 2 : ℝ) ^ (a + b + 1) := fun a b ↦ by
    induction b with
    | zero => simp
    | succ b ih => rw [Finset.sum_range_succ, ih]; ring
  rcases le_or_gt k m₀ with hle | hlt
  · rw [Finset.Ico_eq_empty_of_le hle, Finset.sum_empty]; positivity
  · rw [Finset.sum_Ico_eq_sum_range]
    calc ∑ x ∈ Finset.range (k - m₀), (1 / 2 : ℝ) ^ (m₀ + x + 2)
        = (1 / 2 : ℝ) ^ (m₀ + 1) - (1 / 2 : ℝ) ^ (m₀ + (k - m₀) + 1) := hstep m₀ (k - m₀)
      _ ≤ (1 / 2 : ℝ) ^ (m₀ + 1) := sub_le_self _ (by positivity)

private lemma dist_le_sum_Ico {X : Type*} [PseudoMetricSpace X] (f : ℕ → X) {a b : ℕ}
    (hab : a ≤ b) : dist (f a) (f b) ≤ ∑ t ∈ Finset.Ico a b, dist (f t) (f (t + 1)) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
  clear hab
  induction d with
  | zero => simp
  | succ d ih =>
    rw [← add_assoc, Finset.sum_Ico_succ_top (by omega)]
    exact (dist_triangle (f a) (f (a + d)) (f (a + d + 1))).trans (add_le_add ih le_rfl)

private lemma one_div_two_pow_sub_one_le_three_div : ∀ m : ℕ, 1 ≤ m →
    (1 / 2 : ℝ) ^ (m - 1) ≤ 3 / (m : ℝ)
  | 0, hm => absurd hm (by omega)
  | 1, _ => by norm_num
  | m + 2, _ => by
    have ih := one_div_two_pow_sub_one_le_three_div (m + 1) (by omega)
    have hcast : ((m + 2 : ℕ) : ℝ) ≤ 2 * ((m + 1 : ℕ) : ℝ) := by push_cast; linarith
    have hm1 : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
    rw [show m + 2 - 1 = (m + 1 - 1) + 1 by omega, pow_succ]
    calc (1 / 2 : ℝ) ^ (m + 1 - 1) * (1 / 2 : ℝ)
        ≤ (3 / ((m + 1 : ℕ) : ℝ)) * (1 / 2 : ℝ) := by gcongr
      _ = 3 / (2 * ((m + 1 : ℕ) : ℝ)) := by ring
      _ ≤ 3 / ((m + 2 : ℕ) : ℝ) := div_le_div_of_nonneg_left (by norm_num) (by positivity) hcast

end Helpers

/-! ### Specification properties imply asymptotic average shadowing -/

section SpecificationImplications

/-- Almost weak specification implies asymptotic average shadowing on compact pseudometric spaces.
-/
theorem HasAlmostWeakSpecification.hasAsymptoticAvgShadowing {X : Type*} [PseudoMetricSpace X]
    [CompactSpace X] {T : X → X} (hT : Continuous T) (h : HasAlmostWeakSpecification T) :
    HasAsymptoticAvgShadowing T := by
  classical
  intro x hx
  let D : ℝ := Metric.diam (Set.univ : Set X); have hD : 0 ≤ D := Metric.diam_nonneg
  choose G_fn hG_temp hG_shad using fun r : ℕ ↦
    h.shadow_blocks (show (0 : ℝ) < (1 / 2 : ℝ) ^ (r + 1) by positivity)
  have hLex : ∀ r : ℕ, ∃ L ≥ 1,
      (G_fn r L : ℝ) / (L : ℝ) ≤ 1 / (((r : ℝ) + 1) * (D + 1)) := fun r ↦ by
    obtain ⟨K, hK⟩ := (Metric.tendsto_atTop.mp (hG_temp r).2)
      (1 / (((r : ℝ) + 1) * (D + 1))) (by positivity)
    refine ⟨max K 1, le_max_right _ _, ?_⟩
    have hK' := hK (max K 1) (le_max_left _ _)
    rw [Real.dist_eq, sub_zero,
      abs_of_nonneg (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))] at hK'
    exact hK'.le
  choose L hL hGL using hLex
  let G : ℕ → ℕ := fun r ↦ G_fn r (L r)
  obtain ⟨M, C_cnt, hM0, hM_mono, hC_pos, hM_succ, hM_growth, hcesaro⟩ :=
    exists_stage_cesaro_tendsto_zero hT hx G L hL hGL
  have hy_step : ∀ (r : ℕ) (prev : X), ∃ cur : X,
      (∀ j < M (r + 1), dist (T^[j] cur) (T^[j] prev) < (1 / 2 : ℝ) ^ (r + 2)) ∧
      (∀ q < C_cnt (r + 1), ∀ t < L (r + 1),
        dist (T^[M (r + 1) + q * (G (r + 1) + L (r + 1)) + G (r + 1) + t] cur)
          (T^[t] (x (M (r + 1) + q * (G (r + 1) + L (r + 1)) + G (r + 1)))) <
          (1 / 2 : ℝ) ^ (r + 2)) := by
    intro r prev; have hM_pos : 0 < M (r + 1) := hM0 ▸ hM_mono (Nat.succ_pos r)
    let k := C_cnt (r + 1) + 1
    let pts : Fin k → X := fun idx ↦ if h0 : idx.1 = 0 then prev
      else x (M (r + 1) + (idx.1 - 1) * (G (r + 1) + L (r + 1)) + G (r + 1))
    let lens : Fin k → ℕ := fun idx ↦ if idx.1 = 0 then M (r + 1) else L (r + 1)
    let gaps : Fin (k - 1) → ℕ := fun _ ↦ G (r + 1)
    obtain ⟨cur, hcur⟩ := hG_shad (r + 1) k (Nat.succ_pos _) pts lens gaps
      (fun idx ↦ by dsimp only [lens]; split_ifs; exacts [hM_pos, hL (r + 1)])
      (fun j ↦ by dsimp only [lens, gaps]; rw [ite_eq_right (by omega : j.1 + 1 ≠ 0)])
    refine ⟨cur, fun j hj ↦ ?_, fun q hq t ht ↦ ?_⟩
    · have h0 := hcur ⟨0, Nat.succ_pos _⟩ j (by simpa only [lens, ↓reduceIte] using hj)
      simpa only [Fin.sum_univ_zero, Function.iterate_zero_apply, pts, ↓reduceDIte] using h0
    · have hidx := hcur ⟨q + 1, by omega⟩ t
        (by simpa only [lens, Nat.succ_ne_zero, ↓reduceIte] using ht)
      have hsum_eq :
          (∑ i : Fin (q + 1), (lens ⟨i.1, by omega⟩ + gaps ⟨i.1, by omega⟩)) =
            M (r + 1) + q * (G (r + 1) + L (r + 1)) + G (r + 1) := by
        rw [Fin.sum_univ_succ]
        simp only [Fin.val_zero, ↓reduceIte, lens, gaps, Fin.val_succ, Nat.succ_ne_zero,
          Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
        ring
      have hpts_eq : pts ⟨q + 1, by omega⟩ =
          x (M (r + 1) + q * (G (r + 1) + L (r + 1)) + G (r + 1)) := by
        simp only [pts, Nat.succ_ne_zero, ↓reduceDIte, Nat.add_sub_cancel]
      rw [hsum_eq, hpts_eq, ← Function.iterate_add_apply, add_comm t] at hidx; exact hidx
  let y : ℕ → X := fun r ↦ Nat.rec (x 0) (fun k prev ↦ (hy_step k prev).choose) r
  have hy_prev : ∀ r j, j < M (r + 1) →
      dist (T^[j] (y (r + 1))) (T^[j] (y r)) < (1 / 2 : ℝ) ^ (r + 2) := fun r j hj ↦
    (hy_step r (y r)).choose_spec.1 j hj
  have hy_block : ∀ r, 1 ≤ r → ∀ q < C_cnt r, ∀ t < L r,
      dist (T^[M r + q * (G r + L r) + G r + t] (y r))
        (T^[t] (x (M r + q * (G r + L r) + G r))) < (1 / 2 : ℝ) ^ (r + 1) := fun r hr ↦ by
    obtain ⟨r', rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩
    exact (hy_step r' (y r')).choose_spec.2
  obtain ⟨z, _, φ, hφ_mono, hφ_tend⟩ :=
    isCompact_univ.tendsto_subseq (x := y) (fun _ ↦ Set.mem_univ _)
  have hy_lim : ∀ k j, j < M (k + 1) →
      dist (T^[j] z) (T^[j] (y k)) ≤ (1 / 2 : ℝ) ^ (k + 1) := fun k j hj ↦ by
    have hle_tail : ∀ R ≥ k,
        dist (T^[j] (y R)) (T^[j] (y k)) ≤ (1 / 2 : ℝ) ^ (k + 1) := fun R hR ↦ by
      calc dist (T^[j] (y R)) (T^[j] (y k))
          = dist (T^[j] (y k)) (T^[j] (y R)) := dist_comm _ _
        _ ≤ ∑ t ∈ Finset.Ico k R, dist (T^[j] (y t)) (T^[j] (y (t + 1))) :=
            dist_le_sum_Ico (fun t ↦ T^[j] (y t)) hR
        _ ≤ ∑ t ∈ Finset.Ico k R, (1 / 2 : ℝ) ^ (t + 2) := Finset.sum_le_sum fun t ht ↦ by
            have htk := (Finset.mem_Ico.mp ht).1
            rw [dist_comm]
            exact (hy_prev t j (lt_of_lt_of_le hj (hM_mono.monotone (by omega)))).le
        _ ≤ (1 / 2 : ℝ) ^ (k + 1) := sum_Ico_one_div_two_pow_le k R
    exact le_of_tendsto (((hT.iterate j).continuousAt.tendsto.comp hφ_tend).dist tendsto_const_nhds)
      (eventually_atTop.mpr ⟨k, fun m hm ↦ hle_tail _ (hm.trans (hφ_mono.id_le m))⟩)
  refine ⟨z, hcesaro (fun j ↦ T^[j] z) (D + 1) fun m hm1 n hn1 hn2 ↦ ?_⟩
  refine ⟨if m = 1 then Finset.range (M 1) else ∅, ?_, fun k hk q hq hs_lt r hr hsr hnot ↦ ?_⟩
  · split_ifs with hm
    · subst hm; dsimp only [D]
      have hD1 : (0 : ℝ) < Metric.diam (Set.univ : Set X) + 1 := by linarith
      rw [Finset.card_range, Nat.cast_one, one_mul, mul_div_cancel_left₀ _ hD1.ne']
      exact_mod_cast hn1
    · rw [Finset.card_empty, Nat.cast_zero]; positivity
  · have hlt_M : M k + q * (G k + L k) + G k + r < M (k + 1) := by
      have h1 : (q + 1) * (G k + L k) ≤ C_cnt k * (G k + L k) := Nat.mul_le_mul_right _ hq
      rw [Nat.succ_mul] at h1; rw [hM_succ k]; omega
    have hk_ge1 : 1 ≤ k := by
      by_contra! hk0; obtain rfl : k = 0 := by omega
      have hm_eq : m = 1 := by
        rw [Finset.mem_insert, Finset.mem_singleton] at hk; rcases hk with h | h <;> omega
      rw [ite_eq_left hm_eq, Finset.mem_range] at hnot; exact hnot hlt_M
    have h1 := hy_lim k (M k + q * (G k + L k) + G k + r) hlt_M
    have h2 := (hy_block k hk_ge1 q hq r hr).le
    have hk_ge : m - 1 ≤ k := by
      rw [Finset.mem_insert, Finset.mem_singleton] at hk; rcases hk with rfl | rfl <;> omega
    have hpow1 : (1 / 2 : ℝ) ^ (k + 1) + (1 / 2 : ℝ) ^ (k + 1) = (1 / 2 : ℝ) ^ k := by
      rw [pow_succ]; ring
    have hpow2 : (1 / 2 : ℝ) ^ k ≤ (1 / 2 : ℝ) ^ (m - 1) :=
      pow_le_pow_of_le_one (by positivity) (by norm_num) hk_ge
    exact (dist_triangle _ _ _).trans ((add_le_add h1 h2).trans
      (hpow1 ▸ hpow2.trans (one_div_two_pow_sub_one_le_three_div m hm1)))

/-- Specification implies asymptotic average shadowing on compact pseudometric spaces. -/
theorem HasSpecification.hasAsymptoticAvgShadowing {X : Type*} [PseudoMetricSpace X]
    [CompactSpace X] {T : X → X} (hT : Continuous T) (h : HasSpecification T) :
    HasAsymptoticAvgShadowing T :=
  h.hasAlmostWeakSpecification.hasAsymptoticAvgShadowing hT

/-- Almost specification implies asymptotic average shadowing on compact pseudometric spaces. -/
theorem HasAlmostSpecification.hasAsymptoticAvgShadowing {X : Type*} [PseudoMetricSpace X]
    [CompactSpace X] {T : X → X} (hT : Continuous T) (h : HasAlmostSpecification T) :
    HasAsymptoticAvgShadowing T := by
  classical
  intro x hx
  let D : ℝ := Metric.diam (Set.univ : Set X); have hD : 0 ≤ D := Metric.diam_nonneg
  obtain ⟨g, hg, N_min, hAS⟩ := h
  have hLex : ∀ m : ℕ, ∃ L ≥ max (N_min (1 / ((m : ℝ) + 1))) 1,
      (g (1 / ((m : ℝ) + 1)) L : ℝ) / (L : ℝ) ≤ 1 / (((m : ℝ) + 1) * (D + 1)) := fun m ↦ by
    obtain ⟨K, hK⟩ := (Metric.tendsto_atTop.mp (hg (1 / ((m : ℝ) + 1)) (by positivity)))
      (1 / (((m : ℝ) + 1) * (D + 1))) (by positivity)
    let L := max K (max (N_min (1 / ((m : ℝ) + 1))) 1)
    refine ⟨L, le_max_right _ _, ?_⟩
    have hK' := hK L (le_max_left _ _)
    rw [Real.dist_eq, sub_zero,
      abs_of_nonneg (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))] at hK'
    exact hK'.le
  choose L hL_ge hLg using hLex
  have hL : ∀ m, 1 ≤ L m := fun m ↦ le_trans (le_max_right _ _) (hL_ge m)
  obtain ⟨M, C_cnt, hM0, hM_mono, hC_pos, hM_succ, hM_growth, hcesaro⟩ :=
    exists_stage_cesaro_tendsto_zero hT hx (fun _ ↦ 0) L hL
      (fun m ↦ by simp only [Nat.cast_zero, zero_div]; positivity)
  let stageGood (m : ℕ) : Set X := {z : X | ∀ i ≤ m, ∀ q < C_cnt i,
    let s := M i + q * L i
    (@Finset.filter ℕ (fun r ↦ 1 / ((i : ℝ) + 1) < dist (T^[s + r] z) (T^[r] (x s)))
      (Classical.decPred _) (Finset.range (L i))).card ≤ g (1 / ((i : ℝ) + 1)) (L i)}
  have hF_closed : ∀ m : ℕ, IsClosed (stageGood m) := fun m ↦ by
    rw [← isOpen_compl_iff]
    have hcompl : (stageGood m)ᶜ = ⋃ i ≤ m, ⋃ q < C_cnt i,
        ⋃ S ∈ (Finset.range (L i)).powersetCard (g (1 / ((i : ℝ) + 1)) (L i) + 1),
          ⋂ r ∈ S, {z : X | 1 / ((i : ℝ) + 1) <
            dist (T^[M i + q * L i + r] z) (T^[r] (x (M i + q * L i)))} := by
      ext z; simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, stageGood, not_forall, not_le,
        Set.mem_iUnion, Set.mem_iInter, Finset.mem_powersetCard, exists_prop]
      refine ⟨fun ⟨i, hi, q, hq, hcard⟩ ↦ ?_, fun ⟨i, hi, q, hq, S, ⟨hSsub, hScard⟩, hS⟩ ↦ ?_⟩
      · obtain ⟨S, hSsub, hScard⟩ := Finset.exists_subset_card_eq hcard
        exact ⟨i, hi, q, hq, S, ⟨hSsub.trans (Finset.filter_subset _ _), hScard⟩,
          fun r hr ↦ (Finset.mem_filter.mp (hSsub hr)).2⟩
      · refine ⟨i, hi, q, hq, lt_of_lt_of_le (by omega : g (1 / ((i : ℝ) + 1)) (L i) < S.card)
          (Finset.card_le_card fun r hr ↦ Finset.mem_filter.mpr ⟨hSsub hr, hS r hr⟩)⟩
    rw [hcompl]
    exact isOpen_iUnion fun i ↦ isOpen_iUnion fun _ ↦ isOpen_iUnion fun q ↦ isOpen_iUnion fun _ ↦
      isOpen_biUnion fun S _ ↦ (Finset.finite_toSet S).isOpen_biInter fun r _ ↦
        isOpen_lt continuous_const ((hT.iterate _).dist continuous_const)
  have hF_nonempty : ∀ m : ℕ, (stageGood m).Nonempty := fun m ↦ by
    let prefC : ℕ → ℕ := fun i ↦ ∑ j ∈ Finset.range i, C_cnt j
    have hpref0 : prefC 0 = 0 := Finset.sum_range_zero _
    have hpref_succ : ∀ i, prefC (i + 1) = prefC i + C_cnt i := fun i ↦ Finset.sum_range_succ _ i
    have hpref_mono : StrictMono prefC := strictMono_nat_of_lt_succ fun i ↦ by
      rw [hpref_succ]; have := hC_pos i; omega
    let k_tot := prefC (m + 1)
    have hk_pos : 0 < k_tot := hpref0 ▸ hpref_mono (Nat.succ_pos m)
    let stC : ℕ → ℕ := fun t ↦ (stage_mem_find hpref0 hpref_mono t).choose
    have hstC : ∀ t, prefC (stC t) ≤ t ∧ t < prefC (stC t + 1) :=
      fun t ↦ (stage_mem_find hpref0 hpref_mono t).choose_spec
    have hstC_eq : ∀ {t i : ℕ}, prefC i ≤ t → t < prefC (i + 1) → stC t = i :=
      fun h1 h2 ↦ stage_unique hpref_mono (hstC _) ⟨h1, h2⟩
    have hpref_M : ∀ i, ∑ t ∈ Finset.range (prefC i), L (stC t) = M i := fun i ↦ by
      induction i with
      | zero => simp [hpref0, hM0]
      | succ i ih =>
        rw [hpref_succ, Finset.sum_range_add, ih, hM_succ i, zero_add]
        congr 1
        calc ∑ r ∈ Finset.range (C_cnt i), L (stC (prefC i + r))
            = ∑ _r ∈ Finset.range (C_cnt i), L i := Finset.sum_congr rfl fun r hr ↦ by
              rw [Finset.mem_range] at hr
              rw [hstC_eq (Nat.le_add_right _ _) (by rw [hpref_succ]; omega)]
          _ = C_cnt i * L i := by rw [Finset.sum_const, Finset.card_range, smul_eq_mul]
    let lenOf : Fin k_tot → ℕ := fun idx ↦ L (stC idx.1)
    let epsOf : Fin k_tot → ℝ := fun idx ↦ 1 / ((stC idx.1 : ℝ) + 1)
    let ptsOf : Fin k_tot → X :=
      fun idx ↦ x (M (stC idx.1) + (idx.1 - prefC (stC idx.1)) * L (stC idx.1))
    obtain ⟨y, hy⟩ := hAS k_tot hk_pos ptsOf epsOf (fun _ ↦ by positivity) lenOf
      (fun idx ↦ le_trans (le_max_left _ _) (hL_ge (stC idx.1)))
    refine ⟨y, fun i hi q hq ↦ ?_⟩
    have hidx_lt : prefC i + q < k_tot := by
      have h1 := hpref_mono.monotone (show i + 1 ≤ m + 1 by omega)
      rw [hpref_succ] at h1; omega
    let idx : Fin k_tot := ⟨prefC i + q, hidx_lt⟩
    have hst_idx : stC idx.1 = i :=
      hstC_eq (Nat.le_add_right _ _) (by dsimp only [idx]; rw [hpref_succ]; omega)
    have hsum_eq : (∑ t : Fin idx.1, lenOf ⟨t.1, by omega⟩) = M i + q * L i := by
      change (∑ t : Fin (prefC i + q), L (stC t.1)) = M i + q * L i
      rw [Fin.sum_univ_eq_sum_range (fun t ↦ L (stC t)) (prefC i + q),
        Finset.sum_range_add, hpref_M i]
      congr 1
      calc ∑ r ∈ Finset.range q, L (stC (prefC i + r))
          = ∑ _r ∈ Finset.range q, L i := Finset.sum_congr rfl fun r hr ↦ by
            rw [Finset.mem_range] at hr
            rw [hstC_eq (Nat.le_add_right _ _) (by rw [hpref_succ]; omega)]
        _ = q * L i := by rw [Finset.sum_const, Finset.card_range, smul_eq_mul]
    have hyi := hy idx
    have hlen_eq : lenOf idx = L i := by dsimp only [lenOf]; rw [hst_idx]
    have heps_eq : epsOf idx = 1 / ((i : ℝ) + 1) := by dsimp only [epsOf]; rw [hst_idx]
    have hpts_eq : ptsOf idx = x (M i + q * L i) := by
      dsimp only [ptsOf]; rw [hst_idx]; simp [idx]
    let F : Finset ℕ := @Finset.filter ℕ (fun r ↦ 1 / ((i : ℝ) + 1) <
        dist (T^[M i + q * L i + r] y) (T^[r] (x (M i + q * L i))))
      (Classical.decPred _) (Finset.range (L i))
    have hsub : (F : Set ℕ) ⊆ {r : ℕ | r < lenOf idx ∧ epsOf idx ≤
        dist (T^[r] (T^[∑ t : Fin idx.1, lenOf ⟨t.1, by omega⟩] y)) (T^[r] (ptsOf idx))} := by
      intro r hr
      rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hr
      refine ⟨hlen_eq ▸ hr.1, ?_⟩
      rw [heps_eq, hsum_eq, hpts_eq, ← Function.iterate_add_apply, add_comm r]; exact hr.2.le
    calc _ = (F : Set ℕ).ncard := (Set.ncard_coe_finset F).symm
      _ ≤ _ := (Set.ncard_le_ncard hsub
        ((Set.finite_lt_nat (lenOf idx)).subset fun _ h ↦ h.1)).trans hyi
      _ = g (1 / ((i : ℝ) + 1)) (L i) := by rw [heps_eq, hlen_eq]
  let y : ℕ → X := fun m ↦ (hF_nonempty m).choose
  obtain ⟨z, _, φ, hφ_mono, hφ_tend⟩ :=
    isCompact_univ.tendsto_subseq (x := y) (fun _ ↦ Set.mem_univ _)
  have hz_good : ∀ i q, q < C_cnt i →
      (@Finset.filter ℕ (fun r ↦ 1 / ((i : ℝ) + 1) <
        dist (T^[M i + q * L i + r] z) (T^[r] (x (M i + q * L i))))
      (Classical.decPred _) (Finset.range (L i))).card ≤ g (1 / ((i : ℝ) + 1)) (L i) := fun i q hq ↦
    ((hF_closed i).mem_of_tendsto hφ_tend (eventually_atTop.mpr ⟨i, fun k hk j hj q' hq' ↦
      (hF_nonempty (φ k)).choose_spec j
        (hj.trans (hk.trans (hφ_mono.id_le k))) q' hq'⟩)) i le_rfl q hq
  refine ⟨z, hcesaro (fun j ↦ T^[j] z) 3 fun m hm1 n hn1 hn2 ↦ ?_⟩
  let E_blk (k q : ℕ) : Finset ℕ :=
    ((@Finset.filter ℕ (fun r ↦ 1 / ((k : ℝ) + 1) <
      dist (T^[M k + q * L k + r] z) (T^[r] (x (M k + q * L k))))
      (Classical.decPred _) (Finset.range (L k))).image (fun r ↦ M k + q * L k + r))
  let Qm : ℕ := min (C_cnt m) ((n - M m) / L m + 1)
  let E : Finset ℕ := (Finset.range (C_cnt (m - 1))).biUnion (E_blk (m - 1)) ∪
    (Finset.range Qm).biUnion (E_blk m)
  refine ⟨E, ?_, fun k hk q hq hs_lt r hr hsr hnot ↦ ?_⟩
  · have hblk_card : ∀ k q, q < C_cnt k → (E_blk k q).card ≤ g (1 / ((k : ℝ) + 1)) (L k) :=
      fun k q hq ↦ Finset.card_image_le.trans (hz_good k q hq)
    have hE_nat : E.card ≤ C_cnt (m - 1) * g (1 / (((m - 1 : ℕ) : ℝ) + 1)) (L (m - 1)) +
        Qm * g (1 / ((m : ℝ) + 1)) (L m) := by
      refine (Finset.card_union_le _ _).trans (Nat.add_le_add ?_ ?_)
      · calc ((Finset.range (C_cnt (m - 1))).biUnion (E_blk (m - 1))).card
            ≤ ∑ q ∈ Finset.range (C_cnt (m - 1)), (E_blk (m - 1) q).card := Finset.card_biUnion_le
          _ ≤ ∑ _q ∈ Finset.range (C_cnt (m - 1)), g (1 / (((m - 1 : ℕ) : ℝ) + 1)) (L (m - 1)) :=
              Finset.sum_le_sum fun q hq ↦ hblk_card (m - 1) q (Finset.mem_range.mp hq)
          _ = C_cnt (m - 1) * g (1 / (((m - 1 : ℕ) : ℝ) + 1)) (L (m - 1)) := by
              rw [Finset.sum_const, Finset.card_range, smul_eq_mul]
      · calc ((Finset.range Qm).biUnion (E_blk m)).card
            ≤ ∑ q ∈ Finset.range Qm, (E_blk m q).card := Finset.card_biUnion_le
          _ ≤ ∑ _q ∈ Finset.range Qm, g (1 / ((m : ℝ) + 1)) (L m) :=
              Finset.sum_le_sum fun q hq ↦
                hblk_card m q (lt_of_lt_of_le (Finset.mem_range.mp hq) (min_le_left _ _))
          _ = Qm * g (1 / ((m : ℝ) + 1)) (L m) := by
              rw [Finset.sum_const, Finset.card_range, smul_eq_mul]
    have hCL1 : C_cnt (m - 1) * L (m - 1) ≤ n := by
      have hs := hM_succ (m - 1); rw [Nat.sub_add_cancel hm1, zero_add] at hs; omega
    have hLm_le : L m ≤ n := by
      have hg := hM_growth (m - 1); rw [Nat.sub_add_cancel hm1] at hg; nlinarith
    have hQmL : Qm * L m ≤ 2 * n := by
      have h1 : Qm ≤ (n - M m) / L m + 1 := min_le_right _ _
      have h2 : (n - M m) / L m * L m ≤ n - M m := Nat.div_mul_le_self (n - M m) (L m)
      have h3 : Qm * L m ≤ ((n - M m) / L m + 1) * L m := Nat.mul_le_mul_right _ h1
      rw [Nat.add_mul, one_mul] at h3; omega
    have hterm1 : (C_cnt (m - 1) : ℝ) * (g (1 / (((m - 1 : ℕ) : ℝ) + 1)) (L (m - 1)) : ℝ) ≤
        (n : ℝ) / ((m : ℝ) * (D + 1)) := by
      have h1 := (div_le_iff₀ (Nat.cast_pos.mpr (hL (m - 1)))).mp (hLg (m - 1))
      have hcast : ((m - 1 : ℕ) : ℝ) + 1 = (m : ℝ) := by norm_cast; omega
      calc (C_cnt (m - 1) : ℝ) * (g (1 / (((m - 1 : ℕ) : ℝ) + 1)) (L (m - 1)) : ℝ)
          ≤ (C_cnt (m - 1) : ℝ) * (1 / ((((m - 1 : ℕ) : ℝ) + 1) * (D + 1)) * (L (m - 1) : ℝ)) :=
            mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)
        _ = ((C_cnt (m - 1) * L (m - 1) : ℕ) : ℝ) / ((m : ℝ) * (D + 1)) := by
            rw [hcast]; push_cast; ring
        _ ≤ (n : ℝ) / ((m : ℝ) * (D + 1)) :=
            div_le_div_of_nonneg_right (by exact_mod_cast hCL1) (by positivity)
    have hterm2 : (Qm : ℝ) * (g (1 / ((m : ℝ) + 1)) (L m) : ℝ) ≤
        2 * (n : ℝ) / ((m : ℝ) * (D + 1)) := by
      have h1 := (div_le_iff₀ (Nat.cast_pos.mpr (hL m))).mp (hLg m)
      have h2 : 1 / (((m : ℝ) + 1) * (D + 1)) ≤ 1 / ((m : ℝ) * (D + 1)) :=
        one_div_le_one_div_of_le (by positivity) (by nlinarith [show (0 : ℝ) < D + 1 by positivity])
      calc (Qm : ℝ) * (g (1 / ((m : ℝ) + 1)) (L m) : ℝ)
          ≤ (Qm : ℝ) * (1 / ((m : ℝ) * (D + 1)) * (L m : ℝ)) :=
            mul_le_mul_of_nonneg_left (h1.trans (mul_le_mul_of_nonneg_right h2 (Nat.cast_nonneg _)))
              (Nat.cast_nonneg _)
        _ = ((Qm * L m : ℕ) : ℝ) / ((m : ℝ) * (D + 1)) := by push_cast; ring
        _ ≤ (2 * (n : ℝ)) / ((m : ℝ) * (D + 1)) :=
            div_le_div_of_nonneg_right (by exact_mod_cast hQmL) (by positivity)
    have hcastE : (E.card : ℝ) ≤
        (C_cnt (m - 1) : ℝ) * (g (1 / (((m - 1 : ℕ) : ℝ) + 1)) (L (m - 1)) : ℝ) +
        (Qm : ℝ) * (g (1 / ((m : ℝ) + 1)) (L m) : ℝ) := by exact_mod_cast hE_nat
    have h3 : (n : ℝ) / ((m : ℝ) * (D + 1)) + 2 * (n : ℝ) / ((m : ℝ) * (D + 1)) =
        3 * (n : ℝ) / ((m : ℝ) * (D + 1)) := by ring
    linarith
  · simp only [zero_add, add_zero] at hs_lt hsr hnot ⊢
    have hmem_E : ¬ (1 / ((k : ℝ) + 1) <
        dist (T^[M k + q * L k + r] z) (T^[r] (x (M k + q * L k)))) := by
      intro hlt; apply hnot
      rw [Finset.mem_insert, Finset.mem_singleton] at hk
      rcases hk with hk_eq | hk_eq
      · subst hk_eq
        exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨q, Finset.mem_range.mpr hq,
          Finset.mem_image.mpr ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hr, hlt⟩, rfl⟩⟩)
      · subst hk_eq
        have hq_lt : q < Qm :=
          lt_min hq (Nat.lt_succ_of_le ((Nat.le_div_iff_mul_le (hL k)).mpr (by omega)))
        exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨q, Finset.mem_range.mpr hq_lt,
          Finset.mem_image.mpr ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hr, hlt⟩, rfl⟩⟩)
    have hle := le_of_not_gt hmem_E
    have hkm : (m : ℝ) ≤ (k : ℝ) + 1 := by
      rw [Finset.mem_insert, Finset.mem_singleton] at hk
      rcases hk with hk_eq | hk_eq
      · rw [hk_eq]; exact_mod_cast (by omega : m ≤ m - 1 + 1)
      · rw [hk_eq]; exact_mod_cast (by omega : m ≤ m + 1)
    have h13 : 1 / ((k : ℝ) + 1) ≤ 3 / (m : ℝ) :=
      (one_div_le_one_div_of_le (by positivity) hkm).trans
        (div_le_div_of_nonneg_right (by norm_num) (Nat.cast_nonneg m))
    exact hle.trans h13

end SpecificationImplications

/-! ### Concrete positive shift witnesses -/

section ShiftWitnesses

/-- Over any bounded pseudometric space `K`, the two-sided full shift `Dynamics.twoSidedShift K`
equipped with `Dynamics.shiftWeightedPseudoMetricSpace K` satisfies the almost specification
property. -/
theorem hasAlmostSpecification_twoSidedShift_weighted (K : Type*) [PseudoMetricSpace K]
    [BoundedSpace K] :
    let _ : PseudoMetricSpace (ℤ → K) := shiftWeightedPseudoMetricSpace K
    HasAlmostSpecification ⇑(twoSidedShift K) := by
  let _ : PseudoMetricSpace (ℤ → K) := shiftWeightedPseudoMetricSpace K
  classical
  have hRex : ∀ ε : ℝ, 0 < ε → ∃ R : ℕ,
      Metric.diam (Set.univ : Set K) * (2 / (2 : ℝ) ^ R) < ε := fun ε hε ↦ by
    obtain ⟨R, hR⟩ := exists_nat_gt (Metric.diam (Set.univ : Set K) * 2 / ε)
    refine ⟨R, ?_⟩
    have hpow : (R : ℝ) < (2 : ℝ) ^ R := by exact_mod_cast Nat.lt_pow_self one_lt_two (n := R)
    have h1 : Metric.diam (Set.univ : Set K) * 2 / ε < (2 : ℝ) ^ R := hR.trans hpow
    have h2 := (div_lt_iff₀ hε).mp h1
    rw [mul_div_assoc', div_lt_iff₀ (by positivity)]; linarith
  let R : ℝ → ℕ := fun ε ↦ if h : 0 < ε then (hRex ε h).choose else 0
  refine ⟨fun ε _ ↦ 2 * R ε, fun ε _ ↦ ?_, fun _ ↦ 0, fun k hk pts εv hεv n _ ↦ ?_⟩
  · simpa only [Nat.cast_mul, Nat.cast_ofNat] using
      (tendsto_const_nhds (x := (2 * R ε : ℝ))).div_atTop tendsto_natCast_atTop_atTop
  · let a : ℕ → ℕ := fun j ↦ ∑ i ∈ Finset.range j, if h : i < k then n ⟨i, h⟩ else 0
    have ha_succ : ∀ j : Fin k, a (j.1 + 1) = a j.1 + n j := fun j ↦ by
      simp only [a, Finset.sum_range_succ, dite_eq_left j.2]
    have ha_fin : ∀ j : Fin k, (∑ i : Fin j.1, n ⟨i.1, by omega⟩) = a j.1 := fun j ↦ by
      rw [show (∑ i : Fin j.1, n ⟨i.1, by omega⟩) =
          ∑ i : Fin j.1, (if h : i.1 < k then n ⟨i.1, h⟩ else 0) from
        Finset.sum_congr rfl fun i _ ↦ by simp [lt_trans i.2 j.2]]
      exact Fin.sum_univ_eq_sum_range (fun i ↦ if h : i < k then n ⟨i, h⟩ else 0) j.1
    let y : ℤ → K := fun m ↦
      if h : ∃ j : Fin k, (a j.1 : ℤ) ≤ m ∧ m < (a (j.1 + 1) : ℤ) then
        pts h.choose (m - (a h.choose.1 : ℤ))
      else pts ⟨0, hk⟩ 0
    have hy_eq : ∀ (j : Fin k) (m : ℤ), (a j.1 : ℤ) ≤ m → m < (a (j.1 + 1) : ℤ) →
        y m = pts j (m - (a j.1 : ℤ)) := fun j m hm1 hm2 ↦ by
      have hex : ∃ j' : Fin k, (a j'.1 : ℤ) ≤ m ∧ m < (a (j'.1 + 1) : ℤ) := ⟨j, hm1, hm2⟩
      simp only [y, dite_eq_left hex]
      have ha_mono : Monotone a := fun u v huv ↦ Finset.sum_le_sum_of_subset (Finset.range_mono huv)
      have hch : hex.choose = j := by
        rcases lt_trichotomy hex.choose j with hlt | heq | hgt
        · linarith [show (a (hex.choose.1 + 1) : ℤ) ≤ (a j.1 : ℤ) from
            Nat.cast_le.mpr (ha_mono (Nat.succ_le_of_lt hlt)), hex.choose_spec.2]
        · exact heq
        · linarith [show (a (j.1 + 1) : ℤ) ≤ (a hex.choose.1 : ℤ) from
            Nat.cast_le.mpr (ha_mono (Nat.succ_le_of_lt hgt)), hex.choose_spec.1]
      rw [hch]
    refine ⟨y, fun j ↦ ?_⟩
    let B := Finset.range (R (εv j)) ∪ Finset.Ico (n j - R (εv j)) (n j)
    have hsub : {r : ℕ | r < n j ∧ εv j ≤ dist ((twoSidedShift K)^[r]
        ((twoSidedShift K)^[∑ i : Fin j.1, n ⟨i.1, by omega⟩] y))
          ((twoSidedShift K)^[r] (pts j))} ⊆ (B : Set ℕ) := by
      intro r hr
      change r ∈ B
      by_contra hnot
      have hr1 : R (εv j) ≤ r := by
        by_contra! hlt; exact hnot (Finset.mem_union_left _ (Finset.mem_range.mpr hlt))
      have hr2 : r + R (εv j) < n j := by
        by_contra! hge; exact hnot (Finset.mem_union_right _ (Finset.mem_Ico.mpr ⟨by omega, hr.1⟩))
      have hdist_lt : shiftWeightedDist ((twoSidedShift K)^[r] ((twoSidedShift K)^[a j.1] y))
          ((twoSidedShift K)^[r] (pts j)) < εv j :=
        lt_of_le_of_lt (shiftWeightedDist_le_of_eq_on_Icc (N := R (εv j)) fun t ht ↦ by
          rw [twoSidedShift_iterate_apply, twoSidedShift_iterate_apply, twoSidedShift_iterate_apply]
          have h1 := ha_succ j
          rw [hy_eq j (t + (r : ℤ) + (a j.1 : ℤ)) (by omega) (by omega)]
          exact congrArg (pts j) (by omega)) (by
            simpa only [R, dite_eq_left (hεv j)] using (hRex (εv j) (hεv j)).choose_spec)
      have hge := hr.2; rw [ha_fin j] at hge; exact not_lt_of_ge hge hdist_lt
    calc _ ≤ B.card := (Set.ncard_le_ncard hsub B.finite_toSet).trans_eq (Set.ncard_coe_finset B)
      _ ≤ (Finset.range (R (εv j))).card + (Finset.Ico (n j - R (εv j)) (n j)).card :=
          Finset.card_union_le _ _
      _ ≤ 2 * R (εv j) := by rw [Finset.card_range, Nat.card_Ico]; omega

/-- **Positive witness**: the two-sided full shift on `Bool` equipped with
`Dynamics.shiftWeightedMetricSpace Bool` satisfies almost specification. -/
theorem hasAlmostSpecification_twoSidedShift_bool_weighted :
    let _ : MetricSpace Bool := boolDiscreteMetricSpace
    let _ : MetricSpace (ℤ → Bool) := shiftWeightedMetricSpace Bool
    HasAlmostSpecification ⇑(twoSidedShift Bool) :=
  let _ : MetricSpace Bool := boolDiscreteMetricSpace
  hasAlmostSpecification_twoSidedShift_weighted Bool

/-- **Positive witness**: the two-sided full shift on `Bool` equipped with
`Dynamics.shiftWeightedMetricSpace Bool` satisfies asymptotic average shadowing. -/
theorem hasAsymptoticAvgShadowing_twoSidedShift_bool_weighted :
    let _ : MetricSpace Bool := boolDiscreteMetricSpace
    let _ : MetricSpace (ℤ → Bool) := shiftWeightedMetricSpace Bool
    HasAsymptoticAvgShadowing ⇑(twoSidedShift Bool) := by
  let _ : MetricSpace Bool := boolDiscreteMetricSpace
  let _ : MetricSpace (ℤ → Bool) := shiftWeightedMetricSpace Bool
  exact hasSpecification_twoSidedShift_bool_weighted.hasAsymptoticAvgShadowing
    (twoSidedShift Bool).continuous

/-- **Positive witness**: the two-sided full shift on `Bool` equipped with
`Dynamics.shiftWeightedMetricSpace Bool` satisfies Kamae's vague specification property. -/
theorem hasVagueSpecification_twoSidedShift_bool_weighted :
    let _ : MetricSpace Bool := boolDiscreteMetricSpace
    let _ : MetricSpace (ℤ → Bool) := shiftWeightedMetricSpace Bool
    HasVagueSpecification ⇑(twoSidedShift Bool) :=
  let _ : MetricSpace Bool := boolDiscreteMetricSpace
  let _ : MetricSpace (ℤ → Bool) := shiftWeightedMetricSpace Bool
  HasAsymptoticAvgShadowing.hasVagueSpecification
    hasAsymptoticAvgShadowing_twoSidedShift_bool_weighted

/-- **Positive witness**: the two-sided full shift on `Bool` equipped with
`Dynamics.shiftWeightedMetricSpace Bool` satisfies average shadowing. -/
theorem hasAvgShadowing_twoSidedShift_bool_weighted :
    let _ : MetricSpace Bool := boolDiscreteMetricSpace
    let _ : MetricSpace (ℤ → Bool) := shiftWeightedMetricSpace Bool
    HasAvgShadowing ⇑(twoSidedShift Bool) :=
  let _ : MetricSpace Bool := boolDiscreteMetricSpace
  let _ : MetricSpace (ℤ → Bool) := shiftWeightedMetricSpace Bool
  HasAsymptoticAvgShadowing.hasAvgShadowing (twoSidedShift Bool).continuous
    hasAsymptoticAvgShadowing_twoSidedShift_bool_weighted

/-- **Positive witness**: the two-sided full shift on `Bool` equipped with
`Dynamics.shiftWeightedMetricSpace Bool` is chain mixing. -/
theorem isChainMixing_twoSidedShift_bool_weighted :
    let _ : MetricSpace Bool := boolDiscreteMetricSpace
    let _ : MetricSpace (ℤ → Bool) := shiftWeightedMetricSpace Bool
    IsChainMixing ⇑(twoSidedShift Bool) :=
  let _ : MetricSpace Bool := boolDiscreteMetricSpace
  let _ : MetricSpace (ℤ → Bool) := shiftWeightedMetricSpace Bool
  HasAsymptoticAvgShadowing.isChainMixing (twoSidedShift Bool).continuous
    (twoSidedShift Bool).surjective hasAsymptoticAvgShadowing_twoSidedShift_bool_weighted

/-- **Positive witness**: the two-sided full shift on `Bool` equipped with
`Dynamics.shiftWeightedMetricSpace Bool` is Besicovitch complete. -/
theorem isBesicovitchComplete_twoSidedShift_bool_weighted :
    let _ : MetricSpace Bool := boolDiscreteMetricSpace
    let _ : MetricSpace (ℤ → Bool) := shiftWeightedMetricSpace Bool
    IsBesicovitchComplete ⇑(twoSidedShift Bool) :=
  let _ : MetricSpace Bool := boolDiscreteMetricSpace
  let _ : MetricSpace (ℤ → Bool) := shiftWeightedMetricSpace Bool
  HasAsymptoticAvgShadowing.isBesicovitchComplete
    hasAsymptoticAvgShadowing_twoSidedShift_bool_weighted

/-- **Sharpness witness**: Boolean negation `(! ·)` on `Bool` with
`Dynamics.boolDiscreteMetricSpace` does not satisfy Kamae's vague specification property. -/
theorem not_hasVagueSpecification_not_bool :
    let _ : MetricSpace Bool := boolDiscreteMetricSpace
    ¬ HasVagueSpecification (fun b : Bool ↦ !b) :=
  let _ : MetricSpace Bool := boolDiscreteMetricSpace
  fun h ↦ not_hasAsymptoticAvgShadowing_not_bool
    (h.hasAsymptoticAvgShadowing continuous_of_discreteTopology)

end ShiftWitnesses

end Dynamics
