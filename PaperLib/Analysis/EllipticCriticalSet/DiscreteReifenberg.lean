module

public import PaperLib.Analysis.EllipticCriticalSet.ReifenbergTree

/-!
# Discrete Reifenberg Packing Theorem

This module proves the discrete Reifenberg theorem (`discrete_reifenberg_packing`) for
`1 ≤ k ≤ d` by strong downward induction on dyadic scales, combining the multi-scale tree and
sub-chain packing bounds in `ReifenbergTree.lean` with local tube-covering and rescaled
`β`-number packing estimates.
-/

open scoped InnerProductSpace BigOperators
open Metric Set

public section

private abbrev Euc (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-! ### Dyadic Scale Brackets and Sub-Ball Strong Induction Reduction -/

private lemma dyadic_scale_eq {a m c : ℕ} (ha : 2 ≤ a) (hc : c ≤ 7) :
    (2 : ℝ) ^ c * reifenbergScale m * (1 / 64 : ℝ) ^ a =
      (1 / 2 : ℝ) ^ (6 * (m + a) - (c + 1)) := by
  rw [reifenbergScale_eq_formula, show (1 / 64 : ℝ) = (1 / 2 : ℝ) ^ 6 by norm_num,
    ← pow_mul, ← pow_mul]
  have hpow : (1 / 2 : ℝ) ^ (6 * m + 6 * a) =
      (1 / 2 : ℝ) ^ (6 * (m + a) - (c + 1)) * (1 / 2 : ℝ) ^ (c + 1) := by
    rw [← pow_add, show 6 * (m + a) - (c + 1) + (c + 1) = 6 * m + 6 * a by omega]
  have hc1 : (2 : ℝ) ^ (c + 1) * (1 / 2 : ℝ) ^ (c + 1) = 1 := by rw [← mul_pow]; norm_num
  calc (2 : ℝ) ^ c * (2 * (1 / 2 : ℝ) ^ (6 * m)) * (1 / 2 : ℝ) ^ (6 * a)
      = (2 : ℝ) ^ (c + 1) * (1 / 2 : ℝ) ^ (6 * m + 6 * a) := by rw [pow_succ, pow_add]; ring
    _ = (1 / 2 : ℝ) ^ (6 * (m + a) - (c + 1)) *
          ((2 : ℝ) ^ (c + 1) * (1 / 2 : ℝ) ^ (c + 1)) := by rw [hpow]; ring
    _ = (1 / 2 : ℝ) ^ (6 * (m + a) - (c + 1)) := by rw [hc1, mul_one]

private lemma exists_scale_bracket {s : ℝ} (hs : 0 < s) (hs1 : s ≤ 1) :
    ∃ t : ℕ, (1 / 64 : ℝ) ^ (t + 1) < s ∧ s ≤ (1 / 64 : ℝ) ^ t := by
  classical
  have hex : ∃ m : ℕ, (1 / 64 : ℝ) ^ (m + 1) < s := by
    obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one hs (by norm_num : (1 / 64 : ℝ) < 1)
    have hnn : (0 : ℝ) ≤ (1 / 64 : ℝ) ^ m := by positivity
    exact ⟨m, lt_of_le_of_lt (by rw [pow_succ]; nlinarith only [hnn]) hm⟩
  refine ⟨Nat.find hex, Nat.find_spec hex, ?_⟩
  rcases Nat.eq_zero_or_pos (Nat.find hex) with h0 | hpos
  · rw [h0, pow_zero]; exact hs1
  · have hmin := Nat.find_min hex (Nat.sub_lt hpos Nat.zero_lt_one)
    rw [Nat.sub_add_cancel hpos] at hmin; exact not_lt.mp hmin

private lemma subball_mass_le_of_ih {d k n : ℕ} {x : Fin n → Euc d} {r : Fin n → ℝ}
    {I J : Finset (Fin n)} {w : Euc d} {a : ℕ} (hJI : J ⊆ I)
    (hinI : ∀ i ∈ I, x i ∈ ball (0 : Euc d) 1 ∧ 0 < r i)
    (hsep : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → r i / 5 + r j / 5 ≤ ‖x i - x j‖)
    (hih : ∀ b, a + 1 ≤ b → ∀ v ∈ ball (0 : Euc d) 1, ∀ K ⊆ I,
      (∀ i ∈ K, x i ∈ ball v ((1 / 64 : ℝ) ^ b) ∧ r i ≤ (1 / 64 : ℝ) ^ b) →
      ∑ i ∈ K, r i ^ k ≤ reifenbergIndConst d * ((1 / 64 : ℝ) ^ b) ^ k)
    {c : Euc d} {s : ℝ} (hs : 0 < s) (hs1 : s ≤ 1) {K : Finset (Fin n)} (hKJ : K ⊆ J)
    (hK : ∀ i ∈ K, ((1 / 64 : ℝ) ^ a)⁻¹ • (x i - w) ∈ ball c s ∧
      ((1 / 64 : ℝ) ^ a)⁻¹ * r i ≤ s) :
    ∑ i ∈ K, (((1 / 64 : ℝ) ^ a)⁻¹ * r i) ^ k ≤
      ((129 : ℝ) ^ d * reifenbergIndConst d + (321 : ℝ) ^ d) * s ^ k := by
  classical
  set ρ : ℝ := (1 / 64 : ℝ) ^ a; have hρ : 0 < ρ := by dsimp only [ρ]; positivity
  obtain ⟨t, ht_lo, ht_hi⟩ := exists_scale_bracket hs hs1
  set σ : ℝ := (1 / 64 : ℝ) ^ (a + t + 1)
  have hσ_eq : σ = ρ * (1 / 64 : ℝ) ^ (t + 1) := by
    dsimp only [σ, ρ]; rw [← pow_add, show a + t + 1 = a + (t + 1) by omega]
  have hσ : 0 < σ := by dsimp only [σ]; positivity
  have hσ_lt : σ < ρ * s := by rw [hσ_eq]; exact mul_lt_mul_of_pos_left ht_lo hρ
  have hs_div : s / (1 / 64 : ℝ) ^ (t + 1) ≤ 64 := by
    rw [div_le_iff₀ (by positivity)]
    have hpow : (1 / 64 : ℝ) ^ t = 64 * (1 / 64 : ℝ) ^ (t + 1) := by rw [pow_succ]; ring
    linarith only [ht_hi, hpow]
  have hK_orig : ∀ i ∈ K, x i ∈ ball (w + ρ • c) (ρ * s) ∧ r i ≤ ρ * s := by
    intro i hi; obtain ⟨hxi, hri⟩ := hK i hi; rw [mem_ball, dist_eq_norm] at hxi ⊢
    refine ⟨?_, ?_⟩
    · rw [show x i - (w + ρ • c) = ρ • (ρ⁻¹ • (x i - w) - c) by
        rw [smul_sub, smul_smul, mul_inv_cancel₀ hρ.ne', one_smul]; abel,
        norm_smul, Real.norm_eq_abs, abs_of_pos hρ]
      exact mul_lt_mul_of_pos_left hxi hρ
    · have h1 := mul_le_mul_of_nonneg_left hri hρ.le
      rwa [← mul_assoc, mul_inv_cancel₀ hρ.ne', one_mul] at h1
  let K_sm := K.filter (fun i ↦ r i ≤ σ); let K_lg := K.filter (fun i ↦ σ < r i)
  have hK_split : ∑ i ∈ K, r i ^ k = (∑ i ∈ K_sm, r i ^ k) + ∑ i ∈ K_lg, r i ^ k := by
    rw [← Finset.sum_filter_add_sum_filter_not K (fun i ↦ r i ≤ σ)]
    congr 1; exact Finset.sum_congr (by ext i; simp [K_lg]) (fun _ _ ↦ rfl)
  have hsm_le : ∑ i ∈ K_sm, r i ^ k ≤
      (129 : ℝ) ^ d * reifenbergIndConst d * (ρ * s) ^ k := by
    obtain ⟨C, hCS, hCsep, hCcov⟩ := exists_maximal_separated_subset (K_sm.image x) hσ
    have hC_card : (C.card : ℝ) ≤ (129 : ℝ) ^ d := by
      have h1 := card_separated_in_ball_le (y := w + ρ • c) (R := ρ * s)
        hσ (by positivity) hCsep
        fun v hv ↦ by
          rcases Finset.mem_image.mp (hCS hv) with ⟨i, hi, rfl⟩; rw [norm_sub_rev]
          simpa only [mem_ball, dist_eq_norm] using (hK_orig i (Finset.mem_of_mem_filter _ hi)).1
      have hrat : 2 * (ρ * s) / σ = 2 * (s / (1 / 64 : ℝ) ^ (t + 1)) := by
        rw [hσ_eq]; field_simp [hρ.ne']
      exact h1.trans (pow_le_pow_left₀ (by positivity) (by linarith only [hrat, hs_div]) d)
    have hcover : ∑ i ∈ K_sm, r i ^ k ≤
        ∑ v ∈ C, ∑ i ∈ K_sm.filter (fun i ↦ x i ∈ ball v σ), r i ^ k := by
      have h1 := discreteMass_biUnion_le (k := k) (x := x) (r := r) (J := K_sm) (A := C)
        (F := fun v ↦ ball v σ) fun i hi ↦
          (hinI i (hJI (hKJ (Finset.mem_of_mem_filter _ hi)))).2.le
      have h2 : ∑ i ∈ K_sm, r i ^ k =
          discreteMass k x r K_sm (⋃ v ∈ (C : Set _), ball v σ) := by
        rw [discreteMass_eq_sum_filter]; refine (Finset.sum_congr ?_ (fun _ _ ↦ rfl)).symm
        ext i; simp only [Finset.mem_filter, Set.mem_iUnion, exists_prop, and_iff_left_iff_imp]
        intro hi; obtain ⟨v, hv, hlt⟩ := hCcov (x i) (Finset.mem_image_of_mem x hi)
        exact ⟨v, hv, by simpa only [mem_ball, dist_eq_norm] using hlt⟩
      rw [h2]; exact h1.trans (le_of_eq (Finset.sum_congr rfl fun v _ ↦
        discreteMass_eq_sum_filter x r K_sm (ball v σ)))
    have heach : ∀ v ∈ C, ∑ i ∈ K_sm.filter (fun i ↦ x i ∈ ball v σ), r i ^ k ≤
        reifenbergIndConst d * (ρ * s) ^ k := fun v hv ↦ by
      rcases Finset.mem_image.mp (hCS hv) with ⟨i₀, hi₀, rfl⟩
      exact (hih (a + t + 1) (by omega) (x i₀)
        (hinI i₀ (hJI (hKJ (Finset.mem_of_mem_filter _ hi₀)))).1 _
        ((Finset.filter_subset _ _).trans ((Finset.filter_subset _ _).trans (hKJ.trans hJI)))
        fun i hi ↦ ⟨(Finset.mem_filter.mp hi).2,
          (Finset.mem_filter.mp (Finset.mem_of_mem_filter _ hi)).2⟩).trans
        (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ hσ.le hσ_lt.le k) (reifenbergIndConst_pos d).le)
    have hsum := hcover.trans (Finset.sum_le_sum heach)
    rw [Finset.sum_const, nsmul_eq_mul] at hsum
    exact hsum.trans (by
      rw [mul_assoc]; exact mul_le_mul_of_nonneg_right hC_card
        (by have := reifenbergIndConst_pos d; positivity))
  have hlg_le : ∑ i ∈ K_lg, r i ^ k ≤ (321 : ℝ) ^ d * (ρ * s) ^ k := by
    have hinj : Set.InjOn x (K_lg : Set (Fin n)) := fun i hi j hj heq ↦ by
      by_contra hne
      have hd := hsep i (hJI (hKJ (Finset.mem_of_mem_filter _ hi)))
        j (hJI (hKJ (Finset.mem_of_mem_filter _ hj))) hne
      rw [heq, sub_self, norm_zero] at hd
      linarith only [hd, (Finset.mem_filter.mp hi).2, (Finset.mem_filter.mp hj).2, hσ]
    have hQ : (K_lg.card : ℝ) ≤ (321 : ℝ) ^ d := by
      rw [← Finset.card_image_of_injOn hinj]
      have h1 := card_separated_in_ball_le (Z := K_lg.image x) (y := w + ρ • c) (R := ρ * s)
        (by positivity : 0 < (2 / 5 : ℝ) * σ) (by positivity)
        (fun z₁ hz₁ z₂ hz₂ hne ↦ by
          rcases Finset.mem_image.mp hz₁ with ⟨i, hi, rfl⟩
          rcases Finset.mem_image.mp hz₂ with ⟨j, hj, rfl⟩
          have hd := hsep i (hJI (hKJ (Finset.mem_of_mem_filter _ hi)))
            j (hJI (hKJ (Finset.mem_of_mem_filter _ hj))) (fun h ↦ hne (congrArg x h))
          linarith only [hd, (Finset.mem_filter.mp hi).2, (Finset.mem_filter.mp hj).2])
        (fun z hz ↦ by
          rcases Finset.mem_image.mp hz with ⟨i, hi, rfl⟩; rw [norm_sub_rev]
          simpa only [mem_ball, dist_eq_norm] using (hK_orig i (Finset.mem_of_mem_filter _ hi)).1)
      have hrat : 2 * (ρ * s) / ((2 / 5 : ℝ) * σ) = 5 * (s / (1 / 64 : ℝ) ^ (t + 1)) := by
        rw [hσ_eq]; field_simp [hρ.ne']
      exact h1.trans (pow_le_pow_left₀ (by positivity) (by linarith only [hrat, hs_div]) d)
    have hsum : ∑ i ∈ K_lg, r i ^ k ≤ (K_lg.card : ℝ) * (ρ * s) ^ k := by
      rw [← nsmul_eq_mul, ← Finset.sum_const]
      exact Finset.sum_le_sum fun i hi ↦
        pow_le_pow_left₀ (hinI i (hJI (hKJ (Finset.mem_of_mem_filter _ hi)))).2.le
          (hK_orig i (Finset.mem_of_mem_filter _ hi)).2 k
    exact hsum.trans (mul_le_mul_of_nonneg_right hQ (by positivity))
  have hsc : ∑ i ∈ K, (ρ⁻¹ * r i) ^ k = ρ⁻¹ ^ k * ∑ i ∈ K, r i ^ k := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ mul_pow _ _ _
  have htot : ∑ i ∈ K, r i ^ k ≤
      ((129 : ℝ) ^ d * reifenbergIndConst d + (321 : ℝ) ^ d) * (ρ * s) ^ k := by
    linarith only [hK_split, hsm_le, hlg_le]
  rw [hsc]
  refine (mul_le_mul_of_nonneg_left htot (by positivity)).trans (le_of_eq ?_)
  rw [mul_pow, show ρ⁻¹ ^ k * (((129 : ℝ) ^ d * reifenbergIndConst d + (321 : ℝ) ^ d) *
    (ρ ^ k * s ^ k)) = (ρ⁻¹ ^ k * ρ ^ k) * (((129 : ℝ) ^ d * reifenbergIndConst d +
    (321 : ℝ) ^ d) * s ^ k) by ring, ← mul_pow, inv_mul_cancel₀ hρ.ne', one_pow, one_mul]

/-! ### Degenerate-Ball Mass Bound and Rescaled `β`-Number Packing -/

private lemma degenerate_ball_mass_le {d k n : ℕ} (hk1 : 1 ≤ k) (hkd : k ≤ d)
    {x : Fin n → Euc d} {r : Fin n → ℝ} {I J : Finset (Fin n)} {w : Euc d} {a : ℕ}
    (hJI : J ⊆ I)
    (hinI : ∀ i ∈ I, x i ∈ ball (0 : Euc d) 1 ∧ 0 < r i)
    (hsep : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → r i / 5 + r j / 5 ≤ ‖x i - x j‖)
    (hih : ∀ b, a + 1 ≤ b → ∀ v ∈ ball (0 : Euc d) 1, ∀ K ⊆ I,
      (∀ i ∈ K, x i ∈ ball v ((1 / 64 : ℝ) ^ b) ∧ r i ≤ (1 / 64 : ℝ) ^ b) →
      ∑ i ∈ K, r i ^ k ≤ reifenbergIndConst d * ((1 / 64 : ℝ) ^ b) ^ k)
    {J' : Finset (Fin n)} (hJ'J : J' ⊆ J) {z : Euc d} {s : ℝ} (hs : 0 < s) (hs4 : s ≤ 4)
    (hJ'r : ∀ i ∈ J', ((1 / 64 : ℝ) ^ a)⁻¹ * r i ≤ s)
    (hdeg : IsDegenerateBall k (fun i ↦ ((1 / 64 : ℝ) ^ a)⁻¹ • (x i - w))
      (fun i ↦ ((1 / 64 : ℝ) ^ a)⁻¹ * r i) J' z s (reifenbergGamma d) 1) :
    discreteMass k (fun i ↦ ((1 / 64 : ℝ) ^ a)⁻¹ • (x i - w))
      (fun i ↦ ((1 / 64 : ℝ) ^ a)⁻¹ * r i) J' (ball z s) ≤
      (2 + (20 : ℝ) ^ d) * s ^ k := by
  classical
  set ρ : ℝ := (1 / 64 : ℝ) ^ a; set x' : Fin n → Euc d := fun i ↦ ρ⁻¹ • (x i - w)
  set r' : Fin n → ℝ := fun i ↦ ρ⁻¹ * r i; set γ : ℝ := reifenbergGamma d
  have hρ : 0 < ρ := by dsimp only [ρ]; positivity
  have hγ : 0 < γ := reifenbergGamma_pos d
  have hγ1 : γ ≤ 1 := (reifenbergGamma_le_inv d).trans (by norm_num)
  have hr'_pos : ∀ i ∈ J', 0 < r' i := fun i hi ↦
    mul_pos (inv_pos.mpr hρ) (hinI i (hJI (hJ'J hi))).2
  have hsep' : ∀ i ∈ J', ∀ j ∈ J', i ≠ j → r' i / 5 + r' j / 5 ≤ ‖x' i - x' j‖ :=
    fun i hi j hj hne ↦ by
      rw [norm_inv_smul_sub hρ]
      have h1 := mul_le_mul_of_nonneg_left (hsep i (hJI (hJ'J hi)) j (hJI (hJ'J hj)) hne)
        (inv_pos.mpr hρ).le
      dsimp only [r']; linarith only [h1]
  obtain ⟨p₀, u, hu, hoff⟩ := isDegenerateBall_iff.mp hdeg; rw [one_mul] at hoff
  let B := J'.filter (fun i ↦ x' i ∈ ball z s)
  let B_off := B.filter (fun i ↦ γ * s < ‖normalProjCLM u (x' i - p₀)‖)
  let B_in := B.filter (fun i ↦ ‖normalProjCLM u (x' i - p₀)‖ ≤ γ * s)
  let B_lg := B_in.filter (fun i ↦ 10 * γ * s < r' i)
  let B_sm := B_in.filter (fun i ↦ r' i ≤ 10 * γ * s)
  have hmass_eq : discreteMass k x' r' J' (ball z s) =
      (∑ i ∈ B_off, r' i ^ k) + (∑ i ∈ B_lg, r' i ^ k) + ∑ i ∈ B_sm, r' i ^ k := by
    rw [discreteMass_eq_sum_filter]
    have h1 : ∑ i ∈ B, r' i ^ k = (∑ i ∈ B_off, r' i ^ k) + ∑ i ∈ B_in, r' i ^ k := by
      rw [← Finset.sum_filter_add_sum_filter_not B
        (fun i ↦ γ * s < ‖normalProjCLM u (x' i - p₀)‖)]
      congr 1; exact Finset.sum_congr (by ext i; simp [B_in]) (fun _ _ ↦ rfl)
    have h2 : ∑ i ∈ B_in, r' i ^ k = (∑ i ∈ B_lg, r' i ^ k) + ∑ i ∈ B_sm, r' i ^ k := by
      rw [← Finset.sum_filter_add_sum_filter_not B_in (fun i ↦ 10 * γ * s < r' i)]
      congr 1; exact Finset.sum_congr (by ext i; simp [B_sm]) (fun _ _ ↦ rfl)
    linarith only [h1, h2]
  have hoff_le : ∑ i ∈ B_off, r' i ^ k ≤ s ^ k := by
    have heq : ∑ i ∈ B_off, r' i ^ k =
        discreteMass k x' r' J'
          {y | y ∈ ball z s ∧ γ * s < ‖normalProjCLM u (y - p₀)‖} := by
      rw [discreteMass_eq_sum_filter]
      exact Finset.sum_congr (by ext i; simp [B_off, B, and_assoc]) (fun _ _ ↦ rfl)
    rw [heq]; exact hoff.le
  have hlg_le : ∑ i ∈ B_lg, r' i ^ k ≤ (20 : ℝ) ^ d * s ^ k :=
    (sum_pow_le_in_tube_large (I := B_lg) (z := z) (p₀ := p₀) hk1 hkd hs hγ hu
      (fun i hi j hj hne ↦ hsep' i (Finset.mem_of_mem_filter _ (Finset.mem_of_mem_filter _
        (Finset.mem_of_mem_filter _ hi))) j (Finset.mem_of_mem_filter _
        (Finset.mem_of_mem_filter _ (Finset.mem_of_mem_filter _ hj))) hne)
      (fun i hi ↦ ⟨(Finset.mem_filter.mp (Finset.mem_of_mem_filter _
        (Finset.mem_of_mem_filter _ hi))).2,
        (Finset.mem_filter.mp (Finset.mem_of_mem_filter _ hi)).2⟩)
      (fun i hi ↦ (Finset.mem_filter.mp hi).2)
      (fun i hi ↦ hJ'r i (Finset.mem_of_mem_filter _ (Finset.mem_of_mem_filter _
        (Finset.mem_of_mem_filter _ hi))))).trans
      (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (by omega)) (by positivity))
  have hsm_le : ∑ i ∈ B_sm, r' i ^ k ≤ s ^ k := by
    obtain ⟨C, _, hC_card, hC_cov⟩ :=
      exists_tube_net_cover hk1 hkd hs hγ hγ1 hu (B_sm.image x')
      fun y hy ↦ by
        rcases Finset.mem_image.mp hy with ⟨i, hi, rfl⟩
        exact ⟨(Finset.mem_filter.mp (Finset.mem_of_mem_filter _
          (Finset.mem_of_mem_filter _ hi))).2,
          (Finset.mem_filter.mp (Finset.mem_of_mem_filter _ hi)).2⟩
    have h10γs : 10 * γ * s ≤ 1 := by
      have := reifenbergGamma_le_inv d; nlinarith only [this, hs4, hγ, hs]
    have hcover : ∑ i ∈ B_sm, r' i ^ k ≤
        ∑ c ∈ C, ∑ i ∈ B_sm.filter (fun i ↦ x' i ∈ ball c (10 * γ * s)), r' i ^ k := by
      have h1 := discreteMass_biUnion_le (k := k) (x := x') (r := r') (J := B_sm) (A := C)
        (F := fun c ↦ ball c (10 * γ * s)) fun i hi ↦ (hr'_pos i (Finset.mem_of_mem_filter _
          (Finset.mem_of_mem_filter _ (Finset.mem_of_mem_filter _ hi)))).le
      have h2 : ∑ i ∈ B_sm, r' i ^ k =
          discreteMass k x' r' B_sm (⋃ c ∈ (C : Set _), ball c (10 * γ * s)) := by
        rw [discreteMass_eq_sum_filter]; refine (Finset.sum_congr ?_ (fun _ _ ↦ rfl)).symm
        ext i; simp only [Finset.mem_filter, Set.mem_iUnion, exists_prop, and_iff_left_iff_imp]
        intro hi; obtain ⟨c, hc, hlt⟩ := hC_cov (x' i) (Finset.mem_image_of_mem x' hi)
        exact ⟨c, hc, Metric.ball_subset_ball (by nlinarith only [hγ, hs]) hlt⟩
      rw [h2]; exact h1.trans (le_of_eq (Finset.sum_congr rfl fun c _ ↦
        discreteMass_eq_sum_filter x' r' B_sm (ball c (10 * γ * s))))
    have heach : ∀ c ∈ C,
        ∑ i ∈ B_sm.filter (fun i ↦ x' i ∈ ball c (10 * γ * s)), r' i ^ k ≤
          ((129 : ℝ) ^ d * reifenbergIndConst d + (321 : ℝ) ^ d) * (10 * γ * s) ^ k :=
      fun c _ ↦
      subball_mass_le_of_ih hJI hinI hsep hih (by positivity) h10γs
        ((Finset.filter_subset _ _).trans ((Finset.filter_subset _ _).trans
          ((Finset.filter_subset _ _).trans ((Finset.filter_subset _ _).trans hJ'J))))
        fun i hi ↦ ⟨(Finset.mem_filter.mp hi).2,
          (Finset.mem_filter.mp (Finset.mem_of_mem_filter _ hi)).2⟩
    have hpow_alg : (2 / γ) ^ (k - 1) * (10 * γ * s) ^ k ≤ (20 : ℝ) ^ d * γ * s ^ k := by
      have hk_eq : k = (k - 1) + 1 := (Nat.sub_add_cancel hk1).symm
      have hrw : (2 / γ) ^ (k - 1) * (10 * γ * s) ^ k =
          (20 : ℝ) ^ (k - 1) * 10 * γ * s ^ k := by
        conv_lhs => rw [hk_eq, pow_succ (10 * γ * s), mul_pow (10 * γ) s, mul_pow 10 γ]
        have hγc : (2 / γ) ^ (k - 1) * γ ^ (k - 1) = (2 : ℝ) ^ (k - 1) := by
          rw [← mul_pow, div_mul_cancel₀ _ hγ.ne']
        calc (2 / γ) ^ (k - 1) *
              ((10 : ℝ) ^ (k - 1) * γ ^ (k - 1) * s ^ (k - 1) * (10 * γ * s))
            = ((2 / γ) ^ (k - 1) * γ ^ (k - 1)) * (10 : ℝ) ^ (k - 1) * 10 * γ *
                (s ^ (k - 1) * s) := by ring
          _ = (2 : ℝ) ^ (k - 1) * (10 : ℝ) ^ (k - 1) * 10 * γ * s ^ ((k - 1) + 1) := by
              rw [hγc, pow_succ]
          _ = (20 : ℝ) ^ (k - 1) * 10 * γ * s ^ k := by rw [← hk_eq, ← mul_pow]; norm_num
      rw [hrw]
      have h20 : (20 : ℝ) ^ (k - 1) * 10 ≤ (20 : ℝ) ^ d := by
        calc (20 : ℝ) ^ (k - 1) * 10 ≤ (20 : ℝ) ^ (k - 1) * 20 := by gcongr; norm_num
          _ = (20 : ℝ) ^ k := by conv_rhs => rw [hk_eq, pow_succ]
          _ ≤ (20 : ℝ) ^ d := pow_le_pow_right₀ (by norm_num) hkd
      nlinarith only [h20, show (0 : ℝ) ≤ γ * s ^ k by positivity]
    have hMnn : 0 ≤ (129 : ℝ) ^ d * reifenbergIndConst d + (321 : ℝ) ^ d := by
      have := reifenbergIndConst_pos d; positivity
    have hsum := hcover.trans (Finset.sum_le_sum heach)
    rw [Finset.sum_const, nsmul_eq_mul] at hsum
    have h1 := mul_le_mul_of_nonneg_right hC_card
      (mul_nonneg hMnn (pow_nonneg (by positivity : 0 ≤ 10 * γ * s) k))
    have h2 := mul_le_mul_of_nonneg_left hpow_alg hMnn
    have h3 : ((20 : ℝ) ^ d * γ * ((129 : ℝ) ^ d * reifenbergIndConst d + (321 : ℝ) ^ d)) *
        s ^ k ≤ s ^ k := by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right
        (reifenbergGamma_tube_bound d) (by positivity : (0 : ℝ) ≤ s ^ k)
    linarith only [hsum, h1, h2, h3,
      show (2 / γ) ^ (k - 1) * (((129 : ℝ) ^ d * reifenbergIndConst d + (321 : ℝ) ^ d) *
        (10 * γ * s) ^ k) = ((129 : ℝ) ^ d * reifenbergIndConst d + (321 : ℝ) ^ d) *
        ((2 / γ) ^ (k - 1) * (10 * γ * s) ^ k) by ring,
      show ((129 : ℝ) ^ d * reifenbergIndConst d + (321 : ℝ) ^ d) *
          ((20 : ℝ) ^ d * γ * s ^ k) =
        ((20 : ℝ) ^ d * γ * ((129 : ℝ) ^ d * reifenbergIndConst d + (321 : ℝ) ^ d)) * s ^ k
        by ring]
  linarith only [hmass_eq, hoff_le, hlg_le, hsm_le]

private lemma rescaled_hbeta {d k n : ℕ} {x : Fin n → Euc d} {r : Fin n → ℝ}
    {I J : Finset (Fin n)} {w : Euc d} {a : ℕ} (ha : 2 ≤ a) (hw : w ∈ ball (0 : Euc d) 1)
    (hJI : J ⊆ I) {P : Fin n → ℕ → ℝ}
    (hbeta : ∀ z ∈ ball (0 : Euc d) 4, ∀ ℓ : ℕ, 1 ≤ ℓ →
      ∀ K ⊆ I.filter (fun i ↦ r i ≤ (1 / 2 : ℝ) ^ ℓ),
        jonesBetaSq k x r K z ((1 / 2 : ℝ) ^ ℓ) ≤ ((1 / 2 : ℝ) ^ ℓ)⁻¹ ^ k *
          ∑ i ∈ K, (ball z ((1 / 2 : ℝ) ^ ℓ)).indicator (fun _ ↦ r i ^ k * P i ℓ) (x i))
    {m c : ℕ} (hc : c ≤ 7) {z : Euc d} (hz : ‖z‖ ≤ 4) :
    let ρ : ℝ := (1 / 64 : ℝ) ^ a
    let x' : Fin n → Euc d := fun i ↦ ρ⁻¹ • (x i - w)
    let r' : Fin n → ℝ := fun i ↦ ρ⁻¹ * r i
    let Jm := J.filter (fun i ↦ r' i ≤ reifenbergScale m)
    let s : ℝ := (2 : ℝ) ^ c * reifenbergScale m
    jonesBetaSq k x' r' Jm z s ≤
      s⁻¹ ^ k * ∑ i ∈ Jm, (ball z s).indicator
        (fun _ ↦ r' i ^ k * P i (6 * (m + a) - (c + 1))) (x' i) := by
  intro ρ x' r' Jm s; set ℓ : ℕ := 6 * (m + a) - (c + 1)
  have hρ : 0 < ρ := by dsimp only [ρ]; positivity
  have hρs : ρ * s = (1 / 2 : ℝ) ^ ℓ := by
    have h1 := dyadic_scale_eq (m := m) ha hc; dsimp only [ρ, s, ℓ]; linarith only [h1]
  have hz_orig : w + ρ • z ∈ ball (0 : Euc d) 4 := by
    rw [mem_ball, dist_zero_right]
    have hw_n : ‖w‖ < 1 := by simpa only [mem_ball, dist_zero_right] using hw
    have hρ_le : ρ ≤ (1 / 64 : ℝ) ^ 2 := pow_le_pow_of_le_one (by norm_num) (by norm_num) ha
    have htri := norm_add_le w (ρ • z); rw [norm_smul, Real.norm_eq_abs, abs_of_pos hρ] at htri
    nlinarith only [htri, hw_n, hρ_le, hz, hρ, norm_nonneg z]
  have hJm_sub : Jm ⊆ I.filter (fun i ↦ r i ≤ (1 / 2 : ℝ) ^ ℓ) := fun i hi ↦ by
    refine Finset.mem_filter.mpr ⟨hJI (Finset.mem_of_mem_filter _ hi), ?_⟩
    have hm := mul_le_mul_of_nonneg_left (Finset.mem_filter.mp hi).2 hρ.le
    dsimp only [r'] at hm; rw [← mul_assoc, mul_inv_cancel₀ hρ.ne', one_mul] at hm
    have h3 : reifenbergScale m ≤ s := by
      dsimp only [s]; simpa only [one_mul] using mul_le_mul_of_nonneg_right
        (one_le_pow₀ (by norm_num) : (1 : ℝ) ≤ (2 : ℝ) ^ c) (reifenbergScale_pos m).le
    exact hm.trans ((mul_le_mul_of_nonneg_left h3 hρ.le).trans hρs.le)
  have hres := jonesBetaSq_rescale (k := k) x r Jm w (w + ρ • z) (a := ρ) (s := s) hρ
  rw [show ρ⁻¹ • (w + ρ • z - w) = z by
    rw [add_sub_cancel_left, smul_smul, inv_mul_cancel₀ hρ.ne', one_smul], hρs] at hres
  rw [hres]
  refine (hbeta (w + ρ • z) hz_orig ℓ (by dsimp only [ℓ]; omega) Jm hJm_sub).trans
    (le_of_eq ?_)
  rw [← hρs, mul_inv, mul_pow, mul_comm (ρ⁻¹ ^ k), mul_assoc, Finset.mul_sum]
  congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hmem : x i ∈ ball (w + ρ • z) (ρ * s) ↔ x' i ∈ ball z s := by
    rw [mem_ball, mem_ball, dist_eq_norm, dist_eq_norm,
      show x i - (w + ρ • z) = ρ • (x' i - z) by
        dsimp only [x']; rw [smul_sub, smul_smul, mul_inv_cancel₀ hρ.ne', one_smul]; abel,
      norm_smul, Real.norm_eq_abs, abs_of_pos hρ]
    exact mul_lt_mul_iff_right₀ hρ
  by_cases hi : x' i ∈ ball z s
  · rw [Set.indicator_of_mem (hmem.mpr hi), Set.indicator_of_mem hi]; dsimp only [r']
    rw [mul_pow]; ring
  · rw [Set.indicator_of_notMem (fun h ↦ hi (hmem.mp h)), Set.indicator_of_notMem hi, mul_zero]

private lemma sum_sep_beta_le {d k n : ℕ} {x : Fin n → Euc d} {r : Fin n → ℝ}
    {I J : Finset (Fin n)} {w : Euc d} {a : ℕ} (ha : 2 ≤ a) (hw : w ∈ ball (0 : Euc d) 1)
    (hJI : J ⊆ I) (hinI : ∀ i ∈ I, x i ∈ ball (0 : Euc d) 1 ∧ 0 < r i)
    {P : Fin n → ℕ → ℝ} (hP_nn : ∀ i ∈ I, ∀ ℓ, 0 ≤ P i ℓ)
    (hP_sum : ∀ i ∈ I, ∀ L : ℕ,
      ∑ ℓ ∈ (Finset.Icc 1 L).filter (fun ℓ ↦ r i ≤ (1 / 2 : ℝ) ^ ℓ), P i ℓ ≤
        (reifenbergDelta d) ^ 2)
    (hbeta : ∀ z ∈ ball (0 : Euc d) 4, ∀ ℓ : ℕ, 1 ≤ ℓ →
      ∀ K ⊆ I.filter (fun i ↦ r i ≤ (1 / 2 : ℝ) ^ ℓ),
        jonesBetaSq k x r K z ((1 / 2 : ℝ) ^ ℓ) ≤ ((1 / 2 : ℝ) ^ ℓ)⁻¹ ^ k *
          ∑ i ∈ K, (ball z ((1 / 2 : ℝ) ^ ℓ)).indicator (fun _ ↦ r i ^ k * P i ℓ) (x i))
    {c M : ℕ} (hc : c ≤ 7) (S : ℕ → Finset (Euc d))
    (hS_sep : ∀ m ≤ M, ∀ z₁ ∈ S m, ∀ z₂ ∈ S m, z₁ ≠ z₂ →
      reifenbergScale m ≤ ‖z₁ - z₂‖)
    (hS_bd : ∀ m ≤ M, ∀ z ∈ S m, ‖z‖ ≤ 4) :
    let ρ : ℝ := (1 / 64 : ℝ) ^ a
    let x' : Fin n → Euc d := fun i ↦ ρ⁻¹ • (x i - w)
    let r' : Fin n → ℝ := fun i ↦ ρ⁻¹ * r i
    ∑ m ∈ Finset.range (M + 1), ∑ z ∈ S m, ((2 : ℝ) ^ c * reifenbergScale m) ^ k *
        jonesBetaSq k x' r' (J.filter (fun i ↦ r' i ≤ reifenbergScale m))
          z ((2 : ℝ) ^ c * reifenbergScale m) ≤
      (2 * (2 : ℝ) ^ c + 1) ^ d * (reifenbergDelta d) ^ 2 * ∑ i ∈ J, r' i ^ k := by
  classical
  intro ρ x' r'; have hρ : 0 < ρ := by dsimp only [ρ]; positivity
  have hr'_pos : ∀ i ∈ J, 0 < r' i := fun i hi ↦ mul_pos (inv_pos.mpr hρ) (hinI i (hJI hi)).2
  let ℓOf : ℕ → ℕ := fun m ↦ 6 * (m + a) - (c + 1)
  have hstep1 : ∀ m ∈ Finset.range (M + 1),
      ∑ z ∈ S m, ((2 : ℝ) ^ c * reifenbergScale m) ^ k *
        jonesBetaSq k x' r' (J.filter (fun i ↦ r' i ≤ reifenbergScale m))
          z ((2 : ℝ) ^ c * reifenbergScale m) ≤
      (2 * (2 : ℝ) ^ c + 1) ^ d *
        ∑ i ∈ J.filter (fun i ↦ r' i ≤ reifenbergScale m),
          r' i ^ k * P i (ℓOf m) := fun m hm ↦ by
    have hmM : m ≤ M := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
    set sm : ℝ := (2 : ℝ) ^ c * reifenbergScale m
    have hsm : 0 < sm := by have := reifenbergScale_pos m; dsimp only [sm]; positivity
    have hle_z : ∀ z ∈ S m,
        sm ^ k * jonesBetaSq k x' r' (J.filter (fun i ↦ r' i ≤ reifenbergScale m)) z sm ≤
          ∑ i ∈ J.filter (fun i ↦ r' i ≤ reifenbergScale m),
            (ball z sm).indicator (fun _ ↦ r' i ^ k * P i (ℓOf m)) (x' i) := fun z hz ↦ by
      have hb := mul_le_mul_of_nonneg_left
        (rescaled_hbeta (m := m) ha hw hJI hbeta hc (hS_bd m hmM z hz))
        (by positivity : 0 ≤ sm ^ k)
      rwa [← mul_assoc, ← mul_pow, mul_inv_cancel₀ hsm.ne', one_pow, one_mul] at hb
    refine ((Finset.sum_le_sum hle_z).trans (le_of_eq Finset.sum_comm)).trans ?_
    rw [Finset.mul_sum]; refine Finset.sum_le_sum fun i hi ↦ ?_
    let Sm_i := (S m).filter (fun z ↦ x' i ∈ ball z sm)
    have hsum_eq :
        ∑ z ∈ S m, (ball z sm).indicator (fun _ ↦ r' i ^ k * P i (ℓOf m)) (x' i) =
        (Sm_i.card : ℝ) * (r' i ^ k * P i (ℓOf m)) := by
      rw [← nsmul_eq_mul, ← Finset.sum_const, Finset.sum_filter]
      exact Finset.sum_congr rfl fun z _ ↦ by by_cases h : x' i ∈ ball z sm <;> simp [h]
    rw [hsum_eq]
    have hpack := card_separated_in_ball_le (Z := Sm_i) (y := x' i) (r := reifenbergScale m)
      (R := sm) (reifenbergScale_pos m) hsm.le
      (fun z₁ hz₁ z₂ hz₂ hne ↦ hS_sep m hmM z₁ (Finset.mem_of_mem_filter _ hz₁)
        z₂ (Finset.mem_of_mem_filter _ hz₂) hne)
      (fun z hz ↦ by simpa only [mem_ball, dist_eq_norm] using (Finset.mem_filter.mp hz).2)
    rw [show 2 * sm / reifenbergScale m + 1 = 2 * (2 : ℝ) ^ c + 1 by
      dsimp only [sm]; field_simp [(reifenbergScale_pos m).ne']] at hpack
    exact mul_le_mul_of_nonneg_right hpack
      (mul_nonneg (pow_nonneg (hr'_pos i (Finset.mem_of_mem_filter _ hi)).le k)
        (hP_nn i (hJI (Finset.mem_of_mem_filter _ hi)) _))
  calc ∑ m ∈ Finset.range (M + 1), ∑ z ∈ S m, ((2 : ℝ) ^ c * reifenbergScale m) ^ k *
          jonesBetaSq k x' r' (J.filter (fun i ↦ r' i ≤ reifenbergScale m))
            z ((2 : ℝ) ^ c * reifenbergScale m)
      ≤ (2 * (2 : ℝ) ^ c + 1) ^ d * ∑ m ∈ Finset.range (M + 1),
          ∑ i ∈ J, if r' i ≤ reifenbergScale m then r' i ^ k * P i (ℓOf m) else 0 := by
        rw [Finset.mul_sum]; refine (Finset.sum_le_sum hstep1).trans (le_of_eq ?_)
        exact Finset.sum_congr rfl fun m _ ↦ by congr 1; exact Finset.sum_filter _ _
    _ = (2 * (2 : ℝ) ^ c + 1) ^ d * ∑ i ∈ J, r' i ^ k *
          ∑ m ∈ (Finset.range (M + 1)).filter (fun m ↦ r' i ≤ reifenbergScale m),
            P i (ℓOf m) := by
        rw [Finset.sum_comm]; congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.sum_filter, Finset.mul_sum]
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        by_cases h : r' i ≤ reifenbergScale m <;> simp [h]
    _ ≤ (2 * (2 : ℝ) ^ c + 1) ^ d * (reifenbergDelta d) ^ 2 * ∑ i ∈ J, r' i ^ k := by
        rw [mul_assoc]
        refine mul_le_mul_of_nonneg_left ?_
          (by positivity : (0 : ℝ) ≤ (2 * (2 : ℝ) ^ c + 1) ^ d)
        rw [Finset.mul_sum]; refine Finset.sum_le_sum fun i hi ↦ ?_
        rw [mul_comm ((reifenbergDelta d) ^ 2)]
        refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg (hr'_pos i hi).le k)
        let L := ℓOf M
        have hsum_img :
            ∑ m ∈ (Finset.range (M + 1)).filter (fun m ↦ r' i ≤ reifenbergScale m),
              P i (ℓOf m) =
            ∑ ℓ ∈ ((Finset.range (M + 1)).filter
              (fun m ↦ r' i ≤ reifenbergScale m)).image ℓOf, P i ℓ :=
          (Finset.sum_image fun m₁ _ m₂ _ h ↦ by dsimp only [ℓOf] at h; omega).symm
        rw [hsum_img]
        refine (Finset.sum_le_sum_of_subset_of_nonneg (fun ℓ hℓ ↦ ?_)
          fun ℓ _ _ ↦ hP_nn i (hJI hi) ℓ).trans (hP_sum i (hJI hi) L)
        rcases Finset.mem_image.mp hℓ with ⟨m, hm, rfl⟩
        have hmM : m ≤ M :=
          Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_of_mem_filter _ hm))
        refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by dsimp only [ℓOf]; omega,
          by dsimp only [ℓOf, L]; omega⟩, ?_⟩
        have h1 := mul_le_mul_of_nonneg_left (Finset.mem_filter.mp hm).2 hρ.le
        dsimp only [r'] at h1; rw [← mul_assoc, mul_inv_cancel₀ hρ.ne', one_mul] at h1
        calc r i ≤ ρ * reifenbergScale m := h1
          _ = 1 * reifenbergScale m * (1 / 64 : ℝ) ^ a := by dsimp only [ρ]; ring
          _ ≤ (2 : ℝ) ^ c * reifenbergScale m * (1 / 64 : ℝ) ^ a :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
                (one_le_pow₀ (by norm_num)) (reifenbergScale_pos m).le) (by positivity)
          _ = (1 / 2 : ℝ) ^ (ℓOf m) := dyadic_scale_eq (m := m) ha hc

/-! ### Strong Downward Induction Step -/

private lemma exists_last_true {P : ℕ → Prop} {M : ℕ} (h0 : P 0) (hM : ¬ P M) :
    ∃ m < M, P m ∧ ¬ P (m + 1) := by
  classical
  induction M with
  | zero => exact absurd h0 hM
  | succ N ih =>
    by_cases hN : P N
    · exact ⟨N, Nat.lt_succ_self N, hN, hM⟩
    · obtain ⟨m, hmN, h1, h2⟩ := ih hN; exact ⟨m, Nat.lt_succ_of_lt hmN, h1, h2⟩

private lemma induction_step {d k n : ℕ} (hk1 : 1 ≤ k) (hkd : k ≤ d) {x : Fin n → Euc d}
    {r : Fin n → ℝ} {I J : Finset (Fin n)} {w : Euc d} {a : ℕ} (ha : 2 ≤ a)
    (hw : w ∈ ball (0 : Euc d) 1) (hJI : J ⊆ I)
    (hinI : ∀ i ∈ I, x i ∈ ball (0 : Euc d) 1 ∧ 0 < r i)
    (hsep : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → r i / 5 + r j / 5 ≤ ‖x i - x j‖)
    {P : Fin n → ℕ → ℝ} (hP_nn : ∀ i ∈ I, ∀ ℓ, 0 ≤ P i ℓ)
    (hP_sum : ∀ i ∈ I, ∀ L : ℕ,
      ∑ ℓ ∈ (Finset.Icc 1 L).filter (fun ℓ ↦ r i ≤ (1 / 2 : ℝ) ^ ℓ), P i ℓ ≤
        (reifenbergDelta d) ^ 2)
    (hbeta : ∀ z ∈ ball (0 : Euc d) 4, ∀ ℓ : ℕ, 1 ≤ ℓ →
      ∀ K ⊆ I.filter (fun i ↦ r i ≤ (1 / 2 : ℝ) ^ ℓ),
        jonesBetaSq k x r K z ((1 / 2 : ℝ) ^ ℓ) ≤ ((1 / 2 : ℝ) ^ ℓ)⁻¹ ^ k *
          ∑ i ∈ K, (ball z ((1 / 2 : ℝ) ^ ℓ)).indicator (fun _ ↦ r i ^ k * P i ℓ) (x i))
    (hih : ∀ b, a + 1 ≤ b → ∀ v ∈ ball (0 : Euc d) 1, ∀ K ⊆ I,
      (∀ i ∈ K, x i ∈ ball v ((1 / 64 : ℝ) ^ b) ∧ r i ≤ (1 / 64 : ℝ) ^ b) →
      ∑ i ∈ K, r i ^ k ≤ reifenbergIndConst d * ((1 / 64 : ℝ) ^ b) ^ k)
    (hJ : ∀ i ∈ J, x i ∈ ball w ((1 / 64 : ℝ) ^ a) ∧ r i ≤ (1 / 64 : ℝ) ^ a) :
    ∑ i ∈ J, r i ^ k ≤ reifenbergIndConst d * ((1 / 64 : ℝ) ^ a) ^ k := by
  classical
  set ρ : ℝ := (1 / 64 : ℝ) ^ a; have hρ : 0 < ρ := by dsimp only [ρ]; positivity
  let x' : Fin n → Euc d := fun i ↦ ρ⁻¹ • (x i - w)
  let r' : Fin n → ℝ := fun i ↦ ρ⁻¹ * r i
  have hJ' : ∀ i ∈ J, x' i ∈ ball (0 : Euc d) 1 ∧ 0 < r' i ∧ r' i ≤ 1 := fun i hi ↦ by
    obtain ⟨hxi, hri⟩ := hJ i hi; rw [mem_ball, dist_eq_norm] at hxi
    refine ⟨?_, mul_pos (inv_pos.mpr hρ) (hinI i (hJI hi)).2, ?_⟩
    · rw [mem_ball, dist_zero_right]; dsimp only [x']
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hρ)]
      have hm := mul_lt_mul_of_pos_left hxi (inv_pos.mpr hρ)
      rwa [inv_mul_cancel₀ hρ.ne'] at hm
    · have hm := mul_le_mul_of_nonneg_left hri (inv_pos.mpr hρ).le
      rwa [inv_mul_cancel₀ hρ.ne'] at hm
  have hsep' : ∀ i ∈ J, ∀ j ∈ J, i ≠ j → r' i / 5 + r' j / 5 ≤ ‖x' i - x' j‖ :=
    fun i hi j hj hne ↦ by
      rw [norm_inv_smul_sub hρ]
      have hm := mul_le_mul_of_nonneg_left (hsep i (hJI hi) j (hJI hj) hne) (inv_pos.mpr hρ).le
      dsimp only [r']; linarith only [hm]
  have hgoal_iff : ∑ i ∈ J, r' i ^ k ≤ reifenbergIndConst d →
      ∑ i ∈ J, r i ^ k ≤ reifenbergIndConst d * ρ ^ k := fun hle ↦ by
    have hsc : ∑ i ∈ J, r i ^ k = ρ ^ k * ∑ i ∈ J, r' i ^ k := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      dsimp only [r']; rw [← mul_pow, ← mul_assoc, mul_inv_cancel₀ hρ.ne', one_mul]
    rw [hsc, mul_comm (reifenbergIndConst d)]
    exact mul_le_mul_of_nonneg_left hle (by positivity)
  apply hgoal_iff
  set Stot : ℝ := ∑ i ∈ J, r' i ^ k
  have hStot_nn : 0 ≤ Stot := Finset.sum_nonneg fun i hi ↦ pow_nonneg (hJ' i hi).2.1.le k
  have hStot_apriori : Stot ≤ (129 : ℝ) ^ d * reifenbergIndConst d + (321 : ℝ) ^ d := by
    simpa only [one_pow, mul_one] using subball_mass_le_of_ih hJI hinI hsep hih zero_lt_one le_rfl
      (Finset.Subset.refl J) fun i hi ↦ ⟨(hJ' i hi).1, (hJ' i hi).2.2⟩
  have hJ0_eq : J.filter (fun i ↦ r' i ≤ reifenbergScale 0) = J := by
    ext i; simp only [Finset.mem_filter, reifenbergScale_zero, and_iff_left_iff_imp]
    intro hi; linarith only [(hJ' i hi).2.2]
  have hcone0 : coneBetaSum k x' r' J 0 0 ≤ (reifenbergConeEps d) ^ 2 := by
    rw [coneBetaSum_eq, Finset.range_one, Finset.sum_singleton]
    have hrb := rescaled_hbeta (m := 0) (c := 6) ha hw hJI hbeta (by omega)
      (z := 0) (by simp)
    have hs6 : (2 : ℝ) ^ 6 * reifenbergScale 0 = 64 * reifenbergScale 0 := by norm_num
    rw [hs6] at hrb
    have hs_ge1 : (1 : ℝ) ≤ 64 * reifenbergScale 0 := by rw [reifenbergScale_zero]; norm_num
    have hinv_le1 : (64 * reifenbergScale 0)⁻¹ ^ k ≤ 1 :=
      pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ hs_ge1)
    have hP_le : ∀ i ∈ J, P i (6 * (0 + a) - 7) ≤ (reifenbergDelta d) ^ 2 := fun i hi ↦ by
      have hℓ : 1 ≤ 6 * (0 + a) - 7 := by omega
      have hri : r i ≤ (1 / 2 : ℝ) ^ (6 * (0 + a) - 7) := by
        have h1 := dyadic_scale_eq (m := 0) (c := 6) ha (by omega)
        rw [reifenbergScale_zero] at h1
        have h2 := (hJ i hi).2
        have h3 : (1 / 64 : ℝ) ^ a ≤ (2 : ℝ) ^ 6 * 2 * (1 / 64 : ℝ) ^ a := by
          have : (0 : ℝ) ≤ (1 / 64 : ℝ) ^ a := by positivity
          linarith only [this]
        linarith only [h1, h2, h3]
      have hmem : 6 * (0 + a) - 7 ∈ (Finset.Icc 1 (6 * (0 + a) - 7)).filter
          (fun ℓ ↦ r i ≤ (1 / 2 : ℝ) ^ ℓ) :=
        Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hℓ, le_rfl⟩, hri⟩
      exact (Finset.single_le_sum (fun ℓ _ ↦ hP_nn i (hJI hi) ℓ) hmem).trans
        (hP_sum i (hJI hi) (6 * (0 + a) - 7))
    have hsum_le : ∑ i ∈ J.filter (fun i ↦ r' i ≤ reifenbergScale 0),
        (ball (0 : Euc d) (64 * reifenbergScale 0)).indicator
          (fun _ ↦ r' i ^ k * P i (6 * (0 + a) - 7)) (x' i) ≤
        (reifenbergDelta d) ^ 2 * Stot := by
      rw [hJ0_eq, Finset.mul_sum]; refine Finset.sum_le_sum fun i hi ↦ ?_
      rw [mul_comm ((reifenbergDelta d) ^ 2)]
      by_cases hm : x' i ∈ ball (0 : Euc d) (64 * reifenbergScale 0)
      · rw [Set.indicator_of_mem hm]
        exact mul_le_mul_of_nonneg_left (hP_le i hi) (pow_nonneg (hJ' i hi).2.1.le k)
      · rw [Set.indicator_of_notMem hm]
        exact mul_nonneg (pow_nonneg (hJ' i hi).2.1.le k) (sq_nonneg _)
    have hb_le : jonesBetaSq k x' r' (J.filter (fun i ↦ r' i ≤ reifenbergScale 0)) 0
        (64 * reifenbergScale 0) ≤ (reifenbergDelta d) ^ 2 * Stot := by
      have hm1 := mul_le_mul_of_nonneg_right hinv_le1
        (mul_nonneg (sq_nonneg (reifenbergDelta d)) hStot_nn)
      rw [one_mul] at hm1
      exact hrb.trans ((mul_le_mul_of_nonneg_left hsum_le (by positivity)).trans hm1)
    have h1 := (mul_le_mul_of_nonneg_right hStot_apriori
      (sq_nonneg (reifenbergDelta d))).trans (reifenbergDelta_bounds d).1
    have hcomm : (reifenbergDelta d) ^ 2 * Stot = Stot * (reifenbergDelta d) ^ 2 := mul_comm _ _
    linarith only [hb_le, h1, hcomm, sq_nonneg (reifenbergConeEps d)]
  by_cases hdeg0 : IsDegenerateBall k x' r' (J.filter (fun i ↦ r' i ≤ reifenbergScale 0))
      0 (2 * reifenbergScale 0) (reifenbergGamma d) 1
  · have hmass := degenerate_ball_mass_le hk1 hkd hJI hinI hsep hih (Finset.filter_subset _ J)
      (z := 0) (s := 2 * reifenbergScale 0) (by rw [reifenbergScale_zero]; norm_num)
      (by rw [reifenbergScale_zero]; norm_num) (fun i hi ↦ by
        have hri := (Finset.mem_filter.mp hi).2; dsimp only [r', ρ] at hri
        linarith only [hri, reifenbergScale_pos 0]) hdeg0
    have hdm : Stot = discreteMass k x' r' (J.filter (fun i ↦ r' i ≤ reifenbergScale 0))
        (ball 0 (2 * reifenbergScale 0)) := by
      rw [hJ0_eq, discreteMass_eq_sum_filter]
      refine (Finset.sum_congr ?_ fun _ _ ↦ rfl).symm
      ext i; simp only [Finset.mem_filter, and_iff_left_iff_imp]; intro hi
      exact Metric.ball_subset_ball (by rw [reifenbergScale_zero]; norm_num) (hJ' i hi).1
    rw [← hdm, reifenbergScale_zero] at hmass
    have h4 : (2 * 2 : ℝ) ^ k ≤ (2 : ℝ) ^ d * (408 : ℝ) ^ d := by
      calc (2 * 2 : ℝ) ^ k = (4 : ℝ) ^ k := by norm_num
        _ ≤ (816 : ℝ) ^ k := pow_le_pow_left₀ (by norm_num) (by norm_num) k
        _ ≤ (816 : ℝ) ^ d := pow_le_pow_right₀ (by norm_num) hkd
        _ = (2 : ℝ) ^ d * (408 : ℝ) ^ d := by rw [← mul_pow]; norm_num
    rw [reifenbergIndConst_eq]
    have h2 : (2 + (20 : ℝ) ^ d) * (2 * 2 : ℝ) ^ k ≤
        (2 + (20 : ℝ) ^ d) * ((2 : ℝ) ^ d * (408 : ℝ) ^ d) :=
      mul_le_mul_of_nonneg_left h4 (by positivity)
    linarith only [hmass, h2, show (0 : ℝ) ≤ (1020 : ℝ) ^ d by positivity,
      show (0 : ℝ) ≤ (2 + (20 : ℝ) ^ d) * (2 : ℝ) ^ d * (408 : ℝ) ^ d by positivity]
  have h0_good : isGoodCenter k x' r' J 0 0 := isGoodCenter_iff.mpr ⟨hdeg0, hcone0⟩
  obtain ⟨T⟩ := build_scaleTree (k := k) hkd (fun i hi ↦ (hJ' i hi).2.1) h0_good
  let F_all : ℕ → Finset (Euc d) := fun t ↦
    (T.A t).filter (fun z ↦ ¬ isGoodCenter k x' r' J t z)
  let F_deg : ℕ → Finset (Euc d) := fun t ↦ (T.A t).filter (fun z ↦
    IsDegenerateBall k x' r' (J.filter (fun i ↦ r' i ≤ reifenbergScale t))
      z (2 * reifenbergScale t) (reifenbergGamma d) 1)
  let F_exc : ℕ → Finset (Euc d) := fun t ↦ (T.A t).filter (fun z ↦
    (reifenbergConeEps d) ^ 2 < coneBetaSum k x' r' J t z)
  have hFall_zero : ∀ z, z ∉ F_all 0 := fun z hz ↦ by
    have hA := Finset.mem_of_mem_filter _ hz; rw [T.hA0] at hA
    rw [Finset.mem_singleton.mp hA] at hz; exact (Finset.mem_filter.mp hz).2 T.h0_good
  let J_good := J.filter (fun i ↦ ∃ m ≤ T.M, ∃ z ∈ T.A m, isGoodCenter k x' r' J m z ∧
    ‖x' i - z‖ < reifenbergScale m ∧
    ‖normalProjCLM (T.w m z) (x' i - T.p m z)‖ ≤ (1 / 64000 : ℝ) * reifenbergScale m ∧
    reifenbergScale (m + 1) < r' i ∧ r' i ≤ reifenbergScale m)
  let J_off := J.filter (fun i ↦ ∃ m ≤ T.M, ∃ z ∈ T.A m, r' i ≤ reifenbergScale m ∧
    x' i ∈ ball z (16 * reifenbergScale m) ∧
    (1 / 64000 : ℝ) * reifenbergScale m < ‖normalProjCLM (T.w m z) (x' i - T.p m z)‖)
  let J_deg := J.filter (fun i ↦ ∃ t ∈ Finset.Icc 1 T.M, ∃ zs ∈ F_deg t,
    r' i ≤ reifenbergScale t ∧ x' i ∈ ball zs (2 * reifenbergScale t))
  let J_exc := J.filter (fun i ↦ ∃ t ∈ Finset.Icc 1 T.M, ∃ zs ∈ F_exc t,
    r' i ≤ reifenbergScale t ∧ x' i ∈ ball zs (2 * reifenbergScale t))
  have hpart : Stot ≤ (∑ i ∈ J_good, r' i ^ k) + (∑ i ∈ J_off, r' i ^ k) +
      (∑ i ∈ J_deg, r' i ^ k) + ∑ i ∈ J_exc, r' i ^ k := by
    have hcov : J ⊆ J_good ∪ J_off ∪ J_deg ∪ J_exc := fun i hi ↦ by
      let Cov : ℕ → Prop := fun m ↦ r' i ≤ reifenbergScale m ∧
        ∃ z ∈ T.A m, ‖x' i - z‖ < reifenbergScale m
      have hC0 : Cov 0 := ⟨by rw [reifenbergScale_zero]; linarith only [(hJ' i hi).2.2],
        0, by rw [T.hA0]; exact Finset.mem_singleton_self 0, by
          rw [sub_zero, reifenbergScale_zero]
          have h1 : ‖x' i‖ < 1 := by simpa only [mem_ball, dist_zero_right] using (hJ' i hi).1
          linarith only [h1]⟩
      have hCM : ¬ Cov T.M := fun h ↦ not_lt.mpr h.1 (T.hM_lt i hi)
      obtain ⟨m, hmM, ⟨hrm, z, hzA, hdist⟩, hnot_next⟩ := exists_last_true hC0 hCM
      by_cases hstop : ∃ t ≤ m, ∃ zs ∈ T.A t, ¬ isGoodCenter k x' r' J t zs ∧
          x' i ∈ ball zs (2 * reifenbergScale t)
      · obtain ⟨t, htm, zs, hzsA, hzsng, hball⟩ := hstop
        have ht1 : 1 ≤ t := by
          rcases Nat.eq_zero_or_pos t with rfl | hpos
          · exact absurd (Finset.mem_filter.mpr ⟨hzsA, hzsng⟩) (hFall_zero zs)
          · exact hpos
        have hrt : r' i ≤ reifenbergScale t := hrm.trans (reifenbergScale_le_of_le htm)
        rw [isGoodCenter_iff, not_and_or, not_not, not_le] at hzsng
        rcases hzsng with hdeg | hexc
        · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hi, t,
            Finset.mem_Icc.mpr ⟨ht1, by omega⟩, zs, Finset.mem_filter.mpr ⟨hzsA, hdeg⟩, hrt,
            hball⟩))
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hi, t,
            Finset.mem_Icc.mpr ⟨ht1, by omega⟩, zs, Finset.mem_filter.mpr ⟨hzsA, hexc⟩, hrt,
            hball⟩)
      · push Not at hstop
        have hzgood : isGoodCenter k x' r' J m z := by
          by_contra hng
          exact hstop m le_rfl z hzA hng (by
            rw [mem_ball, dist_eq_norm]; linarith only [hdist, reifenbergScale_pos m])
        by_cases hoff : (1 / 64000 : ℝ) * reifenbergScale m <
            ‖normalProjCLM (T.w m z) (x' i - T.p m z)‖
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
            (Finset.mem_filter.mpr ⟨hi, m, hmM.le, z, hzA, hrm,
              by rw [mem_ball, dist_eq_norm]; linarith only [hdist, reifenbergScale_pos m],
              hoff⟩)))
        · have hnorm := not_lt.mp hoff
          have hrl : reifenbergScale (m + 1) < r' i := by
            by_contra hle; have hri1 := not_lt.mp hle
            obtain ⟨z₁, hz₁A, hd₁⟩ :=
              T.hA_cov m i hi hri1 ⟨z, hzA, hzgood, hdist, hnorm⟩ hstop
            exact hnot_next ⟨hri1, z₁, hz₁A, hd₁⟩
          exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
            (Finset.mem_filter.mpr ⟨hi, m, hmM.le, z, hzA, hzgood, hdist, hnorm, hrl, hrm⟩)))
    have hnn : ∀ i ∈ J_good ∪ J_off ∪ J_deg ∪ J_exc, 0 ≤ r' i ^ k := fun i hi ↦ by
      have hiJ : i ∈ J := by
        simp only [Finset.mem_union] at hi
        rcases hi with ((h | h) | h) | h <;> exact Finset.mem_of_mem_filter _ h
      exact pow_nonneg (hJ' i hiJ).2.1.le k
    have h1 := Finset.sum_le_sum_of_subset_of_nonneg hcov (fun i hi _ ↦ hnn i hi)
    have hu : ∀ A B : Finset (Fin n), A ⊆ J → B ⊆ J →
        ∑ i ∈ A ∪ B, r' i ^ k ≤ (∑ i ∈ A, r' i ^ k) + ∑ i ∈ B, r' i ^ k := by
      intro A B hA _
      have hi : 0 ≤ ∑ i ∈ A ∩ B, r' i ^ k := Finset.sum_nonneg fun i hi ↦
        pow_nonneg (hJ' i (hA (Finset.mem_of_mem_inter_left hi))).2.1.le k
      linarith only [Finset.sum_union_inter (s₁ := A) (s₂ := B) (f := fun i ↦ r' i ^ k), hi]
    have hsub1 : J_good ⊆ J := Finset.filter_subset _ J
    have hsub2 : J_off ⊆ J := Finset.filter_subset _ J
    have hsub3 : J_deg ⊆ J := Finset.filter_subset _ J
    have hsub4 : J_exc ⊆ J := Finset.filter_subset _ J
    have h2 := hu (J_good ∪ J_off ∪ J_deg) J_exc
      (Finset.union_subset (Finset.union_subset hsub1 hsub2) hsub3) hsub4
    have h3 := hu (J_good ∪ J_off) J_deg (Finset.union_subset hsub1 hsub2) hsub3
    have h4 := hu J_good J_off hsub1 hsub2
    linarith only [h1, h2, h3, h4]
  have hgood_le : ∑ i ∈ J_good, r' i ^ k ≤ (1020 : ℝ) ^ d :=
    (sum_good_leaves_pow_le hk1 hkd (fun i hi ↦ (hJ' i hi).2.1) T (Finset.filter_subset _ J)
      (fun i hi j hj hne ↦ hsep' i (Finset.mem_of_mem_filter _ hi) j
        (Finset.mem_of_mem_filter _ hj) hne)
      (fun i hi ↦ (Finset.mem_filter.mp hi).2)).trans
      (pow_le_pow_right₀ (by norm_num) hkd)
  have hoff_le : ∑ i ∈ J_off, r' i ^ k ≤ (1 / 4 : ℝ) * Stot := by
    let Boff : ℕ → Euc d → Set (Euc d) := fun m z ↦
      {y | y ∈ ball z (16 * reifenbergScale m) ∧
        (1 / 64000 : ℝ) * reifenbergScale m < ‖normalProjCLM (T.w m z) (y - T.p m z)‖}
    have hcov : ∑ i ∈ J_off, r' i ^ k ≤ ∑ m ∈ Finset.range (T.M + 1), ∑ z ∈ T.A m,
        discreteMass k x' r' (J.filter (fun i ↦ r' i ≤ reifenbergScale m)) (Boff m z) := by
      have h1 : ∑ i ∈ J_off, r' i ^ k ≤ ∑ i ∈ J_off, ∑ m ∈ Finset.range (T.M + 1),
          ∑ z ∈ T.A m,
            if r' i ≤ reifenbergScale m ∧ x' i ∈ Boff m z then r' i ^ k else 0 := by
        refine Finset.sum_le_sum fun i hi ↦ ?_
        obtain ⟨m, hmM, z, hzA, hrm, hball, hgt⟩ := (Finset.mem_filter.mp hi).2
        have hterm : r' i ^ k ≤ ∑ z' ∈ T.A m,
            if r' i ≤ reifenbergScale m ∧ x' i ∈ Boff m z' then r' i ^ k else 0 := by
          have hs := Finset.single_le_sum (s := T.A m) (a := z)
            (f := fun z' ↦
              if r' i ≤ reifenbergScale m ∧ x' i ∈ Boff m z' then r' i ^ k else 0)
            (fun z' _ ↦ by split_ifs <;> [exact pow_nonneg (hJ' i
              (Finset.mem_of_mem_filter _ hi)).2.1.le k; exact le_rfl]) hzA
          have hB : x' i ∈ Boff m z := ⟨hball, hgt⟩
          simpa only [hrm, hB, and_self, ↓reduceIte] using hs
        exact hterm.trans (Finset.single_le_sum
          (f := fun m' ↦ ∑ z' ∈ T.A m',
            if r' i ≤ reifenbergScale m' ∧ x' i ∈ Boff m' z' then r' i ^ k else 0)
          (fun m' _ ↦ Finset.sum_nonneg fun z' _ ↦ by
            split_ifs <;> [exact pow_nonneg (hJ' i (Finset.mem_of_mem_filter _ hi)).2.1.le k;
              exact le_rfl]) (Finset.mem_range.mpr (Nat.lt_succ_of_le hmM)))
      refine h1.trans ?_
      rw [Finset.sum_comm]; refine Finset.sum_le_sum fun m _ ↦ ?_
      rw [Finset.sum_comm]; refine Finset.sum_le_sum fun z _ ↦ ?_
      rw [discreteMass_eq_sum_filter, ← Finset.sum_filter]
      refine Finset.sum_le_sum_of_subset_of_nonneg (fun i hi ↦ ?_)
        (fun i hi _ ↦ pow_nonneg (hJ' i (Finset.mem_of_mem_filter _
          (Finset.mem_of_mem_filter _ hi))).2.1.le k)
      obtain ⟨hiOff, hrm, hB⟩ := Finset.mem_filter.mp hi
      exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
        ⟨Finset.mem_of_mem_filter _ hiOff, hrm⟩, hB⟩
    have heach : ∀ m ∈ Finset.range (T.M + 1), ∑ z ∈ T.A m,
        discreteMass k x' r' (J.filter (fun i ↦ r' i ≤ reifenbergScale m)) (Boff m z) ≤
        (1024000 : ℝ) ^ 2 * ∑ z ∈ T.A m, ((2 : ℝ) ^ 4 * reifenbergScale m) ^ k *
          jonesBetaSq k x' r' (J.filter (fun i ↦ r' i ≤ reifenbergScale m))
            z ((2 : ℝ) ^ 4 * reifenbergScale m) := fun m _ ↦ by
      rw [Finset.mul_sum]; refine Finset.sum_le_sum fun z _ ↦ ?_
      have hdm := discreteMass_offPlane_le (k := k) (x := x') (r := r')
        (J := J.filter (fun i ↦ r' i ≤ reifenbergScale m)) (z := z)
        (s := 16 * reifenbergScale m) (η := 1 / 1024000) (p := T.p m z) (w := T.w m z)
        (by have := reifenbergScale_pos m; positivity) (by norm_num)
        (fun i hi ↦ (hJ' i (Finset.mem_of_mem_filter _ hi)).2.1.le)
      rw [show (1 / 1024000 : ℝ) * (16 * reifenbergScale m) =
        (1 / 64000 : ℝ) * reifenbergScale m by ring, T.hmin m z,
        show (1 / 1024000 : ℝ)⁻¹ ^ 2 = (1024000 : ℝ) ^ 2 by norm_num] at hdm
      simpa only [show (2 : ℝ) ^ 4 = 16 by norm_num, mul_assoc] using hdm
    have hbeta4 := sum_sep_beta_le (c := 4) (M := T.M) ha hw hJI hinI hP_nn hP_sum hbeta
      (by omega) T.A (fun m _ ↦ T.hA_sep m) (fun m _ z hz ↦ tree_norm_le_four T m hz)
    rw [show 2 * (2 : ℝ) ^ 4 + 1 = 33 by norm_num] at hbeta4
    have htot : ∑ i ∈ J_off, r' i ^ k ≤
        (1024000 : ℝ) ^ 2 * ((33 : ℝ) ^ d * (reifenbergDelta d) ^ 2 * Stot) :=
      hcov.trans ((Finset.sum_le_sum heach).trans
        ((le_of_eq (Finset.mul_sum _ _ _).symm).trans
          (mul_le_mul_of_nonneg_left hbeta4 (by positivity))))
    have hbd := (reifenbergDelta_bounds d).2.1
    calc ∑ i ∈ J_off, r' i ^ k
        ≤ ((1024000 : ℝ) ^ 2 * (33 : ℝ) ^ d * (reifenbergDelta d) ^ 2) * Stot := by
          have heq : (1024000 : ℝ) ^ 2 * ((33 : ℝ) ^ d * (reifenbergDelta d) ^ 2 * Stot) =
              ((1024000 : ℝ) ^ 2 * (33 : ℝ) ^ d * (reifenbergDelta d) ^ 2) * Stot := by ring
          linarith only [htot, heq]
      _ ≤ (1 / 4 : ℝ) * Stot := mul_le_mul_of_nonneg_right hbd hStot_nn
  have hdeg_le : ∑ i ∈ J_deg, r' i ^ k ≤
      (2 + (20 : ℝ) ^ d) * (2 : ℝ) ^ d * (408 : ℝ) ^ d := by
    have hcov : ∑ i ∈ J_deg, r' i ^ k ≤ ∑ t ∈ Finset.Icc 1 T.M, ∑ zs ∈ F_deg t,
        discreteMass k x' r' (J.filter (fun i ↦ r' i ≤ reifenbergScale t))
          (ball zs (2 * reifenbergScale t)) := by
      have h1 : ∑ i ∈ J_deg, r' i ^ k ≤
          ∑ i ∈ J_deg, ∑ t ∈ Finset.Icc 1 T.M, ∑ zs ∈ F_deg t,
            if r' i ≤ reifenbergScale t ∧ x' i ∈ ball zs (2 * reifenbergScale t) then r' i ^ k
            else 0 := by
        refine Finset.sum_le_sum fun i hi ↦ ?_
        obtain ⟨t, ht, zs, hzs, hrt, hb⟩ := (Finset.mem_filter.mp hi).2
        have ht1 : r' i ^ k ≤ ∑ zs' ∈ F_deg t,
            if r' i ≤ reifenbergScale t ∧ x' i ∈ ball zs' (2 * reifenbergScale t)
            then r' i ^ k else 0 := by
          have hs := Finset.single_le_sum (s := F_deg t) (a := zs)
            (f := fun zs' ↦ if r' i ≤ reifenbergScale t ∧
              x' i ∈ ball zs' (2 * reifenbergScale t) then r' i ^ k else 0)
            (fun zs' _ ↦ by split_ifs <;> [exact pow_nonneg (hJ' i
              (Finset.mem_of_mem_filter _ hi)).2.1.le k; exact le_rfl]) hzs
          simpa only [hrt, hb, and_self, ↓reduceIte] using hs
        exact ht1.trans (Finset.single_le_sum
          (f := fun t' ↦ ∑ zs' ∈ F_deg t',
            if r' i ≤ reifenbergScale t' ∧ x' i ∈ ball zs' (2 * reifenbergScale t')
            then r' i ^ k else 0)
          (fun t' _ ↦ Finset.sum_nonneg fun zs' _ ↦ by
            split_ifs <;> [exact pow_nonneg (hJ' i (Finset.mem_of_mem_filter _ hi)).2.1.le k;
              exact le_rfl]) ht)
      refine h1.trans ?_
      rw [Finset.sum_comm]; refine Finset.sum_le_sum fun t _ ↦ ?_
      rw [Finset.sum_comm]; refine Finset.sum_le_sum fun zs _ ↦ ?_
      rw [discreteMass_eq_sum_filter, ← Finset.sum_filter]
      refine Finset.sum_le_sum_of_subset_of_nonneg (fun i hi ↦ ?_)
        (fun i hi _ ↦ pow_nonneg (hJ' i (Finset.mem_of_mem_filter _
          (Finset.mem_of_mem_filter _ hi))).2.1.le k)
      obtain ⟨hiD, hrt, hb⟩ := Finset.mem_filter.mp hi
      exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
        ⟨Finset.mem_of_mem_filter _ hiD, hrt⟩, hb⟩
    have heach : ∀ t ∈ Finset.Icc 1 T.M, ∑ zs ∈ F_deg t,
        discreteMass k x' r' (J.filter (fun i ↦ r' i ≤ reifenbergScale t))
          (ball zs (2 * reifenbergScale t)) ≤
        (2 + (20 : ℝ) ^ d) * (2 : ℝ) ^ k * ∑ _zs ∈ F_deg t, (reifenbergScale t) ^ k :=
      fun t _ ↦ by
        rw [Finset.mul_sum]; refine Finset.sum_le_sum fun zs hzs ↦ ?_
        have hst4 : 2 * reifenbergScale t ≤ 4 := by
          have := reifenbergScale_le_of_le (Nat.zero_le t)
          rw [reifenbergScale_zero] at this; linarith only [this]
        have hdm := degenerate_ball_mass_le hk1 hkd hJI hinI hsep hih (Finset.filter_subset _ J)
          (by have := reifenbergScale_pos t; positivity) hst4
          (fun i hi ↦ by linarith only [(Finset.mem_filter.mp hi).2, reifenbergScale_pos t])
          (Finset.mem_filter.mp hzs).2
        rw [mul_pow, ← mul_assoc] at hdm; exact hdm
    have hstop_deg := sum_stopped_pow_le hk1 hkd (fun i hi ↦ (hJ' i hi).2.1.le) T
      (j := 0) (u := 0) (by rw [T.hA0]; exact Finset.mem_singleton_self 0) T.h0_good F_deg
      fun t _ _ z hz ↦ ⟨Finset.mem_of_mem_filter _ hz,
        fun hg ↦ (isGoodCenter_iff.mp hg).1 (Finset.mem_filter.mp hz).2⟩
    have hfilt_eq : ∀ t ∈ Finset.Icc 1 T.M,
        (F_deg t).filter (fun z ↦ treeAnc T.par t 0 z = 0) = F_deg t := fun t _ ↦ by
      ext z; simp only [Finset.mem_filter, and_iff_left_iff_imp]; intro hz
      have h0 := (treeAnc_mem_and_dist T t 0 (Nat.zero_le t) z
        (Finset.mem_of_mem_filter _ hz)).1
      rw [T.hA0] at h0; exact Finset.mem_singleton.mp h0
    have hsum_deg : ∑ t ∈ Finset.Icc 1 T.M, ∑ _zs ∈ F_deg t, (reifenbergScale t) ^ k ≤
        (408 : ℝ) ^ k := by
      have heq : ∑ t ∈ Finset.Icc 1 T.M, ∑ _zs ∈ F_deg t, (reifenbergScale t) ^ k =
          ∑ t ∈ Finset.Icc 1 T.M,
            ∑ _zs ∈ (F_deg t).filter (fun z ↦ treeAnc T.par t 0 z = 0),
              (reifenbergScale t) ^ k :=
        Finset.sum_congr rfl fun t ht ↦ by rw [hfilt_eq t ht]
      rw [heq]; refine hstop_deg.trans (le_of_eq ?_)
      rw [reifenbergScale_zero, ← mul_pow]; norm_num
    have h2 : (2 : ℝ) ^ k ≤ (2 : ℝ) ^ d := pow_le_pow_right₀ (by norm_num) hkd
    have h408 : (408 : ℝ) ^ k ≤ (408 : ℝ) ^ d := pow_le_pow_right₀ (by norm_num) hkd
    calc ∑ i ∈ J_deg, r' i ^ k
        ≤ (2 + (20 : ℝ) ^ d) * (2 : ℝ) ^ k *
            ∑ t ∈ Finset.Icc 1 T.M, ∑ _zs ∈ F_deg t, (reifenbergScale t) ^ k := by
          rw [Finset.mul_sum]; exact hcov.trans (Finset.sum_le_sum heach)
      _ ≤ (2 + (20 : ℝ) ^ d) * (2 : ℝ) ^ k * (408 : ℝ) ^ k :=
          mul_le_mul_of_nonneg_left hsum_deg (by positivity)
      _ ≤ (2 + (20 : ℝ) ^ d) * (2 : ℝ) ^ d * (408 : ℝ) ^ d := by
          gcongr
  have hexc_le : ∑ i ∈ J_exc, r' i ^ k ≤ (1 / 4 : ℝ) * Stot := by
    have hcov : ∑ i ∈ J_exc, r' i ^ k ≤ ∑ t ∈ Finset.Icc 1 T.M, ∑ zs ∈ F_exc t,
        ∑ i ∈ (J.filter (fun i ↦ r' i ≤ reifenbergScale t)).filter
          (fun i ↦ x' i ∈ ball zs (2 * reifenbergScale t)), r' i ^ k := by
      have h1 : ∑ i ∈ J_exc, r' i ^ k ≤
          ∑ i ∈ J_exc, ∑ t ∈ Finset.Icc 1 T.M, ∑ zs ∈ F_exc t,
            if r' i ≤ reifenbergScale t ∧ x' i ∈ ball zs (2 * reifenbergScale t) then r' i ^ k
            else 0 := by
        refine Finset.sum_le_sum fun i hi ↦ ?_
        obtain ⟨t, ht, zs, hzs, hrt, hb⟩ := (Finset.mem_filter.mp hi).2
        have ht1 : r' i ^ k ≤ ∑ zs' ∈ F_exc t,
            if r' i ≤ reifenbergScale t ∧ x' i ∈ ball zs' (2 * reifenbergScale t)
            then r' i ^ k else 0 := by
          have hs := Finset.single_le_sum (s := F_exc t) (a := zs)
            (f := fun zs' ↦ if r' i ≤ reifenbergScale t ∧
              x' i ∈ ball zs' (2 * reifenbergScale t) then r' i ^ k else 0)
            (fun zs' _ ↦ by split_ifs <;> [exact pow_nonneg (hJ' i
              (Finset.mem_of_mem_filter _ hi)).2.1.le k; exact le_rfl]) hzs
          simpa only [hrt, hb, and_self, ↓reduceIte] using hs
        exact ht1.trans (Finset.single_le_sum
          (f := fun t' ↦ ∑ zs' ∈ F_exc t',
            if r' i ≤ reifenbergScale t' ∧ x' i ∈ ball zs' (2 * reifenbergScale t')
            then r' i ^ k else 0)
          (fun t' _ ↦ Finset.sum_nonneg fun zs' _ ↦ by
            split_ifs <;> [exact pow_nonneg (hJ' i (Finset.mem_of_mem_filter _ hi)).2.1.le k;
              exact le_rfl]) ht)
      refine h1.trans ?_
      rw [Finset.sum_comm]; refine Finset.sum_le_sum fun t _ ↦ ?_
      rw [Finset.sum_comm]; refine Finset.sum_le_sum fun zs _ ↦ ?_
      rw [← Finset.sum_filter]
      refine Finset.sum_le_sum_of_subset_of_nonneg (fun i hi ↦ ?_)
        (fun i hi _ ↦ pow_nonneg (hJ' i (Finset.mem_of_mem_filter _
          (Finset.mem_of_mem_filter _ hi))).2.1.le k)
      obtain ⟨hiE, hrt, hb⟩ := Finset.mem_filter.mp hi
      exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
        ⟨Finset.mem_of_mem_filter _ hiE, hrt⟩, hb⟩
    have heach_exc : ∀ t ∈ Finset.Icc 1 T.M, ∑ zs ∈ F_exc t,
        ∑ i ∈ (J.filter (fun i ↦ r' i ≤ reifenbergScale t)).filter
          (fun i ↦ x' i ∈ ball zs (2 * reifenbergScale t)), r' i ^ k ≤
        (2 : ℝ) ^ k * ((129 : ℝ) ^ d * reifenbergIndConst d + (321 : ℝ) ^ d) *
          ∑ _zs ∈ F_exc t, (reifenbergScale t) ^ k := fun t ht ↦ by
      rw [Finset.mul_sum]; refine Finset.sum_le_sum fun zs _ ↦ ?_
      have hs1 : 2 * reifenbergScale t ≤ 1 := by
        have h1 : reifenbergScale t ≤ reifenbergScale 1 :=
          reifenbergScale_le_of_le (Finset.mem_Icc.mp ht).1
        rw [reifenbergScale_succ, reifenbergScale_zero] at h1; linarith only [h1]
      have hsub := subball_mass_le_of_ih hJI hinI hsep hih
        (by have := reifenbergScale_pos t; positivity) hs1
        (K := (J.filter (fun i ↦ r' i ≤ reifenbergScale t)).filter
          (fun i ↦ x' i ∈ ball zs (2 * reifenbergScale t)))
        ((Finset.filter_subset _ _).trans (Finset.filter_subset _ J))
        (fun i hi ↦ ⟨(Finset.mem_filter.mp hi).2, by
          have hri := (Finset.mem_filter.mp (Finset.mem_of_mem_filter _ hi)).2
          dsimp only [r', ρ] at hri; linarith only [hri, reifenbergScale_pos t]⟩)
      rw [mul_pow] at hsub
      have hsame : ∑ i ∈ (J.filter (fun i ↦ r' i ≤ reifenbergScale t)).filter
          (fun i ↦ x' i ∈ ball zs (2 * reifenbergScale t)), r' i ^ k =
          ∑ i ∈ (J.filter (fun i ↦ r' i ≤ reifenbergScale t)).filter
            (fun i ↦ x' i ∈ ball zs (2 * reifenbergScale t)),
            (((1 / 64 : ℝ) ^ a)⁻¹ * r i) ^ k := rfl
      linarith only [hsub, hsame,
        show ((129 : ℝ) ^ d * reifenbergIndConst d + (321 : ℝ) ^ d) *
          ((2 : ℝ) ^ k * (reifenbergScale t) ^ k) =
          (2 : ℝ) ^ k * ((129 : ℝ) ^ d * reifenbergIndConst d + (321 : ℝ) ^ d) *
            (reifenbergScale t) ^ k by ring]
    have hcone_split : (reifenbergConeEps d) ^ 2 *
        ∑ t ∈ Finset.Icc 1 T.M, ∑ _zs ∈ F_exc t, (reifenbergScale t) ^ k ≤
        ((129 : ℝ) ^ d + 4 * (408 : ℝ) ^ d * (257 : ℝ) ^ d) *
          (reifenbergDelta d) ^ 2 * Stot := by
      have hpoint : ∀ t ∈ Finset.Icc 1 T.M, ∀ zs ∈ F_exc t,
          (reifenbergConeEps d) ^ 2 * (reifenbergScale t) ^ k ≤
            (reifenbergScale t) ^ k *
              jonesBetaSq k x' r' (J.filter (fun i ↦ r' i ≤ reifenbergScale t))
                zs (64 * reifenbergScale t) +
            (2 : ℝ) ^ (k + 2) * ∑ j ∈ Finset.range t, (reifenbergScale t) ^ k *
              jonesBetaSq k x' r' (J.filter (fun i ↦ r' i ≤ reifenbergScale j))
                (treeAnc T.par t j zs) (128 * reifenbergScale j) := fun t _ zs hzs ↦ by
        have hgt := (Finset.mem_filter.mp hzs).2
        rw [coneBetaSum_eq, Finset.sum_range_succ] at hgt
        have hlt_sum : ∑ j ∈ Finset.range t,
            jonesBetaSq k x' r' (J.filter (fun i ↦ r' i ≤ reifenbergScale j))
              zs (64 * reifenbergScale j) ≤
            (2 : ℝ) ^ (k + 2) * ∑ j ∈ Finset.range t,
              jonesBetaSq k x' r' (J.filter (fun i ↦ r' i ≤ reifenbergScale j))
                (treeAnc T.par t j zs) (128 * reifenbergScale j) := by
          rw [Finset.mul_sum]; refine Finset.sum_le_sum fun j hj ↦ ?_
          have hjt : j ≤ t := (Finset.mem_range.mp hj).le
          obtain ⟨_, _, hdist⟩ := treeAnc_mem_and_dist T t j hjt zs
            (Finset.mem_of_mem_filter _ hzs)
          have hbsub : ball zs (64 * reifenbergScale j) ⊆
              ball (treeAnc T.par t j zs) (128 * reifenbergScale j) := fun y hy ↦ by
            rw [mem_ball, dist_eq_norm] at hy ⊢
            linarith only [norm_sub_le_norm_sub_add_norm_sub y zs (treeAnc T.par t j zs),
              hy, hdist, sum_reifenbergScale_range_le j t, reifenbergScale_pos j]
          have hbm := jonesBetaSq_ball_mono hkd (x := x') (r := r')
            (J := J.filter (fun i ↦ r' i ≤ reifenbergScale j))
            (by have := reifenbergScale_pos j; positivity)
            (by have := reifenbergScale_pos j; positivity)
            (fun i hi ↦ (hJ' i (Finset.mem_of_mem_filter _ hi)).2.1.le) hbsub
          have hsj : 0 < (64 * reifenbergScale j) ^ (k + 2) := by
            have := reifenbergScale_pos j; positivity
          refine (mul_le_mul_iff_right₀ hsj).mp ?_
          rw [show 128 * reifenbergScale j = 2 * (64 * reifenbergScale j) by ring] at hbm ⊢
          rw [mul_pow 2 (64 * reifenbergScale j)] at hbm
          linarith only [hbm, show (2 : ℝ) ^ (k + 2) * (64 * reifenbergScale j) ^ (k + 2) *
            jonesBetaSq k x' r' (J.filter (fun i ↦ r' i ≤ reifenbergScale j))
              (treeAnc T.par t j zs) (2 * (64 * reifenbergScale j)) =
            (64 * reifenbergScale j) ^ (k + 2) * ((2 : ℝ) ^ (k + 2) *
              jonesBetaSq k x' r' (J.filter (fun i ↦ r' i ≤ reifenbergScale j))
                (treeAnc T.par t j zs) (2 * (64 * reifenbergScale j))) by ring]
        have hstep := mul_le_mul_of_nonneg_left (hgt.le.trans (add_le_add hlt_sum le_rfl))
          (pow_nonneg (reifenbergScale_pos t).le k)
        rw [mul_comm ((reifenbergConeEps d) ^ 2)]
        refine hstep.trans (le_of_eq ?_)
        rw [mul_add, ← mul_assoc, mul_comm ((reifenbergScale t) ^ k) ((2 : ℝ) ^ (k + 2)),
          mul_assoc, Finset.mul_sum]; ring
      have hterm1 : ∑ t ∈ Finset.Icc 1 T.M, ∑ zs ∈ F_exc t, (reifenbergScale t) ^ k *
          jonesBetaSq k x' r' (J.filter (fun i ↦ r' i ≤ reifenbergScale t))
            zs (64 * reifenbergScale t) ≤
          (129 : ℝ) ^ d * (reifenbergDelta d) ^ 2 * Stot := by
        have hsub1 : ∑ t ∈ Finset.Icc 1 T.M, ∑ zs ∈ F_exc t, (reifenbergScale t) ^ k *
            jonesBetaSq k x' r' (J.filter (fun i ↦ r' i ≤ reifenbergScale t))
              zs (64 * reifenbergScale t) ≤
            ∑ m ∈ Finset.range (T.M + 1), ∑ z ∈ T.A m,
              ((2 : ℝ) ^ 6 * reifenbergScale m) ^ k *
              jonesBetaSq k x' r' (J.filter (fun i ↦ r' i ≤ reifenbergScale m))
                z ((2 : ℝ) ^ 6 * reifenbergScale m) := by
          refine (Finset.sum_le_sum fun t _ ↦ Finset.sum_le_sum_of_subset_of_nonneg
            (Finset.filter_subset _ (T.A t)) fun z _ _ ↦ mul_nonneg
              (pow_nonneg (reifenbergScale_pos t).le k)
              (jonesBetaSq_nonneg hkd (by have := reifenbergScale_pos t; positivity)
                (fun i hi ↦ (hJ' i (Finset.mem_of_mem_filter _ hi)).2.1.le))).trans ?_
          refine (Finset.sum_le_sum_of_subset_of_nonneg
            (fun t ht ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_Icc.mp ht).2))
            fun m _ _ ↦ Finset.sum_nonneg fun z _ ↦ mul_nonneg
              (pow_nonneg (reifenbergScale_pos m).le k)
              (jonesBetaSq_nonneg hkd (by have := reifenbergScale_pos m; positivity)
                (fun i hi ↦ (hJ' i (Finset.mem_of_mem_filter _ hi)).2.1.le))).trans ?_
          refine Finset.sum_le_sum fun m _ ↦ Finset.sum_le_sum fun z _ ↦ ?_
          rw [show (2 : ℝ) ^ 6 = 64 by norm_num]
          refine mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (reifenbergScale_pos m).le
            (by linarith only [reifenbergScale_pos m]) k)
            (jonesBetaSq_nonneg hkd (by have := reifenbergScale_pos m; positivity)
              (fun i hi ↦ (hJ' i (Finset.mem_of_mem_filter _ hi)).2.1.le))
        have hbeta6 := sum_sep_beta_le (c := 6) (M := T.M) ha hw hJI hinI hP_nn hP_sum hbeta
          (by omega) T.A (fun m _ ↦ T.hA_sep m) (fun m _ z hz ↦ tree_norm_le_four T m hz)
        rw [show 2 * (2 : ℝ) ^ 6 + 1 = 129 by norm_num] at hbeta6
        exact hsub1.trans hbeta6
      have hterm2 : (2 : ℝ) ^ (k + 2) * ∑ t ∈ Finset.Icc 1 T.M, ∑ zs ∈ F_exc t,
          ∑ j ∈ Finset.range t, (reifenbergScale t) ^ k *
            jonesBetaSq k x' r' (J.filter (fun i ↦ r' i ≤ reifenbergScale j))
              (treeAnc T.par t j zs) (128 * reifenbergScale j) ≤
          4 * (408 : ℝ) ^ d * (257 : ℝ) ^ d * (reifenbergDelta d) ^ 2 * Stot := by
        let G_good : ℕ → Finset (Euc d) := fun j ↦ (T.A j).filter (isGoodCenter k x' r' J j)
        have hreorg : ∑ t ∈ Finset.Icc 1 T.M, ∑ zs ∈ F_exc t, ∑ j ∈ Finset.range t,
            (reifenbergScale t) ^ k *
              jonesBetaSq k x' r' (J.filter (fun i ↦ r' i ≤ reifenbergScale j))
                (treeAnc T.par t j zs) (128 * reifenbergScale j) =
            ∑ j ∈ Finset.range T.M, ∑ u ∈ G_good j,
              jonesBetaSq k x' r' (J.filter (fun i ↦ r' i ≤ reifenbergScale j))
                u (128 * reifenbergScale j) *
              ∑ t ∈ Finset.Icc (j + 1) T.M,
                ∑ _zs ∈ (F_exc t).filter (fun z ↦ treeAnc T.par t j z = u),
                  (reifenbergScale t) ^ k := by
          have hstep_fib : ∀ t ∈ Finset.Icc 1 T.M, ∀ j ∈ Finset.range t,
              ∑ zs ∈ F_exc t, (reifenbergScale t) ^ k *
                jonesBetaSq k x' r' (J.filter (fun i ↦ r' i ≤ reifenbergScale j))
                  (treeAnc T.par t j zs) (128 * reifenbergScale j) =
              ∑ u ∈ G_good j,
                jonesBetaSq k x' r' (J.filter (fun i ↦ r' i ≤ reifenbergScale j))
                  u (128 * reifenbergScale j) *
                ∑ _zs ∈ (F_exc t).filter (fun z ↦ treeAnc T.par t j z = u),
                  (reifenbergScale t) ^ k := fun t _ j hj ↦ by
            have hjt : j < t := Finset.mem_range.mp hj
            rw [← Finset.sum_fiberwise_of_maps_to (g := treeAnc T.par t j) (t := G_good j)
              (fun z hz ↦ by
                obtain ⟨hA, hgd, _⟩ := treeAnc_mem_and_dist T t j hjt.le z
                  (Finset.mem_of_mem_filter _ hz)
                exact Finset.mem_filter.mpr ⟨hA, hgd hjt⟩)]
            refine Finset.sum_congr rfl fun u _ ↦ ?_
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun z hz ↦ ?_
            rw [(Finset.mem_filter.mp hz).2, mul_comm]
          calc ∑ t ∈ Finset.Icc 1 T.M, ∑ zs ∈ F_exc t, ∑ j ∈ Finset.range t,
                (reifenbergScale t) ^ k *
                  jonesBetaSq k x' r' (J.filter (fun i ↦ r' i ≤ reifenbergScale j))
                    (treeAnc T.par t j zs) (128 * reifenbergScale j)
              = ∑ t ∈ Finset.Icc 1 T.M, ∑ j ∈ Finset.range t, ∑ zs ∈ F_exc t,
                  (reifenbergScale t) ^ k *
                    jonesBetaSq k x' r' (J.filter (fun i ↦ r' i ≤ reifenbergScale j))
                      (treeAnc T.par t j zs) (128 * reifenbergScale j) :=
                Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
            _ = ∑ t ∈ Finset.Icc 1 T.M, ∑ j ∈ Finset.range T.M,
                  if j < t then ∑ u ∈ G_good j,
                    jonesBetaSq k x' r' (J.filter (fun i ↦ r' i ≤ reifenbergScale j))
                      u (128 * reifenbergScale j) *
                    ∑ _zs ∈ (F_exc t).filter (fun z ↦ treeAnc T.par t j z = u),
                      (reifenbergScale t) ^ k else 0 := by
                refine Finset.sum_congr rfl fun t ht ↦ ?_
                rw [← Finset.sum_filter]
                have hfeq : (Finset.range T.M).filter (fun j ↦ j < t) = Finset.range t := by
                  ext j; simp only [Finset.mem_filter, Finset.mem_range]
                  have htM := (Finset.mem_Icc.mp ht).2; omega
                rw [hfeq]; exact Finset.sum_congr rfl fun j hj ↦ hstep_fib t ht j hj
            _ = ∑ j ∈ Finset.range T.M, ∑ t ∈ Finset.Icc (j + 1) T.M, ∑ u ∈ G_good j,
                  jonesBetaSq k x' r' (J.filter (fun i ↦ r' i ≤ reifenbergScale j))
                    u (128 * reifenbergScale j) *
                  ∑ _zs ∈ (F_exc t).filter (fun z ↦ treeAnc T.par t j z = u),
                    (reifenbergScale t) ^ k := by
                rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j hj ↦ ?_
                rw [← Finset.sum_filter]
                have hfeq : (Finset.Icc 1 T.M).filter (fun t ↦ j < t) =
                    Finset.Icc (j + 1) T.M := by
                  ext t; simp only [Finset.mem_filter, Finset.mem_Icc]; omega
                rw [hfeq]
            _ = _ := Finset.sum_congr rfl fun j _ ↦ by
                rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun u _ ↦
                  (Finset.mul_sum _ _ _).symm
        rw [hreorg]
        have hstop_each : ∀ j ∈ Finset.range T.M, ∑ u ∈ G_good j,
            jonesBetaSq k x' r' (J.filter (fun i ↦ r' i ≤ reifenbergScale j))
              u (128 * reifenbergScale j) *
            ∑ t ∈ Finset.Icc (j + 1) T.M,
              ∑ _zs ∈ (F_exc t).filter (fun z ↦ treeAnc T.par t j z = u),
                (reifenbergScale t) ^ k ≤
            (204 : ℝ) ^ k * ∑ u ∈ T.A j, ((2 : ℝ) ^ 7 * reifenbergScale j) ^ k *
              jonesBetaSq k x' r' (J.filter (fun i ↦ r' i ≤ reifenbergScale j))
                u ((2 : ℝ) ^ 7 * reifenbergScale j) := fun j _ ↦ by
          have h1 : ∑ u ∈ G_good j,
              jonesBetaSq k x' r' (J.filter (fun i ↦ r' i ≤ reifenbergScale j))
                u (128 * reifenbergScale j) *
              ∑ t ∈ Finset.Icc (j + 1) T.M,
                ∑ _zs ∈ (F_exc t).filter (fun z ↦ treeAnc T.par t j z = u),
                  (reifenbergScale t) ^ k ≤
              (204 : ℝ) ^ k * ∑ u ∈ G_good j, (reifenbergScale j) ^ k *
                jonesBetaSq k x' r' (J.filter (fun i ↦ r' i ≤ reifenbergScale j))
                  u (128 * reifenbergScale j) := by
            rw [Finset.mul_sum]; refine Finset.sum_le_sum fun u hu ↦ ?_
            have hst := sum_stopped_pow_le hk1 hkd (fun i hi ↦ (hJ' i hi).2.1.le) T
              (Finset.mem_of_mem_filter _ hu) (Finset.mem_filter.mp hu).2 F_exc
              fun t _ _ z hz ↦ ⟨Finset.mem_of_mem_filter _ hz,
                fun hg ↦ not_lt.mpr (isGoodCenter_iff.mp hg).2 (Finset.mem_filter.mp hz).2⟩
            have hbnn := jonesBetaSq_nonneg hkd (x := x') (r := r')
              (J := J.filter (fun i ↦ r' i ≤ reifenbergScale j)) (z := u)
              (s := 128 * reifenbergScale j)
              (by have := reifenbergScale_pos j; positivity)
              (fun i hi ↦ (hJ' i (Finset.mem_of_mem_filter _ hi)).2.1.le)
            have hm := mul_le_mul_of_nonneg_left hst hbnn
            linarith only [hm, show jonesBetaSq k x' r'
              (J.filter (fun i ↦ r' i ≤ reifenbergScale j)) u (128 * reifenbergScale j) *
              ((204 : ℝ) ^ k * (reifenbergScale j) ^ k) =
              (204 : ℝ) ^ k * ((reifenbergScale j) ^ k *
                jonesBetaSq k x' r' (J.filter (fun i ↦ r' i ≤ reifenbergScale j))
                  u (128 * reifenbergScale j)) by ring]
          refine h1.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
          refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ (T.A j))
            fun u _ _ ↦ mul_nonneg (pow_nonneg (reifenbergScale_pos j).le k)
              (jonesBetaSq_nonneg hkd (by have := reifenbergScale_pos j; positivity)
                (fun i hi ↦ (hJ' i (Finset.mem_of_mem_filter _ hi)).2.1.le))).trans ?_
          refine Finset.sum_le_sum fun u _ ↦ ?_
          rw [show (2 : ℝ) ^ 7 = 128 by norm_num]
          exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (reifenbergScale_pos j).le
            (by linarith only [reifenbergScale_pos j]) k)
            (jonesBetaSq_nonneg hkd (by have := reifenbergScale_pos j; positivity)
              (fun i hi ↦ (hJ' i (Finset.mem_of_mem_filter _ hi)).2.1.le))
        have hbeta7 := sum_sep_beta_le (c := 7) (M := T.M) ha hw hJI hinI hP_nn hP_sum hbeta
          le_rfl T.A (fun m _ ↦ T.hA_sep m) (fun m _ z hz ↦ tree_norm_le_four T m hz)
        rw [show 2 * (2 : ℝ) ^ 7 + 1 = 257 by norm_num] at hbeta7
        have hsum_sub : ∑ j ∈ Finset.range T.M, ∑ u ∈ T.A j,
            ((2 : ℝ) ^ 7 * reifenbergScale j) ^ k *
              jonesBetaSq k x' r' (J.filter (fun i ↦ r' i ≤ reifenbergScale j))
                u ((2 : ℝ) ^ 7 * reifenbergScale j) ≤
            (257 : ℝ) ^ d * (reifenbergDelta d) ^ 2 * Stot :=
          (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.le_succ T.M))
            fun m _ _ ↦ Finset.sum_nonneg fun z _ ↦ mul_nonneg
              (by have := reifenbergScale_pos m; positivity)
              (jonesBetaSq_nonneg hkd (by have := reifenbergScale_pos m; positivity)
                (fun i hi ↦ (hJ' i (Finset.mem_of_mem_filter _ hi)).2.1.le))).trans hbeta7
        have h408 : (2 : ℝ) ^ (k + 2) * (204 : ℝ) ^ k ≤ 4 * (408 : ℝ) ^ d := by
          have heq : (2 : ℝ) ^ (k + 2) * (204 : ℝ) ^ k = 4 * (408 : ℝ) ^ k := by
            rw [pow_add, show (2 : ℝ) ^ 2 = 4 by norm_num, mul_comm ((2 : ℝ) ^ k) 4, mul_assoc,
              ← mul_pow]; norm_num
          rw [heq]; gcongr; norm_num
        have hle : ∑ j ∈ Finset.range T.M, ∑ u ∈ G_good j,
            jonesBetaSq k x' r' (J.filter (fun i ↦ r' i ≤ reifenbergScale j))
              u (128 * reifenbergScale j) *
            ∑ t ∈ Finset.Icc (j + 1) T.M,
              ∑ _zs ∈ (F_exc t).filter (fun z ↦ treeAnc T.par t j z = u),
                (reifenbergScale t) ^ k ≤
            (204 : ℝ) ^ k * ((257 : ℝ) ^ d * (reifenbergDelta d) ^ 2 * Stot) :=
          (Finset.sum_le_sum hstop_each).trans
            ((le_of_eq (Finset.mul_sum _ _ _).symm).trans
              (mul_le_mul_of_nonneg_left hsum_sub (by positivity)))
        have hle2 := mul_le_mul_of_nonneg_left hle
          (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (k + 2))
        have hle3 := mul_le_mul_of_nonneg_right h408
          (by positivity : 0 ≤ (257 : ℝ) ^ d * (reifenbergDelta d) ^ 2 * Stot)
        linarith only [hle2, hle3,
          show (2 : ℝ) ^ (k + 2) * ((204 : ℝ) ^ k * ((257 : ℝ) ^ d * (reifenbergDelta d) ^ 2 *
            Stot)) = ((2 : ℝ) ^ (k + 2) * (204 : ℝ) ^ k) * ((257 : ℝ) ^ d *
            (reifenbergDelta d) ^ 2 * Stot) by ring,
          show 4 * (408 : ℝ) ^ d * ((257 : ℝ) ^ d * (reifenbergDelta d) ^ 2 * Stot) =
            4 * (408 : ℝ) ^ d * (257 : ℝ) ^ d * (reifenbergDelta d) ^ 2 * Stot by ring]
      have hsum_pt : (reifenbergConeEps d) ^ 2 *
          ∑ t ∈ Finset.Icc 1 T.M, ∑ _zs ∈ F_exc t, (reifenbergScale t) ^ k ≤
          (∑ t ∈ Finset.Icc 1 T.M, ∑ zs ∈ F_exc t, (reifenbergScale t) ^ k *
            jonesBetaSq k x' r' (J.filter (fun i ↦ r' i ≤ reifenbergScale t))
              zs (64 * reifenbergScale t)) +
          (2 : ℝ) ^ (k + 2) * ∑ t ∈ Finset.Icc 1 T.M, ∑ zs ∈ F_exc t,
            ∑ j ∈ Finset.range t, (reifenbergScale t) ^ k *
              jonesBetaSq k x' r' (J.filter (fun i ↦ r' i ≤ reifenbergScale j))
                (treeAnc T.par t j zs) (128 * reifenbergScale j) := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun t ht ↦ ?_
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_le_sum fun zs hzs ↦ hpoint t ht zs hzs
      linarith only [hsum_pt, hterm1, hterm2]
    have hε : 0 < (reifenbergConeEps d) ^ 2 := sq_pos_of_pos (reifenbergConeEps_pos d)
    have hsum_exc : ∑ t ∈ Finset.Icc 1 T.M, ∑ _zs ∈ F_exc t, (reifenbergScale t) ^ k ≤
        ((129 : ℝ) ^ d + 4 * (408 : ℝ) ^ d * (257 : ℝ) ^ d) / (reifenbergConeEps d) ^ 2 *
          (reifenbergDelta d) ^ 2 * Stot := by
      have hm := mul_le_mul_of_nonneg_left hcone_split (inv_pos.mpr hε).le
      rw [← mul_assoc, inv_mul_cancel₀ hε.ne', one_mul] at hm
      have heq : ((reifenbergConeEps d) ^ 2)⁻¹ *
          (((129 : ℝ) ^ d + 4 * (408 : ℝ) ^ d * (257 : ℝ) ^ d) *
            (reifenbergDelta d) ^ 2 * Stot) =
          ((129 : ℝ) ^ d + 4 * (408 : ℝ) ^ d * (257 : ℝ) ^ d) / (reifenbergConeEps d) ^ 2 *
            (reifenbergDelta d) ^ 2 * Stot := by ring
      linarith only [hm, heq]
    have hMnn : 0 ≤ (129 : ℝ) ^ d * reifenbergIndConst d + (321 : ℝ) ^ d := by
      have := reifenbergIndConst_pos d; positivity
    have h2kd : (2 : ℝ) ^ k ≤ (2 : ℝ) ^ d := pow_le_pow_right₀ (by norm_num) hkd
    have hmain : ∑ i ∈ J_exc, r' i ^ k ≤
        (2 : ℝ) ^ d * ((129 : ℝ) ^ d * reifenbergIndConst d + (321 : ℝ) ^ d) *
          (((129 : ℝ) ^ d + 4 * (408 : ℝ) ^ d * (257 : ℝ) ^ d) / (reifenbergConeEps d) ^ 2 *
            (reifenbergDelta d) ^ 2 * Stot) :=
      hcov.trans ((Finset.sum_le_sum heach_exc).trans
        ((le_of_eq (Finset.mul_sum _ _ _).symm).trans
          ((mul_le_mul_of_nonneg_left hsum_exc (by positivity)).trans
            (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h2kd hMnn) (by positivity)))))
    have hbd := (reifenbergDelta_bounds d).2.2
    calc ∑ i ∈ J_exc, r' i ^ k
        ≤ ((2 : ℝ) ^ d * ((129 : ℝ) ^ d * reifenbergIndConst d + (321 : ℝ) ^ d) *
            ((129 : ℝ) ^ d + 4 * (408 : ℝ) ^ d * (257 : ℝ) ^ d) / (reifenbergConeEps d) ^ 2 *
              (reifenbergDelta d) ^ 2) * Stot := by
          have heq : (2 : ℝ) ^ d * ((129 : ℝ) ^ d * reifenbergIndConst d + (321 : ℝ) ^ d) *
              (((129 : ℝ) ^ d + 4 * (408 : ℝ) ^ d * (257 : ℝ) ^ d) /
                (reifenbergConeEps d) ^ 2 * (reifenbergDelta d) ^ 2 * Stot) =
              ((2 : ℝ) ^ d * ((129 : ℝ) ^ d * reifenbergIndConst d + (321 : ℝ) ^ d) *
                ((129 : ℝ) ^ d + 4 * (408 : ℝ) ^ d * (257 : ℝ) ^ d) /
                (reifenbergConeEps d) ^ 2 * (reifenbergDelta d) ^ 2) * Stot := by ring
          linarith only [hmain, heq]
      _ ≤ (1 / 4 : ℝ) * Stot := mul_le_mul_of_nonneg_right hbd hStot_nn
  rw [reifenbergIndConst_eq]
  linarith only [hpart, hgood_le, hoff_le, hdeg_le, hexc_le]

/-! ### Normalized and General Discrete Reifenberg Packing Theorems -/

private lemma discrete_reifenberg_normalized {d k n : ℕ} (hk1 : 1 ≤ k) (hkd : k ≤ d)
    (x : Fin n → Euc d) (r : Fin n → ℝ) (I : Finset (Fin n))
    (hI : ∀ i ∈ I, x i ∈ ball (0 : Euc d) 1 ∧ 0 < r i ∧ r i ≤ 1)
    (hsep : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → r i / 5 + r j / 5 ≤ ‖x i - x j‖)
    (P : Fin n → ℕ → ℝ) (hP_nn : ∀ i ∈ I, ∀ ℓ, 0 ≤ P i ℓ)
    (hP_sum : ∀ i ∈ I, ∀ L : ℕ,
      ∑ ℓ ∈ (Finset.Icc 1 L).filter (fun ℓ ↦ r i ≤ (1 / 2 : ℝ) ^ ℓ), P i ℓ ≤
        (reifenbergDelta d) ^ 2)
    (hbeta : ∀ z ∈ ball (0 : Euc d) 4, ∀ ℓ : ℕ, 1 ≤ ℓ →
      ∀ K ⊆ I.filter (fun i ↦ r i ≤ (1 / 2 : ℝ) ^ ℓ),
        jonesBetaSq k x r K z ((1 / 2 : ℝ) ^ ℓ) ≤ ((1 / 2 : ℝ) ^ ℓ)⁻¹ ^ k *
          ∑ i ∈ K, (ball z ((1 / 2 : ℝ) ^ ℓ)).indicator
            (fun _ ↦ r i ^ k * P i ℓ) (x i)) :
    ∑ i ∈ I, r i ^ k ≤ reifenbergPackConst d := by
  classical
  have hinI : ∀ i ∈ I, x i ∈ ball (0 : Euc d) 1 ∧ 0 < r i :=
    fun i hi ↦ ⟨(hI i hi).1, (hI i hi).2.1⟩
  have hA_ex : ∃ A : ℕ, ∀ i ∈ I, (1 / 64 : ℝ) ^ A < r i := by
    by_cases hne : I.Nonempty
    · obtain ⟨i₀, hi₀, hmin⟩ := I.exists_min_image r hne
      obtain ⟨A, hA⟩ :=
        exists_pow_lt_of_lt_one (hI i₀ hi₀).2.1 (by norm_num : (1 / 64 : ℝ) < 1)
      exact ⟨A, fun i hi ↦ lt_of_lt_of_le hA (hmin i hi)⟩
    · exact ⟨2, fun i hi ↦ absurd ⟨i, hi⟩ hne⟩
  obtain ⟨A, hA⟩ := hA_ex
  have hdown : ∀ m : ℕ, ∀ a : ℕ, 2 ≤ a → A ≤ a + m →
      ∀ w ∈ ball (0 : Euc d) 1, ∀ K ⊆ I,
        (∀ i ∈ K, x i ∈ ball w ((1 / 64 : ℝ) ^ a) ∧ r i ≤ (1 / 64 : ℝ) ^ a) →
        ∑ i ∈ K, r i ^ k ≤ reifenbergIndConst d * ((1 / 64 : ℝ) ^ a) ^ k := by
    intro m; induction m with
    | zero =>
      intro a _ hAa _ _ K hKI hK
      have hK0 : K = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun i hi ↦ by
        have h1 : (1 / 64 : ℝ) ^ a ≤ (1 / 64 : ℝ) ^ A :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
        linarith only [(hK i hi).2, h1, hA i (hKI hi)]
      rw [hK0, Finset.sum_empty]; have := reifenbergIndConst_pos d; positivity
    | succ m ih =>
      intro a ha hAa w hw K hKI hK
      exact induction_step hk1 hkd ha hw hKI hinI hsep hP_nn hP_sum hbeta
        (fun b hb ↦ ih b (by omega) (by omega)) hK
  have hscale2 := hdown A 2 le_rfl (by omega)
  let I_lg := I.filter (fun i ↦ (1 / 64 : ℝ) ^ 2 < r i)
  let I_sm := I.filter (fun i ↦ r i ≤ (1 / 64 : ℝ) ^ 2)
  have hsplit : ∑ i ∈ I, r i ^ k = (∑ i ∈ I_lg, r i ^ k) + ∑ i ∈ I_sm, r i ^ k := by
    rw [← Finset.sum_filter_add_sum_filter_not I (fun i ↦ (1 / 64 : ℝ) ^ 2 < r i)]
    congr 1; exact Finset.sum_congr (by ext i; simp [I_sm]) (fun _ _ ↦ rfl)
  have hlg : ∑ i ∈ I_lg, r i ^ k ≤ (20481 : ℝ) ^ d := by
    have hinj : Set.InjOn x (I_lg : Set (Fin n)) := fun i hi j hj heq ↦ by
      by_contra hne
      have hd := hsep i (Finset.mem_of_mem_filter _ hi) j (Finset.mem_of_mem_filter _ hj) hne
      rw [heq, sub_self, norm_zero] at hd
      linarith only [hd, (Finset.mem_filter.mp hi).2, (Finset.mem_filter.mp hj).2]
    have hcard : (I_lg.card : ℝ) ≤ (20481 : ℝ) ^ d := by
      rw [← Finset.card_image_of_injOn hinj]
      have h1 := card_separated_in_ball_le (Z := I_lg.image x) (y := 0) (r := 1 / 10240) (R := 1)
        (by norm_num) (by norm_num)
        (fun z₁ hz₁ z₂ hz₂ hne ↦ by
          rcases Finset.mem_image.mp hz₁ with ⟨i, hi, rfl⟩
          rcases Finset.mem_image.mp hz₂ with ⟨j, hj, rfl⟩
          have hd := hsep i (Finset.mem_of_mem_filter _ hi) j (Finset.mem_of_mem_filter _ hj)
            (fun h ↦ hne (congrArg x h))
          linarith only [hd, (Finset.mem_filter.mp hi).2, (Finset.mem_filter.mp hj).2])
        (fun z hz ↦ by
          rcases Finset.mem_image.mp hz with ⟨i, hi, rfl⟩; rw [zero_sub, norm_neg]
          simpa only [mem_ball, dist_zero_right] using (hI i (Finset.mem_of_mem_filter _ hi)).1)
      norm_num at h1; exact h1
    have hsum : ∑ i ∈ I_lg, r i ^ k ≤ (I_lg.card : ℝ) * 1 := by
      rw [← nsmul_eq_mul, ← Finset.sum_const]
      exact Finset.sum_le_sum fun i hi ↦ pow_le_one₀
        (hI i (Finset.mem_of_mem_filter _ hi)).2.1.le (hI i (Finset.mem_of_mem_filter _ hi)).2.2
    linarith only [hsum, hcard]
  have hsm : ∑ i ∈ I_sm, r i ^ k ≤ (8193 : ℝ) ^ d * reifenbergIndConst d := by
    obtain ⟨C, hCS, hCsep, hCcov⟩ := exists_maximal_separated_subset (I_sm.image x)
      (by norm_num : (0 : ℝ) < (1 / 64 : ℝ) ^ 2)
    have hC_card : (C.card : ℝ) ≤ (8193 : ℝ) ^ d := by
      have h1 := card_separated_in_ball_le (Z := C) (y := 0) (r := (1 / 64 : ℝ) ^ 2) (R := 1)
        (by norm_num) (by norm_num) hCsep fun v hv ↦ by
          rcases Finset.mem_image.mp (hCS hv) with ⟨i, hi, rfl⟩; rw [zero_sub, norm_neg]
          simpa only [mem_ball, dist_zero_right] using (hI i (Finset.mem_of_mem_filter _ hi)).1
      norm_num at h1; exact h1
    have hcov : ∑ i ∈ I_sm, r i ^ k ≤
        ∑ v ∈ C,
          ∑ i ∈ I_sm.filter (fun i ↦ x i ∈ ball v ((1 / 64 : ℝ) ^ 2)), r i ^ k := by
      have h1 := discreteMass_biUnion_le (k := k) (x := x) (r := r) (J := I_sm) (A := C)
        (F := fun v ↦ ball v ((1 / 64 : ℝ) ^ 2)) fun i hi ↦
          (hI i (Finset.mem_of_mem_filter _ hi)).2.1.le
      have h2 : ∑ i ∈ I_sm, r i ^ k =
          discreteMass k x r I_sm (⋃ v ∈ (C : Set _), ball v ((1 / 64 : ℝ) ^ 2)) := by
        rw [discreteMass_eq_sum_filter]; refine (Finset.sum_congr ?_ (fun _ _ ↦ rfl)).symm
        ext i; simp only [Finset.mem_filter, Set.mem_iUnion, exists_prop, and_iff_left_iff_imp]
        intro hi; obtain ⟨v, hv, hlt⟩ := hCcov (x i) (Finset.mem_image_of_mem x hi)
        exact ⟨v, hv, by simpa only [mem_ball, dist_eq_norm] using hlt⟩
      rw [h2]; exact h1.trans (le_of_eq (Finset.sum_congr rfl fun v _ ↦
        discreteMass_eq_sum_filter x r I_sm (ball v ((1 / 64 : ℝ) ^ 2))))
    have heach : ∀ v ∈ C,
        ∑ i ∈ I_sm.filter (fun i ↦ x i ∈ ball v ((1 / 64 : ℝ) ^ 2)), r i ^ k ≤
          reifenbergIndConst d := fun v hv ↦ by
      rcases Finset.mem_image.mp (hCS hv) with ⟨i₀, hi₀, rfl⟩
      have h1 := hscale2 (x i₀) (hI i₀ (Finset.mem_of_mem_filter _ hi₀)).1 _
        ((Finset.filter_subset _ _).trans (Finset.filter_subset _ I))
        fun i hi ↦ ⟨(Finset.mem_filter.mp hi).2,
          (Finset.mem_filter.mp (Finset.mem_of_mem_filter _ hi)).2⟩
      exact h1.trans (by
        simpa only [mul_one] using mul_le_mul_of_nonneg_left
          (pow_le_one₀ (by norm_num) (by norm_num : (1 / 64 : ℝ) ^ 2 ≤ 1))
          (reifenbergIndConst_pos d).le)
    have hsum := hcov.trans (Finset.sum_le_sum heach)
    rw [Finset.sum_const, nsmul_eq_mul] at hsum
    exact hsum.trans (mul_le_mul_of_nonneg_right hC_card (reifenbergIndConst_pos d).le)
  rw [reifenbergPackConst_eq]; linarith only [hsplit, hlg, hsm]

/-- Discrete Reifenberg packing theorem: for `1 ≤ k ≤ d`, a family of `r_i / 5`-separated balls
in `ball x₀ R` with `r_i ≤ R` satisfying a Carleson `β²` packing bound with threshold
`reifenbergDelta d` has total `k`-dimensional mass at most `reifenbergPackConst d * R ^ k`. -/
theorem discrete_reifenberg_packing {d k n : ℕ} (hk1 : 1 ≤ k) (hkd : k ≤ d)
    (x : Fin n → EuclideanSpace ℝ (Fin d)) (r : Fin n → ℝ)
    (I : Finset (Fin n)) (x₀ : EuclideanSpace ℝ (Fin d)) (R : ℝ)
    (hR : 0 < R)
    (hI : ∀ i ∈ I, x i ∈ ball x₀ R ∧ 0 < r i ∧ r i ≤ R)
    (hsep : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → r i / 5 + r j / 5 ≤ ‖x i - x j‖)
    (P : Fin n → ℕ → ℝ)
    (hP_nn : ∀ i ∈ I, ∀ ℓ, 0 ≤ P i ℓ)
    (hP_sum : ∀ i ∈ I, ∀ L : ℕ,
      ∑ ℓ ∈ (Finset.Icc 1 L).filter (fun ℓ ↦ r i ≤ (1 / 2 : ℝ) ^ ℓ * R), P i ℓ ≤
        (reifenbergDelta d) ^ 2)
    (hbeta : ∀ z ∈ ball x₀ (4 * R), ∀ ℓ : ℕ, 1 ≤ ℓ →
      ∀ J ⊆ I.filter (fun i ↦ r i ≤ (1 / 2 : ℝ) ^ ℓ * R),
        jonesBetaSq k x r J z ((1 / 2 : ℝ) ^ ℓ * R) ≤
          ((1 / 2 : ℝ) ^ ℓ * R)⁻¹ ^ k *
            ∑ i ∈ J, (ball z ((1 / 2 : ℝ) ^ ℓ * R)).indicator
              (fun _ ↦ r i ^ k * P i ℓ) (x i)) :
    ∑ i ∈ I, r i ^ k ≤ reifenbergPackConst d * R ^ k := by
  let x' : Fin n → Euc d := fun i ↦ R⁻¹ • (x i - x₀)
  let r' : Fin n → ℝ := fun i ↦ R⁻¹ * r i
  have hr_iff : ∀ i ℓ, r' i ≤ (1 / 2 : ℝ) ^ ℓ ↔ r i ≤ (1 / 2 : ℝ) ^ ℓ * R := by
    intro i ℓ; dsimp only [r']; constructor <;> intro h
    · have hm := mul_le_mul_of_nonneg_left h hR.le
      rw [← mul_assoc, mul_inv_cancel₀ hR.ne', one_mul, mul_comm] at hm; exact hm
    · have hm := mul_le_mul_of_nonneg_left h (inv_pos.mpr hR).le
      rwa [mul_comm ((1 / 2 : ℝ) ^ ℓ) R, ← mul_assoc, inv_mul_cancel₀ hR.ne', one_mul] at hm
  have hnorm := discrete_reifenberg_normalized hk1 hkd x' r' I
    (fun i hi ↦ by
      obtain ⟨hxi, hri_pos, hri_le⟩ := hI i hi; rw [mem_ball, dist_eq_norm] at hxi
      refine ⟨?_, mul_pos (inv_pos.mpr hR) hri_pos, ?_⟩
      · rw [mem_ball, dist_zero_right]; dsimp only [x']
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hR)]
        have hm := mul_lt_mul_of_pos_left hxi (inv_pos.mpr hR)
        rwa [inv_mul_cancel₀ hR.ne'] at hm
      · have hm := mul_le_mul_of_nonneg_left hri_le (inv_pos.mpr hR).le
        rwa [inv_mul_cancel₀ hR.ne'] at hm)
    (fun i hi j hj hne ↦ by
      rw [norm_inv_smul_sub hR]
      have hm := mul_le_mul_of_nonneg_left (hsep i hi j hj hne) (inv_pos.mpr hR).le
      dsimp only [r']; linarith only [hm])
    P hP_nn
    (fun i hi L ↦ by
      have hfeq : (Finset.Icc 1 L).filter (fun ℓ ↦ r' i ≤ (1 / 2 : ℝ) ^ ℓ) =
          (Finset.Icc 1 L).filter (fun ℓ ↦ r i ≤ (1 / 2 : ℝ) ^ ℓ * R) := by
        ext ℓ; simp only [Finset.mem_filter, hr_iff]
      rw [hfeq]; exact hP_sum i hi L)
    (fun z hz ℓ hℓ K hK ↦ by
      have hz_orig : x₀ + R • z ∈ ball x₀ (4 * R) := by
        rw [mem_ball, dist_zero_right] at hz; rw [mem_ball, dist_eq_norm, add_sub_cancel_left,
          norm_smul, Real.norm_eq_abs, abs_of_pos hR, mul_comm 4 R]
        exact mul_lt_mul_of_pos_left hz hR
      have hK_orig : K ⊆ I.filter (fun i ↦ r i ≤ (1 / 2 : ℝ) ^ ℓ * R) := fun i hi ↦ by
        have h1 := hK hi; simp only [Finset.mem_filter] at h1 ⊢
        exact ⟨h1.1, (hr_iff i ℓ).mp h1.2⟩
      have hres := jonesBetaSq_rescale (k := k) x r K x₀ (x₀ + R • z) (a := R)
        (s := (1 / 2 : ℝ) ^ ℓ) hR
      rw [show R⁻¹ • (x₀ + R • z - x₀) = z by
        rw [add_sub_cancel_left, smul_smul, inv_mul_cancel₀ hR.ne', one_smul],
        mul_comm R ((1 / 2 : ℝ) ^ ℓ)] at hres
      rw [hres]
      refine (hbeta (x₀ + R • z) hz_orig ℓ hℓ K hK_orig).trans (le_of_eq ?_)
      rw [mul_inv, mul_pow, mul_assoc, Finset.mul_sum]; congr 1
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hmem : x i ∈ ball (x₀ + R • z) ((1 / 2 : ℝ) ^ ℓ * R) ↔
          x' i ∈ ball z ((1 / 2 : ℝ) ^ ℓ) := by
        rw [mem_ball, mem_ball, dist_eq_norm, dist_eq_norm,
          show x i - (x₀ + R • z) = R • (x' i - z) by
            dsimp only [x']; rw [smul_sub, smul_smul, mul_inv_cancel₀ hR.ne', one_smul]; abel,
          norm_smul, Real.norm_eq_abs, abs_of_pos hR, mul_comm ((1 / 2 : ℝ) ^ ℓ) R]
        exact mul_lt_mul_iff_right₀ hR
      by_cases hi : x' i ∈ ball z ((1 / 2 : ℝ) ^ ℓ)
      · rw [Set.indicator_of_mem (hmem.mpr hi), Set.indicator_of_mem hi]; dsimp only [r']
        rw [mul_pow]; ring
      · rw [Set.indicator_of_notMem (fun h ↦ hi (hmem.mp h)), Set.indicator_of_notMem hi,
          mul_zero])
  have hsc : ∑ i ∈ I, r i ^ k = R ^ k * ∑ i ∈ I, r' i ^ k := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    dsimp only [r']; rw [← mul_pow, ← mul_assoc, mul_inv_cancel₀ hR.ne', one_mul]
  rw [hsc, mul_comm (reifenbergPackConst d)]
  exact mul_le_mul_of_nonneg_left hnorm (by positivity)

end
