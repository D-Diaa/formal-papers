module

public import PaperLib.Probability.JumpDirichletHeatKernel.ChainLower

/-!
# Same-Component Far-Field Lower Bound on Quasiconvex $C^{1,\eta}$ Open Sets

This module establishes the second clause of `ProbabilityTheory.SatisfiesKimKimBoundaryBounds`
(the far-field same-component small-time Dirichlet heat-kernel lower bound for $\beta > 1$ on
$q_1$-quasiconvex connected components of $C^{1,\eta}$ open sets).

## Main results

* `exists_c1Holder_quasiconvex_lower`: same-component far-field lower bound for all $\beta > 1$
  (both $1 < \beta < \infty$ and $\beta = \infty$).
-/

@[expose] public section

open scoped ENNReal NNReal RealInnerProductSpace Topology
open MeasureTheory Set Filter PaperLib.ProbabilityTheory

namespace ProbabilityTheory

/-! ### 3. Elementary Real Power-Versus-Exponential Auxiliaries -/

section QuasiconvexLowerAux

private lemma rpow_le_const_mul_exp {q u : ℝ} (hq : 0 < q) (hu : 0 ≤ u) :
    u ^ q ≤ q ^ q * Real.exp u := by
  have hlin : u / q ≤ Real.exp (u / q) := by linarith [Real.add_one_le_exp (u / q)]
  have hpow : (u / q) ^ q ≤ (Real.exp (u / q)) ^ q :=
    Real.rpow_le_rpow (div_nonneg hu hq.le) hlin hq.le
  rw [Real.div_rpow hu hq.le, div_le_iff₀ (Real.rpow_pos_of_pos hq q),
    ← Real.exp_mul, div_mul_cancel₀ u hq.ne'] at hpow
  linarith

private lemma rpow_neg_ge_const_mul_exp_neg {q u : ℝ} (hq : 0 < q) (hu : 0 < u) :
    q ^ (-q) * Real.exp (-u) ≤ u ^ (-q) := by
  have h1 := rpow_le_const_mul_exp hq hu.le
  have hpos_lhs : 0 < u ^ q := Real.rpow_pos_of_pos hu q
  have hpos_rhs : 0 < q ^ q * Real.exp u := mul_pos (Real.rpow_pos_of_pos hq q) (Real.exp_pos u)
  have hinv := (inv_le_inv₀ hpos_rhs hpos_lhs).mpr h1
  rw [mul_inv, ← Real.rpow_neg hq.le, ← Real.exp_neg, ← Real.rpow_neg hu.le] at hinv
  exact hinv

private lemma rpow_neg_dim_ge_T_mul_tau {d : ℕ} {α T τ : ℝ} (hα : 0 < α)
    (hτ_pos : 0 < τ) (hτ_leT : τ ≤ T) :
    T ^ (-(1 + (d : ℝ) / α)) * τ ≤ τ ^ (-(d : ℝ) / α) := by
  have hτ_split : τ ^ (-(d : ℝ) / α) = τ ^ (-(1 + (d : ℝ) / α)) * τ := by
    calc τ ^ (-(d : ℝ) / α)
        = τ ^ (-(1 + (d : ℝ) / α) + 1) := by congr 1; ring
      _ = τ ^ (-(1 + (d : ℝ) / α)) * τ ^ (1 : ℝ) := Real.rpow_add hτ_pos _ _
      _ = τ ^ (-(1 + (d : ℝ) / α)) * τ := by rw [Real.rpow_one]
  have hexp_np : -(1 + (d : ℝ) / α) ≤ 0 := by
    have : (0 : ℝ) ≤ (d : ℝ) / α := by positivity
    linarith
  rw [hτ_split]
  exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_nonpos hτ_pos hτ_leT hexp_np) hτ_pos.le

end QuasiconvexLowerAux

/-! ### 4. Same-Component Far-Field Lower Bound ($\beta > 1$) -/

section QuasiconvexFarFieldLower

variable {d : ℕ} {β : ℝ≥0∞} {α : ℝ} {ψ : ℝ → ℝ}
variable {κ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
variable {p : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
variable {pD : Set (EuclideanSpace ℝ (Fin d)) → ℝ →
  EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}

/-- Interior chaining helper on a $q_1$-quasiconvex connected component of a $C^{1,\eta}$ open set,
producing an $m$-step lower bound on $p_D(t - 2 s, u, v)$ for localized points $u \in A_x$,
$v \in A_y$. -/
private lemma c1Holder_quasiconvex_chain_interior
    (hsys : IsJumpHuntHeatKernel β α ψ κ p pD)
    {η r₀ Λ₀ q₁ T K ε s_max c_step : ℝ}
    (hr₀ : 0 < r₀) (hΛ₀ : 0 < Λ₀) (hq₁ : 1 ≤ q₁)
    (hK_pos : 0 < K) (hε_pos : 0 < ε) (hs_max_pos : 0 < s_max)
    (hK_smax : K * s_max ^ α⁻¹ ≤ min (corkscrewConst Λ₀ * r₀ / 2) (1 / 16))
    (hε_smax : ε * s_max ^ α⁻¹ ≤
      corkscrewConst Λ₀ * min (corkscrewConst Λ₀ * r₀ / 2) (1 / 24) / 2)
    (hstep_sc : ∀ {D : Set (EuclideanSpace ℝ (Fin d))}, IsOpen D →
      ∀ {r : ℝ}, 0 < r → r ≤ 1 →
      ∀ {t : ℝ}, t ∈ Ioc 0 (max (3 * ε ^ (-α)) (T / (ε * s_max ^ α⁻¹) ^ α) * r ^ α) →
      ∀ {u v : EuclideanSpace ℝ (Fin d)},
        Metric.ball u r ⊆ D → Metric.ball v r ⊆ D →
        ∀ {R_bd : ℝ}, 0 < R_bd → ‖u - v‖ ≤ R_bd →
          c_step * min (t ^ (-(d : ℝ) / α))
            (t * stableLikeRadialProfile β d α ψ (R_bd + r / 2)) ≤ pD D t u v)
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : IsC1HolderOpenSet η r₀ Λ₀ D) (hDc : Dᶜ.Nonempty)
    (hqc : ∀ z ∈ D, IsMetricQuasiconvex q₁ (connectedComponentIn D z))
    {t : ℝ} (ht : t ∈ Ioc 0 T) {x : EuclideanSpace ℝ (Fin d)} (hxD : x ∈ D)
    {y : EuclideanSpace ℝ (Fin d)} (hy_comp : y ∈ connectedComponentIn D x)
    (hfar : (4 / 5 : ℝ) ≤ ‖x - y‖) {m : ℕ} (hm : 1 ≤ m)
    {M_step : ℝ} (hM_nn : 0 ≤ M_step)
    (hM_le : M_step ≤ c_step *
      min (((t - 2 * min (t / 3) s_max) / (m : ℝ)) ^ (-(d : ℝ) / α))
        (((t - 2 * min (t / 3) s_max) / (m : ℝ)) * stableLikeRadialProfile β d α ψ
          (q₁ * ((5 / 4 : ℝ) * ‖x - y‖) / (m : ℝ) +
            3 * min (corkscrewConst Λ₀ * r₀ / 2) (1 / 24) +
            2 * (corkscrewConst Λ₀ * min (corkscrewConst Λ₀ * r₀ / 2) (1 / 24) / 2) +
            ε * (min (t / 3) s_max) ^ α⁻¹ / 2)))
    {u v : EuclideanSpace ℝ (Fin d)}
    (hu : u ∈ {u ∈ D | u ∈ Metric.ball x (K * (min (t / 3) s_max) ^ α⁻¹) ∧
      ε * (min (t / 3) s_max) ^ α⁻¹ ≤ boundaryDist D u})
    (hv : v ∈ {v ∈ D | v ∈ Metric.ball y (K * (min (t / 3) s_max) ^ α⁻¹) ∧
      ε * (min (t / 3) s_max) ^ α⁻¹ ≤ boundaryDist D v}) :
    M_step ^ m * (volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d))
        (corkscrewConst Λ₀ * min (corkscrewConst Λ₀ * r₀ / 2) (1 / 24) / 2))) ^ (m - 1) ≤
      pD D (t - 2 * min (t / 3) s_max) u v := by
  have hα : 0 < α := hsys.admissible.alpha_pos
  have hq₁_pos : 0 < q₁ := zero_lt_one.trans_le hq₁
  set r₁ : ℝ := corkscrewConst Λ₀ * r₀
  have hr₁_pos : 0 < r₁ := mul_pos (corkscrewConst_pos hΛ₀) hr₀
  set h_push : ℝ := min (r₁ / 2) (1 / 24)
  have hh_pos : 0 < h_push := lt_min (half_pos hr₁_pos) (by norm_num)
  have hh_le_r1 : h_push ≤ r₁ / 2 := min_le_left _ _
  have hh_le_cap : h_push ≤ 1 / 24 := min_le_right _ _
  set r_int : ℝ := corkscrewConst Λ₀ * h_push
  have hr_int_pos : 0 < r_int := mul_pos (corkscrewConst_pos hΛ₀) hh_pos
  have hr_int_lt : r_int < h_push / 2 := corkscrew_mul_lt_half hΛ₀ hh_pos
  set r_ball : ℝ := r_int / 2
  have hr_ball_pos : 0 < r_ball := half_pos hr_int_pos
  have hr_ball_lt1 : r_ball < 1 := by dsimp only [r_ball]; linarith
  set δ_loc : ℝ := min (r₁ / 2) (1 / 16)
  set r_max : ℝ := ε * s_max ^ α⁻¹
  have hr_max_pos : 0 < r_max := mul_pos hε_pos (Real.rpow_pos_of_pos hs_max_pos _)
  set c_ratio : ℝ := max (3 * ε ^ (-α)) (T / r_max ^ α)
  set s : ℝ := min (t / 3) s_max
  set t_mid : ℝ := t - 2 * s
  set τ : ℝ := t_mid / (m : ℝ)
  set r_end : ℝ := ε * s ^ α⁻¹
  set S : ℝ := (5 / 4 : ℝ) * ‖x - y‖
  set R_bd : ℝ := q₁ * S / (m : ℝ) + 3 * h_push + 2 * r_ball
  have hpD := hsys.killedFamily.isSymmetricSubMarkovDensity hD.isOpen
  have ht_pos : 0 < t := ht.1
  have ht_le : t ≤ T := ht.2
  have hs_pos : 0 < s := lt_min (by positivity) hs_max_pos
  have hs_le_t3 : s ≤ t / 3 := min_le_left _ _
  have hs_le_smax : s ≤ s_max := min_le_right _ _
  have ht_mid_pos : 0 < t_mid := by dsimp only [t_mid]; linarith
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hτ_pos : 0 < τ := div_pos ht_mid_pos hm_pos
  have hr_end_pos : 0 < r_end := mul_pos hε_pos (Real.rpow_pos_of_pos hs_pos _)
  have hr_end_le_ball : r_end ≤ r_ball :=
    (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow hs_pos.le hs_le_smax (inv_nonneg.mpr hα.le)) hε_pos.le).trans hε_smax
  have hr_end_le1 : r_end ≤ 1 := hr_end_le_ball.trans hr_ball_lt1.le
  have hτ_le_ratio : τ ≤ c_ratio * r_end ^ α := by
    have hτ_le_t : τ ≤ t := by
      have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
      calc τ = t_mid / (m : ℝ) := rfl
        _ ≤ t_mid / 1 := div_le_div_of_nonneg_left ht_mid_pos.le zero_lt_one hm1
        _ = t_mid := div_one t_mid
        _ ≤ t := by dsimp only [t_mid]; linarith
    have hr_pow : r_end ^ α = ε ^ α * s := by
      dsimp only [r_end]
      rw [Real.mul_rpow hε_pos.le (Real.rpow_nonneg hs_pos.le _),
        ← Real.rpow_mul hs_pos.le, inv_mul_cancel₀ hα.ne', Real.rpow_one]
    rcases min_cases (t / 3) s_max with ⟨hs_eq, _⟩ | ⟨hs_eq, _⟩
    · have hs_eq' : s = t / 3 := hs_eq
      have h1 : t = 3 * ε ^ (-α) * r_end ^ α := by
        rw [hr_pow, hs_eq', Real.rpow_neg hε_pos.le]
        have hεα : ε ^ α ≠ 0 := (Real.rpow_pos_of_pos hε_pos α).ne'
        field_simp [hεα]
      calc τ ≤ t := hτ_le_t
        _ = 3 * ε ^ (-α) * r_end ^ α := h1
        _ ≤ c_ratio * r_end ^ α :=
            mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hr_end_pos.le _)
    · have hs_eq' : s = s_max := hs_eq
      have hr_eq : r_end = r_max := by dsimp only [r_end, r_max]; rw [hs_eq']
      have h1 : T = (T / r_max ^ α) * r_end ^ α := by
        rw [hr_eq, div_mul_cancel₀ T (Real.rpow_pos_of_pos hr_max_pos α).ne']
      calc τ ≤ t := hτ_le_t
        _ ≤ T := ht_le
        _ = (T / r_max ^ α) * r_end ^ α := h1
        _ ≤ c_ratio * r_end ^ α :=
            mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg hr_end_pos.le _)
  set U : Set (EuclideanSpace ℝ (Fin d)) := connectedComponentIn D x
  have hU_c1 : IsC1HolderOpenSet η r₁ Λ₀ U := hD.connectedComponentIn x
  have hU_sub : U ⊆ D := connectedComponentIn_subset D x
  have hUc : Uᶜ.Nonempty := hDc.mono (compl_subset_compl.mpr hU_sub)
  have hKs_le : K * s ^ α⁻¹ ≤ δ_loc :=
    (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow hs_pos.le hs_le_smax (inv_nonneg.mpr hα.le)) hK_pos.le).trans hK_smax
  have hu_norm : ‖u - x‖ < δ_loc := by
    have h1 : dist u x < K * s ^ α⁻¹ := by simpa only [Metric.mem_ball] using hu.2.1
    rw [dist_eq_norm] at h1; exact h1.trans_le hKs_le
  have hv_norm : ‖v - y‖ < δ_loc := by
    have h1 : dist v y < K * s ^ α⁻¹ := by simpa only [Metric.mem_ball] using hv.2.1
    rw [dist_eq_norm] at h1; exact h1.trans_le hKs_le
  have hu_U : u ∈ U := by
    have heq : connectedComponentIn D x = connectedComponentIn D u := by
      by_contra hne
      have hsep := hD.le_dist_of_connectedComponentIn_ne hxD hu.1 hne
      rw [norm_sub_rev] at hu_norm
      have : δ_loc ≤ r₁ / 2 := min_le_left _ _
      linarith
    rw [show U = connectedComponentIn D u from heq]
    exact mem_connectedComponentIn hu.1
  have hyD : y ∈ D := hU_sub hy_comp
  have hv_U : v ∈ U := by
    have heq : connectedComponentIn D y = connectedComponentIn D v := by
      by_contra hne
      have hsep := hD.le_dist_of_connectedComponentIn_ne hyD hv.1 hne
      rw [norm_sub_rev] at hv_norm
      have : δ_loc ≤ r₁ / 2 := min_le_left _ _
      linarith
    rw [show U = connectedComponentIn D y from connectedComponentIn_eq hy_comp, heq]
    exact mem_connectedComponentIn hv.1
  have huv_le_S : ‖u - v‖ ≤ S := by
    have h1 := norm_sub_le_norm_sub_add_norm_sub u x y
    have h2 := norm_sub_le_norm_sub_add_norm_sub u y v
    rw [norm_sub_rev y v] at h2
    have hδ16 : δ_loc ≤ 1 / 16 := min_le_right _ _
    dsimp only [S]; linarith
  obtain ⟨w, hw0, hwm, hw_mem, hw_step⟩ :=
    exists_chain_of_quasiconvex (hqc x hxD) hu_U hv_U hm
  have hpush : ∀ i : Fin (m + 1), ∃ zi ∈ U,
      (0 < i.val → i.val < m → Metric.ball zi r_int ⊆ U) ∧
      ‖zi - w i‖ ≤ (3 / 2 : ℝ) * h_push ∧
      (i.val = 0 → zi = u) ∧ (i.val = m → zi = v) := by
    intro i
    by_cases h0 : i.val = 0
    · have hi0 : i = 0 := Fin.ext h0
      refine ⟨u, hu_U, fun hlt _ ↦ by omega, ?_, fun _ ↦ rfl, fun hm0 ↦ by omega⟩
      rw [hi0, hw0, sub_self, norm_zero]; positivity
    · by_cases hm_eq : i.val = m
      · have him : i = ⟨m, Nat.lt_succ_self m⟩ := Fin.ext hm_eq
        refine ⟨v, hv_U, fun _ hlt ↦ by omega, ?_, fun h0' ↦ by omega, fun _ ↦ rfl⟩
        rw [him, hwm, sub_self, norm_zero]; positivity
      · obtain ⟨zi, hzi_U, hzi_ball, hzi_dist⟩ :=
          exists_inward_ball_near hU_c1 hUc hh_pos hh_le_r1 (hw_mem i)
        exact ⟨zi, hzi_U, fun _ _ ↦ hzi_ball, hzi_dist,
          fun h0' ↦ (h0 h0').elim, fun hm' ↦ (hm_eq hm').elim⟩
  choose z _ hz_ball hz_near hz0 hzm using hpush
  have hz0_eq : z 0 = u := hz0 0 rfl
  have hzm_eq : z ⟨m, Nat.lt_succ_self m⟩ = v := hzm ⟨m, Nat.lt_succ_self m⟩ rfl
  have hchain := chain_kernel_lower hpD hm hr_ball_pos hτ_pos hM_nn
    (z := z)
    (fun i hi0 him ↦ (Metric.ball_subset_ball (by dsimp only [r_ball]; linarith)).trans
      ((hz_ball i hi0 him).trans hU_sub))
    (fun i p₁ hp₁ p₂ hp₂ ↦ ?_)
  · rw [hz0_eq, hzm_eq, mul_div_cancel₀ t_mid hm_pos.ne'] at hchain
    exact hchain
  · have hp₁_ball : Metric.ball p₁ r_end ⊆ D := by
      by_cases h0 : i.val = 0
      · simp only [h0, ↓reduceIte] at hp₁; rw [hp₁, hz0_eq]
        exact ball_subset_of_le_boundaryDist hu.2.2
      · simp only [h0, ↓reduceIte] at hp₁
        have hsub_int : Metric.ball p₁ r_end ⊆ Metric.ball (z i.castSucc) r_int := by
          intro q hq; rw [Metric.mem_ball] at hq hp₁ ⊢
          have htri := dist_triangle q p₁ (z i.castSucc)
          dsimp only [r_ball] at hp₁ hr_end_le_ball; linarith
        exact hsub_int.trans ((hz_ball i.castSucc (Nat.pos_of_ne_zero h0) i.isLt).trans hU_sub)
    have hp₂_ball : Metric.ball p₂ r_end ⊆ D := by
      by_cases hm1 : i.val + 1 = m
      · simp only [hm1, ↓reduceIte] at hp₂; rw [hp₂, hzm_eq]
        exact ball_subset_of_le_boundaryDist hv.2.2
      · simp only [hm1, ↓reduceIte] at hp₂
        have hsub_int : Metric.ball p₂ r_end ⊆ Metric.ball (z i.succ) r_int := by
          intro q hq; rw [Metric.mem_ball] at hq hp₂ ⊢
          have htri := dist_triangle q p₂ (z i.succ)
          dsimp only [r_ball] at hp₂ hr_end_le_ball; linarith
        have hsucc_lt : i.succ.val < m := by
          have : i.succ.val = i.val + 1 := rfl
          have : i.val < m := i.isLt
          omega
        exact hsub_int.trans ((hz_ball i.succ (Nat.succ_pos i.val) hsucc_lt).trans hU_sub)
    have hp₁_dist : ‖p₁ - z i.castSucc‖ ≤ r_ball := by
      by_cases h0 : i.val = 0
      · simp only [h0, ↓reduceIte] at hp₁
        have hi0 : i.castSucc = 0 := Fin.ext h0
        rw [hp₁, hi0, sub_self, norm_zero]; exact hr_ball_pos.le
      · simp only [h0, ↓reduceIte] at hp₁
        rw [Metric.mem_ball, dist_eq_norm] at hp₁; exact hp₁.le
    have hp₂_dist : ‖p₂ - z i.succ‖ ≤ r_ball := by
      by_cases hm1 : i.val + 1 = m
      · simp only [hm1, ↓reduceIte] at hp₂
        have him : i.succ = ⟨m, Nat.lt_succ_self m⟩ := Fin.ext hm1
        rw [hp₂, him, sub_self, norm_zero]; exact hr_ball_pos.le
      · simp only [hm1, ↓reduceIte] at hp₂
        rw [Metric.mem_ball, dist_eq_norm] at hp₂; exact hp₂.le
    have hp₁₂_le : ‖p₁ - p₂‖ ≤ R_bd := by
      have htri1 := norm_sub_le_norm_sub_add_norm_sub p₁ (z i.castSucc) (w i.castSucc)
      have htri2 := norm_sub_le_norm_sub_add_norm_sub p₁ (w i.castSucc) (w i.succ)
      have htri3 := norm_sub_le_norm_sub_add_norm_sub p₁ (w i.succ) (z i.succ)
      have htri4 := norm_sub_le_norm_sub_add_norm_sub p₁ (z i.succ) p₂
      have hw_s : ‖w i.castSucc - w i.succ‖ ≤ q₁ * S / (m : ℝ) := by
        rw [norm_sub_rev]
        exact (hw_step i).trans
          (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left huv_le_S hq₁_pos.le) hm_pos.le)
      have hz_i1 : ‖w i.succ - z i.succ‖ ≤ (3 / 2 : ℝ) * h_push := by
        rw [norm_sub_rev]; exact hz_near i.succ
      have hp2_rev : ‖z i.succ - p₂‖ ≤ r_ball := by rw [norm_sub_rev]; exact hp₂_dist
      have hz_i0 := hz_near i.castSucc
      dsimp only [R_bd]; linarith
    have hR_bd_pos : 0 < R_bd := by
      have : 0 ≤ q₁ * S / (m : ℝ) := by dsimp only [S]; positivity
      dsimp only [R_bd]; linarith
    exact hM_le.trans
      (hstep_sc hD.isOpen hr_end_pos hr_end_le1 ⟨hτ_pos, hτ_le_ratio⟩ hp₁_ball hp₂_ball
        hR_bd_pos hp₁₂_le)

/-- Shared localization and interior-chaining setup for both $\beta = \infty$ and
$1 < \beta < \infty$ regimes of `exists_c1Holder_quasiconvex_lower`. -/
private lemma exists_quasiconvex_chain_setup (hd : 1 ≤ d)
    (hsys : IsJumpHuntHeatKernel β α ψ κ p pD)
    {η r₀ Λ₀ q₁ T : ℝ} (hη_lo : α / 2 < η) (hη_hi : η ≤ 1)
    (hr₀ : 0 < r₀) (hΛ₀ : 0 < Λ₀) (hq₁ : 1 ≤ q₁) (hT : 0 < T) :
    ∃ h_push r_ball K ε c_mass s_max c_step : ℝ,
      0 < h_push ∧ 0 < r_ball ∧ 3 * h_push + (5 / 2 : ℝ) * r_ball ≤ 1 / 4 ∧
      0 < K ∧ 0 < ε ∧ 0 < c_mass ∧ 0 < s_max ∧ s_max ≤ T ∧
      ε * s_max ^ α⁻¹ ≤ r_ball ∧ 0 < c_step ∧
      (∀ {D : Set (EuclideanSpace ℝ (Fin d))},
        IsC1HolderOpenSet η r₀ Λ₀ D → Dᶜ.Nonempty →
        ∀ s ∈ Ioc 0 T, ∀ x ∈ D,
          c_mass * dirichletBoundaryFactor α D s x ≤
            ∫ u in {u ∈ D | u ∈ Metric.ball x (K * s ^ α⁻¹) ∧
              ε * s ^ α⁻¹ ≤ boundaryDist D u}, pD D s x u) ∧
      (∀ {D : Set (EuclideanSpace ℝ (Fin d))},
        IsC1HolderOpenSet η r₀ Λ₀ D → Dᶜ.Nonempty →
        (∀ z ∈ D, IsMetricQuasiconvex q₁ (connectedComponentIn D z)) →
        ∀ {t : ℝ}, t ∈ Ioc 0 T → ∀ {x : EuclideanSpace ℝ (Fin d)}, x ∈ D →
        ∀ {y : EuclideanSpace ℝ (Fin d)}, y ∈ connectedComponentIn D x →
        (4 / 5 : ℝ) ≤ ‖x - y‖ → ∀ {m : ℕ}, 1 ≤ m →
        ∀ {M_step : ℝ}, 0 ≤ M_step →
        M_step ≤ c_step *
          min (((t - 2 * min (t / 3) s_max) / (m : ℝ)) ^ (-(d : ℝ) / α))
            (((t - 2 * min (t / 3) s_max) / (m : ℝ)) * stableLikeRadialProfile β d α ψ
              (q₁ * ((5 / 4 : ℝ) * ‖x - y‖) / (m : ℝ) +
                3 * h_push + 2 * r_ball + ε * (min (t / 3) s_max) ^ α⁻¹ / 2)) →
        ∀ u ∈ {u ∈ D | u ∈ Metric.ball x (K * (min (t / 3) s_max) ^ α⁻¹) ∧
          ε * (min (t / 3) s_max) ^ α⁻¹ ≤ boundaryDist D u},
        ∀ v ∈ {v ∈ D | v ∈ Metric.ball y (K * (min (t / 3) s_max) ^ α⁻¹) ∧
          ε * (min (t / 3) s_max) ^ α⁻¹ ≤ boundaryDist D v},
          M_step ^ m *
              (volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) r_ball)) ^ (m - 1) ≤
            pD D (t - 2 * min (t / 3) s_max) u v) := by
  have hα : 0 < α := hsys.admissible.alpha_pos
  set r₁ : ℝ := corkscrewConst Λ₀ * r₀
  have hr₁_pos : 0 < r₁ := mul_pos (corkscrewConst_pos hΛ₀) hr₀
  set h_push : ℝ := min (r₁ / 2) (1 / 24)
  have hh_pos : 0 < h_push := lt_min (half_pos hr₁_pos) (by norm_num)
  have hh_le_cap : h_push ≤ 1 / 24 := min_le_right _ _
  set r_int : ℝ := corkscrewConst Λ₀ * h_push
  have hr_int_pos : 0 < r_int := mul_pos (corkscrewConst_pos hΛ₀) hh_pos
  have hr_int_lt : r_int < h_push / 2 := corkscrew_mul_lt_half hΛ₀ hh_pos
  set r_ball : ℝ := r_int / 2
  have hr_ball_pos : 0 < r_ball := half_pos hr_int_pos
  have hgeom_slack : 3 * h_push + (5 / 2 : ℝ) * r_ball ≤ 1 / 4 := by
    dsimp only [r_ball]; linarith
  obtain ⟨K, hK1, ε, hε_mem, c_mass, hc_mass_pos, hmass⟩ :=
    exists_c1Holder_interior_mass_lower hd hsys hη_lo hη_hi hr₀ hΛ₀ hT
  have hK_pos : 0 < K := zero_lt_one.trans_le hK1
  have hε_pos : 0 < ε := hε_mem.1
  set δ_loc : ℝ := min (r₁ / 2) (1 / 16)
  have hδ_loc_pos : 0 < δ_loc := lt_min (half_pos hr₁_pos) (by norm_num)
  set s_max : ℝ := min (T / 3) (min ((δ_loc / K) ^ α) ((r_ball / ε) ^ α))
  have hs_max_pos : 0 < s_max :=
    lt_min (by positivity) (lt_min (Real.rpow_pos_of_pos (div_pos hδ_loc_pos hK_pos) α)
      (Real.rpow_pos_of_pos (div_pos hr_ball_pos hε_pos) α))
  have hs_max_leT : s_max ≤ T := (min_le_left _ _).trans (by linarith)
  have hK_smax : K * s_max ^ α⁻¹ ≤ δ_loc := by
    have h1 : s_max ^ α⁻¹ ≤ δ_loc / K := by
      calc s_max ^ α⁻¹
          ≤ ((δ_loc / K) ^ α) ^ α⁻¹ :=
            Real.rpow_le_rpow hs_max_pos.le ((min_le_right _ _).trans (min_le_left _ _))
              (inv_nonneg.mpr hα.le)
        _ = δ_loc / K := by
            rw [← Real.rpow_mul (div_pos hδ_loc_pos hK_pos).le, mul_inv_cancel₀ hα.ne',
              Real.rpow_one]
    calc K * s_max ^ α⁻¹ ≤ K * (δ_loc / K) := mul_le_mul_of_nonneg_left h1 hK_pos.le
      _ = δ_loc := mul_div_cancel₀ δ_loc hK_pos.ne'
  have hε_smax : ε * s_max ^ α⁻¹ ≤ r_ball := by
    have h1 : s_max ^ α⁻¹ ≤ r_ball / ε := by
      calc s_max ^ α⁻¹
          ≤ ((r_ball / ε) ^ α) ^ α⁻¹ :=
            Real.rpow_le_rpow hs_max_pos.le ((min_le_right _ _).trans (min_le_right _ _))
              (inv_nonneg.mpr hα.le)
        _ = r_ball / ε := by
            rw [← Real.rpow_mul (div_pos hr_ball_pos hε_pos).le, mul_inv_cancel₀ hα.ne',
              Real.rpow_one]
    calc ε * s_max ^ α⁻¹ ≤ ε * (r_ball / ε) := mul_le_mul_of_nonneg_left h1 hε_pos.le
      _ = r_ball := mul_div_cancel₀ r_ball hε_pos.ne'
  set c_ratio : ℝ := max (3 * ε ^ (-α)) (T / (ε * s_max ^ α⁻¹) ^ α)
  obtain ⟨c_step, hc_step_pos, hstep_sc⟩ := exists_open_interior_lower_scaled hsys c_ratio
  exact ⟨h_push, r_ball, K, ε, c_mass, s_max, c_step,
    hh_pos, hr_ball_pos, hgeom_slack, hK_pos, hε_pos, hc_mass_pos, hs_max_pos, hs_max_leT,
    hε_smax, hc_step_pos, hmass,
    fun {_D} hD hDc hqc {_t} ht {_x} hxD {_y} hy_comp hfar {_m} hm {_M} hM_nn hM_le _ hu _ hv ↦
      c1Holder_quasiconvex_chain_interior hsys hr₀ hΛ₀ hq₁ hK_pos hε_pos hs_max_pos hK_smax
        hε_smax hstep_sc hD hDc hqc ht hxD hy_comp hfar hm hM_nn hM_le hu hv⟩

/-- Truncated regime ($\beta = \infty$) of `exists_c1Holder_quasiconvex_lower`. -/
private lemma exists_c1Holder_quasiconvex_lower_top (hd : 1 ≤ d)
    (hsys : IsJumpHuntHeatKernel ⊤ α ψ κ p pD) (γ : ℝ)
    {η r₀ Λ₀ q₁ T : ℝ} (hη_lo : α / 2 < η) (hη_hi : η ≤ 1)
    (hr₀ : 0 < r₀) (hΛ₀ : 0 < Λ₀) (hq₁ : 1 ≤ q₁) (hT : 0 < T) :
    ∃ C₃ ≥ (1 : ℝ), ∃ c ≥ (1 : ℝ), ∀ {D : Set (EuclideanSpace ℝ (Fin d))},
      IsC1HolderOpenSet η r₀ Λ₀ D → Dᶜ.Nonempty →
      (∀ z ∈ D, IsMetricQuasiconvex q₁ (connectedComponentIn D z)) →
        ∀ t ∈ Ioc 0 T, ∀ x ∈ D, ∀ y ∈ connectedComponentIn D x, (4 / 5 : ℝ) ≤ ‖x - y‖ →
          c⁻¹ * dirichletBoundaryFactor α D t x * dirichletBoundaryFactor α D t y *
            stableLikeSmallTimeProfile ⊤ d α C₃ γ T t ((5 / 4 : ℝ) * ‖x - y‖) ≤
            pD D t x y := by
  have hα : 0 < α := hsys.admissible.alpha_pos
  have hq₁_pos : 0 < q₁ := zero_lt_one.trans_le hq₁
  obtain ⟨h_push, r_ball, K, ε, c_mass, s_max, c_step, hh_pos, hr_ball_pos, hgeom_slack,
    _, hε_pos, hc_mass_pos, hs_max_pos, hs_max_leT, hε_smax, hc_step_pos, hmass, hchain⟩ :=
    exists_quasiconvex_chain_setup hd hsys hη_lo hη_hi hr₀ hΛ₀ hq₁ hT
  set V_ball : ℝ := volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) r_ball)
  have hV_ball_pos : 0 < V_ball := by
    dsimp only [V_ball]
    rw [volume_real_ball_eq d 0 hr_ball_pos]
    exact mul_pos (pow_pos hr_ball_pos d) (volume_real_unitBall_pos d)
  set c_1 : ℝ := c_step * min (T ^ (-(1 + (d : ℝ) / α))) 1
  have hc_1_pos : 0 < c_1 :=
    mul_pos hc_step_pos (lt_min (Real.rpow_pos_of_pos hT _) zero_lt_one)
  set κ_top : ℝ := min 1 (c_1 * V_ball * T / (12 * q₁))
  have hκ_pos : 0 < κ_top := lt_min zero_lt_one (by positivity)
  have hκ_le1 : κ_top ≤ 1 := min_le_left _ _
  set k_top : ℝ := max 0 (-Real.log κ_top / Real.log 2)
  have hk_top_nn : 0 ≤ k_top := le_max_left _ _
  have hhalf_k : (1 / 2 : ℝ) ^ k_top ≤ κ_top := by
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
    have hle_log : Real.log ((1 / 2 : ℝ) ^ k_top) ≤ Real.log κ_top := by
      rw [Real.log_rpow (by norm_num : (0 : ℝ) < 1 / 2), one_div, Real.log_inv]
      have hk_ge : -Real.log κ_top / Real.log 2 ≤ k_top := le_max_right _ _
      have hmul := (div_le_iff₀ hlog2_pos).mp hk_ge
      linarith
    exact (Real.log_le_log_iff (Real.rpow_pos_of_pos (by norm_num) _) hκ_pos).mp hle_log
  set M_max : ℕ := Nat.ceil (8 * q₁)
  set C₃ : ℝ := max 1 (4 * q₁ * (k_top + 1))
  have hC₃1 : 1 ≤ C₃ := le_max_left _ _
  set c_pre : ℝ := c_mass ^ 2 * V_ball⁻¹ * (κ_top / 2) ^ M_max
  have hc_pre_pos : 0 < c_pre := by positivity
  set c : ℝ := max 1 c_pre⁻¹
  have hc1 : 1 ≤ c := le_max_left _ _
  have hcinv_le : c⁻¹ ≤ c_pre := by
    calc c⁻¹ ≤ (c_pre⁻¹)⁻¹ := (inv_le_inv₀ (zero_lt_one.trans_le hc1)
          (inv_pos.mpr hc_pre_pos)).mpr (le_max_right _ _)
      _ = c_pre := inv_inv c_pre
  refine ⟨C₃, hC₃1, c, hc1, fun {D} hD hDc hqc t ht x hxD y hy_comp hfar ↦ ?_⟩
  have hpD := hsys.killedFamily.isSymmetricSubMarkovDensity hD.isOpen
  have ht_pos : 0 < t := ht.1
  have ht_le : t ≤ T := ht.2
  set S : ℝ := (5 / 4 : ℝ) * ‖x - y‖
  have hS_ge1 : 1 ≤ S := by dsimp only [S]; linarith
  have hS_pos : 0 < S := zero_lt_one.trans_le hS_ge1
  set s : ℝ := min (t / 3) s_max
  have hs_pos : 0 < s := lt_min (by positivity) hs_max_pos
  have hs_mem : s ∈ Ioc 0 T := ⟨hs_pos, (min_le_right _ _).trans hs_max_leT⟩
  have ht_mid_ge : t / 3 ≤ t - 2 * s := by have : s ≤ t / 3 := min_le_left _ _; linarith
  have ht_mid_pos : 0 < t - 2 * s := (by positivity : (0 : ℝ) < t / 3).trans_le ht_mid_ge
  set r_end : ℝ := ε * s ^ α⁻¹
  have hr_end_pos : 0 < r_end := mul_pos hε_pos (Real.rpow_pos_of_pos hs_pos _)
  have hr_end_le_ball : r_end ≤ r_ball :=
    (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow hs_pos.le (min_le_right _ _) (inv_nonneg.mpr hα.le))
      hε_pos.le).trans hε_smax
  set m : ℕ := Nat.ceil (2 * q₁ * S) + 1
  have hm1 : 1 ≤ m := Nat.le_add_left 1 _
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hm_ge : 2 * q₁ * S ≤ (m : ℝ) := by
    have hceil : 2 * q₁ * S ≤ (Nat.ceil (2 * q₁ * S) : ℝ) := Nat.le_ceil _
    dsimp only [m]; push_cast; linarith
  have hm_le : (m : ℝ) ≤ 4 * q₁ * S := by
    have hceil : (Nat.ceil (2 * q₁ * S) : ℝ) < 2 * q₁ * S + 1 :=
      Nat.ceil_lt_add_one (by positivity)
    have h2qS : 1 ≤ q₁ * S := one_le_mul_of_one_le_of_one_le hq₁ hS_ge1
    dsimp only [m]; push_cast; linarith
  set τ : ℝ := (t - 2 * s) / (m : ℝ)
  have hτ_pos : 0 < τ := div_pos ht_mid_pos hm_pos
  have hτ_leT : τ ≤ T := by
    have hm_ge1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
    calc τ ≤ (t - 2 * s) / 1 := div_le_div_of_nonneg_left ht_mid_pos.le zero_lt_one hm_ge1
      _ = t - 2 * s := div_one _
      _ ≤ T := by linarith
  set step : ℝ := q₁ * S / (m : ℝ) + 3 * h_push + 2 * r_ball + r_end / 2
  have hstep_pos : 0 < step := by
    have : 0 ≤ q₁ * S / (m : ℝ) := by positivity
    dsimp only [step]; linarith
  have hstep_le1 : step ≤ 1 := by
    have hqSm : q₁ * S / (m : ℝ) ≤ 1 / 2 := (div_le_iff₀ hm_pos).mpr (by linarith)
    dsimp only [step]; linarith
  set M_step : ℝ := c_1 * τ
  have hM_nn : 0 ≤ M_step := mul_nonneg hc_1_pos.le hτ_pos.le
  have hM_le : M_step ≤ c_step * min (τ ^ (-(d : ℝ) / α))
      (τ * stableLikeRadialProfile ⊤ d α ψ step) := by
    dsimp only [M_step, c_1]; rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left (le_min ?_ ?_) hc_step_pos.le
    · exact (mul_le_mul_of_nonneg_right (min_le_left _ _) hτ_pos.le).trans
        (rpow_neg_dim_ge_T_mul_tau hα hτ_pos hτ_leT)
    · have hj_ge1 : 1 ≤ stableLikeRadialProfile ⊤ d α ψ step := by
        rw [stableLikeRadialProfile_eq_rpow_of_mem_Ioc d α hsys.admissible.hasTemperingProfile
          ⟨hstep_pos, hstep_le1⟩]
        exact Real.one_le_rpow_of_pos_of_le_one_of_nonpos hstep_pos hstep_le1
          (by linarith [Nat.cast_nonneg (α := ℝ) d])
      calc min (T ^ (-(1 + (d : ℝ) / α))) 1 * τ
          ≤ 1 * τ := mul_le_mul_of_nonneg_right (min_le_right _ _) hτ_pos.le
        _ = τ * 1 := by ring
        _ ≤ τ * stableLikeRadialProfile ⊤ d α ψ step :=
            mul_le_mul_of_nonneg_left hj_ge1 hτ_pos.le
  set q_rat : ℝ := t / (T * S)
  have hq_pos : 0 < q_rat := div_pos ht_pos (mul_pos hT hS_pos)
  have hq_le1 : q_rat ≤ 1 := by
    rw [div_le_one (mul_pos hT hS_pos)]
    exact ht_le.trans (le_mul_of_one_le_right hT.le hS_ge1)
  have hτ_ge : (T / (12 * q₁)) * q_rat ≤ τ := by
    dsimp only [τ, q_rat]
    calc (T / (12 * q₁)) * (t / (T * S))
        = (t / 3) / (4 * q₁ * S) := by field_simp [hT.ne', hq₁_pos.ne', hS_pos.ne']; ring
      _ ≤ (t - 2 * s) / (m : ℝ) := div_le_div₀ (by positivity) ht_mid_ge hm_pos hm_le
  have hprod_ge : V_ball⁻¹ * (κ_top * q_rat) ^ m ≤ M_step ^ m * V_ball ^ (m - 1) := by
    have hMV_ge : κ_top * q_rat ≤ M_step * V_ball := by
      calc κ_top * q_rat
          ≤ (c_1 * V_ball * T / (12 * q₁)) * q_rat :=
            mul_le_mul_of_nonneg_right (min_le_right _ _) hq_pos.le
        _ = c_1 * ((T / (12 * q₁)) * q_rat) * V_ball := by ring
        _ ≤ c_1 * τ * V_ball :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hτ_ge hc_1_pos.le)
              hV_ball_pos.le
    have hV_split : V_ball ^ (m - 1) = V_ball⁻¹ * V_ball ^ m := by
      have hm_eq : m = (m - 1) + 1 := by omega
      conv_rhs => rw [hm_eq, pow_succ']
      rw [← mul_assoc, inv_mul_cancel₀ hV_ball_pos.ne', one_mul]
    rw [hV_split]
    calc V_ball⁻¹ * (κ_top * q_rat) ^ m
        ≤ V_ball⁻¹ * (M_step * V_ball) ^ m :=
          mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (mul_nonneg hκ_pos.le hq_pos.le) hMV_ge m)
            (inv_nonneg.mpr hV_ball_pos.le)
      _ = M_step ^ m * (V_ball⁻¹ * V_ball ^ m) := by rw [mul_pow]; ring
  set M_fin : ℝ := V_ball⁻¹ * (κ_top / 2) ^ M_max * q_rat ^ (C₃ * S)
  have hM_fin_nn : 0 ≤ M_fin := by positivity
  have hM_fin_le : M_fin ≤ V_ball⁻¹ * (κ_top * q_rat) ^ m := by
    by_cases hq_half : 1 / 2 ≤ q_rat
    · have hS_le2 : S ≤ 2 := by
        have h1 : (1 / 2 : ℝ) * (T * S) ≤ t := (le_div_iff₀ (mul_pos hT hS_pos)).mp hq_half
        have h2 : T * S ≤ T * 2 := by linarith [ht_le]
        exact le_of_mul_le_mul_left h2 hT
      have hm_le_Mmax : m ≤ M_max := by
        have h1 : (m : ℝ) ≤ 8 * q₁ :=
          hm_le.trans (by have h2 := mul_le_mul_of_nonneg_left hS_le2 hq₁_pos.le; linarith)
        exact Nat.cast_le.mp (h1.trans (Nat.le_ceil _))
      have hqpow_le1 : q_rat ^ (C₃ * S) ≤ 1 :=
        Real.rpow_le_one hq_pos.le hq_le1 (by positivity)
      have hbase_le1 : κ_top / 2 ≤ 1 := by linarith
      have hbase_le : κ_top / 2 ≤ κ_top * q_rat := by
        rw [div_eq_mul_one_div]
        exact mul_le_mul_of_nonneg_left hq_half hκ_pos.le
      calc M_fin
          ≤ V_ball⁻¹ * (κ_top / 2) ^ M_max * 1 :=
            mul_le_mul_of_nonneg_left hqpow_le1 (by positivity)
        _ = V_ball⁻¹ * (κ_top / 2) ^ M_max := mul_one _
        _ ≤ V_ball⁻¹ * (κ_top / 2) ^ m :=
            mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (by positivity) hbase_le1 hm_le_Mmax)
              (inv_nonneg.mpr hV_ball_pos.le)
        _ ≤ V_ball⁻¹ * (κ_top * q_rat) ^ m :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hbase_le m)
              (inv_nonneg.mpr hV_ball_pos.le)
    · push Not at hq_half
      have hκ_ge : q_rat ^ k_top ≤ κ_top :=
        (Real.rpow_le_rpow hq_pos.le hq_half.le hk_top_nn).trans hhalf_k
      have hbase_ge : q_rat ^ (k_top + 1) ≤ κ_top * q_rat := by
        rw [Real.rpow_add hq_pos, Real.rpow_one]
        exact mul_le_mul_of_nonneg_right hκ_ge hq_pos.le
      have hpow_ge : q_rat ^ (C₃ * S) ≤ (κ_top * q_rat) ^ m := by
        have hexp_le : (k_top + 1) * (m : ℝ) ≤ C₃ * S := by
          have hC3_ge : 4 * q₁ * (k_top + 1) ≤ C₃ := le_max_right _ _
          have h1 : (k_top + 1) * (m : ℝ) ≤ (k_top + 1) * (4 * q₁ * S) :=
            mul_le_mul_of_nonneg_left hm_le (by linarith)
          have h2 : 4 * q₁ * (k_top + 1) * S ≤ C₃ * S :=
            mul_le_mul_of_nonneg_right hC3_ge hS_pos.le
          linarith
        calc q_rat ^ (C₃ * S)
            ≤ q_rat ^ ((k_top + 1) * (m : ℝ)) :=
              Real.rpow_le_rpow_of_exponent_ge hq_pos hq_le1 hexp_le
          _ = (q_rat ^ (k_top + 1)) ^ (m : ℝ) := Real.rpow_mul hq_pos.le _ _
          _ = (q_rat ^ (k_top + 1)) ^ m := Real.rpow_natCast _ m
          _ ≤ (κ_top * q_rat) ^ m :=
              pow_le_pow_left₀ (Real.rpow_nonneg hq_pos.le _) hbase_ge m
      have hhalf_pow_le1 : (κ_top / 2) ^ M_max ≤ 1 := pow_le_one₀ (by positivity) (by linarith)
      calc M_fin
          = V_ball⁻¹ * ((κ_top / 2) ^ M_max * q_rat ^ (C₃ * S)) := by dsimp only [M_fin]; ring
        _ ≤ V_ball⁻¹ * (1 * (κ_top * q_rat) ^ m) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul hhalf_pow_le1 hpow_ge (Real.rpow_nonneg hq_pos.le _) zero_le_one)
              (inv_nonneg.mpr hV_ball_pos.le)
        _ = V_ball⁻¹ * (κ_top * q_rat) ^ m := by rw [one_mul]
  have hbridge := twoStep_bridge_of_interior_lower hD.isOpen hpD hα hs_pos ht_mid_pos
    hc_mass_pos.le hM_fin_nn (hmass hD hDc s hs_mem x hxD)
    (hmass hD hDc s hs_mem y (connectedComponentIn_subset D x hy_comp))
    (fun u hu v hv ↦ hM_fin_le.trans (hprod_ge.trans
      (hchain hD hDc hqc ht hxD hy_comp hfar hm1 hM_nn hM_le u hu v hv)))
  rw [stableLikeSmallTimeProfile_of_top ht_pos hT hS_ge1]
  have hbf_nn : 0 ≤ dirichletBoundaryFactor α D t x * dirichletBoundaryFactor α D t y :=
    mul_nonneg (dirichletBoundaryFactor_nonneg α D t x) (dirichletBoundaryFactor_nonneg α D t y)
  calc c⁻¹ * dirichletBoundaryFactor α D t x * dirichletBoundaryFactor α D t y *
        q_rat ^ (C₃ * S)
      = c⁻¹ * (dirichletBoundaryFactor α D t x * dirichletBoundaryFactor α D t y *
          q_rat ^ (C₃ * S)) := by ring
    _ ≤ c_pre * (dirichletBoundaryFactor α D t x * dirichletBoundaryFactor α D t y *
          q_rat ^ (C₃ * S)) :=
        mul_le_mul_of_nonneg_right hcinv_le (mul_nonneg hbf_nn (Real.rpow_nonneg hq_pos.le _))
    _ = c_mass ^ 2 * dirichletBoundaryFactor α D t x * dirichletBoundaryFactor α D t y *
          M_fin := by dsimp only [c_pre, M_fin]; ring
    _ ≤ pD D t x y := hbridge

/-- Stretched-exponential regime ($1 < \beta < \infty$) of `exists_c1Holder_quasiconvex_lower`. -/
private lemma exists_c1Holder_quasiconvex_lower_finite (hd : 1 ≤ d)
    (hsys : IsJumpHuntHeatKernel β α ψ κ p pD) (hβ1 : 1 < β) (hβtop : β ≠ ⊤) (γ : ℝ)
    {η r₀ Λ₀ q₁ T : ℝ} (hη_lo : α / 2 < η) (hη_hi : η ≤ 1)
    (hr₀ : 0 < r₀) (hΛ₀ : 0 < Λ₀) (hq₁ : 1 ≤ q₁) (hT : 0 < T) :
    ∃ C₃ ≥ (1 : ℝ), ∃ c ≥ (1 : ℝ), ∀ {D : Set (EuclideanSpace ℝ (Fin d))},
      IsC1HolderOpenSet η r₀ Λ₀ D → Dᶜ.Nonempty →
      (∀ z ∈ D, IsMetricQuasiconvex q₁ (connectedComponentIn D z)) →
        ∀ t ∈ Ioc 0 T, ∀ x ∈ D, ∀ y ∈ connectedComponentIn D x, (4 / 5 : ℝ) ≤ ‖x - y‖ →
          c⁻¹ * dirichletBoundaryFactor α D t x * dirichletBoundaryFactor α D t y *
            stableLikeSmallTimeProfile β d α C₃ γ T t ((5 / 4 : ℝ) * ‖x - y‖) ≤
            pD D t x y := by
  have hα : 0 < α := hsys.admissible.alpha_pos
  obtain ⟨L₁, L₂, γ₁, γ₂, hψ⟩ := hsys.admissible.hasTemperingProfile
  have hq₁_pos : 0 < q₁ := zero_lt_one.trans_le hq₁
  have hp_gt1 : 1 < β.toReal := by
    have h1 : (1 : ℝ≥0∞).toReal < β.toReal :=
      (ENNReal.toReal_lt_toReal ENNReal.one_ne_top hβtop).mpr hβ1
    simpa using h1
  set p_exp : ℝ := β.toReal
  have hp_pos : 0 < p_exp := zero_lt_one.trans hp_gt1
  have hda_pos : 0 < (d : ℝ) + α := by positivity
  obtain ⟨h_push, r_ball, K, ε, c_mass, s_max, c_step, hh_pos, hr_ball_pos, hgeom_slack,
    _, hε_pos, hc_mass_pos, hs_max_pos, hs_max_leT, hε_smax, hc_step_pos, hmass, hchain⟩ :=
    exists_quasiconvex_chain_setup hd hsys hη_lo hη_hi hr₀ hΛ₀ hq₁ hT
  set V_ball : ℝ := volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) r_ball)
  have hV_ball_pos : 0 < V_ball := by
    dsimp only [V_ball]
    rw [volume_real_ball_eq d 0 hr_ball_pos]
    exact mul_pos (pow_pos hr_ball_pos d) (volume_real_unitBall_pos d)
  obtain ⟨γ_cc, hγ_cc1, hcc_all⟩ := exists_c1Holder_crossComponent_lower hd hsys
  obtain ⟨c_cc, hc_cc1, hcc⟩ := hcc_all hβ1 hβtop hη_lo hη_hi hr₀ hΛ₀ hT
  set c_cc_pre : ℝ := c_cc⁻¹ * ((d : ℝ) + α) ^ (-((d : ℝ) + α)) *
    Real.exp (-(γ_cc + 1) * (Real.exp 1) ^ p_exp)
  have hc_cc_pre_pos : 0 < c_cc_pre :=
    mul_pos (mul_pos (inv_pos.mpr (zero_lt_one.trans_le hc_cc1))
      (Real.rpow_pos_of_pos hda_pos _)) (Real.exp_pos _)
  set B : ℝ := q₁ + 1
  have hB_pos : 0 < B := by positivity
  set c_j0 : ℝ := min 1 L₂⁻¹ * B ^ (-(d : ℝ) - α) * ((d : ℝ) + α) ^ (-((d : ℝ) + α))
  have hc_j0_pos : 0 < c_j0 :=
    mul_pos (mul_pos (lt_min zero_lt_one (inv_pos.mpr hψ.L₂_pos))
      (Real.rpow_pos_of_pos hB_pos _)) (Real.rpow_pos_of_pos hda_pos _)
  set c_s0 : ℝ := c_step * min (T ^ (-(1 + (d : ℝ) / α))) c_j0
  have hc_s0_pos : 0 < c_s0 :=
    mul_pos hc_step_pos (lt_min (Real.rpow_pos_of_pos hT _) hc_j0_pos)
  set K_exp : ℝ := max 0 γ₂ * B ^ p_exp + 1
  have hK_exp_pos : 0 < K_exp := by positivity
  set κ_1 : ℝ := min 1 (c_s0 * V_ball * T / 9)
  have hκ_1_pos : 0 < κ_1 := lt_min zero_lt_one (by positivity)
  have hκ_1_le1 : κ_1 ≤ 1 := min_le_left _ _
  set K_const : ℝ := -Real.log κ_1
  have hK_const_nn : 0 ≤ K_const := neg_nonneg.mpr (Real.log_nonpos hκ_1_pos.le hκ_1_le1)
  set C₃ : ℝ := max 1 (max (γ_cc + 1) (3 + 3 * K_exp + 2 * K_const))
  have hC₃1 : 1 ≤ C₃ := le_max_left _ _
  have hC₃_cc : γ_cc + 1 ≤ C₃ := (le_max_left _ _).trans (le_max_right _ _)
  have hC₃_ch : 3 + 3 * K_exp + 2 * K_const ≤ C₃ := (le_max_right _ _).trans (le_max_right _ _)
  set c_ch_pre : ℝ := c_mass ^ 2 * (c_s0 / 9)
  have hc_ch_pre_pos : 0 < c_ch_pre := by positivity
  set c_tot : ℝ := min c_cc_pre c_ch_pre
  have hc_tot_pos : 0 < c_tot := lt_min hc_cc_pre_pos hc_ch_pre_pos
  set c : ℝ := max 1 c_tot⁻¹
  have hc1 : 1 ≤ c := le_max_left _ _
  have hcinv_le : c⁻¹ ≤ c_tot := by
    calc c⁻¹ ≤ (c_tot⁻¹)⁻¹ := (inv_le_inv₀ (zero_lt_one.trans_le hc1)
          (inv_pos.mpr hc_tot_pos)).mpr (le_max_right _ _)
      _ = c_tot := inv_inv c_tot
  refine ⟨C₃, hC₃1, c, hc1, fun {D} hD hDc hqc t ht x hxD y hy_comp hfar ↦ ?_⟩
  have hpD := hsys.killedFamily.isSymmetricSubMarkovDensity hD.isOpen
  have ht_pos : 0 < t := ht.1
  have ht_le : t ≤ T := ht.2
  have hyD : y ∈ D := connectedComponentIn_subset D x hy_comp
  set S : ℝ := (5 / 4 : ℝ) * ‖x - y‖
  have hS_ge1 : 1 ≤ S := by dsimp only [S]; linarith
  have hS_pos : 0 < S := zero_lt_one.trans_le hS_ge1
  have hTS_ge1 : 1 ≤ T * S / t := by
    rw [one_le_div ht_pos]; exact ht_le.trans (le_mul_of_one_le_right hT.le hS_ge1)
  set L : ℝ := Real.log (T * S / t)
  have hL_nn : 0 ≤ L := Real.log_nonneg hTS_ge1
  have hlog_eq : truncatedPosLog (T * S / t) = L := truncatedPosLog_of_one_le hTS_ge1
  set E_ch : ℝ := S * L ^ ((p_exp - 1) / p_exp)
  set E_min : ℝ := min E_ch (S ^ p_exp)
  have hE_min_nn : 0 ≤ E_min :=
    le_min (mul_nonneg hS_pos.le (Real.rpow_nonneg hL_nn _)) (Real.rpow_nonneg hS_pos.le _)
  have hbf_nn : 0 ≤ dirichletBoundaryFactor α D t x * dirichletBoundaryFactor α D t y :=
    mul_nonneg (dirichletBoundaryFactor_nonneg α D t x) (dirichletBoundaryFactor_nonneg α D t y)
  rw [stableLikeSmallTimeProfile_of_Ioo_one_top hβ1 hβtop ht_pos hT hS_ge1, hlog_eq]
  change c⁻¹ * dirichletBoundaryFactor α D t x * dirichletBoundaryFactor α D t y *
      (t * Real.exp (-C₃ * E_min)) ≤ pD D t x y
  by_cases hcase_cc : S ^ p_exp ≤ E_ch ∨ L < 1
  · -- Subcase 2a: single-jump bound from `exists_c1Holder_crossComponent_lower`.
    have hsingle_jump : c_cc⁻¹ * ((d : ℝ) + α) ^ (-((d : ℝ) + α)) *
        dirichletBoundaryFactor α D t x * dirichletBoundaryFactor α D t y *
        (t * Real.exp (-(γ_cc + 1) * S ^ p_exp)) ≤ pD D t x y := by
      have hcc_xy := hcc hD hDc t ht x hxD y hyD hfar
      have hSp_ge_S : S ≤ S ^ p_exp := by
        conv_lhs => rw [← Real.rpow_one S]
        exact Real.rpow_le_rpow_of_exponent_le hS_ge1 hp_gt1.le
      have hnorm_le_Sp : ‖x - y‖ ≤ S ^ p_exp :=
        (by dsimp only [S]; linarith : ‖x - y‖ ≤ S).trans hSp_ge_S
      have hnorm_pos : 0 < ‖x - y‖ := by linarith
      have hrpow_ge : ((d : ℝ) + α) ^ (-((d : ℝ) + α)) * Real.exp (-(S ^ p_exp)) ≤
          ‖x - y‖ ^ (-(d : ℝ) - α) := by
        have h1 : (S ^ p_exp) ^ (-((d : ℝ) + α)) ≤ ‖x - y‖ ^ (-(d : ℝ) - α) := by
          rw [show -(d : ℝ) - α = -((d : ℝ) + α) by ring]
          exact Real.rpow_le_rpow_of_nonpos hnorm_pos hnorm_le_Sp (by linarith)
        exact (rpow_neg_ge_const_mul_exp_neg hda_pos (Real.rpow_pos_of_pos hS_pos p_exp)).trans h1
      calc c_cc⁻¹ * ((d : ℝ) + α) ^ (-((d : ℝ) + α)) *
            dirichletBoundaryFactor α D t x * dirichletBoundaryFactor α D t y *
            (t * Real.exp (-(γ_cc + 1) * S ^ p_exp))
          = c_cc⁻¹ * dirichletBoundaryFactor α D t x * dirichletBoundaryFactor α D t y * t *
              (((d : ℝ) + α) ^ (-((d : ℝ) + α)) * Real.exp (-(S ^ p_exp))) *
              Real.exp (-γ_cc * S ^ p_exp) := by
              rw [show -(γ_cc + 1) * S ^ p_exp = -(S ^ p_exp) + (-γ_cc * S ^ p_exp) by ring,
                Real.exp_add]; ring
        _ ≤ c_cc⁻¹ * dirichletBoundaryFactor α D t x * dirichletBoundaryFactor α D t y * t *
              ‖x - y‖ ^ (-(d : ℝ) - α) * Real.exp (-γ_cc * S ^ p_exp) := by
              refine mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hrpow_ge ?_) (Real.exp_pos _).le
              have h1 : 0 ≤ c_cc⁻¹ * (dirichletBoundaryFactor α D t x *
                  dirichletBoundaryFactor α D t y) * t :=
                mul_nonneg (mul_nonneg (inv_nonneg.mpr (zero_le_one.trans hc_cc1)) hbf_nn) ht_pos.le
              linarith
        _ ≤ pD D t x y := hcc_xy
    have hexp_le : Real.exp (-(γ_cc + 1) * (Real.exp 1) ^ p_exp) * Real.exp (-C₃ * E_min) ≤
        Real.exp (-(γ_cc + 1) * S ^ p_exp) := by
      rcases hcase_cc with hSp_le | hL_lt1
      · have hE_eq : E_min = S ^ p_exp := min_eq_right hSp_le
        have h1 : Real.exp (-(γ_cc + 1) * (Real.exp 1) ^ p_exp) ≤ 1 :=
          Real.exp_le_one_iff.mpr
            (mul_nonpos_of_nonpos_of_nonneg (by linarith [hγ_cc1])
              (Real.rpow_nonneg (Real.exp_pos 1).le _))
        have h2 : Real.exp (-C₃ * E_min) ≤ Real.exp (-(γ_cc + 1) * S ^ p_exp) := by
          rw [hE_eq]
          exact Real.exp_le_exp.mpr
            (mul_le_mul_of_nonneg_right (neg_le_neg hC₃_cc) (Real.rpow_nonneg hS_pos.le p_exp))
        exact (mul_le_mul h1 h2 (Real.exp_pos _).le zero_le_one).trans_eq (one_mul _)
      · have hTS_lt : T * S / t < Real.exp 1 := by
          rwa [← Real.log_lt_iff_lt_exp (div_pos (mul_pos hT hS_pos) ht_pos)]
        have hS_lt_e : S < Real.exp 1 := by
          have h1 : T * S < Real.exp 1 * t := (div_lt_iff₀ ht_pos).mp hTS_lt
          have h2 : Real.exp 1 * t ≤ T * Real.exp 1 := by
            rw [mul_comm T]
            exact mul_le_mul_of_nonneg_left ht_le (Real.exp_pos 1).le
          exact lt_of_mul_lt_mul_left (h1.trans_le h2) hT.le
        have hSp_le_e : S ^ p_exp ≤ (Real.exp 1) ^ p_exp :=
          Real.rpow_le_rpow hS_pos.le hS_lt_e.le hp_pos.le
        have h1 : Real.exp (-(γ_cc + 1) * (Real.exp 1) ^ p_exp) ≤
            Real.exp (-(γ_cc + 1) * S ^ p_exp) :=
          Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hSp_le_e (by linarith [hγ_cc1]))
        have h2 : Real.exp (-C₃ * E_min) ≤ 1 :=
          Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith [hC₃1]) hE_min_nn)
        exact (mul_le_mul h1 h2 (Real.exp_pos _).le (Real.exp_pos _).le).trans_eq (mul_one _)
    have hc_le : c⁻¹ ≤ c_cc_pre := hcinv_le.trans (min_le_left _ _)
    calc c⁻¹ * dirichletBoundaryFactor α D t x * dirichletBoundaryFactor α D t y *
          (t * Real.exp (-C₃ * E_min))
        = c⁻¹ * (dirichletBoundaryFactor α D t x * dirichletBoundaryFactor α D t y *
            (t * Real.exp (-C₃ * E_min))) := by ring
      _ ≤ c_cc_pre * (dirichletBoundaryFactor α D t x * dirichletBoundaryFactor α D t y *
            (t * Real.exp (-C₃ * E_min))) :=
          mul_le_mul_of_nonneg_right hc_le
            (mul_nonneg hbf_nn (mul_nonneg ht_pos.le (Real.exp_pos _).le))
      _ = c_cc⁻¹ * ((d : ℝ) + α) ^ (-((d : ℝ) + α)) *
            dirichletBoundaryFactor α D t x * dirichletBoundaryFactor α D t y * t *
            (Real.exp (-(γ_cc + 1) * (Real.exp 1) ^ p_exp) * Real.exp (-C₃ * E_min)) := by
            dsimp only [c_cc_pre]; ring
      _ ≤ c_cc⁻¹ * ((d : ℝ) + α) ^ (-((d : ℝ) + α)) *
            dirichletBoundaryFactor α D t x * dirichletBoundaryFactor α D t y * t *
            Real.exp (-(γ_cc + 1) * S ^ p_exp) := by
            refine mul_le_mul_of_nonneg_left hexp_le ?_
            have h1 : 0 ≤ c_cc⁻¹ * ((d : ℝ) + α) ^ (-((d : ℝ) + α)) :=
              mul_nonneg (inv_nonneg.mpr (zero_le_one.trans hc_cc1))
                (Real.rpow_nonneg hda_pos.le _)
            have h2 : 0 ≤ (c_cc⁻¹ * ((d : ℝ) + α) ^ (-((d : ℝ) + α))) *
                (dirichletBoundaryFactor α D t x * dirichletBoundaryFactor α D t y) * t :=
              mul_nonneg (mul_nonneg h1 hbf_nn) ht_pos.le
            linarith
      _ = c_cc⁻¹ * ((d : ℝ) + α) ^ (-((d : ℝ) + α)) *
            dirichletBoundaryFactor α D t x * dirichletBoundaryFactor α D t y *
            (t * Real.exp (-(γ_cc + 1) * S ^ p_exp)) := by ring
      _ ≤ pD D t x y := hsingle_jump
  · -- Subcase 2b: `1 ≤ L` and `E_ch < S ^ p`, handled by `m`-step chaining at scale `A = L^(1/p)`.
    push Not at hcase_cc
    obtain ⟨hE_lt, hL_ge1⟩ := hcase_cc
    have hL_pos : 0 < L := zero_lt_one.trans_le hL_ge1
    have hE_eq : E_min = E_ch := min_eq_left hE_lt.le
    set A : ℝ := L ^ (1 / p_exp)
    have hA_ge1 : 1 ≤ A := Real.one_le_rpow hL_ge1 (by positivity)
    have hA_pos : 0 < A := zero_lt_one.trans_le hA_ge1
    have hAp_eq : A ^ p_exp = L := by
      dsimp only [A]
      rw [← Real.rpow_mul hL_pos.le, one_div_mul_cancel hp_pos.ne', Real.rpow_one]
    have hLA_eq : L / A = L ^ ((p_exp - 1) / p_exp) := by
      calc L / A
          = L ^ (1 : ℝ) / L ^ (1 / p_exp) := by rw [Real.rpow_one]
        _ = L ^ (1 - 1 / p_exp) := (Real.rpow_sub hL_pos _ _).symm
        _ = L ^ ((p_exp - 1) / p_exp) := by congr 1; field_simp [hp_pos.ne']
    have hA_lt_S : A < S := by
      by_contra hSA; push Not at hSA
      have h1 : S ^ (p_exp - 1) ≤ A ^ (p_exp - 1) :=
        Real.rpow_le_rpow hS_pos.le hSA (by linarith)
      have h2 : A ^ (p_exp - 1) = L ^ ((p_exp - 1) / p_exp) := by
        dsimp only [A]; rw [← Real.rpow_mul hL_pos.le, one_div_mul_eq_div]
      have h3 : S ^ p_exp = S * S ^ (p_exp - 1) := by
        calc S ^ p_exp
            = S ^ ((1 : ℝ) + (p_exp - 1)) := by congr 1; ring
          _ = S ^ (1 : ℝ) * S ^ (p_exp - 1) := Real.rpow_add hS_pos _ _
          _ = S * S ^ (p_exp - 1) := by rw [Real.rpow_one]
      rw [h2] at h1
      have h4 : S ^ p_exp ≤ E_ch := by
        rw [h3]; exact mul_le_mul_of_nonneg_left h1 hS_pos.le
      linarith
    have hSA_gt1 : 1 < S / A := (one_lt_div hA_pos).mpr hA_lt_S
    set m : ℕ := Nat.ceil (S / A) + 1
    have hm1 : 1 ≤ m := Nat.le_add_left 1 _
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
    have hm_ge : S / A ≤ (m : ℝ) := by
      have hceil : S / A ≤ (Nat.ceil (S / A) : ℝ) := Nat.le_ceil _
      dsimp only [m]; push_cast; linarith
    have hm1_le : ((m - 1 : ℕ) : ℝ) ≤ 2 * (S / A) := by
      have hsub : m - 1 = Nat.ceil (S / A) := Nat.add_sub_cancel _ 1
      have hceil : (Nat.ceil (S / A) : ℝ) < S / A + 1 := Nat.ceil_lt_add_one (by positivity)
      rw [hsub]; linarith
    have hm_le : (m : ℝ) ≤ 3 * (S / A) := by
      have hceil : (Nat.ceil (S / A) : ℝ) < S / A + 1 := Nat.ceil_lt_add_one (by positivity)
      dsimp only [m]; push_cast; linarith
    set s : ℝ := min (t / 3) s_max
    have hs_pos : 0 < s := lt_min (by positivity) hs_max_pos
    have hs_mem : s ∈ Ioc 0 T := ⟨hs_pos, (min_le_right _ _).trans hs_max_leT⟩
    have ht_mid_ge : t / 3 ≤ t - 2 * s := by have : s ≤ t / 3 := min_le_left _ _; linarith
    have ht_mid_pos : 0 < t - 2 * s := (by positivity : (0 : ℝ) < t / 3).trans_le ht_mid_ge
    set r_end : ℝ := ε * s ^ α⁻¹
    have hr_end_pos : 0 < r_end := mul_pos hε_pos (Real.rpow_pos_of_pos hs_pos _)
    have hr_end_le_ball : r_end ≤ r_ball :=
      (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow hs_pos.le (min_le_right _ _) (inv_nonneg.mpr hα.le))
        hε_pos.le).trans hε_smax
    set τ : ℝ := (t - 2 * s) / (m : ℝ)
    have hτ_pos : 0 < τ := div_pos ht_mid_pos hm_pos
    have hτ_leT : τ ≤ T := by
      have hm_ge1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
      calc τ ≤ (t - 2 * s) / 1 := div_le_div_of_nonneg_left ht_mid_pos.le zero_lt_one hm_ge1
        _ = t - 2 * s := div_one _
        _ ≤ T := by linarith
    set step : ℝ := q₁ * S / (m : ℝ) + 3 * h_push + 2 * r_ball + r_end / 2
    have hstep_pos : 0 < step := by
      have : 0 ≤ q₁ * S / (m : ℝ) := by positivity
      dsimp only [step]; linarith
    have hstep_le : step ≤ B * A := by
      have hqSm : q₁ * S / (m : ℝ) ≤ q₁ * A := by
        rw [div_le_iff₀ hm_pos]
        have h1 : S ≤ (m : ℝ) * A := (div_le_iff₀ hA_pos).mp hm_ge
        calc q₁ * S ≤ q₁ * ((m : ℝ) * A) := mul_le_mul_of_nonneg_left h1 hq₁_pos.le
          _ = q₁ * A * (m : ℝ) := by ring
      dsimp only [step, B]; linarith [hgeom_slack, hr_end_le_ball, hA_ge1]
    set M_step : ℝ := c_s0 * τ * Real.exp (-K_exp * L)
    have hM_nn : 0 ≤ M_step := by positivity
    have hM_le : M_step ≤ c_step * min (τ ^ (-(d : ℝ) / α))
        (τ * stableLikeRadialProfile β d α ψ step) := by
      dsimp only [M_step, c_s0]
      rw [show c_step * min (T ^ (-(1 + (d : ℝ) / α))) c_j0 * τ * Real.exp (-K_exp * L) =
          c_step * (min (T ^ (-(1 + (d : ℝ) / α))) c_j0 * τ * Real.exp (-K_exp * L)) by ring]
      refine mul_le_mul_of_nonneg_left (le_min ?_ ?_) hc_step_pos.le
      · have hexp1 : Real.exp (-K_exp * L) ≤ 1 :=
          Real.exp_le_one_iff.mpr
            (mul_nonpos_of_nonpos_of_nonneg (by linarith [hK_exp_pos]) hL_pos.le)
        calc min (T ^ (-(1 + (d : ℝ) / α))) c_j0 * τ * Real.exp (-K_exp * L)
            ≤ T ^ (-(1 + (d : ℝ) / α)) * τ * 1 :=
              mul_le_mul (mul_le_mul_of_nonneg_right (min_le_left _ _) hτ_pos.le) hexp1
                (Real.exp_pos _).le (by positivity)
          _ = T ^ (-(1 + (d : ℝ) / α)) * τ := mul_one _
          _ ≤ τ ^ (-(d : ℝ) / α) := rpow_neg_dim_ge_T_mul_tau hα hτ_pos hτ_leT
      · have hj_ge : c_j0 * Real.exp (-K_exp * L) ≤
            stableLikeRadialProfile β d α ψ step := by
          rw [stableLikeRadialProfile_of_ne_top_of_pos hβtop d α ψ hstep_pos]
          have hrpow_ge : B ^ (-(d : ℝ) - α) * (((d : ℝ) + α) ^ (-((d : ℝ) + α)) *
              Real.exp (-L)) ≤ step ^ (-(d : ℝ) - α) := by
            have hA_le_L : A ≤ L := by
              rw [← hAp_eq]; conv_lhs => rw [← Real.rpow_one A]
              exact Real.rpow_le_rpow_of_exponent_le hA_ge1 hp_gt1.le
            have hstep_le_BL : step ≤ B * L :=
              hstep_le.trans (mul_le_mul_of_nonneg_left hA_le_L hB_pos.le)
            have h1 : (B * L) ^ (-(d : ℝ) - α) ≤ step ^ (-(d : ℝ) - α) :=
              Real.rpow_le_rpow_of_nonpos hstep_pos hstep_le_BL
                (by linarith [Nat.cast_nonneg (α := ℝ) d])
            rw [Real.mul_rpow hB_pos.le hL_pos.le] at h1
            have h2 : ((d : ℝ) + α) ^ (-((d : ℝ) + α)) * Real.exp (-L) ≤
                L ^ (-(d : ℝ) - α) := by
              rw [show -(d : ℝ) - α = -((d : ℝ) + α) by ring]
              exact rpow_neg_ge_const_mul_exp_neg hda_pos hL_pos
            exact (mul_le_mul_of_nonneg_left h2 (Real.rpow_nonneg hB_pos.le _)).trans h1
          have hψ_ge : min 1 L₂⁻¹ * Real.exp (-(max 0 γ₂ * B ^ p_exp) * L) ≤ (ψ step)⁻¹ := by
            by_cases hst1 : step ≤ 1
            · rw [hψ.eq_one_of_mem_Ioc ⟨hstep_pos, hst1⟩, inv_one]
              have hexp1 : Real.exp (-(max 0 γ₂ * B ^ p_exp) * L) ≤ 1 :=
                Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
                  (neg_nonpos.mpr (mul_nonneg (le_max_left _ _) (Real.rpow_nonneg hB_pos.le _)))
                  hL_pos.le)
              exact (mul_le_mul (min_le_left _ _) hexp1 (Real.exp_pos _).le zero_le_one).trans_eq
                (mul_one 1)
            · push Not at hst1
              have hψ_hi : ψ step ≤ L₂ * Real.exp (max 0 γ₂ * B ^ p_exp * L) := by
                refine (hψ.bounds_of_ne_top hβtop hst1).2.trans
                  (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hψ.L₂_pos.le)
                have hsp : step ^ p_exp ≤ B ^ p_exp * L := by
                  calc step ^ p_exp ≤ (B * A) ^ p_exp :=
                        Real.rpow_le_rpow hstep_pos.le hstep_le hp_pos.le
                    _ = B ^ p_exp * A ^ p_exp := Real.mul_rpow hB_pos.le hA_pos.le
                    _ = B ^ p_exp * L := by rw [hAp_eq]
                have hγ_le : γ₂ * step ^ p_exp ≤ max 0 γ₂ * step ^ p_exp :=
                  mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg hstep_pos.le _)
                rw [mul_assoc]
                exact hγ_le.trans (mul_le_mul_of_nonneg_left hsp (le_max_left _ _))
              have hinv : L₂⁻¹ * Real.exp (-(max 0 γ₂ * B ^ p_exp) * L) ≤ (ψ step)⁻¹ := by
                rw [show -(max 0 γ₂ * B ^ p_exp) * L = -(max 0 γ₂ * B ^ p_exp * L) by ring,
                  Real.exp_neg, ← mul_inv_rev]
                exact (inv_le_inv₀ (mul_pos (Real.exp_pos _) hψ.L₂_pos)
                  (hψ.pos_of_pos hstep_pos)).mpr (by rwa [mul_comm])
              exact (mul_le_mul_of_nonneg_right (min_le_right _ _)
                (Real.exp_pos _).le).trans hinv
          calc c_j0 * Real.exp (-K_exp * L)
              = (B ^ (-(d : ℝ) - α) * (((d : ℝ) + α) ^ (-((d : ℝ) + α)) * Real.exp (-L))) *
                  (min 1 L₂⁻¹ * Real.exp (-(max 0 γ₂ * B ^ p_exp) * L)) := by
                  dsimp only [c_j0, K_exp]
                  rw [show -(max 0 γ₂ * B ^ p_exp + 1) * L =
                      (-L) + (-(max 0 γ₂ * B ^ p_exp) * L) by ring, Real.exp_add]; ring
            _ ≤ step ^ (-(d : ℝ) - α) * (ψ step)⁻¹ :=
                mul_le_mul hrpow_ge hψ_ge
                  (mul_nonneg (le_min zero_le_one (inv_nonneg.mpr hψ.L₂_pos.le))
                    (Real.exp_pos _).le) (Real.rpow_nonneg hstep_pos.le _)
        calc min (T ^ (-(1 + (d : ℝ) / α))) c_j0 * τ * Real.exp (-K_exp * L)
            ≤ c_j0 * τ * Real.exp (-K_exp * L) :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right (min_le_right _ _) hτ_pos.le) (Real.exp_pos _).le
          _ = τ * (c_j0 * Real.exp (-K_exp * L)) := by ring
          _ ≤ τ * stableLikeRadialProfile β d α ψ step :=
              mul_le_mul_of_nonneg_left hj_ge hτ_pos.le
    have hτ_ge_t9S : t / (9 * S) ≤ τ := by
      have h1 : t * A / (9 * S) ≤ τ := by
        dsimp only [τ]
        calc t * A / (9 * S)
            = (t / 3) / (3 * (S / A)) := by field_simp [hS_pos.ne', hA_pos.ne']; ring
          _ ≤ (t - 2 * s) / (m : ℝ) := div_le_div₀ (by positivity) ht_mid_ge hm_pos hm_le
      have h2 : t / (9 * S) ≤ t * A / (9 * S) :=
        div_le_div_of_nonneg_right (le_mul_of_one_le_right ht_pos.le hA_ge1) (by positivity)
      exact h2.trans h1
    have hexp_negL : Real.exp (-L) = t / (T * S) := by
      rw [Real.exp_neg, Real.exp_log (div_pos (mul_pos hT hS_pos) ht_pos), inv_div]
    have hstep_1st : (c_s0 / 9) * t * Real.exp (-(S + K_exp * L)) ≤ M_step := by
      have hS_inv : Real.exp (-S) ≤ S⁻¹ := by
        rw [Real.exp_neg]
        exact (inv_le_inv₀ (Real.exp_pos S) hS_pos).mpr (by linarith [Real.add_one_le_exp S])
      have hτ_1 : (t / 9) * Real.exp (-S) ≤ τ := by
        calc (t / 9) * Real.exp (-S)
            ≤ (t / 9) * S⁻¹ := mul_le_mul_of_nonneg_left hS_inv (by positivity)
          _ = t / (9 * S) := by ring
          _ ≤ τ := hτ_ge_t9S
      calc (c_s0 / 9) * t * Real.exp (-(S + K_exp * L))
          = c_s0 * ((t / 9) * Real.exp (-S)) * Real.exp (-K_exp * L) := by
              rw [neg_add, Real.exp_add, ← neg_mul]; ring_nf
        _ ≤ c_s0 * τ * Real.exp (-K_exp * L) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hτ_1 hc_s0_pos.le)
              (Real.exp_pos _).le
    have hstep_rest : Real.exp (-(K_const + 1 + K_exp) * L) ≤ M_step * V_ball := by
      have hτ_rest : (T / 9) * Real.exp (-L) ≤ τ := by
        calc (T / 9) * Real.exp (-L)
            = (T / 9) * (t / (T * S)) := by rw [hexp_negL]
          _ = t / (9 * S) := by field_simp [hT.ne', hS_pos.ne']
          _ ≤ τ := hτ_ge_t9S
      have hκ_eq : Real.exp (-K_const) = κ_1 := by
        dsimp only [K_const]; rw [neg_neg, Real.exp_log hκ_1_pos]
      calc Real.exp (-(K_const + 1 + K_exp) * L)
          ≤ Real.exp (-(K_const + (1 + K_exp) * L)) := by
            refine Real.exp_le_exp.mpr ?_
            have hK_le : K_const ≤ K_const * L := le_mul_of_one_le_right hK_const_nn hL_ge1
            linarith
        _ = Real.exp (-K_const) * (Real.exp (-L) * Real.exp (-K_exp * L)) := by
            rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
        _ = κ_1 * Real.exp (-L) * Real.exp (-K_exp * L) := by rw [hκ_eq]; ring
        _ ≤ (c_s0 * V_ball * T / 9) * Real.exp (-L) * Real.exp (-K_exp * L) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right (min_le_right _ _) (Real.exp_pos _).le)
              (Real.exp_pos _).le
        _ = c_s0 * ((T / 9) * Real.exp (-L)) * Real.exp (-K_exp * L) * V_ball := by ring
        _ ≤ M_step * V_ball :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hτ_rest hc_s0_pos.le) (Real.exp_pos _).le)
              hV_ball_pos.le
    have hM_prod_ge : (c_s0 / 9) * t * Real.exp (-C₃ * E_min) ≤
        M_step ^ m * V_ball ^ (m - 1) := by
      have hsplit : M_step ^ m * V_ball ^ (m - 1) = M_step * (M_step * V_ball) ^ (m - 1) := by
        have hm_pow : M_step ^ m = M_step * M_step ^ (m - 1) := by
          conv_lhs => rw [show m = (m - 1) + 1 by omega, pow_succ']
        rw [hm_pow, mul_assoc, ← mul_pow]
      have hpow_rest : Real.exp (-(((m - 1 : ℕ) : ℝ) * (K_const + 1 + K_exp) * L)) ≤
          (M_step * V_ball) ^ (m - 1) := by
        have h1 := pow_le_pow_left₀ (Real.exp_pos _).le hstep_rest (m - 1)
        rw [← Real.exp_nat_mul] at h1
        simpa only [show ((m - 1 : ℕ) : ℝ) * (-(K_const + 1 + K_exp) * L) =
            -(((m - 1 : ℕ) : ℝ) * (K_const + 1 + K_exp) * L) by ring] using h1
      have hS_le_E : S ≤ E_ch := by
        have h1 : 1 ≤ L ^ ((p_exp - 1) / p_exp) :=
          Real.one_le_rpow hL_ge1 (div_nonneg (by linarith) hp_pos.le)
        exact le_mul_of_one_le_right hS_pos.le h1
      have hL_le_E : L ≤ E_ch := by
        have hAL : A * L ^ ((p_exp - 1) / p_exp) = L := by
          rw [← hLA_eq, mul_div_cancel₀ L hA_pos.ne']
        rw [← hAL]
        exact mul_le_mul_of_nonneg_right hA_lt_S.le (Real.rpow_nonneg hL_pos.le _)
      have hm1L_le_2E : ((m - 1 : ℕ) : ℝ) * L ≤ 2 * E_ch := by
        calc ((m - 1 : ℕ) : ℝ) * L
            ≤ 2 * (S / A) * L := mul_le_mul_of_nonneg_right hm1_le hL_pos.le
          _ = 2 * (S * (L / A)) := by ring
          _ = 2 * E_ch := by rw [hLA_eq]
      have hexp_tot : S + K_exp * L + ((m - 1 : ℕ) : ℝ) * (K_const + 1 + K_exp) * L ≤
          C₃ * E_min := by
        rw [hE_eq]
        have h1 : ((m - 1 : ℕ) : ℝ) * (K_const + 1 + K_exp) * L ≤
            (K_const + 1 + K_exp) * (2 * E_ch) := by
          have hnn : 0 ≤ K_const + 1 + K_exp := by linarith [hK_const_nn, hK_exp_pos]
          have h2 := mul_le_mul_of_nonneg_left hm1L_le_2E hnn
          linarith
        have hE_nn : 0 ≤ E_ch := mul_nonneg hS_pos.le (Real.rpow_nonneg hL_pos.le _)
        have h3 : K_exp * L ≤ K_exp * E_ch := mul_le_mul_of_nonneg_left hL_le_E hK_exp_pos.le
        have h4 : (3 + 3 * K_exp + 2 * K_const) * E_ch ≤ C₃ * E_ch :=
          mul_le_mul_of_nonneg_right hC₃_ch hE_nn
        linarith
      rw [hsplit]
      calc (c_s0 / 9) * t * Real.exp (-C₃ * E_min)
          ≤ (c_s0 / 9) * t *
              Real.exp (-(S + K_exp * L + ((m - 1 : ℕ) : ℝ) * (K_const + 1 + K_exp) * L)) :=
            mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith [hexp_tot])) (by positivity)
        _ = ((c_s0 / 9) * t * Real.exp (-(S + K_exp * L))) *
              Real.exp (-(((m - 1 : ℕ) : ℝ) * (K_const + 1 + K_exp) * L)) := by
            rw [show -(S + K_exp * L + ((m - 1 : ℕ) : ℝ) * (K_const + 1 + K_exp) * L) =
                -(S + K_exp * L) + (-(((m - 1 : ℕ) : ℝ) * (K_const + 1 + K_exp) * L)) by ring,
              Real.exp_add]; ring
        _ ≤ M_step * (M_step * V_ball) ^ (m - 1) :=
            mul_le_mul hstep_1st hpow_rest (Real.exp_pos _).le hM_nn
    set M_fin : ℝ := (c_s0 / 9) * (t * Real.exp (-C₃ * E_min))
    have hM_fin_nn : 0 ≤ M_fin := by positivity
    have hbridge := twoStep_bridge_of_interior_lower hD.isOpen hpD hα hs_pos ht_mid_pos
      hc_mass_pos.le hM_fin_nn (hmass hD hDc s hs_mem x hxD) (hmass hD hDc s hs_mem y hyD)
      (fun u hu v hv ↦ by
        have h1 := hchain hD hDc hqc ht hxD hy_comp hfar hm1 hM_nn hM_le u hu v hv
        have h2 : M_fin ≤ M_step ^ m * V_ball ^ (m - 1) := by
          dsimp only [M_fin]; linarith [hM_prod_ge]
        exact h2.trans h1)
    have hc_le : c⁻¹ ≤ c_ch_pre := hcinv_le.trans (min_le_right _ _)
    calc c⁻¹ * dirichletBoundaryFactor α D t x * dirichletBoundaryFactor α D t y *
          (t * Real.exp (-C₃ * E_min))
        = c⁻¹ * (dirichletBoundaryFactor α D t x * dirichletBoundaryFactor α D t y *
            (t * Real.exp (-C₃ * E_min))) := by ring
      _ ≤ c_ch_pre * (dirichletBoundaryFactor α D t x * dirichletBoundaryFactor α D t y *
            (t * Real.exp (-C₃ * E_min))) :=
          mul_le_mul_of_nonneg_right hc_le
            (mul_nonneg hbf_nn (mul_nonneg ht_pos.le (Real.exp_pos _).le))
      _ = c_mass ^ 2 * dirichletBoundaryFactor α D t x * dirichletBoundaryFactor α D t y *
            M_fin := by dsimp only [c_ch_pre, M_fin]; ring
      _ ≤ pD D t x y := hbridge

/-- **Same-Component Far-Field Dirichlet Lower Bound** (Clause 2 of
`ProbabilityTheory.SatisfiesKimKimBoundaryBounds`): for $\beta > 1$ (covering both
$1 < \beta < \infty$ and $\beta = \infty$) and every uniform $C^{1,\eta}$ open set $D \subseteq
\mathbb{R}^d$ ($d \ge 1$, $\alpha / 2 < \eta \le 1$) with $D^c \ne \emptyset$ whose connected
components are $q_1$-quasiconvex, every $t \in (0, T]$ and $x \in D$, $y \in \mathrm{comp}_D(x)$
with $\|x - y\| \ge 4 / 5$ satisfy
$$c^{-1}\,\mathrm{bf}(t, x)\,\mathrm{bf}(t, y)\,\Psi^1_{C_3, \gamma, T}\!\bigl(t,
\tfrac{5}{4}\|x - y\|\bigr) \le p_D(t, x, y).$$ -/
theorem exists_c1Holder_quasiconvex_lower (hd : 1 ≤ d)
    (hsys : IsJumpHuntHeatKernel β α ψ κ p pD) (hβ1 : 1 < β) (γ : ℝ)
    {η r₀ Λ₀ q₁ T : ℝ} (hη_lo : α / 2 < η) (hη_hi : η ≤ 1)
    (hr₀ : 0 < r₀) (hΛ₀ : 0 < Λ₀) (hq₁ : 1 ≤ q₁) (hT : 0 < T) :
    ∃ C₃ ≥ (1 : ℝ), ∃ c ≥ (1 : ℝ), ∀ {D : Set (EuclideanSpace ℝ (Fin d))},
      IsC1HolderOpenSet η r₀ Λ₀ D → Dᶜ.Nonempty →
      (∀ z ∈ D, IsMetricQuasiconvex q₁ (connectedComponentIn D z)) →
        ∀ t ∈ Ioc 0 T, ∀ x ∈ D, ∀ y ∈ connectedComponentIn D x, (4 / 5 : ℝ) ≤ ‖x - y‖ →
          c⁻¹ * dirichletBoundaryFactor α D t x * dirichletBoundaryFactor α D t y *
            stableLikeSmallTimeProfile β d α C₃ γ T t ((5 / 4 : ℝ) * ‖x - y‖) ≤
            pD D t x y := by
  by_cases hβtop : β = ⊤
  · subst hβtop
    exact exists_c1Holder_quasiconvex_lower_top hd hsys γ hη_lo hη_hi hr₀ hΛ₀ hq₁ hT
  · exact exists_c1Holder_quasiconvex_lower_finite hd hsys hβ1 hβtop γ hη_lo hη_hi hr₀ hΛ₀ hq₁ hT

end QuasiconvexFarFieldLower

end ProbabilityTheory
