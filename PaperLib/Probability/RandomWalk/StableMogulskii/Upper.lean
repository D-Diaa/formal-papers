module

public import PaperLib.Probability.LevyProcess.StableExitRate
public import PaperLib.Probability.LevyProcess.StableProkhorov

import Mathlib.Probability.IdentDistribIndep
import TauCeti.Probability.Independence.InfinitePi

/-!
# Mogul'skii's Small-Deviation Upper Bound for Strictly $\alpha$-Stable Random Walks

This module proves Mogul'skii's small-deviation upper bound for centered i.i.d. random walks in
the domain of normal attraction of a strictly $\alpha$-stable Lévy process ($\alpha \in (1, 2)$),
in both the spectrally positive (right-tailed) and spectrally negative (left-tailed) regimes.

## Main declarations

* `ProbabilityTheory.mogulskii_upper_exp_of_right_tail`,
  `ProbabilityTheory.mogulskii_upper_exp_of_left_tail`: exponential small-deviation tube upper
  bound for centered i.i.d. walks with one-sided Pareto tails.
* `ProbabilityTheory.mogulskii_upper_log_of_right_tail`,
  `ProbabilityTheory.mogulskii_upper_log_of_left_tail`: logarithmic small-deviation tube upper
  bound under eventual positivity of the tube probability.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Real Set
open scoped ENNReal NNReal Topology unitInterval

namespace ProbabilityTheory

/-! ### Section 1: Analytic and Barrier Discretization Helpers -/

section AnalyticHelpers

private lemma exists_pos_gap_on_Icc {f g : ℝ → ℝ}
    (hf : ContinuousOn f (Icc 0 1)) (hg : ContinuousOn g (Icc 0 1))
    (hfg : ∀ t ∈ Icc (0 : ℝ) 1, f t < g t) :
    ∃ δ > 0, ∀ t ∈ Icc (0 : ℝ) 1, δ ≤ g t - f t := by
  obtain ⟨t₀, ht₀, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr zero_le_one) (hg.sub hf)
  exact ⟨g t₀ - f t₀, sub_pos.mpr (hfg t₀ ht₀), fun _ ht ↦ hmin ht⟩

private lemma exists_mogulskii_barrier_grid {α C₀ ε : ℝ} (hα : 0 < α) (hC₀ : 0 < C₀) (hε : 0 < ε)
    {f g : ℝ → ℝ} (hf : ContinuousOn f (Icc 0 1)) (hg : ContinuousOn g (Icc 0 1))
    (hfg : ∀ t ∈ Icc (0 : ℝ) 1, f t < g t) :
    ∃ (M L : ℕ) (η : ℝ), 0 < M ∧ 2 ≤ L ∧ 0 < η ∧
      (∀ k : Fin M, ∀ t ∈ Icc ((k : ℝ) / (M : ℝ)) (((k : ℝ) + 1) / (M : ℝ)),
        f ((k : ℝ) / (M : ℝ)) - η ≤ f t ∧ g t ≤ g ((k : ℝ) / (M : ℝ)) + η) ∧
      -(1 / (M : ℝ)) * (∑ k : Fin M, C₀ /
        ((g ((k : ℝ) / (M : ℝ)) - f ((k : ℝ) / (M : ℝ)) + 2 * η) *
          (1 + 1 / (L : ℝ))) ^ α) <
        -C₀ * (∫ s in (0 : ℝ)..1, (g s - f s) ^ (-α)) + ε := by
  obtain ⟨δ₀, hδ₀_pos, hδ₀⟩ := exists_pos_gap_on_Icc hf hg hfg
  let I₀ : ℝ := ∫ s in (0 : ℝ)..1, (g s - f s) ^ (-α)
  have hlim_L : Tendsto (fun L : ℕ ↦ -C₀ * I₀ / (1 + 1 / (L : ℝ)) ^ α) atTop (𝓝 (-C₀ * I₀)) := by
    have h1 : Tendsto (fun L : ℕ ↦ (1 : ℝ) + 1 / (L : ℝ)) atTop (𝓝 ((1 : ℝ) + 0)) :=
      tendsto_const_nhds.add tendsto_one_div_atTop_nhds_zero_nat
    rw [add_zero] at h1
    have h2 : Tendsto (fun L : ℕ ↦ ((1 : ℝ) + 1 / (L : ℝ)) ^ α) atTop (𝓝 ((1 : ℝ) ^ α)) :=
      (Real.continuousAt_rpow_const 1 α (Or.inl one_ne_zero)).tendsto.comp h1
    rw [Real.one_rpow] at h2
    have hdiv := (tendsto_const_nhds (x := -C₀ * I₀)).div h2 one_ne_zero
    rwa [div_one] at hdiv
  obtain ⟨L, hL2, hL_err⟩ := ((eventually_ge_atTop 2).and
    (hlim_L.eventually (Iio_mem_nhds (by linarith : -C₀ * I₀ < -C₀ * I₀ + ε / 2)))).exists
  let fac : ℝ := 1 + 1 / (L : ℝ)
  have hfac_pos : 0 < fac := by dsimp [fac]; positivity
  have hfacα_pos : 0 < fac ^ α := Real.rpow_pos_of_pos hfac_pos α
  let θ : ℝ := (ε / 2) * fac ^ α / C₀
  have hθ_pos : 0 < θ := by dsimp [θ]; positivity
  obtain ⟨t_max, ht_max, hmax_gf⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr zero_le_one)
    (hg.sub hf)
  let W_max : ℝ := g t_max - f t_max + 1
  have hδ₀_le_W : δ₀ ≤ W_max := (hδ₀ t_max ht_max).trans (by dsimp [W_max]; linarith)
  have hu_pow : UniformContinuousOn (fun w : ℝ ↦ w ^ (-α)) (Icc δ₀ W_max) :=
    isCompact_Icc.uniformContinuousOn_of_continuous fun w hw ↦
      continuousWithinAt_id.rpow_const (Or.inl (hδ₀_pos.trans_le hw.1).ne')
  obtain ⟨ξ, hξ_pos, hξ⟩ := Metric.uniformContinuousOn_iff.mp hu_pow θ hθ_pos
  let η : ℝ := min (1 / 4) (ξ / 8)
  have hη_pos : 0 < η := by dsimp [η]; positivity
  have h4η_lt_ξ : 4 * η < ξ := by
    have : η ≤ ξ / 8 := min_le_right _ _
    linarith
  have h4η_le_one : 4 * η ≤ 1 := by
    have : η ≤ 1 / 4 := min_le_left _ _
    linarith
  have huf : UniformContinuousOn f (Icc 0 1) := isCompact_Icc.uniformContinuousOn_of_continuous hf
  have hug : UniformContinuousOn g (Icc 0 1) := isCompact_Icc.uniformContinuousOn_of_continuous hg
  obtain ⟨δf, hδf_pos, hδf⟩ := Metric.uniformContinuousOn_iff.mp huf η hη_pos
  obtain ⟨δg, hδg_pos, hδg⟩ := Metric.uniformContinuousOn_iff.mp hug η hη_pos
  let M : ℕ := max 1 ⌈2 / min δf δg⌉₊
  have hM_pos : 0 < M := by positivity
  have hM_real_pos : (0 : ℝ) < M := Nat.cast_pos.mpr hM_pos
  have hstep_lt : 1 / (M : ℝ) < min δf δg := by
    have hδm : 0 < min δf δg := lt_min hδf_pos hδg_pos
    have h2 : 2 ≤ (M : ℝ) * min δf δg := (div_le_iff₀ hδm).mp
      ((Nat.le_ceil (2 / min δf δg)).trans (Nat.cast_le.mpr (le_max_right 1 _)))
    rw [div_lt_iff₀ hM_real_pos, mul_comm]; linarith
  have hgrid_mem (k : ℕ) (hk : k ≤ M) : (k : ℝ) / (M : ℝ) ∈ Icc (0 : ℝ) 1 :=
    ⟨div_nonneg (Nat.cast_nonneg k) hM_real_pos.le,
      div_le_one_of_le₀ (Nat.cast_le.mpr hk) hM_real_pos.le⟩
  have hvar : ∀ k : Fin M, ∀ t ∈ Icc ((k : ℝ) / (M : ℝ)) (((k : ℝ) + 1) / (M : ℝ)),
      (f ((k : ℝ) / (M : ℝ)) - η ≤ f t ∧ f t ≤ f ((k : ℝ) / (M : ℝ)) + η) ∧
        (g ((k : ℝ) / (M : ℝ)) - η ≤ g t ∧ g t ≤ g ((k : ℝ) / (M : ℝ)) + η) := by
    intro k t ht
    have hk_mem : (k : ℝ) / (M : ℝ) ∈ Icc (0 : ℝ) 1 := hgrid_mem k.1 k.2.le
    have hk1_mem : ((k : ℝ) + 1) / (M : ℝ) ∈ Icc (0 : ℝ) 1 := by
      simpa using hgrid_mem (k.1 + 1) (Nat.succ_le_of_lt k.2)
    have ht_mem : t ∈ Icc (0 : ℝ) 1 := ⟨hk_mem.1.trans ht.1, ht.2.trans hk1_mem.2⟩
    have hdist : dist t ((k : ℝ) / (M : ℝ)) ≤ 1 / (M : ℝ) := by
      rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr ht.1)]
      have : ((k : ℝ) + 1) / (M : ℝ) - (k : ℝ) / (M : ℝ) = 1 / (M : ℝ) := by ring
      linarith [ht.2]
    have hdf := abs_lt.mp (by
      simpa only [Real.dist_eq] using hδf t ht_mem _ hk_mem
        (hdist.trans_lt (hstep_lt.trans_le (min_le_left _ _))))
    have hdg := abs_lt.mp (by
      simpa only [Real.dist_eq] using hδg t ht_mem _ hk_mem
        (hdist.trans_lt (hstep_lt.trans_le (min_le_right _ _))))
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  refine ⟨M, L, η, hM_pos, hL2, hη_pos, fun k t ht ↦ ⟨(hvar k t ht).1.1, (hvar k t ht).2.2⟩, ?_⟩
  have hcont_pow : ContinuousOn (fun s ↦ (g s - f s) ^ (-α)) (Icc 0 1) := fun s hs ↦
    ((hg s hs).sub (hf s hs)).rpow_const (Or.inl (sub_pos.mpr (hfg s hs)).ne')
  have hpiece (k : Fin M) :
      (∫ s in ((k : ℝ) / (M : ℝ))..(((k : ℝ) + 1) / (M : ℝ)), (g s - f s) ^ (-α)) -
          θ / (M : ℝ) ≤
        (1 / (M : ℝ)) * (g ((k : ℝ) / (M : ℝ)) - f ((k : ℝ) / (M : ℝ)) + 2 * η) ^ (-α) := by
    set a_k : ℝ := (k : ℝ) / (M : ℝ)
    set b_k : ℝ := ((k : ℝ) + 1) / (M : ℝ)
    have hab : a_k ≤ b_k := div_le_div_of_nonneg_right (by linarith) hM_real_pos.le
    have hba : b_k - a_k = 1 / (M : ℝ) := by dsimp [a_k, b_k]; ring
    have ha_mem : a_k ∈ Icc (0 : ℝ) 1 := hgrid_mem k.1 k.2.le
    have hb_mem : b_k ∈ Icc (0 : ℝ) 1 := by
      simpa [b_k] using hgrid_mem (k.1 + 1) (Nat.succ_le_of_lt k.2)
    have hpt (s : ℝ) (hs : s ∈ Icc a_k b_k) :
        (g s - f s) ^ (-α) ≤ (g a_k - f a_k + 2 * η) ^ (-α) + θ := by
      have hs_mem : s ∈ Icc (0 : ℝ) 1 := ⟨ha_mem.1.trans hs.1, hs.2.trans hb_mem.2⟩
      have hvs := hvar k s hs
      have hw_s : g s - f s ∈ Icc δ₀ W_max :=
        ⟨hδ₀ s hs_mem, (show g s - f s ≤ g t_max - f t_max from hmax_gf hs_mem).trans
          (by dsimp [W_max]; linarith)⟩
      have hws4_mem : g s - f s + 4 * η ∈ Icc δ₀ W_max :=
        ⟨by linarith [hw_s.1],
          by linarith [show g s - f s ≤ g t_max - f t_max from hmax_gf hs_mem, h4η_le_one]⟩
      have hclose : dist (g s - f s) (g s - f s + 4 * η) < ξ := by
        rw [Real.dist_eq, show g s - f s - (g s - f s + 4 * η) = -(4 * η) by ring, abs_neg,
          abs_of_pos (by positivity)]
        exact h4η_lt_ξ
      have hdiff := abs_lt.mp (by
        simpa only [Real.dist_eq] using hξ _ hw_s _ hws4_mem hclose)
      have hmon : (g s - f s + 4 * η) ^ (-α) ≤ (g a_k - f a_k + 2 * η) ^ (-α) :=
        Real.rpow_le_rpow_of_nonpos
          (by linarith [hδ₀ a_k ha_mem])
          (by linarith [hvs.1.1, hvs.2.1])
          (neg_nonpos.mpr hα.le)
      linarith
    have hint_le := intervalIntegral.integral_mono_on (μ := volume) hab
      ((hcont_pow.mono (Icc_subset_Icc ha_mem.1 hb_mem.2)).intervalIntegrable_of_Icc hab)
      intervalIntegrable_const hpt
    rw [intervalIntegral.integral_const, smul_eq_mul, hba, mul_add,
      one_div_mul_eq_div (M : ℝ) θ] at hint_le
    linarith
  have hsum_int : (∑ k : Fin M, ∫ s in ((k : ℝ) / (M : ℝ))..(((k : ℝ) + 1) / (M : ℝ)),
      (g s - f s) ^ (-α)) = I₀ := by
    rw [Fin.sum_univ_eq_sum_range
      (fun k : ℕ ↦ ∫ s in ((k : ℝ) / (M : ℝ))..(((k : ℝ) + 1) / (M : ℝ)),
        (g s - f s) ^ (-α)) M]
    have hadj := intervalIntegral.sum_integral_adjacent_intervals (μ := volume)
      (a := fun k : ℕ ↦ (k : ℝ) / (M : ℝ)) (n := M) fun k hk ↦ by
        have hk0 : (k : ℝ) / (M : ℝ) ∈ Icc (0 : ℝ) 1 := hgrid_mem k hk.le
        have hk1 : ((k + 1 : ℕ) : ℝ) / (M : ℝ) ∈ Icc (0 : ℝ) 1 := hgrid_mem (k + 1) hk
        exact (hcont_pow.mono (Icc_subset_Icc hk0.1 hk1.2)).intervalIntegrable_of_Icc
          (div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_succ k) hM_real_pos.le)
    simp only [Nat.cast_zero, zero_div, div_self hM_real_pos.ne', Nat.cast_add, Nat.cast_one]
      at hadj
    exact hadj
  have hsum_piece := Finset.sum_le_sum fun k (_ : k ∈ Finset.univ) ↦ hpiece k
  rw [Finset.sum_sub_distrib, hsum_int, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_div_cancel₀ θ hM_real_pos.ne', ← Finset.mul_sum] at hsum_piece
  have hrew_lhs : -(1 / (M : ℝ)) * (∑ k : Fin M, C₀ /
      ((g ((k : ℝ) / (M : ℝ)) - f ((k : ℝ) / (M : ℝ)) + 2 * η) * fac) ^ α) =
      -(C₀ / fac ^ α) * ((1 / (M : ℝ)) * ∑ k : Fin M,
        (g ((k : ℝ) / (M : ℝ)) - f ((k : ℝ) / (M : ℝ)) + 2 * η) ^ (-α)) := by
    have hterm (k : Fin M) : C₀ / ((g ((k : ℝ) / (M : ℝ)) -
        f ((k : ℝ) / (M : ℝ)) + 2 * η) * fac) ^ α =
        (C₀ / fac ^ α) * (g ((k : ℝ) / (M : ℝ)) - f ((k : ℝ) / (M : ℝ)) + 2 * η) ^ (-α) := by
      have hw_pos : 0 < g ((k : ℝ) / (M : ℝ)) - f ((k : ℝ) / (M : ℝ)) + 2 * η := by
        linarith [hδ₀ _ (hgrid_mem k.1 k.2.le)]
      rw [Real.mul_rpow hw_pos.le hfac_pos.le, Real.rpow_neg hw_pos.le]
      field_simp [hfacα_pos.ne']
    simp_rw [hterm, ← Finset.mul_sum]; ring
  rw [hrew_lhs]
  have hmul_piece : -(C₀ / fac ^ α) * ((1 / (M : ℝ)) * ∑ k : Fin M,
      (g ((k : ℝ) / (M : ℝ)) - f ((k : ℝ) / (M : ℝ)) + 2 * η) ^ (-α)) ≤
      -(C₀ / fac ^ α) * (I₀ - θ) := by
    have := mul_le_mul_of_nonneg_left hsum_piece (div_nonneg hC₀.le hfacα_pos.le)
    linarith
  have hθ_eq : -(C₀ / fac ^ α) * (I₀ - θ) = -C₀ * I₀ / fac ^ α + ε / 2 := by
    dsimp [θ]; field_simp [hfacα_pos.ne', hC₀.ne']; ring
  linarith

end AnalyticHelpers

/-! ### Section 2: Finite-Grid Markov-Free Block Induction -/

section BlockInduction

private def gridCell (f₀ g₀ : ℝ) (L : ℕ) (ℓ : Fin L) : Set ℝ :=
  let a := fun m : ℕ ↦ f₀ + (m : ℝ) * ((g₀ - f₀) / (L : ℝ))
  if ℓ.1 + 1 < L then Ico (a ℓ.1) (a (ℓ.1 + 1)) else Icc (a ℓ.1) g₀

private lemma measurableSet_gridCell (f₀ g₀ : ℝ) (L : ℕ) (ℓ : Fin L) :
    MeasurableSet (gridCell f₀ g₀ L ℓ) := by
  dsimp only [gridCell]
  split_ifs
  · exact measurableSet_Ico
  · exact measurableSet_Icc

private lemma pairwiseDisjoint_gridCell {f₀ g₀ : ℝ} (hfg : f₀ < g₀) {L : ℕ} (hL : 1 ≤ L) :
    (↑(Finset.univ : Finset (Fin L)) : Set (Fin L)).PairwiseDisjoint (gridCell f₀ g₀ L) := by
  have hstep : 0 < (g₀ - f₀) / (L : ℝ) := div_pos (sub_pos.mpr hfg) (by exact_mod_cast hL)
  suffices hlt : ∀ ℓ₁ ℓ₂ : Fin L, ℓ₁ < ℓ₂ →
      Disjoint (gridCell f₀ g₀ L ℓ₁) (gridCell f₀ g₀ L ℓ₂) by
    intro ℓ₁ _ ℓ₂ _ hne
    rcases lt_or_gt_of_ne hne with h | h
    · exact hlt ℓ₁ ℓ₂ h
    · exact (hlt ℓ₂ ℓ₁ h).symm
  intro ℓ₁ ℓ₂ h12
  have h1L : ℓ₁.1 + 1 < L := lt_of_le_of_lt (Nat.succ_le_of_lt h12) ℓ₂.2
  have hle_a : f₀ + ((ℓ₁.1 + 1 : ℕ) : ℝ) * ((g₀ - f₀) / (L : ℝ)) ≤
      f₀ + (ℓ₂.1 : ℝ) * ((g₀ - f₀) / (L : ℝ)) := by
    have : ((ℓ₁.1 + 1 : ℕ) : ℝ) ≤ (ℓ₂.1 : ℝ) := Nat.cast_le.mpr (Nat.succ_le_of_lt h12)
    nlinarith
  rw [Set.disjoint_left]
  intro x hx₁ hx₂
  dsimp only [gridCell] at hx₁ hx₂
  rw [ite_eq_left h1L] at hx₁
  split_ifs at hx₂ with h2L
  · linarith [hx₁.2, hx₂.1]
  · linarith [hx₁.2, hx₂.1]

private lemma icc_subset_biUnion_gridCell {f₀ g₀ : ℝ} (hfg : f₀ < g₀) {L : ℕ} (hL : 1 ≤ L) :
    Icc f₀ g₀ ⊆ ⋃ ℓ ∈ (Finset.univ : Finset (Fin L)), gridCell f₀ g₀ L ℓ := by
  have hL_pos : (0 : ℝ) < L := by exact_mod_cast hL
  let step : ℝ := (g₀ - f₀) / (L : ℝ)
  have hstep : 0 < step := div_pos (sub_pos.mpr hfg) hL_pos
  intro x hx
  let idx : ℕ := min (L - 1) ⌊(x - f₀) / step⌋₊
  have hidx_lt : idx < L := lt_of_le_of_lt (min_le_left _ _) (Nat.sub_lt hL one_pos)
  refine mem_iUnion₂.mpr ⟨⟨idx, hidx_lt⟩, Finset.mem_univ _, ?_⟩
  have hlo : f₀ + (idx : ℝ) * step ≤ x := by
    have h1 : (idx : ℝ) ≤ (x - f₀) / step :=
      (Nat.cast_le.mpr (min_le_right _ _)).trans
        (Nat.floor_le (div_nonneg (sub_nonneg.mpr hx.1) hstep.le))
    have h2 := (le_div_iff₀ hstep).mp h1
    linarith
  dsimp only [gridCell]
  split_ifs with hlt
  · have hfl_lt : ⌊(x - f₀) / step⌋₊ < L - 1 := by
      by_contra hge
      have : idx = L - 1 := min_eq_left (le_of_not_gt hge)
      omega
    have hidx_fl : idx = ⌊(x - f₀) / step⌋₊ := min_eq_right hfl_lt.le
    refine ⟨hlo, ?_⟩
    have hlt_fl := (div_lt_iff₀ hstep).mp (Nat.lt_floor_add_one ((x - f₀) / step))
    rw [← hidx_fl] at hlt_fl
    change x < f₀ + ((idx + 1 : ℕ) : ℝ) * step
    push_cast; linarith
  · exact ⟨hlo, hx.2⟩

private lemma gridCell_bounds {f₀ g₀ : ℝ} {L : ℕ} (hL : 1 ≤ L) (ℓ : Fin L)
    {x : ℝ} (hx : x ∈ gridCell f₀ g₀ L ℓ) :
    f₀ + (ℓ.1 : ℝ) * ((g₀ - f₀) / (L : ℝ)) ≤ x ∧
      x ≤ f₀ + ((ℓ.1 : ℝ) + 1) * ((g₀ - f₀) / (L : ℝ)) := by
  have hL_pos : (0 : ℝ) < L := by exact_mod_cast hL
  dsimp only [gridCell] at hx
  split_ifs at hx with hlt
  · refine ⟨hx.1, ?_⟩
    have h2 := hx.2.le
    push_cast at h2; exact h2
  · have hℓ_eq : ℓ.1 + 1 = L := by omega
    have hrhs : f₀ + ((ℓ.1 : ℝ) + 1) * ((g₀ - f₀) / (L : ℝ)) = g₀ := by
      have : (ℓ.1 : ℝ) + 1 = (L : ℝ) := by exact_mod_cast hℓ_eq
      rw [this, mul_div_cancel₀ _ hL_pos.ne']; ring
    rw [hrhs]; exact hx

private lemma measurableSet_prefixEventSet (j₀ n : ℕ) (f g : ℝ → ℝ) (c₀ : ℝ) :
    MeasurableSet (⋂ j : Fin (j₀ + 1),
      {u : Fin j₀ → ℝ |
        f ((j.1 : ℝ) / (n : ℝ)) ≤ (∑ i : Fin j₀, if i.1 < j.1 then u i else 0) / c₀ ∧
        (∑ i : Fin j₀, if i.1 < j.1 then u i else 0) / c₀ ≤ g ((j.1 : ℝ) / (n : ℝ))}) := by
  refine MeasurableSet.iInter fun j ↦ ?_
  have hs : Measurable (fun u : Fin j₀ → ℝ ↦
      (∑ i : Fin j₀, if i.1 < j.1 then u i else 0) / c₀) :=
    (Finset.measurable_sum _ fun i _ ↦ by
      split_ifs
      · exact measurable_pi_apply i
      · exact measurable_const).div_const c₀
  exact (measurableSet_le measurable_const hs).inter (measurableSet_le hs measurable_const)

private lemma sum_fin_ite_lt {m : ℕ} (v : ℕ → ℝ) {r : ℕ} (hr : r ≤ m) :
    (∑ i : Fin m, if i.1 < r then v i.1 else 0) = ∑ i ∈ Finset.range r, v i := by
  rw [← Finset.sum_filter]
  refine Finset.sum_nbij (fun i : Fin m ↦ i.1) (fun i hi ↦ ?_) (fun _ _ _ _ h ↦ Fin.ext h)
    (fun a ha ↦ ⟨⟨a, lt_of_lt_of_le (Finset.mem_range.mp ha) hr⟩,
      by simp [Finset.mem_range.mp ha], rfl⟩) (fun _ _ ↦ rfl)
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
  exact Finset.mem_range.mpr hi

private lemma mem_prefixTube_iff {Ω : Type*} (X : ℕ → Ω → ℝ) (j₀ n : ℕ) (f g : ℝ → ℝ) (c₀ : ℝ)
    (ω : Ω) :
    (∀ j ≤ j₀, f ((j : ℝ) / (n : ℝ)) ≤ (∑ i ∈ Finset.range j, X i ω) / c₀ ∧
      (∑ i ∈ Finset.range j, X i ω) / c₀ ≤ g ((j : ℝ) / (n : ℝ))) ↔
      (fun i : Fin j₀ ↦ X i.1 ω) ∈ ⋂ j : Fin (j₀ + 1),
        {u : Fin j₀ → ℝ |
          f ((j.1 : ℝ) / (n : ℝ)) ≤ (∑ i : Fin j₀, if i.1 < j.1 then u i else 0) / c₀ ∧
          (∑ i : Fin j₀, if i.1 < j.1 then u i else 0) / c₀ ≤ g ((j.1 : ℝ) / (n : ℝ))} := by
  simp only [mem_iInter, mem_ofPred_eq]
  constructor
  · intro h j
    rw [sum_fin_ite_lt (fun i ↦ X i ω) (Nat.lt_succ_iff.mp j.2)]
    exact h j.1 (Nat.lt_succ_iff.mp j.2)
  · intro h j hj
    have h1 := h ⟨j, Nat.lt_succ_of_le hj⟩
    rwa [sum_fin_ite_lt (fun i ↦ X i ω) hj] at h1

private def cellShiftLower (f₀ g₀ : ℝ) (L : ℕ) (ℓ : Fin L) : ℝ :=
  -((ℓ.1 : ℝ) + 1) * ((g₀ - f₀) / (L : ℝ))

private def cellShiftUpper (f₀ g₀ : ℝ) (L : ℕ) (ℓ : Fin L) : ℝ :=
  (g₀ - f₀) - (ℓ.1 : ℝ) * ((g₀ - f₀) / (L : ℝ))

private lemma cellShift_width (f₀ g₀ : ℝ) {L : ℕ} (hL : 1 ≤ L) (ℓ : Fin L) :
    cellShiftUpper f₀ g₀ L ℓ - cellShiftLower f₀ g₀ L ℓ =
      (g₀ - f₀) * (1 + 1 / (L : ℝ)) := by
  have hL_pos : (0 : ℝ) < L := by exact_mod_cast hL
  dsimp only [cellShiftUpper, cellShiftLower]
  field_simp [hL_pos.ne']; ring

/-- **Single-block Markov-free step**: for an independent i.i.d. sequence `X` (where `X k` is only
assumed `AEMeasurable` via `HasLaw`), extending the tube survival event from horizon `j₀` to
`j₀ + m` inside a constant-barrier window `[f₀, g₀]` multiplies the probability by at most
`max_{ℓ : Fin L} P(∀ r ≤ m, cellShiftLower ≤ (∑_{i < r} X_i) / c₀ ≤ cellShiftUpper)`. -/
private lemma walk_tube_step_le_mul {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {μ : Measure ℝ} {X : ℕ → Ω → ℝ}
    (hIndep : iIndepFun X P) (hLaw : ∀ k, HasLaw (X k) μ P)
    {f g : ℝ → ℝ} {c₀ f₀ g₀ q : ℝ} (hfg₀ : f₀ < g₀) (hq : 0 ≤ q)
    {L : ℕ} (hL : 1 ≤ L) {j₀ m n : ℕ}
    (hwin : ∀ j, j₀ ≤ j → j ≤ j₀ + m →
      f₀ ≤ f ((j : ℝ) / (n : ℝ)) ∧ g ((j : ℝ) / (n : ℝ)) ≤ g₀)
    (hblock : ∀ ℓ : Fin L,
      (P {ω | ∀ r ≤ m,
        cellShiftLower f₀ g₀ L ℓ ≤ (∑ i ∈ Finset.range r, X i ω) / c₀ ∧
        (∑ i ∈ Finset.range r, X i ω) / c₀ ≤ cellShiftUpper f₀ g₀ L ℓ}).toReal ≤ q) :
    (P {ω | ∀ j ≤ j₀ + m,
      f ((j : ℝ) / (n : ℝ)) ≤ (∑ i ∈ Finset.range j, X i ω) / c₀ ∧
      (∑ i ∈ Finset.range j, X i ω) / c₀ ≤ g ((j : ℝ) / (n : ℝ))}).toReal ≤
      q * (P {ω | ∀ j ≤ j₀,
        f ((j : ℝ) / (n : ℝ)) ≤ (∑ i ∈ Finset.range j, X i ω) / c₀ ∧
        (∑ i ∈ Finset.range j, X i ω) / c₀ ≤ g ((j : ℝ) / (n : ℝ))}).toReal := by
  let X' : ℕ → Ω → ℝ := fun i ↦ (hLaw i).aemeasurable.mk (X i)
  have hX'_meas (i : ℕ) : Measurable (X' i) := (hLaw i).aemeasurable.measurable_mk
  have hX'_ae (i : ℕ) : X i =ᵐ[P] X' i := (hLaw i).aemeasurable.ae_eq_mk
  have hIndep' : iIndepFun X' P := hIndep.congr hX'_ae
  have hLaw' (i : ℕ) : HasLaw (X' i) μ P := (hLaw i).congr (hX'_ae i).symm
  have hall_ae (K : ℕ) : ∀ᵐ ω ∂P, ∀ i < K, X i ω = X' i ω :=
    ae_all_iff.mpr fun i ↦ (hX'_ae i).mono fun _ h _ ↦ h
  have hcongr_tube (J : ℕ) :
      P {ω | ∀ j ≤ J,
        f ((j : ℝ) / (n : ℝ)) ≤ (∑ i ∈ Finset.range j, X i ω) / c₀ ∧
        (∑ i ∈ Finset.range j, X i ω) / c₀ ≤ g ((j : ℝ) / (n : ℝ))} =
      P {ω | ∀ j ≤ J,
        f ((j : ℝ) / (n : ℝ)) ≤ (∑ i ∈ Finset.range j, X' i ω) / c₀ ∧
        (∑ i ∈ Finset.range j, X' i ω) / c₀ ≤ g ((j : ℝ) / (n : ℝ))} := by
    refine measure_congr ((hall_ae J).mono fun ω hω ↦ ?_)
    change (∀ j ≤ J, _) ↔ (∀ j ≤ J, _)
    refine forall₂_congr fun j hj ↦ ?_
    have hsum : ∑ i ∈ Finset.range j, X i ω = ∑ i ∈ Finset.range j, X' i ω :=
      Finset.sum_congr rfl fun i hi ↦ hω i (lt_of_lt_of_le (Finset.mem_range.mp hi) hj)
    rw [hsum]
  rw [hcongr_tube (j₀ + m), hcongr_tube j₀]
  let U : Ω → (Fin j₀ → ℝ) := fun ω i ↦ X' i.1 ω
  let V : Ω → (Fin m → ℝ) := fun ω i ↦ X' (j₀ + i.1) ω
  let V₀ : Ω → (Fin m → ℝ) := fun ω i ↦ X' i.1 ω
  have hU_meas : Measurable U := Measurable.of_eval fun i ↦ hX'_meas i.1
  let S₁ : Finset ℕ := Finset.range j₀
  let S₂ : Finset ℕ := (Finset.range m).image (j₀ + ·)
  have hdisj : Disjoint S₁ S₂ := Finset.disjoint_left.mpr fun a ha1 ha2 ↦ by
    rw [Finset.mem_range] at ha1
    rcases Finset.mem_image.mp ha2 with ⟨l, _, rfl⟩
    omega
  have hUV_indep : IndepFun U V P := by
    have hU_eq : U = (fun (w : S₁ → ℝ) (i : Fin j₀) ↦ w ⟨i.1, Finset.mem_range.mpr i.2⟩) ∘
        (fun ω (i : S₁) ↦ X' i.1 ω) := rfl
    have hV_eq : V = (fun (w : S₂ → ℝ) (i : Fin m) ↦
        w ⟨j₀ + i.1, Finset.mem_image.mpr ⟨i.1, Finset.mem_range.mpr i.2, rfl⟩⟩) ∘
        (fun ω (i : S₂) ↦ X' i.1 ω) := rfl
    rw [hU_eq, hV_eq]
    exact (hIndep'.indepFun_finset S₁ S₂ hdisj hX'_meas).comp
      (Measurable.of_eval fun _ ↦ measurable_pi_apply _)
      (Measurable.of_eval fun _ ↦ measurable_pi_apply _)
  have hVV₀_ident : IdentDistrib V V₀ P P :=
    IdentDistrib.pi
      (fun i ↦ ⟨(hX'_meas _).aemeasurable, (hX'_meas _).aemeasurable,
        by rw [(hLaw' (j₀ + i.1)).map_eq, (hLaw' i.1).map_eq]⟩)
      (hIndep'.precomp (g := fun i : Fin m ↦ j₀ + i.1)
        fun _ _ h ↦ Fin.ext (Nat.add_left_cancel h))
      (hIndep'.precomp (g := Fin.val) Fin.val_injective)
  let A_prev : Set (Fin j₀ → ℝ) :=
    ⋂ j : Fin (j₀ + 1),
      {u | f ((j.1 : ℝ) / (n : ℝ)) ≤ (∑ i : Fin j₀, if i.1 < j.1 then u i else 0) / c₀ ∧
        (∑ i : Fin j₀, if i.1 < j.1 then u i else 0) / c₀ ≤ g ((j.1 : ℝ) / (n : ℝ))}
  have hA_prev_meas : MeasurableSet A_prev := measurableSet_prefixEventSet j₀ n f g c₀
  let sumAll : (Fin j₀ → ℝ) → ℝ := fun u ↦ (∑ i : Fin j₀, u i) / c₀
  have hsumAll_meas : Measurable sumAll :=
    (Finset.measurable_sum _ fun i _ ↦ measurable_pi_apply i).div_const c₀
  let A_cell (ℓ : Fin L) : Set (Fin j₀ → ℝ) := A_prev ∩ sumAll ⁻¹' gridCell f₀ g₀ L ℓ
  have hA_cell_meas (ℓ : Fin L) : MeasurableSet (A_cell ℓ) :=
    hA_prev_meas.inter (hsumAll_meas (measurableSet_gridCell f₀ g₀ L ℓ))
  let B_cell (ℓ : Fin L) : Set (Fin m → ℝ) :=
    ⋂ r : Fin (m + 1),
      {v | cellShiftLower f₀ g₀ L ℓ ≤ (∑ i : Fin m, if i.1 < r.1 then v i else 0) / c₀ ∧
        (∑ i : Fin m, if i.1 < r.1 then v i else 0) / c₀ ≤ cellShiftUpper f₀ g₀ L ℓ}
  have hB_cell_meas (ℓ : Fin L) : MeasurableSet (B_cell ℓ) :=
    measurableSet_prefixEventSet m 1
      (fun _ ↦ cellShiftLower f₀ g₀ L ℓ) (fun _ ↦ cellShiftUpper f₀ g₀ L ℓ) c₀
  have hsub : {ω | ∀ j ≤ j₀ + m,
        f ((j : ℝ) / (n : ℝ)) ≤ (∑ i ∈ Finset.range j, X' i ω) / c₀ ∧
        (∑ i ∈ Finset.range j, X' i ω) / c₀ ≤ g ((j : ℝ) / (n : ℝ))} ⊆
      ⋃ ℓ ∈ (Finset.univ : Finset (Fin L)), (U ⁻¹' A_cell ℓ ∩ V ⁻¹' B_cell ℓ) := by
    intro ω hω
    have hprev : U ω ∈ A_prev :=
      (mem_prefixTube_iff X' j₀ n f g c₀ ω).mp fun j hj ↦ hω j (by omega)
    have hsum_j₀ : sumAll (U ω) = (∑ i ∈ Finset.range j₀, X' i ω) / c₀ := by
      dsimp only [sumAll, U]
      rw [← sum_fin_ite_lt (fun i ↦ X' i ω) le_rfl]
      congr 1; refine Finset.sum_congr rfl fun i _ ↦ by simp [i.2]
    have hj₀_in : sumAll (U ω) ∈ Icc f₀ g₀ := by
      rw [hsum_j₀]
      exact ⟨(hwin j₀ le_rfl (by omega)).1.trans (hω j₀ (by omega)).1,
        (hω j₀ (by omega)).2.trans (hwin j₀ le_rfl (by omega)).2⟩
    obtain ⟨ℓ, _, hℓ⟩ := mem_iUnion₂.mp (icc_subset_biUnion_gridCell hfg₀ hL hj₀_in)
    refine mem_iUnion₂.mpr ⟨ℓ, Finset.mem_univ ℓ, ⟨hprev, hℓ⟩, mem_iInter.mpr fun r ↦ ?_⟩
    simp only [mem_ofPred_eq]
    have hcell := gridCell_bounds hL ℓ hℓ
    rw [hsum_j₀] at hcell
    have hv_sum : (∑ i : Fin m, if i.1 < r.1 then V ω i else 0) / c₀ =
        (∑ i ∈ Finset.range (j₀ + r.1), X' i ω) / c₀ -
          (∑ i ∈ Finset.range j₀, X' i ω) / c₀ := by
      dsimp only [V]
      rw [sum_fin_ite_lt (fun i ↦ X' (j₀ + i) ω) (Nat.lt_succ_iff.mp r.2),
        Finset.sum_range_add, add_div, add_sub_cancel_left]
    rw [hv_sum]
    have hwr := hwin (j₀ + r.1) (by omega) (by omega)
    have hωr := hω (j₀ + r.1) (by omega)
    have hr_lo : f₀ ≤ (∑ i ∈ Finset.range (j₀ + r.1), X' i ω) / c₀ := hwr.1.trans hωr.1
    have hr_hi : (∑ i ∈ Finset.range (j₀ + r.1), X' i ω) / c₀ ≤ g₀ := hωr.2.trans hwr.2
    dsimp only [cellShiftLower, cellShiftUpper]
    exact ⟨by linarith [hcell.2], by linarith [hcell.1]⟩
  have hB_bound (ℓ : Fin L) : P (V ⁻¹' B_cell ℓ) ≤ ENNReal.ofReal q := by
    rw [hVV₀_ident.measure_mem_eq (hB_cell_meas ℓ)]
    have hV₀_eq : P (V₀ ⁻¹' B_cell ℓ) = P {ω | ∀ r ≤ m,
        cellShiftLower f₀ g₀ L ℓ ≤ (∑ i ∈ Finset.range r, X i ω) / c₀ ∧
        (∑ i ∈ Finset.range r, X i ω) / c₀ ≤ cellShiftUpper f₀ g₀ L ℓ} := by
      refine measure_congr ((hall_ae m).mono fun ω hω ↦ ?_)
      change (V₀ ω ∈ B_cell ℓ) ↔ (∀ r ≤ m, _)
      rw [← mem_prefixTube_iff X' m 1
        (fun _ ↦ cellShiftLower f₀ g₀ L ℓ) (fun _ ↦ cellShiftUpper f₀ g₀ L ℓ) c₀ ω]
      refine forall₂_congr fun r hr ↦ ?_
      have hsum : ∑ i ∈ Finset.range r, X' i ω = ∑ i ∈ Finset.range r, X i ω :=
        Finset.sum_congr rfl fun i hi ↦ (hω i (lt_of_lt_of_le (Finset.mem_range.mp hi) hr)).symm
      rw [hsum]
    rw [hV₀_eq, ← ENNReal.ofReal_toReal (measure_ne_top P _)]
    exact ENNReal.ofReal_le_ofReal (hblock ℓ)
  -- Disjointness of `U ⁻¹' A_cell ℓ` across `ℓ : Fin L` and union = `U ⁻¹' A_prev`:
  have hA_disj : (↑(Finset.univ : Finset (Fin L)) : Set (Fin L)).PairwiseDisjoint
      (fun ℓ ↦ U ⁻¹' A_cell ℓ) := by
    intro ℓ₁ h₁ ℓ₂ h₂ hne
    refine Set.disjoint_left.mpr fun ω hω₁ hω₂ ↦ ?_
    exact Set.disjoint_left.mp (pairwiseDisjoint_gridCell hfg₀ hL h₁ h₂ hne) hω₁.2 hω₂.2
  have hA_sum_le : (∑ ℓ : Fin L, P (U ⁻¹' A_cell ℓ)) ≤ P (U ⁻¹' A_prev) := by
    rw [← measure_biUnion_finset hA_disj (fun ℓ _ ↦ hU_meas (hA_cell_meas ℓ))]
    exact measure_mono (iUnion₂_subset fun ℓ _ _ hω ↦ hω.1)
  have hprev_eq : U ⁻¹' A_prev = {ω | ∀ j ≤ j₀,
      f ((j : ℝ) / (n : ℝ)) ≤ (∑ i ∈ Finset.range j, X' i ω) / c₀ ∧
      (∑ i ∈ Finset.range j, X' i ω) / c₀ ≤ g ((j : ℝ) / (n : ℝ))} := by
    ext ω; exact (mem_prefixTube_iff X' j₀ n f g c₀ ω).symm
  have hmeas_le : P {ω | ∀ j ≤ j₀ + m,
        f ((j : ℝ) / (n : ℝ)) ≤ (∑ i ∈ Finset.range j, X' i ω) / c₀ ∧
        (∑ i ∈ Finset.range j, X' i ω) / c₀ ≤ g ((j : ℝ) / (n : ℝ))} ≤
      ENNReal.ofReal q * P (U ⁻¹' A_prev) := by
    calc P {ω | ∀ j ≤ j₀ + m,
          f ((j : ℝ) / (n : ℝ)) ≤ (∑ i ∈ Finset.range j, X' i ω) / c₀ ∧
          (∑ i ∈ Finset.range j, X' i ω) / c₀ ≤ g ((j : ℝ) / (n : ℝ))}
        ≤ P (⋃ ℓ ∈ (Finset.univ : Finset (Fin L)), (U ⁻¹' A_cell ℓ ∩ V ⁻¹' B_cell ℓ)) :=
          measure_mono hsub
      _ ≤ ∑ ℓ : Fin L, P (U ⁻¹' A_cell ℓ ∩ V ⁻¹' B_cell ℓ) := measure_biUnion_finset_le _ _
      _ = ∑ ℓ : Fin L, P (U ⁻¹' A_cell ℓ) * P (V ⁻¹' B_cell ℓ) :=
          Finset.sum_congr rfl fun ℓ _ ↦
            hUV_indep.measure_inter_preimage_eq_mul _ _ (hA_cell_meas ℓ) (hB_cell_meas ℓ)
      _ ≤ ∑ ℓ : Fin L, P (U ⁻¹' A_cell ℓ) * ENNReal.ofReal q :=
          Finset.sum_le_sum fun ℓ _ ↦ mul_le_mul_right (hB_bound ℓ) _
      _ = (∑ ℓ : Fin L, P (U ⁻¹' A_cell ℓ)) * ENNReal.ofReal q := (Finset.sum_mul _ _ _).symm
      _ ≤ P (U ⁻¹' A_prev) * ENNReal.ofReal q := mul_le_mul_left hA_sum_le _
      _ = ENNReal.ofReal q * P (U ⁻¹' A_prev) := mul_comm _ _
  rw [hprev_eq] at hmeas_le
  exact (ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top P _))
    hmeas_le).trans_eq (by rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hq])

private lemma walk_tube_blocks_le_pow_mul {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {μ : Measure ℝ} {X : ℕ → Ω → ℝ}
    (hIndep : iIndepFun X P) (hLaw : ∀ k, HasLaw (X k) μ P)
    {f g : ℝ → ℝ} {c₀ f₀ g₀ q : ℝ} (hfg₀ : f₀ < g₀) (hq : 0 ≤ q)
    {L : ℕ} (hL : 1 ≤ L) {s m n : ℕ} :
    ∀ B : ℕ,
      (∀ j, s ≤ j → j ≤ s + B * m →
        f₀ ≤ f ((j : ℝ) / (n : ℝ)) ∧ g ((j : ℝ) / (n : ℝ)) ≤ g₀) →
      (∀ ℓ : Fin L,
        (P {ω | ∀ r ≤ m,
          cellShiftLower f₀ g₀ L ℓ ≤ (∑ i ∈ Finset.range r, X i ω) / c₀ ∧
          (∑ i ∈ Finset.range r, X i ω) / c₀ ≤ cellShiftUpper f₀ g₀ L ℓ}).toReal ≤ q) →
      (P {ω | ∀ j ≤ s + B * m,
        f ((j : ℝ) / (n : ℝ)) ≤ (∑ i ∈ Finset.range j, X i ω) / c₀ ∧
        (∑ i ∈ Finset.range j, X i ω) / c₀ ≤ g ((j : ℝ) / (n : ℝ))}).toReal ≤
        q ^ B * (P {ω | ∀ j ≤ s,
          f ((j : ℝ) / (n : ℝ)) ≤ (∑ i ∈ Finset.range j, X i ω) / c₀ ∧
          (∑ i ∈ Finset.range j, X i ω) / c₀ ≤ g ((j : ℝ) / (n : ℝ))}).toReal
  | 0, _, _ => by simp
  | B + 1, hwin, hblock => by
    have hstep := walk_tube_step_le_mul hIndep hLaw hfg₀ hq hL (j₀ := s + B * m) (m := m) (n := n)
      (fun j hj₁ hj₂ ↦ hwin j (by omega) (by rw [Nat.succ_mul, ← add_assoc]; exact hj₂)) hblock
    have hih := walk_tube_blocks_le_pow_mul hIndep hLaw hfg₀ hq hL B
      (fun j hj₁ hj₂ ↦ hwin j hj₁ (by rw [Nat.succ_mul]; omega)) hblock
    rw [Nat.succ_mul, ← add_assoc, pow_succ', mul_assoc]
    exact hstep.trans (mul_le_mul_of_nonneg_left hih hq)

private lemma walk_tube_mono_horizon {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsFiniteMeasure P] (X : ℕ → Ω → ℝ) (f g : ℝ → ℝ) (c₀ : ℝ) {J₁ J₂ n : ℕ} (hJ : J₁ ≤ J₂) :
    (P {ω | ∀ j ≤ J₂,
      f ((j : ℝ) / (n : ℝ)) ≤ (∑ i ∈ Finset.range j, X i ω) / c₀ ∧
      (∑ i ∈ Finset.range j, X i ω) / c₀ ≤ g ((j : ℝ) / (n : ℝ))}).toReal ≤
    (P {ω | ∀ j ≤ J₁,
      f ((j : ℝ) / (n : ℝ)) ≤ (∑ i ∈ Finset.range j, X i ω) / c₀ ∧
      (∑ i ∈ Finset.range j, X i ω) / c₀ ≤ g ((j : ℝ) / (n : ℝ))}).toReal :=
  ENNReal.toReal_mono (measure_ne_top P _) (measure_mono fun _ h j hj ↦ h j (hj.trans hJ))

private lemma walk_tube_multiwindow_le_prod {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {μ : Measure ℝ} {X : ℕ → Ω → ℝ}
    (hIndep : iIndepFun X P) (hLaw : ∀ k, HasLaw (X k) μ P)
    {f g : ℝ → ℝ} {c₀ : ℝ} {M L : ℕ} (hL : 1 ≤ L)
    {f_win g_win q_win : ℕ → ℝ} (hfg_win : ∀ k < M, f_win k < g_win k)
    (hq_win : ∀ k < M, 0 ≤ q_win k)
    {s_win : ℕ → ℕ} {B m n : ℕ}
    (hs_step : ∀ k < M, s_win k + B * m ≤ s_win (k + 1))
    (hs_end : s_win M ≤ n)
    (hwin : ∀ k < M, ∀ j, s_win k ≤ j → j ≤ s_win k + B * m →
      f_win k ≤ f ((j : ℝ) / (n : ℝ)) ∧ g ((j : ℝ) / (n : ℝ)) ≤ g_win k)
    (hblock : ∀ k < M, ∀ ℓ : Fin L,
      (P {ω | ∀ r ≤ m,
        cellShiftLower (f_win k) (g_win k) L ℓ ≤ (∑ i ∈ Finset.range r, X i ω) / c₀ ∧
        (∑ i ∈ Finset.range r, X i ω) / c₀ ≤ cellShiftUpper (f_win k) (g_win k) L ℓ}).toReal ≤
        q_win k) :
    (P {ω | ∀ j ≤ n,
      f ((j : ℝ) / (n : ℝ)) ≤ (∑ i ∈ Finset.range j, X i ω) / c₀ ∧
      (∑ i ∈ Finset.range j, X i ω) / c₀ ≤ g ((j : ℝ) / (n : ℝ))}).toReal ≤
      ∏ k ∈ Finset.range M, (q_win k) ^ B := by
  have hind : ∀ K ≤ M,
      (P {ω | ∀ j ≤ s_win K,
        f ((j : ℝ) / (n : ℝ)) ≤ (∑ i ∈ Finset.range j, X i ω) / c₀ ∧
        (∑ i ∈ Finset.range j, X i ω) / c₀ ≤ g ((j : ℝ) / (n : ℝ))}).toReal ≤
        ∏ k ∈ Finset.range K, (q_win k) ^ B := by
    intro K hKM
    induction K with
    | zero =>
      rw [Finset.range_zero, Finset.prod_empty]
      exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using prob_le_one)
    | succ K ih =>
      have hK_lt : K < M := Nat.lt_of_succ_le hKM
      have hmono := walk_tube_mono_horizon P X f g c₀ (n := n) (hs_step K hK_lt)
      have hblk := walk_tube_blocks_le_pow_mul hIndep hLaw (hfg_win K hK_lt) (hq_win K hK_lt) hL B
        (hwin K hK_lt) (hblock K hK_lt)
      rw [Finset.prod_range_succ, mul_comm]
      exact (hmono.trans hblk).trans
        (mul_le_mul_of_nonneg_left (ih hK_lt.le) (pow_nonneg (hq_win K hK_lt) B))
  exact (walk_tube_mono_horizon P X f g c₀ hs_end).trans (hind M le_rfl)

end BlockInduction

/-! ### Section 3: Portmanteau Block Strip Asymptotics and Scaling -/

section BlockStripBound

private lemma levy_posD01_strip_le_stableStripSupProb {α c₀ u v : ℝ}
    (hα : α ∈ Ioo 1 2) (hc₀ : 0 < c₀) (hu : u ≤ 0) (hv : 0 ≤ v) (huv : u < v) :
    (strictlyAlphaStableLaw α c₀
      {ω | ∀ t : I,
        u ≤ strictlyAlphaStablePosD01 α c₀ ω t ∧
          strictlyAlphaStablePosD01 α c₀ ω t ≤ v}).toReal ≤
      stableStripSupProb α c₀ (1 / (v - u) ^ α) := by
  let w : ℝ := v - u
  have hw : 0 < w := sub_pos.mpr huv
  let x₀ : ℝ := -(u + v) / (2 * w)
  have hx₀ : |x₀| ≤ 1 / 2 := by
    have h2w : 0 < 2 * w := mul_pos two_pos hw
    have habs : |-(u + v)| ≤ w := by
      rw [abs_neg]
      exact abs_le.mpr ⟨by dsimp [w]; linarith, by dsimp [w]; linarith⟩
    dsimp only [x₀]
    rw [abs_div, abs_of_pos h2w]
    exact (div_le_div_iff₀ h2w two_pos).mpr (by linarith)
  have heq_set : {ω | ∀ t : I,
        u ≤ strictlyAlphaStablePosD01 α c₀ ω t ∧
          strictlyAlphaStablePosD01 α c₀ ω t ≤ v} =
      {ω | ∀ s ∈ Icc (0 : ℝ) 1,
        |(-(u + v) / 2) + strictlyAlphaStablePosProcess α c₀ s ω| ≤ w / 2} := by
    ext ω
    simp only [mem_ofPred_eq, strictlyAlphaStablePosD01_apply, abs_le]
    constructor
    · intro h s hs
      have h1 := h ⟨s, hs⟩
      dsimp only [w]
      exact ⟨by linarith [h1.1], by linarith [h1.2]⟩
    · intro h t
      have h1 := h t.1 t.2
      dsimp only [w] at h1
      exact ⟨by linarith [h1.1], by linarith [h1.2]⟩
  have hscale := strictlyAlphaStableLaw_strip_scale hα.1 hα.2 hc₀ (lam := w) hw x₀ (1 / 2)
    (by positivity : 0 ≤ 1 / w ^ α)
  have hwα_pos : 0 < w ^ α := Real.rpow_pos_of_pos hw α
  rw [mul_one_div_cancel hwα_pos.ne',
    show w * x₀ = -(u + v) / 2 by dsimp [x₀]; field_simp [hw.ne'],
    show w * (1 / 2 : ℝ) = w / 2 by ring] at hscale
  rw [heq_set, ← hscale]
  exact strip_stay_le_stableStripSupProb hx₀

private lemma eventually_block_strip_prob_le_of_right_tail {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {X : ℕ → Ω → ℝ} {α c : ℝ} (hα : α ∈ Ioo 1 2) (hc : 0 < c)
    (hIndep : iIndepFun X P) (hLaw : ∀ k, HasLaw (X k) μ P)
    (hInt : Integrable id μ) (hMean : ∫ x, x ∂μ = 0)
    (hRight : Tendsto (fun y : ℝ ↦ y ^ α * μ.real (Ici y)) atTop (𝓝 c))
    (hLeft : Tendsto (fun y : ℝ ↦ y ^ α * μ.real (Iic (-y))) atTop (𝓝 0))
    {cn : ℕ → ℝ} (hcn_pos : ∀ n, 0 < cn n) (hcn_top : Tendsto cn atTop atTop)
    {A a b q : ℝ} (hA : 0 < A) (ha : a ≤ 0) (hb : 0 ≤ b) (hab : a < b)
    (hq_gt : stableStripSupProb α ((stableAttrScale α c : ℝ) ^ α)
      (A / (b - a) ^ α) < q) :
    ∀ᶠ n : ℕ in atTop,
      (P {ω | ∀ r ≤ ⌈A * (cn n) ^ α⌉₊,
        a ≤ (∑ i ∈ Finset.range r, X i ω) / cn n ∧
          (∑ i ∈ Finset.range r, X i ω) / cn n ≤ b}).toReal ≤ q := by
  let c₀ : ℝ := (stableAttrScale α c : ℝ) ^ α
  have hc₀ : 0 < c₀ := Real.rpow_pos_of_pos (NNReal.coe_pos.mpr (stableAttrScale_pos hα hc)) α
  have hα_pos : 0 < α := by linarith [hα.1]
  have hA_rpow : 0 < A ^ (-(1 / α)) := Real.rpow_pos_of_pos hA _
  let u : ℝ := A ^ (-(1 / α)) * a
  let v : ℝ := A ^ (-(1 / α)) * b
  have hu : u ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hA_rpow.le ha
  have hv : 0 ≤ v := mul_nonneg hA_rpow.le hb
  have huv : u < v := mul_lt_mul_of_pos_left hab hA_rpow
  have hvu_pow : (v - u) ^ α = (b - a) ^ α / A := by
    have hvu : v - u = A ^ (-(1 / α)) * (b - a) := by dsimp only [u, v]; ring
    rw [hvu, Real.mul_rpow hA_rpow.le (sub_pos.mpr hab).le, ← Real.rpow_mul hA.le,
      neg_mul, one_div_mul_cancel hα_pos.ne', Real.rpow_neg_one, inv_mul_eq_div]
  have hlevy_le :
      strictlyAlphaStableLaw α c₀
        {ω | ∀ t : I,
          u ≤ strictlyAlphaStablePosD01 α c₀ ω t ∧
            strictlyAlphaStablePosD01 α c₀ ω t ≤ v} < ENNReal.ofReal q := by
    have htoReal := levy_posD01_strip_le_stableStripSupProb (c₀ := c₀) hα hc₀ hu hv huv
    rw [hvu_pow, one_div_div] at htoReal
    have hlt_q : (strictlyAlphaStableLaw α c₀
        {ω | ∀ t : I,
          u ≤ strictlyAlphaStablePosD01 α c₀ ω t ∧
            strictlyAlphaStablePosD01 α c₀ ω t ≤ v}).toReal < q := htoReal.trans_lt hq_gt
    have hq_pos : 0 < q := (stableStripSupProb_nonneg α c₀ _).trans_lt hq_gt
    exact (ENNReal.ofReal_toReal (measure_ne_top (strictlyAlphaStableLaw α c₀) _)) ▸
      (ENNReal.ofReal_lt_ofReal_iff hq_pos).mpr hlt_q
  have hlimsup := limsup_measure_walk_strip_Icc_le_of_right_tail hα hc hIndep hLaw hInt hMean
    hRight hLeft u v
  have hev_m : ∀ᶠ m : ℕ in atTop,
      P {ω | ∀ k ≤ m,
        u ≤ (m : ℝ) ^ (-(1 / α)) * ∑ j ∈ Finset.range k, X j ω ∧
          (m : ℝ) ^ (-(1 / α)) * ∑ j ∈ Finset.range k, X j ω ≤ v} < ENNReal.ofReal q :=
    eventually_lt_of_limsup_lt (hlimsup.trans_lt hlevy_le) ⟨1, eventually_map.mpr
      (Eventually.of_forall fun _ ↦ prob_le_one)⟩
  have hr_top : Tendsto (fun n : ℕ ↦ ⌈A * (cn n) ^ α⌉₊) atTop atTop :=
    tendsto_atTop.mpr fun N ↦
      ((((tendsto_rpow_atTop hα_pos).comp hcn_top).const_mul_atTop hA).eventually
        (eventually_ge_atTop (N : ℝ))).mono fun n hn ↦
          Nat.cast_le.mp (hn.trans (Nat.le_ceil (A * (cn n) ^ α)))
  filter_upwards [hr_top.eventually hev_m] with n hn
  set m : ℕ := ⌈A * (cn n) ^ α⌉₊
  have hAcn_pos : 0 < A * (cn n) ^ α := mul_pos hA (Real.rpow_pos_of_pos (hcn_pos n) α)
  have hm_ge : A * (cn n) ^ α ≤ (m : ℝ) := Nat.le_ceil _
  have hm_pos : 0 < (m : ℝ) := hAcn_pos.trans_le hm_ge
  have hscale_le : (m : ℝ) ^ (-(1 / α)) ≤ A ^ (-(1 / α)) / cn n := by
    have h1 : A ^ (1 / α) * cn n ≤ (m : ℝ) ^ (1 / α) := by
      have hpow := Real.rpow_le_rpow hAcn_pos.le hm_ge (by positivity : (0 : ℝ) ≤ 1 / α)
      rwa [Real.mul_rpow hA.le (Real.rpow_nonneg (hcn_pos n).le α),
        ← Real.rpow_mul (hcn_pos n).le, mul_one_div_cancel hα_pos.ne', Real.rpow_one] at hpow
    have hinv := inv_anti₀ (mul_pos (Real.rpow_pos_of_pos hA _) (hcn_pos n)) h1
    calc (m : ℝ) ^ (-(1 / α))
        = ((m : ℝ) ^ (1 / α))⁻¹ := Real.rpow_neg hm_pos.le (1 / α)
      _ ≤ (A ^ (1 / α) * cn n)⁻¹ := hinv
      _ = A ^ (-(1 / α)) / cn n := by
          rw [mul_inv, ← Real.rpow_neg hA.le, ← div_eq_mul_inv]
  have hscale_nn : 0 ≤ (m : ℝ) ^ (-(1 / α)) := Real.rpow_nonneg hm_pos.le _
  have hsub : {ω | ∀ r ≤ m,
        a ≤ (∑ i ∈ Finset.range r, X i ω) / cn n ∧
          (∑ i ∈ Finset.range r, X i ω) / cn n ≤ b} ⊆
      {ω | ∀ r ≤ m,
        u ≤ (m : ℝ) ^ (-(1 / α)) * ∑ i ∈ Finset.range r, X i ω ∧
          (m : ℝ) ^ (-(1 / α)) * ∑ i ∈ Finset.range r, X i ω ≤ v} := by
    intro ω hω r hr
    have h1 := hω r hr
    set S := ∑ i ∈ Finset.range r, X i ω
    have hS_lo : u ≤ (A ^ (-(1 / α)) / cn n) * S := by
      dsimp only [u]
      exact (mul_le_mul_of_nonneg_left h1.1 hA_rpow.le).trans_eq
        (by field_simp [(hcn_pos n).ne'])
    have hS_hi : (A ^ (-(1 / α)) / cn n) * S ≤ v := by
      dsimp only [v]
      exact (by field_simp [(hcn_pos n).ne'] :
        (A ^ (-(1 / α)) / cn n) * S = A ^ (-(1 / α)) * (S / cn n)).trans_le
        (mul_le_mul_of_nonneg_left h1.2 hA_rpow.le)
    rcases le_or_gt 0 S with hS | hS
    · exact ⟨hu.trans (mul_nonneg hscale_nn hS),
        (mul_le_mul_of_nonneg_right hscale_le hS).trans hS_hi⟩
    · exact ⟨hS_lo.trans (mul_le_mul_of_nonpos_right hscale_le hS.le),
        (mul_nonpos_of_nonneg_of_nonpos hscale_nn hS.le).trans hv⟩
  have hq_nn : 0 ≤ q := (stableStripSupProb_nonneg α c₀ _).trans hq_gt.le
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top ((measure_mono hsub).trans hn.le)).trans_eq
    (ENNReal.toReal_ofReal hq_nn)

end BlockStripBound

/-! ### Section 4: Mogul'skii's Small-Deviation Upper Bound -/

section MogulskiiUpperBound

private lemma tendsto_block_packing_ratio {α A : ℝ} {M : ℕ} {cn : ℕ → ℝ}
    (hα_pos : 0 < α) (hA_pos : 0 < A) (hM_pos : 0 < M)
    (hcn_pos : ∀ n, 0 < cn n) (hcn_top : Tendsto cn atTop atTop)
    (hcn_div : Tendsto (fun n : ℕ ↦ cn n / (n : ℝ) ^ (1 / α)) atTop (𝓝 0)) :
    Tendsto
      (fun n : ℕ ↦
        ((((n / M - 1) / ⌈A * (cn n) ^ α⌉₊ : ℕ) : ℝ) * A * (M : ℝ)) /
          ((n : ℝ) / (cn n) ^ α))
      atTop (𝓝 1) := by
  have hM_real_pos : (0 : ℝ) < M := Nat.cast_pos.mpr hM_pos
  have hcn_div_n : Tendsto (fun n : ℕ ↦ (cn n) ^ α / (n : ℝ)) atTop (𝓝 0) := by
    have hpow := (Real.continuousAt_rpow_const 0 α (Or.inr hα_pos.le)).tendsto.comp hcn_div
    rw [Real.zero_rpow hα_pos.ne'] at hpow
    refine hpow.congr' ((eventually_ge_atTop 1).mono fun n hn ↦ ?_)
    have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    dsimp only [Function.comp_def]
    rw [Real.div_rpow (hcn_pos n).le (Real.rpow_nonneg hn0.le _),
      ← Real.rpow_mul hn0.le, one_div_mul_cancel hα_pos.ne', Real.rpow_one]
  let r_n (n : ℕ) : ℕ := ⌈A * (cn n) ^ α⌉₊
  let B_n (n : ℕ) : ℕ := (n / M - 1) / r_n n
  have hr_ratio : Tendsto (fun n : ℕ ↦ (r_n n : ℝ) / (A * (cn n) ^ α)) atTop (𝓝 1) := by
    have hinv_top : Tendsto (fun n : ℕ ↦ (A * (cn n) ^ α)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (((tendsto_rpow_atTop hα_pos).comp hcn_top).const_mul_atTop
        hA_pos)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa only [add_zero] using tendsto_const_nhds.add hinv_top)
      (Eventually.of_forall fun n ↦
        (one_le_div (mul_pos hA_pos (Real.rpow_pos_of_pos (hcn_pos n) α))).mpr (Nat.le_ceil _))
      ((eventually_ge_atTop 0).mono fun n _ ↦ ?_)
    have hden : 0 < A * (cn n) ^ α := mul_pos hA_pos (Real.rpow_pos_of_pos (hcn_pos n) α)
    rw [div_le_iff₀ hden, one_add_mul, inv_mul_cancel₀ hden.ne']
    exact (Nat.ceil_lt_add_one hden.le).le
  have hinv_ratio : Tendsto (fun n : ℕ ↦ (A * (cn n) ^ α) / (r_n n : ℝ)) atTop (𝓝 1) := by
    simpa only [inv_one] using (hr_ratio.inv₀ one_ne_zero).congr fun n ↦ inv_div _ _
  have hrem : Tendsto (fun n : ℕ ↦ 3 * A * (M : ℝ) * ((cn n) ^ α / (n : ℝ))) atTop (𝓝 0) := by
    simpa only [mul_zero] using hcn_div_n.const_mul (3 * A * (M : ℝ))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (by simpa only [sub_zero] using hinv_ratio.sub hrem) hinv_ratio ?_ ?_
  · filter_upwards [eventually_ge_atTop M] with n hn
    have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr (hM_pos.trans_le hn)
    have hcnα_pos : 0 < (cn n) ^ α := Real.rpow_pos_of_pos (hcn_pos n) α
    have hr_ge1 : 1 ≤ r_n n := Nat.ceil_pos.mpr (mul_pos hA_pos hcnα_pos)
    have hr_pos : (0 : ℝ) < r_n n := Nat.cast_pos.mpr hr_ge1
    have hdiv_ge1 : 1 ≤ n / M := (Nat.le_div_iff_mul_le hM_pos).mpr (by omega)
    have hdiv_M : (n : ℝ) - (M : ℝ) ≤ ((n / M : ℕ) : ℝ) * (M : ℝ) := by
      have hmod := Nat.div_add_mod n M
      have hlt : n % M < M := Nat.mod_lt n hM_pos
      have hcast : ((n / M : ℕ) : ℝ) * (M : ℝ) + ((n % M : ℕ) : ℝ) = (n : ℝ) := by
        have := congrArg (Nat.cast (R := ℝ)) hmod
        push_cast at this; linarith
      have hlt_r : ((n % M : ℕ) : ℝ) ≤ (M : ℝ) := Nat.cast_le.mpr hlt.le
      linarith
    have hdiv_r : (((n / M - 1 : ℕ) : ℝ)) - (r_n n : ℝ) ≤ (B_n n : ℝ) * (r_n n : ℝ) := by
      dsimp only [B_n]
      have hmod := Nat.div_add_mod (n / M - 1) (r_n n)
      have hlt : (n / M - 1) % r_n n < r_n n := Nat.mod_lt _ hr_ge1
      have hcast : ((((n / M - 1) / r_n n : ℕ) : ℝ) * (r_n n : ℝ)) +
          ((((n / M - 1) % r_n n : ℕ) : ℝ)) = ((n / M - 1 : ℕ) : ℝ) := by
        have := congrArg (Nat.cast (R := ℝ)) hmod
        push_cast at this; linarith
      have hlt_r : ((((n / M - 1) % r_n n : ℕ) : ℝ)) ≤ (r_n n : ℝ) := Nat.cast_le.mpr hlt.le
      linarith
    rw [Nat.cast_sub hdiv_ge1, Nat.cast_one] at hdiv_r
    have hB_lo : (n : ℝ) - 2 * (M : ℝ) - (M : ℝ) * (r_n n : ℝ) ≤
        (B_n n : ℝ) * (M : ℝ) * (r_n n : ℝ) := by
      have := mul_le_mul_of_nonneg_left hdiv_r hM_real_pos.le
      nlinarith
    have hr1 : (1 : ℝ) ≤ (r_n n : ℝ) := by exact_mod_cast hr_ge1
    have hAM_pos : 0 < A * (M : ℝ) := mul_pos hA_pos hM_real_pos
    rw [le_div_iff₀ (div_pos hn0 hcnα_pos)]
    have hmul_le : ((A * (cn n) ^ α / (r_n n : ℝ) -
          3 * A * (M : ℝ) * ((cn n) ^ α / (n : ℝ))) * ((n : ℝ) / (cn n) ^ α)) * (r_n n : ℝ) ≤
        ((B_n n : ℝ) * A * (M : ℝ)) * (r_n n : ℝ) := by
      calc ((A * (cn n) ^ α / (r_n n : ℝ) -
            3 * A * (M : ℝ) * ((cn n) ^ α / (n : ℝ))) * ((n : ℝ) / (cn n) ^ α)) * (r_n n : ℝ)
          = A * (n : ℝ) - 3 * (A * (M : ℝ)) * (r_n n : ℝ) := by
            field_simp [hn0.ne', hcnα_pos.ne', hr_pos.ne']
        _ ≤ A * (n : ℝ) - (A * (M : ℝ)) * (2 + (r_n n : ℝ)) := by
            have : 2 + (r_n n : ℝ) ≤ 3 * (r_n n : ℝ) := by linarith
            linarith [mul_le_mul_of_nonneg_left this hAM_pos.le]
        _ = A * ((n : ℝ) - 2 * (M : ℝ) - (M : ℝ) * (r_n n : ℝ)) := by ring
        _ ≤ A * ((B_n n : ℝ) * (M : ℝ) * (r_n n : ℝ)) :=
            mul_le_mul_of_nonneg_left hB_lo hA_pos.le
        _ = ((B_n n : ℝ) * A * (M : ℝ)) * (r_n n : ℝ) := by ring
    exact le_of_mul_le_mul_right hmul_le hr_pos
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hcnα_pos : 0 < (cn n) ^ α := Real.rpow_pos_of_pos (hcn_pos n) α
    have hr_pos : (0 : ℝ) < r_n n :=
      Nat.cast_pos.mpr (Nat.ceil_pos.mpr (mul_pos hA_pos hcnα_pos))
    have hB_hi : (B_n n : ℝ) * (M : ℝ) * (r_n n : ℝ) ≤ (n : ℝ) := by
      dsimp only [B_n]
      have h1 : ((n / M - 1) / r_n n) * r_n n ≤ n / M :=
        (Nat.div_mul_le_self _ _).trans (Nat.sub_le _ _)
      have h3 : (((n / M - 1) / r_n n) * M) * r_n n ≤ n := by
        calc (((n / M - 1) / r_n n) * M) * r_n n
            = (((n / M - 1) / r_n n) * r_n n) * M := by ring
          _ ≤ (n / M) * M := Nat.mul_le_mul_right M h1
          _ ≤ n := Nat.div_mul_le_self n M
      exact_mod_cast h3
    rw [div_le_iff₀ (div_pos hn0 hcnα_pos)]
    have hrew : (A * (cn n) ^ α / (r_n n : ℝ)) * ((n : ℝ) / (cn n) ^ α) =
        A * (n : ℝ) / (r_n n : ℝ) := by field_simp [hcnα_pos.ne', hr_pos.ne']
    rw [hrew, le_div_iff₀ hr_pos]
    nlinarith [hA_pos, hB_hi]

private lemma subinterval_window_bounds {M n r : ℕ} (hM_pos : 0 < M) (hnM : M ≤ n) :
    let s_win := fun k : ℕ ↦ (k * n + (M - 1)) / M
    let B := (n / M - 1) / r
    (∀ k < M, s_win k + B * r ≤ ((k + 1) * n) / M) ∧
    (∀ k < M, s_win k + B * r ≤ s_win (k + 1)) ∧
    s_win M ≤ n ∧
    (∀ k < M, ∀ j, s_win k ≤ j → j ≤ s_win k + B * r →
      ((j : ℝ) / (n : ℝ)) ∈ Icc ((k : ℝ) / (M : ℝ)) (((k : ℝ) + 1) / (M : ℝ))) := by
  intro s_win B
  have hn1 : 1 ≤ n := hM_pos.trans_le hnM
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
  have hM_real_pos : (0 : ℝ) < M := Nat.cast_pos.mpr hM_pos
  have hdiv_ge1 : 1 ≤ n / M := (Nat.le_div_iff_mul_le hM_pos).mpr (by omega)
  have hs_end_bound (k : ℕ) (_ : k < M) : s_win k + B * r ≤ ((k + 1) * n) / M := by
    dsimp only [s_win, B]
    have h1 : (k * n + (M - 1)) / M ≤ (k * n) / M + 1 := by
      rw [Nat.div_le_iff_le_mul_add_pred hM_pos]
      have hmod := Nat.div_add_mod (k * n) M
      have hlt : (k * n) % M < M := Nat.mod_lt _ hM_pos
      have hm1 : M * ((k * n) / M + 1) = M * ((k * n) / M) + M := Nat.mul_add_one M _
      omega
    have h2 : ((n / M - 1) / r) * r ≤ n / M - 1 := Nat.div_mul_le_self _ _
    have h3 : (k * n) / M + n / M ≤ ((k + 1) * n) / M := by
      rw [Nat.le_div_iff_mul_le hM_pos, Nat.add_mul, Nat.succ_mul]
      exact Nat.add_le_add (Nat.div_mul_le_self _ _) (Nat.div_mul_le_self _ _)
    omega
  have hs_step (k : ℕ) (hk : k < M) : s_win k + B * r ≤ s_win (k + 1) :=
    (hs_end_bound k hk).trans (Nat.div_le_div_right (Nat.le_add_right _ _))
  have hs_end : s_win M ≤ n := by
    dsimp only [s_win]
    rw [Nat.div_le_iff_le_mul_add_pred hM_pos]
  refine ⟨hs_end_bound, hs_step, hs_end, fun k hk j hj₁ hj₂ ↦ ?_⟩
  have hj_lo : k * n ≤ j * M := by
    have h1 : k * n ≤ s_win k * M := by
      dsimp only [s_win]
      have hmod := Nat.div_add_mod (k * n + (M - 1)) M
      have hlt : (k * n + (M - 1)) % M < M := Nat.mod_lt _ hM_pos
      have hm1 : M * ((k * n + (M - 1)) / M) =
          ((k * n + (M - 1)) / M) * M := Nat.mul_comm _ _
      omega
    exact h1.trans (Nat.mul_le_mul_right M hj₁)
  have hj_hi : j * M ≤ (k + 1) * n :=
    (Nat.mul_le_mul_right M (hj₂.trans (hs_end_bound k hk))).trans (Nat.div_mul_le_self _ _)
  refine ⟨(div_le_div_iff₀ hM_real_pos hn0).mpr (by exact_mod_cast hj_lo),
    (div_le_div_iff₀ hn0 hM_real_pos).mpr ?_⟩
  have hcast : (j : ℝ) * (M : ℝ) ≤ (((k + 1 : ℕ) : ℝ)) * (n : ℝ) := by exact_mod_cast hj_hi
  push_cast at hcast; exact hcast

private lemma isProbabilityMeasure_map_neg_local (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    IsProbabilityMeasure (μ.map (fun x : ℝ ↦ -x)) :=
  (Measure.isProbabilityMeasure_map_iff measurable_neg.aemeasurable).mpr inferInstance

private lemma integrable_id_map_neg_local {μ : Measure ℝ} (hInt : Integrable id μ) :
    Integrable id (μ.map (fun x : ℝ ↦ -x)) :=
  (integrable_map_measure aestronglyMeasurable_id measurable_neg.aemeasurable).mpr
    (show Integrable (fun x : ℝ ↦ -x) μ from hInt.neg)

private lemma integral_id_map_neg_local {μ : Measure ℝ} (hMean : ∫ x, x ∂μ = 0) :
    ∫ x, x ∂(μ.map (fun x : ℝ ↦ -x)) = 0 := by
  have h1 := integral_map (μ := μ) (φ := fun x : ℝ ↦ -x) (f := id)
    measurable_neg.aemeasurable aestronglyMeasurable_id
  dsimp only [id_eq] at h1
  rw [h1, integral_neg, hMean, neg_zero]

private lemma map_neg_real_Ici_local (μ : Measure ℝ) (y : ℝ) :
    (μ.map (fun x : ℝ ↦ -x)).real (Ici y) = μ.real (Iic (-y)) := by
  rw [map_measureReal_apply measurable_neg measurableSet_Ici]
  congr 1; ext x; simp

private lemma map_neg_real_Iic_local (μ : Measure ℝ) (y : ℝ) :
    (μ.map (fun x : ℝ ↦ -x)).real (Iic (-y)) = μ.real (Ici y) := by
  rw [map_measureReal_apply measurable_neg measurableSet_Iic]
  congr 1; ext x; simp

private lemma exists_block_horizon_bound {α c₀ δ : ℝ} (hα : α ∈ Ioo 1 2) (hc₀ : 0 < c₀)
    (hδ : 0 < δ) {M : ℕ} {W : ℕ → ℝ} (hW : ∀ k < M, 0 < W k) :
    ∃ A > 0, ∀ k : Fin M,
      stableStripSupProb α c₀ (A / (W k.1) ^ α) <
        Real.exp (A * (-stableExitRate α c₀ / (W k.1) ^ α + δ)) := by
  have hA_each (k : Fin M) : ∀ᶠ A : ℝ in atTop,
      stableStripSupProb α c₀ (A / (W k.1) ^ α) <
        Real.exp (A * (-stableExitRate α c₀ / (W k.1) ^ α + δ)) := by
    have hWα_pos : 0 < (W k.1) ^ α := Real.rpow_pos_of_pos (hW k.1 k.2) α
    have hlim_t := ((tendsto_neg_div_log_stableStripSupProb hα.1 hα.2 hc₀).comp
      (tendsto_id.atTop_div_const hWα_pos)).div_const ((W k.1) ^ α)
    have hgt : stableExitRate α c₀ / (W k.1) ^ α - δ < stableExitRate α c₀ / (W k.1) ^ α := by
      linarith
    filter_upwards [hlim_t.eventually (Ioi_mem_nhds hgt), eventually_gt_atTop (0 : ℝ)]
      with A hA hAp
    by_cases hprob0 : stableStripSupProb α c₀ (A / (W k.1) ^ α) ≤ 0
    · exact hprob0.trans_lt (Real.exp_pos _)
    · push Not at hprob0
      dsimp only [Function.comp_def, id_eq] at hA
      have hrew : -(1 / (A / (W k.1) ^ α)) *
          Real.log (stableStripSupProb α c₀ (A / (W k.1) ^ α)) / (W k.1) ^ α =
          -(1 / A) * Real.log (stableStripSupProb α c₀ (A / (W k.1) ^ α)) := by
        field_simp [hAp.ne', hWα_pos.ne']
      rw [hrew] at hA
      have hlog_lt : Real.log (stableStripSupProb α c₀ (A / (W k.1) ^ α)) <
          A * (-stableExitRate α c₀ / (W k.1) ^ α + δ) := by
        have := mul_lt_mul_of_pos_left hA hAp
        have hA_cancel : A * (-(1 / A) *
            Real.log (stableStripSupProb α c₀ (A / (W k.1) ^ α))) =
            -Real.log (stableStripSupProb α c₀ (A / (W k.1) ^ α)) := by
          field_simp [hAp.ne']
        rw [hA_cancel] at this
        rw [neg_div]
        linarith
      exact (Real.exp_log hprob0) ▸ Real.exp_lt_exp.mpr hlog_lt
  exact ((eventually_gt_atTop (0 : ℝ)).and (eventually_all.mpr hA_each)).exists

/-- **Mogul'skii's small-deviation upper bound in exponential form (right Pareto tail)**:
for $\alpha \in (1, 2)$, $c > 0$, centered i.i.d. real random variables $(X_k)_{k \in \mathbb{N}}$
with common law $\mu$ satisfying $y^\alpha \mu([y, \infty)) \to c$ and
$y^\alpha \mu((-\infty, -y]) \to 0$, any positive scaling sequence $c_n \to \infty$ with
$c_n / n^{1/\alpha} \to 0$, and any continuous functions $f < g$ on $[0, 1]$, the probability that
the rescaled partial sums $(\sum_{i < j} X_i) / c_n$ stay inside $[f(j/n), g(j/n)]$ for all
$j \le n$ is eventually bounded above by
$$\exp\!\left(\frac{n}{c_n^\alpha}\left(
  -C_*\!\bigl(\alpha, (\mathrm{stableAttrScale}(\alpha, c))^\alpha\bigr)
  \int_0^1 (g(s) - f(s))^{-\alpha}\,\mathrm{d}s + \varepsilon\right)\right)$$
for every $\varepsilon > 0$. -/
theorem mogulskii_upper_exp_of_right_tail {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {X : ℕ → Ω → ℝ} {α c : ℝ} (hα : α ∈ Ioo 1 2) (hc : 0 < c)
    (hIndep : iIndepFun X P) (hLaw : ∀ k, HasLaw (X k) μ P)
    (hInt : Integrable id μ) (hMean : ∫ x, x ∂μ = 0)
    (hRight : Tendsto (fun y : ℝ ↦ y ^ α * μ.real (Ici y)) atTop (𝓝 c))
    (hLeft : Tendsto (fun y : ℝ ↦ y ^ α * μ.real (Iic (-y))) atTop (𝓝 0))
    {cn : ℕ → ℝ} (hcn_pos : ∀ n, 0 < cn n) (hcn_top : Tendsto cn atTop atTop)
    (hcn_div : Tendsto (fun n : ℕ ↦ cn n / (n : ℝ) ^ (1 / α)) atTop (𝓝 0))
    {f g : ℝ → ℝ} (hf : ContinuousOn f (Icc 0 1)) (hg : ContinuousOn g (Icc 0 1))
    (hfg : ∀ t ∈ Icc (0 : ℝ) 1, f t < g t) :
    ∀ ε > 0, ∀ᶠ n : ℕ in atTop,
      (P {ω | ∀ j ≤ n,
        f ((j : ℝ) / (n : ℝ)) ≤ (∑ i ∈ Finset.range j, X i ω) / cn n ∧
          (∑ i ∈ Finset.range j, X i ω) / cn n ≤ g ((j : ℝ) / (n : ℝ))}).toReal ≤
        Real.exp (((n : ℝ) / (cn n) ^ α) *
          (-stableExitRate α ((stableAttrScale α c : ℝ) ^ α) *
            (∫ s in (0 : ℝ)..1, (g s - f s) ^ (-α)) + ε)) := by
  let c₀ : ℝ := (stableAttrScale α c : ℝ) ^ α
  have hc₀ : 0 < c₀ := Real.rpow_pos_of_pos (NNReal.coe_pos.mpr (stableAttrScale_pos hα hc)) α
  let Cstar : ℝ := stableExitRate α c₀
  have hCstar : 0 < Cstar := stableExitRate_pos hα.1 hα.2 hc₀
  have hα_pos : 0 < α := by linarith [hα.1]
  have hcont_pow : ContinuousOn (fun s ↦ (g s - f s) ^ (-α)) (Icc 0 1) := fun s hs ↦
    ((hg s hs).sub (hf s hs)).rpow_const (Or.inl (sub_pos.mpr (hfg s hs)).ne')
  let I₀ : ℝ := ∫ s in (0 : ℝ)..1, (g s - f s) ^ (-α)
  have hI₀_pos : 0 < I₀ :=
    intervalIntegral.integral_pos zero_lt_one hcont_pow
      (fun s hs ↦ (Real.rpow_pos_of_pos (sub_pos.mpr (hfg s (Ioc_subset_Icc_self hs))) _).le)
      ⟨1 / 2, ⟨by norm_num, by norm_num⟩,
        Real.rpow_pos_of_pos (sub_pos.mpr (hfg (1 / 2) ⟨by norm_num, by norm_num⟩)) _⟩
  intro ε₀ hε₀
  let ε : ℝ := min ε₀ (Cstar * I₀)
  have hε : 0 < ε := lt_min hε₀ (mul_pos hCstar hI₀_pos)
  have hε_le : ε ≤ ε₀ := min_le_left _ _
  have hε_bound : ε ≤ Cstar * I₀ := min_le_right _ _
  obtain ⟨M, L, η, hM_pos, hL2, hη_pos, hvar, hsum_riem⟩ :=
    exists_mogulskii_barrier_grid hα_pos hCstar (by positivity : 0 < ε / 3) hf hg hfg
  have hL1 : 1 ≤ L := by omega
  have hM_real_pos : (0 : ℝ) < M := Nat.cast_pos.mpr hM_pos
  let f_win (k : ℕ) : ℝ := f ((k : ℝ) / (M : ℝ)) - η
  let g_win (k : ℕ) : ℝ := g ((k : ℝ) / (M : ℝ)) + η
  let W_eff (k : ℕ) : ℝ := (g_win k - f_win k) * (1 + 1 / (L : ℝ))
  have hfg_win (k : ℕ) (hk : k < M) : f_win k < g_win k := by
    have hk_mem : (k : ℝ) / (M : ℝ) ∈ Icc (0 : ℝ) 1 :=
      ⟨div_nonneg (Nat.cast_nonneg k) hM_real_pos.le,
        div_le_one_of_le₀ (Nat.cast_le.mpr hk.le) hM_real_pos.le⟩
    have := hfg _ hk_mem
    dsimp only [f_win, g_win]; linarith
  have hW_eff_pos (k : ℕ) (hk : k < M) : 0 < W_eff k := by
    have := hfg_win k hk
    dsimp only [W_eff]; positivity
  obtain ⟨A, hA_pos, hA_all⟩ := exists_block_horizon_bound hα hc₀ (by positivity : 0 < ε / 3)
    hW_eff_pos
  let q_win (k : ℕ) : ℝ := Real.exp (A * (-Cstar / (W_eff k) ^ α + ε / 3))
  have hblk_each (k : Fin M) (ℓ : Fin L) : ∀ᶠ n : ℕ in atTop,
      (P {ω | ∀ r ≤ ⌈A * (cn n) ^ α⌉₊,
        cellShiftLower (f_win k.1) (g_win k.1) L ℓ ≤ (∑ i ∈ Finset.range r, X i ω) / cn n ∧
        (∑ i ∈ Finset.range r, X i ω) / cn n ≤
          cellShiftUpper (f_win k.1) (g_win k.1) L ℓ}).toReal ≤ q_win k.1 := by
    have hfg_k := hfg_win k.1 k.2
    have hL_pos : (0 : ℝ) < L := by exact_mod_cast hL1
    have ha_le0 : cellShiftLower (f_win k.1) (g_win k.1) L ℓ ≤ 0 := by
      dsimp only [cellShiftLower]
      have : 0 ≤ ((ℓ.1 : ℝ) + 1) * ((g_win k.1 - f_win k.1) / (L : ℝ)) :=
        mul_nonneg (by positivity) (div_nonneg (sub_pos.mpr hfg_k).le hL_pos.le)
      linarith
    have hb_ge0 : 0 ≤ cellShiftUpper (f_win k.1) (g_win k.1) L ℓ := by
      dsimp only [cellShiftUpper]
      have hℓ_le : (ℓ.1 : ℝ) ≤ (L : ℝ) := Nat.cast_le.mpr ℓ.2.le
      have hmul : (ℓ.1 : ℝ) * ((g_win k.1 - f_win k.1) / (L : ℝ)) ≤ g_win k.1 - f_win k.1 := by
        rw [mul_div_assoc', div_le_iff₀ hL_pos]
        exact mul_le_mul_of_nonneg_right hℓ_le (sub_pos.mpr hfg_k).le |>.trans_eq (mul_comm _ _)
      linarith
    have hwidth := cellShift_width (f_win k.1) (g_win k.1) hL1 ℓ
    have hab_lt : cellShiftLower (f_win k.1) (g_win k.1) L ℓ <
        cellShiftUpper (f_win k.1) (g_win k.1) L ℓ :=
      sub_pos.mp (hwidth.trans_gt (hW_eff_pos k.1 k.2))
    refine eventually_block_strip_prob_le_of_right_tail hα hc hIndep hLaw hInt hMean hRight hLeft
      hcn_pos hcn_top hA_pos ha_le0 hb_ge0 hab_lt ?_
    rw [hwidth]
    exact hA_all k
  have hblk_all : ∀ᶠ n : ℕ in atTop, ∀ (k : Fin M) (ℓ : Fin L),
      (P {ω | ∀ r ≤ ⌈A * (cn n) ^ α⌉₊,
        cellShiftLower (f_win k.1) (g_win k.1) L ℓ ≤ (∑ i ∈ Finset.range r, X i ω) / cn n ∧
        (∑ i ∈ Finset.range r, X i ω) / cn n ≤
          cellShiftUpper (f_win k.1) (g_win k.1) L ℓ}).toReal ≤ q_win k.1 :=
    eventually_all.mpr fun k ↦ eventually_all.mpr fun ℓ ↦ hblk_each k ℓ
  let r_n (n : ℕ) : ℕ := ⌈A * (cn n) ^ α⌉₊
  let B_n (n : ℕ) : ℕ := (n / M - 1) / r_n n
  have hB_ratio : Tendsto (fun n : ℕ ↦ ((B_n n : ℝ) * A * (M : ℝ)) / ((n : ℝ) / (cn n) ^ α))
      atTop (𝓝 1) :=
    tendsto_block_packing_ratio hα_pos hA_pos hM_pos hcn_pos hcn_top hcn_div
  let S_rate : ℝ :=
    -(1 / (M : ℝ)) * (∑ k : Fin M, Cstar / (W_eff k.1) ^ α) + ε / 3
  have hS_lt : S_rate < -Cstar * I₀ + 2 * ε / 3 := by
    dsimp only [S_rate, W_eff, f_win, g_win]
    have hrew : ∀ k : Fin M,
        g ((k : ℝ) / (M : ℝ)) + η - (f ((k : ℝ) / (M : ℝ)) - η) =
          g ((k : ℝ) / (M : ℝ)) - f ((k : ℝ) / (M : ℝ)) + 2 * η := fun _ ↦ by ring
    simp_rw [hrew]
    linarith [hsum_riem]
  have hlim_rate : Tendsto
      (fun n : ℕ ↦ (((B_n n : ℝ) * A * (M : ℝ)) / ((n : ℝ) / (cn n) ^ α)) * S_rate)
      atTop (𝓝 S_rate) := by
    simpa only [one_mul] using hB_ratio.mul_const S_rate
  filter_upwards [hblk_all,
    hlim_rate.eventually (Iio_mem_nhds (by linarith : S_rate < -Cstar * I₀ + ε)),
    eventually_ge_atTop M] with n hn_blk hn_rate hnM
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr (hM_pos.trans_le hnM)
  have hcnα_pos : 0 < (cn n) ^ α := Real.rpow_pos_of_pos (hcn_pos n) α
  obtain ⟨_, hs_step, hs_end, hwin_mem⟩ := subinterval_window_bounds (r := r_n n) hM_pos hnM
  have hprod_le := walk_tube_multiwindow_le_prod hIndep hLaw (c₀ := cn n) (q_win := q_win)
    (B := B_n n) (m := r_n n) (n := n) hL1 hfg_win
    (fun k _ ↦ (Real.exp_pos _).le) hs_step hs_end
    (fun k hk j hj₁ hj₂ ↦ hvar ⟨k, hk⟩ _ (hwin_mem k hk j hj₁ hj₂))
    (fun k hk ℓ ↦ hn_blk ⟨k, hk⟩ ℓ)
  have hprod_eq : (∏ k ∈ Finset.range M, (q_win k) ^ B_n n) =
      Real.exp (((B_n n : ℝ) * A * (M : ℝ)) * S_rate) := by
    have hterm (k : ℕ) : (q_win k) ^ B_n n =
        Real.exp ((B_n n : ℝ) * A * (-Cstar / (W_eff k) ^ α + ε / 3)) := by
      dsimp only [q_win]
      rw [← Real.exp_nat_mul, mul_assoc]
    simp_rw [hterm, ← Real.exp_sum]
    congr 1
    rw [← Fin.sum_univ_eq_sum_range, ← Finset.mul_sum, Finset.sum_add_distrib,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    dsimp only [S_rate]
    have hsum_neg : (∑ x : Fin M, -Cstar / (W_eff x.1) ^ α) =
        -(∑ x : Fin M, Cstar / (W_eff x.1) ^ α) := by
      simp_rw [neg_div, Finset.sum_neg_distrib]
    rw [hsum_neg]
    field_simp [hM_real_pos.ne']
  rw [hprod_eq] at hprod_le
  refine hprod_le.trans (Real.exp_le_exp.mpr ?_)
  have hn_div_pos : 0 < (n : ℝ) / (cn n) ^ α := div_pos hn0 hcnα_pos
  have hexp_lt := mul_lt_mul_of_pos_left hn_rate hn_div_pos
  have hcancel : ((n : ℝ) / (cn n) ^ α) *
      ((((B_n n : ℝ) * A * (M : ℝ)) / ((n : ℝ) / (cn n) ^ α)) * S_rate) =
      ((B_n n : ℝ) * A * (M : ℝ)) * S_rate := by
    field_simp [hn_div_pos.ne']
  rw [hcancel] at hexp_lt
  exact hexp_lt.le.trans (mul_le_mul_of_nonneg_left (by linarith) hn_div_pos.le)

/-- **Mogul'skii's small-deviation upper bound in exponential form (left Pareto tail)**:
spectrally negative mirror of `mogulskii_upper_exp_of_right_tail` for centered i.i.d. random walks
whose innovation law $\mu$ satisfies $y^\alpha \mu((-\infty, -y]) \to c$ and
$y^\alpha \mu([y, \infty)) \to 0$. -/
theorem mogulskii_upper_exp_of_left_tail {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {X : ℕ → Ω → ℝ} {α c : ℝ} (hα : α ∈ Ioo 1 2) (hc : 0 < c)
    (hIndep : iIndepFun X P) (hLaw : ∀ k, HasLaw (X k) μ P)
    (hInt : Integrable id μ) (hMean : ∫ x, x ∂μ = 0)
    (hLeft : Tendsto (fun y : ℝ ↦ y ^ α * μ.real (Iic (-y))) atTop (𝓝 c))
    (hRight : Tendsto (fun y : ℝ ↦ y ^ α * μ.real (Ici y)) atTop (𝓝 0))
    {cn : ℕ → ℝ} (hcn_pos : ∀ n, 0 < cn n) (hcn_top : Tendsto cn atTop atTop)
    (hcn_div : Tendsto (fun n : ℕ ↦ cn n / (n : ℝ) ^ (1 / α)) atTop (𝓝 0))
    {f g : ℝ → ℝ} (hf : ContinuousOn f (Icc 0 1)) (hg : ContinuousOn g (Icc 0 1))
    (hfg : ∀ t ∈ Icc (0 : ℝ) 1, f t < g t) :
    ∀ ε > 0, ∀ᶠ n : ℕ in atTop,
      (P {ω | ∀ j ≤ n,
        f ((j : ℝ) / (n : ℝ)) ≤ (∑ i ∈ Finset.range j, X i ω) / cn n ∧
          (∑ i ∈ Finset.range j, X i ω) / cn n ≤ g ((j : ℝ) / (n : ℝ))}).toReal ≤
        Real.exp (((n : ℝ) / (cn n) ^ α) *
          (-stableExitRate α ((stableAttrScale α c : ℝ) ^ α) *
            (∫ s in (0 : ℝ)..1, (g s - f s) ^ (-α)) + ε)) := by
  have _ := isProbabilityMeasure_map_neg_local μ
  have hLaw' : ∀ k, HasLaw (fun ω ↦ -X k ω) (μ.map (fun x : ℝ ↦ -x)) P := fun k ↦
    ⟨measurable_neg.comp_aemeasurable (hLaw k).aemeasurable, by
      change P.map ((fun x : ℝ ↦ -x) ∘ X k) = _
      rw [← AEMeasurable.map_map_of_aemeasurable measurable_neg.aemeasurable
        (hLaw k).aemeasurable, (hLaw k).map_eq]⟩
  intro ε hε
  have hpos := mogulskii_upper_exp_of_right_tail hα hc
    (hIndep.comp (fun _ x ↦ -x) (fun _ ↦ measurable_neg)) hLaw'
    (integrable_id_map_neg_local hInt) (integral_id_map_neg_local hMean)
    (hLeft.congr fun y ↦ by rw [← map_neg_real_Ici_local])
    (hRight.congr fun y ↦ by rw [← map_neg_real_Iic_local])
    hcn_pos hcn_top hcn_div hg.neg hf.neg
    (fun t ht ↦ neg_lt_neg (hfg t ht)) ε hε
  refine hpos.mono fun n hn ↦ ?_
  have heq_set : {ω | ∀ j ≤ n,
        f ((j : ℝ) / (n : ℝ)) ≤ (∑ i ∈ Finset.range j, X i ω) / cn n ∧
          (∑ i ∈ Finset.range j, X i ω) / cn n ≤ g ((j : ℝ) / (n : ℝ))} =
      {ω | ∀ j ≤ n,
        (-g) ((j : ℝ) / (n : ℝ)) ≤
          (∑ i ∈ Finset.range j, ((fun x : ℝ ↦ -x) ∘ X i) ω) / cn n ∧
        (∑ i ∈ Finset.range j, ((fun x : ℝ ↦ -x) ∘ X i) ω) / cn n ≤
          (-f) ((j : ℝ) / (n : ℝ))} := by
    ext ω
    refine forall₂_congr fun j _ ↦ ?_
    simp only [Pi.neg_apply, Function.comp_apply, Finset.sum_neg_distrib, neg_div]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨neg_le_neg h2, neg_le_neg h1⟩,
      fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩
  have heq_int : (∫ s in (0 : ℝ)..1, ((-f) s - (-g) s) ^ (-α)) =
      ∫ s in (0 : ℝ)..1, (g s - f s) ^ (-α) :=
    intervalIntegral.integral_congr fun s _ ↦ by
      simp only [Pi.neg_apply, neg_sub_neg]
  rwa [heq_set, ← heq_int]

/-- **Mogul'skii's small-deviation upper bound in logarithmic form (right Pareto tail)**:
under the hypotheses of `mogulskii_upper_exp_of_right_tail`, whenever the tube survival event has
eventually strictly positive measure, its rescaled logarithm is eventually bounded above by
$-C_*\!\bigl(\alpha, (\mathrm{stableAttrScale}(\alpha, c))^\alpha\bigr)
  \int_0^1 (g(s) - f(s))^{-\alpha}\,\mathrm{d}s + \varepsilon$
for every $\varepsilon > 0$. -/
theorem mogulskii_upper_log_of_right_tail {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {X : ℕ → Ω → ℝ} {α c : ℝ} (hα : α ∈ Ioo 1 2) (hc : 0 < c)
    (hIndep : iIndepFun X P) (hLaw : ∀ k, HasLaw (X k) μ P)
    (hInt : Integrable id μ) (hMean : ∫ x, x ∂μ = 0)
    (hRight : Tendsto (fun y : ℝ ↦ y ^ α * μ.real (Ici y)) atTop (𝓝 c))
    (hLeft : Tendsto (fun y : ℝ ↦ y ^ α * μ.real (Iic (-y))) atTop (𝓝 0))
    {cn : ℕ → ℝ} (hcn_pos : ∀ n, 0 < cn n) (hcn_top : Tendsto cn atTop atTop)
    (hcn_div : Tendsto (fun n : ℕ ↦ cn n / (n : ℝ) ^ (1 / α)) atTop (𝓝 0))
    {f g : ℝ → ℝ} (hf : ContinuousOn f (Icc 0 1)) (hg : ContinuousOn g (Icc 0 1))
    (hfg : ∀ t ∈ Icc (0 : ℝ) 1, f t < g t)
    (hpos : ∀ᶠ n : ℕ in atTop,
      0 < P {ω | ∀ j ≤ n,
        f ((j : ℝ) / (n : ℝ)) ≤ (∑ i ∈ Finset.range j, X i ω) / cn n ∧
          (∑ i ∈ Finset.range j, X i ω) / cn n ≤ g ((j : ℝ) / (n : ℝ))}) :
    ∀ ε > 0, ∀ᶠ n : ℕ in atTop,
      (cn n) ^ α / (n : ℝ) *
        Real.log (P {ω | ∀ j ≤ n,
          f ((j : ℝ) / (n : ℝ)) ≤ (∑ i ∈ Finset.range j, X i ω) / cn n ∧
            (∑ i ∈ Finset.range j, X i ω) / cn n ≤ g ((j : ℝ) / (n : ℝ))}).toReal ≤
        -stableExitRate α ((stableAttrScale α c : ℝ) ^ α) *
          (∫ s in (0 : ℝ)..1, (g s - f s) ^ (-α)) + ε := by
  intro ε hε
  filter_upwards [mogulskii_upper_exp_of_right_tail hα hc hIndep hLaw hInt hMean hRight hLeft
    hcn_pos hcn_top hcn_div hf hg hfg ε hε, hpos, eventually_ge_atTop 1] with n hexp hn_pos hn1
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
  have hcnα_pos : 0 < (cn n) ^ α := Real.rpow_pos_of_pos (hcn_pos n) α
  have htoReal_pos : 0 < (P {ω | ∀ j ≤ n,
      f ((j : ℝ) / (n : ℝ)) ≤ (∑ i ∈ Finset.range j, X i ω) / cn n ∧
        (∑ i ∈ Finset.range j, X i ω) / cn n ≤ g ((j : ℝ) / (n : ℝ))}).toReal :=
    ENNReal.toReal_pos hn_pos.ne' (measure_ne_top P _)
  have hlog := (Real.log_le_log htoReal_pos hexp).trans_eq (Real.log_exp _)
  have hmul := mul_le_mul_of_nonneg_left hlog (div_nonneg hcnα_pos.le hn0.le)
  refine hmul.trans_eq ?_
  field_simp [hn0.ne', hcnα_pos.ne']

/-- **Mogul'skii's small-deviation upper bound in logarithmic form (left Pareto tail)**:
spectrally negative mirror of `mogulskii_upper_log_of_right_tail`. -/
theorem mogulskii_upper_log_of_left_tail {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {X : ℕ → Ω → ℝ} {α c : ℝ} (hα : α ∈ Ioo 1 2) (hc : 0 < c)
    (hIndep : iIndepFun X P) (hLaw : ∀ k, HasLaw (X k) μ P)
    (hInt : Integrable id μ) (hMean : ∫ x, x ∂μ = 0)
    (hLeft : Tendsto (fun y : ℝ ↦ y ^ α * μ.real (Iic (-y))) atTop (𝓝 c))
    (hRight : Tendsto (fun y : ℝ ↦ y ^ α * μ.real (Ici y)) atTop (𝓝 0))
    {cn : ℕ → ℝ} (hcn_pos : ∀ n, 0 < cn n) (hcn_top : Tendsto cn atTop atTop)
    (hcn_div : Tendsto (fun n : ℕ ↦ cn n / (n : ℝ) ^ (1 / α)) atTop (𝓝 0))
    {f g : ℝ → ℝ} (hf : ContinuousOn f (Icc 0 1)) (hg : ContinuousOn g (Icc 0 1))
    (hfg : ∀ t ∈ Icc (0 : ℝ) 1, f t < g t)
    (hpos : ∀ᶠ n : ℕ in atTop,
      0 < P {ω | ∀ j ≤ n,
        f ((j : ℝ) / (n : ℝ)) ≤ (∑ i ∈ Finset.range j, X i ω) / cn n ∧
          (∑ i ∈ Finset.range j, X i ω) / cn n ≤ g ((j : ℝ) / (n : ℝ))}) :
    ∀ ε > 0, ∀ᶠ n : ℕ in atTop,
      (cn n) ^ α / (n : ℝ) *
        Real.log (P {ω | ∀ j ≤ n,
          f ((j : ℝ) / (n : ℝ)) ≤ (∑ i ∈ Finset.range j, X i ω) / cn n ∧
            (∑ i ∈ Finset.range j, X i ω) / cn n ≤ g ((j : ℝ) / (n : ℝ))}).toReal ≤
        -stableExitRate α ((stableAttrScale α c : ℝ) ^ α) *
          (∫ s in (0 : ℝ)..1, (g s - f s) ^ (-α)) + ε := by
  intro ε hε
  filter_upwards [mogulskii_upper_exp_of_left_tail hα hc hIndep hLaw hInt hMean hLeft hRight
    hcn_pos hcn_top hcn_div hf hg hfg ε hε, hpos, eventually_ge_atTop 1] with n hexp hn_pos hn1
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
  have hcnα_pos : 0 < (cn n) ^ α := Real.rpow_pos_of_pos (hcn_pos n) α
  have htoReal_pos : 0 < (P {ω | ∀ j ≤ n,
      f ((j : ℝ) / (n : ℝ)) ≤ (∑ i ∈ Finset.range j, X i ω) / cn n ∧
        (∑ i ∈ Finset.range j, X i ω) / cn n ≤ g ((j : ℝ) / (n : ℝ))}).toReal :=
    ENNReal.toReal_pos hn_pos.ne' (measure_ne_top P _)
  have hlog := (Real.log_le_log htoReal_pos hexp).trans_eq (Real.log_exp _)
  have hmul := mul_le_mul_of_nonneg_left hlog (div_nonneg hcnα_pos.le hn0.le)
  refine hmul.trans_eq ?_
  field_simp [hn0.ne', hcnα_pos.ne']

end MogulskiiUpperBound

/-! ### Section 5: Non-Vacuity Witness on Centered Pareto($\alpha$) Innovations -/

section NonVacuityWitness

/-- **Non-vacuity witness on the `[Nontrivial]` product space `ℕ → ℝ`**: for every
$\alpha \in (1, 2)$, i.i.d. coordinate random variables with `centeredParetoMeasure α` law and
canonical small-deviation scaling $c_n = \max(n, 1)^{1 / (1 + \alpha)}$ satisfy all hypotheses of
`mogulskii_upper_exp_of_right_tail` in the unit strip $[-1/2, 1/2]$. -/
theorem exists_mogulskii_upper_centeredPareto {α : ℝ} (hα : α ∈ Ioo 1 2) :
    Nontrivial (ℕ → ℝ) ∧
      ∃ (P : Measure (ℕ → ℝ)) (_ : IsProbabilityMeasure P) (X : ℕ → (ℕ → ℝ) → ℝ)
        (cn : ℕ → ℝ),
        (∀ n, 0 < cn n) ∧ Tendsto cn atTop atTop ∧
        Tendsto (fun n : ℕ ↦ cn n / (n : ℝ) ^ (1 / α)) atTop (𝓝 0) ∧
        iIndepFun X P ∧ (∀ k, HasLaw (X k) (centeredParetoMeasure α) P) ∧
        ∀ ε > 0, ∀ᶠ n : ℕ in atTop,
          (P {ω | ∀ j ≤ n,
            -(1 / 2 : ℝ) ≤ (∑ i ∈ Finset.range j, X i ω) / cn n ∧
              (∑ i ∈ Finset.range j, X i ω) / cn n ≤ (1 / 2 : ℝ)}).toReal ≤
            Real.exp (((n : ℝ) / (cn n) ^ α) *
              (-stableExitRate α ((stableAttrScale α 1 : ℝ) ^ α) + ε)) := by
  have hα_pos : 0 < α := by linarith [hα.1]
  have _ := isProbabilityMeasure_centeredParetoMeasure hα.1
  let P : Measure (ℕ → ℝ) := Measure.infinitePi fun _ : ℕ ↦ centeredParetoMeasure α
  let X (k : ℕ) (ω : ℕ → ℝ) : ℝ := ω k
  let cn (n : ℕ) : ℝ := ((max n 1 : ℕ) : ℝ) ^ (1 / (1 + α))
  have hcn_pos (n : ℕ) : 0 < cn n :=
    Real.rpow_pos_of_pos (by exact_mod_cast le_max_right n 1) _
  have hcn_top : Tendsto cn atTop atTop :=
    (tendsto_rpow_atTop (by positivity : (0 : ℝ) < 1 / (1 + α))).comp <|
      (tendsto_natCast_atTop_atTop (R := ℝ)).congr' <|
        (eventually_ge_atTop 1).mono fun _ hn ↦ by dsimp only; rw [max_eq_left hn]
  have hcn_div : Tendsto (fun n : ℕ ↦ cn n / (n : ℝ) ^ (1 / α)) atTop (𝓝 0) := by
    have hexp : 1 / (1 + α) - 1 / α < 0 :=
      sub_neg.mpr (one_div_lt_one_div_of_lt hα_pos (by linarith))
    refine ((by simpa only [Function.comp_def, neg_neg] using
      (tendsto_rpow_neg_atTop (neg_pos.mpr hexp)).comp tendsto_natCast_atTop_atTop :
        Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (1 / (1 + α) - 1 / α)) atTop (𝓝 0))).congr'
      ((eventually_ge_atTop 1).mono fun n hn ↦ by
        dsimp only [cn]; rw [max_eq_left hn, Real.rpow_sub (by exact_mod_cast hn : (0 : ℝ) < n)])
  have hIndep : iIndepFun X P :=
    TauCeti.Probability.iIndepFun_eval_infinitePi fun _ : ℕ ↦ centeredParetoMeasure α
  have hLaw (k : ℕ) : HasLaw (X k) (centeredParetoMeasure α) P :=
    ⟨(measurable_pi_apply k).aemeasurable,
      Measure.infinitePi_map_eval (μ := fun _ : ℕ ↦ centeredParetoMeasure α) k⟩
  refine ⟨inferInstance, P, inferInstance, X, cn, hcn_pos, hcn_top, hcn_div, hIndep, hLaw,
    fun ε hε ↦ ?_⟩
  have hmain := mogulskii_upper_exp_of_right_tail hα zero_lt_one hIndep hLaw
    (integrable_id_centeredParetoMeasure hα.1) (integral_id_centeredParetoMeasure hα.1)
    (tendsto_rpow_mul_centeredParetoMeasure_Ici hα.1)
    (tendsto_rpow_mul_centeredParetoMeasure_Iic_neg hα.1)
    hcn_pos hcn_top hcn_div (f := fun _ ↦ -(1 / 2 : ℝ)) (g := fun _ ↦ (1 / 2 : ℝ))
    continuousOn_const continuousOn_const (fun _ _ ↦ by norm_num) ε hε
  have hint : (∫ s in (0 : ℝ)..1, ((1 / 2 : ℝ) - -(1 / 2 : ℝ)) ^ (-α)) = 1 := by
    rw [show (1 / 2 : ℝ) - -(1 / 2 : ℝ) = 1 by norm_num, Real.one_rpow]
    simp
  rwa [hint, mul_one] at hmain

end NonVacuityWitness

end ProbabilityTheory
