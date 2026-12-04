/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Normed.Operator.Basic
public import Mathlib.Analysis.Normed.Operator.LinearIsometry
public import Mathlib.Topology.MetricSpace.Cauchy

/-!
# Abstract Hyperbolic Sequence Shadowing Solver

Provides a reusable 1-step adapted-norm Picard contraction solver for two-sided sequences
`ℤ → E` in a Banach space `E`, preserving `L`-periodicity when the local hyperbolic data is
`L`-periodic. Used by `PaperLib.Dynamics.HyperbolicMarkovCoding.AxiomAShadowing` to
establish hyperbolic shadowing and periodic closing on compact uniformly hyperbolic invariant
sets.

## Main declarations

- `Dynamics.exists_fixedPoint_periodic_of_contraction`: generic fixed-point and periodicity
  preservation theorem for local 3-point contractions on `ℤ → E`.
- `Dynamics.exists_chart_shadowing_seq`: 1-step hyperbolic chart shadowing solver on `ℤ → E`.
-/

@[expose] public section

open Filter Topology

namespace Dynamics

/-- Generic Picard fixed-point theorem on `ℤ → E` for a 3-point contraction with respect to
uniformly equivalent fiber seminorms `nrm k`. Preserves `L`-periodicity whenever `Φ` does. -/
theorem exists_fixedPoint_periodic_of_contraction {E : Type*} [NormedAddCommGroup E]
    [CompleteSpace E] {nrm : ℤ → E → ℝ} {c_lo C_hi θ R : ℝ}
    (hlo : 0 < c_lo) (hhi : 0 ≤ C_hi) (hθ0 : 0 ≤ θ) (hθ1 : θ < 1) (hR : 0 ≤ R)
    (hnrm_nn : ∀ k v, 0 ≤ nrm k v) (hnrm_neg : ∀ k v, nrm k (-v) = nrm k v)
    (hnrm_add : ∀ k v w, nrm k (v + w) ≤ nrm k v + nrm k w)
    (hnrm_lo : ∀ k v, c_lo * ‖v‖ ≤ nrm k v) (hnrm_hi : ∀ k v, nrm k v ≤ C_hi * ‖v‖)
    (Φ : (ℤ → E) → (ℤ → E))
    (hΦ_mem : ∀ ξ : ℤ → E, (∀ k, nrm k (ξ k) ≤ R) → ∀ k, nrm k (Φ ξ k) ≤ R)
    (hΦ_contr : ∀ ξ₁ ξ₂ : ℤ → E,
      (∀ k, nrm k (ξ₁ k) ≤ R) → (∀ k, nrm k (ξ₂ k) ≤ R) →
      ∀ k, nrm k (Φ ξ₁ k - Φ ξ₂ k) ≤
        θ * max (max (nrm (k - 1) (ξ₁ (k - 1) - ξ₂ (k - 1))) (nrm k (ξ₁ k - ξ₂ k)))
          (nrm (k + 1) (ξ₁ (k + 1) - ξ₂ (k + 1)))) :
    ∃ ξstar : ℤ → E, (∀ k, nrm k (ξstar k) ≤ R) ∧ Φ ξstar = ξstar ∧
      ∀ L : ℕ, (∀ ξ : ℤ → E, (∀ k, ξ (k + (L : ℤ)) = ξ k) →
          ∀ k, Φ ξ (k + (L : ℤ)) = Φ ξ k) →
        ∀ k, ξstar (k + (L : ℤ)) = ξstar k := by
  have hnrm_zero : ∀ k, nrm k 0 = 0 := fun k ↦
    le_antisymm (by simpa using hnrm_hi k 0) (hnrm_nn k 0)
  have hnrm_cont : ∀ k, Continuous (nrm k) := fun k ↦
    Metric.continuous_iff.mpr fun v ε hε ↦
      ⟨ε / (C_hi + 1), div_pos hε (by linarith), fun w hw ↦ by
        rw [Real.dist_eq]
        have h1 : nrm k w - nrm k v ≤ nrm k (w - v) := by
          have := hnrm_add k (w - v) v; rw [sub_add_cancel] at this; linarith
        have h2 : nrm k v - nrm k w ≤ nrm k (w - v) := by
          have := hnrm_add k (v - w) w
          rw [sub_add_cancel, ← neg_sub w v, hnrm_neg] at this; linarith
        calc |nrm k w - nrm k v| ≤ C_hi * ‖w - v‖ :=
              (abs_sub_le_iff.mpr ⟨h1, h2⟩).trans (hnrm_hi k (w - v))
          _ ≤ (C_hi + 1) * dist w v := by rw [dist_eq_norm]; nlinarith [norm_nonneg (w - v)]
          _ < (C_hi + 1) * (ε / (C_hi + 1)) := mul_lt_mul_of_pos_left hw (by linarith)
          _ = ε := mul_div_cancel₀ ε (by linarith)⟩
  let seq : ℕ → ℤ → E := fun m ↦ Φ^[m] (fun _ ↦ 0)
  have hseq_mem : ∀ m k, nrm k (seq m k) ≤ R := fun m ↦ by
    induction m with
    | zero => intro k; change nrm k 0 ≤ R; rwa [hnrm_zero]
    | succ m ih => intro k; simpa only [seq, Function.iterate_succ_apply'] using hΦ_mem (seq m) ih k
  have hseq_diff : ∀ m k, nrm k (seq (m + 1) k - seq m k) ≤ θ ^ m * (2 * R) := fun m ↦ by
    induction m with
    | zero =>
      intro k; rw [show seq 1 k - seq 0 k = seq 1 k by simp [seq], pow_zero, one_mul]
      exact (hseq_mem 1 k).trans (by linarith)
    | succ m ih =>
      intro k
      calc nrm k (seq (m + 2) k - seq (m + 1) k)
          = nrm k (Φ (seq (m + 1)) k - Φ (seq m) k) := by
              simp only [seq, Function.iterate_succ_apply']
        _ ≤ θ * max (max (nrm (k - 1) (seq (m + 1) (k - 1) - seq m (k - 1)))
              (nrm k (seq (m + 1) k - seq m k)))
              (nrm (k + 1) (seq (m + 1) (k + 1) - seq m (k + 1))) :=
            hΦ_contr (seq (m + 1)) (seq m) (hseq_mem (m + 1)) (hseq_mem m) k
        _ ≤ θ * (θ ^ m * (2 * R)) :=
            mul_le_mul_of_nonneg_left (max_le (max_le (ih (k - 1)) (ih k)) (ih (k + 1))) hθ0
        _ = θ ^ (m + 1) * (2 * R) := by rw [pow_succ']; ring
  have hcauchy : ∀ k, CauchySeq (fun m ↦ seq m k) := fun k ↦
    cauchySeq_of_le_geometric θ (2 * R / c_lo) hθ1 fun m ↦ by
      rw [dist_comm, dist_eq_norm]
      calc ‖seq (m + 1) k - seq m k‖ ≤ nrm k (seq (m + 1) k - seq m k) / c_lo :=
            (le_div_iff₀' hlo).mpr (hnrm_lo k _)
        _ ≤ (θ ^ m * (2 * R)) / c_lo := div_le_div_of_nonneg_right (hseq_diff m k) hlo.le
        _ = (2 * R / c_lo) * θ ^ m := by ring
  choose ξstar hlim using fun k ↦ cauchySeq_tendsto_of_complete (hcauchy k)
  have hξ_mem : ∀ k, nrm k (ξstar k) ≤ R := fun k ↦
    le_of_tendsto ((hnrm_cont k).continuousAt.tendsto.comp (hlim k))
      (Eventually.of_forall fun m ↦ hseq_mem m k)
  have hξ_fix : Φ ξstar = ξstar := funext fun k ↦ by
    have hlim_lhs : Tendsto (fun m ↦ nrm k (seq (m + 1) k - Φ ξstar k)) atTop
        (𝓝 (nrm k (ξstar k - Φ ξstar k))) :=
      (hnrm_cont k).continuousAt.tendsto.comp
        (((hlim k).comp (tendsto_add_atTop_nat 1)).sub tendsto_const_nhds)
    have hlim_at : ∀ j : ℤ, Tendsto (fun m ↦ nrm j (seq m j - ξstar j)) atTop (𝓝 0) := fun j ↦ by
      have := (hnrm_cont j).continuousAt.tendsto.comp
        ((hlim j).sub (tendsto_const_nhds (x := ξstar j)))
      simpa [Function.comp_def, sub_self, hnrm_zero] using this
    have hlim_rhs : Tendsto (fun m ↦ θ * max (max (nrm (k - 1) (seq m (k - 1) - ξstar (k - 1)))
        (nrm k (seq m k - ξstar k))) (nrm (k + 1) (seq m (k + 1) - ξstar (k + 1))))
        atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := θ)).mul
        (((hlim_at (k - 1)).max (hlim_at k)).max (hlim_at (k + 1)))
    have hle : nrm k (ξstar k - Φ ξstar k) ≤ 0 :=
      le_of_tendsto_of_tendsto' hlim_lhs hlim_rhs fun m ↦ by
        simpa only [seq, Function.iterate_succ_apply'] using
          hΦ_contr (seq m) ξstar (hseq_mem m) hξ_mem k
    exact (sub_eq_zero.mp (norm_le_zero_iff.mp
      (nonpos_of_mul_nonpos_right ((hnrm_lo k _).trans hle) hlo))).symm
  refine ⟨ξstar, hξ_mem, hξ_fix, fun L hper k ↦ ?_⟩
  have hseq_per : ∀ m j, seq m (j + (L : ℤ)) = seq m j := fun m ↦ by
    induction m with
    | zero => intro j; rfl
    | succ m ih => intro j; simpa only [seq, Function.iterate_succ_apply'] using hper (seq m) ih j
  exact tendsto_nhds_unique (hlim (k + (L : ℤ)))
    ((hlim k).congr fun m ↦ (hseq_per m k).symm)

/-- 1-step adapted-norm hyperbolic shadowing solver in local Banach coordinates `ℤ → E`:
produces a bounded correction sequence `ξstar : ℤ → E` solving
`g_step k (c k + ξstar k) = c (k + 1) + ξstar (k + 1)` and inheriting `L`-periodicity whenever
the input data `(P_ch, A, g_step, c)` is `L`-periodic. -/
theorem exists_chart_shadowing_seq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E]
    {P_ch P_f : ℤ → (E →L[ℝ] E)} {A : ℤ → (E ≃L[ℝ] E)} {g_step : ℤ → E → E} {c : ℤ → E}
    {sCh uCh : ℤ → E → ℝ} {θ_ad K0 C_hi M_dfs ε_lip R_ad δ_err : ℝ}
    (hθ0 : 0 < θ_ad) (hθ1 : θ_ad < 1) (hK0 : 0 < K0) (hChi : 0 < C_hi) (hMdfs : 1 ≤ M_dfs)
    (hεlip : 0 < ε_lip) (hRad : 0 < R_ad) (hδnn : 0 ≤ δ_err)
    (hPidem : ∀ k v, P_ch k (P_ch k v) = P_ch k v)
    (hAsymm_comm : ∀ k v, (A k).symm (P_f k v) = P_ch k ((A k).symm v))
    (hPjump : ∀ k, ‖P_f k - P_ch (k + 1)‖ ≤ 1 / 2)
    (hAsymm_op : ∀ k v, ‖(A k).symm v‖ ≤ M_dfs * ‖v‖)
    (hs_nn : ∀ k v, 0 ≤ sCh k v)
    (hs_neg : ∀ k v, sCh k (-v) = sCh k v) (hu_neg : ∀ k v, uCh k (-v) = uCh k v)
    (hs_add : ∀ k v w, sCh k (v + w) ≤ sCh k v + sCh k w)
    (hu_add : ∀ k v w, uCh k (v + w) ≤ uCh k v + uCh k w)
    (hs_P : ∀ k v, sCh k (P_ch k v) = sCh k v)
    (hu_Q : ∀ k v, uCh k (v - P_ch k v) = uCh k v)
    (hs_Q0 : ∀ k v, sCh k (v - P_ch k v) = 0)
    (hu_P0 : ∀ k v, uCh k (P_ch k v) = 0)
    (hnorm_le : ∀ k v, ‖v‖ ≤ K0 * max (sCh k v) (uCh k v))
    (hs_hi : ∀ k v, sCh k v ≤ C_hi * ‖v‖) (hu_hi : ∀ k v, uCh k v ≤ C_hi * ‖v‖)
    (hs_A : ∀ k v, sCh (k + 1) (A k v) ≤ (θ_ad + (1 - θ_ad) / 8) * max (sCh k v) (uCh k v))
    (hu_As : ∀ k v,
      uCh k ((A k).symm v) ≤ (θ_ad + (1 - θ_ad) / 8) * max (sCh (k + 1) v) (uCh (k + 1) v))
    (hrem_lip : ∀ k v₁ v₂, max (sCh k v₁) (uCh k v₁) ≤ R_ad → max (sCh k v₂) (uCh k v₂) ≤ R_ad →
      ‖(g_step k (c k + v₁) - g_step k (c k) - A k v₁) -
        (g_step k (c k + v₂) - g_step k (c k) - A k v₂)‖ ≤ ε_lip * ‖v₁ - v₂‖)
    (hjump : ∀ k, ‖g_step k (c k) - c (k + 1)‖ ≤ δ_err)
    (hε_small : C_hi * M_dfs * ε_lip * K0 ≤ (1 - θ_ad) / 8)
    (hδ_small : C_hi * M_dfs * δ_err ≤ ((1 - θ_ad) / 2) * R_ad) :
    ∃ ξstar : ℤ → E, (∀ k, max (sCh k (ξstar k)) (uCh k (ξstar k)) ≤ R_ad) ∧
      (∀ k, g_step k (c k + ξstar k) = c (k + 1) + ξstar (k + 1)) ∧
      ∀ L : ℕ, (∀ k, P_ch (k + (L : ℤ)) = P_ch k) → (∀ k, A (k + (L : ℤ)) = A k) →
        (∀ k, g_step (k + (L : ℤ)) = g_step k) → (∀ k, c (k + (L : ℤ)) = c k) →
        ∀ k, ξstar (k + (L : ℤ)) = ξstar k := by
  let Q_ch : ℤ → (E →L[ℝ] E) := fun k ↦ ContinuousLinearMap.id ℝ E - P_ch k
  let adNorm : ℤ → E → ℝ := fun k v ↦ max (sCh k v) (uCh k v)
  let r_c : ℝ := (1 + θ_ad) / 2
  have hrc0 : 0 < r_c := by dsimp [r_c]; linarith
  have hrc1 : r_c < 1 := by dsimp [r_c]; linarith
  have hQ_apply : ∀ k v, Q_ch k v = v - P_ch k v := fun _ _ ↦ rfl
  have hPQ : ∀ k v, P_ch k (Q_ch k v) = 0 := fun k v ↦ by
    rw [hQ_apply, map_sub, hPidem, sub_self]
  have hQP : ∀ k v, Q_ch k (P_ch k v) = 0 := fun k v ↦ by rw [hQ_apply, hPidem, sub_self]
  have hQQ : ∀ k v, Q_ch k (Q_ch k v) = Q_ch k v := fun k v ↦ by
    rw [hQ_apply, hQ_apply, map_sub, hPidem, sub_self, sub_zero]
  have had_split : ∀ k v w, adNorm k (P_ch k v + Q_ch k w) = max (sCh k v) (uCh k w) :=
    fun k v w ↦ by
      have hs : sCh k (P_ch k v + Q_ch k w) = sCh k v := le_antisymm
        (by have := hs_add k (P_ch k v) (Q_ch k w); rwa [hs_P, hQ_apply, hs_Q0, add_zero] at this)
        (by have := hs_add k (P_ch k v + Q_ch k w) (-Q_ch k w)
            rwa [add_neg_cancel_right, hs_P, hs_neg, hQ_apply, hs_Q0, add_zero] at this)
      have hu : uCh k (P_ch k v + Q_ch k w) = uCh k w := le_antisymm
        (by have := hu_add k (P_ch k v) (Q_ch k w); rwa [hu_P0, hQ_apply, hu_Q, zero_add] at this)
        (by have := hu_add k (P_ch k v + Q_ch k w) (-P_ch k v)
            rwa [add_neg_cancel_comm, hQ_apply, hu_Q, hu_neg, hu_P0, add_zero] at this)
      dsimp only [adNorm]; rw [hs, hu]
  have had_nn : ∀ k v, 0 ≤ adNorm k v := fun k v ↦ (hs_nn k v).trans (le_max_left _ _)
  have had_neg : ∀ k v, adNorm k (-v) = adNorm k v := fun k v ↦ by
    dsimp only [adNorm]; rw [hs_neg, hu_neg]
  have had_add : ∀ k v w, adNorm k (v + w) ≤ adNorm k v + adNorm k w := fun k v w ↦
    max_le ((hs_add k v w).trans (add_le_add (le_max_left _ _) (le_max_left _ _)))
      ((hu_add k v w).trans (add_le_add (le_max_right _ _) (le_max_right _ _)))
  have had_lo : ∀ k v, K0⁻¹ * ‖v‖ ≤ adNorm k v := fun k v ↦ by
    rw [inv_mul_le_iff₀ hK0]; exact hnorm_le k v
  have had_hi : ∀ k v, adNorm k v ≤ C_hi * ‖v‖ := fun k v ↦ max_le (hs_hi k v) (hu_hi k v)
  let rem : ℤ → E → E := fun k v ↦ g_step k (c k + v) - g_step k (c k) - A k v
  let Φ : (ℤ → E) → (ℤ → E) := fun ξ k ↦
    P_ch k (g_step (k - 1) (c (k - 1) + ξ (k - 1)) - c k) +
      Q_ch k ((A k).symm (ξ (k + 1) + c (k + 1) - g_step k (c k + ξ k) + A k (ξ k)))
  have hΦ_contr : ∀ ξ₁ ξ₂ : ℤ → E,
      (∀ k, adNorm k (ξ₁ k) ≤ R_ad) → (∀ k, adNorm k (ξ₂ k) ≤ R_ad) →
      ∀ k, adNorm k (Φ ξ₁ k - Φ ξ₂ k) ≤
        r_c * max (max (adNorm (k - 1) (ξ₁ (k - 1) - ξ₂ (k - 1))) (adNorm k (ξ₁ k - ξ₂ k)))
          (adNorm (k + 1) (ξ₁ (k + 1) - ξ₂ (k + 1))) := by
    intro ξ₁ ξ₂ hξ₁ hξ₂ k
    set u_s : E := g_step (k - 1) (c (k - 1) + ξ₁ (k - 1)) - g_step (k - 1) (c (k - 1) + ξ₂ (k - 1))
    set u_u : E := (A k).symm ((ξ₁ (k + 1) - ξ₂ (k + 1)) - (rem k (ξ₁ k) - rem k (ξ₂ k)))
    have hdiff_eq : Φ ξ₁ k - Φ ξ₂ k = P_ch k u_s + Q_ch k u_u := by
      have h1 : (ξ₁ (k + 1) + c (k + 1) - g_step k (c k + ξ₁ k) + A k (ξ₁ k)) -
          (ξ₂ (k + 1) + c (k + 1) - g_step k (c k + ξ₂ k) + A k (ξ₂ k)) =
          (ξ₁ (k + 1) - ξ₂ (k + 1)) - (rem k (ξ₁ k) - rem k (ξ₂ k)) := by dsimp only [rem]; abel
      dsimp only [Φ, u_s, u_u]
      rw [add_sub_add_comm, ← map_sub, ← map_sub, ← map_sub, h1]; congr 2; abel
    rw [hdiff_eq, had_split]
    set M := max (max (adNorm (k - 1) (ξ₁ (k - 1) - ξ₂ (k - 1))) (adNorm k (ξ₁ k - ξ₂ k)))
      (adNorm (k + 1) (ξ₁ (k + 1) - ξ₂ (k + 1)))
    have hM_prev : adNorm (k - 1) (ξ₁ (k - 1) - ξ₂ (k - 1)) ≤ M :=
      (le_max_left _ _).trans (le_max_left _ _)
    have hM_curr : adNorm k (ξ₁ k - ξ₂ k) ≤ M := (le_max_right _ _).trans (le_max_left _ _)
    have hM_next : adNorm (k + 1) (ξ₁ (k + 1) - ξ₂ (k + 1)) ≤ M := le_max_right _ _
    have hM_nn : 0 ≤ M := (had_nn k _).trans hM_curr
    have hε1 : C_hi * ε_lip * K0 ≤ (1 - θ_ad) / 8 := by nlinarith
    refine max_le ?_ ?_
    · have hus : u_s = A (k - 1) (ξ₁ (k - 1) - ξ₂ (k - 1)) +
          (rem (k - 1) (ξ₁ (k - 1)) - rem (k - 1) (ξ₂ (k - 1))) := by
        dsimp only [u_s, rem]; rw [map_sub]; abel
      have hlin : sCh k (A (k - 1) (ξ₁ (k - 1) - ξ₂ (k - 1))) ≤ (θ_ad + (1 - θ_ad) / 8) * M := by
        have h1 := hs_A (k - 1) (ξ₁ (k - 1) - ξ₂ (k - 1)); rw [sub_add_cancel] at h1
        exact h1.trans (mul_le_mul_of_nonneg_left hM_prev (by linarith))
      have hrem_bd : sCh k (rem (k - 1) (ξ₁ (k - 1)) - rem (k - 1) (ξ₂ (k - 1))) ≤
          ((1 - θ_ad) / 8) * M :=
        ((hs_hi k _).trans <| mul_le_mul_of_nonneg_left
          ((hrem_lip (k - 1) _ _ (hξ₁ _) (hξ₂ _)).trans (mul_le_mul_of_nonneg_left
            ((hnorm_le (k - 1) _).trans (mul_le_mul_of_nonneg_left hM_prev hK0.le))
            hεlip.le)) hChi.le).trans
          ((le_of_eq (by ring)).trans (mul_le_mul_of_nonneg_right hε1 hM_nn))
      have htri := hus ▸ hs_add k (A (k - 1) (ξ₁ (k - 1) - ξ₂ (k - 1)))
        (rem (k - 1) (ξ₁ (k - 1)) - rem (k - 1) (ξ₂ (k - 1)))
      dsimp only [r_c]; nlinarith
    · have huu : u_u = (A k).symm (ξ₁ (k + 1) - ξ₂ (k + 1)) +
          -((A k).symm (rem k (ξ₁ k) - rem k (ξ₂ k))) := by
        dsimp only [u_u]; rw [map_sub, sub_eq_add_neg]
      have hlin : uCh k ((A k).symm (ξ₁ (k + 1) - ξ₂ (k + 1))) ≤ (θ_ad + (1 - θ_ad) / 8) * M :=
        (hu_As k _).trans (mul_le_mul_of_nonneg_left hM_next (by linarith))
      have hrem_bd : uCh k ((A k).symm (rem k (ξ₁ k) - rem k (ξ₂ k))) ≤ ((1 - θ_ad) / 8) * M :=
        ((hu_hi k _).trans <| mul_le_mul_of_nonneg_left
          ((hAsymm_op k _).trans <| mul_le_mul_of_nonneg_left
            ((hrem_lip k _ _ (hξ₁ k) (hξ₂ k)).trans (mul_le_mul_of_nonneg_left
              ((hnorm_le k _).trans (mul_le_mul_of_nonneg_left hM_curr hK0.le)) hεlip.le))
            (by linarith)) hChi.le).trans
          ((le_of_eq (by ring)).trans (mul_le_mul_of_nonneg_right hε_small hM_nn))
      have htri : uCh k u_u ≤ uCh k ((A k).symm (ξ₁ (k + 1) - ξ₂ (k + 1))) +
          uCh k ((A k).symm (rem k (ξ₁ k) - rem k (ξ₂ k))) := by
        rw [huu]; exact (hu_add k _ _).trans_eq (by rw [hu_neg])
      dsimp only [r_c]; nlinarith
  have hΦ_zero : ∀ k, adNorm k (Φ (fun _ ↦ 0) k) ≤ (1 - r_c) * R_ad := fun k ↦ by
    have hΦ0 : Φ (fun _ ↦ 0) k = P_ch k (g_step (k - 1) (c (k - 1)) - c k) +
        Q_ch k ((A k).symm (-(g_step k (c k) - c (k + 1)))) := by
      dsimp only [Φ]; simp only [add_zero, map_zero, zero_add]; congr 2; abel_nf
    rw [hΦ0, had_split, show (1 - r_c) * R_ad = ((1 - θ_ad) / 2) * R_ad by dsimp [r_c]; ring]
    refine max_le ?_ ?_
    · have h1 := hjump (k - 1); rw [sub_add_cancel] at h1
      have h2 := (hs_hi k _).trans (mul_le_mul_of_nonneg_left h1 hChi.le)
      have h3 : C_hi * δ_err ≤ C_hi * M_dfs * δ_err := by
        calc C_hi * δ_err = C_hi * 1 * δ_err := by ring
          _ ≤ C_hi * M_dfs * δ_err :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hMdfs hChi.le) hδnn
      exact h2.trans (h3.trans hδ_small)
    · have h1 : ‖(A k).symm (-(g_step k (c k) - c (k + 1)))‖ ≤ M_dfs * δ_err := by
        refine (hAsymm_op k _).trans ?_; rw [norm_neg]
        exact mul_le_mul_of_nonneg_left (hjump k) (by linarith)
      exact ((hu_hi k _).trans (mul_le_mul_of_nonneg_left h1 hChi.le)).trans
        ((le_of_eq (by ring)).trans hδ_small)
  have hΦ_mem : ∀ ξ : ℤ → E, (∀ k, adNorm k (ξ k) ≤ R_ad) → ∀ k, adNorm k (Φ ξ k) ≤ R_ad := by
    intro ξ hξ k
    have h0_mem : ∀ j, adNorm j ((fun _ : ℤ ↦ (0 : E)) j) ≤ R_ad := fun j ↦
      le_trans (by simpa using had_hi j 0) hRad.le
    have hcontr := hΦ_contr ξ (fun _ ↦ 0) hξ h0_mem k; simp only [sub_zero] at hcontr
    have htri := had_add k (Φ ξ k - Φ (fun _ ↦ 0) k) (Φ (fun _ ↦ 0) k)
    rw [sub_add_cancel] at htri
    calc adNorm k (Φ ξ k) ≤ r_c * R_ad + (1 - r_c) * R_ad :=
          htri.trans (add_le_add (hcontr.trans (mul_le_mul_of_nonneg_left
            (max_le (max_le (hξ (k - 1)) (hξ k)) (hξ (k + 1))) hrc0.le)) (hΦ_zero k))
      _ = R_ad := by ring
  obtain ⟨ξstar, hξ_mem, hξ_fix, hξ_per⟩ := exists_fixedPoint_periodic_of_contraction
    (inv_pos.mpr hK0) hChi.le hrc0.le hrc1 hRad.le had_nn had_neg had_add had_lo had_hi
    Φ hΦ_mem hΦ_contr
  refine ⟨ξstar, hξ_mem, fun k ↦ ?_, fun L hPp hAp hgp hcp ↦ hξ_per L fun ξ hξp k ↦ ?_⟩
  · let e : E := c (k + 1) + ξstar (k + 1) - g_step k (c k + ξstar k)
    have hPe : P_ch (k + 1) e = 0 := by
      have hPfix := congrArg (P_ch (k + 1)) (congrFun hξ_fix (k + 1))
      dsimp only [Φ] at hPfix
      rw [map_add, hPidem, hPQ, add_zero, add_sub_cancel_right] at hPfix
      dsimp only [e]
      rw [show c (k + 1) + ξstar (k + 1) - g_step k (c k + ξstar k) =
          ξstar (k + 1) - (g_step k (c k + ξstar k) - c (k + 1)) by abel,
        map_sub, ← hPfix, sub_self]
    have hQe : Q_ch k ((A k).symm e) = 0 := by
      have hQfix := congrArg (Q_ch k) (congrFun hξ_fix k)
      dsimp only [Φ] at hQfix
      rw [map_add, hQP, zero_add, hQQ,
        show ξstar (k + 1) + c (k + 1) - g_step k (c k + ξstar k) + A k (ξstar k) =
          e + A k (ξstar k) by dsimp only [e]; abel,
        map_add, ContinuousLinearEquiv.symm_apply_apply, map_add] at hQfix
      have hsub := congrArg (fun u ↦ u - Q_ch k (ξstar k)) hQfix
      simpa [add_sub_cancel_right, sub_self] using hsub
    have hPfe : P_f k e = e := by
      have h1 : P_ch k ((A k).symm e) = (A k).symm e := by
        rw [hQ_apply] at hQe; exact (sub_eq_zero.mp hQe).symm
      rw [← hAsymm_comm] at h1; exact (A k).symm.injective h1
    have he_norm : ‖e‖ ≤ (1 / 2) * ‖e‖ := by
      have h1 : e = (P_f k - P_ch (k + 1)) e := by
        change e = P_f k e - P_ch (k + 1) e; rw [hPfe, hPe, sub_zero]
      conv_lhs => rw [h1]
      exact ((P_f k - P_ch (k + 1)).le_opNorm e).trans
        (mul_le_mul_of_nonneg_right (hPjump k) (norm_nonneg e))
    exact (sub_eq_zero.mp (norm_le_zero_iff.mp (by linarith [norm_nonneg e]))).symm
  · dsimp only [Φ]
    have hQp : Q_ch (k + (L : ℤ)) = Q_ch k := by dsimp only [Q_ch]; rw [hPp k]
    rw [show k + (L : ℤ) - 1 = (k - 1) + (L : ℤ) by omega,
      show k + (L : ℤ) + 1 = (k + 1) + (L : ℤ) by omega,
      hPp k, hQp, hgp (k - 1), hgp k, hcp (k - 1), hcp k, hcp (k + 1),
      hξp (k - 1), hξp k, hξp (k + 1), hAp k]

end Dynamics
