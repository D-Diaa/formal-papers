/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.CoronaCauchyBeltrami.SemmesTrace

/-!
# 1D Hausdorff Area Formula, Cauchy Pullback, and Poisson Jump Identity

This module supplies the real-axis boundary measure and Poisson approximate-identity tools used in
the proof of Semmes's Beltrami–Cauchy jump representation theorem:

1. **Real-axis derivative measurability and bi-Lipschitz bounds**: for a homeomorphism
   `ρ : ℂ ≃ₜ ℂ` that is `L`-bi-Lipschitz on `ℝ` and complex-differentiable with nonzero derivative
   at every `t : ℝ`, `t ↦ deriv ρ (t : ℂ)` is Borel measurable and satisfies
   `L⁻¹ ≤ ‖deriv ρ (t : ℂ)‖ ≤ L`.
2. **1D Hausdorff area formula**: for every measurable `s : Set ℝ`,
   `(μH[1] : Measure ℂ) ((fun t : ℝ ↦ ρ (t : ℂ)) '' s) = ∫⁻ t in s, ‖deriv ρ (t : ℂ)‖ₑ ∂volume`.
3. **Unit-tangent pushforward and Cauchy integral pullback**: pushing forward a density
   `ψ ∈ L^∞(curveArcLengthMeasure (ρ ⁻¹' E))` to
   `φ w := ψ (ρ.symm w) * (deriv ρ ((ρ.symm w).re : ℂ) / ‖deriv ρ ((ρ.symm w).re : ℂ)‖)` yields
   `φ ∈ L^∞(curveArcLengthMeasure E)` whose unit-tangent-rotated pullback equals `ψ` everywhere on
   `ρ ⁻¹' E`, and expresses `offCurveCauchyIntegral E φ w₀` as a weighted real-line integral.
4. **Poisson approximate identity in `L¹`**: for any bounded Cauchy decomposition `(g, ψ, c)` across
   a compact real set `E₀ ⊆ ℝ`, `g(x + iε) - g(x - iε)` equals the Poisson integral of `ψ` and
   converges in `L¹(ℝ)` (hence also in vertical average on `[-A, A]`) to `S₀.indicator (ψ ∘ ofReal)`
   as `ε → 0⁺`.
-/

@[expose] public section

open MeasureTheory Measure Filter Topology Set Metric
open scoped ENNReal NNReal ComplexOrder

namespace Complex

section DerivRealBounds

/-- If `ρ : ℂ ≃ₜ ℂ` is `L`-bi-Lipschitz on `ℝ` and complex-differentiable at every real point,
then `L⁻¹ ≤ ‖deriv ρ (t : ℂ)‖ ≤ L` for all `t : ℝ`. -/
theorem deriv_ofReal_bounds {L : ℝ} {ρ : ℂ ≃ₜ ℂ}
    (hbilip : ∀ s t : ℝ, L⁻¹ * |s - t| ≤ ‖ρ s - ρ t‖ ∧ ‖ρ s - ρ t‖ ≤ L * |s - t|)
    (hdiff : ∀ t : ℝ, DifferentiableAt ℂ (ρ : ℂ → ℂ) (t : ℂ)) (t : ℝ) :
    L⁻¹ ≤ ‖deriv (ρ : ℂ → ℂ) (t : ℂ)‖ ∧ ‖deriv (ρ : ℂ → ℂ) (t : ℂ)‖ ≤ L := by
  have hda : HasDerivAt (fun s : ℝ ↦ ρ (s : ℂ)) (deriv (ρ : ℂ → ℂ) (t : ℂ)) t :=
    (hdiff t).hasDerivAt.comp_ofReal
  have hslope : Tendsto (fun n : ℕ ↦
      ((ρ ((t + ((n : ℝ) + 1)⁻¹ : ℝ) : ℂ) - ρ (t : ℂ)) / ((((n : ℝ) + 1)⁻¹ : ℝ) : ℂ)))
      atTop (𝓝 (deriv (ρ : ℂ → ℂ) (t : ℂ))) := by
    have hstep : Tendsto (fun n : ℕ ↦ t + ((n : ℝ) + 1)⁻¹) atTop (𝓝[≠] t) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
      · simpa using (tendsto_const_nhds (x := t)).add tendsto_one_div_add_atTop_nhds_zero_nat
      · exact Eventually.of_forall fun n ↦ by
          simp only [mem_compl_iff, mem_singleton_iff, add_eq_left, inv_eq_zero]
          linarith [Nat.cast_nonneg (α := ℝ) n]
    have hlim := (hasDerivAt_iff_tendsto_slope.mp hda).comp hstep
    refine hlim.congr fun n ↦ ?_
    simp only [Function.comp_apply, slope_def_module, add_sub_cancel_left, Complex.real_smul,
      div_eq_mul_inv, mul_comm, Complex.ofReal_inv]
  have hnorm : Tendsto (fun n : ℕ ↦
      ‖ρ ((t + ((n : ℝ) + 1)⁻¹ : ℝ) : ℂ) - ρ (t : ℂ)‖ / ((n : ℝ) + 1)⁻¹)
      atTop (𝓝 ‖deriv (ρ : ℂ → ℂ) (t : ℂ)‖) := by
    refine hslope.norm.congr fun n ↦ ?_
    have hn : (0 : ℝ) < ((n : ℝ) + 1)⁻¹ := by positivity
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hn.le]
  have hlow : ∀ n : ℕ, L⁻¹ ≤ ‖ρ ((t + ((n : ℝ) + 1)⁻¹ : ℝ) : ℂ) - ρ (t : ℂ)‖ / ((n : ℝ) + 1)⁻¹ :=
    fun n ↦ by
      have hn : (0 : ℝ) < ((n : ℝ) + 1)⁻¹ := by positivity
      have hb := (hbilip (t + ((n : ℝ) + 1)⁻¹) t).1
      rw [add_sub_cancel_left, abs_of_pos hn] at hb
      exact (le_div_iff₀ hn).mpr hb
  have hup : ∀ n : ℕ, ‖ρ ((t + ((n : ℝ) + 1)⁻¹ : ℝ) : ℂ) - ρ (t : ℂ)‖ / ((n : ℝ) + 1)⁻¹ ≤ L :=
    fun n ↦ by
      have hn : (0 : ℝ) < ((n : ℝ) + 1)⁻¹ := by positivity
      have hb := (hbilip (t + ((n : ℝ) + 1)⁻¹) t).2
      rw [add_sub_cancel_left, abs_of_pos hn] at hb
      exact (div_le_iff₀ hn).mpr hb
  exact ⟨ge_of_tendsto' hnorm hlow, le_of_tendsto' hnorm hup⟩

/-- Borel measurability of `t ↦ deriv ρ (t : ℂ)` on `ℝ` via difference quotients. -/
theorem measurable_deriv_ofReal {ρ : ℂ ≃ₜ ℂ}
    (hdiff : ∀ t : ℝ, DifferentiableAt ℂ (ρ : ℂ → ℂ) (t : ℂ)) :
    Measurable (fun t : ℝ ↦ deriv (ρ : ℂ → ℂ) (t : ℂ)) := by
  let q : ℕ → ℝ → ℂ := fun n t ↦
    (ρ ((t + ((n : ℝ) + 1)⁻¹ : ℝ) : ℂ) - ρ (t : ℂ)) / ((((n : ℝ) + 1)⁻¹ : ℝ) : ℂ)
  have hqm : ∀ n : ℕ, Measurable (q n) := fun n ↦ by
    have hc : Continuous (q n) :=
      ((ρ.continuous.comp (Complex.continuous_ofReal.comp
        (continuous_id.add continuous_const))).sub
        (ρ.continuous.comp Complex.continuous_ofReal)).div_const _
    exact hc.measurable
  refine measurable_of_tendsto_metrizable hqm (tendsto_pi_nhds.mpr fun t ↦ ?_)
  have hda : HasDerivAt (fun s : ℝ ↦ ρ (s : ℂ)) (deriv (ρ : ℂ → ℂ) (t : ℂ)) t :=
    (hdiff t).hasDerivAt.comp_ofReal
  have hstep : Tendsto (fun n : ℕ ↦ t + ((n : ℝ) + 1)⁻¹) atTop (𝓝[≠] t) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · simpa using (tendsto_const_nhds (x := t)).add tendsto_one_div_add_atTop_nhds_zero_nat
    · exact Eventually.of_forall fun n ↦ by
        simp only [mem_compl_iff, mem_singleton_iff, add_eq_left, inv_eq_zero]
        linarith [Nat.cast_nonneg (α := ℝ) n]
  have hlim := (hasDerivAt_iff_tendsto_slope.mp hda).comp hstep
  refine hlim.congr fun n ↦ ?_
  simp only [Function.comp_apply, q, slope_def_module, add_sub_cancel_left, Complex.real_smul,
    div_eq_mul_inv, mul_comm, Complex.ofReal_inv]

end DerivRealBounds

section HausdorffAreaFormula

private lemma exists_gaussian_rat_dist_lt (z : ℂ) {r : ℝ} (hr : 0 < r) :
    ∃ p q : ℚ, ‖z - ((p : ℂ) + (q : ℂ) * I)‖ < r := by
  obtain ⟨p, hp1, hp2⟩ := exists_rat_btwn (sub_lt_self z.re (by linarith : 0 < r / 4))
  obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (sub_lt_self z.im (by linarith : 0 < r / 4))
  refine ⟨p, q, ?_⟩
  have hre : |(z - ((p : ℂ) + (q : ℂ) * I)).re| < r / 2 := by
    have heq : (z - ((p : ℂ) + (q : ℂ) * I)).re = z.re - (p : ℝ) := by simp
    rw [heq, abs_lt]; constructor <;> linarith
  have him : |(z - ((p : ℂ) + (q : ℂ) * I)).im| < r / 2 := by
    have heq : (z - ((p : ℂ) + (q : ℂ) * I)).im = z.im - (q : ℝ) := by simp
    rw [heq, abs_lt]; constructor <;> linarith
  exact (Complex.norm_le_abs_re_add_abs_im _).trans_lt (by linarith)

/-- **1D Hausdorff area formula** for the real curve `t ↦ ρ (t : ℂ)`: for every `L`-bi-Lipschitz
homeomorphism `ρ : ℂ ≃ₜ ℂ` that is complex-differentiable at every real point, the 1-dimensional
Hausdorff measure of the image of any measurable set `s : Set ℝ` equals
`∫⁻ t in s, ‖deriv ρ (t : ℂ)‖ₑ ∂volume`. -/
theorem hausdorffMeasure_image_ofReal_eq {L : ℝ} {ρ : ℂ ≃ₜ ℂ} (hL : 1 ≤ L)
    (hbilip : ∀ s t : ℝ, L⁻¹ * |s - t| ≤ ‖ρ s - ρ t‖ ∧ ‖ρ s - ρ t‖ ≤ L * |s - t|)
    (hdiff : ∀ t : ℝ, DifferentiableAt ℂ (ρ : ℂ → ℂ) (t : ℂ))
    {s : Set ℝ} (hs : MeasurableSet s) :
    (μH[1] : Measure ℂ) ((fun t : ℝ ↦ ρ (t : ℂ)) '' s) =
      ∫⁻ t in s, ‖deriv (ρ : ℂ → ℂ) (t : ℂ)‖ₑ ∂volume := by
  let γ : ℝ → ℂ := fun t ↦ ρ (t : ℂ)
  have hγ_emb : IsClosedEmbedding γ :=
    ρ.isClosedEmbedding.comp Complex.isometry_ofReal.isClosedEmbedding
  have hγ_memb : MeasurableEmbedding γ := hγ_emb.measurableEmbedding
  have hγ_cont : Continuous γ := ρ.continuous.comp Complex.continuous_ofReal
  have hd_meas : Measurable (fun t : ℝ ↦ ‖deriv (ρ : ℂ → ℂ) (t : ℂ)‖ₑ) :=
    (measurable_deriv_ofReal hdiff).eNorm
  have hd_bds : ∀ t : ℝ, L⁻¹ ≤ ‖deriv (ρ : ℂ → ℂ) (t : ℂ)‖ ∧ ‖deriv (ρ : ℂ → ℂ) (t : ℂ)‖ ≤ L :=
    deriv_ofReal_bounds hbilip hdiff
  have hL_pos : 0 < L := lt_of_lt_of_le zero_lt_one hL
  -- First prove the identity for every measurable set `t` of finite Lebesgue measure.
  have hfin_eq : ∀ {t : Set ℝ}, MeasurableSet t → volume t < ⊤ →
      (μH[1] : Measure ℂ) (γ '' t) = ∫⁻ u in t, ‖deriv (ρ : ℂ → ℂ) (u : ℂ)‖ₑ ∂volume := by
    intro t ht ht_fin
    have hγ_lip : LipschitzWith (Real.toNNReal L) γ := by
      refine LipschitzWith.of_dist_le_mul fun u v ↦ ?_
      rw [Real.coe_toNNReal L hL_pos.le, dist_eq_norm, Real.dist_eq]
      exact (hbilip u v).2
    have hμ_fin : (μH[1] : Measure ℂ) (γ '' t) < ⊤ := by
      calc (μH[1] : Measure ℂ) (γ '' t)
          ≤ ((Real.toNNReal L : ℝ≥0∞) ^ (1 : ℝ)) * (μH[1] : Measure ℝ) t :=
            hγ_lip.hausdorffMeasure_image_le zero_le_one t
        _ = ENNReal.ofReal L * volume t := by
            rw [ENNReal.rpow_one, hausdorffMeasure_real, ← ENNReal.ofReal_coe_nnreal,
              Real.coe_toNNReal L hL_pos.le]
        _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top ht_fin
    have hI_fin : ∫⁻ u in t, ‖deriv (ρ : ℂ → ℂ) (u : ℂ)‖ₑ ∂volume < ⊤ := by
      calc ∫⁻ u in t, ‖deriv (ρ : ℂ → ℂ) (u : ℂ)‖ₑ ∂volume
          ≤ ∫⁻ _ in t, ENNReal.ofReal L ∂volume :=
            setLIntegral_mono' ht fun u _ ↦ by
              rw [← ofReal_norm]; exact ENNReal.ofReal_le_ofReal (hd_bds u).2
        _ = ENNReal.ofReal L * volume t := setLIntegral_const _ _
        _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top ht_fin
    -- For every `0 < ε < L⁻¹ / 4`, build the countable closed Federer cover.
    have heps : ∀ ε : ℝ, 0 < ε → ε < L⁻¹ / 4 →
        (μH[1] : Measure ℂ) (γ '' t) ≤
          (∫⁻ u in t, ‖deriv (ρ : ℂ → ℂ) (u : ℂ)‖ₑ ∂volume) + ENNReal.ofReal (2 * ε) * volume t ∧
        ∫⁻ u in t, ‖deriv (ρ : ℂ → ℂ) (u : ℂ)‖ₑ ∂volume ≤
          (μH[1] : Measure ℂ) (γ '' t) + ENNReal.ofReal (2 * ε) * volume t := by
      intro ε hε hε_lt
      let cVal : ℚ × ℚ → ℂ := fun pq ↦ (pq.1 : ℂ) + (pq.2 : ℂ) * I
      let Aset : (ℚ × ℚ) × ℕ × ℤ → Set ℝ := fun idx ↦
        let c := cVal idx.1
        let N := idx.2.1
        let k := idx.2.2
        Icc ((k : ℝ) / (2 * ((N : ℝ) + 1))) (((k : ℝ) + 1) / (2 * ((N : ℝ) + 1))) ∩
          {u : ℝ | ∀ v : ℝ, |v - u| < ((N : ℝ) + 1)⁻¹ →
            ‖γ v - γ u - ((v - u : ℝ) : ℂ) * c‖ ≤ ε * |v - u|}
      have hA_closed : ∀ idx, IsClosed (Aset idx) := fun idx ↦ by
        refine isClosed_Icc.inter ?_
        have heq : {u : ℝ | ∀ v : ℝ, |v - u| < ((idx.2.1 : ℝ) + 1)⁻¹ →
            ‖γ v - γ u - ((v - u : ℝ) : ℂ) * cVal idx.1‖ ≤ ε * |v - u|} =
            ⋂ v : ℝ, ({u : ℝ | ((idx.2.1 : ℝ) + 1)⁻¹ ≤ |v - u|} ∪
              {u : ℝ | ‖γ v - γ u - ((v - u : ℝ) : ℂ) * cVal idx.1‖ ≤ ε * |v - u|}) := by
          ext u
          simp only [mem_ofPred_eq, mem_iInter, mem_union]
          constructor
          · intro h v
            by_cases hv : |v - u| < ((idx.2.1 : ℝ) + 1)⁻¹
            · exact Or.inr (h v hv)
            · exact Or.inl (not_lt.mp hv)
          · intro h v hv
            rcases h v with hge | hle
            · linarith
            · exact hle
        rw [heq]
        refine isClosed_iInter fun v ↦ (isClosed_le continuous_const
          (continuous_const.sub continuous_id).abs).union (isClosed_le ?_ ?_)
        · exact ((continuous_const.sub hγ_cont).sub
            ((Complex.continuous_ofReal.comp (continuous_const.sub continuous_id)).mul
              continuous_const)).norm
        · exact continuous_const.mul (continuous_const.sub continuous_id).abs
      have hA_cover : ⋃ idx, Aset idx = univ := by
        ext u; simp only [mem_iUnion, mem_univ, iff_true]
        obtain ⟨p, q, hdist⟩ := exists_gaussian_rat_dist_lt (deriv (ρ : ℂ → ℂ) (u : ℂ))
          (half_pos hε)
        have hda : HasDerivAt γ (deriv (ρ : ℂ → ℂ) (u : ℂ)) u :=
          (hdiff u).hasDerivAt.comp_ofReal
        have htend := hasDerivAt_iff_tendsto.mp hda
        have hsmall := Metric.tendsto_nhds.mp htend (ε / 2) (half_pos hε)
        rw [Metric.eventually_nhds_iff] at hsmall
        obtain ⟨δ, hδ_pos, hδ⟩ := hsmall
        obtain ⟨N, hN⟩ := exists_nat_one_div_lt hδ_pos
        rw [one_div] at hN
        let k : ℤ := ⌊2 * ((N : ℝ) + 1) * u⌋
        refine ⟨((p, q), N, k), ⟨?_, ?_⟩, ?_⟩
        · have hpos : (0 : ℝ) < 2 * ((N : ℝ) + 1) := by positivity
          rw [div_le_iff₀ hpos]
          calc ((k : ℝ)) ≤ 2 * ((N : ℝ) + 1) * u := Int.floor_le (2 * ((N : ℝ) + 1) * u)
            _ = u * (2 * ((N : ℝ) + 1)) := by ring
        · have hpos : (0 : ℝ) < 2 * ((N : ℝ) + 1) := by positivity
          rw [le_div_iff₀ hpos]
          have := (Int.lt_floor_add_one (2 * ((N : ℝ) + 1) * u)).le
          linarith
        · intro v hv
          by_cases hvu : v = u
          · subst hvu; simp
          · have hdist_vu : dist v u < δ := by
              rw [Real.dist_eq]; exact hv.trans hN
            have h1' : ‖v - u‖⁻¹ * ‖γ v - γ u - (v - u) • deriv (ρ : ℂ → ℂ) (u : ℂ)‖ <
                ε / 2 := by
              have := hδ hdist_vu
              rwa [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at this
            have hvu_pos : 0 < |v - u| := abs_pos.mpr (sub_ne_zero.mpr hvu)
            have h2 : ‖γ v - γ u - ((v - u : ℝ) : ℂ) * deriv (ρ : ℂ → ℂ) (u : ℂ)‖ ≤
                (ε / 2) * |v - u| := by
              rw [Real.norm_eq_abs, Complex.real_smul] at h1'
              have := (inv_mul_le_iff₀ hvu_pos).mp h1'.le
              linarith
            have htri : γ v - γ u - ((v - u : ℝ) : ℂ) * cVal (p, q) =
                (γ v - γ u - ((v - u : ℝ) : ℂ) * deriv (ρ : ℂ → ℂ) (u : ℂ)) +
                  ((v - u : ℝ) : ℂ) * (deriv (ρ : ℂ → ℂ) (u : ℂ) - cVal (p, q)) := by ring
            rw [htri]
            calc ‖(γ v - γ u - ((v - u : ℝ) : ℂ) * deriv (ρ : ℂ → ℂ) (u : ℂ)) +
                    ((v - u : ℝ) : ℂ) * (deriv (ρ : ℂ → ℂ) (u : ℂ) - cVal (p, q))‖
                ≤ ‖γ v - γ u - ((v - u : ℝ) : ℂ) * deriv (ρ : ℂ → ℂ) (u : ℂ)‖ +
                    ‖((v - u : ℝ) : ℂ) * (deriv (ρ : ℂ → ℂ) (u : ℂ) - cVal (p, q))‖ :=
                  norm_add_le _ _
              _ ≤ (ε / 2) * |v - u| + |v - u| * (ε / 2) := by
                  gcongr
                  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
                  exact mul_le_mul_of_nonneg_left hdist.le (abs_nonneg _)
              _ = ε * |v - u| := by ring
      -- On every `u ∈ Aset idx`, `‖deriv ρ (u : ℂ) - cVal idx.1‖ ≤ ε`.
      have hA_deriv : ∀ idx u, u ∈ Aset idx →
          ‖deriv (ρ : ℂ → ℂ) (u : ℂ) - cVal idx.1‖ ≤ ε := by
        intro idx u hu
        have hda : HasDerivAt γ (deriv (ρ : ℂ → ℂ) (u : ℂ)) u :=
          (hdiff u).hasDerivAt.comp_ofReal
        let hn : ℕ → ℝ := fun m ↦ (((idx.2.1 : ℝ) + 1) * ((m : ℝ) + 2))⁻¹
        have hslope : Tendsto (fun m : ℕ ↦
            ‖(γ (u + hn m) - γ u) / ((hn m : ℝ) : ℂ) - cVal idx.1‖)
            atTop (𝓝 ‖deriv (ρ : ℂ → ℂ) (u : ℂ) - cVal idx.1‖) := by
          have h0 : Tendsto hn atTop (𝓝 0) := by
            have hmul : Tendsto (fun m : ℕ ↦ ((idx.2.1 : ℝ) + 1) * ((m : ℝ) + 2)) atTop atTop :=
              Tendsto.const_mul_atTop (by positivity)
                (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
            exact tendsto_inv_atTop_zero.comp hmul
          have hstep : Tendsto (fun m : ℕ ↦ u + hn m) atTop (𝓝[≠] u) := by
            refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
            · simpa using (tendsto_const_nhds (x := u)).add h0
            · exact Eventually.of_forall fun m ↦ by
                simp only [mem_compl_iff, mem_singleton_iff, add_eq_left, hn, inv_eq_zero,
                  mul_eq_zero, not_or]
                exact ⟨by positivity, by positivity⟩
          have hlim := (hasDerivAt_iff_tendsto_slope.mp hda).comp hstep
          refine (hlim.sub_const (cVal idx.1)).norm.congr fun m ↦ ?_
          simp only [Function.comp_apply, slope_def_module, add_sub_cancel_left,
            Complex.real_smul, div_eq_mul_inv, mul_comm, Complex.ofReal_inv]
        refine le_of_tendsto' hslope fun m ↦ ?_
        have hpos : 0 < hn m := by simp only [hn]; positivity
        have hlt : |u + hn m - u| < ((idx.2.1 : ℝ) + 1)⁻¹ := by
          rw [add_sub_cancel_left, abs_of_pos hpos]
          simp only [hn]
          rw [inv_lt_inv₀ (by positivity) (by positivity)]
          have : (1 : ℝ) < (m : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) m]
          nlinarith [show (0 : ℝ) < (idx.2.1 : ℝ) + 1 by positivity]
        have hbound := hu.2 (u + hn m) hlt
        rw [add_sub_cancel_left, abs_of_pos hpos] at hbound
        have hne : ((hn m : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hpos.ne'
        have heq : (γ (u + hn m) - γ u) / ((hn m : ℝ) : ℂ) - cVal idx.1 =
            (γ (u + hn m) - γ u - ((hn m : ℝ) : ℂ) * cVal idx.1) / ((hn m : ℝ) : ℂ) := by
          field_simp [hne]
        rw [heq, norm_div, Complex.norm_real, Real.norm_of_nonneg hpos.le]
        exact (div_le_iff₀ hpos).mpr (by simpa [add_sub_cancel_left] using hbound)
      obtain ⟨e, he⟩ := exists_surjective_nat ((ℚ × ℚ) × ℕ × ℤ)
      let D : ℕ → Set ℝ := disjointed (fun i ↦ Aset (e i))
      have hD_meas : ∀ i, MeasurableSet (D i) :=
        MeasurableSet.disjointed fun i ↦ (hA_closed (e i)).measurableSet
      have hD_disj : Pairwise (Function.onFun Disjoint D) := disjoint_disjointed _
      have hD_union : ⋃ i, D i = univ := by
        rw [iUnion_disjointed, ← hA_cover]
        exact he.iUnion_comp Aset
      let B : ℕ → Set ℝ := fun i ↦ t ∩ D i
      have hB_meas : ∀ i, MeasurableSet (B i) := fun i ↦ ht.inter (hD_meas i)
      have hB_disj : Pairwise (Function.onFun Disjoint B) := fun i j hij ↦
        (hD_disj hij).mono inter_subset_right inter_subset_right
      have hB_union : ⋃ i, B i = t := by
        rw [← inter_iUnion, hD_union, inter_univ]
      have hB_sub : ∀ i, B i ⊆ Aset (e i) := fun i ↦
        inter_subset_right.trans (disjointed_subset _ i)
      have hstep : ∀ i : ℕ,
          (μH[1] : Measure ℂ) (γ '' B i) ≤
            (∫⁻ u in B i, ‖deriv (ρ : ℂ → ℂ) (u : ℂ)‖ₑ ∂volume) +
              ENNReal.ofReal (2 * ε) * volume (B i) ∧
          ∫⁻ u in B i, ‖deriv (ρ : ℂ → ℂ) (u : ℂ)‖ₑ ∂volume ≤
            (μH[1] : Measure ℂ) (γ '' B i) + ENNReal.ofReal (2 * ε) * volume (B i) := by
        intro i
        by_cases hemp : (B i).Nonempty
        · obtain ⟨u₀, hu₀⟩ := hemp
          set idx := e i
          set c : ℂ := cVal idx.1
          have hpair : ∀ u ∈ B i, ∀ v ∈ B i,
              ‖γ u - γ v - ((u - v : ℝ) : ℂ) * c‖ ≤ ε * |u - v| := by
            intro u hu v hv
            have huA := hB_sub i hu
            have hvA := hB_sub i hv
            have hdiam : |u - v| < ((idx.2.1 : ℝ) + 1)⁻¹ := by
              have hN : (0 : ℝ) < (idx.2.1 : ℝ) + 1 := by positivity
              have h1 : |u - v| ≤ (2 * ((idx.2.1 : ℝ) + 1))⁻¹ := by
                rw [abs_le]
                have := huA.1.1; have := huA.1.2; have := hvA.1.1; have := hvA.1.2
                constructor <;> linarith [show (((idx.2.2 : ℝ) + 1) / (2 * ((idx.2.1 : ℝ) + 1))) -
                  ((idx.2.2 : ℝ) / (2 * ((idx.2.1 : ℝ) + 1))) = (2 * ((idx.2.1 : ℝ) + 1))⁻¹ by
                    field_simp [hN.ne']; ring]
              refine h1.trans_lt ?_
              rw [inv_lt_inv₀ (by positivity) hN]
              linarith
            exact hvA.2 u hdiam
          -- Upper bound: `γ` is `(‖c‖ + ε)`-Lipschitz on `B i`.
          have hlip_up : LipschitzOnWith (Real.toNNReal (‖c‖ + ε)) γ (B i) := by
            intro u hu v hv
            rw [edist_dist, edist_dist, ← ENNReal.ofReal_coe_nnreal,
              Real.coe_toNNReal _ (by positivity), ← ENNReal.ofReal_mul (by positivity)]
            refine ENNReal.ofReal_le_ofReal ?_
            rw [dist_eq_norm, Real.dist_eq]
            have h0 := hpair u hu v hv
            have htri : γ u - γ v = (γ u - γ v - ((u - v : ℝ) : ℂ) * c) +
                ((u - v : ℝ) : ℂ) * c := by ring
            rw [htri]
            calc ‖(γ u - γ v - ((u - v : ℝ) : ℂ) * c) + ((u - v : ℝ) : ℂ) * c‖
                ≤ ‖γ u - γ v - ((u - v : ℝ) : ℂ) * c‖ + ‖((u - v : ℝ) : ℂ) * c‖ :=
                  norm_add_le _ _
              _ ≤ ε * |u - v| + |u - v| * ‖c‖ := by
                  gcongr
                  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
              _ = (‖c‖ + ε) * |u - v| := by ring
          have hup1 : (μH[1] : Measure ℂ) (γ '' B i) ≤
              ENNReal.ofReal (‖c‖ + ε) * volume (B i) := by
            have := hlip_up.hausdorffMeasure_image_le zero_le_one
            rwa [ENNReal.rpow_one, hausdorffMeasure_real, ← ENNReal.ofReal_coe_nnreal,
              Real.coe_toNNReal _ (by positivity)] at this
          have hup : (μH[1] : Measure ℂ) (γ '' B i) ≤
              (∫⁻ u in B i, ‖deriv (ρ : ℂ → ℂ) (u : ℂ)‖ₑ ∂volume) +
                ENNReal.ofReal (2 * ε) * volume (B i) := by
            calc (μH[1] : Measure ℂ) (γ '' B i)
                ≤ ENNReal.ofReal (‖c‖ + ε) * volume (B i) := hup1
              _ = ∫⁻ _ in B i, ENNReal.ofReal (‖c‖ + ε) ∂volume := (setLIntegral_const _ _).symm
              _ ≤ ∫⁻ u in B i, (‖deriv (ρ : ℂ → ℂ) (u : ℂ)‖ₑ + ENNReal.ofReal (2 * ε)) ∂volume := by
                  refine setLIntegral_mono' (hB_meas i) fun u hu ↦ ?_
                  have hdu := hA_deriv idx u (hB_sub i hu)
                  have hle_c : ‖c‖ ≤ ‖deriv (ρ : ℂ → ℂ) (u : ℂ)‖ + ε := by
                    have hrev : ‖c‖ - ‖deriv (ρ : ℂ → ℂ) (u : ℂ)‖ ≤
                        ‖deriv (ρ : ℂ → ℂ) (u : ℂ) - c‖ := by
                      simpa [norm_sub_rev] using
                        norm_sub_norm_le c (deriv (ρ : ℂ → ℂ) (u : ℂ))
                    linarith
                  rw [← ofReal_norm, ← ENNReal.ofReal_add (norm_nonneg _) (by positivity)]
                  exact ENNReal.ofReal_le_ofReal (by linarith)
              _ = (∫⁻ u in B i, ‖deriv (ρ : ℂ → ℂ) (u : ℂ)‖ₑ ∂volume) +
                    ENNReal.ofReal (2 * ε) * volume (B i) := by
                  rw [lintegral_add_right _ measurable_const, setLIntegral_const]
          -- Lower bound: `‖c‖ - ε > 0`, so `w ↦ (ρ.symm w).re` is Lipschitz on `γ '' B i`.
          have hc_pos : 0 < ‖c‖ - ε := by
            have h0 := hA_deriv idx u₀ (hB_sub i hu₀)
            have h1 := (hd_bds u₀).1
            have h2 : ‖deriv (ρ : ℂ → ℂ) (u₀ : ℂ)‖ - ‖c‖ ≤ ‖deriv (ρ : ℂ → ℂ) (u₀ : ℂ) - c‖ :=
              norm_sub_norm_le _ _
            linarith
          let invMap : ℂ → ℝ := fun w ↦ (ρ.symm w).re
          have hinv_img : invMap '' (γ '' B i) = B i := by
            ext u
            simp only [mem_image, invMap, γ]
            constructor
            · rintro ⟨_, ⟨v, hv, rfl⟩, rfl⟩
              simpa using hv
            · intro hu
              exact ⟨ρ (u : ℂ), ⟨u, hu, rfl⟩, by simp⟩
          have hlip_inv : LipschitzOnWith (Real.toNNReal (‖c‖ - ε)⁻¹) invMap (γ '' B i) := by
            rintro _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩
            rw [edist_dist, edist_dist, ← ENNReal.ofReal_coe_nnreal,
              Real.coe_toNNReal _ (by positivity), ← ENNReal.ofReal_mul (by positivity)]
            refine ENNReal.ofReal_le_ofReal ?_
            have hiu : invMap (γ u) = u := by simp [invMap, γ]
            have hiv : invMap (γ v) = v := by simp [invMap, γ]
            rw [hiu, hiv, Real.dist_eq, dist_eq_norm]
            have h0 := hpair u hu v hv
            have hlow_pair : (‖c‖ - ε) * |u - v| ≤ ‖γ u - γ v‖ := by
              have hrev : ‖((u - v : ℝ) : ℂ) * c‖ - ‖γ u - γ v‖ ≤
                  ‖γ u - γ v - ((u - v : ℝ) : ℂ) * c‖ := by
                rw [norm_sub_rev (γ u - γ v) (((u - v : ℝ) : ℂ) * c)]
                exact norm_sub_norm_le (((u - v : ℝ) : ℂ) * c) (γ u - γ v)
              rw [norm_mul, Complex.norm_real, Real.norm_eq_abs] at hrev
              linarith
            rw [← div_eq_inv_mul, le_div_iff₀ hc_pos]
            linarith
          have hlow1 : ENNReal.ofReal (‖c‖ - ε) * volume (B i) ≤
              (μH[1] : Measure ℂ) (γ '' B i) := by
            have h1 := hlip_inv.hausdorffMeasure_image_le zero_le_one
            rw [hinv_img, ENNReal.rpow_one, hausdorffMeasure_real, ← ENNReal.ofReal_coe_nnreal,
              Real.coe_toNNReal _ (by positivity)] at h1
            calc ENNReal.ofReal (‖c‖ - ε) * volume (B i)
                ≤ ENNReal.ofReal (‖c‖ - ε) *
                    (ENNReal.ofReal (‖c‖ - ε)⁻¹ * (μH[1] : Measure ℂ) (γ '' B i)) := by
                  gcongr
              _ = (ENNReal.ofReal (‖c‖ - ε) * ENNReal.ofReal (‖c‖ - ε)⁻¹) *
                    (μH[1] : Measure ℂ) (γ '' B i) := by rw [mul_assoc]
              _ = (μH[1] : Measure ℂ) (γ '' B i) := by
                  rw [← ENNReal.ofReal_mul hc_pos.le, mul_inv_cancel₀ hc_pos.ne',
                    ENNReal.ofReal_one, one_mul]
          have hlow : ∫⁻ u in B i, ‖deriv (ρ : ℂ → ℂ) (u : ℂ)‖ₑ ∂volume ≤
              (μH[1] : Measure ℂ) (γ '' B i) + ENNReal.ofReal (2 * ε) * volume (B i) := by
            calc ∫⁻ u in B i, ‖deriv (ρ : ℂ → ℂ) (u : ℂ)‖ₑ ∂volume
                ≤ ∫⁻ _ in B i, (ENNReal.ofReal (‖c‖ - ε) + ENNReal.ofReal (2 * ε)) ∂volume := by
                  refine setLIntegral_mono' (hB_meas i) fun u hu ↦ ?_
                  have hdu := hA_deriv idx u (hB_sub i hu)
                  have hle_d : ‖deriv (ρ : ℂ → ℂ) (u : ℂ)‖ ≤ ‖c‖ + ε := by
                    have := norm_sub_norm_le (deriv (ρ : ℂ → ℂ) (u : ℂ)) c
                    linarith
                  rw [← ofReal_norm, ← ENNReal.ofReal_add hc_pos.le (by positivity)]
                  exact ENNReal.ofReal_le_ofReal (by linarith)
              _ = (ENNReal.ofReal (‖c‖ - ε) + ENNReal.ofReal (2 * ε)) * volume (B i) :=
                  setLIntegral_const _ _
              _ = ENNReal.ofReal (‖c‖ - ε) * volume (B i) +
                    ENNReal.ofReal (2 * ε) * volume (B i) := add_mul _ _ _
              _ ≤ (μH[1] : Measure ℂ) (γ '' B i) + ENNReal.ofReal (2 * ε) * volume (B i) := by
                  gcongr
          exact ⟨hup, hlow⟩
        · rw [not_nonempty_iff_eq_empty] at hemp
          simp [hemp]
      have hγB_meas : ∀ i, MeasurableSet (γ '' B i) := fun i ↦
        hγ_memb.measurableSet_image.mpr (hB_meas i)
      have hγB_disj : Pairwise (Function.onFun Disjoint fun i ↦ γ '' B i) := fun i j hij ↦
        Set.disjoint_left.mpr fun _ ⟨u, hu, hequ⟩ ⟨v, hv, heqv⟩ ↦
          Set.disjoint_left.mp (hB_disj hij) hu
            (hγ_emb.injective (heqv.trans hequ.symm) ▸ hv)
      have hμ_tsum : (μH[1] : Measure ℂ) (γ '' t) = ∑' i, (μH[1] : Measure ℂ) (γ '' B i) := by
        rw [← hB_union, image_iUnion, measure_iUnion hγB_disj hγB_meas]
      have hI_tsum : ∫⁻ u in t, ‖deriv (ρ : ℂ → ℂ) (u : ℂ)‖ₑ ∂volume =
          ∑' i, ∫⁻ u in B i, ‖deriv (ρ : ℂ → ℂ) (u : ℂ)‖ₑ ∂volume := by
        rw [← hB_union, lintegral_iUnion hB_meas hB_disj]
      have hV_tsum : volume t = ∑' i, volume (B i) := by
        rw [← hB_union, measure_iUnion hB_disj hB_meas]
      constructor
      · calc (μH[1] : Measure ℂ) (γ '' t)
            = ∑' i, (μH[1] : Measure ℂ) (γ '' B i) := hμ_tsum
          _ ≤ ∑' i, ((∫⁻ u in B i, ‖deriv (ρ : ℂ → ℂ) (u : ℂ)‖ₑ ∂volume) +
                ENNReal.ofReal (2 * ε) * volume (B i)) := tsum_le_tsum fun i ↦ (hstep i).1
          _ = (∑' i, ∫⁻ u in B i, ‖deriv (ρ : ℂ → ℂ) (u : ℂ)‖ₑ ∂volume) +
                ∑' i, ENNReal.ofReal (2 * ε) * volume (B i) := tsum_add
          _ = (∫⁻ u in t, ‖deriv (ρ : ℂ → ℂ) (u : ℂ)‖ₑ ∂volume) +
                ENNReal.ofReal (2 * ε) * volume t := by
              rw [← hI_tsum, ENNReal.tsum_mul_left, ← hV_tsum]
      · calc ∫⁻ u in t, ‖deriv (ρ : ℂ → ℂ) (u : ℂ)‖ₑ ∂volume
            = ∑' i, ∫⁻ u in B i, ‖deriv (ρ : ℂ → ℂ) (u : ℂ)‖ₑ ∂volume := hI_tsum
          _ ≤ ∑' i, ((μH[1] : Measure ℂ) (γ '' B i) +
                ENNReal.ofReal (2 * ε) * volume (B i)) := tsum_le_tsum fun i ↦ (hstep i).2
          _ = (∑' i, (μH[1] : Measure ℂ) (γ '' B i)) +
                ∑' i, ENNReal.ofReal (2 * ε) * volume (B i) := tsum_add
          _ = (μH[1] : Measure ℂ) (γ '' t) + ENNReal.ofReal (2 * ε) * volume t := by
              rw [← hμ_tsum, ENNReal.tsum_mul_left, ← hV_tsum]
    -- Send `ε → 0⁺` via real `toReal` comparison.
    have htoReal_le : ∀ (a b : ℝ≥0∞), a < ⊤ → b < ⊤ →
        (∀ ε : ℝ, 0 < ε → ε < L⁻¹ / 4 → a ≤ b + ENNReal.ofReal (2 * ε) * volume t) →
        a ≤ b := by
      intro a b ha hb hle
      rw [← ENNReal.toReal_le_toReal ha.ne hb.ne]
      refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
      let V := (volume t).toReal
      have hV_nn : 0 ≤ V := ENNReal.toReal_nonneg
      let ε : ℝ := min (L⁻¹ / 8) (δ / (2 * (V + 1)))
      have hε_pos : 0 < ε := lt_min (by positivity) (by positivity)
      have hε_lt : ε < L⁻¹ / 4 := (min_le_left _ _).trans_lt (by
        have : 0 < L⁻¹ := inv_pos.mpr hL_pos; linarith)
      have h1 := hle ε hε_pos hε_lt
      have h2 := ENNReal.toReal_mono
        (ENNReal.add_ne_top.mpr ⟨hb.ne, ENNReal.mul_ne_top ENNReal.ofReal_ne_top ht_fin.ne⟩) h1
      rw [ENNReal.toReal_add hb.ne (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ht_fin.ne),
        ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)] at h2
      have h3 : 2 * ε * V ≤ δ := by
        have hε_le : ε ≤ δ / (2 * (V + 1)) := min_le_right _ _
        calc 2 * ε * V ≤ 2 * (δ / (2 * (V + 1))) * V := by gcongr
          _ = δ * (V / (V + 1)) := by field_simp [(by linarith : V + 1 ≠ 0)]
          _ ≤ δ * 1 := by
              gcongr; rw [div_le_one (by linarith)]; linarith
          _ = δ := mul_one δ
      linarith
    exact le_antisymm
      (htoReal_le _ _ hμ_fin hI_fin fun ε hε hε_lt ↦ (heps ε hε hε_lt).1)
      (htoReal_le _ _ hI_fin hμ_fin fun ε hε hε_lt ↦ (heps ε hε hε_lt).2)
  -- Exhaust arbitrary measurable `s : Set ℝ` by `s ∩ Icc (-n) n`.
  let sn : ℕ → Set ℝ := fun n ↦ s ∩ Icc (-(n : ℝ)) (n : ℝ)
  have hsn_mono : Monotone sn := fun m n hmn ↦ inter_subset_inter_right s <|
    Icc_subset_Icc (by simp [hmn]) (by simp [hmn])
  have hsn_meas : ∀ n, MeasurableSet (sn n) := fun n ↦ hs.inter measurableSet_Icc
  have hsn_fin : ∀ n, volume (sn n) < ⊤ := fun n ↦
    (measure_mono inter_subset_right).trans_lt measure_Icc_lt_top
  have hsn_union : ⋃ n, sn n = s := by
    ext u; simp only [mem_iUnion, sn, mem_inter_iff, mem_Icc]
    constructor
    · rintro ⟨_, hu, _⟩; exact hu
    · intro hu
      obtain ⟨n, hn⟩ := exists_nat_ge |u|
      exact ⟨n, hu, abs_le.mp hn⟩
  have hγsn_mono : Monotone (fun n ↦ γ '' sn n) := fun m n hmn ↦ image_mono (hsn_mono hmn)
  have hL_lim : (μH[1] : Measure ℂ) (γ '' s) = ⨆ n, (μH[1] : Measure ℂ) (γ '' sn n) := by
    rw [← hsn_union, image_iUnion, hγsn_mono.measure_iUnion]
  have hR_lim : ∫⁻ u in s, ‖deriv (ρ : ℂ → ℂ) (u : ℂ)‖ₑ ∂volume =
      ⨆ n, ∫⁻ u in sn n, ‖deriv (ρ : ℂ → ℂ) (u : ℂ)‖ₑ ∂volume := by
    rw [← hsn_union]
    have hlim : Tendsto (fun n ↦ ∫⁻ u in sn n, ‖deriv (ρ : ℂ → ℂ) (u : ℂ)‖ₑ ∂volume) atTop
        (𝓝 (∫⁻ u in ⋃ n, sn n, ‖deriv (ρ : ℂ → ℂ) (u : ℂ)‖ₑ ∂volume)) := by
      simpa only [← lintegral_indicator (hsn_meas _),
        ← lintegral_indicator (MeasurableSet.iUnion hsn_meas)] using
        lintegral_tendsto_of_tendsto_of_monotone
          (fun n ↦ (hd_meas.indicator (hsn_meas n)).aemeasurable)
          (Eventually.of_forall fun u m n hmn ↦ by
            dsimp only
            by_cases hm : u ∈ sn m
            · rw [indicator_of_mem hm, indicator_of_mem (hsn_mono hmn hm)]
            · rw [indicator_of_notMem hm]; exact bot_le)
          (Eventually.of_forall fun u ↦ by
            by_cases hu : u ∈ ⋃ n, sn n
            · obtain ⟨n₀, hn₀⟩ := mem_iUnion.mp hu
              refine tendsto_const_nhds.congr' ?_
              filter_upwards [Filter.Ici_mem_atTop n₀] with n hn
              rw [indicator_of_mem (hsn_mono hn hn₀), indicator_of_mem hu]
            · refine tendsto_const_nhds.congr' ?_
              filter_upwards with n
              have hnot : u ∉ sn n := fun h ↦ hu (mem_iUnion.mpr ⟨n, h⟩)
              rw [indicator_of_notMem hnot, indicator_of_notMem hu])
    exact tendsto_nhds_unique hlim (tendsto_atTop_iSup fun m n hmn ↦
      lintegral_mono_set (hsn_mono hmn))
  rw [hL_lim, hR_lim]
  exact iSup_congr fun n ↦ hfin_eq (hsn_meas n) (hsn_fin n)

/-- Pushforward measure characterization of `curveArcLengthMeasure E`: for `E ⊆ ρ(ℝ)` compact
and `S := {t : ℝ | ρ (t : ℂ) ∈ E}`, `curveArcLengthMeasure E` equals the pushforward by
`t ↦ ρ (t : ℂ)` of `(volume.restrict S).withDensity (fun t ↦ ‖deriv ρ (t : ℂ)‖ₑ)`. -/
theorem curveArcLengthMeasure_eq_map_withDensity {L : ℝ} {ρ : ℂ ≃ₜ ℂ} (hL : 1 ≤ L)
    (hbilip : ∀ s t : ℝ, L⁻¹ * |s - t| ≤ ‖ρ s - ρ t‖ ∧ ‖ρ s - ρ t‖ ≤ L * |s - t|)
    (hdiff : ∀ t : ℝ, DifferentiableAt ℂ (ρ : ℂ → ℂ) (t : ℂ))
    {E : Set ℂ} (hE_comp : IsCompact E) (hE_sub : E ⊆ ρ '' (Complex.ofReal '' Set.univ)) :
    curveArcLengthMeasure E =
      Measure.map (fun t : ℝ ↦ ρ (t : ℂ))
        ((volume.restrict {t : ℝ | ρ (t : ℂ) ∈ E}).withDensity
          (fun t : ℝ ↦ ‖deriv (ρ : ℂ → ℂ) (t : ℂ)‖ₑ)) := by
  let γ : ℝ → ℂ := fun t ↦ ρ (t : ℂ)
  let S : Set ℝ := {t : ℝ | ρ (t : ℂ) ∈ E}
  have hγ_cont : Continuous γ := ρ.continuous.comp Complex.continuous_ofReal
  have hS_meas : MeasurableSet S := hE_comp.isClosed.preimage hγ_cont |>.measurableSet
  ext A hA
  rw [curveArcLengthMeasure_def, Measure.restrict_apply hA,
    Measure.map_apply hγ_cont.measurable hA,
    withDensity_apply _ (hγ_cont.measurable hA),
    Measure.restrict_restrict (hγ_cont.measurable hA)]
  have heq : A ∩ E = γ '' (γ ⁻¹' A ∩ S) := by
    ext w
    simp only [mem_inter_iff, mem_image, mem_preimage, S, mem_ofPred_eq, γ]
    constructor
    · rintro ⟨hwA, hwE⟩
      obtain ⟨z, ⟨t, _, rfl⟩, rfl⟩ := hE_sub hwE
      exact ⟨t, ⟨hwA, hwE⟩, rfl⟩
    · rintro ⟨t, ⟨htA, htE⟩, rfl⟩
      exact ⟨htA, htE⟩
  rw [heq]
  exact hausdorffMeasure_image_ofReal_eq hL hbilip hdiff ((hγ_cont.measurable hA).inter hS_meas)

/-- Unit-tangent pushforward of a jump density from `ρ ⁻¹' E` to `E`: given `ψ` with
`HasBoundedCauchyDecomposition (ρ ⁻¹' E) g ψ c`, defining
`φ w := ψ (ρ.symm w) * (deriv ρ ((ρ.symm w).re : ℂ) / ‖deriv ρ ((ρ.symm w).re : ℂ)‖)` yields:
1. `MemLp φ ⊤ (curveArcLengthMeasure E)`;
2. `φ (ρ z) * (‖deriv ρ z‖ / deriv ρ z) = ψ z` for every `z ∈ ρ ⁻¹' E`;
3. `HasBoundedCauchyDecomposition (ρ ⁻¹' E) g
     (fun z ↦ φ (ρ z) * (‖deriv ρ z‖ / deriv ρ z)) c`. -/
theorem memLp_pushforward_unitTangent {L : ℝ} {ρ : ℂ ≃ₜ ℂ} (hL : 1 ≤ L)
    (hbilip : ∀ s t : ℝ, L⁻¹ * |s - t| ≤ ‖ρ s - ρ t‖ ∧ ‖ρ s - ρ t‖ ≤ L * |s - t|)
    (hdiff : ∀ t : ℝ, DifferentiableAt ℂ (ρ : ℂ → ℂ) (t : ℂ) ∧ deriv (ρ : ℂ → ℂ) (t : ℂ) ≠ 0)
    {E : Set ℂ} (hE_comp : IsCompact E) (hE_sub : E ⊆ ρ '' (Complex.ofReal '' Set.univ))
    {g ψ : ℂ → ℂ} {c : ℂ} (hdec : HasBoundedCauchyDecomposition (ρ ⁻¹' E) g ψ c) :
    let φ : ℂ → ℂ := fun w ↦
      ψ (ρ.symm w) *
        (deriv (ρ : ℂ → ℂ) ((ρ.symm w).re : ℂ) / (‖deriv (ρ : ℂ → ℂ) ((ρ.symm w).re : ℂ)‖ : ℂ))
    MemLp φ ⊤ (curveArcLengthMeasure E) ∧
    (∀ z ∈ ρ ⁻¹' E,
      φ (ρ z) * ((‖deriv (ρ : ℂ → ℂ) z‖ : ℂ) / deriv (ρ : ℂ → ℂ) z) = ψ z) ∧
    HasBoundedCauchyDecomposition (ρ ⁻¹' E) g
      (fun z : ℂ ↦ φ (ρ z) * ((‖deriv (ρ : ℂ → ℂ) z‖ : ℂ) / deriv (ρ : ℂ → ℂ) z)) c := by
  intro φ
  let γ : ℝ → ℂ := fun t ↦ ρ (t : ℂ)
  let S : Set ℝ := {t : ℝ | ρ (t : ℂ) ∈ E}
  have hγ_cont : Continuous γ := ρ.continuous.comp Complex.continuous_ofReal
  have hS_meas : MeasurableSet S := (hE_comp.isClosed.preimage hγ_cont).measurableSet
  have hpre_eq : ρ ⁻¹' E = Complex.ofReal '' S := by
    ext z
    simp only [mem_preimage, mem_image, S, mem_ofPred_eq]
    constructor
    · intro hz
      obtain ⟨w, ⟨t, _, rfl⟩, hwz⟩ := hE_sub hz
      have hzw : (t : ℂ) = z := ρ.injective hwz
      exact ⟨t, hzw ▸ hz, hzw⟩
    · rintro ⟨t, ht, rfl⟩; exact ht
  have hμ0 : curveArcLengthMeasure (ρ ⁻¹' E) = Measure.map Complex.ofReal (volume.restrict S) := by
    rw [hpre_eq, ← curveArcLengthMeasure_ofReal_image hS_meas]
  have hμ1 : curveArcLengthMeasure E = Measure.map γ
      ((volume.restrict S).withDensity (fun t : ℝ ↦ ‖deriv (ρ : ℂ → ℂ) (t : ℂ)‖ₑ)) :=
    curveArcLengthMeasure_eq_map_withDensity hL hbilip (fun t ↦ (hdiff t).1) hE_comp hE_sub
  -- `ρ.symm` is quasi-measure-preserving from `curveArcLengthMeasure E` to
  -- `curveArcLengthMeasure (ρ ⁻¹' E)`.
  have hqmp : QuasiMeasurePreserving ρ.symm
      (curveArcLengthMeasure E) (curveArcLengthMeasure (ρ ⁻¹' E)) := by
    refine ⟨ρ.symm.continuous.measurable.aemeasurable,
      Measure.AbsolutelyContinuous.mk fun A hA hA0 ↦ ?_⟩
    rw [hμ0, Measure.map_apply Complex.continuous_ofReal.measurable hA] at hA0
    rw [Measure.map_apply ρ.symm.continuous.measurable hA, hμ1,
      Measure.map_apply hγ_cont.measurable (ρ.symm.continuous.measurable hA)]
    have hpreA : γ ⁻¹' (ρ.symm ⁻¹' A) = Complex.ofReal ⁻¹' A := by
      ext t; simp [γ]
    rw [hpreA]
    exact withDensity_absolutelyContinuous (volume.restrict S) _ hA0
  let u : ℂ → ℂ := fun w ↦
    deriv (ρ : ℂ → ℂ) ((ρ.symm w).re : ℂ) / (‖deriv (ρ : ℂ → ℂ) ((ρ.symm w).re : ℂ)‖ : ℂ)
  have hu_norm : ∀ w : ℂ, ‖u w‖ = 1 := fun w ↦ by
    have hne : deriv (ρ : ℂ → ℂ) ((ρ.symm w).re : ℂ) ≠ 0 := (hdiff _).2
    have hn_pos : 0 < ‖deriv (ρ : ℂ → ℂ) ((ρ.symm w).re : ℂ)‖ := norm_pos_iff.mpr hne
    simp only [u, norm_div, Complex.norm_real, Real.norm_of_nonneg hn_pos.le]
    exact div_self hn_pos.ne'
  have hu_meas : Measurable u := by
    have hd : Measurable (fun w : ℂ ↦ deriv (ρ : ℂ → ℂ) ((ρ.symm w).re : ℂ)) :=
      (measurable_deriv_ofReal (fun t ↦ (hdiff t).1)).comp
        (Complex.continuous_re.comp ρ.symm.continuous).measurable
    exact hd.div (Complex.continuous_ofReal.measurable.comp hd.norm)
  have hφ_asm : AEStronglyMeasurable φ (curveArcLengthMeasure E) :=
    (hdec.memLp.aestronglyMeasurable.comp_quasiMeasurePreserving hqmp).mul
      hu_meas.aestronglyMeasurable
  have hφ_ess : eLpNormEssSup φ (curveArcLengthMeasure E) ≤
      eLpNormEssSup ψ (curveArcLengthMeasure (ρ ⁻¹' E)) := by
    refine essSup_le_of_ae_le _ ?_
    filter_upwards [hqmp.ae (ae_le_eLpNormEssSup (f := ψ)
      (μ := curveArcLengthMeasure (ρ ⁻¹' E)))] with w hw
    change ‖ψ (ρ.symm w) * u w‖ₑ ≤ _
    rw [← ofReal_norm, norm_mul, hu_norm w, mul_one, ofReal_norm]
    exact hw
  have hφ_memLp : MemLp φ ⊤ (curveArcLengthMeasure E) := by
    refine memLp_iff.mpr ?_
    rw [eLpNorm_exponent_top hφ_asm]
    have hψ_lt := hdec.memLp.eLpNorm_lt_top
    rw [eLpNorm_exponent_top hdec.memLp.aestronglyMeasurable] at hψ_lt
    exact hφ_ess.trans_lt hψ_lt
  have hpt : ∀ z ∈ ρ ⁻¹' E,
      φ (ρ z) * ((‖deriv (ρ : ℂ → ℂ) z‖ : ℂ) / deriv (ρ : ℂ → ℂ) z) = ψ z := by
    intro z hz
    rw [hpre_eq] at hz
    rcases hz with ⟨t, _, rfl⟩
    have hne : deriv (ρ : ℂ → ℂ) (t : ℂ) ≠ 0 := (hdiff t).2
    have hnc : ((‖deriv (ρ : ℂ → ℂ) (t : ℂ)‖ : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hne)
    simp only [φ, Homeomorph.symm_apply_apply, Complex.ofReal_re]
    field_simp [hne, hnc]
  have hpre_meas : MeasurableSet (ρ ⁻¹' E) :=
    (ρ.isCompact_preimage.mpr hE_comp).isClosed.measurableSet
  have hae_eq : (fun z : ℂ ↦ φ (ρ z) * ((‖deriv (ρ : ℂ → ℂ) z‖ : ℂ) / deriv (ρ : ℂ → ℂ) z)) =ᵐ[
      curveArcLengthMeasure (ρ ⁻¹' E)] ψ := by
    rw [curveArcLengthMeasure_def]
    filter_upwards [ae_restrict_mem hpre_meas] with z hz
    exact hpt z hz
  refine ⟨hφ_memLp, hpt, ⟨hdec.memLp.ae_eq hae_eq.symm, fun z hz ↦ ?_⟩⟩
  rw [hdec.eq_add_offCurveCauchyIntegral hz]
  congr 1
  simp only [offCurveCauchyIntegral_apply]
  congr 1
  refine integral_congr_ae ?_
  filter_upwards [hae_eq] with ζ hζ
  rw [hζ]

/-- Real-line pullback formula for `offCurveCauchyIntegral E φ w₀` via the 1D Hausdorff area
formula. -/
theorem offCurveCauchyIntegral_eq_integral_ofReal {L : ℝ} {ρ : ℂ ≃ₜ ℂ} (hL : 1 ≤ L)
    (hbilip : ∀ s t : ℝ, L⁻¹ * |s - t| ≤ ‖ρ s - ρ t‖ ∧ ‖ρ s - ρ t‖ ≤ L * |s - t|)
    (hdiff : ∀ t : ℝ, DifferentiableAt ℂ (ρ : ℂ → ℂ) (t : ℂ))
    {E : Set ℂ} (hE_comp : IsCompact E) (hE_sub : E ⊆ ρ '' (Complex.ofReal '' Set.univ))
    {φ : ℂ → ℂ} (hφ : MemLp φ ⊤ (curveArcLengthMeasure E)) {w₀ : ℂ} :
    offCurveCauchyIntegral E φ w₀ =
      (2 * Real.pi * I)⁻¹ *
        ∫ t in {t : ℝ | ρ (t : ℂ) ∈ E},
          φ (ρ (t : ℂ)) * ((‖deriv (ρ : ℂ → ℂ) (t : ℂ)‖ : ℝ) : ℂ) / (ρ (t : ℂ) - w₀) ∂volume := by
  let γ : ℝ → ℂ := fun t ↦ ρ (t : ℂ)
  let S : Set ℝ := {t : ℝ | ρ (t : ℂ) ∈ E}
  let d : ℝ → ℝ≥0∞ := fun t ↦ ‖deriv (ρ : ℂ → ℂ) (t : ℂ)‖ₑ
  have hγ_cont : Continuous γ := ρ.continuous.comp Complex.continuous_ofReal
  have hd_meas : Measurable d := (measurable_deriv_ofReal hdiff).eNorm
  have hμ1 : curveArcLengthMeasure E = Measure.map γ ((volume.restrict S).withDensity d) :=
    curveArcLengthMeasure_eq_map_withDensity hL hbilip hdiff hE_comp hE_sub
  have hdiv_asm : AEStronglyMeasurable (fun ζ : ℂ ↦ φ ζ / (ζ - w₀))
      (Measure.map γ ((volume.restrict S).withDensity d)) := by
    rw [← hμ1]
    exact (hφ.aestronglyMeasurable.mul
      (measurable_id.sub measurable_const).inv.aestronglyMeasurable).congr
      (Eventually.of_forall fun _ ↦ (div_eq_mul_inv _ _).symm)
  rw [offCurveCauchyIntegral_apply, hμ1,
    MeasureTheory.integral_map hγ_cont.measurable.aemeasurable hdiv_asm,
    integral_withDensity_eq_integral_toReal_smul hd_meas
      (Eventually.of_forall fun _ ↦ eNorm_lt_top)]
  congr 1
  refine setIntegral_congr_fun ((hE_comp.isClosed.preimage hγ_cont).measurableSet) fun t _ ↦ ?_
  have hd_eq : (d t).toReal = ‖deriv (ρ : ℂ → ℂ) (t : ℂ)‖ := by
    simp only [d, ← ofReal_norm, ENNReal.toReal_ofReal (norm_nonneg _)]
  simp only [Complex.real_smul, hd_eq, γ]
  ring

end HausdorffAreaFormula

section PoissonApproxIdentity

/-- `L¹`-continuity of translation on `ℝ`: if `f : ℝ → ℂ` is integrable, then
`∫ x : ℝ, ‖f (x + u) - f x‖ → 0` as `u → 0`. -/
theorem tendsto_integral_norm_translate_sub {f : ℝ → ℂ} (hf : Integrable f volume) :
    Tendsto (fun u : ℝ ↦ ∫ x : ℝ, ‖f (x + u) - f x‖ ∂volume) (𝓝 0) (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨g, hg_cpt, hg_int_sub, hg_cont, hg_int⟩ :=
    hf.exists_hasCompactSupport_integral_sub_le (show 0 < ε / 4 by positivity)
  obtain ⟨R, hR⟩ := hg_cpt.isBounded.subset_closedBall 0
  have hR_nn : 0 ≤ max R 0 := le_max_right R 0
  set R₁ : ℝ := max R 0 + 1
  have hR₁_pos : 0 < R₁ := by linarith
  have hg_uc : UniformContinuous g := hg_cpt.uniformContinuous_of_continuous hg_cont
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuous_iff.mp hg_uc (ε / (4 * (2 * R₁ + 1)))
    (by positivity)
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (lt_min hδ_pos one_pos)] with u hu
  rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hu
  have hu_lt_δ : |u| < δ := hu.trans_le (min_le_left _ _)
  have hu_lt_1 : |u| < 1 := hu.trans_le (min_le_right _ _)
  have hf_shift : Integrable (fun x : ℝ ↦ f (x + u)) volume := hf.comp_add_right u
  have hg_shift : Integrable (fun x : ℝ ↦ g (x + u)) volume := hg_int.comp_add_right u
  have hshift_eq : ∫ x : ℝ, ‖f (x + u) - g (x + u)‖ = ∫ x : ℝ, ‖f x - g x‖ :=
    MeasureTheory.integral_add_right_eq_self (fun x ↦ ‖f x - g x‖) u
  have hsupp_diff : ∀ x : ℝ, x ∉ Icc (-R₁) R₁ → g (x + u) - g x = 0 := by
    intro x hx
    have hgt : R₁ < |x| := by
      rw [mem_Icc, not_and_or, not_le, not_le] at hx
      rcases hx with h | h
      · rw [abs_of_neg (by linarith)]; linarith
      · rw [abs_of_pos (by linarith)]; linarith
    have hx_not : x ∉ tsupport g := fun h ↦ by
      have hm := Metric.mem_closedBall.mp (hR h)
      rw [Real.dist_eq, sub_zero] at hm
      linarith [le_max_left R 0]
    have hxu_not : x + u ∉ tsupport g := fun h ↦ by
      have hm := Metric.mem_closedBall.mp (hR h)
      rw [Real.dist_eq, sub_zero] at hm
      have htri' : |x| ≤ |x + u| + |u| := by
        have := abs_add_le (x + u) (-u)
        simpa [add_neg_cancel_right, abs_neg] using this
      linarith [le_max_left R 0]
    rw [image_eq_zero_of_notMem_tsupport hx_not, image_eq_zero_of_notMem_tsupport hxu_not, sub_self]
  have hg_diff_le : ∫ x : ℝ, ‖g (x + u) - g x‖ ≤ ε / 4 := by
    have hEq : ∫ x : ℝ, ‖g (x + u) - g x‖ = ∫ x in Icc (-R₁) R₁, ‖g (x + u) - g x‖ := by
      rw [← integral_indicator measurableSet_Icc]
      refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
      dsimp only
      by_cases hx : x ∈ Icc (-R₁) R₁
      · rw [indicator_of_mem hx]
      · rw [indicator_of_notMem hx, hsupp_diff x hx, norm_zero]
    rw [hEq]
    calc ∫ x in Icc (-R₁) R₁, ‖g (x + u) - g x‖
        ≤ ∫ _ in Icc (-R₁) R₁, (ε / (4 * (2 * R₁ + 1))) := by
          refine setIntegral_mono_on (hg_shift.sub hg_int).norm.integrableOn
            (integrableOn_const measure_Icc_lt_top.ne) measurableSet_Icc fun x _ ↦ ?_
          have hd : dist (x + u) x < δ := by rwa [Real.dist_eq, add_sub_cancel_left]
          exact (dist_eq_norm (g (x + u)) (g x) ▸ hδ hd).le
      _ = (2 * R₁) * (ε / (4 * (2 * R₁ + 1))) := by
          rw [setIntegral_const, smul_eq_mul, measureReal_def, Real.volume_Icc,
            ENNReal.toReal_ofReal (by linarith)]
          ring
      _ ≤ ε / 4 := by
          have hpos : 0 < 2 * R₁ + 1 := by linarith
          calc (2 * R₁) * (ε / (4 * (2 * R₁ + 1)))
              = (ε / 4) * ((2 * R₁) / (2 * R₁ + 1)) := by field_simp [hpos.ne']
            _ ≤ (ε / 4) * 1 := by
                gcongr; rw [div_le_one hpos]; linarith
            _ = ε / 4 := mul_one _
  have htri_int : ∫ x : ℝ, ‖f (x + u) - f x‖ ≤
      (∫ x : ℝ, ‖f (x + u) - g (x + u)‖) + (∫ x : ℝ, ‖g (x + u) - g x‖) +
        (∫ x : ℝ, ‖g x - f x‖) := by
    have h1 : Integrable (fun x : ℝ ↦ ‖f (x + u) - g (x + u)‖) volume :=
      (hf_shift.sub hg_shift).norm
    have h2 : Integrable (fun x : ℝ ↦ ‖g (x + u) - g x‖) volume := (hg_shift.sub hg_int).norm
    have h3 : Integrable (fun x : ℝ ↦ ‖g x - f x‖) volume := (hg_int.sub hf).norm
    have h12 : Integrable (fun x : ℝ ↦ ‖f (x + u) - g (x + u)‖ + ‖g (x + u) - g x‖) volume :=
      h1.add h2
    have h123 : Integrable (fun x : ℝ ↦
        (‖f (x + u) - g (x + u)‖ + ‖g (x + u) - g x‖) + ‖g x - f x‖) volume := h12.add h3
    rw [← integral_add h1 h2, ← integral_add h12 h3]
    refine integral_mono (hf_shift.sub hf).norm h123 fun x ↦ ?_
    have heq : f (x + u) - f x = (f (x + u) - g (x + u)) + (g (x + u) - g x) + (g x - f x) := by
      ring
    calc ‖f (x + u) - f x‖
        = ‖(f (x + u) - g (x + u)) + (g (x + u) - g x) + (g x - f x)‖ := by rw [heq]
      _ ≤ ‖(f (x + u) - g (x + u)) + (g (x + u) - g x)‖ + ‖g x - f x‖ := norm_add_le _ _
      _ ≤ ‖f (x + u) - g (x + u)‖ + ‖g (x + u) - g x‖ + ‖g x - f x‖ :=
          add_le_add (norm_add_le _ _) le_rfl
  have hsym : ∫ x : ℝ, ‖g x - f x‖ = ∫ x : ℝ, ‖f x - g x‖ := by
    congr 1; ext x; exact norm_sub_rev _ _
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
  linarith

/-- Exact Poisson integral identity for the jump of a bounded Cauchy decomposition across a
compact subset `E₀ ⊆ ℝ`. -/
theorem offCurveCauchyIntegral_jump_eq_poisson {E₀ : Set ℂ} (hE₀_comp : IsCompact E₀)
    (hE₀_sub : E₀ ⊆ Complex.ofReal '' Set.univ)
    {g ψ : ℂ → ℂ} {c : ℂ} (hdec : HasBoundedCauchyDecomposition E₀ g ψ c)
    {ε : ℝ} (hε : 0 < ε) (x : ℝ) :
    g ((x : ℂ) + (ε : ℂ) * I) - g ((x : ℂ) - (ε : ℂ) * I) =
      ∫ t : ℝ, (({t : ℝ | (t : ℂ) ∈ E₀}.indicator (fun s : ℝ ↦ ψ (s : ℂ)) t) : ℂ) *
        (((Real.pi⁻¹ * (ε / ((t - x) ^ 2 + ε ^ 2))) : ℝ) : ℂ) ∂volume := by
  let S₀ : Set ℝ := {t : ℝ | (t : ℂ) ∈ E₀}
  have hS₀_meas : MeasurableSet S₀ :=
    (hE₀_comp.isClosed.preimage Complex.continuous_ofReal).measurableSet
  have hS₀_img : Complex.ofReal '' S₀ = E₀ := by
    ext w
    simp only [mem_image, S₀, mem_ofPred_eq]
    constructor
    · rintro ⟨t, ht, rfl⟩; exact ht
    · intro hw
      obtain ⟨t, _, rfl⟩ := hE₀_sub hw
      exact ⟨t, hw, rfl⟩
  have hμ0 : curveArcLengthMeasure E₀ = Measure.map Complex.ofReal (volume.restrict S₀) := by
    rw [← hS₀_img, curveArcLengthMeasure_ofReal_image hS₀_meas]
  have hz1 : (x : ℂ) + (ε : ℂ) * I ∈ E₀ᶜ := fun h ↦ by
    obtain ⟨t, _, ht⟩ := hE₀_sub h
    have := congrArg Complex.im ht
    simp at this; linarith
  have hz2 : (x : ℂ) - (ε : ℂ) * I ∈ E₀ᶜ := fun h ↦ by
    obtain ⟨t, _, ht⟩ := hE₀_sub h
    have := congrArg Complex.im ht
    simp at this; linarith
  set z₁ : ℂ := (x : ℂ) + (ε : ℂ) * I
  set z₂ : ℂ := (x : ℂ) - (ε : ℂ) * I
  have hfin : IsFiniteMeasure (volume.restrict S₀) := by
    have hcompS : IsCompact S₀ :=
      Complex.isometry_ofReal.isClosedEmbedding.isCompact_preimage hE₀_comp
    exact ⟨by rw [Measure.restrict_apply_univ]; exact hcompS.measure_lt_top⟩
  have hfin0 : IsFiniteMeasure (curveArcLengthMeasure E₀) := by
    rw [hμ0]; exact Measure.isFiniteMeasure_map _ _
  have hint_ψ : Integrable (fun t : ℝ ↦ ψ (t : ℂ)) (volume.restrict S₀) := by
    have h1 := hdec.memLp.integrable le_top
    rw [hμ0] at h1
    exact (integrable_map_measure h1.aestronglyMeasurable
      Complex.continuous_ofReal.measurable.aemeasurable).mp h1
  have hdiv_int : ∀ z : ℂ, |z.im| = ε →
      Integrable (fun t : ℝ ↦ ψ (t : ℂ) / ((t : ℂ) - z)) (volume.restrict S₀) := fun z hzim ↦ by
    have hm : AEStronglyMeasurable (fun t : ℝ ↦ ((t : ℂ) - z)⁻¹) (volume.restrict S₀) :=
      (Complex.continuous_ofReal.measurable.sub
        (measurable_const (a := z))).inv.aestronglyMeasurable
    refine (hint_ψ.norm.const_mul ε⁻¹).mono'
      ((hint_ψ.aestronglyMeasurable.mul hm).congr
        (Eventually.of_forall fun _ ↦ (div_eq_mul_inv _ _).symm))
      (Eventually.of_forall fun t ↦ ?_)
    rw [norm_div, div_eq_mul_inv, mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    refine inv_anti₀ hε ?_
    simpa [hzim] using Complex.abs_im_le_norm ((t : ℂ) - z)
  have hdiv_eq : ∀ z : ℂ,
      offCurveCauchyIntegral E₀ ψ z =
        (2 * Real.pi * I)⁻¹ * ∫ t in S₀, ψ (t : ℂ) / ((t : ℂ) - z) ∂volume := fun z ↦ by
    have hmeas : AEStronglyMeasurable (fun ζ : ℂ ↦ ψ ζ / (ζ - z))
        (Measure.map Complex.ofReal (volume.restrict S₀)) := by
      rw [← hμ0]
      exact (hdec.memLp.aestronglyMeasurable.mul
        (measurable_id.sub measurable_const).inv.aestronglyMeasurable).congr
        (Eventually.of_forall fun _ ↦ (div_eq_mul_inv _ _).symm)
    rw [offCurveCauchyIntegral_apply, hμ0,
      MeasureTheory.integral_map Complex.continuous_ofReal.measurable.aemeasurable hmeas]
  rw [hdec.eq_add_offCurveCauchyIntegral hz1, hdec.eq_add_offCurveCauchyIntegral hz2,
    add_sub_add_left_eq_sub, hdiv_eq z₁, hdiv_eq z₂, ← mul_sub,
    ← integral_sub (hdiv_int z₁ (by simp [z₁, abs_of_pos hε]))
      (hdiv_int z₂ (by simp [z₂, abs_of_pos hε])),
    ← integral_const_mul, ← integral_indicator hS₀_meas]
  refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
  dsimp only
  by_cases ht : t ∈ S₀
  · rw [indicator_of_mem ht, indicator_of_mem ht]
    have hd1 : (t : ℂ) - z₁ ≠ 0 := fun h ↦ by
      have := congrArg Complex.im h; simp [z₁] at this; linarith
    have hd2 : (t : ℂ) - z₂ ≠ 0 := fun h ↦ by
      have := congrArg Complex.im h; simp [z₂] at this; linarith
    have hden : ((t : ℂ) - z₁) * ((t : ℂ) - z₂) = (((t - x) ^ 2 + ε ^ 2 : ℝ) : ℂ) := by
      simp only [z₁, z₂]; push_cast; linear_combination -(((ε : ℂ) ^ 2) * Complex.I_sq)
    have hden_ne : (((t - x) ^ 2 + ε ^ 2 : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (by positivity)
    have hpi_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    have halg : ψ (t : ℂ) / ((t : ℂ) - z₁) - ψ (t : ℂ) / ((t : ℂ) - z₂) =
        ψ (t : ℂ) * (2 * (ε : ℂ) * I) / (((t - x) ^ 2 + ε ^ 2 : ℝ) : ℂ) := by
      rw [← hden]
      have hnum : ((t : ℂ) - z₂) - ((t : ℂ) - z₁) = 2 * (ε : ℂ) * I := by
        simp only [z₁, z₂]; ring
      field_simp [hd1, hd2]
      rw [hnum]; ring
    rw [halg]
    push_cast
    field_simp [hpi_ne, Complex.I_ne_zero, hden_ne]
  · rw [indicator_of_notMem ht, indicator_of_notMem ht, zero_mul]

/-- **`L¹(ℝ)` Poisson approximate identity for a bounded Cauchy decomposition**: for every compact
real set `E₀ ⊆ ℝ` and bounded Cauchy decomposition `(g, ψ, c)`, the vertical jump
`x ↦ g (x + ε * I) - g (x - ε * I)` converges in `L¹(ℝ)` to `S₀.indicator (ψ ∘ ofReal)` as
`ε → 0⁺`. -/
theorem tendsto_poisson_jump_L1 {E₀ : Set ℂ} (hE₀_comp : IsCompact E₀)
    (hE₀_sub : E₀ ⊆ Complex.ofReal '' Set.univ)
    {g ψ : ℂ → ℂ} {c : ℂ} (hdec : HasBoundedCauchyDecomposition E₀ g ψ c) :
    Tendsto (fun ε : ℝ ↦ ∫ x : ℝ,
        ‖(g ((x : ℂ) + (ε : ℂ) * I) - g ((x : ℂ) - (ε : ℂ) * I)) -
          {t : ℝ | (t : ℂ) ∈ E₀}.indicator (fun s : ℝ ↦ ψ (s : ℂ)) x‖ ∂volume)
      (𝓝[>] 0) (𝓝 0) := by
  let S₀ : Set ℝ := {t : ℝ | (t : ℂ) ∈ E₀}
  have hS₀_meas : MeasurableSet S₀ :=
    (hE₀_comp.isClosed.preimage Complex.continuous_ofReal).measurableSet
  have hS₀_img : Complex.ofReal '' S₀ = E₀ := by
    ext w; simp only [mem_image, S₀, mem_ofPred_eq]
    exact ⟨by rintro ⟨t, ht, rfl⟩; exact ht,
      fun hw ↦ by obtain ⟨t, _, rfl⟩ := hE₀_sub hw; exact ⟨t, hw, rfl⟩⟩
  have hμ0 : curveArcLengthMeasure E₀ = Measure.map Complex.ofReal (volume.restrict S₀) := by
    rw [← hS₀_img, curveArcLengthMeasure_ofReal_image hS₀_meas]
  have hcompS : IsCompact S₀ :=
    Complex.isometry_ofReal.isClosedEmbedding.isCompact_preimage hE₀_comp
  have hfin : IsFiniteMeasure (volume.restrict S₀) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hcompS.measure_lt_top⟩
  have hfin0 : IsFiniteMeasure (curveArcLengthMeasure E₀) := by
    rw [hμ0]; exact Measure.isFiniteMeasure_map _ _
  let f : ℝ → ℂ := S₀.indicator (fun s : ℝ ↦ ψ (s : ℂ))
  have hf_int : Integrable f volume := by
    have h1 := hdec.memLp.integrable le_top
    rw [hμ0] at h1
    have h2 : Integrable (fun s : ℝ ↦ ψ (s : ℂ)) (volume.restrict S₀) :=
      (integrable_map_measure h1.aestronglyMeasurable
        Complex.continuous_ofReal.measurable.aemeasurable).mp h1
    exact IntegrableOn.integrable_indicator h2 hS₀_meas
  let P : ℝ → ℝ → ℝ := fun ε u ↦ Real.pi⁻¹ * (ε / (u ^ 2 + ε ^ 2))
  have hP_nonneg : ∀ {ε : ℝ}, 0 < ε → ∀ u : ℝ, 0 ≤ P ε u := fun hε u ↦ by
    simp only [P]; positivity
  have hP_int : ∀ {ε : ℝ}, 0 < ε → Integrable (P ε) volume ∧ ∫ u : ℝ, P ε u = 1 := by
    intro ε hε
    have hbase := integrable_and_integral_inv_add_sq 0 hε.ne'
    have heq : P ε = fun u : ℝ ↦ (Real.pi⁻¹ * ε) * ((u - 0) ^ 2 + ε ^ 2)⁻¹ := by
      ext u; simp only [P, sub_zero, div_eq_mul_inv]; ring
    rw [heq]
    refine ⟨hbase.1.const_mul _, ?_⟩
    rw [integral_const_mul, hbase.2, abs_of_pos hε]
    field_simp [Real.pi_ne_zero, hε.ne']
  have hP_tail : ∀ {δ : ℝ}, 0 < δ →
      Tendsto (fun ε : ℝ ↦ ∫ u in (Icc (-δ) δ)ᶜ, P ε u ∂volume) (𝓝[>] 0) (𝓝 0) := by
    intro δ hδ
    have hinner : ∀ {ε : ℝ}, 0 < ε →
        ∫ u in (Icc (-δ) δ)ᶜ, P ε u ∂volume = 1 - 2 * Real.arctan (δ / ε) / Real.pi := by
      intro ε hε
      have hcomp := integral_add_compl (s := Icc (-δ) δ) measurableSet_Icc (hP_int hε).1
      rw [(hP_int hε).2] at hcomp
      have hmid : ∫ u in Icc (-δ) δ, P ε u ∂volume = 2 * Real.arctan (δ / ε) / Real.pi := by
        rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith : -δ ≤ δ)]
        have hderiv : ∀ u ∈ uIcc (-δ) δ,
            HasDerivAt (fun s : ℝ ↦ Real.pi⁻¹ * Real.arctan (s / ε)) (P ε u) u := fun u _ ↦ by
          have h1 : HasDerivAt (fun s : ℝ ↦ s / ε) (1 / ε) u := (hasDerivAt_id u).div_const ε
          have h2 := (Real.hasDerivAt_arctan (u / ε)).comp u h1
          have h3 := h2.const_mul Real.pi⁻¹
          have heq : Real.pi⁻¹ * (1 / (1 + (u / ε) ^ 2) * (1 / ε)) = P ε u := by
            simp only [P]
            have hden : 1 + (u / ε) ^ 2 ≠ 0 := by positivity
            have hden2 : u ^ 2 + ε ^ 2 ≠ 0 := by positivity
            field_simp [Real.pi_ne_zero, hε.ne', hden, hden2]; ring
          rw [← heq]
          exact h3
        have hcont : Continuous (P ε) :=
          continuous_const.mul (continuous_const.div
            ((continuous_pow 2).add continuous_const) fun u ↦ by positivity)
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable _ _),
          neg_div, Real.arctan_neg]
        ring
      linarith
    have hdiv_top : Tendsto (fun ε : ℝ ↦ δ / ε) (𝓝[>] 0) atTop :=
      Tendsto.const_mul_atTop hδ tendsto_inv_nhdsGT_zero
    have hatan : Tendsto (fun ε : ℝ ↦ 1 - 2 * Real.arctan (δ / ε) / Real.pi)
        (𝓝[>] 0) (𝓝 (1 - 2 * (Real.pi / 2) / Real.pi)) :=
      tendsto_const_nhds.sub
        ((tendsto_const_nhds.mul
          ((Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp hdiv_top)).div_const _)
    have hzero : 1 - 2 * (Real.pi / 2) / Real.pi = 0 := by field_simp [Real.pi_ne_zero]; ring
    rw [hzero] at hatan
    exact hatan.congr' (by filter_upwards [self_mem_nhdsWithin] with ε hε; exact (hinner hε).symm)
  -- Main quantitative bound via translation + Tonelli.
  rw [Metric.tendsto_nhds]
  intro η₀ hη₀
  have htrans := Metric.tendsto_nhds.mp (tendsto_integral_norm_translate_sub hf_int) (η₀ / 2)
    (half_pos hη₀)
  rw [Metric.eventually_nhds_iff] at htrans
  obtain ⟨δ, hδ_pos, hδ⟩ := htrans
  set M_f : ℝ := ∫ x : ℝ, ‖f x‖
  have hMf_nn : 0 ≤ M_f := integral_nonneg fun _ ↦ norm_nonneg _
  have htail := Metric.tendsto_nhds.mp (hP_tail hδ_pos) (η₀ / (4 * (M_f + 1))) (by positivity)
  filter_upwards [self_mem_nhdsWithin, htail] with ε hε htail_ε
  have hε_pos : 0 < ε := hε
  have htail_le : ∫ u in (Icc (-δ) δ)ᶜ, P ε u ∂volume < η₀ / (4 * (M_f + 1)) := by
    have hnn : 0 ≤ ∫ u in (Icc (-δ) δ)ᶜ, P ε u ∂volume :=
      setIntegral_nonneg measurableSet_Icc.compl fun u _ ↦ hP_nonneg hε_pos u
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg hnn] at htail_ε
  have hjump_sub : ∀ x : ℝ,
      (g ((x : ℂ) + (ε : ℂ) * I) - g ((x : ℂ) - (ε : ℂ) * I)) - f x =
        ∫ u : ℝ, ((P ε u : ℝ) : ℂ) * (f (x + u) - f x) ∂volume := fun x ↦ by
    have h1 := offCurveCauchyIntegral_jump_eq_poisson hE₀_comp hE₀_sub hdec hε_pos x
    have h1' : g ((x : ℂ) + (ε : ℂ) * I) - g ((x : ℂ) - (ε : ℂ) * I) =
        ∫ u : ℝ, ((P ε u : ℝ) : ℂ) * f (x + u) ∂volume := by
      rw [h1]
      change ∫ t : ℝ, f t * ((P ε (t - x) : ℝ) : ℂ) ∂volume = _
      rw [← MeasureTheory.integral_add_left_eq_self
        (fun t : ℝ ↦ f t * ((P ε (t - x) : ℝ) : ℂ)) x]
      congr 1; ext u; simp only [add_sub_cancel_left, mul_comm]
    have hint1 : Integrable (fun u : ℝ ↦ ((P ε u : ℝ) : ℂ) * f (x + u)) volume := by
      have hP_le : ∀ u : ℝ, P ε u ≤ Real.pi⁻¹ * ε⁻¹ := fun u ↦ by
        simp only [P]
        have h1 : ε ^ 2 ≤ u ^ 2 + ε ^ 2 := by nlinarith [sq_nonneg u]
        have h2 : ε / (u ^ 2 + ε ^ 2) ≤ ε / ε ^ 2 :=
          div_le_div_of_nonneg_left hε_pos.le (by positivity) h1
        have h3 : ε / ε ^ 2 = ε⁻¹ := by field_simp [hε_pos.ne']
        exact mul_le_mul_of_nonneg_left (h2.trans_eq h3) (by positivity)
      have hP_cont : Continuous (P ε) :=
        continuous_const.mul (continuous_const.div
          ((continuous_pow 2).add continuous_const) fun u ↦ by positivity)
      refine ((hf_int.comp_add_left x).norm.const_mul (Real.pi⁻¹ * ε⁻¹)).mono'
        ((Complex.continuous_ofReal.comp hP_cont).aestronglyMeasurable.mul
          (hf_int.comp_add_left x).aestronglyMeasurable)
        (Eventually.of_forall fun u ↦ ?_)
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hP_nonneg hε_pos u)]
      exact mul_le_mul_of_nonneg_right (hP_le u) (norm_nonneg _)
    have hint2 : Integrable (fun u : ℝ ↦ ((P ε u : ℝ) : ℂ) * f x) volume :=
      ((Complex.ofRealCLM.integrable_comp (hP_int hε_pos).1).mul_const (f x))
    have hfx : ∫ u : ℝ, ((P ε u : ℝ) : ℂ) * f x ∂volume = f x := by
      rw [integral_mul_const, integral_complex_ofReal, (hP_int hε_pos).2,
        Complex.ofReal_one, one_mul]
    calc (g ((x : ℂ) + (ε : ℂ) * I) - g ((x : ℂ) - (ε : ℂ) * I)) - f x
        = (∫ u : ℝ, ((P ε u : ℝ) : ℂ) * f (x + u) ∂volume) -
            (∫ u : ℝ, ((P ε u : ℝ) : ℂ) * f x ∂volume) := by rw [h1', hfx]
      _ = ∫ u : ℝ, (((P ε u : ℝ) : ℂ) * f (x + u) - ((P ε u : ℝ) : ℂ) * f x) ∂volume :=
            (integral_sub hint1 hint2).symm
      _ = ∫ u : ℝ, ((P ε u : ℝ) : ℂ) * (f (x + u) - f x) ∂volume := by
            congr 1; ext u; ring
  -- Apply Tonelli to bound `∫ x, ‖...‖` in `ℝ≥0∞`.
  have hprod_asm : AEMeasurable
      (fun p : ℝ × ℝ ↦ ‖f (p.1 + p.2) - f p.1‖ₑ * ENNReal.ofReal (P ε p.2))
      (volume.prod volume) := by
    have hq1 : QuasiMeasurePreserving (fun p : ℝ × ℝ ↦ p.1 + p.2) (volume.prod volume) volume := by
      let e : ℝ × ℝ ≃ᵐ ℝ × ℝ :=
        { toFun := fun p ↦ (p.1 + p.2, p.2)
          invFun := fun p ↦ (p.1 - p.2, p.2)
          left_inv := fun ⟨a, b⟩ ↦ by simp
          right_inv := fun ⟨a, b⟩ ↦ by simp
          measurable_toFun := (measurable_fst.add measurable_snd).prodMk measurable_snd
          measurable_invFun := (measurable_fst.sub measurable_snd).prodMk measurable_snd }
      have hmp_e : MeasurePreserving e (volume.prod volume) (volume.prod volume) := by
        refine ⟨e.measurable, ?_⟩
        ext s hs
        rw [Measure.map_apply e.measurable hs, Measure.prod_apply_symm hs,
          Measure.prod_apply_symm (e.measurable hs)]
        congr 1; ext b
        have hmb : MeasurableSet ((fun a : ℝ ↦ (a, b)) ⁻¹' s) :=
          (measurable_id.prodMk measurable_const) hs
        simpa [e, preimage_preimage] using
          (measurePreserving_add_right volume b).measure_preimage hmb.nullMeasurableSet
      exact Measure.quasiMeasurePreserving_fst.comp hmp_e.quasiMeasurePreserving
    have hf1 := hf_int.aestronglyMeasurable.comp_quasiMeasurePreserving hq1
    have hf2 := hf_int.aestronglyMeasurable.comp_quasiMeasurePreserving
      (Measure.quasiMeasurePreserving_fst (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ)))
    have hP_cont : Continuous (P ε) :=
      continuous_const.mul (continuous_const.div
        ((continuous_pow 2).add continuous_const) fun u ↦ by positivity)
    exact (hf1.sub hf2).eNorm.mul
      (ENNReal.measurable_ofReal.comp (hP_cont.measurable.comp measurable_snd)).aemeasurable
  have htonelli : ∫⁻ x : ℝ, ‖(g ((x : ℂ) + (ε : ℂ) * I) - g ((x : ℂ) - (ε : ℂ) * I)) - f x‖ₑ ≤
      ∫⁻ u : ℝ, ENNReal.ofReal (P ε u) * ∫⁻ x : ℝ, ‖f (x + u) - f x‖ₑ := by
    calc ∫⁻ x : ℝ, ‖(g ((x : ℂ) + (ε : ℂ) * I) - g ((x : ℂ) - (ε : ℂ) * I)) - f x‖ₑ
        ≤ ∫⁻ x : ℝ, ∫⁻ u : ℝ, ‖f (x + u) - f x‖ₑ * ENNReal.ofReal (P ε u) := by
          refine lintegral_mono fun x ↦ ?_
          rw [hjump_sub x]
          refine (eNorm_integral_le_lintegral_eNorm _).trans (lintegral_mono fun u ↦ ?_)
          rw [← ofReal_norm, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hP_nonneg hε u),
            mul_comm, ENNReal.ofReal_mul (norm_nonneg _), ofReal_norm]
      _ = ∫⁻ u : ℝ, ∫⁻ x : ℝ, ‖f (x + u) - f x‖ₑ * ENNReal.ofReal (P ε u) :=
          lintegral_lintegral_swap hprod_asm
      _ = ∫⁻ u : ℝ, ENNReal.ofReal (P ε u) * ∫⁻ x : ℝ, ‖f (x + u) - f x‖ₑ := by
          congr 1; ext u
          simp_rw [mul_comm _ (ENNReal.ofReal (P ε u))]
          exact lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
  -- Bound the RHS in `ℝ≥0∞` by splitting `|u| ≤ δ` and `|u| > δ`.
  have hRHS_bound :
      ∫⁻ u : ℝ, ENNReal.ofReal (P ε u) * ∫⁻ x : ℝ, ‖f (x + u) - f x‖ₑ ≤
        ENNReal.ofReal (η₀ / 2) +
          ENNReal.ofReal (2 * M_f) * ∫⁻ u in (Icc (-δ) δ)ᶜ, ENNReal.ofReal (P ε u) := by
    have hsplit := lintegral_add_compl (f := fun u : ℝ ↦
        ENNReal.ofReal (P ε u) * ∫⁻ x : ℝ, ‖f (x + u) - f x‖ₑ)
        (s := Icc (-δ) δ) measurableSet_Icc (μ := volume)
    rw [← hsplit]
    refine add_le_add ?_ ?_
    · -- Inside `Icc (-δ) δ`, use `Ioo (-δ) δ` a.e. (`{±δ}` null!).
      have hae : ∀ᵐ u : ℝ ∂volume.restrict (Icc (-δ) δ), u ∈ Ioo (-δ) δ := by
        have hdiff_sub : Icc (-δ) δ \ Ioo (-δ) δ ⊆ {-δ, δ} := by
          intro u ⟨⟨h1, h2⟩, hnot⟩
          simp only [mem_Ioo, not_and_or, not_lt] at hnot
          rcases hnot with h | h
          · exact Or.inl (le_antisymm h h1)
          · exact Or.inr (le_antisymm h2 h)
        rw [ae_restrict_iff' measurableSet_Icc]
        have hnull : volume (Icc (-δ) δ \ Ioo (-δ) δ) = 0 :=
          measure_mono_null hdiff_sub ((Set.toFinite ({-δ, δ} : Set ℝ)).measure_zero volume)
        filter_upwards [compl_mem_ae_iff.mpr hnull] with u hu hmem
        by_contra hnot
        exact hu ⟨hmem, hnot⟩
      calc ∫⁻ u in Icc (-δ) δ, ENNReal.ofReal (P ε u) * ∫⁻ x : ℝ, ‖f (x + u) - f x‖ₑ
          ≤ ∫⁻ u in Icc (-δ) δ, ENNReal.ofReal (P ε u) * ENNReal.ofReal (η₀ / 2) := by
            refine lintegral_mono_ae ?_
            filter_upwards [hae] with u hu
            gcongr
            have hd : dist u 0 < δ := by
              rw [Real.dist_eq, sub_zero, abs_lt]; exact hu
            have hlt := hδ hd
            rw [Real.dist_eq, sub_zero,
              abs_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)] at hlt
            have hfs : Integrable (fun x : ℝ ↦ f (x + u) - f x) volume :=
              (hf_int.comp_add_right u).sub hf_int
            rw [← ofReal_integral_norm_eq_lintegral_eNorm hfs]
            exact ENNReal.ofReal_le_ofReal hlt.le
        _ = (∫⁻ u in Icc (-δ) δ, ENNReal.ofReal (P ε u)) * ENNReal.ofReal (η₀ / 2) :=
            lintegral_mul_const' _ _ ENNReal.ofReal_ne_top
        _ ≤ (∫⁻ u : ℝ, ENNReal.ofReal (P ε u)) * ENNReal.ofReal (η₀ / 2) := by
            gcongr; exact Measure.restrict_le_self
        _ = ENNReal.ofReal (η₀ / 2) := by
            rw [← ofReal_integral_eq_lintegral_ofReal (hP_int hε).1
              (Eventually.of_forall (hP_nonneg hε)), (hP_int hε).2, ENNReal.ofReal_one, one_mul]
    · calc ∫⁻ u in (Icc (-δ) δ)ᶜ, ENNReal.ofReal (P ε u) * ∫⁻ x : ℝ, ‖f (x + u) - f x‖ₑ
          ≤ ∫⁻ u in (Icc (-δ) δ)ᶜ, ENNReal.ofReal (P ε u) * ENNReal.ofReal (2 * M_f) := by
            refine setLIntegral_mono' measurableSet_Icc.compl fun u _ ↦ ?_
            gcongr
            have hfs : Integrable (fun x : ℝ ↦ f (x + u) - f x) volume :=
              (hf_int.comp_add_right u).sub hf_int
            rw [← ofReal_integral_norm_eq_lintegral_eNorm hfs]
            refine ENNReal.ofReal_le_ofReal ?_
            have h1 : Integrable (fun x : ℝ ↦ ‖f (x + u)‖) volume :=
              (hf_int.comp_add_right u).norm
            have h2 : Integrable (fun x : ℝ ↦ ‖f x‖) volume := hf_int.norm
            calc ∫ x : ℝ, ‖f (x + u) - f x‖
                ≤ ∫ x : ℝ, (‖f (x + u)‖ + ‖f x‖) :=
                  integral_mono hfs.norm (h1.add h2) fun x ↦ norm_sub_le _ _
              _ = (∫ x : ℝ, ‖f (x + u)‖) + (∫ x : ℝ, ‖f x‖) := integral_add h1 h2
              _ = 2 * M_f := by
                  rw [MeasureTheory.integral_add_right_eq_self (fun x ↦ ‖f x‖) u]; ring
        _ = ENNReal.ofReal (2 * M_f) * ∫⁻ u in (Icc (-δ) δ)ᶜ, ENNReal.ofReal (P ε u) := by
            simp_rw [mul_comm _ (ENNReal.ofReal (2 * M_f))]
            exact lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
  have hRHS_lt :
      ENNReal.ofReal (η₀ / 2) +
          ENNReal.ofReal (2 * M_f) * ∫⁻ u in (Icc (-δ) δ)ᶜ, ENNReal.ofReal (P ε u) <
        ENNReal.ofReal η₀ := by
    rw [← ofReal_integral_eq_lintegral_ofReal (hP_int hε).1.integrableOn
      (Eventually.of_forall (hP_nonneg hε)),
      ← ENNReal.ofReal_mul (by positivity : 0 ≤ 2 * M_f),
      ← ENNReal.ofReal_add (by positivity)
        (mul_nonneg (by positivity) (setIntegral_nonneg measurableSet_Icc.compl
          fun u _ ↦ hP_nonneg hε u))]
    have hmul : 2 * M_f * ∫ u in (Icc (-δ) δ)ᶜ, P ε u ∂volume < η₀ / 2 := by
      calc 2 * M_f * ∫ u in (Icc (-δ) δ)ᶜ, P ε u ∂volume
          ≤ 2 * (M_f + 1) * ∫ u in (Icc (-δ) δ)ᶜ, P ε u ∂volume :=
            mul_le_mul_of_nonneg_right (by linarith)
              (setIntegral_nonneg measurableSet_Icc.compl fun u _ ↦ hP_nonneg hε_pos u)
        _ < 2 * (M_f + 1) * (η₀ / (4 * (M_f + 1))) :=
            mul_lt_mul_of_pos_left htail_le (by positivity)
        _ = η₀ / 2 := by field_simp [(by linarith : M_f + 1 ≠ 0)]; ring
    exact (ENNReal.ofReal_lt_ofReal_iff hη₀).mpr (by linarith)
  have hfin_lhs : ∫⁻ x : ℝ,
      ‖(g ((x : ℂ) + (ε : ℂ) * I) - g ((x : ℂ) - (ε : ℂ) * I)) - f x‖ₑ < ⊤ :=
    (htonelli.trans hRHS_bound).trans_lt (hRHS_lt.trans ENNReal.ofReal_lt_top)
  have hcont_g : Continuous (fun x : ℝ ↦
      g ((x : ℂ) + (ε : ℂ) * I) - g ((x : ℂ) - (ε : ℂ) * I)) := by
    have hgd : DifferentiableOn ℂ g E₀ᶜ := by
      refine (differentiableOn_const c |>.add (differentiableOn_offCurveCauchyIntegral_compl
        hE₀_comp.isClosed (hdec.memLp.integrable le_top))).congr fun z hz ↦ ?_
      exact hdec.eq_add_offCurveCauchyIntegral hz
    have h1 : ContinuousOn g E₀ᶜ := hgd.continuousOn
    have hm1 : MapsTo (fun x : ℝ ↦ (x : ℂ) + (ε : ℂ) * I) univ E₀ᶜ := fun x _ h ↦ by
      obtain ⟨t, _, ht⟩ := hE₀_sub h
      have := congrArg Complex.im ht; simp at this; linarith
    have hm2 : MapsTo (fun x : ℝ ↦ (x : ℂ) - (ε : ℂ) * I) univ E₀ᶜ := fun x _ h ↦ by
      obtain ⟨t, _, ht⟩ := hE₀_sub h
      have := congrArg Complex.im ht; simp at this; linarith
    exact (continuousOn_univ.mp
      (h1.comp (Complex.continuous_ofReal.add continuous_const).continuousOn hm1)).sub
      (continuousOn_univ.mp
        (h1.comp (Complex.continuous_ofReal.sub continuous_const).continuousOn hm2))
  have hint_diff : Integrable (fun x : ℝ ↦
      (g ((x : ℂ) + (ε : ℂ) * I) - g ((x : ℂ) - (ε : ℂ) * I)) - f x) volume :=
    ⟨hcont_g.aestronglyMeasurable.sub hf_int.aestronglyMeasurable, hfin_lhs⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
  rw [← ENNReal.ofReal_lt_ofReal_iff hη₀, ofReal_integral_norm_eq_lintegral_eNorm hint_diff]
  exact (htonelli.trans hRHS_bound).trans_lt hRHS_lt

/-- Vertical-averaged `L¹([-A, A])` Poisson jump convergence for a bounded Cauchy decomposition. -/
theorem tendsto_avg_poisson_jump {E₀ : Set ℂ} (hE₀_comp : IsCompact E₀)
    (hE₀_sub : E₀ ⊆ Complex.ofReal '' Set.univ)
    {g ψ : ℂ → ℂ} {c : ℂ} (hdec : HasBoundedCauchyDecomposition E₀ g ψ c) (A : ℝ) :
    Tendsto (fun η : ℝ ↦ η⁻¹ * ∫ ε in Icc η (2 * η), ∫ x in Icc (-A) A,
        ‖(g ((x : ℂ) + (ε : ℂ) * I) - g ((x : ℂ) - (ε : ℂ) * I)) -
          {t : ℝ | (t : ℂ) ∈ E₀}.indicator (fun s : ℝ ↦ ψ (s : ℂ)) x‖ ∂volume)
      (𝓝[>] 0) (𝓝 0) := by
  let S₀ : Set ℝ := {t : ℝ | (t : ℂ) ∈ E₀}
  let f : ℝ → ℂ := S₀.indicator (fun s : ℝ ↦ ψ (s : ℂ))
  have hS₀_meas : MeasurableSet S₀ :=
    (hE₀_comp.isClosed.preimage Complex.continuous_ofReal).measurableSet
  have hS₀_img : Complex.ofReal '' S₀ = E₀ := by
    ext w; simp only [mem_image, S₀, mem_ofPred_eq]
    exact ⟨by rintro ⟨t, ht, rfl⟩; exact ht,
      fun hw ↦ by obtain ⟨t, _, rfl⟩ := hE₀_sub hw; exact ⟨t, hw, rfl⟩⟩
  have hμ0 : curveArcLengthMeasure E₀ = Measure.map Complex.ofReal (volume.restrict S₀) := by
    rw [← hS₀_img, curveArcLengthMeasure_ofReal_image hS₀_meas]
  have hcompS : IsCompact S₀ :=
    Complex.isometry_ofReal.isClosedEmbedding.isCompact_preimage hE₀_comp
  have hfin : IsFiniteMeasure (volume.restrict S₀) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hcompS.measure_lt_top⟩
  have hfin0 : IsFiniteMeasure (curveArcLengthMeasure E₀) := by
    rw [hμ0]; exact Measure.isFiniteMeasure_map _ _
  have hf_int : Integrable f volume := by
    have h1 := hdec.memLp.integrable le_top
    rw [hμ0] at h1
    have h2 : Integrable (fun s : ℝ ↦ ψ (s : ℂ)) (volume.restrict S₀) :=
      (integrable_map_measure h1.aestronglyMeasurable
        Complex.continuous_ofReal.measurable.aemeasurable).mp h1
    exact IntegrableOn.integrable_indicator h2 hS₀_meas
  have hg_cont : ContinuousOn g E₀ᶜ :=
    ((differentiableOn_const c |>.add (differentiableOn_offCurveCauchyIntegral_compl
      hE₀_comp.isClosed (hdec.memLp.integrable le_top))).congr
      fun z hz ↦ hdec.eq_add_offCurveCauchyIntegral hz).continuousOn
  have hL1 := tendsto_poisson_jump_L1 hE₀_comp hE₀_sub hdec
  rw [Metric.tendsto_nhds] at hL1 ⊢
  intro δ hδ
  have hev := eventually_nhdsWithin_iff.mp (hL1 (δ / 2) (half_pos hδ))
  obtain ⟨r, hr_pos, hr⟩ := Metric.eventually_nhds_iff.mp hev
  filter_upwards [Ioo_mem_nhdsGT (half_pos hr_pos)] with η ⟨hη_pos, hη_lt⟩
  let Φ : ℝ → ℝ := fun ε ↦ ∫ x in Icc (-A) A,
    ‖(g ((x : ℂ) + (ε : ℂ) * I) - g ((x : ℂ) - (ε : ℂ) * I)) - f x‖ ∂volume
  have hΦ_int : IntegrableOn Φ (Icc η (2 * η)) volume := by
    have hP1 : ContinuousOn (fun p : ℝ × ℝ ↦
        g ((p.2 : ℂ) + (p.1 : ℂ) * I) - g ((p.2 : ℂ) - (p.1 : ℂ) * I))
        (Icc η (2 * η) ×ˢ Icc (-A) A) := by
      have hm1 : MapsTo (fun p : ℝ × ℝ ↦ (p.2 : ℂ) + (p.1 : ℂ) * I)
          (Icc η (2 * η) ×ˢ Icc (-A) A) E₀ᶜ := fun p hp h ↦ by
        obtain ⟨t, _, ht⟩ := hE₀_sub h
        have := congrArg Complex.im ht; simp at this; linarith [hp.1.1]
      have hm2 : MapsTo (fun p : ℝ × ℝ ↦ (p.2 : ℂ) - (p.1 : ℂ) * I)
          (Icc η (2 * η) ×ˢ Icc (-A) A) E₀ᶜ := fun p hp h ↦ by
        obtain ⟨t, _, ht⟩ := hE₀_sub h
        have := congrArg Complex.im ht; simp at this; linarith [hp.1.1]
      exact (hg_cont.comp ((Complex.continuous_ofReal.comp continuous_snd).add
        ((Complex.continuous_ofReal.comp continuous_fst).mul
          continuous_const)).continuousOn hm1).sub
        (hg_cont.comp ((Complex.continuous_ofReal.comp continuous_snd).sub
          ((Complex.continuous_ofReal.comp continuous_fst).mul
            continuous_const)).continuousOn hm2)
    have hint1 : Integrable (fun p : ℝ × ℝ ↦
        g ((p.2 : ℂ) + (p.1 : ℂ) * I) - g ((p.2 : ℂ) - (p.1 : ℂ) * I))
        ((volume.restrict (Icc η (2 * η))).prod (volume.restrict (Icc (-A) A))) := by
      rw [Measure.prod_restrict]
      exact hP1.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
    have hint2 : Integrable (fun p : ℝ × ℝ ↦ f p.2)
        ((volume.restrict (Icc η (2 * η))).prod (volume.restrict (Icc (-A) A))) := by
      have h1 : Integrable (fun _ : ℝ ↦ (1 : ℝ)) (volume.restrict (Icc η (2 * η))) :=
        integrableOn_const measure_Icc_lt_top.ne
      simpa using h1.smul_prod (hf_int.integrableOn (s := Icc (-A) A))
    exact (hint1.sub hint2).norm.integral_prod_left
  have hΦ_le : ∀ ε ∈ Icc η (2 * η), Φ ε ≤ δ / 2 := fun ε hεm ↦ by
    have hε_pos : 0 < ε := hη_pos.trans_le hεm.1
    have hε_r : dist ε 0 < r := by
      rw [Real.dist_eq, sub_zero, abs_of_pos hε_pos]; linarith [hεm.2]
    have hlt := hr hε_r hε_pos
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)] at hlt
    have hε_cont : Continuous (fun x : ℝ ↦
        g ((x : ℂ) + (ε : ℂ) * I) - g ((x : ℂ) - (ε : ℂ) * I)) := by
      have hm1 : MapsTo (fun x : ℝ ↦ (x : ℂ) + (ε : ℂ) * I) univ E₀ᶜ := fun x _ h ↦ by
        obtain ⟨t, _, ht⟩ := hE₀_sub h
        have := congrArg Complex.im ht; simp at this; linarith
      have hm2 : MapsTo (fun x : ℝ ↦ (x : ℂ) - (ε : ℂ) * I) univ E₀ᶜ := fun x _ h ↦ by
        obtain ⟨t, _, ht⟩ := hE₀_sub h
        have := congrArg Complex.im ht; simp at this; linarith
      exact (continuousOn_univ.mp
        (hg_cont.comp (Complex.continuous_ofReal.add continuous_const).continuousOn hm1)).sub
        (continuousOn_univ.mp
          (hg_cont.comp (Complex.continuous_ofReal.sub continuous_const).continuousOn hm2))
    by_cases hA_int : Integrable (fun x : ℝ ↦
        ‖(g ((x : ℂ) + (ε : ℂ) * I) - g ((x : ℂ) - (ε : ℂ) * I)) - f x‖) volume
    · exact (setIntegral_le_integral hA_int (Eventually.of_forall fun _ ↦ norm_nonneg _)).trans
        hlt.le
    · -- Prove integrability on `ℝ` via the Poisson integral bound.
      exfalso
      have hint_f : Integrable (fun x : ℝ ↦
          (g ((x : ℂ) + (ε : ℂ) * I) - g ((x : ℂ) - (ε : ℂ) * I)) - f x) volume := by
        refine ⟨hε_cont.aestronglyMeasurable.sub hf_int.aestronglyMeasurable, ?_⟩
        have hP_pos : ∀ t x : ℝ, 0 ≤ Real.pi⁻¹ * (ε / ((t - x) ^ 2 + ε ^ 2)) := fun t x ↦ by
          positivity
        have hP_meas : Measurable (fun p : ℝ × ℝ ↦
            ENNReal.ofReal (Real.pi⁻¹ * (ε / ((p.2 - p.1) ^ 2 + ε ^ 2)))) :=
          ENNReal.measurable_ofReal.comp (measurable_const.mul (measurable_const.div
            (((measurable_snd.sub measurable_fst).pow_const 2).add measurable_const)))
        have hton : ∫⁻ x : ℝ, ‖g ((x : ℂ) + (ε : ℂ) * I) - g ((x : ℂ) - (ε : ℂ) * I)‖ₑ < ⊤ := by
          calc ∫⁻ x : ℝ, ‖g ((x : ℂ) + (ε : ℂ) * I) - g ((x : ℂ) - (ε : ℂ) * I)‖ₑ
              ≤ ∫⁻ x : ℝ, ∫⁻ t : ℝ, ‖f t‖ₑ *
                  ENNReal.ofReal (Real.pi⁻¹ * (ε / ((t - x) ^ 2 + ε ^ 2))) := by
                refine lintegral_mono fun x ↦ ?_
                rw [offCurveCauchyIntegral_jump_eq_poisson hE₀_comp hE₀_sub hdec hε_pos x]
                refine (eNorm_integral_le_lintegral_eNorm _).trans (lintegral_mono fun t ↦ ?_)
                rw [← ofReal_norm, norm_mul, Complex.norm_real,
                  Real.norm_of_nonneg (hP_pos t x), ENNReal.ofReal_mul (norm_nonneg _),
                  ofReal_norm]
            _ = ∫⁻ t : ℝ, ∫⁻ x : ℝ, ‖f t‖ₑ *
                  ENNReal.ofReal (Real.pi⁻¹ * (ε / ((t - x) ^ 2 + ε ^ 2))) := by
                refine lintegral_lintegral_swap ?_
                have hfsnd := hf_int.aestronglyMeasurable.comp_quasiMeasurePreserving
                  (Measure.quasiMeasurePreserving_snd
                    (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ)))
                exact hfsnd.eNorm.mul hP_meas.aemeasurable
            _ = ∫⁻ t : ℝ, ‖f t‖ₑ := by
                congr 1; ext t
                rw [lintegral_const_mul' _ _ eNorm_lt_top.ne]
                have hbase := integrable_and_integral_inv_add_sq t hε_pos.ne'
                have heq : ∀ x : ℝ, Real.pi⁻¹ * (ε / ((t - x) ^ 2 + ε ^ 2)) =
                    (Real.pi⁻¹ * ε) * ((x - t) ^ 2 + ε ^ 2)⁻¹ := fun x ↦ by
                  rw [show (t - x) ^ 2 = (x - t) ^ 2 by ring, div_eq_mul_inv]; ring
                simp_rw [heq]
                have hmul1 : (Real.pi⁻¹ * ε) * (Real.pi / ε) = 1 := by
                  calc (Real.pi⁻¹ * ε) * (Real.pi / ε)
                      = (Real.pi⁻¹ * Real.pi) * (ε * ε⁻¹) := by ring
                    _ = 1 := by
                        rw [inv_mul_cancel₀ Real.pi_ne_zero, mul_inv_cancel₀ hε_pos.ne', mul_one]
                rw [← ofReal_integral_eq_lintegral_ofReal (hbase.1.const_mul _)
                  (Eventually.of_forall fun _ ↦ by positivity),
                  integral_const_mul, hbase.2, abs_of_pos hε_pos, hmul1,
                  ENNReal.ofReal_one, mul_one]
            _ < ⊤ := hf_int.2
        exact (Integrable.sub ⟨hε_cont.aestronglyMeasurable, hton⟩ hf_int).2
      exact hA_int hint_f.norm
  rw [Real.dist_eq, sub_zero, abs_of_nonneg
    (mul_nonneg (by positivity) (setIntegral_nonneg measurableSet_Icc
      fun _ _ ↦ setIntegral_nonneg measurableSet_Icc fun _ _ ↦ norm_nonneg _))]
  calc η⁻¹ * ∫ ε in Icc η (2 * η), Φ ε
      ≤ η⁻¹ * ∫ _ in Icc η (2 * η), (δ / 2) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        exact setIntegral_mono_on hΦ_int (integrableOn_const measure_Icc_lt_top.ne)
          measurableSet_Icc hΦ_le
    _ = δ / 2 := by
        rw [setIntegral_const, smul_eq_mul, measureReal_def, Real.volume_Icc,
          ENNReal.toReal_ofReal (by linarith), show (2 * η - η : ℝ) = η by ring, ← mul_assoc,
          inv_mul_cancel₀ hη_pos.ne', one_mul]
    _ < δ := half_lt_self hδ

end PoissonApproxIdentity

end Complex
