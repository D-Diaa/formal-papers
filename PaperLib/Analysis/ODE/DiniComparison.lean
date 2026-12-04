module

public import PaperLib.Analysis.Real.DiniDeriv
public import Mathlib.Topology.MetricSpace.Lipschitz

import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Minima Dini Calculus and Scalar Dini Comparison

Reusable nonsmooth minimum Dini calculus and scalar Dini differential comparison infrastructure on
`ℝ`:

1. **Dini derivative of a pointwise minimum**:
   `Real.lowerRightDini_min_eq` and `Real.lowerRightDini_min_of_hasDerivWithinAt` computing
   `Real.lowerRightDini (fun s ↦ min (f₁ s) (f₂ s)) t` from right-continuity or right derivatives.
2. **Scalar Dini comparison principle**:
   `ODE.le_of_lowerRightDini_ge_of_hasDerivWithinAt` comparing a trajectory of $\dot{x} = F(x)$
   against a continuous curve `y` satisfying `(F (y t) : EReal) ≤ Real.lowerRightDini y t` on
   `[t₀, T)` for locally Lipschitz `F : ℝ → ℝ`.
3. **Comparison witness**:
   `ODE.le_of_lowerRightDini_ge_of_hasDerivWithinAt_witness`.
-/

public section

open Filter Metric Set Topology
open scoped NNReal

/-! ## 1. Dini Derivative of Pointwise Minimum -/

namespace Real

private lemma coe_min_ereal (a b : ℝ) :
    ((min a b : ℝ) : EReal) = min (a : EReal) (b : EReal) :=
  EReal.coe_strictMono.monotone.map_min

private lemma liminf_min_ereal {α : Type*} {l : Filter α} (u v : α → EReal) :
    Filter.liminf (fun x ↦ min (u x) (v x)) l =
      min (Filter.liminf u l) (Filter.liminf v l) := by
  refine le_antisymm
    (le_min (Filter.liminf_le_liminf (Eventually.of_forall fun _ ↦ min_le_left _ _))
      (Filter.liminf_le_liminf (Eventually.of_forall fun _ ↦ min_le_right _ _))) ?_
  refine le_of_forall_lt fun a ha ↦ ?_
  obtain ⟨b, hab, hb⟩ := exists_between ha
  exact hab.trans_le (Filter.le_liminf_of_le (by isBoundedDefault)
    (((Filter.eventually_lt_of_lt_liminf (hb.trans_le (min_le_left _ _))).and
      (Filter.eventually_lt_of_lt_liminf (hb.trans_le (min_le_right _ _)))).mono
      fun _ hx ↦ (lt_min hx.1 hx.2).le))

/-- Lower right Dini derivative of `s ↦ min (f₁ s) (f₂ s)` at `t` when `f₁` and `f₂` are
continuous within `Ici t` at `t`: it equals `lowerRightDini f₁ t` when `f₁ t < f₂ t`,
`lowerRightDini f₂ t` when `f₂ t < f₁ t`, and `min (lowerRightDini f₁ t) (lowerRightDini f₂ t)`
when `f₁ t = f₂ t`. -/
theorem lowerRightDini_min_eq {f₁ f₂ : ℝ → ℝ} {t : ℝ}
    (hf₁ : ContinuousWithinAt f₁ (Ici t) t) (hf₂ : ContinuousWithinAt f₂ (Ici t) t) :
    (f₁ t < f₂ t → lowerRightDini (fun s ↦ min (f₁ s) (f₂ s)) t = lowerRightDini f₁ t) ∧
    (f₂ t < f₁ t → lowerRightDini (fun s ↦ min (f₁ s) (f₂ s)) t = lowerRightDini f₂ t) ∧
    (f₁ t = f₂ t → lowerRightDini (fun s ↦ min (f₁ s) (f₂ s)) t =
      min (lowerRightDini f₁ t) (lowerRightDini f₂ t)) := by
  have h1_gt : Tendsto f₁ (𝓝[>] t) (𝓝 (f₁ t)) :=
    hf₁.mono_left (nhdsWithin_mono t Ioi_subset_Ici_self)
  have h2_gt : Tendsto f₂ (𝓝[>] t) (𝓝 (f₂ t)) :=
    hf₂.mono_left (nhdsWithin_mono t Ioi_subset_Ici_self)
  refine ⟨fun hlt ↦ ?_, fun hlt ↦ ?_, fun heq ↦ ?_⟩
  · exact lowerRightDini_congr
      ((h2_gt.sub h1_gt).eventually (Ioi_mem_nhds (sub_pos.mpr hlt)) |>.mono fun _ hs ↦
        min_eq_left (sub_pos.mp hs).le) (min_eq_left hlt.le)
  · exact lowerRightDini_congr
      ((h1_gt.sub h2_gt).eventually (Ioi_mem_nhds (sub_pos.mpr hlt)) |>.mono fun _ hs ↦
        min_eq_right (sub_pos.mp hs).le) (min_eq_right hlt.le)
  · simp only [lowerRightDini_def]
    have hslope : (fun y ↦ ((slope (fun s ↦ min (f₁ s) (f₂ s)) t y : ℝ) : EReal)) =ᶠ[𝓝[>] t]
        fun y ↦ min ((slope f₁ t y : ℝ) : EReal) ((slope f₂ t y : ℝ) : EReal) := by
      filter_upwards [self_mem_nhdsWithin] with y (hy : t < y)
      rw [← coe_min_ereal]; congr 1
      simp only [slope_def_field, heq, min_self]
      have hpos : 0 ≤ y - t := (sub_pos.mpr hy).le
      rw [min_def]; split_ifs with h
      · exact (min_eq_left (div_le_div_of_nonneg_right (sub_le_sub_right h _) hpos)).symm
      · exact (min_eq_right
          (div_le_div_of_nonneg_right (sub_le_sub_right (le_of_not_ge h) _) hpos)).symm
    rw [Filter.liminf_congr hslope, liminf_min_ereal]

/-- Lower right Dini derivative of `s ↦ min (f₁ s) (f₂ s)` at `t` when `f₁` and `f₂` admit
right derivatives `d₁` and `d₂` within `Ici t` at `t`. -/
theorem lowerRightDini_min_of_hasDerivWithinAt {f₁ f₂ : ℝ → ℝ} {d₁ d₂ t : ℝ}
    (hf₁ : HasDerivWithinAt f₁ d₁ (Ici t) t) (hf₂ : HasDerivWithinAt f₂ d₂ (Ici t) t) :
    (f₁ t < f₂ t → lowerRightDini (fun s ↦ min (f₁ s) (f₂ s)) t = d₁) ∧
    (f₂ t < f₁ t → lowerRightDini (fun s ↦ min (f₁ s) (f₂ s)) t = d₂) ∧
    (f₁ t = f₂ t → lowerRightDini (fun s ↦ min (f₁ s) (f₂ s)) t =
      ((min d₁ d₂ : ℝ) : EReal)) := by
  have hmin := lowerRightDini_min_eq hf₁.continuousWithinAt hf₂.continuousWithinAt
  have hd₁ : lowerRightDini f₁ t = d₁ :=
    (hasDerivWithinAt_Ioi_iff_dini.mp (hf₁.mono Ioi_subset_Ici_self)).2
  have hd₂ : lowerRightDini f₂ t = d₂ :=
    (hasDerivWithinAt_Ioi_iff_dini.mp (hf₂.mono Ioi_subset_Ici_self)).2
  refine ⟨fun h ↦ (hmin.1 h).trans hd₁, fun h ↦ (hmin.2.1 h).trans hd₂, fun h ↦ ?_⟩
  rw [hmin.2.2 h, hd₁, hd₂, ← coe_min_ereal]

end Real

/-! ## 2. Scalar Dini Comparison Principle -/

namespace ODE

private lemma ereal_le_coe_of_forall_pos {z : EReal} {c : ℝ}
    (hz : ∀ ε : ℝ, 0 < ε → z ≤ ((c + ε : ℝ) : EReal)) : z ≤ (c : EReal) := by
  rcases h : z with _ | _ | v
  · exact bot_le
  · have h1 := hz 1 zero_lt_one; rw [h] at h1
    exact absurd h1 (not_le_of_gt (EReal.coe_lt_top (c + 1)))
  · refine EReal.coe_le_coe_iff.mpr (le_of_forall_pos_le_add fun ε hε ↦ ?_)
    have hv := hz ε hε; rw [h] at hv; exact EReal.coe_le_coe_iff.mp hv

private lemma upperRightDini_posPart_sub_le {F : ℝ → ℝ} {t₀ b T : ℝ} {x y : ℝ → ℝ} {K : ℝ≥0}
    (hbT : b < T) (hx_cont : ContinuousOn x (Ico t₀ T)) (hy_cont : ContinuousOn y (Ico t₀ T))
    (hx_deriv : ∀ t ∈ Ico t₀ T, HasDerivWithinAt x (F (x t)) (Ico t₀ T) t)
    (hy_dini : ∀ t ∈ Ico t₀ T, (F (y t) : EReal) ≤ Real.lowerRightDini y t)
    (hLip : ∀ t ∈ Ico t₀ b, |F (x t) - F (y t)| ≤ (K : ℝ) * |x t - y t|)
    {t : ℝ} (ht : t ∈ Ico t₀ b) :
    Real.upperRightDini (fun s ↦ max (x s - y s) 0) t ≤
      ((K : ℝ) * max (x t - y t) 0 : ℝ) := by
  let u : ℝ → ℝ := fun s ↦ max (x s - y s) 0
  have ht_T : t ∈ Ico t₀ T := ⟨ht.1, ht.2.trans hbT⟩
  have hIoo_sub : Ioo t b ⊆ Ico t₀ T := fun s hs ↦ ⟨ht.1.trans hs.1.le, hs.2.trans hbT⟩
  rcases lt_or_ge (x t - y t) 0 with hlt | hge
  · have hx_t :=
      ((hx_cont t ht_T).mono hIoo_sub).mono_left (nhdsWithin_le_of_mem (Ioo_mem_nhdsGT ht.2))
    have hy_t :=
      ((hy_cont t ht_T).mono hIoo_sub).mono_left (nhdsWithin_le_of_mem (Ioo_mem_nhdsGT ht.2))
    have hev : u =ᶠ[𝓝[>] t] fun _ ↦ (0 : ℝ) :=
      (hx_t.sub hy_t).eventually (Iio_mem_nhds hlt) |>.mono fun _ hs ↦ max_eq_right (le_of_lt hs)
    have hut0 : max (x t - y t) 0 = 0 := max_eq_right hlt.le
    rw [Real.upperRightDini_congr hev hut0, Real.upperRightDini_const, hut0, mul_zero,
      EReal.coe_zero]
  · have hut : u t = x t - y t := max_eq_left hge
    have hF_le : F (x t) - F (y t) ≤ (K : ℝ) * u t :=
      (le_abs_self _).trans ((hLip t ht).trans_eq (by rw [hut, abs_of_nonneg hge]))
    have hx_slope : Tendsto (fun s ↦ slope x t s) (𝓝[>] t) (𝓝 (F (x t))) :=
      (hasDerivWithinAt_iff_tendsto_slope' (lt_irrefl t)).mp
        ((hx_deriv t ht_T).mono_of_mem_nhdsWithin
          (mem_of_superset (Ioo_mem_nhdsGT ht.2) hIoo_sub))
    refine ereal_le_coe_of_forall_pos fun ε hε ↦ Filter.limsup_le_of_le (by isBoundedDefault) ?_
    have hy_ev : ∀ᶠ s in 𝓝[>] t,
        ((F (y t) - ε / 2 : ℝ) : EReal) < ((slope y t s : ℝ) : EReal) :=
      Filter.eventually_lt_of_lt_liminf
        ((EReal.coe_lt_coe_iff.mpr (by linarith)).trans_le (hy_dini t ht_T))
    filter_upwards [self_mem_nhdsWithin,
      hx_slope.eventually (Iio_mem_nhds (lt_add_of_pos_right (F (x t)) (half_pos hε))), hy_ev]
      with s (hs : t < s) hxs hys
    have hys' := EReal.coe_lt_coe_iff.mp hys
    have hpos_st : 0 < s - t := sub_pos.mpr hs
    have hbound_pos : 0 ≤ (K : ℝ) * u t + ε :=
      add_nonneg (mul_nonneg K.2 (le_max_right _ _)) hε.le
    refine EReal.coe_le_coe_iff.mpr ?_
    rw [slope_def_field]
    rcases le_total (x s - y s) 0 with hle0 | hgt0
    · have hus0 : u s = 0 := max_eq_right hle0
      have hnum : u s - u t ≤ 0 := by rw [hus0]; linarith [le_max_right (x t - y t) 0]
      exact (div_nonpos_of_nonpos_of_nonneg hnum hpos_st.le).trans hbound_pos
    · have hsub : (u s - u t) / (s - t) ≤ slope x t s - slope y t s := by
        dsimp [u]
        rw [max_eq_left hgt0, max_eq_left hge, slope_def_field, slope_def_field, ← sub_div]
        refine div_le_div_of_nonneg_right ?_ hpos_st.le; ring_nf; exact le_rfl
      linarith

/-- **Scalar Dini Comparison Principle**: if `F : ℝ → ℝ` is locally Lipschitz, `t₀ ≤ T`,
`x, y : ℝ → ℝ` are continuous on `[t₀, T)` with `x t₀ ≤ y t₀`, `x` solves $\dot{x} = F(x)$
within `[t₀, T)`, and `(F (y t) : EReal) ≤ Real.lowerRightDini y t` on `[t₀, T)`, then
`x t ≤ y t` for all `t ∈ [t₀, T)`. -/
theorem le_of_lowerRightDini_ge_of_hasDerivWithinAt
    {F : ℝ → ℝ} {t₀ T : ℝ} {x y : ℝ → ℝ} (hF : LocallyLipschitz F) (ht₀T : t₀ ≤ T)
    (hx_cont : ContinuousOn x (Ico t₀ T)) (hy_cont : ContinuousOn y (Ico t₀ T))
    (hinit : x t₀ ≤ y t₀)
    (hx_deriv : ∀ t ∈ Ico t₀ T, HasDerivWithinAt x (F (x t)) (Ico t₀ T) t)
    (hy_dini : ∀ t ∈ Ico t₀ T, (F (y t) : EReal) ≤ Real.lowerRightDini y t) :
    ∀ t ∈ Ico t₀ T, x t ≤ y t := by
  rcases eq_or_lt_of_le ht₀T with rfl | _
  · intro t ht; exact absurd (ht.1.trans_lt ht.2) (lt_irrefl _)
  intro b hb
  rcases eq_or_lt_of_le hb.1 with rfl | ht₀b
  · exact hinit
  have hIcc_sub : Icc t₀ b ⊆ Ico t₀ T := Icc_subset_Ico_right hb.2
  have hx_icc := hx_cont.mono hIcc_sub; have hy_icc := hy_cont.mono hIcc_sub
  have hne_icc : (Icc t₀ b).Nonempty := ⟨t₀, left_mem_Icc.mpr ht₀b.le⟩
  obtain ⟨tx, -, htx⟩ := isCompact_Icc.exists_isMaxOn hne_icc hx_icc.norm
  obtain ⟨ty, -, hty⟩ := isCompact_Icc.exists_isMaxOn hne_icc hy_icc.norm
  let M : ℝ := max ‖x tx‖ ‖y ty‖
  obtain ⟨K, hK⟩ := hF.locallyLipschitzOn.exists_lipschitzOnWith_of_compact
    (isCompact_closedBall (0 : ℝ) (M + 1))
  have hLip : ∀ t ∈ Ico t₀ b, |F (x t) - F (y t)| ≤ (K : ℝ) * |x t - y t| := fun t ht ↦ by
    have ht' := Ico_subset_Icc_self ht
    have hx_mem : x t ∈ closedBall (0 : ℝ) (M + 1) := by
      rw [mem_closedBall, dist_zero_right]
      exact (htx ht').trans ((le_max_left _ _).trans (lt_add_one M).le)
    have hy_mem : y t ∈ closedBall (0 : ℝ) (M + 1) := by
      rw [mem_closedBall, dist_zero_right]
      exact (hty ht').trans ((le_max_right _ _).trans (lt_add_one M).le)
    simpa only [Real.dist_eq] using hK.dist_le_mul (x t) hx_mem (y t) hy_mem
  let u : ℝ → ℝ := fun t ↦ max (x t - y t) 0
  let φ : ℝ → ℝ := fun t ↦ Real.exp (-(K : ℝ) * (t - t₀))
  let w : ℝ → ℝ := fun t ↦ u t * φ t
  have hw_cont : ContinuousOn w (Icc t₀ b) :=
    (continuous_max.comp_continuousOn ((hx_icc.sub hy_icc).prodMk continuousOn_const)).mul
      (Continuous.continuousOn (by fun_prop))
  have hw_dini : ∀ t ∈ Icc t₀ b \ {b}, Real.lowerRightDini w t ≤ 0 := fun t ht ↦ by
    have ht_ico : t ∈ Ico t₀ b := ⟨ht.1.1, lt_of_le_of_ne ht.1.2 (by simpa using ht.2)⟩
    have hu_dini :=
      upperRightDini_posPart_sub_le hb.2 hx_cont hy_cont hx_deriv hy_dini hLip ht_ico
    have hφ_deriv : HasDerivAt φ (-(K : ℝ) * φ t) t := by
      have hlin : HasDerivAt (fun s : ℝ ↦ -(K : ℝ) * (s - t₀)) (-(K : ℝ)) t := by
        simpa only [id_eq, mul_one] using ((hasDerivAt_id t).sub_const t₀).const_mul (-(K : ℝ))
      simpa only [φ, mul_comm] using hlin.exp
    have hφ_slope : Tendsto (fun s ↦ slope φ t s) (𝓝[>] t) (𝓝 (-(K : ℝ) * φ t)) :=
      (hasDerivAt_iff_tendsto_slope.mp hφ_deriv).mono_left
        (nhdsWithin_mono t fun _ hs ↦ ne_of_gt hs)
    have hw_up : Real.upperRightDini w t ≤ 0 := by
      refine ereal_le_coe_of_forall_pos fun ε hε ↦ ?_
      rw [zero_add]; refine Filter.limsup_le_of_le (by isBoundedDefault) ?_
      have hφt_pos : 0 < φ t := Real.exp_pos _
      let δ : ℝ := ε / (2 * φ t)
      have hδ_pos : 0 < δ := div_pos hε (mul_pos two_pos hφt_pos)
      have hu_ev : ∀ᶠ s in 𝓝[>] t, slope u t s < (K : ℝ) * u t + δ :=
        (Filter.eventually_lt_of_limsup_lt
          (hu_dini.trans_lt (EReal.coe_lt_coe_iff.mpr (by linarith)))).mono fun _ hs ↦
            EReal.coe_lt_coe_iff.mp hs
      have hφ_lim : Tendsto (fun s ↦ φ s * ((K : ℝ) * u t + δ) + u t * slope φ t s) (𝓝[>] t)
          (𝓝 (φ t * ((K : ℝ) * u t + δ) + u t * (-(K : ℝ) * φ t))) :=
        (hφ_deriv.continuousAt.tendsto.mono_left nhdsWithin_le_nhds |>.mul_const _).add
          (hφ_slope.const_mul _)
      have hlim_val : φ t * ((K : ℝ) * u t + δ) + u t * (-(K : ℝ) * φ t) = ε / 2 := by
        have hne := hφt_pos.ne'; dsimp [δ]; field_simp [hne]; ring
      have hsum_ev : ∀ᶠ s in 𝓝[>] t, φ s * ((K : ℝ) * u t + δ) + u t * slope φ t s < ε := by
        rw [hlim_val] at hφ_lim; exact hφ_lim.eventually (Iio_mem_nhds (half_lt_self hε))
      filter_upwards [self_mem_nhdsWithin, hu_ev, hsum_ev] with s (hs : t < s) hus hsum
      have hne_st : s - t ≠ 0 := sub_ne_zero.mpr hs.ne'
      have hslope_w : slope w t s = φ s * slope u t s + u t * slope φ t s := by
        simp only [w, slope_def_field]; field_simp [hne_st]; ring
      have hmul_lt : φ s * slope u t s < φ s * ((K : ℝ) * u t + δ) :=
        mul_lt_mul_of_pos_left hus (Real.exp_pos _)
      exact EReal.coe_le_coe_iff.mpr (by linarith)
    exact (Real.lowerRightDini_le_upperRightDini w t).trans hw_up
  have hwb := (Real.antitoneOn_of_lowerRightDini_nonpos_off_countable (convex_Icc t₀ b) hw_cont
    (countable_singleton b) hw_dini) (left_mem_Icc.mpr ht₀b.le) (right_mem_Icc.mpr ht₀b.le)
    ht₀b.le
  have hwt₀ : w t₀ = 0 := by simp [w, u, max_eq_right (sub_nonpos.mpr hinit)]
  rw [hwt₀] at hwb
  exact sub_nonpos.mp
    ((le_max_left (x b - y b) 0).trans (nonpos_of_mul_nonpos_left hwb (Real.exp_pos _)))

/-! ## 3. Comparison Witness -/

section Witnesses

/-- Positive witness for `ODE.le_of_lowerRightDini_ge_of_hasDerivWithinAt` and
`Real.lowerRightDini_min_of_hasDerivWithinAt` comparing `x t = 0` against `y t = min t (2 * t)` on
`[0, 1)`, evaluating `Real.lowerRightDini y 0 = 1` at the nondifferentiable corner and
`Real.lowerRightDini y t = 1` on `(0, 1)`. -/
theorem le_of_lowerRightDini_ge_of_hasDerivWithinAt_witness :
    Real.lowerRightDini (fun t : ℝ ↦ min t (2 * t)) 0 = (1 : EReal) ∧
    (∀ t ∈ Ioo (0 : ℝ) 1, Real.lowerRightDini (fun s : ℝ ↦ min s (2 * s)) t = (1 : EReal)) ∧
    ∀ t ∈ Ico (0 : ℝ) 1, (0 : ℝ) ≤ min t (2 * t) := by
  have hd1 : ∀ t : ℝ, HasDerivWithinAt (fun s : ℝ ↦ s) 1 (Ici t) t :=
    fun t ↦ (hasDerivAt_id t).hasDerivWithinAt
  have hd2 : ∀ t : ℝ, HasDerivWithinAt (fun s : ℝ ↦ 2 * s) 2 (Ici t) t := fun t ↦ by
    simpa only [mul_one] using ((hasDerivAt_id' t).const_mul (2 : ℝ)).hasDerivWithinAt
  have h0 : Real.lowerRightDini (fun t : ℝ ↦ min t (2 * t)) 0 = (1 : EReal) := by
    rw [(Real.lowerRightDini_min_of_hasDerivWithinAt (hd1 0) (hd2 0)).2.2 (by ring)]
    norm_num
  have hIoo : ∀ t ∈ Ioo (0 : ℝ) 1,
      Real.lowerRightDini (fun s : ℝ ↦ min s (2 * s)) t = (1 : EReal) := fun t ht ↦ by
    rw [(Real.lowerRightDini_min_of_hasDerivWithinAt (hd1 t) (hd2 t)).1 (by linarith [ht.1])]
    norm_num
  refine ⟨h0, hIoo, ?_⟩
  refine le_of_lowerRightDini_ge_of_hasDerivWithinAt (F := fun _ ↦ (0 : ℝ))
    (LocallyLipschitz.const 0) zero_le_one continuousOn_const
    ((continuous_id.min (continuous_const.mul continuous_id)).continuousOn) (by simp)
    (fun t _ ↦ hasDerivWithinAt_const t (Ico 0 1) 0) fun t ht ↦ ?_
  rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
  · rw [h0]; norm_num
  · rw [hIoo t ⟨ht_pos, ht.2⟩]; norm_num

end Witnesses

end ODE
