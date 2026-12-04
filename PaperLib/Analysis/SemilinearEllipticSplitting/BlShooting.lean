/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.SemilinearEllipticSplitting.ShootingFlow

/-!
# Kwong Shooting Trichotomy and Exponential Decay

For all dimensions $N \ge 1$ and superlinear exponents $p > 2$, this module establishes the
shooting trichotomy `(1, ∞) = shootNeg ⊔ shootGround ⊔ shootPos`, openness of `shootNeg` and
`shootPos`, backwards ODE uniqueness at interior zeros/critical points, and exponential decay
of every ground-state trajectory `α ∈ shootGround`.
-/

public section

open Filter MeasureTheory Set Topology

namespace TauCeti

section BlShooting

/-! ### Section 1: Backwards ODE uniqueness at interior points -/

/-- If `(y, v)` solves `y' = v`, `v' = -((N - 1)/r) v + H r (y r)` on `(0, r₀]` with
`y(r₀) = c`, `v(r₀) = 0`, and `|H r (y r)| ≤ K * |y r - c|` on `(0, r₀]`,
then `y(0) = c`. -/
private lemma eq_const_at_zero_of_point {N : ℕ} (hN : 1 ≤ N) {r₀ c K : ℝ}
    (hr₀ : 0 < r₀) (hK : 0 < K) {H : ℝ → ℝ → ℝ} {y v : ℝ → ℝ}
    (hyc : Continuous y) (hvc : Continuous v)
    (hy_r₀ : y r₀ = c) (hv_r₀ : v r₀ = 0)
    (hH_bound : ∀ r ∈ Ioc 0 r₀, |H r (y r)| ≤ K * |y r - c|)
    (hyd : ∀ r : ℝ, 0 < r → HasDerivAt y (v r) r)
    (hvd : ∀ r : ℝ, 0 < r → HasDerivAt v (-(((N : ℝ) - 1) / r) * v r + H r (y r)) r) :
    y 0 = c := by
  have heq_pos : ∀ ε ∈ Ioo 0 r₀, y ε = c := by
    intro ε hε
    set T : ℝ := r₀ - ε
    have hT : 0 < T := sub_pos.mpr hε.2
    set K_g : ℝ := 1 + ((N : ℝ) - 1) / ε + K
    set f : ℝ → ℝ × ℝ := fun s ↦ (y (r₀ - s) - c, v (r₀ - s))
    set f' : ℝ → ℝ × ℝ := fun s ↦
      (-v (r₀ - s), (((N : ℝ) - 1) / (r₀ - s)) * v (r₀ - s) - H (r₀ - s) (y (r₀ - s)))
    have hzero : ∀ s ∈ Icc 0 T, f s = 0 := by
      refine eq_zero_of_abs_deriv_le_mul_abs_self_of_eq_zero_right
        (f := f) (f' := f') (K := K_g) (a := 0) (b := T) ?_ ?_ ?_ ?_
      · exact ((hyc.comp (continuous_const.sub continuous_id)).sub continuous_const).continuousOn
          |>.prodMk (hvc.comp (continuous_const.sub continuous_id)).continuousOn
      · intro s hs
        have hrs_pos : 0 < r₀ - s := by linarith [hs.2, hε.1]
        have hsub : HasDerivAt (fun t : ℝ ↦ r₀ - t) (-1) s := by
          simpa using (hasDerivAt_id' s).const_sub r₀
        have h1 : HasDerivAt (fun t : ℝ ↦ y (r₀ - t) - c) (-v (r₀ - s)) s := by
          have hc := ((hyd (r₀ - s) hrs_pos).comp s hsub).sub_const c
          simpa [Function.comp, mul_neg_one] using hc
        have h2 : HasDerivAt (fun t : ℝ ↦ v (r₀ - t))
            ((((N : ℝ) - 1) / (r₀ - s)) * v (r₀ - s) - H (r₀ - s) (y (r₀ - s))) s := by
          have hc : HasDerivAt (fun t : ℝ ↦ v (r₀ - t))
              ((-(((N : ℝ) - 1) / (r₀ - s)) * v (r₀ - s) + H (r₀ - s) (y (r₀ - s))) * -1) s :=
            (hvd (r₀ - s) hrs_pos).comp s hsub
          convert hc using 1
          ring
        exact (h1.prodMk h2).hasDerivWithinAt
      · ext <;> simp [f, hy_r₀, hv_r₀]
      · intro s hs
        have hN1 : (0 : ℝ) ≤ (N : ℝ) - 1 := by
          have : (1 : ℝ) ≤ N := by exact_mod_cast hN
          linarith
        have hrs_ge : ε ≤ r₀ - s := by linarith [hs.2]
        have hrs_pos : 0 < r₀ - s := lt_of_lt_of_le hε.1 hrs_ge
        have hrs_le : r₀ - s ≤ r₀ := by linarith [hs.1]
        have hcoef : ((N : ℝ) - 1) / (r₀ - s) ≤ ((N : ℝ) - 1) / ε :=
          div_le_div_of_nonneg_left hN1 hε.1 hrs_ge
        have hf1 : |y (r₀ - s) - c| ≤ ‖f s‖ := by
          simp [f, Real.norm_eq_abs, Prod.norm_def]
        have hf2 : |v (r₀ - s)| ≤ ‖f s‖ := by
          simp [f, Real.norm_eq_abs, Prod.norm_def]
        rw [Prod.norm_def, max_le_iff, Real.norm_eq_abs, Real.norm_eq_abs]
        constructor
        · rw [abs_neg]
          have hKg1 : 1 ≤ K_g := by
            have : 0 ≤ ((N : ℝ) - 1) / ε := div_nonneg hN1 hε.1.le
            linarith
          exact hf2.trans (le_mul_of_one_le_left (norm_nonneg _) hKg1)
        · calc |(((N : ℝ) - 1) / (r₀ - s)) * v (r₀ - s) - H (r₀ - s) (y (r₀ - s))|
              ≤ |(((N : ℝ) - 1) / (r₀ - s)) * v (r₀ - s)| + |H (r₀ - s) (y (r₀ - s))| :=
                abs_sub _ _
            _ = ((N : ℝ) - 1) / (r₀ - s) * |v (r₀ - s)| + |H (r₀ - s) (y (r₀ - s))| := by
                rw [abs_mul, abs_of_nonneg (div_nonneg hN1 hrs_pos.le)]
            _ ≤ ((N : ℝ) - 1) / ε * ‖f s‖ + K * ‖f s‖ :=
                add_le_add
                  (mul_le_mul hcoef hf2 (abs_nonneg _) (div_nonneg hN1 hε.1.le))
                  ((hH_bound (r₀ - s) ⟨hrs_pos, hrs_le⟩).trans
                    (mul_le_mul_of_nonneg_left hf1 hK.le))
            _ ≤ K_g * ‖f s‖ := by nlinarith [norm_nonneg (f s)]
    have hT0 := congrArg Prod.fst (hzero T ⟨hT.le, le_rfl⟩)
    simp only [f, T, sub_sub_cancel, Prod.fst_zero, sub_eq_zero] at hT0
    exact hT0
  have hten : Tendsto y (𝓝[>] 0) (𝓝 c) := by
    have hev : ∀ᶠ ε in 𝓝[>] (0 : ℝ), y ε = c := by
      filter_upwards [Ioo_mem_nhdsGT hr₀] with ε hε
      exact heq_pos ε hε
    exact tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.symm)
  exact tendsto_nhds_unique (hyc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds) hten

/-- For any `α ≥ 0`, `radPhi` and `radPhi'` cannot simultaneously vanish at any `r₀ > 0`. -/
lemma radPhi_deriv_ne_zero_of_zero {N : ℕ} (hN : 1 ≤ N) {p α r₀ : ℝ} (hp : 2 < p)
    (hα : 0 ≤ α) (hr₀ : 0 < r₀) (hφ0 : radPhi N hN hp α r₀ = 0) :
    radPhi' N hN hp α r₀ ≠ 0 := by
  intro hψ0
  have hu := radU_spec hN hp hα
  have hφ := radPhi_spec hN hp hα
  set M : ℝ := radBox p (max 1 (α ^ p / p))
  have h0 : radPhi N hN hp α 0 = 0 :=
    eq_const_at_zero_of_point hN hr₀ (gLipConst_pos hp)
      (H := fun r y ↦ gExtDeriv p (radU N hN hp α r) * y)
      hφ.2.2.1 hφ.2.2.2.1 hφ0 hψ0
      (fun r hr ↦ by
        rw [sub_zero, abs_mul, ← gClampDeriv_eq_gExtDeriv (hu.2.2.2.2.1 r hr.1.le).le]
        exact mul_le_mul_of_nonneg_right (abs_gClampDeriv_le hp _) (abs_nonneg _))
      hφ.2.2.2.2.1 hφ.2.2.2.2.2
  linarith [hφ.1]

/-- For `α > 1`, `radU` and `radV` cannot hit `(0, 0)` or `(1, 0)` at any `r₀ > 0`. -/
lemma radV_ne_zero_of_radU_eq_zero_or_one {N : ℕ} (hN : 1 ≤ N) {p α r₀ c : ℝ} (hp : 2 < p)
    (hα : 1 < α) (hr₀ : 0 < r₀) (hc : c = 0 ∨ c = 1)
    (hu_c : radU N hN hp α r₀ = c) : radV N hN hp α r₀ ≠ 0 := by
  intro hv0
  have hu := radU_spec hN hp (by linarith : 0 ≤ α)
  set M : ℝ := radBox p (max 1 (α ^ p / p))
  have hc_le : c ≤ M := by
    have hM1 : (1 : ℝ) < M := by
      dsimp only [M]
      rw [radBox_def]
      have h1 : (0 : ℝ) < p ^ (1 / (p - 2)) := Real.rpow_pos_of_pos (by linarith) _
      linarith [le_max_left (p ^ (1 / (p - 2))) (Real.sqrt (2 * max 1 (α ^ p / p)))]
    rcases hc with rfl | rfl <;> linarith
  have hg_c : gExt p c = 0 := by
    rcases hc with rfl | rfl
    · rw [gExt_of_nonneg le_rfl, Real.zero_rpow (by linarith : p - 1 ≠ 0), sub_self]
    · rw [gExt_of_nonneg zero_le_one, Real.one_rpow, sub_self]
  have h0 : radU N hN hp α 0 = c :=
    eq_const_at_zero_of_point hN hr₀ (gLipConst_pos hp)
      (H := fun _ y ↦ gExt p y)
      hu.2.2.1 hu.2.2.2.1 hu_c hv0
      (fun r hr ↦ by
        rw [← sub_zero (gExt p (radU N hN hp α r)), ← hg_c,
          ← gClamp_eq_gExt (hu.2.2.2.2.1 r hr.1.le).le, ← gClamp_eq_gExt hc_le]
        exact abs_gClamp_sub_le hp _ _)
      hu.2.2.2.2.2.1 hu.2.2.2.2.2.2
  rw [hu.1] at h0
  rcases hc with rfl | rfl <;> linarith

/-! ### Section 2: Trichotomy `(1, ∞) = 𝒩 ⊔ 𝒢 ⊔ 𝒫` and openness -/

/-- Crossing set `𝒩`: parameters `α > 1` whose trajectory hits `0` in finite time. -/
@[expose] def shootNeg (N : ℕ) (hN : 1 ≤ N) {p : ℝ} (hp : 2 < p) : Set ℝ :=
  {α : ℝ | 1 < α ∧ ∃ b : ℝ, 0 < b ∧ (∀ r ∈ Ico 0 b, 0 < radU N hN hp α r) ∧
    radU N hN hp α b = 0}

/-- Turning-up set `𝒫`: parameters `α > 1` whose derivative becomes positive while `u > 0`. -/
@[expose] def shootPos (N : ℕ) (hN : 1 ≤ N) {p : ℝ} (hp : 2 < p) : Set ℝ :=
  {α : ℝ | 1 < α ∧ ∃ r : ℝ, 0 < r ∧ (∀ s ∈ Icc 0 r, 0 < radU N hN hp α s) ∧
    0 < radV N hN hp α r}

/-- Ground-state set `𝒢`: parameters `α > 1` with `u > 0` and `u' < 0` on all of `(0, ∞)`. -/
@[expose] def shootGround (N : ℕ) (hN : 1 ≤ N) {p : ℝ} (hp : 2 < p) : Set ℝ :=
  {α : ℝ | 1 < α ∧ ∀ r : ℝ, 0 < r → 0 < radU N hN hp α r ∧ radV N hN hp α r < 0}

@[simp]
lemma zero_notMem_shootGround {N : ℕ} (hN : 1 ≤ N) {p : ℝ} (hp : 2 < p) :
    (0 : ℝ) ∉ shootGround N hN hp :=
  fun h ↦ by linarith [h.1]

/-- For `α > 1`, `radV` is strictly negative on a small initial interval `(0, ε)`. -/
private lemma radV_neg_near_zero {N : ℕ} (hN : 1 ≤ N) {p α : ℝ} (hp : 2 < p) (hα : 1 < α) :
    ∃ ε : ℝ, 0 < ε ∧
      ∀ r ∈ Ioc 0 ε, 1 < radU N hN hp α r ∧ radV N hN hp α r < 0 := by
  have hu := radU_spec hN hp (by linarith : 0 ≤ α)
  have hnhds := (hu.2.2.1.continuousAt (x := 0)).tendsto.eventually
    (Ioi_mem_nhds (show 1 < radU N hN hp α 0 by rwa [hu.1]))
  rw [Metric.eventually_nhds_iff] at hnhds
  obtain ⟨δ, hδ, hball⟩ := hnhds
  refine ⟨δ / 2, half_pos hδ, fun r hr ↦ ?_⟩
  have hu_gt1 : ∀ t ∈ Icc 0 r, 1 < radU N hN hp α t := fun t ht ↦
    hball (by rw [Real.dist_eq, sub_zero, abs_of_nonneg ht.1]; linarith [ht.2, hr.2])
  refine ⟨hu_gt1 r ⟨hr.1.le, le_rfl⟩, ?_⟩
  have hw_deriv : ∀ t ∈ Ioo 0 r,
      HasDerivAt (fun s : ℝ ↦ s ^ (N - 1) * radV N hN hp α s)
        (t ^ (N - 1) * gExt p (radU N hN hp α t)) t := by
    intro t ht
    have hpow : HasDerivAt (fun s : ℝ ↦ s ^ (N - 1))
        (((N - 1 : ℕ) : ℝ) * t ^ (N - 1 - 1)) t := by
      simpa using hasDerivAt_pow (N - 1) t
    convert hpow.mul (hu.2.2.2.2.2.2 t ht.1) using 1
    have hcast : ((N - 1 : ℕ) : ℝ) = (N : ℝ) - 1 := by rw [Nat.cast_sub hN, Nat.cast_one]
    rw [hcast]
    rcases N with _ | _ | m
    · omega
    · simp
    · have hsub1 : m + 2 - 1 = m + 1 := rfl
      have hsub2 : m + 1 - 1 = m := rfl
      simp only [hsub1, hsub2]
      field_simp [ht.1.ne']
      ring
  have hw_cont : ContinuousOn (fun s : ℝ ↦ s ^ (N - 1) * radV N hN hp α s) (Icc 0 r) :=
    ((continuous_id.pow (N - 1)).mul hu.2.2.2.1).continuousOn
  have hg_cont :
      ContinuousOn (fun t : ℝ ↦ t ^ (N - 1) * gExt p (radU N hN hp α t)) (Icc 0 r) :=
    ((continuous_id.pow (N - 1)).mul ((continuous_gExt hp).comp hu.2.2.1)).continuousOn
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hr.1.le hw_cont hw_deriv
    (hg_cont.intervalIntegrable_of_Icc hr.1.le)
  rw [hu.2.1, mul_zero, sub_zero] at hftc
  have hint_neg : ∫ t in (0 : ℝ)..r, t ^ (N - 1) * gExt p (radU N hN hp α t) < 0 := by
    have hneg_fn : ∀ t ∈ Ioo 0 r,
        t ^ (N - 1) * gExt p (radU N hN hp α t) < 0 := fun t ht ↦ by
      have hu1 := hu_gt1 t ⟨ht.1.le, ht.2.le⟩
      have hg_neg : gExt p (radU N hN hp α t) < 0 := by
        rw [gExt_of_nonneg (by linarith)]
        have hpow : radU N hN hp α t < (radU N hN hp α t) ^ (p - 1) := by
          have h1 : (radU N hN hp α t) ^ (1 : ℝ) < (radU N hN hp α t) ^ (p - 1) :=
            Real.rpow_lt_rpow_of_exponent_lt hu1 (by linarith)
          simpa using h1
        linarith
      exact mul_neg_of_pos_of_neg (pow_pos ht.1 _) hg_neg
    have hle0 : ∀ t ∈ Icc 0 r, t ^ (N - 1) * gExt p (radU N hN hp α t) ≤ 0 := fun t ht ↦ by
      rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
      · rcases N with _ | _ | m
        · omega
        · simp only [Nat.sub_self, pow_zero, one_mul, hu.1]
          rw [gExt_of_nonneg (by linarith)]
          have h1 : α ^ (1 : ℝ) < α ^ (p - 1) :=
            Real.rpow_lt_rpow_of_exponent_lt hα (by linarith)
          simp only [Real.rpow_one] at h1
          linarith
        · simp [zero_pow (by omega : m + 1 ≠ 0)]
      · rcases eq_or_lt_of_le ht.2 with htr | ht_lt
        · rw [htr]
          have hu1 := hu_gt1 r ⟨hr.1.le, le_rfl⟩
          rw [gExt_of_nonneg (by linarith)]
          have h1 : (radU N hN hp α r) ^ (1 : ℝ) < (radU N hN hp α r) ^ (p - 1) :=
            Real.rpow_lt_rpow_of_exponent_lt hu1 (by linarith)
          simp only [Real.rpow_one] at h1
          exact mul_nonpos_of_nonneg_of_nonpos (pow_nonneg hr.1.le _) (by linarith)
        · exact (hneg_fn t ⟨ht_pos, ht_lt⟩).le
    have hneg_pos := intervalIntegral.integral_pos hr.1
      (ContinuousOn.neg hg_cont) (fun t ht ↦ neg_nonneg.mpr (hle0 t ⟨ht.1.le, ht.2⟩))
      ⟨r / 2, ⟨(half_pos hr.1).le, (half_lt_self hr.1).le⟩,
        neg_pos.mpr (hneg_fn (r / 2) ⟨half_pos hr.1, half_lt_self hr.1⟩)⟩
    change 0 < ∫ x in (0 : ℝ)..r, -(x ^ (N - 1) * gExt p (radU N hN hp α x)) at hneg_pos
    rw [intervalIntegral.integral_neg] at hneg_pos
    linarith
  rw [hftc] at hint_neg
  exact neg_of_mul_neg_right hint_neg (pow_nonneg hr.1.le _)

/-- If `u > 0` on `[0, T]` and `radV α r₀ = 0` at some `r₀ ∈ (0, T]` with `radV α < 0` on
`(0, r₀)`, then `0 < radU α r₀ < 1` and `radV α` becomes strictly positive past `r₀`. -/
private lemma first_zero_radV_turns_up {N : ℕ} (hN : 1 ≤ N) {p α r₀ : ℝ} (hp : 2 < p)
    (hα : 1 < α) (hr₀ : 0 < r₀) (hpos : ∀ r ∈ Icc 0 r₀, 0 < radU N hN hp α r)
    (hneg : ∀ r ∈ Ioo 0 r₀, radV N hN hp α r < 0) (hv0 : radV N hN hp α r₀ = 0) :
    radU N hN hp α r₀ < 1 ∧ radEnergy p (radU N hN hp α r₀) (radV N hN hp α r₀) < 0 ∧
    α ∈ shootPos N hN hp := by
  have hu := radU_spec hN hp (by linarith : 0 ≤ α)
  have hu_pos0 : 0 < radU N hN hp α r₀ := hpos r₀ ⟨hr₀.le, le_rfl⟩
  have hu_ne1 : radU N hN hp α r₀ ≠ 1 := fun h1 ↦
    radV_ne_zero_of_radU_eq_zero_or_one hN hp hα hr₀ (Or.inr rfl) h1 hv0
  have hu_lt1 : radU N hN hp α r₀ < 1 := by
    by_contra hge
    push Not at hge
    have hgt1 : 1 < radU N hN hp α r₀ := lt_of_le_of_ne hge hu_ne1.symm
    have hvd := hu.2.2.2.2.2.2 r₀ hr₀
    rw [hv0, mul_zero, zero_add, gExt_of_nonneg hu_pos0.le] at hvd
    have hg_neg : radU N hN hp α r₀ - (radU N hN hp α r₀) ^ (p - 1) < 0 := by
      have h1 : (radU N hN hp α r₀) ^ (1 : ℝ) < (radU N hN hp α r₀) ^ (p - 1) :=
        Real.rpow_lt_rpow_of_exponent_lt hgt1 (by linarith)
      simp only [Real.rpow_one] at h1
      linarith
    have hev := hvd.tendsto_slope_zero_left.eventually (Iio_mem_nhds hg_neg)
    rw [eventually_nhdsWithin_iff] at hev
    rw [Metric.eventually_nhds_iff] at hev
    obtain ⟨δ, hδ, hball⟩ := hev
    set t : ℝ := -(min (r₀ / 2) (δ / 2))
    have ht_neg : t < 0 := neg_lt_zero.mpr (lt_min (half_pos hr₀) (half_pos hδ))
    have ht_ball : dist t 0 < δ := by
      rw [Real.dist_eq, sub_zero, abs_neg, abs_of_pos (lt_min (half_pos hr₀) (half_pos hδ))]
      linarith [min_le_right (r₀ / 2) (δ / 2)]
    have hslope := hball ht_ball ht_neg
    simp only [hv0, sub_zero, smul_eq_mul, inv_mul_eq_div] at hslope
    have hrt_mem : r₀ + t ∈ Ioo 0 r₀ :=
      ⟨by linarith [min_le_left (r₀ / 2) (δ / 2)], by linarith⟩
    have hv_neg := hneg (r₀ + t) hrt_mem
    have hdiv_pos : 0 < radV N hN hp α (r₀ + t) / t := div_pos_of_neg_of_neg hv_neg ht_neg
    linarith
  have hE_neg : radEnergy p (radU N hN hp α r₀) (radV N hN hp α r₀) < 0 := by
    rw [radEnergy_def]
    rw [hv0, max_eq_right hu_pos0.le]
    have hup_lt : (radU N hN hp α r₀) ^ p < (radU N hN hp α r₀) ^ 2 := by
      have h1 : (radU N hN hp α r₀) ^ p < (radU N hN hp α r₀) ^ (2 : ℝ) :=
        Real.rpow_lt_rpow_of_exponent_gt hu_pos0 hu_lt1 hp
      simpa [Real.rpow_two] using h1
    have hdiv_lt : (radU N hN hp α r₀) ^ p / p < (radU N hN hp α r₀) ^ 2 / 2 := by
      have h1 : (radU N hN hp α r₀) ^ p / p < (radU N hN hp α r₀) ^ 2 / p :=
        div_lt_div_of_pos_right hup_lt (by linarith)
      have h2 : (radU N hN hp α r₀) ^ 2 / p ≤ (radU N hN hp α r₀) ^ 2 / 2 :=
        div_le_div_of_nonneg_left (sq_nonneg _) zero_lt_two hp.le
      linarith
    linarith
  -- Since `v'(r₀) = gExt p (u r₀) > 0`, `v(r₀ + t) > 0` for small `t > 0`.
  have hvd := hu.2.2.2.2.2.2 r₀ hr₀
  rw [hv0, mul_zero, zero_add, gExt_of_nonneg hu_pos0.le] at hvd
  have hg_pos : 0 < radU N hN hp α r₀ - (radU N hN hp α r₀) ^ (p - 1) := by
    have h1 : (radU N hN hp α r₀) ^ (p - 1) < (radU N hN hp α r₀) ^ (1 : ℝ) :=
      Real.rpow_lt_rpow_of_exponent_gt hu_pos0 hu_lt1 (by linarith)
    simp only [Real.rpow_one] at h1
    linarith
  have hev_v := hvd.tendsto_slope_zero_right.eventually (Ioi_mem_nhds hg_pos)
  have hev_u := (hu.2.2.1.continuousAt (x := r₀)).tendsto.eventually (Ioi_mem_nhds hu_pos0)
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev_v
  rw [Metric.eventually_nhds_iff] at hev_u
  obtain ⟨δ₁, hδ₁, hv_ball⟩ := hev_v
  obtain ⟨δ₂, hδ₂, hu_ball⟩ := hev_u
  set t : ℝ := min (δ₁ / 2) (δ₂ / 2)
  have ht_pos : 0 < t := lt_min (half_pos hδ₁) (half_pos hδ₂)
  have ht_lt1 : t < δ₁ := by
    have : t ≤ δ₁ / 2 := min_le_left _ _
    linarith
  have hv_t : 0 < radV N hN hp α (r₀ + t) := by
    have hs := hv_ball (by rw [Real.dist_eq, sub_zero, abs_of_pos ht_pos]; exact ht_lt1) ht_pos
    simp only [hv0, sub_zero, smul_eq_mul, inv_mul_eq_div] at hs
    have hmul := mul_pos hs ht_pos
    rwa [div_mul_cancel₀ _ ht_pos.ne'] at hmul
  have hu_on : ∀ s ∈ Icc 0 (r₀ + t), 0 < radU N hN hp α s := fun s hs ↦ by
    by_cases hle : s ≤ r₀
    · exact hpos s ⟨hs.1, hle⟩
    · push Not at hle
      have ht_le2 : t ≤ δ₂ / 2 := min_le_right _ _
      exact hu_ball (by
        rw [Real.dist_eq, abs_of_nonneg (by linarith)]
        linarith [hs.2])
  exact ⟨hu_lt1, hE_neg, hα, r₀ + t, by linarith, hu_on, hv_t⟩

/-- For any `α ∈ 𝒩` with first zero `b > 0`, `radV α < 0` on all of `(0, b]`. -/
lemma radV_neg_on_crossing {N : ℕ} (hN : 1 ≤ N) {p α b : ℝ} (hp : 2 < p)
    (hα : 1 < α) (hb : 0 < b) (hpos : ∀ r ∈ Ico 0 b, 0 < radU N hN hp α r)
    (hub : radU N hN hp α b = 0) : ∀ r ∈ Ioc 0 b, radV N hN hp α r < 0 := by
  have hu := radU_spec hN hp (by linarith : 0 ≤ α)
  -- First show `radV < 0` on `(0, b)`.
  have hneg_open : ∀ r ∈ Ioo 0 b, radV N hN hp α r < 0 := by
    by_contra hnot
    push Not at hnot
    obtain ⟨ε, hε, hε_neg⟩ := radV_neg_near_zero hN hp hα
    set S : Set ℝ := {r : ℝ | r ∈ Icc 0 b ∧ 0 < r ∧ 0 ≤ radV N hN hp α r}
    have hS_ne : S.Nonempty := by
      obtain ⟨r, hr, hge⟩ := hnot
      exact ⟨r, ⟨hr.1.le, hr.2.le⟩, hr.1, hge⟩
    have hS_bdd : BddBelow S := ⟨0, fun r hr ↦ hr.1.1⟩
    set r₀ : ℝ := sInf S
    have hr₀_ge : min ε b ≤ r₀ := by
      refine le_csInf hS_ne fun r hr ↦ ?_
      by_contra hlt
      push Not at hlt
      have h1 : r ≤ ε := (lt_of_lt_of_le hlt (min_le_left _ _)).le
      linarith [(hε_neg r ⟨hr.2.1, h1⟩).2, hr.2.2]
    have hr₀_pos : 0 < r₀ := lt_of_lt_of_le (lt_min hε hb) hr₀_ge
    have hr₀_le : r₀ ≤ b := by
      obtain ⟨r, hr, hge⟩ := hnot
      exact (csInf_le hS_bdd ⟨⟨hr.1.le, hr.2.le⟩, hr.1, hge⟩).trans hr.2.le
    have hr₀_lt : r₀ < b := by
      obtain ⟨r, hr, hge⟩ := hnot
      exact lt_of_le_of_lt (csInf_le hS_bdd ⟨⟨hr.1.le, hr.2.le⟩, hr.1, hge⟩) hr.2
    have hv_neg_before : ∀ r ∈ Ioo 0 r₀, radV N hN hp α r < 0 := fun r hr ↦ by
      by_contra hge
      push Not at hge
      have hle : r₀ ≤ r := csInf_le hS_bdd ⟨⟨hr.1.le, hr.2.le.trans hr₀_le⟩, hr.1, hge⟩
      linarith [hr.2]
    have hv₀ : radV N hN hp α r₀ = 0 := by
      have hge0 : 0 ≤ radV N hN hp α r₀ := by
        have hS_closed : IsClosed {r : ℝ | r ∈ Icc (min ε b) b ∧ 0 ≤ radV N hN hp α r} :=
          isClosed_Icc.inter (isClosed_le continuous_const hu.2.2.2.1)
        have hS_eq : S = {r : ℝ | r ∈ Icc (min ε b) b ∧ 0 ≤ radV N hN hp α r} := by
          ext r
          simp only [S, mem_ofPred_eq, mem_Icc]
          constructor
          · rintro ⟨⟨_, hrb⟩, hr_pos, hv_ge⟩
            refine ⟨⟨?_, hrb⟩, hv_ge⟩
            by_contra hlt
            push Not at hlt
            linarith [(hε_neg r ⟨hr_pos, (lt_of_lt_of_le hlt (min_le_left _ _)).le⟩).2]
          · rintro ⟨⟨hge_m, hrb⟩, hv_ge⟩
            have hr_pos : 0 < r := lt_of_lt_of_le (lt_min hε hb) hge_m
            exact ⟨⟨hr_pos.le, hrb⟩, hr_pos, hv_ge⟩
        have hmem : r₀ ∈ {r : ℝ | r ∈ Icc (min ε b) b ∧ 0 ≤ radV N hN hp α r} := by
          dsimp only [r₀]; rw [hS_eq]
          exact hS_closed.csInf_mem (hS_eq ▸ hS_ne) (hS_eq ▸ hS_bdd)
        exact hmem.2
      have hle0 : radV N hN hp α r₀ ≤ 0 := by
        have hten : Tendsto (radV N hN hp α) (𝓝[<] r₀) (𝓝 (radV N hN hp α r₀)) :=
          hu.2.2.2.1.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
        refine le_of_tendsto hten ?_
        filter_upwards [Ioo_mem_nhdsLT hr₀_pos] with r hr
        exact (hv_neg_before r hr).le
      linarith
    have hE_neg := (first_zero_radV_turns_up hN hp hα hr₀_pos
      (fun r hr ↦ hpos r ⟨hr.1, lt_of_le_of_lt hr.2 hr₀_lt⟩) hv_neg_before hv₀).2.1
    have hE_mono := radEnergy_antitone hN hp hr₀_pos.le hr₀_le
      hu.2.2.1.continuousOn hu.2.2.2.1.continuousOn
      (fun r hr ↦ hu.2.2.2.2.2.1 r (lt_trans hr₀_pos hr.1))
      (fun r hr ↦ hu.2.2.2.2.2.2 r (lt_trans hr₀_pos hr.1))
    have hEb_nn : 0 ≤ radEnergy p (radU N hN hp α b) (radV N hN hp α b) := by
      rw [radEnergy_def]
      rw [hub, max_self, Real.zero_rpow (by linarith : p ≠ 0), zero_div, zero_pow two_ne_zero]
      nlinarith [sq_nonneg (radV N hN hp α b)]
    linarith
  intro r hr
  rcases eq_or_lt_of_le hr.2 with hrb | hlt
  · rw [hrb]
    have hle0 : radV N hN hp α b ≤ 0 := by
      have hten : Tendsto (radV N hN hp α) (𝓝[<] b) (𝓝 (radV N hN hp α b)) :=
        hu.2.2.2.1.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      refine le_of_tendsto hten ?_
      filter_upwards [Ioo_mem_nhdsLT hb] with t ht
      exact (hneg_open t ht).le
    exact lt_of_le_of_ne hle0
      (radV_ne_zero_of_radU_eq_zero_or_one hN hp hα hb (Or.inl rfl) hub)
  · exact hneg_open r ⟨hr.1, hlt⟩

/-- If `α > 1` and `radU α` becomes nonpositive at some `R ≥ 0`, then `α ∈ shootNeg`. -/
lemma mem_shootNeg_of_exists_nonpos {N : ℕ} (hN : 1 ≤ N) {p α R : ℝ} (hp : 2 < p)
    (hα : 1 < α) (hR : 0 ≤ R) (huR : radU N hN hp α R ≤ 0) :
    α ∈ shootNeg N hN hp := by
  have hu := radU_spec hN hp (by linarith : 0 ≤ α)
  set S : Set ℝ := {t : ℝ | 0 ≤ t ∧ radU N hN hp α t ≤ 0}
  have hS_ne : S.Nonempty := ⟨R, hR, huR⟩
  have hS_bdd : BddBelow S := ⟨0, fun t ht ↦ ht.1⟩
  have hS_closed : IsClosed S := isClosed_Ici.inter (isClosed_le hu.2.2.1 continuous_const)
  set b : ℝ := sInf S
  have hb_mem : b ∈ S := hS_closed.csInf_mem hS_ne hS_bdd
  have hb_pos : 0 < b := by
    rcases eq_or_lt_of_le hb_mem.1 with h0 | hpos_b
    · linarith [hb_mem.2, h0 ▸ hu.1]
    · exact hpos_b
  have hpos_lt : ∀ t ∈ Ico 0 b, 0 < radU N hN hp α t := fun t ht ↦ by
    by_contra hle
    push Not at hle
    have hbt : b ≤ t := csInf_le hS_bdd ⟨ht.1, hle⟩
    linarith [ht.2]
  have hub : radU N hN hp α b = 0 := by
    have hge : 0 ≤ radU N hN hp α b := by
      have hten : Tendsto (radU N hN hp α) (𝓝[<] b) (𝓝 (radU N hN hp α b)) :=
        hu.2.2.1.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      refine ge_of_tendsto hten ?_
      filter_upwards [Ioo_mem_nhdsLT hb_pos] with t ht
      exact (hpos_lt t ⟨ht.1.le, ht.2⟩).le
    linarith [hb_mem.2]
  exact ⟨hα, b, hb_pos, hpos_lt, hub⟩

/-- Disjointness and exhaustiveness of the shooting trichotomy `(1, ∞) = 𝒩 ⊔ 𝒢 ⊔ 𝒫`. -/
theorem shoot_trichotomy {N : ℕ} (hN : 1 ≤ N) {p α : ℝ} (hp : 2 < p) (hα : 1 < α) :
    (α ∈ shootNeg N hN hp ∨ α ∈ shootGround N hN hp ∨ α ∈ shootPos N hN hp) ∧
    Disjoint (shootNeg N hN hp) (shootPos N hN hp) ∧
    Disjoint (shootNeg N hN hp) (shootGround N hN hp) ∧
    Disjoint (shootGround N hN hp) (shootPos N hN hp) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · by_cases hneg : α ∈ shootNeg N hN hp
    · exact Or.inl hneg
    · by_cases hpos : α ∈ shootPos N hN hp
      · exact Or.inr (Or.inr hpos)
      · right; left
        refine ⟨hα, fun r hr ↦ ?_⟩
        have hu := radU_spec hN hp (by linarith : 0 ≤ α)
        have hu_pos_all : ∀ t : ℝ, 0 ≤ t → 0 < radU N hN hp α t := fun t ht ↦ by
          by_contra hle
          push Not at hle
          exact hneg (mem_shootNeg_of_exists_nonpos hN hp hα ht hle)
        refine ⟨hu_pos_all r hr.le, ?_⟩
        by_contra hv_ge
        push Not at hv_ge
        obtain ⟨ε, hε, hε_neg⟩ := radV_neg_near_zero hN hp hα
        set S : Set ℝ := {t : ℝ | ε ≤ t ∧ 0 ≤ radV N hN hp α t}
        have hr_ge : ε ≤ r := by
          by_contra hlt
          push Not at hlt
          linarith [(hε_neg r ⟨hr, hlt.le⟩).2]
        have hS_ne : S.Nonempty := ⟨r, hr_ge, hv_ge⟩
        have hS_bdd : BddBelow S := ⟨ε, fun t ht ↦ ht.1⟩
        have hS_closed : IsClosed S := isClosed_Ici.inter (isClosed_le continuous_const hu.2.2.2.1)
        set r₀ : ℝ := sInf S
        have hr₀_mem : r₀ ∈ S := hS_closed.csInf_mem hS_ne hS_bdd
        have hr₀_pos : 0 < r₀ := lt_of_lt_of_le hε hr₀_mem.1
        have hv_before : ∀ t ∈ Ioo 0 r₀, radV N hN hp α t < 0 := fun t ht ↦ by
          by_cases hte : t ≤ ε
          · exact (hε_neg t ⟨ht.1, hte⟩).2
          · push Not at hte
            by_contra hge
            push Not at hge
            have hr0_le : r₀ ≤ t := csInf_le hS_bdd ⟨hte.le, hge⟩
            linarith [ht.2]
        have hv₀ : radV N hN hp α r₀ = 0 := by
          have hle0 : radV N hN hp α r₀ ≤ 0 := by
            have hten : Tendsto (radV N hN hp α) (𝓝[<] r₀) (𝓝 (radV N hN hp α r₀)) :=
              hu.2.2.2.1.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
            refine le_of_tendsto hten ?_
            filter_upwards [Ioo_mem_nhdsLT hr₀_pos] with t ht
            exact (hv_before t ht).le
          linarith [hr₀_mem.2]
        exact hpos (first_zero_radV_turns_up hN hp hα hr₀_pos
          (fun t ht ↦ hu_pos_all t ht.1) hv_before hv₀).2.2
  · rw [Set.disjoint_left]
    intro β ⟨hβ, b, hb, hpos_b, hub⟩ ⟨_, r, hr, hpos_r, hv_r⟩
    have hv_neg := radV_neg_on_crossing hN hp hβ hb hpos_b hub
    by_cases hle : r ≤ b
    · linarith [hv_neg r ⟨hr, hle⟩]
    · push Not at hle
      linarith [hpos_r b ⟨hb.le, hle.le⟩, hub]
  · rw [Set.disjoint_left]
    intro β ⟨_, b, hb, _, hub⟩ ⟨_, hg⟩
    linarith [(hg b hb).1, hub]
  · rw [Set.disjoint_left]
    intro β ⟨_, hg⟩ ⟨_, r, hr, _, hv⟩
    linarith [(hg r hr).2, hv]

/-- The crossing set `𝒩` is open. -/
theorem isOpen_shootNeg {N : ℕ} (hN : 1 ≤ N) {p : ℝ} (hp : 2 < p) :
    IsOpen (shootNeg N hN hp) := by
  rw [isOpen_iff_mem_nhds]
  intro α ⟨hα, b, hb, hpos_b, hub⟩
  have hu := radU_spec hN hp (by linarith : 0 ≤ α)
  have hvb_neg : radV N hN hp α b < 0 :=
    radV_neg_on_crossing hN hp hα hb hpos_b hub b ⟨hb, le_rfl⟩
  -- Since `u'(b) < 0`, `u(b + η) < 0` for some `η > 0`.
  have hev := (hu.2.2.2.2.2.1 b hb).tendsto_slope_zero_right.eventually (Iio_mem_nhds hvb_neg)
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
  obtain ⟨δ₁, hδ₁, hball⟩ := hev
  set η : ℝ := δ₁ / 2
  have hη : 0 < η := half_pos hδ₁
  have hη_lt : η < δ₁ := half_lt_self hδ₁
  have hu_bη : radU N hN hp α (b + η) < 0 := by
    have hs := hball (by rw [Real.dist_eq, sub_zero, abs_of_pos hη]; exact hη_lt) hη
    simp only [hub, sub_zero, smul_eq_mul, inv_mul_eq_div] at hs
    have hmul := mul_neg_of_neg_of_pos hs hη
    rwa [div_mul_cancel₀ _ hη.ne'] at hmul
  set R : ℝ := b + η
  obtain ⟨C, hC_pos, hC⟩ :=
    radU_lipschitz_in_alpha hN hp (A := α + 1) (by linarith : 0 < R)
  set δ : ℝ := min (min (α - 1) 1) ((-radU N hN hp α R) / (2 * C))
  have hδ : 0 < δ :=
    lt_min (lt_min (by linarith) zero_lt_one) (div_pos (by linarith [hu_bη]) (by positivity))
  refine Metric.mem_nhds_iff.mpr ⟨δ, hδ, fun β hβ ↦ ?_⟩
  rw [Metric.mem_ball, Real.dist_eq] at hβ
  have hβ_gt1 : 1 < β := by
    have hlt := lt_of_lt_of_le hβ ((min_le_left _ _).trans (min_le_left _ _))
    linarith [(abs_lt.mp hlt).1]
  have hβ_mem : β ∈ Icc (0 : ℝ) (α + 1) := by
    have hlt := lt_of_lt_of_le hβ ((min_le_left _ _).trans (min_le_right _ _))
    exact ⟨by linarith, by linarith [(abs_lt.mp hlt).2]⟩
  have hdiff := (hC β hβ_mem α ⟨by linarith, by linarith⟩ R ⟨by linarith, le_rfl⟩).1
  have hlt2 : |β - α| < (-radU N hN hp α R) / (2 * C) := lt_of_lt_of_le hβ (min_le_right _ _)
  have hC_lt : C * |β - α| < -radU N hN hp α R / 2 := by
    have := (lt_div_iff₀' (by positivity : 0 < 2 * C)).mp hlt2
    linarith
  have huβ_neg : radU N hN hp β R < 0 := by
    have := (abs_le.mp hdiff).2
    linarith
  exact mem_shootNeg_of_exists_nonpos hN hp hβ_gt1 (by linarith) huβ_neg.le

/-- The turning-up set `𝒫` is open. -/
theorem isOpen_shootPos {N : ℕ} (hN : 1 ≤ N) {p : ℝ} (hp : 2 < p) :
    IsOpen (shootPos N hN hp) := by
  rw [isOpen_iff_mem_nhds]
  intro α ⟨hα, r, hr, hpos_r, hvr⟩
  have hu := radU_spec hN hp (by linarith : 0 ≤ α)
  obtain ⟨r_min, hr_min_mem, hr_min⟩ :=
    isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hr.le) (hu.2.2.1.continuousOn (s := Icc 0 r))
  set m : ℝ := min (radU N hN hp α r_min) (radV N hN hp α r)
  have hm : 0 < m := lt_min (hpos_r r_min hr_min_mem) hvr
  obtain ⟨C, hC_pos, hC⟩ := radU_lipschitz_in_alpha hN hp (A := α + 1) hr
  set δ : ℝ := min (min (α - 1) 1) (m / (2 * C))
  have hδ : 0 < δ := lt_min (lt_min (by linarith) zero_lt_one) (by positivity)
  refine Metric.mem_nhds_iff.mpr ⟨δ, hδ, fun β hβ ↦ ?_⟩
  rw [Metric.mem_ball, Real.dist_eq] at hβ
  have hβ_gt1 : 1 < β := by
    have hlt := lt_of_lt_of_le hβ ((min_le_left _ _).trans (min_le_left _ _))
    linarith [(abs_lt.mp hlt).1]
  have hβ_mem : β ∈ Icc (0 : ℝ) (α + 1) := by
    have hlt := lt_of_lt_of_le hβ ((min_le_left _ _).trans (min_le_right _ _))
    exact ⟨by linarith, by linarith [(abs_lt.mp hlt).2]⟩
  have hC_lt : C * |β - α| < m / 2 := by
    have hlt := lt_of_lt_of_le hβ (min_le_right _ _)
    have := (lt_div_iff₀' (by positivity : 0 < 2 * C)).mp hlt
    linarith
  refine ⟨hβ_gt1, r, hr, fun s hs ↦ ?_, ?_⟩
  · have hd := (hC β hβ_mem α ⟨by linarith, by linarith⟩ s hs).1
    have h1 := (abs_le.mp hd).1
    have h2 : m ≤ radU N hN hp α s := (min_le_left _ _).trans (hr_min hs)
    linarith
  · have hd := (hC β hβ_mem α ⟨by linarith, by linarith⟩ r ⟨hr.le, le_rfl⟩).2
    have h1 := (abs_le.mp hd).1
    have h2 : m ≤ radV N hN hp α r := min_le_right _ _
    linarith

/-! ### Section 3: Decay and exponential bounds for ground-state parameters `α ∈ 𝒢` -/

/-- For every `α ∈ 𝒢`, `radU α r → 0` as `r → ∞` and both `radU α` and `radV α` decay like
`O(exp (-r / 2))`. -/
theorem radU_exp_decay_of_mem_shootGround {N : ℕ} (hN : 1 ≤ N) {p α : ℝ} (hp : 2 < p)
    (hα : α ∈ shootGround N hN hp) :
    Tendsto (radU N hN hp α) atTop (𝓝 0) ∧
    ∃ C : ℝ, 0 < C ∧ ∀ r : ℝ, 1 ≤ r →
      radU N hN hp α r ≤ C * Real.exp (-r / 2) ∧
      |radV N hN hp α r| ≤ C * Real.exp (-r / 2) := by
  have hu := radU_spec hN hp (by linarith [hα.1] : 0 ≤ α)
  have hu_pos : ∀ r : ℝ, 0 ≤ r → 0 < radU N hN hp α r := fun r hr ↦ by
    rcases eq_or_lt_of_le hr with rfl | hpos
    · rw [hu.1]; linarith [hα.1]
    · exact (hα.2 r hpos).1
  have hu_anti : StrictAntiOn (radU N hN hp α) (Ici 0) :=
    strictAntiOn_of_deriv_neg (convex_Ici 0) hu.2.2.1.continuousOn fun r hr ↦ by
      rw [interior_Ici] at hr
      rw [(hu.2.2.2.2.2.1 r hr).deriv]
      exact (hα.2 r hr).2
  -- Monotone limit `L = inf_{r ≥ 0} u(r) ≥ 0`.
  set L : ℝ := sInf (radU N hN hp α '' Ici 0)
  have hS_bdd : BddBelow (radU N hN hp α '' Ici 0) :=
    ⟨0, by rintro _ ⟨r, hr, rfl⟩; exact (hu_pos r hr).le⟩
  have hS_ne : (radU N hN hp α '' Ici 0).Nonempty := ⟨radU N hN hp α 0, 0, le_rfl, rfl⟩
  have hL_nn : 0 ≤ L := le_csInf hS_ne (by rintro _ ⟨r, hr, rfl⟩; exact (hu_pos r hr).le)
  have hL_le : ∀ r : ℝ, 0 ≤ r → L ≤ radU N hN hp α r :=
    fun r hr ↦ csInf_le hS_bdd ⟨r, hr, rfl⟩
  have hten_L : Tendsto (radU N hN hp α) atTop (𝓝 L) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨_, ⟨R, hR_nn, rfl⟩, hR_lt⟩ := Real.lt_sInf_add_pos hS_ne hε
    refine ⟨R, fun r hr ↦ ?_⟩
    have hle : radU N hN hp α r ≤ radU N hN hp α R := hu_anti.antitoneOn hR_nn (hR_nn.trans hr) hr
    have hge : L ≤ radU N hN hp α r := hL_le r (hR_nn.trans hr)
    rw [Real.dist_eq, abs_of_nonneg (by linarith)]
    linarith
  -- Helper: `(r^(N - 1) * v r)' = r^(N - 1) * gExt p (u r)` for `r > 0`.
  have hrN_v_deriv : ∀ r : ℝ, 0 < r →
      HasDerivAt (fun s : ℝ ↦ s ^ (N - 1) * radV N hN hp α s)
        (r ^ (N - 1) * gExt p (radU N hN hp α r)) r := by
    intro r hr
    have hpow : HasDerivAt (fun s : ℝ ↦ s ^ (N - 1)) (((N - 1 : ℕ) : ℝ) * r ^ (N - 1 - 1)) r := by
      simpa using hasDerivAt_pow (N - 1) r
    convert hpow.mul (hu.2.2.2.2.2.2 r hr) using 1
    have hcast : ((N - 1 : ℕ) : ℝ) = (N : ℝ) - 1 := by rw [Nat.cast_sub hN, Nat.cast_one]
    rw [hcast]
    rcases N with _ | _ | m
    · omega
    · simp
    · have hsub1 : m + 2 - 1 = m + 1 := rfl
      have hsub2 : m + 1 - 1 = m := rfl
      simp only [hsub1, hsub2]; field_simp [hr.ne']; ring
  -- Step 1: Rule out `L ≥ 1`.
  have hL_lt1 : L < 1 := by
    by_contra hge1
    push Not at hge1
    have hu_gt1 : ∀ r : ℝ, 0 ≤ r → 1 < radU N hN hp α r := fun r hr ↦ by
      have hgt : L < radU N hN hp α r := by
        have hlt := hu_anti hr (by linarith : 0 ≤ r + 1) (by linarith : r < r + 1)
        linarith [hL_le (r + 1) (by linarith)]
      linarith
    -- For all `t ≥ 1`, `t - t^(p - 1) ≤ -(p - 2) * (t - 1)`.
    have hconv : ∀ t : ℝ, 1 ≤ t → gExt p t ≤ -(p - 2) * (t - 1) := by
      intro t ht
      rw [gExt_of_nonneg (by linarith)]
      set φ : ℝ → ℝ := fun s ↦ s ^ (p - 1) - s - (p - 2) * (s - 1)
      have hφ_deriv : ∀ s ∈ Ici (1 : ℝ),
          HasDerivAt φ ((p - 1) * (s ^ (p - 2) - 1)) s := fun s hs ↦ by
        have hs_pos : 0 < s := lt_of_lt_of_le zero_lt_one hs
        have hr := Real.hasDerivAt_rpow_const (x := s) (p := p - 1) (Or.inl hs_pos.ne')
        rw [show p - 1 - 1 = p - 2 by ring] at hr
        convert (hr.sub (hasDerivAt_id' s)).sub (((hasDerivAt_id' s).sub_const 1).const_mul (p - 2))
          using 1
        ring
      have hmono : MonotoneOn φ (Ici 1) :=
        monotoneOn_of_deriv_nonneg (convex_Ici 1)
          (fun s hs ↦ (hφ_deriv s hs).continuousAt.continuousWithinAt)
          (fun s hs ↦ by
            rw [interior_Ici] at hs
            exact (hφ_deriv s hs.le).differentiableAt.differentiableWithinAt)
          (fun s hs ↦ by
            rw [interior_Ici] at hs
            rw [(hφ_deriv s hs.le).deriv]
            have h1 : (1 : ℝ) ≤ s ^ (p - 2) := Real.one_le_rpow hs.le (by linarith)
            exact mul_nonneg (by linarith) (by linarith))
      have hφ1 : φ 1 = 0 := by simp [φ]
      have hge0 : 0 ≤ φ t := hφ1 ▸ hmono le_rfl ht ht
      dsimp only [φ] at hge0
      linarith
    -- Liouville variable `w(r) = r^k * (u(r) - 1)` with `k = (N - 1) / 2`.
    set k : ℝ := ((N : ℝ) - 1) / 2
    set w : ℝ → ℝ := fun r ↦ r ^ k * (radU N hN hp α r - 1)
    set w' : ℝ → ℝ := fun r ↦
      k * r ^ (k - 1) * (radU N hN hp α r - 1) + r ^ k * radV N hN hp α r
    have hw_pos : ∀ r : ℝ, 1 ≤ r → 0 < w r := fun r hr ↦
      mul_pos (Real.rpow_pos_of_pos (by linarith) _) (by linarith [hu_gt1 r (by linarith)])
    have hw_deriv : ∀ r : ℝ, 0 < r → HasDerivAt w (w' r) r := fun r hr ↦ by
      have hrk := Real.hasDerivAt_rpow_const (x := r) (p := k) (Or.inl hr.ne')
      convert hrk.mul ((hu.2.2.2.2.2.1 r hr).sub_const 1) using 1
    have hw'_deriv : ∀ r : ℝ, 0 < r →
        HasDerivAt w' (r ^ k * (k * (k - 1) / r ^ 2 * (radU N hN hp α r - 1) +
          gExt p (radU N hN hp α r))) r := fun r hr ↦ by
      have hrk1 := Real.hasDerivAt_rpow_const (x := r) (p := k - 1) (Or.inl hr.ne')
      have hrk := Real.hasDerivAt_rpow_const (x := r) (p := k) (Or.inl hr.ne')
      have hd1 := (hrk1.const_mul k).mul ((hu.2.2.2.2.2.1 r hr).sub_const 1)
      have hd2 := hrk.mul (hu.2.2.2.2.2.2 r hr)
      convert hd1.add hd2 using 1
      have hpow1 : r ^ (k - 1) = r ^ k / r := by
        rw [Real.rpow_sub hr, Real.rpow_one]
      have hpow2 : r ^ (k - 1 - 1) = r ^ k / r ^ 2 := by
        rw [show k - 1 - 1 = k - 2 by ring, Real.rpow_sub hr, Real.rpow_two]
      rw [hpow1, hpow2]
      have hN1 : (N : ℝ) - 1 = 2 * k := by dsimp only [k]; ring
      rw [hN1]
      have hr_ne : r ≠ 0 := hr.ne'
      field_simp [hr_ne]
      ring
    set R₁ : ℝ := max 1 (Real.sqrt (2 * |k * (k - 1)| / (p - 2)) + 1)
    have hR₁_ge1 : 1 ≤ R₁ := le_max_left _ _
    have hw''_le : ∀ r : ℝ, R₁ ≤ r →
        deriv w' r ≤ -((p - 2) / 2) * w r := fun r hr ↦ by
      have hr_pos : 0 < r := lt_of_lt_of_le zero_lt_one (hR₁_ge1.trans hr)
      rw [(hw'_deriv r hr_pos).deriv]
      have hR₁_sq : 2 * |k * (k - 1)| / (p - 2) ≤ r ^ 2 := by
        have h1 : Real.sqrt (2 * |k * (k - 1)| / (p - 2)) ≤ r := by
          linarith [le_max_right (1 : ℝ) (Real.sqrt (2 * |k * (k - 1)| / (p - 2)) + 1)]
        have h2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) h1 2
        rwa [Real.sq_sqrt (by positivity)] at h2
      have hcoef : k * (k - 1) / r ^ 2 ≤ (p - 2) / 2 := by
        have h1 : |k * (k - 1)| / r ^ 2 ≤ (p - 2) / 2 := by
          rw [div_le_iff₀ (sq_pos_of_pos hr_pos)]
          have h2 := (div_le_iff₀ (by linarith : 0 < p - 2)).mp hR₁_sq
          linarith
        have h2 : k * (k - 1) / r ^ 2 ≤ |k * (k - 1)| / r ^ 2 :=
          div_le_div_of_nonneg_right (le_abs_self _) (sq_nonneg r)
        linarith
      have hconv_r := hconv (radU N hN hp α r) (hu_gt1 r hr_pos.le).le
      have hu1_pos : 0 < radU N hN hp α r - 1 := by linarith [hu_gt1 r hr_pos.le]
      have hsum : k * (k - 1) / r ^ 2 * (radU N hN hp α r - 1) + gExt p (radU N hN hp α r) ≤
          -((p - 2) / 2) * (radU N hN hp α r - 1) := by nlinarith
      have hmul := mul_le_mul_of_nonneg_left hsum (Real.rpow_nonneg hr_pos.le k)
      dsimp only [w]
      linarith
    have hw'_anti : AntitoneOn w' (Ici R₁) :=
      antitoneOn_of_deriv_nonpos (convex_Ici R₁)
        (fun r hr ↦
          (hw'_deriv r (by linarith [hR₁_ge1, hr.out])).continuousAt.continuousWithinAt)
        (fun r hr ↦ by
          rw [interior_Ici] at hr
          exact
            (hw'_deriv r (by linarith [hR₁_ge1, hr.out])).differentiableAt.differentiableWithinAt)
        (fun r hr ↦ by
          rw [interior_Ici] at hr
          have hpos_w := hw_pos r (hR₁_ge1.trans hr.out.le)
          have := hw''_le r hr.out.le
          nlinarith)
    by_cases hneg_w' : ∃ r₀ : ℝ, R₁ ≤ r₀ ∧ w' r₀ < 0
    · obtain ⟨r₀, hr₀, hw'₀⟩ := hneg_w'
      -- For `r ≥ r₀`, `w(r) ≤ w(r₀) + w'(r₀) * (r - r₀) → -∞`, contradicting `w > 0`.
      set r_big : ℝ := r₀ + (w r₀ + 1) / (-w' r₀)
      have hr_big_gt : r₀ < r_big := by
        have hw0 := hw_pos r₀ (hR₁_ge1.trans hr₀)
        have : 0 < (w r₀ + 1) / (-w' r₀) := div_pos (by linarith) (by linarith)
        dsimp only [r_big]
        linarith
      have hmvt := exists_hasDerivAt_eq_slope w w' hr_big_gt
        (fun r hr ↦
          (hw_deriv r (by linarith [hR₁_ge1, hr₀, hr.1])).continuousAt.continuousWithinAt)
        (fun r hr ↦ hw_deriv r (by linarith [hR₁_ge1, hr₀, hr.1]))
      obtain ⟨c, hc, hslope⟩ := hmvt
      have hwc : w' c ≤ w' r₀ := hw'_anti hr₀ (hr₀.trans hc.1.le) hc.1.le
      have hmul : w r_big - w r₀ = w' c * (r_big - r₀) := by
        have hne : r_big - r₀ ≠ 0 := sub_ne_zero.mpr hr_big_gt.ne'
        field_simp [hne] at hslope
        linarith
      have hle_neg : w r_big ≤ -1 := by
        have hr_diff : r_big - r₀ = (w r₀ + 1) / (-w' r₀) := by dsimp only [r_big]; ring
        have hprod : w' r₀ * (r_big - r₀) = -(w r₀ + 1) := by
          rw [hr_diff]; field_simp [hw'₀.ne]
        nlinarith [mul_le_mul_of_nonneg_right hwc (sub_pos.mpr hr_big_gt).le]
      linarith [hw_pos r_big (hR₁_ge1.trans (hr₀.trans hr_big_gt.le))]
    · push Not at hneg_w'
      -- `w' ≥ 0` on `[R₁, ∞)` ⇒ `w(r) ≥ w(R₁) > 0` ⇒ `w''(r) ≤ -c * w(R₁)` ⇒ `w' → -∞`.
      have hw_mono : MonotoneOn w (Ici R₁) :=
        monotoneOn_of_deriv_nonneg (convex_Ici R₁)
          (fun r hr ↦
            (hw_deriv r (by linarith [hR₁_ge1, hr.out])).continuousAt.continuousWithinAt)
          (fun r hr ↦ by
            rw [interior_Ici] at hr
            exact
              (hw_deriv r (by linarith [hR₁_ge1, hr.out])).differentiableAt.differentiableWithinAt)
          (fun r hr ↦ by
            rw [interior_Ici] at hr
            rw [(hw_deriv r (by linarith [hR₁_ge1, hr.out])).deriv]
            exact hneg_w' r hr.out.le)
      set c₀ : ℝ := ((p - 2) / 2) * w R₁
      have hc₀ : 0 < c₀ := mul_pos (by linarith) (hw_pos R₁ hR₁_ge1)
      set r_big : ℝ := R₁ + (w' R₁ + 1) / c₀
      have hr_big_gt : R₁ < r_big := by
        have hw'1 := hneg_w' R₁ le_rfl
        have : 0 < (w' R₁ + 1) / c₀ := div_pos (by linarith) hc₀
        dsimp only [r_big]
        linarith
      have hmvt := exists_hasDerivAt_eq_slope w' (deriv w') hr_big_gt
        (fun r hr ↦
          (hw'_deriv r (by linarith [hR₁_ge1, hr.1])).continuousAt.continuousWithinAt)
        (fun r hr ↦ (hw'_deriv r (by linarith [hR₁_ge1, hr.1])).differentiableAt.hasDerivAt)
      obtain ⟨c, hc, hslope⟩ := hmvt
      have hwc : deriv w' c ≤ -c₀ := by
        have h1 := hw''_le c hc.1.le
        have h2 : w R₁ ≤ w c := hw_mono le_rfl hc.1.le hc.1.le
        dsimp only [c₀]
        nlinarith
      have hmul : w' r_big - w' R₁ = deriv w' c * (r_big - R₁) := by
        have hne : r_big - R₁ ≠ 0 := sub_ne_zero.mpr hr_big_gt.ne'
        field_simp [hne] at hslope
        linarith
      have hle_neg : w' r_big ≤ -1 := by
        have hr_diff : r_big - R₁ = (w' R₁ + 1) / c₀ := by dsimp only [r_big]; ring
        have hprod : (-c₀) * (r_big - R₁) = -(w' R₁ + 1) := by
          rw [hr_diff]; field_simp [hc₀.ne']
        nlinarith [mul_le_mul_of_nonneg_right hwc (sub_pos.mpr hr_big_gt).le]
      linarith [hneg_w' r_big hr_big_gt.le]
  -- Step 2: Rule out `0 < L < 1`.
  have hL_eq0 : L = 0 := by
    by_contra hne0
    have hL_pos : 0 < L := lt_of_le_of_ne hL_nn (Ne.symm hne0)
    set M₁ : ℝ := (L + 1) / 2
    have hM₁_gtL : L < M₁ := by dsimp only [M₁]; linarith
    have hM₁_lt1 : M₁ < 1 := by dsimp only [M₁]; linarith
    have hev := hten_L.eventually (Iio_mem_nhds hM₁_gtL)
    rw [eventually_atTop] at hev
    obtain ⟨R₂, hR₂⟩ := hev
    set R₀ : ℝ := max 1 R₂
    have hR₀_pos : 0 < R₀ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    set c₂ : ℝ := L * (1 - M₁ ^ (p - 2))
    have hc₂ : 0 < c₂ := by
      have hpow : M₁ ^ (p - 2) < 1 := Real.rpow_lt_one (by linarith) hM₁_lt1 (by linarith)
      exact mul_pos hL_pos (by linarith)
    have hg_ge : ∀ t : ℝ, R₀ ≤ t → c₂ ≤ gExt p (radU N hN hp α t) := fun t ht ↦ by
      have hut_pos : 0 < radU N hN hp α t := hu_pos t (le_trans hR₀_pos.le ht)
      have hut_geL : L ≤ radU N hN hp α t := hL_le t (le_trans hR₀_pos.le ht)
      have hut_ltM : radU N hN hp α t < M₁ := hR₂ t (le_trans (le_max_right 1 R₂) ht)
      rw [gExt_of_nonneg hut_pos.le]
      have hpow :
          (radU N hN hp α t) ^ (p - 1) = radU N hN hp α t * (radU N hN hp α t) ^ (p - 2) := by
        conv_lhs => rw [show p - 1 = 1 + (p - 2) by ring, Real.rpow_add hut_pos, Real.rpow_one]
      rw [hpow]
      have hpow_le : (radU N hN hp α t) ^ (p - 2) ≤ M₁ ^ (p - 2) :=
        Real.rpow_le_rpow hut_pos.le hut_ltM.le (by linarith)
      have hfac : 1 - M₁ ^ (p - 2) ≤ 1 - (radU N hN hp α t) ^ (p - 2) := by linarith
      have h1 : radU N hN hp α t - radU N hN hp α t * (radU N hN hp α t) ^ (p - 2) =
          radU N hN hp α t * (1 - (radU N hN hp α t) ^ (p - 2)) := by ring
      rw [h1]
      have hM_pow_lt : M₁ ^ (p - 2) < 1 :=
        Real.rpow_lt_one (by linarith) hM₁_lt1 (by linarith)
      exact mul_le_mul hut_geL hfac (by linarith) hut_pos.le
    -- Integrate `(t^(N - 1) * v t)' ≥ c₂ * t^(N - 1)` on `[R₀, R]` for large `R`.
    have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
    set K₀ : ℝ := max (R₀ ^ N + 1) (R₀ ^ N + (N : ℝ) * (-R₀ ^ (N - 1) * radV N hN hp α R₀ + 1) / c₂)
    have hK₀_pos : 0 < K₀ := lt_of_lt_of_le (by positivity) (le_max_left _ _)
    set R : ℝ := K₀ ^ (1 / (N : ℝ)) + 1
    have hRN_gt : K₀ < R ^ N := by
      have h1 : (K₀ ^ (1 / (N : ℝ))) ^ (N : ℝ) = K₀ := by
        rw [← Real.rpow_mul hK₀_pos.le, one_div_mul_cancel hN_pos.ne', Real.rpow_one]
      have h2 : (K₀ ^ (1 / (N : ℝ))) ^ N < R ^ N := by
        have hlt : K₀ ^ (1 / (N : ℝ)) < R := by linarith
        exact pow_lt_pow_left₀ hlt (Real.rpow_nonneg hK₀_pos.le _) (by omega)
      rwa [← Real.rpow_natCast, h1] at h2
    have hR_ge : R₀ ≤ R := by
      by_contra hlt; push Not at hlt
      have h1 : R ^ N ≤ R₀ ^ N := pow_le_pow_left₀ (by positivity) hlt.le N
      linarith [le_max_left (R₀ ^ N + 1)
        (R₀ ^ N + (N : ℝ) * (-R₀ ^ (N - 1) * radV N hN hp α R₀ + 1) / c₂)]
    have hg_int_cont :
        Continuous (fun t : ℝ ↦ t ^ (N - 1) * gExt p (radU N hN hp α t)) :=
      (continuous_id.pow (N - 1)).mul ((continuous_gExt hp).comp hu.2.2.1)
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hR_ge
      (((continuous_id.pow (N - 1)).mul hu.2.2.2.1).continuousOn)
      (fun t ht ↦ hrN_v_deriv t (lt_trans hR₀_pos ht.1))
      (hg_int_cont.continuousOn.intervalIntegrable_of_Icc hR_ge)
    have hint_ge : ∫ t in R₀..R, t ^ (N - 1) * c₂ ≤
        ∫ t in R₀..R, t ^ (N - 1) * gExt p (radU N hN hp α t) :=
      intervalIntegral.integral_mono_on hR_ge
        (((continuous_id.pow (N - 1)).mul continuous_const).intervalIntegrable _ _)
        (hg_int_cont.intervalIntegrable _ _)
        fun t ht ↦ mul_le_mul_of_nonneg_left (hg_ge t ht.1) (pow_nonneg (hR₀_pos.le.trans ht.1) _)
    have heval : ∫ t in R₀..R, t ^ (N - 1) * c₂ = c₂ * (R ^ N - R₀ ^ N) / (N : ℝ) := by
      rw [intervalIntegral.integral_mul_const, integral_pow]
      have hN_eq : N - 1 + 1 = N := Nat.sub_add_cancel hN
      have hN_cast : ((N - 1 : ℕ) : ℝ) + 1 = (N : ℝ) := by
        rw [Nat.cast_sub hN, Nat.cast_one]; ring
      rw [hN_eq, hN_cast]; ring
    rw [heval, hftc] at hint_ge
    have hK₀_ge : R₀ ^ N + (N : ℝ) * (-R₀ ^ (N - 1) * radV N hN hp α R₀ + 1) / c₂ ≤ K₀ :=
      le_max_right _ _
    have hdiff_gt : (N : ℝ) * (-R₀ ^ (N - 1) * radV N hN hp α R₀ + 1) / c₂ < R ^ N - R₀ ^ N := by
      linarith
    have hpos_v : 0 < R ^ (N - 1) * radV N hN hp α R := by
      have hmul_c₂ : (N : ℝ) * (-R₀ ^ (N - 1) * radV N hN hp α R₀ + 1) <
          (R ^ N - R₀ ^ N) * c₂ := (div_lt_iff₀ hc₂).mp hdiff_gt
      have h1 : -R₀ ^ (N - 1) * radV N hN hp α R₀ + 1 < c₂ * (R ^ N - R₀ ^ N) / (N : ℝ) :=
        (lt_div_iff₀ hN_pos).mpr (by linarith)
      have hneg_eq : -R₀ ^ (N - 1) * radV N hN hp α R₀ = -(R₀ ^ (N - 1) * radV N hN hp α R₀) := by
        ring
      simp only [Pi.mul_apply, Pi.pow_apply, id_eq] at hint_ge
      linarith
    have hv_neg : radV N hN hp α R < 0 := (hα.2 R (lt_of_lt_of_le hR₀_pos hR_ge)).2
    have hmul_neg : R ^ (N - 1) * radV N hN hp α R < 0 :=
      mul_neg_of_pos_of_neg (pow_pos (lt_of_lt_of_le hR₀_pos hR_ge) _) hv_neg
    linarith
  rw [hL_eq0] at hten_L
  refine ⟨hten_L, ?_⟩
  -- Step 3: Exponential decay `u(r) ≤ C * exp(-r / 2)` and `|v(r)| ≤ C * exp(-r / 2)`.
  have hε_pos : (0 : ℝ) < (1 / 2 : ℝ) ^ (1 / (p - 2)) :=
    Real.rpow_pos_of_pos (by norm_num) _
  have hev := hten_L.eventually (Iio_mem_nhds hε_pos)
  rw [eventually_atTop] at hev
  obtain ⟨R₃, hR₃⟩ := hev
  set R₀ : ℝ := max 1 R₃
  have hR₀_ge1 : 1 ≤ R₀ := le_max_left _ _
  have hu_small : ∀ r : ℝ, R₀ ≤ r → (radU N hN hp α r) ^ (p - 2) ≤ 1 / 2 := fun r hr ↦ by
    have hlt := hR₃ r (le_trans (le_max_right 1 R₃) hr)
    have h1 := Real.rpow_le_rpow (hu_pos r (by linarith)).le hlt.le (by linarith : 0 ≤ p - 2)
    rwa [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 1 / 2),
      one_div_mul_cancel (by linarith : p - 2 ≠ 0), Real.rpow_one] at h1
  have hg_half : ∀ r : ℝ, R₀ ≤ r → (1 / 2) * radU N hN hp α r ≤ gExt p (radU N hN hp α r) :=
    fun r hr ↦ by
      have hur := hu_pos r (by linarith)
      rw [gExt_of_nonneg hur.le]
      have hsplit : (radU N hN hp α r) ^ (p - 1) =
          radU N hN hp α r * (radU N hN hp α r) ^ (p - 2) := by
        conv_lhs => rw [show p - 1 = 1 + (p - 2) by ring, Real.rpow_add hur, Real.rpow_one]
      rw [hsplit]
      nlinarith [hu_small r hr]
  -- `H(r) = v(r)^2 / 2 - u(r)^2 / 4` is nonincreasing on `[R₀, ∞)`, hence `≥ 0`!
  set H : ℝ → ℝ := fun r ↦ (radV N hN hp α r) ^ 2 / 2 - (radU N hN hp α r) ^ 2 / 4
  have hH_deriv : ∀ r : ℝ, 0 < r →
      HasDerivAt H (radV N hN hp α r * (-(((N : ℝ) - 1) / r) * radV N hN hp α r +
        (gExt p (radU N hN hp α r) - (1 / 2) * radU N hN hp α r))) r := fun r hr ↦ by
    have h1 := ((hu.2.2.2.2.2.2 r hr).pow 2).div_const 2
    have h2 := ((hu.2.2.2.2.2.1 r hr).pow 2).div_const 4
    convert h1.sub h2 using 1
    ring
  have hH_anti : AntitoneOn H (Ici R₀) :=
    antitoneOn_of_deriv_nonpos (convex_Ici R₀)
      (fun r hr ↦ (hH_deriv r (by linarith [hR₀_ge1, hr.out])).continuousAt.continuousWithinAt)
      (fun r hr ↦ by
        rw [interior_Ici] at hr
        exact (hH_deriv r (by linarith [hR₀_ge1, hr.out])).differentiableAt.differentiableWithinAt)
      (fun r hr ↦ by
        rw [interior_Ici] at hr
        have hr_pos : 0 < r := by linarith [hR₀_ge1, hr.out]
        rw [(hH_deriv r hr_pos).deriv]
        have hv_neg : radV N hN hp α r < 0 := (hα.2 r hr_pos).2
        have hN1 : (0 : ℝ) ≤ (N : ℝ) - 1 := by
          have : (1 : ℝ) ≤ N := by exact_mod_cast hN
          linarith
        have hterm1 : -(((N : ℝ) - 1) / r) * (radV N hN hp α r) ^ 2 ≤ 0 := by
          have : 0 ≤ (((N : ℝ) - 1) / r) * (radV N hN hp α r) ^ 2 := by positivity
          linarith
        have hterm2 :
            radV N hN hp α r * (gExt p (radU N hN hp α r) - (1 / 2) * radU N hN hp α r) ≤ 0 :=
          mul_nonpos_of_nonpos_of_nonneg hv_neg.le (by linarith [hg_half r hr.out.le])
        linarith)
  have hH_nn : ∀ r : ℝ, R₀ ≤ r → 0 ≤ H r := fun r hr ↦ by
    by_contra hneg
    push Not at hneg
    have hten_u2 : Tendsto (fun t ↦ -(radU N hN hp α t) ^ 2 / 4) atTop (𝓝 0) := by
      have h1 := (hten_L.pow 2).neg.div_const 4
      simpa using h1
    have hev_u := hten_u2.eventually (Ioi_mem_nhds hneg)
    rw [eventually_atTop] at hev_u
    obtain ⟨R₄, hR₄⟩ := hev_u
    set t : ℝ := max r R₄
    have hle := hH_anti hr (hr.trans (le_max_left r R₄)) (le_max_left r R₄)
    have hgt := hR₄ t (le_max_right r R₄)
    have hsq : 0 ≤ (radV N hN hp α t) ^ 2 / 2 := by positivity
    dsimp only [H, t] at hle hgt hneg hsq
    linarith
  -- Hence `v(r) ≤ -(1 / 2) * u(r)`, so `exp(r / 2) * u(r)` is nonincreasing on `[R₀, ∞)`.
  have hu_decay_tail : ∀ r : ℝ, R₀ ≤ r →
      radU N hN hp α r ≤ radU N hN hp α R₀ * Real.exp (R₀ / 2) * Real.exp (-r / 2) := by
    set φ : ℝ → ℝ := fun r ↦ Real.exp (r / 2) * radU N hN hp α r
    have hφ_deriv : ∀ r : ℝ, 0 < r →
        HasDerivAt φ (Real.exp (r / 2) * (radV N hN hp α r + (1 / 2) * radU N hN hp α r)) r :=
      fun r hr ↦ by
        have hexp : HasDerivAt (fun s : ℝ ↦ Real.exp (s / 2)) (Real.exp (r / 2) * (1 / 2)) r := by
          simpa [mul_comm] using ((hasDerivAt_id' r).div_const 2).exp
        convert hexp.mul (hu.2.2.2.2.2.1 r hr) using 1
        ring
    have hφ_anti : AntitoneOn φ (Ici R₀) :=
      antitoneOn_of_deriv_nonpos (convex_Ici R₀)
        (fun r hr ↦ (hφ_deriv r (by linarith [hR₀_ge1, hr.out])).continuousAt.continuousWithinAt)
        (fun r hr ↦ by
          rw [interior_Ici] at hr
          exact
            (hφ_deriv r (by linarith [hR₀_ge1, hr.out])).differentiableAt.differentiableWithinAt)
        (fun r hr ↦ by
          rw [interior_Ici] at hr
          have hr_pos : 0 < r := by linarith [hR₀_ge1, hr.out]
          rw [(hφ_deriv r hr_pos).deriv]
          have hH := hH_nn r hr.out.le
          dsimp only [H] at hH
          have hv_neg : radV N hN hp α r < 0 := (hα.2 r hr_pos).2
          have hu_p : 0 < radU N hN hp α r := hu_pos r hr_pos.le
          have hle_neg : (1 / 2) * radU N hN hp α r ≤ -radV N hN hp α r := by nlinarith
          exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (by linarith))
    intro r hr
    have h1 := hφ_anti le_rfl hr hr
    dsimp only [φ] at h1
    have hexp_pos : 0 < Real.exp (r / 2) := Real.exp_pos _
    have h2 : radU N hN hp α r ≤ Real.exp (R₀ / 2) * radU N hN hp α R₀ * (Real.exp (r / 2))⁻¹ :=
      (le_mul_inv_iff₀ hexp_pos).mpr (by linarith)
    rw [← Real.exp_neg] at h2
    have heq : -(r / 2) = -r / 2 := by ring
    rw [heq] at h2
    linarith
  -- For `r ≥ R₀`, `v'(r) > 0`, so `-v` decreases; MVT on `[r - 1, r]` gives `|v(r)| ≤ u(r - 1)`.
  have hv_mono : MonotoneOn (radV N hN hp α) (Ici R₀) :=
    monotoneOn_of_deriv_nonneg (convex_Ici R₀)
      (hu.2.2.2.1.continuousOn)
      (fun r hr ↦ by
        rw [interior_Ici] at hr
        exact (hu.2.2.2.2.2.2 r
          (by linarith [hR₀_ge1, hr.out])).differentiableAt.differentiableWithinAt)
      (fun r hr ↦ by
        rw [interior_Ici] at hr
        have hr_pos : 0 < r := by linarith [hR₀_ge1, hr.out]
        rw [(hu.2.2.2.2.2.2 r hr_pos).deriv]
        have hv_neg : radV N hN hp α r < 0 := (hα.2 r hr_pos).2
        have hN1 : (0 : ℝ) ≤ (N : ℝ) - 1 := by
          have : (1 : ℝ) ≤ N := by exact_mod_cast hN
          linarith
        have h1 : 0 ≤ -(((N : ℝ) - 1) / r) * radV N hN hp α r := by
          have hneg : 0 < -radV N hN hp α r := by linarith
          have : 0 ≤ (((N : ℝ) - 1) / r) * (-radV N hN hp α r) := by positivity
          linarith
        have h2 := hg_half r hr.out.le
        linarith [hu_pos r hr_pos.le])
  have hv_decay_tail : ∀ r : ℝ, R₀ + 1 ≤ r →
      |radV N hN hp α r| ≤ radU N hN hp α R₀ * Real.exp ((R₀ + 1) / 2) * Real.exp (-r / 2) := by
    intro r hr
    have hmvt := exists_hasDerivAt_eq_slope (radU N hN hp α) (radV N hN hp α)
      (by linarith : r - 1 < r) hu.2.2.1.continuousOn
      (fun t ht ↦ hu.2.2.2.2.2.1 t (by linarith [ht.1]))
    obtain ⟨c, hc, hslope⟩ := hmvt
    have hc_ge : R₀ ≤ c := by linarith [hc.1]
    have hr_ge : R₀ ≤ r := by linarith
    have hvc : radV N hN hp α c ≤ radV N hN hp α r :=
      hv_mono hc_ge hr_ge hc.2.le
    have hdiff : radU N hN hp α r - radU N hN hp α (r - 1) = radV N hN hp α c := by
      have : r - (r - 1) = 1 := by ring
      rw [this, div_one] at hslope
      exact hslope.symm
    have hv_neg : radV N hN hp α r < 0 := (hα.2 r (by linarith)).2
    have habs : |radV N hN hp α r| ≤ radU N hN hp α (r - 1) := by
      rw [abs_of_neg hv_neg]
      linarith [hu_pos r (by linarith)]
    have hu_r1 := hu_decay_tail (r - 1) (by linarith)
    have hexp_eq : Real.exp (R₀ / 2) * Real.exp (-(r - 1) / 2) =
        Real.exp ((R₀ + 1) / 2) * Real.exp (-r / 2) := by
      rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
    calc |radV N hN hp α r| ≤ radU N hN hp α (r - 1) := habs
      _ ≤ radU N hN hp α R₀ * Real.exp (R₀ / 2) * Real.exp (-(r - 1) / 2) := hu_r1
      _ = radU N hN hp α R₀ * Real.exp ((R₀ + 1) / 2) * Real.exp (-r / 2) := by
          rw [mul_assoc, hexp_eq, ← mul_assoc]
  -- Combine `[1, R₀ + 1]` (compact) and `[R₀ + 1, ∞)` into a single constant `C > 0`.
  obtain ⟨B₁, hB₁⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hu.2.2.1.continuousOn (s := Icc 1 (R₀ + 1)))
  obtain ⟨B₂, hB₂⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hu.2.2.2.1.continuousOn (s := Icc 1 (R₀ + 1)))
  set C : ℝ := max 1 (max ((max B₁ B₂) * Real.exp ((R₀ + 1) / 2))
    (radU N hN hp α R₀ * Real.exp ((R₀ + 1) / 2)))
  refine ⟨C, lt_of_lt_of_le zero_lt_one (le_max_left _ _), fun r hr ↦ ?_⟩
  by_cases hle : r ≤ R₀ + 1
  · have hexp_ge : Real.exp (-(R₀ + 1) / 2) ≤ Real.exp (-r / 2) :=
      Real.exp_le_exp.mpr (by linarith)
    have hinv : (Real.exp ((R₀ + 1) / 2))⁻¹ = Real.exp (-(R₀ + 1) / 2) := by
      rw [← Real.exp_neg]; congr 1; ring
    have hB_le : max B₁ B₂ ≤ C * Real.exp (-r / 2) := by
      have h1 : (max B₁ B₂) * Real.exp ((R₀ + 1) / 2) ≤ C :=
        (le_max_left _ _).trans (le_max_right _ _)
      have h2 : max B₁ B₂ ≤ C * (Real.exp ((R₀ + 1) / 2))⁻¹ :=
        (le_mul_inv_iff₀ (Real.exp_pos _)).mpr h1
      rw [hinv] at h2
      have hC_nn : 0 ≤ C := le_trans zero_le_one (le_max_left _ _)
      exact h2.trans (mul_le_mul_of_nonneg_left hexp_ge hC_nn)
    have hu_r : radU N hN hp α r ≤ B₁ := by
      have := hB₁ r ⟨hr, hle⟩
      rw [Real.norm_eq_abs] at this
      exact (le_abs_self _).trans this
    have hv_r : |radV N hN hp α r| ≤ B₂ := by
      simpa [Real.norm_eq_abs] using hB₂ r ⟨hr, hle⟩
    exact ⟨hu_r.trans ((le_max_left _ _).trans hB_le), hv_r.trans ((le_max_right _ _).trans hB_le)⟩
  · push Not at hle
    have hC1 : radU N hN hp α R₀ * Real.exp (R₀ / 2) ≤ C := by
      have h1 : radU N hN hp α R₀ * Real.exp (R₀ / 2) ≤
          radU N hN hp α R₀ * Real.exp ((R₀ + 1) / 2) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (hu_pos R₀ (by linarith)).le
      exact h1.trans ((le_max_right _ _).trans (le_max_right _ _))
    have hC2 : radU N hN hp α R₀ * Real.exp ((R₀ + 1) / 2) ≤ C :=
      (le_max_right _ _).trans (le_max_right _ _)
    exact ⟨(hu_decay_tail r (by linarith)).trans
        (mul_le_mul_of_nonneg_right hC1 (Real.exp_pos _).le),
      (hv_decay_tail r hle.le).trans (mul_le_mul_of_nonneg_right hC2 (Real.exp_pos _).le)⟩

end BlShooting

end TauCeti
