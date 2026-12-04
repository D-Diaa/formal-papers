module

public import PaperLib.Geometry.MeanCurvatureBernstein.ExcessDecay
import PaperLib.Geometry.MeanCurvatureBernstein.MinimalGraphCalibration
import PaperLib.Geometry.MeanCurvatureBernstein.PerimeterMinimizer
import PaperLib.Geometry.MeanCurvatureBernstein.TiltExcess

/-!
# Iterated Tilt-Excess Decay and Hölder Normal Field

This module proves the first half of De Giorgi's `ε`-regularity theorem for global perimeter
minimizers `s ⊆ ℝ^{n+1}` (`n ≥ 1`):

1. **Invariance helpers** (`isPerimeterMinimizerOn_top_addRight`, `_smul`, `_lie`).
2. **Iterated tilt-excess decay** (`exists_iterated_tiltExcess_decay`): iterating
   `exists_tiltExcess_decay` yields `α ∈ (0, 1/12]` and a limiting unit normal `ν_lim` with
   `tiltExcess s x₀ r ν_lim ≤ C_dec · (r / R)^{2α} · tiltExcess s x₀ R ν`.
3. **Lower reduced-boundary density & normal comparison** (`exists_lower_reducedBoundary_density`,
   `norm_sub_sq_le_mul_tiltExcess_add`).
4. **Hölder unit normal field** (`exists_holder_normalField_of_tiltExcess`): on
   `perimeterSupport ⊤ s ∩ ball 0 1`, the limiting unit normal `ν_field` is `C^{0,α}`, stays close
   to `eLast n`, decays as `r^{2α}`, and gives a uniform `O(E₈)` bound on
   `tiltExcess s x r (eLast n)` for all `r ∈ (0, 4]`.
-/

public section

open Filter InnerProductSpace MeasureTheory Metric Module Set Topology TopologicalSpace
open scoped ContDiff ENNReal Gradient NNReal RealInnerProductSpace

namespace TauCeti

section GlobalMinimizerInvariance

/-- Global perimeter minimization is invariant under right translation. -/
theorem isPerimeterMinimizerOn_top_addRight {n : ℕ}
    {s : Set (EuclideanSpace ℝ (Fin (n + 1)))} (hs : IsPerimeterMinimizerOn (⊤ : Opens _) s)
    (x₀ : EuclideanSpace ℝ (Fin (n + 1))) :
    IsPerimeterMinimizerOn (⊤ : Opens _) ((· + x₀) ⁻¹' s) := by
  have h1 := hs.preimage_addRight x₀
  have hΩ : (⟨(· + x₀) ⁻¹' ((⊤ : Opens (EuclideanSpace ℝ (Fin (n + 1)))) : Set _),
      (⊤ : Opens (EuclideanSpace ℝ (Fin (n + 1)))).isOpen.preimage
        (continuous_add_const x₀)⟩ : Opens (EuclideanSpace ℝ (Fin (n + 1)))) = ⊤ := by
    ext x; simp
  rwa [hΩ] at h1

/-- Global perimeter minimization is invariant under positive dilation. -/
theorem isPerimeterMinimizerOn_top_smul {n : ℕ}
    {s : Set (EuclideanSpace ℝ (Fin (n + 1)))} (hs : IsPerimeterMinimizerOn (⊤ : Opens _) s)
    {r : ℝ} (hr : 0 < r) :
    IsPerimeterMinimizerOn (⊤ : Opens _) ((r • ·) ⁻¹' s) := by
  have h1 := hs.preimage_smul hr
  have hΩ : (⟨(r • ·) ⁻¹' ((⊤ : Opens (EuclideanSpace ℝ (Fin (n + 1)))) : Set _),
      (⊤ : Opens (EuclideanSpace ℝ (Fin (n + 1)))).isOpen.preimage
        (continuous_const_smul r)⟩ : Opens (EuclideanSpace ℝ (Fin (n + 1)))) = ⊤ := by
    ext x; simp
  rwa [hΩ] at h1

/-- Global perimeter minimization is invariant under linear isometry equivalences. -/
theorem isPerimeterMinimizerOn_top_lie {n : ℕ}
    {s : Set (EuclideanSpace ℝ (Fin (n + 1)))} (hs : IsPerimeterMinimizerOn (⊤ : Opens _) s)
    (Q : EuclideanSpace ℝ (Fin (n + 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (n + 1))) :
    IsPerimeterMinimizerOn (⊤ : Opens _) (Q ⁻¹' s) := by
  have h1 := hs.preimage_lie Q Q.measurePreserving
  have hΩ : (⟨Q ⁻¹' ((⊤ : Opens (EuclideanSpace ℝ (Fin (n + 1)))) : Set _),
      (⊤ : Opens (EuclideanSpace ℝ (Fin (n + 1)))).isOpen.preimage Q.continuous⟩ :
      Opens (EuclideanSpace ℝ (Fin (n + 1)))) = ⊤ := by
    ext x; simp
  rwa [hΩ] at h1

end GlobalMinimizerInvariance

section IteratedDecay

/-- **Iterated De Giorgi tilt-excess decay**: for `n ≥ 1`, there exist universal constants
`α ∈ (0, 1/12]`, `C_rot' > 0`, `C_dec > 0`, and `ε₀ > 0` such that if `s ⊆ ℝ^{n+1}` is a global
perimeter minimizer with `x₀ ∈ perimeterSupport ⊤ s` and `tiltExcess s x₀ R ν ≤ ε₀`, then there is
a unit vector `ν_lim` satisfying `‖ν_lim - ν‖ ≤ C_rot' * √(tiltExcess s x₀ R ν)` and
`tiltExcess s x₀ r ν_lim ≤ C_dec * (r / R)^{2α} * tiltExcess s x₀ R ν` for all `0 < r ≤ R`. -/
theorem exists_iterated_tiltExcess_decay {n : ℕ} (hn : 1 ≤ n) :
    ∃ α : ℝ, 0 < α ∧ α ≤ 1 / 12 ∧
      ∃ C_rot' > (0 : ℝ), ∃ C_dec > (0 : ℝ), ∃ ε₀ > (0 : ℝ),
        ∀ {s : Set (EuclideanSpace ℝ (Fin (n + 1)))}
          {x₀ : EuclideanSpace ℝ (Fin (n + 1))} {R : ℝ}
          {ν : EuclideanSpace ℝ (Fin (n + 1))},
          0 < R → ‖ν‖ = 1 →
          IsPerimeterMinimizerOn (⊤ : Opens _) s →
          x₀ ∈ perimeterSupport (⊤ : Opens _) s →
          tiltExcess s x₀ R ν ≤ ε₀ →
          ∃ ν_lim : EuclideanSpace ℝ (Fin (n + 1)), ‖ν_lim‖ = 1 ∧
            ‖ν_lim - ν‖ ≤ C_rot' * Real.sqrt (tiltExcess s x₀ R ν) ∧
            ∀ {r : ℝ}, 0 < r → r ≤ R →
              tiltExcess s x₀ r ν_lim ≤
                C_dec * (r / R) ^ (2 * α) * tiltExcess s x₀ R ν := by
  obtain ⟨θ, hθ_pos, hθ64, C_rot, hC_rot, ε₀, hε₀, hdec⟩ := exists_tiltExcess_decay hn
  have hθ_lt1 : θ < 1 := by linarith
  have hθ_inv_ge64 : (64 : ℝ) ≤ θ⁻¹ := by
    rw [le_inv_comm₀ (by norm_num) hθ_pos]; linarith
  have hlog_inv_ge : Real.log 64 ≤ Real.log θ⁻¹ :=
    Real.log_le_log (by norm_num) hθ_inv_ge64
  have hlog64 : Real.log 64 = 6 * Real.log 2 := by
    rw [show (64 : ℝ) = 2 ^ (6 : ℕ) by norm_num, Real.log_pow]; ring
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog_inv_pos : 0 < Real.log θ⁻¹ := by linarith
  let α : ℝ := Real.log 2 / (2 * Real.log θ⁻¹)
  have hα_pos : 0 < α := div_pos hlog2_pos (by positivity)
  have hα_le : α ≤ 1 / 12 := by
    dsimp only [α]
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have hθ_rpow : θ ^ (2 * α) = 1 / 2 := by
    rw [Real.rpow_def_of_pos hθ_pos]
    have hlogθ_ne : Real.log θ ≠ 0 := (Real.log_neg hθ_pos hθ_lt1).ne
    have hlog_eq : Real.log θ * (2 * α) = -Real.log 2 := by
      dsimp only [α]
      rw [Real.log_inv]
      field_simp [hlogθ_ne]
    rw [hlog_eq, Real.exp_neg, Real.exp_log (by norm_num), one_div]
  have hsqrt2_gt1 : (1 : ℝ) < Real.sqrt 2 := by
    rw [Real.lt_sqrt zero_le_one]; norm_num
  have hq_lt1 : (Real.sqrt 2)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hsqrt2_gt1
  let C_rot' : ℝ := C_rot / (1 - (Real.sqrt 2)⁻¹)
  have hC_rot'_pos : 0 < C_rot' := div_pos hC_rot (sub_pos.mpr hq_lt1)
  let C_per : ℝ := (n + 1 : ℝ) * volume.real (ball (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)
  have hC_per_nn : 0 ≤ C_per := by positivity
  let C_dec : ℝ := 2 * (2 * (θ⁻¹) ^ n + C_per * C_rot' ^ 2)
  have hC_dec_pos : 0 < C_dec := by
    have : 0 < 2 * (θ⁻¹) ^ n := by positivity
    have : 0 ≤ C_per * C_rot' ^ 2 := by positivity
    linarith
  refine ⟨α, hα_pos, hα_le, C_rot', hC_rot'_pos, C_dec, hC_dec_pos, ε₀, hε₀, ?_⟩
  intro s x₀ R ν hR hν hs hx₀ hex
  let E₀ : ℝ := tiltExcess s x₀ R ν
  have hE₀_nn : 0 ≤ E₀ := tiltExcess_nonneg s x₀ hR.le hν
  let P (k : ℕ) : Type :=
    {w : EuclideanSpace ℝ (Fin (n + 1)) //
      ‖w‖ = 1 ∧ tiltExcess s x₀ (θ ^ k * R) w ≤ (1 / 2 : ℝ) ^ k * E₀}
  have hstep_ex : ∀ (k : ℕ) (p : P k),
      ∃ w' : EuclideanSpace ℝ (Fin (n + 1)),
        ‖w'‖ = 1 ∧ ‖w' - p.1‖ ≤ C_rot * Real.sqrt (tiltExcess s x₀ (θ ^ k * R) p.1) ∧
          tiltExcess s x₀ (θ ^ (k + 1) * R) w' ≤ (1 / 2 : ℝ) ^ (k + 1) * E₀ := by
    intro k p
    have hrk : 0 < θ ^ k * R := mul_pos (pow_pos hθ_pos k) hR
    have hex_k : tiltExcess s x₀ (θ ^ k * R) p.1 ≤ ε₀ := by
      have h12 : (1 / 2 : ℝ) ^ k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      exact p.2.2.trans ((mul_le_of_le_one_left hE₀_nn h12).trans hex)
    obtain ⟨w', hw'_u, hw'_d, hw'_e⟩ := hdec hrk p.2.1 hs hx₀ hex_k
    refine ⟨w', hw'_u, hw'_d, ?_⟩
    rw [pow_succ', mul_assoc]
    exact hw'_e.trans (by
      rw [pow_succ', mul_assoc]
      exact mul_le_mul_of_nonneg_left p.2.2 (by norm_num))
  let iter : ∀ k : ℕ, P k := fun k ↦ Nat.rec
    ⟨ν, hν, by simp [E₀]⟩
    (fun j pj ↦
      let hspec := Classical.choose_spec (hstep_ex j pj)
      ⟨Classical.choose (hstep_ex j pj), hspec.1, hspec.2.2⟩) k
  let seq : ℕ → EuclideanSpace ℝ (Fin (n + 1)) := fun k ↦ (iter k).1
  have hseq_0 : seq 0 = ν := rfl
  have hseq_unit : ∀ k, ‖seq k‖ = 1 := fun k ↦ (iter k).2.1
  have hseq_ex : ∀ k, tiltExcess s x₀ (θ ^ k * R) (seq k) ≤ (1 / 2 : ℝ) ^ k * E₀ :=
    fun k ↦ (iter k).2.2
  have hseq_dist : ∀ k, dist (seq k) (seq (k + 1)) ≤
      (C_rot * Real.sqrt E₀) * ((Real.sqrt 2)⁻¹) ^ k := by
    intro k
    have hspec := Classical.choose_spec (hstep_ex k (iter k))
    have hstep : ‖seq (k + 1) - seq k‖ ≤
        C_rot * Real.sqrt (tiltExcess s x₀ (θ ^ k * R) (seq k)) := hspec.2.1
    rw [dist_eq_norm, norm_sub_rev]
    refine hstep.trans ?_
    have hsq : Real.sqrt (tiltExcess s x₀ (θ ^ k * R) (seq k)) ≤
        Real.sqrt E₀ * ((Real.sqrt 2)⁻¹) ^ k := by
      calc Real.sqrt (tiltExcess s x₀ (θ ^ k * R) (seq k))
          ≤ Real.sqrt ((1 / 2 : ℝ) ^ k * E₀) := Real.sqrt_le_sqrt (hseq_ex k)
        _ = Real.sqrt ((1 / 2 : ℝ) ^ k) * Real.sqrt E₀ := Real.sqrt_mul (by positivity) E₀
        _ = ((Real.sqrt 2)⁻¹) ^ k * Real.sqrt E₀ := by
            congr 1
            rw [Real.sqrt_eq_iff_eq_sq (by positivity) (by positivity), ← pow_mul, mul_comm k 2,
              pow_mul, inv_pow, Real.sq_sqrt (by norm_num), one_div]
        _ = Real.sqrt E₀ * ((Real.sqrt 2)⁻¹) ^ k := mul_comm _ _
    calc C_rot * Real.sqrt (tiltExcess s x₀ (θ ^ k * R) (seq k))
        ≤ C_rot * (Real.sqrt E₀ * ((Real.sqrt 2)⁻¹) ^ k) :=
          mul_le_mul_of_nonneg_left hsq hC_rot.le
      _ = (C_rot * Real.sqrt E₀) * ((Real.sqrt 2)⁻¹) ^ k := by ring
  have hcauchy : CauchySeq seq :=
    cauchySeq_of_le_geometric (Real.sqrt 2)⁻¹ (C_rot * Real.sqrt E₀) hq_lt1 hseq_dist
  obtain ⟨ν_lim, hν_lim⟩ := cauchySeq_tendsto_of_complete hcauchy
  have hν_lim_unit : ‖ν_lim‖ = 1 :=
    tendsto_nhds_unique hν_lim.norm (by simp [hseq_unit])
  have hdist_k : ∀ k, ‖ν_lim - seq k‖ ≤
      C_rot' * Real.sqrt E₀ * ((Real.sqrt 2)⁻¹) ^ k := fun k ↦ by
    have h1 := dist_le_of_le_geometric_of_tendsto (Real.sqrt 2)⁻¹ (C_rot * Real.sqrt E₀)
      hq_lt1 hseq_dist hν_lim k
    rw [dist_eq_norm, norm_sub_rev] at h1
    refine h1.trans_eq ?_
    dsimp only [C_rot']; ring
  refine ⟨ν_lim, hν_lim_unit, ?_, ?_⟩
  · simpa [hseq_0] using hdist_k 0
  · intro r hr hrR
    have hrR_pos : 0 < r / R := div_pos hr hR
    have hrR_le1 : r / R ≤ 1 := (div_le_one hR).mpr hrR
    have hlogθ_neg : Real.log θ < 0 := Real.log_neg hθ_pos hθ_lt1
    have hlog_ratio_nn : 0 ≤ Real.log (r / R) / Real.log θ :=
      div_nonneg_of_nonpos (Real.log_nonpos hrR_pos.le hrR_le1) hlogθ_neg.le
    let k : ℕ := Nat.floor (Real.log (r / R) / Real.log θ)
    have hk_le : (k : ℝ) ≤ Real.log (r / R) / Real.log θ := Nat.floor_le hlog_ratio_nn
    have hk_gt : Real.log (r / R) / Real.log θ < (k : ℝ) + 1 := Nat.lt_floor_add_one _
    have hlog_le : Real.log (r / R) ≤ (k : ℝ) * Real.log θ := by
      have := mul_le_mul_of_nonpos_right hk_le hlogθ_neg.le
      rwa [div_mul_cancel₀ _ hlogθ_neg.ne] at this
    have hlog_gt : ((k + 1 : ℕ) : ℝ) * Real.log θ < Real.log (r / R) := by
      have := mul_lt_mul_of_neg_right hk_gt hlogθ_neg
      rw [div_mul_cancel₀ _ hlogθ_neg.ne] at this
      simpa [Nat.cast_add, Nat.cast_one] using this
    have hrR_le_pow : r / R ≤ θ ^ k := by
      rw [← Real.exp_log hrR_pos, ← Real.rpow_natCast, Real.rpow_def_of_pos hθ_pos, mul_comm]
      exact Real.exp_le_exp.mpr hlog_le
    have hpow_lt_rR : θ ^ (k + 1) < r / R := by
      rw [← Real.exp_log hrR_pos, ← Real.rpow_natCast, Real.rpow_def_of_pos hθ_pos, mul_comm]
      exact Real.exp_lt_exp.mpr hlog_gt
    have hr_le_k : r ≤ θ ^ k * R := (div_le_iff₀ hR).mp hrR_le_pow
    have hratio_le : θ ^ k * R / r ≤ θ⁻¹ := by
      have h1 : θ ^ (k + 1) * R < r := (lt_div_iff₀ hR).mp hpow_lt_rR
      rw [div_le_iff₀ hr]
      have h2 : θ⁻¹ * r > θ⁻¹ * (θ ^ (k + 1) * R) :=
        mul_lt_mul_of_pos_left h1 (inv_pos.mpr hθ_pos)
      have h3 : θ⁻¹ * (θ ^ (k + 1) * R) = θ ^ k * R := by
        rw [pow_succ', ← mul_assoc, ← mul_assoc, inv_mul_cancel₀ hθ_pos.ne', one_mul]
      linarith
    have hhalf_k : (1 / 2 : ℝ) ^ k ≤ 2 * (r / R) ^ (2 * α) := by
      have h1 : (1 / 2 : ℝ) ^ (k + 1) ≤ (r / R) ^ (2 * α) := by
        calc (1 / 2 : ℝ) ^ (k + 1)
            = (θ ^ (2 * α)) ^ (k + 1) := by rw [hθ_rpow]
          _ = (θ ^ (k + 1)) ^ (2 * α) := by
              rw [← Real.rpow_natCast, ← Real.rpow_mul hθ_pos.le, mul_comm,
                Real.rpow_mul hθ_pos.le, Real.rpow_natCast]
          _ ≤ (r / R) ^ (2 * α) :=
              Real.rpow_le_rpow (pow_nonneg hθ_pos.le _) hpow_lt_rR.le (by positivity)
      have h2 : (1 / 2 : ℝ) ^ k = 2 * (1 / 2 : ℝ) ^ (k + 1) := by rw [pow_succ]; ring
      linarith
    have hnorm_sq : ‖ν_lim - seq k‖ ^ 2 ≤ C_rot' ^ 2 * E₀ * (1 / 2 : ℝ) ^ k := by
      have h1 := pow_le_pow_left₀ (norm_nonneg _) (hdist_k k) 2
      refine h1.trans_eq ?_
      rw [mul_pow, mul_pow, Real.sq_sqrt hE₀_nn, ← pow_mul, mul_comm k 2, pow_mul,
        inv_pow, Real.sq_sqrt (by norm_num), one_div]
    have hmono := tiltExcess_mono_direction_ball hs (x₀ := x₀) hr hr_le_k
      (hseq_unit k) hν_lim_unit
    have hpow_n : (θ ^ k * R / r) ^ n ≤ (θ⁻¹) ^ n :=
      pow_le_pow_left₀ (by positivity) hratio_le n
    have hterm1 : 2 * (θ ^ k * R / r) ^ n * tiltExcess s x₀ (θ ^ k * R) (seq k) ≤
        2 * (θ⁻¹) ^ n * ((1 / 2 : ℝ) ^ k * E₀) := by
      have hex_nn : 0 ≤ tiltExcess s x₀ (θ ^ k * R) (seq k) :=
        tiltExcess_nonneg s x₀ (mul_nonneg (pow_nonneg hθ_pos.le k) hR.le) (hseq_unit k)
      calc 2 * (θ ^ k * R / r) ^ n * tiltExcess s x₀ (θ ^ k * R) (seq k)
          ≤ 2 * (θ⁻¹) ^ n * tiltExcess s x₀ (θ ^ k * R) (seq k) := by gcongr
        _ ≤ 2 * (θ⁻¹) ^ n * ((1 / 2 : ℝ) ^ k * E₀) :=
            mul_le_mul_of_nonneg_left (hseq_ex k) (by positivity)
    have hterm2 : C_per * ‖ν_lim - seq k‖ ^ 2 ≤ C_per * (C_rot' ^ 2 * E₀ * (1 / 2 : ℝ) ^ k) :=
      mul_le_mul_of_nonneg_left hnorm_sq hC_per_nn
    have hsum : tiltExcess s x₀ r ν_lim ≤
        (2 * (θ⁻¹) ^ n + C_per * C_rot' ^ 2) * (1 / 2 : ℝ) ^ k * E₀ := by
      dsimp only [C_per] at hterm2 ⊢
      linarith only [hmono, hterm1, hterm2]
    calc tiltExcess s x₀ r ν_lim
        ≤ (2 * (θ⁻¹) ^ n + C_per * C_rot' ^ 2) * (1 / 2 : ℝ) ^ k * E₀ := hsum
      _ ≤ (2 * (θ⁻¹) ^ n + C_per * C_rot' ^ 2) * (2 * (r / R) ^ (2 * α)) * E₀ := by
          have hc_nn : 0 ≤ 2 * (θ⁻¹) ^ n + C_per * C_rot' ^ 2 := by positivity
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hhalf_k hc_nn) hE₀_nn
      _ = C_dec * (r / R) ^ (2 * α) * E₀ := by dsimp only [C_dec]; ring

end IteratedDecay

section DensityAndHolderNormal

/-- Uniform lower reduced-boundary density bound for global perimeter minimizers in `ℝ^{n+1}`
(`n ≥ 1`): `c_low * r^n ≤ (μHE[n] (∂*s ∩ ball x r)).toReal` for all `x ∈ perimeterSupport ⊤ s`
and `r > 0`. -/
theorem exists_lower_reducedBoundary_density {n : ℕ} (hn : 1 ≤ n) :
    ∃ c_low > (0 : ℝ),
      ∀ {s : Set (EuclideanSpace ℝ (Fin (n + 1)))}
        {x : EuclideanSpace ℝ (Fin (n + 1))} {r : ℝ},
        0 < r →
        IsPerimeterMinimizerOn (⊤ : Opens _) s →
        x ∈ perimeterSupport (⊤ : Opens _) s →
        c_low * r ^ n ≤
          (μHE[n] (reducedBoundary volume (⊤ : Opens _) s ∩ ball x r)).toReal := by
  have hfin : finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) = n + 1 := finrank_euclideanSpace_fin
  let p : ℝ≥0 := (finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) : ℝ≥0) /
    ((finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) : ℝ≥0) - 1)
  have h1lt : (1 : ℝ≥0) < (finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) : ℝ≥0) := by
    rw [hfin]; exact_mod_cast (show 1 < n + 1 by omega)
  have hn_ne : (finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) : ℝ≥0) ≠ 0 :=
    (zero_lt_one.trans h1lt).ne'
  have hp : NNReal.HolderConjugate (finrank ℝ (EuclideanSpace ℝ (Fin (n + 1)))) p := by
    rw [NNReal.holderConjugate_iff]
    refine ⟨h1lt, ?_⟩
    dsimp only [p]
    rw [inv_div, inv_eq_one_div, ← add_div, add_comm, tsub_add_cancel_of_le h1lt.le,
      div_self hn_ne]
  let K : ℝ≥0 := 2 * finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) *
    eLpNormLESNormFDerivOneConst (volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))) p
  let Crel_r : ℝ := 2 ^ (finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) + 1) /
    volume.real (ball (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) ^
      (finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) : ℝ)⁻¹
  have hvol_pos : 0 < volume.real (ball (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :=
    ENNReal.toReal_pos (measure_ball_pos volume _ one_pos).ne' measure_ball_lt_top.ne
  have hCrel_pos : 0 < Crel_r := by positivity
  let M : ℝ := (K : ℝ) ^ n * Crel_r + 1
  have hM_pos : 0 < M := by positivity
  refine ⟨M⁻¹, inv_pos.mpr hM_pos, ?_⟩
  intro s x r hr hs hx
  have hper_eq : perimeter volume ⟨ball x r, isOpen_ball⟩ s =
      μHE[n] (reducedBoundary volume (⊤ : Opens _) s ∩ ball x r) := by
    have hmap := congrArg (fun μ' : Measure _ ↦ μ' (ball x r))
      (map_variationMeasure_eq_restrict_reducedBoundary (⊤ : Opens _) s)
    rw [Measure.map_apply measurable_subtype_coe measurableSet_ball,
      Measure.restrict_apply measurableSet_ball, inter_comm] at hmap
    rw [perimeter_def,
      ← variationMeasure_preimage_coe hs.1.locallyIntegrableOn
        (fun _ hL hLΩ ↦ hs.1.exists_opens_totalVariationOn_ne_top hL hLΩ)
        (show ⟨ball x r, isOpen_ball⟩ ≤ (⊤ : Opens _) from le_top)]
    simpa only [hfin, add_tsub_cancel_right, Opens.coe_mk] using hmap
  have hlb := hs.ofReal_pow_le_mul_perimeter_ball hp hx hr (subset_univ _)
  rw [hper_eq] at hlb
  have hrb_fin : μHE[n] (reducedBoundary volume (⊤ : Opens _) s ∩ ball x r) ≠ (∞ : ℝ≥0∞) :=
    (lt_of_le_of_lt (reducedBoundary_inter_ball_le_mul_pow hs x hr) ENNReal.ofReal_lt_top).ne
  have hcoe_fin : ((K : ℝ≥0∞) ^ (finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) - 1) *
      ENNReal.ofReal Crel_r) ≠ (∞ : ℝ≥0∞) :=
    ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.coe_ne_top) ENNReal.ofReal_ne_top
  have htoReal := ENNReal.toReal_mono (ENNReal.mul_ne_top hcoe_fin hrb_fin) hlb
  rw [ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_mul, ENNReal.toReal_mul,
    ENNReal.toReal_pow, ENNReal.coe_toReal, ENNReal.toReal_ofReal hCrel_pos.le,
    hfin, add_tsub_cancel_right] at htoReal
  have hle_M : (K : ℝ) ^ n * Crel_r ≤ M := by dsimp only [M]; linarith
  have h1 : r ^ n ≤ M * (μHE[n] (reducedBoundary volume (⊤ : Opens _) s ∩ ball x r)).toReal :=
    htoReal.trans (mul_le_mul_of_nonneg_right hle_M ENNReal.toReal_nonneg)
  rw [inv_mul_le_iff₀ hM_pos]
  linarith

/-- Comparing two unit normals at a point of `perimeterSupport` via their tilt excesses. -/
theorem norm_sub_sq_le_mul_tiltExcess_add {n : ℕ} (hn : 1 ≤ n) :
    ∃ C_cmp > (0 : ℝ),
      ∀ {s : Set (EuclideanSpace ℝ (Fin (n + 1)))}
        {x : EuclideanSpace ℝ (Fin (n + 1))} {r : ℝ}
        {ν₁ ν₂ : EuclideanSpace ℝ (Fin (n + 1))},
        0 < r → ‖ν₁‖ = 1 → ‖ν₂‖ = 1 →
        IsPerimeterMinimizerOn (⊤ : Opens _) s →
        x ∈ perimeterSupport (⊤ : Opens _) s →
        ‖ν₁ - ν₂‖ ^ 2 ≤ C_cmp * (tiltExcess s x r ν₁ + tiltExcess s x r ν₂) := by
  obtain ⟨c_low, hc_low, hdens⟩ := exists_lower_reducedBoundary_density hn
  refine ⟨4 / c_low, div_pos (by norm_num) hc_low, ?_⟩
  intro s x r ν₁ ν₂ hr hν₁ hν₂ hs hx
  let R := reducedBoundary volume (⊤ : Opens _) s ∩ ball x r
  have hR_meas : MeasurableSet R :=
    measurableSet_reducedBoundary_measurability.inter measurableSet_ball
  have hR_fin : μHE[n] R < (∞ : ℝ≥0∞) :=
    lt_of_le_of_lt (reducedBoundary_inter_ball_le_mul_pow hs x hr) ENNReal.ofReal_lt_top
  have hdim : finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) - 1 = n := by
    rw [finrank_euclideanSpace_fin]; omega
  have hint (ν : EuclideanSpace ℝ (Fin (n + 1))) :
      IntegrableOn (fun z ↦ 1 - ⟪outerNormal volume (⊤ : Opens _) s z, ν⟫) R μHE[n] := by
    have h := integrableOn_one_sub_inner_outerNormal s ν measurableSet_ball
      (by rwa [hdim])
    rwa [hdim] at h
  have hpt : ∀ z ∈ R,
      ‖ν₁ - ν₂‖ ^ 2 ≤
        4 * ((1 - ⟪outerNormal volume (⊤ : Opens _) s z, ν₁⟫) +
          (1 - ⟪outerNormal volume (⊤ : Opens _) s z, ν₂⟫)) := by
    intro z hz
    let w := outerNormal volume (⊤ : Opens _) s z
    have hw : ‖w‖ = 1 := norm_outerNormal hz.1
    have htri : ‖ν₁ - ν₂‖ ≤ ‖w - ν₁‖ + ‖w - ν₂‖ := by
      calc ‖ν₁ - ν₂‖ = ‖(w - ν₂) - (w - ν₁)‖ := by congr 1; abel
        _ ≤ ‖w - ν₂‖ + ‖w - ν₁‖ := norm_sub_le _ _
        _ = ‖w - ν₁‖ + ‖w - ν₂‖ := add_comm _ _
    have hsq : ‖ν₁ - ν₂‖ ^ 2 ≤ 2 * (‖w - ν₁‖ ^ 2 + ‖w - ν₂‖ ^ 2) := by
      have h1 := pow_le_pow_left₀ (norm_nonneg _) htri 2
      nlinarith [sq_nonneg (‖w - ν₁‖ - ‖w - ν₂‖)]
    have hw1 : ‖w - ν₁‖ ^ 2 = 2 * (1 - ⟪w, ν₁⟫) := by
      rw [norm_sub_sq_real, hw, hν₁]; ring
    have hw2 : ‖w - ν₂‖ ^ 2 = 2 * (1 - ⟪w, ν₂⟫) := by
      rw [norm_sub_sq_real, hw, hν₂]; ring
    linarith
  have hint_const : IntegrableOn (fun _ : EuclideanSpace ℝ (Fin (n + 1)) ↦ ‖ν₁ - ν₂‖ ^ 2)
      R μHE[n] := integrableOn_const hR_fin.ne
  have hint_rhs : IntegrableOn
      (fun z ↦ 4 * ((1 - ⟪outerNormal volume (⊤ : Opens _) s z, ν₁⟫) +
        (1 - ⟪outerNormal volume (⊤ : Opens _) s z, ν₂⟫))) R μHE[n] :=
    ((hint ν₁).add (hint ν₂)).const_mul 4
  have hmono : ∫ _ in R, ‖ν₁ - ν₂‖ ^ 2 ∂μHE[n] ≤
      ∫ z in R, 4 * ((1 - ⟪outerNormal volume (⊤ : Opens _) s z, ν₁⟫) +
        (1 - ⟪outerNormal volume (⊤ : Opens _) s z, ν₂⟫)) ∂μHE[n] :=
    setIntegral_mono_on hint_const hint_rhs hR_meas hpt
  rw [setIntegral_const, smul_eq_mul, integral_const_mul, integral_add (hint ν₁) (hint ν₂)] at hmono
  have hlb := hdens hr hs hx
  have hlhs : c_low * r ^ n * ‖ν₁ - ν₂‖ ^ 2 ≤ (μHE[n].real R) * ‖ν₁ - ν₂‖ ^ 2 :=
    mul_le_mul_of_nonneg_right hlb (sq_nonneg _)
  have h1 : c_low * r ^ n * ‖ν₁ - ν₂‖ ^ 2 ≤
      4 * (∫ z in R, (1 - ⟪outerNormal volume (⊤ : Opens _) s z, ν₁⟫) ∂μHE[n] +
        ∫ z in R, (1 - ⟪outerNormal volume (⊤ : Opens _) s z, ν₂⟫) ∂μHE[n]) :=
    hlhs.trans hmono
  have hrn_pos : 0 < r ^ n := pow_pos hr n
  have hdiv := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr (mul_pos hc_low hrn_pos).le)
  have hlhs_simp : (c_low * r ^ n)⁻¹ * (c_low * r ^ n * ‖ν₁ - ν₂‖ ^ 2) = ‖ν₁ - ν₂‖ ^ 2 := by
    field_simp [hc_low.ne', hrn_pos.ne']
  have hrhs_simp : (c_low * r ^ n)⁻¹ *
      (4 * (∫ z in R, (1 - ⟪outerNormal volume (⊤ : Opens _) s z, ν₁⟫) ∂μHE[n] +
        ∫ z in R, (1 - ⟪outerNormal volume (⊤ : Opens _) s z, ν₂⟫) ∂μHE[n])) =
      4 / c_low * (tiltExcess s x r ν₁ + tiltExcess s x r ν₂) := by
    rw [tiltExcess_eq, tiltExcess_eq, hdim]
    field_simp [hc_low.ne', hrn_pos.ne']
    ring
  rw [hlhs_simp, hrhs_simp] at hdiv
  exact hdiv

/-- **Hölder continuous unit normal field on `perimeterSupport ⊤ s ∩ ball 0 1`**:
for `n ≥ 1`, under small tilt excess at radius `8`, every point `x ∈ perimeterSupport ⊤ s ∩ B_1`
has a limiting unit normal `ν_x` that is `C^{0,α}` in `x`, stays close to `eLast n`, has
`r^{2α}` excess decay, and yields a uniform `O(E₈)` bound on `tiltExcess s x r (eLast n)` for all
`r ∈ (0, 4]`. -/
theorem exists_holder_normalField_of_tiltExcess {n : ℕ} (hn : 1 ≤ n) :
    ∃ α : ℝ, 0 < α ∧ α ≤ 1 / 12 ∧
      ∃ C_rot' > (0 : ℝ), ∃ C_dec > (0 : ℝ), ∃ C_hold > (0 : ℝ),
        ∃ C_unif > (0 : ℝ), ∃ ε₁ > (0 : ℝ),
          ∀ {s : Set (EuclideanSpace ℝ (Fin (n + 1)))},
            IsPerimeterMinimizerOn (⊤ : Opens _) s →
            tiltExcess s 0 8 (eLast n) ≤ ε₁ →
            ∃ ν_field : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1)),
              (∀ x ∈ perimeterSupport (⊤ : Opens _) s ∩ ball 0 1,
                ‖ν_field x‖ = 1 ∧
                ‖ν_field x - eLast n‖ ≤
                  C_rot' * Real.sqrt ((2 : ℝ) ^ n * tiltExcess s 0 8 (eLast n)) ∧
                (∀ {r : ℝ}, 0 < r → r ≤ 4 →
                  tiltExcess s x r (ν_field x) ≤
                    C_dec * (r / 4) ^ (2 * α) * ((2 : ℝ) ^ n * tiltExcess s 0 8 (eLast n))) ∧
                (∀ {r : ℝ}, 0 < r → r ≤ 4 →
                  tiltExcess s x r (eLast n) ≤ C_unif * tiltExcess s 0 8 (eLast n))) ∧
              (∀ x ∈ perimeterSupport (⊤ : Opens _) s ∩ ball 0 1,
                ∀ y ∈ perimeterSupport (⊤ : Opens _) s ∩ ball 0 1,
                  ‖ν_field x - ν_field y‖ ≤
                    C_hold * Real.sqrt (tiltExcess s 0 8 (eLast n)) * ‖x - y‖ ^ α) := by
  obtain ⟨α, hα_pos, hα_le, C_rot', hC_rot', C_dec, hC_dec, ε₀, hε₀, hiter⟩ :=
    exists_iterated_tiltExcess_decay hn
  obtain ⟨C_cmp, hC_cmp, hcmp⟩ := norm_sub_sq_le_mul_tiltExcess_add hn
  let C_per : ℝ := (n + 1 : ℝ) * volume.real (ball (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)
  have hC_per_nn : 0 ≤ C_per := by positivity
  let C_unif : ℝ := (2 * C_dec + C_per * C_rot' ^ 2) * (2 : ℝ) ^ n
  have hC_unif_pos : 0 < C_unif := by
    have : 0 < 2 * C_dec := by positivity
    have : 0 ≤ C_per * C_rot' ^ 2 := by positivity
    have : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
    nlinarith
  let K_sq : ℝ := C_cmp * C_dec * (2 : ℝ) ^ n * (1 + (2 : ℝ) ^ n * (2 : ℝ) ^ (2 * α)) /
    (4 : ℝ) ^ (2 * α)
  have hK_sq_pos : 0 < K_sq := by positivity
  let C_hold : ℝ := Real.sqrt K_sq
  have hC_hold_pos : 0 < C_hold := Real.sqrt_pos.mpr hK_sq_pos
  let ε₁ : ℝ := ε₀ / (2 : ℝ) ^ n
  have hε₁_pos : 0 < ε₁ := div_pos hε₀ (by positivity)
  refine ⟨α, hα_pos, hα_le, C_rot', hC_rot', C_dec, hC_dec, C_hold, hC_hold_pos,
    C_unif, hC_unif_pos, ε₁, hε₁_pos, ?_⟩
  intro s hs hE₈_le
  let E₈ : ℝ := tiltExcess s 0 8 (eLast n)
  have hE₈_nn : 0 ≤ E₈ := tiltExcess_nonneg s 0 (by norm_num) (norm_eLast n)
  have hdim : finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) - 1 = n := by
    rw [finrank_euclideanSpace_fin]; omega
  have hex_x : ∀ x : EuclideanSpace ℝ (Fin (n + 1)),
      ∃ w : EuclideanSpace ℝ (Fin (n + 1)),
        x ∈ perimeterSupport (⊤ : Opens _) s ∩ ball 0 1 →
          ‖w‖ = 1 ∧
          ‖w - eLast n‖ ≤ C_rot' * Real.sqrt ((2 : ℝ) ^ n * E₈) ∧
          ∀ {r : ℝ}, 0 < r → r ≤ 4 →
            tiltExcess s x r w ≤ C_dec * (r / 4) ^ (2 * α) * ((2 : ℝ) ^ n * E₈) := by
    intro x
    by_cases hx : x ∈ perimeterSupport (⊤ : Opens _) s ∩ ball 0 1
    · rcases hx with ⟨hx_supp, hx_ball⟩
      have hsub48 : ball x 4 ⊆ ball (0 : EuclideanSpace ℝ (Fin (n + 1))) 8 := fun z hz ↦ by
        rw [mem_ball_zero_iff] at hx_ball ⊢
        rw [mem_ball, dist_eq_norm] at hz
        have htri : ‖z‖ ≤ ‖z - x‖ + ‖x‖ := by
          simpa [sub_add_cancel] using norm_add_le (z - x) x
        linarith
      have hEx4 : tiltExcess s x 4 (eLast n) ≤ (2 : ℝ) ^ n * E₈ := by
        have h1 := tiltExcess_mono_ball s (by norm_num : (0 : ℝ) < 4) hsub48 (norm_eLast n)
        rw [hdim, show (8 : ℝ) / 4 = 2 by norm_num] at h1
        exact h1
      have hEx4_le : tiltExcess s x 4 (eLast n) ≤ ε₀ := by
        refine hEx4.trans ?_
        have h1 := mul_le_mul_of_nonneg_left hE₈_le (show (0 : ℝ) ≤ (2 : ℝ) ^ n by positivity)
        dsimp only [ε₁] at h1
        rwa [mul_div_cancel₀ _ (by positivity)] at h1
      obtain ⟨w, hw_u, hw_d, hw_dec⟩ := hiter (by norm_num) (norm_eLast n) hs hx_supp hEx4_le
      exact ⟨w, fun _ ↦ ⟨hw_u,
        hw_d.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hEx4) hC_rot'.le),
        fun {r} hr hr4 ↦ (hw_dec hr hr4).trans (mul_le_mul_of_nonneg_left hEx4 (by positivity))⟩⟩
    · exact ⟨eLast n, fun h ↦ absurd h hx⟩
  let ν_field : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1)) :=
    fun x ↦ Classical.choose (hex_x x)
  have hν_prop : ∀ x ∈ perimeterSupport (⊤ : Opens _) s ∩ ball 0 1,
      ‖ν_field x‖ = 1 ∧
      ‖ν_field x - eLast n‖ ≤ C_rot' * Real.sqrt ((2 : ℝ) ^ n * E₈) ∧
      ∀ {r : ℝ}, 0 < r → r ≤ 4 →
        tiltExcess s x r (ν_field x) ≤ C_dec * (r / 4) ^ (2 * α) * ((2 : ℝ) ^ n * E₈) :=
    fun x hx ↦ Classical.choose_spec (hex_x x) hx
  refine ⟨ν_field, ?_, ?_⟩
  · intro x hx
    obtain ⟨hu, hd, hdec_x⟩ := hν_prop x hx
    refine ⟨hu, hd, hdec_x, fun {r} hr hr4 ↦ ?_⟩
    have hdir := tiltExcess_mono_direction_ball hs (x₀ := x) hr le_rfl hu (norm_eLast n)
    rw [div_self hr.ne', one_pow, mul_one, norm_sub_rev] at hdir
    have hpow_le1 : (r / 4) ^ (2 * α) ≤ 1 :=
      Real.rpow_le_one (by positivity) ((div_le_one (by norm_num)).mpr hr4) (by positivity)
    have hdec_le : tiltExcess s x r (ν_field x) ≤ C_dec * ((2 : ℝ) ^ n * E₈) :=
      (hdec_x hr hr4).trans (mul_le_mul_of_nonneg_right
        (mul_le_of_le_one_right hC_dec.le hpow_le1) (by positivity))
    have hrot_sq : ‖ν_field x - eLast n‖ ^ 2 ≤ C_rot' ^ 2 * ((2 : ℝ) ^ n * E₈) := by
      have h1 := pow_le_pow_left₀ (norm_nonneg _) hd 2
      rwa [mul_pow, Real.sq_sqrt (by positivity)] at h1
    calc tiltExcess s x r (eLast n)
        ≤ 2 * tiltExcess s x r (ν_field x) + C_per * ‖ν_field x - eLast n‖ ^ 2 := hdir
      _ ≤ 2 * (C_dec * ((2 : ℝ) ^ n * E₈)) + C_per * (C_rot' ^ 2 * ((2 : ℝ) ^ n * E₈)) := by
          gcongr
      _ = C_unif * E₈ := by dsimp only [C_unif]; ring
  · intro x hx y hy
    by_cases hxy : x = y
    · subst hxy; simp [Real.zero_rpow hα_pos.ne']
    · let d : ℝ := ‖x - y‖
      have hd_pos : 0 < d := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
      have hd_lt2 : d < 2 := by
        have hx1 : ‖x‖ < 1 := mem_ball_zero_iff.mp hx.2
        have hy1 : ‖y‖ < 1 := mem_ball_zero_iff.mp hy.2
        exact (norm_sub_le x y).trans_lt (by linarith)
      have hd_le4 : d ≤ 4 := by linarith
      have h2d_le4 : 2 * d ≤ 4 := by linarith
      have hsub_xy : ball x d ⊆ ball y (2 * d) := fun z hz ↦ by
        rw [mem_ball, dist_eq_norm] at hz ⊢
        calc ‖z - y‖ = ‖(z - x) + (x - y)‖ := by congr 1; abel
          _ ≤ ‖z - x‖ + ‖x - y‖ := norm_add_le _ _
          _ < d + d := add_lt_add_of_lt_of_le hz le_rfl
          _ = 2 * d := by ring
      obtain ⟨hux, _, hdec_x⟩ := hν_prop x hx
      obtain ⟨huy, _, hdec_y⟩ := hν_prop y hy
      have h1 := hcmp hd_pos hux huy hs hx.1
      have h2 : tiltExcess s x d (ν_field y) ≤
          (2 : ℝ) ^ n * tiltExcess s y (2 * d) (ν_field y) := by
        have hm := tiltExcess_mono_ball s hd_pos hsub_xy huy
        rw [hdim, mul_div_cancel_right₀ (2 : ℝ) hd_pos.ne'] at hm
        exact hm
      have hdec_x_d := hdec_x hd_pos hd_le4
      have hdec_y_2d := hdec_y (by positivity) h2d_le4
      have hrpow_d : (d / 4) ^ (2 * α) = d ^ (2 * α) / (4 : ℝ) ^ (2 * α) :=
        Real.div_rpow hd_pos.le (by norm_num) _
      have hrpow_2d : (2 * d / 4) ^ (2 * α) =
          (2 : ℝ) ^ (2 * α) * (d ^ (2 * α) / (4 : ℝ) ^ (2 * α)) := by
        rw [mul_div_assoc, Real.mul_rpow (by norm_num) (by positivity), hrpow_d]
      rw [hrpow_d] at hdec_x_d
      rw [hrpow_2d] at hdec_y_2d
      have hsq : ‖ν_field x - ν_field y‖ ^ 2 ≤ K_sq * E₈ * d ^ (2 * α) := by
        have hsum : tiltExcess s x d (ν_field x) + tiltExcess s x d (ν_field y) ≤
            C_dec * (2 : ℝ) ^ n * (1 + (2 : ℝ) ^ n * (2 : ℝ) ^ (2 * α)) / (4 : ℝ) ^ (2 * α) *
              E₈ * d ^ (2 * α) := by
          have h2' := h2.trans (mul_le_mul_of_nonneg_left hdec_y_2d (by positivity))
          have hlin : C_dec * (d ^ (2 * α) / (4 : ℝ) ^ (2 * α)) * ((2 : ℝ) ^ n * E₈) +
              (2 : ℝ) ^ n * (C_dec * ((2 : ℝ) ^ (2 * α) * (d ^ (2 * α) / (4 : ℝ) ^ (2 * α))) *
                ((2 : ℝ) ^ n * E₈)) =
              C_dec * (2 : ℝ) ^ n * (1 + (2 : ℝ) ^ n * (2 : ℝ) ^ (2 * α)) / (4 : ℝ) ^ (2 * α) *
                E₈ * d ^ (2 * α) := by ring
          linarith only [hdec_x_d, h2', hlin]
        refine h1.trans ((mul_le_mul_of_nonneg_left hsum hC_cmp.le).trans_eq ?_)
        dsimp only [K_sq]; ring
      have hrt := Real.sqrt_le_sqrt hsq
      rw [Real.sqrt_sq (norm_nonneg _), Real.sqrt_mul (by positivity),
        Real.sqrt_mul hK_sq_pos.le] at hrt
      refine hrt.trans_eq ?_
      congr 1
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hd_pos.le]
      congr 1; ring

end DensityAndHolderNormal

end TauCeti
