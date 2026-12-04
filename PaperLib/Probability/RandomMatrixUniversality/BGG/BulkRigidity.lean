module

public import PaperLib.Probability.RandomMatrixUniversality.BGG.SpectralEdge
public import PaperLib.Probability.RandomMatrixUniversality.BGG.SpectralCounting

/-!
# Quantitative Eigenvalue Rigidity and `L²` Classical-Location Bounds

Derives optimal deterministic and high-probability eigenvalue rigidity (both pointwise across all
indices `k : Fin N` and in summed `L²` expectation `𝔼[∑_k (λ_k - γ_{N, k})²] ≤ N^{-1 + 9 τ}`)
directly from `SpectralEdge` and `SpectralCounting`.

## Main declarations

* `deterministic_eigenvalue_rigidity`: pointwise rigidity
  `|λ_k - γ_{N, k}| ≤ 37 M k̂^{-1/3} N^{-2/3} + 1_{k̂ ≤ 2 M} E_edge` for all `k : Fin N`.
* `sum_eigenvalue_rigidity_sq_le`: deterministic `L²` sum bound
  `∑_k (λ_k - γ_{N, k})² ≤ 9600 N^{-1 + 8 τ}`.
* `eigenvalue_rigidity_of_subgaussian_pi`, `eigenvalue_rigidity_of_bounded_pi`: combined high-
  probability rigidity, optimal local law, and `L²` expectation bound `≤ N^{-1 + 9 τ}` for
  sub-Gaussian ensembles (`GOE`, `H_t`) and bounded-entry ensembles (truncated Wigner).
-/

public section
noncomputable section

open Complex Filter MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped Matrix NNReal Topology

namespace ProbabilityTheory

/-! ### Quantitative semicircle CDF inversion and deterministic eigenvalue rigidity -/

private lemma cdf_semicircleReal_sub_eq_integral {x y : ℝ} :
    cdf (semicircleReal 0 1) y - cdf (semicircleReal 0 1) x =
      ∫ t in x..y, stdSemicircleDensity t := by
  refine (intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ ↦ hasDerivAt_cdf_semicircleReal_zero_one t) ?_).symm
  refine Continuous.intervalIntegrable ?_ x y
  have hcont : Continuous stdSemicircleDensity := by
    have heq : stdSemicircleDensity = fun t ↦ (2 * Real.pi)⁻¹ * Real.sqrt (4 - t ^ 2) :=
      funext stdSemicircleDensity_def
    rw [heq]; fun_prop
  exact hcont

private lemma semicircle_cdf_diff_ge_pow_three_halves {x y : ℝ}
    (hx : -2 ≤ x) (hxy : x ≤ y) (hy : y ≤ 2) :
    (y - x) * Real.sqrt (y - x) / 20 ≤
      cdf (semicircleReal 0 1) y - cdf (semicircleReal 0 1) x := by
  set d : ℝ := y - x
  have hd : 0 ≤ d := by linarith
  have hpi : 0 < Real.pi := Real.pi_pos
  have hpi_lt : Real.pi < 3.15 := Real.pi_lt_d2
  rw [cdf_semicircleReal_sub_eq_integral]
  have hcont : Continuous stdSemicircleDensity := by
    have heq : stdSemicircleDensity = fun t ↦ (2 * Real.pi)⁻¹ * Real.sqrt (4 - t ^ 2) :=
      funext stdSemicircleDensity_def
    rw [heq]; fun_prop
  have h1 : 0 ≤ ∫ t in x..(x + d / 4), stdSemicircleDensity t :=
    intervalIntegral.integral_nonneg (by linarith) fun t _ ↦ stdSemicircleDensity_nonneg t
  have h3 : 0 ≤ ∫ t in (y - d / 4)..y, stdSemicircleDensity t :=
    intervalIntegral.integral_nonneg (by linarith) fun t _ ↦ stdSemicircleDensity_nonneg t
  have hsplit : ∫ t in x..y, stdSemicircleDensity t =
      (∫ t in x..(x + d / 4), stdSemicircleDensity t) +
      (∫ t in (x + d / 4)..(y - d / 4), stdSemicircleDensity t) +
      (∫ t in (y - d / 4)..y, stdSemicircleDensity t) := by
    rw [intervalIntegral.integral_add_adjacent_intervals (hcont.intervalIntegrable _ _)
        (hcont.intervalIntegrable _ _),
      intervalIntegral.integral_add_adjacent_intervals (hcont.intervalIntegrable _ _)
        (hcont.intervalIntegrable _ _)]
  have hmid : (d / 2) * ((2 * Real.pi)⁻¹ * Real.sqrt (d / 2)) ≤
      ∫ t in (x + d / 4)..(y - d / 4), stdSemicircleDensity t := by
    have hconst : ∫ _t in (x + d / 4)..(y - d / 4), ((2 * Real.pi)⁻¹ * Real.sqrt (d / 2)) =
        (d / 2) * ((2 * Real.pi)⁻¹ * Real.sqrt (d / 2)) := by
      rw [intervalIntegral.integral_const, smul_eq_mul]; congr 1; dsimp only [d]; ring
    rw [← hconst]
    refine intervalIntegral.integral_mono_on (by dsimp only [d]; linarith)
      intervalIntegrable_const (hcont.intervalIntegrable _ _) fun t ht ↦ ?_
    rw [stdSemicircleDensity_def]
    refine mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) (by positivity)
    have h2t : d / 4 ≤ 2 + t := by linarith [ht.1]
    have h2mt : d / 4 ≤ 2 - t := by linarith [ht.2]
    have hsum : (2 + t) + (2 - t) = 4 := by ring
    have hprod : d / 2 ≤ (2 + t) * (2 - t) := by
      by_cases hsign : 0 ≤ t
      · nlinarith
      · nlinarith
    linarith
  have hconst_le : d * Real.sqrt d / 20 ≤ (d / 2) * ((2 * Real.pi)⁻¹ * Real.sqrt (d / 2)) := by
    have hsq2 : Real.sqrt (d / 2) = Real.sqrt d / Real.sqrt 2 := Real.sqrt_div hd 2
    rw [hsq2]
    have hs2_lt : Real.sqrt 2 < 1.42 := by
      rw [Real.sqrt_lt' (by norm_num)]; norm_num
    have hs2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr zero_lt_two
    have hden_lt : 4 * Real.pi * Real.sqrt 2 < 20 := by nlinarith
    have hrew : (d / 2) * ((2 * Real.pi)⁻¹ * (Real.sqrt d / Real.sqrt 2)) =
        d * Real.sqrt d / (4 * Real.pi * Real.sqrt 2) := by
      field_simp [hpi.ne', hs2_pos.ne']; ring
    rw [hrew]
    exact div_le_div_of_nonneg_left (mul_nonneg hd (Real.sqrt_nonneg d)) (by positivity) hden_lt.le
  linarith

private lemma abs_sub_le_of_cdf_semicircleReal {x γ : ℝ}
    (hx : x ∈ Icc (-2 : ℝ) 2) (hγ : γ ∈ Ioo (-2 : ℝ) 2) :
    |x - γ| ≤ 29 * |cdf (semicircleReal 0 1) x - cdf (semicircleReal 0 1) γ| /
      Real.sqrt (2 - |γ|) := by
  set d : ℝ := |x - γ|
  set r : ℝ := 2 - |γ|
  have hr : 0 < r := by
    dsimp only [r]; have := abs_lt.mpr hγ; linarith
  have hsr : 0 < Real.sqrt r := Real.sqrt_pos.mpr hr
  have hpi : 0 < Real.pi := Real.pi_pos
  have hpi_lt : Real.pi < 3.15 := Real.pi_lt_d2
  have hmon : ∀ a b : ℝ, a ∈ Icc (-2 : ℝ) 2 → b ∈ Icc (-2 : ℝ) 2 → a ≤ b →
      cdf (semicircleReal 0 1) a ≤ cdf (semicircleReal 0 1) b := fun a b ha hb hab ↦
    strictMonoOn_cdf_semicircleReal_zero_one.monotoneOn ha hb hab
  have hcdf_abs : |cdf (semicircleReal 0 1) x - cdf (semicircleReal 0 1) γ| =
      cdf (semicircleReal 0 1) (max x γ) - cdf (semicircleReal 0 1) (min x γ) := by
    rcases le_total x γ with hle | hle
    · rw [max_eq_right hle, min_eq_left hle, abs_sub_comm,
        abs_of_nonneg (sub_nonneg.mpr (hmon x γ hx ⟨hγ.1.le, hγ.2.le⟩ hle))]
    · rw [max_eq_left hle, min_eq_right hle,
        abs_of_nonneg (sub_nonneg.mpr (hmon γ x ⟨hγ.1.le, hγ.2.le⟩ hx hle))]
  have hmin_mem : -2 ≤ min x γ := le_min hx.1 hγ.1.le
  have hmax_mem : max x γ ≤ 2 := max_le hx.2 hγ.2.le
  have hdiff_eq : max x γ - min x γ = d := by
    dsimp only [d]; rcases le_total x γ with hle | hle
    · rw [max_eq_right hle, min_eq_left hle, abs_sub_comm, abs_of_nonneg (by linarith)]
    · rw [max_eq_left hle, min_eq_right hle, abs_of_nonneg (by linarith)]
  by_cases hsmall : d ≤ r / 2
  · have hcont : Continuous stdSemicircleDensity := by
      have heq : stdSemicircleDensity = fun t ↦ (2 * Real.pi)⁻¹ * Real.sqrt (4 - t ^ 2) :=
        funext stdSemicircleDensity_def
      rw [heq]; fun_prop
    have hlow : d * ((2 * Real.pi)⁻¹ * Real.sqrt r) ≤
        cdf (semicircleReal 0 1) (max x γ) - cdf (semicircleReal 0 1) (min x γ) := by
      rw [cdf_semicircleReal_sub_eq_integral]
      have hconst : ∫ _t in (min x γ)..(max x γ), ((2 * Real.pi)⁻¹ * Real.sqrt r) =
          d * ((2 * Real.pi)⁻¹ * Real.sqrt r) := by
        rw [intervalIntegral.integral_const, smul_eq_mul, hdiff_eq]
      rw [← hconst]
      refine intervalIntegral.integral_mono_on (min_le_max)
        intervalIntegrable_const (hcont.intervalIntegrable _ _) fun t ht ↦ ?_
      rw [stdSemicircleDensity_def]
      refine mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) (by positivity)
      have ht_dist : |t - γ| ≤ d := by
        rw [abs_le]
        rcases le_total x γ with hle | hle
        · rw [min_eq_left hle, max_eq_right hle] at ht
          have : d = γ - x := by dsimp only [d]; rw [abs_sub_comm, abs_of_nonneg (by linarith)]
          constructor <;> linarith [ht.1, ht.2]
        · rw [min_eq_right hle, max_eq_left hle] at ht
          have : d = x - γ := by dsimp only [d]; rw [abs_of_nonneg (by linarith)]
          constructor <;> linarith [ht.1, ht.2]
      have ht_abs : |t| ≤ 2 - r / 2 := by
        have htri : |t| ≤ |γ| + |t - γ| := by
          simpa [add_sub_cancel] using abs_add_le γ (t - γ)
        dsimp only [r] at hsmall ⊢; linarith
      have h2mt : r / 2 ≤ 2 - |t| := by linarith
      have h2pt : 2 ≤ 2 + |t| := by linarith [abs_nonneg t]
      have hsq : 4 - t ^ 2 = (2 - |t|) * (2 + |t|) := by
        rw [← sq_abs t]; ring
      rw [hsq]; nlinarith
    rw [hcdf_abs, le_div_iff₀ hsr]
    have hmul : d * Real.sqrt r ≤ 2 * Real.pi *
        (cdf (semicircleReal 0 1) (max x γ) - cdf (semicircleReal 0 1) (min x γ)) := by
      have := mul_le_mul_of_nonneg_left hlow (by positivity : 0 ≤ 2 * Real.pi)
      have hsimp : 2 * Real.pi * (d * ((2 * Real.pi)⁻¹ * Real.sqrt r)) = d * Real.sqrt r := by
        field_simp [hpi.ne']
      linarith
    have hnn : 0 ≤ cdf (semicircleReal 0 1) (max x γ) - cdf (semicircleReal 0 1) (min x γ) :=
      sub_nonneg.mpr (hmon _ _ ⟨hmin_mem, (min_le_max).trans hmax_mem⟩
        ⟨hmin_mem.trans min_le_max, hmax_mem⟩ min_le_max)
    nlinarith
  · push Not at hsmall
    have h32 := semicircle_cdf_diff_ge_pow_three_halves hmin_mem min_le_max hmax_mem
    rw [hdiff_eq] at h32
    have hsd : Real.sqrt r / Real.sqrt 2 ≤ Real.sqrt d := by
      rw [← Real.sqrt_div hr.le 2]
      exact Real.sqrt_le_sqrt hsmall.le
    have hs2_lt : Real.sqrt 2 < 1.42 := by
      rw [Real.sqrt_lt' (by norm_num)]; norm_num
    have hs2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr zero_lt_two
    have hd_nn : 0 ≤ d := abs_nonneg _
    have h1 : d * (Real.sqrt r / Real.sqrt 2) / 20 ≤
        cdf (semicircleReal 0 1) (max x γ) - cdf (semicircleReal 0 1) (min x γ) := by
      calc d * (Real.sqrt r / Real.sqrt 2) / 20
          ≤ d * Real.sqrt d / 20 := by gcongr
        _ ≤ cdf (semicircleReal 0 1) (max x γ) - cdf (semicircleReal 0 1) (min x γ) := h32
    rw [hcdf_abs, le_div_iff₀ hsr]
    have h2 : d * Real.sqrt r ≤ 20 * Real.sqrt 2 *
        (cdf (semicircleReal 0 1) (max x γ) - cdf (semicircleReal 0 1) (min x γ)) := by
      have := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 20 * Real.sqrt 2)
      have hsimp : 20 * Real.sqrt 2 * (d * (Real.sqrt r / Real.sqrt 2) / 20) = d * Real.sqrt r := by
        field_simp [hs2_pos.ne']
      linarith
    have hnn : 0 ≤ cdf (semicircleReal 0 1) (max x γ) - cdf (semicircleReal 0 1) (min x γ) :=
      sub_nonneg.mpr (hmon _ _ ⟨hmin_mem, (min_le_max).trans hmax_mem⟩
        ⟨hmin_mem.trans min_le_max, hmax_mem⟩ min_le_max)
    nlinarith

private lemma min_cdf_semicircleReal_le_mul_sqrt {γ : ℝ} (hγ : γ ∈ Icc (-2 : ℝ) 2) :
    min (cdf (semicircleReal 0 1) γ) (1 - cdf (semicircleReal 0 1) γ) ≤
      (2 - |γ|) * Real.sqrt (2 - |γ|) := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hcont : Continuous stdSemicircleDensity := by
    have heq : stdSemicircleDensity = fun t ↦ (2 * Real.pi)⁻¹ * Real.sqrt (4 - t ^ 2) :=
      funext stdSemicircleDensity_def
    rw [heq]; fun_prop
  have hleft (x : ℝ) (hx1 : -2 ≤ x) (hx2 : x ≤ 2) :
      cdf (semicircleReal 0 1) x ≤ (2 + x) * Real.sqrt (2 + x) := by
    have hsub : cdf (semicircleReal 0 1) x = ∫ t in (-2 : ℝ)..x, stdSemicircleDensity t := by
      have h := cdf_semicircleReal_sub_eq_integral (x := -2) (y := x)
      rw [cdf_semicircleReal_zero_one_of_le_neg_two le_rfl, sub_zero] at h
      exact h
    rw [hsub]
    calc ∫ t in (-2 : ℝ)..x, stdSemicircleDensity t
        ≤ ∫ _t in (-2 : ℝ)..x, (Real.pi⁻¹ * Real.sqrt (2 + x)) := by
          refine intervalIntegral.integral_mono_on hx1 (hcont.intervalIntegrable _ _)
            intervalIntegrable_const fun t ht ↦ ?_
          rw [stdSemicircleDensity_def]
          have h4 : 4 - t ^ 2 ≤ 4 * (2 + x) := by
            have h2mt : 2 - t ≤ 4 := by linarith [ht.1]
            have h2pt : 2 + t ≤ 2 + x := by linarith [ht.2]
            have h2pt_nn : 0 ≤ 2 + t := by linarith [ht.1]
            nlinarith
          have hsq : Real.sqrt (4 - t ^ 2) ≤ 2 * Real.sqrt (2 + x) := by
            calc Real.sqrt (4 - t ^ 2) ≤ Real.sqrt (4 * (2 + x)) := Real.sqrt_le_sqrt h4
              _ = Real.sqrt 4 * Real.sqrt (2 + x) := Real.sqrt_mul (by norm_num) _
              _ = 2 * Real.sqrt (2 + x) := by
                  rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
          have hinv : (2 * Real.pi)⁻¹ * (2 * Real.sqrt (2 + x)) =
              Real.pi⁻¹ * Real.sqrt (2 + x) := by field_simp [hpi.ne']
          calc (2 * Real.pi)⁻¹ * Real.sqrt (4 - t ^ 2)
              ≤ (2 * Real.pi)⁻¹ * (2 * Real.sqrt (2 + x)) :=
                mul_le_mul_of_nonneg_left hsq (by positivity)
            _ = Real.pi⁻¹ * Real.sqrt (2 + x) := hinv
      _ = (2 + x) * (Real.pi⁻¹ * Real.sqrt (2 + x)) := by
          rw [intervalIntegral.integral_const, smul_eq_mul]; ring
      _ ≤ (2 + x) * Real.sqrt (2 + x) := by
          have hpi_inv : Real.pi⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
          exact mul_le_mul_of_nonneg_left
            (mul_le_of_le_one_left (Real.sqrt_nonneg _) hpi_inv) (by linarith)
  by_cases hsign : γ ≤ 0
  · rw [abs_of_nonpos hsign, sub_neg_eq_add]
    exact (min_le_left _ _).trans (hleft γ hγ.1 hγ.2)
  · push Not at hsign
    rw [abs_of_pos hsign]
    have hneg : 1 - cdf (semicircleReal 0 1) γ = cdf (semicircleReal 0 1) (-γ) :=
      (cdf_semicircleReal_zero_one_neg γ).symm
    rw [hneg]
    exact (min_le_right _ _).trans (by
      simpa [sub_eq_add_neg] using hleft (-γ) (by linarith [hγ.2]) (by linarith [hγ.1]))

private lemma sqrt_two_sub_abs_classicalLocation_ge {N : ℕ} (k : Fin N) :
    ((min (k.val + 1) (N - k.val) : ℝ) / (2 * (N : ℝ))) ^ (1 / 3 : ℝ) ≤
      Real.sqrt (2 - |semicircleClassicalLocation N k|) := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (Fin.pos k)
  set γ : ℝ := semicircleClassicalLocation N k
  have hγ_mem : γ ∈ Ioo (-2 : ℝ) 2 := semicircleClassicalLocation_mem_Ioo N k
  have hr_pos : 0 < 2 - |γ| := by have := abs_lt.mpr hγ_mem; linarith
  have hcdf_γ : cdf (semicircleReal 0 1) γ = ((N - k.val : ℝ) - 1 / 2) / (N : ℝ) := by
    dsimp only [γ]; rw [semicircleClassicalLocation_def]
    have hlv : (((N - k.val : ℝ) - 1 / 2) / (N : ℝ)) ∈ Ioo (0 : ℝ) 1 := by
      have hk_le : (k.val : ℝ) + 1 ≤ N := by exact_mod_cast k.isLt
      exact ⟨div_pos (by linarith) hN_pos,
        (div_lt_one hN_pos).mpr (by linarith [Nat.cast_nonneg (α := ℝ) k.val])⟩
    exact cdf_semicircleQuantile hlv
  have h1_sub : 1 - cdf (semicircleReal 0 1) γ = ((k.val : ℝ) + 1 / 2) / (N : ℝ) := by
    rw [hcdf_γ]; field_simp [hN_pos.ne']; ring
  have hk_cast : ((N - k.val : ℕ) : ℝ) = (N : ℝ) - (k.val : ℝ) :=
    Nat.cast_sub k.isLt.le
  have hmin_ge : (min (k.val + 1) (N - k.val) : ℝ) / (2 * (N : ℝ)) ≤
      min (cdf (semicircleReal 0 1) γ) (1 - cdf (semicircleReal 0 1) γ) := by
    rw [le_min_iff, h1_sub, hcdf_γ]
    constructor
    · have hle : (min (k.val + 1) (N - k.val) : ℝ) ≤ (N : ℝ) - (k.val : ℝ) := by
        rw [← hk_cast]; exact_mod_cast min_le_right (k.val + 1) (N - k.val)
      have h1 : (1 : ℝ) ≤ (N : ℝ) - (k.val : ℝ) := by
        have : 1 ≤ N - k.val := by omega
        rw [← hk_cast]; exact_mod_cast this
      rw [div_le_div_iff₀ (by positivity) hN_pos]; nlinarith
    · have hle : (min (k.val + 1) (N - k.val) : ℝ) ≤ (k.val : ℝ) + 1 :=
        min_le_left _ _
      rw [div_le_div_iff₀ (by positivity) hN_pos]; nlinarith
  have hcube : (min (k.val + 1) (N - k.val) : ℝ) / (2 * (N : ℝ)) ≤
      (Real.sqrt (2 - |γ|)) ^ 3 := by
    have hsq3 : (Real.sqrt (2 - |γ|)) ^ 3 = (2 - |γ|) * Real.sqrt (2 - |γ|) := by
      rw [pow_succ, Real.sq_sqrt hr_pos.le]
    rw [hsq3]
    exact hmin_ge.trans (min_cdf_semicircleReal_le_mul_sqrt ⟨hγ_mem.1.le, hγ_mem.2.le⟩)
  have hmin_nn : (0 : ℝ) ≤ min ((k.val : ℝ) + 1) ((N : ℝ) - k.val) :=
    le_min (by positivity) (by rw [← hk_cast]; exact Nat.cast_nonneg _)
  have hpow := Real.rpow_le_rpow (div_nonneg hmin_nn (by positivity)) hcube
    (by norm_num : (0 : ℝ) ≤ 1 / 3)
  calc ((min (k.val + 1) (N - k.val) : ℝ) / (2 * (N : ℝ))) ^ (1 / 3 : ℝ)
      ≤ ((Real.sqrt (2 - |γ|)) ^ 3) ^ (1 / 3 : ℝ) := hpow
    _ = Real.sqrt (2 - |γ|) := by
        rw [← Real.rpow_natCast (Real.sqrt _) 3, ← Real.rpow_mul (Real.sqrt_nonneg _)]
        norm_num

/-- **Deterministic pointwise eigenvalue rigidity**: from spectral confinement
`|λ_k| ≤ 2 + E_edge ≤ 3` and the uniform empirical CDF bound `|F_A(E) - F_sc(E)| ≤ M / N` on
`[-3, 3]`, every ordered eigenvalue satisfies sharp bulk-and-edge rigidity against its classical
semicircle location `semicircleClassicalLocation N k`. -/
theorem deterministic_eigenvalue_rigidity {N : ℕ} [Nonempty (Fin N)] (hN : 1 ≤ N)
    {A : Matrix (Fin N) (Fin N) ℂ} (hA : A.IsHermitian)
    {M E_edge : ℝ} (hM : 0 ≤ M) (hE_nn : 0 ≤ E_edge) (hE_le : 2 + E_edge ≤ 3)
    (hspec : ∀ k : Fin (Fintype.card (Fin N)), |hA.eigenvalues₀ k| ≤ 2 + E_edge)
    (hcdf : ∀ E ∈ Icc (-3 : ℝ) 3,
      |cdf (A.spectralMeasure hA : Measure ℝ) E - cdf (semicircleReal 0 1) E| ≤ M / (N : ℝ))
    (k : Fin N) :
    let lam := hA.eigenvalues₀ (k.cast (Fintype.card_fin N).symm)
    let γk := semicircleClassicalLocation N k
    let k_hat : ℕ := min (k.val + 1) (N - k.val)
    |cdf (semicircleReal 0 1) lam - cdf (semicircleReal 0 1) γk| ≤ M / (N : ℝ) ∧
    |lam - γk| ≤ 37 * M * (k_hat : ℝ) ^ (-(1 / 3 : ℝ)) * (N : ℝ) ^ (-(2 / 3 : ℝ)) +
      if (k_hat : ℝ) ≤ 2 * M then E_edge else 0 := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  set lam : ℝ := hA.eigenvalues₀ (k.cast (Fintype.card_fin N).symm)
  set γk : ℝ := semicircleClassicalLocation N k
  set k_hat : ℕ := min (k.val + 1) (N - k.val)
  have hlam_bd : |lam| ≤ 2 + E_edge := hspec (k.cast (Fintype.card_fin N).symm)
  have hlam_mem3 : lam ∈ Icc (-3 : ℝ) 3 := abs_le.mp (hlam_bd.trans hE_le)
  have hγ_mem : γk ∈ Ioo (-2 : ℝ) 2 := semicircleClassicalLocation_mem_Ioo N k
  have hcdf_γ : cdf (semicircleReal 0 1) γk = ((N - k.val : ℝ) - 1 / 2) / (N : ℝ) := by
    dsimp only [γk]; rw [semicircleClassicalLocation_def]
    have hlv : (((N - k.val : ℝ) - 1 / 2) / (N : ℝ)) ∈ Ioo (0 : ℝ) 1 := by
      have hk_le : (k.val : ℝ) + 1 ≤ N := by exact_mod_cast k.isLt
      exact ⟨div_pos (by linarith) hN_pos,
        (div_lt_one hN_pos).mpr (by linarith [Nat.cast_nonneg (α := ℝ) k.val])⟩
    exact cdf_semicircleQuantile hlv
  have hcdf_card (E : ℝ) : cdf (A.spectralMeasure hA : Measure ℝ) E =
      ((Finset.univ.filter fun j : Fin N ↦
        hA.eigenvalues₀ (j.cast (Fintype.card_fin N).symm) ≤ E).card : ℝ) / (N : ℝ) := by
    rw [cdf_eq_real, hA.spectralMeasure_real_Iic]
    congr 1
    · norm_cast
      refine Finset.card_bij (fun j _ ↦ j.cast (Fintype.card_fin N))
        (fun j hj ↦ ?_) (fun _ _ _ _ h ↦ by simpa using h) (fun j hj ↦ ?_)
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
        simpa using hj
      · refine ⟨j.cast (Fintype.card_fin N).symm, ?_, by simp⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
        exact hj
    · exact congr_arg Nat.cast (Fintype.card_fin N)
  have hlo_cdf : cdf (semicircleReal 0 1) γk - cdf (semicircleReal 0 1) lam ≤ M / (N : ℝ) := by
    have hsub : (Finset.univ.filter fun j : Fin N ↦ k ≤ j) ⊆
        Finset.univ.filter fun j : Fin N ↦
          hA.eigenvalues₀ (j.cast (Fintype.card_fin N).symm) ≤ lam := by
      intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
      exact hA.eigenvalues₀_antitone (show k.cast (Fintype.card_fin N).symm ≤
        j.cast (Fintype.card_fin N).symm from hj)
    have hcard_ge : N - k.val ≤
        (Finset.univ.filter fun j : Fin N ↦
          hA.eigenvalues₀ (j.cast (Fintype.card_fin N).symm) ≤ lam).card := by
      have hcard_tail : (Finset.univ.filter fun j : Fin N ↦ k ≤ j).card = N - k.val := by
        have hbij : (Finset.univ.filter fun j : Fin N ↦ k ≤ j).card =
            (Finset.Ico k.val N).card := by
          refine Finset.card_bij (fun j _ ↦ j.val)
            (fun j hj ↦ Finset.mem_Ico.mpr ⟨(Finset.mem_filter.mp hj).2, j.isLt⟩)
            (fun _ _ _ _ h ↦ Fin.ext h)
            (fun m hm ↦ ⟨⟨m, (Finset.mem_Ico.mp hm).2⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_Ico.mp hm).1⟩, rfl⟩)
        rw [hbij, Nat.card_Ico]
      exact hcard_tail ▸ Finset.card_le_card hsub
    have hcdf_A_ge : ((N - k.val : ℝ)) / (N : ℝ) ≤ cdf (A.spectralMeasure hA : Measure ℝ) lam := by
      rw [hcdf_card lam]
      refine div_le_div_of_nonneg_right ?_ hN_pos.le
      rw [← Nat.cast_sub k.isLt.le]
      exact_mod_cast hcard_ge
    have hdiff := (abs_sub_le_iff.mp (hcdf lam hlam_mem3)).1
    have hγ_le : cdf (semicircleReal 0 1) γk ≤ ((N - k.val : ℝ)) / (N : ℝ) := by
      rw [hcdf_γ]; exact div_le_div_of_nonneg_right (by linarith) hN_pos.le
    linarith
  have hhi_cdf : cdf (semicircleReal 0 1) lam - cdf (semicircleReal 0 1) γk ≤ M / (N : ℝ) := by
    by_cases hneg3 : lam = -3
    · rw [hneg3, cdf_semicircleReal_zero_one_of_le_neg_two (by norm_num)]
      have h0 : 0 ≤ cdf (semicircleReal 0 1) γk := cdf_nonneg _ _
      have hMN : 0 ≤ M / (N : ℝ) := div_nonneg hM hN_pos.le
      linarith
    · have hgt3 : -3 < lam := lt_of_le_of_ne hlam_mem3.1 (Ne.symm hneg3)
      have hfor (E : ℝ) (hE_lo : -3 ≤ E) (hE_lt : E < lam) :
          cdf (semicircleReal 0 1) E - cdf (semicircleReal 0 1) γk ≤ M / (N : ℝ) := by
        have hsub : (Finset.univ.filter fun j : Fin N ↦
            hA.eigenvalues₀ (j.cast (Fintype.card_fin N).symm) ≤ E) ⊆
            Finset.univ.filter fun j : Fin N ↦ k < j := by
          intro j hj
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
          by_contra hnot
          push Not at hnot
          have hge : lam ≤ hA.eigenvalues₀ (j.cast (Fintype.card_fin N).symm) :=
            hA.eigenvalues₀_antitone (show j.cast (Fintype.card_fin N).symm ≤
              k.cast (Fintype.card_fin N).symm from hnot)
          linarith
        have hcard_lt : (Finset.univ.filter fun j : Fin N ↦ k < j).card = N - (k.val + 1) := by
          have hbij : (Finset.univ.filter fun j : Fin N ↦ k < j).card =
              (Finset.Ico (k.val + 1) N).card := by
            refine Finset.card_bij (fun j _ ↦ j.val)
              (fun j hj ↦ Finset.mem_Ico.mpr ⟨(Finset.mem_filter.mp hj).2, j.isLt⟩)
              (fun _ _ _ _ h ↦ Fin.ext h)
              (fun m hm ↦ ⟨⟨m, (Finset.mem_Ico.mp hm).2⟩,
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_Ico.mp hm).1⟩, rfl⟩)
          rw [hbij, Nat.card_Ico]
        have hcdf_A_le : cdf (A.spectralMeasure hA : Measure ℝ) E ≤
            cdf (semicircleReal 0 1) γk := by
          rw [hcdf_card E, hcdf_γ]
          refine div_le_div_of_nonneg_right ?_ hN_pos.le
          have hc : ((Finset.univ.filter fun j : Fin N ↦
              hA.eigenvalues₀ (j.cast (Fintype.card_fin N).symm) ≤ E).card : ℝ) ≤
              ((N - (k.val + 1) : ℕ) : ℝ) := by
            exact_mod_cast (Finset.card_le_card hsub).trans_eq hcard_lt
          rw [Nat.cast_sub k.isLt, Nat.cast_succ] at hc
          linarith
        have hdiff := (abs_sub_le_iff.mp (hcdf E ⟨hE_lo, hE_lt.le.trans hlam_mem3.2⟩)).2
        linarith
      let seq : ℕ → ℝ := fun n ↦ max (-3) (lam - ((n : ℝ) + 1)⁻¹)
      have hseq_tend : Tendsto seq atTop (𝓝 lam) := by
        have hinv : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝 (0 : ℝ)) :=
          tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
        have h1 : Tendsto (fun n : ℕ ↦ lam - ((n : ℝ) + 1)⁻¹) atTop (𝓝 lam) := by
          simpa only [sub_zero] using (tendsto_const_nhds (x := lam)).sub hinv
        have h2 : Tendsto seq atTop (𝓝 (max (-3 : ℝ) lam)) :=
          (tendsto_const_nhds (x := (-3 : ℝ))).max h1
        rwa [max_eq_right hgt3.le] at h2
      have hcont := (hasDerivAt_cdf_semicircleReal_zero_one lam).continuousAt.tendsto.comp hseq_tend
      exact le_of_tendsto (hcont.sub tendsto_const_nhds) (Eventually.of_forall fun n ↦
        hfor (seq n) (le_max_left _ _) (max_lt hgt3 (by
          have : (0 : ℝ) < ((n : ℝ) + 1)⁻¹ := by positivity
          linarith)))
  have hcdf_diff : |cdf (semicircleReal 0 1) lam - cdf (semicircleReal 0 1) γk| ≤ M / (N : ℝ) :=
    abs_le.mpr ⟨by linarith, hhi_cdf⟩
  refine ⟨hcdf_diff, ?_⟩
  set lamc : ℝ := max (-2) (min 2 lam)
  have hlamc_mem : lamc ∈ Icc (-2 : ℝ) 2 :=
    ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
  have hcdf_clamp : cdf (semicircleReal 0 1) lamc = cdf (semicircleReal 0 1) lam := by
    by_cases h1 : lam < -2
    · have : lamc = -2 := by dsimp only [lamc]; rw [min_eq_right (by linarith), max_eq_left h1.le]
      rw [this, cdf_semicircleReal_zero_one_of_le_neg_two le_rfl,
        cdf_semicircleReal_zero_one_of_le_neg_two h1.le]
    · by_cases h2 : 2 < lam
      · have : lamc = 2 := by dsimp only [lamc]; rw [min_eq_left h2.le, max_eq_right (by norm_num)]
        rw [this, cdf_semicircleReal_zero_one_of_two_le le_rfl,
          cdf_semicircleReal_zero_one_of_two_le h2.le]
      · push Not at h1 h2
        have : lamc = lam := by dsimp only [lamc]; rw [min_eq_right h2, max_eq_right h1]
        rw [this]
  have hclamp_diff : |lamc - γk| ≤
      37 * M * (k_hat : ℝ) ^ (-(1 / 3 : ℝ)) * (N : ℝ) ^ (-(2 / 3 : ℝ)) := by
    have h1 := abs_sub_le_of_cdf_semicircleReal hlamc_mem hγ_mem
    rw [hcdf_clamp] at h1
    have hkh_pos : (0 : ℝ) < k_hat := by
      have : 1 ≤ k_hat := le_min (Nat.succ_pos _) (by omega)
      exact_mod_cast this
    have hkh_eq : (k_hat : ℝ) = min ((k.val : ℝ) + 1) ((N : ℝ) - (k.val : ℝ)) := by
      dsimp only [k_hat]
      rw [Nat.cast_min, Nat.cast_add, Nat.cast_one, Nat.cast_sub k.isLt.le]
    have hsr_ge : ((k_hat : ℝ) / (2 * (N : ℝ))) ^ (1 / 3 : ℝ) ≤ Real.sqrt (2 - |γk|) := by
      rw [hkh_eq]; exact sqrt_two_sub_abs_classicalLocation_ge k
    have hsr_pos : 0 < Real.sqrt (2 - |γk|) :=
      Real.sqrt_pos.mpr (by have := abs_lt.mpr hγ_mem; linarith)
    have hdiv_pos : 0 < ((k_hat : ℝ) / (2 * (N : ℝ))) ^ (1 / 3 : ℝ) :=
      Real.rpow_pos_of_pos (div_pos hkh_pos (by positivity)) _
    have h2 : |lamc - γk| ≤
        29 * (M / (N : ℝ)) / (((k_hat : ℝ) / (2 * (N : ℝ))) ^ (1 / 3 : ℝ)) := by
      calc |lamc - γk|
          ≤ 29 * |cdf (semicircleReal 0 1) lam - cdf (semicircleReal 0 1) γk| /
              Real.sqrt (2 - |γk|) := h1
        _ ≤ 29 * (M / (N : ℝ)) / Real.sqrt (2 - |γk|) := by gcongr
        _ ≤ 29 * (M / (N : ℝ)) / (((k_hat : ℝ) / (2 * (N : ℝ))) ^ (1 / 3 : ℝ)) := by
            gcongr
    have h213 : (2 : ℝ) ^ (1 / 3 : ℝ) ≤ 37 / 29 := by
      have hc : ((2 : ℝ) ^ (1 / 3 : ℝ)) ^ 3 ≤ (37 / 29 : ℝ) ^ 3 := by
        rw [← Real.rpow_natCast ((2 : ℝ) ^ _) 3, ← Real.rpow_mul zero_le_two]
        norm_num
      exact le_of_pow_le_pow_left₀ (by norm_num : 3 ≠ 0) (by norm_num) hc
    have hrew : 29 * (M / (N : ℝ)) / (((k_hat : ℝ) / (2 * (N : ℝ))) ^ (1 / 3 : ℝ)) =
        29 * (2 : ℝ) ^ (1 / 3 : ℝ) * M * (k_hat : ℝ) ^ (-(1 / 3 : ℝ)) *
          (N : ℝ) ^ (-(2 / 3 : ℝ)) := by
      rw [Real.div_rpow hkh_pos.le (by positivity), Real.mul_rpow zero_le_two hN_pos.le,
        Real.rpow_neg hkh_pos.le, Real.rpow_neg hN_pos.le]
      have hN_pow : (N : ℝ) ^ (1 / 3 : ℝ) / (N : ℝ) = ((N : ℝ) ^ (2 / 3 : ℝ))⁻¹ := by
        rw [← Real.rpow_neg hN_pos.le, div_eq_mul_inv, ← Real.rpow_neg_one,
          ← Real.rpow_add hN_pos]
        congr 1; norm_num
      have h2p : (2 : ℝ) ^ (1 / 3 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos zero_lt_two _).ne'
      have hkp : (k_hat : ℝ) ^ (1 / 3 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hkh_pos _).ne'
      have hNp : (N : ℝ) ^ (1 / 3 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hN_pos _).ne'
      calc 29 * (M / (N : ℝ)) / ((k_hat : ℝ) ^ (1 / 3 : ℝ) / ((2 : ℝ) ^ (1 / 3 : ℝ) *
              (N : ℝ) ^ (1 / 3 : ℝ)))
          = 29 * (2 : ℝ) ^ (1 / 3 : ℝ) * M * ((k_hat : ℝ) ^ (1 / 3 : ℝ))⁻¹ *
              ((N : ℝ) ^ (1 / 3 : ℝ) / (N : ℝ)) := by
            field_simp [hN_pos.ne', h2p, hkp, hNp]
        _ = 29 * (2 : ℝ) ^ (1 / 3 : ℝ) * M * ((k_hat : ℝ) ^ (1 / 3 : ℝ))⁻¹ *
              ((N : ℝ) ^ (2 / 3 : ℝ))⁻¹ := by rw [hN_pow]
    refine h2.trans ?_
    rw [hrew]
    have hcoeff : 29 * (2 : ℝ) ^ (1 / 3 : ℝ) ≤ 37 := by linarith
    gcongr
  have htail_diff : |lam - lamc| ≤ if (k_hat : ℝ) ≤ 2 * M then E_edge else 0 := by
    by_cases hin : |lam| ≤ 2
    · have hlam_eq : lamc = lam := by
        have h := abs_le.mp hin
        dsimp only [lamc]; rw [min_eq_right h.2, max_eq_right h.1]
      rw [hlam_eq, sub_self, abs_zero]
      split_ifs <;> linarith
    · push Not at hin
      have hkh_le : (k_hat : ℝ) ≤ 2 * M := by
        have hmin_ge : (k_hat : ℝ) / (2 * (N : ℝ)) ≤
            min (cdf (semicircleReal 0 1) γk) (1 - cdf (semicircleReal 0 1) γk) := by
          have hk_cast : ((N - k.val : ℕ) : ℝ) = (N : ℝ) - (k.val : ℝ) := Nat.cast_sub k.isLt.le
          have h1_sub : 1 - cdf (semicircleReal 0 1) γk = ((k.val : ℝ) + 1 / 2) / (N : ℝ) := by
            rw [hcdf_γ]; field_simp [hN_pos.ne']; ring
          rw [le_min_iff, h1_sub, hcdf_γ]
          constructor
          · have hle : (k_hat : ℝ) ≤ (N : ℝ) - (k.val : ℝ) := by
              rw [← hk_cast]; exact_mod_cast min_le_right (k.val + 1) (N - k.val)
            have h1 : (1 : ℝ) ≤ (N : ℝ) - (k.val : ℝ) := by
              have : 1 ≤ N - k.val := by omega
              rw [← hk_cast]; exact_mod_cast this
            rw [div_le_div_iff₀ (by positivity) hN_pos]; nlinarith
          · have hle : (k_hat : ℝ) ≤ (k.val : ℝ) + 1 := by
              exact_mod_cast min_le_left (k.val + 1) (N - k.val)
            rw [div_le_div_iff₀ (by positivity) hN_pos]; nlinarith
        have hmin_le : min (cdf (semicircleReal 0 1) γk) (1 - cdf (semicircleReal 0 1) γk) ≤
            M / (N : ℝ) := by
          rcases lt_abs.mp hin with hgt2 | hltm2
          · have hc1 : cdf (semicircleReal 0 1) lam = 1 :=
              cdf_semicircleReal_zero_one_of_two_le hgt2.le
            rw [hc1] at hcdf_diff
            have h1 := (abs_le.mp hcdf_diff).2
            exact (min_le_right _ _).trans h1
          · have hc0 : cdf (semicircleReal 0 1) lam = 0 :=
              cdf_semicircleReal_zero_one_of_le_neg_two (by linarith)
            rw [hc0, zero_sub, abs_neg, abs_of_nonneg (cdf_nonneg _ _)] at hcdf_diff
            exact (min_le_left _ _).trans hcdf_diff
        have hcomb := hmin_ge.trans hmin_le
        rw [div_le_div_iff₀ (by positivity) hN_pos] at hcomb
        nlinarith
      simp only [hkh_le, ↓reduceIte]
      rcases lt_abs.mp hin with hgt2 | hltm2
      · have : lamc = 2 := by
          dsimp only [lamc]; rw [min_eq_left hgt2.le, max_eq_right (by norm_num)]
        rw [this, abs_of_nonneg (by linarith)]
        linarith [(abs_le.mp hlam_bd).2]
      · have : lamc = -2 := by
          dsimp only [lamc]; rw [min_eq_right (by linarith), max_eq_left (by linarith)]
        rw [this, abs_of_nonpos (by linarith)]
        linarith [(abs_le.mp hlam_bd).1]
  have htri : |lam - γk| ≤ |lam - lamc| + |lamc - γk| := by
    simpa [sub_add_sub_cancel] using abs_add_le (lam - lamc) (lamc - γk)
  linarith

private lemma sum_nat_rpow_neg_two_thirds_le (N : ℕ) :
    ∑ k ∈ Finset.range N, ((k + 1 : ℕ) : ℝ) ^ (-(2 / 3 : ℝ)) ≤ 3 * (N : ℝ) ^ (1 / 3 : ℝ) := by
  have hterm (k : ℕ) : ((k + 1 : ℕ) : ℝ) ^ (-(2 / 3 : ℝ)) ≤
      3 * (((k + 1 : ℕ) : ℝ) ^ (1 / 3 : ℝ) - (k : ℝ) ^ (1 / 3 : ℝ)) := by
    set a : ℝ := (k : ℝ) ^ (1 / 3 : ℝ)
    set b : ℝ := ((k + 1 : ℕ) : ℝ) ^ (1 / 3 : ℝ)
    have ha_nn : 0 ≤ a := Real.rpow_nonneg (Nat.cast_nonneg k) _
    have hb_pos : 0 < b := Real.rpow_pos_of_pos (by positivity) _
    have hab : a ≤ b := Real.rpow_le_rpow (Nat.cast_nonneg k)
      (by exact_mod_cast Nat.le_succ k) (by norm_num)
    have ha3 : a ^ 3 = (k : ℝ) := by
      dsimp only [a]; rw [← Real.rpow_natCast ((k : ℝ) ^ _) 3, ← Real.rpow_mul (Nat.cast_nonneg k)]
      norm_num
    have hb3 : b ^ 3 = ((k + 1 : ℕ) : ℝ) := by
      dsimp only [b]
      rw [← Real.rpow_natCast (((k + 1 : ℕ) : ℝ) ^ _) 3, ← Real.rpow_mul (Nat.cast_nonneg _)]
      norm_num
    have hdiff3 : b ^ 3 - a ^ 3 = 1 := by rw [hb3, ha3]; push_cast; ring
    have hfac : (b - a) * (b ^ 2 + b * a + a ^ 2) = 1 := by linarith
    have hquad : b ^ 2 + b * a + a ^ 2 ≤ 3 * b ^ 2 := by nlinarith
    have hmul : 1 ≤ 3 * b ^ 2 * (b - a) := by nlinarith
    have hpow2 : ((k + 1 : ℕ) : ℝ) ^ (-(2 / 3 : ℝ)) = (b ^ 2)⁻¹ := by
      dsimp only [b]
      rw [← Real.rpow_natCast (((k + 1 : ℕ) : ℝ) ^ _) 2, ← Real.rpow_mul (Nat.cast_nonneg _),
        ← Real.rpow_neg (Nat.cast_nonneg _)]
      congr 1; norm_num
    rw [hpow2]
    exact (inv_le_iff_one_le_mul₀ (sq_pos_of_pos hb_pos)).mpr (by linarith)
  calc ∑ k ∈ Finset.range N, ((k + 1 : ℕ) : ℝ) ^ (-(2 / 3 : ℝ))
      ≤ ∑ k ∈ Finset.range N,
          3 * (((k + 1 : ℕ) : ℝ) ^ (1 / 3 : ℝ) - (k : ℝ) ^ (1 / 3 : ℝ)) :=
        Finset.sum_le_sum fun k _ ↦ hterm k
    _ = 3 * ∑ k ∈ Finset.range N,
          (((k + 1 : ℕ) : ℝ) ^ (1 / 3 : ℝ) - (k : ℝ) ^ (1 / 3 : ℝ)) := by
        rw [Finset.mul_sum]
    _ = 3 * ((N : ℝ) ^ (1 / 3 : ℝ) - (0 : ℝ) ^ (1 / 3 : ℝ)) := by
        rw [Finset.sum_range_sub (fun k : ℕ ↦ (k : ℝ) ^ (1 / 3 : ℝ)), Nat.cast_zero]
    _ = 3 * (N : ℝ) ^ (1 / 3 : ℝ) := by rw [Real.zero_rpow (by norm_num), sub_zero]

/-- **Deterministic summed `L²` eigenvalue rigidity**: from the pointwise rigidity bound
`|λ_k - γ_{N, k}| ≤ 40 N^{4 τ} k̂^{-1/3} N^{-2/3}`, the sum of squared deviations satisfies
`∑_k (λ_k - γ_{N, k})² ≤ 9600 N^{-1 + 8 τ}`. -/
theorem sum_eigenvalue_rigidity_sq_le {N : ℕ} (hN : 1 ≤ N)
    {A : Matrix (Fin N) (Fin N) ℂ} (hA : A.IsHermitian) {τ : ℝ}
    (hrig : ∀ k : Fin N,
      |hA.eigenvalues₀ (k.cast (Fintype.card_fin N).symm) - semicircleClassicalLocation N k| ≤
        40 * (N : ℝ) ^ (4 * τ) *
          ((min (k.val + 1) (N - k.val) : ℕ) : ℝ) ^ (-(1 / 3 : ℝ)) *
          (N : ℝ) ^ (-(2 / 3 : ℝ))) :
    ∑ k : Fin N,
        (hA.eigenvalues₀ (k.cast (Fintype.card_fin N).symm) -
          semicircleClassicalLocation N k) ^ 2 ≤
      9600 * (N : ℝ) ^ (-(1 : ℝ) + 8 * τ) := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hterm (k : Fin N) :
      (hA.eigenvalues₀ (k.cast (Fintype.card_fin N).symm) - semicircleClassicalLocation N k) ^ 2 ≤
        1600 * (N : ℝ) ^ (-(4 / 3 : ℝ) + 8 * τ) *
          (((min (k.val + 1) (N - k.val) : ℕ) : ℝ) ^ (-(2 / 3 : ℝ))) := by
    have hkh_pos : (0 : ℝ) < (min (k.val + 1) (N - k.val) : ℕ) := by
      have : 1 ≤ min (k.val + 1) (N - k.val) := le_min (Nat.succ_pos _) (by omega)
      exact_mod_cast this
    rw [← sq_abs]
    calc |hA.eigenvalues₀ (k.cast (Fintype.card_fin N).symm) - semicircleClassicalLocation N k| ^ 2
        ≤ (40 * (N : ℝ) ^ (4 * τ) *
            ((min (k.val + 1) (N - k.val) : ℕ) : ℝ) ^ (-(1 / 3 : ℝ)) *
            (N : ℝ) ^ (-(2 / 3 : ℝ))) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) (hrig k) 2
      _ = 1600 * ((N : ℝ) ^ (4 * τ)) ^ 2 *
            (((min (k.val + 1) (N - k.val) : ℕ) : ℝ) ^ (-(1 / 3 : ℝ))) ^ 2 *
            ((N : ℝ) ^ (-(2 / 3 : ℝ))) ^ 2 := by ring
      _ = 1600 * (N : ℝ) ^ (-(4 / 3 : ℝ) + 8 * τ) *
            (((min (k.val + 1) (N - k.val) : ℕ) : ℝ) ^ (-(2 / 3 : ℝ))) := by
          have h1 : ((N : ℝ) ^ (4 * τ)) ^ 2 = (N : ℝ) ^ (8 * τ) := by
            rw [← Real.rpow_natCast ((N : ℝ) ^ _) 2, ← Real.rpow_mul hN_pos.le]; congr 1; ring
          have h2 : ((N : ℝ) ^ (-(2 / 3 : ℝ))) ^ 2 = (N : ℝ) ^ (-(4 / 3 : ℝ)) := by
            rw [← Real.rpow_natCast ((N : ℝ) ^ _) 2, ← Real.rpow_mul hN_pos.le]; congr 1; norm_num
          have h3 : (((min (k.val + 1) (N - k.val) : ℕ) : ℝ) ^ (-(1 / 3 : ℝ))) ^ 2 =
              ((min (k.val + 1) (N - k.val) : ℕ) : ℝ) ^ (-(2 / 3 : ℝ)) := by
            rw [← Real.rpow_natCast (_ ^ _) 2, ← Real.rpow_mul hkh_pos.le]; congr 1; norm_num
          rw [h1, h2, h3, show (-(4 / 3 : ℝ) + 8 * τ) = 8 * τ + -(4 / 3 : ℝ) by ring,
            Real.rpow_add hN_pos]
          ring
  have hsum_kh : ∑ k : Fin N, ((min (k.val + 1) (N - k.val) : ℕ) : ℝ) ^ (-(2 / 3 : ℝ)) ≤
      6 * (N : ℝ) ^ (1 / 3 : ℝ) := by
    have hsplit (k : Fin N) :
        ((min (k.val + 1) (N - k.val) : ℕ) : ℝ) ^ (-(2 / 3 : ℝ)) ≤
          ((k.val + 1 : ℕ) : ℝ) ^ (-(2 / 3 : ℝ)) + ((N - k.val : ℕ) : ℝ) ^ (-(2 / 3 : ℝ)) := by
      rcases le_total (k.val + 1) (N - k.val) with hle | hle
      · rw [min_eq_left hle]
        linarith [Real.rpow_nonneg (Nat.cast_nonneg (N - k.val)) (-(2 / 3 : ℝ))]
      · rw [min_eq_right hle]
        linarith [Real.rpow_nonneg (Nat.cast_nonneg (k.val + 1)) (-(2 / 3 : ℝ))]
    have hsum1 : ∑ k : Fin N, ((k.val + 1 : ℕ) : ℝ) ^ (-(2 / 3 : ℝ)) =
        ∑ j ∈ Finset.range N, ((j + 1 : ℕ) : ℝ) ^ (-(2 / 3 : ℝ)) :=
      Fin.sum_univ_eq_sum_range (fun j : ℕ ↦ ((j + 1 : ℕ) : ℝ) ^ (-(2 / 3 : ℝ))) N
    have hsum2 : ∑ k : Fin N, ((N - k.val : ℕ) : ℝ) ^ (-(2 / 3 : ℝ)) =
        ∑ k : Fin N, ((k.val + 1 : ℕ) : ℝ) ^ (-(2 / 3 : ℝ)) := by
      refine Fintype.sum_equiv Fin.revPerm _ _ fun k ↦ ?_
      have heq : N - k.val = k.rev.val + 1 := by simp [Fin.val_rev]; omega
      rw [heq]; rfl
    calc ∑ k : Fin N, ((min (k.val + 1) (N - k.val) : ℕ) : ℝ) ^ (-(2 / 3 : ℝ))
        ≤ ∑ k : Fin N, (((k.val + 1 : ℕ) : ℝ) ^ (-(2 / 3 : ℝ)) +
            ((N - k.val : ℕ) : ℝ) ^ (-(2 / 3 : ℝ))) := Finset.sum_le_sum fun k _ ↦ hsplit k
      _ = (∑ k : Fin N, ((k.val + 1 : ℕ) : ℝ) ^ (-(2 / 3 : ℝ))) +
          (∑ k : Fin N, ((N - k.val : ℕ) : ℝ) ^ (-(2 / 3 : ℝ))) := Finset.sum_add_distrib
      _ = 2 * ∑ j ∈ Finset.range N, ((j + 1 : ℕ) : ℝ) ^ (-(2 / 3 : ℝ)) := by
          rw [hsum2, hsum1]; ring
      _ ≤ 2 * (3 * (N : ℝ) ^ (1 / 3 : ℝ)) :=
          mul_le_mul_of_nonneg_left (sum_nat_rpow_neg_two_thirds_le N) zero_le_two
      _ = 6 * (N : ℝ) ^ (1 / 3 : ℝ) := by ring
  calc ∑ k : Fin N,
        (hA.eigenvalues₀ (k.cast (Fintype.card_fin N).symm) - semicircleClassicalLocation N k) ^ 2
      ≤ ∑ k : Fin N, 1600 * (N : ℝ) ^ (-(4 / 3 : ℝ) + 8 * τ) *
          (((min (k.val + 1) (N - k.val) : ℕ) : ℝ) ^ (-(2 / 3 : ℝ))) :=
        Finset.sum_le_sum fun k _ ↦ hterm k
    _ = 1600 * (N : ℝ) ^ (-(4 / 3 : ℝ) + 8 * τ) *
          ∑ k : Fin N, ((min (k.val + 1) (N - k.val) : ℕ) : ℝ) ^ (-(2 / 3 : ℝ)) := by
        rw [← Finset.mul_sum]
    _ ≤ 1600 * (N : ℝ) ^ (-(4 / 3 : ℝ) + 8 * τ) * (6 * (N : ℝ) ^ (1 / 3 : ℝ)) :=
        mul_le_mul_of_nonneg_left hsum_kh (by positivity)
    _ = 9600 * ((N : ℝ) ^ (-(4 / 3 : ℝ) + 8 * τ) * (N : ℝ) ^ (1 / 3 : ℝ)) := by ring
    _ = 9600 * (N : ℝ) ^ (-(1 : ℝ) + 8 * τ) := by
        rw [← Real.rpow_add hN_pos]; congr 2; ring

/-! ### High-probability and `L²`-expectation rigidity for sub-Gaussian and bounded ensembles -/

private lemma sum_eigenvalues₀_sq_eq_sum_sq {N : ℕ} (hN : 1 ≤ N)
    (x : {ij : Fin N × Fin N // ij.1 ≤ ij.2} → ℝ) :
    ∑ k : Fin (Fintype.card (Fin N)),
        ((isHermitian_symMatrixOfUpper x).eigenvalues₀ k) ^ 2 =
      ∑ i : Fin N, ∑ j : Fin N, (x (upperIdx i j)) ^ 2 := by
  have : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  set A := symMatrixOfUpper x
  have hA := isHermitian_symMatrixOfUpper x
  have h1 := Matrix.integral_pow_spectralMeasure A hA 2
  have h2 := Matrix.integral_spectralMeasure_eq_sum_eigenvalues₀ A hA (fun t : ℝ ↦ t ^ 2)
  rw [h2, smul_eq_mul] at h1
  have htr : RCLike.re (A ^ 2).trace = ∑ i : Fin N, ∑ j : Fin N, (x (upperIdx i j)) ^ 2 := by
    rw [sq]; change ((A * A).trace).re = _
    simp only [Matrix.trace, Matrix.diag_apply, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Matrix.mul_apply, Complex.re_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hij : A i j = (x (upperIdx i j) : ℂ) := symMatrixOfUpper_apply_eq_upperIdx x i j
    have hji : A j i = (x (upperIdx i j) : ℂ) := by
      dsimp only [A]; rw [symMatrixOfUpper_apply_eq_upperIdx, upperIdx_comm]
    rw [hij, hji, ← Complex.ofReal_mul, Complex.ofReal_re, sq]
  have hmul : (N : ℝ)⁻¹ * ∑ k : Fin (Fintype.card (Fin N)), (hA.eigenvalues₀ k) ^ 2 =
      (N : ℝ)⁻¹ * ∑ i : Fin N, ∑ j : Fin N, (x (upperIdx i j)) ^ 2 := by
    simpa [Fintype.card_fin, htr] using h1
  exact mul_left_cancel₀ (inv_ne_zero hN_pos.ne') hmul

private lemma integral_pow_four_le_of_hasSubgaussianMGF {μ : Measure ℝ}
    {K : ℝ≥0} (hμ : HasSubgaussianMGF id K μ) :
    Integrable (fun r : ℝ ↦ r ^ 4) μ ∧ ∫ r, r ^ 4 ∂μ ≤ 48 * Real.exp ((K : ℝ) / 2) := by
  have hpt (r : ℝ) : r ^ 4 ≤ 24 * (Real.exp r + Real.exp (-r)) := by
    have h4 : |r| ^ 4 / (Nat.factorial 4 : ℝ) ≤ Real.exp |r| := by
      have hsum := Real.sum_le_exp_of_nonneg (abs_nonneg r) 5
      have hle : |r| ^ 4 / (Nat.factorial 4 : ℝ) ≤
          ∑ k ∈ Finset.range 5, |r| ^ k / (Nat.factorial k : ℝ) :=
        Finset.single_le_sum (f := fun k : ℕ ↦ |r| ^ k / (Nat.factorial k : ℝ))
          (fun k _ ↦ by positivity) (by simp)
      exact hle.trans hsum
    have hexp_abs : Real.exp |r| ≤ Real.exp r + Real.exp (-r) := by
      rcases le_total 0 r with hr | hr
      · rw [abs_of_nonneg hr]; linarith [Real.exp_pos (-r)]
      · rw [abs_of_nonpos hr]; linarith [Real.exp_pos r]
    have hpow4 : |r| ^ 4 = r ^ 4 := by
      have hsq : |r| ^ 2 = r ^ 2 := sq_abs r
      calc |r| ^ 4 = (|r| ^ 2) ^ 2 := by ring
        _ = (r ^ 2) ^ 2 := by rw [hsq]
        _ = r ^ 4 := by ring
    have hfac : (Nat.factorial 4 : ℝ) = 24 := by norm_num [Nat.factorial]
    rw [hpow4, hfac] at h4
    linarith
  have hint_p : Integrable (fun r : ℝ ↦ Real.exp r) μ := by
    simpa using hμ.integrable_exp_mul 1
  have hint_n : Integrable (fun r : ℝ ↦ Real.exp (-r)) μ := by
    simpa using hμ.integrable_exp_mul (-1)
  have hint_dom : Integrable (fun r : ℝ ↦ 24 * (Real.exp r + Real.exp (-r))) μ :=
    (hint_p.add hint_n).const_mul 24
  have hint4 : Integrable (fun r : ℝ ↦ r ^ 4) μ :=
    hint_dom.mono' (by fun_prop) (.of_forall fun r ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ r ^ 4)]
      exact hpt r)
  refine ⟨hint4, ?_⟩
  have hmgf1 : ∫ r, Real.exp r ∂μ ≤ Real.exp ((K : ℝ) / 2) := by
    have h := hμ.mgf_le 1
    simpa [mgf] using h
  have hmgf2 : ∫ r, Real.exp (-r) ∂μ ≤ Real.exp ((K : ℝ) / 2) := by
    have h := hμ.mgf_le (-1)
    simpa [mgf] using h
  calc ∫ r, r ^ 4 ∂μ
      ≤ ∫ r, 24 * (Real.exp r + Real.exp (-r)) ∂μ :=
        integral_mono_ae hint4 hint_dom (.of_forall hpt)
    _ = 24 * ((∫ r, Real.exp r ∂μ) + (∫ r, Real.exp (-r) ∂μ)) := by
        rw [integral_const_mul, integral_add hint_p hint_n]
    _ ≤ 24 * (Real.exp ((K : ℝ) / 2) + Real.exp ((K : ℝ) / 2)) := by linarith
    _ = 48 * Real.exp ((K : ℝ) / 2) := by ring

private lemma l2_expectation_rigidity_of_event {N : ℕ} (hN : 1 ≤ N)
    (ν : {ij : Fin N × Fin N // ij.1 ≤ ij.2} → Measure ℝ) [∀ e, IsProbabilityMeasure (ν e)]
    {C_4 τ : ℝ} (_hC4 : 0 ≤ C_4)
    (h4 : ∀ e, Integrable (fun r : ℝ ↦ r ^ 4) (ν e) ∧ ∫ r, r ^ 4 ∂(ν e) ≤ C_4)
    {Ω_rig : Set ({ij : Fin N × Fin N // ij.1 ≤ ij.2} → ℝ)} (hΩ_meas : MeasurableSet Ω_rig)
    (hΩ_prob : (Measure.pi ν).real Ω_rigᶜ ≤ (N : ℝ) ^ (-(12 : ℝ)))
    (hΩ_l2 : ∀ x ∈ Ω_rig,
      ∑ k : Fin N,
          ((isHermitian_symMatrixOfUpper x).eigenvalues₀ (k.cast (Fintype.card_fin N).symm) -
            semicircleClassicalLocation N k) ^ 2 ≤
        9600 * (N : ℝ) ^ (-(1 : ℝ) + 8 * τ)) :
    let F : ({ij : Fin N × Fin N // ij.1 ≤ ij.2} → ℝ) → ℝ := fun x ↦
      ∑ k : Fin N,
        ((isHermitian_symMatrixOfUpper x).eigenvalues₀ (k.cast (Fintype.card_fin N).symm) -
          semicircleClassicalLocation N k) ^ 2
    Integrable F (Measure.pi ν) ∧
    ∫ x, F x ∂(Measure.pi ν) ≤
      9600 * (N : ℝ) ^ (-(1 : ℝ) + 8 * τ) +
        (8 + (C_4 + 1)) * (N : ℝ) ^ (-(4 : ℝ)) := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hN_ge1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  intro F
  have hsym_cont : Continuous (fun x : {ij : Fin N × Fin N // ij.1 ≤ ij.2} → ℝ ↦
      (⟨symMatrixOfUpper x, isHermitian_symMatrixOfUpper x⟩ :
        {A : Matrix (Fin N) (Fin N) ℂ // A.IsHermitian})) := by
    refine Continuous.subtype_mk ?_ _
    refine continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
    have heq : (fun x : {ij : Fin N × Fin N // ij.1 ≤ ij.2} → ℝ ↦ symMatrixOfUpper x i j) =
        fun x ↦ (x (upperIdx i j) : ℂ) :=
      funext fun x ↦ symMatrixOfUpper_apply_eq_upperIdx x i j
    rw [heq]; fun_prop
  have hF_cont : Continuous F := by
    refine continuous_finsetSum Finset.univ fun k _ ↦ ?_
    have hk_cont : Continuous (fun x : {ij : Fin N × Fin N // ij.1 ≤ ij.2} → ℝ ↦
        (isHermitian_symMatrixOfUpper x).eigenvalues₀ (k.cast (Fintype.card_fin N).symm)) :=
      (continuous_apply _).comp
        ((Matrix.continuous_eigenvalues₀ (n := Fin N) (𝕜 := ℂ)).comp hsym_cont)
    exact (hk_cont.sub continuous_const).pow 2
  have hF_le (x : {ij : Fin N × Fin N // ij.1 ≤ ij.2} → ℝ) :
      F x ≤ 8 * (N : ℝ) + 2 * ∑ i : Fin N, ∑ j : Fin N, (x (upperIdx i j)) ^ 2 := by
    have hterm (k : Fin N) :
        ((isHermitian_symMatrixOfUpper x).eigenvalues₀ (k.cast (Fintype.card_fin N).symm) -
          semicircleClassicalLocation N k) ^ 2 ≤
          2 * ((isHermitian_symMatrixOfUpper x).eigenvalues₀
            (k.cast (Fintype.card_fin N).symm)) ^ 2 + 8 := by
      have hγ := semicircleClassicalLocation_mem_Ioo N k
      have hγsq : (semicircleClassicalLocation N k) ^ 2 ≤ 4 := by
        have h1 : |semicircleClassicalLocation N k| ≤ 2 := (abs_lt.mpr hγ).le
        have h2 : |semicircleClassicalLocation N k| ^ 2 ≤ 2 ^ 2 :=
          pow_le_pow_left₀ (abs_nonneg _) h1 2
        rw [sq_abs] at h2
        linarith
      nlinarith [sq_nonneg ((isHermitian_symMatrixOfUpper x).eigenvalues₀
        (k.cast (Fintype.card_fin N).symm) + semicircleClassicalLocation N k)]
    have hsum_eig : ∑ k : Fin N,
        ((isHermitian_symMatrixOfUpper x).eigenvalues₀ (k.cast (Fintype.card_fin N).symm)) ^ 2 =
        ∑ k : Fin (Fintype.card (Fin N)),
          ((isHermitian_symMatrixOfUpper x).eigenvalues₀ k) ^ 2 :=
      Fintype.sum_equiv (finCongr (Fintype.card_fin N).symm) _ _ fun _ ↦ rfl
    calc F x ≤ ∑ k : Fin N, (2 * ((isHermitian_symMatrixOfUpper x).eigenvalues₀
            (k.cast (Fintype.card_fin N).symm)) ^ 2 + 8) :=
          Finset.sum_le_sum fun k _ ↦ hterm k
      _ = 2 * (∑ k : Fin N, ((isHermitian_symMatrixOfUpper x).eigenvalues₀
            (k.cast (Fintype.card_fin N).symm)) ^ 2) + 8 * (N : ℝ) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum]; simp [mul_comm]
      _ = 8 * (N : ℝ) + 2 * ∑ i : Fin N, ∑ j : Fin N, (x (upperIdx i j)) ^ 2 := by
          rw [hsum_eig, sum_eigenvalues₀_sq_eq_sum_sq hN x]; ring
  have hint_e4 (e : {ij : Fin N × Fin N // ij.1 ≤ ij.2}) :
      Integrable (fun x : {ij : Fin N × Fin N // ij.1 ≤ ij.2} → ℝ ↦ (x e) ^ 4) (Measure.pi ν) :=
    (measurePreserving_eval ν e).integrable_comp_of_integrable (h4 e).1
  have hint_e2 (e : {ij : Fin N × Fin N // ij.1 ≤ ij.2}) :
      Integrable (fun x : {ij : Fin N × Fin N // ij.1 ≤ ij.2} → ℝ ↦ (x e) ^ 2) (Measure.pi ν) := by
    refine ((hint_e4 e).add (integrable_const (1 : ℝ))).mono'
      (((continuous_apply e).pow 2).aestronglyMeasurable) (.of_forall fun x ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    dsimp only [Pi.add_apply]
    nlinarith [sq_nonneg ((x e) ^ 2 - 1)]
  have hint_dom : Integrable (fun x : {ij : Fin N × Fin N // ij.1 ≤ ij.2} → ℝ ↦
      8 * (N : ℝ) + 2 * ∑ i : Fin N, ∑ j : Fin N, (x (upperIdx i j)) ^ 2) (Measure.pi ν) := by
    refine (integrable_const _).add ((integrable_finsetSum Finset.univ fun i _ ↦
      integrable_finsetSum Finset.univ fun j _ ↦ hint_e2 (upperIdx i j)).const_mul 2)
  have hint_F : Integrable F (Measure.pi ν) :=
    hint_dom.mono' hF_cont.aestronglyMeasurable (.of_forall fun x ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (Finset.sum_nonneg fun k _ ↦ sq_nonneg _)]
      exact hF_le x)
  refine ⟨hint_F, ?_⟩
  have hsplit : ∫ x, F x ∂(Measure.pi ν) =
      (∫ x, Ω_rig.indicator F x ∂(Measure.pi ν)) +
      (∫ x, Ω_rigᶜ.indicator F x ∂(Measure.pi ν)) := by
    rw [← integral_add (hint_F.indicator hΩ_meas) (hint_F.indicator hΩ_meas.compl)]
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    by_cases hx : x ∈ Ω_rig
    · simp [Set.indicator_of_mem hx, Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hx)]
    · simp [Set.indicator_of_notMem hx, Set.indicator_of_mem (Set.mem_compl hx)]
  have hgood_int : ∫ x, Ω_rig.indicator F x ∂(Measure.pi ν) ≤
      9600 * (N : ℝ) ^ (-(1 : ℝ) + 8 * τ) := by
    calc ∫ x, Ω_rig.indicator F x ∂(Measure.pi ν)
        ≤ ∫ _x, (9600 * (N : ℝ) ^ (-(1 : ℝ) + 8 * τ)) ∂(Measure.pi ν) := by
          refine integral_mono (hint_F.indicator hΩ_meas) (integrable_const _) fun x ↦ ?_
          by_cases hx : x ∈ Ω_rig
          · rw [Set.indicator_of_mem hx]; exact hΩ_l2 x hx
          · rw [Set.indicator_of_notMem hx]; positivity
      _ = 9600 * (N : ℝ) ^ (-(1 : ℝ) + 8 * τ) := by simp
  have hpair (e : {ij : Fin N × Fin N // ij.1 ≤ ij.2}) :
      ∫ x, Ω_rigᶜ.indicator (fun y ↦ (y e) ^ 2) x ∂(Measure.pi ν) ≤
        ((C_4 + 1) / 2) * (N : ℝ) ^ (-(6 : ℝ)) := by
    set s : ℝ := (N : ℝ) ^ (-(3 : ℝ))
    have hs_pos : 0 < s := Real.rpow_pos_of_pos hN_pos _
    have hs2 : s ^ 2 = (N : ℝ) ^ (-(6 : ℝ)) := by
      dsimp only [s]; rw [← Real.rpow_natCast ((N : ℝ) ^ _) 2, ← Real.rpow_mul hN_pos.le]
      congr 1; norm_num
    have hs2_inv : (s ^ 2)⁻¹ = (N : ℝ) ^ (6 : ℝ) := by
      rw [hs2, ← Real.rpow_neg hN_pos.le]; congr 1; norm_num
    have hint_rhs : Integrable (fun x : {ij : Fin N × Fin N // ij.1 ≤ ij.2} → ℝ ↦
        (s ^ 2 / 2) * (x e) ^ 4 + ((s ^ 2)⁻¹ / 2) * Ω_rigᶜ.indicator (fun _ ↦ (1 : ℝ)) x)
        (Measure.pi ν) :=
      ((hint_e4 e).const_mul _).add
        (((integrable_const (1 : ℝ)).indicator hΩ_meas.compl).const_mul _)
    have hpt (x : {ij : Fin N × Fin N // ij.1 ≤ ij.2} → ℝ) :
        Ω_rigᶜ.indicator (fun y ↦ (y e) ^ 2) x ≤
          (s ^ 2 / 2) * (x e) ^ 4 + ((s ^ 2)⁻¹ / 2) * Ω_rigᶜ.indicator (fun _ ↦ (1 : ℝ)) x := by
      by_cases hx : x ∈ Ω_rigᶜ
      · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx, mul_one]
        have hsq : 0 ≤ (s * (x e) ^ 2 - s⁻¹) ^ 2 := sq_nonneg _
        have hmul : s * (x e) ^ 2 * s⁻¹ = (x e) ^ 2 := by field_simp [hs_pos.ne']
        have hexp : (s * (x e) ^ 2 - s⁻¹) ^ 2 =
            s ^ 2 * (x e) ^ 4 - 2 * (x e) ^ 2 + (s ^ 2)⁻¹ := by
          have h1 : (s⁻¹) ^ 2 = (s ^ 2)⁻¹ := inv_pow s 2
          calc (s * (x e) ^ 2 - s⁻¹) ^ 2
              = s ^ 2 * (x e) ^ 4 - 2 * (s * (x e) ^ 2 * s⁻¹) + (s⁻¹) ^ 2 := by ring
            _ = s ^ 2 * (x e) ^ 4 - 2 * (x e) ^ 2 + (s ^ 2)⁻¹ := by rw [hmul, h1]
        linarith
      · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx, mul_zero, add_zero]
        positivity
    have he4_int : ∫ x, (x e) ^ 4 ∂(Measure.pi ν) ≤ C_4 := by
      have hmp : Measure.map (fun x : {ij : Fin N × Fin N // ij.1 ≤ ij.2} → ℝ ↦ x e)
          (Measure.pi ν) = ν e := (measurePreserving_eval ν e).map_eq
      rw [show (∫ x, (x e) ^ 4 ∂(Measure.pi ν)) = ∫ r, r ^ 4 ∂(ν e) from by
        rw [← hmp, integral_map (measurable_pi_apply e).aemeasurable (by fun_prop)]]
      exact (h4 e).2
    calc ∫ x, Ω_rigᶜ.indicator (fun y ↦ (y e) ^ 2) x ∂(Measure.pi ν)
        ≤ ∫ x, ((s ^ 2 / 2) * (x e) ^ 4 +
            ((s ^ 2)⁻¹ / 2) * Ω_rigᶜ.indicator (fun _ ↦ (1 : ℝ)) x) ∂(Measure.pi ν) :=
          integral_mono ((hint_e2 e).indicator hΩ_meas.compl) hint_rhs hpt
      _ = (s ^ 2 / 2) * (∫ x, (x e) ^ 4 ∂(Measure.pi ν)) +
          ((s ^ 2)⁻¹ / 2) * (Measure.pi ν).real Ω_rigᶜ := by
          rw [integral_add ((hint_e4 e).const_mul _)
              (((integrable_const (1 : ℝ)).indicator hΩ_meas.compl).const_mul _),
            integral_const_mul, integral_const_mul,
            integral_indicator_const (1 : ℝ) hΩ_meas.compl, smul_eq_mul, mul_one]
      _ ≤ (s ^ 2 / 2) * C_4 + ((s ^ 2)⁻¹ / 2) * (N : ℝ) ^ (-(12 : ℝ)) := by
          gcongr
      _ = ((C_4 + 1) / 2) * (N : ℝ) ^ (-(6 : ℝ)) := by
          rw [hs2_inv, hs2]
          have hmul : (N : ℝ) ^ (6 : ℝ) * (N : ℝ) ^ (-(12 : ℝ)) = (N : ℝ) ^ (-(6 : ℝ)) := by
            rw [← Real.rpow_add hN_pos]; congr 1; norm_num
          linarith
  have hbad_int : ∫ x, Ω_rigᶜ.indicator F x ∂(Measure.pi ν) ≤
      (8 + (C_4 + 1)) * (N : ℝ) ^ (-(4 : ℝ)) := by
    have hdom_ind : Integrable (fun x : {ij : Fin N × Fin N // ij.1 ≤ ij.2} → ℝ ↦
        Ω_rigᶜ.indicator (fun _ ↦ 8 * (N : ℝ)) x +
        2 * ∑ i : Fin N, ∑ j : Fin N, Ω_rigᶜ.indicator (fun y ↦ (y (upperIdx i j)) ^ 2) x)
        (Measure.pi ν) :=
      ((integrable_const _).indicator hΩ_meas.compl).add
        ((integrable_finsetSum Finset.univ fun i _ ↦
          integrable_finsetSum Finset.univ fun j _ ↦
            (hint_e2 (upperIdx i j)).indicator hΩ_meas.compl).const_mul 2)
    have hpt (x : {ij : Fin N × Fin N // ij.1 ≤ ij.2} → ℝ) :
        Ω_rigᶜ.indicator F x ≤ Ω_rigᶜ.indicator (fun _ ↦ 8 * (N : ℝ)) x +
          2 * ∑ i : Fin N, ∑ j : Fin N, Ω_rigᶜ.indicator (fun y ↦ (y (upperIdx i j)) ^ 2) x := by
      by_cases hx : x ∈ Ω_rigᶜ
      · simp only [Set.indicator_of_mem hx]; exact hF_le x
      · simp [Set.indicator_of_notMem hx]
    have hterm1 : ∫ x, Ω_rigᶜ.indicator (fun _ ↦ 8 * (N : ℝ)) x ∂(Measure.pi ν) ≤
        8 * (N : ℝ) ^ (-(4 : ℝ)) := by
      rw [integral_indicator_const (8 * (N : ℝ)) hΩ_meas.compl, smul_eq_mul, mul_comm]
      calc 8 * (N : ℝ) * (Measure.pi ν).real Ω_rigᶜ
          ≤ 8 * (N : ℝ) * (N : ℝ) ^ (-(12 : ℝ)) := by gcongr
        _ = 8 * (N : ℝ) ^ (-(11 : ℝ)) := by
            have h11 : (N : ℝ) * (N : ℝ) ^ (-(12 : ℝ)) = (N : ℝ) ^ (-(11 : ℝ)) := by
              calc (N : ℝ) * (N : ℝ) ^ (-(12 : ℝ))
                  = (N : ℝ) ^ (1 : ℝ) * (N : ℝ) ^ (-(12 : ℝ)) := by rw [Real.rpow_one]
                _ = (N : ℝ) ^ (-(11 : ℝ)) := by rw [← Real.rpow_add hN_pos]; norm_num
            rw [mul_assoc, h11]
        _ ≤ 8 * (N : ℝ) ^ (-(4 : ℝ)) :=
            mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow_of_exponent_le hN_ge1 (by norm_num)) (by norm_num)
    have hterm2 : 2 * ∑ i : Fin N, ∑ j : Fin N,
        ∫ x, Ω_rigᶜ.indicator (fun y ↦ (y (upperIdx i j)) ^ 2) x ∂(Measure.pi ν) ≤
        (C_4 + 1) * (N : ℝ) ^ (-(4 : ℝ)) := by
      calc 2 * ∑ i : Fin N, ∑ j : Fin N,
              ∫ x, Ω_rigᶜ.indicator (fun y ↦ (y (upperIdx i j)) ^ 2) x ∂(Measure.pi ν)
          ≤ 2 * ∑ _i : Fin N, ∑ _j : Fin N, (((C_4 + 1) / 2) * (N : ℝ) ^ (-(6 : ℝ))) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦
              Finset.sum_le_sum fun j _ ↦ hpair (upperIdx i j)) zero_le_two
        _ = (C_4 + 1) * ((N : ℝ) ^ (2 : ℝ) * (N : ℝ) ^ (-(6 : ℝ))) := by
            simp [Real.rpow_ofNat]; ring
        _ = (C_4 + 1) * (N : ℝ) ^ (-(4 : ℝ)) := by
            rw [← Real.rpow_add hN_pos]; congr 2; norm_num
    calc ∫ x, Ω_rigᶜ.indicator F x ∂(Measure.pi ν)
        ≤ ∫ x, (Ω_rigᶜ.indicator (fun _ ↦ 8 * (N : ℝ)) x +
            2 * ∑ i : Fin N, ∑ j : Fin N,
              Ω_rigᶜ.indicator (fun y ↦ (y (upperIdx i j)) ^ 2) x) ∂(Measure.pi ν) :=
          integral_mono (hint_F.indicator hΩ_meas.compl) hdom_ind hpt
      _ = (∫ x, Ω_rigᶜ.indicator (fun _ ↦ 8 * (N : ℝ)) x ∂(Measure.pi ν)) +
          2 * ∑ i : Fin N, ∑ j : Fin N,
            ∫ x, Ω_rigᶜ.indicator (fun y ↦ (y (upperIdx i j)) ^ 2) x ∂(Measure.pi ν) := by
          rw [integral_add ((integrable_const _).indicator hΩ_meas.compl)
              ((integrable_finsetSum Finset.univ fun i _ ↦
                integrable_finsetSum Finset.univ fun j _ ↦
                  (hint_e2 (upperIdx i j)).indicator hΩ_meas.compl).const_mul 2),
            integral_const_mul, integral_finsetSum Finset.univ fun i _ ↦
              integrable_finsetSum Finset.univ fun j _ ↦
                (hint_e2 (upperIdx i j)).indicator hΩ_meas.compl]
          congr 2
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          exact integral_finsetSum Finset.univ fun j _ ↦
            (hint_e2 (upperIdx i j)).indicator hΩ_meas.compl
      _ ≤ 8 * (N : ℝ) ^ (-(4 : ℝ)) + (C_4 + 1) * (N : ℝ) ^ (-(4 : ℝ)) :=
          add_le_add hterm1 hterm2
      _ = (8 + (C_4 + 1)) * (N : ℝ) ^ (-(4 : ℝ)) := by ring
  linarith

private lemma deterministic_pointwise_and_l2_of_edge {N : ℕ} (hN : 2 ≤ N)
    {A : Matrix (Fin N) (Fin N) ℂ} (hA : A.IsHermitian)
    {τ : ℝ} (hτ_pos : 0 < τ) (hτ_le : τ ≤ 1 / 6)
    (hlog : 23 * (1 + Real.log (12 * (N : ℝ))) ≤ (N : ℝ) ^ τ)
    (hN_tau : (2 : ℝ) ≤ (N : ℝ) ^ ((1 / 3 : ℝ) * τ))
    (hspec : ∀ k : Fin (Fintype.card (Fin N)),
      |hA.eigenvalues₀ k| ≤ 2 + (N : ℝ) ^ (-(2 / 3 : ℝ) + 3 * τ))
    (hlaw : ∀ z : ℂ, |z.re| ≤ 5 → (N : ℝ) ^ (-(1 : ℝ) + τ) ≤ z.im → z.im ≤ 12 →
      ‖(N : ℂ)⁻¹ * (∑ i : Fin N, (A - z • 1)⁻¹ i i) -
        resolventTransform (semicircleReal 0 1) z‖ ≤ (N : ℝ) ^ (τ / 2) / ((N : ℝ) * z.im)) :
    (∀ k : Fin N,
      |hA.eigenvalues₀ (k.cast (Fintype.card_fin N).symm) - semicircleClassicalLocation N k| ≤
        40 * (N : ℝ) ^ (4 * τ) *
          ((min (k.val + 1) (N - k.val) : ℕ) : ℝ) ^ (-(1 / 3 : ℝ)) *
          (N : ℝ) ^ (-(2 / 3 : ℝ))) ∧
    (∑ k : Fin N,
      (hA.eigenvalues₀ (k.cast (Fintype.card_fin N).symm) -
        semicircleClassicalLocation N k) ^ 2 ≤
      9600 * (N : ℝ) ^ (-(1 : ℝ) + 8 * τ)) := by
  have hN1 : 1 ≤ N := by omega
  have : Nonempty (Fin N) := ⟨⟨0, hN1⟩⟩
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN1
  have hN_ge1 : (1 : ℝ) ≤ N := by exact_mod_cast hN1
  set η₀ : ℝ := (N : ℝ) ^ (-(1 : ℝ) + τ)
  have hη₀_pos : 0 < η₀ := Real.rpow_pos_of_pos hN_pos _
  have hη₀_le1 : η₀ ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hN_ge1 (by linarith)
  have hE_le1 : (N : ℝ) ^ (-(2 / 3 : ℝ) + 3 * τ) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos hN_ge1 (by linarith)
  have hspec3 : ∀ k, |hA.eigenvalues₀ k| ≤ 3 := fun k ↦ (hspec k).trans (by linarith)
  have hcdf_bd : ∀ E ∈ Icc (-3 : ℝ) 3,
      |cdf (A.spectralMeasure hA : Measure ℝ) E - cdf (semicircleReal 0 1) E| ≤
        (N : ℝ) ^ (2 * τ) / (N : ℝ) := fun E hE ↦ by
    have h1 := abs_cdf_spectralMeasure_sub_semicircle_le hN1 hA hη₀_pos hη₀_le1
      (Real.rpow_nonneg hN_pos.le _) hspec3 hlaw hE
    have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
    have hpi_ge1 : (1 : ℝ) ≤ Real.pi := by linarith
    have h1_η : 1 / η₀ ≤ 12 * (N : ℝ) := by
      have h12 : (1 : ℝ) ≤ 12 := by norm_num
      have hNτ : (1 : ℝ) ≤ (N : ℝ) ^ τ := Real.one_le_rpow hN_ge1 hτ_pos.le
      have heq : 1 / η₀ = (N : ℝ) / (N : ℝ) ^ τ := by
        dsimp only [η₀]
        rw [one_div, ← Real.rpow_neg hN_pos.le, show -(-(1 : ℝ) + τ) = 1 - τ by ring,
          Real.rpow_sub hN_pos, Real.rpow_one]
      rw [heq]
      calc (N : ℝ) / (N : ℝ) ^ τ
          ≤ (N : ℝ) / 1 := div_le_div_of_nonneg_left hN_pos.le zero_lt_one hNτ
        _ = (N : ℝ) := div_one _
        _ ≤ 12 * (N : ℝ) := by linarith
    have h12_η : 12 / η₀ ≤ 12 * (N : ℝ) := by
      have hNτ : (1 : ℝ) ≤ (N : ℝ) ^ τ := Real.one_le_rpow hN_ge1 hτ_pos.le
      have heq : 12 / η₀ = 12 * (N : ℝ) / (N : ℝ) ^ τ := by
        dsimp only [η₀]
        rw [div_eq_mul_inv, ← Real.rpow_neg hN_pos.le, show -(-(1 : ℝ) + τ) = 1 - τ by ring,
          Real.rpow_sub hN_pos, Real.rpow_one, mul_div_assoc]
      rw [heq]
      exact div_le_self (by positivity) hNτ
    have hlog1 : Real.log (1 / η₀) ≤ Real.log (12 * (N : ℝ)) :=
      Real.log_le_log (by positivity) h1_η
    have hlog12 : Real.log (12 / η₀) ≤ Real.log (12 * (N : ℝ)) :=
      Real.log_le_log (by positivity) h12_η
    have hlog_nn : 0 ≤ Real.log (12 * (N : ℝ)) := Real.log_nonneg (by linarith)
    have hBN_le : (N : ℝ) ^ (τ / 2) / (N : ℝ) ≤ η₀ := by
      dsimp only [η₀]
      rw [show (-(1 : ℝ) + τ) = τ - 1 by ring, Real.rpow_sub hN_pos, Real.rpow_one]
      exact div_le_div_of_nonneg_right
        (Real.rpow_le_rpow_of_exponent_le hN_ge1 (by linarith)) hN_pos.le
    have hη_eq : η₀ = (N : ℝ) ^ τ / (N : ℝ) := by
      dsimp only [η₀]; rw [show (-(1 : ℝ) + τ) = τ - 1 by ring, Real.rpow_sub hN_pos, Real.rpow_one]
    have h1_div_pi : ∀ a : ℝ, 0 ≤ a → a / Real.pi ≤ a := fun a ha ↦ div_le_self ha hpi_ge1
    have hterm1 : (7 + 2 * Real.log (1 / η₀)) * ((N : ℝ) ^ (τ / 2) / (N : ℝ)) / Real.pi ≤
        (7 + 2 * Real.log (12 * (N : ℝ))) * η₀ := by
      have hlog1_nn : 0 ≤ Real.log (1 / η₀) :=
        Real.log_nonneg ((one_le_div hη₀_pos).mpr hη₀_le1)
      have ha_nn : 0 ≤ (7 + 2 * Real.log (1 / η₀)) * ((N : ℝ) ^ (τ / 2) / (N : ℝ)) := by
        positivity
      exact (h1_div_pi _ ha_nn).trans
        (mul_le_mul (by linarith) hBN_le (by positivity) (by linarith))
    have hterm2 : 2 * η₀ / Real.pi ≤ 2 * η₀ := h1_div_pi _ (by positivity)
    have hterm3 : 10 * η₀ * Real.log (12 / η₀) ≤ 10 * η₀ * Real.log (12 * (N : ℝ)) :=
      mul_le_mul_of_nonneg_left hlog12 (by positivity)
    have hterm4 : 5 * (N : ℝ) ^ (τ / 2) / (N : ℝ) ≤ 5 * η₀ := by
      rw [mul_div_assoc]; exact mul_le_mul_of_nonneg_left hBN_le (by norm_num)
    have hsum_le : (7 + 2 * Real.log (1 / η₀)) * ((N : ℝ) ^ (τ / 2) / (N : ℝ)) / Real.pi +
        2 * η₀ / Real.pi + 10 * η₀ * Real.log (12 / η₀) + 5 * (N : ℝ) ^ (τ / 2) / (N : ℝ) ≤
        23 * (1 + Real.log (12 * (N : ℝ))) * η₀ := by
      nlinarith [hη₀_pos, hlog_nn]
    calc |cdf (A.spectralMeasure hA : Measure ℝ) E - cdf (semicircleReal 0 1) E|
        ≤ 23 * (1 + Real.log (12 * (N : ℝ))) * η₀ := h1.trans hsum_le
      _ ≤ (N : ℝ) ^ τ * ((N : ℝ) ^ τ / (N : ℝ)) := by
          rw [← hη_eq]; exact mul_le_mul_of_nonneg_right hlog hη₀_pos.le
      _ = (N : ℝ) ^ (2 * τ) / (N : ℝ) := by
          rw [mul_div_assoc', ← Real.rpow_add hN_pos]; congr 2; ring
  have hpt : ∀ k : Fin N,
      |hA.eigenvalues₀ (k.cast (Fintype.card_fin N).symm) - semicircleClassicalLocation N k| ≤
        40 * (N : ℝ) ^ (4 * τ) *
          ((min (k.val + 1) (N - k.val) : ℕ) : ℝ) ^ (-(1 / 3 : ℝ)) *
          (N : ℝ) ^ (-(2 / 3 : ℝ)) := fun k ↦ by
    have hdet := (deterministic_eigenvalue_rigidity hN1 hA (Real.rpow_nonneg hN_pos.le _)
      (Real.rpow_nonneg hN_pos.le _) (by linarith) hspec hcdf_bd k).2
    set k_hat : ℕ := min (k.val + 1) (N - k.val)
    have hkh_pos : (0 : ℝ) < (k_hat : ℝ) := by
      have : 1 ≤ k_hat := le_min (Nat.succ_pos _) (by omega)
      exact_mod_cast this
    have hterm1 : 37 * (N : ℝ) ^ (2 * τ) * (k_hat : ℝ) ^ (-(1 / 3 : ℝ)) *
        (N : ℝ) ^ (-(2 / 3 : ℝ)) ≤
        37 * (N : ℝ) ^ (4 * τ) * (k_hat : ℝ) ^ (-(1 / 3 : ℝ)) * (N : ℝ) ^ (-(2 / 3 : ℝ)) := by
      gcongr; norm_num
    have hterm2 : (if (k_hat : ℝ) ≤ 2 * (N : ℝ) ^ (2 * τ) then
        (N : ℝ) ^ (-(2 / 3 : ℝ) + 3 * τ) else 0) ≤
        3 * (N : ℝ) ^ (4 * τ) * (k_hat : ℝ) ^ (-(1 / 3 : ℝ)) * (N : ℝ) ^ (-(2 / 3 : ℝ)) := by
      split_ifs with hkh_le
      · have hinv : (2 * (N : ℝ) ^ (2 * τ)) ^ (-(1 / 3 : ℝ)) ≤ (k_hat : ℝ) ^ (-(1 / 3 : ℝ)) :=
          Real.rpow_le_rpow_of_nonpos hkh_pos hkh_le (by norm_num)
        have h2p : (1 / 2 : ℝ) ≤ (2 : ℝ) ^ (-(1 / 3 : ℝ)) := by
          rw [Real.rpow_neg zero_le_two]
          have h1 : (2 : ℝ) ^ (1 / 3 : ℝ) ≤ 2 := by
            have h := Real.rpow_le_rpow_of_exponent_le one_le_two (by norm_num : (1 / 3 : ℝ) ≤ 1)
            simpa using h
          simpa only [one_div] using inv_anti₀ (Real.rpow_pos_of_pos zero_lt_two _) h1
        have hmul_pow : (2 * (N : ℝ) ^ (2 * τ)) ^ (-(1 / 3 : ℝ)) =
            (2 : ℝ) ^ (-(1 / 3 : ℝ)) * (N : ℝ) ^ (-(2 / 3 : ℝ) * τ) := by
          rw [Real.mul_rpow zero_le_two (Real.rpow_nonneg hN_pos.le _), ← Real.rpow_mul hN_pos.le]
          congr 2; ring
        have hN_split : (N : ℝ) ^ (-(2 / 3 : ℝ) + 3 * τ) =
            (N : ℝ) ^ (4 * τ) * (N : ℝ) ^ (-(1 / 3 : ℝ) * τ) *
              (N : ℝ) ^ (-(2 / 3 : ℝ) * τ) * (N : ℝ) ^ (-(2 / 3 : ℝ)) := by
          rw [← Real.rpow_add hN_pos, ← Real.rpow_add hN_pos, ← Real.rpow_add hN_pos]
          congr 1; ring
        have hNtau_inv : (N : ℝ) ^ (-(1 / 3 : ℝ) * τ) ≤ 1 / 2 := by
          rw [show -(1 / 3 : ℝ) * τ = -((1 / 3 : ℝ) * τ) by ring, Real.rpow_neg hN_pos.le]
          simpa only [one_div] using inv_anti₀ zero_lt_two hN_tau
        calc (N : ℝ) ^ (-(2 / 3 : ℝ) + 3 * τ)
            = (N : ℝ) ^ (4 * τ) * ((N : ℝ) ^ (-(1 / 3 : ℝ) * τ) *
                (N : ℝ) ^ (-(2 / 3 : ℝ) * τ)) * (N : ℝ) ^ (-(2 / 3 : ℝ)) := by
              rw [hN_split]; ring
          _ ≤ (N : ℝ) ^ (4 * τ) * ((1 / 2 : ℝ) * (N : ℝ) ^ (-(2 / 3 : ℝ) * τ)) *
                (N : ℝ) ^ (-(2 / 3 : ℝ)) := by gcongr
          _ ≤ (N : ℝ) ^ (4 * τ) * ((2 : ℝ) ^ (-(1 / 3 : ℝ)) * (N : ℝ) ^ (-(2 / 3 : ℝ) * τ)) *
                (N : ℝ) ^ (-(2 / 3 : ℝ)) := by gcongr
          _ = (N : ℝ) ^ (4 * τ) * (2 * (N : ℝ) ^ (2 * τ)) ^ (-(1 / 3 : ℝ)) *
                (N : ℝ) ^ (-(2 / 3 : ℝ)) := by rw [← hmul_pow]
          _ ≤ (N : ℝ) ^ (4 * τ) * (k_hat : ℝ) ^ (-(1 / 3 : ℝ)) *
                (N : ℝ) ^ (-(2 / 3 : ℝ)) := by gcongr
          _ ≤ 3 * (N : ℝ) ^ (4 * τ) * (k_hat : ℝ) ^ (-(1 / 3 : ℝ)) *
                (N : ℝ) ^ (-(2 / 3 : ℝ)) := by
              have hnn : 0 ≤ (N : ℝ) ^ (4 * τ) * (k_hat : ℝ) ^ (-(1 / 3 : ℝ)) *
                  (N : ℝ) ^ (-(2 / 3 : ℝ)) := by positivity
              linarith
      · positivity
    linarith
  exact ⟨hpt, sum_eigenvalue_rigidity_sq_le hN1 hA hpt⟩

private lemma exists_nat_log_le_rpow {τ : ℝ} (hτ : 0 < τ) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → 23 * (1 + Real.log (12 * (N : ℝ))) ≤ (N : ℝ) ^ τ := by
  have h1 := isLittleO_log_rpow_atTop hτ
  rw [Asymptotics.isLittleO_iff] at h1
  obtain ⟨R, hR⟩ := Filter.eventually_atTop.mp (h1 (show (0 : ℝ) < 1 / 46 by norm_num))
  obtain ⟨N_c, hN_c⟩ := PaperLib.Probability.exists_nat_le_rpow hτ (2 * (23 * (1 + Real.log 12)))
  refine ⟨max 2 (max N_c (⌈R⌉₊ + 1)), fun N hN ↦ ?_⟩
  have hN1 : 1 ≤ N := by
    have : 2 ≤ N := (le_max_left _ _).trans hN; omega
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN1
  have hN_geR : R ≤ (N : ℝ) := by
    have : ⌈R⌉₊ + 1 ≤ N := ((le_max_right _ _).trans (le_max_right _ _)).trans hN
    exact (Nat.le_ceil R).trans (by exact_mod_cast (by omega : ⌈R⌉₊ ≤ N))
  have hlog_N : 23 * Real.log (N : ℝ) ≤ (N : ℝ) ^ τ / 2 := by
    have h := hR (N : ℝ) hN_geR
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Real.log_nonneg (by exact_mod_cast hN1)),
      abs_of_nonneg (Real.rpow_nonneg hN_pos.le _)] at h
    linarith
  have hconst : 23 * (1 + Real.log 12) ≤ (N : ℝ) ^ τ / 2 := by
    have h := hN_c N (((le_max_left _ _).trans (le_max_right _ _)).trans hN)
    linarith
  have hlog_mul : Real.log (12 * (N : ℝ)) = Real.log 12 + Real.log (N : ℝ) :=
    Real.log_mul (by norm_num) hN_pos.ne'
  rw [hlog_mul]; linarith

/-- **Combined optimal eigenvalue rigidity, local semicircle law, and `L²` expectation bound for
sub-Gaussian ensembles** (`GOE(N)` and OU-evolved matrices `H_t`): for `N * K ≤ C_K`, there exists
a measurable event `Ω_rig` with failure probability `≤ N^{-D}` on which optimal local law,
pointwise bulk/edge rigidity, and summed `L²` rigidity hold, and furthermore
`𝔼[∑_k (λ_k - γ_{N, k})²] ≤ N^{-1 + 9 τ}`. -/
theorem eigenvalue_rigidity_of_subgaussian_pi {c₁ c₂ c₃ C_K τ D : ℝ}
    (hc₁ : 0 < c₁) (hc₂ : c₁ ≤ c₂) (hc₃ : 0 ≤ c₃) (hCK : 0 < C_K)
    (hτ_pos : 0 < τ) (hτ_le : τ ≤ 1 / 6) (hD_pos : 0 < D) :
    ∃ N₀ : ℕ, ∀ (N : ℕ), N₀ ≤ N →
      ∀ (ν : {ij : Fin N × Fin N // ij.1 ≤ ij.2} → Measure ℝ)
        [∀ e, IsProbabilityMeasure (ν e)] {K : ℝ≥0},
        (∀ e, HasSubgaussianMGF id K (ν e)) →
        (∀ e, ∫ r, r ∂(ν e) = 0) →
        (∀ i j : Fin N, i ≠ j → c₁ / (N : ℝ) ≤ ∫ r, r ^ 2 ∂(ν (upperIdx i j))) →
        (∀ i j : Fin N, ∫ r, r ^ 2 ∂(ν (upperIdx i j)) ≤ c₂ / (N : ℝ)) →
        (∀ i : Fin N,
          |∑ j : Fin N, (∫ r, r ^ 2 ∂(ν (upperIdx i j))) - 1| ≤ c₃ / (N : ℝ)) →
        (N : ℝ) * (K : ℝ) ≤ C_K →
        let η_min : ℝ := (N : ℝ) ^ (-(1 : ℝ) + τ)
        let η_max : ℝ := localLawEtaMax c₁ c₂
        ∃ Ω_rig : Set ({ij : Fin N × Fin N // ij.1 ≤ ij.2} → ℝ),
          MeasurableSet Ω_rig ∧
          (Measure.pi ν).real Ω_rigᶜ ≤ (N : ℝ) ^ (-D) ∧
          (∀ x ∈ Ω_rig,
            (∀ k : Fin N,
              |(isHermitian_symMatrixOfUpper x).eigenvalues₀ (k.cast (Fintype.card_fin N).symm) -
                semicircleClassicalLocation N k| ≤
                40 * (N : ℝ) ^ (4 * τ) *
                  ((min (k.val + 1) (N - k.val) : ℕ) : ℝ) ^ (-(1 / 3 : ℝ)) *
                  (N : ℝ) ^ (-(2 / 3 : ℝ))) ∧
            (∑ k : Fin N,
              ((isHermitian_symMatrixOfUpper x).eigenvalues₀ (k.cast (Fintype.card_fin N).symm) -
                semicircleClassicalLocation N k) ^ 2 ≤
              9600 * (N : ℝ) ^ (-(1 : ℝ) + 8 * τ)) ∧
            (∀ z : ℂ, |z.re| ≤ 5 → η_min ≤ z.im → z.im ≤ η_max →
              let A := symMatrixOfUpper x
              let mN : ℂ := (N : ℂ)⁻¹ * ∑ i : Fin N, (A - z • 1)⁻¹ i i
              let Ψ : ℝ := localLawControl N z
              ‖mN - resolventTransform (semicircleReal 0 1) z‖ ≤
                (N : ℝ) ^ (τ / 2) / ((N : ℝ) * z.im) ∧
              (∀ i : Fin N, ‖(A - z • 1)⁻¹ i i -
                resolventTransform (semicircleReal 0 1) z‖ ≤ (N : ℝ) ^ (τ / 2) * Ψ) ∧
              (∀ i j : Fin N, i ≠ j → ‖(A - z • 1)⁻¹ i j‖ ≤ (N : ℝ) ^ (τ / 2) * Ψ))) ∧
          Integrable (fun x ↦ ∑ k : Fin N,
            ((isHermitian_symMatrixOfUpper x).eigenvalues₀ (k.cast (Fintype.card_fin N).symm) -
              semicircleClassicalLocation N k) ^ 2) (Measure.pi ν) ∧
          ∫ x, ∑ k : Fin N,
            ((isHermitian_symMatrixOfUpper x).eigenvalues₀ (k.cast (Fintype.card_fin N).symm) -
              semicircleClassicalLocation N k) ^ 2 ∂(Measure.pi ν) ≤
            (N : ℝ) ^ (-(1 : ℝ) + 9 * τ) := by
  set D' : ℝ := max D 12
  have hD'_pos : 0 < D' := lt_of_lt_of_le hD_pos (le_max_left _ _)
  obtain ⟨N_ed, hN_ed⟩ := spectral_edge_exclusion_of_subgaussian_pi hc₁ hc₂ hc₃ hτ_pos hτ_le
    hD'_pos hCK
  obtain ⟨N_log, hN_log⟩ := exists_nat_log_le_rpow hτ_pos
  obtain ⟨N_2, hN_2⟩ :=
    PaperLib.Probability.exists_nat_le_rpow (σ := (1 / 3 : ℝ) * τ) (by positivity) (2 : ℝ)
  set C_4 : ℝ := 48 * Real.exp (C_K / 2)
  obtain ⟨N_l2, hN_l2⟩ :=
    PaperLib.Probability.exists_nat_le_rpow (σ := τ) hτ_pos (9600 + 8 + (C_4 + 1))
  refine ⟨max 2 (max N_ed (max N_log (max N_2 N_l2))), fun N hN ↦ ?_⟩
  have hN2 : 2 ≤ N := (le_max_left _ _).trans hN
  have hN1 : 1 ≤ N := by omega
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN1
  have hN_ge1 : (1 : ℝ) ≤ N := by exact_mod_cast hN1
  have hNed : N_ed ≤ N := ((le_max_left _ _).trans (le_max_right _ _)).trans hN
  have hNlog : N_log ≤ N :=
    (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans hN
  have hN2' : N_2 ≤ N :=
    ((((le_max_left _ _).trans (le_max_right _ _)).trans
      (le_max_right _ _)).trans (le_max_right _ _)).trans hN
  have hNl2 : N_l2 ≤ N :=
    ((((le_max_right _ _).trans (le_max_right _ _)).trans
      (le_max_right _ _)).trans (le_max_right _ _)).trans hN
  intro ν _ K hν hmean hS_lo hS_le hrow hNK
  obtain ⟨Ω_edge, hΩ_meas, hΩ_prob, hΩ_all⟩ := hN_ed N hNed ν hν hmean hS_lo hS_le hrow hNK
  have hηmax_ge12 : (12 : ℝ) ≤ localLawEtaMax c₁ c₂ :=
    (by norm_num : (12 : ℝ) ≤ 4000).trans (le_max_left _ _)
  have hΩ_rig : ∀ x ∈ Ω_edge,
      (∀ k : Fin N,
        |(isHermitian_symMatrixOfUpper x).eigenvalues₀ (k.cast (Fintype.card_fin N).symm) -
          semicircleClassicalLocation N k| ≤
          40 * (N : ℝ) ^ (4 * τ) *
            ((min (k.val + 1) (N - k.val) : ℕ) : ℝ) ^ (-(1 / 3 : ℝ)) *
            (N : ℝ) ^ (-(2 / 3 : ℝ))) ∧
      (∑ k : Fin N,
        ((isHermitian_symMatrixOfUpper x).eigenvalues₀ (k.cast (Fintype.card_fin N).symm) -
          semicircleClassicalLocation N k) ^ 2 ≤
        9600 * (N : ℝ) ^ (-(1 : ℝ) + 8 * τ)) := fun x hx ↦
    deterministic_pointwise_and_l2_of_edge hN2 (isHermitian_symMatrixOfUpper x) hτ_pos hτ_le
      (hN_log N hNlog) (hN_2 N hN2') (hΩ_all x hx).1
      (fun z hre hlo hhi ↦ ((hΩ_all x hx).2 z hre hlo (hhi.trans hηmax_ge12)).1)
  have hprob_D : (Measure.pi ν).real Ω_edgeᶜ ≤ (N : ℝ) ^ (-D) :=
    hΩ_prob.trans (Real.rpow_le_rpow_of_exponent_le hN_ge1 (neg_le_neg (le_max_left D 12)))
  have hprob_12 : (Measure.pi ν).real Ω_edgeᶜ ≤ (N : ℝ) ^ (-(12 : ℝ)) :=
    hΩ_prob.trans (Real.rpow_le_rpow_of_exponent_le hN_ge1 (neg_le_neg (le_max_right D 12)))
  have hK_le : (K : ℝ) ≤ C_K := by
    have : (1 : ℝ) * (K : ℝ) ≤ (N : ℝ) * (K : ℝ) :=
      mul_le_mul_of_nonneg_right hN_ge1 K.coe_nonneg
    linarith
  have h4 : ∀ e, Integrable (fun r : ℝ ↦ r ^ 4) (ν e) ∧ ∫ r, r ^ 4 ∂(ν e) ≤ C_4 := fun e ↦ by
    have h := integral_pow_four_le_of_hasSubgaussianMGF (hν e)
    exact ⟨h.1, h.2.trans (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (by linarith)) (by norm_num))⟩
  obtain ⟨hint_F, hE_le⟩ := l2_expectation_rigidity_of_event hN1 ν (by dsimp only [C_4]; positivity)
    h4 hΩ_meas hprob_12 (fun x hx ↦ (hΩ_rig x hx).2)
  have hE_final : ∫ x, ∑ k : Fin N,
      ((isHermitian_symMatrixOfUpper x).eigenvalues₀ (k.cast (Fintype.card_fin N).symm) -
        semicircleClassicalLocation N k) ^ 2 ∂(Measure.pi ν) ≤
      (N : ℝ) ^ (-(1 : ℝ) + 9 * τ) := by
    have hN4_le : (N : ℝ) ^ (-(4 : ℝ)) ≤ (N : ℝ) ^ (-(1 : ℝ) + 8 * τ) :=
      Real.rpow_le_rpow_of_exponent_le hN_ge1 (by linarith)
    have hC_nn : 0 ≤ 8 + (C_4 + 1) := by dsimp only [C_4]; positivity
    calc ∫ x, ∑ k : Fin N,
            ((isHermitian_symMatrixOfUpper x).eigenvalues₀ (k.cast (Fintype.card_fin N).symm) -
              semicircleClassicalLocation N k) ^ 2 ∂(Measure.pi ν)
        ≤ 9600 * (N : ℝ) ^ (-(1 : ℝ) + 8 * τ) + (8 + (C_4 + 1)) * (N : ℝ) ^ (-(4 : ℝ)) := hE_le
      _ ≤ 9600 * (N : ℝ) ^ (-(1 : ℝ) + 8 * τ) +
            (8 + (C_4 + 1)) * (N : ℝ) ^ (-(1 : ℝ) + 8 * τ) := by gcongr
      _ = (9600 + 8 + (C_4 + 1)) * (N : ℝ) ^ (-(1 : ℝ) + 8 * τ) := by ring
      _ ≤ (N : ℝ) ^ τ * (N : ℝ) ^ (-(1 : ℝ) + 8 * τ) :=
          mul_le_mul_of_nonneg_right (hN_l2 N hNl2) (Real.rpow_nonneg hN_pos.le _)
      _ = (N : ℝ) ^ (-(1 : ℝ) + 9 * τ) := by
          rw [← Real.rpow_add hN_pos]; congr 1; ring
  exact ⟨Ω_edge, hΩ_meas, hprob_D,
    fun x hx ↦ ⟨(hΩ_rig x hx).1, (hΩ_rig x hx).2, (hΩ_all x hx).2⟩, hint_F, hE_final⟩

/-- **Combined optimal eigenvalue rigidity, local semicircle law, and `L²` expectation bound for
bounded-entry ensembles** (covering truncated Wigner matrices): for `|r| ≤ C_R N^{-1/2 + δ}` with
`0 ≤ δ < τ / 160`, there exists a measurable event `Ω_rig` with failure probability `≤ N^{-D}` on
which optimal local law, pointwise bulk/edge rigidity, and summed `L²` rigidity hold, and
furthermore `𝔼[∑_k (λ_k - γ_{N, k})²] ≤ N^{-1 + 9 τ}`. -/
theorem eigenvalue_rigidity_of_bounded_pi {c₁ c₂ c₃ C_R δ τ D : ℝ}
    (hc₁ : 0 < c₁) (hc₂ : c₁ ≤ c₂) (hc₃ : 0 ≤ c₃) (hCR : 0 < C_R)
    (hδ_nn : 0 ≤ δ) (hτ_pos : 0 < τ) (hτ_le : τ ≤ 1 / 6) (hδ_lt : δ < τ / 160) (hD_pos : 0 < D) :
    ∃ N₀ : ℕ, ∀ (N : ℕ), N₀ ≤ N →
      ∀ (ν : {ij : Fin N × Fin N // ij.1 ≤ ij.2} → Measure ℝ)
        [∀ e, IsProbabilityMeasure (ν e)],
        (∀ e, ∫ r, r ∂(ν e) = 0) →
        (∀ i j : Fin N, i ≠ j → c₁ / (N : ℝ) ≤ ∫ r, r ^ 2 ∂(ν (upperIdx i j))) →
        (∀ i j : Fin N, ∫ r, r ^ 2 ∂(ν (upperIdx i j)) ≤ c₂ / (N : ℝ)) →
        (∀ i : Fin N,
          |∑ j : Fin N, (∫ r, r ^ 2 ∂(ν (upperIdx i j))) - 1| ≤ c₃ / (N : ℝ)) →
        (∀ e, ∀ᵐ r ∂(ν e), |r| ≤ C_R * (N : ℝ) ^ (-(1 / 2 : ℝ) + δ)) →
        let η_min : ℝ := (N : ℝ) ^ (-(1 : ℝ) + τ)
        let η_max : ℝ := localLawEtaMax c₁ c₂
        ∃ Ω_rig : Set ({ij : Fin N × Fin N // ij.1 ≤ ij.2} → ℝ),
          MeasurableSet Ω_rig ∧
          (Measure.pi ν).real Ω_rigᶜ ≤ (N : ℝ) ^ (-D) ∧
          (∀ x ∈ Ω_rig,
            (∀ k : Fin N,
              |(isHermitian_symMatrixOfUpper x).eigenvalues₀ (k.cast (Fintype.card_fin N).symm) -
                semicircleClassicalLocation N k| ≤
                40 * (N : ℝ) ^ (4 * τ) *
                  ((min (k.val + 1) (N - k.val) : ℕ) : ℝ) ^ (-(1 / 3 : ℝ)) *
                  (N : ℝ) ^ (-(2 / 3 : ℝ))) ∧
            (∑ k : Fin N,
              ((isHermitian_symMatrixOfUpper x).eigenvalues₀ (k.cast (Fintype.card_fin N).symm) -
                semicircleClassicalLocation N k) ^ 2 ≤
              9600 * (N : ℝ) ^ (-(1 : ℝ) + 8 * τ)) ∧
            (∀ z : ℂ, |z.re| ≤ 5 → η_min ≤ z.im → z.im ≤ η_max →
              let A := symMatrixOfUpper x
              let mN : ℂ := (N : ℂ)⁻¹ * ∑ i : Fin N, (A - z • 1)⁻¹ i i
              let Ψ : ℝ := localLawControl N z
              ‖mN - resolventTransform (semicircleReal 0 1) z‖ ≤
                (N : ℝ) ^ (τ / 2) / ((N : ℝ) * z.im) ∧
              (∀ i : Fin N, ‖(A - z • 1)⁻¹ i i -
                resolventTransform (semicircleReal 0 1) z‖ ≤ (N : ℝ) ^ (τ / 2) * Ψ) ∧
              (∀ i j : Fin N, i ≠ j → ‖(A - z • 1)⁻¹ i j‖ ≤ (N : ℝ) ^ (τ / 2) * Ψ))) ∧
          Integrable (fun x ↦ ∑ k : Fin N,
            ((isHermitian_symMatrixOfUpper x).eigenvalues₀ (k.cast (Fintype.card_fin N).symm) -
              semicircleClassicalLocation N k) ^ 2) (Measure.pi ν) ∧
          ∫ x, ∑ k : Fin N,
            ((isHermitian_symMatrixOfUpper x).eigenvalues₀ (k.cast (Fintype.card_fin N).symm) -
              semicircleClassicalLocation N k) ^ 2 ∂(Measure.pi ν) ≤
            (N : ℝ) ^ (-(1 : ℝ) + 9 * τ) := by
  set D' : ℝ := max D 12
  have hD'_pos : 0 < D' := lt_of_lt_of_le hD_pos (le_max_left _ _)
  obtain ⟨N_ed, hN_ed⟩ := spectral_edge_exclusion_of_bounded_pi hc₁ hc₂ hc₃ hCR hδ_nn hτ_pos hτ_le
    hδ_lt hD'_pos
  obtain ⟨N_log, hN_log⟩ := exists_nat_log_le_rpow hτ_pos
  obtain ⟨N_2, hN_2⟩ :=
    PaperLib.Probability.exists_nat_le_rpow (σ := (1 / 3 : ℝ) * τ) (by positivity) (2 : ℝ)
  set C_4 : ℝ := C_R ^ 4
  obtain ⟨N_l2, hN_l2⟩ :=
    PaperLib.Probability.exists_nat_le_rpow (σ := τ) hτ_pos (9600 + 8 + (C_4 + 1))
  refine ⟨max 2 (max N_ed (max N_log (max N_2 N_l2))), fun N hN ↦ ?_⟩
  have hN2 : 2 ≤ N := (le_max_left _ _).trans hN
  have hN1 : 1 ≤ N := by omega
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN1
  have hN_ge1 : (1 : ℝ) ≤ N := by exact_mod_cast hN1
  have hNed : N_ed ≤ N := ((le_max_left _ _).trans (le_max_right _ _)).trans hN
  have hNlog : N_log ≤ N :=
    (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans hN
  have hN2' : N_2 ≤ N :=
    ((((le_max_left _ _).trans (le_max_right _ _)).trans
      (le_max_right _ _)).trans (le_max_right _ _)).trans hN
  have hNl2 : N_l2 ≤ N :=
    ((((le_max_right _ _).trans (le_max_right _ _)).trans
      (le_max_right _ _)).trans (le_max_right _ _)).trans hN
  intro ν _ hmean hS_lo hS_le hrow hbd
  obtain ⟨Ω_edge, hΩ_meas, hΩ_prob, hΩ_all⟩ := hN_ed N hNed ν hmean hS_lo hS_le hrow hbd
  have hηmax_ge12 : (12 : ℝ) ≤ localLawEtaMax c₁ c₂ :=
    (by norm_num : (12 : ℝ) ≤ 4000).trans (le_max_left _ _)
  have hΩ_rig : ∀ x ∈ Ω_edge,
      (∀ k : Fin N,
        |(isHermitian_symMatrixOfUpper x).eigenvalues₀ (k.cast (Fintype.card_fin N).symm) -
          semicircleClassicalLocation N k| ≤
          40 * (N : ℝ) ^ (4 * τ) *
            ((min (k.val + 1) (N - k.val) : ℕ) : ℝ) ^ (-(1 / 3 : ℝ)) *
            (N : ℝ) ^ (-(2 / 3 : ℝ))) ∧
      (∑ k : Fin N,
        ((isHermitian_symMatrixOfUpper x).eigenvalues₀ (k.cast (Fintype.card_fin N).symm) -
          semicircleClassicalLocation N k) ^ 2 ≤
        9600 * (N : ℝ) ^ (-(1 : ℝ) + 8 * τ)) := fun x hx ↦
    deterministic_pointwise_and_l2_of_edge hN2 (isHermitian_symMatrixOfUpper x) hτ_pos hτ_le
      (hN_log N hNlog) (hN_2 N hN2') (hΩ_all x hx).1
      (fun z hre hlo hhi ↦ ((hΩ_all x hx).2 z hre hlo (hhi.trans hηmax_ge12)).1)
  have hprob_D : (Measure.pi ν).real Ω_edgeᶜ ≤ (N : ℝ) ^ (-D) :=
    hΩ_prob.trans (Real.rpow_le_rpow_of_exponent_le hN_ge1 (neg_le_neg (le_max_left D 12)))
  have hprob_12 : (Measure.pi ν).real Ω_edgeᶜ ≤ (N : ℝ) ^ (-(12 : ℝ)) :=
    hΩ_prob.trans (Real.rpow_le_rpow_of_exponent_le hN_ge1 (neg_le_neg (le_max_right D 12)))
  have h4 : ∀ e, Integrable (fun r : ℝ ↦ r ^ 4) (ν e) ∧ ∫ r, r ^ 4 ∂(ν e) ≤ C_4 := fun e ↦ by
    have hpow_le1 : (N : ℝ) ^ (-(1 / 2 : ℝ) + δ) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos hN_ge1 (by linarith)
    have hae4 : ∀ᵐ r ∂(ν e), r ^ 4 ≤ C_4 := by
      filter_upwards [hbd e] with r hr
      have h1 : |r| ≤ C_R := hr.trans (mul_le_of_le_one_right hCR.le hpow_le1)
      have hpow4 : |r| ^ 4 = r ^ 4 := by
        calc |r| ^ 4 = (|r| ^ 2) ^ 2 := by ring
          _ = (r ^ 2) ^ 2 := by rw [sq_abs]
          _ = r ^ 4 := by ring
      rw [← hpow4]
      exact pow_le_pow_left₀ (abs_nonneg r) h1 4
    have hint4 : Integrable (fun r : ℝ ↦ r ^ 4) (ν e) :=
      Integrable.of_bound (by fun_prop) C_4 (by
        filter_upwards [hae4] with r hr
        rw [Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ r ^ 4)]
        exact hr)
    refine ⟨hint4, ?_⟩
    calc ∫ r, r ^ 4 ∂(ν e) ≤ ∫ _r, C_4 ∂(ν e) :=
          integral_mono_ae hint4 (integrable_const C_4) hae4
      _ = C_4 := by simp
  obtain ⟨hint_F, hE_le⟩ := l2_expectation_rigidity_of_event hN1 ν (by dsimp only [C_4]; positivity)
    h4 hΩ_meas hprob_12 (fun x hx ↦ (hΩ_rig x hx).2)
  have hE_final : ∫ x, ∑ k : Fin N,
      ((isHermitian_symMatrixOfUpper x).eigenvalues₀ (k.cast (Fintype.card_fin N).symm) -
        semicircleClassicalLocation N k) ^ 2 ∂(Measure.pi ν) ≤
      (N : ℝ) ^ (-(1 : ℝ) + 9 * τ) := by
    have hN4_le : (N : ℝ) ^ (-(4 : ℝ)) ≤ (N : ℝ) ^ (-(1 : ℝ) + 8 * τ) :=
      Real.rpow_le_rpow_of_exponent_le hN_ge1 (by linarith)
    have hC_nn : 0 ≤ 8 + (C_4 + 1) := by dsimp only [C_4]; positivity
    calc ∫ x, ∑ k : Fin N,
            ((isHermitian_symMatrixOfUpper x).eigenvalues₀ (k.cast (Fintype.card_fin N).symm) -
              semicircleClassicalLocation N k) ^ 2 ∂(Measure.pi ν)
        ≤ 9600 * (N : ℝ) ^ (-(1 : ℝ) + 8 * τ) + (8 + (C_4 + 1)) * (N : ℝ) ^ (-(4 : ℝ)) := hE_le
      _ ≤ 9600 * (N : ℝ) ^ (-(1 : ℝ) + 8 * τ) +
            (8 + (C_4 + 1)) * (N : ℝ) ^ (-(1 : ℝ) + 8 * τ) := by gcongr
      _ = (9600 + 8 + (C_4 + 1)) * (N : ℝ) ^ (-(1 : ℝ) + 8 * τ) := by ring
      _ ≤ (N : ℝ) ^ τ * (N : ℝ) ^ (-(1 : ℝ) + 8 * τ) :=
          mul_le_mul_of_nonneg_right (hN_l2 N hNl2) (Real.rpow_nonneg hN_pos.le _)
      _ = (N : ℝ) ^ (-(1 : ℝ) + 9 * τ) := by
          rw [← Real.rpow_add hN_pos]; congr 1; ring
  exact ⟨Ω_edge, hΩ_meas, hprob_D,
    fun x hx ↦ ⟨(hΩ_rig x hx).1, (hΩ_rig x hx).2, (hΩ_all x hx).2⟩, hint_F, hE_final⟩

end ProbabilityTheory
