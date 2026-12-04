module

public import TauCeti.Analysis.Sobolev.W1p.Morrey

import TauCeti.Analysis.Calculus.ContDiff.Convolution
import TauCeti.Analysis.Sobolev.Dilation
import TauCeti.Analysis.Sobolev.Morrey.Basic
import TauCeti.Analysis.Sobolev.W1p.HolderEmbedding

/-!
# Arbitrary-Order Smooth Cutoffs and Scaled Ball Morrey Inequalities

Quantitative radial smooth cutoffs and scaled ball Morrey `L^∞` estimates on finite-dimensional real
inner product spaces `E`:

1. **Arbitrary-order smooth radial cutoffs** (`exists_contDiff_cutoff_closedBall_higherOrder`):
   smooth compactly supported cutoffs on concentric balls `closedBall x₀ r ⊆ ball x₀ R` with
   uniform derivative bounds `‖D^k η x‖ ≤ c / (R - r)^k` up to any order `k_max`.
2. **Scaled ball Morrey `L^∞` bounds** (`finrank ℝ E < p`): extended-real and real-valued bounds
   for `C¹` functions on open balls (`exists_enorm_le_ball_morrey_contDiffOn`,
   `exists_norm_le_ball_morrey_contDiffOn`) and for canonical Morrey representatives of whole-space
   `W^{1,p}(E)` Sobolev functions (`exists_norm_le_ball_morrey_w1p`).
3. **Exponent sharpness witness** (`not_ball_morrey_of_lt_finrank_dim_two`): failure of the ball
   Morrey bound in dimension `2` when `p = 1 < 2`.

## Main declarations

- `TauCeti.PDE.exists_contDiff_cutoff_closedBall_higherOrder`: arbitrary-order smooth radial
  cutoffs on concentric balls with uniform `(R - r)^{-k}` derivative bounds.
- `TauCeti.PDE.exists_enorm_le_ball_morrey_contDiffOn`: scaled ball Morrey `L^∞` bound in `ℝ≥0∞`
  for `C¹` functions on `ball x₀ R` (`finrank ℝ E < p`).
- `TauCeti.PDE.exists_norm_le_ball_morrey_contDiffOn`: real-valued scaled ball Morrey `L^∞` bound
  for `C¹` functions in `W^{1,p}(ball x₀ R)`.
- `TauCeti.PDE.exists_norm_le_ball_morrey_w1p`: scaled ball Morrey `L^∞` bound for canonical
  continuous Morrey representatives of `W^{1,p}(E)` functions.
- `TauCeti.PDE.not_ball_morrey_of_lt_finrank_dim_two`: sharpness witness showing failure at `p = 1`
  in dimension `d = 2`.
-/

@[expose] public section

noncomputable section

namespace TauCeti.PDE

open ContinuousLinearMap Filter MeasureTheory Metric Module Set TopologicalSpace
open scoped ContDiff Convolution Distributions ENNReal Gradient NNReal Real Topology

/-! ### Arbitrary-Order Smooth Cutoffs on Concentric Balls -/

section HigherOrderCutoff

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Arbitrary-order smooth cutoffs on concentric balls.** For every derivative order ceiling
`k_max`, there exists `c > 0` depending only on `E` and `k_max` such that any concentric balls
`closedBall x₀ r ⊆ ball x₀ R` (`0 ≤ r < R`) admit `η ∈ C^∞_c(E, [0, 1])` equal to `1` on
`closedBall x₀ r`, with `tsupport η ⊆ ball x₀ R`, and `‖D^k η x‖ ≤ c / (R - r)^k` (`k ≤ k_max`). -/
theorem exists_contDiff_cutoff_closedBall_higherOrder (k_max : ℕ) :
    ∃ c : ℝ, 0 < c ∧ ∀ (x₀ : E) {r R : ℝ}, 0 ≤ r → r < R →
      ∃ η : E → ℝ, ContDiff ℝ ∞ η ∧ (∀ x, η x ∈ Icc (0 : ℝ) 1) ∧
        EqOn η 1 (closedBall x₀ r) ∧ HasCompactSupport η ∧ tsupport η ⊆ ball x₀ R ∧
        ∀ k ≤ k_max, ∀ x, ‖iteratedFDeriv ℝ k η x‖ ≤ c / (R - r) ^ k := by
  classical
  let _ : MeasurableSpace E := borel E; have _ : BorelSpace E := ⟨rfl⟩
  let μ : Measure E := Measure.addHaar
  let φ : ContDiffBump (0 : E) := ⟨1 / 2, 1, by norm_num, by norm_num⟩
  let ρ : E → ℝ := φ.normed μ
  have hρ_cd : ContDiff ℝ ∞ ρ := φ.contDiff_normed
  have hρ_tsupp : tsupport ρ ⊆ closedBall (0 : E) 1 := φ.tsupport_normed_eq.le
  let term : ℕ → ℝ := fun k ↦ (4 : ℝ) ^ k * ∫ y, ‖iteratedFDeriv ℝ k ρ y‖ ∂μ
  have hterm0 : ∀ k, 0 ≤ term k := fun k ↦
    mul_nonneg (by positivity) (integral_nonneg fun _ ↦ norm_nonneg _)
  let M : ℝ := 1 + ∑ k ∈ Finset.range (k_max + 1), term k
  refine ⟨M, add_pos_of_pos_of_nonneg zero_lt_one (Finset.sum_nonneg fun k _ ↦ hterm0 k),
    fun x₀ r R hr hrR ↦ ?_⟩
  have hgap : 0 < R - r := sub_pos.2 hrR
  set δ : ℝ := (R - r) / 4 with hδ_def; have hδ : 0 < δ := by positivity
  set r_mid : ℝ := (r + R) / 2 with hr_mid_def; set d : ℕ := finrank ℝ E with hd_def
  let ρδ : E → ℝ := fun y ↦ δ⁻¹ ^ d * ρ (δ⁻¹ • y)
  have hρδ_cd : ContDiff ℝ ∞ ρδ := contDiff_const.mul (hρ_cd.comp (contDiff_const_smul δ⁻¹))
  have hρδ_nonneg : ∀ y, 0 ≤ ρδ y := fun y ↦ mul_nonneg (by positivity) (φ.nonneg_normed _)
  have hρδ_tsupp : tsupport ρδ ⊆ closedBall (0 : E) δ := closure_minimal (fun y hy ↦ by
    have h2 : ‖δ⁻¹ • y‖ ≤ 1 := by
      simpa [mem_closedBall_zero_iff] using
        hρ_tsupp (subset_tsupport ρ fun h0 ↦ hy (by simp [ρδ, h0]))
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hδ.le)] at h2
    exact mem_closedBall_zero_iff.2 ((inv_mul_le_one₀ hδ).1 h2)) isClosed_closedBall
  have hρδ_cs : HasCompactSupport ρδ :=
    (isCompact_closedBall (0 : E) δ).of_isClosed_subset (isClosed_tsupport ρδ) hρδ_tsupp
  have hρδ_int : ∫ y, ρδ y ∂μ = 1 := by
    rw [show ∫ y, ρδ y ∂μ = δ⁻¹ ^ d * ∫ y, ρ (δ⁻¹ • y) ∂μ from integral_const_mul _ _,
      Measure.integral_comp_smul (μ := μ) ρ δ⁻¹]
    simp only [smul_eq_mul, ← hd_def, show ∫ y, ρ y ∂μ = 1 from φ.integral_normed, mul_one,
      abs_of_pos (inv_pos.2 (pow_pos (inv_pos.2 hδ) d))]
    exact mul_inv_cancel₀ (pow_ne_zero d (inv_ne_zero hδ.ne'))
  have hρδ_intbl : Integrable ρδ μ := hρδ_cd.continuous.integrable_of_hasCompactSupport hρδ_cs
  let ind : E → ℝ := (ball x₀ r_mid).indicator (fun _ ↦ (1 : ℝ))
  have hind_loc : LocallyIntegrable ind μ := ((integrableOn_const (hs := measure_ball_lt_top.ne)
    ).integrable_indicator measurableSet_ball).locallyIntegrable
  have hind_01 : ∀ y, 0 ≤ ind y ∧ ind y ≤ 1 := fun y ↦ by
    by_cases hy : y ∈ ball x₀ r_mid <;> simp [ind, hy]
  let η : E → ℝ := ind ⋆[lsmul ℝ ℝ, μ] ρδ
  have hη_eq : ∀ x, η x = ∫ y, ind (x - y) * ρδ y ∂μ := fun x ↦ by
    simp [η, MeasureTheory.convolution_eq_swap]
  have hη_tsupp : tsupport η ⊆ ball x₀ R :=
    (closure_minimal (fun x hx ↦ by
      by_contra hfar; refine hx ?_; rw [hη_eq x]
      refine integral_eq_zero_of_ae (Eventually.of_forall fun y ↦ ?_)
      by_cases hy : y ∈ tsupport ρδ
      · have hnot : x - y ∉ ball x₀ r_mid := by
          rw [mem_ball, dist_eq_norm, not_lt, show x - y - x₀ = (x - x₀) - y by abel]
          have : ‖y‖ ≤ δ := by simpa [mem_closedBall_zero_iff] using hρδ_tsupp hy
          have : r_mid + δ < ‖x - x₀‖ := by simpa [mem_closedBall, dist_eq_norm] using hfar
          linarith [norm_sub_norm_le (x - x₀) y]
        simp [ind, indicator_of_notMem hnot]
      · simp [image_eq_zero_of_notMem_tsupport hy]) isClosed_closedBall).trans
      (closedBall_subset_ball (by linarith [hδ_def, hr_mid_def]))
  refine ⟨η, hρδ_cs.contDiff_convolution_right (lsmul ℝ ℝ) hind_loc hρδ_cd, fun x ↦ ?_,
    fun x hx ↦ ?_, (isCompact_closedBall x₀ R).of_isClosed_subset (isClosed_tsupport η)
      (hη_tsupp.trans ball_subset_closedBall), hη_tsupp, fun k hk x ↦ ?_⟩
  · rw [hη_eq x]
    have hpt : ∀ y, ind (x - y) * ρδ y ≤ ρδ y := fun y ↦
      (mul_le_mul_of_nonneg_right (hind_01 _).2 (hρδ_nonneg _)).trans_eq (one_mul _)
    refine ⟨integral_nonneg fun y ↦ mul_nonneg (hind_01 _).1 (hρδ_nonneg _),
      (integral_mono (hρδ_intbl.mono'
        (((aestronglyMeasurable_const.indicator measurableSet_ball).comp_quasiMeasurePreserving
          (Measure.measurePreserving_sub_left μ x).quasiMeasurePreserving).mul
          hρδ_intbl.aestronglyMeasurable) (Eventually.of_forall fun y ↦ by
            simp only [Pi.mul_apply, Function.comp_apply, Real.norm_eq_abs, abs_mul]
            rw [abs_of_nonneg (hind_01 _).1, abs_of_nonneg (hρδ_nonneg _)]
            exact hpt y)) hρδ_intbl hpt).trans_eq hρδ_int⟩
  · rw [Pi.one_apply, hη_eq x, ← hρδ_int]
    refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
    by_cases hy : y ∈ tsupport ρδ
    · have hmem : x - y ∈ ball x₀ r_mid := by
        rw [mem_ball, dist_eq_norm, show x - y - x₀ = (x - x₀) - y by abel]
        have : ‖y‖ ≤ δ := by simpa [mem_closedBall_zero_iff] using hρδ_tsupp hy
        have : ‖x - x₀‖ ≤ r := by simpa [mem_closedBall, dist_eq_norm] using hx
        linarith [norm_sub_le (x - x₀) y, hδ_def, hr_mid_def]
      simp [ind, indicator_of_mem hmem]
    · simp [image_eq_zero_of_notMem_tsupport hy]
  · have hDk := hρδ_cs.iteratedFDeriv_convolution_right (lsmul ℝ ℝ) hind_loc hρδ_cd
      (n := k) (mod_cast le_top)
    rw [show (compContinuousMultilinearMapL ℝ (fun _ : Fin k ↦ E) ℝ ℝ).comp (lsmul ℝ ℝ) =
        lsmul ℝ ℝ by ext a m; simp] at hDk
    have hnorm_le : ‖iteratedFDeriv ℝ k η x‖ ≤ ∫ y, ‖iteratedFDeriv ℝ k ρδ y‖ ∂μ := by
      rw [show iteratedFDeriv ℝ k η = ind ⋆[lsmul ℝ ℝ, μ] iteratedFDeriv ℝ k ρδ from hDk,
        MeasureTheory.convolution_eq_swap]
      refine norm_integral_le_of_norm_le
        (((hρδ_cd.continuous_iteratedFDeriv (by simp)).norm).integrable_of_hasCompactSupport
          (hρδ_cs.iteratedFDeriv k).norm) (Eventually.of_forall fun y ↦ ?_)
      rw [lsmul_apply, norm_smul, Real.norm_of_nonneg (hind_01 _).1]
      exact (mul_le_mul_of_nonneg_right (hind_01 _).2 (norm_nonneg _)).trans_eq (one_mul _)
    have hint_scale : ∫ y, ‖iteratedFDeriv ℝ k ρδ y‖ ∂μ =
        δ⁻¹ ^ k * ∫ y, ‖iteratedFDeriv ℝ k ρ y‖ ∂μ := by
      have hρδ_Dk : ∀ y, ‖iteratedFDeriv ℝ k ρδ y‖ =
          δ⁻¹ ^ d * δ⁻¹ ^ k * ‖iteratedFDeriv ℝ k ρ (δ⁻¹ • y)‖ := fun y ↦ by
        rw [show iteratedFDeriv ℝ k ρδ y = δ⁻¹ ^ d • iteratedFDeriv ℝ k (fun z ↦ ρ (δ⁻¹ • z)) y
            from iteratedFDeriv_const_smul_apply (a := δ⁻¹ ^ d)
              ((hρ_cd.comp (contDiff_const_smul δ⁻¹)).of_le (mod_cast le_top)).contDiffAt,
          iteratedFDeriv_comp_const_smul δ⁻¹ (hρ_cd.of_le (mod_cast le_top)), norm_smul,
          norm_smul, Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity),
          mul_assoc]
      simp_rw [hρδ_Dk]
      rw [integral_const_mul, Measure.integral_comp_smul (μ := μ)
        (fun z ↦ ‖iteratedFDeriv ℝ k ρ z‖) δ⁻¹]
      simp only [smul_eq_mul, ← hd_def, abs_of_pos (inv_pos.2 (pow_pos (inv_pos.2 hδ) d))]
      linear_combination (δ⁻¹ ^ k * ∫ y, ‖iteratedFDeriv ℝ k ρ y‖ ∂μ) *
        mul_inv_cancel₀ (pow_ne_zero d (inv_ne_zero hδ.ne'))
    calc ‖iteratedFDeriv ℝ k η x‖
        ≤ δ⁻¹ ^ k * ∫ y, ‖iteratedFDeriv ℝ k ρ y‖ ∂μ := hnorm_le.trans_eq hint_scale
      _ = term k / (R - r) ^ k := by rw [hδ_def, inv_div, div_pow, div_mul_eq_mul_div]
      _ ≤ M / (R - r) ^ k := div_le_div_of_nonneg_right (by
          linarith [Finset.single_le_sum (fun j _ ↦ hterm0 j)
            (Finset.mem_range.2 (Nat.lt_succ_of_le hk))]) (by positivity)

end HigherOrderCutoff

/-! ### Scaled Ball Morrey Inequality -/

section BallMorrey

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- **Scaled ball Morrey `L^∞` bound (extended-real form for `C¹` functions).**
For `(finrank ℝ E : ℝ≥0) < p`, there exists `C > 0` depending only on `E` and `p` such that for
every center `x₀ : E`, radius `R > 0`, and `g ∈ C¹(ball x₀ R)`,
`‖g x‖ₑ ≤ C R^{-d/p} (‖g‖_{Lᵖ(B_R)} + R ‖Dg‖_{Lᵖ(B_R)})` for all `x ∈ ball x₀ R`. -/
public theorem exists_enorm_le_ball_morrey_contDiffOn {p : ℝ≥0} (hp : (finrank ℝ E : ℝ≥0) < p) :
    ∃ C : ℝ, 0 < C ∧ ∀ (x₀ : E) {R : ℝ}, 0 < R → ∀ {g : E → ℝ},
      ContDiffOn ℝ 1 g (ball x₀ R) → ∀ x ∈ ball x₀ R,
        ‖g x‖ₑ ≤ ENNReal.ofReal (C * R ^ (-(finrank ℝ E : ℝ) / (p : ℝ))) *
          (eLpNorm g p (volume.restrict (ball x₀ R)) +
            ENNReal.ofReal R * eLpNorm (fderiv ℝ g) p (volume.restrict (ball x₀ R))) := by
  set d : ℕ := finrank ℝ E with hd_def; set v₁ : ℝ := volume.real (ball (0 : E) 1)
  have hv₁_pos : 0 < v₁ := ENNReal.toReal_pos (measure_ball_pos volume 0 one_pos).ne'
    measure_ball_lt_top.ne
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (zero_le.trans_lt hp)
  rcases subsingleton_or_nontrivial E with hE | hE
  · refine ⟨v₁ ^ (-(1 : ℝ) / (p : ℝ)) + 1, by positivity, fun x₀ {R} hR {g} _ x _ ↦ ?_⟩
    have hd0 : d = 0 := Module.finrank_zero_of_subsingleton
    have hball_eq : ball x₀ R = ball (0 : E) 1 := by
      ext y; simp [Subsingleton.elim y x₀, Subsingleton.elim x₀ 0, hR]
    have hvol : volume (ball x₀ R) = ENNReal.ofReal v₁ := by
      rw [hball_eq, ← MeasureTheory.ofReal_measureReal (μ := (volume : Measure E))
        measure_ball_lt_top.ne]
    have hμ0 : volume.restrict (ball x₀ R) ≠ 0 := fun h0 ↦
      (measure_ball_pos volume x₀ hR).ne' (by
        simpa [Measure.restrict_apply_univ] using congrArg (fun m : Measure E ↦ m Set.univ) h0)
    have hlp : eLpNorm g p (volume.restrict (ball x₀ R)) =
        ‖g x‖ₑ * (volume (ball x₀ R)) ^ (1 / (p : ℝ)) := by
      rw [show g = fun _ ↦ g x from funext fun y ↦ congrArg g (Subsingleton.elim y x),
        eLpNorm_const (g x) (by exact_mod_cast hp_pos.ne') hμ0]; simp
    rw [hlp, hvol, hd0]
    simp only [Nat.cast_zero, neg_zero, zero_div, Real.rpow_zero, mul_one]
    have hpow : ENNReal.ofReal (v₁ ^ (-(1 : ℝ) / (p : ℝ))) *
        (ENNReal.ofReal v₁) ^ (1 / (p : ℝ)) = 1 := by
      rw [ENNReal.ofReal_rpow_of_pos hv₁_pos, ← ENNReal.ofReal_mul (by positivity),
        ← Real.rpow_add hv₁_pos, neg_div, neg_add_cancel, Real.rpow_zero, ENNReal.ofReal_one]
    calc ‖g x‖ₑ = ENNReal.ofReal (v₁ ^ (-(1 : ℝ) / (p : ℝ))) *
            (‖g x‖ₑ * (ENNReal.ofReal v₁) ^ (1 / (p : ℝ))) := by
          rw [mul_comm ‖g x‖ₑ, ← mul_assoc, hpow, one_mul]
      _ ≤ ENNReal.ofReal (v₁ ^ (-(1 : ℝ) / (p : ℝ)) + 1) *
            (‖g x‖ₑ * (ENNReal.ofReal v₁) ^ (1 / (p : ℝ)) +
              ENNReal.ofReal R * eLpNorm (fderiv ℝ g) p (volume.restrict (ball x₀ R))) := by
          gcongr
          · linarith
          · exact le_self_add
  · have hd_pos : 0 < d := Module.finrank_pos
    have hd_ge1 : (1 : ℝ) ≤ d := by exact_mod_cast hd_pos
    have hdp : (d : ℝ) < (p : ℝ) := by exact_mod_cast hp
    have hp1 : (1 : ℝ≥0∞) ≤ (p : ℝ≥0∞) := by exact_mod_cast (show (1 : ℝ) ≤ (p : ℝ) by linarith)
    set K : ℝ := (d : ℝ) * v₁ * ((p : ℝ) - 1) / ((p : ℝ) - d)
    have hK_nonneg : 0 ≤ K := div_nonneg (mul_nonneg (by positivity) (by linarith)) (by linarith)
    set C₁ : ℝ := v₁ ^ (-(1 : ℝ) / (p : ℝ))
    set C₂ : ℝ :=
      (2 : ℝ) ^ d / (d * v₁) * K ^ (1 - 1 / (p : ℝ)) * (2 : ℝ) ^ (1 - (d : ℝ) / (p : ℝ))
    set C : ℝ := max C₁ C₂
    refine ⟨C, lt_of_lt_of_le (by positivity : 0 < C₁) (le_max_left _ _),
      fun x₀ {R} hR {g} hg x hx ↦ ?_⟩
    set B : Set E := ball x₀ R
    have hB_pos : volume B ≠ 0 := (measure_ball_pos volume x₀ hR).ne'
    have hB_top : volume B ≠ ⊤ := measure_ball_lt_top.ne
    have hvol : volume B = ENNReal.ofReal (R ^ d * v₁) := by
      rw [Measure.addHaar_ball volume x₀ hR.le, ← hd_def, ENNReal.ofReal_mul (by positivity),
        MeasureTheory.ofReal_measureReal measure_ball_lt_top.ne]
    have hsub : ‖g x - ⨍ y in B, g y ∂volume‖ₑ ≤
        ENNReal.ofReal (C₂ * R ^ (-(d : ℝ) / (p : ℝ)) * R) *
          eLpNorm (fderiv ℝ g) p (volume.restrict B) := by
      refine (TauCeti.enorm_sub_setAverage_le_of_starConvex_of_finrank_lt
        (μ := (volume : Measure E)) (D := 2 * R) isOpen_ball hg ((convex_ball x₀ R).starConvex hx)
        (fun y hy ↦ mem_closedBall.2 (by
          linarith [dist_triangle y x₀ x, mem_ball.1 hy, mem_ball'.1 hx]))
        subset_rfl hB_pos hp).trans ?_
      gcongr; rw [hvol, ← hd_def, ← ENNReal.ofReal_div_of_pos (by positivity),
        ← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
      have hfactor : (2 * R) ^ d / (d : ℝ) / (R ^ d * v₁) = (2 : ℝ) ^ d / (d * v₁) := by
        rw [mul_pow]; field_simp
      have hrpow : (2 * R) ^ (1 - (d : ℝ) / (p : ℝ)) =
          (2 : ℝ) ^ (1 - (d : ℝ) / (p : ℝ)) * (R ^ (-(d : ℝ) / (p : ℝ)) * R) := by
        rw [Real.mul_rpow zero_le_two hR.le]; congr 1
        rw [show 1 - (d : ℝ) / (p : ℝ) = -(d : ℝ) / (p : ℝ) + 1 by ring, Real.rpow_add hR,
          Real.rpow_one]
      rw [hfactor, hrpow]; simp only [C₂, K]; ring
    have havg : ‖⨍ y in B, g y ∂volume‖ₑ ≤
        ENNReal.ofReal (C₁ * R ^ (-(d : ℝ) / (p : ℝ))) * eLpNorm g p (volume.restrict B) := by
      have h1 : ‖⨍ y in B, g y ∂volume‖ₑ ≤ (volume B)⁻¹ * eLpNorm g 1 (volume.restrict B) := by
        rw [setAverage_eq, eNorm_smul, Real.eNorm_eq_ofReal_abs,
          abs_of_nonneg (inv_nonneg.2 measureReal_nonneg), measureReal_def,
          ENNReal.ofReal_inv_of_pos (ENNReal.toReal_pos hB_pos hB_top),
          ENNReal.ofReal_toReal hB_top,
          eLpNorm_one_eq_lintegral_eNorm (hg.continuousOn.aestronglyMeasurable measurableSet_ball)]
        exact mul_le_mul_of_nonneg_left (eNorm_integral_le_lintegral_eNorm g) zero_le
      have h2 := eLpNorm_le_eLpNorm_mul_rpow_measure_univ_of_pos (f := g) (μ := volume.restrict B)
        hp1 zero_lt_one
      rw [Measure.restrict_apply_univ, ENNReal.toReal_one, div_one, ENNReal.coe_toReal] at h2
      refine h1.trans ((mul_le_mul_of_nonneg_left h2 zero_le).trans ?_)
      rw [← mul_assoc, mul_comm (volume B)⁻¹, mul_assoc, mul_comm _ (eLpNorm g p _)]; gcongr
      have hpos : 0 < R ^ d * v₁ := by positivity
      rw [hvol, ← ENNReal.ofReal_inv_of_pos hpos, ENNReal.ofReal_rpow_of_pos hpos,
        ← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
      calc (R ^ d * v₁)⁻¹ * (R ^ d * v₁) ^ (1 - 1 / (p : ℝ))
          = (R ^ d * v₁) ^ (-(1 : ℝ) / (p : ℝ)) := by
            rw [mul_comm]; conv_lhs => rw [← Real.rpow_neg_one (R ^ d * v₁)]
            rw [← Real.rpow_add hpos]; congr 1; ring
        _ = (R ^ d) ^ (-(1 : ℝ) / (p : ℝ)) * v₁ ^ (-(1 : ℝ) / (p : ℝ)) :=
            Real.mul_rpow (by positivity) hv₁_pos.le
        _ = C₁ * R ^ (-(d : ℝ) / (p : ℝ)) := by
            rw [← Real.rpow_natCast R d, ← Real.rpow_mul hR.le, mul_comm]; congr 2; ring
    have htri : ‖g x‖ₑ ≤ ‖g x - ⨍ y in B, g y ∂volume‖ₑ + ‖⨍ y in B, g y ∂volume‖ₑ := by
      simpa only [sub_add_cancel] using
        eNorm_add_le (g x - ⨍ y in B, g y ∂volume) (⨍ y in B, g y ∂volume)
    calc ‖g x‖ₑ ≤ ENNReal.ofReal (C₂ * R ^ (-(d : ℝ) / (p : ℝ)) * R) *
            eLpNorm (fderiv ℝ g) p (volume.restrict B) +
          ENNReal.ofReal (C₁ * R ^ (-(d : ℝ) / (p : ℝ))) * eLpNorm g p (volume.restrict B) :=
          htri.trans (add_le_add hsub havg)
      _ ≤ ENNReal.ofReal (C * R ^ (-(d : ℝ) / (p : ℝ))) *
            (ENNReal.ofReal R * eLpNorm (fderiv ℝ g) p (volume.restrict B)) +
          ENNReal.ofReal (C * R ^ (-(d : ℝ) / (p : ℝ))) * eLpNorm g p (volume.restrict B) :=
          add_le_add (by
            rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]; gcongr; exact le_max_right _ _)
            (by gcongr; exact le_max_left _ _)
      _ = ENNReal.ofReal (C * R ^ (-(d : ℝ) / (p : ℝ))) *
            (eLpNorm g p (volume.restrict B) +
              ENNReal.ofReal R * eLpNorm (fderiv ℝ g) p (volume.restrict B)) := by
          rw [add_comm, mul_add]

/-- **Scaled ball Morrey `L^∞` bound (real-valued form for `C¹` functions with `Lᵖ` norms).**
For `(finrank ℝ E : ℝ≥0) < p`, there exists `C > 0` depending only on `E` and `p` such that for
every center `x₀ : E`, radius `R > 0`, and `g ∈ C¹(ball x₀ R)` with `g, Dg ∈ Lᵖ(ball x₀ R)`,
`‖g x‖ ≤ C R^{-d/p} (‖g‖_{Lᵖ(B_R)} + R ‖Dg‖_{Lᵖ(B_R)})` for all `x ∈ ball x₀ R`. -/
public theorem exists_norm_le_ball_morrey_contDiffOn {p : ℝ≥0} (hp : (finrank ℝ E : ℝ≥0) < p) :
    ∃ C : ℝ, 0 < C ∧ ∀ (x₀ : E) {R : ℝ}, 0 < R → ∀ {g : E → ℝ},
      ContDiffOn ℝ 1 g (ball x₀ R) →
      MemLp g p (volume.restrict (ball x₀ R)) →
      MemLp (fderiv ℝ g) p (volume.restrict (ball x₀ R)) →
      ∀ x ∈ ball x₀ R,
        ‖g x‖ ≤ C * R ^ (-(finrank ℝ E : ℝ) / (p : ℝ)) *
          ((eLpNorm g p (volume.restrict (ball x₀ R))).toReal +
            R * (eLpNorm (fderiv ℝ g) p (volume.restrict (ball x₀ R))).toReal) := by
  obtain ⟨C, hC, h⟩ := exists_enorm_le_ball_morrey_contDiffOn (E := E) hp
  refine ⟨C, hC, fun x₀ {R} hR {g} hg hgp hDgp x hx ↦ ?_⟩
  have h1 := h x₀ hR hg x hx
  rw [← ofReal_norm, ← ENNReal.ofReal_toReal hgp.eLpNorm_ne_top,
    ← ENNReal.ofReal_toReal hDgp.eLpNorm_ne_top, ← ENNReal.ofReal_mul hR.le,
    ← ENNReal.ofReal_add ENNReal.toReal_nonneg (by positivity),
    ← ENNReal.ofReal_mul (by positivity)] at h1
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 h1

/-- Convergence of restricted `Lᵖ(B)` real norms from `Lp G p (volume.restrict ⊤)`. -/
private lemma tendsto_toReal_eLpNorm_restrict_of_tendsto_Lp {G : Type*} [NormedAddCommGroup G]
    {p : ℝ≥0∞} [Fact (1 ≤ p)] {B : Set E}
    {f : ℕ → Lp G p (volume.restrict ((⊤ : Opens E) : Set E))}
    {g : Lp G p (volume.restrict ((⊤ : Opens E) : Set E))}
    (hfg : Tendsto f atTop (𝓝 g)) :
    Tendsto (fun n ↦ (eLpNorm (f n) p (volume.restrict B)).toReal) atTop
      (𝓝 (eLpNorm g p (volume.restrict B)).toReal) := by
  have hsub : Tendsto (fun n ↦ eLpNorm ((f n : E → G) - (g : E → G)) p (volume.restrict B))
      atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa [Opens.coe_top, Measure.restrict_univ] using
        (Lp.tendsto_Lp_iff_tendsto_eLpNorm' f g).1 hfg)
      (fun _ ↦ zero_le) (fun _ ↦ eLpNorm_mono_measure _ Measure.restrict_le_self)
  have hfin : ∀ w : Lp G p (volume.restrict ((⊤ : Opens E) : Set E)),
      eLpNorm (w : E → G) p (volume.restrict B) ≠ ⊤ := fun w ↦
    ((Lp.memLp w).mono_measure (by simp [Opens.coe_top, Measure.restrict_le_self])).eLpNorm_ne_top
  have hp1 : (1 : ℝ≥0∞) ≤ p := Fact.out
  refine Metric.tendsto_atTop.2 fun ε hε ↦ ?_
  obtain ⟨N, hN⟩ := (ENNReal.tendsto_atTop_zero.1 hsub) (ENNReal.ofReal (ε / 2))
    (ENNReal.ofReal_pos.2 (half_pos hε))
  refine ⟨N, fun n hn ↦ ?_⟩
  have hd_le := hN n hn
  have hd_fin : eLpNorm ((f n : E → G) - (g : E → G)) p (volume.restrict B) ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top hd_le
  have h1r := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hfin g, hd_fin⟩)
    ((congrArg (fun h ↦ eLpNorm h p (volume.restrict B))
      (by ext z; simp : (f n : E → G) = (g : E → G) + ((f n : E → G) - (g : E → G)))).trans_le
      (eLpNorm_add_le hp1))
  have h2r := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hfin (f n), hd_fin⟩)
    ((congrArg (fun h ↦ eLpNorm h p (volume.restrict B))
      (by ext z; simp : (g : E → G) = (f n : E → G) - ((f n : E → G) - (g : E → G)))).trans_le
      (eLpNorm_sub_le hp1))
  rw [ENNReal.toReal_add (hfin g) hd_fin] at h1r
  rw [ENNReal.toReal_add (hfin (f n)) hd_fin] at h2r
  have hd_real : (eLpNorm ((f n : E → G) - (g : E → G)) p (volume.restrict B)).toReal ≤ ε / 2 := by
    simpa [ENNReal.toReal_ofReal (half_pos hε).le] using
      ENNReal.toReal_mono ENNReal.ofReal_ne_top hd_le
  rw [Real.dist_eq, abs_lt]; constructor <;> linarith

/-- Pointwise convergence of test functions to the Morrey representative in `W^{1,p}(E)`. -/
private lemma tendsto_testFunction_morreyRepresentative {p : ℝ≥0} [Fact (1 ≤ (p : ℝ≥0∞))]
    (hp : (finrank ℝ E : ℝ≥0) < p) {φ : ℕ → 𝓓((⊤ : Opens E), ℝ)}
    {u : TauCeti.W1p (volume : Measure E) ⊤ (p : ℝ≥0∞)}
    (hφ : Tendsto (fun n ↦ TauCeti.W1p.ofTestFunctionₗ (volume : Measure E) ⊤ (p : ℝ≥0∞) (φ n))
      atTop (𝓝 u)) (x : E) :
    Tendsto (fun n ↦ (φ n : E → ℝ) x) atTop (𝓝 (TauCeti.W1p.morreyRepresentative u hp x)) := by
  set useq := fun n ↦ TauCeti.W1p.ofTestFunctionₗ (volume : Measure E) ⊤ (p : ℝ≥0∞) (φ n)
  have htop : (volume : Measure E).restrict ((⊤ : Opens E) : Set E) = volume := by
    simp [Opens.coe_top]
  have hmor_eq : ∀ n, TauCeti.W1p.morreyRepresentative (useq n) hp = (φ n : E → ℝ) := fun n ↦ by
    have hval_ae : (TauCeti.W1p.value (useq n) : E → ℝ) =ᵐ[volume] (φ n : E → ℝ) := by
      rw [show TauCeti.W1p.value (useq n) = TauCeti.testFunctionLp (mu := volume) (p : ℝ≥0∞) (φ n)
        from TauCeti.W1p.value_ofTestFunctionₗ (φ n)]
      exact (TauCeti.testFunctionLp_apply_ae (mu := volume) (p : ℝ≥0∞) (φ n)).filter_mono
        (ae_mono htop.ge)
    exact (Continuous.ae_eq_iff_eq (volume : Measure E)
      (TauCeti.W1p.continuous_morreyRepresentative (useq n) hp) (φ n).continuous).1
      ((TauCeti.W1p.value_ae_eq_morreyRepresentative (useq n) hp).symm.trans hval_ae)
  have hdiff_norm : Tendsto (fun n ↦ ‖TauCeti.W1p.morreyEmbedding hp (useq n) -
      TauCeti.W1p.morreyEmbedding hp u‖) atTop (𝓝 0) := by
    simpa only [Function.comp_def, toReal_eNorm, ENNReal.toReal_zero] using
      (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp
        (TauCeti.W1p.tendsto_enorm_morreyEmbedding_sub hp hφ)
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) hdiff_norm
  rw [← hmor_eq n]
  have hsub_rep : TauCeti.W1p.morreyRepresentative (useq n - u) hp x =
      TauCeti.W1p.morreyRepresentative (useq n) hp x - TauCeti.W1p.morreyRepresentative u hp x := by
    rw [show useq n - u = useq n + (-1 : ℝ) • u by rw [neg_one_smul, sub_eq_add_neg],
      TauCeti.W1p.morreyRepresentative_add, TauCeti.W1p.morreyRepresentative_smul]
    simp [sub_eq_add_neg]
  simpa only [← map_sub, TauCeti.W1p.morreyEmbedding_apply_apply, hsub_rep] using
    (TauCeti.W1p.morreyEmbedding hp (useq n) - TauCeti.W1p.morreyEmbedding hp u).norm_apply_le x

/-- Restricted `Lᵖ(B)` norm identities for a test function embedded in `W^{1,p}(E)`. -/
private lemma eLpNorm_w1p_ofTestFunctionₗ_restrict {p : ℝ≥0} [Fact (1 ≤ (p : ℝ≥0∞))]
    (B : Set E) (φ : 𝓓((⊤ : Opens E), ℝ)) :
    let u := TauCeti.W1p.ofTestFunctionₗ (volume : Measure E) ⊤ (p : ℝ≥0∞) φ
    eLpNorm (φ : E → ℝ) (p : ℝ≥0∞) (volume.restrict B) =
      eLpNorm (TauCeti.W1p.value u) (p : ℝ≥0∞) (volume.restrict B) ∧
    eLpNorm (fderiv ℝ (φ : E → ℝ)) (p : ℝ≥0∞) (volume.restrict B) =
      eLpNorm (TauCeti.W1p.gradient u) (p : ℝ≥0∞) (volume.restrict B) := by
  intro u
  have htop : (volume : Measure E).restrict ((⊤ : Opens E) : Set E) = volume := by
    simp [Opens.coe_top]
  have hval_ae : (TauCeti.W1p.value u : E → ℝ) =ᵐ[volume] (φ : E → ℝ) := by
    rw [show TauCeti.W1p.value u = TauCeti.testFunctionLp (mu := volume) (p : ℝ≥0∞) φ from
      TauCeti.W1p.value_ofTestFunctionₗ φ]
    exact (TauCeti.testFunctionLp_apply_ae (mu := volume) (p : ℝ≥0∞) φ).filter_mono
      (ae_mono htop.ge)
  have hgrad_ae : ∀ᵐ z ∂(volume.restrict B),
      ‖fderiv ℝ (φ : E → ℝ) z‖ = ‖TauCeti.W1p.gradient u z‖ := by
    have h1 : (TauCeti.W1p.gradient u : E → E) =ᵐ[volume] ∇ (φ : E → ℝ) := by
      rw [show TauCeti.W1p.gradient u = TauCeti.gradientTestFunctionLp (mu := volume) (p : ℝ≥0∞) φ
        from TauCeti.W1p.gradient_ofTestFunctionₗ φ]
      exact (TauCeti.gradientTestFunctionLp_apply_ae (mu := volume) (p : ℝ≥0∞) φ).filter_mono
        (ae_mono htop.ge)
    filter_upwards [ae_restrict_of_ae h1] with z hz
    rw [hz, gradient, LinearIsometryEquiv.norm_map]
  exact ⟨eLpNorm_congr_ae (ae_restrict_of_ae hval_ae.symm),
    eLpNorm_congr_norm_ae
      ((((φ.contDiff.of_le (by simp)).continuous_fderiv one_ne_zero)).aestronglyMeasurable)
      ((Lp.aestronglyMeasurable _).mono_measure
        (by simp [Opens.coe_top, Measure.restrict_le_self])) hgrad_ae⟩

/-- **Scaled ball Morrey `L^∞` bound for `W^{1,p}(ℝᵈ)` Sobolev functions.**
For `(finrank ℝ E : ℝ≥0) < p` and `[Fact (1 ≤ (p : ℝ≥0∞))]`, there exists `C > 0` depending only
on `E` and `p` such that for every `u ∈ W^{1,p}(E)`, center `x₀ : E`, and radius `R > 0`, the
continuous Morrey representative `u*` satisfies
`‖u* x‖ ≤ C R^{-d/p} (‖u‖_{Lᵖ(B_R)} + R ‖∇u‖_{Lᵖ(B_R)})` for all `x ∈ ball x₀ R`. -/
public theorem exists_norm_le_ball_morrey_w1p {p : ℝ≥0} [Fact (1 ≤ (p : ℝ≥0∞))]
    (hp : (finrank ℝ E : ℝ≥0) < p) :
    ∃ C : ℝ, 0 < C ∧ ∀ (u : TauCeti.W1p (volume : Measure E) ⊤ (p : ℝ≥0∞))
      (x₀ : E) {R : ℝ}, 0 < R → ∀ x ∈ ball x₀ R,
        ‖TauCeti.W1p.morreyRepresentative u hp x‖ ≤
          C * R ^ (-(finrank ℝ E : ℝ) / (p : ℝ)) *
            ((eLpNorm (TauCeti.W1p.value u) p (volume.restrict (ball x₀ R))).toReal +
              R * (eLpNorm (TauCeti.W1p.gradient u) p (volume.restrict (ball x₀ R))).toReal) := by
  obtain ⟨C, hC, h⟩ := exists_norm_le_ball_morrey_contDiffOn (E := E) hp
  refine ⟨C, hC, fun u x₀ {R} hR x hx ↦ ?_⟩
  obtain ⟨v, hvmem, hvlim⟩ := mem_closure_iff_seq_limit.1
    (TauCeti.W1p.denseRange_ofTestFunctionₗ_top (mu := (volume : Measure E))
      (p := (p : ℝ≥0∞)) ENNReal.coe_ne_top u)
  choose φ hφ using hvmem
  set useq := fun n ↦ TauCeti.W1p.ofTestFunctionₗ (volume : Measure E) ⊤ (p : ℝ≥0∞) (φ n)
  have hφ_tendsto : Tendsto useq atTop (𝓝 u) := hvlim.congr fun n ↦ (hφ n).symm
  have hφ_bound : ∀ n : ℕ, ‖(φ n : E → ℝ) x‖ ≤ C * R ^ (-(finrank ℝ E : ℝ) / (p : ℝ)) *
      ((eLpNorm (TauCeti.W1p.valueL (useq n)) p (volume.restrict (ball x₀ R))).toReal +
        R * (eLpNorm (TauCeti.W1p.gradientL (useq n)) p (volume.restrict (ball x₀ R))).toReal) :=
    fun n ↦ by
      obtain ⟨hlp_v, hlp_g⟩ := eLpNorm_w1p_ofTestFunctionₗ_restrict (p := p) (ball x₀ R) (φ n)
      have hbd := h x₀ hR ((φ n).contDiff.of_le (by simp)).contDiffOn
        (((φ n).continuous.memLp_of_hasCompactSupport
          (φ n).hasCompactSupport).restrict (ball x₀ R))
        (((((φ n).contDiff.of_le (by simp)).continuous_fderiv
          one_ne_zero).memLp_of_hasCompactSupport ((φ n).hasCompactSupport.fderiv ℝ)).restrict
          (ball x₀ R)) x hx
      rw [TauCeti.W1p.valueL_apply, TauCeti.W1p.gradientL_apply, ← hlp_v, ← hlp_g]; exact hbd
  rw [← TauCeti.W1p.valueL_apply u, ← TauCeti.W1p.gradientL_apply u]
  exact le_of_tendsto_of_tendsto (tendsto_testFunction_morreyRepresentative hp hφ_tendsto x).norm
    (tendsto_const_nhds.mul
      ((tendsto_toReal_eLpNorm_restrict_of_tendsto_Lp (B := ball x₀ R)
        ((TauCeti.W1p.valueL.continuous.tendsto u).comp hφ_tendsto)).add
        (tendsto_const_nhds.mul (tendsto_toReal_eLpNorm_restrict_of_tendsto_Lp (B := ball x₀ R)
          ((TauCeti.W1p.gradientL.continuous.tendsto u).comp hφ_tendsto)))))
    (Eventually.of_forall hφ_bound)

end BallMorrey

/-! ### Sharpness Witness -/

section Witnesses

/-- Sharpness witness for the ball Morrey condition `finrank ℝ E < p`: in dimension `d = 2` at
`p = 1 < 2`, no constant `C` controls `‖g 0‖` by `‖g‖_{L¹(B₁)} + ‖Dg‖_{L¹(B₁)}` uniformly over
smooth functions on `ball 0 1` (by rescaling a bump `φ(x / δ)` as `δ → 0⁺`). -/
public theorem not_ball_morrey_of_lt_finrank_dim_two :
    ¬ ∃ C : ℝ, ∀ g : EuclideanSpace ℝ (Fin 2) → ℝ,
      ContDiffOn ℝ 1 g (ball 0 1) →
      MemLp g 1 (volume.restrict (ball 0 1)) →
      MemLp (fderiv ℝ g) 1 (volume.restrict (ball 0 1)) →
      ‖g 0‖ ≤ C * ((eLpNorm g 1 (volume.restrict (ball 0 1))).toReal +
        (eLpNorm (fderiv ℝ g) 1 (volume.restrict (ball 0 1))).toReal) := by
  rintro ⟨C, hC⟩
  let φ : ContDiffBump (0 : EuclideanSpace ℝ (Fin 2)) := ⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩
  have hφ_cd : ContDiff ℝ 1 (φ : EuclideanSpace ℝ (Fin 2) → ℝ) :=
    (φ.contDiff (n := (⊤ : ℕ∞))).of_le (by simp)
  have hφ_L1 : eLpNorm (φ : EuclideanSpace ℝ (Fin 2) → ℝ) 1 volume ≠ ⊤ :=
    (φ.continuous.memLp_of_hasCompactSupport φ.hasCompactSupport).eLpNorm_ne_top
  have hDφ_L1 : eLpNorm (fderiv ℝ (φ : EuclideanSpace ℝ (Fin 2) → ℝ)) 1 volume ≠ ⊤ :=
    ((hφ_cd.continuous_fderiv one_ne_zero).memLp_of_hasCompactSupport
      (φ.hasCompactSupport.fderiv ℝ)).eLpNorm_ne_top
  set A : ℝ := (eLpNorm (φ : EuclideanSpace ℝ (Fin 2) → ℝ) 1 volume).toReal
  set B : ℝ := (eLpNorm (fderiv ℝ (φ : EuclideanSpace ℝ (Fin 2) → ℝ)) 1 volume).toReal
  set δ : ℝ := (2 * (max C 0 * (A + B) + 1))⁻¹; have hδ_pos : 0 < δ := by positivity
  have hAB : 0 ≤ max C 0 * (A + B) :=
    mul_nonneg (le_max_right _ _) (add_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
  have hδ_le1 : δ ≤ 1 := by rw [inv_le_one_iff₀]; right; linarith
  let g : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ φ (δ⁻¹ • x)
  have hg_cd : ContDiff ℝ 1 g := hφ_cd.comp (contDiff_const_smul δ⁻¹)
  have hg_cs : HasCompactSupport g :=
    φ.hasCompactSupport.comp_homeomorph (Homeomorph.smul (Units.mk0 δ⁻¹ (inv_ne_zero hδ_pos.ne')))
  have hg_lp : eLpNorm g 1 volume = ENNReal.ofReal (δ ^ 2) * eLpNorm (φ : _ → ℝ) 1 volume := by
    simpa [g, abs_of_pos hδ_pos, finrank_euclideanSpace_fin] using
      Measure.eLpNorm_comp_inv_smul volume (φ : EuclideanSpace ℝ (Fin 2) → ℝ) hδ_pos.ne' 1
  have hDg_lp : eLpNorm (fderiv ℝ g) 1 volume =
      ENNReal.ofReal δ * eLpNorm (fderiv ℝ (φ : _ → ℝ)) 1 volume := by
    simpa [g, abs_of_pos hδ_pos, finrank_euclideanSpace_fin, show (2 : ℝ) - 1 = 1 by norm_num] using
      Measure.eLpNorm_fderiv_comp_inv_smul volume (φ : EuclideanSpace ℝ (Fin 2) → ℝ) hδ_pos.ne' 1
  have h0 := hC g hg_cd.contDiffOn
    ((hg_cd.continuous.memLp_of_hasCompactSupport hg_cs).restrict (ball 0 1))
    (((hg_cd.continuous_fderiv one_ne_zero).memLp_of_hasCompactSupport
      (hg_cs.fderiv ℝ)).restrict (ball 0 1))
  rw [show ‖g 0‖ = 1 by simp [g, φ.one_of_mem_closedBall (mem_closedBall_self (by norm_num))]] at h0
  have hleA : (eLpNorm g 1 (volume.restrict (ball 0 1))).toReal ≤ δ ^ 2 * A := by
    have h1 : eLpNorm g 1 (volume.restrict (ball 0 1)) ≤ eLpNorm g 1 volume :=
      eLpNorm_mono_measure g Measure.restrict_le_self
    rw [hg_lp] at h1
    simpa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (sq_nonneg δ)] using
      ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hφ_L1) h1
  have hleB : (eLpNorm (fderiv ℝ g) 1 (volume.restrict (ball 0 1))).toReal ≤ δ * B := by
    have h1 : eLpNorm (fderiv ℝ g) 1 (volume.restrict (ball 0 1)) ≤ eLpNorm (fderiv ℝ g) 1 volume :=
      eLpNorm_mono_measure (fderiv ℝ g) Measure.restrict_le_self
    rw [hDg_lp] at h1
    simpa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hδ_pos.le] using
      ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hDφ_L1) h1
  have hsum : (eLpNorm g 1 (volume.restrict (ball 0 1))).toReal +
      (eLpNorm (fderiv ℝ g) 1 (volume.restrict (ball 0 1))).toReal ≤ δ * (A + B) := by
    have : δ ^ 2 ≤ δ := by nlinarith
    nlinarith [ENNReal.toReal_nonneg (a := eLpNorm (φ : _ → ℝ) 1 volume)]
  have hC_bound : C * ((eLpNorm g 1 (volume.restrict (ball 0 1))).toReal +
      (eLpNorm (fderiv ℝ g) 1 (volume.restrict (ball 0 1))).toReal) ≤ max C 0 * (δ * (A + B)) :=
    (mul_le_mul_of_nonneg_right (le_max_left _ _)
      (add_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)).trans
      (mul_le_mul_of_nonneg_left hsum (le_max_right _ _))
  have hlt1 : max C 0 * (δ * (A + B)) < 1 := by
    rw [show max C 0 * (δ * (A + B)) = (max C 0 * (A + B)) / (2 * (max C 0 * (A + B) + 1)) by
      simp only [δ]; ring, div_lt_one (by linarith)]; linarith
  linarith

end Witnesses

end TauCeti.PDE
