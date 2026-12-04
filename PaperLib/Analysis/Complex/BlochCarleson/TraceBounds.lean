module

public import PaperLib.Analysis.Complex.BlochCarleson.BlochAzuma
public import PaperLib.Analysis.Complex.BlochCarleson.KahaneInterpolating

import Mathlib.Analysis.Convex.Integral

/-!
# Exponential-Square Carleson Trace Bounds and Kahane's Interpolating Counterexample

Establishes the exponential-square Carleson trace inequalities for holomorphic Bloch functions
`Complex.DiskBlochSpace` along Carleson sequences (`Complex.IsCarlesonSeq`) and deduces failure of
strong $\ell^1$ summability at every positive exponent on Kahane's $4$-adic
$H^\infty(\mathbb{D})$-interpolating sequence.

## Main declarations

* `Complex.exp_mul_norm_sq_le_planarPoissonIntegral`: subharmonic Poisson majorization
  `exp (a * ‖f w‖ ^ 2) ≤ TauCeti.planarPoissonIntegral (fun ζ ↦ exp (a * ‖f ζ‖ ^ 2)) c R w`
  for `DiffContOnCl ℂ f (ball c R)` via Jensen's inequality against the Poisson probability measure.
* `Complex.exists_pos_tsum_exp_bloch_sub_sq_le_of_seminorm_le_one`,
  `Complex.IsCarlesonSeq.exists_pos_tsum_exp_bloch_sub_sq_lt_le`,
  `Complex.IsCarlesonSeq.exists_pos_ennreal_tsum_exp_bloch_sub_sq_lt_le`: uniform radial-annulus
  exponential-square Carleson trace bounds.
* `Complex.exists_pos_ncard_exp_bloch_sub_sq_gt_le_of_seminorm_le_one`,
  `Complex.IsCarlesonSeq.exists_pos_ncard_exp_bloch_sub_sq_gt_le`: uniform weak-$\ell^1$
  point-dependent exponential-square Carleson trace bounds.
* `Complex.exists_isHInftyInterpolatingSeq_not_summable_exp_bloch_sub_sq`: existence of
  `b : DiskBlochSpace` and an $H^\infty(\mathbb{D})$-interpolating sequence `z : ℕ → ℂ` avoiding `0`
  along which the exponential-square Carleson series diverges at `w = 0` for every `lam > 0`.
-/

@[expose] public section

namespace Complex

open Filter MeasureTheory Metric Set Topology
open scoped ComplexConjugate ENNReal NNReal Real

/-! ### 1. Subharmonic Poisson Majorization and Uniform Radial-Annulus Trace Bound -/

section RadialAnnulusBound

private lemma convexOn_univ_exp_mul_norm_sq {a : ℝ} (ha : 0 ≤ a) :
    ConvexOn ℝ Set.univ (fun ξ : ℂ ↦ Real.exp (a * ‖ξ‖ ^ 2)) := by
  refine ⟨convex_univ, fun x _ y _ u v hu hv huv ↦ ?_⟩
  have hnorm : ‖u • x + v • y‖ ≤ u * ‖x‖ + v * ‖y‖ :=
    (norm_add_le _ _).trans_eq (by rw [norm_smul, norm_smul, Real.norm_of_nonneg hu,
      Real.norm_of_nonneg hv])
  have hsq : ‖u • x + v • y‖ ^ 2 ≤ u * ‖x‖ ^ 2 + v * ‖y‖ ^ 2 := by
    have h1 : ‖u • x + v • y‖ ^ 2 ≤ (u * ‖x‖ + v * ‖y‖) ^ 2 :=
      sq_le_sq₀ (norm_nonneg _) (by positivity) |>.mpr hnorm
    have h2 : (u * ‖x‖ + v * ‖y‖) ^ 2 ≤ (u + v) * (u * ‖x‖ ^ 2 + v * ‖y‖ ^ 2) := by
      nlinarith [sq_nonneg (‖x‖ - ‖y‖), mul_nonneg hu hv]
    rw [huv, one_mul] at h2
    exact h1.trans h2
  have hexp_arg : a * ‖u • x + v • y‖ ^ 2 ≤ u * (a * ‖x‖ ^ 2) + v * (a * ‖y‖ ^ 2) := by
    calc a * ‖u • x + v • y‖ ^ 2
        ≤ a * (u * ‖x‖ ^ 2 + v * ‖y‖ ^ 2) := mul_le_mul_of_nonneg_left hsq ha
      _ = u * (a * ‖x‖ ^ 2) + v * (a * ‖y‖ ^ 2) := by ring
  exact (Real.exp_le_exp.mpr hexp_arg).trans
    (convexOn_exp.2 (mem_univ _) (mem_univ _) hu hv huv)

/-- Subharmonic Poisson majorization for `ζ ↦ exp (a * ‖f ζ‖ ^ 2)`: if `f : ℂ → ℂ` satisfies
`DiffContOnCl ℂ f (ball c R)`, `0 ≤ a`, and `w ∈ ball c R`, then `exp (a * ‖f w‖ ^ 2)` is bounded
above by `TauCeti.planarPoissonIntegral (fun ζ ↦ exp (a * ‖f ζ‖ ^ 2)) c R w`. -/
theorem exp_mul_norm_sq_le_planarPoissonIntegral {f : ℂ → ℂ} {c w : ℂ} {R a : ℝ}
    (hf : DiffContOnCl ℂ f (ball c R)) (ha : 0 ≤ a) (hw : w ∈ ball c R) :
    Real.exp (a * ‖f w‖ ^ 2) ≤
      TauCeti.planarPoissonIntegral (fun ζ ↦ Real.exp (a * ‖f ζ‖ ^ 2)) c R w := by
  have hR : 0 < R := pos_of_mem_ball hw
  have hw_abs : w ∈ ball c |R| := by rwa [abs_of_pos hR]
  have hw_not_sph : w ∉ sphere c |R| := Set.disjoint_right.mp sphere_disjoint_ball hw_abs
  let kReal : ℝ → ℝ := fun θ ↦ (2 * Real.pi)⁻¹ * poissonKernel c w (circleMap c R θ)
  have hk_cont : Continuous kReal :=
    continuous_const.mul ((TauCeti.continuousOn_poissonKernel (c := c) hw_not_sph).comp_continuous
      (continuous_circleMap c R) fun θ ↦ by simp [abs_of_pos hR])
  have hk_nn : ∀ θ : ℝ, 0 ≤ kReal θ := fun θ ↦ mul_nonneg (by positivity) <|
    TauCeti.poissonKernel_nonneg (by
      have h1 : ‖w - c‖ < R := mem_ball_iff_norm.mp hw
      have h2 : ‖circleMap c R θ - c‖ = R := by simp [circleMap, abs_of_pos hR]
      linarith)
  let kNN : ℝ → ℝ≥0 := fun θ ↦ Real.toNNReal (kReal θ)
  have hkNN_coe : ∀ θ : ℝ, (kNN θ : ℝ) = kReal θ := fun θ ↦ Real.coe_toNNReal _ (hk_nn θ)
  have hkNN_cont : Continuous kNN := continuous_real_toNNReal.comp hk_cont
  let μ₀ : Measure ℝ := volume.restrict (Ioc (0 : ℝ) (2 * Real.pi))
  let ν : Measure ℝ := μ₀.withDensity fun θ ↦ (kNN θ : ℝ≥0∞)
  have hint_eq : ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (G : ℂ → E),
      ∫ θ, G (circleMap c R θ) ∂ν = Real.circleAverage (poissonKernel c w • G) c R := by
    intro E _ _ G
    rw [integral_withDensity_eq_integral_smul hkNN_cont.measurable]
    have hsmul : (fun θ : ℝ ↦ kNN θ • G (circleMap c R θ)) =
        fun θ : ℝ ↦ (2 * Real.pi)⁻¹ • (poissonKernel c w (circleMap c R θ) • G (circleMap c R θ)) :=
      funext fun θ ↦ by rw [NNReal.smul_def, hkNN_coe, mul_smul]
    rw [hsmul, integral_smul,
      ← intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ 2 * Real.pi),
      Real.circleAverage_def]
    rfl
  have hν_univ : ν Set.univ = 1 := by
    change μ₀.withDensity (fun θ ↦ (kNN θ : ℝ≥0∞)) Set.univ = 1
    simp_rw [show ∀ θ, (kNN θ : ℝ≥0∞) = ENNReal.ofReal (kReal θ) from fun θ ↦ by
      rw [← hkNN_coe θ, ENNReal.ofReal_coe_nnreal]]
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal hk_cont.integrableOn_Ioc (ae_of_all _ hk_nn)]
    have h1 := hint_eq (fun _ : ℂ ↦ (1 : ℝ))
    rw [integral_withDensity_eq_integral_smul hkNN_cont.measurable] at h1
    have hsm : (fun θ : ℝ ↦ kNN θ • (1 : ℝ)) = kReal := funext fun θ ↦ by
      rw [NNReal.smul_def, hkNN_coe, smul_eq_mul, mul_one]
    have hpk : (poissonKernel c w • fun _ : ℂ ↦ (1 : ℝ)) = poissonKernel c w :=
      funext fun _ ↦ mul_one _
    rw [hsm, hpk, TauCeti.circleAverage_poissonKernel hw_abs] at h1
    rw [h1, ENNReal.ofReal_one]
  have _ : IsProbabilityMeasure ν := ⟨hν_univ⟩
  let Φ : ℂ → ℝ := fun ξ ↦ Real.exp (a * ‖ξ‖ ^ 2)
  have hΦ_cont : Continuous Φ := Real.continuous_exp.comp
    (continuous_const.mul (continuous_norm.pow 2))
  have hsph_cl : sphere c R ⊆ closure (ball c R) := by
    rw [closure_ball c hR.ne']; exact sphere_subset_closedBall
  have hf_sph_cont : ContinuousOn f (sphere c R) := hf.continuousOn.mono hsph_cl
  have hf_sphere : Continuous fun θ : ℝ ↦ f (circleMap c R θ) :=
    hf_sph_cont.comp_continuous (continuous_circleMap c R) fun θ ↦ circleMap_mem_sphere c hR.le θ
  obtain ⟨Bf, hBf⟩ := (isCompact_sphere c R).exists_bound_of_continuousOn hf_sph_cont
  have hf_int : Integrable (fun θ : ℝ ↦ f (circleMap c R θ)) ν :=
    Integrable.of_bound hf_sphere.aestronglyMeasurable Bf
      (ae_of_all _ fun θ ↦ hBf _ (circleMap_mem_sphere c hR.le θ))
  obtain ⟨BΦ, hBΦ⟩ := (isCompact_sphere c R).exists_bound_of_continuousOn
    (hΦ_cont.continuousOn.comp hf_sph_cont (mapsTo_univ _ _))
  have hΦf_int : Integrable (Φ ∘ fun θ : ℝ ↦ f (circleMap c R θ)) ν :=
    Integrable.of_bound (hΦ_cont.comp hf_sphere).aestronglyMeasurable BΦ
      (ae_of_all _ fun θ ↦ hBΦ _ (circleMap_mem_sphere c hR.le θ))
  have hjensen := (convexOn_univ_exp_mul_norm_sq ha).map_integral_le hΦ_cont.continuousOn
    isClosed_univ (ae_of_all _ fun _ ↦ mem_univ _) hf_int hΦf_int
  change Φ (∫ θ, f (circleMap c R θ) ∂ν) ≤ ∫ θ, (Φ ∘ f) (circleMap c R θ) ∂ν at hjensen
  rw [hint_eq f, hf.circleAverage_poissonKernel_smul hw, hint_eq (Φ ∘ f),
    ← TauCeti.planarPoissonIntegral_def] at hjensen
  exact hjensen

private lemma moebius_point_identities (b : DiskBlochSpace) {w u : ℂ}
    (hw : w ∈ ball (0 : ℂ) 1) (hu : u ∈ ball (0 : ℂ) 1) :
    let ζ : ℂ := (u - w) / (1 - starRingEnd ℂ w * u)
    ζ ∈ ball (0 : ℂ) 1 ∧ ‖ζ‖ = TauCeti.pseudoHyperbolicExpr w u ∧
      (b.compMoebius hw) ζ = b u - b w ∧ (ζ = 0 ↔ u = w) := by
  intro ζ
  set wD : Complex.UnitDisc := Complex.UnitDisc.mk w (mem_ball_zero_iff.mp hw)
  set uD : Complex.UnitDisc := Complex.UnitDisc.mk u (mem_ball_zero_iff.mp hu)
  have hζ_coe : ζ = (TauCeti.unitDiscMoebius wD uD : ℂ) := by
    simp [ζ, wD, uD, TauCeti.coe_unitDiscMoebius]
  have hζ_mem : ζ ∈ ball (0 : ℂ) 1 :=
    hζ_coe ▸ mem_ball_zero_iff.mpr (TauCeti.unitDiscMoebius wD uD).norm_lt_one
  have hζ_norm : ‖ζ‖ = TauCeti.pseudoHyperbolicExpr w u := by
    rw [hζ_coe, TauCeti.pseudoHyperbolicExpr_comm]
    simpa [wD, uD] using TauCeti.norm_unitDiscMoebius wD uD
  have hb_eq : (b.compMoebius hw) ζ = b u - b w := hζ_coe ▸ b.compMoebius_unitDiscMoebius hw hu
  have hden_ne : 1 - starRingEnd ℂ w * u ≠ 0 :=
    TauCeti.one_sub_conj_mul_ne_zero_of_norm_le_one_of_norm_lt_one
      (mem_ball_zero_iff.mp hu).le (mem_ball_zero_iff.mp hw)
  exact ⟨hζ_mem, hζ_norm, hb_eq, by
    dsimp [ζ]; rw [div_eq_zero_iff, or_iff_left hden_ne, sub_eq_zero]⟩

private lemma norm_bloch_sub_zero_le_two_mul_norm {b : DiskBlochSpace} (hb : b.seminorm ≤ 1)
    {u : ℂ} (hu_half : ‖u‖ ≤ 1 / 2) :
    ‖b u - b 0‖ ≤ 2 * ‖u‖ := by
  have hlog_bd := b.norm_sub_zero_le_log_mul_seminorm (mem_ball_zero_iff.mpr (by linarith))
  have h1 : (1 + ‖u‖) / (1 - ‖u‖) ≤ 1 + 4 * ‖u‖ := by
    rw [div_le_iff₀ (by linarith)]; nlinarith [norm_nonneg u]
  have hlog_le : Real.log ((1 + ‖u‖) / (1 - ‖u‖)) ≤ 4 * ‖u‖ :=
    (Real.log_le_log (div_pos (by linarith [norm_nonneg u]) (by linarith)) h1).trans
      (by linarith [Real.log_le_sub_one_of_pos (by linarith [norm_nonneg u] : 0 < 1 + 4 * ‖u‖)])
  calc ‖b u - b 0‖ ≤ (1 / 2 : ℝ) * Real.log ((1 + ‖u‖) / (1 - ‖u‖)) * b.seminorm := hlog_bd
    _ ≤ (1 / 2 : ℝ) * (4 * ‖u‖) * 1 := mul_le_mul
        (mul_le_mul_of_nonneg_left hlog_le (by positivity)) hb b.seminorm_nonneg (by positivity)
    _ = 2 * ‖u‖ := by ring

private lemma neg_log_one_sub_mid_sq_le {r : ℝ} (hr_half : 1 / 2 ≤ r) (hr1 : r < 1) :
    -Real.log (1 - ((1 + r) / 2) ^ 2) ≤ 4 * (-Real.log (1 - r ^ 2)) := by
  have h1r2_pos : 0 < 1 - r ^ 2 := by nlinarith
  have hcube : (1 - r ^ 2) ^ 3 ≤ 1 / 2 :=
    (pow_le_pow_left₀ h1r2_pos.le (by nlinarith : 1 - r ^ 2 ≤ 3 / 4) 3).trans (by norm_num)
  have hpow4 : (1 - r ^ 2) ^ 4 ≤ 1 - ((1 + r) / 2) ^ 2 :=
    (show (1 - r ^ 2) ^ 4 = (1 - r ^ 2) ^ 3 * (1 - r ^ 2) by ring) ▸
      (mul_le_mul_of_nonneg_right hcube h1r2_pos.le).trans (by nlinarith [sq_nonneg (1 - r)])
  have hlog := Real.log_le_log (pow_pos h1r2_pos 4) hpow4
  rw [Real.log_pow] at hlog; linarith

private lemma summable_exp_bloch_sub_zero_sq_lt {M : ℝ} {ζ : ℕ → ℂ} (hζ : IsCarlesonSeqWith M ζ)
    (b : DiskBlochSpace) {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) {lam : ℝ} (hlam0 : 0 ≤ lam) :
    Summable fun n : ℕ ↦ if ‖ζ n‖ < r then
      Real.exp (lam * ‖b (ζ n) - b 0‖ ^ 2 / (-Real.log (1 - r ^ 2))) * (1 - ‖ζ n‖ ^ 2) else 0 := by
  obtain ⟨hr0, hr1⟩ := hr
  obtain ⟨hsum_base, _⟩ := hζ.summable_one_sub_norm_sq
  have hbase_nn : ∀ n : ℕ, 0 ≤ 1 - ‖ζ n‖ ^ 2 := fun n ↦
    sub_nonneg.mpr <| sq_le_one_iff₀ (norm_nonneg _) |>.mpr (mem_ball_zero_iff.mp (hζ.2.1 n)).le
  have hLr_pos : 0 < -Real.log (1 - r ^ 2) :=
    neg_pos.mpr (Real.log_neg (by nlinarith) (by nlinarith [sq_pos_of_pos hr0]))
  set B_r : ℝ := Real.exp (lam * ((1 / 2 : ℝ) * Real.log ((1 + r) / (1 - r)) * b.seminorm) ^ 2 /
    (-Real.log (1 - r ^ 2)))
  refine Summable.of_nonneg_of_le (fun n ↦ by
      split_ifs <;> [exact mul_nonneg (Real.exp_pos _).le (hbase_nn n); exact le_rfl])
    (fun n ↦ ?_) (hsum_base.mul_left B_r)
  split_ifs with hlt
  · refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (hbase_nn n)
    refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ hlam0) hLr_pos.le
    have hbz := b.norm_sub_zero_le_log_mul_seminorm (hζ.2.1 n)
    have hrat : (1 + ‖ζ n‖) / (1 - ‖ζ n‖) ≤ (1 + r) / (1 - r) := by
      rw [div_le_div_iff₀ (by linarith) (by linarith)]; nlinarith [norm_nonneg (ζ n)]
    have hlog_le : Real.log ((1 + ‖ζ n‖) / (1 - ‖ζ n‖)) ≤ Real.log ((1 + r) / (1 - r)) :=
      Real.log_le_log (div_pos (by linarith [norm_nonneg (ζ n)]) (by linarith)) hrat
    have hub : ‖b (ζ n) - b 0‖ ≤ (1 / 2 : ℝ) * Real.log ((1 + r) / (1 - r)) * b.seminorm :=
      hbz.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hlog_le (by positivity)) b.seminorm_nonneg)
    have hrhs_nn : 0 ≤ (1 / 2 : ℝ) * Real.log ((1 + r) / (1 - r)) * b.seminorm :=
      (norm_nonneg _).trans hub
    exact sq_le_sq₀ (norm_nonneg _) hrhs_nn |>.mpr hub
  · exact mul_nonneg (Real.exp_pos _).le (hbase_nn n)

private lemma tsum_exp_bloch_sub_zero_sq_lt_le_of_seminorm_le_one {a₀ C_az : ℝ}
    (ha₀ : a₀ ∈ Ioo (0 : ℝ) 1) (hC_az : 0 < C_az)
    (hbd_az : ∀ (b : DiskBlochSpace), b.seminorm ≤ 1 →
      ∀ {R : ℝ}, R ∈ Ioo (0 : ℝ) 1 → ∀ {a : ℝ}, a ∈ Ioc 0 a₀ →
        Real.circleAverage
          (fun z ↦ Real.exp (a * ‖b z - b 0‖ ^ 2 / (-Real.log (1 - R ^ 2)))) 0 R ≤ C_az)
    {M : ℝ} {ζ : ℕ → ℂ} (hζ : IsCarlesonSeqWith M ζ) (b : DiskBlochSpace) (hb : b.seminorm ≤ 1)
    {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) {lam : ℝ} (hlam : lam ∈ Ioc 0 (a₀ / 4)) :
    Summable (fun n : ℕ ↦ if ‖ζ n‖ < r then
      Real.exp (lam * ‖b (ζ n) - b 0‖ ^ 2 / (-Real.log (1 - r ^ 2))) * (1 - ‖ζ n‖ ^ 2) else 0) ∧
    (∑' n : ℕ, if ‖ζ n‖ < r then
      Real.exp (lam * ‖b (ζ n) - b 0‖ ^ 2 / (-Real.log (1 - r ^ 2))) * (1 - ‖ζ n‖ ^ 2) else 0) ≤
      max (Real.exp 4) ((72 * (2 : ℝ) ^ 25) * C_az) * M := by
  obtain ⟨hr0, hr1⟩ := hr; obtain ⟨hlam0, hlam_ub⟩ := hlam
  have hM_nn : 0 ≤ M := hζ.1
  obtain ⟨hsum_base, htsum_base⟩ := hζ.summable_one_sub_norm_sq
  have hbase_nn : ∀ n : ℕ, 0 ≤ 1 - ‖ζ n‖ ^ 2 := fun n ↦
    sub_nonneg.mpr <| sq_le_one_iff₀ (norm_nonneg _) |>.mpr (mem_ball_zero_iff.mp (hζ.2.1 n)).le
  have h1r2_pos : 0 < 1 - r ^ 2 := by nlinarith
  have hLr_pos : 0 < -Real.log (1 - r ^ 2) :=
    neg_pos.mpr (Real.log_neg h1r2_pos (by nlinarith [sq_pos_of_pos hr0]))
  have hsummable := summable_exp_bloch_sub_zero_sq_lt hζ b ⟨hr0, hr1⟩ hlam0.le
  set term : ℕ → ℝ := fun n ↦ if ‖ζ n‖ < r then
    Real.exp (lam * ‖b (ζ n) - b 0‖ ^ 2 / (-Real.log (1 - r ^ 2))) * (1 - ‖ζ n‖ ^ 2) else 0
  have hterm_nn : ∀ n : ℕ, 0 ≤ term n := fun n ↦ by
    dsimp [term]; split_ifs <;> [exact mul_nonneg (Real.exp_pos _).le (hbase_nn n); exact le_rfl]
  refine ⟨hsummable, ?_⟩
  rcases lt_or_ge r (1 / 2) with hr_small | hr_large
  · have hterm_le : ∀ n : ℕ, term n ≤ Real.exp 4 * (1 - ‖ζ n‖ ^ 2) := fun n ↦ by
      dsimp [term]; split_ifs with hlt
      · refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (hbase_nn n)
        rw [div_le_iff₀ hLr_pos]
        have h1 : ‖b (ζ n) - b 0‖ ≤ 2 * r :=
          (norm_bloch_sub_zero_le_two_mul_norm hb (hlt.trans hr_small).le).trans (by linarith)
        have hbz_sq : ‖b (ζ n) - b 0‖ ^ 2 ≤ 4 * r ^ 2 := by nlinarith [norm_nonneg (b (ζ n) - b 0)]
        have hLr_ge : r ^ 2 ≤ -Real.log (1 - r ^ 2) := by
          linarith [Real.log_le_sub_one_of_pos h1r2_pos]
        nlinarith [sq_nonneg r, ha₀.2]
      · exact mul_nonneg (Real.exp_pos _).le (hbase_nn n)
    calc (∑' n : ℕ, term n)
        ≤ ∑' n : ℕ, Real.exp 4 * (1 - ‖ζ n‖ ^ 2) :=
          hsummable.tsum_le_tsum hterm_le (hsum_base.mul_left _)
      _ = Real.exp 4 * ∑' n : ℕ, (1 - ‖ζ n‖ ^ 2) := tsum_mul_left
      _ ≤ Real.exp 4 * M := mul_le_mul_of_nonneg_left htsum_base (Real.exp_pos _).le
      _ ≤ max (Real.exp 4) ((72 * (2 : ℝ) ^ 25) * C_az) * M :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) hM_nn
  · set R : ℝ := (1 + r) / 2
    have hR0 : 0 < R := by dsimp [R]; linarith
    have hR1 : R < 1 := by dsimp [R]; linarith
    have hr_lt_R : r < R := by dsimp [R]; linarith
    have hLR_pos : 0 < -Real.log (1 - R ^ 2) :=
      neg_pos.mpr (Real.log_neg (by nlinarith) (by nlinarith [sq_pos_of_pos hR0]))
    have hLR_le := neg_log_one_sub_mid_sq_le hr_large hr1
    let g : ℂ → ℝ := fun z ↦ Real.exp ((2 * lam / (-Real.log (1 - R ^ 2))) * ‖b z - b 0‖ ^ 2)
    have hg_cont : ContinuousOn g (ball (0 : ℂ) 1) := Real.continuous_exp.comp_continuousOn <|
      continuousOn_const.mul ((b.differentiableOn.continuousOn.sub continuousOn_const).norm.pow 2)
    have hsph_sub : sphere (0 : ℂ) |R| ⊆ ball (0 : ℂ) 1 :=
      (abs_of_pos hR0).symm ▸ sphere_subset_ball hR1
    have hg_ci : CircleIntegrable g 0 R := (hg_cont.mono hsph_sub).circleIntegrable'
    have hg2_ci : CircleIntegrable (fun z ↦ (g z) ^ 2) 0 R :=
      ((hg_cont.pow 2).mono hsph_sub).circleIntegrable'
    have hg2_eq : ∀ z : ℂ, (g z) ^ 2 =
        Real.exp ((4 * lam) * ‖b z - b 0‖ ^ 2 / (-Real.log (1 - R ^ 2))) := fun z ↦ by
      dsimp [g]; rw [sq, ← Real.exp_add]; congr 1; ring
    have hf_dc : DiffContOnCl ℂ (fun z ↦ b z - b 0) (ball (0 : ℂ) R) :=
      ((b.differentiableOn.sub (differentiableOn_const _)).mono
        (closedBall_subset_ball hR1)).diffContOnCl_ball subset_rfl
    have hsubh : ∀ n : ℕ, ‖ζ n‖ < r →
        Real.exp (lam * ‖b (ζ n) - b 0‖ ^ 2 / (-Real.log (1 - r ^ 2))) ≤
          (TauCeti.planarPoissonIntegral g 0 R (ζ n)) ^ 2 := fun n hlt ↦ by
      have hexp1 : lam * ‖b (ζ n) - b 0‖ ^ 2 / (-Real.log (1 - r ^ 2)) ≤
          (4 * lam) * ‖b (ζ n) - b 0‖ ^ 2 / (-Real.log (1 - R ^ 2)) := by
        rw [div_le_div_iff₀ hLr_pos hLR_pos]
        calc lam * ‖b (ζ n) - b 0‖ ^ 2 * (-Real.log (1 - R ^ 2))
            = ‖b (ζ n) - b 0‖ ^ 2 * (lam * (-Real.log (1 - R ^ 2))) := by ring
          _ ≤ ‖b (ζ n) - b 0‖ ^ 2 * (4 * lam * (-Real.log (1 - r ^ 2))) :=
              mul_le_mul_of_nonneg_left (by nlinarith) (sq_nonneg _)
          _ = 4 * lam * ‖b (ζ n) - b 0‖ ^ 2 * (-Real.log (1 - r ^ 2)) := by ring
      have hp := exp_mul_norm_sq_le_planarPoissonIntegral hf_dc
        (by positivity : 0 ≤ 2 * lam / (-Real.log (1 - R ^ 2)))
        (mem_ball_zero_iff.mpr (hlt.trans hr_lt_R))
      exact (Real.exp_le_exp.mpr hexp1).trans
        (hg2_eq (ζ n) ▸ sq_le_sq₀ (Real.exp_pos _).le ((Real.exp_pos _).le.trans hp) |>.mpr hp)
    have hcarl := hζ.tsum_planarPoissonIntegral_rescale_sq_le ⟨hr0, hr1⟩ hg_ci hg2_ci
    have hca_le : Real.circleAverage (fun z ↦ (g z) ^ 2) 0 R ≤ C_az := by
      simp_rw [hg2_eq]; exact hbd_az b hb ⟨hR0, hR1⟩ ⟨by linarith, by linarith⟩
    have henn : ENNReal.ofReal (∑' n : ℕ, term n) ≤
        ENNReal.ofReal ((72 * (2 : ℝ) ^ 25) * M * C_az) := by
      rw [ENNReal.ofReal_tsum_of_nonneg hterm_nn hsummable]
      refine (_root_.tsum_le_tsum fun n ↦ ?_).trans
        (hcarl.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hca_le (by positivity))))
      dsimp [term]; split_ifs with hlt
      · exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (hsubh n hlt) (hbase_nn n))
      · simp
    exact ((ENNReal.ofReal_le_ofReal_iff (by positivity)).mp henn).trans
      ((show (72 * (2 : ℝ) ^ 25) * M * C_az = (72 * (2 : ℝ) ^ 25) * C_az * M by ring) ▸
        mul_le_mul_of_nonneg_right (le_max_right _ _) hM_nn)

/-- Quantitative seminorm-normalized radial-annulus Carleson trace inequality: there exist universal
constants `lam₀ > 0` and `K > 0` such that for every `IsCarlesonSeqWith M z` and every
`b : DiskBlochSpace` with `b.seminorm ≤ 1`, the radial-annulus exponential-square series is summable
with `tsum ≤ K * M` uniformly over all `w ∈ ball (0 : ℂ) 1`, `r ∈ Ioo 0 1`, and
`lam ∈ Ioc 0 lam₀`. -/
theorem exists_pos_tsum_exp_bloch_sub_sq_le_of_seminorm_le_one :
    ∃ lam₀ > (0 : ℝ), ∃ K > (0 : ℝ),
      ∀ {M : ℝ} {z : ℕ → ℂ}, IsCarlesonSeqWith M z → ∀ (b : DiskBlochSpace), b.seminorm ≤ 1 →
        ∀ {w : ℂ}, w ∈ ball (0 : ℂ) 1 → ∀ {r : ℝ}, r ∈ Ioo (0 : ℝ) 1 →
          ∀ {lam : ℝ}, lam ∈ Ioc 0 lam₀ →
            Summable (fun n : ℕ ↦ if TauCeti.pseudoHyperbolicExpr w (z n) < r then
              Real.exp (lam * ‖b (z n) - b w‖ ^ 2 / (-Real.log (1 - r ^ 2))) *
                (1 - TauCeti.pseudoHyperbolicExpr w (z n) ^ 2) else 0) ∧
            (∑' n : ℕ, if TauCeti.pseudoHyperbolicExpr w (z n) < r then
              Real.exp (lam * ‖b (z n) - b w‖ ^ 2 / (-Real.log (1 - r ^ 2))) *
                (1 - TauCeti.pseudoHyperbolicExpr w (z n) ^ 2) else 0) ≤ K * M := by
  obtain ⟨a₀, ha₀, C_az, hC_az, hbd_az⟩ := exists_pos_circleAverage_exp_norm_sub_zero_sq_le
  refine ⟨a₀ / 4, by linarith [ha₀.1], max (Real.exp 4) ((72 * (2 : ℝ) ^ 25) * C_az),
    lt_max_of_lt_left (Real.exp_pos 4), fun {M z} hz b hb {w} hw {r} hr {lam} hlam ↦ ?_⟩
  let ζ : ℕ → ℂ := fun n ↦ (z n - w) / (1 - starRingEnd ℂ w * z n)
  let b₀ : DiskBlochSpace := b.compMoebius hw
  have h0 := tsum_exp_bloch_sub_zero_sq_lt_le_of_seminorm_le_one ha₀ hC_az hbd_az (hz.moebius hw)
    b₀ ((b.seminorm_compMoebius hw).trans_le hb) hr hlam
  have hnorm : ∀ n, TauCeti.pseudoHyperbolicExpr w (z n) = ‖ζ n‖ :=
    fun n ↦ (moebius_point_identities b hw (hz.2.1 n)).2.1.symm
  have hb_eq : ∀ n, b (z n) - b w = b₀ (ζ n) - b₀ 0 := fun n ↦ by
    rw [(moebius_point_identities b hw (hz.2.1 n)).2.2.1.symm, b.compMoebius_zero hw, sub_zero]
  simpa only [hnorm, hb_eq] using h0

private lemma bloch_rescale_seminorm_le_one (b : DiskBlochSpace) :
    ∃ (b₁ : DiskBlochSpace) (s : ℝ), 0 < s ∧ b₁.seminorm ≤ 1 ∧
      ∀ u w : ℂ, ∀ lam : ℝ, (lam * s ^ 2) * ‖b u - b w‖ ^ 2 = lam * ‖b₁ u - b₁ w‖ ^ 2 := by
  set S : ℝ := max b.seminorm 1
  have hS_pos : 0 < S := lt_max_of_lt_right one_pos
  have hS_inv_nn : 0 ≤ S⁻¹ := inv_nonneg.mpr hS_pos.le
  let b₁ : DiskBlochSpace := ((S⁻¹ : ℝ) : ℂ) • b
  refine ⟨b₁, S⁻¹, inv_pos.mpr hS_pos, ?_, fun u w lam ↦ ?_⟩
  · rw [DiskBlochSpace.seminorm_smul, Complex.norm_of_nonneg hS_inv_nn]
    exact inv_mul_le_one_of_le₀ (le_max_left _ _) hS_pos.le
  · have hsub : b₁ u - b₁ w = ((S⁻¹ : ℝ) : ℂ) * (b u - b w) := by simp [b₁, mul_sub]
    rw [hsub, norm_mul, Complex.norm_of_nonneg hS_inv_nn, mul_pow]; ring

/-- **Uniform radial-annulus Carleson trace bound** (`\label{thm:bloch-carleson-trace-bounds}`(i)):
for every Carleson sequence `z` in `ball (0 : ℂ) 1` and every `b : DiskBlochSpace`, there exist
`lam > 0` and `C > 0` such that the radial-annulus exponential-square series is summable with
`tsum ≤ C` uniformly for all `w ∈ ball (0 : ℂ) 1` and `r ∈ Ioo (0 : ℝ) 1`. -/
theorem IsCarlesonSeq.exists_pos_tsum_exp_bloch_sub_sq_lt_le {z : ℕ → ℂ}
    (hz : IsCarlesonSeq z) (b : DiskBlochSpace) :
    ∃ lam > (0 : ℝ), ∃ C > (0 : ℝ), ∀ w ∈ ball (0 : ℂ) 1, ∀ r ∈ Ioo (0 : ℝ) 1,
      Summable (fun n : ℕ ↦ if TauCeti.pseudoHyperbolicExpr w (z n) < r then
        Real.exp (lam * ‖b (z n) - b w‖ ^ 2 / (-Real.log (1 - r ^ 2))) *
          (1 - TauCeti.pseudoHyperbolicExpr w (z n) ^ 2) else 0) ∧
      (∑' n : ℕ, if TauCeti.pseudoHyperbolicExpr w (z n) < r then
        Real.exp (lam * ‖b (z n) - b w‖ ^ 2 / (-Real.log (1 - r ^ 2))) *
          (1 - TauCeti.pseudoHyperbolicExpr w (z n) ^ 2) else 0) ≤ C := by
  obtain ⟨M, hM⟩ := hz
  obtain ⟨lam₀, hlam₀, K, hK, hquant⟩ := exists_pos_tsum_exp_bloch_sub_sq_le_of_seminorm_le_one
  obtain ⟨b₁, s, hs, hb₁, hscale⟩ := bloch_rescale_seminorm_le_one b
  refine ⟨lam₀ * s ^ 2, by positivity, K * M + 1, by linarith [mul_nonneg hK.le hM.1],
    fun w hw r hr ↦ ?_⟩
  simp_rw [hscale _ w lam₀]
  have h1 := hquant hM b₁ hb₁ hw hr ⟨hlam₀, le_rfl⟩
  exact ⟨h1.1, h1.2.trans (by linarith)⟩

/-- `ℝ≥0∞`-valued companion to `IsCarlesonSeq.exists_pos_tsum_exp_bloch_sub_sq_lt_le`. -/
theorem IsCarlesonSeq.exists_pos_ennreal_tsum_exp_bloch_sub_sq_lt_le {z : ℕ → ℂ}
    (hz : IsCarlesonSeq z) (b : DiskBlochSpace) :
    ∃ lam > (0 : ℝ), ∃ C > (0 : ℝ), ∀ w ∈ ball (0 : ℂ) 1, ∀ r ∈ Ioo (0 : ℝ) 1,
      (∑' n : ℕ, if TauCeti.pseudoHyperbolicExpr w (z n) < r then
        ENNReal.ofReal (Real.exp (lam * ‖b (z n) - b w‖ ^ 2 / (-Real.log (1 - r ^ 2))) *
          (1 - TauCeti.pseudoHyperbolicExpr w (z n) ^ 2)) else 0) ≤ ENNReal.ofReal C := by
  obtain ⟨lam, hlam, C, hC, hbd⟩ := hz.exists_pos_tsum_exp_bloch_sub_sq_lt_le b
  refine ⟨lam, hlam, C, hC, fun w hw r hr ↦ ?_⟩
  obtain ⟨hsum, hle⟩ := hbd w hw r hr
  set f : ℕ → ℝ := fun n ↦ if TauCeti.pseudoHyperbolicExpr w (z n) < r then
    Real.exp (lam * ‖b (z n) - b w‖ ^ 2 / (-Real.log (1 - r ^ 2))) *
      (1 - TauCeti.pseudoHyperbolicExpr w (z n) ^ 2) else 0
  have hnn : ∀ n : ℕ, 0 ≤ f n := fun n ↦ by
    dsimp [f]; split_ifs
    · obtain ⟨_, hM⟩ := hz
      exact mul_nonneg (Real.exp_pos _).le (sub_nonneg.mpr <|
        sq_le_one_iff₀ (TauCeti.pseudoHyperbolicExpr_nonneg _ _) |>.mpr
          (TauCeti.pseudoHyperbolicExpr_lt_one_of_mem_ball hw (hM.2.1 n)).le)
    · exact le_rfl
  have heq : (fun n : ℕ ↦ if TauCeti.pseudoHyperbolicExpr w (z n) < r then
      ENNReal.ofReal (Real.exp (lam * ‖b (z n) - b w‖ ^ 2 / (-Real.log (1 - r ^ 2))) *
        (1 - TauCeti.pseudoHyperbolicExpr w (z n) ^ 2)) else 0) =
      fun n : ℕ ↦ ENNReal.ofReal (f n) := funext fun n ↦ by dsimp [f]; split_ifs <;> simp
  rw [heq, ← ENNReal.ofReal_tsum_of_nonneg hnn hsum]
  exact ENNReal.ofReal_le_ofReal hle

end RadialAnnulusBound

/-! ### 2. Weak-$\ell^1$ Point-Dependent Carleson Trace Bound -/

section WeakL1Bound

private lemma finite_and_ncard_le_of_tsum_le {f : ℕ → ℝ} (hf_nn : ∀ n : ℕ, 0 ≤ f n)
    (hf_sum : Summable f) {M c : ℝ} (hM : (∑' n : ℕ, f n) ≤ M) (hc : 0 < c) :
    {n : ℕ | c ≤ f n}.Finite ∧ c * ({n : ℕ | c ≤ f n}.ncard : ℝ) ≤ M := by
  have hM_nn : 0 ≤ M := (tsum_nonneg hf_nn).trans hM
  have hfin_bd : ∀ F : Finset ℕ, (∀ n ∈ F, c ≤ f n) → c * (F.card : ℝ) ≤ M := fun F hF ↦
    calc c * (F.card : ℝ)
        = ∑ _ ∈ F, c := by simp [Finset.sum_const, nsmul_eq_mul, mul_comm]
      _ ≤ ∑ n ∈ F, f n := Finset.sum_le_sum hF
      _ ≤ ∑' n : ℕ, f n := hf_sum.sum_le_tsum F fun n _ ↦ hf_nn n
      _ ≤ M := hM
  have hfin : {n : ℕ | c ≤ f n}.Finite := by
    by_contra hinf
    obtain ⟨F, hF_sub, hF_card⟩ :=
      (Set.not_finite.mp hinf).exists_subset_card_eq (⌊M / c⌋₊ + 1)
    have h1 := hfin_bd F fun n hn ↦ hF_sub hn
    have h2 : (F.card : ℝ) ≤ M / c := (le_div_iff₀' hc).mpr h1
    have h3 : (⌊M / c⌋₊ : ℝ) + 1 ≤ M / c := by exact_mod_cast hF_card ▸ h2
    linarith [Nat.lt_floor_add_one (M / c)]
  refine ⟨hfin, ?_⟩
  rw [Set.ncard_eq_toFinset_card _ hfin]
  exact hfin_bd hfin.toFinset fun n hn ↦ hfin.mem_toFinset.mp hn

private lemma neg_log_one_sub_sq_ge_dyadicGen_div_four {u : ℂ} (hu_ball : u ∈ ball (0 : ℂ) 1)
    (hu_half : 1 / 2 ≤ ‖u‖) :
    (dyadicGen u : ℝ) / 4 ≤ -Real.log (1 - ‖u‖ ^ 2) := by
  have hu1 : ‖u‖ < 1 := mem_ball_zero_iff.mp hu_ball
  have h1u2_pos : 0 < 1 - ‖u‖ ^ 2 := by nlinarith
  obtain ⟨hr1, hr2⟩ := dyadicGen_radial_spec hu_ball
  set k := dyadicGen u
  have hk_ge1 : 1 ≤ k := by
    by_contra! hk0
    have hk_eq : k = 0 := by omega
    rw [hk_eq, pow_zero] at hr1
    linarith
  by_cases hk1 : k = 1
  · rw [hk1, Nat.cast_one]
    have h1u2_le : 1 - ‖u‖ ^ 2 ≤ 3 / 4 := by nlinarith
    have hlog34 : Real.log (3 / 4 : ℝ) ≤ -1 / 4 := by
      linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3 / 4)]
    linarith [Real.log_le_log h1u2_pos h1u2_le]
  · have h1u2_le : 1 - ‖u‖ ^ 2 ≤ (2 : ℝ)⁻¹ ^ (k - 1) := by
      have h1 : 1 - ‖u‖ ^ 2 ≤ 2 * (1 - ‖u‖) := by nlinarith
      have hpow : 2 * (2 : ℝ)⁻¹ ^ k = (2 : ℝ)⁻¹ ^ (k - 1) := by
        conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ]
        ring
      linarith
    have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by
      have h := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < 2⁻¹)
      rw [Real.log_inv] at h; linarith
    have hlog_le := Real.log_le_log h1u2_pos h1u2_le
    rw [Real.log_pow, Real.log_inv] at hlog_le
    have hk_cast : (k : ℝ) ≤ 2 * ((k - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : k ≤ 2 * (k - 1))
    nlinarith

private lemma norm_blochDyadicAvg_sub_of_mem_dyadicTopHalf (b : DiskBlochSpace) {k j : ℕ}
    (hj : j < 2 ^ k) {u : ℂ} (hu_ne : u ≠ 0) (hu_top : u ∈ dyadicTopHalf 0 (1 / 2) k j) :
    ‖blochDyadicAvg b k j - b u‖ ≤ 45 * b.seminorm := by
  obtain ⟨hu_ball, harc, hr_lo, hr_hi⟩ := hu_top
  rw [zero_add, mem_circleArc_iff] at harc
  obtain ⟨φ, ⟨hφ1, hφ2⟩, hφ_eq⟩ := harc
  have hu_polar : (‖u‖ : ℂ) * Complex.exp (2 * Real.pi * Complex.I * φ) = u := by
    rw [← hφ_eq, argProj_of_ne_zero hu_ne,
      mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hu_ne))]
  have hr_lo' : (2 : ℝ)⁻¹ ^ (k + 1) ≤ 1 - ‖u‖ := by
    have : (2 : ℝ)⁻¹ ^ (k + 1) = (1 - 1 / 2 : ℝ) * (2 : ℝ)⁻¹ ^ k := by rw [pow_succ']; ring
    linarith
  have hφ_dist : |φ - (j : ℝ) / (2 : ℝ) ^ k| ≤ 2 * (2 : ℝ)⁻¹ ^ k := by
    rw [abs_of_nonneg (by linarith)]
    linarith [show (0 : ℝ) ≤ (2 : ℝ)⁻¹ ^ k by positivity]
  simpa [hu_polar] using norm_blochDyadicAvg_sub_le b hj (norm_nonneg u) hr_lo' hr_hi hφ_dist

private lemma blochDyadicAvg_gt_of_exp_superlevel {b : DiskBlochSpace} (hb : b.seminorm ≤ 1)
    (hb0 : b 0 = 0) {u : ℂ} (hu_ball : u ∈ ball (0 : ℂ) 1) (hu_ne : u ≠ 0)
    (hu_half : 1 / 2 ≤ ‖u‖) {t lam : ℝ} (hlam0 : 0 < lam) (hlam_ub : lam ≤ 1 / 32400)
    (hhi : 8 * (2 : ℝ)⁻¹ ^ dyadicGen u < t)
    (hgt : t < Real.exp (lam * ‖b u‖ ^ 2 / (-Real.log (1 - ‖u‖ ^ 2))) * (1 - ‖u‖ ^ 2)) :
    let k := dyadicGen u
    Real.sqrt (Real.log (t * (2 : ℝ) ^ k / 2) / (16 * lam * (k : ℝ))) * (k : ℝ) <
      ‖blochDyadicAvg b k (dyadicIdx 0 u) - b 0‖ := by
  set k := dyadicGen u; set j := dyadicIdx 0 u
  have hj_lt : j < 2 ^ k := dyadicIdx_lt_two_pow 0 u
  have hmem_top : u ∈ dyadicTopHalf 0 (1 / 2) k j := mem_dyadicTopHalf_dyadicGen_dyadicIdx 0 hu_ball
  have hk_ge1_nat : 1 ≤ k := by
    by_contra! hk0
    have hr1 := (dyadicGen_radial_spec hu_ball).1
    rw [show u.dyadicGen = 0 by omega, pow_zero] at hr1; linarith
  have hk_ge1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk_ge1_nat
  have hk_pos : (0 : ℝ) < (k : ℝ) := by linarith
  have hu_lt : ‖u‖ < 1 := mem_ball_zero_iff.mp hu_ball
  have h1u2_pos : 0 < 1 - ‖u‖ ^ 2 := by nlinarith
  have ht_pos : 0 < t := lt_of_le_of_lt (by positivity) hhi
  have h1u2_ub : 1 - ‖u‖ ^ 2 ≤ 2 * (2 : ℝ)⁻¹ ^ k := by
    linarith [show 1 - ‖u‖ ^ 2 ≤ 2 * (1 - ‖u‖) by nlinarith, hmem_top.2.2.2]
  have htk_gt4 : 4 < t * (2 : ℝ) ^ k / 2 := by
    have hmul := mul_lt_mul_of_pos_right hhi (by positivity : (0 : ℝ) < (2 : ℝ) ^ k)
    rw [mul_assoc, show (2 : ℝ)⁻¹ ^ k * (2 : ℝ) ^ k = 1 by rw [← mul_pow]; norm_num,
      mul_one] at hmul
    linarith
  have hlog_gt1 : 1 < Real.log (t * (2 : ℝ) ^ k / 2) := by
    have h := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < 2⁻¹)
    rw [Real.log_inv] at h
    have h4 : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.log_pow]; ring
    exact lt_of_le_of_lt (by linarith) (Real.log_lt_log (by positivity) htk_gt4)
  have hquot : t * (2 : ℝ) ^ k / 2 ≤ t / (1 - ‖u‖ ^ 2) := by
    rw [le_div_iff₀ h1u2_pos]
    have h1 : (1 - ‖u‖ ^ 2) * (2 : ℝ) ^ k ≤ 2 :=
      (mul_le_mul_of_nonneg_right h1u2_ub (by positivity)).trans_eq
        (by rw [mul_assoc, ← mul_pow]; norm_num)
    nlinarith
  have hL_pos : 0 < -Real.log (1 - ‖u‖ ^ 2) := neg_pos.mpr (Real.log_neg h1u2_pos (by nlinarith))
  have hL_ge := neg_log_one_sub_sq_ge_dyadicGen_div_four hu_ball hu_half
  have hexp_gt : Real.log (t * (2 : ℝ) ^ k / 2) < lam * ‖b u‖ ^ 2 / (-Real.log (1 - ‖u‖ ^ 2)) :=
    (Real.log_le_log (by positivity) hquot).trans_lt
      ((Real.log_lt_log (by positivity) ((div_lt_iff₀ h1u2_pos).mpr hgt)).trans_eq (Real.log_exp _))
  have hmul_L : ((k : ℝ) / 4) * Real.log (t * (2 : ℝ) ^ k / 2) < lam * ‖b u‖ ^ 2 :=
    (mul_le_mul_of_nonneg_right hL_ge (by linarith)).trans_lt
      (mul_comm (-Real.log (1 - ‖u‖ ^ 2)) _ ▸ (lt_div_iff₀ hL_pos).mp hexp_gt)
  have h45 : ‖blochDyadicAvg b k j - b u‖ ≤ 45 :=
    (norm_blochDyadicAvg_sub_of_mem_dyadicTopHalf b hj_lt hu_ne hmem_top).trans (by linarith)
  have htri : ‖b u‖ ≤ ‖blochDyadicAvg b k j - b 0‖ + 45 := by
    have ht_add := norm_add_le (blochDyadicAvg b k j) (b u - blochDyadicAvg b k j)
    rw [add_sub_cancel, norm_sub_rev (b u)] at ht_add; simpa [hb0] using ht_add.trans (by linarith)
  have hsq_avg : ‖b u‖ ^ 2 ≤ 2 * ‖blochDyadicAvg b k j - b 0‖ ^ 2 + 4050 := by
    nlinarith [sq_nonneg (‖blochDyadicAvg b k j - b 0‖ - 45), norm_nonneg (b u),
      norm_nonneg (blochDyadicAvg b k j - b 0)]
  have h4050 : 4050 * lam ≤ ((k : ℝ) / 8) * Real.log (t * (2 : ℝ) ^ k / 2) :=
    (show 4050 * lam ≤ 1 / 8 by linarith).trans (by nlinarith)
  have havg_sq : ((k : ℝ) / (16 * lam)) * Real.log (t * (2 : ℝ) ^ k / 2) <
      ‖blochDyadicAvg b k j - b 0‖ ^ 2 := by
    rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]; nlinarith
  have hε_sq : (Real.sqrt (Real.log (t * (2 : ℝ) ^ k / 2) / (16 * lam * (k : ℝ))) * (k : ℝ)) ^ 2 =
      ((k : ℝ) / (16 * lam)) * Real.log (t * (2 : ℝ) ^ k / 2) := by
    rw [mul_pow, Real.sq_sqrt (by positivity)]; field_simp [hlam0.ne', hk_pos.ne']
  exact lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) (hε_sq ▸ havg_sq)

private lemma sq_lt_one_sub_norm_sq_of_exp_superlevel {b : DiskBlochSpace} (hb : b.seminorm ≤ 1)
    (hb0 : b 0 = 0) {u : ℂ} (hu_ball : u ∈ ball (0 : ℂ) 1) (hu_half : 1 / 2 ≤ ‖u‖)
    {t lam : ℝ} (ht : 0 < t) (hlam_ub : lam ≤ 1 / 18)
    (hgt : t < Real.exp (lam * ‖b u‖ ^ 2 / (-Real.log (1 - ‖u‖ ^ 2))) * (1 - ‖u‖ ^ 2)) :
    t ^ 2 < 1 - ‖u‖ ^ 2 := by
  have hu_lt : ‖u‖ < 1 := mem_ball_zero_iff.mp hu_ball
  have h1u2_pos : 0 < 1 - ‖u‖ ^ 2 := by nlinarith
  set L : ℝ := -Real.log (1 - ‖u‖ ^ 2)
  have hL_pos : 0 < L := neg_pos.mpr (Real.log_neg h1u2_pos (by nlinarith))
  have hbu := b.norm_sub_zero_le_neg_log_mul_seminorm hu_ball hu_half
  rw [hb0, sub_zero] at hbu
  have hbu3 : ‖b u‖ ≤ 3 * L :=
    hbu.trans ((mul_le_mul_of_nonneg_left hb (by positivity)).trans_eq (mul_one _))
  have hexp_half : lam * ‖b u‖ ^ 2 / L ≤ (1 / 2 : ℝ) * L := by
    rw [div_le_iff₀ hL_pos]; nlinarith [norm_nonneg (b u)]
  have h1u2_exp : 1 - ‖u‖ ^ 2 = Real.exp (-L) := by dsimp [L]; rw [neg_neg, Real.exp_log h1u2_pos]
  have ht_lt : t < Real.exp (-(1 / 2 : ℝ) * L) :=
    hgt.trans_le ((mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hexp_half)
      h1u2_pos.le).trans_eq (by rw [h1u2_exp, ← Real.exp_add]; congr 1; ring))
  exact (sq_lt_sq₀ ht.le (Real.exp_pos _).le |>.mpr ht_lt).trans_eq
    ((show (Real.exp (-(1 / 2 : ℝ) * L)) ^ 2 = Real.exp (-L) by
      rw [sq, ← Real.exp_add]; congr 1; ring).trans h1u2_exp.symm)

private lemma sum_two_pow_filter_le (K_max : ℕ) {t : ℝ} (ht : 0 < t) :
    (∑ k ∈ (Finset.Ico 1 K_max).filter (fun k ↦ t ≤ 8 * (2 : ℝ)⁻¹ ^ k), (2 : ℝ) ^ k) ≤
      16 / t := by
  set S_lo := (Finset.Ico 1 K_max).filter fun k ↦ t ≤ 8 * (2 : ℝ)⁻¹ ^ k
  rcases S_lo.eq_empty_or_nonempty with hem | hne
  · rw [hem, Finset.sum_empty]; positivity
  · let k₁ := S_lo.max' hne
    have hk₁_bd : (2 : ℝ) ^ k₁ ≤ 8 / t := by
      have h1 := (Finset.mem_filter.mp (S_lo.max'_mem hne)).2
      rw [le_div_iff₀ ht]
      have hinv : (2 : ℝ)⁻¹ ^ k₁ * (2 : ℝ) ^ k₁ = 1 := by rw [← mul_pow]; norm_num
      have hmul := mul_le_mul_of_nonneg_right h1 (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ k₁)
      rwa [mul_assoc, hinv, mul_one, mul_comm] at hmul
    have hsub_r : S_lo ⊆ Finset.range (k₁ + 1) := fun k hk ↦
      Finset.mem_range.mpr (Nat.lt_succ_of_le (S_lo.le_max' k hk))
    have hgeom : (∑ k ∈ Finset.range (k₁ + 1), (2 : ℝ) ^ k) = (2 : ℝ) ^ (k₁ + 1) - 1 := by
      rw [geom_sum_eq (by norm_num : (2 : ℝ) ≠ 1)]; ring
    calc (∑ k ∈ S_lo, (2 : ℝ) ^ k)
        ≤ ∑ k ∈ Finset.range (k₁ + 1), (2 : ℝ) ^ k :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub_r fun _ _ _ ↦ by positivity
      _ = 2 * (2 : ℝ) ^ k₁ - 1 := by rw [hgeom, pow_succ']
      _ ≤ 2 * (8 / t) := by linarith
      _ = 16 / t := by ring

private lemma sum_inv_two_pow_filter_le (K_max : ℕ) {t : ℝ} (ht : 0 < t) :
    (∑ k ∈ (Finset.Ico 1 K_max).filter (fun k ↦ 8 * (2 : ℝ)⁻¹ ^ k < t), (2 : ℝ)⁻¹ ^ k) ≤
      t / 4 := by
  set S_hi := (Finset.Ico 1 K_max).filter fun k ↦ 8 * (2 : ℝ)⁻¹ ^ k < t
  rcases S_hi.eq_empty_or_nonempty with hem | hne
  · rw [hem, Finset.sum_empty]; positivity
  · let k₂ := S_hi.min' hne
    have hk₂_bd : (2 : ℝ)⁻¹ ^ k₂ ≤ t / 8 :=
      by linarith [(Finset.mem_filter.mp (S_hi.min'_mem hne)).2]
    have hsub_sh : S_hi ⊆ (Finset.range K_max).image (fun m ↦ k₂ + m) := fun k hk ↦ by
      refine Finset.mem_image.mpr ⟨k - k₂, Finset.mem_range.mpr ?_,
        Nat.add_sub_of_le (S_hi.min'_le k hk)⟩
      have hk_lt := (Finset.mem_Ico.mp (Finset.mem_filter.mp hk).1).2
      omega
    have hinj : Function.Injective (fun m : ℕ ↦ k₂ + m) := fun _ _ h ↦ by dsimp at h; omega
    have hgeom_half : (∑ m ∈ Finset.range K_max, (2 : ℝ)⁻¹ ^ m) ≤ 2 :=
      ((summable_geometric_of_lt_one (by norm_num) (by norm_num)).sum_le_tsum (Finset.range K_max)
        fun _ _ ↦ by positivity).trans_eq (by simpa [one_div] using tsum_geometric_two)
    calc (∑ k ∈ S_hi, (2 : ℝ)⁻¹ ^ k)
        ≤ ∑ k ∈ (Finset.range K_max).image (fun m ↦ k₂ + m), (2 : ℝ)⁻¹ ^ k :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub_sh fun _ _ _ ↦ by positivity
      _ = (2 : ℝ)⁻¹ ^ k₂ * ∑ m ∈ Finset.range K_max, (2 : ℝ)⁻¹ ^ m := by
          rw [Finset.sum_image fun _ _ _ _ h ↦ hinj h]
          simp_rw [pow_add]; rw [← Finset.mul_sum]
      _ ≤ (t / 8) * 2 := mul_le_mul hk₂_bd hgeom_half (by positivity) (by positivity)
      _ = t / 4 := by ring

private lemma ncard_outer_lt_t_le {C_az γ : ℝ} (hC_az : 0 < C_az)
    (hcard_az : ∀ (b : DiskBlochSpace), b.seminorm ≤ 1 →
      ∀ (n₀ k₀ : ℕ), k₀ < 2 ^ n₀ → ∀ (k : ℕ) {ε : ℝ}, 0 ≤ ε →
        (((Finset.range (2 ^ k)).filter fun j ↦
          ε * (k : ℝ) <
            ‖blochDyadicAvg b (n₀ + k) (2 ^ k * k₀ + j) - blochDyadicAvg b n₀ k₀‖).card : ℝ) ≤
          C_az * (2 : ℝ) ^ k * Real.exp (-γ * ε ^ 2 * (k : ℝ)))
    {M : ℝ} {ζ : ℕ → ℂ} (hζ : IsCarlesonSeqWith M ζ) (b : DiskBlochSpace) (hb : b.seminorm ≤ 1)
    (hb0 : b 0 = 0) {t lam : ℝ} (ht : 0 < t) (hlam0 : 0 < lam)
    (hlam_32400 : lam ≤ 1 / 32400) (hlam_γ : lam ≤ γ / 32) :
    let A₃ : Set ℕ := {n : ℕ | ζ n ≠ 0 ∧ 1 / 2 ≤ ‖ζ n‖ ∧ 1 - ‖ζ n‖ ^ 2 < t ∧
      t < Real.exp (lam * ‖b (ζ n)‖ ^ 2 / (-Real.log (1 - ‖ζ n‖ ^ 2))) * (1 - ‖ζ n‖ ^ 2)}
    A₃.Finite ∧ t * (A₃.ncard : ℝ) ≤ (1152 + 72 * C_az) * M := by
  classical
  intro A₃
  have hM_nn : 0 ≤ M := hζ.1
  have hA₃_rad : ∀ n ∈ A₃, t ^ 2 < 1 - ‖ζ n‖ ^ 2 := fun n ⟨_, hhalf, _, hgt⟩ ↦
    sq_lt_one_sub_norm_sq_of_exp_superlevel hb hb0 (hζ.2.1 n) hhalf ht (by linarith) hgt
  by_cases ht1 : 1 ≤ t
  · have hempty : A₃ = ∅ := by
      rw [Set.eq_empty_iff_forall_notMem]; intro n hn
      nlinarith [hA₃_rad n hn, sq_nonneg ‖ζ n‖, sq_nonneg (t - 1)]
    rw [hempty, Set.ncard_empty, Nat.cast_zero, mul_zero]; exact ⟨Set.finite_empty, by positivity⟩
  · push Not at ht1
    obtain ⟨K_max, hK_max⟩ := exists_pow_lt_of_lt_one (by positivity : 0 < t ^ 2 / 2)
      (by norm_num : (2 : ℝ)⁻¹ < 1)
    have hgen_mem : ∀ n ∈ A₃, dyadicGen (ζ n) ∈ Finset.Ico 1 K_max := fun n hn ↦ by
      have hrad_n := hA₃_rad n hn
      obtain ⟨_, hhalf, _, _⟩ := hn
      obtain ⟨hr1, _⟩ := dyadicGen_radial_spec (hζ.2.1 n)
      refine Finset.mem_Ico.mpr ⟨?_, ?_⟩
      · by_contra! hk0
        have hk_eq : dyadicGen (ζ n) = 0 := by omega
        rw [hk_eq, pow_zero] at hr1; linarith
      · by_contra! hk_ge
        have hpow := pow_le_pow_of_le_one (by positivity) (by norm_num : (2 : ℝ)⁻¹ ≤ 1) hk_ge
        have h1u2 : 1 - ‖ζ n‖ ^ 2 ≤ 2 * (1 - ‖ζ n‖) := by
          nlinarith [mem_ball_zero_iff.mp (hζ.2.1 n)]
        linarith
    let topFin : ℕ → ℕ → Finset ℕ := fun k j ↦
      (hζ.finite_mem_carlesonTopHalf ((j : ℝ) / (2 : ℝ) ^ k)
        (by positivity : (0 : ℝ) < (2 : ℝ)⁻¹ ^ k)
        (pow_le_one₀ (by positivity) (by norm_num))).toFinset
    have htop_card : ∀ k j : ℕ, ((topFin k j).card : ℝ) ≤ 72 * M := fun k j ↦ by
      have hfin_kj := hζ.finite_mem_carlesonTopHalf ((j : ℝ) / (2 : ℝ) ^ k)
        (by positivity : (0 : ℝ) < (2 : ℝ)⁻¹ ^ k) (pow_le_one₀ (by positivity) (by norm_num))
      have hle := hζ.card_mem_carlesonTopHalf_le ((j : ℝ) / (2 : ℝ) ^ k)
        (by positivity : (0 : ℝ) < (2 : ℝ)⁻¹ ^ k) (pow_le_one₀ (by positivity) (by norm_num))
      rw [Nat.card_coe_set_eq, Set.ncard_eq_toFinset_card _ hfin_kj] at hle
      exact (Nat.cast_le.mpr hle).trans (Nat.floor_le (by positivity))
    let S_lo : Finset ℕ := (Finset.Ico 1 K_max).filter fun k ↦ t ≤ 8 * (2 : ℝ)⁻¹ ^ k
    let S_hi : Finset ℕ := (Finset.Ico 1 K_max).filter fun k ↦ 8 * (2 : ℝ)⁻¹ ^ k < t
    let εFun : ℕ → ℝ := fun k ↦ Real.sqrt (Real.log (t * (2 : ℝ) ^ k / 2) / (16 * lam * (k : ℝ)))
    let Bad : ℕ → Finset ℕ := fun k ↦
      (Finset.range (2 ^ k)).filter fun j ↦ εFun k * (k : ℝ) < ‖blochDyadicAvg b k j - b 0‖
    let F_cover : Finset ℕ :=
      (S_lo.biUnion fun k ↦ (Finset.range (2 ^ k)).biUnion (topFin k)) ∪
        (S_hi.biUnion fun k ↦ (Bad k).biUnion (topFin k))
    have hA₃_sub_cover : A₃ ⊆ ↑F_cover := fun n hn ↦ by
      have hk_ico := hgen_mem n hn
      set k := dyadicGen (ζ n); set j := dyadicIdx 0 (ζ n)
      have hj_lt : j < 2 ^ k := dyadicIdx_lt_two_pow 0 (ζ n)
      have hn_topFin : n ∈ topFin k j := by
        simp only [topFin, Set.Finite.mem_toFinset]
        simpa [dyadicTopHalf_def, zero_add] using mem_dyadicTopHalf_dyadicGen_dyadicIdx 0 (hζ.2.1 n)
      rw [Finset.mem_coe, Finset.mem_union]
      rcases le_or_gt t (8 * (2 : ℝ)⁻¹ ^ k) with hlo | hhi
      · exact Or.inl (Finset.mem_biUnion.mpr ⟨k, Finset.mem_filter.mpr ⟨hk_ico, hlo⟩,
          Finset.mem_biUnion.mpr ⟨j, Finset.mem_range.mpr hj_lt, hn_topFin⟩⟩)
      · obtain ⟨hne, hhalf, _, hgt⟩ := hn
        exact Or.inr (Finset.mem_biUnion.mpr ⟨k, Finset.mem_filter.mpr ⟨hk_ico, hhi⟩,
          Finset.mem_biUnion.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hj_lt,
            blochDyadicAvg_gt_of_exp_superlevel hb hb0 (hζ.2.1 n) hne hhalf hlam0 hlam_32400 hhi
              hgt⟩, hn_topFin⟩⟩)
    refine ⟨F_cover.finite_toSet.subset hA₃_sub_cover, ?_⟩
    have hhi_card : ∀ k ∈ S_hi, ((Bad k).card : ℝ) ≤ (4 * C_az / t ^ 2) * (2 : ℝ)⁻¹ ^ k := by
      intro k hk
      have hk_ge1 : (1 : ℝ) ≤ (k : ℝ) :=
        by exact_mod_cast (Finset.mem_Ico.mp (Finset.mem_filter.mp hk).1).1
      have hk_pos : (0 : ℝ) < (k : ℝ) := by linarith
      have hhi := (Finset.mem_filter.mp hk).2
      have htk_gt4 : 4 < t * (2 : ℝ) ^ k / 2 := by
        have hinv : (2 : ℝ)⁻¹ ^ k * (2 : ℝ) ^ k = 1 := by rw [← mul_pow]; norm_num
        have hmul := mul_lt_mul_of_pos_right hhi (by positivity : (0 : ℝ) < (2 : ℝ) ^ k)
        rw [mul_assoc, hinv, mul_one] at hmul; linarith
      have hlog_pos : 0 < Real.log (t * (2 : ℝ) ^ k / 2) := Real.log_pos (by linarith)
      have haz := hcard_az b hb 0 0 (by norm_num) k (ε := εFun k) (Real.sqrt_nonneg _)
      simp only [zero_add, mul_zero, blochDyadicAvg_zero] at haz
      have hexp_le : -γ * (εFun k) ^ 2 * (k : ℝ) ≤ -2 * Real.log (t * (2 : ℝ) ^ k / 2) := by
        dsimp [εFun]; rw [Real.sq_sqrt (by positivity)]
        have heq : -γ * (Real.log (t * (2 : ℝ) ^ k / 2) / (16 * lam * (k : ℝ))) * (k : ℝ) =
            -(γ / (16 * lam)) * Real.log (t * (2 : ℝ) ^ k / 2) := by
          field_simp [hlam0.ne', hk_pos.ne']
        rw [heq]
        have hratio : 2 ≤ γ / (16 * lam) := (le_div_iff₀ (by positivity)).mpr (by linarith)
        nlinarith
      have hexp_val : Real.exp (-2 * Real.log (t * (2 : ℝ) ^ k / 2)) =
          4 / (t ^ 2 * ((2 : ℝ) ^ k) ^ 2) := by
        rw [show -2 * Real.log (t * (2 : ℝ) ^ k / 2) =
            Real.log (((t * (2 : ℝ) ^ k / 2)⁻¹) ^ (2 : ℕ)) by
          rw [Real.log_pow, Real.log_inv]; ring,
          Real.exp_log (by positivity), inv_pow, div_pow, inv_div]; ring
      calc ((Bad k).card : ℝ)
          ≤ C_az * (2 : ℝ) ^ k * Real.exp (-γ * (εFun k) ^ 2 * (k : ℝ)) := haz
        _ ≤ C_az * (2 : ℝ) ^ k * Real.exp (-2 * Real.log (t * (2 : ℝ) ^ k / 2)) :=
            mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp_le) (by positivity)
        _ = C_az * (2 : ℝ) ^ k * (4 / (t ^ 2 * ((2 : ℝ) ^ k) ^ 2)) := by rw [hexp_val]
        _ = (4 * C_az / t ^ 2) * (2 : ℝ)⁻¹ ^ k := by rw [inv_pow]; field_simp [ht.ne']
    have h1 : F_cover.card ≤
        (∑ k ∈ S_lo, ∑ j ∈ Finset.range (2 ^ k), (topFin k j).card) +
          (∑ k ∈ S_hi, ∑ j ∈ Bad k, (topFin k j).card) :=
      (Finset.card_union_le _ _).trans (Nat.add_le_add
        (Finset.card_biUnion_le.trans (Finset.sum_le_sum fun _ _ ↦ Finset.card_biUnion_le))
        (Finset.card_biUnion_le.trans (Finset.sum_le_sum fun _ _ ↦ Finset.card_biUnion_le)))
    have h1r : (F_cover.card : ℝ) ≤
        (∑ k ∈ S_lo, ∑ j ∈ Finset.range (2 ^ k), ((topFin k j).card : ℝ)) +
          (∑ k ∈ S_hi, ∑ j ∈ Bad k, ((topFin k j).card : ℝ)) := by exact_mod_cast h1
    have hlo_part : (∑ k ∈ S_lo, ∑ j ∈ Finset.range (2 ^ k), ((topFin k j).card : ℝ)) ≤
        1152 * M / t := by
      calc (∑ k ∈ S_lo, ∑ j ∈ Finset.range (2 ^ k), ((topFin k j).card : ℝ))
          ≤ ∑ k ∈ S_lo, (2 : ℝ) ^ k * (72 * M) := Finset.sum_le_sum fun k _ ↦
            (Finset.sum_le_sum fun j _ ↦ htop_card k j).trans_eq
              (by simp [Finset.sum_const, nsmul_eq_mul])
        _ = (72 * M) * ∑ k ∈ S_lo, (2 : ℝ) ^ k := by rw [← Finset.sum_mul, mul_comm]
        _ ≤ (72 * M) * (16 / t) :=
            mul_le_mul_of_nonneg_left (sum_two_pow_filter_le K_max ht) (by positivity)
        _ = 1152 * M / t := by ring
    have hhi_part : (∑ k ∈ S_hi, ∑ j ∈ Bad k, ((topFin k j).card : ℝ)) ≤
        72 * C_az * M / t := by
      calc (∑ k ∈ S_hi, ∑ j ∈ Bad k, ((topFin k j).card : ℝ))
          ≤ ∑ k ∈ S_hi, ((Bad k).card : ℝ) * (72 * M) := Finset.sum_le_sum fun k _ ↦
            (Finset.sum_le_sum fun j _ ↦ htop_card k j).trans_eq
              (by simp [Finset.sum_const, nsmul_eq_mul])
        _ ≤ ∑ k ∈ S_hi, ((4 * C_az / t ^ 2) * (2 : ℝ)⁻¹ ^ k) * (72 * M) :=
            Finset.sum_le_sum fun k hk ↦ mul_le_mul_of_nonneg_right (hhi_card k hk) (by positivity)
        _ = (288 * C_az * M / t ^ 2) * ∑ k ∈ S_hi, (2 : ℝ)⁻¹ ^ k := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ by ring
        _ ≤ (288 * C_az * M / t ^ 2) * (t / 4) :=
            mul_le_mul_of_nonneg_left (sum_inv_two_pow_filter_le K_max ht) (by positivity)
        _ = 72 * C_az * M / t := by field_simp [ht.ne']; ring
    have hcover_card : (F_cover.card : ℝ) ≤ (1152 + 72 * C_az) * M / t := by
      linarith [show 1152 * M / t + 72 * C_az * M / t = (1152 + 72 * C_az) * M / t by ring]
    have hnc_le : (A₃.ncard : ℝ) ≤ (F_cover.card : ℝ) := by
      have hle := Set.ncard_le_ncard hA₃_sub_cover F_cover.finite_toSet
      rw [Set.ncard_coe_finset] at hle; exact_mod_cast hle
    exact (le_div_iff₀' ht).mp (hnc_le.trans hcover_card)

private lemma ncard_exp_bloch_sub_zero_sq_gt_le_of_seminorm_le_one {C_az γ : ℝ}
    (hC_az : 0 < C_az)
    (hcard_az : ∀ (b : DiskBlochSpace), b.seminorm ≤ 1 →
      ∀ (n₀ k₀ : ℕ), k₀ < 2 ^ n₀ → ∀ (k : ℕ) {ε : ℝ}, 0 ≤ ε →
        (((Finset.range (2 ^ k)).filter fun j ↦
          ε * (k : ℝ) <
            ‖blochDyadicAvg b (n₀ + k) (2 ^ k * k₀ + j) - blochDyadicAvg b n₀ k₀‖).card : ℝ) ≤
          C_az * (2 : ℝ) ^ k * Real.exp (-γ * ε ^ 2 * (k : ℝ)))
    {M : ℝ} {ζ : ℕ → ℂ} (hζ : IsCarlesonSeqWith M ζ) (b : DiskBlochSpace) (hb : b.seminorm ≤ 1)
    (hb0 : b 0 = 0) {t lam : ℝ} (ht : 0 < t)
    (hlam : lam ∈ Ioc 0 (min (γ / 32) (1 / 32400))) :
    let E : Set ℕ := {n : ℕ | ζ n ≠ 0 ∧
      t < Real.exp (lam * ‖b (ζ n)‖ ^ 2 / (-Real.log (1 - ‖ζ n‖ ^ 2))) * (1 - ‖ζ n‖ ^ 2)}
    E.Finite ∧ t * (E.ncard : ℝ) ≤ (Real.exp 4 * (4 / 3) + 1 + 1152 + 72 * C_az) * M := by
  intro E
  obtain ⟨hlam0, hlam_ub⟩ := hlam
  have hlam_32400 : lam ≤ 1 / 32400 := hlam_ub.trans (min_le_right _ _)
  have hlam_γ : lam ≤ γ / 32 := hlam_ub.trans (min_le_left _ _)
  have hM_nn : 0 ≤ M := hζ.1
  obtain ⟨hsum_base, htsum_base⟩ := hζ.summable_one_sub_norm_sq
  have hbase_nn : ∀ n : ℕ, 0 ≤ 1 - ‖ζ n‖ ^ 2 := fun n ↦
    sub_nonneg.mpr <| sq_le_one_iff₀ (norm_nonneg _) |>.mpr (mem_ball_zero_iff.mp (hζ.2.1 n)).le
  let A₁ : Set ℕ := {n ∈ E | ‖ζ n‖ < 1 / 2}
  let A₂ : Set ℕ := {n ∈ E | 1 / 2 ≤ ‖ζ n‖ ∧ t ≤ 1 - ‖ζ n‖ ^ 2}
  let A₃ : Set ℕ := {n : ℕ | ζ n ≠ 0 ∧ 1 / 2 ≤ ‖ζ n‖ ∧ 1 - ‖ζ n‖ ^ 2 < t ∧
    t < Real.exp (lam * ‖b (ζ n)‖ ^ 2 / (-Real.log (1 - ‖ζ n‖ ^ 2))) * (1 - ‖ζ n‖ ^ 2)}
  have hE_sub : E ⊆ (A₁ ∪ A₂) ∪ A₃ := fun n hn ↦ by
    rcases lt_or_ge ‖ζ n‖ (1 / 2) with h1 | h1
    · exact Or.inl (Or.inl ⟨hn, h1⟩)
    · rcases le_or_gt t (1 - ‖ζ n‖ ^ 2) with h2 | h2
      · exact Or.inl (Or.inr ⟨hn, h1, h2⟩)
      · exact Or.inr ⟨hn.1, h1, h2, hn.2⟩
  have hA₁ : A₁.Finite ∧ t * (A₁.ncard : ℝ) ≤ Real.exp 4 * (4 / 3) * M := by
    have hsub34 : A₁ ⊆ {n : ℕ | (3 / 4 : ℝ) ≤ 1 - ‖ζ n‖ ^ 2} := fun n ⟨_, hlt⟩ ↦ by
      change (3 / 4 : ℝ) ≤ 1 - ‖ζ n‖ ^ 2; nlinarith [norm_nonneg (ζ n)]
    obtain ⟨hfin34, hbd34⟩ :=
      finite_and_ncard_le_of_tsum_le hbase_nn hsum_base htsum_base (by norm_num : (0 : ℝ) < 3 / 4)
    refine ⟨hfin34.subset hsub34, ?_⟩
    by_cases ht_big : Real.exp 4 ≤ t
    · have hempty : A₁ = ∅ := by
        rw [Set.eq_empty_iff_forall_notMem]; intro n ⟨⟨hne, hgt⟩, hlt⟩
        have hpos : 0 < ‖ζ n‖ := norm_pos_iff.mpr hne
        have h1u2_pos : 0 < 1 - ‖ζ n‖ ^ 2 := by nlinarith
        have hL_ge : ‖ζ n‖ ^ 2 ≤ -Real.log (1 - ‖ζ n‖ ^ 2) := by
          linarith [Real.log_le_sub_one_of_pos h1u2_pos]
        have hL_pos : 0 < -Real.log (1 - ‖ζ n‖ ^ 2) := lt_of_lt_of_le (sq_pos_of_pos hpos) hL_ge
        have hbu := norm_bloch_sub_zero_le_two_mul_norm hb hlt.le
        rw [hb0, sub_zero] at hbu
        have hexp_le : lam * ‖b (ζ n)‖ ^ 2 / (-Real.log (1 - ‖ζ n‖ ^ 2)) ≤ 4 := by
          rw [div_le_iff₀ hL_pos]; nlinarith [norm_nonneg (b (ζ n)), sq_nonneg ‖ζ n‖]
        have hprod_le : Real.exp (lam * ‖b (ζ n)‖ ^ 2 / (-Real.log (1 - ‖ζ n‖ ^ 2))) *
            (1 - ‖ζ n‖ ^ 2) ≤ Real.exp 4 :=
          (mul_le_mul (Real.exp_le_exp.mpr hexp_le) (by nlinarith) (hbase_nn n)
            (Real.exp_pos _).le).trans_eq (mul_one _)
        linarith
      rw [hempty, Set.ncard_empty, Nat.cast_zero, mul_zero]; positivity
    · push Not at ht_big
      have hle : (A₁.ncard : ℝ) ≤ ({n : ℕ | (3 / 4 : ℝ) ≤ 1 - ‖ζ n‖ ^ 2}.ncard : ℝ) := by
        exact_mod_cast Set.ncard_le_ncard hsub34 hfin34
      exact (mul_le_mul ht_big.le (by linarith : (A₁.ncard : ℝ) ≤ (4 / 3 : ℝ) * M)
        (Nat.cast_nonneg _) (Real.exp_pos _).le).trans_eq (by ring)
  have hA₂ : A₂.Finite ∧ t * (A₂.ncard : ℝ) ≤ M := by
    have hsub_t : A₂ ⊆ {n : ℕ | t ≤ 1 - ‖ζ n‖ ^ 2} := fun n ⟨_, _, hle⟩ ↦ hle
    obtain ⟨hfint, hbdt⟩ := finite_and_ncard_le_of_tsum_le hbase_nn hsum_base htsum_base ht
    refine ⟨hfint.subset hsub_t, (mul_le_mul_of_nonneg_left ?_ ht.le).trans hbdt⟩
    exact_mod_cast Set.ncard_le_ncard hsub_t hfint
  have hA₃ := ncard_outer_lt_t_le hC_az hcard_az hζ b hb hb0 ht hlam0 hlam_32400 hlam_γ
  refine ⟨((hA₁.1.union hA₂.1).union hA₃.1).subset hE_sub, ?_⟩
  have hnc_tot : (E.ncard : ℝ) ≤ (A₁.ncard : ℝ) + (A₂.ncard : ℝ) + (A₃.ncard : ℝ) := by
    exact_mod_cast (Set.ncard_le_ncard hE_sub ((hA₁.1.union hA₂.1).union hA₃.1)).trans
      ((Set.ncard_union_le _ _).trans (Nat.add_le_add_right (Set.ncard_union_le _ _) _))
  exact (show t * (E.ncard : ℝ) ≤ t * (A₁.ncard : ℝ) + t * (A₂.ncard : ℝ) + t * (A₃.ncard : ℝ) by
      nlinarith [ht.le]).trans
    ((add_le_add (add_le_add hA₁.2 hA₂.2) hA₃.2).trans_eq (by ring))

/-- Quantitative seminorm-normalized weak-$\ell^1$ Carleson trace inequality: there exist universal
constants `lam₀ > 0` and `K > 0` such that for every `IsCarlesonSeqWith M z` and every
`b : DiskBlochSpace` with `b.seminorm ≤ 1`, the point-dependent superlevel set is finite with
`t * ncard ≤ K * M` uniformly over all `w ∈ ball (0 : ℂ) 1`, `t > 0`, and `lam ∈ Ioc 0 lam₀`. -/
theorem exists_pos_ncard_exp_bloch_sub_sq_gt_le_of_seminorm_le_one :
    ∃ lam₀ > (0 : ℝ), ∃ K > (0 : ℝ),
      ∀ {M : ℝ} {z : ℕ → ℂ}, IsCarlesonSeqWith M z → ∀ (b : DiskBlochSpace), b.seminorm ≤ 1 →
        ∀ {w : ℂ}, w ∈ ball (0 : ℂ) 1 → ∀ {t : ℝ}, 0 < t → ∀ {lam : ℝ}, lam ∈ Ioc 0 lam₀ →
          {n : ℕ | z n ≠ w ∧ t < Real.exp (lam * ‖b (z n) - b w‖ ^ 2 /
              (-Real.log (1 - TauCeti.pseudoHyperbolicExpr w (z n) ^ 2))) *
            (1 - TauCeti.pseudoHyperbolicExpr w (z n) ^ 2)}.Finite ∧
          t * ({n : ℕ | z n ≠ w ∧ t < Real.exp (lam * ‖b (z n) - b w‖ ^ 2 /
              (-Real.log (1 - TauCeti.pseudoHyperbolicExpr w (z n) ^ 2))) *
            (1 - TauCeti.pseudoHyperbolicExpr w (z n) ^ 2)}.ncard : ℝ) ≤ K * M := by
  obtain ⟨C_az, hC_az, γ, hγ, hcard_az⟩ := card_blochDyadicAvg_sub_ge_le
  refine ⟨min (γ / 32) (1 / 32400), lt_min (by linarith [hγ.1]) (by norm_num),
    Real.exp 4 * (4 / 3) + 1 + 1152 + 72 * C_az, by positivity,
    fun {M z} hz b hb {w} hw {t} ht {lam} hlam ↦ ?_⟩
  let ζ : ℕ → ℂ := fun n ↦ (z n - w) / (1 - starRingEnd ℂ w * z n)
  let b₀ : DiskBlochSpace := b.compMoebius hw
  have h0 := ncard_exp_bloch_sub_zero_sq_gt_le_of_seminorm_le_one hC_az hcard_az (hz.moebius hw)
    b₀ ((b.seminorm_compMoebius hw).trans_le hb) (b.compMoebius_zero hw) ht hlam
  have hnorm : ∀ n, TauCeti.pseudoHyperbolicExpr w (z n) = ‖ζ n‖ :=
    fun n ↦ (moebius_point_identities b hw (hz.2.1 n)).2.1.symm
  have hb_eq : ∀ n, b (z n) - b w = b₀ (ζ n) :=
    fun n ↦ (moebius_point_identities b hw (hz.2.1 n)).2.2.1.symm
  have hne : ∀ n, (z n ≠ w) ↔ (ζ n ≠ 0) :=
    fun n ↦ not_iff_not.mpr (moebius_point_identities b hw (hz.2.1 n)).2.2.2.symm
  simpa only [hnorm, hb_eq, hne] using h0

/-- **Uniform weak-$\ell^1$ point-dependent Carleson trace bound**
(`\label{thm:bloch-carleson-trace-bounds}`(ii)): for every Carleson sequence `z` in
`ball (0 : ℂ) 1` and every `b : DiskBlochSpace`, there exist `lam > 0` and `C > 0` such that the
point-dependent superlevel set is finite and satisfies `t * ncard ≤ C` uniformly for all
`w ∈ ball (0 : ℂ) 1` and `t > 0`. -/
theorem IsCarlesonSeq.exists_pos_ncard_exp_bloch_sub_sq_gt_le {z : ℕ → ℂ}
    (hz : IsCarlesonSeq z) (b : DiskBlochSpace) :
    ∃ lam > (0 : ℝ), ∃ C > (0 : ℝ), ∀ w ∈ ball (0 : ℂ) 1, ∀ {t : ℝ}, 0 < t →
      {n : ℕ | z n ≠ w ∧ t < Real.exp (lam * ‖b (z n) - b w‖ ^ 2 /
          (-Real.log (1 - TauCeti.pseudoHyperbolicExpr w (z n) ^ 2))) *
        (1 - TauCeti.pseudoHyperbolicExpr w (z n) ^ 2)}.Finite ∧
      t * ({n : ℕ | z n ≠ w ∧ t < Real.exp (lam * ‖b (z n) - b w‖ ^ 2 /
          (-Real.log (1 - TauCeti.pseudoHyperbolicExpr w (z n) ^ 2))) *
        (1 - TauCeti.pseudoHyperbolicExpr w (z n) ^ 2)}.ncard : ℝ) ≤ C := by
  obtain ⟨M, hM⟩ := hz
  obtain ⟨lam₀, hlam₀, K, hK, hquant⟩ := exists_pos_ncard_exp_bloch_sub_sq_gt_le_of_seminorm_le_one
  obtain ⟨b₁, s, hs, hb₁, hscale⟩ := bloch_rescale_seminorm_le_one b
  refine ⟨lam₀ * s ^ 2, by positivity, K * M + 1, by linarith [mul_nonneg hK.le hM.1],
    fun w hw {t} ht ↦ ?_⟩
  simp_rw [hscale _ w lam₀]
  have h1 := hquant hM b₁ hb₁ hw ht ⟨hlam₀, le_rfl⟩
  exact ⟨h1.1, h1.2.trans (by linarith)⟩

end WeakL1Bound

/-! ### 3. Failure of Strong $\ell^1$ Summability on Interpolating Sequences -/

section KahaneDivergence

/-- **Failure of strong $\ell^1$ summability on interpolating sequences**
(`\label{thm:bloch-carleson-trace-bounds}`(iii)): there exist `b : DiskBlochSpace` and an
$H^\infty(\mathbb{D})$-interpolating sequence `z : ℕ → ℂ` in `ball (0 : ℂ) 1 \ {0}` such that for
every `lam > 0`, the point-dependent exponential-square Carleson series at `w = 0` is not summable
and has `ℝ≥0∞` sum `⊤`. -/
theorem exists_isHInftyInterpolatingSeq_not_summable_exp_bloch_sub_sq :
    ∃ (b : DiskBlochSpace) (z : ℕ → ℂ),
      IsHInftyInterpolatingSeq z ∧ (∀ n : ℕ, z n ≠ 0) ∧
      ∀ {lam : ℝ}, 0 < lam →
        ¬ Summable (fun n : ℕ ↦
            Real.exp (lam * ‖b (z n) - b 0‖ ^ 2 / (-Real.log (1 - ‖z n‖ ^ 2))) *
              (1 - ‖z n‖ ^ 2)) ∧
          (∑' n : ℕ, ENNReal.ofReal
            (Real.exp (lam * ‖b (z n) - b 0‖ ^ 2 / (-Real.log (1 - ‖z n‖ ^ 2))) *
              (1 - ‖z n‖ ^ 2))) = ⊤ := by
  obtain ⟨b, z, levelFin, hz_interp, hz_ne, hlvl⟩ :=
    exists_isHInftyInterpolatingSeq_bloch_kahaneGrowth
  refine ⟨b, z, hz_interp, hz_ne, fun {lam} hlam ↦ ?_⟩
  set f : ℕ → ℝ := fun n ↦
    Real.exp (lam * ‖b (z n) - b 0‖ ^ 2 / (-Real.log (1 - ‖z n‖ ^ 2))) * (1 - ‖z n‖ ^ 2)
  have hf_nn : ∀ n : ℕ, 0 ≤ f n := fun n ↦ mul_nonneg (Real.exp_pos _).le <| sub_nonneg.mpr <|
    sq_le_one_iff₀ (norm_nonneg _) |>.mpr (mem_ball_zero_iff.mp (hz_interp.1 n)).le
  have hlog4 : Real.log 4 ≤ 2 := by
    rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow]; push_cast
    linarith [Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < 2)]
  have hunb : ∀ B : ℝ, ∃ F : Finset ℕ, B < ∑ n ∈ F, f n := fun B ↦ by
    let J : ℕ := ⌈max (5 / lam) (max B 0 + 1)⌉₊ + 1
    set X : ℝ := ((J + 1 : ℕ) : ℝ)
    have hX_ge1 : (1 : ℝ) ≤ X := by dsimp [X]; exact_mod_cast (by omega : 1 ≤ J + 1)
    have hX_max : max (5 / lam) (max B 0 + 1) ≤ X := (Nat.le_ceil _).trans <| by
      dsimp [X]; exact_mod_cast (by omega : ⌈max (5 / lam) (max B 0 + 1)⌉₊ ≤ J + 1)
    have hlamX : 5 ≤ lam * X := (div_le_iff₀' hlam).mp ((le_max_left _ _).trans hX_max)
    have hBX : B < X :=
      lt_of_lt_of_le (by linarith [le_max_left B 0]) ((le_max_right _ _).trans hX_max)
    obtain ⟨hsum_J, hgro_J⟩ := hlvl J
    have hterm_ge : ∀ n ∈ levelFin J, Real.exp (lam * X ^ 2) * (1 - ‖z n‖ ^ 2) ≤ f n :=
      fun n hn ↦ by
      have hz_lt : ‖z n‖ < 1 := mem_ball_zero_iff.mp (hz_interp.1 n)
      have hz_pos : 0 < ‖z n‖ := norm_pos_iff.mpr (hz_ne n)
      have h1z2_pos : 0 < 1 - ‖z n‖ ^ 2 := by nlinarith
      have hLz_pos : 0 < -Real.log (1 - ‖z n‖ ^ 2) :=
        neg_pos.mpr (Real.log_neg h1z2_pos (by nlinarith [sq_pos_of_pos hz_pos]))
      refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ((le_div_iff₀ hLz_pos).mpr ?_))
        h1z2_pos.le
      calc lam * X ^ 2 * (-Real.log (1 - ‖z n‖ ^ 2))
          = lam * (X ^ 2 * (-Real.log (1 - ‖z n‖ ^ 2))) := by ring
        _ ≤ lam * ‖b (z n) - b 0‖ ^ 2 := mul_le_mul_of_nonneg_left (hgro_J n hn) hlam.le
    have hpow4 : (1 / 4 : ℝ) ^ (J + 2) = Real.exp (-((J + 2 : ℕ) : ℝ) * Real.log 4) := by
      rw [show -((J + 2 : ℕ) : ℝ) * Real.log 4 = Real.log ((1 / 4 : ℝ) ^ (J + 2)) by
        rw [Real.log_pow, one_div, Real.log_inv]; ring, Real.exp_log (by positivity)]
    have hexp_ge : X ≤ lam * X ^ 2 - ((J + 2 : ℕ) : ℝ) * Real.log 4 := by
      have hJ2 : ((J + 2 : ℕ) : ℝ) ≤ 2 * X := by
        have : ((J + 2 : ℕ) : ℝ) = X + 1 := by dsimp [X]; push_cast; ring
        linarith
      have hmul4 : ((J + 2 : ℕ) : ℝ) * Real.log 4 ≤ 4 * X :=
        (mul_le_mul hJ2 hlog4 (Real.log_nonneg (by norm_num)) (by positivity)).trans_eq (by ring)
      nlinarith
    refine ⟨levelFin J, hBX.trans_le ?_⟩
    calc X ≤ Real.exp X := by linarith [Real.add_one_le_exp X]
      _ ≤ Real.exp (lam * X ^ 2 - ((J + 2 : ℕ) : ℝ) * Real.log 4) := Real.exp_le_exp.mpr hexp_ge
      _ = Real.exp (lam * X ^ 2) * (1 / 4 : ℝ) ^ (J + 2) := by
          rw [hpow4, ← Real.exp_add]; congr 1; ring
      _ ≤ Real.exp (lam * X ^ 2) * ∑ n ∈ levelFin J, (1 - ‖z n‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hsum_J (Real.exp_pos _).le
      _ = ∑ n ∈ levelFin J, Real.exp (lam * X ^ 2) * (1 - ‖z n‖ ^ 2) := Finset.mul_sum _ _ _
      _ ≤ ∑ n ∈ levelFin J, f n := Finset.sum_le_sum hterm_ge
  refine ⟨fun hsum ↦ ?_, ?_⟩
  · obtain ⟨F, hF⟩ := hunb (∑' n : ℕ, f n)
    exact not_lt_of_ge (hsum.sum_le_tsum F fun n _ ↦ hf_nn n) hF
  · by_contra hne
    set S : ℝ≥0∞ := ∑' n : ℕ, ENNReal.ofReal (f n)
    obtain ⟨F, hF⟩ := hunb S.toReal
    have hle : ENNReal.ofReal (∑ n ∈ F, f n) ≤ S :=
      (ENNReal.ofReal_sum_of_nonneg fun n _ ↦ hf_nn n).trans_le
        (CompleteLattice.summable.sum_le_tsum F fun _ _ ↦ bot_le)
    have htr := ENNReal.toReal_mono hne hle
    rw [ENNReal.toReal_ofReal (Finset.sum_nonneg fun n _ ↦ hf_nn n)] at htr
    exact not_lt_of_ge htr hF

end KahaneDivergence

end Complex
