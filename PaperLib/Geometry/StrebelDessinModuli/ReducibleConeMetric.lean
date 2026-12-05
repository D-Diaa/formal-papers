module

public import PaperLib.Geometry.StrebelDessinModuli.ConeSphericalWitnesses

import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

/-!
# Reducible Integer-Angle Two-Point Spherical Cone Metrics and Möbius Normalizations

Foundations (Lean with standard axioms) for reducible constant-curvature `+1` spherical cone
metrics on `OnePoint ℂ` of integer cone angle `2π k` (`1 ≤ k`), obtained by pulling back the round
spherical metric via `z ↦ z ^ k + b`, together with explicit diagonal scaling matrices `scalingGL`
and two-point Möbius normalizations `mobiusOfTwoPoints` in `GL (Fin 2) ℂ`.

## Main declarations

* `SphericalConeGeometry.reducibleIntegerConeDensity`,
  `SphericalConeGeometry.reducibleIntegerConeMetric`: reducible integer-angle spherical cone
  metrics pulled back from the round sphere via `z ↦ z ^ k + b`, specializing at `b = 0` to
  `coaxialConeMetric k`.
* `SphericalConeGeometry.scalingGL`, `SphericalConeGeometry.density_pullback_scalingGL`,
  `SphericalConeGeometry.divisor_pullback_scalingGL`: diagonal rescaling `diag(p, 1)` fixing `0`
  and `∞`.
* `SphericalConeGeometry.mobiusOfTwoPoints`, `SphericalConeGeometry.mobiusOfTwoPoints_smul_zero`,
  `SphericalConeGeometry.mobiusOfTwoPoints_smul_infty`: explicit Möbius transformation sending
  `0 ↦ p₁` and `∞ ↦ p₂` for any distinct `p₁ ≠ p₂ : OnePoint ℂ`.
-/

public noncomputable section

open Complex Filter Function Metric OnePoint Set Topology
open scoped MatrixGroups

namespace SphericalConeGeometry

open TauCeti.RiemannSurface

/-! ### 1. Reducible Integer-Angle Two-Point Spherical Cone Metrics -/

/-- Conformal density of the reducible integer-angle spherical cone metric with cone angle `2π k`
at `0` and `∞` and translation parameter `b : ℝ`, pulled back from the round sphere via
`z ↦ z ^ k + b`. -/
def reducibleIntegerConeDensity (k : ℕ) (b : ℝ) (z : ℂ) : ℝ :=
  4 * (k : ℝ) ^ 2 * ‖z‖ ^ (2 * (k : ℝ) - 2) / (1 + ‖z ^ k + (b : ℂ)‖ ^ 2) ^ 2

/-- Definitional expansion of `reducibleIntegerConeDensity`. -/
lemma reducibleIntegerConeDensity_def (k : ℕ) (b : ℝ) (z : ℂ) :
    reducibleIntegerConeDensity k b z =
      4 * (k : ℝ) ^ 2 * ‖z‖ ^ (2 * (k : ℝ) - 2) / (1 + ‖z ^ k + (b : ℂ)‖ ^ 2) ^ 2 := by rfl

/-- At `b = 0`, `reducibleIntegerConeDensity k 0` coincides with `coaxialConeDensity k`. -/
@[simp] lemma reducibleIntegerConeDensity_zero_eq_coaxial (k : ℕ) (z : ℂ) :
    reducibleIntegerConeDensity k 0 z = coaxialConeDensity (k : ℝ) z := by
  rw [show coaxialConeDensity (k : ℝ) z =
      4 * (k : ℝ) ^ 2 * ‖z‖ ^ (2 * (k : ℝ) - 2) / (1 + ‖z‖ ^ (2 * (k : ℝ))) ^ 2 from rfl,
    reducibleIntegerConeDensity_def]
  have h1 : (‖z‖ ^ k) ^ 2 = ‖z‖ ^ (2 * (k : ℝ)) := by
    rw [← pow_mul, mul_comm k 2, ← Real.rpow_natCast ‖z‖ (2 * k)]
    push_cast; rfl
  simp [h1]

/-- On `ℂ \ {0}` (and at `z = 0` when `k = 1`), `reducibleIntegerConeDensity k b` is the
holomorphic pullback of `roundSphereDensity` along `z ↦ z ^ k + b`. -/
lemma reducibleIntegerConeDensity_eq_pullback {k : ℕ} (hk : 1 ≤ k) (b : ℝ) {z : ℂ}
    (hz : z ≠ 0 ∨ k = 1) :
    roundSphereDensity (z ^ k + (b : ℂ)) * ‖(k : ℂ) * z ^ (k - 1)‖ ^ 2 =
      reducibleIntegerConeDensity k b z := by
  rw [roundSphereDensity_def, reducibleIntegerConeDensity_def]
  have hnorm : ‖(k : ℂ) * z ^ (k - 1)‖ ^ 2 = (k : ℝ) ^ 2 * ‖z‖ ^ (2 * (k : ℝ) - 2) := by
    rw [norm_mul, norm_pow, Complex.norm_natCast, mul_pow, ← pow_mul]
    congr 1
    rcases hz with hz0 | rfl
    · have h2 : (2 * (k : ℝ) - 2) = (((k - 1) * 2 : ℕ) : ℝ) := by
        rw [Nat.cast_mul, Nat.cast_sub hk]; push_cast; ring
      rw [h2, Real.rpow_natCast]
    · simp
  rw [hnorm]
  ring

private lemma hasDerivAt_pow_add_const (k : ℕ) (b : ℝ) (z : ℂ) :
    HasDerivAt (fun w : ℂ ↦ w ^ k + (b : ℂ)) ((k : ℂ) * z ^ (k - 1)) z := by
  simpa using (hasDerivAt_pow k z).add_const (b : ℂ)

private lemma contDiffAt_pow_add_const (k : ℕ) (b : ℝ) (z : ℂ) :
    ContDiffAt ℂ ⊤ (fun w : ℂ ↦ w ^ k + (b : ℂ)) z :=
  ((contDiff_id.pow k).add contDiff_const).contDiffAt

private lemma reducibleIntegerConeDensity_pos {k : ℕ} (hk : 1 ≤ k) (b : ℝ) {z : ℂ}
    (hz : z ≠ 0 ∨ k = 1) : 0 < reducibleIntegerConeDensity k b z := by
  rw [reducibleIntegerConeDensity_def]
  have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hk)
  rcases hz with hz0 | rfl
  · have hnz : 0 < ‖z‖ := norm_pos_iff.mpr hz0
    positivity
  · simp only [Nat.cast_one, one_pow, mul_one, sub_self, Real.rpow_zero]
    positivity

private lemma reducibleIntegerConeDensity_eventuallyEq_pullback {k : ℕ} (hk : 1 ≤ k) (b : ℝ)
    {z : ℂ} (hz : z ≠ 0 ∨ k = 1) :
    (fun w ↦ reducibleIntegerConeDensity k b w) =ᶠ[𝓝 z]
      fun w ↦ roundSphereDensity (w ^ k + (b : ℂ)) *
        ‖deriv (fun u : ℂ ↦ u ^ k + (b : ℂ)) w‖ ^ 2 := by
  rcases hz with hz0 | rfl
  · filter_upwards [isOpen_ne.mem_nhds hz0] with w hw
    rw [(hasDerivAt_pow_add_const k b w).deriv,
      reducibleIntegerConeDensity_eq_pullback hk b (Or.inl hw)]
  · filter_upwards with w
    rw [(hasDerivAt_pow_add_const 1 b w).deriv,
      reducibleIntegerConeDensity_eq_pullback le_rfl b (Or.inr rfl)]

/-- Reducible constant-curvature `+1` cone spherical metric on `OnePoint ℂ` with integer cone
angle `2π k` (`1 ≤ k`) at `0` and `∞` and translation parameter `b : ℝ`. -/
def reducibleIntegerConeMetric (k : ℕ) (hk : 1 ≤ k) (b : ℝ) : ConeSphericalMetric where
  density := reducibleIntegerConeDensity k b
  divisor :=
    Finsupp.single ((0 : ℂ) : OnePoint ℂ) ((k : ℝ) - 1) +
      Finsupp.single (∞ : OnePoint ℂ) ((k : ℝ) - 1)
  gt_neg_one p := by
    classical
    have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hk)
    simp only [Finsupp.add_apply, Finsupp.single_apply]
    split_ifs with h1 h2
    · exact absurd (h1.trans h2.symm) (OnePoint.coe_ne_infty 0)
    all_goals linarith
  density_eq_zero z hz := by
    classical
    have h0 : z = 0 := by
      by_contra hne; simp [Finsupp.mem_support_iff, Ne.symm hne] at hz
    subst h0
    have hne1 : (k : ℝ) - 1 ≠ 0 := by simpa [Finsupp.mem_support_iff] using hz
    rw [reducibleIntegerConeDensity_def]
    simp [Real.zero_rpow (fun h ↦ hne1 (by linarith) : 2 * (k : ℝ) - 2 ≠ 0)]
  density_pos z hz := by
    rcases eq_or_ne z 0 with rfl | hz0
    · have hk1 : k = 1 := by
        by_contra hne
        have hne' : (k : ℝ) - 1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hne)
        exact hz (by simp [Finsupp.mem_support_iff, hne'])
      exact reducibleIntegerConeDensity_pos hk b (Or.inr hk1)
    · exact reducibleIntegerConeDensity_pos hk b (Or.inl hz0)
  smooth_log_density z hz := by
    have hzk : z ≠ 0 ∨ k = 1 := by
      rcases eq_or_ne z 0 with rfl | hz0
      · right; by_contra hne
        have hne' : (k : ℝ) - 1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hne)
        exact hz (by simp [Finsupp.mem_support_iff, hne'])
      · exact Or.inl hz0
    have hdf : deriv (fun u : ℂ ↦ u ^ k + (b : ℂ)) z ≠ 0 := by
      rw [(hasDerivAt_pow_add_const k b z).deriv]
      have hk0 : (k : ℂ) ≠ 0 := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hk).ne'
      rcases hzk with hz0 | rfl
      · exact mul_ne_zero hk0 (pow_ne_zero _ hz0)
      · simp
    have hpull := complexLaplacian_log_pullback
      (Filter.Eventually.of_forall roundSphereDensity_pos)
      ((contDiff_roundSphereDensity (n := 2)).contDiffAt.log (roundSphereDensity_pos _).ne')
      (contDiffAt_pow_add_const k b z) hdf
    refine hpull.1.congr_of_eventuallyEq ?_
    exact (reducibleIntegerConeDensity_eventuallyEq_pullback hk b hzk).mono fun w hw ↦
      congrArg Real.log hw
  curvature_one z hz := by
    have hzk : z ≠ 0 ∨ k = 1 := by
      rcases eq_or_ne z 0 with rfl | hz0
      · right; by_contra hne
        have hne' : (k : ℝ) - 1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hne)
        exact hz (by simp [Finsupp.mem_support_iff, hne'])
      · exact Or.inl hz0
    have hdf : deriv (fun u : ℂ ↦ u ^ k + (b : ℂ)) z ≠ 0 := by
      rw [(hasDerivAt_pow_add_const k b z).deriv]
      have hk0 : (k : ℂ) ≠ 0 := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hk).ne'
      rcases hzk with hz0 | rfl
      · exact mul_ne_zero hk0 (pow_ne_zero _ hz0)
      · simp
    have hpull := complexLaplacian_log_pullback
      (Filter.Eventually.of_forall roundSphereDensity_pos)
      ((contDiff_roundSphereDensity (n := 2)).contDiffAt.log (roundSphereDensity_pos _).ne')
      (contDiffAt_pow_add_const k b z) hdf
    rw [complexLaplacian_congr
      ((reducibleIntegerConeDensity_eventuallyEq_pullback hk b hzk).mono fun w hw ↦
        congrArg Real.log hw),
      hpull.2, complexLaplacian_log_roundSphereDensity,
      (hasDerivAt_pow_add_const k b z).deriv,
      ← reducibleIntegerConeDensity_eq_pullback hk b hzk]
    ring
  asymptotic_coe z₀ := by
    have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hk)
    rcases eq_or_ne z₀ 0 with rfl | hz0
    · refine ⟨4 * (k : ℝ) ^ 2 / (1 + b ^ 2) ^ 2, by positivity, ?_⟩
      have hden0 : (1 + ‖(0 : ℂ) ^ k + (b : ℂ)‖ ^ 2) ^ 2 = (1 + b ^ 2) ^ 2 := by
        rw [zero_pow (Nat.lt_of_lt_of_le Nat.zero_lt_one hk).ne', zero_add,
          Complex.norm_real, Real.norm_eq_abs, sq_abs]
      have hcont : ContinuousAt
          (fun z : ℂ ↦ 4 * (k : ℝ) ^ 2 / (1 + ‖z ^ k + (b : ℂ)‖ ^ 2) ^ 2) 0 :=
        continuousAt_const.div
          (((continuousAt_const.add
            (((continuous_pow k).add continuous_const).norm.continuousAt.pow 2)).pow 2))
          (by rw [hden0]; positivity)
      have ht : Tendsto (fun z : ℂ ↦ 4 * (k : ℝ) ^ 2 / (1 + ‖z ^ k + (b : ℂ)‖ ^ 2) ^ 2)
          (𝓝[≠] 0) (𝓝 (4 * (k : ℝ) ^ 2 / (1 + b ^ 2) ^ 2)) := by
        simpa [hden0] using hcont.tendsto.mono_left nhdsWithin_le_nhds
      refine ht.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with z hz
      have hnz : 0 < ‖z‖ := norm_pos_iff.mpr hz
      have hdiv0 : (Finsupp.single ((0 : ℂ) : OnePoint ℂ) ((k : ℝ) - 1) +
          Finsupp.single (∞ : OnePoint ℂ) ((k : ℝ) - 1)) ((0 : ℂ) : OnePoint ℂ) =
          (k : ℝ) - 1 := by simp
      rw [hdiv0, sub_zero, reducibleIntegerConeDensity_def, ← mul_div_assoc,
        show 4 * (k : ℝ) ^ 2 * ‖z‖ ^ (2 * (k : ℝ) - 2) =
          ‖z‖ ^ (2 * (k : ℝ) - 2) * (4 * (k : ℝ) ^ 2) by ring,
        ← mul_assoc, ← Real.rpow_add hnz,
        show -(2 * ((k : ℝ) - 1)) + (2 * (k : ℝ) - 2) = 0 by ring, Real.rpow_zero, one_mul]
    · refine ⟨reducibleIntegerConeDensity k b z₀,
        reducibleIntegerConeDensity_pos hk b (Or.inl hz0), ?_⟩
      have hdiv0 : (Finsupp.single ((0 : ℂ) : OnePoint ℂ) ((k : ℝ) - 1) +
          Finsupp.single (∞ : OnePoint ℂ) ((k : ℝ) - 1)) (z₀ : OnePoint ℂ) = 0 := by
        simp [hz0.symm]
      rw [hdiv0]
      have hcont : ContinuousAt (reducibleIntegerConeDensity k b) z₀ := by
        rw [show reducibleIntegerConeDensity k b = fun z ↦
            4 * (k : ℝ) ^ 2 * ‖z‖ ^ (2 * (k : ℝ) - 2) / (1 + ‖z ^ k + (b : ℂ)‖ ^ 2) ^ 2 from
          funext (reducibleIntegerConeDensity_def k b)]
        exact (continuousAt_const.mul (continuous_norm.continuousAt.rpow_const
          (Or.inl (norm_ne_zero_iff.mpr hz0)))).div
          ((continuousAt_const.add
            (((continuous_pow k).add continuous_const).norm.continuousAt.pow 2)).pow 2)
          (by positivity)
      simpa using hcont.tendsto.mono_left nhdsWithin_le_nhds
  asymptotic_infty := by
    have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hk)
    refine ⟨4 * (k : ℝ) ^ 2, by positivity, ?_⟩
    have hden0 : (‖(0 : ℂ)‖ ^ (2 * k) + ‖(1 : ℂ) + (b : ℂ) * (0 : ℂ) ^ k‖ ^ 2) ^ 2 = 1 := by
      rw [norm_zero, zero_pow (by omega), zero_pow (by omega), mul_zero, add_zero, norm_one]
      norm_num
    have hcont : ContinuousAt
        (fun w : ℂ ↦ 4 * (k : ℝ) ^ 2 / (‖w‖ ^ (2 * k) + ‖(1 : ℂ) + (b : ℂ) * w ^ k‖ ^ 2) ^ 2)
        0 :=
      continuousAt_const.div
        (((continuous_norm.continuousAt.pow (2 * k)).add
          ((continuousAt_const.add
            (continuousAt_const.mul (continuous_pow k).continuousAt)).norm.pow 2)).pow 2)
        (by rw [hden0]; positivity)
    have ht : Tendsto
        (fun w : ℂ ↦ 4 * (k : ℝ) ^ 2 / (‖w‖ ^ (2 * k) + ‖(1 : ℂ) + (b : ℂ) * w ^ k‖ ^ 2) ^ 2)
        (𝓝[≠] 0) (𝓝 (4 * (k : ℝ) ^ 2)) := by
      have h0 := hcont.tendsto.mono_left (nhdsWithin_le_nhds (s := ({0}ᶜ : Set ℂ)))
      rwa [hden0, div_one] at h0
    refine ht.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with w hw
    have hnw : 0 < ‖w‖ := norm_pos_iff.mpr hw
    have hdiv : (Finsupp.single ((0 : ℂ) : OnePoint ℂ) ((k : ℝ) - 1) +
        Finsupp.single (∞ : OnePoint ℂ) ((k : ℝ) - 1)) ∞ = (k : ℝ) - 1 := by simp
    have hwk : w ^ k ≠ 0 := pow_ne_zero k hw
    have hnorm_wk : ‖w ^ k‖ = ‖w‖ ^ k := norm_pow w k
    have hrew : (w⁻¹) ^ k + (b : ℂ) = (1 + (b : ℂ) * w ^ k) / w ^ k := by
      rw [inv_pow]; field_simp [hwk]
    have hden : 1 + ‖(w⁻¹) ^ k + (b : ℂ)‖ ^ 2 =
        (‖w‖ ^ (2 * k) + ‖(1 : ℂ) + (b : ℂ) * w ^ k‖ ^ 2) / ‖w‖ ^ (2 * k) := by
      rw [hrew, norm_div, div_pow, hnorm_wk, ← pow_mul, mul_comm k 2]
      have h2k : ‖w‖ ^ (2 * k) ≠ 0 := pow_ne_zero _ hnw.ne'
      field_simp [h2k]
    have h3 : ‖w‖ ^ (-(2 * ((k : ℝ) - 1)) - 4) * (‖w‖ ^ (2 * (k : ℝ) - 2))⁻¹ *
        (‖w‖ ^ (2 * k)) ^ 2 = 1 := by
      rw [← Real.rpow_neg hnw.le, ← Real.rpow_natCast ‖w‖ (2 * k),
        ← Real.rpow_natCast (‖w‖ ^ ((2 * k : ℕ) : ℝ)) 2, ← Real.rpow_mul hnw.le,
        ← Real.rpow_add hnw, ← Real.rpow_add hnw,
        show -(2 * ((k : ℝ) - 1)) - 4 + -(2 * (k : ℝ) - 2) + ((2 * k : ℕ) : ℝ) * (2 : ℕ) = 0 by
          push_cast; ring,
        Real.rpow_zero]
    rw [hdiv, reducibleIntegerConeDensity_def, norm_inv, Real.inv_rpow hnw.le, hden, div_pow,
      div_div_eq_mul_div, ← mul_div_assoc]
    congr 1; linear_combination -4 * (k : ℝ) ^ 2 * h3
  smooth_log_invDensity_zero hinf := by
    have hk1 : k = 1 := by
      by_contra hne
      have hne' : (k : ℝ) - 1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hne)
      exact hinf (by simp [Finsupp.mem_support_iff, hne'])
    subst hk1
    let ρ₀ : ℂ → ℝ := fun w ↦ 4 / (‖w‖ ^ 2 + ‖(1 : ℂ) + (b : ℂ) * w‖ ^ 2) ^ 2
    refine ⟨ρ₀, ?_, ?_, ?_⟩
    · have hnorm_sq : ∀ f : ℂ → ℂ, ContDiffAt ℝ 2 f 0 →
          ContDiffAt ℝ 2 (fun w ↦ ‖f w‖ ^ 2) 0 := fun f hf ↦ by
        have hre : ContDiffAt ℝ 2 (fun w ↦ (f w).re ^ 2 + (f w).im ^ 2) 0 :=
          ((Complex.reCLM.contDiff.contDiffAt.comp 0 hf).pow 2).add
            ((Complex.imCLM.contDiff.contDiffAt.comp 0 hf).pow 2)
        refine hre.congr_of_eventuallyEq (Filter.Eventually.of_forall fun w ↦ ?_)
        dsimp only
        rw [Complex.sq_norm, Complex.normSq_apply]; ring
      have hden_cd : ContDiffAt ℝ 2
          (fun w : ℂ ↦ (‖w‖ ^ 2 + ‖(1 : ℂ) + (b : ℂ) * w‖ ^ 2) ^ 2) 0 :=
        ((hnorm_sq id contDiffAt_id).add
          (hnorm_sq (fun w ↦ 1 + (b : ℂ) * w)
            (contDiffAt_const.add (contDiffAt_const.mul contDiffAt_id)))).pow 2
      have hden0 : (‖(0 : ℂ)‖ ^ 2 + ‖(1 : ℂ) + (b : ℂ) * 0‖ ^ 2) ^ 2 = 1 := by simp
      exact (contDiffAt_const.div hden_cd (by rw [hden0]; norm_num)).log (by simp)
    · simp [ρ₀]
    · filter_upwards [self_mem_nhdsWithin] with w hw
      have hw0 : w ≠ 0 := hw
      have hnw : 0 < ‖w‖ := norm_pos_iff.mpr hw0
      rw [reducibleIntegerConeDensity_def]
      have hrew : w⁻¹ + (b : ℂ) = (1 + (b : ℂ) * w) / w := by
        field_simp [hw0]
      have hden : 1 + ‖w⁻¹ ^ 1 + (b : ℂ)‖ ^ 2 =
          (‖w‖ ^ 2 + ‖(1 : ℂ) + (b : ℂ) * w‖ ^ 2) / ‖w‖ ^ 2 := by
        rw [pow_one, hrew, norm_div, div_pow]
        have h2 : ‖w‖ ^ 2 ≠ 0 := pow_ne_zero 2 hnw.ne'
        field_simp [h2]
      have hpow4 : ‖w‖ ^ (-4 : ℝ) * (‖w‖ ^ 2) ^ 2 = 1 := by
        rw [← pow_mul, show (2 : ℕ) * 2 = 4 by norm_num, ← Real.rpow_natCast ‖w‖ 4,
          ← Real.rpow_add hnw]
        norm_num
      simp only [ρ₀, Nat.cast_one, one_pow, mul_one, sub_self, Real.rpow_zero]
      rw [hden, div_pow, div_div_eq_mul_div, ← mul_div_assoc]
      congr 1; linear_combination -4 * hpow4

/-- The density of `reducibleIntegerConeMetric k hk b` is `reducibleIntegerConeDensity k b`. -/
@[simp] lemma reducibleIntegerConeMetric_density (k : ℕ) (hk : 1 ≤ k) (b : ℝ) :
    (reducibleIntegerConeMetric k hk b).density = reducibleIntegerConeDensity k b := by rfl

/-- The divisor of `reducibleIntegerConeMetric k hk b` is `(k - 1)[0] + (k - 1)[∞]`. -/
@[simp] lemma reducibleIntegerConeMetric_divisor (k : ℕ) (hk : 1 ≤ k) (b : ℝ) :
    (reducibleIntegerConeMetric k hk b).divisor =
      Finsupp.single ((0 : ℂ) : OnePoint ℂ) ((k : ℝ) - 1) +
        Finsupp.single (∞ : OnePoint ℂ) ((k : ℝ) - 1) := by rfl

/-- At `b = 0`, `reducibleIntegerConeMetric k hk 0` coincides with `coaxialConeMetric k`. -/
lemma reducibleIntegerConeMetric_zero_eq_coaxialConeMetric (k : ℕ) (hk : 1 ≤ k) :
    reducibleIntegerConeMetric k hk 0 =
      coaxialConeMetric (k : ℝ) (by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hk)) := by
  ext z
  · rw [reducibleIntegerConeMetric_density, coaxialConeMetric_density]
    exact reducibleIntegerConeDensity_zero_eq_coaxial k z
  · simp

/-! ### 2. Scaling and Two-Point Möbius Normalization -/

/-- The diagonal scaling matrix `diag(p, 1)` in `GL (Fin 2) ℂ`, acting on `OnePoint ℂ` by
`z ↦ p * z` and fixing `0` and `∞`. -/
def scalingGL (p : ℂ) (hp : p ≠ 0) : GL (Fin 2) ℂ :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero !![p, 0; 0, 1] (by simpa [Matrix.det_fin_two] using hp)

@[simp] lemma scalingGL_00 (p : ℂ) (hp : p ≠ 0) : (scalingGL p hp) 0 0 = p := by rfl

@[simp] lemma scalingGL_01 (p : ℂ) (hp : p ≠ 0) : (scalingGL p hp) 0 1 = 0 := by rfl

@[simp] lemma scalingGL_10 (p : ℂ) (hp : p ≠ 0) : (scalingGL p hp) 1 0 = 0 := by rfl

@[simp] lemma scalingGL_11 (p : ℂ) (hp : p ≠ 0) : (scalingGL p hp) 1 1 = 1 := by rfl

/-- `scalingGL p hp` acts on finite points by multiplication by `p`. -/
@[simp] lemma scalingGL_smul_coe (p : ℂ) (hp : p ≠ 0) (z : ℂ) :
    scalingGL p hp • (z : OnePoint ℂ) = ((p * z : ℂ) : OnePoint ℂ) := by
  rw [OnePoint.smul_some_eq_ite]
  simp

/-- `scalingGL p hp` fixes `∞`. -/
@[simp] lemma scalingGL_smul_infty (p : ℂ) (hp : p ≠ 0) :
    scalingGL p hp • (∞ : OnePoint ℂ) = (∞ : OnePoint ℂ) := by
  rw [OnePoint.smul_infty_eq_ite]
  simp

/-- Pulling back a cone spherical metric along `scalingGL p hp` rescales the density by
`‖p‖ ^ 2`. -/
lemma density_pullback_scalingGL (g : ConeSphericalMetric) {p : ℂ} (hp : p ≠ 0) {z : ℂ}
    (hz : ((p * z : ℂ) : OnePoint ℂ) ∉ g.divisor.support) :
    (g.pullback (scalingGL p hp)).density z = g.density (p * z) * ‖p‖ ^ 2 := by
  have hns : scalingGL p hp • (z : OnePoint ℂ) ∉ g.divisor.support := by
    simpa using hz
  have hd : scalingGL p hp 1 0 * z + scalingGL p hp 1 1 ≠ 0 := by simp
  rw [g.density_pullback_of_den_ne_zero (scalingGL p hp) hns hd]
  simp [Matrix.det_fin_two]

/-- The divisor of `g.pullback (scalingGL p hp)` evaluated at any point `x : OnePoint ℂ`. -/
lemma divisor_pullback_scalingGL (g : ConeSphericalMetric) (p : ℂ) (hp : p ≠ 0) (x : OnePoint ℂ) :
    (g.pullback (scalingGL p hp)).divisor x = g.divisor (scalingGL p hp • x) :=
  g.divisor_pullback_apply (scalingGL p hp) x

/-- An explicit Möbius transformation in `GL (Fin 2) ℂ` sending `0 ↦ p₁` and `∞ ↦ p₂` for any
distinct points `p₁ ≠ p₂` on `OnePoint ℂ`. -/
def mobiusOfTwoPoints {p₁ p₂ : OnePoint ℂ} (hp : p₁ ≠ p₂) : GL (Fin 2) ℂ :=
  match p₁, p₂ with
  | Option.some a, Option.none =>
    Matrix.GeneralLinearGroup.mkOfDetNeZero !![1, a; 0, 1] (by simp [Matrix.det_fin_two])
  | Option.none, Option.some b =>
    Matrix.GeneralLinearGroup.mkOfDetNeZero !![b, 1; 1, 0] (by simp [Matrix.det_fin_two])
  | Option.some a, Option.some b =>
    Matrix.GeneralLinearGroup.mkOfDetNeZero !![b, a; 1, 1] (by
      have hab : a ≠ b := fun h ↦ hp (congrArg Option.some h)
      simpa [Matrix.det_fin_two] using sub_ne_zero.mpr hab.symm)
  | Option.none, Option.none => (hp rfl).elim

/-- `mobiusOfTwoPoints hp` maps `0` to `p₁`. -/
@[simp] lemma mobiusOfTwoPoints_smul_zero {p₁ p₂ : OnePoint ℂ} (hp : p₁ ≠ p₂) :
    mobiusOfTwoPoints hp • ((0 : ℂ) : OnePoint ℂ) = p₁ := by
  cases p₁ with
  | infty =>
    cases p₂ with
    | infty => exact (hp rfl).elim
    | coe b =>
      change Matrix.GeneralLinearGroup.mkOfDetNeZero !![b, 1; 1, 0] _ • ((0 : ℂ) : OnePoint ℂ) = ∞
      rw [OnePoint.smul_some_eq_ite]; simp
  | coe a =>
    cases p₂ with
    | infty =>
      change Matrix.GeneralLinearGroup.mkOfDetNeZero !![1, a; 0, 1] _ • ((0 : ℂ) : OnePoint ℂ) =
        (a : OnePoint ℂ)
      rw [OnePoint.smul_some_eq_ite]; simp
    | coe b =>
      change Matrix.GeneralLinearGroup.mkOfDetNeZero !![b, a; 1, 1] _ • ((0 : ℂ) : OnePoint ℂ) =
        (a : OnePoint ℂ)
      rw [OnePoint.smul_some_eq_ite]; simp

/-- `mobiusOfTwoPoints hp` maps `∞` to `p₂`. -/
@[simp] lemma mobiusOfTwoPoints_smul_infty {p₁ p₂ : OnePoint ℂ} (hp : p₁ ≠ p₂) :
    mobiusOfTwoPoints hp • (∞ : OnePoint ℂ) = p₂ := by
  cases p₁ with
  | infty =>
    cases p₂ with
    | infty => exact (hp rfl).elim
    | coe b =>
      change Matrix.GeneralLinearGroup.mkOfDetNeZero !![b, 1; 1, 0] _ • (∞ : OnePoint ℂ) =
        (b : OnePoint ℂ)
      rw [OnePoint.smul_infty_eq_ite]; simp
  | coe a =>
    cases p₂ with
    | infty =>
      change Matrix.GeneralLinearGroup.mkOfDetNeZero !![1, a; 0, 1] _ • (∞ : OnePoint ℂ) = ∞
      rw [OnePoint.smul_infty_eq_ite]; simp
    | coe b =>
      change Matrix.GeneralLinearGroup.mkOfDetNeZero !![b, a; 1, 1] _ • (∞ : OnePoint ℂ) =
        (b : OnePoint ℂ)
      rw [OnePoint.smul_infty_eq_ite]; simp

end SphericalConeGeometry
