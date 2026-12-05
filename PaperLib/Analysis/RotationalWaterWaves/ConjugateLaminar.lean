module

public import PaperLib.Analysis.RotationalWaterWaves.LaminarProfile
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Topology.Instances.EReal.Lemmas

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Topology.Order.Monotone

/-!
# Conjugate Laminar Flows, Threshold Limits, Auxiliary Potentials, and Stream ODE

Extends `WaterWave` laminar shear theory on $[0, 1]$ with threshold speed $s_0$, threshold depth
$d_0$, depth bijectivity, critical speed $s_c$, Bernoulli range $(R_c, R_0)$, existence and
uniqueness of conjugate laminar triples $(s_-, s_c, s_+)$, monotonicity and coercivity of $\sigma$
and $\kappa$, and the laminar stream ODE $U'' + \omega(U) = 0$.

## Main declarations
- `laminarSpeedThreshold`, `laminarThresholdDepth`, `bijOn_laminarDepth_Ioi_threshold`,
  `laminarThresholdDepth_const_ne_zero`, `existsUnique_criticalLaminarSpeed`,
  `criticalLaminarSpeed`, `criticalBernoulli`, `thresholdBernoulli`.
- `IsConjugateLaminarTriple.eq_of_continuousOn`, `existsUnique_isConjugateLaminarTriple_iff`,
  `subcriticalSpeed`, `supercriticalSpeed`, `supercriticalDepth`, `subcriticalDepth`,
  `supercriticalFlowForce`, `subcriticalFlowForce`, `laminarAuxKappa`, `hasDerivAt_laminarAuxKappa`.
- `SatisfiesLaminarStreamBVP`, `laminarStreamProfile`,
  `satisfiesLaminarStreamBVP_laminarStreamProfile`, `eqOn_of_satisfiesLaminarStreamBVP`.
-/

@[expose] public section
noncomputable section
namespace WaterWave
open MeasureTheory Set Filter intervalIntegral
open scoped Topology Interval

/-! ### Basic depth, power-integral decay, and vorticity-primitive extensions -/
variable {Ω ω U : ℝ → ℝ}
private lemma vorticityPrimitive_zero_eq : vorticityPrimitive (fun _ ↦ 0) = fun _ ↦ 0 :=
  funext vorticityPrimitive_const_zero

/-- Vorticity primitive of a constant vorticity $\omega \equiv c$: $\Omega(p) = c p$. -/
theorem vorticityPrimitive_const (c p : ℝ) : vorticityPrimitive (fun _ ↦ c) p = c * p := by
  rw [vorticityPrimitive_apply, intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_comm]

section ContinuousOmega
variable (hΩ : ContinuousOn Ω (Icc (0 : ℝ) 1))
include hΩ
private lemma isCompact_two_mul_image : IsCompact ((fun p ↦ 2 * Ω p) '' Icc (0 : ℝ) 1) :=
  isCompact_Icc.image_of_continuousOn (continuousOn_const.mul hΩ)

private lemma eventually_admissible_and_bound_atTop :
    ∃ M ≥ (0 : ℝ), (∀ p ∈ Icc (0 : ℝ) 1, |Ω p| ≤ M) ∧
      ∀ᶠ s in atTop, IsAdmissibleLaminarSpeed Ω s ∧ 2 * M + 1 ≤ s ^ 2 := by
  obtain ⟨M₀, hM₀⟩ := isCompact_Icc.exists_bound_of_continuousOn hΩ; let M := max M₀ 0
  have hM : ∀ p ∈ Icc (0 : ℝ) 1, |Ω p| ≤ M := fun p hp ↦ (Real.norm_eq_abs _ ▸ hM₀ p hp).trans
    (le_max_left _ 0)
  refine ⟨M, le_max_right _ 0, hM, ?_⟩
  filter_upwards [eventually_ge_atTop (Real.sqrt (2 * M + 1) + 1)] with s hs
  have hsq : 2 * M + 1 ≤ s ^ 2 := by
    simpa [Real.sq_sqrt (by positivity : 0 ≤ 2 * M + 1)] using
      pow_le_pow_left₀ (Real.sqrt_nonneg _) (by linarith : Real.sqrt (2 * M + 1) ≤ s) 2
  exact ⟨⟨by positivity |> lt_of_lt_of_le <| hs, fun p hp ↦ by
    rw [laminarRadicand_apply]; linarith [(le_abs_self (Ω p)).trans (hM p hp)]⟩, hsq⟩

private lemma tendsto_laminarDeriv_pow_integral_atTop_zero {k : ℕ} (hk : k ≠ 0) :
    Tendsto (fun s ↦ ∫ p in (0 : ℝ)..1, (laminarDerivProfile Ω s p) ^ k) atTop (𝓝 0) := by
  obtain ⟨M, _, hM, hev⟩ := eventually_admissible_and_bound_atTop hΩ
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    ((zero_pow hk : (0 : ℝ) ^ k = 0) ▸ (tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp
      ((tendsto_pow_atTop two_ne_zero).atTop_add tendsto_const_nhds))).pow k :
      Tendsto (fun s : ℝ ↦ ((Real.sqrt (s ^ 2 - 2 * M))⁻¹) ^ k) atTop (𝓝 0))
    (by filter_upwards [hev] with s ⟨hadm, _⟩ using integral_nonneg zero_le_one fun _ hp ↦
      pow_nonneg (laminarDerivProfile_pos (hadm.radicand_pos hp)).le k) ?_
  filter_upwards [hev] with s ⟨hadm, hsq⟩
  simpa [intervalIntegral.integral_const] using integral_mono_on (μ := volume) zero_le_one
    (((continuousOn_laminarDerivProfile hΩ hadm).pow k).intervalIntegrable_of_Icc zero_le_one)
    intervalIntegrable_const fun p hp ↦ pow_le_pow_left₀
      (laminarDerivProfile_pos (hadm.radicand_pos hp)).le (inv_anti₀
        (Real.sqrt_pos.mpr (by linarith : 0 < s ^ 2 - 2 * M)) (Real.sqrt_le_sqrt
          (by rw [laminarRadicand_apply]; linarith [(le_abs_self (Ω p)).trans (hM p hp)]))) k

/-- Strict positivity $d(s) > 0$ of the laminar depth at any admissible speed $s$. -/
theorem laminarDepth_pos {s : ℝ} (hs : IsAdmissibleLaminarSpeed Ω s) : 0 < laminarDepth Ω s :=
  (laminarDepth_apply Ω s ▸ laminarHeightProfile_apply Ω s 1 ▸ integral_pos zero_lt_one
    (continuousOn_laminarDerivProfile hΩ hs)
    (fun _ hp ↦ (laminarDerivProfile_pos (hs.radicand_pos (Ioc_subset_Icc_self hp))).le)
    ⟨0, ⟨le_rfl, zero_le_one⟩, laminarDerivProfile_pos (hs.radicand_pos ⟨le_rfl, zero_le_one⟩)⟩)

/-- Strict anti-monotonicity $d(s_2) < d(s_1)$ of `laminarDepth` for admissible $s_1 < s_2$. -/
theorem laminarDepth_strictAnti {s₁ s₂ : ℝ} (hs₁ : IsAdmissibleLaminarSpeed Ω s₁) (hs : s₁ < s₂) :
    laminarDepth Ω s₂ < laminarDepth Ω s₁ :=
  (strictAntiOn_of_deriv_neg (convex_Icc s₁ s₂)
    (fun _ h ↦ (hasDerivAt_laminarDepth hΩ (hs₁.of_le h.1)).continuousAt.continuousWithinAt)
    fun _ h ↦ by
      have hs' := hs₁.of_le (interior_subset h).1; rw [(hasDerivAt_laminarDepth hΩ hs').deriv]
      linarith [mul_pos hs'.pos (laminarDispersionIntegral_pos hΩ hs')])
    (left_mem_Icc.mpr hs.le) (right_mem_Icc.mpr hs.le) hs

/-- Strict monotonicity of $\sigma(\cdot; r)$ on convex admissible sets with $r < R(s)$ inside. -/
theorem laminarAuxSigma_strictMonoOn_of_gt_bernoulli {r : ℝ} {D : Set ℝ} (hD : Convex ℝ D)
    (hadm : ∀ s ∈ D, IsAdmissibleLaminarSpeed Ω s)
    (hbern : ∀ s ∈ interior D, r < laminarBernoulli Ω s) : StrictMonoOn (laminarAuxSigma Ω r) D :=
  strictMonoOn_of_deriv_pos hD
    (fun s hs ↦ (hasDerivAt_laminarAuxSigma hΩ r (hadm s hs)).continuousAt.continuousWithinAt)
    fun s hs ↦ by
      have hs' := hadm s (interior_subset hs); rw [(hasDerivAt_laminarAuxSigma hΩ r hs').deriv]
      linarith [mul_pos (mul_pos hs'.pos (sub_pos.mpr (hbern s hs)))
        (laminarDispersionIntegral_pos hΩ hs')]
end ContinuousOmega

/-! ### Threshold speed `s_0`, threshold depth `d_0`, and constant-vorticity witnesses -/
/-- Threshold laminar bed speed $s_0(\Omega) = \sqrt{\max(0, \sup_{p \in [0, 1]} 2\Omega(p))}$. -/
def laminarSpeedThreshold (Ω : ℝ → ℝ) : ℝ := Real.sqrt (max 0 (sSup ((fun p ↦ 2 * Ω p) '' Icc 0 1)))

lemma laminarSpeedThreshold_def (Ω : ℝ → ℝ) :
    laminarSpeedThreshold Ω = Real.sqrt (max 0 (sSup ((fun p ↦ 2 * Ω p) '' Icc 0 1))) := rfl

/-- Nonnegativity $0 \le s_0(\Omega)$ of `laminarSpeedThreshold`. -/
theorem laminarSpeedThreshold_nonneg (Ω : ℝ → ℝ) : 0 ≤ laminarSpeedThreshold Ω := Real.sqrt_nonneg _

/-- Squared formula $s_0(\Omega)^2 = \max(0, \sup_{p \in [0, 1]} 2\Omega(p))$. -/
theorem sq_laminarSpeedThreshold (Ω : ℝ → ℝ) :
    (laminarSpeedThreshold Ω) ^ 2 = max 0 (sSup ((fun p ↦ 2 * Ω p) '' Icc (0 : ℝ) 1)) :=
  Real.sq_sqrt (le_max_left 0 _)

/-- Extended-real threshold depth $d_0(\Omega) = \sup_{s > s_0(\Omega)} d(s) \in (0, +\infty]$. -/
def laminarThresholdDepth (Ω : ℝ → ℝ) : EReal :=
  sSup ((fun s : ℝ ↦ (laminarDepth Ω s : EReal)) '' Ioi (laminarSpeedThreshold Ω))

lemma laminarThresholdDepth_def (Ω : ℝ → ℝ) : laminarThresholdDepth Ω =
    sSup ((fun s : ℝ ↦ (laminarDepth Ω s : EReal)) '' Ioi (laminarSpeedThreshold Ω)) := rfl

section ThresholdContinuous
variable (hΩ : ContinuousOn Ω (Icc (0 : ℝ) 1))
include hΩ
/-- When $\Omega \in C([0, 1])$ and $\Omega(0) = 0$, $s_0(\Omega)^2 = \sup_{[0, 1]} 2\Omega$. -/
theorem sq_laminarSpeedThreshold_of_zero (h0 : Ω 0 = 0) :
    (laminarSpeedThreshold Ω) ^ 2 = sSup ((fun p ↦ 2 * Ω p) '' Icc (0 : ℝ) 1) :=
  (sq_laminarSpeedThreshold Ω).trans <| max_eq_right <| le_csSup
    (isCompact_two_mul_image hΩ).bddAbove ⟨0, left_mem_Icc.mpr zero_le_one, by simp [h0]⟩

/-- Admissibility equivalence `IsAdmissibleLaminarSpeed Ω s ↔ laminarSpeedThreshold Ω < s`. -/
theorem isAdmissibleLaminarSpeed_iff_gt_laminarSpeedThreshold (s : ℝ) :
    IsAdmissibleLaminarSpeed Ω s ↔ laminarSpeedThreshold Ω < s := by
  have hc := isCompact_two_mul_image hΩ; refine ⟨fun hs ↦ ?_, fun hgt ↦ ?_⟩
  · obtain ⟨p₀, hp₀, hp₀_eq⟩ := hc.sSup_mem ⟨2 * Ω 0, 0, left_mem_Icc.mpr zero_le_one, rfl⟩
    have hrad := laminarRadicand_apply Ω s p₀ ▸ hs.radicand_pos hp₀
    rw [laminarSpeedThreshold_def, Real.sqrt_lt' hs.pos]
    exact max_lt (sq_pos_of_pos hs.pos) (by linarith [hp₀_eq])
  · have hsq := sq_laminarSpeedThreshold Ω ▸
      pow_lt_pow_left₀ hgt (laminarSpeedThreshold_nonneg Ω) two_ne_zero
    exact ⟨(laminarSpeedThreshold_nonneg Ω).trans_lt hgt, fun p hp ↦ by
      rw [laminarRadicand_apply]
      linarith [(le_csSup hc.bddAbove ⟨p, hp, rfl⟩).trans (le_max_right 0 _)]⟩

private lemma admOfGt {s : ℝ} (hs : laminarSpeedThreshold Ω < s) : IsAdmissibleLaminarSpeed Ω s :=
  (isAdmissibleLaminarSpeed_iff_gt_laminarSpeedThreshold hΩ s).mpr hs

/-- Strict anti-monotonicity of `laminarDepth Ω` on $(s_0(\Omega), +\infty)$. -/
theorem laminarDepth_strictAntiOn : StrictAntiOn (laminarDepth Ω) (Ioi (laminarSpeedThreshold Ω)) :=
  fun _ hs₁ _ _ hlt ↦ laminarDepth_strictAnti hΩ (admOfGt hΩ hs₁) hlt

/-- Right-hand limit $\lim_{s \to s_0(\Omega)^+} d(s) = d_0(\Omega)$ in `EReal`. -/
theorem tendsto_laminarDepth_nhdsGT_laminarThresholdDepth :
    Tendsto (fun s ↦ (laminarDepth Ω s : EReal))
      (𝓝[>] (laminarSpeedThreshold Ω)) (𝓝 (laminarThresholdDepth Ω)) :=
  (show AntitoneOn (fun s ↦ (laminarDepth Ω s : EReal)) (Ioi (laminarSpeedThreshold Ω)) from
    fun _ hs₁ _ hs₂ hle ↦ EReal.coe_le_coe_iff.mpr
      ((laminarDepth_strictAntiOn hΩ).antitoneOn hs₁ hs₂ hle)).tendsto_nhdsGT ⟨⊤, fun _ _ ↦ le_top⟩

/-- Strict positivity $0 < d_0(\Omega)$ of the extended-real threshold depth. -/
theorem laminarThresholdDepth_pos : (0 : EReal) < laminarThresholdDepth Ω :=
  (EReal.coe_pos.mpr (laminarDepth_pos hΩ (admOfGt hΩ (lt_add_one _)))).trans_le
    (le_sSup (mem_image_of_mem _ (lt_add_one _)))

/-- Asymptotic vanishing $\lim_{s \to +\infty} d(s) = 0$ of the laminar depth. -/
theorem tendsto_laminarDepth_atTop_nhds_zero : Tendsto (laminarDepth Ω) atTop (𝓝 0) :=
  (tendsto_laminarDeriv_pow_integral_atTop_zero hΩ one_ne_zero).congr fun _ ↦ by
    simp [laminarDepth_apply, laminarHeightProfile_apply]

/-- Bijectivity of $s \mapsto d(s)$ from $(s_0(\Omega), +\infty)$ onto $(0, d_0(\Omega))$. -/
theorem bijOn_laminarDepth_Ioi_threshold :
    BijOn (laminarDepth Ω) (Ioi (laminarSpeedThreshold Ω))
      {d : ℝ | 0 < d ∧ (d : EReal) < laminarThresholdDepth Ω} := by
  refine ⟨fun s hs ↦ ?_, (laminarDepth_strictAntiOn hΩ).injOn, fun d hd ↦ ?_⟩
  · have hm : laminarSpeedThreshold Ω < (laminarSpeedThreshold Ω + s) / 2 := by
      linarith [mem_Ioi.mp hs]
    exact ⟨laminarDepth_pos hΩ (admOfGt hΩ hs), (EReal.coe_lt_coe_iff.mpr
      (laminarDepth_strictAntiOn hΩ hm hs (by linarith [mem_Ioi.mp hs]))).trans_le
      (le_sSup (mem_image_of_mem _ hm))⟩
  · obtain ⟨s₁, hs₁_d, hs₁_gt⟩ := (((tendsto_laminarDepth_nhdsGT_laminarThresholdDepth
      hΩ).eventually (lt_mem_nhds hd.2) |>.mono fun _ ↦ EReal.coe_lt_coe_iff.mp).and
        self_mem_nhdsWithin).exists
    obtain ⟨s₂, _, hs₂_d⟩ := ((eventually_ge_atTop (s₁ + 1)).and
      ((tendsto_laminarDepth_atTop_nhds_zero hΩ).eventually (gt_mem_nhds hd.1))).exists
    obtain ⟨s, hm, heq⟩ := intermediate_value_Icc' (by linarith : s₁ ≤ s₂) (fun _ hs ↦
      (hasDerivAt_laminarDepth hΩ (admOfGt hΩ (hs₁_gt.trans_le hs.1))
        ).continuousAt.continuousWithinAt) ⟨hs₂_d.le, hs₁_d.le⟩
    exact ⟨s, hs₁_gt.trans_le hm.1, heq⟩
end ThresholdContinuous
/-- Threshold speed $s_0 = \sqrt{\max(0, 2 c)}$ for constant vorticity $\omega \equiv c$. -/
theorem laminarSpeedThreshold_const (c : ℝ) :
    laminarSpeedThreshold (vorticityPrimitive (fun _ ↦ c)) = Real.sqrt (max 0 (2 * c)) := by
  have hc := isCompact_two_mul_image (continuousOn_vorticityPrimitive_Icc (ω := fun _ ↦ c)
    continuousOn_const)
  rw [laminarSpeedThreshold_def, show sSup ((fun p ↦ 2 * vorticityPrimitive (fun _ ↦ c) p) ''
      Icc 0 1) = max 0 (2 * c) from le_antisymm
    (csSup_le ⟨0, 0, ⟨le_rfl, zero_le_one⟩, by simp⟩ fun _ ⟨p, hp, hpeq⟩ ↦ by
      rw [← hpeq]; dsimp only; rw [vorticityPrimitive_const]
      exact (le_total c 0).elim (fun _ ↦ le_max_of_le_left (by nlinarith [hp.1]))
        fun _ ↦ le_max_of_le_right (by nlinarith [hp.2]))
    (max_le (le_csSup hc.bddAbove ⟨0, ⟨le_rfl, zero_le_one⟩, by simp⟩)
      (le_csSup hc.bddAbove ⟨1, ⟨zero_le_one, le_rfl⟩, by simp⟩)), max_eq_right (le_max_left 0 _)]

/-- Irrotational threshold speed $s_0(0) = 0$. -/
@[simp, grind =] theorem laminarSpeedThreshold_zero : laminarSpeedThreshold (fun _ ↦ 0) = 0 := by
  simpa [vorticityPrimitive_zero_eq] using laminarSpeedThreshold_const 0

/-- Irrotational threshold depth $d_0(0) = \top$. -/
@[simp, grind =] theorem laminarThresholdDepth_zero : laminarThresholdDepth (fun _ ↦ 0) = ⊤ :=
  tendsto_nhds_unique (laminarSpeedThreshold_zero ▸
    tendsto_laminarDepth_nhdsGT_laminarThresholdDepth (Ω := fun _ ↦ 0) continuousOn_const)
    (EReal.tendsto_coe_nhds_top_iff.mpr <| tendsto_inv_nhdsGT_zero.congr' <| by
      filter_upwards [self_mem_nhdsWithin] with s hs using (laminarDepth_zero_vorticity hs).symm)

/-- Finite threshold depth $d_0 = \sqrt{2 |c|} / |c| < \top$ for nonzero constant vorticity $c$. -/
theorem laminarThresholdDepth_const_ne_zero {c : ℝ} (hc : c ≠ 0) :
    laminarThresholdDepth (vorticityPrimitive (fun _ ↦ c)) =
      ((Real.sqrt (2 * |c|) / |c| : ℝ) : EReal) ∧
      laminarThresholdDepth (vorticityPrimitive (fun _ ↦ c)) < ⊤ := by
  have hΩ := continuousOn_vorticityPrimitive_Icc (ω := fun _ ↦ c) continuousOn_const
  set s₀ := Real.sqrt (max 0 (2 * c)); have hs₀ := laminarSpeedThreshold_const c
  have hval : (s₀ - Real.sqrt (s₀ ^ 2 - 2 * c)) / c = Real.sqrt (2 * |c|) / |c| := by
    rcases hc.lt_or_gt with hlt | hgt
    · simp only [s₀, max_eq_left (by linarith : 2 * c ≤ 0), Real.sqrt_zero, zero_pow two_ne_zero,
        zero_sub, abs_of_neg hlt]; rw [show -(2 * c) = 2 * -c by ring]; ring
    · simp only [s₀, max_eq_right (by linarith : (0 : ℝ) ≤ 2 * c), abs_of_pos hgt,
        Real.sq_sqrt (by linarith : 0 ≤ 2 * c), sub_self, Real.sqrt_zero, sub_zero]
  have hd := tendsto_nhds_unique (hs₀ ▸ tendsto_laminarDepth_nhdsGT_laminarThresholdDepth hΩ)
    (EReal.tendsto_coe.mpr <| (hval ▸ (show Continuous fun s : ℝ ↦ (s - Real.sqrt (s ^ 2 - 2 * c))
      / c by fun_prop).continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr' <| by
        filter_upwards [self_mem_nhdsWithin] with s (hs : s₀ < s)
        have hadm := admOfGt hΩ (by rwa [hs₀])
        symm; rw [laminarDepth_apply, laminarHeightProfile_apply,
          integral_eq_sub_of_hasDerivAt_of_le (f := fun p ↦ -Real.sqrt (s ^ 2 - 2 * c * p) / c)
            zero_le_one (by fun_prop) (fun p hp ↦ by
              have hpos : 0 < s ^ 2 - 2 * c * p := by
                have h := hadm.radicand_pos (Ioo_subset_Icc_self hp)
                rw [laminarRadicand_apply, vorticityPrimitive_const] at h; linarith
              refine (((((hasDerivAt_const p (s ^ 2)).sub ((hasDerivAt_id p).const_mul (2 * c))
                ).sqrt hpos.ne').neg).div_const c).congr_deriv ?_
              simp only [laminarDerivProfile_apply, laminarRadicand_apply, vorticityPrimitive_const,
                Pi.sub_apply, id_eq, show s ^ 2 - 2 * (c * p) = s ^ 2 - 2 * c * p by ring]
              field_simp [hc, (Real.sqrt_pos.mpr hpos).ne']; ring)
            ((continuousOn_laminarDerivProfile hΩ hadm).intervalIntegrable_of_Icc zero_le_one)]
        rw [mul_zero, sub_zero, Real.sqrt_sq hadm.pos.le, mul_one]; ring)
  exact ⟨hd, hd ▸ EReal.coe_lt_top _⟩

/-- Threshold speed $s_0 = 0$ and depth $d_0 = \sqrt{2 b} / b < \top$ for $\omega \equiv -b$. -/
theorem laminarThresholdDepth_const_neg {b : ℝ} (hb : 0 < b) :
    laminarSpeedThreshold (vorticityPrimitive (fun _ ↦ -b)) = 0 ∧
      laminarThresholdDepth (vorticityPrimitive (fun _ ↦ -b)) =
        ((Real.sqrt (2 * b) / b : ℝ) : EReal) ∧
      laminarThresholdDepth (vorticityPrimitive (fun _ ↦ -b)) < ⊤ :=
  ⟨by rw [laminarSpeedThreshold_const, max_eq_left (by linarith), Real.sqrt_zero], by
    simpa [abs_of_pos hb] using laminarThresholdDepth_const_ne_zero (neg_ne_zero.mpr hb.ne')⟩

/-- Threshold $s_0 = \sqrt{2 b}$ and $d_0 = \sqrt{2 b} / b < \top$ for $\omega \equiv b$. -/
theorem laminarThresholdDepth_const_pos {b : ℝ} (hb : 0 < b) :
    laminarSpeedThreshold (vorticityPrimitive (fun _ ↦ b)) = Real.sqrt (2 * b) ∧
      laminarThresholdDepth (vorticityPrimitive (fun _ ↦ b)) =
        ((Real.sqrt (2 * b) / b : ℝ) : EReal) ∧
      laminarThresholdDepth (vorticityPrimitive (fun _ ↦ b)) < ⊤ :=
  ⟨by rw [laminarSpeedThreshold_const, max_eq_right (by linarith)], by
    simpa [abs_of_pos hb] using laminarThresholdDepth_const_ne_zero hb.ne'⟩

/-- Witness for $\omega \equiv -1$: $s_0 = 0$, $d_0 = \sqrt{2} < \top$. -/
theorem laminarThresholdDepth_const_neg_one :
    laminarSpeedThreshold (vorticityPrimitive (fun _ ↦ (-1 : ℝ))) = 0 ∧
      laminarThresholdDepth (vorticityPrimitive (fun _ ↦ (-1 : ℝ))) = ((Real.sqrt 2 : ℝ) : EReal) ∧
      laminarThresholdDepth (vorticityPrimitive (fun _ ↦ (-1 : ℝ))) < ⊤ := by
  simpa only [mul_one, div_one] using laminarThresholdDepth_const_neg (b := (1 : ℝ)) zero_lt_one

/-- Witness for $\omega \equiv 1$: $s_0 = \sqrt{2}$, $d_0 = \sqrt{2} < \top$. -/
theorem laminarThresholdDepth_const_one :
    laminarSpeedThreshold (vorticityPrimitive (fun _ ↦ (1 : ℝ))) = Real.sqrt 2 ∧
      laminarThresholdDepth (vorticityPrimitive (fun _ ↦ (1 : ℝ))) = ((Real.sqrt 2 : ℝ) : EReal) ∧
      laminarThresholdDepth (vorticityPrimitive (fun _ ↦ (1 : ℝ))) < ⊤ := by
  simpa only [mul_one, div_one] using laminarThresholdDepth_const_pos (b := (1 : ℝ)) zero_lt_one

/-! ### Critical speed `s_c`, dispersion blow-up, and Bernoulli range `(R_c, R_0)` -/
section CriticalOmega
variable (hΩ : ContinuousOn Ω (Icc (0 : ℝ) 1))
include hΩ
/-- Strict anti-monotonicity of `laminarDispersionIntegral Ω` on $(s_0(\Omega), +\infty)$. -/
theorem laminarDispersionIntegral_strictAntiOn :
    StrictAntiOn (laminarDispersionIntegral Ω) (Ioi (laminarSpeedThreshold Ω)) :=
  fun _ hs₁ _ _ hlt ↦ laminarDispersionIntegral_strictAnti hΩ (admOfGt hΩ hs₁) hlt

/-- Asymptotic vanishing $\lim_{s \to +\infty} I(s) = 0$ of the laminar dispersion integral. -/
theorem tendsto_laminarDispersionIntegral_atTop_nhds_zero :
    Tendsto (laminarDispersionIntegral Ω) atTop (𝓝 0) :=
  (tendsto_laminarDeriv_pow_integral_atTop_zero hΩ (by norm_num)).congr fun s ↦
    (laminarDispersionIntegral_apply Ω s).symm

/-- Strict anti-monotonicity of $R(s)$ on $(s_0(\Omega), s_c]$ when $I(s_c) = 1$. -/
theorem laminarBernoulli_strictAntiOn_Ioc {sCrit : ℝ}
    (hsc : laminarDispersionIntegral Ω sCrit = 1) :
    StrictAntiOn (laminarBernoulli Ω) (Ioc (laminarSpeedThreshold Ω) sCrit) :=
  laminarBernoulli_strictAntiOn_of_one_lt_dispersion hΩ (convex_Ioc _ sCrit)
    (fun _ hs ↦ admOfGt hΩ hs.1) fun _ hs ↦ by
      rw [interior_Ioc] at hs; exact hsc ▸ laminarDispersionIntegral_strictAntiOn hΩ hs.1
        (hs.1.trans hs.2) hs.2

/-- Strict monotonicity of $R(s)$ on $[s_c, +\infty)$ when $s_c$ is admissible and $I(s_c) = 1$. -/
theorem laminarBernoulli_strictMonoOn_Ici {sCrit : ℝ}
    (hsc_adm : IsAdmissibleLaminarSpeed Ω sCrit) (hsc : laminarDispersionIntegral Ω sCrit = 1) :
    StrictMonoOn (laminarBernoulli Ω) (Ici sCrit) :=
  laminarBernoulli_strictMonoOn_of_dispersion_lt_one hΩ (convex_Ici sCrit)
    (fun _ hs ↦ hsc_adm.of_le hs) fun _ hs ↦ by
      rw [interior_Ici] at hs; exact hsc ▸ laminarDispersionIntegral_strictAnti hΩ hsc_adm hs

/-- Coercive limit $\lim_{s \to +\infty} R(s) = +\infty$ of `laminarBernoulli`. -/
theorem tendsto_laminarBernoulli_atTop : Tendsto (laminarBernoulli Ω) atTop atTop := by
  obtain ⟨_, _, _, hev⟩ := eventually_admissible_and_bound_atTop hΩ
  refine tendsto_atTop_mono' atTop ?_ (((tendsto_pow_atTop two_ne_zero).atTop_mul_const
    (by norm_num : (0 : ℝ) < 2⁻¹)).atTop_add (tendsto_const_nhds (x := -Ω 1)) :
    Tendsto (fun s : ℝ ↦ s ^ 2 * 2⁻¹ + (-Ω 1)) atTop atTop)
  filter_upwards [hev] with s ⟨hadm, _⟩
  rw [laminarBernoulli_apply]; linarith [laminarDepth_pos hΩ hadm]
end CriticalOmega
/-- Divergence $\lim_{s \to s_0(\Omega)^+} I(s) = +\infty$ for continuous $\omega$ on $[0, 1]$. -/
theorem tendsto_laminarDispersionIntegral_nhdsGT_atTop (hω : ContinuousOn ω (Icc (0 : ℝ) 1)) :
    Tendsto (laminarDispersionIntegral (vorticityPrimitive ω))
      (𝓝[>] (laminarSpeedThreshold (vorticityPrimitive ω))) atTop := by
  set Ω := vorticityPrimitive ω; have hΩ := continuousOn_vorticityPrimitive_Icc hω
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hω
  let K : ℝ := 2 * max M 1; have hK : 0 < K := by dsimp [K]; positivity
  set s₀ := laminarSpeedThreshold Ω; have hs₀_nn := laminarSpeedThreshold_nonneg Ω
  obtain ⟨p₀, hp₀, hp₀_eq⟩ := (isCompact_two_mul_image hΩ).sSup_mem
    ((nonempty_Icc.mpr zero_le_one).image _)
  have hs₀_sq : s₀ ^ 2 = 2 * Ω p₀ := by
    rw [sq_laminarSpeedThreshold_of_zero hΩ (vorticityPrimitive_zero ω), ← hp₀_eq]
  have h1 : Tendsto (fun s : ℝ ↦ (Real.sqrt (s ^ 2 - s₀ ^ 2))⁻¹) (𝓝[>] s₀) atTop :=
    tendsto_inv_nhdsGT_zero.comp <| tendsto_nhdsWithin_iff.mpr
      ⟨by simpa [sub_self] using ((show Continuous fun s : ℝ ↦ Real.sqrt (s ^ 2 - s₀ ^ 2) by
            fun_prop).continuousAt (x := s₀)).tendsto.mono_left nhdsWithin_le_nhds,
       by filter_upwards [self_mem_nhdsWithin] with s (hs : s₀ < s) using
            Real.sqrt_pos.mpr (sub_pos.mpr (pow_lt_pow_left₀ hs hs₀_nn two_ne_zero))⟩
  have h2 : ContinuousAt (fun s : ℝ ↦ (Real.sqrt ((s ^ 2 - s₀ ^ 2) + K * (1 / 2)))⁻¹) s₀ :=
    ((show Continuous fun s : ℝ ↦ Real.sqrt ((s ^ 2 - s₀ ^ 2) + K * (1 / 2)) by
      fun_prop).continuousAt).inv₀ (Real.sqrt_pos.mpr (by linarith)).ne'
  refine tendsto_atTop_mono' (𝓝[>] s₀) ?_ ((h1.atTop_add
    (h2.tendsto.mono_left nhdsWithin_le_nhds).neg).const_mul_atTop (div_pos zero_lt_two hK) :
    Tendsto (fun s : ℝ ↦ (2 / K) * ((Real.sqrt (s ^ 2 - s₀ ^ 2))⁻¹ -
      (Real.sqrt ((s ^ 2 - s₀ ^ 2) + K * (1 / 2)))⁻¹)) (𝓝[>] s₀) atTop)
  filter_upwards [self_mem_nhdsWithin] with s (hs : s₀ < s)
  have hadm := admOfGt hΩ hs; set δ := s ^ 2 - s₀ ^ 2
  have hδ : 0 < δ := sub_pos.mpr (pow_lt_pow_left₀ hs hs₀_nn two_ne_zero)
  let φ : ℝ → ℝ := fun t ↦ ((Real.sqrt (δ + K * t))⁻¹) ^ 3
  let g : ℝ → ℝ := fun x ↦ φ |p₀ - x|
  have hc : ContinuousOn (fun t ↦ (Real.sqrt (δ + K * t))⁻¹) (Icc 0 (1 / 2)) :=
    (by fun_prop : ContinuousOn (fun t ↦ Real.sqrt (δ + K * t)) _).inv₀
      fun _ ht ↦ (Real.sqrt_pos.mpr (by nlinarith [ht.1])).ne'
  have hg : Continuous g := ((show Continuous fun x ↦ Real.sqrt (δ + K * |p₀ - x|) by
    fun_prop).inv₀ fun x ↦ (Real.sqrt_pos.mpr (by nlinarith [abs_nonneg (p₀ - x)])).ne').pow 3
  have hlin : (∫ t in (0 : ℝ)..(1 / 2), φ t) =
      (2 / K) * ((Real.sqrt δ)⁻¹ - (Real.sqrt (δ + K * (1 / 2)))⁻¹) := by
    rw [integral_eq_sub_of_hasDerivAt_of_le
      (f := fun t ↦ -(2 / K) * (Real.sqrt (δ + K * t))⁻¹) (f' := φ)
      (by norm_num) (continuousOn_const.mul hc) (fun t ht ↦ by
        have hpos : 0 < δ + K * t := by nlinarith [ht.1]
        have hne := (Real.sqrt_pos.mpr hpos).ne'
        refine (((((hasDerivAt_const t δ).add ((hasDerivAt_id t).const_mul K)).sqrt hpos.ne').inv
          hne).const_mul (-(2 / K))).congr_deriv ?_
        dsimp only [φ, Pi.add_apply, id_eq]
        have hsq : Real.sqrt (δ + K * t) ^ 2 = δ + K * t := Real.sq_sqrt hpos.le
        field_simp [hK.ne', hne]; ring)
      ((hc.pow 3).intervalIntegrable_of_Icc (by norm_num))]
    simp only [mul_zero, add_zero]; ring
  have hsub : ∀ {a b : ℝ}, 0 ≤ a → a ≤ b → b ≤ 1 → (∫ x in a..b, g x) ≤
      laminarDispersionIntegral Ω s := fun {a b} ha _ hb ↦ (by
    linarith [integral_add_adjacent_intervals (hg.intervalIntegrable (μ := volume) 0 a)
        (hg.intervalIntegrable (μ := volume) a b),
      integral_add_adjacent_intervals (hg.intervalIntegrable (μ := volume) 0 b)
        (hg.intervalIntegrable (μ := volume) b 1),
      integral_nonneg (μ := volume) (f := g) ha fun _ _ ↦ by dsimp [g, φ]; positivity,
      integral_nonneg (μ := volume) (f := g) hb fun _ _ ↦ by dsimp [g, φ]; positivity] :
    (∫ x in a..b, g x) ≤ ∫ x in (0 : ℝ)..1, g x).trans (laminarDispersionIntegral_apply Ω s ▸
    integral_mono_on zero_le_one (hg.intervalIntegrable 0 1)
      (((continuousOn_laminarDerivProfile hΩ hadm).pow 3).intervalIntegrable_of_Icc zero_le_one)
      fun x hx ↦ pow_le_pow_left₀ (inv_nonneg.mpr (Real.sqrt_nonneg _)) (inv_anti₀
        (Real.sqrt_pos.mpr (hadm.radicand_pos hx)) (Real.sqrt_le_sqrt <| by
          have hlip := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
            (fun _ hτ ↦ hasDerivWithinAt_vorticityPrimitive_Icc hω hτ)
            (fun _ hτ ↦ (hM _ hτ).trans (le_max_left M 1)) (convex_Icc 0 1) hx hp₀
          simp only [Real.norm_eq_abs] at hlip; rw [laminarRadicand_apply]
          dsimp only [K, δ]; linarith [hs₀_sq, (le_abs_self (Ω p₀ - Ω x)).trans hlip])) 3)
  rw [← hlin]; rcases le_or_gt p₀ (1 / 2) with hhalf | hhalf
  · refine (le_of_eq ?_).trans (hsub (a := p₀) (b := p₀ + 1 / 2) hp₀.1 (by linarith) (by linarith))
    simpa only [sub_self, add_sub_cancel_left] using (integral_comp_sub_right φ (a := p₀)
      (b := p₀ + 1 / 2) p₀).symm.trans (integral_congr fun x hx ↦ by
        rw [uIcc_of_le (by linarith : p₀ ≤ p₀ + 1 / 2)] at hx
        dsimp [g]; rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hx.1)])
  · refine (le_of_eq ?_).trans (hsub (a := p₀ - 1 / 2) (b := p₀) (by linarith) (by linarith) hp₀.2)
    simpa only [sub_self, sub_sub_cancel] using (integral_comp_sub_left φ (a := p₀ - 1 / 2)
      (b := p₀) p₀).symm.trans (integral_congr fun x hx ↦ by
        rw [uIcc_of_le (by linarith : p₀ - 1 / 2 ≤ p₀)] at hx
        dsimp [g]; rw [abs_of_nonneg (sub_nonneg.mpr hx.2)])

/-- Existence and uniqueness of the critical speed $s_c > s_0(\Omega)$ solving $I(s_c) = 1$. -/
theorem existsUnique_criticalLaminarSpeed (hω : ContinuousOn ω (Icc (0 : ℝ) 1)) :
    ∃! sCrit : ℝ, laminarSpeedThreshold (vorticityPrimitive ω) < sCrit ∧
      laminarDispersionIntegral (vorticityPrimitive ω) sCrit = 1 := by
  have hΩ := continuousOn_vorticityPrimitive_Icc hω
  obtain ⟨s₁, hs₁_I, hs₁_gt⟩ := (((tendsto_laminarDispersionIntegral_nhdsGT_atTop
    hω).eventually_gt_atTop 1).and self_mem_nhdsWithin).exists
  obtain ⟨s₂, _, hs₂_I⟩ := ((eventually_ge_atTop (s₁ + 1)).and
    ((tendsto_laminarDispersionIntegral_atTop_nhds_zero hΩ).eventually
      (gt_mem_nhds zero_lt_one))).exists
  obtain ⟨sCrit, hm, heq⟩ := intermediate_value_Icc' (by linarith : s₁ ≤ s₂)
    ((continuousOn_laminarDispersionIntegral hΩ).mono fun _ (hs : _ ∈ Icc s₁ s₂) ↦
      admOfGt hΩ (hs₁_gt.trans_le hs.1)) ⟨hs₂_I.le, hs₁_I.le⟩
  exact ⟨sCrit, ⟨hs₁_gt.trans_le hm.1, heq⟩, fun s' ⟨hs'_gt, hs'_eq⟩ ↦
    (laminarDispersionIntegral_strictAntiOn hΩ).injOn hs'_gt (hs₁_gt.trans_le hm.1)
      (hs'_eq.trans heq.symm)⟩

/-- Critical bottom speed $s_c(\omega) > s_0(\Omega)$ solving $I(s_c) = 1$ (0 otherwise). -/
def criticalLaminarSpeed (ω : ℝ → ℝ) : ℝ := by
  classical exact if hω : ContinuousOn ω (Icc 0 1) then
    (existsUnique_criticalLaminarSpeed hω).exists.choose else 0

lemma criticalLaminarSpeed_def (ω : ℝ → ℝ) : criticalLaminarSpeed ω = by
    classical exact if hω : ContinuousOn ω (Icc 0 1) then
      (existsUnique_criticalLaminarSpeed hω).exists.choose else 0 := rfl

/-- Critical Bernoulli constant $R_c(\omega) = R(s_c(\omega))$. -/
def criticalBernoulli (ω : ℝ → ℝ) : ℝ :=
  laminarBernoulli (vorticityPrimitive ω) (criticalLaminarSpeed ω)

lemma criticalBernoulli_def (ω : ℝ → ℝ) :
    criticalBernoulli ω = laminarBernoulli (vorticityPrimitive ω) (criticalLaminarSpeed ω) := rfl

/-- Extended-real threshold Bernoulli $R_0(\omega) = \frac{1}{2} s_0^2 - \Omega(1) + d_0$. -/
def thresholdBernoulli (ω : ℝ → ℝ) : EReal :=
  (((laminarSpeedThreshold (vorticityPrimitive ω)) ^ 2 / 2 -
    vorticityPrimitive ω 1 : ℝ) : EReal) + laminarThresholdDepth (vorticityPrimitive ω)

lemma thresholdBernoulli_def (ω : ℝ → ℝ) : thresholdBernoulli ω =
    (((laminarSpeedThreshold (vorticityPrimitive ω)) ^ 2 / 2 -
      vorticityPrimitive ω 1 : ℝ) : EReal) + laminarThresholdDepth (vorticityPrimitive ω) := rfl

section CriticalContinuous
variable (hω : ContinuousOn ω (Icc (0 : ℝ) 1))
include hω
/-- Strict threshold inequality $s_0(\Omega) < s_c(\omega)$. -/
theorem laminarSpeedThreshold_lt_criticalLaminarSpeed :
    laminarSpeedThreshold (vorticityPrimitive ω) < criticalLaminarSpeed ω := by
  classical simp only [criticalLaminarSpeed_def, hω, ↓reduceDIte]
  exact (existsUnique_criticalLaminarSpeed hω).exists.choose_spec.1

/-- Admissibility of `criticalLaminarSpeed ω` for continuous $\omega$ on $[0, 1]$. -/
theorem isAdmissibleLaminarSpeed_criticalLaminarSpeed :
    IsAdmissibleLaminarSpeed (vorticityPrimitive ω) (criticalLaminarSpeed ω) :=
  admOfGt (continuousOn_vorticityPrimitive_Icc hω)
    (laminarSpeedThreshold_lt_criticalLaminarSpeed hω)

/-- Critical dispersion identity $I(s_c(\omega)) = 1$. -/
@[grind =] theorem laminarDispersionIntegral_criticalLaminarSpeed :
    laminarDispersionIntegral (vorticityPrimitive ω) (criticalLaminarSpeed ω) = 1 := by
  classical simp only [criticalLaminarSpeed_def, hω, ↓reduceDIte]
  exact (existsUnique_criticalLaminarSpeed hω).exists.choose_spec.2

/-- Uniqueness characterization of `criticalLaminarSpeed`. -/
theorem eq_criticalLaminarSpeed_of_dispersion_eq_one {s : ℝ}
    (hs_gt : laminarSpeedThreshold (vorticityPrimitive ω) < s)
    (hs_eq : laminarDispersionIntegral (vorticityPrimitive ω) s = 1) : s = criticalLaminarSpeed ω :=
  (existsUnique_criticalLaminarSpeed hω).unique ⟨hs_gt, hs_eq⟩
    ⟨laminarSpeedThreshold_lt_criticalLaminarSpeed hω,
      laminarDispersionIntegral_criticalLaminarSpeed hω⟩

/-- Right-hand limit $\lim_{s \to s_0(\Omega)^+} R(s) = R_0(\omega)$ in `EReal`. -/
theorem tendsto_laminarBernoulli_nhdsGT_thresholdBernoulli :
    Tendsto (fun s ↦ (laminarBernoulli (vorticityPrimitive ω) s : EReal))
      (𝓝[>] (laminarSpeedThreshold (vorticityPrimitive ω))) (𝓝 (thresholdBernoulli ω)) := by
  let a : ℝ := (laminarSpeedThreshold (vorticityPrimitive ω)) ^ 2 / 2 - vorticityPrimitive ω 1
  refine ((EReal.continuousAt_add (p := ((a : EReal), laminarThresholdDepth (vorticityPrimitive ω)))
      (Or.inl (EReal.coe_ne_top a)) (Or.inl (EReal.coe_ne_bot a))).tendsto.comp
    ((EReal.tendsto_coe.mpr ((show Continuous fun s : ℝ ↦ s ^ 2 / 2 - vorticityPrimitive ω 1 by
      fun_prop).continuousAt.tendsto.mono_left nhdsWithin_le_nhds)).prodMk_nhds
      (tendsto_laminarDepth_nhdsGT_laminarThresholdDepth
        (continuousOn_vorticityPrimitive_Icc hω)))).congr fun s ↦ by
    dsimp only [Function.comp_def]; rw [← EReal.coe_add, ← laminarBernoulli_apply]

private lemma laminarBernoulli_lt_thresholdBernoulli {s : ℝ}
    (hs_gt : laminarSpeedThreshold (vorticityPrimitive ω) < s)
    (hs_le : s ≤ criticalLaminarSpeed ω) :
    (laminarBernoulli (vorticityPrimitive ω) s : EReal) < thresholdBernoulli ω := by
  have hanti := laminarBernoulli_strictAntiOn_Ioc (continuousOn_vorticityPrimitive_Icc hω)
    (laminarDispersionIntegral_criticalLaminarSpeed hω)
  let m := (laminarSpeedThreshold (vorticityPrimitive ω) + s) / 2
  have hm : laminarSpeedThreshold (vorticityPrimitive ω) < m ∧ m < s :=
    ⟨by dsimp [m]; linarith, by dsimp [m]; linarith⟩
  refine (EReal.coe_lt_coe_iff.mpr (hanti ⟨hm.1, hm.2.le.trans hs_le⟩ ⟨hs_gt, hs_le⟩ hm.2)
    ).trans_le (ge_of_tendsto (tendsto_laminarBernoulli_nhdsGT_thresholdBernoulli hω) ?_)
  filter_upwards [Ioo_mem_nhdsGT hm.1] with x hx using EReal.coe_le_coe_iff.mpr (hanti.antitoneOn
    ⟨hx.1, hx.2.le.trans (hm.2.le.trans hs_le)⟩ ⟨hm.1, hm.2.le.trans hs_le⟩ hx.2.le)

/-- Non-emptiness $R_c(\omega) < R_0(\omega)$ for continuous $\omega$ on $[0, 1]$. -/
theorem criticalBernoulli_lt_thresholdBernoulli :
    (criticalBernoulli ω : EReal) < thresholdBernoulli ω :=
  laminarBernoulli_lt_thresholdBernoulli hω
    (laminarSpeedThreshold_lt_criticalLaminarSpeed hω) le_rfl
end CriticalContinuous
/-- Irrotational critical speed $s_c(0) = 1$. -/
@[simp, grind =] theorem criticalLaminarSpeed_zero : criticalLaminarSpeed (fun _ ↦ 0) = 1 :=
  (eq_criticalLaminarSpeed_of_dispersion_eq_one continuousOn_const
    (by simp [vorticityPrimitive_zero_eq]) (by simp [vorticityPrimitive_zero_eq])).symm

/-- Irrotational critical Bernoulli constant $R_c(0) = 3 / 2$. -/
@[simp, grind =] theorem criticalBernoulli_zero : criticalBernoulli (fun _ ↦ 0) = 3 / 2 := by
  rw [criticalBernoulli_def, criticalLaminarSpeed_zero, vorticityPrimitive_zero_eq,
    laminarBernoulli_zero zero_lt_one]; norm_num

/-- Irrotational threshold Bernoulli constant $R_0(0) = \top$. -/
@[simp, grind =] theorem thresholdBernoulli_zero : thresholdBernoulli (fun _ ↦ 0) = ⊤ := by
  simp [thresholdBernoulli_def, vorticityPrimitive_zero_eq]

/-! ### Conjugate laminar triples, canonical speeds/depths/flow forces, and witnesses -/
/-- Uniqueness of conjugate laminar triples $(s_-, s_c, s_+)$ for continuous $\Omega$. -/
theorem IsConjugateLaminarTriple.eq_of_continuousOn {Ω : ℝ → ℝ}
    (hΩ : ContinuousOn Ω (Icc (0 : ℝ) 1)) {r sMinus₁ sCrit₁ sPlus₁ sMinus₂ sCrit₂ sPlus₂ : ℝ}
    (h₁ : IsConjugateLaminarTriple Ω r sMinus₁ sCrit₁ sPlus₁)
    (h₂ : IsConjugateLaminarTriple Ω r sMinus₂ sCrit₂ sPlus₂) :
    sMinus₁ = sMinus₂ ∧ sCrit₁ = sCrit₂ ∧ sPlus₁ = sPlus₂ := by
  have hs₁ := (isAdmissibleLaminarSpeed_iff_gt_laminarSpeedThreshold hΩ sMinus₁).mp h₁.2.2.1
  have hs₂ := (isAdmissibleLaminarSpeed_iff_gt_laminarSpeedThreshold hΩ sMinus₂).mp h₂.2.2.1
  have hcrit : sCrit₁ = sCrit₂ := (laminarDispersionIntegral_strictAntiOn hΩ).injOn
    (hs₁.trans h₁.1) (hs₂.trans h₂.1) (h₁.2.2.2.1.trans h₂.2.2.2.1.symm)
  exact ⟨(laminarBernoulli_strictAntiOn_Ioc hΩ h₁.2.2.2.1).injOn
      ⟨hs₁, h₁.1.le⟩ ⟨hs₂, (hcrit ▸ h₂.1).le⟩ (h₁.2.2.2.2.1.trans h₂.2.2.2.2.1.symm), hcrit,
    (laminarBernoulli_strictMonoOn_Ici hΩ h₁.admissible_sCrit h₁.2.2.2.1).injOn
      h₁.2.1.le (hcrit ▸ h₂.2.1).le (h₁.2.2.2.2.2.trans h₂.2.2.2.2.2.symm)⟩

/-- Sharp existence and uniqueness of conjugate laminar triples: unique iff $R_c < r < R_0$. -/
theorem existsUnique_isConjugateLaminarTriple_iff (hω : ContinuousOn ω (Icc (0 : ℝ) 1)) (r : ℝ) :
    (∃! t : ℝ × ℝ × ℝ, IsConjugateLaminarTriple (vorticityPrimitive ω) r t.1 t.2.1 t.2.2) ↔
      (criticalBernoulli ω : EReal) < (r : EReal) ∧ (r : EReal) < thresholdBernoulli ω := by
  set Ω := vorticityPrimitive ω; have hΩ := continuousOn_vorticityPrimitive_Icc hω
  have hsc_gt := laminarSpeedThreshold_lt_criticalLaminarSpeed hω
  have hsc_disp := laminarDispersionIntegral_criticalLaminarSpeed hω
  refine ⟨fun ⟨⟨sM, _, _⟩, hc, _⟩ ↦ ?_, fun ⟨hrc_E, hr0_E⟩ ↦ ?_⟩
  · have hm_gt := (isAdmissibleLaminarSpeed_iff_gt_laminarSpeedThreshold hΩ sM).mp hc.2.2.1
    have hsc_eq := eq_criticalLaminarSpeed_of_dispersion_eq_one hω (hm_gt.trans hc.1) hc.2.2.2.1
    exact ⟨EReal.coe_lt_coe_iff.mpr <| hc.2.2.2.2.1 ▸ laminarBernoulli_strictAntiOn_Ioc hΩ hsc_disp
        ⟨hm_gt, (hsc_eq ▸ hc.1).le⟩ ⟨hsc_gt, le_rfl⟩ (hsc_eq ▸ hc.1),
      hc.2.2.2.2.1 ▸ laminarBernoulli_lt_thresholdBernoulli hω hm_gt (hsc_eq ▸ hc.1).le⟩
  · have hrc : laminarBernoulli Ω (criticalLaminarSpeed ω) < r := EReal.coe_lt_coe_iff.mp hrc_E
    have hcont : ∀ {a b : ℝ}, laminarSpeedThreshold Ω < a →
        ContinuousOn (laminarBernoulli Ω) (Icc a b) := fun ha _ hs ↦
      (hasDerivAt_laminarBernoulli hΩ (admOfGt hΩ (ha.trans_le hs.1))
        ).continuousAt.continuousWithinAt
    obtain ⟨s₁, hs₁_r, hs₁_gt, hs₁_lt⟩ := (((tendsto_laminarBernoulli_nhdsGT_thresholdBernoulli
      hω).eventually (lt_mem_nhds hr0_E) |>.mono fun _ ↦ EReal.coe_lt_coe_iff.mp).and
        (Ioo_mem_nhdsGT hsc_gt)).exists
    obtain ⟨sM, hm_mem, hm_eq⟩ :=
      intermediate_value_Icc' hs₁_lt.le (hcont hs₁_gt) ⟨hrc.le, hs₁_r.le⟩
    obtain ⟨s₂, _, hs₂_r⟩ := ((eventually_ge_atTop (criticalLaminarSpeed ω + 1)).and
      ((tendsto_laminarBernoulli_atTop hΩ).eventually_gt_atTop r)).exists
    obtain ⟨sP, hp_mem, hp_eq⟩ := intermediate_value_Icc
      (by linarith : criticalLaminarSpeed ω ≤ s₂) (hcont hsc_gt) ⟨hrc.le, hs₂_r.le⟩
    have hc : IsConjugateLaminarTriple Ω r sM (criticalLaminarSpeed ω) sP :=
      ⟨lt_of_le_of_ne hm_mem.2 fun h ↦ hrc.ne (h ▸ hm_eq),
       lt_of_le_of_ne hp_mem.1 fun h ↦ hrc.ne (h.symm ▸ hp_eq),
       admOfGt hΩ (hs₁_gt.trans_le hm_mem.1), hsc_disp, hm_eq, hp_eq⟩
    exact ⟨(sM, criticalLaminarSpeed ω, sP), hc, fun ⟨_, _, _⟩ ht ↦
      let ⟨ha, hb, hc'⟩ := ht.eq_of_continuousOn hΩ hc; Prod.ext ha (Prod.ext hb hc')⟩

/-- Canonical subcritical conjugate bottom speed $s_-(r)$ (0 when no triple exists). -/
def subcriticalSpeed (ω : ℝ → ℝ) (r : ℝ) : ℝ := by
  classical exact if h : ∃ t : ℝ × ℝ × ℝ,
    IsConjugateLaminarTriple (vorticityPrimitive ω) r t.1 t.2.1 t.2.2 then h.choose.1 else 0

lemma subcriticalSpeed_def (ω : ℝ → ℝ) (r : ℝ) : subcriticalSpeed ω r = by
  classical exact if h : ∃ t : ℝ × ℝ × ℝ,
    IsConjugateLaminarTriple (vorticityPrimitive ω) r t.1 t.2.1 t.2.2 then h.choose.1 else 0 := rfl

/-- Canonical supercritical conjugate bottom speed $s_+(r)$ (0 when no triple exists). -/
def supercriticalSpeed (ω : ℝ → ℝ) (r : ℝ) : ℝ := by
  classical exact if h : ∃ t : ℝ × ℝ × ℝ,
    IsConjugateLaminarTriple (vorticityPrimitive ω) r t.1 t.2.1 t.2.2 then h.choose.2.2 else 0

lemma supercriticalSpeed_def (ω : ℝ → ℝ) (r : ℝ) : supercriticalSpeed ω r = by
  classical exact if h : ∃ t : ℝ × ℝ × ℝ,
    IsConjugateLaminarTriple (vorticityPrimitive ω) r t.1 t.2.1 t.2.2
      then h.choose.2.2 else 0 := rfl

/-- Canonical supercritical conjugate depth $d_-(r) = d(s_+(r))$. -/
def supercriticalDepth (ω : ℝ → ℝ) (r : ℝ) : ℝ :=
  laminarDepth (vorticityPrimitive ω) (supercriticalSpeed ω r)

lemma supercriticalDepth_def (ω : ℝ → ℝ) (r : ℝ) :
    supercriticalDepth ω r = laminarDepth (vorticityPrimitive ω) (supercriticalSpeed ω r) := rfl

/-- Canonical subcritical conjugate depth $d_+(r) = d(s_-(r))$. -/
def subcriticalDepth (ω : ℝ → ℝ) (r : ℝ) : ℝ :=
  laminarDepth (vorticityPrimitive ω) (subcriticalSpeed ω r)

lemma subcriticalDepth_def (ω : ℝ → ℝ) (r : ℝ) :
    subcriticalDepth ω r = laminarDepth (vorticityPrimitive ω) (subcriticalSpeed ω r) := rfl

/-- Canonical supercritical conjugate flow-force constant $\mathcal{S}_-(r) = \sigma(s_+(r); r)$. -/
def supercriticalFlowForce (ω : ℝ → ℝ) (r : ℝ) : ℝ :=
  laminarAuxSigma (vorticityPrimitive ω) r (supercriticalSpeed ω r)

lemma supercriticalFlowForce_def (ω : ℝ → ℝ) (r : ℝ) : supercriticalFlowForce ω r =
    laminarAuxSigma (vorticityPrimitive ω) r (supercriticalSpeed ω r) := rfl

/-- Canonical subcritical conjugate flow-force constant $\mathcal{S}_+(r) = \sigma(s_-(r); r)$. -/
def subcriticalFlowForce (ω : ℝ → ℝ) (r : ℝ) : ℝ :=
  laminarAuxSigma (vorticityPrimitive ω) r (subcriticalSpeed ω r)

lemma subcriticalFlowForce_def (ω : ℝ → ℝ) (r : ℝ) : subcriticalFlowForce ω r =
    laminarAuxSigma (vorticityPrimitive ω) r (subcriticalSpeed ω r) := rfl
section CanonicalContinuous
variable (hω : ContinuousOn ω (Icc (0 : ℝ) 1))
include hω
/-- Identification of canonical speeds from any `IsConjugateLaminarTriple` witness. -/
theorem IsConjugateLaminarTriple.canonical_speeds_eq {r sMinus sCrit sPlus : ℝ}
    (hc : IsConjugateLaminarTriple (vorticityPrimitive ω) r sMinus sCrit sPlus) :
    subcriticalSpeed ω r = sMinus ∧ criticalLaminarSpeed ω = sCrit ∧
      supercriticalSpeed ω r = sPlus := by
  have hΩ := continuousOn_vorticityPrimitive_Icc hω
  have hex : ∃ t : ℝ × ℝ × ℝ,
      IsConjugateLaminarTriple (vorticityPrimitive ω) r t.1 t.2.1 t.2.2 := ⟨(_, _, _), hc⟩
  classical obtain ⟨hm, _, hp⟩ := hex.choose_spec.eq_of_continuousOn hΩ hc
  exact ⟨by simp only [subcriticalSpeed_def, hex, ↓reduceDIte]; exact hm,
    (eq_criticalLaminarSpeed_of_dispersion_eq_one hω
      (((isAdmissibleLaminarSpeed_iff_gt_laminarSpeedThreshold hΩ sMinus).mp hc.2.2.1).trans hc.1)
      hc.2.2.2.1).symm, by simp only [supercriticalSpeed_def, hex, ↓reduceDIte]; exact hp⟩

/-- Canonical triple satisfies `IsConjugateLaminarTriple` whenever $R_c < r < R_0$. -/
theorem isConjugateLaminarTriple_canonical {r : ℝ}
    (hrc : (criticalBernoulli ω : EReal) < (r : EReal)) (hr0 : (r : EReal) < thresholdBernoulli ω) :
    IsConjugateLaminarTriple (vorticityPrimitive ω) r
      (subcriticalSpeed ω r) (criticalLaminarSpeed ω) (supercriticalSpeed ω r) := by
  obtain ⟨⟨_, _, _⟩, hc, _⟩ := (existsUnique_isConjugateLaminarTriple_iff hω r).mpr ⟨hrc, hr0⟩
  obtain ⟨h1, h2, h3⟩ := hc.canonical_speeds_eq hω; rwa [h1, h2, h3]

/-- Strict depth ordering $d_-(r) < d_+(r)$ between conjugate laminar depths. -/
theorem supercriticalDepth_lt_subcriticalDepth {r : ℝ}
    (hrc : (criticalBernoulli ω : EReal) < (r : EReal)) (hr0 : (r : EReal) < thresholdBernoulli ω) :
    supercriticalDepth ω r < subcriticalDepth ω r :=
  let hc := isConjugateLaminarTriple_canonical hω hrc hr0
  laminarDepth_strictAnti (continuousOn_vorticityPrimitive_Icc hω) hc.2.2.1 (hc.1.trans hc.2.1)

/-- Strict flow-force gap $\mathcal{S}_-(r) < \mathcal{S}_+(r)$ between conjugate flow forces. -/
theorem supercriticalFlowForce_lt_subcriticalFlowForce {r : ℝ}
    (hrc : (criticalBernoulli ω : EReal) < (r : EReal)) (hr0 : (r : EReal) < thresholdBernoulli ω) :
    supercriticalFlowForce ω r < subcriticalFlowForce ω r :=
  (isConjugateLaminarTriple_canonical hω hrc hr0).laminarAuxSigma_sPlus_lt_sMinus
    (continuousOn_vorticityPrimitive_Icc hω)
end CanonicalContinuous
/-- Explicit irrotational conjugate speed `irrotationalConjugateSpeed 2 = √2 - 1`. -/
theorem irrotationalConjugateSpeed_two : irrotationalConjugateSpeed 2 = Real.sqrt 2 - 1 := by
  rw [irrotationalConjugateSpeed_apply, show (2 : ℝ) ^ 4 + 8 * 2 = 4 ^ 2 * 2 by norm_num,
    Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num)]; ring

/-- Concrete irrotational witness at $\omega \equiv 0$, $r = 5 / 2$: $(\sqrt{2} - 1, 1, 2)$. -/
theorem isConjugateLaminarTriple_irrotational_five_halves :
    IsConjugateLaminarTriple (vorticityPrimitive (fun _ ↦ 0)) (5 / 2) (Real.sqrt 2 - 1) 1 2 := by
  have hR2 : laminarBernoulli (fun _ ↦ 0) 2 = 5 / 2 := by
    rw [laminarBernoulli_zero (by norm_num : (0 : ℝ) < 2)]; norm_num
  simpa only [vorticityPrimitive_zero_eq, hR2, irrotationalConjugateSpeed_two] using
    isConjugateLaminarTriple_irrotational (s := 2) (by norm_num : (1 : ℝ) < 2)

/-- Canonical irrotational conjugate speeds at $r = 5 / 2$: $s_- = \sqrt{2} - 1$, $s_+ = 2$. -/
theorem canonical_speeds_zero_five_halves : subcriticalSpeed (fun _ ↦ 0) (5 / 2) = Real.sqrt 2 - 1 ∧
    supercriticalSpeed (fun _ ↦ 0) (5 / 2) = 2 :=
  let ⟨h1, _, h3⟩ := isConjugateLaminarTriple_irrotational_five_halves.canonical_speeds_eq
    continuousOn_const; ⟨h1, h3⟩

/-! ### Auxiliary functions `σ` and `κ` (monotonicity, derivatives, and coercivity) -/
section AuxiliarySigmaAndKappa
variable {r sMinus sCrit sPlus : ℝ}
/-- Auxiliary potential $\kappa(r, S, s) = 2(S - \sigma(s; r)) - (r - R(s))^2$. -/
def laminarAuxKappa (Ω : ℝ → ℝ) (r S s : ℝ) : ℝ :=
  2 * (S - laminarAuxSigma Ω r s) - (r - laminarBernoulli Ω s) ^ 2

lemma laminarAuxKappa_def (Ω : ℝ → ℝ) (r S : ℝ) : laminarAuxKappa Ω r S =
    fun s ↦ 2 * (S - laminarAuxSigma Ω r s) - (r - laminarBernoulli Ω s) ^ 2 := rfl

@[simp, grind =] lemma laminarAuxKappa_apply (Ω : ℝ → ℝ) (r S s : ℝ) : laminarAuxKappa Ω r S s =
    2 * (S - laminarAuxSigma Ω r s) - (r - laminarBernoulli Ω s) ^ 2 := rfl

/-- Evaluation $\kappa(r, S, s_-) = 2(S - \sigma(s_-; r))$ at the subcritical conjugate speed. -/
theorem IsConjugateLaminarTriple.laminarAuxKappa_sMinus
    (hc : IsConjugateLaminarTriple Ω r sMinus sCrit sPlus) (S : ℝ) :
    laminarAuxKappa Ω r S sMinus = 2 * (S - laminarAuxSigma Ω r sMinus) := by
  rw [laminarAuxKappa_apply, hc.2.2.2.2.1]; ring

/-- Evaluation $\kappa(r, S, s_+) = 2(S - \sigma(s_+; r))$ at the supercritical conjugate speed. -/
theorem IsConjugateLaminarTriple.laminarAuxKappa_sPlus
    (hc : IsConjugateLaminarTriple Ω r sMinus sCrit sPlus) (S : ℝ) :
    laminarAuxKappa Ω r S sPlus = 2 * (S - laminarAuxSigma Ω r sPlus) := by
  rw [laminarAuxKappa_apply, hc.2.2.2.2.2]; ring
variable (hΩ : ContinuousOn Ω (Icc (0 : ℝ) 1))
include hΩ
/-- Coercive limit $\lim_{s \to +\infty} \sigma(s; r) = +\infty$ via integrand lower bound. -/
theorem tendsto_laminarAuxSigma_atTop (r : ℝ) : Tendsto (laminarAuxSigma Ω r) atTop atTop := by
  obtain ⟨M, hM_nn, hM, hev⟩ := eventually_admissible_and_bound_atTop hΩ
  refine tendsto_atTop_mono' atTop ?_ (((Real.tendsto_sqrt_atTop.comp ((tendsto_pow_atTop
    two_ne_zero).atTop_add tendsto_const_nhds)).atTop_mul_const (by norm_num)).atTop_add
      tendsto_const_nhds : Tendsto
    (fun s : ℝ ↦ Real.sqrt (s ^ 2 + -(2 * M)) * 2⁻¹ + -(1 + 2 * M + |r|)) atTop atTop)
  filter_upwards [hev] with s ⟨hadm, hsq⟩
  have hHp := continuousOn_laminarDerivProfile hΩ hadm
  have hHp_le : ∀ q ∈ Icc (0 : ℝ) 1, laminarDerivProfile Ω s q ≤ 1 := fun q hq ↦
    laminarDerivProfile_apply Ω s q ▸ inv_le_one_of_one_le₀ (Real.one_le_sqrt.mpr
      (by rw [laminarRadicand_apply]; linarith [(le_abs_self (Ω q)).trans (hM q hq)]))
  have hint : ContinuousOn (laminarAuxSigmaIntegrand Ω r s) (Icc (0 : ℝ) 1) :=
    (((((continuousOn_const.div (continuousOn_const.mul (hHp.pow 2)) fun _ hp ↦ mul_ne_zero
      two_ne_zero (pow_ne_zero 2 (laminarDerivProfile_pos (hadm.radicand_pos hp)).ne')).sub
      (continuousOn_laminarHeightProfile hΩ hadm)).sub hΩ).add continuousOn_const).add
      continuousOn_const).mul hHp
  rw [laminarAuxSigma_apply]
  simpa [intervalIntegral.integral_const] using integral_mono_on (μ := volume) zero_le_one
    (intervalIntegrable_const (c := Real.sqrt (s ^ 2 + -(2 * M)) * 2⁻¹ + -(1 + 2 * M + |r|)))
    (hint.intervalIntegrable_of_Icc zero_le_one) fun p hp ↦ by
      have hrad := hadm.radicand_pos hp
      have hle : laminarHeightProfile Ω s p ≤ p := by
        rw [laminarHeightProfile_apply]
        simpa [intervalIntegral.integral_const] using integral_mono_on (μ := volume) hp.1
          ((hHp.mono (Icc_subset_Icc_right hp.2)).intervalIntegrable_of_Icc hp.1)
          intervalIntegrable_const fun q hq ↦ hHp_le q (Icc_subset_Icc_right hp.2 hq)
      have hsplit : laminarAuxSigmaIntegrand Ω r s p = Real.sqrt (laminarRadicand Ω s p) / 2 +
          (-laminarHeightProfile Ω s p - Ω p + Ω 1 + r) * laminarDerivProfile Ω s p := by
        rw [laminarAuxSigmaIntegrand_apply, laminarDerivProfile_apply]
        field_simp [(Real.sqrt_pos.mpr hrad).ne']; ring
      rw [hsplit]
      nlinarith [Real.sqrt_le_sqrt (show s ^ 2 + -(2 * M) ≤ laminarRadicand Ω s p by
          rw [laminarRadicand_apply]; linarith [(le_abs_self (Ω p)).trans (hM p hp)]),
        laminarDerivProfile_pos hrad, hHp_le p hp, hle, hp.2, (le_abs_self (Ω p)).trans (hM p hp),
        neg_le_of_abs_le (hM 1 (right_mem_Icc.mpr zero_le_one)), neg_abs_le r, hM_nn, abs_nonneg r]

/-- Exact speed derivative $\partial_s \kappa(r, S, s) = 2 s (r - R(s))$ at admissible $s$. -/
theorem hasDerivAt_laminarAuxKappa (r S : ℝ) {s : ℝ} (hs : IsAdmissibleLaminarSpeed Ω s) :
    HasDerivAt (laminarAuxKappa Ω r S) (2 * s * (r - laminarBernoulli Ω s)) s :=
  (((((hasDerivAt_const s S).sub (hasDerivAt_laminarAuxSigma hΩ r hs)).const_mul 2).sub
    (((hasDerivAt_const s r).sub (hasDerivAt_laminarBernoulli hΩ hs)).pow 2))).congr_deriv
      (by simp only [Pi.sub_apply]; ring)

/-- Strict anti-monotonicity of $\kappa(r, S, \cdot)$ on convex admissible sets with $r < R(s)$. -/
theorem laminarAuxKappa_strictAntiOn_of_gt_bernoulli (S : ℝ) {D : Set ℝ} (hD : Convex ℝ D)
    (hadm : ∀ s ∈ D, IsAdmissibleLaminarSpeed Ω s)
    (hbern : ∀ s ∈ interior D, r < laminarBernoulli Ω s) : StrictAntiOn (laminarAuxKappa Ω r S) D :=
  strictAntiOn_of_deriv_neg hD
    (fun s hs ↦ (hasDerivAt_laminarAuxKappa hΩ r S (hadm s hs)).continuousAt.continuousWithinAt)
    fun s hs ↦ by
      rw [(hasDerivAt_laminarAuxKappa hΩ r S (hadm s (interior_subset hs))).deriv]
      nlinarith [(hadm s (interior_subset hs)).pos, hbern s hs]

/-- Strict monotonicity of $\kappa(r, S, \cdot)$ on convex admissible sets with $R(s) < r$. -/
theorem laminarAuxKappa_strictMonoOn_of_bernoulli_lt (S : ℝ) {D : Set ℝ} (hD : Convex ℝ D)
    (hadm : ∀ s ∈ D, IsAdmissibleLaminarSpeed Ω s)
    (hbern : ∀ s ∈ interior D, laminarBernoulli Ω s < r) : StrictMonoOn (laminarAuxKappa Ω r S) D :=
  strictMonoOn_of_deriv_pos hD
    (fun s hs ↦ (hasDerivAt_laminarAuxKappa hΩ r S (hadm s hs)).continuousAt.continuousWithinAt)
    fun s hs ↦ by
      rw [(hasDerivAt_laminarAuxKappa hΩ r S (hadm s (interior_subset hs))).deriv]
      nlinarith [(hadm s (interior_subset hs)).pos, hbern s hs]

/-- Coercive limit $\lim_{s \to +\infty} \kappa(r, S, s) = -\infty$. -/
theorem tendsto_laminarAuxKappa_atTop (r S : ℝ) : Tendsto (laminarAuxKappa Ω r S) atTop atBot :=
  tendsto_atBot_mono (fun s ↦ by
      rw [laminarAuxKappa_apply]; linarith [sq_nonneg (r - laminarBernoulli Ω s)])
    (((tendsto_const_nhds (x := S)).add_atBot (tendsto_neg_atTop_atBot.comp
      (tendsto_laminarAuxSigma_atTop hΩ r))).const_mul_atBot zero_lt_two :
      Tendsto (fun s ↦ 2 * (S + -laminarAuxSigma Ω r s)) atTop atBot)

/-- Strict monotonicity of $s \mapsto \sigma(s; r)$ on $(s_0(\Omega), s_-]$. -/
theorem laminarAuxSigma_strictMonoOn_Ioc_sMinus
    (hc : IsConjugateLaminarTriple Ω r sMinus sCrit sPlus) :
    StrictMonoOn (laminarAuxSigma Ω r) (Ioc (laminarSpeedThreshold Ω) sMinus) :=
  laminarAuxSigma_strictMonoOn_of_gt_bernoulli hΩ (convex_Ioc _ sMinus)
    (fun _ hs ↦ admOfGt hΩ hs.1) fun _ hs ↦ by
      rw [interior_Ioc] at hs; exact hc.bernoulli_gt_of_lt_sMinus hΩ (admOfGt hΩ hs.1) hs.2

/-- Strict anti-monotonicity of $s \mapsto \sigma(s; r)$ on $[s_-, s_+]$. -/
theorem laminarAuxSigma_strictAntiOn_Icc_conjugate
    (hc : IsConjugateLaminarTriple Ω r sMinus sCrit sPlus) :
    StrictAntiOn (laminarAuxSigma Ω r) (Icc sMinus sPlus) :=
  laminarAuxSigma_strictAntiOn_of_bernoulli_lt hΩ (convex_Icc sMinus sPlus)
    (fun _ hs ↦ hc.admissible_of_ge hs.1) fun _ hs ↦ by
      rw [interior_Icc] at hs; exact hc.bernoulli_lt_of_mem_Ioo hΩ hs

/-- Strict monotonicity of $s \mapsto \sigma(s; r)$ on $[s_+, +\infty)$. -/
theorem laminarAuxSigma_strictMonoOn_Ici_sPlus
    (hc : IsConjugateLaminarTriple Ω r sMinus sCrit sPlus) :
    StrictMonoOn (laminarAuxSigma Ω r) (Ici sPlus) :=
  laminarAuxSigma_strictMonoOn_of_gt_bernoulli hΩ (convex_Ici sPlus)
    (fun _ hs ↦ hc.admissible_sPlus.of_le hs) fun _ hs ↦ by
      rw [interior_Ici] at hs; exact hc.bernoulli_gt_of_sPlus_lt hΩ hs

/-- Strict ordering $\kappa(r, S, s_-) < \kappa(r, S, s_+)$ for any conjugate laminar triple. -/
theorem IsConjugateLaminarTriple.laminarAuxKappa_sMinus_lt_sPlus
    (hc : IsConjugateLaminarTriple Ω r sMinus sCrit sPlus) (S : ℝ) :
    laminarAuxKappa Ω r S sMinus < laminarAuxKappa Ω r S sPlus := by
  rw [hc.laminarAuxKappa_sMinus, hc.laminarAuxKappa_sPlus]
  linarith [hc.laminarAuxSigma_sPlus_lt_sMinus hΩ]

/-- Strict anti-monotonicity of $s \mapsto \kappa(r, S, s)$ on $(s_0(\Omega), s_-]$. -/
theorem laminarAuxKappa_strictAntiOn_Ioc_sMinus (S : ℝ)
    (hc : IsConjugateLaminarTriple Ω r sMinus sCrit sPlus) :
    StrictAntiOn (laminarAuxKappa Ω r S) (Ioc (laminarSpeedThreshold Ω) sMinus) :=
  laminarAuxKappa_strictAntiOn_of_gt_bernoulli hΩ S (convex_Ioc _ sMinus)
    (fun _ hs ↦ admOfGt hΩ hs.1) fun _ hs ↦ by
      rw [interior_Ioc] at hs; exact hc.bernoulli_gt_of_lt_sMinus hΩ (admOfGt hΩ hs.1) hs.2

/-- Strict monotonicity of $s \mapsto \kappa(r, S, s)$ on $[s_-, s_+]$. -/
theorem laminarAuxKappa_strictMonoOn_Icc_conjugate (S : ℝ)
    (hc : IsConjugateLaminarTriple Ω r sMinus sCrit sPlus) :
    StrictMonoOn (laminarAuxKappa Ω r S) (Icc sMinus sPlus) :=
  laminarAuxKappa_strictMonoOn_of_bernoulli_lt hΩ S (convex_Icc sMinus sPlus)
    (fun _ hs ↦ hc.admissible_of_ge hs.1) fun _ hs ↦ by
      rw [interior_Icc] at hs; exact hc.bernoulli_lt_of_mem_Ioo hΩ hs

/-- Strict monotonicity of $s \mapsto \kappa(r, S, s)$ on $[s_-, s_c]$. -/
theorem laminarAuxKappa_strictMonoOn_Icc_sMinus_sCrit (S : ℝ)
    (hc : IsConjugateLaminarTriple Ω r sMinus sCrit sPlus) :
    StrictMonoOn (laminarAuxKappa Ω r S) (Icc sMinus sCrit) :=
  (laminarAuxKappa_strictMonoOn_Icc_conjugate hΩ S hc).mono (Icc_subset_Icc_right hc.2.1.le)

/-- Strict monotonicity of $s \mapsto \kappa(r, S, s)$ on $[s_c, s_+]$. -/
theorem laminarAuxKappa_strictMonoOn_Icc_sCrit_sPlus (S : ℝ)
    (hc : IsConjugateLaminarTriple Ω r sMinus sCrit sPlus) :
    StrictMonoOn (laminarAuxKappa Ω r S) (Icc sCrit sPlus) :=
  (laminarAuxKappa_strictMonoOn_Icc_conjugate hΩ S hc).mono (Icc_subset_Icc_left hc.1.le)

/-- Strict anti-monotonicity of $s \mapsto \kappa(r, S, s)$ on $[s_+, +\infty)$. -/
theorem laminarAuxKappa_strictAntiOn_Ici_sPlus (S : ℝ)
    (hc : IsConjugateLaminarTriple Ω r sMinus sCrit sPlus) :
    StrictAntiOn (laminarAuxKappa Ω r S) (Ici sPlus) :=
  laminarAuxKappa_strictAntiOn_of_gt_bernoulli hΩ S (convex_Ici sPlus)
    (fun _ hs ↦ hc.admissible_sPlus.of_le hs) fun _ hs ↦ by
      rw [interior_Ici] at hs; exact hc.bernoulli_gt_of_sPlus_lt hΩ hs
end AuxiliarySigmaAndKappa

/-! ### Laminar stream ODE boundary-value problem and inverse stream profile -/
private lemma eq_of_hasDerivAt_zero {f : ℝ → ℝ} {y : ℝ} (hy : 0 ≤ y)
    (hc : ContinuousOn f (Icc 0 y)) (hd : ∀ τ ∈ Ioo 0 y, HasDerivAt f 0 τ) : f y = f 0 := by
  have h := integral_eq_sub_of_hasDerivAt_of_le hy hc hd intervalIntegrable_const
  rw [intervalIntegral.integral_zero] at h; linarith

/-- Laminar stream BVP on $[0, d]$: $d > 0$, $U \in C^2([0, d])$, $U(0) = 0$, $U(d) = 1$,
$U'(0) = s$, $U' > 0$ and $U'' + \omega(U) = 0$ on $[0, d]$ (within-$[0, d]$ derivatives). -/
def SatisfiesLaminarStreamBVP (ω : ℝ → ℝ) (U : ℝ → ℝ) (d s : ℝ) : Prop :=
  0 < d ∧ ContDiffOn ℝ 2 U (Icc 0 d) ∧ U 0 = 0 ∧ U d = 1 ∧ derivWithin U (Icc 0 d) 0 = s ∧
    (∀ y ∈ Icc 0 d, 0 < derivWithin U (Icc 0 d) y) ∧
    (∀ y ∈ Icc 0 d, derivWithin (derivWithin U (Icc 0 d)) (Icc 0 d) y + ω (U y) = 0)

@[simp, grind =] lemma satisfiesLaminarStreamBVP_iff (ω U : ℝ → ℝ) (d s : ℝ) :
    SatisfiesLaminarStreamBVP ω U d s ↔ 0 < d ∧ ContDiffOn ℝ 2 U (Icc 0 d) ∧ U 0 = 0 ∧ U d = 1 ∧
      derivWithin U (Icc 0 d) 0 = s ∧ (∀ y ∈ Icc 0 d, 0 < derivWithin U (Icc 0 d) y) ∧
      (∀ y ∈ Icc 0 d, derivWithin (derivWithin U (Icc 0 d)) (Icc 0 d) y + ω (U y) = 0) := Iff.rfl

/-- Explicit irrotational laminar stream witness $U(y) = s y$ on $[0, s^{-1}]$ for $s > 0$. -/
theorem satisfiesLaminarStreamBVP_irrotational {s : ℝ} (hs : 0 < s) :
    SatisfiesLaminarStreamBVP (fun _ ↦ 0) (fun y ↦ s * y) s⁻¹ s := by
  have hd : 0 < s⁻¹ := inv_pos.mpr hs; have huniq := uniqueDiffOn_Icc hd
  have hder : ∀ y ∈ Icc (0 : ℝ) s⁻¹, derivWithin (fun y' : ℝ ↦ s * y') (Icc 0 s⁻¹) y = s :=
    fun y hy ↦ (((hasDerivAt_id y).const_mul s).congr_deriv
      (mul_one s)).hasDerivWithinAt.derivWithin (huniq y hy)
  refine ⟨hd, (contDiff_const.mul contDiff_id).contDiffOn, mul_zero s, mul_inv_cancel₀ hs.ne',
    hder 0 (left_mem_Icc.mpr hd.le), fun y hy ↦ by rw [hder y hy]; exact hs, fun y hy ↦ by
      rw [((hasDerivWithinAt_const y (Icc 0 s⁻¹) s).congr hder (hder y hy)).derivWithin
        (huniq y hy), add_zero]⟩

/-- Positive non-vacuity witness for `SatisfiesLaminarStreamBVP`. -/
theorem exists_satisfiesLaminarStreamBVP :
    ∃ (ω U : ℝ → ℝ) (d s : ℝ), SatisfiesLaminarStreamBVP ω U d s :=
  ⟨fun _ ↦ 0, fun y ↦ 1 * y, 1⁻¹, 1, satisfiesLaminarStreamBVP_irrotational zero_lt_one⟩

/-- Negative witness: `SatisfiesLaminarStreamBVP` fails whenever $d \le 0$. -/
theorem not_satisfiesLaminarStreamBVP_of_le_zero {d s : ℝ} (hd : d ≤ 0) :
    ¬ SatisfiesLaminarStreamBVP ω U d s := fun h ↦ not_lt_of_ge hd h.1

/-- Negative non-tautology witness for `SatisfiesLaminarStreamBVP`. -/
theorem exists_not_satisfiesLaminarStreamBVP :
    ∃ (ω U : ℝ → ℝ) (d s : ℝ), ¬ SatisfiesLaminarStreamBVP ω U d s :=
  ⟨fun _ ↦ 0, fun _ ↦ 0, 0, 0, not_satisfiesLaminarStreamBVP_of_le_zero le_rfl⟩

/-- Strict monotonicity of any solution $U$ of `SatisfiesLaminarStreamBVP` on $[0, d]$. -/
theorem SatisfiesLaminarStreamBVP.strictMonoOn {d s : ℝ}
    (hU : SatisfiesLaminarStreamBVP ω U d s) : StrictMonoOn U (Icc 0 d) :=
  strictMonoOn_of_deriv_pos (convex_Icc 0 d) hU.2.1.continuousOn fun y hy ↦ by
    rw [interior_Icc] at hy; rw [← derivWithin_of_mem_nhds (Icc_mem_nhds hy.1 hy.2)]
    exact hU.2.2.2.2.2.1 y (Ioo_subset_Icc_self hy)

/-- Range inclusion $U([0, d]) \subseteq [0, 1]$ for any solution of `SatisfiesLaminarStreamBVP`. -/
theorem SatisfiesLaminarStreamBVP.mapsTo {d s : ℝ}
    (hU : SatisfiesLaminarStreamBVP ω U d s) : MapsTo U (Icc 0 d) (Icc (0 : ℝ) 1) := fun _ hy ↦
  ⟨hU.2.2.1 ▸ hU.strictMonoOn.monotoneOn (left_mem_Icc.mpr hU.1.le) hy hy.1,
   hU.2.2.2.1 ▸ hU.strictMonoOn.monotoneOn hy (right_mem_Icc.mpr hU.1.le) hy.2⟩

private lemma SatisfiesLaminarStreamBVP.image_mem_Ioo {d s τ : ℝ}
    (hU : SatisfiesLaminarStreamBVP ω U d s) (hτ : τ ∈ Ioo 0 d) : U τ ∈ Ioo (0 : ℝ) 1 :=
  ⟨hU.2.2.1 ▸ hU.strictMonoOn (left_mem_Icc.mpr hU.1.le) (Ioo_subset_Icc_self hτ) hτ.1,
   hU.2.2.2.1 ▸ hU.strictMonoOn (Ioo_subset_Icc_self hτ) (right_mem_Icc.mpr hU.1.le) hτ.2⟩

/-- First integral $(U'(y))^2 = s^2 - 2\Omega(U(y))$ on $[0, d]$ for continuous $\omega$. -/
theorem sq_derivWithin_eq_laminarRadicand_of_satisfiesLaminarStreamBVP {d s : ℝ}
    (hω : ContinuousOn ω (Icc (0 : ℝ) 1)) (hU : SatisfiesLaminarStreamBVP ω U d s)
    {y : ℝ} (hy : y ∈ Icc 0 d) :
    (derivWithin U (Icc 0 d) y) ^ 2 = laminarRadicand (vorticityPrimitive ω) s (U y) := by
  have hc1 := ((contDiffOn_succ_iff_derivWithin (n := 1) (uniqueDiffOn_Icc hU.1)).mp hU.2.1).2.2
  have hEq := eq_of_hasDerivAt_zero (f := fun τ ↦ (derivWithin U (Icc 0 d) τ) ^ 2 +
      2 * vorticityPrimitive ω (U τ)) hy.1 (((hc1.continuousOn.pow 2).add (continuousOn_const.mul
      ((continuousOn_vorticityPrimitive_Icc hω).comp hU.2.1.continuousOn hU.mapsTo))).mono
      (Icc_subset_Icc_right hy.2)) fun τ hτ ↦ by
    have hτd : τ ∈ Ioo 0 d := ⟨hτ.1, hτ.2.trans_le hy.2⟩; have hτc := Ioo_subset_Icc_self hτd
    have hUτ := hU.image_mem_Ioo hτd; have hnhds := Icc_mem_nhds hτd.1 hτd.2
    exact (((hc1.differentiableOn (by simp) τ hτc).hasDerivWithinAt.hasDerivAt hnhds |>.pow 2).add
      ((((hasDerivWithinAt_vorticityPrimitive_Icc hω (Ioo_subset_Icc_self hUτ)).hasDerivAt
        (Icc_mem_nhds hUτ.1 hUτ.2)).comp τ ((hU.2.1.differentiableOn (by simp) τ
        hτc).hasDerivWithinAt.hasDerivAt hnhds)).const_mul 2)).congr_deriv
      (by linear_combination 2 * derivWithin U (Icc 0 d) τ * hU.2.2.2.2.2.2 τ hτc)
  simp only [hU.2.2.1, hU.2.2.2.2.1, vorticityPrimitive_zero, mul_zero, add_zero] at hEq
  rw [laminarRadicand_apply]; linarith

/-- Necessity of admissibility $s > s_0(\Omega)$ for any solution of `SatisfiesLaminarStreamBVP`. -/
theorem isAdmissibleLaminarSpeed_of_satisfiesLaminarStreamBVP {d s : ℝ}
    (hω : ContinuousOn ω (Icc (0 : ℝ) 1)) (hU : SatisfiesLaminarStreamBVP ω U d s) :
    IsAdmissibleLaminarSpeed (vorticityPrimitive ω) s := by
  refine ⟨hU.2.2.2.2.1 ▸ hU.2.2.2.2.2.1 0 (left_mem_Icc.mpr hU.1.le), fun p hp ↦ ?_⟩
  obtain ⟨y, hy, rfl⟩ := (hU.2.2.1 ▸ hU.2.2.2.1 ▸
    intermediate_value_Icc hU.1.le hU.2.1.continuousOn) hp
  exact (sq_derivWithin_eq_laminarRadicand_of_satisfiesLaminarStreamBVP hω hU hy).symm ▸
    sq_pos_of_pos (hU.2.2.2.2.2.1 y hy)

/-- Inverse identity $H(U(y); s) = y$ on $[0, d]$ for solutions of `SatisfiesLaminarStreamBVP`. -/
theorem laminarHeightProfile_comp_eq_of_satisfiesLaminarStreamBVP {d s : ℝ}
    (hω : ContinuousOn ω (Icc (0 : ℝ) 1)) (hU : SatisfiesLaminarStreamBVP ω U d s)
    {y : ℝ} (hy : y ∈ Icc 0 d) : laminarHeightProfile (vorticityPrimitive ω) s (U y) = y := by
  have hΩ := continuousOn_vorticityPrimitive_Icc hω
  have hadm := isAdmissibleLaminarSpeed_of_satisfiesLaminarStreamBVP hω hU
  have hEq := eq_of_hasDerivAt_zero (f := fun τ ↦ laminarHeightProfile (vorticityPrimitive ω) s
      (U τ) - τ) hy.1 ((((continuousOn_laminarHeightProfile hΩ hadm).comp hU.2.1.continuousOn
      hU.mapsTo).sub continuousOn_id).mono (Icc_subset_Icc_right hy.2)) fun τ hτ ↦ by
    have hτd : τ ∈ Ioo 0 d := ⟨hτ.1, hτ.2.trans_le hy.2⟩; have hτc := Ioo_subset_Icc_self hτd
    have hUτ := hU.image_mem_Ioo hτd
    refine ((((hasDerivWithinAt_laminarHeightProfile hΩ hadm (Ioo_subset_Icc_self hUτ)).hasDerivAt
      (Icc_mem_nhds hUτ.1 hUτ.2)).comp τ ((hU.2.1.differentiableOn (by simp) τ
      hτc).hasDerivWithinAt.hasDerivAt (Icc_mem_nhds hτd.1 hτd.2))).sub
      (hasDerivAt_id τ)).congr_deriv ?_
    rw [laminarDerivProfile_apply, ← Real.sqrt_sq (hU.2.2.2.2.2.1 τ hτc).le,
      sq_derivWithin_eq_laminarRadicand_of_satisfiesLaminarStreamBVP hω hU hτc,
      inv_mul_cancel₀ (Real.sqrt_pos.mpr (hadm.radicand_pos (hU.mapsTo hτc))).ne', sub_self]
  simp only [hU.2.2.1, laminarHeightProfile_zero, sub_zero] at hEq; linarith

/-- Depth uniqueness: any solution $U$ of `SatisfiesLaminarStreamBVP ω U d s` has $d = d(s)$. -/
theorem eq_laminarDepth_of_satisfiesLaminarStreamBVP {d s : ℝ}
    (hω : ContinuousOn ω (Icc (0 : ℝ) 1)) (hU : SatisfiesLaminarStreamBVP ω U d s) :
    d = laminarDepth (vorticityPrimitive ω) s := by
  simpa [hU.2.2.2.1, laminarHeightProfile_one] using
    (laminarHeightProfile_comp_eq_of_satisfiesLaminarStreamBVP hω hU
      (right_mem_Icc.mpr hU.1.le)).symm

/-- Canonical stream profile $U(y; s)$, inverse of `laminarHeightProfile Ω s` on $[0, 1]$. -/
def laminarStreamProfile (Ω : ℝ → ℝ) (s y : ℝ) : ℝ :=
  Function.invFunOn (laminarHeightProfile Ω s) (Icc (0 : ℝ) 1) y

lemma laminarStreamProfile_def (Ω : ℝ → ℝ) (s : ℝ) :
    laminarStreamProfile Ω s = Function.invFunOn (laminarHeightProfile Ω s) (Icc (0 : ℝ) 1) := rfl

lemma laminarStreamProfile_apply (Ω : ℝ → ℝ) (s y : ℝ) : laminarStreamProfile Ω s y =
    Function.invFunOn (laminarHeightProfile Ω s) (Icc (0 : ℝ) 1) y := rfl
section StreamProfileContinuous
variable (hΩ : ContinuousOn Ω (Icc (0 : ℝ) 1))
include hΩ
/-- Bijectivity of `laminarHeightProfile Ω s` from $[0, 1]$ onto $[0, d(s)]$. -/
theorem bijOn_laminarHeightProfile {s : ℝ} (hs : IsAdmissibleLaminarSpeed Ω s) :
    BijOn (laminarHeightProfile Ω s) (Icc (0 : ℝ) 1) (Icc 0 (laminarDepth Ω s)) := by
  have hmono : StrictMonoOn (laminarHeightProfile Ω s) (Icc (0 : ℝ) 1) :=
    strictMonoOn_of_deriv_pos (convex_Icc 0 1) (continuousOn_laminarHeightProfile hΩ hs)
      fun p hp ↦ by
        rw [interior_Icc] at hp
        rw [((hasDerivWithinAt_laminarHeightProfile hΩ hs (Ioo_subset_Icc_self hp)).hasDerivAt
          (Icc_mem_nhds hp.1 hp.2)).deriv]
        exact laminarDerivProfile_pos (hs.radicand_pos (Ioo_subset_Icc_self hp))
  refine ⟨fun p hp ↦ ⟨laminarHeightProfile_zero Ω s ▸ hmono.monotoneOn (left_mem_Icc.mpr
      zero_le_one) hp hp.1, laminarHeightProfile_one Ω s ▸ hmono.monotoneOn hp
      (right_mem_Icc.mpr zero_le_one) hp.2⟩, hmono.injOn, ?_⟩
  have hiv := intermediate_value_Icc zero_le_one (continuousOn_laminarHeightProfile hΩ hs)
  rwa [laminarHeightProfile_zero, laminarHeightProfile_one] at hiv

/-- Left-inverse identity $U(H(p; s); s) = p$ for $p \in [0, 1]$. -/
@[grind =] theorem laminarStreamProfile_comp_laminarHeightProfile {s p : ℝ}
    (hs : IsAdmissibleLaminarSpeed Ω s) (hp : p ∈ Icc (0 : ℝ) 1) :
    laminarStreamProfile Ω s (laminarHeightProfile Ω s p) = p :=
  (bijOn_laminarHeightProfile hΩ hs).injOn.leftInvOn_invFunOn hp

/-- Right-inverse identity $H(U(y; s); s) = y$ for $y \in [0, d(s)]$. -/
@[grind =] theorem laminarHeightProfile_comp_laminarStreamProfile {s y : ℝ}
    (hs : IsAdmissibleLaminarSpeed Ω s) (hy : y ∈ Icc 0 (laminarDepth Ω s)) :
    laminarHeightProfile Ω s (laminarStreamProfile Ω s y) = y :=
  Function.invFunOn_eq ((bijOn_laminarHeightProfile hΩ hs).surjOn hy)

/-- Range inclusion $U([0, d(s)]; s) \subseteq [0, 1]$ of `laminarStreamProfile`. -/
theorem mapsTo_laminarStreamProfile {s : ℝ} (hs : IsAdmissibleLaminarSpeed Ω s) :
    MapsTo (laminarStreamProfile Ω s) (Icc 0 (laminarDepth Ω s)) (Icc (0 : ℝ) 1) := fun _ hy ↦
  Function.invFunOn_mem ((bijOn_laminarHeightProfile hΩ hs).surjOn hy)

/-- Bottom boundary value $U(0; s) = 0$ of `laminarStreamProfile`. -/
@[grind =] theorem laminarStreamProfile_zero {s : ℝ} (hs : IsAdmissibleLaminarSpeed Ω s) :
    laminarStreamProfile Ω s 0 = 0 := by
  simpa [laminarHeightProfile_zero] using
    laminarStreamProfile_comp_laminarHeightProfile hΩ hs (left_mem_Icc.mpr zero_le_one)

/-- Top boundary value $U(d(s); s) = 1$ of `laminarStreamProfile`. -/
@[grind =] theorem laminarStreamProfile_laminarDepth {s : ℝ} (hs : IsAdmissibleLaminarSpeed Ω s) :
    laminarStreamProfile Ω s (laminarDepth Ω s) = 1 :=
  laminarHeightProfile_one Ω s ▸
    laminarStreamProfile_comp_laminarHeightProfile hΩ hs (right_mem_Icc.mpr zero_le_one)

/-- Continuity of `laminarStreamProfile Ω s` on $[0, d(s)]$. -/
theorem continuousOn_laminarStreamProfile {s : ℝ} (hs : IsAdmissibleLaminarSpeed Ω s) :
    ContinuousOn (laminarStreamProfile Ω s) (Icc 0 (laminarDepth Ω s)) :=
  continuousOn_iff_continuous_domRestrict.mpr <| continuous_subtype_val.comp
    (show Continuous (⟨fun p ↦ ⟨laminarHeightProfile Ω s p, (bijOn_laminarHeightProfile hΩ hs
        ).mapsTo p.2⟩, fun y ↦ ⟨laminarStreamProfile Ω s y, mapsTo_laminarStreamProfile hΩ hs y.2⟩,
      fun p ↦ Subtype.ext (laminarStreamProfile_comp_laminarHeightProfile hΩ hs p.2),
      fun y ↦ Subtype.ext (laminarHeightProfile_comp_laminarStreamProfile hΩ hs y.2)⟩ :
        Icc (0 : ℝ) 1 ≃ Icc 0 (laminarDepth Ω s)) from
      (continuousOn_iff_continuous_domRestrict.mp (continuousOn_laminarHeightProfile hΩ hs)
        ).subtype_mk _).continuous_symm_of_equiv_compact_to_t2

/-- Within-$[0, d(s)]$ derivative $U'(y; s) = \sqrt{s^2 - 2\Omega(U(y; s))}$ on $[0, d(s)]$. -/
theorem hasDerivWithinAt_laminarStreamProfile {s y : ℝ} (hs : IsAdmissibleLaminarSpeed Ω s)
    (hy : y ∈ Icc 0 (laminarDepth Ω s)) :
    HasDerivWithinAt (laminarStreamProfile Ω s)
      (Real.sqrt (laminarRadicand Ω s (laminarStreamProfile Ω s y)))
      (Icc 0 (laminarDepth Ω s)) y := by
  have hmaps := mapsTo_laminarStreamProfile hΩ hs; have hp := hmaps hy
  have hR : ∀ {z}, z ∈ Icc 0 (laminarDepth Ω s) →
      laminarHeightProfile Ω s (laminarStreamProfile Ω s z) = z :=
    fun hz ↦ laminarHeightProfile_comp_laminarStreamProfile hΩ hs hz
  have hinv := ((hasDerivWithinAt_iff_tendsto_slope.mp (hasDerivWithinAt_laminarHeightProfile hΩ hs
    hp)).comp (tendsto_nhdsWithin_iff.mpr ⟨(continuousOn_laminarStreamProfile hΩ hs y hy).mono_left
      (nhdsWithin_mono _ sdiff_subset), by
        filter_upwards [self_mem_nhdsWithin] with y' (hy' : y' ∈ Icc 0 (laminarDepth Ω s) \ {y})
        exact ⟨hmaps hy'.1, fun heq ↦ hy'.2 (mem_singleton_iff.mpr <| by
          rw [← hR hy'.1, ← hR hy, mem_singleton_iff.mp heq])⟩⟩)).inv₀
      (laminarDerivProfile_pos (hs.radicand_pos hp)).ne'
  rw [hasDerivWithinAt_iff_tendsto_slope]; rw [laminarDerivProfile_apply, inv_inv] at hinv
  refine hinv.congr' ?_; filter_upwards [self_mem_nhdsWithin] with y' ⟨hy', _⟩
  simp only [Function.comp_def, slope_def_field, hR hy', hR hy, inv_div]

/-- First integral $(U'(y; s))^2 = s^2 - 2\Omega(U(y; s))$ for `laminarStreamProfile`. -/
theorem sq_derivWithin_laminarStreamProfile {s y : ℝ} (hs : IsAdmissibleLaminarSpeed Ω s)
    (hy : y ∈ Icc 0 (laminarDepth Ω s)) :
    (derivWithin (laminarStreamProfile Ω s) (Icc 0 (laminarDepth Ω s)) y) ^ 2 =
      laminarRadicand Ω s (laminarStreamProfile Ω s y) := by
  rw [(hasDerivWithinAt_laminarStreamProfile hΩ hs hy).derivWithin
      (uniqueDiffOn_Icc (laminarDepth_pos hΩ hs) y hy),
    Real.sq_sqrt (hs.radicand_pos (mapsTo_laminarStreamProfile hΩ hs hy)).le]
end StreamProfileContinuous
/-- Existence: `laminarStreamProfile` satisfies `SatisfiesLaminarStreamBVP` on $[0, d(s)]$. -/
theorem satisfiesLaminarStreamBVP_laminarStreamProfile (hω : ContinuousOn ω (Icc (0 : ℝ) 1)) {s : ℝ}
    (hs : IsAdmissibleLaminarSpeed (vorticityPrimitive ω) s) :
    SatisfiesLaminarStreamBVP ω (laminarStreamProfile (vorticityPrimitive ω) s)
      (laminarDepth (vorticityPrimitive ω) s) s := by
  set Ω := vorticityPrimitive ω; set U := laminarStreamProfile Ω s; set d := laminarDepth Ω s
  have hΩ := continuousOn_vorticityPrimitive_Icc hω; have hd_pos := laminarDepth_pos hΩ hs
  have huniq := uniqueDiffOn_Icc hd_pos; have hmaps := mapsTo_laminarStreamProfile hΩ hs
  have hU_der := fun y hy ↦ hasDerivWithinAt_laminarStreamProfile hΩ hs (y := y) hy
  have hder_eq : ∀ y ∈ Icc 0 d, derivWithin U (Icc 0 d) y =
      Real.sqrt (laminarRadicand Ω s (U y)) := fun y hy ↦ (hU_der y hy).derivWithin (huniq y hy)
  have hder2 : ∀ y ∈ Icc 0 d, HasDerivWithinAt (derivWithin U (Icc 0 d)) (-ω (U y)) (Icc 0 d) y :=
    fun y hy ↦ by
      have hrad := hs.radicand_pos (hmaps hy)
      refine ((((hasDerivWithinAt_const y (Icc 0 d) (s ^ 2)).sub
        (((hasDerivWithinAt_vorticityPrimitive_Icc hω (hmaps hy)).comp y (hU_der y hy)
          hmaps).const_mul 2)).sqrt hrad.ne').congr_deriv ?_).congr hder_eq (hder_eq y hy)
      change (0 - 2 * (ω (U y) * Real.sqrt (laminarRadicand Ω s (U y)))) /
          (2 * Real.sqrt (laminarRadicand Ω s (U y))) = -ω (U y)
      have hsq : Real.sqrt (laminarRadicand Ω s (U y)) ≠ 0 := (Real.sqrt_pos.mpr hrad).ne'
      field_simp [hsq]; ring
  have hU0 : U 0 = 0 := laminarStreamProfile_zero hΩ hs
  refine ⟨hd_pos, ?_, hU0, laminarStreamProfile_laminarDepth hΩ hs, ?_,
    fun y hy ↦ by rw [hder_eq y hy]; exact Real.sqrt_pos.mpr (hs.radicand_pos (hmaps hy)),
    fun y hy ↦ by rw [(hder2 y hy).derivWithin (huniq y hy)]; ring⟩
  · rw [show (2 : WithTop ℕ∞) = 1 + 1 from rfl, contDiffOn_succ_iff_derivWithin huniq]
    refine ⟨fun y hy ↦ (hU_der y hy).differentiableWithinAt, by simp, ?_⟩
    rw [show (1 : WithTop ℕ∞) = 0 + 1 from rfl, contDiffOn_succ_iff_derivWithin huniq]
    exact ⟨fun y hy ↦ (hder2 y hy).differentiableWithinAt, by simp, contDiffOn_zero.mpr <|
      (hω.comp (continuousOn_laminarStreamProfile hΩ hs) hmaps).neg.congr fun y hy ↦
        (hder2 y hy).derivWithin (huniq y hy)⟩
  · rw [hder_eq 0 (left_mem_Icc.mpr hd_pos.le), hU0, laminarRadicand_apply]
    simp only [Ω, vorticityPrimitive_zero, mul_zero, sub_zero, Real.sqrt_sq hs.pos.le]

/-- Uniqueness: any two solutions of `SatisfiesLaminarStreamBVP` agree on $[0, d(s)]$. -/
theorem eqOn_of_satisfiesLaminarStreamBVP {U₁ U₂ : ℝ → ℝ} {d₁ d₂ s : ℝ}
    (hω : ContinuousOn ω (Icc (0 : ℝ) 1))
    (hU₁ : SatisfiesLaminarStreamBVP ω U₁ d₁ s) (hU₂ : SatisfiesLaminarStreamBVP ω U₂ d₂ s) :
    d₁ = d₂ ∧ EqOn U₁ U₂ (Icc 0 (laminarDepth (vorticityPrimitive ω) s)) := by
  have hd₁ := eq_laminarDepth_of_satisfiesLaminarStreamBVP hω hU₁
  have hd₂ := eq_laminarDepth_of_satisfiesLaminarStreamBVP hω hU₂
  have hΩ := continuousOn_vorticityPrimitive_Icc hω
  have hadm := isAdmissibleLaminarSpeed_of_satisfiesLaminarStreamBVP hω hU₁
  exact ⟨hd₁.trans hd₂.symm, fun y hy ↦ by
    have h1 := laminarStreamProfile_comp_laminarHeightProfile hΩ hadm (hU₁.mapsTo (hd₁.symm ▸ hy))
    have h2 := laminarStreamProfile_comp_laminarHeightProfile hΩ hadm (hU₂.mapsTo (hd₂.symm ▸ hy))
    rw [laminarHeightProfile_comp_eq_of_satisfiesLaminarStreamBVP hω hU₁ (hd₁.symm ▸ hy)] at h1
    rw [laminarHeightProfile_comp_eq_of_satisfiesLaminarStreamBVP hω hU₂ (hd₂.symm ▸ hy)] at h2
    exact h1.symm.trans h2⟩
end WaterWave
end
end
