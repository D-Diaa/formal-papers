module

public import PaperLib.Analysis.Complex.BiUnivalent.Basic
public import PaperLib.Analysis.Complex.PreSchwarzian.Basic
public import TauCeti.Analysis.Complex.Conformal.Schwarzian

import PaperLib.Analysis.Complex.PositiveRealPart
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Complex.Schwarz
import TauCeti.Analysis.Complex.Conformal.SchwarzPick.Derivative
import TauCeti.Analysis.Complex.Conformal.PseudoHyperbolic

/-!
# Yamashita's Pre-Schwarzian Norm Bound and Extremal Evaluations

Establishes structural identities for `PaperLib.Complex.preSchwarzian` (iterated-derivative and
logarithmic-derivative representations, affine postcomposition invariance, and the Schwarzian
derivative relation $S_f = T_f' - T_f^2 / 2$), proves Yamashita's sharp pre-Schwarzian norm
estimate $\|P_f\| \le 6 - 4\alpha$ for starlike functions of order $\alpha \in [0, 1)$, and
evaluates $\|P_f\|$ exactly on the Ruscheweyh starlike extremal kernels
$s_\alpha(z) = z / (1 - z)^{2(1 - \alpha)}$, the rotated Koebe functions $k_\theta$, and the
M\"obius bi-univalent model $z / (1 - z)$.

## Main results

- `PaperLib.Complex.preSchwarzian_eq_iteratedDeriv_two`,
  `PaperLib.Complex.preSchwarzian_eq_logDeriv_deriv`,
  `PaperLib.Complex.preSchwarzian_const_mul_add`,
  `PaperLib.Complex.preSchwarzianNormENNReal_const_mul_add`,
  `PaperLib.Complex.preSchwarzianNorm_const_mul_add`,
  `PaperLib.Complex.IsLocallyUnivalent.schwarzian_eq_deriv_preSchwarzian_sub`: pre-Schwarzian
  identities and Schwarzian bridge.
- `PaperLib.Complex.IsStarlikeOfOrder.isPreSchwarzianBoundedBy`,
  `PaperLib.Complex.IsStarlikeOfOrder.hasFinitePreSchwarzianNorm`,
  `PaperLib.Complex.IsStarlikeOfOrder.preSchwarzianNorm_le`,
  `PaperLib.Complex.preSchwarzianNorm_ruscheweyhKernel`: Yamashita's sharp bound
  `‖P_f‖ ≤ 6 - 4α` on `Complex.IsStarlikeOfOrder α` (`0 ≤ α < 1`) and sharpness on
  `Complex.ruscheweyhKernel`.
- `PaperLib.Complex.preSchwarzian_rotatedKoebeFun`,
  `PaperLib.Complex.preSchwarzianNorm_rotatedKoebeFun`,
  `PaperLib.Complex.preSchwarzianNorm_koebeFun`, `PaperLib.Complex.preSchwarzian_biUnivalentGeom`,
  `PaperLib.Complex.preSchwarzianNorm_biUnivalentGeom_one`: exact pre-Schwarzian formulas and
  norms for Koebe rotations (`6`) and `PaperLib.Complex.biUnivalentGeom 1` (`4`).

## References

- Y. C. Kim, S. Ponnusamy, and T. Sugawa, *Mapping properties of nonlinear integral operators and
  pre-Schwarzian derivatives*, J. Math. Anal. Appl. **299** (2004), 433–447,
  DOI: `10.1016/j.jmaa.2004.03.081`.
- B. Bhowmik, S. Ponnusamy, and K.-J. Wirths, *Characterization and the pre-Schwarzian norm
  estimate for concave univalent functions*, Monatsh. Math. **161** (2009), 59–75,
  DOI: `10.1007/s00605-009-0146-7`.
- R. Hernández and M. J. Martín, *Pre-Schwarzian and Schwarzian derivatives of harmonic mappings*,
  J. Geom. Anal. **25** (2015), 64–91, DOI: `10.1007/s12220-013-9413-x`.
- J. A. Jenkins, *Univalent Functions and Conformal Mapping*, Springer, Berlin–Heidelberg (1958),
  DOI: `10.1007/978-3-642-88563-1`.
- M. Rosenblum and J. Rovnyak, *Topics in Hardy Classes and Univalent Functions*, Birkhäuser
  Basel (1994), DOI: `10.1007/978-3-0348-8520-1`.
-/

public section

open Filter Metric Set Topology
open scoped ENNReal NNReal Real

namespace PaperLib.Complex
open _root_.Complex

/-! ### Structural identities and Schwarzian bridge -/

section Identities

/-- Second iterated-derivative form `preSchwarzian f z = iteratedDeriv 2 f z / deriv f z`. -/
theorem preSchwarzian_eq_iteratedDeriv_two (f : ℂ → ℂ) (z : ℂ) :
    preSchwarzian f z = iteratedDeriv 2 f z / deriv f z := by
  rw [preSchwarzian_apply, iteratedDeriv_succ, iteratedDeriv_one]

/-- Logarithmic-derivative representation `preSchwarzian f z = logDeriv (deriv f) z`. -/
theorem preSchwarzian_eq_logDeriv_deriv (f : ℂ → ℂ) (z : ℂ) :
    preSchwarzian f z = logDeriv (deriv f) z := by
  rw [preSchwarzian_apply, logDeriv_apply]

/-- Affine postcomposition invariance of `PaperLib.Complex.preSchwarzian`: for `a ≠ 0`,
`preSchwarzian (fun w ↦ a * f w + b) z = preSchwarzian f z`. -/
theorem preSchwarzian_const_mul_add {f : ℂ → ℂ} {a : ℂ} (ha : a ≠ 0) (b z : ℂ) :
    preSchwarzian (fun w ↦ a * f w + b) z = preSchwarzian f z := by
  have hd : deriv (fun w ↦ a * f w + b) = fun w ↦ a * deriv f w := by
    ext w
    rw [deriv_add_const, deriv_const_mul_field']
  rw [preSchwarzian_eq_logDeriv_deriv, preSchwarzian_eq_logDeriv_deriv, hd]
  exact logDeriv_const_mul z a ha

/-- Affine postcomposition invariance of `PaperLib.Complex.preSchwarzianNormENNReal`. -/
theorem preSchwarzianNormENNReal_const_mul_add {f : ℂ → ℂ} {a : ℂ} (ha : a ≠ 0) (b : ℂ) :
    preSchwarzianNormENNReal (fun w ↦ a * f w + b) = preSchwarzianNormENNReal f := by
  simp only [preSchwarzianNormENNReal_def]
  congr 1 with z
  rw [preSchwarzian_const_mul_add ha b z.1]

/-- Affine postcomposition invariance of `PaperLib.Complex.preSchwarzianNorm`. -/
theorem preSchwarzianNorm_const_mul_add {f : ℂ → ℂ} {a : ℂ} (ha : a ≠ 0) (b : ℂ) :
    preSchwarzianNorm (fun w ↦ a * f w + b) = preSchwarzianNorm f := by
  simp only [preSchwarzianNorm_def]
  congr 2
  exact funext fun z ↦ by rw [preSchwarzian_const_mul_add ha b z]

/-- **Schwarzian–pre-Schwarzian identity:** for `f ∈ PaperLib.Complex.IsLocallyUnivalent` and
`z ∈ Metric.ball (0 : ℂ) 1`, `TauCeti.schwarzian f z = deriv (preSchwarzian f) z -
(preSchwarzian f z) ^ 2 / 2`. -/
theorem IsLocallyUnivalent.schwarzian_eq_deriv_preSchwarzian_sub {f : ℂ → ℂ}
    (hf : IsLocallyUnivalent f) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    TauCeti.schwarzian f z = deriv (preSchwarzian f) z - preSchwarzian f z ^ 2 / 2 := by
  have heq : preSchwarzian f = logDeriv (deriv f) := funext (preSchwarzian_eq_logDeriv_deriv f)
  rw [heq]
  exact TauCeti.schwarzian_eq_deriv_logDeriv_deriv_sub
    (hf.differentiableOn.analyticAt (isOpen_ball.mem_nhds hz)) (hf.deriv_ne_zero hz)

end Identities

/-! ### Yamashita's sharp pre-Schwarzian bound for starlike functions of order $\alpha$ -/

section YamashitaBound

private lemma le_preSchwarzianNorm_of_lt {f : ℂ → ℂ} (hf : HasFinitePreSchwarzianNorm f) {C : ℝ}
    (h : ∀ ε > 0, ∃ z ∈ Metric.ball (0 : ℂ) 1, C - ε < (1 - ‖z‖ ^ 2) * ‖preSchwarzian f z‖) :
    C ≤ preSchwarzianNorm f := by
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  obtain ⟨z, hz, hlt⟩ := h ε hε
  have hle : (1 - ‖z‖ ^ 2) * ‖preSchwarzian f z‖ ≤ preSchwarzianNorm f := by
    rw [preSchwarzianNorm_def]
    exact le_csSup ((hasFinitePreSchwarzianNorm_def f).mp hf) ⟨z, hz, rfl⟩
  linarith

private lemma one_sub_mul_one_add_sq_ge {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) {w : ℂ}
    (hw : ‖w‖ < 1) :
    (1 - α) * (1 - ‖w‖ ^ 2) ≤ ‖1 - w‖ * ‖1 + ((1 - 2 * α : ℝ) : ℂ) * w‖ := by
  have h1α : 0 < 1 - α := sub_pos.mpr hα1
  have h1w : 0 < 1 - ‖w‖ ^ 2 := TauCeti.one_sub_sq_norm_pos_of_norm_lt_one hw
  by_cases hc : 1 - 2 * α ≤ 0
  · let d : ℝ := -(1 - 2 * α)
    have hd0 : 0 ≤ d := by linarith
    have hd1 : d < 1 := by linarith
    have h1 : 1 - ‖w‖ ≤ ‖1 - w‖ := by
      have htri := norm_sub_norm_le (1 : ℂ) w
      rwa [norm_one] at htri
    have h2 : 1 - d * ‖w‖ ≤ ‖1 + ((1 - 2 * α : ℝ) : ℂ) * w‖ := by
      have htri := norm_sub_norm_le (1 : ℂ) (-(((1 - 2 * α : ℝ) : ℂ) * w))
      rw [sub_neg_eq_add, norm_one, norm_neg, norm_mul, Complex.norm_real] at htri
      have habs : ‖1 - 2 * α‖ = d := Real.norm_of_nonpos hc
      rw [habs] at htri
      exact htri
    have hmul : (1 - ‖w‖) * (1 - d * ‖w‖) ≤ ‖1 - w‖ * ‖1 + ((1 - 2 * α : ℝ) : ℂ) * w‖ :=
      mul_le_mul h1 h2 (by nlinarith [norm_nonneg w]) (norm_nonneg _)
    have halg : (1 - α) * (1 - ‖w‖ ^ 2) ≤ (1 - ‖w‖) * (1 - d * ‖w‖) := by
      have h1d : 1 - α = (1 - d) / 2 := by dsimp [d]; ring
      rw [h1d]
      nlinarith [sq_nonneg (1 - ‖w‖), norm_nonneg w]
    exact halg.trans hmul
  · have hc0 : 0 < 1 - 2 * α := not_le.mp hc
    have hc1 : 1 - 2 * α ≤ 1 := by linarith
    let c : ℝ := 1 - 2 * α
    have hsq : ((1 - α) * (1 - ‖w‖ ^ 2)) ^ 2 ≤
        (‖1 - w‖ * ‖1 + ((c : ℝ) : ℂ) * w‖) ^ 2 := by
      rw [mul_pow, mul_pow, ← Complex.normSq_eq_norm_sq (1 - w),
        ← Complex.normSq_eq_norm_sq (1 + ((c : ℝ) : ℂ) * w)]
      simp only [normSq_apply, sub_re, sub_im, one_re, one_im, add_re, add_im, mul_re, mul_im,
        ofReal_re, ofReal_im, zero_mul, sub_zero, add_zero]
      have hnw : ‖w‖ ^ 2 = w.re * w.re + w.im * w.im := by
        rw [← normSq_eq_norm_sq, normSq_apply]
      rw [hnw]
      rcases eq_or_ne w 0 with rfl | hw0
      · simp only [zero_re, zero_im, mul_zero, add_zero, sub_zero]
        nlinarith [sq_nonneg α]
      · have hr_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw0
        have hre_le : |w.re| ≤ ‖w‖ := Complex.abs_re_le_norm w
        have hre_bounds := abs_le.mp hre_le
        let P : ℝ → ℝ := fun x ↦ (1 - 2 * x + ‖w‖ ^ 2) * (1 + 2 * c * x + c ^ 2 * ‖w‖ ^ 2)
        have hP_eq : 2 * ‖w‖ * (P w.re - ((1 - α) * (1 - ‖w‖ ^ 2)) ^ 2) =
            (‖w‖ + w.re) * (P ‖w‖ - ((1 - α) * (1 - ‖w‖ ^ 2)) ^ 2) +
              (‖w‖ - w.re) * (P (-‖w‖) - ((1 - α) * (1 - ‖w‖ ^ 2)) ^ 2) +
              8 * c * ‖w‖ * (‖w‖ ^ 2 - w.re ^ 2) := by
          dsimp [P]; ring
        have hPr : ((1 - α) * (1 - ‖w‖ ^ 2)) ^ 2 ≤ P ‖w‖ := by
          have hfac : P ‖w‖ = ((1 - ‖w‖) * (1 + c * ‖w‖)) ^ 2 := by dsimp [P]; ring
          rw [hfac]
          have hle1 : (1 - α) * (1 - ‖w‖ ^ 2) ≤ (1 - ‖w‖) * (1 + c * ‖w‖) := by
            have h1c : 1 - α = (1 + c) / 2 := by dsimp [c]; ring
            rw [h1c]
            have hdiff : (1 - ‖w‖) * (1 + c * ‖w‖) - (1 + c) / 2 * (1 - ‖w‖ ^ 2) =
                (1 - c) / 2 * (1 - ‖w‖) ^ 2 := by ring
            have hnn : 0 ≤ (1 - c) / 2 * (1 - ‖w‖) ^ 2 :=
              mul_nonneg (by linarith) (sq_nonneg _)
            linarith
          exact pow_le_pow_left₀ (mul_nonneg h1α.le h1w.le) hle1 2
        have hPnr : ((1 - α) * (1 - ‖w‖ ^ 2)) ^ 2 ≤ P (-‖w‖) := by
          have hfac : P (-‖w‖) = ((1 + ‖w‖) * (1 - c * ‖w‖)) ^ 2 := by dsimp [P]; ring
          rw [hfac]
          have hle1 : (1 - α) * (1 - ‖w‖ ^ 2) ≤ (1 + ‖w‖) * (1 - c * ‖w‖) := by
            have h1c : 1 - α = (1 + c) / 2 := by dsimp [c]; ring
            rw [h1c]
            have hdiff : (1 + ‖w‖) * (1 - c * ‖w‖) - (1 + c) / 2 * (1 - ‖w‖ ^ 2) =
                (1 - c) / 2 * (1 + ‖w‖) ^ 2 := by ring
            have hnn : 0 ≤ (1 - c) / 2 * (1 + ‖w‖) ^ 2 :=
              mul_nonneg (by linarith) (sq_nonneg _)
            linarith
          exact pow_le_pow_left₀ (mul_nonneg h1α.le h1w.le) hle1 2
        have hP_ge : ((1 - α) * (1 - ‖w‖ ^ 2)) ^ 2 ≤ P w.re := by
          have hrem : 0 ≤ 2 * ‖w‖ * (P w.re - ((1 - α) * (1 - ‖w‖ ^ 2)) ^ 2) := by
            rw [hP_eq]
            have t1 : 0 ≤ (‖w‖ + w.re) * (P ‖w‖ - ((1 - α) * (1 - ‖w‖ ^ 2)) ^ 2) :=
              mul_nonneg (by linarith [hre_bounds.1]) (sub_nonneg.mpr hPr)
            have t2 : 0 ≤ (‖w‖ - w.re) * (P (-‖w‖) - ((1 - α) * (1 - ‖w‖ ^ 2)) ^ 2) :=
              mul_nonneg (by linarith [hre_bounds.2]) (sub_nonneg.mpr hPnr)
            have t3 : 0 ≤ 8 * c * ‖w‖ * (‖w‖ ^ 2 - w.re ^ 2) := by
              have hsq_le : w.re ^ 2 ≤ ‖w‖ ^ 2 := by nlinarith [hnw, sq_nonneg w.im]
              exact mul_nonneg (by positivity) (sub_nonneg.mpr hsq_le)
            linarith
          have : 0 ≤ P w.re - ((1 - α) * (1 - ‖w‖ ^ 2)) ^ 2 :=
            nonneg_of_mul_nonneg_right hrem (by linarith)
          linarith
        have hP_rw :
            ((1 - w.re) * (1 - w.re) + (0 - w.im) * (0 - w.im)) *
              ((1 + c * w.re) * (1 + c * w.re) + (0 + c * w.im) * (0 + c * w.im)) =
            P w.re := by
          dsimp [P]
          linear_combination ((1 + c * w.re) ^ 2 + (c * w.im) ^ 2 +
            c ^ 2 * (1 - 2 * w.re + ‖w‖ ^ 2)) * hnw.symm
        rw [hP_rw, ← mul_pow]
        simpa [hnw] using hP_ge
    exact le_of_pow_le_pow_left₀ two_ne_zero (by positivity) hsq

private lemma exists_schwarzMap_logDerivNormalized_eq_starlikeOrder {α : ℝ} {f : ℂ → ℂ}
    (hf : IsStarlikeOfOrder α f) :
    ∃ ω : ℂ → ℂ, IsSchwarzMap ω ∧
      ∀ z ∈ Metric.ball (0 : ℂ) 1,
        logDerivNormalized f z = (1 + ((1 - 2 * α : ℝ) : ℂ) * ω z) / (1 - ω z) := by
  have h1α : (1 - α : ℝ) ≠ 0 := (sub_pos.mpr hf.lt_one).ne'
  have h1αc : ((1 - α : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.mpr h1α
  obtain ⟨ω, hω_diff, hω0, hω_norm, hp_eq⟩ :=
    isNormalizedCaratheodory_iff_exists_schwarz.mp hf.isNormalizedCaratheodory
  have hω : IsSchwarzMap ω := isSchwarzMap_iff.mpr
    ⟨hω_diff, fun z hz ↦ mem_ball_zero_iff.mpr
      ((hω_norm z hz).trans_lt (mem_ball_zero_iff.mp hz)), hω0⟩
  refine ⟨ω, hω, fun z hz ↦ ?_⟩
  have h1ω : 1 - ω z ≠ 0 :=
    (isUnit_one_sub_of_norm_lt_one (mem_ball_zero_iff.mp (hω.mapsTo hz))).ne_zero
  have hpz := hp_eq z hz
  have hmul := congrArg (fun u : ℂ ↦ ((1 - α : ℝ) : ℂ) * u + (α : ℂ)) hpz
  have hL : ((1 - α : ℝ) : ℂ) * ((logDerivNormalized f z - (α : ℂ)) / ((1 - α : ℝ) : ℂ)) +
      (α : ℂ) = logDerivNormalized f z := by
    field_simp [h1αc]; ring
  rw [hL] at hmul
  rw [hmul]
  push_cast
  field_simp [h1ω]
  ring

/-- **Yamashita's pre-Schwarzian bound (`IsPreSchwarzianBoundedBy` form):** every starlike
function of order `0 ≤ α` satisfies `IsPreSchwarzianBoundedBy f (6 - 4 * α)`. -/
theorem IsStarlikeOfOrder.isPreSchwarzianBoundedBy {α : ℝ} (hα : 0 ≤ α) {f : ℂ → ℂ}
    (hf : IsStarlikeOfOrder α f) :
    IsPreSchwarzianBoundedBy f (6 - 4 * α) := by
  have hα1 : α < 1 := hf.lt_one
  have h1α : 0 < 1 - α := sub_pos.mpr hα1
  obtain ⟨ω, hω, hsub⟩ := exists_schwarzMap_logDerivNormalized_eq_starlikeOrder hf
  rw [isPreSchwarzianBoundedBy_iff]
  intro z hz
  have hz_lt : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  have h1z_pos : 0 < 1 - ‖z‖ ^ 2 := TauCeti.one_sub_sq_norm_pos_of_norm_lt_one hz_lt
  let q : ℂ → ℂ := dslope f 0
  let p : ℂ → ℂ := logDerivNormalized f
  have hfA := IsStarlikeOfOrder.isNormalizedAnalytic hf
  have hq_diff : DifferentiableOn ℂ q (Metric.ball 0 1) := hfA.differentiableOn_dslope
  have hp_diff : DifferentiableOn ℂ p (Metric.ball 0 1) :=
    differentiableOn_logDerivNormalized isOpen_ball (mem_ball_self one_pos)
      hfA.differentiableOn fun _ hw ↦ hf.2.1 _ hw
  have hp_ne : ∀ w ∈ Metric.ball (0 : ℂ) 1, p w ≠ 0 := fun w hw hp0 ↦ by
    have hgt := hf.2.2 w hw
    change α < (p w).re at hgt
    rw [hp0, zero_re] at hgt
    linarith
  have hω_ball : ω z ∈ Metric.ball (0 : ℂ) 1 := hω.mapsTo hz
  have hω_lt : ‖ω z‖ < 1 := mem_ball_zero_iff.mp hω_ball
  have h1ω_ne : 1 - ω z ≠ 0 := (isUnit_one_sub_of_norm_lt_one hω_lt).ne_zero
  have hden_ne : 1 + ((1 - 2 * α : ℝ) : ℂ) * ω z ≠ 0 := fun h0 ↦ by
    have hpz : logDerivNormalized f z ≠ 0 := hp_ne z hz
    rw [hsub z hz, h0, zero_div] at hpz
    exact hpz rfl
  have hfp_eq : deriv f =ᶠ[𝓝 z] fun w ↦ q w * p w := by
    filter_upwards [isOpen_ball.mem_nhds hz] with w hw
    have hmul : (fun u ↦ u * q u) = f := funext fun u ↦ (hfA.eq_mul_dslope u).symm
    have hdw := (hasDerivAt_id' w).fun_mul
      ((hq_diff.differentiableAt (isOpen_ball.mem_nhds hw)).hasDerivAt)
    rw [hmul, one_mul] at hdw
    change deriv f w = q w * logDerivNormalized f w
    rw [hdw.deriv]
    have hqne := hf.2.1 w hw
    dsimp only [q]
    rw [logDerivNormalized_def]
    field_simp [hqne]
  have hpre_split : preSchwarzian f z = logDeriv q z + logDeriv p z := by
    rw [preSchwarzian_eq_logDeriv_deriv, (logDeriv_congr_nhds hfp_eq).eq_of_nhds]
    exact logDeriv_fun_mul z (hf.2.1 z hz) (hp_ne z hz)
      (hq_diff.differentiableAt (isOpen_ball.mem_nhds hz))
      (hp_diff.differentiableAt (isOpen_ball.mem_nhds hz))
  have hq_log_eq : ∀ w ∈ Metric.ball (0 : ℂ) 1,
      logDeriv q w = (2 * ((1 - α : ℝ) : ℂ)) * dslope ω 0 w / (1 - ω w) := by
    have hc_diff : DifferentiableOn ℂ
        (fun w ↦ (2 * ((1 - α : ℝ) : ℂ)) * dslope ω 0 w / (1 - ω w)) (Metric.ball 0 1) :=
      ((differentiableOn_const _).mul ((_root_.Complex.differentiableOn_dslope
        (isOpen_ball.mem_nhds (mem_ball_self one_pos))).mpr hω.differentiableOn)).div
        ((differentiableOn_const (1 : ℂ)).sub hω.differentiableOn)
        fun w hw ↦ (isUnit_one_sub_of_norm_lt_one (mem_ball_zero_iff.mp (hω.mapsTo hw))).ne_zero
    have hq_log_diff : DifferentiableOn ℂ (logDeriv q) (Metric.ball 0 1) :=
      (hq_diff.deriv isOpen_ball).div hq_diff fun _ hw ↦ hf.2.1 _ hw
    have heq_ne : ∀ w ∈ Metric.ball (0 : ℂ) 1, w ≠ 0 →
        logDeriv q w = (2 * ((1 - α : ℝ) : ℂ)) * dslope ω 0 w / (1 - ω w) := fun w hw hw0 ↦ by
      have hp_rel : p w - 1 = w * logDeriv q w := by
        simp only [p, q, logDerivNormalized_def, logDeriv_apply, add_sub_cancel_left]
        ring
      have hω_rel : w * dslope ω 0 w = ω w := by
        have h := sub_smul_dslope ω 0 w
        rw [sub_zero, smul_eq_mul, hω.map_zero, sub_zero] at h
        exact h
      have hsub_w := hsub w hw
      have h1ωw : 1 - ω w ≠ 0 :=
        (isUnit_one_sub_of_norm_lt_one (mem_ball_zero_iff.mp (hω.mapsTo hw))).ne_zero
      have hp_sub : p w - 1 = (2 * ((1 - α : ℝ) : ℂ)) * ω w / (1 - ω w) := by
        change logDerivNormalized f w - 1 = _
        rw [hsub_w]
        push_cast
        field_simp [h1ωw]
        ring
      rw [hp_rel, ← hω_rel] at hp_sub
      exact mul_left_cancel₀ hw0 (by
        rw [hp_sub]
        have hden : 1 - w * dslope ω 0 w = 1 - ω w := by rw [hω_rel]
        rw [hden]
        ring)
    intro w hw
    by_cases hw0 : w = 0
    · subst hw0
      have hev : (fun u ↦ logDeriv q u -
          (2 * ((1 - α : ℝ) : ℂ)) * dslope ω 0 u / (1 - ω u)) =ᶠ[𝓝[≠] (0 : ℂ)] fun _ ↦ 0 := by
        filter_upwards [nhdsWithin_le_nhds (isOpen_ball.mem_nhds (mem_ball_self one_pos)),
          self_mem_nhdsWithin] with u hu hu0
        rw [heq_ne u hu hu0, sub_self]
      have hcont : ContinuousAt
          (fun u ↦ logDeriv q u - (2 * ((1 - α : ℝ) : ℂ)) * dslope ω 0 u / (1 - ω u)) 0 :=
        ((hq_log_diff.differentiableAt (isOpen_ball.mem_nhds hw)).sub
          (hc_diff.differentiableAt (isOpen_ball.mem_nhds hw))).continuousAt
      exact sub_eq_zero.mp (tendsto_nhds_unique (hcont.tendsto.mono_left nhdsWithin_le_nhds)
        (tendsto_const_nhds.congr' hev.symm))
    · exact heq_ne w hw hw0
  have hp_log_eq : logDeriv p z =
      2 * ((1 - α : ℝ) : ℂ) * deriv ω z /
        ((1 - ω z) * (1 + ((1 - 2 * α : ℝ) : ℂ) * ω z)) := by
    have hev : p =ᶠ[𝓝 z] fun w ↦ (1 + ((1 - 2 * α : ℝ) : ℂ) * ω w) / (1 - ω w) := by
      filter_upwards [isOpen_ball.mem_nhds hz] with w hw
      exact hsub w hw
    have hω_at := (hω.differentiableOn.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt
    have h1 := ((hω_at.const_mul ((1 - 2 * α : ℝ) : ℂ)).const_add 1)
    have h2 := hω_at.const_sub 1
    rw [(logDeriv_congr_nhds hev).eq_of_nhds, logDeriv_fun_div z hden_ne h1ω_ne
      h1.differentiableAt h2.differentiableAt, logDeriv_apply, logDeriv_apply, h1.deriv, h2.deriv]
    have hprod_ne : (1 - ω z) * (1 + ((1 - 2 * α : ℝ) : ℂ) * ω z) ≠ 0 :=
      mul_ne_zero h1ω_ne hden_ne
    rw [div_sub_div _ _ hden_ne h1ω_ne, div_eq_div_iff (mul_ne_zero hden_ne h1ω_ne) hprod_ne]
    push_cast
    ring
  have hterm1 : (1 - ‖z‖ ^ 2) * ‖logDeriv q z‖ ≤ 4 * (1 - α) := by
    rw [hq_log_eq z hz, norm_div, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
      Real.norm_of_nonneg h1α.le]
    have hds := hω.norm_dslope_le_one hz
    have htri : 1 - ‖ω z‖ ≤ ‖1 - ω z‖ := by
      have h := norm_sub_norm_le (1 : ℂ) (ω z)
      rwa [norm_one] at h
    have h1ω_pos : 0 < 1 - ‖ω z‖ := sub_pos.mpr hω_lt
    have h1ω_sq : 0 < 1 - ‖ω z‖ ^ 2 := TauCeti.one_sub_sq_norm_pos_of_norm_lt_one hω_lt
    have hω_le_z : ‖ω z‖ ≤ ‖z‖ := hω.norm_le_norm hz
    have hfrac : (1 - ‖z‖ ^ 2) / ‖1 - ω z‖ ≤ 1 + ‖ω z‖ := by
      calc (1 - ‖z‖ ^ 2) / ‖1 - ω z‖
          ≤ (1 - ‖ω z‖ ^ 2) / (1 - ‖ω z‖) :=
            div_le_div₀ h1ω_sq.le (by nlinarith [norm_nonneg (ω z)]) h1ω_pos htri
        _ = 1 + ‖ω z‖ := by
            have : 1 - ‖ω z‖ ^ 2 = (1 - ‖ω z‖) * (1 + ‖ω z‖) := by ring
            rw [this, mul_div_cancel_left₀ _ h1ω_pos.ne']
    calc (1 - ‖z‖ ^ 2) * (2 * (1 - α) * ‖dslope ω 0 z‖ / ‖1 - ω z‖)
        ≤ (1 - ‖z‖ ^ 2) * (2 * (1 - α) * 1 / ‖1 - ω z‖) := by gcongr
      _ = 2 * (1 - α) * ((1 - ‖z‖ ^ 2) / ‖1 - ω z‖) := by ring
      _ ≤ 2 * (1 - α) * (1 + ‖ω z‖) := by gcongr
      _ ≤ 2 * (1 - α) * 2 := by gcongr; linarith
      _ = 4 * (1 - α) := by ring
  have hterm2 : (1 - ‖z‖ ^ 2) * ‖logDeriv p z‖ ≤ 2 := by
    rw [hp_log_eq, norm_div, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
      Real.norm_of_nonneg h1α.le, norm_mul]
    have hsp := TauCeti.norm_deriv_div_one_sub_norm_sq_le hω.differentiableOn hω.mapsTo hz
    have h1ω_pos : 0 < 1 - ‖ω z‖ ^ 2 := TauCeti.one_sub_sq_norm_pos_of_norm_lt_one hω_lt
    have hsp' : (1 - ‖z‖ ^ 2) * ‖deriv ω z‖ ≤ 1 - ‖ω z‖ ^ 2 := by
      rw [div_le_div_iff₀ h1ω_pos h1z_pos, one_mul] at hsp
      linarith
    have hden_lb := one_sub_mul_one_add_sq_ge hα hα1 hω_lt
    have hprod_pos : 0 < ‖1 - ω z‖ * ‖1 + ((1 - 2 * α : ℝ) : ℂ) * ω z‖ :=
      mul_pos (norm_pos_iff.mpr h1ω_ne) (norm_pos_iff.mpr hden_ne)
    calc (1 - ‖z‖ ^ 2) * (2 * (1 - α) * ‖deriv ω z‖ /
          (‖1 - ω z‖ * ‖1 + ((1 - 2 * α : ℝ) : ℂ) * ω z‖))
        = (2 * (1 - α) * ((1 - ‖z‖ ^ 2) * ‖deriv ω z‖)) /
            (‖1 - ω z‖ * ‖1 + ((1 - 2 * α : ℝ) : ℂ) * ω z‖) := by ring
      _ ≤ (2 * (1 - α) * (1 - ‖ω z‖ ^ 2)) /
            ((1 - α) * (1 - ‖ω z‖ ^ 2)) :=
          div_le_div₀ (by positivity) (by gcongr) (mul_pos h1α h1ω_pos) hden_lb
      _ = 2 := by field_simp [h1α.ne', h1ω_pos.ne']
  have hsplit_norm : (1 - ‖z‖ ^ 2) * ‖preSchwarzian f z‖ ≤
      (1 - ‖z‖ ^ 2) * ‖logDeriv q z‖ + (1 - ‖z‖ ^ 2) * ‖logDeriv p z‖ := by
    rw [hpre_split, ← mul_add]
    exact mul_le_mul_of_nonneg_left (norm_add_le _ _) h1z_pos.le
  linarith

/-- Every starlike function of order `0 ≤ α` has finite pre-Schwarzian norm. -/
theorem IsStarlikeOfOrder.hasFinitePreSchwarzianNorm {α : ℝ} (hα : 0 ≤ α) {f : ℂ → ℂ}
    (hf : IsStarlikeOfOrder α f) :
    HasFinitePreSchwarzianNorm f :=
  (IsStarlikeOfOrder.isPreSchwarzianBoundedBy hα hf).hasFinitePreSchwarzianNorm

/-- **Yamashita's pre-Schwarzian bound (`ℝ` form):** every starlike function of order
`0 ≤ α` satisfies `preSchwarzianNorm f ≤ 6 - 4 * α`. -/
theorem IsStarlikeOfOrder.preSchwarzianNorm_le {α : ℝ} (hα : 0 ≤ α) {f : ℂ → ℂ}
    (hf : IsStarlikeOfOrder α f) :
    preSchwarzianNorm f ≤ 6 - 4 * α :=
  (IsStarlikeOfOrder.isPreSchwarzianBoundedBy hα hf).preSchwarzianNorm_le

/-- Sharpness of Yamashita's bound: for `0 ≤ α < 1`,
`preSchwarzianNorm (ruscheweyhKernel (2 * (1 - α))) = 6 - 4 * α`. -/
theorem preSchwarzianNorm_ruscheweyhKernel {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) :
    preSchwarzianNorm (ruscheweyhKernel (2 * (1 - α))) = 6 - 4 * α := by
  have hs : IsStarlikeOfOrder α (ruscheweyhKernel (2 * (1 - α))) :=
    isStarlikeOfOrder_ruscheweyhKernel hα1
  refine le_antisymm (IsStarlikeOfOrder.preSchwarzianNorm_le hα0 hs) ?_
  have hfin : HasFinitePreSchwarzianNorm (ruscheweyhKernel (2 * (1 - α))) :=
    IsStarlikeOfOrder.hasFinitePreSchwarzianNorm hα0 hs
  let c : ℝ := 2 * (1 - α)
  let f : ℂ → ℂ := ruscheweyhKernel c
  have hf_val : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      deriv f z = (1 + ((1 - 2 * α : ℝ) : ℂ) * z) * (1 - z) ^ (-((c : ℂ) + 1)) := fun z hz ↦ by
    have hslit : 1 - z ∈ slitPlane :=
      one_sub_mem_slitPlane_iff.mpr (ball_zero_one_subset_slitPlaneOne hz)
    have h1z : 1 - z ≠ 0 := slitPlane_ne_zero hslit
    have hd_sub : HasDerivAt (fun u : ℂ ↦ 1 - u) (-1) z := by
      simpa using (hasDerivAt_id z).const_sub 1
    have hd := (hasDerivAt_id z).fun_mul (hd_sub.cpow_const (c := -(c : ℂ)) hslit)
    have heq : (fun u : ℂ ↦ id u * (1 - u) ^ (-(c : ℂ))) = f := by
      ext u; simp [f, ruscheweyhKernel_apply]
    rw [heq] at hd
    rw [hd.deriv]
    have hpow : (1 - z) ^ (-(c : ℂ)) = (1 - z) * (1 - z) ^ (-((c : ℂ) + 1)) := by
      rw [show -(c : ℂ) = 1 + -((c : ℂ) + 1) by ring, cpow_add _ _ h1z, cpow_one]
    have hpow' : (1 - z) ^ (-(c : ℂ) - 1) = (1 - z) ^ (-((c : ℂ) + 1)) := by
      congr 1; ring
    rw [hpow, hpow', id_eq]
    simp only [c]; push_cast; ring
  have hpre_val : ∀ r : ℝ, 0 ≤ r → r < 1 →
      (1 - r ^ 2) * ‖preSchwarzian f (r : ℂ)‖ =
        2 * (1 - α) * (1 + r) * (2 + (1 - 2 * α) * r) / (1 + (1 - 2 * α) * r) := by
    intro r hr0 hr1
    have hz : (r : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg hr0]; exact hr1
    have h1mr : 0 < 1 - r := sub_pos.mpr hr1
    have h1cr : 0 < 1 + (1 - 2 * α) * r := by nlinarith
    have h2cr : 0 < 2 + (1 - 2 * α) * r := by nlinarith
    have hlin_c : (1 + ((1 - 2 * α : ℝ) : ℂ) * (r : ℂ)) ≠ 0 := by exact_mod_cast h1cr.ne'
    have hslit : 1 - (r : ℂ) ∈ slitPlane :=
      one_sub_mem_slitPlane_iff.mpr (ball_zero_one_subset_slitPlaneOne hz)
    have h1r_ne : (1 : ℂ) - (r : ℂ) ≠ 0 := slitPlane_ne_zero hslit
    have hd1 : HasDerivAt (fun u : ℂ ↦ 1 + ((1 - 2 * α : ℝ) : ℂ) * u)
        ((1 - 2 * α : ℝ) : ℂ) (r : ℂ) := by
      simpa using ((hasDerivAt_id (r : ℂ)).const_mul ((1 - 2 * α : ℝ) : ℂ)).const_add 1
    have hsub : HasDerivAt (fun u : ℂ ↦ 1 - u) (-1) (r : ℂ) := by
      simpa using (hasDerivAt_id (r : ℂ)).const_sub 1
    have hd2 : HasDerivAt (fun u : ℂ ↦ (1 - u) ^ (-((c : ℂ) + 1)))
        (-((c : ℂ) + 1) * (1 - (r : ℂ)) ^ (-((c : ℂ) + 1) - 1) * (-1)) (r : ℂ) :=
      hsub.cpow_const (c := -((c : ℂ) + 1)) hslit
    have hev : deriv f =ᶠ[𝓝 (r : ℂ)]
        fun u ↦ (1 + ((1 - 2 * α : ℝ) : ℂ) * u) * (1 - u) ^ (-((c : ℂ) + 1)) :=
      Filter.eventuallyEq_of_mem (isOpen_ball.mem_nhds hz) hf_val
    have hpow_ne : (1 - (r : ℂ)) ^ (-((c : ℂ) + 1)) ≠ 0 :=
      fun h0 ↦ h1r_ne ((cpow_eq_zero_iff _ _).mp h0).1
    have hpre_r : preSchwarzian f (r : ℂ) =
        ((2 * (1 - α) * (2 + (1 - 2 * α) * r) / ((1 - r) * (1 + (1 - 2 * α) * r)) : ℝ) : ℂ) := by
      have hdm := (hd1.fun_mul hd2).deriv
      change deriv (fun u : ℂ ↦
        (1 + ((1 - 2 * α : ℝ) : ℂ) * u) * (1 - u) ^ (-((c : ℂ) + 1))) (r : ℂ) = _ at hdm
      rw [preSchwarzian_apply, hev.deriv_eq, hev.self_of_nhds, hdm]
      have hpow_rel : (1 - (r : ℂ)) ^ (-((c : ℂ) + 1) - 1) =
          (1 - (r : ℂ)) ^ (-((c : ℂ) + 1)) * (1 - (r : ℂ))⁻¹ := by
        rw [← cpow_neg_one, ← cpow_add _ _ h1r_ne]
        congr 1
      rw [hpow_rel]
      simp only [c]; push_cast
      field_simp [h1r_ne, hlin_c, hpow_ne]
      ring
    rw [hpre_r, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    have h1mr_ne : 1 - r ≠ 0 := h1mr.ne'
    have h1cr_ne : 1 + (1 - 2 * α) * r ≠ 0 := h1cr.ne'
    field_simp [h1mr_ne, h1cr_ne]
    ring
  let φ : ℝ → ℝ := fun r ↦
    2 * (1 - α) * (1 + r) * (2 + (1 - 2 * α) * r) / (1 + (1 - 2 * α) * r)
  have hlim : Tendsto φ (𝓝[<] 1) (𝓝 (6 - 4 * α)) := by
    have hden : 1 + (1 - 2 * α) * (1 : ℝ) ≠ 0 := by linarith
    have hc : ContinuousAt φ 1 := by
      dsimp [φ]; fun_prop (disch := exact hden)
    have hval : φ 1 = 6 - 4 * α := by
      dsimp [φ]
      have h1 : 1 + (1 - 2 * α) * 1 = 2 * (1 - α) := by ring
      rw [h1]; field_simp [show 2 * (1 - α) ≠ 0 by linarith]; ring
    exact (hval ▸ hc.tendsto).mono_left nhdsWithin_le_nhds
  refine le_of_tendsto hlim ?_
  filter_upwards [Ico_mem_nhdsLT (zero_lt_one)] with r hr
  have hz : (r : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg hr.1]; exact hr.2
  have hbd : (1 - ‖(r : ℂ)‖ ^ 2) * ‖preSchwarzian f (r : ℂ)‖ ≤ preSchwarzianNorm f := by
    rw [preSchwarzianNorm_def]
    exact le_csSup ((hasFinitePreSchwarzianNorm_def f).mp hfin) ⟨(r : ℂ), hz, rfl⟩
  rw [Complex.norm_real, Real.norm_of_nonneg hr.1] at hbd
  rwa [hpre_val r hr.1 hr.2] at hbd

end YamashitaBound

/-! ### Extremal evaluations on Koebe rotations and Möbius models -/

section ExtremalModels

private lemma one_sub_exp_mul_ne_zero_ps (θ : ℝ) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    1 - Complex.exp (θ * I) * z ≠ 0 :=
  (isUnit_one_sub_of_norm_lt_one (by
    simpa [Complex.norm_exp_ofReal_mul_I] using mem_ball_zero_iff.mp hz)).ne_zero

private lemma one_add_exp_mul_ne_zero_ps (θ : ℝ) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    1 + Complex.exp (θ * I) * z ≠ 0 :=
  fun h0 ↦ by
    have hnorm := congrArg norm (show Complex.exp (θ * I) * z = -1 by linear_combination h0)
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, norm_neg, norm_one] at hnorm
    linarith [mem_ball_zero_iff.mp hz]

/-- Explicit pre-Schwarzian formula for rotated Koebe functions: for `z ∈ Metric.ball (0 : ℂ) 1`,
`preSchwarzian (rotatedKoebeFun θ) z = Complex.exp (θ * I) * (4 + 2 * Complex.exp (θ * I) * z) /
(1 - (Complex.exp (θ * I) * z) ^ 2)`. -/
theorem preSchwarzian_rotatedKoebeFun (θ : ℝ) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    preSchwarzian (rotatedKoebeFun θ) z =
      Complex.exp (θ * I) * (4 + 2 * Complex.exp (θ * I) * z) /
        (1 - (Complex.exp (θ * I) * z) ^ 2) := by
  have hev : deriv (rotatedKoebeFun θ) =ᶠ[𝓝 z] fun w ↦
      (1 + Complex.exp (θ * I) * w) / (1 - Complex.exp (θ * I) * w) ^ 3 := by
    filter_upwards [isOpen_ball.mem_nhds hz] with w hw
    exact (hasDerivAt_rotatedKoebeFun θ (one_sub_exp_mul_ne_zero_ps θ hw)).deriv
  have h1m : 1 - Complex.exp (θ * I) * z ≠ 0 := one_sub_exp_mul_ne_zero_ps θ hz
  have h1p : 1 + Complex.exp (θ * I) * z ≠ 0 := one_add_exp_mul_ne_zero_ps θ hz
  have dnum : HasDerivAt (fun w : ℂ ↦ 1 + Complex.exp (θ * I) * w) (Complex.exp (θ * I)) z := by
    simpa using ((hasDerivAt_id z).const_mul (Complex.exp (θ * I))).const_add 1
  have dlin : HasDerivAt (fun w : ℂ ↦ 1 - Complex.exp (θ * I) * w)
      (-Complex.exp (θ * I)) z := by
    simpa using ((hasDerivAt_id z).const_mul (Complex.exp (θ * I))).const_sub 1
  have dden : HasDerivAt (fun w : ℂ ↦ (1 - Complex.exp (θ * I) * w) ^ 3)
      (3 * (1 - Complex.exp (θ * I) * z) ^ 2 * (-Complex.exp (θ * I))) z := dlin.pow 3
  have hd2 := (dnum.fun_div dden (pow_ne_zero 3 h1m)).deriv
  change deriv (fun w : ℂ ↦ (1 + Complex.exp (θ * I) * w) /
    (1 - Complex.exp (θ * I) * w) ^ 3) z = _ at hd2
  rw [preSchwarzian_apply, hev.deriv_eq, hev.self_of_nhds, hd2]
  dsimp only
  have h1m3 : (1 - Complex.exp (θ * I) * z) ^ 3 ≠ 0 := pow_ne_zero 3 h1m
  have h1m6 : ((1 - Complex.exp (θ * I) * z) ^ 3) ^ 2 ≠ 0 := pow_ne_zero 2 h1m3
  have h1m2 : 1 - (Complex.exp (θ * I) * z) ^ 2 ≠ 0 := by
    rw [show 1 - (Complex.exp (θ * I) * z) ^ 2 =
      (1 - Complex.exp (θ * I) * z) * (1 + Complex.exp (θ * I) * z) by ring]
    exact mul_ne_zero h1m h1p
  rw [div_div, div_eq_div_iff (mul_ne_zero h1m6 (div_ne_zero h1p h1m3)) h1m2]
  field_simp [h1m]
  ring

/-- Sharpness of `PaperLib.Complex.IsSchlicht.preSchwarzianNorm_le_six`: every rotated Koebe
function has pre-Schwarzian norm `6`. -/
theorem preSchwarzianNorm_rotatedKoebeFun (θ : ℝ) :
    preSchwarzianNorm (rotatedKoebeFun θ) = 6 := by
  have hsch := isSchlicht_rotatedKoebeFun θ
  refine le_antisymm (IsSchlicht.preSchwarzianNorm_le_six hsch) ?_
  refine le_preSchwarzianNorm_of_lt (IsSchlicht.hasFinitePreSchwarzianNorm hsch) fun ε hε ↦ ?_
  let r : ℝ := max (1 / 2) (1 - ε / 4)
  have hr_nn : 0 ≤ r := le_trans (by norm_num) (le_max_left _ _)
  have hr_lt : r < 1 := max_lt (by norm_num) (by linarith)
  let z : ℂ := (r : ℂ) * Complex.exp (-θ * I)
  have hz_norm : ‖z‖ = r := by
    dsimp [z]
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr_nn,
      show -(θ : ℂ) * I = ((-θ : ℝ) : ℂ) * I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I, mul_one]
  have hz_ball : z ∈ Metric.ball (0 : ℂ) 1 := by
    rwa [mem_ball_zero_iff, hz_norm]
  have hexp_z : Complex.exp (θ * I) * z = (r : ℂ) := by
    dsimp [z]
    rw [← mul_assoc, mul_comm (Complex.exp (θ * I)) (r : ℂ), mul_assoc, ← Complex.exp_add]
    simp
  have hpre : (1 - ‖z‖ ^ 2) * ‖preSchwarzian (rotatedKoebeFun θ) z‖ = 4 + 2 * r := by
    rw [preSchwarzian_rotatedKoebeFun θ hz_ball, mul_assoc (2 : ℂ), hexp_z, hz_norm, norm_div,
      norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul,
      show (4 : ℂ) + 2 * (r : ℂ) = ((4 + 2 * r : ℝ) : ℂ) by push_cast; ring,
      show (1 : ℂ) - (r : ℂ) ^ 2 = ((1 - r ^ 2 : ℝ) : ℂ) by push_cast; ring,
      Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg (by linarith),
      Real.norm_of_nonneg (by nlinarith : 0 ≤ 1 - r ^ 2)]
    have h1r : 1 - r ^ 2 ≠ 0 := (by nlinarith : 0 < 1 - r ^ 2).ne'
    field_simp [h1r]
  refine ⟨z, hz_ball, ?_⟩
  rw [hpre]
  have : 1 - ε / 4 ≤ r := le_max_right _ _
  linarith

/-- Sharpness of `PaperLib.Complex.IsSchlicht.preSchwarzianNorm_le_six` for
`Complex.koebeFun`. -/
theorem preSchwarzianNorm_koebeFun : preSchwarzianNorm koebeFun = 6 := by
  rw [preSchwarzianNorm_congr_ball (fun z _ ↦ (rotatedKoebeFun_zero z).symm)]
  exact preSchwarzianNorm_rotatedKoebeFun 0

/-- Pre-Schwarzian derivative of the Möbius-geometric map
`PaperLib.Complex.biUnivalentGeom c z = z / (1 - c * z)` wherever `1 - c * z ≠ 0`. -/
theorem preSchwarzian_biUnivalentGeom (c : ℂ) {z : ℂ} (hz : 1 - c * z ≠ 0) :
    preSchwarzian (PaperLib.Complex.biUnivalentGeom c) z = 2 * c / (1 - c * z) := by
  have hopen : IsOpen {w : ℂ | 1 - c * w ≠ 0} :=
    isOpen_ne.preimage (continuous_const.sub (continuous_const.mul continuous_id))
  have hd : ∀ w : ℂ, 1 - c * w ≠ 0 →
      HasDerivAt (PaperLib.Complex.biUnivalentGeom c) (1 / (1 - c * w) ^ 2) w := fun w hw ↦ by
    rw [PaperLib.Complex.biUnivalentGeom_def]
    have hsub : HasDerivAt (fun u : ℂ ↦ 1 - c * u) (-c) w := by
      simpa using ((hasDerivAt_id' w).const_mul c).const_sub 1
    exact ((hasDerivAt_id' w).div hsub hw).congr_deriv (by field_simp [hw]; ring)
  have hev : deriv (PaperLib.Complex.biUnivalentGeom c) =ᶠ[𝓝 z] fun w ↦ 1 / (1 - c * w) ^ 2 := by
    filter_upwards [hopen.mem_nhds hz] with w hw using (hd w hw).deriv
  have hsub : HasDerivAt (fun u : ℂ ↦ 1 - c * u) (-c) z := by
    simpa using ((hasDerivAt_id' z).const_mul c).const_sub 1
  have hpow : HasDerivAt (fun u : ℂ ↦ (1 - c * u) ^ 2) (2 * (1 - c * z) ^ 1 * (-c)) z :=
    hsub.pow 2
  have hd2 := ((hasDerivAt_const z (1 : ℂ)).div hpow (pow_ne_zero 2 hz)).deriv
  change deriv (fun u : ℂ ↦ 1 / (1 - c * u) ^ 2) z = _ at hd2
  rw [preSchwarzian_apply, hev.deriv_eq, hev.self_of_nhds, hd2]
  field_simp [hz]
  ring

/-- Exact pre-Schwarzian norm `preSchwarzianNorm (PaperLib.Complex.biUnivalentGeom 1) = 4` for
$z / (1 - z)$. -/
theorem preSchwarzianNorm_biUnivalentGeom_one :
    preSchwarzianNorm (PaperLib.Complex.biUnivalentGeom 1) = 4 := by
  have hsch := PaperLib.Complex.isSchlicht_biUnivalentGeom (c := (1 : ℂ)) (by norm_num)
  refine le_antisymm ?_ ?_
  · refine IsPreSchwarzianBoundedBy.preSchwarzianNorm_le
      (isPreSchwarzianBoundedBy_iff.mpr fun z hz ↦ ?_)
    have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
    have h1z : 1 - (1 : ℂ) * z ≠ 0 := by
      rw [one_mul]; exact (isUnit_one_sub_of_norm_lt_one hz1).ne_zero
    rw [preSchwarzian_biUnivalentGeom 1 h1z, one_mul, norm_div, norm_mul, Complex.norm_ofNat,
      norm_one, mul_one]
    have hrev : 1 - ‖z‖ ≤ ‖1 - z‖ := by
      have h := norm_sub_norm_le (1 : ℂ) z
      rwa [norm_one] at h
    have hpos : 0 < 1 - ‖z‖ := sub_pos.mpr hz1
    calc (1 - ‖z‖ ^ 2) * (2 / ‖1 - z‖)
        ≤ (1 - ‖z‖ ^ 2) * (2 / (1 - ‖z‖)) :=
          mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left (by norm_num) hpos hrev)
            (by nlinarith [norm_nonneg z])
      _ = 2 * (1 + ‖z‖) := by
          have hid : 1 - ‖z‖ ^ 2 = (1 - ‖z‖) * (1 + ‖z‖) := by ring
          rw [hid]; field_simp [hpos.ne']
      _ ≤ 4 := by linarith
  · refine le_preSchwarzianNorm_of_lt (IsSchlicht.hasFinitePreSchwarzianNorm hsch) fun ε hε ↦ ?_
    let δ : ℝ := min (ε / 4) 1
    have hδ_pos : 0 < δ := lt_min (by linarith) one_pos
    have hδ_le1 : δ ≤ 1 := min_le_right _ _
    have hδ_leε : δ ≤ ε / 4 := min_le_left _ _
    let r : ℝ := 1 - δ
    have hr_nn : 0 ≤ r := by linarith
    have hr_lt : r < 1 := by linarith
    let z : ℂ := (r : ℂ)
    have hz : z ∈ Metric.ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg hr_nn]; exact hr_lt
    have h1z : 1 - (1 : ℂ) * z ≠ 0 := by
      rw [one_mul]; exact (isUnit_one_sub_of_norm_lt_one (mem_ball_zero_iff.mp hz)).ne_zero
    have hval :
        (1 - ‖z‖ ^ 2) * ‖preSchwarzian (PaperLib.Complex.biUnivalentGeom 1) z‖ = 2 * (1 + r) := by
      rw [preSchwarzian_biUnivalentGeom 1 h1z, one_mul, norm_div, norm_mul, Complex.norm_ofNat,
        norm_one, mul_one]
      have hnz : ‖z‖ = r := by dsimp [z]; rw [Complex.norm_real, Real.norm_of_nonneg hr_nn]
      have h1mz : ‖1 - z‖ = 1 - r := by
        have heq : (1 : ℂ) - z = ((1 - r : ℝ) : ℂ) := by dsimp [z]; push_cast; ring
        rw [heq, Complex.norm_real, Real.norm_of_nonneg (sub_pos.mpr hr_lt).le]
      rw [hnz, h1mz]
      field_simp [(sub_pos.mpr hr_lt).ne']
      ring
    refine ⟨z, hz, ?_⟩
    rw [hval]
    linarith

end ExtremalModels

end PaperLib.Complex
