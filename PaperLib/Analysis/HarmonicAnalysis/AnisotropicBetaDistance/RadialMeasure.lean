module

public import PaperLib.Analysis.HarmonicAnalysis.AnisotropicBetaDistance.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import TauCeti.Analysis.Sobolev.Poincare.Potential
import TauCeti.Analysis.SpecialFunctions.Pow.Integral
import TauCeti.MeasureTheory.Measure.OpenPos

/-!
# Anisotropic $\beta$-Ball Volume, Radial Pushforward Measure, and Potential Subrepresentation

Lebesgue measure theory, radial integration, dyadic $\beta$-shell decompositions, and the sharp
gradient-subrepresentation dichotomy for the non-isotropic $\beta$-distance
$|x - y|_\beta = \bigl(\sum_{k=1}^n |x_k - y_k|^{1/\beta_k}\bigr)^{|\beta|/n}$ on
`EuclideanSpace ℝ (Fin n)`.

## Main definitions

* `PaperLib.MeasureTheory.betaBallUnitVolume`: Lebesgue volume $\omega_\beta$ of the unit open
  $\beta$-ball.
* `PaperLib.MeasureTheory.betaDyadicShell`: dyadic $\beta$-shells partitioning punctured
  $\beta$-balls.

## Main results

* `PaperLib.MeasureTheory.betaBallUnitVolume_pos`,
  `PaperLib.MeasureTheory.betaBallUnitVolume_lt_top`, `PaperLib.MeasureTheory.volume_betaBall`,
  `PaperLib.MeasureTheory.volume_betaClosedBall`,
  `PaperLib.MeasureTheory.volume_betaClosedBall_eq_volume_betaBall`,
  `PaperLib.MeasureTheory.volume_betaSphere_eq_zero`,
  `PaperLib.MeasureTheory.volume_frontier_betaBall_eq_zero`.
* `PaperLib.MeasureTheory.map_betaNorm_volume`, `PaperLib.MeasureTheory.map_betaDist_volume`,
  `PaperLib.MeasureTheory.lintegral_comp_betaNorm`,
  `PaperLib.MeasureTheory.lintegral_comp_betaDist`,
  `PaperLib.MeasureTheory.setLIntegral_betaBall_comp_betaDist`,
  `PaperLib.MeasureTheory.setLIntegral_betaBall_comp_betaDist_Ioc`,
  `PaperLib.MeasureTheory.setLIntegral_betaClosedBall_comp_betaDist`,
  `PaperLib.MeasureTheory.integrable_comp_betaDist_iff`,
  `PaperLib.MeasureTheory.integrableOn_betaBall_comp_betaDist_iff`,
  `PaperLib.MeasureTheory.integral_comp_betaDist`,
  `PaperLib.MeasureTheory.setIntegral_betaBall_comp_betaDist`.
* `PaperLib.MeasureTheory.mem_betaDyadicShell_iff`,
  `PaperLib.MeasureTheory.measurableSet_betaDyadicShell`,
  `PaperLib.MeasureTheory.pairwiseDisjoint_betaDyadicShell`,
  `PaperLib.MeasureTheory.iUnion_betaDyadicShell_eq_diff_singleton`,
  `PaperLib.MeasureTheory.volume_betaDyadicShell`,
  `PaperLib.MeasureTheory.setLIntegral_betaBall_eq_tsum_betaDyadicShell`,
  `PaperLib.MeasureTheory.setIntegral_betaBall_eq_tsum_betaDyadicShell`.
* `PaperLib.MeasureTheory.exists_enorm_le_lintegral_fderiv_betaDist_of_const_weight`.
* `PaperLib.MeasureTheory.not_exists_gradient_subrepr_anisotropic_fin_two`.

## References

* J. Heinonen, *Lectures on Analysis on Metric Spaces*, Universitext, Springer, 2001.
  DOI: 10.1007/978-1-4613-0131-8.
* D. Deng and Y. Han, *Harmonic Analysis on Spaces of Homogeneous Type*, Lecture Notes in
  Mathematics 1966, Springer, 2008. DOI: 10.1007/978-3-540-88745-4.
* R. A. Macías and C. Segovia, *A decomposition into atoms of distributions on spaces of
  homogeneous type*, Adv. Math. 33 (1979), no. 3, 271–309. DOI: 10.1016/0001-8708(79)90013-6.
* Y. S. Han and E. T. Sawyer, *Littlewood-Paley theory on spaces of homogeneous type and the
  classical function spaces*, Mem. Amer. Math. Soc. 110 (1994), no. 530.
  DOI: 10.1090/memo/0530.
* J. M. Martell, *Sharp maximal functions associated with approximations of the identity in
  spaces of homogeneous type and applications*, Studia Math. 161 (2004), no. 2, 113–145.
  DOI: 10.4064/sm161-2-2.
-/

public section

open Filter Metric MeasureTheory Set Topology PaperLib
open scoped ENNReal NNReal

namespace PaperLib.MeasureTheory

open _root_.MeasureTheory

/-! ### 1. Exact $\beta$-Ball Lebesgue Volume (`\label{thm:abd-volume-radial}`) -/

section BetaBallVolume
variable {n : ℕ}

/-- The Lebesgue volume $\omega_\beta = \mathcal{L}^n(B_\beta(0, 1))$ of the unit open
$\beta$-ball in `EuclideanSpace ℝ (Fin n)`. -/
noncomputable def betaBallUnitVolume (β : Fin n → ℝ) : ℝ≥0∞ :=
  volume (Metric.betaBall β 0 1)

theorem betaBallUnitVolume_def (β : Fin n → ℝ) :
    betaBallUnitVolume β = volume (Metric.betaBall β 0 1) := by rfl

/-- In positive dimension $n \ge 1$, the unit $\beta$-ball has strictly positive Lebesgue volume. -/
theorem betaBallUnitVolume_pos [NeZero n] {β : Fin n → ℝ} (hβ : Metric.IsBetaWeight β) :
    0 < betaBallUnitVolume β :=
  (Metric.isOpen_betaBall hβ 0 1).measure_pos volume
    ⟨0, Metric.self_mem_betaBall hβ 0 zero_lt_one⟩

/-- In positive dimension $n \ge 1$, the unit $\beta$-ball has finite Lebesgue volume. -/
theorem betaBallUnitVolume_lt_top [NeZero n] {β : Fin n → ℝ} (hβ : Metric.IsBetaWeight β) :
    betaBallUnitVolume β < ∞ :=
  (measure_mono (Metric.betaBall_subset_betaClosedBall β 0 1)).trans_lt
    (Metric.isCompact_betaClosedBall hβ 0 1).measure_lt_top

theorem betaBallUnitVolume_ne_zero [NeZero n] {β : Fin n → ℝ} (hβ : Metric.IsBetaWeight β) :
    betaBallUnitVolume β ≠ 0 := (betaBallUnitVolume_pos hβ).ne'

theorem betaBallUnitVolume_ne_top [NeZero n] {β : Fin n → ℝ} (hβ : Metric.IsBetaWeight β) :
    betaBallUnitVolume β ≠ ∞ := (betaBallUnitVolume_lt_top hβ).ne

/-- Positivity of the real-valued unit $\beta$-ball volume `(betaBallUnitVolume β).toReal`. -/
theorem betaBallUnitVolume_real_pos [NeZero n] {β : Fin n → ℝ} (hβ : Metric.IsBetaWeight β) :
    0 < (betaBallUnitVolume β).toReal :=
  ENNReal.toReal_pos (betaBallUnitVolume_ne_zero hβ) (betaBallUnitVolume_ne_top hβ)

private lemma volume_image_betaUnitDilation [NeZero n] {β : Fin n → ℝ} (hβ : Metric.IsBetaWeight β)
    {r : ℝ} (hr : 0 < r) (S : Set (EuclideanSpace ℝ (Fin n))) :
    volume (Metric.betaUnitDilation β r '' S) = ENNReal.ofReal (r ^ n) * volume S := by
  let a : Fin n → ℝ := fun k ↦ (n : ℝ) * β k / Metric.betaWeightSum β
  let T : (Fin n → ℝ) → (Fin n → ℝ) := fun x k ↦ (r⁻¹ ^ a k) • x k
  have hsum_a : (∑ k : Fin n, a k) = (n : ℝ) := by
    rw [show (∑ k : Fin n, a k) = ((n : ℝ) * Metric.betaWeightSum β) / Metric.betaWeightSum β by
      rw [← Finset.sum_div, ← Finset.mul_sum, ← Metric.betaWeightSum_def]]
    exact mul_div_cancel_right₀ (n : ℝ) (Metric.betaWeightSum_pos hβ).ne'
  have hfac : ∀ k : Fin n, Measure.map ((r⁻¹ ^ a k) • ·) (volume : Measure ℝ) =
      ENNReal.ofReal (r ^ a k) • (volume : Measure ℝ) := fun k ↦ by
    have hpos : 0 < r⁻¹ ^ a k := Real.rpow_pos_of_pos (inv_pos.mpr hr) (a k)
    rw [Measure.map_addHaar_smul volume hpos.ne', Module.finrank_self, pow_one,
      abs_inv, abs_of_pos hpos, Real.inv_rpow hr.le, inv_inv]
  have hsig : ∀ k : Fin n,
      SigmaFinite (Measure.map ((r⁻¹ ^ a k) • ·) (volume : Measure ℝ)) := fun k ↦
    (Homeomorph.smul (Units.mk0 (r⁻¹ ^ a k)
      (Real.rpow_pos_of_pos (inv_pos.mpr hr) (a k)).ne')).toMeasurableEquiv.sigmaFinite_map
  have hsig' : ∀ k : Fin n, SigmaFinite (ENNReal.ofReal (r ^ a k) • (volume : Measure ℝ)) :=
    fun k ↦ hfac k ▸ hsig k
  have hmap_T : Measure.map T (volume : Measure (Fin n → ℝ)) =
      ENNReal.ofReal (r ^ n) • (volume : Measure (Fin n → ℝ)) := by
    change Measure.map T (Measure.pi fun _ ↦ volume) =
      ENNReal.ofReal (r ^ n) • Measure.pi fun _ ↦ volume
    rw [Measure.pi_map_pi fun k ↦ (measurable_const_smul (r⁻¹ ^ a k)).aemeasurable]
    simp_rw [hfac]
    refine Measure.pi_eq fun s _ ↦ ?_
    simp only [smul_apply, Measure.pi_pi, smul_eq_mul]
    rw [show ENNReal.ofReal (r ^ n) = ∏ k : Fin n, ENNReal.ofReal (r ^ a k) by
        rw [← ENNReal.ofReal_prod_of_nonneg fun k _ ↦ Real.rpow_nonneg hr.le _,
          ← Real.rpow_sum_of_pos hr, hsum_a, Real.rpow_natCast], ← Finset.prod_mul_distrib]
  let e : EuclideanSpace ℝ (Fin n) ≃ᵐ EuclideanSpace ℝ (Fin n) :=
    (Metric.betaUnitDilationCLE β hr).symm.toHomeomorph.toMeasurableEquiv
  have he_apply : ∀ y, e y = Metric.betaUnitDilation β r⁻¹ y :=
    fun y ↦ Metric.betaUnitDilationCLE_symm_apply β hr y
  have he_pre : Metric.betaUnitDilation β r '' S = e ⁻¹' S := by
    ext y; simp only [mem_image, mem_preimage, he_apply]
    exact ⟨by rintro ⟨x, hx, rfl⟩; rwa [Metric.betaUnitDilation_inv_cancel_left β hr],
      fun hy ↦ ⟨Metric.betaUnitDilation β r⁻¹ y, hy, Metric.betaUnitDilation_inv_cancel β hr y⟩⟩
  have hΦ := PiLp.volume_preserving_ofLp (Fin n)
  have hof_m := WithLp.measurable_ofLp 2 (Fin n → ℝ)
  have hto_m := WithLp.measurable_toLp 2 (Fin n → ℝ)
  have hT_comm : (WithLp.ofLp : EuclideanSpace ℝ (Fin n) → Fin n → ℝ) ∘ e =
      T ∘ (WithLp.ofLp : EuclideanSpace ℝ (Fin n) → Fin n → ℝ) := by
    ext x k
    simp only [Function.comp_apply, he_apply, Metric.betaUnitDilation_apply, T, a, smul_eq_mul]
  have hmap_e : Measure.map e (volume : Measure (EuclideanSpace ℝ (Fin n))) =
      ENNReal.ofReal (r ^ n) • (volume : Measure (EuclideanSpace ℝ (Fin n))) := by
    have h2 : Measure.map (WithLp.ofLp : EuclideanSpace ℝ (Fin n) → Fin n → ℝ)
        (Measure.map e volume) =
        Measure.map (WithLp.ofLp : EuclideanSpace ℝ (Fin n) → Fin n → ℝ)
          (ENNReal.ofReal (r ^ n) • volume) := by
      rw [Measure.map_map hof_m e.measurable, hT_comm,
        ← Measure.map_map (by fun_prop : Measurable T) hof_m, hΦ.map_eq, hmap_T,
        Measure.map_smul, hΦ.map_eq]
      exact hof_m.aemeasurable
    have hto := congrArg (Measure.map (WithLp.toLp 2 : (Fin n → ℝ) → EuclideanSpace ℝ (Fin n))) h2
    rwa [Measure.map_map hto_m hof_m, Measure.map_map hto_m hof_m,
      show ((WithLp.toLp 2 : (Fin n → ℝ) → EuclideanSpace ℝ (Fin n)) ∘ WithLp.ofLp) = id from
        funext fun _ ↦ rfl, Measure.map_id, Measure.map_id] at hto
  rw [he_pre, ← e.map_apply S, hmap_e, smul_apply, smul_eq_mul]

/-- Exact Lebesgue volume of open $\beta$-balls ($n \ge 1$, $r \ge 0$):
$\mathcal{L}^n(B_\beta(x, r)) = r^n \omega_\beta$. -/
theorem volume_betaBall [NeZero n] {β : Fin n → ℝ} (hβ : Metric.IsBetaWeight β)
    (x : EuclideanSpace ℝ (Fin n)) {r : ℝ} (hr : 0 ≤ r) :
    volume (Metric.betaBall β x r) = ENNReal.ofReal (r ^ n) * betaBallUnitVolume β := by
  rcases hr.eq_or_lt with rfl | hpos
  · have hempty : Metric.betaBall β x 0 = ∅ := by
      ext y; simp only [Metric.mem_betaBall_iff, mem_empty_iff_false, iff_false, not_lt]
      exact Metric.betaDist_nonneg β x y
    rw [hempty, measure_empty, zero_pow (NeZero.ne n), ENNReal.ofReal_zero, zero_mul]
  · rw [Metric.betaBall_eq_image_add, image_add_left, measure_preimage_add,
      Metric.betaBall_zero_eq_image_betaUnitDilation hβ hpos,
      volume_image_betaUnitDilation hβ hpos, betaBallUnitVolume_def]

/-- Exact Lebesgue volume of closed $\beta$-balls ($n \ge 1$, $r \ge 0$):
$\mathcal{L}^n(\overline{B}_\beta(x, r)) = r^n \omega_\beta$. -/
theorem volume_betaClosedBall [NeZero n] {β : Fin n → ℝ} (hβ : Metric.IsBetaWeight β)
    (x : EuclideanSpace ℝ (Fin n)) {r : ℝ} (hr : 0 ≤ r) :
    volume (Metric.betaClosedBall β x r) = ENNReal.ofReal (r ^ n) * betaBallUnitVolume β := by
  have hinter : Metric.betaClosedBall β x r =
      ⋂ m : ℕ, Metric.betaBall β x (r + 1 / ((m : ℝ) + 1)) := by
    ext y; simp only [Metric.mem_betaClosedBall_iff, mem_iInter, Metric.mem_betaBall_iff]
    refine ⟨fun hy m ↦ ?_, fun h ↦ le_of_forall_pos_le_add fun ε hε ↦ ?_⟩
    · have : (0 : ℝ) < 1 / ((m : ℝ) + 1) := by positivity
      linarith
    · obtain ⟨m, hm⟩ := exists_nat_one_div_lt hε
      exact (h m).le.trans (by linarith)
  have hanti : Antitone fun m : ℕ ↦ Metric.betaBall β x (r + 1 / ((m : ℝ) + 1)) := fun _ _ hij ↦
    Metric.betaBall_mono β x (by gcongr)
  have hfin : ∃ m : ℕ, volume (Metric.betaBall β x (r + 1 / ((m : ℝ) + 1))) ≠ ∞ :=
    ⟨0, by rw [volume_betaBall hβ x (by positivity)]
           exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (betaBallUnitVolume_ne_top hβ)⟩
  have htend_meas : Tendsto (fun m : ℕ ↦ volume (Metric.betaBall β x (r + 1 / ((m : ℝ) + 1))))
      atTop (𝓝 (volume (Metric.betaClosedBall β x r))) := by
    rw [hinter]
    exact tendsto_measure_iInter_atTop
      (fun m ↦ (Metric.measurableSet_betaBall hβ x _).nullMeasurableSet) hanti hfin
  have htend_real : Tendsto (fun m : ℕ ↦ (r + 1 / ((m : ℝ) + 1)) ^ n) atTop (𝓝 (r ^ n)) := by
    have hinv : Tendsto (fun m : ℕ ↦ 1 / ((m : ℝ) + 1)) atTop (𝓝 (0 : ℝ)) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    simpa using (tendsto_const_nhds.add hinv).pow n
  have htend_rhs : Tendsto (fun m : ℕ ↦ volume (Metric.betaBall β x (r + 1 / ((m : ℝ) + 1))))
      atTop (𝓝 (ENNReal.ofReal (r ^ n) * betaBallUnitVolume β)) := by
    have hfun : (fun m : ℕ ↦ volume (Metric.betaBall β x (r + 1 / ((m : ℝ) + 1)))) =
        fun m : ℕ ↦ ENNReal.ofReal ((r + 1 / ((m : ℝ) + 1)) ^ n) * betaBallUnitVolume β :=
      funext fun m ↦ volume_betaBall hβ x (by positivity)
    rw [hfun]
    exact ENNReal.Tendsto.mul_const (ENNReal.tendsto_ofReal htend_real)
      (Or.inr (betaBallUnitVolume_ne_top hβ))
  exact tendsto_nhds_unique htend_meas htend_rhs

/-- Closed and open $\beta$-balls of the same radius $r \ge 0$ have equal Lebesgue volume. -/
theorem volume_betaClosedBall_eq_volume_betaBall [NeZero n] {β : Fin n → ℝ}
    (hβ : Metric.IsBetaWeight β) (x : EuclideanSpace ℝ (Fin n)) {r : ℝ} (hr : 0 ≤ r) :
    volume (Metric.betaClosedBall β x r) = volume (Metric.betaBall β x r) := by
  rw [volume_betaClosedBall hβ x hr, volume_betaBall hβ x hr]

/-- Every $\beta$-sphere $\{y : |x - y|_\beta = r\}$ ($r \ge 0$, $n \ge 1$) has Lebesgue measure
zero. -/
theorem volume_betaSphere_eq_zero [NeZero n] {β : Fin n → ℝ} (hβ : Metric.IsBetaWeight β)
    (x : EuclideanSpace ℝ (Fin n)) {r : ℝ} (hr : 0 ≤ r) :
    volume {y : EuclideanSpace ℝ (Fin n) | Metric.betaDist β x y = r} = 0 := by
  have hsdiff : {y : EuclideanSpace ℝ (Fin n) | Metric.betaDist β x y = r} =
      Metric.betaClosedBall β x r \ Metric.betaBall β x r := by
    ext y; simp only [mem_ofPred_eq, Set.mem_sdiff, Metric.mem_betaClosedBall_iff,
      Metric.mem_betaBall_iff, not_lt]; exact le_antisymm_iff
  have hfin : volume (Metric.betaBall β x r) ≠ ∞ := by
    rw [volume_betaBall hβ x hr]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (betaBallUnitVolume_ne_top hβ)
  rw [hsdiff, measure_sdiff (Metric.betaBall_subset_betaClosedBall β x r)
    (Metric.measurableSet_betaBall hβ x r).nullMeasurableSet hfin,
    volume_betaClosedBall_eq_volume_betaBall hβ x hr, tsub_self]

/-- The topological frontier $\partial B_\beta(x, r)$ ($r \ge 0$, $n \ge 1$) has Lebesgue measure
zero. -/
theorem volume_frontier_betaBall_eq_zero [NeZero n] {β : Fin n → ℝ} (hβ : Metric.IsBetaWeight β)
    (x : EuclideanSpace ℝ (Fin n)) {r : ℝ} (hr : 0 ≤ r) :
    volume (frontier (Metric.betaBall β x r)) = 0 := by
  have hsub : frontier (Metric.betaBall β x r) ⊆
      {y : EuclideanSpace ℝ (Fin n) | Metric.betaDist β x y = r} := fun y hy ↦ by
    have hcl : y ∈ Metric.betaClosedBall β x r :=
      closure_minimal (Metric.betaBall_subset_betaClosedBall β x r)
        (Metric.isClosed_betaClosedBall hβ x r) hy.1
    have hnot : y ∉ Metric.betaBall β x r := by
      rw [← (Metric.isOpen_betaBall hβ x r).interior_eq]; exact hy.2
    exact le_antisymm (Metric.mem_betaClosedBall_iff.mp hcl)
      (not_lt.mp (mt Metric.mem_betaBall_iff.mpr hnot))
  exact measure_mono_null hsub (volume_betaSphere_eq_zero hβ x hr)

end BetaBallVolume

/-! ### 2. Exact Radial Pushforward Measure and Integration (`\label{thm:abd-volume-radial}`) -/

section RadialPushforward
variable {n : ℕ}

private lemma lintegral_Ioc_pow_sub_one [NeZero n] (a b : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) :
    ∫⁻ t in Ioc a b, ENNReal.ofReal (t ^ (n - 1 : ℕ)) =
      ENNReal.ofReal ((b ^ n - a ^ n) / (n : ℝ)) := by
  have hnn : 0 ≤ᵐ[volume.restrict (Ioc a b)] fun t : ℝ ↦ t ^ (n - 1 : ℕ) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    exact pow_nonneg (ha.trans ht.1.le) _
  have hint : IntegrableOn (fun t : ℝ ↦ t ^ (n - 1 : ℕ)) (Ioc a b) :=
    (continuous_pow (n - 1)).continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hcast : ((n - 1 : ℕ) : ℝ) + 1 = (n : ℝ) := by
    exact_mod_cast Nat.sub_add_cancel (NeZero.pos n)
  rw [← ofReal_integral_eq_lintegral_ofReal hint hnn, ← intervalIntegral.integral_of_le hab,
    integral_pow, Nat.sub_add_cancel (NeZero.pos n), hcast]

/-- Exact pushforward of Lebesgue measure under `PaperLib.Metric.betaNorm β` ($n \ge 1$):
$(|\cdot|_\beta)_* \mathcal{L}^n = (n \omega_\beta) \cdot t^{n-1} \mathbf{1}_{(0, \infty)}(t)\,
\mathrm{d}t$. -/
theorem map_betaNorm_volume [NeZero n] {β : Fin n → ℝ} (hβ : Metric.IsBetaWeight β) :
    Measure.map (Metric.betaNorm β) (volume : Measure (EuclideanSpace ℝ (Fin n))) =
      ((n : ℝ≥0∞) * betaBallUnitVolume β) •
        (volume.restrict (Set.Ioi (0 : ℝ))).withDensity
          (fun t ↦ ENNReal.ofReal (t ^ (n - 1 : ℕ))) := by
  set μ : Measure ℝ :=
    Measure.map (Metric.betaNorm β) (volume : Measure (EuclideanSpace ℝ (Fin n)))
  set ν : Measure ℝ :=
    ((n : ℝ≥0∞) * betaBallUnitVolume β) •
      (volume.restrict (Set.Ioi (0 : ℝ))).withDensity
        (fun t ↦ ENNReal.ofReal (t ^ (n - 1 : ℕ)))
  have hμ_Iic : ∀ b : ℝ, μ (Iic b) =
      if 0 ≤ b then ENNReal.ofReal (b ^ n) * betaBallUnitVolume β else 0 := fun b ↦ by
    rw [Measure.map_apply (Metric.measurable_betaNorm hβ) measurableSet_Iic]
    split_ifs with hb
    · have hpre : Metric.betaNorm β ⁻¹' Iic b = Metric.betaClosedBall β 0 b := by
        ext y; simp [Metric.mem_betaClosedBall_iff]
      rw [hpre, volume_betaClosedBall hβ 0 hb]
    · have hpre : Metric.betaNorm β ⁻¹' Iic b = ∅ := by
        ext y; simp only [mem_preimage, mem_Iic, mem_empty_iff_false, iff_false, not_le]
        exact (not_le.mp hb).trans_le (Metric.betaNorm_nonneg β y)
      rw [hpre, measure_empty]
  have hμ_Iic_fin : ∀ b : ℝ, μ (Iic b) ≠ ∞ := fun b ↦ by
    rw [hμ_Iic]; split_ifs
    · exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (betaBallUnitVolume_ne_top hβ)
    · exact ENNReal.zero_ne_top
  refine Measure.ext_of_Ioc' μ ν
    (fun _ b _ ↦ ne_top_of_le_ne_top (hμ_Iic_fin b) (measure_mono Ioc_subset_Iic_self))
    fun a b hab ↦ ?_
  have hμ_val : μ (Ioc a b) =
      ENNReal.ofReal ((max b 0) ^ n - (max a 0) ^ n) * betaBallUnitVolume β := by
    have hsdiff_Ioc : Ioc a b = Iic b \ Iic a := by
      ext t; simp only [mem_Ioc, Set.mem_sdiff, mem_Iic, not_le]; exact and_comm
    rw [hsdiff_Ioc, measure_sdiff (Iic_subset_Iic.mpr hab.le) measurableSet_Iic.nullMeasurableSet
      (hμ_Iic_fin a), hμ_Iic b, hμ_Iic a]
    by_cases hb : 0 ≤ b
    · by_cases ha : 0 ≤ a
      · rw [ite_eq_left hb, ite_eq_left ha, max_eq_left hb, max_eq_left ha,
          ← ENNReal.sub_mul (fun _ _ ↦ betaBallUnitVolume_ne_top hβ),
          ← ENNReal.ofReal_sub _ (pow_nonneg ha n)]
      · rw [ite_eq_left hb, ite_eq_right ha, tsub_zero, max_eq_left hb,
          max_eq_right (not_le.mp ha).le, zero_pow (NeZero.ne n), sub_zero]
    · have hb' : b < 0 := not_le.mp hb
      rw [ite_eq_right hb, ite_eq_right (not_le.mpr (hab.trans hb')), tsub_zero,
        max_eq_right hb'.le, max_eq_right (hab.trans hb').le, sub_self, ENNReal.ofReal_zero,
        zero_mul]
  have hν_val : ν (Ioc a b) =
      ENNReal.ofReal ((max b 0) ^ n - (max a 0) ^ n) * betaBallUnitVolume β := by
    simp only [ν, smul_apply, smul_eq_mul,
      withDensity_apply _ measurableSet_Ioc, Measure.restrict_restrict measurableSet_Ioc]
    have hset : Ioc a b ∩ Ioi (0 : ℝ) = Ioc (max a 0) (max b 0) := by
      ext t; simp only [mem_inter_iff, mem_Ioc, mem_Ioi, max_lt_iff, le_max_iff]
      exact ⟨fun ⟨⟨hat, htb⟩, ht0⟩ ↦ ⟨⟨hat, ht0⟩, Or.inl htb⟩,
        fun ⟨⟨hat, ht0⟩, h⟩ ↦ h.elim (fun htb ↦ ⟨⟨hat, htb⟩, ht0⟩) (fun ht0' ↦ by linarith)⟩
    rw [hset, lintegral_Ioc_pow_sub_one (max a 0) (max b 0) (le_max_right a 0)
      (max_le_max_right 0 hab.le)]
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
    rw [mul_comm ((n : ℝ≥0∞)) (betaBallUnitVolume β), mul_assoc,
      ← ENNReal.ofReal_natCast n, ← ENNReal.ofReal_mul hn_pos.le,
      mul_div_cancel₀ _ hn_pos.ne', mul_comm]
  rw [hμ_val, hν_val]

/-- Translation invariance of the radial pushforward measure: for every center $x \in \mathbb{R}^n$,
$(|x - \cdot|_\beta)_* \mathcal{L}^n = (|\cdot|_\beta)_* \mathcal{L}^n$. -/
theorem map_betaDist_volume [NeZero n] {β : Fin n → ℝ} (hβ : Metric.IsBetaWeight β)
    (x : EuclideanSpace ℝ (Fin n)) :
    Measure.map (Metric.betaDist β x) (volume : Measure (EuclideanSpace ℝ (Fin n))) =
      ((n : ℝ≥0∞) * betaBallUnitVolume β) •
        (volume.restrict (Set.Ioi (0 : ℝ))).withDensity
          (fun t ↦ ENNReal.ofReal (t ^ (n - 1 : ℕ))) := by
  have hcomp : Metric.betaDist β x = Metric.betaNorm β ∘ (fun y ↦ x - y) :=
    funext fun y ↦ Metric.betaDist_def β x y
  have hmeas_sub : Measurable (fun y : EuclideanSpace ℝ (Fin n) ↦ x - y) :=
    measurable_const.sub measurable_id
  rw [hcomp, ← Measure.map_map (Metric.measurable_betaNorm hβ) hmeas_sub,
    (Measure.measurePreserving_sub_left volume x).map_eq, map_betaNorm_volume hβ]

/-- Radial lower Lebesgue integration for functions of `PaperLib.Metric.betaNorm β` ($n \ge 1$). -/
theorem lintegral_comp_betaNorm [NeZero n] {β : Fin n → ℝ} (hβ : Metric.IsBetaWeight β)
    {g : ℝ → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ y : EuclideanSpace ℝ (Fin n), g (Metric.betaNorm β y) =
      ((n : ℝ≥0∞) * betaBallUnitVolume β) *
        ∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal (t ^ (n - 1 : ℕ)) * g t := by
  rw [← lintegral_map hg (Metric.measurable_betaNorm hβ), map_betaNorm_volume hβ,
    lintegral_smul_measure, smul_eq_mul,
    lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) hg]; rfl

/-- Radial lower Lebesgue integration for functions of `PaperLib.Metric.betaDist β x`
($n \ge 1$). -/
theorem lintegral_comp_betaDist [NeZero n] {β : Fin n → ℝ} (hβ : Metric.IsBetaWeight β)
    (x : EuclideanSpace ℝ (Fin n)) {g : ℝ → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ y : EuclideanSpace ℝ (Fin n), g (Metric.betaDist β x y) =
      ((n : ℝ≥0∞) * betaBallUnitVolume β) *
        ∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal (t ^ (n - 1 : ℕ)) * g t := by
  have hmeas : Measurable (Metric.betaDist β x) :=
    (show Metric.betaDist β x = Metric.betaNorm β ∘ (fun y ↦ x - y) from
      funext (Metric.betaDist_def β x)) ▸
      (Metric.measurable_betaNorm hβ).comp (measurable_const.sub measurable_id)
  rw [← lintegral_map hg hmeas, map_betaDist_volume hβ x, lintegral_smul_measure, smul_eq_mul,
    lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) hg]; rfl

/-- Radial lower Lebesgue integration over an open $\beta$-ball $B_\beta(x, R)$,
expressed as a one-dimensional integral over `Set.Ioo 0 R`. -/
theorem setLIntegral_betaBall_comp_betaDist [NeZero n] {β : Fin n → ℝ}
    (hβ : Metric.IsBetaWeight β) (x : EuclideanSpace ℝ (Fin n)) (R : ℝ)
    {g : ℝ → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ y in Metric.betaBall β x R, g (Metric.betaDist β x y) =
      ((n : ℝ≥0∞) * betaBallUnitVolume β) *
        ∫⁻ t in Set.Ioo (0 : ℝ) R, ENNReal.ofReal (t ^ (n - 1 : ℕ)) * g t := by
  have hind : ∀ y : EuclideanSpace ℝ (Fin n),
      (Metric.betaBall β x R).indicator (fun z ↦ g (Metric.betaDist β x z)) y =
        (Set.Iio R).indicator g (Metric.betaDist β x y) := fun y ↦ by
    by_cases hy : Metric.betaDist β x y < R
    · rw [indicator_of_mem (Metric.mem_betaBall_iff.mpr hy), indicator_of_mem hy]
    · rw [indicator_of_notMem (mt Metric.mem_betaBall_iff.mp hy), indicator_of_notMem hy]
  rw [← lintegral_indicator (Metric.measurableSet_betaBall hβ x R), lintegral_congr hind,
    lintegral_comp_betaDist hβ x (hg.indicator measurableSet_Iio)]
  congr 1
  have hmul_ind : (fun t : ℝ ↦ ENNReal.ofReal (t ^ (n - 1 : ℕ)) * (Set.Iio R).indicator g t) =
      (Set.Iio R).indicator (fun t : ℝ ↦ ENNReal.ofReal (t ^ (n - 1 : ℕ)) * g t) := by
    ext t; by_cases ht : t < R <;> simp [indicator, ht]
  rw [hmul_ind, lintegral_indicator measurableSet_Iio, Measure.restrict_restrict measurableSet_Iio,
    show Iio R ∩ Ioi (0 : ℝ) = Ioo (0 : ℝ) R from by
      ext t; simp only [mem_inter_iff, mem_Iio, mem_Ioi, mem_Ioo]; exact and_comm]

/-- Radial lower Lebesgue integration over an open $\beta$-ball $B_\beta(x, R)$,
expressed as a one-dimensional integral over `Set.Ioc 0 R`. -/
theorem setLIntegral_betaBall_comp_betaDist_Ioc [NeZero n] {β : Fin n → ℝ}
    (hβ : Metric.IsBetaWeight β) (x : EuclideanSpace ℝ (Fin n)) (R : ℝ)
    {g : ℝ → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ y in Metric.betaBall β x R, g (Metric.betaDist β x y) =
      ((n : ℝ≥0∞) * betaBallUnitVolume β) *
        ∫⁻ t in Set.Ioc (0 : ℝ) R, ENNReal.ofReal (t ^ (n - 1 : ℕ)) * g t := by
  rw [setLIntegral_betaBall_comp_betaDist hβ x R hg, setLIntegral_congr Ioo_ae_eq_Ioc]

/-- Radial lower Lebesgue integration over a closed $\beta$-ball $\overline{B}_\beta(x, R)$
($R \ge 0$). -/
theorem setLIntegral_betaClosedBall_comp_betaDist [NeZero n] {β : Fin n → ℝ}
    (hβ : Metric.IsBetaWeight β) (x : EuclideanSpace ℝ (Fin n)) {R : ℝ} (hR : 0 ≤ R)
    {g : ℝ → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ y in Metric.betaClosedBall β x R, g (Metric.betaDist β x y) =
      ((n : ℝ≥0∞) * betaBallUnitVolume β) *
        ∫⁻ t in Set.Ioc (0 : ℝ) R, ENNReal.ofReal (t ^ (n - 1 : ℕ)) * g t := by
  have hae : (Metric.betaClosedBall β x R : Set (EuclideanSpace ℝ (Fin n))) =ᵐ[volume]
      Metric.betaBall β x R := by
    refine ae_eq_set.mpr ⟨?_, measure_mono_null
      (sdiff_eq_empty.mpr (Metric.betaBall_subset_betaClosedBall β x R) ▸ subset_rfl)
      measure_empty⟩
    have hdiff : Metric.betaClosedBall β x R \ Metric.betaBall β x R =
        {y | Metric.betaDist β x y = R} := by
      ext y; simp only [Set.mem_sdiff, Metric.mem_betaClosedBall_iff, Metric.mem_betaBall_iff,
        not_lt, mem_ofPred_eq]; exact le_antisymm_iff.symm
    rw [hdiff]; exact volume_betaSphere_eq_zero hβ x hR
  rw [setLIntegral_congr hae, setLIntegral_betaBall_comp_betaDist_Ioc hβ x R hg]

section BochnerRadial
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

private lemma mul_lt_top_iff_of_pos_ne_top {c a : ℝ≥0∞} (hc0 : c ≠ 0) (hc_top : c ≠ ∞) :
    c * a < ∞ ↔ a < ∞ :=
  ⟨fun h ↦ (ENNReal.mul_lt_top_iff.mp h).elim (fun h' ↦ h'.2) fun h' ↦
      h'.elim (fun hc ↦ absurd hc hc0) (fun ha0 ↦ ha0 ▸ ENNReal.zero_lt_top),
    fun ha ↦ ENNReal.mul_lt_top hc_top.lt_top ha⟩

/-- Radial Bochner integrability criterion on $\mathbb{R}^n$ for measurable $g : \mathbb{R} \to F$
composed with `PaperLib.Metric.betaDist β x`. -/
theorem integrable_comp_betaDist_iff [NeZero n] {β : Fin n → ℝ} (hβ : Metric.IsBetaWeight β)
    (x : EuclideanSpace ℝ (Fin n)) {g : ℝ → F} (hg : StronglyMeasurable g) :
    Integrable (fun y ↦ g (Metric.betaDist β x y)) (volume : Measure (EuclideanSpace ℝ (Fin n))) ↔
      IntegrableOn (fun t : ℝ ↦ (t ^ (n - 1 : ℕ)) • g t) (Set.Ioi (0 : ℝ)) := by
  have hmeas_d : Measurable (Metric.betaDist β x) :=
    (show Metric.betaDist β x = Metric.betaNorm β ∘ (fun y ↦ x - y) from
      funext (Metric.betaDist_def β x)) ▸
      (Metric.measurable_betaNorm hβ).comp (measurable_const.sub measurable_id)
  have hL : AEStronglyMeasurable (fun y ↦ g (Metric.betaDist β x y)) volume :=
    (hg.comp_measurable hmeas_d).aestronglyMeasurable
  have hR : AEStronglyMeasurable (fun t : ℝ ↦ (t ^ (n - 1 : ℕ)) • g t)
      (volume.restrict (Set.Ioi (0 : ℝ))) :=
    ((continuous_pow (n - 1)).stronglyMeasurable.smul hg).aestronglyMeasurable
  have hlint : ∫⁻ y, ‖g (Metric.betaDist β x y)‖ₑ =
      ((n : ℝ≥0∞) * betaBallUnitVolume β) *
        ∫⁻ t in Set.Ioi (0 : ℝ), ‖(t ^ (n - 1 : ℕ)) • g t‖ₑ := by
    rw [lintegral_comp_betaDist hβ x hg.eNorm]
    congr 1; refine setLIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
    rw [eNorm_smul, Real.eNorm_eq_ofReal (pow_nonneg ht.le _)]
  rw [Integrable, IntegrableOn, Integrable, HasFiniteIntegral, HasFiniteIntegral]
  simp only [hL, hR, true_and, hlint]
  exact mul_lt_top_iff_of_pos_ne_top
    (ENNReal.mul_pos (Nat.cast_ne_zero.mpr (NeZero.ne n)) (betaBallUnitVolume_ne_zero hβ)).ne'
    (ENNReal.mul_ne_top (ENNReal.natCast_ne_top n) (betaBallUnitVolume_ne_top hβ))

/-- Radial Bochner integrability criterion on an open $\beta$-ball $B_\beta(x, R)$
for measurable $g : \mathbb{R} \to F$ composed with `PaperLib.Metric.betaDist β x`. -/
theorem integrableOn_betaBall_comp_betaDist_iff [NeZero n] {β : Fin n → ℝ}
    (hβ : Metric.IsBetaWeight β) (x : EuclideanSpace ℝ (Fin n)) (R : ℝ)
    {g : ℝ → F} (hg : StronglyMeasurable g) :
    IntegrableOn (fun y ↦ g (Metric.betaDist β x y)) (Metric.betaBall β x R) ↔
      IntegrableOn (fun t : ℝ ↦ (t ^ (n - 1 : ℕ)) • g t) (Set.Ioo (0 : ℝ) R) := by
  have hmeas_d : Measurable (Metric.betaDist β x) :=
    (show Metric.betaDist β x = Metric.betaNorm β ∘ (fun y ↦ x - y) from
      funext (Metric.betaDist_def β x)) ▸
      (Metric.measurable_betaNorm hβ).comp (measurable_const.sub measurable_id)
  have hL : AEStronglyMeasurable (fun y ↦ g (Metric.betaDist β x y))
      (volume.restrict (Metric.betaBall β x R)) :=
    (hg.comp_measurable hmeas_d).aestronglyMeasurable
  have hR : AEStronglyMeasurable (fun t : ℝ ↦ (t ^ (n - 1 : ℕ)) • g t)
      (volume.restrict (Set.Ioo (0 : ℝ) R)) :=
    ((continuous_pow (n - 1)).stronglyMeasurable.smul hg).aestronglyMeasurable
  have hlint : ∫⁻ y in Metric.betaBall β x R, ‖g (Metric.betaDist β x y)‖ₑ =
      ((n : ℝ≥0∞) * betaBallUnitVolume β) *
        ∫⁻ t in Set.Ioo (0 : ℝ) R, ‖(t ^ (n - 1 : ℕ)) • g t‖ₑ := by
    rw [setLIntegral_betaBall_comp_betaDist hβ x R hg.eNorm]
    congr 1; refine setLIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
    rw [eNorm_smul, Real.eNorm_eq_ofReal (pow_nonneg ht.1.le _)]
  rw [IntegrableOn, IntegrableOn, Integrable, Integrable, HasFiniteIntegral, HasFiniteIntegral]
  simp only [hL, hR, true_and, hlint]
  exact mul_lt_top_iff_of_pos_ne_top
    (ENNReal.mul_pos (Nat.cast_ne_zero.mpr (NeZero.ne n)) (betaBallUnitVolume_ne_zero hβ)).ne'
    (ENNReal.mul_ne_top (ENNReal.natCast_ne_top n) (betaBallUnitVolume_ne_top hβ))

/-- Global radial Bochner integration formula for `PaperLib.Metric.betaDist β x` ($n \ge 1$). -/
theorem integral_comp_betaDist [NeZero n] {β : Fin n → ℝ} (hβ : Metric.IsBetaWeight β)
    (x : EuclideanSpace ℝ (Fin n)) {g : ℝ → F} (hg : StronglyMeasurable g) :
    ∫ y : EuclideanSpace ℝ (Fin n), g (Metric.betaDist β x y) =
      ((n : ℝ) * (betaBallUnitVolume β).toReal) •
        ∫ t in Set.Ioi (0 : ℝ), (t ^ (n - 1 : ℕ)) • g t := by
  have hmeas_d : Measurable (Metric.betaDist β x) :=
    (show Metric.betaDist β x = Metric.betaNorm β ∘ (fun y ↦ x - y) from
      funext (Metric.betaDist_def β x)) ▸
      (Metric.measurable_betaNorm hβ).comp (measurable_const.sub measurable_id)
  rw [← integral_map hmeas_d.aemeasurable hg.aestronglyMeasurable, map_betaDist_volume hβ x,
    integral_smul_measure, ENNReal.toReal_mul, ENNReal.toReal_natCast,
    integral_withDensity_eq_integral_toReal_smul (by fun_prop)
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  congr 1; refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
  rw [ENNReal.toReal_ofReal (pow_nonneg ht.le _)]

/-- Radial Bochner integration formula over an open $\beta$-ball $B_\beta(x, R)$ ($n \ge 1$). -/
theorem setIntegral_betaBall_comp_betaDist [NeZero n] {β : Fin n → ℝ}
    (hβ : Metric.IsBetaWeight β) (x : EuclideanSpace ℝ (Fin n)) (R : ℝ)
    {g : ℝ → F} (hg : StronglyMeasurable g) :
    ∫ y in Metric.betaBall β x R, g (Metric.betaDist β x y) =
      ((n : ℝ) * (betaBallUnitVolume β).toReal) •
        ∫ t in Set.Ioo (0 : ℝ) R, (t ^ (n - 1 : ℕ)) • g t := by
  have hind : ∀ y : EuclideanSpace ℝ (Fin n),
      (Metric.betaBall β x R).indicator (fun z ↦ g (Metric.betaDist β x z)) y =
        (Set.Iio R).indicator g (Metric.betaDist β x y) := fun y ↦ by
    by_cases hy : Metric.betaDist β x y < R
    · rw [indicator_of_mem (Metric.mem_betaBall_iff.mpr hy), indicator_of_mem hy]
    · rw [indicator_of_notMem (mt Metric.mem_betaBall_iff.mp hy), indicator_of_notMem hy]
  rw [← integral_indicator (Metric.measurableSet_betaBall hβ x R), integral_congr_ae
    (ae_of_all _ hind), integral_comp_betaDist hβ x (hg.indicator measurableSet_Iio)]
  congr 1
  have hsmul : (fun t : ℝ ↦ (t ^ (n - 1 : ℕ)) • (Set.Iio R).indicator g t) =
      (Set.Iio R).indicator (fun t : ℝ ↦ (t ^ (n - 1 : ℕ)) • g t) := by
    ext t; by_cases ht : t < R <;> simp [indicator, ht]
  rw [hsmul, integral_indicator measurableSet_Iio, Measure.restrict_restrict measurableSet_Iio,
    show Iio R ∩ Ioi (0 : ℝ) = Ioo (0 : ℝ) R from by
      ext t; simp only [mem_inter_iff, mem_Iio, mem_Ioi, mem_Ioo]; exact and_comm]

end BochnerRadial

end RadialPushforward

/-! ### 3. Dyadic $\beta$-Shells (`\label{thm:abd-volume-radial}`) -/

section DyadicShells
variable {n : ℕ}

/-- The $k$-th dyadic $\beta$-shell
$A_\beta(x, r; k) = B_\beta(x, r / 2^k) \setminus B_\beta(x, r / 2^{k+1})$. -/
noncomputable def betaDyadicShell (β : Fin n → ℝ) (x : EuclideanSpace ℝ (Fin n)) (r : ℝ)
    (k : ℕ) : Set (EuclideanSpace ℝ (Fin n)) :=
  Metric.betaBall β x (r / (2 : ℝ) ^ k) \ Metric.betaBall β x (r / (2 : ℝ) ^ (k + 1))

theorem betaDyadicShell_def (β : Fin n → ℝ) (x : EuclideanSpace ℝ (Fin n)) (r : ℝ) (k : ℕ) :
    betaDyadicShell β x r k =
      Metric.betaBall β x (r / (2 : ℝ) ^ k) \ Metric.betaBall β x (r / (2 : ℝ) ^ (k + 1)) := by rfl

@[grind =] theorem mem_betaDyadicShell_iff {β : Fin n → ℝ} {x y : EuclideanSpace ℝ (Fin n)}
    {r : ℝ} {k : ℕ} :
    y ∈ betaDyadicShell β x r k ↔
      r / (2 : ℝ) ^ (k + 1) ≤ Metric.betaDist β x y ∧ Metric.betaDist β x y < r / (2 : ℝ) ^ k := by
  simp only [betaDyadicShell_def, Set.mem_sdiff, Metric.mem_betaBall_iff, not_lt, and_comm]

theorem measurableSet_betaDyadicShell {β : Fin n → ℝ} (hβ : Metric.IsBetaWeight β)
    (x : EuclideanSpace ℝ (Fin n)) (r : ℝ) (k : ℕ) :
    MeasurableSet (betaDyadicShell β x r k) :=
  (Metric.measurableSet_betaBall hβ x _).diff (Metric.measurableSet_betaBall hβ x _)

/-- The dyadic $\beta$-shells $A_\beta(x, r; k)$ ($k \in \mathbb{N}$) are pairwise disjoint for
every $r \ge 0$. -/
theorem pairwiseDisjoint_betaDyadicShell (β : Fin n → ℝ) (x : EuclideanSpace ℝ (Fin n))
    {r : ℝ} (hr : 0 ≤ r) : Pairwise (Function.onFun Disjoint (betaDyadicShell β x r)) := by
  intro i j hij; rw [Function.onFun, Set.disjoint_left]; intro y hyi hyj
  rw [mem_betaDyadicShell_iff] at hyi hyj
  rcases hij.lt_or_gt with hlt | hgt
  · have := div_le_div_of_nonneg_left hr (by positivity : (0 : ℝ) < (2 : ℝ) ^ (i + 1))
      (pow_le_pow_right₀ one_le_two (Nat.succ_le_of_lt hlt))
    linarith [hyi.1, hyj.2]
  · have := div_le_div_of_nonneg_left hr (by positivity : (0 : ℝ) < (2 : ℝ) ^ (j + 1))
      (pow_le_pow_right₀ one_le_two (Nat.succ_le_of_lt hgt))
    linarith [hyj.1, hyi.2]

/-- Exhaustion of the punctured open $\beta$-ball $B_\beta(x, r) \setminus \{x\}$ by dyadic
$\beta$-shells ($n \ge 1$, $r > 0$). -/
theorem iUnion_betaDyadicShell_eq_diff_singleton [NeZero n] {β : Fin n → ℝ}
    (hβ : Metric.IsBetaWeight β) (x : EuclideanSpace ℝ (Fin n)) {r : ℝ} (hr : 0 < r) :
    (⋃ k : ℕ, betaDyadicShell β x r k) = Metric.betaBall β x r \ {x} := by
  ext y
  simp only [mem_iUnion, mem_betaDyadicShell_iff, Set.mem_sdiff, Metric.mem_betaBall_iff,
    mem_singleton_iff]
  constructor
  · rintro ⟨k, hlow, hhigh⟩
    have hpos : 0 < r / (2 : ℝ) ^ (k + 1) := by positivity
    refine ⟨hhigh.trans_le (div_le_self hr.le (one_le_pow₀ one_le_two)), fun hyx ↦ ?_⟩
    subst hyx; rw [Metric.betaDist_self hβ] at hlow; linarith
  · rintro ⟨hlt, hne⟩
    have hd_pos : 0 < Metric.betaDist β x y := Metric.betaDist_pos_of_ne hβ (Ne.symm hne)
    have h1 : 1 < r / Metric.betaDist β x y := (one_lt_div hd_pos).mpr hlt
    have hex : ∃ m : ℕ, r / Metric.betaDist β x y ≤ (2 : ℝ) ^ m := by
      obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt (r / Metric.betaDist β x y) one_lt_two
      exact ⟨m, hm.le⟩
    classical
    let m : ℕ := Nat.find hex
    have hm_le : r / Metric.betaDist β x y ≤ (2 : ℝ) ^ m := Nat.find_spec hex
    have hm_pos : 0 < m := by
      by_contra h0
      rw [Nat.eq_zero_of_not_pos h0, pow_zero] at hm_le; linarith
    refine ⟨m - 1, ?_, ?_⟩
    · rw [Nat.sub_add_cancel hm_pos, div_le_iff₀ (by positivity), mul_comm]
      exact (div_le_iff₀ hd_pos).mp hm_le
    · have hlt_prev : (2 : ℝ) ^ (m - 1) < r / Metric.betaDist β x y :=
        not_le.mp (Nat.find_min hex (Nat.sub_lt hm_pos zero_lt_one))
      rw [lt_div_iff₀ (by positivity), mul_comm]
      exact (lt_div_iff₀ hd_pos).mp hlt_prev

/-- Exact Lebesgue volume of the $k$-th dyadic $\beta$-shell ($n \ge 1$, $r \ge 0$). -/
theorem volume_betaDyadicShell [NeZero n] {β : Fin n → ℝ} (hβ : Metric.IsBetaWeight β)
    (x : EuclideanSpace ℝ (Fin n)) {r : ℝ} (hr : 0 ≤ r) (k : ℕ) :
    volume (betaDyadicShell β x r k) =
      ENNReal.ofReal ((r / (2 : ℝ) ^ k) ^ n * (1 - (2 : ℝ)⁻¹ ^ n)) * betaBallUnitVolume β := by
  have hsub : Metric.betaBall β x (r / (2 : ℝ) ^ (k + 1)) ⊆
      Metric.betaBall β x (r / (2 : ℝ) ^ k) :=
    Metric.betaBall_mono β x (div_le_div_of_nonneg_left hr (by positivity)
      (pow_le_pow_right₀ one_le_two (Nat.le_succ k)))
  have hfin : volume (Metric.betaBall β x (r / (2 : ℝ) ^ (k + 1))) ≠ ∞ := by
    rw [volume_betaBall hβ x (by positivity)]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (betaBallUnitVolume_ne_top hβ)
  rw [betaDyadicShell_def,
    measure_sdiff hsub (Metric.measurableSet_betaBall hβ x _).nullMeasurableSet hfin,
    volume_betaBall hβ x (by positivity), volume_betaBall hβ x (by positivity),
    ← ENNReal.sub_mul (fun _ _ ↦ betaBallUnitVolume_ne_top hβ),
    ← ENNReal.ofReal_sub _ (by positivity)]
  congr 2
  rw [pow_succ, ← div_div, div_eq_mul_inv (r / (2 : ℝ) ^ k) 2, mul_pow, mul_sub, mul_one]

/-- Dyadic shell decomposition of lower Lebesgue integrals over $B_\beta(x, r)$ ($n \ge 1$,
$r > 0$). -/
theorem setLIntegral_betaBall_eq_tsum_betaDyadicShell [NeZero n] {β : Fin n → ℝ}
    (hβ : Metric.IsBetaWeight β) (x : EuclideanSpace ℝ (Fin n)) {r : ℝ} (hr : 0 < r)
    (f : EuclideanSpace ℝ (Fin n) → ℝ≥0∞) :
    ∫⁻ y in Metric.betaBall β x r, f y =
      ∑' k : ℕ, ∫⁻ y in betaDyadicShell β x r k, f y := by
  have hae : (Metric.betaBall β x r : Set (EuclideanSpace ℝ (Fin n))) =ᵐ[volume]
      Metric.betaBall β x r \ {x} :=
    (sdiff_null_ae_eq_self (measure_singleton x)).symm
  rw [setLIntegral_congr hae, ← iUnion_betaDyadicShell_eq_diff_singleton hβ x hr,
    lintegral_iUnion (measurableSet_betaDyadicShell hβ x r)
      (pairwiseDisjoint_betaDyadicShell β x hr.le)]

/-- Dyadic shell decomposition of Bochner integrals over $B_\beta(x, r)$ ($n \ge 1$, $r > 0$) for
any function integrable on $B_\beta(x, r)$. -/
theorem setIntegral_betaBall_eq_tsum_betaDyadicShell {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [NeZero n] {β : Fin n → ℝ} (hβ : Metric.IsBetaWeight β)
    (x : EuclideanSpace ℝ (Fin n)) {r : ℝ} (hr : 0 < r)
    {f : EuclideanSpace ℝ (Fin n) → F} (hf : IntegrableOn f (Metric.betaBall β x r)) :
    ∫ y in Metric.betaBall β x r, f y =
      ∑' k : ℕ, ∫ y in betaDyadicShell β x r k, f y := by
  have hae : (Metric.betaBall β x r : Set (EuclideanSpace ℝ (Fin n))) =ᵐ[volume]
      Metric.betaBall β x r \ {x} :=
    (sdiff_null_ae_eq_self (measure_singleton x)).symm
  have hf_union : IntegrableOn f (⋃ k : ℕ, betaDyadicShell β x r k) := by
    rw [iUnion_betaDyadicShell_eq_diff_singleton hβ x hr]; exact hf.mono_set sdiff_subset
  rw [setIntegral_congr_set hae, ← iUnion_betaDyadicShell_eq_diff_singleton hβ x hr,
    integral_iUnion (measurableSet_betaDyadicShell hβ x r)
      (pairwiseDisjoint_betaDyadicShell β x hr.le) hf_union]

end DyadicShells

/-! ### 4. Equal-Weight Gradient Subrepresentation (`\label{prop:abd-grad-subrepr}`) -/

section EqualWeightSubrepr
variable {n : ℕ}

/-- Equal-weight gradient subrepresentation by the intrinsic order-$1$ $\beta$-Riesz potential
($n \ge 1$, $\beta_k = c \ge 1/2$): there exists $0 < C < \infty$ depending only on $(n, c)$ such
that every $u \in C_c^1(\mathbb{R}^n)$ satisfies
$|u(x)| \le C \int_{\mathbb{R}^n} \|\nabla u(y)\| \, |x - y|_\beta^{1 - n} \, \mathrm{d}y$
for all $x \in \mathbb{R}^n$. -/
theorem exists_enorm_le_lintegral_fderiv_betaDist_of_const_weight [NeZero n] {c : ℝ}
    (hc : (1 / 2 : ℝ) ≤ c) :
    let β : Fin n → ℝ := fun _ ↦ c
    ∃ C : ℝ≥0∞, 0 < C ∧ C < ∞ ∧
      ∀ (u : EuclideanSpace ℝ (Fin n) → ℝ), ContDiff ℝ 1 u → HasCompactSupport u →
        ∀ x : EuclideanSpace ℝ (Fin n),
          ‖u x‖ₑ ≤ C * ∫⁻ y, ‖fderiv ℝ u y‖ₑ *
            ENNReal.ofReal (Metric.betaDist β x y ^ (1 - (n : ℝ))) := by
  intro β
  have : Nontrivial (EuclideanSpace ℝ (Fin n)) :=
    ⟨⟨0, WithLp.toLp 2 (fun _ : Fin n ↦ (1 : ℝ)), fun h ↦ by
      have h0 := congrArg (fun z : EuclideanSpace ℝ (Fin n) ↦ z 0) h; norm_num at h0⟩⟩
  obtain ⟨c₁, c₂, hc₁, hc₂, heq⟩ :=
    Metric.exists_norm_equiv_betaNorm_of_const_weight (β := β) hc (fun _ ↦ rfl)
  set ω : ℝ := volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1)
  have hω_pos : 0 < ω := Metric.measureReal_ball_pos volume 0 one_pos
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
  let K : ℝ := ((n : ℝ) * ω)⁻¹ * c₂ ^ ((n : ℝ) - 1)
  refine ⟨ENNReal.ofReal K, ENNReal.ofReal_pos.mpr (by positivity), ENNReal.ofReal_lt_top,
    fun u hu hsupp x ↦ ?_⟩
  have hpot := TauCeti.enorm_le_lintegral_enorm_fderiv_mul_enorm_sub_rpow
    (μ := (volume : Measure (EuclideanSpace ℝ (Fin n)))) hu hsupp x
  rw [finrank_euclideanSpace_fin] at hpot
  have hpt : ∀ᵐ y : EuclideanSpace ℝ (Fin n) ∂volume,
      ‖fderiv ℝ u y‖ₑ * ‖x - y‖ₑ ^ (1 - (n : ℝ)) ≤
        ENNReal.ofReal (c₂ ^ ((n : ℝ) - 1)) *
          (‖fderiv ℝ u y‖ₑ * ENNReal.ofReal (Metric.betaDist β x y ^ (1 - (n : ℝ)))) := by
    have hne : ∀ᵐ y : EuclideanSpace ℝ (Fin n) ∂volume, y ≠ x := by rw [ae_iff]; simp
    filter_upwards [hne] with y hy
    have hnorm_pos : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm hy))
    have hβ_pos : 0 < Metric.betaDist β x y :=
      lt_of_lt_of_le (mul_pos hc₁ hnorm_pos) (Metric.betaDist_def β x y ▸ (heq (x - y)).1)
    have hpow_le : ‖x - y‖ ^ (1 - (n : ℝ)) ≤
        c₂ ^ ((n : ℝ) - 1) * Metric.betaDist β x y ^ (1 - (n : ℝ)) := by
      have hexp_nn : 0 ≤ (n : ℝ) - 1 := by
        have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast NeZero.pos n
        linarith
      have h1 : Metric.betaDist β x y ^ ((n : ℝ) - 1) ≤ (c₂ * ‖x - y‖) ^ ((n : ℝ) - 1) :=
        Real.rpow_le_rpow hβ_pos.le (Metric.betaDist_def β x y ▸ (heq (x - y)).2) hexp_nn
      rw [Real.mul_rpow hc₂.le hnorm_pos.le] at h1
      have hβp : 0 < Metric.betaDist β x y ^ ((n : ℝ) - 1) := Real.rpow_pos_of_pos hβ_pos _
      have hnp : 0 < ‖x - y‖ ^ ((n : ℝ) - 1) := Real.rpow_pos_of_pos hnorm_pos _
      rw [show (1 : ℝ) - (n : ℝ) = -((n : ℝ) - 1) by ring, Real.rpow_neg hnorm_pos.le,
        Real.rpow_neg hβ_pos.le, ← one_div, ← div_eq_mul_inv, div_le_div_iff₀ hnp hβp]
      simpa [one_mul, mul_comm] using h1
    rw [(ofReal_norm (x - y)).symm, ENNReal.ofReal_rpow_of_pos hnorm_pos]
    calc ‖fderiv ℝ u y‖ₑ * ENNReal.ofReal (‖x - y‖ ^ (1 - (n : ℝ)))
      _ ≤ ‖fderiv ℝ u y‖ₑ * ENNReal.ofReal (c₂ ^ ((n : ℝ) - 1) *
            Metric.betaDist β x y ^ (1 - (n : ℝ))) :=
        mul_le_mul_right (ENNReal.ofReal_le_ofReal hpow_le) _
      _ = ENNReal.ofReal (c₂ ^ ((n : ℝ) - 1)) *
            (‖fderiv ℝ u y‖ₑ * ENNReal.ofReal (Metric.betaDist β x y ^ (1 - (n : ℝ)))) := by
        rw [ENNReal.ofReal_mul (Real.rpow_nonneg hc₂.le _)]; ring
  calc ‖u x‖ₑ
    _ ≤ ENNReal.ofReal (((n : ℝ) * ω)⁻¹) *
          ∫⁻ y, ‖fderiv ℝ u y‖ₑ * ‖x - y‖ₑ ^ (1 - (n : ℝ)) := hpot
    _ ≤ ENNReal.ofReal (((n : ℝ) * ω)⁻¹) *
          ∫⁻ y, ENNReal.ofReal (c₂ ^ ((n : ℝ) - 1)) *
            (‖fderiv ℝ u y‖ₑ * ENNReal.ofReal (Metric.betaDist β x y ^ (1 - (n : ℝ)))) :=
      mul_le_mul_right (lintegral_mono_ae hpt) _
    _ = ENNReal.ofReal K *
          ∫⁻ y, ‖fderiv ℝ u y‖ₑ * ENNReal.ofReal (Metric.betaDist β x y ^ (1 - (n : ℝ))) := by
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← mul_assoc,
        ← ENNReal.ofReal_mul (by positivity)]

end EqualWeightSubrepr

/-! ### 5. Anisotropic Counterexample (`\label{ex:abd-anisotropic-grad-fail}`) -/

section AnisotropicCounterexample

private lemma setLIntegral_Icc_abs_rpow_neg_three_fourths {ε : ℝ} (hε : 0 < ε) :
    ∫⁻ t in Set.Icc (-ε) ε, ENNReal.ofReal (|t| ^ (-(3 / 4 : ℝ))) =
      ENNReal.ofReal (8 * ε ^ (1 / 4 : ℝ)) := by
  have hpos_part : ∫⁻ t in Set.Ioo (0 : ℝ) ε, ENNReal.ofReal (|t| ^ (-(3 / 4 : ℝ))) =
      ENNReal.ofReal (4 * ε ^ (1 / 4 : ℝ)) := by
    have hIoo : ∫⁻ t in Set.Ioo (0 : ℝ) ε, ENNReal.ofReal (t ^ (-(3 / 4 : ℝ))) =
        ENNReal.ofReal (4 * ε ^ (1 / 4 : ℝ)) := by
      rw [TauCeti.lintegral_ofReal_rpow_Ioo (by norm_num) hε.le]; congr 1; norm_num; ring
    rw [← hIoo]
    exact setLIntegral_congr_fun measurableSet_Ioo fun t ht ↦ by rw [abs_of_pos ht.1]
  have hneg_part : ∫⁻ t in Set.Ioo (-ε) (0 : ℝ), ENNReal.ofReal (|t| ^ (-(3 / 4 : ℝ))) =
      ENNReal.ofReal (4 * ε ^ (1 / 4 : ℝ)) := by
    have hpre : Set.Ioo (-ε) (0 : ℝ) = Neg.neg ⁻¹' Set.Ioo (0 : ℝ) ε := by
      ext t; simp only [mem_Ioo, mem_preimage]
      constructor <;> intro h <;> constructor <;> linarith
    have hmp := (Measure.measurePreserving_neg (volume : Measure ℝ)).setLIntegral_comp_preimage_emb
      (MeasurableEquiv.neg ℝ).measurableEmbedding
      (fun t : ℝ ↦ ENNReal.ofReal (|t| ^ (-(3 / 4 : ℝ)))) (Set.Ioo (0 : ℝ) ε)
    simp only [abs_neg] at hmp
    rw [hpre, hmp, hpos_part]
  have hae : (Set.Icc (-ε) ε : Set ℝ) =ᵐ[volume] Set.Ioo (-ε) 0 ∪ Set.Ioo 0 ε := by
    have h2 : Set.Ioo (-ε) ε \ {0} = Set.Ioo (-ε) 0 ∪ Set.Ioo 0 ε := by
      ext t; simp only [Set.mem_sdiff, mem_Ioo, mem_singleton_iff, mem_union]
      refine ⟨fun ⟨⟨h1, h2⟩, h0⟩ ↦ (lt_or_gt_of_ne h0).elim (fun h ↦ Or.inl ⟨h1, h⟩)
          (fun h ↦ Or.inr ⟨h, h2⟩),
        fun h ↦ h.elim (fun ⟨h1, h2⟩ ↦ ⟨⟨h1, h2.trans hε⟩, h2.ne⟩)
          (fun ⟨h1, h2⟩ ↦ ⟨⟨(neg_lt_zero.mpr hε).trans h1, h2⟩, h1.ne'⟩)⟩
    exact Ioo_ae_eq_Icc.symm.trans ((sdiff_null_ae_eq_self (measure_singleton (0 : ℝ))).symm.trans
      (by rw [h2]))
  rw [setLIntegral_congr hae,
    lintegral_union measurableSet_Ioo
      (Set.disjoint_left.mpr fun t ht1 ht2 ↦ by linarith [ht1.2, ht2.1]),
    hneg_part, hpos_part, ← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1; ring

private lemma opNorm_fderiv_prod_bump_le (χ : ContDiffBump (0 : ℝ)) {M ε : ℝ}
    (hM_pos : 0 < M) (hderiv_le : ∀ t : ℝ, |deriv (χ : ℝ → ℝ) t| ≤ M)
    (hε_pos : 0 < ε) (hε_le_one : ε ≤ 1) (y : EuclideanSpace ℝ (Fin 2)) :
    ‖fderiv ℝ (fun z : EuclideanSpace ℝ (Fin 2) ↦ χ (z 0 / ε ^ 2) * χ (z 1 / ε)) y‖ ≤
      2 * M * ε ^ (-(2 : ℝ)) := by
  have hχ_le_one : ∀ t : ℝ, |χ t| ≤ 1 := fun t ↦ by
    rw [abs_of_nonneg (χ.nonneg' t)]; exact χ.le_one
  let p0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin 2)
  let p1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (1 : Fin 2)
  have hdχ : ∀ t : ℝ, HasDerivAt (χ : ℝ → ℝ) (deriv (χ : ℝ → ℝ) t) t := fun t ↦
    ((χ.contDiff : ContDiff ℝ (⊤ : ℕ∞) (χ : ℝ → ℝ)).differentiable (by simp) t).hasDerivAt
  have hlin0 : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0 / ε ^ 2)
      ((ε ^ 2)⁻¹ • p0) y := by
    convert (p0.hasFDerivAt (x := y)).const_smul (ε ^ 2)⁻¹ using 1
    ext z; simp [p0, div_eq_inv_mul]
  have hlin1 : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 1 / ε) (ε⁻¹ • p1) y := by
    convert (p1.hasFDerivAt (x := y)).const_smul ε⁻¹ using 1
    ext z; simp [p1, div_eq_inv_mul]
  have hf0 : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ χ (z 0 / ε ^ 2))
      ((deriv (χ : ℝ → ℝ) (y 0 / ε ^ 2) * (ε ^ 2)⁻¹) • p0) y := by
    have h := (hdχ (y 0 / ε ^ 2)).comp_hasFDerivAt y hlin0; rwa [smul_smul] at h
  have hf1 : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ χ (z 1 / ε))
      ((deriv (χ : ℝ → ℝ) (y 1 / ε) * ε⁻¹) • p1) y := by
    have h := (hdχ (y 1 / ε)).comp_hasFDerivAt y hlin1; rwa [smul_smul] at h
  have hfu : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ χ (z 0 / ε ^ 2) * χ (z 1 / ε))
      (χ (y 0 / ε ^ 2) • ((deriv (χ : ℝ → ℝ) (y 1 / ε) * ε⁻¹) • p1) +
        χ (y 1 / ε) • ((deriv (χ : ℝ → ℝ) (y 0 / ε ^ 2) * (ε ^ 2)⁻¹) • p0)) y :=
    hf0.mul hf1
  rw [hfu.fderiv]
  have hproj0 : ‖p0‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ by
    simpa [p0, one_mul] using PiLp.norm_apply_le v (0 : Fin 2)
  have hproj1 : ‖p1‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ by
    simpa [p1, one_mul] using PiLp.norm_apply_le v (1 : Fin 2)
  have hinv_le : ε⁻¹ ≤ (ε ^ 2)⁻¹ := by
    rw [inv_le_inv₀ hε_pos (sq_pos_of_pos hε_pos)]; nlinarith [hε_pos, hε_le_one]
  have he2 : ε ^ (-(2 : ℝ)) = (ε ^ 2)⁻¹ := by
    rw [Real.rpow_neg hε_pos.le, show (2 : ℝ) = (2 : ℕ) from by norm_num, Real.rpow_natCast]
  calc ‖χ (y 0 / ε ^ 2) • ((deriv (χ : ℝ → ℝ) (y 1 / ε) * ε⁻¹) • p1) +
        χ (y 1 / ε) • ((deriv (χ : ℝ → ℝ) (y 0 / ε ^ 2) * (ε ^ 2)⁻¹) • p0)‖
    _ ≤ ‖χ (y 0 / ε ^ 2) • ((deriv (χ : ℝ → ℝ) (y 1 / ε) * ε⁻¹) • p1)‖ +
        ‖χ (y 1 / ε) • ((deriv (χ : ℝ → ℝ) (y 0 / ε ^ 2) * (ε ^ 2)⁻¹) • p0)‖ :=
      norm_add_le _ _
    _ ≤ 1 * (M * ε⁻¹ * 1) + 1 * (M * (ε ^ 2)⁻¹ * 1) := by
      gcongr
      · rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul,
          abs_of_pos (inv_pos.mpr hε_pos)]
        gcongr; exacts [hχ_le_one _, hderiv_le _]
      · rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul,
          abs_of_pos (inv_pos.mpr (sq_pos_of_pos hε_pos))]
        gcongr; exacts [hχ_le_one _, hderiv_le _]
    _ ≤ 2 * M * ε ^ (-(2 : ℝ)) := by rw [he2]; nlinarith [hM_pos, hinv_le]

private lemma support_anisotropic_bump_subset (χ : ContDiffBump (0 : ℝ))
    (hχ_supp : ∀ t : ℝ, 1 ≤ |t| → χ t = 0) {ε : ℝ} (hε_pos : 0 < ε) :
    Function.support (fun y : EuclideanSpace ℝ (Fin 2) ↦ χ (y 0 / ε ^ 2) * χ (y 1 / ε)) ⊆
      {y : EuclideanSpace ℝ (Fin 2) | |y 0| ≤ ε ^ 2 ∧ |y 1| ≤ ε} := fun y hy ↦ by
  rw [Function.mem_support] at hy
  refine ⟨?_, ?_⟩
  · by_contra hgt; push Not at hgt
    have h1 : 1 ≤ |y 0 / ε ^ 2| := by
      rw [abs_div, abs_of_pos (sq_pos_of_pos hε_pos), one_le_div (sq_pos_of_pos hε_pos)]
      exact hgt.le
    exact hy (by simp [hχ_supp _ h1])
  · by_contra hgt; push Not at hgt
    have h1 : 1 ≤ |y 1 / ε| := by
      rw [abs_div, abs_of_pos hε_pos, one_le_div hε_pos]; exact hgt.le
    exact hy (by simp [hχ_supp _ h1])

private lemma lintegral_anisotropic_bump_le (χ : ContDiffBump (0 : ℝ)) {M ε : ℝ}
    (hM_pos : 0 < M) (hderiv_le : ∀ t : ℝ, |deriv (χ : ℝ → ℝ) t| ≤ M)
    (hχ_supp : ∀ t : ℝ, 1 ≤ |t| → χ t = 0) (hε_pos : 0 < ε) (hε_le_one : ε ≤ 1) :
    let β : Fin 2 → ℝ := ![1 / 2, 1]
    let u : EuclideanSpace ℝ (Fin 2) → ℝ := fun y ↦ χ (y 0 / ε ^ 2) * χ (y 1 / ε)
    ∫⁻ y : EuclideanSpace ℝ (Fin 2),
      ‖fderiv ℝ u y‖ₑ * ENNReal.ofReal (Metric.betaDist β 0 y ^ (-(1 : ℝ))) ≤
      ENNReal.ofReal (32 * M * ε ^ (1 / 4 : ℝ)) := by
  intro β u
  let Rbox : Set (EuclideanSpace ℝ (Fin 2)) := {y | |y 0| ≤ ε ^ 2 ∧ |y 1| ≤ ε}
  have hRbox_closed : IsClosed Rbox :=
    (isClosed_le ((PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0).abs) continuous_const).inter
      (isClosed_le ((PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1).abs) continuous_const)
  have hu_supp_sub : Function.support u ⊆ Rbox :=
    support_anisotropic_bump_subset χ hχ_supp hε_pos
  have hfderiv_zero : ∀ y ∉ Rbox, ‖fderiv ℝ u y‖ = 0 := fun y hy ↦ by
    have hev : u =ᶠ[𝓝 y] fun _ ↦ (0 : ℝ) :=
      Filter.mem_of_superset (hRbox_closed.isOpen_compl.mem_nhds hy) fun z hz ↦ by
        by_contra hnz; exact hz (hu_supp_sub hnz)
    rw [hev.fderiv_eq, fderiv_const_apply, norm_zero]
  have hβ_formula : ∀ y : EuclideanSpace ℝ (Fin 2),
      Metric.betaDist β 0 y = (|y 0| ^ 2 + |y 1|) ^ (3 / 4 : ℝ) := fun y ↦ by
    rw [Metric.betaDist_zero_left, Metric.betaNorm_def, Metric.betaCoordSum_def,
      Metric.betaWeightSum_def, Fin.sum_univ_two, Fin.sum_univ_two]
    have hβ0 : β 0 = 1 / 2 := rfl; have hβ1 : β 1 = 1 := by rfl
    rw [hβ0, hβ1, show (1 : ℝ) / (1 / 2 : ℝ) = (2 : ℕ) by norm_num, Real.rpow_natCast,
      show (1 : ℝ) / (1 : ℝ) = 1 by norm_num, Real.rpow_one,
      show ((1 / 2 : ℝ) + 1) / ((2 : ℕ) : ℝ) = 3 / 4 by norm_num]
  let Φ : EuclideanSpace ℝ (Fin 2) ≃ᵐ ℝ × ℝ :=
    (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm.trans MeasurableEquiv.finTwoArrow
  have hΦ_mp : MeasurePreserving Φ (volume : Measure (EuclideanSpace ℝ (Fin 2)))
      (volume.prod volume) :=
    (volume_preserving_finTwoArrow ℝ).comp (PiLp.volume_preserving_ofLp (Fin 2))
  let G : EuclideanSpace ℝ (Fin 2) → ℝ≥0∞ := fun y ↦
    Rbox.indicator (fun z ↦ ENNReal.ofReal (2 * M * ε ^ (-(2 : ℝ))) *
      ENNReal.ofReal (|z 1| ^ (-(3 / 4 : ℝ)))) y
  have hpt_le : ∀ᵐ y : EuclideanSpace ℝ (Fin 2) ∂volume,
      ‖fderiv ℝ u y‖ₑ * ENNReal.ofReal (Metric.betaDist β 0 y ^ (-(1 : ℝ))) ≤ G y := by
    have hnull : volume {y : EuclideanSpace ℝ (Fin 2) | y 1 = 0} = 0 := by
      have hpre : {y : EuclideanSpace ℝ (Fin 2) | y 1 = 0} =
          Φ ⁻¹' (Set.univ ×ˢ ({0} : Set ℝ)) := by ext y; simp [Φ, MeasurableEquiv.finTwoArrow]
      rw [hpre, hΦ_mp.measure_preimage
        (MeasurableSet.univ.prod (measurableSet_singleton 0)).nullMeasurableSet,
        Measure.prod_prod, measure_singleton, mul_zero]
    have hae_nz : ∀ᵐ y : EuclideanSpace ℝ (Fin 2) ∂volume, y 1 ≠ 0 := by
      rw [ae_iff]; simpa using hnull
    filter_upwards [hae_nz] with y hy1
    by_cases hy : y ∈ Rbox
    · simp only [G, indicator_of_mem hy]
      have h1 : ‖fderiv ℝ u y‖ₑ ≤ ENNReal.ofReal (2 * M * ε ^ (-(2 : ℝ))) := by
        rw [← ofReal_norm]
        exact ENNReal.ofReal_le_ofReal
          (opNorm_fderiv_prod_bump_le χ hM_pos hderiv_le hε_pos hε_le_one y)
      have hy1_pos : 0 < |y 1| := abs_pos.mpr hy1
      have hβ_ge : |y 1| ^ (3 / 4 : ℝ) ≤ Metric.betaDist β 0 y := by
        rw [hβ_formula]
        exact Real.rpow_le_rpow (abs_nonneg _) (by linarith [sq_nonneg |y 0|]) (by norm_num)
      have hβ_inv : Metric.betaDist β 0 y ^ (-(1 : ℝ)) ≤ |y 1| ^ (-(3 / 4 : ℝ)) := by
        have h34_pos : 0 < |y 1| ^ (3 / 4 : ℝ) := Real.rpow_pos_of_pos hy1_pos _
        rw [Real.rpow_neg (h34_pos.trans_le hβ_ge).le, Real.rpow_one, Real.rpow_neg hy1_pos.le]
        exact inv_anti₀ h34_pos hβ_ge
      exact mul_le_mul' h1 (ENNReal.ofReal_le_ofReal hβ_inv)
    · simp only [G, indicator_of_notMem hy]
      rw [← ofReal_norm, hfderiv_zero y hy, ENNReal.ofReal_zero, zero_mul]
  let H : ℝ × ℝ → ℝ≥0∞ := fun p ↦
    (Set.Icc (-(ε ^ 2)) (ε ^ 2) ×ˢ Set.Icc (-ε) ε).indicator
      (fun q ↦ ENNReal.ofReal (2 * M * ε ^ (-(2 : ℝ))) *
        ENNReal.ofReal (|q.2| ^ (-(3 / 4 : ℝ)))) p
  have hGH : ∀ y, G y = H (Φ y) := fun y ↦ by
    simp only [G, H, Rbox, mem_ofPred_eq, mem_prod, mem_Icc, abs_le, indicator, Φ,
      MeasurableEquiv.trans_apply, MeasurableEquiv.finTwoArrow_apply]; rfl
  refine (lintegral_mono_ae hpt_le).trans_eq ?_
  rw [lintegral_congr hGH, hΦ_mp.lintegral_comp_emb Φ.measurableEmbedding,
    lintegral_indicator (measurableSet_Icc.prod measurableSet_Icc), ← Measure.prod_restrict,
    lintegral_prod _ (by fun_prop)]
  simp_rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    setLIntegral_Icc_abs_rpow_neg_three_fourths hε_pos]
  rw [setLIntegral_const, Real.volume_Icc, show ε ^ 2 - -(ε ^ 2) = 2 * ε ^ 2 by ring,
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  have he_cancel : ε ^ (-(2 : ℝ)) * (2 * ε ^ 2) = 2 := by
    rw [Real.rpow_neg hε_pos.le, show (2 : ℝ) = (2 : ℕ) from by norm_num, Real.rpow_natCast]
    field_simp [(sq_pos_of_pos hε_pos).ne']
  calc 2 * M * ε ^ (-(2 : ℝ)) * (8 * ε ^ (1 / 4 : ℝ) * (2 * ε ^ 2))
    _ = 16 * M * (ε ^ (-(2 : ℝ)) * (2 * ε ^ 2)) * ε ^ (1 / 4 : ℝ) := by ring
    _ = 32 * M * ε ^ (1 / 4 : ℝ) := by rw [he_cancel]; ring

/-- Failure of the pointwise gradient subrepresentation for the genuinely anisotropic weight
$\beta = (1/2, 1)$ on $\mathbb{R}^2$: there is no finite constant $C < \infty$ such that
$\|u(x)\| \le C \int_{\mathbb{R}^2} \|\nabla u(y)\| \, |x - y|_\beta^{-1} \, \mathrm{d}y$
for all $u \in C_c^\infty(\mathbb{R}^2)$ and $x \in \mathbb{R}^2$. -/
theorem not_exists_gradient_subrepr_anisotropic_fin_two :
    let β : Fin 2 → ℝ := ![1 / 2, 1]
    ¬ ∃ C : ℝ≥0∞, C < ∞ ∧
      ∀ (u : EuclideanSpace ℝ (Fin 2) → ℝ), ContDiff ℝ (⊤ : ℕ∞) u → HasCompactSupport u →
        ∀ x : EuclideanSpace ℝ (Fin 2),
          ‖u x‖ₑ ≤ C * ∫⁻ y, ‖fderiv ℝ u y‖ₑ *
            ENNReal.ofReal (Metric.betaDist β x y ^ (-(1 : ℝ))) := by
  intro β
  rintro ⟨C, hC_lt_top, hbound⟩
  let χ : ContDiffBump (0 : ℝ) := ⟨1 / 2, 1, by norm_num, by norm_num⟩
  have hχ_smooth : ContDiff ℝ (⊤ : ℕ∞) (χ : ℝ → ℝ) := χ.contDiff
  have hχ_zero : χ 0 = 1 := χ.one_of_mem_closedBall (by simp [χ])
  have hχ_supp : ∀ t : ℝ, 1 ≤ |t| → χ t = 0 := fun t ht ↦
    χ.zero_of_le_dist (by simpa [χ, Real.dist_eq] using ht)
  have hderiv_cont : Continuous (deriv (χ : ℝ → ℝ)) :=
    (hχ_smooth.of_le (by exact_mod_cast le_top : (1 : WithTop ℕ∞) ≤ (⊤ : ℕ∞))).continuous_deriv
      le_rfl
  obtain ⟨M₀, hM₀⟩ := hderiv_cont.bounded_above_of_compact_support χ.hasCompactSupport.deriv
  let M : ℝ := max M₀ 1
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right M₀ 1)
  have hderiv_le : ∀ t : ℝ, |deriv (χ : ℝ → ℝ) t| ≤ M := fun t ↦
    (Real.norm_eq_abs _ ▸ hM₀ t).trans (le_max_left M₀ 1)
  let cR : ℝ := C.toReal
  have hcR_nn : 0 ≤ cR := ENNReal.toReal_nonneg
  let ε : ℝ := min 1 ((64 * cR * M + 1) ^ (-(4 : ℝ)))
  have hε_pos : 0 < ε := lt_min zero_lt_one (Real.rpow_pos_of_pos (by positivity) _)
  have hε_le_one : ε ≤ 1 := min_le_left _ _
  let p0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin 2)
  let p1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (1 : Fin 2)
  let u : EuclideanSpace ℝ (Fin 2) → ℝ := fun y ↦ χ (y 0 / ε ^ 2) * χ (y 1 / ε)
  have hu_smooth : ContDiff ℝ (⊤ : ℕ∞) u :=
    (hχ_smooth.comp (p0.contDiff.div_const (ε ^ 2))).mul
      (hχ_smooth.comp (p1.contDiff.div_const ε))
  have hu_compact : HasCompactSupport u := by
    let Rbox : Set (EuclideanSpace ℝ (Fin 2)) := {y | |y 0| ≤ ε ^ 2 ∧ |y 1| ≤ ε}
    have hRbox_closed : IsClosed Rbox :=
      (isClosed_le ((PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0).abs) continuous_const).inter
        (isClosed_le ((PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1).abs) continuous_const)
    have hRbox_compact : IsCompact Rbox := by
      refine (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 2)) (ε ^ 2 + ε)).of_isClosed_subset
        hRbox_closed fun y hy ↦ ?_
      rw [Metric.mem_closedBall, dist_zero_right, EuclideanSpace.norm_eq, Fin.sum_univ_two]
      have hsq : ‖y 0‖ ^ 2 + ‖y 1‖ ^ 2 ≤ (ε ^ 2 + ε) ^ 2 := by
        simp only [Real.norm_eq_abs]
        have h0 : |y 0| ^ 2 ≤ (ε ^ 2) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hy.1 2
        have h1 : |y 1| ^ 2 ≤ ε ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hy.2 2
        nlinarith [sq_nonneg ε, hε_pos]
      exact (Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq (by positivity))
    exact hRbox_compact.of_isClosed_subset (isClosed_tsupport u)
      (closure_minimal (support_anisotropic_bump_subset χ hχ_supp hε_pos) hRbox_closed)
  have h1 := hbound u hu_smooth hu_compact 0
  rw [show u 0 = 1 by simp [u, hχ_zero], eNorm_one] at h1
  have hI_le := lintegral_anisotropic_bump_le χ hM_pos hderiv_le hχ_supp hε_pos hε_le_one
  have h2 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (cR * (32 * M * ε ^ (1 / 4 : ℝ))) :=
    calc (1 : ℝ≥0∞) ≤ C * ∫⁻ y, ‖fderiv ℝ u y‖ₑ *
          ENNReal.ofReal (Metric.betaDist β 0 y ^ (-(1 : ℝ))) := h1
      _ ≤ C * ENNReal.ofReal (32 * M * ε ^ (1 / 4 : ℝ)) := mul_le_mul_right hI_le C
      _ = ENNReal.ofReal (cR * (32 * M * ε ^ (1 / 4 : ℝ))) := by
        rw [← ENNReal.ofReal_toReal hC_lt_top.ne, ENNReal.ofReal_mul hcR_nn]
  have hreal : (1 : ℝ) ≤ cR * (32 * M * ε ^ (1 / 4 : ℝ)) := by
    rw [← ENNReal.ofReal_one] at h2
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp h2
  have hε14 : ε ^ (1 / 4 : ℝ) ≤ (64 * cR * M + 1)⁻¹ :=
    calc ε ^ (1 / 4 : ℝ)
      _ ≤ ((64 * cR * M + 1) ^ (-(4 : ℝ))) ^ (1 / 4 : ℝ) :=
        Real.rpow_le_rpow hε_pos.le (min_le_right _ _) (by norm_num)
      _ = (64 * cR * M + 1) ^ (-(1 : ℝ)) := by rw [← Real.rpow_mul (by positivity)]; norm_num
      _ = (64 * cR * M + 1)⁻¹ := by rw [Real.rpow_neg (by positivity), Real.rpow_one]
  have hlt : cR * (32 * M * ε ^ (1 / 4 : ℝ)) < 1 :=
    calc cR * (32 * M * ε ^ (1 / 4 : ℝ))
      _ ≤ cR * (32 * M * (64 * cR * M + 1)⁻¹) := by gcongr
      _ = (32 * cR * M) / (64 * cR * M + 1) := by ring
      _ < 1 := (div_lt_one (by positivity)).mpr (by nlinarith [hcR_nn, hM_pos])
  linarith

end AnisotropicCounterexample

end PaperLib.MeasureTheory

end
