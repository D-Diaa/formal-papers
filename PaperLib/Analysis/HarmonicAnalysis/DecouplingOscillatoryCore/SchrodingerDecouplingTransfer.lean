module

public import PaperLib.Analysis.PDE.DispersiveDivergence.FractalMaximalKernel
public import PaperLib.Analysis.HarmonicAnalysis.DecouplingOscillatoryCore.WavePacketBasis

import PaperLib.Analysis.NonlinearKineticDecoupling.ParaboloidDecoupling

import Mathlib.Analysis.Calculus.BumpFunction.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.Analysis.Fourier.ChangeOfVariables

/-!
# Schrödinger Cap Decoupling Transfer from Paraboloid Decoupling

This module transfers Bourgain–Demeter $(\ell^2, L^p)$ paraboloid decoupling
(`MeasureTheory.bourgainDemeter_paraboloid_decoupling` and
`MeasureTheory.hasLpDecoupling_paraboloidCapTol`) to time-windowed free Schrödinger propagators
on `EuclideanSpace ℝ (Fin n)` under standard Lean axioms.

## Main definitions

* `PaperLib.Analysis.HarmonicAnalysis.DecouplingOscillatoryCore.schrodingerUnitTimeWindow`:
  smooth Schwartz-class time localization window $\eta(s) = \int_{\mathbb{R}} e^{i s u} b_0(u)\,du$.

## Main results

* `PaperLib.Analysis.HarmonicAnalysis.DecouplingOscillatoryCore.`
  `schrodingerUnitTimeWindow_zero_re_pos`, `norm_schrodingerUnitTimeWindow_le`,
  `continuous_schrodingerUnitTimeWindow`, `exists_schrodingerUnitTimeWindow_lower_bound`.
* `PaperLib.Analysis.HarmonicAnalysis.DecouplingOscillatoryCore.`
  `schrodinger_cap_decoupling_transfer`:
  $(\ell^2, L^p)$ spacetime decoupling for frequency pieces supported on $N^{-1}$-paraboloid
  caps with time window `schrodingerUnitTimeWindow (t / N ^ 2)`.
* `PaperLib.Analysis.HarmonicAnalysis.DecouplingOscillatoryCore.`
  `schrodingerCapGrid_decoupling_transfer`:
  $(\ell^2, L^p)$ spacetime decoupling for frequency packets supported in `schrodingerEnlargedCap`
  over `schrodingerCapGrid n R` with time window `schrodingerUnitTimeWindow (π ^ 2 * t / R)`.

## References

* J. Bourgain and C. Demeter, *The proof of the $l^2$ decoupling conjecture*, Ann. of Math. (2)
  182 (2015), 351–389.
* X. Du and R. Zhang, *Sharp $L^2$ estimates of the Schrödinger maximal function in higher
  dimensions*, Ann. of Math. (2) 189 (2019), 837–861.
-/

public section

noncomputable section

open Filter FourierTransform MeasureTheory Metric Set Topology
open scoped ENNReal NNReal Real InnerProductSpace RealInnerProductSpace BigOperators
open scoped ContDiff SchwartzMap

namespace PaperLib.Analysis.HarmonicAnalysis.DecouplingOscillatoryCore

open PaperLib.DispersiveDivergence

section CapDecouplingTransfer

private lemma integral_comp_pos_smul_euc {n : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {R : ℝ} (hR : 0 < R) (F : EuclideanSpace ℝ (Fin n) → E) :
    ∫ ξ : EuclideanSpace ℝ (Fin n), F ξ =
      (R ^ n : ℝ) • ∫ η : EuclideanSpace ℝ (Fin n), F (R • η) := by
  have h := MeasureTheory.Measure.integral_comp_smul
    (volume : Measure (EuclideanSpace ℝ (Fin n))) F R
  rw [finrank_euclideanSpace_fin, abs_of_pos (inv_pos.mpr (pow_pos hR n))] at h
  rw [h, smul_smul, mul_inv_cancel₀ (pow_ne_zero n hR.ne'), one_smul]

private noncomputable def unitTimeBump : ContDiffBump (0 : ℝ) :=
  ⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩

private lemma unitTimeBump_integral_pos : 0 < ∫ u : ℝ, unitTimeBump u := by
  have hint : Integrable (fun u : ℝ ↦ (unitTimeBump u : ℝ)) volume :=
    unitTimeBump.continuous.integrable_of_hasCompactSupport unitTimeBump.hasCompactSupport
  have h1 : (1 / 2 : ℝ) = ∫ _ in Set.Icc (-1 / 4 : ℝ) (1 / 4), (1 : ℝ) := by
    rw [setIntegral_const, smul_eq_mul, mul_one, Measure.real, Real.volume_Icc,
      ENNReal.toReal_ofReal (by norm_num)]; norm_num
  have h2 : ∫ _ in Set.Icc (-1 / 4 : ℝ) (1 / 4), (1 : ℝ) ≤
      ∫ u in Set.Icc (-1 / 4 : ℝ) (1 / 4), unitTimeBump u :=
    setIntegral_mono_on (integrableOn_const (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top))
      hint.integrableOn measurableSet_Icc fun u hu ↦ (unitTimeBump.one_of_mem_closedBall (by
        rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs, abs_le]
        change -(1 / 4 : ℝ) ≤ u ∧ u ≤ (1 / 4 : ℝ)
        exact ⟨by linarith [hu.1], by linarith [hu.2]⟩)).ge
  have h3 : ∫ u in Set.Icc (-1 / 4 : ℝ) (1 / 4), unitTimeBump u ≤ ∫ u : ℝ, unitTimeBump u :=
    setIntegral_le_integral hint (ae_of_all _ fun u ↦ unitTimeBump.nonneg)
  linarith

/-- Smooth Schwartz-class time localization window
$\eta(s) = \int_{\mathbb{R}} e^{i s u} b_0(u)\, du$, where $b_0$ is a standard smooth bump
supported in $(-1/2, 1/2)$. -/
def schrodingerUnitTimeWindow (s : ℝ) : ℂ :=
  ∫ u : ℝ, Complex.exp (Complex.I * ↑(s * u)) * (unitTimeBump u : ℂ)

/-- Positivity of `(schrodingerUnitTimeWindow 0).re`. -/
theorem schrodingerUnitTimeWindow_zero_re_pos : 0 < (schrodingerUnitTimeWindow 0).re := by
  have h0 : schrodingerUnitTimeWindow 0 = ((∫ u : ℝ, unitTimeBump u : ℝ) : ℂ) := by
    simp only [schrodingerUnitTimeWindow, zero_mul, Complex.ofReal_zero, mul_zero, Complex.exp_zero,
      one_mul]
    exact integral_ofReal (𝕜 := ℂ) (f := fun u : ℝ ↦ (unitTimeBump u : ℝ))
  rw [h0, Complex.ofReal_re]; exact unitTimeBump_integral_pos

/-- Uniform bound `‖schrodingerUnitTimeWindow s‖ ≤ (schrodingerUnitTimeWindow 0).re`. -/
theorem norm_schrodingerUnitTimeWindow_le (s : ℝ) :
    ‖schrodingerUnitTimeWindow s‖ ≤ (schrodingerUnitTimeWindow 0).re := by
  have h0 : schrodingerUnitTimeWindow 0 = ((∫ u : ℝ, unitTimeBump u : ℝ) : ℂ) := by
    simp only [schrodingerUnitTimeWindow, zero_mul, Complex.ofReal_zero, mul_zero, Complex.exp_zero,
      one_mul]
    exact integral_ofReal (𝕜 := ℂ) (f := fun u : ℝ ↦ (unitTimeBump u : ℝ))
  rw [h0, Complex.ofReal_re]
  have hint : Integrable (fun u : ℝ ↦ (unitTimeBump u : ℝ)) volume :=
    unitTimeBump.continuous.integrable_of_hasCompactSupport unitTimeBump.hasCompactSupport
  refine (norm_integral_le_integral_norm _).trans (integral_mono_of_nonneg
    (ae_of_all _ fun _ ↦ norm_nonneg _) hint (ae_of_all _ fun u ↦ ?_))
  dsimp only
  rw [norm_mul, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real,
    Real.norm_of_nonneg unitTimeBump.nonneg]

/-- Continuity of `schrodingerUnitTimeWindow`. -/
theorem continuous_schrodingerUnitTimeWindow : Continuous schrodingerUnitTimeWindow := by
  have hint : Integrable (fun u : ℝ ↦ (unitTimeBump u : ℝ)) volume :=
    unitTimeBump.continuous.integrable_of_hasCompactSupport unitTimeBump.hasCompactSupport
  refine continuous_of_dominated (bound := fun u ↦ unitTimeBump u) (fun s ↦ ?_)
    (fun s ↦ ae_of_all _ fun u ↦ ?_) hint (ae_of_all _ fun u ↦ ?_)
  · exact ((Complex.continuous_exp.comp (continuous_const.mul
      (Complex.continuous_ofReal.comp (continuous_const.mul continuous_id)))).mul
      (Complex.continuous_ofReal.comp unitTimeBump.continuous)).aestronglyMeasurable
  · rw [norm_mul, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real,
      Real.norm_of_nonneg unitTimeBump.nonneg]
  · fun_prop

/-- Uniform lower bound on `‖schrodingerUnitTimeWindow s‖` on a symmetric neighborhood
`|s| ≤ c₀` (`0 < c₀`). -/
theorem exists_schrodingerUnitTimeWindow_lower_bound :
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∃ m₀ : ℝ, 0 < m₀ ∧ ∀ s : ℝ, |s| ≤ c₀ →
      m₀ ≤ ‖schrodingerUnitTimeWindow s‖ := by
  let m₀ : ℝ := (1 / 2 : ℝ) * (schrodingerUnitTimeWindow 0).re
  have hm₀ : 0 < m₀ := mul_pos (by norm_num) schrodingerUnitTimeWindow_zero_re_pos
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp
    (continuous_schrodingerUnitTimeWindow.continuousAt (x := (0 : ℝ))) m₀ hm₀
  refine ⟨δ / 2, half_pos hδ_pos, m₀, hm₀, fun s hs ↦ ?_⟩
  have h1 : ‖schrodingerUnitTimeWindow s - schrodingerUnitTimeWindow 0‖ <
      (1 / 2 : ℝ) * (schrodingerUnitTimeWindow 0).re := by
    simpa [dist_eq_norm, m₀] using
      hδ (by simpa [Real.dist_eq, abs_le] using lt_of_le_of_lt hs (half_lt_self hδ_pos))
  have h0 : ‖schrodingerUnitTimeWindow 0‖ = (schrodingerUnitTimeWindow 0).re := by
    have h0' : schrodingerUnitTimeWindow 0 = ((∫ u : ℝ, unitTimeBump u : ℝ) : ℂ) := by
      simp only [schrodingerUnitTimeWindow, zero_mul, Complex.ofReal_zero, mul_zero,
        Complex.exp_zero, one_mul]
      exact integral_ofReal (𝕜 := ℂ) (f := fun u : ℝ ↦ (unitTimeBump u : ℝ))
    rw [h0', Complex.ofReal_re, Complex.norm_real,
      Real.norm_of_nonneg unitTimeBump_integral_pos.le]
  have htri := norm_sub_norm_le (schrodingerUnitTimeWindow 0) (schrodingerUnitTimeWindow s)
  rw [norm_sub_rev] at htri
  change (1 / 2 : ℝ) * (schrodingerUnitTimeWindow 0).re ≤ ‖schrodingerUnitTimeWindow s‖
  linarith

private noncomputable def euclidInitCLM (n : ℕ) :
    EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] EuclideanSpace ℝ (Fin n) where
  toFun z := MeasureTheory.euclidInit (d := n + 1) z
  map_add' _ _ := by ext i; simp [MeasureTheory.euclidInit_apply]
  map_smul' _ _ := by ext i; simp [MeasureTheory.euclidInit_apply]
  cont := (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦
    PiLp.continuous_apply 2 (fun _ : Fin (n + 1) ↦ ℝ) ⟨i.1, by omega⟩)

private noncomputable def euclidLastCLM (n : ℕ) :
    EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] ℝ where
  toFun z := MeasureTheory.euclidLast (d := n + 1) z
  map_add' _ _ := by simp [MeasureTheory.euclidLast_of_pos (Nat.succ_pos n)]
  map_smul' _ _ := by simp [MeasureTheory.euclidLast_of_pos (Nat.succ_pos n)]
  cont := by
    simp only [MeasureTheory.euclidLast_of_pos (Nat.succ_pos n)]
    exact PiLp.continuous_apply 2 _ _

private noncomputable def posSmulCLE (n : ℕ) (c : ℝ) (hc : c ≠ 0) :
    EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n) where
  toFun x := c • x
  invFun x := c⁻¹ • x
  map_add' _ _ := smul_add _ _ _
  map_smul' _ _ := smul_comm _ _ _
  left_inv x := by simp [smul_smul, hc]
  right_inv x := by simp [smul_smul, hc]
  continuous_toFun := (continuous_const (y := c)).smul continuous_id
  continuous_invFun := (continuous_const (y := c⁻¹)).smul continuous_id

private lemma liftParaboloidSchwartz_exists {n : ℕ} {r : ℝ} (hr : 0 < r)
    {g : EuclideanSpace ℝ (Fin n) → ℂ} (hg_cd : ContDiff ℝ ∞ g)
    (hg_supp : HasCompactSupport g) :
    ∃ F : 𝓢(EuclideanSpace ℝ (Fin (n + 1)), ℂ),
      (∀ ζ : EuclideanSpace ℝ (Fin (n + 1)),
        𝓕 (F : EuclideanSpace ℝ (Fin (n + 1)) → ℂ) ζ =
          (2 * Real.pi : ℂ) * (g (MeasureTheory.euclidInit ζ) *
            ((r * unitTimeBump (r * (MeasureTheory.euclidLast ζ -
              ‖MeasureTheory.euclidInit ζ‖ ^ 2)) : ℝ) : ℂ))) ∧
      (∀ z : EuclideanSpace ℝ (Fin (n + 1)),
        (F : EuclideanSpace ℝ (Fin (n + 1)) → ℂ) ((2 * Real.pi)⁻¹ • z) =
          ((2 * Real.pi) ^ (n + 1) : ℝ) •
            (schrodingerUnitTimeWindow (MeasureTheory.euclidLast z / r) *
              fourierDispersiveOp (fun ρ ↦ ρ ^ 2)
                (MeasureTheory.euclidLast z) g (MeasureTheory.euclidInit z))) := by
  let Φ_r : ℝ → ℂ := fun τ ↦ ((r * unitTimeBump (r * τ) : ℝ) : ℂ)
  let H : EuclideanSpace ℝ (Fin (n + 1)) → ℂ := fun ζ ↦
    g (MeasureTheory.euclidInit ζ) *
      Φ_r (MeasureTheory.euclidLast ζ - ‖MeasureTheory.euclidInit ζ‖ ^ 2)
  have hH_cd : ContDiff ℝ ∞ H := by
    have hnorm2 : ContDiff ℝ ∞
        fun ζ : EuclideanSpace ℝ (Fin (n + 1)) ↦ ‖euclidInitCLM n ζ‖ ^ 2 := by
      simp_rw [← real_inner_self_eq_norm_sq]
      exact (euclidInitCLM n).contDiff.inner ℝ (euclidInitCLM n).contDiff
    exact (hg_cd.comp (euclidInitCLM n).contDiff).mul (Complex.ofRealCLM.contDiff.comp
      (contDiff_const.mul ((unitTimeBump.contDiff (n := (⊤ : ℕ∞))).comp
        (contDiff_const.mul ((euclidLastCLM n).contDiff.sub hnorm2)))))
  have hH_supp : HasCompactSupport H := by
    obtain ⟨M, hM⟩ := hg_supp.isBounded.subset_closedBall 0
    refine HasCompactSupport.of_support_subset_isCompact
      (isCompact_closedBall 0 (Real.sqrt (M ^ 2 + (M ^ 2 + 1 / (2 * r)) ^ 2 + 1))) fun ζ hζ ↦ ?_
    have hinit_le : ‖MeasureTheory.euclidInit ζ‖ ≤ M := by
      simpa [Metric.mem_closedBall, dist_zero_right] using
        hM (subset_tsupport g fun h0 ↦ hζ (by simp [H, h0]))
    have hmem_ball : r * (MeasureTheory.euclidLast ζ - ‖MeasureTheory.euclidInit ζ‖ ^ 2) ∈
        Metric.ball (0 : ℝ) (1 / 2) :=
      unitTimeBump.support_eq ▸ Function.mem_support.mpr fun h0 ↦ hζ (by simp [H, Φ_r, h0])
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_mul, abs_of_pos hr,
      ← lt_div_iff₀' hr] at hmem_ball
    have h1 :=
      abs_sub_abs_le_abs_sub (MeasureTheory.euclidLast ζ) (‖MeasureTheory.euclidInit ζ‖ ^ 2)
    rw [abs_of_nonneg (sq_nonneg ‖MeasureTheory.euclidInit ζ‖)] at h1
    have hsq := sq_le_sq' (by linarith [norm_nonneg (MeasureTheory.euclidInit ζ)]) hinit_le
    have hlast_le : |MeasureTheory.euclidLast ζ| ≤ M ^ 2 + 1 / (2 * r) := by
      linarith [h1, show (1 / 2 : ℝ) / r = 1 / (2 * r) by ring]
    have hζ_sq : ‖ζ‖ ^ 2 = ‖MeasureTheory.euclidInit ζ‖ ^ 2 + (MeasureTheory.euclidLast ζ) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_castSucc]
      exact congrArg₂ (· + ·) (Finset.sum_congr rfl fun _ _ ↦ rfl) (by
        simp only [MeasureTheory.euclidLast_of_pos (Nat.succ_pos n), Real.norm_eq_abs, sq_abs]
        rfl)
    rw [Metric.mem_closedBall, dist_zero_right]
    refine (sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp ?_
    rw [Real.sq_sqrt (by positivity), hζ_sq]
    have h2 : (MeasureTheory.euclidLast ζ) ^ 2 ≤ (M ^ 2 + 1 / (2 * r)) ^ 2 := by
      rw [← sq_abs (MeasureTheory.euclidLast ζ)]
      exact sq_le_sq' (by linarith [abs_nonneg (MeasureTheory.euclidLast ζ)]) hlast_le
    linarith
  let H_sch : 𝓢(EuclideanSpace ℝ (Fin (n + 1)), ℂ) := hH_supp.toSchwartzMap hH_cd
  let F' : 𝓢(EuclideanSpace ℝ (Fin (n + 1)), ℂ) :=
    (2 * Real.pi : ℂ) • (𝓕⁻ H_sch : 𝓢(EuclideanSpace ℝ (Fin (n + 1)), ℂ))
  refine ⟨F', fun ζ ↦ ?_, fun z ↦ ?_⟩
  · change 𝓕 ((2 * Real.pi : ℂ) • ((𝓕⁻ H_sch :
        𝓢(EuclideanSpace ℝ (Fin (n + 1)), ℂ)) : EuclideanSpace ℝ (Fin (n + 1)) → ℂ)) ζ = _
    have hsm : 𝓕 ((2 * Real.pi : ℂ) • ((𝓕⁻ H_sch :
          𝓢(EuclideanSpace ℝ (Fin (n + 1)), ℂ)) : EuclideanSpace ℝ (Fin (n + 1)) → ℂ)) ζ =
        (2 * Real.pi : ℂ) * 𝓕 ((𝓕⁻ H_sch :
          𝓢(EuclideanSpace ℝ (Fin (n + 1)), ℂ)) : EuclideanSpace ℝ (Fin (n + 1)) → ℂ) ζ := by
      simp only [Real.fourier_eq, Pi.smul_apply, smul_eq_mul]
      have hfn : (fun v : EuclideanSpace ℝ (Fin (n + 1)) ↦
          𝐞 (-⟪v, ζ⟫_ℝ) • ((2 * Real.pi : ℂ) * (𝓕⁻ H_sch) v)) =
          fun v ↦ (2 * Real.pi : ℂ) • (𝐞 (-⟪v, ζ⟫_ℝ) • (𝓕⁻ H_sch) v) := funext fun v ↦ by
        simp [Circle.smul_def]; ring
      rw [hfn, integral_smul, smul_eq_mul]
    rw [hsm, ← SchwartzMap.fourier_coe, FourierTransform.fourier_fourierInv_eq H_sch]; rfl
  · have hF_apply : (F' : EuclideanSpace ℝ (Fin (n + 1)) → ℂ) ((2 * Real.pi)⁻¹ • z) =
        (2 * Real.pi : ℂ) * ∫ ζ : EuclideanSpace ℝ (Fin (n + 1)),
          Complex.exp (Complex.I * ↑⟪z, ζ⟫_ℝ) * H ζ := by
      change (2 * Real.pi : ℂ) *
        (𝓕⁻ H_sch : 𝓢(EuclideanSpace ℝ (Fin (n + 1)), ℂ)) ((2 * Real.pi)⁻¹ • z) = _
      rw [SchwartzMap.fourierInv_coe, Real.fourierInv_eq']; congr 1
      refine integral_congr_ae (ae_of_all _ fun ζ ↦ ?_)
      have hchar : 2 * Real.pi * ⟪ζ, (2 * Real.pi)⁻¹ • z⟫_ℝ = ⟪z, ζ⟫_ℝ := by
        rw [real_inner_smul_right, real_inner_comm]; field_simp [Real.pi_ne_zero]
      simp only [smul_eq_mul]
      rw [hchar, mul_comm _ Complex.I]; rfl
    let snocHomeo : (EuclideanSpace ℝ (Fin n) × ℝ) ≃ₜ EuclideanSpace ℝ (Fin (n + 1)) :=
      { toFun := fun p ↦ MeasureTheory.euclidSnoc (d := n + 1) p.1 p.2
        invFun := fun ζ ↦ (MeasureTheory.euclidInit ζ, MeasureTheory.euclidLast ζ)
        left_inv := fun _ ↦ by
          ext <;> simp [MeasureTheory.euclidInit_euclidSnoc,
            MeasureTheory.euclidLast_euclidSnoc (Nat.succ_pos n)]
        right_inv := fun _ ↦ by
          ext i; simp only [MeasureTheory.euclidSnoc_apply, MeasureTheory.euclidInit_apply,
            MeasureTheory.euclidLast_of_pos (Nat.succ_pos n)]
          split_ifs with hi
          · rfl
          · have hlt := i.isLt; simp only [Nat.add_sub_cancel] at hi
            have heq : i = Fin.last n := Fin.ext (by simp only [Fin.val_last]; omega)
            subst heq; rfl
        continuous_toFun := (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ by
          by_cases hi : i.1 < n + 1 - 1
          · simp only [hi, ↓reduceDIte]
            exact (PiLp.continuous_apply 2 _ (⟨i.1, hi⟩ : Fin (n + 1 - 1))).comp continuous_fst
          · simp only [hi, ↓reduceDIte]; exact continuous_snd)
        continuous_invFun := (euclidInitCLM n).continuous.prodMk (euclidLastCLM n).continuous }
    have hmp : MeasurePreserving snocHomeo.toMeasurableEquiv volume volume := by
      have heq : (snocHomeo : EuclideanSpace ℝ (Fin n) × ℝ → EuclideanSpace ℝ (Fin (n + 1))) =
          fun p ↦ (MeasureTheory.bourgainDemeterEuclidSnocLIE (d := n + 1) (Nat.succ_pos n))
            (WithLp.toLp 2 p) := funext fun p ↦ by
        change MeasureTheory.euclidSnoc (d := n + 1) p.1 p.2 = _
        rw [MeasureTheory.bourgainDemeterEuclidSnocLIE_apply]
      change MeasurePreserving (snocHomeo : EuclideanSpace ℝ (Fin n) × ℝ → _) volume volume
      rw [heq]
      exact (MeasureTheory.bourgainDemeterEuclidSnocLIE (d := n + 1)
        (Nat.succ_pos n)).measurePreserving.comp (WithLp.volume_preserving_toLp _ _)
    have hF_int : Integrable (fun ζ ↦ Complex.exp (Complex.I * ↑⟪z, ζ⟫_ℝ) * H ζ) volume :=
      H_sch.integrable.norm.mono' ((Complex.continuous_exp.comp (continuous_const.mul
        (Complex.continuous_ofReal.comp
          (continuous_const.inner continuous_id)))).aestronglyMeasurable.mul
        H_sch.continuous.aestronglyMeasurable) (ae_of_all _ fun ζ ↦ by
          rw [norm_mul, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, one_mul]; rfl)
    have hinner_snoc : ∀ (ξ : EuclideanSpace ℝ (Fin n)) (s : ℝ),
        ⟪z, MeasureTheory.euclidSnoc (d := n + 1) ξ s⟫_ℝ =
          ⟪MeasureTheory.euclidInit z, ξ⟫_ℝ + MeasureTheory.euclidLast z * s := fun ξ s ↦ by
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_castSucc,
        EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
      simp only [star_trivial, MeasureTheory.euclidSnoc_apply, Fin.val_castSucc, Fin.val_last,
        MeasureTheory.euclidLast_of_pos (Nat.succ_pos n), MeasureTheory.euclidInit_apply]
      have hlast : ¬ (n < n + 1 - 1) := by omega
      simp only [hlast, ↓reduceDIte]; congr 1
      · refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hi : i.1 < n + 1 - 1 := by omega
        simp only [hi, ↓reduceDIte]
        have h1 : (⟨i.1, hi⟩ : Fin (n + 1 - 1)) = i := Fin.ext rfl
        have h2 : i.castSucc = (⟨i.1, by omega⟩ : Fin (n + 1)) := Fin.ext rfl
        rw [h1, ← h2, mul_comm]
      · rw [mul_comm]; rfl
    rw [hF_apply, ← hmp.integral_comp' (fun ζ ↦ Complex.exp (Complex.I * ↑⟪z, ζ⟫_ℝ) * H ζ)]
    have hint_prod : Integrable (fun x : EuclideanSpace ℝ (Fin n) × ℝ ↦
        Complex.exp (Complex.I * ↑⟪z, snocHomeo x⟫_ℝ) * H (snocHomeo x))
        (volume.prod volume) :=
      (hmp.integrable_comp_emb snocHomeo.measurableEmbedding).mpr hF_int
    change (2 * ↑π : ℂ) * ∫ x : EuclideanSpace ℝ (Fin n) × ℝ,
      Complex.exp (Complex.I * ↑⟪z, snocHomeo x⟫_ℝ) * H (snocHomeo x) ∂(volume.prod volume) = _
    rw [MeasureTheory.integral_prod _ hint_prod]
    have hslice : ∀ ξ : EuclideanSpace ℝ (Fin n),
        (∫ s : ℝ, Complex.exp (Complex.I * ↑⟪z, snocHomeo (ξ, s)⟫_ℝ) * H (snocHomeo (ξ, s))) =
          schrodingerUnitTimeWindow (MeasureTheory.euclidLast z / r) *
            (Complex.exp (Complex.I *
              ↑(⟪MeasureTheory.euclidInit z, ξ⟫_ℝ + MeasureTheory.euclidLast z * ‖ξ‖ ^ 2)) *
              g ξ) := fun ξ ↦ by
      have heq_s : (fun s : ℝ ↦
          Complex.exp (Complex.I * ↑⟪z, snocHomeo (ξ, s)⟫_ℝ) * H (snocHomeo (ξ, s))) =
          fun s : ℝ ↦ (Complex.exp (Complex.I *
              ↑(⟪MeasureTheory.euclidInit z, ξ⟫_ℝ + MeasureTheory.euclidLast z * ‖ξ‖ ^ 2)) *
              g ξ) * (Complex.exp (Complex.I * ↑(MeasureTheory.euclidLast z * (s - ‖ξ‖ ^ 2))) *
              Φ_r (s - ‖ξ‖ ^ 2)) := by
        funext s; dsimp only [H]
        have hsnoc_coe : snocHomeo (ξ, s) = MeasureTheory.euclidSnoc (d := n + 1) ξ s := rfl
        rw [hsnoc_coe, MeasureTheory.euclidInit_euclidSnoc,
          MeasureTheory.euclidLast_euclidSnoc (Nat.succ_pos n), hinner_snoc,
          show ⟪MeasureTheory.euclidInit z, ξ⟫_ℝ + MeasureTheory.euclidLast z * s =
            (⟪MeasureTheory.euclidInit z, ξ⟫_ℝ + MeasureTheory.euclidLast z * ‖ξ‖ ^ 2) +
              MeasureTheory.euclidLast z * (s - ‖ξ‖ ^ 2) by ring,
          Complex.ofReal_add, mul_add, Complex.exp_add]; ring
      rw [heq_s, integral_const_mul]
      have hsub_int : ∫ s : ℝ,
          Complex.exp (Complex.I * ↑(MeasureTheory.euclidLast z * (s - ‖ξ‖ ^ 2))) *
            Φ_r (s - ‖ξ‖ ^ 2) =
          ∫ τ : ℝ, Complex.exp (Complex.I * ↑(MeasureTheory.euclidLast z * τ)) * Φ_r τ :=
        integral_sub_right_eq_self
          (fun τ : ℝ ↦ Complex.exp (Complex.I * ↑(MeasureTheory.euclidLast z * τ)) * Φ_r τ)
          (‖ξ‖ ^ 2)
      rw [hsub_int]
      have hscale : ∫ τ : ℝ, Complex.exp (Complex.I * ↑(MeasureTheory.euclidLast z * τ)) * Φ_r τ =
          schrodingerUnitTimeWindow (MeasureTheory.euclidLast z / r) := by
        have hsm := MeasureTheory.Measure.integral_comp_smul (volume : Measure ℝ)
          (fun u : ℝ ↦ Complex.exp (Complex.I * ↑(MeasureTheory.euclidLast z / r * u)) *
            (unitTimeBump u : ℂ)) r
        rw [Module.finrank_self, pow_one, abs_of_pos (inv_pos.mpr hr)] at hsm
        have h1 : (fun τ : ℝ ↦ Complex.exp (Complex.I * ↑(MeasureTheory.euclidLast z * τ)) *
            Φ_r τ) = fun τ : ℝ ↦ r • (Complex.exp (Complex.I *
              ↑(MeasureTheory.euclidLast z / r * (r * τ))) * (unitTimeBump (r * τ) : ℂ)) := by
          funext τ; dsimp only [Φ_r]
          rw [Complex.real_smul, show MeasureTheory.euclidLast z / r * (r * τ) =
            MeasureTheory.euclidLast z * τ by field_simp [hr.ne']]
          push_cast; ring
        rw [h1, integral_smul, show (fun τ : ℝ ↦ Complex.exp (Complex.I *
            ↑(MeasureTheory.euclidLast z / r * (r * τ))) * (unitTimeBump (r * τ) : ℂ)) =
            fun τ : ℝ ↦ Complex.exp (Complex.I *
              ↑(MeasureTheory.euclidLast z / r * (r • τ))) * (unitTimeBump (r • τ) : ℂ) from rfl,
          hsm, smul_smul, mul_inv_cancel₀ hr.ne', one_smul]; rfl
      rw [hscale, mul_comm]
    simp_rw [hslice, integral_const_mul]
    rw [fourierDispersiveOp_apply, Complex.real_smul, Complex.real_smul]
    have hpi_ne : (2 * Real.pi : ℂ) ≠ 0 :=
      mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
    push_cast; rw [pow_succ']; field_simp [hpi_ne]

private lemma eLpNorm_comp_cle_norm_eq {n : ℕ} {p : ℝ≥0∞}
    (T : EuclideanSpace ℝ (Fin (n + 1)) ≃L[ℝ] EuclideanSpace ℝ (Fin (n + 1)))
    {c₁ : ℝ} (hc₁ : 0 < c₁) {c₂ : ℝ≥0∞} (hc₂0 : c₂ ≠ 0) (hc₂_top : c₂ ≠ ⊤)
    (hmap : Measure.map T.toHomeomorph.toMeasurableEquiv volume =
      c₂ • (volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))))
    (h₁ h₂ : EuclideanSpace ℝ (Fin (n + 1)) → ℂ)
    (ha₁ : AEStronglyMeasurable h₁ volume) (ha₂ : AEStronglyMeasurable h₂ volume)
    (hrel : ∀ z, ‖h₁ (T z)‖ = c₁ * ‖h₂ z‖) :
    eLpNorm h₁ p volume = (‖c₁‖ₑ * (c₂ ^ (1 / p.toReal))⁻¹) * eLpNorm h₂ p volume := by
  have hcomp := MeasureTheory.eLpNorm_comp_measurableEquiv_of_map_eq_smul
    T.toHomeomorph.toMeasurableEquiv hc₂0 hc₂_top hmap p h₁
  have ha₁_map : AEStronglyMeasurable h₁ (Measure.map T.toHomeomorph.toMeasurableEquiv volume) := by
    rw [hmap]; exact ha₁.smul_measure c₂
  have hcongr : eLpNorm (h₁ ∘ T.toHomeomorph.toMeasurableEquiv) p volume =
      eLpNorm (c₁ • h₂) p volume :=
    eLpNorm_congr_norm_ae (ha₁_map.comp_measurable
      T.toHomeomorph.toMeasurableEquiv.measurable) (ha₂.const_smul c₁) (ae_of_all _ fun z ↦ by
        rw [Function.comp_def]; change ‖h₁ (T z)‖ = ‖c₁ • h₂ z‖
        rw [hrel, norm_smul, Real.norm_eq_abs, abs_of_pos hc₁])
  rw [hcongr, eLpNorm_const_smul] at hcomp
  have hc2_pow0 : c₂ ^ (1 / p.toReal) ≠ 0 :=
    (ENNReal.rpow_pos (pos_iff_ne_zero.mpr hc₂0) hc₂_top).ne'
  have hc2_pow_top : c₂ ^ (1 / p.toReal) ≠ ⊤ :=
    ENNReal.rpow_ne_top_of_nonneg (one_div_nonneg.mpr ENNReal.toReal_nonneg) hc₂_top
  calc eLpNorm h₁ p volume
      = (c₂ ^ (1 / p.toReal))⁻¹ * (c₂ ^ (1 / p.toReal) * eLpNorm h₁ p volume) := by
        rw [← mul_assoc, ENNReal.inv_mul_cancel hc2_pow0 hc2_pow_top, one_mul]
    _ = (c₂ ^ (1 / p.toReal))⁻¹ * (‖c₁‖ₑ * eLpNorm h₂ p volume) := by rw [← hcomp]
    _ = (‖c₁‖ₑ * (c₂ ^ (1 / p.toReal))⁻¹) * eLpNorm h₂ p volume := by ring

private lemma eLpNorm_comp_cle_norm_cancel {ι : Type*} {n : ℕ} {p : ℝ≥0∞} {C : ℝ≥0∞}
    {S : Finset ι} (T : EuclideanSpace ℝ (Fin (n + 1)) ≃L[ℝ] EuclideanSpace ℝ (Fin (n + 1)))
    {c₁ : ℝ} (hc₁ : 0 < c₁) (F G : ι → EuclideanSpace ℝ (Fin (n + 1)) → ℂ)
    (hF_asm : ∀ i ∈ S, AEStronglyMeasurable (F i) volume)
    (hG_asm : ∀ i ∈ S, AEStronglyMeasurable (G i) volume)
    (hscale : ∀ i ∈ S, ∀ z, ‖F i (T z)‖ = c₁ * ‖G i z‖)
    (hsum_scale : ∀ z, ‖(∑ i ∈ S, F i) (T z)‖ = c₁ * ‖(∑ i ∈ S, G i) z‖)
    (hdec : eLpNorm (∑ i ∈ S, F i) p volume ≤ C * finsetLpMixedNorm S 2 p F volume) :
    eLpNorm (∑ i ∈ S, G i) p volume ≤ C * finsetLpMixedNorm S 2 p G volume := by
  have hdet_ne : LinearMap.det T.toLinearEquiv.toLinearMap ≠ 0 :=
    T.toLinearEquiv.isUnit_det'.ne_zero
  let c₂ : ℝ≥0∞ := ENNReal.ofReal |(LinearMap.det T.toLinearEquiv.toLinearMap)⁻¹|
  have hc₂0 : c₂ ≠ 0 := (ENNReal.ofReal_pos.mpr (abs_pos.mpr (inv_ne_zero hdet_ne))).ne'
  have hc₂_top : c₂ ≠ ⊤ := ENNReal.ofReal_ne_top
  have hmap : Measure.map T.toHomeomorph.toMeasurableEquiv volume =
      c₂ • (volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))) := by
    have h := MeasureTheory.Measure.map_linearMap_addHaar_eq_smul_addHaar
      (volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))) hdet_ne
    rw [show (⇑T.toHomeomorph.toMeasurableEquiv) = (⇑T.toLinearEquiv.toLinearMap) from rfl]
    exact h
  let K : ℝ≥0∞ := ‖c₁‖ₑ * (c₂ ^ (1 / p.toReal))⁻¹
  have hK0 : K ≠ 0 := mul_ne_zero (eNorm_ne_zero.mpr hc₁.ne')
    (ENNReal.inv_ne_zero.mpr (ENNReal.rpow_ne_top_of_nonneg
      (one_div_nonneg.mpr ENNReal.toReal_nonneg) hc₂_top))
  have hK_top : K ≠ ⊤ := ENNReal.mul_ne_top eNorm_lt_top.ne
    (ENNReal.inv_ne_top.mpr (ENNReal.rpow_pos (pos_iff_ne_zero.mpr hc₂0) hc₂_top).ne')
  have hLHS := eLpNorm_comp_cle_norm_eq (p := p) T hc₁ hc₂0 hc₂_top hmap
    (∑ i ∈ S, F i) (∑ i ∈ S, G i)
    (Finset.aestronglyMeasurable_sum S hF_asm) (Finset.aestronglyMeasurable_sum S hG_asm) hsum_scale
  have hRHS : finsetLpMixedNorm S 2 p F volume = K * finsetLpMixedNorm S 2 p G volume := by
    rw [finsetLpMixedNorm_of_ne_zero_of_ne_top S two_ne_zero ENNReal.ofNat_ne_top,
      finsetLpMixedNorm_of_ne_zero_of_ne_top S two_ne_zero ENNReal.ofNat_ne_top,
      show (2 : ℝ≥0∞).toReal = 2 by simp]
    have hterm : ∀ i ∈ S, eLpNorm (F i) p volume ^ (2 : ℝ) =
        K ^ (2 : ℝ) * eLpNorm (G i) p volume ^ (2 : ℝ) := fun i hi ↦ by
      rw [eLpNorm_comp_cle_norm_eq T hc₁ hc₂0 hc₂_top hmap (F i) (G i) (hF_asm i hi)
        (hG_asm i hi) (hscale i hi), ENNReal.mul_rpow_of_nonneg _ _ zero_le_two]
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum,
      ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.rpow_mul,
      show (2 : ℝ) * (1 / 2 : ℝ) = 1 by norm_num, ENNReal.rpow_one]
  rw [hLHS, hRHS, mul_left_comm C K] at hdec
  exact (ENNReal.mul_le_mul_iff_right hK0 hK_top).mp hdec

private lemma continuous_timeWindow_fourierDispersiveOp {n : ℕ} (r : ℝ)
    {g : EuclideanSpace ℝ (Fin n) → ℂ} (hg_cd : ContDiff ℝ ∞ g) (hg_supp : HasCompactSupport g) :
    Continuous (fun z : EuclideanSpace ℝ (Fin (n + 1)) ↦
      schrodingerUnitTimeWindow (euclidLastCLM n z / r) *
        fourierDispersiveOp (fun ρ ↦ ρ ^ 2)
          (euclidLastCLM n z) g (euclidInitCLM n z)) := by
  have h1 : Continuous (fun z : EuclideanSpace ℝ (Fin (n + 1)) ↦
      schrodingerUnitTimeWindow (euclidLastCLM n z / r)) :=
    continuous_schrodingerUnitTimeWindow.comp ((euclidLastCLM n).continuous.div_const r)
  have hdisp := continuous_fourierDispersiveOp (continuous_pow 2).measurable
    (hg_cd.continuous.integrable_of_hasCompactSupport hg_supp)
  have h2 : Continuous (fun z : EuclideanSpace ℝ (Fin (n + 1)) ↦
      fourierDispersiveOp (fun ρ ↦ ρ ^ 2)
        (euclidLastCLM n z) g (euclidInitCLM n z)) :=
    Continuous.comp (f := fun z ↦ (euclidLastCLM n z, euclidInitCLM n z))
      (g := fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦
        fourierDispersiveOp (fun ρ ↦ ρ ^ 2) p.1 g p.2)
      hdisp ((euclidLastCLM n).continuous.prodMk (euclidInitCLM n).continuous)
  exact continuous_mul.comp (h1.prodMk h2)

private lemma support_paraboloidLift_subset {n N : ℕ} (hN_pos : (0 : ℝ) < N) {a b : ℝ}
    {g : EuclideanSpace ℝ (Fin n) → ℂ} {k : Fin n → Fin N}
    (hg_box : Function.support g ⊆ {ξ : EuclideanSpace ℝ (Fin n) | ∀ i : Fin n,
      ((k i : ℕ) : ℝ) / N - a / N ≤ ξ i ∧ ξ i ≤ (((k i : ℕ) + 1 : ℕ) : ℝ) / N + a / N})
    (hb : 1 ≤ b) (ζ : EuclideanSpace ℝ (Fin (n + 1)))
    (hnot : ζ ∉ MeasureTheory.paraboloidCapTol n N a b k) :
    g (MeasureTheory.euclidInit ζ) * ((↑N ^ 2 * unitTimeBump (↑N ^ 2 *
      (MeasureTheory.euclidLast ζ - ‖MeasureTheory.euclidInit ζ‖ ^ 2)) : ℝ) : ℂ) = 0 := by
  by_cases hg0 : g (MeasureTheory.euclidInit ζ) = 0
  · simp [hg0]
  · have hmem_box := hg_box (Function.mem_support.mpr hg0)
    have hr_pos : (0 : ℝ) < (N : ℝ) ^ 2 := sq_pos_of_pos hN_pos
    have hnot_bump : unitTimeBump ((N : ℝ) ^ 2 *
        (MeasureTheory.euclidLast ζ - ‖MeasureTheory.euclidInit ζ‖ ^ 2)) = 0 := by
      by_contra hne
      have hmem_ball : (N : ℝ) ^ 2 *
          (MeasureTheory.euclidLast ζ - ‖MeasureTheory.euclidInit ζ‖ ^ 2) ∈
          Metric.ball (0 : ℝ) (1 / 2) := unitTimeBump.support_eq ▸ Function.mem_support.mpr hne
      rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_mul, abs_of_pos hr_pos,
        ← lt_div_iff₀' hr_pos] at hmem_ball
      apply hnot; rw [MeasureTheory.mem_paraboloidCapTol_iff]; refine ⟨fun i ↦ hmem_box i, ?_⟩
      have hnorm_sq : ∑ i : Fin n, (ζ (Fin.castSucc i)) ^ 2 = ‖MeasureTheory.euclidInit ζ‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]; refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp [MeasureTheory.euclidInit_apply, Real.norm_eq_abs, sq_abs]; rfl
      have hlast_eq : ζ (Fin.last n) = MeasureTheory.euclidLast ζ := by
        simp [MeasureTheory.euclidLast_of_pos (Nat.succ_pos n)]; rfl
      rw [hnorm_sq, hlast_eq]; refine hmem_ball.le.trans ?_
      rw [inv_pow, div_eq_mul_inv]; exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    simp [hnot_bump]

private lemma fourierDispersiveOp_finset_sum {ι : Type*} {n : ℕ} (S : Finset ι)
    (t : ℝ) (g : ι → EuclideanSpace ℝ (Fin n) → ℂ)
    (hg_int : ∀ i ∈ S, Integrable (g i) volume) (x : EuclideanSpace ℝ (Fin n)) :
    fourierDispersiveOp (fun r ↦ r ^ 2) t (∑ i ∈ S, g i) x =
      ∑ i ∈ S, fourierDispersiveOp (fun r ↦ r ^ 2) t (g i) x := by
  simp only [fourierDispersiveOp_apply, ← Finset.smul_sum]; congr 1
  have hint : ∀ i ∈ S, Integrable (fun ξ : EuclideanSpace ℝ (Fin n) ↦
      Complex.exp (Complex.I * ↑(⟪x, ξ⟫_ℝ + t * ‖ξ‖ ^ 2)) * g i ξ) volume := fun i hi ↦
    (hg_int i hi).norm.mono' (((Complex.continuous_exp.comp (continuous_const.mul
      (Complex.continuous_ofReal.comp ((continuous_const.inner continuous_id).add
        (continuous_const.mul (continuous_norm.pow 2)))))).aestronglyMeasurable).mul
      (hg_int i hi).aestronglyMeasurable) (ae_of_all _ fun _ ↦ by
        rw [norm_mul, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, one_mul])
  rw [← integral_finsetSum S hint]
  exact integral_congr_ae (ae_of_all _ fun _ ↦ by simp [Finset.sum_apply, Finset.mul_sum])

private lemma schrodinger_of_paraboloid_decoupling {n N : ℕ} (hN : 1 ≤ N) {p : ℝ}
    {D : ℝ≥0∞} {S_cap : (Fin n → Fin N) → Set (EuclideanSpace ℝ (Fin (n + 1)))}
    (hdec : MeasureTheory.HasLpDecoupling Finset.univ
      (fun k : Fin n → Fin N ↦ MeasureTheory.fourierSupportedIn (S_cap k)) 2 (ENNReal.ofReal p)
      D volume)
    (g : (Fin n → Fin N) → EuclideanSpace ℝ (Fin n) → ℂ)
    (hg_cd : ∀ k, ContDiff ℝ ∞ (g k)) (hg_supp : ∀ k, HasCompactSupport (g k))
    (hlift : ∀ k ζ, ζ ∉ S_cap k → g k (MeasureTheory.euclidInit ζ) * ((↑N ^ 2 *
      unitTimeBump (↑N ^ 2 * (MeasureTheory.euclidLast ζ -
        ‖MeasureTheory.euclidInit ζ‖ ^ 2)) : ℝ) : ℂ) = 0) :
    eLpNorm (fun z : EuclideanSpace ℝ (Fin (n + 1)) ↦
        schrodingerUnitTimeWindow (MeasureTheory.euclidLast z / (N : ℝ) ^ 2) *
          fourierDispersiveOp (fun r ↦ r ^ 2)
            (MeasureTheory.euclidLast z) (∑ k : Fin n → Fin N, g k)
            (MeasureTheory.euclidInit z))
      (ENNReal.ofReal p) volume ≤
    D * (∑ k : Fin n → Fin N,
      eLpNorm (fun z : EuclideanSpace ℝ (Fin (n + 1)) ↦
        schrodingerUnitTimeWindow (MeasureTheory.euclidLast z / (N : ℝ) ^ 2) *
          fourierDispersiveOp (fun r ↦ r ^ 2)
            (MeasureTheory.euclidLast z) (g k) (MeasureTheory.euclidInit z))
        (ENNReal.ofReal p) volume ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) := by
  have hr_pos : (0 : ℝ) < (N : ℝ) ^ 2 := sq_pos_of_pos (Nat.cast_pos.mpr hN)
  choose F hF_four hF_phys using fun k ↦ liftParaboloidSchwartz_exists hr_pos (hg_cd k) (hg_supp k)
  let F_fn : (Fin n → Fin N) → EuclideanSpace ℝ (Fin (n + 1)) → ℂ := fun k z ↦ (F k) z
  let G_fn : (Fin n → Fin N) → EuclideanSpace ℝ (Fin (n + 1)) → ℂ := fun k z ↦
    schrodingerUnitTimeWindow (euclidLastCLM n z / (N : ℝ) ^ 2) *
      fourierDispersiveOp (fun r ↦ r ^ 2)
        (euclidLastCLM n z) (g k) (euclidInitCLM n z)
  have hdec_F := hdec F_fn (fun k _ ↦ (F k).memLp _) fun k _ ↦ ⟨(F k).integrable, fun ζ hζ ↦ by
    rw [show F_fn k = (F k : EuclideanSpace ℝ (Fin (n + 1)) → ℂ) from rfl, hF_four k ζ,
      hlift k ζ hζ, mul_zero]⟩
  let T := posSmulCLE (n + 1) (2 * Real.pi)⁻¹ (inv_ne_zero (by positivity))
  have hT_eq : ∀ z, T z = (2 * Real.pi)⁻¹ • z := fun z ↦ rfl
  have hscale : ∀ k ∈ (Finset.univ : Finset (Fin n → Fin N)), ∀ z,
      ‖F_fn k (T z)‖ = (2 * Real.pi) ^ (n + 1) * ‖G_fn k z‖ := fun k _ z ↦ by
    dsimp only [F_fn]; rw [hT_eq, hF_phys k z, norm_smul, Real.norm_of_nonneg (by positivity)]; rfl
  have hsum_scale : ∀ z, ‖(∑ k : Fin n → Fin N, F_fn k) (T z)‖ =
      (2 * Real.pi) ^ (n + 1) * ‖(∑ k : Fin n → Fin N, G_fn k) z‖ := fun z ↦ by
    simp only [Finset.sum_apply, F_fn]; rw [hT_eq]
    simp_rw [hF_phys, ← Finset.smul_sum, norm_smul]
    rw [Real.norm_of_nonneg (by positivity)]; rfl
  have hcancel := eLpNorm_comp_cle_norm_cancel T (by positivity : (0 : ℝ) < (2 * Real.pi) ^ (n + 1))
    F_fn G_fn (fun k _ ↦ (F k).continuous.aestronglyMeasurable) (fun k _ ↦
      (continuous_timeWindow_fourierDispersiveOp ((N : ℝ) ^ 2)
        (hg_cd k) (hg_supp k)).aestronglyMeasurable)
    hscale hsum_scale hdec_F
  have hsum_op : (∑ k : Fin n → Fin N, G_fn k) = fun z : EuclideanSpace ℝ (Fin (n + 1)) ↦
      schrodingerUnitTimeWindow (MeasureTheory.euclidLast z / (N : ℝ) ^ 2) *
        fourierDispersiveOp (fun r ↦ r ^ 2)
          (MeasureTheory.euclidLast z) (∑ k : Fin n → Fin N, g k)
          (MeasureTheory.euclidInit z) := by
    funext z; simp only [Finset.sum_apply, G_fn, ← Finset.mul_sum]; congr 1
    exact (fourierDispersiveOp_finset_sum Finset.univ (MeasureTheory.euclidLast z) g
      (fun k _ ↦ (hg_cd k).continuous.integrable_of_hasCompactSupport (hg_supp k))
      (MeasureTheory.euclidInit z)).symm
  rw [hsum_op, finsetLpMixedNorm_of_ne_zero_of_ne_top _ two_ne_zero ENNReal.ofNat_ne_top,
    show (2 : ℝ≥0∞).toReal = 2 by simp] at hcancel
  exact hcancel

/-- **Schrödinger cap decoupling transfer** from Bourgain–Demeter paraboloid decoupling
(`MeasureTheory.bourgainDemeter_paraboloid_decoupling`): for `1 ≤ n`, `2 ≤ p ≤ 2(n + 2)/n`,
`ε > 0`, and `N ≥ 1`, smooth compactly supported frequency pieces `g k` supported in
`[k_i / N, (k_i + 1) / N)` satisfy $(\ell^2, L^p)$ spacetime decoupling with time window
`schrodingerUnitTimeWindow (t / N^2)` and constant `C * N ^ (2 * ε)`. -/
theorem schrodinger_cap_decoupling_transfer {n : ℕ} (hn : 1 ≤ n) {p : ℝ} (hp₂ : 2 ≤ p)
    (hpp : p ≤ 2 * ((n : ℝ) + 2) / n) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (N : ℕ), 1 ≤ N →
      ∀ (g : (Fin n → Fin N) → EuclideanSpace ℝ (Fin n) → ℂ),
        (∀ k, ContDiff ℝ ∞ (g k)) →
        (∀ k, HasCompactSupport (g k)) →
        (∀ k, Function.support (g k) ⊆ {ξ : EuclideanSpace ℝ (Fin n) | ∀ i : Fin n,
          ((k i : ℕ) : ℝ) / N ≤ ξ i ∧ ξ i < (((k i : ℕ) + 1 : ℕ) : ℝ) / N}) →
        eLpNorm (fun z : EuclideanSpace ℝ (Fin (n + 1)) ↦
            schrodingerUnitTimeWindow (MeasureTheory.euclidLast z / (N : ℝ) ^ 2) *
              fourierDispersiveOp (fun r ↦ r ^ 2)
                (MeasureTheory.euclidLast z) (∑ k : Fin n → Fin N, g k)
                (MeasureTheory.euclidInit z))
          (ENNReal.ofReal p) volume ≤
        ENNReal.ofReal (C * (N : ℝ) ^ (2 * ε)) *
          (∑ k : Fin n → Fin N,
            eLpNorm (fun z : EuclideanSpace ℝ (Fin (n + 1)) ↦
              schrodingerUnitTimeWindow (MeasureTheory.euclidLast z / (N : ℝ) ^ 2) *
                fourierDispersiveOp (fun r ↦ r ^ 2)
                  (MeasureTheory.euclidLast z) (g k) (MeasureTheory.euclidInit z))
              (ENNReal.ofReal p) volume ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) := by
  have hp_real : ENNReal.ofReal p ≤ MeasureTheory.paraboloidCriticalExponent n := by
    rw [ENNReal.ofReal_le_iff_le_toReal (MeasureTheory.paraboloidCriticalExponent_ne_top hn),
      MeasureTheory.paraboloidCriticalExponent_toReal]; exact hpp
  have hp2_enn : (2 : ℝ≥0∞) ≤ ENNReal.ofReal p := by
    rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by simp]; exact ENNReal.ofReal_le_ofReal hp₂
  obtain ⟨C_bd, hC_bd⟩ := MeasureTheory.bourgainDemeter_paraboloid_decoupling hn hp2_enn hp_real hε
  refine ⟨max (C_bd : ℝ) 1, by positivity, fun N hN g hg_cd hg_supp hg_box ↦ ?_⟩
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hr_pos : (0 : ℝ) < (N : ℝ) ^ 2 := sq_pos_of_pos hN_pos
  have hbd := schrodinger_of_paraboloid_decoupling hN (hC_bd N hN) g hg_cd hg_supp
    fun k ζ hζ ↦ by
      by_cases hg0 : g k (MeasureTheory.euclidInit ζ) = 0; · simp [hg0]
      have hmem_box := hg_box k (Function.mem_support.mpr hg0)
      have hnot_bump : unitTimeBump ((N : ℝ) ^ 2 *
          (MeasureTheory.euclidLast ζ - ‖MeasureTheory.euclidInit ζ‖ ^ 2)) = 0 := by
        by_contra hne
        have hmem_ball : (N : ℝ) ^ 2 *
            (MeasureTheory.euclidLast ζ - ‖MeasureTheory.euclidInit ζ‖ ^ 2) ∈
            Metric.ball (0 : ℝ) (1 / 2) := unitTimeBump.support_eq ▸ Function.mem_support.mpr hne
        rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_mul, abs_of_pos hr_pos,
          ← lt_div_iff₀' hr_pos] at hmem_ball
        apply hζ; rw [MeasureTheory.mem_paraboloidCap_iff]; refine ⟨fun i ↦ hmem_box i, ?_⟩
        have hnorm_sq : ∑ i : Fin n, (ζ (Fin.castSucc i)) ^ 2 =
            ‖MeasureTheory.euclidInit ζ‖ ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq]; refine Finset.sum_congr rfl fun i _ ↦ ?_
          simp [MeasureTheory.euclidInit_apply, Real.norm_eq_abs, sq_abs]; rfl
        have hlast_eq : ζ (Fin.last n) = MeasureTheory.euclidLast ζ := by
          simp [MeasureTheory.euclidLast_of_pos (Nat.succ_pos n)]; rfl
        rw [hnorm_sq, hlast_eq]
        refine hmem_ball.le.trans ?_; rw [inv_pow, div_eq_mul_inv]
        exact (mul_le_mul_of_nonneg_right (by norm_num) (by positivity)).trans_eq (one_mul _)
      simp [hnot_bump]
  have hC_eq : (C_bd : ℝ≥0∞) = ENNReal.ofReal (C_bd : ℝ) := ENNReal.ofReal_coe_nnreal.symm
  rw [hC_eq] at hbd
  rw [ENNReal.ofReal_mul (by positivity)]
  exact hbd.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (ENNReal.ofReal_le_ofReal (le_max_left _ _)) bot_le) bot_le)

private lemma euclidInitCLM_euclidSnoc {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    euclidInitCLM n (MeasureTheory.euclidSnoc (d := n + 1) x t) = x :=
  MeasureTheory.euclidInit_euclidSnoc (d := n + 1) x t

private lemma euclidLastCLM_euclidSnoc {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    euclidLastCLM n (MeasureTheory.euclidSnoc (d := n + 1) x t) = t :=
  MeasureTheory.euclidLast_euclidSnoc (d := n + 1) (Nat.succ_pos n) x t

private lemma euclidInitCLM_eq_self_of_snoc {n : ℕ}
    {x₁ x₂ : EuclideanSpace ℝ (Fin n)} {t₁ t₂ : ℝ}
    (hx : x₁ = x₂) (ht : t₁ = t₂) :
    MeasureTheory.euclidSnoc (d := n + 1) x₁ t₁ =
      MeasureTheory.euclidSnoc (d := n + 1) x₂ t₂ := by rw [hx, ht]

private noncomputable def parabolicShearCLE (n : ℕ) {L : ℝ} (hL : 0 < L)
    (c₀ : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin (n + 1)) ≃L[ℝ] EuclideanSpace ℝ (Fin (n + 1)) where
  toFun z := MeasureTheory.euclidSnoc (d := n + 1)
    (L • (euclidInitCLM n z + (2 * euclidLastCLM n z) • c₀))
    (L ^ 2 * euclidLastCLM n z)
  invFun w := MeasureTheory.euclidSnoc (d := n + 1)
    (L⁻¹ • euclidInitCLM n w - (2 * (L ^ 2)⁻¹ * euclidLastCLM n w) • c₀)
    ((L ^ 2)⁻¹ * euclidLastCLM n w)
  map_add' z₁ z₂ := by
    have hadd : ∀ (x₁ x₂ : EuclideanSpace ℝ (Fin n)) (t₁ t₂ : ℝ),
        MeasureTheory.euclidSnoc (d := n + 1) (x₁ + x₂) (t₁ + t₂) =
          MeasureTheory.euclidSnoc (d := n + 1) x₁ t₁ +
            MeasureTheory.euclidSnoc (d := n + 1) x₂ t₂ := fun x₁ x₂ t₁ t₂ ↦ by
      ext i; simp only [MeasureTheory.euclidSnoc_apply, PiLp.add_apply]; split_ifs <;> rfl
    rw [← hadd]
    refine euclidInitCLM_eq_self_of_snoc ?_ ?_
    · ext i; simp [map_add, smul_add]; ring
    · simp [map_add]; ring
  map_smul' a z := by
    have hsm : ∀ (x : EuclideanSpace ℝ (Fin n)) (t : ℝ),
        MeasureTheory.euclidSnoc (d := n + 1) (a • x) (a * t) =
          a • MeasureTheory.euclidSnoc (d := n + 1) x t := fun x t ↦ by
      ext i; simp only [MeasureTheory.euclidSnoc_apply, PiLp.smul_apply, smul_eq_mul]
      split_ifs <;> rfl
    rw [RingHom.id_apply, ← hsm]
    refine euclidInitCLM_eq_self_of_snoc ?_ ?_
    · ext i; simp [map_smul, smul_eq_mul]; ring
    · simp [map_smul, smul_eq_mul]; ring
  left_inv z := by
    change MeasureTheory.euclidSnoc (d := n + 1)
      (L⁻¹ • euclidInitCLM n (MeasureTheory.euclidSnoc (d := n + 1)
        (L • (euclidInitCLM n z + (2 * euclidLastCLM n z) • c₀))
        (L ^ 2 * euclidLastCLM n z)) -
        (2 * (L ^ 2)⁻¹ * euclidLastCLM n (MeasureTheory.euclidSnoc (d := n + 1)
          (L • (euclidInitCLM n z + (2 * euclidLastCLM n z) • c₀))
          (L ^ 2 * euclidLastCLM n z))) • c₀)
      ((L ^ 2)⁻¹ * euclidLastCLM n (MeasureTheory.euclidSnoc (d := n + 1)
        (L • (euclidInitCLM n z + (2 * euclidLastCLM n z) • c₀))
        (L ^ 2 * euclidLastCLM n z))) = z
    rw [euclidInitCLM_euclidSnoc, euclidLastCLM_euclidSnoc]
    have heq : MeasureTheory.euclidSnoc (d := n + 1) (euclidInitCLM n z) (euclidLastCLM n z) =
        z := by
      ext i; simp only [MeasureTheory.euclidSnoc_apply]
      split_ifs with hi
      · rfl
      · have hlt := i.isLt; simp only [Nat.add_sub_cancel] at hi
        have hlast : i = Fin.last n := Fin.ext (by simp only [Fin.val_last]; omega)
        subst hlast
        change MeasureTheory.euclidLast (d := n + 1) z = z (Fin.last n)
        rw [MeasureTheory.euclidLast_of_pos (Nat.succ_pos n)]; rfl
    refine (euclidInitCLM_eq_self_of_snoc ?_ ?_).trans heq
    · ext i; simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, PiLp.add_apply]
      field_simp [hL.ne']; ring
    · field_simp [hL.ne']
  right_inv w := by
    change MeasureTheory.euclidSnoc (d := n + 1)
      (L • (euclidInitCLM n (MeasureTheory.euclidSnoc (d := n + 1)
        (L⁻¹ • euclidInitCLM n w - (2 * (L ^ 2)⁻¹ * euclidLastCLM n w) • c₀)
        ((L ^ 2)⁻¹ * euclidLastCLM n w)) +
        (2 * euclidLastCLM n (MeasureTheory.euclidSnoc (d := n + 1)
          (L⁻¹ • euclidInitCLM n w - (2 * (L ^ 2)⁻¹ * euclidLastCLM n w) • c₀)
          ((L ^ 2)⁻¹ * euclidLastCLM n w))) • c₀))
      (L ^ 2 * euclidLastCLM n (MeasureTheory.euclidSnoc (d := n + 1)
        (L⁻¹ • euclidInitCLM n w - (2 * (L ^ 2)⁻¹ * euclidLastCLM n w) • c₀)
        ((L ^ 2)⁻¹ * euclidLastCLM n w))) = w
    rw [euclidInitCLM_euclidSnoc, euclidLastCLM_euclidSnoc]
    have heq : MeasureTheory.euclidSnoc (d := n + 1) (euclidInitCLM n w) (euclidLastCLM n w) =
        w := by
      ext i; simp only [MeasureTheory.euclidSnoc_apply]
      split_ifs with hi
      · rfl
      · have hlt := i.isLt; simp only [Nat.add_sub_cancel] at hi
        have hlast : i = Fin.last n := Fin.ext (by simp only [Fin.val_last]; omega)
        subst hlast
        change MeasureTheory.euclidLast (d := n + 1) w = w (Fin.last n)
        rw [MeasureTheory.euclidLast_of_pos (Nat.succ_pos n)]; rfl
    refine (euclidInitCLM_eq_self_of_snoc ?_ ?_).trans heq
    · ext i; simp only [PiLp.smul_apply, smul_eq_mul, PiLp.add_apply, PiLp.sub_apply]
      field_simp [hL.ne']; ring
    · field_simp [hL.ne']
  continuous_toFun := (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ by
    split_ifs
    · exact (PiLp.continuous_apply 2 _ _).comp ((continuous_const (y := L)).smul
        ((euclidInitCLM n).continuous.add
          (((continuous_const (y := (2 : ℝ))).mul (euclidLastCLM n).continuous).smul
            (continuous_const (y := c₀)))))
    · exact (continuous_const (y := L ^ 2)).mul (euclidLastCLM n).continuous)
  continuous_invFun := (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ by
    split_ifs
    · exact (PiLp.continuous_apply 2 _ _).comp (((continuous_const (y := L⁻¹)).smul
        (euclidInitCLM n).continuous).sub
        (((continuous_const (y := 2 * (L ^ 2)⁻¹)).mul (euclidLastCLM n).continuous).smul
          (continuous_const (y := c₀))))
    · exact (continuous_const (y := (L ^ 2)⁻¹)).mul (euclidLastCLM n).continuous)

private lemma euclidInitCLM_parabolicShearCLE {n : ℕ} {L : ℝ} (hL : 0 < L)
    (c₀ : EuclideanSpace ℝ (Fin n)) (z : EuclideanSpace ℝ (Fin (n + 1))) :
    euclidInitCLM n (parabolicShearCLE n hL c₀ z) =
      L • (euclidInitCLM n z + (2 * euclidLastCLM n z) • c₀) :=
  euclidInitCLM_euclidSnoc _ _

private lemma euclidLastCLM_parabolicShearCLE {n : ℕ} {L : ℝ} (hL : 0 < L)
    (c₀ : EuclideanSpace ℝ (Fin n)) (z : EuclideanSpace ℝ (Fin (n + 1))) :
    euclidLastCLM n (parabolicShearCLE n hL c₀ z) = L ^ 2 * euclidLastCLM n z :=
  euclidLastCLM_euclidSnoc _ _

private lemma fourierDispersiveOp_parabolicShear {n : ℕ} {L : ℝ} (hL : 0 < L)
    (c₀ : EuclideanSpace ℝ (Fin n)) (g : EuclideanSpace ℝ (Fin n) → ℂ)
    (z : EuclideanSpace ℝ (Fin (n + 1))) :
    fourierDispersiveOp (fun r ↦ r ^ 2)
        (euclidLastCLM n (parabolicShearCLE n hL c₀ z))
        (fun η ↦ g (c₀ + L • η))
        (euclidInitCLM n (parabolicShearCLE n hL c₀ z)) =
      ((L ^ n)⁻¹ : ℝ) • ((Complex.exp (Complex.I * ↑(⟪euclidInitCLM n z, c₀⟫_ℝ +
          euclidLastCLM n z * ‖c₀‖ ^ 2)))⁻¹ *
        fourierDispersiveOp (fun r ↦ r ^ 2) (euclidLastCLM n z) g
          (euclidInitCLM n z)) := by
  let ph : ℂ := Complex.exp (Complex.I * ↑(⟪euclidInitCLM n z, c₀⟫_ℝ +
    euclidLastCLM n z * ‖c₀‖ ^ 2))
  rw [euclidInitCLM_parabolicShearCLE, euclidLastCLM_parabolicShearCLE]
  have hcov : ∫ ξ : EuclideanSpace ℝ (Fin n), Complex.exp (Complex.I *
      ↑(⟪euclidInitCLM n z, ξ⟫_ℝ + euclidLastCLM n z * ‖ξ‖ ^ 2)) *
      g ξ = (L ^ n : ℝ) • (ph * ∫ η : EuclideanSpace ℝ (Fin n),
        Complex.exp (Complex.I * ↑(⟪L • (euclidInitCLM n z +
          (2 * euclidLastCLM n z) • c₀), η⟫_ℝ +
          (L ^ 2 * euclidLastCLM n z) * ‖η‖ ^ 2)) * g (c₀ + L • η)) := by
    rw [← integral_sub_right_eq_self (fun ξ ↦ Complex.exp (Complex.I *
      ↑(⟪euclidInitCLM n z, ξ⟫_ℝ + euclidLastCLM n z * ‖ξ‖ ^ 2)) *
      g ξ) (-c₀)]
    simp only [sub_neg_eq_add]; rw [integral_comp_pos_smul_euc hL, ← integral_const_mul]
    congr 1; refine integral_congr_ae (ae_of_all _ fun η ↦ ?_); dsimp only
    rw [add_comm c₀ (L • η), ← mul_assoc]
    congr 1; dsimp only [ph]; rw [← Complex.exp_add, ← mul_add, ← Complex.ofReal_add]; congr 2
    rw [inner_add_right, real_inner_smul_right, real_inner_smul_left,
      inner_add_left, real_inner_smul_left, norm_add_sq_real, norm_smul,
      Real.norm_of_nonneg hL.le, real_inner_smul_left, real_inner_comm c₀ η]; ring_nf
  rw [fourierDispersiveOp_apply,
    fourierDispersiveOp_apply, hcov, smul_smul,
    Complex.real_smul, Complex.real_smul, Complex.real_smul, Complex.ofReal_inv]
  have hph_ne : Complex.exp (Complex.I * (↑⟪euclidInitCLM n z, c₀⟫_ℝ +
      ↑(euclidLastCLM n z) * ↑‖c₀‖ ^ 2)) ≠ 0 := Complex.exp_ne_zero _
  have hL_ne : (L : ℂ) ^ n ≠ 0 := pow_ne_zero n (Complex.ofReal_ne_zero.mpr hL.ne')
  dsimp only [ph]; push_cast; field_simp [hph_ne, hL_ne]

/-- **Schrödinger cap decoupling transfer on `schrodingerCapGrid`**: for `1 ≤ n`,
`2 ≤ p ≤ 2(n + 2)/n`, `ε > 0`, and `R ≥ 1`, smooth compactly supported frequency packets `g θ`
supported inside `schrodingerEnlargedCap n R θ` (`θ ∈ schrodingerCapGrid n R`) satisfy
$(\ell^2, L^p)$ spacetime decoupling with time window `schrodingerUnitTimeWindow (π^2 t / R)` and
constant `C * R ^ ε`. -/
theorem schrodingerCapGrid_decoupling_transfer {n : ℕ} (hn : 1 ≤ n) {p : ℝ} (hp₂ : 2 ≤ p)
    (hpp : p ≤ 2 * ((n : ℝ) + 2) / n) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ {R : ℝ}, 1 ≤ R →
      ∀ (g : (Fin n → ℤ) → EuclideanSpace ℝ (Fin n) → ℂ),
        (∀ θ ∈ schrodingerCapGrid n R, ContDiff ℝ ∞ (g θ)) →
        (∀ θ ∈ schrodingerCapGrid n R, HasCompactSupport (g θ)) →
        (∀ θ ∈ schrodingerCapGrid n R,
          Function.support (g θ) ⊆ schrodingerEnlargedCap n R θ) →
        eLpNorm (fun z : EuclideanSpace ℝ (Fin (n + 1)) ↦
            schrodingerUnitTimeWindow (Real.pi ^ 2 * MeasureTheory.euclidLast z / R) *
              fourierDispersiveOp (fun r ↦ r ^ 2)
                (MeasureTheory.euclidLast z) (∑ θ ∈ schrodingerCapGrid n R, g θ)
                (MeasureTheory.euclidInit z))
          (ENNReal.ofReal p) volume ≤
        ENNReal.ofReal (C * R ^ ε) *
          (∑ θ ∈ schrodingerCapGrid n R,
            eLpNorm (fun z : EuclideanSpace ℝ (Fin (n + 1)) ↦
              schrodingerUnitTimeWindow (Real.pi ^ 2 * MeasureTheory.euclidLast z / R) *
                fourierDispersiveOp (fun r ↦ r ^ 2)
                  (MeasureTheory.euclidLast z) (g θ) (MeasureTheory.euclidInit z))
              (ENNReal.ofReal p) volume ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) := by
  classical
  have hp_real : ENNReal.ofReal p ≤ MeasureTheory.paraboloidCriticalExponent n := by
    rw [ENNReal.ofReal_le_iff_le_toReal (MeasureTheory.paraboloidCriticalExponent_ne_top hn),
      MeasureTheory.paraboloidCriticalExponent_toReal]; exact hpp
  have hp2_enn : (2 : ℝ≥0∞) ≤ ENNReal.ofReal p := by
    rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by simp]; exact ENNReal.ofReal_le_ofReal hp₂
  obtain ⟨C_bd, hC_bd⟩ := MeasureTheory.bourgainDemeter_paraboloid_decoupling hn hp2_enn hp_real hε
  let Ktol : ℕ := Nat.ceil (2 * (1 : ℝ) + 2) + Nat.ceil (Real.sqrt 1) + 2
  refine ⟨(Ktol : ℝ) ^ ((n : ℝ) / 2) * max (C_bd : ℝ) 1 * (6 : ℝ) ^ (2 * ε),
    by positivity, fun {R} hR g hg_cd hg_supp hg_cap ↦ ?_⟩
  have hR0 : 0 < R := by linarith
  have hδf := schrodingerCapScale_pos hR0
  let M : ℕ := schrodingerGridBound R
  let N : ℕ := 2 * (M + 1)
  have hN1 : 1 ≤ N := by omega
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN1
  let L : ℝ := (N : ℝ) * schrodingerCapScale R
  have hL_pos : 0 < L := mul_pos hN_pos hδf
  let c₀ : EuclideanSpace ℝ (Fin n) :=
    WithLp.toLp 2 (fun _ : Fin n ↦ -(((M + 1 : ℕ) : ℝ) * schrodingerCapScale R))
  let affHomeo := (Homeomorph.smulOfNeZero L hL_pos.ne').trans (Homeomorph.addLeft c₀)
  let h_piece : (Fin n → ℤ) → EuclideanSpace ℝ (Fin n) → ℂ := fun θ η ↦ g θ (c₀ + L • η)
  have haff_eq : (fun η : EuclideanSpace ℝ (Fin n) ↦ c₀ + L • η) = ⇑affHomeo := by
    funext η; simp [affHomeo, add_comm]
  let kOf : (Fin n → ℤ) → (Fin n → Fin N) := fun θ i ↦
    if hθ : θ ∈ schrodingerCapGrid n R then
      ⟨Int.toNat (θ i + (M : ℤ)), by
        have hi := Finset.mem_Icc.mp (mem_schrodingerCapGrid_iff.mp hθ i); omega⟩
    else 0
  have hkOf_val : ∀ {θ : Fin n → ℤ}, θ ∈ schrodingerCapGrid n R →
      ∀ i : Fin n, ((kOf θ i : ℕ) : ℝ) = (θ i : ℝ) + (M : ℝ) := fun {θ} hθ i ↦ by
    have hi := Finset.mem_Icc.mp (mem_schrodingerCapGrid_iff.mp hθ i)
    dsimp only [kOf]; split_ifs
    exact_mod_cast (Int.toNat_of_nonneg (by omega) : ((Int.toNat (θ i + (M : ℤ)) : ℕ) : ℤ) = _)
  have hkOf_inj : Set.InjOn kOf (schrodingerCapGrid n R) := fun θ₁ h₁ θ₂ h₂ heq ↦ by
    ext i; have hfin : (kOf θ₁ i : ℕ) = (kOf θ₂ i : ℕ) := congrArg Fin.val (congrFun heq i)
    exact_mod_cast (by linarith [hkOf_val h₁ i, hkOf_val h₂ i, show ((kOf θ₁ i : ℕ) : ℝ) =
      ((kOf θ₂ i : ℕ) : ℝ) by rw [hfin]] : (θ₁ i : ℝ) = (θ₂ i : ℝ))
  let g_k : (Fin n → Fin N) → EuclideanSpace ℝ (Fin n) → ℂ := fun k η ↦
    if hk : ∃ θ ∈ schrodingerCapGrid n R, kOf θ = k then h_piece hk.choose η else 0
  have hh_cd : ∀ θ ∈ schrodingerCapGrid n R, ContDiff ℝ ∞ (h_piece θ) := fun θ hθ ↦
    (hg_cd θ hθ).comp ((contDiff_const (c := c₀)).add ((contDiff_const (c := L)).smul contDiff_id))
  have hh_supp : ∀ θ ∈ schrodingerCapGrid n R, HasCompactSupport (h_piece θ) := fun θ hθ ↦ by
    change HasCompactSupport (g θ ∘ fun η ↦ c₀ + L • η); rw [haff_eq]
    exact (hg_supp θ hθ).comp_isClosedEmbedding affHomeo.isClosedEmbedding
  have hgk_cd : ∀ k, ContDiff ℝ ∞ (g_k k) := fun k ↦ by
    dsimp only [g_k]; split_ifs with hk; · exact hh_cd hk.choose hk.choose_spec.1
    exact contDiff_zero_fun
  have hgk_supp : ∀ k, HasCompactSupport (g_k k) := fun k ↦ by
    dsimp only [g_k]; split_ifs with hk; · exact hh_supp hk.choose hk.choose_spec.1
    exact HasCompactSupport.zero
  have hgk_box : ∀ k, Function.support (g_k k) ⊆ {η : EuclideanSpace ℝ (Fin n) | ∀ i : Fin n,
      ((k i : ℕ) : ℝ) / N - 1 / N ≤ η i ∧ η i ≤ (((k i : ℕ) + 1 : ℕ) : ℝ) / N + 1 / N} :=
    fun k η hη i ↦ by
      dsimp only [g_k] at hη; split_ifs at hη with hk
      · obtain ⟨hθ, hk_eq⟩ := hk.choose_spec; set θ := hk.choose
        have hmem := mem_schrodingerEnlargedCap_iff.mp (hg_cap θ hθ (Function.mem_support.mpr hη)) i
        have hsub_eq : (c₀ + L • η) i - schrodingerCapCenter n R θ i =
            L * (η i - ((θ i : ℝ) + (M + 1 : ℕ)) / N) := by
          simp only [c₀, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, schrodingerCapCenter_apply,
            L]
          field_simp [hN_pos.ne']; push_cast; ring
        rw [hsub_eq, abs_mul, abs_of_pos hL_pos] at hmem
        have hdiv : |η i - ((θ i : ℝ) + (M + 1 : ℕ)) / N| ≤ 1 / N := by
          rw [le_div_iff₀ hN_pos]
          calc |η i - ((θ i : ℝ) + (M + 1 : ℕ)) / N| * N ≤ schrodingerCapScale R / L * N :=
                mul_le_mul_of_nonneg_right ((le_div_iff₀' hL_pos).mpr hmem) hN_pos.le
            _ = 1 := by dsimp only [L]; field_simp [hN_pos.ne', hδf.ne']
        have habs := abs_le.mp hdiv
        have hsplit : ((θ i : ℝ) + ((M + 1 : ℕ) : ℝ)) / N =
            ((θ i : ℝ) + (M : ℝ)) / N + 1 / N := by push_cast; ring
        rw [hsplit] at habs; rw [← hk_eq]; push_cast [hkOf_val hθ i]
        have hsplit2 : ((θ i : ℝ) + (M : ℝ) + 1) / N = ((θ i : ℝ) + (M : ℝ)) / N + 1 / N := by ring
        rw [hsplit2]
        constructor <;> linarith [habs.1, habs.2, show (0 : ℝ) ≤ 1 / (N : ℝ) by positivity]
      · simp at hη
  have hbd_k := schrodinger_of_paraboloid_decoupling hN1
    (MeasureTheory.hasLpDecoupling_paraboloidCapTol hN1 zero_le_one le_rfl
      (one_le_two.trans hp2_enn) (hC_bd N hN1)) g_k hgk_cd hgk_supp
    fun k ζ hζ ↦ support_paraboloidLift_subset hN_pos (hgk_box k) le_rfl ζ hζ
  let G_θ : (Fin n → ℤ) → EuclideanSpace ℝ (Fin (n + 1)) → ℂ := fun θ w ↦
    schrodingerUnitTimeWindow (euclidLastCLM n w / (N : ℝ) ^ 2) *
      fourierDispersiveOp (fun r ↦ r ^ 2)
        (euclidLastCLM n w) (h_piece θ) (euclidInitCLM n w)
  have hgk_val : ∀ θ ∈ schrodingerCapGrid n R, g_k (kOf θ) = h_piece θ :=
    fun θ hθ ↦ funext fun _ ↦ by
    dsimp only [g_k]; split_ifs with hk
    · exact congrArg (fun t ↦ h_piece t _) (hkOf_inj hk.choose_spec.1 hθ hk.choose_spec.2)
    · exfalso; exact hk ⟨θ, hθ, rfl⟩
  have hgk_zero : ∀ k ∉ (schrodingerCapGrid n R).image kOf, g_k k = 0 :=
    fun k hnot ↦ funext fun _ ↦ by
    dsimp only [g_k]; split_ifs with hk
    · exfalso; exact hnot (Finset.mem_image.mpr hk)
    · rfl
  have hsum_gk : (∑ k : Fin n → Fin N, g_k k) = ∑ θ ∈ schrodingerCapGrid n R, h_piece θ := by
    rw [← Finset.sum_subset (Finset.subset_univ ((schrodingerCapGrid n R).image kOf))
      fun k _ hnot ↦ hgk_zero k hnot, Finset.sum_image hkOf_inj]
    exact Finset.sum_congr rfl fun θ hθ ↦ hgk_val θ hθ
  have hmix_k : (∑ k : Fin n → Fin N,
      eLpNorm (fun z ↦ schrodingerUnitTimeWindow (MeasureTheory.euclidLast z / (N : ℝ) ^ 2) *
        fourierDispersiveOp (fun r ↦ r ^ 2) (MeasureTheory.euclidLast z)
          (g_k k) (MeasureTheory.euclidInit (d := n + 1) z)) (ENNReal.ofReal p) volume ^ (2 : ℝ)) =
      ∑ θ ∈ schrodingerCapGrid n R, eLpNorm (G_θ θ) (ENNReal.ofReal p) volume ^ (2 : ℝ) := by
    rw [← Finset.sum_subset (Finset.subset_univ ((schrodingerCapGrid n R).image kOf))
      fun k _ hnot ↦ by
        have hz : (fun z : EuclideanSpace ℝ (Fin (n + 1)) ↦
            schrodingerUnitTimeWindow (MeasureTheory.euclidLast z / (N : ℝ) ^ 2) *
              fourierDispersiveOp (fun r ↦ r ^ 2)
                (MeasureTheory.euclidLast z) (g_k k) (MeasureTheory.euclidInit (d := n + 1) z)) =
            0 := by
          funext z; rw [hgk_zero k hnot, fourierDispersiveOp_apply]; simp
        rw [hz, eLpNorm_zero, ENNReal.zero_rpow_of_pos (by norm_num)], Finset.sum_image hkOf_inj]
    exact Finset.sum_congr rfl fun θ hθ ↦ by simp only [G_θ, hgk_val θ hθ]; rfl
  have hsum_G : (fun z ↦ schrodingerUnitTimeWindow (MeasureTheory.euclidLast z / (N : ℝ) ^ 2) *
        fourierDispersiveOp (fun r ↦ r ^ 2) (MeasureTheory.euclidLast z)
          (∑ k : Fin n → Fin N, g_k k) (MeasureTheory.euclidInit (d := n + 1) z)) =
      ∑ θ ∈ schrodingerCapGrid n R, G_θ θ := by
    rw [hsum_gk]; funext w
    rw [fourierDispersiveOp_finset_sum (schrodingerCapGrid n R) _ _ (fun θ hθ ↦
      (hh_cd θ hθ).continuous.integrable_of_hasCompactSupport (hh_supp θ hθ)), Finset.mul_sum,
      Finset.sum_apply]; rfl
  rw [hsum_G, hmix_k] at hbd_k
  let shearCLE := parabolicShearCLE n hL_pos c₀
  let P_orig : (Fin n → ℤ) → EuclideanSpace ℝ (Fin (n + 1)) → ℂ := fun θ z ↦
    schrodingerUnitTimeWindow (Real.pi ^ 2 * euclidLastCLM n z / R) *
      fourierDispersiveOp (fun r ↦ r ^ 2)
        (euclidLastCLM n z) (g θ) (euclidInitCLM n z)
  let ph : EuclideanSpace ℝ (Fin (n + 1)) → ℂ := fun z ↦
    Complex.exp (Complex.I * ↑(⟪euclidInitCLM n z, c₀⟫_ℝ + euclidLastCLM n z * ‖c₀‖ ^ 2))
  have hshear_eq : ∀ θ z, G_θ θ (shearCLE z) = ((L ^ n)⁻¹ : ℝ) • ((ph z)⁻¹ * P_orig θ z) := by
    intro θ z
    have htime : euclidLastCLM n (shearCLE z) / (N : ℝ) ^ 2 =
        Real.pi ^ 2 * euclidLastCLM n z / R := by
      rw [show shearCLE = parabolicShearCLE n hL_pos c₀ from rfl, euclidLastCLM_parabolicShearCLE]
      have hL_div : L ^ 2 / (N : ℝ) ^ 2 = Real.pi ^ 2 / R := by
        dsimp only [L]; rw [schrodingerCapScale_apply, mul_pow, mul_pow,
          ← Real.rpow_natCast (R ^ (-(1 / 2 : ℝ))) 2, ← Real.rpow_mul hR0.le,
          show -(1 / 2 : ℝ) * (2 : ℕ) = -1 by norm_num, Real.rpow_neg_one]
        field_simp [hN_pos.ne']
      calc L ^ 2 * euclidLastCLM n z / (N : ℝ) ^ 2
          = (L ^ 2 / (N : ℝ) ^ 2) * euclidLastCLM n z := by ring
        _ = Real.pi ^ 2 * euclidLastCLM n z / R := by rw [hL_div]; ring
    dsimp only [G_θ, P_orig, ph]
    rw [htime, fourierDispersiveOp_parabolicShear hL_pos c₀ (g θ) z, Complex.real_smul,
      Complex.real_smul]; ring
  have hP_asm : ∀ θ ∈ schrodingerCapGrid n R, AEStronglyMeasurable (P_orig θ) volume := fun θ hθ ↦
    continuous_mul.comp ((continuous_schrodingerUnitTimeWindow.comp ((continuous_const.mul
      (euclidLastCLM n).continuous).div_const R)).prodMk
      (Continuous.comp (f := fun z ↦ (euclidLastCLM n z, euclidInitCLM n z))
        (g := fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦
          fourierDispersiveOp (fun ρ ↦ ρ ^ 2) p.1 (g θ) p.2)
        (continuous_fourierDispersiveOp (continuous_pow 2).measurable
          ((hg_cd θ hθ).continuous.integrable_of_hasCompactSupport (hg_supp θ hθ)))
        ((euclidLastCLM n).continuous.prodMk (euclidInitCLM n).continuous))) |>.aestronglyMeasurable
  have hph_norm : ∀ z, ‖ph z‖ = 1 := fun z ↦ by
    dsimp only [ph]; rw [mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I]
  have hbd_k' : eLpNorm (∑ θ ∈ schrodingerCapGrid n R, G_θ θ) (ENNReal.ofReal p) volume ≤
      (Ktol : ℝ≥0∞) ^ ((n : ℝ) / 2) * ((C_bd : ℝ≥0∞) * ENNReal.ofReal ((N : ℝ) ^ (2 * ε))) *
        finsetLpMixedNorm (schrodingerCapGrid n R) 2 (ENNReal.ofReal p) G_θ volume := by
    rwa [finsetLpMixedNorm_of_ne_zero_of_ne_top _ two_ne_zero ENNReal.ofNat_ne_top,
      show (2 : ℝ≥0∞).toReal = 2 by simp]
  have hcancel_sh := eLpNorm_comp_cle_norm_cancel shearCLE (inv_pos.mpr (pow_pos hL_pos n))
    G_θ P_orig (fun θ hθ ↦ (continuous_timeWindow_fourierDispersiveOp ((N : ℝ) ^ 2)
      (hh_cd θ hθ) (hh_supp θ hθ)).aestronglyMeasurable) hP_asm
    (fun θ _ z ↦ by
      rw [hshear_eq, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (pow_nonneg hL_pos.le n)),
        norm_mul, norm_inv, hph_norm, inv_one, one_mul])
    (fun z ↦ by
      simp only [Finset.sum_apply, hshear_eq, ← Finset.mul_sum, ← Finset.smul_sum, norm_smul,
        Real.norm_of_nonneg (inv_nonneg.mpr (pow_nonneg hL_pos.le n)), norm_mul, norm_inv,
        hph_norm, inv_one, one_mul])
    hbd_k'
  have hsum_orig : (∑ θ ∈ schrodingerCapGrid n R, P_orig θ) = fun z ↦
      schrodingerUnitTimeWindow (Real.pi ^ 2 * MeasureTheory.euclidLast z / R) *
        fourierDispersiveOp (fun r ↦ r ^ 2)
          (MeasureTheory.euclidLast z) (∑ θ ∈ schrodingerCapGrid n R, g θ)
          (MeasureTheory.euclidInit (d := n + 1) z) := by
    funext z; simp only [Finset.sum_apply, P_orig, ← Finset.mul_sum]; congr 1
    exact (fourierDispersiveOp_finset_sum (schrodingerCapGrid n R) (MeasureTheory.euclidLast z) g
      (fun θ hθ ↦ (hg_cd θ hθ).continuous.integrable_of_hasCompactSupport (hg_supp θ hθ))
      (MeasureTheory.euclidInit (d := n + 1) z)).symm
  rw [hsum_orig, finsetLpMixedNorm_of_ne_zero_of_ne_top _ two_ne_zero ENNReal.ofNat_ne_top,
    show (2 : ℝ≥0∞).toReal = 2 by simp] at hcancel_sh
  change _ ≤ _ * (∑ θ ∈ schrodingerCapGrid n R, eLpNorm (P_orig θ) (ENNReal.ofReal p) volume ^
    (2 : ℝ)) ^ (1 / (2 : ℝ))
  have hsqrt_ge1 : 1 ≤ Real.sqrt R := Real.one_le_sqrt.mpr hR
  have hM_lt : (M : ℝ) < Real.sqrt R + 1 := by
    dsimp only [M]; rw [schrodingerGridBound_apply]; exact Nat.ceil_lt_add_one (Real.sqrt_nonneg R)
  have hN_pow : (N : ℝ) ^ (2 * ε) ≤ (6 : ℝ) ^ (2 * ε) * R ^ ε := by
    have h1 := Real.rpow_le_rpow hN_pos.le (show (N : ℝ) ≤ 6 * Real.sqrt R by
      dsimp only [N]; push_cast; linarith) (by linarith : 0 ≤ 2 * ε)
    rw [Real.mul_rpow (by norm_num) (Real.sqrt_nonneg R), Real.sqrt_eq_rpow,
      ← Real.rpow_mul hR0.le, show (1 / 2 : ℝ) * (2 * ε) = ε by ring] at h1
    exact h1
  refine hcancel_sh.trans (mul_le_mul_of_nonneg_right ?_ bot_le)
  rw [← ENNReal.ofReal_natCast Ktol, ENNReal.ofReal_rpow_of_pos (by positivity : (0 : ℝ) < Ktol),
    ← ENNReal.ofReal_coe_nnreal (p := C_bd), ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  calc (Ktol : ℝ) ^ ((n : ℝ) / 2) * ((C_bd : ℝ) * (N : ℝ) ^ (2 * ε))
      ≤ (Ktol : ℝ) ^ ((n : ℝ) / 2) * (max (C_bd : ℝ) 1 * ((6 : ℝ) ^ (2 * ε) * R ^ ε)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul (le_max_left _ _) hN_pow (Real.rpow_nonneg hN_pos.le _) (by positivity))
          (by positivity)
    _ = (Ktol : ℝ) ^ ((n : ℝ) / 2) * max (C_bd : ℝ) 1 * (6 : ℝ) ^ (2 * ε) * R ^ ε := by ring

end CapDecouplingTransfer

end PaperLib.Analysis.HarmonicAnalysis.DecouplingOscillatoryCore

end
