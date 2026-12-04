module

public import PaperLib.Analysis.BesovHarmonic.HardyMolecules
public import PaperLib.Analysis.HarmonicAnalysis.CalderonZygmund
public import PaperLib.Analysis.HarmonicAnalysis.CalderonZygmundCorollaries.Weighted
public import PaperLib.Analysis.HarmonicAnalysis.CarlesonMeasure
public import Mathlib.Analysis.Calculus.ContDiff.Defs

import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Data.Nat.Pairing
import Mathlib.MeasureTheory.Function.LpSpace.InfiniteSum
import TauCeti.Analysis.Fourier.LpSpace
import TauCeti.MeasureTheory.Integral.DistRpow

/-!
# Calderón–Zygmund $H^1$ Boundedness and Nontangential Mollifier Maximal Bounds

Builds on `PaperLib.Analysis.BesovHarmonic.HardyMolecules` to prove:
1. Calderón–Zygmund operators satisfying atom cancellation map `(1, 2)`-atoms to
   `(1, 2, δ)`-molecules and extend boundedly to `H^{1, 2}_at → H^{1, 2}_at`, yielding
   unconditional `H^{1, 2}_at` boundedness of Riesz and Hilbert transforms;
2. `C¹` mollifiers supported in the unit ball generate nontangential maximal operators bounded
   from `H^{1, ∞}_at` to `L¹`, with concrete non-degenerate witnesses on `(ℝ, volume)`.

All results are proved under standard Lean axioms.

## Main declarations

* `MeasureTheory.IsCalderonZygmundOperator.{integrable_of_isBallHardyAtom,
  isHardyMolecule_of_isBallHardyAtom,exists_hardyExtension,exists_eAtomicHardyNorm_le}`,
  `MeasureTheory.integral_rieszTransform_eq_zero_of_isBallHardyAtom`,
  `MeasureTheory.exists_eAtomicHardyNorm_{rieszTransform_le,hilbertTransform_le}`.
* `MeasureTheory.{mollifierConv,mollifierConv_def,mollifierNontangentialMaximal}`,
  `MeasureTheory.mollifierNontangentialMaximal_{def,eq_iSup,zero,const_smul,real_smul,add_le}`,
  `MeasureTheory.measurable_mollifierNontangentialMaximal`,
  `MeasureTheory.mollifierNontangentialMaximal_tsum_le`,
  `MeasureTheory.exists_{lintegral,eLpNorm_one}_mollifierNontangentialMaximal_le`.
* `MeasureTheory.{realHaarAtomComplex,realHaarAtomComplex_def}`,
  `MeasureTheory.isBallHardyAtom_{top,two}_realHaarAtomComplex`,
  `MeasureTheory.{memAtomicHardy,eAtomicHardyNorm}_hilbertTransform_realHaarAtomComplex*`,
  `MeasureTheory.exists_mollifierNontangentialMaximal_real`.
-/

public section

open Filter Finset Metric MeasureTheory Set
open scoped ENNReal NNReal Topology FourierTransform

namespace MeasureTheory

section LocalShellHelpers
private lemma summable_two_rpow_neg_mul_hcm {ε : ℝ} (hε : 0 < ε) :
    Summable (fun k : ℕ ↦ (2 : ℝ) ^ (-(k : ℝ) * ε)) := by
  have hlt : (2 : ℝ) ^ (-ε) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (neg_lt_zero.mpr hε)
  refine (summable_geometric_of_lt_one (by positivity) hlt).congr fun k ↦ ?_
  rw [← Real.rpow_natCast, ← Real.rpow_mul zero_le_two]; congr 1; ring

private def dyadicShellHcm {E : Type*} [PseudoMetricSpace E] (c : E) (r : ℝ) : ℕ → Set E
  | 0 => ball c r
  | k + 1 => ball c ((2 : ℝ) ^ (k + 1) * r) \ ball c ((2 : ℝ) ^ k * r)

private lemma iUnion_dyadicShellHcm_eq_univ {E : Type*} [PseudoMetricSpace E]
    (c : E) {r : ℝ} (hr : 0 < r) : ⋃ k : ℕ, dyadicShellHcm c r k = Set.univ := by
  ext x; simp only [mem_iUnion, mem_univ, iff_true]; classical
  have hex : ∃ n : ℕ, x ∈ ball c ((2 : ℝ) ^ n * r) := by
    obtain ⟨n, hn⟩ := exists_nat_gt (dist x c / r)
    have hlt : (n : ℝ) < (2 : ℝ) ^ n := by exact_mod_cast Nat.lt_two_pow_self (n := n)
    exact ⟨n, mem_ball.mpr (by nlinarith [(div_lt_iff₀ hr).mp hn])⟩
  have hspec := Nat.find_spec hex
  cases hkeq : Nat.find hex with
  | zero => rw [hkeq, pow_zero, one_mul] at hspec; exact ⟨0, hspec⟩
  | succ m => rw [hkeq] at hspec; exact ⟨m + 1, hspec, Nat.find_min hex (by omega)⟩

private lemma volume_ball_two_mul_hcm {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (c : E) (r : ℝ) :
    (volume : Measure E) (ball c (2 * r)) =
      ENNReal.ofReal ((2 : ℝ) ^ Module.finrank ℝ E) * (volume : Measure E) (ball c r) := by
  rw [Measure.addHaar_ball_mul_of_pos volume c two_pos r, Measure.addHaar_ball_center volume c r]
end LocalShellHelpers

/-! ### 1. Calderón–Zygmund `H^{1, 2}_at → H^{1, 2}_at` Boundedness
(`thm:hcm-cz-molecule`, `thm:hcm-cz-hardy`, `cor:hcm-riesz-hilbert`) -/

section CalderonZygmundHardy
variable {E H G : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [Nontrivial E] [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup G] [InnerProductSpace ℝ G] [CompleteSpace G]

omit [Nontrivial E] in
private lemma cz_atom_annulus_bounds
    {T : Lp H 2 (volume : Measure E) →L[ℝ] Lp G 2 (volume : Measure E)}
    {K : E → E → H →L[ℝ] G} {C₀ C_K : ℝ≥0} {δ : ℝ}
    (hK : IsStandardCZKernel K C₀ C_K δ) (hrep : HasCZKernelRep T K)
    {a : E → H} {c : E} {r : ℝ} (ha_int : Integrable a (volume : Measure E))
    (ha_two : MemLp a 2 (volume : Measure E)) (hr : 0 < r)
    (hsupp : ∀ x ∉ ball c r, a x = 0) (hmean : ∫ x, a x = 0)
    (hL1 : eLpNorm a 1 (volume : Measure E) ≤ 1) (k : ℕ) :
    let U := ball c ((2 : ℝ) ^ (k + 1) * (2 * r)) \ ball c ((2 : ℝ) ^ k * (2 * r))
    let M_K := (C_K : ℝ) * (volume : Measure E).real (ball (0 : E) 1) *
      (2 : ℝ) ^ Module.finrank ℝ E
    eLpNorm (T (ha_two.toLp a)) 2 ((volume : Measure E).restrict U) ≤
      ENNReal.ofReal (M_K * (2 : ℝ) ^ (-(k : ℝ) * δ)) *
        (volume : Measure E) (ball c ((2 : ℝ) ^ (k + 1) * (2 * r))) ^
          ((1 / (2 : ℝ≥0∞)).toReal - 1) ∧
    ∫⁻ x in U, ‖(T (ha_two.toLp a)) x‖ₑ ≤ ENNReal.ofReal (M_K * (2 : ℝ) ^ (-(k : ℝ) * δ)) := by
  intro U M_K
  obtain ⟨_, hmK, hδ, hsize, hs₂, _⟩ := hK
  set d := Module.finrank ℝ E; set aLp := ha_two.toLp a
  set B_k : ℝ := (C_K : ℝ) * (r ^ δ * ((2 : ℝ) ^ (k + 1) * r) ^ (-((d : ℝ) + δ)))
  have hvan : ∀ᵐ y, y ∉ closedBall c r → aLp y = 0 :=
    ha_two.coeFn_toLp.mono fun y hy hmem ↦ hy ▸ hsupp y fun h ↦ hmem (ball_subset_closedBall h)
  have hrep_ae := hrep aLp (closedBall c r) (isCompact_closedBall c r) hvan
  have ha_L1_int : ∫ y, ‖a y‖ ≤ 1 := by
    rw [← ENNReal.ofReal_le_ofReal_iff zero_le_one, ENNReal.ofReal_one,
      ofReal_integral_norm_eq_lintegral_eNorm ha_int, ← eLpNorm_one_eq_lintegral_eNorm ha_int.1]
    exact hL1
  have hpt : ∀ᵐ x ∂((volume : Measure E).restrict U), ‖(T aLp) x‖ ≤ B_k := by
    rw [ae_restrict_iff' (measurableSet_ball.diff measurableSet_ball)]
    filter_upwards [hrep_ae] with x hxrep hxU
    have hx_dist : (2 : ℝ) ^ (k + 1) * r ≤ dist x c :=
      (not_lt.mp (mem_ball.not.mp hxU.2)).trans_eq' (by ring)
    have h2r_le : 2 * r ≤ (2 : ℝ) ^ (k + 1) * r := mul_le_mul_of_nonneg_right
      (by simpa [pow_one] using pow_le_pow_right₀ one_le_two (Nat.succ_le_succ (Nat.zero_le k)))
      hr.le
    have hx_not : x ∉ closedBall c r := fun hmem ↦ by linarith [mem_closedBall.mp hmem]
    have hKx_int : Integrable (fun y ↦ K x y (a y)) (volume : Measure E) := by
      have hmeas : AEStronglyMeasurable (fun y ↦ K x y (a y)) volume :=
        (ContinuousLinearMap.apply ℝ G).aestronglyMeasurable_comp₂ ha_int.1
          (hmK.comp_measurable (measurable_const.prodMk measurable_id)).aestronglyMeasurable
      refine (ha_int.norm.const_mul ((C₀ : ℝ) * r ^ (-(d : ℝ)))).mono' hmeas
        (.of_forall fun y ↦ ?_)
      by_cases hy : y ∈ ball c r
      · have hdy : r < dist x y := by linarith [dist_triangle x y c, mem_ball.mp hy]
        have hne : x ≠ y := fun h ↦ by subst h; linarith [dist_self x]
        exact (ContinuousLinearMap.le_opNorm _ _).trans <| mul_le_mul_of_nonneg_right
          ((hsize x y hne).trans (mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow_of_nonpos hr hdy.le (by simp)) C₀.coe_nonneg)) (norm_nonneg _)
      · rw [hsupp y hy, map_zero, norm_zero]; positivity
    have hKc_int : Integrable (fun y ↦ K x c (a y)) (volume : Measure E) :=
      (K x c).integrable_comp ha_int
    have hdiff_eq : ∫ y, K x y (a y) = ∫ y, (K x y - K x c) (a y) := by
      have h0 : ∫ y, K x c (a y) = 0 := by rw [(K x c).integral_comp_comm ha_int, hmean, map_zero]
      simpa only [sub_apply, h0, sub_zero] using (integral_sub hKx_int hKc_int).symm
    rw [hxrep hx_not, integral_congr_ae (ha_two.coeFn_toLp.mono fun y hy ↦ by rw [hy]), hdiff_eq]
    refine ((norm_integral_le_integral_norm _).trans <|
      integral_mono (hKx_int.sub hKc_int).norm (ha_int.norm.const_mul B_k) fun y ↦ ?_).trans
      (by rw [integral_const_mul]; exact mul_le_of_le_one_right (by positivity) ha_L1_int)
    by_cases hy : y ∈ ball c r
    · have hle_B : ‖K x y - K x c‖ ≤ B_k := (hs₂ x y c (by linarith [mem_ball.mp hy])).trans <|
        mul_le_mul_of_nonneg_left (mul_le_mul
          (Real.rpow_le_rpow dist_nonneg (mem_ball.mp hy).le hδ.le)
          (Real.rpow_le_rpow_of_nonpos (by positivity) hx_dist (by linarith))
          (by positivity) (by positivity)) C_K.coe_nonneg
      exact (ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_mul_of_nonneg_right hle_B (norm_nonneg _))
    · simp [hsupp y hy]
  have hB_prod_le : ENNReal.ofReal B_k * (volume : Measure E) (ball c ((2 : ℝ) ^ (k + 1) * (2 * r)))
      ≤ ENNReal.ofReal (M_K * (2 : ℝ) ^ (-(k : ℝ) * δ)) := by
    rw [Measure.addHaar_ball_of_pos volume c (by positivity),
      ← ENNReal.ofReal_toReal
        (measure_ball_lt_top (μ := (volume : Measure E)) (x := 0) (r := 1)).ne,
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hsimp : B_k * ((2 : ℝ) ^ (k + 1) * (2 * r)) ^ d =
        (C_K : ℝ) * (2 : ℝ) ^ d * (2 : ℝ) ^ (-(k : ℝ) * δ) * (2 : ℝ) ^ (-δ) := by
      have hr_c : r ^ δ * r ^ (-δ) = 1 := by
        rw [← Real.rpow_add hr, add_neg_cancel, Real.rpow_zero]
      have h2k : ((2 : ℝ) ^ (k + 1)) ^ (-δ) = (2 : ℝ) ^ (-(k : ℝ) * δ) * (2 : ℝ) ^ (-δ) := by
        rw [← Real.rpow_natCast (2 : ℝ) (k + 1), ← Real.rpow_mul zero_le_two,
          show ((k + 1 : ℕ) : ℝ) * (-δ) = -(k : ℝ) * δ + (-δ) by push_cast; ring,
          Real.rpow_add two_pos]
      have hmain : ((2 : ℝ) ^ (k + 1) * r) ^ (-((d : ℝ) + δ)) * ((2 : ℝ) ^ (k + 1) * r) ^ d =
          ((2 : ℝ) ^ (k + 1)) ^ (-δ) * r ^ (-δ) := by
        rw [← Real.rpow_natCast ((2 : ℝ) ^ (k + 1) * r) d, ← Real.rpow_add (by positivity),
          show -((d : ℝ) + δ) + (d : ℝ) = -δ by ring, Real.mul_rpow (by positivity) hr.le]
      dsimp only [B_k]
      rw [show (2 : ℝ) ^ (k + 1) * (2 * r) = 2 * ((2 : ℝ) ^ (k + 1) * r) by ring, mul_pow]
      calc (C_K : ℝ) * (r ^ δ * ((2 : ℝ) ^ (k + 1) * r) ^ (-((d : ℝ) + δ))) *
              ((2 : ℝ) ^ d * ((2 : ℝ) ^ (k + 1) * r) ^ d)
          = (C_K : ℝ) * (2 : ℝ) ^ d * (r ^ δ * (((2 : ℝ) ^ (k + 1) * r) ^ (-((d : ℝ) + δ)) *
              ((2 : ℝ) ^ (k + 1) * r) ^ d)) := by ring
        _ = (C_K : ℝ) * (2 : ℝ) ^ d * (2 : ℝ) ^ (-(k : ℝ) * δ) * (2 : ℝ) ^ (-δ) := by
              rw [hmain, ← mul_assoc (r ^ δ), mul_right_comm (r ^ δ), hr_c, one_mul, h2k]; ring
    have hstep : B_k * ((2 : ℝ) ^ (k + 1) * (2 * r)) ^ d ≤
        (C_K : ℝ) * (2 : ℝ) ^ d * (2 : ℝ) ^ (-(k : ℝ) * δ) := by
      rw [hsimp]
      exact mul_le_of_le_one_right (by positivity)
        (Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (neg_lt_zero.mpr hδ)).le
    rw [← mul_assoc]
    exact (mul_le_mul_of_nonneg_right hstep ENNReal.toReal_nonneg).trans_eq
      (by dsimp [M_K, measureReal_def]; ring)
  set Bball := ball c ((2 : ℝ) ^ (k + 1) * (2 * r))
  refine ⟨?_, ((lintegral_mono_ae (hpt.mono fun x hx ↦ (ofReal_norm _).symm.trans_le
    (ENNReal.ofReal_le_ofReal hx))).trans_eq (by rw [setLIntegral_const])).trans
      ((mul_le_mul_right (measure_mono Set.sdiff_subset) _).trans hB_prod_le)⟩
  have hB0 : 0 < (volume : Measure E) Bball :=
    isOpen_ball.measure_pos (volume : Measure E) ⟨c, mem_ball_self (by positivity)⟩
  have h1 := eLpNorm_le_of_ae_bound (p := 2) (Lp.aestronglyMeasurable (T aLp)).restrict hpt
  rw [Measure.restrict_apply_univ, ENNReal.toReal_ofNat, mul_comm] at h1
  have hle_const := h1.trans (mul_le_mul_right
    (ENNReal.rpow_le_rpow (measure_mono Set.sdiff_subset) (by positivity)) _)
  have hexp_split : (volume : Measure E) Bball ^ ((2 : ℝ)⁻¹) =
      (volume : Measure E) Bball * (volume : Measure E) Bball ^ ((1 / (2 : ℝ≥0∞)).toReal - 1) := by
    conv_lhs => rw [show (2 : ℝ)⁻¹ = 1 + ((1 / (2 : ℝ≥0∞)).toReal - 1) by simp [one_div]]
    rw [ENNReal.rpow_add _ _ hB0.ne' measure_ball_lt_top.ne, ENNReal.rpow_one]
  rw [hexp_split, ← mul_assoc] at hle_const
  exact hle_const.trans (mul_le_mul_left hB_prod_le _)

omit [Nontrivial E] in
private lemma cz_atom_integrable
    {T : Lp H 2 (volume : Measure E) →L[ℝ] Lp G 2 (volume : Measure E)}
    {K : E → E → H →L[ℝ] G} {C₀ C_K : ℝ≥0} {δ : ℝ}
    (hK : IsStandardCZKernel K C₀ C_K δ) (hrep : HasCZKernelRep T K)
    {a : E → H} (ha : IsBallHardyAtom (volume : Measure E) 2 a) :
    Integrable (T ((ha.memLp_two le_rfl).toLp a)) (volume : Measure E) := by
  have hδ : 0 < δ := hK.2.2.1; have ha₂ := ha.memLp_two le_rfl
  have hL1 : eLpNorm a 1 (volume : Measure E) ≤ 1 := ha.eLpNorm_one_le (by norm_num)
  obtain ⟨ha_int, c, r, hr, _, _, hsupp, hmean, _⟩ := ha
  refine ⟨Lp.aestronglyMeasurable _, ?_⟩
  rw [HasFiniteIntegral, ← setLIntegral_univ,
    ← iUnion_dyadicShellHcm_eq_univ c (by positivity : 0 < 2 * r)]
  refine (lintegral_iUnion_le _ _).trans_lt ?_
  have h0 : ∫⁻ x in dyadicShellHcm c (2 * r) 0, ‖(T (ha₂.toLp a)) x‖ₑ < ∞ := by
    have : IsFiniteMeasure ((volume : Measure E).restrict (ball c (2 * r))) :=
      isFiniteMeasure_restrict.2 measure_ball_lt_top.ne
    exact ((Lp.memLp (T (ha₂.toLp a))).restrict (ball c (2 * r))).integrable (by norm_num) |>.2
  set M_K := (C_K : ℝ) * (volume : Measure E).real (ball (0 : E) 1) * (2 : ℝ) ^ Module.finrank ℝ E
  have htail : ∑' k : ℕ, ∫⁻ x in dyadicShellHcm c (2 * r) (k + 1), ‖(T (ha₂.toLp a)) x‖ₑ < ∞ := by
    refine (_root_.tsum_le_tsum fun k ↦ (cz_atom_annulus_bounds hK hrep ha_int ha₂ hr
      hsupp hmean hL1 k).2).trans_lt ?_
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity)
      ((summable_two_rpow_neg_mul_hcm hδ).mul_left M_K)]
    exact ENNReal.ofReal_lt_top
  rw [tsum_eq_zero_add' CompleteLattice.summable]
  exact ENNReal.add_lt_top.mpr ⟨h0, htail⟩

omit [Nontrivial E] in
/-- Automatic Bochner integrability of `T (a.toLp)` for any `L²`-bounded operator `T` represented
off-support by a standard Calderón–Zygmund kernel `K` and any `(1, 2)`-atom `a`. -/
theorem IsCalderonZygmundOperator.integrable_of_isBallHardyAtom
    {T : Lp H 2 (volume : Measure E) →L[ℝ] Lp G 2 (volume : Measure E)}
    {K : E → E → H →L[ℝ] G} {C₀ C_K : ℝ≥0} {δ : ℝ}
    (hK : IsStandardCZKernel K C₀ C_K δ) (hrep : HasCZKernelRep T K)
    {a : E → H} (ha : IsBallHardyAtom (volume : Measure E) 2 a) :
    Integrable (T ((ha.memLp_two le_rfl).toLp a)) (volume : Measure E) :=
  cz_atom_integrable hK hrep ha

omit [Nontrivial E] in
/-- Every Calderón–Zygmund operator satisfying atom cancellation maps any `(1, 2)`-atom `a`
to a `(1, 2, δ)`-molecule with explicit uniform molecular constant. -/
theorem IsCalderonZygmundOperator.isHardyMolecule_of_isBallHardyAtom
    {T : Lp H 2 (volume : Measure E) →L[ℝ] Lp G 2 (volume : Measure E)}
    {K : E → E → H →L[ℝ] G} {C₀ C_K : ℝ≥0} {δ : ℝ}
    (hK : IsStandardCZKernel K C₀ C_K δ) (hrep : HasCZKernelRep T K)
    {a : E → H} (ha : IsBallHardyAtom (volume : Measure E) 2 a)
    (hcancel : ∫ x, (T ((ha.memLp_two le_rfl).toLp a)) x = 0) :
    ∃ (c : E) (r : ℝ), IsHardyMolecule 2 δ c (2 * r)
      ((2 : ℝ) ^ ((Module.finrank ℝ E : ℝ) / 2) * ‖T‖ +
        (C_K : ℝ) * (volume : Measure E).real (ball (0 : E) 1) * (2 : ℝ) ^ Module.finrank ℝ E)
      (T ((ha.memLp_two le_rfl).toLp a)) := by
  have hδ : 0 < δ := hK.2.2.1; have ha₂ := ha.memLp_two le_rfl
  have hL1 : eLpNorm a 1 (volume : Measure E) ≤ 1 := ha.eLpNorm_one_le (by norm_num)
  have hT_int := cz_atom_integrable hK hrep ha
  obtain ⟨ha_int, c, r, hr, _, hBtop, hsupp, hmean, hnorm⟩ := ha
  set d := Module.finrank ℝ E
  set M_T : ℝ := (2 : ℝ) ^ ((d : ℝ) / 2) * ‖T‖ +
    (C_K : ℝ) * (volume : Measure E).real (ball (0 : E) 1) * (2 : ℝ) ^ d
  refine ⟨c, r, isHardyMolecule_iff.mpr ⟨hδ, by positivity, by positivity, hT_int, hcancel, ?_,
    fun k ↦ ?_⟩⟩
  · have hvol_scale : (volume : Measure E) (ball c r) ^ ((1 / (2 : ℝ≥0∞)).toReal - 1) =
        ENNReal.ofReal ((2 : ℝ) ^ ((d : ℝ) / 2)) *
          (volume : Measure E) (ball c (2 * r)) ^ ((1 / (2 : ℝ≥0∞)).toReal - 1) := by
      rw [volume_ball_two_mul_hcm c r,
        ENNReal.mul_rpow_of_ne_top ENNReal.ofReal_ne_top hBtop.ne, ← mul_assoc,
        ENNReal.ofReal_rpow_of_pos (by positivity), ← ENNReal.ofReal_mul (by positivity)]
      have h1 :
          (2 : ℝ) ^ ((d : ℝ) / 2) * ((2 : ℝ) ^ d) ^ ((1 / (2 : ℝ≥0∞)).toReal - 1) = 1 := by
        rw [← Real.rpow_natCast (2 : ℝ) d, ← Real.rpow_mul zero_le_two, ← Real.rpow_add two_pos]
        simp [one_div]; ring_nf; exact Real.rpow_zero 2
      rw [h1, ENNReal.ofReal_one, one_mul]
    calc eLpNorm (T (ha₂.toLp a)) 2 ((volume : Measure E).restrict (ball c (2 * r)))
        ≤ ‖T‖ₑ * ‖ha₂.toLp a‖ₑ :=
          (eLpNorm_restrict_le _ _ _ _).trans ((Lp.eNorm_def _).symm.trans_le (T.le_opENorm _))
      _ ≤ ENNReal.ofReal ‖T‖ *
            (volume : Measure E) (ball c r) ^ ((1 / (2 : ℝ≥0∞)).toReal - 1) := by
          rw [← ofReal_norm T, Lp.eNorm_toLp ha₂]; exact mul_le_mul_right hnorm _
      _ ≤ ENNReal.ofReal M_T *
            (volume : Measure E) (ball c (2 * r)) ^ ((1 / (2 : ℝ≥0∞)).toReal - 1) := by
          rw [hvol_scale, ← mul_assoc, ← ENNReal.ofReal_mul (norm_nonneg T), mul_comm ‖T‖]
          exact mul_le_mul_left
            (ENNReal.ofReal_le_ofReal (le_add_of_nonneg_right (by positivity))) _
  · exact (cz_atom_annulus_bounds hK hrep ha_int ha₂ hr hsupp hmean hL1 k).1.trans
      (mul_le_mul_left (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
        (le_add_of_nonneg_left (by positivity)) (by positivity))) _)

omit [Nontrivial E] in
private lemma pack_atomic_series {lam : ℕ → ℝ} {g : ℕ → E → G} {C : ℝ} (hC : 0 < C)
    (hlam : Summable fun k ↦ |lam k|)
    (hg : ∀ k, MemAtomicHardy (volume : Measure E) 2 (g k) ∧
      eAtomicHardyNorm (volume : Measure E) 2 (g k) < ENNReal.ofReal C)
    (L : ℕ → Lp G 1 (volume : Measure E))
    (hL_ae : ∀ k, (L k : E → G) =ᵐ[volume] fun x ↦ lam k • g k x) :
    MemAtomicHardy (volume : Measure E) 2 (⇑(∑' k, L k)) ∧
      eAtomicHardyNorm (volume : Measure E) 2 (⇑(∑' k, L k)) ≤
        ENNReal.ofReal C * ∑' k, ‖lam k‖ₑ := by
  have hchoice : ∀ k, ∃ (μ : ℕ → ℝ) (b : ℕ → E → G),
      IsAtomicHardyDecomp (volume : Measure E) 2 (g k) μ b ∧ ∑' j, ‖μ j‖ₑ < ENNReal.ofReal C :=
    fun k ↦ let ⟨_, ⟨μ, b, hdec, rfl⟩, hS⟩ := sInf_lt_iff.mp (hg k).2; ⟨μ, b, hdec, hS⟩
  choose μ b hdec hμ_lt using hchoice
  let e : ℕ ≃ ℕ × ℕ := Nat.pairEquiv.symm
  let lam' : ℕ → ℝ := fun n ↦ lam (e n).1 * μ (e n).1 (e n).2
  let a' : ℕ → E → G := fun n ↦ b (e n).1 (e n).2
  have hμ_sum_le : ∀ k, ∑' j, |μ k j| ≤ C := fun k ↦ by
    rw [← ENNReal.ofReal_le_ofReal_iff hC.le,
      ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ abs_nonneg _) (hdec k).1]
    simpa only [Real.eNorm_eq_ofReal_abs] using (hμ_lt k).le
  have hsum_lam' : Summable fun n ↦ |lam' n| := by
    rw [← Equiv.summable_iff e.symm]
    have hprod : Summable fun p : ℕ × ℕ ↦ |lam p.1| * |μ p.1 p.2| :=
      (summable_prod_of_nonneg (f := fun p : ℕ × ℕ ↦ |lam p.1| * |μ p.1 p.2|)
        (fun _ ↦ by positivity)).mpr
        ⟨fun k ↦ (hdec k).1.mul_left |lam k|,
          Summable.of_nonneg_of_le (fun _ ↦ tsum_nonneg fun _ ↦ by positivity)
            (fun k ↦ by
              dsimp only
              rw [tsum_mul_left]
              exact mul_le_mul_of_nonneg_left (hμ_sum_le k) (abs_nonneg _))
            (hlam.mul_right C)⟩
    exact hprod.congr fun ⟨k, j⟩ ↦ by simp [lam', e, abs_mul]
  have hA_int : ∀ n, Integrable (fun x ↦ lam' n • a' n x) (volume : Measure E) := fun n ↦
    ((hdec (e n).1).2.1 (e n).2).integrable.smul (lam' n)
  let A : ℕ → Lp G 1 (volume : Measure E) :=
    fun n ↦ (memLp_one_iff_integrable.2 (hA_int n)).toLp _
  have hA_enorm : ∀ n, ‖A n‖ₑ ≤ ‖lam' n‖ₑ := fun n ↦ by
    rw [Lp.eNorm_toLp (memLp_one_iff_integrable.2 (hA_int n)),
      show (fun x ↦ lam' n • a' n x) = lam' n • a' n from rfl, eLpNorm_const_smul]
    exact mul_le_of_le_one_right zero_le
      (((hdec (e n).1).2.1 (e n).2).eLpNorm_one_le (by norm_num))
  have hlam'_enorm_le : ∑' n, ‖lam' n‖ₑ ≤ ENNReal.ofReal C * ∑' k, ‖lam k‖ₑ := by
    calc ∑' n, ‖lam' n‖ₑ
        = ∑' p : ℕ × ℕ, ‖lam p.1‖ₑ * ‖μ p.1 p.2‖ₑ := by
          rw [← Equiv.tsum_eq e.symm]; exact tsum_congr fun ⟨k, j⟩ ↦ by simp [lam', e, eNorm_mul]
      _ = ∑' k, ‖lam k‖ₑ * ∑' j, ‖μ k j‖ₑ := by
          rw [tsum_prod']; exact tsum_congr fun _ ↦ by dsimp only; exact ENNReal.tsum_mul_left
      _ ≤ ENNReal.ofReal C * ∑' k, ‖lam k‖ₑ := by
          rw [mul_comm, ← ENNReal.tsum_mul_right]
          exact _root_.tsum_le_tsum fun k ↦ mul_le_mul_right (hμ_lt k).le _
  have hlam'_ne_top : ∑' n, ‖lam' n‖ₑ ≠ ∞ := by
    have hlam_ne : ∑' k, ‖lam k‖ₑ ≠ ∞ := by
      have hnn : Summable fun k ↦ ‖lam k‖₊ :=
        NNReal.summable_coe.1 (by simpa only [coe_nnNorm, Real.norm_eq_abs] using hlam)
      simpa only [eNorm_eq_nnNorm] using ENNReal.tsum_coe_ne_top_iff_summable.2 hnn
    exact ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hlam_ne) hlam'_enorm_le
  have hA_ne_top : ∑' n, ‖A n‖ₑ ≠ ∞ :=
    ne_top_of_le_ne_top hlam'_ne_top (_root_.tsum_le_tsum hA_enorm)
  have hrow_ne : ∀ k, ∑' j, ‖A (e.symm (k, j))‖ₑ ≠ ∞ := fun k ↦ by
    refine ne_top_of_le_ne_top
      (ENNReal.mul_ne_top (eNorm_ne_top (x := lam k)) (hμ_lt k).ne_top) ?_
    rw [← ENNReal.tsum_mul_left]
    exact _root_.tsum_le_tsum fun j ↦
      (hA_enorm (e.symm (k, j))).trans_eq (by simp [lam', e, eNorm_mul])
  have htsum_eq : ∑' n, A n = ∑' k, L k := by
    have hprodA : Summable (fun p : ℕ × ℕ ↦ A (e.symm p)) :=
      (Equiv.summable_iff e.symm).mpr (Summable.of_eNorm hA_ne_top)
    rw [← Equiv.tsum_eq e.symm, hprodA.tsum_prod' (fun k ↦ Summable.of_eNorm (hrow_ne k))]
    refine tsum_congr fun k ↦ Lp.ext ?_
    have hae_j : ∀ᵐ x ∂(volume : Measure E), ∀ j,
        (A (e.symm (k, j)) : E → G) x = lam k • (μ k j • b k j x) :=
      ae_all_iff.mpr fun j ↦
        ((memLp_one_iff_integrable.2 (hA_int (e.symm (k, j)))).coeFn_toLp).mono fun x hx ↦ by
          simpa [A, lam', a', e, mul_smul] using hx
    filter_upwards [Lp.coeFn_tsum (hrow_ne k), hae_j, hL_ae k, (hdec k).2.2] with x h1 h2 h3 h4
    rw [h1, h3, h4, tsum_congr h2, tsum_const_smul'' (lam k)]
  have hdec_all : IsAtomicHardyDecomp (volume : Measure E) 2 (⇑(∑' k, L k)) lam' a' :=
    ⟨hsum_lam', fun n ↦ (hdec (e n).1).2.1 (e n).2, by
      rw [← htsum_eq]
      filter_upwards [Lp.coeFn_tsum hA_ne_top,
        ae_all_iff.mpr fun n ↦ (memLp_one_iff_integrable.2 (hA_int n)).coeFn_toLp] with x h1 h2
      rw [h1]; exact tsum_congr h2⟩
  exact ⟨⟨lam', a', hdec_all⟩, hdec_all.eAtomicHardyNorm_le.trans hlam'_enorm_le⟩

private lemma tendstoInMeasure_zero_of_cz_tendsto_eLpNorm_one
    {T : Lp H 2 (volume : Measure E) →L[ℝ] Lp G 2 (volume : Measure E)}
    {K : E → E → H →L[ℝ] G} (hT : IsCalderonZygmundOperator T K)
    {gSeq : ℕ → Lp H 2 (volume : Measure E)}
    (hg : Tendsto (fun N ↦ eLpNorm (gSeq N) 1 (volume : Measure E)) atTop (𝓝 0)) :
    TendstoInMeasure (volume : Measure E) (fun N x ↦ (T (gSeq N)) x) atTop (0 : E → G) := by
  obtain ⟨A, hA⟩ := hT.exists_weakType_one_one
  intro ε hε
  rcases eq_or_ne ε ∞ with rfl | hε_top
  · convert tendsto_const_nhds (x := (0 : ℝ≥0∞)) using 1; ext N; simp [eNorm_ne_top]
  · set t : ℝ≥0∞ := ε / 2
    have ht0 : t ≠ 0 := (ENNReal.div_pos hε.ne' (by norm_num)).ne'
    have httop : t ≠ ∞ := ENNReal.div_ne_top hε_top (by norm_num)
    have hupper : Tendsto (fun N ↦ (t⁻¹ * A) * eLpNorm (gSeq N) 1 volume) atTop (𝓝 0) := by
      simpa using (ENNReal.Tendsto.const_mul hg
        (Or.inr (ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr ht0) ENNReal.coe_ne_top)))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hupper (fun _ ↦ zero_le)
      fun N ↦ ?_
    have hsub : {x | ε ≤ edist ((T (gSeq N)) x) 0} ⊆ {x | t < ‖(T (gSeq N)) x‖ₑ} := fun x hx ↦ by
      simp only [mem_ofPred_eq, edist_zero_right] at hx ⊢
      exact (ENNReal.half_lt_self hε.ne' hε_top).trans_le hx
    have hw := hA (gSeq N) t
    rw [← eLpNorm_one_eq_lintegral_eNorm (Lp.aestronglyMeasurable _)] at hw
    calc (volume : Measure E) {x | ε ≤ edist ((T (gSeq N)) x) 0}
        ≤ t⁻¹ * (t * (volume : Measure E) {x | t < ‖(T (gSeq N)) x‖ₑ}) := by
          rw [← mul_assoc, ENNReal.inv_mul_cancel ht0 httop, one_mul]; exact measure_mono hsub
      _ ≤ (t⁻¹ * A) * eLpNorm (gSeq N) 1 volume := by rw [mul_assoc]; exact mul_le_mul_right hw _

private lemma tendsto_range_atTop : Tendsto (Finset.range) atTop atTop :=
  Filter.tendsto_atTop_atTop.mpr fun s ↦ ⟨s.sup id + 1, fun _ hN _ hx ↦
    Finset.mem_range.mpr (by have := Finset.le_sup (f := id) hx; dsimp only [id] at this; omega)⟩

omit [Nontrivial E] in
private lemma cz_build_L1_sum
    {T : Lp H 2 (volume : Measure E) →L[ℝ] Lp G 2 (volume : Measure E)}
    {K : E → E → H →L[ℝ] G} (hT : IsCalderonZygmundOperator T K) {C : ℝ} (hC : 0 < C)
    (hatom : ∀ (a : E → H) (ha : IsBallHardyAtom (volume : Measure E) 2 a),
      MemAtomicHardy (volume : Measure E) 2 (T ((ha.memLp_two le_rfl).toLp a)) ∧
        eAtomicHardyNorm (volume : Measure E) 2 (T ((ha.memLp_two le_rfl).toLp a)) <
          ENNReal.ofReal C)
    {f : E → H} {lam : ℕ → ℝ} {a : ℕ → E → H}
    (h : IsAtomicHardyDecomp (volume : Measure E) 2 f lam a) :
    ∃ L : ℕ → Lp G 1 (volume : Measure E),
      MemAtomicHardy (volume : Measure E) 2 (⇑(∑' k, L k)) ∧
      eAtomicHardyNorm (volume : Measure E) 2 (⇑(∑' k, L k)) ≤
        ENNReal.ofReal C * ∑' k, ‖lam k‖ₑ ∧
      Tendsto (fun N : ℕ ↦ eLpNorm (fun x ↦ (⇑(∑' k, L k)) x -
        ∑ k ∈ Finset.range N, lam k • (T (((h.2.1 k).memLp_two le_rfl).toLp (a k))) x) 1 volume)
        atTop (𝓝 0) := by
  have hint_k : ∀ k,
      Integrable (fun x ↦ lam k • (T (((h.2.1 k).memLp_two le_rfl).toLp (a k))) x) volume :=
    let ⟨⟨_, _, _, hK⟩, hrep, _⟩ := hT
    fun k ↦ (IsCalderonZygmundOperator.integrable_of_isBallHardyAtom hK hrep (h.2.1 k)).smul (lam k)
  let L : ℕ → Lp G 1 (volume : Measure E) :=
    fun k ↦ (memLp_one_iff_integrable.2 (hint_k k)).toLp _
  have hL_ae : ∀ k, (L k : E → G) =ᵐ[volume]
      fun x ↦ lam k • (T (((h.2.1 k).memLp_two le_rfl).toLp (a k))) x := fun k ↦
    (memLp_one_iff_integrable.2 (hint_k k)).coeFn_toLp
  have hL_ne : ∑' k, ‖L k‖ₑ ≠ ∞ := by
    have hlam_ne : ∑' k, ‖lam k‖ₑ ≠ ∞ := by
      have hnn : Summable fun k ↦ ‖lam k‖₊ :=
        NNReal.summable_coe.1 (by simpa only [coe_nnNorm, Real.norm_eq_abs] using h.1)
      simpa only [eNorm_eq_nnNorm] using ENNReal.tsum_coe_ne_top_iff_summable.2 hnn
    have htop_bd : ∑' k, ‖lam k‖ₑ * ENNReal.ofReal C ≠ ∞ := by
      rw [ENNReal.tsum_mul_right]
      exact ENNReal.mul_ne_top hlam_ne ENNReal.ofReal_ne_top
    refine ne_top_of_le_ne_top htop_bd (_root_.tsum_le_tsum fun k ↦ ?_)
    rw [Lp.eNorm_toLp (memLp_one_iff_integrable.2 (hint_k k)),
      show (fun x ↦ lam k • (T (((h.2.1 k).memLp_two le_rfl).toLp (a k))) x) =
        lam k • ⇑(T (((h.2.1 k).memLp_two le_rfl).toLp (a k))) from rfl, eLpNorm_const_smul]
    exact mul_le_mul_right ((eLpNorm_one_le_eAtomicHardyNorm (by norm_num) _).trans
      (hatom (a k) (h.2.1 k)).2.le) _
  obtain ⟨hmem, hnorm⟩ := pack_atomic_series hC h.1 (fun k ↦ hatom (a k) (h.2.1 k)) L hL_ae
  have htend0 : Tendsto (fun N : ℕ ↦ ‖(∑' k, L k) - ∑ k ∈ Finset.range N, L k‖ₑ) atTop (𝓝 0) := by
    have hsub : Tendsto (fun N : ℕ ↦ (∑' k, L k) - ∑ k ∈ Finset.range N, L k) atTop (𝓝 0) := by
      simpa [sub_self] using (tendsto_const_nhds (x := ∑' k, L k)).sub
        ((Summable.of_eNorm hL_ne).hasSum.comp tendsto_range_atTop)
    simpa [Function.comp_def] using (continuous_eNorm.tendsto (0 : Lp G 1 volume)).comp hsub
  refine ⟨L, hmem, hnorm, htend0.congr fun N ↦ ?_⟩
  rw [Lp.eNorm_def]; refine eLpNorm_congr_ae ?_
  filter_upwards [Lp.coeFn_sub (∑' k, L k) (∑ k ∈ Finset.range N, L k),
    Lp.coeFn_fun_finsetSum (Finset.range N) L, ae_all_iff.mpr hL_ae] with x h1 h2 h3
  simp only [Pi.sub_apply] at h1 ⊢
  rw [h1, h2]; exact congrArg (_ - ·) (Finset.sum_congr rfl fun k _ ↦ h3 k)

/-- **Calderón–Zygmund `H^{1, 2}_at → H^{1, 2}_at` Extension Theorem**: every Calderón–Zygmund
operator `T` satisfying cancellation on `(1, 2)`-atoms extends canonically to all
`f ∈ MemAtomicHardy volume 2`, mapping atomic series in `L¹`, agreeing a.e. with `T (hf₂.toLp f)`
whenever `MemLp f 2 volume`, with norm bound `ENNReal.ofReal C * eAtomicHardyNorm volume 2 f`. -/
theorem IsCalderonZygmundOperator.exists_hardyExtension
    {T : Lp H 2 (volume : Measure E) →L[ℝ] Lp G 2 (volume : Measure E)}
    {K : E → E → H →L[ℝ] G} (hT : IsCalderonZygmundOperator T K)
    (hcancel : ∀ (a : E → H) (ha : IsBallHardyAtom (volume : Measure E) 2 a),
      ∫ x, (T ((ha.memLp_two le_rfl).toLp a)) x = 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ (f : E → H), MemAtomicHardy (volume : Measure E) 2 f →
      ∃ Tf : E → G, MemAtomicHardy (volume : Measure E) 2 Tf ∧
        eAtomicHardyNorm (volume : Measure E) 2 Tf ≤
          ENNReal.ofReal C * eAtomicHardyNorm (volume : Measure E) 2 f ∧
        (∀ (lam : ℕ → ℝ) (a : ℕ → E → H) (h : IsAtomicHardyDecomp (volume : Measure E) 2 f lam a),
          Tendsto (fun N : ℕ ↦ eLpNorm
            (fun x ↦ Tf x - ∑ k ∈ Finset.range N,
              lam k • (T (((h.2.1 k).memLp_two le_rfl).toLp (a k))) x)
            1 (volume : Measure E)) atTop (𝓝 0)) ∧
        (∀ (hf₂ : MemLp f 2 (volume : Measure E)), Tf =ᵐ[volume] T (hf₂.toLp f)) := by
  obtain ⟨C₀, C_K, δ, hK⟩ := hT.1
  have hrep := hT.2.1; have hδ : 0 < δ := hK.2.2.1; set d := Module.finrank ℝ E
  set M_T : ℝ := (2 : ℝ) ^ ((d : ℝ) / 2) * ‖T‖ +
    (C_K : ℝ) * (volume : Measure E).real (ball (0 : E) 1) * (2 : ℝ) ^ d
  set C : ℝ := hardyMoleculeAtomicConst d δ * M_T + 1
  have hC_pos : 0 < C := by have := hardyMoleculeAtomicConst_pos d hδ; positivity
  have hatom : ∀ (a : E → H) (ha : IsBallHardyAtom (volume : Measure E) 2 a),
      MemAtomicHardy (volume : Measure E) 2 (T ((ha.memLp_two le_rfl).toLp a)) ∧
        eAtomicHardyNorm (volume : Measure E) 2 (T ((ha.memLp_two le_rfl).toLp a)) <
          ENNReal.ofReal C := by
    intro a ha
    obtain ⟨_, _, hmol⟩ :=
      IsCalderonZygmundOperator.isHardyMolecule_of_isBallHardyAtom hK hrep ha (hcancel a ha)
    exact ⟨hmol.memAtomicHardy (by norm_num), (hmol.eAtomicHardyNorm_le (by norm_num)).trans_lt
      ((ENNReal.ofReal_lt_ofReal_iff hC_pos).mpr (by dsimp [C]; linarith))⟩
  have hpart : ∀ {f : E → H} {lam : ℕ → ℝ} {a : ℕ → E → H}
      (h : IsAtomicHardyDecomp (volume : Measure E) 2 f lam a) (N : ℕ),
      (⇑(T (∑ k ∈ Finset.range N, lam k • ((h.2.1 k).memLp_two le_rfl).toLp (a k))) : E → G) =ᵐ[
          volume]
        fun x ↦
          ∑ k ∈ Finset.range N, lam k • (T (((h.2.1 k).memLp_two le_rfl).toLp (a k))) x := by
    intro f lam a h N; rw [map_sum]
    have hsm : ∀ k, (⇑(T (lam k • ((h.2.1 k).memLp_two le_rfl).toLp (a k))) : E → G) =ᵐ[volume]
        fun x ↦ lam k • (T (((h.2.1 k).memLp_two le_rfl).toLp (a k))) x := fun k ↦ by
      rw [map_smul]; exact Lp.coeFn_smul (lam k) (T (((h.2.1 k).memLp_two le_rfl).toLp (a k)))
    filter_upwards [Lp.coeFn_fun_finsetSum (Finset.range N)
      (fun k ↦ T (lam k • ((h.2.1 k).memLp_two le_rfl).toLp (a k))), ae_all_iff.mpr hsm]
      with x h1 h2
    rw [h1]; exact Finset.sum_congr rfl fun k _ ↦ h2 k
  have hrtend : ∀ {f : E → H} {lam : ℕ → ℝ} {a : ℕ → E → H}
      (h : IsAtomicHardyDecomp (volume : Measure E) 2 f lam a),
      Tendsto (fun N : ℕ ↦ eLpNorm (fun x ↦ f x -
        (⇑(∑ k ∈ Finset.range N, lam k • ((h.2.1 k).memLp_two le_rfl).toLp (a k)) : E → H) x)
        1 volume) atTop (𝓝 0) := by
    intro f lam a h
    refine (h.tendsto_eLpNorm_one_sub_sum (by norm_num) |>.comp tendsto_range_atTop).congr
      fun N ↦ ?_
    refine eLpNorm_congr_ae ?_
    have hsm : ∀ k, (⇑(lam k • ((h.2.1 k).memLp_two le_rfl).toLp (a k)) : E → H) =ᵐ[volume]
        fun x ↦ lam k • a k x := fun k ↦
      (Lp.coeFn_smul (lam k) (((h.2.1 k).memLp_two le_rfl).toLp (a k))).trans
        (((h.2.1 k).memLp_two le_rfl).coeFn_toLp.mono fun x hx ↦ by simp [hx])
    filter_upwards [Lp.coeFn_fun_finsetSum (Finset.range N)
        (fun k ↦ lam k • ((h.2.1 k).memLp_two le_rfl).toLp (a k)), ae_all_iff.mpr hsm]
      with x h1 h2
    rw [h1]; exact congrArg (f x - ·) (Finset.sum_congr rfl fun k _ ↦ (h2 k).symm)
  refine ⟨C, hC_pos, fun f ⟨lam₀, a₀, h₀⟩ ↦ ?_⟩
  obtain ⟨L₀, hmem₀, _, htend₀⟩ := cz_build_L1_sum hT hC_pos hatom h₀
  let Tf : E → G := ⇑(∑' k, L₀ k)
  let S₀ : ℕ → Lp H 2 volume :=
    fun N ↦ ∑ k ∈ Finset.range N, lam₀ k • ((h₀.2.1 k).memLp_two le_rfl).toLp (a₀ k)
  have hindep : ∀ {lam : ℕ → ℝ} {a : ℕ → E → H}
      (h : IsAtomicHardyDecomp (volume : Measure E) 2 f lam a) {g : E → G},
      Tendsto (fun N : ℕ ↦ eLpNorm (fun x ↦ g x -
        ∑ k ∈ Finset.range N, lam k • (T (((h.2.1 k).memLp_two le_rfl).toLp (a k))) x) 1 volume)
        atTop (𝓝 0) → g =ᵐ[volume] Tf := by
    intro lam a h g htendg
    let S₁ : ℕ → Lp H 2 volume :=
      fun N ↦ ∑ k ∈ Finset.range N, lam k • ((h.2.1 k).memLp_two le_rfl).toLp (a k)
    have hdiff : Tendsto (fun N ↦ eLpNorm (S₁ N - S₀ N) 1 volume) atTop (𝓝 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        (by simpa only [zero_add] using (hrtend h₀).add (hrtend h)) (fun _ ↦ zero_le) fun N ↦ by
          have hae : ⇑(S₁ N - S₀ N) =ᵐ[volume]
              (fun x ↦ f x - (S₀ N : E → H) x) - (fun x ↦ f x - (S₁ N : E → H) x) :=
            (Lp.coeFn_sub (S₁ N) (S₀ N)).mono fun x hx ↦ by
              simp only [Pi.sub_apply] at hx ⊢; rw [hx]; abel
          rw [eLpNorm_congr_ae hae]
          exact eLpNorm_sub_le (μ := (volume : Measure E))
            (f := fun x ↦ f x - (S₀ N : E → H) x)
            (g := fun x ↦ f x - (S₁ N : E → H) x) le_rfl
    have hmeas_diff : TendstoInMeasure volume (fun N x ↦ (T (S₁ N - S₀ N)) x) atTop
        (fun x ↦ g x - Tf x) :=
      tendstoInMeasure_of_tendsto_eLpNorm (p := 1) one_ne_zero <|
        tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
          (by simpa using htendg.add htend₀) (fun _ ↦ zero_le) fun N ↦ by
            have hae : ((fun x ↦ (T (S₁ N - S₀ N)) x) - fun x ↦ g x - Tf x) =ᵐ[volume]
                (fun x ↦ Tf x - ∑ k ∈ Finset.range N,
                    lam₀ k • (T (((h₀.2.1 k).memLp_two le_rfl).toLp (a₀ k))) x) -
                  (fun x ↦ g x - ∑ k ∈ Finset.range N,
                    lam k • (T (((h.2.1 k).memLp_two le_rfl).toLp (a k))) x) := by
              rw [map_sub]
              filter_upwards [Lp.coeFn_sub (T (S₁ N)) (T (S₀ N)), hpart h N, hpart h₀ N]
                with x hsub hp1 hp0
              simp only [Pi.sub_apply] at hsub ⊢; rw [hsub, hp1, hp0]; abel
            rw [eLpNorm_congr_ae hae]; exact (eLpNorm_sub_le le_rfl).trans_eq (add_comm _ _)
    exact (tendstoInMeasure_ae_unique hmeas_diff
      (tendstoInMeasure_zero_of_cz_tendsto_eLpNorm_one hT hdiff)).mono
      fun x hx ↦ sub_eq_zero.mp hx
  refine ⟨Tf, hmem₀, ?_, fun lam a hdec ↦ ?_, fun hf₂ ↦ ?_⟩
  · have hC_ne0 : ENNReal.ofReal C ≠ 0 := (ENNReal.ofReal_pos.mpr hC_pos).ne'
    conv_rhs => rw [eAtomicHardyNorm_def]
    rw [mul_comm, ← ENNReal.div_le_iff_le_mul (.inl hC_ne0) (.inl ENNReal.ofReal_ne_top)]
    refine le_sInf fun S ⟨lam, a, hdec, hS⟩ ↦ ?_
    rw [ENNReal.div_le_iff_le_mul (.inl hC_ne0) (.inl ENNReal.ofReal_ne_top), mul_comm, hS]
    obtain ⟨L, _, hnormL, htendL⟩ := cz_build_L1_sum hT hC_pos hatom hdec
    rwa [← eAtomicHardyNorm_congr_ae (hindep hdec htendL)]
  · obtain ⟨L, _, _, htendL⟩ := cz_build_L1_sum hT hC_pos hatom hdec
    exact htendL.congr fun N ↦ eLpNorm_congr_ae ((hindep hdec htendL).mono fun x hx ↦ by
      dsimp only; rw [hx])
  · have hdiff : Tendsto (fun N ↦ eLpNorm (hf₂.toLp f - S₀ N) 1 volume) atTop (𝓝 0) :=
      (hrtend h₀).congr fun N ↦ eLpNorm_congr_ae (by
        filter_upwards [Lp.coeFn_sub (hf₂.toLp f) (S₀ N), hf₂.coeFn_toLp] with x h1 h2
        simp only [Pi.sub_apply] at h1; rw [h1, h2])
    have hmeas_diff : TendstoInMeasure volume (fun N x ↦ (T (hf₂.toLp f - S₀ N)) x) atTop
        (fun x ↦ (T (hf₂.toLp f)) x - Tf x) :=
      tendstoInMeasure_of_tendsto_eLpNorm (p := 1) one_ne_zero <| htend₀.congr fun N ↦
        eLpNorm_congr_ae (by
          rw [map_sub]
          filter_upwards [Lp.coeFn_sub (T (hf₂.toLp f)) (T (S₀ N)), hpart h₀ N] with x h1 h2
          simp only [Pi.sub_apply] at h1 ⊢; rw [h1, h2]; abel)
    exact (tendstoInMeasure_ae_unique hmeas_diff
      (tendstoInMeasure_zero_of_cz_tendsto_eLpNorm_one hT hdiff)).mono fun x hx ↦
        (sub_eq_zero.mp hx).symm

/-- **Calderón–Zygmund `H^{1, 2}_at ∩ L² → H^{1, 2}_at` Bound**: every Calderón–Zygmund operator
`T` satisfying atom cancellation maps `H^{1, 2}_at ∩ L²` boundedly into `H^{1, 2}_at`. -/
theorem IsCalderonZygmundOperator.exists_eAtomicHardyNorm_le
    {T : Lp H 2 (volume : Measure E) →L[ℝ] Lp G 2 (volume : Measure E)}
    {K : E → E → H →L[ℝ] G} (hT : IsCalderonZygmundOperator T K)
    (hcancel : ∀ (a : E → H) (ha : IsBallHardyAtom (volume : Measure E) 2 a),
      ∫ x, (T ((ha.memLp_two le_rfl).toLp a)) x = 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ (f : E → H), MemAtomicHardy (volume : Measure E) 2 f →
      ∀ (hf₂ : MemLp f 2 (volume : Measure E)),
        MemAtomicHardy (volume : Measure E) 2 (T (hf₂.toLp f)) ∧
          eAtomicHardyNorm (volume : Measure E) 2 (T (hf₂.toLp f)) ≤
            ENNReal.ofReal C * eAtomicHardyNorm (volume : Measure E) 2 f := by
  obtain ⟨C, hC, hext⟩ := hT.exists_hardyExtension hcancel
  refine ⟨C, hC, fun f hf hf₂ ↦ ?_⟩
  obtain ⟨Tf, hTf_mem, hTf_norm, _, hTf_eq⟩ := hext f hf
  exact ⟨hTf_mem.congr_ae (hTf_eq hf₂),
    (eAtomicHardyNorm_congr_ae (hTf_eq hf₂)).symm.trans_le hTf_norm⟩
end CalderonZygmundHardy

section RieszAndHilbertHardy
variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [Nontrivial E] [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

omit [Nontrivial E] in
/-- Unconditional cancellation of the Riesz transform on `(1, 2)`-atoms. -/
theorem integral_rieszTransform_eq_zero_of_isBallHardyAtom (v : E)
    {a : E → F} (ha : IsBallHardyAtom (volume : Measure E) 2 a) :
    ∫ x, (TauCeti.rieszTransform F v ((ha.memLp_two le_rfl).toLp a)) x = 0 := by
  let := InnerProductSpace.rclikeToReal ℂ F
  have hT := isCalderonZygmundOperator_rieszTransform (V := E) (F := F) v
  set g : E → F := ⇑(TauCeti.rieszTransform F v ((ha.memLp_two le_rfl).toLp a))
  have hg_int : Integrable g (volume : Measure E) :=
    let ⟨⟨_, _, _, hK⟩, hrep, _⟩ := hT
    IsCalderonZygmundOperator.integrable_of_isBallHardyAtom hK hrep ha
  have hg_two : MemLp g 2 (volume : Measure E) := Lp.memLp _
  have hmul := TauCeti.fourier_rieszTransform v ((ha.memLp_two le_rfl).toLp a)
  rw [← Lp.ext hg_two.coeFn_toLp] at hmul
  have hfourier_ae : ∀ᵐ ξ : E, ‖𝓕 g ξ‖ ≤ ‖v‖ * ‖𝓕 a ξ‖ := by
    filter_upwards [hg_int.coeFn_fourier_toLp hg_two,
      ha.integrable.coeFn_fourier_toLp (ha.memLp_two le_rfl), Lp.ext_iff.mp hmul,
      Lp.coeFn_lpSMul (r := 2) (TauCeti.rieszSymbolLp v) (𝓕 ((ha.memLp_two le_rfl).toLp a)),
      TauCeti.coeFn_rieszSymbolLp v] with ξ hgξ haξ h2 hsm hsym
    have h1 : 𝓕 g ξ = TauCeti.rieszSymbol v ξ • 𝓕 a ξ := by
      rw [← hgξ, h2, hsm, Pi.smul_apply', hsym, haξ]
    rw [h1, norm_smul]
    exact mul_le_mul_of_nonneg_right (TauCeti.norm_rieszSymbol_le v ξ) (norm_nonneg _)
  have hle_zero : ‖𝓕 g 0‖ ≤ ‖v‖ * ‖𝓕 a 0‖ := by
    by_contra hlt; push Not at hlt
    have hpos : 0 < (volume : Measure E) {ξ : E | ‖v‖ * ‖𝓕 a ξ‖ < ‖𝓕 g ξ‖} :=
      (isOpen_lt (continuous_const.mul ha.integrable.continuous_fourier.norm)
        hg_int.continuous_fourier.norm).measure_pos volume ⟨0, hlt⟩
    exact hpos.ne' (by simpa only [not_le] using ae_iff.mp hfourier_ae)
  have hf0 : ∀ (u : E → F), 𝓕 u 0 = ∫ x, u x := fun u ↦ by simp [Real.fourier_eq]
  rw [hf0 g, hf0 a, ha.integral_eq_zero, norm_zero, mul_zero] at hle_zero
  exact norm_eq_zero.mp (le_antisymm hle_zero (norm_nonneg _))

/-- **Riesz Transform `H^{1, 2}_at → H^{1, 2}_at` Boundedness** unconditionally for `v : E`. -/
theorem exists_eAtomicHardyNorm_rieszTransform_le (v : E) :
    ∃ C : ℝ, 0 < C ∧ ∀ (f : E → F), MemAtomicHardy (volume : Measure E) 2 f →
      ∀ (hf₂ : MemLp f 2 (volume : Measure E)),
        MemAtomicHardy (volume : Measure E) 2 (TauCeti.rieszTransform F v (hf₂.toLp f)) ∧
          eAtomicHardyNorm (volume : Measure E) 2 (TauCeti.rieszTransform F v (hf₂.toLp f)) ≤
            ENNReal.ofReal C * eAtomicHardyNorm (volume : Measure E) 2 f := by
  let := InnerProductSpace.rclikeToReal ℂ F
  exact (isCalderonZygmundOperator_rieszTransform (V := E) (F := F) v).exists_eAtomicHardyNorm_le
    fun a ha ↦ integral_rieszTransform_eq_zero_of_isBallHardyAtom v ha

/-- **Hilbert Transform `H^{1, 2}_at(ℝ; ℂ) → H^{1, 2}_at(ℝ; ℂ)` Boundedness**. -/
theorem exists_eAtomicHardyNorm_hilbertTransform_le :
    ∃ C : ℝ, 0 < C ∧ ∀ (f : ℝ → ℂ), MemAtomicHardy (volume : Measure ℝ) 2 f →
      ∀ (hf₂ : MemLp f 2 (volume : Measure ℝ)),
        MemAtomicHardy (volume : Measure ℝ) 2 (hilbertTransform (hf₂.toLp f)) ∧
          eAtomicHardyNorm (volume : Measure ℝ) 2 (hilbertTransform (hf₂.toLp f)) ≤
            ENNReal.ofReal C * eAtomicHardyNorm (volume : Measure ℝ) 2 f := by
  simpa only [hilbertTransform_def] using
    exists_eAtomicHardyNorm_rieszTransform_le (E := ℝ) (F := ℂ) (1 : ℝ)
end RieszAndHilbertHardy

/-! ### 2. Nontangential Mollifier Maximal Boundedness
(`def:hcm-mollifier-maximal`, `thm:hcm-mollifier-maximal`) -/

section MollifierMaximal
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Rescaled mollifier convolution `(Φ_t * f)(y) = ∫ z, t ^ (-d) • Φ (t⁻¹ • (y - z)) * f z`. -/
noncomputable def mollifierConv (Φ : E → ℂ) (f : E → ℂ) (p : E × ℝ) : ℂ :=
  ∫ z, ((p.2 ^ (-(Module.finrank ℝ E : ℝ)) : ℝ) • Φ (p.2⁻¹ • (p.1 - z))) * f z

/-- Definitional unfolding of `MeasureTheory.mollifierConv`. -/
theorem mollifierConv_def (Φ : E → ℂ) (f : E → ℂ) (p : E × ℝ) :
    mollifierConv Φ f p =
      ∫ z, ((p.2 ^ (-(Module.finrank ℝ E : ℝ)) : ℝ) • Φ (p.2⁻¹ • (p.1 - z))) * f z := by rfl

/-- Nontangential mollifier maximal operator
`N_α(Φ * f)(x) = ⨆_{(y, t) ∈ Γ_α(x)} ‖(Φ_t * f)(y)‖ₑ`. -/
noncomputable def mollifierNontangentialMaximal (Φ : E → ℂ) (α : ℝ) (f : E → ℂ) (x : E) : ℝ≥0∞ :=
  nontangentialMaximalFunction α (mollifierConv Φ f) x

/-- Definitional unfolding of `MeasureTheory.mollifierNontangentialMaximal`. -/
theorem mollifierNontangentialMaximal_def (Φ : E → ℂ) (α : ℝ) (f : E → ℂ) (x : E) :
    mollifierNontangentialMaximal Φ α f x =
      nontangentialMaximalFunction α (mollifierConv Φ f) x := by rfl

/-- Explicit iterated supremum form of `MeasureTheory.mollifierNontangentialMaximal`. -/
theorem mollifierNontangentialMaximal_eq_iSup (Φ : E → ℂ) (α : ℝ) (f : E → ℂ) (x : E) :
    mollifierNontangentialMaximal Φ α f x =
      ⨆ (t : ℝ) (_ : 0 < t) (y : E) (_ : dist y x < α * t),
        ‖∫ z, ((t ^ (-(Module.finrank ℝ E : ℝ)) : ℝ) • Φ (t⁻¹ • (y - z))) * f z‖ₑ :=
  le_antisymm
    (nontangentialMaximalFunction_le fun ⟨y, t⟩ ⟨ht, hdy⟩ ↦
      le_iSup_of_le t (le_iSup_of_le ht (le_iSup_of_le y (le_iSup_of_le hdy le_rfl))))
    (iSup_le fun t ↦ iSup_le fun ht ↦ iSup_le fun y ↦ iSup_le fun hdy ↦
      le_nontangentialMaximalFunction (u := mollifierConv Φ f) (p := (y, t)) ⟨ht, hdy⟩)

/-- Borel measurability of `mollifierNontangentialMaximal Φ α f`. -/
@[fun_prop]
theorem measurable_mollifierNontangentialMaximal (Φ : E → ℂ) (α : ℝ) (f : E → ℂ) :
    Measurable (mollifierNontangentialMaximal Φ α f) :=
  measurable_nontangentialMaximalFunction α (mollifierConv Φ f)

@[simp]
theorem mollifierNontangentialMaximal_zero (Φ : E → ℂ) (α : ℝ) (x : E) :
    mollifierNontangentialMaximal Φ α 0 x = 0 := by
  rw [mollifierNontangentialMaximal_def, show mollifierConv Φ (0 : E → ℂ) = 0 by
    ext p; simp [mollifierConv], nontangentialMaximalFunction_zero]

@[simp]
theorem mollifierNontangentialMaximal_const_smul (Φ : E → ℂ) (α : ℝ) (c : ℂ) (f : E → ℂ) (x : E) :
    mollifierNontangentialMaximal Φ α (c • f) x =
      ‖c‖ₑ * mollifierNontangentialMaximal Φ α f x := by
  have hsm : mollifierConv Φ (c • f) = c • mollifierConv Φ f := by
    ext p; simp only [mollifierConv, Pi.smul_apply, smul_eq_mul, ← integral_const_mul]
    congr 1; ext z; ring
  rw [mollifierNontangentialMaximal_def, hsm, nontangentialMaximalFunction_const_smul,
    mollifierNontangentialMaximal_def]

@[simp]
theorem mollifierNontangentialMaximal_real_smul (Φ : E → ℂ) (α : ℝ) (c : ℝ) (f : E → ℂ) (x : E) :
    mollifierNontangentialMaximal Φ α (c • f) x =
      ‖c‖ₑ * mollifierNontangentialMaximal Φ α f x := by
  rw [show c • f = (c : ℂ) • f by ext z; simp [Complex.real_smul],
    mollifierNontangentialMaximal_const_smul]; simp [eNorm_eq_nnNorm]

private lemma integrable_mollifier_mul {Φ : E → ℂ} (hΦc : Continuous Φ) {B₀ : ℝ}
    (hB₀ : ∀ u, ‖Φ u‖ ≤ B₀) {f : E → ℂ} (hf : Integrable f (volume : Measure E)) (p : E × ℝ) :
    Integrable (fun z ↦ ((p.2 ^ (-(Module.finrank ℝ E : ℝ)) : ℝ) • Φ (p.2⁻¹ • (p.1 - z))) * f z)
      (volume : Measure E) := by
  have hKc : Continuous fun z : E ↦
      (p.2 ^ (-(Module.finrank ℝ E : ℝ)) : ℝ) • Φ (p.2⁻¹ • (p.1 - z)) := by fun_prop
  refine (hf.norm.const_mul (|p.2 ^ (-(Module.finrank ℝ E : ℝ))| * B₀)).mono'
    (hKc.aestronglyMeasurable.mul hf.1) (.of_forall fun z ↦ ?_)
  rw [norm_mul, norm_smul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (hB₀ _) (abs_nonneg _)) (norm_nonneg (f z))

/-- Pointwise subadditivity of `mollifierNontangentialMaximal`. -/
theorem mollifierNontangentialMaximal_add_le {Φ : E → ℂ} (hΦc : Continuous Φ) {B₀ : ℝ}
    (hB₀ : ∀ u, ‖Φ u‖ ≤ B₀) (α : ℝ) {f g : E → ℂ}
    (hf : Integrable f (volume : Measure E)) (hg : Integrable g (volume : Measure E)) (x : E) :
    mollifierNontangentialMaximal Φ α (f + g) x ≤
      mollifierNontangentialMaximal Φ α f x + mollifierNontangentialMaximal Φ α g x := by
  have hadd : mollifierConv Φ (f + g) = mollifierConv Φ f + mollifierConv Φ g := by
    ext p; simp only [mollifierConv, Pi.add_apply, mul_add]
    exact integral_add (integrable_mollifier_mul hΦc hB₀ hf p)
      (integrable_mollifier_mul hΦc hB₀ hg p)
  rw [mollifierNontangentialMaximal_def, hadd]
  exact nontangentialMaximalFunction_add_le α _ _ x

/-- Countable subadditivity of `mollifierNontangentialMaximal` along `L¹`-convergent series. -/
theorem mollifierNontangentialMaximal_tsum_le {Φ : E → ℂ} (hΦc : Continuous Φ) {B₀ : ℝ}
    (hB₀ : ∀ u, ‖Φ u‖ ≤ B₀) (α : ℝ) {f : E → ℂ} {g : ℕ → E → ℂ}
    (hf : Integrable f (volume : Measure E)) (hg : ∀ k, Integrable (g k) (volume : Measure E))
    (hL1 : Tendsto (fun N : ℕ ↦ eLpNorm (fun z ↦ f z - ∑ k ∈ Finset.range N, g k z) 1 volume)
      atTop (𝓝 0)) (x : E) :
    mollifierNontangentialMaximal Φ α f x ≤
      ∑' k : ℕ, mollifierNontangentialMaximal Φ α (g k) x := by
  have hB₀_nn : 0 ≤ B₀ := (norm_nonneg (Φ (0 : E))).trans (hB₀ 0)
  refine nontangentialMaximalFunction_le fun ⟨y, t⟩ ⟨ht, hdy⟩ ↦ ?_
  set S : ℝ≥0∞ := ∑' k : ℕ, mollifierNontangentialMaximal Φ α (g k) x
  have hlim : Tendsto (fun N : ℕ ↦
      ENNReal.ofReal (t ^ (-(Module.finrank ℝ E : ℝ)) * B₀) *
        eLpNorm (fun z ↦ f z - ∑ k ∈ Finset.range N, g k z) 1 volume + S) atTop (𝓝 S) := by
    simpa [zero_add] using (ENNReal.Tendsto.const_mul hL1 (Or.inr ENNReal.ofReal_ne_top)).add
      (tendsto_const_nhds (x := S))
  refine ge_of_tendsto hlim (.of_forall fun N ↦ ?_)
  have hSN : Integrable (fun z ↦ ∑ k ∈ Finset.range N, g k z) volume ∧
      mollifierConv Φ (fun z ↦ ∑ k ∈ Finset.range N, g k z) (y, t) =
        ∑ k ∈ Finset.range N, mollifierConv Φ (g k) (y, t) := by
    induction N with
    | zero => exact ⟨integrable_zero _ _ _, by simp [mollifierConv]⟩
    | succ N ih =>
      refine ⟨(ih.1.add (hg N)).congr (.of_forall fun z ↦ by simp [Finset.sum_range_succ]), ?_⟩
      rw [Finset.sum_range_succ, ← ih.2]
      simp only [mollifierConv, Finset.sum_range_succ, mul_add]
      exact integral_add (integrable_mollifier_mul hΦc hB₀ ih.1 (y, t))
        (integrable_mollifier_mul hΦc hB₀ (hg N) (y, t))
  have hdiff_int : Integrable (fun z ↦ f z - ∑ k ∈ Finset.range N, g k z) volume := hf.sub hSN.1
  have hlin : mollifierConv Φ f (y, t) =
      mollifierConv Φ (fun z ↦ f z - ∑ k ∈ Finset.range N, g k z) (y, t) +
        ∑ k ∈ Finset.range N, mollifierConv Φ (g k) (y, t) := by
    rw [← hSN.2]; simp only [mollifierConv]
    rw [← integral_add (integrable_mollifier_mul hΦc hB₀ hdiff_int (y, t))
      (integrable_mollifier_mul hΦc hB₀ hSN.1 (y, t))]
    congr 1; ext z; ring
  have hrem : ‖mollifierConv Φ (fun z ↦ f z - ∑ k ∈ Finset.range N, g k z) (y, t)‖ₑ ≤
      ENNReal.ofReal (t ^ (-(Module.finrank ℝ E : ℝ)) * B₀) *
        eLpNorm (fun z ↦ f z - ∑ k ∈ Finset.range N, g k z) 1 volume := by
    rw [eLpNorm_one_eq_lintegral_eNorm hdiff_int.1,
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine (eNorm_integral_le_lintegral_eNorm _).trans (lintegral_mono fun z ↦ ?_)
    dsimp only
    rw [eNorm_mul, eNorm_smul, Real.eNorm_eq_ofReal (by positivity),
      ENNReal.ofReal_mul (by positivity), mul_assoc, mul_assoc]
    exact mul_le_mul_right (mul_le_mul_left ((ofReal_norm _).symm.trans_le
      (ENNReal.ofReal_le_ofReal (hB₀ _))) _) _
  have hsum_le : ‖∑ k ∈ Finset.range N, mollifierConv Φ (g k) (y, t)‖ₑ ≤ S :=
    (eNorm_sum_le _ _).trans <| (Finset.sum_le_sum fun k _ ↦
      le_nontangentialMaximalFunction (p := (y, t)) ⟨ht, hdy⟩).trans
        (sum_le_tsum (Finset.range N))
  rw [hlin]; exact (eNorm_add_le _ _).trans (add_le_add hrem hsum_le)

omit [MeasurableSpace E] [BorelSpace E] in
private lemma contDiff_one_tsupport_ball_bounds {Φ : E → ℂ} (hΦ : ContDiff ℝ 1 Φ)
    (hsupp : tsupport Φ ⊆ ball (0 : E) 1) :
    ∃ B₀ B₁ : ℝ, 0 ≤ B₀ ∧ 0 ≤ B₁ ∧ (∀ u, ‖Φ u‖ ≤ B₀) ∧
      ∀ u v, ‖Φ u - Φ v‖ ≤ B₁ * ‖u - v‖ := by
  have hsub_cb : tsupport Φ ⊆ closedBall (0 : E) 1 := hsupp.trans ball_subset_closedBall
  obtain ⟨B₀, hB₀⟩ := (isCompact_closedBall (0 : E) 1).exists_bound_of_continuousOn
    hΦ.continuous.continuousOn
  have hB₀_all : ∀ u, ‖Φ u‖ ≤ max B₀ 0 := fun u ↦ by
    by_cases hu : u ∈ closedBall (0 : E) 1
    · exact (hB₀ u hu).trans (le_max_left _ _)
    · rw [image_eq_zero_of_notMem_tsupport (fun h ↦ hu (hsub_cb h)), norm_zero]
      exact le_max_right _ _
  obtain ⟨B₁, hB₁⟩ := (isCompact_closedBall (0 : E) 1).exists_bound_of_continuousOn
    (hΦ.continuous_fderiv (by simp)).continuousOn
  have hB₁_all : ∀ u, ‖fderiv ℝ Φ u‖ ≤ max B₁ 0 := fun u ↦ by
    by_cases hu : u ∈ closedBall (0 : E) 1
    · exact (hB₁ u hu).trans (le_max_left _ _)
    · have h0 : Φ =ᶠ[𝓝 u] fun _ ↦ (0 : ℂ) := Filter.mem_of_superset
        (isClosed_closedBall.isOpen_compl.mem_nhds hu)
        fun w hw ↦ image_eq_zero_of_notMem_tsupport (fun h ↦ hw (hsub_cb h))
      rw [h0.fderiv_eq, fderiv_const_apply, norm_zero]; exact le_max_right _ _
  exact ⟨max B₀ 0, max B₁ 0, le_max_right _ _, le_max_right _ _, hB₀_all, fun u v ↦
    convex_univ.norm_image_sub_le_of_norm_fderiv_le
      (fun z _ ↦ hΦ.differentiable (by simp) z) (fun z _ ↦ hB₁_all z) (mem_univ v) (mem_univ u)⟩

private lemma lintegral_mollifierMaximal_atom_le
    {Φ : E → ℂ} (hΦ : ContDiff ℝ 1 Φ) (hsupp : tsupport Φ ⊆ ball (0 : E) 1)
    {B₀ B₁ : ℝ} (hB₀_nn : 0 ≤ B₀) (hB₁_nn : 0 ≤ B₁) (hB₀ : ∀ u, ‖Φ u‖ ≤ B₀)
    (hB₁ : ∀ u v, ‖Φ u - Φ v‖ ≤ B₁ * ‖u - v‖) {α : ℝ} (hα : 0 < α)
    {a : E → ℂ} (ha : IsBallHardyAtom (volume : Measure E) ∞ a) :
    ∫⁻ x, mollifierNontangentialMaximal Φ α a x ≤
      ENNReal.ofReal ((B₀ * (2 : ℝ) ^ Module.finrank ℝ E +
        B₁ * (4 * (α + 1)) ^ (Module.finrank ℝ E + 1)) *
        (volume : Measure E).real (ball (0 : E) 1)) := by
  have hL1_le : eLpNorm a 1 (volume : Measure E) ≤ 1 := ha.eLpNorm_one_le le_top
  rw [isBallHardyAtom_top_iff] at ha
  obtain ⟨ha_int, c, r, hr, hB0, hBtop, ha_supp, ha_mean, ha_top⟩ := ha
  have ha_L1 : ∫ z, ‖a z‖ ≤ 1 := by
    rw [← ENNReal.ofReal_le_ofReal_iff zero_le_one, ENNReal.ofReal_one,
      ofReal_integral_norm_eq_lintegral_eNorm ha_int, ← eLpNorm_one_eq_lintegral_eNorm ha_int.1]
    exact hL1_le
  have ha_ae_top : ∀ᵐ z ∂(volume : Measure E), ‖a z‖ₑ ≤ ((volume : Measure E) (ball c r))⁻¹ := by
    rw [eLpNorm_exponent_top ha_int.1] at ha_top
    exact Filter.Eventually.mono ae_le_essSup fun _ hz ↦ hz.trans ha_top
  have hnear : ∫⁻ x in ball c (2 * r), mollifierNontangentialMaximal Φ α a x ≤
      ENNReal.ofReal (B₀ * (2 : ℝ) ^ Module.finrank ℝ E *
        (volume : Measure E).real (ball (0 : E) 1)) := by
    have hpt : ∀ x, mollifierNontangentialMaximal Φ α a x ≤
        ENNReal.ofReal B₀ * (volume : Measure E) (ball (0 : E) 1) *
          ((volume : Measure E) (ball c r))⁻¹ := fun x ↦ by
      refine nontangentialMaximalFunction_le fun ⟨y, t⟩ ⟨ht, _⟩ ↦ ?_
      have hzero_out : ∀ z ∉ ball y t, Φ (t⁻¹ • (y - z)) = 0 := fun z hz ↦
        image_eq_zero_of_notMem_tsupport fun hm ↦ hz <| by
          have hlt := mem_ball_zero_iff.mp (hsupp hm)
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr ht),
            ← dist_eq_norm, inv_mul_lt_iff₀ ht, mul_one, dist_comm] at hlt; exact mem_ball.mpr hlt
      have hle_ind : ∀ᵐ z ∂(volume : Measure E),
          ‖((t ^ (-(Module.finrank ℝ E : ℝ)) : ℝ) • Φ (t⁻¹ • (y - z))) * a z‖ₑ ≤
            (ball y t).indicator (fun _ ↦ ENNReal.ofReal (t ^ (-(Module.finrank ℝ E : ℝ)) * B₀) *
              ((volume : Measure E) (ball c r))⁻¹) z := ha_ae_top.mono fun z hz ↦ by
        by_cases hzt : z ∈ ball y t
        · rw [indicator_of_mem hzt, eNorm_mul, eNorm_smul, Real.eNorm_eq_ofReal (by positivity),
            ENNReal.ofReal_mul (by positivity), mul_assoc, mul_assoc]
          exact mul_le_mul_right (mul_le_mul ((ofReal_norm _).symm.trans_le
            (ENNReal.ofReal_le_ofReal (hB₀ _))) hz zero_le zero_le) _
        · rw [indicator_of_notMem hzt, hzero_out z hzt, smul_zero, zero_mul, eNorm_zero]
      refine ((eNorm_integral_le_lintegral_eNorm _).trans
        ((lintegral_mono_ae hle_ind).trans_eq
          (lintegral_indicator measurableSet_ball _))).trans_eq ?_
      rw [setLIntegral_const, Measure.addHaar_ball_of_pos volume y ht]
      have ht1 : t ^ (-(Module.finrank ℝ E : ℝ)) * B₀ * t ^ Module.finrank ℝ E = B₀ := by
        rw [mul_right_comm, ← Real.rpow_natCast t, ← Real.rpow_add ht, neg_add_cancel,
          Real.rpow_zero, one_mul]
      rw [mul_comm (ENNReal.ofReal (t ^ Module.finrank ℝ E)), ← mul_assoc,
        mul_right_comm _ _ (ENNReal.ofReal (t ^ Module.finrank ℝ E)),
        mul_right_comm (ENNReal.ofReal _) _ (ENNReal.ofReal (t ^ Module.finrank ℝ E)),
        ← ENNReal.ofReal_mul (by positivity), ht1]; ring
    refine ((setLIntegral_mono' measurableSet_ball fun x _ ↦ hpt x).trans_eq
      (by rw [setLIntegral_const])).trans_eq ?_
    rw [volume_ball_two_mul_hcm c r]
    calc ENNReal.ofReal B₀ * (volume : Measure E) (ball (0 : E) 1) *
            ((volume : Measure E) (ball c r))⁻¹ *
            (ENNReal.ofReal ((2 : ℝ) ^ Module.finrank ℝ E) * (volume : Measure E) (ball c r))
        = (ENNReal.ofReal B₀ * ENNReal.ofReal ((2 : ℝ) ^ Module.finrank ℝ E) *
            (volume : Measure E) (ball (0 : E) 1)) *
            (((volume : Measure E) (ball c r))⁻¹ * (volume : Measure E) (ball c r)) := by ring
      _ = ENNReal.ofReal (B₀ * (2 : ℝ) ^ Module.finrank ℝ E *
            (volume : Measure E).real (ball (0 : E) 1)) := by
          rw [ENNReal.inv_mul_cancel hB0.ne' hBtop.ne, mul_one,
            ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul hB₀_nn, measureReal_def,
            ENNReal.ofReal_toReal (measure_ball_lt_top (x := (0 : E)) (r := 1)).ne]
  have hfar : ∫⁻ x in (ball c (2 * r))ᶜ, mollifierNontangentialMaximal Φ α a x ≤
      ENNReal.ofReal (B₁ * (4 * (α + 1)) ^ (Module.finrank ℝ E + 1) *
        (volume : Measure E).real (ball (0 : E) 1)) := by
    set d := Module.finrank ℝ E
    set K_far : ℝ := B₁ * (2 * (α + 1)) ^ (d + 1) * r
    have hpt : ∀ x ∈ (ball c (2 * r))ᶜ, mollifierNontangentialMaximal Φ α a x ≤
        ENNReal.ofReal K_far * ENNReal.ofReal (dist x c ^ (-((d : ℝ) + 1))) := fun x hx ↦ by
      have hx_ge : 2 * r ≤ dist x c := not_lt.mp (mem_ball.not.mp hx)
      have hx_pos : 0 < dist x c := by linarith
      refine nontangentialMaximalFunction_le fun ⟨y, t⟩ ⟨ht, hdy⟩ ↦ ?_
      by_cases hsmall : 2 * (α + 1) * t ≤ dist x c
      · have hzero : mollifierConv Φ a (y, t) = 0 :=
          integral_eq_zero_of_ae (.of_forall fun z ↦ by
            by_cases hz : z ∈ ball c r
            · have hdz : t < dist y z := by
                have h1 := dist_triangle x y c; have h2 := dist_triangle y z c
                rw [dist_comm x y] at h1; linarith [mem_ball.mp hz]
              have hΦ0 : Φ (t⁻¹ • (y - z)) = 0 := image_eq_zero_of_notMem_tsupport fun hm ↦ by
                have hlt := mem_ball_zero_iff.mp (hsupp hm)
                rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr ht),
                  ← dist_eq_norm, inv_mul_lt_iff₀ ht, mul_one] at hlt; linarith
              simp [hΦ0]
            · simp [ha_supp z hz])
        simp [hzero]
      · push Not at hsmall
        have ht_lo : dist x c / (2 * (α + 1)) < t :=
          (div_lt_iff₀ (by positivity)).mpr (by linarith)
        have hconst_int : Integrable (fun z ↦
            ((t ^ (-(d : ℝ)) : ℝ) • Φ (t⁻¹ • (y - c))) * a z) volume := ha_int.const_mul _
        have hsub_eq : mollifierConv Φ a (y, t) = ∫ z,
            ((t ^ (-(d : ℝ)) : ℝ) • (Φ (t⁻¹ • (y - z)) - Φ (t⁻¹ • (y - c)))) * a z := by
          have h0 : ∫ z, ((t ^ (-(d : ℝ)) : ℝ) • Φ (t⁻¹ • (y - c))) * a z = 0 := by
            rw [integral_const_mul, ha_mean, mul_zero]
          have hsub := integral_sub
            (integrable_mollifier_mul hΦ.continuous hB₀ ha_int (y, t)) hconst_int
          rw [h0, sub_zero] at hsub; rw [mollifierConv, ← hsub]
          congr 1; ext z; dsimp only [d]; simp only [smul_sub, sub_mul]
        have hint_diff : Integrable (fun z ↦
            ((t ^ (-(d : ℝ)) : ℝ) • (Φ (t⁻¹ • (y - z)) - Φ (t⁻¹ • (y - c)))) * a z) volume :=
          ((integrable_mollifier_mul hΦ.continuous hB₀ ha_int (y, t)).sub hconst_int).congr
            (.of_forall fun z ↦ by dsimp only [d]; simp only [Pi.sub_apply, smul_sub, sub_mul])
        have h1 : ‖mollifierConv Φ a (y, t)‖ ≤ t ^ (-(d : ℝ)) * (B₁ * t⁻¹ * r) := by
          rw [hsub_eq]
          refine ((norm_integral_le_integral_norm _).trans
            (integral_mono hint_diff.norm (ha_int.norm.const_mul _) fun z ↦ ?_)).trans
            (by rw [integral_const_mul]; exact mul_le_of_le_one_right (by positivity) ha_L1)
          by_cases hz : z ∈ ball c r
          · rw [norm_mul, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
            refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (by positivity))
              (norm_nonneg _)
            have hd : ‖t⁻¹ • (y - z) - t⁻¹ • (y - c)‖ ≤ t⁻¹ * r := by
              rw [← smul_sub, show (y - z) - (y - c) = c - z by abel, norm_smul,
                Real.norm_eq_abs, abs_of_pos (inv_pos.mpr ht), ← dist_eq_norm, dist_comm]
              exact mul_le_mul_of_nonneg_left (mem_ball.mp hz).le (by positivity)
            exact (hB₁ _ _).trans (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hd hB₁_nn)
          · simp [ha_supp z hz]
        have hpow_le : t ^ (-(d : ℝ)) * t⁻¹ ≤
            (2 * (α + 1)) ^ (d + 1) * dist x c ^ (-((d : ℝ) + 1)) := by
          rw [← Real.rpow_neg_one t, ← Real.rpow_add ht,
            show -(d : ℝ) + -1 = -((d : ℝ) + 1) by ring]
          refine (Real.rpow_le_rpow_of_nonpos (by positivity) ht_lo.le (by linarith)).trans_eq ?_
          rw [Real.div_rpow hx_pos.le (by positivity), div_eq_mul_inv,
            ← Real.rpow_neg (by positivity), neg_neg, mul_comm,
            show ((d : ℝ) + 1) = ((d + 1 : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast]
        rw [← ENNReal.ofReal_mul (by positivity)]
        exact (ofReal_norm _).symm.trans_le (ENNReal.ofReal_le_ofReal
          (by dsimp only [K_far]
              nlinarith [mul_le_mul_of_nonneg_left hpow_le (by positivity : 0 ≤ B₁ * r)]))
    have hsub : (ball c (2 * r))ᶜ ⊆ {x | r < dist x c} := fun x hx ↦ by
      change r < dist x c; linarith [not_lt.mp (mem_ball.not.mp hx), hr]
    have htail := TauCeti.setLIntegral_ofReal_dist_rpow_neg_le (μ := (volume : Measure E))
      (y := c) (A := (volume : Measure E) (ball (0 : E) 1)) (n := (d : ℝ))
      (s := (d : ℝ) + 1) (R := r) (fun ρ hρ ↦ by
        rw [Measure.addHaar_ball_of_pos volume c (hr.trans hρ), mul_comm, Real.rpow_natCast])
      (by linarith) hr
    calc ∫⁻ x in (ball c (2 * r))ᶜ, mollifierNontangentialMaximal Φ α a x
        ≤ ∫⁻ x in {x | r < dist x c},
            ENNReal.ofReal K_far * ENNReal.ofReal (dist x c ^ (-((d : ℝ) + 1))) :=
          (setLIntegral_mono' measurableSet_ball.compl hpt).trans (lintegral_mono_set hsub)
      _ = ENNReal.ofReal K_far *
            ∫⁻ x in {x | r < dist x c}, ENNReal.ofReal (dist x c ^ (-((d : ℝ) + 1))) :=
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ ≤ ENNReal.ofReal K_far * ((volume : Measure E) (ball (0 : E) 1) * ENNReal.ofReal
            ((2 : ℝ) ^ (d : ℝ) / (1 - (2 : ℝ) ^ ((d : ℝ) - ((d : ℝ) + 1))) *
              r ^ ((d : ℝ) - ((d : ℝ) + 1)))) :=
          mul_le_mul_right htail _
      _ = ENNReal.ofReal (B₁ * (4 * (α + 1)) ^ (d + 1) *
            (volume : Measure E).real (ball (0 : E) 1)) := by
          rw [← ENNReal.ofReal_toReal (measure_ball_lt_top (μ := (volume : Measure E))
                (x := 0) (r := 1)).ne, mul_left_comm (ENNReal.ofReal _),
            ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
            measureReal_def]
          congr 1; dsimp only [K_far]
          have hsub1 : (d : ℝ) - ((d : ℝ) + 1) = -1 := by ring
          rw [hsub1, Real.rpow_neg_one, Real.rpow_neg_one, Real.rpow_natCast]
          have hpow4 : (4 * (α + 1)) ^ (d + 1) = (2 * (α + 1)) ^ (d + 1) * (2 : ℝ) ^ (d + 1) := by
            rw [← mul_pow]; ring_nf
          rw [hpow4, pow_succ]; field_simp [hr.ne']; ring
  rw [← lintegral_add_compl _ measurableSet_ball]
  refine (add_le_add hnear hfar).trans_eq ?_
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; congr 1; ring

/-- **`H^{1, ∞}_at → L¹` Boundedness of the Nontangential Mollifier Maximal Operator (lintegral
form)** for `C¹` mollifiers `Φ : E → ℂ` with `tsupport Φ ⊆ ball 0 1` and aperture `α > 0`. -/
theorem exists_lintegral_mollifierNontangentialMaximal_le
    {Φ : E → ℂ} (hΦ : ContDiff ℝ 1 Φ) (hsupp : tsupport Φ ⊆ ball (0 : E) 1)
    {α : ℝ} (hα : 0 < α) :
    ∃ C : ℝ, 0 < C ∧ ∀ (f : E → ℂ), MemAtomicHardy (volume : Measure E) ∞ f →
      ∫⁻ x, mollifierNontangentialMaximal Φ α f x ≤
        ENNReal.ofReal C * eAtomicHardyNorm (volume : Measure E) ∞ f := by
  obtain ⟨B₀, B₁, hB₀_nn, hB₁_nn, hB₀, hB₁⟩ := contDiff_one_tsupport_ball_bounds hΦ hsupp
  set C : ℝ := (B₀ * (2 : ℝ) ^ Module.finrank ℝ E +
    B₁ * (4 * (α + 1)) ^ (Module.finrank ℝ E + 1)) *
    (volume : Measure E).real (ball (0 : E) 1) + 1
  have hC_pos : 0 < C := by positivity
  refine ⟨C, hC_pos, fun f hf ↦ ?_⟩
  have hC_ne0 : ENNReal.ofReal C ≠ 0 := (ENNReal.ofReal_pos.mpr hC_pos).ne'
  rw [eAtomicHardyNorm_def, mul_comm,
    ← ENNReal.div_le_iff_le_mul (.inl hC_ne0) (.inl ENNReal.ofReal_ne_top)]
  refine le_sInf fun S ⟨lam, a, hdec, hS⟩ ↦ ?_
  rw [ENNReal.div_le_iff_le_mul (.inl hC_ne0) (.inl ENNReal.ofReal_ne_top), mul_comm, hS]
  have htsum_pt : ∀ x, mollifierNontangentialMaximal Φ α f x ≤
      ∑' k, ‖lam k‖ₑ * mollifierNontangentialMaximal Φ α (a k) x := fun x ↦ by
    have hL1 := (hdec.tendsto_eLpNorm_one_sub_sum le_top).comp tendsto_range_atTop
    exact (mollifierNontangentialMaximal_tsum_le hΦ.continuous hB₀ α (hf.integrable le_top)
      (fun k ↦ (hdec.2.1 k).integrable.smul (lam k)) hL1 x).trans_eq
      (tsum_congr fun k ↦ mollifierNontangentialMaximal_real_smul Φ α (lam k) (a k) x)
  calc ∫⁻ x, mollifierNontangentialMaximal Φ α f x
      ≤ ∑' k, ‖lam k‖ₑ * ∫⁻ x, mollifierNontangentialMaximal Φ α (a k) x := by
        refine (lintegral_mono htsum_pt).trans_eq ?_
        rw [lintegral_tsum fun k ↦
          ((measurable_mollifierNontangentialMaximal Φ α (a k)).const_mul _).aemeasurable]
        exact tsum_congr fun k ↦
          lintegral_const_mul _ (measurable_mollifierNontangentialMaximal _ _ _)
    _ ≤ ENNReal.ofReal C * ∑' k, ‖lam k‖ₑ := by
        rw [mul_comm, ← ENNReal.tsum_mul_right]
        exact _root_.tsum_le_tsum fun k ↦ mul_le_mul_right
          ((lintegral_mollifierMaximal_atom_le hΦ hsupp hB₀_nn hB₁_nn hB₀ hB₁ hα
              (hdec.2.1 k)).trans
            (ENNReal.ofReal_le_ofReal (by dsimp [C]; linarith))) _

/-- **`H^{1, ∞}_at → L¹` Boundedness of the Nontangential Mollifier Maximal Operator (`eLpNorm`
form)** for `C¹` mollifiers `Φ : E → ℂ` with `tsupport Φ ⊆ ball 0 1` and aperture `α > 0`. -/
theorem exists_eLpNorm_one_mollifierNontangentialMaximal_le
    {Φ : E → ℂ} (hΦ : ContDiff ℝ 1 Φ) (hsupp : tsupport Φ ⊆ ball (0 : E) 1)
    {α : ℝ} (hα : 0 < α) :
    ∃ C : ℝ, 0 < C ∧ ∀ (f : E → ℂ), MemAtomicHardy (volume : Measure E) ∞ f →
      eLpNorm (mollifierNontangentialMaximal Φ α f) 1 (volume : Measure E) ≤
        ENNReal.ofReal C * eAtomicHardyNorm (volume : Measure E) ∞ f := by
  obtain ⟨C, hC, hbd⟩ := exists_lintegral_mollifierNontangentialMaximal_le hΦ hsupp hα
  refine ⟨C, hC, fun f hf ↦ ?_⟩
  rw [eLpNorm_one_eq_lintegral_eNorm
    (measurable_mollifierNontangentialMaximal Φ α f).aestronglyMeasurable]
  simpa only [eNorm_eq_self] using hbd f hf
end MollifierMaximal

/-! ### 3. Concrete Non-Degenerate Witnesses on `(ℝ, volume)` (`prop:hcm-witnesses`) -/

section ConcreteWitnesses

/-- Complexified canonical Haar atom `x ↦ (realHaarAtom x : ℂ)` on `ℝ`. -/
noncomputable def realHaarAtomComplex (x : ℝ) : ℂ := (realHaarAtom x : ℂ)

/-- Definitional unfolding of `MeasureTheory.realHaarAtomComplex`. -/
theorem realHaarAtomComplex_def (x : ℝ) : realHaarAtomComplex x = (realHaarAtom x : ℂ) := by rfl

/-- `realHaarAtomComplex` is a `(1, ∞)`-atom on `(ℝ, volume)`. -/
theorem isBallHardyAtom_top_realHaarAtomComplex :
    IsBallHardyAtom (volume : Measure ℝ) ∞ realHaarAtomComplex := by
  have h := isBallHardyAtom_top_realHaarAtom
  rw [isBallHardyAtom_top_iff] at h ⊢
  obtain ⟨hint, c, r, hr, hB0, hBtop, hsupp, hmean, hnorm⟩ := h
  have hc_int : Integrable realHaarAtomComplex volume := Complex.ofRealCLM.integrable_comp hint
  refine ⟨hc_int, c, r, hr, hB0, hBtop, fun x hx ↦ by simp [realHaarAtomComplex, hsupp x hx],
    by rw [show realHaarAtomComplex = fun x ↦ Complex.ofRealCLM (realHaarAtom x) from rfl,
      Complex.ofRealCLM.integral_comp_comm hint, hmean, map_zero], ?_⟩
  rwa [eLpNorm_congr_norm_ae hc_int.1 hint.1 (.of_forall fun x ↦ by simp [realHaarAtomComplex])]

/-- `realHaarAtomComplex` is a `(1, 2)`-atom on `(ℝ, volume)`. -/
theorem isBallHardyAtom_two_realHaarAtomComplex :
    IsBallHardyAtom (volume : Measure ℝ) 2 realHaarAtomComplex :=
  isBallHardyAtom_top_realHaarAtomComplex.mono_exponent (by norm_num) le_top

/-- The Hilbert transform maps `realHaarAtomComplex` into `MemAtomicHardy volume 2`. -/
theorem memAtomicHardy_hilbertTransform_realHaarAtomComplex :
    MemAtomicHardy (volume : Measure ℝ) 2
      (hilbertTransform
        ((isBallHardyAtom_two_realHaarAtomComplex.memLp_two le_rfl).toLp
          realHaarAtomComplex)) := by
  obtain ⟨_, _, hbd⟩ := exists_eAtomicHardyNorm_hilbertTransform_le
  exact (hbd realHaarAtomComplex isBallHardyAtom_two_realHaarAtomComplex.memAtomicHardy
    (isBallHardyAtom_two_realHaarAtomComplex.memLp_two le_rfl)).1

/-- Strict positivity of the `H^{1, 2}_at` norm of `hilbertTransform realHaarAtomComplex`. -/
theorem eAtomicHardyNorm_hilbertTransform_realHaarAtomComplex_pos :
    0 < eAtomicHardyNorm (volume : Measure ℝ) 2
      (hilbertTransform
        ((isBallHardyAtom_two_realHaarAtomComplex.memLp_two le_rfl).toLp
          realHaarAtomComplex)) := by
  set aLp := (isBallHardyAtom_two_realHaarAtomComplex.memLp_two le_rfl).toLp realHaarAtomComplex
  refine pos_iff_ne_zero.mpr fun h0 ↦ ?_
  have hL1 : eLpNorm (hilbertTransform aLp) 1 (volume : Measure ℝ) = 0 :=
    le_antisymm ((eLpNorm_one_le_eAtomicHardyNorm (by norm_num) _).trans_eq h0) zero_le
  have hHa0 : hilbertTransform aLp = 0 :=
    Lp.ext (((eLpNorm_eq_zero_iff (p := 1) one_ne_zero).mp hL1).trans
      (Lp.coeFn_zero ℂ 2 volume).symm)
  have haLp0 : aLp = 0 :=
    norm_eq_zero.mp (by rw [← norm_hilbertTransform_apply aLp, hHa0, norm_zero])
  have ha_ae0 : realHaarAtom =ᵐ[volume] 0 :=
    ((isBallHardyAtom_two_realHaarAtomComplex.memLp_two le_rfl).coeFn_toLp.symm.trans
      ((Lp.ext_iff.mp haLp0).trans (Lp.coeFn_zero ℂ 2 volume))).mono
      fun _ hx ↦ Complex.ofReal_eq_zero.mp hx
  exact (eAtomicHardyNorm_realHaarAtom_pos (q := 2) (by norm_num)).ne'
    (by rw [eAtomicHardyNorm_congr_ae ha_ae0, eAtomicHardyNorm_zero])

/-- Non-vacuity witness for the nontangential mollifier maximal theorem on `(ℝ, volume)` evaluated
at the complexified Haar atom `realHaarAtomComplex`. -/
theorem exists_mollifierNontangentialMaximal_real :
    ∃ Φ : ℝ → ℂ, ContDiff ℝ 1 Φ ∧ tsupport Φ ⊆ ball (0 : ℝ) 1 ∧
      0 < eLpNorm (mollifierNontangentialMaximal Φ 1 realHaarAtomComplex) 1
        (volume : Measure ℝ) ∧
      eLpNorm (mollifierNontangentialMaximal Φ 1 realHaarAtomComplex) 1
        (volume : Measure ℝ) < ∞ := by
  let b : ContDiffBump (0 : ℝ) := ⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩
  let Φ : ℝ → ℂ := fun x ↦ (b x : ℂ)
  have hΦ : ContDiff ℝ 1 Φ := Complex.ofRealCLM.contDiff.comp b.contDiff
  have hsupp : tsupport Φ ⊆ ball (0 : ℝ) 1 :=
    (closure_mono fun x hx ↦ by
      simpa only [Φ, Function.mem_support, ne_eq, Complex.ofReal_eq_zero] using hx).trans
      (b.tsupport_eq.subset.trans (closedBall_subset_ball (by norm_num)))
  have hf_mem := isBallHardyAtom_top_realHaarAtomComplex.memAtomicHardy
  obtain ⟨_, _, hbd⟩ := exists_eLpNorm_one_mollifierNontangentialMaximal_le hΦ hsupp one_pos
  have hlt_top := (hbd realHaarAtomComplex hf_mem).trans_lt
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      (eAtomicHardyNorm_lt_top_iff_memAtomicHardy.2 hf_mem))
  have hval : ENNReal.ofReal (1 / 4) ≤
      ‖mollifierConv Φ realHaarAtomComplex (-(1 / 2 : ℝ), (1 / 2 : ℝ))‖ₑ := by
    have heq : (fun z : ℝ ↦ (((1 / 2 : ℝ) ^ (-(Module.finrank ℝ ℝ : ℝ)) : ℝ) •
        Φ ((1 / 2 : ℝ)⁻¹ • (-(1 / 2 : ℝ) - z))) * realHaarAtomComplex z) =
        fun z : ℝ ↦ ((b (-1 - 2 * z) : ℝ) : ℂ) := by
      ext z
      have hscale : (1 / 2 : ℝ) ^ (-(Module.finrank ℝ ℝ : ℝ)) = 2 := by
        rw [Module.finrank_self, Nat.cast_one, Real.rpow_neg_one]; norm_num
      rw [show (1 / 2 : ℝ)⁻¹ • (-(1 / 2 : ℝ) - z) = -1 - 2 * z by simp; ring,
        hscale, Complex.real_smul]
      by_cases hz : -1 - 2 * z ∈ closedBall (0 : ℝ) (1 / 2)
      · have hzI : z ∈ Ioo (-1 : ℝ) 0 := by
          rw [mem_closedBall_zero_iff, Real.norm_eq_abs, abs_le] at hz; constructor <;> linarith
        simp only [Φ, realHaarAtomComplex, realHaarAtom_of_mem_Ioo_neg_one_zero hzI]
        push_cast; ring
      · simp [Φ, image_eq_zero_of_notMem_tsupport (by rwa [b.tsupport_eq])]
    have hcomp_int : Integrable (fun z : ℝ ↦ b (-1 - 2 * z)) (volume : Measure ℝ) :=
      (b.continuous.comp (by fun_prop)).integrable_of_hasCompactSupport <|
        HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := -1) (b := 0))
          fun z hz ↦ by
            have hmem : -1 - 2 * z ∈ closedBall (0 : ℝ) (1 / 2) :=
              b.tsupport_eq ▸ subset_tsupport _ hz
            rw [mem_closedBall_zero_iff, Real.norm_eq_abs, abs_le] at hmem
            constructor <;> linarith
    have hlow : (1 / 4 : ℝ) ≤ ∫ z : ℝ, b (-1 - 2 * z) := by
      calc (1 / 4 : ℝ) = ∫ _ in Icc (-(5 / 8 : ℝ)) (-(3 / 8 : ℝ)), (1 : ℝ) := by
            rw [setIntegral_const, Real.volume_real_Icc]; norm_num
        _ ≤ ∫ z in Icc (-(5 / 8 : ℝ)) (-(3 / 8 : ℝ)), b (-1 - 2 * z) :=
            setIntegral_mono_on (integrableOn_const (by simp)) hcomp_int.integrableOn
              measurableSet_Icc fun z hz ↦ (b.one_of_mem_closedBall <| by
                rw [mem_closedBall_zero_iff, Real.norm_eq_abs, abs_le]
                change -(1 / 4 : ℝ) ≤ -1 - 2 * z ∧ -1 - 2 * z ≤ 1 / 4
                constructor <;> linarith [hz.1, hz.2]).ge
        _ ≤ ∫ z : ℝ, b (-1 - 2 * z) :=
            setIntegral_le_integral hcomp_int (.of_forall fun _ ↦ b.nonneg)
    rw [mollifierConv, heq,
      show (fun z : ℝ ↦ ((b (-1 - 2 * z) : ℝ) : ℂ)) =
        fun z ↦ Complex.ofRealCLM (b (-1 - 2 * z)) from rfl,
      Complex.ofRealCLM.integral_comp_comm hcomp_int, Complex.ofRealCLM_apply, ← ofReal_norm,
      Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
    exact ENNReal.ofReal_le_ofReal hlow
  have hpos : 0 < eLpNorm (mollifierNontangentialMaximal Φ 1 realHaarAtomComplex) 1 volume := by
    rw [eLpNorm_one_eq_lintegral_eNorm
      (measurable_mollifierNontangentialMaximal Φ 1 realHaarAtomComplex).aestronglyMeasurable]
    simp only [eNorm_eq_self]
    have hlow : (0 : ℝ≥0∞) < ENNReal.ofReal (1 / 4) * (volume : Measure ℝ) (Ioo (-1 : ℝ) 0) :=
      ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (by norm_num)).ne' (by rw [Real.volume_Ioo]; simp)
    refine hlow.trans_le ((by rw [setLIntegral_const] :
      ENNReal.ofReal (1 / 4) * (volume : Measure ℝ) (Ioo (-1 : ℝ) 0) =
        ∫⁻ _ in Ioo (-1 : ℝ) 0, ENNReal.ofReal (1 / 4)).trans_le ?_)
    refine (setLIntegral_mono' measurableSet_Ioo fun x hx ↦ hval.trans ?_).trans
      (setLIntegral_le_lintegral _ _)
    refine le_nontangentialMaximalFunction (p := (-(1 / 2 : ℝ), (1 / 2 : ℝ))) ⟨by norm_num, ?_⟩
    rw [Real.dist_eq, one_mul, abs_lt]; constructor <;> linarith [hx.1, hx.2]
  exact ⟨Φ, hΦ, hsupp, hpos, hlt_top⟩

end ConcreteWitnesses

end MeasureTheory
