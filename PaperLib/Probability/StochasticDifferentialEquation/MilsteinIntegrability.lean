module

public import PaperLib.Probability.StochasticCalculus.ItoFormula.ItoProcess.Basic
public import PaperLib.Probability.StochasticCalculus.ItoProcess
public import PaperLib.Probability.StochasticDifferentialEquation.Milstein

import PaperLib.Probability.StochasticCalculus.ItoFormula.ItoProcess
import PaperLib.Probability.StochasticCalculus.LocalIntegral.Localization
import PaperLib.Probability.StochasticCalculus.LocalIntegral.Stopping
import PaperLib.Probability.StochasticCalculus.MultidimItoFormula.Approx
import PaperLib.Probability.StochasticCalculus.MultidimItoFormula.FourthMoment
import PaperLib.Probability.StochasticDifferentialEquation.EulerMaruyama
import PaperLib.Probability.StochasticDifferentialEquation.MilsteinRepresentation
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Moment Integrability and Canonical Realization for the Milstein Scheme

Establishes moment bounds for bounded-integrand Itô increments, fourth-moment integrability of
one-dimensional Milstein scheme discretization errors (`PaperLib.ProbabilityTheory.milsteinGrid`),
integrability of the running maximum $L^2$ and $L^4$ errors, and canonical Itô-process realization
of autonomous $C_b^2(\mathbb{R})$ Brownian Itô SDE solutions under standard Lean axioms.

## Main declarations

* `ProbabilityTheory.itoIntegral_sub_moments_of_bdd`
* `ProbabilityTheory.memLp_four_milsteinGrid_sub`
* `ProbabilityTheory.integrable_partialSups_milsteinGrid_sub_sq`
* `ProbabilityTheory.integrable_partialSups_milsteinGrid_sub_pow_four`
* `ProbabilityTheory.isItoProcess_canonical_autonomous`
-/

public section

open Filter MeasureTheory PaperLib.ProbabilityTheory ProbabilityTheory Set TauCeti TauCeti.Finance
  TauCeti.Probability
open scoped ENNReal NNReal Topology

namespace ProbabilityTheory

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
  {W Y : ℝ≥0 → Ω → ℝ} {Y₀ : Ω → ℝ}

private lemma integrable_partialSups_of_nonneg {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {f : ℕ → Ω → ℝ} (hnn : ∀ n ω, 0 ≤ f n ω) (m : ℕ) (hint : ∀ n ≤ m, Integrable (f n) P) :
    Integrable (fun ω ↦ partialSups (fun n ↦ f n ω) m) P := by
  have hm : AEStronglyMeasurable (fun ω ↦ partialSups (fun n ↦ f n ω) m) P := by
    induction m with
    | zero =>
      simpa [show (fun ω ↦ partialSups (fun n ↦ f n ω) 0) = f 0 from
        funext fun _ ↦ partialSups_zero _] using (hint 0 le_rfl).aestronglyMeasurable
    | succ k ih =>
      simp_rw [show ∀ ω, partialSups (fun n ↦ f n ω) (k + 1) =
        partialSups (fun n ↦ f n ω) k ⊔ f (k + 1) ω from fun _ ↦ partialSups_succ _ k]
      exact (ih fun n hn ↦ hint n (hn.trans (Nat.le_succ k))).sup
        (hint (k + 1) le_rfl).aestronglyMeasurable
  refine (integrable_finsetSum (Finset.range (m + 1)) fun n hn ↦
    hint n (Nat.lt_succ_iff.mp (Finset.mem_range.mp hn))).mono' hm (.of_forall fun ω ↦ ?_)
  have hps_nn : 0 ≤ partialSups (fun n ↦ f n ω) m :=
    (hnn 0 ω).trans (le_partialSups_of_le (fun n ↦ f n ω) (Nat.zero_le m))
  rw [Real.norm_of_nonneg hps_nn, partialSups_eq_sup'_range]
  exact Finset.sup'_le _ _ fun n hn ↦ Finset.single_le_sum (fun j _ ↦ hnn j ω) hn

private lemma integrable_pow_four_of_memLp {f : Ω → ℝ} (hf : MemLp f 4 P) :
    Integrable (fun ω ↦ (f ω) ^ 4) P :=
  (hf.integrable_norm_pow (by norm_num : (4 : ℕ) ≠ 0)).congr
    (.of_forall fun _ ↦ by dsimp only; rw [Real.norm_eq_abs, Even.pow_abs (by decide)])

private lemma brownianIntegrable_of_bdd {H : ℝ≥0 → Ω → ℝ} [IsProbabilityMeasure P]
    (hp : IsStronglyPredictable ℱ H) {C : ℝ} (hC : ∀ s ω, |H s ω| ≤ C) :
    BrownianIntegrable ℱ P H :=
  ⟨hp, fun _ ↦ MemLp.of_bound (hp.mono ℱ.predictable_le_prod).aestronglyMeasurable C
    (.of_forall fun q ↦ by simpa [Real.norm_eq_abs, Function.uncurry] using hC q.1 q.2)⟩

/-- Second and fourth moment estimates and `L^4(P)` membership for an Itô integral increment
over `(a, b]` whose integrand is bounded by `C ≥ 0` on `(a, b]`. -/
theorem itoIntegral_sub_moments_of_bdd [IsProbabilityMeasure P]
    (hW : IsFilteredPreBrownianReal ℱ W P) (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    {H : ℝ≥0 → Ω → ℝ} (hH : BrownianIntegrable ℱ P H) {a b : ℝ≥0} (hab : a ≤ b)
    {C : ℝ} (_hC : 0 ≤ C) (hbdd : ∀ r ω, r ∈ Ioc a b → |H r ω| ≤ C) :
    MemLp (fun ω ↦ hW.itoIntegral H b ω - hW.itoIntegral H a ω) 4 P ∧
      (∫ ω, (hW.itoIntegral H b ω - hW.itoIntegral H a ω) ^ 2 ∂P ≤ C ^ 2 * ((b : ℝ) - a)) ∧
      (∫ ω, (hW.itoIntegral H b ω - hW.itoIntegral H a ω) ^ 4 ∂P ≤
        36 * C ^ 4 * ((b : ℝ) - a) ^ 2) := by
  let H_ab : ℝ≥0 → Ω → ℝ := fun u ω ↦ (Ioc a b).indicator (fun _ ↦ (1 : ℝ) * H u ω) u
  have hHab_bi : BrownianIntegrable ℱ P H_ab :=
    brownianIntegrable_indicator_Ioc_mul b stronglyMeasurable_const zero_le_one
      (fun _ ↦ by simp) hH
  have hHab_ae := hW.itoIntegral_indicator_Ioc_mul_ae_eq hc hab le_rfl
    (a := fun _ ↦ (1 : ℝ)) stronglyMeasurable_const zero_le_one (fun _ ↦ by simp) hH
  have h0_ae := hW.itoIntegral_zero_ae_eq hc hHab_bi
  have hHab_sq_le (r : ℝ≥0) (ω : Ω) :
      (H_ab r ω) ^ 2 ≤ (Ioc a b).indicator (fun _ ↦ C ^ 2) r := by
    dsimp [H_ab]; by_cases hr : r ∈ Ioc a b
    · rw [indicator_of_mem hr, indicator_of_mem hr, one_mul, ← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (hbdd r ω hr) 2
    · simp [indicator_of_notMem hr]
  have hHab_sq_all (r : ℝ≥0) (ω : Ω) : (H_ab r ω) ^ 2 ≤ C ^ 2 := by
    refine (hHab_sq_le r ω).trans ?_
    by_cases hr : r ∈ Ioc a b <;> simp [hr, sq_nonneg C]
  have hQ_le (ω : Ω) : itoQuadVar H_ab b ω ≤ C ^ 2 * ((b : ℝ) - a) := by
    rw [itoQuadVar_apply]
    have hint_lhs : IntegrableOn (fun s ↦ (H_ab s ω) ^ 2) (Ioc 0 b) nnvolume :=
      (integrableOn_const (C := C ^ 2)
        (by rw [nnvolume_Ioc]; exact ENNReal.coe_ne_top)).mono'
        ((((hHab_bi.isStronglyPredictable.mono ℱ.predictable_le_prod).measurable.comp
          (measurable_id.prodMk measurable_const)).pow_const 2).aestronglyMeasurable)
        (.of_forall fun s ↦ by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hHab_sq_all s ω)
    have hint_rhs : IntegrableOn ((Ioc a b).indicator fun _ ↦ C ^ 2) (Ioc 0 b) nnvolume :=
      (integrableOn_const (C := C ^ 2)
        (by rw [nnvolume_Ioc]; exact ENNReal.coe_ne_top)).indicator measurableSet_Ioc
    refine (setIntegral_mono_on hint_lhs hint_rhs measurableSet_Ioc
      fun s _ ↦ hHab_sq_le s ω).trans_eq ?_
    rw [setIntegral_indicator measurableSet_Ioc,
      Set.inter_eq_right.mpr (Ioc_subset_Ioc zero_le le_rfl), setIntegral_const,
      smul_eq_mul, Measure.real, nnvolume_Ioc, ENNReal.coe_toReal, NNReal.coe_sub hab, mul_comm]
  have hQ2_int : Integrable (fun ω ↦ (itoQuadVar H_ab b ω - itoQuadVar H_ab 0 ω) ^ 2) P := by
    have hQ_pqv := hW.isPredictableQuadVar_itoIntegral hc hHab_bi
    refine (MemLp.of_bound
      ((((hQ_pqv.integrable b).sub (hQ_pqv.integrable 0)).aestronglyMeasurable).pow 2)
      ((C ^ 2 * ((b : ℝ) - a)) ^ 2) (.of_forall fun ω ↦ ?_)).integrable le_rfl
    dsimp only [Pi.pow_apply, Pi.sub_apply]
    rw [itoQuadVar_zero_time, sub_zero, Real.norm_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (itoQuadVar_nonneg _ b ω) (hQ_le ω) 2
  have hae_sub : (fun ω ↦ hW.itoIntegral H_ab b ω - hW.itoIntegral H_ab 0 ω) =ᵐ[P]
      fun ω ↦ hW.itoIntegral H b ω - hW.itoIntegral H a ω := by
    filter_upwards [hHab_ae, h0_ae] with ω h1 h0
    dsimp [H_ab] at h1 ⊢; rw [h1, h0, Pi.zero_apply, sub_zero, one_mul]
  have hlp4 := (hW.memLp_four_itoIntegral_sub hc hHab_bi (zero_le : 0 ≤ b) hQ2_int).ae_eq hae_sub
  refine ⟨hlp4, ?_, ?_⟩
  · have heq2 : ∫ ω, (hW.itoIntegral H b ω - hW.itoIntegral H a ω) ^ 2 ∂P =
        ∫ ω, (hW.itoIntegral H_ab b ω) ^ 2 ∂P :=
      integral_congr_ae (hHab_ae.mono fun ω h1 ↦ by dsimp [H_ab] at h1 ⊢; rw [h1, one_mul])
    rw [heq2, hW.integral_sq_itoIntegral hc hHab_bi b]
    have hint_prod : Integrable (fun q : ℝ≥0 × Ω ↦ (H_ab q.1 q.2) ^ 2)
        ((timeMeasure b).prod P) := by
      simpa only [NNReal.comap_volume_restrict_Ioc, ← timeMeasure_def, Function.uncurry_def]
        using (hHab_bi.memLp b).integrable_sq
    have hint_dom : Integrable (fun q : ℝ≥0 × Ω ↦ (Ioc a b).indicator (fun _ ↦ C ^ 2) q.1)
        ((timeMeasure b).prod P) :=
      ((integrable_const (μ := timeMeasure b) (C ^ 2)).indicator measurableSet_Ioc).comp_fst P
    refine (integral_mono hint_prod hint_dom fun q ↦ hHab_sq_le q.1 q.2).trans_eq ?_
    have hprod := integral_prod_mul (μ := timeMeasure b) (ν := P)
      (f := (Ioc a b).indicator fun _ ↦ C ^ 2) (g := fun _ ↦ (1 : ℝ))
    simp only [mul_one] at hprod
    rw [hprod, integral_const, probReal_univ, smul_eq_mul, mul_one,
      timeMeasure_def, ← nnvolume_def, setIntegral_indicator measurableSet_Ioc,
      Set.inter_eq_right.mpr (Ioc_subset_Ioc zero_le le_rfl), setIntegral_const,
      smul_eq_mul, Measure.real, nnvolume_Ioc, ENNReal.coe_toReal, NNReal.coe_sub hab, mul_comm,
      one_mul, mul_comm]
  · have heq4 : ∫ ω, (hW.itoIntegral H b ω - hW.itoIntegral H a ω) ^ 4 ∂P =
        ∫ ω, (hW.itoIntegral H_ab b ω - hW.itoIntegral H_ab 0 ω) ^ 4 ∂P :=
      integral_congr_ae (hae_sub.symm.mono fun ω hω ↦ by dsimp only at hω ⊢; rw [hω])
    rw [heq4]
    refine (hW.integral_pow_four_itoIntegral_sub_le hc hHab_bi (zero_le : 0 ≤ b) hQ2_int).trans ?_
    have hle_Q : ∫ ω, (itoQuadVar H_ab b ω - itoQuadVar H_ab 0 ω) ^ 2 ∂P ≤
        (C ^ 2 * ((b : ℝ) - a)) ^ 2 := by
      refine (integral_mono hQ2_int (integrable_const _) fun ω ↦ ?_).trans_eq
        (by rw [integral_const, probReal_univ, smul_eq_mul, one_mul])
      dsimp only; rw [itoQuadVar_zero_time, sub_zero]
      exact pow_le_pow_left₀ (itoQuadVar_nonneg _ b ω) (hQ_le ω) 2
    linarith [show 36 * (C ^ 2 * ((b : ℝ) - a)) ^ 2 = 36 * C ^ 4 * ((b : ℝ) - a) ^ 2 by ring]

/-- Fourth-moment integrability of the pointwise Milstein discretization error
`milsteinGrid μ b (deriv b) (fun k ↦ k • h) W Y₀ n - Y (n • h)` for an autonomous
$C_b^2(\mathbb{R})$ Brownian Itô SDE solution. -/
theorem memLp_four_milsteinGrid_sub (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) {μ b : ℝ → ℝ}
    (hY : IsBrownianItoProcess hW Y₀ (fun s ω ↦ μ (Y s ω)) (fun s ω ↦ b (Y s ω)) Y)
    (hμ : ContDiff ℝ 2 μ) (hb : ContDiff ℝ 2 b) {M : ℝ} (hM : 0 ≤ M)
    (hμ₀ : ∀ x, |μ x| ≤ M) (hb₀ : ∀ x, |b x| ≤ M) (hb₁ : ∀ x, |deriv b x| ≤ M)
    (h : ℝ≥0) (n : ℕ) :
    MemLp (fun ω ↦ milsteinGrid μ b (deriv b) (fun k ↦ k • h) W Y₀ n ω - Y (n • h) ω) 4 P := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  let τ : ℕ → ℝ≥0 := fun k ↦ k • h
  have hτ : MonotoneOn τ (Iic n) := fun _ _ _ _ hij ↦ nsmul_le_nsmul_left zero_le hij
  let Ym := milsteinGrid μ b (deriv b) τ W Y₀
  have hYm_lp : MemLp (fun ω ↦ Ym n ω - Y₀ ω) 4 P := by
    induction n with
    | zero => simp [Ym, milsteinGrid_zero, sub_self]
    | succ k ih =>
      have ih' := ih (hτ.mono (Iic_subset_Iic.mpr (Nat.le_succ k)))
      have hstep : τ k ≤ τ (k + 1) := nsmul_le_nsmul_left zero_le (Nat.le_succ k)
      have hdt : (τ (k + 1) : ℝ) - τ k = (h : ℝ) := by
        dsimp [τ]; rw [succ_nsmul]; ring
      have hYk_sm := (stronglyMeasurable_milsteinGrid hμ.continuous.measurable
        hb.continuous.measurable (hb.deriv' (n := 1)).continuous.measurable hτ hW.adapted
        hY.stronglyMeasurable_init (Nat.le_succ k)).mono (ℱ.le _)
      have hΔW_sm := ((hW.adapted.stronglyAdapted (τ (k + 1))).mono (ℱ.le _)).sub
        ((hW.adapted.stronglyAdapted (τ k)).mono (ℱ.le _))
      have hinc_eq : (fun ω ↦ Ym (k + 1) ω - Ym k ω) = fun ω ↦
          μ (Ym k ω) * (h : ℝ) + b (Ym k ω) * (W (τ (k + 1)) ω - W (τ k) ω) +
            (b (Ym k ω) * deriv b (Ym k ω)) *
              ((1 / 2 : ℝ) * ((W (τ (k + 1)) ω - W (τ k) ω) ^ 2 - (h : ℝ))) := by
        ext ω; dsimp only [Ym]
        rw [milsteinGrid_succ, milsteinStep_apply, eulerMaruyamaStep_apply,
          doubleItoIncrement_apply, hdt]; ring
      have hinc_sm : StronglyMeasurable (fun ω ↦ Ym (k + 1) ω - Ym k ω) := by
        rw [hinc_eq]
        exact (((hμ.continuous.stronglyMeasurable.comp_measurable hYk_sm.measurable).mul_const
          _).add ((hb.continuous.stronglyMeasurable.comp_measurable hYk_sm.measurable).mul
            hΔW_sm)).add (((hb.continuous.stronglyMeasurable.comp_measurable
              hYk_sm.measurable).mul ((hb.deriv' (n := 1)).continuous.stronglyMeasurable
                |>.comp_measurable hYk_sm.measurable)).mul
                  (((hΔW_sm.pow 2).sub stronglyMeasurable_const).const_mul _))
      have hl := hW.hasLaw_sub_of_le hstep
      have hΔ4 : MemLp (W (τ (k + 1)) - W (τ k)) 4 P :=
        hl.memLp (memLp_id_gaussianReal' 4 (by norm_num))
      have hΔ8 : MemLp (W (τ (k + 1)) - W (τ k)) 8 P :=
        hl.memLp (memLp_id_gaussianReal' 8 (by norm_num))
      have hΔsq4 : MemLp (fun ω ↦ (W (τ (k + 1)) ω - W (τ k) ω) ^ 2) 4 P := by
        refine (integrable_norm_rpow_iff (hΔ8.aestronglyMeasurable.pow 2) (by norm_num)
          (by simp)).mp ((hΔ8.integrable_norm_rpow (by norm_num) (by simp)).congr
            (.of_forall fun ω ↦ ?_))
        dsimp only [Pi.pow_apply, Pi.sub_apply]
        rw [ENNReal.toReal_ofNat, ENNReal.toReal_ofNat, Real.norm_eq_abs,
          Real.norm_eq_abs, show (8 : ℝ) = (8 : ℕ) by norm_num,
          show (4 : ℝ) = (4 : ℕ) by norm_num, Real.rpow_natCast, Real.rpow_natCast,
          abs_of_nonneg (sq_nonneg (W (τ (k + 1)) ω - W (τ k) ω)),
          show (8 : ℕ) = 2 * 4 by norm_num, pow_mul, sq_abs]
      let dom : Ω → ℝ := fun ω ↦ (M * (h : ℝ) + M ^ 2 * (h : ℝ)) +
        M * |W (τ (k + 1)) ω - W (τ k) ω| + M ^ 2 * (W (τ (k + 1)) ω - W (τ k) ω) ^ 2
      have hdom4 : MemLp dom 4 P :=
        ((memLp_const _).add (hΔ4.norm.const_mul M)).add (hΔsq4.const_mul (M ^ 2))
      have hinc4 : MemLp (fun ω ↦ Ym (k + 1) ω - Ym k ω) 4 P := by
        refine hdom4.mono' hinc_sm.aestronglyMeasurable (.of_forall fun ω ↦ ?_)
        rw [Real.norm_eq_abs, congrFun hinc_eq ω]
        have h1 : |μ (Ym k ω) * (h : ℝ)| ≤ M * (h : ℝ) := by
          rw [abs_mul, abs_of_nonneg (NNReal.coe_nonneg h)]
          exact mul_le_mul_of_nonneg_right (hμ₀ _) (NNReal.coe_nonneg h)
        have h2 : |b (Ym k ω) * (W (τ (k + 1)) ω - W (τ k) ω)| ≤
            M * |W (τ (k + 1)) ω - W (τ k) ω| := by
          rw [abs_mul]; exact mul_le_mul_of_nonneg_right (hb₀ _) (abs_nonneg _)
        have h3 : |b (Ym k ω) * deriv b (Ym k ω)| ≤ M ^ 2 := by
          rw [abs_mul, sq]; exact mul_le_mul (hb₀ _) (hb₁ _) (abs_nonneg _) hM
        have h4 : |(1 / 2 : ℝ) * ((W (τ (k + 1)) ω - W (τ k) ω) ^ 2 - (h : ℝ))| ≤
            (W (τ (k + 1)) ω - W (τ k) ω) ^ 2 + (h : ℝ) := by
          rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / 2)]
          have := (abs_sub ((W (τ (k + 1)) ω - W (τ k) ω) ^ 2) (h : ℝ)).trans_eq
            (by rw [abs_of_nonneg (sq_nonneg _), abs_of_nonneg (NNReal.coe_nonneg h)])
          nlinarith [sq_nonneg (W (τ (k + 1)) ω - W (τ k) ω), NNReal.coe_nonneg h]
        have h34 : |(b (Ym k ω) * deriv b (Ym k ω)) *
            ((1 / 2 : ℝ) * ((W (τ (k + 1)) ω - W (τ k) ω) ^ 2 - (h : ℝ)))| ≤
            M ^ 2 * ((W (τ (k + 1)) ω - W (τ k) ω) ^ 2 + (h : ℝ)) := by
          rw [abs_mul]; exact mul_le_mul h3 h4 (abs_nonneg _) (sq_nonneg M)
        dsimp [dom]
        linarith [abs_add_le
          (μ (Ym k ω) * (h : ℝ) + b (Ym k ω) * (W (τ (k + 1)) ω - W (τ k) ω))
          ((b (Ym k ω) * deriv b (Ym k ω)) *
            ((1 / 2 : ℝ) * ((W (τ (k + 1)) ω - W (τ k) ω) ^ 2 - (h : ℝ)))),
          abs_add_le (μ (Ym k ω) * (h : ℝ)) (b (Ym k ω) * (W (τ (k + 1)) ω - W (τ k) ω))]
      convert ih'.add hinc4 using 1; ext ω; dsimp only [Pi.add_apply]; ring
  have hY_lp : MemLp (fun ω ↦ Y (n • h) ω - Y₀ ω) 4 P := by
    let t := n • h
    have hconv (ω : Ω) : ∫ s, μ (Y s ω) ∂(timeMeasure t) =
        ∫ s in Ioc 0 t, μ (Y s ω) ∂nnvolume := by
      rw [timeMeasure_def, ← nnvolume_def]
    have hdr_sm : StronglyMeasurable (fun ω ↦ ∫ s, μ (Y s ω) ∂(timeMeasure t)) := by
      simp_rw [hconv]
      exact ((isStronglyPredictable_integral_Ioc
        hY.brownianIntegrable_drift.isStronglyPredictable).stronglyAdapted t).mono (ℱ.le t)
    have hdr_lp : MemLp (fun ω ↦ ∫ s, μ (Y s ω) ∂(timeMeasure t)) 4 P := by
      refine MemLp.of_bound hdr_sm.aestronglyMeasurable (M * (t : ℝ)) (.of_forall fun ω ↦ ?_)
      rw [hconv]
      refine (norm_setIntegral_le_of_norm_le_const (C := M)
        (by rw [nnvolume_Ioc]; exact ENNReal.coe_lt_top) fun s _ ↦ ?_).trans_eq ?_
      · simpa [Real.norm_eq_abs] using hμ₀ _
      · rw [Measure.real, nnvolume_Ioc, tsub_zero, ENNReal.coe_toReal]
    obtain ⟨hito_sub4, _, _⟩ := itoIntegral_sub_moments_of_bdd hW hc
      hY.brownianIntegrable_diffusion (zero_le : (0 : ℝ≥0) ≤ t) hM fun _ _ _ ↦ hb₀ _
    have hito_sm := ((hW.isStronglyPredictable_itoIntegral hc
      hY.brownianIntegrable_diffusion).stronglyAdapted t).mono (ℱ.le t)
    have hito4 : MemLp (hW.itoIntegral (fun s ω' ↦ b (Y s ω')) t) 4 P :=
      hito_sub4.congr_norm hito_sm.aestronglyMeasurable
        ((hW.itoIntegral_zero_ae_eq hc hY.brownianIntegrable_diffusion).mono fun ω h0 ↦ by
          change ‖hW.itoIntegral _ t ω - hW.itoIntegral _ 0 ω‖ = ‖hW.itoIntegral _ t ω‖
          rw [h0, Pi.zero_apply, sub_zero])
    exact (hdr_lp.add hito4).ae_eq
      ((hY.ae_eq_decomp t).mono fun ω hω ↦ by dsimp [t] at hω ⊢; linarith)
  convert hYm_lp.sub hY_lp using 1; ext ω; dsimp [Ym, τ]; ring

/-- Integrability of the running maximum squared error of `milsteinGrid` against an autonomous
$C_b^2$ Brownian Itô SDE solution. -/
theorem integrable_partialSups_milsteinGrid_sub_sq (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) {μ b : ℝ → ℝ}
    (hY : IsBrownianItoProcess hW Y₀ (fun s ω ↦ μ (Y s ω)) (fun s ω ↦ b (Y s ω)) Y)
    (hμ : ContDiff ℝ 2 μ) (hb : ContDiff ℝ 2 b) {M : ℝ} (hM : 0 ≤ M)
    (hμ₀ : ∀ x, |μ x| ≤ M) (hb₀ : ∀ x, |b x| ≤ M) (hb₁ : ∀ x, |deriv b x| ≤ M)
    (h : ℝ≥0) (N : ℕ) :
    Integrable (fun ω ↦ partialSups (fun n ↦
      (milsteinGrid μ b (deriv b) (fun k ↦ k • h) W Y₀ n ω - Y (n • h) ω) ^ 2) N) P := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  exact integrable_partialSups_of_nonneg (fun _ _ ↦ sq_nonneg _) N fun n _ ↦
    ((memLp_four_milsteinGrid_sub hW hc hY hμ hb hM hμ₀ hb₀ hb₁ h n).mono_exponent
      (by norm_num)).integrable_sq

/-- Integrability of the running maximum fourth-power error of `milsteinGrid` against an
autonomous $C_b^2$ Brownian Itô SDE solution. -/
theorem integrable_partialSups_milsteinGrid_sub_pow_four (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) {μ b : ℝ → ℝ}
    (hY : IsBrownianItoProcess hW Y₀ (fun s ω ↦ μ (Y s ω)) (fun s ω ↦ b (Y s ω)) Y)
    (hμ : ContDiff ℝ 2 μ) (hb : ContDiff ℝ 2 b) {M : ℝ} (hM : 0 ≤ M)
    (hμ₀ : ∀ x, |μ x| ≤ M) (hb₀ : ∀ x, |b x| ≤ M) (hb₁ : ∀ x, |deriv b x| ≤ M)
    (h : ℝ≥0) (N : ℕ) :
    Integrable (fun ω ↦ partialSups (fun n ↦
      (milsteinGrid μ b (deriv b) (fun k ↦ k • h) W Y₀ n ω - Y (n • h) ω) ^ 4) N) P := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  exact integrable_partialSups_of_nonneg (fun _ _ ↦ by positivity) N fun n _ ↦
    integrable_pow_four_of_memLp
      (memLp_four_milsteinGrid_sub hW hc hY hμ hb hM hμ₀ hb₀ hb₁ h n)

/-- Canonical indistinguishable `IsItoProcess` realization for an autonomous $C_b^2(\mathbb{R})$
Brownian Itô SDE solution `Y`. -/
theorem isItoProcess_canonical_autonomous (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) {μ b : ℝ → ℝ}
    (hY : IsBrownianItoProcess hW Y₀ (fun s ω ↦ μ (Y s ω)) (fun s ω ↦ b (Y s ω)) Y)
    (hμ : ContDiff ℝ 2 μ) (hb : ContDiff ℝ 2 b) {M : ℝ}
    (hμ₀ : ∀ x, |μ x| ≤ M) (hb₀ : ∀ x, |b x| ≤ M) :
    let Y' := hW.itoProcess Y₀ (fun s ω ↦ μ (Y s ω)) (fun s ω ↦ b (Y s ω))
    (Y ≡ᵐ[P] Y') ∧ IsItoProcess ℱ W P Y' (fun s ω ↦ μ (Y' s ω)) (fun s ω ↦ b (Y' s ω)) := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  intro Y'
  have hind := hY.indist_itoProcess hc
  have hY'_bip := hW.isBrownianItoProcess_itoProcess hc hY.stronglyMeasurable_init
    hY.memLp_init hY.brownianIntegrable_drift hY.brownianIntegrable_diffusion
  have hconv (t : ℝ≥0) (ω : Ω) :
      ∫ s, μ (Y s ω) ∂(timeMeasure t) = ∫ s in Ioc 0 t, μ (Y s ω) ∂nnvolume := by
    rw [timeMeasure_def, ← nnvolume_def]
  have hY'_pred : IsStronglyPredictable ℱ Y' := by
    have heq : Y' = (fun _ ω ↦ Y₀ ω) +
        (fun t ω ↦ ∫ s in Ioc 0 t, μ (Y s ω) ∂nnvolume) +
        hW.itoIntegral (fun s ω ↦ b (Y s ω)) := by
      ext t ω; dsimp only [Pi.add_apply, Y']
      rw [hW.itoProcess_apply, hconv]
    rw [heq]
    exact (((locallyBrownianIntegrable_const_iff (P := P)).mpr
        hY.stronglyMeasurable_init).isStronglyPredictable.add
      (isStronglyPredictable_integral_Ioc
        hY.brownianIntegrable_drift.isStronglyPredictable)).add
      (hW.isStronglyPredictable_itoIntegral hc hY.brownianIntegrable_diffusion)
  have hμY'_pred : IsStronglyPredictable ℱ (fun s ω ↦ μ (Y' s ω)) :=
    hμ.continuous.stronglyMeasurable.comp_measurable hY'_pred.measurable
  have hbY'_pred : IsStronglyPredictable ℱ (fun s ω ↦ b (Y' s ω)) :=
    hb.continuous.stronglyMeasurable.comp_measurable hY'_pred.measurable
  have hμY'_bi := brownianIntegrable_of_bdd (P := P) hμY'_pred fun _ _ ↦ hμ₀ _
  have hbY'_bi := brownianIntegrable_of_bdd (P := P) hbY'_pred fun _ _ ↦ hb₀ _
  refine ⟨hind, hW, hc, hY'_pred, hY'_bip.ae_continuous, hμY'_pred,
    hμY'_bi.locallyBrownianIntegrable.ae_integrableOn, hbY'_bi.locallyBrownianIntegrable, ?_⟩
  have hcongr := hW.itoIntegral_congr_indist hc hY.brownianIntegrable_diffusion hbY'_pred
    fun _ ↦ (Measure.quasiMeasurePreserving_snd.ae hind).mono fun ⟨s, _⟩ hω ↦ by
      dsimp only [Function.uncurry]; rw [hω s]
  filter_upwards [hind, hW.itoIntegral_zero_ae_eq hc hY.brownianIntegrable_diffusion,
    hcongr, hW.localItoIntegral_eq_itoIntegral_indist hc hbY'_bi] with ω hYY' h0 hcg hloc t
  have hY'0 : Y' 0 ω = Y₀ ω := by
    dsimp only [Y']; rw [hW.itoProcess_apply, hconv, h0, Pi.zero_apply]; simp
  change Y' t ω = Y' 0 ω + (∫ s in Ioc 0 t, μ (Y' s ω) ∂nnvolume) +
    hW.localItoIntegral (fun s ω' ↦ b (Y' s ω')) t ω
  rw [hY'0, hloc t, ← hcg t,
    setIntegral_congr_fun measurableSet_Ioc fun s _ ↦ congrArg μ (hYY' s).symm, ← hconv]
  exact hW.itoProcess_apply _ _ _ t ω

end ProbabilityTheory

end
