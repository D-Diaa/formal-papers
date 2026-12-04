module

public import PaperLib.Analysis.Fourier.Summability.Kernels
public import PaperLib.Statistics.Nonparametric.MultidimensionalFejerKernel.Basic
public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.Analysis.Normed.Module.Dual

import Mathlib.Analysis.Normed.Operator.BanachSteinhaus
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Fourier Series Divergence in `C(𝕋)` and `L¹(𝕋)` via the Lebesgue Constants

This module formalizes the classical divergence theorems for symmetric Fourier partial sums on the
unit additive circle `UnitAddCircle = AddCircle (1 : ℝ)` via the Uniform Boundedness Principle
(Banach–Steinhaus) and explicit harmonic lower bounds on the Lebesgue constants:

1. **Symmetric partial-sum evaluation functionals on `C(UnitAddCircle, ℂ)`**:
   `AddCircle.fourierPartialSumEval N : StrongDual ℂ C(UnitAddCircle, ℂ)` sends `f` to
   `circlePartialSum N f 0 = ∑ k ∈ Finset.Icc (-N) N, fourierCoeff f k`, admits the Dirichlet-kernel
   integral representation `∫ t, (dirichletKernel N t : ℂ) * f t ∂haarAddCircle`, and has exact
   operator norm equal to the `N`-th **Lebesgue constant**
   `AddCircle.lebesgueConstant N = ∫ t, |dirichletKernel N t| ∂haarAddCircle`.
2. **Harmonic lower bound and divergence of Lebesgue constants**:
   `AddCircle.lebesgueConstant_ge_harmonic` establishes
   `(2 / π²) * ∑_{k = 0}^{N - 1} 1 / (k + 1) ≤ lebesgueConstant N`, whence
   `lebesgueConstant N → ∞` and `‖fourierPartialSumEval N‖ → ∞`.
3. **Failure of pointwise, uniform, and unconditional Fourier convergence in `C(𝕋)`**:
   Applying `banach_steinhaus` to `fourierPartialSumEval` yields continuous functions whose
   symmetric Fourier partial sums at `0` are unbounded, fail to converge pointwise at `0`, fail to
   converge uniformly, and fail to be unconditionally summable in `C(UnitAddCircle, ℂ)`.
4. **Failure of `L¹`-norm convergence of Fourier series**:
   Defining the symmetric partial-sum operators `AddCircle.circlePartialSumL1CLM N` on
   `Lp ℂ 1 (haarAddCircle (T := 1))` and testing them against the Fejér kernels
   `fejerKernel M` (`M > N`) yields `lebesgueConstant N ≤ ‖circlePartialSumL1CLM N‖`, whence
   `‖circlePartialSumL1CLM N‖ → ∞` and `banach_steinhaus` produces `f ∈ L¹(𝕋)` whose symmetric
   Fourier partial sums are unbounded in `L¹` and fail to converge to `f` in `L¹`.

## Main declarations

* `AddCircle.fourierPartialSumEval`, `AddCircle.fourierPartialSumEval_apply`,
  `AddCircle.fourierPartialSumEval_eq_integral`: evaluation of the `N`-th symmetric Fourier partial
  sum at `0` as a bounded linear functional on `C(UnitAddCircle, ℂ)`.
* `AddCircle.lebesgueConstant`, `AddCircle.lebesgueConstant_def`,
  `AddCircle.lebesgueConstant_nonneg`, `AddCircle.norm_fourierPartialSumEval`: the `N`-th Lebesgue
  constant and exact operator norm identity `‖fourierPartialSumEval N‖ = lebesgueConstant N`.
* `AddCircle.lebesgueConstant_ge_harmonic`, `AddCircle.tendsto_lebesgueConstant_atTop`,
  `AddCircle.tendsto_norm_fourierPartialSumEval_atTop`: harmonic lower bound and divergence of the
  Lebesgue constants.
* `AddCircle.exists_continuousMap_not_bddAbove_norm_circlePartialSum_zero`,
  `AddCircle.exists_continuousMap_not_tendsto_circlePartialSum_zero`,
  `AddCircle.exists_continuousMap_not_tendstoUniformly_circlePartialSum`,
  `AddCircle.exists_continuousMap_not_hasSum_fourier`: existence of continuous functions on
  `UnitAddCircle` with divergent Fourier series.
* `AddCircle.fourierCoeffL1CLM`, `AddCircle.fourierCoeffL1CLM_apply`,
  `AddCircle.circlePartialSumL1CLM`, `AddCircle.circlePartialSumL1CLM_apply`,
  `AddCircle.lebesgueConstant_le_norm_circlePartialSumL1CLM`,
  `AddCircle.tendsto_norm_circlePartialSumL1CLM_atTop`,
  `AddCircle.exists_lp_one_not_bddAbove_norm_circlePartialSum`,
  `AddCircle.exists_lp_one_not_tendsto_circlePartialSum`: symmetric partial-sum operators on
  `L¹(UnitAddCircle)`, Lebesgue-constant lower bound via Fejér kernels, and failure of `L¹`
  convergence.

## Source correspondence

Classical Fourier-series divergence results (Katznelson, *An Introduction to Harmonic Analysis*,
Ch. II, §1.3, p. 57, and the corresponding `L¹(𝕋)` divergence via Fejér kernels and the Uniform
Boundedness Principle).
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace AddCircle

open PaperLib.AddCircle

/-! ### 1. Symmetric Fourier Partial-Sum Evaluation Functionals and Lebesgue Constants -/

private lemma sum_fourier_neg_eq_dirichletKernel (N : ℕ) (t : UnitAddCircle) :
    ∑ k ∈ Finset.Icc (-(N : ℤ)) N, fourier (-k) t = (dirichletKernel N t : ℂ) := by
  rw [ofReal_dirichletKernel]
  refine Finset.sum_nbij (fun k ↦ -k) ?_ (fun _ _ _ _ h ↦ neg_inj.mp h) ?_ (fun _ _ ↦ rfl)
  · intro k hk
    simp only [Finset.mem_Icc] at hk ⊢
    omega
  · intro k hk
    rw [Finset.mem_coe, Finset.mem_Icc] at hk
    exact ⟨-k, Finset.mem_coe.mpr (Finset.mem_Icc.mpr (by omega)), neg_neg k⟩

private lemma circlePartialSum_zero_eq_integral (N : ℕ) {f : UnitAddCircle → ℂ}
    (hf : Integrable f haarAddCircle) :
    circlePartialSum N f (0 : UnitAddCircle) =
      ∫ t : UnitAddCircle, ((dirichletKernel N t : ℝ) : ℂ) * f t ∂haarAddCircle := by
  rw [circlePartialSum_apply]
  have hterm (k : ℤ) :
      fourier k (0 : UnitAddCircle) • fourierCoeff f k =
        ∫ t : UnitAddCircle, fourier (-k) t * f t ∂haarAddCircle := by
    rw [fourier_eval_zero, one_smul, fourierCoeff]
    simp_rw [smul_eq_mul]
  simp_rw [hterm]
  rw [← integral_finsetSum _ fun k _ ↦ by
    simpa [smul_eq_mul] using hf.fourier_smul (-k)]
  refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
  dsimp only
  rw [← Finset.sum_mul, sum_fourier_neg_eq_dirichletKernel]

/-- The `N`-th **Lebesgue constant** on `UnitAddCircle`, defined as the `L¹` norm of the `N`-th
symmetric Dirichlet kernel: `L_N = ∫ t, |D_N(t)| ∂haarAddCircle`. -/
def lebesgueConstant (N : ℕ) : ℝ :=
  ∫ t : UnitAddCircle, |dirichletKernel N t| ∂haarAddCircle

/-- Definitional unfolding of `AddCircle.lebesgueConstant`. -/
theorem lebesgueConstant_def (N : ℕ) :
    lebesgueConstant N = ∫ t : UnitAddCircle, |dirichletKernel N t| ∂haarAddCircle := by
  rfl

/-- Every Lebesgue constant is nonnegative. -/
theorem lebesgueConstant_nonneg (N : ℕ) : 0 ≤ lebesgueConstant N :=
  integral_nonneg fun _ ↦ abs_nonneg _

/-- The bounded linear functional on `C(UnitAddCircle, ℂ)` evaluating the `N`-th symmetric Fourier
partial sum at `0 : UnitAddCircle`. -/
def fourierPartialSumEval (N : ℕ) : StrongDual ℂ C(UnitAddCircle, ℂ) :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ circlePartialSum N f (0 : UnitAddCircle)
      map_add' := fun f g ↦ by
        have hf : Integrable (f : UnitAddCircle → ℂ) haarAddCircle :=
          f.continuous.integrable_of_hasCompactSupport (.of_compactSpace _)
        have hg : Integrable (g : UnitAddCircle → ℂ) haarAddCircle :=
          g.continuous.integrable_of_hasCompactSupport (.of_compactSpace _)
        have hfg : Integrable ((f + g : C(UnitAddCircle, ℂ)) : UnitAddCircle → ℂ) haarAddCircle :=
          (f + g).continuous.integrable_of_hasCompactSupport (.of_compactSpace _)
        rw [circlePartialSum_zero_eq_integral N hfg, circlePartialSum_zero_eq_integral N hf,
          circlePartialSum_zero_eq_integral N hg]
        simp_rw [ContinuousMap.add_apply, mul_add]
        exact integral_add
          ((Complex.continuous_ofReal.comp (continuous_dirichletKernel N)).mul f.continuous
            |>.integrable_of_hasCompactSupport (.of_compactSpace _))
          ((Complex.continuous_ofReal.comp (continuous_dirichletKernel N)).mul g.continuous
            |>.integrable_of_hasCompactSupport (.of_compactSpace _))
      map_smul' := fun c f ↦ by
        have hf : Integrable (f : UnitAddCircle → ℂ) haarAddCircle :=
          f.continuous.integrable_of_hasCompactSupport (.of_compactSpace _)
        have hcf : Integrable ((c • f : C(UnitAddCircle, ℂ)) : UnitAddCircle → ℂ) haarAddCircle :=
          (c • f).continuous.integrable_of_hasCompactSupport (.of_compactSpace _)
        rw [circlePartialSum_zero_eq_integral N hcf, circlePartialSum_zero_eq_integral N hf]
        simp only [ContinuousMap.coe_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
        calc
          ∫ t : UnitAddCircle, ((dirichletKernel N t : ℝ) : ℂ) * (c * f t) ∂haarAddCircle
              = ∫ t : UnitAddCircle, c * (((dirichletKernel N t : ℝ) : ℂ) * f t) ∂haarAddCircle :=
            integral_congr_ae (Eventually.of_forall fun t ↦ by ring)
          _ = c * ∫ t : UnitAddCircle, ((dirichletKernel N t : ℝ) : ℂ) * f t ∂haarAddCircle :=
            integral_const_mul c _ }
    (lebesgueConstant N) fun f ↦ by
      have hf : Integrable (f : UnitAddCircle → ℂ) haarAddCircle :=
        f.continuous.integrable_of_hasCompactSupport (.of_compactSpace _)
      change ‖circlePartialSum N f (0 : UnitAddCircle)‖ ≤ lebesgueConstant N * ‖f‖
      rw [circlePartialSum_zero_eq_integral N hf]
      calc
        ‖∫ t : UnitAddCircle, ((dirichletKernel N t : ℝ) : ℂ) * f t ∂haarAddCircle‖
            ≤ ∫ t : UnitAddCircle, ‖((dirichletKernel N t : ℝ) : ℂ) * f t‖ ∂haarAddCircle :=
          norm_integral_le_integral_norm _
        _ ≤ ∫ t : UnitAddCircle, |dirichletKernel N t| * ‖f‖ ∂haarAddCircle := by
          refine integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ norm_nonneg _)
            (((continuous_dirichletKernel N).abs.mul continuous_const)
              |>.integrable_of_hasCompactSupport (.of_compactSpace _))
            (Eventually.of_forall fun t ↦ ?_)
          dsimp only
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
          exact mul_le_mul_of_nonneg_left (f.norm_coe_le_norm t) (abs_nonneg _)
        _ = lebesgueConstant N * ‖f‖ := by
          rw [integral_mul_const, lebesgueConstant_def]

/-- Pointwise application of `AddCircle.fourierPartialSumEval N` evaluates the `N`-th symmetric
Fourier partial sum at `0 : UnitAddCircle`. -/
@[simp, grind =]
theorem fourierPartialSumEval_apply (N : ℕ) (f : C(UnitAddCircle, ℂ)) :
    fourierPartialSumEval N f = circlePartialSum N f (0 : UnitAddCircle) := by
  rfl

/-- Exact Dirichlet-kernel integral representation of `AddCircle.fourierPartialSumEval N`. -/
theorem fourierPartialSumEval_eq_integral (N : ℕ) (f : C(UnitAddCircle, ℂ)) :
    fourierPartialSumEval N f =
      ∫ t : UnitAddCircle, ((dirichletKernel N t : ℝ) : ℂ) * f t ∂haarAddCircle :=
  circlePartialSum_zero_eq_integral N
    (f.continuous.integrable_of_hasCompactSupport (.of_compactSpace _))

/-- **Exact operator norm of Fourier partial-sum evaluation**: the operator norm of
`fourierPartialSumEval N` on `C(UnitAddCircle, ℂ)` equals the `N`-th Lebesgue constant
`lebesgueConstant N`. -/
theorem norm_fourierPartialSumEval (N : ℕ) :
    ‖fourierPartialSumEval N‖ = lebesgueConstant N := by
  refine le_antisymm ?_ ?_
  · exact LinearMap.mkContinuous_norm_le _ (lebesgueConstant_nonneg N) _
  · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    have hden_pos (t : UnitAddCircle) : 0 < |dirichletKernel N t| + ε :=
      add_pos_of_nonneg_of_pos (abs_nonneg _) hε
    let g : C(UnitAddCircle, ℂ) :=
      ⟨fun t ↦ ((dirichletKernel N t / (|dirichletKernel N t| + ε) : ℝ) : ℂ), by
        refine Complex.continuous_ofReal.comp ((continuous_dirichletKernel N).div ?_ fun t ↦
          (hden_pos t).ne')
        exact (continuous_dirichletKernel N).abs.add continuous_const⟩
    have hg_norm : ‖g‖ ≤ 1 := by
      rw [ContinuousMap.norm_le _ zero_le_one]
      intro t
      change ‖((dirichletKernel N t / (|dirichletKernel N t| + ε) : ℝ) : ℂ)‖ ≤ 1
      rw [Complex.norm_real, Real.norm_eq_abs, abs_div, abs_of_pos (hden_pos t)]
      exact (div_le_one (hden_pos t)).mpr (by linarith)
    have hpt (t : UnitAddCircle) :
        |dirichletKernel N t| - ε ≤
          dirichletKernel N t * (dirichletKernel N t / (|dirichletKernel N t| + ε)) := by
      have hd := hden_pos t
      have hsq : dirichletKernel N t * dirichletKernel N t = |dirichletKernel N t| ^ 2 := by
        rw [sq_abs, sq]
      rw [mul_div_assoc', hsq]
      have hdiff :
          |dirichletKernel N t| - |dirichletKernel N t| ^ 2 / (|dirichletKernel N t| + ε) =
            |dirichletKernel N t| * ε / (|dirichletKernel N t| + ε) := by
        field_simp [hd.ne']
        ring
      have hle_eps : |dirichletKernel N t| * ε / (|dirichletKernel N t| + ε) ≤ ε := by
        rw [div_le_iff₀ hd]
        nlinarith [abs_nonneg (dirichletKernel N t)]
      linarith [hdiff, hle_eps]
    have hint_real :
        Integrable (fun t : UnitAddCircle ↦
          dirichletKernel N t * (dirichletKernel N t / (|dirichletKernel N t| + ε)))
          haarAddCircle := by
      refine ((continuous_dirichletKernel N).mul ((continuous_dirichletKernel N).div
        ((continuous_dirichletKernel N).abs.add continuous_const) fun t ↦
          (hden_pos t).ne')).integrable_of_hasCompactSupport (.of_compactSpace _)
    have hval :
        fourierPartialSumEval N g =
          ((∫ t : UnitAddCircle,
              dirichletKernel N t * (dirichletKernel N t / (|dirichletKernel N t| + ε))
              ∂haarAddCircle : ℝ) : ℂ) := by
      rw [fourierPartialSumEval_eq_integral]
      have hcast := Complex.ofRealCLM.integral_comp_comm hint_real
      simpa [g, Complex.ofReal_mul] using hcast
    have hint_le :
        lebesgueConstant N - ε ≤
          ∫ t : UnitAddCircle,
            dirichletKernel N t * (dirichletKernel N t / (|dirichletKernel N t| + ε))
            ∂haarAddCircle := by
      have hsub :
          lebesgueConstant N - ε =
            ∫ t : UnitAddCircle, (|dirichletKernel N t| - ε) ∂haarAddCircle := by
        rw [integral_sub
          ((continuous_dirichletKernel N).abs.integrable_of_hasCompactSupport (.of_compactSpace _))
          (integrable_const ε), integral_const, lebesgueConstant_def]
        simp
      rw [hsub]
      exact integral_mono
        (((continuous_dirichletKernel N).abs.sub continuous_const).integrable_of_hasCompactSupport
          (.of_compactSpace _))
        hint_real hpt
    have hnorm_ge : lebesgueConstant N - ε ≤ ‖fourierPartialSumEval N g‖ := by
      rw [hval, Complex.norm_real, Real.norm_eq_abs]
      exact hint_le.trans (le_abs_self _)
    have hop : ‖fourierPartialSumEval N g‖ ≤ ‖fourierPartialSumEval N‖ := by
      simpa using (fourierPartialSumEval N).le_opNorm_of_le hg_norm
    linarith

/-! ### 2. Harmonic Lower Bound and Divergence of the Lebesgue Constants -/

private lemma lebesgueConstant_eq_intervalIntegral (N : ℕ) :
    lebesgueConstant N = ∫ t in (0 : ℝ)..1, |dirichletKernel N (t : UnitAddCircle)| := by
  rw [lebesgueConstant_def, AddCircle.integral_haarAddCircle, inv_one, one_smul]
  simpa using (UnitAddCircle.intervalIntegral_preimage 0
    (fun x : UnitAddCircle ↦ |dirichletKernel N x|)).symm

private lemma integral_abs_sin_mul_subinterval (N k : ℕ) :
    ∫ t in ((k : ℝ) / (2 * (N : ℝ) + 1))..(((k + 1 : ℕ) : ℝ) / (2 * (N : ℝ) + 1)),
        |Real.sin ((2 * (N : ℝ) + 1) * Real.pi * t)| =
      2 / ((2 * (N : ℝ) + 1) * Real.pi) := by
  set c : ℝ := (2 * (N : ℝ) + 1) * Real.pi
  have hc_pos : 0 < c := by positivity
  have hsub :
      ∫ t in ((k : ℝ) / (2 * (N : ℝ) + 1))..(((k + 1 : ℕ) : ℝ) / (2 * (N : ℝ) + 1)),
          |Real.sin (c * t)| =
        c⁻¹ * ∫ u in ((k : ℝ) * Real.pi)..(((k + 1 : ℕ) : ℝ) * Real.pi), |Real.sin u| := by
    have hmul := intervalIntegral.mul_integral_comp_mul_left
      (f := fun u ↦ |Real.sin u|) (c := c)
      (a := (k : ℝ) / (2 * (N : ℝ) + 1))
      (b := ((k + 1 : ℕ) : ℝ) / (2 * (N : ℝ) + 1))
    have ha : c * ((k : ℝ) / (2 * (N : ℝ) + 1)) = (k : ℝ) * Real.pi := by
      simp only [c]; field_simp [show (2 * (N : ℝ) + 1) ≠ 0 by positivity]
    have hb : c * (((k + 1 : ℕ) : ℝ) / (2 * (N : ℝ) + 1)) = ((k + 1 : ℕ) : ℝ) * Real.pi := by
      simp only [c]; field_simp [show (2 * (N : ℝ) + 1) ≠ 0 by positivity]
    rw [ha, hb] at hmul
    apply mul_left_cancel₀ hc_pos.ne'
    rw [hmul, ← mul_assoc, mul_inv_cancel₀ hc_pos.ne', one_mul]
  rw [hsub]
  have hshift :
      ∫ u in ((k : ℝ) * Real.pi)..(((k + 1 : ℕ) : ℝ) * Real.pi), |Real.sin u| =
        ∫ v in (0 : ℝ)..Real.pi, |Real.sin (v + (k : ℝ) * Real.pi)| := by
    have h := intervalIntegral.integral_comp_add_right
      (f := fun u ↦ |Real.sin u|) ((k : ℝ) * Real.pi) (a := (0 : ℝ)) (b := Real.pi)
    rw [zero_add] at h
    have htop : Real.pi + (k : ℝ) * Real.pi = ((k + 1 : ℕ) : ℝ) * Real.pi := by
      push_cast; ring
    rw [htop] at h
    exact h.symm
  have habs_shift (v : ℝ) : |Real.sin (v + (k : ℝ) * Real.pi)| = |Real.sin v| := by
    rw [Real.sin_add_nat_mul_pi, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
  have hpi : ∫ v in (0 : ℝ)..Real.pi, |Real.sin v| = 2 := by
    have hcongr :
        ∫ v in (0 : ℝ)..Real.pi, |Real.sin v| = ∫ v in (0 : ℝ)..Real.pi, Real.sin v := by
      refine intervalIntegral.integral_congr fun v hv ↦ ?_
      rw [Set.uIcc_of_le Real.pi_pos.le] at hv
      exact abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi hv.1 hv.2)
    rw [hcongr, integral_sin, Real.cos_zero, Real.cos_pi]
    norm_num
  rw [hshift]
  simp_rw [habs_shift]
  rw [hpi]
  simp only [c]
  ring

private lemma subinterval_dirichlet_lower_bound {N k : ℕ} (hk : k < N) :
    (2 / Real.pi ^ 2) * ((1 : ℝ) / ((k : ℝ) + 1)) ≤
      ∫ t in ((k : ℝ) / (2 * (N : ℝ) + 1))..(((k + 1 : ℕ) : ℝ) / (2 * (N : ℝ) + 1)),
        |dirichletKernel N (t : UnitAddCircle)| := by
  set D : ℝ := 2 * (N : ℝ) + 1
  have hD_pos : 0 < D := by positivity
  set a : ℝ := (k : ℝ) / D
  set b : ℝ := ((k + 1 : ℕ) : ℝ) / D
  have hab : a ≤ b := by
    refine div_le_div_of_nonneg_right ?_ hD_pos.le
    exact_mod_cast Nat.le_succ k
  have hb_lt_one : b < 1 := by
    rw [div_lt_one hD_pos]
    have hle : k + 1 ≤ N := hk
    have hcast : ((k + 1 : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast hle
    linarith
  have hpt : ∀ t ∈ Set.Ioo a b,
      (D / (Real.pi * ((k : ℝ) + 1))) * |Real.sin (D * Real.pi * t)| ≤
        |dirichletKernel N (t : UnitAddCircle)| := by
    intro t ht
    have ht_pos : 0 < t := lt_of_le_of_lt (div_nonneg (Nat.cast_nonneg k) hD_pos.le) ht.1
    have ht_lt_one : t < 1 := lt_trans ht.2 hb_lt_one
    have hsin_pos : 0 < Real.sin (Real.pi * t) :=
      Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos ht_pos)
        (by nlinarith [Real.pi_pos])
    have hsin_le : Real.sin (Real.pi * t) ≤ Real.pi * ((k : ℝ) + 1) / D := by
      have h1 : Real.sin (Real.pi * t) ≤ Real.pi * t :=
        Real.sin_le (mul_pos Real.pi_pos ht_pos).le
      have h2 : Real.pi * t ≤ Real.pi * b := mul_le_mul_of_nonneg_left ht.2.le Real.pi_pos.le
      have h3 : Real.pi * b = Real.pi * ((k : ℝ) + 1) / D := by
        simp only [b, Nat.cast_add, Nat.cast_one]; ring
      linarith
    rw [dirichletKernel_coe_of_sin_ne_zero N hsin_pos.ne', abs_div, abs_of_pos hsin_pos]
    have hinv : D / (Real.pi * ((k : ℝ) + 1)) ≤ (Real.sin (Real.pi * t))⁻¹ := by
      rw [show D / (Real.pi * ((k : ℝ) + 1)) = (Real.pi * ((k : ℝ) + 1) / D)⁻¹ by
        rw [inv_div]]
      exact inv_anti₀ hsin_pos hsin_le
    calc
      (D / (Real.pi * ((k : ℝ) + 1))) * |Real.sin (D * Real.pi * t)|
          ≤ (Real.sin (Real.pi * t))⁻¹ * |Real.sin (D * Real.pi * t)| :=
        mul_le_mul_of_nonneg_right hinv (abs_nonneg _)
      _ = |Real.sin ((2 * (N : ℝ) + 1) * Real.pi * t)| / Real.sin (Real.pi * t) := by
        simp only [D]; rw [div_eq_inv_mul]
  have hint_lhs :
      IntervalIntegrable
        (fun t ↦ (D / (Real.pi * ((k : ℝ) + 1))) * |Real.sin (D * Real.pi * t)|) volume a b := by
    refine Continuous.intervalIntegrable ?_ a b
    fun_prop
  have hint_rhs :
      IntervalIntegrable (fun t : ℝ ↦ |dirichletKernel N (t : UnitAddCircle)|) volume a b := by
    refine Continuous.intervalIntegrable ?_ a b
    exact (continuous_dirichletKernel N).abs.comp (AddCircle.continuous_mk' _)
  have hmono :
      ∫ t in a..b, (D / (Real.pi * ((k : ℝ) + 1))) * |Real.sin (D * Real.pi * t)| ≤
        ∫ t in a..b, |dirichletKernel N (t : UnitAddCircle)| := by
    rw [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hab,
      ← setIntegral_congr_set Ioo_ae_eq_Ioc, ← setIntegral_congr_set Ioo_ae_eq_Ioc]
    refine setIntegral_mono_on
      (hint_lhs.1.mono_set Set.Ioo_subset_Ioc_self)
      (hint_rhs.1.mono_set Set.Ioo_subset_Ioc_self)
      measurableSet_Ioo hpt
  have heval :
      ∫ t in a..b, (D / (Real.pi * ((k : ℝ) + 1))) * |Real.sin (D * Real.pi * t)| =
        (2 / Real.pi ^ 2) * ((1 : ℝ) / ((k : ℝ) + 1)) := by
    rw [intervalIntegral.integral_const_mul, integral_abs_sin_mul_subinterval N k]
    have hpi_ne : Real.pi ≠ 0 := Real.pi_ne_zero
    have hk_ne : (k : ℝ) + 1 ≠ 0 := by positivity
    simp only [D]
    field_simp [hD_pos.ne', hpi_ne, hk_ne]
  exact heval.symm.trans_le hmono

/-- **Harmonic-sum lower bound for the Lebesgue constants**:
`(2 / π²) * ∑_{k = 0}^{N - 1} 1 / (k + 1) ≤ lebesgueConstant N` for all `N : ℕ`. -/
theorem lebesgueConstant_ge_harmonic (N : ℕ) :
    (2 / Real.pi ^ 2) * ∑ k ∈ Finset.range N, (1 : ℝ) / ((k : ℝ) + 1) ≤ lebesgueConstant N := by
  rw [lebesgueConstant_eq_intervalIntegral]
  set D : ℝ := 2 * (N : ℝ) + 1
  have hD_pos : 0 < D := by positivity
  have hcont : Continuous fun t : ℝ ↦ |dirichletKernel N (t : UnitAddCircle)| :=
    (continuous_dirichletKernel N).abs.comp (AddCircle.continuous_mk' _)
  have hN_le_one : (N : ℝ) / D ≤ 1 := by
    rw [div_le_one hD_pos]; simp only [D]; linarith
  have htrunc :
      ∫ t in (0 : ℝ)..((N : ℝ) / D), |dirichletKernel N (t : UnitAddCircle)| ≤
        ∫ t in (0 : ℝ)..1, |dirichletKernel N (t : UnitAddCircle)| := by
    have hadd := intervalIntegral.integral_add_adjacent_intervals
      (μ := volume) (a := (0 : ℝ)) (b := (N : ℝ) / D) (c := (1 : ℝ))
      (f := fun t : ℝ ↦ |dirichletKernel N (t : UnitAddCircle)|)
      (hcont.intervalIntegrable _ _) (hcont.intervalIntegrable _ _)
    have htail :
        0 ≤ ∫ t in ((N : ℝ) / D)..1, |dirichletKernel N (t : UnitAddCircle)| :=
      intervalIntegral.integral_nonneg hN_le_one fun _ _ ↦ abs_nonneg _
    linarith
  have hsplit :
      ∑ k ∈ Finset.range N,
          ∫ t in ((k : ℝ) / D)..(((k + 1 : ℕ) : ℝ) / D),
            |dirichletKernel N (t : UnitAddCircle)| =
        ∫ t in (0 : ℝ)..((N : ℝ) / D), |dirichletKernel N (t : UnitAddCircle)| := by
    have h := intervalIntegral.sum_integral_adjacent_intervals
      (μ := volume) (a := fun k : ℕ ↦ (k : ℝ) / D) (n := N)
      (f := fun t : ℝ ↦ |dirichletKernel N (t : UnitAddCircle)|)
      (fun k _ ↦ hcont.intervalIntegrable _ _)
    simpa [Nat.cast_zero, zero_div] using h
  calc
    (2 / Real.pi ^ 2) * ∑ k ∈ Finset.range N, (1 : ℝ) / ((k : ℝ) + 1)
        = ∑ k ∈ Finset.range N, (2 / Real.pi ^ 2) * ((1 : ℝ) / ((k : ℝ) + 1)) :=
          Finset.mul_sum _ _ _
    _ ≤ ∑ k ∈ Finset.range N,
          ∫ t in ((k : ℝ) / D)..(((k + 1 : ℕ) : ℝ) / D),
            |dirichletKernel N (t : UnitAddCircle)| :=
          Finset.sum_le_sum fun k hk ↦ subinterval_dirichlet_lower_bound (Finset.mem_range.mp hk)
    _ = ∫ t in (0 : ℝ)..((N : ℝ) / D), |dirichletKernel N (t : UnitAddCircle)| := hsplit
    _ ≤ ∫ t in (0 : ℝ)..1, |dirichletKernel N (t : UnitAddCircle)| := htrunc

/-- The Lebesgue constants diverge to `+∞` as `N → ∞`. -/
theorem tendsto_lebesgueConstant_atTop :
    Tendsto lebesgueConstant atTop atTop := by
  have hconst_pos : (0 : ℝ) < 2 / Real.pi ^ 2 := by positivity
  have hharm :
      Tendsto (fun N : ℕ ↦ (2 / Real.pi ^ 2) * ∑ k ∈ Finset.range N, (1 : ℝ) / ((k : ℝ) + 1))
        atTop atTop :=
    Filter.Tendsto.const_mul_atTop hconst_pos Real.tendsto_sum_range_one_div_nat_succ_atTop
  exact tendsto_atTop_mono lebesgueConstant_ge_harmonic hharm

/-- The operator norms `‖fourierPartialSumEval N‖` diverge to `+∞` as `N → ∞`. -/
theorem tendsto_norm_fourierPartialSumEval_atTop :
    Tendsto (fun N ↦ ‖fourierPartialSumEval N‖) atTop atTop := by
  simpa only [norm_fourierPartialSumEval] using tendsto_lebesgueConstant_atTop

/-! ### 3. Failure of Pointwise, Uniform, and Unconditional Fourier Convergence in `C(𝕋)` -/

private lemma bddAbove_range_of_tendsto_norm {E : Type*} [SeminormedAddCommGroup E]
    {u : ℕ → E} {x : E} (h : Tendsto u atTop (𝓝 x)) :
    BddAbove (Set.range fun N ↦ ‖u N‖) := by
  obtain ⟨M, hM⟩ := h.norm.isBoundedUnder_le
  rw [Filter.eventually_map, Filter.eventually_atTop] at hM
  obtain ⟨N₀, hN₀⟩ := hM
  by_cases h0 : N₀ = 0
  · exact ⟨M, by rintro _ ⟨N, rfl⟩; exact hN₀ N (by omega)⟩
  · let s := (Finset.range N₀).image fun N ↦ ‖u N‖
    have hs : s.Nonempty := (Finset.nonempty_range_iff.mpr h0).image _
    refine ⟨max M (s.max' hs), ?_⟩
    rintro _ ⟨N, rfl⟩
    by_cases hN : N₀ ≤ N
    · exact (hN₀ N hN).trans (le_max_left _ _)
    · exact (Finset.le_max' s _ (Finset.mem_image_of_mem _
        (Finset.mem_range.mpr (Nat.lt_of_not_ge hN)))).trans (le_max_right _ _)

/-- **Unboundedness of symmetric Fourier partial sums in `C(𝕋)`** (Katznelson, Ch. II, §1.3):
there exists a continuous function `f : C(UnitAddCircle, ℂ)` whose symmetric Fourier partial sums
at `0` are unbounded. -/
theorem exists_continuousMap_not_bddAbove_norm_circlePartialSum_zero :
    ∃ f : C(UnitAddCircle, ℂ),
      ¬ BddAbove (Set.range fun N ↦ ‖circlePartialSum N f (0 : UnitAddCircle)‖) := by
  by_contra h
  push Not at h
  have hpt : ∀ f : C(UnitAddCircle, ℂ), ∃ C, ∀ N, ‖fourierPartialSumEval N f‖ ≤ C := by
    intro f
    obtain ⟨C, hC⟩ := h f
    exact ⟨C, fun N ↦ hC ⟨N, rfl⟩⟩
  obtain ⟨C', hC'⟩ := banach_steinhaus hpt
  exact not_bddAbove_of_tendsto_atTop tendsto_norm_fourierPartialSumEval_atTop
    ⟨C', by rintro _ ⟨N, rfl⟩; exact hC' N⟩

/-- **Failure of pointwise Fourier convergence in `C(𝕋)`**: there exists a continuous function
`f : C(UnitAddCircle, ℂ)` whose symmetric Fourier partial sums at `0` do not converge to `f 0`. -/
theorem exists_continuousMap_not_tendsto_circlePartialSum_zero :
    ∃ f : C(UnitAddCircle, ℂ),
      ¬ Tendsto (fun N ↦ circlePartialSum N f (0 : UnitAddCircle)) atTop (𝓝 (f 0)) := by
  obtain ⟨f, hf⟩ := exists_continuousMap_not_bddAbove_norm_circlePartialSum_zero
  exact ⟨f, fun hconv ↦ hf (bddAbove_range_of_tendsto_norm hconv)⟩

/-- **Failure of uniform Fourier convergence in `C(𝕋)`**: there exists a continuous function
`f : C(UnitAddCircle, ℂ)` whose symmetric Fourier partial sums do not converge uniformly to `f`. -/
theorem exists_continuousMap_not_tendstoUniformly_circlePartialSum :
    ∃ f : C(UnitAddCircle, ℂ),
      ¬ TendstoUniformly (fun N ↦ circlePartialSum N f) f atTop := by
  obtain ⟨f, hf⟩ := exists_continuousMap_not_tendsto_circlePartialSum_zero
  exact ⟨f, fun hunif ↦ hf (hunif.tendsto_at (0 : UnitAddCircle))⟩

/-- **Failure of unconditional Fourier summability in `C(𝕋)`**: there exists a continuous function
`f : C(UnitAddCircle, ℂ)` whose Fourier series does not converge unconditionally to `f` in
`C(UnitAddCircle, ℂ)`. -/
theorem exists_continuousMap_not_hasSum_fourier :
    ∃ f : C(UnitAddCircle, ℂ),
      ¬ HasSum (fun k : ℤ ↦ fourierCoeff (f : UnitAddCircle → ℂ) k • fourier k) f := by
  obtain ⟨f, hf⟩ := exists_continuousMap_not_tendsto_circlePartialSum_zero
  refine ⟨f, fun hsum ↦ hf ?_⟩
  have heval :
      HasSum (fun k : ℤ ↦ fourierCoeff (f : UnitAddCircle → ℂ) k * fourier k (0 : UnitAddCircle))
        (f 0) := by
    simpa [ContinuousMap.evalCLM_apply, smul_eq_mul] using
      (ContinuousMap.evalCLM ℂ (0 : UnitAddCircle)).hasSum hsum
  have hIcc : Tendsto (fun N : ℕ ↦ Finset.Icc (-(N : ℤ)) N) atTop atTop := by
    rw [Filter.tendsto_atTop_atTop]
    intro s
    by_cases hs : s.Nonempty
    · refine ⟨(s.image Int.natAbs).max' (hs.image _), fun N hN k hk ↦ ?_⟩
      rw [Finset.mem_Icc]
      have hle : k.natAbs ≤ N :=
        (Finset.le_max' _ _ (Finset.mem_image_of_mem _ hk)).trans hN
      omega
    · rw [Finset.not_nonempty_iff_eq_empty] at hs
      exact ⟨0, fun _ _ ↦ by simp [hs]⟩
  have hcomp := heval.comp hIcc
  refine hcomp.congr fun N ↦ ?_
  rw [Function.comp_apply, circlePartialSum_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [smul_eq_mul, mul_comm]

/-! ### 4. Failure of `L¹(𝕋)`-Norm Convergence of Fourier Series -/

/-- The `k`-th Fourier coefficient functional on `L¹(UnitAddCircle)`. -/
def fourierCoeffL1CLM (k : ℤ) :
    MeasureTheory.Lp ℂ 1 (haarAddCircle (T := 1)) →L[ℂ] ℂ :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ fourierCoeff (f : UnitAddCircle → ℂ) k
      map_add' := fun f g ↦ by
        have hfg : (⇑(f + g) : UnitAddCircle → ℂ) =ᵐ[haarAddCircle] (⇑f + ⇑g) :=
          MeasureTheory.Lp.coeFn_add f g
        rw [fourierCoeff_congr_ae hfg]
        exact congr_fun
          (fourierCoeff.add (MeasureTheory.L1.integrable_coeFn f)
            (MeasureTheory.L1.integrable_coeFn g)) k
      map_smul' := fun c f ↦ by
        have hcf : (⇑(c • f) : UnitAddCircle → ℂ) =ᵐ[haarAddCircle] (c • ⇑f) :=
          MeasureTheory.Lp.coeFn_smul c f
        rw [fourierCoeff_congr_ae hcf, fourierCoeff.const_smul, RingHom.id_apply] }
    1 fun f ↦ by
      change ‖fourierCoeff (f : UnitAddCircle → ℂ) k‖ ≤ 1 * ‖f‖
      rw [one_mul, fourierCoeff, MeasureTheory.L1.norm_eq_integral_norm]
      refine (norm_integral_le_integral_norm _).trans_eq ?_
      refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
      dsimp only
      rw [norm_smul, fourier_apply, Circle.norm_coe, one_mul]

/-- Pointwise evaluation of `AddCircle.fourierCoeffL1CLM k`. -/
@[simp, grind =]
theorem fourierCoeffL1CLM_apply (k : ℤ)
    (f : MeasureTheory.Lp ℂ 1 (haarAddCircle (T := 1))) :
    fourierCoeffL1CLM k f = fourierCoeff (f : UnitAddCircle → ℂ) k :=
  rfl

/-- The `N`-th symmetric Fourier partial-sum operator on `L¹(UnitAddCircle)`, sending
`f ↦ ∑_{k = -N}^N f̂(k) • e_k`. -/
def circlePartialSumL1CLM (N : ℕ) :
    MeasureTheory.Lp ℂ 1 (haarAddCircle (T := 1)) →L[ℂ]
      MeasureTheory.Lp ℂ 1 (haarAddCircle (T := 1)) :=
  ∑ k ∈ Finset.Icc (-(N : ℤ)) N,
    (fourierCoeffL1CLM k).smulRight (fourierLp (T := 1) 1 k)

/-- Pointwise formula for `AddCircle.circlePartialSumL1CLM N`. -/
@[simp, grind =]
theorem circlePartialSumL1CLM_apply (N : ℕ)
    (f : MeasureTheory.Lp ℂ 1 (haarAddCircle (T := 1))) :
    circlePartialSumL1CLM N f =
      ∑ k ∈ Finset.Icc (-(N : ℤ)) N,
        fourierCoeff (f : UnitAddCircle → ℂ) k • fourierLp (T := 1) 1 k := by
  simp [circlePartialSumL1CLM]

private def fejerKernelL1 (M : ℕ) : MeasureTheory.Lp ℂ 1 (haarAddCircle (T := 1)) :=
  ContinuousMap.toLp 1 haarAddCircle ℂ
    ⟨fun x : UnitAddCircle ↦ (fejerKernel M x : ℂ),
      Complex.continuous_ofReal.comp (continuous_fejerKernel M)⟩

private lemma norm_fejerKernelL1 {M : ℕ} (hM : 0 < M) : ‖fejerKernelL1 M‖ = 1 := by
  rw [MeasureTheory.L1.norm_eq_integral_norm]
  have hae : (⇑(fejerKernelL1 M) : UnitAddCircle → ℂ) =ᵐ[haarAddCircle]
      fun x : UnitAddCircle ↦ (fejerKernel M x : ℂ) :=
    ContinuousMap.coeFn_toLp haarAddCircle _
  have hcongr :
      ∫ x : UnitAddCircle, ‖fejerKernelL1 M x‖ ∂haarAddCircle =
        ∫ x : UnitAddCircle, fejerKernel M x ∂haarAddCircle := by
    refine integral_congr_ae ?_
    filter_upwards [hae] with x hx
    rw [hx, Complex.norm_real, Real.norm_of_nonneg (fejerKernel_nonneg M x)]
  rw [hcongr, AddCircle.integral_haarAddCircle, inv_one, one_smul, integral_fejerKernel hM]

private lemma fourierCoeff_fejerKernelL1 (M : ℕ) (k : ℤ) :
    fourierCoeff (fejerKernelL1 M : UnitAddCircle → ℂ) k = (bartlettWeight M k : ℂ) := by
  have hae : (⇑(fejerKernelL1 M) : UnitAddCircle → ℂ) =ᵐ[haarAddCircle]
      fun x : UnitAddCircle ↦ (fejerKernel M x : ℂ) :=
    ContinuousMap.coeFn_toLp haarAddCircle _
  rw [fourierCoeff_congr_ae hae, fourierCoeff_fejerKernel]

private lemma coeFn_finset_sum_lp {ι : Type*} (s : Finset ι)
    (g : ι → MeasureTheory.Lp ℂ 1 (haarAddCircle (T := 1))) :
    (⇑(∑ k ∈ s, g k) : UnitAddCircle → ℂ) =ᵐ[haarAddCircle]
      fun x ↦ ∑ k ∈ s, (g k : UnitAddCircle → ℂ) x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    filter_upwards [MeasureTheory.Lp.coeFn_zero ℂ 1 (haarAddCircle (T := 1))] with x hx
    rw [Finset.sum_empty, Finset.sum_empty, hx]
    rfl
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    have hadd := MeasureTheory.Lp.coeFn_add (g a) (∑ k ∈ s, g k)
    filter_upwards [hadd, ih] with x hx1 hx2
    rw [hx1, Pi.add_apply, hx2, Finset.sum_insert ha]

private lemma norm_sum_fourierLp_eq_lebesgueConstant (N : ℕ) :
    ‖∑ k ∈ Finset.Icc (-(N : ℤ)) N, fourierLp (T := 1) 1 k‖ = lebesgueConstant N := by
  have h1 := coeFn_finset_sum_lp (Finset.Icc (-(N : ℤ)) N) (fun k ↦ fourierLp (T := 1) 1 k)
  have hall : ∀ᵐ x ∂(haarAddCircle (T := 1)), ∀ k ∈ (↑(Finset.Icc (-(N : ℤ)) N) : Set ℤ),
      (fourierLp (T := 1) 1 k : UnitAddCircle → ℂ) x = fourier k x := by
    rw [ae_ball_iff (Finset.countable_toSet _)]
    intro k _
    exact coeFn_fourierLp (T := 1) 1 k
  have hsum_ae :
      (⇑(∑ k ∈ Finset.Icc (-(N : ℤ)) N, fourierLp (T := 1) 1 k) : UnitAddCircle → ℂ) =ᵐ[
        haarAddCircle]
        fun x ↦ (dirichletKernel N x : ℂ) := by
    filter_upwards [h1, hall] with x hx1 hx2
    rw [hx1, ofReal_dirichletKernel]
    exact Finset.sum_congr rfl fun k hk ↦ hx2 k hk
  rw [MeasureTheory.L1.norm_eq_integral_norm, lebesgueConstant_def]
  refine integral_congr_ae ?_
  filter_upwards [hsum_ae] with x hx
  rw [hx, Complex.norm_real, Real.norm_eq_abs]

/-- **Lebesgue-constant lower bound for `L¹` Fourier partial sums**: testing
`circlePartialSumL1CLM N` against the Fejér kernels `fejerKernel M` (`M → ∞`) shows that
`lebesgueConstant N ≤ ‖circlePartialSumL1CLM N‖`. -/
theorem lebesgueConstant_le_norm_circlePartialSumL1CLM (N : ℕ) :
    lebesgueConstant N ≤ ‖circlePartialSumL1CLM N‖ := by
  have hlim :
      Tendsto (fun M : ℕ ↦ circlePartialSumL1CLM N (fejerKernelL1 M)) atTop
        (𝓝 (∑ k ∈ Finset.Icc (-(N : ℤ)) N, fourierLp (T := 1) 1 k)) := by
    have hrew (M : ℕ) :
        circlePartialSumL1CLM N (fejerKernelL1 M) =
          ∑ k ∈ Finset.Icc (-(N : ℤ)) N,
            (bartlettWeight M k : ℂ) • fourierLp (T := 1) 1 k := by
      rw [circlePartialSumL1CLM_apply]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [fourierCoeff_fejerKernelL1]
    simp_rw [hrew]
    have hsum :
        ∀ s : Finset ℤ,
          Tendsto (fun M : ℕ ↦ ∑ k ∈ s, (bartlettWeight M k : ℂ) • fourierLp (T := 1) 1 k) atTop
            (𝓝 (∑ k ∈ s, fourierLp (T := 1) 1 k)) := by
      intro s
      classical
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        simp_rw [Finset.sum_insert ha]
        have ha_lim :
            Tendsto (fun M : ℕ ↦ (bartlettWeight M a : ℂ) • fourierLp (T := 1) 1 a) atTop
              (𝓝 (fourierLp (T := 1) 1 a)) := by
          have h1 := ((Complex.continuous_ofReal.tendsto 1).comp
            (tendsto_bartlettWeight_atTop a)).smul_const (fourierLp (T := 1) 1 a)
          simpa only [Function.comp_apply, Complex.ofReal_one, one_smul] using h1
        exact ha_lim.add ih
    exact hsum (Finset.Icc (-(N : ℤ)) N)
  have hnorm_lim :
      Tendsto (fun M : ℕ ↦ ‖circlePartialSumL1CLM N (fejerKernelL1 M)‖) atTop
        (𝓝 (lebesgueConstant N)) := by
    simpa only [norm_sum_fourierLp_eq_lebesgueConstant] using hlim.norm
  have hle : ∀ᶠ M : ℕ in atTop,
      ‖circlePartialSumL1CLM N (fejerKernelL1 M)‖ ≤ ‖circlePartialSumL1CLM N‖ := by
    filter_upwards [eventually_gt_atTop 0] with M hM
    simpa [norm_fejerKernelL1 hM] using (circlePartialSumL1CLM N).le_opNorm (fejerKernelL1 M)
  exact le_of_tendsto hnorm_lim hle

/-- The `L¹`-operator norms `‖circlePartialSumL1CLM N‖` diverge to `+∞` as `N → ∞`. -/
theorem tendsto_norm_circlePartialSumL1CLM_atTop :
    Tendsto (fun N ↦ ‖circlePartialSumL1CLM N‖) atTop atTop :=
  tendsto_atTop_mono lebesgueConstant_le_norm_circlePartialSumL1CLM tendsto_lebesgueConstant_atTop

/-- **Unboundedness of symmetric Fourier partial sums in `L¹(𝕋)`**: there exists
`f ∈ L¹(UnitAddCircle)` whose symmetric Fourier partial sums have unbounded `L¹` norms. -/
theorem exists_lp_one_not_bddAbove_norm_circlePartialSum :
    ∃ f : MeasureTheory.Lp ℂ 1 (haarAddCircle (T := 1)),
      ¬ BddAbove (Set.range fun N ↦ ‖circlePartialSumL1CLM N f‖) := by
  by_contra h
  push Not at h
  have hpt : ∀ f : MeasureTheory.Lp ℂ 1 (haarAddCircle (T := 1)),
      ∃ C, ∀ N, ‖circlePartialSumL1CLM N f‖ ≤ C := by
    intro f
    obtain ⟨C, hC⟩ := h f
    exact ⟨C, fun N ↦ hC ⟨N, rfl⟩⟩
  obtain ⟨C', hC'⟩ := banach_steinhaus hpt
  exact not_bddAbove_of_tendsto_atTop tendsto_norm_circlePartialSumL1CLM_atTop
    ⟨C', by rintro _ ⟨N, rfl⟩; exact hC' N⟩

/-- **Failure of `L¹`-norm convergence of Fourier series**: there exists `f ∈ L¹(UnitAddCircle)`
whose symmetric Fourier partial sums fail to converge to `f` in `L¹(UnitAddCircle)`. -/
theorem exists_lp_one_not_tendsto_circlePartialSum :
    ∃ f : MeasureTheory.Lp ℂ 1 (haarAddCircle (T := 1)),
      ¬ Tendsto (fun N ↦ circlePartialSumL1CLM N f) atTop (𝓝 f) := by
  obtain ⟨f, hf⟩ := exists_lp_one_not_bddAbove_norm_circlePartialSum
  exact ⟨f, fun hconv ↦ hf (bddAbove_range_of_tendsto_norm hconv)⟩

end AddCircle
