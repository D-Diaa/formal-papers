module

public import PaperLib.Analysis.NonlinearKineticDecoupling.BoltzmannApproxKernel
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Local Picard Fixed Point for the Truncated Damped Boltzmann Equation

One-dimensional shifted Duhamel equivalence, measure-preserving free-streaming phase shear,
parametric joint measurability of the damped collision operator and entropy dissipation,
exponential velocity-weight propagation, and single-step Picard fixed point on $[0, T_n]$.

## Main declarations

- `MeasureTheory.eq_add_integral_of_shifted_duhamel`
- `MeasureTheory.phaseShearEquiv`, `MeasureTheory.measurePreserving_phaseShear`,
  `MeasureTheory.integrable_phaseShear_iff`, `MeasureTheory.integral_phaseShear_eq`
- `MeasureTheory.integrable_quad_mul_exp_neg_norm`
- `MeasureTheory.dampedStepLen`, `MeasureTheory.dampedStepLen_pos`
- `MeasureTheory.measurable_dampedCollisionOp_param`,
  `MeasureTheory.measurable_dampedEntropyDissipation_param`
- `MeasureTheory.integrable_dampedCollisionOp_mul_of_quad_bound`
- `MeasureTheory.dampedPicardOp`, `MeasureTheory.dampedPicardIter`, `MeasureTheory.dampedStepSol`,
  `MeasureTheory.dampedStepSol_props`
-/

@[expose] public section

open Filter MeasureTheory Set Topology
open scoped ENNReal RealInnerProductSpace

namespace MeasureTheory

/-! ### Section 1: Shifted Duhamel Equivalence and Phase Shear -/

section ShiftedDuhamelAndShear

variable {d : ℕ}

/-- One-dimensional integration-by-parts equivalence converting a shifted exponential Duhamel
identity into the unshifted integral identity. -/
theorem eq_add_integral_of_shifted_duhamel {a b lam : ℝ} (hab : a ≤ b)
    {u q : ℝ → ℝ} (hq : IntervalIntegrable q volume a b)
    (hu_int : IntervalIntegrable u volume a b)
    (hshift : ∀ t ∈ Set.Icc a b,
      u t = Real.exp (-lam * (t - a)) * u a +
        ∫ s in a..t, Real.exp (-lam * (t - s)) * (q s + lam * u s)) :
    ∀ t ∈ Set.Icc a b, u t = u a + ∫ s in a..t, q s := by
  intro t ht
  have hat : a ≤ t := ht.1
  have ht_u : t ∈ Set.uIcc a b := Set.uIcc_of_le hab ▸ ht
  let g : ℝ → ℝ := fun r ↦ Real.exp (lam * (r - a)) * (q r + lam * u r)
  have hg_int : IntervalIntegrable g volume a t :=
    ((hq.mono_set (Set.uIcc_subset_uIcc_left ht_u)).add
      ((hu_int.mono_set (Set.uIcc_subset_uIcc_left ht_u)).const_mul lam)).continuousOn_mul
      (by fun_prop : ContinuousOn (fun r : ℝ ↦ Real.exp (lam * (r - a))) (Set.uIcc a t))
  let φ : ℝ → ℝ := fun s ↦ Real.exp (-lam * (s - a))
  let φ' : ℝ → ℝ := fun s ↦ -lam * Real.exp (-lam * (s - a))
  have hφ_deriv : ∀ s, HasDerivAt φ (φ' s) s := fun s ↦ by
    have h1 : HasDerivAt (fun x : ℝ ↦ -lam * (x - a)) (-lam) s := by
      simpa using HasDerivAt.const_mul (-lam) ((hasDerivAt_id s).sub_const a)
    simpa [φ, φ', mul_comm] using HasDerivAt.exp h1
  have hv : ∀ s ∈ Set.Icc a t,
      Real.exp (lam * (s - a)) * u s = u a + ∫ r in a..s, g r := fun s hs ↦ by
    rw [hshift s ⟨hs.1, hs.2.trans ht.2⟩, mul_add, ← mul_assoc, ← Real.exp_add,
      show lam * (s - a) + -lam * (s - a) = 0 by ring, Real.exp_zero, one_mul,
      ← intervalIntegral.integral_const_mul]
    congr 1; refine intervalIntegral.integral_congr fun r _ ↦ ?_
    dsimp only [g]; rw [← mul_assoc, ← Real.exp_add]; congr 2; ring
  let μt : Measure ℝ := volume.restrict (Set.Ioc a t)
  have hφ'_int : Integrable φ' μt :=
    ((by dsimp only [φ']; fun_prop : Continuous φ').integrableOn_Icc).mono_set
      Set.Ioc_subset_Icc_self
  have hF_int : Integrable (fun p : ℝ × ℝ ↦ if p.2 ≤ p.1 then φ' p.1 * g p.2 else 0)
      (μt.prod μt) := by
    have h1 : AEStronglyMeasurable (fun p : ℝ × ℝ ↦ φ' p.1 * g p.2) (μt.prod μt) :=
      (hφ'_int.aestronglyMeasurable.comp_fst).mul (hg_int.1.aestronglyMeasurable.comp_snd)
    have hF_ae : AEStronglyMeasurable
        (fun p : ℝ × ℝ ↦ if p.2 ≤ p.1 then φ' p.1 * g p.2 else 0) (μt.prod μt) :=
      (h1.indicator (measurableSet_le measurable_snd measurable_fst)).congr
        (Eventually.of_forall fun p ↦ by by_cases h : p.2 ≤ p.1 <;> simp [h])
    exact (hφ'_int.norm.mul_prod hg_int.1.norm).mono' hF_ae (Eventually.of_forall fun p ↦ by
      split_ifs
      · rw [norm_mul]
      · rw [norm_zero]; exact mul_nonneg (norm_nonneg _) (norm_nonneg _))
  have hLHS_fub : (∫ s, (∫ r, (if r ≤ s then φ' s * g r else 0) ∂μt) ∂μt) =
      ∫ s in Set.Ioc a t, φ' s * ∫ r in a..s, g r := by
    refine setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_
    have h1 : (∫ r in Set.Ioc a t, (if r ≤ s then φ' s * g r else 0)) =
        ∫ r in Set.Ioc a t, (Set.Ioc a s).indicator (fun r ↦ φ' s * g r) r :=
      setIntegral_congr_fun measurableSet_Ioc fun r hr ↦ by
        by_cases hrs : r ≤ s <;> simp [hrs, hr.1]
    rw [h1, setIntegral_indicator measurableSet_Ioc,
      Set.inter_eq_right.mpr (Set.Ioc_subset_Ioc_right hs.2),
      integral_const_mul, intervalIntegral.integral_of_le hs.1.le]
  have hRHS_fub : (∫ r, (∫ s, (if r ≤ s then φ' s * g r else 0) ∂μt) ∂μt) =
      ∫ r in Set.Ioc a t, (φ t - φ r) * g r := by
    refine setIntegral_congr_fun measurableSet_Ioc fun r hr ↦ ?_
    have h1 : (∫ s in Set.Ioc a t, (if r ≤ s then φ' s * g r else 0)) =
        ∫ s in Set.Ioc a t, (Set.Icc r t).indicator (fun s ↦ φ' s * g r) s :=
      setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ by
        by_cases hrs : r ≤ s <;> simp [hrs, hs.2]
    have hsub_rt : Set.Icc r t ⊆ Set.Ioc a t := fun s hs ↦ ⟨lt_of_lt_of_le hr.1 hs.1, hs.2⟩
    rw [h1, setIntegral_indicator measurableSet_Icc, Set.inter_eq_right.mpr hsub_rt,
      Measure.restrict_congr_set Ioc_ae_eq_Icc.symm, ← intervalIntegral.integral_of_le hr.2,
      intervalIntegral.integral_mul_const,
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hφ_deriv s)
        ((by dsimp only [φ']; fun_prop : Continuous φ').intervalIntegrable r t)]
  have htri : (∫ s in Set.Ioc a t, φ' s * ∫ r in a..s, g r) =
      φ t * (∫ r in a..t, g r) - ∫ r in a..t, φ r * g r := by
    rw [← hLHS_fub, (integral_prod _ hF_int).symm.trans (integral_prod_symm _ hF_int), hRHS_fub]
    have hφg_int : IntegrableOn (fun r ↦ φ r * g r) (Set.Ioc a t) volume :=
      (hg_int.continuousOn_mul (by dsimp only [φ]; fun_prop : ContinuousOn φ (Set.uIcc a t))).1
    rw [show (fun r ↦ (φ t - φ r) * g r) = fun r ↦ φ t * g r - φ r * g r by ext r; ring,
      integral_sub (hg_int.1.const_mul (φ t)) hφg_int, integral_const_mul,
      intervalIntegral.integral_of_le hat, intervalIntegral.integral_of_le hat]
  have h_eval1 : (∫ s in Set.Ioc a t, φ' s * (u a + ∫ r in a..s, g r)) =
      -(lam * ∫ s in a..t, u s) := by
    have hcongr : Set.EqOn (fun s ↦ φ' s * (u a + ∫ r in a..s, g r)) (fun s ↦ -(lam * u s))
        (Set.Ioc a t) := fun s hs ↦ by
      dsimp only; rw [← hv s (Set.Ioc_subset_Icc_self hs)]; dsimp only [φ']
      rw [show -lam * Real.exp (-lam * (s - a)) * (Real.exp (lam * (s - a)) * u s) =
          -(lam * (Real.exp (-lam * (s - a)) * Real.exp (lam * (s - a))) * u s) by ring,
        ← Real.exp_add, show -lam * (s - a) + lam * (s - a) = 0 by ring, Real.exp_zero, mul_one]
    rw [setIntegral_congr_fun measurableSet_Ioc hcongr, integral_neg, integral_const_mul,
      intervalIntegral.integral_of_le hat]
  have h_eval2 : (∫ s in Set.Ioc a t, φ' s * (u a + ∫ r in a..s, g r)) =
      (φ t - φ a) * u a + (φ t * (∫ r in a..t, g r) - ∫ r in a..t, φ r * g r) := by
    have h2_int : IntegrableOn (fun s ↦ φ' s * ∫ r in a..s, g r) (Set.Ioc a t) volume :=
      (((by dsimp only [φ']; fun_prop : Continuous φ').continuousOn.mul
        (Set.uIcc_of_le hat ▸
          intervalIntegral.continuousOn_primitive_interval' hg_int Set.left_mem_uIcc))
        |>.integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self
    have hFTC_φa : (∫ s in Set.Ioc a t, φ' s * u a) = (φ t - φ a) * u a := by
      rw [← intervalIntegral.integral_of_le hat, intervalIntegral.integral_mul_const,
        intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hφ_deriv s)
          ((by dsimp only [φ']; fun_prop : Continuous φ').intervalIntegrable a t)]
    rw [show (fun s ↦ φ' s * (u a + ∫ r in a..s, g r)) =
        fun s ↦ φ' s * u a + φ' s * ∫ r in a..s, g r by ext s; ring,
      integral_add (hφ'_int.mul_const (u a)) h2_int, hFTC_φa, htri]
  have hφg_eq : (∫ r in a..t, φ r * g r) = (∫ r in a..t, q r) + lam * ∫ r in a..t, u r := by
    have hpt : ∀ r, φ r * g r = q r + lam * u r := fun r ↦ by
      dsimp only [φ, g]; rw [← mul_assoc, ← Real.exp_add,
        show -lam * (r - a) + lam * (r - a) = 0 by ring, Real.exp_zero, one_mul]
    simp_rw [hpt]
    rw [intervalIntegral.integral_add (hq.mono_set (Set.uIcc_subset_uIcc_left ht_u))
      ((hu_int.mono_set (Set.uIcc_subset_uIcc_left ht_u)).const_mul lam),
      intervalIntegral.integral_const_mul]
  have hφt_vt : φ t * (u a + ∫ r in a..t, g r) = u t := by
    rw [← hv t (Set.right_mem_Icc.mpr hat)]; dsimp only [φ]
    rw [← mul_assoc, ← Real.exp_add, show -lam * (t - a) + lam * (t - a) = 0 by ring,
      Real.exp_zero, one_mul]
  have hφa : φ a = 1 := by simp [φ]
  rw [hφg_eq, hφa] at h_eval2; linarith [h_eval1, h_eval2, hφt_vt]

/-- Free-streaming phase-space shear $(x, v) \mapsto (x + t v, v)$. -/
def phaseShearEquiv (d : ℕ) (t : ℝ) :
    (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ≃ₜ
      (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) where
  toFun p := (p.1 + t • p.2, p.2)
  invFun p := (p.1 - t • p.2, p.2)
  left_inv p := by ext <;> simp
  right_inv p := by ext <;> simp
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- Evaluation of `phaseShearEquiv`. -/
@[simp]
lemma phaseShearEquiv_apply (d : ℕ) (t : ℝ)
    (p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :
    phaseShearEquiv d t p = (p.1 + t • p.2, p.2) := rfl

/-- Evaluation of the inverse of `phaseShearEquiv`. -/
@[simp]
lemma phaseShearEquiv_symm_apply (d : ℕ) (t : ℝ)
    (p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :
    (phaseShearEquiv d t).symm p = (p.1 - t • p.2, p.2) := rfl

/-- Lebesgue volume invariance of the free-streaming shear `phaseShearEquiv`. -/
lemma measurePreserving_phaseShear (t : ℝ) :
    MeasurePreserving (phaseShearEquiv d t) volume volume := by
  have hmeas : Measurable (phaseShearEquiv d t) := (phaseShearEquiv d t).continuous.measurable
  refine ⟨hmeas, Measure.ext fun s hs ↦ ?_⟩
  rw [Measure.map_apply hmeas hs, Measure.volume_eq_prod, Measure.prod_apply_symm (hmeas hs),
    Measure.prod_apply_symm hs]
  refine lintegral_congr fun v ↦ ?_
  have hpre : (fun x : EuclideanSpace ℝ (Fin d) ↦ (x, v)) ⁻¹' ((phaseShearEquiv d t) ⁻¹' s) =
      (fun x ↦ x + t • v) ⁻¹' ((fun x ↦ (x, v)) ⁻¹' s) := rfl
  rw [hpre, measure_preimage_add_right]

/-- Integrability invariance under the free-streaming shear $(x, v) \mapsto (x + t v, v)$. -/
lemma integrable_phaseShear_iff {E : Type*} [NormedAddCommGroup E] (t : ℝ)
    (F : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → E) :
    Integrable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      F (p.1 + t • p.2, p.2)) volume ↔ Integrable F volume :=
  (measurePreserving_phaseShear t).integrable_comp_emb
    (phaseShearEquiv d t).measurableEmbedding

/-- Integral invariance under the free-streaming shear $(x, v) \mapsto (x + t v, v)$. -/
lemma integral_phaseShear_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (t : ℝ)
    (F : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → E) :
    (∫ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d), F (p.1 + t • p.2, p.2)) =
      ∫ p, F p :=
  (measurePreserving_phaseShear t).integral_comp (phaseShearEquiv d t).measurableEmbedding F

/-- Integrability of $(1 + \lVert v \rVert^2) e^{-\lVert v \rVert}$ on $\mathbb{R}^d$. -/
lemma integrable_quad_mul_exp_neg_norm (d : ℕ) :
    Integrable (fun v : EuclideanSpace ℝ (Fin d) ↦ (1 + ‖v‖ ^ 2) * Real.exp (-‖v‖)) volume := by
  have hlt : (Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) : ℝ) < (d : ℝ) + 1 := by
    rw [finrank_euclideanSpace_fin]; linarith
  have hbase : Integrable (fun v : EuclideanSpace ℝ (Fin d) ↦
      (1 + ‖v‖) ^ (-((d : ℝ) + 1))) volume := _root_.integrable_one_add_norm hlt
  set C : ℝ := ((d + 3).factorial : ℝ) * Real.exp 1
  refine (hbase.const_mul C).mono'
    ((by fun_prop : Continuous (fun v : EuclideanSpace ℝ (Fin d) ↦
      (1 + ‖v‖ ^ 2) * Real.exp (-‖v‖))).aestronglyMeasurable)
    (Eventually.of_forall fun v ↦ ?_)
  rw [Real.norm_of_nonneg (by positivity)]
  have h1 : 0 < 1 + ‖v‖ := by positivity
  have hpow : (1 + ‖v‖) ^ (d + 3) / ((d + 3).factorial : ℝ) ≤ Real.exp (1 + ‖v‖) :=
    Real.pow_div_factorial_le_exp (1 + ‖v‖) h1.le (d + 3)
  have hfac : (0 : ℝ) < ((d + 3).factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  have hmul : (1 + ‖v‖) ^ (d + 3) * Real.exp (-‖v‖) ≤ C := by
    have h2 : (1 + ‖v‖) ^ (d + 3) ≤ ((d + 3).factorial : ℝ) * Real.exp (1 + ‖v‖) := by
      rw [mul_comm]; exact (div_le_iff₀ hfac).mp hpow
    calc (1 + ‖v‖) ^ (d + 3) * Real.exp (-‖v‖)
        ≤ (((d + 3).factorial : ℝ) * Real.exp (1 + ‖v‖)) * Real.exp (-‖v‖) :=
          mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le
      _ = ((d + 3).factorial : ℝ) * Real.exp (1 + ‖v‖ + -‖v‖) := by rw [mul_assoc, ← Real.exp_add]
      _ = C := by simp [C]
  have hrpow : (1 + ‖v‖) ^ (2 : ℕ) * (1 + ‖v‖) ^ ((d : ℝ) + 1) = (1 + ‖v‖) ^ (d + 3) := by
    rw [show ((d : ℝ) + 1) = ((d + 1 : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast, ← pow_add]
    congr 1; omega
  have hsq : 1 + ‖v‖ ^ 2 ≤ (1 + ‖v‖) ^ 2 := by nlinarith [norm_nonneg v]
  have hpos_r : 0 < (1 + ‖v‖) ^ ((d : ℝ) + 1) := Real.rpow_pos_of_pos h1 _
  rw [Real.rpow_neg h1.le, ← div_eq_mul_inv, le_div_iff₀ hpos_r]
  calc (1 + ‖v‖ ^ 2) * Real.exp (-‖v‖) * (1 + ‖v‖) ^ ((d : ℝ) + 1)
      ≤ (1 + ‖v‖) ^ 2 * Real.exp (-‖v‖) * (1 + ‖v‖) ^ ((d : ℝ) + 1) := by gcongr
    _ = (1 + ‖v‖) ^ (d + 3) * Real.exp (-‖v‖) := by rw [← hrpow]; ring
    _ ≤ C := hmul

end ShiftedDuhamelAndShear

/-! ### Section 2: Parametric Measurability, Gain Bounds, and Local Picard Fixed Point -/

section LocalPicard

variable {d : ℕ}

/-- Uniform Picard time-step length $T_n = \bigl(16 \lambda_n (e^{n+1} + 1) + 1\bigr)^{-1}$. -/
noncomputable def dampedStepLen (d n : ℕ) : ℝ :=
  (16 * dampedRateConst d n * (Real.exp ((n : ℝ) + 1) + 1) + 1)⁻¹

/-- Definitional unfolding of `dampedStepLen`. -/
lemma dampedStepLen_def (d n : ℕ) :
    dampedStepLen d n = (16 * dampedRateConst d n * (Real.exp ((n : ℝ) + 1) + 1) + 1)⁻¹ := rfl

/-- Strict positivity of the Picard time-step length `dampedStepLen`. -/
lemma dampedStepLen_pos (d n : ℕ) : 0 < dampedStepLen d n := by
  have := dampedRateConst_nonneg d n; dsimp only [dampedStepLen]; positivity

private lemma dampedRateConst_mul_stepLen_le (d n : ℕ) :
    dampedRateConst d n * (Real.exp ((n : ℝ) + 1) + 1) * dampedStepLen d n ≤ 1 / 16 ∧
      9 * dampedRateConst d n * dampedStepLen d n ≤ 1 / 2 := by
  set lam := dampedRateConst d n
  set E := Real.exp ((n : ℝ) + 1) + 1
  set D := 16 * lam * E + 1
  have hlam : 0 ≤ lam := dampedRateConst_nonneg d n
  have hE2 : 2 ≤ E := by linarith [Real.one_le_exp (show (0 : ℝ) ≤ (n : ℝ) + 1 by positivity)]
  have hD : 0 < D := by dsimp only [D]; nlinarith
  rw [show dampedStepLen d n = D⁻¹ from rfl]
  constructor <;> (rw [← div_eq_mul_inv, div_le_iff₀ hD]; dsimp only [D]; nlinarith)

/-- Joint measurability of parametric damped gain, loss frequency, and collision operators. -/
lemma measurable_dampedCollisionOp_param
    {B : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hB : Measurable (Function.uncurry B)) (n : ℕ)
    {u : ℝ × (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) → ℝ} (hu : Measurable u) :
    Measurable (fun q : ℝ × (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ↦
      dampedCollisionGainOp B n (fun w ↦ u (q.1, (q.2.1, w))) q.2.2) ∧
    Measurable (fun q : ℝ × (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ↦
      dampedCollisionLossFreq B n (fun w ↦ u (q.1, (q.2.1, w))) q.2.2) ∧
    Measurable (fun q : ℝ × (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ↦
      dampedCollisionOp B n (fun w ↦ u (q.1, (q.2.1, w))) q.2.2) := by
  have hmK : Measurable (fun p : ((ℝ × (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))) ×
      EuclideanSpace ℝ (Fin d)) × EuclideanSpace ℝ (Fin d) ↦
      truncBoltzmannKernel B n (p.1.1.2.2 - p.1.2) p.2) :=
    measurable_truncBoltzmannKernel_comp hB n
      (by fun_prop : Continuous (fun p : ((ℝ × (EuclideanSpace ℝ (Fin d) ×
        EuclideanSpace ℝ (Fin d))) × EuclideanSpace ℝ (Fin d)) × EuclideanSpace ℝ (Fin d) ↦
        p.1.1.2.2 - p.1.2)).measurable measurable_snd
  have hm1 : Measurable (fun p : ((ℝ × (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))) ×
      EuclideanSpace ℝ (Fin d)) × EuclideanSpace ℝ (Fin d) ↦
      u (p.1.1.1, (p.1.1.2.1, elasticPostVel p.1.1.2.2 p.1.2 p.2))) :=
    hu.comp (by simp only [elasticPostVel_apply]; exact (by fun_prop : Continuous _).measurable)
  have hm2 : Measurable (fun p : ((ℝ × (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))) ×
      EuclideanSpace ℝ (Fin d)) × EuclideanSpace ℝ (Fin d) ↦
      u (p.1.1.1, (p.1.1.2.1, elasticPostVelStar p.1.1.2.2 p.1.2 p.2))) :=
    hu.comp (by simp only [elasticPostVelStar_apply]; exact (by fun_prop : Continuous _).measurable)
  have hmv : Measurable (fun p : ((ℝ × (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))) ×
      EuclideanSpace ℝ (Fin d)) × EuclideanSpace ℝ (Fin d) ↦
      u (p.1.1.1, (p.1.1.2.1, p.1.1.2.2))) := hu.comp measurable_fst.fst
  have hmvs : Measurable (fun p : ((ℝ × (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))) ×
      EuclideanSpace ℝ (Fin d)) × EuclideanSpace ℝ (Fin d) ↦
      u (p.1.1.1, (p.1.1.2.1, p.1.2))) := hu.comp (by fun_prop : Continuous _).measurable
  have hmD : Measurable (fun p : ((ℝ × (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))) ×
      EuclideanSpace ℝ (Fin d)) × EuclideanSpace ℝ (Fin d) ↦
      dampedCollisionDenom n
        (u (p.1.1.1, (p.1.1.2.1, elasticPostVel p.1.1.2.2 p.1.2 p.2)))
        (u (p.1.1.1, (p.1.1.2.1, elasticPostVelStar p.1.1.2.2 p.1.2 p.2)))
        (u (p.1.1.1, (p.1.1.2.1, p.1.1.2.2))) (u (p.1.1.1, (p.1.1.2.1, p.1.2)))) := by
    simp only [dampedCollisionDenom_apply]
    exact measurable_const.add (measurable_const.mul
      (((((hm1.add hm2).add hmv).add hmvs).add (hm1.mul hm2)).add (hmv.mul hmvs)))
  have hGain : Measurable (fun q : ℝ × (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ↦
      dampedCollisionGainOp B n (fun w ↦ u (q.1, (q.2.1, w))) q.2.2) :=
    ((StronglyMeasurable.integral_prod_right (ν := volume)
      (((hmK.mul (hm1.mul hm2)).div hmD).stronglyMeasurable.integral_prod_right
        (ν := sphereSurfaceMeasure d)))).measurable
  have hLoss : Measurable (fun q : ℝ × (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ↦
      dampedCollisionLossFreq B n (fun w ↦ u (q.1, (q.2.1, w))) q.2.2) :=
    ((StronglyMeasurable.integral_prod_right (ν := volume)
      (((hmK.mul hmvs).div hmD).stronglyMeasurable.integral_prod_right
        (ν := sphereSurfaceMeasure d)))).measurable
  exact ⟨hGain, hLoss, hGain.sub (hu.mul hLoss)⟩

/-- Joint measurability of the parametric damped entropy dissipation functional. -/
lemma measurable_dampedEntropyDissipation_param
    {B : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hB : Measurable (Function.uncurry B)) (n : ℕ)
    {u : ℝ × (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) → ℝ} (hu : Measurable u) :
    Measurable (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦
      dampedEntropyDissipation B n (fun w ↦ u (q.1, (q.2, w)))) := by
  have hmK : Measurable (fun p : ((ℝ × EuclideanSpace ℝ (Fin d)) ×
      (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))) × EuclideanSpace ℝ (Fin d) ↦
      truncBoltzmannKernel B n (p.1.2.1 - p.1.2.2) p.2) :=
    measurable_truncBoltzmannKernel_comp hB n
      (by fun_prop : Continuous (fun p : ((ℝ × EuclideanSpace ℝ (Fin d)) ×
        (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))) × EuclideanSpace ℝ (Fin d) ↦
        p.1.2.1 - p.1.2.2)).measurable measurable_snd
  have hm1 : Measurable (fun p : ((ℝ × EuclideanSpace ℝ (Fin d)) ×
      (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))) × EuclideanSpace ℝ (Fin d) ↦
      u (p.1.1.1, (p.1.1.2, elasticPostVel p.1.2.1 p.1.2.2 p.2))) :=
    hu.comp (by simp only [elasticPostVel_apply]; exact (by fun_prop : Continuous _).measurable)
  have hm2 : Measurable (fun p : ((ℝ × EuclideanSpace ℝ (Fin d)) ×
      (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))) × EuclideanSpace ℝ (Fin d) ↦
      u (p.1.1.1, (p.1.1.2, elasticPostVelStar p.1.2.1 p.1.2.2 p.2))) :=
    hu.comp (by simp only [elasticPostVelStar_apply]; exact (by fun_prop : Continuous _).measurable)
  have hmv : Measurable (fun p : ((ℝ × EuclideanSpace ℝ (Fin d)) ×
      (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))) × EuclideanSpace ℝ (Fin d) ↦
      u (p.1.1.1, (p.1.1.2, p.1.2.1))) := hu.comp (by fun_prop : Continuous _).measurable
  have hmvs : Measurable (fun p : ((ℝ × EuclideanSpace ℝ (Fin d)) ×
      (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))) × EuclideanSpace ℝ (Fin d) ↦
      u (p.1.1.1, (p.1.1.2, p.1.2.2))) := hu.comp (by fun_prop : Continuous _).measurable
  have hmD : Measurable (fun p : ((ℝ × EuclideanSpace ℝ (Fin d)) ×
      (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))) × EuclideanSpace ℝ (Fin d) ↦
      dampedCollisionDenom n (u (p.1.1.1, (p.1.1.2, elasticPostVel p.1.2.1 p.1.2.2 p.2)))
        (u (p.1.1.1, (p.1.1.2, elasticPostVelStar p.1.2.1 p.1.2.2 p.2)))
        (u (p.1.1.1, (p.1.1.2, p.1.2.1))) (u (p.1.1.1, (p.1.1.2, p.1.2.2)))) := by
    simp only [dampedCollisionDenom_apply]
    exact measurable_const.add (measurable_const.mul
      (((((hm1.add hm2).add hmv).add hmvs).add (hm1.mul hm2)).add (hmv.mul hmvs)))
  have hmF : Measurable (Function.uncurry (fun (p : (ℝ × EuclideanSpace ℝ (Fin d)) ×
      (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))) (ω : EuclideanSpace ℝ (Fin d)) ↦
      dampedEntropyDissipationIntegrand B n (fun w ↦ u (p.1.1, (p.1.2, w))) (p.2, ω))) := by
    simp only [dampedEntropyDissipationIntegrand_apply]
    exact ((hmK.div hmD).mul ((hm1.mul hm2).sub (hmv.mul hmvs))).mul
      (((hm1.mul hm2).div (hmv.mul hmvs)).log)
  simp_rw [dampedEntropyDissipation_def]
  exact measurable_const.mul (StronglyMeasurable.integral_prod_right (ν := volume)
    (hmF.stronglyMeasurable.integral_prod_right (ν := sphereSurfaceMeasure d))).measurable

/-- Velocity-space integrability of `dampedCollisionGainOp * φ`, `dampedCollisionLossOp * φ`,
and `dampedCollisionOp * φ` under a quadratic-weight bound. -/
lemma integrable_dampedCollisionOp_mul_of_quad_bound
    {B : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hB : IsBoltzmannCollisionKernel B) (n : ℕ)
    {g φ : EuclideanSpace ℝ (Fin d) → ℝ} (hg : Measurable g) (hg_nn : ∀ v, 0 ≤ g v)
    (hφ : Measurable φ) (hg_quad : Integrable (fun v ↦ (1 + ‖v‖ ^ 2) * g v) volume)
    {A : ℝ} (hA : 0 ≤ A) (hφ_le : ∀ v, |φ v| ≤ A * (1 + ‖v‖ ^ 2)) :
    Integrable (fun v ↦ dampedCollisionGainOp B n g v * φ v) volume ∧
    Integrable (fun v ↦ dampedCollisionLossOp B n g v * φ v) volume ∧
    Integrable (fun v ↦ dampedCollisionOp B n g v * φ v) volume := by
  obtain ⟨hG, hL⟩ := integrable_dampedGainAndLoss_of_quad_bound hB n hg hg_nn hφ hg_quad hA hφ_le
  have hGp : Integrable (fun v ↦ dampedCollisionGainOp B n g v * φ v) volume :=
    hG.integral_prod_left.integral_prod_left.congr (Eventually.of_forall fun v ↦ by
      dsimp only
      rw [dampedCollisionGainOp_apply, ← integral_mul_const]
      exact integral_congr_ae (Eventually.of_forall fun _ ↦ by
        simp only [dampedGainIntegrand_apply]; exact integral_mul_const (φ v) _))
  have hLp : Integrable (fun v ↦ dampedCollisionLossOp B n g v * φ v) volume :=
    hL.integral_prod_left.integral_prod_left.congr (Eventually.of_forall fun v ↦ by
      dsimp only
      rw [dampedCollisionLossOp_eq_integral, ← integral_mul_const]
      exact integral_congr_ae (Eventually.of_forall fun _ ↦ by
        simp only [dampedLossIntegrand_apply]; exact integral_mul_const (φ v) _))
  exact ⟨hGp, hLp, (hGp.sub hLp).congr (Eventually.of_forall fun v ↦ by
    dsimp only [Pi.sub_apply]; rw [dampedCollisionOp_apply, sub_mul])⟩

private lemma dampedCollisionGainOp_le_exp_neg_norm
    {B : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hB : IsBoltzmannCollisionKernel B) (n : ℕ)
    {g : EuclideanSpace ℝ (Fin d) → ℝ} (hg : Measurable g) (hg_nn : ∀ v, 0 ≤ g v)
    {M : ℝ} (hM_nn : 0 ≤ M) (hM : ∀ v, g v ≤ M * Real.exp (-‖v‖))
    (v : EuclideanSpace ℝ (Fin d)) :
    dampedCollisionGainOp B n g v ≤
      dampedRateConst d n * Real.exp ((n : ℝ) + 1) * M * Real.exp (-‖v‖) := by
  have hK := integrable_truncKernel_prod hB n v
  set R : ℝ := (n : ℝ) + 1
  set C : ℝ := R * Real.exp R * M * Real.exp (-‖v‖)
  have hC_nn : 0 ≤ C := by positivity
  have hmK := measurable_truncBoltzmannKernel_comp hB.measurable n
    (measurable_const (a := v) |>.sub measurable_fst) measurable_snd
  have hc1 : Continuous (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      elasticPostVel v p.1 p.2) := by simp only [elasticPostVel_apply]; fun_prop
  have hc2 : Continuous (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      elasticPostVelStar v p.1 p.2) := by simp only [elasticPostVelStar_apply]; fun_prop
  have hm1 := hg.comp hc1.measurable
  have hm2 := hg.comp hc2.measurable
  have hmvs : Measurable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦ g p.1) :=
    hg.comp measurable_fst
  have hmD : Measurable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      dampedCollisionDenom n (g (elasticPostVel v p.1 p.2))
        (g (elasticPostVelStar v p.1 p.2)) (g v) (g p.1)) := by
    simp only [dampedCollisionDenom_apply]
    exact measurable_const.add (measurable_const.mul
      (((((hm1.add hm2).add measurable_const).add hmvs).add (hm1.mul hm2)).add
        (measurable_const.mul hmvs)))
  have hG : Integrable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      truncBoltzmannKernel B n (v - p.1) p.2 *
        (g (elasticPostVel v p.1 p.2) * g (elasticPostVelStar v p.1 p.2)) /
        dampedCollisionDenom n (g (elasticPostVel v p.1 p.2))
          (g (elasticPostVelStar v p.1 p.2)) (g v) (g p.1))
      (volume.prod (sphereSurfaceMeasure d)) :=
    (hK.1.const_mul R).mono' ((hmK.mul (hm1.mul hm2)).div hmD).aestronglyMeasurable
      (Eventually.of_forall fun p ↦ by
        have hD := dampedCollisionDenom_pos n (hg_nn (elasticPostVel v p.1 p.2))
          (hg_nn (elasticPostVelStar v p.1 p.2)) (hg_nn v) (hg_nn p.1)
        rw [Real.norm_of_nonneg (div_nonneg
          (mul_nonneg (truncBoltzmannKernel_nonneg hB.nonneg n _ _)
            (mul_nonneg (hg_nn _) (hg_nn _))) hD.le), mul_div_assoc, mul_comm R]
        exact mul_le_mul_of_nonneg_left
          (prod_div_dampedCollisionDenom_le n (hg_nn _) (hg_nn _) (hg_nn _) (hg_nn _))
          (truncBoltzmannKernel_nonneg hB.nonneg n _ _))
  rw [dampedCollisionGainOp_apply, ← integral_prod _ hG, dampedRateConst_def]
  have hae : ∀ᵐ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)
      ∂(volume.prod (sphereSurfaceMeasure d)),
      truncBoltzmannKernel B n (v - p.1) p.2 *
        (g (elasticPostVel v p.1 p.2) * g (elasticPostVelStar v p.1 p.2)) /
        dampedCollisionDenom n (g (elasticPostVel v p.1 p.2))
          (g (elasticPostVelStar v p.1 p.2)) (g v) (g p.1) ≤
      C * truncBoltzmannKernel B n (v - p.1) p.2 := by
    filter_upwards [QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_snd
      (ae_norm_eq_one_sphereSurfaceMeasure (d := d))] with p hω
    by_cases hR : ‖v - p.1‖ ≤ R
    · have hdist : ‖v - elasticPostVel v p.1 p.2‖ ≤ R :=
        (norm_sub_elasticPostVel_le v p.1 hω).trans hR
      have hnv : ‖v‖ - R ≤ ‖elasticPostVel v p.1 p.2‖ := by
        have := norm_add_le (elasticPostVel v p.1 p.2) (v - elasticPostVel v p.1 p.2)
        rw [add_sub_cancel] at this; linarith
      have hexp : Real.exp (-‖elasticPostVel v p.1 p.2‖) ≤ Real.exp R * Real.exp (-‖v‖) := by
        rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith)
      have hg1 : g (elasticPostVel v p.1 p.2) ≤ Real.exp R * M * Real.exp (-‖v‖) :=
        (hM _).trans (by
          calc M * Real.exp (-‖elasticPostVel v p.1 p.2‖)
              ≤ M * (Real.exp R * Real.exp (-‖v‖)) := mul_le_mul_of_nonneg_left hexp hM_nn
            _ = Real.exp R * M * Real.exp (-‖v‖) := by ring)
      have hfrac : g (elasticPostVelStar v p.1 p.2) /
          dampedCollisionDenom n (g (elasticPostVel v p.1 p.2))
            (g (elasticPostVelStar v p.1 p.2)) (g v) (g p.1) ≤ R :=
        div_dampedCollisionDenom_le_of_le n (hg_nn _) (hg_nn _) (hg_nn _) (hg_nn _)
          (by nlinarith [hg_nn (elasticPostVel v p.1 p.2), hg_nn (elasticPostVelStar v p.1 p.2),
            hg_nn v, hg_nn p.1])
      rw [show truncBoltzmannKernel B n (v - p.1) p.2 *
            (g (elasticPostVel v p.1 p.2) * g (elasticPostVelStar v p.1 p.2)) /
            dampedCollisionDenom n (g (elasticPostVel v p.1 p.2))
              (g (elasticPostVelStar v p.1 p.2)) (g v) (g p.1) =
          (g (elasticPostVelStar v p.1 p.2) /
            dampedCollisionDenom n (g (elasticPostVel v p.1 p.2))
              (g (elasticPostVelStar v p.1 p.2)) (g v) (g p.1)) *
          g (elasticPostVel v p.1 p.2) * truncBoltzmannKernel B n (v - p.1) p.2 by ring]
      have hmul : (g (elasticPostVelStar v p.1 p.2) /
            dampedCollisionDenom n (g (elasticPostVel v p.1 p.2))
              (g (elasticPostVelStar v p.1 p.2)) (g v) (g p.1)) *
          g (elasticPostVel v p.1 p.2) ≤ C := by
        dsimp only [C]
        calc _ ≤ R * (Real.exp R * M * Real.exp (-‖v‖)) :=
              mul_le_mul hfrac hg1 (hg_nn _) (by positivity)
          _ = R * Real.exp R * M * Real.exp (-‖v‖) := by ring
      exact mul_le_mul_of_nonneg_right hmul (truncBoltzmannKernel_nonneg hB.nonneg n _ _)
    · rw [truncBoltzmannKernel_eq_zero_of_gt (not_le.mp hR), zero_mul, zero_div, mul_zero]
  calc (∫ p, _ ∂(volume.prod (sphereSurfaceMeasure d)))
      ≤ ∫ p, C * truncBoltzmannKernel B n (v - p.1) p.2
          ∂(volume.prod (sphereSurfaceMeasure d)) := integral_mono_ae hG (hK.1.const_mul C) hae
    _ = C * ∫ p, truncBoltzmannKernel B n (v - p.1) p.2
          ∂(volume.prod (sphereSurfaceMeasure d)) := integral_const_mul _ _
    _ ≤ C * dampedKernelConst d n := mul_le_mul_of_nonneg_left hK.2 hC_nn
    _ = ((n : ℝ) + 1) * dampedKernelConst d n * Real.exp ((n : ℝ) + 1) * M * Real.exp (-‖v‖) := by
        dsimp only [C, R]; ring

/-- Shifted damped Picard operator on $[0, T_n]$. -/
noncomputable def dampedPicardOp
    (B : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ) (n : ℕ)
    (g₀ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (u : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (t : ℝ) (x v : EuclideanSpace ℝ (Fin d)) : ℝ :=
  let τ := min (max t 0) (dampedStepLen d n)
  let lam := dampedRateConst d n
  Real.exp (-lam * τ) * g₀ (x - τ • v) v +
    ∫ s in (0 : ℝ)..τ, Real.exp (-lam * (τ - s)) *
      (dampedCollisionOp B n (u s (x - (τ - s) • v)) v + lam * u s (x - (τ - s) • v) v)

/-- Definitional unfolding of `dampedPicardOp`. -/
lemma dampedPicardOp_apply
    (B : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ) (n : ℕ)
    (g₀ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (u : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (t : ℝ) (x v : EuclideanSpace ℝ (Fin d)) :
    dampedPicardOp B n g₀ u t x v =
      let τ := min (max t 0) (dampedStepLen d n)
      let lam := dampedRateConst d n
      Real.exp (-lam * τ) * g₀ (x - τ • v) v +
        ∫ s in (0 : ℝ)..τ, Real.exp (-lam * (τ - s)) *
          (dampedCollisionOp B n (u s (x - (τ - s) • v)) v + lam * u s (x - (τ - s) • v) v) :=
  rfl

/-- Shifted damped Picard iterates on $[0, T_n]$. -/
noncomputable def dampedPicardIter
    (B : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ) (n : ℕ)
    (g₀ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ) :
    ℕ → ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ
  | 0, t, x, v =>
      let τ := min (max t 0) (dampedStepLen d n)
      Real.exp (-dampedRateConst d n * τ) * g₀ (x - τ • v) v
  | k + 1, t, x, v => dampedPicardOp B n g₀ (dampedPicardIter B n g₀ k) t x v

/-- Base iterate of `dampedPicardIter`. -/
lemma dampedPicardIter_zero
    (B : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ) (n : ℕ)
    (g₀ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (t : ℝ) (x v : EuclideanSpace ℝ (Fin d)) :
    dampedPicardIter B n g₀ 0 t x v =
      let τ := min (max t 0) (dampedStepLen d n)
      Real.exp (-dampedRateConst d n * τ) * g₀ (x - τ • v) v := rfl

/-- Successor step of `dampedPicardIter`. -/
lemma dampedPicardIter_succ
    (B : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ) (n : ℕ)
    (g₀ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (k : ℕ) (t : ℝ) (x v : EuclideanSpace ℝ (Fin d)) :
    dampedPicardIter B n g₀ (k + 1) t x v =
      dampedPicardOp B n g₀ (dampedPicardIter B n g₀ k) t x v := rfl

/-- Single-step mild solution on $[0, T_n]$ obtained as the uniform limit of shifted Picard
iterates. -/
noncomputable def dampedStepSol
    (B : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ) (n : ℕ)
    (g₀ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (t : ℝ) (x v : EuclideanSpace ℝ (Fin d)) : ℝ :=
  limUnder atTop (fun k ↦ dampedPicardIter B n g₀ k t x v)

/-- Definitional unfolding of `dampedStepSol`. -/
lemma dampedStepSol_apply
    (B : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ) (n : ℕ)
    (g₀ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (t : ℝ) (x v : EuclideanSpace ℝ (Fin d)) :
    dampedStepSol B n g₀ t x v =
      limUnder atTop (fun k ↦ dampedPicardIter B n g₀ k t x v) := rfl

private lemma dampedPicardStep_preserves
    {B : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hB : IsBoltzmannCollisionKernel B) (n : ℕ)
    {g₀ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hg₀_meas : Measurable (Function.uncurry g₀))
    (hg₀_nn : ∀ x v, 0 ≤ g₀ x v)
    {M₀ : ℝ} (hM₀_nn : 0 ≤ M₀) (hg₀_hi : ∀ x v, g₀ x v ≤ M₀ * Real.exp (-‖v‖))
    (hg₀_quad : Integrable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      (1 + ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2) * g₀ p.1 p.2) volume)
    {u : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hu_meas : Measurable (fun q : ℝ × (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ↦
      u q.1 q.2.1 q.2.2))
    (hu_nn : ∀ t x v, 0 ≤ u t x v)
    (hu_hi : ∀ t x v, u t x v ≤ 2 * M₀ * Real.exp (-‖v‖))
    (hu_quad : ∀ t ∈ Set.Icc (0 : ℝ) (dampedStepLen d n),
      Integrable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        (1 + ‖p.1 - t • p.2‖ ^ 2 + ‖p.2‖ ^ 2) * u t p.1 p.2) volume ∧
      (∫ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
        (1 + ‖p.1 - t • p.2‖ ^ 2 + ‖p.2‖ ^ 2) * u t p.1 p.2) ≤
        ∫ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
          (1 + ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2) * g₀ p.1 p.2) :
    Measurable (fun q : ℝ × (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ↦
      dampedPicardOp B n g₀ u q.1 q.2.1 q.2.2) ∧
    (∀ t x v,
      Real.exp (-dampedRateConst d n * min (max t 0) (dampedStepLen d n)) *
        g₀ (x - min (max t 0) (dampedStepLen d n) • v) v ≤
        dampedPicardOp B n g₀ u t x v) ∧
    (∀ t x v, dampedPicardOp B n g₀ u t x v ≤ 2 * M₀ * Real.exp (-‖v‖)) ∧
    (∀ t ∈ Set.Icc (0 : ℝ) (dampedStepLen d n),
      Integrable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        (1 + ‖p.1 - t • p.2‖ ^ 2 + ‖p.2‖ ^ 2) * dampedPicardOp B n g₀ u t p.1 p.2) volume ∧
      (∫ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
        (1 + ‖p.1 - t • p.2‖ ^ 2 + ‖p.2‖ ^ 2) * dampedPicardOp B n g₀ u t p.1 p.2) ≤
        ∫ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
          (1 + ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2) * g₀ p.1 p.2) := by
  set lam := dampedRateConst d n
  set T := dampedStepLen d n
  set E₀ := ∫ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
      (1 + ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2) * g₀ p.1 p.2
  have hlam : 0 ≤ lam := dampedRateConst_nonneg d n
  have hT : 0 < T := dampedStepLen_pos d n
  have hE₀_nn : 0 ≤ E₀ := integral_nonneg fun p ↦ mul_nonneg (by positivity) (hg₀_nn p.1 p.2)
  have hQ_meas := (measurable_dampedCollisionOp_param hB.measurable n hu_meas).2.2
  let τf : ℝ → ℝ := fun t ↦ min (max t 0) T
  have hτ_cont : Continuous τf := by dsimp only [τf]; fun_prop
  have hτ_mem : ∀ t, τf t ∈ Set.Icc 0 T := fun t ↦
    ⟨le_min (le_max_right t 0) hT.le, min_le_right _ _⟩
  have hshift_nn : ∀ s y v, 0 ≤ dampedCollisionOp B n (u s y) v + lam * u s y v := fun s y v ↦ by
    have hsu_m : Measurable (u s y) := hu_meas.comp
      (measurable_const.prodMk (measurable_const.prodMk measurable_id))
    rw [dampedCollisionOp_apply, dampedCollisionLossOp_apply]
    have h1 := dampedCollisionGainOp_nonneg hB.nonneg n (hu_nn s y) v
    have h2 := dampedCollisionLossFreq_le hB n hsu_m (hu_nn s y) v
    nlinarith [hu_nn s y v]
  have hshift_hi : ∀ s y v, dampedCollisionOp B n (u s y) v + lam * u s y v ≤
      lam * (Real.exp ((n : ℝ) + 1) + 1) * (2 * M₀) * Real.exp (-‖v‖) := fun s y v ↦ by
    have hsu_m : Measurable (u s y) := hu_meas.comp
      (measurable_const.prodMk (measurable_const.prodMk measurable_id))
    rw [dampedCollisionOp_apply, dampedCollisionLossOp_apply]
    have h1 := dampedCollisionGainOp_le_exp_neg_norm hB n hsu_m (hu_nn s y)
      (by positivity) (hu_hi s y) v
    have h2 : 0 ≤ u s y v * dampedCollisionLossFreq B n (u s y) v :=
      mul_nonneg (hu_nn s y v) (dampedCollisionLossFreq_nonneg hB.nonneg n (hu_nn s y) v)
    have h3 := hu_hi s y v
    nlinarith [Real.exp_pos (-‖v‖)]
  have hPhi_meas : Measurable (fun q : ℝ × (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ↦
      dampedPicardOp B n g₀ u q.1 q.2.1 q.2.2) := by
    have h1 : Measurable (fun q : ℝ × (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ↦
        Real.exp (-lam * τf q.1) * g₀ (q.2.1 - τf q.1 • q.2.2) q.2.2) :=
      ((by fun_prop : Continuous (fun q : ℝ × (EuclideanSpace ℝ (Fin d) ×
        EuclideanSpace ℝ (Fin d)) ↦ Real.exp (-lam * τf q.1))).measurable).mul
        (hg₀_meas.comp ((by fun_prop : Continuous (fun q : ℝ × (EuclideanSpace ℝ (Fin d) ×
          EuclideanSpace ℝ (Fin d)) ↦ (q.2.1 - τf q.1 • q.2.2, q.2.2))).measurable))
    have hmap : Measurable (fun p : (ℝ × (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))) ×
        ℝ ↦ (p.2, (p.1.2.1 - (τf p.1.1 - p.2) • p.1.2.2, p.1.2.2))) :=
      (by fun_prop : Continuous _).measurable
    have hker : Measurable (Function.uncurry
        (fun (q : ℝ × (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))) (s : ℝ) ↦
          if 0 < s ∧ s ≤ τf q.1 then
            Real.exp (-lam * (τf q.1 - s)) *
              (dampedCollisionOp B n (u s (q.2.1 - (τf q.1 - s) • q.2.2)) q.2.2 +
                lam * u s (q.2.1 - (τf q.1 - s) • q.2.2) q.2.2)
          else 0)) := by
      change Measurable (fun p : (ℝ × (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))) × ℝ ↦
        if 0 < p.2 ∧ p.2 ≤ τf p.1.1 then
          Real.exp (-lam * (τf p.1.1 - p.2)) *
            (dampedCollisionOp B n (u p.2 (p.1.2.1 - (τf p.1.1 - p.2) • p.1.2.2)) p.1.2.2 +
              lam * u p.2 (p.1.2.1 - (τf p.1.1 - p.2) • p.1.2.2) p.1.2.2)
        else 0)
      exact Measurable.ite
        ((measurableSet_lt measurable_const measurable_snd).inter
          (measurableSet_le measurable_snd (by fun_prop : Continuous _).measurable))
        (((by fun_prop : Continuous (fun p : (ℝ × (EuclideanSpace ℝ (Fin d) ×
          EuclideanSpace ℝ (Fin d))) × ℝ ↦ Real.exp (-lam * (τf p.1.1 - p.2)))).measurable).mul
          ((hQ_meas.comp hmap).add (measurable_const.mul (hu_meas.comp hmap))))
        measurable_const
    have h2 : Measurable (fun q : ℝ × (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ↦
        ∫ s in (0 : ℝ)..τf q.1, Real.exp (-lam * (τf q.1 - s)) *
          (dampedCollisionOp B n (u s (q.2.1 - (τf q.1 - s) • q.2.2)) q.2.2 +
            lam * u s (q.2.1 - (τf q.1 - s) • q.2.2) q.2.2)) := by
      have hEq : (fun q : ℝ × (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ↦
          ∫ s in (0 : ℝ)..τf q.1, Real.exp (-lam * (τf q.1 - s)) *
            (dampedCollisionOp B n (u s (q.2.1 - (τf q.1 - s) • q.2.2)) q.2.2 +
              lam * u s (q.2.1 - (τf q.1 - s) • q.2.2) q.2.2)) =
          fun q ↦ ∫ s, if 0 < s ∧ s ≤ τf q.1 then Real.exp (-lam * (τf q.1 - s)) *
            (dampedCollisionOp B n (u s (q.2.1 - (τf q.1 - s) • q.2.2)) q.2.2 +
              lam * u s (q.2.1 - (τf q.1 - s) • q.2.2) q.2.2) else 0 := by
        ext q
        rw [intervalIntegral.integral_of_le (hτ_mem q.1).1, ← integral_indicator measurableSet_Ioc]
        congr 1; ext s; by_cases hs : 0 < s ∧ s ≤ τf q.1 <;> simp [Set.indicator, Set.mem_Ioc, hs]
      rw [hEq]; exact (hker.stronglyMeasurable.integral_prod_right (ν := volume)).measurable
    exact h1.add h2
  have hPhi_lo : ∀ t x v, Real.exp (-lam * τf t) * g₀ (x - τf t • v) v ≤
      dampedPicardOp B n g₀ u t x v := fun t x v ↦ by
    dsimp only [dampedPicardOp]
    have hint_nn : 0 ≤ ∫ s in (0 : ℝ)..τf t, Real.exp (-lam * (τf t - s)) *
        (dampedCollisionOp B n (u s (x - (τf t - s) • v)) v +
          lam * u s (x - (τf t - s) • v) v) :=
      intervalIntegral.integral_nonneg (hτ_mem t).1 fun s _ ↦
        mul_nonneg (Real.exp_pos _).le (hshift_nn s _ v)
    linarith
  have hPhi_hi : ∀ t x v, dampedPicardOp B n g₀ u t x v ≤ 2 * M₀ * Real.exp (-‖v‖) :=
    fun t x v ↦ by
      dsimp only [dampedPicardOp]
      set τ := τf t
      have hτ0 : 0 ≤ τ := (hτ_mem t).1
      have hτT : τ ≤ T := (hτ_mem t).2
      have h1 : Real.exp (-lam * τ) * g₀ (x - τ • v) v ≤ M₀ * Real.exp (-‖v‖) := by
        have hexp1 : Real.exp (-lam * τ) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
        calc Real.exp (-lam * τ) * g₀ (x - τ • v) v
            ≤ 1 * (M₀ * Real.exp (-‖v‖)) :=
              mul_le_mul hexp1 (hg₀_hi _ v) (hg₀_nn _ v) zero_le_one
          _ = M₀ * Real.exp (-‖v‖) := one_mul _
      set C := lam * (Real.exp ((n : ℝ) + 1) + 1) * (2 * M₀) * Real.exp (-‖v‖)
      have hC_nn : 0 ≤ C := by positivity
      have hmap_s : Measurable (fun s : ℝ ↦ (s, (x - (τ - s) • v, v))) :=
        (by fun_prop : Continuous (fun s : ℝ ↦ (s, (x - (τ - s) • v, v)))).measurable
      have hm_s : Measurable (fun s : ℝ ↦ Real.exp (-lam * (τ - s)) *
          (dampedCollisionOp B n (u s (x - (τ - s) • v)) v + lam * u s (x - (τ - s) • v) v)) :=
        ((by fun_prop : Continuous (fun s : ℝ ↦ Real.exp (-lam * (τ - s)))).measurable).mul
          ((hQ_meas.comp hmap_s).add (measurable_const.mul (hu_meas.comp hmap_s)))
      have hint_s : IntervalIntegrable (fun s : ℝ ↦ Real.exp (-lam * (τ - s)) *
          (dampedCollisionOp B n (u s (x - (τ - s) • v)) v + lam * u s (x - (τ - s) • v) v))
          volume 0 τ := by
        rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hτ0]
        exact (integrableOn_const (measure_Ioc_lt_top (a := (0 : ℝ)) (b := τ)).ne (C := C)).mono'
          hm_s.aestronglyMeasurable ((ae_restrict_mem measurableSet_Ioc).mono fun s hs ↦ by
            rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (hshift_nn s _ v))]
            have hexp1 : Real.exp (-lam * (τ - s)) ≤ 1 :=
              Real.exp_le_one_iff.mpr (by nlinarith [hs.2])
            exact (mul_le_mul hexp1 (hshift_hi s _ v) (hshift_nn s _ v) zero_le_one).trans_eq
              (one_mul _))
      have h2 : (∫ s in (0 : ℝ)..τ, Real.exp (-lam * (τ - s)) *
          (dampedCollisionOp B n (u s (x - (τ - s) • v)) v + lam * u s (x - (τ - s) • v) v)) ≤
          M₀ * Real.exp (-‖v‖) := by
        calc (∫ s in (0 : ℝ)..τ, _)
            ≤ ∫ _s in (0 : ℝ)..τ, C :=
              intervalIntegral.integral_mono_on hτ0 hint_s intervalIntegrable_const fun s hs ↦ by
                have hexp1 : Real.exp (-lam * (τ - s)) ≤ 1 :=
                  Real.exp_le_one_iff.mpr (by nlinarith [hs.2])
                exact (mul_le_mul hexp1 (hshift_hi s _ v) (hshift_nn s _ v) zero_le_one).trans_eq
                  (one_mul _)
          _ = τ * C := by simp
          _ ≤ T * C := mul_le_mul_of_nonneg_right hτT hC_nn
          _ = (lam * (Real.exp ((n : ℝ) + 1) + 1) * T) * (2 * M₀ * Real.exp (-‖v‖)) := by
              dsimp only [C]; ring
          _ ≤ (1 / 16) * (2 * M₀ * Real.exp (-‖v‖)) :=
              mul_le_mul_of_nonneg_right (dampedRateConst_mul_stepLen_le d n).1 (by positivity)
          _ ≤ M₀ * Real.exp (-‖v‖) := by nlinarith [Real.exp_pos (-‖v‖)]
      linarith
  refine ⟨hPhi_meas, hPhi_lo, hPhi_hi, fun t ht ↦ ?_⟩
  have hτ_eq : min (max t 0) (dampedStepLen d n) = t := by
    rw [max_eq_left ht.1, min_eq_left ht.2]
  have hPhi_m_t : Measurable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      (1 + ‖p.1 - t • p.2‖ ^ 2 + ‖p.2‖ ^ 2) * dampedPicardOp B n g₀ u t p.1 p.2) :=
    ((by fun_prop : Continuous (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      1 + ‖p.1 - t • p.2‖ ^ 2 + ‖p.2‖ ^ 2)).measurable).mul
      (hPhi_meas.comp (measurable_const.prodMk measurable_id))
  have hPhi_nn_t : ∀ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
      0 ≤ (1 + ‖p.1 - t • p.2‖ ^ 2 + ‖p.2‖ ^ 2) * dampedPicardOp B n g₀ u t p.1 p.2 := fun p ↦
    mul_nonneg (by positivity)
      (le_trans (mul_nonneg (Real.exp_pos _).le (hg₀_nn _ _)) (hPhi_lo t p.1 p.2))
  have hlint_le : (∫⁻ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
      ENNReal.ofReal ((1 + ‖p.1 - t • p.2‖ ^ 2 + ‖p.2‖ ^ 2) *
        dampedPicardOp B n g₀ u t p.1 p.2)) ≤ ENNReal.ofReal E₀ := by
    let F1 : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ := fun p ↦
      (1 + ‖p.1 - t • p.2‖ ^ 2 + ‖p.2‖ ^ 2) * (Real.exp (-lam * t) * g₀ (p.1 - t • p.2) p.2)
    let G : ℝ × (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) → ℝ := fun q ↦
      (1 + ‖q.2.1 - t • q.2.2‖ ^ 2 + ‖q.2.2‖ ^ 2) * Real.exp (-lam * (t - q.1)) *
        (dampedCollisionOp B n (u q.1 (q.2.1 - (t - q.1) • q.2.2)) q.2.2 +
          lam * u q.1 (q.2.1 - (t - q.1) • q.2.2) q.2.2)
    have hG_meas : Measurable G := by
      have hmap : Measurable (fun q : ℝ × (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ↦
          (q.1, (q.2.1 - (t - q.1) • q.2.2, q.2.2))) := (by fun_prop : Continuous _).measurable
      exact (((by fun_prop : Continuous (fun q : ℝ × (EuclideanSpace ℝ (Fin d) ×
          EuclideanSpace ℝ (Fin d)) ↦
          (1 + ‖q.2.1 - t • q.2.2‖ ^ 2 + ‖q.2.2‖ ^ 2) *
            Real.exp (-lam * (t - q.1)))).measurable).mul
        ((hQ_meas.comp hmap).add (measurable_const.mul (hu_meas.comp hmap))))
    have hG_nn : ∀ q, 0 ≤ G q := fun q ↦
      mul_nonneg (mul_nonneg (by positivity) (Real.exp_pos _).le) (hshift_nn q.1 _ q.2.2)
    have hpt_eq : ∀ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
        ENNReal.ofReal ((1 + ‖p.1 - t • p.2‖ ^ 2 + ‖p.2‖ ^ 2) *
          dampedPicardOp B n g₀ u t p.1 p.2) ≤
        ENNReal.ofReal (F1 p) + ∫⁻ s in Set.Ioc (0 : ℝ) t, ENNReal.ofReal (G (s, p)) := fun p ↦ by
      dsimp only [dampedPicardOp]
      rw [hτ_eq, mul_add, ENNReal.ofReal_add (mul_nonneg (by positivity)
        (mul_nonneg (Real.exp_pos _).le (hg₀_nn _ _)))
        (mul_nonneg (by positivity) (intervalIntegral.integral_nonneg ht.1 fun s _ ↦
          mul_nonneg (Real.exp_pos _).le (hshift_nn s _ p.2)))]
      gcongr
      rw [← intervalIntegral.integral_const_mul, intervalIntegral.integral_of_le ht.1]
      have hEqG : (fun s ↦ (1 + ‖p.1 - t • p.2‖ ^ 2 + ‖p.2‖ ^ 2) * (Real.exp (-lam * (t - s)) *
          (dampedCollisionOp B n (u s (p.1 - (t - s) • p.2)) p.2 +
            lam * u s (p.1 - (t - s) • p.2) p.2))) = fun s ↦ G (s, p) := by
        ext s; dsimp only [G]; ring
      rw [hEqG]
      have hGp_int : IntegrableOn (fun s ↦ G (s, p)) (Set.Ioc 0 t) volume := by
        set Cp := (1 + ‖p.1 - t • p.2‖ ^ 2 + ‖p.2‖ ^ 2) *
          (lam * (Real.exp ((n : ℝ) + 1) + 1) * (2 * M₀) * Real.exp (-‖p.2‖))
        refine ((continuousOn_const (c := Cp)).integrableOn_Icc.mono_set
          Set.Ioc_subset_Icc_self).mono'
          (hG_meas.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable
          ((ae_restrict_mem measurableSet_Ioc).mono fun s hs ↦ ?_)
        rw [Real.norm_of_nonneg (hG_nn (s, p))]
        have hexp1 : Real.exp (-lam * (t - s)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [hs.2])
        dsimp only [G, Cp]
        have h1 : Real.exp (-lam * (t - s)) *
            (dampedCollisionOp B n (u s (p.1 - (t - s) • p.2)) p.2 +
              lam * u s (p.1 - (t - s) • p.2) p.2) ≤
            lam * (Real.exp ((n : ℝ) + 1) + 1) * (2 * M₀) * Real.exp (-‖p.2‖) :=
          (mul_le_mul hexp1 (hshift_hi s _ p.2) (hshift_nn s _ p.2) zero_le_one).trans_eq
            (one_mul _)
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left h1 (by positivity)
      rw [ofReal_integral_eq_lintegral_ofReal hGp_int (Eventually.of_forall fun s ↦ hG_nn (s, p))]
    have hF1_eq : (∫⁻ p, ENNReal.ofReal (F1 p)) = ENNReal.ofReal (Real.exp (-lam * t) * E₀) := by
      have hF1_int : Integrable F1 volume := by
        have h1 : Integrable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
            Real.exp (-lam * t) * ((1 + ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2) * g₀ p.1 p.2)) volume :=
          hg₀_quad.const_mul _
        have h2 := (integrable_phaseShear_iff (-t) (fun p ↦ Real.exp (-lam * t) *
            ((1 + ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2) * g₀ p.1 p.2))).mpr h1
        exact h2.congr (Eventually.of_forall fun p ↦ by
          dsimp only [F1]; rw [neg_smul, ← sub_eq_add_neg]; ring)
      rw [← ofReal_integral_eq_lintegral_ofReal hF1_int (Eventually.of_forall fun p ↦
        mul_nonneg (by positivity) (mul_nonneg (Real.exp_pos _).le (hg₀_nn _ _)))]
      congr 1
      have hEq : (∫ p, F1 p) = ∫ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
          Real.exp (-lam * t) * ((1 + ‖p.1 + (-t) • p.2‖ ^ 2 + ‖p.2‖ ^ 2) *
            g₀ (p.1 + (-t) • p.2) p.2) := by
        congr 1; ext p; dsimp only [F1]; rw [neg_smul, ← sub_eq_add_neg]; ring
      rw [hEq, integral_phaseShear_eq (-t) (fun p ↦ Real.exp (-lam * t) *
        ((1 + ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2) * g₀ p.1 p.2)), integral_const_mul]
    have hG_slice : ∀ s ∈ Set.Ioc (0 : ℝ) t,
        (∫⁻ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
          ENNReal.ofReal (G (s, p))) ≤ ENNReal.ofReal (Real.exp (-lam * (t - s)) * lam * E₀) := by
      intro s hs
      have hsIcc : s ∈ Set.Icc 0 T := ⟨hs.1.le, hs.2.trans ht.2⟩
      have hmp := measurePreserving_phaseShear (d := d) (t - s)
      have hchange : (∫⁻ p, ENNReal.ofReal (G (s, p))) =
          ∫⁻ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
            ENNReal.ofReal (Real.exp (-lam * (t - s)) *
              ((1 + ‖p.1 - s • p.2‖ ^ 2 + ‖p.2‖ ^ 2) *
                (dampedCollisionOp B n (u s p.1) p.2 + lam * u s p.1 p.2))) := by
        rw [← hmp.lintegral_comp_emb (phaseShearEquiv d (t - s)).measurableEmbedding]
        refine lintegral_congr fun p ↦ ?_
        rw [phaseShearEquiv_apply]; dsimp only [G]
        have h1 : p.1 + (t - s) • p.2 - (t - s) • p.2 = p.1 := add_sub_cancel_right _ _
        have h2 : p.1 + (t - s) • p.2 - t • p.2 = p.1 - s • p.2 := by
          rw [sub_smul, add_sub_assoc]; abel
        rw [h1, h2]; congr 1; ring
      have hms_prod : Measurable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
          Real.exp (-lam * (t - s)) * ((1 + ‖p.1 - s • p.2‖ ^ 2 + ‖p.2‖ ^ 2) *
            (dampedCollisionOp B n (u s p.1) p.2 + lam * u s p.1 p.2))) :=
        measurable_const.mul
          (((by fun_prop : Continuous (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
            1 + ‖p.1 - s • p.2‖ ^ 2 + ‖p.2‖ ^ 2)).measurable).mul
            ((hQ_meas.comp (measurable_const.prodMk measurable_id)).add
              (measurable_const.mul (hu_meas.comp (measurable_const.prodMk measurable_id)))))
      rw [hchange, Measure.volume_eq_prod, lintegral_prod _ hms_prod.ennreal_ofReal.aemeasurable]
      have hinner : ∀ y : EuclideanSpace ℝ (Fin d),
          (∫⁻ v : EuclideanSpace ℝ (Fin d), ENNReal.ofReal (Real.exp (-lam * (t - s)) *
            ((1 + ‖y - s • v‖ ^ 2 + ‖v‖ ^ 2) *
              (dampedCollisionOp B n (u s y) v + lam * u s y v)))) =
          ∫⁻ v : EuclideanSpace ℝ (Fin d), ENNReal.ofReal (Real.exp (-lam * (t - s)) * lam *
            ((1 + ‖y - s • v‖ ^ 2 + ‖v‖ ^ 2) * u s y v)) := fun y ↦ by
        have huy_m : Measurable (u s y) := hu_meas.comp
          (measurable_const.prodMk (measurable_const.prodMk measurable_id))
        have huy_quad : Integrable (fun v : EuclideanSpace ℝ (Fin d) ↦
            (1 + ‖v‖ ^ 2) * u s y v) volume :=
          ((integrable_quad_mul_exp_neg_norm d).const_mul (2 * M₀)).mono'
            (((by fun_prop : Continuous (fun v : EuclideanSpace ℝ (Fin d) ↦
              1 + ‖v‖ ^ 2)).measurable.mul huy_m).aestronglyMeasurable)
            (Eventually.of_forall fun v ↦ by
              rw [Real.norm_of_nonneg (mul_nonneg (by positivity) (hu_nn s y v))]
              calc (1 + ‖v‖ ^ 2) * u s y v
                  ≤ (1 + ‖v‖ ^ 2) * (2 * M₀ * Real.exp (-‖v‖)) :=
                    mul_le_mul_of_nonneg_left (hu_hi s y v) (by positivity)
                _ = 2 * M₀ * ((1 + ‖v‖ ^ 2) * Real.exp (-‖v‖)) := by ring)
        have hw_le : ∀ v : EuclideanSpace ℝ (Fin d),
            1 + ‖y - s • v‖ ^ 2 + ‖v‖ ^ 2 ≤ (2 * ‖y‖ ^ 2 + 2 * s ^ 2 + 2) * (1 + ‖v‖ ^ 2) := by
          intro v
          have htri : ‖y - s • v‖ ≤ ‖y‖ + |s| * ‖v‖ := by
            calc ‖y - s • v‖ ≤ ‖y‖ + ‖s • v‖ := norm_sub_le y (s • v)
              _ = ‖y‖ + |s| * ‖v‖ := by rw [norm_smul, Real.norm_eq_abs]
          have hsq : ‖y - s • v‖ ^ 2 ≤ 2 * ‖y‖ ^ 2 + 2 * s ^ 2 * ‖v‖ ^ 2 := by
            have h1 : ‖y - s • v‖ ^ 2 ≤ (‖y‖ + |s| * ‖v‖) ^ 2 :=
              pow_le_pow_left₀ (norm_nonneg _) htri 2
            have h2 : (|s| * ‖v‖) ^ 2 = s ^ 2 * ‖v‖ ^ 2 := by rw [mul_pow, sq_abs]
            nlinarith [sq_nonneg (‖y‖ - |s| * ‖v‖)]
          nlinarith [sq_nonneg ‖y‖, sq_nonneg s, sq_nonneg ‖v‖]
        have hLHS_int : Integrable (fun v : EuclideanSpace ℝ (Fin d) ↦
            (1 + ‖y - s • v‖ ^ 2 + ‖v‖ ^ 2) *
              (dampedCollisionOp B n (u s y) v + lam * u s y v)) volume := by
          set Cw := (2 * ‖y‖ ^ 2 + 2 * s ^ 2 + 2) * (lam * (Real.exp ((n : ℝ) + 1) + 1) * (2 * M₀))
          refine ((integrable_quad_mul_exp_neg_norm d).const_mul Cw).mono'
            ((((by fun_prop : Continuous (fun v : EuclideanSpace ℝ (Fin d) ↦
              1 + ‖y - s • v‖ ^ 2 + ‖v‖ ^ 2)).measurable).mul
              ((hQ_meas.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id))).add
                (measurable_const.mul huy_m))).aestronglyMeasurable)
            (Eventually.of_forall fun v ↦ by
              rw [Real.norm_of_nonneg (mul_nonneg (by positivity) (hshift_nn s y v))]
              have h1 := hw_le v; have h2 := hshift_hi s y v
              calc _ ≤ ((2 * ‖y‖ ^ 2 + 2 * s ^ 2 + 2) * (1 + ‖v‖ ^ 2)) *
                    (lam * (Real.exp ((n : ℝ) + 1) + 1) * (2 * M₀) * Real.exp (-‖v‖)) :=
                  mul_le_mul h1 h2 (hshift_nn s y v) (by positivity)
                _ = Cw * ((1 + ‖v‖ ^ 2) * Real.exp (-‖v‖)) := by dsimp only [Cw]; ring)
        have hRHS_int : Integrable (fun v : EuclideanSpace ℝ (Fin d) ↦
            lam * ((1 + ‖y - s • v‖ ^ 2 + ‖v‖ ^ 2) * u s y v)) volume :=
          ((integrable_quad_mul_exp_neg_norm d).const_mul
            (lam * (2 * ‖y‖ ^ 2 + 2 * s ^ 2 + 2) * (2 * M₀))).mono'
            ((measurable_const.mul (((by fun_prop : Continuous (fun v : EuclideanSpace ℝ (Fin d) ↦
              1 + ‖y - s • v‖ ^ 2 + ‖v‖ ^ 2)).measurable).mul huy_m)).aestronglyMeasurable)
            (Eventually.of_forall fun v ↦ by
              rw [Real.norm_of_nonneg (mul_nonneg hlam (mul_nonneg (by positivity) (hu_nn s y v)))]
              have h1 := hw_le v; have h2 := hu_hi s y v
              calc lam * ((1 + ‖y - s • v‖ ^ 2 + ‖v‖ ^ 2) * u s y v)
                  ≤ lam * (((2 * ‖y‖ ^ 2 + 2 * s ^ 2 + 2) * (1 + ‖v‖ ^ 2)) *
                      (2 * M₀ * Real.exp (-‖v‖))) :=
                    mul_le_mul_of_nonneg_left (mul_le_mul h1 h2 (hu_nn s y v) (by positivity)) hlam
                _ = _ := by ring)
        have hRHS_int' : Integrable (fun v : EuclideanSpace ℝ (Fin d) ↦
            Real.exp (-lam * (t - s)) * lam * ((1 + ‖y - s • v‖ ^ 2 + ‖v‖ ^ 2) * u s y v)) volume :=
          (hRHS_int.const_mul (Real.exp (-lam * (t - s)))).congr
            (Eventually.of_forall fun v ↦ by ring)
        rw [← ofReal_integral_eq_lintegral_ofReal (hLHS_int.const_mul _)
          (Eventually.of_forall fun v ↦ mul_nonneg (Real.exp_pos _).le
            (mul_nonneg (by positivity) (hshift_nn s y v))),
          ← ofReal_integral_eq_lintegral_ofReal hRHS_int'
            (Eventually.of_forall fun v ↦ mul_nonneg (mul_nonneg (Real.exp_pos _).le hlam)
              (mul_nonneg (by positivity) (hu_nn s y v)))]
        congr 1
        rw [integral_const_mul, show (∫ v, Real.exp (-lam * (t - s)) * lam *
            ((1 + ‖y - s • v‖ ^ 2 + ‖v‖ ^ 2) * u s y v)) =
            Real.exp (-lam * (t - s)) * ∫ v, lam * ((1 + ‖y - s • v‖ ^ 2 + ‖v‖ ^ 2) * u s y v) by
            rw [← integral_const_mul]; congr 1; ext v; ring]
        congr 1
        have hQ1_int := (integrable_dampedCollisionOp_mul_of_quad_bound hB n huy_m (hu_nn s y)
          measurable_const huy_quad zero_le_one
          (fun v ↦ by rw [abs_one]; nlinarith [sq_nonneg ‖v‖])).2.2
        have hQ2_int := (integrable_dampedCollisionOp_mul_of_quad_bound hB n huy_m (hu_nn s y)
          (by fun_prop : Continuous (fun v : EuclideanSpace ℝ (Fin d) ↦
            ‖y - s • v‖ ^ 2 + ‖v‖ ^ 2)).measurable huy_quad
          (by positivity : 0 ≤ 2 * ‖y‖ ^ 2 + 2 * s ^ 2 + 2)
          (fun v ↦ by rw [abs_of_nonneg (by positivity)]; linarith [hw_le v])).2.2
        have hQ_zero : (∫ v, (1 + ‖y - s • v‖ ^ 2 + ‖v‖ ^ 2) *
            dampedCollisionOp B n (u s y) v) = 0 := by
          have hEq : (fun v ↦ (1 + ‖y - s • v‖ ^ 2 + ‖v‖ ^ 2) *
              dampedCollisionOp B n (u s y) v) =
              fun v ↦ dampedCollisionOp B n (u s y) v * 1 +
                dampedCollisionOp B n (u s y) v * (‖y - s • v‖ ^ 2 + ‖v‖ ^ 2) := by ext v; ring
          rw [hEq, integral_add hQ1_int hQ2_int,
            integral_dampedCollisionOp_mul_const hB n huy_m (hu_nn s y) huy_quad 1,
            integral_dampedCollisionOp_mul_galilean hB n huy_m (hu_nn s y) huy_quad s y, add_zero]
        have hsplit : (fun v ↦ (1 + ‖y - s • v‖ ^ 2 + ‖v‖ ^ 2) *
            (dampedCollisionOp B n (u s y) v + lam * u s y v)) =
            fun v ↦ (1 + ‖y - s • v‖ ^ 2 + ‖v‖ ^ 2) * dampedCollisionOp B n (u s y) v +
              lam * ((1 + ‖y - s • v‖ ^ 2 + ‖v‖ ^ 2) * u s y v) := by ext v; ring
        have hQsum_int : Integrable (fun v ↦ (1 + ‖y - s • v‖ ^ 2 + ‖v‖ ^ 2) *
            dampedCollisionOp B n (u s y) v) volume :=
          (hQ1_int.add hQ2_int).congr (Eventually.of_forall fun v ↦ by
            dsimp only [Pi.add_apply]; ring)
        rw [hsplit, integral_add hQsum_int hRHS_int, hQ_zero, zero_add]
      simp_rw [hinner]
      have hmr : Measurable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
          Real.exp (-lam * (t - s)) * lam *
            ((1 + ‖p.1 - s • p.2‖ ^ 2 + ‖p.2‖ ^ 2) * u s p.1 p.2)) :=
        ((by fun_prop : Continuous (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
          Real.exp (-lam * (t - s)) * lam)).measurable).mul
          (((by fun_prop : Continuous (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
            1 + ‖p.1 - s • p.2‖ ^ 2 + ‖p.2‖ ^ 2)).measurable).mul
            (hu_meas.comp (measurable_const.prodMk measurable_id)))
      rw [← lintegral_prod _ hmr.ennreal_ofReal.aemeasurable, ← Measure.volume_eq_prod]
      have hsu_int : Integrable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
          Real.exp (-lam * (t - s)) * lam * ((1 + ‖p.1 - s • p.2‖ ^ 2 + ‖p.2‖ ^ 2) * u s p.1 p.2))
          volume := (hu_quad s hsIcc).1.const_mul _
      rw [← ofReal_integral_eq_lintegral_ofReal hsu_int (Eventually.of_forall fun p ↦
        mul_nonneg (mul_nonneg (Real.exp_pos _).le hlam)
          (mul_nonneg (by positivity) (hu_nn s p.1 p.2))), integral_const_mul]
      exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (hu_quad s hsIcc).2 (by positivity))
    have hF1_meas : Measurable F1 :=
      ((by fun_prop : Continuous (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        1 + ‖p.1 - t • p.2‖ ^ 2 + ‖p.2‖ ^ 2)).measurable).mul
        (measurable_const.mul (hg₀_meas.comp (by fun_prop : Continuous (fun p :
          EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
          (p.1 - t • p.2, p.2))).measurable))
    calc (∫⁻ p, ENNReal.ofReal ((1 + ‖p.1 - t • p.2‖ ^ 2 + ‖p.2‖ ^ 2) *
            dampedPicardOp B n g₀ u t p.1 p.2))
        ≤ ∫⁻ p, (ENNReal.ofReal (F1 p) +
            ∫⁻ s in Set.Ioc (0 : ℝ) t, ENNReal.ofReal (G (s, p))) := lintegral_mono hpt_eq
      _ = (∫⁻ p, ENNReal.ofReal (F1 p)) +
            ∫⁻ p, ∫⁻ s in Set.Ioc (0 : ℝ) t, ENNReal.ofReal (G (s, p)) :=
          lintegral_add_left hF1_meas.ennreal_ofReal _
      _ = ENNReal.ofReal (Real.exp (-lam * t) * E₀) +
            ∫⁻ s in Set.Ioc (0 : ℝ) t, ∫⁻ p, ENNReal.ofReal (G (s, p)) := by
          rw [hF1_eq, lintegral_lintegral_swap
            (f := fun p s ↦ ENNReal.ofReal (G (s, p)))
            (hG_meas.comp (measurable_snd.prodMk measurable_fst)).ennreal_ofReal.aemeasurable]
      _ ≤ ENNReal.ofReal (Real.exp (-lam * t) * E₀) +
            ∫⁻ s in Set.Ioc (0 : ℝ) t, ENNReal.ofReal (Real.exp (-lam * (t - s)) * lam * E₀) :=
          add_le_add le_rfl (lintegral_mono_ae ((ae_restrict_mem measurableSet_Ioc).mono hG_slice))
      _ = ENNReal.ofReal (Real.exp (-lam * t) * E₀) +
            ENNReal.ofReal ((1 - Real.exp (-lam * t)) * E₀) := by
          congr 1
          have hFTC : (∫ s in (0 : ℝ)..t, Real.exp (-lam * (t - s)) * lam * E₀) =
              (1 - Real.exp (-lam * t)) * E₀ := by
            have hderiv : ∀ s : ℝ, HasDerivAt (fun r ↦ Real.exp (-lam * (t - r)) * E₀)
                (Real.exp (-lam * (t - s)) * lam * E₀) s := fun s ↦ by
              have h1 : HasDerivAt (fun r : ℝ ↦ -lam * (t - r)) lam s := by
                simpa using HasDerivAt.const_mul (-lam)
                  ((hasDerivAt_const s t).sub (hasDerivAt_id s))
              simpa [mul_comm, mul_assoc] using (HasDerivAt.exp h1).mul_const E₀
            have hval := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hderiv s)
              ((by fun_prop : Continuous (fun s : ℝ ↦
                Real.exp (-lam * (t - s)) * lam * E₀)).intervalIntegrable 0 t)
            simpa [sub_self, Real.exp_zero, sub_zero, sub_mul] using hval
          rw [← hFTC, intervalIntegral.integral_of_le ht.1,
            ofReal_integral_eq_lintegral_ofReal
              ((by fun_prop : Continuous (fun s : ℝ ↦
                Real.exp (-lam * (t - s)) * lam * E₀)).integrableOn_Ioc)
              (Eventually.of_forall fun _ ↦ by positivity)]
      _ = ENNReal.ofReal E₀ := by
          rw [← ENNReal.ofReal_add (by positivity)
            (mul_nonneg (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by nlinarith [ht.1]))) hE₀_nn)]
          congr 1; ring
  have hPhi_int_t : Integrable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      (1 + ‖p.1 - t • p.2‖ ^ 2 + ‖p.2‖ ^ 2) * dampedPicardOp B n g₀ u t p.1 p.2) volume := by
    refine ⟨hPhi_m_t.aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral]
    have hcongr : (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        ‖(1 + ‖p.1 - t • p.2‖ ^ 2 + ‖p.2‖ ^ 2) * dampedPicardOp B n g₀ u t p.1 p.2‖ₑ) =
        fun p ↦ ENNReal.ofReal ((1 + ‖p.1 - t • p.2‖ ^ 2 + ‖p.2‖ ^ 2) *
          dampedPicardOp B n g₀ u t p.1 p.2) := by
      ext p; exact Real.eNorm_eq_ofReal (hPhi_nn_t p)
    rw [hcongr]; exact lt_of_le_of_lt hlint_le ENNReal.ofReal_lt_top
  refine ⟨hPhi_int_t, ?_⟩
  rw [← ENNReal.ofReal_le_ofReal_iff hE₀_nn,
    ofReal_integral_eq_lintegral_ofReal hPhi_int_t (Eventually.of_forall hPhi_nn_t)]
  exact hlint_le

/-- Properties of the single-step Picard solution `dampedStepSol` on $[0, T_n]$. -/
theorem dampedStepSol_props
    {B : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hB : IsBoltzmannCollisionKernel B) (n : ℕ)
    {g₀ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hg₀_meas : Measurable (Function.uncurry g₀))
    (hg₀_nn : ∀ x v, 0 ≤ g₀ x v)
    {M₀ : ℝ} (hM₀_nn : 0 ≤ M₀) (hg₀_hi : ∀ x v, g₀ x v ≤ M₀ * Real.exp (-‖v‖))
    (hg₀_quad : Integrable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      (1 + ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2) * g₀ p.1 p.2) volume) :
    Measurable (fun q : ℝ × (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ↦
      dampedStepSol B n g₀ q.1 q.2.1 q.2.2) ∧
    (∀ t ∈ Set.Icc (0 : ℝ) (dampedStepLen d n), ∀ x v,
      Real.exp (-dampedRateConst d n * t) * g₀ (x - t • v) v ≤ dampedStepSol B n g₀ t x v) ∧
    (∀ t ∈ Set.Icc (0 : ℝ) (dampedStepLen d n), ∀ x v,
      dampedStepSol B n g₀ t x v ≤ 2 * M₀ * Real.exp (-‖v‖)) ∧
    (∀ t ∈ Set.Icc (0 : ℝ) (dampedStepLen d n),
      Integrable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        (1 + ‖p.1 - t • p.2‖ ^ 2 + ‖p.2‖ ^ 2) * dampedStepSol B n g₀ t p.1 p.2) volume ∧
      (∫ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
        (1 + ‖p.1 - t • p.2‖ ^ 2 + ‖p.2‖ ^ 2) * dampedStepSol B n g₀ t p.1 p.2) ≤
        ∫ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
          (1 + ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2) * g₀ p.1 p.2) ∧
    (∀ x v, ∀ t ∈ Set.Icc (0 : ℝ) (dampedStepLen d n),
      dampedStepSol B n g₀ t (x + t • v) v = g₀ x v +
        ∫ s in (0 : ℝ)..t, dampedCollisionOp B n (dampedStepSol B n g₀ s (x + s • v)) v) := by
  set lam := dampedRateConst d n
  set T := dampedStepLen d n
  set E₀ := ∫ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
      (1 + ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2) * g₀ p.1 p.2
  have hlam : 0 ≤ lam := dampedRateConst_nonneg d n
  have hT : 0 < T := dampedStepLen_pos d n
  have hE₀_nn : 0 ≤ E₀ := integral_nonneg fun p ↦ mul_nonneg (by positivity) (hg₀_nn p.1 p.2)
  let τf : ℝ → ℝ := fun t ↦ min (max t 0) T
  have hτ_mem : ∀ t, τf t ∈ Set.Icc 0 T := fun t ↦
    ⟨le_min (le_max_right t 0) hT.le, min_le_right _ _⟩
  let u := dampedPicardIter B n g₀
  have hu_base : ∀ k,
      Measurable (fun q : ℝ × (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ↦
        u k q.1 q.2.1 q.2.2) ∧
      (∀ t x v, Real.exp (-lam * τf t) * g₀ (x - τf t • v) v ≤ u k t x v) ∧
      (∀ t x v, u k t x v ≤ 2 * M₀ * Real.exp (-‖v‖)) ∧
      (∀ t ∈ Set.Icc 0 T,
        Integrable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
          (1 + ‖p.1 - t • p.2‖ ^ 2 + ‖p.2‖ ^ 2) * u k t p.1 p.2) volume ∧
        (∫ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
          (1 + ‖p.1 - t • p.2‖ ^ 2 + ‖p.2‖ ^ 2) * u k t p.1 p.2) ≤ E₀) := by
    intro k; induction k with
    | zero =>
      refine ⟨?_, fun _ _ _ ↦ le_rfl, fun t x v ↦ ?_, fun t ht ↦ ?_⟩
      · have hτc : Continuous τf := by dsimp only [τf]; fun_prop
        exact ((by fun_prop : Continuous (fun q : ℝ × (EuclideanSpace ℝ (Fin d) ×
          EuclideanSpace ℝ (Fin d)) ↦ Real.exp (-lam * τf q.1))).measurable).mul
          (hg₀_meas.comp (by fun_prop : Continuous (fun q : ℝ × (EuclideanSpace ℝ (Fin d) ×
            EuclideanSpace ℝ (Fin d)) ↦ (q.2.1 - τf q.1 • q.2.2, q.2.2))).measurable)
      · dsimp only [u, dampedPicardIter]
        have hexp1 : Real.exp (-lam * τf t) ≤ 1 :=
          Real.exp_le_one_iff.mpr (by nlinarith [(hτ_mem t).1])
        calc Real.exp (-lam * τf t) * g₀ (x - τf t • v) v
            ≤ 1 * (M₀ * Real.exp (-‖v‖)) :=
              mul_le_mul hexp1 (hg₀_hi _ v) (hg₀_nn _ v) zero_le_one
          _ ≤ 2 * M₀ * Real.exp (-‖v‖) := by nlinarith [Real.exp_pos (-‖v‖)]
      · have hτt : min (max t 0) (dampedStepLen d n) = t := by
          rw [max_eq_left ht.1, min_eq_left ht.2]
        have hsh := (integrable_phaseShear_iff (-t) (fun p : EuclideanSpace ℝ (Fin d) ×
          EuclideanSpace ℝ (Fin d) ↦
          Real.exp (-lam * t) * ((1 + ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2) * g₀ p.1 p.2))).mpr
          (hg₀_quad.const_mul _)
        have hEq : (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
            (1 + ‖p.1 - t • p.2‖ ^ 2 + ‖p.2‖ ^ 2) * u 0 t p.1 p.2) =
            fun p ↦ Real.exp (-lam * t) * ((1 + ‖p.1 + (-t) • p.2‖ ^ 2 + ‖p.2‖ ^ 2) *
              g₀ (p.1 + (-t) • p.2) p.2) := by
          ext p; dsimp only [u, dampedPicardIter]; rw [hτt, neg_smul, ← sub_eq_add_neg]; ring
        rw [hEq]
        refine ⟨hsh, ?_⟩
        rw [integral_phaseShear_eq (-t) (fun p ↦ Real.exp (-lam * t) *
          ((1 + ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2) * g₀ p.1 p.2)), integral_const_mul]
        exact (mul_le_mul_of_nonneg_right (Real.exp_le_one_iff.mpr (by nlinarith [ht.1]))
          hE₀_nn).trans_eq (one_mul _)
    | succ k ih =>
      exact dampedPicardStep_preserves hB n hg₀_meas hg₀_nn hM₀_nn hg₀_hi hg₀_quad
        ih.1 (fun t x v ↦ le_trans (mul_nonneg (Real.exp_pos _).le (hg₀_nn _ _)) (ih.2.1 t x v))
        ih.2.2.1 ih.2.2.2
  have hu_nn : ∀ k t x v, 0 ≤ u k t x v := fun k t x v ↦
    le_trans (mul_nonneg (Real.exp_pos _).le (hg₀_nn _ _)) ((hu_base k).2.1 t x v)
  have hu_contr : ∀ k t x v, |u (k + 1) t x v - u k t x v| ≤ (2 * M₀) * (1 / 2 : ℝ) ^ k := by
    intro k; induction k with
    | zero =>
      intro t x v
      have h0 := (hu_base 0).2.2.1 t x v
      have h1 := (hu_base 1).2.2.1 t x v
      have hexp1 : Real.exp (-‖v‖) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [norm_nonneg v])
      rw [pow_zero, mul_one, abs_le]
      exact ⟨by nlinarith [hu_nn 1 t x v], by nlinarith [hu_nn 0 t x v]⟩
    | succ k ih =>
      intro t x v
      set τ := τf t
      have hτ0 : 0 ≤ τ := (hτ_mem t).1
      have hτT : τ ≤ T := (hτ_mem t).2
      have hτ_eq : min (max t 0) (dampedStepLen d n) = τ := rfl
      have hdiff_eq : u (k + 2) t x v - u (k + 1) t x v =
          ∫ s in (0 : ℝ)..τ, Real.exp (-lam * (τ - s)) *
            ((dampedCollisionOp B n (u (k + 1) s (x - (τ - s) • v)) v +
                lam * u (k + 1) s (x - (τ - s) • v) v) -
              (dampedCollisionOp B n (u k s (x - (τ - s) • v)) v +
                lam * u k s (x - (τ - s) • v) v)) := by
        have hint : ∀ j, IntervalIntegrable (fun s : ℝ ↦ Real.exp (-lam * (τ - s)) *
            (dampedCollisionOp B n (u j s (x - (τ - s) • v)) v +
              lam * u j s (x - (τ - s) • v) v)) volume 0 τ := fun j ↦ by
          rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hτ0]
          have hQ := (measurable_dampedCollisionOp_param hB.measurable n (hu_base j).1).2.2
          have hmap : Measurable (fun s : ℝ ↦ (s, (x - (τ - s) • v, v))) :=
            (by fun_prop : Continuous _).measurable
          have hm : Measurable (fun s : ℝ ↦ Real.exp (-lam * (τ - s)) *
              (dampedCollisionOp B n (u j s (x - (τ - s) • v)) v +
                lam * u j s (x - (τ - s) • v) v)) :=
            ((by fun_prop : Continuous (fun s : ℝ ↦ Real.exp (-lam * (τ - s)))).measurable).mul
              ((hQ.comp hmap).add (measurable_const.mul ((hu_base j).1.comp hmap)))
          exact ((continuousOn_const (c := lam + lam * (2 * M₀))).integrableOn_Icc.mono_set
            Set.Ioc_subset_Icc_self).mono' hm.aestronglyMeasurable
            ((ae_restrict_mem measurableSet_Ioc).mono fun s hs ↦ by
              set y := x - (τ - s) • v
              have hexp1 : Real.exp (-lam * (τ - s)) ≤ 1 :=
                Real.exp_le_one_iff.mpr (by nlinarith [hs.2])
              have h1 : |dampedCollisionOp B n (u j s y) v| ≤ lam :=
                abs_dampedCollisionOp_le hB n
                  ((hu_base j).1.comp
                    (measurable_const.prodMk (measurable_const.prodMk measurable_id)))
                  (hu_nn j s y) v
              have h2 : u j s y v ≤ 2 * M₀ :=
                ((hu_base j).2.2.1 s y v).trans (by
                  nlinarith [Real.exp_le_one_iff.mpr (show -‖v‖ ≤ 0 by linarith [norm_nonneg v])])
              rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
              have h3 : |dampedCollisionOp B n (u j s y) v + lam * u j s y v| ≤
                  lam + lam * (2 * M₀) := (abs_add_le _ _).trans (by
                rw [abs_mul, abs_of_nonneg hlam, abs_of_nonneg (hu_nn j s y v)]; nlinarith)
              exact (mul_le_mul hexp1 h3 (abs_nonneg _) zero_le_one).trans_eq (one_mul _))
        have h1_def : u (k + 2) t x v = Real.exp (-lam * τ) * g₀ (x - τ • v) v +
            ∫ s in (0 : ℝ)..τ, Real.exp (-lam * (τ - s)) *
              (dampedCollisionOp B n (u (k + 1) s (x - (τ - s) • v)) v +
                lam * u (k + 1) s (x - (τ - s) • v) v) := rfl
        have h0_def : u (k + 1) t x v = Real.exp (-lam * τ) * g₀ (x - τ • v) v +
            ∫ s in (0 : ℝ)..τ, Real.exp (-lam * (τ - s)) *
              (dampedCollisionOp B n (u k s (x - (τ - s) • v)) v +
                lam * u k s (x - (τ - s) • v) v) := rfl
        rw [h1_def, h0_def, add_sub_add_left_eq_sub,
          ← intervalIntegral.integral_sub (hint (k + 1)) (hint k)]
        exact intervalIntegral.integral_congr fun _ _ ↦ by ring
      rw [hdiff_eq]
      set Dk := (2 * M₀) * (1 / 2 : ℝ) ^ k
      have hDk_nn : 0 ≤ Dk := by positivity
      calc |∫ s in (0 : ℝ)..τ, _|
          ≤ ∫ _s in (0 : ℝ)..τ, 9 * lam * Dk := by
            refine (intervalIntegral.abs_integral_le_integral_abs hτ0).trans ?_
            rw [intervalIntegral.integral_of_le hτ0, intervalIntegral.integral_of_le hτ0]
            have hQ1 := (measurable_dampedCollisionOp_param hB.measurable n (hu_base (k + 1)).1).2.2
            have hQ0 := (measurable_dampedCollisionOp_param hB.measurable n (hu_base k).1).2.2
            have hmap : Measurable (fun s : ℝ ↦ (s, (x - (τ - s) • v, v))) :=
              (by fun_prop : Continuous _).measurable
            have hm_d : Measurable (fun s : ℝ ↦ |Real.exp (-lam * (τ - s)) *
                ((dampedCollisionOp B n (u (k + 1) s (x - (τ - s) • v)) v +
                    lam * u (k + 1) s (x - (τ - s) • v) v) -
                  (dampedCollisionOp B n (u k s (x - (τ - s) • v)) v +
                    lam * u k s (x - (τ - s) • v) v))|) :=
              continuous_abs.measurable.comp
                (((by fun_prop : Continuous (fun s : ℝ ↦ Real.exp (-lam * (τ - s)))).measurable).mul
                  (((hQ1.comp hmap).add (measurable_const.mul ((hu_base (k + 1)).1.comp hmap))).sub
                    ((hQ0.comp hmap).add (measurable_const.mul ((hu_base k).1.comp hmap)))))
            have hpt : ∀ s ∈ Set.Ioc (0 : ℝ) τ,
                |Real.exp (-lam * (τ - s)) *
                  ((dampedCollisionOp B n (u (k + 1) s (x - (τ - s) • v)) v +
                      lam * u (k + 1) s (x - (τ - s) • v) v) -
                    (dampedCollisionOp B n (u k s (x - (τ - s) • v)) v +
                      lam * u k s (x - (τ - s) • v) v))| ≤ 9 * lam * Dk := fun s hs ↦ by
              set y := x - (τ - s) • v
              have hexp1 : Real.exp (-lam * (τ - s)) ≤ 1 :=
                Real.exp_le_one_iff.mpr (by nlinarith [hs.2])
              have hlip : |dampedCollisionOp B n (u (k + 1) s y) v -
                  dampedCollisionOp B n (u k s y) v| ≤ 8 * lam * Dk :=
                abs_dampedCollisionOp_sub_le hB n
                  ((hu_base (k + 1)).1.comp
                    (measurable_const.prodMk (measurable_const.prodMk measurable_id)))
                  (hu_nn (k + 1) s y)
                  ((hu_base k).1.comp
                    (measurable_const.prodMk (measurable_const.prodMk measurable_id)))
                  (hu_nn k s y) (fun w ↦ ih s y w) v
              have hlin : |lam * u (k + 1) s y v - lam * u k s y v| ≤ lam * Dk := by
                rw [← mul_sub, abs_mul, abs_of_nonneg hlam]
                exact mul_le_mul_of_nonneg_left (ih s y v) hlam
              have hsum : |(dampedCollisionOp B n (u (k + 1) s y) v + lam * u (k + 1) s y v) -
                  (dampedCollisionOp B n (u k s y) v + lam * u k s y v)| ≤ 9 * lam * Dk := by
                rw [show (dampedCollisionOp B n (u (k + 1) s y) v + lam * u (k + 1) s y v) -
                    (dampedCollisionOp B n (u k s y) v + lam * u k s y v) =
                    (dampedCollisionOp B n (u (k + 1) s y) v - dampedCollisionOp B n (u k s y) v) +
                    (lam * u (k + 1) s y v - lam * u k s y v) by ring]
                exact (abs_add_le _ _).trans (by linarith)
              rw [abs_mul, abs_of_pos (Real.exp_pos _)]
              exact (mul_le_mul hexp1 hsum (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
            have hint_d : IntegrableOn (fun s : ℝ ↦ |Real.exp (-lam * (τ - s)) *
                ((dampedCollisionOp B n (u (k + 1) s (x - (τ - s) • v)) v +
                    lam * u (k + 1) s (x - (τ - s) • v) v) -
                  (dampedCollisionOp B n (u k s (x - (τ - s) • v)) v +
                    lam * u k s (x - (τ - s) • v) v))|) (Set.Ioc 0 τ) volume :=
              ((continuousOn_const (c := 9 * lam * Dk)).integrableOn_Icc.mono_set
                Set.Ioc_subset_Icc_self).mono' hm_d.aestronglyMeasurable
                ((ae_restrict_mem measurableSet_Ioc).mono fun s hs ↦ by
                  rw [Real.norm_eq_abs, abs_abs]; exact hpt s hs)
            exact setIntegral_mono_on hint_d
              ((continuousOn_const (c := 9 * lam * Dk)).integrableOn_Icc.mono_set
                Set.Ioc_subset_Icc_self) measurableSet_Ioc hpt
        _ = τ * (9 * lam * Dk) := by rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
        _ ≤ T * (9 * lam * Dk) := mul_le_mul_of_nonneg_right hτT (by positivity)
        _ = (9 * lam * T) * Dk := by ring
        _ ≤ (1 / 2 : ℝ) * Dk :=
            mul_le_mul_of_nonneg_right (dampedRateConst_mul_stepLen_le d n).2 hDk_nn
        _ = (2 * M₀) * (1 / 2 : ℝ) ^ (k + 1) := by dsimp only [Dk]; rw [pow_succ]; ring
  have hlim : ∀ t x v, Tendsto (fun k ↦ u k t x v) atTop (𝓝 (dampedStepSol B n g₀ t x v)) := by
    intro t x v
    have hcauchy : CauchySeq (fun k ↦ u k t x v) :=
      cauchySeq_of_le_geometric (1 / 2 : ℝ) (2 * M₀) (by norm_num) fun k ↦ by
        rw [Real.dist_eq, abs_sub_comm]; exact hu_contr k t x v
    exact tendsto_nhds_limUnder (CompleteSpace.complete hcauchy)
  have hlim_dist : ∀ k t x v,
      |u k t x v - dampedStepSol B n g₀ t x v| ≤ (4 * M₀) * (1 / 2 : ℝ) ^ k := fun k t x v ↦ by
    have h1 := dist_le_of_le_geometric_of_tendsto (1 / 2 : ℝ) (2 * M₀) (by norm_num)
      (fun j ↦ by rw [Real.dist_eq, abs_sub_comm]; exact hu_contr j t x v) (hlim t x v) k
    rw [Real.dist_eq] at h1
    calc |u k t x v - dampedStepSol B n g₀ t x v|
        ≤ (2 * M₀) * (1 / 2 : ℝ) ^ k / (1 - 1 / 2) := h1
      _ = (4 * M₀) * (1 / 2 : ℝ) ^ k := by ring
  have hsol_meas : Measurable (fun q : ℝ × (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ↦
      dampedStepSol B n g₀ q.1 q.2.1 q.2.2) :=
    measurable_of_tendsto_metrizable (fun k ↦ (hu_base k).1)
      (tendsto_pi_nhds.mpr fun q ↦ hlim q.1 q.2.1 q.2.2)
  have hsol_lo : ∀ t ∈ Set.Icc 0 T, ∀ x v,
      Real.exp (-lam * t) * g₀ (x - t • v) v ≤ dampedStepSol B n g₀ t x v := fun t ht x v ↦ by
    have hτt : τf t = t := by dsimp only [τf]; rw [max_eq_left ht.1, min_eq_left ht.2]
    exact ge_of_tendsto (hlim t x v)
      (Eventually.of_forall fun k ↦ by simpa only [hτt] using (hu_base k).2.1 t x v)
  have hsol_hi : ∀ t ∈ Set.Icc 0 T, ∀ x v,
      dampedStepSol B n g₀ t x v ≤ 2 * M₀ * Real.exp (-‖v‖) := fun t _ x v ↦
    le_of_tendsto (hlim t x v) (Eventually.of_forall fun k ↦ (hu_base k).2.2.1 t x v)
  have hsol_nn : ∀ t x v, 0 ≤ dampedStepSol B n g₀ t x v := fun t x v ↦
    ge_of_tendsto (hlim t x v) (Eventually.of_forall fun k ↦ hu_nn k t x v)
  have hsol_quad : ∀ t ∈ Set.Icc 0 T,
      Integrable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        (1 + ‖p.1 - t • p.2‖ ^ 2 + ‖p.2‖ ^ 2) * dampedStepSol B n g₀ t p.1 p.2) volume ∧
      (∫ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
        (1 + ‖p.1 - t • p.2‖ ^ 2 + ‖p.2‖ ^ 2) * dampedStepSol B n g₀ t p.1 p.2) ≤ E₀ := by
    intro t ht
    have hfatou : (∫⁻ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
        ENNReal.ofReal ((1 + ‖p.1 - t • p.2‖ ^ 2 + ‖p.2‖ ^ 2) *
          dampedStepSol B n g₀ t p.1 p.2)) ≤ ENNReal.ofReal E₀ := by
      have hpt_lim : ∀ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
          ENNReal.ofReal ((1 + ‖p.1 - t • p.2‖ ^ 2 + ‖p.2‖ ^ 2) *
            dampedStepSol B n g₀ t p.1 p.2) =
          liminf (fun k ↦ ENNReal.ofReal ((1 + ‖p.1 - t • p.2‖ ^ 2 + ‖p.2‖ ^ 2) *
            u k t p.1 p.2)) atTop := fun p ↦
        ((ENNReal.continuous_ofReal.tendsto _).comp
          ((hlim t p.1 p.2).const_mul (1 + ‖p.1 - t • p.2‖ ^ 2 + ‖p.2‖ ^ 2))).liminf_eq.symm
      simp_rw [hpt_lim]
      refine (lintegral_liminf_le fun k ↦
        (((by fun_prop : Continuous (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
          1 + ‖p.1 - t • p.2‖ ^ 2 + ‖p.2‖ ^ 2)).measurable.mul
          ((hu_base k).1.comp (measurable_const.prodMk measurable_id))).ennreal_ofReal)).trans ?_
      refine liminf_le_of_frequently_le' (Eventually.of_forall fun k ↦ ?_).frequently
      dsimp only [Pi.mul_apply, Function.comp_apply, id_eq]
      rw [← ofReal_integral_eq_lintegral_ofReal ((hu_base k).2.2.2 t ht).1
        (Eventually.of_forall fun p ↦ mul_nonneg (by positivity) (hu_nn k t p.1 p.2))]
      exact ENNReal.ofReal_le_ofReal ((hu_base k).2.2.2 t ht).2
    have hm_t : Measurable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        (1 + ‖p.1 - t • p.2‖ ^ 2 + ‖p.2‖ ^ 2) * dampedStepSol B n g₀ t p.1 p.2) :=
      ((by fun_prop : Continuous (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        1 + ‖p.1 - t • p.2‖ ^ 2 + ‖p.2‖ ^ 2)).measurable).mul
        (hsol_meas.comp (measurable_const.prodMk measurable_id))
    have hint_t : Integrable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        (1 + ‖p.1 - t • p.2‖ ^ 2 + ‖p.2‖ ^ 2) * dampedStepSol B n g₀ t p.1 p.2) volume := by
      refine ⟨hm_t.aestronglyMeasurable, ?_⟩
      rw [HasFiniteIntegral]
      have hcongr : (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
          ‖(1 + ‖p.1 - t • p.2‖ ^ 2 + ‖p.2‖ ^ 2) * dampedStepSol B n g₀ t p.1 p.2‖ₑ) =
          fun p ↦ ENNReal.ofReal ((1 + ‖p.1 - t • p.2‖ ^ 2 + ‖p.2‖ ^ 2) *
            dampedStepSol B n g₀ t p.1 p.2) := by
        ext p; exact Real.eNorm_eq_ofReal (mul_nonneg (by positivity) (hsol_nn t p.1 p.2))
      rw [hcongr]; exact lt_of_le_of_lt hfatou ENNReal.ofReal_lt_top
    refine ⟨hint_t, ?_⟩
    rw [← ENNReal.ofReal_le_ofReal_iff hE₀_nn,
      ofReal_integral_eq_lintegral_ofReal hint_t
        (Eventually.of_forall fun p ↦ mul_nonneg (by positivity) (hsol_nn t p.1 p.2))]
    exact hfatou
  refine ⟨hsol_meas, hsol_lo, hsol_hi, hsol_quad, fun x v ↦ ?_⟩
  have hQ_sol_meas := (measurable_dampedCollisionOp_param hB.measurable n hsol_meas).2.2
  have h0_eq : dampedStepSol B n g₀ 0 (x + (0 : ℝ) • v) v = g₀ x v := by
    have h0T : min (0 : ℝ) (dampedStepLen d n) = 0 := min_eq_left (dampedStepLen_pos d n).le
    have hconst : ∀ k, u k 0 (x + (0 : ℝ) • v) v = g₀ x v := fun k ↦ by
      cases k <;> simp [u, dampedPicardIter, dampedPicardOp, h0T]
    exact tendsto_nhds_unique (hlim 0 (x + (0 : ℝ) • v) v)
      (by simpa only [hconst] using tendsto_const_nhds)
  have hshift_eq : ∀ t ∈ Set.Icc (0 : ℝ) T,
      dampedStepSol B n g₀ t (x + t • v) v =
        Real.exp (-lam * (t - 0)) * dampedStepSol B n g₀ 0 (x + (0 : ℝ) • v) v +
          ∫ s in (0 : ℝ)..t, Real.exp (-lam * (t - s)) *
            (dampedCollisionOp B n (dampedStepSol B n g₀ s (x + s • v)) v +
              lam * dampedStepSol B n g₀ s (x + s • v) v) := by
    intro t ht
    rw [h0_eq, sub_zero]
    have hτt : min (max t 0) (dampedStepLen d n) = t := by
      rw [max_eq_left ht.1, min_eq_left ht.2]
    have hLHS : Tendsto (fun k ↦ u (k + 1) t (x + t • v) v) atTop
        (𝓝 (dampedStepSol B n g₀ t (x + t • v) v)) :=
      (hlim t (x + t • v) v).comp (tendsto_add_atTop_nat 1)
    have hRHS_int : Tendsto (fun k ↦ ∫ s in (0 : ℝ)..t, Real.exp (-lam * (t - s)) *
          (dampedCollisionOp B n (u k s (x + s • v)) v + lam * u k s (x + s • v) v))
        atTop (𝓝 (∫ s in (0 : ℝ)..t, Real.exp (-lam * (t - s)) *
          (dampedCollisionOp B n (dampedStepSol B n g₀ s (x + s • v)) v +
            lam * dampedStepSol B n g₀ s (x + s • v) v))) := by
      simp_rw [intervalIntegral.integral_of_le ht.1]
      refine tendsto_integral_of_dominated_convergence (fun _ ↦ lam + lam * (2 * M₀)) ?_
        ((continuousOn_const (c := lam + lam * (2 * M₀))).integrableOn_Icc.mono_set
          Set.Ioc_subset_Icc_self) ?_ ?_
      · intro k
        have hQk := (measurable_dampedCollisionOp_param hB.measurable n (hu_base k).1).2.2
        have hmap : Measurable (fun s : ℝ ↦ (s, (x + s • v, v))) :=
          (by fun_prop : Continuous _).measurable
        exact (((by fun_prop : Continuous (fun s : ℝ ↦ Real.exp (-lam * (t - s)))).measurable).mul
          ((hQk.comp hmap).add
            (measurable_const.mul ((hu_base k).1.comp hmap)))).aestronglyMeasurable
      · intro k
        refine (ae_restrict_mem measurableSet_Ioc).mono fun s hs ↦ ?_
        set y := x + s • v
        have hexp1 : Real.exp (-lam * (t - s)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [hs.2])
        have h1 : |dampedCollisionOp B n (u k s y) v| ≤ lam :=
          abs_dampedCollisionOp_le hB n
            ((hu_base k).1.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id)))
            (hu_nn k s y) v
        have h2 : u k s y v ≤ 2 * M₀ := ((hu_base k).2.2.1 s y v).trans (by
          nlinarith [Real.exp_le_one_iff.mpr (show -‖v‖ ≤ 0 by linarith [norm_nonneg v])])
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
        have h3 : |dampedCollisionOp B n (u k s y) v + lam * u k s y v| ≤
            lam + lam * (2 * M₀) := (abs_add_le _ _).trans (by
          rw [abs_mul, abs_of_nonneg hlam, abs_of_nonneg (hu_nn k s y v)]; nlinarith)
        exact (mul_le_mul hexp1 h3 (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
      · refine (ae_restrict_mem measurableSet_Ioc).mono fun s _ ↦ ?_
        set y := x + s • v
        refine Tendsto.const_mul _ ?_
        have hQ_lim : Tendsto (fun k ↦ dampedCollisionOp B n (u k s y) v) atTop
            (𝓝 (dampedCollisionOp B n (dampedStepSol B n g₀ s y) v)) := by
          rw [Metric.tendsto_atTop]
          intro ε hε
          have hgeom : Tendsto (fun k : ℕ ↦ 8 * lam * ((4 * M₀) * (1 / 2 : ℝ) ^ k))
              atTop (𝓝 0) := by
            have hhalf := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
              (by norm_num : (1 / 2 : ℝ) < 1)
            simpa only [mul_zero] using (hhalf.const_mul (4 * M₀)).const_mul (8 * lam)
          obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hgeom) ε hε
          refine ⟨N, fun k hk ↦ ?_⟩
          rw [Real.dist_eq]
          have hlip : |dampedCollisionOp B n (u k s y) v -
              dampedCollisionOp B n (dampedStepSol B n g₀ s y) v| ≤
              8 * lam * ((4 * M₀) * (1 / 2 : ℝ) ^ k) :=
            abs_dampedCollisionOp_sub_le hB n
              ((hu_base k).1.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id)))
              (hu_nn k s y)
              (hsol_meas.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id)))
              (hsol_nn s y) (fun w ↦ hlim_dist k s y w) v
          have hbound := hN k hk
          rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hbound
          exact hlip.trans_lt hbound
        exact hQ_lim.add ((hlim s y v).const_mul lam)
    have hiter_eq : ∀ k, u (k + 1) t (x + t • v) v = Real.exp (-lam * t) * g₀ x v +
        ∫ s in (0 : ℝ)..t, Real.exp (-lam * (t - s)) *
          (dampedCollisionOp B n (u k s (x + s • v)) v + lam * u k s (x + s • v) v) := fun k ↦ by
      have hdef : u (k + 1) t (x + t • v) v =
          Real.exp (-lam * min (max t 0) (dampedStepLen d n)) *
            g₀ (x + t • v - min (max t 0) (dampedStepLen d n) • v) v +
          ∫ s in (0 : ℝ)..min (max t 0) (dampedStepLen d n),
            Real.exp (-lam * (min (max t 0) (dampedStepLen d n) - s)) *
              (dampedCollisionOp B n
                (u k s (x + t • v - (min (max t 0) (dampedStepLen d n) - s) • v)) v +
                lam * u k s (x + t • v - (min (max t 0) (dampedStepLen d n) - s) • v) v) := rfl
      rw [hdef, hτt, add_sub_cancel_right]
      congr 1; refine intervalIntegral.integral_congr fun s _ ↦ ?_
      have hxy : x + t • v - (t - s) • v = x + s • v := by rw [sub_smul]; abel
      rw [hxy]
    exact tendsto_nhds_unique hLHS
      (by simpa only [← hiter_eq] using hRHS_int.const_add (Real.exp (-lam * t) * g₀ x v))
  have hmap : Measurable (fun s : ℝ ↦ (s, (x + s • v, v))) :=
    (by fun_prop : Continuous _).measurable
  have hq_int : IntervalIntegrable (fun s ↦
      dampedCollisionOp B n (dampedStepSol B n g₀ s (x + s • v)) v) volume 0 T := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hT.le]
    exact ((continuousOn_const (c := lam)).integrableOn_Icc.mono_set
      Set.Ioc_subset_Icc_self).mono' (hQ_sol_meas.comp hmap).aestronglyMeasurable
      (Eventually.of_forall fun s ↦ by
        rw [Real.norm_eq_abs]
        exact abs_dampedCollisionOp_le hB n
          (hsol_meas.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id)))
          (hsol_nn s (x + s • v)) v)
  have hu_int : IntervalIntegrable (fun s ↦ dampedStepSol B n g₀ s (x + s • v) v) volume 0 T := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hT.le]
    exact ((continuousOn_const (c := 2 * M₀)).integrableOn_Icc.mono_set
      Set.Ioc_subset_Icc_self).mono' (hsol_meas.comp hmap).aestronglyMeasurable
      ((ae_restrict_mem measurableSet_Ioc).mono fun s hs ↦ by
        rw [Real.norm_of_nonneg (hsol_nn s (x + s • v) v)]
        exact (hsol_hi s (Set.Ioc_subset_Icc_self hs) (x + s • v) v).trans (by
          nlinarith [Real.exp_le_one_iff.mpr (show -‖v‖ ≤ 0 by linarith [norm_nonneg v])]))
  intro t ht
  simpa only [h0_eq] using eq_add_integral_of_shifted_duhamel hT.le hq_int hu_int hshift_eq t ht

end LocalPicard

end MeasureTheory
