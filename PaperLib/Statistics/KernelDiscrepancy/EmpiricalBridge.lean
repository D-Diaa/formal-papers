module

public import PaperLib.Statistics.KernelDiscrepancy.HadamardMmdLimit
public import PaperLib.Statistics.KernelDiscrepancy.GaussianQuadratic
public import PaperLib.Probability.Copula.Multivariate.Measure

import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.MeasureTheory.Constructions.UnitInterval
import TauCeti.MeasureTheory.Function.L2Space

/-!
# Empirical Copula Bridge Projection and One-Dimensional IBP Identities

This module develops the functional analytic ingredients for the independence kernel-discrepancy
bridge (completed in `BridgeChiSquare`):

1. **Independence copula bridge projection** (`ProbabilityTheory.cubeCdf_indep_eq`,
   `ProbabilityTheory.continuous_cubeCdf_indep`, `ProbabilityTheory.indepBridgeProjCont`):
   computes the hypercube CDF of `(MultivariateCopula.indep d).unitProbMeasure` and defines the
   bounded linear projection on `C(Cube01 d, ℝ)` subtracting the first-order independence
   marginal terms.
2. **`L²(P_W)` integrability and centering without Fernique**: proves that
   `X := (ibpGaussianL2OpCont σ hσ).comp (indepBridgeProjCont d)` satisfies `MemLp X 2 P_W` and
   `∫ f, X f ∂P_W = 0` via Cauchy--Schwarz in the hypercube variable and Tonelli's theorem.
3. **One-dimensional Gaussian convolution IBP identities**
   (`ProbabilityTheory.ibpGaussConv`, `ProbabilityTheory.ibpGaussConvDeriv`,
   `ProbabilityTheory.oneDim_min_ibp_identity`): establishes the one-dimensional Brownian-sheet
   minimum-kernel integration-by-parts identity used by `BridgeIsometry` and `BridgeChiSquare`.
-/

public section

noncomputable section

open Filter Finset MeasureTheory InnerProductSpace
open scoped ENNReal NNReal Topology RealInnerProductSpace ProbabilityTheory

namespace ProbabilityTheory

/-! ### 1. Independence Copula CDF and Bridge Projection -/

section IndepBridgeProjection

/-- The hypercube CDF of the canonical independence copula measure on `Cube01 d` equals the
product of coordinates. -/
theorem cubeCdf_indep_eq (d : ℕ) [NeZero d] (u : Cube01 d) :
    cubeCdf ((MultivariateCopula.indep d).unitProbMeasure : Measure (Cube01 d)) u =
      ∏ r : Fin d, (u r : ℝ) := by
  rw [cubeCdf_def, cubeQuadrant_def, MultivariateCopula.unitProbMeasure_measureReal_forall_le,
    MultivariateCopula.indep_apply]

/-- Continuity of `cubeCdf ((MultivariateCopula.indep d).unitProbMeasure)`. -/
@[continuity, fun_prop]
theorem continuous_cubeCdf_indep (d : ℕ) [NeZero d] :
    Continuous (cubeCdf ((MultivariateCopula.indep d).unitProbMeasure : Measure (Cube01 d))) := by
  have heq : cubeCdf ((MultivariateCopula.indep d).unitProbMeasure : Measure (Cube01 d)) =
      fun u ↦ ∏ r : Fin d, (u r : ℝ) := funext (cubeCdf_indep_eq d)
  rw [heq]
  fun_prop

private lemma prod_unitInterval_le_one {ι : Type*} (s : Finset ι) (x : ι → unitInterval) :
    ∏ j ∈ s, (x j : ℝ) ≤ 1 := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact (mul_le_mul (x a).2.2 ih (Finset.prod_nonneg fun j _ ↦ (x j).2.1)
      zero_le_one).trans_eq (one_mul 1)

/-- Continuity of `u ↦ Function.update 1 i (ψ u)` on `Cube01 d`. -/
theorem continuous_update_one {d : ℕ} (i : Fin d)
    {ψ : Cube01 d → unitInterval} (hψ : Continuous ψ) :
    Continuous (fun u : Cube01 d ↦ Function.update (1 : Cube01 d) i (ψ u)) := by
  refine continuous_pi fun r ↦ ?_
  by_cases hr : r = i
  · subst hr
    simpa only [Function.update_self] using hψ
  · have heq : (fun u : Cube01 d ↦ Function.update (1 : Cube01 d) i (ψ u) r) =
        fun _ ↦ (1 : unitInterval) := by
      ext u
      rw [Function.update_of_ne hr]
      rfl
    rw [heq]
    exact continuous_const

private lemma continuous_indepBridgeProj_fun (d : ℕ) (f : C(Cube01 d, ℝ)) :
    Continuous (fun u : Cube01 d ↦
      f u - ∑ i : Fin d,
        (∏ j ∈ Finset.univ.erase i, (u j : ℝ)) * f (Function.update 1 i (u i))) := by
  have hterm (i : Fin d) : Continuous (fun u : Cube01 d ↦
      (∏ j ∈ Finset.univ.erase i, (u j : ℝ)) * f (Function.update 1 i (u i))) := by
    have hupd := continuous_update_one i (continuous_apply i)
    have hprod : Continuous (fun u : Cube01 d ↦ ∏ j ∈ Finset.univ.erase i, (u j : ℝ)) := by
      fun_prop
    exact hprod.mul (f.continuous.comp hupd)
  fun_prop

private def indepBridgeProjLinearMap (d : ℕ) : C(Cube01 d, ℝ) →ₗ[ℝ] C(Cube01 d, ℝ) where
  toFun f :=
    ⟨fun u ↦ f u - ∑ i : Fin d,
        (∏ j ∈ Finset.univ.erase i, (u j : ℝ)) * f (Function.update 1 i (u i)),
      continuous_indepBridgeProj_fun d f⟩
  map_add' f g := by
    ext u
    simp only [ContinuousMap.coe_mk, ContinuousMap.add_apply, mul_add, Finset.sum_add_distrib]
    ring
  map_smul' c f := by
    ext u
    simp only [ContinuousMap.coe_mk, RingHom.id_apply, ContinuousMap.smul_apply, smul_eq_mul]
    have hsum : ∑ i : Fin d,
        (∏ j ∈ Finset.univ.erase i, (u j : ℝ)) * (c * f (Function.update 1 i (u i))) =
        c * ∑ i : Fin d,
          (∏ j ∈ Finset.univ.erase i, (u j : ℝ)) * f (Function.update 1 i (u i)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hsum]
    ring

/-- Continuous linear empirical copula projection on `C(Cube01 d, ℝ)` under independence,
sending `f` to `u ↦ f u - ∑ i : Fin d, (∏ j ≠ i, u j) * f (update 1 i (u i))`. -/
def indepBridgeProjCont (d : ℕ) : C(Cube01 d, ℝ) →L[ℝ] C(Cube01 d, ℝ) :=
  (indepBridgeProjLinearMap d).mkContinuous (1 + (d : ℝ)) fun f ↦ by
    refine (ContinuousMap.norm_le _ (by positivity)).mpr fun u ↦ ?_
    simp only [indepBridgeProjLinearMap, LinearMap.coe_mk, AddHom.coe_mk, ContinuousMap.coe_mk,
      Real.norm_eq_abs]
    have hsum_bd : |∑ i : Fin d,
        (∏ j ∈ Finset.univ.erase i, (u j : ℝ)) * f (Function.update 1 i (u i))| ≤
        (d : ℝ) * ‖f‖ := by
      calc |∑ i : Fin d,
            (∏ j ∈ Finset.univ.erase i, (u j : ℝ)) * f (Function.update 1 i (u i))|
          ≤ ∑ i : Fin d,
              |(∏ j ∈ Finset.univ.erase i, (u j : ℝ)) * f (Function.update 1 i (u i))| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _i : Fin d, ‖f‖ := by
            refine Finset.sum_le_sum fun i _ ↦ ?_
            rw [abs_mul]
            have hp0 : 0 ≤ ∏ j ∈ Finset.univ.erase i, (u j : ℝ) :=
              Finset.prod_nonneg fun j _ ↦ (u j).2.1
            have hp1 : ∏ j ∈ Finset.univ.erase i, (u j : ℝ) ≤ 1 :=
              prod_unitInterval_le_one _ u
            calc |∏ j ∈ Finset.univ.erase i, (u j : ℝ)| * |f (Function.update 1 i (u i))|
                ≤ 1 * ‖f‖ := mul_le_mul (by rwa [abs_of_nonneg hp0])
                    (f.norm_coe_le_norm _) (abs_nonneg _) zero_le_one
              _ = ‖f‖ := one_mul _
        _ = (d : ℝ) * ‖f‖ := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    calc |f u - ∑ i : Fin d,
          (∏ j ∈ Finset.univ.erase i, (u j : ℝ)) * f (Function.update 1 i (u i))|
        ≤ |f u| + |∑ i : Fin d,
            (∏ j ∈ Finset.univ.erase i, (u j : ℝ)) * f (Function.update 1 i (u i))| :=
          abs_sub _ _
      _ ≤ ‖f‖ + (d : ℝ) * ‖f‖ := add_le_add (f.norm_coe_le_norm u) hsum_bd
      _ = (1 + (d : ℝ)) * ‖f‖ := by ring

theorem indepBridgeProjCont_def (d : ℕ) (f : C(Cube01 d, ℝ)) :
    (indepBridgeProjCont d f : Cube01 d → ℝ) = fun u ↦
      f u - ∑ i : Fin d,
        (∏ j ∈ Finset.univ.erase i, (u j : ℝ)) * f (Function.update 1 i (u i)) := by
  rfl

@[simp, grind =]
theorem indepBridgeProjCont_apply (d : ℕ) (f : C(Cube01 d, ℝ)) (u : Cube01 d) :
    indepBridgeProjCont d f u =
      f u - ∑ i : Fin d,
        (∏ j ∈ Finset.univ.erase i, (u j : ℝ)) * f (Function.update 1 i (u i)) := by
  rfl

end IndepBridgeProjection

/-! ### 2. `L²(P_W)` Integrability and Mean-Zero Property Without Fernique -/

section BridgeProcessMemLp

private lemma exp_sub_one_sq_memLp {σ : ℝ} (hσ : 0 < σ) :
    MemLp (fun t : ℝ ↦ Real.exp (-(1 - t) ^ 2 / σ ^ 2)) 2 volume := by
  have heq : (fun t : ℝ ↦ Real.exp (-(1 - t) ^ 2 / σ ^ 2)) =
      fun t ↦ Real.exp (-(1 / σ ^ 2) * (t - 1) ^ 2) := by
    ext t; congr 1; ring
  rw [heq]
  have h1 : Integrable (fun t : ℝ ↦ (Real.exp (-(1 / σ ^ 2) * (t - 1) ^ 2)) ^ 2) volume := by
    have h2 : (fun t : ℝ ↦ (Real.exp (-(1 / σ ^ 2) * (t - 1) ^ 2)) ^ 2) =
        fun t ↦ Real.exp (-(2 / σ ^ 2) * (t - 1) ^ 2) := by
      ext t; rw [← Real.exp_nat_mul]; congr 1; ring
    rw [h2]
    exact (integrable_exp_neg_mul_sq (by positivity : 0 < 2 / σ ^ 2)).comp_sub_right 1
  exact (memLp_two_iff_integrable_sq (by fun_prop : Continuous fun t : ℝ ↦
    Real.exp (-(1 / σ ^ 2) * (t - 1) ^ 2)).aestronglyMeasurable).mpr h1

/-- Uniform bound `|(-2t/σ²) exp(-t²/σ²)| ≤ 2/σ` for `σ > 0`. -/
theorem abs_deriv_gaussian_le {σ : ℝ} (hσ : 0 < σ) (t : ℝ) :
    |(-2 * t / σ ^ 2) * Real.exp (-t ^ 2 / σ ^ 2)| ≤ 2 / σ := by
  let s : ℝ := t / σ
  have heq : (-2 * t / σ ^ 2) * Real.exp (-t ^ 2 / σ ^ 2) =
      -(2 / σ) * (s * Real.exp (-s ^ 2)) := by
    simp only [s]; field_simp [hσ.ne']
  rw [heq, abs_mul, abs_neg, abs_of_pos (by positivity : 0 < 2 / σ), abs_mul,
    abs_of_pos (Real.exp_pos (-s ^ 2))]
  have h1 : |s| ≤ s ^ 2 + 1 := by nlinarith [sq_nonneg (|s| - 1), sq_abs s]
  have h2 : s ^ 2 + 1 ≤ Real.exp (s ^ 2) := Real.add_one_le_exp (s ^ 2)
  have h3 : |s| * Real.exp (-s ^ 2) ≤ 1 := by
    calc |s| * Real.exp (-s ^ 2) ≤ Real.exp (s ^ 2) * Real.exp (-s ^ 2) :=
          mul_le_mul_of_nonneg_right (h1.trans h2) (Real.exp_pos _).le
      _ = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  simpa only [mul_one] using mul_le_mul_of_nonneg_left h3 (by positivity : 0 ≤ 2 / σ)

private lemma deriv_gaussian_memLp {σ : ℝ} (hσ : 0 < σ) :
    MemLp (fun t : ℝ ↦ (-2 * t / σ ^ 2) * Real.exp (-t ^ 2 / σ ^ 2)) 2 volume := by
  have hsq_int : Integrable
      (fun t : ℝ ↦ ((-2 * t / σ ^ 2) * Real.exp (-t ^ 2 / σ ^ 2)) ^ 2) volume := by
    have heq : (fun t : ℝ ↦ ((-2 * t / σ ^ 2) * Real.exp (-t ^ 2 / σ ^ 2)) ^ 2) =
        fun t ↦ (4 / σ ^ 4) * (t ^ 2 * Real.exp (-(2 / σ ^ 2) * t ^ 2)) := by
      ext t
      rw [mul_pow, ← Real.exp_nat_mul]
      ring_nf
    rw [heq]
    have hmul : Integrable (fun t : ℝ ↦ t ^ 2 * Real.exp (-(2 / σ ^ 2) * t ^ 2)) volume := by
      have hg : Integrable (fun t : ℝ ↦ σ ^ 2 * Real.exp (-(1 / σ ^ 2) * t ^ 2)) volume :=
        (integrable_exp_neg_mul_sq (by positivity)).const_mul (σ ^ 2)
      refine hg.mono' (by fun_prop) (ae_of_all _ fun t ↦ ?_)
      rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg t) (Real.exp_pos _).le)]
      have hsub : -(2 / σ ^ 2) * t ^ 2 = -(1 / σ ^ 2) * t ^ 2 + -(t / σ) ^ 2 := by ring
      rw [hsub, Real.exp_add]
      have hpoly : t ^ 2 * Real.exp (-(t / σ) ^ 2) ≤ σ ^ 2 := by
        have hp : (t / σ) ^ 2 + 1 ≤ Real.exp ((t / σ) ^ 2) := Real.add_one_le_exp _
        have hle : (t / σ) ^ 2 * Real.exp (-(t / σ) ^ 2) ≤ 1 := by
          calc (t / σ) ^ 2 * Real.exp (-(t / σ) ^ 2)
              ≤ Real.exp ((t / σ) ^ 2) * Real.exp (-(t / σ) ^ 2) :=
                mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le
            _ = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
        calc t ^ 2 * Real.exp (-(t / σ) ^ 2)
            = σ ^ 2 * ((t / σ) ^ 2 * Real.exp (-(t / σ) ^ 2)) := by field_simp [hσ.ne']
          _ ≤ σ ^ 2 * 1 := mul_le_mul_of_nonneg_left hle (sq_nonneg σ)
          _ = σ ^ 2 := mul_one _
      calc t ^ 2 * (Real.exp (-(1 / σ ^ 2) * t ^ 2) * Real.exp (-(t / σ) ^ 2))
          = (t ^ 2 * Real.exp (-(t / σ) ^ 2)) * Real.exp (-(1 / σ ^ 2) * t ^ 2) := by ring
        _ ≤ σ ^ 2 * Real.exp (-(1 / σ ^ 2) * t ^ 2) :=
            mul_le_mul_of_nonneg_right hpoly (Real.exp_pos _).le
    exact hmul.const_mul (4 / σ ^ 4)
  exact (memLp_two_iff_integrable_sq (by fun_prop : Continuous fun t : ℝ ↦
    (-2 * t / σ ^ 2) * Real.exp (-t ^ 2 / σ ^ 2)).aestronglyMeasurable).mpr hsq_int

/-- Tensor-product IBP kernel factor for subset `S` on `EuclideanSpace ℝ (Fin d) × Cube01 d`. -/
def ibpKernelProd (σ : ℝ) {d : ℕ} (S : Finset (Fin d))
    (w : EuclideanSpace ℝ (Fin d)) (u : Cube01 d) : ℝ :=
  (∏ r ∈ Sᶜ, Real.exp (-(1 - w r) ^ 2 / σ ^ 2)) *
    (∏ r ∈ S, (-2 * ((u r : ℝ) - w r) / σ ^ 2) * Real.exp (-((u r : ℝ) - w r) ^ 2 / σ ^ 2))

theorem ibpKernelProd_def (σ : ℝ) {d : ℕ} (S : Finset (Fin d))
    (w : EuclideanSpace ℝ (Fin d)) (u : Cube01 d) :
    ibpKernelProd σ S w u =
      (∏ r ∈ Sᶜ, Real.exp (-(1 - w r) ^ 2 / σ ^ 2)) *
        (∏ r ∈ S, (-2 * ((u r : ℝ) - w r) / σ ^ 2) *
          Real.exp (-((u r : ℝ) - w r) ^ 2 / σ ^ 2)) := by rfl

/-- Continuity of `ibpKernelProd σ S` in `(w, u)`. -/
theorem continuous_ibpKernelProd {d : ℕ} (σ : ℝ) (S : Finset (Fin d)) :
    Continuous (fun p : EuclideanSpace ℝ (Fin d) × Cube01 d ↦ ibpKernelProd σ S p.1 p.2) := by
  have hc1 (r : Fin d) : Continuous (fun p : EuclideanSpace ℝ (Fin d) × Cube01 d ↦
      Real.exp (-(1 - p.1 r) ^ 2 / σ ^ 2)) :=
    (by fun_prop : Continuous fun t : ℝ ↦ Real.exp (-(1 - t) ^ 2 / σ ^ 2)).comp
      ((PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) r).comp continuous_fst)
  have hc2 (r : Fin d) : Continuous (fun p : EuclideanSpace ℝ (Fin d) × Cube01 d ↦
      (-2 * ((p.2 r : ℝ) - p.1 r) / σ ^ 2) * Real.exp (-((p.2 r : ℝ) - p.1 r) ^ 2 / σ ^ 2)) :=
    (by fun_prop : Continuous fun t : ℝ ↦ (-2 * t / σ ^ 2) * Real.exp (-t ^ 2 / σ ^ 2)).comp
      ((continuous_subtype_val.comp ((continuous_apply r).comp continuous_snd)).sub
        ((PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) r).comp continuous_fst))
  change Continuous (fun p : EuclideanSpace ℝ (Fin d) × Cube01 d ↦
    (∏ r ∈ Sᶜ, Real.exp (-(1 - p.1 r) ^ 2 / σ ^ 2)) *
      (∏ r ∈ S, (-2 * ((p.2 r : ℝ) - p.1 r) / σ ^ 2) *
        Real.exp (-((p.2 r : ℝ) - p.1 r) ^ 2 / σ ^ 2)))
  fun_prop

private lemma integrable_sq_ibpKernelProd {d : ℕ} {σ : ℝ} (hσ : 0 < σ) (S : Finset (Fin d)) :
    Integrable (fun p : EuclideanSpace ℝ (Fin d) × Cube01 d ↦ (ibpKernelProd σ S p.1 p.2) ^ 2)
      (volume.prod (volume : Measure (Cube01 d))) := by
  let c0 : ℝ := ∫ t : ℝ, (Real.exp (-(1 - t) ^ 2 / σ ^ 2)) ^ 2
  let c1 : ℝ := ∫ t : ℝ, ((-2 * t / σ ^ 2) * Real.exp (-t ^ 2 / σ ^ 2)) ^ 2
  have h0_mem := exp_sub_one_sq_memLp hσ
  have h1_mem := deriv_gaussian_memLp hσ
  have h0_int : Integrable (fun t : ℝ ↦ (Real.exp (-(1 - t) ^ 2 / σ ^ 2)) ^ 2) volume :=
    (memLp_two_iff_integrable_sq h0_mem.aestronglyMeasurable).mp h0_mem
  have h1_int :
      Integrable (fun t : ℝ ↦ ((-2 * t / σ ^ 2) * Real.exp (-t ^ 2 / σ ^ 2)) ^ 2) volume :=
    (memLp_two_iff_integrable_sq h1_mem.aestronglyMeasurable).mp h1_mem
  have h_u (u : Cube01 d) :
      Integrable (fun w : EuclideanSpace ℝ (Fin d) ↦ (ibpKernelProd σ S w u) ^ 2) volume ∧
        ∫ w : EuclideanSpace ℝ (Fin d), (ibpKernelProd σ S w u) ^ 2 =
          c0 ^ Sᶜ.card * c1 ^ S.card := by
    let g : Fin d → ℝ → ℝ := fun r t ↦
      if r ∈ S then (-2 * ((u r : ℝ) - t) / σ ^ 2) * Real.exp (-((u r : ℝ) - t) ^ 2 / σ ^ 2)
      else Real.exp (-(1 - t) ^ 2 / σ ^ 2)
    have hfactor (w : EuclideanSpace ℝ (Fin d)) :
        (ibpKernelProd σ S w u) ^ 2 = ∏ r : Fin d, (g r (w r)) ^ 2 := by
      rw [ibpKernelProd, mul_pow, ← Finset.prod_pow, ← Finset.prod_pow,
        ← Finset.prod_compl_mul_prod S (fun r ↦ (g r (w r)) ^ 2)]
      congr 1
      · refine Finset.prod_congr rfl fun r hr ↦ ?_
        rw [Finset.mem_compl] at hr
        simp [g, hr]
      · refine Finset.prod_congr rfl fun r hr ↦ ?_
        simp [g, hr]
    have hg_int (r : Fin d) : Integrable (fun t : ℝ ↦ (g r t) ^ 2) volume := by
      by_cases hr : r ∈ S
      · simp only [g, ite_eq_left_iff.mpr fun h ↦ absurd hr h]
        have hme := (MeasurableEquiv.subLeft (u r : ℝ)).measurableEmbedding
        exact ((Measure.measurePreserving_sub_left volume (u r : ℝ)).integrable_comp_emb hme).mpr
          h1_int
      · simp only [g, ite_eq_right_iff.mpr fun h ↦ absurd h hr]
        exact h0_int
    have hpi_int : Integrable (fun x : Fin d → ℝ ↦ ∏ r : Fin d, (g r (x r)) ^ 2)
        (Measure.pi fun _ : Fin d ↦ (volume : Measure ℝ)) :=
      Integrable.fintype_prod hg_int
    have hme := (toEuclidean d).symm.toHomeomorph.isClosedEmbedding.measurableEmbedding
    have hmp := volume_preserving_toEuclidean_symm d
    have hw_int : Integrable (fun w : EuclideanSpace ℝ (Fin d) ↦ (ibpKernelProd σ S w u) ^ 2)
        volume := by
      have heq : (fun w : EuclideanSpace ℝ (Fin d) ↦ (ibpKernelProd σ S w u) ^ 2) =
          (fun x : Fin d → ℝ ↦ ∏ r : Fin d, (g r (x r)) ^ 2) ∘ (toEuclidean d).symm := by
        ext w; simp only [Function.comp_def, hfactor, toEuclidean_symm_apply]
      rw [heq]
      exact (hmp.integrable_comp_emb hme).mpr hpi_int
    refine ⟨hw_int, ?_⟩
    have heq : (fun w : EuclideanSpace ℝ (Fin d) ↦ (ibpKernelProd σ S w u) ^ 2) =
        fun w ↦ (fun x : Fin d → ℝ ↦ ∏ r : Fin d, (g r (x r)) ^ 2)
          ((toEuclidean d).symm.toHomeomorph w) := by
      ext w
      simp only [hfactor]
      refine Finset.prod_congr rfl fun r _ ↦ ?_
      rw [← toEuclidean_symm_apply d w r]
      rfl
    have hmap_int := hme.integral_map (μ := (volume : Measure (EuclideanSpace ℝ (Fin d))))
      (g := fun x : Fin d → ℝ ↦ ∏ r : Fin d, (g r (x r)) ^ 2)
    rw [heq, ← hmap_int]
    change ∫ x : Fin d → ℝ, ∏ r : Fin d, (g r (x r)) ^ 2 ∂(volume.map (toEuclidean d).symm) = _
    rw [hmp.map_eq]
    change ∫ x : Fin d → ℝ, ∏ r : Fin d, (g r (x r)) ^ 2
        ∂(Measure.pi fun _ : Fin d ↦ (volume : Measure ℝ)) = _
    rw [integral_fintype_prod_eq_prod (E := fun _ : Fin d ↦ ℝ) (fun r t ↦ (g r t) ^ 2),
      ← Finset.prod_compl_mul_prod S]
    congr 1
    · rw [← Finset.prod_const]
      refine Finset.prod_congr rfl fun r hr ↦ ?_
      rw [Finset.mem_compl] at hr
      simp only [g, ite_eq_right_iff.mpr fun h ↦ absurd h hr]; rfl
    · rw [← Finset.prod_const]
      refine Finset.prod_congr rfl fun r hr ↦ ?_
      simp only [g, ite_eq_left_iff.mpr fun h ↦ absurd hr h]
      exact integral_sub_left_eq_self
        (fun s : ℝ ↦ ((-2 * s / σ ^ 2) * Real.exp (-s ^ 2 / σ ^ 2)) ^ 2) volume (u r : ℝ)
  refine (integrable_prod_iff' ((continuous_ibpKernelProd σ S).pow 2).aestronglyMeasurable).mpr ?_
  refine ⟨ae_of_all _ fun u ↦ (h_u u).1, ?_⟩
  refine (integrable_const (c0 ^ Sᶜ.card * c1 ^ S.card)).congr (ae_of_all _ fun u ↦ ?_)
  dsimp only
  simp only [Pi.pow_apply, Real.norm_of_nonneg (sq_nonneg _), (h_u u).2]

private lemma sq_integral_mul_le_of_memLp {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f g : α → ℝ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    (∫ x, f x * g x ∂μ) ^ 2 ≤ (∫ x, (f x) ^ 2 ∂μ) * (∫ x, (g x) ^ 2 ∂μ) := by
  have h1 : (∫ x, f x * g x ∂μ) = ⟪hf.toLp f, hg.toLp g⟫_ℝ := by
    rw [L2.inner_toLp (hf.toLp f) hg]
    refine integral_congr_ae (hf.coeFn_toLp.mono fun x hx ↦ ?_)
    dsimp only; rw [← hx, RCLike.inner_apply, conj_trivial, mul_comm]
  have hnorm (u : α → ℝ) (hu : MemLp u 2 μ) : ‖hu.toLp u‖ ^ 2 = ∫ x, (u x) ^ 2 ∂μ := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    refine integral_congr_ae (hu.coeFn_toLp.mono fun x hx ↦ ?_)
    dsimp only; rw [hx, RCLike.inner_apply, conj_trivial, sq]
  calc (∫ x, f x * g x ∂μ) ^ 2 = ⟪hf.toLp f, hg.toLp g⟫_ℝ ^ 2 := by rw [h1]
    _ ≤ (‖hf.toLp f‖ * ‖hg.toLp g‖) ^ 2 := by
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm _ _) 2
    _ = ‖hf.toLp f‖ ^ 2 * ‖hg.toLp g‖ ^ 2 := mul_pow _ _ _
    _ = (∫ x, (f x) ^ 2 ∂μ) * (∫ x, (g x) ^ 2 ∂μ) := by rw [hnorm f hf, hnorm g hg]

/-- Continuity of the coordinate-slice map `u ↦ fun r ↦ if r ∈ S then u r else 1`. -/
theorem continuous_slice {d : ℕ} (S : Finset (Fin d)) :
    Continuous (fun u : Cube01 d ↦ fun r ↦ if r ∈ S then u r else (1 : unitInterval)) := by
  refine continuous_pi fun r ↦ ?_
  by_cases hr : r ∈ S <;> simp [hr, continuous_apply, continuous_const]

private lemma norm_sq_ibpGaussianL2OpCont_le {d : ℕ} {σ : ℝ} (hσ : 0 < σ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ f : C(Cube01 d, ℝ),
      ‖ibpGaussianL2OpCont σ hσ f‖ ^ 2 ≤
        C * ∑ S : Finset (Fin d), ∫ u : Cube01 d, (f (fun r ↦ if r ∈ S then u r else 1)) ^ 2 := by
  let scale : ℝ := (Real.sqrt (σ * Real.sqrt (Real.pi / 2)))⁻¹ ^ d
  let KS : Finset (Fin d) → ℝ := fun S ↦
    ∫ p : EuclideanSpace ℝ (Fin d) × Cube01 d, (ibpKernelProd σ S p.1 p.2) ^ 2
  let Kmax : ℝ := ∑ S : Finset (Fin d), KS S
  have hKS_nn (S : Finset (Fin d)) : 0 ≤ KS S := integral_nonneg fun _ ↦ sq_nonneg _
  have hKmax_nn : 0 ≤ Kmax := Finset.sum_nonneg fun S _ ↦ hKS_nn S
  refine ⟨scale ^ 2 * (2 ^ d : ℝ) * Kmax, by positivity, fun f ↦ ?_⟩
  have hae := ibpGaussianL2OpCont_ae_eq hσ f
  have hnorm_sq : ‖ibpGaussianL2OpCont σ hσ f‖ ^ 2 =
      scale ^ 2 * ∫ w : EuclideanSpace ℝ (Fin d), (ibpGaussianEval d σ w f) ^ 2 := by
    have h1 : ‖ibpGaussianL2OpCont σ hσ f‖ ^ 2 =
        ∫ w : EuclideanSpace ℝ (Fin d),
          ((ibpGaussianL2OpCont σ hσ f : EuclideanSpace ℝ (Fin d) → ℝ) w) ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, L2.inner_def]
      refine integral_congr_ae (ae_of_all _ fun w ↦ ?_)
      dsimp only; rw [RCLike.inner_apply, conj_trivial, sq]
    rw [h1]
    have hae_sq : (fun w : EuclideanSpace ℝ (Fin d) ↦
        ((ibpGaussianL2OpCont σ hσ f : EuclideanSpace ℝ (Fin d) → ℝ) w) ^ 2) =ᵐ[volume]
        fun w ↦ scale ^ 2 * (ibpGaussianEval d σ w f) ^ 2 := by
      filter_upwards [hae] with w hw
      rw [hw, mul_pow]
    rw [integral_congr_ae hae_sq, integral_const_mul]
  have hsq_int : Integrable (fun w : EuclideanSpace ℝ (Fin d) ↦
      (ibpGaussianEval d σ w f) ^ 2) volume := by
    have hmem : MemLp (ibpGaussianL2OpCont σ hσ f : EuclideanSpace ℝ (Fin d) → ℝ) 2 volume :=
      Lp.memLp _
    have hint : Integrable (fun w : EuclideanSpace ℝ (Fin d) ↦
        ((ibpGaussianL2OpCont σ hσ f : EuclideanSpace ℝ (Fin d) → ℝ) w) ^ 2) volume :=
      (memLp_two_iff_integrable_sq hmem.aestronglyMeasurable).mp hmem
    have hscale_pos : 0 < scale := by positivity
    have heq : (fun w : EuclideanSpace ℝ (Fin d) ↦ (ibpGaussianEval d σ w f) ^ 2) =ᵐ[volume]
        fun w ↦ (scale ^ 2)⁻¹ *
          ((ibpGaussianL2OpCont σ hσ f : EuclideanSpace ℝ (Fin d) → ℝ) w) ^ 2 := by
      filter_upwards [hae] with w hw
      rw [hw, mul_pow, inv_mul_cancel_left₀ (pow_ne_zero 2 hscale_pos.ne')]
    exact (hint.const_mul _).congr heq.symm
  have hterm_int (S : Finset (Fin d)) :
      Integrable (fun w : EuclideanSpace ℝ (Fin d) ↦
        (∫ u : Cube01 d, ibpKernelProd σ S w u * f (fun r ↦ if r ∈ S then u r else 1)) ^ 2)
        volume := by
    have hprod_int := (integrable_sq_ibpKernelProd hσ S).integral_prod_left
    have hmeas_w : AEStronglyMeasurable (fun w : EuclideanSpace ℝ (Fin d) ↦
        (∫ u : Cube01 d, ibpKernelProd σ S w u *
          f (fun r ↦ if r ∈ S then u r else 1)) ^ 2) volume := by
      have hc_p : Continuous (fun p : EuclideanSpace ℝ (Fin d) × Cube01 d ↦
          ibpKernelProd σ S p.1 p.2 * f (fun r ↦ if r ∈ S then p.2 r else 1)) :=
        (continuous_ibpKernelProd σ S).mul
          (f.continuous.comp ((continuous_slice S).comp continuous_snd))
      exact hc_p.aestronglyMeasurable.integral_prod_right'.pow 2
    refine (hprod_int.const_mul (‖f‖ ^ 2)).mono' hmeas_w (ae_of_all _ fun w ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have hm1 : MemLp (fun u : Cube01 d ↦ ibpKernelProd σ S w u) 2 volume :=
      ((continuous_ibpKernelProd σ S).comp
        (continuous_const.prodMk continuous_id)).memLp_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hm2 : MemLp (fun u : Cube01 d ↦ f (fun r ↦ if r ∈ S then u r else 1)) 2 volume :=
      (f.continuous.comp (continuous_slice S)).memLp_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hcs := sq_integral_mul_le_of_memLp hm1 hm2
    have hfu : ∫ u : Cube01 d, (f (fun r ↦ if r ∈ S then u r else 1)) ^ 2 ≤ ‖f‖ ^ 2 := by
      calc ∫ u : Cube01 d, (f (fun r ↦ if r ∈ S then u r else 1)) ^ 2
          ≤ ∫ _u : Cube01 d, ‖f‖ ^ 2 := by
            refine integral_mono hm2.integrable_sq (integrable_const _) fun u ↦ ?_
            rw [← sq_abs]
            exact pow_le_pow_left₀ (abs_nonneg _) (f.norm_coe_le_norm _) 2
        _ = ‖f‖ ^ 2 := by rw [integral_const, probReal_univ, smul_eq_mul, one_mul]
    calc (∫ u : Cube01 d, ibpKernelProd σ S w u * f (fun r ↦ if r ∈ S then u r else 1)) ^ 2
        ≤ (∫ u : Cube01 d, (ibpKernelProd σ S w u) ^ 2) *
            (∫ u : Cube01 d, (f (fun r ↦ if r ∈ S then u r else 1)) ^ 2) := hcs
      _ ≤ (∫ u : Cube01 d, (ibpKernelProd σ S w u) ^ 2) * ‖f‖ ^ 2 :=
          mul_le_mul_of_nonneg_left hfu (integral_nonneg fun _ ↦ sq_nonneg _)
      _ = ‖f‖ ^ 2 * ∫ u : Cube01 d, (ibpKernelProd σ S w u) ^ 2 := mul_comm _ _
  have hpt (w : EuclideanSpace ℝ (Fin d)) :
      (ibpGaussianEval d σ w f) ^ 2 ≤
        (2 ^ d : ℝ) * ∑ S : Finset (Fin d),
          (∫ u : Cube01 d, ibpKernelProd σ S w u * f (fun r ↦ if r ∈ S then u r else 1)) ^ 2 := by
    have heq : ibpGaussianEval d σ w f = ∑ S : Finset (Fin d),
        (-1 : ℝ) ^ S.card *
          (∫ u : Cube01 d, ibpKernelProd σ S w u * f (fun r ↦ if r ∈ S then u r else 1)) := by
      simp only [ibpGaussianEval_def]
      refine Finset.sum_congr rfl fun S _ ↦ ?_
      rw [mul_assoc, ← integral_const_mul]
      congr 1
      refine integral_congr_ae (ae_of_all _ fun u ↦ ?_)
      simp only [ibpKernelProd]; ring
    rw [heq]
    have hsq := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Finset (Fin d))))
      (f := fun S ↦ (-1 : ℝ) ^ S.card *
        (∫ u : Cube01 d, ibpKernelProd σ S w u * f (fun r ↦ if r ∈ S then u r else 1)))
    have hcard : ((Finset.univ : Finset (Finset (Fin d))).card : ℝ) = (2 ^ d : ℝ) := by
      simp [Finset.card_univ, Fintype.card_finset]
    rw [hcard] at hsq
    refine hsq.trans_eq ?_
    congr 1
    refine Finset.sum_congr rfl fun S _ ↦ ?_
    rw [mul_pow, ← pow_mul, mul_comm S.card 2, pow_mul, neg_one_sq, one_pow, one_mul]
  have hint_w :
      ∫ w : EuclideanSpace ℝ (Fin d), (ibpGaussianEval d σ w f) ^ 2 ≤
        (2 ^ d : ℝ) * Kmax *
          ∑ S : Finset (Fin d), ∫ u : Cube01 d, (f (fun r ↦ if r ∈ S then u r else 1)) ^ 2 := by
    calc ∫ w : EuclideanSpace ℝ (Fin d), (ibpGaussianEval d σ w f) ^ 2
        ≤ ∫ w : EuclideanSpace ℝ (Fin d), (2 ^ d : ℝ) * ∑ S : Finset (Fin d),
            (∫ u : Cube01 d, ibpKernelProd σ S w u * f (fun r ↦ if r ∈ S then u r else 1)) ^ 2 := by
          refine integral_mono hsq_int
            ((integrable_finsetSum Finset.univ fun S _ ↦ hterm_int S).const_mul _) hpt
      _ = (2 ^ d : ℝ) * ∑ S : Finset (Fin d), ∫ w : EuclideanSpace ℝ (Fin d),
            (∫ u : Cube01 d, ibpKernelProd σ S w u * f (fun r ↦ if r ∈ S then u r else 1)) ^ 2 := by
          rw [integral_const_mul, integral_finsetSum Finset.univ fun S _ ↦ hterm_int S]
      _ ≤ (2 ^ d : ℝ) * ∑ S : Finset (Fin d),
            Kmax * ∫ u : Cube01 d, (f (fun r ↦ if r ∈ S then u r else 1)) ^ 2 := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun S _ ↦ ?_) (by positivity)
          have hm2 : MemLp (fun u : Cube01 d ↦ f (fun r ↦ if r ∈ S then u r else 1)) 2 volume :=
            (f.continuous.comp (continuous_slice S)).memLp_of_hasCompactSupport
              (HasCompactSupport.of_compactSpace _)
          have hcs_w (w : EuclideanSpace ℝ (Fin d)) :
              (∫ u : Cube01 d, ibpKernelProd σ S w u * f (fun r ↦ if r ∈ S then u r else 1)) ^ 2 ≤
                (∫ u : Cube01 d, (ibpKernelProd σ S w u) ^ 2) *
                  ∫ u : Cube01 d, (f (fun r ↦ if r ∈ S then u r else 1)) ^ 2 := by
            have hm1 : MemLp (fun u : Cube01 d ↦ ibpKernelProd σ S w u) 2 volume :=
              ((continuous_ibpKernelProd σ S).comp
                (continuous_const.prodMk continuous_id)).memLp_of_hasCompactSupport
                (HasCompactSupport.of_compactSpace _)
            exact sq_integral_mul_le_of_memLp hm1 hm2
          calc ∫ w : EuclideanSpace ℝ (Fin d),
                (∫ u : Cube01 d, ibpKernelProd σ S w u * f (fun r ↦ if r ∈ S then u r else 1)) ^ 2
              ≤ ∫ w : EuclideanSpace ℝ (Fin d),
                  (∫ u : Cube01 d, (ibpKernelProd σ S w u) ^ 2) *
                    ∫ u : Cube01 d, (f (fun r ↦ if r ∈ S then u r else 1)) ^ 2 :=
                integral_mono (hterm_int S)
                  ((integrable_sq_ibpKernelProd hσ S).integral_prod_left.mul_const _) hcs_w
            _ = KS S * ∫ u : Cube01 d, (f (fun r ↦ if r ∈ S then u r else 1)) ^ 2 := by
                rw [integral_mul_const]
                congr 1
                exact (integral_prod _ (integrable_sq_ibpKernelProd hσ S)).symm
            _ ≤ Kmax * ∫ u : Cube01 d, (f (fun r ↦ if r ∈ S then u r else 1)) ^ 2 :=
                mul_le_mul_of_nonneg_right
                  (Finset.single_le_sum (fun T _ ↦ hKS_nn T) (Finset.mem_univ S))
                  (integral_nonneg fun _ ↦ sq_nonneg _)
      _ = (2 ^ d : ℝ) * Kmax *
            ∑ S : Finset (Fin d), ∫ u : Cube01 d, (f (fun r ↦ if r ∈ S then u r else 1)) ^ 2 := by
          rw [← Finset.mul_sum]; ring
  rw [hnorm_sq]
  calc scale ^ 2 * ∫ w : EuclideanSpace ℝ (Fin d), (ibpGaussianEval d σ w f) ^ 2
      ≤ scale ^ 2 * ((2 ^ d : ℝ) * Kmax *
          ∑ S : Finset (Fin d), ∫ u : Cube01 d, (f (fun r ↦ if r ∈ S then u r else 1)) ^ 2) :=
        mul_le_mul_of_nonneg_left hint_w (sq_nonneg _)
    _ = scale ^ 2 * (2 ^ d : ℝ) * Kmax *
          ∑ S : Finset (Fin d), ∫ u : Cube01 d, (f (fun r ↦ if r ∈ S then u r else 1)) ^ 2 := by
        ring

/-- Joint continuity of `(f, u) ↦ f (φ u)` on `C(Cube01 d, ℝ) × Cube01 d`. -/
theorem continuous_eval_comp {d : ℕ} {φ : Cube01 d → Cube01 d} (hφ : Continuous φ) :
    Continuous (fun p : C(Cube01 d, ℝ) × Cube01 d ↦ p.1 (φ p.2)) := by
  refine continuous_iff_continuousAt.mpr fun ⟨f₀, u₀⟩ ↦ Metric.continuousAt_iff.mpr fun ε hε ↦ ?_
  obtain ⟨δ₁, hδ₁, hf₀⟩ := Metric.continuousAt_iff.mp (f₀.continuous.comp hφ).continuousAt
    (ε / 2) (half_pos hε)
  refine ⟨min (ε / 2) δ₁, lt_min (half_pos hε) hδ₁, fun ⟨f, u⟩ hdist ↦ ?_⟩
  have hf_dist : dist f f₀ < ε / 2 :=
    (lt_of_le_of_lt (le_max_left _ _) hdist).trans_le (min_le_left _ _)
  have hu_dist : dist u u₀ < δ₁ :=
    (lt_of_le_of_lt (le_max_right _ _) hdist).trans_le (min_le_right _ _)
  calc dist (f (φ u)) (f₀ (φ u₀))
      ≤ dist (f (φ u)) (f₀ (φ u)) + dist (f₀ (φ u)) (f₀ (φ u₀)) := dist_triangle _ _ _
    _ ≤ ‖f - f₀‖ + dist (f₀ (φ u)) (f₀ (φ u₀)) := by
        refine add_le_add ?_ le_rfl
        rw [Real.dist_eq]
        exact (f - f₀).norm_coe_le_norm (φ u)
    _ < ε / 2 + ε / 2 := add_lt_add (by rwa [← dist_eq_norm]) (hf₀ hu_dist)
    _ = ε := add_halves ε

private lemma continuous_eval_const_cube {d : ℕ} (x : Cube01 d) :
    Continuous (fun f : C(Cube01 d, ℝ) ↦ f x) :=
  (continuous_eval_comp (φ := fun _ : Cube01 d ↦ x) continuous_const).comp
    (continuous_id.prodMk (continuous_const (y := x)))

/-- Uniform `L²` bound `∫⁻ f, ofReal (∫ u, (f (φ u)) ^ 2) ∂P_W ≤ 1` for pinned bridges. -/
theorem lintegral_eval_sq_pinnedBridgeLaw_le_one {d : ℕ} (μ : Measure (Cube01 d))
    [IsProbabilityMeasure μ] (hcont : Continuous (cubeCdf μ))
    {φ : Cube01 d → Cube01 d} (hφ : Continuous φ) :
    ∫⁻ f : C(Cube01 d, ℝ), ENNReal.ofReal (∫ u : Cube01 d, (f (φ u)) ^ 2)
        ∂(pinnedBridgeLaw μ hcont : Measure C(Cube01 d, ℝ)) ≤ 1 := by
  let P_W : Measure C(Cube01 d, ℝ) := pinnedBridgeLaw μ hcont
  have hjoint : Continuous (fun p : C(Cube01 d, ℝ) × Cube01 d ↦ (p.1 (φ p.2)) ^ 2) :=
    (continuous_eval_comp hφ).pow 2
  have hmeas : Measurable (fun p : C(Cube01 d, ℝ) × Cube01 d ↦
      ENNReal.ofReal ((p.1 (φ p.2)) ^ 2)) :=
    ENNReal.measurable_ofReal.comp hjoint.measurable
  have hFu (f : C(Cube01 d, ℝ)) :
      ENNReal.ofReal (∫ u : Cube01 d, (f (φ u)) ^ 2) =
        ∫⁻ u : Cube01 d, ENNReal.ofReal ((f (φ u)) ^ 2) := by
    have hint : Integrable (fun u : Cube01 d ↦ (f (φ u)) ^ 2) volume :=
      ((f.continuous.comp hφ).pow 2).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    exact ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun _ ↦ sq_nonneg _)
  simp_rw [hFu]
  rw [← lintegral_prod _ hmeas.aemeasurable, lintegral_prod_symm _ hmeas.aemeasurable]
  calc ∫⁻ u : Cube01 d, ∫⁻ f : C(Cube01 d, ℝ), ENNReal.ofReal ((f (φ u)) ^ 2) ∂P_W
      ≤ ∫⁻ _u : Cube01 d, (1 : ℝ≥0∞) := by
        refine lintegral_mono fun u ↦ ?_
        have hlaw := hasLaw_eval_pinnedBridgeLaw μ hcont (φ u)
        have hint_f : Integrable (fun f : C(Cube01 d, ℝ) ↦ (f (φ u)) ^ 2) P_W :=
          (hlaw.hasGaussianLaw.memLp_two).integrable_sq
        rw [← ofReal_integral_eq_lintegral_ofReal hint_f (ae_of_all _ fun _ ↦ sq_nonneg _)]
        have hvar_le : ∫ f : C(Cube01 d, ℝ), (f (φ u)) ^ 2 ∂P_W ≤ 1 := by
          have h0 := integral_eval_pinnedBridgeLaw μ hcont (φ u)
          have hvar : Var[fun f : C(Cube01 d, ℝ) ↦ f (φ u); P_W] =
              ∫ f : C(Cube01 d, ℝ), (f (φ u)) ^ 2 ∂P_W := by
            rw [variance_eq_integral hlaw.aemeasurable]
            simp_rw [h0, sub_zero]; rfl
          have hvar_eq : Var[fun f : C(Cube01 d, ℝ) ↦ f (φ u); P_W] =
              ((pinnedBridgeCov (cubeCdf μ) (φ u) (φ u)).toNNReal : ℝ) := by
            calc Var[fun f : C(Cube01 d, ℝ) ↦ f (φ u); P_W]
                = Var[id; P_W.map (fun f ↦ f (φ u))] :=
                  (variance_map aemeasurable_id hlaw.aemeasurable).symm
              _ = Var[id; gaussianReal 0 (pinnedBridgeCov (cubeCdf μ) (φ u) (φ u)).toNNReal] := by
                  rw [hlaw.map_eq]
              _ = _ := variance_id_gaussianReal
          rw [← hvar, hvar_eq]
          have hcov_nn : 0 ≤ pinnedBridgeCov (cubeCdf μ) (φ u) (φ u) := by
            rw [pinnedBridgeCov_self]
            exact mul_nonneg (cubeCdf_nonneg μ _) (sub_nonneg.mpr (cubeCdf_le_one μ _))
          rw [Real.coe_toNNReal _ hcov_nn, pinnedBridgeCov_self]
          have hle1 := cubeCdf_le_one μ (φ u)
          nlinarith [cubeCdf_nonneg μ (φ u)]
        exact ENNReal.ofReal_le_one.mpr hvar_le
    _ = 1 := by simp

private lemma integrable_integral_eval_sq_pinnedBridgeLaw {d : ℕ} (μ : Measure (Cube01 d))
    [IsProbabilityMeasure μ] (hcont : Continuous (cubeCdf μ))
    {φ : Cube01 d → Cube01 d} (hφ : Continuous φ) :
    Integrable (fun f : C(Cube01 d, ℝ) ↦ ∫ u : Cube01 d, (f (φ u)) ^ 2)
      (pinnedBridgeLaw μ hcont : Measure C(Cube01 d, ℝ)) := by
  let P_W : Measure C(Cube01 d, ℝ) := pinnedBridgeLaw μ hcont
  let F : C(Cube01 d, ℝ) → ℝ := fun f ↦ ∫ u : Cube01 d, (f (φ u)) ^ 2
  have hcont_F : Continuous F := by
    refine continuous_iff_continuousAt.mpr fun f₀ ↦ ?_
    refine continuousAt_of_dominated (bound := fun _ ↦ (‖f₀‖ + 1) ^ 2) ?_ ?_ ?_ ?_
    · filter_upwards with f
      exact (f.continuous.comp hφ).pow 2 |>.aestronglyMeasurable
    · filter_upwards [Metric.ball_mem_nhds f₀ zero_lt_one] with f hf
      refine ae_of_all _ fun u ↦ ?_
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      have hbd : |f (φ u)| ≤ ‖f₀‖ + 1 := by
        calc |f (φ u)| ≤ |f (φ u) - f₀ (φ u)| + |f₀ (φ u)| := by
              simpa using abs_sub_le (f (φ u)) (f₀ (φ u)) 0
          _ ≤ ‖f - f₀‖ + ‖f₀‖ :=
              add_le_add ((f - f₀).norm_coe_le_norm _) (f₀.norm_coe_le_norm _)
          _ ≤ 1 + ‖f₀‖ := by linarith [mem_ball_iff_norm.mp hf]
          _ = ‖f₀‖ + 1 := add_comm _ _
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) hbd 2
    · exact integrable_const _
    · refine ae_of_all _ fun u ↦ ?_
      exact ((continuous_eval_const_cube (φ u)).pow 2).continuousAt
  refine ⟨hcont_F.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_eNorm]
  have heq : (fun f : C(Cube01 d, ℝ) ↦ (‖F f‖ₑ : ℝ≥0∞)) =
      fun f ↦ ENNReal.ofReal (F f) := by
    ext f
    rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (integral_nonneg fun _ ↦ sq_nonneg _)]
  change ∫⁻ f : C(Cube01 d, ℝ), ‖F f‖ₑ ∂P_W < ∞
  rw [heq]
  exact (lintegral_eval_sq_pinnedBridgeLaw_le_one μ hcont hφ).trans_lt ENNReal.one_lt_top

/-- `MemLp 2` integrability of `(ibpGaussianL2OpCont σ hσ).comp (indepBridgeProjCont d)` under
`pinnedBridgeLaw μ hcont`. -/
theorem memLp_ibpGaussianL2OpCont_indep_pinnedBridgeLaw {d : ℕ} {σ : ℝ} (hσ : 0 < σ)
    (μ : Measure (Cube01 d)) [IsProbabilityMeasure μ] (hcont : Continuous (cubeCdf μ)) :
    MemLp (fun f : C(Cube01 d, ℝ) ↦ ibpGaussianL2OpCont σ hσ (indepBridgeProjCont d f)) 2
      (pinnedBridgeLaw μ hcont : Measure C(Cube01 d, ℝ)) := by
  let P_W : Measure C(Cube01 d, ℝ) := pinnedBridgeLaw μ hcont
  let X : C(Cube01 d, ℝ) →L[ℝ] Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) :=
    (ibpGaussianL2OpCont σ hσ).comp (indepBridgeProjCont d)
  obtain ⟨C, hC0, hC⟩ := norm_sq_ibpGaussianL2OpCont_le (d := d) hσ
  let slice (S : Finset (Fin d)) : Cube01 d → Cube01 d := fun u r ↦ if r ∈ S then u r else 1
  have hslice_cont (S : Finset (Fin d)) : Continuous (slice S) := continuous_slice S
  have hupd_cont (S : Finset (Fin d)) (i : Fin d) :
      Continuous (fun u : Cube01 d ↦ Function.update (1 : Cube01 d) i (slice S u i)) :=
    continuous_update_one i ((continuous_apply i).comp (hslice_cont S))
  let B : C(Cube01 d, ℝ) → ℝ := fun f ↦
    C * (d + 1 : ℝ) * ∑ S : Finset (Fin d),
      ((∫ u : Cube01 d, (f (slice S u)) ^ 2) +
        ∑ i : Fin d, ∫ u : Cube01 d, (f (Function.update 1 i (slice S u i))) ^ 2)
  have hB_int : Integrable B P_W := by
    refine Integrable.const_mul (integrable_finsetSum Finset.univ fun S _ ↦ ?_) _
    refine (integrable_integral_eval_sq_pinnedBridgeLaw μ hcont (hslice_cont S)).add
      (integrable_finsetSum Finset.univ fun i _ ↦ ?_)
    exact integrable_integral_eval_sq_pinnedBridgeLaw μ hcont (hupd_cont S i)
  have hX_sq_int : Integrable (fun f ↦ ‖X f‖ ^ 2) P_W := by
    refine hB_int.mono' (X.continuous.norm.pow 2).aestronglyMeasurable (ae_of_all _ fun f ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have h1 := hC (indepBridgeProjCont d f)
    have hpt_g (x : Cube01 d) :
        (indepBridgeProjCont d f x) ^ 2 ≤
          (d + 1 : ℝ) * ((f x) ^ 2 + ∑ i : Fin d, (f (Function.update 1 i (x i))) ^ 2) := by
      let v : Option (Fin d) → ℝ := fun o ↦ match o with
        | none => f x
        | some i => -(∏ j ∈ Finset.univ.erase i, (x j : ℝ)) * f (Function.update 1 i (x i))
      have hsum : indepBridgeProjCont d f x = ∑ o : Option (Fin d), v o := by
        rw [indepBridgeProjCont_apply, Fintype.sum_option]
        simp only [v, neg_mul, Finset.sum_neg_distrib]
        ring
      rw [hsum]
      have hsq := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Option (Fin d)))) (f := v)
      have hcard : ((Finset.univ : Finset (Option (Fin d))).card : ℝ) = (d + 1 : ℝ) := by
        simp [Finset.card_univ, Fintype.card_option, Fintype.card_fin]
      rw [hcard] at hsq
      refine hsq.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
      rw [Fintype.sum_option]
      refine add_le_add le_rfl (Finset.sum_le_sum fun i _ ↦ ?_)
      simp only [v, neg_mul, neg_sq, mul_pow]
      have hp1 : (∏ j ∈ Finset.univ.erase i, (x j : ℝ)) ^ 2 ≤ 1 := by
        have hle1 : ∏ j ∈ Finset.univ.erase i, (x j : ℝ) ≤ 1 :=
          prod_unitInterval_le_one _ x
        have hnn : 0 ≤ ∏ j ∈ Finset.univ.erase i, (x j : ℝ) :=
          Finset.prod_nonneg fun j _ ↦ (x j).2.1
        nlinarith
      exact mul_le_of_le_one_left (sq_nonneg _) hp1
    have hsum_le : ∑ S : Finset (Fin d), ∫ u : Cube01 d, (indepBridgeProjCont d f (slice S u)) ^ 2 ≤
        (d + 1 : ℝ) * ∑ S : Finset (Fin d),
          ((∫ u : Cube01 d, (f (slice S u)) ^ 2) +
            ∑ i : Fin d, ∫ u : Cube01 d, (f (Function.update 1 i (slice S u i))) ^ 2) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun S _ ↦ ?_
      have hi1 : Integrable (fun u : Cube01 d ↦ (indepBridgeProjCont d f (slice S u)) ^ 2) volume :=
        (((indepBridgeProjCont d f).continuous.comp (hslice_cont S)).pow 2)
          |>.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      have hi2 : Integrable (fun u : Cube01 d ↦ (f (slice S u)) ^ 2) volume :=
        ((f.continuous.comp (hslice_cont S)).pow 2).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      have hi3 (i : Fin d) :
          Integrable (fun u : Cube01 d ↦ (f (Function.update 1 i (slice S u i))) ^ 2) volume :=
        ((f.continuous.comp (hupd_cont S i)).pow 2).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      calc ∫ u : Cube01 d, (indepBridgeProjCont d f (slice S u)) ^ 2
          ≤ ∫ u : Cube01 d, (d + 1 : ℝ) * ((f (slice S u)) ^ 2 +
              ∑ i : Fin d, (f (Function.update 1 i (slice S u i))) ^ 2) :=
            integral_mono hi1
              ((hi2.add (integrable_finsetSum Finset.univ fun i _ ↦ hi3 i)).const_mul _)
              fun u ↦ hpt_g (slice S u)
        _ = (d + 1 : ℝ) * ((∫ u : Cube01 d, (f (slice S u)) ^ 2) +
              ∑ i : Fin d, ∫ u : Cube01 d, (f (Function.update 1 i (slice S u i))) ^ 2) := by
            rw [integral_const_mul,
              integral_add hi2 (integrable_finsetSum Finset.univ fun i _ ↦ hi3 i),
              integral_finsetSum Finset.univ fun i _ ↦ hi3 i]
    calc ‖X f‖ ^ 2 ≤ C * ∑ S : Finset (Fin d),
          ∫ u : Cube01 d, (indepBridgeProjCont d f (slice S u)) ^ 2 := h1
      _ ≤ C * ((d + 1 : ℝ) * ∑ S : Finset (Fin d),
          ((∫ u : Cube01 d, (f (slice S u)) ^ 2) +
            ∑ i : Fin d, ∫ u : Cube01 d, (f (Function.update 1 i (slice S u i))) ^ 2)) :=
          mul_le_mul_of_nonneg_left hsum_le hC0
      _ = B f := by simp only [B]; ring
  exact (memLp_two_iff_integrable_sq_norm X.continuous.aestronglyMeasurable).mpr hX_sq_int

/-- Centering of `(ibpGaussianL2OpCont σ hσ).comp (indepBridgeProjCont d)` under
`pinnedBridgeLaw μ hcont`. -/
theorem integral_ibpGaussianL2OpCont_indep_pinnedBridgeLaw {d : ℕ} {σ : ℝ} (hσ : 0 < σ)
    (μ : Measure (Cube01 d)) [IsProbabilityMeasure μ] (hcont : Continuous (cubeCdf μ)) :
    ∫ f : C(Cube01 d, ℝ), ibpGaussianL2OpCont σ hσ (indepBridgeProjCont d f)
        ∂(pinnedBridgeLaw μ hcont : Measure C(Cube01 d, ℝ)) = 0 := by
  let P_W : Measure C(Cube01 d, ℝ) := pinnedBridgeLaw μ hcont
  let X : C(Cube01 d, ℝ) →L[ℝ] Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) :=
    (ibpGaussianL2OpCont σ hσ).comp (indepBridgeProjCont d)
  have hint : Integrable X P_W :=
    (memLp_ibpGaussianL2OpCont_indep_pinnedBridgeLaw hσ μ hcont).integrable one_le_two
  refine ext_inner_right ℝ fun h ↦ ?_
  rw [inner_zero_left]
  change ⟪∫ f, X f ∂P_W, h⟫_ℝ = 0
  rw [← integral_inner_left hint h]
  let ℓ : C(Cube01 d, ℝ) →L[ℝ] ℝ := (innerSL ℝ h).comp X
  have h0 := (hasGaussianLaw_continuousLinear_pinnedBridgeLaw μ hcont ℓ).2.1
  have hcomm : (fun f : C(Cube01 d, ℝ) ↦ ⟪X f, h⟫_ℝ) = fun f ↦ ℓ f := by
    ext f
    simp only [ℓ, ContinuousLinearMap.comp_apply, innerSL_apply_apply]
    exact real_inner_comm _ _
  rw [hcomm]; exact h0

end BridgeProcessMemLp

/-! ### 3. One-Dimensional Gaussian Convolution IBP Identities -/

section OneDimGaussConv

/-- One-dimensional Gaussian convolution `t ↦ ∫ w, exp (-(t - w)² / σ²) * φ w`. -/
def ibpGaussConv (σ : ℝ) (φ : ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ w : ℝ, Real.exp (-(t - w) ^ 2 / σ ^ 2) * φ w

theorem ibpGaussConv_def (σ : ℝ) (φ : ℝ → ℝ) (t : ℝ) :
    ibpGaussConv σ φ t = ∫ w : ℝ, Real.exp (-(t - w) ^ 2 / σ ^ 2) * φ w := by rfl

/-- Spatial derivative of `ibpGaussConv σ φ`. -/
def ibpGaussConvDeriv (σ : ℝ) (φ : ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ w : ℝ, (-2 * (t - w) / σ ^ 2) * Real.exp (-(t - w) ^ 2 / σ ^ 2) * φ w

theorem ibpGaussConvDeriv_def (σ : ℝ) (φ : ℝ → ℝ) (t : ℝ) :
    ibpGaussConvDeriv σ φ t =
      ∫ w : ℝ, (-2 * (t - w) / σ ^ 2) * Real.exp (-(t - w) ^ 2 / σ ^ 2) * φ w := by rfl

/-- Continuity of `ibpGaussConv σ φ` for `φ ∈ L¹(ℝ)`. -/
theorem continuous_ibpGaussConv (σ : ℝ) {φ : ℝ → ℝ} (hφ : Integrable φ volume) :
    Continuous (ibpGaussConv σ φ) := by
  refine continuous_of_dominated (bound := fun w ↦ |φ w|) ?_ ?_ hφ.abs ?_
  · intro t
    exact (by fun_prop : Continuous fun w ↦
      Real.exp (-(t - w) ^ 2 / σ ^ 2)).aestronglyMeasurable.mul
      hφ.aestronglyMeasurable
  · intro t
    refine ae_of_all _ fun w ↦ ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    have hexp : Real.exp (-(t - w) ^ 2 / σ ^ 2) ≤ 1 :=
      Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _))
        (sq_nonneg σ))
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hexp (abs_nonneg _)
  · refine ae_of_all _ fun w ↦ ?_
    change Continuous fun t : ℝ ↦ Real.exp (-(t - w) ^ 2 / σ ^ 2) * φ w
    fun_prop

/-- Continuity of `ibpGaussConvDeriv σ φ` for `σ > 0` and `φ ∈ L¹(ℝ)`. -/
theorem continuous_ibpGaussConvDeriv {σ : ℝ} (hσ : 0 < σ) {φ : ℝ → ℝ}
    (hφ : Integrable φ volume) : Continuous (ibpGaussConvDeriv σ φ) := by
  refine continuous_of_dominated (bound := fun w ↦ (2 / σ) * |φ w|) ?_ ?_
    (hφ.abs.const_mul _) ?_
  · intro t
    exact (by fun_prop : Continuous fun w ↦
      (-2 * (t - w) / σ ^ 2) * Real.exp (-(t - w) ^ 2 / σ ^ 2)).aestronglyMeasurable.mul
      hφ.aestronglyMeasurable
  · intro t
    refine ae_of_all _ fun w ↦ ?_
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_right (abs_deriv_gaussian_le hσ (t - w)) (abs_nonneg _)
  · refine ae_of_all _ fun w ↦ ?_
    change Continuous fun t : ℝ ↦
      (-2 * (t - w) / σ ^ 2) * Real.exp (-(t - w) ^ 2 / σ ^ 2) * φ w
    fun_prop

private lemma intervalIntegral_ibpGaussConvDeriv {σ : ℝ} (hσ : 0 < σ) {φ : ℝ → ℝ}
    (hφ : Integrable φ volume) (t : ℝ) :
    ∫ u in t..1, ibpGaussConvDeriv σ φ u = ibpGaussConv σ φ 1 - ibpGaussConv σ φ t := by
  let F : ℝ → ℝ → ℝ := fun u w ↦
    (-2 * (u - w) / σ ^ 2) * Real.exp (-(u - w) ^ 2 / σ ^ 2) * φ w
  have hint_prod : Integrable (Function.uncurry F)
      ((volume.restrict (Set.uIoc t 1)).prod volume) := by
    have hm : AEStronglyMeasurable (Function.uncurry F)
        ((volume.restrict (Set.uIoc t 1)).prod volume) := by
      have hm1 : Continuous (fun p : ℝ × ℝ ↦
          (-2 * (p.1 - p.2) / σ ^ 2) * Real.exp (-(p.1 - p.2) ^ 2 / σ ^ 2)) := by fun_prop
      exact hm1.aestronglyMeasurable.mul
        (hφ.aestronglyMeasurable.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd)
    have hdom : Integrable (fun p : ℝ × ℝ ↦ (2 / σ) * |φ p.2|)
        ((volume.restrict (Set.uIoc t 1)).prod volume) := by
      have hfin : IsFiniteMeasure (volume.restrict (Set.uIoc t 1)) := by
        refine ⟨?_⟩
        rw [Measure.restrict_apply_univ]
        exact measure_Ioc_lt_top
      exact (integrable_const (2 / σ)).mul_prod hφ.abs
    refine hdom.mono' hm (ae_of_all _ fun p ↦ ?_)
    rw [Real.norm_eq_abs, Function.uncurry_apply_pair, abs_mul]
    exact mul_le_mul_of_nonneg_right (abs_deriv_gaussian_le hσ (p.1 - p.2)) (abs_nonneg _)
  rw [show (fun u ↦ ibpGaussConvDeriv σ φ u) = fun u ↦ ∫ w, F u w from rfl,
    intervalIntegral_integral_swap hint_prod]
  have h1d (w : ℝ) :
      ∫ u in t..1, F u w =
        (Real.exp (-(1 - w) ^ 2 / σ ^ 2) - Real.exp (-(t - w) ^ 2 / σ ^ 2)) * φ w := by
    simp_rw [F, intervalIntegral.integral_mul_const]
    congr 1
    let g : ℝ → ℝ := fun u ↦ Real.exp (-(u - w) ^ 2 / σ ^ 2)
    let g' : ℝ → ℝ := fun u ↦ (-2 * (u - w) / σ ^ 2) * Real.exp (-(u - w) ^ 2 / σ ^ 2)
    have hderiv (u : ℝ) : HasDerivAt g (g' u) u := by
      have h0 : HasDerivAt (fun x : ℝ ↦ x - w) 1 u := (hasDerivAt_id u).sub_const w
      have h1 : HasDerivAt (fun x : ℝ ↦ -(x - w) ^ 2 / σ ^ 2) (-2 * (u - w) / σ ^ 2) u := by
        have hsq := (h0.pow 2).neg.div_const (σ ^ 2)
        refine hsq.congr_deriv ?_; ring
      simpa [g, g', mul_comm] using h1.exp
    have hg'_cont : Continuous g' := by fun_prop
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ ↦ hderiv u)
      (hg'_cont.intervalIntegrable _ _)
  simp_rw [h1d, sub_mul]
  have hint_exp (a : ℝ) : Integrable (fun w ↦ Real.exp (-(a - w) ^ 2 / σ ^ 2) * φ w) volume := by
    refine hφ.abs.mono'
      ((by fun_prop : Continuous fun w ↦ Real.exp (-(a - w) ^ 2 / σ ^ 2)).aestronglyMeasurable.mul
        hφ.aestronglyMeasurable)
      (ae_of_all _ fun w ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    have hexp : Real.exp (-(a - w) ^ 2 / σ ^ 2) ≤ 1 :=
      Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _))
        (sq_nonneg σ))
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hexp (abs_nonneg _)
  exact integral_sub (hint_exp 1) (hint_exp t)

private lemma integral_unitInterval_ibpGaussConv_eq_sub_integral {σ : ℝ} (hσ : 0 < σ) {φ : ℝ → ℝ}
    (hφ : Integrable φ volume) (t : unitInterval) :
    ∫ u : unitInterval, (if t ≤ u then ibpGaussConvDeriv σ φ (u : ℝ) else 0) =
      ibpGaussConv σ φ 1 - ibpGaussConv σ φ (t : ℝ) := by
  let f' := ibpGaussConvDeriv σ φ
  have hcont := continuous_ibpGaussConvDeriv hσ hφ
  have hI_eq : ∫ u : unitInterval, (if t ≤ u then f' (u : ℝ) else 0) =
      ∫ u in (0 : ℝ)..1, (Set.Ici (t : ℝ)).indicator f' u := by
    rw [TauCeti.intervalIntegral_eq_integral_unitInterval]
    refine integral_congr_ae (ae_of_all _ fun u ↦ ?_)
    change (if t ≤ u then f' (u : ℝ) else 0) = (Set.Ici (t : ℝ)).indicator f' (u : ℝ)
    by_cases hu : t ≤ u
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hu h),
        Set.indicator_of_mem (Set.mem_Ici.mpr (Subtype.coe_le_coe.mpr hu))]
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hu),
        Set.indicator_of_notMem (fun h ↦ hu (Subtype.coe_le_coe.mp (Set.mem_Ici.mp h)))]
  have hsplit : ∫ u in (0 : ℝ)..1, (Set.Ici (t : ℝ)).indicator f' u =
      (∫ u in (0 : ℝ)..(t : ℝ), (Set.Ici (t : ℝ)).indicator f' u) +
        ∫ u in (t : ℝ)..1, (Set.Ici (t : ℝ)).indicator f' u := by
    have h_int : IntegrableOn ((Set.Ici (t : ℝ)).indicator f') (Set.Icc (0 : ℝ) 1) :=
      hcont.continuousOn.integrableOn_Icc.indicator measurableSet_Ici
    have hi0t : IntervalIntegrable ((Set.Ici (t : ℝ)).indicator f') volume 0 (t : ℝ) :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le t.2.1).mpr
        (h_int.mono_set (Set.Ioc_subset_Icc_self.trans (Set.Icc_subset_Icc le_rfl t.2.2)))
    have hit1 : IntervalIntegrable ((Set.Ici (t : ℝ)).indicator f') volume (t : ℝ) 1 :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le t.2.2).mpr
        (h_int.mono_set (Set.Ioc_subset_Icc_self.trans (Set.Icc_subset_Icc t.2.1 le_rfl)))
    exact (intervalIntegral.integral_add_adjacent_intervals hi0t hit1).symm
  have hzero : ∫ u in (0 : ℝ)..(t : ℝ), (Set.Ici (t : ℝ)).indicator f' u = 0 := by
    rw [intervalIntegral.integral_of_le t.2.1,
      setIntegral_congr_set (MeasureTheory.Ioo_ae_eq_Ioc).symm]
    refine setIntegral_eq_zero_of_forall_eq_zero fun u hu ↦ ?_
    exact Set.indicator_of_notMem (not_le.mpr (Set.mem_Ioo.mp hu).2) _
  have hright : ∫ u in (t : ℝ)..1, (Set.Ici (t : ℝ)).indicator f' u = ∫ u in (t : ℝ)..1, f' u := by
    rw [intervalIntegral.integral_of_le t.2.2, intervalIntegral.integral_of_le t.2.2]
    refine setIntegral_congr_fun measurableSet_Ioc fun u hu ↦ ?_
    exact Set.indicator_of_mem (Set.mem_Ici.mpr (Set.mem_Ioc.mp hu).1.le) _
  rw [hI_eq, hsplit, hzero, zero_add, hright]
  exact intervalIntegral_ibpGaussConvDeriv hσ hφ (t : ℝ)

private lemma integral_unitInterval_indicator_le (u : unitInterval) :
    ∫ t : unitInterval, (if t ≤ u then (1 : ℝ) else 0) = (u : ℝ) := by
  have h1 := cubeCdf_volume (l := 1) (fun _ ↦ u)
  rw [Fintype.prod_unique, ← integral_cubeQuadrantIndicator] at h1
  have heq : (fun z : Cube01 1 ↦ cubeQuadrantIndicator (fun _ : Fin 1 ↦ u) z) =
      fun z : Fin 1 → unitInterval ↦ ∏ r : Fin 1, (if z r ≤ u then (1 : ℝ) else 0) := by
    ext z
    rw [Fintype.prod_unique, Fin.default_eq_zero]
    by_cases hz : z 0 ≤ u
    · have hm : z ∈ cubeQuadrant (fun _ : Fin 1 ↦ u) := by
        rw [mem_cubeQuadrant]; intro r; fin_cases r; exact hz
      rw [cubeQuadrantIndicator_of_mem hm, ite_eq_left_iff.mpr fun h ↦ absurd hz h]
    · have hm : z ∉ cubeQuadrant (fun _ : Fin 1 ↦ u) := by
        rw [mem_cubeQuadrant]; intro h; exact hz (h 0)
      rw [cubeQuadrantIndicator_of_notMem hm, ite_eq_right_iff.mpr fun h ↦ absurd h hz]
  change ∫ z : Fin 1 → unitInterval, cubeQuadrantIndicator (fun _ : Fin 1 ↦ u) z
      ∂(Measure.pi fun _ : Fin 1 ↦ (volume : Measure unitInterval)) = (u : ℝ) at h1
  rw [heq, integral_fintype_prod_eq_prod (E := fun _ : Fin 1 ↦ unitInterval)
    (fun _ t ↦ if t ≤ u then (1 : ℝ) else 0), Fintype.prod_unique] at h1
  exact h1

/-- Integration by parts for `u ↦ ibpGaussConvDeriv σ φ u * u` on `unitInterval`. -/
theorem integral_unitInterval_ibpGaussConvDeriv_mul_coe {σ : ℝ} (hσ : 0 < σ) {φ : ℝ → ℝ}
    (hφ : Integrable φ volume) :
    ∫ u : unitInterval, ibpGaussConvDeriv σ φ (u : ℝ) * (u : ℝ) =
      ibpGaussConv σ φ 1 - ∫ t : unitInterval, ibpGaussConv σ φ (t : ℝ) := by
  have hcont_d := continuous_ibpGaussConvDeriv hσ hφ
  let G : unitInterval × unitInterval → ℝ := fun p ↦
    if p.2 ≤ p.1 then ibpGaussConvDeriv σ φ (p.1 : ℝ) else 0
  have hmeas_G : Measurable G := by
    refine Measurable.ite (measurableSet_le measurable_snd measurable_fst) ?_ measurable_const
    exact hcont_d.measurable.comp (continuous_subtype_val.comp continuous_fst).measurable
  have hbound : ∃ M : ℝ, ∀ p : unitInterval × unitInterval, |G p| ≤ M := by
    obtain ⟨M, hM⟩ := (isCompact_univ : IsCompact (Set.univ : Set unitInterval))
      |>.exists_bound_of_continuousOn
      (hcont_d.comp continuous_subtype_val).continuousOn
    refine ⟨max M 0, fun p ↦ ?_⟩
    by_cases hp : p.2 ≤ p.1
    · simp only [G, hp, ↓reduceIte]
      exact (hM p.1 (Set.mem_univ p.1)).trans (le_max_left _ _)
    · simp only [G, hp, ↓reduceIte, abs_zero]
      exact le_max_right _ _
  obtain ⟨M, hM⟩ := hbound
  have hint_G : Integrable G (volume.prod volume) :=
    Integrable.of_bound hmeas_G.aestronglyMeasurable M (ae_of_all _ fun p ↦ hM p)
  have h1 : (fun u : unitInterval ↦ ibpGaussConvDeriv σ φ (u : ℝ) * (u : ℝ)) =
      fun u ↦ ∫ t : unitInterval, G (u, t) := by
    ext u
    conv_lhs => rhs; rw [← integral_unitInterval_indicator_le u]
    rw [← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun t ↦ ?_)
    by_cases ht : t ≤ u <;> simp [G, ht]
  rw [h1, integral_integral_swap hint_G]
  have h2 (t : unitInterval) :
      ∫ u : unitInterval, G (u, t) = ibpGaussConv σ φ 1 - ibpGaussConv σ φ (t : ℝ) :=
    integral_unitInterval_ibpGaussConv_eq_sub_integral hσ hφ t
  simp_rw [h2]
  have hint_c : Integrable (fun t : unitInterval ↦ ibpGaussConv σ φ (t : ℝ)) volume :=
    ((continuous_ibpGaussConv σ hφ).comp continuous_subtype_val).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  rw [integral_sub (integrable_const _) hint_c, integral_const, probReal_univ, smul_eq_mul, one_mul]

/-- Antisymmetry around `1/2` transfers to `ibpGaussConv` and implies zero mean on `[0,1]`. -/
theorem ibpGaussConv_antisymm {σ : ℝ} {φ : ℝ → ℝ} (_hφ : Integrable φ volume)
    (hanti : ∀ w : ℝ, φ (1 - w) = -φ w) :
    (∀ t : ℝ, ibpGaussConv σ φ (1 - t) = -ibpGaussConv σ φ t) ∧
      ∫ t : unitInterval, ibpGaussConv σ φ (t : ℝ) = 0 := by
  have hsym (t : ℝ) : ibpGaussConv σ φ (1 - t) = -ibpGaussConv σ φ t := by
    have hme := (MeasurableEquiv.subLeft (1 : ℝ)).measurableEmbedding
    have hmp := (Measure.measurePreserving_sub_left volume (1 : ℝ)).map_eq
    have hswap : ∫ w : ℝ, Real.exp (-((1 - t) - w) ^ 2 / σ ^ 2) * φ w =
        ∫ w : ℝ, Real.exp (-((1 - t) - (1 - w)) ^ 2 / σ ^ 2) * φ (1 - w) := by
      have h1 := hme.integral_map (μ := (volume : Measure ℝ))
        (g := fun w ↦ Real.exp (-((1 - t) - w) ^ 2 / σ ^ 2) * φ w)
      rw [show (volume : Measure ℝ).map (MeasurableEquiv.subLeft (1 : ℝ)) = volume from hmp] at h1
      exact h1
    calc ibpGaussConv σ φ (1 - t)
        = ∫ w : ℝ, Real.exp (-((1 - t) - (1 - w)) ^ 2 / σ ^ 2) * φ (1 - w) := hswap
      _ = ∫ w : ℝ, -(Real.exp (-(t - w) ^ 2 / σ ^ 2) * φ w) := by
          refine integral_congr_ae (ae_of_all _ fun w ↦ ?_)
          have hsq : ((1 - t) - (1 - w)) ^ 2 = (t - w) ^ 2 := by ring
          dsimp only; rw [hsq, hanti w]; ring
      _ = -ibpGaussConv σ φ t := integral_neg _
  refine ⟨hsym, ?_⟩
  rw [← TauCeti.intervalIntegral_eq_integral_unitInterval]
  have hcomp : ∫ t in (0 : ℝ)..1, ibpGaussConv σ φ (1 - t) =
      ∫ t in (0 : ℝ)..1, ibpGaussConv σ φ t := by
    have h := intervalIntegral.integral_comp_sub_left (ibpGaussConv σ φ) (1 : ℝ)
      (a := (0 : ℝ)) (b := 1)
    rw [sub_zero, sub_self] at h; exact h
  have hneg : ∫ t in (0 : ℝ)..1, ibpGaussConv σ φ (1 - t) =
      -∫ t in (0 : ℝ)..1, ibpGaussConv σ φ t := by
    simp_rw [hsym, intervalIntegral.integral_neg]
  linarith

/-- One-dimensional Brownian-sheet covariance identity via integration by parts. -/
theorem oneDim_min_ibp_identity {σ : ℝ} (hσ : 0 < σ) {φ : ℝ → ℝ}
    (hφ : Integrable φ volume) :
    (ibpGaussConv σ φ 1) ^ 2 -
        2 * ibpGaussConv σ φ 1 * (∫ a : unitInterval, ibpGaussConvDeriv σ φ (a : ℝ) * (a : ℝ)) +
        ∫ a : unitInterval, ∫ b : unitInterval,
          ibpGaussConvDeriv σ φ (a : ℝ) * ibpGaussConvDeriv σ φ (b : ℝ) * min (a : ℝ) (b : ℝ) =
      ∫ t : unitInterval, (ibpGaussConv σ φ (t : ℝ)) ^ 2 := by
  have hcont_d := continuous_ibpGaussConvDeriv hσ hφ
  have hcont_c := continuous_ibpGaussConv σ hφ
  let G : (unitInterval × unitInterval) × unitInterval → ℝ := fun p ↦
    (if p.2 ≤ p.1.1 then ibpGaussConvDeriv σ φ (p.1.1 : ℝ) else 0) *
      (if p.2 ≤ p.1.2 then ibpGaussConvDeriv σ φ (p.1.2 : ℝ) else 0)
  have hmeas_G : Measurable G := by
    have h1 : Measurable (fun p : (unitInterval × unitInterval) × unitInterval ↦
        if p.2 ≤ p.1.1 then ibpGaussConvDeriv σ φ (p.1.1 : ℝ) else 0) :=
      Measurable.ite (measurableSet_le measurable_snd (measurable_fst.comp measurable_fst))
        (hcont_d.measurable.comp
          (continuous_subtype_val.comp (continuous_fst.comp continuous_fst)).measurable)
        measurable_const
    have h2 : Measurable (fun p : (unitInterval × unitInterval) × unitInterval ↦
        if p.2 ≤ p.1.2 then ibpGaussConvDeriv σ φ (p.1.2 : ℝ) else 0) :=
      Measurable.ite (measurableSet_le measurable_snd (measurable_snd.comp measurable_fst))
        (hcont_d.measurable.comp
          (continuous_subtype_val.comp (continuous_snd.comp continuous_fst)).measurable)
        measurable_const
    exact h1.mul h2
  obtain ⟨M, hM⟩ := (isCompact_univ : IsCompact (Set.univ : Set unitInterval))
    |>.exists_bound_of_continuousOn
    (hcont_d.comp continuous_subtype_val).continuousOn
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0 (Set.mem_univ 0))
  have hint_G : Integrable G ((volume.prod volume).prod volume) := by
    refine Integrable.of_bound hmeas_G.aestronglyMeasurable (M ^ 2) (ae_of_all _ fun p ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, sq]
    refine mul_le_mul ?_ ?_ (abs_nonneg _) hM0
    · by_cases hp : p.2 ≤ p.1.1
      · simp only [hp, ↓reduceIte]; simpa [Real.norm_eq_abs] using hM p.1.1 (Set.mem_univ _)
      · simp [hp, hM0]
    · by_cases hp : p.2 ≤ p.1.2
      · simp only [hp, ↓reduceIte]; simpa [Real.norm_eq_abs] using hM p.1.2 (Set.mem_univ _)
      · simp [hp, hM0]
  have hmin_eq (a b : unitInterval) :
      ibpGaussConvDeriv σ φ (a : ℝ) * ibpGaussConvDeriv σ φ (b : ℝ) * min (a : ℝ) (b : ℝ) =
        ∫ t : unitInterval, G ((a, b), t) := by
    have hmin_i : min (a : ℝ) (b : ℝ) = ∫ t : unitInterval,
        (if t ≤ a then (1 : ℝ) else 0) * (if t ≤ b then (1 : ℝ) else 0) := by
      rw [show min (a : ℝ) (b : ℝ) = ((a ⊓ b : unitInterval) : ℝ) from rfl,
        ← integral_unitInterval_indicator_le (a ⊓ b)]
      refine integral_congr_ae (ae_of_all _ fun t ↦ ?_)
      by_cases hta : t ≤ a <;> by_cases htb : t ≤ b <;> simp [hta, htb, le_inf_iff]
    rw [hmin_i, ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun t ↦ ?_)
    by_cases hta : t ≤ a <;> by_cases htb : t ≤ b <;> simp [G, hta, htb]
  have hprod_eq :
      (∫ a : unitInterval, ∫ b : unitInterval,
        ibpGaussConvDeriv σ φ (a : ℝ) * ibpGaussConvDeriv σ φ (b : ℝ) * min (a : ℝ) (b : ℝ)) =
        ∫ ab : unitInterval × unitInterval, ∫ t : unitInterval, G (ab, t) := by
    simp_rw [hmin_eq]
    exact (integral_prod (fun ab : unitInterval × unitInterval ↦ ∫ t : unitInterval, G (ab, t))
      hint_G.integral_prod_left).symm
  rw [hprod_eq, integral_integral_swap hint_G]
  have ht_eq (t : unitInterval) :
      ∫ ab : unitInterval × unitInterval, G (ab, t) =
        (ibpGaussConv σ φ 1 - ibpGaussConv σ φ (t : ℝ)) ^ 2 := by
    change ∫ ab : unitInterval × unitInterval,
        (if t ≤ ab.1 then ibpGaussConvDeriv σ φ (ab.1 : ℝ) else 0) *
          (if t ≤ ab.2 then ibpGaussConvDeriv σ φ (ab.2 : ℝ) else 0) = _
    change ∫ ab : unitInterval × unitInterval,
        (if t ≤ ab.1 then ibpGaussConvDeriv σ φ (ab.1 : ℝ) else 0) *
          (if t ≤ ab.2 then ibpGaussConvDeriv σ φ (ab.2 : ℝ) else 0)
        ∂((volume : Measure unitInterval).prod (volume : Measure unitInterval)) = _
    have hpm := integral_prod_mul (μ := (volume : Measure unitInterval))
      (ν := (volume : Measure unitInterval))
      (fun a : unitInterval ↦ if t ≤ a then ibpGaussConvDeriv σ φ (a : ℝ) else 0)
      (fun b : unitInterval ↦ if t ≤ b then ibpGaussConvDeriv σ φ (b : ℝ) else 0)
    rw [hpm, integral_unitInterval_ibpGaussConv_eq_sub_integral hσ hφ t, sq]
  simp_rw [ht_eq]
  have hi1 : Integrable (fun t : unitInterval ↦ ibpGaussConv σ φ (t : ℝ)) volume :=
    (hcont_c.comp continuous_subtype_val).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hi2 : Integrable (fun t : unitInterval ↦ (ibpGaussConv σ φ (t : ℝ)) ^ 2) volume :=
    ((hcont_c.comp continuous_subtype_val).pow 2).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hexpand :
      (fun t : unitInterval ↦ (ibpGaussConv σ φ 1 - ibpGaussConv σ φ (t : ℝ)) ^ 2) =
        fun t : unitInterval ↦ (ibpGaussConv σ φ 1) ^ 2 -
          2 * ibpGaussConv σ φ 1 * ibpGaussConv σ φ (t : ℝ) + (ibpGaussConv σ φ (t : ℝ)) ^ 2 := by
    ext t; ring
  rw [hexpand, integral_add (f := fun t : unitInterval ↦
      (ibpGaussConv σ φ 1) ^ 2 - 2 * ibpGaussConv σ φ 1 * ibpGaussConv σ φ (t : ℝ))
      ((integrable_const _).sub (hi1.const_mul _)) hi2,
    integral_sub (integrable_const _) (hi1.const_mul _),
    integral_const, probReal_univ, smul_eq_mul, one_mul, integral_const_mul,
    integral_unitInterval_ibpGaussConvDeriv_mul_coe hσ hφ]
  ring

end OneDimGaussConv

end ProbabilityTheory
