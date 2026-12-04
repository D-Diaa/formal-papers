module

public import PaperLib.Probability.CentralLimitTheorem.PolyaSlutsky
public import PaperLib.Statistics.KernelDiscrepancy.IbpGaussianEmbedding
public import Mathlib.Analysis.SpecialFunctions.Bernstein
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic

import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.TaylorExpansion
import TauCeti.Probability.Moments.Covariance

/-!
# Multivariate Bernstein Approximation, Gaussian Functionals, and Hadamard MMD Limits

This module establishes the Gaussian linear-functional convergence theorem on `C(Cube01 d, ℝ)` and
the Hadamard functional delta-method limit theory for Hilbert-embedded empirical discrepancy
statistics:

1. **Multivariate Bernstein polynomial approximation on `Cube01 d`**
   (`ProbabilityTheory.cubeBernsteinGrid`, `ProbabilityTheory.cubeBernsteinBasis`,
   `ProbabilityTheory.cubeBernsteinApprox`, `ProbabilityTheory.tendsto_cubeBernsteinApprox`):
   constructs tensor-product Bernstein operators on `C(Cube01 d, ℝ)` and proves uniform
   convergence `cubeBernsteinApprox d n f → f` as `n → ∞`.
2. **Continuous linear functionals of centered Gaussian processes**
   (`ProbabilityTheory.hasGaussianLaw_continuousLinear_of_isGaussianProcess`,
   `ProbabilityTheory.tendsto_l2_cubeBernsteinApprox_of_isGaussianProcess`,
   `ProbabilityTheory.hasGaussianLaw_continuousLinear_pinnedBridgeLaw`,
   `ProbabilityTheory.hasGaussianLaw_continuousLinear_map_pinnedBridgeLaw`): proves that any
   continuous linear functional `ℓ : C(Cube01 d, ℝ) →L[ℝ] ℝ` evaluated on a centered continuous
   Gaussian process is centered Gaussian and approximated in `L²` by `ℓ ∘ cubeBernsteinApprox d n`.
3. **Hadamard functional delta-method normal limits**
   (`ProbabilityTheory.hadamard_inner_tendstoInDistribution`,
   `ProbabilityTheory.hadamard_norm_sq_tendstoInDistribution`,
   `ProbabilityTheory.hadamard_norm_tendstoInDistribution`, and their `ibpGaussianL2Op`
   specializations): establishes normal convergence of `√(k n) * (‖Φ (F n ω - J₁)‖^2 - ‖u₀‖^2)`
   and its square-root version whenever `u₀ = Φ (J₀ - J₁) ≠ 0`.
4. **Slutsky ratio perturbations and fixed-alternative divergence**
   (`ProbabilityTheory.tendsto_measureReal_abs_mul_ge_of_tendstoInDistribution`,
   `ProbabilityTheory.tendstoInDistribution_const_mul_add_of_tendsto_zero`,
   `ProbabilityTheory.tendstoInDistribution_scaled_mmd_ratio`,
   `ProbabilityTheory.tendsto_measureReal_norm_sq_ge_of_pos`).
-/

public section

noncomputable section

open Filter Finset MeasureTheory InnerProductSpace
open scoped ENNReal NNReal Topology RealInnerProductSpace ProbabilityTheory

namespace ProbabilityTheory

/-! ### 1. Multivariate Bernstein Approximation and Centered Gaussian Functionals -/

section MultivariateBernstein

/-- Dyadic grid point `(k r / n)_{r}` in `Cube01 d` for multivariate Bernstein approximation. -/
def cubeBernsteinGrid (d n : ℕ) (k : Fin d → Fin (n + 1)) : Cube01 d :=
  fun r ↦ bernstein.z (k r)

theorem cubeBernsteinGrid_def (d n : ℕ) (k : Fin d → Fin (n + 1)) :
    cubeBernsteinGrid d n k = fun r ↦ bernstein.z (k r) := by
  rfl

@[simp, grind =]
theorem cubeBernsteinGrid_apply (d n : ℕ) (k : Fin d → Fin (n + 1)) (r : Fin d) :
    cubeBernsteinGrid d n k r = bernstein.z (k r) := by
  rfl

private lemma continuous_finset_prod_cube {α ι : Type*} [TopologicalSpace α]
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x ↦ ∏ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction with
  | empty => simpa using continuous_const
  | @insert a s ha ih =>
    simp only [Finset.prod_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).mul
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- Tensor-product multivariate Bernstein basis polynomial on `Cube01 d`. -/
def cubeBernsteinBasis (d n : ℕ) (k : Fin d → Fin (n + 1)) : C(Cube01 d, ℝ) where
  toFun u := ∏ r : Fin d, bernstein n (k r) (u r)
  continuous_toFun := by
    refine continuous_finset_prod_cube Finset.univ fun r _ ↦ ?_
    exact (bernstein n (k r)).continuous.comp (continuous_apply r)

@[simp, grind =]
theorem cubeBernsteinBasis_apply (d n : ℕ) (k : Fin d → Fin (n + 1)) (u : Cube01 d) :
    cubeBernsteinBasis d n k u = ∏ r : Fin d, bernstein n (k r) (u r) := by
  rfl

theorem cubeBernsteinBasis_nonneg (d n : ℕ) (k : Fin d → Fin (n + 1)) (u : Cube01 d) :
    0 ≤ cubeBernsteinBasis d n k u := by
  rw [cubeBernsteinBasis_apply]
  exact Finset.prod_nonneg fun r _ ↦ bernstein_nonneg

theorem sum_cubeBernsteinBasis (d n : ℕ) (u : Cube01 d) :
    ∑ k : Fin d → Fin (n + 1), cubeBernsteinBasis d n k u = 1 := by
  simp only [cubeBernsteinBasis_apply]
  have hprod := Fintype.prod_sum (fun r (j : Fin (n + 1)) ↦ bernstein n j (u r))
  calc ∑ k : Fin d → Fin (n + 1), ∏ r : Fin d, bernstein n (k r) (u r)
      = ∏ r : Fin d, ∑ j : Fin (n + 1), bernstein n j (u r) := hprod.symm
    _ = ∏ _ : Fin d, (1 : ℝ) :=
        Finset.prod_congr rfl fun r _ ↦ bernstein.probability n (u r)
    _ = 1 := Finset.prod_const_one

private def cubeBernsteinLinearMap (d n : ℕ) : C(Cube01 d, ℝ) →ₗ[ℝ] C(Cube01 d, ℝ) where
  toFun f := ∑ k : Fin d → Fin (n + 1), f (cubeBernsteinGrid d n k) • cubeBernsteinBasis d n k
  map_add' f g := by
    ext u
    simp only [ContinuousMap.coe_sum, ContinuousMap.coe_smul, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul, ContinuousMap.add_apply, add_mul, Finset.sum_add_distrib]
  map_smul' c f := by
    ext u
    simp only [ContinuousMap.coe_sum, ContinuousMap.coe_smul, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul, RingHom.id_apply, ContinuousMap.smul_apply, mul_assoc, Finset.mul_sum]

/-- Multivariate Bernstein polynomial approximation operator on `C(Cube01 d, ℝ)`. -/
def cubeBernsteinApprox (d n : ℕ) : C(Cube01 d, ℝ) →L[ℝ] C(Cube01 d, ℝ) :=
  (cubeBernsteinLinearMap d n).mkContinuous 1 fun f ↦ by
    rw [one_mul]
    refine (ContinuousMap.norm_le _ (norm_nonneg f)).mpr fun u ↦ ?_
    simp only [cubeBernsteinLinearMap, LinearMap.coe_mk, AddHom.coe_mk, ContinuousMap.coe_sum,
      ContinuousMap.coe_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Real.norm_eq_abs]
    calc |∑ k : Fin d → Fin (n + 1),
          f (cubeBernsteinGrid d n k) * cubeBernsteinBasis d n k u|
        ≤ ∑ k : Fin d → Fin (n + 1),
            |f (cubeBernsteinGrid d n k) * cubeBernsteinBasis d n k u| :=
          Finset.abs_sum_le_sum_abs _ _
      _ = ∑ k : Fin d → Fin (n + 1),
            |f (cubeBernsteinGrid d n k)| * cubeBernsteinBasis d n k u := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [abs_mul, abs_of_nonneg (cubeBernsteinBasis_nonneg d n k u)]
      _ ≤ ∑ k : Fin d → Fin (n + 1), ‖f‖ * cubeBernsteinBasis d n k u := by
          refine Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_right ?_
            (cubeBernsteinBasis_nonneg d n k u)
          exact f.norm_coe_le_norm (cubeBernsteinGrid d n k)
      _ = ‖f‖ := by rw [← Finset.mul_sum, sum_cubeBernsteinBasis, mul_one]

theorem cubeBernsteinApprox_def (d n : ℕ) (f : C(Cube01 d, ℝ)) :
    cubeBernsteinApprox d n f =
      ∑ k : Fin d → Fin (n + 1), f (cubeBernsteinGrid d n k) • cubeBernsteinBasis d n k := by
  rfl

@[simp, grind =]
theorem cubeBernsteinApprox_apply (d n : ℕ) (f : C(Cube01 d, ℝ)) (u : Cube01 d) :
    cubeBernsteinApprox d n f u =
      ∑ k : Fin d → Fin (n + 1), f (cubeBernsteinGrid d n k) * cubeBernsteinBasis d n k u := by
  simp [cubeBernsteinApprox_def]

theorem norm_cubeBernsteinApprox_le (d n : ℕ) (f : C(Cube01 d, ℝ)) :
    ‖cubeBernsteinApprox d n f‖ ≤ ‖f‖ := by
  calc ‖cubeBernsteinApprox d n f‖
      ≤ ‖cubeBernsteinApprox d n‖ * ‖f‖ := (cubeBernsteinApprox d n).le_opNorm f
    _ ≤ 1 * ‖f‖ := mul_le_mul_of_nonneg_right
        (LinearMap.mkContinuous_norm_le (cubeBernsteinLinearMap d n) zero_le_one _) (norm_nonneg f)
    _ = ‖f‖ := one_mul _

private lemma sum_coord_diff_sq_mul_basis {d n : ℕ} (hn : n ≠ 0) (u : Cube01 d) (r : Fin d) :
    ∑ k : Fin d → Fin (n + 1),
        ((u r : ℝ) - (bernstein.z (k r) : ℝ)) ^ 2 * cubeBernsteinBasis d n k u =
      (u r : ℝ) * (1 - (u r : ℝ)) / n := by
  let h : Fin d → Fin (n + 1) → ℝ := fun s j ↦
    (if s = r then ((u r : ℝ) - (bernstein.z j : ℝ)) ^ 2 else 1) * bernstein n j (u s)
  have hprod_k (k : Fin d → Fin (n + 1)) :
      ((u r : ℝ) - (bernstein.z (k r) : ℝ)) ^ 2 * cubeBernsteinBasis d n k u =
        ∏ s : Fin d, h s (k s) := by
    rw [cubeBernsteinBasis_apply, Finset.prod_mul_distrib]
    congr 1
    rw [Finset.prod_ite_eq' Finset.univ r fun s ↦ ((u r : ℝ) - (bernstein.z (k s) : ℝ)) ^ 2]
    simp
  simp_rw [hprod_k]
  rw [← Fintype.prod_sum h]
  have hfac (s : Fin d) :
      (∑ j : Fin (n + 1), h s j) =
        if s = r then (u r : ℝ) * (1 - (u r : ℝ)) / n else 1 := by
    by_cases hsr : s = r
    · subst hsr
      simp only [h, ↓reduceIte]
      exact bernstein.variance hn (u s)
    · simp only [h, hsr, ↓reduceIte, one_mul]
      exact bernstein.probability n (u s)
  simp_rw [hfac, Finset.prod_ite_eq' Finset.univ r]
  simp

/-- Uniform convergence of multivariate Bernstein polynomial approximations on `Cube01 d`. -/
theorem tendsto_cubeBernsteinApprox (d : ℕ) (f : C(Cube01 d, ℝ)) :
    Tendsto (fun n ↦ cubeBernsteinApprox d n f) atTop (𝓝 f) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨δ, hδ, hf_uc⟩ :=
    Metric.uniformContinuous_iff.mp (CompactSpace.uniformContinuous_of_continuous f.continuous)
      (ε / 2) (half_pos hε)
  let δ' : ℝ := δ / 2
  have hδ' : 0 < δ' := half_pos hδ
  let C : ℝ := 2 * ‖f‖ * (d : ℝ) / (4 * δ' ^ 2)
  have hC : 0 ≤ C := by positivity
  let N : ℕ := Nat.ceil (4 * C / ε) + 1
  refine ⟨N, fun n hn ↦ ?_⟩
  have hn_pos : 0 < n := lt_of_lt_of_le (Nat.succ_pos _) hn
  have hn_ne : n ≠ 0 := hn_pos.ne'
  have hN_le : 4 * C / ε ≤ (n : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast (Nat.le_add_right _ 1).trans hn)
  have hC_bound : C / (n : ℝ) ≤ ε / 4 := by
    rw [div_le_iff₀ (by positivity)]
    calc C = (ε / 4) * (4 * C / ε) := by field_simp [hε.ne']
      _ ≤ (ε / 4) * (n : ℝ) := mul_le_mul_of_nonneg_left hN_le (by positivity)
  rw [dist_eq_norm]
  refine lt_of_le_of_lt ((ContinuousMap.norm_le _ (by positivity : (0 : ℝ) ≤ 3 * ε / 4)).mpr ?_)
    (by linarith)
  intro u
  rw [Real.norm_eq_abs, ContinuousMap.sub_apply, cubeBernsteinApprox_apply]
  have hdiff : (∑ k : Fin d → Fin (n + 1),
      f (cubeBernsteinGrid d n k) * cubeBernsteinBasis d n k u) - f u =
      ∑ k : Fin d → Fin (n + 1),
        (f (cubeBernsteinGrid d n k) - f u) * cubeBernsteinBasis d n k u := by
    have hfu : f u = ∑ k : Fin d → Fin (n + 1), f u * cubeBernsteinBasis d n k u := by
      rw [← Finset.mul_sum, sum_cubeBernsteinBasis, mul_one]
    nth_rw 1 [hfu]
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    ring
  rw [hdiff]
  have hterm (k : Fin d → Fin (n + 1)) :
      |(f (cubeBernsteinGrid d n k) - f u) * cubeBernsteinBasis d n k u| ≤
        (ε / 2) * cubeBernsteinBasis d n k u +
          (2 * ‖f‖ / δ' ^ 2) * (∑ r : Fin d, ((u r : ℝ) - (bernstein.z (k r) : ℝ)) ^ 2) *
            cubeBernsteinBasis d n k u := by
    have hb0 := cubeBernsteinBasis_nonneg d n k u
    rw [abs_mul, abs_of_nonneg hb0]
    by_cases hnear : ∀ r : Fin d, |(u r : ℝ) - (bernstein.z (k r) : ℝ)| ≤ δ'
    · have hdist : dist (cubeBernsteinGrid d n k) u ≤ δ' := by
        rw [dist_pi_le_iff hδ'.le]
        intro r
        rw [Subtype.dist_eq, Real.dist_eq, cubeBernsteinGrid_apply, abs_sub_comm]
        exact hnear r
      have hfu : |f (cubeBernsteinGrid d n k) - f u| ≤ ε / 2 :=
        (hf_uc (hdist.trans_lt (half_lt_self hδ))).le
      have hnonneg : 0 ≤ (2 * ‖f‖ / δ' ^ 2) *
          (∑ r : Fin d, ((u r : ℝ) - (bernstein.z (k r) : ℝ)) ^ 2) *
            cubeBernsteinBasis d n k u := by
        refine mul_nonneg (mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
          hb0
      linarith [mul_le_mul_of_nonneg_right hfu hb0]
    · push Not at hnear
      obtain ⟨r₀, hr₀⟩ := hnear
      have hone_le : 1 ≤
          (∑ r : Fin d, ((u r : ℝ) - (bernstein.z (k r) : ℝ)) ^ 2) / δ' ^ 2 := by
        rw [le_div_iff₀ (sq_pos_of_pos hδ'), one_mul]
        have hsq : δ' ^ 2 < ((u r₀ : ℝ) - (bernstein.z (k r₀) : ℝ)) ^ 2 := by
          rw [← sq_abs ((u r₀ : ℝ) - (bernstein.z (k r₀) : ℝ)), ← sq_abs δ', abs_of_pos hδ']
          exact sq_lt_sq' (by linarith [abs_nonneg ((u r₀ : ℝ) - (bernstein.z (k r₀) : ℝ))]) hr₀
        have hmem := Finset.single_le_sum
          (f := fun r : Fin d ↦ ((u r : ℝ) - (bernstein.z (k r) : ℝ)) ^ 2)
          (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ r₀)
        exact hsq.le.trans hmem
      have hbd : |f (cubeBernsteinGrid d n k) - f u| ≤ 2 * ‖f‖ := by
        calc |f (cubeBernsteinGrid d n k) - f u|
            ≤ |f (cubeBernsteinGrid d n k)| + |f u| := abs_sub _ _
          _ ≤ ‖f‖ + ‖f‖ := add_le_add (f.norm_coe_le_norm _) (f.norm_coe_le_norm _)
          _ = 2 * ‖f‖ := by ring
      have hbd2 : |f (cubeBernsteinGrid d n k) - f u| ≤
          (2 * ‖f‖ / δ' ^ 2) * ∑ r : Fin d, ((u r : ℝ) - (bernstein.z (k r) : ℝ)) ^ 2 := by
        calc |f (cubeBernsteinGrid d n k) - f u|
            ≤ 2 * ‖f‖ := hbd
          _ = (2 * ‖f‖) * 1 := (mul_one _).symm
          _ ≤ (2 * ‖f‖) *
              ((∑ r : Fin d, ((u r : ℝ) - (bernstein.z (k r) : ℝ)) ^ 2) / δ' ^ 2) :=
              mul_le_mul_of_nonneg_left hone_le (by positivity)
          _ = (2 * ‖f‖ / δ' ^ 2) *
              ∑ r : Fin d, ((u r : ℝ) - (bernstein.z (k r) : ℝ)) ^ 2 := by ring
      have h1 := mul_le_mul_of_nonneg_right hbd2 hb0
      have h2 : 0 ≤ (ε / 2) * cubeBernsteinBasis d n k u := mul_nonneg (half_pos hε).le hb0
      linarith
  have hsum_err : ∑ k : Fin d → Fin (n + 1),
      ((2 * ‖f‖ / δ' ^ 2) * (∑ r : Fin d, ((u r : ℝ) - (bernstein.z (k r) : ℝ)) ^ 2) *
        cubeBernsteinBasis d n k u) ≤ C / (n : ℝ) := by
    have hswap : ∑ k : Fin d → Fin (n + 1),
        ((2 * ‖f‖ / δ' ^ 2) * (∑ r : Fin d, ((u r : ℝ) - (bernstein.z (k r) : ℝ)) ^ 2) *
          cubeBernsteinBasis d n k u) =
        (2 * ‖f‖ / δ' ^ 2) * ∑ r : Fin d,
          ∑ k : Fin d → Fin (n + 1),
            ((u r : ℝ) - (bernstein.z (k r) : ℝ)) ^ 2 * cubeBernsteinBasis d n k u := by
      calc ∑ k : Fin d → Fin (n + 1),
            ((2 * ‖f‖ / δ' ^ 2) * (∑ r : Fin d, ((u r : ℝ) - (bernstein.z (k r) : ℝ)) ^ 2) *
              cubeBernsteinBasis d n k u)
          = ∑ k : Fin d → Fin (n + 1), ∑ r : Fin d,
              (2 * ‖f‖ / δ' ^ 2) *
                (((u r : ℝ) - (bernstein.z (k r) : ℝ)) ^ 2 * cubeBernsteinBasis d n k u) := by
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            rw [Finset.mul_sum, Finset.sum_mul]
            refine Finset.sum_congr rfl fun r _ ↦ by ring
        _ = ∑ r : Fin d, ∑ k : Fin d → Fin (n + 1),
              (2 * ‖f‖ / δ' ^ 2) *
                (((u r : ℝ) - (bernstein.z (k r) : ℝ)) ^ 2 * cubeBernsteinBasis d n k u) :=
            Finset.sum_comm
        _ = (2 * ‖f‖ / δ' ^ 2) * ∑ r : Fin d,
              ∑ k : Fin d → Fin (n + 1),
                ((u r : ℝ) - (bernstein.z (k r) : ℝ)) ^ 2 * cubeBernsteinBasis d n k u := by
            simp_rw [← Finset.mul_sum]
    rw [hswap]
    have hcoord (r : Fin d) :
        ∑ k : Fin d → Fin (n + 1),
            ((u r : ℝ) - (bernstein.z (k r) : ℝ)) ^ 2 * cubeBernsteinBasis d n k u ≤
          1 / (4 * (n : ℝ)) := by
      rw [sum_coord_diff_sq_mul_basis hn_ne u r]
      have hquad : (u r : ℝ) * (1 - (u r : ℝ)) ≤ 1 / 4 := by
        nlinarith [sq_nonneg ((u r : ℝ) - 1 / 2)]
      calc (u r : ℝ) * (1 - (u r : ℝ)) / (n : ℝ)
          ≤ (1 / 4) / (n : ℝ) := div_le_div_of_nonneg_right hquad (by positivity)
        _ = 1 / (4 * (n : ℝ)) := by ring
    calc (2 * ‖f‖ / δ' ^ 2) * ∑ r : Fin d,
          ∑ k : Fin d → Fin (n + 1),
            ((u r : ℝ) - (bernstein.z (k r) : ℝ)) ^ 2 * cubeBernsteinBasis d n k u
        ≤ (2 * ‖f‖ / δ' ^ 2) * ∑ _r : Fin d, (1 / (4 * (n : ℝ))) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun r _ ↦ hcoord r) (by positivity)
      _ = C / (n : ℝ) := by
          simp only [C, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          ring
  calc |∑ k : Fin d → Fin (n + 1),
        (f (cubeBernsteinGrid d n k) - f u) * cubeBernsteinBasis d n k u|
      ≤ ∑ k : Fin d → Fin (n + 1),
          |(f (cubeBernsteinGrid d n k) - f u) * cubeBernsteinBasis d n k u| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ k : Fin d → Fin (n + 1), ((ε / 2) * cubeBernsteinBasis d n k u +
          (2 * ‖f‖ / δ' ^ 2) * (∑ r : Fin d, ((u r : ℝ) - (bernstein.z (k r) : ℝ)) ^ 2) *
            cubeBernsteinBasis d n k u) :=
        Finset.sum_le_sum fun k _ ↦ hterm k
    _ = (ε / 2) * (∑ k : Fin d → Fin (n + 1), cubeBernsteinBasis d n k u) +
          ∑ k : Fin d → Fin (n + 1),
            ((2 * ‖f‖ / δ' ^ 2) * (∑ r : Fin d, ((u r : ℝ) - (bernstein.z (k r) : ℝ)) ^ 2) *
              cubeBernsteinBasis d n k u) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    _ ≤ (ε / 2) * 1 + C / (n : ℝ) := by
        rw [sum_cubeBernsteinBasis]
        exact add_le_add_right hsum_err _
    _ ≤ ε / 2 + ε / 4 := by linarith
    _ = 3 * ε / 4 := by ring

private lemma hasGaussianLaw_eval_cubeBernsteinApprox {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {B : Ω → C(Cube01 d, ℝ)}
    (hgauss : IsGaussianProcess (fun x ω ↦ B ω x) P)
    (hzero : ∀ x : Cube01 d, ∫ ω, B ω x ∂P = 0)
    (ℓ : C(Cube01 d, ℝ) →L[ℝ] ℝ) (n : ℕ) :
    HasGaussianLaw (fun ω ↦ ℓ (cubeBernsteinApprox d n (B ω))) P ∧
      ∫ ω, ℓ (cubeBernsteinApprox d n (B ω)) ∂P = 0 := by
  let w : (Fin d → Fin (n + 1)) → ℝ := fun k ↦ ℓ (cubeBernsteinBasis d n k)
  let Z : (Fin d → Fin (n + 1)) → Ω → ℝ := fun k ω ↦ w k • B ω (cubeBernsteinGrid d n k)
  have heq : (fun ω ↦ ℓ (cubeBernsteinApprox d n (B ω))) = fun ω ↦ ∑ k, Z k ω := by
    ext ω
    rw [cubeBernsteinApprox_def, map_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    dsimp only [Z, w]
    rw [map_smul, smul_eq_mul, smul_eq_mul, mul_comm]
  have hZg : IsGaussianProcess Z P :=
    (hgauss.comp_right (cubeBernsteinGrid d n)).smul w
  have hint_k (k : Fin d → Fin (n + 1)) : Integrable (Z k) P :=
    (hZg.hasGaussianLaw_eval k).integrable
  have hsum_int : ∫ ω, (∑ k, Z k ω) ∂P = 0 := by
    rw [integral_finsetSum Finset.univ fun k _ ↦ hint_k k]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    simp only [Z, smul_eq_mul, integral_const_mul, hzero (cubeBernsteinGrid d n k), mul_zero]
  rw [heq]
  exact ⟨hZg.hasGaussianLaw_fun_sum, hsum_int⟩

/-- Every continuous linear functional `ℓ : C(Cube01 d, ℝ) →L[ℝ] ℝ` applied to a measurable
centered Gaussian process `B : Ω → C(Cube01 d, ℝ)` has a centered Gaussian law (`HasGaussianLaw`,
`∫ ω, ℓ (B ω) ∂P = 0`), is square-integrable, and is the `L²(P)` limit of
`ℓ ∘ cubeBernsteinApprox d n ∘ B`. -/
theorem hasGaussianLaw_continuousLinear_of_isGaussianProcess {d : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {B : Ω → C(Cube01 d, ℝ)}
    (hB : AEMeasurable B P) (hgauss : IsGaussianProcess (fun x ω ↦ B ω x) P)
    (hzero : ∀ x : Cube01 d, ∫ ω, B ω x ∂P = 0) (ℓ : C(Cube01 d, ℝ) →L[ℝ] ℝ) :
    HasGaussianLaw (fun ω ↦ ℓ (B ω)) P ∧
      ∫ ω, ℓ (B ω) ∂P = 0 ∧
      MemLp (fun ω ↦ ℓ (B ω)) 2 P ∧
      P.map (fun ω ↦ ℓ (B ω)) =
        gaussianReal 0 (∫ ω, (ℓ (B ω)) ^ 2 ∂P).toNNReal := by
  let Y : ℕ → Ω → ℝ := fun n ω ↦ ℓ (cubeBernsteinApprox d n (B ω))
  let L : Ω → ℝ := fun ω ↦ ℓ (B ω)
  have hL_ae : AEMeasurable L P := ℓ.continuous.measurable.comp_aemeasurable hB
  have hYg (n : ℕ) : HasGaussianLaw (Y n) P ∧ ∫ ω, Y n ω ∂P = 0 :=
    hasGaussianLaw_eval_cubeBernsteinApprox hgauss hzero ℓ n
  let v : ℕ → ℝ := fun n ↦ ∫ ω, (Y n ω) ^ 2 ∂P
  have hv_nn (n : ℕ) : 0 ≤ v n := integral_nonneg fun _ ↦ sq_nonneg _
  have hYn_cf (n : ℕ) (t : ℝ) :
      charFun (P.map (Y n)) t = Complex.exp (-((v n : ℂ) * (t : ℂ) ^ 2 / 2)) := by
    have hvar : Var[Y n; P] = v n := by
      rw [variance_eq_integral (hYg n).1.memLp_two.aemeasurable]
      simp_rw [(hYg n).2, sub_zero]
      rfl
    rw [(hYg n).1.map_eq_gaussianReal, (hYg n).2, hvar, charFun_gaussianReal,
      Real.coe_toNNReal (v n) (hv_nn n)]
    simp [sub_eq_add_neg]
  have hcf_lim (t : ℝ) :
      Tendsto (fun n ↦ charFun (P.map (Y n)) t) atTop (𝓝 (charFun (P.map L) t)) := by
    have heq_n (n : ℕ) :
        charFun (P.map (Y n)) t = ∫ ω, Complex.exp (((t * Y n ω : ℝ) : ℂ) * Complex.I) ∂P := by
      rw [charFun_apply_real, integral_map (hYg n).1.memLp_two.aemeasurable (by fun_prop)]
      exact integral_congr_ae (ae_of_all _ fun _ ↦ by push_cast; ring)
    have heq_L :
        charFun (P.map L) t = ∫ ω, Complex.exp (((t * L ω : ℝ) : ℂ) * Complex.I) ∂P := by
      rw [charFun_apply_real, integral_map hL_ae (by fun_prop)]
      exact integral_congr_ae (ae_of_all _ fun _ ↦ by push_cast; ring)
    simp_rw [heq_n]
    rw [heq_L]
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ))
      (fun n ↦ (((Complex.continuous_exp.comp
        ((Complex.continuous_ofReal.comp (continuous_const.mul continuous_id)).mul
          continuous_const)).measurable).comp_aemeasurable
        (hYg n).1.memLp_two.aemeasurable).aestronglyMeasurable)
      (integrable_const 1)
      (fun n ↦ ae_of_all _ fun ω ↦ (Complex.norm_exp_ofReal_mul_I _).le)
      (ae_of_all _ fun ω ↦ ?_)
    have h_pt : Tendsto (fun n ↦ Y n ω) atTop (𝓝 (L ω)) :=
      (ℓ.continuous.tendsto _).comp (tendsto_cubeBernsteinApprox d (B ω))
    exact ((Complex.continuous_exp.comp
      ((Complex.continuous_ofReal.comp (continuous_const.mul continuous_id)).mul
        continuous_const)).tendsto _).comp h_pt
  let φ : ℝ → ℂ := charFun (P.map L)
  have hφ_cont : Continuous φ := continuous_charFun
  have hφ_zero : φ 0 = 1 := by
    have : IsProbabilityMeasure (P.map L) :=
      (Measure.isProbabilityMeasure_map_iff hL_ae).mpr inferInstance
    dsimp only [φ]
    rw [charFun_zero, probReal_univ, Complex.ofReal_one]
  have hre_zero : (Complex.re ∘ φ) 0 = 1 := by
    dsimp only [Function.comp_def]
    rw [hφ_zero]
    simp
  have hnhds : ∀ᶠ t in 𝓝 (0 : ℝ), 0 < (φ t).re :=
    (Complex.continuous_re.comp hφ_cont).continuousAt.eventually
      (lt_mem_nhds (by rw [hre_zero]; exact zero_lt_one))
  obtain ⟨r, hr_pos, hr_ball⟩ := Metric.eventually_nhds_iff.mp hnhds
  let t₀ : ℝ := r / 2
  have ht₀_pos : 0 < t₀ := half_pos hr_pos
  have ht₀_re : 0 < (φ t₀).re := hr_ball (by
    rw [Real.dist_eq, sub_zero, abs_of_pos ht₀_pos]; exact half_lt_self hr_pos)
  have hre_tend : Tendsto (fun n ↦ Real.exp (-v n * t₀ ^ 2 / 2)) atTop (𝓝 (φ t₀).re) := by
    have heq_re (n : ℕ) : (charFun (P.map (Y n)) t₀).re = Real.exp (-v n * t₀ ^ 2 / 2) := by
      rw [hYn_cf n t₀]
      have hexp : -((v n : ℂ) * (t₀ : ℂ) ^ 2 / 2) = ((-v n * t₀ ^ 2 / 2 : ℝ) : ℂ) := by
        push_cast; ring
      rw [hexp, ← Complex.ofReal_exp, Complex.ofReal_re]
    refine ((Complex.continuous_re.tendsto _).comp (hcf_lim t₀)).congr fun n ↦ ?_
    exact heq_re n
  let vLim : ℝ := -2 / t₀ ^ 2 * Real.log (φ t₀).re
  have hv_tend : Tendsto v atTop (𝓝 vLim) := by
    have hlog : Tendsto (fun n ↦ Real.log (Real.exp (-v n * t₀ ^ 2 / 2))) atTop
        (𝓝 (Real.log (φ t₀).re)) :=
      (Real.continuousAt_log ht₀_re.ne').tendsto.comp hre_tend
    have heq_v (n : ℕ) : -2 / t₀ ^ 2 * Real.log (Real.exp (-v n * t₀ ^ 2 / 2)) = v n := by
      rw [Real.log_exp]
      field_simp [ht₀_pos.ne']
    exact (tendsto_const_nhds.mul hlog).congr heq_v
  have hvLim_nn : 0 ≤ vLim := ge_of_tendsto hv_tend (Eventually.of_forall hv_nn)
  have hmap_eq : P.map L = gaussianReal 0 vLim.toNNReal := by
    refine Measure.ext_of_charFun (funext fun t ↦ ?_)
    have hlim_rhs : Tendsto (fun n ↦ charFun (P.map (Y n)) t) atTop
        (𝓝 (charFun (gaussianReal 0 vLim.toNNReal) t)) := by
      simp_rw [hYn_cf]
      rw [charFun_gaussianReal, Real.coe_toNNReal vLim hvLim_nn]
      have hcon : Complex.exp ((t : ℂ) * (0 : ℝ) * Complex.I - (vLim : ℂ) * (t : ℂ) ^ 2 / 2) =
          Complex.exp (-((vLim : ℂ) * (t : ℂ) ^ 2 / 2)) := by
        simp [sub_eq_add_neg]
      rw [hcon]
      have hcont_c : Continuous fun x : ℝ ↦ Complex.exp (-((x : ℂ) * (t : ℂ) ^ 2 / 2)) := by
        fun_prop
      exact (hcont_c.tendsto _).comp hv_tend
    exact tendsto_nhds_unique (hcf_lim t) hlim_rhs
  have hLaw : HasLaw L (gaussianReal 0 vLim.toNNReal) P := ⟨hL_ae, hmap_eq⟩
  have hGauss : HasGaussianLaw L P := hLaw.hasGaussianLaw
  have hMem : MemLp L 2 P := hGauss.memLp_two
  have hInt0 : ∫ ω, L ω ∂P = 0 := by
    change ∫ ω, id (L ω) ∂P = 0
    rw [← integral_map hL_ae aestronglyMeasurable_id, hmap_eq]
    exact integral_id_gaussianReal
  have hv_sq : ∫ ω, (L ω) ^ 2 ∂P = vLim := by
    have hvar : Var[L; P] = ∫ ω, (L ω) ^ 2 ∂P := by
      rw [variance_eq_integral hMem.aemeasurable]
      simp_rw [hInt0, sub_zero]
    have hvar_eq : Var[L; P] = vLim := by
      calc Var[L; P] = Var[id ∘ L; P] := rfl
        _ = Var[id; P.map L] := (variance_map aemeasurable_id hL_ae).symm
        _ = Var[id; gaussianReal 0 vLim.toNNReal] := by rw [hmap_eq]
        _ = (vLim.toNNReal : ℝ) := variance_id_gaussianReal
        _ = vLim := Real.coe_toNNReal vLim hvLim_nn
    rw [← hvar, hvar_eq]
  rw [hv_sq]
  exact ⟨hGauss, hInt0, hMem, hmap_eq⟩

/-- `L²(P)` convergence of `ℓ (cubeBernsteinApprox d n (B ω))` to `ℓ (B ω)` for any centered
continuous Gaussian process `B` on `Cube01 d` and `ℓ : C(Cube01 d, ℝ) →L[ℝ] ℝ`. -/
theorem tendsto_l2_cubeBernsteinApprox_of_isGaussianProcess {d : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {B : Ω → C(Cube01 d, ℝ)}
    (hB : AEMeasurable B P) (hgauss : IsGaussianProcess (fun x ω ↦ B ω x) P)
    (hzero : ∀ x : Cube01 d, ∫ ω, B ω x ∂P = 0) (ℓ : C(Cube01 d, ℝ) →L[ℝ] ℝ) :
    Tendsto (fun n ↦ ∫ ω, (ℓ (cubeBernsteinApprox d n (B ω)) - ℓ (B ω)) ^ 2 ∂P)
      atTop (𝓝 0) := by
  let Δ : ℕ → C(Cube01 d, ℝ) →L[ℝ] ℝ := fun n ↦ ℓ.comp (cubeBernsteinApprox d n) - ℓ
  have hΔ (n : ℕ) := hasGaussianLaw_continuousLinear_of_isGaussianProcess hB hgauss hzero (Δ n)
  have hcf_one : Tendsto (fun n ↦ charFun (P.map (fun ω ↦ Δ n (B ω))) 1) atTop (𝓝 1) := by
    have heq (n : ℕ) :
        charFun (P.map (fun ω ↦ Δ n (B ω))) 1 =
          ∫ ω, Complex.exp (((Δ n (B ω) : ℝ) : ℂ) * Complex.I) ∂P := by
      rw [charFun_apply_real, integral_map (hΔ n).2.2.1.aemeasurable (by fun_prop)]
      exact integral_congr_ae (ae_of_all _ fun _ ↦ by simp)
    simp_rw [heq]
    have h1 : (1 : ℂ) = ∫ _ω : Ω, (1 : ℂ) ∂P := by
      rw [integral_const, probReal_univ, one_smul]
    rw [h1]
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ))
      (fun n ↦ (((Complex.continuous_exp.comp
        (Complex.continuous_ofReal.mul continuous_const)).measurable).comp_aemeasurable
        (hΔ n).2.2.1.aemeasurable).aestronglyMeasurable)
      (integrable_const 1)
      (fun n ↦ ae_of_all _ fun ω ↦ (Complex.norm_exp_ofReal_mul_I _).le)
      (ae_of_all _ fun ω ↦ ?_)
    have hpt : Tendsto (fun n ↦ Δ n (B ω)) atTop (𝓝 0) := by
      have hsub : Tendsto (fun n ↦ ℓ (cubeBernsteinApprox d n (B ω)) - ℓ (B ω))
          atTop (𝓝 (ℓ (B ω) - ℓ (B ω))) :=
        ((ℓ.continuous.tendsto _).comp (tendsto_cubeBernsteinApprox d (B ω))).sub
          tendsto_const_nhds
      rw [sub_self] at hsub
      refine hsub.congr fun n ↦ ?_
      dsimp only [Δ]
      rw [sub_apply, ContinuousLinearMap.coe_comp, Function.comp_def]
    have hce : Continuous fun x : ℝ ↦ Complex.exp ((x : ℂ) * Complex.I) := by fun_prop
    simpa only [Function.comp_def, Complex.ofReal_zero, zero_mul, Complex.exp_zero] using
      (hce.tendsto 0).comp hpt
  have hre : Tendsto (fun n ↦ Real.exp (-(∫ ω, (Δ n (B ω)) ^ 2 ∂P) / 2)) atTop (𝓝 1) := by
    have heq (n : ℕ) :
        (charFun (P.map (fun ω ↦ Δ n (B ω))) 1).re =
          Real.exp (-(∫ ω, (Δ n (B ω)) ^ 2 ∂P) / 2) := by
      rw [(hΔ n).2.2.2, charFun_gaussianReal]
      have hnn : 0 ≤ ∫ ω, (Δ n (B ω)) ^ 2 ∂P := integral_nonneg fun _ ↦ sq_nonneg _
      rw [Real.coe_toNNReal _ hnn]
      have hexp : ((1 : ℝ) : ℂ) * (0 : ℝ) * Complex.I -
          ((∫ ω, (Δ n (B ω)) ^ 2 ∂P : ℝ) : ℂ) * ((1 : ℝ) : ℂ) ^ 2 / 2 =
          ((-(∫ ω, (Δ n (B ω)) ^ 2 ∂P) / 2 : ℝ) : ℂ) := by
        push_cast; ring
      rw [hexp, ← Complex.ofReal_exp, Complex.ofReal_re]
    refine ((Complex.continuous_re.tendsto 1).comp hcf_one).congr fun n ↦ ?_
    exact heq n
  have hlog := (Real.continuousAt_log one_ne_zero).tendsto.comp hre
  rw [Real.log_one] at hlog
  have hfin : Tendsto (fun n ↦ ∫ ω, (Δ n (B ω)) ^ 2 ∂P) atTop (𝓝 0) := by
    have heq (n : ℕ) : -2 * Real.log (Real.exp (-(∫ ω, (Δ n (B ω)) ^ 2 ∂P) / 2)) =
        ∫ ω, (Δ n (B ω)) ^ 2 ∂P := by
      rw [Real.log_exp]; ring
    have h0 := (tendsto_const_nhds (x := (-2 : ℝ))).mul hlog
    rw [mul_zero] at h0
    exact h0.congr heq
  refine hfin.congr fun n ↦ ?_
  refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
  dsimp only [Δ]
  rw [sub_apply, ContinuousLinearMap.coe_comp, Function.comp_def]

/-- Specialization of `hasGaussianLaw_continuousLinear_of_isGaussianProcess` to
`pinnedBridgeLaw`. -/
theorem hasGaussianLaw_continuousLinear_pinnedBridgeLaw {d : ℕ} (μ : Measure (Cube01 d))
    [IsProbabilityMeasure μ] (hcont : Continuous (cubeCdf μ)) (ℓ : C(Cube01 d, ℝ) →L[ℝ] ℝ) :
    HasGaussianLaw ℓ (pinnedBridgeLaw μ hcont : Measure C(Cube01 d, ℝ)) ∧
      ∫ f, ℓ f ∂(pinnedBridgeLaw μ hcont : Measure C(Cube01 d, ℝ)) = 0 ∧
      MemLp ℓ 2 (pinnedBridgeLaw μ hcont : Measure C(Cube01 d, ℝ)) ∧
      (pinnedBridgeLaw μ hcont : Measure C(Cube01 d, ℝ)).map ℓ =
        gaussianReal 0
          (∫ f, (ℓ f) ^ 2 ∂(pinnedBridgeLaw μ hcont : Measure C(Cube01 d, ℝ))).toNNReal :=
  hasGaussianLaw_continuousLinear_of_isGaussianProcess (B := id) aemeasurable_id
    (isGaussianProcess_eval_pinnedBridgeLaw μ hcont) (integral_eval_pinnedBridgeLaw μ hcont) ℓ

/-- Pushforward of `pinnedBridgeLaw` under any `T : C(Cube01 d, ℝ) →L[ℝ] C(Cube01 d, ℝ)` maps
any `ℓ : C(Cube01 d, ℝ) →L[ℝ] ℝ` to a centered Gaussian law. -/
theorem hasGaussianLaw_continuousLinear_map_pinnedBridgeLaw {d : ℕ} (μ : Measure (Cube01 d))
    [IsProbabilityMeasure μ] (hcont : Continuous (cubeCdf μ))
    (T : C(Cube01 d, ℝ) →L[ℝ] C(Cube01 d, ℝ)) (ℓ : C(Cube01 d, ℝ) →L[ℝ] ℝ) :
    HasGaussianLaw ℓ
        ((pinnedBridgeLaw μ hcont : Measure C(Cube01 d, ℝ)).map T) ∧
      ∫ f, ℓ f ∂((pinnedBridgeLaw μ hcont : Measure C(Cube01 d, ℝ)).map T) = 0 ∧
      ((pinnedBridgeLaw μ hcont : Measure C(Cube01 d, ℝ)).map T).map ℓ =
        gaussianReal 0
          (∫ f, (ℓ f) ^ 2
            ∂((pinnedBridgeLaw μ hcont : Measure C(Cube01 d, ℝ)).map T)).toNNReal := by
  let P_W : Measure C(Cube01 d, ℝ) := pinnedBridgeLaw μ hcont
  have hcomp := hasGaussianLaw_continuousLinear_pinnedBridgeLaw μ hcont (ℓ.comp T)
  have hT_meas : AEMeasurable T P_W := T.continuous.measurable.aemeasurable
  have hmap_eq : (P_W.map T).map ℓ = P_W.map (ℓ.comp T) :=
    Measure.map_map ℓ.continuous.measurable T.continuous.measurable
  have hint_eq : ∫ f, ℓ f ∂(P_W.map T) = ∫ f, (ℓ.comp T) f ∂P_W :=
    integral_map hT_meas ℓ.continuous.aestronglyMeasurable
  have hint_sq_eq : ∫ f, (ℓ f) ^ 2 ∂(P_W.map T) = ∫ f, ((ℓ.comp T) f) ^ 2 ∂P_W :=
    integral_map hT_meas (ℓ.continuous.pow 2).aestronglyMeasurable
  have h_law : HasLaw ℓ (P_W.map (ℓ.comp T)) (P_W.map T) :=
    ⟨ℓ.continuous.aemeasurable, hmap_eq⟩
  have hgauss : HasGaussianLaw ℓ (P_W.map T) := by
    have : IsGaussian (P_W.map (ℓ.comp T)) := hcomp.2.2.2 ▸ inferInstance
    exact h_law.hasGaussianLaw
  refine ⟨hgauss, hint_eq.trans hcomp.2.1, ?_⟩
  rw [hmap_eq, hint_sq_eq]
  exact hcomp.2.2.2

end MultivariateBernstein

/-! ### 2. Slutsky Perturbations and Hadamard Functional Delta-Method MMD Limits -/

section SlutskyAndHadamard

/-- If `S n` converges in distribution to `S'` and `c n → 0`, then `c n * S n ω → 0` in
probability. -/
theorem tendsto_measureReal_abs_mul_ge_of_tendstoInDistribution {ι Ω' : Type*}
    {Ω : ι → Type*} {l : Filter ι} [∀ i, MeasurableSpace (Ω i)] [MeasurableSpace Ω']
    {P : (i : ι) → Measure (Ω i)} [∀ i, IsProbabilityMeasure (P i)]
    {P' : Measure Ω'} [IsProbabilityMeasure P']
    {S : (i : ι) → Ω i → ℝ} {S' : Ω' → ℝ} {c : ι → ℝ}
    (hS : TendstoInDistribution S l S' P P') (hc : Tendsto c l (𝓝 0))
    (hS'_meas : AEMeasurable S' P') {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun i ↦ (P i).real {ω | ε ≤ |c i * S i ω|}) l (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro η hη
  have hS'_int : Tendsto (fun M : ℕ ↦ P'.real {ω' | (M : ℝ) ≤ |S' ω'|}) atTop (𝓝 0) := by
    have hinter : (⋂ M : ℕ, {ω' : Ω' | (M : ℝ) ≤ |S' ω'|}) = ∅ := by
      ext ω'
      simp only [Set.mem_iInter, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_forall,
        not_le]
      exact exists_nat_gt |S' ω'|
    have hmeas_M (M : ℕ) : NullMeasurableSet {ω' : Ω' | (M : ℝ) ≤ |S' ω'|} P' :=
      nullMeasurableSet_le aemeasurable_const (continuous_abs.measurable.comp_aemeasurable hS'_meas)
    have ht := tendsto_measure_iInter_atTop (μ := P') (fun M ↦ hmeas_M M)
      (fun _ _ hmn ω' h ↦ by
        simp only [Set.mem_ofPred_eq] at h ⊢
        exact le_trans (by exact_mod_cast hmn) h)
      ⟨0, measure_ne_top P' _⟩
    rw [hinter, measure_empty] at ht
    simpa only [measureReal_def, ENNReal.toReal_zero, Function.comp_def] using
      (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp ht
  obtain ⟨M, hM⟩ := (Metric.tendsto_atTop.mp hS'_int) (η / 2) (half_pos hη)
  have hM_lt : P'.real {ω' | (M : ℝ) ≤ |S' ω'|} < η / 2 := by
    have h0 := hM M le_rfl
    rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg] at h0
    exact h0
  let ψFun : ℝ → ℝ := fun x ↦ max 0 (min 1 (|x| - M))
  have hψ_cont : Continuous ψFun := by fun_prop
  have hψ_nonneg_fun (x : ℝ) : 0 ≤ ψFun x := le_max_left _ _
  have hψ_le_one_fun (x : ℝ) : ψFun x ≤ 1 := max_le zero_le_one (min_le_left _ _)
  have hψ_bd (x : ℝ) : ‖ψFun x‖ ≤ 1 := by
    rw [Real.norm_of_nonneg (hψ_nonneg_fun x)]
    exact hψ_le_one_fun x
  let ψ : BoundedContinuousFunction ℝ ℝ :=
    BoundedContinuousFunction.mkOfBound ⟨ψFun, hψ_cont⟩ 1 fun x y ↦ by
      simpa only [ContinuousMap.coe_mk, sub_zero] using
        Real.dist_le_of_mem_Icc ⟨hψ_nonneg_fun x, hψ_le_one_fun x⟩
          ⟨hψ_nonneg_fun y, hψ_le_one_fun y⟩
  have hψ_nonneg (x : ℝ) : 0 ≤ ψ x := le_max_left _ _
  have hψ_le_one (x : ℝ) : ψ x ≤ 1 := max_le zero_le_one (min_le_left _ _)
  have hψ_ind (x : ℝ) (hx : (M + 1 : ℝ) ≤ |x|) : 1 ≤ ψ x := by
    change 1 ≤ max 0 (min 1 (|x| - M))
    exact le_max_of_le_right (le_min le_rfl (by linarith))
  have hψ_supp (x : ℝ) (hx : ψ x ≠ 0) : (M : ℝ) ≤ |x| := by
    change max 0 (min 1 (|x| - M)) ≠ 0 at hx
    by_contra hlt
    push Not at hlt
    have h0 : min 1 (|x| - M) ≤ 0 := min_le_of_right_le (by linarith)
    exact hx (max_eq_left h0)
  have h_int_lim :
      Tendsto (fun i ↦ ∫ ω, ψ (S i ω) ∂(P i)) l (𝓝 (∫ ω', ψ (S' ω') ∂P')) :=
    (tendstoInDistribution_iff_forall_integral_rclike_tendsto ℝ hS.forall_aemeasurable
      hS'_meas).mp hS ψ
  have hc_ev : ∀ᶠ i in l, |c i| * (M + 1 : ℝ) < ε := by
    have hlim : Tendsto (fun i ↦ |c i| * (M + 1 : ℝ)) l (𝓝 0) := by
      simpa only [Function.comp_def, abs_zero, zero_mul] using
        (continuous_abs.tendsto 0 |>.comp hc).mul_const _
    exact hlim.eventually (gt_mem_nhds hε)
  have hint_ev : ∀ᶠ i in l, ∫ ω, ψ (S i ω) ∂(P i) < ∫ ω', ψ (S' ω') ∂P' + η / 2 :=
    h_int_lim.eventually (gt_mem_nhds (lt_add_of_pos_right _ (half_pos hη)))
  filter_upwards [hc_ev, hint_ev] with i hci hi_int
  rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg]
  have hsub : {ω | ε ≤ |c i * S i ω|} ⊆ {ω | (M + 1 : ℝ) ≤ |S i ω|} := by
    intro ω hω
    by_contra hlt
    have hlt' : |S i ω| < (M + 1 : ℝ) := not_le.mp hlt
    have habs : |c i * S i ω| < ε := by
      calc |c i * S i ω| = |c i| * |S i ω| := abs_mul _ _
        _ ≤ |c i| * (M + 1 : ℝ) := mul_le_mul_of_nonneg_left hlt'.le (abs_nonneg _)
        _ < ε := hci
    exact not_le_of_gt habs hω
  obtain ⟨Si, hSi_meas, hSi_ae⟩ := hS.forall_aemeasurable i
  have hS'_meas_copy := hS'_meas
  obtain ⟨S'm, hS'm_meas, hS'm_ae⟩ := hS'_meas_copy
  have hmeas_S : AEStronglyMeasurable (fun ω ↦ ψ (S i ω)) (P i) :=
    (ψ.continuous.measurable.comp_aemeasurable (hS.forall_aemeasurable i)).aestronglyMeasurable
  have hint_S : Integrable (fun ω ↦ ψ (S i ω)) (P i) :=
    Integrable.of_bound hmeas_S 1 (ae_of_all _ fun ω ↦ hψ_bd (S i ω))
  have hmeas_ind : MeasurableSet {ω | (M + 1 : ℝ) ≤ |Si ω|} :=
    measurableSet_le measurable_const (continuous_abs.measurable.comp hSi_meas)
  have hP_eq_ind : (P i).real {ω | (M + 1 : ℝ) ≤ |S i ω|} =
      (P i).real {ω | (M + 1 : ℝ) ≤ |Si ω|} := by
    simp only [measureReal_def]
    refine congrArg ENNReal.toReal (measure_congr (hSi_ae.mono fun ω hω ↦ ?_))
    simp only [Set.mem_ofPred_eq, hω]
  have h_int_Si : ∫ ω, ψ (S i ω) ∂(P i) = ∫ ω, ψ (Si ω) ∂(P i) :=
    integral_congr_ae (hSi_ae.mono fun ω hω ↦ by simp [hω])
  have hP_le : (P i).real {ω | (M + 1 : ℝ) ≤ |S i ω|} ≤ ∫ ω, ψ (S i ω) ∂(P i) := by
    rw [hP_eq_ind, h_int_Si]
    calc (P i).real {ω | (M + 1 : ℝ) ≤ |Si ω|}
        = ∫ ω, {ω | (M + 1 : ℝ) ≤ |Si ω|}.indicator (fun _ ↦ (1 : ℝ)) ω ∂(P i) := by
          rw [integral_indicator_const (1 : ℝ) hmeas_ind, smul_eq_mul, mul_one]
      _ ≤ ∫ ω, ψ (Si ω) ∂(P i) := by
          refine integral_mono_ae (Integrable.indicator (integrable_const 1) hmeas_ind)
            (hint_S.congr (hSi_ae.mono fun ω hω ↦ by simp [hω])) (ae_of_all _ fun ω ↦ ?_)
          by_cases hω : (M + 1 : ℝ) ≤ |Si ω|
          · rw [Set.indicator_of_mem hω]
            exact hψ_ind _ hω
          · rw [Set.indicator_of_notMem hω]
            exact hψ_nonneg _
  have hP'_le : ∫ ω', ψ (S' ω') ∂P' ≤ P'.real {ω' | (M : ℝ) ≤ |S' ω'|} := by
    have hmeas_S' : AEStronglyMeasurable (fun ω' ↦ ψ (S' ω')) P' :=
      (ψ.continuous.measurable.comp_aemeasurable hS'_meas).aestronglyMeasurable
    have hint_S' : Integrable (fun ω' ↦ ψ (S' ω')) P' :=
      Integrable.of_bound hmeas_S' 1 (ae_of_all _ fun ω' ↦ hψ_bd (S' ω'))
    have hmeas_M' : MeasurableSet {ω' : Ω' | (M : ℝ) ≤ |S'm ω'|} :=
      measurableSet_le measurable_const (continuous_abs.measurable.comp hS'm_meas)
    have hP'_eq : P'.real {ω' | (M : ℝ) ≤ |S' ω'|} = P'.real {ω' | (M : ℝ) ≤ |S'm ω'|} := by
      simp only [measureReal_def]
      refine congrArg ENNReal.toReal (measure_congr (hS'm_ae.mono fun ω' hω' ↦ ?_))
      simp only [Set.mem_ofPred_eq, hω']
    have h_int_S'm : ∫ ω', ψ (S' ω') ∂P' = ∫ ω', ψ (S'm ω') ∂P' :=
      integral_congr_ae (hS'm_ae.mono fun ω' hω' ↦ by simp [hω'])
    rw [hP'_eq, h_int_S'm]
    calc ∫ ω', ψ (S'm ω') ∂P'
        ≤ ∫ ω', {ω' : Ω' | (M : ℝ) ≤ |S'm ω'|}.indicator (fun _ ↦ (1 : ℝ)) ω' ∂P' := by
          refine integral_mono_ae (hint_S'.congr (hS'm_ae.mono fun ω' hω' ↦ by simp [hω']))
            (Integrable.indicator (integrable_const 1) hmeas_M') (ae_of_all _ fun ω' ↦ ?_)
          by_cases hω' : (M : ℝ) ≤ |S'm ω'|
          · rw [Set.indicator_of_mem hω']
            exact hψ_le_one _
          · rw [Set.indicator_of_notMem hω']
            by_contra hne
            exact hω' (hψ_supp _ (not_le.mp hne).ne')
      _ = P'.real {ω' | (M : ℝ) ≤ |S'm ω'|} := by
          rw [integral_indicator_const (1 : ℝ) hmeas_M', smul_eq_mul, mul_one]
  calc (P i).real {ω | ε ≤ |c i * S i ω|}
      ≤ (P i).real {ω | (M + 1 : ℝ) ≤ |S i ω|} := measureReal_mono hsub
    _ ≤ ∫ ω, ψ (S i ω) ∂(P i) := hP_le
    _ < ∫ ω', ψ (S' ω') ∂P' + η / 2 := hi_int
    _ ≤ P'.real {ω' | (M : ℝ) ≤ |S' ω'|} + η / 2 := by linarith [hP'_le]
    _ < η / 2 + η / 2 := by linarith [hM_lt]
    _ = η := add_halves η

/-- Slutsky additive vanishing-scale perturbation: if `X i →_d Z`, `S i →_d S'`, and `c i → 0`,
then `X i + c i * S i →_d Z`. -/
theorem tendstoInDistribution_const_mul_add_of_tendsto_zero {ι Ω' : Type*}
    {Ω : ι → Type*} {l : Filter ι} [l.IsCountablyGenerated] [∀ i, MeasurableSpace (Ω i)]
    [MeasurableSpace Ω'] {P : (i : ι) → Measure (Ω i)} [∀ i, IsProbabilityMeasure (P i)]
    {P' : Measure Ω'} [IsProbabilityMeasure P']
    {X S : (i : ι) → Ω i → ℝ} {Z S' : Ω' → ℝ} {c : ι → ℝ}
    (hXZ : TendstoInDistribution X l Z P P') (hS : TendstoInDistribution S l S' P P')
    (hc : Tendsto c l (𝓝 0)) (hS'_meas : AEMeasurable S' P')
    (hXS_meas : ∀ i, AEMeasurable (fun ω ↦ X i ω + c i * S i ω) (P i)) :
    TendstoInDistribution (fun i ω ↦ X i ω + c i * S i ω) l Z P P' := by
  refine tendstoInDistribution_of_tendsto_measure_dist_ge hXZ hXS_meas fun ε hε ↦ ?_
  have ht := tendsto_measureReal_abs_mul_ge_of_tendstoInDistribution hS hc hS'_meas hε
  refine ht.congr fun i ↦ ?_
  congr 1; ext ω
  simp

/-- General Slutsky perturbation for scaled MMD ratios `(A i ω + B i ω) / s i ω` where `A i →_d Z`,
`B i → 0` in probability, and `s i → c ≠ 0` in probability. -/
theorem tendstoInDistribution_scaled_mmd_ratio {ι Ω' : Type*} {Ω : ι → Type*} {l : Filter ι}
    [l.IsCountablyGenerated] [∀ i, MeasurableSpace (Ω i)] [MeasurableSpace Ω']
    {P : (i : ι) → Measure (Ω i)} [∀ i, IsProbabilityMeasure (P i)]
    {P' : Measure Ω'} [IsProbabilityMeasure P']
    {A B s : (i : ι) → Ω i → ℝ} {Z : Ω' → ℝ} {c : ℝ} (hc : c ≠ 0)
    (hAZ : TendstoInDistribution A l Z P P')
    (hAB_meas : ∀ i, AEMeasurable (fun ω ↦ A i ω + B i ω) (P i))
    (hB_zero : ∀ ε : ℝ, 0 < ε → Tendsto (fun i ↦ (P i).real {ω | ε ≤ |B i ω|}) l (𝓝 0))
    (hs_meas : ∀ i, AEMeasurable (s i) (P i))
    (hs_c : ∀ ε : ℝ, 0 < ε → Tendsto (fun i ↦ (P i).real {ω | ε ≤ |s i ω - c|}) l (𝓝 0)) :
    TendstoInDistribution (fun i ω ↦ (A i ω + B i ω) / s i ω) l (fun ω' ↦ Z ω' / c) P P' := by
  have hAB : TendstoInDistribution (fun i ω ↦ A i ω + B i ω) l Z P P' := by
    refine tendstoInDistribution_of_tendsto_measure_dist_ge hAZ hAB_meas fun ε hε ↦ ?_
    exact (hB_zero ε hε).congr fun i ↦ by congr 1; ext ω; simp
  exact hAB.div_of_tendsto_measure_abs_sub_ge hc hs_meas hs_c

/-- **Hadamard inner-product normal limit**: if `G n →ʷ W` in `ℓ^∞(Cube01 d)` and
`2 * ⟪u₀, Phi (G n ω)⟫_ℝ` is measurable for each `n`, then `2 * ⟪u₀, Phi (G n ω)⟫_ℝ` converges in
distribution to `f ↦ 2 * ⟪u₀, Phi (cubeContinuousToLInf d f)⟫_ℝ` under `W`. -/
theorem hadamard_inner_tendstoInDistribution {d : ℕ} {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {G : (n : ℕ) → Ω n → lp (fun _ : Cube01 d ↦ ℝ) ⊤} {W : ProbabilityMeasure C(Cube01 d, ℝ)}
    (hG : TendstoWeaklyLInf G P W) (Phi : lp (fun _ : Cube01 d ↦ ℝ) ⊤ →L[ℝ] H) (u₀ : H)
    (hmeas : ∀ n, Measurable (fun ω ↦ 2 * ⟪u₀, Phi (G n ω)⟫_ℝ)) :
    TendstoInDistribution (fun n ω ↦ 2 * ⟪u₀, Phi (G n ω)⟫_ℝ) atTop
      (fun f : C(Cube01 d, ℝ) ↦ 2 * ⟪u₀, Phi (cubeContinuousToLInf d f)⟫_ℝ) P
      (W : Measure C(Cube01 d, ℝ)) := by
  have hcont : Continuous (fun D : lp (fun _ : Cube01 d ↦ ℝ) ⊤ ↦ 2 * ⟪u₀, Phi D⟫_ℝ) := by
    exact continuous_const.mul ((continuous_const.inner Phi.continuous))
  exact hG.continuous_comp hcont hmeas

/-- **Hadamard functional delta-method limit for squared Hilbert norms**: when
`G n ω = √(k n) • (F n ω - J₀)` converges weakly to `W` in `ℓ^∞(Cube01 d)` and `k n → ∞`,
`√(k n) * (‖Phi (F n ω - J₁)‖^2 - ‖Phi (J₀ - J₁)‖^2)` converges in distribution to
`2 * ⟪Phi (J₀ - J₁), Phi (cubeContinuousToLInf d f)⟫_ℝ` under `W`. -/
theorem hadamard_norm_sq_tendstoInDistribution {d : ℕ} {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {G F : (n : ℕ) → Ω n → lp (fun _ : Cube01 d ↦ ℝ) ⊤} {J₀ J₁ : lp (fun _ : Cube01 d ↦ ℝ) ⊤}
    {k : ℕ → ℝ} (hk : Tendsto k atTop atTop)
    {W : ProbabilityMeasure C(Cube01 d, ℝ)} (hG : TendstoWeaklyLInf G P W)
    (Phi : lp (fun _ : Cube01 d ↦ ℝ) ⊤ →L[ℝ] H)
    (hGF : ∀ᶠ n in atTop, ∀ ω, G n ω = Real.sqrt (k n) • (F n ω - J₀))
    (hmeas_inn : ∀ n, Measurable (fun ω ↦ 2 * ⟪Phi (J₀ - J₁), Phi (G n ω)⟫_ℝ))
    (hmeas_norm : ∀ n, Measurable (fun ω ↦ ‖Phi (G n ω)‖))
    (hmeas_lhs : ∀ n, Measurable (fun ω ↦
      Real.sqrt (k n) * (‖Phi (F n ω - J₁)‖ ^ 2 - ‖Phi (J₀ - J₁)‖ ^ 2))) :
    TendstoInDistribution
      (fun n ω ↦ Real.sqrt (k n) * (‖Phi (F n ω - J₁)‖ ^ 2 - ‖Phi (J₀ - J₁)‖ ^ 2)) atTop
      (fun f : C(Cube01 d, ℝ) ↦ 2 * ⟪Phi (J₀ - J₁), Phi (cubeContinuousToLInf d f)⟫_ℝ) P
      (W : Measure C(Cube01 d, ℝ)) := by
  let u₀ : H := Phi (J₀ - J₁)
  let Z : C(Cube01 d, ℝ) → ℝ := fun f ↦ 2 * ⟪u₀, Phi (cubeContinuousToLInf d f)⟫_ℝ
  let X : (n : ℕ) → Ω n → ℝ := fun n ω ↦ 2 * ⟪u₀, Phi (G n ω)⟫_ℝ
  let S : (n : ℕ) → Ω n → ℝ := fun n ω ↦ ‖Phi (G n ω)‖ ^ 2
  let S' : C(Cube01 d, ℝ) → ℝ := fun f ↦ ‖Phi (cubeContinuousToLInf d f)‖ ^ 2
  let c : ℕ → ℝ := fun n ↦ (Real.sqrt (k n))⁻¹
  have hX_td : TendstoInDistribution X atTop Z P (W : Measure C(Cube01 d, ℝ)) :=
    hadamard_inner_tendstoInDistribution hG Phi u₀ hmeas_inn
  have hS_td : TendstoInDistribution S atTop S' P (W : Measure C(Cube01 d, ℝ)) :=
    hG.continuous_comp (Phi.continuous.norm.pow 2) (fun n ↦ (hmeas_norm n).pow_const 2)
  have hS'_meas : AEMeasurable S' (W : Measure C(Cube01 d, ℝ)) :=
    ((Phi.continuous.comp (continuous_cubeContinuousToLInf d)).norm.pow 2).measurable.aemeasurable
  have hc_lim : Tendsto c atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp hk)
  have hk_pos : ∀ᶠ n in atTop, 0 < k n := hk.eventually_gt_atTop 0
  have hsum_td : TendstoInDistribution (fun n ω ↦ X n ω + c n * S n ω) atTop Z P
      (W : Measure C(Cube01 d, ℝ)) := by
    refine tendstoInDistribution_const_mul_add_of_tendsto_zero hX_td hS_td hc_lim hS'_meas
      fun n ↦ ?_
    exact ((hmeas_inn n).add (measurable_const.mul ((hmeas_norm n).pow_const 2))).aemeasurable
  have hev_eq : ∀ᶠ n in atTop, ∀ ω,
      X n ω + c n * S n ω =
        Real.sqrt (k n) * (‖Phi (F n ω - J₁)‖ ^ 2 - ‖Phi (J₀ - J₁)‖ ^ 2) := by
    filter_upwards [hk_pos, hGF] with n hkn hGFn ω
    have hs_pos : 0 < Real.sqrt (k n) := Real.sqrt_pos.mpr hkn
    have hF_diff : F n ω - J₀ = c n • G n ω := by
      rw [hGFn ω, smul_smul, inv_mul_cancel₀ hs_pos.ne', one_smul]
    have hPhi_eq : Phi (F n ω - J₁) = u₀ + c n • Phi (G n ω) := by
      have hsplit : F n ω - J₁ = (J₀ - J₁) + (F n ω - J₀) := by abel
      rw [hsplit, map_add, hF_diff, map_smul]
    have hnorm_sq : ‖Phi (F n ω - J₁)‖ ^ 2 =
        ‖u₀‖ ^ 2 + 2 * c n * ⟪u₀, Phi (G n ω)⟫_ℝ + c n ^ 2 * ‖Phi (G n ω)‖ ^ 2 := by
      rw [hPhi_eq, norm_add_sq_real, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hs_pos.le),
        mul_pow, inner_smul_right]
      ring
    have hmul_c : Real.sqrt (k n) * c n = 1 := mul_inv_cancel₀ hs_pos.ne'
    have hmul_c2 : Real.sqrt (k n) * c n ^ 2 = c n := by
      rw [sq, ← mul_assoc, hmul_c, one_mul]
    rw [hnorm_sq]
    calc X n ω + c n * S n ω
        = 2 * ⟪u₀, Phi (G n ω)⟫_ℝ + c n * ‖Phi (G n ω)‖ ^ 2 := rfl
      _ = Real.sqrt (k n) * (2 * c n * ⟪u₀, Phi (G n ω)⟫_ℝ + c n ^ 2 * ‖Phi (G n ω)‖ ^ 2) := by
          rw [mul_add, ← mul_assoc, mul_left_comm (Real.sqrt (k n)) 2, hmul_c,
            ← mul_assoc, hmul_c2]
          ring
      _ = Real.sqrt (k n) * (‖u₀‖ ^ 2 + 2 * c n * ⟪u₀, Phi (G n ω)⟫_ℝ +
            c n ^ 2 * ‖Phi (G n ω)‖ ^ 2 - ‖u₀‖ ^ 2) := by ring
  refine (tendstoInDistribution_iff_forall_integral_rclike_tendsto ℝ
    (fun n ↦ (hmeas_lhs n).aemeasurable)
    (((continuous_const.mul (continuous_const.inner
      (Phi.continuous.comp (continuous_cubeContinuousToLInf d)))).measurable).aemeasurable)).mpr
      fun g ↦ ?_
  have hlim := ((tendstoInDistribution_iff_forall_integral_rclike_tendsto ℝ
    (fun n ↦ ((hmeas_inn n).add (measurable_const.mul ((hmeas_norm n).pow_const 2))).aemeasurable)
    (((continuous_const.mul (continuous_const.inner
      (Phi.continuous.comp (continuous_cubeContinuousToLInf d)))).measurable).aemeasurable)).mp
      hsum_td) g
  refine hlim.congr' ?_
  filter_upwards [hev_eq] with n hn
  refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
  dsimp only [Pi.add_apply, Pi.mul_apply]
  congr 1
  exact hn ω

/-- **Gaussian law characterization for `hadamard_norm_sq_tendstoInDistribution`**: when `W` is
`pinnedBridgeLaw μ hcont` (or its continuous linear pushforward under `T`), the limit random
variable `2 * ⟪u₀, Phi (cubeContinuousToLInf d f)⟫_ℝ` is `gaussianReal 0 δ₀^2`. -/
theorem hadamard_norm_sq_tendstoInDistribution_gaussianReal {d : ℕ} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] {Ω : ℕ → Type*}
    [∀ n, MeasurableSpace (Ω n)] {P : (n : ℕ) → Measure (Ω n)}
    [∀ n, IsProbabilityMeasure (P n)] {G F : (n : ℕ) → Ω n → lp (fun _ : Cube01 d ↦ ℝ) ⊤}
    {J₀ J₁ : lp (fun _ : Cube01 d ↦ ℝ) ⊤} {k : ℕ → ℝ} (hk : Tendsto k atTop atTop)
    (μ : Measure (Cube01 d)) [IsProbabilityMeasure μ] (hcont : Continuous (cubeCdf μ))
    (T : C(Cube01 d, ℝ) →L[ℝ] C(Cube01 d, ℝ))
    {W : ProbabilityMeasure C(Cube01 d, ℝ)}
    (hW : (W : Measure C(Cube01 d, ℝ)) =
      (pinnedBridgeLaw μ hcont : Measure C(Cube01 d, ℝ)).map T)
    (hG : TendstoWeaklyLInf G P W) (Phi : lp (fun _ : Cube01 d ↦ ℝ) ⊤ →L[ℝ] H)
    (hGF : ∀ᶠ n in atTop, ∀ ω, G n ω = Real.sqrt (k n) • (F n ω - J₀))
    (hmeas_inn : ∀ n, Measurable (fun ω ↦ 2 * ⟪Phi (J₀ - J₁), Phi (G n ω)⟫_ℝ))
    (hmeas_norm : ∀ n, Measurable (fun ω ↦ ‖Phi (G n ω)‖))
    (hmeas_lhs : ∀ n, Measurable (fun ω ↦
      Real.sqrt (k n) * (‖Phi (F n ω - J₁)‖ ^ 2 - ‖Phi (J₀ - J₁)‖ ^ 2))) :
    TendstoInDistribution
      (fun n ω ↦ Real.sqrt (k n) * (‖Phi (F n ω - J₁)‖ ^ 2 - ‖Phi (J₀ - J₁)‖ ^ 2)) atTop id P
      (gaussianReal 0
        (∫ f : C(Cube01 d, ℝ),
          (2 * ⟪Phi (J₀ - J₁), Phi (cubeContinuousToLInf d f)⟫_ℝ) ^ 2
          ∂(W : Measure C(Cube01 d, ℝ))).toNNReal) := by
  let Z : C(Cube01 d, ℝ) →L[ℝ] ℝ :=
    (2 : ℝ) • ((innerSL ℝ (Phi (J₀ - J₁))).comp
      (Phi.comp (cubeContinuousToLInf d).toContinuousLinearMap))
  have hZ_apply (f : C(Cube01 d, ℝ)) :
      Z f = 2 * ⟪Phi (J₀ - J₁), Phi (cubeContinuousToLInf d f)⟫_ℝ := by
    dsimp only [Z]
    rw [smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
      innerSL_apply_apply, LinearIsometry.coe_toContinuousLinearMap, smul_eq_mul]
  have hZ_eq : (Z : C(Cube01 d, ℝ) → ℝ) =
      fun f ↦ 2 * ⟪Phi (J₀ - J₁), Phi (cubeContinuousToLInf d f)⟫_ℝ :=
    funext hZ_apply
  have htd := hadamard_norm_sq_tendstoInDistribution hk hG Phi hGF hmeas_inn hmeas_norm hmeas_lhs
  have hlaw := hasGaussianLaw_continuousLinear_map_pinnedBridgeLaw μ hcont T Z
  rw [← hW] at hlaw
  rw [← hZ_eq] at htd
  simp_rw [← hZ_apply]
  refine (tendstoInDistribution_iff_forall_integral_rclike_tendsto ℝ
    (fun n ↦ (hmeas_lhs n).aemeasurable) aemeasurable_id).mpr fun g ↦ ?_
  have hlim := ((tendstoInDistribution_iff_forall_integral_rclike_tendsto ℝ
    (fun n ↦ (hmeas_lhs n).aemeasurable) Z.continuous.measurable.aemeasurable).mp htd) g
  refine hlim.trans_eq (congrArg 𝓝 ?_)
  rw [← hlaw.2.2]
  exact (integral_map Z.continuous.measurable.aemeasurable
    g.continuous.aestronglyMeasurable).symm

/-- **Hadamard square-root delta-method corollary**: when `Phi (J₀ - J₁) ≠ 0`,
`√(k n) * (‖Phi (F n ω - J₁)‖ - ‖Phi (J₀ - J₁)‖)` converges in distribution to
`⟪Phi (J₀ - J₁), Phi (cubeContinuousToLInf d f)⟫_ℝ / ‖Phi (J₀ - J₁)‖` under `W`. -/
theorem hadamard_norm_tendstoInDistribution {d : ℕ} {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {G F : (n : ℕ) → Ω n → lp (fun _ : Cube01 d ↦ ℝ) ⊤} {J₀ J₁ : lp (fun _ : Cube01 d ↦ ℝ) ⊤}
    {k : ℕ → ℝ} (hk : Tendsto k atTop atTop)
    {W : ProbabilityMeasure C(Cube01 d, ℝ)} (hG : TendstoWeaklyLInf G P W)
    (Phi : lp (fun _ : Cube01 d ↦ ℝ) ⊤ →L[ℝ] H) (hne : Phi (J₀ - J₁) ≠ 0)
    (hGF : ∀ᶠ n in atTop, ∀ ω, G n ω = Real.sqrt (k n) • (F n ω - J₀))
    (hmeas_inn : ∀ n, Measurable (fun ω ↦ 2 * ⟪Phi (J₀ - J₁), Phi (G n ω)⟫_ℝ))
    (hmeas_normG : ∀ n, Measurable (fun ω ↦ ‖Phi (G n ω)‖))
    (hmeas_normF : ∀ n, Measurable (fun ω ↦ ‖Phi (F n ω - J₁)‖))
    (hmeas_lhs : ∀ n, Measurable (fun ω ↦
      Real.sqrt (k n) * (‖Phi (F n ω - J₁)‖ ^ 2 - ‖Phi (J₀ - J₁)‖ ^ 2))) :
    TendstoInDistribution
      (fun n ω ↦ Real.sqrt (k n) * (‖Phi (F n ω - J₁)‖ - ‖Phi (J₀ - J₁)‖)) atTop
      (fun f : C(Cube01 d, ℝ) ↦
        ⟪Phi (J₀ - J₁), Phi (cubeContinuousToLInf d f)⟫_ℝ / ‖Phi (J₀ - J₁)‖) P
      (W : Measure C(Cube01 d, ℝ)) := by
  let u₀ : H := Phi (J₀ - J₁)
  have hu₀_pos : 0 < ‖u₀‖ := norm_pos_iff.mpr hne
  have hc_ne : 2 * ‖u₀‖ ≠ 0 := by positivity
  have hsq_td := hadamard_norm_sq_tendstoInDistribution hk hG Phi hGF hmeas_inn hmeas_normG
    hmeas_lhs
  let S : (n : ℕ) → Ω n → ℝ := fun n ω ↦ ‖Phi (G n ω)‖
  let S' : C(Cube01 d, ℝ) → ℝ := fun f ↦ ‖Phi (cubeContinuousToLInf d f)‖
  have hS_td : TendstoInDistribution S atTop S' P (W : Measure C(Cube01 d, ℝ)) :=
    hG.continuous_comp Phi.continuous.norm hmeas_normG
  have hS'_meas : AEMeasurable S' (W : Measure C(Cube01 d, ℝ)) :=
    (Phi.continuous.comp (continuous_cubeContinuousToLInf d)).norm.measurable.aemeasurable
  have hc_lim : Tendsto (fun n ↦ (Real.sqrt (k n))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp hk)
  let s : (n : ℕ) → Ω n → ℝ := fun n ω ↦ ‖Phi (F n ω - J₁)‖ + ‖u₀‖
  have hs_meas (n : ℕ) : AEMeasurable (s n) (P n) :=
    ((hmeas_normF n).add measurable_const).aemeasurable
  have hs_lim (ε : ℝ) (hε : 0 < ε) :
      Tendsto (fun n ↦ (P n).real {ω | ε ≤ |s n ω - 2 * ‖u₀‖|}) atTop (𝓝 0) := by
    have ht := tendsto_measureReal_abs_mul_ge_of_tendstoInDistribution hS_td hc_lim hS'_meas hε
    have hk_pos : ∀ᶠ n in atTop, 0 < k n := hk.eventually_gt_atTop 0
    have hle : ∀ᶠ n in atTop,
        (P n).real {ω | ε ≤ |s n ω - 2 * ‖u₀‖|} ≤
          (P n).real {ω | ε ≤ |(Real.sqrt (k n))⁻¹ * S n ω|} := by
      filter_upwards [hk_pos, hGF] with n hkn hGFn
      refine measureReal_mono fun ω hω ↦ ?_
      have hs_pos : 0 < Real.sqrt (k n) := Real.sqrt_pos.mpr hkn
      have hdiff_eq : Phi (F n ω - J₁) - u₀ = (Real.sqrt (k n))⁻¹ • Phi (G n ω) := by
        have hF_diff : F n ω - J₀ = (Real.sqrt (k n))⁻¹ • G n ω := by
          rw [hGFn ω, smul_smul, inv_mul_cancel₀ hs_pos.ne', one_smul]
        have hsplit : F n ω - J₁ - (J₀ - J₁) = F n ω - J₀ := by abel
        rw [← map_sub, hsplit, hF_diff, map_smul]
      have hrev : |s n ω - 2 * ‖u₀‖| ≤ |(Real.sqrt (k n))⁻¹ * S n ω| := by
        have hs_eq : s n ω - 2 * ‖u₀‖ = ‖Phi (F n ω - J₁)‖ - ‖u₀‖ := by
          change ‖Phi (F n ω - J₁)‖ + ‖u₀‖ - 2 * ‖u₀‖ = _; ring
        rw [hs_eq]
        calc |‖Phi (F n ω - J₁)‖ - ‖u₀‖|
            ≤ ‖Phi (F n ω - J₁) - u₀‖ := abs_norm_sub_norm_le _ _
          _ = |(Real.sqrt (k n))⁻¹ * S n ω| := by
              dsimp only [S]
              rw [hdiff_eq, norm_smul, Real.norm_eq_abs,
                abs_of_nonneg (inv_nonneg.mpr hs_pos.le),
                abs_of_nonneg (mul_nonneg (inv_nonneg.mpr hs_pos.le) (norm_nonneg _))]
      exact hω.trans hrev
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
      (Eventually.of_forall fun _ ↦ measureReal_nonneg) hle
  have hdiv := hsq_td.div_of_tendsto_measure_abs_sub_ge hc_ne hs_meas hs_lim
  have heq_lhs : (fun n ω ↦ Real.sqrt (k n) * (‖Phi (F n ω - J₁)‖ ^ 2 - ‖u₀‖ ^ 2) / s n ω) =
      fun n ω ↦ Real.sqrt (k n) * (‖Phi (F n ω - J₁)‖ - ‖u₀‖) := by
    ext n ω
    have hpos : 0 < s n ω := by positivity
    have hsq : ‖Phi (F n ω - J₁)‖ ^ 2 - ‖u₀‖ ^ 2 =
        (‖Phi (F n ω - J₁)‖ - ‖u₀‖) * s n ω := by
      dsimp only [s]; ring
    rw [hsq, mul_div_assoc, mul_div_cancel_right₀ _ hpos.ne']
  have heq_rhs : (fun f : C(Cube01 d, ℝ) ↦
      (2 * ⟪u₀, Phi (cubeContinuousToLInf d f)⟫_ℝ) / (2 * ‖u₀‖)) =
      fun f ↦ ⟪u₀, Phi (cubeContinuousToLInf d f)⟫_ℝ / ‖u₀‖ := by
    ext f
    field_simp
  rw [← heq_lhs, ← heq_rhs]
  exact hdiv

/-- Divergence consistency under fixed alternatives (`Phi (J₀ - J₁) ≠ 0`): for every `M : ℝ`,
`(P n).real {ω | M ≤ k n * ‖Phi (F n ω - J₁)‖^2} → 1` as `n → ∞`. -/
theorem tendsto_measureReal_norm_sq_ge_of_pos {d : ℕ} {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {G F : (n : ℕ) → Ω n → lp (fun _ : Cube01 d ↦ ℝ) ⊤} {J₀ J₁ : lp (fun _ : Cube01 d ↦ ℝ) ⊤}
    {k : ℕ → ℝ} (hk : Tendsto k atTop atTop)
    {W : ProbabilityMeasure C(Cube01 d, ℝ)} (hG : TendstoWeaklyLInf G P W)
    (Phi : lp (fun _ : Cube01 d ↦ ℝ) ⊤ →L[ℝ] H) (hne : Phi (J₀ - J₁) ≠ 0)
    (hGF : ∀ᶠ n in atTop, ∀ ω, G n ω = Real.sqrt (k n) • (F n ω - J₀))
    (hmeas_normG : ∀ n, Measurable (fun ω ↦ ‖Phi (G n ω)‖))
    (hmeas_normF : ∀ n, Measurable (fun ω ↦ ‖Phi (F n ω - J₁)‖)) (M : ℝ) :
    Tendsto (fun n ↦ (P n).real {ω | M ≤ k n * ‖Phi (F n ω - J₁)‖ ^ 2}) atTop (𝓝 1) := by
  let u₀ : H := Phi (J₀ - J₁)
  have hu₀_pos : 0 < ‖u₀‖ := norm_pos_iff.mpr hne
  let S : (n : ℕ) → Ω n → ℝ := fun n ω ↦ ‖Phi (G n ω)‖
  let S' : C(Cube01 d, ℝ) → ℝ := fun f ↦ ‖Phi (cubeContinuousToLInf d f)‖
  have hS_td : TendstoInDistribution S atTop S' P (W : Measure C(Cube01 d, ℝ)) :=
    hG.continuous_comp Phi.continuous.norm hmeas_normG
  have hS'_meas : AEMeasurable S' (W : Measure C(Cube01 d, ℝ)) :=
    (Phi.continuous.comp (continuous_cubeContinuousToLInf d)).norm.measurable.aemeasurable
  have hc_lim : Tendsto (fun n ↦ (Real.sqrt (k n))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp hk)
  have h_small := tendsto_measureReal_abs_mul_ge_of_tendstoInDistribution hS_td hc_lim hS'_meas
    (half_pos hu₀_pos)
  have hk_pos : ∀ᶠ n in atTop, 0 < k n := hk.eventually_gt_atTop 0
  have hk_large : ∀ᶠ n in atTop, M ≤ k n * (‖u₀‖ / 2) ^ 2 := by
    have hlim : Tendsto (fun n ↦ k n * (‖u₀‖ / 2) ^ 2) atTop atTop :=
      hk.atTop_mul_const (by positivity : 0 < (‖u₀‖ / 2) ^ 2)
    exact hlim.eventually_ge_atTop M
  have h_comp_le : ∀ᶠ n in atTop,
      (P n).real {ω | M ≤ k n * ‖Phi (F n ω - J₁)‖ ^ 2}ᶜ ≤
        (P n).real {ω | ‖u₀‖ / 2 ≤ |(Real.sqrt (k n))⁻¹ * S n ω|} := by
    filter_upwards [hk_pos, hk_large, hGF] with n hkn hMk hGFn
    refine measureReal_mono fun ω hω ↦ ?_
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_le] at hω ⊢
    have hs_pos : 0 < Real.sqrt (k n) := Real.sqrt_pos.mpr hkn
    have hnorm_lt : ‖Phi (F n ω - J₁)‖ < ‖u₀‖ / 2 := by
      by_contra hge
      push Not at hge
      have hsq : (‖u₀‖ / 2) ^ 2 ≤ ‖Phi (F n ω - J₁)‖ ^ 2 :=
        pow_le_pow_left₀ (by positivity) hge 2
      have hbad := hMk.trans (mul_le_mul_of_nonneg_left hsq hkn.le)
      linarith
    have hdiff_eq : Phi (F n ω - J₁) - u₀ = (Real.sqrt (k n))⁻¹ • Phi (G n ω) := by
      have hF_diff : F n ω - J₀ = (Real.sqrt (k n))⁻¹ • G n ω := by
        rw [hGFn ω, smul_smul, inv_mul_cancel₀ hs_pos.ne', one_smul]
      have hsplit : F n ω - J₁ - (J₀ - J₁) = F n ω - J₀ := by abel
      rw [← map_sub, hsplit, hF_diff, map_smul]
    have htri : ‖u₀‖ - ‖Phi (F n ω - J₁)‖ ≤ |(Real.sqrt (k n))⁻¹ * S n ω| := by
      calc ‖u₀‖ - ‖Phi (F n ω - J₁)‖
          ≤ |‖u₀‖ - ‖Phi (F n ω - J₁)‖| := le_abs_self _
        _ = |‖Phi (F n ω - J₁)‖ - ‖u₀‖| := abs_sub_comm _ _
        _ ≤ ‖Phi (F n ω - J₁) - u₀‖ := abs_norm_sub_norm_le _ _
        _ = |(Real.sqrt (k n))⁻¹ * S n ω| := by
            dsimp only [S]
            rw [hdiff_eq, norm_smul, Real.norm_eq_abs,
              abs_of_nonneg (inv_nonneg.mpr hs_pos.le),
              abs_of_nonneg (mul_nonneg (inv_nonneg.mpr hs_pos.le) (norm_nonneg _))]
    linarith
  have hcomp_zero : Tendsto (fun n ↦ (P n).real {ω | M ≤ k n * ‖Phi (F n ω - J₁)‖ ^ 2}ᶜ)
      atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h_small
      (Eventually.of_forall fun _ ↦ measureReal_nonneg) h_comp_le
  have hmeas_ev (n : ℕ) : MeasurableSet {ω | M ≤ k n * ‖Phi (F n ω - J₁)‖ ^ 2} :=
    measurableSet_le measurable_const (measurable_const.mul ((hmeas_normF n).pow_const 2))
  have heq_prob (n : ℕ) :
      (P n).real {ω | M ≤ k n * ‖Phi (F n ω - J₁)‖ ^ 2} =
        1 - (P n).real {ω | M ≤ k n * ‖Phi (F n ω - J₁)‖ ^ 2}ᶜ := by
    rw [measureReal_compl (hmeas_ev n), probReal_univ]
    ring
  simp_rw [heq_prob]
  simpa only [sub_zero] using tendsto_const_nhds.sub hcomp_zero

/-- Specialization of `hadamard_norm_sq_tendstoInDistribution` to `Phi := ibpGaussianL2Op σ hσ` and
`J₀ = cubeCdf ν₀`, `J₁ = cubeCdf ν₁`, identifying the centered limit norm squared with
`gaussianMmdSq (√2 * σ)`. -/
theorem hadamard_ibpGaussianL2Op_cubeCdf_tendstoInDistribution {d : ℕ} {σ : ℝ} (hσ : 0 < σ)
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {P : (n : ℕ) → Measure (Ω n)}
    [∀ n, IsProbabilityMeasure (P n)] {G F : (n : ℕ) → Ω n → lp (fun _ : Cube01 d ↦ ℝ) ⊤}
    (ν₀ ν₁ : Measure (Cube01 d)) [IsProbabilityMeasure ν₀] [IsProbabilityMeasure ν₁]
    {k : ℕ → ℝ} (hk : Tendsto k atTop atTop) {W : ProbabilityMeasure C(Cube01 d, ℝ)}
    (hG : TendstoWeaklyLInf G P W)
    (hGF : ∀ᶠ n in atTop, ∀ ω, G n ω =
      Real.sqrt (k n) • (F n ω - cubeBoundedFunToLInf (B := 1) (cubeCdf ν₀) (fun u ↦ by
        rw [abs_of_nonneg (cubeCdf_nonneg ν₀ u)]; exact cubeCdf_le_one ν₀ u)))
    (hmeas_inn : ∀ n, Measurable (fun ω ↦
      2 * ⟪ibpGaussianL2Op σ hσ (cubeBoundedFunToLInf (fun u ↦ cubeCdf ν₀ u - cubeCdf ν₁ u)
          (abs_cubeCdf_sub_le_one ν₀ ν₁)),
        ibpGaussianL2Op σ hσ (G n ω)⟫_ℝ))
    (hmeas_norm : ∀ n, Measurable (fun ω ↦ ‖ibpGaussianL2Op σ hσ (G n ω)‖))
    (hmeas_lhs : ∀ n, Measurable (fun ω ↦
      Real.sqrt (k n) * (‖ibpGaussianL2Op σ hσ (F n ω -
        cubeBoundedFunToLInf (B := 1) (cubeCdf ν₁) (fun u ↦ by
          rw [abs_of_nonneg (cubeCdf_nonneg ν₁ u)]; exact cubeCdf_le_one ν₁ u))‖ ^ 2 -
        gaussianMmdSq (√2 * σ) (ν₀.map (toEuclideanCube d)) (ν₁.map (toEuclideanCube d))))) :
    TendstoInDistribution
      (fun n ω ↦ Real.sqrt (k n) * (‖ibpGaussianL2Op σ hσ (F n ω -
        cubeBoundedFunToLInf (B := 1) (cubeCdf ν₁) (fun u ↦ by
          rw [abs_of_nonneg (cubeCdf_nonneg ν₁ u)]; exact cubeCdf_le_one ν₁ u))‖ ^ 2 -
        gaussianMmdSq (√2 * σ) (ν₀.map (toEuclideanCube d)) (ν₁.map (toEuclideanCube d)))) atTop
      (fun f : C(Cube01 d, ℝ) ↦
        2 * ⟪ibpGaussianL2Op σ hσ (cubeBoundedFunToLInf (fun u ↦ cubeCdf ν₀ u - cubeCdf ν₁ u)
            (abs_cubeCdf_sub_le_one ν₀ ν₁)),
          ibpGaussianL2OpCont σ hσ f⟫_ℝ) P
      (W : Measure C(Cube01 d, ℝ)) := by
  let J₀ := cubeBoundedFunToLInf (B := 1) (cubeCdf ν₀) (fun u ↦ by
    rw [abs_of_nonneg (cubeCdf_nonneg ν₀ u)]; exact cubeCdf_le_one ν₀ u)
  let J₁ := cubeBoundedFunToLInf (B := 1) (cubeCdf ν₁) (fun u ↦ by
    rw [abs_of_nonneg (cubeCdf_nonneg ν₁ u)]; exact cubeCdf_le_one ν₁ u)
  have hsub_eq : J₀ - J₁ =
      cubeBoundedFunToLInf (fun u ↦ cubeCdf ν₀ u - cubeCdf ν₁ u)
        (abs_cubeCdf_sub_le_one ν₀ ν₁) := by
    ext u
    simp [J₀, J₁, cubeBoundedFunToLInf_apply]
  have hmmd_eq : ‖ibpGaussianL2Op σ hσ (J₀ - J₁)‖ ^ 2 =
      gaussianMmdSq (√2 * σ) (ν₀.map (toEuclideanCube d)) (ν₁.map (toEuclideanCube d)) := by
    rw [hsub_eq]
    exact norm_sq_ibpGaussianL2Op_cubeCdf_sub hσ ν₀ ν₁
  have hres := hadamard_norm_sq_tendstoInDistribution hk hG (ibpGaussianL2Op σ hσ) (J₀ := J₀)
    (J₁ := J₁) hGF
    (fun n ↦ by simpa only [hsub_eq] using hmeas_inn n)
    hmeas_norm
    (fun n ↦ by simpa only [hmmd_eq] using hmeas_lhs n)
  rw [hmmd_eq, hsub_eq] at hres
  dsimp only [J₁] at hres
  simpa only [ibpGaussianL2OpCont_def] using hres

end SlutskyAndHadamard

end ProbabilityTheory
