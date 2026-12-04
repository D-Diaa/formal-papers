module

public import PaperLib.Probability.StochasticPartialDifferentialEquation.MildSolution
public import PaperLib.Probability.StochasticPartialDifferentialEquation.ReactionDiffusion
public import Mathlib.InformationTheory.KullbackLeibler.Basic

import PaperLib.Probability.VariationalSPDE.CylindricalWiener
import PaperLib.Probability.VariationalSPDE.CylindricalBdg
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.InformationTheory.KullbackLeibler.DataProcessing
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import Mathlib.Topology.MetricSpace.Polish

/-!
# Hilbert-Space $L^2$ Embedding Bridge for 1D Dirichlet Reaction–Diffusion SPDEs

Constructs the canonical Dirichlet sine Hilbert basis and spectral embedding of
`RDStateSpace r = WithLp 2 (Fin r → C(unitInterval, ℝ))` into
`RDL2Space r = Lp (EuclideanSpace ℝ (Fin r)) 2 (volume.restrict (Icc 0 1))`, lifts globally
Lipschitz reaction–diffusion coefficients and feedback mild solutions into the Hilbert-space
spectral SPDE framework, and reduces Duhamel-remainder path-law uniqueness and the cylindrical
Girsanov relative-entropy bound in `RDStateSpace r` to the corresponding Hilbert-space theorems
in `RDL2Space r`, solely under standard Lean axioms.
-/

public section

noncomputable section

universe u v

open Filter Topology MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal InnerProductSpace NNReal lp

namespace PaperLib.ProbabilityTheory

/-! ### 1. Dirichlet Sine Completeness, Hilbert Basis, and Spectral Embedding -/

section DirichletBasis

/-- Completeness of 1D Dirichlet sine modes in $L^2(0, 1)$: if `u ∈ L^2((0, 1), ℝ)` is orthogonal
to `dirichletSineMode k` for all `k : ℕ`, then `u = 0` almost everywhere on `(0, 1)`. -/
theorem dirichletSine_ae_eq_zero_of_ortho {u : ℝ → ℝ}
    (hu : MemLp u 2 (volume.restrict (Ioo (0 : ℝ) 1)))
    (hortho : ∀ k : ℕ, (∫ ξ in Ioo (0 : ℝ) 1,
      u ξ * dirichletSineMode k (Set.projIcc (0 : ℝ) 1 zero_le_one ξ)) = 0) :
    u =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] 0 := by
  let f : ℝ → ℂ := fun x ↦
    if 0 < x then (u x : ℂ) else if x < 0 then (-u (-x) : ℂ) else 0
  have hu_c : MemLp (fun x : ℝ ↦ (u x : ℂ)) 2 (volume.restrict (Ioo (0 : ℝ) 1)) :=
    hu.of_le (Complex.continuous_ofReal.comp_aestronglyMeasurable hu.aestronglyMeasurable)
      (ae_of_all _ fun x ↦ by simp)
  have hf_pos : MemLp f 2 (volume.restrict (Ioc (0 : ℝ) 1)) := by
    have h1 : MemLp (fun x : ℝ ↦ (u x : ℂ)) 2 (volume.restrict (Ioc (0 : ℝ) 1)) := by
      rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
      exact hu_c
    refine h1.ae_eq ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    simp [f, hx.1]
  have hf_neg : MemLp f 2 (volume.restrict (Ioc (-1 : ℝ) 0)) := by
    have hpre : (Neg.neg : ℝ → ℝ) ⁻¹' Ioo (0 : ℝ) 1 = Ioo (-1 : ℝ) 0 := by
      ext x; simp only [mem_preimage, mem_Ioo]
      constructor <;> intro ⟨h1, h2⟩ <;> constructor <;> linarith
    have hmp : MeasurePreserving (Neg.neg : ℝ → ℝ)
        (volume.restrict (Ioo (-1 : ℝ) 0)) (volume.restrict (Ioo (0 : ℝ) 1)) := by
      rw [← hpre]
      exact (Measure.measurePreserving_neg volume).restrict_preimage measurableSet_Ioo
    have h1 : MemLp (fun x : ℝ ↦ (-u (-x) : ℂ)) 2 (volume.restrict (Ioc (-1 : ℝ) 0)) := by
      rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
      exact (hu_c.neg).comp_measurePreserving hmp
    refine h1.ae_eq ?_
    rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    simp [f, not_lt.mpr hx.2.le, hx.2]
  have hf_memLp : MemLp f 2 (volume.restrict (Ioc (-1 : ℝ) 1)) := by
    have hunion : Ioc (-1 : ℝ) 1 = Ioc (-1 : ℝ) 0 ∪ Ioc (0 : ℝ) 1 :=
      (Ioc_union_Ioc_eq_Ioc (by norm_num) (by norm_num)).symm
    have hmeas : AEStronglyMeasurable f (volume.restrict (Ioc (-1 : ℝ) 1)) := by
      rw [hunion]
      exact (hf_neg.aestronglyMeasurable.add_measure hf_pos.aestronglyMeasurable).mono_measure
        (Measure.restrict_union_le _ _)
    rw [memLp_two_iff_integrable_sq_norm hmeas, hunion]
    exact IntegrableOn.union (hf_neg.integrable_norm_pow two_ne_zero)
      (hf_pos.integrable_norm_pow two_ne_zero)
  have hab : (-1 : ℝ) < 1 := by norm_num
  have hT : (1 : ℝ) - (-1) = 2 := by norm_num
  have hu_int : IntegrableOn (fun x : ℝ ↦ (u x : ℂ)) (Ioc (0 : ℝ) 1) volume := by
    have h1 : MemLp (fun x : ℝ ↦ (u x : ℂ)) 2 (volume.restrict (Ioc (0 : ℝ) 1)) := by
      rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
      exact hu_c
    exact h1.integrable one_le_two
  have hf_coeff : ∀ n : ℤ, fourierCoeffOn hab f n = 0 := fun n ↦ by
    rw [fourierCoeffOn_eq_integral]
    suffices hint : ∫ x in (-1 : ℝ)..1,
        fourier (-n) (x : AddCircle ((1 : ℝ) - (-1))) • f x = 0 by
      rw [hint, smul_zero]
    have hcont_four : Continuous
        (fun x : ℝ ↦ (fourier (-n) (x : AddCircle ((1 : ℝ) - (-1))) : ℂ)) :=
      (fourier (-n)).continuous.comp (AddCircle.continuous_mk' _)
    have hcont_four_neg : Continuous
        (fun x : ℝ ↦ (fourier (-n) ((-x : ℝ) : AddCircle ((1 : ℝ) - (-1))) : ℂ)) :=
      hcont_four.comp continuous_neg
    have hnorm_four : ∀ y : AddCircle ((1 : ℝ) - (-1)), ‖(fourier (-n) y : ℂ)‖ = 1 :=
      fun _ ↦ Circle.norm_coe _
    have hint_neg : IntervalIntegrable
        (fun x : ℝ ↦ fourier (-n) (x : AddCircle ((1 : ℝ) - (-1))) • f x) volume (-1) 0 := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)]
      have hfm : IntegrableOn f (Ioc (-1 : ℝ) 0) volume := hf_neg.integrable one_le_two
      refine hfm.norm.mono' (hcont_four.aestronglyMeasurable.mul hf_neg.aestronglyMeasurable) ?_
      exact ae_of_all _ fun x ↦ by
        rw [smul_eq_mul, norm_mul, hnorm_four, one_mul]
    have hint_pos : IntervalIntegrable
        (fun x : ℝ ↦ fourier (-n) (x : AddCircle ((1 : ℝ) - (-1))) • f x) volume 0 1 := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)]
      have hfm : IntegrableOn f (Ioc (0 : ℝ) 1) volume := hf_pos.integrable one_le_two
      refine hfm.norm.mono' (hcont_four.aestronglyMeasurable.mul hf_pos.aestronglyMeasurable) ?_
      exact ae_of_all _ fun x ↦ by
        rw [smul_eq_mul, norm_mul, hnorm_four, one_mul]
    rw [← intervalIntegral.integral_add_adjacent_intervals hint_neg hint_pos]
    have hneg_eq : ∫ x in (-1 : ℝ)..0,
        fourier (-n) (x : AddCircle ((1 : ℝ) - (-1))) • f x =
      ∫ x in (0 : ℝ)..1,
        -(fourier (-n) ((-x : ℝ) : AddCircle ((1 : ℝ) - (-1))) • (u x : ℂ)) := by
      have hcomp := intervalIntegral.integral_comp_neg
        (f := fun x : ℝ ↦ fourier (-n) (x : AddCircle ((1 : ℝ) - (-1))) • f x)
        (a := (0 : ℝ)) (b := 1)
      simp only [neg_zero] at hcomp
      rw [← hcomp]
      refine intervalIntegral.integral_congr_Ioo_of_le zero_le_one fun x hx ↦ ?_
      have hnegx : -x < 0 := by linarith [hx.1]
      simp [f, not_lt.mpr hnegx.le, hnegx, smul_eq_mul]
    have hpos_eq : ∫ x in (0 : ℝ)..1,
        fourier (-n) (x : AddCircle ((1 : ℝ) - (-1))) • f x =
      ∫ x in (0 : ℝ)..1,
        fourier (-n) (x : AddCircle ((1 : ℝ) - (-1))) • (u x : ℂ) := by
      refine intervalIntegral.integral_congr_Ioo_of_le zero_le_one fun x hx ↦ ?_
      simp [f, hx.1]
    have hint_neg' : IntervalIntegrable
        (fun x : ℝ ↦ -(fourier (-n) ((-x : ℝ) : AddCircle ((1 : ℝ) - (-1))) • (u x : ℂ)))
        volume 0 1 := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
      refine hu_int.norm.mono'
        ((hcont_four_neg.aestronglyMeasurable.mul hu_int.aestronglyMeasurable).neg) ?_
      exact ae_of_all _ fun x ↦ by
        rw [norm_neg, smul_eq_mul, norm_mul, hnorm_four, one_mul]
    have hint_pos' : IntervalIntegrable
        (fun x : ℝ ↦ fourier (-n) (x : AddCircle ((1 : ℝ) - (-1))) • (u x : ℂ)) volume 0 1 := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
      refine hu_int.norm.mono'
        (hcont_four.aestronglyMeasurable.mul hu_int.aestronglyMeasurable) ?_
      exact ae_of_all _ fun x ↦ by
        rw [smul_eq_mul, norm_mul, hnorm_four, one_mul]
    rw [hneg_eq, hpos_eq, ← intervalIntegral.integral_add hint_neg' hint_pos']
    have htrig : ∀ x : ℝ,
        -(fourier (-n) ((-x : ℝ) : AddCircle ((1 : ℝ) - (-1))) • (u x : ℂ)) +
          fourier (-n) (x : AddCircle ((1 : ℝ) - (-1))) • (u x : ℂ) =
        (-2 * Complex.I) * ((u x * Real.sin ((n : ℝ) * Real.pi * x) : ℝ) : ℂ) := fun x ↦ by
      simp only [smul_eq_mul, fourier_coe_apply, hT, Int.cast_neg, Complex.ofReal_neg,
        Complex.ofReal_ofNat]
      have h1 : 2 * ↑Real.pi * Complex.I * -(n : ℂ) * -(x : ℂ) / (2 : ℂ) =
          (((n : ℝ) * Real.pi * x : ℝ) : ℂ) * Complex.I := by push_cast; ring
      have h2 : 2 * ↑Real.pi * Complex.I * -(n : ℂ) * (x : ℂ) / (2 : ℂ) =
          -((((n : ℝ) * Real.pi * x : ℝ) : ℂ) * Complex.I) := by push_cast; ring
      rw [h1, h2, Complex.ofReal_mul (u x) _, Complex.ofReal_sin, Complex.sin]
      ring_nf
      simp only [Complex.I_sq]
      ring
    simp_rw [htrig, intervalIntegral.integral_const_mul, intervalIntegral.integral_ofReal]
    suffices hreal : ∫ x in (0 : ℝ)..1, u x * Real.sin ((n : ℝ) * Real.pi * x) = 0 by
      rw [hreal, Complex.ofReal_zero, mul_zero]
    rcases lt_trichotomy n 0 with hn | rfl | hn
    · obtain ⟨k, hk⟩ : ∃ k : ℕ, n = -((k + 1 : ℕ) : ℤ) := ⟨(-n - 1).toNat, by omega⟩
      subst hk
      have hcongr : ∫ x in (0 : ℝ)..1,
          u x * Real.sin (((-((k + 1 : ℕ) : ℤ) : ℤ) : ℝ) * Real.pi * x) =
        -(Real.sqrt 2)⁻¹ * ∫ ξ in Ioo (0 : ℝ) 1,
          u ξ * dirichletSineMode k (Set.projIcc (0 : ℝ) 1 zero_le_one ξ) := by
        rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo,
          ← integral_const_mul]
        refine setIntegral_congr_fun measurableSet_Ioo fun ξ hξ ↦ ?_
        have hcoe : ((Set.projIcc (0 : ℝ) 1 zero_le_one ξ : unitInterval) : ℝ) = ξ :=
          congr_arg Subtype.val (Set.projIcc_of_mem zero_le_one ⟨hξ.1.le, hξ.2.le⟩)
        rw [dirichletSineMode_apply, hcoe]
        have harg : (((-((k + 1 : ℕ) : ℤ) : ℤ) : ℝ) * Real.pi * ξ) =
            -(((k : ℝ) + 1) * Real.pi * ξ) := by push_cast; ring
        rw [harg, Real.sin_neg]
        have hsq : Real.sqrt 2 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr zero_lt_two)
        field_simp [hsq]
      rw [hcongr, hortho k, mul_zero]
    · simp
    · obtain ⟨k, hk⟩ : ∃ k : ℕ, n = ((k + 1 : ℕ) : ℤ) := ⟨(n - 1).toNat, by omega⟩
      subst hk
      have hcongr : ∫ x in (0 : ℝ)..1,
          u x * Real.sin ((((k + 1 : ℕ) : ℤ) : ℝ) * Real.pi * x) =
        (Real.sqrt 2)⁻¹ * ∫ ξ in Ioo (0 : ℝ) 1,
          u ξ * dirichletSineMode k (Set.projIcc (0 : ℝ) 1 zero_le_one ξ) := by
        rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo,
          ← integral_const_mul]
        refine setIntegral_congr_fun measurableSet_Ioo fun ξ hξ ↦ ?_
        have hcoe : ((Set.projIcc (0 : ℝ) 1 zero_le_one ξ : unitInterval) : ℝ) = ξ :=
          congr_arg Subtype.val (Set.projIcc_of_mem zero_le_one ⟨hξ.1.le, hξ.2.le⟩)
        rw [dirichletSineMode_apply, hcoe]
        have harg : ((((k + 1 : ℕ) : ℤ) : ℝ) * Real.pi * ξ) =
            (((k : ℝ) + 1) * Real.pi * ξ) := by push_cast; ring
        rw [harg]
        have hsq : Real.sqrt 2 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr zero_lt_two)
        field_simp [hsq]
      rw [hcongr, hortho k, mul_zero]
  have hparseval := tsum_sq_fourierCoeffOn hab hf_memLp
  simp only [hf_coeff, norm_zero, zero_pow two_ne_zero, tsum_zero, smul_eq_mul, hT] at hparseval
  have hint_zero : ∫ x in (-1 : ℝ)..1, ‖f x‖ ^ 2 = 0 := by linarith
  rw [intervalIntegral.integral_of_le hab.le] at hint_zero
  have hint_f2 : Integrable (fun x : ℝ ↦ ‖f x‖ ^ 2) (volume.restrict (Ioc (-1 : ℝ) 1)) :=
    hf_memLp.integrable_norm_pow two_ne_zero
  have hae_f2 : (fun x : ℝ ↦ ‖f x‖ ^ 2) =ᵐ[volume.restrict (Ioc (-1 : ℝ) 1)] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae (ae_of_all _ fun x ↦ sq_nonneg _) hint_f2).mp hint_zero
  have hsub : Ioo (0 : ℝ) 1 ⊆ Ioc (-1 : ℝ) 1 := fun x hx ↦ ⟨by linarith [hx.1], hx.2.le⟩
  filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub hae_f2,
    ae_restrict_mem measurableSet_Ioo] with x hx2 hx
  simp only [Pi.zero_apply, f, hx.1, ↓reduceIte, Complex.norm_real, Real.norm_eq_abs,
    sq_abs, sq_eq_zero_iff] at hx2
  exact hx2

/-- Explicit bijection `ℕ ≃ Fin r × ℕ` for `0 < r` via division and remainder by `r`. -/
def rdIdxEquiv {r : ℕ} (hr : 0 < r) : ℕ ≃ Fin r × ℕ where
  toFun n := (⟨n % r, Nat.mod_lt n hr⟩, n / r)
  invFun p := p.2 * r + p.1.val
  left_inv n := by dsimp; rw [mul_comm]; exact Nat.div_add_mod n r
  right_inv p := by
    ext
    · dsimp
      rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt p.1.isLt]
    · dsimp
      rw [mul_comm p.2 r, Nat.mul_add_div hr, Nat.div_eq_of_lt p.1.isLt, add_zero]

/-- Coordinatewise 1D Dirichlet sine mode in `RDStateSpace r` indexed by `n : ℕ`. -/
def rdDirichletMode {r : ℕ} (hr : 0 < r) (n : ℕ) : RDStateSpace r :=
  WithLp.toLp 2 fun i : Fin r ↦
    if i = (rdIdxEquiv hr n).1 then
      ⟨dirichletSineMode (rdIdxEquiv hr n).2, continuous_dirichletSineMode _⟩
    else 0

@[simp]
theorem rdDirichletMode_apply {r : ℕ} (hr : 0 < r) (n : ℕ) (i : Fin r) (ξ : unitInterval) :
    (rdDirichletMode hr n).ofLp i ξ =
      if i = (rdIdxEquiv hr n).1 then dirichletSineMode (rdIdxEquiv hr n).2 ξ else 0 := by
  by_cases hi : i = (rdIdxEquiv hr n).1 <;> simp [rdDirichletMode, hi]

theorem norm_rdDirichletMode_le {r : ℕ} (hr : 0 < r) (n : ℕ) :
    ‖rdDirichletMode hr n‖ ≤ Real.sqrt 2 := by
  rw [norm_rdStateSpace_eq]
  have hsum : ∑ i : Fin r, ‖(rdDirichletMode hr n).ofLp i‖ ^ 2 =
      ‖(⟨dirichletSineMode (rdIdxEquiv hr n).2, continuous_dirichletSineMode _⟩ :
        C(unitInterval, ℝ))‖ ^ 2 := by
    rw [Finset.sum_eq_single (rdIdxEquiv hr n).1]
    · simp [rdDirichletMode]
    · intro i _ hi; simp [rdDirichletMode, hi]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hsum, ← Real.sqrt_eq_rpow, Real.sqrt_sq (norm_nonneg _)]
  rw [ContinuousMap.norm_le _ (Real.sqrt_nonneg 2)]
  intro ξ
  simpa [Real.norm_eq_abs] using abs_dirichletSineMode_le (rdIdxEquiv hr n).2 ξ

/-- Eigenvalues `λ_n = ((k_n + 1)π)²` of the `r`-component 1D Dirichlet Laplacian. -/
def rdDirichletEigenvalue {r : ℕ} (hr : 0 < r) (n : ℕ) : ℝ :=
  dirichletEigenvalue (rdIdxEquiv hr n).2

@[simp]
theorem rdDirichletEigenvalue_apply {r : ℕ} (hr : 0 < r) (n : ℕ) :
    rdDirichletEigenvalue hr n = dirichletEigenvalue (rdIdxEquiv hr n).2 := by rfl

theorem rdDirichletEigenvalue_nonneg {r : ℕ} (hr : 0 < r) (n : ℕ) :
    0 ≤ rdDirichletEigenvalue hr n :=
  (dirichletEigenvalue_pos _).le

/-- Inner product of `u : RDL2Space r` with `rdEmbedL2 r (rdDirichletMode hr n)`. -/
theorem inner_rdEmbedL2_rdDirichletMode {r : ℕ} (hr : 0 < r) (u : RDL2Space r) (n : ℕ) :
    ⟪u, rdEmbedL2 r (rdDirichletMode hr n)⟫_ℝ =
      ∫ ξ in Ioo (0 : ℝ) 1,
        (u ξ).ofLp (rdIdxEquiv hr n).1 *
          dirichletSineMode (rdIdxEquiv hr n).2 (Set.projIcc (0 : ℝ) 1 zero_le_one ξ) := by
  rw [MeasureTheory.L2.inner_def, setIntegral_congr_set Ioo_ae_eq_Icc.symm]
  refine integral_congr_ae ?_
  filter_upwards [ae_restrict_of_ae_restrict_of_subset Ioo_subset_Icc_self
    (rdEmbedL2_ae_eq r (rdDirichletMode hr n))] with ξ hξ
  rw [hξ, PiLp.inner_apply]
  rw [Finset.sum_eq_single (rdIdxEquiv hr n).1]
  · simp [rdDirichletMode, mul_comm]
  · intro i _ hi; simp [rdDirichletMode, hi]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Orthonormality of the embedded Dirichlet sine modes in `RDL2Space r`. -/
theorem orthonormal_rdDirichletMode {r : ℕ} (hr : 0 < r) :
    Orthonormal ℝ (fun n : ℕ ↦ rdEmbedL2 r (rdDirichletMode hr n)) := by
  rw [orthonormal_iff_ite]
  intro m n
  rw [inner_rdEmbedL2_rdDirichletMode]
  have hcongr : ∫ ξ in Ioo (0 : ℝ) 1,
      ((rdEmbedL2 r (rdDirichletMode hr m) : ℝ → EuclideanSpace ℝ (Fin r)) ξ).ofLp
        (rdIdxEquiv hr n).1 *
      dirichletSineMode (rdIdxEquiv hr n).2 (Set.projIcc (0 : ℝ) 1 zero_le_one ξ) =
    ∫ ξ in Ioo (0 : ℝ) 1,
      (if (rdIdxEquiv hr n).1 = (rdIdxEquiv hr m).1 then
        dirichletSineMode (rdIdxEquiv hr m).2 (Set.projIcc (0 : ℝ) 1 zero_le_one ξ) *
          dirichletSineMode (rdIdxEquiv hr n).2 (Set.projIcc (0 : ℝ) 1 zero_le_one ξ)
      else 0) := by
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_of_ae_restrict_of_subset Ioo_subset_Icc_self
      (rdEmbedL2_ae_eq r (rdDirichletMode hr m))] with ξ hξ
    rw [hξ]
    by_cases h1 : (rdIdxEquiv hr n).1 = (rdIdxEquiv hr m).1 <;> simp [rdDirichletMode, h1]
  rw [hcongr]
  by_cases h1 : (rdIdxEquiv hr n).1 = (rdIdxEquiv hr m).1
  · simp only [h1, ↓reduceIte]
    rw [integral_dirichletSineMode_mul]
    by_cases h2 : (rdIdxEquiv hr m).2 = (rdIdxEquiv hr n).2
    · have hmn : m = n := (rdIdxEquiv hr).injective (Prod.ext h1.symm h2)
      simp [hmn]
    · have hmn : m ≠ n := fun h ↦ h2 (by rw [h])
      simp [h2, hmn]
  · have hmn : m ≠ n := fun h ↦ h1 (by rw [h])
    simp [h1, hmn]

/-- Canonical Dirichlet sine Hilbert basis of `RDL2Space r = L²([0, 1]; ℝ^r)` for `0 < r`. -/
def rdDirichletBasis {r : ℕ} (hr : 0 < r) : HilbertBasis ℕ ℝ (RDL2Space r) :=
  HilbertBasis.mk (orthonormal_rdDirichletMode hr) <| by
    rw [top_le_iff, ← Submodule.orthogonal_eq_bot_iff, Submodule.eq_bot_iff]
    intro u hu
    have hortho : ∀ n : ℕ, ⟪u, rdEmbedL2 r (rdDirichletMode hr n)⟫_ℝ = 0 := fun n ↦ by
      rw [real_inner_comm]
      exact (Submodule.mem_orthogonal _ _).mp hu _
        (Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨n, rfl⟩))
    have hcomp : ∀ i : Fin r, (fun ξ ↦ (u ξ).ofLp i) =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] 0 := by
      intro i
      refine dirichletSine_ae_eq_zero_of_ortho ?_ ?_
      · have hu_mem : MemLp (u : ℝ → EuclideanSpace ℝ (Fin r)) 2
            (volume.restrict (Ioo (0 : ℝ) 1)) := by
          rw [Measure.restrict_congr_set Ioo_ae_eq_Icc]
          exact Lp.memLp u
        exact hu_mem.of_le
          ((EuclideanSpace.proj i).continuous.comp_aestronglyMeasurable hu_mem.aestronglyMeasurable)
          (ae_of_all _ fun ξ ↦ PiLp.norm_apply_le (u ξ) i)
      · intro k
        have hn := hortho ((rdIdxEquiv hr).symm (i, k))
        rw [inner_rdEmbedL2_rdDirichletMode] at hn
        simpa using hn
    rw [Lp.ext_iff]
    have hres : volume.restrict (Icc (0 : ℝ) 1) = volume.restrict (Ioo (0 : ℝ) 1) :=
      Measure.restrict_congr_set Ioo_ae_eq_Icc.symm
    have hae_ioo : ∀ᵐ ξ ∂volume.restrict (Ioo (0 : ℝ) 1),
        (u : ℝ → EuclideanSpace ℝ (Fin r)) ξ = (0 : RDL2Space r) ξ := by
      have hzero : ∀ᵐ ξ ∂volume.restrict (Ioo (0 : ℝ) 1), (0 : RDL2Space r) ξ = 0 := by
        rw [← hres]
        exact Lp.coeFn_zero _ _ _
      have hall : ∀ᵐ ξ ∂volume.restrict (Ioo (0 : ℝ) 1), ∀ i : Fin r, (u ξ).ofLp i = 0 :=
        ae_all_iff.mpr hcomp
      filter_upwards [hall, hzero] with ξ hξ h0
      rw [h0]
      ext i
      exact hξ i
    change ∀ᵐ ξ ∂volume.restrict (Icc (0 : ℝ) 1),
      (u : ℝ → EuclideanSpace ℝ (Fin r)) ξ = (0 : RDL2Space r) ξ
    rwa [← hres] at hae_ioo

theorem rdDirichletBasis_apply {r : ℕ} (hr : 0 < r) (n : ℕ) :
    rdDirichletBasis hr n = rdEmbedL2 r (rdDirichletMode hr n) := by
  simp [rdDirichletBasis]

/-- `rdDirichletBasis hr` and `rdDirichletEigenvalue hr` form a spectral embedding of
`RDStateSpace r` into `RDL2Space r` with gap `π²`, exponent `1/2`, and mode bound `√2`. -/
theorem isSpectralEmbedding_rdDirichlet {r : ℕ} (hr : 0 < r) :
    IsSpectralEmbedding (rdDirichletBasis hr) (rdDirichletEigenvalue hr)
      (Real.pi ^ 2) (1 / 2) (rdEmbedL2 r) (rdDirichletMode hr) (Real.sqrt 2) := by
  rw [isSpectralEmbedding_iff]
  refine ⟨?_, injective_rdEmbedL2, Real.sqrt_pos.mpr zero_lt_two,
    fun k ↦ (rdDirichletBasis_apply hr k).symm, norm_rdDirichletMode_le hr⟩
  have hbase :=
    (hasSpectralSummabilityGap_iff _ _ _).mp hasSpectralSummabilityGap_dirichletLaplacian
  rw [hasSpectralSummabilityGap_iff]
  refine ⟨hbase.1, hbase.2.1, hbase.2.2.1, fun n ↦ ?_, ?_⟩
  · simpa [rdDirichletEigenvalue, dirichletEigenvalue_apply] using
      hbase.2.2.2.1 (rdIdxEquiv hr n).2
  · intro η hη
    have hsum_base : Summable (fun k : ℕ ↦ (dirichletEigenvalue k) ^ (-(1 - η))) := by
      simpa [dirichletEigenvalue_apply] using hbase.2.2.2.2 η hη
    have hprod : Summable (fun p : Fin r × ℕ ↦ (dirichletEigenvalue p.2) ^ (-(1 - η))) := by
      refine (summable_prod_of_nonneg fun _ ↦
        Real.rpow_nonneg (dirichletEigenvalue_pos _).le _).mpr
          ⟨fun _ ↦ hsum_base, (hasSum_fintype _).summable⟩
    have heq : (fun n : ℕ ↦ (rdDirichletEigenvalue hr n) ^ (-(1 - η))) =
        (fun p : Fin r × ℕ ↦ (dirichletEigenvalue p.2) ^ (-(1 - η))) ∘ rdIdxEquiv hr := rfl
    rw [heq]
    exact hprod.comp_injective (rdIdxEquiv hr).injective

end DirichletBasis

/-! ### 2. Lifted $L^2$ Nemytskii Drift, Multiplication Diffusion, and Right Invertibility -/

section LiftedCoefficients

private lemma aestronglyMeasurable_pi_fin {α : Type*} {m : MeasurableSpace α} {μ : Measure α}
    {r : ℕ} {f : α → Fin r → ℝ} (hf : ∀ i : Fin r, AEStronglyMeasurable (fun a ↦ f a i) μ) :
    AEStronglyMeasurable f μ := by
  refine ⟨fun a i ↦ (hf i).mk (fun a ↦ f a i) a,
    (measurable_pi_iff.mpr fun i ↦ (hf i).stronglyMeasurable_mk.measurable).stronglyMeasurable, ?_⟩
  filter_upwards [ae_all_iff.mpr fun i ↦ (hf i).ae_eq_mk] with a ha
  exact funext ha

private lemma measurable_rdL2_of_inner {α : Type*} [MeasurableSpace α] {r : ℕ}
    [MeasurableSpace (RDL2Space r)] [BorelSpace (RDL2Space r)] (hr : 0 < r)
    {F : α → RDL2Space r}
    (hinner : ∀ n : ℕ, Measurable fun a ↦ ⟪F a, rdDirichletBasis hr n⟫_ℝ) :
    Measurable F := by
  have : SecondCountableTopology (RDL2Space r) :=
    secondCountableTopology_of_hilbertBasis (rdDirichletBasis hr)
  let b := rdDirichletBasis hr
  have htend : ∀ a : α, Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.range N, ⟪F a, b k⟫_ℝ • b k)
      atTop (𝓝 (F a)) := fun a ↦ by
    have hs := b.hasSum_repr (F a)
    have hcongr : (fun k : ℕ ↦ b.repr (F a) k • b k) = (fun k : ℕ ↦ ⟪F a, b k⟫_ℝ • b k) := by
      ext k; rw [b.repr_apply_apply, real_inner_comm]
    rw [hcongr] at hs
    exact hs.tendsto_sum_nat
  refine measurable_of_tendsto_metrizable (fun N ↦ ?_) (tendsto_pi_nhds.mpr htend)
  exact Finset.measurable_sum _ fun k _ ↦ (hinner k).smul_const (b k)

private lemma norm_toLp_le_of_ae_norm_le {r : ℕ} {φ : ℝ → EuclideanSpace ℝ (Fin r)}
    (hφ : MemLp φ 2 (volume.restrict (Icc (0 : ℝ) 1))) {ψ : ℝ → ℝ}
    (hψ : MemLp ψ 2 (volume.restrict (Icc (0 : ℝ) 1)))
    (hle : ∀ᵐ ξ ∂volume.restrict (Icc (0 : ℝ) 1), ‖φ ξ‖ ≤ ψ ξ) :
    ‖hφ.toLp φ‖ ≤ ‖hψ.toLp ψ‖ := by
  rw [Lp.norm_toLp, Lp.norm_toLp]
  refine ENNReal.toReal_mono hψ.eLpNorm_ne_top ?_
  refine eLpNorm_mono_ae hφ.aestronglyMeasurable (hle.mono fun ξ hξ ↦ ?_)
  rw [Real.norm_eq_abs]
  exact hξ.trans (le_abs_self (ψ ξ))

private lemma norm_toLp_le_const_mul_norm {r : ℕ} {φ : ℝ → EuclideanSpace ℝ (Fin r)}
    (hφ : MemLp φ 2 (volume.restrict (Icc (0 : ℝ) 1))) {C : ℝ} (hC : 0 ≤ C) {v : RDL2Space r}
    (hle : ∀ᵐ ξ ∂volume.restrict (Icc (0 : ℝ) 1), ‖φ ξ‖ ≤ C * ‖v ξ‖) :
    ‖hφ.toLp φ‖ ≤ C * ‖v‖ := by
  have hCv : MemLp (fun ξ ↦ C * ‖v ξ‖) 2 (volume.restrict (Icc (0 : ℝ) 1)) :=
    (Lp.memLp v).norm.const_mul C
  calc ‖hφ.toLp φ‖ ≤ ‖hCv.toLp (fun ξ ↦ C * ‖v ξ‖)‖ := norm_toLp_le_of_ae_norm_le hφ hCv hle
    _ = (eLpNorm (C • fun ξ ↦ ‖v ξ‖) 2 (volume.restrict (Icc (0 : ℝ) 1))).toReal := Lp.norm_toLp _ _
    _ = C * ‖v‖ := by
        rw [eLpNorm_const_smul, ENNReal.toReal_mul, Real.eNorm_eq_ofReal hC,
          ENNReal.toReal_ofReal hC, eLpNorm_norm, ← Lp.norm_def]
        exact (Lp.memLp v).aestronglyMeasurable

private lemma norm_toLp_le_affine {r : ℕ} {φ : ℝ → EuclideanSpace ℝ (Fin r)}
    (hφ : MemLp φ 2 (volume.restrict (Icc (0 : ℝ) 1))) {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    {v : RDL2Space r}
    (hle : ∀ᵐ ξ ∂volume.restrict (Icc (0 : ℝ) 1), ‖φ ξ‖ ≤ A + B * ‖v ξ‖) :
    ‖hφ.toLp φ‖ ≤ A + B * ‖v‖ := by
  have : Fact (volume (Icc (0 : ℝ) 1) < ⊤) := ⟨by simp⟩
  have h1 : MemLp (fun _ : ℝ ↦ A) 2 (volume.restrict (Icc (0 : ℝ) 1)) := memLp_const A
  have h2 : MemLp (fun ξ : ℝ ↦ B * ‖v ξ‖) 2 (volume.restrict (Icc (0 : ℝ) 1)) :=
    (Lp.memLp v).norm.const_mul B
  have hsum : MemLp (fun ξ : ℝ ↦ A + B * ‖v ξ‖) 2 (volume.restrict (Icc (0 : ℝ) 1)) := h1.add h2
  have hμne : volume.restrict (Icc (0 : ℝ) 1) ≠ 0 := by
    intro h0
    have := congr_arg (fun μ : Measure ℝ ↦ μ univ) h0
    simp [Real.volume_Icc] at this
  have hnorm1 : ‖h1.toLp (fun _ ↦ A)‖ = A := by
    rw [Lp.norm_toLp, eLpNorm_const A (by norm_num) hμne]
    simp [Real.volume_Icc, abs_of_nonneg hA]
  have hnorm2 : ‖h2.toLp (fun ξ ↦ B * ‖v ξ‖)‖ = B * ‖v‖ := by
    rw [Lp.norm_toLp]
    change (eLpNorm (B • fun ξ ↦ ‖v ξ‖) 2 (volume.restrict (Icc (0 : ℝ) 1))).toReal = B * ‖v‖
    rw [eLpNorm_const_smul, ENNReal.toReal_mul, Real.eNorm_eq_ofReal hB,
      ENNReal.toReal_ofReal hB, eLpNorm_norm, ← Lp.norm_def]
    exact (Lp.memLp v).aestronglyMeasurable
  calc ‖hφ.toLp φ‖ ≤ ‖hsum.toLp (fun ξ ↦ A + B * ‖v ξ‖)‖ :=
        norm_toLp_le_of_ae_norm_le hφ hsum hle
    _ = ‖h1.toLp (fun _ ↦ A) + h2.toLp (fun ξ ↦ B * ‖v ξ‖)‖ := by
        rw [← MemLp.toLp_add]; rfl
    _ ≤ ‖h1.toLp (fun _ ↦ A)‖ + ‖h2.toLp (fun ξ ↦ B * ‖v ξ‖)‖ := norm_add_le _ _
    _ = A + B * ‖v‖ := by rw [hnorm1, hnorm2]

private lemma norm_euclidean_le_sqrt_mul {r : ℕ} (x : EuclideanSpace ℝ (Fin r)) {C : ℝ}
    (hC : 0 ≤ C) (hx : ∀ i : Fin r, |x.ofLp i| ≤ C) :
    ‖x‖ ≤ Real.sqrt r * C := by
  refine le_of_pow_le_pow_left₀ two_ne_zero (mul_nonneg (Real.sqrt_nonneg _) hC) ?_
  rw [PiLp.norm_sq_eq_of_L2, mul_pow, Real.sq_sqrt (Nat.cast_nonneg r)]
  calc ∑ i : Fin r, ‖x.ofLp i‖ ^ 2 ≤ ∑ _i : Fin r, C ^ 2 :=
        Finset.sum_le_sum fun i _ ↦
          pow_le_pow_left₀ (norm_nonneg _) (by simpa [Real.norm_eq_abs] using hx i) 2
    _ = (r : ℝ) * C ^ 2 := by simp [Finset.sum_const, nsmul_eq_mul]

/-- Pointwise Nemytskii drift representative `(t, u) ↦ (ξ ↦ f(t, projIcc ξ, u ξ))`. -/
def rdL2DriftFun {r : ℕ} (f : Fin r → ℝ → unitInterval → EuclideanSpace ℝ (Fin r) → ℝ)
    (t : ℝ) (u : RDL2Space r) (ξ : ℝ) : EuclideanSpace ℝ (Fin r) :=
  WithLp.toLp 2 fun i : Fin r ↦ f i t (Set.projIcc (0 : ℝ) 1 zero_le_one ξ) (u ξ)

/-- Coordinate evaluation of `rdL2DriftFun`. -/
@[simp]
theorem rdL2DriftFun_apply {r : ℕ} (f : Fin r → ℝ → unitInterval → EuclideanSpace ℝ (Fin r) → ℝ)
    (t : ℝ) (u : RDL2Space r) (ξ : ℝ) (i : Fin r) :
    (rdL2DriftFun f t u ξ).ofLp i = f i t (Set.projIcc (0 : ℝ) 1 zero_le_one ξ) (u ξ) := by rfl

private lemma rdL2Space_secondCountable {r : ℕ} (hr : 0 < r) :
    SecondCountableTopology (RDL2Space r) :=
  secondCountableTopology_of_hilbertBasis (rdDirichletBasis hr)

private lemma measurable_caratheodory_rdL2 {r : ℕ} {X : Type*} [TopologicalSpace X]
    [TopologicalSpace.MetrizableSpace X] [MeasurableSpace X] [BorelSpace X]
    [SecondCountableTopology X]
    [MeasurableSpace (RDL2Space r)] [BorelSpace (RDL2Space r)] (hr : 0 < r)
    (F : ℝ → X → RDL2Space r) (hzero : ∀ t, ¬ 0 < t → ∀ x, F t x = 0)
    (hcont : ∀ t, 0 < t → Continuous (F t))
    (hinner : ∀ x n, Measurable fun t : ℝ ↦ ⟪F t x, rdDirichletBasis hr n⟫_ℝ) :
    Measurable fun p : ℝ × X ↦ F p.1 p.2 := by
  have := rdL2Space_secondCountable hr
  have hswap : (fun p : ℝ × X ↦ F p.1 p.2) = Function.uncurry (fun x t ↦ F t x) ∘ Prod.swap := rfl
  rw [hswap]
  refine (measurable_uncurry_of_continuous_of_measurable ?_ ?_).comp measurable_swap
  · intro t
    by_cases ht : 0 < t
    · exact hcont t ht
    · have hz : F t = 0 := funext (hzero t ht)
      rw [hz]; exact continuous_const
  · intro x; exact measurable_rdL2_of_inner hr (hinner x)

private lemma measurable_inner_pos_ite {r : ℕ} (hr : 0 < r) (n : ℕ)
    (v : ℝ → RDL2Space r) (G : ℝ × ℝ → ℝ) (hG : Measurable G)
    (hpos : ∀ t, 0 < t → ⟪v t, rdDirichletBasis hr n⟫_ℝ = ∫ ξ in Ioo (0 : ℝ) 1, G (t, ξ))
    (hnonpos : ∀ t, ¬ 0 < t → v t = 0) :
    Measurable fun t : ℝ ↦ ⟪v t, rdDirichletBasis hr n⟫_ℝ := by
  have hint_meas : Measurable fun t : ℝ ↦ ∫ ξ in Ioo (0 : ℝ) 1, G (t, ξ) :=
    (hG.stronglyMeasurable.integral_prod_right').measurable
  have heq : (fun t : ℝ ↦ ⟪v t, rdDirichletBasis hr n⟫_ℝ) =
      fun t : ℝ ↦ if 0 < t then ∫ ξ in Ioo (0 : ℝ) 1, G (t, ξ) else 0 := by
    ext t; by_cases ht : 0 < t
    · simp [ht, hpos t ht]
    · simp [ht, hnonpos t ht]
  rw [heq]; exact Measurable.ite measurableSet_Ioi hint_meas measurable_const

/-- Lifted $L^2$ Nemytskii drift operator on `RDL2Space r`, vanishing for `t ≤ 0`. -/
def rdBridgeL2Drift {r : ℕ} (f : Fin r → ℝ → unitInterval → EuclideanSpace ℝ (Fin r) → ℝ)
    (t : ℝ) (u : RDL2Space r) : RDL2Space r :=
  @dite _ (0 < t ∧ MemLp (rdL2DriftFun f t u) 2 (volume.restrict (Icc (0 : ℝ) 1)))
    (Classical.propDecidable _) (fun h ↦ h.2.toLp (rdL2DriftFun f t u)) (fun _ ↦ 0)

private lemma memLp_rdL2DriftFun {r : ℕ}
    {f g h : Fin r → ℝ → unitInterval → EuclideanSpace ℝ (Fin r) → ℝ}
    {k : Fin r → ℝ → unitInterval → ℝ → ℝ} {C₂ C₃ C₄ : ℝ} {m : ℕ} {C₅ L : ℝ}
    (hdisp : IsDissipativePolyRDCoeffs f g h k C₂ C₃ C₄ m C₅)
    (hlip : IsGloballyLipschitzRDCoeffs f g L)
    {t : ℝ} (ht : 0 < t) (u : RDL2Space r) :
    MemLp (rdL2DriftFun f t u) 2 (volume.restrict (Icc (0 : ℝ) 1)) := by
  have hd := isDissipativePolyRDCoeffs_iff.mp hdisp
  have hl := isGloballyLipschitzRDCoeffs_iff.mp hlip
  have : Fact (volume (Icc (0 : ℝ) 1) < ⊤) := ⟨by simp⟩
  have hcont_f : ∀ i : Fin r,
      Continuous fun p : unitInterval × EuclideanSpace ℝ (Fin r) ↦ f i t p.1 p.2 := fun i ↦ by
    have hfh := hd.2.2.2.2.2.2.2.2.2.1 i t ht
    have hfk := hd.2.2.2.2.2.2.2.2.2.2.1 i t ht
    have hfeq : (fun p : unitInterval × EuclideanSpace ℝ (Fin r) ↦ f i t p.1 p.2) =
        fun p ↦ h i t p.1 p.2 + k i t p.1 (p.2.ofLp i) := by
      ext ⟨ξ, σ⟩; exact hd.2.2.2.2.2.2.2.2.2.2.2.2.2.1 i t ξ σ
    rw [hfeq]
    exact hfh.add (hfk.comp (continuous_fst.prodMk ((EuclideanSpace.proj i).continuous.comp
      continuous_snd)))
  have hmeas_u : AEStronglyMeasurable (u : ℝ → EuclideanSpace ℝ (Fin r))
      (volume.restrict (Icc (0 : ℝ) 1)) := (Lp.memLp u).aestronglyMeasurable
  have hmeas_proj : AEStronglyMeasurable (Set.projIcc (0 : ℝ) 1 zero_le_one)
      (volume.restrict (Icc (0 : ℝ) 1)) :=
    (continuous_projIcc (a := (0 : ℝ)) (b := 1) (h := zero_le_one)).aestronglyMeasurable
  have hmeas_drift : AEStronglyMeasurable (rdL2DriftFun f t u)
      (volume.restrict (Icc (0 : ℝ) 1)) := by
    have hcomp : ∀ i : Fin r, AEStronglyMeasurable
        (fun ξ : ℝ ↦ f i t (Set.projIcc (0 : ℝ) 1 zero_le_one ξ) (u ξ))
        (volume.restrict (Icc (0 : ℝ) 1)) := fun i ↦
      (hcont_f i).comp_aestronglyMeasurable (hmeas_proj.prodMk hmeas_u)
    exact (PiLp.continuous_toLp 2 _).comp_aestronglyMeasurable (aestronglyMeasurable_pi_fin hcomp)
  have hbound : MemLp (fun ξ : ℝ ↦ Real.sqrt r * ((C₃ + C₄) + L * ‖u ξ‖)) 2
      (volume.restrict (Icc (0 : ℝ) 1)) :=
    ((memLp_const (C₃ + C₄)).add ((Lp.memLp u).norm.const_mul L)).const_mul (Real.sqrt r)
  refine hbound.of_le hmeas_drift (ae_of_all _ fun ξ ↦ ?_)
  have hpt : ∀ i : Fin r, |f i t (Set.projIcc (0 : ℝ) 1 zero_le_one ξ) (u ξ)| ≤
      (C₃ + C₄) + L * ‖u ξ‖ := fun i ↦ by
    have hf0 : |f i t (Set.projIcc (0 : ℝ) 1 zero_le_one ξ) 0| ≤ C₃ + C₄ := by
      rw [hd.2.2.2.2.2.2.2.2.2.2.2.2.2.1 i t _ 0]
      have hh0 := hd.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 i t (Set.projIcc 0 1 zero_le_one ξ) 0 ht
      have hk0 := hd.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 i t (Set.projIcc 0 1 zero_le_one ξ) 0 ht
      have hm0 : (0 : ℝ) ^ m = 0 := zero_pow (by have := hd.2.2.2.2.1; omega)
      simp only [norm_zero, add_zero, mul_one, hm0] at hh0 hk0
      exact (abs_add_le _ _).trans (add_le_add hh0 hk0)
    have hdiff := (hl.2 i t (Set.projIcc 0 1 zero_le_one ξ) (u ξ) 0 ht).1
    rw [sub_zero] at hdiff
    have htri := abs_add_le (f i t (Set.projIcc 0 1 zero_le_one ξ) 0)
      (f i t (Set.projIcc 0 1 zero_le_one ξ) (u ξ) - f i t (Set.projIcc 0 1 zero_le_one ξ) 0)
    simp only [add_sub_cancel] at htri
    linarith
  have hCnn : 0 ≤ (C₃ + C₄) + L * ‖u ξ‖ := by
    have := hd.2.2.1; have := hd.2.2.2.1; have := hl.1; positivity
  exact (norm_euclidean_le_sqrt_mul _ hCnn hpt).trans (le_abs_self _)

theorem rdBridgeL2Drift_ae_eq {r : ℕ}
    {f g h : Fin r → ℝ → unitInterval → EuclideanSpace ℝ (Fin r) → ℝ}
    {k : Fin r → ℝ → unitInterval → ℝ → ℝ} {C₂ C₃ C₄ : ℝ} {m : ℕ} {C₅ L : ℝ}
    (hdisp : IsDissipativePolyRDCoeffs f g h k C₂ C₃ C₄ m C₅)
    (hlip : IsGloballyLipschitzRDCoeffs f g L)
    {t : ℝ} (ht : 0 < t) (u : RDL2Space r) :
    (rdBridgeL2Drift f t u : ℝ → EuclideanSpace ℝ (Fin r)) =ᵐ[volume.restrict (Icc (0 : ℝ) 1)]
      rdL2DriftFun f t u := by
  have hmem := memLp_rdL2DriftFun hdisp hlip ht u
  rw [rdBridgeL2Drift, dite_eq_left_of_eq_true (eq_true ⟨ht, hmem⟩)]
  exact hmem.coeFn_toLp

theorem isGloballyLipschitzInState_rdBridgeL2Drift {r : ℕ}
    {f g h : Fin r → ℝ → unitInterval → EuclideanSpace ℝ (Fin r) → ℝ}
    {k : Fin r → ℝ → unitInterval → ℝ → ℝ} {C₂ C₃ C₄ : ℝ} {m : ℕ} {C₅ L : ℝ}
    (hdisp : IsDissipativePolyRDCoeffs f g h k C₂ C₃ C₄ m C₅)
    (hlip : IsGloballyLipschitzRDCoeffs f g L) :
    IsGloballyLipschitzInState (Real.sqrt r * L) (rdBridgeL2Drift f) := by
  have hl := isGloballyLipschitzRDCoeffs_iff.mp hlip
  rw [isGloballyLipschitzInState_iff]
  refine ⟨mul_nonneg (Real.sqrt_nonneg _) hl.1, fun t ht u v ↦ ?_⟩
  have hu := memLp_rdL2DriftFun hdisp hlip ht u
  have hv := memLp_rdL2DriftFun hdisp hlip ht v
  rw [rdBridgeL2Drift, dite_eq_left_of_eq_true (eq_true ⟨ht, hu⟩),
    rdBridgeL2Drift, dite_eq_left_of_eq_true (eq_true ⟨ht, hv⟩), ← MemLp.toLp_sub]
  refine norm_toLp_le_const_mul_norm (hu.sub hv) (mul_nonneg (Real.sqrt_nonneg _) hl.1) ?_
  filter_upwards [Lp.coeFn_sub u v] with ξ hξ
  rw [Pi.sub_apply, hξ, Pi.sub_apply]
  rw [mul_assoc]
  refine norm_euclidean_le_sqrt_mul _ (mul_nonneg hl.1 (norm_nonneg (u ξ - v ξ))) fun i ↦ ?_
  simpa [rdL2DriftFun] using (hl.2 i t (Set.projIcc 0 1 zero_le_one ξ) (u ξ) (v ξ) ht).1

theorem hasLinearGrowth_rdBridgeL2Drift {r : ℕ}
    {f g h : Fin r → ℝ → unitInterval → EuclideanSpace ℝ (Fin r) → ℝ}
    {k : Fin r → ℝ → unitInterval → ℝ → ℝ} {C₂ C₃ C₄ : ℝ} {m : ℕ} {C₅ L : ℝ}
    (hdisp : IsDissipativePolyRDCoeffs f g h k C₂ C₃ C₄ m C₅)
    (hlip : IsGloballyLipschitzRDCoeffs f g L) :
    HasLinearGrowth (Real.sqrt r * (C₃ + C₄ + L) + 1) (rdBridgeL2Drift f) := by
  have hd := isDissipativePolyRDCoeffs_iff.mp hdisp
  have hl := isGloballyLipschitzRDCoeffs_iff.mp hlip
  have hC3 : 0 < C₃ := hd.2.2.1
  have hC4 : 0 < C₄ := hd.2.2.2.1
  have hL : 0 ≤ L := hl.1
  have hMpos : 0 < Real.sqrt r * (C₃ + C₄ + L) + 1 := by positivity
  rw [hasLinearGrowth_iff]
  refine ⟨hMpos, fun t ht u ↦ ?_⟩
  have hu := memLp_rdL2DriftFun hdisp hlip ht u
  rw [rdBridgeL2Drift, dite_eq_left_of_eq_true (eq_true ⟨ht, hu⟩)]
  have haff : ‖hu.toLp (rdL2DriftFun f t u)‖ ≤
      Real.sqrt r * (C₃ + C₄) + Real.sqrt r * L * ‖u‖ := by
    refine norm_toLp_le_affine hu (by positivity) (by positivity) (ae_of_all _ fun ξ ↦ ?_)
    have hpt : ∀ i : Fin r, |f i t (Set.projIcc (0 : ℝ) 1 zero_le_one ξ) (u ξ)| ≤
        (C₃ + C₄) + L * ‖u ξ‖ := fun i ↦ by
      have hf0 : |f i t (Set.projIcc (0 : ℝ) 1 zero_le_one ξ) 0| ≤ C₃ + C₄ := by
        rw [hd.2.2.2.2.2.2.2.2.2.2.2.2.2.1 i t _ 0]
        have hh0 := hd.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 i t (Set.projIcc 0 1 zero_le_one ξ) 0 ht
        have hk0 := hd.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 i t (Set.projIcc 0 1 zero_le_one ξ) 0 ht
        have hm0 : (0 : ℝ) ^ m = 0 := zero_pow (by have := hd.2.2.2.2.1; omega)
        simp only [norm_zero, add_zero, mul_one, hm0] at hh0 hk0
        exact (abs_add_le _ _).trans (add_le_add hh0 hk0)
      have hdiff := (hl.2 i t (Set.projIcc 0 1 zero_le_one ξ) (u ξ) 0 ht).1
      rw [sub_zero] at hdiff
      have htri := abs_add_le (f i t (Set.projIcc 0 1 zero_le_one ξ) 0)
        (f i t (Set.projIcc 0 1 zero_le_one ξ) (u ξ) - f i t (Set.projIcc 0 1 zero_le_one ξ) 0)
      simp only [add_sub_cancel] at htri
      linarith
    have hle := norm_euclidean_le_sqrt_mul (rdL2DriftFun f t u ξ) (by positivity) hpt
    linarith
  have h1 : Real.sqrt r * (C₃ + C₄) ≤ Real.sqrt r * (C₃ + C₄ + L) + 1 := by
    have : 0 ≤ Real.sqrt r * L := by positivity
    linarith
  have h2 : Real.sqrt r * L ≤ Real.sqrt r * (C₃ + C₄ + L) + 1 := by
    have : 0 ≤ Real.sqrt r * (C₃ + C₄) := by positivity
    linarith
  nlinarith [norm_nonneg u]

theorem measurable_rdL2Drift {r : ℕ} [MeasurableSpace (RDL2Space r)] [BorelSpace (RDL2Space r)]
    {f g h : Fin r → ℝ → unitInterval → EuclideanSpace ℝ (Fin r) → ℝ}
    {k : Fin r → ℝ → unitInterval → ℝ → ℝ} {C₂ C₃ C₄ : ℝ} {m : ℕ} {C₅ L : ℝ}
    (hdisp : IsDissipativePolyRDCoeffs f g h k C₂ C₃ C₄ m C₅)
    (hlip : IsGloballyLipschitzRDCoeffs f g L) :
    Measurable fun p : ℝ × RDL2Space r ↦ rdBridgeL2Drift f p.1 p.2 := by
  have hd := isDissipativePolyRDCoeffs_iff.mp hdisp
  have hl := isGloballyLipschitzRDCoeffs_iff.mp hlip
  have hr : 0 < r := hd.1
  have := rdL2Space_secondCountable hr
  refine measurable_caratheodory_rdL2 hr (rdBridgeL2Drift f)
    (fun t ht u ↦ by simp [rdBridgeL2Drift, ht]) ?_ fun u n ↦ ?_
  · intro t ht
    have hlip_t := (isGloballyLipschitzInState_iff.mp
      (isGloballyLipschitzInState_rdBridgeL2Drift hdisp hlip)).2 t ht
    have hL := hl.1
    refine Metric.continuous_iff.mpr fun u ε hε ↦ ?_
    refine ⟨ε / (Real.sqrt r * L + 1), by positivity, fun v hv ↦ ?_⟩
    rw [dist_eq_norm] at hv ⊢
    calc ‖rdBridgeL2Drift f t v - rdBridgeL2Drift f t u‖ ≤ Real.sqrt r * L * ‖v - u‖ := hlip_t v u
      _ ≤ (Real.sqrt r * L + 1) * ‖v - u‖ := by nlinarith [norm_nonneg (v - u)]
      _ < (Real.sqrt r * L + 1) * (ε / (Real.sqrt r * L + 1)) :=
          mul_lt_mul_of_pos_left hv (by positivity)
      _ = ε := mul_div_cancel₀ ε (by positivity)
  · let i₀ := (rdIdxEquiv hr n).1
    let k₀ := (rdIdxEquiv hr n).2
    let u_m : ℝ → EuclideanSpace ℝ (Fin r) := (Lp.memLp u).aestronglyMeasurable.mk u
    have hu_meas : Measurable u_m :=
      (Lp.memLp u).aestronglyMeasurable.stronglyMeasurable_mk.measurable
    have hu_ae : (u : ℝ → EuclideanSpace ℝ (Fin r)) =ᵐ[volume.restrict (Icc (0 : ℝ) 1)] u_m :=
      (Lp.memLp u).aestronglyMeasurable.ae_eq_mk
    have hf_meas : Measurable fun p : ℝ × unitInterval × EuclideanSpace ℝ (Fin r) ↦
        f i₀ p.1 p.2.1 p.2.2 := by
      have hfeq : (fun p : ℝ × unitInterval × EuclideanSpace ℝ (Fin r) ↦ f i₀ p.1 p.2.1 p.2.2) =
          fun p ↦ h i₀ p.1 p.2.1 p.2.2 + k i₀ p.1 p.2.1 (p.2.2.ofLp i₀) := by
        ext ⟨t, ξ, σ⟩; exact hd.2.2.2.2.2.2.2.2.2.2.2.2.2.1 i₀ t ξ σ
      rw [hfeq]
      have hk_arg : Measurable fun p : ℝ × unitInterval × EuclideanSpace ℝ (Fin r) ↦
          (p.1, p.2.1, p.2.2.ofLp i₀) :=
        measurable_fst.prodMk ((measurable_fst.comp measurable_snd).prodMk
          ((EuclideanSpace.proj i₀).continuous.measurable.comp
            (measurable_snd.comp measurable_snd)))
      exact (hd.2.2.2.2.2.2.1 i₀).add ((hd.2.2.2.2.2.2.2.1 i₀).comp hk_arg)
    have hprod_meas : Measurable fun p : ℝ × ℝ ↦
        f i₀ p.1 (Set.projIcc (0 : ℝ) 1 zero_le_one p.2) (u_m p.2) *
          dirichletSineMode k₀ (Set.projIcc (0 : ℝ) 1 zero_le_one p.2) := by
      have hproj_m : Measurable (Set.projIcc (0 : ℝ) 1 zero_le_one) :=
        (continuous_projIcc (a := (0 : ℝ)) (b := 1) (h := zero_le_one)).measurable
      have h1 : Measurable fun p : ℝ × ℝ ↦
          f i₀ p.1 (Set.projIcc (0 : ℝ) 1 zero_le_one p.2) (u_m p.2) :=
        hf_meas.comp (measurable_fst.prodMk
          ((hproj_m.comp measurable_snd).prodMk (hu_meas.comp measurable_snd)))
      have h2 : Measurable fun p : ℝ × ℝ ↦
          dirichletSineMode k₀ (Set.projIcc (0 : ℝ) 1 zero_le_one p.2) :=
        ((continuous_dirichletSineMode k₀).measurable.comp hproj_m).comp measurable_snd
      exact h1.mul h2
    refine measurable_inner_pos_ite hr n (fun t ↦ rdBridgeL2Drift f t u) _ hprod_meas
      (fun t ht ↦ ?_) (fun t ht ↦ by simp [rdBridgeL2Drift, ht])
    rw [rdDirichletBasis_apply, inner_rdEmbedL2_rdDirichletMode]
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_of_ae_restrict_of_subset Ioo_subset_Icc_self
        (rdBridgeL2Drift_ae_eq hdisp hlip ht u),
      ae_restrict_of_ae_restrict_of_subset Ioo_subset_Icc_self hu_ae] with ξ hξ hξu
    rw [hξ, rdL2DriftFun, hξu]

/-! #### Diagonal $L^2$ Multiplication Operators (`rdL2DiffOp`, `rdL2Diff`, `rdL2DiffInv`) -/

private def diagMulFun {r : ℕ} (a : Fin r → ℝ → ℝ) (v : RDL2Space r) (ξ : ℝ) :
    EuclideanSpace ℝ (Fin r) :=
  WithLp.toLp 2 fun i : Fin r ↦ a i ξ * (v ξ).ofLp i

private lemma norm_diagMulFun_le {r : ℕ} {a : Fin r → ℝ → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (ha_bdd : ∀ i ξ, |a i ξ| ≤ C) (v : RDL2Space r) (ξ : ℝ) :
    ‖diagMulFun a v ξ‖ ≤ C * ‖v ξ‖ := by
  refine le_of_pow_le_pow_left₀ two_ne_zero (mul_nonneg hC (norm_nonneg _)) ?_
  rw [PiLp.norm_sq_eq_of_L2, mul_pow, PiLp.norm_sq_eq_of_L2, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  simp only [diagMulFun, Real.norm_eq_abs, sq_abs, mul_pow]
  have hsq : a i ξ ^ 2 ≤ C ^ 2 := by
    simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (ha_bdd i ξ) 2
  exact mul_le_mul_of_nonneg_right hsq (sq_nonneg _)

private lemma memLp_diagMulFun {r : ℕ} {a : Fin r → ℝ → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (ha_meas : ∀ i, AEStronglyMeasurable (a i) (volume.restrict (Icc (0 : ℝ) 1)))
    (ha_bdd : ∀ i ξ, |a i ξ| ≤ C) (v : RDL2Space r) :
    MemLp (diagMulFun a v) 2 (volume.restrict (Icc (0 : ℝ) 1)) := by
  have hmeas_v : ∀ i, AEStronglyMeasurable (fun ξ ↦ (v ξ).ofLp i)
      (volume.restrict (Icc (0 : ℝ) 1)) := fun i ↦
    (EuclideanSpace.proj i).continuous.comp_aestronglyMeasurable (Lp.memLp v).aestronglyMeasurable
  have hmeas : AEStronglyMeasurable (diagMulFun a v) (volume.restrict (Icc (0 : ℝ) 1)) :=
    (PiLp.continuous_toLp 2 _).comp_aestronglyMeasurable
      (aestronglyMeasurable_pi_fin fun i ↦ (ha_meas i).mul (hmeas_v i))
  refine ((Lp.memLp v).norm.const_mul C).of_le hmeas (ae_of_all _ fun ξ ↦ ?_)
  exact (norm_diagMulFun_le hC ha_bdd v ξ).trans (le_abs_self _)

private def diagMulOp {r : ℕ} (a : Fin r → ℝ → ℝ) (C : ℝ) (hC : 0 ≤ C)
    (ha_meas : ∀ i, AEStronglyMeasurable (a i) (volume.restrict (Icc (0 : ℝ) 1)))
    (ha_bdd : ∀ i ξ, |a i ξ| ≤ C) : RDL2Space r →L[ℝ] RDL2Space r :=
  LinearMap.mkContinuous
    { toFun := fun v ↦ (memLp_diagMulFun hC ha_meas ha_bdd v).toLp (diagMulFun a v)
      map_add' := fun v w ↦ by
        rw [Lp.ext_iff]
        filter_upwards [(memLp_diagMulFun hC ha_meas ha_bdd (v + w)).coeFn_toLp,
          Lp.coeFn_add ((memLp_diagMulFun hC ha_meas ha_bdd v).toLp _)
            ((memLp_diagMulFun hC ha_meas ha_bdd w).toLp _),
          (memLp_diagMulFun hC ha_meas ha_bdd v).coeFn_toLp,
          (memLp_diagMulFun hC ha_meas ha_bdd w).coeFn_toLp,
          Lp.coeFn_add v w] with ξ hvw hadd hv hw hvw'
        rw [hvw, hadd, Pi.add_apply, hv, hw]
        ext i
        change a i ξ * ((v + w : RDL2Space r) ξ).ofLp i =
          a i ξ * (v ξ).ofLp i + a i ξ * (w ξ).ofLp i
        rw [hvw', Pi.add_apply, WithLp.ofLp_add, Pi.add_apply, mul_add]
      map_smul' := fun c v ↦ by
        rw [Lp.ext_iff]
        filter_upwards [(memLp_diagMulFun hC ha_meas ha_bdd (c • v)).coeFn_toLp,
          Lp.coeFn_smul c ((memLp_diagMulFun hC ha_meas ha_bdd v).toLp _),
          (memLp_diagMulFun hC ha_meas ha_bdd v).coeFn_toLp,
          Lp.coeFn_smul c v] with ξ hcv hsmul hv hcv'
        rw [hcv, RingHom.id_apply, hsmul, Pi.smul_apply, hv]
        ext i
        change a i ξ * ((c • v : RDL2Space r) ξ).ofLp i = c * (a i ξ * (v ξ).ofLp i)
        rw [hcv', Pi.smul_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
        ring }
    C (fun v ↦ norm_toLp_le_const_mul_norm (memLp_diagMulFun hC ha_meas ha_bdd v) hC
      (ae_of_all _ fun ξ ↦ norm_diagMulFun_le hC ha_bdd v ξ))

private lemma diagMulOp_ae_eq {r : ℕ} (a : Fin r → ℝ → ℝ) (C : ℝ) (hC : 0 ≤ C)
    (ha_meas : ∀ i, AEStronglyMeasurable (a i) (volume.restrict (Icc (0 : ℝ) 1)))
    (ha_bdd : ∀ i ξ, |a i ξ| ≤ C) (v : RDL2Space r) :
    (diagMulOp a C hC ha_meas ha_bdd v : ℝ → EuclideanSpace ℝ (Fin r)) =ᵐ[volume.restrict
      (Icc (0 : ℝ) 1)] diagMulFun a v :=
  (memLp_diagMulFun hC ha_meas ha_bdd v).coeFn_toLp

private lemma inner_diagMulOp_comm {r : ℕ} (a : Fin r → ℝ → ℝ) (C : ℝ) (hC : 0 ≤ C)
    (ha_meas : ∀ i, AEStronglyMeasurable (a i) (volume.restrict (Icc (0 : ℝ) 1)))
    (ha_bdd : ∀ i ξ, |a i ξ| ≤ C) (v w : RDL2Space r) :
    ⟪diagMulOp a C hC ha_meas ha_bdd v, w⟫_ℝ = ⟪v, diagMulOp a C hC ha_meas ha_bdd w⟫_ℝ := by
  rw [MeasureTheory.L2.inner_def, MeasureTheory.L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [diagMulOp_ae_eq a C hC ha_meas ha_bdd v,
    diagMulOp_ae_eq a C hC ha_meas ha_bdd w] with ξ hv hw
  rw [hv, hw, PiLp.inner_apply, PiLp.inner_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [diagMulFun, RCLike.inner_apply, conj_trivial]
  ring

private def rdL2DiffCond {r : ℕ} (g : Fin r → ℝ → unitInterval → EuclideanSpace ℝ (Fin r) → ℝ)
    (t : ℝ) : Prop :=
  0 < t ∧ ∃ C : ℝ, 0 ≤ C ∧
    (∀ i : Fin r, Continuous fun p : unitInterval × EuclideanSpace ℝ (Fin r) ↦ g i t p.1 p.2) ∧
    (∀ i ξ σ, |g i t ξ σ| ≤ C)

/-- Full $L^2$-to-$L^2$ diagonal multiplication diffusion operator `v ↦ g(t, ·, u) · v`,
vanishing when `t ≤ 0`. -/
def rdL2DiffOp {r : ℕ} (g : Fin r → ℝ → unitInterval → EuclideanSpace ℝ (Fin r) → ℝ)
    (t : ℝ) (u : RDL2Space r) : RDL2Space r →L[ℝ] RDL2Space r :=
  @dite _ (rdL2DiffCond g t) (Classical.propDecidable _)
    (fun h ↦
      have hC := Classical.choose_spec h.2
      diagMulOp (fun i ξ ↦ g i t (Set.projIcc (0 : ℝ) 1 zero_le_one ξ) (u ξ))
        (Classical.choose h.2) hC.1
        (fun i ↦ (hC.2.1 i).comp_aestronglyMeasurable
          ((continuous_projIcc (a := (0 : ℝ)) (b := 1)
            (h := zero_le_one)).aestronglyMeasurable.prodMk
            (Lp.memLp u).aestronglyMeasurable))
        (fun i _ ↦ hC.2.2 i _ _))
    (fun _ ↦ 0)

/-- Lifted diffusion operator `RDStateSpace r →L[ℝ] RDL2Space r` via `rdEmbedL2 r`. -/
def rdL2Diff {r : ℕ} (g : Fin r → ℝ → unitInterval → EuclideanSpace ℝ (Fin r) → ℝ)
    (t : ℝ) (u : RDL2Space r) : RDStateSpace r →L[ℝ] RDL2Space r :=
  (rdL2DiffOp g t u).comp (rdEmbedL2 r)

private def rdL2DiffInvCond {r : ℕ} (g : Fin r → ℝ → unitInterval → EuclideanSpace ℝ (Fin r) → ℝ)
    (t : ℝ) : Prop :=
  0 < t ∧ ∃ c : ℝ, 0 < c ∧
    (∀ i : Fin r, Continuous fun p : unitInterval × EuclideanSpace ℝ (Fin r) ↦ g i t p.1 p.2) ∧
    (∀ i ξ σ, c ≤ |g i t ξ σ|)

/-- Reciprocal $L^2$-to-$L^2$ diagonal multiplication operator `w ↦ w / g(t, ·, u)`,
vanishing when `t ≤ 0`. -/
def rdL2DiffInv {r : ℕ} (g : Fin r → ℝ → unitInterval → EuclideanSpace ℝ (Fin r) → ℝ)
    (t : ℝ) (u : RDL2Space r) : RDL2Space r →L[ℝ] RDL2Space r :=
  @dite _ (rdL2DiffInvCond g t) (Classical.propDecidable _)
    (fun h ↦
      have hc := Classical.choose_spec h.2
      diagMulOp (fun i ξ ↦ (g i t (Set.projIcc (0 : ℝ) 1 zero_le_one ξ) (u ξ))⁻¹)
        (Classical.choose h.2)⁻¹ (inv_nonneg.mpr hc.1.le)
        (fun i ↦
          have hcont_g := (hc.2.1 i).comp_aestronglyMeasurable
            ((continuous_projIcc (a := (0 : ℝ)) (b := 1)
              (h := zero_le_one)).aestronglyMeasurable.prodMk
              (Lp.memLp u).aestronglyMeasurable)
          (measurable_inv.comp_aemeasurable hcont_g.aemeasurable).aestronglyMeasurable)
        (fun i _ ↦ by
          rw [abs_inv]
          exact inv_anti₀ hc.1 (hc.2.2 i _ _)))
    (fun _ ↦ 0)

theorem rdL2DiffOp_ae_eq {r : ℕ}
    {f g h : Fin r → ℝ → unitInterval → EuclideanSpace ℝ (Fin r) → ℝ}
    {k : Fin r → ℝ → unitInterval → ℝ → ℝ} {C₂ C₃ C₄ : ℝ} {m : ℕ} {C₅ : ℝ}
    (hdisp : IsDissipativePolyRDCoeffs f g h k C₂ C₃ C₄ m C₅)
    {t : ℝ} (ht : 0 < t) (u v : RDL2Space r) :
    (rdL2DiffOp g t u v : ℝ → EuclideanSpace ℝ (Fin r)) =ᵐ[volume.restrict (Icc (0 : ℝ) 1)]
      fun ξ ↦ WithLp.toLp 2 fun i : Fin r ↦
        g i t (Set.projIcc (0 : ℝ) 1 zero_le_one ξ) (u ξ) * (v ξ).ofLp i := by
  have hd := isDissipativePolyRDCoeffs_iff.mp hdisp
  have hcond : rdL2DiffCond g t :=
    ⟨ht, C₂, hd.2.1.le, fun i ↦ hd.2.2.2.2.2.2.2.2.2.2.2.1 i t ht,
      fun i ξ σ ↦ hd.2.2.2.2.2.2.2.2.2.2.2.2.1 i t ξ σ ht⟩
  rw [rdL2DiffOp, dite_eq_left_of_eq_true (eq_true hcond)]
  exact diagMulOp_ae_eq _ _ _ _ _ v

theorem rdL2Diff_ae_eq {r : ℕ}
    {f g h : Fin r → ℝ → unitInterval → EuclideanSpace ℝ (Fin r) → ℝ}
    {k : Fin r → ℝ → unitInterval → ℝ → ℝ} {C₂ C₃ C₄ : ℝ} {m : ℕ} {C₅ : ℝ}
    (hdisp : IsDissipativePolyRDCoeffs f g h k C₂ C₃ C₄ m C₅)
    {t : ℝ} (ht : 0 < t) (u : RDL2Space r) (v : RDStateSpace r) :
    (rdL2Diff g t u v : ℝ → EuclideanSpace ℝ (Fin r)) =ᵐ[volume.restrict (Icc (0 : ℝ) 1)]
      fun ξ ↦ WithLp.toLp 2 fun i : Fin r ↦
        g i t (Set.projIcc (0 : ℝ) 1 zero_le_one ξ) (u ξ) *
          v.ofLp i (Set.projIcc (0 : ℝ) 1 zero_le_one ξ) := by
  filter_upwards [rdL2DiffOp_ae_eq hdisp ht u (rdEmbedL2 r v), rdEmbedL2_ae_eq r v] with ξ h1 h2
  rw [rdL2Diff, ContinuousLinearMap.comp_apply, h1]
  ext i
  change g i t (Set.projIcc 0 1 zero_le_one ξ) (u ξ) * ((rdEmbedL2 r v : ℝ → _) ξ).ofLp i = _
  rw [h2]

theorem norm_rdL2DiffOp_le {r : ℕ}
    {f g h : Fin r → ℝ → unitInterval → EuclideanSpace ℝ (Fin r) → ℝ}
    {k : Fin r → ℝ → unitInterval → ℝ → ℝ} {C₂ C₃ C₄ : ℝ} {m : ℕ} {C₅ : ℝ}
    (hdisp : IsDissipativePolyRDCoeffs f g h k C₂ C₃ C₄ m C₅)
    {t : ℝ} (ht : 0 < t) (u : RDL2Space r) :
    ‖rdL2DiffOp g t u‖ ≤ C₂ := by
  have hd := isDissipativePolyRDCoeffs_iff.mp hdisp
  refine ContinuousLinearMap.opNorm_le_bound _ hd.2.1.le fun v ↦ ?_
  have hae := rdL2DiffOp_ae_eq hdisp ht u v
  have hmem : MemLp (rdL2DiffOp g t u v : ℝ → EuclideanSpace ℝ (Fin r)) 2
      (volume.restrict (Icc (0 : ℝ) 1)) := Lp.memLp _
  have hnorm : ‖rdL2DiffOp g t u v‖ = ‖hmem.toLp _‖ := by rw [Lp.toLp_coeFn]
  rw [hnorm]
  refine norm_toLp_le_const_mul_norm hmem hd.2.1.le ?_
  filter_upwards [hae] with ξ hξ
  rw [hξ]
  exact norm_diagMulFun_le hd.2.1.le
    (fun i _ ↦ hd.2.2.2.2.2.2.2.2.2.2.2.2.1 i t _ _ ht) v ξ

theorem hasLinearGrowth_rdL2Diff {r : ℕ}
    {f g h : Fin r → ℝ → unitInterval → EuclideanSpace ℝ (Fin r) → ℝ}
    {k : Fin r → ℝ → unitInterval → ℝ → ℝ} {C₂ C₃ C₄ : ℝ} {m : ℕ} {C₅ : ℝ}
    (hdisp : IsDissipativePolyRDCoeffs f g h k C₂ C₃ C₄ m C₅) :
    HasLinearGrowth C₂ (rdL2Diff g) := by
  have hd := isDissipativePolyRDCoeffs_iff.mp hdisp
  rw [hasLinearGrowth_iff]
  refine ⟨hd.2.1, fun t ht u ↦ ?_⟩
  calc ‖rdL2Diff g t u‖ ≤ ‖rdL2DiffOp g t u‖ * ‖rdEmbedL2 r‖ :=
        ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ C₂ * 1 := mul_le_mul (norm_rdL2DiffOp_le hdisp ht u) (norm_rdEmbedL2_le r)
        (norm_nonneg _) hd.2.1.le
    _ = C₂ := mul_one C₂
    _ ≤ C₂ * (1 + ‖u‖) := by nlinarith [hd.2.1, norm_nonneg u]

theorem isGloballyLipschitzInState_rdL2Diff {r : ℕ}
    {f g h : Fin r → ℝ → unitInterval → EuclideanSpace ℝ (Fin r) → ℝ}
    {k : Fin r → ℝ → unitInterval → ℝ → ℝ} {C₂ C₃ C₄ : ℝ} {m : ℕ} {C₅ L : ℝ}
    (hdisp : IsDissipativePolyRDCoeffs f g h k C₂ C₃ C₄ m C₅)
    (hlip : IsGloballyLipschitzRDCoeffs f g L) :
    IsGloballyLipschitzInState L (rdL2Diff g) := by
  have hl := isGloballyLipschitzRDCoeffs_iff.mp hlip
  rw [isGloballyLipschitzInState_iff]
  refine ⟨hl.1, fun t ht u₁ u₂ ↦ ?_⟩
  refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hl.1 (norm_nonneg _)) fun v ↦ ?_
  have hmem : MemLp ((rdL2Diff g t u₁ - rdL2Diff g t u₂) v : ℝ → EuclideanSpace ℝ (Fin r)) 2
      (volume.restrict (Icc (0 : ℝ) 1)) := Lp.memLp _
  have hnorm : ‖(rdL2Diff g t u₁ - rdL2Diff g t u₂) v‖ = ‖hmem.toLp _‖ := by rw [Lp.toLp_coeFn]
  rw [hnorm, mul_assoc, mul_comm ‖u₁ - u₂‖ ‖v‖, ← mul_assoc]
  refine norm_toLp_le_const_mul_norm hmem (mul_nonneg hl.1 (norm_nonneg v)) ?_
  filter_upwards [Lp.coeFn_sub (rdL2Diff g t u₁ v) (rdL2Diff g t u₂ v),
    rdL2Diff_ae_eq hdisp ht u₁ v, rdL2Diff_ae_eq hdisp ht u₂ v, Lp.coeFn_sub u₁ u₂] with
    ξ hsub h1 h2 hu
  rw [sub_apply, hsub, Pi.sub_apply, h1, h2, hu, Pi.sub_apply]
  refine le_of_pow_le_pow_left₀ two_ne_zero
    (mul_nonneg (mul_nonneg hl.1 (norm_nonneg v)) (norm_nonneg _)) ?_
  rw [PiLp.norm_sq_eq_of_L2, mul_pow, mul_pow, PiLp.norm_sq_eq_of_L2, Finset.mul_sum,
    Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hgi := (hl.2 i t (Set.projIcc 0 1 zero_le_one ξ) (u₁ ξ) (u₂ ξ) ht).2
  have hvi : |v.ofLp i (Set.projIcc 0 1 zero_le_one ξ)| ≤ ‖v.ofLp i‖ :=
    ContinuousMap.norm_coe_le_norm (v.ofLp i) _
  have hdiff : ‖(WithLp.toLp 2 (fun j ↦ g j t (Set.projIcc 0 1 zero_le_one ξ) (u₁ ξ) *
      v.ofLp j (Set.projIcc 0 1 zero_le_one ξ)) -
    WithLp.toLp 2 (fun j ↦ g j t (Set.projIcc 0 1 zero_le_one ξ) (u₂ ξ) *
      v.ofLp j (Set.projIcc 0 1 zero_le_one ξ))).ofLp i‖ =
    |g i t (Set.projIcc 0 1 zero_le_one ξ) (u₁ ξ) -
      g i t (Set.projIcc 0 1 zero_le_one ξ) (u₂ ξ)| *
    |v.ofLp i (Set.projIcc 0 1 zero_le_one ξ)| := by
    rw [Real.norm_eq_abs, ← abs_mul]
    congr 1; simp only [WithLp.ofLp_sub, Pi.sub_apply]; ring
  rw [hdiff, mul_pow]
  have h1sq : |g i t (Set.projIcc 0 1 zero_le_one ξ) (u₁ ξ) -
      g i t (Set.projIcc 0 1 zero_le_one ξ) (u₂ ξ)| ^ 2 ≤ L ^ 2 * ‖u₁ ξ - u₂ ξ‖ ^ 2 := by
    simpa [mul_pow] using pow_le_pow_left₀ (abs_nonneg _) hgi 2
  have h2sq : |v.ofLp i (Set.projIcc 0 1 zero_le_one ξ)| ^ 2 ≤ ‖v.ofLp i‖ ^ 2 :=
    pow_le_pow_left₀ (abs_nonneg _) hvi 2
  calc |g i t (Set.projIcc 0 1 zero_le_one ξ) (u₁ ξ) -
          g i t (Set.projIcc 0 1 zero_le_one ξ) (u₂ ξ)| ^ 2 *
        |v.ofLp i (Set.projIcc 0 1 zero_le_one ξ)| ^ 2
      ≤ (L ^ 2 * ‖u₁ ξ - u₂ ξ‖ ^ 2) * ‖v.ofLp i‖ ^ 2 :=
        mul_le_mul h1sq h2sq (sq_nonneg _) (by positivity)
    _ = L ^ 2 * ‖v.ofLp i‖ ^ 2 * ‖u₁ ξ - u₂ ξ‖ ^ 2 := by ring

theorem isSymmetricOnBasis_rdL2Diff {r : ℕ} (hr : 0 < r)
    (g : Fin r → ℝ → unitInterval → EuclideanSpace ℝ (Fin r) → ℝ)
    (t : ℝ) (u : RDL2Space r) :
    IsSymmetricOnBasis (rdDirichletBasis hr) (rdDirichletMode hr) (rdL2Diff g t u) := by
  rw [isSymmetricOnBasis_iff]
  intro j k
  simp only [rdDirichletBasis_apply, rdL2Diff, ContinuousLinearMap.comp_apply]
  by_cases hcond : rdL2DiffCond g t
  · rw [rdL2DiffOp, dite_eq_left_of_eq_true (eq_true hcond)]
    exact inner_diagMulOp_comm _ _ _ _ _ _ _
  · rw [rdL2DiffOp, dite_eq_right_of_eq_false (eq_false hcond)]
    simp

theorem measurable_rdL2Diff_apply {r : ℕ} [MeasurableSpace (RDL2Space r)]
    [BorelSpace (RDL2Space r)]
    {f g h : Fin r → ℝ → unitInterval → EuclideanSpace ℝ (Fin r) → ℝ}
    {k : Fin r → ℝ → unitInterval → ℝ → ℝ} {C₂ C₃ C₄ : ℝ} {m : ℕ} {C₅ L : ℝ}
    (hdisp : IsDissipativePolyRDCoeffs f g h k C₂ C₃ C₄ m C₅)
    (hlip : IsGloballyLipschitzRDCoeffs f g L) (v : RDStateSpace r) :
    Measurable fun p : ℝ × RDL2Space r ↦ rdL2Diff g p.1 p.2 v := by
  have hd := isDissipativePolyRDCoeffs_iff.mp hdisp
  have hl := isGloballyLipschitzRDCoeffs_iff.mp hlip
  have hr : 0 < r := hd.1
  have := rdL2Space_secondCountable hr
  refine measurable_caratheodory_rdL2 hr (fun t u ↦ rdL2Diff g t u v)
    (fun t ht u ↦ by
      have hnc : ¬ rdL2DiffCond g t := fun hc ↦ ht hc.1
      simp [rdL2Diff, rdL2DiffOp, hnc]) ?_ fun u n ↦ ?_
  · intro t ht
    have hlip_t := (isGloballyLipschitzInState_iff.mp
      (isGloballyLipschitzInState_rdL2Diff hdisp hlip)).2 t ht
    have hL := hl.1
    refine Metric.continuous_iff.mpr fun u ε hε ↦ ?_
    refine ⟨ε / (L * ‖v‖ + 1), by positivity, fun u' hu' ↦ ?_⟩
    rw [dist_eq_norm] at hu' ⊢
    calc ‖rdL2Diff g t u' v - rdL2Diff g t u v‖
        = ‖(rdL2Diff g t u' - rdL2Diff g t u) v‖ := rfl
      _ ≤ ‖rdL2Diff g t u' - rdL2Diff g t u‖ * ‖v‖ := ContinuousLinearMap.le_opNorm _ v
      _ ≤ L * ‖u' - u‖ * ‖v‖ := mul_le_mul_of_nonneg_right (hlip_t u' u) (norm_nonneg v)
      _ ≤ (L * ‖v‖ + 1) * ‖u' - u‖ := by nlinarith [norm_nonneg (u' - u)]
      _ < (L * ‖v‖ + 1) * (ε / (L * ‖v‖ + 1)) := mul_lt_mul_of_pos_left hu' (by positivity)
      _ = ε := mul_div_cancel₀ ε (by positivity)
  · let i₀ := (rdIdxEquiv hr n).1
    let k₀ := (rdIdxEquiv hr n).2
    let u_m : ℝ → EuclideanSpace ℝ (Fin r) := (Lp.memLp u).aestronglyMeasurable.mk u
    have hu_meas : Measurable u_m :=
      (Lp.memLp u).aestronglyMeasurable.stronglyMeasurable_mk.measurable
    have hu_ae : (u : ℝ → EuclideanSpace ℝ (Fin r)) =ᵐ[volume.restrict (Icc (0 : ℝ) 1)] u_m :=
      (Lp.memLp u).aestronglyMeasurable.ae_eq_mk
    have hproj_m : Measurable (Set.projIcc (0 : ℝ) 1 zero_le_one) :=
      (continuous_projIcc (a := (0 : ℝ)) (b := 1) (h := zero_le_one)).measurable
    have hg_meas : Measurable fun p : ℝ × ℝ ↦
        g i₀ p.1 (Set.projIcc (0 : ℝ) 1 zero_le_one p.2) (u_m p.2) *
          v.ofLp i₀ (Set.projIcc (0 : ℝ) 1 zero_le_one p.2) *
          dirichletSineMode k₀ (Set.projIcc (0 : ℝ) 1 zero_le_one p.2) := by
      have harg : Measurable fun p : ℝ × ℝ ↦
          (p.1, Set.projIcc (0 : ℝ) 1 zero_le_one p.2, u_m p.2) :=
        measurable_fst.prodMk ((hproj_m.comp measurable_snd).prodMk (hu_meas.comp measurable_snd))
      have h1 := (hd.2.2.2.2.2.2.2.2.1 i₀).comp harg
      have h2 : Measurable fun p : ℝ × ℝ ↦
          v.ofLp i₀ (Set.projIcc (0 : ℝ) 1 zero_le_one p.2) :=
        ((v.ofLp i₀).continuous.measurable.comp hproj_m).comp measurable_snd
      have h3 : Measurable fun p : ℝ × ℝ ↦
          dirichletSineMode k₀ (Set.projIcc (0 : ℝ) 1 zero_le_one p.2) :=
        ((continuous_dirichletSineMode k₀).measurable.comp hproj_m).comp measurable_snd
      exact (h1.mul h2).mul h3
    refine measurable_inner_pos_ite hr n (fun t ↦ rdL2Diff g t u v) _ hg_meas (fun t ht ↦ ?_)
      (fun t ht ↦ by
        have hnc : ¬ rdL2DiffCond g t := fun hc ↦ ht hc.1
        simp [rdL2Diff, rdL2DiffOp, hnc])
    rw [rdDirichletBasis_apply, inner_rdEmbedL2_rdDirichletMode]
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_of_ae_restrict_of_subset Ioo_subset_Icc_self
        (rdL2Diff_ae_eq hdisp ht u v),
      ae_restrict_of_ae_restrict_of_subset Ioo_subset_Icc_self hu_ae] with ξ hξ hξu
    rw [hξ, hξu]

theorem rdL2DiffInv_ae_eq {r : ℕ}
    {f g h : Fin r → ℝ → unitInterval → EuclideanSpace ℝ (Fin r) → ℝ}
    {k : Fin r → ℝ → unitInterval → ℝ → ℝ} {C₂ C₃ C₄ : ℝ} {m : ℕ} {C₅ c₁ : ℝ}
    (hdisp : IsDissipativePolyRDCoeffs f g h k C₂ C₃ C₄ m C₅)
    (hc₁_pos : 0 < c₁) (hc₁ : ∀ i t ξ σ, 0 < t → c₁ ≤ |g i t ξ σ|)
    {t : ℝ} (ht : 0 < t) (u w : RDL2Space r) :
    (rdL2DiffInv g t u w : ℝ → EuclideanSpace ℝ (Fin r)) =ᵐ[volume.restrict (Icc (0 : ℝ) 1)]
      fun ξ ↦ WithLp.toLp 2 fun i : Fin r ↦
        (g i t (Set.projIcc (0 : ℝ) 1 zero_le_one ξ) (u ξ))⁻¹ * (w ξ).ofLp i := by
  have hd := isDissipativePolyRDCoeffs_iff.mp hdisp
  have hcond : rdL2DiffInvCond g t :=
    ⟨ht, c₁, hc₁_pos, fun i ↦ hd.2.2.2.2.2.2.2.2.2.2.2.1 i t ht,
      fun i ξ σ ↦ hc₁ i t ξ σ ht⟩
  rw [rdL2DiffInv, dite_eq_left_of_eq_true (eq_true hcond)]
  exact diagMulOp_ae_eq _ _ _ _ _ w

theorem norm_rdL2DiffInv_le {r : ℕ}
    {f g h : Fin r → ℝ → unitInterval → EuclideanSpace ℝ (Fin r) → ℝ}
    {k : Fin r → ℝ → unitInterval → ℝ → ℝ} {C₂ C₃ C₄ : ℝ} {m : ℕ} {C₅ c₁ : ℝ}
    (hdisp : IsDissipativePolyRDCoeffs f g h k C₂ C₃ C₄ m C₅)
    (hc₁_pos : 0 < c₁) (hc₁ : ∀ i t ξ σ, 0 < t → c₁ ≤ |g i t ξ σ|)
    {t : ℝ} (ht : 0 < t) (u : RDL2Space r) :
    ‖rdL2DiffInv g t u‖ ≤ c₁⁻¹ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (inv_nonneg.mpr hc₁_pos.le) fun w ↦ ?_
  have hae := rdL2DiffInv_ae_eq hdisp hc₁_pos hc₁ ht u w
  have hmem : MemLp (rdL2DiffInv g t u w : ℝ → EuclideanSpace ℝ (Fin r)) 2
      (volume.restrict (Icc (0 : ℝ) 1)) := Lp.memLp _
  have hnorm : ‖rdL2DiffInv g t u w‖ = ‖hmem.toLp _‖ := by rw [Lp.toLp_coeFn]
  rw [hnorm]
  refine norm_toLp_le_const_mul_norm hmem (inv_nonneg.mpr hc₁_pos.le) ?_
  filter_upwards [hae] with ξ hξ
  rw [hξ]
  exact norm_diagMulFun_le (a := fun i ξ ↦ (g i t (Set.projIcc (0 : ℝ) 1 zero_le_one ξ) (u ξ))⁻¹)
    (inv_nonneg.mpr hc₁_pos.le) (fun i ξ' ↦ by
      rw [abs_inv]; exact inv_anti₀ hc₁_pos (hc₁ i t _ _ ht)) w ξ

/-- Right invertibility of `rdL2Diff g` at every strict upper threshold `C_inv > c₁⁻¹`. -/
theorem isRightInvertibleDiffusion_rdL2Diff {r : ℕ}
    [MeasurableSpace (RDL2Space r)] [BorelSpace (RDL2Space r)]
    {f g h : Fin r → ℝ → unitInterval → EuclideanSpace ℝ (Fin r) → ℝ}
    {k : Fin r → ℝ → unitInterval → ℝ → ℝ} {C₂ C₃ C₄ : ℝ} {m : ℕ} {C₅ L c₁ C_inv : ℝ}
    (hdisp : IsDissipativePolyRDCoeffs f g h k C₂ C₃ C₄ m C₅)
    (hlip : IsGloballyLipschitzRDCoeffs f g L)
    (hc₁_pos : 0 < c₁) (hc₁ : ∀ i t ξ σ, 0 < t → c₁ ≤ |g i t ξ σ|)
    (hC_inv : c₁⁻¹ < C_inv) :
    IsRightInvertibleDiffusion (rdEmbedL2 r) (rdL2Diff g) C_inv := by
  have hd := isDissipativePolyRDCoeffs_iff.mp hdisp
  have hl := isGloballyLipschitzRDCoeffs_iff.mp hlip
  have hr : 0 < r := hd.1
  have := rdL2Space_secondCountable hr
  rw [isRightInvertibleDiffusion_iff]
  refine ⟨(inv_pos.mpr hc₁_pos).trans hC_inv, c₁⁻¹, rdL2DiffInv g, inv_pos.mpr hc₁_pos, hC_inv,
    ?_, fun t ht u ↦ ⟨norm_rdL2DiffInv_le hdisp hc₁_pos hc₁ ht u, ⊤,
      (rdL2DiffOp g t u).toLinearMap.comp (⊤ : Submodule ℝ (RDL2Space r)).subtype,
      fun v ↦ ⟨trivial, rfl⟩,
      fun w ↦ ⟨trivial, by
        rw [LinearMap.comp_apply, Submodule.coe_subtype, ContinuousLinearMap.coe_coe, Lp.ext_iff]
        filter_upwards [rdL2DiffOp_ae_eq hdisp ht u (rdL2DiffInv g t u w),
          rdL2DiffInv_ae_eq hdisp hc₁_pos hc₁ ht u w] with ξ h1 h2
        rw [h1]; ext i
        have hne : g i t (Set.projIcc 0 1 zero_le_one ξ) (u ξ) ≠ 0 :=
          abs_pos.mp (hc₁_pos.trans_le (hc₁ i t _ _ ht))
        change g i t (Set.projIcc 0 1 zero_le_one ξ) (u ξ) *
          ((rdL2DiffInv g t u w : ℝ → _) ξ).ofLp i = (w ξ).ofLp i
        rw [h2]
        exact mul_inv_cancel_left₀ hne ((w ξ).ofLp i)⟩,
      fun v w ↦ by
        simp only [LinearMap.comp_apply, Submodule.coe_subtype, ContinuousLinearMap.coe_coe]
        have hcond : rdL2DiffCond g t :=
          ⟨ht, C₂, hd.2.1.le, fun i ↦ hd.2.2.2.2.2.2.2.2.2.2.2.1 i t ht,
            fun i ξ σ ↦ hd.2.2.2.2.2.2.2.2.2.2.2.2.1 i t ξ σ ht⟩
        rw [rdL2DiffOp, dite_eq_left_of_eq_true (eq_true hcond)]
        exact inner_diagMulOp_comm _ _ _ _ _ _ _⟩⟩
  have hswap : (fun p : ℝ × RDL2Space r × RDL2Space r ↦ rdL2DiffInv g p.1 p.2.1 p.2.2) =
      Function.uncurry (fun (uw : RDL2Space r × RDL2Space r) (t : ℝ) ↦
        rdL2DiffInv g t uw.1 uw.2) ∘ Prod.swap := rfl
  rw [hswap]
  refine (measurable_uncurry_of_continuous_of_measurable ?_ ?_).comp measurable_swap
  · intro t
    by_cases ht : 0 < t
    · refine Metric.continuous_iff.mpr fun ⟨u, w⟩ ε hε ↦ ?_
      let b := rdDirichletBasis hr
      have htend_w : Tendsto
          (fun N : ℕ ↦ ∑ k ∈ Finset.range N, ⟪b k, w⟫_ℝ • b k) atTop (𝓝 w) := by
        have hs := b.hasSum_repr w
        have hcongr : (fun k : ℕ ↦ b.repr w k • b k) = (fun k : ℕ ↦ ⟪b k, w⟫_ℝ • b k) := by
          ext k; rw [b.repr_apply_apply]
        rw [hcongr] at hs
        exact hs.tendsto_sum_nat
      obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp htend_w (ε * c₁ / 6) (by positivity))
      let v₀ : RDStateSpace r := ∑ k ∈ Finset.range N, ⟪b k, w⟫_ℝ • rdDirichletMode hr k
      let w₀ : RDL2Space r := rdEmbedL2 r v₀
      have hw₀_eq : w₀ = ∑ k ∈ Finset.range N, ⟪b k, w⟫_ℝ • b k := by
        simp [w₀, v₀, map_sum, map_smul, b, rdDirichletBasis_apply]
      have hw_dist : ‖w - w₀‖ < ε * c₁ / 6 := by
        rw [← dist_eq_norm, dist_comm, hw₀_eq]; exact hN N le_rfl
      have hL := hl.1
      let C_u : ℝ := L * ‖v₀‖ / c₁ ^ 2 + 1
      have hCu_pos : 0 < C_u := by positivity
      let δ : ℝ := min (ε * c₁ / 6) (ε / (2 * C_u))
      refine ⟨δ, by positivity, fun ⟨u', w'⟩ hdist ↦ ?_⟩
      have hu'_lt : ‖u' - u‖ < ε / (2 * C_u) := by
        have h1 : dist u' u ≤ dist (u', w') (u, w) := le_max_left _ _
        rw [dist_eq_norm] at h1
        exact h1.trans_lt (hdist.trans_le (min_le_right _ _))
      have hw'_lt : ‖w' - w‖ < ε * c₁ / 6 := by
        have h2 : dist w' w ≤ dist (u', w') (u, w) := le_max_right _ _
        rw [dist_eq_norm] at h2
        exact h2.trans_lt (hdist.trans_le (min_le_left _ _))
      have hinv_u' := norm_rdL2DiffInv_le hdisp hc₁_pos hc₁ ht u'
      have hinv_u := norm_rdL2DiffInv_le hdisp hc₁_pos hc₁ ht u
      have hterm1 : ‖rdL2DiffInv g t u' (w' - w)‖ < ε / 6 := by
        calc ‖rdL2DiffInv g t u' (w' - w)‖
            ≤ ‖rdL2DiffInv g t u'‖ * ‖w' - w‖ := ContinuousLinearMap.le_opNorm _ _
          _ ≤ c₁⁻¹ * ‖w' - w‖ := mul_le_mul_of_nonneg_right hinv_u' (norm_nonneg _)
          _ < c₁⁻¹ * (ε * c₁ / 6) := mul_lt_mul_of_pos_left hw'_lt (inv_pos.mpr hc₁_pos)
          _ = ε / 6 := by field_simp [hc₁_pos.ne']
      have hterm2 : ‖rdL2DiffInv g t u' (w - w₀)‖ < ε / 6 := by
        calc ‖rdL2DiffInv g t u' (w - w₀)‖
            ≤ ‖rdL2DiffInv g t u'‖ * ‖w - w₀‖ := ContinuousLinearMap.le_opNorm _ _
          _ ≤ c₁⁻¹ * ‖w - w₀‖ := mul_le_mul_of_nonneg_right hinv_u' (norm_nonneg _)
          _ < c₁⁻¹ * (ε * c₁ / 6) := mul_lt_mul_of_pos_left hw_dist (inv_pos.mpr hc₁_pos)
          _ = ε / 6 := by field_simp [hc₁_pos.ne']
      have hterm3 : ‖rdL2DiffInv g t u (w - w₀)‖ < ε / 6 := by
        calc ‖rdL2DiffInv g t u (w - w₀)‖
            ≤ ‖rdL2DiffInv g t u‖ * ‖w - w₀‖ := ContinuousLinearMap.le_opNorm _ _
          _ ≤ c₁⁻¹ * ‖w - w₀‖ := mul_le_mul_of_nonneg_right hinv_u (norm_nonneg _)
          _ < c₁⁻¹ * (ε * c₁ / 6) := mul_lt_mul_of_pos_left hw_dist (inv_pos.mpr hc₁_pos)
          _ = ε / 6 := by field_simp [hc₁_pos.ne']
      have hterm4 : ‖rdL2DiffInv g t u' w₀ - rdL2DiffInv g t u w₀‖ < ε / 2 := by
        have hmem : MemLp
            ((rdL2DiffInv g t u' w₀ - rdL2DiffInv g t u w₀ : RDL2Space r) :
              ℝ → EuclideanSpace ℝ (Fin r)) 2 (volume.restrict (Icc (0 : ℝ) 1)) := Lp.memLp _
        have hnorm : ‖rdL2DiffInv g t u' w₀ - rdL2DiffInv g t u w₀‖ = ‖hmem.toLp _‖ := by
          rw [Lp.toLp_coeFn]
        have hlip_w₀ : ‖rdL2DiffInv g t u' w₀ - rdL2DiffInv g t u w₀‖ ≤
            (L * ‖v₀‖ / c₁ ^ 2) * ‖u' - u‖ := by
          rw [hnorm]
          refine norm_toLp_le_const_mul_norm hmem (by positivity) ?_
          filter_upwards [Lp.coeFn_sub (rdL2DiffInv g t u' w₀) (rdL2DiffInv g t u w₀),
            rdL2DiffInv_ae_eq hdisp hc₁_pos hc₁ ht u' w₀,
            rdL2DiffInv_ae_eq hdisp hc₁_pos hc₁ ht u w₀,
            rdEmbedL2_ae_eq r v₀, Lp.coeFn_sub u' u] with ξ hsub h1 h2 hv₀ hu
          rw [hsub, Pi.sub_apply, h1, h2, hu, Pi.sub_apply]
          refine le_of_pow_le_pow_left₀ two_ne_zero (by positivity) ?_
          rw [PiLp.norm_sq_eq_of_L2, mul_pow, div_pow, mul_pow, PiLp.norm_sq_eq_of_L2]
          have hfac : L ^ 2 * (∑ i : Fin r, ‖v₀.ofLp i‖ ^ 2) / (c₁ ^ 2) ^ 2 * ‖u' ξ - u ξ‖ ^ 2 =
              ∑ i : Fin r, (L / c₁ ^ 2 * ‖u' ξ - u ξ‖ * ‖v₀.ofLp i‖) ^ 2 := by
            rw [Finset.mul_sum, Finset.sum_div, Finset.sum_mul]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            ring
          rw [hfac]
          refine Finset.sum_le_sum fun i _ ↦ ?_
          have hgi := (hl.2 i t (Set.projIcc 0 1 zero_le_one ξ) (u' ξ) (u ξ) ht).2
          have hc1' := hc₁ i t (Set.projIcc 0 1 zero_le_one ξ) (u' ξ) ht
          have hc1 := hc₁ i t (Set.projIcc 0 1 zero_le_one ξ) (u ξ) ht
          have hne' : g i t (Set.projIcc 0 1 zero_le_one ξ) (u' ξ) ≠ 0 :=
            abs_pos.mp (hc₁_pos.trans_le hc1')
          have hne : g i t (Set.projIcc 0 1 zero_le_one ξ) (u ξ) ≠ 0 :=
            abs_pos.mp (hc₁_pos.trans_le hc1)
          have hinv_diff :
              |(g i t (Set.projIcc 0 1 zero_le_one ξ) (u' ξ))⁻¹ -
                (g i t (Set.projIcc 0 1 zero_le_one ξ) (u ξ))⁻¹| ≤
              L / c₁ ^ 2 * ‖u' ξ - u ξ‖ := by
            rw [inv_sub_inv hne' hne, abs_div, abs_mul, abs_sub_comm]
            have hden : c₁ ^ 2 ≤
                |g i t (Set.projIcc 0 1 zero_le_one ξ) (u' ξ)| *
                  |g i t (Set.projIcc 0 1 zero_le_one ξ) (u ξ)| := by
              rw [sq]; exact mul_le_mul hc1' hc1 hc₁_pos.le (abs_nonneg _)
            calc |g i t (Set.projIcc 0 1 zero_le_one ξ) (u' ξ) -
                    g i t (Set.projIcc 0 1 zero_le_one ξ) (u ξ)| /
                  (|g i t (Set.projIcc 0 1 zero_le_one ξ) (u' ξ)| *
                    |g i t (Set.projIcc 0 1 zero_le_one ξ) (u ξ)|)
                ≤ (L * ‖u' ξ - u ξ‖) / c₁ ^ 2 :=
                  div_le_div₀ (by positivity) hgi (by positivity) hden
              _ = L / c₁ ^ 2 * ‖u' ξ - u ξ‖ := by ring
          have hv₀i : |v₀.ofLp i (Set.projIcc 0 1 zero_le_one ξ)| ≤ ‖v₀.ofLp i‖ :=
            ContinuousMap.norm_coe_le_norm (v₀.ofLp i) _
          have hpt_eq : ‖(WithLp.toLp 2 (fun j ↦
              (g j t (Set.projIcc 0 1 zero_le_one ξ) (u' ξ))⁻¹ * (w₀ ξ).ofLp j) -
            WithLp.toLp 2 (fun j ↦
              (g j t (Set.projIcc 0 1 zero_le_one ξ) (u ξ))⁻¹ * (w₀ ξ).ofLp j)).ofLp i‖ =
              |(g i t (Set.projIcc 0 1 zero_le_one ξ) (u' ξ))⁻¹ -
                (g i t (Set.projIcc 0 1 zero_le_one ξ) (u ξ))⁻¹| *
              |v₀.ofLp i (Set.projIcc 0 1 zero_le_one ξ)| := by
            rw [Real.norm_eq_abs, ← abs_mul]
            congr 1; simp only [WithLp.ofLp_sub, Pi.sub_apply, w₀, hv₀]; ring
          rw [hpt_eq]
          refine pow_le_pow_left₀ (by positivity) ?_ 2
          exact mul_le_mul hinv_diff hv₀i (abs_nonneg _) (by positivity)
        calc ‖rdL2DiffInv g t u' w₀ - rdL2DiffInv g t u w₀‖
            ≤ (L * ‖v₀‖ / c₁ ^ 2) * ‖u' - u‖ := hlip_w₀
          _ ≤ C_u * ‖u' - u‖ := by dsimp [C_u]; nlinarith [norm_nonneg (u' - u)]
          _ < C_u * (ε / (2 * C_u)) := mul_lt_mul_of_pos_left hu'_lt hCu_pos
          _ = ε / 2 := by field_simp [hCu_pos.ne']
      rw [dist_eq_norm]
      have hdecomp : rdL2DiffInv g t u' w' - rdL2DiffInv g t u w =
          rdL2DiffInv g t u' (w' - w) + rdL2DiffInv g t u' (w - w₀) -
            rdL2DiffInv g t u (w - w₀) + (rdL2DiffInv g t u' w₀ - rdL2DiffInv g t u w₀) := by
        simp only [map_sub]; abel
      rw [hdecomp]
      have htri1 := norm_add_le
        (rdL2DiffInv g t u' (w' - w) + rdL2DiffInv g t u' (w - w₀) - rdL2DiffInv g t u (w - w₀))
        (rdL2DiffInv g t u' w₀ - rdL2DiffInv g t u w₀)
      have htri2 := norm_sub_le
        (rdL2DiffInv g t u' (w' - w) + rdL2DiffInv g t u' (w - w₀))
        (rdL2DiffInv g t u (w - w₀))
      have htri3 := norm_add_le (rdL2DiffInv g t u' (w' - w)) (rdL2DiffInv g t u' (w - w₀))
      linarith
    · have hzero : (fun uw : RDL2Space r × RDL2Space r ↦ rdL2DiffInv g t uw.1 uw.2) = 0 := by
        ext ⟨u, w⟩; have hnc : ¬ rdL2DiffInvCond g t := fun hc ↦ ht hc.1
        simp [rdL2DiffInv, hnc]
      rw [hzero]; exact continuous_const
  · intro ⟨u, w⟩
    refine measurable_rdL2_of_inner hr fun n ↦ ?_
    let i₀ := (rdIdxEquiv hr n).1
    let k₀ := (rdIdxEquiv hr n).2
    let u_m : ℝ → EuclideanSpace ℝ (Fin r) := (Lp.memLp u).aestronglyMeasurable.mk u
    let w_m : ℝ → EuclideanSpace ℝ (Fin r) := (Lp.memLp w).aestronglyMeasurable.mk w
    have hu_meas : Measurable u_m :=
      (Lp.memLp u).aestronglyMeasurable.stronglyMeasurable_mk.measurable
    have hw_meas : Measurable w_m :=
      (Lp.memLp w).aestronglyMeasurable.stronglyMeasurable_mk.measurable
    have hu_ae := (Lp.memLp u).aestronglyMeasurable.ae_eq_mk
    have hw_ae := (Lp.memLp w).aestronglyMeasurable.ae_eq_mk
    have hproj_m : Measurable (Set.projIcc (0 : ℝ) 1 zero_le_one) :=
      (continuous_projIcc (a := (0 : ℝ)) (b := 1) (h := zero_le_one)).measurable
    have hg_meas : Measurable fun p : ℝ × ℝ ↦
        (g i₀ p.1 (Set.projIcc (0 : ℝ) 1 zero_le_one p.2) (u_m p.2))⁻¹ *
          (w_m p.2).ofLp i₀ *
          dirichletSineMode k₀ (Set.projIcc (0 : ℝ) 1 zero_le_one p.2) := by
      have harg : Measurable fun p : ℝ × ℝ ↦
          (p.1, Set.projIcc (0 : ℝ) 1 zero_le_one p.2, u_m p.2) :=
        measurable_fst.prodMk ((hproj_m.comp measurable_snd).prodMk (hu_meas.comp measurable_snd))
      have h1 := ((hd.2.2.2.2.2.2.2.2.1 i₀).comp harg).inv
      have h2 : Measurable fun p : ℝ × ℝ ↦ (w_m p.2).ofLp i₀ :=
        ((EuclideanSpace.proj i₀).continuous.measurable.comp hw_meas).comp measurable_snd
      have h3 : Measurable fun p : ℝ × ℝ ↦
          dirichletSineMode k₀ (Set.projIcc (0 : ℝ) 1 zero_le_one p.2) :=
        ((continuous_dirichletSineMode k₀).measurable.comp hproj_m).comp measurable_snd
      exact (h1.mul h2).mul h3
    have hint_meas : Measurable fun t : ℝ ↦
        ∫ ξ in Ioo (0 : ℝ) 1,
          (g i₀ t (Set.projIcc (0 : ℝ) 1 zero_le_one ξ) (u_m ξ))⁻¹ *
            (w_m ξ).ofLp i₀ *
            dirichletSineMode k₀ (Set.projIcc (0 : ℝ) 1 zero_le_one ξ) :=
      (hg_meas.stronglyMeasurable.integral_prod_right').measurable
    have heq : (fun t : ℝ ↦ ⟪rdL2DiffInv g t u w, rdDirichletBasis hr n⟫_ℝ) =
        fun t : ℝ ↦ if 0 < t then
          ∫ ξ in Ioo (0 : ℝ) 1,
            (g i₀ t (Set.projIcc (0 : ℝ) 1 zero_le_one ξ) (u_m ξ))⁻¹ *
              (w_m ξ).ofLp i₀ *
              dirichletSineMode k₀ (Set.projIcc (0 : ℝ) 1 zero_le_one ξ)
        else 0 := by
      ext t
      by_cases ht : 0 < t
      · simp only [ht, ↓reduceIte, rdDirichletBasis_apply, inner_rdEmbedL2_rdDirichletMode]
        refine integral_congr_ae ?_
        filter_upwards [ae_restrict_of_ae_restrict_of_subset Ioo_subset_Icc_self
            (rdL2DiffInv_ae_eq hdisp hc₁_pos hc₁ ht u w),
          ae_restrict_of_ae_restrict_of_subset Ioo_subset_Icc_self hu_ae,
          ae_restrict_of_ae_restrict_of_subset Ioo_subset_Icc_self hw_ae] with ξ hξ hξu hξw
        rw [hξ, hξu, hξw]
      · have hnc : ¬ rdL2DiffInvCond g t := fun hc ↦ ht hc.1
        simp [ht, rdL2DiffInv, hnc]
    rw [heq]
    exact Measurable.ite measurableSet_Ioi hint_meas measurable_const

end LiftedCoefficients

end PaperLib.ProbabilityTheory
