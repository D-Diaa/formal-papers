/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.QuantumSpin.LatticePoisson
public import PaperLib.Analysis.QuantumSpin.ReflectionPositivity
public import PaperLib.Analysis.QuantumSpin.TorusLattice
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import PaperLib.Analysis.QuantumSpin.WalkReflection
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.MeasureTheory.Integral.RpowLaplace

/-!
# Continuum-Subordinated Euclidean Resolvent Lattice Kernels

Definition, summability, and reflection positivity of continuum-subordinated Euclidean lattice
resolvent kernels on $\mathbb{Z}^d$:

* `QuantumSpin.euclidResolventKernel`, `QuantumSpin.euclidIntegrand_integrableOn_and_le`,
  `QuantumSpin.summable_euclidResolventKernel`: heat-kernel-subordinated Euclidean resolvent
  interaction on $\mathbb{Z}^d$ and exponential tail summability for $m^2 > 0$.
* `QuantumSpin.EuclidTransIndex`, `QuantumSpin.EuclidIndex`, `QuantumSpin.euclidModeEnergy`,
  `QuantumSpin.euclidRate`, `QuantumSpin.euclidWeight`, `QuantumSpin.euclidFeature`:
  transverse Jacobi--Poisson Fourier mode weights, decay rates, and half-torus reflection features.
* `QuantumSpin.periodicCoupling_euclidResolvent_eq`,
  `QuantumSpin.isReflectionPositiveKernel_euclidResolvent`: exact spectral-Poisson factorization of
  the periodized resolvent kernel across a torus hyperplane cut and reflection positivity at every
  lattice scale $\ell$.
-/

@[expose] public section

noncomputable section

open Complex Filter MeasureTheory Set Topology
open scoped BigOperators ENNReal

namespace QuantumSpin

/-! ### Section 1: Continuum-Subordinated Euclidean Resolvent Kernel -/

/-- Continuum-subordinated Euclidean resolvent interaction kernel on `ℤ^d` with coupling `c`
and mass-squared parameter `m2`, guarded to vanish at `z = 0`. -/
def euclidResolventKernel (d : ℕ) (c m2 : ℝ) (z : Fin d → ℤ) : ℝ :=
  if z = 0 then 0
  else c * ∫ σ in Set.Ioi (0 : ℝ),
    σ ^ (-(d : ℝ) / 2) * Real.exp (-m2 * σ - (d : ℝ) / (2 * σ) * ∑ j : Fin d, (z j : ℝ) ^ 2)

@[simp]
theorem euclidResolventKernel_apply (d : ℕ) (c m2 : ℝ) (z : Fin d → ℤ) :
    euclidResolventKernel d c m2 z =
      if z = 0 then 0
      else c * ∫ σ in Set.Ioi (0 : ℝ),
        σ ^ (-(d : ℝ) / 2) *
          Real.exp (-m2 * σ - (d : ℝ) / (2 * σ) * ∑ j : Fin d, (z j : ℝ) ^ 2) :=
  rfl

/-- At the origin `z = 0`, `euclidResolventKernel d c m2` vanishes. -/
theorem euclidResolventKernel_zero (d : ℕ) (c m2 : ℝ) :
    euclidResolventKernel d c m2 0 = 0 := by
  simp

/-- Spatial inversion symmetry of `euclidResolventKernel`. -/
theorem euclidResolventKernel_neg (d : ℕ) (c m2 : ℝ) (z : Fin d → ℤ) :
    euclidResolventKernel d c m2 (-z) = euclidResolventKernel d c m2 z := by
  simp [euclidResolventKernel_apply, neg_eq_zero]

/-- Coordinate-hyperplane flip invariance of `euclidResolventKernel`. -/
theorem euclidResolventKernel_flip_invariant (d : ℕ) (c m2 : ℝ) (dir : Fin d)
    (z : Fin d → ℤ) :
    euclidResolventKernel d c m2 (Function.update z dir (-z dir)) =
      euclidResolventKernel d c m2 z := by
  simp only [euclidResolventKernel_apply, update_neg_eq_zero_iff dir z, sum_sq_update_neg dir z]

/-- Pointwise nonnegativity of `euclidResolventKernel d c m2` when `0 ≤ c`. -/
theorem euclidResolventKernel_nonneg {d : ℕ} {c : ℝ} (hc : 0 ≤ c) (m2 : ℝ) (z : Fin d → ℤ) :
    0 ≤ euclidResolventKernel d c m2 z := by
  rw [euclidResolventKernel_apply]
  split_ifs with hz
  · exact le_rfl
  · refine mul_nonneg hc (setIntegral_nonneg measurableSet_Ioi fun σ (hσ : 0 < σ) ↦ ?_)
    exact mul_nonneg (Real.rpow_pos_of_pos hσ _).le (Real.exp_pos _).le

/-- Integrability on `(0, ∞)` and exponential $\ell^1$ upper bound for the proper-time
integrand of `euclidResolventKernel` at nonzero lattice sites `z ≠ 0`. -/
theorem euclidIntegrand_integrableOn_and_le {d : ℕ} (hd : 0 < d) {m2 : ℝ} (hm2 : 0 < m2)
    {z : Fin d → ℤ} (hz : z ≠ 0) :
    IntegrableOn (fun σ : ℝ ↦ σ ^ (-(d : ℝ) / 2) *
        Real.exp (-m2 * σ - (d : ℝ) / (2 * σ) * ∑ j : Fin d, (z j : ℝ) ^ 2))
      (Ioi 0) volume ∧
      (∫ σ in Ioi (0 : ℝ), σ ^ (-(d : ℝ) / 2) *
          Real.exp (-m2 * σ - (d : ℝ) / (2 * σ) * ∑ j : Fin d, (z j : ℝ) ^ 2)) ≤
        ((4 : ℝ) ^ d * (d.factorial : ℝ) + 2 / m2) *
          Real.exp (-min (1 / 4) (Real.sqrt m2) * ∑ j : Fin d, ((z j).natAbs : ℝ)) := by
  let S : ℝ := ∑ j : Fin d, (z j : ℝ) ^ 2
  let L : ℝ := ∑ j : Fin d, ((z j).natAbs : ℝ)
  let A : ℝ := (d : ℝ) / 2 * S
  let β : ℝ := min (1 / 4) (Real.sqrt m2)
  have hL_ge1 : 1 ≤ L := by
    obtain ⟨j₀, hj₀⟩ := Function.ne_iff.mp hz
    have h1 : (1 : ℕ) ≤ (z j₀).natAbs := Int.natAbs_pos.mpr hj₀
    have hle : (z j₀).natAbs ≤ ∑ j : Fin d, (z j).natAbs :=
      Finset.single_le_sum (fun j _ ↦ Nat.zero_le (z j).natAbs) (Finset.mem_univ j₀)
    dsimp only [L]; rw [← Nat.cast_sum]
    exact_mod_cast h1.trans hle
  have hL_le_S : L ≤ S := Finset.sum_le_sum fun j _ ↦ natAbs_cast_le_sq (z j)
  have hd_ge1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hS_ge1 : 1 ≤ S := hL_ge1.trans hL_le_S
  have hA_ge_half : 1 / 2 ≤ A := by dsimp only [A]; nlinarith
  have hA_ge_half_L : L / 2 ≤ A := by dsimp only [A]; nlinarith
  have hcs : L ^ 2 ≤ (d : ℝ) * S := by simpa [L, S] using sq_sum_natAbs_le_mul_sum_sq z
  let f : ℝ → ℝ := fun σ ↦ σ ^ (-(d : ℝ) / 2) * Real.exp (-m2 * σ - (d : ℝ) / (2 * σ) * S)
  have hf_eq_A : ∀ σ : ℝ, (d : ℝ) / (2 * σ) * S = A / σ := fun σ ↦ by dsimp only [A]; ring
  have hf_cont : ContinuousOn f (Ioi 0) :=
    (continuousOn_id.rpow_const fun σ (hσ : 0 < σ) ↦ Or.inl hσ.ne').mul
      (((continuousOn_const.mul continuousOn_id).sub
        ((continuousOn_const.div (continuousOn_const.mul continuousOn_id)
          fun σ (hσ : 0 < σ) ↦ mul_ne_zero two_ne_zero hσ.ne').mul continuousOn_const)).rexp)
  let C₁ : ℝ := (4 : ℝ) ^ d * (d.factorial : ℝ)
  have hbd_Ioc : ∀ σ ∈ Ioc (0 : ℝ) 1, f σ ≤ C₁ * Real.exp (-β * L) := by
    intro σ ⟨hσ0, hσ1⟩
    have hpow_le : σ ^ (-(d : ℝ) / 2) ≤ (σ ^ d)⁻¹ := by
      have h1 : σ ^ (-(d : ℝ) / 2) ≤ σ ^ (-(d : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_ge hσ0 hσ1 (by linarith)
      rwa [Real.rpow_neg hσ0.le, Real.rpow_natCast] at h1
    have hfact := Real.pow_div_factorial_le_exp (x := 1 / (4 * σ)) (by positivity) d
    have hinv_le : (σ ^ d)⁻¹ * Real.exp (-(1 / (4 * σ))) ≤ C₁ := by
      have hexp_pos : 0 < Real.exp (-(1 / (4 * σ))) := Real.exp_pos _
      have hmul := mul_le_mul_of_nonneg_right hfact hexp_pos.le
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at hmul
      have hrew : (1 / (4 * σ)) ^ d / (d.factorial : ℝ) * Real.exp (-(1 / (4 * σ))) =
          ((σ ^ d)⁻¹ * Real.exp (-(1 / (4 * σ)))) / C₁ := by
        dsimp only [C₁]; rw [one_div, mul_inv, mul_pow, inv_pow]; ring
      rwa [hrew, div_le_one (by positivity : 0 < C₁)] at hmul
    have hexp_split : -m2 * σ - (d : ℝ) / (2 * σ) * S ≤ -(1 / (4 * σ)) + (-β * L) := by
      rw [hf_eq_A]
      have h1 : 1 / (4 * σ) ≤ A / (2 * σ) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
      have h2 : A / 2 ≤ A / (2 * σ) := by
        rw [div_le_div_iff₀ two_pos (by positivity)]; nlinarith [zero_le_one.trans hL_ge1]
      have hβ : β ≤ 1 / 4 := min_le_left _ _
      have h3 : β * L ≤ A / 2 := by nlinarith [zero_le_one.trans hL_ge1]
      have hsum : A / σ = A / (2 * σ) + A / (2 * σ) := by field_simp; ring
      linarith [mul_pos hm2 hσ0]
    calc f σ ≤ (σ ^ d)⁻¹ * Real.exp (-(1 / (4 * σ)) + (-β * L)) :=
          mul_le_mul hpow_le (Real.exp_le_exp.mpr hexp_split) (Real.exp_pos _).le (by positivity)
      _ = ((σ ^ d)⁻¹ * Real.exp (-(1 / (4 * σ)))) * Real.exp (-β * L) := by
          rw [Real.exp_add, mul_assoc]
      _ ≤ C₁ * Real.exp (-β * L) :=
          mul_le_mul_of_nonneg_right hinv_le (Real.exp_pos _).le
  have hIoc_int : IntegrableOn f (Ioc 0 1) volume := by
    refine Integrable.of_bound ((hf_cont.mono Ioc_subset_Ioi_self).aestronglyMeasurable
      measurableSet_Ioc) (C₁ * Real.exp (-β * L))
      ((ae_restrict_iff' measurableSet_Ioc).2 (Eventually.of_forall fun σ hσ ↦ ?_))
    have hf0 : 0 ≤ f σ := mul_nonneg (Real.rpow_pos_of_pos hσ.1 _).le (Real.exp_pos _).le
    rw [Real.norm_of_nonneg hf0]
    exact hbd_Ioc σ hσ
  have hbd_Ioi : ∀ σ ∈ Ioi (1 : ℝ),
      f σ ≤ Real.exp (-β * L) * Real.exp (-(m2 / 2 * σ)) := by
    intro σ (hσ1 : 1 < σ)
    have hσ0 : 0 < σ := zero_lt_one.trans hσ1
    have hpow_le : σ ^ (-(d : ℝ) / 2) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos hσ1.le (by linarith)
    have hamgm : Real.sqrt m2 * L ≤ m2 / 2 * σ + A / σ := by
      have hprod : (m2 / 2 * σ) * (A / σ) = m2 * (d : ℝ) * S / 4 := by
        dsimp only [A]; field_simp [hσ0.ne']; ring
      have hsq_ge : (Real.sqrt m2 * L) ^ 2 ≤ (m2 / 2 * σ + A / σ) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt hm2.le]
        have hdiff : 0 ≤ (m2 / 2 * σ - A / σ) ^ 2 := sq_nonneg _
        nlinarith [mul_le_mul_of_nonneg_left hcs hm2.le]
      exact le_of_sq_le_sq hsq_ge (by positivity)
    have hβ : β ≤ Real.sqrt m2 := min_le_right _ _
    have hexp_le : -m2 * σ - (d : ℝ) / (2 * σ) * S ≤ -β * L + -(m2 / 2 * σ) := by
      rw [hf_eq_A]
      have hβL : β * L ≤ Real.sqrt m2 * L := mul_le_mul_of_nonneg_right hβ (by linarith)
      linarith
    calc f σ ≤ 1 * Real.exp (-β * L + -(m2 / 2 * σ)) :=
          mul_le_mul hpow_le (Real.exp_le_exp.mpr hexp_le) (Real.exp_pos _).le zero_le_one
      _ = Real.exp (-β * L) * Real.exp (-(m2 / 2 * σ)) := by rw [one_mul, Real.exp_add]
  have hexp_int : IntegrableOn (fun σ : ℝ ↦ Real.exp (-(m2 / 2 * σ))) (Ioi 0) volume := by
    simpa using TauCeti.integrableOn_rpow_mul_exp_neg_mul_Ioi zero_lt_one (half_pos hm2)
  have hIoi1_int : IntegrableOn f (Ioi 1) volume := by
    refine ((hexp_int.mono_set (Ioi_subset_Ioi zero_le_one)).const_mul
      (Real.exp (-β * L))).mono'
      ((hf_cont.mono (Ioi_subset_Ioi zero_le_one)).aestronglyMeasurable measurableSet_Ioi)
      ((ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun σ hσ ↦ ?_))
    have hf0 : 0 ≤ f σ :=
      mul_nonneg (Real.rpow_pos_of_pos (zero_lt_one.trans hσ) _).le (Real.exp_pos _).le
    rw [Real.norm_of_nonneg hf0]
    exact hbd_Ioi σ hσ
  have hf_int : IntegrableOn f (Ioi 0) volume := by
    rw [← Ioc_union_Ioi_eq_Ioi (zero_le_one : (0 : ℝ) ≤ 1)]
    exact hIoc_int.union hIoi1_int
  refine ⟨hf_int, ?_⟩
  have hsplit : ∫ σ in Ioi (0 : ℝ), f σ =
      (∫ σ in Ioc (0 : ℝ) 1, f σ) + ∫ σ in Ioi (1 : ℝ), f σ := by
    rw [← Ioc_union_Ioi_eq_Ioi (zero_le_one : (0 : ℝ) ≤ 1),
      setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi hIoc_int hIoi1_int]
  have hint1 : ∫ σ in Ioc (0 : ℝ) 1, f σ ≤ C₁ * Real.exp (-β * L) := by
    have hle := setIntegral_mono_on hIoc_int (integrableOn_const (hs := measure_Ioc_lt_top.ne))
      measurableSet_Ioc hbd_Ioc
    simpa [Real.volume_real_Ioc_of_le zero_le_one] using hle
  have hint2 : ∫ σ in Ioi (1 : ℝ), f σ ≤ (2 / m2) * Real.exp (-β * L) := by
    have hle1 := setIntegral_mono_on hIoi1_int
      ((hexp_int.mono_set (Ioi_subset_Ioi zero_le_one)).const_mul (Real.exp (-β * L)))
      measurableSet_Ioi hbd_Ioi
    have hle2 : ∫ σ in Ioi (1 : ℝ), Real.exp (-β * L) * Real.exp (-(m2 / 2 * σ)) ≤
        ∫ σ in Ioi (0 : ℝ), Real.exp (-β * L) * Real.exp (-(m2 / 2 * σ)) :=
      setIntegral_mono_set (hexp_int.const_mul (Real.exp (-β * L)))
        (Eventually.of_forall fun _ ↦ by positivity)
        (Eventually.of_forall fun _ h ↦ zero_lt_one.trans h)
    have heval : ∫ σ in Ioi (0 : ℝ), Real.exp (-β * L) * Real.exp (-(m2 / 2 * σ)) =
        (2 / m2) * Real.exp (-β * L) := by
      rw [integral_const_mul]
      have h := Real.integral_rpow_mul_exp_neg_mul_Ioi zero_lt_one (half_pos hm2)
      simp only [sub_self, Real.rpow_zero, one_mul, Real.rpow_one, Real.Gamma_one, mul_one] at h
      rw [h]; field_simp [hm2.ne']
    exact (hle1.trans hle2).trans_eq heval
  rw [hsplit]; linarith

/-- Summability of `euclidResolventKernel d c m2` for `0 ≤ c` and `0 < m2`. -/
theorem summable_euclidResolventKernel {d : ℕ} {c m2 : ℝ} (hc : 0 ≤ c) (hm2 : 0 < m2) :
    Summable (euclidResolventKernel d c m2) := by
  rcases eq_or_ne d 0 with rfl | hd0
  · exact Summable.of_finite
  have hd : 0 < d := Nat.pos_of_ne_zero hd0
  let C : ℝ := c * ((4 : ℝ) ^ d * (d.factorial : ℝ) + 2 / m2)
  let β : ℝ := min (1 / 4) (Real.sqrt m2)
  have hβ : 0 < β := lt_min (by norm_num) (Real.sqrt_pos.mpr hm2)
  have hC : 0 ≤ C := by positivity
  have hyuk : Summable (yukawaKernel d C β) :=
    (isReflectionPositiveKernel_yukawa (ℓ := 0) hC hβ).summable
  refine Summable.of_nonneg_of_le (fun z ↦ euclidResolventKernel_nonneg hc m2 z)
    (fun z ↦ ?_) hyuk
  by_cases hz : z = 0
  · subst hz
    rw [euclidResolventKernel_zero, yukawaKernel_apply]
    positivity
  · rw [euclidResolventKernel_apply, ite_eq_right_iff.mpr (fun h ↦ absurd h hz),
      yukawaKernel_apply]
    exact (mul_le_mul_of_nonneg_left (euclidIntegrand_integrableOn_and_le hd hm2 hz).2 hc).trans_eq
      (mul_assoc _ _ _).symm

/-! ### Section 2: Transverse Poisson Modes, Weights, and Reflection Positivity -/

/-- Transverse Fourier mode index perpendicular to coordinate `dir : Fin d`. -/
abbrev EuclidTransIndex (d : ℕ) (dir : Fin d) :=
  { j : Fin d // j ≠ dir } → ℤ × Bool

/-- Full reflection-positivity mode index `(q, s)` combining transverse modes `q` and a binary
half-torus branch `s : Bool`. -/
abbrev EuclidIndex (d : ℕ) (dir : Fin d) :=
  EuclidTransIndex d dir × Bool

/-- Effective mass-squared energy `m2 + ∑_{j ≠ dir} π² q_j² / (2 d m²)` of transverse mode
`q : EuclidTransIndex d dir`. -/
def euclidModeEnergy {d : ℕ} (m : ℕ) (m2 : ℝ) (dir : Fin d)
    (q : EuclidTransIndex d dir) : ℝ :=
  m2 + ∑ j : { j : Fin d // j ≠ dir },
    Real.pi ^ 2 * ((q j).1 : ℝ) ^ 2 / (2 * (d : ℝ) * (m : ℝ) ^ 2)

/-- Definitional equation for `euclidModeEnergy`. -/
theorem euclidModeEnergy_def {d : ℕ} (m : ℕ) (m2 : ℝ) (dir : Fin d)
    (q : EuclidTransIndex d dir) :
    euclidModeEnergy m m2 dir q =
      m2 + ∑ j : { j : Fin d // j ≠ dir },
        Real.pi ^ 2 * ((q j).1 : ℝ) ^ 2 / (2 * (d : ℝ) * (m : ℝ) ^ 2) :=
  rfl

/-- Longitudinal exponential decay rate `√(2 d · euclidModeEnergy m m2 dir q)` of mode `q`. -/
def euclidRate {d : ℕ} (m : ℕ) (m2 : ℝ) (dir : Fin d)
    (q : EuclidTransIndex d dir) : ℝ :=
  Real.sqrt (2 * (d : ℝ) * euclidModeEnergy m m2 dir q)

/-- Definitional equation for `euclidRate`. -/
theorem euclidRate_def {d : ℕ} (m : ℕ) (m2 : ℝ) (dir : Fin d)
    (q : EuclidTransIndex d dir) :
    euclidRate m m2 dir q = Real.sqrt (2 * (d : ℝ) * euclidModeEnergy m m2 dir q) :=
  rfl

/-- Spectral weight of mode `i : EuclidIndex d dir` in the periodized Euclidean resolvent kernel
on a `2 * m` torus. -/
def euclidWeight {d : ℕ} (m : ℕ) (m2 : ℝ) (dir : Fin d)
    (i : EuclidIndex d dir) : ℝ :=
  Real.sqrt (Real.pi / euclidModeEnergy m m2 dir i.1) *
    (Real.sqrt (2 * Real.pi / (d : ℝ)) / (2 * (m : ℝ))) ^ (d - 1) *
    (Real.exp (-euclidRate m m2 dir i.1) /
      (1 - Real.exp (-2 * (m : ℝ) * euclidRate m m2 dir i.1)))

/-- Definitional equation for `euclidWeight`. -/
theorem euclidWeight_def {d : ℕ} (m : ℕ) (m2 : ℝ) (dir : Fin d)
    (i : EuclidIndex d dir) :
    euclidWeight m m2 dir i =
      Real.sqrt (Real.pi / euclidModeEnergy m m2 dir i.1) *
        (Real.sqrt (2 * Real.pi / (d : ℝ)) / (2 * (m : ℝ))) ^ (d - 1) *
        (Real.exp (-euclidRate m m2 dir i.1) /
          (1 - Real.exp (-2 * (m : ℝ) * euclidRate m m2 dir i.1))) :=
  rfl

/-- Half-torus reflection feature function on `TorusHalf d m dir cut` associated with mode
`i : EuclidIndex d dir`. -/
def euclidFeature {d : ℕ} (m : ℕ) (m2 : ℝ) (dir : Fin d) (cut : Fin m)
    (i : EuclidIndex d dir) (x : TorusHalf d m dir cut) : ℝ :=
  (if i.2 then Real.exp (-euclidRate m m2 dir i.1 * (torusHalfCoord dir cut x.1 : ℝ))
    else Real.exp (-euclidRate m m2 dir i.1 * ((m - 1 - torusHalfCoord dir cut x.1 : ℕ) : ℝ))) *
    ∏ j : { j : Fin d // j ≠ dir }, gaussTrigMode (2 * (m : ℝ)) (i.1 j) (x.1 j.1 : ℝ)

/-- Definitional equation for `euclidFeature`. -/
theorem euclidFeature_def {d : ℕ} (m : ℕ) (m2 : ℝ) (dir : Fin d) (cut : Fin m)
    (i : EuclidIndex d dir) (x : TorusHalf d m dir cut) :
    euclidFeature m m2 dir cut i x =
      (if i.2 then Real.exp (-euclidRate m m2 dir i.1 * (torusHalfCoord dir cut x.1 : ℝ))
        else Real.exp
          (-euclidRate m m2 dir i.1 * ((m - 1 - torusHalfCoord dir cut x.1 : ℕ) : ℝ))) *
        ∏ j : { j : Fin d // j ≠ dir }, gaussTrigMode (2 * (m : ℝ)) (i.1 j) (x.1 j.1 : ℝ) :=
  rfl

/-- Lower bound `m2 ≤ euclidModeEnergy m m2 dir q`. -/
theorem euclidModeEnergy_ge {d : ℕ} (m : ℕ) (m2 : ℝ) (dir : Fin d)
    (q : EuclidTransIndex d dir) :
    m2 ≤ euclidModeEnergy m m2 dir q :=
  le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦ by positivity)

/-- Lower bound on `euclidRate m m2 dir q` linear in the transverse $\ell^1$ frequency sum. -/
theorem le_euclidRate {d m : ℕ} (hd : 0 < d) (hm : 0 < m) {m2 : ℝ} (hm2 : 0 < m2)
    (dir : Fin d) (q : EuclidTransIndex d dir) :
    Real.sqrt (2 * (d : ℝ) * m2) / 2 +
        (Real.pi / (2 * Real.sqrt (d : ℝ) * (m : ℝ))) *
          ∑ j : { j : Fin d // j ≠ dir }, (((q j).1).natAbs : ℝ) ≤
      euclidRate m m2 dir q := by
  let Lq : ℝ := ∑ j : { j : Fin d // j ≠ dir }, (((q j).1).natAbs : ℝ)
  have hcard : (Fintype.card { j : Fin d // j ≠ dir } : ℝ) ≤ (d : ℝ) := by
    have hc : Fintype.card { j : Fin d // j ≠ dir } = d - 1 := by
      rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_unique]
    rw [hc]; exact_mod_cast Nat.sub_le d 1
  have hcs : Lq ^ 2 ≤ (d : ℝ) * ∑ j : { j : Fin d // j ≠ dir }, ((q j).1 : ℝ) ^ 2 :=
    (sq_sum_natAbs_le_mul_sum_sq fun j : { j : Fin d // j ≠ dir } ↦ (q j).1).trans
      (mul_le_mul_of_nonneg_right hcard (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
  let X : ℝ := 2 * (d : ℝ) * m2
  let Y : ℝ := (Real.pi / (Real.sqrt (d : ℝ) * (m : ℝ)) * Lq) ^ 2
  have hXY_le : X + Y ≤ 2 * (d : ℝ) * euclidModeEnergy m m2 dir q := by
    dsimp only [X, Y, euclidModeEnergy]
    rw [mul_add]
    have hY_le : (Real.pi / (Real.sqrt (d : ℝ) * (m : ℝ)) * Lq) ^ 2 ≤
        2 * (d : ℝ) * ∑ j : { j : Fin d // j ≠ dir },
          Real.pi ^ 2 * ((q j).1 : ℝ) ^ 2 / (2 * (d : ℝ) * (m : ℝ) ^ 2) := by
      have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
      have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
      have h1 : (Real.pi / (Real.sqrt (d : ℝ) * (m : ℝ)) * Lq) ^ 2 =
          (Real.pi ^ 2 / ((d : ℝ) * (m : ℝ) ^ 2)) * Lq ^ 2 := by
        rw [mul_pow, div_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg d)]
      have h2 : 2 * (d : ℝ) * (∑ j : { j : Fin d // j ≠ dir },
          Real.pi ^ 2 * ((q j).1 : ℝ) ^ 2 / (2 * (d : ℝ) * (m : ℝ) ^ 2)) =
          (Real.pi ^ 2 / (m : ℝ) ^ 2) * ∑ j : { j : Fin d // j ≠ dir }, ((q j).1 : ℝ) ^ 2 := by
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        field_simp
      rw [h1, h2]
      calc (Real.pi ^ 2 / ((d : ℝ) * (m : ℝ) ^ 2)) * Lq ^ 2
          ≤ (Real.pi ^ 2 / ((d : ℝ) * (m : ℝ) ^ 2)) *
              ((d : ℝ) * ∑ j : { j : Fin d // j ≠ dir }, ((q j).1 : ℝ) ^ 2) :=
            mul_le_mul_of_nonneg_left hcs (by positivity)
        _ = (Real.pi ^ 2 / (m : ℝ) ^ 2) * ∑ j : { j : Fin d // j ≠ dir }, ((q j).1 : ℝ) ^ 2 := by
            field_simp
    linarith
  have hhalf_sq : (Real.sqrt X / 2 + Real.sqrt Y / 2) ^ 2 ≤ X + Y := by
    have hX0 : 0 ≤ X := by dsimp only [X]; positivity
    have hY0 : 0 ≤ Y := by dsimp only [Y]; positivity
    have hdiff : 0 ≤ (Real.sqrt X - Real.sqrt Y) ^ 2 := sq_nonneg _
    nlinarith [Real.sq_sqrt hX0, Real.sq_sqrt hY0]
  have hsqrt_Y : Real.sqrt Y / 2 =
      (Real.pi / (2 * Real.sqrt (d : ℝ) * (m : ℝ))) * Lq := by
    dsimp only [Y]
    have hnn : 0 ≤ Real.pi / (Real.sqrt (d : ℝ) * (m : ℝ)) * Lq :=
      mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _)
    rw [Real.sqrt_sq hnn]; ring
  rw [← hsqrt_Y]
  exact Real.le_sqrt_of_sq_le (hhalf_sq.trans hXY_le)

/-- Exponential $\ell^1$ summability over `EuclidTransIndex d dir` for any `γ > 0`. -/
theorem summable_exp_neg_trans_natAbs {d : ℕ} (dir : Fin d) {γ : ℝ} (hγ : 0 < γ) :
    Summable (fun q : EuclidTransIndex d dir ↦
      Real.exp (-γ * ∑ j : { j : Fin d // j ≠ dir }, (((q j).1).natAbs : ℝ))) := by
  have h1D : Summable (fun p : ℤ × Bool ↦ ‖Real.exp (-γ * (p.1.natAbs : ℝ))‖) := by
    simp_rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    refine (summable_prod_of_nonneg fun _ ↦ (Real.exp_pos _).le).2
      ⟨fun _ ↦ Summable.of_finite, ?_⟩
    simpa [tsum_fintype] using (summable_exp_neg_mul_natAbs hγ).mul_left 2
  have hprod := (tsum_fintype_prod
    (fun (_ : { j : Fin d // j ≠ dir }) (p : ℤ × Bool) ↦ Real.exp (-γ * (p.1.natAbs : ℝ)))
    (fun _ ↦ h1D)).1
  refine hprod.congr fun q ↦ ?_
  rw [Real.norm_of_nonneg (Finset.prod_nonneg fun _ _ ↦ (Real.exp_pos _).le),
    ← Real.exp_sum, Finset.mul_sum]

/-- Strict positivity of `euclidWeight m m2 dir i` for `0 < d`, `0 < m`, and `0 < m2`. -/
theorem euclidWeight_pos {d m : ℕ} (hd : 0 < d) (hm : 0 < m) {m2 : ℝ} (hm2 : 0 < m2)
    (dir : Fin d) (i : EuclidIndex d dir) :
    0 < euclidWeight m m2 dir i := by
  have hB : 0 < euclidModeEnergy m m2 dir i.1 := hm2.trans_le (euclidModeEnergy_ge m m2 dir i.1)
  have hβ : 0 < euclidRate m m2 dir i.1 := by
    dsimp only [euclidRate]; exact Real.sqrt_pos.mpr (by positivity)
  have hmR : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hden : 0 < 1 - Real.exp (-2 * (m : ℝ) * euclidRate m m2 dir i.1) :=
    sub_pos.mpr (Real.exp_lt_one_iff.2 (by nlinarith))
  have hpi : 0 < Real.pi := Real.pi_pos
  dsimp only [euclidWeight]
  positivity

/-- Elementary inequality `exp (-β) / (1 - exp (-2 * m * β)) ≤ (2 / β) * exp (-β / 2)` for
`m ≥ 1` and `β > 0`. -/
theorem exp_div_one_sub_exp_le {m : ℕ} (hm : 0 < m) {β : ℝ} (hβ : 0 < β) :
    Real.exp (-β) / (1 - Real.exp (-2 * (m : ℝ) * β)) ≤ (2 / β) * Real.exp (-β / 2) := by
  have hu1 := Real.add_one_le_exp (β / 2)
  have hu2 : Real.exp (-(β / 2)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have hsinh : β / 2 ≤ Real.exp (β / 2) - Real.exp (-(β / 2)) := by linarith
  have hmul : (β / 2) * Real.exp (-(β / 2)) ≤ 1 - Real.exp (-β) := by
    have h := mul_le_mul_of_nonneg_right hsinh (Real.exp_pos (-(β / 2))).le
    rwa [sub_mul, ← Real.exp_add, add_neg_cancel, Real.exp_zero, ← Real.exp_add,
      show -(β / 2) + -(β / 2) = -β by ring] at h
  have hm1 : (1 : ℝ) ≤ 2 * (m : ℝ) := by exact_mod_cast (by omega : 1 ≤ 2 * m)
  have hden_ge : 1 - Real.exp (-β) ≤ 1 - Real.exp (-2 * (m : ℝ) * β) :=
    sub_le_sub_left (Real.exp_le_exp.mpr (by nlinarith)) 1
  have hden_pos : 0 < 1 - Real.exp (-2 * (m : ℝ) * β) :=
    sub_pos.mpr (Real.exp_lt_one_iff.2 (by nlinarith))
  have hle := hmul.trans hden_ge
  rw [div_le_iff₀ hden_pos]
  have hmul2 := mul_le_mul_of_nonneg_left hle (by positivity : 0 ≤ (2 / β) * Real.exp (-β / 2))
  calc Real.exp (-β)
      = (2 / β) * Real.exp (-β / 2) * ((β / 2) * Real.exp (-(β / 2))) := by
        have hexp : Real.exp (-β / 2) * Real.exp (-(β / 2)) = Real.exp (-β) := by
          rw [← Real.exp_add]; congr 1; ring
        calc Real.exp (-β)
            = ((2 / β) * (β / 2)) * (Real.exp (-β / 2) * Real.exp (-(β / 2))) := by
              rw [hexp]; field_simp [hβ.ne']
          _ = (2 / β) * Real.exp (-β / 2) * ((β / 2) * Real.exp (-(β / 2))) := by ring
    _ ≤ (2 / β) * Real.exp (-β / 2) * (1 - Real.exp (-2 * (m : ℝ) * β)) := hmul2

/-- Summability of the mode weights `euclidWeight m m2 dir` over `EuclidIndex d dir` for `0 < d`,
`0 < m`, and `0 < m2`. -/
theorem summable_euclidWeight {d m : ℕ} (hd : 0 < d) (hm : 0 < m) {m2 : ℝ} (hm2 : 0 < m2)
    (dir : Fin d) :
    Summable (euclidWeight m m2 dir) := by
  let γ : ℝ := Real.pi / (4 * Real.sqrt (d : ℝ) * (m : ℝ))
  have hγ : 0 < γ := by positivity
  let C₀ : ℝ := Real.sqrt (Real.pi / m2) *
    (Real.sqrt (2 * Real.pi / (d : ℝ)) / (2 * (m : ℝ))) ^ (d - 1) *
    (2 / Real.sqrt (2 * (d : ℝ) * m2))
  have htrans := summable_exp_neg_trans_natAbs dir hγ
  have hdom : Summable (fun i : EuclidIndex d dir ↦
      C₀ * Real.exp (-γ * ∑ j : { j : Fin d // j ≠ dir }, (((i.1 j).1).natAbs : ℝ))) := by
    refine (summable_prod_of_nonneg fun _ ↦ by positivity).2 ⟨fun _ ↦ Summable.of_finite, ?_⟩
    simpa [tsum_fintype] using (htrans.mul_left C₀).mul_left 2
  refine Summable.of_nonneg_of_le
    (fun i ↦ (euclidWeight_pos hd hm hm2 dir i).le) (fun i ↦ ?_) hdom
  have hB : m2 ≤ euclidModeEnergy m m2 dir i.1 := euclidModeEnergy_ge m m2 dir i.1
  have hβ_ge : Real.sqrt (2 * (d : ℝ) * m2) ≤ euclidRate m m2 dir i.1 :=
    Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hB (by positivity))
  have hβ_pos : 0 < euclidRate m m2 dir i.1 :=
    (Real.sqrt_pos.mpr (by positivity)).trans_le hβ_ge
  have h1 : Real.sqrt (Real.pi / euclidModeEnergy m m2 dir i.1) ≤ Real.sqrt (Real.pi / m2) :=
    Real.sqrt_le_sqrt (div_le_div_of_nonneg_left Real.pi_pos.le hm2 hB)
  have h2 : (2 / euclidRate m m2 dir i.1) ≤ 2 / Real.sqrt (2 * (d : ℝ) * m2) :=
    div_le_div_of_nonneg_left zero_le_two (Real.sqrt_pos.mpr (by positivity)) hβ_ge
  have h3 : Real.exp (-euclidRate m m2 dir i.1 / 2) ≤
      Real.exp (-γ * ∑ j : { j : Fin d // j ≠ dir }, (((i.1 j).1).natAbs : ℝ)) := by
    have hle := le_euclidRate hd hm hm2 dir i.1
    have hnn : 0 ≤ Real.sqrt (2 * (d : ℝ) * m2) / 2 := by positivity
    refine Real.exp_le_exp.mpr ?_
    have hγ_eq : Real.pi / (2 * Real.sqrt (d : ℝ) * (m : ℝ)) = 2 * γ := by
      dsimp only [γ]; ring
    rw [hγ_eq] at hle
    linarith
  have hdiv := exp_div_one_sub_exp_le hm hβ_pos
  have hmR : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hden_pos : 0 < 1 - Real.exp (-2 * (m : ℝ) * euclidRate m m2 dir i.1) :=
    sub_pos.mpr (Real.exp_lt_one_iff.2 (by nlinarith))
  dsimp only [euclidWeight, C₀]
  calc Real.sqrt (Real.pi / euclidModeEnergy m m2 dir i.1) *
        (Real.sqrt (2 * Real.pi / (d : ℝ)) / (2 * (m : ℝ))) ^ (d - 1) *
        (Real.exp (-euclidRate m m2 dir i.1) /
          (1 - Real.exp (-2 * (m : ℝ) * euclidRate m m2 dir i.1)))
      ≤ Real.sqrt (Real.pi / m2) *
          (Real.sqrt (2 * Real.pi / (d : ℝ)) / (2 * (m : ℝ))) ^ (d - 1) *
          ((2 / euclidRate m m2 dir i.1) * Real.exp (-euclidRate m m2 dir i.1 / 2)) :=
        mul_le_mul (mul_le_mul_of_nonneg_right h1 (by positivity)) hdiv
          (div_nonneg (Real.exp_pos _).le hden_pos.le) (by positivity)
    _ ≤ Real.sqrt (Real.pi / m2) *
          (Real.sqrt (2 * Real.pi / (d : ℝ)) / (2 * (m : ℝ))) ^ (d - 1) *
          ((2 / Real.sqrt (2 * (d : ℝ) * m2)) *
            Real.exp (-γ * ∑ j : { j : Fin d // j ≠ dir }, (((i.1 j).1).natAbs : ℝ))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul h2 h3 (by positivity) (by positivity))
          (by positivity)
    _ = _ := by ring

/-- Pointwise bound `|euclidFeature m m2 dir cut i x| ≤ 1`. -/
theorem abs_euclidFeature_le_one {d m : ℕ} {m2 : ℝ} (dir : Fin d)
    (cut : Fin m) (i : EuclidIndex d dir) (x : TorusHalf d m dir cut) :
    |euclidFeature m m2 dir cut i x| ≤ 1 := by
  have hβ_nn : 0 ≤ euclidRate m m2 dir i.1 := Real.sqrt_nonneg _
  dsimp only [euclidFeature]
  rw [abs_mul]
  have h1 : |(if i.2 then Real.exp (-euclidRate m m2 dir i.1 * (torusHalfCoord dir cut x.1 : ℝ))
      else Real.exp
        (-euclidRate m m2 dir i.1 * ((m - 1 - torusHalfCoord dir cut x.1 : ℕ) : ℝ)))| ≤ 1 := by
    split_ifs <;> {
      rw [abs_of_pos (Real.exp_pos _)]
      exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
        (neg_nonpos.mpr hβ_nn) (Nat.cast_nonneg _)) }
  have h2 : |∏ j : { j : Fin d // j ≠ dir },
      gaussTrigMode (2 * (m : ℝ)) (i.1 j) (x.1 j.1 : ℝ)| ≤ 1 := by
    rw [Finset.abs_prod]
    exact Finset.prod_le_one₀ (fun _ _ ↦ abs_nonneg _) fun j _ ↦ abs_gaussTrigMode_le_one _ _ _
  exact (mul_le_mul h1 h2 (abs_nonneg _) zero_le_one).trans_eq (mul_one 1)

private def euclidShift {d m : ℕ} (u : TorusSite d (2 * m)) (z : Fin d → ℤ) : Fin d → ℤ :=
  fun j ↦ (u j : ℤ) + ((2 * m : ℕ) : ℤ) * z j

private def euclidWDir {d m : ℕ} (dir : Fin d) (u : TorusSite d (2 * m)) (k : ℤ) : ℝ :=
  (u dir : ℝ) + 2 * (m : ℝ) * (k : ℝ)

private def euclidDirEquiv {d : ℕ} (dir : Fin d) :
    ℤ × ({ j : Fin d // j ≠ dir } → ℤ) ≃ (Fin d → ℤ) where
  toFun p j := if hj : j = dir then p.1 else p.2 ⟨j, hj⟩
  invFun z := (z dir, fun j ↦ z j.1)
  left_inv := fun ⟨_, _⟩ ↦ Prod.ext (by simp) (funext fun j ↦ by simp [j.2])
  right_inv z := funext fun j ↦ by by_cases hj : j = dir <;> simp [hj]

private def euclidCPerp (d m : ℕ) : ℝ :=
  (Real.sqrt (2 * Real.pi / (d : ℝ)) / (2 * (m : ℝ))) ^ (d - 1)

private def euclidTrigProd {d m : ℕ} (dir : Fin d) (x y : TorusSite d (2 * m))
    (q : EuclidTransIndex d dir) : ℝ :=
  ∏ j : { j : Fin d // j ≠ dir },
    gaussTrigMode (2 * (m : ℝ)) (q j) (x j.1 : ℝ) *
      gaussTrigMode (2 * (m : ℝ)) (q j) (y j.1 : ℝ)

private def euclidF {d m : ℕ} (m2 : ℝ) (dir : Fin d) (u : TorusSite d (2 * m))
    (k : ℤ) (z' : { j : Fin d // j ≠ dir } → ℤ) (σ : ℝ) : ℝ :=
  σ ^ (-(d : ℝ) / 2) *
    Real.exp (-m2 * σ - (d : ℝ) / (2 * σ) *
      (euclidWDir dir u k ^ 2 + ∑ j : { j : Fin d // j ≠ dir },
        ((u j.1 : ℝ) + 2 * (m : ℝ) * (z' j : ℝ)) ^ 2))

private def euclidG {d m : ℕ} (m2 : ℝ) (dir : Fin d) (u x y : TorusSite d (2 * m))
    (k : ℤ) (q : EuclidTransIndex d dir) (σ : ℝ) : ℝ :=
  euclidCPerp d m * euclidTrigProd dir x y q *
    (σ ^ (-(1 : ℝ) / 2) *
      Real.exp (-euclidModeEnergy m m2 dir q * σ - (d : ℝ) / (2 * σ) * euclidWDir dir u k ^ 2))

private def euclidH {d m : ℕ} (m2 : ℝ) (dir : Fin d) (u x y : TorusSite d (2 * m))
    (k : ℤ) (q : EuclidTransIndex d dir) : ℝ :=
  euclidCPerp d m * euclidTrigProd dir x y q * Real.sqrt (Real.pi / euclidModeEnergy m m2 dir q) *
    Real.exp (-euclidRate m m2 dir q * |euclidWDir dir u k|)

private lemma euclidWDir_ge_one {d m : ℕ} (dir : Fin d) (cut : Fin m)
    (x y : TorusHalf d m dir cut) (k : ℤ) :
    1 ≤ |euclidWDir dir (x.1 - torusReflect dir cut y.1) k| := by
  let u := x.1 - torusReflect dir cut y.1
  have hdir_val : (u dir : ℕ) = torusHalfCoord dir cut x.1 + torusHalfCoord dir cut y.1 + 1 :=
    sub_torusReflect_dir_val dir cut x y
  have hux : torusHalfCoord dir cut x.1 < m := torusHalf_lt dir cut x
  have huy : torusHalfCoord dir cut y.1 < m := torusHalf_lt dir cut y
  have hu_ge1 : (1 : ℝ) ≤ (u dir : ℝ) := by
    have : 1 ≤ (u dir : ℕ) := by omega
    exact_mod_cast this
  have hu_le : (u dir : ℝ) ≤ 2 * (m : ℝ) - 1 := by
    have : (u dir : ℕ) + 1 ≤ 2 * m := by omega
    have hcast : ((u dir : ℕ) : ℝ) + 1 ≤ 2 * (m : ℝ) := by exact_mod_cast this
    linarith
  have hmR : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
  rcases le_or_gt (0 : ℤ) k with hk | hk
  · have hkR : (0 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have hpos : 1 ≤ euclidWDir dir u k := by dsimp only [euclidWDir]; nlinarith
    exact hpos.trans (le_abs_self _)
  · have hk1 : k ≤ -1 := by omega
    have hkR : (k : ℝ) ≤ -1 := by exact_mod_cast hk1
    have hneg : euclidWDir dir u k ≤ -1 := by dsimp only [euclidWDir]; nlinarith
    exact (by linarith : 1 ≤ -euclidWDir dir u k).trans (neg_le_abs _)

private lemma euclidShift_ne_zero {d m : ℕ} (dir : Fin d) (cut : Fin m)
    (x y : TorusHalf d m dir cut) (z : Fin d → ℤ) :
    euclidShift (x.1 - torusReflect dir cut y.1) z ≠ 0 := by
  intro hz
  have h0 : ((euclidShift (x.1 - torusReflect dir cut y.1) z dir : ℤ) : ℝ) = 0 := by
    simp [congr_fun hz dir]
  have hcast : ((euclidShift (x.1 - torusReflect dir cut y.1) z dir : ℤ) : ℝ) =
      euclidWDir dir (x.1 - torusReflect dir cut y.1) (z dir) := by
    dsimp only [euclidShift, euclidWDir]; push_cast; ring
  have h1 := euclidWDir_ge_one dir cut x y (z dir)
  rw [← hcast, h0, abs_zero] at h1
  linarith

private lemma sum_sq_euclidShift_split {d m : ℕ} (dir : Fin d) (u : TorusSite d (2 * m))
    (k : ℤ) (z' : { j : Fin d // j ≠ dir } → ℤ) :
    (∑ j : Fin d, (euclidShift u (euclidDirEquiv dir (k, z')) j : ℝ) ^ 2) =
      euclidWDir dir u k ^ 2 + ∑ j : { j : Fin d // j ≠ dir },
        ((u j.1 : ℝ) + 2 * (m : ℝ) * (z' j : ℝ)) ^ 2 := by
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ dir)]
  have hhead : (euclidShift u (euclidDirEquiv dir (k, z')) dir : ℝ) ^ 2 =
      euclidWDir dir u k ^ 2 := by
    simp [euclidShift, euclidWDir, euclidDirEquiv]
  rw [hhead]; congr 1
  refine (Finset.sum_nbij (fun j : { j : Fin d // j ≠ dir } ↦ j.1)
    (fun j _ ↦ Finset.mem_erase.mpr ⟨j.2, Finset.mem_univ j.1⟩)
    (fun _ _ _ _ h ↦ Subtype.ext h)
    (fun j hj ↦ ⟨⟨j, (Finset.mem_erase.mp hj).1⟩, Finset.mem_univ _, rfl⟩)
    fun j _ ↦ ?_).symm
  simp [euclidShift, euclidDirEquiv, j.2]

private lemma abs_euclidTrigProd_le_one {d m : ℕ} (dir : Fin d) (x y : TorusSite d (2 * m))
    (q : EuclidTransIndex d dir) :
    |euclidTrigProd dir x y q| ≤ 1 := by
  dsimp only [euclidTrigProd]
  rw [Finset.abs_prod]
  exact Finset.prod_le_one₀ (fun _ _ ↦ abs_nonneg _) fun j _ ↦ by
    rw [abs_mul]
    exact (mul_le_mul (abs_gaussTrigMode_le_one _ _ _) (abs_gaussTrigMode_le_one _ _ _)
      (abs_nonneg _) zero_le_one).trans_eq (mul_one 1)

private lemma euclid_oneD_shift_eq {d m : ℕ} (hm : 0 < m) (dir : Fin d) (cut : Fin m)
    (x y : TorusHalf d m dir cut) (α : ℝ) (j : { j : Fin d // j ≠ dir }) :
    (∑' r : ℤ, Real.exp (-α * (((x.1 - torusReflect dir cut y.1) j.1 : ℝ) +
        2 * (m : ℝ) * (r : ℝ)) ^ 2)) =
      ∑' r : ℤ, Real.exp (-α * ((x.1 j.1 : ℝ) - (y.1 j.1 : ℝ) +
        2 * (m : ℝ) * (r : ℝ)) ^ 2) := by
  have hu_j : (x.1 - torusReflect dir cut y.1) j.1 = x.1 j.1 - y.1 j.1 := by
    simp [Pi.sub_apply, torusReflect_apply_ne dir cut y.1 j.2]
  let instNeZero2m : NeZero (2 * m) := ⟨by omega⟩
  have hx_lt : (x.1 j.1 : ℕ) < 2 * m := (x.1 j.1).isLt
  have hy_lt : (y.1 j.1 : ℕ) < 2 * m := (y.1 j.1).isLt
  by_cases hle : (y.1 j.1 : ℕ) ≤ (x.1 j.1 : ℕ)
  · have hval : ((x.1 - torusReflect dir cut y.1) j.1 : ℕ) = (x.1 j.1 : ℕ) - (y.1 j.1 : ℕ) := by
      rw [hu_j, Fin.val_sub, show 2 * m - (y.1 j.1 : ℕ) + (x.1 j.1 : ℕ) =
        ((x.1 j.1 : ℕ) - (y.1 j.1 : ℕ)) + 2 * m by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    refine tsum_congr fun r ↦ ?_
    rw [hval, Nat.cast_sub hle]
  · have hval : ((x.1 - torusReflect dir cut y.1) j.1 : ℕ) =
        2 * m + (x.1 j.1 : ℕ) - (y.1 j.1 : ℕ) := by
      rw [hu_j, Fin.val_sub, show 2 * m - (y.1 j.1 : ℕ) + (x.1 j.1 : ℕ) =
        2 * m + (x.1 j.1 : ℕ) - (y.1 j.1 : ℕ) by omega,
        Nat.mod_eq_of_lt (by omega)]
    rw [← (Equiv.addRight (-1 : ℤ)).tsum_eq]
    refine tsum_congr fun r ↦ ?_
    have hcast : (((x.1 - torusReflect dir cut y.1) j.1 : ℕ) : ℝ) =
        2 * (m : ℝ) + (x.1 j.1 : ℝ) - (y.1 j.1 : ℝ) := by
      rw [hval, Nat.cast_sub (by omega : (y.1 j.1 : ℕ) ≤ 2 * m + (x.1 j.1 : ℕ))]
      push_cast; ring
    have hstep : (((Equiv.addRight (-1 : ℤ)) r : ℤ) : ℝ) = (r : ℝ) - 1 := by
      change ((r + (-1 : ℤ) : ℤ) : ℝ) = (r : ℝ) - 1; push_cast; ring
    rw [hstep, hcast]; congr 2; ring

private lemma euclid_dual_oneD_summable {d m : ℕ} (hd : 0 < d) (hm : 0 < m)
    (dir : Fin d) (x y : TorusSite d (2 * m)) {σ : ℝ} (hσ : 0 < σ)
    (j : { j : Fin d // j ≠ dir }) :
    Summable (fun p : ℤ × Bool ↦
      ‖Real.exp (-(Real.pi ^ 2 * (p.1 : ℝ) ^ 2 / (2 * (d : ℝ) * (m : ℝ) ^ 2)) * σ) *
        (gaussTrigMode (2 * (m : ℝ)) p (x j.1 : ℝ) *
          gaussTrigMode (2 * (m : ℝ)) p (y j.1 : ℝ))‖) := by
  let b0 : ℝ := Real.pi ^ 2 / (2 * (d : ℝ) * (m : ℝ) ^ 2) * σ
  have hb0 : 0 < b0 := by positivity
  have hdom : Summable (fun p : ℤ × Bool ↦ Real.exp (-b0 * (p.1.natAbs : ℝ))) := by
    refine (summable_prod_of_nonneg fun _ ↦ (Real.exp_pos _).le).2
      ⟨fun _ ↦ Summable.of_finite, ?_⟩
    simpa [tsum_fintype] using (summable_exp_neg_mul_natAbs hb0).mul_left 2
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun p ↦ ?_) hdom
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), abs_mul]
  have h1 : |gaussTrigMode (2 * (m : ℝ)) p (x j.1 : ℝ)| *
      |gaussTrigMode (2 * (m : ℝ)) p (y j.1 : ℝ)| ≤ 1 :=
    (mul_le_mul (abs_gaussTrigMode_le_one _ _ _) (abs_gaussTrigMode_le_one _ _ _)
      (abs_nonneg _) zero_le_one).trans_eq (mul_one 1)
  have h2 : Real.exp (-(Real.pi ^ 2 * (p.1 : ℝ) ^ 2 / (2 * (d : ℝ) * (m : ℝ) ^ 2)) * σ) ≤
      Real.exp (-b0 * (p.1.natAbs : ℝ)) := by
    refine Real.exp_le_exp.mpr ?_
    have hsq := natAbs_cast_le_sq p.1
    have hrew : -(Real.pi ^ 2 * (p.1 : ℝ) ^ 2 / (2 * (d : ℝ) * (m : ℝ) ^ 2)) * σ =
        -b0 * (p.1 : ℝ) ^ 2 := by dsimp only [b0]; ring
    rw [hrew]; nlinarith
  exact (mul_le_of_le_one_right (Real.exp_pos _).le h1).trans h2

private lemma euclid_step_sigma {d m : ℕ} (hd : 0 < d) (hm : 0 < m) (m2 : ℝ)
    (dir : Fin d) (cut : Fin m) (x y : TorusHalf d m dir cut) (k : ℤ) {σ : ℝ} (hσ : 0 < σ) :
    (∑' z' : { j : Fin d // j ≠ dir } → ℤ,
        euclidF m2 dir (x.1 - torusReflect dir cut y.1) k z' σ) =
      ∑' q : EuclidTransIndex d dir,
        euclidG m2 dir (x.1 - torusReflect dir cut y.1) x.1 y.1 k q σ := by
  let u := x.1 - torusReflect dir cut y.1
  change (∑' z' : { j : Fin d // j ≠ dir } → ℤ, euclidF m2 dir u k z' σ) =
    ∑' q : EuclidTransIndex d dir, euclidG m2 dir u x.1 y.1 k q σ
  let α : ℝ := (d : ℝ) / (2 * σ)
  have hα : 0 < α := by positivity
  have h2m : (0 : ℝ) < 2 * (m : ℝ) := by positivity
  have hF_prod : ∀ z' : { j : Fin d // j ≠ dir } → ℤ,
      euclidF m2 dir u k z' σ = (σ ^ (-(d : ℝ) / 2) *
          Real.exp (-m2 * σ - α * euclidWDir dir u k ^ 2)) *
        ∏ j : { j : Fin d // j ≠ dir },
          Real.exp (-α * ((u j.1 : ℝ) + 2 * (m : ℝ) * (z' j : ℝ)) ^ 2) := fun z' ↦ by
    dsimp only [euclidF, α]
    rw [← Real.exp_sum, mul_assoc, ← Real.exp_add, ← Finset.mul_sum]; congr 2; ring
  simp_rw [hF_prod, tsum_mul_left]
  have h1D_summ : ∀ j : { j : Fin d // j ≠ dir },
      Summable (fun r : ℤ ↦
        ‖Real.exp (-α * ((u j.1 : ℝ) + 2 * (m : ℝ) * (r : ℝ)) ^ 2)‖) := fun j ↦ by
    simp_rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    exact summable_exp_neg_shifted_sq hα h2m (u j.1 : ℝ)
  rw [(tsum_fintype_prod _ h1D_summ).2]
  have hpoiss_1D : ∀ j : { j : Fin d // j ≠ dir },
      (∑' r : ℤ, Real.exp (-α * ((u j.1 : ℝ) + 2 * (m : ℝ) * (r : ℝ)) ^ 2)) =
        (Real.sqrt (Real.pi / α) / (2 * (m : ℝ))) *
          ∑' p : ℤ × Bool,
            Real.exp (-(Real.pi ^ 2 * (p.1 : ℝ) ^ 2 / (2 * (d : ℝ) * (m : ℝ) ^ 2)) * σ) *
              (gaussTrigMode (2 * (m : ℝ)) p (x.1 j.1 : ℝ) *
                gaussTrigMode (2 * (m : ℝ)) p (y.1 j.1 : ℝ)) := fun j ↦ by
    rw [euclid_oneD_shift_eq hm dir cut x y α j,
      tsum_exp_neg_mul_shifted_sq hα h2m (x.1 j.1 : ℝ) (y.1 j.1 : ℝ)]
    congr 1; refine tsum_congr fun p ↦ ?_
    congr 2; dsimp only [α]
    field_simp [hσ.ne', (Nat.cast_ne_zero.mpr hd.ne'), (Nat.cast_ne_zero.mpr hm.ne')]
  have hcard_perp : Fintype.card { j : Fin d // j ≠ dir } = d - 1 := by
    rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_unique]
  have hprod_dual : (∏ j : { j : Fin d // j ≠ dir },
      ∑' r : ℤ, Real.exp (-α * ((u j.1 : ℝ) + 2 * (m : ℝ) * (r : ℝ)) ^ 2)) =
      (Real.sqrt (Real.pi / α) / (2 * (m : ℝ))) ^ (d - 1) *
        ∑' q : EuclidTransIndex d dir, ∏ j : { j : Fin d // j ≠ dir },
          Real.exp (-(Real.pi ^ 2 * ((q j).1 : ℝ) ^ 2 / (2 * (d : ℝ) * (m : ℝ) ^ 2)) * σ) *
            (gaussTrigMode (2 * (m : ℝ)) (q j) (x.1 j.1 : ℝ) *
              gaussTrigMode (2 * (m : ℝ)) (q j) (y.1 j.1 : ℝ)) := by
    simp_rw [hpoiss_1D]
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, hcard_perp,
      ← (tsum_fintype_prod _ (fun j ↦ euclid_dual_oneD_summable hd hm dir x.1 y.1 hσ j)).2]
  rw [hprod_dual, ← tsum_mul_left, ← tsum_mul_left]
  refine tsum_congr fun q ↦ ?_
  have hsqrt_alpha : Real.sqrt (Real.pi / α) / (2 * (m : ℝ)) =
      (Real.sqrt (2 * Real.pi / (d : ℝ)) / (2 * (m : ℝ))) * σ ^ (1 / 2 : ℝ) := by
    dsimp only [α]
    rw [show Real.pi / ((d : ℝ) / (2 * σ)) = (2 * Real.pi / (d : ℝ)) * σ by
        field_simp [hσ.ne', (Nat.cast_ne_zero.mpr hd.ne')],
      Real.sqrt_mul (by positivity), Real.sqrt_eq_rpow σ]
    ring
  have hpow_sigma : σ ^ (-(d : ℝ) / 2) * (σ ^ (1 / 2 : ℝ)) ^ (d - 1) = σ ^ (-(1 : ℝ) / 2) := by
    rw [← Real.rpow_natCast (σ ^ (1 / 2 : ℝ)) (d - 1), ← Real.rpow_mul hσ.le,
      ← Real.rpow_add hσ, Nat.cast_sub hd, Nat.cast_one]
    congr 1; ring
  rw [hsqrt_alpha, mul_pow, Finset.prod_mul_distrib, ← Real.exp_sum]
  have hexp_comb : Real.exp (-m2 * σ - α * euclidWDir dir u k ^ 2) *
      Real.exp (∑ j : { j : Fin d // j ≠ dir },
        -(Real.pi ^ 2 * ((q j).1 : ℝ) ^ 2 / (2 * (d : ℝ) * (m : ℝ) ^ 2)) * σ) =
      Real.exp (-euclidModeEnergy m m2 dir q * σ -
        (d : ℝ) / (2 * σ) * euclidWDir dir u k ^ 2) := by
    rw [← Real.exp_add]; congr 1
    dsimp only [euclidModeEnergy, α]
    rw [neg_add, add_mul, ← Finset.sum_mul, Finset.sum_neg_distrib, neg_mul]
    ring
  dsimp only [euclidG, euclidCPerp, euclidTrigProd]
  calc σ ^ (-(d : ℝ) / 2) * Real.exp (-m2 * σ - α * euclidWDir dir u k ^ 2) *
        ((Real.sqrt (2 * Real.pi / (d : ℝ)) / (2 * (m : ℝ))) ^ (d - 1) *
          (σ ^ (1 / 2 : ℝ)) ^ (d - 1) *
          (Real.exp (∑ j : { j : Fin d // j ≠ dir },
            -(Real.pi ^ 2 * ((q j).1 : ℝ) ^ 2 / (2 * (d : ℝ) * (m : ℝ) ^ 2)) * σ) *
            ∏ j : { j : Fin d // j ≠ dir },
              gaussTrigMode (2 * (m : ℝ)) (q j) (x.1 j.1 : ℝ) *
                gaussTrigMode (2 * (m : ℝ)) (q j) (y.1 j.1 : ℝ)))
      = (Real.sqrt (2 * Real.pi / (d : ℝ)) / (2 * (m : ℝ))) ^ (d - 1) *
          (∏ j : { j : Fin d // j ≠ dir },
            gaussTrigMode (2 * (m : ℝ)) (q j) (x.1 j.1 : ℝ) *
              gaussTrigMode (2 * (m : ℝ)) (q j) (y.1 j.1 : ℝ)) *
          ((σ ^ (-(d : ℝ) / 2) * (σ ^ (1 / 2 : ℝ)) ^ (d - 1)) *
            (Real.exp (-m2 * σ - α * euclidWDir dir u k ^ 2) *
              Real.exp (∑ j : { j : Fin d // j ≠ dir },
                -(Real.pi ^ 2 * ((q j).1 : ℝ) ^ 2 / (2 * (d : ℝ) * (m : ℝ) ^ 2)) * σ))) := by
        ring
    _ = _ := by rw [hpow_sigma, hexp_comb]

private lemma euclid_G_eval {d m : ℕ} (hd : 0 < d) {m2 : ℝ} (hm2 : 0 < m2)
    (dir : Fin d) (cut : Fin m) (x y : TorusHalf d m dir cut) (k : ℤ)
    (q : EuclidTransIndex d dir) :
    IntegrableOn (euclidG m2 dir (x.1 - torusReflect dir cut y.1) x.1 y.1 k q)
      (Ioi 0) volume ∧
      (∫ σ in Ioi (0 : ℝ), euclidG m2 dir (x.1 - torusReflect dir cut y.1) x.1 y.1 k q σ) =
        euclidH m2 dir (x.1 - torusReflect dir cut y.1) x.1 y.1 k q := by
  let u := x.1 - torusReflect dir cut y.1
  have hB : 0 < euclidModeEnergy m m2 dir q := hm2.trans_le (euclidModeEnergy_ge m m2 dir q)
  have hA : 0 < (d : ℝ) / 2 * euclidWDir dir u k ^ 2 := by
    have hw0 : 0 < |euclidWDir dir u k| :=
      zero_lt_one.trans_le (euclidWDir_ge_one dir cut x y k)
    have hw2 : 0 < euclidWDir dir u k ^ 2 := sq_pos_of_ne_zero (abs_pos.mp hw0)
    positivity
  have hrew : euclidG m2 dir u x.1 y.1 k q =
      fun σ ↦ (euclidCPerp d m * euclidTrigProd dir x.1 y.1 q) *
        (σ ^ (-(1 : ℝ) / 2) * Real.exp (-euclidModeEnergy m m2 dir q * σ -
          ((d : ℝ) / 2 * euclidWDir dir u k ^ 2) / σ)) := by
    ext σ; dsimp only [euclidG]; congr 3; ring
  rw [hrew]
  refine ⟨(integrableOn_inv_sqrt_mul_exp_sub_inv hB hA.le).const_mul _, ?_⟩
  rw [integral_const_mul, integral_inv_sqrt_mul_exp_sub_inv hB hA]
  have hrate : 2 * Real.sqrt ((d : ℝ) / 2 * euclidWDir dir u k ^ 2 *
      euclidModeEnergy m m2 dir q) = euclidRate m m2 dir q * |euclidWDir dir u k| := by
    dsimp only [euclidRate]
    have h1 : (d : ℝ) / 2 * euclidWDir dir u k ^ 2 * euclidModeEnergy m m2 dir q =
        (2 * (d : ℝ) * euclidModeEnergy m m2 dir q) * (euclidWDir dir u k / 2) ^ 2 := by ring
    rw [h1, Real.sqrt_mul (by positivity), Real.sqrt_sq_eq_abs, abs_div,
      abs_of_pos (two_pos : (0 : ℝ) < 2)]
    ring
  rw [show -2 * Real.sqrt ((d : ℝ) / 2 * euclidWDir dir u k ^ 2 *
      euclidModeEnergy m m2 dir q) = -(2 * Real.sqrt ((d : ℝ) / 2 * euclidWDir dir u k ^ 2 *
      euclidModeEnergy m m2 dir q)) by ring, hrate, ← neg_mul]
  dsimp only [euclidH]; ring

private lemma euclid_norm_G_eval {d m : ℕ} (hd : 0 < d) {m2 : ℝ} (hm2 : 0 < m2)
    (dir : Fin d) (cut : Fin m) (x y : TorusHalf d m dir cut) (k : ℤ)
    (q : EuclidTransIndex d dir) :
    ∫ σ in Ioi (0 : ℝ), ‖euclidG m2 dir (x.1 - torusReflect dir cut y.1) x.1 y.1 k q σ‖ =
      euclidCPerp d m * |euclidTrigProd dir x.1 y.1 q| *
        Real.sqrt (Real.pi / euclidModeEnergy m m2 dir q) *
        Real.exp (-euclidRate m m2 dir q *
          |euclidWDir dir (x.1 - torusReflect dir cut y.1) k|) := by
  let u := x.1 - torusReflect dir cut y.1
  have hB : 0 < euclidModeEnergy m m2 dir q := hm2.trans_le (euclidModeEnergy_ge m m2 dir q)
  have hA : 0 < (d : ℝ) / 2 * euclidWDir dir u k ^ 2 := by
    have hw2 : 0 < euclidWDir dir u k ^ 2 :=
      sq_pos_of_ne_zero (abs_pos.mp (zero_lt_one.trans_le (euclidWDir_ge_one dir cut x y k)))
    positivity
  have hnorm_eq : ∫ σ in Ioi (0 : ℝ), ‖euclidG m2 dir u x.1 y.1 k q σ‖ =
      (euclidCPerp d m * |euclidTrigProd dir x.1 y.1 q|) *
        ∫ σ in Ioi (0 : ℝ), σ ^ (-(1 : ℝ) / 2) *
          Real.exp (-euclidModeEnergy m m2 dir q * σ -
            ((d : ℝ) / 2 * euclidWDir dir u k ^ 2) / σ) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun σ (hσ : 0 < σ) ↦ ?_
    dsimp only [euclidG]
    rw [Real.norm_eq_abs, abs_mul, abs_mul,
      abs_of_nonneg (by dsimp only [euclidCPerp]; positivity),
      abs_of_nonneg (mul_nonneg (Real.rpow_pos_of_pos hσ _).le (Real.exp_pos _).le)]
    congr 3; ring
  rw [hnorm_eq, integral_inv_sqrt_mul_exp_sub_inv hB hA]
  have hrate : 2 * Real.sqrt ((d : ℝ) / 2 * euclidWDir dir u k ^ 2 *
      euclidModeEnergy m m2 dir q) = euclidRate m m2 dir q * |euclidWDir dir u k| := by
    dsimp only [euclidRate]
    have h1 : (d : ℝ) / 2 * euclidWDir dir u k ^ 2 * euclidModeEnergy m m2 dir q =
        (2 * (d : ℝ) * euclidModeEnergy m m2 dir q) * (euclidWDir dir u k / 2) ^ 2 := by ring
    rw [h1, Real.sqrt_mul (by positivity), Real.sqrt_sq_eq_abs, abs_div,
      abs_of_pos (two_pos : (0 : ℝ) < 2)]
    ring
  rw [show -2 * Real.sqrt ((d : ℝ) / 2 * euclidWDir dir u k ^ 2 *
      euclidModeEnergy m m2 dir q) = -euclidRate m m2 dir q * |euclidWDir dir u k| by
    linarith [hrate]]
  ring

private lemma euclid_norm_sum_G {d m : ℕ} (hd : 0 < d) (hm : 0 < m) {m2 : ℝ} (hm2 : 0 < m2)
    (dir : Fin d) (cut : Fin m) (x y : TorusHalf d m dir cut) (k : ℤ) :
    Summable (fun q : EuclidTransIndex d dir ↦
      ∫ σ in Ioi (0 : ℝ), ‖euclidG m2 dir (x.1 - torusReflect dir cut y.1) x.1 y.1 k q σ‖) := by
  let u := x.1 - torusReflect dir cut y.1
  let γ : ℝ := Real.pi / (2 * Real.sqrt (d : ℝ) * (m : ℝ))
  have hγ : 0 < γ := by positivity
  let Ck : ℝ := euclidCPerp d m * Real.sqrt (Real.pi / m2)
  refine Summable.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _)
    (fun q ↦ ?_) ((summable_exp_neg_trans_natAbs dir hγ).mul_left Ck)
  rw [euclid_norm_G_eval hd hm2 dir cut x y k q]
  have h1 : Real.sqrt (Real.pi / euclidModeEnergy m m2 dir q) ≤ Real.sqrt (Real.pi / m2) :=
    Real.sqrt_le_sqrt
      (div_le_div_of_nonneg_left Real.pi_pos.le hm2 (euclidModeEnergy_ge m m2 dir q))
  have h2 : Real.exp (-euclidRate m m2 dir q * |euclidWDir dir u k|) ≤
      Real.exp (-γ * ∑ j : { j : Fin d // j ≠ dir }, (((q j).1).natAbs : ℝ)) := by
    have hle1 : euclidRate m m2 dir q ≤ euclidRate m m2 dir q * |euclidWDir dir u k| :=
      le_mul_of_one_le_right (Real.sqrt_nonneg _) (euclidWDir_ge_one dir cut x y k)
    have hle2 := le_euclidRate hd hm hm2 dir q
    have hnn : 0 ≤ Real.sqrt (2 * (d : ℝ) * m2) / 2 := by positivity
    refine Real.exp_le_exp.mpr ?_
    dsimp only [γ]; linarith
  have hc_nn : 0 ≤ euclidCPerp d m := by dsimp only [euclidCPerp]; positivity
  calc euclidCPerp d m * |euclidTrigProd dir x.1 y.1 q| *
          Real.sqrt (Real.pi / euclidModeEnergy m m2 dir q) *
          Real.exp (-euclidRate m m2 dir q * |euclidWDir dir u k|)
      ≤ euclidCPerp d m * 1 * Real.sqrt (Real.pi / m2) *
          Real.exp (-γ * ∑ j : { j : Fin d // j ≠ dir }, (((q j).1).natAbs : ℝ)) :=
        mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left
          (abs_euclidTrigProd_le_one dir x.1 y.1 q) hc_nn) h1 (Real.sqrt_nonneg _)
          (mul_nonneg hc_nn zero_le_one))
          h2 (Real.exp_pos _).le (by positivity)
    _ = Ck * Real.exp (-γ * ∑ j : { j : Fin d // j ≠ dir }, (((q j).1).natAbs : ℝ)) := by
        dsimp only [Ck]; ring

private lemma euclid_swap_k {d m : ℕ} (hd : 0 < d) (hm : 0 < m) {m2 : ℝ} (hm2 : 0 < m2)
    (dir : Fin d) (cut : Fin m) (x y : TorusHalf d m dir cut)
    (hpc_summ : Summable (fun p : ℤ × ({ j : Fin d // j ≠ dir } → ℤ) ↦
      euclidResolventKernel d 1 m2
        (euclidShift (x.1 - torusReflect dir cut y.1) (euclidDirEquiv dir p))))
    (k : ℤ) :
    (∑' z' : { j : Fin d // j ≠ dir } → ℤ,
        ∫ σ in Ioi (0 : ℝ), euclidF m2 dir (x.1 - torusReflect dir cut y.1) k z' σ) =
      ∑' q : EuclidTransIndex d dir,
        euclidH m2 dir (x.1 - torusReflect dir cut y.1) x.1 y.1 k q := by
  let u := x.1 - torusReflect dir cut y.1
  have hG_int_tsum : ∫ σ in Ioi (0 : ℝ),
        ∑' q : EuclidTransIndex d dir, euclidG m2 dir u x.1 y.1 k q σ =
      ∑' q : EuclidTransIndex d dir, ∫ σ in Ioi (0 : ℝ), euclidG m2 dir u x.1 y.1 k q σ :=
    (integral_tsum_of_summable_integral_norm
      (fun q ↦ (euclid_G_eval hd hm2 dir cut x y k q).1)
      (euclid_norm_sum_G hd hm hm2 dir cut x y k)).symm
  have hF_nn : ∀ (z' : { j : Fin d // j ≠ dir } → ℤ),
      ∀ᵐ σ ∂(volume.restrict (Ioi (0 : ℝ))), 0 ≤ euclidF m2 dir u k z' σ := fun z' ↦
    (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun σ (hσ : 0 < σ) ↦
      mul_nonneg (Real.rpow_pos_of_pos hσ _).le (Real.exp_pos _).le)
  have hF_int : ∀ z' : { j : Fin d // j ≠ dir } → ℤ,
      IntegrableOn (euclidF m2 dir u k z') (Ioi 0) volume := fun z' ↦ by
    have h := (euclidIntegrand_integrableOn_and_le hd hm2
      (euclidShift_ne_zero dir cut x y (euclidDirEquiv dir (k, z')))).1
    have hu : x.1 - torusReflect dir cut y.1 = u := rfl
    rw [hu, sum_sq_euclidShift_split dir u k z'] at h
    exact h
  have hF_meas : ∀ z' : { j : Fin d // j ≠ dir } → ℤ,
      Measurable (fun σ : ℝ ↦ ENNReal.ofReal (euclidF m2 dir u k z' σ)) := fun z' ↦
    ENNReal.measurable_ofReal.comp ((measurable_id.pow_const _).mul
      (((measurable_const.mul measurable_id).sub
        ((measurable_const.div (measurable_const.mul measurable_id)).mul measurable_const)).exp))
  have hF_sum_eq : (fun σ : ℝ ↦
        ∑' z' : { j : Fin d // j ≠ dir } → ℤ, euclidF m2 dir u k z' σ) =ᵐ[
      volume.restrict (Ioi (0 : ℝ))] fun σ ↦
        ∑' q : EuclidTransIndex d dir, euclidG m2 dir u x.1 y.1 k q σ :=
    (ae_restrict_iff' measurableSet_Ioi).2
      (Eventually.of_forall fun _ hσ ↦ euclid_step_sigma hd hm m2 dir cut x y k hσ)
  have hF_sum_int : IntegrableOn (fun σ : ℝ ↦
        ∑' z' : { j : Fin d // j ≠ dir } → ℤ, euclidF m2 dir u k z' σ) (Ioi 0) volume :=
    (integrable_tsum_of_summable_norm
      (fun q ↦ (euclid_G_eval hd hm2 dir cut x y k q).1)
      (euclid_norm_sum_G hd hm hm2 dir cut x y k)).congr hF_sum_eq.symm
  have hF_sum_nn : ∀ᵐ σ ∂(volume.restrict (Ioi (0 : ℝ))),
      0 ≤ ∑' z' : { j : Fin d // j ≠ dir } → ℤ, euclidF m2 dir u k z' σ :=
    (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun σ (hσ : 0 < σ) ↦
      tsum_nonneg fun z' ↦ mul_nonneg (Real.rpow_pos_of_pos hσ _).le (Real.exp_pos _).le)
  have hF_ofReal : (fun σ : ℝ ↦
        ENNReal.ofReal (∑' z' : { j : Fin d // j ≠ dir } → ℤ, euclidF m2 dir u k z' σ)) =ᵐ[
      volume.restrict (Ioi (0 : ℝ))]
      fun σ ↦ ∑' z' : { j : Fin d // j ≠ dir } → ℤ, ENNReal.ofReal (euclidF m2 dir u k z' σ) :=
    (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun σ (hσ : 0 < σ) ↦ by
      refine ENNReal.ofReal_tsum_of_nonneg
        (fun z' ↦ mul_nonneg (Real.rpow_pos_of_pos hσ _).le (Real.exp_pos _).le) ?_
      let α : ℝ := (d : ℝ) / (2 * σ)
      have hα : 0 < α := by positivity
      have h2m : (0 : ℝ) < 2 * (m : ℝ) := by positivity
      have h1D : ∀ j : { j : Fin d // j ≠ dir },
          Summable (fun r : ℤ ↦
            ‖Real.exp (-α * ((u j.1 : ℝ) + 2 * (m : ℝ) * (r : ℝ)) ^ 2)‖) := fun j ↦ by
        simp_rw [Real.norm_of_nonneg (Real.exp_pos _).le]
        exact summable_exp_neg_shifted_sq hα h2m (u j.1 : ℝ)
      refine ((tsum_fintype_prod _ h1D).1.mul_left
        (σ ^ (-(d : ℝ) / 2) * Real.exp (-m2 * σ - α * euclidWDir dir u k ^ 2))).congr fun z' ↦ ?_
      rw [Real.norm_of_nonneg (Finset.prod_nonneg fun _ _ ↦ (Real.exp_pos _).le),
        ← Real.exp_sum, mul_assoc, ← Real.exp_add, ← Finset.mul_sum]
      dsimp only [euclidF, α]; congr 2; ring)
  have hF_tsum_summ : Summable (fun z' : { j : Fin d // j ≠ dir } → ℤ ↦
      ∫ σ in Ioi (0 : ℝ), euclidF m2 dir u k z' σ) := by
    have h : Summable (fun z' : { j : Fin d // j ≠ dir } → ℤ ↦
        euclidResolventKernel d 1 m2 (euclidShift u (euclidDirEquiv dir (k, z')))) :=
      hpc_summ.comp_injective fun _ _ h ↦ (Prod.ext_iff.mp h).2
    refine h.congr fun z' ↦ ?_
    rw [euclidResolventKernel_apply,
      ite_eq_right_iff.mpr fun h0 ↦ absurd h0 (euclidShift_ne_zero dir cut x y _),
      one_mul, sum_sq_euclidShift_split dir u k z']
    rfl
  have hF_swap : (∑' z' : { j : Fin d // j ≠ dir } → ℤ,
        ∫ σ in Ioi (0 : ℝ), euclidF m2 dir u k z' σ) =
      ∫ σ in Ioi (0 : ℝ), ∑' z' : { j : Fin d // j ≠ dir } → ℤ, euclidF m2 dir u k z' σ := by
    have hlint : ∫⁻ σ in Ioi (0 : ℝ),
          ENNReal.ofReal (∑' z' : { j : Fin d // j ≠ dir } → ℤ, euclidF m2 dir u k z' σ) =
        ∑' z' : { j : Fin d // j ≠ dir } → ℤ,
          ENNReal.ofReal (∫ σ in Ioi (0 : ℝ), euclidF m2 dir u k z' σ) := by
      rw [lintegral_congr_ae hF_ofReal, lintegral_tsum fun z' ↦ (hF_meas z').aemeasurable]
      refine tsum_congr fun z' ↦ ?_
      rw [ofReal_integral_eq_lintegral_ofReal (hF_int z') (hF_nn z')]
    have h1 := congrArg ENNReal.toReal hlint
    rw [← ofReal_integral_eq_lintegral_ofReal hF_sum_int hF_sum_nn,
      ← ENNReal.ofReal_tsum_of_nonneg (fun z' ↦ integral_nonneg_of_ae (hF_nn z')) hF_tsum_summ,
      ENNReal.toReal_ofReal (integral_nonneg_of_ae hF_sum_nn),
      ENNReal.toReal_ofReal (tsum_nonneg fun z' ↦ integral_nonneg_of_ae (hF_nn z'))] at h1
    exact h1.symm
  rw [hF_swap, integral_congr_ae hF_sum_eq, hG_int_tsum]
  exact tsum_congr fun q ↦ (euclid_G_eval hd hm2 dir cut x y k q).2

private lemma euclid_H_prod_norm {d m : ℕ} (hd : 0 < d) (hm : 0 < m) {m2 : ℝ} (hm2 : 0 < m2)
    (dir : Fin d) (cut : Fin m) (x y : TorusHalf d m dir cut) :
    Summable (fun p : ℤ × EuclidTransIndex d dir ↦
      ‖euclidH m2 dir (x.1 - torusReflect dir cut y.1) x.1 y.1 p.1 p.2‖) := by
  let u := x.1 - torusReflect dir cut y.1
  have hH_norm_eq : ∀ (k : ℤ) (q : EuclidTransIndex d dir),
      ‖euclidH m2 dir u x.1 y.1 k q‖ =
        ∫ σ in Ioi (0 : ℝ), ‖euclidG m2 dir u x.1 y.1 k q σ‖ := fun k q ↦ by
    rw [euclid_norm_G_eval hd hm2 dir cut x y k q]
    dsimp only [euclidH]
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul,
      abs_of_nonneg (by dsimp only [euclidCPerp]; positivity),
      abs_of_nonneg (Real.sqrt_nonneg _), abs_of_pos (Real.exp_pos _)]
  refine (summable_prod_of_nonneg fun _ ↦ norm_nonneg _).2
    ⟨fun k ↦ (euclid_norm_sum_G hd hm hm2 dir cut x y k).congr fun q ↦
      (hH_norm_eq k q).symm, ?_⟩
  let β0 : ℝ := Real.sqrt (2 * (d : ℝ) * m2)
  have hβ0 : 0 < β0 := Real.sqrt_pos.mpr (by positivity)
  let γ : ℝ := Real.pi / (2 * Real.sqrt (d : ℝ) * (m : ℝ))
  have hγ : 0 < γ := by positivity
  let M_q : ℝ := ∑' q : EuclidTransIndex d dir,
    euclidCPerp d m * Real.sqrt (Real.pi / m2) *
      Real.exp (-γ * ∑ j : { j : Fin d // j ≠ dir }, (((q j).1).natAbs : ℝ))
  have hMq_nn : 0 ≤ M_q := tsum_nonneg fun _ ↦ by dsimp only [euclidCPerp]; positivity
  have hdom_k : Summable (fun k : ℤ ↦ M_q * Real.exp (-(β0 / 2) * |euclidWDir dir u k|)) := by
    have h1 : Summable (fun k : ℤ ↦ Real.exp (-(β0 / 2) * (k.natAbs : ℝ))) :=
      summable_exp_neg_mul_natAbs (half_pos hβ0)
    have hm2_ge1 : (1 : ℝ) ≤ 2 * (m : ℝ) := by exact_mod_cast (by omega : 1 ≤ 2 * m)
    refine Summable.of_nonneg_of_le (fun _ ↦ mul_nonneg hMq_nn (Real.exp_pos _).le) (fun k ↦ ?_)
      (h1.mul_left (M_q * Real.exp ((β0 / 2) * (u dir : ℝ))))
    rw [mul_assoc, ← Real.exp_add]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hMq_nn
    have htri : (k.natAbs : ℝ) ≤ |euclidWDir dir u k| + (u dir : ℝ) := by
      rw [natAbs_cast_eq_abs]
      have hmul_le : |(k : ℝ)| ≤ |2 * (m : ℝ) * (k : ℝ)| := by
        rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * (m : ℝ))]
        exact le_mul_of_one_le_left (abs_nonneg _) hm2_ge1
      have hsub := abs_sub_abs_le_abs_add (2 * (m : ℝ) * (k : ℝ)) (u dir : ℝ)
      have hu_abs : |(u dir : ℝ)| = (u dir : ℝ) := abs_of_nonneg (Nat.cast_nonneg _)
      rw [hu_abs, add_comm] at hsub
      dsimp only [euclidWDir]; linarith
    nlinarith
  have hH_le : ∀ (k : ℤ) (q : EuclidTransIndex d dir),
      ‖euclidH m2 dir u x.1 y.1 k q‖ ≤ euclidCPerp d m * Real.sqrt (Real.pi / m2) *
        Real.exp (-γ * ∑ j : { j : Fin d // j ≠ dir }, (((q j).1).natAbs : ℝ)) *
        Real.exp (-(β0 / 2) * |euclidWDir dir u k|) := fun k q ↦ by
    dsimp only [euclidH]
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul,
      abs_of_nonneg (by dsimp only [euclidCPerp]; positivity),
      abs_of_nonneg (Real.sqrt_nonneg _), abs_of_pos (Real.exp_pos _),
      mul_assoc _ (Real.exp _) (Real.exp _), ← Real.exp_add]
    have h1 : Real.sqrt (Real.pi / euclidModeEnergy m m2 dir q) ≤ Real.sqrt (Real.pi / m2) :=
      Real.sqrt_le_sqrt (div_le_div_of_nonneg_left Real.pi_pos.le hm2
        (euclidModeEnergy_ge m m2 dir q))
    have h2 : Real.exp (-euclidRate m m2 dir q * |euclidWDir dir u k|) ≤
        Real.exp (-γ * ∑ j : { j : Fin d // j ≠ dir }, (((q j).1).natAbs : ℝ) +
          -(β0 / 2) * |euclidWDir dir u k|) := by
      have hle := le_euclidRate hd hm hm2 dir q
      have hge1 := euclidWDir_ge_one dir cut x y k
      have hL_nn : 0 ≤ γ * ∑ j : { j : Fin d // j ≠ dir }, (((q j).1).natAbs : ℝ) :=
        mul_nonneg hγ.le (Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _)
      refine Real.exp_le_exp.mpr ?_
      dsimp only [β0, γ] at hle ⊢
      nlinarith
    have hc_nn : 0 ≤ euclidCPerp d m := by dsimp only [euclidCPerp]; positivity
    calc euclidCPerp d m * |euclidTrigProd dir x.1 y.1 q| *
          Real.sqrt (Real.pi / euclidModeEnergy m m2 dir q) *
          Real.exp (-euclidRate m m2 dir q * |euclidWDir dir u k|)
        ≤ euclidCPerp d m * 1 * Real.sqrt (Real.pi / m2) *
            Real.exp (-γ * ∑ j : { j : Fin d // j ≠ dir }, (((q j).1).natAbs : ℝ) +
              -(β0 / 2) * |euclidWDir dir u k|) :=
          mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left
            (abs_euclidTrigProd_le_one dir x.1 y.1 q) hc_nn) h1 (Real.sqrt_nonneg _)
            (mul_nonneg hc_nn zero_le_one))
            h2 (Real.exp_pos _).le (by positivity)
      _ = _ := by ring
  refine Summable.of_nonneg_of_le (fun _ ↦ tsum_nonneg fun _ ↦ norm_nonneg _)
    (fun k ↦ ?_) hdom_k
  rw [show M_q * Real.exp (-(β0 / 2) * |euclidWDir dir u k|) =
      ∑' q : EuclidTransIndex d dir,
        euclidCPerp d m * Real.sqrt (Real.pi / m2) *
          Real.exp (-γ * ∑ j : { j : Fin d // j ≠ dir }, (((q j).1).natAbs : ℝ)) *
          Real.exp (-(β0 / 2) * |euclidWDir dir u k|) by rw [tsum_mul_right]]
  exact Summable.tsum_le_tsum (fun q ↦ hH_le k q)
    ((euclid_norm_sum_G hd hm hm2 dir cut x y k).congr fun q ↦ (hH_norm_eq k q).symm)
    (((summable_exp_neg_trans_natAbs dir hγ).mul_left
      (euclidCPerp d m * Real.sqrt (Real.pi / m2))).mul_right _)

private lemma euclid_H_comm {d m : ℕ} (hd : 0 < d) (hm : 0 < m) {m2 : ℝ} (hm2 : 0 < m2)
    (dir : Fin d) (cut : Fin m) (x y : TorusHalf d m dir cut) :
    (∑' k : ℤ, ∑' q : EuclidTransIndex d dir,
        euclidH m2 dir (x.1 - torusReflect dir cut y.1) x.1 y.1 k q) =
      ∑' q : EuclidTransIndex d dir, ∑' k : ℤ,
        euclidH m2 dir (x.1 - torusReflect dir cut y.1) x.1 y.1 k q := by
  let H : ℤ → EuclidTransIndex d dir → ℝ :=
    fun k q ↦ euclidH m2 dir (x.1 - torusReflect dir cut y.1) x.1 y.1 k q
  have hH_prod : Summable (Function.uncurry H) :=
    Summable.of_norm (euclid_H_prod_norm hd hm hm2 dir cut x y)
  exact (Summable.tsum_comm (f := H) hH_prod).symm

/-- Spectral-Poisson expansion of the periodized unit Euclidean resolvent coupling across a
reflection cut hyperplane on `TorusHalf d m dir cut`. -/
theorem periodicCoupling_euclidResolvent_eq {d m : ℕ} (hd : 0 < d) (hm : 0 < m)
    {m2 : ℝ} (hm2 : 0 < m2) (dir : Fin d) (cut : Fin m) (x y : TorusHalf d m dir cut) :
    periodicCoupling d (2 * m) (euclidResolventKernel d 1 m2) (x.1 - torusReflect dir cut y.1) =
      ∑' i : EuclidIndex d dir,
        euclidWeight m m2 dir i *
          (euclidFeature m m2 dir cut i x * euclidFeature m m2 dir cut i y) := by
  let u : TorusSite d (2 * m) := x.1 - torusReflect dir cut y.1
  have hdir_val : (u dir : ℕ) = torusHalfCoord dir cut x.1 + torusHalfCoord dir cut y.1 + 1 :=
    sub_torusReflect_dir_val dir cut x y
  have hux : torusHalfCoord dir cut x.1 < m := torusHalf_lt dir cut x
  have huy : torusHalfCoord dir cut y.1 < m := torusHalf_lt dir cut y
  have hpc_summ : Summable (fun p : ℤ × ({ j : Fin d // j ≠ dir } → ℤ) ↦
      euclidResolventKernel d 1 m2 (euclidShift u (euclidDirEquiv dir p))) :=
    (euclidDirEquiv dir).summable_iff.mpr
      (summable_periodicCoupling_of_summable (by omega : 0 < 2 * m)
        (summable_euclidResolventKernel zero_le_one hm2) u)
  have hpc_split : periodicCoupling d (2 * m) (euclidResolventKernel d 1 m2) u =
      ∑' k : ℤ, ∑' z' : { j : Fin d // j ≠ dir } → ℤ,
        ∫ σ in Ioi (0 : ℝ), euclidF m2 dir u k z' σ := by
    rw [periodicCoupling_def]
    change (∑' z : Fin d → ℤ, euclidResolventKernel d 1 m2 (euclidShift u z)) = _
    rw [← (euclidDirEquiv dir).tsum_eq, hpc_summ.tsum_prod' fun k ↦
      hpc_summ.comp_injective fun z₁ z₂ h ↦ (Prod.ext_iff.mp h).2]
    refine tsum_congr fun k ↦ tsum_congr fun z' ↦ ?_
    rw [euclidResolventKernel_apply,
      ite_eq_right_iff.mpr fun h ↦ absurd h (euclidShift_ne_zero dir cut x y _),
      one_mul, sum_sq_euclidShift_split dir u k z']
    rfl
  rw [hpc_split]
  have hswap : ∀ k : ℤ, (∑' z' : { j : Fin d // j ≠ dir } → ℤ,
      ∫ σ in Ioi (0 : ℝ), euclidF m2 dir u k z' σ) =
      ∑' q : EuclidTransIndex d dir, euclidH m2 dir u x.1 y.1 k q :=
    euclid_swap_k hd hm hm2 dir cut x y hpc_summ
  simp_rw [hswap]
  have hH_comm : (∑' k : ℤ, ∑' q : EuclidTransIndex d dir, euclidH m2 dir u x.1 y.1 k q) =
      ∑' q : EuclidTransIndex d dir, ∑' k : ℤ, euclidH m2 dir u x.1 y.1 k q :=
    euclid_H_comm hd hm hm2 dir cut x y
  rw [hH_comm]
  have hrhs_summ : Summable (fun i : EuclidIndex d dir ↦
      euclidWeight m m2 dir i *
        (euclidFeature m m2 dir cut i x * euclidFeature m m2 dir cut i y)) := by
    refine Summable.of_norm_bounded (summable_euclidWeight hd hm hm2 dir) fun i ↦ ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (euclidWeight_pos hd hm hm2 dir i), abs_mul]
    exact mul_le_of_le_one_right (euclidWeight_pos hd hm hm2 dir i).le
      ((mul_le_mul (abs_euclidFeature_le_one dir cut i x) (abs_euclidFeature_le_one dir cut i y)
        (abs_nonneg _) zero_le_one).trans_eq (mul_one 1))
  rw [hrhs_summ.tsum_prod' fun _ ↦ Summable.of_finite]
  refine tsum_congr fun q ↦ ?_
  dsimp only [euclidH]
  rw [tsum_mul_left]
  have hβ : 0 < euclidRate m m2 dir q := by
    dsimp only [euclidRate]
    exact Real.sqrt_pos.mpr
      (mul_pos (by positivity) (hm2.trans_le (euclidModeEnergy_ge m m2 dir q)))
  have hshift_dir : (∑' k : ℤ, Real.exp (-euclidRate m m2 dir q * |euclidWDir dir u k|)) =
      (Real.exp (-euclidRate m m2 dir q * (u dir : ℝ)) +
        Real.exp (-euclidRate m m2 dir q * ((2 * m - (u dir : ℕ) : ℕ) : ℝ))) /
        (1 - Real.exp (-euclidRate m m2 dir q * ((2 * m : ℕ) : ℝ))) := by
    have h := tsum_exp_neg_abs_int_shift hβ (by omega : 0 < 2 * m) (u dir).isLt
    simpa only [euclidWDir, Nat.cast_mul, Nat.cast_ofNat] using h
  rw [hshift_dir, tsum_fintype, Fintype.sum_bool]
  have hsub_u : 2 * m - (u dir : ℕ) =
      (m - 1 - torusHalfCoord dir cut x.1) + (m - 1 - torusHalfCoord dir cut y.1) + 1 := by omega
  have he1 : Real.exp (-euclidRate m m2 dir q * (u dir : ℝ)) =
      Real.exp (-euclidRate m m2 dir q) *
        (Real.exp (-euclidRate m m2 dir q * (torusHalfCoord dir cut x.1 : ℝ)) *
          Real.exp (-euclidRate m m2 dir q * (torusHalfCoord dir cut y.1 : ℝ))) := by
    rw [hdir_val, ← Real.exp_add, ← Real.exp_add]; congr 1; push_cast; ring
  have he2 : Real.exp (-euclidRate m m2 dir q * ((2 * m - (u dir : ℕ) : ℕ) : ℝ)) =
      Real.exp (-euclidRate m m2 dir q) *
        (Real.exp (-euclidRate m m2 dir q * ((m - 1 - torusHalfCoord dir cut x.1 : ℕ) : ℝ)) *
          Real.exp (-euclidRate m m2 dir q * ((m - 1 - torusHalfCoord dir cut y.1 : ℕ) : ℝ))) := by
    rw [hsub_u, ← Real.exp_add, ← Real.exp_add]; congr 1; push_cast; ring
  rw [he1, he2]
  dsimp only [euclidWeight, euclidFeature, euclidCPerp, euclidTrigProd]
  simp only [ite_true, Bool.false_eq_true, ite_false, Finset.prod_mul_distrib,
    Nat.cast_mul, Nat.cast_ofNat]
  rw [show -euclidRate m m2 dir q * (2 * (m : ℝ)) = -2 * (m : ℝ) * euclidRate m m2 dir q by ring]
  ring

/-- The continuum-subordinated Euclidean resolvent interaction `euclidResolventKernel d c m2`
is reflection positive at every scale `ℓ` whenever `0 ≤ c` and `0 < m2`. -/
theorem isReflectionPositiveKernel_euclidResolvent {d ℓ : ℕ} {c m2 : ℝ}
    (hc : 0 ≤ c) (hm2 : 0 < m2) :
    IsReflectionPositiveKernel d ℓ (euclidResolventKernel d c m2) := by
  rcases eq_or_lt_of_le hc with rfl | hc_pos
  · rw [show euclidResolventKernel d 0 m2 = 0 from funext fun z ↦ by simp]
    exact IsReflectionPositiveKernel.zero d ℓ
  rcases eq_or_ne d 0 with rfl | hd0
  · rw [show euclidResolventKernel 0 c m2 = 0 from funext fun z ↦ by
      rw [Subsingleton.elim z 0, euclidResolventKernel_zero]; rfl]
    exact IsReflectionPositiveKernel.zero 0 ℓ
  have hd : 0 < d := Nat.pos_of_ne_zero hd0
  refine IsReflectionPositiveKernel.of_nonneg_tsum
    (euclidResolventKernel_neg d c m2)
    (euclidResolventKernel_flip_invariant d c m2)
    (summable_euclidResolventKernel hc hm2)
    fun m _ hm dir cut ↦ ?_
  refine ⟨EuclidIndex d dir, inferInstance,
    fun i ↦ c * euclidWeight m m2 dir i,
    fun i ↦ c * euclidWeight m m2 dir i,
    euclidFeature m m2 dir cut,
    fun i ↦ mul_pos hc_pos (euclidWeight_pos hd hm hm2 dir i),
    (summable_euclidWeight hd hm hm2 dir).mul_left c,
    fun i ↦ (mul_pos hc_pos (euclidWeight_pos hd hm hm2 dir i)).le,
    fun x y ↦ ?_, fun x y ↦ ?_⟩
  · refine Summable.of_norm_bounded ((summable_euclidWeight hd hm hm2 dir).mul_left c) fun i ↦ ?_
    rw [Real.norm_eq_abs, abs_mul,
      abs_of_pos (mul_pos hc_pos (euclidWeight_pos hd hm hm2 dir i)), abs_mul]
    exact mul_le_of_le_one_right (mul_pos hc_pos (euclidWeight_pos hd hm hm2 dir i)).le
      ((mul_le_mul (abs_euclidFeature_le_one dir cut i x) (abs_euclidFeature_le_one dir cut i y)
        (abs_nonneg _) zero_le_one).trans_eq (mul_one 1))
  · have hpc : periodicCoupling d (2 * m) (euclidResolventKernel d c m2)
        (x.1 - torusReflect dir cut y.1) =
        c * periodicCoupling d (2 * m) (euclidResolventKernel d 1 m2)
          (x.1 - torusReflect dir cut y.1) := by
      rw [periodicCoupling_def, periodicCoupling_def, ← tsum_mul_left]
      refine tsum_congr fun z ↦ ?_
      rw [euclidResolventKernel_apply, euclidResolventKernel_apply]
      split_ifs <;> ring
    rw [hpc, periodicCoupling_euclidResolvent_eq hd hm hm2 dir cut x y, ← tsum_mul_left]
    exact tsum_congr fun i ↦ by ring

end QuantumSpin
