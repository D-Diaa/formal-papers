/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.SymmetricFock.QuantumCharFun
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.MeasureTheory.Integral.Pi

/-!
# Glauber Schur Orthogonality and Weyl Inversion on Finite-Mode Symmetric Fock Spaces

Complex Gaussian integrals with holomorphic and antiholomorphic linear couplings on
`EuclideanSpace ℂ (Fin n)`, Glauber coherent-state Schur orthogonality, strong vector-valued Weyl
rank-one inversion, scalar Weyl inversion, and injectivity of the quantum characteristic function
`SymmetricFock.quantumCharFun` on trace-class operators on `SymFock (EuclideanSpace ℂ (Fin n))`.

## Main declarations

* `SymmetricFock.integral_euclidComplex_gaussian_linear`,
  `SymmetricFock.integrable_exp_neg_mul_norm_sq_add`
* `SymmetricFock.integral_conj_inner_weylOp_mul_inner_weylOp`
* `SymmetricFock.strongIntegral_weylOp_eq_rankOne_expVec`
* `SymmetricFock.integral_conj_inner_weylOp_mul_quantumCharFun`
* `SymmetricFock.eq_of_quantumCharFun_eq`
-/

public section

noncomputable section

open Complex Filter InnerProductSpace MeasureTheory Set Submodule TauCeti
open scoped ComplexConjugate ComplexOrder ENNReal InnerProductSpace NNReal Topology

namespace SymmetricFock

open PaperLib.SymmetricFock

universe u

section FiniteModeInversion

private def euclidRealPairToComplex (n : ℕ) :
    EuclideanSpace ℝ (Fin n × Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℂ (Fin n) where
  toFun x := WithLp.toLp 2 fun j : Fin n ↦
    ((x.ofLp (j, 0) : ℂ) + Complex.I * (x.ofLp (j, 1) : ℂ))
  map_add' x y := by
    ext j
    simp only [WithLp.ofLp_add, Pi.add_apply, Complex.ofReal_add]
    ring
  map_smul' r x := by
    ext j
    simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul,
      Complex.real_smul, Complex.ofReal_mul, RingHom.id_apply]
    ring
  invFun z := WithLp.toLp 2 fun p : Fin n × Fin 2 ↦
    if p.2 = 0 then (z.ofLp p.1).re else (z.ofLp p.1).im
  left_inv x := by
    ext ⟨j, k⟩
    fin_cases k <;> simp
  right_inv z := by
    ext j
    change (((z.ofLp j).re : ℂ) + Complex.I * ((z.ofLp j).im : ℂ)) = z.ofLp j
    rw [mul_comm Complex.I, Complex.re_add_im]
  norm_map' x := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq,
      EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Fin.sum_univ_two, WithLp.ofLp_toLp, Complex.norm_eq_sqrt_sq_add_sq,
      Real.sq_sqrt (by positivity)]
    simp [Real.norm_eq_abs, sq_abs]

private def coordsMeasurableEquiv (n : ℕ) :
    (Fin n × Fin 2 → ℝ) ≃ᵐ EuclideanSpace ℂ (Fin n) :=
  (MeasurableEquiv.toLp 2 (Fin n × Fin 2 → ℝ)).trans
    (euclidRealPairToComplex n).toHomeomorph.toMeasurableEquiv

private lemma measurePreserving_coordsMeasurableEquiv (n : ℕ) :
    MeasurePreserving (coordsMeasurableEquiv n) volume volume := by
  have h1 : MeasurePreserving (MeasurableEquiv.toLp 2 (Fin n × Fin 2 → ℝ)) volume volume :=
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin n × Fin 2)).symm
  exact (euclidRealPairToComplex n).measurePreserving.comp h1

private lemma coordsMeasurableEquiv_apply (n : ℕ) (x : Fin n × Fin 2 → ℝ) (j : Fin n) :
    (coordsMeasurableEquiv n x).ofLp j = (x (j, 0) : ℂ) + Complex.I * (x (j, 1) : ℂ) := rfl

private lemma norm_sq_coordsMeasurableEquiv (n : ℕ) (x : Fin n × Fin 2 → ℝ) :
    ‖coordsMeasurableEquiv n x‖ ^ 2 = ∑ p : Fin n × Fin 2, (x p) ^ 2 := by
  have heq : coordsMeasurableEquiv n x = euclidRealPairToComplex n (WithLp.toLp 2 x) := rfl
  rw [heq, (euclidRealPairToComplex n).norm_map, EuclideanSpace.norm_sq_eq]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  simp [Real.norm_eq_abs, sq_abs]

/-- Complex Gaussian integral with linear holomorphic and antiholomorphic couplings on
`EuclideanSpace ℂ (Fin n)`. -/
theorem integral_euclidComplex_gaussian_linear (n : ℕ) {α : ℝ} (hα : 0 < α)
    (a b : Fin n → ℂ) (c : ℂ) :
    (∫ z : EuclideanSpace ℂ (Fin n),
      Complex.exp (-(α : ℂ) * ((‖z‖ ^ 2 : ℝ) : ℂ) +
        (∑ j : Fin n, (a j * z.ofLp j + b j * conj (z.ofLp j))) + c)) =
      (((Real.pi / α) ^ n : ℝ) : ℂ) *
        Complex.exp ((∑ j : Fin n, a j * b j) / (α : ℂ) + c) := by
  rw [← (measurePreserving_coordsMeasurableEquiv n).integral_comp']
  let coef : Fin n × Fin 2 → ℂ := fun p ↦
    if p.2 = 0 then a p.1 + b p.1 else Complex.I * (a p.1 - b p.1)
  have hcoef0 : ∀ j : Fin n, coef (j, 0) = a j + b j := fun _ ↦ rfl
  have hcoef1 : ∀ j : Fin n, coef (j, 1) = Complex.I * (a j - b j) := fun _ ↦ rfl
  let gFactor : Fin n × Fin 2 → ℝ → ℂ := fun p t ↦
    Complex.exp (-(α : ℂ) * (t : ℂ) ^ 2 + coef p * (t : ℂ) + 0)
  have hrew : (fun x : Fin n × Fin 2 → ℝ ↦
      Complex.exp (-(α : ℂ) * ((‖coordsMeasurableEquiv n x‖ ^ 2 : ℝ) : ℂ) +
        (∑ j : Fin n, (a j * (coordsMeasurableEquiv n x).ofLp j +
          b j * conj ((coordsMeasurableEquiv n x).ofLp j))) + c)) =
      fun x : Fin n × Fin 2 → ℝ ↦
        Complex.exp c * ∏ p : Fin n × Fin 2, gFactor p (x p) := by
    ext x
    dsimp only [gFactor]
    have hnorm : ((‖coordsMeasurableEquiv n x‖ ^ 2 : ℝ) : ℂ) =
        ∑ j : Fin n, ((x (j, 0) : ℂ) ^ 2 + (x (j, 1) : ℂ) ^ 2) := by
      rw [norm_sq_coordsMeasurableEquiv, Fintype.sum_prod_type]
      push_cast
      exact Finset.sum_congr rfl fun j _ ↦ by rw [Fin.sum_univ_two]
    rw [← Complex.exp_sum, ← Complex.exp_add, add_comm c]
    congr 1
    rw [hnorm, Finset.mul_sum, ← Finset.sum_add_distrib, Fintype.sum_prod_type]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Fin.sum_univ_two, hcoef0, hcoef1, coordsMeasurableEquiv_apply,
      map_add, map_mul, Complex.conj_ofReal, Complex.conj_I, Complex.conj_ofReal]
    ring
  rw [hrew, integral_const_mul,
    integral_fintype_prod_volume_eq_prod (E := fun _ : Fin n × Fin 2 ↦ ℝ) gFactor]
  have h1d : ∀ p : Fin n × Fin 2,
      (∫ t : ℝ, gFactor p t) =
        ((Real.pi / α : ℝ) : ℂ) ^ (1 / 2 : ℂ) *
          Complex.exp ((coef p) ^ 2 / (4 * (α : ℂ))) := fun p ↦ by
    dsimp [gFactor]
    have hre : (-(α : ℂ)).re < 0 := by simp [hα]
    rw [integral_cexp_quadratic hre (coef p) 0]
    have hdiv : (Real.pi : ℂ) / - -(α : ℂ) = ((Real.pi / α : ℝ) : ℂ) := by
      rw [neg_neg]; push_cast; rfl
    have hexp : 0 - coef p ^ 2 / (4 * -(α : ℂ)) = coef p ^ 2 / (4 * (α : ℂ)) := by
      have hα0 : (α : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hα.ne'
      field_simp [hα0]; ring
    rw [hdiv, hexp]
  simp_rw [h1d]
  rw [Fintype.prod_prod_type]
  have hpair : ∀ j : Fin n,
      (∏ k : Fin 2, (((Real.pi / α : ℝ) : ℂ) ^ (1 / 2 : ℂ) *
        Complex.exp ((coef (j, k)) ^ 2 / (4 * (α : ℂ))))) =
        ((Real.pi / α : ℝ) : ℂ) * Complex.exp ((a j * b j) / (α : ℂ)) := fun j ↦ by
    rw [Fin.prod_univ_two, hcoef0, hcoef1]
    have hpos_pa : 0 ≤ Real.pi / α := by positivity
    have hsqrt : ((Real.pi / α : ℝ) : ℂ) ^ (1 / 2 : ℂ) *
        ((Real.pi / α : ℝ) : ℂ) ^ (1 / 2 : ℂ) = ((Real.pi / α : ℝ) : ℂ) := by
      have hc1 : ((Real.pi / α : ℝ) : ℂ) ^ (1 / 2 : ℂ) =
          (((Real.pi / α) ^ (1 / 2 : ℝ) : ℝ) : ℂ) := by
        rw [Complex.ofReal_cpow hpos_pa]; norm_num
      rw [hc1, ← Complex.ofReal_mul, ← Real.rpow_add (by positivity)]
      norm_num
    have hexp_j : (a j + b j) ^ 2 / (4 * (α : ℂ)) +
        (Complex.I * (a j - b j)) ^ 2 / (4 * (α : ℂ)) = (a j * b j) / (α : ℂ) := by
      have hα0 : (α : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hα.ne'
      field_simp [hα0]
      ring_nf
      rw [Complex.I_sq]
      ring
    calc (((Real.pi / α : ℝ) : ℂ) ^ (1 / 2 : ℂ) *
            Complex.exp ((a j + b j) ^ 2 / (4 * (α : ℂ)))) *
          (((Real.pi / α : ℝ) : ℂ) ^ (1 / 2 : ℂ) *
            Complex.exp ((Complex.I * (a j - b j)) ^ 2 / (4 * (α : ℂ))))
        = (((Real.pi / α : ℝ) : ℂ) ^ (1 / 2 : ℂ) *
            ((Real.pi / α : ℝ) : ℂ) ^ (1 / 2 : ℂ)) *
          (Complex.exp ((a j + b j) ^ 2 / (4 * (α : ℂ))) *
            Complex.exp ((Complex.I * (a j - b j)) ^ 2 / (4 * (α : ℂ)))) := by ring
      _ = ((Real.pi / α : ℝ) : ℂ) * Complex.exp ((a j * b j) / (α : ℂ)) := by
          rw [hsqrt, ← Complex.exp_add, hexp_j]
  simp_rw [hpair, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin, ← Complex.exp_sum,
    ← Finset.sum_div]
  push_cast
  rw [mul_left_comm, ← Complex.exp_add, add_comm c]

/-- Integrability of Gaussian-dominated functions $z \mapsto C \exp(-\alpha \|z\|^2 + R \|z\|)$
on `EuclideanSpace ℂ (Fin n)` for `α > 0`. -/
theorem integrable_exp_neg_mul_norm_sq_add (n : ℕ) {α : ℝ} (hα : 0 < α) (R C : ℝ) :
    Integrable (fun z : EuclideanSpace ℂ (Fin n) ↦ C * Real.exp (-α * ‖z‖ ^ 2 + R * ‖z‖))
      volume := by
  have hdom : Integrable (fun z : EuclideanSpace ℂ (Fin n) ↦
      (|C| * Real.exp (R ^ 2 / (2 * α))) * Real.exp (-(α / 2) * ‖z‖ ^ 2)) volume := by
    have hmp := measurePreserving_coordsMeasurableEquiv n
    rw [← hmp.integrable_comp_emb (coordsMeasurableEquiv n).measurableEmbedding]
    have hprod_eq : (fun x : Fin n × Fin 2 → ℝ ↦
        (|C| * Real.exp (R ^ 2 / (2 * α))) *
          Real.exp (-(α / 2) * ‖coordsMeasurableEquiv n x‖ ^ 2)) =
        fun x : Fin n × Fin 2 → ℝ ↦ (|C| * Real.exp (R ^ 2 / (2 * α))) *
          ∏ p : Fin n × Fin 2, Real.exp (-(α / 2) * (x p) ^ 2) := by
      ext x
      rw [norm_sq_coordsMeasurableEquiv, Finset.mul_sum, Real.exp_sum]
    rw [Function.comp_def, hprod_eq]
    refine Integrable.const_mul ?_ _
    have h1d : ∀ _ : Fin n × Fin 2,
        Integrable (fun t : ℝ ↦ Real.exp (-(α / 2) * t ^ 2)) volume := by
      intro _
      have hc : Integrable (fun t : ℝ ↦
          Complex.exp (-((α / 2 : ℝ) : ℂ) * (t : ℂ) ^ 2 + 0 * (t : ℂ) + 0)) volume :=
        integrable_cexp_quadratic (by simp [hα]) 0 0
      refine hc.norm.congr (ae_of_all _ fun t ↦ ?_)
      dsimp only
      have hexp_eq : -((α / 2 : ℝ) : ℂ) * (t : ℂ) ^ 2 + 0 * (t : ℂ) + 0 =
          ((-(α / 2) * t ^ 2 : ℝ) : ℂ) := by push_cast; ring
      rw [hexp_eq, Complex.norm_exp, Complex.ofReal_re]
    exact Integrable.fintype_prod (f := fun _ t ↦ Real.exp (-(α / 2) * t ^ 2)) h1d
  refine hdom.mono' ?_ (ae_of_all _ fun z ↦ ?_)
  · exact (continuous_const.mul (Real.continuous_exp.comp
      ((continuous_const.mul (continuous_norm.pow 2)).add
        (continuous_const.mul continuous_norm)))).aestronglyMeasurable
  · rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), mul_assoc, ← Real.exp_add]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (abs_nonneg C)
    have hsq : 0 ≤ (Real.sqrt (α / 2) * ‖z‖ - R / (2 * Real.sqrt (α / 2))) ^ 2 := sq_nonneg _
    have hsq_pos : 0 < Real.sqrt (α / 2) := Real.sqrt_pos.mpr (by positivity)
    have hexpand : (Real.sqrt (α / 2) * ‖z‖ - R / (2 * Real.sqrt (α / 2))) ^ 2 =
        (α / 2) * ‖z‖ ^ 2 - R * ‖z‖ + R ^ 2 / (2 * α) := by
      field_simp [hsq_pos.ne']
      rw [Real.sq_sqrt (by positivity)]
      ring
    linarith

private lemma inner_expVec_weylOp_expVec {H : Type u} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (u v z : H) :
    ⟪expVec u, weylOp z (expVec v)⟫_ℂ =
      Complex.exp (-(((‖z‖ ^ 2 : ℝ) : ℂ) / 2) + ⟪u, z⟫_ℂ - ⟪z, v⟫_ℂ + ⟪u, v⟫_ℂ) := by
  rw [weylOp_expVec, inner_smul_right, inner_expVec, ← Complex.exp_add, inner_add_right]
  congr 1
  ring

private lemma norm_inner_expVec_weylOp_expVec_le {H : Type u} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (u' v' z : H) :
    ‖⟪expVec u', weylOp z (expVec v')⟫_ℂ‖ ≤
      Real.exp ((⟪u', v'⟫_ℂ).re) *
        Real.exp (-(1 / 2 : ℝ) * ‖z‖ ^ 2 + (‖u'‖ + ‖v'‖) * ‖z‖) := by
  rw [inner_expVec_weylOp_expVec, Complex.norm_exp, ← Real.exp_add]
  refine Real.exp_le_exp.mpr ?_
  simp only [Complex.add_re, Complex.sub_re, Complex.neg_re, Complex.div_ofNat_re,
    Complex.ofReal_re]
  have h1 : (⟪u', z⟫_ℂ).re ≤ ‖u'‖ * ‖z‖ :=
    (Complex.re_le_norm _).trans (norm_inner_le_norm u' z)
  have h2 : -(⟪z, v'⟫_ℂ).re ≤ ‖v'‖ * ‖z‖ := by
    have := (abs_re_le_norm ⟪z, v'⟫_ℂ).trans (norm_inner_le_norm z v')
    rw [abs_le] at this
    linarith
  linarith

/-- **Glauber Coherent-State Schur Orthogonality** on `SymFock (EuclideanSpace ℂ (Fin n))`:
`(1 / π ^ n) * ∫ z, conj ⟪e(u'), W(z) e(v')⟫ * ⟪e(u), W(z) e(v)⟫` equals
`⟪e(u), e(u')⟫ * ⟪e(v'), e(v)⟫`. -/
theorem integral_conj_inner_weylOp_mul_inner_weylOp (n : ℕ)
    (u v u' v' : EuclideanSpace ℂ (Fin n)) :
    (1 / (Real.pi : ℂ) ^ n) *
        (∫ z : EuclideanSpace ℂ (Fin n),
          conj ⟪expVec u', weylOp z (expVec v')⟫_ℂ * ⟪expVec u, weylOp z (expVec v)⟫_ℂ) =
      ⟪expVec u, expVec u'⟫_ℂ * ⟪expVec v', expVec v⟫_ℂ := by
  let a : Fin n → ℂ := fun j ↦ conj (u.ofLp j) - conj (v'.ofLp j)
  let b : Fin n → ℂ := fun j ↦ u'.ofLp j - v.ofLp j
  let c : ℂ := ⟪u, v⟫_ℂ + ⟪v', u'⟫_ℂ
  have hprod : (fun z : EuclideanSpace ℂ (Fin n) ↦
      conj ⟪expVec u', weylOp z (expVec v')⟫_ℂ * ⟪expVec u, weylOp z (expVec v)⟫_ℂ) =
      fun z : EuclideanSpace ℂ (Fin n) ↦
        Complex.exp (-((1 : ℝ) : ℂ) * ((‖z‖ ^ 2 : ℝ) : ℂ) +
          (∑ j : Fin n, (a j * z.ofLp j + b j * conj (z.ofLp j))) + c) := by
    ext z
    rw [inner_expVec_weylOp_expVec, inner_expVec_weylOp_expVec, ← Complex.exp_conj,
      ← Complex.exp_add]
    congr 1
    have hconj_exp : conj (-(((‖z‖ ^ 2 : ℝ) : ℂ) / 2) + ⟪u', z⟫_ℂ - ⟪z, v'⟫_ℂ + ⟪u', v'⟫_ℂ) =
        -(((‖z‖ ^ 2 : ℝ) : ℂ) / 2) + ⟪z, u'⟫_ℂ - ⟪v', z⟫_ℂ + ⟪v', u'⟫_ℂ := by
      rw [map_add, map_sub, map_add, map_neg, map_div₀, Complex.conj_ofReal, map_ofNat,
        inner_conj_symm z u', inner_conj_symm v' z, inner_conj_symm v' u']
    rw [hconj_exp, Complex.ofReal_one]
    have hlin : ⟪z, u'⟫_ℂ - ⟪v', z⟫_ℂ + ⟪u, z⟫_ℂ - ⟪z, v⟫_ℂ =
        ∑ j : Fin n, (a j * z.ofLp j + b j * conj (z.ofLp j)) := by
      simp only [PiLp.inner_apply, RCLike.inner_apply, a, b]
      rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    dsimp only [c]
    linear_combination hlin
  rw [hprod, integral_euclidComplex_gaussian_linear n zero_lt_one a b c]
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'
  have hab : (∑ j : Fin n, a j * b j) / ((1 : ℝ) : ℂ) + c = ⟪u, u'⟫_ℂ + ⟪v', v⟫_ℂ := by
    simp only [Complex.ofReal_one, div_one, a, b, c, PiLp.inner_apply, RCLike.inner_apply]
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [div_one, Complex.ofReal_pow, hab, Complex.exp_add, ← inner_expVec, ← inner_expVec]
  field_simp [hpi]

private lemma integrable_conj_inner_weylOp_smul (n : ℕ)
    (u' v' : EuclideanSpace ℂ (Fin n)) (Ψ : SymFock (EuclideanSpace ℂ (Fin n))) :
    Integrable (fun z : EuclideanSpace ℂ (Fin n) ↦
      conj ⟪expVec u', weylOp z (expVec v')⟫_ℂ • weylOp z Ψ) volume := by
  have hcont : Continuous (fun z : EuclideanSpace ℂ (Fin n) ↦
      conj ⟪expVec u', weylOp z (expVec v')⟫_ℂ • weylOp z Ψ) :=
    (Complex.continuous_conj.comp (continuous_const.inner (continuous_weylOp_apply _))).smul
      (continuous_weylOp_apply Ψ)
  refine (integrable_exp_neg_mul_norm_sq_add n (α := 1 / 2) (by norm_num)
    (‖u'‖ + ‖v'‖) (Real.exp ((⟪u', v'⟫_ℂ).re) * ‖Ψ‖)).mono' hcont.aestronglyMeasurable
    (ae_of_all _ fun z ↦ ?_)
  rw [norm_smul, RCLike.norm_conj, LinearIsometryEquiv.norm_map]
  exact (mul_le_mul_of_nonneg_right (norm_inner_expVec_weylOp_expVec_le u' v' z)
    (norm_nonneg Ψ)).trans_eq (by ring)

/-- **Strong Weyl Rank-One Inversion** on `SymFock (EuclideanSpace ℂ (Fin n))`:
`(1 / π ^ n) • ∫ z, conj ⟪e(u'), W(z) e(v')⟫ • W(z) Ψ = ⟪e(v'), Ψ⟫ • e(u')`. -/
theorem strongIntegral_weylOp_eq_rankOne_expVec (n : ℕ)
    (u' v' : EuclideanSpace ℂ (Fin n)) (Ψ : SymFock (EuclideanSpace ℂ (Fin n))) :
    (1 / (Real.pi : ℂ) ^ n) •
        (∫ z : EuclideanSpace ℂ (Fin n),
          conj ⟪expVec u', weylOp z (expVec v')⟫_ℂ • weylOp z Ψ) =
      ⟪expVec v', Ψ⟫_ℂ • expVec u' := by
  let M : ℝ := (1 / Real.pi ^ n) *
    ∫ z : EuclideanSpace ℂ (Fin n),
      Real.exp ((⟪u', v'⟫_ℂ).re) * Real.exp (-(1 / 2 : ℝ) * ‖z‖ ^ 2 + (‖u'‖ + ‖v'‖) * ‖z‖)
  have hbound : ∀ Φ : SymFock (EuclideanSpace ℂ (Fin n)),
      ‖(1 / (Real.pi : ℂ) ^ n) •
        (∫ z : EuclideanSpace ℂ (Fin n),
          conj ⟪expVec u', weylOp z (expVec v')⟫_ℂ • weylOp z Φ)‖ ≤ |M| * ‖Φ‖ := fun Φ ↦ by
    have hpi_nn : 0 ≤ 1 / Real.pi ^ n := by positivity
    have hint_g := integrable_exp_neg_mul_norm_sq_add n (α := 1 / 2) (by norm_num)
      (‖u'‖ + ‖v'‖) (Real.exp ((⟪u', v'⟫_ℂ).re))
    have hnorm_int : ‖∫ z : EuclideanSpace ℂ (Fin n),
        conj ⟪expVec u', weylOp z (expVec v')⟫_ℂ • weylOp z Φ‖ ≤
        (∫ z : EuclideanSpace ℂ (Fin n),
          Real.exp ((⟪u', v'⟫_ℂ).re) *
            Real.exp (-(1 / 2 : ℝ) * ‖z‖ ^ 2 + (‖u'‖ + ‖v'‖) * ‖z‖)) * ‖Φ‖ := by
      rw [← integral_mul_const]
      refine (norm_integral_le_integral_norm _).trans (integral_mono
        (integrable_conj_inner_weylOp_smul n u' v' Φ).norm (hint_g.mul_const ‖Φ‖) fun z ↦ ?_)
      rw [norm_smul, RCLike.norm_conj, LinearIsometryEquiv.norm_map]
      exact mul_le_mul_of_nonneg_right (norm_inner_expVec_weylOp_expVec_le u' v' z)
        (norm_nonneg Φ)
    have h1pi : ‖(1 / (Real.pi : ℂ) ^ n)‖ = 1 / Real.pi ^ n := by
      rw [norm_div, norm_one, norm_pow, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le]
    rw [norm_smul, h1pi]
    calc (1 / Real.pi ^ n) * ‖∫ z, conj ⟪expVec u', weylOp z (expVec v')⟫_ℂ • weylOp z Φ‖
        ≤ (1 / Real.pi ^ n) * ((∫ z, Real.exp ((⟪u', v'⟫_ℂ).re) *
            Real.exp (-(1 / 2 : ℝ) * ‖z‖ ^ 2 + (‖u'‖ + ‖v'‖) * ‖z‖)) * ‖Φ‖) :=
          mul_le_mul_of_nonneg_left hnorm_int hpi_nn
      _ = M * ‖Φ‖ := by dsimp [M]; ring
      _ ≤ |M| * ‖Φ‖ := mul_le_mul_of_nonneg_right (le_abs_self M) (norm_nonneg Φ)
  let L : SymFock (EuclideanSpace ℂ (Fin n)) →L[ℂ] SymFock (EuclideanSpace ℂ (Fin n)) :=
    LinearMap.mkContinuous
      { toFun := fun Φ ↦ (1 / (Real.pi : ℂ) ^ n) •
          ∫ z : EuclideanSpace ℂ (Fin n),
            conj ⟪expVec u', weylOp z (expVec v')⟫_ℂ • weylOp z Φ
        map_add' := fun Φ₁ Φ₂ ↦ by
          have hadd : (fun z : EuclideanSpace ℂ (Fin n) ↦
              conj ⟪expVec u', weylOp z (expVec v')⟫_ℂ • weylOp z (Φ₁ + Φ₂)) =
              fun z ↦ conj ⟪expVec u', weylOp z (expVec v')⟫_ℂ • weylOp z Φ₁ +
                conj ⟪expVec u', weylOp z (expVec v')⟫_ℂ • weylOp z Φ₂ := by
            ext z; rw [map_add, smul_add]
          rw [hadd, integral_add (integrable_conj_inner_weylOp_smul n u' v' Φ₁)
            (integrable_conj_inner_weylOp_smul n u' v' Φ₂), smul_add]
        map_smul' := fun c Φ ↦ by
          have hsm : (fun z : EuclideanSpace ℂ (Fin n) ↦
              conj ⟪expVec u', weylOp z (expVec v')⟫_ℂ • weylOp z (c • Φ)) =
              fun z ↦ c • (conj ⟪expVec u', weylOp z (expVec v')⟫_ℂ • weylOp z Φ) := by
            ext z; rw [map_smul, smul_comm]
          rw [hsm, integral_smul, smul_comm, RingHom.id_apply] }
      |M| hbound
  have hL_eq : L = rankOne ℂ (expVec u') (expVec v') := by
    refine hom_ext_expVec fun v ↦ ?_
    refine eq_of_forall_inner_expVec_right fun u ↦ ?_
    rw [← inner_conj_symm (L (expVec v)), ← inner_conj_symm (rankOne ℂ (expVec u') (expVec v') _)]
    congr 1
    let φ_u : SymFock (EuclideanSpace ℂ (Fin n)) →L[ℝ] ℂ :=
      (innerSL ℂ (expVec u)).restrictScalars ℝ
    have hcomm := φ_u.integral_comp_comm (integrable_conj_inner_weylOp_smul n u' v' (expVec v))
    change ⟪expVec u, (1 / (Real.pi : ℂ) ^ n) •
      ∫ z, conj ⟪expVec u', weylOp z (expVec v')⟫_ℂ • weylOp z (expVec v)⟫_ℂ =
      ⟪expVec u, rankOne ℂ (expVec u') (expVec v') (expVec v)⟫_ℂ
    rw [inner_smul_right, ← show φ_u _ = ⟪expVec u, ∫ z, _⟫_ℂ from rfl, ← hcomm]
    have hfun : (fun z : EuclideanSpace ℂ (Fin n) ↦
        φ_u (conj ⟪expVec u', weylOp z (expVec v')⟫_ℂ • weylOp z (expVec v))) =
        fun z ↦ conj ⟪expVec u', weylOp z (expVec v')⟫_ℂ *
          ⟪expVec u, weylOp z (expVec v)⟫_ℂ := by
      ext z; change ⟪expVec u, _ • _⟫_ℂ = _; rw [inner_smul_right]
    rw [hfun, integral_conj_inner_weylOp_mul_inner_weylOp, rankOne_apply,
      inner_smul_right, mul_comm]
  exact DFunLike.congr_fun hL_eq Ψ

/-- **Scalar Weyl Inversion Formula** for trace-class operators on
`SymFock (EuclideanSpace ℂ (Fin n))`:
`(1 / π ^ n) * ∫ z, conj ⟪e(u'), W(z) e(v')⟫ * quantumCharFun ρ z = ⟪e(v'), ρ (e(u'))⟫`. -/
theorem integral_conj_inner_weylOp_mul_quantumCharFun (n : ℕ)
    {ρ : SymFock (EuclideanSpace ℂ (Fin n)) →L[ℂ] SymFock (EuclideanSpace ℂ (Fin n))}
    (hρ : ρ ∈ ((TauCeti.OperatorIdealFamily.traceClass ℂ).operatorGauge
      (SymFock (EuclideanSpace ℂ (Fin n)))
      (SymFock (EuclideanSpace ℂ (Fin n)))).finiteSubmodule)
    (u' v' : EuclideanSpace ℂ (Fin n)) :
    (1 / (Real.pi : ℂ) ^ n) *
        (∫ z : EuclideanSpace ℂ (Fin n),
          conj ⟪expVec u', weylOp z (expVec v')⟫_ℂ * quantumCharFun ρ z) =
      ⟪expVec v', ρ (expVec u')⟫_ℂ := by
  obtain ⟨S₁, S₂, hS₁, hS₂, hρ_eq, _, _, _⟩ :=
    ContinuousLinearMap.exists_isHilbertSchmidt_adjoint_comp_of_mem_traceClass hρ
  subst hρ_eq
  obtain ⟨ι, b, _⟩ := exists_hilbertBasis ℂ (SymFock (EuclideanSpace ℂ (Fin n)))
  have hs1 := hS₁.adjoint.summable_norm_sq_apply b
  have hs2 := hS₂.adjoint.summable_norm_sq_apply b
  let w : ι → ℝ := fun i ↦ ‖S₁.adjoint (b i)‖ * ‖S₂.adjoint (b i)‖
  have hw_sum : Summable w := by
    refine Summable.of_nonneg_of_le (fun i ↦ by dsimp [w]; positivity) (fun i ↦ ?_) (hs1.add hs2)
    dsimp [w]
    nlinarith [sq_nonneg (‖S₁.adjoint (b i)‖ - ‖S₂.adjoint (b i)‖)]
  let supp := Function.support w
  let _ : Countable supp := hw_sum.countable_support
  let F : ι → EuclideanSpace ℂ (Fin n) → ℂ := fun i z ↦
    conj ⟪expVec u', weylOp z (expVec v')⟫_ℂ *
      ⟪S₁.adjoint (b i), weylOp z (S₂.adjoint (b i))⟫_ℂ
  have hF_zero_off : ∀ (i : ι), i ∉ supp → ∀ z, F i z = 0 := fun i hi z ↦ by
    have hw0 : w i = 0 := Function.notMem_support.mp hi
    have hnorm0 : ‖F i z‖ ≤ 0 := by
      dsimp [F]
      rw [norm_mul]
      have h_in : ‖⟪S₁.adjoint (b i), weylOp z (S₂.adjoint (b i))⟫_ℂ‖ = 0 := by
        refine le_antisymm ((norm_inner_le_norm _ _).trans_eq ?_) (norm_nonneg _)
        rw [LinearIsometryEquiv.norm_map]
        exact hw0
      rw [h_in, mul_zero]
    exact norm_le_zero_iff.mp hnorm0
  have hterm_eq : ∀ z : EuclideanSpace ℂ (Fin n),
      conj ⟪expVec u', weylOp z (expVec v')⟫_ℂ * quantumCharFun (S₂.adjoint ∘L S₁) z =
        ∑' j : supp, F j.1 z := fun z ↦ by
    have hq_eq : quantumCharFun (S₂.adjoint ∘L S₁) z =
        ∑' i : ι, ⟪S₁.adjoint (b i), weylOp z (S₂.adjoint (b i))⟫_ℂ := by
      have hcomm := hS₂.adjoint.operatorTrace_comp_comm (hS₁.comp_right (weylCLM z))
      have hassoc : (S₂.adjoint ∘L S₁) ∘L weylCLM z = S₂.adjoint ∘L (S₁ ∘L weylCLM z) := by
        ext ξ; rfl
      have hmem2 : (S₁ ∘L weylCLM z) ∘L S₂.adjoint ∈
          ((TauCeti.OperatorIdealFamily.traceClass ℂ).operatorGauge
            (SymFock (EuclideanSpace ℂ (Fin n)))
            (SymFock (EuclideanSpace ℂ (Fin n)))).finiteSubmodule :=
        (hS₁.comp_right (weylCLM z)).comp_mem_traceClass hS₂.adjoint
      rw [quantumCharFun_def, hassoc, hcomm,
        ← ContinuousLinearMap.tsum_inner_apply_eq_operatorTrace_of_mem_traceClass hmem2 b]
      refine tsum_congr fun i ↦ ?_
      change ⟪b i, S₁ (weylCLM z (S₂.adjoint (b i)))⟫_ℂ = _
      rw [weylCLM_apply, ← ContinuousLinearMap.adjoint_inner_left]
    rw [hq_eq, ← tsum_mul_left]
    symm
    exact tsum_subtype_eq_of_support_subset fun i hi ↦
      by_contra fun hns ↦ hi (hF_zero_off i hns z)
  let G : EuclideanSpace ℂ (Fin n) → ℝ := fun z ↦
    Real.exp ((⟪u', v'⟫_ℂ).re) * Real.exp (-(1 / 2 : ℝ) * ‖z‖ ^ 2 + (‖u'‖ + ‖v'‖) * ‖z‖)
  have hG_int : Integrable G volume :=
    integrable_exp_neg_mul_norm_sq_add n (α := 1 / 2) (by norm_num)
      (‖u'‖ + ‖v'‖) (Real.exp ((⟪u', v'⟫_ℂ).re))
  have hG_nn : ∀ z, 0 ≤ G z := fun z ↦ by dsimp [G]; positivity
  have hF_bound : ∀ (i : ι) (z : EuclideanSpace ℂ (Fin n)), ‖F i z‖ ≤ w i * G z := fun i z ↦ by
    dsimp [F, G, w]
    rw [norm_mul, RCLike.norm_conj]
    have h_in : ‖⟪S₁.adjoint (b i), weylOp z (S₂.adjoint (b i))⟫_ℂ‖ ≤
        ‖S₁.adjoint (b i)‖ * ‖S₂.adjoint (b i)‖ :=
      (norm_inner_le_norm _ _).trans_eq (by rw [LinearIsometryEquiv.norm_map])
    exact (mul_le_mul (norm_inner_expVec_weylOp_expVec_le u' v' z) h_in (norm_nonneg _)
      (by positivity)).trans_eq (mul_comm _ _)
  have hF_meas : ∀ j : supp, AEStronglyMeasurable (F j.1) volume := fun j ↦
    ((Complex.continuous_conj.comp (continuous_const.inner (continuous_weylOp_apply _))).mul
      (continuous_const.inner (continuous_weylOp_apply _))).aestronglyMeasurable
  have htsum_ne : (∑' j : supp, ∫⁻ z, ‖F j.1 z‖ₑ ∂volume) ≠ ∞ := by
    have hG_meas : Measurable (fun z ↦ ENNReal.ofReal (G z)) :=
      ENNReal.measurable_ofReal.comp
        ((continuous_const.mul (Real.continuous_exp.comp
          ((continuous_const.mul (continuous_norm.pow 2)).add
            (continuous_const.mul continuous_norm))))).measurable
    have hG_fin : (∫⁻ z, ENNReal.ofReal (G z) ∂volume) < ∞ := by
      refine (lintegral_mono fun z ↦ ?_).trans_lt hG_int.hasFiniteIntegral
      rw [Real.eNorm_eq_ofReal (hG_nn z)]
    have hw_sub : Summable fun j : supp ↦ w j.1 :=
      hw_sum.comp_injective Subtype.val_injective
    have hw_fin : (∑' j : supp, ENNReal.ofReal (w j.1)) < ∞ := by
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun j ↦ by dsimp [w]; positivity) hw_sub]
      exact ENNReal.ofReal_lt_top
    refine ne_of_lt (lt_of_le_of_lt (b := (∑' j : supp, ENNReal.ofReal (w j.1)) *
        ∫⁻ z, ENNReal.ofReal (G z) ∂volume) ?_ (ENNReal.mul_lt_top hw_fin hG_fin))
    rw [← ENNReal.tsum_mul_right]
    refine tsum_le_tsum fun j ↦ ?_
    rw [← lintegral_const_mul _ hG_meas]
    refine lintegral_mono fun z ↦ ?_
    rw [← ENNReal.ofReal_mul (by dsimp [w]; positivity), ← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal (hF_bound j.1 z)
  simp_rw [hterm_eq]
  rw [integral_tsum hF_meas htsum_ne, ← tsum_mul_left]
  have h_each : ∀ i : ι,
      (1 / (Real.pi : ℂ) ^ n) * (∫ z, F i z) =
        ⟪S₂ (expVec v'), b i⟫_ℂ * ⟪b i, S₁ (expVec u')⟫_ℂ := fun i ↦ by
    let φ_i : SymFock (EuclideanSpace ℂ (Fin n)) →L[ℝ] ℂ :=
      (innerSL ℂ (S₁.adjoint (b i))).restrictScalars ℝ
    have hcomm := φ_i.integral_comp_comm
      (integrable_conj_inner_weylOp_smul n u' v' (S₂.adjoint (b i)))
    have hfun : (fun z ↦ φ_i (conj ⟪expVec u', weylOp z (expVec v')⟫_ℂ •
        weylOp z (S₂.adjoint (b i)))) = F i := by
      ext z; change ⟪S₁.adjoint (b i), _ • _⟫_ℂ = _; rw [inner_smul_right]
    rw [← hfun, hcomm]
    change (1 / (Real.pi : ℂ) ^ n) *
      ⟪S₁.adjoint (b i), ∫ z, conj ⟪expVec u', weylOp z (expVec v')⟫_ℂ •
        weylOp z (S₂.adjoint (b i))⟫_ℂ = _
    rw [← inner_smul_right, strongIntegral_weylOp_eq_rankOne_expVec, inner_smul_right,
      ContinuousLinearMap.adjoint_inner_right, ContinuousLinearMap.adjoint_inner_left]
  let gInt : ι → ℂ := fun i ↦ (1 / (Real.pi : ℂ) ^ n) * ∫ z, F i z
  have hsub_eq : (∑' j : supp, gInt j.1) = ∑' i : ι, gInt i := by
    refine tsum_subtype_eq_of_support_subset fun i hi ↦ ?_
    by_contra hns
    apply hi
    have h0 : F i = 0 := funext (hF_zero_off i hns)
    simp [gInt, h0]
  change (∑' j : supp, gInt j.1) = _
  rw [hsub_eq]
  simp_rw [gInt, h_each]
  rw [b.tsum_inner_mul_inner, ContinuousLinearMap.coe_comp, Function.comp_apply,
    ContinuousLinearMap.adjoint_inner_right]

/-- **Injectivity of the Quantum Characteristic Function** on trace-class operators on
`SymFock (EuclideanSpace ℂ (Fin n))`: if `quantumCharFun ρ₁ = quantumCharFun ρ₂`, then `ρ₁ = ρ₂`. -/
theorem eq_of_quantumCharFun_eq {n : ℕ}
    {ρ₁ ρ₂ : SymFock (EuclideanSpace ℂ (Fin n)) →L[ℂ] SymFock (EuclideanSpace ℂ (Fin n))}
    (hρ₁ : ρ₁ ∈ ((TauCeti.OperatorIdealFamily.traceClass ℂ).operatorGauge
      (SymFock (EuclideanSpace ℂ (Fin n)))
      (SymFock (EuclideanSpace ℂ (Fin n)))).finiteSubmodule)
    (hρ₂ : ρ₂ ∈ ((TauCeti.OperatorIdealFamily.traceClass ℂ).operatorGauge
      (SymFock (EuclideanSpace ℂ (Fin n)))
      (SymFock (EuclideanSpace ℂ (Fin n)))).finiteSubmodule)
    (heq : ∀ z : EuclideanSpace ℂ (Fin n), quantumCharFun ρ₁ z = quantumCharFun ρ₂ z) :
    ρ₁ = ρ₂ := by
  refine hom_ext_expVec fun u' ↦ ?_
  refine eq_of_forall_inner_expVec_right fun v' ↦ ?_
  rw [← inner_conj_symm (ρ₁ (expVec u')), ← inner_conj_symm (ρ₂ (expVec u'))]
  congr 1
  rw [← integral_conj_inner_weylOp_mul_quantumCharFun n hρ₁ u' v',
    ← integral_conj_inner_weylOp_mul_quantumCharFun n hρ₂ u' v']
  simp_rw [heq]

end FiniteModeInversion

end SymmetricFock

end
