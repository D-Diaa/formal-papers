module

public import PaperLib.Analysis.NonlinearKineticDecoupling.LandauDampingWitnesses

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import TauCeti.MeasureTheory.Measure.Haar.UnitAddTorus

/-!
# Velocity-Weighted Gevrey–Fourier Bounds for Landau Damping Witnesses

Under standard Lean axioms, velocity-weighted Maxwellian Fourier bounds and Gevrey–Sobolev
witnesses supporting
`IsMouhotVillaniEquilibrium` and `IsMouhotVillaniInitialPerturbation` in
`PaperLib.Analysis.NonlinearKineticDecoupling.LandauDamping`.

## Main declarations

- `MeasureTheory.integrable_norm_pow_standardMaxwellian`: integrability of
  $v \mapsto \lVert v \rVert^{2m} \mathcal{M}(v)$ on $\mathbb{R}^d$ for all $d, m \in \mathbb{N}$.
- `MeasureTheory.exists_bound_fourier_norm_pow_standardMaxwellian`: pointwise Gaussian-polynomial
  decay bound on $\mathcal{F}(\lVert v \rVert^{2m} \mathcal{M})$.
- `MeasureTheory.integrable_fourier_norm_pow_gevrey_standardMaxwellian`: finiteness of the
  Gevrey-$(\lambda_0, \mu_0; \nu)$ Fourier integral of $\lVert v \rVert^{2m} \mathcal{M}$ for
  every $d, m \in \mathbb{N}$ and $\nu \in [0, 1]$.
- `MeasureTheory.contDiff_mvCosPerturbation_add`: $C^\infty$ phase-space smoothness of the
  lifted spatial cosine perturbation `mvCosPerturbation c`.
- `MeasureTheory.phaseFourierTransform_norm_sq_mvCosPerturbation`,
  `MeasureTheory.gevreySobolevENorm_norm_sq_mvCosPerturbation`,
  `MeasureTheory.memGevreySobolev_norm_sq_mvCosPerturbation`,
  `MeasureTheory.gevreySobolevNorm_norm_sq_mvCosPerturbation`: mixed Fourier transform,
  Gevrey–Sobolev membership, and homogeneity for
  $(x, v) \mapsto \lVert v \rVert^2 \cdot \mathrm{mvCosPerturbation}(c, x, v)$.

- `MeasureTheory.not_contDiff_indicator_zero`: non-smoothness of the point-indicator perturbation
  on $\mathbb{R} \times \mathbb{R}$.
- `MeasureTheory.integral_casimir_of_lintegral_eq`,
  `MeasureTheory.integrable_casimir_of_lintegral_sq`: pure measure-theoretic Casimir integral
  identities from pushforward `lintegral` equality.

## Source correspondence

- `\label{thm:w2m014-mouhot-villani-landau-damping}`: velocity-weighted Gevrey–Sobolev witness
  infrastructure for `standardMaxwellian` and `mvCosPerturbation`.
-/

@[expose] public section

open Complex Real FourierTransform Filter Set
open scoped ENNReal ContDiff RealInnerProductSpace

namespace MeasureTheory

/-- Even-power velocity moment $v \mapsto \lVert v \rVert^{2m} \mathcal{M}(v)$ is integrable on
$\mathbb{R}^d$ for all $d, m \in \mathbb{N}$. -/
lemma integrable_norm_pow_standardMaxwellian (d m : ℕ) :
    Integrable (fun v : EuclideanSpace ℝ (Fin d) ↦ ‖v‖ ^ (2 * m) * standardMaxwellian d v)
      volume := by
  refine (integrable_rpow_norm_standardMaxwellian d m).mono'
    (Continuous.aestronglyMeasurable ((continuous_norm.pow _).mul
      (contDiff_standardMaxwellian d).continuous)) (.of_forall fun v ↦ ?_)
  have hM : 0 ≤ standardMaxwellian d v := (globalMaxwellian_pos (u := 0) one_pos one_pos v).le
  rw [Real.norm_of_nonneg (by positivity), Real.rpow_natCast, pow_mul]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (sq_nonneg _) (by linarith) m) hM

private lemma exists_coeffs_fourier_neg_norm_sq_pow_exp (d m : ℕ) :
    ∃ c : Fin (m + 1) → ℝ, ∀ b ∈ Set.Ioo (1 / 4 : ℝ) 1, ∀ η : EuclideanSpace ℝ (Fin d),
      (∫ v : EuclideanSpace ℝ (Fin d),
          ((((-‖v‖ ^ 2) ^ m * Real.exp (-b * ‖v‖ ^ 2) : ℝ) : ℂ)) *
            Complex.exp (-2 * Real.pi * Complex.I * ((inner ℝ v η : ℝ) : ℂ))) =
        ((∑ j : Fin (m + 1), c j * b ^ (-(d : ℝ) / 2 - (m + j.1 : ℕ)) *
          (‖η‖ ^ 2) ^ j.1 * Real.exp (-Real.pi ^ 2 * ‖η‖ ^ 2 / b) : ℝ) : ℂ) := by
  induction m with
  | zero =>
    refine ⟨fun _ ↦ Real.pi ^ ((d : ℝ) / 2), fun b hb η ↦ ?_⟩
    have hb0 : 0 < b := by linarith [hb.1]
    have hF := fourier_gaussian_innerProductSpace (V := EuclideanSpace ℝ (Fin d))
      (b := (b : ℂ)) (by simpa using hb0) η
    rw [Real.fourier_eq] at hF
    have hL : (∫ v : EuclideanSpace ℝ (Fin d),
          ((((-‖v‖ ^ 2) ^ 0 * Real.exp (-b * ‖v‖ ^ 2) : ℝ) : ℂ)) *
            Complex.exp (-2 * Real.pi * Complex.I * ((inner ℝ v η : ℝ) : ℂ))) =
        ∫ v : EuclideanSpace ℝ (Fin d),
          Real.fourierChar (-inner ℝ v η) • Complex.exp (-(b : ℂ) * (‖v‖ : ℂ) ^ 2) :=
      integral_congr_ae (.of_forall fun v ↦ by
        dsimp only
        rw [Circle.smul_def, smul_eq_mul, Real.fourierChar_apply]
        simp only [pow_zero, one_mul, Complex.ofReal_exp]
        rw [show (-(b : ℂ) * (‖v‖ : ℂ) ^ 2) = ((-b * ‖v‖ ^ 2 : ℝ) : ℂ) by push_cast; ring,
          show ((2 * Real.pi * -inner ℝ v η : ℝ) : ℂ) * Complex.I =
            -2 * Real.pi * Complex.I * ((inner ℝ v η : ℝ) : ℂ) by push_cast; ring, mul_comm])
    rw [hL, hF, Fin.sum_univ_one]
    simp only [finrank_euclideanSpace, Fintype.card_fin, Fin.val_zero, add_zero, Nat.cast_zero,
      sub_zero, pow_zero, mul_one, Complex.ofReal_mul, Complex.ofReal_exp]
    have hpow : ((Real.pi : ℂ) / (b : ℂ)) ^ ((d : ℂ) / 2) =
        ((Real.pi ^ ((d : ℝ) / 2) : ℝ) : ℂ) * ((b ^ (-(d : ℝ) / 2) : ℝ) : ℂ) := by
      have hr : (Real.pi / b) ^ ((d : ℝ) / 2) = Real.pi ^ ((d : ℝ) / 2) * b ^ (-(d : ℝ) / 2) := by
        rw [Real.div_rpow Real.pi_pos.le hb0.le, div_eq_mul_inv, ← Real.rpow_neg hb0.le, ← neg_div]
      rw [show (Real.pi : ℂ) / (b : ℂ) = ((Real.pi / b : ℝ) : ℂ) by push_cast; ring,
        show ((d : ℂ) / 2) = (((d : ℝ) / 2 : ℝ) : ℂ) by push_cast; ring,
        ← Complex.ofReal_cpow (by positivity), hr, Complex.ofReal_mul]
    rw [hpow]
    congr 1; push_cast; ring
  | succ m ih =>
    obtain ⟨c, hc⟩ := ih
    let c' : Fin (m + 2) → ℝ := fun j ↦
      (if hj : j.1 < m + 1 then c ⟨j.1, hj⟩ * (-(d : ℝ) / 2 - (m + j.1 : ℕ)) else 0) +
      (if hj : 0 < j.1 then c ⟨j.1 - 1, by omega⟩ * Real.pi ^ 2 else 0)
    refine ⟨c', fun b hb η ↦ ?_⟩
    have hb0 : 0 < b := by linarith [hb.1]
    have hs : Set.Ioo (1 / 4 : ℝ) 1 ∈ nhds b := Ioo_mem_nhds hb.1 hb.2
    let eη : EuclideanSpace ℝ (Fin d) → ℂ := fun v ↦
      Complex.exp (-2 * Real.pi * Complex.I * ((inner ℝ v η : ℝ) : ℂ))
    have heη_norm : ∀ v, ‖eη v‖ = 1 := fun v ↦ by
      dsimp only [eη]
      rw [show (-2 * Real.pi * Complex.I * ((inner ℝ v η : ℝ) : ℂ)) =
        ((-2 * Real.pi * inner ℝ v η : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I]
    let F : ℝ → EuclideanSpace ℝ (Fin d) → ℂ := fun t v ↦
      ((((-‖v‖ ^ 2) ^ m * Real.exp (-t * ‖v‖ ^ 2) : ℝ) : ℂ)) * eη v
    let F' : ℝ → EuclideanSpace ℝ (Fin d) → ℂ := fun t v ↦
      ((((-‖v‖ ^ 2) ^ (m + 1) * Real.exp (-t * ‖v‖ ^ 2) : ℝ) : ℂ)) * eη v
    have hdom : ∀ k : ℕ, Integrable (fun v : EuclideanSpace ℝ (Fin d) ↦
        (1 + ‖v‖ ^ 2) ^ (k : ℝ) * Real.exp (-(1 / 4 : ℝ) * ‖v‖ ^ 2)) volume := fun k ↦
      integrable_rpow_norm_rexp_neg_mul_sq (d := d) (by norm_num : (0 : ℝ) < 1 / 4) k
    have hbound : ∀ (k : ℕ) (t : ℝ), 1 / 4 < t → ∀ v : EuclideanSpace ℝ (Fin d),
        ‖((((-‖v‖ ^ 2) ^ k * Real.exp (-t * ‖v‖ ^ 2) : ℝ) : ℂ)) * eη v‖ ≤
          (1 + ‖v‖ ^ 2) ^ (k : ℝ) * Real.exp (-(1 / 4 : ℝ) * ‖v‖ ^ 2) := fun k t ht v ↦ by
      rw [norm_mul, heη_norm, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_pow,
        abs_neg, abs_of_nonneg (sq_nonneg _), abs_of_nonneg (Real.exp_pos _).le, Real.rpow_natCast]
      exact mul_le_mul (pow_le_pow_left₀ (sq_nonneg _) (by linarith) k)
        (Real.exp_le_exp.mpr (by nlinarith [sq_nonneg ‖v‖])) (Real.exp_pos _).le (by positivity)
    have hFb_int : Integrable (F b) volume :=
      (hdom m).mono' (Continuous.aestronglyMeasurable (by dsimp only [F, eη]; fun_prop))
        (.of_forall fun v ↦ hbound m b hb.1 v)
    have hdL : HasDerivAt (fun t ↦ ∫ v, F t v) (∫ v, F' b v) b :=
      (hasDerivAt_integral_of_dominated_loc_of_deriv_le hs
        (.of_forall fun _ ↦ Continuous.aestronglyMeasurable (by dsimp only [F, eη]; fun_prop))
        hFb_int (Continuous.aestronglyMeasurable (by dsimp only [F', eη]; fun_prop))
        (.of_forall fun v t ht ↦ hbound (m + 1) t ht.1 v) (hdom (m + 1))
        (.of_forall fun v t _ ↦ by
          have hr : HasDerivAt (fun s : ℝ ↦ (-‖v‖ ^ 2) ^ m * Real.exp (-s * ‖v‖ ^ 2))
              ((-‖v‖ ^ 2) ^ (m + 1) * Real.exp (-t * ‖v‖ ^ 2)) t :=
            ((((hasDerivAt_id' t).neg.mul_const (‖v‖ ^ 2)).exp).const_mul _).congr_deriv
              (by simp only [Pi.neg_apply]; rw [pow_succ]; ring)
          exact (hr.ofReal_comp).mul_const (eη v))).2
    have hdR_real : HasDerivAt
        (fun t : ℝ ↦ ∑ j : Fin (m + 1), c j * t ^ (-(d : ℝ) / 2 - (m + j.1 : ℕ)) *
          (‖η‖ ^ 2) ^ j.1 * Real.exp (-Real.pi ^ 2 * ‖η‖ ^ 2 / t))
        (∑ j : Fin (m + 1),
          (c j * (-(d : ℝ) / 2 - (m + j.1 : ℕ)) * b ^ (-(d : ℝ) / 2 - (m + 1 + j.1 : ℕ)) *
              (‖η‖ ^ 2) ^ j.1 * Real.exp (-Real.pi ^ 2 * ‖η‖ ^ 2 / b) +
            c j * Real.pi ^ 2 * b ^ (-(d : ℝ) / 2 - (m + 1 + (j.1 + 1) : ℕ)) *
              (‖η‖ ^ 2) ^ (j.1 + 1) * Real.exp (-Real.pi ^ 2 * ‖η‖ ^ 2 / b))) b := by
      refine HasDerivAt.fun_sum fun j _ ↦ ?_
      set α : ℝ := -(d : ℝ) / 2 - (m + j.1 : ℕ)
      have h1 : HasDerivAt (fun t : ℝ ↦ t ^ α) (α * b ^ (α - 1)) b :=
        Real.hasDerivAt_rpow_const (Or.inl hb0.ne')
      have h2 : HasDerivAt (fun t : ℝ ↦ Real.exp (-Real.pi ^ 2 * ‖η‖ ^ 2 / t))
          (Real.exp (-Real.pi ^ 2 * ‖η‖ ^ 2 / b) *
            (Real.pi ^ 2 * ‖η‖ ^ 2 * (b ^ 2)⁻¹)) b :=
        ((((hasDerivAt_inv hb0.ne').const_mul (-Real.pi ^ 2 * ‖η‖ ^ 2)).exp).congr_of_eventuallyEq
          (.of_forall fun t ↦ by simp [div_eq_mul_inv])).congr_deriv
            (by simp only [div_eq_mul_inv]; ring)
      have hprod : HasDerivAt
          (fun t : ℝ ↦ c j * t ^ α * (‖η‖ ^ 2) ^ j.1 * Real.exp (-Real.pi ^ 2 * ‖η‖ ^ 2 / t))
          ((c j * (‖η‖ ^ 2) ^ j.1) *
            (α * b ^ (α - 1) * Real.exp (-Real.pi ^ 2 * ‖η‖ ^ 2 / b) +
              b ^ α * (Real.exp (-Real.pi ^ 2 * ‖η‖ ^ 2 / b) *
                (Real.pi ^ 2 * ‖η‖ ^ 2 * (b ^ 2)⁻¹)))) b :=
        ((h1.mul h2).const_mul (c j * (‖η‖ ^ 2) ^ j.1)).congr_of_eventuallyEq
          (.of_forall fun t ↦ by dsimp only [Pi.mul_apply]; ring)
      refine hprod.congr_deriv ?_
      have hα1 : -(d : ℝ) / 2 - (m + 1 + j.1 : ℕ) = α - 1 := by dsimp [α]; push_cast; ring
      have hα2 : -(d : ℝ) / 2 - (m + 1 + (j.1 + 1) : ℕ) = α - 2 := by dsimp [α]; push_cast; ring
      have hb2 : b ^ (α - 2) = b ^ α * (b ^ 2)⁻¹ := by
        rw [Real.rpow_sub hb0, Real.rpow_two, div_eq_mul_inv]
      rw [hα1, hα2, hb2, pow_succ]; ring
    have hdR : HasDerivAt (fun t ↦ ∫ v, F t v)
        ((∑ j : Fin (m + 2), c' j * b ^ (-(d : ℝ) / 2 - (m + 1 + j.1 : ℕ)) *
          (‖η‖ ^ 2) ^ j.1 * Real.exp (-Real.pi ^ 2 * ‖η‖ ^ 2 / b) : ℝ) : ℂ) b := by
      have hsum : (∑ j : Fin (m + 2), c' j * b ^ (-(d : ℝ) / 2 - (m + 1 + j.1 : ℕ)) *
            (‖η‖ ^ 2) ^ j.1 * Real.exp (-Real.pi ^ 2 * ‖η‖ ^ 2 / b)) =
          ∑ j : Fin (m + 1),
            (c j * (-(d : ℝ) / 2 - (m + j.1 : ℕ)) * b ^ (-(d : ℝ) / 2 - (m + 1 + j.1 : ℕ)) *
                (‖η‖ ^ 2) ^ j.1 * Real.exp (-Real.pi ^ 2 * ‖η‖ ^ 2 / b) +
              c j * Real.pi ^ 2 * b ^ (-(d : ℝ) / 2 - (m + 1 + (j.1 + 1) : ℕ)) *
                (‖η‖ ^ 2) ^ (j.1 + 1) * Real.exp (-Real.pi ^ 2 * ‖η‖ ^ 2 / b)) := by
        simp_rw [c', add_mul, Finset.sum_add_distrib]
        congr 1
        · rw [Fin.sum_univ_castSucc]
          simp only [Fin.val_castSucc, Fin.is_lt, dite_true, Fin.val_last, lt_self_iff_false,
            dite_false, zero_mul, add_zero]
        · rw [Fin.sum_univ_succ]
          simp only [Fin.val_zero, Nat.not_lt_zero, ↓reduceDIte, zero_mul, zero_add,
            Fin.val_succ, Nat.succ_pos, Nat.add_sub_cancel]
      rw [hsum]
      exact (hdR_real.ofReal_comp).congr_of_eventuallyEq
        (Filter.eventually_of_mem hs fun t ht ↦ hc t ht η)
    exact hdL.unique hdR

private lemma exists_formula_fourier_norm_pow_standardMaxwellian (d m : ℕ) :
    ∃ a : Fin (m + 1) → ℝ, ∀ η : EuclideanSpace ℝ (Fin d),
      𝓕 (fun v ↦ ((‖v‖ ^ (2 * m) * standardMaxwellian d v : ℝ) : ℂ)) η =
        ((∑ j : Fin (m + 1), a j * (‖η‖ ^ 2) ^ j.1 *
          Real.exp (-2 * Real.pi ^ 2 * ‖η‖ ^ 2) : ℝ) : ℂ) := by
  obtain ⟨c, hc⟩ := exists_coeffs_fourier_neg_norm_sq_pow_exp d m
  refine ⟨fun j ↦ (-1 : ℝ) ^ m * (2 * Real.pi) ^ (-(d : ℝ) / 2) *
      c j * (1 / 2 : ℝ) ^ (-(d : ℝ) / 2 - (m + j.1 : ℕ)), fun η ↦ ?_⟩
  have hF : 𝓕 (fun v ↦ ((‖v‖ ^ (2 * m) * standardMaxwellian d v : ℝ) : ℂ)) η =
      ((((-1 : ℝ) ^ m * (2 * Real.pi) ^ (-(d : ℝ) / 2) : ℝ) : ℂ)) *
        ∫ v : EuclideanSpace ℝ (Fin d),
          ((((-‖v‖ ^ 2) ^ m * Real.exp (-(1 / 2 : ℝ) * ‖v‖ ^ 2) : ℝ) : ℂ)) *
            Complex.exp (-2 * Real.pi * Complex.I * ((inner ℝ v η : ℝ) : ℂ)) := by
    rw [Real.fourier_eq, ← integral_const_mul]
    refine integral_congr_ae (.of_forall fun v ↦ ?_)
    dsimp only
    rw [Circle.smul_def, smul_eq_mul, Real.fourierChar_apply, standardMaxwellian_apply,
      globalMaxwellian_apply]
    have hpow : (‖v‖ ^ (2 * m) : ℝ) = (-1 : ℝ) ^ m * (-‖v‖ ^ 2) ^ m := by
      rw [← mul_pow, pow_mul]; ring
    simp only [sub_zero, one_mul, mul_one, hpow]
    rw [show (-‖v‖ ^ 2 / 2 : ℝ) = -(1 / 2 : ℝ) * ‖v‖ ^ 2 by ring]
    simp only [Complex.ofReal_mul, Complex.ofReal_exp]
    rw [show ((2 : ℝ) : ℂ) * (Real.pi : ℂ) * ((-inner ℝ v η : ℝ) : ℂ) * Complex.I =
        -2 * Real.pi * Complex.I * ((inner ℝ v η : ℝ) : ℂ) by push_cast; ring]
    ring
  rw [hF, hc (1 / 2) (by norm_num) η, ← Complex.ofReal_mul, Finset.mul_sum]
  congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [show -Real.pi ^ 2 * ‖η‖ ^ 2 / (1 / 2 : ℝ) = -2 * Real.pi ^ 2 * ‖η‖ ^ 2 by ring]; ring

/-- Pointwise Gaussian-times-polynomial bound on the Fourier transform of
$v \mapsto \lVert v \rVert^{2m} \mathcal{M}(v)$ in every dimension $d$ and moment order $m$. -/
theorem exists_bound_fourier_norm_pow_standardMaxwellian (d m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ η : EuclideanSpace ℝ (Fin d),
      ‖𝓕 (fun v ↦ ((‖v‖ ^ (2 * m) * standardMaxwellian d v : ℝ) : ℂ)) η‖ ≤
        C * (1 + ‖η‖ ^ 2) ^ m * Real.exp (-2 * Real.pi ^ 2 * ‖η‖ ^ 2) := by
  obtain ⟨a, ha⟩ := exists_formula_fourier_norm_pow_standardMaxwellian d m
  refine ⟨∑ j : Fin (m + 1), |a j|, Finset.sum_nonneg fun _ _ ↦ abs_nonneg _, fun η ↦ ?_⟩
  rw [ha η, Complex.norm_real, Real.norm_eq_abs]
  calc |∑ j : Fin (m + 1), a j * (‖η‖ ^ 2) ^ j.1 * Real.exp (-2 * Real.pi ^ 2 * ‖η‖ ^ 2)|
      ≤ ∑ j : Fin (m + 1), |a j * (‖η‖ ^ 2) ^ j.1 * Real.exp (-2 * Real.pi ^ 2 * ‖η‖ ^ 2)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j : Fin (m + 1), |a j| * (1 + ‖η‖ ^ 2) ^ m * Real.exp (-2 * Real.pi ^ 2 * ‖η‖ ^ 2) := by
        refine Finset.sum_le_sum fun j _ ↦ ?_
        rw [abs_mul, abs_mul, abs_of_nonneg (show 0 ≤ (‖η‖ ^ 2) ^ j.1 by positivity),
          abs_of_nonneg (Real.exp_pos _).le]
        have hpow_le : (‖η‖ ^ 2) ^ j.1 ≤ (1 + ‖η‖ ^ 2) ^ m :=
          (pow_le_pow_left₀ (sq_nonneg _) (by linarith) j.1).trans
            (pow_le_pow_right₀ (by linarith [sq_nonneg ‖η‖]) (Nat.lt_succ_iff.mp j.2))
        gcongr
    _ = (∑ j : Fin (m + 1), |a j|) * (1 + ‖η‖ ^ 2) ^ m *
          Real.exp (-2 * Real.pi ^ 2 * ‖η‖ ^ 2) := by
        rw [← Finset.sum_mul, ← Finset.sum_mul]

/-- For every $d, m \in \mathbb{N}$, $\lambda_0, \mu_0 \in \mathbb{R}$, and $0 \le \nu \le 1$,
the velocity-weighted standard Maxwellian $v \mapsto \lVert v \rVert^{2m} \mathcal{M}(v)$ has
finite Gevrey–$(\lambda_0, \mu_0; \nu)$ Fourier integral on $\mathbb{R}^d$. -/
theorem integrable_fourier_norm_pow_gevrey_standardMaxwellian (d m : ℕ) (lam₀ mu₀ : ℝ)
    {nu : ℝ} (hnu₀ : 0 ≤ nu) (hnu₁ : nu ≤ 1) :
    Integrable (fun η : EuclideanSpace ℝ (Fin d) ↦
      ‖𝓕 (fun v ↦ ((‖v‖ ^ (2 * m) * standardMaxwellian d v : ℝ) : ℂ)) η‖ ^ 2 *
        Real.exp (2 * lam₀ * ‖η‖ ^ nu) * (1 + ‖η‖ ^ 2) ^ mu₀) volume := by
  obtain ⟨a, ha⟩ := exists_formula_fourier_norm_pow_standardMaxwellian d m
  obtain ⟨C, hC, hFb⟩ := exists_bound_fourier_norm_pow_standardMaxwellian d m
  have hFc : Continuous (𝓕 (fun v : EuclideanSpace ℝ (Fin d) ↦
      ((‖v‖ ^ (2 * m) * standardMaxwellian d v : ℝ) : ℂ))) := by
    have heq : 𝓕 (fun v : EuclideanSpace ℝ (Fin d) ↦
        ((‖v‖ ^ (2 * m) * standardMaxwellian d v : ℝ) : ℂ)) =
        fun η ↦ ((∑ j : Fin (m + 1), a j * (‖η‖ ^ 2) ^ j.1 *
          Real.exp (-2 * Real.pi ^ 2 * ‖η‖ ^ 2) : ℝ) : ℂ) := funext ha
    rw [heq]; fun_prop
  have hcont : Continuous (fun η : EuclideanSpace ℝ (Fin d) ↦
      ‖𝓕 (fun v ↦ ((‖v‖ ^ (2 * m) * standardMaxwellian d v : ℝ) : ℂ)) η‖ ^ 2 *
        Real.exp (2 * lam₀ * ‖η‖ ^ nu) * (1 + ‖η‖ ^ 2) ^ mu₀) :=
    ((hFc.norm.pow 2).mul (Real.continuous_exp.comp
      (continuous_const.mul (continuous_norm.rpow_const fun _ ↦ Or.inr hnu₀)))).mul
      ((continuous_const.add (continuous_norm.pow 2)).rpow_const fun _ ↦
        Or.inl (by dsimp; positivity))
  let M : ℝ := C ^ 2 * Real.exp (2 * |lam₀| + |lam₀| ^ 2)
  refine ((integrable_rpow_norm_rexp_neg_mul_sq (d := d) (a := 2 * Real.pi ^ 2) (by positivity)
      (2 * (m : ℝ) + mu₀)).const_mul M).mono' hcont.aestronglyMeasurable (.of_forall fun η ↦ ?_)
  rw [Real.norm_of_nonneg (by positivity)]
  have hF2 : ‖𝓕 (fun v ↦ ((‖v‖ ^ (2 * m) * standardMaxwellian d v : ℝ) : ℂ)) η‖ ^ 2 ≤
      C ^ 2 * (1 + ‖η‖ ^ 2) ^ (2 * (m : ℝ)) * Real.exp (-4 * Real.pi ^ 2 * ‖η‖ ^ 2) := by
    have hsq := pow_le_pow_left₀ (norm_nonneg _) (hFb η) 2
    rw [mul_pow, mul_pow, ← pow_mul, ← Real.exp_nat_mul] at hsq
    rw [show (1 + ‖η‖ ^ 2) ^ (m * 2) = (1 + ‖η‖ ^ 2) ^ (2 * (m : ℝ)) by
        rw [← Real.rpow_natCast]; congr 1; push_cast; ring,
      show ((2 : ℕ) : ℝ) * (-2 * Real.pi ^ 2 * ‖η‖ ^ 2) = -4 * Real.pi ^ 2 * ‖η‖ ^ 2 by
        push_cast; ring] at hsq
    exact hsq
  have hrpow : ‖η‖ ^ nu ≤ 1 + ‖η‖ := by
    by_cases hle : ‖η‖ ≤ 1
    · exact (Real.rpow_le_one (norm_nonneg _) hle hnu₀).trans (by linarith [norm_nonneg η])
    · exact (Real.rpow_le_rpow_of_exponent_le (le_of_lt (lt_of_not_ge hle)) hnu₁).trans
        (by rw [Real.rpow_one]; linarith)
  have hexp : Real.exp (-4 * Real.pi ^ 2 * ‖η‖ ^ 2) * Real.exp (2 * lam₀ * ‖η‖ ^ nu) ≤
      Real.exp (2 * |lam₀| + |lam₀| ^ 2) * Real.exp (-(2 * Real.pi ^ 2) * ‖η‖ ^ 2) := by
    rw [← Real.exp_add, ← Real.exp_add]; refine Real.exp_le_exp.mpr ?_
    have hlam : 2 * lam₀ * ‖η‖ ^ nu ≤ 2 * |lam₀| * (1 + ‖η‖) :=
      (mul_le_mul_of_nonneg_right (by linarith [le_abs_self lam₀]) (by positivity)).trans
        (mul_le_mul_of_nonneg_left hrpow (by positivity))
    have hpi2 : (1 : ℝ) ≤ 2 * Real.pi ^ 2 := by nlinarith [Real.two_le_pi]
    nlinarith [sq_nonneg (‖η‖ - |lam₀|), sq_nonneg ‖η‖]
  calc ‖𝓕 (fun v ↦ ((‖v‖ ^ (2 * m) * standardMaxwellian d v : ℝ) : ℂ)) η‖ ^ 2 *
        Real.exp (2 * lam₀ * ‖η‖ ^ nu) * (1 + ‖η‖ ^ 2) ^ mu₀
      ≤ (C ^ 2 * (1 + ‖η‖ ^ 2) ^ (2 * (m : ℝ)) * Real.exp (-4 * Real.pi ^ 2 * ‖η‖ ^ 2)) *
          Real.exp (2 * lam₀ * ‖η‖ ^ nu) * (1 + ‖η‖ ^ 2) ^ mu₀ := by
        gcongr
    _ = C ^ 2 * (1 + ‖η‖ ^ 2) ^ (2 * (m : ℝ)) *
          (Real.exp (-4 * Real.pi ^ 2 * ‖η‖ ^ 2) * Real.exp (2 * lam₀ * ‖η‖ ^ nu)) *
          (1 + ‖η‖ ^ 2) ^ mu₀ := by ring
    _ ≤ C ^ 2 * (1 + ‖η‖ ^ 2) ^ (2 * (m : ℝ)) *
          (Real.exp (2 * |lam₀| + |lam₀| ^ 2) * Real.exp (-(2 * Real.pi ^ 2) * ‖η‖ ^ 2)) *
          (1 + ‖η‖ ^ 2) ^ mu₀ := by
        gcongr
    _ = M * ((1 + ‖η‖ ^ 2) ^ (2 * (m : ℝ) + mu₀) * Real.exp (-(2 * Real.pi ^ 2) * ‖η‖ ^ 2)) := by
        rw [Real.rpow_add (by positivity)]; dsimp [M]; ring

/-- Smoothness of the lifted spatial cosine perturbation `mvCosPerturbation c` on
$\mathbb{R}^2 \times \mathbb{R}^2$. -/
lemma contDiff_mvCosPerturbation_add (c : ℝ) (x₀ : UnitAddTorus (Fin 2)) :
    ContDiff ℝ ∞ (fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
      mvCosPerturbation c (x₀ + toUnitAddTorus p.1) p.2) :=
  (contDiff_const.mul ((contDiff_torusCosMode_add x₀).comp contDiff_fst)).mul
    ((contDiff_standardMaxwellian 2).comp contDiff_snd)

/-- Explicit mixed Fourier transform of the velocity-weighted cosine perturbation
$(x, v) \mapsto \lVert v \rVert^2 \cdot \mathrm{mvCosPerturbation}(c, x, v)$. -/
theorem phaseFourierTransform_norm_sq_mvCosPerturbation (c : ℝ) (k : Fin 2 → ℤ)
    (η : EuclideanSpace ℝ (Fin 2)) :
    phaseFourierTransform (fun x v ↦ ((‖v‖ ^ 2 * mvCosPerturbation c x v : ℝ) : ℂ)) k η =
      (c : ℂ) * 2⁻¹ *
        ((if k = Pi.single 0 1 then (1 : ℂ) else 0) +
          (if k = -Pi.single 0 1 then (1 : ℂ) else 0)) *
        𝓕 (fun v ↦ ((‖v‖ ^ 2 * standardMaxwellian 2 v : ℝ) : ℂ)) η := by
  let e₀ : Fin 2 → ℤ := Pi.single 0 1
  rw [phaseFourierTransform_def]
  have h1 : ∀ x : UnitAddTorus (Fin 2),
      (∫ v : EuclideanSpace ℝ (Fin 2), ((‖v‖ ^ 2 * mvCosPerturbation c x v : ℝ) : ℂ) *
          UnitAddTorus.mFourier (-k) x *
          Complex.exp (-2 * Real.pi * Complex.I * ((inner ℝ η v : ℝ) : ℂ))) =
        ((c : ℂ) * (torusCosMode x : ℂ) * UnitAddTorus.mFourier (-k) x) *
          𝓕 (fun v ↦ ((‖v‖ ^ 2 * standardMaxwellian 2 v : ℝ) : ℂ)) η := fun x ↦ by
    rw [Real.fourier_eq, ← integral_const_mul]
    refine integral_congr_ae (.of_forall fun v ↦ ?_)
    dsimp only
    rw [mvCosPerturbation_apply, Circle.smul_def, smul_eq_mul, Real.fourierChar_apply,
      real_inner_comm]
    push_cast; ring_nf
  simp_rw [h1, integral_mul_const]
  congr 1
  have h2 : ∀ x : UnitAddTorus (Fin 2),
      (c : ℂ) * (torusCosMode x : ℂ) * UnitAddTorus.mFourier (-k) x =
        (c : ℂ) * 2⁻¹ * (UnitAddTorus.mFourier (e₀ - k) x +
          UnitAddTorus.mFourier (-e₀ - k) x) := fun x ↦ by
    have hsub : ∀ l : Fin 2 → ℤ,
        UnitAddTorus.mFourier l x * UnitAddTorus.mFourier (-k) x =
          UnitAddTorus.mFourier (l - k) x := fun l ↦ by
      simp only [UnitAddTorus.mFourier, ContinuousMap.coe_mk, Pi.sub_apply, Pi.neg_apply,
        _root_.fourier_apply, sub_eq_add_neg, add_zsmul, AddCircle.toCircle_add, Circle.coe_mul,
        Finset.prod_mul_distrib]
    rw [ofReal_torusCosMode]
    calc (c : ℂ) * (2⁻¹ * (UnitAddTorus.mFourier e₀ x + UnitAddTorus.mFourier (-e₀) x)) *
            UnitAddTorus.mFourier (-k) x
        = (c : ℂ) * 2⁻¹ * (UnitAddTorus.mFourier e₀ x * UnitAddTorus.mFourier (-k) x +
            UnitAddTorus.mFourier (-e₀) x * UnitAddTorus.mFourier (-k) x) := by ring
      _ = _ := by rw [hsub e₀, hsub (-e₀)]
  simp_rw [h2, integral_const_mul]
  rw [integral_add
      ((UnitAddTorus.mFourier (e₀ - k)).continuous.integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _))
      ((UnitAddTorus.mFourier (-e₀ - k)).continuous.integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)),
    integral_mFourier_eq, integral_mFourier_eq]
  have he1 : (e₀ - k = 0) ↔ (k = e₀) := sub_eq_zero.trans eq_comm
  have he2 : (-e₀ - k = 0) ↔ (k = -e₀) := sub_eq_zero.trans eq_comm
  simp only [he1, he2, e₀]

/-- Positive homogeneity of the extended Gevrey–Sobolev norm on the velocity-weighted cosine
perturbation $(x, v) \mapsto \lVert v \rVert^2 \cdot \mathrm{mvCosPerturbation}(c, x, v)$. -/
theorem gevreySobolevENorm_norm_sq_mvCosPerturbation (c lam mu nu : ℝ) :
    gevreySobolevENorm lam mu nu (fun x v ↦ ((‖v‖ ^ 2 * mvCosPerturbation c x v : ℝ) : ℂ)) =
      ENNReal.ofReal |c| *
        gevreySobolevENorm lam mu nu (fun x v ↦ ((‖v‖ ^ 2 * mvCosPerturbation 1 x v : ℝ) : ℂ)) := by
  rw [gevreySobolevENorm_def, gevreySobolevENorm_def]
  have h1 : ∀ (k : Fin 2 → ℤ) (η : EuclideanSpace ℝ (Fin 2)),
      ‖phaseFourierTransform (fun x v ↦ ((‖v‖ ^ 2 * mvCosPerturbation c x v : ℝ) : ℂ)) k η‖ ^ 2 =
        |c| ^ 2 * ‖phaseFourierTransform
          (fun x v ↦ ((‖v‖ ^ 2 * mvCosPerturbation 1 x v : ℝ) : ℂ)) k η‖ ^ 2 := fun k η ↦ by
    rw [phaseFourierTransform_norm_sq_mvCosPerturbation,
      phaseFourierTransform_norm_sq_mvCosPerturbation]
    simp only [Complex.ofReal_one, one_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs]; ring
  have hterm : ∀ k : Fin 2 → ℤ,
      (∫⁻ η : EuclideanSpace ℝ (Fin 2), ENNReal.ofReal
        (‖phaseFourierTransform (fun x v ↦ ((‖v‖ ^ 2 * mvCosPerturbation c x v : ℝ) : ℂ)) k η‖ ^ 2 *
          Real.exp (2 * lam * (‖intModeToEuclid k‖ + ‖η‖) ^ nu) *
          (1 + ‖intModeToEuclid k‖ ^ 2 + ‖η‖ ^ 2) ^ mu)) =
        ENNReal.ofReal (|c| ^ 2) * ∫⁻ η : EuclideanSpace ℝ (Fin 2), ENNReal.ofReal
          (‖phaseFourierTransform (fun x v ↦ ((‖v‖ ^ 2 * mvCosPerturbation 1 x v : ℝ) : ℂ)) k η‖ ^ 2
            * Real.exp (2 * lam * (‖intModeToEuclid k‖ + ‖η‖) ^ nu) *
            (1 + ‖intModeToEuclid k‖ ^ 2 + ‖η‖ ^ 2) ^ mu) := fun k ↦ by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_congr fun η ↦ ?_
    rw [h1 k η, ← ENNReal.ofReal_mul (sq_nonneg |c|)]; congr 1; ring
  simp_rw [hterm, ENNReal.tsum_mul_left]
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ENNReal.ofReal_rpow_of_nonneg
    (sq_nonneg |c|) (by positivity), ← Real.rpow_natCast |c| 2,
    ← Real.rpow_mul (abs_nonneg c)]
  norm_num

/-- For $0 \le \nu \le 1$, the velocity-weighted cosine perturbation
$(x, v) \mapsto \lVert v \rVert^2 \cdot \mathrm{mvCosPerturbation}(c, x, v)$ belongs to
$\mathcal{F}^{\lambda, \mu; \nu}(\mathbb{T}^2 \times \mathbb{R}^2)$. -/
theorem memGevreySobolev_norm_sq_mvCosPerturbation (c : ℝ) {lam mu nu : ℝ}
    (hnu₀ : 0 ≤ nu) (hnu₁ : nu ≤ 1) :
    MemGevreySobolev lam mu nu (fun x v ↦ ((‖v‖ ^ 2 * mvCosPerturbation c x v : ℝ) : ℂ)) := by
  have hint_x :
      Integrable (fun x : UnitAddTorus (Fin 2) ↦ (c : ℂ) * (torusCosMode x : ℂ)) volume :=
    (continuous_const.mul (Complex.continuous_ofReal.comp
      continuous_torusCosMode)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
  have hint_v : Integrable (fun v : EuclideanSpace ℝ (Fin 2) ↦
      ((‖v‖ ^ 2 * standardMaxwellian 2 v : ℝ) : ℂ)) volume :=
    Complex.ofRealCLM.integrable_comp (integrable_norm_pow_standardMaxwellian 2 1)
  rw [memGevreySobolev_iff]
  refine ⟨(hint_x.mul_prod hint_v).congr (.of_forall fun p ↦ by
      simp only [Function.uncurry, mvCosPerturbation_apply]; push_cast; ring), ?_⟩
  rw [gevreySobolevENorm_norm_sq_mvCosPerturbation]
  refine ENNReal.mul_lt_top ENNReal.ofReal_lt_top ?_
  rw [gevreySobolevENorm_def]
  refine ENNReal.rpow_lt_top_of_nonneg (by positivity) ?_
  classical
  let s : Finset (Fin 2 → ℤ) := {Pi.single 0 1, -Pi.single 0 1}
  rw [tsum_eq_sum (s := s) fun k hk ↦ ?_]
  · refine ne_of_lt (ENNReal.sum_lt_top.mpr fun k _ ↦ ?_)
    obtain ⟨C, hC, hFb⟩ := exists_bound_fourier_norm_pow_standardMaxwellian 2 1
    let K : ℝ := 1 + ‖intModeToEuclid k‖ ^ 2
    have hK : 1 ≤ K := by dsimp [K]; linarith [sq_nonneg ‖intModeToEuclid k‖]
    let M : ℝ := C ^ 2 * K ^ |mu| * Real.exp (2 * |lam| * (1 + ‖intModeToEuclid k‖) + |lam| ^ 2)
    have hdom : Integrable (fun η : EuclideanSpace ℝ (Fin 2) ↦
        M * ((1 + ‖η‖ ^ 2) ^ ((2 : ℝ) + |mu|) * Real.exp (-(2 * Real.pi ^ 2) * ‖η‖ ^ 2)))
        volume :=
      (integrable_rpow_norm_rexp_neg_mul_sq (d := 2) (by positivity) ((2 : ℝ) + |mu|)).const_mul M
    refine (lintegral_mono fun η ↦ ENNReal.ofReal_le_ofReal ?_).trans_lt hdom.lintegral_lt_top
    have hfour :
        ‖phaseFourierTransform
            (fun x v ↦ ((‖v‖ ^ 2 * mvCosPerturbation 1 x v : ℝ) : ℂ)) k η‖ ^ 2 ≤
          C ^ 2 * (1 + ‖η‖ ^ 2) ^ (2 : ℝ) * Real.exp (-4 * Real.pi ^ 2 * ‖η‖ ^ 2) := by
      rw [phaseFourierTransform_norm_sq_mvCosPerturbation, norm_mul, mul_pow]
      have hF2 : ‖𝓕 (fun v ↦ ((‖v‖ ^ 2 * standardMaxwellian 2 v : ℝ) : ℂ)) η‖ ^ 2 ≤
          C ^ 2 * (1 + ‖η‖ ^ 2) ^ (2 : ℝ) * Real.exp (-4 * Real.pi ^ 2 * ‖η‖ ^ 2) := by
        have hsq := pow_le_pow_left₀ (norm_nonneg _)
          (by simpa only [mul_one, pow_one] using hFb η) 2
        rw [mul_pow, mul_pow, ← Real.exp_nat_mul] at hsq
        rw [show ((2 : ℕ) : ℝ) * (-2 * Real.pi ^ 2 * ‖η‖ ^ 2) = -4 * Real.pi ^ 2 * ‖η‖ ^ 2 by
            push_cast; ring] at hsq
        rw [Real.rpow_two]; exact hsq
      exact (mul_le_of_le_one_left (sq_nonneg _)
        (pow_le_one₀ (norm_nonneg _) (by split_ifs <;> norm_num))).trans hF2
    have hrpow1 : (‖intModeToEuclid k‖ + ‖η‖) ^ nu ≤ 1 + ‖intModeToEuclid k‖ + ‖η‖ := by
      by_cases hle : ‖intModeToEuclid k‖ + ‖η‖ ≤ 1
      · exact (Real.rpow_le_one (by positivity) hle hnu₀).trans
          (by linarith [norm_nonneg (intModeToEuclid k), norm_nonneg η])
      · exact (Real.rpow_le_rpow_of_exponent_le (le_of_lt (lt_of_not_ge hle)) hnu₁).trans
          (by rw [Real.rpow_one]; linarith)
    have hmu_le : (1 + ‖intModeToEuclid k‖ ^ 2 + ‖η‖ ^ 2) ^ mu ≤
        K ^ |mu| * (1 + ‖η‖ ^ 2) ^ |mu| := by
      have hb1 : 1 ≤ 1 + ‖intModeToEuclid k‖ ^ 2 + ‖η‖ ^ 2 := by
        nlinarith [sq_nonneg ‖intModeToEuclid k‖, sq_nonneg ‖η‖]
      have hb2 : 1 + ‖intModeToEuclid k‖ ^ 2 + ‖η‖ ^ 2 ≤ K * (1 + ‖η‖ ^ 2) := by
        dsimp [K]; nlinarith [sq_nonneg ‖intModeToEuclid k‖, sq_nonneg ‖η‖]
      exact (Real.rpow_le_rpow_of_exponent_le hb1 (le_abs_self mu)).trans
        ((Real.rpow_le_rpow (by positivity) hb2 (abs_nonneg mu)).trans_eq
          (Real.mul_rpow (by positivity) (by positivity)))
    have hexp_le : Real.exp (-4 * Real.pi ^ 2 * ‖η‖ ^ 2) *
        Real.exp (2 * lam * (‖intModeToEuclid k‖ + ‖η‖) ^ nu) ≤
        Real.exp (2 * |lam| * (1 + ‖intModeToEuclid k‖) + |lam| ^ 2) *
          Real.exp (-(2 * Real.pi ^ 2) * ‖η‖ ^ 2) := by
      rw [← Real.exp_add, ← Real.exp_add]; refine Real.exp_le_exp.mpr ?_
      have hlam : 2 * lam * (‖intModeToEuclid k‖ + ‖η‖) ^ nu ≤
          2 * |lam| * (1 + ‖intModeToEuclid k‖ + ‖η‖) :=
        (mul_le_mul_of_nonneg_right (by linarith [le_abs_self lam]) (by positivity)).trans
          (mul_le_mul_of_nonneg_left hrpow1 (by positivity))
      have hpi2 : (1 : ℝ) ≤ 2 * Real.pi ^ 2 := by nlinarith [Real.two_le_pi]
      nlinarith [sq_nonneg (‖η‖ - |lam|), sq_nonneg ‖η‖]
    calc ‖phaseFourierTransform
            (fun x v ↦ ((‖v‖ ^ 2 * mvCosPerturbation 1 x v : ℝ) : ℂ)) k η‖ ^ 2 *
          Real.exp (2 * lam * (‖intModeToEuclid k‖ + ‖η‖) ^ nu) *
          (1 + ‖intModeToEuclid k‖ ^ 2 + ‖η‖ ^ 2) ^ mu
        ≤ (C ^ 2 * (1 + ‖η‖ ^ 2) ^ (2 : ℝ) * Real.exp (-4 * Real.pi ^ 2 * ‖η‖ ^ 2)) *
            Real.exp (2 * lam * (‖intModeToEuclid k‖ + ‖η‖) ^ nu) *
            (K ^ |mu| * (1 + ‖η‖ ^ 2) ^ |mu|) := by
          gcongr
      _ = C ^ 2 * (1 + ‖η‖ ^ 2) ^ (2 : ℝ) *
            (Real.exp (-4 * Real.pi ^ 2 * ‖η‖ ^ 2) *
              Real.exp (2 * lam * (‖intModeToEuclid k‖ + ‖η‖) ^ nu)) *
            (K ^ |mu| * (1 + ‖η‖ ^ 2) ^ |mu|) := by ring
      _ ≤ C ^ 2 * (1 + ‖η‖ ^ 2) ^ (2 : ℝ) *
            (Real.exp (2 * |lam| * (1 + ‖intModeToEuclid k‖) + |lam| ^ 2) *
              Real.exp (-(2 * Real.pi ^ 2) * ‖η‖ ^ 2)) *
            (K ^ |mu| * (1 + ‖η‖ ^ 2) ^ |mu|) := by
          gcongr
      _ = M * ((1 + ‖η‖ ^ 2) ^ ((2 : ℝ) + |mu|) * Real.exp (-(2 * Real.pi ^ 2) * ‖η‖ ^ 2)) := by
          rw [Real.rpow_add (by positivity)]; dsimp [M]; ring
  · simp only [s, Finset.mem_insert, Finset.mem_singleton, not_or] at hk
    have h0 : ∀ η, phaseFourierTransform
        (fun x v ↦ ((‖v‖ ^ 2 * mvCosPerturbation 1 x v : ℝ) : ℂ)) k η = 0 := fun η ↦ by
      rw [phaseFourierTransform_norm_sq_mvCosPerturbation]; simp [hk.1, hk.2]
    simp_rw [h0]; simp

/-- Positive homogeneity of the real-valued Gevrey–Sobolev norm on the velocity-weighted cosine
perturbation $(x, v) \mapsto \lVert v \rVert^2 \cdot \mathrm{mvCosPerturbation}(c, x, v)$. -/
theorem gevreySobolevNorm_norm_sq_mvCosPerturbation (c lam mu nu : ℝ) :
    gevreySobolevNorm lam mu nu (fun x v ↦ ((‖v‖ ^ 2 * mvCosPerturbation c x v : ℝ) : ℂ)) =
      |c| * gevreySobolevNorm lam mu nu
        (fun x v ↦ ((‖v‖ ^ 2 * mvCosPerturbation 1 x v : ℝ) : ℂ)) := by
  rw [gevreySobolevNorm_def, gevreySobolevENorm_norm_sq_mvCosPerturbation, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (abs_nonneg c), ← gevreySobolevNorm_def]

/-- The point-indicator map $(u, v) \mapsto \mathbf{1}_{\{0\}}(v)$ on $\mathbb{R}^1 \times
\mathbb{R}^1$ is discontinuous at $v = 0$, hence not $C^\infty$. -/
theorem not_contDiff_indicator_zero :
    ¬ ContDiff ℝ ∞ (fun p : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) ↦
      Set.indicator {(0 : EuclideanSpace ℝ (Fin 1))} (fun _ ↦ (1 : ℝ)) p.2) := by
  intro hcd
  let e : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single (0 : Fin 1) (1 : ℝ)
  have he : e ≠ 0 := fun h ↦ by
    have h0 := congr_arg (fun w : EuclideanSpace ℝ (Fin 1) ↦ w 0) h
    simp [e] at h0
  have hc : Continuous (fun t : ℝ ↦
      Set.indicator {(0 : EuclideanSpace ℝ (Fin 1))} (fun _ ↦ (1 : ℝ)) (t • e)) :=
    hcd.continuous.comp ((continuous_const (y := (0 : EuclideanSpace ℝ (Fin 1)))).prodMk
      (continuous_id.smul continuous_const))
  have hseq : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (nhds 0) := by
    simpa [one_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  have h1 : Tendsto (fun n : ℕ ↦
      Set.indicator {(0 : EuclideanSpace ℝ (Fin 1))} (fun _ ↦ (1 : ℝ)) (((n : ℝ) + 1)⁻¹ • e))
      atTop (nhds 1) := by
    simpa [Function.comp_def] using (hc.continuousAt (x := 0)).tendsto.comp hseq
  have h0 : Tendsto (fun n : ℕ ↦
      Set.indicator {(0 : EuclideanSpace ℝ (Fin 1))} (fun _ ↦ (1 : ℝ)) (((n : ℝ) + 1)⁻¹ • e))
      atTop (nhds 0) := by
    refine tendsto_const_nhds.congr fun n ↦ ?_
    have hne : ((n : ℝ) + 1)⁻¹ • e ≠ 0 := smul_ne_zero (inv_ne_zero (by positivity)) he
    simp [Set.indicator_of_notMem, hne]
  exact zero_ne_one (tendsto_nhds_unique h0 h1)

/-- Equality of Casimir integrals $\int \Psi(g_t) = \int \Psi(g_0)$ deduced from equality of all
continuous non-negative `lintegral` observables $\int^- \Phi(g_t) = \int^- \Phi(g_0)$. -/
lemma integral_casimir_of_lintegral_eq {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {g₀ gt : α → ℝ} (hg₀_nn : ∀ p, 0 ≤ g₀ p) (hgt_nn : ∀ p, 0 ≤ gt p)
    (hl : ∀ Φ : ℝ → ℝ≥0∞, Continuous Φ → (∫⁻ p, Φ (gt p) ∂μ) = ∫⁻ p, Φ (g₀ p) ∂μ)
    {Ψ : ℝ → ℝ} (hΨ : ContinuousOn Ψ (Ici 0))
    (hint₀ : Integrable (fun p ↦ Ψ (g₀ p)) μ) (hintt : Integrable (fun p ↦ Ψ (gt p)) μ) :
    (∫ p, Ψ (gt p) ∂μ) = ∫ p, Ψ (g₀ p) ∂μ := by
  let Ψp : ℝ → ℝ := fun s ↦ max (Ψ (max s 0)) 0
  let Ψm : ℝ → ℝ := fun s ↦ max (-Ψ (max s 0)) 0
  have hcΨ : Continuous fun s : ℝ ↦ Ψ (max s 0) :=
    hΨ.comp_continuous (continuous_id.max continuous_const) fun s ↦ le_max_right s 0
  have hdecomp : ∀ {g : α → ℝ}, (∀ p, 0 ≤ g p) → Integrable (fun p ↦ Ψ (g p)) μ →
      (∫ p, Ψ (g p) ∂μ) = (∫⁻ p, ENNReal.ofReal (Ψp (g p)) ∂μ).toReal -
        (∫⁻ p, ENNReal.ofReal (Ψm (g p)) ∂μ).toReal := fun {g} hgnn hint ↦ by
    have hip : Integrable (fun p ↦ Ψp (g p)) μ :=
      (show (fun p ↦ Ψp (g p)) = fun p ↦ max (Ψ (g p)) 0 by
        ext p; simp [Ψp, max_eq_left (hgnn p)]) ▸ hint.pos_part
    have him : Integrable (fun p ↦ Ψm (g p)) μ :=
      (show (fun p ↦ Ψm (g p)) = fun p ↦ max (-Ψ (g p)) 0 by
        ext p; simp [Ψm, max_eq_left (hgnn p)]) ▸ hint.neg_part
    have hsub : (fun p ↦ Ψ (g p)) = fun p ↦ Ψp (g p) - Ψm (g p) := by
      ext p; dsimp only [Ψp, Ψm]; rw [max_eq_left (hgnn p)]
      rcases le_total 0 (Ψ (g p)) with h | h
      · rw [max_eq_left h, max_eq_right (by linarith)]; ring
      · rw [max_eq_right h, max_eq_left (by linarith)]; ring
    rw [hsub, integral_sub hip him,
      ← ofReal_integral_eq_lintegral_ofReal hip (.of_forall fun _ ↦ le_max_right _ 0),
      ← ofReal_integral_eq_lintegral_ofReal him (.of_forall fun _ ↦ le_max_right _ 0),
      ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ le_max_right _ 0),
      ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ le_max_right _ 0)]
  rw [hdecomp hgt_nn hintt, hdecomp hg₀_nn hint₀,
    hl (fun s ↦ ENNReal.ofReal (Ψp s)) (ENNReal.continuous_ofReal.comp (hcΨ.max continuous_const)),
    hl (fun s ↦ ENNReal.ofReal (Ψm s))
      (ENNReal.continuous_ofReal.comp (hcΨ.neg.max continuous_const))]

/-- Integrability of a quadratic-growth Casimir observable $\Psi \circ g$ from $g \in L^1 \cap L^2$
and $g \ge 0$. -/
lemma integrable_casimir_of_lintegral_sq {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {g : α → ℝ} (hgnn : ∀ p, 0 ≤ g p) (hg1 : Integrable g μ)
    (hgsq : (∫⁻ p, ENNReal.ofReal (g p ^ 2) ∂μ) < ⊤)
    {Ψ : ℝ → ℝ} (hΨ : ContinuousOn Ψ (Ici 0)) {A : ℝ}
    (hΨ_le : ∀ s ≥ 0, |Ψ s| ≤ A * (s + s ^ 2)) :
    Integrable (fun p ↦ Ψ (g p)) μ := by
  have hcΨ : Continuous fun s : ℝ ↦ Ψ (max s 0) :=
    hΨ.comp_continuous (continuous_id.max continuous_const) fun s ↦ le_max_right s 0
  have hmeas : AEStronglyMeasurable (fun p ↦ Ψ (g p)) μ :=
    (hcΨ.comp_aestronglyMeasurable hg1.aestronglyMeasurable).congr
      (.of_forall fun p ↦ by simp [max_eq_left (hgnn p)])
  have hsq_int : Integrable (fun p ↦ g p ^ 2) μ :=
    ⟨hg1.aestronglyMeasurable.pow 2,
      (hasFiniteIntegral_iff_ofReal (.of_forall fun _ ↦ sq_nonneg _)).mpr hgsq⟩
  exact ((hg1.add hsq_int).const_mul A).mono' hmeas
    (.of_forall fun p ↦ by rw [Real.norm_eq_abs]; exact hΨ_le (g p) (hgnn p))

end MeasureTheory
