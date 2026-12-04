module

public import PaperLib.Probability.RandomMatrixUniversality.EigenvalueRepulsion

import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Liouville
import Mathlib.MeasureTheory.Integral.CircleIntegral
import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm
import TauCeti.Analysis.Matrix.Resolvent.Basic

/-!
# Contour Resolvent Perturbation Theory

This module develops the deterministic complex-analytic resolvent and contour-integral machinery
for single-entry Hermitian perturbations `H₀ + s • V`:

1. **Off-axis spectral bounds on `Γ = C(λ_α(H₀), r)`** with `r = (1/4) m^(-1 - 3δ/2)`:
   when `HasLocalResolventBound H₀ ε M Λ` (`Λ ≤ 1`), `‖H₀‖ ≤ 12 m^(2ε) ≤ M - 2`, and
   `Q_α(H₀) ≤ 4 m^(3δ)`, we establish entrywise bounds
   `‖((H₀ - z • 1)⁻¹)^2 a b‖ ≤ 128 m^(1 + 3δ + 30ε)` and
   `‖(H₀ - z • 1)⁻¹ a b‖ ≤ 112 m^(3δ/2 + 45ε)` uniformly for `z ∈ sphere (λ_α(H₀)) r`.
2. **Elementary `ℓ¹`-norm perturbation theory** for any `V` with `∑ a, ∑ b, ‖V a b‖ ≤ 2`
   (including `Matrix.symmElementary p q` and `Matrix.skewHermitianElementary p q`):
   for `‖s‖ ≤ (4 K_R)⁻¹`, `H₀ + s • V - z • 1` is invertible, its resolvent satisfies
   `‖R(s, z) a b‖ ≤ 2 K_R` and `‖tr(R(s, z) - R₀(z))‖ ≤ 4 ‖s‖ K_{R²}`, and `s ↦ tr(R(s, z))`
   is complex differentiable on `ball 0 T₀`.
3. **Parametric circle integrals & exact contour formulas**:
   complex differentiability of parametric circle integrals and exact residue formulas for
   `(z - w)⁻¹`, `(z - c) (w - z)⁻¹`, and `(z - u)⁻² (w - z)⁻¹`.

## Main declarations

* `Matrix.IsHermitian.notMem_spectrum_of_forall_eigenvalues₀_ne`,
  `Matrix.IsHermitian.isUnit_sub_smul_one_of_forall_eigenvalues₀_ne`,
  `Matrix.IsHermitian.trace_inv_sub_smul_one_eigenvalues₀`,
  `Matrix.IsHermitian.inv_sub_smul_one_sq_apply`.
* `HasLocalResolventBound.norm_eigenvectorUnitary_apply_le`,
  `exists_nat_log_le_rpow`, `contour_gap_ge`, `contour_notMem_spectrum`,
  `contour_norm_inv_sq_apply_le`, `contour_norm_inv_apply_le`.
* `sum_norm_symmElementary_le`, `sum_norm_skewHermitianElementary_le`,
  `isUnit_one_add_smul_mul`, `isUnit_add_smul_sub_smul_one`,
  `colSum_inv_one_add_le_two`, `norm_perturbed_resolvent_apply_le`,
  `norm_trace_perturbed_resolvent_sub_le`, `hasDerivAt_trace_perturbed_resolvent`,
  `continuousOn_perturbed_resolvent_trace`.
* `diffContOnCl_two_pi_i_inv_circleIntegral_param`,
  `two_pi_i_inv_circleIntegral_inv_sub_of_mem_ball`,
  `two_pi_i_inv_circleIntegral_inv_sub_of_notMem_closedBall`,
  `two_pi_i_inv_circleIntegral_sub_mul_inv_sub_of_mem_ball`,
  `two_pi_i_inv_circleIntegral_sub_mul_inv_sub_of_notMem_closedBall`,
  `two_pi_i_inv_circleIntegral_sub_sq_inv_mul_inv_sub_of_mem_ball`,
  `two_pi_i_inv_circleIntegral_sub_sq_inv_mul_inv_sub_of_notMem_closedBall`.

## Source correspondence

Tao--Vu (2011), Acta Math. 206, §4–5; Kato (1995), *Perturbation Theory for Linear Operators*,
Ch. II.
-/

public section
noncomputable section

open Complex Filter Function MeasureTheory Metric ProbabilityTheory Set
open scoped ComplexConjugate Matrix Matrix.Norms.L2Operator Real Topology

namespace ProbabilityTheory

/-! ### Spectral resolvent identities and eigenvector delocalization -/

section SpectralResolvent

/-- If `z` avoids all eigenvalues `hA.eigenvalues₀ β`, then `z ∉ spectrum ℂ A`. -/
theorem notMem_spectrum_of_forall_eigenvalues₀_ne {m : ℕ} {A : Matrix (Fin m) (Fin m) ℂ}
    (hA : A.IsHermitian) {z : ℂ}
    (hz : ∀ β : Fin (Fintype.card (Fin m)), (hA.eigenvalues₀ β : ℂ) ≠ z) :
    z ∉ spectrum ℂ A := by
  rw [hA.spectrum_eq_image_range]
  rintro ⟨_, ⟨k, rfl⟩, hzk⟩
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin m)))
  have h1 : hA.eigenvalues k = hA.eigenvalues₀ (e.symm k) := by
    simp [Matrix.IsHermitian.eigenvalues, e]
  rw [h1] at hzk
  exact hz (e.symm k) hzk

/-- If `z` avoids all eigenvalues `hA.eigenvalues₀ β`, then `A - z • 1` is a unit. -/
theorem isUnit_sub_smul_one_of_forall_eigenvalues₀_ne {m : ℕ} {A : Matrix (Fin m) (Fin m) ℂ}
    (hA : A.IsHermitian) {z : ℂ}
    (hz : ∀ β : Fin (Fintype.card (Fin m)), (hA.eigenvalues₀ β : ℂ) ≠ z) :
    IsUnit (A - z • 1) := by
  simpa [Algebra.algebraMap_eq_smul_one] using
    (spectrum.notMem_iff.1 (notMem_spectrum_of_forall_eigenvalues₀_ne hA hz)).neg

/-- Trace of the resolvent indexed by `hA.eigenvalues₀`. -/
theorem trace_inv_sub_smul_one_eigenvalues₀ {m : ℕ} {A : Matrix (Fin m) (Fin m) ℂ}
    (hA : A.IsHermitian) {z : ℂ} (hz : z ∉ spectrum ℂ A) :
    (A - z • 1)⁻¹.trace = ∑ β : Fin (Fintype.card (Fin m)), ((hA.eigenvalues₀ β : ℂ) - z)⁻¹ := by
  rw [hA.trace_inv_sub_smul_one hz]
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin m)))
  exact (Fintype.sum_equiv e (fun β ↦ ((hA.eigenvalues₀ β : ℂ) - z)⁻¹)
    (fun k ↦ ((hA.eigenvalues k : ℂ) - z)⁻¹) fun β ↦ by
      simp [Matrix.IsHermitian.eigenvalues, e]).symm

/-- Entrywise spectral expansion of the squared resolvent `(A - z • 1)⁻¹ * (A - z • 1)⁻¹`. -/
theorem inv_sub_smul_one_sq_apply {m : ℕ} {A : Matrix (Fin m) (Fin m) ℂ}
    (hA : A.IsHermitian) {z : ℂ} (hz : z ∉ spectrum ℂ A) (a b : Fin m) :
    ((A - z • 1)⁻¹ * (A - z • 1)⁻¹) a b =
      ∑ k : Fin m, (hA.eigenvectorUnitary : Matrix (Fin m) (Fin m) ℂ) a k *
        (((hA.eigenvalues k : ℂ) - z) ^ 2)⁻¹ *
        star ((hA.eigenvectorUnitary : Matrix (Fin m) (Fin m) ℂ) b k) := by
  rw [hA.inv_sub_smul_one_eq_conjStarAlgAut_diagonal hz, ← map_mul,
    Matrix.diagonal_mul_diagonal, Unitary.conjStarAlgAut_apply, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Matrix.mul_diagonal, Matrix.star_apply, ← mul_inv, ← sq]
  rfl

/-- Delocalization of the columns of `hL.isHermitian.eigenvectorUnitary`. -/
theorem HasLocalResolventBound.norm_eigenvectorUnitary_apply_le {m : ℕ}
    {A : Matrix (Fin m) (Fin m) ℂ} {ε M Λ : ℝ} (hL : HasLocalResolventBound A ε M Λ)
    (hm : 1 ≤ m) (hΛ : Λ ≤ 1) (hnorm : ‖A‖ ≤ M - 2) (hη : (m : ℝ) ^ (-1 + 30 * ε) ≤ 2)
    (a k : Fin m) :
    ‖(hL.isHermitian.eigenvectorUnitary : Matrix (Fin m) (Fin m) ℂ) a k‖ ≤
      2 * (m : ℝ) ^ (-(1 : ℝ) / 2 + 15 * ε) := by
  rw [hL.isHermitian.eigenvectorUnitary_apply]
  have hunit : ‖hL.isHermitian.eigenvectorBasis k‖ = 1 :=
    hL.isHermitian.eigenvectorBasis.orthonormal.1 k
  have heig : A *ᵥ (hL.isHermitian.eigenvectorBasis k).ofLp =
      (hL.isHermitian.eigenvalues k : ℂ) • (hL.isHermitian.eigenvectorBasis k).ofLp :=
    hL.isHermitian.mulVec_eigenvectorBasis k
  have hμ : |hL.isHermitian.eigenvalues k| ≤ M := by
    have h1 : ‖hL.isHermitian.eigenvalues k‖ ≤ ‖hL.isHermitian.eigenvalues‖ :=
      norm_le_pi_norm _ k
    rw [← hL.isHermitian.l2_opNorm_eq_norm_eigenvalues, Real.norm_eq_abs] at h1
    linarith
  exact hL.norm_eigenvector_apply_le hm hΛ hη hunit hμ heig a

end SpectralResolvent

/-! ### Off-axis resolvent bounds on the spectral contour -/

section ContourBounds

/-- Logarithmic shell count grows slower than any positive power `m ^ (15 * ε)`. -/
theorem exists_nat_log_le_rpow {ε : ℝ} (hε : 0 < ε) :
    ∃ m₀ : ℕ, ∀ m : ℕ, m₀ ≤ m → ((Nat.log 2 (24 * m) + 2 : ℕ) : ℝ) ≤ (m : ℝ) ^ (15 * ε) := by
  set β : ℝ := 10 * ε
  have hβ : 0 < β := by positivity
  set C : ℝ := (2 / β) * (24 : ℝ) ^ β + 2
  have hC_pos : 0 < C := by positivity
  let M : ℕ := max 2 (Nat.ceil (C ^ (5 * ε)⁻¹) + 1)
  refine ⟨M, fun m hm ↦ ?_⟩
  have hm2 : 2 ≤ m := le_trans (le_max_left _ _) hm
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have hm_ge1 : (1 : ℝ) ≤ m := by exact_mod_cast (by omega : 1 ≤ m)
  have h24m_pos : (0 : ℝ) < (24 * m : ℕ) := by exact_mod_cast (by omega : 0 < 24 * m)
  have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by
    have h1 : Real.exp (1 / 2 : ℝ) ≤ 2 := by
      have hb := Real.exp_bound (x := (1 / 2 : ℝ)) (n := 2) (by norm_num) (by norm_num)
      rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at hb
      have habs := (abs_le.mp hb).2
      norm_num [Nat.factorial] at habs
      linarith
    have h2 := Real.log_le_log (Real.exp_pos _) h1
    rwa [Real.log_exp] at h2
  have hpow_le : (2 : ℝ) ^ (Nat.log 2 (24 * m)) ≤ (24 * m : ℕ) := by
    exact_mod_cast Nat.pow_log_le_self 2 (by omega : 24 * m ≠ 0)
  have hnatlog_le : (Nat.log 2 (24 * m) : ℝ) ≤ 2 * Real.log (24 * (m : ℝ)) := by
    have h1 := Real.log_le_log (by positivity) hpow_le
    rw [Real.log_pow, Nat.cast_mul, Nat.cast_ofNat] at h1
    nlinarith [Nat.cast_nonneg (α := ℝ) (Nat.log 2 (24 * m))]
  have hlog_rpow : Real.log (24 * (m : ℝ)) ≤ β⁻¹ * (24 * (m : ℝ)) ^ β := by
    have hy : 0 < (24 * (m : ℝ)) ^ β := by positivity
    have h1 : Real.log ((24 * (m : ℝ)) ^ β) ≤ (24 * (m : ℝ)) ^ β :=
      (Real.log_le_sub_one_of_pos hy).trans (by linarith)
    rw [Real.log_rpow (by positivity)] at h1
    have h2 := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hβ.le)
    rwa [← mul_assoc, inv_mul_cancel₀ hβ.ne', one_mul] at h2
  have hC_le : C ≤ (m : ℝ) ^ (5 * ε) := by
    have hnat : Nat.ceil (C ^ (5 * ε)⁻¹) ≤ m :=
      le_trans (Nat.le_add_right _ 1) (le_trans (le_max_right _ _) hm)
    have hge : C ^ (5 * ε)⁻¹ ≤ (m : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hnat)
    have h1 := Real.rpow_le_rpow (by positivity) hge (by positivity : (0 : ℝ) ≤ 5 * ε)
    rwa [← Real.rpow_mul hC_pos.le, inv_mul_cancel₀ (by positivity), Real.rpow_one] at h1
  have hmβ_ge1 : (1 : ℝ) ≤ (m : ℝ) ^ β :=
    (Real.rpow_zero _).symm.trans_le (Real.rpow_le_rpow_of_exponent_le hm_ge1 hβ.le)
  calc ((Nat.log 2 (24 * m) + 2 : ℕ) : ℝ)
      = (Nat.log 2 (24 * m) : ℝ) + 2 := by push_cast; ring
    _ ≤ 2 * (β⁻¹ * (24 * (m : ℝ)) ^ β) + 2 := by linarith [hnatlog_le, hlog_rpow]
    _ = ((2 / β) * (24 : ℝ) ^ β) * (m : ℝ) ^ β + 2 := by
        rw [Real.mul_rpow (by norm_num) hm_pos.le]; ring
    _ ≤ ((2 / β) * (24 : ℝ) ^ β) * (m : ℝ) ^ β + 2 * (m : ℝ) ^ β := by linarith
    _ = C * (m : ℝ) ^ β := by dsimp only [C]; ring
    _ ≤ (m : ℝ) ^ (5 * ε) * (m : ℝ) ^ β := by gcongr
    _ = (m : ℝ) ^ (15 * ε) := by
        rw [← Real.rpow_add hm_pos]; congr 1; dsimp only [β]; ring

/-- Lower bound `2 * r ≤ |λ_β - λ_α|` for `β ≠ α` from `Q_α(H₀) ≤ 4 * m ^ (3 * δ)`. -/
theorem contour_gap_ge {m : ℕ} (hm : 1 ≤ m) {δ : ℝ} {H₀ : Matrix (Fin m) (Fin m) ℂ}
    (hH₀ : H₀.IsHermitian) {α : Fin (Fintype.card (Fin m))}
    (hsimple : ∀ β : Fin (Fintype.card (Fin m)), β ≠ α →
      hH₀.eigenvalues₀ β ≠ hH₀.eigenvalues₀ α)
    (hQ : eigenvalueQ H₀ hH₀ α ≤ 4 * (m : ℝ) ^ (3 * δ))
    {β : Fin (Fintype.card (Fin m))} (hβα : β ≠ α) :
    2 * ((1 / 4 : ℝ) * (m : ℝ) ^ (-1 - 3 * δ / 2)) ≤
      |hH₀.eigenvalues₀ β - hH₀.eigenvalues₀ α| := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hterm : ((hH₀.eigenvalues₀ β - hH₀.eigenvalues₀ α) ^ 2)⁻¹ ≤
      ∑ γ ∈ Finset.univ.erase α, ((hH₀.eigenvalues₀ γ - hH₀.eigenvalues₀ α) ^ 2)⁻¹ :=
    Finset.single_le_sum (f := fun γ ↦ ((hH₀.eigenvalues₀ γ - hH₀.eigenvalues₀ α) ^ 2)⁻¹)
      (fun _ _ ↦ inv_nonneg.mpr (sq_nonneg _)) (Finset.mem_erase.mpr ⟨hβα, Finset.mem_univ _⟩)
  have hQ_eq := eigenvalueQ_eq H₀ hH₀ α
  rw [hQ_eq] at hQ
  have hsum_le : ∑ γ ∈ Finset.univ.erase α, ((hH₀.eigenvalues₀ γ - hH₀.eigenvalues₀ α) ^ 2)⁻¹ ≤
      (m : ℝ) ^ 2 * (4 * (m : ℝ) ^ (3 * δ)) := by
    have hmul := mul_le_mul_of_nonneg_left hQ (by positivity : (0 : ℝ) ≤ (m : ℝ) ^ 2)
    rwa [← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul] at hmul
  have hinv_le : ((hH₀.eigenvalues₀ β - hH₀.eigenvalues₀ α) ^ 2)⁻¹ ≤
      4 * (m : ℝ) ^ (2 + 3 * δ) := by
    refine (hterm.trans hsum_le).trans_eq ?_
    rw [← Real.rpow_natCast (m : ℝ) 2]
    calc (m : ℝ) ^ ((2 : ℕ) : ℝ) * (4 * (m : ℝ) ^ (3 * δ))
        = 4 * ((m : ℝ) ^ (2 : ℝ) * (m : ℝ) ^ (3 * δ)) := by push_cast; ring
      _ = 4 * (m : ℝ) ^ (2 + 3 * δ) := by rw [← Real.rpow_add hm_pos]
  have hne : hH₀.eigenvalues₀ β - hH₀.eigenvalues₀ α ≠ 0 := sub_ne_zero.mpr (hsimple β hβα)
  have hsq_pos : 0 < (hH₀.eigenvalues₀ β - hH₀.eigenvalues₀ α) ^ 2 := sq_pos_of_ne_zero hne
  have hsq_ge : (4 * (m : ℝ) ^ (2 + 3 * δ))⁻¹ ≤ (hH₀.eigenvalues₀ β - hH₀.eigenvalues₀ α) ^ 2 := by
    have h1 := inv_anti₀ (inv_pos.mpr hsq_pos) hinv_le
    rwa [inv_inv] at h1
  have hlhs_sq : (2 * ((1 / 4 : ℝ) * (m : ℝ) ^ (-1 - 3 * δ / 2))) ^ 2 =
      (4 * (m : ℝ) ^ (2 + 3 * δ))⁻¹ := by
    rw [show 2 * ((1 / 4 : ℝ) * (m : ℝ) ^ (-1 - 3 * δ / 2)) =
      (1 / 2 : ℝ) * (m : ℝ) ^ (-1 - 3 * δ / 2) by ring,
      mul_pow, ← Real.rpow_natCast ((m : ℝ) ^ _), ← Real.rpow_mul hm_pos.le,
      mul_inv, ← Real.rpow_neg hm_pos.le]
    congr 1
    · norm_num
    · congr 1; push_cast; ring
  have hsq_abs : (2 * ((1 / 4 : ℝ) * (m : ℝ) ^ (-1 - 3 * δ / 2))) ^ 2 ≤
      |hH₀.eigenvalues₀ β - hH₀.eigenvalues₀ α| ^ 2 := by
    rw [sq_abs, hlhs_sq]; exact hsq_ge
  exact (sq_le_sq₀ (by positivity) (abs_nonneg _)).mp hsq_abs

/-- Every point on `sphere (λ_α(H₀) : ℂ) r` lies outside `spectrum ℂ H₀`. -/
theorem contour_notMem_spectrum {m : ℕ} (hm : 1 ≤ m) {δ : ℝ} {H₀ : Matrix (Fin m) (Fin m) ℂ}
    (hH₀ : H₀.IsHermitian) {α : Fin (Fintype.card (Fin m))}
    (hsimple : ∀ β : Fin (Fintype.card (Fin m)), β ≠ α →
      hH₀.eigenvalues₀ β ≠ hH₀.eigenvalues₀ α)
    (hQ : eigenvalueQ H₀ hH₀ α ≤ 4 * (m : ℝ) ^ (3 * δ))
    {z : ℂ} (hz : z ∈ sphere (hH₀.eigenvalues₀ α : ℂ) ((1 / 4 : ℝ) * (m : ℝ) ^ (-1 - 3 * δ / 2))) :
    z ∉ spectrum ℂ H₀ := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  set r : ℝ := (1 / 4 : ℝ) * (m : ℝ) ^ (-1 - 3 * δ / 2)
  have hr_pos : 0 < r := by positivity
  have hdist : ‖z - (hH₀.eigenvalues₀ α : ℂ)‖ = r := mem_sphere_iff_norm.mp hz
  refine notMem_spectrum_of_forall_eigenvalues₀_ne hH₀ fun β heq ↦ ?_
  by_cases hβα : β = α
  · subst hβα
    rw [← heq, sub_self, norm_zero] at hdist
    linarith
  · have hgap : 2 * r ≤ |hH₀.eigenvalues₀ β - hH₀.eigenvalues₀ α| :=
      contour_gap_ge hm hH₀ hsimple hQ hβα
    have hnorm_eq : ‖z - (hH₀.eigenvalues₀ α : ℂ)‖ =
        |hH₀.eigenvalues₀ β - hH₀.eigenvalues₀ α| := by
      rw [← heq, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    linarith

/-- Off-axis squared-resolvent entrywise bound on `sphere (λ_α(H₀)) r`:
`‖((H₀ - z • 1)⁻¹)^2 a b‖ ≤ 128 * m ^ (1 + 3 * δ + 30 * ε)`. -/
theorem contour_norm_inv_sq_apply_le {m : ℕ} (hm : 4 ≤ m) {δ ε M Λ : ℝ}
    (hδ_le : δ ≤ 1 / 4) (hε : 0 < ε) (hε_le : ε ≤ δ / 120)
    {H₀ : Matrix (Fin m) (Fin m) ℂ} (hL : HasLocalResolventBound H₀ ε M Λ)
    (hΛ : Λ ≤ 1) (hM : ‖H₀‖ ≤ M - 2)
    {α : Fin (Fintype.card (Fin m))}
    (hsimple : ∀ β : Fin (Fintype.card (Fin m)), β ≠ α →
      hL.isHermitian.eigenvalues₀ β ≠ hL.isHermitian.eigenvalues₀ α)
    (hQ : eigenvalueQ H₀ hL.isHermitian α ≤ 4 * (m : ℝ) ^ (3 * δ))
    {z : ℂ} (hz : z ∈ sphere (hL.isHermitian.eigenvalues₀ α : ℂ)
      ((1 / 4 : ℝ) * (m : ℝ) ^ (-1 - 3 * δ / 2)))
    (a b : Fin m) :
    ‖((H₀ - z • 1)⁻¹ * (H₀ - z • 1)⁻¹) a b‖ ≤ 128 * (m : ℝ) ^ (1 + 3 * δ + 30 * ε) := by
  have hm1 : 1 ≤ m := by omega
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have hm_ge1 : (1 : ℝ) ≤ m := by exact_mod_cast hm1
  set r : ℝ := (1 / 4 : ℝ) * (m : ℝ) ^ (-1 - 3 * δ / 2)
  have hr_pos : 0 < r := by positivity
  have hz_spec : z ∉ spectrum ℂ H₀ := contour_notMem_spectrum hm1 hL.isHermitian hsimple hQ hz
  have hη_le2 : (m : ℝ) ^ (-1 + 30 * ε) ≤ 2 :=
    ((Real.rpow_le_rpow_of_exponent_le hm_ge1 (by linarith)).trans_eq (Real.rpow_zero _)).trans
      (by norm_num)
  have hU_bnd (c k : Fin m) :
      ‖(hL.isHermitian.eigenvectorUnitary : Matrix (Fin m) (Fin m) ℂ) c k‖ ≤
        2 * (m : ℝ) ^ (-(1 : ℝ) / 2 + 15 * ε) :=
    hL.norm_eigenvectorUnitary_apply_le hm1 hΛ hM hη_le2 c k
  have hU_prod (k : Fin m) :
      ‖(hL.isHermitian.eigenvectorUnitary : Matrix (Fin m) (Fin m) ℂ) a k‖ *
        ‖(hL.isHermitian.eigenvectorUnitary : Matrix (Fin m) (Fin m) ℂ) b k‖ ≤
        4 * (m : ℝ) ^ (-1 + 30 * ε) := by
    calc ‖(hL.isHermitian.eigenvectorUnitary : Matrix (Fin m) (Fin m) ℂ) a k‖ *
          ‖(hL.isHermitian.eigenvectorUnitary : Matrix (Fin m) (Fin m) ℂ) b k‖
        ≤ (2 * (m : ℝ) ^ (-(1 : ℝ) / 2 + 15 * ε)) * (2 * (m : ℝ) ^ (-(1 : ℝ) / 2 + 15 * ε)) :=
          mul_le_mul (hU_bnd a k) (hU_bnd b k) (norm_nonneg _) (by positivity)
      _ = 4 * ((m : ℝ) ^ (-(1 : ℝ) / 2 + 15 * ε) * (m : ℝ) ^ (-(1 : ℝ) / 2 + 15 * ε)) := by ring
      _ = 4 * (m : ℝ) ^ (-1 + 30 * ε) := by
          rw [← Real.rpow_add hm_pos]; congr 2; ring
  have hstep1 : ‖((H₀ - z • 1)⁻¹ * (H₀ - z • 1)⁻¹) a b‖ ≤
      (4 * (m : ℝ) ^ (-1 + 30 * ε)) *
        ∑ k : Fin m, (‖(hL.isHermitian.eigenvalues k : ℂ) - z‖ ^ 2)⁻¹ := by
    rw [inv_sub_smul_one_sq_apply hL.isHermitian hz_spec a b]
    calc ‖∑ k : Fin m, _‖
        ≤ ∑ k : Fin m, ‖(hL.isHermitian.eigenvectorUnitary : Matrix (Fin m) (Fin m) ℂ) a k *
            (((hL.isHermitian.eigenvalues k : ℂ) - z) ^ 2)⁻¹ *
            star ((hL.isHermitian.eigenvectorUnitary : Matrix (Fin m) (Fin m) ℂ) b k)‖ :=
          norm_sum_le _ _
      _ ≤ ∑ k : Fin m, (4 * (m : ℝ) ^ (-1 + 30 * ε)) *
            (‖(hL.isHermitian.eigenvalues k : ℂ) - z‖ ^ 2)⁻¹ := by
          refine Finset.sum_le_sum fun k _ ↦ ?_
          rw [norm_mul, norm_mul, norm_inv, norm_pow, norm_star]
          calc ‖(hL.isHermitian.eigenvectorUnitary : Matrix (Fin m) (Fin m) ℂ) a k‖ *
                (‖(hL.isHermitian.eigenvalues k : ℂ) - z‖ ^ 2)⁻¹ *
                ‖(hL.isHermitian.eigenvectorUnitary : Matrix (Fin m) (Fin m) ℂ) b k‖
              = (‖(hL.isHermitian.eigenvectorUnitary : Matrix (Fin m) (Fin m) ℂ) a k‖ *
                  ‖(hL.isHermitian.eigenvectorUnitary : Matrix (Fin m) (Fin m) ℂ) b k‖) *
                (‖(hL.isHermitian.eigenvalues k : ℂ) - z‖ ^ 2)⁻¹ := by ring
            _ ≤ (4 * (m : ℝ) ^ (-1 + 30 * ε)) *
                (‖(hL.isHermitian.eigenvalues k : ℂ) - z‖ ^ 2)⁻¹ :=
                mul_le_mul_of_nonneg_right (hU_prod k) (by positivity)
      _ = _ := by rw [← Finset.mul_sum]
  -- Reindex sum from Fin m to Fin (Fintype.card (Fin m))
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin m)))
  have hreindex : ∑ k : Fin m, (‖(hL.isHermitian.eigenvalues k : ℂ) - z‖ ^ 2)⁻¹ =
      ∑ β : Fin (Fintype.card (Fin m)), (‖(hL.isHermitian.eigenvalues₀ β : ℂ) - z‖ ^ 2)⁻¹ :=
    (Fintype.sum_equiv e (fun β ↦ (‖(hL.isHermitian.eigenvalues₀ β : ℂ) - z‖ ^ 2)⁻¹)
      (fun k ↦ (‖(hL.isHermitian.eigenvalues k : ℂ) - z‖ ^ 2)⁻¹) fun β ↦ by
        simp [Matrix.IsHermitian.eigenvalues, e]).symm
  have hdist_α : ‖(hL.isHermitian.eigenvalues₀ α : ℂ) - z‖ = r := by
    rw [norm_sub_rev]; exact mem_sphere_iff_norm.mp hz
  have hdist_β (β : Fin (Fintype.card (Fin m))) (hβα : β ≠ α) :
      |hL.isHermitian.eigenvalues₀ β - hL.isHermitian.eigenvalues₀ α| / 2 ≤
        ‖(hL.isHermitian.eigenvalues₀ β : ℂ) - z‖ := by
    have hgap : 2 * r ≤ |hL.isHermitian.eigenvalues₀ β - hL.isHermitian.eigenvalues₀ α| :=
      contour_gap_ge hm1 hL.isHermitian hsimple hQ hβα
    have htri : ‖(hL.isHermitian.eigenvalues₀ β : ℂ) - (hL.isHermitian.eigenvalues₀ α : ℂ)‖ ≤
        ‖(hL.isHermitian.eigenvalues₀ β : ℂ) - z‖ + ‖z - (hL.isHermitian.eigenvalues₀ α : ℂ)‖ :=
      norm_sub_le_norm_sub_add_norm_sub _ z _
    have hsub_eq : ‖(hL.isHermitian.eigenvalues₀ β : ℂ) - (hL.isHermitian.eigenvalues₀ α : ℂ)‖ =
        |hL.isHermitian.eigenvalues₀ β - hL.isHermitian.eigenvalues₀ α| := by
      rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    rw [hsub_eq, mem_sphere_iff_norm.mp hz] at htri
    linarith
  have hsum_le : ∑ β : Fin (Fintype.card (Fin m)),
        (‖(hL.isHermitian.eigenvalues₀ β : ℂ) - z‖ ^ 2)⁻¹ ≤
      32 * (m : ℝ) ^ (2 + 3 * δ) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ α), hdist_α]
    have hα_term : (r ^ 2)⁻¹ = 16 * (m : ℝ) ^ (2 + 3 * δ) := by
      dsimp only [r]
      rw [mul_pow, ← Real.rpow_natCast ((m : ℝ) ^ _), ← Real.rpow_mul hm_pos.le,
        mul_inv, ← Real.rpow_neg hm_pos.le]
      congr 1
      · norm_num
      · congr 1; push_cast; ring
    have hrest : ∑ β ∈ Finset.univ.erase α, (‖(hL.isHermitian.eigenvalues₀ β : ℂ) - z‖ ^ 2)⁻¹ ≤
        4 * ∑ β ∈ Finset.univ.erase α,
          ((hL.isHermitian.eigenvalues₀ β - hL.isHermitian.eigenvalues₀ α) ^ 2)⁻¹ := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun β hβ ↦ ?_
      have hβα : β ≠ α := Finset.ne_of_mem_erase hβ
      have hne : hL.isHermitian.eigenvalues₀ β - hL.isHermitian.eigenvalues₀ α ≠ 0 :=
        sub_ne_zero.mpr (hsimple β hβα)
      have hpos : 0 < |hL.isHermitian.eigenvalues₀ β - hL.isHermitian.eigenvalues₀ α| / 2 :=
        div_pos (abs_pos.mpr hne) (by norm_num)
      have hsq := pow_le_pow_left₀ hpos.le (hdist_β β hβα) 2
      have hinv := inv_anti₀ (pow_pos hpos 2) hsq
      refine hinv.trans_eq ?_
      rw [div_pow, sq_abs, inv_div, div_eq_mul_inv]; ring
    have hQ_eq := eigenvalueQ_eq H₀ hL.isHermitian α
    rw [hQ_eq] at hQ
    have hsumQ : ∑ β ∈ Finset.univ.erase α,
          ((hL.isHermitian.eigenvalues₀ β - hL.isHermitian.eigenvalues₀ α) ^ 2)⁻¹ ≤
        4 * (m : ℝ) ^ (2 + 3 * δ) := by
      have hmul := mul_le_mul_of_nonneg_left hQ (by positivity : (0 : ℝ) ≤ (m : ℝ) ^ 2)
      rw [← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul] at hmul
      refine hmul.trans_eq ?_
      rw [← Real.rpow_natCast (m : ℝ) 2]
      calc (m : ℝ) ^ ((2 : ℕ) : ℝ) * (4 * (m : ℝ) ^ (3 * δ))
          = 4 * ((m : ℝ) ^ (2 : ℝ) * (m : ℝ) ^ (3 * δ)) := by push_cast; ring
        _ = 4 * (m : ℝ) ^ (2 + 3 * δ) := by rw [← Real.rpow_add hm_pos]
    linarith
  calc ‖((H₀ - z • 1)⁻¹ * (H₀ - z • 1)⁻¹) a b‖
      ≤ (4 * (m : ℝ) ^ (-1 + 30 * ε)) *
          ∑ β : Fin (Fintype.card (Fin m)), (‖(hL.isHermitian.eigenvalues₀ β : ℂ) - z‖ ^ 2)⁻¹ := by
        rw [← hreindex]; exact hstep1
    _ ≤ (4 * (m : ℝ) ^ (-1 + 30 * ε)) * (32 * (m : ℝ) ^ (2 + 3 * δ)) := by gcongr
    _ = 128 * ((m : ℝ) ^ (-1 + 30 * ε) * (m : ℝ) ^ (2 + 3 * δ)) := by ring
    _ = 128 * (m : ℝ) ^ (1 + 3 * δ + 30 * ε) := by
        rw [← Real.rpow_add hm_pos]; congr 2; ring

/-- Off-axis resolvent entrywise bound on `sphere (λ_α(H₀)) r`:
`‖(H₀ - z • 1)⁻¹ a b‖ ≤ 112 * m ^ (3 * δ / 2 + 45 * ε)`. -/
theorem contour_norm_inv_apply_le {m : ℕ} (hm : 4 ≤ m) {δ ε M Λ : ℝ}
    (hδ_le : δ ≤ 1 / 4) (hε : 0 < ε) (hε_le : ε ≤ δ / 120)
    {H₀ : Matrix (Fin m) (Fin m) ℂ} (hL : HasLocalResolventBound H₀ ε M Λ)
    (hΛ : Λ ≤ 1) (hnorm : ‖H₀‖ ≤ 24 * (m : ℝ) ^ (2 * ε)) (hM : ‖H₀‖ ≤ M - 2)
    {α : Fin (Fintype.card (Fin m))}
    (hsimple : ∀ β : Fin (Fintype.card (Fin m)), β ≠ α →
      hL.isHermitian.eigenvalues₀ β ≠ hL.isHermitian.eigenvalues₀ α)
    (hQ : eigenvalueQ H₀ hL.isHermitian α ≤ 4 * (m : ℝ) ^ (3 * δ))
    (hlog : ((Nat.log 2 (24 * m) + 2 : ℕ) : ℝ) ≤ (m : ℝ) ^ (15 * ε))
    {z : ℂ} (hz : z ∈ sphere (hL.isHermitian.eigenvalues₀ α : ℂ)
      ((1 / 4 : ℝ) * (m : ℝ) ^ (-1 - 3 * δ / 2)))
    (a b : Fin m) :
    ‖(H₀ - z • 1)⁻¹ a b‖ ≤ 112 * (m : ℝ) ^ (3 * δ / 2 + 45 * ε) := by
  have hm1 : 1 ≤ m := by omega
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have hm_ge1 : (1 : ℝ) ≤ m := by exact_mod_cast hm1
  set r : ℝ := (1 / 4 : ℝ) * (m : ℝ) ^ (-1 - 3 * δ / 2)
  set η₀ : ℝ := (m : ℝ) ^ (-1 + 30 * ε)
  have hr_pos : 0 < r := by positivity
  have hη₀_pos : 0 < η₀ := Real.rpow_pos_of_pos hm_pos _
  have hz_spec : z ∉ spectrum ℂ H₀ := contour_notMem_spectrum hm1 hL.isHermitian hsimple hQ hz
  have hη_le2 : η₀ ≤ 2 :=
    ((Real.rpow_le_rpow_of_exponent_le hm_ge1 (by linarith)).trans_eq (Real.rpow_zero _)).trans
      (by norm_num)
  have hU_prod (k : Fin m) :
      ‖(hL.isHermitian.eigenvectorUnitary : Matrix (Fin m) (Fin m) ℂ) a k‖ *
        ‖(hL.isHermitian.eigenvectorUnitary : Matrix (Fin m) (Fin m) ℂ) b k‖ ≤ 4 * η₀ := by
    have ha := hL.norm_eigenvectorUnitary_apply_le hm1 hΛ hM hη_le2 a k
    have hb := hL.norm_eigenvectorUnitary_apply_le hm1 hΛ hM hη_le2 b k
    calc _ ≤ (2 * (m : ℝ) ^ (-(1 : ℝ) / 2 + 15 * ε)) * (2 * (m : ℝ) ^ (-(1 : ℝ) / 2 + 15 * ε)) :=
            mul_le_mul ha hb (norm_nonneg _) (by positivity)
      _ = 4 * ((m : ℝ) ^ (-(1 : ℝ) / 2 + 15 * ε) * (m : ℝ) ^ (-(1 : ℝ) / 2 + 15 * ε)) := by ring
      _ = 4 * η₀ := by rw [← Real.rpow_add hm_pos]; dsimp only [η₀]; congr 2; ring
  rw [hL.isHermitian.inv_sub_smul_one_apply hz_spec a b]
  have hstep1 : ‖∑ k : Fin m, (hL.isHermitian.eigenvectorUnitary : Matrix (Fin m) (Fin m) ℂ) a k *
        ((hL.isHermitian.eigenvalues k : ℂ) - z)⁻¹ *
        star ((hL.isHermitian.eigenvectorUnitary : Matrix (Fin m) (Fin m) ℂ) b k)‖ ≤
      (4 * η₀) * ∑ β : Fin (Fintype.card (Fin m)), ‖(hL.isHermitian.eigenvalues₀ β : ℂ) - z‖⁻¹ := by
    let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin m)))
    have hreindex : ∑ k : Fin m, ‖(hL.isHermitian.eigenvalues k : ℂ) - z‖⁻¹ =
        ∑ β : Fin (Fintype.card (Fin m)), ‖(hL.isHermitian.eigenvalues₀ β : ℂ) - z‖⁻¹ :=
      (Fintype.sum_equiv e (fun β ↦ ‖(hL.isHermitian.eigenvalues₀ β : ℂ) - z‖⁻¹)
        (fun k ↦ ‖(hL.isHermitian.eigenvalues k : ℂ) - z‖⁻¹) fun β ↦ by
          simp [Matrix.IsHermitian.eigenvalues, e]).symm
    rw [← hreindex, Finset.mul_sum]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
    rw [norm_mul, norm_mul, norm_inv, norm_star]
    calc ‖(hL.isHermitian.eigenvectorUnitary : Matrix (Fin m) (Fin m) ℂ) a k‖ *
          ‖(hL.isHermitian.eigenvalues k : ℂ) - z‖⁻¹ *
          ‖(hL.isHermitian.eigenvectorUnitary : Matrix (Fin m) (Fin m) ℂ) b k‖
        = (‖(hL.isHermitian.eigenvectorUnitary : Matrix (Fin m) (Fin m) ℂ) a k‖ *
            ‖(hL.isHermitian.eigenvectorUnitary : Matrix (Fin m) (Fin m) ℂ) b k‖) *
          ‖(hL.isHermitian.eigenvalues k : ℂ) - z‖⁻¹ := by ring
      _ ≤ (4 * η₀) * ‖(hL.isHermitian.eigenvalues k : ℂ) - z‖⁻¹ :=
          mul_le_mul_of_nonneg_right (hU_prod k) (by positivity)
  -- Split sum into α, S_near, and S_far
  have hdist_α : ‖(hL.isHermitian.eigenvalues₀ α : ℂ) - z‖ = r := by
    rw [norm_sub_rev]; exact mem_sphere_iff_norm.mp hz
  have hdist_β (β : Fin (Fintype.card (Fin m))) (hβα : β ≠ α) :
      |hL.isHermitian.eigenvalues₀ β - hL.isHermitian.eigenvalues₀ α| / 2 ≤
        ‖(hL.isHermitian.eigenvalues₀ β : ℂ) - z‖ := by
    have hgap : 2 * r ≤ |hL.isHermitian.eigenvalues₀ β - hL.isHermitian.eigenvalues₀ α| :=
      contour_gap_ge hm1 hL.isHermitian hsimple hQ hβα
    have htri : ‖(hL.isHermitian.eigenvalues₀ β : ℂ) - (hL.isHermitian.eigenvalues₀ α : ℂ)‖ ≤
        ‖(hL.isHermitian.eigenvalues₀ β : ℂ) - z‖ + ‖z - (hL.isHermitian.eigenvalues₀ α : ℂ)‖ :=
      norm_sub_le_norm_sub_add_norm_sub _ z _
    have hsub_eq : ‖(hL.isHermitian.eigenvalues₀ β : ℂ) - (hL.isHermitian.eigenvalues₀ α : ℂ)‖ =
        |hL.isHermitian.eigenvalues₀ β - hL.isHermitian.eigenvalues₀ α| := by
      rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    rw [hsub_eq, mem_sphere_iff_norm.mp hz] at htri
    linarith
  let S_near : Finset (Fin (Fintype.card (Fin m))) :=
    (Finset.univ.erase α).filter fun β ↦
      |hL.isHermitian.eigenvalues₀ β - hL.isHermitian.eigenvalues₀ α| ≤ η₀
  let S_far : Finset (Fin (Fintype.card (Fin m))) :=
    (Finset.univ.erase α).filter fun β ↦
      η₀ < |hL.isHermitian.eigenvalues₀ β - hL.isHermitian.eigenvalues₀ α|
  have hsplit : ∑ β : Fin (Fintype.card (Fin m)), ‖(hL.isHermitian.eigenvalues₀ β : ℂ) - z‖⁻¹ =
      r⁻¹ + ∑ β ∈ S_near, ‖(hL.isHermitian.eigenvalues₀ β : ℂ) - z‖⁻¹ +
        ∑ β ∈ S_far, ‖(hL.isHermitian.eigenvalues₀ β : ℂ) - z‖⁻¹ := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ α), hdist_α, add_assoc]
    congr 1
    have hdisj : Disjoint S_near S_far := Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ by linarith
    have hunion : S_near ∪ S_far = Finset.univ.erase α := by
      ext β; simp only [S_near, S_far, Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
      · intro h; rcases le_or_gt |hL.isHermitian.eigenvalues₀ β - hL.isHermitian.eigenvalues₀ α| η₀
          with hle | hgt
        · exact Or.inl ⟨h, hle⟩
        · exact Or.inr ⟨h, hgt⟩
    rw [← Finset.sum_union hdisj, hunion]
  -- 1. α term: 4 η₀ * r⁻¹ ≤ 16 m^(3δ/2 + 45ε)
  have hα_bnd : (4 * η₀) * r⁻¹ ≤ 16 * (m : ℝ) ^ (3 * δ / 2 + 45 * ε) := by
    have hr_inv : r⁻¹ = 4 * (m : ℝ) ^ (1 + 3 * δ / 2) := by
      dsimp only [r]
      rw [mul_inv, ← Real.rpow_neg hm_pos.le]
      congr 1
      · norm_num
      · congr 1; ring
    calc (4 * η₀) * r⁻¹
        = 16 * ((m : ℝ) ^ (-1 + 30 * ε) * (m : ℝ) ^ (1 + 3 * δ / 2)) := by
          rw [hr_inv]; dsimp only [η₀]; ring
      _ = 16 * (m : ℝ) ^ (3 * δ / 2 + 30 * ε) := by
          rw [← Real.rpow_add hm_pos]; congr 2; ring
      _ ≤ 16 * (m : ℝ) ^ (3 * δ / 2 + 45 * ε) :=
          mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow_of_exponent_le hm_ge1 (by linarith)) (by norm_num)
  -- 2. Near sum via Cauchy-Schwarz: 4 η₀ * ∑_{S_near} ≤ 32 m^(3δ/2 + 45ε)
  have hnear_bnd : (4 * η₀) * ∑ β ∈ S_near, ‖(hL.isHermitian.eigenvalues₀ β : ℂ) - z‖⁻¹ ≤
      32 * (m : ℝ) ^ (3 * δ / 2 + 45 * ε) := by
    have hsum_inv : ∑ β ∈ S_near, ‖(hL.isHermitian.eigenvalues₀ β : ℂ) - z‖⁻¹ ≤
        2 * ∑ β ∈ S_near, |hL.isHermitian.eigenvalues₀ β - hL.isHermitian.eigenvalues₀ α|⁻¹ := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun β hβ ↦ ?_
      have hβα : β ≠ α := Finset.ne_of_mem_erase (Finset.mem_filter.mp hβ).1
      have hpos : 0 < |hL.isHermitian.eigenvalues₀ β - hL.isHermitian.eigenvalues₀ α| / 2 :=
        div_pos (abs_pos.mpr (sub_ne_zero.mpr (hsimple β hβα))) (by norm_num)
      refine (inv_anti₀ hpos (hdist_β β hβα)).trans_eq ?_
      rw [inv_div, div_eq_mul_inv, mul_comm]
    have hcs :
        (∑ β ∈ S_near, |hL.isHermitian.eigenvalues₀ β - hL.isHermitian.eigenvalues₀ α|⁻¹) ^ 2 ≤
        (S_near.card : ℝ) * ∑ β ∈ S_near,
          ((hL.isHermitian.eigenvalues₀ β - hL.isHermitian.eigenvalues₀ α) ^ 2)⁻¹ := by
      have h1 := Finset.sum_mul_sq_le_sq_mul_sq S_near (fun _ ↦ (1 : ℝ))
        (fun β ↦ |hL.isHermitian.eigenvalues₀ β - hL.isHermitian.eigenvalues₀ α|⁻¹)
      simpa [inv_pow, sq_abs] using h1
    have hcard : (S_near.card : ℝ) ≤ 4 * (m : ℝ) * η₀ := by
      have hsub : S_near ⊆ Finset.univ.filter fun β ↦
          |hL.isHermitian.eigenvalues₀ β - hL.isHermitian.eigenvalues₀ α| ≤ η₀ :=
        fun β hβ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hβ).2⟩
      exact (Nat.cast_le.mpr (Finset.card_le_card hsub)).trans
        (hL.card_eigenvalues₀_mem_Icc_le hm1 hΛ hM (hL.isHermitian.eigenvalues₀ α) le_rfl)
    have hsumQ : ∑ β ∈ S_near,
          ((hL.isHermitian.eigenvalues₀ β - hL.isHermitian.eigenvalues₀ α) ^ 2)⁻¹ ≤
        4 * (m : ℝ) ^ (2 + 3 * δ) := by
      have hsub : S_near ⊆ Finset.univ.erase α := Finset.filter_subset _ _
      have hle := Finset.sum_le_sum_of_subset_of_nonneg
        (f := fun β ↦ ((hL.isHermitian.eigenvalues₀ β - hL.isHermitian.eigenvalues₀ α) ^ 2)⁻¹)
        hsub (fun _ _ _ ↦ inv_nonneg.mpr (sq_nonneg _))
      have hQ_eq := eigenvalueQ_eq H₀ hL.isHermitian α
      rw [hQ_eq] at hQ
      have hmul := mul_le_mul_of_nonneg_left hQ (by positivity : (0 : ℝ) ≤ (m : ℝ) ^ 2)
      rw [← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul] at hmul
      refine (hle.trans hmul).trans_eq ?_
      rw [← Real.rpow_natCast (m : ℝ) 2]
      calc (m : ℝ) ^ ((2 : ℕ) : ℝ) * (4 * (m : ℝ) ^ (3 * δ))
          = 4 * ((m : ℝ) ^ (2 : ℝ) * (m : ℝ) ^ (3 * δ)) := by push_cast; ring
        _ = 4 * (m : ℝ) ^ (2 + 3 * δ) := by rw [← Real.rpow_add hm_pos]
    have hprod_sq : (S_near.card : ℝ) * ∑ β ∈ S_near,
          ((hL.isHermitian.eigenvalues₀ β - hL.isHermitian.eigenvalues₀ α) ^ 2)⁻¹ ≤
        (4 * (m : ℝ) ^ (1 + 3 * δ / 2 + 15 * ε)) ^ 2 := by
      calc (S_near.card : ℝ) * ∑ β ∈ S_near, _
          ≤ (4 * (m : ℝ) * η₀) * (4 * (m : ℝ) ^ (2 + 3 * δ)) :=
            mul_le_mul hcard hsumQ (Finset.sum_nonneg fun _ _ ↦ by positivity) (by positivity)
        _ = 16 * ((m : ℝ) * (m : ℝ) ^ (-1 + 30 * ε) * (m : ℝ) ^ (2 + 3 * δ)) := by
            dsimp only [η₀]; ring
        _ = 16 * (m : ℝ) ^ (2 + 3 * δ + 30 * ε) := by
            congr 1
            conv_lhs => lhs; lhs; rw [← Real.rpow_one (m : ℝ)]
            rw [← Real.rpow_add hm_pos, ← Real.rpow_add hm_pos]; congr 1; ring
        _ = (4 * (m : ℝ) ^ (1 + 3 * δ / 2 + 15 * ε)) ^ 2 := by
            rw [mul_pow, ← Real.rpow_natCast ((m : ℝ) ^ _), ← Real.rpow_mul hm_pos.le]
            congr 1
            · norm_num
            · congr 1; push_cast; ring
    have hsum_abs_le : ∑ β ∈ S_near,
          |hL.isHermitian.eigenvalues₀ β - hL.isHermitian.eigenvalues₀ α|⁻¹ ≤
        4 * (m : ℝ) ^ (1 + 3 * δ / 2 + 15 * ε) :=
      (sq_le_sq₀ (Finset.sum_nonneg fun _ _ ↦ by positivity) (by positivity)).mp
        (hcs.trans hprod_sq)
    calc (4 * η₀) * ∑ β ∈ S_near, ‖(hL.isHermitian.eigenvalues₀ β : ℂ) - z‖⁻¹
        ≤ (4 * η₀) * (2 * (4 * (m : ℝ) ^ (1 + 3 * δ / 2 + 15 * ε))) := by
          gcongr; exact hsum_inv.trans (by gcongr)
      _ = 32 * ((m : ℝ) ^ (-1 + 30 * ε) * (m : ℝ) ^ (1 + 3 * δ / 2 + 15 * ε)) := by
          dsimp only [η₀]; ring
      _ = 32 * (m : ℝ) ^ (3 * δ / 2 + 45 * ε) := by
          rw [← Real.rpow_add hm_pos]; congr 2; ring
  -- 3. Far sum via J = Nat.log 2 (24 * m) + 2 dyadic shells: 4 η₀ * ∑_{S_far} ≤ 64 m^(3δ/2 + 45ε)
  have hfar_bnd : (4 * η₀) * ∑ β ∈ S_far, ‖(hL.isHermitian.eigenvalues₀ β : ℂ) - z‖⁻¹ ≤
      64 * (m : ℝ) ^ (3 * δ / 2 + 45 * ε) := by
    let J : ℕ := Nat.log 2 (24 * m) + 2
    let shell (j : ℕ) : Finset (Fin (Fintype.card (Fin m))) :=
      (Finset.univ.erase α).filter fun β ↦
        (2 : ℝ) ^ j * η₀ < |hL.isHermitian.eigenvalues₀ β - hL.isHermitian.eigenvalues₀ α| ∧
        |hL.isHermitian.eigenvalues₀ β - hL.isHermitian.eigenvalues₀ α| ≤ (2 : ℝ) ^ (j + 1) * η₀
    have heig_le (β : Fin (Fintype.card (Fin m))) :
        |hL.isHermitian.eigenvalues₀ β| ≤ 24 * (m : ℝ) ^ (2 * ε) := by
      let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin m)))
      have h1 : ‖hL.isHermitian.eigenvalues (e β)‖ ≤ ‖hL.isHermitian.eigenvalues‖ :=
        norm_le_pi_norm _ _
      rw [← hL.isHermitian.l2_opNorm_eq_norm_eigenvalues, Real.norm_eq_abs] at h1
      have heq : hL.isHermitian.eigenvalues (e β) = hL.isHermitian.eigenvalues₀ β := by
        simp [Matrix.IsHermitian.eigenvalues, e]
      rw [heq] at h1
      exact h1.trans hnorm
    have htop : 48 * (m : ℝ) ^ (2 * ε) ≤ (2 : ℝ) ^ J * η₀ := by
      have h2J : (48 * m : ℝ) ≤ (2 : ℝ) ^ J := by
        have h1 : 24 * m < 2 ^ (Nat.log 2 (24 * m) + 1) :=
          Nat.lt_pow_succ_log_self (by norm_num) (24 * m)
        have h2 : 48 * m ≤ 2 ^ J := by
          have : 2 ^ J = 2 * 2 ^ (Nat.log 2 (24 * m) + 1) := by
            dsimp only [J]; rw [pow_succ']
          omega
        exact_mod_cast h2
      have hm_rpow : (m : ℝ) ^ (2 * ε) ≤ (m : ℝ) * η₀ := by
        dsimp only [η₀]
        conv_rhs => lhs; rw [← Real.rpow_one (m : ℝ)]
        rw [← Real.rpow_add hm_pos]
        exact Real.rpow_le_rpow_of_exponent_le hm_ge1 (by linarith)
      calc 48 * (m : ℝ) ^ (2 * ε)
          ≤ 48 * ((m : ℝ) * η₀) := by gcongr
        _ = (48 * (m : ℝ)) * η₀ := by ring
        _ ≤ (2 : ℝ) ^ J * η₀ := by gcongr
    have hcover : S_far ⊆ (Finset.range J).biUnion shell := by
      intro β hβ
      have hmem_er : β ∈ Finset.univ.erase α := (Finset.mem_filter.mp hβ).1
      have hgt : η₀ < |hL.isHermitian.eigenvalues₀ β - hL.isHermitian.eigenvalues₀ α| :=
        (Finset.mem_filter.mp hβ).2
      have hle : |hL.isHermitian.eigenvalues₀ β - hL.isHermitian.eigenvalues₀ α| ≤
          (2 : ℝ) ^ J * η₀ := by
        have htri := abs_sub (hL.isHermitian.eigenvalues₀ β) (hL.isHermitian.eigenvalues₀ α)
        linarith [heig_le β, heig_le α, htop]
      suffices hex : ∀ K : ℕ, ∀ x : ℝ, η₀ < x → x ≤ (2 : ℝ) ^ K * η₀ →
          ∃ j < K, (2 : ℝ) ^ j * η₀ < x ∧ x ≤ (2 : ℝ) ^ (j + 1) * η₀ by
        obtain ⟨j, hj, hlo, hhi⟩ := hex J _ hgt hle
        exact Finset.mem_biUnion.mpr
          ⟨j, Finset.mem_range.mpr hj, Finset.mem_filter.mpr ⟨hmem_er, hlo, hhi⟩⟩
      intro K
      induction K with
      | zero => intro x h1 h2; simp at h2; linarith
      | succ K ih =>
        intro x h1 h2
        by_cases hmid : x ≤ (2 : ℝ) ^ K * η₀
        · obtain ⟨j, hj, hlo, hhi⟩ := ih x h1 hmid
          exact ⟨j, Nat.lt_succ_of_lt hj, hlo, hhi⟩
        · exact ⟨K, Nat.lt_succ_self K, not_le.mp hmid, h2⟩
    have hshell_le (j : ℕ) :
        ∑ β ∈ shell j, ‖(hL.isHermitian.eigenvalues₀ β : ℂ) - z‖⁻¹ ≤ 16 * (m : ℝ) := by
      have hcard : ((shell j).card : ℝ) ≤ 4 * (m : ℝ) * ((2 : ℝ) ^ (j + 1) * η₀) := by
        have hsub : shell j ⊆ Finset.univ.filter fun β ↦
            |hL.isHermitian.eigenvalues₀ β - hL.isHermitian.eigenvalues₀ α| ≤
              (2 : ℝ) ^ (j + 1) * η₀ :=
          fun β hβ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hβ).2.2⟩
        have hr_ge : η₀ ≤ (2 : ℝ) ^ (j + 1) * η₀ :=
          le_mul_of_one_le_left hη₀_pos.le (one_le_pow₀ (by norm_num))
        exact (Nat.cast_le.mpr (Finset.card_le_card hsub)).trans
          (hL.card_eigenvalues₀_mem_Icc_le hm1 hΛ hM (hL.isHermitian.eigenvalues₀ α) hr_ge)
      have hterm (β : Fin (Fintype.card (Fin m))) (hβ : β ∈ shell j) :
          ‖(hL.isHermitian.eigenvalues₀ β : ℂ) - z‖⁻¹ ≤ 2 * ((2 : ℝ) ^ j * η₀)⁻¹ := by
        have hβα : β ≠ α := Finset.ne_of_mem_erase (Finset.mem_filter.mp hβ).1
        have hlo : (2 : ℝ) ^ j * η₀ <
            |hL.isHermitian.eigenvalues₀ β - hL.isHermitian.eigenvalues₀ α| :=
          (Finset.mem_filter.mp hβ).2.1
        have hhalf : ((2 : ℝ) ^ j * η₀) / 2 ≤ ‖(hL.isHermitian.eigenvalues₀ β : ℂ) - z‖ :=
          (div_le_div_of_nonneg_right hlo.le (by norm_num)).trans (hdist_β β hβα)
        refine (inv_anti₀ (by positivity) hhalf).trans_eq ?_
        rw [inv_div, div_eq_mul_inv, mul_comm]
      calc ∑ β ∈ shell j, ‖(hL.isHermitian.eigenvalues₀ β : ℂ) - z‖⁻¹
          ≤ ∑ _β ∈ shell j, (2 * ((2 : ℝ) ^ j * η₀)⁻¹) := Finset.sum_le_sum hterm
        _ = ((shell j).card : ℝ) * (2 * ((2 : ℝ) ^ j * η₀)⁻¹) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (4 * (m : ℝ) * ((2 : ℝ) ^ (j + 1) * η₀)) * (2 * ((2 : ℝ) ^ j * η₀)⁻¹) := by gcongr
        _ = 16 * (m : ℝ) := by
            rw [pow_succ]
            have h2j : ((2 : ℝ) ^ j) ≠ 0 := by positivity
            field_simp [hη₀_pos.ne', h2j]; ring
    have hsum_far : ∑ β ∈ S_far, ‖(hL.isHermitian.eigenvalues₀ β : ℂ) - z‖⁻¹ ≤
        16 * (m : ℝ) * (J : ℝ) := by
      have hbi : ∀ s : Finset ℕ,
          ∑ β ∈ s.biUnion shell, ‖(hL.isHermitian.eigenvalues₀ β : ℂ) - z‖⁻¹ ≤
          ∑ j ∈ s, ∑ β ∈ shell j, ‖(hL.isHermitian.eigenvalues₀ β : ℂ) - z‖⁻¹ := by
        intro s
        induction s using Finset.induction_on with
        | empty => simp
        | insert j s hj ih =>
          rw [Finset.biUnion_insert, Finset.sum_insert hj]
          exact ((le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦ by positivity)).trans_eq
            Finset.sum_union_inter).trans (add_le_add le_rfl ih)
      calc ∑ β ∈ S_far, ‖(hL.isHermitian.eigenvalues₀ β : ℂ) - z‖⁻¹
          ≤ ∑ β ∈ (Finset.range J).biUnion shell, ‖(hL.isHermitian.eigenvalues₀ β : ℂ) - z‖⁻¹ :=
            Finset.sum_le_sum_of_subset_of_nonneg hcover (fun _ _ _ ↦ by positivity)
        _ ≤ ∑ j ∈ Finset.range J, ∑ β ∈ shell j, ‖(hL.isHermitian.eigenvalues₀ β : ℂ) - z‖⁻¹ :=
            hbi (Finset.range J)
        _ ≤ ∑ _j ∈ Finset.range J, (16 * (m : ℝ)) := Finset.sum_le_sum fun j _ ↦ hshell_le j
        _ = 16 * (m : ℝ) * (J : ℝ) := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_comm]
    calc (4 * η₀) * ∑ β ∈ S_far, ‖(hL.isHermitian.eigenvalues₀ β : ℂ) - z‖⁻¹
        ≤ (4 * η₀) * (16 * (m : ℝ) * (J : ℝ)) := by gcongr
      _ ≤ (4 * η₀) * (16 * (m : ℝ) * (m : ℝ) ^ (15 * ε)) := by gcongr
      _ = 64 * ((m : ℝ) ^ (-1 + 30 * ε) * (m : ℝ) * (m : ℝ) ^ (15 * ε)) := by
          dsimp only [η₀]; ring
      _ = 64 * (m : ℝ) ^ (45 * ε) := by
          congr 1
          conv_lhs => lhs; rhs; rw [← Real.rpow_one (m : ℝ)]
          rw [← Real.rpow_add hm_pos, ← Real.rpow_add hm_pos]; congr 1; ring
      _ ≤ 64 * (m : ℝ) ^ (3 * δ / 2 + 45 * ε) :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hm_ge1 (by linarith))
            (by norm_num)
  refine hstep1.trans ?_
  rw [hsplit, mul_add, mul_add]
  linarith [hα_bnd, hnear_bnd, hfar_bnd]

end ContourBounds

/-! ### Elementary `ℓ¹`-norm perturbation theory for `R(s, z)` -/

section L1Perturbation

private lemma sum_norm_single_eq {m : ℕ} (p q : Fin m) (c : ℂ) :
    ∑ a : Fin m, ∑ b : Fin m, ‖(Matrix.single p q c : Matrix (Fin m) (Fin m) ℂ) a b‖ = ‖c‖ := by
  rw [Finset.sum_eq_single p]
  · rw [Finset.sum_eq_single q]
    · simp
    · intro b _ hbq
      simp [hbq.symm]
    · intro h
      exact absurd (Finset.mem_univ q) h
  · intro a _ hap
    exact Finset.sum_eq_zero fun b _ ↦ by simp [hap.symm]
  · intro h
    exact absurd (Finset.mem_univ p) h

/-- Total `ℓ¹` entry norm of `Matrix.symmElementary p q` is at most `2`. -/
theorem sum_norm_symmElementary_le {m : ℕ} (p q : Fin m) :
    ∑ a : Fin m, ∑ b : Fin m, ‖(Matrix.symmElementary p q : Matrix (Fin m) (Fin m) ℂ) a b‖ ≤ 2 := by
  by_cases hpq : p = q
  · subst hpq
    rw [Matrix.symmElementary_self, sum_norm_single_eq, norm_one]
    norm_num
  · rw [Matrix.symmElementary_of_ne hpq]
    calc ∑ a : Fin m, ∑ b : Fin m,
          ‖(Matrix.single p q (1 : ℂ) + Matrix.single q p (1 : ℂ)) a b‖
        ≤ ∑ a : Fin m, ∑ b : Fin m,
            (‖(Matrix.single p q (1 : ℂ) : Matrix (Fin m) (Fin m) ℂ) a b‖ +
              ‖(Matrix.single q p (1 : ℂ) : Matrix (Fin m) (Fin m) ℂ) a b‖) :=
          Finset.sum_le_sum fun a _ ↦ Finset.sum_le_sum fun b _ ↦ norm_add_le _ _
      _ = (∑ a : Fin m, ∑ b : Fin m,
            ‖(Matrix.single p q (1 : ℂ) : Matrix (Fin m) (Fin m) ℂ) a b‖) +
          (∑ a : Fin m, ∑ b : Fin m,
            ‖(Matrix.single q p (1 : ℂ) : Matrix (Fin m) (Fin m) ℂ) a b‖) := by
          simp_rw [Finset.sum_add_distrib]
      _ = 1 + 1 := by rw [sum_norm_single_eq, sum_norm_single_eq, norm_one]
      _ = 2 := by norm_num

/-- Total `ℓ¹` entry norm of `Matrix.skewHermitianElementary p q` is at most `2`. -/
theorem sum_norm_skewHermitianElementary_le {m : ℕ} (p q : Fin m) :
    ∑ a : Fin m, ∑ b : Fin m,
      ‖(Matrix.skewHermitianElementary p q : Matrix (Fin m) (Fin m) ℂ) a b‖ ≤ 2 := by
  by_cases hpq : p = q
  · subst hpq
    rw [Matrix.skewHermitianElementary_self]
    simp
  · rw [Matrix.skewHermitianElementary_of_ne hpq]
    calc ∑ a : Fin m, ∑ b : Fin m,
          ‖(Complex.I • (Matrix.single p q (1 : ℂ) - Matrix.single q p (1 : ℂ))) a b‖
        = ∑ a : Fin m, ∑ b : Fin m,
          ‖(Matrix.single p q (1 : ℂ) - Matrix.single q p (1 : ℂ)) a b‖ := by
          refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
          rw [Matrix.smul_apply, smul_eq_mul, norm_mul, Complex.norm_I, one_mul]
      _ ≤ ∑ a : Fin m, ∑ b : Fin m,
            (‖(Matrix.single p q (1 : ℂ) : Matrix (Fin m) (Fin m) ℂ) a b‖ +
              ‖(Matrix.single q p (1 : ℂ) : Matrix (Fin m) (Fin m) ℂ) a b‖) :=
          Finset.sum_le_sum fun a _ ↦ Finset.sum_le_sum fun b _ ↦ norm_sub_le _ _
      _ = (∑ a : Fin m, ∑ b : Fin m,
            ‖(Matrix.single p q (1 : ℂ) : Matrix (Fin m) (Fin m) ℂ) a b‖) +
          (∑ a : Fin m, ∑ b : Fin m,
            ‖(Matrix.single q p (1 : ℂ) : Matrix (Fin m) (Fin m) ℂ) a b‖) := by
          simp_rw [Finset.sum_add_distrib]
      _ = 1 + 1 := by rw [sum_norm_single_eq, sum_norm_single_eq, norm_one]
      _ = 2 := by norm_num

/-- Column `ℓ¹`-norm bound `∑ a, ‖(s • V * R₀) a b‖ ≤ 1/2` whenever `‖s‖ ≤ (4 * K_R)⁻¹`. -/
theorem colSum_smul_mul_le_half {m : ℕ} {V R₀ : Matrix (Fin m) (Fin m) ℂ}
    {K_R : ℝ} (hKR : 0 < K_R) (hR₀ : ∀ a b : Fin m, ‖R₀ a b‖ ≤ K_R)
    (hV : ∑ a : Fin m, ∑ b : Fin m, ‖V a b‖ ≤ 2) {s : ℂ} (hs : ‖s‖ ≤ (4 * K_R)⁻¹) (b : Fin m) :
    ∑ a : Fin m, ‖(s • V * R₀) a b‖ ≤ 1 / 2 := by
  calc ∑ a : Fin m, ‖(s • V * R₀) a b‖
      = ∑ a : Fin m, ‖∑ k : Fin m, s * V a k * R₀ k b‖ := by
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        simp [Matrix.mul_apply, Matrix.smul_apply]
    _ ≤ ∑ a : Fin m, ∑ k : Fin m, ‖s‖ * ‖V a k‖ * ‖R₀ k b‖ :=
        Finset.sum_le_sum fun a _ ↦ (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ ↦ by
          rw [norm_mul, norm_mul])
    _ ≤ ∑ a : Fin m, ∑ k : Fin m, ‖s‖ * ‖V a k‖ * K_R :=
        Finset.sum_le_sum fun a _ ↦ Finset.sum_le_sum fun k _ ↦ by gcongr; exact hR₀ k b
    _ = ‖s‖ * K_R * ∑ a : Fin m, ∑ k : Fin m, ‖V a k‖ := by
        simp_rw [show ∀ a k : Fin m, ‖s‖ * ‖V a k‖ * K_R = (‖s‖ * K_R) * ‖V a k‖ by
          intro _ _; ring, ← Finset.mul_sum]
    _ ≤ (4 * K_R)⁻¹ * K_R * 2 := by
        have h1 : ‖s‖ * K_R ≤ (4 * K_R)⁻¹ * K_R := by gcongr
        exact mul_le_mul h1 hV
          (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
          (by positivity)
    _ = 1 / 2 := by field_simp [hKR.ne']; ring

/-- Any matrix `N` with column `ℓ¹`-norms `≤ 1/2` has `IsUnit (1 + N)`. -/
private lemma isUnit_one_add_of_colSum_le_half {m : ℕ} {N : Matrix (Fin m) (Fin m) ℂ}
    (hN : ∀ b : Fin m, ∑ a : Fin m, ‖N a b‖ ≤ 1 / 2) :
    IsUnit (1 + N) := by
  -- Show (1 + N)ᵀ is injective on Fin m → ℂ, hence (1 + N)ᵀ is a unit, hence 1 + N is a unit.
  have hinj : Function.Injective (Matrix.toLin' (1 + N)ᵀ) := by
    rw [injective_iff_map_eq_zero]
    intro v hv
    by_contra hne
    have hpos : 0 < ‖v‖ := norm_pos_iff.mpr hne
    have hcoord (b : Fin m) : ‖v b‖ ≤ (1 / 2 : ℝ) * ‖v‖ := by
      have h0 : ((1 + N)ᵀ *ᵥ v) b = 0 := congrFun hv b
      have heq : v b = - ∑ a : Fin m, N a b * v a := by
        simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.add_apply,
          Matrix.one_apply, add_mul, ite_mul, one_mul, zero_mul, Finset.sum_add_distrib,
          Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at h0
        exact eq_neg_of_add_eq_zero_left h0
      calc ‖v b‖ = ‖∑ a : Fin m, N a b * v a‖ := by rw [heq, norm_neg]
        _ ≤ ∑ a : Fin m, ‖N a b‖ * ‖v a‖ :=
            (norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ ↦ (norm_mul _ _).le)
        _ ≤ ∑ a : Fin m, ‖N a b‖ * ‖v‖ :=
            Finset.sum_le_sum fun a _ ↦
              mul_le_mul_of_nonneg_left (norm_le_pi_norm v a) (norm_nonneg _)
        _ = (∑ a : Fin m, ‖N a b‖) * ‖v‖ := (Finset.sum_mul _ _ _).symm
        _ ≤ (1 / 2 : ℝ) * ‖v‖ := by gcongr; exact hN b
    have hle : ‖v‖ ≤ (1 / 2 : ℝ) * ‖v‖ :=
      (pi_norm_le_iff_of_nonneg (by positivity)).mpr hcoord
    linarith
  have hunitT : IsUnit (1 + N)ᵀ := by
    rw [Matrix.isUnit_iff_isUnit_det]
    have hdet : (1 + N)ᵀ.det ≠ 0 := by
      intro h0
      obtain ⟨w, hw0, hmw⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h0
      exact hw0 (hinj ((show Matrix.toLin' (1 + N)ᵀ w = 0 from hmw).trans (map_zero _).symm))
    exact isUnit_iff_ne_zero.mpr hdet
  rw [Matrix.isUnit_iff_isUnit_det] at hunitT ⊢
  rwa [Matrix.det_transpose] at hunitT

/-- Invertibility of `1 + s • V * (H₀ - z • 1)⁻¹` for `‖s‖ ≤ (4 * K_R)⁻¹`. -/
theorem isUnit_one_add_smul_mul {m : ℕ} {H₀ V : Matrix (Fin m) (Fin m) ℂ} {z : ℂ}
    {K_R : ℝ} (hKR : 0 < K_R) (hR₀ : ∀ a b : Fin m, ‖(H₀ - z • 1)⁻¹ a b‖ ≤ K_R)
    (hV : ∑ a : Fin m, ∑ b : Fin m, ‖V a b‖ ≤ 2) {s : ℂ} (hs : ‖s‖ ≤ (4 * K_R)⁻¹) :
    IsUnit (1 + s • V * (H₀ - z • 1)⁻¹) :=
  isUnit_one_add_of_colSum_le_half fun b ↦ colSum_smul_mul_le_half hKR hR₀ hV hs b

/-- Invertibility of `H₀ + s • V - z • 1` for `‖s‖ ≤ (4 * K_R)⁻¹`. -/
theorem isUnit_add_smul_sub_smul_one {m : ℕ} {H₀ V : Matrix (Fin m) (Fin m) ℂ} {z : ℂ}
    (hU₀ : IsUnit (H₀ - z • 1)) {K_R : ℝ} (hKR : 0 < K_R)
    (hR₀ : ∀ a b : Fin m, ‖(H₀ - z • 1)⁻¹ a b‖ ≤ K_R)
    (hV : ∑ a : Fin m, ∑ b : Fin m, ‖V a b‖ ≤ 2) {s : ℂ} (hs : ‖s‖ ≤ (4 * K_R)⁻¹) :
    IsUnit (H₀ + s • V - z • 1) := by
  have hfac : H₀ + s • V - z • 1 = (1 + s • V * (H₀ - z • 1)⁻¹) * (H₀ - z • 1) := by
    rw [add_mul, one_mul, Matrix.mul_assoc,
      Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hU₀), Matrix.mul_one]
    abel
  rw [hfac]
  exact (isUnit_one_add_smul_mul hKR hR₀ hV hs).mul hU₀

/-- Column `ℓ¹`-norm bound `∑ a, ‖(1 + s • V * R₀)⁻¹ a b‖ ≤ 2`. -/
theorem colSum_inv_one_add_le_two {m : ℕ} {V R₀ : Matrix (Fin m) (Fin m) ℂ}
    {K_R : ℝ} (hKR : 0 < K_R) (hR₀ : ∀ a b : Fin m, ‖R₀ a b‖ ≤ K_R)
    (hV : ∑ a : Fin m, ∑ b : Fin m, ‖V a b‖ ≤ 2) {s : ℂ} (hs : ‖s‖ ≤ (4 * K_R)⁻¹) (b : Fin m) :
    ∑ a : Fin m, ‖(1 + s • V * R₀)⁻¹ a b‖ ≤ 2 := by
  set N := s • V * R₀
  have hN (c : Fin m) : ∑ a : Fin m, ‖N a c‖ ≤ 1 / 2 := colSum_smul_mul_le_half hKR hR₀ hV hs c
  have hU : IsUnit (1 + N) := isUnit_one_add_of_colSum_le_half hN
  set Y := (1 + N)⁻¹
  have hY_eq : Y = 1 - N * Y := by
    have hmul : (1 + N) * Y = 1 :=
      Matrix.mul_nonsing_inv (1 + N) ((Matrix.isUnit_iff_isUnit_det _).mp hU)
    rw [add_mul, one_mul] at hmul
    exact eq_sub_of_add_eq hmul
  have hcol_le : ∑ a : Fin m, ‖Y a b‖ ≤ 1 + (1 / 2 : ℝ) * ∑ k : Fin m, ‖Y k b‖ := by
    calc ∑ a : Fin m, ‖Y a b‖
        = ∑ a : Fin m, ‖(1 : Matrix (Fin m) (Fin m) ℂ) a b - (N * Y) a b‖ := by
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          conv_lhs => rw [hY_eq]
          rfl
      _ ≤ ∑ a : Fin m, (‖(1 : Matrix (Fin m) (Fin m) ℂ) a b‖ + ‖(N * Y) a b‖) :=
          Finset.sum_le_sum fun a _ ↦ norm_sub_le _ _
      _ = (∑ a : Fin m, ‖(1 : Matrix (Fin m) (Fin m) ℂ) a b‖) +
          (∑ a : Fin m, ‖(N * Y) a b‖) := Finset.sum_add_distrib
      _ ≤ 1 + ∑ a : Fin m, ∑ k : Fin m, ‖N a k‖ * ‖Y k b‖ := by
          have h1 : ∑ a : Fin m, ‖(1 : Matrix (Fin m) (Fin m) ℂ) a b‖ = 1 := by
            simp [Matrix.one_apply, apply_ite norm]
          rw [h1]
          refine add_le_add le_rfl (Finset.sum_le_sum fun a _ ↦ ?_)
          rw [Matrix.mul_apply]
          exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ ↦ (norm_mul _ _).le)
      _ = 1 + ∑ k : Fin m, (∑ a : Fin m, ‖N a k‖) * ‖Y k b‖ := by
          congr 1
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun k _ ↦ (Finset.sum_mul _ _ _).symm
      _ ≤ 1 + ∑ k : Fin m, (1 / 2 : ℝ) * ‖Y k b‖ := by
          gcongr with k
          exact hN k
      _ = 1 + (1 / 2 : ℝ) * ∑ k : Fin m, ‖Y k b‖ := by rw [← Finset.mul_sum]
  linarith

/-- Factorization `(H₀ + s • V - z • 1)⁻¹ = (H₀ - z • 1)⁻¹ * (1 + s • V * (H₀ - z • 1)⁻¹)⁻¹`. -/
theorem perturbed_resolvent_eq_mul_inv {m : ℕ} {H₀ V : Matrix (Fin m) (Fin m) ℂ} {z : ℂ}
    (hU₀ : IsUnit (H₀ - z • 1)) {K_R : ℝ} (hKR : 0 < K_R)
    (hR₀ : ∀ a b : Fin m, ‖(H₀ - z • 1)⁻¹ a b‖ ≤ K_R)
    (hV : ∑ a : Fin m, ∑ b : Fin m, ‖V a b‖ ≤ 2) {s : ℂ} (hs : ‖s‖ ≤ (4 * K_R)⁻¹) :
    (H₀ + s • V - z • 1)⁻¹ = (H₀ - z • 1)⁻¹ * (1 + s • V * (H₀ - z • 1)⁻¹)⁻¹ := by
  have hU1 : IsUnit (1 + s • V * (H₀ - z • 1)⁻¹) := isUnit_one_add_smul_mul hKR hR₀ hV hs
  have hfac : H₀ + s • V - z • 1 = (1 + s • V * (H₀ - z • 1)⁻¹) * (H₀ - z • 1) := by
    rw [add_mul, one_mul, Matrix.mul_assoc,
      Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hU₀), Matrix.mul_one]
    abel
  refine Matrix.inv_eq_right_inv ?_
  rw [hfac, Matrix.mul_assoc, ← Matrix.mul_assoc (H₀ - z • 1),
    Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hU₀), Matrix.one_mul,
    Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hU1)]

/-- Uniform entrywise bound `‖(H₀ + s • V - z • 1)⁻¹ a b‖ ≤ 2 * K_R` for `‖s‖ ≤ (4 * K_R)⁻¹`. -/
theorem norm_perturbed_resolvent_apply_le {m : ℕ} {H₀ V : Matrix (Fin m) (Fin m) ℂ} {z : ℂ}
    (hU₀ : IsUnit (H₀ - z • 1)) {K_R : ℝ} (hKR : 0 < K_R)
    (hR₀ : ∀ a b : Fin m, ‖(H₀ - z • 1)⁻¹ a b‖ ≤ K_R)
    (hV : ∑ a : Fin m, ∑ b : Fin m, ‖V a b‖ ≤ 2) {s : ℂ} (hs : ‖s‖ ≤ (4 * K_R)⁻¹) (a b : Fin m) :
    ‖(H₀ + s • V - z • 1)⁻¹ a b‖ ≤ 2 * K_R := by
  rw [perturbed_resolvent_eq_mul_inv hU₀ hKR hR₀ hV hs, Matrix.mul_apply]
  calc ‖∑ k : Fin m, (H₀ - z • 1)⁻¹ a k * (1 + s • V * (H₀ - z • 1)⁻¹)⁻¹ k b‖
      ≤ ∑ k : Fin m, ‖(H₀ - z • 1)⁻¹ a k‖ * ‖(1 + s • V * (H₀ - z • 1)⁻¹)⁻¹ k b‖ :=
        (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ ↦ (norm_mul _ _).le)
    _ ≤ ∑ k : Fin m, K_R * ‖(1 + s • V * (H₀ - z • 1)⁻¹)⁻¹ k b‖ :=
        Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_right (hR₀ a k) (norm_nonneg _)
    _ = K_R * ∑ k : Fin m, ‖(1 + s • V * (H₀ - z • 1)⁻¹)⁻¹ k b‖ := (Finset.mul_sum _ _ _).symm
    _ ≤ K_R * 2 := by gcongr; exact colSum_inv_one_add_le_two hKR hR₀ hV hs b
    _ = 2 * K_R := mul_comm _ _

/-- Key trace perturbation bound:
`‖tr((H₀ + s • V - z • 1)⁻¹) - tr((H₀ - z • 1)⁻¹)‖ ≤ 4 * ‖s‖ * K_{R²}`. -/
theorem norm_trace_perturbed_resolvent_sub_le {m : ℕ} {H₀ V : Matrix (Fin m) (Fin m) ℂ} {z : ℂ}
    (hU₀ : IsUnit (H₀ - z • 1)) {K_R K_R2 : ℝ} (hKR : 0 < K_R) (hKR2 : 0 ≤ K_R2)
    (hR₀ : ∀ a b : Fin m, ‖(H₀ - z • 1)⁻¹ a b‖ ≤ K_R)
    (hR₀2 : ∀ a b : Fin m, ‖((H₀ - z • 1)⁻¹ * (H₀ - z • 1)⁻¹) a b‖ ≤ K_R2)
    (hV : ∑ a : Fin m, ∑ b : Fin m, ‖V a b‖ ≤ 2) {s : ℂ} (hs : ‖s‖ ≤ (4 * K_R)⁻¹) :
    ‖(H₀ + s • V - z • 1)⁻¹.trace - (H₀ - z • 1)⁻¹.trace‖ ≤ 4 * ‖s‖ * K_R2 := by
  set R₀ := (H₀ - z • 1)⁻¹
  set Y := (1 + s • V * R₀)⁻¹
  have hU1 : IsUnit (1 + s • V * R₀) := isUnit_one_add_smul_mul hKR hR₀ hV hs
  have hU_s : IsUnit (H₀ + s • V - z • 1) := isUnit_add_smul_sub_smul_one hU₀ hKR hR₀ hV hs
  have hdiff : (H₀ + s • V - z • 1)⁻¹ - R₀ = -(s • (R₀ * Y * V * R₀)) := by
    have hres := Matrix.inv_sub_smul_one_sub_inv_sub_smul_one
      (A := H₀ + s • V) (B := H₀) (z := z) (w := z) (iff_of_true hU_s hU₀)
    have hsub : H₀ - (H₀ + s • V) + (z - z) • 1 = -(s • V) := by simp
    rw [hsub] at hres
    rw [hres, perturbed_resolvent_eq_mul_inv hU₀ hKR hR₀ hV hs]
    simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]
    simp only [R₀, Y, smul_mul_assoc]
  have htr_eq : (H₀ + s • V - z • 1)⁻¹.trace - R₀.trace =
      -s * (Y * V * (R₀ * R₀)).trace := by
    rw [← Matrix.trace_sub, hdiff, Matrix.trace_neg, Matrix.trace_smul, smul_eq_mul, neg_mul]
    congr 2
    calc (R₀ * Y * V * R₀).trace
        = (R₀ * (Y * V * R₀)).trace := by simp [Matrix.mul_assoc]
      _ = ((Y * V * R₀) * R₀).trace := Matrix.trace_mul_comm _ _
      _ = (Y * V * (R₀ * R₀)).trace := by simp [Matrix.mul_assoc]
  rw [htr_eq, norm_mul, norm_neg]
  have htr_bnd : ‖(Y * V * (R₀ * R₀)).trace‖ ≤ 4 * K_R2 := by
    change ‖∑ a : Fin m, (Y * V * (R₀ * R₀)) a a‖ ≤ 4 * K_R2
    calc ‖∑ a : Fin m, (Y * V * (R₀ * R₀)) a a‖
        = ‖∑ a : Fin m, ∑ c : Fin m, ∑ b : Fin m, Y a b * V b c * (R₀ * R₀) c a‖ := by
          congr 1; refine Finset.sum_congr rfl fun a _ ↦ ?_
          simp only [Matrix.mul_apply, Finset.sum_mul]
      _ ≤ ∑ a : Fin m, ∑ c : Fin m, ∑ b : Fin m, ‖Y a b‖ * ‖V b c‖ * ‖(R₀ * R₀) c a‖ :=
          (norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ ↦
            (norm_sum_le _ _).trans (Finset.sum_le_sum fun c _ ↦
              (norm_sum_le _ _).trans (Finset.sum_le_sum fun b _ ↦ by
                rw [norm_mul, norm_mul])))
      _ ≤ ∑ a : Fin m, ∑ c : Fin m, ∑ b : Fin m, ‖Y a b‖ * ‖V b c‖ * K_R2 :=
          Finset.sum_le_sum fun a _ ↦ Finset.sum_le_sum fun c _ ↦
            Finset.sum_le_sum fun b _ ↦ by gcongr; exact hR₀2 c a
      _ = K_R2 * ∑ b : Fin m, (∑ a : Fin m, ‖Y a b‖) * ∑ c : Fin m, ‖V b c‖ := by
          have h1 : ∑ a : Fin m, ∑ c : Fin m, ∑ b : Fin m, ‖Y a b‖ * ‖V b c‖ * K_R2 =
              K_R2 * ∑ a : Fin m, ∑ c : Fin m, ∑ b : Fin m, ‖Y a b‖ * ‖V b c‖ := by
            simp_rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ ↦
              Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring
          rw [h1]; congr 1
          calc ∑ a : Fin m, ∑ c : Fin m, ∑ b : Fin m, ‖Y a b‖ * ‖V b c‖
              = ∑ a : Fin m, ∑ b : Fin m, ∑ c : Fin m, ‖Y a b‖ * ‖V b c‖ :=
                Finset.sum_congr rfl fun a _ ↦ Finset.sum_comm
            _ = ∑ b : Fin m, ∑ a : Fin m, ∑ c : Fin m, ‖Y a b‖ * ‖V b c‖ := Finset.sum_comm
            _ = ∑ b : Fin m, (∑ a : Fin m, ‖Y a b‖) * ∑ c : Fin m, ‖V b c‖ := by
                refine Finset.sum_congr rfl fun b _ ↦ ?_
                simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
      _ ≤ K_R2 * ∑ b : Fin m, 2 * ∑ c : Fin m, ‖V b c‖ := by
          gcongr with b
          exact colSum_inv_one_add_le_two hKR hR₀ hV hs b
      _ = 2 * K_R2 * ∑ b : Fin m, ∑ c : Fin m, ‖V b c‖ := by
          rw [← Finset.mul_sum]; ring
      _ ≤ 2 * K_R2 * 2 := by gcongr
      _ = 4 * K_R2 := by ring
  calc ‖s‖ * ‖(Y * V * (R₀ * R₀)).trace‖
      ≤ ‖s‖ * (4 * K_R2) := mul_le_mul_of_nonneg_left htr_bnd (norm_nonneg s)
    _ = 4 * ‖s‖ * K_R2 := by ring

/-- Continuity of the matrix inverse map `(s, z) ↦ (H₀ + s • V - z • 1)⁻¹` on any set where
`H₀ + s • V - z • 1` is invertible. -/
theorem continuousOn_perturbed_resolvent {m : ℕ} {H₀ V : Matrix (Fin m) (Fin m) ℂ}
    {S : Set (ℂ × ℂ)} (hU : ∀ p ∈ S, IsUnit (H₀ + p.1 • V - p.2 • 1)) :
    ContinuousOn (fun p : ℂ × ℂ ↦ (H₀ + p.1 • V - p.2 • 1)⁻¹) S := by
  let M : ℂ × ℂ → Matrix (Fin m) (Fin m) ℂ := fun p ↦ H₀ + p.1 • V - p.2 • 1
  have hM_cont : Continuous M :=
    (continuous_const.add (continuous_fst.smul continuous_const)).sub
      (continuous_snd.smul continuous_const)
  have hdet_ne : ∀ p ∈ S, (M p).det ≠ 0 := fun p hp ↦
    isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det _).mp (hU p hp))
  have hEq : (fun p : ℂ × ℂ ↦ (H₀ + p.1 • V - p.2 • 1)⁻¹) =
      fun p ↦ (Ring.inverse (M p).det : ℂ) • (M p).adjugate := by
    ext p i j; rw [Matrix.inv_def]
  rw [hEq]
  have hinv_cont : ContinuousOn (fun p : ℂ × ℂ ↦ (Ring.inverse (M p).det : ℂ)) S := by
    have hinv_eq : Set.EqOn (fun p ↦ Ring.inverse (M p).det) (fun p ↦ ((M p).det)⁻¹) S :=
      fun p _ ↦ congrFun Ring.inverse_eq_inv' _
    exact (hM_cont.matrix_det.continuousOn.inv₀ hdet_ne).congr hinv_eq
  exact hinv_cont.smul hM_cont.matrix_adjugate.continuousOn

/-- Continuity of `(s, z) ↦ (H₀ + s • V - z • 1)⁻¹.trace` on `S`. -/
theorem continuousOn_perturbed_resolvent_trace {m : ℕ} {H₀ V : Matrix (Fin m) (Fin m) ℂ}
    {S : Set (ℂ × ℂ)} (hU : ∀ p ∈ S, IsUnit (H₀ + p.1 • V - p.2 • 1)) :
    ContinuousOn (fun p : ℂ × ℂ ↦ (H₀ + p.1 • V - p.2 • 1)⁻¹.trace) S := by
  have hcont := continuousOn_perturbed_resolvent hU
  have htr : Continuous (fun A : Matrix (Fin m) (Fin m) ℂ ↦ A.trace) :=
    continuous_finsetSum Finset.univ fun a _ ↦ (continuous_apply a).comp (continuous_apply a)
  exact htr.comp_continuousOn hcont

/-- Complex derivative of `s ↦ (H₀ + s • V - z • 1)⁻¹.trace` on `ball 0 ((4 * K_R)⁻¹)`. -/
theorem hasDerivAt_trace_perturbed_resolvent {m : ℕ} {H₀ V : Matrix (Fin m) (Fin m) ℂ} {z : ℂ}
    (hU₀ : IsUnit (H₀ - z • 1)) {K_R : ℝ} (hKR : 0 < K_R)
    (hR₀ : ∀ a b : Fin m, ‖(H₀ - z • 1)⁻¹ a b‖ ≤ K_R)
    (hV : ∑ a : Fin m, ∑ b : Fin m, ‖V a b‖ ≤ 2)
    {s₀ : ℂ} (hs₀ : ‖s₀‖ < (4 * K_R)⁻¹) :
    HasDerivAt (fun s : ℂ ↦ (H₀ + s • V - z • 1)⁻¹.trace)
      (-((H₀ + s₀ • V - z • 1)⁻¹ * V * (H₀ + s₀ • V - z • 1)⁻¹).trace) s₀ := by
  set T₀ : ℝ := (4 * K_R)⁻¹
  have hU_ball : ∀ s ∈ ball (0 : ℂ) T₀, IsUnit (H₀ + s • V - z • 1) := fun s hs ↦
    isUnit_add_smul_sub_smul_one hU₀ hKR hR₀ hV (mem_ball_zero_iff.mp hs).le
  have hU_s₀ : IsUnit (H₀ + s₀ • V - z • 1) := hU_ball s₀ (mem_ball_zero_iff.mpr hs₀)
  have hR_cont : ContinuousAt (fun s : ℂ ↦ (H₀ + s • V - z • 1)⁻¹) s₀ := by
    let M : ℂ → Matrix (Fin m) (Fin m) ℂ := fun s ↦ H₀ + s • V - z • 1
    have hM_cont : Continuous M :=
      (continuous_const.add (continuous_id.smul continuous_const)).sub continuous_const
    have hdet_ne : (M s₀).det ≠ 0 :=
      isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det _).mp hU_s₀)
    have hEq : (fun s : ℂ ↦ (H₀ + s • V - z • 1)⁻¹) =
        fun s ↦ ((M s).det)⁻¹ • (M s).adjugate := by
      ext s i j; rw [Matrix.inv_def, Ring.inverse_eq_inv']
    rw [hEq]
    exact (hM_cont.matrix_det.continuousAt.inv₀ hdet_ne).smul hM_cont.matrix_adjugate.continuousAt
  rw [hasDerivAt_iff_tendsto_slope]
  have hev : (fun s : ℂ ↦ slope (fun w ↦ (H₀ + w • V - z • 1)⁻¹.trace) s₀ s) =ᶠ[𝓝[≠] s₀]
      fun s : ℂ ↦ -((H₀ + s • V - z • 1)⁻¹ * V * (H₀ + s₀ • V - z • 1)⁻¹).trace := by
    have hmem : ball (0 : ℂ) T₀ ∈ 𝓝[≠] s₀ :=
      nhdsWithin_le_nhds (isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr hs₀))
    filter_upwards [hmem, self_mem_nhdsWithin] with s hs hne
    have hsub_ne : s - s₀ ≠ 0 := sub_ne_zero.mpr hne
    have hres := Matrix.inv_sub_smul_one_sub_inv_sub_smul_one
      (A := H₀ + s • V) (B := H₀ + s₀ • V) (z := z) (w := z)
      (iff_of_true (hU_ball s hs) hU_s₀)
    have hBA : H₀ + s₀ • V - (H₀ + s • V) + (z - z) • 1 = -(s - s₀) • V := by
      rw [sub_self, zero_smul, add_zero, neg_sub, sub_smul]
      abel
    rw [hBA, Matrix.mul_smul, Matrix.smul_mul] at hres
    rw [slope_def_field, ← Matrix.trace_sub, hres, Matrix.trace_smul, smul_eq_mul, neg_mul,
      neg_div, mul_div_cancel_left₀ _ hsub_ne]
  refine Filter.Tendsto.congr' hev.symm ?_
  have htr_cont : ContinuousAt
      (fun s : ℂ ↦ -((H₀ + s • V - z • 1)⁻¹ * V * (H₀ + s₀ • V - z • 1)⁻¹).trace) s₀ := by
    have hmul : ContinuousAt
        (fun s : ℂ ↦ (H₀ + s • V - z • 1)⁻¹ * V * (H₀ + s₀ • V - z • 1)⁻¹) s₀ :=
      (hR_cont.mul continuousAt_const).mul continuousAt_const
    have htr : Continuous (fun A : Matrix (Fin m) (Fin m) ℂ ↦ A.trace) :=
      continuous_finsetSum Finset.univ fun a _ ↦ (continuous_apply a).comp (continuous_apply a)
    exact (htr.continuousAt.comp hmul).neg
  exact htr_cont.tendsto.mono_left nhdsWithin_le_nhds

/-- Uniform bound on the `s`-derivative of `s ↦ (H₀ + s • V - z • 1)⁻¹.trace` on
`ball 0 ((4 K_R)⁻¹)`. -/
theorem norm_deriv_trace_perturbed_resolvent_le {m : ℕ} {H₀ V : Matrix (Fin m) (Fin m) ℂ} {z : ℂ}
    (hU₀ : IsUnit (H₀ - z • 1)) {K_R : ℝ} (hKR : 0 < K_R)
    (hR₀ : ∀ a b : Fin m, ‖(H₀ - z • 1)⁻¹ a b‖ ≤ K_R)
    (hV : ∑ a : Fin m, ∑ b : Fin m, ‖V a b‖ ≤ 2) {s : ℂ} (hs : ‖s‖ ≤ (4 * K_R)⁻¹) :
    ‖-((H₀ + s • V - z • 1)⁻¹ * V * (H₀ + s • V - z • 1)⁻¹).trace‖ ≤
      8 * (m : ℝ) * K_R ^ 2 := by
  set R := (H₀ + s • V - z • 1)⁻¹
  have hR_bnd (a b : Fin m) : ‖R a b‖ ≤ 2 * K_R :=
    norm_perturbed_resolvent_apply_le hU₀ hKR hR₀ hV hs a b
  rw [norm_neg]
  change ‖∑ a : Fin m, (R * V * R) a a‖ ≤ 8 * (m : ℝ) * K_R ^ 2
  calc ‖∑ a : Fin m, (R * V * R) a a‖
      = ‖∑ a : Fin m, ∑ q : Fin m, ∑ p : Fin m, R a p * V p q * R q a‖ := by
        congr 1; refine Finset.sum_congr rfl fun a _ ↦ ?_
        simp only [Matrix.mul_apply, Finset.sum_mul]
    _ ≤ ∑ a : Fin m, ∑ q : Fin m, ∑ p : Fin m, ‖R a p‖ * ‖V p q‖ * ‖R q a‖ :=
        (norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ ↦
          (norm_sum_le _ _).trans (Finset.sum_le_sum fun q _ ↦
            (norm_sum_le _ _).trans (Finset.sum_le_sum fun p _ ↦ by rw [norm_mul, norm_mul])))
    _ ≤ ∑ a : Fin m, ∑ q : Fin m, ∑ p : Fin m, (2 * K_R) * ‖V p q‖ * (2 * K_R) :=
        Finset.sum_le_sum fun a _ ↦ Finset.sum_le_sum fun q _ ↦ Finset.sum_le_sum fun p _ ↦ by
          have h1 : ‖R a p‖ * ‖V p q‖ ≤ (2 * K_R) * ‖V p q‖ :=
            mul_le_mul_of_nonneg_right (hR_bnd a p) (norm_nonneg _)
          exact mul_le_mul h1 (hR_bnd q a) (norm_nonneg _) (by positivity)
    _ = (4 * K_R ^ 2) * ∑ _a : Fin m, ∑ p : Fin m, ∑ q : Fin m, ‖V p q‖ := by
        simp_rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ by ring
    _ ≤ (4 * K_R ^ 2) * ∑ _a : Fin m, (2 : ℝ) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun _ _ ↦ hV) (by positivity)
    _ = 8 * (m : ℝ) * K_R ^ 2 := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

end L1Perturbation

/-! ### Parametric circle integrals and elementary residue formulas -/

section ParametricCircleIntegral

/-- A parametric circle integral `s ↦ (2πi)⁻¹ • ∮ z in C(c, r), f s z` belongs to
`DiffContOnCl ℂ · (ball 0 T₀)` whenever `f` is jointly continuous on
`closedBall 0 T₀ ×ˢ sphere c r` and complex differentiable in `s ∈ ball 0 T₀` with uniformly
bounded derivative `f'`. -/
theorem diffContOnCl_two_pi_i_inv_circleIntegral_param {c : ℂ} {r T₀ C_der : ℝ}
    (hr : 0 < r) (hT₀ : 0 < T₀) {f f' : ℂ → ℂ → ℂ}
    (hf_cont : ContinuousOn (fun p : ℂ × ℂ ↦ f p.1 p.2) (closedBall (0 : ℂ) T₀ ×ˢ sphere c r))
    (hf_deriv : ∀ s ∈ ball (0 : ℂ) T₀, ∀ z ∈ sphere c r, HasDerivAt (fun w ↦ f w z) (f' s z) s)
    (hf'_cont : ∀ s ∈ ball (0 : ℂ) T₀, ContinuousOn (fun z ↦ f' s z) (sphere c r))
    (hf'_bnd : ∀ s ∈ ball (0 : ℂ) T₀, ∀ z ∈ sphere c r, ‖f' s z‖ ≤ C_der) :
    DiffContOnCl ℂ (fun s ↦ (2 * Real.pi * Complex.I : ℂ)⁻¹ • ∮ z in C(c, r), f s z)
      (ball (0 : ℂ) T₀) := by
  have hdiff : DifferentiableOn ℂ
      (fun s ↦ (2 * Real.pi * Complex.I : ℂ)⁻¹ • ∮ z in C(c, r), f s z) (ball (0 : ℂ) T₀) := by
    intro s₀ hs₀
    refine DifferentiableAt.differentiableWithinAt ?_
    let F : ℂ → ℝ → ℂ := fun s θ ↦ deriv (circleMap c r) θ • f s (circleMap c r θ)
    let F' : ℂ → ℝ → ℂ := fun s θ ↦ deriv (circleMap c r) θ • f' s (circleMap c r θ)
    have hmap_mem (θ : ℝ) : circleMap c r θ ∈ sphere c r := circleMap_mem_sphere c hr.le θ
    have hF_cont (s : ℂ) (hs : s ∈ ball (0 : ℂ) T₀) : Continuous (F s) := by
      have h1 : Continuous (fun θ : ℝ ↦ f s (circleMap c r θ)) := by
        rw [← continuousOn_univ]
        exact hf_cont.comp (continuous_const.prodMk (continuous_circleMap c r)).continuousOn
          fun θ _ ↦ ⟨ball_subset_closedBall hs, hmap_mem θ⟩
      have hd : Continuous (fun θ : ℝ ↦ deriv (circleMap c r) θ) := by
        simp_rw [deriv_circleMap]
        exact (continuous_circleMap 0 r).mul continuous_const
      exact hd.smul h1
    have hF'_cont : Continuous (F' s₀) := by
      have h1 : Continuous (fun θ : ℝ ↦ f' s₀ (circleMap c r θ)) := by
        rw [← continuousOn_univ]
        exact (hf'_cont s₀ hs₀).comp (continuous_circleMap c r).continuousOn fun θ _ ↦ hmap_mem θ
      have hd : Continuous (fun θ : ℝ ↦ deriv (circleMap c r) θ) := by
        simp_rw [deriv_circleMap]
        exact (continuous_circleMap 0 r).mul continuous_const
      exact hd.smul h1
    have hball_mem : ball (0 : ℂ) T₀ ∈ 𝓝 s₀ := isOpen_ball.mem_nhds hs₀
    have hder := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F := F) (F' := F') (x₀ := s₀) (s := ball (0 : ℂ) T₀)
      (a := 0) (b := 2 * Real.pi) (μ := volume)
      (bound := fun _ ↦ r * C_der)
      hball_mem
      (Filter.eventually_of_mem hball_mem fun s hs ↦ (hF_cont s hs).aestronglyMeasurable)
      ((hF_cont s₀ hs₀).intervalIntegrable 0 (2 * Real.pi))
      hF'_cont.aestronglyMeasurable
      (Filter.Eventually.of_forall fun θ _ s hs ↦ by
        simp only [F', deriv_circleMap, norm_smul, norm_mul, norm_circleMap_zero, abs_of_pos hr,
          norm_I, mul_one]
        exact mul_le_mul_of_nonneg_left (hf'_bnd s hs _ (hmap_mem θ)) hr.le)
      intervalIntegrable_const
      (Filter.Eventually.of_forall fun θ _ s hs ↦
        (hf_deriv s hs (circleMap c r θ) (hmap_mem θ)).const_smul (deriv (circleMap c r) θ))
    exact hder.2.differentiableAt.const_smul (2 * Real.pi * Complex.I : ℂ)⁻¹
  have hcont : ContinuousOn
      (fun s ↦ (2 * Real.pi * Complex.I : ℂ)⁻¹ • ∮ z in C(c, r), f s z)
      (closure (ball (0 : ℂ) T₀)) := by
    rw [closure_ball (0 : ℂ) hT₀.ne']
    have hcomp : IsCompact (closedBall (0 : ℂ) T₀ ×ˢ sphere c r) :=
      (isCompact_closedBall (0 : ℂ) T₀).prod (isCompact_sphere c r)
    have hunif := hcomp.uniformContinuousOn_of_continuous hf_cont
    rw [Metric.uniformContinuousOn_iff] at hunif
    rw [Metric.continuousOn_iff]
    intro s₀ hs₀ ε hε
    obtain ⟨δ, hδ_pos, hδ⟩ := hunif (ε / (2 * r)) (div_pos hε (by positivity))
    refine ⟨δ, hδ_pos, fun s hs hdist ↦ ?_⟩
    rw [dist_eq_norm, ← smul_sub]
    have hci (w : ℂ) (hw : w ∈ closedBall (0 : ℂ) T₀) : CircleIntegrable (f w) c r := by
      refine ContinuousOn.circleIntegrable hr.le ?_
      exact hf_cont.comp (continuous_const.prodMk continuous_id).continuousOn
        fun z hz ↦ ⟨hw, hz⟩
    rw [← circleIntegral.integral_sub (hci s hs) (hci s₀ hs₀)]
    have hpt (z : ℂ) (hz : z ∈ sphere c r) : ‖f s z - f s₀ z‖ ≤ ε / (2 * r) := by
      have hp1 : (s, z) ∈ closedBall (0 : ℂ) T₀ ×ˢ sphere c r := ⟨hs, hz⟩
      have hp2 : (s₀, z) ∈ closedBall (0 : ℂ) T₀ ×ˢ sphere c r := ⟨hs₀, hz⟩
      have hpd : dist (s, z) (s₀, z) < δ := by
        simpa [Prod.dist_eq, dist_self, max_eq_left dist_nonneg] using hdist
      simpa [dist_eq_norm] using (hδ (s, z) hp1 (s₀, z) hp2 hpd).le
    have hle := circleIntegral.norm_two_pi_i_inv_smul_integral_le_of_norm_le_const hr.le hpt
    have hhalf : r * (ε / (2 * r)) = ε / 2 := by field_simp [hr.ne']
    linarith
  exact ⟨hdiff, hcont⟩

/-- Elementary residue: `(2πi)⁻¹ • ∮ z in C(c, r), (w - z)⁻¹ = -1` for `w ∈ ball c r`. -/
theorem two_pi_i_inv_circleIntegral_inv_sub_of_mem_ball {c w : ℂ} {r : ℝ}
    (hw : w ∈ ball c r) :
    (2 * Real.pi * Complex.I : ℂ)⁻¹ • ∮ z in C(c, r), (w - z)⁻¹ = -1 := by
  have heq : (fun z : ℂ ↦ (w - z)⁻¹) = fun z : ℂ ↦ (-1 : ℂ) • (z - w)⁻¹ := by
    ext z; rw [smul_eq_mul, ← neg_sub z w, inv_neg]; ring
  rw [heq, circleIntegral.integral_smul, circleIntegral.integral_sub_inv_of_mem_ball hw]
  simp only [smul_eq_mul]
  rw [mul_comm (-1 : ℂ), ← mul_assoc,
    inv_mul_cancel₀ (by simp [Real.pi_ne_zero, Complex.I_ne_zero]), one_mul]

/-- Elementary residue: `(2πi)⁻¹ • ∮ z in C(c, r), (w - z)⁻¹ = 0` for `w ∉ closedBall c r`. -/
theorem two_pi_i_inv_circleIntegral_inv_sub_of_notMem_closedBall {c w : ℂ} {r : ℝ} (hr : 0 < r)
    (hw : w ∉ closedBall c r) :
    (2 * Real.pi * Complex.I : ℂ)⁻¹ • ∮ z in C(c, r), (w - z)⁻¹ = 0 := by
  have hdiff : DiffContOnCl ℂ (fun z : ℂ ↦ (w - z)⁻¹) (ball c r) := by
    have hd : DifferentiableOn ℂ (fun z : ℂ ↦ (w - z)⁻¹) (closedBall c r) := fun z hz ↦
      (differentiableAt_const w |>.sub differentiableAt_id |>.inv
        (sub_ne_zero.mpr fun heq : w = z ↦ hw (heq ▸ hz))).differentiableWithinAt
    exact (hd.mono closure_ball_subset_closedBall).diffContOnCl
  rw [hdiff.circleIntegral_eq_zero hr.le, smul_zero]

/-- Elementary residue: `(2πi)⁻¹ • ∮ z in C(c, r), (z - c) * (w - z)⁻¹ = -(w - c)` for
`w ∈ ball c r`. -/
theorem two_pi_i_inv_circleIntegral_sub_mul_inv_sub_of_mem_ball {c w : ℂ} {r : ℝ}
    (hw : w ∈ ball c r) :
    (2 * Real.pi * Complex.I : ℂ)⁻¹ • ∮ z in C(c, r), (z - c) * (w - z)⁻¹ = -(w - c) := by
  have h1 : (fun z : ℂ ↦ (z - c) * (w - z)⁻¹) = fun z : ℂ ↦ (z - w)⁻¹ • (-(z - c)) := by
    ext z; rw [smul_eq_mul, ← neg_sub z w, inv_neg]; ring
  rw [h1]
  have hd : DiffContOnCl ℂ (fun z : ℂ ↦ -(z - c)) (ball c r) :=
    (differentiable_id.sub (differentiable_const c)).neg.diffContOnCl
  exact hd.two_pi_i_inv_smul_circleIntegral_sub_inv_smul hw

/-- Elementary residue: `(2πi)⁻¹ • ∮ z in C(c, r), (z - c) * (w - z)⁻¹ = 0` for
`w ∉ closedBall c r`. -/
theorem two_pi_i_inv_circleIntegral_sub_mul_inv_sub_of_notMem_closedBall {c w : ℂ} {r : ℝ}
    (hr : 0 < r) (hw : w ∉ closedBall c r) :
    (2 * Real.pi * Complex.I : ℂ)⁻¹ • ∮ z in C(c, r), (z - c) * (w - z)⁻¹ = 0 := by
  have hd : DifferentiableOn ℂ (fun z : ℂ ↦ (z - c) * (w - z)⁻¹) (closedBall c r) := fun z hz ↦
    ((differentiableAt_id.sub (differentiableAt_const c)).mul
      ((differentiableAt_const w |>.sub differentiableAt_id).inv
        (sub_ne_zero.mpr fun heq : w = z ↦ hw (heq ▸ hz)))).differentiableWithinAt
  rw [(hd.mono closure_ball_subset_closedBall).diffContOnCl.circleIntegral_eq_zero hr.le,
    smul_zero]

/-- Elementary residue: `(2πi)⁻¹ • ∮ z in C(c, r), (z - u)⁻² * (w - z)⁻¹ = 0` when both `u` and
`w` lie inside `ball c r`. -/
theorem two_pi_i_inv_circleIntegral_sub_sq_inv_mul_inv_sub_of_mem_ball {c u w : ℂ} {r : ℝ}
    (hr : 0 < r) (hu : u ∈ ball c r) (hw : w ∈ ball c r) :
    (2 * Real.pi * Complex.I : ℂ)⁻¹ • ∮ z in C(c, r), (z - u) ^ (-2 : ℤ) * (w - z)⁻¹ = 0 := by
  by_cases huw : u = w
  · subst huw
    have hcongr : Set.EqOn (fun z : ℂ ↦ (z - u) ^ (-2 : ℤ) * (u - z)⁻¹)
        (fun z : ℂ ↦ (-1 : ℂ) • (z - u) ^ (-3 : ℤ)) (sphere c r) := by
      intro z hz
      dsimp only
      have hne : z - u ≠ 0 := by
        intro h0
        have hzu : z = u := sub_eq_zero.mp h0
        have h1 : ‖z - c‖ = r := mem_sphere_iff_norm.mp hz
        have h2 : ‖u - c‖ < r := mem_ball_iff_norm.mp hu
        rw [hzu] at h1; linarith
      rw [smul_eq_mul, ← neg_sub z u, inv_neg, mul_neg, neg_one_mul]
      congr 1
      rw [show (-3 : ℤ) = -2 + -1 by norm_num, zpow_add₀ hne, zpow_neg_one]
    rw [circleIntegral.integral_congr hr.le hcongr, circleIntegral.integral_smul,
      circleIntegral.integral_sub_zpow_of_ne (by norm_num : (-3 : ℤ) ≠ -1) c u r,
      smul_zero, smul_zero]
  · set a : ℂ := u - w
    have ha : a ≠ 0 := sub_ne_zero.mpr huw
    have hcongr : Set.EqOn (fun z : ℂ ↦ (z - u) ^ (-2 : ℤ) * (w - z)⁻¹)
        (fun z : ℂ ↦ (-1 : ℂ) • (a⁻¹ * (z - u) ^ (-2 : ℤ) - (a ^ 2)⁻¹ * (z - u)⁻¹ +
          (a ^ 2)⁻¹ * (z - w)⁻¹)) (sphere c r) := by
      intro z hz
      dsimp only
      have hzu : z - u ≠ 0 := by
        intro h0; have h1 := mem_sphere_iff_norm.mp hz; have h2 := mem_ball_iff_norm.mp hu
        rw [sub_eq_zero.mp h0] at h1; linarith
      have hzw : z - w ≠ 0 := by
        intro h0; have h1 := mem_sphere_iff_norm.mp hz; have h2 := mem_ball_iff_norm.mp hw
        rw [sub_eq_zero.mp h0] at h1; linarith
      have hwz : w - z ≠ 0 := fun h0 ↦ hzw (by linear_combination -h0)
      have hzpow : (z - u) ^ (-2 : ℤ) = ((z - u) ^ 2)⁻¹ := by
        rw [show (-2 : ℤ) = -((2 : ℕ) : ℤ) by norm_num, zpow_neg, zpow_natCast]
      rw [smul_eq_mul, hzpow]
      field_simp [ha, hzu, hzw, hwz]
      dsimp only [a]
      ring
    have hci1 : CircleIntegrable (fun z : ℂ ↦ a⁻¹ * (z - u) ^ (-2 : ℤ)) c r := by
      refine ContinuousOn.circleIntegrable hr.le fun z hz ↦ ?_
      have hzu : z - u ≠ 0 := by
        intro h0; have h1 := mem_sphere_iff_norm.mp hz; have h2 := mem_ball_iff_norm.mp hu
        rw [sub_eq_zero.mp h0] at h1; linarith
      exact (continuousAt_const.mul
        ((continuousAt_id.sub continuousAt_const).zpow₀ (-2) (Or.inl hzu))).continuousWithinAt
    have hci2 : CircleIntegrable (fun z : ℂ ↦ (a ^ 2)⁻¹ * (z - u)⁻¹) c r := by
      refine ContinuousOn.circleIntegrable hr.le fun z hz ↦ ?_
      have hzu : z - u ≠ 0 := by
        intro h0; have h1 := mem_sphere_iff_norm.mp hz; have h2 := mem_ball_iff_norm.mp hu
        rw [sub_eq_zero.mp h0] at h1; linarith
      exact (continuousAt_const.mul
        ((continuousAt_id.sub continuousAt_const).inv₀ hzu)).continuousWithinAt
    have hci3 : CircleIntegrable (fun z : ℂ ↦ (a ^ 2)⁻¹ * (z - w)⁻¹) c r := by
      refine ContinuousOn.circleIntegrable hr.le fun z hz ↦ ?_
      have hzw : z - w ≠ 0 := by
        intro h0; have h1 := mem_sphere_iff_norm.mp hz; have h2 := mem_ball_iff_norm.mp hw
        rw [sub_eq_zero.mp h0] at h1; linarith
      exact (continuousAt_const.mul
        ((continuousAt_id.sub continuousAt_const).inv₀ hzw)).continuousWithinAt
    have hci12 : CircleIntegrable
        (fun z : ℂ ↦ a⁻¹ * (z - u) ^ (-2 : ℤ) - (a ^ 2)⁻¹ * (z - u)⁻¹) c r := hci1.sub hci2
    rw [circleIntegral.integral_congr hr.le hcongr, circleIntegral.integral_smul,
      circleIntegral.integral_add hci12 hci3,
      circleIntegral.integral_sub hci1 hci2]
    simp_rw [← smul_eq_mul, circleIntegral.integral_smul]
    rw [circleIntegral.integral_sub_zpow_of_ne (by norm_num : (-2 : ℤ) ≠ -1) c u r,
      circleIntegral.integral_sub_inv_of_mem_ball hu,
      circleIntegral.integral_sub_inv_of_mem_ball hw]
    simp

/-- Elementary residue: `(2πi)⁻¹ • ∮ z in C(c, r), (z - u)⁻² * (w - z)⁻¹ = ((w - u) ^ 2)⁻¹` when
`u ∈ ball c r` and `w ∉ closedBall c r`. -/
theorem two_pi_i_inv_circleIntegral_sub_sq_inv_mul_inv_sub_of_notMem_closedBall {c u w : ℂ} {r : ℝ}
    (hr : 0 < r) (hu : u ∈ ball c r) (hw : w ∉ closedBall c r) :
    (2 * Real.pi * Complex.I : ℂ)⁻¹ • ∮ z in C(c, r), (z - u) ^ (-2 : ℤ) * (w - z)⁻¹ =
      ((w - u) ^ 2)⁻¹ := by
  let g : ℂ → ℂ := fun z ↦ (w - z)⁻¹
  have hgd : DifferentiableOn ℂ g (closedBall c r) := fun z hz ↦
    ((differentiableAt_const w |>.sub differentiableAt_id).inv
      (sub_ne_zero.mpr fun heq : w = z ↦ hw (heq ▸ hz))).differentiableWithinAt
  have hg_ci : CircleIntegrable g c r :=
    (hgd.continuousOn.mono sphere_subset_closedBall).circleIntegrable hr.le
  have hu_not_sph : u ∉ sphere c |r| := by
    rw [abs_of_pos hr, mem_sphere_iff_norm]
    exact (mem_ball_iff_norm.mp hu).ne
  have hder1 : HasDerivAt (fun x : ℂ ↦ ∮ z in C(c, r), (z - x)⁻¹ • g z)
      (∮ z in C(c, r), (z - u) ^ (-2 : ℤ) • g z) u :=
    Complex.hasDerivAt_circleIntegral_sub_inv_smul hg_ci hu_not_sph
  have hev : (fun x : ℂ ↦ ∮ z in C(c, r), (z - x)⁻¹ • g z) =ᶠ[𝓝 u]
      fun x : ℂ ↦ (2 * Real.pi * Complex.I : ℂ) • g x := by
    filter_upwards [isOpen_ball.mem_nhds hu] with x hx
    exact hgd.circleIntegral_sub_inv_smul hx
  have hwu : w - u ≠ 0 := fun h0 ↦ hw (by rw [sub_eq_zero.mp h0]; exact ball_subset_closedBall hu)
  have hder_g : HasDerivAt g (((w - u) ^ 2)⁻¹) u := by
    have h1 : HasDerivAt (fun x : ℂ ↦ w - x) (-1) u := (hasDerivAt_id u).const_sub w
    have h2 : HasDerivAt (fun x : ℂ ↦ (w - x)⁻¹) (-(-1) / (w - u) ^ 2) u := HasDerivAt.inv h1 hwu
    simpa [g, div_eq_mul_inv] using h2
  have hder2 : HasDerivAt (fun x : ℂ ↦ ∮ z in C(c, r), (z - x)⁻¹ • g z)
      ((2 * Real.pi * Complex.I : ℂ) • ((w - u) ^ 2)⁻¹) u :=
    (hder_g.const_smul (2 * Real.pi * Complex.I : ℂ)).congr_of_eventuallyEq hev
  have heq := hder1.unique hder2
  simp only [smul_eq_mul] at heq
  rw [show (∮ z in C(c, r), (z - u) ^ (-2 : ℤ) * (w - z)⁻¹) =
      (2 * Real.pi * Complex.I : ℂ) * ((w - u) ^ 2)⁻¹ from heq]
  rw [smul_eq_mul, ← mul_assoc, inv_mul_cancel₀ (by simp [Real.pi_ne_zero, Complex.I_ne_zero]),
    one_mul]

end ParametricCircleIntegral

end ProbabilityTheory
