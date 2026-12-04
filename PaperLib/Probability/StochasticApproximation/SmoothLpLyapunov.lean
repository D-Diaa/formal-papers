module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Regularized $\ell_{2m}$ Moreau–Lyapunov Potential for Sup-Norm Contractions

This module develops the smooth regularized $\ell_{2m}$ Lyapunov potential
\[
  \Phi_{m,\delta}(z) = \frac{1}{2}\Bigl(\delta^{2m} + \sum_{i \in \iota} z_i^{2m}\Bigr)^{1/m}
\]
on finite-dimensional $\ell_\infty$ spaces $\mathbb{R}^\iota$ ($\delta > 0$, $m \ge 1$) used in
finite-sample analysis of stochastic approximation for sup-norm contractions:

1. **Definitions** (`namespace ProbabilityTheory`):
   - `ProbabilityTheory.smoothLpPotential`: regularized $\ell_{2m}$ potential
     $\Phi_{m,\delta}(z)$.
   - `ProbabilityTheory.smoothLpGrad`: coordinate gradient
     $\nabla_i \Phi_{m,\delta}(z) = z_i^{2m-1}\bigl(\delta^{2m} + \sum_j z_j^{2m}\bigr)^{1/m - 1}$.
2. **Norm sandwich, gradient bounds, contraction drift, and smoothness**:
   - `ProbabilityTheory.half_norm_sq_le_smoothLpPotential`,
     `ProbabilityTheory.smoothLpPotential_nonneg`,
     `ProbabilityTheory.smoothLpPotential_le_card_rpow_mul`: quadratic $\ell_\infty$ norm sandwich
     $\frac{1}{2}\|z\|_\infty^2 \le \Phi_{m,\delta}(z) \le
     \frac{1}{2}(|\iota|+1)^{1/m}(\|z\|_\infty^2 + \delta^2)$.
   - `ProbabilityTheory.sum_abs_smoothLpGrad_le`: dual $\ell_1$ gradient bound
     $\|\nabla \Phi_{m,\delta}(z)\|_1 \le |\iota|^{1/(2m)}\sqrt{2\Phi_{m,\delta}(z)}$.
   - `ProbabilityTheory.smoothLpGrad_contraction_drift`: negative drift
     $\langle \nabla \Phi_{m,\delta}(\theta - x^\star), F(\theta) - \theta \rangle \le
     -(1 - \beta)\Phi_{m,\delta}(\theta - x^\star) + \delta^2$ for any $\beta$-contraction $F$ in
     $\|\cdot\|_\infty$ with fixed point $x^\star$.
   - `ProbabilityTheory.sum_abs_smoothLpGrad_sub_le` and
     `ProbabilityTheory.smoothLpPotential_add_le`: $4m|\iota|^{1/m}$-Lipschitz continuity of
     $\nabla \Phi_{m,\delta}$ from $\|\cdot\|_\infty$ to $\|\cdot\|_1$ and quadratic Taylor
     upper bound.

## Main declarations

* `ProbabilityTheory.smoothLpPotential`
* `ProbabilityTheory.smoothLpPotential_def`
* `ProbabilityTheory.smoothLpPotential_apply`
* `ProbabilityTheory.smoothLpGrad`
* `ProbabilityTheory.smoothLpGrad_def`
* `ProbabilityTheory.smoothLpGrad_apply`
* `ProbabilityTheory.half_norm_sq_le_smoothLpPotential`
* `ProbabilityTheory.smoothLpPotential_nonneg`
* `ProbabilityTheory.smoothLpPotential_le_card_rpow_mul`
* `ProbabilityTheory.sum_abs_smoothLpGrad_le`
* `ProbabilityTheory.smoothLpGrad_contraction_drift`
* `ProbabilityTheory.sum_abs_smoothLpGrad_sub_le`
* `ProbabilityTheory.smoothLpPotential_add_le`
-/

public section

open scoped BigOperators
open Finset

namespace ProbabilityTheory

section SmoothLpDefs

variable {ι : Type*} [Fintype ι]

private noncomputable def smoothLpSum (m : ℕ) (δ : ℝ) (z : ι → ℝ) : ℝ :=
  δ ^ (2 * m) + ∑ i : ι, z i ^ (2 * m)

/-- Smooth regularized $\ell_{2m}$ Moreau–Lyapunov potential
$\Phi_{m,\delta}(z) = \frac{1}{2}\bigl(\delta^{2m} + \sum_{i \in \iota} z_i^{2m}\bigr)^{1/m}$
on $\mathbb{R}^\iota$. -/
noncomputable def smoothLpPotential (m : ℕ) (δ : ℝ) (z : ι → ℝ) : ℝ :=
  (1 / 2 : ℝ) * smoothLpSum m δ z ^ ((1 : ℝ) / (m : ℝ))

/-- Definitional formula for `smoothLpPotential`. -/
theorem smoothLpPotential_def (m : ℕ) (δ : ℝ) :
    smoothLpPotential (ι := ι) m δ =
      fun z ↦ (1 / 2 : ℝ) * (δ ^ (2 * m) + ∑ i : ι, z i ^ (2 * m)) ^ ((1 : ℝ) / (m : ℝ)) := by
  ext z; rfl

/-- Evaluation formula for `smoothLpPotential`. -/
@[simp, grind =]
theorem smoothLpPotential_apply (m : ℕ) (δ : ℝ) (z : ι → ℝ) :
    smoothLpPotential m δ z =
      (1 / 2 : ℝ) * (δ ^ (2 * m) + ∑ i : ι, z i ^ (2 * m)) ^ ((1 : ℝ) / (m : ℝ)) := by
  rfl

/-- Coordinate partial derivative
$\nabla_i \Phi_{m,\delta}(z) = z_i^{2m-1}\bigl(\delta^{2m} + \sum_j z_j^{2m}\bigr)^{1/m - 1}$
of `smoothLpPotential`. -/
noncomputable def smoothLpGrad (m : ℕ) (δ : ℝ) (z : ι → ℝ) (i : ι) : ℝ :=
  z i ^ (2 * m - 1) * smoothLpSum m δ z ^ ((1 : ℝ) / (m : ℝ) - 1)

/-- Definitional formula for `smoothLpGrad`. -/
theorem smoothLpGrad_def (m : ℕ) (δ : ℝ) :
    smoothLpGrad (ι := ι) m δ = fun z i ↦
      z i ^ (2 * m - 1) * (δ ^ (2 * m) + ∑ j : ι, z j ^ (2 * m)) ^ ((1 : ℝ) / (m : ℝ) - 1) := by
  ext z i; rfl

/-- Evaluation formula for `smoothLpGrad`. -/
@[simp, grind =]
theorem smoothLpGrad_apply (m : ℕ) (δ : ℝ) (z : ι → ℝ) (i : ι) :
    smoothLpGrad m δ z i =
      z i ^ (2 * m - 1) * (δ ^ (2 * m) + ∑ j : ι, z j ^ (2 * m)) ^ ((1 : ℝ) / (m : ℝ) - 1) := by
  rfl

private lemma pow_two_mul_eq_abs_pow (x : ℝ) (k : ℕ) : x ^ (2 * k) = |x| ^ (2 * k) := by
  rw [pow_mul, pow_mul, sq_abs]

private lemma pow_two_mul_nonneg (x : ℝ) (k : ℕ) : 0 ≤ x ^ (2 * k) := by
  rw [pow_two_mul_eq_abs_pow]; positivity

private lemma smoothLpSum_ge_delta {m : ℕ} {δ : ℝ} (z : ι → ℝ) :
    δ ^ (2 * m) ≤ smoothLpSum m δ z := by
  dsimp [smoothLpSum]
  linarith [sum_nonneg fun i (_ : i ∈ univ) ↦ pow_two_mul_nonneg (z i) m]

private lemma smoothLpSum_pos {m : ℕ} {δ : ℝ} (hδ : 0 < δ) (z : ι → ℝ) :
    0 < smoothLpSum m δ z :=
  (pow_pos hδ (2 * m)).trans_le (smoothLpSum_ge_delta z)

private lemma hasDerivAt_affine_pow (a b : ℝ) (k : ℕ) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ (a + s * b) ^ k) ((k : ℝ) * (a + t * b) ^ (k - 1) * b) t := by
  have hlin : HasDerivAt (fun s : ℝ ↦ a + s * b) b t := by
    simpa using ((hasDerivAt_id t).mul_const b).const_add a
  exact (hasDerivAt_pow k (a + t * b)).comp t hlin

private lemma hasDerivAt_smoothLpSum (m : ℕ) (δ : ℝ) (z d : ι → ℝ) (t : ℝ) :
    HasDerivAt (fun s ↦ smoothLpSum m δ (z + s • d))
      (∑ i : ι, (2 * (m : ℝ)) * (z i + t * d i) ^ (2 * m - 1) * d i) t := by
  have hsum : HasDerivAt (fun s ↦ ∑ i : ι, (z i + s * d i) ^ (2 * m))
      (∑ i : ι, (2 * (m : ℝ)) * (z i + t * d i) ^ (2 * m - 1) * d i) t := by
    refine HasDerivAt.fun_sum fun i _ ↦ ?_
    have hp := hasDerivAt_affine_pow (z i) (d i) (2 * m) t
    push_cast at hp
    exact hp
  simpa [smoothLpSum] using hsum.const_add (δ ^ (2 * m))

end SmoothLpDefs

section SmoothLpLyapunov

variable {ι : Type*} [Fintype ι] [Nonempty ι]

private lemma exists_norm_eq_abs (z : ι → ℝ) : ∃ i₀ : ι, ‖z‖ = |z i₀| := by
  obtain ⟨i₀, _, hi₀⟩ := exists_mem_eq_sup' univ_nonempty fun i : ι ↦ |z i|
  refine ⟨i₀, le_antisymm ?_ (norm_le_pi_norm z i₀)⟩
  refine (pi_norm_le_iff_of_nonneg (abs_nonneg (z i₀))).mpr fun i ↦ ?_
  rw [Real.norm_eq_abs, ← hi₀]
  exact le_sup' (fun j : ι ↦ |z j|) (mem_univ i)

private lemma pow_two_mul_rpow_inv {m : ℕ} (hm : 1 ≤ m) (x : ℝ) :
    (x ^ (2 * m)) ^ ((1 : ℝ) / (m : ℝ)) = x ^ 2 := by
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [pow_mul, ← Real.rpow_natCast (x ^ 2) m, ← Real.rpow_mul (sq_nonneg x),
    mul_one_div_cancel hm0, Real.rpow_one]

/-- Quadratic $\ell_\infty$ lower bound $\frac{1}{2}\|z\|_\infty^2 \le \Phi_{m,\delta}(z)$. -/
theorem half_norm_sq_le_smoothLpPotential {m : ℕ} (hm : 1 ≤ m) {δ : ℝ} (hδ : 0 < δ)
    (z : ι → ℝ) : (1 / 2 : ℝ) * ‖z‖ ^ 2 ≤ smoothLpPotential m δ z := by
  obtain ⟨i₀, hi₀⟩ := exists_norm_eq_abs z
  have hle : ‖z‖ ^ (2 * m) ≤ smoothLpSum m δ z := by
    rw [hi₀, ← pow_two_mul_eq_abs_pow]
    have hsum : z i₀ ^ (2 * m) ≤ ∑ i : ι, z i ^ (2 * m) :=
      single_le_sum (fun i _ ↦ pow_two_mul_nonneg (z i) m) (mem_univ i₀)
    dsimp [smoothLpSum]
    linarith [pow_pos hδ (2 * m)]
  change (1 / 2 : ℝ) * ‖z‖ ^ 2 ≤ (1 / 2 : ℝ) * smoothLpSum m δ z ^ ((1 : ℝ) / (m : ℝ))
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  rw [← pow_two_mul_rpow_inv hm ‖z‖]
  exact Real.rpow_le_rpow (by positivity) hle (by positivity)

/-- Nonnegativity $0 \le \Phi_{m,\delta}(z)$. -/
theorem smoothLpPotential_nonneg {m : ℕ} (hm : 1 ≤ m) {δ : ℝ} (hδ : 0 < δ) (z : ι → ℝ) :
    0 ≤ smoothLpPotential m δ z :=
  (mul_nonneg (by norm_num) (sq_nonneg ‖z‖)).trans (half_norm_sq_le_smoothLpPotential hm hδ z)

/-- Quadratic $\ell_\infty$ upper bound
$\Phi_{m,\delta}(z) \le \frac{1}{2}(|\iota|+1)^{1/m}(\|z\|_\infty^2 + \delta^2)$. -/
theorem smoothLpPotential_le_card_rpow_mul {m : ℕ} (hm : 1 ≤ m) {δ : ℝ} (hδ : 0 < δ)
    (z : ι → ℝ) :
    smoothLpPotential m δ z ≤
      (1 / 2 : ℝ) * ((Fintype.card ι : ℝ) + 1) ^ ((1 : ℝ) / (m : ℝ)) * (‖z‖ ^ 2 + δ ^ 2) := by
  let M : ℝ := max ‖z‖ δ
  have hsum_le : smoothLpSum m δ z ≤ ((Fintype.card ι : ℝ) + 1) * M ^ (2 * m) := by
    have hδ_le : δ ^ (2 * m) ≤ M ^ (2 * m) :=
      pow_le_pow_left₀ hδ.le (le_max_right ‖z‖ δ) (2 * m)
    have hz_le : ∑ i : ι, z i ^ (2 * m) ≤ (Fintype.card ι : ℝ) * M ^ (2 * m) := by
      calc ∑ i : ι, z i ^ (2 * m)
          ≤ ∑ _i : ι, M ^ (2 * m) := sum_le_sum fun i _ ↦ by
            rw [pow_two_mul_eq_abs_pow]
            exact pow_le_pow_left₀ (abs_nonneg _)
              ((norm_le_pi_norm z i).trans (le_max_left ‖z‖ δ)) (2 * m)
        _ = (Fintype.card ι : ℝ) * M ^ (2 * m) := by simp
    dsimp [smoothLpSum]; linarith
  have hrpow : smoothLpSum m δ z ^ ((1 : ℝ) / (m : ℝ)) ≤
      ((Fintype.card ι : ℝ) + 1) ^ ((1 : ℝ) / (m : ℝ)) * M ^ 2 := by
    calc smoothLpSum m δ z ^ ((1 : ℝ) / (m : ℝ))
        ≤ (((Fintype.card ι : ℝ) + 1) * M ^ (2 * m)) ^ ((1 : ℝ) / (m : ℝ)) :=
          Real.rpow_le_rpow (smoothLpSum_pos hδ z).le hsum_le (by positivity)
      _ = ((Fintype.card ι : ℝ) + 1) ^ ((1 : ℝ) / (m : ℝ)) * M ^ 2 := by
          rw [Real.mul_rpow (by positivity) (pow_two_mul_nonneg M m), pow_two_mul_rpow_inv hm M]
  have hM_sq : M ^ 2 ≤ ‖z‖ ^ 2 + δ ^ 2 := by
    dsimp [M]
    rcases max_choice ‖z‖ δ with h | h <;> rw [h]
    · linarith [sq_nonneg δ]
    · linarith [sq_nonneg ‖z‖]
  change (1 / 2 : ℝ) * smoothLpSum m δ z ^ ((1 : ℝ) / (m : ℝ)) ≤ _
  calc (1 / 2 : ℝ) * smoothLpSum m δ z ^ ((1 : ℝ) / (m : ℝ))
      ≤ (1 / 2 : ℝ) * (((Fintype.card ι : ℝ) + 1) ^ ((1 : ℝ) / (m : ℝ)) * M ^ 2) :=
        mul_le_mul_of_nonneg_left hrpow (by norm_num)
    _ ≤ (1 / 2 : ℝ) * ((Fintype.card ι : ℝ) + 1) ^ ((1 : ℝ) / (m : ℝ)) * (‖z‖ ^ 2 + δ ^ 2) := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hM_sq (by positivity)) (by norm_num)

omit [Nonempty ι] in
private lemma sum_abs_pow_sub_one_mul_le {m : ℕ} (hm : 1 ≤ m) {δ : ℝ} (hδ : 0 < δ)
    (z w : ι → ℝ) :
    ∑ i : ι, |z i| ^ (2 * m - 1) * |w i| ≤
      smoothLpSum m δ z ^ ((2 * (m : ℝ) - 1) / (2 * (m : ℝ))) *
        (Fintype.card ι : ℝ) ^ (1 / (2 * (m : ℝ))) * ‖w‖ := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have h2m : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have h2m1_pos : (0 : ℝ) < 2 * (m : ℝ) - 1 := by linarith
  let a : ℝ := (2 * (m : ℝ) - 1) / (2 * (m : ℝ))
  let b : ℝ := 1 / (2 * (m : ℝ))
  have ha : 0 < a := div_pos h2m1_pos (by positivity)
  have hb : 0 < b := by positivity
  have hab : a + b = 1 := by dsimp [a, b]; field_simp; ring
  have hconj := Real.holderConjugate_one_div ha hb hab
  have hhold := Real.inner_le_Lp_mul_Lq_of_nonneg (s := univ) hconj
    (f := fun i : ι ↦ |z i| ^ (2 * m - 1)) (g := fun i : ι ↦ |w i|)
    (fun i _ ↦ by positivity) (fun i _ ↦ abs_nonneg _)
  have hf_pow (i : ι) : (|z i| ^ (2 * m - 1)) ^ (1 / a) = z i ^ (2 * m) := by
    have hnat : ((2 * m - 1 : ℕ) : ℝ) = 2 * (m : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ 2 * m)]; push_cast; rfl
    rw [← Real.rpow_natCast |z i| (2 * m - 1), ← Real.rpow_mul (abs_nonneg _), hnat]
    have hexp : (2 * (m : ℝ) - 1) * (1 / a) = ((2 * m : ℕ) : ℝ) := by
      dsimp [a]; push_cast
      have hne : 2 * (m : ℝ) - 1 ≠ 0 := h2m1_pos.ne'
      field_simp [hne]
    rw [hexp, Real.rpow_natCast, ← pow_two_mul_eq_abs_pow]
  have hf_le : (∑ i : ι, (|z i| ^ (2 * m - 1)) ^ (1 / a)) ^ (1 / (1 / a)) ≤
      smoothLpSum m δ z ^ ((2 * (m : ℝ) - 1) / (2 * (m : ℝ))) := by
    rw [one_div_one_div]
    simp_rw [hf_pow]
    refine Real.rpow_le_rpow (sum_nonneg fun i _ ↦ pow_two_mul_nonneg (z i) m) ?_ ha.le
    dsimp [smoothLpSum]; linarith [pow_pos hδ (2 * m)]
  have hg_le : (∑ i : ι, |w i| ^ (1 / b)) ^ (1 / (1 / b)) ≤
      (Fintype.card ι : ℝ) ^ (1 / (2 * (m : ℝ))) * ‖w‖ := by
    rw [one_div_one_div]
    have hpow_eq (i : ι) : |w i| ^ (2 * (m : ℝ)) = |w i| ^ (2 * m) := by
      rw [← Real.rpow_natCast |w i| (2 * m)]; push_cast; rfl
    simp_rw [hpow_eq]
    have hsum : ∑ i : ι, |w i| ^ (2 * m) ≤ (Fintype.card ι : ℝ) * ‖w‖ ^ (2 * m) := by
      calc ∑ i : ι, |w i| ^ (2 * m)
          ≤ ∑ _i : ι, ‖w‖ ^ (2 * m) := sum_le_sum fun i _ ↦
            pow_le_pow_left₀ (abs_nonneg _) (norm_le_pi_norm w i) (2 * m)
        _ = (Fintype.card ι : ℝ) * ‖w‖ ^ (2 * m) := by simp
    calc (∑ i : ι, |w i| ^ (2 * m)) ^ b
        ≤ ((Fintype.card ι : ℝ) * ‖w‖ ^ (2 * m)) ^ b :=
          Real.rpow_le_rpow (sum_nonneg fun i _ ↦ by positivity) hsum hb.le
      _ = (Fintype.card ι : ℝ) ^ (1 / (2 * (m : ℝ))) * ‖w‖ := by
          rw [Real.mul_rpow (Nat.cast_nonneg _) (by positivity), ← Real.rpow_natCast ‖w‖ (2 * m),
            ← Real.rpow_mul (norm_nonneg w)]
          have hexp : ((2 * m : ℕ) : ℝ) * b = 1 := by dsimp [b]; push_cast; field_simp
          rw [hexp, Real.rpow_one]
  have hb_nn : 0 ≤ (∑ i : ι, |w i| ^ (1 / b)) ^ (1 / (1 / b)) :=
    Real.rpow_nonneg (sum_nonneg fun i _ ↦ Real.rpow_nonneg (abs_nonneg _) _) _
  have hS_nn : 0 ≤ smoothLpSum m δ z ^ ((2 * (m : ℝ) - 1) / (2 * (m : ℝ))) :=
    Real.rpow_nonneg (smoothLpSum_pos hδ z).le _
  calc ∑ i : ι, |z i| ^ (2 * m - 1) * |w i|
      ≤ (∑ i : ι, (|z i| ^ (2 * m - 1)) ^ (1 / a)) ^ (1 / (1 / a)) *
          (∑ i : ι, |w i| ^ (1 / b)) ^ (1 / (1 / b)) := hhold
    _ ≤ smoothLpSum m δ z ^ ((2 * (m : ℝ) - 1) / (2 * (m : ℝ))) *
          ((Fintype.card ι : ℝ) ^ (1 / (2 * (m : ℝ))) * ‖w‖) :=
        mul_le_mul hf_le hg_le hb_nn hS_nn
    _ = smoothLpSum m δ z ^ ((2 * (m : ℝ) - 1) / (2 * (m : ℝ))) *
          (Fintype.card ι : ℝ) ^ (1 / (2 * (m : ℝ))) * ‖w‖ := (mul_assoc ..).symm

omit [Nonempty ι] in
private lemma sum_abs_smoothLpGrad_mul_le {m : ℕ} (hm : 1 ≤ m) {δ : ℝ} (hδ : 0 < δ)
    (z w : ι → ℝ) :
    ∑ i : ι, |smoothLpGrad m δ z i| * |w i| ≤
      (Fintype.card ι : ℝ) ^ (1 / (2 * (m : ℝ))) * √(2 * smoothLpPotential m δ z) * ‖w‖ := by
  have hS : 0 < smoothLpSum m δ z := smoothLpSum_pos hδ z
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have habs_grad (i : ι) : |smoothLpGrad m δ z i| =
      |z i| ^ (2 * m - 1) * smoothLpSum m δ z ^ ((1 : ℝ) / (m : ℝ) - 1) := by
    dsimp [smoothLpGrad]
    rw [abs_mul, abs_pow, abs_of_pos (Real.rpow_pos_of_pos hS _)]
  have hsum_eq : ∑ i : ι, |smoothLpGrad m δ z i| * |w i| =
      smoothLpSum m δ z ^ ((1 : ℝ) / (m : ℝ) - 1) *
        ∑ i : ι, |z i| ^ (2 * m - 1) * |w i| := by
    rw [mul_sum]
    refine sum_congr rfl fun i _ ↦ ?_
    rw [habs_grad]; ring
  have hsqrt : √(2 * smoothLpPotential m δ z) = smoothLpSum m δ z ^ (1 / (2 * (m : ℝ))) := by
    have h2 : 2 * smoothLpPotential m δ z = smoothLpSum m δ z ^ ((1 : ℝ) / (m : ℝ)) := by
      change 2 * ((1 / 2 : ℝ) * smoothLpSum m δ z ^ ((1 : ℝ) / (m : ℝ))) = _; ring
    rw [h2, Real.sqrt_eq_rpow, ← Real.rpow_mul hS.le]
    congr 1; ring
  rw [hsum_eq, hsqrt]
  calc smoothLpSum m δ z ^ ((1 : ℝ) / (m : ℝ) - 1) * ∑ i : ι, |z i| ^ (2 * m - 1) * |w i|
      ≤ smoothLpSum m δ z ^ ((1 : ℝ) / (m : ℝ) - 1) *
          (smoothLpSum m δ z ^ ((2 * (m : ℝ) - 1) / (2 * (m : ℝ))) *
            (Fintype.card ι : ℝ) ^ (1 / (2 * (m : ℝ))) * ‖w‖) :=
        mul_le_mul_of_nonneg_left (sum_abs_pow_sub_one_mul_le hm hδ z w) (by positivity)
    _ = (smoothLpSum m δ z ^ ((1 : ℝ) / (m : ℝ) - 1) *
          smoothLpSum m δ z ^ ((2 * (m : ℝ) - 1) / (2 * (m : ℝ)))) *
          (Fintype.card ι : ℝ) ^ (1 / (2 * (m : ℝ))) * ‖w‖ := by ring
    _ = (Fintype.card ι : ℝ) ^ (1 / (2 * (m : ℝ))) *
          smoothLpSum m δ z ^ (1 / (2 * (m : ℝ))) * ‖w‖ := by
        rw [← Real.rpow_add hS]
        have hexp : (1 : ℝ) / (m : ℝ) - 1 + (2 * (m : ℝ) - 1) / (2 * (m : ℝ)) =
            1 / (2 * (m : ℝ)) := by field_simp; ring
        rw [hexp]; ring

/-- Dual $\ell_1$ bound on the gradient of `smoothLpPotential`:
$\|\nabla \Phi_{m,\delta}(z)\|_1 \le |\iota|^{1/(2m)}\sqrt{2\Phi_{m,\delta}(z)}$. -/
theorem sum_abs_smoothLpGrad_le {m : ℕ} (hm : 1 ≤ m) {δ : ℝ} (hδ : 0 < δ) (z : ι → ℝ) :
    ∑ i : ι, |smoothLpGrad m δ z i| ≤
      (Fintype.card ι : ℝ) ^ (1 / (2 * (m : ℝ))) * √(2 * smoothLpPotential m δ z) := by
  have h := sum_abs_smoothLpGrad_mul_le hm hδ z (fun _ ↦ (1 : ℝ))
  have hnorm : ‖(fun _ : ι ↦ (1 : ℝ))‖ ≤ 1 :=
    (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun _ ↦ by simp
  simp only [abs_one, mul_one] at h
  exact h.trans (mul_le_of_le_one_right (by positivity) hnorm)

omit [Nonempty ι] in
private lemma sum_smoothLpGrad_mul_self_ge {m : ℕ} (hm : 1 ≤ m) {δ : ℝ} (hδ : 0 < δ)
    (z : ι → ℝ) :
    2 * smoothLpPotential m δ z - δ ^ 2 ≤ ∑ i : ι, smoothLpGrad m δ z i * z i := by
  have hS : 0 < smoothLpSum m δ z := smoothLpSum_pos hδ z
  have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hexp_np : (1 : ℝ) / (m : ℝ) - 1 ≤ 0 := by
    have : (1 : ℝ) / (m : ℝ) ≤ 1 := div_le_one_of_le₀ hm1 (by positivity)
    linarith
  have hsum : ∑ i : ι, smoothLpGrad m δ z i * z i =
      (smoothLpSum m δ z - δ ^ (2 * m)) * smoothLpSum m δ z ^ ((1 : ℝ) / (m : ℝ) - 1) := by
    have hpt (i : ι) : z i ^ (2 * m - 1) * z i = z i ^ (2 * m) := by
      rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ 2 * m)]
    calc ∑ i : ι, smoothLpGrad m δ z i * z i
        = (∑ i : ι, z i ^ (2 * m)) * smoothLpSum m δ z ^ ((1 : ℝ) / (m : ℝ) - 1) := by
          rw [sum_mul]; refine sum_congr rfl fun i _ ↦ ?_
          dsimp [smoothLpGrad]; rw [← hpt i]; ring
      _ = (smoothLpSum m δ z - δ ^ (2 * m)) * smoothLpSum m δ z ^ ((1 : ℝ) / (m : ℝ) - 1) := by
          dsimp [smoothLpSum]; ring
  have hprod : smoothLpSum m δ z * smoothLpSum m δ z ^ ((1 : ℝ) / (m : ℝ) - 1) =
      2 * smoothLpPotential m δ z := by
    nth_rw 1 [← Real.rpow_one (smoothLpSum m δ z)]
    rw [← Real.rpow_add hS,
      show (1 : ℝ) + ((1 : ℝ) / (m : ℝ) - 1) = (1 : ℝ) / (m : ℝ) by ring]
    change smoothLpSum m δ z ^ ((1 : ℝ) / (m : ℝ)) =
      2 * ((1 / 2 : ℝ) * smoothLpSum m δ z ^ ((1 : ℝ) / (m : ℝ)))
    ring
  have hδ_le : δ ^ (2 * m) * smoothLpSum m δ z ^ ((1 : ℝ) / (m : ℝ) - 1) ≤ δ ^ 2 := by
    have hrpow : smoothLpSum m δ z ^ ((1 : ℝ) / (m : ℝ) - 1) ≤
        (δ ^ (2 * m)) ^ ((1 : ℝ) / (m : ℝ) - 1) :=
      Real.rpow_le_rpow_of_nonpos (pow_pos hδ (2 * m)) (smoothLpSum_ge_delta z) hexp_np
    calc δ ^ (2 * m) * smoothLpSum m δ z ^ ((1 : ℝ) / (m : ℝ) - 1)
        ≤ δ ^ (2 * m) * (δ ^ (2 * m)) ^ ((1 : ℝ) / (m : ℝ) - 1) :=
          mul_le_mul_of_nonneg_left hrpow (by positivity)
      _ = δ ^ 2 := by
          nth_rw 1 [← Real.rpow_one (δ ^ (2 * m))]
          rw [← Real.rpow_add (pow_pos hδ (2 * m)),
            show (1 : ℝ) + ((1 : ℝ) / (m : ℝ) - 1) = (1 : ℝ) / (m : ℝ) by ring,
            pow_two_mul_rpow_inv hm δ]
  rw [hsum, sub_mul, hprod]
  linarith

/-- Negative contraction drift of `smoothLpPotential`: when $F(x^\star) = x^\star$,
$\|F(x) - F(y)\|_\infty \le \beta \|x - y\|_\infty$, and $|\iota|^{1/(2m)} \beta \le
1 - (1 - \beta)/2$, we have
$\langle \nabla \Phi_{m,\delta}(\theta - x^\star), F(\theta) - \theta \rangle \le
-(1 - \beta)\Phi_{m,\delta}(\theta - x^\star) + \delta^2$. -/
theorem smoothLpGrad_contraction_drift {F : (ι → ℝ) → (ι → ℝ)} {β δ : ℝ} {m : ℕ}
    (hm : 1 ≤ m) (hδ : 0 < δ) (hβ₀ : 0 ≤ β) {xStar : ι → ℝ} (hF_fix : F xStar = xStar)
    (hF_contr : ∀ x y : ι → ℝ, ‖F x - F y‖ ≤ β * ‖x - y‖)
    (hcard_β : (Fintype.card ι : ℝ) ^ (1 / (2 * (m : ℝ))) * β ≤ 1 - (1 - β) / 2)
    (θ : ι → ℝ) :
    ∑ i : ι, smoothLpGrad m δ (θ - xStar) i * (F θ i - θ i) ≤
      -(1 - β) * smoothLpPotential m δ (θ - xStar) + δ ^ 2 := by
  set z : ι → ℝ := θ - xStar
  have hsplit : ∑ i : ι, smoothLpGrad m δ z i * (F θ i - θ i) =
      ∑ i : ι, smoothLpGrad m δ z i * (F θ i - xStar i) -
        ∑ i : ι, smoothLpGrad m δ z i * z i := by
    rw [← sum_sub_distrib]
    refine sum_congr rfl fun i _ ↦ ?_
    dsimp [z]; ring
  have hnorm_F : ‖F θ - xStar‖ ≤ β * √(2 * smoothLpPotential m δ z) := by
    have h1 : ‖F θ - xStar‖ ≤ β * ‖z‖ := by
      have := hF_contr θ xStar; rwa [hF_fix] at this
    have h2 : ‖z‖ ≤ √(2 * smoothLpPotential m δ z) := by
      refine Real.le_sqrt_of_sq_le ?_
      linarith [half_norm_sq_le_smoothLpPotential hm hδ z]
    exact h1.trans (mul_le_mul_of_nonneg_left h2 hβ₀)
  have hterm1 : ∑ i : ι, smoothLpGrad m δ z i * (F θ i - xStar i) ≤
      (1 - (1 - β) / 2) * (2 * smoothLpPotential m δ z) := by
    calc ∑ i : ι, smoothLpGrad m δ z i * (F θ i - xStar i)
        ≤ ∑ i : ι, |smoothLpGrad m δ z i| * |F θ i - xStar i| :=
          sum_le_sum fun i _ ↦ (le_abs_self _).trans_eq (abs_mul _ _)
      _ ≤ (Fintype.card ι : ℝ) ^ (1 / (2 * (m : ℝ))) * √(2 * smoothLpPotential m δ z) *
            ‖F θ - xStar‖ := sum_abs_smoothLpGrad_mul_le hm hδ z (F θ - xStar)
      _ ≤ (Fintype.card ι : ℝ) ^ (1 / (2 * (m : ℝ))) * √(2 * smoothLpPotential m δ z) *
            (β * √(2 * smoothLpPotential m δ z)) :=
          mul_le_mul_of_nonneg_left hnorm_F (by positivity)
      _ = ((Fintype.card ι : ℝ) ^ (1 / (2 * (m : ℝ))) * β) *
            √(2 * smoothLpPotential m δ z) ^ 2 := by ring
      _ = ((Fintype.card ι : ℝ) ^ (1 / (2 * (m : ℝ))) * β) * (2 * smoothLpPotential m δ z) := by
          rw [Real.sq_sqrt (mul_nonneg (by norm_num) (smoothLpPotential_nonneg hm hδ z))]
      _ ≤ (1 - (1 - β) / 2) * (2 * smoothLpPotential m δ z) :=
          mul_le_mul_of_nonneg_right hcard_β
            (mul_nonneg (by norm_num) (smoothLpPotential_nonneg hm hδ z))
  have hterm2 := sum_smoothLpGrad_mul_self_ge hm hδ z
  rw [hsplit]
  linarith

omit [Nonempty ι] in
private lemma hasDerivAt_smoothLpPotential_line {m : ℕ} (hm : 1 ≤ m) {δ : ℝ} (hδ : 0 < δ)
    (z w : ι → ℝ) (t : ℝ) :
    HasDerivAt (fun s ↦ smoothLpPotential m δ (z + s • w))
      (∑ i : ι, smoothLpGrad m δ (z + t • w) i * w i) t := by
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hS := hasDerivAt_smoothLpSum m δ z w t
  have hpos : smoothLpSum m δ (z + t • w) ≠ 0 := (smoothLpSum_pos hδ (z + t • w)).ne'
  have hrpow := (hS.rpow_const (p := (1 : ℝ) / (m : ℝ)) (Or.inl hpos)).const_mul (1 / 2 : ℝ)
  change HasDerivAt (fun s ↦ (1 / 2 : ℝ) * smoothLpSum m δ (z + s • w) ^ ((1 : ℝ) / (m : ℝ))) _ t
  convert hrpow using 1
  rw [sum_mul, sum_mul, mul_sum]
  refine sum_congr rfl fun i _ ↦ ?_
  dsimp [smoothLpGrad]
  field_simp [hm0]

omit [Nonempty ι] in
private lemma sum_pow_two_sub_two_mul_le {m : ℕ} (hm : 1 ≤ m) {δ : ℝ} (hδ : 0 < δ)
    (u d v : ι → ℝ) :
    |∑ i : ι, u i ^ (2 * m - 2) * (d i * v i)| ≤
      smoothLpSum m δ u ^ (1 - (1 : ℝ) / (m : ℝ)) *
        (Fintype.card ι : ℝ) ^ ((1 : ℝ) / (m : ℝ)) * ‖d‖ * ‖v‖ := by
  have h2m2 : 2 * m - 2 = 2 * (m - 1) := by omega
  have habs_le : |∑ i : ι, u i ^ (2 * m - 2) * (d i * v i)| ≤
      ∑ i : ι, u i ^ (2 * (m - 1)) * (|d i| * |v i|) := by
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ ↦ ?_)
    rw [h2m2, abs_mul, abs_mul, abs_of_nonneg (pow_two_mul_nonneg (u i) (m - 1))]
  refine habs_le.trans ?_
  by_cases hm1 : m = 1
  · subst hm1
    simp only [Nat.sub_self, mul_zero, pow_zero, one_mul, Nat.cast_one, div_one, sub_self,
      Real.rpow_zero, Real.rpow_one]
    calc ∑ i : ι, |d i| * |v i|
        ≤ ∑ _i : ι, ‖d‖ * ‖v‖ := sum_le_sum fun i _ ↦
          mul_le_mul (norm_le_pi_norm d i) (norm_le_pi_norm v i) (abs_nonneg _) (norm_nonneg _)
      _ = (Fintype.card ι : ℝ) * ‖d‖ * ‖v‖ := by simp [mul_assoc]
  · have hm2 : 2 ≤ m := by omega
    have hm2_real : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm2
    have hm1_pos : (0 : ℝ) < (m : ℝ) - 1 := by linarith
    let a : ℝ := ((m : ℝ) - 1) / (m : ℝ)
    let b : ℝ := 1 / (m : ℝ)
    have ha : 0 < a := div_pos hm1_pos (by linarith)
    have hb : 0 < b := div_pos zero_lt_one (by linarith)
    have hab : a + b = 1 := by dsimp [a, b]; field_simp; ring
    have hconj := Real.holderConjugate_one_div ha hb hab
    have hhold := Real.inner_le_Lp_mul_Lq_of_nonneg (s := univ) hconj
      (f := fun i : ι ↦ u i ^ (2 * (m - 1))) (g := fun i : ι ↦ |d i| * |v i|)
      (fun i _ ↦ pow_two_mul_nonneg (u i) (m - 1)) (fun i _ ↦ by positivity)
    have hf_pow (i : ι) : (u i ^ (2 * (m - 1))) ^ (1 / a) = u i ^ (2 * m) := by
      rw [pow_two_mul_eq_abs_pow (u i) (m - 1), ← Real.rpow_natCast |u i|,
        ← Real.rpow_mul (abs_nonneg _)]
      have hexp : ((2 * (m - 1) : ℕ) : ℝ) * (1 / a) = ((2 * m : ℕ) : ℝ) := by
        have hsub : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
          rw [Nat.cast_sub hm]; push_cast; rfl
        have hne : (m : ℝ) - 1 ≠ 0 := hm1_pos.ne'
        dsimp [a]; push_cast; rw [hsub]; field_simp [hne]
      rw [hexp, Real.rpow_natCast, ← pow_two_mul_eq_abs_pow]
    have hf_le : (∑ i : ι, (u i ^ (2 * (m - 1))) ^ (1 / a)) ^ (1 / (1 / a)) ≤
        smoothLpSum m δ u ^ (1 - (1 : ℝ) / (m : ℝ)) := by
      rw [one_div_one_div]
      simp_rw [hf_pow]
      have ha_eq : a = 1 - (1 : ℝ) / (m : ℝ) := by dsimp [a]; field_simp
      rw [← ha_eq]
      refine Real.rpow_le_rpow (sum_nonneg fun i _ ↦ pow_two_mul_nonneg (u i) m) ?_ ha.le
      dsimp [smoothLpSum]; linarith [pow_pos hδ (2 * m)]
    have hg_le : (∑ i : ι, (|d i| * |v i|) ^ (1 / b)) ^ (1 / (1 / b)) ≤
        (Fintype.card ι : ℝ) ^ ((1 : ℝ) / (m : ℝ)) * (‖d‖ * ‖v‖) := by
      rw [one_div_one_div]
      simp_rw [Real.rpow_natCast]
      have hsum : ∑ i : ι, (|d i| * |v i|) ^ m ≤ (Fintype.card ι : ℝ) * (‖d‖ * ‖v‖) ^ m := by
        calc ∑ i : ι, (|d i| * |v i|) ^ m
            ≤ ∑ _i : ι, (‖d‖ * ‖v‖) ^ m := sum_le_sum fun i _ ↦
              pow_le_pow_left₀ (by positivity)
                (mul_le_mul (norm_le_pi_norm d i) (norm_le_pi_norm v i)
                  (abs_nonneg _) (norm_nonneg _)) m
          _ = (Fintype.card ι : ℝ) * (‖d‖ * ‖v‖) ^ m := by simp
      calc (∑ i : ι, (|d i| * |v i|) ^ m) ^ b
          ≤ ((Fintype.card ι : ℝ) * (‖d‖ * ‖v‖) ^ m) ^ b :=
            Real.rpow_le_rpow (sum_nonneg fun i _ ↦ by positivity) hsum hb.le
        _ = (Fintype.card ι : ℝ) ^ ((1 : ℝ) / (m : ℝ)) * (‖d‖ * ‖v‖) := by
            rw [Real.mul_rpow (Nat.cast_nonneg _) (by positivity),
              ← Real.rpow_natCast (‖d‖ * ‖v‖) m,
              ← Real.rpow_mul (mul_nonneg (norm_nonneg d) (norm_nonneg v))]
            have hexp : (m : ℝ) * b = 1 := by dsimp [b]; field_simp
            rw [hexp, Real.rpow_one]
    have hb_nn : 0 ≤ (∑ i : ι, (|d i| * |v i|) ^ (1 / b)) ^ (1 / (1 / b)) :=
      Real.rpow_nonneg (sum_nonneg fun i _ ↦ Real.rpow_nonneg (by positivity) _) _
    have hS_nn : 0 ≤ smoothLpSum m δ u ^ (1 - (1 : ℝ) / (m : ℝ)) :=
      Real.rpow_nonneg (smoothLpSum_pos hδ u).le _
    calc ∑ i : ι, u i ^ (2 * (m - 1)) * (|d i| * |v i|)
        ≤ (∑ i : ι, (u i ^ (2 * (m - 1))) ^ (1 / a)) ^ (1 / (1 / a)) *
            (∑ i : ι, (|d i| * |v i|) ^ (1 / b)) ^ (1 / (1 / b)) := hhold
      _ ≤ smoothLpSum m δ u ^ (1 - (1 : ℝ) / (m : ℝ)) *
            ((Fintype.card ι : ℝ) ^ ((1 : ℝ) / (m : ℝ)) * (‖d‖ * ‖v‖)) :=
          mul_le_mul hf_le hg_le hb_nn hS_nn
      _ = smoothLpSum m δ u ^ (1 - (1 : ℝ) / (m : ℝ)) *
            (Fintype.card ι : ℝ) ^ ((1 : ℝ) / (m : ℝ)) * ‖d‖ * ‖v‖ := by
          rw [← mul_assoc, ← mul_assoc]

private lemma hasDerivAt_smoothLpGrad_pairing {m : ℕ} (hm : 1 ≤ m) {δ : ℝ} (hδ : 0 < δ)
    (z₂ d v : ι → ℝ) (hv_norm : ‖v‖ ≤ 1) (t : ℝ) :
    ∃ h' : ℝ,
      HasDerivAt (fun s ↦ ∑ i : ι, smoothLpGrad m δ (z₂ + s • d) i * v i) h' t ∧
        |h'| ≤ (4 * (m : ℝ)) * (Fintype.card ι : ℝ) ^ ((1 : ℝ) / (m : ℝ)) * ‖d‖ := by
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hm1_real : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  set u : ι → ℝ := z₂ + t • d
  have hS_pos : 0 < smoothLpSum m δ u := smoothLpSum_pos hδ u
  have hS_deriv := hasDerivAt_smoothLpSum m δ z₂ d t
  have hrpow_deriv := hS_deriv.rpow_const (p := (1 : ℝ) / (m : ℝ) - 1) (Or.inl hS_pos.ne')
  have hterm_deriv (i : ι) :
      HasDerivAt (fun s ↦ smoothLpGrad m δ (z₂ + s • d) i * v i)
        ((((2 * m - 1 : ℕ) : ℝ) * u i ^ (2 * m - 2) * d i *
            smoothLpSum m δ u ^ ((1 : ℝ) / (m : ℝ) - 1) +
          u i ^ (2 * m - 1) *
            ((∑ j : ι, (2 * (m : ℝ)) * u j ^ (2 * m - 1) * d j) *
              ((1 : ℝ) / (m : ℝ) - 1) *
              smoothLpSum m δ u ^ ((1 : ℝ) / (m : ℝ) - 1 - 1))) * v i) t := by
    have hpow : HasDerivAt (fun s ↦ (z₂ i + s * d i) ^ (2 * m - 1))
        (((2 * m - 1 : ℕ) : ℝ) * u i ^ (2 * m - 2) * d i) t := by
      have hp := hasDerivAt_affine_pow (z₂ i) (d i) (2 * m - 1) t
      have hsub : 2 * m - 1 - 1 = 2 * m - 2 := by omega
      rw [hsub] at hp
      simpa [u] using hp
    exact (hpow.mul hrpow_deriv).mul_const (v i)
  refine ⟨_, HasDerivAt.fun_sum fun i _ ↦ hterm_deriv i, ?_⟩
  have hnat1 : ((2 * m - 1 : ℕ) : ℝ) = 2 * (m : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ 2 * m)]; push_cast; rfl
  set T1 : ℝ := (2 * (m : ℝ) - 1) * smoothLpSum m δ u ^ ((1 : ℝ) / (m : ℝ) - 1) *
    ∑ i : ι, u i ^ (2 * m - 2) * (d i * v i)
  set gd : ℝ := ∑ j : ι, smoothLpGrad m δ u j * d j
  set gv : ℝ := ∑ i : ι, smoothLpGrad m δ u i * v i
  set T2 : ℝ := (2 * (m : ℝ) - 2) * smoothLpSum m δ u ^ (-(1 : ℝ) / (m : ℝ)) * gd * gv
  have hsum_eq : (∑ i : ι, (((2 * m - 1 : ℕ) : ℝ) * u i ^ (2 * m - 2) * d i *
        smoothLpSum m δ u ^ ((1 : ℝ) / (m : ℝ) - 1) +
      u i ^ (2 * m - 1) *
        ((∑ j : ι, (2 * (m : ℝ)) * u j ^ (2 * m - 1) * d j) *
          ((1 : ℝ) / (m : ℝ) - 1) *
          smoothLpSum m δ u ^ ((1 : ℝ) / (m : ℝ) - 1 - 1))) * v i) = T1 - T2 := by
    simp_rw [add_mul, hnat1]
    rw [sum_add_distrib]
    have heq1 : (∑ i : ι, (2 * (m : ℝ) - 1) * u i ^ (2 * m - 2) * d i *
        smoothLpSum m δ u ^ ((1 : ℝ) / (m : ℝ) - 1) * v i) = T1 := by
      dsimp [T1]; rw [mul_sum]; refine sum_congr rfl fun i _ ↦ by ring
    have hexp_split : smoothLpSum m δ u ^ ((1 : ℝ) / (m : ℝ) - 1 - 1) =
        smoothLpSum m δ u ^ (-(1 : ℝ) / (m : ℝ)) *
          smoothLpSum m δ u ^ ((1 : ℝ) / (m : ℝ) - 1) *
          smoothLpSum m δ u ^ ((1 : ℝ) / (m : ℝ) - 1) := by
      rw [← Real.rpow_add hS_pos, ← Real.rpow_add hS_pos]
      congr 1; ring
    have hcoeff : (2 * (m : ℝ)) * ((1 : ℝ) / (m : ℝ) - 1) = -(2 * (m : ℝ) - 2) := by
      field_simp [hm0]; ring
    have heq2 : (∑ i : ι, u i ^ (2 * m - 1) *
        ((∑ j : ι, (2 * (m : ℝ)) * u j ^ (2 * m - 1) * d j) *
          ((1 : ℝ) / (m : ℝ) - 1) *
          smoothLpSum m δ u ^ ((1 : ℝ) / (m : ℝ) - 1 - 1)) * v i) = -T2 := by
      have hgd_pull : (∑ j : ι, (2 * (m : ℝ)) * u j ^ (2 * m - 1) * d j) *
          smoothLpSum m δ u ^ ((1 : ℝ) / (m : ℝ) - 1) = (2 * (m : ℝ)) * gd := by
        dsimp [gd, smoothLpGrad]; rw [sum_mul, mul_sum]
        exact sum_congr rfl fun j _ ↦ by ring
      dsimp [T2, gv, smoothLpGrad]
      calc (∑ i : ι, u i ^ (2 * m - 1) *
            ((∑ j : ι, (2 * (m : ℝ)) * u j ^ (2 * m - 1) * d j) *
              ((1 : ℝ) / (m : ℝ) - 1) *
              smoothLpSum m δ u ^ ((1 : ℝ) / (m : ℝ) - 1 - 1)) * v i)
          = ∑ i : ι, (((1 : ℝ) / (m : ℝ) - 1) *
              smoothLpSum m δ u ^ (-(1 : ℝ) / (m : ℝ)) *
              ((∑ j : ι, (2 * (m : ℝ)) * u j ^ (2 * m - 1) * d j) *
                smoothLpSum m δ u ^ ((1 : ℝ) / (m : ℝ) - 1))) *
              (u i ^ (2 * m - 1) *
                smoothLpSum m δ u ^ ((1 : ℝ) / (m : ℝ) - 1) * v i) := by
            refine sum_congr rfl fun i _ ↦ ?_
            rw [hexp_split]; ring
        _ = (((1 : ℝ) / (m : ℝ) - 1) * smoothLpSum m δ u ^ (-(1 : ℝ) / (m : ℝ)) *
              ((2 * (m : ℝ)) * gd)) *
            ∑ i : ι, u i ^ (2 * m - 1) *
              smoothLpSum m δ u ^ ((1 : ℝ) / (m : ℝ) - 1) * v i := by
            rw [hgd_pull, ← mul_sum]
        _ = -((2 * (m : ℝ) - 2) * smoothLpSum m δ u ^ (-(1 : ℝ) / (m : ℝ)) * gd *
            ∑ i : ι, u i ^ (2 * m - 1) *
              smoothLpSum m δ u ^ ((1 : ℝ) / (m : ℝ) - 1) * v i) := by
            linear_combination
              (smoothLpSum m δ u ^ (-(1 : ℝ) / (m : ℝ)) * gd *
                ∑ i : ι, u i ^ (2 * m - 1) *
                  smoothLpSum m δ u ^ ((1 : ℝ) / (m : ℝ) - 1) * v i) * hcoeff
    rw [heq1, heq2, sub_eq_add_neg]
  rw [hsum_eq]
  have hT1 : |T1| ≤ (2 * (m : ℝ) - 1) *
      (Fintype.card ι : ℝ) ^ ((1 : ℝ) / (m : ℝ)) * ‖d‖ := by
    dsimp [T1]
    rw [abs_mul, abs_of_nonneg (mul_nonneg (by linarith) (by positivity))]
    calc (2 * (m : ℝ) - 1) * smoothLpSum m δ u ^ ((1 : ℝ) / (m : ℝ) - 1) *
          |∑ i : ι, u i ^ (2 * m - 2) * (d i * v i)|
        ≤ (2 * (m : ℝ) - 1) * smoothLpSum m δ u ^ ((1 : ℝ) / (m : ℝ) - 1) *
            (smoothLpSum m δ u ^ (1 - (1 : ℝ) / (m : ℝ)) *
              (Fintype.card ι : ℝ) ^ ((1 : ℝ) / (m : ℝ)) * ‖d‖ * ‖v‖) :=
          mul_le_mul_of_nonneg_left (sum_pow_two_sub_two_mul_le hm hδ u d v)
            (mul_nonneg (by linarith) (by positivity))
      _ = (2 * (m : ℝ) - 1) *
            (smoothLpSum m δ u ^ ((1 : ℝ) / (m : ℝ) - 1) *
              smoothLpSum m δ u ^ (1 - (1 : ℝ) / (m : ℝ))) *
            (Fintype.card ι : ℝ) ^ ((1 : ℝ) / (m : ℝ)) * ‖d‖ * ‖v‖ := by ring
      _ = (2 * (m : ℝ) - 1) * (Fintype.card ι : ℝ) ^ ((1 : ℝ) / (m : ℝ)) * ‖d‖ * ‖v‖ := by
          rw [← Real.rpow_add hS_pos, show (1 : ℝ) / (m : ℝ) - 1 + (1 - (1 : ℝ) / (m : ℝ)) = 0
            by ring, Real.rpow_zero, mul_one]
      _ ≤ (2 * (m : ℝ) - 1) * (Fintype.card ι : ℝ) ^ ((1 : ℝ) / (m : ℝ)) * ‖d‖ :=
          mul_le_of_le_one_right
            (mul_nonneg (mul_nonneg (by linarith) (by positivity)) (norm_nonneg d)) hv_norm
  have hT2 : |T2| ≤ (2 * (m : ℝ) - 2) *
      (Fintype.card ι : ℝ) ^ ((1 : ℝ) / (m : ℝ)) * ‖d‖ := by
    have hgd : |gd| ≤ (Fintype.card ι : ℝ) ^ (1 / (2 * (m : ℝ))) *
        √(2 * smoothLpPotential m δ u) * ‖d‖ :=
      (abs_sum_le_sum_abs _ _).trans
        ((sum_congr rfl fun j _ ↦ abs_mul _ _).trans_le
          (sum_abs_smoothLpGrad_mul_le hm hδ u d))
    have hgv : |gv| ≤ (Fintype.card ι : ℝ) ^ (1 / (2 * (m : ℝ))) *
        √(2 * smoothLpPotential m δ u) * 1 :=
      (abs_sum_le_sum_abs _ _).trans
        ((sum_congr rfl fun i _ ↦ abs_mul _ _).trans_le
          ((sum_abs_smoothLpGrad_mul_le hm hδ u v).trans
            (mul_le_mul_of_nonneg_left hv_norm (by positivity))))
    have hsq : √(2 * smoothLpPotential m δ u) * √(2 * smoothLpPotential m δ u) =
        smoothLpSum m δ u ^ ((1 : ℝ) / (m : ℝ)) := by
      rw [Real.mul_self_sqrt (mul_nonneg (by norm_num) (smoothLpPotential_nonneg hm hδ u))]
      change 2 * ((1 / 2 : ℝ) * smoothLpSum m δ u ^ ((1 : ℝ) / (m : ℝ))) = _; ring
    have hcard_sq : (Fintype.card ι : ℝ) ^ (1 / (2 * (m : ℝ))) *
        (Fintype.card ι : ℝ) ^ (1 / (2 * (m : ℝ))) =
        (Fintype.card ι : ℝ) ^ ((1 : ℝ) / (m : ℝ)) := by
      have hcpos : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
      rw [← Real.rpow_add hcpos]; congr 1; ring
    have hc2 : 0 ≤ (2 * (m : ℝ) - 2) * smoothLpSum m δ u ^ (-(1 : ℝ) / (m : ℝ)) :=
      mul_nonneg (by linarith) (by positivity)
    dsimp [T2]
    rw [abs_mul, abs_mul, abs_of_nonneg hc2]
    calc (2 * (m : ℝ) - 2) * smoothLpSum m δ u ^ (-(1 : ℝ) / (m : ℝ)) * |gd| * |gv|
        ≤ (2 * (m : ℝ) - 2) * smoothLpSum m δ u ^ (-(1 : ℝ) / (m : ℝ)) *
            ((Fintype.card ι : ℝ) ^ (1 / (2 * (m : ℝ))) * √(2 * smoothLpPotential m δ u) * ‖d‖) *
            ((Fintype.card ι : ℝ) ^ (1 / (2 * (m : ℝ))) * √(2 * smoothLpPotential m δ u) * 1) := by
          exact mul_le_mul (mul_le_mul_of_nonneg_left hgd hc2) hgv (abs_nonneg _) (by positivity)
      _ = (2 * (m : ℝ) - 2) *
            (smoothLpSum m δ u ^ (-(1 : ℝ) / (m : ℝ)) *
              (√(2 * smoothLpPotential m δ u) * √(2 * smoothLpPotential m δ u))) *
            ((Fintype.card ι : ℝ) ^ (1 / (2 * (m : ℝ))) *
              (Fintype.card ι : ℝ) ^ (1 / (2 * (m : ℝ)))) * ‖d‖ := by ring
      _ = (2 * (m : ℝ) - 2) * (Fintype.card ι : ℝ) ^ ((1 : ℝ) / (m : ℝ)) * ‖d‖ := by
          rw [hsq, hcard_sq, ← Real.rpow_add hS_pos,
            show -(1 : ℝ) / (m : ℝ) + (1 : ℝ) / (m : ℝ) = 0 by ring, Real.rpow_zero, mul_one]
  calc |T1 - T2|
      ≤ |T1| + |T2| := abs_sub T1 T2
    _ ≤ ((2 * (m : ℝ) - 1) + (2 * (m : ℝ) - 2)) *
          (Fintype.card ι : ℝ) ^ ((1 : ℝ) / (m : ℝ)) * ‖d‖ := by linarith
    _ ≤ (4 * (m : ℝ)) * (Fintype.card ι : ℝ) ^ ((1 : ℝ) / (m : ℝ)) * ‖d‖ :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (by linarith) (by positivity)) (norm_nonneg d)

/-- Dual $\ell_1$ Lipschitz continuity of `smoothLpGrad`:
$\|\nabla \Phi_{m,\delta}(z_1) - \nabla \Phi_{m,\delta}(z_2)\|_1 \le
4m |\iota|^{1/m} \|z_1 - z_2\|_\infty$. -/
theorem sum_abs_smoothLpGrad_sub_le {m : ℕ} (hm : 1 ≤ m) {δ : ℝ} (hδ : 0 < δ)
    (z₁ z₂ : ι → ℝ) :
    ∑ i : ι, |smoothLpGrad m δ z₁ i - smoothLpGrad m δ z₂ i| ≤
      (4 * (m : ℝ)) * (Fintype.card ι : ℝ) ^ ((1 : ℝ) / (m : ℝ)) * ‖z₁ - z₂‖ := by
  classical
  set d : ι → ℝ := z₁ - z₂
  let v : ι → ℝ := fun i ↦ if 0 ≤ smoothLpGrad m δ z₁ i - smoothLpGrad m δ z₂ i then 1 else -1
  have hv_norm : ‖v‖ ≤ 1 := (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i ↦ by
    dsimp [v]; split_ifs <;> simp
  let h : ℝ → ℝ := fun t ↦ ∑ i : ι, smoothLpGrad m δ (z₂ + t • d) i * v i
  let L_m : ℝ := (4 * (m : ℝ)) * (Fintype.card ι : ℝ) ^ ((1 : ℝ) / (m : ℝ))
  choose h' hh' hbd using fun t ↦ hasDerivAt_smoothLpGrad_pairing hm hδ z₂ d v hv_norm t
  have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (s := Set.univ) (f := h) (f' := h') (C := L_m * ‖d‖)
    (fun t _ ↦ (hh' t).hasDerivWithinAt) (fun t _ ↦ by simpa [Real.norm_eq_abs, L_m] using hbd t)
    convex_univ (Set.mem_univ (0 : ℝ)) (Set.mem_univ (1 : ℝ))
  have hh10 : h 1 - h 0 = ∑ i : ι, |smoothLpGrad m δ z₁ i - smoothLpGrad m δ z₂ i| := by
    have hz1 : z₂ + (1 : ℝ) • d = z₁ := by simp [d]
    have hz0 : z₂ + (0 : ℝ) • d = z₂ := by simp
    dsimp [h]
    rw [hz1, hz0, ← sum_sub_distrib]
    refine sum_congr rfl fun i _ ↦ ?_
    rw [← sub_mul]
    dsimp [v]
    split_ifs with hpos
    · rw [abs_of_nonneg hpos, mul_one]
    · rw [abs_of_neg (not_le.mp hpos)]; ring
  rw [hh10, Real.norm_eq_abs, Real.norm_eq_abs] at hmvt
  have h1 : |(1 : ℝ) - 0| = 1 := by norm_num
  rw [h1, mul_one] at hmvt
  exact (le_abs_self _).trans hmvt

/-- Quadratic Taylor upper bound for `smoothLpPotential`:
$\Phi_{m,\delta}(z + w) \le \Phi_{m,\delta}(z) + \langle \nabla \Phi_{m,\delta}(z), w \rangle +
\frac{4m |\iota|^{1/m}}{2} \|w\|_\infty^2$. -/
theorem smoothLpPotential_add_le {m : ℕ} (hm : 1 ≤ m) {δ : ℝ} (hδ : 0 < δ) (z w : ι → ℝ) :
    smoothLpPotential m δ (z + w) ≤
      smoothLpPotential m δ z + ∑ i : ι, smoothLpGrad m δ z i * w i +
        ((4 * (m : ℝ)) * (Fintype.card ι : ℝ) ^ ((1 : ℝ) / (m : ℝ)) / 2) * ‖w‖ ^ 2 := by
  let L_m : ℝ := (4 * (m : ℝ)) * (Fintype.card ι : ℝ) ^ ((1 : ℝ) / (m : ℝ))
  let q : ℝ → ℝ := fun t ↦ smoothLpPotential m δ (z + t • w) - smoothLpPotential m δ z -
    t * (∑ i : ι, smoothLpGrad m δ z i * w i) - (L_m / 2) * ‖w‖ ^ 2 * t ^ 2
  let q' : ℝ → ℝ := fun t ↦ (∑ i : ι, smoothLpGrad m δ (z + t • w) i * w i) -
    (∑ i : ι, smoothLpGrad m δ z i * w i) - L_m * ‖w‖ ^ 2 * t
  have hq_deriv (t : ℝ) : HasDerivAt q (q' t) t := by
    have hg := hasDerivAt_smoothLpPotential_line hm hδ z w t
    have hlin : HasDerivAt (fun s ↦ s * ∑ i : ι, smoothLpGrad m δ z i * w i)
        (∑ i : ι, smoothLpGrad m δ z i * w i) t := by
      simpa using (hasDerivAt_id t).mul_const (∑ i : ι, smoothLpGrad m δ z i * w i)
    have hquad : HasDerivAt (fun s ↦ (L_m / 2) * ‖w‖ ^ 2 * s ^ 2) (L_m * ‖w‖ ^ 2 * t) t := by
      have hp := (hasDerivAt_pow 2 t).const_mul ((L_m / 2) * ‖w‖ ^ 2)
      convert hp using 1; norm_num; ring
    exact ((hg.sub_const (smoothLpPotential m δ z)).sub hlin).sub hquad
  have hanti : AntitoneOn q (Set.Icc 0 1) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 1)
      (fun t _ ↦ (hq_deriv t).continuousAt.continuousWithinAt)
      (fun t _ ↦ (hq_deriv t).hasDerivWithinAt) fun t ht ↦ ?_
    rw [interior_Icc] at ht
    have ht_nn : 0 ≤ t := ht.1.le
    have hdiff : (∑ i : ι, smoothLpGrad m δ (z + t • w) i * w i) -
        (∑ i : ι, smoothLpGrad m δ z i * w i) ≤ L_m * ‖w‖ ^ 2 * t := by
      rw [← sum_sub_distrib]
      calc ∑ i : ι, (smoothLpGrad m δ (z + t • w) i * w i - smoothLpGrad m δ z i * w i)
          = ∑ i : ι, (smoothLpGrad m δ (z + t • w) i - smoothLpGrad m δ z i) * w i :=
            sum_congr rfl fun _ _ ↦ (sub_mul ..).symm
        _ ≤ ∑ i : ι, |smoothLpGrad m δ (z + t • w) i - smoothLpGrad m δ z i| * ‖w‖ := by
            refine sum_le_sum fun i _ ↦ ?_
            calc (smoothLpGrad m δ (z + t • w) i - smoothLpGrad m δ z i) * w i
                ≤ |(smoothLpGrad m δ (z + t • w) i - smoothLpGrad m δ z i) * w i| := le_abs_self _
              _ = |smoothLpGrad m δ (z + t • w) i - smoothLpGrad m δ z i| * |w i| := abs_mul _ _
              _ ≤ |smoothLpGrad m δ (z + t • w) i - smoothLpGrad m δ z i| * ‖w‖ :=
                mul_le_mul_of_nonneg_left (norm_le_pi_norm w i) (abs_nonneg _)
        _ = (∑ i : ι, |smoothLpGrad m δ (z + t • w) i - smoothLpGrad m δ z i|) * ‖w‖ :=
            (sum_mul ..).symm
        _ ≤ (L_m * ‖(z + t • w) - z‖) * ‖w‖ :=
            mul_le_mul_of_nonneg_right (sum_abs_smoothLpGrad_sub_le hm hδ (z + t • w) z)
              (norm_nonneg w)
        _ = L_m * ‖w‖ ^ 2 * t := by
            rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht_nn]; ring
    dsimp [q']; linarith
  have h10 := hanti (Set.left_mem_Icc.mpr zero_le_one)
    (Set.right_mem_Icc.mpr zero_le_one) zero_le_one
  dsimp [q] at h10
  simp only [one_smul, zero_smul, add_zero, one_mul, zero_mul, sub_zero, one_pow] at h10
  linarith

end SmoothLpLyapunov

end ProbabilityTheory
