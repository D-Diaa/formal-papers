module

public import PaperLib.NumericalAnalysis.Approximation.ChebyshevL2

import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.RootsExtrema
import Mathlib.NumberTheory.Harmonic.Bounds

/-!
# First-Kind Chebyshev-Zero Lebesgue Constants

This module develops the closed trigonometric formula for the nodal Lagrange cardinal basis at the
$(n + 1)$ first-kind Chebyshev zeros `Polynomial.Chebyshev.chebyshevZeroNode n` on $[-1, 1]$,
computes the exact endpoint Lebesgue value $\mu_{n+1} = \lambda_n^{\mathrm{Cheb}}(1)$, establishes
two-sided logarithmic bounds on $\mu_q$ and on the Lebesgue constant $\Lambda_n^{\mathrm{Cheb}}$,
and deduces unbounded operator-norm divergence $\|L_n^{\mathrm{Cheb}}\| \to +\infty$.

## Main declarations

* `Polynomial.Chebyshev.mul_eval_basis_chebyshevZero_cos`: closed trigonometric formula for the
  first-kind Chebyshev-zero Lagrange cardinal basis.
* `Polynomial.Chebyshev.chebyshevZeroEndpoint`,
  `Polynomial.Chebyshev.lebesgueFunction_chebyshevZero_one_eq_endpoint`,
  `Polynomial.Chebyshev.chebyshevZeroEndpoint_le_lebesgueConstant`,
  `Polynomial.Chebyshev.two_div_pi_log_sub_le_chebyshevZeroEndpoint`,
  `Polynomial.Chebyshev.chebyshevZeroEndpoint_le_two_div_pi_log_add`: the endpoint Lebesgue value
  $\mu_q = \frac{1}{q} \sum_{j=0}^{q-1} \cot\frac{(2j+1)\pi}{4q}$, its exact equality with
  $\lambda_n^{\mathrm{Cheb}}(1)$, and two-sided $\frac{2}{\pi} \log q + O(1)$ bounds.
* `Polynomial.Chebyshev.lebesgueConstant_chebyshevZero_le_two_pi_add`,
  `Polynomial.Chebyshev.exists_lebesgueConstant_chebyshevZeroNode_le`,
  `Polynomial.Chebyshev.exists_norm_chebyshevZeroProjector_le`,
  `Polynomial.Chebyshev.tendsto_norm_chebyshevZero_atTop`: $O(\log(n + 1))$ upper and
  $\frac{2}{\pi}\log(n + 1) - \frac{\pi}{4}$ lower bounds on $\Lambda_n^{\mathrm{Cheb}}$ and norm
  divergence $\|L_n^{\mathrm{Cheb}}\| \to +\infty$.
-/

@[expose] public section

open Filter Set Topology
open scoped Polynomial Real

namespace Polynomial.Chebyshev

/-! ### Closed trigonometric basis formula and endpoint Lebesgue constant -/

private noncomputable def zeroAngle (q j : ℕ) : ℝ :=
  ((2 * (j : ℝ) + 1) * Real.pi) / (2 * (q : ℝ))

private lemma zeroAngle_mem_Ioo {n : ℕ} (j : Fin (n + 1)) :
    zeroAngle (n + 1) j ∈ Set.Ioo 0 Real.pi := by
  have hq : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  refine ⟨by dsimp [zeroAngle]; positivity, ?_⟩
  dsimp [zeroAngle]
  rw [div_lt_iff₀ (by positivity)]
  have hj : (j : ℝ) ≤ n := Nat.cast_le.mpr (Nat.lt_succ_iff.mp j.isLt)
  push_cast
  nlinarith [Real.pi_pos]

private lemma chebyshevZeroNode_eq_cos_zeroAngle (n : ℕ) (j : Fin (n + 1)) :
    chebyshevZeroNode n j = Real.cos (zeroAngle (n + 1) j) := by
  rw [chebyshevZeroNode_def, zeroAngle]
  push_cast
  rfl

/-- Closed trigonometric identity for the first-kind Chebyshev-zero Lagrange basis polynomials:
`(cos θ - x_j) * ℓ_j(cos θ) = ((-1)^j * sin θ_j * cos((n + 1) θ)) / (n + 1)`, where
`θ_j = (2j + 1)π / (2(n + 1))`. -/
theorem mul_eval_basis_chebyshevZero_cos (n : ℕ) (j : Fin (n + 1)) (θ : ℝ) :
    (Real.cos θ - chebyshevZeroNode n j) *
        (Lagrange.basis Finset.univ (chebyshevZeroNode n) j).eval (Real.cos θ) =
      ((-1 : ℝ) ^ j.1 *
        Real.sin (((2 * (j : ℕ) + 1 : ℝ) * Real.pi) / (2 * (n + 1 : ℝ))) *
        Real.cos (((n + 1 : ℕ) : ℝ) * θ)) / (n + 1 : ℝ) := by
  have hq_pos : (0 : ℝ) < (n + 1 : ℝ) := by positivity
  set P : ℝ[X] := T ℝ ((n : ℤ) + 1)
  have hP_cos : ∀ φ : ℝ, P.eval (Real.cos φ) = Real.cos (((n + 1 : ℕ) : ℝ) * φ) := fun φ ↦ by
    dsimp only [P]
    rw [T_real_cos]
    push_cast
    rfl
  have hP_node : ∀ i : Fin (n + 1), P.eval (chebyshevZeroNode n i) = 0 := fun i ↦ by
    simp [P]
  set Q : ℝ[X] := P /ₘ (Polynomial.X - Polynomial.C (chebyshevZeroNode n j))
  have hPQ : (Polynomial.X - Polynomial.C (chebyshevZeroNode n j)) * Q = P :=
    Polynomial.mul_divByMonic_eq_iff_isRoot.mpr (hP_node j)
  have hP_deg : P.natDegree ≤ n + 1 := by
    dsimp only [P]
    rw [show ((n : ℤ) + 1) = ((n + 1 : ℕ) : ℤ) by omega, natDegree_T, Int.natAbs_natCast]
  have hQ_deg : Q.natDegree ≤ n := by
    by_cases hQ0 : Q = 0
    · simp [hQ0]
    · have hm := Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero (chebyshevZeroNode n j)) hQ0
      rw [hPQ, Polynomial.natDegree_X_sub_C] at hm
      omega
  set θj : ℝ := zeroAngle (n + 1) j
  have hθj_mem := zeroAngle_mem_Ioo j
  have hsin_pos : 0 < Real.sin θj := Real.sin_pos_of_pos_of_lt_pi hθj_mem.1 hθj_mem.2
  have hQ_val : Q.eval (chebyshevZeroNode n j) =
      (-1 : ℝ) ^ j.1 * (n + 1 : ℝ) / Real.sin θj := by
    have hQP : Q.eval (chebyshevZeroNode n j) = P.derivative.eval (chebyshevZeroNode n j) := by
      rw [show P.derivative = Q + (Polynomial.X - Polynomial.C (chebyshevZeroNode n j)) *
        Q.derivative by rw [← hPQ, Polynomial.derivative_mul, Polynomial.derivative_sub,
          Polynomial.derivative_X, Polynomial.derivative_C, sub_zero, one_mul]]
      simp
    rw [hQP, chebyshevZeroNode_eq_cos_zeroAngle]
    have hdP : P.derivative = (((n : ℤ) + 1 : ℤ) : ℝ[X]) * U ℝ (n : ℤ) := by
      dsimp only [P]
      rw [T_derivative_eq_U, show ((n : ℤ) + 1 - 1) = (n : ℤ) by ring]
    have hmul : P.derivative.eval (Real.cos θj) * Real.sin θj =
        (-1 : ℝ) ^ j.1 * (n + 1 : ℝ) := by
      rw [hdP, Polynomial.eval_mul, Polynomial.eval_intCast, mul_assoc, U_real_cos]
      have hang : ((n : ℤ) + 1 : ℝ) * θj = ((j : ℤ) : ℝ) * Real.pi + Real.pi / 2 := by
        dsimp only [θj, zeroAngle]
        push_cast
        field_simp [hq_pos.ne']
      rw [hang, Real.sin_add_pi_div_two, Real.cos_int_mul_pi, zpow_natCast]
      push_cast
      ring
    exact eq_div_of_mul_eq hsin_pos.ne' hmul
  set s : ℝ := (-1 : ℝ) ^ j.1 * Real.sin θj / (n + 1 : ℝ)
  have hQ_basis : s • Q = Lagrange.basis Finset.univ (chebyshevZeroNode n) j := by
    have hinj := (injective_chebyshevZeroNode n).injOn
      (s := (Finset.univ : Finset (Fin (n + 1))))
    have hd1 : (s • Q).degree < ↑(Finset.univ : Finset (Fin (n + 1))).card := by
      rw [Finset.card_univ, Fintype.card_fin]
      exact (Polynomial.degree_smul_le s Q).trans_lt
        (Polynomial.degree_le_natDegree.trans_lt (Nat.cast_lt.mpr (Nat.lt_succ_of_le hQ_deg)))
    have hd2 : (Lagrange.basis Finset.univ (chebyshevZeroNode n) j).degree <
        ↑(Finset.univ : Finset (Fin (n + 1))).card := by
      refine Polynomial.degree_le_natDegree.trans_lt (Nat.cast_lt.mpr ?_)
      rw [Lagrange.natDegree_basis hinj (Finset.mem_univ j), Finset.card_univ, Fintype.card_fin]
      omega
    refine Polynomial.eq_of_degrees_lt_of_eval_index_eq Finset.univ hinj hd1 hd2 fun i _ ↦ ?_
    rw [Polynomial.eval_smul, smul_eq_mul]
    by_cases hij : i = j
    · subst hij
      rw [Lagrange.eval_basis_self hinj (Finset.mem_univ i), hQ_val]
      dsimp only [s]
      field_simp [hq_pos.ne', hsin_pos.ne']
      rw [← pow_mul, mul_comm, pow_mul]
      norm_num
    · rw [Lagrange.eval_basis_of_ne (Ne.symm hij) (Finset.mem_univ i)]
      have hev := congr_arg (Polynomial.eval (chebyshevZeroNode n i)) hPQ
      simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X,
        Polynomial.eval_C, hP_node i] at hev
      rw [(mul_eq_zero.mp hev).resolve_left
        (sub_ne_zero.mpr ((injective_chebyshevZeroNode n).ne hij)), mul_zero]
  have hevPQ := congr_arg (Polynomial.eval (Real.cos θ)) hPQ
  simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
    hP_cos] at hevPQ
  rw [← hQ_basis, Polynomial.eval_smul, smul_eq_mul,
    show (Real.cos θ - chebyshevZeroNode n j) * (s * Q.eval (Real.cos θ)) =
      s * ((Real.cos θ - chebyshevZeroNode n j) * Q.eval (Real.cos θ)) by ring, hevPQ]
  dsimp only [s, θj, zeroAngle]
  push_cast
  ring

/-- The endpoint Lebesgue value $\mu_q = \frac{1}{q} \sum_{j=0}^{q-1} \cot\frac{(2j+1)\pi}{4q}$
for the $q$-point first-kind Chebyshev zero grid (`0` when `q = 0`). -/
noncomputable def chebyshevZeroEndpoint (q : ℕ) : ℝ :=
  (q : ℝ)⁻¹ * ∑ j : Fin q,
    Real.cos (((2 * (j : ℕ) + 1 : ℝ) * Real.pi) / (4 * (q : ℝ))) /
      Real.sin (((2 * (j : ℕ) + 1 : ℝ) * Real.pi) / (4 * (q : ℝ)))

/-- Explicit trigonometric formula for `Polynomial.Chebyshev.chebyshevZeroEndpoint`. -/
theorem chebyshevZeroEndpoint_def (q : ℕ) :
    chebyshevZeroEndpoint q =
      (q : ℝ)⁻¹ * ∑ j : Fin q,
        Real.cos (((2 * (j : ℕ) + 1 : ℝ) * Real.pi) / (4 * (q : ℝ))) /
          Real.sin (((2 * (j : ℕ) + 1 : ℝ) * Real.pi) / (4 * (q : ℝ))) :=
  rfl

/-- At `q = 0`, `chebyshevZeroEndpoint 0 = 0`. -/
@[simp, grind =]
theorem chebyshevZeroEndpoint_zero : chebyshevZeroEndpoint 0 = 0 := by
  simp [chebyshevZeroEndpoint]

/-- At `q = 1`, `chebyshevZeroEndpoint 1 = 1`. -/
@[simp, grind =]
theorem chebyshevZeroEndpoint_one : chebyshevZeroEndpoint 1 = 1 := by
  simp [chebyshevZeroEndpoint, Real.cos_pi_div_four, Real.sin_pi_div_four]

/-- Cotangent form of `Polynomial.Chebyshev.chebyshevZeroEndpoint`. -/
theorem chebyshevZeroEndpoint_eq_sum_cot (q : ℕ) :
    chebyshevZeroEndpoint q =
      (q : ℝ)⁻¹ * ∑ j : Fin q,
        (Real.tan (((2 * (j : ℕ) + 1 : ℝ) * Real.pi) / (4 * (q : ℝ))))⁻¹ := by
  rw [chebyshevZeroEndpoint_def]
  refine congr_arg ((q : ℝ)⁻¹ * ·) (Finset.sum_congr rfl fun j _ ↦ ?_)
  rw [Real.tan_eq_sin_div_cos, inv_div]

/-- Exact value of the first-kind Chebyshev Lebesgue function at the right endpoint `x = 1`:
`lebesgueFunction (-1) 1 (chebyshevZeroNode n) 1 = chebyshevZeroEndpoint (n + 1)`. -/
theorem lebesgueFunction_chebyshevZero_one_eq_endpoint (n : ℕ) :
    Lagrange.lebesgueFunction (-1) 1 (chebyshevZeroNode n) ⟨1, by norm_num⟩ =
      chebyshevZeroEndpoint (n + 1) := by
  have hq_pos : (0 : ℝ) < (n + 1 : ℝ) := by positivity
  rw [Lagrange.lebesgueFunction_apply, chebyshevZeroEndpoint_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  set α : ℝ := ((2 * (j : ℕ) + 1 : ℝ) * Real.pi) / (4 * ((n + 1 : ℕ) : ℝ))
  have hα_pos : 0 < α := by dsimp [α]; positivity
  have hα_lt : α < Real.pi / 2 := by
    dsimp only [α]
    rw [div_lt_div_iff₀ (by positivity) two_pos]
    have hj : (j : ℝ) ≤ n := Nat.cast_le.mpr (Nat.lt_succ_iff.mp j.isLt)
    push_cast
    nlinarith [Real.pi_pos]
  have hsin_pos : 0 < Real.sin α := Real.sin_pos_of_pos_of_lt_pi hα_pos (by linarith [Real.pi_pos])
  have hcos_pos : 0 < Real.cos α := Real.cos_pos_of_mem_Ioo ⟨by linarith, hα_lt⟩
  have h2α : 2 * α = ((2 * (j : ℕ) + 1 : ℝ) * Real.pi) / (2 * (n + 1 : ℝ)) := by
    dsimp [α]
    push_cast
    field_simp [hq_pos.ne']
    ring
  have hid := mul_eval_basis_chebyshevZero_cos n j 0
  rw [Real.cos_zero, mul_zero, Real.cos_zero, mul_one, chebyshevZeroNode_def, ← h2α] at hid
  have hsub : 1 - Real.cos (2 * α) = 2 * Real.sin α ^ 2 := by
    rw [Real.cos_two_mul, show 1 - (2 * Real.cos α ^ 2 - 1) = 2 * (1 - Real.cos α ^ 2) by ring,
      ← Real.sin_sq_add_cos_sq α]
    ring
  have hsub_pos : 0 < 1 - Real.cos (2 * α) := by rw [hsub]; positivity
  have heval : (Lagrange.basis Finset.univ (chebyshevZeroNode n) j).eval 1 =
      (-1 : ℝ) ^ j.1 * (((n + 1 : ℝ))⁻¹ * (Real.cos α / Real.sin α)) := by
    apply mul_left_cancel₀ hsub_pos.ne'
    calc (1 - Real.cos (2 * α)) *
          (Lagrange.basis Finset.univ (chebyshevZeroNode n) j).eval 1
        = (-1 : ℝ) ^ j.1 * Real.sin (2 * α) / (n + 1 : ℝ) := hid
      _ = (2 * Real.sin α ^ 2) *
          ((-1 : ℝ) ^ j.1 * (((n + 1 : ℝ))⁻¹ * (Real.cos α / Real.sin α))) := by
          rw [Real.sin_two_mul]
          field_simp [hq_pos.ne', hsin_pos.ne']
      _ = (1 - Real.cos (2 * α)) *
          ((-1 : ℝ) ^ j.1 * (((n + 1 : ℝ))⁻¹ * (Real.cos α / Real.sin α))) := by rw [← hsub]
  rw [heval, abs_mul, abs_neg_one_pow, one_mul, abs_mul, abs_inv, abs_of_pos hq_pos,
    abs_div, abs_of_pos hcos_pos, abs_of_pos hsin_pos]
  push_cast
  ring

/-- The endpoint Lebesgue value bounds the full Chebyshev-zero Lebesgue constant from below. -/
theorem chebyshevZeroEndpoint_le_lebesgueConstant (n : ℕ) :
    chebyshevZeroEndpoint (n + 1) ≤ Lagrange.lebesgueConstant (-1) 1 (chebyshevZeroNode n) := by
  rw [← lebesgueFunction_chebyshevZero_one_eq_endpoint n, Lagrange.lebesgueConstant_def]
  simpa [Real.norm_eq_abs] using
    (le_abs_self _).trans
      (ContinuousMap.norm_coe_le_norm (Lagrange.lebesgueFunction (-1) 1 (chebyshevZeroNode n))
        ⟨1, by norm_num⟩)

private lemma one_sub_sq_div_two_le_cos {x : ℝ} (hx : 0 ≤ x) : 1 - x ^ 2 / 2 ≤ Real.cos x := by
  let φ : ℝ → ℝ := fun t ↦ Real.cos t - (1 - t ^ 2 / 2)
  have hderiv : ∀ t, HasDerivAt φ (t - Real.sin t) t := fun t ↦
    ((Real.hasDerivAt_cos t).sub
      ((hasDerivAt_const t (1 : ℝ)).sub ((hasDerivAt_pow 2 t).div_const 2))).congr_deriv
      (by norm_num; ring)
  have hmono : MonotoneOn φ (Set.Ici 0) := monotoneOn_of_deriv_nonneg (convex_Ici 0)
    (fun t _ ↦ (hderiv t).continuousAt.continuousWithinAt)
    (fun t _ ↦ (hderiv t).differentiableAt.differentiableWithinAt)
    fun t ht ↦ by
      rw [(hderiv t).deriv]
      have ht0 : 0 ≤ t := (interior_subset ht : t ∈ Set.Ici (0 : ℝ))
      exact sub_nonneg.mpr (Real.sin_le ht0)
  have h0 := hmono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hx) hx
  dsimp only [φ] at h0
  rw [Real.cos_zero] at h0
  linarith

private lemma x_sub_sin_le_cube_div_six {x : ℝ} (hx : 0 ≤ x) : x - Real.sin x ≤ x ^ 3 / 6 := by
  let φ : ℝ → ℝ := fun t ↦ t ^ 3 / 6 - (t - Real.sin t)
  have hderiv : ∀ t, HasDerivAt φ (t ^ 2 / 2 - (1 - Real.cos t)) t := fun t ↦
    (((hasDerivAt_pow 3 t).div_const 6).sub
      ((hasDerivAt_id t).sub (Real.hasDerivAt_sin t))).congr_deriv (by norm_num; ring)
  have hmono : MonotoneOn φ (Set.Ici 0) := monotoneOn_of_deriv_nonneg (convex_Ici 0)
    (fun t _ ↦ (hderiv t).continuousAt.continuousWithinAt)
    (fun t _ ↦ (hderiv t).differentiableAt.differentiableWithinAt)
    fun t ht ↦ by
      rw [(hderiv t).deriv]
      have ht0 : 0 ≤ t := (interior_subset ht : t ∈ Set.Ici (0 : ℝ))
      linarith [one_sub_sq_div_two_le_cos ht0]
  have h0 := hmono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hx) hx
  dsimp only [φ] at h0
  rw [Real.sin_zero] at h0
  linarith

private lemma sin_ge_sub_cube_div_six {x : ℝ} (hx : 0 ≤ x) : x - x ^ 3 / 6 ≤ Real.sin x := by
  linarith [x_sub_sin_le_cube_div_six hx]

/-- Logarithmic lower bound on the endpoint Lebesgue value:
for every $q \ge 1$, $\frac{2}{\pi} \log q - \frac{\pi}{4} \le \mu_q$. -/
theorem two_div_pi_log_sub_le_chebyshevZeroEndpoint {q : ℕ} (hq : 1 ≤ q) :
    (2 / Real.pi) * Real.log q - Real.pi / 4 ≤ chebyshevZeroEndpoint q := by
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
  have hterm : ∀ j : Fin q,
      (q : ℝ)⁻¹ * ((2 / Real.pi) * ((j : ℝ) + 1)⁻¹ * (q : ℝ) - Real.pi / 4) ≤
        (q : ℝ)⁻¹ * (Real.cos (((2 * (j : ℕ) + 1 : ℝ) * Real.pi) / (4 * (q : ℝ))) /
          Real.sin (((2 * (j : ℕ) + 1 : ℝ) * Real.pi) / (4 * (q : ℝ)))) := fun j ↦ by
    set α : ℝ := ((2 * (j : ℕ) + 1 : ℝ) * Real.pi) / (4 * (q : ℝ))
    have hα_pos : 0 < α := by dsimp [α]; positivity
    have hα_le : α ≤ Real.pi / 2 := by
      dsimp only [α]
      rw [div_le_div_iff₀ (by positivity) two_pos]
      have hj : (j : ℝ) + 1 ≤ (q : ℝ) := by exact_mod_cast j.isLt
      nlinarith [Real.pi_pos]
    have hsin_pos : 0 < Real.sin α :=
      Real.sin_pos_of_pos_of_lt_pi hα_pos (by linarith [Real.pi_pos])
    have hsin_le : Real.sin α ≤ α := Real.sin_le hα_pos.le
    have hcos_ge : 1 - α ^ 2 / 2 ≤ Real.cos α := one_sub_sq_div_two_le_cos hα_pos.le
    have hcos_nn : 0 ≤ Real.cos α := Real.cos_nonneg_of_mem_Icc ⟨by linarith, hα_le⟩
    have hcot_ge : α⁻¹ - α / 2 ≤ Real.cos α / Real.sin α := by
      rcases le_total 0 (1 - α ^ 2 / 2) with hnn | hneg
      · have h1 : (1 - α ^ 2 / 2) / α ≤ Real.cos α / Real.sin α := by gcongr
        have h2 : α⁻¹ - α / 2 = (1 - α ^ 2 / 2) / α := by field_simp [hα_pos.ne']
        linarith
      · have h2 : α⁻¹ - α / 2 ≤ 0 := by
          rw [sub_nonpos, inv_eq_one_div, div_le_div_iff₀ hα_pos two_pos]
          linarith
        exact h2.trans (div_nonneg hcos_nn hsin_pos.le)
    have ha_le : α / 2 ≤ Real.pi / 4 := by linarith
    have hmain : (2 / Real.pi) * ((j : ℝ) + 1)⁻¹ * (q : ℝ) ≤ α⁻¹ := by
      dsimp only [α]
      rw [inv_div]
      have h4 : (4 * (q : ℝ)) / ((2 * (j : ℝ) + 1) * Real.pi) =
          (2 / Real.pi) * (2 / (2 * (j : ℝ) + 1)) * (q : ℝ) := by
        field_simp [hq_pos.ne', Real.pi_ne_zero]
        norm_num
      rw [h4]
      gcongr
      rw [inv_eq_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
      linarith
    exact mul_le_mul_of_nonneg_left (by linarith) (inv_nonneg.mpr hq_pos.le)
  have hsum := Finset.sum_le_sum fun j (_ : j ∈ (Finset.univ : Finset (Fin q))) ↦ hterm j
  rw [← Finset.mul_sum, ← Finset.mul_sum, ← chebyshevZeroEndpoint_def] at hsum
  have hharm := log_add_one_le_harmonic q
  rw [harmonic_eq_sum_Icc, Rat.cast_sum] at hharm
  simp only [Rat.cast_inv, Rat.cast_natCast] at hharm
  have hbij : ∑ j : Fin q, ((j : ℝ) + 1)⁻¹ = ∑ m ∈ Finset.Icc 1 q, (m : ℝ)⁻¹ :=
    Finset.sum_nbij (fun j : Fin q ↦ j.1 + 1)
      (fun j _ ↦ Finset.mem_Icc.mpr ⟨Nat.succ_pos _, j.isLt⟩)
      (fun _ _ _ _ h ↦ Fin.ext (Nat.succ.inj h))
      (fun m hm ↦ by
        rw [Finset.mem_coe, Finset.mem_Icc] at hm
        exact ⟨⟨m - 1, by omega⟩, Finset.mem_coe.mpr (Finset.mem_univ _), by dsimp; omega⟩)
      (fun j _ ↦ by push_cast; rfl)
  have hsimp : (q : ℝ)⁻¹ * ∑ j : Fin q,
      ((2 / Real.pi) * ((j : ℝ) + 1)⁻¹ * (q : ℝ) - Real.pi / 4) =
      (2 / Real.pi) * ∑ m ∈ Finset.Icc 1 q, (m : ℝ)⁻¹ - Real.pi / 4 := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      ← Finset.sum_mul, ← Finset.mul_sum, hbij]
    field_simp [hq_pos.ne']
  have hlog : Real.log (q : ℝ) ≤ Real.log ((q + 1 : ℕ) : ℝ) :=
    Real.log_le_log hq_pos (by push_cast; linarith)
  have hmul : (2 / Real.pi) * Real.log (q : ℝ) ≤
      (2 / Real.pi) * ∑ m ∈ Finset.Icc 1 q, (m : ℝ)⁻¹ := by
    gcongr
    exact hlog.trans hharm
  linarith [hsimp ▸ hsum]

/-- Elementary upper bound $\cot x \le x^{-1} + 1$ for $0 < x \le \pi / 2$. -/
private lemma cot_le_inv_add_one {x : ℝ} (hx0 : 0 < x) (hxpi : x ≤ Real.pi / 2) :
    Real.cos x / Real.sin x ≤ x⁻¹ + 1 := by
  have hsin_pos : 0 < Real.sin x := Real.sin_pos_of_pos_of_lt_pi hx0 (by linarith [Real.pi_pos])
  have hcos_le : Real.cos x ≤ 1 := Real.cos_le_one x
  have hj := Real.mul_le_sin hx0.le hxpi
  have hcube := x_sub_sin_le_cube_div_six hx0.le
  have hdiff : (Real.sin x)⁻¹ - x⁻¹ ≤ 1 := by
    rw [inv_eq_one_div, inv_eq_one_div, div_sub_div _ _ hsin_pos.ne' hx0.ne',
      div_le_one (mul_pos hsin_pos hx0), mul_one, sub_le_iff_le_add]
    have hprod : (Real.pi / 12) * x ≤ 1 := by
      have hpi4 : Real.pi < 4 := Real.pi_lt_four
      nlinarith
    have hbd1 : x - Real.sin x ≤ (Real.pi / 12) * x * (x * Real.sin x) := by
      have h2pi : (2 / Real.pi) * x ^ 2 ≤ x * Real.sin x := by nlinarith
      calc x - Real.sin x ≤ x ^ 3 / 6 := hcube
        _ = (Real.pi / 12) * x * ((2 / Real.pi) * x ^ 2) := by field_simp [Real.pi_ne_zero]; ring
        _ ≤ (Real.pi / 12) * x * (x * Real.sin x) := by gcongr
    have hbd2 : (Real.pi / 12) * x * (x * Real.sin x) ≤ 1 * (x * Real.sin x) := by
      gcongr
    linarith
  have hdiv : Real.cos x / Real.sin x ≤ (Real.sin x)⁻¹ := by
    rw [div_eq_mul_inv]
    exact mul_le_of_le_one_left (inv_nonneg.mpr hsin_pos.le) hcos_le
  linarith

/-- Logarithmic upper bound on the endpoint Lebesgue value:
for every $q \ge 1$, $\mu_q \le \frac{2}{\pi} \log q + \frac{6}{\pi} + 1$. -/
theorem chebyshevZeroEndpoint_le_two_div_pi_log_add {q : ℕ} (hq : 1 ≤ q) :
    chebyshevZeroEndpoint q ≤ (2 / Real.pi) * Real.log q + 6 / Real.pi + 1 := by
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
  rw [chebyshevZeroEndpoint_def, Finset.mul_sum]
  have hterm : ∀ j : Fin q,
      (q : ℝ)⁻¹ * (Real.cos (((2 * (j : ℕ) + 1 : ℝ) * Real.pi) / (4 * (q : ℝ))) /
        Real.sin (((2 * (j : ℕ) + 1 : ℝ) * Real.pi) / (4 * (q : ℝ)))) ≤
      (4 / Real.pi) * ((2 * (j : ℝ) + 1)⁻¹) + (q : ℝ)⁻¹ := fun j ↦ by
    set α : ℝ := ((2 * (j : ℕ) + 1 : ℝ) * Real.pi) / (4 * (q : ℝ))
    have hα_pos : 0 < α := by dsimp [α]; positivity
    have hα_le : α ≤ Real.pi / 2 := by
      dsimp only [α]
      rw [div_le_div_iff₀ (by positivity) two_pos]
      have hj : (j : ℝ) + 1 ≤ (q : ℝ) := by exact_mod_cast j.isLt
      nlinarith [Real.pi_pos]
    have hcot := cot_le_inv_add_one hα_pos hα_le
    have hmul := mul_le_mul_of_nonneg_left hcot (inv_nonneg.mpr hq_pos.le)
    rw [mul_add, mul_one] at hmul
    refine hmul.trans_eq ?_
    dsimp only [α]
    rw [inv_div]
    field_simp [hq_pos.ne', Real.pi_ne_zero]
  have hsum : ∑ j : Fin q,
      (q : ℝ)⁻¹ * (Real.cos (((2 * (j : ℕ) + 1 : ℝ) * Real.pi) / (4 * (q : ℝ))) /
        Real.sin (((2 * (j : ℕ) + 1 : ℝ) * Real.pi) / (4 * (q : ℝ)))) ≤
      (4 / Real.pi) * ∑ j : Fin q, (2 * (j : ℝ) + 1)⁻¹ + 1 := by
    calc ∑ j : Fin q, _
        ≤ ∑ j : Fin q, ((4 / Real.pi) * (2 * (j : ℝ) + 1)⁻¹ + (q : ℝ)⁻¹) :=
          Finset.sum_le_sum fun j _ ↦ hterm j
      _ = (4 / Real.pi) * ∑ j : Fin q, (2 * (j : ℝ) + 1)⁻¹ + ∑ _j : Fin q, (q : ℝ)⁻¹ := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum]
      _ = (4 / Real.pi) * ∑ j : Fin q, (2 * (j : ℝ) + 1)⁻¹ + 1 := by
          simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin, hq_pos.ne']
  have hharm_sum : ∑ j : Fin q, (2 * (j : ℝ) + 1)⁻¹ ≤ (3 / 2 : ℝ) + (1 / 2 : ℝ) * Real.log q := by
    rw [Fin.sum_univ_eq_sum_range (fun j : ℕ ↦ (2 * (j : ℝ) + 1)⁻¹) q]
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hq)
    rw [Finset.sum_range_succ']
    simp only [Nat.cast_zero, mul_zero, zero_add, inv_one]
    have htail : ∑ k ∈ Finset.range m, (2 * ((k + 1 : ℕ) : ℝ) + 1)⁻¹ ≤
        (1 / 2 : ℝ) * ∑ k ∈ Finset.range m, ((k + 1 : ℕ) : ℝ)⁻¹ := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun k _ ↦ ?_
      rw [← inv_eq_one_div, ← mul_inv]
      gcongr
      push_cast
      linarith
    have hlog_m : ∑ k ∈ Finset.range m, ((k + 1 : ℕ) : ℝ)⁻¹ ≤
        1 + Real.log ((m + 1 : ℕ) : ℝ) := by
      have hb : ∑ k ∈ Finset.range m, ((k + 1 : ℕ) : ℝ)⁻¹ =
          ∑ r ∈ Finset.Icc 1 m, (r : ℝ)⁻¹ :=
        Finset.sum_nbij (fun k ↦ k + 1)
          (fun k hk ↦ by
            rw [Finset.mem_Icc]
            rw [Finset.mem_range] at hk
            exact ⟨Nat.succ_pos _, hk⟩)
          (fun _ _ _ _ h ↦ Nat.succ.inj h)
          (fun r hr ↦ by
            rw [Finset.mem_coe, Finset.mem_Icc] at hr
            refine ⟨r - 1, Finset.mem_coe.mpr (Finset.mem_range.mpr ?_), ?_⟩
            · omega
            · dsimp; omega)
          (fun _ _ ↦ rfl)
      have hh := harmonic_le_one_add_log m
      rw [harmonic_eq_sum_Icc, Rat.cast_sum] at hh
      simp only [Rat.cast_inv, Rat.cast_natCast] at hh
      rcases eq_or_ne m 0 with rfl | hm0
      · simp
      · have hlog_le : Real.log (m : ℝ) ≤ Real.log ((m + 1 : ℕ) : ℝ) :=
          Real.log_le_log (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm0))
            (by exact_mod_cast Nat.le_succ m)
        linarith
    linarith
  have h4pi : (4 / Real.pi) * ((3 / 2 : ℝ) + (1 / 2 : ℝ) * Real.log (q : ℝ)) =
      (2 / Real.pi) * Real.log (q : ℝ) + 6 / Real.pi := by ring
  linarith [show (4 / Real.pi) * ∑ j : Fin q, (2 * (j : ℝ) + 1)⁻¹ ≤
      (4 / Real.pi) * ((3 / 2 : ℝ) + (1 / 2 : ℝ) * Real.log (q : ℝ)) by gcongr]

/-! ### Logarithmic upper and lower bounds on the Chebyshev-zero Lebesgue constant -/

private lemma jordan_abs_sin_half_sub {θ φ : ℝ} (hθ : θ ∈ Set.Icc 0 Real.pi)
    (hφ : φ ∈ Set.Icc 0 Real.pi) : |θ - φ| / Real.pi ≤ |Real.sin ((θ - φ) / 2)| := by
  have hhalf : |θ - φ| / 2 ≤ Real.pi / 2 := by
    have : |θ - φ| ≤ Real.pi := abs_le.mpr ⟨by linarith [hθ.1, hφ.2], by linarith [hθ.2, hφ.1]⟩
    linarith
  have hj := Real.mul_le_sin (x := |θ - φ| / 2) (by positivity) hhalf
  have habs : Real.sin (|θ - φ| / 2) = |Real.sin ((θ - φ) / 2)| := by
    rcases le_or_gt 0 (θ - φ) with h0 | h0
    · rw [abs_of_nonneg h0, abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith)
        (by rw [abs_of_nonneg h0] at hhalf; linarith))]
    · rw [abs_of_neg h0, neg_div, Real.sin_neg, abs_of_nonpos (neg_nonneg.mp (by
        rw [← Real.sin_neg]; exact Real.sin_nonneg_of_nonneg_of_le_pi (by linarith)
          (by rw [abs_of_neg h0] at hhalf; linarith)))]
  rw [← habs]
  linarith [show 2 / Real.pi * (|θ - φ| / 2) = |θ - φ| / Real.pi by ring]

private lemma jordan_abs_sin_half_add {θ φ : ℝ} (hθ : θ ∈ Set.Icc 0 Real.pi)
    (hφ : φ ∈ Set.Icc 0 Real.pi) :
    min (θ + φ) (2 * Real.pi - (θ + φ)) / Real.pi ≤ |Real.sin ((θ + φ) / 2)| := by
  set u := (θ + φ) / 2
  rw [abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi
    (by dsimp only [u]; linarith [hθ.1, hφ.1]) (by dsimp only [u]; linarith [hθ.2, hφ.2]))]
  rcases le_or_gt u (Real.pi / 2) with hu | hu
  · have hj := Real.mul_le_sin (by dsimp only [u]; linarith [hθ.1, hφ.1]) hu
    rw [min_eq_left (by dsimp only [u] at hu; linarith)]
    linarith [show 2 / Real.pi * u = (θ + φ) / Real.pi by dsimp only [u]; ring]
  · have hj := Real.mul_le_sin (x := Real.pi - u) (by dsimp only [u]; linarith [hθ.2, hφ.2])
      (by linarith)
    rw [Real.sin_pi_sub] at hj
    rw [min_eq_right (by dsimp only [u] at hu; linarith)]
    linarith [show 2 / Real.pi * (Real.pi - u) = (2 * Real.pi - (θ + φ)) / Real.pi by
      dsimp only [u]; ring]

private lemma abs_eval_basis_chebyshevZeroNode_le_split (n : ℕ) (j : Fin (n + 1)) {θ : ℝ}
    (hcos : Real.cos θ ≠ chebyshevZeroNode n j) :
    |(Lagrange.basis Finset.univ (chebyshevZeroNode n) j).eval (Real.cos θ)| ≤
      |Real.cos (((n + 1 : ℕ) : ℝ) * θ)| /
          (2 * (n + 1 : ℝ) * |Real.sin ((θ - zeroAngle (n + 1) j) / 2)|) +
        |Real.cos (((n + 1 : ℕ) : ℝ) * θ)| /
          (2 * (n + 1 : ℝ) * |Real.sin ((θ + zeroAngle (n + 1) j) / 2)|) := by
  have hq_pos : (0 : ℝ) < (n + 1 : ℝ) := by positivity
  set θj := zeroAngle (n + 1) j
  have hθj_mem := zeroAngle_mem_Ioo j
  have hsin_pos : 0 < Real.sin θj := Real.sin_pos_of_pos_of_lt_pi hθj_mem.1 hθj_mem.2
  have hid : |(Real.cos θ - chebyshevZeroNode n j) *
      (Lagrange.basis Finset.univ (chebyshevZeroNode n) j).eval (Real.cos θ)| =
    |(-1 : ℝ) ^ j.1 * Real.sin θj * Real.cos (((n + 1 : ℕ) : ℝ) * θ) / (n + 1 : ℝ)| := by
    simpa [θj, zeroAngle] using congr_arg abs (mul_eval_basis_chebyshevZero_cos n j θ)
  rw [abs_mul, abs_div, abs_mul, abs_mul, abs_neg_one_pow, one_mul,
    abs_of_pos hsin_pos, abs_of_pos hq_pos] at hid
  have hcos_sub : |Real.cos θ - chebyshevZeroNode n j| =
      2 * |Real.sin ((θ + θj) / 2)| * |Real.sin ((θ - θj) / 2)| := by
    dsimp only [θj]
    rw [chebyshevZeroNode_eq_cos_zeroAngle, Real.cos_sub_cos]
    simp only [abs_mul, abs_neg, abs_two]
  have hs_prod : 0 < 2 * |Real.sin ((θ + θj) / 2)| * |Real.sin ((θ - θj) / 2)| := by
    rw [← hcos_sub]; exact abs_pos.mpr (sub_ne_zero.mpr hcos)
  have hs1 : 0 < |Real.sin ((θ + θj) / 2)| := by
    by_contra h; push Not at h
    rw [le_antisymm h (abs_nonneg _), mul_zero, zero_mul] at hs_prod; exact lt_irrefl 0 hs_prod
  have hs2 : 0 < |Real.sin ((θ - θj) / 2)| := by
    by_contra h; push Not at h
    rw [le_antisymm h (abs_nonneg _), mul_zero] at hs_prod; exact lt_irrefl 0 hs_prod
  have hsin_tri : Real.sin θj ≤ |Real.sin ((θ + θj) / 2)| + |Real.sin ((θ - θj) / 2)| := by
    conv_lhs => rw [show θj = (θ + θj) / 2 - (θ - θj) / 2 by ring, Real.sin_sub]
    refine (le_abs_self _).trans ((abs_sub _ _).trans ?_)
    rw [abs_mul, abs_mul]
    linarith [mul_le_of_le_one_right (abs_nonneg (Real.sin ((θ + θj) / 2)))
        (Real.abs_cos_le_one ((θ - θj) / 2)),
      mul_le_of_le_one_left (abs_nonneg (Real.sin ((θ - θj) / 2)))
        (Real.abs_cos_le_one ((θ + θj) / 2))]
  have hval : |(Lagrange.basis Finset.univ (chebyshevZeroNode n) j).eval (Real.cos θ)| =
      |Real.cos (((n + 1 : ℕ) : ℝ) * θ)| * Real.sin θj /
        ((n + 1 : ℝ) * (2 * |Real.sin ((θ + θj) / 2)| * |Real.sin ((θ - θj) / 2)|)) := by
    rw [eq_div_iff (by positivity)]
    rw [hcos_sub] at hid
    have hmul : 2 * |Real.sin ((θ + θj) / 2)| * |Real.sin ((θ - θj) / 2)| *
        |(Lagrange.basis Finset.univ (chebyshevZeroNode n) j).eval (Real.cos θ)| * (n + 1 : ℝ) =
        |Real.cos (((n + 1 : ℕ) : ℝ) * θ)| * Real.sin θj := by
      rw [hid]; field_simp [hq_pos.ne']
    linarith
  rw [hval]
  exact ((by gcongr : _ ≤ |Real.cos (((n + 1 : ℕ) : ℝ) * θ)| *
      (|Real.sin ((θ + θj) / 2)| + |Real.sin ((θ - θj) / 2)|) /
      ((n + 1 : ℝ) * (2 * |Real.sin ((θ + θj) / 2)| * |Real.sin ((θ - θj) / 2)|)))).trans_eq
    (by field_simp [hq_pos.ne', hs1.ne', hs2.ne'])

private lemma abs_eval_basis_chebyshevZeroNode_le_pi (n : ℕ) (j : Fin (n + 1)) {θ : ℝ}
    (hθ : θ ∈ Set.Icc 0 Real.pi) :
    |(Lagrange.basis Finset.univ (chebyshevZeroNode n) j).eval (Real.cos θ)| ≤ Real.pi := by
  have hq_pos : (0 : ℝ) < (n + 1 : ℝ) := by positivity
  set θj := zeroAngle (n + 1) j
  have hθj_mem := zeroAngle_mem_Ioo j
  have hθj : θj ∈ Set.Icc 0 Real.pi := ⟨hθj_mem.1.le, hθj_mem.2.le⟩
  by_cases hcos : Real.cos θ = chebyshevZeroNode n j
  · rw [hcos, Lagrange.eval_basis_self (injective_chebyshevZeroNode n).injOn (Finset.mem_univ j),
      abs_one]
    linarith [Real.two_le_pi]
  · refine (abs_eval_basis_chebyshevZeroNode_le_split n j hcos).trans ?_
    have hd_pos : 0 < |θ - θj| :=
      abs_pos.mpr (sub_ne_zero.mpr fun h ↦ hcos (by rw [chebyshevZeroNode_eq_cos_zeroAngle, h]))
    have hmin_pos : 0 < min (θ + θj) (2 * Real.pi - (θ + θj)) := lt_min
      (lt_of_lt_of_le hd_pos (abs_le.mpr ⟨by linarith [hθ.1, hθj.1], by linarith [hθ.1, hθj.1]⟩))
      (lt_of_lt_of_le hd_pos (abs_le.mpr ⟨by linarith [hθ.2, hθj.2], by linarith [hθ.2, hθj.2]⟩))
    have hs1 : 0 < |Real.sin ((θ - θj) / 2)| :=
      lt_of_lt_of_le (by positivity) (jordan_abs_sin_half_sub hθ hθj)
    have hs2 : 0 < |Real.sin ((θ + θj) / 2)| :=
      lt_of_lt_of_le (by positivity) (jordan_abs_sin_half_add hθ hθj)
    have hcos_eq : |Real.cos (((n + 1 : ℕ) : ℝ) * θ)| =
        |Real.sin (((n + 1 : ℕ) : ℝ) * (θ - θj))| := by
      have hang : (((n + 1 : ℕ) : ℝ) * θ) =
          (((n + 1 : ℕ) : ℝ) * (θ - θj)) + ((j.1 : ℤ) : ℝ) * Real.pi + Real.pi / 2 := by
        dsimp only [θj, zeroAngle]
        push_cast
        field_simp [hq_pos.ne']
        ring
      rw [hang, Real.cos_add_pi_div_two, Real.sin_add_int_mul_pi, abs_neg, abs_mul,
        abs_zpow, abs_neg, abs_one, one_zpow, one_mul]
    have hA : |Real.cos (((n + 1 : ℕ) : ℝ) * θ)| /
        (2 * (n + 1 : ℝ) * |Real.sin ((θ - θj) / 2)|) ≤ Real.pi / 2 := by
      rw [hcos_eq, div_le_iff₀ (by positivity)]
      have h1 := Real.abs_sin_le_abs (x := ((n + 1 : ℕ) : ℝ) * (θ - θj))
      have hq_nat_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos n
      rw [abs_mul, abs_of_pos hq_nat_pos] at h1
      have h2 := jordan_abs_sin_half_sub hθ hθj
      have h3 : ((n + 1 : ℕ) : ℝ) * |θ - θj| ≤
          (Real.pi / 2) * (2 * (n + 1 : ℝ) * |Real.sin ((θ - θj) / 2)|) := by
        calc ((n + 1 : ℕ) : ℝ) * |θ - θj|
            = Real.pi / 2 * (2 * (n + 1 : ℝ) * (|θ - θj| / Real.pi)) := by
              push_cast; field_simp [Real.pi_ne_zero]
          _ ≤ Real.pi / 2 * (2 * (n + 1 : ℝ) * |Real.sin ((θ - θj) / 2)|) := by gcongr
      exact h1.trans h3
    have hB : |Real.cos (((n + 1 : ℕ) : ℝ) * θ)| /
        (2 * (n + 1 : ℝ) * |Real.sin ((θ + θj) / 2)|) ≤ Real.pi / 2 := by
      rw [div_le_iff₀ (by positivity)]
      have hmin_bd : |Real.cos (((n + 1 : ℕ) : ℝ) * θ)| ≤
          ((n + 1 : ℕ) : ℝ) * min (θ + θj) (2 * Real.pi - (θ + θj)) := by
        rw [mul_min_of_nonneg _ _ (by positivity), le_min_iff]
        refine ⟨?_, ?_⟩
        · have hang : (((n + 1 : ℕ) : ℝ) * θ) =
              ((((n + 1 : ℕ) : ℝ) * (θ + θj) - ((j.1 : ℤ) : ℝ) * Real.pi)) - Real.pi / 2 := by
            dsimp only [θj, zeroAngle]
            push_cast
            field_simp [hq_pos.ne']
            ring
          rw [hang, Real.cos_sub_pi_div_two, Real.sin_sub_int_mul_pi, abs_mul,
            abs_zpow, abs_neg, abs_one, one_zpow, one_mul]
          exact Real.abs_sin_le_abs.trans (by
            rw [abs_mul, abs_of_pos (by positivity), abs_of_nonneg (by linarith [hθ.1, hθj.1])])
        · have hang : (((n + 1 : ℕ) : ℝ) * θ) =
              (-(((n + 1 : ℕ) : ℝ) * (2 * Real.pi - (θ + θj))) +
                (((2 * (n + 1) - j.1 : ℕ) : ℤ) : ℝ) * Real.pi) - Real.pi / 2 := by
            dsimp only [θj, zeroAngle]
            have hj_le : j.1 ≤ 2 * (n + 1) := by omega
            push_cast [hj_le]
            field_simp [hq_pos.ne']
            ring
          rw [hang, Real.cos_sub_pi_div_two, Real.sin_add_int_mul_pi, abs_mul,
            Real.sin_neg, abs_neg, abs_zpow, abs_neg, abs_one, one_zpow, one_mul]
          exact Real.abs_sin_le_abs.trans (by
            rw [abs_mul, abs_of_pos (by positivity), abs_of_nonneg (by linarith [hθ.2, hθj.2])])
      calc |Real.cos (((n + 1 : ℕ) : ℝ) * θ)|
          ≤ ((n + 1 : ℕ) : ℝ) * min (θ + θj) (2 * Real.pi - (θ + θj)) := hmin_bd
        _ = (Real.pi / 2) *
            (2 * (n + 1 : ℝ) * (min (θ + θj) (2 * Real.pi - (θ + θj)) / Real.pi)) := by
            push_cast; field_simp [Real.pi_ne_zero]
        _ ≤ (Real.pi / 2) * (2 * (n + 1 : ℝ) * |Real.sin ((θ + θj) / 2)|) := by
            gcongr; exact jordan_abs_sin_half_add hθ hθj
    linarith

private lemma abs_eval_basis_chebyshevZeroNode_le_far (n : ℕ) (j : Fin (n + 1)) {θ : ℝ}
    (hθ : θ ∈ Set.Icc 0 Real.pi) (hd : 0 < |θ - zeroAngle (n + 1) j|) :
    |(Lagrange.basis Finset.univ (chebyshevZeroNode n) j).eval (Real.cos θ)| ≤
      Real.pi / (2 * (n + 1 : ℝ) * |θ - zeroAngle (n + 1) j|) +
        Real.pi / (2 * (n + 1 : ℝ) * min (θ + zeroAngle (n + 1) j)
          (2 * Real.pi - (θ + zeroAngle (n + 1) j))) := by
  have hq_pos : (0 : ℝ) < (n + 1 : ℝ) := by positivity
  set θj := zeroAngle (n + 1) j
  have hθj_mem := zeroAngle_mem_Ioo j
  have hθj : θj ∈ Set.Icc 0 Real.pi := ⟨hθj_mem.1.le, hθj_mem.2.le⟩
  have hmin_pos : 0 < min (θ + θj) (2 * Real.pi - (θ + θj)) := lt_min
    (lt_of_lt_of_le hd (abs_le.mpr ⟨by linarith [hθ.1, hθj.1], by linarith [hθ.1, hθj.1]⟩))
    (lt_of_lt_of_le hd (abs_le.mpr ⟨by linarith [hθ.2, hθj.2], by linarith [hθ.2, hθj.2]⟩))
  have hcos : Real.cos θ ≠ chebyshevZeroNode n j := by
    rw [chebyshevZeroNode_eq_cos_zeroAngle]
    intro h
    rw [Real.injOn_cos hθ hθj h, sub_self, abs_zero] at hd
    exact lt_irrefl 0 hd
  refine (abs_eval_basis_chebyshevZeroNode_le_split n j hcos).trans ?_
  have h1 : |Real.cos (((n + 1 : ℕ) : ℝ) * θ)| ≤ 1 := Real.abs_cos_le_one _
  have hj1 := jordan_abs_sin_half_sub hθ hθj
  have hj2 := jordan_abs_sin_half_add hθ hθj
  exact ((by gcongr : _ ≤ 1 / (2 * (n + 1 : ℝ) * (|θ - θj| / Real.pi)) +
      1 / (2 * (n + 1 : ℝ) * (min (θ + θj) (2 * Real.pi - (θ + θj)) / Real.pi)))).trans_eq
    (by field_simp [Real.pi_ne_zero, hq_pos.ne', hd.ne', hmin_pos.ne'])

private lemma sum_one_div_two_mul_le (n : ℕ) (S : Finset (Fin (n + 1))) (φ : Fin (n + 1) → ℕ)
    (hinj : Set.InjOn φ S) (hmem : ∀ j ∈ S, φ j ∈ Finset.Icc 1 (2 * (n + 1))) :
    ∑ j ∈ S, (1 : ℝ) / (2 * ((φ j : ℕ) : ℝ)) ≤
      (1 / 2 : ℝ) * (1 + Real.log ((2 * (n + 1) : ℕ) : ℝ)) := by
  rw [show ∑ j ∈ S, (1 : ℝ) / (2 * ((φ j : ℕ) : ℝ)) =
    (1 / 2 : ℝ) * ∑ j ∈ S, ((φ j : ℕ) : ℝ)⁻¹ by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring]
  have himg : ∑ j ∈ S, ((φ j : ℕ) : ℝ)⁻¹ ≤
      ∑ m ∈ Finset.Icc 1 (2 * (n + 1)), (m : ℝ)⁻¹ := by
    rw [← Finset.sum_image (f := fun m : ℕ ↦ (m : ℝ)⁻¹) (by simpa [Set.InjOn] using hinj)]
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun m hm ↦ ?_) (fun _ _ _ ↦ by positivity)
    rcases Finset.mem_image.mp hm with ⟨j, hj, rfl⟩
    exact hmem j hj
  have hharm := harmonic_le_one_add_log (2 * (n + 1))
  rw [harmonic_eq_sum_Icc, Rat.cast_sum] at hharm
  simp only [Rat.cast_inv, Rat.cast_natCast] at hharm
  linarith

/-- Explicit logarithmic upper bound on the first-kind Chebyshev-zero Lebesgue constant:
for every $n \in \mathbb{N}$, $\Lambda_n^{\mathrm{Cheb}} \le 2\pi + 6 + 3 \log(n + 1)$. -/
theorem lebesgueConstant_chebyshevZero_le_two_pi_add (n : ℕ) :
    Lagrange.lebesgueConstant (-1) 1 (chebyshevZeroNode n) ≤
      2 * Real.pi + 6 + 3 * Real.log ((n + 1 : ℕ) : ℝ) := by
  have hq_pos : (0 : ℝ) < (n + 1 : ℝ) := by positivity
  have hlog_nn : 0 ≤ Real.log ((n + 1 : ℕ) : ℝ) := Real.log_nonneg (by norm_cast; omega)
  rw [Lagrange.lebesgueConstant_def]
  refine (ContinuousMap.norm_le _ (by positivity)).mpr fun t ↦ ?_
  rw [Lagrange.lebesgueFunction_apply, Real.norm_eq_abs,
    abs_of_nonneg (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)]
  set θ : ℝ := Real.arccos t.1
  have hθ : θ ∈ Set.Icc 0 Real.pi := ⟨Real.arccos_nonneg _, Real.arccos_le_pi _⟩
  have hcosθ : Real.cos θ = t.1 := Real.cos_arccos t.2.1 t.2.2
  simp_rw [← hcosθ]
  set α : ℝ := θ * (n + 1 : ℝ) / Real.pi
  set k : ℕ := min (Nat.floor α) n
  have hk_lt : k < n + 1 := Nat.lt_succ_of_le (min_le_right _ _)
  have hθ_lo : (k : ℝ) * Real.pi / (n + 1 : ℝ) ≤ θ := by
    have hk_le : (k : ℝ) ≤ α := (Nat.cast_le.mpr (min_le_left _ _)).trans
      (Nat.floor_le (div_nonneg (mul_nonneg hθ.1 hq_pos.le) Real.pi_pos.le))
    rw [le_div_iff₀ Real.pi_pos] at hk_le
    rwa [div_le_iff₀ hq_pos]
  have hθ_hi : θ ≤ ((k : ℝ) + 1) * Real.pi / (n + 1 : ℝ) := by
    by_cases hfl : Nat.floor α ≤ n
    · have h1 : α < (k : ℝ) + 1 := by
        rw [show k = Nat.floor α from min_eq_left hfl]
        exact Nat.lt_floor_add_one α
      rw [div_lt_iff₀ Real.pi_pos] at h1
      exact (le_div_iff₀ hq_pos).mpr h1.le
    · have hk_eq : k = n := min_eq_right (by omega)
      rw [hk_eq, le_div_iff₀ hq_pos]
      nlinarith [hθ.2]
  have hrefl_le : ∀ j : Fin (n + 1), 1 ≤ k + j.1 → k + j.1 + 2 < 2 * (n + 1) →
      Real.pi / (2 * (n + 1 : ℝ) * min (θ + zeroAngle (n + 1) j)
        (2 * Real.pi - (θ + zeroAngle (n + 1) j))) ≤
      1 / (2 * ((k + j.1 : ℕ) : ℝ)) +
        1 / (2 * ((2 * (n + 1) - k - j.1 - 2 : ℕ) : ℝ)) := by
    intro j h1 h2
    have ha_pos : (0 : ℝ) < ((k + j.1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have hb_pos : (0 : ℝ) < ((2 * (n + 1) - k - j.1 - 2 : ℕ) : ℝ) :=
      Nat.cast_pos.mpr (by omega)
    have hj_lo : (j : ℝ) * Real.pi / (n + 1 : ℝ) ≤ zeroAngle (n + 1) j := by
      dsimp [zeroAngle]; push_cast; rw [div_le_div_iff₀ hq_pos (by positivity)]
      nlinarith [Real.pi_pos]
    have hj_hi : zeroAngle (n + 1) j ≤ ((j : ℝ) + 1) * Real.pi / (n + 1 : ℝ) := by
      dsimp [zeroAngle]; push_cast; rw [div_le_div_iff₀ (by positivity) hq_pos]
      nlinarith [Real.pi_pos]
    have hA : ((k + j.1 : ℕ) : ℝ) * Real.pi / (n + 1 : ℝ) ≤ θ + zeroAngle (n + 1) j := by
      rw [Nat.cast_add]
      linarith [show ((k : ℝ) + (j : ℝ)) * Real.pi / (n + 1 : ℝ) =
        (k : ℝ) * Real.pi / (n + 1 : ℝ) + (j : ℝ) * Real.pi / (n + 1 : ℝ) by ring]
    have hB : ((2 * (n + 1) - k - j.1 - 2 : ℕ) : ℝ) * Real.pi / (n + 1 : ℝ) ≤
        2 * Real.pi - (θ + zeroAngle (n + 1) j) := by
      have hsub : ((2 * (n + 1) - k - j.1 - 2 : ℕ) : ℝ) =
          2 * (n + 1 : ℝ) - ((k : ℝ) + 1) - ((j : ℝ) + 1) := by
        have hnat : 2 * (n + 1) - k - j.1 - 2 + (k + 1) + (j.1 + 1) = 2 * (n + 1) := by omega
        have hcast : ((2 * (n + 1) - k - j.1 - 2 + (k + 1) + (j.1 + 1) : ℕ) : ℝ) =
            ((2 * (n + 1) : ℕ) : ℝ) := congrArg Nat.cast hnat
        push_cast at hcast
        linarith
      rw [hsub]
      exact (show (2 * (n + 1 : ℝ) - ((k : ℝ) + 1) - ((j : ℝ) + 1)) * Real.pi / (n + 1 : ℝ) =
        2 * Real.pi - (((k : ℝ) + 1) * Real.pi / (n + 1 : ℝ) +
          ((j : ℝ) + 1) * Real.pi / (n + 1 : ℝ)) by field_simp [hq_pos.ne']; ring).trans_le
        (by linarith)
    rcases le_total (θ + zeroAngle (n + 1) j) (2 * Real.pi - (θ + zeroAngle (n + 1) j)) with
        hle | hle
    · rw [min_eq_left hle]
      have hs : Real.pi / (2 * (n + 1 : ℝ) * (θ + zeroAngle (n + 1) j)) ≤
          1 / (2 * ((k + j.1 : ℕ) : ℝ)) :=
        (by gcongr : Real.pi / (2 * (n + 1 : ℝ) * (θ + zeroAngle (n + 1) j)) ≤
          Real.pi / (2 * (n + 1 : ℝ) * (((k + j.1 : ℕ) : ℝ) * Real.pi / (n + 1 : ℝ)))).trans_eq
          (by field_simp [Real.pi_ne_zero, hq_pos.ne', ha_pos.ne'])
      linarith [show (0 : ℝ) ≤ 1 / (2 * ((2 * (n + 1) - k - j.1 - 2 : ℕ) : ℝ)) by positivity]
    · rw [min_eq_right hle]
      have hs : Real.pi / (2 * (n + 1 : ℝ) * (2 * Real.pi - (θ + zeroAngle (n + 1) j))) ≤
          1 / (2 * ((2 * (n + 1) - k - j.1 - 2 : ℕ) : ℝ)) :=
        (by gcongr : Real.pi / (2 * (n + 1 : ℝ) * (2 * Real.pi - (θ + zeroAngle (n + 1) j))) ≤
          Real.pi / (2 * (n + 1 : ℝ) *
            (((2 * (n + 1) - k - j.1 - 2 : ℕ) : ℝ) * Real.pi / (n + 1 : ℝ)))).trans_eq
          (by field_simp [Real.pi_ne_zero, hq_pos.ne', hb_pos.ne'])
      linarith [show (0 : ℝ) ≤ 1 / (2 * ((k + j.1 : ℕ) : ℝ)) by positivity]
  let Snear : Finset (Fin (n + 1)) := Finset.univ.filter fun j ↦ j.1 = k ∨ j.1 = k + 1
  let Sleft : Finset (Fin (n + 1)) := Finset.univ.filter fun j ↦ j.1 < k
  let Sright : Finset (Fin (n + 1)) := Finset.univ.filter fun j ↦ k + 1 < j.1
  have hunion : (Finset.univ : Finset (Fin (n + 1))) = Snear ∪ (Sleft ∪ Sright) := by
    ext j
    simp only [Snear, Sleft, Sright, Finset.mem_univ, Finset.mem_union, Finset.mem_filter,
      true_and, true_iff]
    omega
  have hd1 : Disjoint Snear (Sleft ∪ Sright) := Finset.disjoint_left.mpr fun j h1 h2 ↦ by
    simp only [Snear, Sleft, Sright, Finset.mem_filter, Finset.mem_union, Finset.mem_univ,
      true_and] at h1 h2; omega
  have hd2 : Disjoint Sleft Sright := Finset.disjoint_left.mpr fun j h1 h2 ↦ by
    simp only [Sleft, Sright, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2; omega
  have hSnear : ∑ j ∈ Snear,
      |(Lagrange.basis Finset.univ (chebyshevZeroNode n) j).eval (Real.cos θ)| ≤ 2 * Real.pi := by
    have hcard : Snear.card ≤ 2 := by
      let tset : Finset (Fin (n + 1)) := if h : k + 1 < n + 1 then
        {⟨k, hk_lt⟩, ⟨k + 1, h⟩} else {⟨k, hk_lt⟩}
      have hsub : Snear ⊆ tset := fun j hj ↦ by
        simp only [Snear, Finset.mem_filter, Finset.mem_univ, true_and] at hj
        dsimp only [tset]
        split_ifs with h
        · simp only [Finset.mem_insert, Finset.mem_singleton]
          exact hj.elim (fun h1 ↦ Or.inl (Fin.ext h1)) (fun h1 ↦ Or.inr (Fin.ext h1))
        · simp only [Finset.mem_singleton]
          exact hj.elim (fun h1 ↦ Fin.ext h1) (fun h1 ↦ absurd j.isLt (by omega))
      have htcard : tset.card ≤ 2 := by
        dsimp only [tset]; split_ifs
        · exact Finset.card_le_two
        · simp
      exact (Finset.card_le_card hsub).trans htcard
    exact (Finset.sum_le_sum fun j _ ↦ abs_eval_basis_chebyshevZeroNode_le_pi n j hθ).trans
      (by simp only [Finset.sum_const, nsmul_eq_mul]; gcongr; exact_mod_cast hcard)
  have hSleft : ∑ j ∈ Sleft,
      |(Lagrange.basis Finset.univ (chebyshevZeroNode n) j).eval (Real.cos θ)| ≤
      3 + Real.log ((n + 1 : ℕ) : ℝ) := by
    have hlog2 : Real.log ((2 * (n + 1) : ℕ) : ℝ) ≤ 1 + Real.log ((n + 1 : ℕ) : ℝ) := by
      rw [Nat.cast_mul, Nat.cast_ofNat, Real.log_mul two_ne_zero (by positivity)]
      linarith [(Real.log_le_iff_le_exp zero_lt_two).mpr
        (by linarith [Real.add_one_le_exp (1 : ℝ)])]
    have hterm : ∀ j ∈ Sleft,
        |(Lagrange.basis Finset.univ (chebyshevZeroNode n) j).eval (Real.cos θ)| ≤
        (1 : ℝ) / ((2 * (k - j.1) - 1 : ℕ) : ℝ) +
          (1 / (2 * ((k + j.1 : ℕ) : ℝ)) + 1 / (2 * ((2 * (n + 1) - k - j.1 - 2 : ℕ) : ℝ))) := by
      intro j hj
      simp only [Sleft, Finset.mem_filter, Finset.mem_univ, true_and] at hj
      have hden_pos : (0 : ℝ) < ((2 * (k - j.1) - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
      have hdiff_ge : ((2 * (k - j.1) - 1 : ℕ) : ℝ) * Real.pi / (2 * (n + 1 : ℝ)) ≤
          |θ - zeroAngle (n + 1) j| := by
        have hle : zeroAngle (n + 1) j ≤ θ := by
          have hj_le : zeroAngle (n + 1) j ≤ ((j : ℝ) + 1) * Real.pi / (n + 1 : ℝ) := by
            dsimp [zeroAngle]; push_cast; rw [div_le_div_iff₀ (by positivity) hq_pos]
            nlinarith [mul_pos Real.pi_pos hq_pos]
          have hjk : ((j : ℝ) + 1) * Real.pi / (n + 1 : ℝ) ≤ (k : ℝ) * Real.pi / (n + 1 : ℝ) := by
            gcongr; exact_mod_cast hj
          exact hj_le.trans (hjk.trans hθ_lo)
        rw [abs_of_nonneg (sub_nonneg.mpr hle)]
        have hsub_eq : (k : ℝ) * Real.pi / (n + 1 : ℝ) - zeroAngle (n + 1) j =
            ((2 * (k - j.1) - 1 : ℕ) : ℝ) * Real.pi / (2 * (n + 1 : ℝ)) := by
          have h1 : 1 ≤ 2 * (k - j.1) := by omega
          rw [Nat.cast_sub h1, Nat.cast_mul, Nat.cast_sub hj.le]
          dsimp [zeroAngle]
          push_cast
          field_simp [hq_pos.ne']
          ring
        linarith
      refine (abs_eval_basis_chebyshevZeroNode_le_far n j hθ
        (lt_of_lt_of_le (by positivity) hdiff_ge)).trans
        (add_le_add ?_ (hrefl_le j (by omega) (by omega)))
      exact (by gcongr : _ ≤ Real.pi / (2 * (n + 1 : ℝ) *
          (((2 * (k - j.1) - 1 : ℕ) : ℝ) * Real.pi / (2 * (n + 1 : ℝ))))
        ).trans_eq (by field_simp [Real.pi_ne_zero, hq_pos.ne', hden_pos.ne'])
    have h1 : ∑ j ∈ Sleft, (1 : ℝ) / ((2 * (k - j.1) - 1 : ℕ) : ℝ) ≤
        3 / 2 + (1 / 2 : ℝ) * Real.log ((n + 1 : ℕ) : ℝ) := by
      let Sleft1 := Sleft.filter fun j ↦ j.1 + 1 = k
      let Sleft2 := Sleft.filter fun j ↦ j.1 + 1 < k
      have hun : Sleft = Sleft1 ∪ Sleft2 := by
        ext j; simp only [Sleft1, Sleft2, Sleft, Finset.mem_union, Finset.mem_filter,
          Finset.mem_univ, true_and]; omega
      have hdj : Disjoint Sleft1 Sleft2 := Finset.disjoint_left.mpr fun j h1 h2 ↦ by
        simp only [Sleft1, Sleft2, Finset.mem_filter] at h1 h2; omega
      have hS1 : ∑ j ∈ Sleft1, (1 : ℝ) / ((2 * (k - j.1) - 1 : ℕ) : ℝ) ≤ 1 := by
        have hc : Sleft1.card ≤ 1 := Finset.card_le_one.mpr fun a ha b hb ↦ by
          simp only [Sleft1, Sleft, Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
          exact Fin.ext (by omega)
        calc ∑ j ∈ Sleft1, (1 : ℝ) / ((2 * (k - j.1) - 1 : ℕ) : ℝ)
            ≤ ∑ _j ∈ Sleft1, (1 : ℝ) := Finset.sum_le_sum fun j hj ↦ by
              simp only [Sleft1, Sleft, Finset.mem_filter, Finset.mem_univ, true_and] at hj
              rw [show 2 * (k - j.1) - 1 = 1 by omega, Nat.cast_one, div_one]
          _ ≤ 1 := by
              simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
              exact_mod_cast hc
      have hS2 : ∑ j ∈ Sleft2, (1 : ℝ) / ((2 * (k - j.1) - 1 : ℕ) : ℝ) ≤
          (1 / 2 : ℝ) * (1 + Real.log ((n + 1 : ℕ) : ℝ)) := by
        have hstep : ∀ j ∈ Sleft2, (1 : ℝ) / ((2 * (k - j.1) - 1 : ℕ) : ℝ) ≤
            (1 : ℝ) / (2 * ((k - j.1 - 1 : ℕ) : ℝ)) := fun j hj ↦ by
          simp only [Sleft2, Sleft, Finset.mem_filter, Finset.mem_univ, true_and] at hj
          have hp : (0 : ℝ) < (k - j.1 - 1 : ℕ) := Nat.cast_pos.mpr (by omega)
          gcongr
          norm_cast
          omega
        refine (Finset.sum_le_sum hstep).trans ?_
        rw [show ∑ j ∈ Sleft2, (1 : ℝ) / (2 * ((k - j.1 - 1 : ℕ) : ℝ)) =
            (1 / 2 : ℝ) * ∑ j ∈ Sleft2, ((k - j.1 - 1 : ℕ) : ℝ)⁻¹ by
              rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring]
        have himg : ∑ j ∈ Sleft2, ((k - j.1 - 1 : ℕ) : ℝ)⁻¹ ≤
            ∑ m ∈ Finset.Icc 1 (n + 1), (m : ℝ)⁻¹ := by
          rw [← Finset.sum_image (f := fun m : ℕ ↦ (m : ℝ)⁻¹) fun a ha b hb hab ↦ by
            simp only [Sleft2, Sleft, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ,
              true_and] at ha hb
            exact Fin.ext (by omega)]
          refine Finset.sum_le_sum_of_subset_of_nonneg (fun m hm ↦ ?_) (fun _ _ _ ↦ by positivity)
          rcases Finset.mem_image.mp hm with ⟨j, hj, rfl⟩
          simp only [Sleft2, Sleft, Finset.mem_filter, Finset.mem_univ, true_and] at hj
          rw [Finset.mem_Icc]; omega
        have hharm := harmonic_le_one_add_log (n + 1)
        rw [harmonic_eq_sum_Icc, Rat.cast_sum] at hharm
        simp only [Rat.cast_inv, Rat.cast_natCast] at hharm
        linarith
      rw [hun, Finset.sum_union hdj]
      linarith
    have h2 : ∑ j ∈ Sleft, (1 : ℝ) / (2 * ((k + j.1 : ℕ) : ℝ)) ≤ 1 / 2 := by
      by_cases hk0 : k = 0
      · have hem : Sleft = ∅ := Finset.filter_eq_empty_iff.mpr fun j _ ↦ by omega
        simp [hem]
      · have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hk0)
        have hle : ∀ j ∈ Sleft, (1 : ℝ) / (2 * ((k + j.1 : ℕ) : ℝ)) ≤ 1 / (2 * (k : ℝ)) := by
          intro j _
          gcongr
          exact_mod_cast Nat.le_add_right k j.1
        have hcard : Sleft.card ≤ k := by
          have hinj : Function.Injective (fun j : Fin (n + 1) ↦ j.1) := fun _ _ h ↦ Fin.ext h
          have hsub : Sleft.image (fun j : Fin (n + 1) ↦ j.1) ⊆ Finset.range k := fun m hm ↦ by
            rcases Finset.mem_image.mp hm with ⟨j, hj, rfl⟩
            simp only [Sleft, Finset.mem_filter, Finset.mem_univ, true_and] at hj
            exact Finset.mem_range.mpr hj
          rw [← Finset.card_image_of_injective Sleft hinj]
          exact (Finset.card_le_card hsub).trans_eq (Finset.card_range k)
        refine (Finset.sum_le_sum hle).trans ?_
        rw [Finset.sum_const, nsmul_eq_mul]
        calc (Sleft.card : ℝ) * (1 / (2 * (k : ℝ)))
            ≤ (k : ℝ) * (1 / (2 * (k : ℝ))) := by
              gcongr
          _ = 1 / 2 := by field_simp [hk_pos.ne']
    have h3 : ∑ j ∈ Sleft, (1 : ℝ) / (2 * ((2 * (n + 1) - k - j.1 - 2 : ℕ) : ℝ)) ≤
        (1 / 2 : ℝ) * (1 + Real.log ((2 * (n + 1) : ℕ) : ℝ)) :=
      sum_one_div_two_mul_le n Sleft (fun j ↦ 2 * (n + 1) - k - j.1 - 2)
        (fun a ha b hb hab ↦ by
          simp only [Sleft, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
          exact Fin.ext (by dsimp only at hab; omega))
        (fun j hj ↦ by
          simp only [Sleft, Finset.mem_filter, Finset.mem_univ, true_and] at hj
          rw [Finset.mem_Icc]; omega)
    refine (Finset.sum_le_sum hterm).trans ?_
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
    linarith
  have hSright : ∑ j ∈ Sright,
      |(Lagrange.basis Finset.univ (chebyshevZeroNode n) j).eval (Real.cos θ)| ≤
      3 + Real.log ((n + 1 : ℕ) : ℝ) := by
    have hlog2 : Real.log ((2 * (n + 1) : ℕ) : ℝ) ≤ 1 + Real.log ((n + 1 : ℕ) : ℝ) := by
      rw [Nat.cast_mul, Nat.cast_ofNat, Real.log_mul two_ne_zero (by positivity)]
      linarith [(Real.log_le_iff_le_exp zero_lt_two).mpr
        (by linarith [Real.add_one_le_exp (1 : ℝ)])]
    have hterm : ∀ j ∈ Sright,
        |(Lagrange.basis Finset.univ (chebyshevZeroNode n) j).eval (Real.cos θ)| ≤
        (1 : ℝ) / (2 * ((j.1 - (k + 1) : ℕ) : ℝ)) +
          (1 / (2 * ((k + j.1 : ℕ) : ℝ)) + 1 / (2 * ((2 * (n + 1) - k - j.1 - 2 : ℕ) : ℝ))) := by
      intro j hj
      simp only [Sright, Finset.mem_filter, Finset.mem_univ, true_and] at hj
      have hj_lt : j.1 < n + 1 := j.isLt
      have hjk_pos : (0 : ℝ) < ((j.1 - (k + 1) : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
      have hdiff_ge : ((j.1 - (k + 1) : ℕ) : ℝ) * Real.pi / (n + 1 : ℝ) ≤
          |θ - zeroAngle (n + 1) j| := by
        have hle : θ ≤ zeroAngle (n + 1) j := by
          have hk1 : ((k : ℝ) + 1) * Real.pi / (n + 1 : ℝ) ≤ zeroAngle (n + 1) j := by
            dsimp [zeroAngle]
            rw [div_le_div_iff₀ hq_pos (by positivity)]
            have : (k : ℝ) + 2 ≤ (j : ℝ) := by exact_mod_cast hj
            push_cast
            nlinarith [mul_pos Real.pi_pos hq_pos]
          exact hθ_hi.trans hk1
        rw [abs_of_nonpos (sub_nonpos.mpr hle), neg_sub]
        have hsub_ge : ((j.1 - (k + 1) : ℕ) : ℝ) * Real.pi / (n + 1 : ℝ) ≤
            zeroAngle (n + 1) j - ((k : ℝ) + 1) * Real.pi / (n + 1 : ℝ) := by
          rw [Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_one]
          dsimp [zeroAngle]
          rw [show ((2 * (j : ℕ) + 1 : ℝ) * Real.pi) / (2 * ((n + 1 : ℕ) : ℝ)) -
              ((k : ℝ) + 1) * Real.pi / (n + 1 : ℝ) =
              ((2 * ((j : ℝ) - ((k : ℝ) + 1)) + 1) * Real.pi) / (2 * (n + 1 : ℝ)) by
                push_cast; field_simp [hq_pos.ne']; ring,
            div_le_div_iff₀ hq_pos (by positivity)]
          nlinarith [mul_pos Real.pi_pos hq_pos]
        linarith
      refine (abs_eval_basis_chebyshevZeroNode_le_far n j hθ
        (lt_of_lt_of_le (by positivity) hdiff_ge)).trans
        (add_le_add ?_ (hrefl_le j (by omega) (by omega)))
      exact (by gcongr : _ ≤ Real.pi / (2 * (n + 1 : ℝ) *
          (((j.1 - (k + 1) : ℕ) : ℝ) * Real.pi / (n + 1 : ℝ)))
        ).trans_eq (by field_simp [Real.pi_ne_zero, hq_pos.ne', hjk_pos.ne'])
    have h1 : ∑ j ∈ Sright, (1 : ℝ) / (2 * ((j.1 - (k + 1) : ℕ) : ℝ)) ≤
        (1 / 2 : ℝ) * (1 + Real.log ((2 * (n + 1) : ℕ) : ℝ)) :=
      sum_one_div_two_mul_le n Sright (fun j ↦ j.1 - (k + 1))
        (fun a ha b hb hab ↦ by
          simp only [Sright, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
          exact Fin.ext (by dsimp only at hab; omega))
        (fun j hj ↦ by
          simp only [Sright, Finset.mem_filter, Finset.mem_univ, true_and] at hj
          have := j.isLt; rw [Finset.mem_Icc]; omega)
    have h2 : ∑ j ∈ Sright, (1 : ℝ) / (2 * ((k + j.1 : ℕ) : ℝ)) ≤
        (1 / 2 : ℝ) * (1 + Real.log ((2 * (n + 1) : ℕ) : ℝ)) :=
      sum_one_div_two_mul_le n Sright (fun j ↦ k + j.1)
        (fun a _ b _ hab ↦ Fin.ext (by dsimp only at hab; omega))
        (fun j hj ↦ by
          simp only [Sright, Finset.mem_filter, Finset.mem_univ, true_and] at hj
          have := j.isLt; rw [Finset.mem_Icc]; omega)
    have h3 : ∑ j ∈ Sright, (1 : ℝ) / (2 * ((2 * (n + 1) - k - j.1 - 2 : ℕ) : ℝ)) ≤ 1 / 2 := by
      by_cases hkn : k + 2 ≤ n
      · have hnk_pos : (0 : ℝ) < ((n - k : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
        have hle : ∀ j ∈ Sright,
            (1 : ℝ) / (2 * ((2 * (n + 1) - k - j.1 - 2 : ℕ) : ℝ)) ≤
              1 / (2 * ((n - k : ℕ) : ℝ)) := fun j hj ↦ by
          simp only [Sright, Finset.mem_filter, Finset.mem_univ, true_and] at hj
          have := j.isLt
          refine div_le_div_of_nonneg_left zero_le_one (mul_pos two_pos hnk_pos) ?_
          exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (by omega)) two_pos.le
        have hcard : Sright.card ≤ n - k := by
          have hinj : Function.Injective (fun j : Fin (n + 1) ↦ j.1) := fun _ _ h ↦ Fin.ext h
          have hsub : Sright.image (fun j : Fin (n + 1) ↦ j.1) ⊆ Finset.Icc (k + 2) n :=
            fun m hm ↦ by
              rcases Finset.mem_image.mp hm with ⟨j, hj, rfl⟩
              simp only [Sright, Finset.mem_filter, Finset.mem_univ, true_and] at hj
              have := j.isLt
              exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
          rw [← Finset.card_image_of_injective Sright hinj]
          exact (Finset.card_le_card hsub).trans (by rw [Nat.card_Icc]; omega)
        refine (Finset.sum_le_sum hle).trans ?_
        rw [Finset.sum_const, nsmul_eq_mul]
        calc (Sright.card : ℝ) * (1 / (2 * ((n - k : ℕ) : ℝ)))
            ≤ ((n - k : ℕ) : ℝ) * (1 / (2 * ((n - k : ℕ) : ℝ))) := by
              gcongr
          _ = 1 / 2 := by field_simp [hnk_pos.ne']
      · have hem : Sright = ∅ := Finset.filter_eq_empty_iff.mpr fun j _ ↦ by
          have := j.isLt; omega
        simp [hem]
    refine (Finset.sum_le_sum hterm).trans ?_
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
    linarith
  have hsplit :
      ∑ j : Fin (n + 1), |(Lagrange.basis Finset.univ (chebyshevZeroNode n) j).eval (Real.cos θ)| =
      (∑ j ∈ Snear,
        |(Lagrange.basis Finset.univ (chebyshevZeroNode n) j).eval (Real.cos θ)|) +
      ((∑ j ∈ Sleft,
        |(Lagrange.basis Finset.univ (chebyshevZeroNode n) j).eval (Real.cos θ)|) +
       ∑ j ∈ Sright,
        |(Lagrange.basis Finset.univ (chebyshevZeroNode n) j).eval (Real.cos θ)|) := by
    rw [← Finset.sum_union hd2, ← Finset.sum_union hd1, ← hunion]
  linarith [hsplit, hSnear, hSleft, hSright, hlog_nn]

/-- Logarithmic upper bound on the first-kind Chebyshev-zero Lebesgue constant with explicit
multiplicative constant. -/
theorem exists_lebesgueConstant_chebyshevZeroNode_le :
    ∃ C > 0, ∀ n : ℕ,
      Lagrange.lebesgueConstant (-1) 1 (chebyshevZeroNode n) ≤ C * (1 + Real.log (n + 1 : ℝ)) := by
  refine ⟨2 * Real.pi + 6, by positivity, fun n ↦ ?_⟩
  have hbd := lebesgueConstant_chebyshevZero_le_two_pi_add n
  push_cast at hbd
  have hlog_nn : 0 ≤ Real.log ((n : ℝ) + 1) := Real.log_nonneg (by linarith)
  nlinarith [Real.pi_pos]

/-- Logarithmic operator-norm bound for first-kind Chebyshev-zero interpolation:
there exists `C > 0` such that `‖chebyshevZeroProjector n‖ ≤ C * (1 + log (n + 1))`
for all `n : ℕ`. -/
theorem exists_norm_chebyshevZeroProjector_le :
    ∃ C > 0, ∀ n : ℕ, ‖chebyshevZeroProjector n‖ ≤ C * (1 + Real.log (n + 1 : ℝ)) := by
  obtain ⟨C, hC, hbd⟩ := exists_lebesgueConstant_chebyshevZeroNode_le
  refine ⟨C, hC, fun n ↦ ?_⟩
  rw [chebyshevZeroProjector_def, Lagrange.norm_nodalProjector_eq_lebesgueConstant
    (chebyshevZeroNode_mem_Icc n) (injective_chebyshevZeroNode n)]
  exact hbd n

/-- Unbounded growth of the first-kind Chebyshev-zero interpolation operator norm:
`‖chebyshevZeroProjector n‖ → +∞` as `n → ∞`. -/
theorem tendsto_norm_chebyshevZero_atTop :
    Tendsto (fun n ↦ ‖chebyshevZeroProjector n‖) atTop atTop := by
  have hlin : Tendsto (fun n : ℕ ↦ (n : ℝ) + 1) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
  refine tendsto_atTop_mono' atTop ?_
    ((Tendsto.const_mul_atTop (by positivity : (0 : ℝ) < 2 / Real.pi)
      (Real.tendsto_log_atTop.comp hlin)).atTop_add (tendsto_const_nhds (x := -Real.pi / 4)))
  filter_upwards with n
  rw [chebyshevZeroProjector_def, Lagrange.norm_nodalProjector_eq_lebesgueConstant
    (chebyshevZeroNode_mem_Icc n) (injective_chebyshevZeroNode n)]
  have h1 := (two_div_pi_log_sub_le_chebyshevZeroEndpoint (Nat.succ_pos n)).trans
    (chebyshevZeroEndpoint_le_lebesgueConstant n)
  push_cast at h1
  dsimp only [Function.comp_apply]
  linarith

end Polynomial.Chebyshev

end

