/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.NumericalAnalysis.TimeIntegration.ExponentialRosenbrock.OrderConditions

import PaperLib.NumericalAnalysis.TimeIntegration.DiscreteGronwall
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import TauCeti.Analysis.Matrix.Normed

/-!
# Stiff Order-Five Operator Factorizations and Banach-Space Convergence of `exprb53`

Formalization of the Luan–Ostermann stiff order-5 operator factorizations and Banach-space local
and global convergence theory for the superconvergent three-stage fifth-order exponential
Rosenbrock scheme `exprb53` (`exprb53Tableau`):

1. **Shifted $\varphi$-weight factorization**: `PhiWeight.shift` preserving nonnegative scales and
   maximal scale, with $w(Z) - w(0) \cdot 1 = Z \cdot w^{\mathrm{shift}}(Z)$ in every real Banach
   algebra (`PhiWeight.eval_sub_scalarZero_eq_mul`) and self-commutation
   (`PhiWeight.commute_eval_smul_self`).
2. **Exact `exprb53` order-5 operator factorizations**: `exprb53_weak_cond3_factorization` for weak
   Condition 3 and `ExpRosenbrockTableau.weak_cond4_factorization` (specialized to
   `exprb53_weak_cond4_factorization`) for non-commuting stage compensation (without assuming $Z$
   and $K$ commute).
3. **Arbitrary-order and order-5 Duhamel expansions and stage expansions**:
   `duhamel_taylor_sub_le`, `duhamel_order5_sub_le`, `exprb53_stage1_sub_exact_eq`, and
   `exprb53_stage2_sub_exact_eq`.
4. **Stiff local $\mathcal{O}(h^6)$ and global $\mathcal{O}(h^5)$ convergence**:
   `exprb53LocalConst`, `norm_exprb53_step_sub_exact_le`,
   `ExpRosenbrockTableau.norm_trajectory_sub_le_of_local`,
   `norm_exprb53_trajectory_sub_le_of_local`, and `norm_exprb53_trajectory_sub_le` via
   `discrete_gronwall_step_affine_exp`, plus a non-commuting matrix example
   `exists_exprb53_weak_cond4_noncommuting`.

## Main declarations

- `NumericalAnalysis.PhiWeight.shift`, `NumericalAnalysis.PhiWeight.shift_def`,
  `NumericalAnalysis.PhiWeight.hasNonnegScales_shift`,
  `NumericalAnalysis.PhiWeight.maxScale_shift`,
  `NumericalAnalysis.PhiWeight.eval_sub_scalarZero_eq_mul`,
  `NumericalAnalysis.PhiWeight.commute_eval_smul_self`.
- `NumericalAnalysis.exprb53_weak_cond3_factorization`,
  `NumericalAnalysis.ExpRosenbrockTableau.weak_cond4_factorization`,
  `NumericalAnalysis.exprb53_weak_cond4_factorization`.
- `NumericalAnalysis.duhamel_taylor_sub_le`, `NumericalAnalysis.duhamel_order5_sub_le`,
  `NumericalAnalysis.exprb53_stage1_sub_exact_eq`, `NumericalAnalysis.exprb53_stage2_sub_exact_eq`.
- `NumericalAnalysis.exprb53LocalConst`, `NumericalAnalysis.exprb53LocalConst_def`,
  `NumericalAnalysis.exprb53LocalConst_nonneg`,
  `NumericalAnalysis.norm_exprb53_step_sub_exact_le`,
  `NumericalAnalysis.ExpRosenbrockTableau.norm_trajectory_sub_le_of_local`,
  `NumericalAnalysis.norm_exprb53_trajectory_sub_le_of_local`,
  `NumericalAnalysis.norm_exprb53_trajectory_sub_le`,
  `NumericalAnalysis.exists_exprb53_weak_cond4_noncommuting`.
-/

@[expose] public section

open MeasureTheory NormedSpace
open scoped BigOperators Topology

namespace NumericalAnalysis

/-! ### 1. Shifted $\varphi$-Weight Factorization and Commutation -/

namespace PhiWeight

/-- Shifted $\varphi$-weight combination raising every $\varphi$-order by $1$ and scaling each
coefficient by its argument scale: for $w(Z) = \sum_m \alpha_m \varphi_{k_m}(\gamma_m Z)$,
$w^{\mathrm{shift}}(Z) = \sum_m (\alpha_m \gamma_m) \varphi_{k_m + 1}(\gamma_m Z)$. -/
def shift (w : PhiWeight) : PhiWeight :=
  ⟨w.terms.map fun t ↦ (t.1 * t.2.2, t.2.1 + 1, t.2.2)⟩

/-- Definitional unfolding of `PhiWeight.shift`. -/
theorem shift_def (w : PhiWeight) :
    w.shift = ⟨w.terms.map fun t ↦ (t.1 * t.2.2, t.2.1 + 1, t.2.2)⟩ := rfl

@[simp, grind =] theorem shift_terms (w : PhiWeight) :
    w.shift.terms = w.terms.map fun t ↦ (t.1 * t.2.2, t.2.1 + 1, t.2.2) := rfl

@[simp, grind =] theorem shift_zero : (0 : PhiWeight).shift = 0 := rfl

@[simp, grind =] theorem shift_phi (c : ℝ) (k : ℕ) (s : ℝ) :
    (phi c k s).shift = phi (c * s) (k + 1) s := rfl

@[simp, grind =] theorem shift_add (w₁ w₂ : PhiWeight) :
    (w₁ + w₂).shift = w₁.shift + w₂.shift := by ext; simp [List.map_append]

@[simp, grind =] theorem shift_neg (w : PhiWeight) : (-w).shift = -w.shift := by
  ext; simp [List.map_map, Function.comp_def]

@[simp, grind =] theorem shift_sub (w₁ w₂ : PhiWeight) :
    (w₁ - w₂).shift = w₁.shift - w₂.shift := by
  ext; simp [List.map_append, List.map_map, Function.comp_def]

@[simp, grind =] theorem shift_smul (c : ℝ) (w : PhiWeight) :
    (c • w).shift = c • w.shift := by
  ext; simp [List.map_map, Function.comp_def, mul_assoc]

/-- Shifting a $\varphi$-weight combination preserves nonnegative argument scales. -/
theorem hasNonnegScales_shift {w : PhiWeight} (hw : w.HasNonnegScales) :
    w.shift.HasNonnegScales := fun _ ht ↦ by
  rcases List.mem_map.mp ht with ⟨s, hs, rfl⟩; exact hw s hs

/-- Shifting a $\varphi$-weight combination preserves its maximal argument scale. -/
theorem maxScale_shift (w : PhiWeight) : w.shift.maxScale = w.maxScale := by
  rw [maxScale_def, maxScale_def, shift_terms]
  induction w.terms with
  | nil => rfl
  | cons _ _ ih => simp [ih]

/-- **Shifted-difference factorization for $\varphi$-weights**: in any real Banach algebra
$\mathbb{A}$, $w(Z) - w(0) \cdot 1 = Z \cdot w^{\mathrm{shift}}(Z)$ for every $Z \in \mathbb{A}$. -/
theorem eval_sub_scalarZero_eq_mul {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸]
    [CompleteSpace 𝔸] (w : PhiWeight) (Z : 𝔸) :
    w.eval Z - w.scalarZero • (1 : 𝔸) = Z * w.shift.eval Z := by
  let _ : NormedAlgebra ℚ 𝔸 := NormedAlgebra.restrictScalars ℚ ℝ 𝔸
  rw [eval_def, scalarZero_def, eval_def, shift_terms]
  induction w.terms with
  | nil => simp
  | cons t ts ih =>
    simp only [List.map_cons, List.sum_cons, add_smul, mul_add]
    have hrec := mul_phiSeries_succ t.2.1 (t.2.2 • Z)
    rw [← inv_natCast_smul_eq ℝ ℚ t.2.1.factorial (1 : 𝔸)] at hrec
    have hterm : t.1 • phiSeries t.2.1 (t.2.2 • Z) - (t.1 * (t.2.1.factorial : ℝ)⁻¹) • (1 : 𝔸) =
        Z * ((t.1 * t.2.2) • phiSeries (t.2.1 + 1) (t.2.2 • Z)) := by
      rw [mul_smul, ← smul_sub, ← hrec, Algebra.smul_mul_assoc, smul_smul, Algebra.mul_smul_comm]
    rw [← ih, ← hterm]; abel

/-- Every $\varphi$-weight combination evaluated at $h J$ commutes with $J$ in any Hausdorff
topological $\mathbb{R}$-algebra. -/
theorem commute_eval_smul_self {𝔸 : Type*} [Ring 𝔸] [Algebra ℝ 𝔸] [TopologicalSpace 𝔸]
    [IsTopologicalRing 𝔸] [T2Space 𝔸] (w : PhiWeight) (h : ℝ) (J : 𝔸) :
    Commute (w.eval (h • J)) J := by
  rw [eval_def]
  induction w.terms with
  | nil => simp [Commute.zero_left]
  | cons t ts ih =>
    rw [List.map_cons, List.sum_cons]
    have hhead : Commute (t.1 • phiSeries t.2.1 (t.2.2 • (h • J))) J := by
      rw [smul_smul]
      exact (commute_phiSeries t.2.1 ((Commute.refl J).smul_left (t.2.2 * h))).smul_left t.1
    exact hhead.add_left ih

end PhiWeight

/-! ### 2. Exact `exprb53` Order-5 Operator Factorizations -/

private theorem exprb53_sum_pow_eval_univ {𝔸 : Type*} [Ring 𝔸] [Algebra ℝ 𝔸] [TopologicalSpace 𝔸]
    (m : ℕ) (Z : 𝔸) :
    ((1 / 2 : ℝ) ^ m) • (exprb53Tableau.b 1).eval Z +
        ((9 / 10 : ℝ) ^ m) • (exprb53Tableau.b 2).eval Z =
      ((1 / 2 : ℝ) ^ m * 18 + (9 / 10 : ℝ) ^ m * (-(250 / 81))) • phiSeries 3 Z +
        ((1 / 2 : ℝ) ^ m * (-60) + (9 / 10 : ℝ) ^ m * (500 / 27)) • phiSeries 4 Z := by
  simp only [exprb53Tableau_b_one, exprb53Tableau_b_two, PhiWeight.eval_add, PhiWeight.eval_phi,
    one_smul, smul_add, smul_smul, add_smul]
  abel

private theorem exprb53_psi3_one_eval {𝔸 : Type*} [Ring 𝔸] [Algebra ℝ 𝔸] [TopologicalSpace 𝔸]
    (Z : 𝔸) :
    (exprb53Tableau.psi3 1).eval Z = (-(1 / 8 : ℝ)) • phiSeries 3 ((1 / 2 : ℝ) • Z) := by
  rw [ExpRosenbrockTableau.psi3_eval, Fin.sum_univ_three]
  simp only [exprb53Tableau_c_one, exprb53Tableau_a_of_ne (i := 1) (j := 0) (by decide),
    Fin.val_zero, Fin.val_one, Fin.val_two, Nat.zero_lt_one, lt_self_iff_false,
    show ¬ (2 < 1) by omega, ↓reduceIte, PhiWeight.eval_zero, smul_zero, add_zero, zero_sub,
    ← neg_smul]
  norm_num

private theorem exprb53_psi3_two_eval {𝔸 : Type*} [Ring 𝔸] [Algebra ℝ 𝔸] [TopologicalSpace 𝔸]
    (Z : 𝔸) :
    (exprb53Tableau.psi3 2).eval Z = (27 / 200 : ℝ) • phiSeries 3 ((1 / 2 : ℝ) • Z) := by
  rw [ExpRosenbrockTableau.psi3_eval, Fin.sum_univ_three]
  simp only [exprb53Tableau_c_one, exprb53Tableau_c_two, exprb53Tableau_a_two_one,
    exprb53Tableau_a_of_ne (i := 2) (j := 0) (by decide), Fin.val_zero, Fin.val_one, Fin.val_two,
    Nat.zero_lt_two, Nat.one_lt_two, lt_self_iff_false, ↓reduceIte, PhiWeight.eval_zero,
    PhiWeight.eval_add, PhiWeight.eval_phi, smul_zero, zero_add, add_zero, smul_add, smul_smul]
  rw [show (1 / 2 : ℝ) ^ 2 / 2 * (27 / 25) = 27 / 200 by norm_num,
    show (1 / 2 : ℝ) ^ 2 / 2 * (729 / 125) = (9 / 10 : ℝ) ^ 3 by norm_num, add_sub_cancel_right]

private theorem exprb53_weak_cond4_sum_zero {𝔸 : Type*} [Ring 𝔸] [Algebra ℝ 𝔸]
    [TopologicalSpace 𝔸] (Z : 𝔸) :
    ∑ i : Fin 3,
        (exprb53Tableau.c i * (exprb53Tableau.b i).scalarZero) • (exprb53Tableau.psi3 i).eval Z =
      0 := by
  rw [Fin.sum_univ_three]
  have hpsi0 : (exprb53Tableau.psi3 0).eval Z = 0 :=
    ExpRosenbrockTableau.psi3_eval_zero exprb53Tableau_isExplicit (by omega) Z
  rw [hpsi0, exprb53_psi3_one_eval, exprb53_psi3_two_eval]
  simp only [exprb53Tableau_c_zero, exprb53Tableau_c_one, exprb53Tableau_c_two,
    exprb53Tableau_b_zero, exprb53Tableau_b_one, exprb53Tableau_b_two, PhiWeight.scalarZero_zero,
    PhiWeight.scalarZero_add, PhiWeight.scalarZero_phi, Nat.factorial, smul_zero, zero_add,
    smul_smul, ← add_smul]
  norm_num

/-- **Weak Condition 3 factorization for `exprb53`**: in any real Banach algebra $\mathbb{A}$,
$(\frac{1}{2})^4 b_1(Z) + (\frac{9}{10})^4 b_2(Z) - 24 \varphi_5(Z) =
Z \bigl(-\frac{9}{10}\varphi_4(Z) + \frac{42}{5}\varphi_5(Z) - 24\varphi_6(Z)\bigr)$. -/
theorem exprb53_weak_cond3_factorization {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸]
    [CompleteSpace 𝔸] (Z : 𝔸) :
    (1 / 2 : ℝ) ^ 4 • (exprb53Tableau.b 1).eval Z +
        (9 / 10 : ℝ) ^ 4 • (exprb53Tableau.b 2).eval Z - (24 : ℝ) • phiSeries 5 Z =
      Z * ((-(9 / 10 : ℝ)) • phiSeries 4 Z + (42 / 5 : ℝ) • phiSeries 5 Z -
        (24 : ℝ) • phiSeries 6 Z) := by
  let w : PhiWeight := (1 / 2 : ℝ) ^ 4 • exprb53Tableau.b 1 +
    (9 / 10 : ℝ) ^ 4 • exprb53Tableau.b 2 - PhiWeight.phi 24 5
  have hfac := PhiWeight.eval_sub_scalarZero_eq_mul w Z
  have hw0 : w.scalarZero = 0 := by
    simp only [w, PhiWeight.scalarZero_sub, PhiWeight.scalarZero_add, PhiWeight.scalarZero_smul,
      PhiWeight.scalarZero_phi, exprb53Tableau_b_one, exprb53Tableau_b_two, Nat.factorial]
    norm_num
  have hweval : w.eval Z = (1 / 2 : ℝ) ^ 4 • (exprb53Tableau.b 1).eval Z +
      (9 / 10 : ℝ) ^ 4 • (exprb53Tableau.b 2).eval Z - (24 : ℝ) • phiSeries 5 Z := by
    simp only [w, PhiWeight.eval_sub, PhiWeight.eval_add, PhiWeight.eval_smul, PhiWeight.eval_phi,
      one_smul]
  have hwshift : w.shift.eval Z = (-(9 / 10 : ℝ)) • phiSeries 4 Z +
      (42 / 5 : ℝ) • phiSeries 5 Z - (24 : ℝ) • phiSeries 6 Z := by
    simp only [w, PhiWeight.shift_sub, PhiWeight.shift_add, PhiWeight.shift_smul,
      PhiWeight.shift_phi, exprb53Tableau_b_one, exprb53Tableau_b_two, PhiWeight.eval_sub,
      PhiWeight.eval_add, PhiWeight.eval_smul, PhiWeight.eval_phi, one_smul, smul_add, smul_smul]
    rw [show (-(9 / 10 : ℝ)) = (1 / 2) ^ 4 * (18 * 1) + (9 / 10) ^ 4 * (-(250 / 81) * 1) by
        norm_num,
      show (42 / 5 : ℝ) = (1 / 2) ^ 4 * (-60 * 1) + (9 / 10) ^ 4 * (500 / 27 * 1) by norm_num,
      mul_one (24 : ℝ), add_smul, add_smul]
    abel
  rwa [hw0, zero_smul, sub_zero, hweval, hwshift] at hfac

/-- **Weak Condition 4 (non-commuting stage compensation) factorization for `exprb53`**: in any real
Banach algebra $\mathbb{A}$ and for arbitrary elements $Z, K \in \mathbb{A}$ (without assuming $Z$
and $K$ commute),
$\sum_{i=0}^2 c_i b_i(Z) K \psi_{3,i}(Z) = Z \sum_{i=0}^2 c_i b_i^{\mathrm{shift}}(Z) K
\psi_{3,i}(Z)$. -/
theorem exprb53_weak_cond4_factorization {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸]
    [CompleteSpace 𝔸] (Z K : 𝔸) :
    ∑ i : Fin 3, (exprb53Tableau.c i) •
        ((exprb53Tableau.b i).eval Z * K * (exprb53Tableau.psi3 i).eval Z) =
      Z * ∑ i : Fin 3, (exprb53Tableau.c i) •
        ((exprb53Tableau.b i).shift.eval Z * K * (exprb53Tableau.psi3 i).eval Z) := by
  have hsplit : ∀ i : Fin 3,
      (exprb53Tableau.c i) •
          ((exprb53Tableau.b i).eval Z * K * (exprb53Tableau.psi3 i).eval Z) =
        K * ((exprb53Tableau.c i * (exprb53Tableau.b i).scalarZero) •
            (exprb53Tableau.psi3 i).eval Z) +
          Z * ((exprb53Tableau.c i) •
            ((exprb53Tableau.b i).shift.eval Z * K * (exprb53Tableau.psi3 i).eval Z)) := fun i ↦ by
    have hb := eq_add_of_sub_eq' (PhiWeight.eval_sub_scalarZero_eq_mul (exprb53Tableau.b i) Z)
    rw [hb, add_mul, add_mul, Algebra.smul_mul_assoc, one_mul, Algebra.smul_mul_assoc, smul_add,
      smul_smul, ← Algebra.mul_smul_comm, mul_assoc Z, mul_assoc Z, Algebra.mul_smul_comm,
      Algebra.mul_smul_comm]
  simp_rw [hsplit]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, exprb53_weak_cond4_sum_zero,
    mul_zero, zero_add]

/-! ### 3. Normed-Space Helpers and Global Grönwall Globalization -/

section NormedHelpers

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private def remChain (r r₁ r₂ r₃ r₄ r₅ : ℝ → E) : ℕ → ℝ → E
  | 0 => r | 1 => r₁ | 2 => r₂ | 3 => r₃ | 4 => r₄ | _ + 5 => r₅

private theorem hasDerivAt_remChain {r r₁ r₂ r₃ r₄ r₅ : ℝ → E} {S : Set ℝ}
    (hr₁ : ∀ s ∈ S, HasDerivAt r (r₁ s) s) (hr₂ : ∀ s ∈ S, HasDerivAt r₁ (r₂ s) s)
    (hr₃ : ∀ s ∈ S, HasDerivAt r₂ (r₃ s) s) (hr₄ : ∀ s ∈ S, HasDerivAt r₃ (r₄ s) s)
    (hr₅ : ∀ s ∈ S, HasDerivAt r₄ (r₅ s) s) {j : ℕ} (hj : j < 5) {s : ℝ} (hs : s ∈ S) :
    HasDerivAt (remChain r r₁ r₂ r₃ r₄ r₅ j) (remChain r r₁ r₂ r₃ r₄ r₅ (j + 1) s) s := by
  match j with
  | 0 => exact hr₁ s hs | 1 => exact hr₂ s hs | 2 => exact hr₃ s hs
  | 3 => exact hr₄ s hs | 4 => exact hr₅ s hs

private lemma norm_smul_op_le {T : E →L[ℝ] E} {v : E} {a b c : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hT : ‖T‖ ≤ b) (hv : ‖v‖ ≤ c) :
    ‖a • T v‖ ≤ a * (b * c) := by
  rw [norm_smul, Real.norm_of_nonneg ha]
  exact mul_le_mul_of_nonneg_left ((ContinuousLinearMap.le_opNorm T v).trans
    (mul_le_mul hT hv (norm_nonneg _) hb)) ha

private lemma norm_pair_smul_op_le {B₁ B₂ : E →L[ℝ] E} {x₁ x₂ : E} {h b₁ b₂ c₁ c₂ : ℝ}
    (hh : 0 ≤ h) (hb₁ : 0 ≤ b₁) (hb₂ : 0 ≤ b₂)
    (hB₁ : ‖B₁‖ ≤ b₁) (hB₂ : ‖B₂‖ ≤ b₂) (hx₁ : ‖x₁‖ ≤ c₁) (hx₂ : ‖x₂‖ ≤ c₂) :
    ‖h • B₁ x₁ + h • B₂ x₂‖ ≤ h * (b₁ * c₁ + b₂ * c₂) :=
  ((norm_add_le _ _).trans (add_le_add (norm_smul_op_le hh hb₁ hB₁ hx₁)
    (norm_smul_op_le hh hb₂ hB₂ hx₂))).trans_eq (by ring)

private theorem norm_rem_sub_fderiv_le {F : E → E} {u₀ y x : E} {L₂ : ℝ}
    (hdiff : ∀ z : E, DifferentiableAt ℝ F z)
    (hL₂ : ∀ z w : E, ‖fderiv ℝ F z - fderiv ℝ F w‖ ≤ L₂ * ‖z - w‖) :
    ‖ODE.rosenbrockRemainder F u₀ x - ODE.rosenbrockRemainder F u₀ y -
        (fderiv ℝ F y - ODE.rosenbrockJacobian F u₀) (x - y)‖ ≤ (L₂ / 2) * ‖x - y‖ ^ 2 := by
  rw [show ODE.rosenbrockRemainder F u₀ x - ODE.rosenbrockRemainder F u₀ y -
      (fderiv ℝ F y - ODE.rosenbrockJacobian F u₀) (x - y) =
      ODE.rosenbrockRemainder F y x - ODE.rosenbrockRemainder F y y by
    simp only [ODE.rosenbrockRemainder_def, ODE.rosenbrockJacobian_def, sub_apply, map_sub]; abel]
  exact ODE.norm_rosenbrockRemainder_sub_self_le (r := ‖x - y‖)
    (fun z _ ↦ hdiff z) (fun z _ ↦ hL₂ z y) (by simp [Metric.mem_closedBall, dist_eq_norm])

/-- **Grönwall globalization of `exprb53` local truncation error**: combining one-step stability
$\|\Phi_h(u_k) - \Phi_h(u(t_k))\| \le (1 + L_{\mathrm{stab}} h) \|u_k - u(t_k)\|$ and
$\mathcal{O}(h^6)$ local error $\|\Phi_h(u(t_k)) - u(t_{k+1})\| \le C_{\mathrm{loc}} h^6$
via `discrete_gronwall_step_affine_exp` yields the $\mathcal{O}(h^5)$ global error bound. -/
theorem norm_exprb53_trajectory_sub_le_of_local {F : E → E} {u : ℝ → E} {u₀ : E}
    {t₀ h L_stab C_loc : ℝ} {N : ℕ}
    (hh : 0 ≤ h) (hL : 0 ≤ L_stab) (hC : 0 ≤ C_loc)
    (hstab : ∀ k < N,
      ‖exprb53Tableau.step F h (exprb53Tableau.trajectory F h u₀ k) -
          exprb53Tableau.step F h (u (t₀ + (k : ℝ) * h))‖ ≤
        (1 + L_stab * h) * ‖exprb53Tableau.trajectory F h u₀ k - u (t₀ + (k : ℝ) * h)‖)
    (hloc : ∀ k < N,
      ‖exprb53Tableau.step F h (u (t₀ + (k : ℝ) * h)) - u (t₀ + ((k + 1 : ℕ) : ℝ) * h)‖ ≤
        C_loc * h ^ 6)
    (m : ℕ) (hmN : m ≤ N) :
    ‖exprb53Tableau.trajectory F h u₀ m - u (t₀ + (m : ℝ) * h)‖ ≤
      Real.exp (L_stab * ((m : ℝ) * h)) * (‖u₀ - u t₀‖ + C_loc * ((m : ℝ) * h) * h ^ 5) := by
  let err : ℕ → ℝ := fun k ↦ ‖exprb53Tableau.trajectory F h u₀ k - u (t₀ + (k : ℝ) * h)‖
  have hstep : ∀ k < N, err (k + 1) ≤ (1 + L_stab * h) * err k + C_loc * h ^ 6 := fun k hk ↦ by
    dsimp only [err]
    rw [ExpRosenbrockTableau.trajectory_succ,
      show exprb53Tableau.step F h (exprb53Tableau.trajectory F h u₀ k) -
          u (t₀ + ((k + 1 : ℕ) : ℝ) * h) =
        (exprb53Tableau.step F h (exprb53Tableau.trajectory F h u₀ k) -
          exprb53Tableau.step F h (u (t₀ + (k : ℝ) * h))) +
        (exprb53Tableau.step F h (u (t₀ + (k : ℝ) * h)) -
          u (t₀ + ((k + 1 : ℕ) : ℝ) * h)) by abel]
    exact (norm_add_le _ _).trans (add_le_add (hstab k hk) (hloc k hk))
  have hgron := discrete_gronwall_step_affine_exp (E := err) (a := L_stab * h)
    (b := C_loc * h ^ 6) (M := N) (norm_nonneg _) (mul_nonneg hL hh) (by positivity) hstep m hmN
  refine hgron.trans_eq ?_
  rw [show err 0 = ‖u₀ - u t₀‖ by simp [err]]
  congr 1; · congr 1; ring
  · ring

end NormedHelpers

/-! ### 4. Order-5 Duhamel Expansion and Stage Expansions -/

section BanachConvergence

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

private theorem exp_smul_apply_exp_smul (A : E →L[ℝ] E) (s t : ℝ) (v : E) :
    NormedSpace.exp (s • A) (NormedSpace.exp (t • A) v) = NormedSpace.exp ((s + t) • A) v := by
  simpa only [mul_apply_eq_comp] using
    congrArg (fun T : E →L[ℝ] E ↦ T v) (exp_smul_add_exp_smul A s t)

private theorem duhamel_eq_of_hasDerivAt_Icc {A : E →L[ℝ] E} {g u : ℝ → E} {tₙ τ : ℝ}
    (hτ : 0 ≤ τ) (hg : ContinuousOn g (Set.Icc (0 : ℝ) τ))
    (hu : ∀ s ∈ Set.Icc (0 : ℝ) τ, HasDerivAt u (A (u (tₙ + s)) + g s) (tₙ + s)) :
    u (tₙ + τ) = NormedSpace.exp (τ • A) (u tₙ) +
      ∫ s in (0 : ℝ)..τ, NormedSpace.exp ((τ - s) • A) (g s) := by
  let F : ℝ → E := fun s ↦ NormedSpace.exp ((-s) • A) (u (tₙ + s))
  let f : ℝ → E := fun s ↦ NormedSpace.exp ((-s) • A) (g s)
  have hF_deriv : ∀ s ∈ Set.uIcc (0 : ℝ) τ, HasDerivAt F (f s) s := fun s hs ↦ by
    rw [Set.uIcc_of_le hτ] at hs
    rw [show F = fun r : ℝ ↦ NormedSpace.exp (r • (-A)) (u (tₙ + r)) by
      ext r; simp only [F, neg_smul, smul_neg]]
    refine (hasDerivAt_exp_smul_apply (-A) ((hu s hs).comp_const_add tₙ s)).congr_deriv ?_
    have hca := congrArg (fun T : E →L[ℝ] E ↦ T (u (tₙ + s)))
      (((Commute.refl (-A)).smul_right s).exp_right)
    simp only [mul_apply_eq_comp] at hca
    rw [hca, smul_neg, ← neg_smul, neg_apply, map_add, map_neg]; simp only [f]; abel
  have hf_int : IntervalIntegrable f volume 0 τ := by
    refine ContinuousOn.intervalIntegrable ?_; rw [Set.uIcc_of_le hτ]
    exact (show Continuous fun s : ℝ ↦ NormedSpace.exp ((-s) • A) by
      simpa only [neg_smul, ← smul_neg] using
        (differentiable_exp_smul_const ℝ (-A)).continuous).continuousOn.clm_apply hg
  have hmul := congrArg (fun x : E ↦ NormedSpace.exp (τ • A) x)
    (intervalIntegral.integral_eq_sub_of_hasDerivAt hF_deriv hf_int)
  rw [← (NormedSpace.exp (τ • A)).intervalIntegral_comp_comm hf_int, map_sub] at hmul
  have hFτ : NormedSpace.exp (τ • A) (F τ) = u (tₙ + τ) := by
    simp only [F, exp_smul_apply_exp_smul, add_neg_cancel, zero_smul, NormedSpace.exp_zero,
      one_apply_eq_self]
  have hint : ∫ s in (0 : ℝ)..τ, NormedSpace.exp (τ • A) (f s) =
      ∫ s in (0 : ℝ)..τ, NormedSpace.exp ((τ - s) • A) (g s) :=
    intervalIntegral.integral_congr fun s _ ↦ by
      simp only [f, exp_smul_apply_exp_smul, ← sub_eq_add_neg]
  rw [show F 0 = u tₙ by simp [F], hFτ, hint] at hmul
  exact eq_add_of_sub_eq' hmul.symm

private theorem duhamel_taylor_sub_le {A : E →L[ℝ] E} {u : ℝ → E} {γ : ℕ → ℝ → E} {m : ℕ}
    {tₙ τ M ω Mbound : ℝ} (hτ : 0 ≤ τ) (hM : 0 ≤ M)
    (hu : ∀ s ∈ Set.Icc (0 : ℝ) τ, HasDerivAt u (A (u (tₙ + s)) + γ 0 s) (tₙ + s))
    (hderiv : ∀ j < m + 1, ∀ s ∈ Set.Icc (0 : ℝ) τ, HasDerivAt (γ j) (γ (j + 1) s) s)
    (hcont : ContinuousOn (γ (m + 1)) (Set.Icc (0 : ℝ) τ))
    (hMb : ∀ s ∈ Set.Icc (0 : ℝ) τ, ‖γ (m + 1) s‖ ≤ Mbound)
    (hexp : ∀ s ∈ Set.Icc (0 : ℝ) τ, ‖NormedSpace.exp (s • A)‖ ≤ M * Real.exp (ω * s)) :
    ‖u (tₙ + τ) - (NormedSpace.exp (τ • A) (u tₙ) +
        ∑ j ∈ Finset.range (m + 1),
          (τ ^ (j + 1)) • phiSeries (j + 1) (τ • A) (γ j 0))‖ ≤
      M * Real.exp (max ω 0 * τ) * Mbound / ((m + 2).factorial : ℝ) * τ ^ (m + 2) := by
  have hduh := duhamel_eq_of_hasDerivAt_Icc hτ
    (fun s hs ↦ (hderiv 0 (Nat.zero_lt_succ m) s hs).continuousAt.continuousWithinAt) hu
  let P : ℝ → E := fun s ↦ ∑ j ∈ Finset.range (m + 1), (s ^ j / (j.factorial : ℝ)) • γ j 0
  let R : ℝ → E := fun s ↦ γ 0 s - P s
  have hP_int : ∫ s in (0 : ℝ)..τ, NormedSpace.exp ((τ - s) • A) (P s) =
      ∑ j ∈ Finset.range (m + 1), (τ ^ (j + 1)) • phiSeries (j + 1) (τ • A) (γ j 0) := by
    rw [show P = fun s ↦ ∑ j : Fin (m + 1), (s ^ (j : ℕ) / ((j : ℕ).factorial : ℝ)) • γ j 0 by
        ext s
        exact (Fin.sum_univ_eq_sum_range (fun j ↦ (s ^ j / (j.factorial : ℝ)) • γ j 0) _).symm,
      banach_duhamelPolyForcing_eq]
    exact Fin.sum_univ_eq_sum_range (fun j ↦ (τ ^ (j + 1)) • phiSeries (j + 1) (τ • A) (γ j 0)) _
  have hsub_eq : u (tₙ + τ) - (NormedSpace.exp (τ • A) (u tₙ) +
      ∑ j ∈ Finset.range (m + 1), (τ ^ (j + 1)) • phiSeries (j + 1) (τ • A) (γ j 0)) =
      ∫ s in (0 : ℝ)..τ, NormedSpace.exp ((τ - s) • A) (R s) := by
    have hec : Continuous fun s : ℝ ↦ NormedSpace.exp ((τ - s) • A) :=
      (differentiable_exp_smul_const ℝ A).continuous.comp (continuous_const.sub continuous_id)
    have hI0 : IntervalIntegrable (fun s ↦ NormedSpace.exp ((τ - s) • A) (γ 0 s)) volume 0 τ :=
      (hec.continuousOn.clm_apply (by rw [Set.uIcc_of_le hτ]; exact fun s hs ↦
        (hderiv 0 (Nat.zero_lt_succ m) s hs).continuousAt.continuousWithinAt)).intervalIntegrable
    have hIP : IntervalIntegrable (fun s ↦ NormedSpace.exp ((τ - s) • A) (P s)) volume 0 τ :=
      (hec.clm_apply (continuous_finsetSum _ fun j _ ↦
        ((continuous_pow j).div_const _).smul continuous_const)).intervalIntegrable 0 τ
    rw [show (fun s : ℝ ↦ NormedSpace.exp ((τ - s) • A) (R s)) =
        fun s ↦ NormedSpace.exp ((τ - s) • A) (γ 0 s) - NormedSpace.exp ((τ - s) • A) (P s) by
        ext s; simp only [R, map_sub],
      intervalIntegral.integral_sub hI0 hIP, hP_int, hduh]
    abel
  rw [hsub_eq]
  set C : ℝ := M * Real.exp (max ω 0 * τ) * Mbound / ((m + 1).factorial : ℝ)
  have hbound : ∀ s ∈ Set.Ioc (0 : ℝ) τ, ‖NormedSpace.exp ((τ - s) • A) (R s)‖ ≤ C * s ^ (m + 1) :=
    fun s hs ↦ by
      have hts : τ - s ∈ Set.Icc (0 : ℝ) τ := ⟨sub_nonneg.mpr hs.2, by linarith [hs.1]⟩
      have hsub : Set.uIcc (0 : ℝ) s ⊆ Set.Icc (0 : ℝ) τ := by
        rw [Set.uIcc_of_le hs.1.le]; exact fun x hx ↦ ⟨hx.1, hx.2.trans hs.2⟩
      have hRs : ‖R s‖ ≤ Mbound * s ^ (m + 1) / ((m + 1).factorial : ℝ) := by
        simpa only [R, P, abs_of_nonneg hs.1.le] using ODE.norm_sub_taylorSum_le_of_hasDerivAt
          (γ := γ) (m := m) (τ := s) (M := Mbound) (fun j hj x hx ↦ hderiv j hj x (hsub hx))
          (hcont.mono hsub) (fun x hx ↦ hMb x (hsub hx))
      have hop : ‖NormedSpace.exp ((τ - s) • A)‖ ≤ M * Real.exp (max ω 0 * τ) := by
        refine (hexp (τ - s) hts).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hM)
        exact (mul_le_mul_of_nonneg_right (le_max_left ω 0) hts.1).trans
          (mul_le_mul_of_nonneg_left hts.2 (le_max_right ω 0))
      exact ((ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_mul hop hRs (norm_nonneg _) (by positivity))).trans_eq (by dsimp only [C]; ring)
  refine (intervalIntegral.norm_integral_le_of_norm_le hτ (Filter.Eventually.of_forall hbound)
    ((continuous_const.mul (continuous_pow (m + 1))).intervalIntegrable 0 τ)).trans_eq ?_
  rw [intervalIntegral.integral_const_mul, integral_pow, zero_pow (Nat.succ_ne_zero _), sub_zero,
    Nat.factorial_succ (m + 1)]
  dsimp only [C]
  have hfac : ((m + 1).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (m + 1).factorial_ne_zero
  have hm2 : ((m : ℝ) + 2) ≠ 0 := by positivity
  push_cast; field_simp [hfac, hm2]

/-- **Order-5 Banach-space Duhamel expansion**: for an ODE solution $u'(t) = F(u(t))$ on
$[t_n, t_n + h]$ whose Rosenbrock remainder $r(\tau) = N_n(u(t_n + \tau))$ has derivative chain
$r_1, r_2, r_3, r_4, r_5$ with $\|r_5(s)\| \le M_5$ on $[0, h]$ (obeying $r_1(0) = 0$) and
$\|\exp(s J_n)\| \le M e^{\omega s}$ on $[0, h]$, the Duhamel remainder satisfies
$\|\rho_6\| \le \frac{M e^{\max(\omega, 0) h} M_5}{720} h^6$. -/
theorem duhamel_order5_sub_le {F : E → E} {u r₁ r₂ r₃ r₄ r₅ : ℝ → E} {tₙ h M ω M₅ : ℝ}
    (hh : 0 ≤ h) (hM : 0 ≤ M) (hF : DifferentiableAt ℝ F (u tₙ))
    (hu : ∀ s ∈ Set.Icc (0 : ℝ) h, HasDerivAt u (F (u (tₙ + s))) (tₙ + s))
    (hr₁ : ∀ s ∈ Set.Icc (0 : ℝ) h,
      HasDerivAt (fun τ ↦ ODE.rosenbrockRemainder F (u tₙ) (u (tₙ + τ))) (r₁ s) s)
    (hr₂ : ∀ s ∈ Set.Icc (0 : ℝ) h, HasDerivAt r₁ (r₂ s) s)
    (hr₃ : ∀ s ∈ Set.Icc (0 : ℝ) h, HasDerivAt r₂ (r₃ s) s)
    (hr₄ : ∀ s ∈ Set.Icc (0 : ℝ) h, HasDerivAt r₃ (r₄ s) s)
    (hr₅ : ∀ s ∈ Set.Icc (0 : ℝ) h, HasDerivAt r₄ (r₅ s) s)
    (hcont₅ : ContinuousOn r₅ (Set.Icc (0 : ℝ) h))
    (hM₅ : ∀ s ∈ Set.Icc (0 : ℝ) h, ‖r₅ s‖ ≤ M₅)
    (hexp : ∀ s ∈ Set.Icc (0 : ℝ) h,
      ‖NormedSpace.exp (s • ODE.rosenbrockJacobian F (u tₙ))‖ ≤ M * Real.exp (ω * s)) :
    let J := ODE.rosenbrockJacobian F (u tₙ)
    let r₀ := ODE.rosenbrockRemainder F (u tₙ) (u tₙ)
    ‖u (tₙ + h) - (NormedSpace.exp (h • J) (u tₙ) + h • phiSeries 1 (h • J) r₀ +
      (h ^ 3) • phiSeries 3 (h • J) (r₂ 0) + (h ^ 4) • phiSeries 4 (h • J) (r₃ 0) +
      (h ^ 5) • phiSeries 5 (h • J) (r₄ 0))‖ ≤
      M * Real.exp (max ω 0 * h) * M₅ / 720 * h ^ 6 := by
  dsimp only
  have hu0 : DifferentiableAt ℝ u tₙ := by
    simpa only [add_zero] using (hu 0 ⟨le_rfl, hh⟩).differentiableAt
  have hr10 : r₁ 0 = 0 :=
    (hr₁ 0 ⟨le_rfl, hh⟩).unique (ODE.hasDerivAt_rosenbrockRemainder_comp_zero hF hu0)
  have hsplit : ∀ s ∈ Set.Icc (0 : ℝ) h,
      HasDerivAt u (ODE.rosenbrockJacobian F (u tₙ) (u (tₙ + s)) +
        remChain (fun τ ↦ ODE.rosenbrockRemainder F (u tₙ) (u (tₙ + τ))) r₁ r₂ r₃ r₄ r₅ 0 s)
        (tₙ + s) := fun s hs ↦ by
    have h' := hu s hs; rwa [ODE.rosenbrock_split F (u tₙ) (u (tₙ + s))] at h'
  have hbd := duhamel_taylor_sub_le (m := 4) hh hM hsplit
    (fun j hj s hs ↦ hasDerivAt_remChain hr₁ hr₂ hr₃ hr₄ hr₅ hj hs) hcont₅ hM₅ hexp
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, pow_one,
    remChain, add_zero, hr10, map_zero, smul_zero] at hbd
  norm_num [Nat.factorial] at hbd
  simpa only [add_assoc] using hbd

/-- **Exact stage-2 (`index 1`) error expansion for `exprb53`**: isolating the leading
$h^3 \psi_{3,1}(h J_n) v_2$ defect relative to the order-3 Duhamel remainder at
$t_n + \frac{1}{2} h$. -/
theorem exprb53_stage1_sub_exact_eq (F : E → E) (u : ℝ → E) (tₙ h : ℝ) (v₂ : E) :
    let J := ODE.rosenbrockJacobian F (u tₙ)
    let r₀ := ODE.rosenbrockRemainder F (u tₙ) (u tₙ)
    let ρ₄₁ := u (tₙ + (1 / 2 : ℝ) * h) -
      (NormedSpace.exp (((1 / 2 : ℝ) * h) • J) (u tₙ) +
        ((1 / 2 : ℝ) * h) • phiSeries 1 (((1 / 2 : ℝ) * h) • J) r₀ +
        (((1 / 2 : ℝ) * h) ^ 3) • phiSeries 3 (((1 / 2 : ℝ) * h) • J) v₂)
    exprb53Tableau.stage F h (u tₙ) 1 - u (tₙ + (1 / 2 : ℝ) * h) =
      (h ^ 3) • (exprb53Tableau.psi3 1).eval (h • J) v₂ - ρ₄₁ := by
  dsimp only
  rw [exprb53Tableau_stage_one, rosenbrock_euler_quadrature_eq, exprb53_psi3_one_eval, smul_apply,
    smul_smul, smul_smul, show h ^ 3 * -(1 / 8 : ℝ) = -(((1 / 2 : ℝ) * h) ^ 3) by ring, neg_smul]
  abel

/-- **Exact stage-3 (`index 2`) error expansion for `exprb53`**: isolating the leading
$h^3 \psi_{3,2}(h J_n) v_2$ defect plus the stage-2 defect residual
$h a_{2,1}(h J_n)(D_{n,1} - \frac{1}{2}(\frac{1}{2} h)^2 v_2)$ and the order-3 Duhamel remainder
at $t_n + \frac{9}{10} h$. -/
theorem exprb53_stage2_sub_exact_eq (F : E → E) (u : ℝ → E) (tₙ h : ℝ) (v₂ : E) :
    let J := ODE.rosenbrockJacobian F (u tₙ)
    let r₀ := ODE.rosenbrockRemainder F (u tₙ) (u tₙ)
    let D₁ := exprb53Tableau.stageDefect F h (u tₙ) 1
    let ρ₄₂ := u (tₙ + (9 / 10 : ℝ) * h) -
      (NormedSpace.exp (((9 / 10 : ℝ) * h) • J) (u tₙ) +
        ((9 / 10 : ℝ) * h) • phiSeries 1 (((9 / 10 : ℝ) * h) • J) r₀ +
        (((9 / 10 : ℝ) * h) ^ 3) • phiSeries 3 (((9 / 10 : ℝ) * h) • J) v₂)
    exprb53Tableau.stage F h (u tₙ) 2 - u (tₙ + (9 / 10 : ℝ) * h) =
      (h ^ 3) • (exprb53Tableau.psi3 2).eval (h • J) v₂ +
        h • (exprb53Tableau.a 2 1).eval (h • J) (D₁ - (((1 / 2 : ℝ) * h) ^ 2 / 2) • v₂) -
        ρ₄₂ := by
  dsimp only
  set J := ODE.rosenbrockJacobian F (u tₙ)
  set D₁ := exprb53Tableau.stageDefect F h (u tₙ) 1
  have hst2 : exprb53Tableau.stage F h (u tₙ) 2 =
      NormedSpace.exp (((9 / 10 : ℝ) * h) • J) (u tₙ) +
        ((9 / 10 : ℝ) * h) • phiSeries 1 (((9 / 10 : ℝ) * h) • J)
          (ODE.rosenbrockRemainder F (u tₙ) (u tₙ)) +
        h • (exprb53Tableau.a 2 1).eval (h • J) D₁ := by
    rw [ExpRosenbrockTableau.stage_eq, Fin.sum_univ_three, rosenbrock_euler_quadrature_eq]
    simp only [exprb53Tableau_c_two, exprb53Tableau_a_of_ne (i := 2) (j := 0) (by decide),
      Fin.val_zero, Fin.val_one, Fin.val_two, Nat.zero_lt_two, Nat.one_lt_two, lt_self_iff_false,
      ↓reduceIte, PhiWeight.eval_zero, zero_apply, zero_add, add_zero, J, D₁]
  have hpsi : (h ^ 3) • (exprb53Tableau.psi3 2).eval (h • J) v₂ =
      h • (exprb53Tableau.a 2 1).eval (h • J) ((((1 / 2 : ℝ) * h) ^ 2 / 2) • v₂) -
        (((9 / 10 : ℝ) * h) ^ 3) • phiSeries 3 (((9 / 10 : ℝ) * h) • J) v₂ := by
    rw [ExpRosenbrockTableau.psi3_eval, Fin.sum_univ_three]
    simp only [exprb53Tableau_c_one, exprb53Tableau_c_two,
      exprb53Tableau_a_of_ne (i := 2) (j := 0) (by decide), Fin.val_zero, Fin.val_one, Fin.val_two,
      Nat.zero_lt_two, Nat.one_lt_two, lt_self_iff_false, ↓reduceIte, PhiWeight.eval_zero,
      smul_zero, zero_add, add_zero, sub_apply, smul_apply, map_smul, smul_sub, smul_smul]
    congr 1 <;> congr 1 <;> ring
  rw [hst2, hpsi, map_sub, smul_sub]
  abel

/-! ### 5. Stiff Local Truncation Error $\mathcal{O}(h^6)$ and Global Order-5 Convergence -/

/-- Explicit stiffness-free local truncation error constant for `exprb53Tableau`, depending only
on semigroup parameters $(M, \max(\omega, 0), H)$ and smoothness bounds
$(M_3, M_5, B_{r_2}, B_{J_2}, B_{J_4}, L_2, B_K, C_{K_2}, C_{JK})$, independent of $\|J_n\|$. -/
noncomputable def exprb53LocalConst
    (M ω H M₃ M₅ B_r2 B_J2 B_J4 L₂ B_K C_K2 C_JK : ℝ) : ℝ :=
  let E₀ := M * Real.exp (max ω 0 * H)
  let C_Et1 := E₀ * M₃ / 384
  let C_E1 := E₀ * B_r2 / 48 + C_Et1 * H
  let C_D1 := M₃ / 48 + ((B_K / 2 + C_K2 / 4 * H) * C_E1 + L₂ / 2 * C_E1 ^ 2 * H ^ 2) * H
  let C_Et2 := E₀ * (144 / 125) * C_D1 + E₀ * M₃ * (9 / 10 : ℝ) ^ 4 / 24
  let C_E2 := 9 * E₀ * B_r2 / 400 + C_Et2 * H
  E₀ * M₅ / 720 + E₀ * (169 / 1200) * B_J4 / 24 +
    E₀ * ((11 / 2) * (1 / 2 : ℝ) ^ 5 + (625 / 486) * (9 / 10 : ℝ) ^ 5) * (M₅ / 120) +
    E₀ ^ 2 * ((1 / 2 : ℝ) * (5 / 4) / 48 + (9 / 10 : ℝ) * (275 / 972) * (9 / 400)) *
      C_JK * (B_r2 + B_J2) +
    E₀ * B_K * ((1 / 2 : ℝ) * (11 / 2) * C_Et1 + (9 / 10 : ℝ) * (625 / 486) * C_Et2) +
    E₀ * C_K2 * ((1 / 2 : ℝ) ^ 2 * (11 / 2) * C_E1 + (9 / 10 : ℝ) ^ 2 * (625 / 486) * C_E2) +
    E₀ * (L₂ / 2) * ((11 / 2) * C_E1 ^ 2 + (625 / 486) * C_E2 ^ 2) * H

/-- Definitional unfolding of `exprb53LocalConst`. -/
theorem exprb53LocalConst_def (M ω H M₃ M₅ B_r2 B_J2 B_J4 L₂ B_K C_K2 C_JK : ℝ) :
    exprb53LocalConst M ω H M₃ M₅ B_r2 B_J2 B_J4 L₂ B_K C_K2 C_JK =
      let E₀ := M * Real.exp (max ω 0 * H)
      let C_Et1 := E₀ * M₃ / 384
      let C_E1 := E₀ * B_r2 / 48 + C_Et1 * H
      let C_D1 := M₃ / 48 + ((B_K / 2 + C_K2 / 4 * H) * C_E1 + L₂ / 2 * C_E1 ^ 2 * H ^ 2) * H
      let C_Et2 := E₀ * (144 / 125) * C_D1 + E₀ * M₃ * (9 / 10 : ℝ) ^ 4 / 24
      let C_E2 := 9 * E₀ * B_r2 / 400 + C_Et2 * H
      E₀ * M₅ / 720 + E₀ * (169 / 1200) * B_J4 / 24 +
        E₀ * ((11 / 2) * (1 / 2 : ℝ) ^ 5 + (625 / 486) * (9 / 10 : ℝ) ^ 5) * (M₅ / 120) +
        E₀ ^ 2 * ((1 / 2 : ℝ) * (5 / 4) / 48 + (9 / 10 : ℝ) * (275 / 972) * (9 / 400)) *
          C_JK * (B_r2 + B_J2) +
        E₀ * B_K * ((1 / 2 : ℝ) * (11 / 2) * C_Et1 + (9 / 10 : ℝ) * (625 / 486) * C_Et2) +
        E₀ * C_K2 * ((1 / 2 : ℝ) ^ 2 * (11 / 2) * C_E1 + (9 / 10 : ℝ) ^ 2 * (625 / 486) * C_E2) +
        E₀ * (L₂ / 2) * ((11 / 2) * C_E1 ^ 2 + (625 / 486) * C_E2 ^ 2) * H := rfl

/-- Nonnegativity of `exprb53LocalConst` for nonnegative data parameters. -/
theorem exprb53LocalConst_nonneg {M ω H M₃ M₅ B_r2 B_J2 B_J4 L₂ B_K C_K2 C_JK : ℝ}
    (hM : 0 ≤ M) (hH : 0 ≤ H) (hM₃ : 0 ≤ M₃) (hM₅ : 0 ≤ M₅) (hBr2 : 0 ≤ B_r2)
    (hBJ2 : 0 ≤ B_J2) (hBJ4 : 0 ≤ B_J4) (hL₂ : 0 ≤ L₂) (hBK : 0 ≤ B_K)
    (hCK₂ : 0 ≤ C_K2) (hCJK : 0 ≤ C_JK) :
    0 ≤ exprb53LocalConst M ω H M₃ M₅ B_r2 B_J2 B_J4 L₂ B_K C_K2 C_JK := by
  rw [exprb53LocalConst_def]; positivity

private noncomputable def exprb53W3 : PhiWeight :=
  PhiWeight.phi (-(9 / 10)) 4 + PhiWeight.phi (42 / 5) 5 + PhiWeight.phi (-24) 6

private theorem exprb53_weight_norms {J : E →L[ℝ] E} {M ω h H : ℝ} (hM : 0 ≤ M) (hh : 0 ≤ h)
    (hhH : h ≤ H)
    (hexp : ∀ s ∈ Set.Icc (0 : ℝ) h, ‖NormedSpace.exp (s • J)‖ ≤ M * Real.exp (ω * s)) :
    let E₀ := M * Real.exp (max ω 0 * H)
    ‖(exprb53Tableau.b 1).eval (h • J)‖ ≤ E₀ * (11 / 2) ∧
      ‖(exprb53Tableau.b 2).eval (h • J)‖ ≤ E₀ * (625 / 486) ∧
      ‖(exprb53Tableau.a 2 1).eval (h • J)‖ ≤ E₀ * (144 / 125) ∧
      ‖(exprb53Tableau.b 1).shift.eval (h • J)‖ ≤ E₀ * (5 / 4) ∧
      ‖(exprb53Tableau.b 2).shift.eval (h • J)‖ ≤ E₀ * (275 / 972) ∧
      ‖exprb53W3.eval (h • J)‖ ≤ E₀ * (169 / 1200) ∧
      ‖(exprb53Tableau.psi3 1).eval (h • J)‖ ≤ E₀ / 48 ∧
      ‖(exprb53Tableau.psi3 2).eval (h • J)‖ ≤ 9 * E₀ / 400 := by
  dsimp only; set E₀ := M * Real.exp (max ω 0 * H)
  have hphi3 : ‖phiSeries 3 (((1 / 2 : ℝ) * h) • J)‖ ≤ E₀ / 6 := by
    have h1 := norm_phiSeries_smul_le_of_norm_exp_le hM (by positivity : 0 ≤ (1 / 2 : ℝ) * h)
      (fun s hs ↦ hexp s ⟨hs.1, hs.2.trans (by linarith)⟩) 3
    norm_num [Nat.factorial] at h1
    exact h1.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left (by linarith) (le_max_right ω 0))) hM) (by positivity))
  have hcb : ∀ (w : PhiWeight) (c : ℝ), w.HasNonnegScales → w.maxScale ≤ 1 → w.coeffBound = c →
      ‖w.eval (h • J)‖ ≤ E₀ * c := fun w c hw hmax hc ↦ by
    rw [← hc]
    exact (w.norm_eval_smul_le_of_norm_exp_le hw hM hh (fun s hs ↦
      hexp s ⟨hs.1, hs.2.trans (by nlinarith [w.maxScale_nonneg])⟩)).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_left (by nlinarith [w.maxScale_nonneg]) (le_max_right ω 0))) hM)
        w.coeffBound_nonneg)
  refine ⟨hcb _ _ (exprb53Tableau_hasNonnegScales.2 1)
      (by simp [exprb53Tableau_b_one, PhiWeight.maxScale_def])
      (by simp [exprb53Tableau_b_one, PhiWeight.coeffBound_def, Nat.factorial]; norm_num),
    hcb _ _ (exprb53Tableau_hasNonnegScales.2 2)
      (by simp [exprb53Tableau_b_two, PhiWeight.maxScale_def])
      (by simp [exprb53Tableau_b_two, PhiWeight.coeffBound_def, Nat.factorial]; norm_num),
    hcb _ _ (exprb53Tableau_hasNonnegScales.1 2 1)
      (by simp [exprb53Tableau_a_two_one, PhiWeight.maxScale_def]; norm_num)
      (by simp [exprb53Tableau_a_two_one, PhiWeight.coeffBound_def, Nat.factorial]; norm_num),
    hcb _ _ (PhiWeight.hasNonnegScales_shift (exprb53Tableau_hasNonnegScales.2 1))
      (by rw [PhiWeight.maxScale_shift]; simp [exprb53Tableau_b_one, PhiWeight.maxScale_def])
      (by simp [exprb53Tableau_b_one, PhiWeight.coeffBound_def, Nat.factorial]; norm_num),
    hcb _ _ (PhiWeight.hasNonnegScales_shift (exprb53Tableau_hasNonnegScales.2 2))
      (by rw [PhiWeight.maxScale_shift]; simp [exprb53Tableau_b_two, PhiWeight.maxScale_def])
      (by simp [exprb53Tableau_b_two, PhiWeight.coeffBound_def, Nat.factorial]; norm_num),
    hcb _ _ (PhiWeight.hasNonnegScales_add (PhiWeight.hasNonnegScales_add
        (PhiWeight.hasNonnegScales_phi zero_le_one) (PhiWeight.hasNonnegScales_phi zero_le_one))
        (PhiWeight.hasNonnegScales_phi zero_le_one))
      (by simp [exprb53W3, PhiWeight.maxScale_def])
      (by simp [exprb53W3, PhiWeight.coeffBound_def, Nat.factorial]; norm_num),
    ?_, ?_⟩
  · rw [exprb53_psi3_one_eval, norm_smul, Real.norm_eq_abs, smul_smul]; norm_num; linarith
  · rw [exprb53_psi3_two_eval, norm_smul, Real.norm_eq_abs, smul_smul]; norm_num; linarith

private theorem exprb53_step_error_decomp (F : E → E) (u : ℝ → E) (tₙ h : ℝ)
    (v₂ v₃ v₄ : E) (K : E →L[ℝ] E) :
    let J := ODE.rosenbrockJacobian F (u tₙ)
    let N := ODE.rosenbrockRemainder F (u tₙ)
    let r : ℝ → E := fun τ ↦ N (u (tₙ + τ))
    let U₁ := exprb53Tableau.stage F h (u tₙ) 1
    let U₂ := exprb53Tableau.stage F h (u tₙ) 2
    let E₁ := U₁ - u (tₙ + (1 / 2 : ℝ) * h)
    let E₂ := U₂ - u (tₙ + (9 / 10 : ℝ) * h)
    let Et₁ := E₁ - (h ^ 3) • (exprb53Tableau.psi3 1).eval (h • J) v₂
    let Et₂ := E₂ - (h ^ 3) • (exprb53Tableau.psi3 2).eval (h • J) v₂
    let R₅ : ℝ → E := fun τ ↦
      r τ - (r 0 + (τ ^ 2 / 2) • v₂ + (τ ^ 3 / 6) • v₃ + (τ ^ 4 / 24) • v₄)
    exprb53Tableau.step F h (u tₙ) - u (tₙ + h) =
      -(u (tₙ + h) - (NormedSpace.exp (h • J) (u tₙ) + h • phiSeries 1 (h • J) (r 0) +
        (h ^ 3) • phiSeries 3 (h • J) v₂ + (h ^ 4) • phiSeries 4 (h • J) v₃ +
        (h ^ 5) • phiSeries 5 (h • J) v₄)) +
      (h ^ 6 / 24) • exprb53W3.eval (h • J) (J v₄) +
      (h • (exprb53Tableau.b 1).eval (h • J) (R₅ ((1 / 2 : ℝ) * h)) +
        h • (exprb53Tableau.b 2).eval (h • J) (R₅ ((9 / 10 : ℝ) * h))) +
      (h ^ 6) • ∑ i : Fin 3, (exprb53Tableau.c i) •
        ((exprb53Tableau.b i).shift.eval (h • J)
          (J (K ((exprb53Tableau.psi3 i).eval (h • J) v₂)))) +
      (h • (exprb53Tableau.b 1).eval (h • J) (((1 / 2 : ℝ) * h) • K Et₁) +
        h • (exprb53Tableau.b 2).eval (h • J) (((9 / 10 : ℝ) * h) • K Et₂)) +
      (h • (exprb53Tableau.b 1).eval (h • J)
          ((fderiv ℝ F (u (tₙ + (1 / 2 : ℝ) * h)) - J - ((1 / 2 : ℝ) * h) • K) E₁) +
        h • (exprb53Tableau.b 2).eval (h • J)
          ((fderiv ℝ F (u (tₙ + (9 / 10 : ℝ) * h)) - J - ((9 / 10 : ℝ) * h) • K) E₂)) +
      (h • (exprb53Tableau.b 1).eval (h • J)
          (N U₁ - N (u (tₙ + (1 / 2 : ℝ) * h)) -
            (fderiv ℝ F (u (tₙ + (1 / 2 : ℝ) * h)) - J) E₁) +
        h • (exprb53Tableau.b 2).eval (h • J)
          (N U₂ - N (u (tₙ + (9 / 10 : ℝ) * h)) -
            (fderiv ℝ F (u (tₙ + (9 / 10 : ℝ) * h)) - J) E₂)) := by
  dsimp only
  set J := ODE.rosenbrockJacobian F (u tₙ); set N := ODE.rosenbrockRemainder F (u tₙ)
  set r : ℝ → E := fun τ ↦ N (u (tₙ + τ))
  set B₁ := (exprb53Tableau.b 1).eval (h • J); set B₂ := (exprb53Tableau.b 2).eval (h • J)
  set U₁ := exprb53Tableau.stage F h (u tₙ) 1; set U₂ := exprb53Tableau.stage F h (u tₙ) 2
  set E₁ := U₁ - u (tₙ + (1 / 2 : ℝ) * h); set E₂ := U₂ - u (tₙ + (9 / 10 : ℝ) * h)
  set Et₁ := E₁ - (h ^ 3) • (exprb53Tableau.psi3 1).eval (h • J) v₂
  set Et₂ := E₂ - (h ^ 3) • (exprb53Tableau.psi3 2).eval (h • J) v₂
  set R₅ : ℝ → E := fun τ ↦ r τ - (r 0 + (τ ^ 2 / 2) • v₂ + (τ ^ 3 / 6) • v₃ + (τ ^ 4 / 24) • v₄)
  have hstep : exprb53Tableau.step F h (u tₙ) = NormedSpace.exp (h • J) (u tₙ) +
      h • phiSeries 1 (h • J) (r 0) + h • B₁ (N U₁ - r 0) + h • B₂ (N U₂ - r 0) := by
    rw [ExpRosenbrockTableau.step_def, Fin.sum_univ_three, rosenbrock_euler_quadrature_eq]
    simp only [exprb53Tableau_b_zero, PhiWeight.eval_zero, zero_apply, zero_add,
      ExpRosenbrockTableau.stageDefect_def, smul_add, r, N, J, B₁, B₂, U₁, U₂, add_zero, add_assoc]
  have hD_split : ∀ (c : ℝ) (U E_c Et_c ψ_v : E), E_c = (h ^ 3) • ψ_v + Et_c →
      N U - r 0 = ((c * h) ^ 2 / 2) • v₂ + ((c * h) ^ 3 / 6) • v₃ + ((c * h) ^ 4 / 24) • v₄ +
        R₅ (c * h) + (c * h) • K ((h ^ 3) • ψ_v) + (c * h) • K Et_c +
        (fderiv ℝ F (u (tₙ + c * h)) - J - (c * h) • K) E_c +
        (N U - N (u (tₙ + c * h)) - (fderiv ℝ F (u (tₙ + c * h)) - J) E_c) := fun c U E_c Et_c ψ_v
          hE ↦ by
    simp only [R₅, r, sub_apply, smul_apply]
    rw [show K E_c = K ((h ^ 3) • ψ_v) + K Et_c by rw [hE, map_add], smul_add]; abel
  have h10 : h • B₁ ((((1 / 2 : ℝ) * h) ^ 2 / 2) • v₂) +
      h • B₂ ((((9 / 10 : ℝ) * h) ^ 2 / 2) • v₂) - (h ^ 3) • phiSeries 3 (h • J) v₂ = 0 := by
    refine sub_eq_zero.mpr ?_
    have h1 := congrArg (fun T : E →L[ℝ] E ↦ (h ^ 3 / 2) • T v₂)
      (by rw [exprb53_sum_pow_eval_univ 2 (h • J)]; norm_num :
        ((1 / 2 : ℝ) ^ 2) • B₁ + ((9 / 10 : ℝ) ^ 2) • B₂ = (2 : ℝ) • phiSeries 3 (h • J))
    simp only [add_apply, smul_apply, map_smul, smul_add, smul_smul] at h1 ⊢
    rw [show h * ((1 / 2 * h) ^ 2 / 2) = h ^ 3 / 2 * (1 / 2) ^ 2 by ring,
      show h * ((9 / 10 * h) ^ 2 / 2) = h ^ 3 / 2 * (9 / 10) ^ 2 by ring,
      show (h ^ 3 : ℝ) • phiSeries 3 (h • J) v₂ = (h ^ 3 / 2 * 2) • phiSeries 3 (h • J) v₂ by
        congr 1; ring]
    exact h1
  have h20 : h • B₁ ((((1 / 2 : ℝ) * h) ^ 3 / 6) • v₃) +
      h • B₂ ((((9 / 10 : ℝ) * h) ^ 3 / 6) • v₃) - (h ^ 4) • phiSeries 4 (h • J) v₃ = 0 := by
    refine sub_eq_zero.mpr ?_
    have h2 := congrArg (fun T : E →L[ℝ] E ↦ (h ^ 4 / 6) • T v₃)
      (by rw [exprb53_sum_pow_eval_univ 3 (h • J)]; norm_num :
        ((1 / 2 : ℝ) ^ 3) • B₁ + ((9 / 10 : ℝ) ^ 3) • B₂ = (6 : ℝ) • phiSeries 4 (h • J))
    simp only [add_apply, smul_apply, map_smul, smul_add, smul_smul] at h2 ⊢
    rw [show h * ((1 / 2 * h) ^ 3 / 6) = h ^ 4 / 6 * (1 / 2) ^ 3 by ring,
      show h * ((9 / 10 * h) ^ 3 / 6) = h ^ 4 / 6 * (9 / 10) ^ 3 by ring,
      show (h ^ 4 : ℝ) • phiSeries 4 (h • J) v₃ = (h ^ 4 / 6 * 6) • phiSeries 4 (h • J) v₃ by
        congr 1; ring]
    exact h2
  have hc3 : h • B₁ ((((1 / 2 : ℝ) * h) ^ 4 / 24) • v₄) +
      h • B₂ ((((9 / 10 : ℝ) * h) ^ 4 / 24) • v₄) - (h ^ 5) • phiSeries 5 (h • J) v₄ =
      (h ^ 6 / 24) • exprb53W3.eval (h • J) (J v₄) := by
    have h3 := congrArg (fun T : E →L[ℝ] E ↦ (h ^ 5 / 24) • T v₄)
      (exprb53_weak_cond3_factorization (h • J))
    have hW3 : (-(9 / 10 : ℝ)) • phiSeries 4 (h • J) + (42 / 5 : ℝ) • phiSeries 5 (h • J) -
        (24 : ℝ) • phiSeries 6 (h • J) = exprb53W3.eval (h • J) := by
      simp only [exprb53W3, PhiWeight.eval_add, PhiWeight.eval_phi, one_smul, neg_smul,
        sub_eq_add_neg]
    have hcm := congrArg (fun T : E →L[ℝ] E ↦ T v₄) (exprb53W3.commute_eval_smul_self h J).eq
    simp only [mul_apply_eq_comp] at hcm; rw [hW3] at h3
    simp only [sub_apply, add_apply, smul_apply, mul_apply_eq_comp, map_smul, smul_sub, smul_add,
      smul_smul, ← hcm, B₁, B₂] at h3 ⊢
    rw [show h * ((1 / 2 * h) ^ 4 / 24) = h ^ 5 / 24 * (1 / 2) ^ 4 by ring,
      show h * ((9 / 10 * h) ^ 4 / 24) = h ^ 5 / 24 * (9 / 10) ^ 4 by ring,
      show (h ^ 5 : ℝ) • phiSeries 5 (h • J) v₄ = (h ^ 5 / 24 * 24) • phiSeries 5 (h • J) v₄ by
        congr 1; ring,
      show h ^ 6 / 24 = h ^ 5 / 24 * h by ring]
    exact h3
  have hc4 : h • B₁ (((1 / 2 : ℝ) * h) • K ((h ^ 3) • (exprb53Tableau.psi3 1).eval (h • J) v₂)) +
      h • B₂ (((9 / 10 : ℝ) * h) • K ((h ^ 3) • (exprb53Tableau.psi3 2).eval (h • J) v₂)) =
      (h ^ 6) • ∑ i : Fin 3, (exprb53Tableau.c i) •
        ((exprb53Tableau.b i).shift.eval (h • J)
          (J (K ((exprb53Tableau.psi3 i).eval (h • J) v₂)))) := by
    have h4 := congrArg (fun T : E →L[ℝ] E ↦ (h ^ 5) • T v₂)
      (exprb53_weak_cond4_factorization (h • J) K)
    simp only [Fin.sum_univ_three, exprb53Tableau_c_zero, exprb53Tableau_c_one,
      exprb53Tableau_c_two, exprb53Tableau_b_zero, PhiWeight.shift_zero, PhiWeight.eval_zero,
      zero_smul, zero_add, add_apply, smul_apply, mul_apply_eq_comp, map_add, map_smul,
      smul_add, smul_smul] at h4 ⊢
    have hcm1 := congrArg (fun T : E →L[ℝ] E ↦ T (K ((exprb53Tableau.psi3 1).eval (h • J) v₂)))
      ((exprb53Tableau.b 1).shift.commute_eval_smul_self h J).eq
    have hcm2 := congrArg (fun T : E →L[ℝ] E ↦ T (K ((exprb53Tableau.psi3 2).eval (h • J) v₂)))
      ((exprb53Tableau.b 2).shift.commute_eval_smul_self h J).eq
    simp only [mul_apply_eq_comp] at hcm1 hcm2
    rw [← hcm1, ← hcm2] at h4
    simp only [B₁, B₂]
    rw [show h * (1 / 2 * h * h ^ 3) = h ^ 5 * (1 / 2) by ring,
      show h * (9 / 10 * h * h ^ 3) = h ^ 5 * (9 / 10) by ring,
      show h ^ 6 * (1 / 2) = h ^ 5 * (1 / 2 * h) by ring,
      show h ^ 6 * (9 / 10) = h ^ 5 * (9 / 10 * h) by ring]
    exact h4
  rw [hstep, hD_split (1 / 2) U₁ E₁ Et₁ _ (by simp only [Et₁]; abel),
    hD_split (9 / 10) U₂ E₂ Et₂ _ (by simp only [Et₂]; abel)]
  simp only [map_add, smul_add]
  rw [← hc3, ← hc4]
  apply sub_eq_zero.mp
  calc _ = (h • B₁ ((((1 / 2 : ℝ) * h) ^ 2 / 2) • v₂) +
            h • B₂ ((((9 / 10 : ℝ) * h) ^ 2 / 2) • v₂) - (h ^ 3) • phiSeries 3 (h • J) v₂) +
          (h • B₁ ((((1 / 2 : ℝ) * h) ^ 3 / 6) • v₃) +
            h • B₂ ((((9 / 10 : ℝ) * h) ^ 3 / 6) • v₃) - (h ^ 4) • phiSeries 4 (h • J) v₃) := by
          abel
    _ = 0 := by rw [h10, h20, add_zero]

private theorem exprb53_step_combine_bounds
    {F : E → E} {u r₂ r₃ r₄ : ℝ → E} {K : E →L[ℝ] E}
    {tₙ h H M ω M₃ M₅ B_r2 B_J2 B_J4 L₂ B_K C_K2 C_JK : ℝ}
    (hh : 0 ≤ h) (hhH : h ≤ H) (hM : 0 ≤ M) (hL₂_nn : 0 ≤ L₂) (hCK₂_nn : 0 ≤ C_K2)
    (hCJK_nn : 0 ≤ C_JK)
    (hdiff : ∀ z : E, DifferentiableAt ℝ F z)
    (hL₂ : ∀ z w : E, ‖fderiv ℝ F z - fderiv ℝ F w‖ ≤ L₂ * ‖z - w‖)
    (hM₃_nn : 0 ≤ M₃)
    (hBr2 : ‖r₂ 0‖ ≤ B_r2)
    (hBJ2 : ‖ODE.rosenbrockJacobian F (u tₙ) (r₂ 0)‖ ≤ B_J2)
    (hBJ4 : ‖ODE.rosenbrockJacobian F (u tₙ) (r₄ 0)‖ ≤ B_J4)
    (hBK : ‖K‖ ≤ B_K)
    (hK : ∀ τ ∈ Set.Icc (0 : ℝ) h,
      ‖fderiv ℝ F (u (tₙ + τ)) - ODE.rosenbrockJacobian F (u tₙ) - τ • K‖ ≤ C_K2 * τ ^ 2)
    (hJK : ∀ v : E, ‖ODE.rosenbrockJacobian F (u tₙ) (K v)‖ ≤
      C_JK * (‖v‖ + ‖ODE.rosenbrockJacobian F (u tₙ) v‖))
    (hb1 : ‖(exprb53Tableau.b 1).eval (h • ODE.rosenbrockJacobian F (u tₙ))‖ ≤
      (M * Real.exp (max ω 0 * H)) * (11 / 2))
    (hb2 : ‖(exprb53Tableau.b 2).eval (h • ODE.rosenbrockJacobian F (u tₙ))‖ ≤
      (M * Real.exp (max ω 0 * H)) * (625 / 486))
    (ha21 : ‖(exprb53Tableau.a 2 1).eval (h • ODE.rosenbrockJacobian F (u tₙ))‖ ≤
      (M * Real.exp (max ω 0 * H)) * (144 / 125))
    (hbs1 : ‖(exprb53Tableau.b 1).shift.eval (h • ODE.rosenbrockJacobian F (u tₙ))‖ ≤
      (M * Real.exp (max ω 0 * H)) * (5 / 4))
    (hbs2 : ‖(exprb53Tableau.b 2).shift.eval (h • ODE.rosenbrockJacobian F (u tₙ))‖ ≤
      (M * Real.exp (max ω 0 * H)) * (275 / 972))
    (hW3 : ‖exprb53W3.eval (h • ODE.rosenbrockJacobian F (u tₙ))‖ ≤
      (M * Real.exp (max ω 0 * H)) * (169 / 1200))
    (hpsi1 : ‖(exprb53Tableau.psi3 1).eval (h • ODE.rosenbrockJacobian F (u tₙ))‖ ≤
      (M * Real.exp (max ω 0 * H)) / 48)
    (hpsi2 : ‖(exprb53Tableau.psi3 2).eval (h • ODE.rosenbrockJacobian F (u tₙ))‖ ≤
      9 * (M * Real.exp (max ω 0 * H)) / 400)
    (hR5_le : ∀ {c : ℝ}, 0 ≤ c → c ≤ 1 →
      ‖ODE.rosenbrockRemainder F (u tₙ) (u (tₙ + c * h)) -
        (ODE.rosenbrockRemainder F (u tₙ) (u (tₙ + 0)) + ((c * h) ^ 2 / 2) • r₂ 0 +
          ((c * h) ^ 3 / 6) • r₃ 0 + ((c * h) ^ 4 / 24) • r₄ 0)‖ ≤ M₅ / 120 * (c * h) ^ 5)
    (hR3_half : ‖ODE.rosenbrockRemainder F (u tₙ) (u (tₙ + (1 / 2 : ℝ) * h)) -
      (ODE.rosenbrockRemainder F (u tₙ) (u (tₙ + 0)) + (((1 / 2 : ℝ) * h) ^ 2 / 2) • r₂ 0)‖ ≤
      M₃ / 48 * h ^ 3)
    (hρ6 : ‖u (tₙ + h) - (NormedSpace.exp (h • ODE.rosenbrockJacobian F (u tₙ)) (u tₙ) +
      h • phiSeries 1 (h • ODE.rosenbrockJacobian F (u tₙ))
        (ODE.rosenbrockRemainder F (u tₙ) (u (tₙ + 0))) +
      (h ^ 3) • phiSeries 3 (h • ODE.rosenbrockJacobian F (u tₙ)) (r₂ 0) +
      (h ^ 4) • phiSeries 4 (h • ODE.rosenbrockJacobian F (u tₙ)) (r₃ 0) +
      (h ^ 5) • phiSeries 5 (h • ODE.rosenbrockJacobian F (u tₙ)) (r₄ 0))‖ ≤
      (M * Real.exp (max ω 0 * H)) * M₅ / 720 * h ^ 6)
    (hρ4 : ∀ {c : ℝ}, 0 ≤ c → c ≤ 1 →
      ‖u (tₙ + c * h) - (NormedSpace.exp ((c * h) • ODE.rosenbrockJacobian F (u tₙ)) (u tₙ) +
        (c * h) • phiSeries 1 ((c * h) • ODE.rosenbrockJacobian F (u tₙ))
          (ODE.rosenbrockRemainder F (u tₙ) (u (tₙ + 0))) +
        ((c * h) ^ 3) • phiSeries 3 ((c * h) • ODE.rosenbrockJacobian F (u tₙ)) (r₂ 0))‖ ≤
      (M * Real.exp (max ω 0 * H)) * M₃ / 24 * (c * h) ^ 4) :
    ‖exprb53Tableau.step F h (u tₙ) - u (tₙ + h)‖ ≤
      exprb53LocalConst M ω H M₃ M₅ B_r2 B_J2 B_J4 L₂ B_K C_K2 C_JK * h ^ 6 := by
  set J := ODE.rosenbrockJacobian F (u tₙ); set N := ODE.rosenbrockRemainder F (u tₙ)
  set r : ℝ → E := fun τ ↦ N (u (tₙ + τ)); set E₀ := M * Real.exp (max ω 0 * H)
  have hH_nn : 0 ≤ H := hh.trans hhH
  have hE₀_nn : 0 ≤ E₀ := by positivity
  have hBr2_nn : 0 ≤ B_r2 := (norm_nonneg _).trans hBr2
  have hBJ2_nn : 0 ≤ B_J2 := (norm_nonneg _).trans hBJ2
  have hBJ4_nn : 0 ≤ B_J4 := (norm_nonneg _).trans hBJ4
  have hBK_nn : 0 ≤ B_K := (norm_nonneg _).trans hBK
  set U₁ := exprb53Tableau.stage F h (u tₙ) 1; set U₂ := exprb53Tableau.stage F h (u tₙ) 2
  set E₁ := U₁ - u (tₙ + (1 / 2 : ℝ) * h); set E₂ := U₂ - u (tₙ + (9 / 10 : ℝ) * h)
  set Et₁ := E₁ - (h ^ 3) • (exprb53Tableau.psi3 1).eval (h • J) (r₂ 0)
  set Et₂ := E₂ - (h ^ 3) • (exprb53Tableau.psi3 2).eval (h • J) (r₂ 0)
  set C_Et1 := E₀ * M₃ / 384; set C_E1 := E₀ * B_r2 / 48 + C_Et1 * H
  set C_D1 := M₃ / 48 + ((B_K / 2 + C_K2 / 4 * H) * C_E1 + L₂ / 2 * C_E1 ^ 2 * H ^ 2) * H
  set C_Et2 := E₀ * (144 / 125) * C_D1 + E₀ * M₃ * (9 / 10 : ℝ) ^ 4 / 24
  set C_E2 := 9 * E₀ * B_r2 / 400 + C_Et2 * H
  have hEt1 : ‖Et₁‖ ≤ C_Et1 * h ^ 4 := by
    have heq := exprb53_stage1_sub_exact_eq F u tₙ h (r₂ 0)
    rw [show Et₁ = -(u (tₙ + (1 / 2 : ℝ) * h) - (NormedSpace.exp (((1 / 2 : ℝ) * h) • J) (u tₙ) +
        ((1 / 2 : ℝ) * h) • phiSeries 1 (((1 / 2 : ℝ) * h) • J) (r 0) +
        (((1 / 2 : ℝ) * h) ^ 3) • phiSeries 3 (((1 / 2 : ℝ) * h) • J) (r₂ 0))) by
      simp only [Et₁, E₁, U₁, r, N, J, add_zero]; rw [heq]; abel, norm_neg]
    exact (hρ4 (by norm_num) (by norm_num)).trans_eq (by dsimp only [C_Et1]; ring)
  have hE1 : ‖E₁‖ ≤ C_E1 * h ^ 3 := by
    rw [show E₁ = (h ^ 3) • (exprb53Tableau.psi3 1).eval (h • J) (r₂ 0) + Et₁ by
      simp only [Et₁]; abel]
    have h2 : ‖Et₁‖ ≤ (C_Et1 * H) * h ^ 3 := calc
      ‖Et₁‖ ≤ C_Et1 * h * h ^ 3 := hEt1.trans_eq (by ring)
      _ ≤ (C_Et1 * H) * h ^ 3 := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hhH (by positivity)) (pow_nonneg hh 3)
    exact ((norm_add_le _ _).trans (add_le_add
      (norm_smul_op_le (pow_nonneg hh 3) (by positivity) hpsi1 hBr2) h2)).trans_eq
      (by dsimp only [C_E1, E₀]; ring)
  have hD1 : ‖exprb53Tableau.stageDefect F h (u tₙ) 1 - (((1 / 2 : ℝ) * h) ^ 2 / 2) • r₂ 0‖ ≤
      C_D1 * h ^ 3 := by
    rw [show exprb53Tableau.stageDefect F h (u tₙ) 1 - (((1 / 2 : ℝ) * h) ^ 2 / 2) • r₂ 0 =
        (r ((1 / 2 : ℝ) * h) - (r 0 + (((1 / 2 : ℝ) * h) ^ 2 / 2) • r₂ 0)) +
          (fderiv ℝ F (u (tₙ + (1 / 2 : ℝ) * h)) - J) E₁ +
          (N U₁ - N (u (tₙ + (1 / 2 : ℝ) * h)) - (fderiv ℝ F (u (tₙ + (1 / 2 : ℝ) * h)) - J) E₁)
        by simp only [ExpRosenbrockTableau.stageDefect_def, r, N, U₁, add_zero]; abel]
    have hDF1 : ‖fderiv ℝ F (u (tₙ + (1 / 2 : ℝ) * h)) - J‖ ≤ (B_K / 2 + C_K2 / 4 * H) * h := by
      have hK1 := hK ((1 / 2 : ℝ) * h) ⟨by positivity, by linarith⟩
      have htri : ‖fderiv ℝ F (u (tₙ + (1 / 2 : ℝ) * h)) - J‖ ≤ ‖((1 / 2 : ℝ) * h) • K‖ +
          ‖fderiv ℝ F (u (tₙ + (1 / 2 : ℝ) * h)) - J - ((1 / 2 : ℝ) * h) • K‖ := by
        simpa only [add_sub_cancel] using norm_add_le (((1 / 2 : ℝ) * h) • K)
          (fderiv ℝ F (u (tₙ + (1 / 2 : ℝ) * h)) - J - ((1 / 2 : ℝ) * h) • K)
      rw [norm_smul, Real.norm_of_nonneg (by positivity)] at htri
      have hq : C_K2 * ((1 / 2 : ℝ) * h) ^ 2 ≤ C_K2 / 4 * H * h := by
        rw [show C_K2 * ((1 / 2 : ℝ) * h) ^ 2 = (C_K2 / 4 * h) * h by ring]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hhH (by positivity)) hh
      linarith [mul_le_mul_of_nonneg_left hBK (by positivity : 0 ≤ (1 / 2 : ℝ) * h)]
    have hlin1 : ‖(fderiv ℝ F (u (tₙ + (1 / 2 : ℝ) * h)) - J) E₁‖ ≤
        ((B_K / 2 + C_K2 / 4 * H) * C_E1 * H) * h ^ 3 := calc
      _ ≤ ((B_K / 2 + C_K2 / 4 * H) * C_E1) * h * h ^ 3 :=
          ((ContinuousLinearMap.le_opNorm _ _).trans
            (mul_le_mul hDF1 hE1 (norm_nonneg _) (by positivity))).trans_eq (by ring)
      _ ≤ _ := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hhH (by positivity)) (pow_nonneg hh 3)
    have hQ1 : ‖N U₁ - N (u (tₙ + (1 / 2 : ℝ) * h)) -
        (fderiv ℝ F (u (tₙ + (1 / 2 : ℝ) * h)) - J) E₁‖ ≤ (L₂ / 2 * C_E1 ^ 2 * H ^ 3) * h ^ 3 :=
      calc _ ≤ (L₂ / 2 * C_E1 ^ 2) * h ^ 3 * h ^ 3 :=
          ((norm_rem_sub_fderiv_le hdiff hL₂).trans (mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (norm_nonneg _) hE1 2) (by positivity))).trans_eq (by ring)
      _ ≤ (L₂ / 2 * C_E1 ^ 2 * H ^ 3) * h ^ 3 := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hh hhH 3) (by positivity)) (pow_nonneg hh 3)
    exact ((norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans
      (add_le_add hR3_half hlin1)) hQ1)).trans_eq (by dsimp only [C_D1]; ring)
  have hEt2 : ‖Et₂‖ ≤ C_Et2 * h ^ 4 := by
    have heq := exprb53_stage2_sub_exact_eq F u tₙ h (r₂ 0)
    rw [show Et₂ = h • (exprb53Tableau.a 2 1).eval (h • J)
          (exprb53Tableau.stageDefect F h (u tₙ) 1 - (((1 / 2 : ℝ) * h) ^ 2 / 2) • r₂ 0) -
        (u (tₙ + (9 / 10 : ℝ) * h) - (NormedSpace.exp (((9 / 10 : ℝ) * h) • J) (u tₙ) +
          ((9 / 10 : ℝ) * h) • phiSeries 1 (((9 / 10 : ℝ) * h) • J) (r 0) +
          (((9 / 10 : ℝ) * h) ^ 3) • phiSeries 3 (((9 / 10 : ℝ) * h) • J) (r₂ 0))) by
      simp only [Et₂, E₂, U₂, r, N, J, add_zero]; rw [heq]; abel]
    exact ((norm_sub_le _ _).trans (add_le_add (norm_smul_op_le hh (by positivity) ha21 hD1)
      (hρ4 (by norm_num) (by norm_num)))).trans_eq (by dsimp only [C_Et2, E₀]; ring)
  have hE2 : ‖E₂‖ ≤ C_E2 * h ^ 3 := by
    rw [show E₂ = (h ^ 3) • (exprb53Tableau.psi3 2).eval (h • J) (r₂ 0) + Et₂ by
      simp only [Et₂]; abel]
    have h2 : ‖Et₂‖ ≤ (C_Et2 * H) * h ^ 3 := calc
      ‖Et₂‖ ≤ C_Et2 * h * h ^ 3 := hEt2.trans_eq (by ring)
      _ ≤ (C_Et2 * H) * h ^ 3 := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hhH (by positivity)) (pow_nonneg hh 3)
    exact ((norm_add_le _ _).trans (add_le_add
      (norm_smul_op_le (pow_nonneg hh 3) (by positivity) hpsi2 hBr2) h2)).trans_eq
      (by dsimp only [C_E2, E₀]; ring)
  rw [exprb53_step_error_decomp F u tₙ h (r₂ 0) (r₃ 0) (r₄ 0) K]
  have hT1 : ‖-(u (tₙ + h) - (NormedSpace.exp (h • J) (u tₙ) + h • phiSeries 1 (h • J) (r 0) +
      (h ^ 3) • phiSeries 3 (h • J) (r₂ 0) + (h ^ 4) • phiSeries 4 (h • J) (r₃ 0) +
      (h ^ 5) • phiSeries 5 (h • J) (r₄ 0)))‖ ≤ E₀ * M₅ / 720 * h ^ 6 := by
    rw [norm_neg]; exact hρ6
  have hT2 : ‖(h ^ 6 / 24) • exprb53W3.eval (h • J) (J (r₄ 0))‖ ≤
      E₀ * (169 / 1200) * B_J4 / 24 * h ^ 6 :=
    (norm_smul_op_le (by positivity) (by positivity) hW3 hBJ4).trans_eq (by dsimp only [E₀]; ring)
  have hT3 : ‖h • (exprb53Tableau.b 1).eval (h • J)
          (r ((1 / 2 : ℝ) * h) - (r 0 + (((1 / 2 : ℝ) * h) ^ 2 / 2) • r₂ 0 +
            (((1 / 2 : ℝ) * h) ^ 3 / 6) • r₃ 0 + (((1 / 2 : ℝ) * h) ^ 4 / 24) • r₄ 0)) +
        h • (exprb53Tableau.b 2).eval (h • J)
          (r ((9 / 10 : ℝ) * h) - (r 0 + (((9 / 10 : ℝ) * h) ^ 2 / 2) • r₂ 0 +
            (((9 / 10 : ℝ) * h) ^ 3 / 6) • r₃ 0 + (((9 / 10 : ℝ) * h) ^ 4 / 24) • r₄ 0))‖ ≤
      E₀ * ((11 / 2) * (1 / 2 : ℝ) ^ 5 + (625 / 486) * (9 / 10 : ℝ) ^ 5) * (M₅ / 120) * h ^ 6 :=
    (norm_pair_smul_op_le hh (by positivity) (by positivity) hb1 hb2
      (hR5_le (c := 1 / 2) (by norm_num) (by norm_num))
      (hR5_le (c := 9 / 10) (by norm_num) (by norm_num))).trans_eq (by dsimp only [E₀]; ring)
  have hT4 : ‖(h ^ 6) • ∑ i : Fin 3, (exprb53Tableau.c i) •
        ((exprb53Tableau.b i).shift.eval (h • J)
          (J (K ((exprb53Tableau.psi3 i).eval (h • J) (r₂ 0)))))‖ ≤
      E₀ ^ 2 * ((1 / 2 : ℝ) * (5 / 4) / 48 + (9 / 10 : ℝ) * (275 / 972) * (9 / 400)) *
        C_JK * (B_r2 + B_J2) * h ^ 6 := by
    rw [norm_smul, Real.norm_of_nonneg (pow_nonneg hh 6), Fin.sum_univ_three]
    simp only [exprb53Tableau_c_zero, exprb53Tableau_c_one, exprb53Tableau_c_two, zero_smul,
      zero_add]
    have hJK_psi : ∀ (i : Fin 3) (Bψ : ℝ), 0 ≤ Bψ → ‖(exprb53Tableau.psi3 i).eval (h • J)‖ ≤ Bψ →
        ‖J (K ((exprb53Tableau.psi3 i).eval (h • J) (r₂ 0)))‖ ≤ C_JK * (Bψ * (B_r2 + B_J2)) := by
      intro i Bψ hBψ_nn hBψ
      have hcm := congrArg (fun T : E →L[ℝ] E ↦ T (r₂ 0))
        ((exprb53Tableau.psi3 i).commute_eval_smul_self h J).eq
      simp only [mul_apply_eq_comp] at hcm
      refine (hJK _).trans (mul_le_mul_of_nonneg_left ?_ hCJK_nn); rw [← hcm]
      linarith [(ContinuousLinearMap.le_opNorm _ (r₂ 0)).trans
          (mul_le_mul hBψ hBr2 (norm_nonneg _) hBψ_nn),
        (ContinuousLinearMap.le_opNorm _ (J (r₂ 0))).trans
          (mul_le_mul hBψ hBJ2 (norm_nonneg _) hBψ_nn)]
    exact (mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add
      (norm_smul_op_le (by norm_num) (by positivity) hbs1 (hJK_psi 1 _ (by positivity) hpsi1))
      (norm_smul_op_le (by norm_num) (by positivity) hbs2 (hJK_psi 2 _ (by positivity) hpsi2))))
      (pow_nonneg hh 6)).trans_eq (by dsimp only [E₀]; ring)
  have hT5 : ‖h • (exprb53Tableau.b 1).eval (h • J) (((1 / 2 : ℝ) * h) • K Et₁) +
        h • (exprb53Tableau.b 2).eval (h • J) (((9 / 10 : ℝ) * h) • K Et₂)‖ ≤
      E₀ * B_K * ((1 / 2 : ℝ) * (11 / 2) * C_Et1 + (9 / 10 : ℝ) * (625 / 486) * C_Et2) * h ^ 6 :=
    (norm_pair_smul_op_le hh (by positivity) (by positivity) hb1 hb2
      (norm_smul_op_le (a := (1 / 2 : ℝ) * h) (by positivity) hBK_nn hBK hEt1)
      (norm_smul_op_le (a := (9 / 10 : ℝ) * h) (by positivity) hBK_nn hBK hEt2)).trans_eq
      (by dsimp only [E₀]; ring)
  have hT6 : ‖h • (exprb53Tableau.b 1).eval (h • J)
          ((fderiv ℝ F (u (tₙ + (1 / 2 : ℝ) * h)) - J - ((1 / 2 : ℝ) * h) • K) E₁) +
        h • (exprb53Tableau.b 2).eval (h • J)
          ((fderiv ℝ F (u (tₙ + (9 / 10 : ℝ) * h)) - J - ((9 / 10 : ℝ) * h) • K) E₂)‖ ≤
      E₀ * C_K2 * ((1 / 2 : ℝ) ^ 2 * (11 / 2) * C_E1 +
        (9 / 10 : ℝ) ^ 2 * (625 / 486) * C_E2) * h ^ 6 :=
    (norm_pair_smul_op_le hh (by positivity) (by positivity) hb1 hb2
      ((ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul
        (hK ((1 / 2 : ℝ) * h) ⟨by positivity, by linarith⟩) hE1 (norm_nonneg _) (by positivity)))
      ((ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul
        (hK ((9 / 10 : ℝ) * h) ⟨by positivity, by linarith⟩) hE2 (norm_nonneg _) (by positivity))))
      |>.trans_eq (by dsimp only [E₀]; ring)
  have hT7 : ‖h • (exprb53Tableau.b 1).eval (h • J)
          (N U₁ - N (u (tₙ + (1 / 2 : ℝ) * h)) -
            (fderiv ℝ F (u (tₙ + (1 / 2 : ℝ) * h)) - J) E₁) +
        h • (exprb53Tableau.b 2).eval (h • J)
          (N U₂ - N (u (tₙ + (9 / 10 : ℝ) * h)) -
            (fderiv ℝ F (u (tₙ + (9 / 10 : ℝ) * h)) - J) E₂)‖ ≤
      E₀ * (L₂ / 2) * ((11 / 2) * C_E1 ^ 2 + (625 / 486) * C_E2 ^ 2) * H * h ^ 6 :=
    ((norm_pair_smul_op_le hh (by positivity) (by positivity) hb1 hb2
      ((norm_rem_sub_fderiv_le hdiff hL₂).trans
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hE1 2) (by positivity)))
      ((norm_rem_sub_fderiv_le hdiff hL₂).trans
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hE2 2) (by positivity))))
      |>.trans_eq (by dsimp only [E₀]; ring)).trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hhH (by positivity)) (pow_nonneg hh 6))
  have htot := (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add
    ((norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add
      ((norm_add_le _ _).trans (add_le_add
        ((norm_add_le _ _).trans (add_le_add hT1 hT2)) hT3)) hT4)) hT5)) hT6)) hT7)
  refine htot.trans_eq ?_
  rw [← add_mul, ← add_mul, ← add_mul, ← add_mul, ← add_mul, ← add_mul]
  rfl

/-- **Stiff local truncation error $\mathcal{O}(h^6)$ for `exprb53`**: combining strong Conditions 1
and 2, `exprb53_weak_cond3_factorization`, and `exprb53_weak_cond4_factorization`, one step of
`exprb53Tableau` from $u(t_n)$ obeys
$\|\Phi_{\mathrm{exprb53}, F, h}(u(t_n)) - u(t_n + h)\| \le C_{\mathrm{loc}} h^6$
with explicit stiffness-free constant `exprb53LocalConst` independent of $\|J_n\|$. -/
theorem norm_exprb53_step_sub_exact_le
    {F : E → E} {u r₁ r₂ r₃ r₄ r₅ : ℝ → E} {K : E →L[ℝ] E}
    {tₙ h H M ω M₃ M₅ B_r2 B_J2 B_J4 L₂ B_K C_K2 C_JK : ℝ}
    (hh : 0 ≤ h) (hhH : h ≤ H) (hM : 0 ≤ M) (hL₂_nn : 0 ≤ L₂) (hCK₂_nn : 0 ≤ C_K2)
    (hCJK_nn : 0 ≤ C_JK)
    (hdiff : ∀ z : E, DifferentiableAt ℝ F z)
    (hL₂ : ∀ z w : E, ‖fderiv ℝ F z - fderiv ℝ F w‖ ≤ L₂ * ‖z - w‖)
    (hu : ∀ s ∈ Set.Icc (0 : ℝ) h, HasDerivAt u (F (u (tₙ + s))) (tₙ + s))
    (hr₁ : ∀ s ∈ Set.Icc (0 : ℝ) h,
      HasDerivAt (fun τ ↦ ODE.rosenbrockRemainder F (u tₙ) (u (tₙ + τ))) (r₁ s) s)
    (hr₂ : ∀ s ∈ Set.Icc (0 : ℝ) h, HasDerivAt r₁ (r₂ s) s)
    (hr₃ : ∀ s ∈ Set.Icc (0 : ℝ) h, HasDerivAt r₂ (r₃ s) s)
    (hr₄ : ∀ s ∈ Set.Icc (0 : ℝ) h, HasDerivAt r₃ (r₄ s) s)
    (hr₅ : ∀ s ∈ Set.Icc (0 : ℝ) h, HasDerivAt r₄ (r₅ s) s)
    (hcont₅ : ContinuousOn r₅ (Set.Icc (0 : ℝ) h))
    (hM₃ : ∀ s ∈ Set.Icc (0 : ℝ) h, ‖r₃ s‖ ≤ M₃)
    (hM₅ : ∀ s ∈ Set.Icc (0 : ℝ) h, ‖r₅ s‖ ≤ M₅)
    (hBr2 : ‖r₂ 0‖ ≤ B_r2)
    (hBJ2 : ‖ODE.rosenbrockJacobian F (u tₙ) (r₂ 0)‖ ≤ B_J2)
    (hBJ4 : ‖ODE.rosenbrockJacobian F (u tₙ) (r₄ 0)‖ ≤ B_J4)
    (hBK : ‖K‖ ≤ B_K)
    (hK : ∀ τ ∈ Set.Icc (0 : ℝ) h,
      ‖fderiv ℝ F (u (tₙ + τ)) - ODE.rosenbrockJacobian F (u tₙ) - τ • K‖ ≤ C_K2 * τ ^ 2)
    (hJK : ∀ v : E, ‖ODE.rosenbrockJacobian F (u tₙ) (K v)‖ ≤
      C_JK * (‖v‖ + ‖ODE.rosenbrockJacobian F (u tₙ) v‖))
    (hexp : ∀ s ∈ Set.Icc (0 : ℝ) h,
      ‖NormedSpace.exp (s • ODE.rosenbrockJacobian F (u tₙ))‖ ≤ M * Real.exp (ω * s)) :
    ‖exprb53Tableau.step F h (u tₙ) - u (tₙ + h)‖ ≤
      exprb53LocalConst M ω H M₃ M₅ B_r2 B_J2 B_J4 L₂ B_K C_K2 C_JK * h ^ 6 := by
  set J := ODE.rosenbrockJacobian F (u tₙ); set N := ODE.rosenbrockRemainder F (u tₙ)
  set r : ℝ → E := fun τ ↦ N (u (tₙ + τ)); set E₀ := M * Real.exp (max ω 0 * H)
  have hM₃_nn : 0 ≤ M₃ := (norm_nonneg (r₃ 0)).trans (hM₃ 0 ⟨le_rfl, hh⟩)
  have hM₅_nn : 0 ≤ M₅ := (norm_nonneg (r₅ 0)).trans (hM₅ 0 ⟨le_rfl, hh⟩)
  have hr10 : r₁ 0 = 0 := (hr₁ 0 ⟨le_rfl, hh⟩).unique (ODE.hasDerivAt_rosenbrockRemainder_comp_zero
    (hdiff (u tₙ)) (by simpa only [add_zero] using (hu 0 ⟨le_rfl, hh⟩).differentiableAt))
  have hcont₃ : ContinuousOn r₃ (Set.Icc (0 : ℝ) h) :=
    fun s hs ↦ (hr₄ s hs).continuousAt.continuousWithinAt
  obtain ⟨hb1, hb2, ha21, hbs1, hbs2, hW3, hpsi1, hpsi2⟩ := exprb53_weight_norms hM hh hhH hexp
  have hR5_le : ∀ {c : ℝ}, 0 ≤ c → c ≤ 1 →
      ‖r (c * h) - (r 0 + ((c * h) ^ 2 / 2) • r₂ 0 + ((c * h) ^ 3 / 6) • r₃ 0 +
        ((c * h) ^ 4 / 24) • r₄ 0)‖ ≤ M₅ / 120 * (c * h) ^ 5 := fun {c} hc0 hc1 ↦ by
    have hsub : Set.uIcc (0 : ℝ) (c * h) ⊆ Set.Icc (0 : ℝ) h := by
      rw [Set.uIcc_of_le (mul_nonneg hc0 hh)]; exact fun x hx ↦ ⟨hx.1, hx.2.trans (by nlinarith)⟩
    have hbd := ODE.norm_sub_taylorSum_le_of_hasDerivAt (γ := remChain r r₁ r₂ r₃ r₄ r₅) (m := 4)
      (τ := c * h) (M := M₅)
      (fun j hj s hs ↦ hasDerivAt_remChain hr₁ hr₂ hr₃ hr₄ hr₅ hj (hsub hs))
      (hcont₅.mono hsub) (fun s hs ↦ hM₅ s (hsub hs))
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, pow_zero,
      pow_one, remChain, hr10, smul_zero, add_zero, abs_of_nonneg (mul_nonneg hc0 hh)] at hbd
    norm_num [Nat.factorial] at hbd; exact hbd.trans_eq (by ring)
  have hR3_half : ‖r ((1 / 2 : ℝ) * h) - (r 0 + (((1 / 2 : ℝ) * h) ^ 2 / 2) • r₂ 0)‖ ≤
      M₃ / 48 * h ^ 3 := by
    have hsub : Set.uIcc (0 : ℝ) ((1 / 2 : ℝ) * h) ⊆ Set.Icc (0 : ℝ) h := by
      rw [Set.uIcc_of_le (by positivity)]; exact fun x hx ↦ ⟨hx.1, hx.2.trans (by linarith)⟩
    have hbd := ODE.norm_sub_taylorSum_le_of_hasDerivAt (γ := remChain r r₁ r₂ r₃ r₄ r₅) (m := 2)
      (τ := (1 / 2 : ℝ) * h) (M := M₃)
      (fun j hj s hs ↦ hasDerivAt_remChain hr₁ hr₂ hr₃ hr₄ hr₅ (by omega) (hsub hs))
      (hcont₃.mono hsub) (fun s hs ↦ hM₃ s (hsub hs))
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, pow_zero,
      pow_one, remChain, hr10, smul_zero, add_zero,
      abs_of_nonneg (by positivity : 0 ≤ (1 / 2 : ℝ) * h)] at hbd
    norm_num [Nat.factorial] at hbd; exact hbd.trans_eq (by ring)
  have hρ6 : ‖u (tₙ + h) - (NormedSpace.exp (h • J) (u tₙ) + h • phiSeries 1 (h • J) (r 0) +
      (h ^ 3) • phiSeries 3 (h • J) (r₂ 0) + (h ^ 4) • phiSeries 4 (h • J) (r₃ 0) +
      (h ^ 5) • phiSeries 5 (h • J) (r₄ 0))‖ ≤ E₀ * M₅ / 720 * h ^ 6 := by
    have hbd := duhamel_order5_sub_le hh hM (hdiff (u tₙ)) hu hr₁ hr₂ hr₃ hr₄ hr₅ hcont₅ hM₅ hexp
    simpa only [J, r, N, E₀, add_zero] using hbd.trans (mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hhH (le_max_right ω 0))) hM) hM₅_nn)
        (by positivity)) (by positivity))
  have hρ4 : ∀ {c : ℝ}, 0 ≤ c → c ≤ 1 →
      ‖u (tₙ + c * h) - (NormedSpace.exp ((c * h) • J) (u tₙ) +
        (c * h) • phiSeries 1 ((c * h) • J) (r 0) +
        ((c * h) ^ 3) • phiSeries 3 ((c * h) • J) (r₂ 0))‖ ≤ E₀ * M₃ / 24 * (c * h) ^ 4 := by
    intro c hc0 hc1
    have hsub : ∀ s ∈ Set.Icc (0 : ℝ) (c * h), s ∈ Set.Icc (0 : ℝ) h :=
      fun s hs ↦ ⟨hs.1, hs.2.trans (by nlinarith)⟩
    have hbd := duhamel_taylor_sub_le (γ := remChain r r₁ r₂ r₃ r₄ r₅) (m := 2)
      (mul_nonneg hc0 hh) hM
      (fun s hs ↦ by
        have h' := hu s (hsub s hs); rwa [ODE.rosenbrock_split F (u tₙ) (u (tₙ + s))] at h')
      (fun j hj s hs ↦ hasDerivAt_remChain hr₁ hr₂ hr₃ hr₄ hr₅ (by omega) (hsub s hs))
      (hcont₃.mono fun s hs ↦ hsub s hs) (fun s hs ↦ hM₃ s (hsub s hs))
      (fun s hs ↦ hexp s (hsub s hs))
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, pow_one,
      remChain, add_zero, hr10, map_zero, smul_zero] at hbd
    norm_num [Nat.factorial] at hbd
    simpa only [r, N, E₀, add_zero, add_assoc] using hbd.trans (mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by nlinarith : c * h ≤ H)
          (le_max_right ω 0))) hM) hM₃_nn) (by positivity)) (by positivity))
  exact exprb53_step_combine_bounds hh hhH hM hL₂_nn hCK₂_nn hCJK_nn hdiff hL₂ hM₃_nn
    hBr2 hBJ2 hBJ4 hBK hK hJK hb1 hb2 ha21 hbs1 hbs2 hW3 hpsi1 hpsi2 hR5_le hR3_half hρ6 hρ4

/-- **Stiff global order-5 convergence of `exprb53`**: combining `norm_exprb53_step_sub_exact_le`
with one-step stability via `discrete_gronwall_step_affine_exp` yields the explicit stiffness-free
$\mathcal{O}(h^5)$ global error bound over $N$ steps. -/
theorem norm_exprb53_trajectory_sub_le {F : E → E} {u : ℝ → E} {u₀ : E}
    {r₁ r₂ r₃ r₄ r₅ : ℕ → ℝ → E} {K : ℕ → E →L[ℝ] E}
    {t₀ h H L_stab M ω M₃ M₅ B_r2 B_J2 B_J4 L₂ B_K C_K2 C_JK : ℝ} {N : ℕ}
    (hh : 0 ≤ h) (hhH : h ≤ H) (hL : 0 ≤ L_stab) (hM : 0 ≤ M)
    (hM₃_nn : 0 ≤ M₃) (hM₅_nn : 0 ≤ M₅) (hBr2_nn : 0 ≤ B_r2) (hBJ2_nn : 0 ≤ B_J2)
    (hBJ4_nn : 0 ≤ B_J4) (hL₂_nn : 0 ≤ L₂) (hBK_nn : 0 ≤ B_K)
    (hCK₂_nn : 0 ≤ C_K2) (hCJK_nn : 0 ≤ C_JK)
    (hdiff : ∀ z : E, DifferentiableAt ℝ F z)
    (hL₂ : ∀ z w : E, ‖fderiv ℝ F z - fderiv ℝ F w‖ ≤ L₂ * ‖z - w‖)
    (hstab : ∀ k < N,
      ‖exprb53Tableau.step F h (exprb53Tableau.trajectory F h u₀ k) -
          exprb53Tableau.step F h (u (t₀ + (k : ℝ) * h))‖ ≤
        (1 + L_stab * h) * ‖exprb53Tableau.trajectory F h u₀ k - u (t₀ + (k : ℝ) * h)‖)
    (hu : ∀ k < N, ∀ s ∈ Set.Icc (0 : ℝ) h,
      HasDerivAt u (F (u (t₀ + (k : ℝ) * h + s))) (t₀ + (k : ℝ) * h + s))
    (hr₁ : ∀ k < N, ∀ s ∈ Set.Icc (0 : ℝ) h,
      HasDerivAt (fun τ ↦ ODE.rosenbrockRemainder F (u (t₀ + (k : ℝ) * h))
        (u (t₀ + (k : ℝ) * h + τ))) (r₁ k s) s)
    (hr₂ : ∀ k < N, ∀ s ∈ Set.Icc (0 : ℝ) h, HasDerivAt (r₁ k) (r₂ k s) s)
    (hr₃ : ∀ k < N, ∀ s ∈ Set.Icc (0 : ℝ) h, HasDerivAt (r₂ k) (r₃ k s) s)
    (hr₄ : ∀ k < N, ∀ s ∈ Set.Icc (0 : ℝ) h, HasDerivAt (r₃ k) (r₄ k s) s)
    (hr₅ : ∀ k < N, ∀ s ∈ Set.Icc (0 : ℝ) h, HasDerivAt (r₄ k) (r₅ k s) s)
    (hcont₅ : ∀ k < N, ContinuousOn (r₅ k) (Set.Icc (0 : ℝ) h))
    (hM₃ : ∀ k < N, ∀ s ∈ Set.Icc (0 : ℝ) h, ‖r₃ k s‖ ≤ M₃)
    (hM₅ : ∀ k < N, ∀ s ∈ Set.Icc (0 : ℝ) h, ‖r₅ k s‖ ≤ M₅)
    (hBr2 : ∀ k < N, ‖r₂ k 0‖ ≤ B_r2)
    (hBJ2 : ∀ k < N, ‖ODE.rosenbrockJacobian F (u (t₀ + (k : ℝ) * h)) (r₂ k 0)‖ ≤ B_J2)
    (hBJ4 : ∀ k < N, ‖ODE.rosenbrockJacobian F (u (t₀ + (k : ℝ) * h)) (r₄ k 0)‖ ≤ B_J4)
    (hBK : ∀ k < N, ‖K k‖ ≤ B_K)
    (hK : ∀ k < N, ∀ τ ∈ Set.Icc (0 : ℝ) h,
      ‖fderiv ℝ F (u (t₀ + (k : ℝ) * h + τ)) -
        ODE.rosenbrockJacobian F (u (t₀ + (k : ℝ) * h)) - τ • K k‖ ≤ C_K2 * τ ^ 2)
    (hJK : ∀ k < N, ∀ v : E,
      ‖ODE.rosenbrockJacobian F (u (t₀ + (k : ℝ) * h)) (K k v)‖ ≤
        C_JK * (‖v‖ + ‖ODE.rosenbrockJacobian F (u (t₀ + (k : ℝ) * h)) v‖))
    (hexp : ∀ k < N, ∀ s ∈ Set.Icc (0 : ℝ) h,
      ‖NormedSpace.exp (s • ODE.rosenbrockJacobian F (u (t₀ + (k : ℝ) * h)))‖ ≤
        M * Real.exp (ω * s))
    (m : ℕ) (hmN : m ≤ N) :
    ‖exprb53Tableau.trajectory F h u₀ m - u (t₀ + (m : ℝ) * h)‖ ≤
      Real.exp (L_stab * ((m : ℝ) * h)) *
        (‖u₀ - u t₀‖ +
          exprb53LocalConst M ω H M₃ M₅ B_r2 B_J2 B_J4 L₂ B_K C_K2 C_JK *
            ((m : ℝ) * h) * h ^ 5) := by
  refine norm_exprb53_trajectory_sub_le_of_local hh hL
    (exprb53LocalConst_nonneg hM (hh.trans hhH) hM₃_nn hM₅_nn hBr2_nn hBJ2_nn hBJ4_nn hL₂_nn
      hBK_nn hCK₂_nn hCJK_nn)
    hstab (fun k hk ↦ ?_) m hmN
  rw [show t₀ + ((k + 1 : ℕ) : ℝ) * h = t₀ + (k : ℝ) * h + h by push_cast; ring]
  exact norm_exprb53_step_sub_exact_le hh hhH hM hL₂_nn hCK₂_nn hCJK_nn hdiff hL₂
    (hu k hk) (hr₁ k hk) (hr₂ k hk) (hr₃ k hk) (hr₄ k hk) (hr₅ k hk) (hcont₅ k hk)
    (hM₃ k hk) (hM₅ k hk) (hBr2 k hk) (hBJ2 k hk) (hBJ4 k hk) (hBK k hk) (hK k hk)
    (hJK k hk) (hexp k hk)

end BanachConvergence

/-- **Non-commuting witness for `exprb53_weak_cond4_factorization`**: on the $2 \times 2$ real
matrix Banach algebra $M_2(\mathbb{R})$, there exist strictly non-commuting matrices $Z, K$
($Z K \ne K Z$) satisfying the exact weak Condition-4 operator factorization. -/
theorem exists_exprb53_weak_cond4_noncommuting :
    ∃ Z K : Matrix (Fin 2) (Fin 2) ℝ,
      Z * K ≠ K * Z ∧
      ∑ i : Fin 3, (exprb53Tableau.c i) •
          ((exprb53Tableau.b i).eval Z * K * (exprb53Tableau.psi3 i).eval Z) =
        Z * ∑ i : Fin 3, (exprb53Tableau.c i) •
          ((exprb53Tableau.b i).shift.eval Z * K * (exprb53Tableau.psi3 i).eval Z) := by
  let Z : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(1 : ℝ), 0], ![0, 0]]
  let K : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(0 : ℝ), 1], ![0, 0]]
  refine ⟨Z, K, ?_, open scoped Matrix.Norms.Operator in exprb53_weak_cond4_factorization Z K⟩
  intro hcomm
  have h01 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 1) hcomm
  simp [Z, K, Matrix.mul_apply, Fin.sum_univ_two] at h01

end NumericalAnalysis
