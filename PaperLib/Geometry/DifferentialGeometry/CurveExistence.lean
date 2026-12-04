/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.DifferentialGeometry.FundamentalTheorem

import PaperLib.Dynamics.NonautonomousDichotomy.LinearPropagator
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Fundamental Theorem of Space Curves (Existence and Cauchy Initial-Value Uniqueness)

Building on `PaperLib.Geometry.DifferentialGeometry.FundamentalTheorem` and
`PaperLib.Dynamics.NonautonomousDichotomy.LinearPropagator`, this module establishes the
existence and Cauchy initial-value uniqueness halves of the classical Fundamental Theorem of
Space Curves in `EuclideanSpace ℝ (Fin 3)` ($\mathbb{R}^3$):

1. **Global Frenet–Serret frame ODE existence on an open interval $(a, b)$**: given continuous
   curvature and torsion functions $\kappa, \tau : \mathbb{R} \to \mathbb{R}$ on $(a, b)$, a base
   point $s_0 \in (a, b)$, and an initial right-handed orthonormal frame $(t_0, n_0, b_0)$, we
   pull the linear Frenet–Serret system back along the smooth diffeomorphism
   $\psi(w) = \frac{a+b}{2} + \frac{b-a}{\pi}\arctan w$ from $\mathbb{R}$ onto $(a, b)$, solve
   the resulting global continuous linear ODE via `Dynamics.linearODEEvol`, and verify directly
   via polynomial first integrals that the moving triple $(T, N, B)$ remains orthonormal and
   right-handed (`IsRightHandedFrame3`) throughout $(a, b)$.
2. **Arc-length integration, $C^3$ bootstrap, and Cauchy IVP uniqueness**: integrating the tangent
   vector field $T$ from $s_0$ yields a $C^3$ unit-speed space curve $\gamma$ realizing $\kappa$
   and $\tau$ on $(a, b)$ with prescribed initial position and Frenet frame at $s_0$. Pairing with
   `InnerProductGeometry.existsUnique_rigidMotion_of_frenet_eqOn_Ioo` gives Cauchy initial-value
   uniqueness on $(a, b)$ and unconditional existence of space curves realizing prescribed $C^1$
   positive curvature $\kappa > 0$ and continuous torsion $\tau$.
3. **Benchmarks and hypothesis sharpness**: we verify non-uniqueness when the initial position is
   omitted (parallel translates of `unitSpeedHelix 1 1`) and sharpness of the positivity
   requirement $\kappa > 0$ (`¬ ∃ γ, frenetCurvature γ s = c` for any $c < 0$).

## Main declarations

- `InnerProductGeometry.exists_frenetFrame_ode_on_Ioo`: global existence of a right-handed
  orthonormal moving frame $(T, N, B)$ solving the Frenet–Serret ODE on $(a, b)$ from an initial
  frame at $s_0 \in (a, b)$.
- `InnerProductGeometry.eqOn_unitSpeed_curve_of_curvature_torsion_ivp`: Cauchy initial-value
  uniqueness on $(a, b)$ for $C^3$ unit-speed space curves with prescribed curvature, torsion,
  initial point, tangent, and principal normal.
- `InnerProductGeometry.exists_unitSpeed_curve_of_curvature_torsion_ivp`: existence of a $C^3$
  unit-speed space curve on $(a, b)$ solving the Frenet–Serret initial-value problem.
- `InnerProductGeometry.exists_unitSpeed_curve_of_curvature_torsion_on_Ioo`: unconditional
  existence of a $C^3$ unit-speed space curve on $(a, b)$ with prescribed $C^1$ curvature
  $\kappa > 0$ and continuous torsion $\tau$.
- `InnerProductGeometry.exists_ne_unitSpeed_curves_same_curvature_torsion`,
  `InnerProductGeometry.not_exists_curve_frenetCurvature_neg`: benchmark non-uniqueness without
  initial data and curvature-nonnegativity sharpness witness.
-/

public section

open Filter MeasureTheory Set Topology WithLp
open scoped ContDiff EuclideanSpace RealInnerProductSpace

namespace InnerProductGeometry

section CurveExistence

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

private lemma eq_of_hasDerivAt_zero_on_Ioo_ce {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {f : ℝ → G} {a b : ℝ} (hf : ∀ s ∈ Ioo a b, HasDerivAt f 0 s) {t₁ t₂ : ℝ}
    (ht₁ : t₁ ∈ Ioo a b) (ht₂ : t₂ ∈ Ioo a b) : f t₁ = f t₂ := by
  refine (convex_Ioo a b).is_const_of_fderivWithin_eq_zero
    (fun s hs ↦ (hf s hs).differentiableAt.differentiableWithinAt) (fun s hs ↦ ?_) ht₁ ht₂
  rw [fderivWithin_of_isOpen isOpen_Ioo hs]
  ext
  simp [(hf s hs).deriv]

private noncomputable def intervalRescale (a b w : ℝ) : ℝ :=
  (a + b) / 2 + ((b - a) / Real.pi) * Real.arctan w

private noncomputable def intervalRescaleInv (a b s : ℝ) : ℝ :=
  Real.tan ((Real.pi / (b - a)) * (s - (a + b) / 2))

private lemma intervalRescale_mem_Ioo {a b : ℝ} (hab : a < b) (w : ℝ) :
    intervalRescale a b w ∈ Ioo a b := by
  have hba : 0 < b - a := sub_pos.mpr hab
  have hpi : 0 < (b - a) / Real.pi := div_pos hba Real.pi_pos
  have h1 : -(Real.pi / 2) < Real.arctan w := Real.neg_pi_div_two_lt_arctan w
  have h2 : Real.arctan w < Real.pi / 2 := Real.arctan_lt_pi_div_two w
  have hm1 : ((b - a) / Real.pi) * (-(Real.pi / 2)) <
      ((b - a) / Real.pi) * Real.arctan w :=
    mul_lt_mul_of_pos_left h1 hpi
  have hm2 : ((b - a) / Real.pi) * Real.arctan w <
      ((b - a) / Real.pi) * (Real.pi / 2) :=
    mul_lt_mul_of_pos_left h2 hpi
  have hL : ((b - a) / Real.pi) * (-(Real.pi / 2)) = -(b - a) / 2 := by
    field_simp [Real.pi_ne_zero]
  have hR : ((b - a) / Real.pi) * (Real.pi / 2) = (b - a) / 2 := by
    field_simp [Real.pi_ne_zero]
  refine ⟨?_, ?_⟩
  · dsimp [intervalRescale]; linarith
  · dsimp [intervalRescale]; linarith

private lemma continuous_intervalRescale (a b : ℝ) : Continuous (intervalRescale a b) :=
  continuous_const.add (continuous_const.mul Real.continuous_arctan)

private lemma intervalRescaleInv_arg_mem_Ioo {a b s : ℝ} (hab : a < b) (hs : s ∈ Ioo a b) :
    (Real.pi / (b - a)) * (s - (a + b) / 2) ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) := by
  have hba : 0 < b - a := sub_pos.mpr hab
  have hfac : 0 < Real.pi / (b - a) := div_pos Real.pi_pos hba
  have hs1 : -(b - a) / 2 < s - (a + b) / 2 := by linarith [hs.1]
  have hs2 : s - (a + b) / 2 < (b - a) / 2 := by linarith [hs.2]
  have hL : (Real.pi / (b - a)) * (-(b - a) / 2) = -(Real.pi / 2) := by
    field_simp [hba.ne']
  have hR : (Real.pi / (b - a)) * ((b - a) / 2) = Real.pi / 2 := by
    field_simp [hba.ne']
  refine ⟨?_, ?_⟩
  · rw [← hL]; exact mul_lt_mul_of_pos_left hs1 hfac
  · rw [← hR]; exact mul_lt_mul_of_pos_left hs2 hfac

private lemma intervalRescale_intervalRescaleInv {a b s : ℝ} (hab : a < b) (hs : s ∈ Ioo a b) :
    intervalRescale a b (intervalRescaleInv a b s) = s := by
  have harg := intervalRescaleInv_arg_mem_Ioo hab hs
  rw [intervalRescale, intervalRescaleInv, Real.arctan_tan harg.1 harg.2]
  have hba : b - a ≠ 0 := (sub_pos.mpr hab).ne'
  field_simp [Real.pi_ne_zero, hba]
  ring

private lemma hasDerivAt_intervalRescaleInv {a b s : ℝ} (hab : a < b) (hs : s ∈ Ioo a b) :
    HasDerivAt (intervalRescaleInv a b)
      ((Real.pi / (b - a)) * (1 + intervalRescaleInv a b s ^ 2)) s := by
  have harg := intervalRescaleInv_arg_mem_Ioo hab hs
  have hlin : HasDerivAt (fun r : ℝ ↦ (Real.pi / (b - a)) * (r - (a + b) / 2))
      (Real.pi / (b - a)) s := by
    simpa using ((hasDerivAt_id s).sub_const ((a + b) / 2)).const_mul (Real.pi / (b - a))
  have htan := (Real.hasDerivAt_tan_of_mem_Ioo harg).comp s hlin
  refine htan.congr_deriv ?_
  let θ : ℝ := (Real.pi / (b - a)) * (s - (a + b) / 2)
  have hcos : Real.cos θ ≠ 0 := (Real.cos_pos_of_mem_Ioo harg).ne'
  have htrig : Real.sin θ ^ 2 + Real.cos θ ^ 2 = 1 := Real.sin_sq_add_cos_sq θ
  have hsq : 1 / Real.cos θ ^ 2 = 1 + Real.tan θ ^ 2 := by
    rw [Real.tan_eq_sin_div_cos]
    field_simp [hcos]
    linarith [htrig]
  change 1 / Real.cos θ ^ 2 * (Real.pi / (b - a)) =
    (Real.pi / (b - a)) * (1 + Real.tan θ ^ 2)
  rw [hsq, mul_comm]

private noncomputable def frenetTripleCLM (k t : ℝ) :
    (ℝ³ × ℝ³ × ℝ³) →L[ℝ] (ℝ³ × ℝ³ × ℝ³) :=
  let e₁ : (ℝ³ × ℝ³ × ℝ³) →L[ℝ] ℝ³ := ContinuousLinearMap.fst ℝ ℝ³ (ℝ³ × ℝ³)
  let e₂ : (ℝ³ × ℝ³ × ℝ³) →L[ℝ] ℝ³ :=
    (ContinuousLinearMap.fst ℝ ℝ³ ℝ³).comp (ContinuousLinearMap.snd ℝ ℝ³ (ℝ³ × ℝ³))
  let e₃ : (ℝ³ × ℝ³ × ℝ³) →L[ℝ] ℝ³ :=
    (ContinuousLinearMap.snd ℝ ℝ³ ℝ³).comp (ContinuousLinearMap.snd ℝ ℝ³ (ℝ³ × ℝ³))
  (k • e₂).prod (((-k) • e₁ + t • e₃).prod ((-t) • e₂))

private lemma frenetTripleCLM_apply (k t : ℝ) (x : ℝ³ × ℝ³ × ℝ³) :
    frenetTripleCLM k t x = (k • x.2.1, (-k) • x.1 + t • x.2.2, (-t) • x.2.1) :=
  rfl

private lemma continuous_frenetTripleCLM {k t : ℝ → ℝ} (hk : Continuous k) (ht : Continuous t) :
    Continuous (fun w ↦ frenetTripleCLM (k w) (t w)) := by
  let e₁ : (ℝ³ × ℝ³ × ℝ³) →L[ℝ] ℝ³ := ContinuousLinearMap.fst ℝ ℝ³ (ℝ³ × ℝ³)
  let e₂ : (ℝ³ × ℝ³ × ℝ³) →L[ℝ] ℝ³ :=
    (ContinuousLinearMap.fst ℝ ℝ³ ℝ³).comp (ContinuousLinearMap.snd ℝ ℝ³ (ℝ³ × ℝ³))
  let e₃ : (ℝ³ × ℝ³ × ℝ³) →L[ℝ] ℝ³ :=
    (ContinuousLinearMap.snd ℝ ℝ³ ℝ³).comp (ContinuousLinearMap.snd ℝ ℝ³ (ℝ³ × ℝ³))
  let in₁ : ℝ³ →L[ℝ] (ℝ³ × ℝ³ × ℝ³) := ContinuousLinearMap.inl ℝ ℝ³ (ℝ³ × ℝ³)
  let in₂ : ℝ³ →L[ℝ] (ℝ³ × ℝ³ × ℝ³) :=
    (ContinuousLinearMap.inr ℝ ℝ³ (ℝ³ × ℝ³)).comp (ContinuousLinearMap.inl ℝ ℝ³ ℝ³)
  let in₃ : ℝ³ →L[ℝ] (ℝ³ × ℝ³ × ℝ³) :=
    (ContinuousLinearMap.inr ℝ ℝ³ (ℝ³ × ℝ³)).comp (ContinuousLinearMap.inr ℝ ℝ³ ℝ³)
  let L₁ : (ℝ³ × ℝ³ × ℝ³) →L[ℝ] (ℝ³ × ℝ³ × ℝ³) := in₁.comp e₂
  let L₂ : (ℝ³ × ℝ³ × ℝ³) →L[ℝ] (ℝ³ × ℝ³ × ℝ³) := in₂.comp e₁
  let L₃ : (ℝ³ × ℝ³ × ℝ³) →L[ℝ] (ℝ³ × ℝ³ × ℝ³) := in₂.comp e₃
  let L₄ : (ℝ³ × ℝ³ × ℝ³) →L[ℝ] (ℝ³ × ℝ³ × ℝ³) := in₃.comp e₂
  have heq : (fun w ↦ frenetTripleCLM (k w) (t w)) =
      fun w ↦ k w • L₁ + (-k w) • L₂ + t w • L₃ + (-t w) • L₄ := by
    funext w
    ext x <;>
      simp [frenetTripleCLM, L₁, L₂, L₃, L₄, in₁, in₂, in₃, e₁, e₂, e₃]
  rw [heq]
  exact (((hk.smul continuous_const).add (hk.neg.smul continuous_const)).add
    (ht.smul continuous_const)).add (ht.neg.smul continuous_const)

private lemma frame_triple_orthonormal_of_ode {a b s₀ : ℝ} (hs₀ : s₀ ∈ Ioo a b)
    {T N B : ℝ → ℝ³} {κ τ : ℝ → ℝ}
    (hT : ∀ s ∈ Ioo a b, HasDerivAt T (κ s • N s) s)
    (hN : ∀ s ∈ Ioo a b, HasDerivAt N (-(κ s • T s) + τ s • B s) s)
    (hB : ∀ s ∈ Ioo a b, HasDerivAt B (-(τ s • N s)) s)
    (hf₀ : IsRightHandedFrame3 (T s₀) (N s₀) (B s₀)) {s : ℝ} (hs : s ∈ Ioo a b) :
    ‖T s‖ = 1 ∧ ‖N s‖ = 1 ∧ ‖B s‖ = 1 ∧ ⟪T s, N s⟫ = 0 ∧ ⟪T s, B s⟫ = 0 ∧ ⟪N s, B s⟫ = 0 := by
  let S : ℝ → ℝ := fun r ↦
    (⟪T r, T r⟫ - 1) ^ 2 + (⟪N r, N r⟫ - 1) ^ 2 + (⟪B r, B r⟫ - 1) ^ 2 +
      2 * ⟪T r, N r⟫ ^ 2 + 2 * ⟪T r, B r⟫ ^ 2 + 2 * ⟪N r, B r⟫ ^ 2
  have hS_deriv : ∀ r ∈ Ioo a b, HasDerivAt S 0 r := fun r hr ↦ by
    have dT := hT r hr
    have dN := hN r hr
    have dB := hB r hr
    have dTT := ((dT.inner ℝ dT).sub_const 1).pow 2
    have dNN := ((dN.inner ℝ dN).sub_const 1).pow 2
    have dBB := ((dB.inner ℝ dB).sub_const 1).pow 2
    have dTN := ((dT.inner ℝ dN).pow 2).const_mul 2
    have dTB := ((dT.inner ℝ dB).pow 2).const_mul 2
    have dNB := ((dN.inner ℝ dB).pow 2).const_mul 2
    refine (((((dTT.add dNN).add dBB).add dTN).add dTB).add dNB).congr_deriv ?_
    simp only [Nat.cast_ofNat, inner_add_left, inner_add_right, inner_neg_left,
      inner_neg_right, real_inner_smul_left, real_inner_smul_right,
      real_inner_comm (N r) (T r), real_inner_comm (B r) (T r),
      real_inner_comm (B r) (N r)]
    ring
  have hS0 : S s₀ = 0 := by
    simp only [S, hf₀.inner_t_t, hf₀.inner_n_n, hf₀.inner_b_b, hf₀.inner_t_n,
      hf₀.inner_t_b, hf₀.inner_n_b]
    norm_num
  have hSs : S s = 0 := (eq_of_hasDerivAt_zero_on_Ioo_ce hS_deriv hs hs₀).trans hS0
  have hnTT : ⟪T s, T s⟫ - 1 = 0 := by
    nlinarith [sq_nonneg (⟪T s, T s⟫ - 1), sq_nonneg (⟪N s, N s⟫ - 1), sq_nonneg (⟪B s, B s⟫ - 1),
      sq_nonneg ⟪T s, N s⟫, sq_nonneg ⟪T s, B s⟫, sq_nonneg ⟪N s, B s⟫]
  have hnNN : ⟪N s, N s⟫ - 1 = 0 := by
    nlinarith [sq_nonneg (⟪T s, T s⟫ - 1), sq_nonneg (⟪N s, N s⟫ - 1), sq_nonneg (⟪B s, B s⟫ - 1),
      sq_nonneg ⟪T s, N s⟫, sq_nonneg ⟪T s, B s⟫, sq_nonneg ⟪N s, B s⟫]
  have hnBB : ⟪B s, B s⟫ - 1 = 0 := by
    nlinarith [sq_nonneg (⟪T s, T s⟫ - 1), sq_nonneg (⟪N s, N s⟫ - 1), sq_nonneg (⟪B s, B s⟫ - 1),
      sq_nonneg ⟪T s, N s⟫, sq_nonneg ⟪T s, B s⟫, sq_nonneg ⟪N s, B s⟫]
  have hnTN : ⟪T s, N s⟫ = 0 := by
    nlinarith [sq_nonneg (⟪T s, T s⟫ - 1), sq_nonneg (⟪N s, N s⟫ - 1), sq_nonneg (⟪B s, B s⟫ - 1),
      sq_nonneg ⟪T s, N s⟫, sq_nonneg ⟪T s, B s⟫, sq_nonneg ⟪N s, B s⟫]
  have hnTB : ⟪T s, B s⟫ = 0 := by
    nlinarith [sq_nonneg (⟪T s, T s⟫ - 1), sq_nonneg (⟪N s, N s⟫ - 1), sq_nonneg (⟪B s, B s⟫ - 1),
      sq_nonneg ⟪T s, N s⟫, sq_nonneg ⟪T s, B s⟫, sq_nonneg ⟪N s, B s⟫]
  have hnNB : ⟪N s, B s⟫ = 0 := by
    nlinarith [sq_nonneg (⟪T s, T s⟫ - 1), sq_nonneg (⟪N s, N s⟫ - 1), sq_nonneg (⟪B s, B s⟫ - 1),
      sq_nonneg ⟪T s, N s⟫, sq_nonneg ⟪T s, B s⟫, sq_nonneg ⟪N s, B s⟫]
  have hnrm : ∀ u : ℝ³, ⟪u, u⟫ - 1 = 0 → ‖u‖ = 1 := fun u hu ↦ by
    have hsq : ‖u‖ ^ 2 = 1 ^ 2 := by rw [← real_inner_self_eq_norm_sq]; linarith
    exact (sq_eq_sq₀ (norm_nonneg u) zero_le_one).mp hsq
  exact ⟨hnrm (T s) hnTT, hnrm (N s) hnNN, hnrm (B s) hnBB, hnTN, hnTB, hnNB⟩

private lemma frame_triple_rightHanded_of_ode {a b s₀ : ℝ} (hs₀ : s₀ ∈ Ioo a b)
    {T N B : ℝ → ℝ³} {κ τ : ℝ → ℝ}
    (hT : ∀ s ∈ Ioo a b, HasDerivAt T (κ s • N s) s)
    (hN : ∀ s ∈ Ioo a b, HasDerivAt N (-(κ s • T s) + τ s • B s) s)
    (hB : ∀ s ∈ Ioo a b, HasDerivAt B (-(τ s • N s)) s)
    (hf₀ : IsRightHandedFrame3 (T s₀) (N s₀) (B s₀)) {s : ℝ} (hs : s ∈ Ioo a b) :
    IsRightHandedFrame3 (T s) (N s) (B s) := by
  have horth : ∀ r ∈ Ioo a b, ‖T r‖ = 1 ∧ ‖N r‖ = 1 ∧ ‖B r‖ = 1 ∧
      ⟪T r, N r⟫ = 0 ∧ ⟪T r, B r⟫ = 0 ∧ ⟪N r, B r⟫ = 0 :=
    fun r hr ↦ frame_triple_orthonormal_of_ode hs₀ hT hN hB hf₀ hr
  have hd_cross : ∀ r ∈ Ioo a b,
      HasDerivAt (fun x ↦ cross3 (T x) (N x))
        (cross3 (κ r • N r) (N r) + cross3 (T r) (-(κ r • T r) + τ r • B r)) r :=
    fun r hr ↦ hasDerivAt_cross3 (hT r hr) (hN r hr)
  have hphi_deriv : ∀ r ∈ Ioo a b, HasDerivAt (fun x ↦ ⟪B x, cross3 (T x) (N x)⟫) 0 r := by
    intro r hr
    refine ((hB r hr).inner ℝ (hd_cross r hr)).congr_deriv ?_
    rw [cross3_smul_left, cross3_self, smul_zero, zero_add, cross3_add_right, cross3_neg_right,
      cross3_smul_right, cross3_self, smul_zero, neg_zero, zero_add, cross3_smul_right,
      inner_neg_left, real_inner_smul_left, real_inner_smul_right,
      ← tripleProduct3_def, tripleProduct3_self_outer,
      ← tripleProduct3_def, tripleProduct3_self_outer]
    ring
  have hphi0 : ⟪B s₀, cross3 (T s₀) (N s₀)⟫ = 1 := by
    rw [hf₀.cross3_t_n, hf₀.inner_b_b]
  have hphis : ⟪B s, cross3 (T s) (N s)⟫ = 1 :=
    (eq_of_hasDerivAt_zero_on_Ioo_ce hphi_deriv hs hs₀).trans hphi0
  obtain ⟨hTs, hNs, hBs, hTNs, -, -⟩ := horth s hs
  have hcs_norm : ‖cross3 (T s) (N s)‖ = 1 := by
    rw [norm_cross3_of_inner_eq_zero hTNs, hTs, hNs, mul_one]
  have hdiff_sq : ‖B s - cross3 (T s) (N s)‖ ^ 2 = 0 := by
    have hphis' : ⟪cross3 (T s) (N s), B s⟫ = 1 := by
      rw [real_inner_comm]
      exact hphis
    rw [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right, inner_sub_right,
      real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, hBs, hcs_norm, hphis, hphis']
    ring
  have hBeq : B s = cross3 (T s) (N s) :=
    sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hdiff_sq))
  exact (isRightHandedFrame3_iff _ _ _).mpr ⟨hTs, hNs, hTNs, hBeq⟩

/-- **Existence of Frenet–Serret frame solutions on an open interval**: given continuous curvature
and torsion functions $\kappa, \tau : \mathbb{R} \to \mathbb{R}$ on an open interval $(a, b)$,
a base point $s_0 \in (a, b)$, and an initial right-handed orthonormal frame $(t_0, n_0, b_0)$,
there exist moving vectors $T, N, B : \mathbb{R} \to \mathbb{R}^3$ satisfying the Frenet–Serret
ODEs on $(a, b)$, matching $(t_0, n_0, b_0)$ at $s_0$, and forming a right-handed orthonormal
frame at every $s \in (a, b)$. -/
theorem exists_frenetFrame_ode_on_Ioo {a b s₀ : ℝ} (hs₀ : s₀ ∈ Ioo a b)
    {κ τ : ℝ → ℝ} (hκ : ContinuousOn κ (Ioo a b)) (hτ : ContinuousOn τ (Ioo a b))
    {t₀ n₀ b₀ : ℝ³} (hf₀ : IsRightHandedFrame3 t₀ n₀ b₀) :
    ∃ T N B : ℝ → ℝ³,
      T s₀ = t₀ ∧ N s₀ = n₀ ∧ B s₀ = b₀ ∧
      (∀ s ∈ Ioo a b, HasDerivAt T (κ s • N s) s) ∧
      (∀ s ∈ Ioo a b, HasDerivAt N (-(κ s • T s) + τ s • B s) s) ∧
      (∀ s ∈ Ioo a b, HasDerivAt B (-(τ s • N s)) s) ∧
      (∀ s ∈ Ioo a b, IsRightHandedFrame3 (T s) (N s) (B s)) := by
  have hab : a < b := hs₀.1.trans hs₀.2
  let ψ := intervalRescale a b
  let ψinv := intervalRescaleInv a b
  let ψ' : ℝ → ℝ := fun w ↦ ((b - a) / Real.pi) * (1 / (1 + w ^ 2))
  let κtilde : ℝ → ℝ := fun w ↦ ψ' w * κ (ψ w)
  let τtilde : ℝ → ℝ := fun w ↦ ψ' w * τ (ψ w)
  have hψ'_cont : Continuous ψ' :=
    continuous_const.mul (continuous_const.div (continuous_const.add (continuous_id.pow 2))
      fun w ↦ by positivity)
  have hκtilde_cont : Continuous κtilde :=
    hψ'_cont.mul
      (hκ.comp_continuous (continuous_intervalRescale a b) (intervalRescale_mem_Ioo hab))
  have hτtilde_cont : Continuous τtilde :=
    hψ'_cont.mul
      (hτ.comp_continuous (continuous_intervalRescale a b) (intervalRescale_mem_Ioo hab))
  let A : ℝ → (ℝ³ × ℝ³ × ℝ³) →L[ℝ] (ℝ³ × ℝ³ × ℝ³) :=
    fun w ↦ frenetTripleCLM (κtilde w) (τtilde w)
  have hA_cont : Continuous A := continuous_frenetTripleCLM hκtilde_cont hτtilde_cont
  have hevol := Dynamics.isLinearODEEvol_linearODEEvol hA_cont
  let w₀ : ℝ := ψinv s₀
  let Y : ℝ → (ℝ³ × ℝ³ × ℝ³) := fun w ↦ Dynamics.linearODEEvol A w w₀ (t₀, n₀, b₀)
  let F : ℝ → (ℝ³ × ℝ³ × ℝ³) := fun s ↦ Y (ψinv s)
  let T : ℝ → ℝ³ := fun s ↦ (F s).1
  let N : ℝ → ℝ³ := fun s ↦ (F s).2.1
  let B : ℝ → ℝ³ := fun s ↦ (F s).2.2
  have hY0 : Y w₀ = (t₀, n₀, b₀) := by
    change (Dynamics.linearODEEvol A w₀ w₀) (t₀, n₀, b₀) = (t₀, n₀, b₀)
    rw [hevol.diag w₀, ContinuousLinearMap.id_apply]
  have hY_deriv : ∀ w : ℝ, HasDerivAt Y (A w (Y w)) w := fun w ↦ by
    simpa [Y, ContinuousLinearMap.comp_apply] using
      (hevol.hasDerivAt_fst w w₀).clm_apply (hasDerivAt_const w (t₀, n₀, b₀))
  have hF_deriv : ∀ s ∈ Ioo a b,
      HasDerivAt F (κ s • (N s, -(T s), 0) + τ s • (0, B s, -(N s))) s := by
    intro s hs
    have hcomp := (hY_deriv (ψinv s)).scomp s (hasDerivAt_intervalRescaleInv hab hs)
    have hψ_eq : ψ (ψinv s) = s := intervalRescale_intervalRescaleInv hab hs
    have hba : 0 < b - a := sub_pos.mpr hab
    have hchain : ((Real.pi / (b - a)) * (1 + ψinv s ^ 2)) * ψ' (ψinv s) = 1 := by
      dsimp [ψ']
      have hpos : 1 + ψinv s ^ 2 ≠ 0 := by positivity
      field_simp [Real.pi_ne_zero, hba.ne', hpos]
    refine hcomp.congr_deriv ?_
    change ((Real.pi / (b - a)) * (1 + ψinv s ^ 2)) • A (ψinv s) (F s) = _
    dsimp [A]
    rw [frenetTripleCLM_apply]
    ext1
    · simp only [smul_zero, add_zero, κtilde, hψ_eq]
      change ((Real.pi / (b - a)) * (1 + ψinv s ^ 2)) • (ψ' (ψinv s) * κ s) • N s = κ s • N s
      rw [smul_smul, ← mul_assoc, hchain, one_mul]
    · ext1
      · simp only [smul_neg, κtilde, τtilde, hψ_eq]
        change ((Real.pi / (b - a)) * (1 + ψinv s ^ 2)) •
            (-(ψ' (ψinv s) * κ s) • T s + (ψ' (ψinv s) * τ s) • B s) =
          -(κ s • T s) + τ s • B s
        rw [smul_add, smul_smul, smul_smul, mul_neg, ← mul_assoc, hchain, one_mul,
          neg_smul, ← mul_assoc, hchain, one_mul]
      · simp only [smul_zero, zero_add, smul_neg, τtilde, hψ_eq]
        change ((Real.pi / (b - a)) * (1 + ψinv s ^ 2)) •
            ((-(ψ' (ψinv s) * τ s)) • N s) = -(τ s • N s)
        rw [smul_smul, mul_neg, ← mul_assoc, hchain, one_mul, neg_smul]
  have hT_deriv : ∀ s ∈ Ioo a b, HasDerivAt T (κ s • N s) s := fun s hs ↦ by
    have h := (ContinuousLinearMap.fst ℝ ℝ³ (ℝ³ × ℝ³)).hasFDerivAt.comp_hasDerivAt s
      (hF_deriv s hs)
    exact h.congr_deriv (by simp [T, N])
  have hN_deriv : ∀ s ∈ Ioo a b, HasDerivAt N (-(κ s • T s) + τ s • B s) s := fun s hs ↦ by
    have h := ((ContinuousLinearMap.fst ℝ ℝ³ ℝ³).comp
      (ContinuousLinearMap.snd ℝ ℝ³ (ℝ³ × ℝ³))).hasFDerivAt.comp_hasDerivAt s (hF_deriv s hs)
    exact h.congr_deriv (by simp [T, N, B])
  have hB_deriv : ∀ s ∈ Ioo a b, HasDerivAt B (-(τ s • N s)) s := fun s hs ↦ by
    have h := ((ContinuousLinearMap.snd ℝ ℝ³ ℝ³).comp
      (ContinuousLinearMap.snd ℝ ℝ³ (ℝ³ × ℝ³))).hasFDerivAt.comp_hasDerivAt s (hF_deriv s hs)
    exact h.congr_deriv (by simp [N, B])
  have hT0 : T s₀ = t₀ := congrArg Prod.fst hY0
  have hN0 : N s₀ = n₀ := congrArg (fun p : ℝ³ × ℝ³ × ℝ³ ↦ p.2.1) hY0
  have hB0 : B s₀ = b₀ := congrArg (fun p : ℝ³ × ℝ³ × ℝ³ ↦ p.2.2) hY0
  have hf₀' : IsRightHandedFrame3 (T s₀) (N s₀) (B s₀) := by
    rw [hT0, hN0, hB0]
    exact hf₀
  have hf_all : ∀ s ∈ Ioo a b, IsRightHandedFrame3 (T s) (N s) (B s) := fun s hs ↦
    frame_triple_rightHanded_of_ode hs₀ hT_deriv hN_deriv hB_deriv hf₀' hs
  exact ⟨T, N, B, hT0, hN0, hB0, hT_deriv, hN_deriv, hB_deriv, hf_all⟩

private lemma continuousOn_intervalIntegral_right {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {f : ℝ → E} {a b s₀ : ℝ} (hs₀ : s₀ ∈ Ioo a b)
    (hf : ContinuousOn f (Ioo a b)) :
    ∀ s ∈ Ioo a b, HasDerivAt (fun u ↦ ∫ x in s₀..u, f x) (f s) s := by
  intro s hs
  have hmin : min s₀ s ∈ Ioo a b := ⟨lt_min hs₀.1 hs.1, min_lt_iff.mpr (Or.inl hs₀.2)⟩
  have hmax : max s₀ s ∈ Ioo a b := ⟨lt_max_iff.mpr (Or.inl hs₀.1), max_lt hs₀.2 hs.2⟩
  have hsub : uIcc s₀ s ⊆ Ioo a b := fun x hx ↦ ⟨hmin.1.trans_le hx.1, hx.2.trans_lt hmax.2⟩
  have hint : IntervalIntegrable f volume s₀ s :=
    (hf.mono hsub).intervalIntegrable
  have hnhds : Ioo a b ∈ 𝓝 s := isOpen_Ioo.mem_nhds hs
  have hmeas : StronglyMeasurableAtFilter f (𝓝 s) volume :=
    hf.stronglyMeasurableAtFilter isOpen_Ioo s hs
  have hcont : ContinuousAt f s := hf.continuousAt hnhds
  exact intervalIntegral.integral_hasDerivAt_right hint hmeas hcont

/-- **Cauchy initial-value uniqueness for space curves on an open interval**: if two $C^3$
unit-speed curves $\gamma_1, \gamma_2 : \mathbb{R} \to \mathbb{R}^3$ on $(a, b)$ have the same
strictly positive curvature and the same torsion on $(a, b)$, and agree in position, unit
tangent, and principal normal at a base point $s_0 \in (a, b)$, then $\gamma_1(s) = \gamma_2(s)$
for all $s \in (a, b)$. -/
theorem eqOn_unitSpeed_curve_of_curvature_torsion_ivp {a b s₀ : ℝ} (hs₀ : s₀ ∈ Ioo a b)
    {γ₁ γ₂ : ℝ → ℝ³} (hγ₁ : ContDiffOn ℝ 3 γ₁ (Ioo a b)) (hγ₂ : ContDiffOn ℝ 3 γ₂ (Ioo a b))
    (hs₁ : ∀ s ∈ Ioo a b, ‖deriv γ₁ s‖ = 1) (hs₂ : ∀ s ∈ Ioo a b, ‖deriv γ₂ s‖ = 1)
    (hκpos : ∀ s ∈ Ioo a b, 0 < frenetCurvature γ₁ s)
    (hκeq : ∀ s ∈ Ioo a b, frenetCurvature γ₁ s = frenetCurvature γ₂ s)
    (hτeq : ∀ s ∈ Ioo a b, frenetTorsion γ₁ s = frenetTorsion γ₂ s)
    (hp₀ : γ₁ s₀ = γ₂ s₀) (ht₀ : curveTangent γ₁ s₀ = curveTangent γ₂ s₀)
    (hn₀ : principalNormal γ₁ s₀ = principalNormal γ₂ s₀) :
    ∀ s ∈ Ioo a b, γ₁ s = γ₂ s := by
  obtain ⟨⟨ρ, c⟩, ⟨hdet, heq⟩, _⟩ := existsUnique_rigidMotion_of_frenet_eqOn_Ioo hs₀ hγ₁ hγ₂
    hs₁ hs₂ hκpos hκeq hτeq
  have hreg₁ : deriv γ₁ s₀ ≠ 0 := (frenetCurvature_pos_iff.mp (hκpos s₀ hs₀)).1
  have hacc₁ : curveNormalAccel γ₁ s₀ ≠ 0 := (frenetCurvature_pos_iff.mp (hκpos s₀ hs₀)).2
  have hreg₂ : deriv γ₂ s₀ ≠ 0 :=
    (frenetCurvature_pos_iff.mp ((hκeq s₀ hs₀) ▸ hκpos s₀ hs₀)).1
  have hacc₂ : curveNormalAccel γ₂ s₀ ≠ 0 :=
    (frenetCurvature_pos_iff.mp ((hκeq s₀ hs₀) ▸ hκpos s₀ hs₀)).2
  have hf₁ := isRightHandedFrame3_frenetFrame hreg₁ hacc₁
  have hf₂ := isRightHandedFrame3_frenetFrame hreg₂ hacc₂
  have hb₀ : curveBinormal γ₁ s₀ = curveBinormal γ₂ s₀ := by
    rw [curveBinormal_eq_cross3, curveBinormal_eq_cross3, ht₀, hn₀]
  have hρ_uniq := hf₁.existsUnique_linearIsometryEquiv_det_one hf₂
  have hρ_is_id : ρ = LinearIsometryEquiv.refl ℝ ℝ³ := by
    have hopen : IsOpen (Ioo a b) := isOpen_Ioo
    have hev : (fun s ↦ ρ (γ₁ s) + c) =ᶠ[nhds s₀] γ₂ :=
      Filter.eventually_of_mem (hopen.mem_nhds hs₀) fun s hs ↦ (heq s hs).symm
    have hγ₁_at : ContDiffAt ℝ 3 γ₁ s₀ := hγ₁.contDiffAt (hopen.mem_nhds hs₀)
    have hTρ : ρ (curveTangent γ₁ s₀) = curveTangent γ₂ s₀ := by
      have h1 := curveTangent_rigidMotion ρ.toLinearIsometry c
        (hγ₁_at.differentiableAt (by norm_num))
      have h2 : curveTangent (fun s ↦ ρ (γ₁ s) + c) s₀ = curveTangent γ₂ s₀ := by
        simp only [curveTangent_def, hev.deriv_eq]
      exact h1.symm.trans h2
    have hNρ : ρ (principalNormal γ₁ s₀) = principalNormal γ₂ s₀ := by
      have h1 := principalNormal_rigidMotion ρ.toLinearIsometry c (hγ₁_at.of_le (by norm_num))
      have h2 : principalNormal (fun s ↦ ρ (γ₁ s) + c) s₀ = principalNormal γ₂ s₀ := by
        have hev_d : deriv (fun s ↦ ρ (γ₁ s) + c) =ᶠ[nhds s₀] deriv γ₂ := hev.deriv
        simp only [principalNormal_def, curveNormalAccel_def, hev.deriv_eq, hev_d.deriv_eq]
      exact h1.symm.trans h2
    have hBρ : ρ (curveBinormal γ₁ s₀) = curveBinormal γ₂ s₀ := by
      rw [curveBinormal_eq_cross3, ← cross3_linearIsometryEquiv_of_det_one hdet,
        hTρ, hNρ, ← curveBinormal_eq_cross3]
    have hid_det : (LinearIsometryEquiv.refl ℝ ℝ³).toLinearMap.det = 1 := by simp
    exact hρ_uniq.unique ⟨hdet, hTρ, hNρ, hBρ⟩
      ⟨hid_det, ht₀, hn₀, hb₀⟩
  have hc_zero : c = 0 := by
    have hpt := heq s₀ hs₀
    rw [hρ_is_id, LinearIsometryEquiv.coe_refl, id_eq, hp₀] at hpt
    exact add_eq_left.mp hpt.symm
  intro s hs
  have hpt := heq s hs
  rw [hρ_is_id, hc_zero, LinearIsometryEquiv.coe_refl, id_eq, add_zero] at hpt
  exact hpt.symm

/-- **Fundamental Theorem of Space Curves (Existence for the Cauchy IVP)**: given a $C^1$
strictly positive curvature function $\kappa : \mathbb{R} \to \mathbb{R}$ and continuous torsion
$\tau : \mathbb{R} \to \mathbb{R}$ on an open interval $(a, b)$, a base point $s_0 \in (a, b)$,
an initial position $p_0 \in \mathbb{R}^3$, and an initial right-handed orthonormal frame
$(t_0, n_0, b_0)$, there exists a $C^3$ unit-speed space curve
$\gamma : \mathbb{R} \to \mathbb{R}^3$ on $(a, b)$ satisfying $\gamma(s_0) = p_0$,
$(T_\gamma(s_0), N_\gamma(s_0), B_\gamma(s_0)) = (t_0, n_0, b_0)$, $\kappa_\gamma(s) = \kappa(s)$,
and $\tau_\gamma(s) = \tau(s)$ for all $s \in (a, b)$. -/
theorem exists_unitSpeed_curve_of_curvature_torsion_ivp {a b s₀ : ℝ} (hs₀ : s₀ ∈ Ioo a b)
    {κ τ : ℝ → ℝ} (hκ : ContDiffOn ℝ 1 κ (Ioo a b)) (hκ_pos : ∀ s ∈ Ioo a b, 0 < κ s)
    (hτ : ContinuousOn τ (Ioo a b)) (p₀ : ℝ³) {t₀ n₀ b₀ : ℝ³}
    (hf₀ : IsRightHandedFrame3 t₀ n₀ b₀) :
    ∃ γ : ℝ → ℝ³,
      ContDiffOn ℝ 3 γ (Ioo a b) ∧
      (∀ s ∈ Ioo a b, ‖deriv γ s‖ = 1) ∧
      γ s₀ = p₀ ∧
      curveTangent γ s₀ = t₀ ∧
      principalNormal γ s₀ = n₀ ∧
      curveBinormal γ s₀ = b₀ ∧
      (∀ s ∈ Ioo a b, frenetCurvature γ s = κ s) ∧
      (∀ s ∈ Ioo a b, frenetTorsion γ s = τ s) := by
  obtain ⟨T, N, B, hT0, hN0, hB0, hT_deriv, hN_deriv, hB_deriv, hf_all⟩ :=
    exists_frenetFrame_ode_on_Ioo hs₀ hκ.continuousOn hτ hf₀
  have hopen : IsOpen (Ioo a b) := isOpen_Ioo
  have hT_cont : ContinuousOn T (Ioo a b) := fun s hs ↦
    (hT_deriv s hs).continuousAt.continuousWithinAt
  have hN_cont : ContinuousOn N (Ioo a b) := fun s hs ↦
    (hN_deriv s hs).continuousAt.continuousWithinAt
  have hB_cont : ContinuousOn B (Ioo a b) := fun s hs ↦
    (hB_deriv s hs).continuousAt.continuousWithinAt
  let γ : ℝ → ℝ³ := fun s ↦ p₀ + ∫ u in s₀..s, T u
  have hγ_deriv : ∀ s ∈ Ioo a b, HasDerivAt γ (T s) s := fun s hs ↦ by
    have h := (hasDerivAt_const s p₀).add (continuousOn_intervalIntegral_right hs₀ hT_cont s hs)
    exact h.congr_deriv (zero_add (T s))
  have hdγ_eq : EqOn (deriv γ) T (Ioo a b) := fun s hs ↦ (hγ_deriv s hs).deriv
  have hN_c1 : ContDiffOn ℝ 1 N (Ioo a b) := by
    rw [show (1 : ℕ∞ω) = (0 : ℕ∞ω) + 1 by norm_num, contDiffOn_succ_iff_deriv_of_isOpen hopen]
    refine ⟨fun s hs ↦ (hN_deriv s hs).differentiableAt.differentiableWithinAt,
      fun h ↦ by simp at h, ?_⟩
    have hdN_eq : EqOn (deriv N) (fun s ↦ -(κ s • T s) + τ s • B s) (Ioo a b) := fun s hs ↦
      (hN_deriv s hs).deriv
    rw [contDiffOn_zero]
    refine ContinuousOn.congr ?_ hdN_eq
    exact ((hκ.continuousOn.smul hT_cont).neg).add (hτ.smul hB_cont)
  have hdT_c1 : ContDiffOn ℝ 1 (deriv T) (Ioo a b) :=
    (hκ.smul hN_c1).congr fun s hs ↦ (hT_deriv s hs).deriv
  have hT_c2 : ContDiffOn ℝ 2 T (Ioo a b) := by
    rw [show (2 : ℕ∞ω) = 1 + 1 by norm_num, contDiffOn_succ_iff_deriv_of_isOpen hopen]
    exact ⟨fun s hs ↦ (hT_deriv s hs).differentiableAt.differentiableWithinAt,
      fun h ↦ by simp at h, hdT_c1⟩
  have hγ_c3 : ContDiffOn ℝ 3 γ (Ioo a b) := by
    rw [show (3 : ℕ∞ω) = 2 + 1 by norm_num, contDiffOn_succ_iff_deriv_of_isOpen hopen]
    exact ⟨fun s hs ↦ (hγ_deriv s hs).differentiableAt.differentiableWithinAt,
      fun h ↦ by simp at h, hT_c2.congr hdγ_eq⟩
  have hspd : ∀ s ∈ Ioo a b, ‖deriv γ s‖ = 1 := fun s hs ↦ by
    rw [hdγ_eq hs, (hf_all s hs).norm_t]
  have hγ0 : γ s₀ = p₀ := by simp [γ]
  have hT_ev : ∀ s ∈ Ioo a b, deriv γ =ᶠ[nhds s] T := fun s hs ↦
    Filter.eventually_of_mem (hopen.mem_nhds hs) hdγ_eq
  have hddγ : ∀ s ∈ Ioo a b, deriv (deriv γ) s = κ s • N s := fun s hs ↦ by
    rw [(hT_ev s hs).deriv_eq, (hT_deriv s hs).deriv]
  have hTan_eq : ∀ s ∈ Ioo a b, curveTangent γ s = T s := fun s hs ↦ by
    rw [curveTangent_def, hspd s hs, inv_one, one_smul, hdγ_eq hs]
  have hNorm_eq : ∀ s ∈ Ioo a b, principalNormal γ s = N s := fun s hs ↦ by
    have hγs : ContDiffAt ℝ 2 γ s := (hγ_c3.contDiffAt (hopen.mem_nhds hs)).of_le (by norm_num)
    have hu : ∀ᶠ r in nhds s, ‖deriv γ r‖ = 1 :=
      Filter.eventually_of_mem (hopen.mem_nhds hs) hspd
    have hacc : curveNormalAccel γ s = κ s • N s := by
      rw [curveNormalAccel_of_unitSpeed hγs hu, hddγ s hs]
    rw [principalNormal_def, hacc, norm_smul, Real.norm_of_nonneg (hκ_pos s hs).le,
      (hf_all s hs).norm_n, mul_one, smul_smul, inv_mul_cancel₀ (hκ_pos s hs).ne', one_smul]
  have hBin_eq : ∀ s ∈ Ioo a b, curveBinormal γ s = B s := fun s hs ↦ by
    rw [curveBinormal_eq_cross3, hTan_eq s hs, hNorm_eq s hs, (hf_all s hs).cross3_t_n]
  have hκ_eq : ∀ s ∈ Ioo a b, frenetCurvature γ s = κ s := fun s hs ↦ by
    have hγs : ContDiffAt ℝ 2 γ s := (hγ_c3.contDiffAt (hopen.mem_nhds hs)).of_le (by norm_num)
    have hu : ∀ᶠ r in nhds s, ‖deriv γ r‖ = 1 :=
      Filter.eventually_of_mem (hopen.mem_nhds hs) hspd
    rw [frenetCurvature_of_unitSpeed hγs hu, hddγ s hs, norm_smul,
      Real.norm_of_nonneg (hκ_pos s hs).le, (hf_all s hs).norm_n, mul_one]
  have hτ_eq : ∀ s ∈ Ioo a b, frenetTorsion γ s = τ s := fun s hs ↦ by
    have hB_ev : curveBinormal γ =ᶠ[nhds s] B :=
      Filter.eventually_of_mem (hopen.mem_nhds hs) hBin_eq
    rw [frenetTorsion_def, hspd s hs, inv_one, neg_one_mul, hB_ev.deriv_eq,
      (hB_deriv s hs).deriv, hNorm_eq s hs, inner_neg_left, real_inner_smul_left,
      (hf_all s hs).inner_n_n, mul_one, neg_neg]
  refine ⟨γ, hγ_c3, hspd, hγ0, ?_, ?_, ?_, hκ_eq, hτ_eq⟩
  · rw [hTan_eq s₀ hs₀, hT0]
  · rw [hNorm_eq s₀ hs₀, hN0]
  · rw [hBin_eq s₀ hs₀, hB0]

/-- **Fundamental Theorem of Space Curves (Unconditional Existence on an Open Interval)**:
for any open interval $(a, b)$ with $a < b$, any $C^1$ strictly positive function
$\kappa : \mathbb{R} \to \mathbb{R}$ on $(a, b)$, and any continuous function
$\tau : \mathbb{R} \to \mathbb{R}$ on $(a, b)$, there exists a $C^3$ unit-speed space curve
$\gamma : \mathbb{R} \to \mathbb{R}^3$ on $(a, b)$ with $\kappa_\gamma(s) = \kappa(s)$ and
$\tau_\gamma(s) = \tau(s)$ for all $s \in (a, b)$. -/
theorem exists_unitSpeed_curve_of_curvature_torsion_on_Ioo {a b : ℝ} (hab : a < b)
    {κ τ : ℝ → ℝ} (hκ : ContDiffOn ℝ 1 κ (Ioo a b)) (hκ_pos : ∀ s ∈ Ioo a b, 0 < κ s)
    (hτ : ContinuousOn τ (Ioo a b)) :
    ∃ γ : ℝ → ℝ³,
      ContDiffOn ℝ 3 γ (Ioo a b) ∧
      (∀ s ∈ Ioo a b, ‖deriv γ s‖ = 1) ∧
      (∀ s ∈ Ioo a b, frenetCurvature γ s = κ s) ∧
      (∀ s ∈ Ioo a b, frenetTorsion γ s = τ s) := by
  let s₀ : ℝ := (a + b) / 2
  have hs₀ : s₀ ∈ Ioo a b := ⟨by dsimp [s₀]; linarith, by dsimp [s₀]; linarith⟩
  obtain ⟨γ, hcd, hspd, _, _, _, _, hκeq, hτeq⟩ :=
    exists_unitSpeed_curve_of_curvature_torsion_ivp hs₀ hκ hκ_pos hτ 0
      isRightHandedFrame3_basisFun
  exact ⟨γ, hcd, hspd, hκeq, hτeq⟩

/-- **Non-uniqueness without initial position**: there exist distinct globally $C^3$ unit-speed
space curves having identical constant curvature $1 > 0$ and torsion $1$. -/
theorem exists_ne_unitSpeed_curves_same_curvature_torsion :
    ∃ γ₁ γ₂ : ℝ → ℝ³,
      ContDiff ℝ 3 γ₁ ∧ ContDiff ℝ 3 γ₂ ∧
      (∀ s : ℝ, ‖deriv γ₁ s‖ = 1) ∧ (∀ s : ℝ, ‖deriv γ₂ s‖ = 1) ∧
      (∀ s : ℝ, frenetCurvature γ₁ s = 1) ∧ (∀ s : ℝ, frenetCurvature γ₂ s = 1) ∧
      (∀ s : ℝ, frenetTorsion γ₁ s = 1) ∧ (∀ s : ℝ, frenetTorsion γ₂ s = 1) ∧
      γ₁ ≠ γ₂ := by
  let v : ℝ³ := EuclideanSpace.single 0 1
  let γ₁ : ℝ → ℝ³ := unitSpeedHelix 1 1
  let γ₂ : ℝ → ℝ³ := fun s ↦ unitSpeedHelix 1 1 s + v
  have h1 := isUnitSpeedHelix_iff.mp (isUnitSpeedHelix_unitSpeedHelix one_pos 1)
  have hv0 : v ≠ 0 := by
    intro h
    have h0 := congrArg (fun x : ℝ³ ↦ x.ofLp 0) h
    simp [v] at h0
  refine ⟨γ₁, γ₂, contDiff_unitSpeedHelix 1 1,
    (contDiff_unitSpeedHelix 1 1).add contDiff_const, h1.2.2.1, ?_, h1.2.2.2.1, ?_,
    h1.2.2.2.2, ?_, ?_⟩
  · intro s
    have hd : deriv γ₂ s = deriv γ₁ s := by
      have h : HasDerivAt γ₂ (deriv γ₁ s) s :=
        ((contDiff_unitSpeedHelix 1 1 (n := 1)).differentiable
          one_ne_zero s).hasDerivAt.add_const v
      exact h.deriv
    rw [hd, h1.2.2.1 s]
  · intro s
    have h := frenetCurvature_rigidMotion (LinearIsometry.id (R := ℝ) (E := ℝ³)) v
      ((contDiff_unitSpeedHelix 1 1 (n := 2)).contDiffAt (x := s))
    simpa [γ₂, γ₁, h1.2.2.2.1 s] using h
  · intro s
    have hreg : deriv γ₁ s ≠ 0 := by
      intro h0
      have hn := h1.2.2.1 s
      rw [h0, norm_zero] at hn
      norm_num at hn
    have hacc : curveNormalAccel γ₁ s ≠ 0 :=
      (frenetCurvature_pos_iff.mp (by rw [h1.2.2.2.1 s]; exact one_pos)).2
    have hdet : (LinearIsometryEquiv.refl ℝ ℝ³).toLinearMap.det = 1 := by simp
    have h := frenetTorsion_rigidMotion_of_det_one hdet v
      ((contDiff_unitSpeedHelix 1 1 (n := 3)).contDiffAt (x := s)) hreg hacc
    simpa [γ₂, γ₁, h1.2.2.2.2 s] using h
  · intro heq
    have h0 := congrFun heq 0
    have hz : γ₁ 0 + v = γ₁ 0 := by simpa [γ₂, γ₁] using h0.symm
    exact hv0 (add_eq_left.mp hz)

/-- **Sharpness of positivity $\kappa > 0$**: no space curve
$\gamma : \mathbb{R} \to \mathbb{R}^3$ can achieve a negative Frenet curvature $c < 0$ at any
parameter $s \in \mathbb{R}$. -/
theorem not_exists_curve_frenetCurvature_neg {c : ℝ} (hc : c < 0) (s : ℝ) :
    ¬ ∃ γ : ℝ → ℝ³, frenetCurvature γ s = c := by
  rintro ⟨γ, hγ⟩
  linarith [frenetCurvature_nonneg γ s]

end CurveExistence

end InnerProductGeometry
