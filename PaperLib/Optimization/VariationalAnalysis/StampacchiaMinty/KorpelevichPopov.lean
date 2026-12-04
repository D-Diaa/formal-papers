/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Optimization.Minimax.Extragradient
public import PaperLib.Optimization.Minimax.OptimisticGradient
public import PaperLib.Optimization.VariationalAnalysis.StampacchiaMinty.ExistenceProjection

/-!
# Korpelevich Extragradient and Popov Optimistic Methods for Variational Inequalities

This module develops the Hilbert-space convergence theory of Korpelevich's two-projection
extragradient method and Popov's single-call optimistic (past-extragradient) method for
Stampacchia and Minty variational inequalities on closed convex subsets of real inner product
spaces, proved unconditionally under standard Lean axioms:

1. **Korpelevich's extragradient method**: midpoint `y_k = P_C(x_k - γ F x_k)`
   (`PaperLib.Optimization.StampacchiaMinty.korpelevichMid`), full step
   `x_{k+1} = P_C(x_k - γ F y_k)` (`korpelevichStep`), iterate and midpoint sequences
   (`korpelevichSeq`, `korpelevichMidSeq`), and ergodic average (`korpelevichErgodicAvg`), bridged
   canonically to `Optimization.extragradientMid`, `Optimization.extragradientStep`,
   `Optimization.extragradientSeq`, and `Optimization.extragradientMidSeq`.
2. **Fejér monotonicity, `O(1/T)` residual decay, and finite-dimensional norm convergence**:
   strict Fejér descent `‖x_{k+1} - x*‖^2 ≤ ‖x_k - x*‖^2 - (1 - γ^2 L^2) ‖x_k - y_k‖^2`
   (`korpelevichStep_fejerMonotone`, `korpelevich_fejerMonotone`), monotonicity of distances
   (`korpelevichSeq_dist_antitone`), telescoping residual sum and
   `min_{k < T} ‖x_k - y_k‖^2 = O(1/T)` (`korpelevich_sum_residual_sq_le`,
   `korpelevich_min_residual_sq_le`, `korpelevich_exists_residual_sq_le`), vanishing residuals
   (`korpelevich_tendsto_residual_zero`), and finite-dimensional strong/norm convergence
   (`korpelevich_exists_tendsto_finiteDim`).
3. **Ergodic `D^2 / (2 γ T)` restricted Minty-gap rate and geometric linear convergence**:
   exact `D^2 / (2 γ T)` bound on Auslender's restricted dual gap `dualGapFun` at the ergodic
   average (`korpelevich_ergodic_dualGap_invT`), and explicit geometric linear convergence
   `‖x_k - x*‖^2 ≤ (1 - q)^k ‖x_0 - x*‖^2` for `μ`-strongly monotone `L`-Lipschitz operators
   (`korpelevich_linear_rate_stronglyMonotone`, `korpelevich_tendsto_of_stronglyMonotone`) in
   arbitrary real inner product spaces.
4. **Popov's single-call optimistic past-extragradient method**: `popovStep`, `popovSeq`,
   `popovPrev`, `popovLyapunov`, and `popovErgodicAvg`, bridged to
   `Optimization.optimisticGrad*`; Lyapunov-Fejér monotonicity, `O(1/T)` step-residual decay,
   exact `D^2 / (2 γ T)` ergodic restricted Minty-gap rate (`popov_ergodic_dualGap_invT`,
   `popovStep_fejer_and_ergodic_rate`), and finite-dimensional strong/norm convergence
   (`popov_exists_tendsto_finiteDim`).
5. **Bilinear saddle-point separation and strong-monotonicity examples**: for the planar bilinear
   saddle operator `F(u, v) = (v, -u)` (`bilinearSaddleOp`) on `ℝ^2`, forward gradient diverges
   geometrically (`‖x_k‖^2 = (1 + γ^2)^k → ∞`) for every `γ > 0`, whereas Korpelevich
   (`‖x_k‖^2 = (1 - γ^2 + γ^4)^k → 0`, `0 < γ < 1`) and Popov (`0 < γ < 1/2`) both converge to
   the unique solution `0`; plus linear convergence for the non-gradient strongly monotone
   operator `x ↦ x + bilinearSaddleOp x`.

## Main definitions

- `PaperLib.Optimization.StampacchiaMinty.korpelevichMid`,
  `PaperLib.Optimization.StampacchiaMinty.korpelevichStep`,
  `PaperLib.Optimization.StampacchiaMinty.korpelevichSeq`,
  `PaperLib.Optimization.StampacchiaMinty.korpelevichMidSeq`,
  `PaperLib.Optimization.StampacchiaMinty.korpelevichErgodicAvg`.
- `PaperLib.Optimization.StampacchiaMinty.popovStep`,
  `PaperLib.Optimization.StampacchiaMinty.popovSeq`,
  `PaperLib.Optimization.StampacchiaMinty.popovPrev`,
  `PaperLib.Optimization.StampacchiaMinty.popovLyapunov`,
  `PaperLib.Optimization.StampacchiaMinty.popovErgodicAvg`.
- `PaperLib.Optimization.StampacchiaMinty.bilinearSaddleOp`.

## Main results

- `PaperLib.Optimization.StampacchiaMinty.korpelevichStep_fejerMonotone`,
  `PaperLib.Optimization.StampacchiaMinty.korpelevich_fejerMonotone`,
  `PaperLib.Optimization.StampacchiaMinty.korpelevichSeq_dist_antitone`,
  `PaperLib.Optimization.StampacchiaMinty.korpelevich_sum_residual_sq_le`,
  `PaperLib.Optimization.StampacchiaMinty.korpelevich_min_residual_sq_le`,
  `PaperLib.Optimization.StampacchiaMinty.korpelevich_exists_residual_sq_le`,
  `PaperLib.Optimization.StampacchiaMinty.korpelevich_tendsto_residual_zero`,
  `PaperLib.Optimization.StampacchiaMinty.korpelevich_exists_tendsto_finiteDim`,
  `PaperLib.Optimization.StampacchiaMinty.korpelevich_ergodic_dualGap_invT`,
  `PaperLib.Optimization.StampacchiaMinty.korpelevich_linear_rate_stronglyMonotone`,
  `PaperLib.Optimization.StampacchiaMinty.korpelevich_tendsto_of_stronglyMonotone`.
- `PaperLib.Optimization.StampacchiaMinty.popov_ergodic_dualGap_invT`,
  `PaperLib.Optimization.StampacchiaMinty.popovStep_fejer_and_ergodic_rate`,
  `PaperLib.Optimization.StampacchiaMinty.popov_exists_tendsto_finiteDim`.
- `PaperLib.Optimization.StampacchiaMinty.forwardGrad_bilinearSaddleOp_diverges`,
  `PaperLib.Optimization.StampacchiaMinty.korpelevich_bilinearSaddleOp_norm_sq`,
  `PaperLib.Optimization.StampacchiaMinty.korpelevich_and_popov_converge_bilinearSaddleOp`,
  `PaperLib.Optimization.StampacchiaMinty.korpelevich_linear_rate_id_add_bilinearSaddleOp`.

## References

* G. M. Korpelevich, *The extragradient method for finding saddle points and other problems*,
  Èkonom. i Mat. Metody **12** (1976), no. 4, 747–756 (English transl.: Matekon **13** (1977),
  no. 4, 35–49).
* L. D. Popov, *A modification of the Arrow–Hurwicz method for search of saddle points*, Mat.
  Zametki **28** (1980), no. 5, 777–784 (English transl.: Math. Notes **28** (1980), no. 5,
  845–848).
* A. Nemirovski, *Prox-method with rate of convergence O(1/t) for variational inequalities with
  Lipschitz continuous monotone operators and smooth convex-concave saddle point problems*, SIAM J.
  Optim. **15** (2004), no. 1, 229–251.
* F. Facchinei and J.-S. Pang, *Finite-Dimensional Variational Inequalities and Complementarity
  Problems, Vol. II*, Springer Series in Operations Research, Springer-Verlag, New York, 2003,
  Ch. 12 (§12.1).
* [S. P. Boyd and L. Vandenberghe, *Convex Optimization*][boydVandenberghe2004] (2004), Cambridge
  University Press, ISBN 978-0-521-83378-3.
* [W. Rudin, *Functional Analysis*][rudin1991] (1991), 2nd ed., McGraw-Hill, New York,
  ISBN 0-07-054236-8, Zbl 0867.46001.

## Tags

variational inequality, extragradient, Korpelevich, Popov, optimistic gradient, Fejér monotonicity
-/

public section

open Filter Set Topology
open _root_.Optimization.StampacchiaMinty
open scoped InnerProductSpace

namespace PaperLib.Optimization.StampacchiaMinty

section PrivateHelpers

private lemma inner_ergodicAvg_sub_eq {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (v : H) (u : ℕ → H) (y : H) {T : ℕ} (hT : 0 < T) :
    ⟪v, (T : ℝ)⁻¹ • ∑ k ∈ Finset.range T, u k - y⟫_ℝ =
      (T : ℝ)⁻¹ * ∑ k ∈ Finset.range T, ⟪v, u k - y⟫_ℝ := by
  have hTne : (T : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hT.ne'
  have hy_avg : y = (T : ℝ)⁻¹ • ∑ _k ∈ Finset.range T, y := by
    rw [Finset.sum_const, Finset.card_range, ← Nat.cast_smul_eq_nsmul ℝ T y, smul_smul,
      inv_mul_cancel₀ hTne, one_smul]
  conv_lhs => rw [hy_avg]
  rw [← smul_sub, ← Finset.sum_sub_distrib, real_inner_smul_right, inner_sum]

private lemma one_sub_mul_sq_pos {γ L : ℝ} (hγ : 0 < γ) (hL : 0 ≤ L) (hstep : γ * L < 1) :
    0 < 1 - γ ^ 2 * L ^ 2 := by
  have hsq : γ ^ 2 * L ^ 2 < 1 := by
    rw [← mul_pow]
    nlinarith [mul_nonneg hγ.le hL]
  linarith

private lemma descent_sum_le {u d : ℕ → ℝ} {c : ℝ}
    (hdesc : ∀ k, u (k + 1) + c * d k ≤ u k) (T : ℕ) :
    u T + c * ∑ k ∈ Finset.range T, d k ≤ u 0 := by
  induction T with
  | zero => simp
  | succ m ih =>
      rw [Finset.sum_range_succ, mul_add]
      linarith [hdesc m]

private lemma descent_inf_le {u d : ℕ → ℝ} {c : ℝ} (hc : 0 < c)
    (hu_nn : ∀ k, 0 ≤ u k) (hdesc : ∀ k, u (k + 1) + c * d k ≤ u k)
    {T : ℕ} (hT : 0 < T) :
    (Finset.range T).inf' (Finset.nonempty_range_iff.mpr hT.ne') d ≤
      u 0 / (c * (T : ℝ)) := by
  have hne : (Finset.range T).Nonempty := Finset.nonempty_range_iff.mpr hT.ne'
  set m := (Finset.range T).inf' hne d
  have hsum : ∑ k ∈ Finset.range T, d k ≤ u 0 / c := by
    have htele := descent_sum_le hdesc T
    have hmul : c * ∑ k ∈ Finset.range T, d k ≤ u 0 := by linarith [hu_nn T]
    exact (le_div_iff₀' hc).mpr hmul
  have hm_le : (T : ℝ) * m ≤ ∑ k ∈ Finset.range T, d k := by
    calc (T : ℝ) * m
        = ∑ _k ∈ Finset.range T, m := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ ≤ ∑ k ∈ Finset.range T, d k := Finset.sum_le_sum fun k hk ↦ Finset.inf'_le d hk
  have hTpos : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  have hcT : 0 < c * (T : ℝ) := mul_pos hc hTpos
  refine (le_div_iff₀ hcT).mpr ?_
  have h1 : (T : ℝ) * m ≤ u 0 / c := hm_le.trans hsum
  have h2 := mul_le_mul_of_nonneg_left h1 hc.le
  rw [mul_div_cancel₀ _ hc.ne'] at h2
  linarith

private lemma ergodic_dualGap_invT_of_monotone {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {C B : Set H} {F : H → H} {γ D : ℝ} {u : ℕ → H} {x₀ : H}
    {T : ℕ} (hT : 0 < T) (hγ : 0 < γ) (hBne : B.Nonempty) (hBC : B ⊆ C) (hD : 0 ≤ D)
    (hmono : GameTheory.IsMonotoneOperatorOn C F) (hu_mem : ∀ k, u k ∈ C)
    (hBdiam : ∀ y ∈ B, ‖x₀ - y‖ ≤ D)
    (herg : ∀ y ∈ C, (T : ℝ)⁻¹ * ∑ k ∈ Finset.range T, ⟪u k - y, F (u k)⟫_ℝ ≤
      (2 * γ * (T : ℝ))⁻¹ * ‖x₀ - y‖ ^ 2) :
    dualGapFun B F ((T : ℝ)⁻¹ • ∑ k ∈ Finset.range T, u k) ≤ D ^ 2 / (2 * γ * (T : ℝ)) := by
  refine dualGapFun_le_of_forall hBne fun y hyB ↦ ?_
  have hyC : y ∈ C := hBC hyB
  rw [inner_ergodicAvg_sub_eq _ _ _ hT]
  have hmono_sum :
      (T : ℝ)⁻¹ * ∑ k ∈ Finset.range T, ⟪F y, u k - y⟫_ℝ ≤
        (T : ℝ)⁻¹ * ∑ k ∈ Finset.range T, ⟪u k - y, F (u k)⟫_ℝ := by
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ ↦ ?_) (by positivity)
    have hm := hmono _ (hu_mem k) y hyC
    rw [inner_sub_left] at hm
    rw [real_inner_comm (F (u k))]
    linarith
  have hsq : ‖x₀ - y‖ ^ 2 ≤ D ^ 2 := by
    rw [← sq_abs ‖x₀ - y‖, ← sq_abs D, abs_of_nonneg (norm_nonneg _), abs_of_nonneg hD]
    exact pow_le_pow_left₀ (norm_nonneg _) (hBdiam y hyB) 2
  calc (T : ℝ)⁻¹ * ∑ k ∈ Finset.range T, ⟪F y, u k - y⟫_ℝ
      ≤ (T : ℝ)⁻¹ * ∑ k ∈ Finset.range T, ⟪u k - y, F (u k)⟫_ℝ := hmono_sum
    _ ≤ (2 * γ * (T : ℝ))⁻¹ * ‖x₀ - y‖ ^ 2 := herg y hyC
    _ ≤ (2 * γ * (T : ℝ))⁻¹ * D ^ 2 :=
        mul_le_mul_of_nonneg_left hsq (inv_nonneg.mpr (by positivity))
    _ = D ^ 2 / (2 * γ * (T : ℝ)) := by rw [div_eq_inv_mul]

end PrivateHelpers

section KorpelevichDefs

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Predictor (extrapolation) midpoint of Korpelevich's extragradient method:
`korpelevichMid C hne hcomp hconv F γ x = P_C(x - γ • F x)`. -/
noncomputable def korpelevichMid (C : Set H) (hne : C.Nonempty) (hcomp : IsComplete C)
    (hconv : Convex ℝ C) (F : H → H) (γ : ℝ) (x : H) : H :=
  _root_.Optimization.extragradientMid C hne hcomp hconv F γ x

/-- Definitional unfolding of `korpelevichMid`. -/
lemma korpelevichMid_def (C : Set H) (hne : C.Nonempty) (hcomp : IsComplete C)
    (hconv : Convex ℝ C) (F : H → H) (γ : ℝ) :
    korpelevichMid C hne hcomp hconv F γ =
      fun x ↦ GameTheory.hilbertProjection C hne hcomp hconv (x - γ • F x) := by
  funext x
  exact _root_.Optimization.extragradientMid_apply C hne hcomp hconv F γ x

/-- Pointwise evaluation of `korpelevichMid`. -/
@[grind =]
lemma korpelevichMid_apply (C : Set H) (hne : C.Nonempty) (hcomp : IsComplete C)
    (hconv : Convex ℝ C) (F : H → H) (γ : ℝ) (x : H) :
    korpelevichMid C hne hcomp hconv F γ x =
      GameTheory.hilbertProjection C hne hcomp hconv (x - γ • F x) := by
  exact _root_.Optimization.extragradientMid_apply C hne hcomp hconv F γ x

/-- Bridge between `korpelevichMid` and `Optimization.extragradientMid`. -/
lemma korpelevichMid_eq_extragradientMid (C : Set H) (hne : C.Nonempty) (hcomp : IsComplete C)
    (hconv : Convex ℝ C) (F : H → H) (γ : ℝ) (x : H) :
    korpelevichMid C hne hcomp hconv F γ x =
      _root_.Optimization.extragradientMid C hne hcomp hconv F γ x := by
  rfl

/-- The Korpelevich midpoint always lies in the constraint set `C`. -/
lemma korpelevichMid_mem (C : Set H) (hne : C.Nonempty) (hcomp : IsComplete C)
    (hconv : Convex ℝ C) (F : H → H) (γ : ℝ) (x : H) :
    korpelevichMid C hne hcomp hconv F γ x ∈ C :=
  _root_.Optimization.extragradientMid_mem C hne hcomp hconv F γ x

/-- Corrector (full) step of Korpelevich's two-projection extragradient method:
`korpelevichStep C hne hcomp hconv F γ x = P_C(x - γ • F (P_C(x - γ • F x)))`. -/
noncomputable def korpelevichStep (C : Set H) (hne : C.Nonempty) (hcomp : IsComplete C)
    (hconv : Convex ℝ C) (F : H → H) (γ : ℝ) (x : H) : H :=
  _root_.Optimization.extragradientStep C hne hcomp hconv F γ x

/-- Definitional unfolding of `korpelevichStep`. -/
lemma korpelevichStep_def (C : Set H) (hne : C.Nonempty) (hcomp : IsComplete C)
    (hconv : Convex ℝ C) (F : H → H) (γ : ℝ) :
    korpelevichStep C hne hcomp hconv F γ =
      fun x ↦ GameTheory.hilbertProjection C hne hcomp hconv
        (x - γ • F (korpelevichMid C hne hcomp hconv F γ x)) := by
  funext x
  exact _root_.Optimization.extragradientStep_apply C hne hcomp hconv F γ x

/-- Pointwise evaluation of `korpelevichStep`. -/
@[grind =]
lemma korpelevichStep_apply (C : Set H) (hne : C.Nonempty) (hcomp : IsComplete C)
    (hconv : Convex ℝ C) (F : H → H) (γ : ℝ) (x : H) :
    korpelevichStep C hne hcomp hconv F γ x =
      GameTheory.hilbertProjection C hne hcomp hconv
        (x - γ • F (korpelevichMid C hne hcomp hconv F γ x)) := by
  exact _root_.Optimization.extragradientStep_apply C hne hcomp hconv F γ x

/-- Bridge between `korpelevichStep` and `Optimization.extragradientStep`. -/
lemma korpelevichStep_eq_extragradientStep (C : Set H) (hne : C.Nonempty) (hcomp : IsComplete C)
    (hconv : Convex ℝ C) (F : H → H) (γ : ℝ) (x : H) :
    korpelevichStep C hne hcomp hconv F γ x =
      _root_.Optimization.extragradientStep C hne hcomp hconv F γ x := by
  rfl

/-- The Korpelevich full step always lies in the constraint set `C`. -/
lemma korpelevichStep_mem (C : Set H) (hne : C.Nonempty) (hcomp : IsComplete C)
    (hconv : Convex ℝ C) (F : H → H) (γ : ℝ) (x : H) :
    korpelevichStep C hne hcomp hconv F γ x ∈ C :=
  _root_.Optimization.extragradientStep_mem C hne hcomp hconv F γ x

/-- Iterate sequence `x_k` of Korpelevich's projected extragradient method starting from `x₀`. -/
noncomputable def korpelevichSeq (C : Set H) (hne : C.Nonempty) (hcomp : IsComplete C)
    (hconv : Convex ℝ C) (F : H → H) (γ : ℝ) (x₀ : H) : ℕ → H :=
  _root_.Optimization.extragradientSeq C hne hcomp hconv F γ x₀

/-- Definitional unfolding of `korpelevichSeq`. -/
lemma korpelevichSeq_def (C : Set H) (hne : C.Nonempty) (hcomp : IsComplete C)
    (hconv : Convex ℝ C) (F : H → H) (γ : ℝ) (x₀ : H) :
    korpelevichSeq C hne hcomp hconv F γ x₀ =
      _root_.Optimization.extragradientSeq C hne hcomp hconv F γ x₀ := by
  rfl

/-- Initial value of `korpelevichSeq`. -/
@[simp, grind =]
lemma korpelevichSeq_zero (C : Set H) (hne : C.Nonempty) (hcomp : IsComplete C)
    (hconv : Convex ℝ C) (F : H → H) (γ : ℝ) (x₀ : H) :
    korpelevichSeq C hne hcomp hconv F γ x₀ 0 = x₀ := by
  exact _root_.Optimization.extragradientSeq_zero C hne hcomp hconv F γ x₀

/-- Recursive step of `korpelevichSeq`. -/
@[simp, grind =]
lemma korpelevichSeq_succ (C : Set H) (hne : C.Nonempty) (hcomp : IsComplete C)
    (hconv : Convex ℝ C) (F : H → H) (γ : ℝ) (x₀ : H) (k : ℕ) :
    korpelevichSeq C hne hcomp hconv F γ x₀ (k + 1) =
      korpelevichStep C hne hcomp hconv F γ (korpelevichSeq C hne hcomp hconv F γ x₀ k) := by
  exact _root_.Optimization.extragradientSeq_succ C hne hcomp hconv F γ x₀ k

/-- All Korpelevich iterates lie in `C` when `x₀ ∈ C`. -/
lemma korpelevichSeq_mem (C : Set H) (hne : C.Nonempty) (hcomp : IsComplete C)
    (hconv : Convex ℝ C) (F : H → H) (γ : ℝ) {x₀ : H} (hx₀ : x₀ ∈ C) (k : ℕ) :
    korpelevichSeq C hne hcomp hconv F γ x₀ k ∈ C :=
  _root_.Optimization.extragradientSeq_mem C hne hcomp hconv F γ hx₀ k

/-- Midpoint sequence `y_k = P_C(x_k - γ F x_k)` associated with `korpelevichSeq`. -/
noncomputable def korpelevichMidSeq (C : Set H) (hne : C.Nonempty) (hcomp : IsComplete C)
    (hconv : Convex ℝ C) (F : H → H) (γ : ℝ) (x₀ : H) (k : ℕ) : H :=
  _root_.Optimization.extragradientMidSeq C hne hcomp hconv F γ x₀ k

/-- Definitional unfolding of `korpelevichMidSeq`. -/
lemma korpelevichMidSeq_def (C : Set H) (hne : C.Nonempty) (hcomp : IsComplete C)
    (hconv : Convex ℝ C) (F : H → H) (γ : ℝ) (x₀ : H) :
    korpelevichMidSeq C hne hcomp hconv F γ x₀ =
      _root_.Optimization.extragradientMidSeq C hne hcomp hconv F γ x₀ := by
  rfl

/-- Pointwise evaluation of `korpelevichMidSeq`. -/
@[grind =]
lemma korpelevichMidSeq_apply (C : Set H) (hne : C.Nonempty) (hcomp : IsComplete C)
    (hconv : Convex ℝ C) (F : H → H) (γ : ℝ) (x₀ : H) (k : ℕ) :
    korpelevichMidSeq C hne hcomp hconv F γ x₀ k =
      korpelevichMid C hne hcomp hconv F γ (korpelevichSeq C hne hcomp hconv F γ x₀ k) := by
  exact _root_.Optimization.extragradientMidSeq_apply C hne hcomp hconv F γ x₀ k

/-- All Korpelevich midpoints lie in `C`. -/
lemma korpelevichMidSeq_mem (C : Set H) (hne : C.Nonempty) (hcomp : IsComplete C)
    (hconv : Convex ℝ C) (F : H → H) (γ : ℝ) (x₀ : H) (k : ℕ) :
    korpelevichMidSeq C hne hcomp hconv F γ x₀ k ∈ C :=
  _root_.Optimization.extragradientMidSeq_mem C hne hcomp hconv F γ x₀ k

/-- Ergodic (Cesàro) average `(1 / T) ∑_{k=0}^{T-1} y_k` of the Korpelevich midpoint sequence. -/
noncomputable def korpelevichErgodicAvg (C : Set H) (hne : C.Nonempty) (hcomp : IsComplete C)
    (hconv : Convex ℝ C) (F : H → H) (γ : ℝ) (x₀ : H) (T : ℕ) : H :=
  (T : ℝ)⁻¹ • ∑ k ∈ Finset.range T, korpelevichMidSeq C hne hcomp hconv F γ x₀ k

/-- Definitional unfolding of `korpelevichErgodicAvg`. -/
lemma korpelevichErgodicAvg_def (C : Set H) (hne : C.Nonempty) (hcomp : IsComplete C)
    (hconv : Convex ℝ C) (F : H → H) (γ : ℝ) (x₀ : H) (T : ℕ) :
    korpelevichErgodicAvg C hne hcomp hconv F γ x₀ T =
      (T : ℝ)⁻¹ • ∑ k ∈ Finset.range T, korpelevichMidSeq C hne hcomp hconv F γ x₀ k := by
  rfl

/-- The ergodic average of Korpelevich midpoints lies in the convex set `C` for every `T > 0`. -/
lemma korpelevichErgodicAvg_mem (C : Set H) (hne : C.Nonempty) (hcomp : IsComplete C)
    (hconv : Convex ℝ C) (F : H → H) (γ : ℝ) (x₀ : H) {T : ℕ} (hT : 0 < T) :
    korpelevichErgodicAvg C hne hcomp hconv F γ x₀ T ∈ C :=
  _root_.Optimization.ergodicAvg_mem_convex hconv (Nat.succ_le_of_lt hT)
    fun k _ ↦ korpelevichMidSeq_mem C hne hcomp hconv F γ x₀ k

end KorpelevichDefs

section KorpelevichTheory

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- **One-step Korpelevich Fejér monotonicity**: for a monotone `L`-Lipschitz operator `F` on `C`,
step size `γ > 0`, `x ∈ C`, and any Stampacchia solution `xStar`,
`‖x⁺ - x*‖^2 ≤ ‖x - x*‖^2 - (1 - γ^2 L^2) ‖x - y‖^2`, where `y = P_C(x - γ F x)`. -/
theorem korpelevichStep_fejerMonotone {C : Set H} (hne : C.Nonempty) (hcomp : IsComplete C)
    (hconv : Convex ℝ C) {F : H → H} {γ L : ℝ} (hγ : 0 < γ)
    (hmono : GameTheory.IsMonotoneOperatorOn C F)
    (hlip : ∀ u ∈ C, ∀ v ∈ C, ‖F u - F v‖ ≤ L * ‖u - v‖)
    {x : H} (hx : x ∈ C) {xStar : H} (hsol : IsStampacchiaSol C F xStar) :
    ‖korpelevichStep C hne hcomp hconv F γ x - xStar‖ ^ 2 ≤
      ‖x - xStar‖ ^ 2 - (1 - γ ^ 2 * L ^ 2) *
        ‖x - korpelevichMid C hne hcomp hconv F γ x‖ ^ 2 := by
  set y := korpelevichMid C hne hcomp hconv F γ x
  have hy : y ∈ C := korpelevichMid_mem C hne hcomp hconv F γ x
  have hmid := _root_.Optimization.inner_extragradientMid_sub_le_mid hne hcomp hconv hγ x
    (hlip x hx y hy) hsol.mem
  have hminty : 0 ≤ ⟪y - xStar, F y⟫_ℝ := by
    rw [real_inner_comm]
    exact (hsol.isMintySol_of_monotone hmono).inner_nonneg hy
  have h2γ : 0 < 2 * γ := by positivity
  have hmul := mul_le_mul_of_nonneg_left (hminty.trans hmid) h2γ.le
  change 2 * γ * 0 ≤ 2 * γ *
      ((2 * γ)⁻¹ * ‖x - xStar‖ ^ 2 -
        (2 * γ)⁻¹ * ‖korpelevichStep C hne hcomp hconv F γ x - xStar‖ ^ 2 -
        ((1 - γ ^ 2 * L ^ 2) / (2 * γ)) * ‖y - x‖ ^ 2) at hmul
  rw [norm_sub_rev x y]
  field_simp at hmul
  linarith

/-- **Strict Fejér monotonicity of Korpelevich's extragradient sequence**: for a monotone
`L`-Lipschitz operator `F` on `C`, `γ > 0`, `x₀ ∈ C`, and any Stampacchia solution `xStar`,
`‖x_{k+1} - x*‖^2 ≤ ‖x_k - x*‖^2 - (1 - γ^2 L^2) ‖x_k - y_k‖^2` for every `k : ℕ`. -/
theorem korpelevich_fejerMonotone {C : Set H} (hne : C.Nonempty) (hcomp : IsComplete C)
    (hconv : Convex ℝ C) {F : H → H} {γ L : ℝ} (hγ : 0 < γ)
    (hmono : GameTheory.IsMonotoneOperatorOn C F)
    (hlip : ∀ u ∈ C, ∀ v ∈ C, ‖F u - F v‖ ≤ L * ‖u - v‖)
    {x₀ : H} (hx₀ : x₀ ∈ C) {xStar : H} (hsol : IsStampacchiaSol C F xStar) (k : ℕ) :
    ‖korpelevichSeq C hne hcomp hconv F γ x₀ (k + 1) - xStar‖ ^ 2 ≤
      ‖korpelevichSeq C hne hcomp hconv F γ x₀ k - xStar‖ ^ 2 -
        (1 - γ ^ 2 * L ^ 2) *
          ‖korpelevichSeq C hne hcomp hconv F γ x₀ k -
            korpelevichMidSeq C hne hcomp hconv F γ x₀ k‖ ^ 2 :=
  korpelevichStep_fejerMonotone hne hcomp hconv hγ hmono hlip
    (korpelevichSeq_mem C hne hcomp hconv F γ hx₀ k) hsol

/-- Distance-to-solution monotonicity (`Antitone`) of `korpelevichSeq` whenever `γ * L < 1`. -/
theorem korpelevichSeq_dist_antitone {C : Set H} (hne : C.Nonempty) (hcomp : IsComplete C)
    (hconv : Convex ℝ C) {F : H → H} {γ L : ℝ} (hγ : 0 < γ) (hL : 0 ≤ L) (hstep : γ * L < 1)
    (hmono : GameTheory.IsMonotoneOperatorOn C F)
    (hlip : ∀ u ∈ C, ∀ v ∈ C, ‖F u - F v‖ ≤ L * ‖u - v‖)
    {x₀ : H} (hx₀ : x₀ ∈ C) {xStar : H} (hsol : IsStampacchiaSol C F xStar) :
    Antitone (fun k ↦ ‖korpelevichSeq C hne hcomp hconv F γ x₀ k - xStar‖) :=
  _root_.Optimization.norm_extragradientSeq_antitone hne hcomp hconv hγ hL hstep hmono hlip hx₀
    (isStampacchiaSol_iff_isVariationalInequalitySol.mp hsol)

/-- Telescoping squared-residual sum bound for Korpelevich's extragradient method:
`∑_{k=0}^{T-1} ‖x_k - y_k‖^2 ≤ ‖x₀ - x*‖^2 / (1 - γ^2 L^2)`. -/
theorem korpelevich_sum_residual_sq_le {C : Set H} (hne : C.Nonempty) (hcomp : IsComplete C)
    (hconv : Convex ℝ C) {F : H → H} {γ L : ℝ} (hγ : 0 < γ) (hL : 0 ≤ L) (hstep : γ * L < 1)
    (hmono : GameTheory.IsMonotoneOperatorOn C F)
    (hlip : ∀ u ∈ C, ∀ v ∈ C, ‖F u - F v‖ ≤ L * ‖u - v‖)
    {x₀ : H} (hx₀ : x₀ ∈ C) {xStar : H} (hsol : IsStampacchiaSol C F xStar) (T : ℕ) :
    ∑ k ∈ Finset.range T,
        ‖korpelevichSeq C hne hcomp hconv F γ x₀ k -
          korpelevichMidSeq C hne hcomp hconv F γ x₀ k‖ ^ 2 ≤
      ‖x₀ - xStar‖ ^ 2 / (1 - γ ^ 2 * L ^ 2) := by
  have h1_pos : 0 < 1 - γ ^ 2 * L ^ 2 := one_sub_mul_sq_pos hγ hL hstep
  have hdesc : ∀ k,
      ‖korpelevichSeq C hne hcomp hconv F γ x₀ (k + 1) - xStar‖ ^ 2 +
        (1 - γ ^ 2 * L ^ 2) *
          ‖korpelevichSeq C hne hcomp hconv F γ x₀ k -
            korpelevichMidSeq C hne hcomp hconv F γ x₀ k‖ ^ 2 ≤
      ‖korpelevichSeq C hne hcomp hconv F γ x₀ k - xStar‖ ^ 2 := fun k ↦ by
    linarith [korpelevich_fejerMonotone hne hcomp hconv hγ hmono hlip hx₀ hsol k]
  have htele := descent_sum_le
    (u := fun k ↦ ‖korpelevichSeq C hne hcomp hconv F γ x₀ k - xStar‖ ^ 2)
    (d := fun k ↦ ‖korpelevichSeq C hne hcomp hconv F γ x₀ k -
      korpelevichMidSeq C hne hcomp hconv F γ x₀ k‖ ^ 2)
    hdesc T
  have hnn : 0 ≤ ‖korpelevichSeq C hne hcomp hconv F γ x₀ T - xStar‖ ^ 2 := sq_nonneg _
  rw [korpelevichSeq_zero] at htele
  exact (le_div_iff₀' h1_pos).mpr (by linarith)

/-- Exact `O(1/T)` best-iterate squared-residual decay for Korpelevich's extragradient method:
`min_{k < T} ‖x_k - y_k‖^2 ≤ ‖x₀ - x*‖^2 / ((1 - γ^2 L^2) * T)`. -/
theorem korpelevich_min_residual_sq_le {C : Set H} (hne : C.Nonempty) (hcomp : IsComplete C)
    (hconv : Convex ℝ C) {F : H → H} {γ L : ℝ} (hγ : 0 < γ) (hL : 0 ≤ L) (hstep : γ * L < 1)
    (hmono : GameTheory.IsMonotoneOperatorOn C F)
    (hlip : ∀ u ∈ C, ∀ v ∈ C, ‖F u - F v‖ ≤ L * ‖u - v‖)
    {x₀ : H} (hx₀ : x₀ ∈ C) {xStar : H} (hsol : IsStampacchiaSol C F xStar)
    {T : ℕ} (hT : 0 < T) :
    (Finset.range T).inf' (Finset.nonempty_range_iff.mpr hT.ne')
        (fun k ↦ ‖korpelevichSeq C hne hcomp hconv F γ x₀ k -
          korpelevichMidSeq C hne hcomp hconv F γ x₀ k‖ ^ 2) ≤
      ‖x₀ - xStar‖ ^ 2 / ((1 - γ ^ 2 * L ^ 2) * (T : ℝ)) := by
  have h1_pos : 0 < 1 - γ ^ 2 * L ^ 2 := one_sub_mul_sq_pos hγ hL hstep
  have hinf := descent_inf_le
    (u := fun k ↦ ‖korpelevichSeq C hne hcomp hconv F γ x₀ k - xStar‖ ^ 2)
    (d := fun k ↦ ‖korpelevichSeq C hne hcomp hconv F γ x₀ k -
      korpelevichMidSeq C hne hcomp hconv F γ x₀ k‖ ^ 2)
    h1_pos (fun _ ↦ sq_nonneg _)
    (fun k ↦ by linarith [korpelevich_fejerMonotone hne hcomp hconv hγ hmono hlip hx₀ hsol k]) hT
  simpa only [korpelevichSeq_zero] using hinf

/-- Existential form of the `O(1/T)` squared-residual decay for Korpelevich's method:
for every `T > 0`, there exists `k < T` with
`‖x_k - y_k‖^2 ≤ ‖x₀ - x*‖^2 / ((1 - γ^2 L^2) * T)`. -/
theorem korpelevich_exists_residual_sq_le {C : Set H} (hne : C.Nonempty) (hcomp : IsComplete C)
    (hconv : Convex ℝ C) {F : H → H} {γ L : ℝ} (hγ : 0 < γ) (hL : 0 ≤ L) (hstep : γ * L < 1)
    (hmono : GameTheory.IsMonotoneOperatorOn C F)
    (hlip : ∀ u ∈ C, ∀ v ∈ C, ‖F u - F v‖ ≤ L * ‖u - v‖)
    {x₀ : H} (hx₀ : x₀ ∈ C) {xStar : H} (hsol : IsStampacchiaSol C F xStar)
    {T : ℕ} (hT : 0 < T) :
    ∃ k < T,
      ‖korpelevichSeq C hne hcomp hconv F γ x₀ k -
          korpelevichMidSeq C hne hcomp hconv F γ x₀ k‖ ^ 2 ≤
        ‖x₀ - xStar‖ ^ 2 / ((1 - γ ^ 2 * L ^ 2) * (T : ℝ)) := by
  have hneT : (Finset.range T).Nonempty := Finset.nonempty_range_iff.mpr hT.ne'
  obtain ⟨k, hk, heq⟩ := Finset.exists_mem_eq_inf' hneT
    (fun k ↦ ‖korpelevichSeq C hne hcomp hconv F γ x₀ k -
      korpelevichMidSeq C hne hcomp hconv F γ x₀ k‖ ^ 2)
  refine ⟨k, Finset.mem_range.mp hk, ?_⟩
  rw [← heq]
  exact korpelevich_min_residual_sq_le hne hcomp hconv hγ hL hstep hmono hlip hx₀ hsol hT

/-- Asymptotic vanishing of the Korpelevich projection residual `x_k - y_k → 0`. -/
theorem korpelevich_tendsto_residual_zero {C : Set H} (hne : C.Nonempty) (hcomp : IsComplete C)
    (hconv : Convex ℝ C) {F : H → H} {γ L : ℝ} (hγ : 0 < γ) (hL : 0 ≤ L) (hstep : γ * L < 1)
    (hmono : GameTheory.IsMonotoneOperatorOn C F)
    (hlip : ∀ u ∈ C, ∀ v ∈ C, ‖F u - F v‖ ≤ L * ‖u - v‖)
    {x₀ : H} (hx₀ : x₀ ∈ C) (hex : ∃ xStar, IsStampacchiaSol C F xStar) :
    Tendsto (fun k ↦ korpelevichSeq C hne hcomp hconv F γ x₀ k -
      korpelevichMidSeq C hne hcomp hconv F γ x₀ k) atTop (𝓝 0) := by
  have h := _root_.Optimization.tendsto_extragradientMidSeq_sub_zero hne hcomp hconv hγ hL hstep
    hmono hlip hx₀ (by simpa only [isStampacchiaSol_iff_isVariationalInequalitySol] using hex)
  simpa only [korpelevichSeq_def, korpelevichMidSeq_def, neg_sub, neg_zero] using h.neg

/-- **Finite-dimensional strong/norm convergence of Korpelevich's extragradient method**:
both `x_k` and `y_k` converge in norm to a Stampacchia solution `xInf ∈ SOL_S(C, F)`. -/
theorem korpelevich_exists_tendsto_finiteDim [FiniteDimensional ℝ H]
    {C : Set H} (hne : C.Nonempty) (hcl : IsClosed C) (hconv : Convex ℝ C)
    {F : H → H} {γ L : ℝ} (hγ : 0 < γ) (hL : 0 ≤ L) (hstep : γ * L < 1)
    (hmono : GameTheory.IsMonotoneOperatorOn C F)
    (hlip : ∀ u ∈ C, ∀ v ∈ C, ‖F u - F v‖ ≤ L * ‖u - v‖)
    {x₀ : H} (hx₀ : x₀ ∈ C) (hex : ∃ xStar, IsStampacchiaSol C F xStar) :
    ∃ xInf, IsStampacchiaSol C F xInf ∧
      Tendsto (korpelevichSeq C hne hcl.isComplete hconv F γ x₀) atTop (𝓝 xInf) ∧
      Tendsto (korpelevichMidSeq C hne hcl.isComplete hconv F γ x₀) atTop (𝓝 xInf) := by
  simpa only [korpelevichSeq_def, korpelevichMidSeq_def,
    isStampacchiaSol_iff_isVariationalInequalitySol] using
    _root_.Optimization.exists_tendsto_extragradientSeq hne hcl hconv hγ hL hstep hmono hlip hx₀
      (by simpa only [isStampacchiaSol_iff_isVariationalInequalitySol] using hex)

/-- **Exact `D^2 / (2 γ T)` ergodic restricted Minty-gap rate for Korpelevich's method**:
for a monotone `L`-Lipschitz operator `F` on `C`, `0 < γ`, `γ * L ≤ 1`, `x₀ ∈ C`, and any
nonempty bounded test set `B ⊆ C` with `∀ y ∈ B, ‖x₀ - y‖ ≤ D` (`0 ≤ D`), the restricted
Auslender dual gap at the ergodic average `x̄_T` satisfies
`dualGapFun B F x̄_T ≤ D^2 / (2 * γ * T)`. -/
theorem korpelevich_ergodic_dualGap_invT {C : Set H} (hne : C.Nonempty) (hcomp : IsComplete C)
    (hconv : Convex ℝ C) {F : H → H} {γ L : ℝ} (hγ : 0 < γ) (hL : 0 ≤ L) (hstep : γ * L ≤ 1)
    (hmono : GameTheory.IsMonotoneOperatorOn C F)
    (hlip : ∀ u ∈ C, ∀ v ∈ C, ‖F u - F v‖ ≤ L * ‖u - v‖)
    {x₀ : H} (hx₀ : x₀ ∈ C) {B : Set H} (hBne : B.Nonempty) (hBC : B ⊆ C)
    {D : ℝ} (hD : 0 ≤ D) (hBdiam : ∀ y ∈ B, ‖x₀ - y‖ ≤ D) {T : ℕ} (hT : 0 < T) :
    dualGapFun B F (korpelevichErgodicAvg C hne hcomp hconv F γ x₀ T) ≤
      D ^ 2 / (2 * γ * (T : ℝ)) := by
  rw [korpelevichErgodicAvg_def]
  exact ergodic_dualGap_invT_of_monotone hT hγ hBne hBC hD hmono
    (korpelevichMidSeq_mem C hne hcomp hconv F γ x₀) hBdiam fun y hyC ↦
    _root_.Optimization.ergodic_vi_extragradient_le hne hcomp hconv hγ hL hstep hlip hx₀ hyC T

/-- **Geometric linear convergence of Korpelevich's extragradient method under strong
monotonicity**:
for a `μ`-strongly monotone (`μ > 0`), `L`-Lipschitz operator `F` on `C` with `0 < γ`, `γ * L < 1`,
`x₀ ∈ C`, and Stampacchia solution `xStar`, setting
`q = (2 * γ * μ * (1 - γ^2 * L^2)) / (2 * γ * μ + (1 - γ^2 * L^2))`, we have `0 < q < 1` and
`‖x_k - x*‖^2 ≤ (1 - q)^k * ‖x₀ - x*‖^2` for all `k : ℕ`. -/
theorem korpelevich_linear_rate_stronglyMonotone {C : Set H} (hne : C.Nonempty)
    (hcomp : IsComplete C) (hconv : Convex ℝ C) {F : H → H} {γ μ L : ℝ}
    (hγ : 0 < γ) (hμ : 0 < μ) (hL : 0 ≤ L) (hstep : γ * L < 1)
    (hstrong : GameTheory.IsStronglyMonotoneOperatorOn C μ F)
    (hlip : ∀ u ∈ C, ∀ v ∈ C, ‖F u - F v‖ ≤ L * ‖u - v‖)
    {x₀ : H} (hx₀ : x₀ ∈ C) {xStar : H} (hsol : IsStampacchiaSol C F xStar) :
    let q : ℝ := (2 * γ * μ * (1 - γ ^ 2 * L ^ 2)) / (2 * γ * μ + (1 - γ ^ 2 * L ^ 2))
    (0 < q ∧ q < 1) ∧
      ∀ k : ℕ, ‖korpelevichSeq C hne hcomp hconv F γ x₀ k - xStar‖ ^ 2 ≤
        (1 - q) ^ k * ‖x₀ - xStar‖ ^ 2 := by
  intro q
  -- Step 1: Verify `0 < q < 1` from `a = 2 * γ * μ > 0` and `b = 1 - γ^2 * L^2 ∈ (0, 1]`.
  set a : ℝ := 2 * γ * μ
  set b : ℝ := 1 - γ ^ 2 * L ^ 2
  have ha : 0 < a := by positivity
  have hb : 0 < b := one_sub_mul_sq_pos hγ hL hstep
  have hb_le : b ≤ 1 := by nlinarith [sq_nonneg γ, sq_nonneg L]
  have hab : 0 < a + b := add_pos ha hb
  have hq_pos : 0 < q := div_pos (mul_pos ha hb) hab
  have hq_lt_one : q < 1 := by
    have hlt : q < b := by
      rw [show q = (a * b) / (a + b) from rfl, div_lt_iff₀ hab]
      nlinarith
    exact hlt.trans_le hb_le
  refine ⟨⟨hq_pos, hq_lt_one⟩, fun k ↦ ?_⟩
  -- Step 2: Establish the one-step geometric contraction by induction on `k`.
  induction k with
  | zero => simp
  | succ m ih =>
      set x := korpelevichSeq C hne hcomp hconv F γ x₀ m
      set y := korpelevichMidSeq C hne hcomp hconv F γ x₀ m
      set x' := korpelevichSeq C hne hcomp hconv F γ x₀ (m + 1)
      have hx : x ∈ C := korpelevichSeq_mem C hne hcomp hconv F γ hx₀ m
      have hy : y ∈ C := korpelevichMidSeq_mem C hne hcomp hconv F γ x₀ m
      have hmid := _root_.Optimization.inner_extragradientMid_sub_le_mid hne hcomp hconv hγ x
        (hlip x hx y hy) hsol.mem
      have hsm : μ * ‖y - xStar‖ ^ 2 ≤ ⟪y - xStar, F y⟫_ℝ := by
        have h1 := hstrong y hy xStar hsol.mem
        rw [inner_sub_left] at h1
        rw [real_inner_comm]
        linarith [hsol.inner_nonneg hy]
      have h2γ : 0 < 2 * γ := by positivity
      have hmul := mul_le_mul_of_nonneg_left (hsm.trans hmid) h2γ.le
      change 2 * γ * (μ * ‖y - xStar‖ ^ 2) ≤ 2 * γ *
          ((2 * γ)⁻¹ * ‖x - xStar‖ ^ 2 - (2 * γ)⁻¹ * ‖x' - xStar‖ ^ 2 -
            (b / (2 * γ)) * ‖y - x‖ ^ 2) at hmul
      field_simp at hmul
      have hstep_ineq : ‖x' - xStar‖ ^ 2 ≤
          ‖x - xStar‖ ^ 2 - a * ‖y - xStar‖ ^ 2 - b * ‖y - x‖ ^ 2 := by
        linarith
      -- Step 3: Combine the triangle inequality with `ab (u + v)^2 ≤ (a + b)(a u^2 + b v^2)`.
      have htri : ‖x - xStar‖ ≤ ‖y - xStar‖ + ‖y - x‖ := by
        have heq : x - xStar = (y - xStar) - (y - x) := by abel
        rw [heq]
        exact norm_sub_le _ _
      have htri_sq : ‖x - xStar‖ ^ 2 ≤ (‖y - xStar‖ + ‖y - x‖) ^ 2 := by
        nlinarith [norm_nonneg (x - xStar), norm_nonneg (y - xStar), norm_nonneg (y - x)]
      have hquad : a * b * (‖y - xStar‖ + ‖y - x‖) ^ 2 ≤
          (a + b) * (a * ‖y - xStar‖ ^ 2 + b * ‖y - x‖ ^ 2) := by
        nlinarith [sq_nonneg (a * ‖y - xStar‖ - b * ‖y - x‖)]
      have hq_lower : q * ‖x - xStar‖ ^ 2 ≤ a * ‖y - xStar‖ ^ 2 + b * ‖y - x‖ ^ 2 := by
        rw [show q = (a * b) / (a + b) from rfl, div_mul_eq_mul_div, div_le_iff₀ hab]
        have h1 : a * b * ‖x - xStar‖ ^ 2 ≤ a * b * (‖y - xStar‖ + ‖y - x‖) ^ 2 :=
          mul_le_mul_of_nonneg_left htri_sq (mul_nonneg ha.le hb.le)
        linarith
      have hcontract : ‖x' - xStar‖ ^ 2 ≤ (1 - q) * ‖x - xStar‖ ^ 2 := by linarith
      calc ‖x' - xStar‖ ^ 2
          ≤ (1 - q) * ‖x - xStar‖ ^ 2 := hcontract
        _ ≤ (1 - q) * ((1 - q) ^ m * ‖x₀ - xStar‖ ^ 2) :=
            mul_le_mul_of_nonneg_left ih (sub_nonneg.mpr hq_lt_one.le)
        _ = (1 - q) ^ (m + 1) * ‖x₀ - xStar‖ ^ 2 := by rw [pow_succ']; ring

/-- Norm convergence `korpelevichSeq → xStar` in arbitrary (possibly infinite-dimensional) real
inner product spaces under strong monotonicity and Lipschitz continuity. -/
theorem korpelevich_tendsto_of_stronglyMonotone {C : Set H} (hne : C.Nonempty)
    (hcomp : IsComplete C) (hconv : Convex ℝ C) {F : H → H} {γ μ L : ℝ}
    (hγ : 0 < γ) (hμ : 0 < μ) (hL : 0 ≤ L) (hstep : γ * L < 1)
    (hstrong : GameTheory.IsStronglyMonotoneOperatorOn C μ F)
    (hlip : ∀ u ∈ C, ∀ v ∈ C, ‖F u - F v‖ ≤ L * ‖u - v‖)
    {x₀ : H} (hx₀ : x₀ ∈ C) {xStar : H} (hsol : IsStampacchiaSol C F xStar) :
    Tendsto (korpelevichSeq C hne hcomp hconv F γ x₀) atTop (𝓝 xStar) := by
  obtain ⟨⟨hq_pos, hq_lt⟩, hrate⟩ :=
    korpelevich_linear_rate_stronglyMonotone hne hcomp hconv hγ hμ hL hstep hstrong hlip hx₀ hsol
  set q : ℝ := (2 * γ * μ * (1 - γ ^ 2 * L ^ 2)) / (2 * γ * μ + (1 - γ ^ 2 * L ^ 2))
  have hsq_tend : Tendsto (fun k : ℕ ↦ (1 - q) ^ k * ‖x₀ - xStar‖ ^ 2) atTop (𝓝 0) := by
    simpa only [zero_mul] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (sub_nonneg.mpr hq_lt.le) (by linarith)).mul_const
        (‖x₀ - xStar‖ ^ 2)
  have hnorm_sq : Tendsto (fun k : ℕ ↦ ‖korpelevichSeq C hne hcomp hconv F γ x₀ k - xStar‖ ^ 2)
      atTop (𝓝 0) :=
    squeeze_zero (fun _ ↦ sq_nonneg _) hrate hsq_tend
  have hnorm : Tendsto (fun k : ℕ ↦ ‖korpelevichSeq C hne hcomp hconv F γ x₀ k - xStar‖)
      atTop (𝓝 0) := by
    have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hnorm_sq
    simpa only [Function.comp_def, Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using hsqrt
  exact tendsto_iff_norm_sub_tendsto_zero.mpr hnorm

end KorpelevichTheory

section PopovDefs

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Single-call optimistic (Popov past-extragradient) projection step:
`popovStep C hne hcomp hconv F γ xCurr xPrev = P_C(xCurr - 2 γ F xCurr + γ F xPrev)`. -/
noncomputable def popovStep (C : Set H) (hne : C.Nonempty) (hcomp : IsComplete C)
    (hconv : Convex ℝ C) (F : H → H) (γ : ℝ) (xCurr xPrev : H) : H :=
  _root_.Optimization.optimisticGradStep C hne hcomp hconv F γ xCurr xPrev

/-- Definitional unfolding of `popovStep`. -/
lemma popovStep_def (C : Set H) (hne : C.Nonempty) (hcomp : IsComplete C)
    (hconv : Convex ℝ C) (F : H → H) (γ : ℝ) :
    popovStep C hne hcomp hconv F γ =
      fun xCurr xPrev ↦ GameTheory.hilbertProjection C hne hcomp hconv
        (xCurr - γ • F xCurr - γ • (F xCurr - F xPrev)) := by
  funext xCurr xPrev
  exact _root_.Optimization.optimisticGradStep_apply C hne hcomp hconv F γ xCurr xPrev

/-- Pointwise evaluation of `popovStep`. -/
@[grind =]
lemma popovStep_apply (C : Set H) (hne : C.Nonempty) (hcomp : IsComplete C)
    (hconv : Convex ℝ C) (F : H → H) (γ : ℝ) (xCurr xPrev : H) :
    popovStep C hne hcomp hconv F γ xCurr xPrev =
      GameTheory.hilbertProjection C hne hcomp hconv
        (xCurr - γ • F xCurr - γ • (F xCurr - F xPrev)) := by
  exact _root_.Optimization.optimisticGradStep_apply C hne hcomp hconv F γ xCurr xPrev

/-- Bridge between `popovStep` and `Optimization.optimisticGradStep`. -/
lemma popovStep_eq_optimisticGradStep (C : Set H) (hne : C.Nonempty) (hcomp : IsComplete C)
    (hconv : Convex ℝ C) (F : H → H) (γ : ℝ) (xCurr xPrev : H) :
    popovStep C hne hcomp hconv F γ xCurr xPrev =
      _root_.Optimization.optimisticGradStep C hne hcomp hconv F γ xCurr xPrev := by
  rfl

/-- The Popov step always lies in the constraint set `C`. -/
lemma popovStep_mem (C : Set H) (hne : C.Nonempty) (hcomp : IsComplete C)
    (hconv : Convex ℝ C) (F : H → H) (γ : ℝ) (xCurr xPrev : H) :
    popovStep C hne hcomp hconv F γ xCurr xPrev ∈ C :=
  _root_.Optimization.optimisticGradStep_mem C hne hcomp hconv F γ xCurr xPrev

/-- Iterate sequence `x_k` of Popov's single-call optimistic method starting from `x_{-1} = x₀`. -/
noncomputable def popovSeq (C : Set H) (hne : C.Nonempty) (hcomp : IsComplete C)
    (hconv : Convex ℝ C) (F : H → H) (γ : ℝ) (x₀ : H) (k : ℕ) : H :=
  _root_.Optimization.optimisticGradSeq C hne hcomp hconv F γ x₀ k

/-- Definitional unfolding of `popovSeq`. -/
lemma popovSeq_def (C : Set H) (hne : C.Nonempty) (hcomp : IsComplete C)
    (hconv : Convex ℝ C) (F : H → H) (γ : ℝ) (x₀ : H) :
    popovSeq C hne hcomp hconv F γ x₀ =
      _root_.Optimization.optimisticGradSeq C hne hcomp hconv F γ x₀ := by
  rfl

/-- Delayed iterate `x_{k-1}` (`x_{-1} = x₀`) associated with `popovSeq`. -/
noncomputable def popovPrev (C : Set H) (hne : C.Nonempty) (hcomp : IsComplete C)
    (hconv : Convex ℝ C) (F : H → H) (γ : ℝ) (x₀ : H) (k : ℕ) : H :=
  _root_.Optimization.optimisticGradPrev C hne hcomp hconv F γ x₀ k

/-- Definitional unfolding of `popovPrev`. -/
lemma popovPrev_def (C : Set H) (hne : C.Nonempty) (hcomp : IsComplete C)
    (hconv : Convex ℝ C) (F : H → H) (γ : ℝ) (x₀ : H) :
    popovPrev C hne hcomp hconv F γ x₀ =
      _root_.Optimization.optimisticGradPrev C hne hcomp hconv F γ x₀ := by
  rfl

/-- Initial value of `popovSeq`. -/
@[simp, grind =]
lemma popovSeq_zero (C : Set H) (hne : C.Nonempty) (hcomp : IsComplete C)
    (hconv : Convex ℝ C) (F : H → H) (γ : ℝ) (x₀ : H) :
    popovSeq C hne hcomp hconv F γ x₀ 0 = x₀ := by
  exact _root_.Optimization.optimisticGradSeq_zero C hne hcomp hconv F γ x₀

/-- Initial value of `popovPrev`. -/
@[simp, grind =]
lemma popovPrev_zero (C : Set H) (hne : C.Nonempty) (hcomp : IsComplete C)
    (hconv : Convex ℝ C) (F : H → H) (γ : ℝ) (x₀ : H) :
    popovPrev C hne hcomp hconv F γ x₀ 0 = x₀ := by
  exact _root_.Optimization.optimisticGradPrev_zero C hne hcomp hconv F γ x₀

/-- Recursive step of `popovPrev`. -/
@[simp, grind =]
lemma popovPrev_succ (C : Set H) (hne : C.Nonempty) (hcomp : IsComplete C)
    (hconv : Convex ℝ C) (F : H → H) (γ : ℝ) (x₀ : H) (k : ℕ) :
    popovPrev C hne hcomp hconv F γ x₀ (k + 1) =
      popovSeq C hne hcomp hconv F γ x₀ k := by
  exact _root_.Optimization.optimisticGradPrev_succ C hne hcomp hconv F γ x₀ k

/-- Recursive step of `popovSeq`. -/
@[simp, grind =]
lemma popovSeq_succ (C : Set H) (hne : C.Nonempty) (hcomp : IsComplete C)
    (hconv : Convex ℝ C) (F : H → H) (γ : ℝ) (x₀ : H) (k : ℕ) :
    popovSeq C hne hcomp hconv F γ x₀ (k + 1) =
      popovStep C hne hcomp hconv F γ
        (popovSeq C hne hcomp hconv F γ x₀ k)
        (popovPrev C hne hcomp hconv F γ x₀ k) := by
  exact _root_.Optimization.optimisticGradSeq_succ C hne hcomp hconv F γ x₀ k

/-- All Popov iterates lie in `C` when `x₀ ∈ C`. -/
lemma popovSeq_mem (C : Set H) (hne : C.Nonempty) (hcomp : IsComplete C)
    (hconv : Convex ℝ C) (F : H → H) (γ : ℝ) {x₀ : H} (hx₀ : x₀ ∈ C) (k : ℕ) :
    popovSeq C hne hcomp hconv F γ x₀ k ∈ C :=
  _root_.Optimization.optimisticGradSeq_mem C hne hcomp hconv F γ hx₀ k

/-- All delayed Popov iterates lie in `C` when `x₀ ∈ C`. -/
lemma popovPrev_mem (C : Set H) (hne : C.Nonempty) (hcomp : IsComplete C)
    (hconv : Convex ℝ C) (F : H → H) (γ : ℝ) {x₀ : H} (hx₀ : x₀ ∈ C) (k : ℕ) :
    popovPrev C hne hcomp hconv F γ x₀ k ∈ C :=
  _root_.Optimization.optimisticGradPrev_mem C hne hcomp hconv F γ hx₀ k

/-- Popov Lyapunov-Fejér energy functional:
`(2 * γ)⁻¹ * ‖xCurr - xStar‖^2 + (L / 2) * ‖xCurr - xPrev‖^2
- ⟪xCurr - xStar, F xCurr - F xPrev⟫`. -/
noncomputable def popovLyapunov (F : H → H) (γ L : ℝ) (xStar xCurr xPrev : H) : ℝ :=
  _root_.Optimization.optimisticLyapunov F γ L xStar xCurr xPrev

/-- Definitional unfolding of `popovLyapunov`. -/
lemma popovLyapunov_def (F : H → H) (γ L : ℝ) (xStar xCurr xPrev : H) :
    popovLyapunov F γ L xStar xCurr xPrev =
      (2 * γ)⁻¹ * ‖xCurr - xStar‖ ^ 2 + (L / 2) * ‖xCurr - xPrev‖ ^ 2 -
        ⟪xCurr - xStar, F xCurr - F xPrev⟫_ℝ := by
  exact _root_.Optimization.optimisticLyapunov_def F γ L xStar xCurr xPrev

/-- Bridge between `popovLyapunov` and `Optimization.optimisticLyapunov`. -/
lemma popovLyapunov_eq_optimisticLyapunov (F : H → H) (γ L : ℝ) (xStar xCurr xPrev : H) :
    popovLyapunov F γ L xStar xCurr xPrev =
      _root_.Optimization.optimisticLyapunov F γ L xStar xCurr xPrev := by
  rfl

/-- Initial value of `popovLyapunov` at `(x₀, x₀)`. -/
@[simp, grind =]
lemma popovLyapunov_zero (F : H → H) (γ L : ℝ) (xStar x₀ : H) :
    popovLyapunov F γ L xStar x₀ x₀ = (2 * γ)⁻¹ * ‖x₀ - xStar‖ ^ 2 :=
  _root_.Optimization.optimisticLyapunov_zero F γ L xStar x₀

/-- Ergodic (Cesàro) average `(1 / T) ∑_{k=0}^{T-1} x_{k+1}` of Popov iterates. -/
noncomputable def popovErgodicAvg (C : Set H) (hne : C.Nonempty) (hcomp : IsComplete C)
    (hconv : Convex ℝ C) (F : H → H) (γ : ℝ) (x₀ : H) (T : ℕ) : H :=
  (T : ℝ)⁻¹ • ∑ k ∈ Finset.range T, popovSeq C hne hcomp hconv F γ x₀ (k + 1)

/-- Definitional unfolding of `popovErgodicAvg`. -/
lemma popovErgodicAvg_def (C : Set H) (hne : C.Nonempty) (hcomp : IsComplete C)
    (hconv : Convex ℝ C) (F : H → H) (γ : ℝ) (x₀ : H) (T : ℕ) :
    popovErgodicAvg C hne hcomp hconv F γ x₀ T =
      (T : ℝ)⁻¹ • ∑ k ∈ Finset.range T, popovSeq C hne hcomp hconv F γ x₀ (k + 1) := by
  rfl

/-- The ergodic average of Popov iterates lies in the convex set `C` for every `T > 0`. -/
lemma popovErgodicAvg_mem (C : Set H) (hne : C.Nonempty) (hcomp : IsComplete C)
    (hconv : Convex ℝ C) (F : H → H) (γ : ℝ) (x₀ : H) {T : ℕ} (hT : 0 < T) :
    popovErgodicAvg C hne hcomp hconv F γ x₀ T ∈ C :=
  _root_.Optimization.ergodicAvg_mem_convex hconv (Nat.succ_le_of_lt hT) fun k _ ↦
    _root_.Optimization.optimisticGradSeq_mem_of_pos C hne hcomp hconv F γ x₀ (Nat.succ_pos k)

end PopovDefs

section PopovTheory

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- **Exact `D^2 / (2 γ T)` ergodic restricted Minty-gap rate for Popov's optimistic method**:
for a monotone `L`-Lipschitz operator `F` on `C`, `0 < γ`, `2 * γ * L ≤ 1`, `x₀ ∈ C`, and any
nonempty bounded test set `B ⊆ C` with `∀ y ∈ B, ‖x₀ - y‖ ≤ D` (`0 ≤ D`), the restricted
Auslender dual gap at the ergodic average `x̄_T` satisfies
`dualGapFun B F x̄_T ≤ D^2 / (2 * γ * T)`. -/
theorem popov_ergodic_dualGap_invT {C : Set H} (hne : C.Nonempty) (hcomp : IsComplete C)
    (hconv : Convex ℝ C) {F : H → H} {γ L : ℝ} (hγ : 0 < γ) (hL : 0 ≤ L) (hstep : 2 * γ * L ≤ 1)
    (hmono : GameTheory.IsMonotoneOperatorOn C F)
    (hlip : ∀ u ∈ C, ∀ v ∈ C, ‖F u - F v‖ ≤ L * ‖u - v‖)
    {x₀ : H} (hx₀ : x₀ ∈ C) {B : Set H} (hBne : B.Nonempty) (hBC : B ⊆ C)
    {D : ℝ} (hD : 0 ≤ D) (hBdiam : ∀ y ∈ B, ‖x₀ - y‖ ≤ D) {T : ℕ} (hT : 0 < T) :
    dualGapFun B F (popovErgodicAvg C hne hcomp hconv F γ x₀ T) ≤
      D ^ 2 / (2 * γ * (T : ℝ)) := by
  rw [popovErgodicAvg_def]
  exact ergodic_dualGap_invT_of_monotone hT hγ hBne hBC hD hmono
    (fun k ↦ popovSeq_mem C hne hcomp hconv F γ hx₀ (k + 1)) hBdiam fun y hyC ↦
    _root_.Optimization.ergodic_vi_optimisticGrad_le hne hcomp hconv hγ hL hstep hlip hx₀ hyC T

/-- **Popov Lyapunov-Fejér monotonicity, `O(1/T)` residual decay, and `D^2 / (2 γ T)` ergodic
Minty-gap rate**: for a monotone `L`-Lipschitz operator `F` on `C` with `0 < γ` and `2 * γ * L < 1`,
`x₀ ∈ C`, Stampacchia solution `xStar`, and nonempty bounded test set `B ⊆ C` with
`∀ y ∈ B, ‖x₀ - y‖ ≤ D` (`0 ≤ D`), the Lyapunov energy
`V k = popovLyapunov F γ L xStar (x_k) (x_{k-1})` satisfies:
1. Nonnegativity `0 ≤ V k` and strict Lyapunov-Fejér descent
   `V (k + 1) + ((2 * γ)⁻¹ - L) * ‖x_{k+1} - x_k‖^2 ≤ V k` (hence `Antitone V`).
2. `O(1/T)` best-iterate squared step-residual decay: for every `T > 0`, there exists `k < T` with
   `‖x_{k+1} - x_k‖^2 ≤ ‖x₀ - x*‖^2 / ((1 - 2 * γ * L) * T)`.
3. Exact `D^2 / (2 * γ * T)` ergodic restricted Auslender dual-gap bound for every `T > 0`. -/
theorem popovStep_fejer_and_ergodic_rate {C : Set H} (hne : C.Nonempty) (hcomp : IsComplete C)
    (hconv : Convex ℝ C) {F : H → H} {γ L : ℝ} (hγ : 0 < γ) (hL : 0 ≤ L) (hstep : 2 * γ * L < 1)
    (hmono : GameTheory.IsMonotoneOperatorOn C F)
    (hlip : ∀ u ∈ C, ∀ v ∈ C, ‖F u - F v‖ ≤ L * ‖u - v‖)
    {x₀ : H} (hx₀ : x₀ ∈ C) {xStar : H} (hsol : IsStampacchiaSol C F xStar)
    {B : Set H} (hBne : B.Nonempty) (hBC : B ⊆ C)
    {D : ℝ} (hD : 0 ≤ D) (hBdiam : ∀ y ∈ B, ‖x₀ - y‖ ≤ D) :
    let V : ℕ → ℝ := fun k ↦ popovLyapunov F γ L xStar
      (popovSeq C hne hcomp hconv F γ x₀ k) (popovPrev C hne hcomp hconv F γ x₀ k)
    (∀ k, 0 ≤ V k) ∧
      (∀ k, V (k + 1) + ((2 * γ)⁻¹ - L) *
          ‖popovSeq C hne hcomp hconv F γ x₀ (k + 1) -
            popovSeq C hne hcomp hconv F γ x₀ k‖ ^ 2 ≤ V k) ∧
      Antitone V ∧
      (∀ T : ℕ, 0 < T →
        ∃ k < T, ‖popovSeq C hne hcomp hconv F γ x₀ (k + 1) -
            popovSeq C hne hcomp hconv F γ x₀ k‖ ^ 2 ≤
          ‖x₀ - xStar‖ ^ 2 / ((1 - 2 * γ * L) * (T : ℝ))) ∧
      (∀ T : ℕ, 0 < T →
        dualGapFun B F (popovErgodicAvg C hne hcomp hconv F γ x₀ T) ≤
          D ^ 2 / (2 * γ * (T : ℝ))) := by
  intro V
  -- Step 1: Verify nonnegativity, one-step Lyapunov-Fejér descent, and antitonicity of `V`.
  have h2γ : 0 < 2 * γ := by positivity
  have hcoef_pos : 0 < (2 * γ)⁻¹ - L := by
    have hdiv : L < (2 * γ)⁻¹ := by
      simpa only [one_div] using (lt_div_iff₀ h2γ).mpr (by linarith : L * (2 * γ) < 1)
    linarith
  have hV_nn : ∀ k, 0 ≤ V k := fun k ↦
    _root_.Optimization.optimisticLyapunov_nonneg hγ hL (by nlinarith)
      (hlip _ (popovSeq_mem C hne hcomp hconv F γ hx₀ k) _
        (popovPrev_mem C hne hcomp hconv F γ hx₀ k))
  have hdesc : ∀ k, V (k + 1) + ((2 * γ)⁻¹ - L) *
      ‖popovSeq C hne hcomp hconv F γ x₀ (k + 1) -
        popovSeq C hne hcomp hconv F γ x₀ k‖ ^ 2 ≤ V k := fun k ↦ by
    have hcore := _root_.Optimization.inner_optimisticGradSeq_succ_sub_le hne hcomp hconv hγ hL hlip
      hx₀ hsol.mem k
    have hminty : 0 ≤ ⟪popovSeq C hne hcomp hconv F γ x₀ (k + 1) - xStar,
        F (popovSeq C hne hcomp hconv F γ x₀ (k + 1))⟫_ℝ := by
      rw [real_inner_comm]
      exact (hsol.isMintySol_of_monotone hmono).inner_nonneg
        (popovSeq_mem C hne hcomp hconv F γ hx₀ (k + 1))
    change ⟪popovSeq C hne hcomp hconv F γ x₀ (k + 1) - xStar,
        F (popovSeq C hne hcomp hconv F γ x₀ (k + 1))⟫_ℝ ≤
      V k - V (k + 1) - ((2 * γ)⁻¹ - L) *
        ‖popovSeq C hne hcomp hconv F γ x₀ (k + 1) -
          popovSeq C hne hcomp hconv F γ x₀ k‖ ^ 2 at hcore
    linarith
  have hanti : Antitone V :=
    _root_.Optimization.optimisticLyapunov_antitone hne hcomp hconv hγ hL hstep hmono hlip hx₀
      (isStampacchiaSol_iff_isVariationalInequalitySol.mp hsol)
  -- Step 2: Combine with the ergodic dual-gap rate and deduce the `O(1/T)` best-step bound.
  refine ⟨hV_nn, hdesc, hanti, fun T hT ↦ ?_, fun T hT ↦
    popov_ergodic_dualGap_invT hne hcomp hconv hγ hL hstep.le hmono hlip hx₀ hBne hBC hD hBdiam hT⟩
  have hinf := descent_inf_le (u := V)
    (d := fun k ↦ ‖popovSeq C hne hcomp hconv F γ x₀ (k + 1) -
      popovSeq C hne hcomp hconv F γ x₀ k‖ ^ 2)
    hcoef_pos hV_nn hdesc hT
  have hneT : (Finset.range T).Nonempty := Finset.nonempty_range_iff.mpr hT.ne'
  obtain ⟨k, hk, heq⟩ := Finset.exists_mem_eq_inf' hneT
    (fun k ↦ ‖popovSeq C hne hcomp hconv F γ x₀ (k + 1) -
      popovSeq C hne hcomp hconv F γ x₀ k‖ ^ 2)
  refine ⟨k, Finset.mem_range.mp hk, ?_⟩
  rw [← heq]
  have hV0 : V 0 = (2 * γ)⁻¹ * ‖x₀ - xStar‖ ^ 2 := popovLyapunov_zero F γ L xStar x₀
  have hfrac : V 0 / (((2 * γ)⁻¹ - L) * (T : ℝ)) =
      ‖x₀ - xStar‖ ^ 2 / ((1 - 2 * γ * L) * (T : ℝ)) := by
    rw [hV0]
    have h12 : 1 - 2 * γ * L ≠ 0 := by linarith
    have hTne : (T : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hT.ne'
    have h2γ_ne : (2 * γ) ≠ 0 := h2γ.ne'
    have hcoef_ne : (2 * γ)⁻¹ - L ≠ 0 := hcoef_pos.ne'
    field_simp
  rwa [hfrac] at hinf

/-- **Finite-dimensional strong/norm convergence of Popov's optimistic method**:
`popovSeq` converges in norm to a Stampacchia solution `xInf ∈ SOL_S(C, F)`. -/
theorem popov_exists_tendsto_finiteDim [FiniteDimensional ℝ H]
    {C : Set H} (hne : C.Nonempty) (hcl : IsClosed C) (hconv : Convex ℝ C)
    {F : H → H} {γ L : ℝ} (hγ : 0 < γ) (hL : 0 ≤ L) (hstep : 2 * γ * L < 1)
    (hmono : GameTheory.IsMonotoneOperatorOn C F)
    (hlip : ∀ u ∈ C, ∀ v ∈ C, ‖F u - F v‖ ≤ L * ‖u - v‖)
    {x₀ : H} (hx₀ : x₀ ∈ C) (hex : ∃ xStar, IsStampacchiaSol C F xStar) :
    ∃ xInf, IsStampacchiaSol C F xInf ∧
      Tendsto (popovSeq C hne hcl.isComplete hconv F γ x₀) atTop (𝓝 xInf) := by
  simpa only [popovSeq_def, isStampacchiaSol_iff_isVariationalInequalitySol] using
    _root_.Optimization.exists_tendsto_optimisticGradSeq hne hcl hconv hγ hL hstep hmono hlip hx₀
      (by simpa only [isStampacchiaSol_iff_isVariationalInequalitySol] using hex)

end PopovTheory

section BilinearSaddleExamples

/-- Planar bilinear saddle-point operator `F(u, v) = (v, -u)` on `EuclideanSpace ℝ (Fin 2)`
(the saddle gradient of `L(u, v) = u * v`, equal to `-GameTheory.planarSkew`). -/
def bilinearSaddleOp (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  -GameTheory.planarSkew x

/-- Definitional unfolding of `bilinearSaddleOp`. -/
lemma bilinearSaddleOp_def (x : EuclideanSpace ℝ (Fin 2)) :
    bilinearSaddleOp x = -GameTheory.planarSkew x := by
  rfl

/-- First coordinate of `bilinearSaddleOp`: `(F(u, v))_0 = v`. -/
@[simp, grind =]
lemma bilinearSaddleOp_apply_zero (x : EuclideanSpace ℝ (Fin 2)) :
    bilinearSaddleOp x 0 = x 1 := by
  simp [bilinearSaddleOp, GameTheory.planarSkew_apply_zero]

/-- Second coordinate of `bilinearSaddleOp`: `(F(u, v))_1 = -u`. -/
@[simp, grind =]
lemma bilinearSaddleOp_apply_one (x : EuclideanSpace ℝ (Fin 2)) :
    bilinearSaddleOp x 1 = -x 0 := by
  simp [bilinearSaddleOp, GameTheory.planarSkew_apply_one]

/-- `bilinearSaddleOp` is an isometry: `‖F x‖ = ‖x‖`. -/
lemma norm_bilinearSaddleOp (x : EuclideanSpace ℝ (Fin 2)) :
    ‖bilinearSaddleOp x‖ = ‖x‖ := by
  rw [bilinearSaddleOp_def, norm_neg, GameTheory.norm_planarSkew]

/-- `bilinearSaddleOp` is orthogonal to its input: `⟪x, F x⟫_ℝ = 0`. -/
lemma inner_self_bilinearSaddleOp (x : EuclideanSpace ℝ (Fin 2)) :
    ⟪x, bilinearSaddleOp x⟫_ℝ = 0 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp [dotProduct, Fin.sum_univ_two]
  ring

/-- `bilinearSaddleOp` is additive and skew-involutive: `F (x - y) = F x - F y`. -/
lemma bilinearSaddleOp_sub (x y : EuclideanSpace ℝ (Fin 2)) :
    bilinearSaddleOp (x - y) = bilinearSaddleOp x - bilinearSaddleOp y := by
  ext i
  fin_cases i
  · simp
  · simp; ring

/-- `bilinearSaddleOp` commutes with scalar multiplication. -/
lemma bilinearSaddleOp_smul (c : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    bilinearSaddleOp (c • x) = c • bilinearSaddleOp x := by
  ext i
  fin_cases i <;> simp

/-- `bilinearSaddleOp` squares to `-id`: `F (F x) = -x`. -/
lemma bilinearSaddleOp_comp_self (x : EuclideanSpace ℝ (Fin 2)) :
    bilinearSaddleOp (bilinearSaddleOp x) = -x := by
  ext i
  fin_cases i <;> simp

/-- `bilinearSaddleOp` is `1`-Lipschitz everywhere on `ℝ^2`. -/
theorem norm_bilinearSaddleOp_sub (x y : EuclideanSpace ℝ (Fin 2)) :
    ‖bilinearSaddleOp x - bilinearSaddleOp y‖ = ‖x - y‖ := by
  rw [← bilinearSaddleOp_sub, norm_bilinearSaddleOp]

/-- `bilinearSaddleOp` is monotone on every subset `C ⊆ ℝ^2`. -/
theorem isMonotoneOperatorOn_bilinearSaddleOp (C : Set (EuclideanSpace ℝ (Fin 2))) :
    GameTheory.IsMonotoneOperatorOn C bilinearSaddleOp := by
  intro x _ y _
  rw [← bilinearSaddleOp_sub, real_inner_comm, inner_self_bilinearSaddleOp]

/-- `0` is the unique unconstrained Stampacchia solution for `bilinearSaddleOp` on `ℝ^2`. -/
theorem isStampacchiaSol_univ_bilinearSaddleOp_iff (x : EuclideanSpace ℝ (Fin 2)) :
    IsStampacchiaSol (Set.univ : Set (EuclideanSpace ℝ (Fin 2))) bilinearSaddleOp x ↔ x = 0 := by
  constructor
  · intro h
    have h0 := h.inner_nonneg (y := x - bilinearSaddleOp x) (Set.mem_univ _)
    have hdiff : x - bilinearSaddleOp x - x = -bilinearSaddleOp x := by abel
    rw [hdiff, inner_neg_right, real_inner_self_eq_norm_sq, norm_bilinearSaddleOp] at h0
    have hsq : ‖x‖ ^ 2 ≤ 0 := by linarith
    have hzero : ‖x‖ = 0 := by nlinarith [norm_nonneg x]
    exact norm_eq_zero.mp hzero
  · rintro rfl
    rw [isStampacchiaSol_iff]
    refine ⟨Set.mem_univ _, fun y _ ↦ ?_⟩
    have hF0 : bilinearSaddleOp 0 = 0 := by
      ext i
      fin_cases i <;> simp
    rw [hF0, inner_zero_left]

/-- On `ℝ^2` with `F(u, v) = (v, -u)` starting at `(1, 0)`, forward gradient satisfies
`‖x_k‖^2 = (1 + γ^2)^k` for every `γ : ℝ` and `k : ℕ`. -/
theorem forwardGrad_bilinearSaddleOp_norm_sq (γ : ℝ) (k : ℕ) :
    ‖_root_.Optimization.forwardGradSeq (Set.univ : Set (EuclideanSpace ℝ (Fin 2)))
        Set.univ_nonempty isClosed_univ.isComplete convex_univ
        bilinearSaddleOp γ (EuclideanSpace.single 0 1) k‖ ^ 2 =
      (1 + γ ^ 2) ^ k := by
  induction k with
  | zero =>
      rw [_root_.Optimization.forwardGradSeq_zero]
      simp
  | succ m hm =>
      set x := _root_.Optimization.forwardGradSeq (Set.univ : Set (EuclideanSpace ℝ (Fin 2)))
        Set.univ_nonempty isClosed_univ.isComplete convex_univ
        bilinearSaddleOp γ (EuclideanSpace.single 0 1) m
      rw [_root_.Optimization.forwardGradSeq_succ,
        GameTheory.hilbertProjection_eq_self _ _ _ (Set.mem_univ _),
        norm_sub_sq_real, real_inner_smul_right, inner_self_bilinearSaddleOp, norm_smul,
        Real.norm_eq_abs, norm_bilinearSaddleOp, mul_pow, sq_abs]
      change ‖x‖ ^ 2 - 2 * (γ * 0) + γ ^ 2 * ‖x‖ ^ 2 = (1 + γ ^ 2) ^ (m + 1)
      rw [hm, pow_succ']
      ring

/-- **Divergence of forward gradient on `F(u, v) = (v, -u)`**: starting at `(1, 0)`, for every
step size `γ > 0`, the norm of forward-gradient iterates tends to `+∞` and the iterates fail to
converge to the unique solution `0`. -/
theorem forwardGrad_bilinearSaddleOp_diverges {γ : ℝ} (hγ : 0 < γ) :
    let xSeq := _root_.Optimization.forwardGradSeq (Set.univ : Set (EuclideanSpace ℝ (Fin 2)))
      Set.univ_nonempty isClosed_univ.isComplete convex_univ
      bilinearSaddleOp γ (EuclideanSpace.single 0 1)
    Tendsto (fun k ↦ ‖xSeq k‖) atTop atTop ∧ ¬ Tendsto xSeq atTop (𝓝 0) := by
  intro xSeq
  have h1lt : 1 < 1 + γ ^ 2 := by nlinarith
  have hsq_top : Tendsto (fun k ↦ ‖xSeq k‖ ^ 2) atTop atTop := by
    have hpow := tendsto_pow_atTop_atTop_of_one_lt h1lt
    exact hpow.congr fun k ↦ (forwardGrad_bilinearSaddleOp_norm_sq γ k).symm
  have hnorm_top : Tendsto (fun k ↦ ‖xSeq k‖) atTop atTop := by
    rw [tendsto_atTop_atTop] at hsq_top ⊢
    intro b
    obtain ⟨N, hN⟩ := hsq_top ((max b 0) ^ 2)
    refine ⟨N, fun k hk ↦ ?_⟩
    have hle := hN k hk
    have hmax : max b 0 ≤ ‖xSeq k‖ := by
      nlinarith [norm_nonneg (xSeq k), le_max_right b 0]
    exact (le_max_left b 0).trans hmax
  refine ⟨hnorm_top, fun hlim ↦ ?_⟩
  have hnorm0 : Tendsto (fun k ↦ ‖xSeq k‖) atTop (𝓝 0) := by
    simpa only [norm_zero] using hlim.norm
  have hnot : ¬ Tendsto (fun k ↦ ‖xSeq k‖) atTop atTop :=
    not_tendsto_atTop_of_tendsto_nhds hnorm0
  exact hnot hnorm_top

/-- On `ℝ^2` with `F(u, v) = (v, -u)` starting at `(1, 0)`, Korpelevich's extragradient method
satisfies `‖x_k‖^2 = (1 - γ^2 + γ^4)^k` for every `γ : ℝ` and `k : ℕ`. -/
theorem korpelevich_bilinearSaddleOp_norm_sq (γ : ℝ) (k : ℕ) :
    ‖korpelevichSeq (Set.univ : Set (EuclideanSpace ℝ (Fin 2)))
        Set.univ_nonempty isClosed_univ.isComplete convex_univ
        bilinearSaddleOp γ (EuclideanSpace.single 0 1) k‖ ^ 2 =
      (1 - γ ^ 2 + γ ^ 4) ^ k := by
  induction k with
  | zero =>
      rw [korpelevichSeq_zero]
      simp
  | succ m hm =>
      set x := korpelevichSeq (Set.univ : Set (EuclideanSpace ℝ (Fin 2)))
        Set.univ_nonempty isClosed_univ.isComplete convex_univ
        bilinearSaddleOp γ (EuclideanSpace.single 0 1) m
      rw [korpelevichSeq_succ, korpelevichStep_apply, korpelevichMid_apply,
        GameTheory.hilbertProjection_eq_self _ _ _ (Set.mem_univ _),
        GameTheory.hilbertProjection_eq_self _ _ _ (Set.mem_univ _),
        bilinearSaddleOp_sub, bilinearSaddleOp_smul, bilinearSaddleOp_comp_self]
      have hrewrite :
          x - γ • (bilinearSaddleOp x - γ • (-x)) =
            (1 - γ ^ 2) • x - γ • bilinearSaddleOp x := by
        simp only [smul_neg, sub_neg_eq_add, smul_add, smul_smul, sub_smul, one_smul, sq]
        abel
      rw [hrewrite, norm_sub_sq_real, real_inner_smul_left, real_inner_smul_right,
        inner_self_bilinearSaddleOp, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
        norm_bilinearSaddleOp, mul_pow, mul_pow, sq_abs, sq_abs, hm, pow_succ']
      ring

/-- **Convergence of Korpelevich and Popov on `F(u, v) = (v, -u)`**: starting at `(1, 0)` on `ℝ^2`,
Korpelevich extragradient converges to `0` for every `0 < γ₁ < 1` and Popov optimistic gradient
converges to `0` for every `0 < γ₂ < 1 / 2` (contrasting with
`forwardGrad_bilinearSaddleOp_diverges`). -/
theorem korpelevich_and_popov_converge_bilinearSaddleOp {γ₁ γ₂ : ℝ}
    (hγ₁_pos : 0 < γ₁) (hγ₁_lt : γ₁ < 1) (hγ₂_pos : 0 < γ₂) (hγ₂_lt : 2 * γ₂ < 1) :
    Tendsto (korpelevichSeq (Set.univ : Set (EuclideanSpace ℝ (Fin 2)))
        Set.univ_nonempty isClosed_univ.isComplete convex_univ
        bilinearSaddleOp γ₁ (EuclideanSpace.single 0 1)) atTop (𝓝 0) ∧
      Tendsto (popovSeq (Set.univ : Set (EuclideanSpace ℝ (Fin 2)))
        Set.univ_nonempty isClosed_univ.isComplete convex_univ
        bilinearSaddleOp γ₂ (EuclideanSpace.single 0 1)) atTop (𝓝 0) := by
  have hlip : ∀ u ∈ (Set.univ : Set (EuclideanSpace ℝ (Fin 2))),
      ∀ v ∈ (Set.univ : Set (EuclideanSpace ℝ (Fin 2))),
        ‖bilinearSaddleOp u - bilinearSaddleOp v‖ ≤ 1 * ‖u - v‖ := fun u _ v _ ↦ by
    rw [one_mul, norm_bilinearSaddleOp_sub]
  have hsol0 : ∃ xStar, IsStampacchiaSol (Set.univ : Set (EuclideanSpace ℝ (Fin 2)))
      bilinearSaddleOp xStar :=
    ⟨0, (isStampacchiaSol_univ_bilinearSaddleOp_iff 0).mpr rfl⟩
  constructor
  · obtain ⟨xInf, hsol, hlim, -⟩ := korpelevich_exists_tendsto_finiteDim
      Set.univ_nonempty isClosed_univ convex_univ hγ₁_pos zero_le_one (by linarith)
      (isMonotoneOperatorOn_bilinearSaddleOp _) hlip (Set.mem_univ _) hsol0
    rw [(isStampacchiaSol_univ_bilinearSaddleOp_iff xInf).mp hsol] at hlim
    exact hlim
  · obtain ⟨xInf, hsol, hlim⟩ := popov_exists_tendsto_finiteDim
      Set.univ_nonempty isClosed_univ convex_univ hγ₂_pos zero_le_one (by linarith)
      (isMonotoneOperatorOn_bilinearSaddleOp _) hlip (Set.mem_univ _) hsol0
    rw [(isStampacchiaSol_univ_bilinearSaddleOp_iff xInf).mp hsol] at hlim
    exact hlim

/-- **Geometric linear convergence on a non-gradient strongly monotone planar operator**:
for `F(u, v) = (u + v, -u + v)` (`F x = x + bilinearSaddleOp x`, `μ = 1`, `L = 2`, `γ = 1 / 4`) on
`ℝ^2`, Korpelevich extragradient starting at `(1, 0)` converges geometrically to the unique
solution `0`. -/
theorem korpelevich_linear_rate_id_add_bilinearSaddleOp :
    let F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun x ↦ x + bilinearSaddleOp x
    let q : ℝ := (2 * (1 / 4 : ℝ) * 1 * (1 - (1 / 4 : ℝ) ^ 2 * 2 ^ 2)) /
      (2 * (1 / 4 : ℝ) * 1 + (1 - (1 / 4 : ℝ) ^ 2 * 2 ^ 2))
    (0 < q ∧ q < 1) ∧
      ∀ k : ℕ, ‖korpelevichSeq (Set.univ : Set (EuclideanSpace ℝ (Fin 2)))
          Set.univ_nonempty isClosed_univ.isComplete convex_univ
          F (1 / 4) (EuclideanSpace.single 0 1) k - 0‖ ^ 2 ≤
        (1 - q) ^ k * ‖EuclideanSpace.single (0 : Fin 2) (1 : ℝ) - 0‖ ^ 2 := by
  intro F q
  -- Step 1: Verify `1`-strong monotonicity and `2`-Lipschitz continuity of `F`.
  have hstrong : GameTheory.IsStronglyMonotoneOperatorOn
      (Set.univ : Set (EuclideanSpace ℝ (Fin 2))) 1 F := by
    intro u _ v _
    have hdiff : F u - F v = (u - v) + bilinearSaddleOp (u - v) := by
      simp only [F, bilinearSaddleOp_sub]
      abel
    rw [hdiff, inner_add_left, real_inner_self_eq_norm_sq,
      real_inner_comm (u - v), inner_self_bilinearSaddleOp, add_zero, one_mul]
  have hlip : ∀ u ∈ (Set.univ : Set (EuclideanSpace ℝ (Fin 2))),
      ∀ v ∈ (Set.univ : Set (EuclideanSpace ℝ (Fin 2))),
        ‖F u - F v‖ ≤ 2 * ‖u - v‖ := fun u _ v _ ↦ by
    have hdiff : F u - F v = (u - v) + bilinearSaddleOp (u - v) := by
      simp only [F, bilinearSaddleOp_sub]
      abel
    rw [hdiff]
    calc ‖(u - v) + bilinearSaddleOp (u - v)‖
        ≤ ‖u - v‖ + ‖bilinearSaddleOp (u - v)‖ := norm_add_le _ _
      _ = ‖u - v‖ + ‖u - v‖ := by rw [norm_bilinearSaddleOp]
      _ = 2 * ‖u - v‖ := by ring
  -- Step 2: Check `0 ∈ SOL_S(ℝ^2, F)` and invoke `korpelevich_linear_rate_stronglyMonotone`.
  have hsol : IsStampacchiaSol (Set.univ : Set (EuclideanSpace ℝ (Fin 2))) F 0 := by
    rw [isStampacchiaSol_iff]
    refine ⟨Set.mem_univ _, fun y _ ↦ ?_⟩
    have hF0 : F 0 = 0 := by
      ext i
      fin_cases i <;> simp [F]
    rw [hF0, inner_zero_left]
  exact korpelevich_linear_rate_stronglyMonotone Set.univ_nonempty isClosed_univ.isComplete
    convex_univ (γ := 1 / 4) (μ := 1) (L := 2) (by norm_num) one_pos (by norm_num) (by norm_num)
    hstrong hlip (Set.mem_univ _) hsol

end BilinearSaddleExamples

end PaperLib.Optimization.StampacchiaMinty
