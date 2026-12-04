/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.AugmentedLagrangian.TwoLevelAdmm.Basic

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Inner Three-Block ADMM Complexity and Fixed-Penalty Sharpness

Hilbert-space iteration complexity and fixed-penalty sharpness results for the inner three-block
Augmented Lagrangian Alternating Direction Method of Multipliers (ADMM) on linearly coupled
nonconvex problems, verified under standard Lean axioms:

1. **One-step inner stationarity certificate**:
   `AugmentedLagrangian.isThreeBlockAugLagEpsStationary_of_admm_step` upgrades exact $(x, y)$
   normal-cone optimality and closed-form $(u, v)$ updates at $\rho = 2\theta > 0$ into
   `AugmentedLagrangian.IsThreeBlockAugLagEpsStationary` whenever the step displacements satisfy
   the residual thresholds.
2. **Telescoping inner $O(\rho (L_0 - L_{\min}) / \varepsilon^2)$ complexity and
   linear-in-$\theta$ uniform bound**:
   `AugmentedLagrangian.exists_isThreeBlockAugLagEpsStationary_of_admm` proves an
   $O(\rho (L_0 - L_{\min}) / \varepsilon^2)$ iteration bound, and
   `AugmentedLagrangian.exists_isThreeBlockAugLagEpsStationary_of_admm_linear` specializes it to a
   bound linear in $\theta$ uniformly over $\theta \ge \theta_0 > 0$.
3. **Fixed-penalty sharpness counterexample**:
   `AugmentedLagrangian.exists_fixed_theta_stationary_not_twoBlockEpsStationary` exhibits an exact
   $0$-stationary point of the fixed-$(w, \theta)$ slack subproblem that fails two-block
   $\varepsilon$-stationarity for every $\varepsilon < 1 / 2$.

## Main declarations

- `AugmentedLagrangian.isThreeBlockAugLagEpsStationary_of_admm_step`.
- `AugmentedLagrangian.exists_isThreeBlockAugLagEpsStationary_of_admm`.
- `AugmentedLagrangian.exists_isThreeBlockAugLagEpsStationary_of_admm_linear`.
- `AugmentedLagrangian.exists_fixed_theta_stationary_not_twoBlockEpsStationary`.

## Formalization notes

None.
-/

public section

open scoped RealInnerProductSpace

namespace AugmentedLagrangian

/-! ### 1. One-Step Certificate and Inner Complexity Bounds -/

section InnerComplexity

variable {Ex Ey H : Type*}
  [NormedAddCommGroup Ex] [InnerProductSpace ℝ Ex] [CompleteSpace Ex]
  [NormedAddCommGroup Ey] [InnerProductSpace ℝ Ey] [CompleteSpace Ey]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- One-step stationarity certificate for inner three-block ADMM at $\rho = 2\theta > 0$:
given normal-cone optimality of $x'$ and $y'$ together with closed-form $(u', v')$ updates,
the new iterate satisfies `IsThreeBlockAugLagEpsStationary` whenever the step displacements
$\|B (y' - y)\|$ and $\|u' - u\|$ satisfy the residual thresholds. -/
theorem isThreeBlockAugLagEpsStationary_of_admm_step
    (C : Ex → ℝ) (A : Ex →L[ℝ] H) (B : Ey →L[ℝ] H)
    (X : Set Ex) (Y : Set Ey)
    {w : H} {θ ρ : ℝ} (hθ : 0 < θ) (hρ : ρ = 2 * θ)
    {x' : Ex} {y y' : Ey} {u v : H} {gC' : Ex}
    (hinv : w + θ • u + v = 0)
    (hx' : x' ∈ X) (hy' : y' ∈ Y) (hgC' : HasGradientAt C gC' x')
    (hopt_x : -(gC' + ContinuousLinearMap.adjoint A (v + ρ • (A x' + B y + u))) ∈
      VariationalAnalysis.innerLimitingNormalCone X x')
    (hopt_y : -(ContinuousLinearMap.adjoint B (v + ρ • (A x' + B y' + u))) ∈
      VariationalAnalysis.innerLimitingNormalCone Y y')
    {ε : ℝ}
    (hε1 : (1 / 2) * ‖uUpdate A B w θ ρ x' y' v - u‖ ≤ ε)
    (hε2 : ρ * ‖B‖ * ‖uUpdate A B w θ ρ x' y' v - u‖ ≤ ε)
    (hε3 : ρ * ‖A‖ * (‖B y' - B y‖ + ‖uUpdate A B w θ ρ x' y' v - u‖) ≤ ε) :
    IsThreeBlockAugLagEpsStationary C A B X Y w θ ε x' y'
      (uUpdate A B w θ ρ x' y' v)
      (vUpdate A B ρ x' y' (uUpdate A B w θ ρ x' y' v) v) := by
  set u' := uUpdate A B w θ ρ x' y' v
  set v' := vUpdate A B ρ x' y' u' v
  have hρ_pos : 0 < ρ := by linarith
  have hρθ : ρ + θ ≠ 0 := by linarith
  have hinv' : w + θ • u' + v' = 0 := add_smul_uUpdate_add_vUpdate A B hρθ x' y' v
  have hv_sub : v' - v = -θ • (u' - u) :=
    vUpdate_sub_eq_neg_smul_uUpdate_sub A B hρθ x' y' hinv
  have hv_rel : v' - v = ρ • (A x' + B y' + u') := by
    simp only [v', vUpdate_apply]
    abel
  have hd1 : A x' + B y' + u' = -(1 / 2 : ℝ) • (u' - u) := by
    have h1 : (2 * θ) • (A x' + B y' + u') = -θ • (u' - u) := by
      rw [← hρ, ← hv_rel, hv_sub]
    have h2 : (2 * θ)⁻¹ • ((2 * θ) • (A x' + B y' + u')) =
        (2 * θ)⁻¹ • (-θ • (u' - u)) := congr_arg _ h1
    rw [← mul_smul, inv_mul_cancel₀ (by linarith), one_smul, ← mul_smul] at h2
    rw [h2]
    congr 1
    field_simp [hθ.ne']
  let d₁ : H := A x' + B y' + u'
  let d₂ : Ey := ContinuousLinearMap.adjoint B (ρ • (u' - u))
  let d₃ : Ex := ContinuousLinearMap.adjoint A (ρ • ((B y' - B y) + (u' - u)))
  rw [isThreeBlockAugLagEpsStationary_iff_hasGradientAt hgC']
  refine ⟨hx', hy', hinv', d₁, d₂, d₃, rfl, ?_, ?_, ?_, ?_, ?_⟩
  · have hvec2 : ρ • (u' - u) - v' = -(v + ρ • (A x' + B y' + u)) := by
      simp only [v', vUpdate_apply, smul_sub, smul_add]
      abel
    have hy_eq : d₂ - ContinuousLinearMap.adjoint B v' =
        -(ContinuousLinearMap.adjoint B (v + ρ • (A x' + B y' + u))) := by
      dsimp only [d₂]
      rw [← map_sub, hvec2, map_neg]
    rw [hy_eq]
    exact hopt_y
  · have hvec3 : ρ • ((B y' - B y) + (u' - u)) - v' = -(v + ρ • (A x' + B y + u)) := by
      simp only [v', vUpdate_apply, smul_add, smul_sub]
      abel
    have hx_eq : d₃ - (gC' + ContinuousLinearMap.adjoint A v') =
        -(gC' + ContinuousLinearMap.adjoint A (v + ρ • (A x' + B y + u))) := by
      dsimp only [d₃]
      rw [← sub_sub, sub_right_comm, ← map_sub, hvec3, map_neg]
      abel
    rw [hx_eq]
    exact hopt_x
  · have habs : ‖(-(1 / 2 : ℝ))‖ = 1 / 2 := by norm_num
    dsimp only [d₁]
    rw [hd1, norm_smul, habs]
    exact hε1
  · calc
      ‖d₂‖ ≤ ‖ContinuousLinearMap.adjoint B‖ * ‖ρ • (u' - u)‖ :=
        ContinuousLinearMap.le_opNorm _ _
      _ = ‖B‖ * (ρ * ‖u' - u‖) := by
        rw [ContinuousLinearMap.adjoint.norm_map, norm_smul, Real.norm_eq_abs,
          abs_of_pos hρ_pos]
      _ = ρ * ‖B‖ * ‖u' - u‖ := by ring
      _ ≤ ε := hε2
  · calc
      ‖d₃‖ ≤ ‖ContinuousLinearMap.adjoint A‖ * ‖ρ • ((B y' - B y) + (u' - u))‖ :=
        ContinuousLinearMap.le_opNorm _ _
      _ = ‖A‖ * (ρ * ‖(B y' - B y) + (u' - u)‖) := by
        rw [ContinuousLinearMap.adjoint.norm_map, norm_smul, Real.norm_eq_abs,
          abs_of_pos hρ_pos]
      _ ≤ ‖A‖ * (ρ * (‖B y' - B y‖ + ‖u' - u‖)) := by
        gcongr
        exact norm_add_le _ _
      _ = ρ * ‖A‖ * (‖B y' - B y‖ + ‖u' - u‖) := by ring
      _ ≤ ε := hε3

private lemma telescope_sum_le {L Δ : ℕ → ℝ} {c : ℝ} (hc : 0 ≤ c) :
    ∀ R : ℕ, (∀ r < R, c * Δ r ≤ L r - L (r + 1)) →
      c * ∑ r ∈ Finset.range R, Δ r ≤ L 0 - L R
  | 0, _ => by simp
  | R + 1, hstep => by
    rw [Finset.sum_range_succ, mul_add]
    have hprev := telescope_sum_le hc R (fun r hr ↦ hstep r (Nat.lt_succ_of_lt hr))
    have hlast := hstep R (Nat.lt_succ_self R)
    linarith

private lemma exists_step_le_of_telescope {L Δ : ℕ → ℝ} {c L_min : ℝ} {R : ℕ}
    (hc : 0 < c) (hR : 0 < R)
    (hstep : ∀ r < R, c * Δ r ≤ L r - L (r + 1)) (hmin : L_min ≤ L R) :
    ∃ r < R, Δ r ≤ (L 0 - L_min) / (c * R) := by
  by_contra hall
  push Not at hall
  have hsum_gt : (R : ℝ) * ((L 0 - L_min) / (c * R)) < ∑ r ∈ Finset.range R, Δ r := by
    have hne : (Finset.range R).Nonempty := Finset.nonempty_range_iff.2 hR.ne'
    have hlt := Finset.sum_lt_sum_of_nonempty hne (fun r hr ↦ hall r (Finset.mem_range.1 hr))
    simpa [Finset.sum_const, nsmul_eq_mul] using hlt
  have htel := telescope_sum_le hc.le R hstep
  have hR_pos : (0 : ℝ) < R := Nat.cast_pos.2 hR
  have hprod : c * ((R : ℝ) * ((L 0 - L_min) / (c * R))) = L 0 - L_min := by
    field_simp [hc.ne', hR_pos.ne']
  nlinarith

/-- Inner three-block ADMM $O(\rho (L_0 - L_{\min}) / \varepsilon^2)$ iteration complexity:
when $\rho = 2\theta > 0$, each inner iteration $r$ produces
$(x_{r+1}, y_{r+1}, u_{r+1}, v_{r+1})$ satisfying normal-cone optimality in $x$ and $y$,
closed-form $(u, v)$ updates, and sufficient Lyapunov descent in $(x, y)$, then within
$R = \lceil K_{\mathrm{in}} \max(L_0 - L_{\min}, 0) / \varepsilon^2 \rceil + 1$ steps
(with $K_{\mathrm{in}} = 4 C_{\mathrm{res}} / \rho$), there exists an index $r < R$ whose
successor $(x_{r+1}, y_{r+1}, u_{r+1}, v_{r+1})$ is `IsThreeBlockAugLagEpsStationary` at
tolerance $\varepsilon$. -/
theorem exists_isThreeBlockAugLagEpsStationary_of_admm
    (C : Ex → ℝ) (A : Ex →L[ℝ] H) (B : Ey →L[ℝ] H)
    (X : Set Ex) (Y : Set Ey)
    {w : H} {θ ρ : ℝ} (hθ : 0 < θ) (hρ : ρ = 2 * θ)
    (x : ℕ → Ex) (y : ℕ → Ey) (u v : ℕ → H) (gC : ℕ → Ex)
    (hinv0 : w + θ • u 0 + v 0 = 0)
    (hx_mem : ∀ r, x (r + 1) ∈ X)
    (hy_mem : ∀ r, y (r + 1) ∈ Y)
    (hgC : ∀ r, HasGradientAt C (gC (r + 1)) (x (r + 1)))
    (hopt_x : ∀ r,
      -(gC (r + 1) + ContinuousLinearMap.adjoint A
        (v r + ρ • (A (x (r + 1)) + B (y r) + u r))) ∈
        VariationalAnalysis.innerLimitingNormalCone X (x (r + 1)))
    (hopt_y : ∀ r,
      -(ContinuousLinearMap.adjoint B
        (v r + ρ • (A (x (r + 1)) + B (y (r + 1)) + u r))) ∈
        VariationalAnalysis.innerLimitingNormalCone Y (y (r + 1)))
    (hu_step : ∀ r, u (r + 1) = uUpdate A B w θ ρ (x (r + 1)) (y (r + 1)) (v r))
    (hv_step : ∀ r, v (r + 1) = vUpdate A B ρ (x (r + 1)) (y (r + 1)) (u (r + 1)) (v r))
    (hdesc_xy : ∀ r,
      threeBlockAugLag C A B w θ ρ (x r) (y r) (u r) (v r) -
        threeBlockAugLag C A B w θ ρ (x (r + 1)) (y (r + 1)) (u r) (v r) ≥
      (ρ / 4) * ‖B (y (r + 1)) - B (y r)‖ ^ 2)
    {L_min ε : ℝ} (hε : 0 < ε)
    (hL_min : ∀ r, L_min ≤ threeBlockAugLag C A B w θ ρ (x r) (y r) (u r) (v r)) :
    let Cres : ℝ := max (max (1 / 4) (ρ ^ 2 * ‖B‖ ^ 2)) (2 * ρ ^ 2 * ‖A‖ ^ 2)
    let Kin : ℝ := 4 * Cres / ρ
    let L0 : ℝ := threeBlockAugLag C A B w θ ρ (x 0) (y 0) (u 0) (v 0)
    let R : ℕ := Nat.ceil (Kin * max (L0 - L_min) 0 / ε ^ 2) + 1
    ∃ r < R, IsThreeBlockAugLagEpsStationary C A B X Y w θ ε
      (x (r + 1)) (y (r + 1)) (u (r + 1)) (v (r + 1)) := by
  intro Cres Kin L0 R
  have hρ_pos : 0 < ρ := by linarith
  have hρθ : ρ + θ ≠ 0 := by linarith
  have hinv_all : ∀ r, w + θ • u r + v r = 0 := by
    intro r
    induction r with
    | zero => exact hinv0
    | succ r _ =>
      rw [hv_step r, hu_step r]
      exact add_smul_uUpdate_add_vUpdate A B hρθ _ _ _
  let L : ℕ → ℝ := fun r ↦ threeBlockAugLag C A B w θ ρ (x r) (y r) (u r) (v r)
  let Δ : ℕ → ℝ := fun r ↦
    ‖B (y (r + 1)) - B (y r)‖ ^ 2 + ‖u (r + 1) - u r‖ ^ 2
  have hstep_desc : ∀ r < R, (ρ / 4) * Δ r ≤ L r - L (r + 1) := by
    intro r _
    have h1 := hdesc_xy r
    have h2 := threeBlockAugLag_uv_descent_eq_of_eq_two_mul C A B hθ hρ
      (x (r + 1)) (y (r + 1)) (hinv_all r)
    rw [← hu_step r, ← hv_step r] at h2
    have hθ_ge : ρ / 4 ≤ θ := by linarith
    have h2' : (ρ / 4) * ‖u (r + 1) - u r‖ ^ 2 ≤ θ * ‖u (r + 1) - u r‖ ^ 2 :=
      mul_le_mul_of_nonneg_right hθ_ge (sq_nonneg _)
    dsimp only [L, Δ]
    linarith
  have hR_pos : 0 < R := Nat.succ_pos _
  obtain ⟨r, hrR, hΔr⟩ := exists_step_le_of_telescope (by positivity : 0 < ρ / 4) hR_pos
    hstep_desc (hL_min R)
  have hCres_pos : 0 < Cres :=
    lt_of_lt_of_le (by norm_num) (le_max_of_le_left (le_max_left _ _))
  have hL0_ge : L_min ≤ L 0 := hL_min 0
  have hR_ge : Kin * (L 0 - L_min) / ε ^ 2 < R := by
    have hmax : max (L0 - L_min) 0 = L 0 - L_min := max_eq_left (sub_nonneg.2 hL0_ge)
    have hceil : Kin * max (L0 - L_min) 0 / ε ^ 2 ≤
        Nat.ceil (Kin * max (L0 - L_min) 0 / ε ^ 2) := Nat.le_ceil _
    have hsucc : (Nat.ceil (Kin * max (L0 - L_min) 0 / ε ^ 2) : ℝ) < R := by
      dsimp only [R]
      push_cast
      linarith
    have hlt : Kin * max (L0 - L_min) 0 / ε ^ 2 < R := lt_of_le_of_lt hceil hsucc
    rwa [hmax] at hlt
  have hΔ_eps : Cres * Δ r ≤ ε ^ 2 := by
    have h1 : (L 0 - L_min) / ((ρ / 4) * R) ≤ ε ^ 2 / Cres := by
      rw [div_le_div_iff₀ (by positivity) hCres_pos]
      have hmul : Kin * (L 0 - L_min) < (R : ℝ) * ε ^ 2 :=
        (div_lt_iff₀ (sq_pos_of_pos hε)).1 hR_ge
      have hKin_eq : Kin * (L 0 - L_min) = (L 0 - L_min) * Cres / (ρ / 4) := by
        dsimp only [Kin]; ring
      rw [hKin_eq] at hmul
      have hmul' := (div_lt_iff₀ (by positivity : 0 < ρ / 4)).1 hmul
      linarith
    have h2 : Δ r ≤ ε ^ 2 / Cres := hΔr.trans h1
    rw [mul_comm]
    exact (le_div_iff₀ hCres_pos).1 h2
  set dy := ‖B (y (r + 1)) - B (y r)‖
  set du := ‖u (r + 1) - u r‖
  have hdu_sq : du ^ 2 ≤ Δ r := le_add_of_nonneg_left (sq_nonneg _)
  have hε1 : (1 / 2) * du ≤ ε := by
    have hsq : ((1 / 2) * du) ^ 2 ≤ ε ^ 2 := by
      have hc : 1 / 4 ≤ Cres := le_max_of_le_left (le_max_left _ _)
      nlinarith [sq_nonneg du]
    exact nonneg_le_nonneg_of_sq_le_sq hε.le (by ring_nf at hsq ⊢; linarith)
  have hε2 : ρ * ‖B‖ * du ≤ ε := by
    have hsq : (ρ * ‖B‖ * du) ^ 2 ≤ ε ^ 2 := by
      have hc : ρ ^ 2 * ‖B‖ ^ 2 ≤ Cres := le_max_of_le_left (le_max_right _ _)
      have hΔ_nn : 0 ≤ Δ r := add_nonneg (sq_nonneg _) (sq_nonneg _)
      have h1 : (ρ * ‖B‖ * du) ^ 2 = (ρ ^ 2 * ‖B‖ ^ 2) * du ^ 2 := by ring
      rw [h1]
      exact (mul_le_mul_of_nonneg_left hdu_sq (by positivity)).trans
        ((mul_le_mul_of_nonneg_right hc hΔ_nn).trans hΔ_eps)
    exact nonneg_le_nonneg_of_sq_le_sq hε.le (by linarith)
  have hε3 : ρ * ‖A‖ * (dy + du) ≤ ε := by
    have hsq : (ρ * ‖A‖ * (dy + du)) ^ 2 ≤ ε ^ 2 := by
      have hc : 2 * ρ ^ 2 * ‖A‖ ^ 2 ≤ Cres := le_max_right _ _
      have hΔ_nn : 0 ≤ Δ r := add_nonneg (sq_nonneg _) (sq_nonneg _)
      have hsum_sq : (dy + du) ^ 2 ≤ 2 * Δ r := by
        dsimp only [Δ, dy, du]
        nlinarith [sq_nonneg (dy - du)]
      have h1 : (ρ * ‖A‖ * (dy + du)) ^ 2 = (ρ ^ 2 * ‖A‖ ^ 2) * (dy + du) ^ 2 := by ring
      rw [h1]
      have h2 : (ρ ^ 2 * ‖A‖ ^ 2) * (dy + du) ^ 2 ≤ (2 * ρ ^ 2 * ‖A‖ ^ 2) * Δ r :=
        (mul_le_mul_of_nonneg_left hsum_sq (by positivity)).trans_eq (by ring)
      exact h2.trans ((mul_le_mul_of_nonneg_right hc hΔ_nn).trans hΔ_eps)
    exact nonneg_le_nonneg_of_sq_le_sq hε.le (by linarith)
  refine ⟨r, hrR, ?_⟩
  rw [hv_step r, hu_step r]
  refine isThreeBlockAugLagEpsStationary_of_admm_step C A B X Y hθ hρ (hinv_all r)
    (hx_mem r) (hy_mem r) (hgC r) (hopt_x r) (hopt_y r) ?_ ?_ ?_
  · rw [← hu_step r]; exact hε1
  · rw [← hu_step r]; exact hε2
  · rw [← hu_step r]; exact hε3

/-- Uniform-in-$\theta$ linear inner iteration bound for inner three-block ADMM: whenever
$0 < \theta_0 \le \theta$ and $\rho = 2\theta$, the constant $K_{\mathrm{in}}$ in
`exists_isThreeBlockAugLagEpsStationary_of_admm` satisfies
$K_{\mathrm{in}} \le C_{\mathrm{in}} \theta$ with
$C_{\mathrm{in}} := \frac{1}{2\theta_0^2} + 8 \max(\|B\|^2, 2\|A\|^2)$, so an inner
$\varepsilon$-stationary iterate is reached within
$R = \lceil C_{\mathrm{in}} \theta \max(L_0 - L_{\min}, 0) / \varepsilon^2 \rceil + 1$ steps. -/
theorem exists_isThreeBlockAugLagEpsStationary_of_admm_linear
    (C : Ex → ℝ) (A : Ex →L[ℝ] H) (B : Ey →L[ℝ] H)
    (X : Set Ex) (Y : Set Ey)
    {w : H} {θ₀ θ ρ : ℝ} (hθ₀ : 0 < θ₀) (hθ_ge : θ₀ ≤ θ) (hρ : ρ = 2 * θ)
    (x : ℕ → Ex) (y : ℕ → Ey) (u v : ℕ → H) (gC : ℕ → Ex)
    (hinv0 : w + θ • u 0 + v 0 = 0)
    (hx_mem : ∀ r, x (r + 1) ∈ X)
    (hy_mem : ∀ r, y (r + 1) ∈ Y)
    (hgC : ∀ r, HasGradientAt C (gC (r + 1)) (x (r + 1)))
    (hopt_x : ∀ r,
      -(gC (r + 1) + ContinuousLinearMap.adjoint A
        (v r + ρ • (A (x (r + 1)) + B (y r) + u r))) ∈
        VariationalAnalysis.innerLimitingNormalCone X (x (r + 1)))
    (hopt_y : ∀ r,
      -(ContinuousLinearMap.adjoint B
        (v r + ρ • (A (x (r + 1)) + B (y (r + 1)) + u r))) ∈
        VariationalAnalysis.innerLimitingNormalCone Y (y (r + 1)))
    (hu_step : ∀ r, u (r + 1) = uUpdate A B w θ ρ (x (r + 1)) (y (r + 1)) (v r))
    (hv_step : ∀ r, v (r + 1) = vUpdate A B ρ (x (r + 1)) (y (r + 1)) (u (r + 1)) (v r))
    (hdesc_xy : ∀ r,
      threeBlockAugLag C A B w θ ρ (x r) (y r) (u r) (v r) -
        threeBlockAugLag C A B w θ ρ (x (r + 1)) (y (r + 1)) (u r) (v r) ≥
      (ρ / 4) * ‖B (y (r + 1)) - B (y r)‖ ^ 2)
    {L_min ε : ℝ} (hε : 0 < ε)
    (hL_min : ∀ r, L_min ≤ threeBlockAugLag C A B w θ ρ (x r) (y r) (u r) (v r)) :
    let C_in : ℝ := 1 / (2 * θ₀ ^ 2) + 8 * max (‖B‖ ^ 2) (2 * ‖A‖ ^ 2)
    let L0 : ℝ := threeBlockAugLag C A B w θ ρ (x 0) (y 0) (u 0) (v 0)
    let R : ℕ := Nat.ceil (C_in * θ * max (L0 - L_min) 0 / ε ^ 2) + 1
    ∃ r < R, IsThreeBlockAugLagEpsStationary C A B X Y w θ ε
      (x (r + 1)) (y (r + 1)) (u (r + 1)) (v (r + 1)) := by
  intro C_in L0 R
  have hθ : 0 < θ := lt_of_lt_of_le hθ₀ hθ_ge
  have hρ_pos : 0 < ρ := by linarith
  obtain ⟨r, hr, hstat⟩ := exists_isThreeBlockAugLagEpsStationary_of_admm C A B X Y hθ hρ
    x y u v gC hinv0 hx_mem hy_mem hgC hopt_x hopt_y hu_step hv_step hdesc_xy hε hL_min
  set Cres : ℝ := max (max (1 / 4) (ρ ^ 2 * ‖B‖ ^ 2)) (2 * ρ ^ 2 * ‖A‖ ^ 2)
  set Kin : ℝ := 4 * Cres / ρ
  set M : ℝ := max (‖B‖ ^ 2) (2 * ‖A‖ ^ 2)
  have hM_nn : 0 ≤ M := le_max_of_le_left (sq_nonneg _)
  have hCres_le : Cres ≤ 1 / 4 + ρ ^ 2 * M := by
    have hB : ρ ^ 2 * ‖B‖ ^ 2 ≤ ρ ^ 2 * M :=
      mul_le_mul_of_nonneg_left (le_max_left _ _) (sq_nonneg ρ)
    have hA : 2 * ρ ^ 2 * ‖A‖ ^ 2 ≤ ρ ^ 2 * M := by
      calc 2 * ρ ^ 2 * ‖A‖ ^ 2 = ρ ^ 2 * (2 * ‖A‖ ^ 2) := by ring
        _ ≤ ρ ^ 2 * M := mul_le_mul_of_nonneg_left (le_max_right _ _) (sq_nonneg ρ)
    exact max_le
      (max_le (le_add_of_nonneg_right (mul_nonneg (sq_nonneg ρ) hM_nn))
        (hB.trans (le_add_of_nonneg_left (by norm_num))))
      (hA.trans (le_add_of_nonneg_left (by norm_num)))
  have hKin_le_theta : Kin ≤ 1 / (2 * θ) + 8 * θ * M := by
    dsimp only [Kin]
    rw [div_le_iff₀ hρ_pos]
    rw [hρ] at hCres_le ⊢
    calc 4 * Cres ≤ 4 * (1 / 4 + (2 * θ) ^ 2 * M) := by linarith
      _ = (1 / (2 * θ) + 8 * θ * M) * (2 * θ) := by
          field_simp
          ring
  have hinv_le : 1 / (2 * θ) ≤ θ / (2 * θ₀ ^ 2) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hsq : θ₀ ^ 2 ≤ θ ^ 2 := by nlinarith
    nlinarith
  have hKin_le : Kin ≤ C_in * θ := by
    calc Kin ≤ 1 / (2 * θ) + 8 * θ * M := hKin_le_theta
      _ ≤ θ / (2 * θ₀ ^ 2) + 8 * θ * M := by linarith
      _ = C_in * θ := by dsimp only [C_in, M]; ring
  have hdiff_nn : 0 ≤ max (L0 - L_min) 0 := le_max_right _ _
  have hbound : Kin * max (L0 - L_min) 0 / ε ^ 2 ≤ C_in * θ * max (L0 - L_min) 0 / ε ^ 2 := by
    have hmul : Kin * max (L0 - L_min) 0 ≤ C_in * θ * max (L0 - L_min) 0 :=
      mul_le_mul_of_nonneg_right hKin_le hdiff_nn
    exact div_le_div_of_nonneg_right hmul (sq_nonneg ε)
  have hR_le : Nat.ceil (Kin * max (L0 - L_min) 0 / ε ^ 2) + 1 ≤ R :=
    Nat.add_le_add_right (Nat.ceil_mono hbound) 1
  exact ⟨r, lt_of_lt_of_le hr hR_le, hstat⟩

end InnerComplexity

/-! ### 2. Fixed-Penalty Sharpness Counterexample -/

section InnerSharpness

/-- Sharpness counterexample for fixed-$(\theta, w)$ inner three-block ADMM: on
$\mathbb{R}^1$ with $C(x) = \frac{1}{2}(x - 1)^2$, $X = \mathbb{R}$, $Y = \{0\}$,
$A = B = I$, and $(w, \theta) = (0, 1)$, the point
$(x^*, y^*, u^*, v^*) = (\frac{1}{2}, 0, -\frac{1}{2}, \frac{1}{2})$ is an exact
$0$-stationary point of the slack Augmented Lagrangian subproblem, yet it fails
`IsTwoBlockEpsStationary` for every $\varepsilon < \frac{1}{2}$ because
$\|A x^* + B y^*\| = \frac{1}{2} > \varepsilon$. -/
theorem exists_fixed_theta_stationary_not_twoBlockEpsStationary :
    ∃ (C : EuclideanSpace ℝ (Fin 1) → ℝ)
      (A B : EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 1))
      (X Y : Set (EuclideanSpace ℝ (Fin 1)))
      (w : EuclideanSpace ℝ (Fin 1)) (θ : ℝ)
      (x y u v : EuclideanSpace ℝ (Fin 1)),
      0 < θ ∧
      IsThreeBlockAugLagEpsStationary C A B X Y w θ 0 x y u v ∧
      ∀ ε < (1 / 2 : ℝ), ¬ IsTwoBlockEpsStationary C A B X Y ε x y v := by
  let H1 := EuclideanSpace ℝ (Fin 1)
  let e : H1 := EuclideanSpace.single (0 : Fin 1) (1 : ℝ)
  have he_norm : ‖e‖ = 1 := by
    have hsq : ‖e‖ ^ 2 = 1 := by
      rw [PiLp.norm_sq_eq_of_L2]
      simp [e]
    nlinarith [norm_nonneg e]
  let C : H1 → ℝ := fun z ↦ (1 / 2) * ‖z - e‖ ^ 2
  let A : H1 →L[ℝ] H1 := ContinuousLinearMap.id ℝ H1
  let B : H1 →L[ℝ] H1 := ContinuousLinearMap.id ℝ H1
  let X : Set H1 := Set.univ
  let Y : Set H1 := {0}
  let w : H1 := 0
  let θ : ℝ := 1
  let x : H1 := (1 / 2 : ℝ) • e
  let y : H1 := 0
  let u : H1 := (-(1 / 2 : ℝ)) • e
  let v : H1 := (1 / 2 : ℝ) • e
  let gC : H1 := (-(1 / 2 : ℝ)) • e
  have hgC : HasGradientAt C gC x := by
    rw [hasGradientAt_iff_tendsto]
    have hge : x - e = gC := by
      dsimp only [x, gC]
      calc
        (1 / 2 : ℝ) • e - e = (1 / 2 : ℝ) • e - (1 : ℝ) • e := by rw [one_smul]
        _ = (1 / 2 - 1 : ℝ) • e := (sub_smul (1 / 2 : ℝ) 1 e).symm
        _ = (-(1 / 2 : ℝ)) • e := by norm_num
    have hterm : ∀ z : H1,
        ‖z - x‖⁻¹ * ‖C z - C x - ⟪gC, z - x⟫‖ = (1 / 2 : ℝ) * ‖z - x‖ := by
      intro z
      have hvec : z - e = (x - e) + (z - x) := by abel
      have hnsq : ‖z - e‖ ^ 2 = ‖x - e‖ ^ 2 + 2 * ⟪x - e, z - x⟫ + ‖z - x‖ ^ 2 := by
        rw [hvec]
        exact norm_add_sq_real (x - e) (z - x)
      have hval : C z - C x - ⟪gC, z - x⟫ = (1 / 2 : ℝ) * ‖z - x‖ ^ 2 := by
        dsimp only [C]
        rw [← hge, hnsq]
        ring
      rw [hval, Real.norm_of_nonneg (by positivity)]
      by_cases hzx : ‖z - x‖ = 0
      · simp [hzx]
      · field_simp [hzx]
    simp_rw [hterm]
    have hlim : Filter.Tendsto (fun z : H1 ↦ (1 / 2 : ℝ) * ‖z - x‖)
        (nhds x) (nhds ((1 / 2 : ℝ) * ‖x - x‖)) :=
      (continuous_const.mul (continuous_id.sub continuous_const).norm).continuousAt
    simpa using hlim
  refine ⟨C, A, B, X, Y, w, θ, x, y, u, v, by norm_num, ?_, ?_⟩
  · rw [isThreeBlockAugLagEpsStationary_iff_hasGradientAt hgC]
    have hres : A x + B y + u = 0 := by
      dsimp only [A, B, x, y, u]
      simp
    have hinv : w + θ • u + v = 0 := by
      dsimp only [w, θ, u, v]
      simp
    have hgrad_x : gC + ContinuousLinearMap.adjoint A v = 0 := by
      dsimp only [A, gC, v]
      rw [ContinuousLinearMap.adjoint_id, ContinuousLinearMap.id_apply, ← add_smul]
      norm_num
    refine ⟨Set.mem_univ x, rfl, hinv, 0, 0, 0, ?_, ?_, ?_,
      norm_zero.le, norm_zero.le, norm_zero.le⟩
    · rw [hres]
    · simp only [Y, y, VariationalAnalysis.innerLimitingNormalCone_singleton_self, Set.mem_univ]
    · rw [hgrad_x, sub_zero]
      simp only [X, VariationalAnalysis.innerLimitingNormalCone_univ, Set.mem_singleton_iff]
  · intro ε hε htwo
    rw [isTwoBlockEpsStationary_iff] at htwo
    rcases htwo with ⟨_, _, _, d₁, _, _, hd₁, _, _, h1, _, _⟩
    have hnorm : ‖A x + B y‖ = 1 / 2 := by
      have heq : A x + B y = x := by simp [A, B, y]
      rw [heq]
      dsimp only [x]
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity), he_norm, mul_one]
    rw [hd₁, hnorm] at h1
    linarith

end InnerSharpness

end AugmentedLagrangian

end
