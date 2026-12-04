module

public import PaperLib.Probability.JumpDirichletHeatKernel.JumpHunt
public import PaperLib.Probability.JumpDirichletHeatKernel.Aronson.NearDiagonalLower

import PaperLib.Probability.JumpDirichletHeatKernel.DomainGeometry
import PaperLib.Probability.JumpDirichletHeatKernel.Aronson.JumpSemigroup
import PaperLib.Probability.JumpDirichletHeatKernel.Aronson.TailMassDecay

/-!
# Off-Diagonal Single-Jump, Ball-Chaining, and Gaussian Heat-Kernel Lower Bounds

Pure-proof under standard Lean axioms of the core off-diagonal heat-kernel lower-bound engines
built on top of the
scale-invariant near-diagonal bound `exists_nearDiagonal_lower_window`:
1. Near-diagonal lower bounds specialized to the pure-stable ($\beta = 0$), small-time
   ($t \in (0, T]$), and large-time ($\beta \neq 0$, $t \ge T$) regimes.
2. Sharp single-jump off-diagonal lower bound `exists_singleJump_lower` via an inward-shift
   Ikeda–Watanabe geometry giving the unshifted radial profile $j(\|x - y\|)$ all the way up
   to $\|x - y\| \to 1^-$ in the truncated regime $\beta = \infty$.
3. $N$-step straight-line Chapman–Kolmogorov ball chaining `chapmanKolmogorov_ball_chain`.
4. Large-time Gaussian chaining lower bound `gaussian_chaining_lower` for $\beta \neq 0$ and
   $\|x - y\| \le t$.
-/

@[expose] public section

open Filter MeasureTheory Set Topology PaperLib.ProbabilityTheory
open scoped ENNReal NNReal

namespace ProbabilityTheory

section NearDiagonalSpecializations

variable {d : ℕ} {β : ℝ≥0∞} {α : ℝ} {ψ : ℝ → ℝ}
variable {κ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
variable {p : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
variable {pD : Set (EuclideanSpace ℝ (Fin d)) → ℝ →
  EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}

/-- Lower scaling inequality for `stableLikeScale`: for $0 < \alpha < 2$, $c \in (0, 1]$, and
$\rho > 0$, $c^2\,\Phi_{\beta,\alpha}(\rho) \le \Phi_{\beta,\alpha}(c\,\rho)$. -/
lemma sq_mul_stableLikeScale_le (β : ℝ≥0∞) {α c ρ : ℝ}
    (hα2 : α < 2) (hc0 : 0 < c) (hc1 : c ≤ 1) (hρ : 0 < ρ) :
    c ^ (2 : ℕ) * stableLikeScale β α ρ ≤ stableLikeScale β α (c * ρ) := by
  have hcρ_pos : 0 < c * ρ := mul_pos hc0 hρ
  have hc_pow : c ^ (2 : ℝ) ≤ c ^ α :=
    Real.rpow_le_rpow_of_exponent_ge hc0 hc1 hα2.le
  have hc_sq : c ^ (2 : ℕ) = c ^ (2 : ℝ) := (Real.rpow_natCast c 2).symm
  by_cases hρ1 : ρ ≤ 1
  · have hcρ1 : c * ρ ≤ 1 := (mul_le_of_le_one_left hρ.le hc1).trans hρ1
    rw [stableLikeScale_of_mem_Ioc β α ⟨hρ, hρ1⟩,
      stableLikeScale_of_mem_Ioc β α ⟨hcρ_pos, hcρ1⟩,
      Real.mul_rpow hc0.le hρ.le, hc_sq]
    exact mul_le_mul_of_nonneg_right hc_pow (Real.rpow_nonneg hρ.le α)
  · have hρgt : 1 < ρ := not_le.mp hρ1
    by_cases hβ : β = 0
    · subst hβ
      rw [stableLikeScale_zero_left, stableLikeScale_zero_left,
        stableLikeAsymptoticScale_zero_of_pos α hρ,
        stableLikeAsymptoticScale_zero_of_pos α hcρ_pos,
        Real.mul_rpow hc0.le hρ.le, hc_sq]
      exact mul_le_mul_of_nonneg_right hc_pow (Real.rpow_nonneg hρ.le α)
    · rw [stableLikeScale_of_one_lt β α hρgt,
        stableLikeAsymptoticScale_of_ne_zero_of_pos hβ α hρ]
      by_cases hcρ1 : c * ρ ≤ 1
      · rw [stableLikeScale_of_mem_Ioc β α ⟨hcρ_pos, hcρ1⟩, hc_sq,
          ← Real.mul_rpow hc0.le hρ.le]
        exact Real.rpow_le_rpow_of_exponent_ge hcρ_pos hcρ1 hα2.le
      · have hcρgt : 1 < c * ρ := not_le.mp hcρ1
        rw [stableLikeScale_of_one_lt β α hcρgt,
          stableLikeAsymptoticScale_of_ne_zero_of_pos hβ α hcρ_pos,
          hc_sq, ← Real.mul_rpow hc0.le hρ.le]

/-- Pure-stable ($\beta = 0$) near-diagonal heat-kernel lower bound for all $t > 0$ and
$\|x - y\| \le A\,t^{1/\alpha}$. -/
theorem exists_nearDiagonal_lower_zero (hsys : IsJumpHuntHeatKernel 0 α ψ κ p pD)
    {A : ℝ} (hA : 0 < A) :
    ∃ c > 0, ∀ {t : ℝ}, 0 < t → ∀ x y : EuclideanSpace ℝ (Fin d),
      ‖x - y‖ ≤ A * t ^ α⁻¹ → c * t ^ (-(d : ℝ) / α) ≤ p t x y := by
  have hα0 : 0 < α := hsys.admissible.alpha_pos
  obtain ⟨c₀, hc₀, hwin⟩ := exists_nearDiagonal_lower_window hsys
    (a := A ^ (-α)) (b := A ^ (-α)) (Real.rpow_pos_of_pos hA _)
  refine ⟨c₀ * A ^ (-(d : ℝ)), by positivity, fun {t} ht x y hxy ↦ ?_⟩
  let R : ℝ := A * t ^ α⁻¹
  have hR : 0 < R := mul_pos hA (Real.rpow_pos_of_pos ht _)
  have hΦ : stableLikeScale 0 α R = A ^ α * t := by
    rw [stableLikeScale_zero_left, stableLikeAsymptoticScale_zero_of_pos α hR]
    dsimp only [R]
    rw [Real.mul_rpow hA.le (Real.rpow_nonneg ht.le _), ← Real.rpow_mul ht.le,
      inv_mul_cancel₀ hα0.ne', Real.rpow_one]
  have ht_eq : A ^ (-α) * stableLikeScale 0 α R = t := by
    rw [hΦ, ← mul_assoc, ← Real.rpow_add hA, neg_add_cancel, Real.rpow_zero, one_mul]
  have hmem : t ∈ Icc (A ^ (-α) * stableLikeScale 0 α R) (A ^ (-α) * stableLikeScale 0 α R) :=
    ⟨ht_eq.le, ht_eq.ge⟩
  have hR_rpow : R ^ (-(d : ℝ)) = A ^ (-(d : ℝ)) * t ^ (-(d : ℝ) / α) := by
    dsimp only [R]
    rw [Real.mul_rpow hA.le (Real.rpow_nonneg ht.le _), ← Real.rpow_mul ht.le,
      show α⁻¹ * -(d : ℝ) = -(d : ℝ) / α by ring]
  have h1 := hwin hR t hmem x y hxy
  rw [hR_rpow] at h1
  linarith

/-- Small-time near-diagonal heat-kernel lower bound valid across all $\beta \in [0, \infty]$:
for every $A > 0$ and $T \in \mathbb{R}$, there exists $c > 0$ such that
$c\,t^{-d/\alpha} \le p(t, x, y)$ whenever $t \in (0, T]$ and $\|x - y\| \le A\,t^{1/\alpha}$. -/
theorem exists_nearDiagonal_lower_smallTime (hsys : IsJumpHuntHeatKernel β α ψ κ p pD)
    {A T : ℝ} (hA : 0 < A) :
    ∃ c > 0, ∀ {t : ℝ}, t ∈ Ioc 0 T → ∀ x y : EuclideanSpace ℝ (Fin d),
      ‖x - y‖ ≤ A * t ^ α⁻¹ → c * t ^ (-(d : ℝ) / α) ≤ p t x y := by
  have hα0 : 0 < α := hsys.admissible.alpha_pos
  have hα2 : α < 2 := hsys.admissible.alpha_lt_two
  let R_max : ℝ := A * T ^ α⁻¹
  let M_T : ℝ := (max 1 R_max) ^ (2 - α)
  have hMT_pos : 0 < M_T := Real.rpow_pos_of_pos (lt_of_lt_of_le zero_lt_one (le_max_left _ _)) _
  have hMT_ge1 : 1 ≤ M_T := Real.one_le_rpow (le_max_left _ _) (by linarith)
  let a : ℝ := (M_T * A ^ α)⁻¹
  let b : ℝ := (A ^ α)⁻¹
  have ha : 0 < a := inv_pos.mpr (mul_pos hMT_pos (Real.rpow_pos_of_pos hA _))
  obtain ⟨c₀, hc₀, hwin⟩ := exists_nearDiagonal_lower_window hsys (a := a) (b := b) ha
  refine ⟨c₀ * A ^ (-(d : ℝ)), by positivity, fun {t} ht x y hxy ↦ ?_⟩
  let R : ℝ := A * t ^ α⁻¹
  have hR : 0 < R := mul_pos hA (Real.rpow_pos_of_pos ht.1 _)
  have hR_le_max : R ≤ R_max :=
    mul_le_mul_of_nonneg_left (Real.rpow_le_rpow ht.1.le ht.2 (inv_nonneg.mpr hα0.le)) hA.le
  have hRα : R ^ α = A ^ α * t := by
    dsimp only [R]
    rw [Real.mul_rpow hA.le (Real.rpow_nonneg ht.1.le _), ← Real.rpow_mul ht.1.le,
      inv_mul_cancel₀ hα0.ne', Real.rpow_one]
  have hΦ_lo : A ^ α * t ≤ stableLikeScale β α R := by
    rw [← hRα]
    by_cases hR1 : R ≤ 1
    · rw [stableLikeScale_of_mem_Ioc β α ⟨hR, hR1⟩]
    · have hRgt : 1 < R := not_le.mp hR1
      rw [stableLikeScale_of_one_lt β α hRgt]
      by_cases hβ : β = 0
      · rw [hβ, stableLikeAsymptoticScale_zero_of_pos α hR]
      · rw [stableLikeAsymptoticScale_of_ne_zero_of_pos hβ α hR]
        exact Real.rpow_le_rpow_of_exponent_le hRgt.le hα2.le
  have hΦ_hi : stableLikeScale β α R ≤ M_T * (A ^ α * t) := by
    rw [← hRα]
    by_cases hR1 : R ≤ 1
    · rw [stableLikeScale_of_mem_Ioc β α ⟨hR, hR1⟩]
      exact le_mul_of_one_le_left (Real.rpow_nonneg hR.le α) hMT_ge1
    · have hRgt : 1 < R := not_le.mp hR1
      rw [stableLikeScale_of_one_lt β α hRgt]
      by_cases hβ : β = 0
      · rw [hβ, stableLikeAsymptoticScale_zero_of_pos α hR]
        exact le_mul_of_one_le_left (Real.rpow_nonneg hR.le α) hMT_ge1
      · rw [stableLikeAsymptoticScale_of_ne_zero_of_pos hβ α hR]
        have hR2 : R ^ (2 : ℝ) = R ^ (2 - α) * R ^ α := by
          rw [← Real.rpow_add hR]; congr 1; ring
        rw [hR2]
        refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hR.le α)
        exact Real.rpow_le_rpow hR.le (hR_le_max.trans (le_max_right _ _)) (by linarith)
  have hmem : t ∈ Icc (a * stableLikeScale β α R) (b * stableLikeScale β α R) := by
    constructor
    · dsimp only [a]
      rw [inv_mul_le_iff₀ (mul_pos hMT_pos (Real.rpow_pos_of_pos hA _))]
      linarith
    · dsimp only [b]
      rw [le_inv_mul_iff₀ (Real.rpow_pos_of_pos hA _)]
      exact hΦ_lo
  have hR_rpow : R ^ (-(d : ℝ)) = A ^ (-(d : ℝ)) * t ^ (-(d : ℝ) / α) := by
    dsimp only [R]
    rw [Real.mul_rpow hA.le (Real.rpow_nonneg ht.1.le _), ← Real.rpow_mul ht.1.le,
      show α⁻¹ * -(d : ℝ) = -(d : ℝ) / α by ring]
  have h1 := hwin hR t hmem x y hxy
  rw [hR_rpow] at h1
  linarith

/-- Large-time diffusive near-diagonal heat-kernel lower bound for $\beta \neq 0$:
for every $A > 0$ and $T > 0$, there exists $c > 0$ such that $c\,t^{-d/2} \le p(t, x, y)$
whenever $t \ge T$ and $\|x - y\| \le A\,\sqrt{t}$. -/
theorem exists_nearDiagonal_lower_largeTime (hsys : IsJumpHuntHeatKernel β α ψ κ p pD)
    (hβ : β ≠ 0) {A T : ℝ} (hA : 0 < A) (hT : 0 < T) :
    ∃ c > 0, ∀ {t : ℝ}, T ≤ t → ∀ x y : EuclideanSpace ℝ (Fin d),
      ‖x - y‖ ≤ A * Real.sqrt t → c * t ^ (-(d : ℝ) / 2) ≤ p t x y := by
  have hα0 : 0 < α := hsys.admissible.alpha_pos
  have hα2 : α < 2 := hsys.admissible.alpha_lt_two
  let R_min : ℝ := min 1 (A * Real.sqrt T)
  have hRmin_pos : 0 < R_min := lt_min zero_lt_one (mul_pos hA (Real.sqrt_pos.mpr hT))
  have hRmin_le1 : R_min ≤ 1 := min_le_left _ _
  let M_T : ℝ := R_min ^ (α - 2)
  have hMT_ge1 : 1 ≤ M_T := Real.one_le_rpow_of_pos_of_le_one_of_nonpos hRmin_pos hRmin_le1
    (by linarith)
  have hMT_pos : 0 < M_T := zero_lt_one.trans_le hMT_ge1
  let a : ℝ := (M_T * A ^ (2 : ℝ))⁻¹
  let b : ℝ := (A ^ (2 : ℝ))⁻¹
  have ha : 0 < a := inv_pos.mpr (mul_pos hMT_pos (Real.rpow_pos_of_pos hA _))
  obtain ⟨c₀, hc₀, hwin⟩ := exists_nearDiagonal_lower_window hsys (a := a) (b := b) ha
  refine ⟨c₀ * A ^ (-(d : ℝ)), by positivity, fun {t} ht x y hxy ↦ ?_⟩
  have ht0 : 0 < t := lt_of_lt_of_le hT ht
  let R : ℝ := A * Real.sqrt t
  have hR : 0 < R := mul_pos hA (Real.sqrt_pos.mpr ht0)
  have hR_ge : R_min ≤ R :=
    (min_le_right _ _).trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ht) hA.le)
  have hR2 : R ^ (2 : ℝ) = A ^ (2 : ℝ) * t := by
    dsimp only [R]
    rw [Real.mul_rpow hA.le (Real.sqrt_nonneg t), Real.rpow_two (Real.sqrt t),
      Real.sq_sqrt ht0.le]
  have hΦ_lo : A ^ (2 : ℝ) * t ≤ stableLikeScale β α R := by
    rw [← hR2]
    by_cases hR1 : R ≤ 1
    · rw [stableLikeScale_of_mem_Ioc β α ⟨hR, hR1⟩]
      exact Real.rpow_le_rpow_of_exponent_ge hR hR1 hα2.le
    · rw [stableLikeScale_of_one_lt β α (not_le.mp hR1),
        stableLikeAsymptoticScale_of_ne_zero_of_pos hβ α hR]
  have hΦ_hi : stableLikeScale β α R ≤ M_T * (A ^ (2 : ℝ) * t) := by
    rw [← hR2]
    by_cases hR1 : R ≤ 1
    · rw [stableLikeScale_of_mem_Ioc β α ⟨hR, hR1⟩]
      have hRα : R ^ α = R ^ (α - 2) * R ^ (2 : ℝ) := by
        rw [← Real.rpow_add hR]; congr 1; ring
      rw [hRα]
      refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hR.le _)
      exact Real.rpow_le_rpow_of_nonpos hRmin_pos hR_ge (by linarith)
    · rw [stableLikeScale_of_one_lt β α (not_le.mp hR1),
        stableLikeAsymptoticScale_of_ne_zero_of_pos hβ α hR]
      exact le_mul_of_one_le_left (Real.rpow_nonneg hR.le _) hMT_ge1
  have hmem : t ∈ Icc (a * stableLikeScale β α R) (b * stableLikeScale β α R) := by
    constructor
    · dsimp only [a]
      rw [inv_mul_le_iff₀ (mul_pos hMT_pos (Real.rpow_pos_of_pos hA _))]
      linarith
    · dsimp only [b]
      rw [le_inv_mul_iff₀ (Real.rpow_pos_of_pos hA _)]
      exact hΦ_lo
  have hR_rpow : R ^ (-(d : ℝ)) = A ^ (-(d : ℝ)) * t ^ (-(d : ℝ) / 2) := by
    dsimp only [R]
    rw [Real.sqrt_eq_rpow, Real.mul_rpow hA.le (Real.rpow_nonneg ht0.le _),
      ← Real.rpow_mul ht0.le, show (1 / 2 : ℝ) * -(d : ℝ) = -(d : ℝ) / 2 by ring]
  have h1 := hwin hR t hmem x y hxy
  rw [hR_rpow] at h1
  linarith

end NearDiagonalSpecializations

section SingleJumpAndChaining

variable {d : ℕ} {β : ℝ≥0∞} {α : ℝ} {ψ : ℝ → ℝ}
variable {κ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
variable {p : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
variable {pD : Set (EuclideanSpace ℝ (Fin d)) → ℝ →
  EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}

/-- **Sharp Single-Jump Off-Diagonal Lower Bound**: there exist $\kappa_J > 0$ and $c_J > 0$
such that for all $t > 0$ and all $x, y \in \mathbb{R}^d$ satisfying
$4\,\Phi_{\beta,\alpha}^{-1}(t / \kappa_J) \le \|x - y\|$,
$$c_J\,t\,j(\|x - y\|) \le p(t, x, y).$$
The inward-shift Ikeda–Watanabe geometry ensures that every jump from $U = B(x', \rho/4)$ to
$V' = B(y', \rho/8)$ has length strictly below $\|x - y\|$, yielding the exact unshifted profile
$j(\|x - y\|)$ even as $\|x - y\| \to 1^-$ in the finite-range regime $\beta = \infty$. -/
theorem exists_singleJump_lower (hsys : IsJumpHuntHeatKernel β α ψ κ p pD) :
    ∃ κ_J > 0, ∃ c_J > 0, ∀ {t : ℝ}, 0 < t → ∀ x y : EuclideanSpace ℝ (Fin d),
      4 * aronsonScaleInv β α (t / κ_J) ≤ ‖x - y‖ →
        c_J * t * stableLikeRadialProfile β d α ψ ‖x - y‖ ≤ p t x y := by
  have hα0 : 0 < α := hsys.admissible.alpha_pos
  have hα2 : α < 2 := hsys.admissible.alpha_lt_two
  have hp := hsys.killedFamily.isSymmetricSubMarkovDensity_ambient
  obtain ⟨κ₀, hκ₀, c_s, hcs, havg⟩ := hsys.exists_avg_ball_survival_lower
  obtain ⟨κ₁, hκ₁, htail⟩ := exists_tail_mass_le hsys (1 / 2 : ℝ) (by norm_num)
  obtain ⟨L₃, L₄, ρ_κ, hκ⟩ := hsys.admissible.hasEllipticHolderJumpCoeff
  have hL₃ : 0 < L₃ := hκ.L₃_pos
  let ω : ℝ := volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)
  have hω : 0 < ω := volume_real_unitBall_pos d
  let κ_J : ℝ := min ((3 / 16 : ℝ) * κ₀) ((3 / 64 : ℝ) * κ₁)
  have hκJ : 0 < κ_J := lt_min (by positivity) (by positivity)
  obtain ⟨c_nd, hc_nd, hnd⟩ := exists_nearDiagonal_lower_window hsys
    (a := κ_J / 3) (b := κ_J / 3) (by positivity)
  let θ_s : ℝ := c_s / (2 * (1 / 2 : ℝ) ^ d * ω)
  have hθs : 0 < θ_s := by dsimp only [θ_s]; positivity
  let c_J : ℝ := c_nd ^ (2 : ℕ) * (1 / 8 : ℝ) ^ d * (1 / 4 : ℝ) ^ d * ω *
    θ_s * L₃⁻¹ * (c_s / 12)
  refine ⟨κ_J, hκJ, c_J, by dsimp only [c_J]; positivity, fun {t} ht x y hdist ↦ ?_⟩
  let t' : ℝ := t / 3
  have ht'_pos : 0 < t' := by dsimp only [t']; positivity
  let ρ : ℝ := aronsonScaleInv β α (t / κ_J)
  have hρ_pos : 0 < ρ := aronsonScaleInv_pos β α (div_pos ht hκJ)
  have hΦρ : stableLikeScale β α ρ = t / κ_J :=
    aronsonScale_scaleInv β hα0 (div_pos ht hκJ)
  have ht'_eq : t' = (κ_J / 3) * stableLikeScale β α ρ := by
    rw [hΦρ]; dsimp only [t']; field_simp [hκJ.ne']
  have ht'_le_κ₀ : t' ≤ κ₀ * stableLikeScale β α (ρ / 4) := by
    have hsc := sq_mul_stableLikeScale_le β hα2
      (show (0 : ℝ) < 1 / 4 by norm_num) (by norm_num) hρ_pos
    rw [show (1 / 4 : ℝ) * ρ = ρ / 4 by ring] at hsc
    have hκ_le : κ_J ≤ (3 / 16 : ℝ) * κ₀ := min_le_left _ _
    calc t' = (κ_J / 3) * stableLikeScale β α ρ := ht'_eq
      _ ≤ ((1 / 16 : ℝ) * κ₀) * stableLikeScale β α ρ :=
          mul_le_mul_of_nonneg_right (by linarith) (stableLikeScale_pos β α hρ_pos).le
      _ = κ₀ * ((1 / 4 : ℝ) ^ (2 : ℕ) * stableLikeScale β α ρ) := by ring
      _ ≤ κ₀ * stableLikeScale β α (ρ / 4) := mul_le_mul_of_nonneg_left hsc hκ₀.le
  have ht'_le_κ₁ : t' ≤ κ₁ * stableLikeScale β α (ρ / 8) := by
    have hsc := sq_mul_stableLikeScale_le β hα2
      (show (0 : ℝ) < 1 / 8 by norm_num) (by norm_num) hρ_pos
    rw [show (1 / 8 : ℝ) * ρ = ρ / 8 by ring] at hsc
    have hκ_le : κ_J ≤ (3 / 64 : ℝ) * κ₁ := min_le_right _ _
    calc t' = (κ_J / 3) * stableLikeScale β α ρ := ht'_eq
      _ ≤ ((1 / 64 : ℝ) * κ₁) * stableLikeScale β α ρ :=
          mul_le_mul_of_nonneg_right (by linarith) (stableLikeScale_pos β α hρ_pos).le
      _ = κ₁ * ((1 / 8 : ℝ) ^ (2 : ℕ) * stableLikeScale β α ρ) := by ring
      _ ≤ κ₁ * stableLikeScale β α (ρ / 8) := mul_le_mul_of_nonneg_left hsc hκ₁.le
  let r : ℝ := ‖x - y‖
  have hr_ge : 4 * ρ ≤ r := hdist
  have hr_pos : 0 < r := lt_of_lt_of_le (by positivity) hr_ge
  let e : EuclideanSpace ℝ (Fin d) := r⁻¹ • (y - x)
  have he_norm : ‖e‖ = 1 := by
    dsimp only [e]
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr_pos.le), norm_sub_rev,
      inv_mul_cancel₀ hr_pos.ne']
  have hyx_eq : y - x = r • e := by
    dsimp only [e]; rw [smul_smul, mul_inv_cancel₀ hr_pos.ne', one_smul]
  let x' : EuclideanSpace ℝ (Fin d) := x + (ρ / 2) • e
  let y' : EuclideanSpace ℝ (Fin d) := y - (ρ / 2) • e
  have hxy'_norm : ‖x' - y'‖ = r - ρ := by
    have hsub : y' - x' = (r - ρ) • e := by
      dsimp only [x', y']
      calc (y - (ρ / 2) • e) - (x + (ρ / 2) • e)
          = (y - x) - (ρ / 2 + ρ / 2) • e := by rw [add_smul]; abel
        _ = r • e - ρ • e := by rw [hyx_eq, add_halves]
        _ = (r - ρ) • e := by rw [sub_smul]
    rw [norm_sub_rev, hsub, norm_smul, he_norm, mul_one,
      Real.norm_of_nonneg (by linarith)]
  let U : Set (EuclideanSpace ℝ (Fin d)) := Metric.ball x' (ρ / 4)
  let B_half : Set (EuclideanSpace ℝ (Fin d)) := Metric.ball x' (ρ / 8)
  let V' : Set (EuclideanSpace ℝ (Fin d)) := Metric.ball y' (ρ / 8)
  let V : Set (EuclideanSpace ℝ (Fin d)) := Metric.ball y' (ρ / 4)
  have hU_open : IsOpen U := Metric.isOpen_ball
  have hpU := hsys.killedFamily.isSymmetricSubMarkovDensity hU_open
  have hzw_bounds : ∀ z ∈ U, ∀ w ∈ V', (21 / 32 : ℝ) * r ≤ ‖z - w‖ ∧ ‖z - w‖ ≤ r := by
    intro z hz w hw
    rw [Metric.mem_ball, dist_eq_norm] at hz hw
    constructor
    · have htri : ‖x' - y'‖ ≤ ‖x' - z‖ + ‖z - w‖ + ‖w - y'‖ := by
        calc ‖x' - y'‖ = ‖(x' - z) + (z - w) + (w - y')‖ := by
              congr 1; abel
          _ ≤ ‖(x' - z) + (z - w)‖ + ‖w - y'‖ := norm_add_le _ _
          _ ≤ ‖x' - z‖ + ‖z - w‖ + ‖w - y'‖ := by linarith [norm_add_le (x' - z) (z - w)]
      rw [hxy'_norm, norm_sub_rev x' z] at htri
      linarith
    · calc ‖z - w‖ = ‖(z - x') + (x' - y') + (y' - w)‖ := by congr 1; abel
        _ ≤ ‖(z - x') + (x' - y')‖ + ‖y' - w‖ := norm_add_le _ _
        _ ≤ ‖z - x'‖ + ‖x' - y'‖ + ‖y' - w‖ := by linarith [norm_add_le (z - x') (x' - y')]
        _ = ‖z - x'‖ + (r - ρ) + ‖w - y'‖ := by rw [hxy'_norm, norm_sub_rev y' w]
        _ ≤ r := by linarith
  have hdisj : Disjoint U V' := Set.disjoint_left.mpr fun z hzU hzV' ↦ by
    have h1 := (hzw_bounds z hzU z hzV').1
    rw [sub_self, norm_zero] at h1
    linarith
  have hBhalf_m : MeasurableSet B_half := Metric.isOpen_ball.measurableSet
  have hBhalf_fin : volume B_half ≠ ⊤ := measure_ball_lt_top.ne
  have hBhalf_vol : volume.real B_half = (1 / 2 : ℝ) ^ d * (ρ / 4) ^ d * ω := by
    dsimp only [B_half, ω]
    rw [volume_real_ball_eq d x' (by positivity),
      show ρ / 8 = (1 / 2 : ℝ) * (ρ / 4) by ring, mul_pow]
  have hpU_prod : Measurable (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      pD U t' q.1 q.2) :=
    hpU.measurable.comp ((measurable_const (a := t')).prodMk measurable_id)
  have hsurv_m : Measurable (fun z ↦ survivalProb (pD U) U t' z volume) := by
    have hsm : StronglyMeasurable (fun z ↦ ∫ w in U, pD U t' z w) :=
      hpU_prod.stronglyMeasurable.integral_prod_right' (ν := volume.restrict U)
    simpa only [survivalProb_apply] using hsm.measurable
  have hsurv_int : IntegrableOn (fun z ↦ survivalProb (pD U) U t' z volume) B_half volume :=
    (integrableOn_const (C := (1 : ℝ)) hBhalf_fin).mono' hsurv_m.aestronglyMeasurable
      (ae_of_all _ fun z ↦ by
        rw [Real.norm_of_nonneg (hpU.survivalProb_nonneg ht'_pos z)]
        exact hpU.survivalProb_le_one ht'_pos z)
  let G : Set (EuclideanSpace ℝ (Fin d)) :=
    {z ∈ B_half | θ_s ≤ survivalProb (pD U) U t' z volume}
  have hG_sub : G ⊆ B_half := fun _ hz ↦ hz.1
  have hG_m : MeasurableSet G := hBhalf_m.inter (measurableSet_le measurable_const hsurv_m)
  have hG_fin : volume G ≠ ⊤ := ne_top_of_le_ne_top hBhalf_fin (measure_mono hG_sub)
  have hdiff_fin : volume (B_half \ G) ≠ ⊤ :=
    ne_top_of_le_ne_top hBhalf_fin (measure_mono sdiff_subset)
  have hG_vol : (c_s / 2) * (ρ / 4) ^ d ≤ volume.real G := by
    have havg_rho : c_s * (ρ / 4) ^ d ≤ ∫ z in B_half, survivalProb (pD U) U t' z volume := by
      have h1 := havg x' (show 0 < ρ / 4 by positivity) t' ⟨ht'_pos, ht'_le_κ₀⟩
      simpa only [show (ρ / 4) / 2 = ρ / 8 by ring] using h1
    have hsplit : ∫ z in B_half, survivalProb (pD U) U t' z volume =
        (∫ z in G, survivalProb (pD U) U t' z volume) +
          ∫ z in B_half \ G, survivalProb (pD U) U t' z volume := by
      conv_lhs => rw [(union_sdiff_cancel hG_sub).symm]
      exact setIntegral_union disjoint_sdiff_self_right (hBhalf_m.diff hG_m)
        (hsurv_int.mono_set hG_sub) (hsurv_int.mono_set sdiff_subset)
    have hG_ub : ∫ z in G, survivalProb (pD U) U t' z volume ≤ volume.real G := by
      calc ∫ z in G, survivalProb (pD U) U t' z volume
          ≤ ∫ _ in G, (1 : ℝ) :=
            setIntegral_mono_on (hsurv_int.mono_set hG_sub) (integrableOn_const hG_fin) hG_m
              fun z _ ↦ hpU.survivalProb_le_one ht'_pos z
        _ = volume.real G := by rw [setIntegral_const, smul_eq_mul, mul_one]
    have hcomp_ub : ∫ z in B_half \ G, survivalProb (pD U) U t' z volume ≤
        (c_s / 2) * (ρ / 4) ^ d := by
      have hvol_le : volume.real (B_half \ G) ≤ volume.real B_half :=
        measureReal_mono sdiff_subset hBhalf_fin
      calc ∫ z in B_half \ G, survivalProb (pD U) U t' z volume
          ≤ ∫ _ in B_half \ G, θ_s :=
            setIntegral_mono_on (hsurv_int.mono_set sdiff_subset) (integrableOn_const hdiff_fin)
              (hBhalf_m.diff hG_m) fun z hz ↦ by
                have hnot : ¬ (θ_s ≤ survivalProb (pD U) U t' z volume) :=
                  fun hle ↦ hz.2 ⟨hz.1, hle⟩
                linarith
        _ = θ_s * volume.real (B_half \ G) := by rw [setIntegral_const, smul_eq_mul, mul_comm]
        _ ≤ θ_s * volume.real B_half := mul_le_mul_of_nonneg_left hvol_le hθs.le
        _ = (c_s / 2) * (ρ / 4) ^ d := by
            rw [hBhalf_vol]; dsimp only [θ_s]
            have h2d : (1 / 2 : ℝ) ^ d ≠ 0 := by positivity
            field_simp [h2d, hω.ne']
    linarith
  have hnd_mem : t' ∈ Icc ((κ_J / 3) * stableLikeScale β α ρ)
      ((κ_J / 3) * stableLikeScale β α ρ) := ⟨ht'_eq.ge, ht'_eq.le⟩
  have hpxz_lb : ∀ z ∈ G, c_nd * ρ ^ (-(d : ℝ)) ≤ p t' x z := fun z hz ↦ by
    have hzB : z ∈ B_half := hG_sub hz
    rw [Metric.mem_ball, dist_eq_norm] at hzB
    have hxz : ‖x - z‖ ≤ ρ := by
      calc ‖x - z‖ = ‖(x - x') + (x' - z)‖ := by rw [sub_add_sub_cancel]
        _ ≤ ‖x - x'‖ + ‖x' - z‖ := norm_add_le _ _
        _ = ρ / 2 + ‖z - x'‖ := by
            rw [norm_sub_rev x x', norm_sub_rev x' z]
            dsimp only [x']
            rw [add_sub_cancel_left, norm_smul, he_norm, mul_one,
              Real.norm_of_nonneg (by positivity)]
        _ ≤ ρ := by linarith
    exact hnd hρ_pos t' hnd_mem x z hxz
  have hpwy_lb : ∀ w ∈ V, c_nd * ρ ^ (-(d : ℝ)) ≤ p t' w y := fun w hw ↦ by
    rw [Metric.mem_ball, dist_eq_norm] at hw
    have hwy : ‖w - y‖ ≤ ρ := by
      calc ‖w - y‖ = ‖(w - y') + (y' - y)‖ := by rw [sub_add_sub_cancel]
        _ ≤ ‖w - y'‖ + ‖y' - y‖ := norm_add_le _ _
        _ = ‖w - y'‖ + ρ / 2 := by
            dsimp only [y']
            rw [sub_sub_cancel_left, norm_neg, norm_smul, he_norm, mul_one,
              Real.norm_of_nonneg (by positivity)]
        _ ≤ ρ := by linarith
    exact hnd hρ_pos t' hnd_mem w y hwy
  let c_mid : ℝ := c_nd * (1 / 8 : ℝ) ^ d * ω * t' * θ_s *
    (L₃⁻¹ * stableLikeRadialProfile β d α ψ r) * (1 / 2 : ℝ)
  have hmid_lb : ∀ z ∈ G, c_mid ≤ p (t' + t') z y := fun z hz ↦ by
    have hzU : z ∈ U := Metric.ball_subset_ball (by linarith) (hG_sub hz)
    have htrans_V : t' * θ_s * (L₃⁻¹ * stableLikeRadialProfile β d α ψ r) * (1 / 2 : ℝ) *
        volume.real V' ≤ transitionProb p t' z V volume := by
      have hiw := hsys.ikedaWatanabe_lower_of_const_bounds isOpen_univ hU_open (subset_univ U)
        Metric.isOpen_ball.measurableSet Metric.isOpen_ball.measurableSet
        (Metric.ball_subset_ball (by linarith)) (subset_univ V) hdisj measure_ball_lt_top.ne
        ht'_pos hzU hθs.le
        (mul_nonneg (inv_nonneg.mpr hL₃.le)
          (stableLikeRadialProfile_nonneg d α hsys.admissible.hasTemperingProfile r))
        (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (M_J := L₃ * stableLikeRadialProfile β d α ψ ((21 / 32 : ℝ) * r))
        (fun u hu w hw ↦ by
          obtain ⟨hge, hle⟩ := hzw_bounds u hu w hw
          have huw_pos : 0 < ‖u - w‖ := lt_of_lt_of_le (by positivity) hge
          obtain ⟨hJb_lo, hJb_hi⟩ := stableLikeJumpKernel_bounds
            hsys.admissible.hasTemperingProfile hκ u w
          have hanti := stableLikeRadialProfile_antitoneOn d hα0.le
            hsys.admissible.hasTemperingProfile
          exact ⟨(mul_le_mul_of_nonneg_left (hanti huw_pos hr_pos hle)
              (inv_nonneg.mpr hL₃.le)).trans hJb_lo,
            hJb_hi.trans (mul_le_mul_of_nonneg_left
              (hanti (mul_pos (by norm_num) hr_pos) huw_pos hge) hL₃.le)⟩)
        (fun s hs ↦ hz.2.trans (hpU.survivalProb_antitone_time hs.1 hs.2.le z))
        (fun s hs w hw ↦ by
          rw [hsys.killedFamily.pD_univ]
          have hts_pos : 0 < t' - s := sub_pos.mpr hs.2
          have hts_le : t' - s ≤ κ₁ * stableLikeScale β α (ρ / 8) := by linarith [hs.1]
          have htl := htail (show 0 < ρ / 8 by positivity) (t' - s) ⟨hts_pos, hts_le⟩ w
          have hp_w_int : Integrable (p (t' - s) w) volume := by
            simpa only [IntegrableOn, Measure.restrict_univ] using hp.integrableOn hts_pos w
          have hcons : ∫ u, p (t' - s) w u = 1 := by
            simpa only [survivalProb_apply, setIntegral_univ] using
              hsys.killedFamily.conservative hts_pos w
          have hsplit := integral_add_compl
            (Metric.isOpen_ball (x := w) (ε := ρ / 8)).measurableSet hp_w_int
          rw [hcons] at hsplit
          rw [transitionProb_apply] at htl ⊢
          have hB_sub_V : Metric.ball w (ρ / 8) ⊆ V := fun u hu ↦ by
            rw [Metric.mem_ball, dist_eq_norm] at hu hw ⊢
            calc ‖u - y'‖ = ‖(u - w) + (w - y')‖ := by rw [sub_add_sub_cancel]
              _ ≤ ‖u - w‖ + ‖w - y'‖ := norm_add_le _ _
              _ < ρ / 4 := by linarith
          have hmono : ∫ u in Metric.ball w (ρ / 8), p (t' - s) w u ≤
              ∫ u in V, p (t' - s) w u :=
            setIntegral_mono_set hp_w_int.integrableOn
              (ae_of_all _ fun u ↦ hp.nonneg hts_pos w u) (Eventually.of_forall hB_sub_V)
          linarith)
      simpa only [hsys.killedFamily.pD_univ] using hiw
    have hck1 : ∫ w in V, p t' z w * p t' w y ≤ p (t' + t') z y := by
      rw [hp.chapmanKolmogorov ht'_pos ht'_pos z y]
      exact setIntegral_mono_set (hp.integrableOn_mul ht'_pos ht'_pos z y)
        (ae_of_all _ fun w ↦ mul_nonneg (hp.nonneg ht'_pos z w) (hp.nonneg ht'_pos w y))
        (Eventually.of_forall (subset_univ V))
    have hV_lb : c_nd * ρ ^ (-(d : ℝ)) * transitionProb p t' z V volume ≤
        ∫ w in V, p t' z w * p t' w y := by
      rw [transitionProb_apply, ← integral_const_mul]
      refine setIntegral_mono_on
        ((hp.integrableOn ht'_pos z).mono_set (subset_univ V) |>.const_mul _)
        ((hp.integrableOn_mul ht'_pos ht'_pos z y).mono_set (subset_univ V))
        Metric.isOpen_ball.measurableSet fun w hw ↦ ?_
      calc c_nd * ρ ^ (-(d : ℝ)) * p t' z w
          = p t' z w * (c_nd * ρ ^ (-(d : ℝ))) := by ring
        _ ≤ p t' z w * p t' w y := mul_le_mul_of_nonneg_left (hpwy_lb w hw) (hp.nonneg ht'_pos z w)
    have hV'_vol : volume.real V' = (ρ / 8) ^ d * ω :=
      volume_real_ball_eq d y' (by positivity)
    have hρ_cancel : ρ ^ (-(d : ℝ)) * (ρ / 8) ^ d = (1 / 8 : ℝ) ^ d := by
      rw [show ρ / 8 = (1 / 8 : ℝ) * ρ by ring, mul_pow, ← mul_assoc,
        mul_comm (ρ ^ (-(d : ℝ))), mul_assoc, ← Real.rpow_natCast ρ d,
        ← Real.rpow_add hρ_pos, neg_add_cancel, Real.rpow_zero, mul_one]
    calc c_mid
        = c_nd * ρ ^ (-(d : ℝ)) * (t' * θ_s * (L₃⁻¹ * stableLikeRadialProfile β d α ψ r) *
            (1 / 2 : ℝ) * ((ρ / 8) ^ d * ω)) := by
          dsimp only [c_mid]
          rw [← hρ_cancel]; ring
      _ = c_nd * ρ ^ (-(d : ℝ)) * (t' * θ_s * (L₃⁻¹ * stableLikeRadialProfile β d α ψ r) *
            (1 / 2 : ℝ) * volume.real V') := by rw [hV'_vol]
      _ ≤ c_nd * ρ ^ (-(d : ℝ)) * transitionProb p t' z V volume :=
          mul_le_mul_of_nonneg_left htrans_V (by positivity)
      _ ≤ ∫ w in V, p t' z w * p t' w y := hV_lb
      _ ≤ p (t' + t') z y := hck1
  have hck2 : ∫ z in G, p t' x z * p (t' + t') z y ≤ p t x y := by
    have ht_eq : t' + (t' + t') = t := by dsimp only [t']; ring
    rw [← ht_eq, hp.chapmanKolmogorov ht'_pos (add_pos ht'_pos ht'_pos) x y]
    exact setIntegral_mono_set (hp.integrableOn_mul ht'_pos (add_pos ht'_pos ht'_pos) x y)
      (ae_of_all _ fun z ↦ mul_nonneg (hp.nonneg ht'_pos x z)
        (hp.nonneg (add_pos ht'_pos ht'_pos) z y))
      (Eventually.of_forall (subset_univ G))
  have hc_mid_nn : 0 ≤ c_mid := by
    dsimp only [c_mid]
    have hj := stableLikeRadialProfile_nonneg d α hsys.admissible.hasTemperingProfile r
    positivity
  have hG_lb : volume.real G * (c_nd * ρ ^ (-(d : ℝ)) * c_mid) ≤
      ∫ z in G, p t' x z * p (t' + t') z y := by
    calc volume.real G * (c_nd * ρ ^ (-(d : ℝ)) * c_mid)
        = ∫ _ in G, (c_nd * ρ ^ (-(d : ℝ)) * c_mid) := by rw [setIntegral_const, smul_eq_mul]
      _ ≤ ∫ z in G, p t' x z * p (t' + t') z y :=
          setIntegral_mono_on (integrableOn_const hG_fin)
            ((hp.integrableOn_mul ht'_pos (add_pos ht'_pos ht'_pos) x y).mono_set (subset_univ G))
            hG_m fun z hz ↦ mul_le_mul (hpxz_lb z hz) (hmid_lb z hz) hc_mid_nn
              (hp.nonneg ht'_pos x z)
  have hρ_cancel4 : ρ ^ (-(d : ℝ)) * (ρ / 4) ^ d = (1 / 4 : ℝ) ^ d := by
    rw [show ρ / 4 = (1 / 4 : ℝ) * ρ by ring, mul_pow, ← mul_assoc,
      mul_comm (ρ ^ (-(d : ℝ))), mul_assoc, ← Real.rpow_natCast ρ d,
      ← Real.rpow_add hρ_pos, neg_add_cancel, Real.rpow_zero, mul_one]
  calc c_J * t * stableLikeRadialProfile β d α ψ r
      = ((c_s / 2) * (ρ / 4) ^ d) * (c_nd * ρ ^ (-(d : ℝ)) * c_mid) := by
        dsimp only [c_J, c_mid, t']
        rw [← hρ_cancel4]; ring
    _ ≤ volume.real G * (c_nd * ρ ^ (-(d : ℝ)) * c_mid) :=
        mul_le_mul_of_nonneg_right hG_vol (by positivity)
    _ ≤ ∫ z in G, p t' x z * p (t' + t') z y := hG_lb
    _ ≤ p t x y := hck2

/-- **$N$-Step Straight-Line Chapman–Kolmogorov Ball Chaining**: if $1 \le N$, $t > 0$,
$\delta > 0$, $c_{\mathrm{step}} \ge 0$, and $p(t/N, u, v) \ge c_{\mathrm{step}}$ whenever
$\|u - v\| \le \|x - y\| / N + 2\,\delta$, then
$$c_{\mathrm{step}}^N\,|B(0, \delta)|^{N - 1} \le p(t, x, y).$$ -/
theorem chapmanKolmogorov_ball_chain (hsys : IsJumpHuntHeatKernel β α ψ κ p pD)
    {N : ℕ} (hN : 1 ≤ N) {t δ c_step : ℝ} (ht : 0 < t) (hδ : 0 < δ) (hc : 0 ≤ c_step)
    {x y : EuclideanSpace ℝ (Fin d)}
    (hstep : ∀ u v : EuclideanSpace ℝ (Fin d),
      ‖u - v‖ ≤ ‖x - y‖ / (N : ℝ) + 2 * δ → c_step ≤ p (t / (N : ℝ)) u v) :
    c_step ^ N * (volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) δ)) ^ (N - 1) ≤
      p t x y := by
  have hp := hsys.killedFamily.isSymmetricSubMarkovDensity_ambient
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  let τ : ℝ := t / (N : ℝ)
  have hτ_pos : 0 < τ := div_pos ht hN_pos
  let vol : ℝ := volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) δ)
  have hvol_nn : 0 ≤ vol := ENNReal.toReal_nonneg
  let w : ℕ → EuclideanSpace ℝ (Fin d) := fun k ↦ x + ((k : ℝ) / (N : ℝ)) • (y - x)
  have hdist_w : ∀ k : ℕ, ‖w k - w (k + 1)‖ = ‖x - y‖ / (N : ℝ) := fun k ↦ by
    dsimp only [w]
    have hsub : (x + ((k : ℝ) / (N : ℝ)) • (y - x)) -
        (x + (((k + 1 : ℕ) : ℝ) / (N : ℝ)) • (y - x)) = -((N : ℝ)⁻¹ • (y - x)) := by
      push_cast
      rw [add_div, add_smul, one_div]
      abel
    rw [hsub, norm_neg, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hN_pos.le),
      norm_sub_rev, div_eq_inv_mul]
  have hind : ∀ k : ℕ, 1 ≤ k → k ≤ N → ∀ z : EuclideanSpace ℝ (Fin d),
      ‖z - w k‖ ≤ δ → c_step ^ k * vol ^ (k - 1) ≤ p ((k : ℝ) * τ) x z := by
    intro k hk
    induction k with
    | zero => exact (Nat.not_succ_le_zero 0 hk).elim
    | succ m ih =>
      intro hmN z hz
      cases m with
      | zero =>
        simp only [zero_add, Nat.cast_one, one_mul, pow_one, Nat.sub_self, pow_zero, mul_one]
        have hxz : ‖x - z‖ ≤ ‖x - y‖ / (N : ℝ) + 2 * δ := by
          have hw0 : w 0 = x := by dsimp only [w]; simp
          calc ‖x - z‖ = ‖(w 0 - w 1) + (w 1 - z)‖ := by rw [hw0, sub_add_sub_cancel]
            _ ≤ ‖w 0 - w 1‖ + ‖w 1 - z‖ := norm_add_le _ _
            _ = ‖x - y‖ / (N : ℝ) + ‖z - w 1‖ := by rw [hdist_w 0, norm_sub_rev (w 1) z]
            _ ≤ ‖x - y‖ / (N : ℝ) + 2 * δ := by linarith
        exact hstep x z hxz
      | succ k' =>
        have hk1 : 1 ≤ k' + 1 := Nat.succ_le_succ (Nat.zero_le k')
        have hkN : k' + 1 ≤ N := Nat.le_of_succ_le hmN
        have hkt_pos : 0 < ((k' + 1 : ℕ) : ℝ) * τ := mul_pos (Nat.cast_pos.mpr hk1) hτ_pos
        have htime : (((k' + 1 + 1 : ℕ) : ℝ) * τ) = ((k' + 1 : ℕ) : ℝ) * τ + τ := by
          push_cast; ring
        let B : Set (EuclideanSpace ℝ (Fin d)) := Metric.ball (w (k' + 1)) δ
        have hB_vol : volume.real B = vol := by
          dsimp only [B, vol]
          rw [volume_real_ball_eq d (w (k' + 1)) hδ, volume_real_ball_eq d 0 hδ]
        have hck : ∫ u in B, p (((k' + 1 : ℕ) : ℝ) * τ) x u * p τ u z ≤
            p (((k' + 1 + 1 : ℕ) : ℝ) * τ) x z := by
          rw [htime, hp.chapmanKolmogorov hkt_pos hτ_pos x z]
          exact setIntegral_mono_set (hp.integrableOn_mul hkt_pos hτ_pos x z)
            (ae_of_all _ fun u ↦ mul_nonneg (hp.nonneg hkt_pos x u) (hp.nonneg hτ_pos u z))
            (Eventually.of_forall (subset_univ B))
        have hB_lb : vol * (c_step ^ (k' + 1) * vol ^ k' * c_step) ≤
            ∫ u in B, p (((k' + 1 : ℕ) : ℝ) * τ) x u * p τ u z := by
          calc vol * (c_step ^ (k' + 1) * vol ^ k' * c_step)
              = volume.real B * (c_step ^ (k' + 1) * vol ^ k' * c_step) := by rw [hB_vol]
            _ = ∫ _ in B, (c_step ^ (k' + 1) * vol ^ k' * c_step) := by
                rw [setIntegral_const, smul_eq_mul]
            _ ≤ ∫ u in B, p (((k' + 1 : ℕ) : ℝ) * τ) x u * p τ u z :=
                setIntegral_mono_on (integrableOn_const measure_ball_lt_top.ne)
                  ((hp.integrableOn_mul hkt_pos hτ_pos x z).mono_set (subset_univ B))
                  Metric.isOpen_ball.measurableSet fun u hu ↦ by
                    rw [Metric.mem_ball, dist_eq_norm] at hu
                    have h1 : c_step ^ (k' + 1) * vol ^ k' ≤ p (((k' + 1 : ℕ) : ℝ) * τ) x u :=
                      ih hk1 hkN u hu.le
                    have huz : ‖u - z‖ ≤ ‖x - y‖ / (N : ℝ) + 2 * δ := by
                      have htri := norm_add_le (u - w (k' + 1)) (w (k' + 1) - w (k' + 2))
                      calc ‖u - z‖
                          = ‖(u - w (k' + 1)) + (w (k' + 1) - w (k' + 2)) +
                              (w (k' + 2) - z)‖ := by congr 1; abel
                        _ ≤ ‖(u - w (k' + 1)) + (w (k' + 1) - w (k' + 2))‖ +
                              ‖w (k' + 2) - z‖ := norm_add_le _ _
                        _ ≤ ‖u - w (k' + 1)‖ + ‖w (k' + 1) - w (k' + 2)‖ +
                              ‖w (k' + 2) - z‖ := by linarith
                        _ = ‖u - w (k' + 1)‖ + ‖x - y‖ / (N : ℝ) + ‖z - w (k' + 2)‖ := by
                              rw [hdist_w (k' + 1), norm_sub_rev (w (k' + 2)) z]
                        _ ≤ ‖x - y‖ / (N : ℝ) + 2 * δ := by linarith
                    have h2 : c_step ≤ p τ u z := hstep u z huz
                    exact mul_le_mul h1 h2 hc (hp.nonneg hkt_pos x u)
        have hpow_eq : c_step ^ (k' + 1 + 1) * vol ^ (k' + 1) =
            vol * (c_step ^ (k' + 1) * vol ^ k' * c_step) := by
          rw [pow_succ, pow_succ]; ring
        simpa only [Nat.add_sub_cancel, hpow_eq] using hB_lb.trans hck
  have hwN : w N = y := by
    dsimp only [w]; rw [div_self hN_pos.ne', one_smul, add_sub_cancel]
  have hres := hind N hN le_rfl y (by rw [hwN, sub_self, norm_zero]; exact hδ.le)
  have hNt : (N : ℝ) * τ = t := mul_div_cancel₀ t hN_pos.ne'
  rwa [hNt] at hres

/-- **Large-Time Gaussian Chaining Lower Bound** ($\beta \neq 0$): for every $T > 0$, there exist
$c_G > 0$ and $C_G \ge 1$ such that for all $t \ge T$ and all $x, y \in \mathbb{R}^d$ with
$\|x - y\| \le t$,
$$c_G\,t^{-d/2}\,\exp(-C_G\,\|x - y\|^2 / t) \le p(t, x, y).$$ -/
theorem gaussian_chaining_lower (hsys : IsJumpHuntHeatKernel β α ψ κ p pD)
    (hβ : β ≠ 0) {T : ℝ} (hT : 0 < T) :
    ∃ c_G > 0, ∃ C_G ≥ 1, ∀ {t : ℝ}, T ≤ t → ∀ x y : EuclideanSpace ℝ (Fin d),
      ‖x - y‖ ≤ t →
        c_G * t ^ (-(d : ℝ) / 2) * Real.exp (-C_G * (‖x - y‖ ^ (2 : ℕ) / t)) ≤ p t x y := by
  let ω : ℝ := volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)
  have hω : 0 < ω := volume_real_unitBall_pos d
  obtain ⟨c_nd, hc_nd, hnd_T⟩ := exists_nearDiagonal_lower_largeTime hsys hβ
    (A := 1) (T := T) zero_lt_one hT
  obtain ⟨c₀, hc₀, hnd_step⟩ := exists_nearDiagonal_lower_largeTime hsys hβ
    (A := 2) (T := 1 / 3) (by norm_num) (by norm_num)
  let q : ℝ := min (c₀ * (1 / 2 : ℝ) ^ d * ω) 1
  have hq_pos : 0 < q := lt_min (by positivity) zero_lt_one
  have hq_le1 : q ≤ 1 := min_le_right _ _
  let c_G : ℝ := min c_nd c₀
  let C_G : ℝ := max (-3 * Real.log q) 1
  refine ⟨c_G, lt_min hc_nd hc₀, C_G, le_max_right _ _, fun {t} ht x y hrt ↦ ?_⟩
  have ht0 : 0 < t := lt_of_lt_of_le hT ht
  let r : ℝ := ‖x - y‖
  by_cases hnear : r ≤ Real.sqrt t
  · have h1 : c_nd * t ^ (-(d : ℝ) / 2) ≤ p t x y :=
      hnd_T ht x y (by simpa only [one_mul] using hnear)
    have hexp_le1 : Real.exp (-C_G * (r ^ (2 : ℕ) / t)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
        (neg_nonpos.mpr (zero_le_one.trans (le_max_right _ _))) (by positivity))
    calc c_G * t ^ (-(d : ℝ) / 2) * Real.exp (-C_G * (r ^ (2 : ℕ) / t))
        ≤ c_nd * t ^ (-(d : ℝ) / 2) * 1 :=
          mul_le_mul (mul_le_mul_of_nonneg_right (min_le_left _ _) (Real.rpow_nonneg ht0.le _))
            hexp_le1 (Real.exp_nonneg _) (by positivity)
      _ = c_nd * t ^ (-(d : ℝ) / 2) := mul_one _
      _ ≤ p t x y := h1
  · have hr_gt : Real.sqrt t < r := not_le.mp hnear
    have hratio_gt1 : 1 < r ^ (2 : ℕ) / t := by
      rw [one_lt_div ht0]
      have hsq : Real.sqrt t ^ (2 : ℕ) < r ^ (2 : ℕ) :=
        pow_lt_pow_left₀ hr_gt (Real.sqrt_nonneg t) (by norm_num)
      rwa [Real.sq_sqrt ht0.le] at hsq
    let N : ℕ := Nat.ceil (r ^ (2 : ℕ) / t) + 1
    have hN_ge1 : 1 ≤ N := Nat.succ_le_succ (Nat.zero_le _)
    have hN_ge : r ^ (2 : ℕ) / t ≤ (N : ℝ) :=
      (Nat.le_ceil _).trans (by dsimp only [N]; push_cast; linarith)
    have hN_le : (N : ℝ) ≤ 3 * (r ^ (2 : ℕ) / t) := by
      have hceil : (Nat.ceil (r ^ (2 : ℕ) / t) : ℝ) < r ^ (2 : ℕ) / t + 1 :=
        Nat.ceil_lt_add_one (by positivity)
      dsimp only [N]; push_cast; linarith
    have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN_ge1
    let τ : ℝ := t / (N : ℝ)
    have hτ_pos : 0 < τ := div_pos ht0 hN_pos
    have hτ_ge : (1 / 3 : ℝ) ≤ τ := by
      have hrt2 : r ^ (2 : ℕ) / t ≤ t := by
        rw [div_le_iff₀ ht0, sq]
        exact mul_le_mul hrt hrt (norm_nonneg _) ht0.le
      dsimp only [τ]
      rw [le_div_iff₀ hN_pos]
      linarith
    let δ : ℝ := (1 / 2 : ℝ) * Real.sqrt τ
    have hδ_pos : 0 < δ := by dsimp only [δ]; positivity
    have hrN_le : r / (N : ℝ) ≤ Real.sqrt τ := by
      rw [← Real.sqrt_sq (div_nonneg (norm_nonneg _) hN_pos.le)]
      refine Real.sqrt_le_sqrt ?_
      rw [div_pow]
      dsimp only [τ]
      rw [div_le_div_iff₀ (pow_pos hN_pos 2) hN_pos]
      have h1 : r ^ (2 : ℕ) ≤ (N : ℝ) * t := (div_le_iff₀ ht0).mp hN_ge
      have h2 := mul_le_mul_of_nonneg_right h1 hN_pos.le
      linarith
    have hstep : ∀ u v : EuclideanSpace ℝ (Fin d),
        ‖u - v‖ ≤ r / (N : ℝ) + 2 * δ → c₀ * τ ^ (-(d : ℝ) / 2) ≤ p τ u v := fun u v huv ↦ by
      refine hnd_step hτ_ge u v ?_
      dsimp only [δ] at huv; linarith
    have hchain := chapmanKolmogorov_ball_chain hsys hN_ge1 ht0 hδ_pos (by positivity) hstep
    have hvol_eq : volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) δ) =
        (1 / 2 : ℝ) ^ d * ω * τ ^ ((d : ℝ) / 2) := by
      rw [volume_real_ball_eq d 0 hδ_pos]
      dsimp only [δ, ω]
      rw [mul_pow, ← Real.rpow_natCast (Real.sqrt τ) d, Real.sqrt_eq_rpow,
        ← Real.rpow_mul hτ_pos.le, show (1 / 2 : ℝ) * (d : ℝ) = (d : ℝ) / 2 by ring]
      ring
    have hprod_eq : (c₀ * τ ^ (-(d : ℝ) / 2)) ^ N *
        (volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) δ)) ^ (N - 1) =
        c₀ * (c₀ * (1 / 2 : ℝ) ^ d * ω) ^ (N - 1) * τ ^ (-(d : ℝ) / 2) := by
      rw [hvol_eq]
      have hsplit : (c₀ * τ ^ (-(d : ℝ) / 2)) ^ N =
          (c₀ * τ ^ (-(d : ℝ) / 2)) ^ (N - 1) * (c₀ * τ ^ (-(d : ℝ) / 2)) := by
        rw [← pow_succ, Nat.sub_add_cancel hN_ge1]
      rw [hsplit, mul_pow, mul_pow, ← Real.rpow_mul_natCast hτ_pos.le,
        ← Real.rpow_mul_natCast hτ_pos.le]
      have hτ_cancel : τ ^ (-(d : ℝ) / 2 * ↑(N - 1)) * τ ^ ((d : ℝ) / 2 * ↑(N - 1)) = 1 := by
        rw [← Real.rpow_add hτ_pos,
          show -(d : ℝ) / 2 * ↑(N - 1) + (d : ℝ) / 2 * ↑(N - 1) = 0 by ring, Real.rpow_zero]
      calc c₀ ^ (N - 1) * τ ^ (-(d : ℝ) / 2 * ↑(N - 1)) * (c₀ * τ ^ (-(d : ℝ) / 2)) *
            (((1 / 2 : ℝ) ^ d * ω) ^ (N - 1) * τ ^ ((d : ℝ) / 2 * ↑(N - 1)))
          = c₀ * (c₀ ^ (N - 1) * ((1 / 2 : ℝ) ^ d * ω) ^ (N - 1)) *
              (τ ^ (-(d : ℝ) / 2 * ↑(N - 1)) * τ ^ ((d : ℝ) / 2 * ↑(N - 1))) *
              τ ^ (-(d : ℝ) / 2) := by ring
        _ = c₀ * (c₀ * (1 / 2 : ℝ) ^ d * ω) ^ (N - 1) * τ ^ (-(d : ℝ) / 2) := by
            rw [hτ_cancel, mul_one, ← mul_pow]; ring
    have hτ_rpow : t ^ (-(d : ℝ) / 2) ≤ τ ^ (-(d : ℝ) / 2) := by
      dsimp only [τ]
      rw [Real.div_rpow ht0.le hN_pos.le,
        show t ^ (-(d : ℝ) / 2) / (N : ℝ) ^ (-(d : ℝ) / 2) =
          t ^ (-(d : ℝ) / 2) * ((N : ℝ) ^ (-(d : ℝ) / 2))⁻¹ from div_eq_mul_inv _ _,
        ← Real.rpow_neg hN_pos.le, show -(-(d : ℝ) / 2) = (d : ℝ) / 2 by ring]
      have hN_rpow : 1 ≤ (N : ℝ) ^ ((d : ℝ) / 2) :=
        Real.one_le_rpow (by exact_mod_cast hN_ge1) (by positivity)
      exact le_mul_of_one_le_right (Real.rpow_nonneg ht0.le _) hN_rpow
    have hq_exp : Real.exp (-C_G * (r ^ (2 : ℕ) / t)) ≤ (c₀ * (1 / 2 : ℝ) ^ d * ω) ^ (N - 1) := by
      have hlogq : Real.log q ≤ 0 := Real.log_nonpos hq_pos.le hq_le1
      have h1 : Real.exp (-C_G * (r ^ (2 : ℕ) / t)) ≤ Real.exp ((N : ℝ) * Real.log q) := by
        refine Real.exp_le_exp.mpr ?_
        have hCG : -3 * Real.log q ≤ C_G := le_max_left _ _
        have h2 : -C_G * (r ^ (2 : ℕ) / t) ≤ (3 * Real.log q) * (r ^ (2 : ℕ) / t) :=
          mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        have h3 : (3 * (r ^ (2 : ℕ) / t)) * Real.log q ≤ (N : ℝ) * Real.log q :=
          mul_le_mul_of_nonpos_right hN_le hlogq
        linarith
      have h2 : Real.exp ((N : ℝ) * Real.log q) = q ^ N := by
        rw [mul_comm, ← Real.rpow_def_of_pos hq_pos, Real.rpow_natCast]
      have h3 : q ^ N ≤ q ^ (N - 1) := by
        have hNm1 : N = (N - 1) + 1 := (Nat.sub_add_cancel hN_ge1).symm
        conv_lhs => rw [hNm1, pow_succ]
        exact mul_le_of_le_one_right (pow_nonneg hq_pos.le _) hq_le1
      have h4 : q ^ (N - 1) ≤ (c₀ * (1 / 2 : ℝ) ^ d * ω) ^ (N - 1) :=
        pow_le_pow_left₀ hq_pos.le (min_le_left _ _) (N - 1)
      exact h1.trans (h2.le.trans (h3.trans h4))
    calc c_G * t ^ (-(d : ℝ) / 2) * Real.exp (-C_G * (r ^ (2 : ℕ) / t))
        = c_G * Real.exp (-C_G * (r ^ (2 : ℕ) / t)) * t ^ (-(d : ℝ) / 2) := by ring
      _ ≤ c₀ * (c₀ * (1 / 2 : ℝ) ^ d * ω) ^ (N - 1) * τ ^ (-(d : ℝ) / 2) :=
          mul_le_mul
            (mul_le_mul (min_le_right _ _) hq_exp (Real.exp_nonneg _) hc₀.le)
            hτ_rpow (Real.rpow_nonneg ht0.le _) (by positivity)
      _ = (c₀ * τ ^ (-(d : ℝ) / 2)) ^ N *
            (volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) δ)) ^ (N - 1) := hprod_eq.symm
      _ ≤ p t x y := hchain

end SingleJumpAndChaining

end ProbabilityTheory
