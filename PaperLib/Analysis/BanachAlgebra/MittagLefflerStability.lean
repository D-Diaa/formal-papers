module

public import PaperLib.Analysis.BanachAlgebra.MittagLeffler
public import PaperLib.Analysis.ODE.HyperbolicLinear

import PaperLib.Analysis.FractionalCalculus.ScaleCaputo
import PaperLib.Analysis.SpecialFunctions.MittagLefflerSectorial
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.LinearAlgebra.Charpoly.BaseChange
import Mathlib.LinearAlgebra.Eigenspace.Charpoly
import Mathlib.RingTheory.Coprime.Lemmas
import TauCeti.Analysis.Normed.Module.Complexification
import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.Intertwining

/-!
# Mittag-Leffler Decay and Resolvent Stability for Hurwitz-Stable Operators

Develops asymptotic decay estimates for Banach-algebra and matrix Mittag-Leffler kernels
$E_{\alpha, 1}(t^\alpha A)$ and $E_{\alpha, \alpha}(t^\alpha A)$ ($0 < \alpha < 1$) when $A$ is
Hurwitz stable (allowing arbitrary Jordan blocks via Bézout polynomial spectral projections and
Cauchy derivative bounds on `Complex.mittagLeffler`), global $L^1((0, \infty))$ integrability of
the weighted resolvent kernel $t^{\alpha - 1} \|E_{\alpha, \alpha}(t^\alpha A)\|$, and
preservation of Hurwitz stability under scaled resolvent transforms $b (1 - c A)^{-1} A$
($b > 0$, $c \ge 0$), all proved under standard Lean axioms.

## Main declarations

* `Complex.abs_arg_gt_of_re_neg`: Matignon sector bound $|\arg z| > \alpha\pi/2$ for
  $\mathrm{Re}(z) < 0$ and $\alpha < 1$.
* `ContinuousLinearMap.IsHurwitzStable.exists_norm_mittagLefflerOne_le`,
  `ContinuousLinearMap.IsHurwitzStable.tendsto_mittagLefflerOne_zero`,
  `ContinuousLinearMap.IsHurwitzStable.exists_norm_mittagLeffler_self_le`,
  `ContinuousLinearMap.IsHurwitzStable.integrableOn_rpow_norm_mittagLeffler`: algebraic-rate
  operator-norm decay and $L^1((0, \infty))$ kernel integrability for Hurwitz-stable operators.
* `ContinuousLinearMap.IsHurwitzStable.isUnit_one_sub_smul`,
  `ContinuousLinearMap.IsHurwitzStable.smul_inv_one_sub_smul_mul`: invertibility of $1 - c \cdot A$
  ($c \ge 0$) and Hurwitz stability of $b \cdot ((1 - c \cdot A)^{-1} A)$ ($b > 0$, $c \ge 0$).
* `Matrix.IsHurwitzStable.exists_norm_mittagLefflerOne_le`,
  `Matrix.IsHurwitzStable.exists_entry_abs_mittagLefflerOne_le`,
  `Matrix.IsHurwitzStable.tendsto_mittagLefflerOne_zero`,
  `Matrix.IsHurwitzStable.exists_norm_mittagLeffler_self_le`,
  `Matrix.IsHurwitzStable.isUnit_one_sub_smul`,
  `Matrix.IsHurwitzStable.smul_inv_one_sub_smul_mul`: matrix specializations.
-/

public section

open Filter MeasureTheory NormedSpace Polynomial Set Topology
open scoped BigOperators ENNReal NNReal Real

namespace Complex

/-- Any complex number in the open left half-plane satisfies $|\arg z| > \alpha \pi / 2$ for
$\alpha < 1$. -/
theorem abs_arg_gt_of_re_neg {z : ℂ} (hz : z.re < 0) {α : ℝ} (hα : α < 1) :
    α * π / 2 < |z.arg| := by
  have hz0 : z ≠ 0 := fun h ↦ by simp [h] at hz
  have hnot_lt : ¬ |z.arg| < π / 2 := by
    rw [abs_arg_lt_pi_div_two_iff]
    rintro (hre | rfl)
    · linarith
    · exact hz0 rfl
  have hne : |z.arg| ≠ π / 2 := by
    intro heq
    have hcos : Real.cos z.arg = 0 := by
      rcases abs_eq (by positivity : (0 : ℝ) ≤ π / 2) |>.mp heq with h | h <;>
        simp [h, Real.cos_pi_div_two]
    have h0 : z.re / ‖z‖ = 0 := by rw [← cos_arg hz0, hcos]
    have hn : 0 < ‖z‖ := norm_pos_iff.mpr hz0
    exact hz.ne (div_eq_zero_iff.mp h0 |>.resolve_right hn.ne')
  have hpi : π / 2 < |z.arg| := lt_of_le_of_ne (not_lt.mp hnot_lt) hne.symm
  nlinarith [Real.pi_pos]

end Complex

section HurwitzMittagLefflerDecay

/-! ### Scalar Cauchy Bounds for Iterated Derivatives of `Complex.mittagLeffler` -/

private lemma exists_norm_mittagLeffler_lhp {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (β : ℂ) :
    ∃ C > 0, ∀ z : ℂ, z.re < 0 → ‖Complex.mittagLeffler (α : ℂ) β z‖ ≤ C / (1 + ‖z‖) := by
  have hmin : π * α / 2 < min (π / 2) (π * α) :=
    lt_min (by nlinarith [Real.pi_pos]) (by nlinarith [Real.pi_pos])
  set r : ℝ := (π * α / 2 + min (π / 2) (π * α)) / 2
  have hr1 : π * α / 2 < r := by dsimp only [r]; linarith
  have hr2 : r < min π (π * α) := by
    have hle : min (π / 2) (π * α) ≤ min π (π * α) :=
      min_le_min_right _ (by linarith [Real.pi_pos])
    dsimp only [r]; linarith
  obtain ⟨C, hC, hbd⟩ := Complex.exists_norm_mittagLeffler_le_div_one_add_norm hα0 β hr1 hr2
  refine ⟨C, hC, fun z hz ↦ hbd z ?_⟩
  have hz0 : z ≠ 0 := fun h0 ↦ by simp [h0] at hz
  have hpi : π / 2 < |z.arg| := by
    have hne : |z.arg| ≠ π / 2 := by
      intro heq
      have hcos : Real.cos z.arg = 0 := by
        rcases abs_eq (by positivity : (0 : ℝ) ≤ π / 2) |>.mp heq with h | h <;>
          simp [h, Real.cos_pi_div_two]
      exact hz.ne (div_eq_zero_iff.mp ((Complex.cos_arg hz0).symm.trans hcos) |>.resolve_right
        (norm_pos_iff.mpr hz0).ne')
    have hnot : ¬ |z.arg| < π / 2 := by
      rw [Complex.abs_arg_lt_pi_div_two_iff]
      rintro (hre | rfl)
      · linarith
      · exact hz0 rfl
    exact lt_of_le_of_ne (not_lt.mp hnot) hne.symm
  have hr_le : r ≤ π / 2 := by
    have h1 : π * α / 2 < π / 2 := by nlinarith [Real.pi_pos]
    have h2 : min (π / 2) (π * α) ≤ π / 2 := min_le_left _ _
    dsimp only [r]
    linarith
  exact hr_le.trans hpi.le

private lemma exists_norm_mittagLeffler_self_lhp_sq {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    ∃ C > 0, ∀ z : ℂ, z.re < 0 →
      ‖Complex.mittagLeffler (α : ℂ) (α : ℂ) z‖ ≤ C / (1 + ‖z‖) ^ 2 := by
  obtain ⟨C0, hC0, hrem⟩ := Complex.exists_norm_mittagLeffler_self_add_inv_Gamma_le hα0 hα1
  have hcont : Continuous (Complex.mittagLeffler (α : ℂ) (α : ℂ)) :=
    (Complex.analyticOnNhd_mittagLeffler (α := (α : ℂ)) (by simpa using hα0) α).continuousOn
      |> continuousOn_univ.mp
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn hcont.continuousOn
  set M0 : ℝ := max M 1
  set C1 : ℝ := C0 + ‖(Complex.Gamma (-(α : ℂ)))⁻¹‖
  refine ⟨max (4 * M0) (4 * C1), by positivity, fun z hz ↦ ?_⟩
  by_cases hz1 : ‖z‖ ≤ 1
  · have hbz : z ∈ Metric.closedBall (0 : ℂ) 1 := by
      simpa [Metric.mem_closedBall, dist_zero_right]
    have hle : ‖Complex.mittagLeffler (α : ℂ) (α : ℂ) z‖ ≤ M0 :=
      (hM z hbz).trans (le_max_left _ _)
    have hsq : (1 + ‖z‖) ^ 2 ≤ 4 := by nlinarith [norm_nonneg z]
    calc ‖Complex.mittagLeffler (α : ℂ) (α : ℂ) z‖ ≤ M0 := hle
      _ = 4 * M0 / 4 := by ring
      _ ≤ (4 * M0) / (1 + ‖z‖) ^ 2 :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) hsq
      _ ≤ max (4 * M0) (4 * C1) / (1 + ‖z‖) ^ 2 := by gcongr; exact le_max_left _ _
  · push Not at hz1
    have h0 : 0 < ‖z‖ := by linarith
    have hr := hrem z hz
    have hgn : ‖-((z ^ 2)⁻¹ / Complex.Gamma (-(α : ℂ)))‖ =
        ‖(Complex.Gamma (-(α : ℂ)))⁻¹‖ / ‖z‖ ^ 2 := by
      rw [norm_neg, norm_div, norm_inv, norm_pow, div_eq_mul_inv, norm_inv, mul_comm]
      rfl
    have htri : ‖Complex.mittagLeffler (α : ℂ) (α : ℂ) z‖ ≤
        C0 / ‖z‖ ^ 3 + ‖(Complex.Gamma (-(α : ℂ)))⁻¹‖ / ‖z‖ ^ 2 := by
      have h1 : Complex.mittagLeffler (α : ℂ) (α : ℂ) z =
          (Complex.mittagLeffler (α : ℂ) (α : ℂ) z - (-((z ^ 2)⁻¹ / Complex.Gamma (-(α : ℂ))))) +
            (-((z ^ 2)⁻¹ / Complex.Gamma (-(α : ℂ)))) := by ring
      calc ‖Complex.mittagLeffler (α : ℂ) (α : ℂ) z‖
          ≤ ‖Complex.mittagLeffler (α : ℂ) (α : ℂ) z -
              (-((z ^ 2)⁻¹ / Complex.Gamma (-(α : ℂ))))‖ +
            ‖-((z ^ 2)⁻¹ / Complex.Gamma (-(α : ℂ)))‖ := by
            conv_lhs => rw [h1]
            exact norm_add_le _ _
        _ ≤ C0 / ‖z‖ ^ 3 + ‖(Complex.Gamma (-(α : ℂ)))⁻¹‖ / ‖z‖ ^ 2 := by linarith [hr, hgn]
    have hcube : C0 / ‖z‖ ^ 3 ≤ C0 / ‖z‖ ^ 2 := by
      have hle : ‖z‖ ^ 2 ≤ ‖z‖ ^ 3 := by
        rw [pow_succ]; exact le_mul_of_one_le_right (sq_nonneg _) hz1.le
      exact div_le_div_of_nonneg_left hC0.le (sq_pos_of_pos h0) hle
    have hsq2 : (1 + ‖z‖) ^ 2 ≤ 4 * ‖z‖ ^ 2 := by nlinarith
    calc ‖Complex.mittagLeffler (α : ℂ) (α : ℂ) z‖
        ≤ C0 / ‖z‖ ^ 2 + ‖(Complex.Gamma (-(α : ℂ)))⁻¹‖ / ‖z‖ ^ 2 := by linarith
      _ = C1 / ‖z‖ ^ 2 := by simp [C1, add_div]
      _ = (4 * C1) / (4 * ‖z‖ ^ 2) := by ring
      _ ≤ (4 * C1) / (1 + ‖z‖) ^ 2 :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) hsq2
      _ ≤ max (4 * M0) (4 * C1) / (1 + ‖z‖) ^ 2 := by gcongr; exact le_max_right _ _

private lemma exists_norm_iteratedDeriv_mittagLeffler_ray_le
    {α : ℝ} (hα : 0 < α) {β μ : ℂ} (hμ : μ.re < 0) (k : ℕ) {p : ℕ}
    {B0 : ℝ} (hB0 : 0 < B0) (hbd : ∀ w : ℂ, w.re < 0 →
      ‖Complex.mittagLeffler (α : ℂ) β w‖ ≤ B0 / (1 + ‖w‖) ^ p) :
    ∃ C > 0, ∀ s : ℝ, 0 ≤ s →
      s ^ k / (k.factorial : ℝ) *
        ‖iteratedDeriv k (Complex.mittagLeffler (α : ℂ) β) ((s : ℂ) * μ)‖ ≤
        C / (1 + s) ^ p := by
  have hμ0 : μ ≠ 0 := fun h ↦ by simp [h] at hμ
  have hμ_norm : 0 < ‖μ‖ := norm_pos_iff.mpr hμ0
  have hneg : 0 < -μ.re := neg_pos.mpr hμ
  set r0 : ℝ := (-μ.re) / 2
  have hr0 : 0 < r0 := by dsimp only [r0]; positivity
  set f0 : ℝ := ‖iteratedDeriv k (Complex.mittagLeffler (α : ℂ) β) 0‖ + 1
  set Ck : ℝ := max (B0 / (r0 ^ k) * max (2 / ‖μ‖) 1 ^ p) f0
  refine ⟨Ck, by positivity, fun s hs ↦ ?_⟩
  rcases eq_or_lt_of_le hs with rfl | hs_pos
  · rcases eq_or_lt_of_le (Nat.zero_le k) with h0 | hk
    · have hk0 : k = 0 := h0.symm
      subst hk0
      simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, one_mul, Complex.ofReal_zero,
        zero_mul, add_zero, one_pow]
      exact (le_add_of_le_of_nonneg le_rfl zero_le_one).trans (le_max_right _ _)
    · rw [zero_pow hk.ne', zero_div, zero_mul]
      positivity
  · set R : ℝ := s * r0
    have hR : 0 < R := mul_pos hs_pos hr0
    set z : ℂ := (s : ℂ) * μ
    have hdiff : DiffContOnCl ℂ (Complex.mittagLeffler (α : ℂ) β) (Metric.ball z R) :=
      ((Complex.analyticOnNhd_mittagLeffler (α := (α : ℂ)) (by simpa using hα) β)
        |>.differentiableOn.mono (subset_univ _)).diffContOnCl
    have hsphere : ∀ w ∈ Metric.sphere z R,
        ‖Complex.mittagLeffler (α : ℂ) β w‖ ≤ B0 / (1 + ‖μ‖ / 2 * s) ^ p := by
      intro w hw
      rw [Metric.mem_sphere, dist_eq_norm] at hw
      have hw_re : w.re < 0 := by
        have hre_sub : (w - z).re ≤ ‖w - z‖ := Complex.re_le_norm _
        have hz_re : z.re = s * μ.re := by simp [z]
        have : w.re ≤ z.re + R := by linarith [show w.re = z.re + (w - z).re by simp]
        rw [hz_re] at this
        dsimp only [R, r0] at this
        have hneg' : s * μ.re + s * ((-μ.re) / 2) = s * μ.re / 2 := by ring
        linarith [mul_neg_of_pos_of_neg hs_pos hμ]
      have hw_norm : ‖μ‖ / 2 * s ≤ ‖w‖ := by
        have h1 : ‖z‖ - ‖w - z‖ ≤ ‖w‖ := by linarith [norm_sub_norm_le z w, norm_sub_rev z w]
        have h2 : ‖z‖ = s * ‖μ‖ := by simp [z, Real.norm_of_nonneg hs_pos.le]
        have h3 : -μ.re ≤ ‖μ‖ := (neg_le_abs μ.re).trans (Complex.abs_re_le_norm μ)
        have : s * ‖μ‖ - s * r0 ≥ ‖μ‖ / 2 * s := by
          have : r0 ≤ ‖μ‖ / 2 := by dsimp [r0]; linarith
          nlinarith
        linarith [hw]
      exact (hbd w hw_re).trans (div_le_div_of_nonneg_left hB0.le (by positivity)
        (pow_le_pow_left₀ (by positivity) (by linarith) p))
    have hcauchy := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le k hR hdiff hsphere
    have hden : 1 + s ≤ max (2 / ‖μ‖) 1 * (1 + ‖μ‖ / 2 * s) := by
      have h1 : 1 ≤ max (2 / ‖μ‖) 1 := le_max_right _ _
      have h4 : s ≤ max (2 / ‖μ‖) 1 * (‖μ‖ / 2 * s) := by
        calc s = (2 / ‖μ‖) * (‖μ‖ / 2 * s) := by field_simp [hμ_norm.ne']
          _ ≤ max (2 / ‖μ‖) 1 * (‖μ‖ / 2 * s) := by gcongr; exact le_max_left _ _
      nlinarith
    have hp_le : (1 + s) ^ p ≤ max (2 / ‖μ‖) 1 ^ p * (1 + ‖μ‖ / 2 * s) ^ p := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (by positivity) hden p
    have hdiv_le : B0 / (1 + ‖μ‖ / 2 * s) ^ p ≤
        B0 * max (2 / ‖μ‖) 1 ^ p / (1 + s) ^ p := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      calc B0 * (1 + s) ^ p ≤ B0 * (max (2 / ‖μ‖) 1 ^ p * (1 + ‖μ‖ / 2 * s) ^ p) := by gcongr
        _ = B0 * max (2 / ‖μ‖) 1 ^ p * (1 + ‖μ‖ / 2 * s) ^ p := by ring
    have hfac : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    have hpow : s ^ k / (k.factorial : ℝ) *
        ((k.factorial : ℝ) * (B0 / (1 + ‖μ‖ / 2 * s) ^ p) / R ^ k) =
        (B0 / (1 + ‖μ‖ / 2 * s) ^ p) / r0 ^ k := by
      rw [show R = s * r0 from rfl, mul_pow]
      field_simp [hs_pos.ne', hr0.ne', hfac]
    calc s ^ k / (k.factorial : ℝ) *
          ‖iteratedDeriv k (Complex.mittagLeffler (α : ℂ) β) ((s : ℂ) * μ)‖
        ≤ s ^ k / (k.factorial : ℝ) *
            ((k.factorial : ℝ) * (B0 / (1 + ‖μ‖ / 2 * s) ^ p) / R ^ k) := by gcongr
      _ = (B0 / (1 + ‖μ‖ / 2 * s) ^ p) / r0 ^ k := hpow
      _ ≤ (B0 * max (2 / ‖μ‖) 1 ^ p / (1 + s) ^ p) / r0 ^ k := by gcongr
      _ = (B0 / r0 ^ k * max (2 / ‖μ‖) 1 ^ p) / (1 + s) ^ p := by ring
      _ ≤ Ck / (1 + s) ^ p := by gcongr; exact le_max_left _ _

/-! ### Power-Series Identification for `iteratedDeriv k (Complex.mittagLeffler α β)` -/

private lemma iteratedDeriv_prabhakar_nat
    {α : ℝ} (hα : 0 < α) (k : ℕ) : ∀ (m : ℕ) (γ0 w : ℂ),
    iteratedDeriv k (fun u ↦ Complex.prabhakar (α : ℂ) γ0 ((m + 1 : ℕ) : ℂ) u) w =
      ((Nat.descFactorial (m + k) k : ℕ) : ℂ) *
        Complex.prabhakar (α : ℂ) ((α : ℂ) * k + γ0) ((m + k + 1 : ℕ) : ℂ) w := by
  induction k with
  | zero =>
    intro m γ0 w
    simp [iteratedDeriv_zero]
  | succ k ih =>
    intro m γ0 w
    rw [iteratedDeriv_succ]
    have hfun : iteratedDeriv k (fun u ↦ Complex.prabhakar (α : ℂ) γ0 ((m + 1 : ℕ) : ℂ) u) =
        fun u ↦ ((Nat.descFactorial (m + k) k : ℕ) : ℂ) *
          Complex.prabhakar (α : ℂ) ((α : ℂ) * k + γ0) ((m + k + 1 : ℕ) : ℂ) u :=
      funext fun u ↦ ih m γ0 u
    rw [hfun]
    have hd := (Complex.hasDerivAt_prabhakar (α := (α : ℂ)) (by simpa using hα)
      ((α : ℂ) * k + γ0) ((m + k + 1 : ℕ) : ℂ) w).const_mul
      ((Nat.descFactorial (m + k) k : ℕ) : ℂ)
    rw [hd.deriv]
    have hdesc : (Nat.descFactorial (m + k) k : ℂ) * ((m + k + 1 : ℕ) : ℂ) =
        (Nat.descFactorial (m + (k + 1)) (k + 1) : ℂ) := by
      have h1 : m + (k + 1) = (m + k) + 1 := by omega
      rw [h1, Nat.succ_descFactorial_succ]
      push_cast
      ring
    rw [← mul_assoc, hdesc]
    congr 2
    · push_cast; ring
    · push_cast; ring

private lemma iteratedDeriv_mittagLeffler_eq_factorial_mul_prabhakar
    {α : ℝ} (hα : 0 < α) (β : ℂ) (k : ℕ) (z : ℂ) :
    iteratedDeriv k (Complex.mittagLeffler (α : ℂ) β) z =
      (k.factorial : ℂ) * Complex.prabhakar (α : ℂ) ((α : ℂ) * k + β) (k + 1) z := by
  have hfn : Complex.mittagLeffler (α : ℂ) β =
      fun u ↦ Complex.prabhakar (α : ℂ) β ((0 + 1 : ℕ) : ℂ) u := funext fun u ↦ by
    simp [Complex.prabhakar_one_gamma]
  rw [hfn]
  simpa [Nat.descFactorial_self] using iteratedDeriv_prabhakar_nat hα k 0 β z

/-! ### Bezout Polynomial Projections and Operator Mittag-Leffler Decay -/

private lemma exists_bezout_partition_finset {K : Type*} [Field K] [DecidableEq K]
    (d : K → ℕ) : ∀ (t : Finset K), t.Nonempty →
      ∃ u : K → K[X], ∑ i ∈ t, u i * ∏ j ∈ t.erase i, (X - C j) ^ d j = 1 := by
  intro t ht
  induction t using Finset.induction with
  | empty => exact absurd ht Finset.not_nonempty_empty
  | @insert a s has ih =>
    rcases s.eq_empty_or_nonempty with rfl | hs_ne
    · refine ⟨fun _ ↦ 1, ?_⟩
      simp
    · obtain ⟨u, hu⟩ := ih hs_ne
      have hcop : IsCoprime ((X - C a) ^ d a) (∏ j ∈ s, (X - C j) ^ d j) := by
        refine IsCoprime.prod_right fun j hj ↦ ?_
        have hne : a ≠ j := fun heq ↦ has (heq ▸ hj)
        refine IsCoprime.pow ?_
        have hja : j - a ≠ 0 := sub_ne_zero.mpr hne.symm
        exact ⟨C (j - a)⁻¹, -C (j - a)⁻¹, by
          calc C (j - a)⁻¹ * (X - C a) + -C (j - a)⁻¹ * (X - C j)
              = C (j - a)⁻¹ * C (j - a) := by simp only [map_sub]; ring
            _ = C ((j - a)⁻¹ * (j - a)) := Polynomial.C_mul.symm
            _ = 1 := by rw [inv_mul_cancel₀ hja, map_one]⟩
      obtain ⟨p, q, hpq⟩ := hcop
      refine ⟨fun i ↦ if i = a then q else u i * p, ?_⟩
      rw [Finset.sum_insert has, Finset.erase_insert has]
      simp only [↓reduceIte]
      have hcongr : ∑ i ∈ s, (if i = a then q else u i * p) *
            ∏ j ∈ (insert a s).erase i, (X - C j) ^ d j =
          p * (X - C a) ^ d a * ∑ i ∈ s, u i * ∏ j ∈ s.erase i, (X - C j) ^ d j := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        have hia : i ≠ a := fun heq ↦ has (heq ▸ hi)
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h hia, Finset.erase_insert_of_ne hia.symm,
          Finset.prod_insert (fun hmem ↦ has (Finset.mem_erase.mp hmem).2)]
        ring
      rw [hcongr, hu, mul_one, add_comm]
      exact hpq

private lemma choose_add_eq_ascPochhammer_div (m k : ℕ) :
    ((Nat.choose (m + k) k : ℕ) : ℂ) =
      (ascPochhammer ℂ m).eval ((k + 1 : ℕ) : ℂ) / (m.factorial : ℂ) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hm1 : ((m + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
    have hfac : (m.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
    have hch : (m + 1) * Nat.choose (m + 1 + k) k = (m + k + 1) * Nat.choose (m + k) k := by
      have hs := Nat.add_one_mul_choose_eq (m + k) m
      have hs1 : Nat.choose (m + k) m = Nat.choose (m + k) k := by
        rw [← Nat.choose_symm (by omega : m ≤ m + k)]; congr 1; omega
      have hs2 : Nat.choose (m + k + 1) (m + 1) = Nat.choose (m + 1 + k) k := by
        rw [← Nat.choose_symm (by omega : m + 1 ≤ m + k + 1)]
        congr 1 <;> omega
      rw [hs1, hs2] at hs
      linarith
    have hchC : ((m + 1 : ℕ) : ℂ) * ((Nat.choose (m + 1 + k) k : ℕ) : ℂ) =
        (((m + k + 1 : ℕ) : ℂ) * ((Nat.choose (m + k) k : ℕ) : ℂ)) := by
      exact_mod_cast hch
    rw [ascPochhammer_succ_eval, Nat.factorial_succ, Nat.cast_mul]
    apply mul_left_cancel₀ hm1
    rw [hchC, ih]
    have hcast : ((k + 1 : ℕ) : ℂ) + (m : ℂ) = ((m + k + 1 : ℕ) : ℂ) := by
      push_cast; ring
    rw [hcast]
    field_simp [hm1, hfac]

private lemma hasSum_complex_ml_coeff_deriv {α : ℝ} (hα : 0 < α) (β μ : ℂ) (k : ℕ) (r : ℝ) :
    HasSum (fun m : ℕ ↦ ((Complex.Gamma ((α : ℂ) * (m + k : ℕ) + β))⁻¹ * (r : ℂ) ^ (m + k) *
        (Nat.choose (m + k) k : ℂ) * μ ^ m))
      ((r : ℂ) ^ k / (k.factorial : ℂ) *
        iteratedDeriv k (Complex.mittagLeffler (α : ℂ) β) ((r : ℂ) * μ)) := by
  have hp := Complex.hasSum_prabhakar (α := (α : ℂ)) (by simpa using hα)
    ((α : ℂ) * k + β) ((k + 1 : ℕ) : ℂ) ((r : ℂ) * μ)
  have hp' := hp.mul_left ((r : ℂ) ^ k)
  have hfac : (k.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have hval : (r : ℂ) ^ k * Complex.prabhakar (α : ℂ) ((α : ℂ) * k + β) ((k + 1 : ℕ) : ℂ)
      ((r : ℂ) * μ) =
      (r : ℂ) ^ k / (k.factorial : ℂ) *
        iteratedDeriv k (Complex.mittagLeffler (α : ℂ) β) ((r : ℂ) * μ) := by
    rw [iteratedDeriv_mittagLeffler_eq_factorial_mul_prabhakar hα β k ((r : ℂ) * μ)]
    push_cast
    field_simp [hfac]
  rw [hval] at hp'
  refine hp'.congr_fun fun m ↦ ?_
  rw [choose_add_eq_ascPochhammer_div m k]
  have hpow : ((r : ℂ) * μ) ^ m = (r : ℂ) ^ m * μ ^ m := mul_pow _ _ _
  have hG : (α : ℂ) * (m : ℂ) + ((α : ℂ) * (k : ℂ) + β) =
      (α : ℂ) * ((m + k : ℕ) : ℂ) + β := by push_cast; ring
  have hrpow : (r : ℂ) ^ k * (r : ℂ) ^ m = (r : ℂ) ^ (m + k) := by rw [← pow_add]; ring_nf
  rw [hpow, hG, ← hrpow]
  simp only [div_eq_mul_inv, mul_inv]
  ring

private lemma tsum_mittagLeffler_mul_proj_eq {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    [CompleteSpace F] {α : ℝ} (hα : 0 < α) (β μ : ℂ) (d : ℕ) (T P : F →L[ℂ] F)
    (hTP : (T - μ • 1) ^ d * P = 0) (r : ℝ) :
    (∑' n : ℕ, (Complex.Gamma ((α : ℂ) * n + β))⁻¹ • ((r : ℂ) ^ n • T ^ n)) * P =
      ∑ k ∈ Finset.range d,
        ((r : ℂ) ^ k / (k.factorial : ℂ) *
          iteratedDeriv k (Complex.mittagLeffler (α : ℂ) β) ((r : ℂ) * μ)) •
          ((T - μ • 1) ^ k * P) := by
  let B := F →L[ℂ] F
  have hpow_mul : ∀ n : ℕ, T ^ n * P = ∑ k ∈ Finset.range d,
      if k ≤ n then ((Nat.choose n k : ℂ) * μ ^ (n - k)) • ((T - μ • 1) ^ k * P) else 0 := by
    intro n
    have hsplit : T = (T - μ • (1 : B)) + μ • (1 : B) := by abel
    have hcomm : Commute (T - μ • (1 : B)) (μ • (1 : B)) :=
      (Commute.one_right _).smul_right μ
    have hbin := hcomm.add_pow n
    rw [← hsplit] at hbin
    rw [hbin, Finset.sum_mul]
    have hvan : ∀ k ∈ Finset.range (n + 1), d ≤ k →
        ((T - μ • (1 : B)) ^ k * (μ • 1) ^ (n - k) * (Nat.choose n k : B)) * P = 0 := by
      intro k _ hk
      obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le' hk
      rw [smul_pow, one_pow]
      have hnat : (Nat.choose n (q + d) : B) = ((Nat.choose n (q + d) : ℕ) : ℂ) • (1 : B) :=
        (map_natCast (algebraMap ℂ B) _).symm.trans (Algebra.algebraMap_eq_smul_one _)
      rw [hnat]
      simp only [mul_smul_comm, smul_mul_assoc, mul_one, smul_smul]
      rw [pow_add, mul_assoc, hTP, mul_zero, smul_zero]
    have hterm : ∀ k ∈ Finset.range (n + 1),
        ((T - μ • (1 : B)) ^ k * (μ • 1) ^ (n - k) * (Nat.choose n k : B)) * P =
          ((Nat.choose n k : ℂ) * μ ^ (n - k)) • ((T - μ • 1) ^ k * P) := by
      intro k _
      rw [smul_pow, one_pow]
      have hnat : (Nat.choose n k : B) = ((Nat.choose n k : ℕ) : ℂ) • (1 : B) :=
        (map_natCast (algebraMap ℂ B) _).symm.trans (Algebra.algebraMap_eq_smul_one _)
      rw [hnat]
      simp only [mul_smul_comm, smul_mul_assoc, mul_one, smul_smul, mul_comm]
    have hrange_sub : ∑ k ∈ Finset.range (n + 1),
          ((T - μ • (1 : B)) ^ k * (μ • 1) ^ (n - k) * (Nat.choose n k : B)) * P =
        ∑ k ∈ Finset.range (min (n + 1) d),
          ((Nat.choose n k : ℂ) * μ ^ (n - k)) • ((T - μ • 1) ^ k * P) := by
      rw [← Finset.sum_subset (Finset.range_mono (min_le_left (n + 1) d))]
      · refine Finset.sum_congr rfl fun k hk ↦ hterm k (Finset.range_mono (min_le_left _ _) hk)
      · intro k hk hnot
        have hk_ge : d ≤ k := by
          simp only [Finset.mem_range, not_lt] at hk hnot
          omega
        exact hvan k hk hk_ge
    rw [hrange_sub]
    symm
    rw [← Finset.sum_subset (Finset.range_mono (min_le_right (n + 1) d))]
    · refine Finset.sum_congr rfl fun k hk ↦ ?_
      simp only [Finset.mem_range, lt_min_iff] at hk
      rw [ite_eq_left_iff.mpr fun h ↦ absurd (Nat.lt_succ_iff.mp hk.1) h]
    · intro k hk hnot
      simp only [Finset.mem_range, not_lt, lt_min_iff, not_and] at hk hnot
      have hgt : ¬ k ≤ n := by omega
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hgt]
  let f : ℕ → ℕ → B := fun k n ↦
    (if k ≤ n then
      (Complex.Gamma ((α : ℂ) * n + β))⁻¹ * (r : ℂ) ^ n * (Nat.choose n k : ℂ) * μ ^ (n - k)
    else 0) • ((T - μ • 1) ^ k * P)
  have hf_hasSum : ∀ k : ℕ, HasSum (f k)
      (((r : ℂ) ^ k / (k.factorial : ℂ) *
        iteratedDeriv k (Complex.mittagLeffler (α : ℂ) β) ((r : ℂ) * μ)) •
        ((T - μ • 1) ^ k * P)) := by
    intro k
    rw [← hasSum_nat_add_iff' k]
    have htail : ∑ i ∈ Finset.range k, f k i = 0 :=
      Finset.sum_eq_zero fun i hi ↦ by
        simp only [f, Finset.mem_range] at hi ⊢
        rw [ite_eq_right_iff.mpr (by omega), zero_smul]
    rw [htail, sub_zero]
    have hs := (hasSum_complex_ml_coeff_deriv hα β μ k r).smul_const ((T - μ • 1) ^ k * P)
    refine hs.congr_fun fun m ↦ ?_
    dsimp only [f]
    rw [ite_eq_left_iff.mpr fun h ↦ absurd (Nat.le_add_left k m) h]
    congr 1
    simp only [Nat.add_sub_cancel_right]
  have hsum_f : HasSum (fun n : ℕ ↦ ∑ k ∈ Finset.range d, f k n)
      (∑ k ∈ Finset.range d,
        ((r : ℂ) ^ k / (k.factorial : ℂ) *
          iteratedDeriv k (Complex.mittagLeffler (α : ℂ) β) ((r : ℂ) * μ)) •
          ((T - μ • 1) ^ k * P)) :=
    hasSum_sum fun k _ ↦ hf_hasSum k
  have hnorm_sum : Summable fun n : ℕ ↦
      ‖(Complex.Gamma ((α : ℂ) * n + β))⁻¹ • ((r : ℂ) ^ n • T ^ n)‖ := by
    have hmaj : Summable fun n : ℕ ↦
        (‖(1 : B)‖ + 1) * ((|r| * ‖T‖) ^ n / ‖Complex.Gamma ((α : ℂ) * n + β)‖) :=
      (Complex.summable_pow_div_norm_Gamma (α := (α : ℂ)) (by simpa using hα) β
        (mul_nonneg (abs_nonneg r) (norm_nonneg T))).mul_left (‖(1 : B)‖ + 1)
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) hmaj
    rw [norm_smul, norm_smul, norm_inv, norm_pow, Complex.norm_real, Real.norm_eq_abs,
      div_eq_mul_inv, mul_pow]
    have hpow : ‖T ^ n‖ ≤ (‖(1 : B)‖ + 1) * ‖T‖ ^ n := by
      rcases n with _ | m
      · simp
      · calc ‖T ^ (m + 1)‖ ≤ ‖T‖ ^ (m + 1) := norm_pow_le' T (Nat.succ_pos m)
          _ ≤ (‖(1 : B)‖ + 1) * ‖T‖ ^ (m + 1) :=
            le_mul_of_one_le_left (by positivity) (by linarith [norm_nonneg (1 : B)])
    calc ‖Complex.Gamma ((α : ℂ) * ↑n + β)‖⁻¹ * (|r| ^ n * ‖T ^ n‖)
        ≤ ‖Complex.Gamma ((α : ℂ) * ↑n + β)‖⁻¹ * (|r| ^ n * ((‖(1 : B)‖ + 1) * ‖T‖ ^ n)) := by
          gcongr
      _ = (‖(1 : B)‖ + 1) * ((|r| ^ n * ‖T‖ ^ n) * ‖Complex.Gamma ((α : ℂ) * ↑n + β)‖⁻¹) := by
          ring
  have hsum_op : HasSum (fun n : ℕ ↦
      ((Complex.Gamma ((α : ℂ) * n + β))⁻¹ • ((r : ℂ) ^ n • T ^ n)) * P)
      ((∑' n : ℕ, (Complex.Gamma ((α : ℂ) * n + β))⁻¹ • ((r : ℂ) ^ n • T ^ n)) * P) :=
    (hnorm_sum.of_norm.hasSum).mul_right P
  have heq_fn : (fun n : ℕ ↦ ∑ k ∈ Finset.range d, f k n) =
      fun n : ℕ ↦ ((Complex.Gamma ((α : ℂ) * n + β))⁻¹ • ((r : ℂ) ^ n • T ^ n)) * P := by
    funext n
    rw [smul_mul_assoc, smul_mul_assoc, hpow_mul n, Finset.smul_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    dsimp only [f]
    split_ifs with hk
    · rw [smul_smul, smul_smul]
      congr 1
      ring
    · simp
  rw [heq_fn] at hsum_f
  exact hsum_op.unique hsum_f

private lemma exists_norm_mittagLeffler_lhp_poly {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℂ F] [CompleteSpace F] {α : ℝ} (hα0 : 0 < α) {β : ℂ} {p : ℕ}
    {B0 : ℝ} (hB0 : 0 < B0)
    (hbd : ∀ w : ℂ, w.re < 0 → ‖Complex.mittagLeffler (α : ℂ) β w‖ ≤ B0 / (1 + ‖w‖) ^ p)
    (T : F →L[ℂ] F) (P : ℂ[X]) (hPm : P.Monic) (hPT : aeval T P = 0)
    (hroots : ∀ μ ∈ P.roots, μ.re < 0) :
    ∃ C > 0, ∀ r : ℝ, 0 ≤ r →
      ‖∑' n : ℕ, (Complex.Gamma ((α : ℂ) * n + β))⁻¹ • ((r : ℂ) ^ n • T ^ n)‖ ≤
        C / (1 + r) ^ p := by
  by_cases hsub : Subsingleton F
  · refine ⟨1, zero_lt_one, fun r hr ↦ ?_⟩
    have h0 : (∑' n : ℕ, (Complex.Gamma ((α : ℂ) * n + β))⁻¹ •
        ((r : ℂ) ^ n • T ^ n)) = 0 := Subsingleton.elim _ _
    rw [h0, norm_zero]
    positivity
  · rw [not_subsingleton_iff_nontrivial] at hsub
    have h1_ne : (1 : F →L[ℂ] F) ≠ 0 := one_ne_zero
    let S : Finset ℂ := P.roots.toFinset
    let d : ℂ → ℕ := fun μ ↦ P.roots.count μ
    have hsplit : P.Splits := IsAlgClosed.splits P
    have hP_prod : P = ∏ μ ∈ S, (X - C μ) ^ d μ := by
      have hp0 := hsplit.eq_prod_roots_of_monic hPm
      let g : ℂ → ℂ[X] := fun a ↦ X - C a
      have hg : Function.Injective g := fun a b hab ↦ by
        have hsub : C a = C b := by linear_combination -(hab : X - C a = X - C b)
        exact C_injective hsub
      rw [hp0, Finset.prod_multiset_count (P.roots.map g), Multiset.toFinset_map,
        Finset.prod_image (fun x _ y _ h ↦ hg h)]
      refine Finset.prod_congr rfl fun μ _ ↦ ?_
      rw [Multiset.count_map_eq_count' g _ hg]
    have hS_ne : S.Nonempty := by
      by_contra hem
      rw [Finset.not_nonempty_iff_eq_empty] at hem
      rw [hP_prod, hem, Finset.prod_empty, map_one] at hPT
      exact h1_ne hPT
    obtain ⟨u, hu⟩ := exists_bezout_partition_finset d S hS_ne
    let proj : ℂ → (F →L[ℂ] F) := fun μ ↦
      aeval T (u μ * ∏ ν ∈ S.erase μ, (X - C ν) ^ d ν)
    have hsum_proj : ∑ μ ∈ S, proj μ = 1 := by
      dsimp only [proj]
      rw [← map_sum, hu, map_one]
    have hnil_proj : ∀ μ ∈ S, (T - μ • 1) ^ d μ * proj μ = 0 := by
      intro μ hμ
      have hpoly : (X - C μ) ^ d μ * (u μ * ∏ ν ∈ S.erase μ, (X - C ν) ^ d ν) =
          u μ * P := by
        rw [hP_prod, ← Finset.mul_prod_erase S (fun ν ↦ (X - C ν) ^ d ν) hμ]
        ring
      calc (T - μ • 1) ^ d μ * proj μ
          = aeval T ((X - C μ) ^ d μ * (u μ * ∏ ν ∈ S.erase μ, (X - C ν) ^ d ν)) := by
            simp [proj, Algebra.algebraMap_eq_smul_one]
        _ = aeval T (u μ * P) := by rw [hpoly]
        _ = aeval T (u μ) * aeval T P := map_mul _ _ _
        _ = 0 := by rw [hPT, mul_zero]
    have hμ_ray : ∀ μ : ℂ, μ ∈ S → ∃ Cμ > 0, ∀ r : ℝ, 0 ≤ r →
        ‖(∑' n : ℕ, (Complex.Gamma ((α : ℂ) * n + β))⁻¹ • ((r : ℂ) ^ n • T ^ n)) *
          proj μ‖ ≤ Cμ / (1 + r) ^ p := by
      intro μ hμ
      have hμ_re : μ.re < 0 := hroots μ (Multiset.mem_toFinset.mp hμ)
      have hbd_k : ∀ k ∈ Finset.range (d μ), ∃ Ck > 0, ∀ r : ℝ, 0 ≤ r →
          r ^ k / (k.factorial : ℝ) *
            ‖iteratedDeriv k (Complex.mittagLeffler (α : ℂ) β) ((r : ℂ) * μ)‖ *
            ‖(T - μ • 1) ^ k * proj μ‖ ≤ Ck / (1 + r) ^ p := by
        intro k _
        obtain ⟨Ck0, hCk0, hCk_bd⟩ := exists_norm_iteratedDeriv_mittagLeffler_ray_le
          hα0 hμ_re k hB0 hbd
        refine ⟨Ck0 * (‖(T - μ • 1) ^ k * proj μ‖ + 1), by positivity, fun r hr ↦ ?_⟩
        calc r ^ k / (k.factorial : ℝ) *
              ‖iteratedDeriv k (Complex.mittagLeffler (α : ℂ) β) ((r : ℂ) * μ)‖ *
              ‖(T - μ • 1) ^ k * proj μ‖
            ≤ (Ck0 / (1 + r) ^ p) * (‖(T - μ • 1) ^ k * proj μ‖ + 1) :=
              mul_le_mul (hCk_bd r hr) (by linarith) (norm_nonneg _) (by positivity)
          _ = Ck0 * (‖(T - μ • 1) ^ k * proj μ‖ + 1) / (1 + r) ^ p := by ring
      choose Ck hCk_pos hCk_bd using hbd_k
      refine ⟨1 + ∑ k ∈ (Finset.range (d μ)).attach, Ck k.1 k.2,
        add_pos_of_pos_of_nonneg zero_lt_one (Finset.sum_nonneg fun k _ ↦ (hCk_pos k.1 k.2).le),
        fun r hr ↦ ?_⟩
      rw [tsum_mittagLeffler_mul_proj_eq hα0 β μ (d μ) T (proj μ) (hnil_proj μ hμ) r]
      calc ‖∑ k ∈ Finset.range (d μ),
              ((r : ℂ) ^ k / (k.factorial : ℂ) *
                iteratedDeriv k (Complex.mittagLeffler (α : ℂ) β) ((r : ℂ) * μ)) •
                ((T - μ • 1) ^ k * proj μ)‖
          ≤ ∑ k ∈ Finset.range (d μ),
              ‖((r : ℂ) ^ k / (k.factorial : ℂ) *
                iteratedDeriv k (Complex.mittagLeffler (α : ℂ) β) ((r : ℂ) * μ)) •
                ((T - μ • 1) ^ k * proj μ)‖ := norm_sum_le _ _
        _ = ∑ k ∈ (Finset.range (d μ)).attach,
              r ^ k.1 / (k.1.factorial : ℝ) *
                ‖iteratedDeriv k.1 (Complex.mittagLeffler (α : ℂ) β) ((r : ℂ) * μ)‖ *
                ‖(T - μ • 1) ^ k.1 * proj μ‖ := by
            rw [← Finset.sum_attach (Finset.range (d μ))]
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            rw [norm_smul, norm_mul, norm_div, norm_pow, Complex.norm_real,
              Real.norm_of_nonneg hr, Complex.norm_natCast, mul_assoc]
        _ ≤ ∑ k ∈ (Finset.range (d μ)).attach, Ck k.1 k.2 / (1 + r) ^ p :=
            Finset.sum_le_sum fun k _ ↦ hCk_bd k.1 k.2 r hr
        _ = (∑ k ∈ (Finset.range (d μ)).attach, Ck k.1 k.2) / (1 + r) ^ p := by
            rw [Finset.sum_div]
        _ ≤ (1 + ∑ k ∈ (Finset.range (d μ)).attach, Ck k.1 k.2) / (1 + r) ^ p := by
            gcongr; linarith
    choose Cμ hCμ_pos hCμ_bd using hμ_ray
    refine ⟨1 + ∑ μ ∈ S.attach, Cμ μ.1 μ.2,
      add_pos_of_pos_of_nonneg zero_lt_one (Finset.sum_nonneg fun μ _ ↦ (hCμ_pos μ.1 μ.2).le),
      fun r hr ↦ ?_⟩
    set M := ∑' n : ℕ, (Complex.Gamma ((α : ℂ) * n + β))⁻¹ • ((r : ℂ) ^ n • T ^ n)
    have hM : M = ∑ μ ∈ S, M * proj μ := by
      rw [← Finset.mul_sum, hsum_proj, mul_one]
    calc ‖M‖ = ‖∑ μ ∈ S, M * proj μ‖ := by rw [← hM]
      _ ≤ ∑ μ ∈ S, ‖M * proj μ‖ := norm_sum_le _ _
      _ = ∑ μ ∈ S.attach, ‖M * proj μ.1‖ := (Finset.sum_attach S fun μ ↦ ‖M * proj μ‖).symm
      _ ≤ ∑ μ ∈ S.attach, Cμ μ.1 μ.2 / (1 + r) ^ p :=
          Finset.sum_le_sum fun μ _ ↦ hCμ_bd μ.1 μ.2 r hr
      _ = (∑ μ ∈ S.attach, Cμ μ.1 μ.2) / (1 + r) ^ p := by rw [Finset.sum_div]
      _ ≤ (1 + ∑ μ ∈ S.attach, Cμ μ.1 μ.2) / (1 + r) ^ p := by gcongr; linarith

end HurwitzMittagLefflerDecay

/-! ### Operator and Matrix Mittag-Leffler Decay under Hurwitz Stability -/

namespace ContinuousLinearMap

section HurwitzDecay

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

private lemma aeval_complexify_charpoly_eq_zero (A : E →L[ℝ] E) :
    aeval A.complexify ((A : E →ₗ[ℝ] E).charpoly.map (algebraMap ℝ ℂ)) = 0 := by
  let Bℂ := TauCeti.Complexification E →L[ℂ] TauCeti.Complexification E
  have hreal : aeval A (A : E →ₗ[ℝ] E).charpoly = 0 := by
    apply ContinuousLinearMap.coe_injective
    rw [toLinearMap_aeval]
    exact LinearMap.aeval_self_charpoly _
  have hcomp : aeval A.complexify (A : E →ₗ[ℝ] E).charpoly = 0 := by
    rw [← ContinuousLinearMap.complexifyAlgHom_apply A, Polynomial.aeval_algHom_apply,
      hreal, map_zero]
  have hmap : ((algebraMap ℂ Bℂ).comp (algebraMap ℝ ℂ)) = algebraMap ℝ Bℂ := by
    ext r z <;>
      simp [Algebra.algebraMap_eq_smul_one]
  change Polynomial.eval₂ (algebraMap ℂ Bℂ) A.complexify
      ((A : E →ₗ[ℝ] E).charpoly.map (algebraMap ℝ ℂ)) = 0
  rw [Polynomial.eval₂_map, hmap]
  exact hcomp

private lemma norm_mittagLeffler_of_isHurwitzStable {A : E →L[ℝ] E} (hA : A.IsHurwitzStable)
    {α : ℝ} (hα0 : 0 < α) {β : ℝ} {p : ℕ} {B0 : ℝ} (hB0 : 0 < B0)
    (hbd : ∀ w : ℂ, w.re < 0 →
      ‖Complex.mittagLeffler (α : ℂ) (β : ℂ) w‖ ≤ B0 / (1 + ‖w‖) ^ p) :
    ∃ C > 0, ∀ r : ℝ, 0 ≤ r →
      ‖NormedSpace.mittagLeffler α β (r • A)‖ ≤ C / (1 + r) ^ p := by
  have : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  let P := (A : E →ₗ[ℝ] E).charpoly.map (algebraMap ℝ ℂ)
  have hPm : P.Monic := (LinearMap.charpoly_monic _).map (algebraMap ℝ ℂ)
  have hPT : aeval A.complexify P = 0 := aeval_complexify_charpoly_eq_zero A
  have hroots : ∀ μ ∈ P.roots, μ.re < 0 := by
    intro μ hμ
    have hμ0 : P.IsRoot μ := Polynomial.isRoot_of_mem_roots hμ
    have hμ_aeval : aeval μ (A : E →ₗ[ℝ] E).charpoly = 0 := by
      change Polynomial.eval μ ((A : E →ₗ[ℝ] E).charpoly.map (algebraMap ℝ ℂ)) = 0 at hμ0
      simpa only [Polynomial.eval_map_algebraMap] using hμ0
    exact isHurwitzStable_iff.mp hA μ hμ_aeval
  obtain ⟨C, hC, hpoly⟩ := exists_norm_mittagLeffler_lhp_poly hα0 hB0 hbd A.complexify P hPm hPT
    hroots
  refine ⟨C, hC, fun r hr ↦ ?_⟩
  let Bℂ := TauCeti.Complexification E →L[ℂ] TauCeti.Complexification E
  have hnorm : ‖NormedSpace.mittagLeffler α β (r • A)‖ =
      ‖(NormedSpace.mittagLeffler α β (r • A)).complexify‖ := (norm_complexify _).symm
  have hmap : (NormedSpace.mittagLeffler α β (r • A)).complexify =
      NormedSpace.mittagLeffler α β (r • A.complexify) := by
    rw [← complexifyAlgHom_apply (NormedSpace.mittagLeffler α β (r • A)),
      NormedSpace.map_mittagLeffler (complexifyAlgHom E) continuous_complexifyAlgHom hα0 β,
      map_smul, complexifyAlgHom_apply]
  have hsmul : ∀ (a : ℝ) (X : Bℂ), a • X = (a : ℂ) • X := fun a X ↦ by
    ext z <;> simp
  have htsum : NormedSpace.mittagLeffler α β (r • A.complexify) =
      ∑' n : ℕ, (Complex.Gamma ((α : ℂ) * n + (β : ℂ)))⁻¹ • ((r : ℂ) ^ n • A.complexify ^ n) := by
    rw [NormedSpace.mittagLeffler_def]
    refine tsum_congr fun n ↦ ?_
    have hG : (((Real.Gamma (α * n + β))⁻¹ : ℝ) : ℂ) =
        (Complex.Gamma ((α : ℂ) * n + (β : ℂ)))⁻¹ := by
      rw [Complex.ofReal_inv, ← Complex.Gamma_ofReal]
      push_cast; rfl
    rw [smul_pow, hsmul ((Real.Gamma (α * n + β))⁻¹), hG, hsmul (r ^ n), Complex.ofReal_pow]
  rw [hnorm, hmap, htsum]
  exact hpoly r hr

/-- **Algebraic decay of `E_α(t^α A)` for Hurwitz-stable finite-dimensional operators.**
For `0 < α < 1` and Hurwitz-stable `A : E →L[ℝ] E`, there exists `C > 0` such that
`‖NormedSpace.mittagLefflerOne α (t ^ α • A)‖ ≤ C / (1 + t ^ α)` for all `t ≥ 0`. -/
theorem IsHurwitzStable.exists_norm_mittagLefflerOne_le {A : E →L[ℝ] E} (hA : A.IsHurwitzStable)
    {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    ∃ C > 0, ∀ t : ℝ, 0 ≤ t →
      ‖NormedSpace.mittagLefflerOne α (t ^ α • A)‖ ≤ C / (1 + t ^ α) := by
  obtain ⟨B0, hB0, hbd⟩ := exists_norm_mittagLeffler_lhp hα0 hα1 1
  obtain ⟨C, hC, hle⟩ := norm_mittagLeffler_of_isHurwitzStable hA hα0 (β := 1) (p := 1) hB0
    (by simpa using hbd)
  refine ⟨C, hC, fun t ht ↦ ?_⟩
  simpa [NormedSpace.mittagLefflerOne_def] using hle (t ^ α) (Real.rpow_nonneg ht α)

/-- Asymptotic convergence `NormedSpace.mittagLefflerOne α (t ^ α • A) → 0` as `t → +∞` for any
`0 < α < 1` and Hurwitz-stable `A : E →L[ℝ] E`. -/
theorem IsHurwitzStable.tendsto_mittagLefflerOne_zero {A : E →L[ℝ] E} (hA : A.IsHurwitzStable)
    {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    Tendsto (fun t : ℝ ↦ NormedSpace.mittagLefflerOne α (t ^ α • A)) atTop (𝓝 0) := by
  obtain ⟨C, hC, hle⟩ := hA.exists_norm_mittagLefflerOne_le hα0 hα1
  refine squeeze_zero_norm' (a := fun t : ℝ ↦ C / (1 + t ^ α)) ?_ ?_
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    exact hle t ht
  · have htend : Tendsto (fun t : ℝ ↦ 1 + t ^ α) atTop atTop :=
      tendsto_const_nhds.add_atTop (tendsto_rpow_atTop hα0)
    simpa [div_eq_mul_inv] using (tendsto_inv_atTop_zero.comp htend).const_mul C

/-- **Quadratic decay of `E_{α, α}(t^α A)` for Hurwitz-stable finite-dimensional operators.**
For `0 < α < 1` and Hurwitz-stable `A : E →L[ℝ] E`, there exists `C > 0` such that
`‖NormedSpace.mittagLeffler α α (t ^ α • A)‖ ≤ C / (1 + t ^ α) ^ 2` for all `t ≥ 0`. -/
theorem IsHurwitzStable.exists_norm_mittagLeffler_self_le {A : E →L[ℝ] E}
    (hA : A.IsHurwitzStable) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    ∃ C > 0, ∀ t : ℝ, 0 ≤ t →
      ‖NormedSpace.mittagLeffler α α (t ^ α • A)‖ ≤ C / (1 + t ^ α) ^ 2 := by
  obtain ⟨B0, hB0, hbd⟩ := exists_norm_mittagLeffler_self_lhp_sq hα0 hα1
  obtain ⟨C, hC, hle⟩ := norm_mittagLeffler_of_isHurwitzStable hA hα0 (β := α) (p := 2) hB0 hbd
  exact ⟨C, hC, fun t ht ↦ hle (t ^ α) (Real.rpow_nonneg ht α)⟩

/-- **Global `L¹((0, ∞))` integrability of the operator resolvent kernel
`t ↦ t ^ (α - 1) * ‖NormedSpace.mittagLeffler α α (t ^ α • A)‖`** for `0 < α < 1` and any
Hurwitz-stable finite-dimensional operator `A : E →L[ℝ] E`. -/
theorem IsHurwitzStable.integrableOn_rpow_norm_mittagLeffler {A : E →L[ℝ] E}
    (hA : A.IsHurwitzStable) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    IntegrableOn (fun t : ℝ ↦ t ^ (α - 1) * ‖NormedSpace.mittagLeffler α α (t ^ α • A)‖)
      (Ioi 0) := by
  have : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  obtain ⟨C, hC, hbd⟩ := hA.exists_norm_mittagLeffler_self_le hα0 hα1
  have hcont_ml : Continuous fun r : ℝ ↦ NormedSpace.mittagLeffler α α (r • A) := by
    rw [continuous_iff_continuousAt]
    intro r₀
    have hcont_on : ContinuousOn (fun r : ℝ ↦ NormedSpace.mittagLeffler α α (r • A))
        (Icc (-(|r₀| + 1)) (|r₀| + 1)) := by
      let R : ℝ := |r₀| + 1
      have hR : 0 ≤ R := by positivity
      have hsum_maj : Summable fun n : ℕ ↦
          (‖(1 : E →L[ℝ] E)‖ + 1) *
            ((R * ‖A‖) ^ n / ‖Complex.Gamma ((α : ℂ) * n + (α : ℂ))‖) :=
        (Complex.summable_pow_div_norm_Gamma (α := (α : ℂ)) (by simpa using hα0) (α : ℂ)
          (mul_nonneg hR (norm_nonneg A))).mul_left (‖(1 : E →L[ℝ] E)‖ + 1)
      simp_rw [NormedSpace.mittagLeffler_def]
      refine continuousOn_tsum (u := fun n : ℕ ↦
          (‖(1 : E →L[ℝ] E)‖ + 1) *
            ((R * ‖A‖) ^ n / ‖Complex.Gamma ((α : ℂ) * n + (α : ℂ))‖))
        (fun n ↦ by fun_prop)
        hsum_maj fun n r hr ↦ ?_
      have hr_le : |r| ≤ R := abs_le.mpr ⟨by linarith [hr.1], by linarith [hr.2]⟩
      have hpow : ‖(r • A) ^ n‖ ≤ (‖(1 : E →L[ℝ] E)‖ + 1) * (R * ‖A‖) ^ n := by
        rw [smul_pow, norm_smul, Real.norm_eq_abs, abs_pow, mul_pow]
        rcases n with _ | m
        · simp
        · calc |r| ^ (m + 1) * ‖A ^ (m + 1)‖
              ≤ R ^ (m + 1) * ‖A‖ ^ (m + 1) :=
                mul_le_mul (pow_le_pow_left₀ (abs_nonneg r) hr_le _)
                  (norm_pow_le' A (Nat.succ_pos m)) (norm_nonneg _) (by positivity)
            _ ≤ (‖(1 : E →L[ℝ] E)‖ + 1) * (R ^ (m + 1) * ‖A‖ ^ (m + 1)) :=
              le_mul_of_one_le_left (by positivity) (by linarith [norm_nonneg (1 : E →L[ℝ] E)])
      have hG : ‖Real.Gamma (α * n + α)‖ = ‖Complex.Gamma ((α : ℂ) * n + (α : ℂ))‖ := by
        rw [← Complex.norm_real, ← Complex.Gamma_ofReal]; push_cast; rfl
      rw [norm_smul, norm_inv]
      calc ‖Real.Gamma (α * n + α)‖⁻¹ * ‖(r • A) ^ n‖
          ≤ ‖Real.Gamma (α * n + α)‖⁻¹ * ((‖(1 : E →L[ℝ] E)‖ + 1) * (R * ‖A‖) ^ n) := by
            gcongr
        _ = (‖(1 : E →L[ℝ] E)‖ + 1) *
              ((R * ‖A‖) ^ n / ‖Complex.Gamma ((α : ℂ) * n + (α : ℂ))‖) := by
            rw [hG, div_eq_mul_inv]; ring
    exact hcont_on.continuousAt (Icc_mem_nhds (by linarith [neg_le_abs r₀])
      (by linarith [le_abs_self r₀]))
  have hmeas : AEStronglyMeasurable
      (fun t : ℝ ↦ t ^ (α - 1) * ‖NormedSpace.mittagLeffler α α (t ^ α • A)‖)
      (volume.restrict (Ioi 0)) := by
    have hc : ContinuousOn
        (fun t : ℝ ↦ t ^ (α - 1) * ‖NormedSpace.mittagLeffler α α (t ^ α • A)‖) (Ioi 0) :=
      (ContinuousOn.rpow_const continuousOn_id fun t ht ↦ Or.inl (mem_Ioi.mp ht).ne').mul
        ((hcont_ml.comp (continuous_id.rpow_const fun _ ↦ Or.inr hα0.le)).norm.continuousOn)
    exact hc.aestronglyMeasurable measurableSet_Ioi
  have hIoc : IntegrableOn (fun t : ℝ ↦ t ^ (α - 1) * ‖NormedSpace.mittagLeffler α α (t ^ α • A)‖)
      (Ioc 0 1) := by
    have hpow : IntegrableOn (fun t : ℝ ↦ C * t ^ (α - 1)) (Ioc 0 1) :=
      ((intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := 1)
        (by linarith : -1 < α - 1)).1).const_mul C
    refine hpow.mono' (hmeas.mono_set Ioc_subset_Ioi_self) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg ht.1.le _) (norm_nonneg _))]
    have h1 : 1 ≤ (1 + t ^ α) ^ 2 := by nlinarith [Real.rpow_nonneg ht.1.le α]
    calc t ^ (α - 1) * ‖NormedSpace.mittagLeffler α α (t ^ α • A)‖
        ≤ t ^ (α - 1) * (C / (1 + t ^ α) ^ 2) :=
          mul_le_mul_of_nonneg_left (hbd t ht.1.le) (Real.rpow_nonneg ht.1.le _)
      _ ≤ t ^ (α - 1) * C := mul_le_mul_of_nonneg_left
          (div_le_self hC.le h1) (Real.rpow_nonneg ht.1.le _)
      _ = C * t ^ (α - 1) := mul_comm _ _
  have hIoi : IntegrableOn (fun t : ℝ ↦ t ^ (α - 1) * ‖NormedSpace.mittagLeffler α α (t ^ α • A)‖)
      (Ioi 1) := by
    have hpow : IntegrableOn (fun t : ℝ ↦ C * t ^ (-(1 + α))) (Ioi 1) :=
      (integrableOn_Ioi_rpow_of_lt (by linarith : -(1 + α) < -1) zero_lt_one).const_mul C
    refine hpow.mono' (hmeas.mono_set (Ioi_subset_Ioi zero_le_one)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 1 < t)
    have ht0 : 0 < t := zero_lt_one.trans ht
    rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg ht0.le _) (norm_nonneg _))]
    have hpow_pos : 0 < t ^ α := Real.rpow_pos_of_pos ht0 α
    have hsq : (t ^ α) ^ 2 ≤ (1 + t ^ α) ^ 2 := by nlinarith
    have hdiv : C / (1 + t ^ α) ^ 2 ≤ C / (t ^ α) ^ 2 :=
      div_le_div_of_nonneg_left hC.le (sq_pos_of_pos hpow_pos) hsq
    have hcomb : t ^ (α - 1) / (t ^ α) ^ 2 = t ^ (-(1 + α)) := by
      rw [← Real.rpow_natCast (t ^ α), ← Real.rpow_mul ht0.le, ← Real.rpow_sub ht0]
      congr 1; ring
    calc t ^ (α - 1) * ‖NormedSpace.mittagLeffler α α (t ^ α • A)‖
        ≤ t ^ (α - 1) * (C / (1 + t ^ α) ^ 2) :=
          mul_le_mul_of_nonneg_left (hbd t ht0.le) (Real.rpow_nonneg ht0.le _)
      _ ≤ t ^ (α - 1) * (C / (t ^ α) ^ 2) :=
          mul_le_mul_of_nonneg_left hdiv (Real.rpow_nonneg ht0.le _)
      _ = C * (t ^ (α - 1) / (t ^ α) ^ 2) := by ring
      _ = C * t ^ (-(1 + α)) := by rw [hcomb]
  rw [← Set.Ioc_union_Ioi_eq_Ioi zero_le_one]
  exact hIoc.union hIoi

private lemma charpoly_complexify [FiniteDimensional ℂ (TauCeti.Complexification E)]
    (T : E →L[ℝ] E) :
    (T.complexify : Module.End ℂ (TauCeti.Complexification E)).charpoly =
      (T : E →ₗ[ℝ] E).charpoly.map (algebraMap ℝ ℂ) := by
  have heq : (T.complexify : Module.End ℂ (TauCeti.Complexification E)) =
      (TauCeti.tensorEquivComplexification E).conj ((T : E →ₗ[ℝ] E).baseChange ℂ) := by
    ext z <;> simp [LinearEquiv.conj_apply]
  rw [heq, LinearEquiv.charpoly_conj, LinearMap.charpoly_baseChange]

/-- **Invertibility of `1 - c • A` for Hurwitz-stable finite-dimensional operators**
when `c ≥ 0`. -/
theorem IsHurwitzStable.isUnit_one_sub_smul {A : E →L[ℝ] E} (hA : A.IsHurwitzStable)
    {c : ℝ} (hc : 0 ≤ c) : IsUnit (1 - c • A : E →L[ℝ] E) := by
  have : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  rw [ContinuousLinearMap.isUnit_iff_isUnit_toLinearMap, LinearMap.isUnit_iff_ker_eq_bot,
    Submodule.eq_bot_iff]
  intro v hv
  by_contra hv0
  rcases eq_or_lt_of_le hc with rfl | hc_pos
  · exact hv0 (by simpa using hv)
  · have hAv : A v = c⁻¹ • v := by
      have hsub : v - c • A v = 0 := by
        simpa [sub_apply, smul_apply] using LinearMap.mem_ker.mp hv
      have hcv : c • A v = v := (sub_eq_zero.mp hsub).symm
      calc A v = c⁻¹ • (c • A v) := (inv_smul_smul₀ hc_pos.ne' (A v)).symm
        _ = c⁻¹ • v := by rw [hcv]
    have : FiniteDimensional ℝ (TauCeti.Complexification E) :=
      (TauCeti.Complexification.equivProd E).symm.toLinearEquiv.finiteDimensional
    have : FiniteDimensional ℂ (TauCeti.Complexification E) :=
      Module.Finite.of_restrictScalars_finite ℝ ℂ _
    let w : TauCeti.Complexification E := TauCeti.Complexification.ofReal v
    have hw0 : w ≠ 0 := fun hw ↦ hv0 (by simpa [w] using congrArg TauCeti.Complexification.re hw)
    have heig : Module.End.HasEigenvector
        (A.complexify : Module.End ℂ (TauCeti.Complexification E)) (c⁻¹ : ℂ) w := by
      refine ⟨Module.End.mem_eigenspace_iff.mpr ?_, hw0⟩
      change A.complexify (TauCeti.Complexification.ofReal v) =
        (c⁻¹ : ℂ) • TauCeti.Complexification.ofReal v
      rw [ContinuousLinearMap.complexify_ofReal, hAv]
      ext <;> simp
    have hroot : ((A.complexify : Module.End ℂ (TauCeti.Complexification E)).charpoly).IsRoot
        (c⁻¹ : ℂ) :=
      (Module.End.hasEigenvalue_iff_isRoot_charpoly _ _).mp
        (Module.End.hasEigenvalue_of_hasEigenvector heig)
    rw [charpoly_complexify] at hroot
    have haeval : aeval (c⁻¹ : ℂ) (A : E →ₗ[ℝ] E).charpoly = 0 := by
      simpa only [Polynomial.IsRoot.def, Polynomial.eval_map_algebraMap] using hroot
    have hre := isHurwitzStable_iff.mp hA (c⁻¹ : ℂ) haeval
    have hpos : 0 < ((c⁻¹ : ℂ)).re := by simp [hc_pos]
    linarith

/-- **Hurwitz-stability preservation under scaled resolvent transforms**
`b • ((1 - c • A)⁻¹ * A)` for `b > 0` and `c ≥ 0` on a finite-dimensional real normed space. -/
theorem IsHurwitzStable.smul_inv_one_sub_smul_mul {A : E →L[ℝ] E} (hA : A.IsHurwitzStable)
    {b c : ℝ} (hb : 0 < b) (hc : 0 ≤ c) :
    (b • ((↑(hA.isUnit_one_sub_smul hc).unit⁻¹ : E →L[ℝ] E) * A)).IsHurwitzStable := by
  have : FiniteDimensional ℝ (TauCeti.Complexification E) :=
    (TauCeti.Complexification.equivProd E).symm.toLinearEquiv.finiteDimensional
  have : FiniteDimensional ℂ (TauCeti.Complexification E) :=
    Module.Finite.of_restrictScalars_finite ℝ ℂ _
  let u : (E →L[ℝ] E)ˣ := (hA.isUnit_one_sub_smul hc).unit
  let M : E →L[ℝ] E := b • ((↑u⁻¹ : E →L[ℝ] E) * A)
  change M.IsHurwitzStable
  rw [isHurwitzStable_iff]
  intro μ hμ
  have hrootM :
      ((M.complexify : Module.End ℂ (TauCeti.Complexification E)).charpoly).IsRoot μ := by
    rw [charpoly_complexify]
    simpa only [Polynomial.IsRoot.def, Polynomial.eval_map_algebraMap] using hμ
  obtain ⟨w, hw⟩ :=
    ((Module.End.hasEigenvalue_iff_isRoot_charpoly _ _).mpr hrootM).exists_hasEigenvector
  have hw_eq : M.complexify w = μ • w := Module.End.mem_eigenspace_iff.mp hw.1
  have hw0 : w ≠ 0 := hw.2
  have huM : (1 - c • A) * M = b • A := by
    have hu_val : (u : E →L[ℝ] E) = 1 - c • A := IsUnit.unit_spec (hA.isUnit_one_sub_smul hc)
    calc (1 - c • A) * M
        = (u : E →L[ℝ] E) * (b • ((↑u⁻¹ : E →L[ℝ] E) * A)) := by rw [← hu_val]
      _ = b • (((u : E →L[ℝ] E) * (↑u⁻¹ : E →L[ℝ] E)) * A) := by
          rw [mul_smul_comm, mul_assoc]
      _ = b • A := by rw [Units.mul_inv, one_mul]
  have hcomp : (1 - c • A).complexify * M.complexify = (b • A).complexify := by
    simpa only [← complexifyAlgHom_apply, ← map_mul] using congrArg (complexifyAlgHom E) huM
  have hsmul_c : ∀ (a : ℝ) (X : TauCeti.Complexification E →L[ℂ] TauCeti.Complexification E),
      a • X = (a : ℂ) • X := fun a X ↦ by ext z <;> simp
  have h1c : (1 - c • A).complexify = 1 - (c : ℂ) • A.complexify := by
    rw [← complexifyAlgHom_apply, map_sub, map_one, map_smul, complexifyAlgHom_apply, hsmul_c]
  have hbA : (b • A).complexify = (b : ℂ) • A.complexify := by
    rw [← complexifyAlgHom_apply, map_smul, complexifyAlgHom_apply, hsmul_c]
  have hrel : ((b : ℂ) + (c : ℂ) * μ) • A.complexify w = μ • w := by
    have happ := congrArg (fun T : _ →L[ℂ] _ ↦ T w) hcomp
    simp only [mul_apply_eq_comp, hw_eq, map_smul, h1c, hbA,
      sub_apply, one_apply_eq_self, smul_apply] at happ
    rw [smul_sub, smul_smul, mul_comm μ (c : ℂ), sub_eq_iff_eq_add, ← add_smul] at happ
    exact happ.symm
  set d : ℂ := (b : ℂ) + (c : ℂ) * μ
  have hd0 : d ≠ 0 := by
    intro hd
    have hμw : μ • w = 0 := by rw [← hrel, hd, zero_smul]
    have hμ0 : μ = 0 := (smul_eq_zero.mp hμw).resolve_right hw0
    have hb0 : (b : ℂ) = 0 := by simpa [d, hμ0] using hd
    exact hb.ne' (Complex.ofReal_eq_zero.mp hb0)
  set lam : ℂ := μ / d
  have hAw : A.complexify w = lam • w := by
    calc A.complexify w = d⁻¹ • (d • A.complexify w) := (inv_smul_smul₀ hd0 _).symm
      _ = d⁻¹ • (μ • w) := by rw [hrel]
      _ = lam • w := by rw [smul_smul]; dsimp only [lam]; ring_nf
  have heigA : Module.End.HasEigenvector
      (A.complexify : Module.End ℂ (TauCeti.Complexification E)) lam w :=
    ⟨Module.End.mem_eigenspace_iff.mpr hAw, hw0⟩
  have hrootA :
      ((A.complexify : Module.End ℂ (TauCeti.Complexification E)).charpoly).IsRoot lam :=
    (Module.End.hasEigenvalue_iff_isRoot_charpoly _ _).mp
      (Module.End.hasEigenvalue_of_hasEigenvector heigA)
  rw [charpoly_complexify] at hrootA
  have hlam_re : lam.re < 0 := isHurwitzStable_iff.mp hA lam
    (by simpa only [Polynomial.IsRoot.def, Polynomial.eval_map_algebraMap] using hrootA)
  have h1c_lam : 1 - (c : ℂ) * lam = (b : ℂ) / d := by
    have hd_sub : d - (c : ℂ) * μ = (b : ℂ) := by dsimp only [d]; ring
    dsimp only [lam]
    field_simp [hd0]
    exact hd_sub
  have h1c_ne : 1 - (c : ℂ) * lam ≠ 0 := by
    rw [h1c_lam]
    exact div_ne_zero (Complex.ofReal_ne_zero.mpr hb.ne') hd0
  have hμ_eq : μ = ((b : ℂ) * lam) / (1 - (c : ℂ) * lam) := by
    rw [h1c_lam]
    dsimp only [lam]
    have hb_ne : (b : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hb.ne'
    field_simp [hd0, hb_ne]
  have hdiv_re : (((b : ℂ) * lam) / (1 - (c : ℂ) * lam)).re =
      b * (lam.re - c * Complex.normSq lam) / Complex.normSq (1 - (c : ℂ) * lam) := by
    rw [Complex.div_re, ← add_div]
    congr 1
    simp only [Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im,
      Complex.one_re, Complex.one_im, Complex.ofReal_re, Complex.ofReal_im, Complex.normSq_apply]
    ring
  rw [hμ_eq, hdiv_re]
  have hnum_neg : b * (lam.re - c * Complex.normSq lam) < 0 :=
    mul_neg_of_pos_of_neg hb (by nlinarith [Complex.normSq_nonneg lam])
  exact div_neg_of_neg_of_pos hnum_neg (Complex.normSq_pos.mpr h1c_ne)

end HurwitzDecay

end ContinuousLinearMap

namespace Matrix

section MatrixHurwitzDecay

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma toEuclideanCLM_mittagLeffler (A : Matrix ι ι ℝ) {α : ℝ} (hα : 0 < α) (β r : ℝ) :
    Matrix.toEuclideanCLM (𝕜 := ℝ) (NormedSpace.mittagLeffler α β (r • A)) =
      NormedSpace.mittagLeffler α β (r • Matrix.toEuclideanCLM (𝕜 := ℝ) A) := by
  have hsum : HasSum (fun n : ℕ ↦ (Real.Gamma (α * n + β))⁻¹ • (r • A) ^ n)
      (NormedSpace.mittagLeffler α β (r • A)) := Matrix.hasSum_mittagLeffler hα β (r • A)
  have hmap : HasSum
      (fun n : ℕ ↦ (Real.Gamma (α * n + β))⁻¹ • (r • Matrix.toEuclideanCLM (𝕜 := ℝ) A) ^ n)
      (Matrix.toEuclideanCLM (𝕜 := ℝ) (NormedSpace.mittagLeffler α β (r • A))) :=
    (hsum.map (Matrix.toEuclideanCLM (𝕜 := ℝ)) Matrix.continuous_toEuclideanCLM).congr_fun
      fun n ↦ by simp only [Function.comp_apply, map_smul, map_pow]
  rw [NormedSpace.mittagLeffler_def α β (r • Matrix.toEuclideanCLM (𝕜 := ℝ) A)]
  exact hmap.tsum_eq.symm

/-- **Operator-norm Mittag-Leffler decay for Hurwitz-stable matrices** on `EuclideanSpace ℝ ι`:
for `0 < α < 1` and Hurwitz-stable `A : Matrix ι ι ℝ`, there exists `C > 0` such that
`‖Matrix.toEuclideanCLM (𝕜 := ℝ) (NormedSpace.mittagLefflerOne α (t ^ α • A))‖ ≤ C / (1 + t ^ α)`
for all `t ≥ 0`. -/
theorem IsHurwitzStable.exists_norm_mittagLefflerOne_le {A : Matrix ι ι ℝ}
    (hA : A.IsHurwitzStable) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    ∃ C > 0, ∀ t : ℝ, 0 ≤ t →
      ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (NormedSpace.mittagLefflerOne α (t ^ α • A))‖ ≤
        C / (1 + t ^ α) := by
  obtain ⟨C, hC, hbd⟩ :=
    ((Matrix.isHurwitzStable_toEuclideanCLM_iff A).mpr hA).exists_norm_mittagLefflerOne_le hα0 hα1
  refine ⟨C, hC, fun t ht ↦ ?_⟩
  rw [NormedSpace.mittagLefflerOne_def, toEuclideanCLM_mittagLeffler A hα0 1 (t ^ α),
    ← NormedSpace.mittagLefflerOne_def]
  exact hbd t ht

/-- **Entrywise Mittag-Leffler decay for Hurwitz-stable matrices** without fixing any matrix norm
instance. -/
theorem IsHurwitzStable.exists_entry_abs_mittagLefflerOne_le {A : Matrix ι ι ℝ}
    (hA : A.IsHurwitzStable) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    ∃ C > 0, ∀ t : ℝ, 0 ≤ t → ∀ i j : ι,
      |(NormedSpace.mittagLefflerOne α (t ^ α • A)) i j| ≤ C / (1 + t ^ α) := by
  obtain ⟨C, hC, hbd⟩ := hA.exists_norm_mittagLefflerOne_le hα0 hα1
  refine ⟨C, hC, fun t ht i j ↦ ?_⟩
  let ej : EuclideanSpace ℝ ι := EuclideanSpace.single j (1 : ℝ)
  have hej_norm : ‖ej‖ = 1 := by simp [ej]
  have happly : Matrix.toEuclideanCLM (𝕜 := ℝ)
      (NormedSpace.mittagLefflerOne α (t ^ α • A)) ej i =
      (NormedSpace.mittagLefflerOne α (t ^ α • A)) i j := by
    rw [Matrix.toEuclideanCLM_apply_apply]
    simp [ej]
  calc |(NormedSpace.mittagLefflerOne α (t ^ α • A)) i j|
      = ‖Matrix.toEuclideanCLM (𝕜 := ℝ)
          (NormedSpace.mittagLefflerOne α (t ^ α • A)) ej i‖ := by
        rw [happly, Real.norm_eq_abs]
    _ ≤ ‖Matrix.toEuclideanCLM (𝕜 := ℝ)
          (NormedSpace.mittagLefflerOne α (t ^ α • A)) ej‖ :=
        PiLp.norm_apply_le _ i
    _ ≤ ‖Matrix.toEuclideanCLM (𝕜 := ℝ)
          (NormedSpace.mittagLefflerOne α (t ^ α • A))‖ * ‖ej‖ :=
        ContinuousLinearMap.le_opNorm _ _
    _ = ‖Matrix.toEuclideanCLM (𝕜 := ℝ)
          (NormedSpace.mittagLefflerOne α (t ^ α • A))‖ := by rw [hej_norm, mul_one]
    _ ≤ C / (1 + t ^ α) := hbd t ht

/-- Asymptotic convergence `NormedSpace.mittagLefflerOne α (t ^ α • A) → 0` in `Matrix ι ι ℝ` as
`t → +∞` for `0 < α < 1` and Hurwitz-stable `A`. -/
theorem IsHurwitzStable.tendsto_mittagLefflerOne_zero {A : Matrix ι ι ℝ}
    (hA : A.IsHurwitzStable) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    Tendsto (fun t : ℝ ↦ NormedSpace.mittagLefflerOne α (t ^ α • A)) atTop (𝓝 0) := by
  have ht := ((Matrix.isHurwitzStable_toEuclideanCLM_iff A).mpr hA).tendsto_mittagLefflerOne_zero
    hα0 hα1
  have hsymm := (Matrix.continuous_toEuclideanCLM_symm (ι := ι) (𝕜 := ℝ)).tendsto 0 |>.comp ht
  have hmap0 : (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ)).symm 0 = 0 := map_zero _
  rw [hmap0] at hsymm
  refine hsymm.congr fun t ↦ ?_
  rw [Function.comp_apply, NormedSpace.mittagLefflerOne_def,
    ← toEuclideanCLM_mittagLeffler A hα0 1 (t ^ α), ← NormedSpace.mittagLefflerOne_def]
  exact (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ)).symm_apply_apply _

/-- **Quadratic decay of `E_{α, α}(t^α A)` for Hurwitz-stable matrices** in operator norm on
`EuclideanSpace ℝ ι`. -/
theorem IsHurwitzStable.exists_norm_mittagLeffler_self_le {A : Matrix ι ι ℝ}
    (hA : A.IsHurwitzStable) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    ∃ C > 0, ∀ t : ℝ, 0 ≤ t →
      ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (NormedSpace.mittagLeffler α α (t ^ α • A))‖ ≤
        C / (1 + t ^ α) ^ 2 := by
  obtain ⟨C, hC, hbd⟩ :=
    ((Matrix.isHurwitzStable_toEuclideanCLM_iff A).mpr hA).exists_norm_mittagLeffler_self_le hα0 hα1
  refine ⟨C, hC, fun t ht ↦ ?_⟩
  rw [toEuclideanCLM_mittagLeffler A hα0 α (t ^ α)]
  exact hbd t ht

/-- **Invertibility of `1 - c • A` for Hurwitz-stable matrices and `c ≥ 0`.** -/
theorem IsHurwitzStable.isUnit_one_sub_smul {A : Matrix ι ι ℝ}
    (hA : A.IsHurwitzStable) {c : ℝ} (hc : 0 ≤ c) :
    IsUnit (1 - c • A) := by
  let e := Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ)
  have hu : IsUnit (e (1 - c • A)) := by
    simpa only [e, map_sub, map_one, map_smul] using
      ((Matrix.isHurwitzStable_toEuclideanCLM_iff A).mpr hA).isUnit_one_sub_smul hc
  have hu' : IsUnit (e.symm (e (1 - c • A))) := hu.map e.symm
  rwa [StarAlgEquiv.symm_apply_apply] at hu'

/-- **Hurwitz-stability preservation under scaled matrix resolvent transforms**
`b • ((1 - c • A)⁻¹ * A)` for `b > 0` and `c ≥ 0`. -/
theorem IsHurwitzStable.smul_inv_one_sub_smul_mul {A : Matrix ι ι ℝ}
    (hA : A.IsHurwitzStable) {b c : ℝ} (hb : 0 < b) (hc : 0 ≤ c) :
    (b • ((1 - c • A)⁻¹ * A)).IsHurwitzStable := by
  let e := Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ)
  have hA' : (e A).IsHurwitzStable := (Matrix.isHurwitzStable_toEuclideanCLM_iff A).mpr hA
  have hdet : IsUnit (1 - c • A).det :=
    (Matrix.isUnit_iff_isUnit_det (1 - c • A)).mp (hA.isUnit_one_sub_smul hc)
  have hmul : (1 - c • A) * (1 - c • A)⁻¹ = 1 := Matrix.mul_nonsing_inv (1 - c • A) hdet
  let u := (hA'.isUnit_one_sub_smul hc).unit
  have hu_inv : e ((1 - c • A)⁻¹) = (↑u⁻¹ : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι) := by
    have he : (u : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι) * e ((1 - c • A)⁻¹) = 1 := by
      have h1 : (u : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι) = e (1 - c • A) := by
        rw [IsUnit.unit_spec, map_sub, map_one, map_smul]
      rw [h1, ← map_mul, hmul, map_one]
    calc e ((1 - c • A)⁻¹)
        = (↑u⁻¹ : _) * ((u : _) * e ((1 - c • A)⁻¹)) := by
            rw [← mul_assoc, Units.inv_mul, one_mul]
      _ = (↑u⁻¹ : _) := by rw [he, mul_one]
  rw [← Matrix.isHurwitzStable_toEuclideanCLM_iff]
  change (e (b • ((1 - c • A)⁻¹ * A))).IsHurwitzStable
  rw [map_smul, map_mul, hu_inv]
  exact hA'.smul_inv_one_sub_smul_mul hb hc

end MatrixHurwitzDecay

end Matrix

end

