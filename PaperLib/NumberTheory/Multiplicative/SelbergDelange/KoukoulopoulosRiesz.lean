module

public import PaperLib.NumberTheory.Multiplicative.SelbergDelange.ComplexKeyhole
public import PaperLib.NumberTheory.SelbergDelange.RieszPerron
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.NumberTheory.LSeries.Basic

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.Gamma.Deligne
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Riesz--Perron Transfer, Gamma Bounds, and Inductive Differencing

This module provides the analytic transfer engine linking Perron's vertical integral for iterated
Riesz means to the Selberg--Delange Hankel expansion, together with the exact derivative recurrence
for the smooth main terms and the one-step real Riesz differencing lemma.

## Main declarations

- **Gamma identities and bounds**:
  `PaperLib.sub_one_div_Gamma`, `PaperLib.exists_norm_inv_Gamma_le_on_closedBall`.
- **Smooth Selberg--Delange main terms and derivative recurrence**:
  `PaperLib.taylorCoeff`, `PaperLib.sdMainTerm`, `PaperLib.taylorCoeff_recurrence`,
  `PaperLib.hasDerivAt_sdMainTerm`, `PaperLib.hasDerivAt_sdMainTerm_self`,
  `PaperLib.norm_deriv_sdMainTerm_le`.
- **Perron--keyhole--Hankel transfer at Riesz level $m$**:
  `PaperLib.norm_rieszMeanC_sub_sdMainTerm_le`.
- **Real Riesz differencing**:
  `PaperLib.abs_rieszMean_sub_le_of_succ`.
-/

public section

open scoped ComplexOrder Topology
open Complex Filter Finset MeasureTheory

namespace PaperLib

/-! ### Complex Gamma Recurrence and Compact Reciprocal Bound -/

/-- Exact reciprocal Gamma recurrence $(z - 1) / \Gamma(z) = 1 / \Gamma(z - 1)$ valid for every
$z \in \mathbb{C}$, including all poles $z \in \mathbb{Z}_{\le 0}$ under Lean's `· / 0 = 0`
convention. -/
theorem sub_one_div_Gamma (z : ℂ) :
    (z - 1) / Complex.Gamma z = 1 / Complex.Gamma (z - 1) := by
  by_cases hneg : ∃ m : ℕ, z - 1 = -(m : ℂ)
  · rcases hneg with ⟨m, hm⟩
    rw [hm, Complex.Gamma_neg_nat_eq_zero m, div_zero]
    rcases m with _ | m
    · simp
    · have hz : z = -(m : ℂ) := by
        have : z = (z - 1) + 1 := by ring
        rw [this, hm]; push_cast; ring
      rw [hz, Complex.Gamma_neg_nat_eq_zero m, div_zero]
  · have hne0 : z - 1 ≠ 0 := by
      intro h0
      exact hneg ⟨0, by simpa using h0⟩
    have hGne : Complex.Gamma (z - 1) ≠ 0 :=
      Complex.Gamma_ne_zero fun m ↦ by
        intro hm
        exact hneg ⟨m, hm⟩
    have hrec : Complex.Gamma z = (z - 1) * Complex.Gamma (z - 1) := by
      have : z = (z - 1) + 1 := by ring
      conv_lhs => rw [this]
      exact Complex.Gamma_add_one (z - 1) hne0
    rw [hrec, div_mul_eq_div_div, div_self hne0]

/-- Uniform upper bound for $\|1 / \Gamma(z)\|$ on every closed disk $\|z\| \le R$ in $\mathbb{C}$,
obtained by combining continuity of $\Gamma^{-1}$ on $\mathrm{Re}(z) \ge 1/2$ with Euler's
reflection formula $\Gamma(z)^{-1} = \Gamma(1 - z) \sin(\pi z) / \pi$ on $\mathrm{Re}(z) \le 1/2$.
-/
theorem exists_norm_inv_Gamma_le_on_closedBall (R : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ z : ℂ, ‖z‖ ≤ R → ‖(Complex.Gamma z)⁻¹‖ ≤ C := by
  let R₀ : ℝ := max R 1
  let K₁ : Set ℂ := Metric.closedBall (0 : ℂ) R₀ ∩ {z : ℂ | (1 / 2 : ℝ) ≤ z.re}
  let K₂ : Set ℂ := Metric.closedBall (0 : ℂ) R₀ ∩ {z : ℂ | z.re ≤ (1 / 2 : ℝ)}
  have hK₁_comp : IsCompact K₁ :=
    (isCompact_closedBall (0 : ℂ) R₀).inter_right
      (isClosed_le continuous_const Complex.continuous_re)
  have hK₂_comp : IsCompact K₂ :=
    (isCompact_closedBall (0 : ℂ) R₀).inter_right
      (isClosed_le Complex.continuous_re continuous_const)
  have hcont₁ : ContinuousOn (fun z : ℂ ↦ ‖(Complex.Gamma z)⁻¹‖) K₁ := by
    refine ContinuousOn.norm (ContinuousOn.inv₀ ?_ ?_)
    · intro z hz
      have hz2 : (1 / 2 : ℝ) ≤ z.re := hz.2
      have hre : (0 : ℝ) < z.re := by linarith
      refine (Complex.differentiableAt_Gamma z fun m hm ↦ ?_).continuousAt.continuousWithinAt
      have hre0 : z.re = -(m : ℝ) := by rw [hm]; simp
      linarith [Nat.cast_nonneg (α := ℝ) m]
    · intro z hz
      have hz2 : (1 / 2 : ℝ) ≤ z.re := hz.2
      exact Complex.Gamma_ne_zero_of_re_pos (by linarith)
  have hcont₂ : ContinuousOn
      (fun z : ℂ ↦ ‖Complex.Gamma (1 - z) * Complex.sin ((Real.pi : ℂ) * z) / (Real.pi : ℂ)‖)
      K₂ := by
    refine ContinuousOn.norm ((ContinuousOn.mul ?_ ?_).div_const _)
    · intro z hz
      have hz2 : z.re ≤ (1 / 2 : ℝ) := hz.2
      have hre : (0 : ℝ) < (1 - z).re := by simp; linarith
      have hd : DifferentiableAt ℂ Complex.Gamma (1 - z) :=
        Complex.differentiableAt_Gamma (1 - z) fun m hm ↦ by
          have hre0 : (1 - z).re = -(m : ℝ) := by rw [hm]; simp
          linarith [Nat.cast_nonneg (α := ℝ) m]
      exact (hd.comp z ((differentiableAt_const 1).sub differentiableAt_id)).continuousAt
        |>.continuousWithinAt
    · exact (Complex.continuous_sin.comp (continuous_const.mul continuous_id)).continuousOn
  obtain ⟨M₁, hM₁⟩ := hK₁_comp.bddAbove_image hcont₁
  obtain ⟨M₂, hM₂⟩ := hK₂_comp.bddAbove_image hcont₂
  let C : ℝ := max (max M₁ M₂) 0 + 1
  refine ⟨C, by positivity, fun z hz ↦ ?_⟩
  have hz_ball : z ∈ Metric.closedBall (0 : ℂ) R₀ := by
    rw [Metric.mem_closedBall, dist_zero_right]
    exact hz.trans (le_max_left R 1)
  rcases le_total (1 / 2 : ℝ) z.re with hge | hle
  · have hmem : z ∈ K₁ := ⟨hz_ball, hge⟩
    have h1 : ‖(Complex.Gamma z)⁻¹‖ ≤ M₁ := hM₁ ⟨z, hmem, rfl⟩
    exact h1.trans (by linarith [le_max_left M₁ M₂, le_max_left (max M₁ M₂) 0])
  · have hmem : z ∈ K₂ := ⟨hz_ball, hle⟩
    have hrefl : (Complex.Gamma z)⁻¹ =
        Complex.Gamma (1 - z) * Complex.sin ((Real.pi : ℂ) * z) / (Real.pi : ℂ) := by
      have hG1z : Complex.Gamma (1 - z) ≠ 0 :=
        Complex.Gamma_ne_zero_of_re_pos (by simp; linarith)
      by_cases hGz : Complex.Gamma z = 0
      · have hneg : ∃ m : ℕ, z = -(m : ℂ) := by
          by_contra hall
          push Not at hall
          exact Complex.Gamma_ne_zero hall hGz
        rcases hneg with ⟨m, rfl⟩
        rw [hGz, inv_zero]
        have hsin : Complex.sin ((Real.pi : ℂ) * (-(m : ℂ))) = 0 := by
          rw [mul_neg, Complex.sin_neg, mul_comm, Complex.sin_nat_mul_pi, neg_zero]
        rw [hsin, mul_zero, zero_div]
      · have hmul := Complex.Gamma_mul_Gamma_one_sub z
        have hsin_ne : Complex.sin ((Real.pi : ℂ) * z) ≠ 0 := by
          intro h0
          rw [h0, div_zero] at hmul
          exact mul_ne_zero hGz hG1z hmul
        have hpi_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
        rw [inv_eq_iff_eq_inv, inv_div]
        field_simp [hGz, hG1z, hsin_ne, hpi_ne] at hmul ⊢
        linear_combination hmul
    rw [hrefl]
    have h2 : ‖Complex.Gamma (1 - z) * Complex.sin ((Real.pi : ℂ) * z) / (Real.pi : ℂ)‖ ≤ M₂ :=
      hM₂ ⟨z, hmem, rfl⟩
    exact h2.trans (by linarith [le_max_right M₁ M₂, le_max_left (max M₁ M₂) 0])

/-! ### Smooth Selberg--Delange Main Terms and Exact Derivative Identity -/

/-- The $j$-th Taylor coefficient $H^{(j)}(1) / j!$ of a holomorphic function at $s = 1$. -/
noncomputable def taylorCoeff (H : ℂ → ℂ) (j : ℕ) : ℂ :=
  iteratedDeriv j H 1 / (j.factorial : ℂ)

/-- Unfolding equation for `taylorCoeff`. -/
theorem taylorCoeff_def (H : ℂ → ℂ) (j : ℕ) :
    taylorCoeff H j = iteratedDeriv j H 1 / (j.factorial : ℂ) := by rfl

/-- Smooth Selberg--Delange main term at Riesz level $r$ and truncation order $N$:
$M_{r, N}(b, \alpha; y) = y^{r + 1} \sum_{j = 0}^N b_j (\log y)^{\alpha - j - 1} /
\Gamma(\alpha - j)$. -/
noncomputable def sdMainTerm (b : ℕ → ℂ) (α : ℂ) (r N : ℕ) (y : ℝ) : ℂ :=
  (y : ℂ) ^ (r + 1) *
    ∑ j ∈ Finset.range (N + 1),
      b j * (Real.log y : ℂ) ^ (α - (j : ℂ) - 1) / Complex.Gamma (α - (j : ℂ))

/-- Unfolding equation for `sdMainTerm`. -/
theorem sdMainTerm_def (b : ℕ → ℂ) (α : ℂ) (r N : ℕ) (y : ℝ) :
    sdMainTerm b α r N y =
      (y : ℂ) ^ (r + 1) *
        ∑ j ∈ Finset.range (N + 1),
          b j * (Real.log y : ℂ) ^ (α - (j : ℂ) - 1) / Complex.Gamma (α - (j : ℂ)) := by rfl

/-- Exact recurrence for Taylor coefficients at $s = 1$ under $H_0(s) = ((r + 2) + (s - 1)) H_1(s)$.
-/
theorem taylorCoeff_recurrence {H₀ H₁ : ℂ → ℂ} {r : ℕ}
    (hH₁ : AnalyticAt ℂ H₁ 1)
    (heq : ∀ᶠ s in 𝓝 (1 : ℂ), H₀ s = (((r + 2 : ℕ) : ℂ) + (s - 1)) * H₁ s) :
    taylorCoeff H₀ 0 = ((r + 2 : ℕ) : ℂ) * taylorCoeff H₁ 0 ∧
      ∀ j : ℕ, taylorCoeff H₀ (j + 1) =
        ((r + 2 : ℕ) : ℂ) * taylorCoeff H₁ (j + 1) + taylorCoeff H₁ j := by
  let L : ℂ → ℂ := fun s ↦ ((r + 2 : ℕ) : ℂ) + (s - 1)
  have hL0 : iteratedDeriv 0 L 1 = ((r + 2 : ℕ) : ℂ) := by simp [L]
  have hL1 : iteratedDeriv 1 L 1 = 1 := by
    rw [iteratedDeriv_one]
    have hd : HasDerivAt L 1 1 := by
      have h1 := ((hasDerivAt_id (1 : ℂ)).sub_const (1 : ℂ)).const_add ((r + 2 : ℕ) : ℂ)
      exact h1
    exact hd.deriv
  have hL2 : ∀ k : ℕ, 2 ≤ k → iteratedDeriv k L 1 = 0 := by
    intro k hk
    obtain ⟨m, rfl⟩ : ∃ m, k = m + 2 := ⟨k - 2, by omega⟩
    rw [show m + 2 = (m + 1) + 1 by omega, iteratedDeriv_succ']
    have hderiv : deriv L = fun _ : ℂ ↦ (1 : ℂ) := by
      ext z
      exact (((hasDerivAt_id z).sub_const (1 : ℂ)).const_add ((r + 2 : ℕ) : ℂ)).deriv
    rw [hderiv, iteratedDeriv_succ']
    have hderiv0 : deriv (fun _ : ℂ ↦ (1 : ℂ)) = (0 : ℂ → ℂ) := by
      ext z; exact deriv_const z (1 : ℂ)
    rw [hderiv0, iteratedDeriv_const_zero]
  have hL_cd : ∀ n : ℕ, ContDiffAt ℂ (n : WithTop ℕ∞) L 1 := fun n ↦
    (contDiffAt_const.add (contDiffAt_id.sub contDiffAt_const))
  have hH₁_cd : ∀ n : ℕ, ContDiffAt ℂ (n : WithTop ℕ∞) H₁ 1 := fun n ↦
    hH₁.contDiffAt.of_le le_top
  constructor
  · simp only [taylorCoeff, iteratedDeriv_zero, Nat.factorial_zero, Nat.cast_one, div_one]
    have h1 := Filter.Eventually.self_of_nhds heq
    simpa using h1
  · intro j
    have hev : iteratedDeriv (j + 1) H₀ 1 = iteratedDeriv (j + 1) (L * H₁) 1 :=
      Filter.EventuallyEq.iteratedDeriv_eq (j + 1) (heq : H₀ =ᶠ[𝓝 (1 : ℂ)] (L * H₁))
    rw [taylorCoeff, taylorCoeff, taylorCoeff, hev,
      iteratedDeriv_mul (hL_cd (j + 1)) (hH₁_cd (j + 1))]
    have hsum_collapse :
        ∑ k ∈ Finset.range (j + 2),
          ((j + 1).choose k : ℂ) * iteratedDeriv k L 1 * iteratedDeriv (j + 1 - k) H₁ 1 =
        ((r + 2 : ℕ) : ℂ) * iteratedDeriv (j + 1) H₁ 1 +
          ((j + 1 : ℕ) : ℂ) * iteratedDeriv j H₁ 1 := by
      rw [Finset.sum_range_succ', Finset.sum_range_succ']
      have hrest : ∑ k ∈ Finset.range j,
          ((j + 1).choose (k + 2) : ℂ) * iteratedDeriv (k + 2) L 1 *
            iteratedDeriv (j + 1 - (k + 2)) H₁ 1 = 0 :=
        Finset.sum_eq_zero fun k _ ↦ by rw [hL2 (k + 2) (by omega), mul_zero, zero_mul]
      rw [hrest, zero_add, Nat.choose_zero_right, Nat.choose_one_right, hL0, hL1]
      simp only [Nat.cast_one, one_mul, mul_one, Nat.sub_zero, Nat.add_sub_cancel]
      ring
    rw [hsum_collapse, add_div]
    have hfac : (((j + 1).factorial : ℕ) : ℂ) = ((j + 1 : ℕ) : ℂ) * (j.factorial : ℂ) := by
      rw [Nat.factorial_succ, Nat.cast_mul]
    have hne : ((j + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero j)
    rw [mul_div_assoc]
    congr 1
    rw [hfac, mul_div_mul_left _ _ hne]

private lemma hasDerivAt_ofReal_pow_mul_log_cpow (r : ℕ) (w : ℂ) {y : ℝ} (hy : 1 < y) :
    HasDerivAt
      (fun t : ℝ ↦ (t : ℂ) ^ (r + 1) * (Real.log t : ℂ) ^ w)
      (((r + 1 : ℕ) : ℂ) * (y : ℂ) ^ r * (Real.log y : ℂ) ^ w +
        w * (y : ℂ) ^ r * (Real.log y : ℂ) ^ (w - 1)) y := by
  have hy_pos : 0 < y := zero_lt_one.trans hy
  have hlog_pos : 0 < Real.log y := Real.log_pos hy
  have hd1 : HasDerivAt (fun t : ℝ ↦ (t : ℂ) ^ (r + 1))
      (((r + 1 : ℕ) : ℂ) * (y : ℂ) ^ r) y := by
    have h := (hasDerivAt_pow (r + 1) y).ofReal_comp
    simpa [Complex.ofReal_pow, Complex.ofReal_mul, Complex.ofReal_natCast] using h
  have hslit : (Real.log y : ℂ) ∈ Complex.slitPlane := Or.inl (by simpa using hlog_pos)
  have hd2 : HasDerivAt (fun t : ℝ ↦ (Real.log t : ℂ) ^ w)
      (w * (Real.log y : ℂ) ^ (w - 1) * ((y⁻¹ : ℝ) : ℂ)) y := by
    have hcp : HasDerivAt (fun z : ℂ ↦ z ^ w)
        (w * (Real.log y : ℂ) ^ (w - 1)) (Real.log y : ℂ) := by
      simpa using (hasDerivAt_id (Real.log y : ℂ)).cpow_const (c := w) hslit
    simpa [Function.comp_def, Complex.real_smul, mul_comm, mul_assoc] using
      hcp.comp_ofReal.scomp y (Real.hasDerivAt_log hy_pos.ne')
  have hprod := hd1.mul hd2
  refine hprod.congr_deriv ?_
  have hyc_ne : (y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hy_pos.ne'
  rw [Complex.ofReal_inv, pow_succ]
  field_simp [hyc_ne]

/-- Exact derivative identity relating `sdMainTerm` at Riesz level `r + 1` to level `r` plus the
single boundary term at $j = N + 1$. -/
theorem hasDerivAt_sdMainTerm {b_r b_succ : ℕ → ℂ} {α : ℂ} {r N : ℕ}
    (hb0 : b_r 0 = ((r + 2 : ℕ) : ℂ) * b_succ 0)
    (hb_succ : ∀ j : ℕ, b_r (j + 1) = ((r + 2 : ℕ) : ℂ) * b_succ (j + 1) + b_succ j)
    {y : ℝ} (hy : 1 < y) :
    HasDerivAt (sdMainTerm b_succ α (r + 1) N)
      (sdMainTerm b_r α r N y +
        b_succ N * (y : ℂ) ^ (r + 1) *
          (Real.log y : ℂ) ^ (α - ((N + 1 : ℕ) : ℂ) - 1) /
          Complex.Gamma (α - ((N + 1 : ℕ) : ℂ))) y := by
  have hfun : sdMainTerm b_succ α (r + 1) N = fun t : ℝ ↦
      ∑ j ∈ Finset.range (N + 1),
        (b_succ j / Complex.Gamma (α - (j : ℂ))) *
          ((t : ℂ) ^ (r + 2) * (Real.log t : ℂ) ^ (α - (j : ℂ) - 1)) := by
    ext t
    simp only [sdMainTerm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  rw [hfun]
  have hsum_deriv : HasDerivAt
      (fun t : ℝ ↦ ∑ j ∈ Finset.range (N + 1),
        (b_succ j / Complex.Gamma (α - (j : ℂ))) *
          ((t : ℂ) ^ (r + 2) * (Real.log t : ℂ) ^ (α - (j : ℂ) - 1)))
      (∑ j ∈ Finset.range (N + 1),
        (b_succ j / Complex.Gamma (α - (j : ℂ))) *
          (((r + 2 : ℕ) : ℂ) * (y : ℂ) ^ (r + 1) * (Real.log y : ℂ) ^ (α - (j : ℂ) - 1) +
            (α - (j : ℂ) - 1) * (y : ℂ) ^ (r + 1) *
              (Real.log y : ℂ) ^ (α - (j : ℂ) - 1 - 1))) y := by
    refine HasDerivAt.fun_sum fun j _ ↦ ?_
    exact (hasDerivAt_ofReal_pow_mul_log_cpow (r + 1) (α - (j : ℂ) - 1) hy).const_mul _
  refine hsum_deriv.congr_deriv ?_
  let T : ℕ → ℂ := fun j ↦
    (y : ℂ) ^ (r + 1) * (Real.log y : ℂ) ^ (α - (j : ℂ) - 1) / Complex.Gamma (α - (j : ℂ))
  have hterm : ∀ j : ℕ,
      (b_succ j / Complex.Gamma (α - (j : ℂ))) *
        (((r + 2 : ℕ) : ℂ) * (y : ℂ) ^ (r + 1) * (Real.log y : ℂ) ^ (α - (j : ℂ) - 1) +
          (α - (j : ℂ) - 1) * (y : ℂ) ^ (r + 1) * (Real.log y : ℂ) ^ (α - (j : ℂ) - 1 - 1)) =
      ((r + 2 : ℕ) : ℂ) * b_succ j * T j + b_succ j * T (j + 1) := by
    intro j
    have hrec : (α - (j : ℂ) - 1) / Complex.Gamma (α - (j : ℂ)) =
        1 / Complex.Gamma (α - ((j + 1 : ℕ) : ℂ)) := by
      rw [sub_one_div_Gamma (α - (j : ℂ))]
      congr 2; push_cast; ring
    have hexp : α - (j : ℂ) - 1 - 1 = α - ((j + 1 : ℕ) : ℂ) - 1 := by push_cast; ring
    dsimp only [T]
    rw [mul_add, hexp]
    congr 1
    · ring
    · calc (b_succ j / Complex.Gamma (α - (j : ℂ))) *
            ((α - (j : ℂ) - 1) * (y : ℂ) ^ (r + 1) *
              (Real.log y : ℂ) ^ (α - ((j + 1 : ℕ) : ℂ) - 1))
        _ = b_succ j * ((α - (j : ℂ) - 1) / Complex.Gamma (α - (j : ℂ))) *
              ((y : ℂ) ^ (r + 1) * (Real.log y : ℂ) ^ (α - ((j + 1 : ℕ) : ℂ) - 1)) := by ring
        _ = b_succ j * (1 / Complex.Gamma (α - ((j + 1 : ℕ) : ℂ))) *
              ((y : ℂ) ^ (r + 1) * (Real.log y : ℂ) ^ (α - ((j + 1 : ℕ) : ℂ) - 1)) := by
              rw [hrec]
        _ = b_succ j *
              ((y : ℂ) ^ (r + 1) * (Real.log y : ℂ) ^ (α - ((j + 1 : ℕ) : ℂ) - 1) /
                Complex.Gamma (α - ((j + 1 : ℕ) : ℂ))) := by ring
  simp_rw [hterm]
  rw [Finset.sum_add_distrib]
  have h1 : ∑ j ∈ Finset.range (N + 1), ((r + 2 : ℕ) : ℂ) * b_succ j * T j =
      ((r + 2 : ℕ) : ℂ) * b_succ 0 * T 0 +
        ∑ j ∈ Finset.range N, ((r + 2 : ℕ) : ℂ) * b_succ (j + 1) * T (j + 1) := by
    rw [Finset.sum_range_succ']
    ring
  have h2 : ∑ j ∈ Finset.range (N + 1), b_succ j * T (j + 1) =
      (∑ j ∈ Finset.range N, b_succ j * T (j + 1)) + b_succ N * T (N + 1) :=
    Finset.sum_range_succ _ N
  have hrhs : sdMainTerm b_r α r N y =
      b_r 0 * T 0 + ∑ j ∈ Finset.range N, b_r (j + 1) * T (j + 1) := by
    rw [sdMainTerm, Finset.mul_sum, Finset.sum_range_succ']
    have hcongr : ∀ j : ℕ,
        (y : ℂ) ^ (r + 1) *
          (b_r j * (Real.log y : ℂ) ^ (α - (j : ℂ) - 1) / Complex.Gamma (α - (j : ℂ))) =
        b_r j * T j := fun j ↦ by dsimp only [T]; ring
    simp_rw [hcongr]
    ring
  rw [h1, h2, hrhs, hb0]
  have hmid :
      (∑ j ∈ Finset.range N, ((r + 2 : ℕ) : ℂ) * b_succ (j + 1) * T (j + 1)) +
        (∑ j ∈ Finset.range N, b_succ j * T (j + 1)) =
      ∑ j ∈ Finset.range N, b_r (j + 1) * T (j + 1) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hb_succ j]; ring
  have hlast : b_succ N * T (N + 1) =
      b_succ N * (y : ℂ) ^ (r + 1) *
        (Real.log y : ℂ) ^ (α - ((N + 1 : ℕ) : ℂ) - 1) /
        Complex.Gamma (α - ((N + 1 : ℕ) : ℂ)) := by
    dsimp only [T]; ring
  rw [← hlast]
  linear_combination hmid

/-- Derivative formula and norm bound for `sdMainTerm b α r N` itself at $y > e$. -/
theorem hasDerivAt_sdMainTerm_self (b : ℕ → ℂ) (α : ℂ) (r N : ℕ) {y : ℝ} (hy : 1 < y) :
    HasDerivAt (sdMainTerm b α r N)
      ((y : ℂ) ^ r * ∑ j ∈ Finset.range (N + 1),
        b j *
          (((r + 1 : ℕ) : ℂ) * (Real.log y : ℂ) ^ (α - (j : ℂ) - 1) /
              Complex.Gamma (α - (j : ℂ)) +
            (Real.log y : ℂ) ^ (α - (j : ℂ) - 2) / Complex.Gamma (α - (j : ℂ) - 1))) y := by
  have hfun : sdMainTerm b α r N = fun t : ℝ ↦
      ∑ j ∈ Finset.range (N + 1),
        (b j / Complex.Gamma (α - (j : ℂ))) *
          ((t : ℂ) ^ (r + 1) * (Real.log t : ℂ) ^ (α - (j : ℂ) - 1)) := by
    ext t; simp only [sdMainTerm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hfun]
  have hd : HasDerivAt
      (fun t : ℝ ↦ ∑ j ∈ Finset.range (N + 1),
        (b j / Complex.Gamma (α - (j : ℂ))) *
          ((t : ℂ) ^ (r + 1) * (Real.log t : ℂ) ^ (α - (j : ℂ) - 1)))
      (∑ j ∈ Finset.range (N + 1),
        (b j / Complex.Gamma (α - (j : ℂ))) *
          (((r + 1 : ℕ) : ℂ) * (y : ℂ) ^ r * (Real.log y : ℂ) ^ (α - (j : ℂ) - 1) +
            (α - (j : ℂ) - 1) * (y : ℂ) ^ r * (Real.log y : ℂ) ^ (α - (j : ℂ) - 1 - 1))) y := by
    refine HasDerivAt.fun_sum fun j _ ↦ ?_
    exact (hasDerivAt_ofReal_pow_mul_log_cpow r (α - (j : ℂ) - 1) hy).const_mul _
  refine hd.congr_deriv ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hrec := sub_one_div_Gamma (α - (j : ℂ))
  have hexp : α - (j : ℂ) - 1 - 1 = α - (j : ℂ) - 2 := by ring
  rw [hexp, mul_add]
  calc (b j / Complex.Gamma (α - (j : ℂ))) *
          (((r + 1 : ℕ) : ℂ) * (y : ℂ) ^ r * (Real.log y : ℂ) ^ (α - (j : ℂ) - 1)) +
        (b j / Complex.Gamma (α - (j : ℂ))) *
          ((α - (j : ℂ) - 1) * (y : ℂ) ^ r * (Real.log y : ℂ) ^ (α - (j : ℂ) - 2))
    _ = (y : ℂ) ^ r * (b j * (((r + 1 : ℕ) : ℂ) *
          (Real.log y : ℂ) ^ (α - (j : ℂ) - 1) / Complex.Gamma (α - (j : ℂ)))) +
        (y : ℂ) ^ r * (b j * (((α - (j : ℂ) - 1) / Complex.Gamma (α - (j : ℂ))) *
          (Real.log y : ℂ) ^ (α - (j : ℂ) - 2))) := by ring
    _ = (y : ℂ) ^ r * (b j * (((r + 1 : ℕ) : ℂ) *
          (Real.log y : ℂ) ^ (α - (j : ℂ) - 1) / Complex.Gamma (α - (j : ℂ)))) +
        (y : ℂ) ^ r * (b j * ((1 / Complex.Gamma (α - (j : ℂ) - 1)) *
          (Real.log y : ℂ) ^ (α - (j : ℂ) - 2))) := by rw [hrec]
    _ = (y : ℂ) ^ r * (b j * (((r + 1 : ℕ) : ℂ) *
          (Real.log y : ℂ) ^ (α - (j : ℂ) - 1) / Complex.Gamma (α - (j : ℂ)) +
          (Real.log y : ℂ) ^ (α - (j : ℂ) - 2) / Complex.Gamma (α - (j : ℂ) - 1))) := by ring

/-- Uniform derivative norm bound for `sdMainTerm b α r N` on $y \ge e$. -/
theorem norm_deriv_sdMainTerm_le {b : ℕ → ℂ} {α : ℂ} {r N : ℕ} {C_Γ y : ℝ}
    (_hCΓ : 0 ≤ C_Γ) (hy : Real.exp 1 ≤ y)
    (hΓ : ∀ j ≤ N + 1, ‖(Complex.Gamma (α - (j : ℂ)))⁻¹‖ ≤ C_Γ) :
    ‖deriv (sdMainTerm b α r N) y‖ ≤
      ((r : ℝ) + 2) * C_Γ * y ^ r *
        ∑ j ∈ Finset.range (N + 1), ‖b j‖ * (Real.log y) ^ (α.re - (j : ℝ) - 1) := by
  have hy1 : 1 < y := (Real.one_lt_exp_iff.mpr zero_lt_one).trans_le hy
  have hy_pos : 0 < y := zero_lt_one.trans hy1
  have hlog1 : (1 : ℝ) ≤ Real.log y := by
    rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) hy
  have hlog_pos : 0 < Real.log y := zero_lt_one.trans_le hlog1
  rw [(hasDerivAt_sdMainTerm_self b α r N hy1).deriv, norm_mul, norm_pow, Complex.norm_real,
    Real.norm_of_nonneg hy_pos.le]
  calc y ^ r * ‖∑ j ∈ Finset.range (N + 1), b j *
          (((r + 1 : ℕ) : ℂ) * (Real.log y : ℂ) ^ (α - (j : ℂ) - 1) /
              Complex.Gamma (α - (j : ℂ)) +
            (Real.log y : ℂ) ^ (α - (j : ℂ) - 2) / Complex.Gamma (α - (j : ℂ) - 1))‖
    _ ≤ y ^ r * ∑ j ∈ Finset.range (N + 1),
          ‖b j * (((r + 1 : ℕ) : ℂ) * (Real.log y : ℂ) ^ (α - (j : ℂ) - 1) /
              Complex.Gamma (α - (j : ℂ)) +
            (Real.log y : ℂ) ^ (α - (j : ℂ) - 2) / Complex.Gamma (α - (j : ℂ) - 1))‖ :=
        mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
    _ ≤ y ^ r * ∑ j ∈ Finset.range (N + 1),
          (((r : ℝ) + 2) * C_Γ * (‖b j‖ * (Real.log y) ^ (α.re - (j : ℝ) - 1))) := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j hj ↦ ?_) (by positivity)
        have hj_le : j ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        rw [norm_mul]
        have h1 : ‖((r + 1 : ℕ) : ℂ) * (Real.log y : ℂ) ^ (α - (j : ℂ) - 1) /
            Complex.Gamma (α - (j : ℂ))‖ ≤
            ((r : ℝ) + 1) * C_Γ * (Real.log y) ^ (α.re - (j : ℝ) - 1) := by
          rw [div_eq_mul_inv, norm_mul, norm_mul, Complex.norm_natCast,
            Complex.norm_cpow_eq_rpow_re_of_pos hlog_pos]
          simp only [Complex.sub_re, Complex.natCast_re, Complex.one_re, Nat.cast_add, Nat.cast_one]
          have hG := hΓ j (by omega)
          calc ((r : ℝ) + 1) * (Real.log y) ^ (α.re - (j : ℝ) - 1) *
                ‖(Complex.Gamma (α - (j : ℂ)))⁻¹‖
            _ ≤ ((r : ℝ) + 1) * (Real.log y) ^ (α.re - (j : ℝ) - 1) * C_Γ :=
                mul_le_mul_of_nonneg_left hG (by positivity)
            _ = ((r : ℝ) + 1) * C_Γ * (Real.log y) ^ (α.re - (j : ℝ) - 1) := by ring
        have h2 : ‖(Real.log y : ℂ) ^ (α - (j : ℂ) - 2) /
            Complex.Gamma (α - (j : ℂ) - 1)‖ ≤
            C_Γ * (Real.log y) ^ (α.re - (j : ℝ) - 1) := by
          rw [div_eq_mul_inv, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hlog_pos]
          have hre : (α - (j : ℂ) - 2).re = α.re - (j : ℝ) - 2 := by simp
          rw [hre]
          have hG : ‖(Complex.Gamma (α - (j : ℂ) - 1))⁻¹‖ ≤ C_Γ := by
            have := hΓ (j + 1) (by omega)
            rwa [show α - ((j + 1 : ℕ) : ℂ) = α - (j : ℂ) - 1 by push_cast; ring] at this
          have hpow : (Real.log y) ^ (α.re - (j : ℝ) - 2) ≤
              (Real.log y) ^ (α.re - (j : ℝ) - 1) :=
            Real.rpow_le_rpow_of_exponent_le hlog1 (by linarith)
          calc (Real.log y) ^ (α.re - (j : ℝ) - 2) * ‖(Complex.Gamma (α - (j : ℂ) - 1))⁻¹‖
            _ ≤ (Real.log y) ^ (α.re - (j : ℝ) - 1) * C_Γ :=
                mul_le_mul hpow hG (norm_nonneg _) (by positivity)
            _ = C_Γ * (Real.log y) ^ (α.re - (j : ℝ) - 1) := by ring
        have hsum := (norm_add_le _ _).trans (add_le_add h1 h2)
        have hcomb : ((r : ℝ) + 1) * C_Γ * (Real.log y) ^ (α.re - (j : ℝ) - 1) +
            C_Γ * (Real.log y) ^ (α.re - (j : ℝ) - 1) =
            ((r : ℝ) + 2) * C_Γ * (Real.log y) ^ (α.re - (j : ℝ) - 1) := by ring
        rw [hcomb] at hsum
        calc ‖b j‖ * ‖_‖ ≤ ‖b j‖ * (((r : ℝ) + 2) * C_Γ * (Real.log y) ^ (α.re - (j : ℝ) - 1)) :=
              mul_le_mul_of_nonneg_left hsum (norm_nonneg _)
          _ = ((r : ℝ) + 2) * C_Γ * (‖b j‖ * (Real.log y) ^ (α.re - (j : ℝ) - 1)) := by ring
    _ = ((r : ℝ) + 2) * C_Γ * y ^ r *
          ∑ j ∈ Finset.range (N + 1), ‖b j‖ * (Real.log y) ^ (α.re - (j : ℝ) - 1) := by
        rw [← Finset.mul_sum]; ring

/-! ### Perron--Keyhole--Hankel Transfer at Riesz Level `m` -/

private lemma integral_Ioi_rpow_neg_succ_le {m : ℕ} (hm : 1 ≤ m) {T : ℝ} (hT : 0 < T) :
    ∫ t in Set.Ioi T, t ^ (-((m + 1 : ℕ) : ℝ)) ≤ T ^ (-(m : ℝ)) := by
  have hexp : (-((m + 1 : ℕ) : ℝ)) < -1 := by
    have : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    push_cast; linarith
  rw [integral_Ioi_rpow_of_lt hexp hT]
  have h1 : -((m + 1 : ℕ) : ℝ) + 1 = -(m : ℝ) := by push_cast; ring
  rw [h1, neg_div_neg_eq]
  have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  exact div_le_self (by positivity) hm1

private lemma norm_prod_add_nat_ge_abs_im (c : ℝ) (t : ℝ) (m : ℕ) :
    |t| ^ m ≤ ∏ j ∈ Finset.range m, ‖((c : ℂ) + t * I) + (j : ℂ)‖ := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, Finset.prod_range_succ]
    have hj : |t| ≤ ‖((c : ℂ) + t * I) + (m : ℂ)‖ := by
      have him : (((c : ℂ) + t * I) + (m : ℂ)).im = t := by simp
      simpa [him] using Complex.abs_im_le_norm (((c : ℂ) + t * I) + (m : ℂ))
    exact mul_le_mul ih hj (abs_nonneg t) (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _)

/-- Abstract Perron--keyhole--Hankel transfer theorem at Riesz level $m \ge 1$: converts a
factorized Dirichlet series $L(a, s) / \prod_{j=0}^m (s + j) = H(s) (s - 1)^{-\alpha}$ with
analytic control of $H$ on the keyhole rectangle and Hankel disk into an explicit quantitative
error bound for `rieszMeanC a m y - sdMainTerm (taylorCoeff H) α m N y`. -/
theorem norm_rieszMeanC_sub_sdMainTerm_le (B_α : ℝ) (hB_α : 0 ≤ B_α) (m N : ℕ) (hm : 1 ≤ m) :
    ∃ C_rem C_trunc : ℝ, 0 < C_rem ∧ 0 < C_trunc ∧
      ∀ {a : ℕ → ℂ} {H : ℂ → ℂ} {α : ℂ} {y δ T M_tail M_J M_horiz M_vert : ℝ},
        ‖α‖ ≤ B_α →
        Real.exp 4 ≤ y →
        0 < δ → 4 * δ < 1 → 4 / Real.log y < δ → 2 ≤ T →
        0 ≤ M_tail → 0 ≤ M_J → 0 ≤ M_horiz → 0 ≤ M_vert →
        let c : ℝ := 1 + 2 / Real.log y
        LSeriesSummable a (c : ℂ) →
        (∑' n : ℕ, ‖LSeries.term a (c : ℂ) n‖ ≤ M_tail) →
        (∀ t : ℝ,
          LSeries a ((c : ℂ) + t * I) /
              (∏ j ∈ Finset.range (m + 1), (((c : ℂ) + t * I) + (j : ℂ))) =
            H ((c : ℂ) + t * I) * (((c : ℂ) + t * I) - 1) ^ (-α)) →
        DifferentiableOn ℂ H
          (Set.Ioo (1 - 2 * δ) (5 / 2) ×ℂ Set.Ioo (-(T + 1)) (T + 1)) →
        AnalyticOnNhd ℂ H (Metric.closedBall (1 : ℂ) δ) →
        (∀ w ∈ Metric.closedBall (1 : ℂ) δ, ‖iteratedDeriv (N + 1) H w‖ ≤ M_J) →
        (∀ σ ∈ Set.Icc (1 - δ) c,
          ‖H ((σ : ℂ) + T * I) * (((σ : ℂ) + T * I) - 1) ^ (-α)‖ ≤ M_horiz ∧
          ‖H ((σ : ℂ) - T * I) * (((σ : ℂ) - T * I) - 1) ^ (-α)‖ ≤ M_horiz) →
        (∀ t ∈ Set.Icc (-T) T,
          ‖H (((1 - δ : ℝ) : ℂ) + t * I) * ((((1 - δ : ℝ) : ℂ) + t * I) - 1) ^ (-α)‖ ≤
            M_vert) →
        ‖rieszMeanC a m y - sdMainTerm (taylorCoeff H) α m N y‖ ≤
          y ^ (m + 1) * (
            C_rem * M_J * (Real.log y) ^ (α.re - (N : ℝ) - 2) +
            C_trunc * Real.exp (-(δ * Real.log y) / 2) *
              ∑ j ∈ Finset.range (N + 1),
                ‖taylorCoeff H j‖ * (Real.log y) ^ (α.re - 1 - (j : ℝ)) +
            Real.exp 2 * M_tail / T ^ m +
            Real.exp 2 * M_horiz +
            Real.exp (-(δ * Real.log y)) * T * M_vert) := by
  obtain ⟨C_rem, C_trunc, hCrem_pos, hCtrunc_pos, hHankel⟩ :=
    uniform_norm_hankelSingularityIntegral_sub_sum_le B_α hB_α N
  refine ⟨C_rem, C_trunc, hCrem_pos, hCtrunc_pos,
    fun {a H α y δ T M_tail M_J M_horiz M_vert} hα hy hδ h4δ h4log hT hMt hMJ hMh hMv
      hLsum hLbd hfac hH_diff hH_anal hH_deriv hH_horiz hH_vert ↦ ?_⟩
  let c : ℝ := 1 + 2 / Real.log y
  have hlog4 : (4 : ℝ) ≤ Real.log y := by
    rw [← Real.log_exp 4]; exact Real.log_le_log (Real.exp_pos 4) hy
  have hlog_pos : 0 < Real.log y := by linarith
  have hy_gt1 : 1 < y := (Real.one_lt_exp_iff.mpr (by norm_num : (0 : ℝ) < 4)).trans_le hy
  have hy_pos : 0 < y := zero_lt_one.trans hy_gt1
  have hc_gt1 : 1 < c := by dsimp only [c]; linarith [div_pos (by norm_num : (0 : ℝ) < 2) hlog_pos]
  have hc_lt : c < 5 / 2 := by
    dsimp only [c]
    have h1 : 2 / Real.log y ≤ 1 / 2 := by
      rw [div_le_div_iff₀ hlog_pos (by norm_num)]; linarith
    linarith
  have hc_pos : 0 < c := zero_lt_one.trans hc_gt1
  have hT_pos : 0 < T := by linarith
  -- Rewrite Perron integral in terms of `g s = H s * (s - 1)^(-α) * y^(s - 1)`
  let g : ℂ → ℂ := fun s ↦ H s * (s - 1) ^ (-α) * (y : ℂ) ^ (s - 1)
  have hperron := rieszMeanC_eq_perronIntegral hm hc_gt1 hLsum hy_pos
  have hintegrand_eq : ∀ t : ℝ,
      LSeries a ((c : ℂ) + t * I) * (y : ℂ) ^ (((c : ℂ) + t * I) + (m : ℂ)) /
          (∏ j ∈ Finset.range (m + 1), (((c : ℂ) + t * I) + (j : ℂ))) =
        (y : ℂ) ^ (m + 1) * g ((c : ℂ) + t * I) := by
    intro t
    have hpow : (y : ℂ) ^ (((c : ℂ) + t * I) + (m : ℂ)) =
        (y : ℂ) ^ (m + 1) * (y : ℂ) ^ (((c : ℂ) + t * I) - 1) := by
      rw [← Complex.cpow_natCast (y : ℂ) (m + 1),
        ← Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr hy_pos.ne')]
      congr 1; push_cast; ring
    rw [hpow]
    calc LSeries a ((c : ℂ) + t * I) * ((y : ℂ) ^ (m + 1) * (y : ℂ) ^ (((c : ℂ) + t * I) - 1)) /
            (∏ j ∈ Finset.range (m + 1), (((c : ℂ) + t * I) + (j : ℂ)))
      _ = (y : ℂ) ^ (m + 1) *
            (LSeries a ((c : ℂ) + t * I) /
                (∏ j ∈ Finset.range (m + 1), (((c : ℂ) + t * I) + (j : ℂ))) *
              (y : ℂ) ^ (((c : ℂ) + t * I) - 1)) := by ring
      _ = (y : ℂ) ^ (m + 1) * g ((c : ℂ) + t * I) := by rw [hfac t]
  have hriesz_eq : rieszMeanC a m y =
      (y : ℂ) ^ (m + 1) * (((2 * Real.pi : ℝ) : ℂ)⁻¹ * ∫ t : ℝ, g ((c : ℂ) + t * I)) := by
    rw [hperron]
    simp_rw [hintegrand_eq, integral_const_mul]
    ring
  -- Integrability of `t ↦ g (c + t * I)` on `ℝ`
  have hL_norm : ∀ t : ℝ, ‖LSeries a ((c : ℂ) + t * I)‖ ≤ M_tail := fun t ↦ by
    rw [LSeries]
    have hs_re : (c : ℂ).re ≤ ((c : ℂ) + t * I).re := by simp
    exact (norm_tsum_le_tsum_norm (hLsum.of_re_le_re hs_re).norm).trans
      (((hLsum.of_re_le_re hs_re).norm.tsum_le_tsum
        (fun n ↦ LSeries.norm_term_le_of_re_le_re a hs_re n) hLsum.norm).trans hLbd)
  have hyc_norm : ∀ t : ℝ, ‖(y : ℂ) ^ (((c : ℂ) + t * I) - 1)‖ = Real.exp 2 := by
    intro t
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hy_pos]
    have hre : (((c : ℂ) + t * I) - 1).re = 2 / Real.log y := by dsimp only [c]; simp
    rw [hre, Real.rpow_def_of_pos hy_pos, mul_div_cancel₀ _ hlog_pos.ne']
  have hg_norm : ∀ t : ℝ, ‖g ((c : ℂ) + t * I)‖ ≤
      Real.exp 2 * M_tail / (∏ j ∈ Finset.range (m + 1), ‖((c : ℂ) + t * I) + (j : ℂ)‖) := by
    intro t
    dsimp only [g]
    rw [← hfac t, norm_mul, norm_div, norm_prod, hyc_norm t, mul_comm _ (Real.exp 2),
      mul_div_assoc]
    exact mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right (hL_norm t) (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _))
      (Real.exp_pos 2).le
  have hg_cont : Continuous (fun t : ℝ ↦ g ((c : ℂ) + t * I)) := by
    have hL_cont : Continuous (fun t : ℝ ↦ LSeries a ((c : ℂ) + t * I)) := by
      refine continuous_tsum (fun n ↦ ?_) hLsum.norm (fun n t ↦ ?_)
      · by_cases hn : n = 0
        · subst hn; simp only [LSeries.term_zero]; exact continuous_const
        · have hfun : (fun t : ℝ ↦ LSeries.term a ((c : ℂ) + t * I) n) =
              fun t : ℝ ↦ a n / (n : ℂ) ^ ((c : ℂ) + t * I) := by
            ext t; simp [LSeries.term, hn]
          rw [hfun]
          refine continuous_const.div ?_ (fun t ↦ ?_)
          · exact Continuous.const_cpow
              (continuous_const.add (Complex.continuous_ofReal.mul continuous_const))
              (Or.inl (Nat.cast_ne_zero.mpr hn))
          · rw [Complex.cpow_def_of_ne_zero (Nat.cast_ne_zero.mpr hn)]
            exact Complex.exp_ne_zero _
      · exact LSeries.norm_term_le_of_re_le_re a (by simp [c]) n
    have hfun : (fun t : ℝ ↦ g ((c : ℂ) + t * I)) = fun t : ℝ ↦
        LSeries a ((c : ℂ) + t * I) /
          (∏ j ∈ Finset.range (m + 1), (((c : ℂ) + t * I) + (j : ℂ))) *
          (y : ℂ) ^ (((c : ℂ) + t * I) - 1) := by
      ext t; dsimp only [g]; rw [hfac t]
    rw [hfun]
    have hprod_cont : ∀ k : ℕ, Continuous
        (fun t : ℝ ↦ ∏ j ∈ Finset.range k, (((c : ℂ) + t * I) + (j : ℂ))) := by
      intro k
      induction k with
      | zero => simp only [Finset.range_zero, Finset.prod_empty]; exact continuous_const
      | succ k ih =>
        have hf : (fun t : ℝ ↦ ∏ j ∈ Finset.range (k + 1), (((c : ℂ) + t * I) + (j : ℂ))) =
            fun t : ℝ ↦ (∏ j ∈ Finset.range k, (((c : ℂ) + t * I) + (j : ℂ))) *
              (((c : ℂ) + t * I) + (k : ℂ)) :=
          funext fun t ↦ Finset.prod_range_succ _ k
        rw [hf]
        exact ih.mul
          ((continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).add
            continuous_const)
    refine (hL_cont.div (hprod_cont (m + 1)) fun t ↦ ?_).mul ?_
    · rw [Finset.prod_ne_zero_iff]
      intro j _ h0
      have hre : (((c : ℂ) + t * I) + (j : ℂ)).re = 0 := by rw [h0]; simp
      simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
        Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero, Complex.natCast_re] at hre
      linarith [Nat.cast_nonneg (α := ℝ) j]
    · exact Continuous.const_cpow
        ((continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).sub
          continuous_const)
        (Or.inl (Complex.ofReal_ne_zero.mpr hy_pos.ne'))
  have hg_tail_bound : ∀ t : ℝ, 1 ≤ |t| →
      ‖g ((c : ℂ) + t * I)‖ ≤ Real.exp 2 * M_tail * |t| ^ (-((m + 1 : ℕ) : ℝ)) := by
    intro t ht
    have hden := norm_prod_add_nat_ge_abs_im c t (m + 1)
    have ht_pos : 0 < |t| := lt_of_lt_of_le zero_lt_one ht
    refine (hg_norm t).trans ?_
    rw [Real.rpow_neg ht_pos.le, Real.rpow_natCast, ← div_eq_mul_inv]
    exact div_le_div_of_nonneg_left (by positivity) (by positivity) hden
  have hg_int : Integrable (fun t : ℝ ↦ g ((c : ℂ) + t * I)) := by
    have h1 : IntegrableOn (fun t : ℝ ↦ g ((c : ℂ) + t * I)) (Set.Icc (-1 : ℝ) 1) :=
      hg_cont.continuousOn.integrableOn_Icc
    have hexp : (-((m + 1 : ℕ) : ℝ)) < -1 := by
      have : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
      push_cast; linarith
    have h2 : IntegrableOn (fun t : ℝ ↦ g ((c : ℂ) + t * I)) (Set.Ioi (1 : ℝ)) := by
      refine Integrable.mono'
        ((integrableOn_Ioi_rpow_of_lt hexp zero_lt_one).const_mul (Real.exp 2 * M_tail))
        hg_cont.aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have ht1 : 1 ≤ |t| := by rw [abs_of_pos (zero_lt_one.trans ht)]; exact ht.le
      simpa [abs_of_pos (zero_lt_one.trans ht)] using hg_tail_bound t ht1
    have h3 : IntegrableOn (fun t : ℝ ↦ g ((c : ℂ) + t * I)) (Set.Iio (-1 : ℝ)) := by
      have hsym : IntegrableOn ((fun t : ℝ ↦ g ((c : ℂ) + t * I)) ∘ Neg.neg) (Set.Ioi (1 : ℝ)) := by
        refine Integrable.mono'
          ((integrableOn_Ioi_rpow_of_lt hexp zero_lt_one).const_mul (Real.exp 2 * M_tail))
          (hg_cont.comp continuous_neg).aestronglyMeasurable ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
        have ht1 : 1 ≤ |-t| := by rw [abs_neg, abs_of_pos (zero_lt_one.trans ht)]; exact ht.le
        simpa [Function.comp_apply, abs_neg, abs_of_pos (zero_lt_one.trans ht)] using
          hg_tail_bound (-t) ht1
      have hcomp := (Measure.measurePreserving_neg (volume : Measure ℝ)).integrableOn_comp_preimage
        (f := fun t : ℝ ↦ g ((c : ℂ) + t * I)) (s := Set.Iio (-1 : ℝ))
        (Homeomorph.neg ℝ).measurableEmbedding
      have hpre : Neg.neg ⁻¹' Set.Iio (-1 : ℝ) = Set.Ioi (1 : ℝ) := by
        ext x; simp
      rw [hpre] at hcomp
      exact hcomp.mp hsym
    have hunion : (Set.Iio (-1 : ℝ) ∪ Set.Icc (-1 : ℝ) 1) ∪ Set.Ioi (1 : ℝ) = Set.univ := by
      ext x
      simp only [Set.mem_union, Set.mem_Iio, Set.mem_Icc, Set.mem_Ioi, Set.mem_univ, iff_true]
      rcases lt_or_ge x (-1) with h | h
      · exact Or.inl (Or.inl h)
      · rcases le_or_gt x 1 with h' | h'
        · exact Or.inl (Or.inr ⟨h, h'⟩)
        · exact Or.inr h'
    rw [← integrableOn_univ, ← hunion]
    exact (h3.union h1).union h2
  -- Split `∫ t : ℝ` into `∫ t in -T..T` plus `Ioi T` and `Iic (-T)`
  have hsplit : (∫ t : ℝ, g ((c : ℂ) + t * I)) - (∫ t in (-T)..T, g ((c : ℂ) + t * I)) =
      (∫ t in Set.Ioi T, g ((c : ℂ) + t * I)) +
        (∫ t in Set.Iic (-T), g ((c : ℂ) + t * I)) := by
    have hunion1 : Set.Iic (-T) ∪ Set.Ioc (-T) T = Set.Iic T :=
      Set.Iic_union_Ioc_eq_Iic (by linarith)
    have hdisj1 : Disjoint (Set.Iic (-T)) (Set.Ioc (-T) T) :=
      Set.disjoint_left.mpr fun x hx1 hx2 ↦ by
        simp only [Set.mem_Iic, Set.mem_Ioc] at hx1 hx2; linarith
    have hunion2 : Set.Iic T ∪ Set.Ioi T = Set.univ := Set.Iic_union_Ioi
    have hdisj2 : Disjoint (Set.Iic T) (Set.Ioi T) := Set.Iic_disjoint_Ioi le_rfl
    have htot : (∫ t : ℝ, g ((c : ℂ) + t * I)) =
        (∫ t in Set.Iic (-T), g ((c : ℂ) + t * I)) +
        (∫ t in (-T)..T, g ((c : ℂ) + t * I)) +
        (∫ t in Set.Ioi T, g ((c : ℂ) + t * I)) := by
      rw [← setIntegral_univ, ← hunion2,
        setIntegral_union hdisj2 measurableSet_Ioi hg_int.integrableOn hg_int.integrableOn,
        ← hunion1,
        setIntegral_union hdisj1 measurableSet_Ioc hg_int.integrableOn hg_int.integrableOn,
        intervalIntegral.integral_of_le (by linarith)]
    linear_combination htot
  have htail_bd : ‖((2 * Real.pi : ℝ) : ℂ)⁻¹ *
      ((∫ t : ℝ, g ((c : ℂ) + t * I)) - (∫ t in (-T)..T, g ((c : ℂ) + t * I)))‖ ≤
      Real.exp 2 * M_tail / T ^ m := by
    rw [hsplit, norm_mul, norm_inv, Complex.norm_real,
      Real.norm_of_nonneg (by positivity : 0 ≤ 2 * Real.pi)]
    have hpos_tail : ‖∫ t in Set.Ioi T, g ((c : ℂ) + t * I)‖ ≤
        Real.exp 2 * M_tail * T ^ (-(m : ℝ)) := by
      refine (norm_integral_le_integral_norm _).trans ?_
      have hexp : (-((m + 1 : ℕ) : ℝ)) < -1 := by
        have : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
        push_cast; linarith
      have hle : ∫ t in Set.Ioi T, ‖g ((c : ℂ) + t * I)‖ ≤
          ∫ t in Set.Ioi T, Real.exp 2 * M_tail * t ^ (-((m + 1 : ℕ) : ℝ)) := by
        refine setIntegral_mono_on hg_int.norm.integrableOn
          ((integrableOn_Ioi_rpow_of_lt hexp hT_pos).const_mul _) measurableSet_Ioi fun t ht ↦ ?_
        have ht1 : 1 ≤ |t| := by rw [abs_of_pos (hT_pos.trans ht)]; linarith [ht.le]
        simpa [abs_of_pos (hT_pos.trans ht)] using hg_tail_bound t ht1
      refine hle.trans ?_
      rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left (integral_Ioi_rpow_neg_succ_le hm hT_pos) (by positivity)
    have hneg_tail : ‖∫ t in Set.Iic (-T), g ((c : ℂ) + t * I)‖ ≤
        Real.exp 2 * M_tail * T ^ (-(m : ℝ)) := by
      have heq_Iio : ∫ t in Set.Iic (-T), g ((c : ℂ) + t * I) =
          ∫ t in Set.Iio (-T), g ((c : ℂ) + t * I) :=
        setIntegral_congr_set Iio_ae_eq_Iic.symm
      rw [heq_Iio]
      have hneg_eq : ∫ t in Set.Iio (-T), g ((c : ℂ) + t * I) =
          ∫ t in Set.Ioi T, g ((c : ℂ) + ((-t : ℝ) : ℂ) * I) := by
        have hcomp := (Measure.measurePreserving_neg (volume : Measure ℝ)).setIntegral_preimage_emb
          (Homeomorph.neg ℝ).measurableEmbedding (fun t : ℝ ↦ g ((c : ℂ) + t * I)) (Set.Iio (-T))
        have hpre : Neg.neg ⁻¹' Set.Iio (-T) = Set.Ioi T := by ext x; simp
        rw [hpre] at hcomp
        exact hcomp.symm
      rw [hneg_eq]
      refine (norm_integral_le_integral_norm _).trans ?_
      have hexp : (-((m + 1 : ℕ) : ℝ)) < -1 := by
        have : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
        push_cast; linarith
      have hle : ∫ t in Set.Ioi T, ‖g ((c : ℂ) + ((-t : ℝ) : ℂ) * I)‖ ≤
          ∫ t in Set.Ioi T, Real.exp 2 * M_tail * t ^ (-((m + 1 : ℕ) : ℝ)) := by
        have hint_neg :
            IntegrableOn (fun t : ℝ ↦ ‖g ((c : ℂ) + ((-t : ℝ) : ℂ) * I)‖) (Set.Ioi T) := by
          have h1 := (Measure.measurePreserving_neg (volume : Measure ℝ)).integrableOn_comp_preimage
            (f := fun t : ℝ ↦ ‖g ((c : ℂ) + t * I)‖) (s := Set.Iio (-T))
            (Homeomorph.neg ℝ).measurableEmbedding
          have hpre : Neg.neg ⁻¹' Set.Iio (-T) = Set.Ioi T := by ext x; simp
          rw [hpre] at h1
          exact h1.mpr hg_int.norm.integrableOn
        refine setIntegral_mono_on hint_neg
          ((integrableOn_Ioi_rpow_of_lt hexp hT_pos).const_mul _) measurableSet_Ioi fun t ht ↦ ?_
        have ht1 : 1 ≤ |-t| := by rw [abs_neg, abs_of_pos (hT_pos.trans ht)]; linarith [ht.le]
        simpa [abs_neg, abs_of_pos (hT_pos.trans ht)] using hg_tail_bound (-t) ht1
      refine hle.trans ?_
      rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left (integral_Ioi_rpow_neg_succ_le hm hT_pos) (by positivity)
    have hsum_tail := (norm_add_le _ _).trans (add_le_add hpos_tail hneg_tail)
    have hpi_ge1 : (1 : ℝ) ≤ Real.pi := by linarith [Real.two_le_pi]
    calc (2 * Real.pi)⁻¹ * ‖(∫ t in Set.Ioi T, g ((c : ℂ) + t * I)) +
            ∫ t in Set.Iic (-T), g ((c : ℂ) + t * I)‖
      _ ≤ (2 * Real.pi)⁻¹ * (2 * (Real.exp 2 * M_tail * T ^ (-(m : ℝ)))) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = Real.pi⁻¹ * (Real.exp 2 * M_tail * T ^ (-(m : ℝ))) := by field_simp
      _ ≤ 1 * (Real.exp 2 * M_tail * T ^ (-(m : ℝ))) :=
          mul_le_mul_of_nonneg_right (inv_le_one_of_one_le₀ hpi_ge1) (by positivity)
      _ = Real.exp 2 * M_tail / T ^ m := by
          rw [one_mul, Real.rpow_neg hT_pos.le, Real.rpow_natCast, div_eq_mul_inv]
  -- Keyhole-to-Hankel contour shift on `∫ t in -T..T, g (c + t * I)`
  have hshift := complex_keyhole_hankel_contour_shift (H := H) (α := α) (ρ := δ)
    (r := (Real.log y)⁻¹) (c := c) (T := T) (x := y)
    (inv_pos.mpr hlog_pos)
    (by
      rw [← div_eq_mul_inv]
      have : 2 / Real.log y < 4 / Real.log y := div_lt_div_of_pos_right (by norm_num) hlog_pos
      linarith)
    (by
      dsimp only [c]
      rw [← one_div]
      have : 1 / Real.log y < 2 / Real.log y := div_lt_div_of_pos_right one_lt_two hlog_pos
      linarith)
    hc_lt (by linarith) (by linarith) hy_gt1 rfl hH_diff
  -- Bound the horizontal and left-vertical contour pieces
  have hlen_le1 : |c - (1 - δ)| ≤ 1 := by
    have hnn : 0 ≤ c - (1 - δ) := by
      dsimp only [c]; linarith [div_pos (by norm_num : (0 : ℝ) < 2) hlog_pos]
    rw [abs_of_nonneg hnn]
    dsimp only [c]
    have h2log : 2 / Real.log y ≤ 1 / 2 := by
      rw [div_le_div_iff₀ hlog_pos (by norm_num)]; linarith
    linarith
  have hhoriz_top : ‖(2 * (Real.pi : ℂ) * I)⁻¹ *
      (∫ σ in (1 - δ)..c, g ((σ : ℂ) + T * I))‖ ≤ (2 * Real.pi)⁻¹ * (Real.exp 2 * M_horiz) := by
    rw [norm_mul, norm_inv, norm_mul, norm_mul, Complex.norm_I, mul_one, Complex.norm_ofNat,
      Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have hbd : ∀ σ ∈ Set.uIoc (1 - δ) c, ‖g ((σ : ℂ) + T * I)‖ ≤ Real.exp 2 * M_horiz := by
      intro σ hσ
      rw [Set.uIoc_of_le (by linarith)] at hσ
      have hσ_mem : σ ∈ Set.Icc (1 - δ) c := ⟨hσ.1.le, hσ.2⟩
      dsimp only [g]
      rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hy_pos]
      have hre : (((σ : ℂ) + T * I) - 1).re = σ - 1 := by simp
      rw [hre]
      have hy_le : y ^ (σ - 1) ≤ Real.exp 2 := by
        have h1 : y ^ (σ - 1) ≤ y ^ (c - 1) :=
          Real.rpow_le_rpow_of_exponent_le hy_gt1.le (by linarith [hσ.2])
        have h2 : y ^ (c - 1) = Real.exp 2 := by
          rw [Real.rpow_def_of_pos hy_pos]
          dsimp only [c]; congr 1; field_simp [hlog_pos.ne']; ring
        linarith
      exact (mul_le_mul (hH_horiz σ hσ_mem).1 hy_le (by positivity) hMh).trans_eq (mul_comm _ _)
    exact (intervalIntegral.norm_integral_le_of_norm_le_const hbd).trans
      (by nlinarith [hlen_le1, mul_nonneg (Real.exp_pos 2).le hMh])
  have hhoriz_bot : ‖(2 * (Real.pi : ℂ) * I)⁻¹ *
      (∫ σ in (1 - δ)..c, g ((σ : ℂ) - T * I))‖ ≤ (2 * Real.pi)⁻¹ * (Real.exp 2 * M_horiz) := by
    rw [norm_mul, norm_inv, norm_mul, norm_mul, Complex.norm_I, mul_one, Complex.norm_ofNat,
      Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have hbd : ∀ σ ∈ Set.uIoc (1 - δ) c, ‖g ((σ : ℂ) - T * I)‖ ≤ Real.exp 2 * M_horiz := by
      intro σ hσ
      rw [Set.uIoc_of_le (by linarith)] at hσ
      have hσ_mem : σ ∈ Set.Icc (1 - δ) c := ⟨hσ.1.le, hσ.2⟩
      dsimp only [g]
      rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hy_pos]
      have hre : (((σ : ℂ) - T * I) - 1).re = σ - 1 := by simp
      rw [hre]
      have hy_le : y ^ (σ - 1) ≤ Real.exp 2 := by
        have h1 : y ^ (σ - 1) ≤ y ^ (c - 1) :=
          Real.rpow_le_rpow_of_exponent_le hy_gt1.le (by linarith [hσ.2])
        have h2 : y ^ (c - 1) = Real.exp 2 := by
          rw [Real.rpow_def_of_pos hy_pos]
          dsimp only [c]; congr 1; field_simp [hlog_pos.ne']; ring
        linarith
      exact (mul_le_mul (hH_horiz σ hσ_mem).2 hy_le (by positivity) hMh).trans_eq (mul_comm _ _)
    exact (intervalIntegral.norm_integral_le_of_norm_le_const hbd).trans
      (by nlinarith [hlen_le1, mul_nonneg (Real.exp_pos 2).le hMh])
  have hvert_bd : ‖((2 * Real.pi : ℝ) : ℂ)⁻¹ *
      (∫ t in (-T)..T, g (((1 - δ : ℝ) : ℂ) + t * I))‖ ≤
      Real.exp (-(δ * Real.log y)) * T * M_vert := by
    rw [norm_mul, norm_inv, Complex.norm_real,
      Real.norm_of_nonneg (by positivity : 0 ≤ 2 * Real.pi)]
    have hbd : ∀ t ∈ Set.uIoc (-T) T,
        ‖g (((1 - δ : ℝ) : ℂ) + t * I)‖ ≤ Real.exp (-(δ * Real.log y)) * M_vert := by
      intro t ht
      rw [Set.uIoc_of_le (by linarith)] at ht
      have ht_mem : t ∈ Set.Icc (-T) T := ⟨ht.1.le, ht.2⟩
      dsimp only [g]
      rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hy_pos]
      have hre : ((((1 - δ : ℝ) : ℂ) + t * I) - 1).re = -δ := by simp
      rw [hre, Real.rpow_def_of_pos hy_pos, show Real.log y * -δ = -(δ * Real.log y) by ring,
        mul_comm]
      exact mul_le_mul_of_nonneg_left (hH_vert t ht_mem) (Real.exp_pos _).le
    have hint_bd := intervalIntegral.norm_integral_le_of_norm_le_const hbd
    have hlen : |T - (-T)| = 2 * T := by rw [sub_neg_eq_add, abs_of_pos (by linarith)]; ring
    rw [hlen] at hint_bd
    have hpi_ge1 : (1 : ℝ) ≤ Real.pi := by linarith [Real.two_le_pi]
    calc (2 * Real.pi)⁻¹ * ‖∫ t in (-T)..T, g (((1 - δ : ℝ) : ℂ) + t * I)‖
      _ ≤ (2 * Real.pi)⁻¹ * (Real.exp (-(δ * Real.log y)) * M_vert * (2 * T)) :=
          mul_le_mul_of_nonneg_left hint_bd (by positivity)
      _ = Real.pi⁻¹ * (Real.exp (-(δ * Real.log y)) * T * M_vert) := by field_simp
      _ ≤ 1 * (Real.exp (-(δ * Real.log y)) * T * M_vert) :=
          mul_le_mul_of_nonneg_right (inv_le_one_of_one_le₀ hpi_ge1) (by positivity)
      _ = Real.exp (-(δ * Real.log y)) * T * M_vert := one_mul _
  -- Apply `uniform_norm_hankelSingularityIntegral_sub_sum_le`
  have hy_max : max 2 (Real.exp (2 / δ)) ≤ y := by
    refine max_le ?_ ?_
    · have := Real.add_one_le_exp (4 : ℝ); linarith
    · rw [← Real.exp_log hy_pos]
      refine Real.exp_le_exp.mpr ?_
      rw [div_le_iff₀ hδ]
      have h1 := (div_lt_iff₀ hlog_pos).mp h4log
      linarith
  have hhank := hHankel hδ hMJ hα hH_anal hH_deriv hy_max
  have hmain_eq : (Real.log y : ℂ) ^ (α - 1) *
      ∑ j ∈ Finset.range (N + 1),
        iteratedDeriv j H 1 / ((j.factorial : ℂ) * Complex.Gamma (α - (j : ℂ))) *
          ((Real.log y : ℂ) ^ j)⁻¹ =
      ∑ j ∈ Finset.range (N + 1),
        taylorCoeff H j * (Real.log y : ℂ) ^ (α - (j : ℂ) - 1) / Complex.Gamma (α - (j : ℂ)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hcp : (Real.log y : ℂ) ^ (α - 1) * ((Real.log y : ℂ) ^ j)⁻¹ =
        (Real.log y : ℂ) ^ (α - (j : ℂ) - 1) := by
      rw [← Complex.cpow_natCast (Real.log y : ℂ) j, ← Complex.cpow_neg,
        ← Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr hlog_pos.ne')]
      congr 1; ring
    rw [taylorCoeff, ← hcp]; ring
  rw [hmain_eq] at hhank
  have hsum_norm_eq :
      ∑ j ∈ Finset.range (N + 1),
        (‖iteratedDeriv j H 1‖ / (j.factorial : ℝ)) * (Real.log y) ^ (α.re - 1 - (j : ℝ)) =
      ∑ j ∈ Finset.range (N + 1),
        ‖taylorCoeff H j‖ * (Real.log y) ^ (α.re - 1 - (j : ℝ)) := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [taylorCoeff, norm_div, Complex.norm_natCast]
  rw [hsum_norm_eq] at hhank
  -- Combine all pieces inside `(y : ℂ) ^ (m + 1) * (...)`
  rw [hriesz_eq, sdMainTerm, ← mul_sub, norm_mul, norm_pow, Complex.norm_real,
    Real.norm_of_nonneg hy_pos.le]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have hdecomp :
      ((2 * Real.pi : ℝ) : ℂ)⁻¹ * (∫ t : ℝ, g ((c : ℂ) + t * I)) -
        ∑ j ∈ Finset.range (N + 1),
          taylorCoeff H j * (Real.log y : ℂ) ^ (α - (j : ℂ) - 1) / Complex.Gamma (α - (j : ℂ)) =
      (Complex.hankelSingularityIntegral δ H α y -
        ∑ j ∈ Finset.range (N + 1),
          taylorCoeff H j * (Real.log y : ℂ) ^ (α - (j : ℂ) - 1) / Complex.Gamma (α - (j : ℂ))) +
      ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
        ((∫ t : ℝ, g ((c : ℂ) + t * I)) - (∫ t in (-T)..T, g ((c : ℂ) + t * I))) +
      ((2 * (Real.pi : ℂ) * I)⁻¹ * (∫ σ in (1 - δ)..c, g ((σ : ℂ) + T * I)) -
        (2 * (Real.pi : ℂ) * I)⁻¹ * (∫ σ in (1 - δ)..c, g ((σ : ℂ) - T * I))) +
      ((2 * Real.pi : ℝ) : ℂ)⁻¹ * (∫ t in (-T)..T, g (((1 - δ : ℝ) : ℂ) + t * I)) := by
    linear_combination hshift
  rw [hdecomp]
  have hhoriz_sum : ‖(2 * (Real.pi : ℂ) * I)⁻¹ * (∫ σ in (1 - δ)..c, g ((σ : ℂ) + T * I)) -
      (2 * (Real.pi : ℂ) * I)⁻¹ * (∫ σ in (1 - δ)..c, g ((σ : ℂ) - T * I))‖ ≤
      Real.exp 2 * M_horiz := by
    have h1 := (norm_sub_le _ _).trans (add_le_add hhoriz_top hhoriz_bot)
    have hpi_ge1 : (1 : ℝ) ≤ Real.pi := by linarith [Real.two_le_pi]
    have h2 : (2 * Real.pi)⁻¹ * (Real.exp 2 * M_horiz) +
        (2 * Real.pi)⁻¹ * (Real.exp 2 * M_horiz) =
        Real.pi⁻¹ * (Real.exp 2 * M_horiz) := by field_simp; ring
    rw [h2] at h1
    exact h1.trans (by
      calc Real.pi⁻¹ * (Real.exp 2 * M_horiz)
        _ ≤ 1 * (Real.exp 2 * M_horiz) :=
            mul_le_mul_of_nonneg_right (inv_le_one_of_one_le₀ hpi_ge1) (by positivity)
        _ = Real.exp 2 * M_horiz := one_mul _)
  have htri1 := norm_add_le
    ((Complex.hankelSingularityIntegral δ H α y -
        ∑ j ∈ Finset.range (N + 1),
          taylorCoeff H j * (Real.log y : ℂ) ^ (α - (j : ℂ) - 1) / Complex.Gamma (α - (j : ℂ))) +
      ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
        ((∫ t : ℝ, g ((c : ℂ) + t * I)) - (∫ t in (-T)..T, g ((c : ℂ) + t * I))) +
      ((2 * (Real.pi : ℂ) * I)⁻¹ * (∫ σ in (1 - δ)..c, g ((σ : ℂ) + T * I)) -
        (2 * (Real.pi : ℂ) * I)⁻¹ * (∫ σ in (1 - δ)..c, g ((σ : ℂ) - T * I))))
    (((2 * Real.pi : ℝ) : ℂ)⁻¹ * (∫ t in (-T)..T, g (((1 - δ : ℝ) : ℂ) + t * I)))
  have htri2 := norm_add_le
    ((Complex.hankelSingularityIntegral δ H α y -
        ∑ j ∈ Finset.range (N + 1),
          taylorCoeff H j * (Real.log y : ℂ) ^ (α - (j : ℂ) - 1) / Complex.Gamma (α - (j : ℂ))) +
      ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
        ((∫ t : ℝ, g ((c : ℂ) + t * I)) - (∫ t in (-T)..T, g ((c : ℂ) + t * I))))
    ((2 * (Real.pi : ℂ) * I)⁻¹ * (∫ σ in (1 - δ)..c, g ((σ : ℂ) + T * I)) -
      (2 * (Real.pi : ℂ) * I)⁻¹ * (∫ σ in (1 - δ)..c, g ((σ : ℂ) - T * I)))
  have htri3 := norm_add_le
    (Complex.hankelSingularityIntegral δ H α y -
      ∑ j ∈ Finset.range (N + 1),
        taylorCoeff H j * (Real.log y : ℂ) ^ (α - (j : ℂ) - 1) / Complex.Gamma (α - (j : ℂ)))
    (((2 * Real.pi : ℝ) : ℂ)⁻¹ *
      ((∫ t : ℝ, g ((c : ℂ) + t * I)) - (∫ t in (-T)..T, g ((c : ℂ) + t * I))))
  linarith

/-! ### One-Step Real Riesz Differencing Lemma -/

/-- One-step real Riesz differencing for a nonnegative sequence
$a \colon \mathbb{N} \to \mathbb{R}$:
an error bound $|R_{r+1}(a; y) - M_{r+1}(y)| \le E_{r+1}$ on $[y - h, y + h]$ implies
$|R_r(a; y) - M_r(y)| \le 2 E_{r+1} / h + h D_r + B_r$ via monotonicity of $R_r(a; \cdot)$ and
the one-dimensional mean value theorem. -/
theorem abs_rieszMean_sub_le_of_succ {a : ℕ → ℝ} (ha : ∀ n, 0 ≤ a n) (r : ℕ)
    {M_r M_succ R_r : ℝ → ℝ} {y h E_succ D_r B_r : ℝ}
    (hh : 0 < h) (hhy : h ≤ y) (hDr : 0 ≤ D_r)
    (hderiv_succ : ∀ t ∈ Set.Icc (y - h) (y + h), HasDerivAt M_succ (M_r t + R_r t) t)
    (hdiff_r : ∀ t ∈ Set.Icc (y - h) (y + h), DifferentiableAt ℝ M_r t ∧ |deriv M_r t| ≤ D_r)
    (hR_bd : ∀ t ∈ Set.Icc (y - h) (y + h), |R_r t| ≤ B_r)
    (hE_lo : |ArithmeticFunction.rieszMean a (r + 1) (y - h) - M_succ (y - h)| ≤ E_succ)
    (hE_mid : |ArithmeticFunction.rieszMean a (r + 1) y - M_succ y| ≤ E_succ)
    (hE_hi : |ArithmeticFunction.rieszMean a (r + 1) (y + h) - M_succ (y + h)| ≤ E_succ) :
    |ArithmeticFunction.rieszMean a r y - M_r y| ≤ 2 * E_succ / h + h * D_r + B_r := by
  have hy_nn : 0 ≤ y := hh.le.trans hhy
  have hlip : ∀ u v : ℝ, u ∈ Set.Icc (y - h) (y + h) → v ∈ Set.Icc (y - h) (y + h) →
      |M_r u - M_r v| ≤ D_r * |u - v| := by
    intro u v hu hv
    have h1 := (convex_Icc (y - h) (y + h)).norm_image_sub_le_of_norm_deriv_le
      (fun t ht ↦ (hdiff_r t ht).1)
      (fun t ht ↦ by simpa [Real.norm_eq_abs] using (hdiff_r t ht).2) hv hu
    simpa [Real.norm_eq_abs] using h1
  -- Forward difference upper bound
  have hupper : ArithmeticFunction.rieszMean a r y - M_r y ≤ 2 * E_succ / h + h * D_r + B_r := by
    have hle := ArithmeticFunction.le_rieszMean_diff ha r hy_nn hh
    have hsub_hi := (abs_le.mp hE_hi).2
    have hsub_mid := (abs_le.mp hE_mid).1
    have hslope_le :
        (ArithmeticFunction.rieszMean a (r + 1) (y + h) -
            ArithmeticFunction.rieszMean a (r + 1) y) / h ≤
        (M_succ (y + h) - M_succ y) / h + 2 * E_succ / h := by
      rw [← add_div]
      exact div_le_div_of_nonneg_right (by linarith) hh.le
    obtain ⟨ξ, hξ_mem, hξ_eq⟩ := exists_hasDerivAt_eq_slope M_succ (fun t ↦ M_r t + R_r t)
      (by linarith : y < y + h)
      (fun t ht ↦ (hderiv_succ t ⟨by linarith [ht.1], ht.2⟩).continuousAt.continuousWithinAt)
      (fun t ht ↦ hderiv_succ t ⟨by linarith [ht.1], ht.2.le⟩)
    have hξ_Icc : ξ ∈ Set.Icc (y - h) (y + h) := ⟨by linarith [hξ_mem.1], hξ_mem.2.le⟩
    have hy_Icc : y ∈ Set.Icc (y - h) (y + h) := ⟨by linarith, by linarith⟩
    have hM_diff : |M_r ξ - M_r y| ≤ h * D_r := by
      have h1 := hlip ξ y hξ_Icc hy_Icc
      have h2 : |ξ - y| ≤ h := by rw [abs_of_pos (by linarith [hξ_mem.1])]; linarith [hξ_mem.2]
      calc |M_r ξ - M_r y| ≤ D_r * |ξ - y| := h1
        _ ≤ D_r * h := mul_le_mul_of_nonneg_left h2 hDr
        _ = h * D_r := mul_comm _ _
    have hR_ξ := (abs_le.mp (hR_bd ξ hξ_Icc)).2
    have hM_ξ := (abs_le.mp hM_diff).2
    have hslope_eq : (M_succ (y + h) - M_succ y) / h = M_r ξ + R_r ξ := by
      rw [show y + h - y = h by ring] at hξ_eq
      exact hξ_eq.symm
    linarith
  -- Backward difference lower bound
  have hlower : -(2 * E_succ / h + h * D_r + B_r) ≤ ArithmeticFunction.rieszMean a r y - M_r y := by
    have hge := ArithmeticFunction.rieszMean_diff_le ha r hh hhy
    have hsub_mid := (abs_le.mp hE_mid).1
    have hsub_lo := (abs_le.mp hE_lo).2
    have hslope_ge :
        (M_succ y - M_succ (y - h)) / h - 2 * E_succ / h ≤
        (ArithmeticFunction.rieszMean a (r + 1) y -
            ArithmeticFunction.rieszMean a (r + 1) (y - h)) / h := by
      rw [← sub_div]
      exact div_le_div_of_nonneg_right (by linarith) hh.le
    obtain ⟨ξ, hξ_mem, hξ_eq⟩ := exists_hasDerivAt_eq_slope M_succ (fun t ↦ M_r t + R_r t)
      (by linarith : y - h < y)
      (fun t ht ↦ (hderiv_succ t ⟨ht.1, by linarith [ht.2]⟩).continuousAt.continuousWithinAt)
      (fun t ht ↦ hderiv_succ t ⟨ht.1.le, by linarith [ht.2]⟩)
    have hξ_Icc : ξ ∈ Set.Icc (y - h) (y + h) := ⟨hξ_mem.1.le, by linarith [hξ_mem.2]⟩
    have hy_Icc : y ∈ Set.Icc (y - h) (y + h) := ⟨by linarith, by linarith⟩
    have hM_diff : |M_r ξ - M_r y| ≤ h * D_r := by
      have h1 := hlip ξ y hξ_Icc hy_Icc
      have h2 : |ξ - y| ≤ h := by
        rw [abs_of_neg (by linarith [hξ_mem.2])]; linarith [hξ_mem.1]
      calc |M_r ξ - M_r y| ≤ D_r * |ξ - y| := h1
        _ ≤ D_r * h := mul_le_mul_of_nonneg_left h2 hDr
        _ = h * D_r := mul_comm _ _
    have hR_ξ := (abs_le.mp (hR_bd ξ hξ_Icc)).1
    have hM_ξ := (abs_le.mp hM_diff).1
    have hslope_eq : (M_succ y - M_succ (y - h)) / h = M_r ξ + R_r ξ := by
      rw [show y - (y - h) = h by ring] at hξ_eq
      exact hξ_eq.symm
    linarith
  exact abs_le.mpr ⟨hlower, hupper⟩

end PaperLib
