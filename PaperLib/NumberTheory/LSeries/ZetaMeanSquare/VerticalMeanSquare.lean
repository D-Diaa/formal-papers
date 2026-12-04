module

public import Mathlib.NumberTheory.LSeries.RiemannZeta

import PaperLib.NumberTheory.LSeries.ZetaMeanSquare.PolyBounds
import TauCeti.NumberTheory.LSeries.RiemannZeta

/-!
# Hardy–Littlewood Vertical Mean-Square Asymptotics for `riemannZeta`

This module formalizes the Hardy–Littlewood (1922) vertical mean-square asymptotic for
$\zeta(\sigma + i t)$ on the half-plane $\sigma > 1/2$ in `namespace RiemannZeta`, strictly in
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Definition and basic analytic API**:
   - `RiemannZeta.zetaVerticalMeanSquare`:
     $I(\sigma, T) := \int_1^T \|\zeta(\sigma + i t)\|^2\,dt$;
   - `RiemannZeta.zetaVerticalMeanSquare_def`, `RiemannZeta.zetaVerticalMeanSquare_one`,
     `RiemannZeta.continuousOn_norm_riemannZeta_vertical_sq`,
     `RiemannZeta.intervalIntegrable_norm_riemannZeta_vertical_sq`,
     `RiemannZeta.continuousOn_zetaVerticalMeanSquare`, `RiemannZeta.zetaVerticalMeanSquare_sub`,
     `RiemannZeta.monotoneOn_zetaVerticalMeanSquare`, `RiemannZeta.zetaVerticalMeanSquare_nonneg`,
     `RiemannZeta.im_riemannZeta_two_mul_eq_zero`, `RiemannZeta.one_lt_re_riemannZeta_two_mul`,
     and `RiemannZeta.re_riemannZeta_two_mul_pos`.
2. **Hardy–Littlewood (1922) mean-square error bounds**:
   - `RiemannZeta.isBigO_zetaVerticalMeanSquare_sub_of_lt_one` ($1/2 < \sigma < 1$,
     $O(T^{3/2 - \sigma})$);
   - `RiemannZeta.isBigO_zetaVerticalMeanSquare_one_sub` ($\sigma = 1$, $O((\log T)^3)$);
   - `RiemannZeta.isBigO_zetaVerticalMeanSquare_sub_of_one_lt` ($\sigma > 1$, $O(1)$).
3. **Unified exports and sharpness counterexample**:
   - `RiemannZeta.isBigO_zetaVerticalMeanSquare_sub`,
     `RiemannZeta.isLittleO_zetaVerticalMeanSquare_sub`,
     `RiemannZeta.isEquivalent_zetaVerticalMeanSquare`,
     `RiemannZeta.tendsto_avg_integral_norm_riemannZeta_vertical_sq`,
     `RiemannZeta.tendsto_avg_integral_norm_riemannZeta_vertical_sq_scaled`,
     `RiemannZeta.abs_zetaVerticalMeanSquare_ten_sub_ge`, and
     `RiemannZeta.not_isBigO_zetaVerticalMeanSquare_ten_errata`.

## Main declarations

- `RiemannZeta.zetaVerticalMeanSquare`, `RiemannZeta.zetaVerticalMeanSquare_def`,
  `RiemannZeta.zetaVerticalMeanSquare_one`,
  `RiemannZeta.continuousOn_norm_riemannZeta_vertical_sq`,
  `RiemannZeta.intervalIntegrable_norm_riemannZeta_vertical_sq`,
  `RiemannZeta.continuousOn_zetaVerticalMeanSquare`, `RiemannZeta.zetaVerticalMeanSquare_sub`,
  `RiemannZeta.monotoneOn_zetaVerticalMeanSquare`, `RiemannZeta.zetaVerticalMeanSquare_nonneg`,
  `RiemannZeta.im_riemannZeta_two_mul_eq_zero`, `RiemannZeta.one_lt_re_riemannZeta_two_mul`,
  `RiemannZeta.re_riemannZeta_two_mul_pos`
- `RiemannZeta.isBigO_zetaVerticalMeanSquare_sub_of_lt_one`,
  `RiemannZeta.isBigO_zetaVerticalMeanSquare_one_sub`,
  `RiemannZeta.isBigO_zetaVerticalMeanSquare_sub_of_one_lt`
- `RiemannZeta.isBigO_zetaVerticalMeanSquare_sub`,
  `RiemannZeta.isLittleO_zetaVerticalMeanSquare_sub`,
  `RiemannZeta.isEquivalent_zetaVerticalMeanSquare`,
  `RiemannZeta.tendsto_avg_integral_norm_riemannZeta_vertical_sq`,
  `RiemannZeta.tendsto_avg_integral_norm_riemannZeta_vertical_sq_scaled`,
  `RiemannZeta.abs_zetaVerticalMeanSquare_ten_sub_ge`,
  `RiemannZeta.not_isBigO_zetaVerticalMeanSquare_ten_errata`
-/

@[expose] public section

open Asymptotics Complex Filter MeasureTheory Real Set
open scoped Topology Interval

namespace RiemannZeta

/-! ### 1. Definition & basic analytic API -/

/-- The vertical mean-square integral of the Riemann zeta function along $\mathrm{Re}(s) = \sigma$
from height `1` up to `T`: $\int_1^T \|\zeta(\sigma + i t)\|^2\,dt$. -/
noncomputable def zetaVerticalMeanSquare (σ T : ℝ) : ℝ :=
  ∫ t in (1 : ℝ)..T, ‖riemannZeta ((σ : ℂ) + (t : ℂ) * I)‖ ^ 2

/-- Defining equation for `RiemannZeta.zetaVerticalMeanSquare`. -/
theorem zetaVerticalMeanSquare_def (σ T : ℝ) :
    zetaVerticalMeanSquare σ T =
      ∫ t in (1 : ℝ)..T, ‖riemannZeta ((σ : ℂ) + (t : ℂ) * I)‖ ^ 2 :=
  rfl

/-- At `T = 1`, the vertical mean-square integral vanishes. -/
@[simp, grind =]
theorem zetaVerticalMeanSquare_one (σ : ℝ) : zetaVerticalMeanSquare σ 1 = 0 := by
  rw [zetaVerticalMeanSquare_def, intervalIntegral.integral_same]

private lemma vertical_ne_one (σ : ℝ) {t : ℝ} (ht : 1 ≤ t) :
    (σ : ℂ) + (t : ℂ) * I ≠ 1 := by
  intro h
  have him := congrArg Complex.im h
  simp only [add_im, ofReal_im, mul_im, ofReal_re, I_im, mul_one, I_re, mul_zero,
    add_zero, zero_add, one_im] at him
  linarith

/-- For every $\sigma \in \mathbb{R}$, the integrand $t \mapsto \|\zeta(\sigma + i t)\|^2$ is
continuous on $[1, \infty)$. -/
theorem continuousOn_norm_riemannZeta_vertical_sq (σ : ℝ) :
    ContinuousOn (fun t : ℝ ↦ ‖riemannZeta ((σ : ℂ) + (t : ℂ) * I)‖ ^ 2) (Set.Ici 1) := by
  refine ContinuousOn.pow (ContinuousOn.norm fun t ht ↦ ?_) 2
  exact (ContinuousAt.comp (g := riemannZeta) (f := fun u : ℝ ↦ (σ : ℂ) + (u : ℂ) * I)
    (differentiableAt_riemannZeta (vertical_ne_one σ ht)).continuousAt
    (by fun_prop)).continuousWithinAt

/-- For every $\sigma \in \mathbb{R}$ and $a, b \ge 1$, the integrand
$t \mapsto \|\zeta(\sigma + i t)\|^2$ is interval-integrable on `a..b`. -/
theorem intervalIntegrable_norm_riemannZeta_vertical_sq {σ a b : ℝ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    IntervalIntegrable (fun t : ℝ ↦ ‖riemannZeta ((σ : ℂ) + (t : ℂ) * I)‖ ^ 2) volume a b := by
  have hsub : Set.uIcc a b ⊆ Set.Ici (1 : ℝ) := fun t ht ↦ by
    rcases Set.mem_uIcc.mp ht with ⟨hat, _⟩ | ⟨hbt, _⟩
    · exact ha.trans hat
    · exact hb.trans hbt
  exact ((continuousOn_norm_riemannZeta_vertical_sq σ).mono hsub).intervalIntegrable

/-- For every $\sigma \in \mathbb{R}$, `RiemannZeta.zetaVerticalMeanSquare σ` is continuous on
$[1, \infty)$. -/
theorem continuousOn_zetaVerticalMeanSquare (σ : ℝ) :
    ContinuousOn (zetaVerticalMeanSquare σ) (Set.Ici 1) := by
  have hfun : zetaVerticalMeanSquare σ =
      fun T : ℝ ↦ ∫ t in (1 : ℝ)..T, ‖riemannZeta ((σ : ℂ) + (t : ℂ) * I)‖ ^ 2 :=
    funext (zetaVerticalMeanSquare_def σ)
  rw [hfun]
  intro T hT
  have hT1 : (1 : ℝ) ≤ T + 1 := by linarith [Set.mem_Ici.mp hT]
  have hint := intervalIntegrable_norm_riemannZeta_vertical_sq (σ := σ) le_rfl hT1
  have hcont := intervalIntegral.continuousOn_primitive_interval' hint Set.left_mem_uIcc
  have hmem : [[(1 : ℝ), T + 1]] ∈ 𝓝[Set.Ici 1] T := by
    rw [Set.uIcc_of_le hT1, mem_nhdsWithin_iff_exists_mem_nhds_inter]
    exact ⟨Set.Iio (T + 1), Iio_mem_nhds (by linarith), fun _ hx ↦ ⟨hx.2, hx.1.le⟩⟩
  exact (hcont T (Set.mem_uIcc.mpr (Or.inl ⟨hT, by linarith⟩))).mono_of_mem_nhdsWithin hmem

/-- Interval-difference identity on $[1, \infty)$: for $a, b \ge 1$,
`zetaVerticalMeanSquare σ b - zetaVerticalMeanSquare σ a = ∫ t in a..b, ‖ζ(σ + i t)‖^2`. -/
theorem zetaVerticalMeanSquare_sub {σ a b : ℝ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    zetaVerticalMeanSquare σ b - zetaVerticalMeanSquare σ a =
      ∫ t in a..b, ‖riemannZeta ((σ : ℂ) + (t : ℂ) * I)‖ ^ 2 := by
  rw [zetaVerticalMeanSquare_def, zetaVerticalMeanSquare_def]
  exact intervalIntegral.integral_interval_sub_left
    (intervalIntegrable_norm_riemannZeta_vertical_sq le_rfl hb)
    (intervalIntegrable_norm_riemannZeta_vertical_sq le_rfl ha)

/-- For every $\sigma \in \mathbb{R}$, `RiemannZeta.zetaVerticalMeanSquare σ` is monotone on
$[1, \infty)$. -/
theorem monotoneOn_zetaVerticalMeanSquare (σ : ℝ) :
    MonotoneOn (zetaVerticalMeanSquare σ) (Set.Ici 1) := fun _ ha _ hb hab ↦ by
  rw [← sub_nonneg, zetaVerticalMeanSquare_sub ha hb]
  exact intervalIntegral.integral_nonneg hab fun _ _ ↦ sq_nonneg _

/-- For $T \ge 1$, `0 ≤ zetaVerticalMeanSquare σ T`. -/
theorem zetaVerticalMeanSquare_nonneg {σ T : ℝ} (hT : 1 ≤ T) :
    0 ≤ zetaVerticalMeanSquare σ T :=
  zetaVerticalMeanSquare_one σ ▸ monotoneOn_zetaVerticalMeanSquare σ le_rfl hT hT

/-- For $\sigma > 1/2$, $\zeta(2\sigma)$ has vanishing imaginary part. -/
theorem im_riemannZeta_two_mul_eq_zero {σ : ℝ} (hσ : 1 / 2 < σ) :
    (riemannZeta ((2 * σ : ℝ) : ℂ)).im = 0 := by
  have h1 : (1 : ℝ) < ((2 * σ : ℝ) : ℂ).re := by simp; linarith
  have hζ : riemannZeta ((2 * σ : ℝ) : ℂ) =
      ((∑' n : ℕ, ((n : ℝ) + 1) ^ (-(2 * σ)) : ℝ) : ℂ) := by
    rw [zeta_eq_tsum_one_div_nat_add_one_cpow h1, Complex.ofReal_tsum]
    congr 1 with n
    rw [Complex.ofReal_cpow (by positivity), one_div, ← Complex.cpow_neg]
    norm_cast
  rw [hζ, Complex.ofReal_im]

/-- For $\sigma > 1/2$, $1 < \mathrm{Re}(\zeta(2\sigma))$. -/
theorem one_lt_re_riemannZeta_two_mul {σ : ℝ} (hσ : 1 / 2 < σ) :
    1 < (riemannZeta ((2 * σ : ℝ) : ℂ)).re := by
  have hs := TauCeti.hasSum_nat_rpow_neg_riemannZeta_re (s := 2 * σ) (by linarith)
  have hpart := hs.summable.sum_add_tsum_nat_add 3
  have htail : 0 ≤ ∑' k : ℕ, ((k + 3 : ℕ) : ℝ) ^ (-(2 * σ)) :=
    tsum_nonneg fun _ ↦ Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hsum3 : ∑ n ∈ Finset.range 3, (n : ℝ) ^ (-(2 * σ)) = 1 + (2 : ℝ) ^ (-(2 * σ)) := by
    simp [Finset.sum_range_succ, Real.zero_rpow (by linarith : -(2 * σ) ≠ 0)]
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ (-(2 * σ)) := Real.rpow_pos_of_pos two_pos _
  rw [hs.tsum_eq] at hpart; linarith

/-- For $\sigma > 1/2$, $0 < \mathrm{Re}(\zeta(2\sigma))$. -/
theorem re_riemannZeta_two_mul_pos {σ : ℝ} (hσ : 1 / 2 < σ) :
    0 < (riemannZeta ((2 * σ : ℝ) : ℂ)).re :=
  zero_lt_one.trans (one_lt_re_riemannZeta_two_mul hσ)

/-! ### 2. Hardy–Littlewood (1922) Mean-Square Error Bounds -/

/-- Hardy–Littlewood (1922) mean-square error bound in the critical strip $1/2 < \sigma < 1$:
$I(\sigma, T) - \mathrm{Re}(\zeta(2\sigma)) T = O(T^{3/2 - \sigma})$ as $T \to +\infty$. -/
theorem isBigO_zetaVerticalMeanSquare_sub_of_lt_one {σ : ℝ} (hσ₀ : 1 / 2 < σ) (hσ₁ : σ < 1) :
    (fun T : ℝ ↦ zetaVerticalMeanSquare σ T - (riemannZeta ((2 * σ : ℝ) : ℂ)).re * T)
      =O[Filter.atTop] fun T : ℝ ↦ T ^ ((3 / 2 : ℝ) - σ) := by
  let M : ℝ := (riemannZeta ((2 * σ : ℝ) : ℂ)).re
  let α : ℝ := (σ - 1 / 2) / 2
  have hα_pos : 0 < α := by dsimp only [α]; linarith
  obtain ⟨C_E, hCE_pos, hCE⟩ :=
    exists_norm_riemannZeta_sub_dirPoly_le (σ := σ) (γ := 1 / 2) hσ₀ hσ₁.le (by norm_num)
      (fun _ ↦ le_rfl)
  let η : ℝ := (σ - 1 / 2) / 4
  have hη_pos : 0 < η := by dsimp only [η]; linarith
  have hc2s : 0 < 2 - 2 * σ := by linarith
  have hc1s : 0 < 1 - σ := by linarith
  have hc2s1 : 0 < 2 * σ - 1 := by linarith
  let C_off1 : ℝ := 2 * (1 + 1 / η) * (1 + 1 / (2 - 2 * σ)) * (2 : ℝ) ^ (2 - 2 * σ)
  let C_off2 : ℝ := (1 + 1 / (1 - σ)) ^ 2 * (2 : ℝ) ^ (2 - 2 * σ)
  let C_D : ℝ := (1 + 1 / (2 * σ - 1)) + 4 * (2 * C_off1 + (Real.log 2)⁻¹ * C_off2)
  have hCD_pos : 0 < C_D := by dsimp only [C_D, C_off1, C_off2]; positivity
  let C_B : ℝ := (M + C_D + 2 * C_E ^ 2) + C_D
  have hblock : ∀ A B : ℝ, 2 ≤ A → A ≤ B → B ≤ 2 * A →
      |(∫ t in A..B, ‖riemannZeta ((σ : ℂ) + (t : ℂ) * I)‖ ^ 2) - (B - A) * M| ≤
        C_B * A ^ ((3 / 2 : ℝ) - σ) := by
    intro A B hA hAB hB
    let N : ℕ := ⌈A ^ (1 + α)⌉₊
    have hA_pos : 0 < A := by linarith
    have hA1 : 1 ≤ A := by linarith
    obtain ⟨hN1, hN_ge, hN_le⟩ := ceil_rpow_bounds hA hα_pos
    change 1 ≤ N at hN1
    change A ^ (1 + α) ≤ (N : ℝ) at hN_ge
    change (N : ℝ) ≤ 2 * A ^ (1 + α) at hN_le
    have h1_N : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN1
    obtain ⟨hsum_dir_le, htail_le⟩ := dirPoly_diag_bounds hσ₀ hN1
    have hdiag_err : (B - A) * (M - ∑ n ∈ Finset.Ico 1 N, (n : ℝ) ^ (-2 * σ)) ≤
        (1 + 1 / (2 * σ - 1)) * A ^ ((3 / 2 : ℝ) - σ) := by
      have hc21_nn : 0 ≤ 1 + 1 / (2 * σ - 1) := by positivity
      have hN_tail : (N : ℝ) ^ (1 - 2 * σ) ≤ A ^ ((1 + α) * (1 - 2 * σ)) :=
        (Real.rpow_le_rpow_of_nonpos (by positivity) hN_ge (by linarith)).trans_eq
          (Real.rpow_mul hA_pos.le _ _).symm
      have hexp : 1 + (1 + α) * (1 - 2 * σ) ≤ (3 / 2 : ℝ) - σ := by dsimp only [α]; nlinarith
      calc
        (B - A) * (M - ∑ n ∈ Finset.Ico 1 N, (n : ℝ) ^ (-2 * σ))
            ≤ A * ((1 + 1 / (2 * σ - 1)) * (N : ℝ) ^ (1 - 2 * σ)) :=
              mul_le_mul (by linarith) htail_le (sub_nonneg.mpr hsum_dir_le) hA_pos.le
        _ ≤ (1 + 1 / (2 * σ - 1)) * (A ^ (1 : ℝ) * A ^ ((1 + α) * (1 - 2 * σ))) := by
            rw [Real.rpow_one]
            exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hN_tail hc21_nn)
              hA_pos.le).trans_eq (by ring)
        _ ≤ (1 + 1 / (2 * σ - 1)) * A ^ ((3 / 2 : ℝ) - σ) := by
            rw [← Real.rpow_add hA_pos]
            exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hA1 hexp) hc21_nn
    have hN_pow2 : (N : ℝ) ^ (2 - 2 * σ) ≤ (2 : ℝ) ^ (2 - 2 * σ) * A ^ ((1 + α) * (2 - 2 * σ)) :=
      (Real.rpow_le_rpow (by positivity) hN_le hc2s.le).trans_eq
        (by rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_mul hA_pos.le])
    have hnear_sum : (∑ m ∈ Finset.Ico 1 N, (m : ℝ) ^ (1 - 2 * σ) * (1 + Real.log m)) ≤
        C_off1 * A ^ ((3 / 2 : ℝ) - σ) := by
      have hm_bd : ∀ m ∈ Finset.Ico 1 N, (m : ℝ) ^ (1 - 2 * σ) * (1 + Real.log m) ≤
          (1 + 1 / η) * (N : ℝ) ^ η * (m : ℝ) ^ (-(2 * σ - 1)) := fun m hm ↦ by
        have hm1 : 1 ≤ m := (Finset.mem_Ico.mp hm).1
        have hm_r : (1 : ℝ) ≤ m := by exact_mod_cast hm1
        have hm_le_N : (m : ℝ) ≤ N := by exact_mod_cast (Finset.mem_Ico.mp hm).2.le
        have hlogm : 1 + Real.log m ≤ (1 + 1 / η) * (N : ℝ) ^ η := by
          have hmη := Real.rpow_le_rpow (Nat.cast_nonneg m) hm_le_N hη_pos.le
          have h1Nη := Real.one_le_rpow h1_N hη_pos.le
          calc
            1 + Real.log m ≤ 1 + (m : ℝ) ^ η / η := add_le_add le_rfl (log_le_rpow_div hη_pos hm_r)
            _ ≤ (N : ℝ) ^ η + (N : ℝ) ^ η / η :=
              add_le_add h1Nη (div_le_div_of_nonneg_right hmη hη_pos.le)
            _ = (1 + 1 / η) * (N : ℝ) ^ η := by ring
        rw [show (1 - 2 * σ) = -(2 * σ - 1) by ring, mul_comm ((m : ℝ) ^ (-(2 * σ - 1)))]
        exact mul_le_mul_of_nonneg_right hlogm (by positivity)
      have hsum_p' : (∑ m ∈ Finset.Ico 1 N, (m : ℝ) ^ (-(2 * σ - 1))) ≤
          (1 + 1 / (2 - 2 * σ)) * (N : ℝ) ^ (2 - 2 * σ) := by
        have hp := sum_Ico_rpow_neg_le (p := 2 * σ - 1) (by linarith) (by linarith) hN1
        rw [show 1 - (2 * σ - 1) = 2 - 2 * σ by ring] at hp
        have h1_le := Real.one_le_rpow h1_N hc2s.le
        calc
          ∑ m ∈ Finset.Ico 1 N, (m : ℝ) ^ (-(2 * σ - 1))
              ≤ 1 + (N : ℝ) ^ (2 - 2 * σ) / (2 - 2 * σ) := hp
          _ ≤ (N : ℝ) ^ (2 - 2 * σ) + (N : ℝ) ^ (2 - 2 * σ) / (2 - 2 * σ) := add_le_add h1_le le_rfl
          _ = (1 + 1 / (2 - 2 * σ)) * (N : ℝ) ^ (2 - 2 * σ) := by ring
      have hN_eta : (N : ℝ) ^ η ≤ (2 : ℝ) ^ η * A ^ ((1 + α) * η) :=
        (Real.rpow_le_rpow (by positivity) hN_le hη_pos.le).trans_eq
          (by rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_mul hA_pos.le])
      have hexp_near : (1 + α) * η + (1 + α) * (2 - 2 * σ) ≤ (3 / 2 : ℝ) - σ := by
        dsimp only [α, η]; nlinarith [sq_nonneg (σ - 1 / 2)]
      have h2eta : (2 : ℝ) ^ η ≤ 2 :=
        (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by dsimp only [η]; linarith)).trans_eq
          (Real.rpow_one 2)
      have hA_mul : A ^ ((1 + α) * η) * A ^ ((1 + α) * (2 - 2 * σ)) =
          A ^ ((1 + α) * η + (1 + α) * (2 - 2 * σ)) := (Real.rpow_add hA_pos _ _).symm
      calc
        ∑ m ∈ Finset.Ico 1 N, (m : ℝ) ^ (1 - 2 * σ) * (1 + Real.log m)
            ≤ (1 + 1 / η) * (N : ℝ) ^ η * ∑ m ∈ Finset.Ico 1 N, (m : ℝ) ^ (-(2 * σ - 1)) :=
              (Finset.sum_le_sum hm_bd).trans_eq (Finset.mul_sum _ _ _).symm
        _ ≤ (1 + 1 / η) * (1 + 1 / (2 - 2 * σ)) * ((N : ℝ) ^ η * (N : ℝ) ^ (2 - 2 * σ)) :=
            (mul_le_mul_of_nonneg_left hsum_p' (by positivity)).trans_eq (by ring)
        _ ≤ (1 + 1 / η) * (1 + 1 / (2 - 2 * σ)) *
              (((2 : ℝ) ^ η * A ^ ((1 + α) * η)) *
                ((2 : ℝ) ^ (2 - 2 * σ) * A ^ ((1 + α) * (2 - 2 * σ)))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul hN_eta hN_pow2 (by positivity) (by positivity))
              (by positivity)
        _ = (1 + 1 / η) * (1 + 1 / (2 - 2 * σ)) * (2 : ℝ) ^ (2 - 2 * σ) *
              ((2 : ℝ) ^ η * A ^ ((1 + α) * η + (1 + α) * (2 - 2 * σ))) := by
            rw [← hA_mul]; ring
        _ ≤ C_off1 * A ^ ((3 / 2 : ℝ) - σ) := by
            dsimp only [C_off1]
            exact (mul_le_mul_of_nonneg_left (mul_le_mul h2eta
              (Real.rpow_le_rpow_of_exponent_le hA1 hexp_near) (by positivity) zero_le_two)
              (by positivity)).trans_eq (by ring)
    have hfar_sum :
        (∑ n ∈ Finset.Ico 1 N, (n : ℝ) ^ (-σ)) ^ 2 ≤ C_off2 * A ^ ((3 / 2 : ℝ) - σ) := by
      have hq' : ∑ n ∈ Finset.Ico 1 N, (n : ℝ) ^ (-σ) ≤ (1 + 1 / (1 - σ)) * (N : ℝ) ^ (1 - σ) :=
        ((sum_Ico_rpow_neg_le (p := σ) (by linarith) hσ₁ hN1).trans
          (add_le_add (Real.one_le_rpow h1_N hc1s.le) le_rfl)).trans_eq (by ring)
      have hsq_le : (∑ n ∈ Finset.Ico 1 N, (n : ℝ) ^ (-σ)) ^ 2 ≤
          (1 + 1 / (1 - σ)) ^ 2 * (N : ℝ) ^ (2 - 2 * σ) := by
        have h1 := pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ ↦ by positivity) hq' 2
        rw [mul_pow, ← Real.rpow_natCast ((N : ℝ) ^ (1 - σ)) 2,
          ← Real.rpow_mul (Nat.cast_nonneg _), Nat.cast_ofNat] at h1
        exact h1.trans_eq (by congr 2; ring)
      have hexp_far : (1 + α) * (2 - 2 * σ) ≤ (3 / 2 : ℝ) - σ := by dsimp only [α]; nlinarith
      calc
        (∑ n ∈ Finset.Ico 1 N, (n : ℝ) ^ (-σ)) ^ 2
            ≤ (1 + 1 / (1 - σ)) ^ 2 * ((2 : ℝ) ^ (2 - 2 * σ) * A ^ ((1 + α) * (2 - 2 * σ))) :=
              hsq_le.trans (mul_le_mul_of_nonneg_left hN_pow2 (sq_nonneg _))
        _ = C_off2 * A ^ ((1 + α) * (2 - 2 * σ)) := by dsimp only [C_off2]; ring
        _ ≤ C_off2 * A ^ ((3 / 2 : ℝ) - σ) := mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow_of_exponent_le hA1 hexp_far) (by dsimp only [C_off2]; positivity)
    have hdir_bd : |(∫ t in A..B, ‖dirPoly N σ t‖ ^ 2) - (B - A) * M| ≤
        C_D * A ^ ((3 / 2 : ℝ) - σ) := by
      have hbd := dirPoly_block_error_le (by linarith) hAB hsum_dir_le hdiag_err hnear_sum hfar_sum
      dsimp only [C_D]; linarith [hbd]
    have hD_lin : C_D * A ^ ((3 / 2 : ℝ) - σ) ≤ C_D * A :=
      mul_le_mul_of_nonneg_left ((Real.rpow_le_rpow_of_exponent_le hA1 (by linarith)).trans_eq
        (Real.rpow_one A)) hCD_pos.le
    have hzeta := abs_integral_zeta_block_le hA hAB hB (by norm_num)
      (re_riemannZeta_two_mul_pos hσ₀).le
      (intervalIntegrable_norm_riemannZeta_vertical_sq (by linarith) (by linarith)) hdir_bd hD_lin
      (hCE A hA)
    have hhalf_le := Real.rpow_le_rpow_of_exponent_le hA1 (show 1 - (1 / 2 : ℝ) ≤ (3 / 2 : ℝ) - σ by
      linarith)
    have hcoef : 0 ≤ M + C_D + 2 * C_E ^ 2 := by
      have := (re_riemannZeta_two_mul_pos hσ₀).le; positivity
    exact hzeta.trans ((add_le_add (mul_le_mul_of_nonneg_left hhalf_le hcoef) le_rfl).trans_eq
      (by dsimp only [C_B]; ring))
  let θ : ℝ := (3 / 2 : ℝ) - σ
  have hθ_pos : 0 < θ := by dsimp only [θ]; linarith
  let q : ℝ := (2 : ℝ) ^ θ
  have hq_gt1 : 1 < q := Real.one_lt_rpow one_lt_two hθ_pos
  let C₀ : ℝ := |(∫ t in (1 : ℝ)..2, ‖riemannZeta ((σ : ℂ) + (t : ℂ) * I)‖ ^ 2) - 2 * M|
  have hCB_nn : 0 ≤ C_B := by
    have := (re_riemannZeta_two_mul_pos hσ₀).le; dsimp only [C_B]; positivity
  refine IsBigO.of_bound (C₀ + C_B * (q / (q - 1))) ?_
  filter_upwards [eventually_ge_atTop (2 : ℝ)] with T hT
  have hT_pos : 0 < T := by linarith
  have hdy := dyadic_decomposition_bound (continuousOn_norm_riemannZeta_vertical_sq σ) M hblock hT
  let K : ℕ := Nat.log 2 ⌊T⌋₊
  have h2K_le : (2 : ℝ) ^ K ≤ T := by
    have hn2 : 2 ≤ ⌊T⌋₊ := Nat.le_floor (by exact_mod_cast hT)
    have h1 : ((2 ^ K : ℕ) : ℝ) ≤ (⌊T⌋₊ : ℝ) := by exact_mod_cast Nat.pow_log_le_self 2 (by omega)
    push_cast at h1; exact h1.trans (Nat.floor_le hT_pos.le)
  have hgeom : ∑ k ∈ Finset.Ico 1 (K + 1), C_B * ((2 : ℝ) ^ k) ^ θ ≤
      C_B * (q / (q - 1)) * T ^ θ := by
    have hpow_eq : ∀ k : ℕ, ((2 : ℝ) ^ k) ^ θ = q ^ k := fun k ↦ by
      dsimp only [q]
      rw [← Real.rpow_natCast (2 : ℝ) k, ← Real.rpow_mul zero_le_two, mul_comm (k : ℝ) θ,
        Real.rpow_mul zero_le_two, Real.rpow_natCast]
    simp_rw [← Finset.mul_sum, hpow_eq]
    have hsub : ∑ k ∈ Finset.Ico 1 (K + 1), q ^ k ≤ ∑ k ∈ Finset.range (K + 1), q ^ k :=
      Finset.sum_le_sum_of_subset_of_nonneg
        (fun k hk ↦ Finset.mem_range.mpr (Finset.mem_Ico.mp hk).2) (fun _ _ _ ↦ by positivity)
    have hqK_le : q ^ K ≤ T ^ θ := (hpow_eq K) ▸ Real.rpow_le_rpow (by positivity) h2K_le hθ_pos.le
    have hfrac : (q ^ (K + 1) - 1) / (q - 1) ≤ (q / (q - 1)) * T ^ θ := by
      have hq1_pos : 0 < q - 1 := sub_pos.mpr hq_gt1
      calc
        (q ^ (K + 1) - 1) / (q - 1) ≤ q ^ (K + 1) / (q - 1) := by gcongr; linarith
        _ = (q / (q - 1)) * q ^ K := by rw [pow_succ']; ring
        _ ≤ (q / (q - 1)) * T ^ θ := by gcongr
    exact (mul_le_mul_of_nonneg_left ((hsub.trans_eq (geom_sum_eq hq_gt1.ne' (K + 1))).trans
      hfrac) hCB_nn).trans_eq (by ring)
  rw [Real.norm_eq_abs, Real.norm_of_nonneg (Real.rpow_nonneg hT_pos.le _),
    zetaVerticalMeanSquare_def]
  have hC0 : C₀ ≤ C₀ * T ^ θ := le_mul_of_one_le_right (abs_nonneg _)
    (Real.one_le_rpow (by linarith) hθ_pos.le)
  exact hdy.trans ((add_le_add hC0 hgeom).trans_eq (by ring))

/-- Hardy–Littlewood (1922) mean-square error bound on the line $\mathrm{Re}(s) = 1$:
$I(1, T) - \mathrm{Re}(\zeta(2)) T = O((\log T)^3)$ as $T \to +\infty$. -/
theorem isBigO_zetaVerticalMeanSquare_one_sub :
    (fun T : ℝ ↦ zetaVerticalMeanSquare 1 T - (riemannZeta (2 : ℂ)).re * T)
      =O[Filter.atTop] fun T : ℝ ↦ (Real.log T) ^ 3 := by
  let M : ℝ := (riemannZeta (2 : ℂ)).re
  have hM_eq : M = (riemannZeta ((2 * (1 : ℝ) : ℝ) : ℂ)).re := by dsimp only [M]; norm_num
  have hM_pos : 0 < M := hM_eq ▸ re_riemannZeta_two_mul_pos (by norm_num)
  let α : ℝ := (1 - 1 / 2) / 2
  have hα_pos : 0 < α := by dsimp only [α]; norm_num
  have hα_val : 1 + α = (5 / 4 : ℝ) := by dsimp only [α]; norm_num
  obtain ⟨C_E, hCE_pos, hCE⟩ :=
    exists_norm_riemannZeta_sub_dirPoly_le (σ := 1) (γ := 1) (by norm_num) le_rfl le_rfl
      (fun h ↦ absurd h (irrefl 1))
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  let C_off : ℝ := 4 * (2 + (Real.log 2)⁻¹) * (1 + Real.log 2 + 5 / 4) ^ 2
  let C_D : ℝ := 2 + C_off
  let D_lin : ℝ := 4 * C_D / (Real.log 2) ^ 2
  let C_B : ℝ := (M + D_lin + 2 * C_E ^ 2 + C_D) / (Real.log 2) ^ 2
  have hCD_pos : 0 < C_D := by dsimp only [C_D, C_off]; positivity
  have hCB_pos : 0 < C_B := by dsimp only [C_B, D_lin]; positivity
  have hblock : ∀ A B : ℝ, 2 ≤ A → A ≤ B → B ≤ 2 * A →
      |(∫ t in A..B, ‖riemannZeta ((1 : ℂ) + (t : ℂ) * I)‖ ^ 2) - (B - A) * M| ≤
        C_B * (Real.log A) ^ 2 := by
    intro A B hA hAB hB
    let N : ℕ := ⌈A ^ (1 + α)⌉₊
    have hA_pos : 0 < A := by linarith
    have hA1 : 1 ≤ A := by linarith
    have hlogA_ge : Real.log 2 ≤ Real.log A := Real.log_le_log (by norm_num) hA
    have hlogA_pos : 0 < Real.log A := hlog2_pos.trans_le hlogA_ge
    obtain ⟨hN1, hN_ge, hN_le⟩ := ceil_rpow_bounds hA hα_pos
    change 1 ≤ N at hN1
    change A ^ (1 + α) ≤ (N : ℝ) at hN_ge
    change (N : ℝ) ≤ 2 * A ^ (1 + α) at hN_le
    obtain ⟨hsum_dir_le, htail_le⟩ := dirPoly_diag_bounds (σ := 1) (by norm_num) hN1
    rw [← hM_eq] at hsum_dir_le htail_le
    have hlogN_le : 1 + Real.log N ≤ (1 + Real.log 2 + 5 / 4) * (Real.log A / Real.log 2) := by
      have hlogN : Real.log N ≤ Real.log 2 + (5 / 4 : ℝ) * Real.log A :=
        (Real.log_le_log (by positivity) hN_le).trans_eq (by
          rw [Real.log_mul two_ne_zero (Real.rpow_pos_of_pos hA_pos _).ne',
            Real.log_rpow hA_pos, hα_val])
      have h1_ratio : 1 ≤ Real.log A / Real.log 2 := (one_le_div hlog2_pos).mpr hlogA_ge
      have hlog2_lt1 : Real.log 2 ≤ 1 := by
        have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2); linarith
      have hlogA_ratio : Real.log A ≤ Real.log A / Real.log 2 :=
        (le_div_iff₀ hlog2_pos).mpr (mul_le_of_le_one_right hlogA_pos.le hlog2_lt1)
      have hlog2_ratio : Real.log 2 ≤ Real.log 2 * (Real.log A / Real.log 2) :=
        le_mul_of_one_le_right hlog2_pos.le h1_ratio
      nlinarith
    have h1_logA : 1 ≤ (Real.log A / Real.log 2) ^ 2 := by
      have := (one_le_div hlog2_pos).mpr hlogA_ge; nlinarith
    have hlogN_sq : (1 + Real.log N) ^ 2 ≤
        (1 + Real.log 2 + 5 / 4) ^ 2 * (Real.log A / Real.log 2) ^ 2 :=
      (pow_le_pow_left₀
        (by have := Real.log_nonneg (show (1 : ℝ) ≤ N by exact_mod_cast hN1); linarith)
        hlogN_le 2).trans_eq (by rw [mul_pow])
    have hharm_sum := sum_Ico_rpow_neg_one_le hN1
    have hnear_sum : (∑ m ∈ Finset.Ico 1 N, (m : ℝ) ^ (1 - 2 * (1 : ℝ)) * (1 + Real.log m)) ≤
        (1 + Real.log N) ^ 2 := by
      have hm_bd : ∀ m ∈ Finset.Ico 1 N, (m : ℝ) ^ (1 - 2 * (1 : ℝ)) * (1 + Real.log m) ≤
          (1 + Real.log N) * (m : ℝ) ^ (-(1 : ℝ)) := fun m hm ↦ by
        have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (Finset.mem_Ico.mp hm).1
        have hlogm : 1 + Real.log m ≤ 1 + Real.log N := by
          linarith [Real.log_le_log hm_pos
            (by exact_mod_cast (Finset.mem_Ico.mp hm).2.le : (m : ℝ) ≤ N)]
        rw [show (1 - 2 * (1 : ℝ)) = -(1 : ℝ) by ring, mul_comm ((m : ℝ) ^ (-(1 : ℝ)))]
        exact mul_le_mul_of_nonneg_right hlogm (by positivity)
      exact ((Finset.sum_le_sum hm_bd).trans_eq (Finset.mul_sum _ _ _).symm).trans
        ((mul_le_mul_of_nonneg_left hharm_sum (by
          have := Real.log_nonneg (show (1 : ℝ) ≤ N by exact_mod_cast hN1); linarith)).trans_eq
          (sq _).symm)
    have hfar_sum : (∑ n ∈ Finset.Ico 1 N, (n : ℝ) ^ (-(1 : ℝ))) ^ 2 ≤ (1 + Real.log N) ^ 2 :=
      pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ ↦ by positivity) hharm_sum 2
    have hdiag_err : (B - A) * (M - ∑ n ∈ Finset.Ico 1 N, (n : ℝ) ^ (-2 * (1 : ℝ))) ≤
        2 * (Real.log A / Real.log 2) ^ 2 := by
      have hAN : A ≤ (N : ℝ) :=
        ((Real.rpow_one A).symm.trans_le (Real.rpow_le_rpow_of_exponent_le hA1
          (by dsimp only [α]; norm_num))).trans hN_ge
      have hN_inv : (N : ℝ) ^ (-1 : ℝ) ≤ A ^ (-1 : ℝ) :=
        Real.rpow_le_rpow_of_nonpos hA_pos hAN (by norm_num)
      have hA_inv : A * A ^ (-1 : ℝ) = 1 := by
        rw [Real.rpow_neg_one]; exact mul_inv_cancel₀ hA_pos.ne'
      rw [show (1 : ℝ) + 1 / (2 * (1 : ℝ) - 1) = 2 by norm_num,
        show (1 : ℝ) - 2 * (1 : ℝ) = -1 by norm_num] at htail_le
      calc
        (B - A) * (M - ∑ n ∈ Finset.Ico 1 N, (n : ℝ) ^ (-2 * (1 : ℝ)))
            ≤ A * (2 * (N : ℝ) ^ (-1 : ℝ)) :=
              mul_le_mul (by linarith) htail_le (sub_nonneg.mpr hsum_dir_le) hA_pos.le
        _ ≤ 2 * (A * A ^ (-1 : ℝ)) :=
            (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hN_inv zero_le_two)
              hA_pos.le).trans_eq (by ring)
        _ ≤ 2 * (Real.log A / Real.log 2) ^ 2 := by rw [hA_inv, mul_one]; nlinarith
    have hdir_bd : |(∫ t in A..B, ‖dirPoly N 1 t‖ ^ 2) - (B - A) * M| ≤
        C_D * (Real.log A / Real.log 2) ^ 2 := by
      refine (dirPoly_block_error_le one_pos hAB hsum_dir_le hdiag_err hnear_sum hfar_sum).trans ?_
      have hcoef : 0 ≤ 4 * (2 + (Real.log 2)⁻¹) := by positivity
      have h1 : 4 * (2 * (1 + Real.log N) ^ 2 + (Real.log 2)⁻¹ * (1 + Real.log N) ^ 2) ≤
          C_off * (Real.log A / Real.log 2) ^ 2 := by
        calc
          4 * (2 * (1 + Real.log N) ^ 2 + (Real.log 2)⁻¹ * (1 + Real.log N) ^ 2)
              = 4 * (2 + (Real.log 2)⁻¹) * (1 + Real.log N) ^ 2 := by ring
          _ ≤ 4 * (2 + (Real.log 2)⁻¹) *
                ((1 + Real.log 2 + 5 / 4) ^ 2 * (Real.log A / Real.log 2) ^ 2) :=
              mul_le_mul_of_nonneg_left hlogN_sq hcoef
          _ = C_off * (Real.log A / Real.log 2) ^ 2 := by dsimp only [C_off]; ring
      linarith [show C_D = 2 + C_off from rfl]
    have hlog_sq_le : (Real.log A) ^ 2 ≤ 4 * A := by
      have h1 : Real.log A ≤ 2 * Real.sqrt A := by
        have hsqrt := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hA_pos)
        rw [Real.sqrt_eq_rpow, Real.log_rpow hA_pos] at hsqrt; linarith [Real.sqrt_eq_rpow A]
      have h2 := pow_le_pow_left₀ hlogA_pos.le h1 2
      rw [mul_pow, Real.sq_sqrt hA_pos.le] at h2; linarith
    have hD_lin : C_D * (Real.log A / Real.log 2) ^ 2 ≤ D_lin * A := by
      rw [show C_D * (Real.log A / Real.log 2) ^ 2 = (C_D / (Real.log 2) ^ 2) * (Real.log A) ^ 2
        by ring]
      exact (mul_le_mul_of_nonneg_left hlog_sq_le (by positivity)).trans_eq
        (by dsimp only [D_lin]; ring)
    have hzeta := abs_integral_zeta_block_le hA hAB hB zero_le_one hM_pos.le
      (intervalIntegrable_norm_riemannZeta_vertical_sq (by linarith) (by linarith)) hdir_bd hD_lin
      (hCE A hA)
    rw [sub_self, Real.rpow_zero, mul_one] at hzeta
    have hrem_sq : M + D_lin + 2 * C_E ^ 2 ≤
        ((M + D_lin + 2 * C_E ^ 2) / (Real.log 2) ^ 2) * (Real.log A) ^ 2 :=
      (le_mul_of_one_le_right (by positivity) h1_logA).trans_eq (by ring)
    exact hzeta.trans ((add_le_add hrem_sq (le_of_eq (by ring :
      C_D * (Real.log A / Real.log 2) ^ 2 = (C_D / (Real.log 2) ^ 2) * (Real.log A) ^ 2))).trans_eq
      (by dsimp only [C_B]; ring))
  let C₀ : ℝ := |(∫ t in (1 : ℝ)..2, ‖riemannZeta ((1 : ℂ) + (t : ℂ) * I)‖ ^ 2) - 2 * M|
  refine IsBigO.of_bound (C₀ + C_B / Real.log 2) ?_
  filter_upwards [eventually_ge_atTop (Real.exp 1)] with T hT
  have hT2 : 2 ≤ T :=
    (by linarith [Real.add_one_lt_exp one_ne_zero] : (2 : ℝ) ≤ Real.exp 1).trans hT
  have hT_pos : 0 < T := by linarith
  have hlogT_ge1 : 1 ≤ Real.log T := by
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) hT
  have hdy := dyadic_decomposition_bound (continuousOn_norm_riemannZeta_vertical_sq 1) M hblock hT2
  let K : ℕ := Nat.log 2 ⌊T⌋₊
  have h2K_le : (2 : ℝ) ^ K ≤ T := by
    have hn2 : 2 ≤ ⌊T⌋₊ := Nat.le_floor (by exact_mod_cast hT2)
    have h1 : ((2 ^ K : ℕ) : ℝ) ≤ (⌊T⌋₊ : ℝ) := by exact_mod_cast Nat.pow_log_le_self 2 (by omega)
    push_cast at h1; exact h1.trans (Nat.floor_le hT_pos.le)
  have hK_le : (K : ℝ) ≤ Real.log T / Real.log 2 := by
    have h1 := Real.log_le_log (by positivity) h2K_le
    rw [Real.log_pow] at h1; exact (le_div_iff₀ hlog2_pos).mpr h1
  have hsum_dy : ∑ k ∈ Finset.Ico 1 (K + 1), C_B * (Real.log ((2 : ℝ) ^ k)) ^ 2 ≤
      (C_B / Real.log 2) * (Real.log T) ^ 3 := by
    have hterm : ∀ k ∈ Finset.Ico 1 (K + 1),
        C_B * (Real.log ((2 : ℝ) ^ k)) ^ 2 ≤ C_B * (Real.log T) ^ 2 := fun k hk ↦ by
      have h2k_le : (2 : ℝ) ^ k ≤ T :=
        (pow_le_pow_right₀ (by norm_num) (show k ≤ K by
          have := (Finset.mem_Ico.mp hk).2; omega)).trans h2K_le
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀
        (Real.log_nonneg (one_le_pow₀ (by norm_num))) (Real.log_le_log (by positivity) h2k_le) 2)
        hCB_pos.le
    calc
      ∑ k ∈ Finset.Ico 1 (K + 1), C_B * (Real.log ((2 : ℝ) ^ k)) ^ 2
          ≤ (K : ℝ) * (C_B * (Real.log T) ^ 2) := (Finset.sum_le_sum hterm).trans_eq (by
            simp only [Finset.sum_const, Nat.card_Ico, Nat.add_sub_cancel, nsmul_eq_mul])
      _ ≤ (Real.log T / Real.log 2) * (C_B * (Real.log T) ^ 2) := by gcongr
      _ = (C_B / Real.log 2) * (Real.log T) ^ 3 := by ring
  have hC0 : C₀ ≤ C₀ * (Real.log T) ^ 3 :=
    le_mul_of_one_le_right (abs_nonneg _) (one_le_pow₀ hlogT_ge1)
  rw [Real.norm_eq_abs, Real.norm_of_nonneg (pow_nonneg (by linarith) 3),
    zetaVerticalMeanSquare_def]
  exact hdy.trans ((add_le_add hC0 hsum_dy).trans_eq (by ring))

private lemma abs_zetaVerticalMeanSquare_sub_mul_le_of_one_lt {σ : ℝ} (hσ : 1 < σ) (C_off : ℝ)
    (hC : ∀ N : ℕ, 1 ≤ N →
      4 * ∑ m ∈ Finset.Ico 1 N, ∑ n ∈ Finset.Ico (m + 1) N,
        ((m : ℝ) ^ (-σ) * (n : ℝ) ^ (-σ)) / (Real.log n - Real.log m) ≤ C_off) :
    ∀ T : ℝ, 1 ≤ T →
      |zetaVerticalMeanSquare σ T - (T - 1) * (riemannZeta ((2 * σ : ℝ) : ℂ)).re| ≤ C_off := by
  intro T hT
  let M : ℝ := (riemannZeta ((2 * σ : ℝ) : ℂ)).re
  have hint_lim := tendsto_integral_dirPoly_sq hσ hT
    (intervalIntegrable_norm_riemannZeta_vertical_sq le_rfl hT)
  have hdiag_lim : Tendsto (fun N : ℕ ↦ ∑ n ∈ Finset.Ico 1 N, (n : ℝ) ^ (-2 * σ)) atTop (𝓝 M) := by
    refine (TauCeti.hasSum_nat_rpow_neg_riemannZeta_re (s := 2 * σ)
      (by linarith)).tendsto_sum_nat.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with N hN
    rw [show -2 * σ = -(2 * σ) by ring]
    exact (sum_Ico_rpow_eq_range (-(2 * σ)) (by linarith) hN).symm
  have hdiff_lim :
      Tendsto (fun N : ℕ ↦ |(∫ t in (1 : ℝ)..T, ‖dirPoly N σ t‖ ^ 2) -
          (T - 1) * ∑ n ∈ Finset.Ico 1 N, (n : ℝ) ^ (-2 * σ)|)
        atTop (𝓝 |zetaVerticalMeanSquare σ T - (T - 1) * M|) := by
    rw [zetaVerticalMeanSquare_def]
    exact (hint_lim.sub (tendsto_const_nhds.mul hdiag_lim)).abs
  refine le_of_tendsto hdiff_lim ?_
  filter_upwards [eventually_ge_atTop 1] with N hN
  exact (integral_dirPoly_sq_sub_diag_le N σ 1 T).trans (hC N hN)

/-- Hardy–Littlewood (1922) mean-square error bound in the half-plane of absolute convergence
$\sigma > 1$: $I(\sigma, T) - \mathrm{Re}(\zeta(2\sigma)) T = O(1)$ as $T \to +\infty$. -/
theorem isBigO_zetaVerticalMeanSquare_sub_of_one_lt {σ : ℝ} (hσ : 1 < σ) :
    (fun T : ℝ ↦ zetaVerticalMeanSquare σ T - (riemannZeta ((2 * σ : ℝ) : ℂ)).re * T)
      =O[Filter.atTop] fun _ : ℝ ↦ (1 : ℝ) := by
  let η : ℝ := σ - 1
  have hη_pos : 0 < η := sub_pos.mpr hσ
  have hsumm1 : Summable fun m : ℕ ↦ (m : ℝ) ^ (1 - 2 * σ) :=
    Real.summable_nat_rpow.mpr (by linarith)
  have hsumm2 : Summable fun m : ℕ ↦ (m : ℝ) ^ (-σ) := Real.summable_nat_rpow.mpr (by linarith)
  let B1 : ℝ := ∑' m : ℕ, ((m : ℝ) ^ (1 - 2 * σ) + η⁻¹ * (m : ℝ) ^ (-σ))
  let B2 : ℝ := ∑' n : ℕ, (n : ℝ) ^ (-σ)
  let C_off : ℝ := 4 * (2 * B1 + (Real.log 2)⁻¹ * B2 ^ 2)
  have hC_off : ∀ N : ℕ, 1 ≤ N →
      4 * ∑ m ∈ Finset.Ico 1 N, ∑ n ∈ Finset.Ico (m + 1) N,
        ((m : ℝ) ^ (-σ) * (n : ℝ) ^ (-σ)) / (Real.log n - Real.log m) ≤ C_off := by
    intro N _
    have hnear : (∑ m ∈ Finset.Ico 1 N, (m : ℝ) ^ (1 - 2 * σ) * (1 + Real.log m)) ≤ B1 := by
      have hm_le : ∀ m ∈ Finset.Ico 1 N, (m : ℝ) ^ (1 - 2 * σ) * (1 + Real.log m) ≤
          (m : ℝ) ^ (1 - 2 * σ) + η⁻¹ * (m : ℝ) ^ (-σ) := fun m hm ↦ by
        have hm1 : 1 ≤ m := (Finset.mem_Ico.mp hm).1
        have hm1_r : (1 : ℝ) ≤ m := by exact_mod_cast hm1
        have hmul_pow : (m : ℝ) ^ (1 - 2 * σ) * (m : ℝ) ^ η = (m : ℝ) ^ (-σ) := by
          rw [← Real.rpow_add (Nat.cast_pos.mpr hm1)]; congr 1; dsimp only [η]; ring
        calc
          (m : ℝ) ^ (1 - 2 * σ) * (1 + Real.log m)
              ≤ (m : ℝ) ^ (1 - 2 * σ) * (1 + (m : ℝ) ^ η / η) :=
                mul_le_mul_of_nonneg_left (add_le_add le_rfl (log_le_rpow_div hη_pos hm1_r))
                  (by positivity)
          _ = (m : ℝ) ^ (1 - 2 * σ) + η⁻¹ * ((m : ℝ) ^ (1 - 2 * σ) * (m : ℝ) ^ η) := by ring
          _ = (m : ℝ) ^ (1 - 2 * σ) + η⁻¹ * (m : ℝ) ^ (-σ) := by rw [hmul_pow]
      exact (Finset.sum_le_sum hm_le).trans
        ((hsumm1.add (hsumm2.mul_left η⁻¹)).sum_le_tsum _ fun _ _ ↦ by positivity)
    have hfar : (∑ n ∈ Finset.Ico 1 N, (n : ℝ) ^ (-σ)) ^ 2 ≤ B2 ^ 2 :=
      pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ ↦ by positivity)
        (hsumm2.sum_le_tsum _ fun _ _ ↦ by positivity) 2
    have hlog2 : 0 ≤ (Real.log 2)⁻¹ := inv_nonneg.mpr (Real.log_pos one_lt_two).le
    exact (mul_le_mul_of_nonneg_left ((sum_offDiag_le (by linarith : 0 < σ) N).trans
      (add_le_add (mul_le_mul_of_nonneg_left hnear zero_le_two)
        (mul_le_mul_of_nonneg_left hfar hlog2))) (by norm_num)).trans_eq rfl
  have hbd := abs_zetaVerticalMeanSquare_sub_mul_le_of_one_lt hσ C_off hC_off
  let M : ℝ := (riemannZeta ((2 * σ : ℝ) : ℂ)).re
  refine IsBigO.of_bound (C_off + M) ?_
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with T hT
  have hM_nn : 0 ≤ M := (re_riemannZeta_two_mul_pos (by linarith)).le
  rw [Real.norm_eq_abs, norm_one, mul_one,
    show zetaVerticalMeanSquare σ T - M * T =
      (zetaVerticalMeanSquare σ T - (T - 1) * M) - M by ring]
  exact (abs_sub _ _).trans (by rw [abs_of_nonneg hM_nn]; linarith [hbd T hT])

/-! ### 3. Unified Exports & Sharpness Counterexample -/

/-- **Hardy–Littlewood (1922) vertical mean-square asymptotic** in unified form: for all
`0 < ε ≤ 1` and `1 / 2 + ε ≤ σ`,
$I(\sigma, T) - \mathrm{Re}(\zeta(2\sigma)) T = O(T^{1 - \varepsilon} \log T)$ as
$T \to +\infty$. -/
theorem isBigO_zetaVerticalMeanSquare_sub {ε σ : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hσ : 1 / 2 + ε ≤ σ) :
    (fun T : ℝ ↦ zetaVerticalMeanSquare σ T - (riemannZeta ((2 * σ : ℝ) : ℂ)).re * T)
      =O[Filter.atTop] fun T : ℝ ↦ T ^ (1 - ε) * Real.log T := by
  rcases lt_trichotomy σ 1 with hσ_lt | rfl | hσ_gt
  · refine (isBigO_zetaVerticalMeanSquare_sub_of_lt_one (by linarith) hσ_lt).trans
      (IsBigO.of_bound 1 ?_)
    filter_upwards [eventually_ge_atTop (Real.exp 1)] with T hT
    have hT1 : 1 ≤ T := (Real.one_le_exp zero_le_one).trans hT
    have hT_pos : 0 < T := zero_lt_one.trans_le hT1
    have hlog_ge : 1 ≤ Real.log T := by
      simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) hT
    rw [one_mul, Real.norm_of_nonneg (Real.rpow_nonneg hT_pos.le _),
      Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg hT_pos.le _) (zero_le_one.trans hlog_ge))]
    exact (Real.rpow_le_rpow_of_exponent_le hT1 (by linarith)).trans
      (le_mul_of_one_le_right (Real.rpow_nonneg hT_pos.le _) hlog_ge)
  · have hmain : (fun T : ℝ ↦ zetaVerticalMeanSquare 1 T -
        (riemannZeta ((2 * (1 : ℝ) : ℝ) : ℂ)).re * T) =O[Filter.atTop]
          fun T : ℝ ↦ (Real.log T) ^ 3 := by
      simpa only [show ((2 * (1 : ℝ) : ℝ) : ℂ) = (2 : ℂ) by norm_num] using
        isBigO_zetaVerticalMeanSquare_one_sub
    have hlog2 : (fun T : ℝ ↦ (Real.log T) ^ 2) =o[Filter.atTop] fun T : ℝ ↦ T ^ (1 - ε) := by
      refine (isLittleO_log_rpow_rpow_atTop (2 : ℝ) (show 0 < 1 - ε by linarith)).congr' ?_
        EventuallyEq.rfl
      filter_upwards [eventually_ge_atTop (1 : ℝ)] with T _
      rw [← Real.rpow_natCast (Real.log T) 2]; norm_cast
    exact hmain.trans ((hlog2.mul_isBigO (isBigO_refl Real.log Filter.atTop)).congr'
      (Eventually.of_forall fun T ↦ by ring) EventuallyEq.rfl).isBigO
  · refine (isBigO_zetaVerticalMeanSquare_sub_of_one_lt hσ_gt).trans (IsBigO.of_bound 1 ?_)
    filter_upwards [eventually_ge_atTop (Real.exp 1)] with T hT
    have hT1 : 1 ≤ T := (Real.one_le_exp zero_le_one).trans hT
    have hlog_ge : 1 ≤ Real.log T := by
      simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) hT
    have hpow_ge : 1 ≤ T ^ (1 - ε) := Real.one_le_rpow hT1 (sub_nonneg.mpr hε1)
    rw [one_mul, norm_one, Real.norm_of_nonneg (mul_nonneg (zero_le_one.trans hpow_ge)
      (zero_le_one.trans hlog_ge))]
    exact one_le_mul_of_one_le_of_one_le hpow_ge hlog_ge

/-- Sublinear error bound: for every $\sigma > 1/2$,
$I(\sigma, T) - \mathrm{Re}(\zeta(2\sigma)) T = o(T)$ as $T \to +\infty$. -/
theorem isLittleO_zetaVerticalMeanSquare_sub {σ : ℝ} (hσ : 1 / 2 < σ) :
    (fun T : ℝ ↦ zetaVerticalMeanSquare σ T - (riemannZeta ((2 * σ : ℝ) : ℂ)).re * T)
      =o[Filter.atTop] id := by
  let ε : ℝ := min (σ - 1 / 2) 1
  have hε : 0 < ε := lt_min (by linarith) one_pos
  have hε_le : ε ≤ σ - 1 / 2 := min_le_left _ _
  have hbig := isBigO_zetaVerticalMeanSquare_sub (σ := σ) hε (min_le_right _ _)
    (by linarith [hε_le])
  have hpow : (fun T : ℝ ↦ T ^ (1 - ε) * Real.log T) =o[Filter.atTop] (id : ℝ → ℝ) := by
    refine ((isBigO_refl (fun T : ℝ ↦ T ^ (1 - ε)) Filter.atTop).mul_isLittleO
      (isLittleO_log_rpow_atTop hε)).congr' EventuallyEq.rfl ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
    dsimp only [id_eq]; rw [← Real.rpow_add hT, sub_add_cancel, Real.rpow_one]
  exact hbig.trans_isLittleO hpow

/-- Leading-order asymptotic equivalence: for every $\sigma > 1/2$,
$I(\sigma, T) \sim \mathrm{Re}(\zeta(2\sigma)) T$ as $T \to +\infty$. -/
theorem isEquivalent_zetaVerticalMeanSquare {σ : ℝ} (hσ : 1 / 2 < σ) :
    zetaVerticalMeanSquare σ ~[Filter.atTop]
      fun T : ℝ ↦ (riemannZeta ((2 * σ : ℝ) : ℂ)).re * T := by
  let c : ℝ := (riemannZeta ((2 * σ : ℝ) : ℂ)).re
  have hc_pos : 0 < c := re_riemannZeta_two_mul_pos hσ
  have hid : (id : ℝ → ℝ) =O[Filter.atTop] fun T : ℝ ↦ c * T := by
    refine IsBigO.of_bound c⁻¹ ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with T hT
    rw [id_eq, Real.norm_of_nonneg hT, Real.norm_of_nonneg (mul_nonneg hc_pos.le hT),
      ← mul_assoc, inv_mul_cancel₀ hc_pos.ne', one_mul]
  exact IsLittleO.isEquivalent ((isLittleO_zetaVerticalMeanSquare_sub hσ).trans_isBigO hid)

/-- Vertical mean-square convergence for $\sigma > 1/2$:
$\frac{1}{T} \int_1^T \|\zeta(\sigma + i t)\|^2\,dt \longrightarrow \mathrm{Re}(\zeta(2\sigma))$
as $T \to +\infty$. -/
theorem tendsto_avg_integral_norm_riemannZeta_vertical_sq {σ : ℝ} (hσ : 1 / 2 < σ) :
    Filter.Tendsto
      (fun T : ℝ ↦ (∫ t in (1 : ℝ)..T, ‖riemannZeta ((σ : ℂ) + (t : ℂ) * I)‖ ^ 2) / T)
      Filter.atTop (𝓝 (riemannZeta ((2 * σ : ℝ) : ℂ)).re) := by
  let c : ℝ := (riemannZeta ((2 * σ : ℝ) : ℂ)).re
  have hadd := (isLittleO_zetaVerticalMeanSquare_sub hσ).tendsto_div_nhds_zero.add
    (tendsto_const_nhds (x := c))
  rw [zero_add] at hadd
  refine hadd.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
  dsimp only [id_eq, c]; rw [← zetaVerticalMeanSquare_def]; field_simp [hT.ne']; ring

/-- Scaled vertical mean-square asymptotic for $\sigma > 1/2$ and $x > 0$:
$\frac{1}{\tau} \int_1^{(x / \mathrm{Re}(\zeta(2\sigma))) \tau} \|\zeta(\sigma + i t)\|^2\,dt
\longrightarrow x$ as $\tau \to +\infty$. -/
theorem tendsto_avg_integral_norm_riemannZeta_vertical_sq_scaled {σ x : ℝ}
    (hσ : 1 / 2 < σ) (hx : 0 < x) :
    Filter.Tendsto
      (fun τ : ℝ ↦
        (1 / τ) *
          ∫ t in (1 : ℝ)..((x / (riemannZeta ((2 * σ : ℝ) : ℂ)).re) * τ),
            ‖riemannZeta ((σ : ℂ) + (t : ℂ) * I)‖ ^ 2)
      Filter.atTop (𝓝 x) := by
  let M : ℝ := (riemannZeta ((2 * σ : ℝ) : ℂ)).re
  have hM_pos : 0 < M := re_riemannZeta_two_mul_pos hσ
  let c : ℝ := x / M
  have hc_pos : 0 < c := div_pos hx hM_pos
  have hbase : Filter.Tendsto (fun τ : ℝ ↦
      c * ((∫ t in (1 : ℝ)..(c * τ), ‖riemannZeta ((σ : ℂ) + (t : ℂ) * I)‖ ^ 2) / (c * τ)))
      Filter.atTop (𝓝 (c * M)) :=
    tendsto_const_nhds.mul ((tendsto_avg_integral_norm_riemannZeta_vertical_sq hσ).comp
      (Tendsto.const_mul_atTop hc_pos tendsto_id))
  rw [div_mul_cancel₀ x hM_pos.ne'] at hbase
  refine hbase.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with τ _hτ
  rw [← mul_div_assoc, mul_div_mul_left _ _ hc_pos.ne', div_eq_mul_inv, one_div, mul_comm]

/-- Uniform lower bound at $\sigma = 10$ showing the $O(T^{1 - \varepsilon} \log T)$ error term
cannot hold for $\varepsilon > 1$: for every $T \ge 1$,
$|I(10, T) - \mathrm{Re}(\zeta(20)) T| \ge 1/2$. -/
theorem abs_zetaVerticalMeanSquare_ten_sub_ge (T : ℝ) (hT : 1 ≤ T) :
    (1 / 2 : ℝ) ≤ |zetaVerticalMeanSquare 10 T - (riemannZeta (20 : ℂ)).re * T| := by
  have hsumm10 : Summable fun m : ℕ ↦ (m : ℝ) ^ (-10 : ℝ) :=
    Real.summable_nat_rpow.mpr (by norm_num)
  have hsumm9 : Summable fun n : ℕ ↦ ((2 + n : ℕ) : ℝ) ^ (-9 : ℝ) :=
    (Real.summable_nat_rpow.mpr (by norm_num)).comp_injective (fun a b h ↦ by omega)
  have hsum10_le : (∑' m : ℕ, (m : ℝ) ^ (-10 : ℝ)) ≤ 2 := by
    have hpart := hsumm10.sum_add_tsum_nat_add 2
    have hhead : ∑ m ∈ Finset.range 2, (m : ℝ) ^ (-10 : ℝ) = 1 := by simp [Finset.sum_range_succ]
    have htail := tsum_tail_rpow_neg_le (p := 10) (by norm_num) (N := 2) (by norm_num)
    have htail_le : (1 + 1 / ((10 : ℝ) - 1)) * (2 : ℝ) ^ (1 - (10 : ℝ)) ≤ 1 := by norm_num
    have hts : (∑' i : ℕ, ((i + 2 : ℕ) : ℝ) ^ (-10 : ℝ)) ≤ 1 := by
      simpa only [Nat.add_comm 2] using htail.trans htail_le
    rw [← hpart, hhead]; linarith
  have hsum9_le : (∑' n : ℕ, ((2 + n : ℕ) : ℝ) ^ (-9 : ℝ)) ≤ 9 / 2048 :=
    (tsum_tail_rpow_neg_le (p := 9) (by norm_num) (N := 2) (by norm_num)).trans_eq (by norm_num)
  have hC_off : ∀ N : ℕ, 1 ≤ N →
      4 * ∑ m ∈ Finset.Ico 1 N, ∑ n ∈ Finset.Ico (m + 1) N,
        ((m : ℝ) ^ (-10 : ℝ) * (n : ℝ) ^ (-10 : ℝ)) / (Real.log n - Real.log m) ≤ 1 / 16 := by
    intro N _
    have hpt : ∀ m ∈ Finset.Ico 1 N, ∀ n ∈ Finset.Ico (m + 1) N,
        ((m : ℝ) ^ (-10 : ℝ) * (n : ℝ) ^ (-10 : ℝ)) / (Real.log n - Real.log m) ≤
          (m : ℝ) ^ (-10 : ℝ) * (n : ℝ) ^ (-9 : ℝ) := fun m hm n hn ↦ by
      have hm1 : 1 ≤ m := (Finset.mem_Ico.mp hm).1
      have hmn : m + 1 ≤ n := (Finset.mem_Ico.mp hn).1
      have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm1
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
      have hlog_ge : (n : ℝ)⁻¹ ≤ Real.log n - Real.log m := by
        have h1 := Real.one_sub_inv_le_log_of_pos (div_pos hn_pos hm_pos)
        rw [inv_div, Real.log_div hn_pos.ne' hm_pos.ne'] at h1
        have hsub : (n : ℝ)⁻¹ ≤ 1 - (m : ℝ) / n := by
          have : (m : ℝ) + 1 ≤ n := by exact_mod_cast hmn
          rw [le_sub_iff_add_le]
          calc
            (n : ℝ)⁻¹ + (m : ℝ) / n = (1 + m) / n := by ring
            _ ≤ n / n := div_le_div_of_nonneg_right (by linarith) hn_pos.le
            _ = 1 := div_self hn_pos.ne'
        linarith
      have hinv_le : (Real.log n - Real.log m)⁻¹ ≤ (n : ℝ) :=
        (inv_anti₀ (inv_pos.mpr hn_pos) hlog_ge).trans_eq (inv_inv _)
      have hn_pow : (n : ℝ) ^ (-10 : ℝ) * (n : ℝ) = (n : ℝ) ^ (-9 : ℝ) := by
        nth_rw 2 [← Real.rpow_one (n : ℝ)]; rw [← Real.rpow_add hn_pos]; norm_num
      rw [div_eq_mul_inv]
      exact (mul_le_mul_of_nonneg_left hinv_le (by positivity)).trans_eq (by rw [mul_assoc, hn_pow])
    have hinner : ∀ m ∈ Finset.Ico 1 N,
        ∑ n ∈ Finset.Ico (m + 1) N, (n : ℝ) ^ (-9 : ℝ) ≤ 9 / 2048 := fun m hm ↦ by
      have hm1 : 1 ≤ m := (Finset.mem_Ico.mp hm).1
      have hsub_ico : ∑ n ∈ Finset.Ico (m + 1) N, (n : ℝ) ^ (-9 : ℝ) ≤
          ∑ n ∈ Finset.Ico 2 (N + 2), (n : ℝ) ^ (-9 : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg (fun n hn ↦ by
          rw [Finset.mem_Ico] at hn ⊢; omega) (fun _ _ _ ↦ by positivity)
      have hrange_eq : ∑ n ∈ Finset.Ico 2 (N + 2), (n : ℝ) ^ (-9 : ℝ) =
          ∑ k ∈ Finset.range N, ((2 + k : ℕ) : ℝ) ^ (-9 : ℝ) := by
        rw [Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel]
      exact (hsub_ico.trans_eq hrange_eq).trans
        ((hsumm9.sum_le_tsum _ fun _ _ ↦ by positivity).trans hsum9_le)
    have houter : ∑ m ∈ Finset.Ico 1 N, (m : ℝ) ^ (-10 : ℝ) ≤ 2 :=
      (hsumm10.sum_le_tsum _ fun _ _ ↦ by positivity).trans hsum10_le
    have hsum_in : ∑ m ∈ Finset.Ico 1 N, (m : ℝ) ^ (-10 : ℝ) *
        ∑ n ∈ Finset.Ico (m + 1) N, (n : ℝ) ^ (-9 : ℝ) ≤
        (9 / 2048 : ℝ) * ∑ m ∈ Finset.Ico 1 N, (m : ℝ) ^ (-10 : ℝ) :=
      (Finset.sum_le_sum fun m hm ↦ (mul_le_mul_of_nonneg_left (hinner m hm)
        (by positivity)).trans_eq (mul_comm _ _)).trans_eq (Finset.mul_sum _ _ _).symm
    calc
      4 * ∑ m ∈ Finset.Ico 1 N, ∑ n ∈ Finset.Ico (m + 1) N,
            ((m : ℝ) ^ (-10 : ℝ) * (n : ℝ) ^ (-10 : ℝ)) / (Real.log n - Real.log m)
          ≤ 4 * ∑ m ∈ Finset.Ico 1 N,
              (m : ℝ) ^ (-10 : ℝ) * ∑ n ∈ Finset.Ico (m + 1) N, (n : ℝ) ^ (-9 : ℝ) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun m hm ↦
              (Finset.sum_le_sum fun n hn ↦ hpt m hm n hn).trans_eq
                (Finset.mul_sum _ _ _).symm) (by norm_num)
      _ ≤ 4 * ((9 / 2048 : ℝ) * ∑ m ∈ Finset.Ico 1 N, (m : ℝ) ^ (-10 : ℝ)) :=
          mul_le_mul_of_nonneg_left hsum_in (by norm_num)
      _ ≤ 4 * ((9 / 2048 : ℝ) * 2) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left houter (by positivity)) (by norm_num)
      _ ≤ 1 / 16 := by norm_num
  have hbd := abs_zetaVerticalMeanSquare_sub_mul_le_of_one_lt (σ := 10) (by norm_num) (1 / 16)
    hC_off T hT
  have h20 : ((2 * (10 : ℝ) : ℝ) : ℂ) = (20 : ℂ) := by norm_num
  rw [h20] at hbd
  have hre_gt : 1 < (riemannZeta (20 : ℂ)).re := by
    simpa only [h20] using one_lt_re_riemannZeta_two_mul (σ := 10) (by norm_num)
  have hsub : zetaVerticalMeanSquare 10 T - (riemannZeta (20 : ℂ)).re * T ≤ -(1 / 2 : ℝ) := by
    linarith [(abs_le.mp hbd).2]
  exact (le_neg.mpr hsub).trans (neg_le_abs _)

/-- Sharpness counterexample for $\varepsilon > 1$: at $\sigma = 10$ (so $1/2 + 2 \le 10$),
$I(10, T) - \mathrm{Re}(\zeta(20)) T$ is *not* $O(T^{1 - 2} \log T)$. -/
theorem not_isBigO_zetaVerticalMeanSquare_ten_errata :
    ¬ (fun T : ℝ ↦
        zetaVerticalMeanSquare 10 T - (riemannZeta ((2 * (10 : ℝ) : ℝ) : ℂ)).re * T)
      =O[Filter.atTop] fun T : ℝ ↦ T ^ ((1 : ℝ) - 2) * Real.log T := by
  intro hbig
  obtain ⟨C, hC_pos, hC⟩ := hbig.exists_pos
  have hlim : Filter.Tendsto (fun T : ℝ ↦ C * (T ^ ((1 : ℝ) - 2) * Real.log T))
      Filter.atTop (𝓝 0) := by
    have h0 := (isLittleO_log_rpow_atTop zero_lt_one).tendsto_div_nhds_zero.const_mul C
    rw [mul_zero] at h0
    refine h0.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with T _
    rw [Real.rpow_one, show (1 : ℝ) - 2 = -1 by norm_num, Real.rpow_neg_one]; ring
  obtain ⟨T, hT1, hT_bd, hT_lt⟩ := ((eventually_ge_atTop (1 : ℝ)).and
    (hC.bound.and (hlim.eventually (eventually_lt_nhds (by norm_num : (0 : ℝ) < 1 / 2))))).exists
  have hT_pos : 0 < T := zero_lt_one.trans_le hT1
  have h20 : ((2 * (10 : ℝ) : ℝ) : ℂ) = (20 : ℂ) := by norm_num
  rw [h20, Real.norm_eq_abs, Real.norm_of_nonneg
    (mul_nonneg (Real.rpow_nonneg hT_pos.le _) (Real.log_nonneg hT1))] at hT_bd
  have hlo := abs_zetaVerticalMeanSquare_ten_sub_ge T hT1
  exact (lt_irrefl (1 / 2 : ℝ)) ((hlo.trans hT_bd).trans_lt hT_lt)

end RiemannZeta
