/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.FirstOrder.AnisotropicProximal.PowerNorm

import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Uniform Convexity and Strong Monotonicity of Anisotropic Power Kernels

This module proves sharp $2^{1-p}$-uniform convexity and strong/strict monotonicity of the
anisotropic power kernels `PaperLib.Optimization.powerKernel` and
`PaperLib.Optimization.powerKernelGrad` on `EuclideanSpace ℝ (Fin m)` for `1 ≤ p` in both
`.euclidean` ($\ell^2$) and `.lp` ($\ell^{p+1}$) geometries, together with epi-scaled uniform
convexity and a `EuclideanSpace ℝ (Fin 2)` sharpness refutation at `p = 2`.

## Main results

- `PaperLib.Optimization.inner_powerKernelGrad_sub_ge`,
  `PaperLib.Optimization.inner_powerKernelGrad_sub_ge_powerKernel`,
  `PaperLib.Optimization.strictMono_powerKernelGrad`,
  `PaperLib.Optimization.powerKernel_uniform_convexity`,
  `PaperLib.Optimization.epiScale_powerKernel_uniform_convexity`.
- `PaperLib.Optimization.not_powerKernel_uniform_convexity_const_one`.

## References

- R. T. Rockafellar and R. J.-B. Wets, *Variational Analysis*, Springer, 1998,
  doi:10.1007/978-3-642-02431-3.
- H. H. Bauschke and P. L. Combettes, *Convex Analysis and Monotone Operator Theory in Hilbert
  Spaces*, Springer, 2017, doi:10.1007/978-3-319-48311-5.
- Yu. E. Nesterov, *Lectures on Convex Optimization*, Springer, 2018,
  doi:10.1007/978-3-319-91578-4.
- H. H. Bauschke, J. Bolte, and M. Teboulle, *A Descent Lemma Beyond Lipschitz Gradient
  Continuity: First-Order Methods Revisited and Applications*, Math. Oper. Res. (2017),
  doi:10.1287/moor.2016.0817.
- C. Zălinescu, *On uniformly convex functions*, J. Math. Anal. Appl. 95 (1983), 344–374,
  doi:10.1016/0022-247x(83)90112-9.
-/

public section

open Filter MeasureTheory Set Topology
open scoped InnerProductSpace

namespace PaperLib.Optimization

/-! ### Uniform convexity and strong monotonicity of power kernels -/

section UniformConvexity

private lemma rpow_sub_one_mul_self {a p : ℝ} (ha : 0 ≤ a) (hp : 1 ≤ p) :
    a ^ (p - 1) * a = a ^ p := by
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · rw [mul_zero, Real.zero_rpow (zero_lt_one.trans_le hp).ne']
  · rw [← Real.rpow_add_one ha_pos.ne', sub_add_cancel]

private lemma add_rpow_ge_rpow_add {u v p : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (hp : 1 ≤ p) :
    u ^ p + v ^ p ≤ (u + v) ^ p := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  rcases eq_or_lt_of_le (add_nonneg hu hv) with huv0 | huv_pos
  · have hu0 : u = 0 := by linarith
    have hv0 : v = 0 := by linarith
    simp [hu0, hv0, Real.zero_rpow hp0.ne']
  · have h1 : (u / (u + v)) ^ p ≤ u / (u + v) := by
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge'
        (div_nonneg hu huv_pos.le) ((div_le_one huv_pos).2 (by linarith)) zero_le_one hp
    have h2 : (v / (u + v)) ^ p ≤ v / (u + v) := by
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge'
        (div_nonneg hv huv_pos.le) ((div_le_one huv_pos).2 (by linarith)) zero_le_one hp
    have hsum : (u ^ p + v ^ p) / (u + v) ^ p ≤ 1 := by
      rw [add_div, ← Real.div_rpow hu huv_pos.le, ← Real.div_rpow hv huv_pos.le]
      calc (u / (u + v)) ^ p + (v / (u + v)) ^ p ≤ u / (u + v) + v / (u + v) := add_le_add h1 h2
        _ = 1 := by rw [← add_div, div_self huv_pos.ne']
    exact (div_le_one (Real.rpow_pos_of_pos huv_pos p)).1 hsum

private lemma two_rpow_one_sub_add_rpow_le {a b p : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hp : 1 ≤ p) :
    (2 : ℝ) ^ (1 - p) * (a + b) ^ p ≤ a ^ p + b ^ p := by
  have hconv := (convexOn_rpow hp).2 (mem_Ici.2 ha) (mem_Ici.2 hb)
    (show (0 : ℝ) ≤ 1 / 2 by norm_num) (show (0 : ℝ) ≤ 1 / 2 by norm_num) (by norm_num)
  simp only [smul_eq_mul] at hconv
  rw [← show (a + b) / 2 = 1 / 2 * a + 1 / 2 * b by ring,
    Real.div_rpow (add_nonneg ha hb) zero_le_two] at hconv
  have h2p : (2 : ℝ) ^ p = 2 * (2 : ℝ) ^ (p - 1) := by
    nth_rw 1 [show p = 1 + (p - 1) by ring]
    rw [Real.rpow_add two_pos, Real.rpow_one]
  have hmul := mul_le_mul_of_nonneg_left hconv zero_le_two
  have hrew : 2 * ((a + b) ^ p / (2 : ℝ) ^ p) = (2 : ℝ) ^ (1 - p) * (a + b) ^ p := by
    rw [h2p, Real.rpow_sub two_pos, Real.rpow_one, Real.rpow_sub two_pos, Real.rpow_one]
    have h2p_ne : (2 : ℝ) ^ p ≠ 0 := (Real.rpow_pos_of_pos two_pos p).ne'
    field_simp [h2p_ne]
  linarith [hmul, hrew]

private lemma endpoint_sub_rpow_ineq {a b p : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hp : 1 ≤ p) :
    (2 : ℝ) ^ (2 - p) * ((a - b) ^ 2) ^ ((p + 1) / 2) ≤
      (a ^ (p - 1) + b ^ (p - 1)) * (a - b) ^ 2 +
        (a ^ (p - 1) - b ^ (p - 1)) * (a ^ 2 - b ^ 2) := by
  have h2_le_1 : (2 : ℝ) ^ (1 - p) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos one_le_two (by linarith)
  have hsym : ∀ u v : ℝ, 0 ≤ u → 0 ≤ v → v ≤ u →
      (2 : ℝ) ^ (2 - p) * ((u - v) ^ 2) ^ ((p + 1) / 2) ≤
        (u ^ (p - 1) + v ^ (p - 1)) * (u - v) ^ 2 +
          (u ^ (p - 1) - v ^ (p - 1)) * (u ^ 2 - v ^ 2) := fun u v hu hv hvu ↦ by
    have huv : 0 ≤ u - v := sub_nonneg.2 hvu
    have hrhs : (u ^ (p - 1) + v ^ (p - 1)) * (u - v) ^ 2 +
        (u ^ (p - 1) - v ^ (p - 1)) * (u ^ 2 - v ^ 2) =
        2 * (u - v) * (u ^ p - v ^ p) := by
      have hfac : (u ^ (p - 1) + v ^ (p - 1)) * (u - v) +
          (u ^ (p - 1) - v ^ (p - 1)) * (u + v) = 2 * (u ^ p - v ^ p) := by
        linear_combination 2 * rpow_sub_one_mul_self hu hp - 2 * rpow_sub_one_mul_self hv hp
      calc (u ^ (p - 1) + v ^ (p - 1)) * (u - v) ^ 2 +
            (u ^ (p - 1) - v ^ (p - 1)) * (u ^ 2 - v ^ 2)
          = (u - v) * ((u ^ (p - 1) + v ^ (p - 1)) * (u - v) +
              (u ^ (p - 1) - v ^ (p - 1)) * (u + v)) := by ring
        _ = 2 * (u - v) * (u ^ p - v ^ p) := by rw [hfac]; ring
    have hlhs : (2 : ℝ) ^ (2 - p) * ((u - v) ^ 2) ^ ((p + 1) / 2) =
        2 * (u - v) * ((2 : ℝ) ^ (1 - p) * (u - v) ^ p) := by
      rw [show (u - v) ^ 2 = (u - v) ^ (2 : ℝ) from (Real.rpow_two (u - v)).symm,
        ← Real.rpow_mul huv, show (2 : ℝ) * ((p + 1) / 2) = 1 + p by ring,
        Real.rpow_add' huv (by linarith), Real.rpow_one,
        show (2 : ℝ) - p = 1 + (1 - p) by ring, Real.rpow_add two_pos, Real.rpow_one]
      ring
    rw [hrhs, hlhs]
    refine mul_le_mul_of_nonneg_left ?_ (by linarith)
    have hsup : (u - v) ^ p ≤ u ^ p - v ^ p := by
      have hs := add_rpow_ge_rpow_add hv huv hp
      rw [add_sub_cancel] at hs
      linarith
    exact (mul_le_of_le_one_left (Real.rpow_nonneg huv p) h2_le_1).trans hsup
  rcases le_total b a with hba | hab
  · exact hsym a b ha hb hba
  · have h := hsym b a hb ha hab
    rw [show (b - a) ^ 2 = (a - b) ^ 2 by ring,
      show (b ^ (p - 1) + a ^ (p - 1)) * (a - b) ^ 2 +
        (b ^ (p - 1) - a ^ (p - 1)) * (b ^ 2 - a ^ 2) =
        (a ^ (p - 1) + b ^ (p - 1)) * (a - b) ^ 2 +
        (a ^ (p - 1) - b ^ (p - 1)) * (a ^ 2 - b ^ 2) by ring] at h
    exact h

private lemma endpoint_add_rpow_ineq {a b p : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hp : 1 ≤ p) :
    (2 : ℝ) ^ (2 - p) * ((a + b) ^ 2) ^ ((p + 1) / 2) ≤
      (a ^ (p - 1) + b ^ (p - 1)) * (a + b) ^ 2 +
        (a ^ (p - 1) - b ^ (p - 1)) * (a ^ 2 - b ^ 2) := by
  have hab : 0 ≤ a + b := add_nonneg ha hb
  have hrhs : (a ^ (p - 1) + b ^ (p - 1)) * (a + b) ^ 2 +
      (a ^ (p - 1) - b ^ (p - 1)) * (a ^ 2 - b ^ 2) = 2 * (a + b) * (a ^ p + b ^ p) := by
    have hfac : (a ^ (p - 1) + b ^ (p - 1)) * (a + b) +
        (a ^ (p - 1) - b ^ (p - 1)) * (a - b) = 2 * (a ^ p + b ^ p) := by
      linear_combination 2 * rpow_sub_one_mul_self ha hp + 2 * rpow_sub_one_mul_self hb hp
    calc (a ^ (p - 1) + b ^ (p - 1)) * (a + b) ^ 2 +
          (a ^ (p - 1) - b ^ (p - 1)) * (a ^ 2 - b ^ 2)
        = (a + b) * ((a ^ (p - 1) + b ^ (p - 1)) * (a + b) +
            (a ^ (p - 1) - b ^ (p - 1)) * (a - b)) := by ring
      _ = 2 * (a + b) * (a ^ p + b ^ p) := by rw [hfac]; ring
  have hlhs : (2 : ℝ) ^ (2 - p) * ((a + b) ^ 2) ^ ((p + 1) / 2) =
      2 * (a + b) * ((2 : ℝ) ^ (1 - p) * (a + b) ^ p) := by
    rw [show (a + b) ^ 2 = (a + b) ^ (2 : ℝ) from (Real.rpow_two (a + b)).symm,
      ← Real.rpow_mul hab, show (2 : ℝ) * ((p + 1) / 2) = 1 + p by ring,
      Real.rpow_add' hab (by linarith), Real.rpow_one,
      show (2 : ℝ) - p = 1 + (1 - p) by ring, Real.rpow_add two_pos, Real.rpow_one]
    ring
  rw [hrhs, hlhs]
  exact mul_le_mul_of_nonneg_left (two_rpow_one_sub_add_rpow_le ha hb hp) (by linarith)

private lemma inner_norm_rpow_sub_ge {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {p : ℝ} (hp : 1 ≤ p) (x y : H) :
    (2 : ℝ) ^ (1 - p) * ‖x - y‖ ^ (p + 1) ≤
      ⟪‖x‖ ^ (p - 1) • x - ‖y‖ ^ (p - 1) • y, x - y⟫_ℝ := by
  set a : ℝ := ‖x‖
  set b : ℝ := ‖y‖
  set s : ℝ := ‖x - y‖ ^ 2
  set s₀ : ℝ := (a - b) ^ 2
  set s₁ : ℝ := (a + b) ^ 2
  have ha : 0 ≤ a := norm_nonneg x
  have hb : 0 ≤ b := norm_nonneg y
  have hs₀ : 0 ≤ s₀ := sq_nonneg _
  have hid : 2 * ⟪‖x‖ ^ (p - 1) • x - ‖y‖ ^ (p - 1) • y, x - y⟫_ℝ =
      (a ^ (p - 1) + b ^ (p - 1)) * s + (a ^ (p - 1) - b ^ (p - 1)) * (a ^ 2 - b ^ 2) := by
    have hns : ‖x - y‖ ^ 2 = ‖x‖ ^ 2 - 2 * ⟪x, y⟫_ℝ + ‖y‖ ^ 2 := norm_sub_sq_real x y
    have hcomm : ⟪y, x⟫_ℝ = ⟪x, y⟫_ℝ := (real_inner_comm y x).symm
    simp only [inner_sub_left, inner_sub_right, real_inner_smul_left,
      real_inner_self_eq_norm_sq]
    rw [hcomm]
    dsimp only [a, b, s]
    rw [hns]
    ring
  have hs_lo : s₀ ≤ s := by
    have h2 : |a - b| ≤ ‖x - y‖ := abs_norm_sub_norm_le x y
    simpa only [s₀, s, ← sq_abs (a - b)] using sq_le_sq' (by linarith [abs_nonneg (a - b)]) h2
  have hs_hi : s ≤ s₁ :=
    sq_le_sq' (by linarith [norm_nonneg (x - y), add_nonneg ha hb]) (norm_sub_le x y)
  have hconv : ConvexOn ℝ (Ici 0) (fun t : ℝ ↦ (2 : ℝ) ^ (2 - p) * t ^ ((p + 1) / 2)) :=
    (convexOn_rpow (by linarith : 1 ≤ (p + 1) / 2)).smul (Real.rpow_nonneg zero_le_two _)
  have hpt0 := endpoint_sub_rpow_ineq ha hb hp
  have hpt1 := endpoint_add_rpow_ineq ha hb hp
  have h2_ineq : (2 : ℝ) ^ (2 - p) * s ^ ((p + 1) / 2) ≤
      (a ^ (p - 1) + b ^ (p - 1)) * s + (a ^ (p - 1) - b ^ (p - 1)) * (a ^ 2 - b ^ 2) := by
    rcases eq_or_lt_of_le (hs_lo.trans hs_hi) with heq | hlt
    · have hs_eq : s = s₀ := le_antisymm (hs_hi.trans_eq heq.symm) hs_lo
      rwa [hs_eq]
    · set α : ℝ := (s - s₀) / (s₁ - s₀)
      have hden : 0 < s₁ - s₀ := sub_pos.2 hlt
      have hα0 : 0 ≤ α := div_nonneg (sub_nonneg.2 hs_lo) hden.le
      have h1α : 0 ≤ 1 - α := sub_nonneg.2 ((div_le_one hden).2 (sub_le_sub_right hs_hi s₀))
      have hcomb : (1 - α) * s₀ + α * s₁ = s := by
        simp only [α]; field_simp [hden.ne']; ring
      have hs₁ : 0 ≤ s₁ := sq_nonneg (a + b)
      have hc := hconv.2 (mem_Ici.2 hs₀) (mem_Ici.2 hs₁) h1α hα0 (sub_add_cancel 1 α)
      simp only [smul_eq_mul, hcomb] at hc
      have hlin : (1 - α) * ((a ^ (p - 1) + b ^ (p - 1)) * s₀ +
            (a ^ (p - 1) - b ^ (p - 1)) * (a ^ 2 - b ^ 2)) +
          α * ((a ^ (p - 1) + b ^ (p - 1)) * s₁ +
            (a ^ (p - 1) - b ^ (p - 1)) * (a ^ 2 - b ^ 2)) =
          (a ^ (p - 1) + b ^ (p - 1)) * s + (a ^ (p - 1) - b ^ (p - 1)) * (a ^ 2 - b ^ 2) := by
        linear_combination (a ^ (p - 1) + b ^ (p - 1)) * hcomb +
          (a ^ (p - 1) - b ^ (p - 1)) * (a ^ 2 - b ^ 2) * (sub_add_cancel 1 α)
      exact hc.trans (le_trans (add_le_add (mul_le_mul_of_nonneg_left hpt0 h1α)
        (mul_le_mul_of_nonneg_left hpt1 hα0)) hlin.le)
  have hlhs_eq : (2 : ℝ) ^ (2 - p) * s ^ ((p + 1) / 2) =
      2 * ((2 : ℝ) ^ (1 - p) * ‖x - y‖ ^ (p + 1)) := by
    have hs_eq : s = ‖x - y‖ ^ (2 : ℝ) := (Real.rpow_two ‖x - y‖).symm
    rw [hs_eq, ← Real.rpow_mul (norm_nonneg _), show (2 : ℝ) * ((p + 1) / 2) = p + 1 by ring,
      show (2 : ℝ) - p = 1 + (1 - p) by ring, Real.rpow_add two_pos, Real.rpow_one]
    ring
  linarith [hid, hlhs_eq, h2_ineq]

/-- **Strong/uniform monotonicity of `powerKernelGrad`** for `1 ≤ p` in both `.euclidean` and
`.lp` geometries:
`(2 : ℝ) ^ (1 - p) * powerNorm kind p (x - y) ^ (p + 1) ≤
⟪powerKernelGrad kind p x - powerKernelGrad kind p y, x - y⟫_ℝ`. -/
theorem inner_powerKernelGrad_sub_ge {m : ℕ} (kind : PowerNormKind) {p : ℝ} (hp : 1 ≤ p)
    (x y : EuclideanSpace ℝ (Fin m)) :
    (2 : ℝ) ^ (1 - p) * powerNorm kind p (x - y) ^ (p + 1) ≤
      ⟪powerKernelGrad kind p x - powerKernelGrad kind p y, x - y⟫_ℝ := by
  cases kind
  · rw [powerNorm_euclidean, powerKernelGrad_euclidean, powerKernelGrad_euclidean]
    exact inner_norm_rpow_sub_ge hp x y
  · rw [PiLp.inner_apply, powerNorm_lp, Real.rpow_inv_rpow
        (Finset.sum_nonneg fun i _ ↦ Real.rpow_nonneg (abs_nonneg ((x - y) i)) _)
        (by linarith : p + 1 ≠ 0),
      Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have h1d := inner_norm_rpow_sub_ge hp (x i) (y i)
    simpa only [Real.norm_eq_abs, smul_eq_mul, RCLike.inner_apply, conj_trivial,
      PiLp.sub_apply, powerKernelGrad_lp, PiLp.toLp_apply, mul_comm (x i - y i)] using h1d

/-- Kernel-valued strong monotonicity of `powerKernelGrad` for `1 ≤ p`. -/
theorem inner_powerKernelGrad_sub_ge_powerKernel {m : ℕ} (kind : PowerNormKind) {p : ℝ}
    (hp : 1 ≤ p) (x y : EuclideanSpace ℝ (Fin m)) :
    (2 : ℝ) ^ (1 - p) * (p + 1) * powerKernel kind p (x - y) ≤
      ⟪powerKernelGrad kind p x - powerKernelGrad kind p y, x - y⟫_ℝ := by
  have h := inner_powerKernelGrad_sub_ge kind hp x y
  rwa [show (2 : ℝ) ^ (1 - p) * (p + 1) * powerKernel kind p (x - y) =
      (2 : ℝ) ^ (1 - p) * powerNorm kind p (x - y) ^ (p + 1) by
    rw [powerKernel_def]; field_simp [(by linarith : p + 1 ≠ 0)]]

/-- **Strict monotonicity of `powerKernelGrad`** for `1 ≤ p`:
for `x ≠ y`, `0 < ⟪powerKernelGrad kind p x - powerKernelGrad kind p y, x - y⟫_ℝ`. -/
theorem strictMono_powerKernelGrad {m : ℕ} (kind : PowerNormKind) {p : ℝ} (hp : 1 ≤ p)
    {x y : EuclideanSpace ℝ (Fin m)} (hne : x ≠ y) :
    0 < ⟪powerKernelGrad kind p x - powerKernelGrad kind p y, x - y⟫_ℝ := by
  have hnorm_pos : 0 < powerNorm kind p (x - y) :=
    (powerNorm_pos_iff kind (by linarith)).2 (sub_ne_zero.2 hne)
  have hlhs_pos : 0 < (2 : ℝ) ^ (1 - p) * powerNorm kind p (x - y) ^ (p + 1) :=
    mul_pos (Real.rpow_pos_of_pos two_pos _) (Real.rpow_pos_of_pos hnorm_pos _)
  exact hlhs_pos.trans_le (inner_powerKernelGrad_sub_ge kind hp x y)

/-- **Uniform convexity of power kernels**: for `1 ≤ p` and all
`x, y : EuclideanSpace ℝ (Fin m)`,
`powerKernel kind p y + ⟪powerKernelGrad kind p y, x - y⟫_ℝ +
(2 : ℝ) ^ (1 - p) * powerKernel kind p (x - y) ≤ powerKernel kind p x`. -/
theorem powerKernel_uniform_convexity {m : ℕ} (kind : PowerNormKind) {p : ℝ} (hp : 1 ≤ p)
    (x y : EuclideanSpace ℝ (Fin m)) :
    powerKernel kind p y + ⟪powerKernelGrad kind p y, x - y⟫_ℝ +
        (2 : ℝ) ^ (1 - p) * powerKernel kind p (x - y) ≤
      powerKernel kind p x := by
  have hp_pos : 0 < p := zero_lt_one.trans_le hp
  set v : EuclideanSpace ℝ (Fin m) := x - y
  let ψ : ℝ → ℝ := fun t ↦ powerKernel kind p (y + t • v) - t * ⟪powerKernelGrad kind p y, v⟫_ℝ
  let ψ' : ℝ → ℝ := fun t ↦
    ⟪powerKernelGrad kind p (y + t • v) - powerKernelGrad kind p y, v⟫_ℝ
  have hderiv : ∀ t : ℝ, HasDerivAt ψ (ψ' t) t := fun t ↦ by
    have hline := ((hasDerivAt_id t).smul_const v).const_add y
    simp only [id_eq, one_smul] at hline
    have h1 := ((hasGradientAt_powerKernel kind hp_pos (y + t • v)).hasFDerivAt).comp_hasDerivAt
      t hline
    have h2 := (hasDerivAt_id t).mul_const ⟪powerKernelGrad kind p y, v⟫_ℝ
    simp only [id_eq, one_mul] at h1 h2
    refine (h1.sub h2).congr_deriv ?_
    simp only [ψ', InnerProductSpace.toDual_apply_apply, inner_sub_left]
  have hcont : Continuous ψ' :=
    (((continuous_powerKernelGrad kind hp_pos).comp
      (continuous_const.add (continuous_id.smul continuous_const))).sub continuous_const).inner
      continuous_const
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hderiv t)
    (hcont.intervalIntegrable 0 1)
  have hval : ψ 1 - ψ 0 = powerKernel kind p x - powerKernel kind p y -
      ⟪powerKernelGrad kind p y, x - y⟫_ℝ := by
    simp only [ψ, v, one_smul, add_sub_cancel, one_mul, zero_smul, add_zero, zero_mul, sub_zero]
    ring
  rw [hval] at hftc
  have hrhs_int : IntervalIntegrable
      (fun t : ℝ ↦ (2 : ℝ) ^ (1 - p) * powerNorm kind p v ^ (p + 1) * t ^ p) volume 0 1 :=
    (intervalIntegral.intervalIntegrable_rpow' (by linarith)).const_mul _
  have hpt : ∀ t ∈ Icc (0 : ℝ) 1,
      (2 : ℝ) ^ (1 - p) * powerNorm kind p v ^ (p + 1) * t ^ p ≤ ψ' t := fun t ht ↦ by
    rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
    · simp [ψ', Real.zero_rpow hp_pos.ne']
    · have hmono := inner_powerKernelGrad_sub_ge kind hp (y + t • v) y
      rw [add_sub_cancel_left, powerNorm_smul kind (by linarith), abs_of_pos ht_pos,
        Real.mul_rpow ht_pos.le (powerNorm_nonneg kind p v), real_inner_smul_right] at hmono
      have hpow_t : t ^ (p + 1) = t * t ^ p := by
        rw [Real.rpow_add ht_pos, Real.rpow_one, mul_comm]
      rw [hpow_t] at hmono
      have hmul_le : t * ((2 : ℝ) ^ (1 - p) * powerNorm kind p v ^ (p + 1) * t ^ p) ≤
          t * ψ' t := by
        linarith
      exact le_of_mul_le_mul_left hmul_le ht_pos
  have hint_mono := intervalIntegral.integral_mono_on zero_le_one hrhs_int
    (hcont.intervalIntegrable 0 1) hpt
  rw [hftc, intervalIntegral.integral_const_mul,
    integral_rpow (Or.inl (by linarith)), Real.one_rpow,
    Real.zero_rpow (by linarith : p + 1 ≠ 0), sub_zero,
    show (2 : ℝ) ^ (1 - p) * powerNorm kind p v ^ (p + 1) * (1 / (p + 1)) =
      (2 : ℝ) ^ (1 - p) * powerKernel kind p (x - y) by
      rw [powerKernel_def, one_div]; ring] at hint_mono
  linarith

/-- Epi-scaled uniform convexity of `powerKernel` for `1 ≤ p` and `0 < lam`. -/
theorem epiScale_powerKernel_uniform_convexity {m : ℕ} (kind : PowerNormKind) {p lam : ℝ}
    (hp : 1 ≤ p) (hlam : 0 < lam) (x y : EuclideanSpace ℝ (Fin m)) :
    epiScale (fun z ↦ (powerKernel kind p z : EReal)) lam y +
        ((⟪powerKernelGrad kind p (lam⁻¹ • y), x - y⟫_ℝ : ℝ) : EReal) +
        (((2 : ℝ) ^ (1 - p) : ℝ) : EReal) *
          epiScale (fun z ↦ (powerKernel kind p z : EReal)) lam (x - y) ≤
      epiScale (fun z ↦ (powerKernel kind p z : EReal)) lam x := by
  rw [epiScale_of_pos _ hlam, epiScale_of_pos _ hlam, epiScale_of_pos _ hlam]
  simp only [← EReal.coe_mul, ← EReal.coe_add, EReal.coe_le_coe_iff]
  have huc := powerKernel_uniform_convexity kind hp (lam⁻¹ • x) (lam⁻¹ • y)
  have hmul := mul_le_mul_of_nonneg_left huc hlam.le
  rw [show lam⁻¹ • x - lam⁻¹ • y = lam⁻¹ • (x - y) by rw [smul_sub],
    real_inner_smul_right] at hmul
  have heq : lam * (powerKernel kind p (lam⁻¹ • y) +
      lam⁻¹ * ⟪powerKernelGrad kind p (lam⁻¹ • y), x - y⟫_ℝ +
      (2 : ℝ) ^ (1 - p) * powerKernel kind p (lam⁻¹ • (x - y))) =
      lam * powerKernel kind p (lam⁻¹ • y) + ⟪powerKernelGrad kind p (lam⁻¹ • y), x - y⟫_ℝ +
      (2 : ℝ) ^ (1 - p) * (lam * powerKernel kind p (lam⁻¹ • (x - y))) := by
    field_simp [hlam.ne']
  linarith

end UniformConvexity

/-! ### Non-vacuity and sharpness witnesses on `EuclideanSpace ℝ (Fin 2)` -/

section Witnesses

private lemma two_sq_rpow (r : ℝ) : (4 : ℝ) ^ r = (2 : ℝ) ^ (2 * r) := by
  rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, ← Real.rpow_natCast,
    ← Real.rpow_mul zero_le_two]
  norm_num

private lemma three_sq_rpow (r : ℝ) : (9 : ℝ) ^ r = (3 : ℝ) ^ (2 * r) := by
  rw [show (9 : ℝ) = (3 : ℝ) ^ (2 : ℕ) by norm_num, ← Real.rpow_natCast,
    ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3)]
  norm_num

/-- Concrete witness on `EuclideanSpace ℝ (Fin 2)` in `.euclidean` geometry at `p = 2` (`q = 1/2`),
verifying `powerKernel`, `powerConjKernel`, `powerKernelGrad_comp_powerConjKernelGrad`, and strict
uniform convexity. -/
private theorem powerKernel_euclidean_two_witness :
    ∃ x y : EuclideanSpace ℝ (Fin 2), x ≠ y ∧
      powerKernel .euclidean 2 x = 125 / 3 ∧
      powerConjKernel .euclidean 2 y = 16 / 3 ∧
      powerKernelGrad .euclidean 2 (powerConjKernelGrad .euclidean 2 y) = y ∧
      powerKernel .euclidean 2 y + ⟪powerKernelGrad .euclidean 2 y, x - y⟫_ℝ +
        (2 : ℝ) ^ (1 - (2 : ℝ)) * powerKernel .euclidean 2 (x - y) <
        powerKernel .euclidean 2 x := by
  let x : EuclideanSpace ℝ (Fin 2) := !₂[3, 4]
  let y : EuclideanSpace ℝ (Fin 2) := !₂[0, 4]
  have hx_norm : ‖x‖ = 5 := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
    have h0 : x 0 = 3 := rfl
    have h1 : x 1 = 4 := rfl
    rw [h0, h1, Real.norm_eq_abs, Real.norm_eq_abs]
    norm_num [Real.sqrt_eq_iff_eq_sq]
  have hy_norm : ‖y‖ = 4 := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
    have h0 : y 0 = 0 := rfl
    have h1 : y 1 = 4 := rfl
    rw [h0, h1, Real.norm_eq_abs, Real.norm_eq_abs]
    norm_num [Real.sqrt_eq_iff_eq_sq]
  have hxy_diff : x - y = !₂[3, 0] := by
    ext i; fin_cases i <;> simp [x, y]
  have hxy_norm : ‖x - y‖ = 3 := by
    rw [hxy_diff, EuclideanSpace.norm_eq, Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs]
    norm_num [Real.sqrt_eq_iff_eq_sq]
  have hne : x ≠ y := by
    intro h
    have := congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0) h
    simp [x, y] at this
  have hpkx : powerKernel .euclidean 2 x = 125 / 3 := by
    rw [powerKernel_euclidean, hx_norm]; norm_num
  have hpky : powerKernel .euclidean 2 y = 64 / 3 := by
    rw [powerKernel_euclidean, hy_norm]; norm_num
  have hpkxy : powerKernel .euclidean 2 (x - y) = 9 := by
    rw [powerKernel_euclidean, hxy_norm]; norm_num
  have hck : powerConjKernel .euclidean 2 y = 16 / 3 := by
    rw [powerConjKernel_euclidean, hy_norm, two_sq_rpow]
    norm_num [Real.rpow_ofNat]
  have hgrad_inner : ⟪powerKernelGrad .euclidean 2 y, x - y⟫_ℝ = 0 := by
    rw [powerKernelGrad_euclidean, real_inner_smul_left, hxy_diff, PiLp.inner_apply,
      Fin.sum_univ_two]
    simp [y]
  refine ⟨x, y, hne, hpkx, hck,
    powerKernelGrad_comp_powerConjKernelGrad .euclidean (by norm_num) y, ?_⟩
  rw [hpkx, hpky, hpkxy, hgrad_inner]
  norm_num

/-- Concrete witness on `EuclideanSpace ℝ (Fin 2)` in `.lp` geometry at `p = 2` (`q = 1/2`),
verifying `powerKernel`, `powerConjKernel`, `powerKernelGrad_comp_powerConjKernelGrad`, and strict
uniform convexity. -/
private theorem powerKernel_lp_two_witness :
    ∃ x y z : EuclideanSpace ℝ (Fin 2), x ≠ y ∧
      powerKernel .lp 2 x = 3 ∧
      powerConjKernel .lp 2 z = 70 / 3 ∧
      powerKernelGrad .lp 2 (powerConjKernelGrad .lp 2 z) = z ∧
      powerKernel .lp 2 y + ⟪powerKernelGrad .lp 2 y, x - y⟫_ℝ +
        (2 : ℝ) ^ (1 - (2 : ℝ)) * powerKernel .lp 2 (x - y) <
        powerKernel .lp 2 x := by
  let x : EuclideanSpace ℝ (Fin 2) := !₂[1, 2]
  let y : EuclideanSpace ℝ (Fin 2) := !₂[0, 1]
  let z : EuclideanSpace ℝ (Fin 2) := !₂[4, 9]
  have hne : x ≠ y := by
    intro h
    have := congrArg (fun w : EuclideanSpace ℝ (Fin 2) ↦ w 0) h
    simp [x, y] at this
  have hpkx : powerKernel .lp 2 x = 3 := by
    rw [powerKernel_lp (by norm_num), Fin.sum_univ_two]
    simp [x]; norm_num
  have hpky : powerKernel .lp 2 y = 1 / 3 := by
    rw [powerKernel_lp (by norm_num), Fin.sum_univ_two]
    simp [y]; norm_num
  have hxy_diff : x - y = !₂[1, 1] := by
    ext i; fin_cases i <;> simp [x, y]; norm_num
  have hpkxy : powerKernel .lp 2 (x - y) = 2 / 3 := by
    rw [powerKernel_lp (by norm_num), hxy_diff, Fin.sum_univ_two]
    simp; norm_num
  have hckz : powerConjKernel .lp 2 z = 70 / 3 := by
    rw [powerConjKernel_lp (by norm_num), Fin.sum_univ_two]
    have hz0 : z 0 = 4 := rfl
    have hz1 : z 1 = 9 := rfl
    rw [hz0, hz1, abs_of_nonneg (by norm_num), abs_of_nonneg (by norm_num),
      two_sq_rpow, three_sq_rpow]
    norm_num [Real.rpow_ofNat]
  have hgrad_inner : ⟪powerKernelGrad .lp 2 y, x - y⟫_ℝ = 1 := by
    rw [powerKernelGrad_lp, hxy_diff, PiLp.inner_apply, Fin.sum_univ_two]
    simp [y]
  refine ⟨x, y, z, hne, hpkx, hckz,
    powerKernelGrad_comp_powerConjKernelGrad .lp (by norm_num) z, ?_⟩
  rw [hpkx, hpky, hpkxy, hgrad_inner]
  norm_num

/-- Sharpness / negative witness for `powerKernel_uniform_convexity` at `p = 2`: for both
`.euclidean` and `.lp` on `EuclideanSpace ℝ (Fin 2)`, the constant `(2 : ℝ) ^ (1 - 2) = 1 / 2`
cannot be replaced by `1`. -/
theorem not_powerKernel_uniform_convexity_const_one (kind : PowerNormKind) :
    ∃ x y : EuclideanSpace ℝ (Fin 2),
      powerKernel kind 2 x <
        powerKernel kind 2 y + ⟪powerKernelGrad kind 2 y, x - y⟫_ℝ +
          1 * powerKernel kind 2 (x - y) := by
  let x : EuclideanSpace ℝ (Fin 2) := !₂[1, 0]
  let y : EuclideanSpace ℝ (Fin 2) := !₂[-1, 0]
  have hx : powerKernel kind 2 x = 1 / 3 := by
    cases kind
    · rw [powerKernel_euclidean, EuclideanSpace.norm_eq, Fin.sum_univ_two]
      simp [x]; norm_num
    · rw [powerKernel_lp (by norm_num), Fin.sum_univ_two]
      simp [x]; norm_num
  have hy : powerKernel kind 2 y = 1 / 3 := by
    cases kind
    · rw [powerKernel_euclidean, EuclideanSpace.norm_eq, Fin.sum_univ_two]
      simp [y]; norm_num
    · rw [powerKernel_lp (by norm_num), Fin.sum_univ_two]
      simp [y]; norm_num
  have hxy_diff : x - y = !₂[2, 0] := by
    ext i; fin_cases i <;> simp [x, y]; norm_num
  have hxy : powerKernel kind 2 (x - y) = 8 / 3 := by
    rw [hxy_diff]
    cases kind
    · rw [powerKernel_euclidean, EuclideanSpace.norm_eq, Fin.sum_univ_two]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs]
      have hsq : √(|(2 : ℝ)| ^ 2 + |(0 : ℝ)| ^ 2) = 2 := by
        norm_num
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]
      rw [hsq]
      norm_num
    · rw [powerKernel_lp (by norm_num), Fin.sum_univ_two]
      simp; norm_num
  have hgrad : ⟪powerKernelGrad kind 2 y, x - y⟫_ℝ = -2 := by
    rw [hxy_diff]
    cases kind
    · rw [powerKernelGrad_euclidean, real_inner_smul_left]
      have hny : ‖y‖ = 1 := by
        rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]; simp [y]
      rw [hny, Real.one_rpow, one_mul, PiLp.inner_apply, Fin.sum_univ_two]
      simp [y]
    · rw [powerKernelGrad_lp, PiLp.inner_apply, Fin.sum_univ_two]
      simp [y]
  refine ⟨x, y, ?_⟩
  rw [hx, hy, hxy, hgrad]
  norm_num

end Witnesses

end PaperLib.Optimization
