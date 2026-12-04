/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.ModularForms.WeierstrassQuasiPeriod.TauDeriv

import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Real.Pi.Bounds
import TauCeti.Analysis.SpecialFunctions.Elliptic.Uniformization

/-!
# Weierstrass–Halphen–Ramanujan PDEs and Elliptic Nonvanishing

This module establishes the three Weierstrass–Halphen–Ramanujan partial differential identities
relating holomorphic $\tau$-derivatives and $z$-derivatives of $\zeta_1(\tau, z)$,
$\wp_{\Lambda_\tau}(z)$, and $\wp'_{\Lambda_\tau}(z)$, together with the explicit evaluation
$E_2(i) = 3 / \pi$ and nonvanishing witness $\dot{\eta}_1(i) \neq 0$. All results are proved
unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

1. **First PDE**: $\dot{\zeta}_1(\tau, z) + \zeta_1(\tau, z)\,\zeta_1'(\tau, z)
   = (2\pi i)^{-2} \cdot \frac{1}{2}\,\wp'_{\Lambda_\tau}(z)$ away from
   $\Lambda_\tau = \mathbb{Z}\tau + \mathbb{Z}$, proved via $\Lambda_\tau$-periodicity, local
   Laurent cancellation at $z = 0$, removable singularity, and Liouville's theorem
   (`UpperHalfPlane.dotZeta1_add_zeta1_mul_deriv`).
2. **Second and third PDEs**: termwise $z$-differentiation gives
   $\dot{\wp}(z, \tau) + \zeta_1(\tau, z)\,\wp'_{\Lambda_\tau}(z)
   = (2\pi i)^{-1}\bigl(2\wp_{\Lambda_\tau}(z)^2 + (2\pi i)^2 (E_2(\tau)/6)\,\wp_{\Lambda_\tau}(z)
   - g_2(\tau)/3\bigr)$ (`UpperHalfPlane.dotWeierstrassP_add_zeta1_mul_deriv`) and
   $\dot{\wp}'(z, \tau) + \zeta_1(\tau, z)\,\wp''_{\Lambda_\tau}(z)
   = (2\pi i)^{-1} \cdot 3\bigl(\wp_{\Lambda_\tau}(z) + (2\pi i)^2 E_2(\tau)/12\bigr)\,
   \wp'_{\Lambda_\tau}(z)$ (`UpperHalfPlane.dotDerivWeierstrassP_add_zeta1_mul_secondDeriv`).
3. **Elliptic point witness at $\tau = i$**: $E_2(i) = 3 / \pi$, $E_2(i)^2 \neq E_4(i)$, and
   $\dot{\eta}_1(i) \neq 0$ (`UpperHalfPlane.E2_I_eq`, `UpperHalfPlane.E2_I_sq_ne_E4_I`,
   `UpperHalfPlane.dotEta1_I_ne_zero`).

## Main results

* `UpperHalfPlane.dotZeta1_add_zeta1_mul_deriv`: first Weierstrass–Halphen–Ramanujan PDE for
  $\zeta_1$.
* `UpperHalfPlane.dotWeierstrassP_add_zeta1_mul_deriv`: second Weierstrass–Halphen–Ramanujan PDE
  for $\wp$.
* `UpperHalfPlane.dotDerivWeierstrassP_add_zeta1_mul_secondDeriv`: third
  Weierstrass–Halphen–Ramanujan PDE for $\wp'$.
* `UpperHalfPlane.E2_I_eq`, `UpperHalfPlane.E2_I_sq_ne_E4_I`,
  `UpperHalfPlane.dotEta1_I_ne_zero`: special value $E_2(i) = 3/\pi$, separation
  $E_2(i)^2 \neq E_4(i)$, and nonvanishing witness $\dot{\eta}_1(i) \neq 0$.

## References

* S. Lang, *Elliptic Functions*, 2nd ed., Springer, 1987, `doi:10.1007/978-1-4612-4752-4`.
* D. B. Zagier, *Modular forms and differential operators*, Proc. Indian Acad. Sci. Math. Sci.
  **104** (1994), 57–75, `doi:10.1007/bf02830874`.
* M. Kaneko and D. B. Zagier, *A Generalized Jacobi Theta Function and Quasimodular Forms*,
  in *The Moduli Space of Curves*, Birkhäuser, 1995, 165–172,
  `doi:10.1007/978-1-4612-4264-2_6`.
* E. T. Whittaker and G. N. Watson, *A Course of Modern Analysis*, Cambridge University Press,
  1996, `doi:10.1017/9781009004091`.

## Tags

modular forms, quasimodular forms, Weierstrass functions, Halphen–Ramanujan, elliptic points
-/

public section

noncomputable section

open Complex Filter PeriodPair Set Topology
open scoped MatrixGroups ModularForm Real UpperHalfPlane

namespace UpperHalfPlane

private lemma two_pi_I_ne_zero : (2 * (π : ℂ) * Complex.I) ≠ 0 :=
  mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
    Complex.I_ne_zero

private lemma norm_inv_two_pi_I : ‖(2 * (π : ℂ) * Complex.I)⁻¹‖ = (2 * π)⁻¹ := by
  rw [norm_inv]
  simp [abs_of_pos Real.pi_pos]

private lemma norm_inv_neg_two_pi_I : ‖(-2 * (π : ℂ) * Complex.I)⁻¹‖ = (2 * π)⁻¹ := by
  rw [norm_inv]
  simp [abs_of_pos Real.pi_pos]

private lemma hasDerivAt_weierstrassP (L : PeriodPair) {z : ℂ} (hz : z ∉ L.lattice) :
    HasDerivAt ℘[L] (℘'[L] z) z := by
  rw [← L.deriv_weierstrassP]
  exact (L.differentiableOn_weierstrassP.differentiableAt
    (L.isClosed_lattice.isOpen_compl.mem_nhds hz)).hasDerivAt

private lemma hasDerivAt_derivWeierstrassP (L : PeriodPair) {z : ℂ} (hz : z ∉ L.lattice) :
    HasDerivAt ℘'[L] (6 * ℘[L] z ^ 2 - L.g₂ / 2) z := by
  rw [← L.deriv_derivWeierstrassP_eq hz]
  exact (L.differentiableOn_derivWeierstrassP.differentiableAt
    (L.isClosed_lattice.isOpen_compl.mem_nhds hz)).hasDerivAt

private lemma hasDerivAt_deriv_zeta1 (τ : ℍ) {z : ℂ} (hz : z ∉ τ.periodPair.lattice) :
    HasDerivAt (deriv τ.zeta1) ((2 * π * Complex.I)⁻¹ * ℘'[τ.periodPair] z) z := by
  have h_eq : deriv τ.zeta1 =ᶠ[𝓝 z]
      fun w ↦ (2 * π * Complex.I)⁻¹ * (℘[τ.periodPair] w + τ.eta1) := by
    filter_upwards [τ.periodPair.isClosed_lattice.isOpen_compl.mem_nhds hz] with w hw
    exact deriv_zeta1 τ hw
  exact (((hasDerivAt_weierstrassP τ.periodPair hz).add_const τ.eta1).const_mul _
    ).congr_of_eventuallyEq h_eq

private lemma dotZeta1_pde_tail_tendsto_zero (τ : ℍ) :
    Tendsto (fun w : ℂ ↦
      τ.zeta1 w * deriv τ.zeta1 w - (2 * π * Complex.I) ^ (-2 : ℤ) * (1 / 2) * ℘'[τ.periodPair] w)
      (𝓝[≠] (0 : ℂ)) (𝓝 0) := by
  let L := τ.periodPair
  obtain ⟨r, hr0, hr⟩ := L.exists_pos_norm_le_of_ne_zero
  let r₀ : ℝ := r / 2
  have hr₀ : 0 < r₀ := half_pos hr0
  have hr₀r : r₀ < r := half_lt_self hr0
  obtain ⟨C₁, _, hR₁⟩ := norm_zeta1_sub_inv_le τ hr₀ hr₀r hr
  obtain ⟨C₂, _, hR₂⟩ := L.norm_weierstrassP_sub_inv_sq_le hr₀ hr₀r hr
  obtain ⟨C₃, _, hR₃⟩ := L.norm_derivWeierstrassP_add_two_div_cube_le hr₀ hr₀r hr
  set K : ℝ := (2 * π)⁻¹ ^ 2 * (C₂ + ‖τ.eta1‖ ^ 2 * 1 + ‖τ.eta1‖ * C₂ * r₀ ^ 2) +
    C₁ * (2 * π)⁻¹ * (1 + ‖τ.eta1‖ * r₀ ^ 2 + C₂ * r₀ ^ 4) + (2 * π)⁻¹ ^ 2 * (1 / 2) * C₃
  have hK_lim : Tendsto (fun w : ℂ ↦ K * ‖w‖) (𝓝[≠] (0 : ℂ)) (𝓝 0) := by
    have h0 : K * ‖(0 : ℂ)‖ = 0 := by simp
    rw [← h0]
    exact (continuous_const.mul continuous_norm).continuousAt.tendsto.mono_left
      nhdsWithin_le_nhds
  refine squeeze_zero_norm' ?_ hK_lim
  rw [eventually_nhdsWithin_iff]
  filter_upwards [Metric.ball_mem_nhds (0 : ℂ) hr₀] with w hw hw0
  have hwn : ‖w‖ ≤ r₀ := (by simpa [Metric.mem_ball, dist_zero_right] using hw : ‖w‖ < r₀).le
  have hw_not : w ∉ L.lattice := fun h ↦ hw0 (by
    by_contra hne
    have := hr ⟨w, h⟩ hne
    linarith)
  let R₁ : ℂ := τ.zeta1 w - (-2 * π * Complex.I)⁻¹ * (1 / w - τ.eta1 * w)
  let R₂ : ℂ := ℘[L] w - 1 / w ^ 2
  let R₃ : ℂ := ℘'[L] w + 2 / w ^ 3
  have h_id : τ.zeta1 w * deriv τ.zeta1 w - (2 * π * Complex.I) ^ (-2 : ℤ) * (1 / 2) * ℘'[L] w =
      (-2 * π * Complex.I)⁻¹ * (2 * π * Complex.I)⁻¹ *
        (R₂ / w - τ.eta1 ^ 2 * w - τ.eta1 * w * R₂) +
      R₁ * (2 * π * Complex.I)⁻¹ * (1 / w ^ 2 + τ.eta1 + R₂) -
      (2 * π * Complex.I) ^ (-2 : ℤ) * (1 / 2) * R₃ := by
    have hζ1 : τ.zeta1 w = (-2 * π * Complex.I)⁻¹ * (1 / w - τ.eta1 * w) + R₁ := by simp [R₁]
    have hdζ1 : deriv τ.zeta1 w = (2 * π * Complex.I)⁻¹ * (1 / w ^ 2 + τ.eta1 + R₂) := by
      rw [deriv_zeta1 τ hw_not]
      dsimp [R₂, L]
      ring
    have h℘' : ℘'[L] w = -2 / w ^ 3 + R₃ := by dsimp [R₃]; ring
    have hw0' : w ≠ 0 := hw0
    rw [hζ1, hdζ1, h℘', zpow_neg, zpow_ofNat]
    field_simp [hw0', two_pi_I_ne_zero]
    ring
  have hR₁_bd : ‖R₁‖ ≤ C₁ * ‖w‖ ^ 3 := hR₁ w hwn
  have hR₂_bd : ‖R₂‖ ≤ C₂ * ‖w‖ ^ 2 := hR₂ w hwn
  have hR₃_bd : ‖R₃‖ ≤ C₃ * ‖w‖ := hR₃ w hwn
  have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw0
  have h_zpow : ‖(2 * (π : ℂ) * Complex.I) ^ (-2 : ℤ)‖ = (2 * π)⁻¹ ^ 2 := by
    rw [norm_zpow, zpow_neg, zpow_ofNat, ← inv_pow]
    simp [abs_of_pos Real.pi_pos]
  have h1 : ‖(-2 * π * Complex.I)⁻¹ * (2 * π * Complex.I)⁻¹ *
        (R₂ / w - τ.eta1 ^ 2 * w - τ.eta1 * w * R₂)‖ ≤
      (2 * π)⁻¹ ^ 2 * (C₂ + ‖τ.eta1‖ ^ 2 * 1 + ‖τ.eta1‖ * C₂ * r₀ ^ 2) * ‖w‖ := by
    have hsub : ‖R₂ / w - τ.eta1 ^ 2 * w - τ.eta1 * w * R₂‖ ≤
        (C₂ + ‖τ.eta1‖ ^ 2 * 1 + ‖τ.eta1‖ * C₂ * r₀ ^ 2) * ‖w‖ := by
      have hs1 := norm_sub_le (R₂ / w - τ.eta1 ^ 2 * w) (τ.eta1 * w * R₂)
      have hs2 := norm_sub_le (R₂ / w) (τ.eta1 ^ 2 * w)
      have hb1 : ‖R₂ / w‖ ≤ C₂ * ‖w‖ := by
        rw [norm_div]
        exact (div_le_div_of_nonneg_right hR₂_bd hw_pos.le).trans_eq
          (by field_simp [hw_pos.ne'])
      have hb2 : ‖τ.eta1 ^ 2 * w‖ = ‖τ.eta1‖ ^ 2 * ‖w‖ := by simp [norm_pow]
      have hb3 : ‖τ.eta1 * w * R₂‖ ≤ ‖τ.eta1‖ * C₂ * r₀ ^ 2 * ‖w‖ := by
        rw [norm_mul, norm_mul]
        calc ‖τ.eta1‖ * ‖w‖ * ‖R₂‖ ≤ ‖τ.eta1‖ * ‖w‖ * (C₂ * ‖w‖ ^ 2) := by gcongr
          _ ≤ ‖τ.eta1‖ * ‖w‖ * (C₂ * r₀ ^ 2) := by gcongr
          _ = ‖τ.eta1‖ * C₂ * r₀ ^ 2 * ‖w‖ := by ring
      linarith
    rw [norm_mul, norm_mul, norm_inv_neg_two_pi_I, norm_inv_two_pi_I, ← sq]
    calc (2 * π)⁻¹ ^ 2 * ‖R₂ / w - τ.eta1 ^ 2 * w - τ.eta1 * w * R₂‖
        ≤ (2 * π)⁻¹ ^ 2 * ((C₂ + ‖τ.eta1‖ ^ 2 * 1 + ‖τ.eta1‖ * C₂ * r₀ ^ 2) * ‖w‖) :=
          mul_le_mul_of_nonneg_left hsub (sq_nonneg _)
      _ = (2 * π)⁻¹ ^ 2 * (C₂ + ‖τ.eta1‖ ^ 2 * 1 + ‖τ.eta1‖ * C₂ * r₀ ^ 2) * ‖w‖ := by ring
  have h2 : ‖R₁ * (2 * π * Complex.I)⁻¹ * (1 / w ^ 2 + τ.eta1 + R₂)‖ ≤
      C₁ * (2 * π)⁻¹ * (1 + ‖τ.eta1‖ * r₀ ^ 2 + C₂ * r₀ ^ 4) * ‖w‖ := by
    have hfac : ‖1 / w ^ 2 + τ.eta1 + R₂‖ ≤ 1 / ‖w‖ ^ 2 + ‖τ.eta1‖ + C₂ * ‖w‖ ^ 2 := by
      have ha1 := norm_add_le (1 / w ^ 2 + τ.eta1) R₂
      have ha2 := norm_add_le (1 / w ^ 2) τ.eta1
      have hb0 : ‖(1 : ℂ) / w ^ 2‖ = 1 / ‖w‖ ^ 2 := by simp [norm_pow]
      linarith
    rw [norm_mul, norm_mul, norm_inv_two_pi_I]
    calc ‖R₁‖ * (2 * π)⁻¹ * ‖1 / w ^ 2 + τ.eta1 + R₂‖
        ≤ (C₁ * ‖w‖ ^ 3) * (2 * π)⁻¹ * (1 / ‖w‖ ^ 2 + ‖τ.eta1‖ + C₂ * ‖w‖ ^ 2) := by gcongr
      _ = C₁ * (2 * π)⁻¹ * (1 + ‖τ.eta1‖ * ‖w‖ ^ 2 + C₂ * ‖w‖ ^ 4) * ‖w‖ := by
          field_simp [hw_pos.ne']
      _ ≤ C₁ * (2 * π)⁻¹ * (1 + ‖τ.eta1‖ * r₀ ^ 2 + C₂ * r₀ ^ 4) * ‖w‖ := by gcongr
  have h3 : ‖(2 * π * Complex.I) ^ (-2 : ℤ) * (1 / 2) * R₃‖ ≤
      (2 * π)⁻¹ ^ 2 * (1 / 2) * C₃ * ‖w‖ := by
    have hhalf : (2 : ℝ)⁻¹ = 1 / 2 := (one_div 2).symm
    rw [norm_mul, norm_mul, h_zpow]
    simp only [one_div, norm_inv, Complex.norm_ofNat]
    rw [hhalf]
    calc (2 * π)⁻¹ ^ 2 * (1 / 2) * ‖R₃‖ ≤ (2 * π)⁻¹ ^ 2 * (1 / 2) * (C₃ * ‖w‖) := by gcongr
      _ = (2 * π)⁻¹ ^ 2 * (1 / 2) * C₃ * ‖w‖ := by ring
  rw [h_id]
  have hs := norm_sub_le
    ((-2 * π * Complex.I)⁻¹ * (2 * π * Complex.I)⁻¹ *
        (R₂ / w - τ.eta1 ^ 2 * w - τ.eta1 * w * R₂) +
      R₁ * (2 * π * Complex.I)⁻¹ * (1 / w ^ 2 + τ.eta1 + R₂))
    ((2 * π * Complex.I) ^ (-2 : ℤ) * (1 / 2) * R₃)
  have ha := norm_add_le
    ((-2 * π * Complex.I)⁻¹ * (2 * π * Complex.I)⁻¹ *
        (R₂ / w - τ.eta1 ^ 2 * w - τ.eta1 * w * R₂))
    (R₁ * (2 * π * Complex.I)⁻¹ * (1 / w ^ 2 + τ.eta1 + R₂))
  dsimp [K]
  linarith

private lemma differentiableAt_zero_of_punctured_tendsto_zero (L : PeriodPair) (F : ℂ → ℂ)
    (hF0 : F 0 = 0) (hF_off : ∀ x ∉ L.lattice, DifferentiableAt ℂ F x)
    (hF_lim : Tendsto F (𝓝[≠] (0 : ℂ)) (𝓝 0)) :
    DifferentiableAt ℂ F 0 := by
  have hcont : ContinuousAt F 0 := by
    rw [ContinuousAt, hF0, Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨δ, hδ, hδ_bd⟩ := Metric.nhdsWithin_basis_ball.tendsto_left_iff.mp hF_lim
      (Metric.ball 0 ε) (Metric.ball_mem_nhds 0 hε)
    refine Metric.eventually_nhds_iff.mpr ⟨δ, hδ, fun y hy ↦ ?_⟩
    by_cases hy0 : y = 0
    · subst hy0; simpa [hF0] using hε
    · exact hδ_bd ⟨hy, hy0⟩
  refine (Complex.analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt ?_
    hcont).differentiableAt
  filter_upwards [L.eventually_notMem_lattice 0] with w hw
  exact hF_off w hw

/-- **First Weierstrass–Halphen–Ramanujan PDE identity**: away from $\mathbb{Z}\tau + \mathbb{Z}$,
$\dot{\zeta}_1(\tau, z) + \zeta_1(\tau, z)\,\zeta_1'(\tau, z)
  = (2\pi i)^{-2} \cdot \frac{1}{2}\,\wp'_{\Lambda_\tau}(z)$. -/
theorem dotZeta1_add_zeta1_mul_deriv (τ : ℍ) {z : ℂ} (hz : z ∉ τ.periodPair.lattice) :
    τ.dotZeta1 z + τ.zeta1 z * deriv τ.zeta1 z =
      (2 * π * Complex.I) ^ (-2 : ℤ) * (1 / 2) * ℘'[τ.periodPair] z := by
  classical
  let L := τ.periodPair
  let G : ℂ → ℂ := fun w ↦
    τ.dotZeta1 w + τ.zeta1 w * deriv τ.zeta1 w -
      (2 * π * Complex.I) ^ (-2 : ℤ) * (1 / 2) * ℘'[L] w
  let F : ℂ → ℂ := fun w ↦ if w ∈ L.lattice then 0 else G w
  -- Step 1: Establish double periodicity of the extended difference `F` over `L.lattice`.
  have hF_one : Function.Periodic F 1 := fun w ↦ by
    have hmem : (1 : ℂ) ∈ L.lattice := τ.one_mem_lattice_periodPair
    by_cases hw : w ∈ L.lattice
    · simp [F, hw, L.lattice.add_mem hw hmem]
    · have hw1 : w + 1 ∉ L.lattice := fun h ↦ hw ((L.lattice.add_mem_iff_left hmem).mp h)
      have h℘' : ℘'[L] (w + 1) = ℘'[L] w := L.derivWeierstrassP_add_coe w ⟨1, hmem⟩
      simp [F, G, hw, hw1, dotZeta1_add_one, zeta1_add_one, deriv_zeta1_add_one, h℘']
  have hF_tau : Function.Periodic F τ := fun w ↦ by
    have hmem : (τ : ℂ) ∈ L.lattice := τ.coe_mem_lattice_periodPair
    by_cases hw : w ∈ L.lattice
    · simp [F, hw, L.lattice.add_mem hw hmem]
    · have hwτ : w + (τ : ℂ) ∉ L.lattice := fun h ↦ hw ((L.lattice.add_mem_iff_left hmem).mp h)
      have h℘' : ℘'[L] (w + (τ : ℂ)) = ℘'[L] w := L.derivWeierstrassP_add_coe w ⟨τ, hmem⟩
      simp only [F, hwτ, ↓reduceIte, hw, G]
      have hdz := dotZeta1_add_tau τ hw
      have hz1 := zeta1_add_tau τ w
      have hdz' := deriv_zeta1_add_tau τ w
      rw [hdz', h℘']
      linear_combination hdz + (deriv τ.zeta1 w) * hz1
  have hF_per : ∀ w ∈ L.lattice, Function.Periodic F w := fun w hw x ↦ by
    obtain ⟨m, n, rfl⟩ := PeriodPair.mem_lattice.mp hw
    simp only [L, periodPair_ω₁, periodPair_ω₂, mul_one]
    calc F (x + ((m : ℂ) * τ + n)) = F ((x + (n : ℂ)) + (m : ℂ) * τ) := by ring_nf
      _ = F (x + (n : ℂ)) := hF_tau.int_mul m _
      _ = F x := by simpa using hF_one.int_mul n x
  -- Step 2: Show `F` is holomorphic away from `L.lattice`.
  have hG_diff : ∀ x ∉ L.lattice, DifferentiableAt ℂ G x := fun x hx ↦ by
    have hd1 : DifferentiableAt ℂ τ.dotZeta1 x := (hasDerivAt_z_dotZeta1 τ hx).differentiableAt
    have hd2 : DifferentiableAt ℂ τ.zeta1 x := (hasDerivAt_zeta1 τ hx).differentiableAt
    have hd3 : DifferentiableAt ℂ (deriv τ.zeta1) x :=
      (hasDerivAt_deriv_zeta1 τ hx).differentiableAt
    have hd4 : DifferentiableAt ℂ ℘'[L] x := (hasDerivAt_derivWeierstrassP L hx).differentiableAt
    exact (hd1.add (hd2.mul hd3)).sub (hd4.const_mul _)
  have hF_off : ∀ x ∉ L.lattice, DifferentiableAt ℂ F x := fun x hx ↦ by
    refine (hG_diff x hx).congr_of_eventuallyEq ?_
    filter_upwards [L.isClosed_lattice.isOpen_compl.mem_nhds hx] with y hy
    simp [F, show y ∉ L.lattice from hy]
  -- Step 3: Cancel Laurent poles near `0` for removable singularity and apply Liouville.
  have hG_lim : Tendsto G (𝓝[≠] (0 : ℂ)) (𝓝 0) := by
    have hsum := (dotZeta1_pde_tail_tendsto_zero τ).add (tendsto_dotZeta1_nhdsWithin_zero τ)
    refine hsum.congr (fun w ↦ ?_) |>.trans (by simp)
    dsimp [G, L]
    ring
  have hF_lim : Tendsto F (𝓝[≠] (0 : ℂ)) (𝓝 0) := by
    refine hG_lim.congr' ?_
    filter_upwards [L.eventually_notMem_lattice 0] with w hw
    simp [F, hw]
  have hF_zero : DifferentiableAt ℂ F 0 :=
    differentiableAt_zero_of_punctured_tendsto_zero L F
      (by simp [F, L.lattice.zero_mem]) hF_off hF_lim
  have hF_diff : Differentiable ℂ F := L.differentiable_of_periodic hF_per hF_zero hF_off
  have hF_const : F z = F 0 :=
    hF_diff.apply_eq_apply_of_bounded
      (IsZLattice.isCompact_range_of_periodic L.lattice F hF_diff.continuous
        fun y w hw ↦ hF_per w hw y).isBounded z 0
  have hFz0 : F z = 0 := hF_const.trans (by simp [F, L.lattice.zero_mem])
  dsimp only [F] at hFz0
  rw [ite_eq_right hz] at hFz0
  dsimp only [G, L] at hFz0
  exact sub_eq_zero.mp hFz0

/-- **Second Weierstrass–Halphen–Ramanujan PDE identity**: away from
$\mathbb{Z}\tau + \mathbb{Z}$,
$\dot{\wp}(z, \tau) + \zeta_1(\tau, z)\,\wp'_{\Lambda_\tau}(z)
  = (2\pi i)^{-1}\bigl(2\,\wp_{\Lambda_\tau}(z)^2
    + (2\pi i)^2\,(E_2(\tau)/6)\,\wp_{\Lambda_\tau}(z) - g_2(\tau)/3\bigr)$. -/
theorem dotWeierstrassP_add_zeta1_mul_deriv (τ : ℍ) {z : ℂ} (hz : z ∉ τ.periodPair.lattice) :
    τ.dotWeierstrassP z + τ.zeta1 z * ℘'[τ.periodPair] z =
      (2 * π * Complex.I)⁻¹ * (2 * ℘[τ.periodPair] z ^ 2 +
        (2 * π * Complex.I) ^ 2 * (EisensteinSeries.E2 τ / 6) * ℘[τ.periodPair] z -
        τ.periodPair.g₂ / 3) := by
  have hev : (fun w ↦ τ.dotZeta1 w + τ.zeta1 w * deriv τ.zeta1 w) =ᶠ[𝓝 z]
      (fun w ↦ (2 * π * Complex.I) ^ (-2 : ℤ) * (1 / 2) * ℘'[τ.periodPair] w) := by
    filter_upwards [τ.periodPair.isClosed_lattice.isOpen_compl.mem_nhds hz] with w hw
    exact dotZeta1_add_zeta1_mul_deriv τ hw
  have hL := (hasDerivAt_z_dotZeta1 τ hz).add
    ((hasDerivAt_zeta1 τ hz).mul (hasDerivAt_deriv_zeta1 τ hz))
  have hR : HasDerivAt (fun w ↦ (2 * π * Complex.I) ^ (-2 : ℤ) * (1 / 2) * ℘'[τ.periodPair] w)
      ((2 * π * Complex.I) ^ (-2 : ℤ) * (1 / 2) * (6 * ℘[τ.periodPair] z ^ 2 -
        τ.periodPair.g₂ / 2)) z :=
    (hasDerivAt_derivWeierstrassP τ.periodPair hz).const_mul _
  have hderiv := (hL.congr_of_eventuallyEq hev.symm).unique hR
  rw [deriv_zeta1 τ hz] at hderiv
  have hη1 : τ.eta1 = -(2 * π * Complex.I) ^ 2 * EisensteinSeries.E2 τ / 12 := eta1_eq_E2 τ
  have hdη1 : τ.dotEta1 = 2 * π * Complex.I *
      (-(2 * π * Complex.I) ^ 2 / 144 * (EisensteinSeries.E2 τ ^ 2 - ModularForm.E₄ τ)) :=
    dotEta1_eq_ramanujan τ
  have hg2 : τ.periodPair.g₂ = (2 * π * Complex.I) ^ 4 / 12 * ModularForm.E₄ τ := by
    rw [g₂_periodPair, mul_pow, mul_pow, show Complex.I ^ 4 = 1 by
      rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, Complex.I_sq]; norm_num]
    ring
  have h_lhs : (2 * π * Complex.I) * (τ.dotWeierstrassP z + τ.zeta1 z * ℘'[τ.periodPair] z) =
      (2 * π * Complex.I) ^ 2 * ((2 * π * Complex.I)⁻¹ * (τ.dotWeierstrassP z + τ.dotEta1) +
        ((2 * π * Complex.I)⁻¹ * (℘[τ.periodPair] z + τ.eta1) *
          ((2 * π * Complex.I)⁻¹ * (℘[τ.periodPair] z + τ.eta1)) +
          τ.zeta1 z * ((2 * π * Complex.I)⁻¹ * ℘'[τ.periodPair] z))) -
      ((2 * π * Complex.I) * τ.dotEta1 + (℘[τ.periodPair] z + τ.eta1) ^ 2) := by
    field_simp [two_pi_I_ne_zero]; ring
  have h_rhs : (2 * π * Complex.I) ^ 2 * (((2 * π * Complex.I) ^ 2)⁻¹ * (1 / 2) *
        (6 * ℘[τ.periodPair] z ^ 2 - τ.periodPair.g₂ / 2)) -
      ((2 * π * Complex.I) * τ.dotEta1 + (℘[τ.periodPair] z + τ.eta1) ^ 2) =
      2 * ℘[τ.periodPair] z ^ 2 + (2 * π * Complex.I) ^ 2 *
        (EisensteinSeries.E2 τ / 6) * ℘[τ.periodPair] z - τ.periodPair.g₂ / 3 := by
    rw [hη1, hdη1, hg2]; field_simp [two_pi_I_ne_zero]; ring
  have h_mid : (2 * π * Complex.I) ^ 2 *
        ((2 * π * Complex.I)⁻¹ * (τ.dotWeierstrassP z + τ.dotEta1) +
        ((2 * π * Complex.I)⁻¹ * (℘[τ.periodPair] z + τ.eta1) *
          ((2 * π * Complex.I)⁻¹ * (℘[τ.periodPair] z + τ.eta1)) +
          τ.zeta1 z * ((2 * π * Complex.I)⁻¹ * ℘'[τ.periodPair] z))) -
      ((2 * π * Complex.I) * τ.dotEta1 + (℘[τ.periodPair] z + τ.eta1) ^ 2) =
      (2 * π * Complex.I) ^ 2 * (((2 * π * Complex.I) ^ 2)⁻¹ * (1 / 2) *
        (6 * ℘[τ.periodPair] z ^ 2 - τ.periodPair.g₂ / 2)) -
      ((2 * π * Complex.I) * τ.dotEta1 + (℘[τ.periodPair] z + τ.eta1) ^ 2) := by
    rw [hderiv, zpow_neg, zpow_ofNat]
  exact (eq_inv_mul_iff_mul_eq₀ two_pi_I_ne_zero).mpr ((h_lhs.trans h_mid).trans h_rhs)

/-- **Third Weierstrass–Halphen–Ramanujan PDE identity**: away from $\mathbb{Z}\tau + \mathbb{Z}$,
$\dot{\wp}'(z, \tau) + \zeta_1(\tau, z)\,\wp''_{\Lambda_\tau}(z)
  = (2\pi i)^{-1} \cdot 3\bigl(\wp_{\Lambda_\tau}(z)
    + (2\pi i)^2 E_2(\tau)/12\bigr)\,\wp'_{\Lambda_\tau}(z)$. -/
theorem dotDerivWeierstrassP_add_zeta1_mul_secondDeriv (τ : ℍ) {z : ℂ}
    (hz : z ∉ τ.periodPair.lattice) :
    τ.dotDerivWeierstrassP z + τ.zeta1 z * deriv ℘'[τ.periodPair] z =
      (2 * π * Complex.I)⁻¹ * 3 *
        (℘[τ.periodPair] z + (2 * π * Complex.I) ^ 2 * EisensteinSeries.E2 τ / 12) *
        ℘'[τ.periodPair] z := by
  have hev : (fun w ↦ τ.dotWeierstrassP w + τ.zeta1 w * ℘'[τ.periodPair] w) =ᶠ[𝓝 z]
      (fun w ↦ (2 * π * Complex.I)⁻¹ * (2 * ℘[τ.periodPair] w ^ 2 +
        (2 * π * Complex.I) ^ 2 * (EisensteinSeries.E2 τ / 6) * ℘[τ.periodPair] w -
        τ.periodPair.g₂ / 3)) := by
    filter_upwards [τ.periodPair.isClosed_lattice.isOpen_compl.mem_nhds hz] with w hw
    exact dotWeierstrassP_add_zeta1_mul_deriv τ hw
  have hL1 := hasDerivAt_z_dotWeierstrassP τ hz
  have hL2 := hasDerivAt_zeta1 τ hz
  have hL3 : HasDerivAt ℘'[τ.periodPair] (deriv ℘'[τ.periodPair] z) z :=
    (τ.periodPair.differentiableOn_derivWeierstrassP.differentiableAt
      (τ.periodPair.isClosed_lattice.isOpen_compl.mem_nhds hz)).hasDerivAt
  have h℘ := hasDerivAt_weierstrassP τ.periodPair hz
  have hR : HasDerivAt (fun w ↦ (2 * π * Complex.I)⁻¹ * (2 * ℘[τ.periodPair] w ^ 2 +
        (2 * π * Complex.I) ^ 2 * (EisensteinSeries.E2 τ / 6) * ℘[τ.periodPair] w -
        τ.periodPair.g₂ / 3))
      ((2 * π * Complex.I)⁻¹ * (2 * (2 * ℘[τ.periodPair] z * ℘'[τ.periodPair] z) +
        (2 * π * Complex.I) ^ 2 * (EisensteinSeries.E2 τ / 6) * ℘'[τ.periodPair] z)) z := by
    refine ((((h℘.pow 2).const_mul 2).add
      (h℘.const_mul ((2 * π * Complex.I) ^ 2 * (EisensteinSeries.E2 τ / 6)))).sub_const
      (τ.periodPair.g₂ / 3)).const_mul (2 * π * Complex.I)⁻¹ |>.congr_of_eventuallyEq
      (Eventually.of_forall fun w ↦ by simp) |>.congr_deriv (by simp)
  have hderiv := ((hL1.add (hL2.mul hL3)).congr_of_eventuallyEq hev.symm).unique hR
  rw [eta1_eq_E2] at hderiv
  linear_combination hderiv

/-- Explicit evaluation $E_2(i) = 3 / \pi$. -/
theorem E2_I_eq : EisensteinSeries.E2 UpperHalfPlane.I = 3 / π := by
  have hS := congrFun (EisensteinSeries.E2_slash_action ModularGroup.S) UpperHalfPlane.I
  have hSI : ModularGroup.S • UpperHalfPlane.I = UpperHalfPlane.I := by
    rw [UpperHalfPlane.modular_S_smul]
    ext; simp
  have hsl : (EisensteinSeries.E2 ∣[(2 : ℤ)] ModularGroup.S) UpperHalfPlane.I =
      -EisensteinSeries.E2 UpperHalfPlane.I := by
    rw [ModularForm.SL_slash_apply, hSI, ModularGroup.denom_S]
    simp [Complex.I_sq]
  rw [hsl, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, EisensteinSeries.D2_S,
    riemannZeta_two] at hS
  have hpi : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  simp only [coe_I] at hS
  field_simp [hpi] at hS ⊢
  linear_combination -hS / 2

/-- Separation $E_2(i)^2 \neq E_4(i)$ at $\tau = i$. -/
theorem E2_I_sq_ne_E4_I :
    EisensteinSeries.E2 UpperHalfPlane.I ^ 2 ≠ ModularForm.E₄ UpperHalfPlane.I := by
  have hE2_re : (EisensteinSeries.E2 UpperHalfPlane.I ^ 2).re < 1 := by
    rw [E2_I_eq]
    have hpi3 : (3 : ℝ) < π := Real.pi_gt_three
    have hsq : (9 : ℝ) / π ^ 2 < 1 := by
      rw [div_lt_one (sq_pos_of_pos Real.pi_pos)]
      nlinarith
    have hre : ((3 / (π : ℂ)) ^ 2).re = 9 / π ^ 2 := by
      rw [show (3 / (π : ℂ)) ^ 2 = (((9 / π ^ 2 : ℝ)) : ℂ) by push_cast; ring, Complex.ofReal_re]
    linarith
  have hE4 := EisensteinSeries.q_expansion_bernoulli (k := 4) (by norm_num) (by decide)
    UpperHalfPlane.I
  have hq : cexp (2 * π * Complex.I * (UpperHalfPlane.I : ℂ)) = (Real.exp (-2 * π) : ℂ) := by
    rw [coe_I, show 2 * (π : ℂ) * Complex.I * Complex.I = ((-2 * π : ℝ) : ℂ) by
      rw [mul_assoc, Complex.I_mul_I]; push_cast; ring, Complex.ofReal_exp]
  have hcoeff : ((2 * ((4 : ℕ) : ℂ)) / (bernoulli 4 : ℂ)) = (-240 : ℂ) := by
    rw [show bernoulli 4 = -1 / 30 by decide +kernel]
    norm_num
  have hE4_val : ModularForm.E₄ UpperHalfPlane.I =
      1 + 240 * ∑' n : ℕ+, (ArithmeticFunction.sigma 3 n : ℂ) *
        ((Real.exp (-2 * π) : ℂ) ^ (n : ℕ)) := by
    change ModularForm.E (by simp : 3 ≤ 4) UpperHalfPlane.I = _
    rw [hE4, hq, hcoeff]
    simp only [Nat.reduceSub, zpow_natCast, neg_mul, sub_neg_eq_add]
  have hsum : Summable fun n : ℕ+ ↦
      (ArithmeticFunction.sigma 3 n : ℂ) * ((Real.exp (-2 * π) : ℂ) ^ (n : ℕ)) := by
    have hs0 := EisensteinSeries.summable_sigma_mul_cexp_pow (k := 4) (by norm_num) UpperHalfPlane.I
    rw [show (4 - 1 : ℕ) = 3 by rfl] at hs0
    have hs1 : Summable fun m : ℕ ↦ (ArithmeticFunction.sigma 3 (m + 1) : ℂ) *
        cexp (2 * π * Complex.I * (UpperHalfPlane.I : ℂ)) ^ (m + 1) :=
      (summable_nat_add_iff 1).mpr hs0
    rw [← (Equiv.pnatEquivNat.symm).summable_iff]
    refine hs1.congr fun m ↦ ?_
    rw [hq]
    simp [Equiv.pnatEquivNat]
  have hE4_re : 1 ≤ (ModularForm.E₄ UpperHalfPlane.I).re := by
    rw [hE4_val, Complex.add_re, Complex.one_re, Complex.mul_re]
    simp only [Complex.re_ofNat, Complex.im_ofNat, zero_mul, sub_zero]
    have hre_tsum : (∑' n : ℕ+, (ArithmeticFunction.sigma 3 n : ℂ) *
          ((Real.exp (-2 * π) : ℂ) ^ (n : ℕ))).re =
        ∑' n : ℕ+, ((ArithmeticFunction.sigma 3 n : ℝ) * (Real.exp (-2 * π)) ^ (n : ℕ)) := by
      rw [Complex.re_tsum hsum]
      refine tsum_congr fun n ↦ ?_
      have hpow : ((Real.exp (-2 * π) : ℂ) ^ (n : ℕ)) =
          (((Real.exp (-2 * π) ^ (n : ℕ) : ℝ)) : ℂ) := by
        push_cast; rfl
      rw [hpow, ← Complex.ofReal_natCast, ← Complex.ofReal_mul, Complex.ofReal_re]
    rw [hre_tsum]
    have hnn : 0 ≤ ∑' n : ℕ+, ((ArithmeticFunction.sigma 3 n : ℝ) *
        (Real.exp (-2 * π)) ^ (n : ℕ)) :=
      tsum_nonneg fun n ↦ mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (Real.exp_pos _).le _)
    linarith
  intro h
  rw [h] at hE2_re
  linarith

/-- Concrete nonvanishing witness at $\tau = i$: $\dot{\eta}_1(i) \neq 0$. -/
theorem dotEta1_I_ne_zero : UpperHalfPlane.I.dotEta1 ≠ 0 := by
  rw [dotEta1_eq_ramanujan]
  have h2 : (-(2 * (π : ℂ) * Complex.I) ^ 2 / 144) ≠ 0 := by
    apply div_ne_zero (neg_ne_zero.mpr (pow_ne_zero 2 two_pi_I_ne_zero))
    norm_num
  exact mul_ne_zero two_pi_I_ne_zero (mul_ne_zero h2 (sub_ne_zero.mpr E2_I_sq_ne_E4_I))

end UpperHalfPlane

end
