/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.PDE.CoulombEigenfunction.NearLinearEstimate
public import PaperLib.Analysis.PDE.CoulombEigenfunction.NearPotentialEstimate
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Single-Particle Difference-Quotient Bootstrap Step

Provides the uniform difference-quotient bound (`bootstrap_dq_unif_bound`) and Cauchy
oscillation estimate (`bootstrap_dq_cauchy_bound`) for the inductive $C^{m+1}$ single-particle
derivative bootstrap step in multi-center Coulomb eigenfunctions.

## Main declarations

* `dqSingle`: coordinate difference quotient of `singleDeriv ψ' i m`.
* `dqSingle_def`: unfolding identity for `dqSingle`.
* `bootstrap_dq_unif_bound`: uniform $M r_0^{-m} e^{-\kappa\|z\|}$ bound on `dqSingle` via
  absorption of the near-Coulomb terms.
* `bootstrap_dq_cauchy_bound`: $O(\varepsilon^{1/2})$ Cauchy modulus bound on `dqSingle` via
  scale-doubling contraction.
-/

public section
noncomputable section

namespace PaperLib.Analysis.PDE.CoulombEigenfunction

open _root_.CoulombEigenfunction
open Filter InnerProductSpace MeasureTheory Metric Real Set Topology
open scoped ContDiff Convolution ENNReal NNReal RealInnerProductSpace

section DerivativeBootstrapStep

/-- Coordinate difference quotient of `singleDeriv ψ' i m` in direction `a` with step `s`. -/
def dqSingle {N : ℕ} (ψ' : Config N → ℂ) (i : Fin N) (m : ℕ)
    (x : Config N) (a : Fin 3) (s : ℝ) :
    ContinuousMultilinearMap ℝ (fun _ : Fin m ↦ EuclideanSpace ℝ (Fin 3)) ℂ :=
  s⁻¹ • (singleDeriv ψ' i m (x + s • particleEmbed i (EuclideanSpace.single a 1)) -
    singleDeriv ψ' i m x)

/-- Unfolding identity for `dqSingle`. -/
theorem dqSingle_def {N : ℕ} (ψ' : Config N → ℂ) (i : Fin N) (m : ℕ)
    (x : Config N) (a : Fin 3) (s : ℝ) :
    dqSingle ψ' i m x a s =
      s⁻¹ • (singleDeriv ψ' i m (x + s • particleEmbed i (EuclideanSpace.single a 1)) -
        singleDeriv ψ' i m x) := by
  rfl

private lemma dqSingle_shift_eq {N : ℕ} (ψ' : Config N → ℂ) (i : Fin N) (m : ℕ)
    (y : Config N) (a : Fin 3) (s : ℝ) :
    s⁻¹ • (iteratedFDeriv ℝ m (fun v ↦ ψ' (y + particleEmbed i v))
        (s • EuclideanSpace.single a 1) -
      iteratedFDeriv ℝ m (fun v ↦ ψ' (y + particleEmbed i v)) 0) =
      dqSingle ψ' i m y a s := by
  dsimp only [dqSingle]
  rw [← particleEmbed_smul, singleDeriv_add_particleEmbed, singleDeriv_def]

private lemma exp_neg_sub_le {E : Type*} [NormedAddCommGroup E]
    {κ : ℝ} (hκ : 0 ≤ κ) {z w : E} (hw : ‖w‖ ≤ 1) :
    Real.exp (-κ * ‖z - w‖) ≤ Real.exp κ * Real.exp (-κ * ‖z‖) := by
  have htri :
      Real.exp (-κ * ‖z - w‖) ≤ Real.exp (-κ * ‖z‖) * Real.exp (κ * ‖w‖) := by
    rw [← Real.exp_add]; refine Real.exp_le_exp.mpr ?_
    have := norm_add_le w (z - w); rw [add_sub_cancel] at this; nlinarith
  exact htri.trans (by
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by nlinarith)) (Real.exp_pos _).le)

private lemma exp_neg_add_le {E : Type*} [NormedAddCommGroup E]
    {κ : ℝ} (hκ : 0 ≤ κ) {z w : E} (hw : ‖w‖ ≤ 1) :
    Real.exp (-κ * ‖z + w‖) ≤ Real.exp κ * Real.exp (-κ * ‖z‖) := by
  simpa [sub_neg_eq_add] using exp_neg_sub_le hκ (z := z) (w := -w) (by simpa using hw)

private lemma inv_rDist_pow_le {N M : ℕ} (R : Fin M → EuclideanSpace ℝ (Fin 3)) (i : Fin N)
    {r₀ : ℝ} (hr₀ : 0 < r₀) {y : Config N} (hy : r₀ / 2 < rDist R i y) (m : ℕ) :
    (rDist R i y)⁻¹ ^ m ≤ 2 ^ m * r₀⁻¹ ^ m := by
  rw [← mul_pow]; refine pow_le_pow_left₀ (inv_nonneg.mpr (rDist_nonneg R i _)) ?_ m
  rw [show (2 : ℝ) * r₀⁻¹ = (r₀ / 2)⁻¹ by rw [inv_div]; ring]
  exact inv_anti₀ (by positivity) hy.le

private lemma le_mul_inv_pow_exp_of_mul_le {r κ normz lhs rhs : ℝ} (hr : 0 < r) (m : ℕ)
    (h : r ^ m * Real.exp (κ * normz) * lhs ≤ rhs) :
    lhs ≤ rhs * r⁻¹ ^ m * Real.exp (-κ * normz) := by
  have hp : r⁻¹ ^ m * r ^ m = 1 := by rw [← mul_pow, inv_mul_cancel₀ hr.ne', one_pow]
  have he : Real.exp (-κ * normz) * Real.exp (κ * normz) = 1 := by
    rw [← Real.exp_add, show -κ * normz + κ * normz = 0 by ring, Real.exp_zero]
  calc lhs = lhs * (r⁻¹ ^ m * r ^ m) * (Real.exp (-κ * normz) * Real.exp (κ * normz)) := by
        rw [hp, he, mul_one, mul_one]
    _ = (r ^ m * Real.exp (κ * normz) * lhs) * r⁻¹ ^ m * Real.exp (-κ * normz) := by ring
    _ ≤ rhs * r⁻¹ ^ m * Real.exp (-κ * normz) := by gcongr

private lemma mul_pow_exp_le_of_le {r κ normz lhs rhs : ℝ} (hr : 0 < r) (m : ℕ)
    (h : lhs ≤ rhs * r⁻¹ ^ m * Real.exp (-κ * normz)) :
    r ^ m * Real.exp (κ * normz) * lhs ≤ rhs := by
  have hp : r ^ m * r⁻¹ ^ m = 1 := by rw [← mul_pow, mul_inv_cancel₀ hr.ne', one_pow]
  have he : Real.exp (κ * normz) * Real.exp (-κ * normz) = 1 := by
    rw [← Real.exp_add, show κ * normz + -κ * normz = 0 by ring, Real.exp_zero]
  calc r ^ m * Real.exp (κ * normz) * lhs
      ≤ r ^ m * Real.exp (κ * normz) * (rhs * r⁻¹ ^ m * Real.exp (-κ * normz)) := by gcongr
    _ = rhs * (r ^ m * r⁻¹ ^ m) * (Real.exp (κ * normz) * Real.exp (-κ * normz)) := by ring
    _ = rhs := by rw [hp, he, mul_one, mul_one]

private noncomputable def gFarTerm {N M : ℕ}
    (R : Fin M → EuclideanSpace ℝ (Fin 3)) (Z : Fin M → ℝ)
    (E lam δ : ℝ) (ψ' : Config N → ℂ) (z y : Config N) : ℂ :=
  ((lam ^ 2 + E : ℝ) : ℂ) * ((1 - radialCutoff (16 * δ) (z - y)) • (ψ' y - ψ' z)) -
    ((coulombPotential R Z y : ℝ) : ℂ) * ψ' y

private noncomputable def fFarTerm {N M : ℕ}
    (R : Fin M → EuclideanSpace ℝ (Fin 3)) (Z : Fin M → ℝ)
    (i : Fin N) (E lam δ : ℝ) (ψ' : Config N → ℂ) (z : Config N)
    (u : EuclideanSpace ℝ (Fin 3)) : ℂ :=
  ∫ y, farYukawaKernel lam (4 * δ) (z + particleEmbed i u - y) • gFarTerm R Z E lam δ ψ' z y

private lemma bootstrap_split_dq {N M : ℕ}
    (R : Fin M → EuclideanSpace ℝ (Fin 3)) (Z : Fin M → ℝ) (i : Fin N)
    {E κ M₀ : ℝ} (hκ : 0 < κ) (hM₀ : 0 ≤ M₀)
    {ψ' : Config N → ℂ} (hcont : Continuous ψ')
    (hdec : ∀ y, ‖ψ' y‖ ≤ M₀ * Real.exp (-κ * ‖y‖))
    (hres : ∀ lam > 0, ∀ x : Config N, ψ' x = yukawaConv lam
      (fun y ↦ ((lam ^ 2 + E - coulombPotential R Z y : ℝ) : ℂ) * ψ' y) x)
    (m : ℕ) {Λ : ℝ} (hΛ : 0 < Λ) {z : Config N} (hz : 0 < rDist R i z)
    (hF_far :
      let r₀ := rDist R i z; let δ := r₀ / 128
      let lam := 128 * Λ / r₀; let ρ := r₀ / 2048
      ContDiffOn ℝ m (fFarTerm R Z i E lam δ ψ' z) (ball 0 ρ))
    (hT_lin :
      let r₀ := rDist R i z; let δ := r₀ / 128
      let lam := 128 * Λ / r₀; let ρ := r₀ / 2048
      let g_lin : Config N → ℂ := fun y ↦ radialCutoff (16 * δ) (z - y) • (ψ' y - ψ' z)
      ContDiffOn ℝ m (fun u ↦ ((lam ^ 2 + E : ℝ) : ℂ) *
        ∫ w, yukawaKernel lam w • g_lin (z - w + particleEmbed i u)) (ball 0 ρ))
    (hT_Vi :
      let r₀ := rDist R i z; let δ := r₀ / 128
      let lam := 128 * Λ / r₀; let ρ := r₀ / 2048
      let g_Vi : Config N → ℂ := fun y ↦
        radialCutoff (16 * δ) (z - y) • (((particlePotential R Z i y : ℝ) : ℂ) * ψ' y)
      ContDiffOn ℝ m
        (fun u ↦ ∫ w, nearYukawaKernel lam (4 * δ) w • g_Vi (z - w + particleEmbed i u))
        (ball 0 ρ))
    (hT_Vhat :
      let r₀ := rDist R i z; let δ := r₀ / 128
      let lam := 128 * Λ / r₀; let ρ := r₀ / 2048
      ContDiffOn ℝ m (fun u ↦ ∫ w, nearYukawaKernel lam (4 * δ) w •
        (((coulombPotentialWithout R Z i (z - w) : ℝ) : ℂ) *
          ψ' (z - w + particleEmbed i u))) (ball 0 ρ)) :
    let r₀ := rDist R i z; let δ := r₀ / 128
    let lam := 128 * Λ / r₀; let ρ := r₀ / 2048
    let F_far : EuclideanSpace ℝ (Fin 3) → ℂ := fFarTerm R Z i E lam δ ψ' z
    let g_lin : Config N → ℂ := fun y ↦ radialCutoff (16 * δ) (z - y) • (ψ' y - ψ' z)
    let T_lin : EuclideanSpace ℝ (Fin 3) → ℂ := fun u ↦
      ((lam ^ 2 + E : ℝ) : ℂ) * ∫ w, yukawaKernel lam w • g_lin (z - w + particleEmbed i u)
    let g_Vi : Config N → ℂ := fun y ↦
      radialCutoff (16 * δ) (z - y) • (((particlePotential R Z i y : ℝ) : ℂ) * ψ' y)
    let T_Vi : EuclideanSpace ℝ (Fin 3) → ℂ := fun u ↦
      ∫ w, nearYukawaKernel lam (4 * δ) w • g_Vi (z - w + particleEmbed i u)
    let T_Vhat : EuclideanSpace ℝ (Fin 3) → ℂ := fun u ↦
      ∫ w, nearYukawaKernel lam (4 * δ) w •
        (((coulombPotentialWithout R Z i (z - w) : ℝ) : ℂ) * ψ' (z - w + particleEmbed i u))
    ∀ (a : Fin 3) {s : ℝ}, s ≠ 0 → |s| < ρ →
      dqSingle ψ' i m z a s =
        s⁻¹ • (iteratedFDeriv ℝ m F_far (s • EuclideanSpace.single a 1) -
            iteratedFDeriv ℝ m F_far 0) +
          s⁻¹ • (iteratedFDeriv ℝ m T_lin (s • EuclideanSpace.single a 1) -
            iteratedFDeriv ℝ m T_lin 0) -
          s⁻¹ • (iteratedFDeriv ℝ m T_Vi (s • EuclideanSpace.single a 1) -
            iteratedFDeriv ℝ m T_Vi 0) -
          s⁻¹ • (iteratedFDeriv ℝ m T_Vhat (s • EuclideanSpace.single a 1) -
            iteratedFDeriv ℝ m T_Vhat 0) := by
  extract_lets r₀ δ lam ρ F_far g_lin T_lin g_Vi T_Vi T_Vhat
  have hlam : 0 < lam := by positivity
  have hρ : 0 < ρ := by positivity
  let F_c : EuclideanSpace ℝ (Fin 3) → ℂ := fun _ ↦
    ((lam ^ 2)⁻¹ : ℝ) • (((lam ^ 2 + E : ℝ) : ℂ) * ψ' z)
  have hit_eq : ∀ u ∈ ball 0 ρ,
      iteratedFDeriv ℝ m (fun v ↦ ψ' (z + particleEmbed i v)) u =
        iteratedFDeriv ℝ m F_c u + iteratedFDeriv ℝ m F_far u +
        iteratedFDeriv ℝ m T_lin u - iteratedFDeriv ℝ m T_Vi u -
        iteratedFDeriv ℝ m T_Vhat u := fun u hu ↦ by
    have hev : EventuallyEq (𝓝 u) (fun v ↦ ψ' (z + particleEmbed i v))
        (fun v ↦ F_c v + F_far v + T_lin v - T_Vi v - T_Vhat v) :=
      Filter.eventuallyEq_of_mem (isOpen_ball.mem_nhds hu) fun v hv ↦
        coulomb_near_far_decomp R Z i hκ.le hM₀ hcont hdec hres hz hlam hv
    have hcd1 : ContDiffAt ℝ m F_c u := contDiffAt_const
    have hcd2 : ContDiffAt ℝ m F_far u := hF_far.contDiffAt (isOpen_ball.mem_nhds hu)
    have hcd3 : ContDiffAt ℝ m T_lin u := hT_lin.contDiffAt (isOpen_ball.mem_nhds hu)
    have hcd4 : ContDiffAt ℝ m T_Vi u := hT_Vi.contDiffAt (isOpen_ball.mem_nhds hu)
    have hcd5 : ContDiffAt ℝ m T_Vhat u := hT_Vhat.contDiffAt (isOpen_ball.mem_nhds hu)
    have hit_hev : iteratedFDeriv ℝ m (fun v ↦ ψ' (z + particleEmbed i v)) u =
        iteratedFDeriv ℝ m (fun v ↦ F_c v + F_far v + T_lin v - T_Vi v - T_Vhat v) u :=
      (hev.iteratedFDeriv ℝ m).eq_of_nhds
    have h5 : iteratedFDeriv ℝ m (fun v ↦ F_c v + F_far v + T_lin v - T_Vi v - T_Vhat v) u =
        iteratedFDeriv ℝ m (fun v ↦ F_c v + F_far v + T_lin v - T_Vi v) u -
          iteratedFDeriv ℝ m T_Vhat u :=
      iteratedFDeriv_sub_apply (((hcd1.add hcd2).add hcd3).sub hcd4) hcd5
    have h4 : iteratedFDeriv ℝ m (fun v ↦ F_c v + F_far v + T_lin v - T_Vi v) u =
        iteratedFDeriv ℝ m (fun v ↦ F_c v + F_far v + T_lin v) u -
          iteratedFDeriv ℝ m T_Vi u :=
      iteratedFDeriv_sub_apply ((hcd1.add hcd2).add hcd3) hcd4
    have h3 : iteratedFDeriv ℝ m (fun v ↦ F_c v + F_far v + T_lin v) u =
        iteratedFDeriv ℝ m (fun v ↦ F_c v + F_far v) u +
          iteratedFDeriv ℝ m T_lin u :=
      iteratedFDeriv_add_apply (hcd1.add hcd2) hcd3
    have h2 : iteratedFDeriv ℝ m (fun v ↦ F_c v + F_far v) u =
        iteratedFDeriv ℝ m F_c u + iteratedFDeriv ℝ m F_far u :=
      iteratedFDeriv_add_apply hcd1 hcd2
    rw [hit_hev, h5, h4, h3, h2]
  intro a s hs0 hs
  have h0 : (0 : EuclideanSpace ℝ (Fin 3)) ∈ ball 0 ρ := mem_ball_self hρ
  have hs_mem : s • EuclideanSpace.single a (1 : ℝ) ∈ ball 0 ρ := by
    rw [mem_ball_zero_iff, norm_smul, Real.norm_eq_abs, norm_euclideanSingle a, mul_one]; exact hs
  have hFc0 : iteratedFDeriv ℝ m F_c (s • EuclideanSpace.single a 1) -
      iteratedFDeriv ℝ m F_c 0 = 0 := by
    by_cases hm0 : m = 0
    · subst hm0; ext w; simp [F_c, iteratedFDeriv_zero_apply]
    · simp [F_c, iteratedFDeriv_const_of_ne hm0]
  rw [← dqSingle_shift_eq ψ' i m z a s, hit_eq _ hs_mem, hit_eq 0 h0]
  have hsub :
      (iteratedFDeriv ℝ m F_c (s • EuclideanSpace.single a 1) +
        iteratedFDeriv ℝ m F_far (s • EuclideanSpace.single a 1) +
        iteratedFDeriv ℝ m T_lin (s • EuclideanSpace.single a 1) -
        iteratedFDeriv ℝ m T_Vi (s • EuclideanSpace.single a 1) -
        iteratedFDeriv ℝ m T_Vhat (s • EuclideanSpace.single a 1)) -
      (iteratedFDeriv ℝ m F_c 0 + iteratedFDeriv ℝ m F_far 0 +
        iteratedFDeriv ℝ m T_lin 0 - iteratedFDeriv ℝ m T_Vi 0 -
        iteratedFDeriv ℝ m T_Vhat 0) =
      (iteratedFDeriv ℝ m F_far (s • EuclideanSpace.single a 1) -
          iteratedFDeriv ℝ m F_far 0) +
        (iteratedFDeriv ℝ m T_lin (s • EuclideanSpace.single a 1) -
          iteratedFDeriv ℝ m T_lin 0) -
        (iteratedFDeriv ℝ m T_Vi (s • EuclideanSpace.single a 1) -
          iteratedFDeriv ℝ m T_Vi 0) -
        (iteratedFDeriv ℝ m T_Vhat (s • EuclideanSpace.single a 1) -
          iteratedFDeriv ℝ m T_Vhat 0) := by
    calc _ = (iteratedFDeriv ℝ m F_c (s • EuclideanSpace.single a 1) -
                iteratedFDeriv ℝ m F_c 0) +
            ((iteratedFDeriv ℝ m F_far (s • EuclideanSpace.single a 1) -
                iteratedFDeriv ℝ m F_far 0) +
              (iteratedFDeriv ℝ m T_lin (s • EuclideanSpace.single a 1) -
                iteratedFDeriv ℝ m T_lin 0) -
              (iteratedFDeriv ℝ m T_Vi (s • EuclideanSpace.single a 1) -
                iteratedFDeriv ℝ m T_Vi 0) -
              (iteratedFDeriv ℝ m T_Vhat (s • EuclideanSpace.single a 1) -
                iteratedFDeriv ℝ m T_Vhat 0)) := by abel
      _ = _ := by rw [hFc0, zero_add]
  rw [hsub, smul_sub, smul_sub, smul_add]

private lemma bootstrap_M_shift_le {N M : ℕ}
    (R : Fin M → EuclideanSpace ℝ (Fin 3)) (i : Fin N)
    {κ C_kato : ℝ} (hκ : 0 < κ) (hCk : 0 ≤ C_kato) {ψ' : Config N → ℂ}
    (hLip : ∀ x y, ‖x - y‖ ≤ 1 →
      ‖ψ' x - ψ' y‖ ≤ C_kato * Real.exp (-κ * ‖x‖) * ‖x - y‖)
    {m : ℕ} {B : ℕ → ℝ} (hIH : SingleParticleBound R i κ ψ' m B)
    {M_val : ℝ} (hM_nn : 0 ≤ M_val)
    {z w : Config N} (hz : 0 < rDist R i z) (hw : ‖w‖ < 4 * (rDist R i z / 128))
    (a : Fin 3) {s : ℝ} (hs0 : s ≠ 0) (hs_hi : |s| ≤ rDist R i z / 4096)
    (hM_mem : ∀ {z' : Config N}, 0 < rDist R i z' → ∀ (a' : Fin 3),
      |s| ≤ rDist R i z' / 4096 →
      ‖dqSingle ψ' i m z' a' s‖ ≤ M_val * (rDist R i z')⁻¹ ^ m * Real.exp (-κ * ‖z'‖)) :
    ‖s⁻¹ • (iteratedFDeriv ℝ m (fun v ↦ ψ' (z - w + particleEmbed i v))
        (s • EuclideanSpace.single a 1) -
      iteratedFDeriv ℝ m (fun v ↦ ψ' (z - w + particleEmbed i v)) 0)‖ ≤
      ((2 * 8192 * B m * 2 ^ (m - 1) * Real.exp κ + C_kato * Real.exp κ) +
        (2 ^ m * Real.exp κ) * M_val) * (rDist R i z)⁻¹ ^ m * Real.exp (-κ * ‖z‖) := by
  set r₀ := rDist R i z
  set K_tail : ℝ := 2 * 8192 * B m * 2 ^ (m - 1) * Real.exp κ + C_kato * Real.exp κ
  set c_sh : ℝ := 2 ^ m * Real.exp κ
  have hBm_pos : 0 < B m := (hIH.2 m le_rfl).1
  have hc_sh_pos : 0 < c_sh := by positivity
  have hw' : ‖w‖ < 17 * (r₀ / 128) := by linarith
  have hgeom := rDist_shift_gt_half R i hz hw'
    (mem_ball_self (by positivity : 0 < r₀ / 2048) :
      (0 : EuclideanSpace ℝ (Fin 3)) ∈ ball 0 (r₀ / 2048))
  have hrzw : r₀ / 2 < rDist R i (z - w) := hgeom.2.1
  have hrzw_pos : 0 < rDist R i (z - w) := lt_trans (by positivity) hrzw
  have hexp_zw : Real.exp (-κ * ‖z - w‖) ≤ Real.exp κ * Real.exp (-κ * ‖z‖) :=
    exp_neg_sub_le hκ.le (by linarith [rDist_le_one R i z])
  rw [dqSingle_shift_eq]
  by_cases hm0 : m = 0
  · subst hm0
    have hs1 :
        ‖(z - w) - (z - w + s • particleEmbed i (EuclideanSpace.single a 1))‖ ≤ 1 := by
      rw [sub_add_cancel_left, norm_neg, norm_smul, Real.norm_eq_abs, norm_particleEmbed,
        norm_euclideanSingle a, mul_one]; linarith [rDist_le_one R i z]
    have hlip := hLip (z - w) (z - w + s • particleEmbed i (EuclideanSpace.single a 1)) hs1
    rw [sub_add_cancel_left, norm_neg, norm_smul, Real.norm_eq_abs, norm_particleEmbed,
      norm_euclideanSingle a, mul_one, norm_sub_rev] at hlip
    have h0_eq : ‖dqSingle ψ' i 0 (z - w) a s‖ =
        |s|⁻¹ *
          ‖ψ' (z - w + s • particleEmbed i (EuclideanSpace.single a 1)) - ψ' (z - w)‖ := by
      dsimp only [dqSingle]; rw [norm_smul, Real.norm_eq_abs, abs_inv]
      congr 1; simp only [singleDeriv_def]
      refine le_antisymm ?_ ?_
      · refine ContinuousMultilinearMap.opNorm_le_bound (norm_nonneg _) fun v ↦ ?_
        simp [iteratedFDeriv_zero_apply]
      · simpa [iteratedFDeriv_zero_apply] using
          (iteratedFDeriv ℝ 0 (fun v ↦ ψ' (z - w +
              s • particleEmbed i (EuclideanSpace.single a 1) + particleEmbed i v)) 0 -
            iteratedFDeriv ℝ 0
              (fun v ↦ ψ' (z - w + particleEmbed i v)) 0).le_opNorm Fin.elim0
    rw [h0_eq]
    calc |s|⁻¹ *
          ‖ψ' (z - w + s • particleEmbed i (EuclideanSpace.single a 1)) - ψ' (z - w)‖
        ≤ |s|⁻¹ * (C_kato * Real.exp (-κ * ‖z - w‖) * |s|) :=
          mul_le_mul_of_nonneg_left hlip (by positivity)
      _ = C_kato * Real.exp (-κ * ‖z - w‖) := by
          rw [mul_comm _ |s|, ← mul_assoc, inv_mul_cancel₀ (abs_pos.mpr hs0).ne', one_mul]
      _ ≤ C_kato * (Real.exp κ * Real.exp (-κ * ‖z‖)) := by gcongr
      _ ≤ (K_tail + c_sh * M_val) * r₀⁻¹ ^ 0 * Real.exp (-κ * ‖z‖) := by
          simp only [pow_zero, mul_one]
          have h1 : C_kato * Real.exp κ ≤ K_tail + c_sh * M_val := by
            dsimp [K_tail]
            have h2 : 0 ≤ 2 * 8192 * B 0 * 2 ^ (0 : ℕ) * Real.exp κ := by positivity
            have h3 : 0 ≤ c_sh * M_val := mul_nonneg hc_sh_pos.le hM_nn
            linarith only [h2, h3]
          nlinarith [Real.exp_pos (-κ * ‖z‖)]
  · by_cases hbig : r₀ / 8192 ≤ |s|
    · have hs_rho :
          s • EuclideanSpace.single a (1 : ℝ) ∈
            ball (0 : EuclideanSpace ℝ (Fin 3)) (r₀ / 2048) := by
        rw [mem_ball_zero_iff, norm_smul, Real.norm_eq_abs, norm_euclideanSingle a, mul_one]
        linarith
      obtain ⟨_, hbd_ψ⟩ := psi_shift_bound_of_ih R i hκ hIH hz hw'
      have h1 := hbd_ψ m le_rfl (s • EuclideanSpace.single a 1) hs_rho
      have h2 := hbd_ψ m le_rfl 0 (mem_ball_self (by positivity))
      rw [← dqSingle_shift_eq ψ' i m (z - w) a s, norm_smul, Real.norm_eq_abs, abs_inv]
      have hs_inv : |s|⁻¹ ≤ 8192 * r₀⁻¹ := by
        rw [show (8192 : ℝ) * r₀⁻¹ = (r₀ / 8192)⁻¹ by rw [inv_div]; ring]
        exact inv_anti₀ (by positivity) hbig
      have hpow : r₀⁻¹ * r₀⁻¹ ^ (m - 1) = r₀⁻¹ ^ m := by
        obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm0
        simp only [Nat.succ_sub_one, pow_succ']
      calc |s|⁻¹ *
            ‖iteratedFDeriv ℝ m (fun v ↦ ψ' (z - w + particleEmbed i v))
                (s • EuclideanSpace.single a 1) -
              iteratedFDeriv ℝ m (fun v ↦ ψ' (z - w + particleEmbed i v)) 0‖
          ≤ (8192 * r₀⁻¹) * (2 * (B m * 2 ^ (m - 1) * Real.exp κ * r₀⁻¹ ^ (m - 1) *
              Real.exp (-κ * ‖z‖))) :=
            mul_le_mul hs_inv ((norm_sub_le _ _).trans ((add_le_add h1 h2).trans_eq (by ring)))
              (norm_nonneg _) (by positivity)
        _ = (2 * 8192 * B m * 2 ^ (m - 1) * Real.exp κ) * (r₀⁻¹ * r₀⁻¹ ^ (m - 1)) *
              Real.exp (-κ * ‖z‖) := by ring
        _ ≤ (K_tail + c_sh * M_val) * r₀⁻¹ ^ m * Real.exp (-κ * ‖z‖) := by
            rw [hpow]
            have hle : 2 * 8192 * B m * 2 ^ (m - 1) * Real.exp κ ≤ K_tail + c_sh * M_val := by
              dsimp [K_tail]
              have h2 : 0 ≤ C_kato * Real.exp κ := by positivity
              have h3 : 0 ≤ c_sh * M_val := mul_nonneg hc_sh_pos.le hM_nn
              linarith only [h2, h3]
            gcongr
    · push Not at hbig
      have hs_zw : |s| ≤ rDist R i (z - w) / 4096 := by linarith
      have hbd := hM_mem hrzw_pos a hs_zw
      have hinv := inv_rDist_pow_le R i hz hrzw m
      calc ‖dqSingle ψ' i m (z - w) a s‖
          ≤ M_val * (rDist R i (z - w))⁻¹ ^ m * Real.exp (-κ * ‖z - w‖) := hbd
        _ ≤ M_val * (2 ^ m * r₀⁻¹ ^ m) *
              (Real.exp κ * Real.exp (-κ * ‖z‖)) := by gcongr
        _ = (c_sh * M_val) * r₀⁻¹ ^ m * Real.exp (-κ * ‖z‖) := by dsimp [c_sh]; ring
        _ ≤ (K_tail + c_sh * M_val) * r₀⁻¹ ^ m * Real.exp (-κ * ‖z‖) := by
            have h1 : c_sh * M_val ≤ K_tail + c_sh * M_val := by
              have : 0 ≤ K_tail := by positivity
              linarith only [this]
            gcongr

/-- Uniform bound `M_unif * r₀⁻¹ ^ m * exp (-κ * ‖z‖)` on `dqSingle ψ' i m z a s` for all
non-zero steps `|s| ≤ r₀ / 4096` and all collision-free configurations `z`. -/
lemma bootstrap_dq_unif_bound {N M : ℕ}
    (R : Fin M → EuclideanSpace ℝ (Fin 3)) (Z : Fin M → ℝ) (i : Fin N)
    {E κ C_kato M₀ : ℝ} (hκ : 0 < κ) (hCk : 0 ≤ C_kato) (hM₀ : 0 ≤ M₀)
    {ψ' : Config N → ℂ} (hcont : Continuous ψ')
    (hdec : ∀ y, ‖ψ' y‖ ≤ M₀ * Real.exp (-κ * ‖y‖))
    (hLip : ∀ x y, ‖x - y‖ ≤ 1 →
      ‖ψ' x - ψ' y‖ ≤ C_kato * Real.exp (-κ * ‖x‖) * ‖x - y‖)
    (hres : ∀ lam > 0, ∀ x : Config N, ψ' x = yukawaConv lam
      (fun y ↦ ((lam ^ 2 + E - coulombPotential R Z y : ℝ) : ℂ) * ψ' y) x)
    {m : ℕ} {B : ℕ → ℝ} (hIH : SingleParticleBound R i κ ψ' m B)
    {Λ : ℝ} (hΛ_far : max (8 * κ + |E| + 1) 1 ≤ Λ)
    {C_far : ℝ} (hCfar_nn : 0 ≤ C_far)
    (hFar : ∀ z : Config N, 0 < rDist R i z →
      let r₀ := rDist R i z; let δ := r₀ / 128
      let lam := 128 * Λ / r₀; let ρ := r₀ / 2048
      let g_far : Config N → ℂ := fun y ↦
        ((lam ^ 2 + E : ℝ) : ℂ) *
            ((1 - radialCutoff (16 * δ) (z - y)) • (ψ' y - ψ' z)) -
          ((coulombPotential R Z y : ℝ) : ℂ) * ψ' y
      let F_far : EuclideanSpace ℝ (Fin 3) → ℂ := fun u ↦
        ∫ y, farYukawaKernel lam (4 * δ) (z + particleEmbed i u - y) • g_far y
      ContDiffOn ℝ (m + 1) F_far (ball 0 ρ) ∧
      ∀ u ∈ ball 0 ρ,
        ‖iteratedFDeriv ℝ (m + 1) F_far u‖ ≤
          C_far * Λ⁻¹ * r₀⁻¹ ^ m * Real.exp (-κ * ‖z‖))
    {K_fderiv : ℝ} (hKf_nn : 0 ≤ K_fderiv)
    (hLin : ∀ z : Config N, 0 < rDist R i z →
      let r₀ := rDist R i z; let δ := r₀ / 128
      let lam := 128 * Λ / r₀; let ρ := r₀ / 2048
      let g_lin : Config N → ℂ := fun y ↦ radialCutoff (16 * δ) (z - y) • (ψ' y - ψ' z)
      let T_lin : EuclideanSpace ℝ (Fin 3) → ℂ := fun u ↦ ((lam ^ 2 + E : ℝ) : ℂ) *
        ∫ w, yukawaKernel lam w • g_lin (z - w + particleEmbed i u)
      ContDiffOn ℝ m T_lin (ball 0 ρ) ∧
      ∀ (a : Fin 3) (s : ℝ), s ≠ 0 → |s| < ρ →
        ‖s⁻¹ • (iteratedFDeriv ℝ m T_lin (s • EuclideanSpace.single a 1) -
          iteratedFDeriv ℝ m T_lin 0)‖ ≤
          K_fderiv * Λ * r₀⁻¹ ^ m * Real.exp (-κ * ‖z‖))
    {K_Vi K_Vi_step : ℝ} (hKVi_nn : 0 ≤ K_Vi) (hKVis_nn : 0 ≤ K_Vi_step)
    (hVi : ∀ z : Config N, 0 < rDist R i z →
      let r₀ := rDist R i z; let δ := r₀ / 128
      let lam := 128 * Λ / r₀; let ρ := r₀ / 2048
      let g_Vi : Config N → ℂ := fun y ↦
        radialCutoff (16 * δ) (z - y) • (((particlePotential R Z i y : ℝ) : ℂ) * ψ' y)
      let T_Vi : EuclideanSpace ℝ (Fin 3) → ℂ := fun u ↦
        ∫ w, nearYukawaKernel lam (4 * δ) w • g_Vi (z - w + particleEmbed i u)
      ContDiffOn ℝ m T_Vi (ball 0 ρ) ∧
      ∀ {M_bd : ℝ}, 0 ≤ M_bd → ∀ (a : Fin 3) {s : ℝ}, s ≠ 0 → |s| ≤ r₀ / 4096 →
        (∀ w : Config N, ‖w‖ < 4 * δ →
          ‖s⁻¹ • (iteratedFDeriv ℝ m (fun v ↦ ψ' (z - w + particleEmbed i v))
              (s • EuclideanSpace.single a 1) -
            iteratedFDeriv ℝ m (fun v ↦ ψ' (z - w + particleEmbed i v)) 0)‖ ≤
            M_bd * r₀⁻¹ ^ m * Real.exp (-κ * ‖z‖)) →
        ‖s⁻¹ • (iteratedFDeriv ℝ m T_Vi (s • EuclideanSpace.single a 1) -
          iteratedFDeriv ℝ m T_Vi 0)‖ ≤
          (K_Vi_step + K_Vi * Λ⁻¹ ^ 2 * M_bd) * r₀⁻¹ ^ m * Real.exp (-κ * ‖z‖))
    {K_Vhat : ℝ} (hKVhat_nn : 0 ≤ K_Vhat)
    (hVhat : ∀ z : Config N, 0 < rDist R i z →
      let r₀ := rDist R i z; let δ := r₀ / 128
      let lam := 128 * Λ / r₀; let ρ := r₀ / 2048
      let T_Vhat : EuclideanSpace ℝ (Fin 3) → ℂ := fun u ↦
        ∫ w, nearYukawaKernel lam (4 * δ) w •
          (((coulombPotentialWithout R Z i (z - w) : ℝ) : ℂ) *
            ψ' (z - w + particleEmbed i u))
      ContDiffOn ℝ m T_Vhat (ball 0 ρ) ∧
      ∀ {M_bd : ℝ}, 0 ≤ M_bd → ∀ (a : Fin 3) {s : ℝ}, s ≠ 0 → |s| ≤ r₀ / 4096 →
        (∀ w : Config N, ‖w‖ < 4 * δ →
          ‖s⁻¹ • (iteratedFDeriv ℝ m (fun v ↦ ψ' (z - w + particleEmbed i v))
              (s • EuclideanSpace.single a 1) -
            iteratedFDeriv ℝ m (fun v ↦ ψ' (z - w + particleEmbed i v)) 0)‖ ≤
            M_bd * r₀⁻¹ ^ m * Real.exp (-κ * ‖z‖)) →
        ‖s⁻¹ • (iteratedFDeriv ℝ m T_Vhat (s • EuclideanSpace.single a 1) -
          iteratedFDeriv ℝ m T_Vhat 0)‖ ≤
          K_Vhat * Λ⁻¹ * M_bd * r₀⁻¹ ^ m * Real.exp (-κ * ‖z‖))
    {θ : ℝ} (hθ : θ < 1)
    (hΛ_absorb : (K_Vi * Λ⁻¹ ^ 2 + K_Vhat * Λ⁻¹) * (2 ^ m * Real.exp κ) ≤ θ) :
    ∃ M_unif > 0, ∀ {z : Config N}, 0 < rDist R i z → ∀ (a : Fin 3) {s : ℝ},
      s ≠ 0 → |s| ≤ rDist R i z / 4096 →
      ‖dqSingle ψ' i m z a s‖ ≤
        M_unif * (rDist R i z)⁻¹ ^ m * Real.exp (-κ * ‖z‖) := by
  have hΛ1 : 1 ≤ Λ := le_trans (le_max_right _ _) hΛ_far
  have hΛ_pos : 0 < Λ := lt_of_lt_of_le zero_lt_one hΛ1
  have hθ_nn : 0 ≤ θ := le_trans (by positivity) hΛ_absorb
  have h1θ_pos : 0 < 1 - θ := sub_pos.mpr hθ
  set c_sh : ℝ := 2 ^ m * Real.exp κ
  have hc_sh_pos : 0 < c_sh := by positivity
  have hBm_pos : 0 < B m := (hIH.2 m le_rfl).1
  let M_set (h₀ : ℝ) : Set ℝ :=
    { y : ℝ | ∃ (x : Config N) (a : Fin 3) (s : ℝ),
      0 < rDist R i x ∧ h₀ ≤ |s| ∧ |s| ≤ rDist R i x / 4096 ∧
      y = (rDist R i x) ^ m * Real.exp (κ * ‖x‖) * ‖dqSingle ψ' i m x a s‖ }
  let M (h₀ : ℝ) : ℝ := max 0 (sSup (M_set h₀))
  have hM_nn : ∀ h₀, 0 ≤ M h₀ := fun h₀ ↦ le_max_left _ _
  have hM_bdd : ∀ {h₀ : ℝ}, 0 < h₀ → BddAbove (M_set h₀) := fun {h₀} hh₀ ↦ by
    refine
      ⟨h₀⁻¹ * (B m * (2 ^ (m - 1) * Real.exp κ + 1) * (4096 * h₀)⁻¹ ^ (m - 1)), ?_⟩
    rintro y ⟨x, a, s, hx, hs_lo, hs_hi, rfl⟩
    have hr_lo : 4096 * h₀ ≤ rDist R i x := by linarith
    have hr_hi : rDist R i x ≤ 1 := rDist_le_one R i x
    have hr_shift :
        rDist R i x / 2 < rDist R i (x + s • particleEmbed i (EuclideanSpace.single a 1)) := by
      have hlip := abs_rDist_sub_le R i x (x + s • particleEmbed i (EuclideanSpace.single a 1))
      rw [sub_add_cancel_left, norm_neg, norm_smul, Real.norm_eq_abs, norm_particleEmbed,
        norm_euclideanSingle a, mul_one] at hlip
      linarith [(abs_sub_le_iff.mp hlip).1]
    have hsd1 := (hIH.2 m le_rfl).2 (x + s • particleEmbed i (EuclideanSpace.single a 1))
      (lt_trans (by positivity) hr_shift)
    have hsd0 := (hIH.2 m le_rfl).2 x hx
    have hexp_s : Real.exp (-κ * ‖x + s • particleEmbed i (EuclideanSpace.single a 1)‖) ≤
        Real.exp κ * Real.exp (-κ * ‖x‖) := by
      refine exp_neg_add_le hκ.le ?_
      rw [norm_smul, Real.norm_eq_abs, norm_particleEmbed, norm_euclideanSingle a, mul_one]
      linarith
    have hinv_s :
        (rDist R i (x + s • particleEmbed i (EuclideanSpace.single a 1)))⁻¹ ^ (m - 1) ≤
          2 ^ (m - 1) * (4096 * h₀)⁻¹ ^ (m - 1) := by
      rw [← mul_pow]; refine pow_le_pow_left₀ (inv_nonneg.mpr (rDist_nonneg R i _)) ?_ (m - 1)
      rw [show (2 : ℝ) * (4096 * h₀)⁻¹ = (2048 * h₀)⁻¹ by ring]
      exact inv_anti₀ (by positivity) (by linarith)
    have hinv_0 : (rDist R i x)⁻¹ ^ (m - 1) ≤ (4096 * h₀)⁻¹ ^ (m - 1) :=
      pow_le_pow_left₀ (inv_nonneg.mpr (rDist_nonneg R i x)) (inv_anti₀ (by positivity) hr_lo) _
    have hnorm_dq : ‖dqSingle ψ' i m x a s‖ ≤
        h₀⁻¹ * (B m * (2 ^ (m - 1) * Real.exp κ + 1) * (4096 * h₀)⁻¹ ^ (m - 1) *
          Real.exp (-κ * ‖x‖)) := by
      dsimp only [dqSingle]; rw [norm_smul, Real.norm_eq_abs, abs_inv]
      have hs_inv : |s|⁻¹ ≤ h₀⁻¹ := inv_anti₀ hh₀ hs_lo
      have hdiff :
          ‖singleDeriv ψ' i m (x + s • particleEmbed i (EuclideanSpace.single a 1)) -
              singleDeriv ψ' i m x‖ ≤
          B m * (2 ^ (m - 1) * Real.exp κ + 1) * (4096 * h₀)⁻¹ ^ (m - 1) *
            Real.exp (-κ * ‖x‖) :=
        (norm_sub_le _ _).trans (by
          calc ‖singleDeriv ψ' i m (x + s • particleEmbed i (EuclideanSpace.single a 1))‖ +
                ‖singleDeriv ψ' i m x‖
              ≤ B m * (2 ^ (m - 1) * (4096 * h₀)⁻¹ ^ (m - 1)) *
                    (Real.exp κ * Real.exp (-κ * ‖x‖)) +
                  B m * (4096 * h₀)⁻¹ ^ (m - 1) * Real.exp (-κ * ‖x‖) :=
                add_le_add (hsd1.trans (by gcongr)) (hsd0.trans (by gcongr))
            _ = _ := by ring)
      exact mul_le_mul hs_inv hdiff (norm_nonneg _) (by positivity)
    have hrm1 : (rDist R i x) ^ m ≤ 1 := pow_le_one₀ hx.le hr_hi
    calc (rDist R i x) ^ m * Real.exp (κ * ‖x‖) * ‖dqSingle ψ' i m x a s‖
        ≤ 1 * Real.exp (κ * ‖x‖) *
            (h₀⁻¹ * (B m * (2 ^ (m - 1) * Real.exp κ + 1) * (4096 * h₀)⁻¹ ^ (m - 1) *
              Real.exp (-κ * ‖x‖))) := by gcongr
      _ = h₀⁻¹ * (B m * (2 ^ (m - 1) * Real.exp κ + 1) * (4096 * h₀)⁻¹ ^ (m - 1)) *
            (Real.exp (κ * ‖x‖) * Real.exp (-κ * ‖x‖)) := by ring
      _ = h₀⁻¹ * (B m * (2 ^ (m - 1) * Real.exp κ + 1) * (4096 * h₀)⁻¹ ^ (m - 1)) := by
          rw [← Real.exp_add, show κ * ‖x‖ + -κ * ‖x‖ = 0 by ring,
            Real.exp_zero, mul_one]
  have hM_le_of_mem : ∀ {h₀ : ℝ} {z : Config N} (hz : 0 < rDist R i z) (a : Fin 3) {s : ℝ},
      0 < h₀ → h₀ ≤ |s| → |s| ≤ rDist R i z / 4096 →
      ‖dqSingle ψ' i m z a s‖ ≤
        M h₀ * (rDist R i z)⁻¹ ^ m * Real.exp (-κ * ‖z‖) := by
    intro h₀ z hz a s hh₀ hs_lo hs_hi
    have hmem :
        (rDist R i z) ^ m * Real.exp (κ * ‖z‖) * ‖dqSingle ψ' i m z a s‖ ∈ M_set h₀ :=
      ⟨z, a, s, hz, hs_lo, hs_hi, rfl⟩
    exact le_mul_inv_pow_exp_of_mul_le hz m
      ((le_csSup (hM_bdd hh₀) hmem).trans (le_max_right 0 _))
  let K_tail : ℝ := 2 * 8192 * B m * 2 ^ (m - 1) * Real.exp κ + C_kato * Real.exp κ
  have hK_tail_nn : 0 ≤ K_tail := by dsimp [K_tail]; positivity
  let K_base : ℝ := C_far + K_fderiv * Λ + K_Vi_step +
    K_Vi * Λ⁻¹ ^ 2 * K_tail + K_Vhat * Λ⁻¹ * K_tail + 1
  have hK_base_pos : 0 < K_base := by dsimp [K_base, K_tail]; positivity
  let M_unif : ℝ := K_base / (1 - θ) + 1
  have hM_unif_pos : 0 < M_unif := by dsimp [M_unif]; positivity
  have hM_bound_unif : ∀ {h₀ : ℝ}, 0 < h₀ → M h₀ ≤ M_unif := fun {h₀} hh₀ ↦ by
    have hM_le : M h₀ ≤ K_base + θ * M h₀ := by
      refine max_le (by have := hM_nn h₀; positivity) ?_
      by_cases hne : (M_set h₀).Nonempty
      · refine csSup_le hne ?_
        rintro y ⟨z, a, s, hz, hs_lo, hs_hi, rfl⟩
        set r₀ := rDist R i z; set δ := r₀ / 128
        set lam := 128 * Λ / r₀; set ρ := r₀ / 2048
        have hs0 : s ≠ 0 := abs_pos.mp (lt_of_lt_of_le hh₀ hs_lo)
        have hs_rho : |s| < ρ := hs_hi.trans_lt (by dsimp [ρ]; linarith)
        have hFar_z := hFar z hz
        have hLin_z := hLin z hz
        have hVi_z := hVi z hz
        have hVhat_z := hVhat z hz
        have hsplit := bootstrap_split_dq R Z i hκ hM₀ hcont hdec hres m hΛ_pos hz
          (hFar_z.1.of_le (by exact_mod_cast (by omega : m ≤ m + 1)))
          hLin_z.1 hVi_z.1 hVhat_z.1 a hs0 hs_rho
        let F_far : EuclideanSpace ℝ (Fin 3) → ℂ := fFarTerm R Z i E lam δ ψ' z
        have hFfar_m : ContDiffOn ℝ 1 (iteratedFDeriv ℝ m F_far) (ball 0 ρ) :=
          contDiffOn_iteratedFDeriv_of_succ m hFar_z.1
        have hFfar_dq :
            ‖s⁻¹ • (iteratedFDeriv ℝ m F_far (s • EuclideanSpace.single a 1) -
              iteratedFDeriv ℝ m F_far 0)‖ ≤
              C_far * r₀⁻¹ ^ m * Real.exp (-κ * ‖z‖) :=
          norm_diffQuot_le_of_fderiv_le hFfar_m
            (fun u hu ↦ by
              rw [norm_fderiv_iteratedFDeriv]
              have hle : Λ⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hΛ1
              have h1 : C_far * Λ⁻¹ ≤ C_far := by
                simpa using mul_le_mul_of_nonneg_left hle hCfar_nn
              have hr_nn : 0 ≤ r₀⁻¹ ^ m * Real.exp (-κ * ‖z‖) := by positivity
              have h2 : C_far * Λ⁻¹ * r₀⁻¹ ^ m * Real.exp (-κ * ‖z‖) ≤
                  C_far * r₀⁻¹ ^ m * Real.exp (-κ * ‖z‖) := by
                simpa only [mul_assoc] using mul_le_mul_of_nonneg_right h1 hr_nn
              exact (hFar_z.2 u hu).trans h2)
            a hs0 hs_rho
        have hTlin_dq := hLin_z.2 a s hs0 hs_rho
        have hMbd_nn : 0 ≤ K_tail + c_sh * M h₀ :=
          add_nonneg hK_tail_nn (mul_nonneg hc_sh_pos.le (hM_nn h₀))
        have hshift_s : ∀ w : Config N, ‖w‖ < 4 * δ →
            ‖s⁻¹ • (iteratedFDeriv ℝ m (fun v ↦ ψ' (z - w + particleEmbed i v))
                (s • EuclideanSpace.single a 1) -
              iteratedFDeriv ℝ m (fun v ↦ ψ' (z - w + particleEmbed i v)) 0)‖ ≤
              (K_tail + c_sh * M h₀) * r₀⁻¹ ^ m * Real.exp (-κ * ‖z‖) := fun w hw ↦
          bootstrap_M_shift_le R i hκ hCk hLip hIH (hM_nn h₀) hz hw a hs0 hs_hi
            (fun {z'} hz' a' hs' ↦ hM_le_of_mem hz' a' hh₀ hs_lo hs')
        have hTVi_dq := hVi_z.2 hMbd_nn a hs0 hs_hi hshift_s
        have hTVhat_dq := hVhat_z.2 hMbd_nn a hs0 hs_hi hshift_s
        have hdq_norm : ‖dqSingle ψ' i m z a s‖ ≤
            (K_base + θ * M h₀) * r₀⁻¹ ^ m * Real.exp (-κ * ‖z‖) := by
          rw [hsplit]
          refine ((norm_sub_le _ _).trans (add_le_add ((norm_sub_le _ _).trans
            (add_le_add ((norm_add_le _ _).trans (add_le_add hFfar_dq hTlin_dq)) hTVi_dq))
              hTVhat_dq)).trans ?_
          have h_abs : (K_Vi * Λ⁻¹ ^ 2 + K_Vhat * Λ⁻¹) * c_sh * M h₀ ≤ θ * M h₀ := by
            nlinarith only [hΛ_absorb, hM_nn h₀]
          have hr_nn : 0 ≤ r₀⁻¹ ^ m * Real.exp (-κ * ‖z‖) := by positivity
          calc C_far * r₀⁻¹ ^ m * Real.exp (-κ * ‖z‖) +
                K_fderiv * Λ * r₀⁻¹ ^ m * Real.exp (-κ * ‖z‖) +
                (K_Vi_step + K_Vi * Λ⁻¹ ^ 2 * (K_tail + c_sh * M h₀)) *
                  r₀⁻¹ ^ m * Real.exp (-κ * ‖z‖) +
                K_Vhat * Λ⁻¹ * (K_tail + c_sh * M h₀) *
                  r₀⁻¹ ^ m * Real.exp (-κ * ‖z‖)
              = (C_far + K_fderiv * Λ + K_Vi_step +
                  K_Vi * Λ⁻¹ ^ 2 * K_tail + K_Vhat * Λ⁻¹ * K_tail +
                  (K_Vi * Λ⁻¹ ^ 2 + K_Vhat * Λ⁻¹) * c_sh * M h₀) *
                  (r₀⁻¹ ^ m * Real.exp (-κ * ‖z‖)) := by ring
            _ ≤ (K_base + θ * M h₀) * (r₀⁻¹ ^ m * Real.exp (-κ * ‖z‖)) := by
                refine mul_le_mul_of_nonneg_right ?_ hr_nn
                dsimp only [K_base]; linarith only [h_abs]
            _ = (K_base + θ * M h₀) * r₀⁻¹ ^ m * Real.exp (-κ * ‖z‖) := by ring
        exact mul_pow_exp_le_of_le hz m hdq_norm
      · rw [Set.not_nonempty_iff_eq_empty.mp hne, Real.sSup_empty]
        have := hM_nn h₀; positivity
    have hmul : (1 - θ) * M h₀ ≤ K_base := by linarith only [hM_le]
    have hdiv : M h₀ ≤ K_base / (1 - θ) := (le_div_iff₀ h1θ_pos).mpr (by linarith only [hmul])
    dsimp only [M_unif]; linarith only [hdiv]
  exact ⟨M_unif, hM_unif_pos, fun {z} hz a {s} hs0 hs_hi ↦
    (hM_le_of_mem hz a (abs_pos.mpr hs0) le_rfl hs_hi).trans (by
      have h1 := hM_bound_unif (abs_pos.mpr hs0); gcongr)⟩

private lemma bootstrap_L2_shift_bd {N M : ℕ}
    (R : Fin M → EuclideanSpace ℝ (Fin 3)) (i : Fin N)
    {κ C_kato : ℝ} (hκ : 0 < κ) (hCk : 0 ≤ C_kato) {ψ' : Config N → ℂ}
    (hLip : ∀ x y, ‖x - y‖ ≤ 1 →
      ‖ψ' x - ψ' y‖ ≤ C_kato * Real.exp (-κ * ‖x‖) * ‖x - y‖)
    {m : ℕ} {B : ℕ → ℝ} (hIH : SingleParticleBound R i κ ψ' m B)
    {M_unif : ℝ} (hM_unif_pos : 0 < M_unif)
    (hdq_unif_bd : ∀ {z : Config N}, 0 < rDist R i z → ∀ (a : Fin 3) {s : ℝ},
      s ≠ 0 → |s| ≤ rDist R i z / 4096 →
      ‖dqSingle ψ' i m z a s‖ ≤ M_unif * (rDist R i z)⁻¹ ^ m * Real.exp (-κ * ‖z‖))
    {z w : Config N} (hz : 0 < rDist R i z) (hw : ‖w‖ < 17 * (rDist R i z / 128))
    (a' : Fin 3) {s : ℝ} (hs : |s| < rDist R i z / 2048) :
    ‖iteratedFDeriv ℝ m (fun v ↦ ψ' (z - w + particleEmbed i v))
          (s • EuclideanSpace.single a' 1) -
        iteratedFDeriv ℝ m (fun v ↦ ψ' (z - w + particleEmbed i v)) 0‖ ≤
      (max (C_kato * Real.exp κ)
        (max (16384 * B m * 2 ^ (m - 1) * Real.exp κ) ((2 ^ m * Real.exp κ) * M_unif)) *
        (rDist R i z)⁻¹ ^ m * Real.exp (-κ * ‖z‖)) * |s| := by
  set r₀ := rDist R i z; set δ := r₀ / 128; set ρ := r₀ / 2048
  set c_sh : ℝ := 2 ^ m * Real.exp κ
  set L_coef : ℝ := max (C_kato * Real.exp κ)
    (max (16384 * B m * 2 ^ (m - 1) * Real.exp κ) (c_sh * M_unif))
  have hBm_pos : 0 < B m := (hIH.2 m le_rfl).1
  by_cases hs0 : s = 0
  · subst hs0; simp
  have hgeom := rDist_shift_gt_half R i hz hw
    (mem_ball_self (by positivity : 0 < ρ) : (0 : EuclideanSpace ℝ (Fin 3)) ∈ ball 0 ρ)
  have hrzw : r₀ / 2 < rDist R i (z - w) := hgeom.2.1
  have hrzw_pos : 0 < rDist R i (z - w) := lt_trans (by positivity) hrzw
  have hexp_zw : Real.exp (-κ * ‖z - w‖) ≤ Real.exp κ * Real.exp (-κ * ‖z‖) :=
    exp_neg_sub_le hκ.le (by dsimp [δ] at hw; linarith [rDist_le_one R i z])
  by_cases hm0 : m = 0
  · subst hm0
    have hs1 :
        ‖(z - w) - (z - w + s • particleEmbed i (EuclideanSpace.single a' 1))‖ ≤ 1 := by
      rw [sub_add_cancel_left, norm_neg, norm_smul, Real.norm_eq_abs, norm_particleEmbed,
        norm_euclideanSingle a', mul_one]
      dsimp [ρ] at hs; linarith [rDist_le_one R i z]
    have hlip := hLip (z - w) (z - w + s • particleEmbed i (EuclideanSpace.single a' 1)) hs1
    rw [sub_add_cancel_left, norm_neg, norm_smul, Real.norm_eq_abs, norm_particleEmbed,
      norm_euclideanSingle a', mul_one, norm_sub_rev] at hlip
    have he0 :
        ‖iteratedFDeriv ℝ 0 (fun v ↦ ψ' (z - w + particleEmbed i v))
            (s • EuclideanSpace.single a' 1) -
          iteratedFDeriv ℝ 0 (fun v ↦ ψ' (z - w + particleEmbed i v)) 0‖ =
        ‖ψ' (z - w + s • particleEmbed i (EuclideanSpace.single a' 1)) - ψ' (z - w)‖ := by
      refine le_antisymm ?_ ?_
      · refine ContinuousMultilinearMap.opNorm_le_bound (norm_nonneg _) fun v ↦ ?_
        simp [iteratedFDeriv_zero_apply, particleEmbed_smul]
      · have hle_op := (iteratedFDeriv ℝ 0 (fun v ↦ ψ' (z - w + particleEmbed i v))
            (s • EuclideanSpace.single a' 1) -
          iteratedFDeriv ℝ 0 (fun v ↦ ψ' (z - w + particleEmbed i v)) 0).le_opNorm Fin.elim0
        simpa [iteratedFDeriv_zero_apply, particleEmbed_smul] using hle_op
    rw [he0]
    calc ‖ψ' (z - w + s • particleEmbed i (EuclideanSpace.single a' 1)) - ψ' (z - w)‖
        ≤ C_kato * Real.exp (-κ * ‖z - w‖) * |s| := hlip
      _ ≤ C_kato * (Real.exp κ * Real.exp (-κ * ‖z‖)) * |s| := by gcongr
      _ = (C_kato * Real.exp κ) * Real.exp (-κ * ‖z‖) * |s| := by ring
      _ ≤ (L_coef * r₀⁻¹ ^ 0 * Real.exp (-κ * ‖z‖)) * |s| := by
          have hle : C_kato * Real.exp κ ≤ L_coef := le_max_left _ _
          simp only [pow_zero, mul_one]; gcongr
  · by_cases hbig : r₀ / 8192 ≤ |s|
    · obtain ⟨_, hbd_ψ⟩ := psi_shift_bound_of_ih R i hκ hIH hz hw
      have hs_mem :
          s • EuclideanSpace.single a' (1 : ℝ) ∈
            ball (0 : EuclideanSpace ℝ (Fin 3)) ρ := by
        rw [mem_ball_zero_iff, norm_smul, Real.norm_eq_abs, norm_euclideanSingle a', mul_one]
        exact hs
      have h1 := hbd_ψ m le_rfl (s • EuclideanSpace.single a' 1) hs_mem
      have h2 := hbd_ψ m le_rfl 0 (mem_ball_self (by positivity))
      have h1_le : (1 : ℝ) ≤ 8192 * r₀⁻¹ * |s| := by
        have : 1 ≤ r₀⁻¹ * (8192 * |s|) := by rw [← div_eq_inv_mul, one_le_div hz]; linarith
        linarith
      have hpow : r₀⁻¹ ^ (m - 1) * r₀⁻¹ = r₀⁻¹ ^ m := by
        obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm0
        simp only [Nat.succ_sub_one, pow_succ]
      calc ‖iteratedFDeriv ℝ m (fun v ↦ ψ' (z - w + particleEmbed i v))
              (s • EuclideanSpace.single a' 1) -
            iteratedFDeriv ℝ m (fun v ↦ ψ' (z - w + particleEmbed i v)) 0‖
          ≤ 2 * (B m * 2 ^ (m - 1) * Real.exp κ * r₀⁻¹ ^ (m - 1) *
              Real.exp (-κ * ‖z‖)) :=
            (norm_sub_le _ _).trans ((add_le_add h1 h2).trans_eq (by ring))
        _ ≤ 2 * (B m * 2 ^ (m - 1) * Real.exp κ * r₀⁻¹ ^ (m - 1) *
              Real.exp (-κ * ‖z‖)) * (8192 * r₀⁻¹ * |s|) :=
            le_mul_of_one_le_right (by positivity) h1_le
        _ = (16384 * B m * 2 ^ (m - 1) * Real.exp κ) * (r₀⁻¹ ^ (m - 1) * r₀⁻¹) *
              Real.exp (-κ * ‖z‖) * |s| := by ring
        _ ≤ (L_coef * r₀⁻¹ ^ m * Real.exp (-κ * ‖z‖)) * |s| := by
            rw [hpow]
            have hle : 16384 * B m * 2 ^ (m - 1) * Real.exp κ ≤ L_coef :=
              le_trans (le_max_left _ _) (le_max_right _ _)
            gcongr
    · push Not at hbig
      have hs_zw : |s| ≤ rDist R i (z - w) / 4096 := by linarith
      have hbd := hdq_unif_bd hrzw_pos a' hs0 hs_zw
      rw [← dqSingle_shift_eq ψ' i m (z - w) a' s, norm_smul, Real.norm_eq_abs, abs_inv] at hbd
      have hinv := inv_rDist_pow_le R i hz hrzw m
      have hnorm_sub : ‖iteratedFDeriv ℝ m (fun v ↦ ψ' (z - w + particleEmbed i v))
              (s • EuclideanSpace.single a' 1) -
            iteratedFDeriv ℝ m (fun v ↦ ψ' (z - w + particleEmbed i v)) 0‖ ≤
          (M_unif * (rDist R i (z - w))⁻¹ ^ m * Real.exp (-κ * ‖z - w‖)) * |s| := by
        have hmul := mul_le_mul_of_nonneg_right hbd (abs_nonneg s)
        rwa [mul_comm (|s|⁻¹), mul_assoc, inv_mul_cancel₀ (abs_pos.mpr hs0).ne',
          mul_one] at hmul
      calc ‖iteratedFDeriv ℝ m (fun v ↦ ψ' (z - w + particleEmbed i v))
              (s • EuclideanSpace.single a' 1) -
            iteratedFDeriv ℝ m (fun v ↦ ψ' (z - w + particleEmbed i v)) 0‖
          ≤ (M_unif * (2 ^ m * r₀⁻¹ ^ m) * (Real.exp κ * Real.exp (-κ * ‖z‖))) * |s| :=
            hnorm_sub.trans (by gcongr)
        _ = (c_sh * M_unif) * r₀⁻¹ ^ m * Real.exp (-κ * ‖z‖) * |s| := by
            dsimp [c_sh]; ring
        _ ≤ (L_coef * r₀⁻¹ ^ m * Real.exp (-κ * ‖z‖)) * |s| := by
            have hle : c_sh * M_unif ≤ L_coef := le_trans (le_max_right _ _) (le_max_right _ _)
            gcongr

private lemma bootstrap_dq_cauchy_pt {N M : ℕ}
    (R : Fin M → EuclideanSpace ℝ (Fin 3)) (Z : Fin M → ℝ) (i : Fin N)
    {E κ C_kato M₀ : ℝ} (hκ : 0 < κ) (hCk : 0 ≤ C_kato) (hM₀ : 0 ≤ M₀)
    {ψ' : Config N → ℂ} (hcont : Continuous ψ')
    (hdec : ∀ y, ‖ψ' y‖ ≤ M₀ * Real.exp (-κ * ‖y‖))
    (hLip : ∀ x y, ‖x - y‖ ≤ 1 →
      ‖ψ' x - ψ' y‖ ≤ C_kato * Real.exp (-κ * ‖x‖) * ‖x - y‖)
    (hres : ∀ lam > 0, ∀ x : Config N, ψ' x = yukawaConv lam
      (fun y ↦ ((lam ^ 2 + E - coulombPotential R Z y : ℝ) : ℂ) * ψ' y) x)
    {m : ℕ} {B : ℕ → ℝ} (hIH : SingleParticleBound R i κ ψ' m B)
    {Λ : ℝ} (hΛ_far : max (8 * κ + |E| + 1) 1 ≤ Λ)
    {C_far : ℝ} (hCfar_nn : 0 ≤ C_far)
    (hFar : ∀ z : Config N, 0 < rDist R i z →
      let r₀ := rDist R i z; let δ := r₀ / 128
      let lam := 128 * Λ / r₀; let ρ := r₀ / 2048
      let g_far : Config N → ℂ := fun y ↦
        ((lam ^ 2 + E : ℝ) : ℂ) *
            ((1 - radialCutoff (16 * δ) (z - y)) • (ψ' y - ψ' z)) -
          ((coulombPotential R Z y : ℝ) : ℂ) * ψ' y
      let F_far : EuclideanSpace ℝ (Fin 3) → ℂ := fun u ↦
        ∫ y, farYukawaKernel lam (4 * δ) (z + particleEmbed i u - y) • g_far y
      ContDiffOn ℝ (m + 2) F_far (ball 0 ρ) ∧
      ∀ u ∈ ball 0 ρ,
        ‖iteratedFDeriv ℝ (m + 2) F_far u‖ ≤
          C_far * Λ⁻¹ * r₀⁻¹ ^ (m + 1) * Real.exp (-κ * ‖z‖))
    {K_hold K_rem_lip : ℝ} (hKrl_nn : 0 ≤ K_rem_lip)
    (hLin : ∀ z : Config N, 0 < rDist R i z →
      let r₀ := rDist R i z; let δ := r₀ / 128
      let lam := 128 * Λ / r₀; let ρ := r₀ / 2048
      let g_lin : Config N → ℂ := fun y ↦ radialCutoff (16 * δ) (z - y) • (ψ' y - ψ' z)
      let T_lin : EuclideanSpace ℝ (Fin 3) → ℂ := fun u ↦ ((lam ^ 2 + E : ℝ) : ℂ) *
        ∫ w, yukawaKernel lam w • g_lin (z - w + particleEmbed i u)
      ContDiffOn ℝ m T_lin (ball 0 ρ) ∧
      ∀ {L₂ : ℝ}, 0 ≤ L₂ →
        (∀ w : Config N, ‖w‖ < 17 * δ → ∀ a : Fin 3, ∀ s : ℝ, |s| < ρ →
          ‖iteratedFDeriv ℝ m (fun v ↦ ψ' (z - w + particleEmbed i v))
              (s • EuclideanSpace.single a 1) -
            iteratedFDeriv ℝ m (fun v ↦ ψ' (z - w + particleEmbed i v)) 0‖ ≤ L₂ * |s|) →
        ∀ {ε : ℝ}, 0 < ε → ε ≤ 1 / 4096 → ∀ (a : Fin 3) {s₁ s₂ : ℝ},
          s₁ ≠ 0 → s₂ ≠ 0 → |s₁| ≤ ε * r₀ → |s₂| ≤ ε * r₀ →
          ‖s₁⁻¹ • (iteratedFDeriv ℝ m T_lin (s₁ • EuclideanSpace.single a 1) -
              iteratedFDeriv ℝ m T_lin 0) -
            s₂⁻¹ • (iteratedFDeriv ℝ m T_lin (s₂ • EuclideanSpace.single a 1) -
              iteratedFDeriv ℝ m T_lin 0)‖ ≤
            (K_hold * Λ ^ (3 / 2 : ℝ) * r₀⁻¹ ^ m * Real.exp (-κ * ‖z‖)) *
              ε ^ (1 / 2 : ℝ) +
            (if m = 0 then 0 else K_rem_lip * r₀⁻¹ * L₂ * (ε * r₀)))
    {K_Vi K_Vi_step : ℝ} (hKVis_nn : 0 ≤ K_Vi_step)
    (hVi : ∀ z : Config N, 0 < rDist R i z →
      let r₀ := rDist R i z; let δ := r₀ / 128
      let lam := 128 * Λ / r₀; let ρ := r₀ / 2048
      let g_Vi : Config N → ℂ := fun y ↦
        radialCutoff (16 * δ) (z - y) • (((particlePotential R Z i y : ℝ) : ℂ) * ψ' y)
      let T_Vi : EuclideanSpace ℝ (Fin 3) → ℂ := fun u ↦
        ∫ w, nearYukawaKernel lam (4 * δ) w • g_Vi (z - w + particleEmbed i u)
      ContDiffOn ℝ m T_Vi (ball 0 ρ) ∧
      ∀ {M_bd D_osc ε : ℝ}, 0 ≤ M_bd → 0 ≤ D_osc → 0 < ε → ε ≤ 1 / 8192 →
        (∀ w : Config N, ‖w‖ < 4 * δ → ∀ a : Fin 3, ∀ s : ℝ,
          s ≠ 0 → |s| ≤ 2 * (ε * r₀) →
          ‖s⁻¹ • (iteratedFDeriv ℝ m (fun v ↦ ψ' (z - w + particleEmbed i v))
              (s • EuclideanSpace.single a 1) -
            iteratedFDeriv ℝ m (fun v ↦ ψ' (z - w + particleEmbed i v)) 0)‖ ≤
            M_bd * r₀⁻¹ ^ m * Real.exp (-κ * ‖z‖)) →
        (∀ w : Config N, ‖w‖ < 4 * δ → ∀ a : Fin 3, ∀ {s₁ s₂ : ℝ},
          s₁ ≠ 0 → s₂ ≠ 0 → |s₁| ≤ ε * r₀ → |s₂| ≤ ε * r₀ →
          ‖s₁⁻¹ • (iteratedFDeriv ℝ m (fun v ↦ ψ' (z - w + particleEmbed i v))
              (s₁ • EuclideanSpace.single a 1) -
            iteratedFDeriv ℝ m (fun v ↦ ψ' (z - w + particleEmbed i v)) 0) -
            s₂⁻¹ • (iteratedFDeriv ℝ m (fun v ↦ ψ' (z - w + particleEmbed i v))
              (s₂ • EuclideanSpace.single a 1) -
            iteratedFDeriv ℝ m (fun v ↦ ψ' (z - w + particleEmbed i v)) 0)‖ ≤
            D_osc * r₀⁻¹ ^ m * Real.exp (-κ * ‖z‖)) →
        ∀ (a : Fin 3) {s₁ s₂ : ℝ},
          s₁ ≠ 0 → s₂ ≠ 0 → |s₁| ≤ ε * r₀ → |s₂| ≤ ε * r₀ →
          ‖s₁⁻¹ • (iteratedFDeriv ℝ m T_Vi (s₁ • EuclideanSpace.single a 1) -
              iteratedFDeriv ℝ m T_Vi 0) -
            s₂⁻¹ • (iteratedFDeriv ℝ m T_Vi (s₂ • EuclideanSpace.single a 1) -
              iteratedFDeriv ℝ m T_Vi 0)‖ ≤
            (K_Vi_step * (1 + M_bd) * ε + K_Vi * Λ⁻¹ ^ 2 * D_osc) *
              r₀⁻¹ ^ m * Real.exp (-κ * ‖z‖))
    {K_Vhat : ℝ}
    (hVhat : ∀ z : Config N, 0 < rDist R i z →
      let r₀ := rDist R i z; let δ := r₀ / 128
      let lam := 128 * Λ / r₀; let ρ := r₀ / 2048
      let T_Vhat : EuclideanSpace ℝ (Fin 3) → ℂ := fun u ↦
        ∫ w, nearYukawaKernel lam (4 * δ) w •
          (((coulombPotentialWithout R Z i (z - w) : ℝ) : ℂ) *
            ψ' (z - w + particleEmbed i u))
      ContDiffOn ℝ m T_Vhat (ball 0 ρ) ∧
      ∀ {D_osc ε : ℝ}, 0 ≤ D_osc → 0 < ε → ε ≤ 1 / 8192 →
        (∀ w : Config N, ‖w‖ < 4 * δ → ∀ a : Fin 3, ∀ {s₁ s₂ : ℝ},
          s₁ ≠ 0 → s₂ ≠ 0 → |s₁| ≤ ε * r₀ → |s₂| ≤ ε * r₀ →
          ‖s₁⁻¹ • (iteratedFDeriv ℝ m (fun v ↦ ψ' (z - w + particleEmbed i v))
              (s₁ • EuclideanSpace.single a 1) -
            iteratedFDeriv ℝ m (fun v ↦ ψ' (z - w + particleEmbed i v)) 0) -
            s₂⁻¹ • (iteratedFDeriv ℝ m (fun v ↦ ψ' (z - w + particleEmbed i v))
              (s₂ • EuclideanSpace.single a 1) -
            iteratedFDeriv ℝ m (fun v ↦ ψ' (z - w + particleEmbed i v)) 0)‖ ≤
            D_osc * r₀⁻¹ ^ m * Real.exp (-κ * ‖z‖)) →
        ∀ (a : Fin 3) {s₁ s₂ : ℝ},
          s₁ ≠ 0 → s₂ ≠ 0 → |s₁| ≤ ε * r₀ → |s₂| ≤ ε * r₀ →
          ‖s₁⁻¹ • (iteratedFDeriv ℝ m T_Vhat (s₁ • EuclideanSpace.single a 1) -
              iteratedFDeriv ℝ m T_Vhat 0) -
            s₂⁻¹ • (iteratedFDeriv ℝ m T_Vhat (s₂ • EuclideanSpace.single a 1) -
              iteratedFDeriv ℝ m T_Vhat 0)‖ ≤
            K_Vhat * Λ⁻¹ * D_osc * r₀⁻¹ ^ m * Real.exp (-κ * ‖z‖))
    {θ : ℝ} (hΛ_absorb : (K_Vi * Λ⁻¹ ^ 2 + K_Vhat * Λ⁻¹) * (2 ^ m * Real.exp κ) ≤ θ)
    {M_unif : ℝ} (hM_unif_pos : 0 < M_unif)
    (hdq_unif_bd : ∀ {z : Config N}, 0 < rDist R i z → ∀ (a : Fin 3) {s : ℝ},
      s ≠ 0 → |s| ≤ rDist R i z / 4096 →
      ‖dqSingle ψ' i m z a s‖ ≤ M_unif * (rDist R i z)⁻¹ ^ m * Real.exp (-κ * ‖z‖))
    {L_coef K₁ D_2ε ε : ℝ}
    (hL_eq : L_coef = max (C_kato * Real.exp κ)
      (max (16384 * B m * 2 ^ (m - 1) * Real.exp κ) ((2 ^ m * Real.exp κ) * M_unif)))
    (hK₁_eq : K₁ = 2 * C_far + K_hold * Λ ^ (3 / 2 : ℝ) + K_rem_lip * L_coef +
      K_Vi_step * (1 + (2 ^ m * Real.exp κ) * M_unif) + 1)
    (hD_2ε_nn : 0 ≤ D_2ε)
    (hD_2ε_mem : ∀ {z' : Config N}, 0 < rDist R i z' → ∀ (a' : Fin 3) {s₁' s₂' : ℝ},
      s₁' ≠ 0 → s₂' ≠ 0 → |s₁'| ≤ 2 * ε * rDist R i z' → |s₂'| ≤ 2 * ε * rDist R i z' →
      ‖dqSingle ψ' i m z' a' s₁' - dqSingle ψ' i m z' a' s₂'‖ ≤
        D_2ε * (rDist R i z')⁻¹ ^ m * Real.exp (-κ * ‖z'‖))
    (hε : 0 < ε) (hε_le : ε ≤ 1 / 16384)
    {z : Config N} (hz : 0 < rDist R i z) (a : Fin 3) {s₁ s₂ : ℝ}
    (hs₁0 : s₁ ≠ 0) (hs₂0 : s₂ ≠ 0)
    (hs₁ : |s₁| ≤ ε * rDist R i z) (hs₂ : |s₂| ≤ ε * rDist R i z) :
    (rDist R i z) ^ m * Real.exp (κ * ‖z‖) *
        ‖dqSingle ψ' i m z a s₁ - dqSingle ψ' i m z a s₂‖ ≤
      K₁ * ε ^ (1 / 2 : ℝ) + θ * D_2ε := by
  have hΛ1 : 1 ≤ Λ := le_trans (le_max_right _ _) hΛ_far
  have hΛ_pos : 0 < Λ := lt_of_lt_of_le zero_lt_one hΛ1
  set c_sh : ℝ := 2 ^ m * Real.exp κ
  have hLcoef_nn : 0 ≤ L_coef := by
    rw [hL_eq]; exact le_max_of_le_left (mul_nonneg hCk (Real.exp_pos _).le)
  have hε_le1 : ε ≤ 1 := hε_le.trans (by norm_num)
  have hε_le_sqrt : ε ≤ ε ^ (1 / 2 : ℝ) := by
    simpa [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_ge hε hε_le1 (by norm_num : (1 / 2 : ℝ) ≤ 1)
  set r₀ := rDist R i z; set δ := r₀ / 128
  set lam := 128 * Λ / r₀; set ρ := r₀ / 2048
  have h2er_le_ρ : 2 * (ε * r₀) ≤ ρ := by dsimp [ρ]; nlinarith [hz, hε_le]
  have hs₁_rho : |s₁| < ρ := hs₁.trans_lt (by dsimp [ρ]; nlinarith [hz, hε_le])
  have hs₂_rho : |s₂| < ρ := hs₂.trans_lt (by dsimp [ρ]; nlinarith [hz, hε_le])
  have hFar_z := hFar z hz
  have hLin_z := hLin z hz
  have hVi_z := hVi z hz
  have hVhat_z := hVhat z hz
  have hsplit := bootstrap_split_dq R Z i hκ hM₀ hcont hdec hres m hΛ_pos hz
    (hFar_z.1.of_le (by exact_mod_cast (by omega : m ≤ m + 2)))
    hLin_z.1 hVi_z.1 hVhat_z.1
  let F_far : EuclideanSpace ℝ (Fin 3) → ℂ := fFarTerm R Z i E lam δ ψ' z
  let cL := continuousMultilinearCurryLeftEquiv ℝ
    (fun _ : Fin (m + 1) ↦ EuclideanSpace ℝ (Fin 3)) ℂ
  have hFfar_m : ContDiffOn ℝ 1 (iteratedFDeriv ℝ m F_far) (ball 0 ρ) :=
    contDiffOn_iteratedFDeriv_of_succ m
      (hFar_z.1.of_le (by exact_mod_cast (by omega : m + 1 ≤ m + 2)))
  have hFfar_m1 : ContDiffOn ℝ 1 (iteratedFDeriv ℝ (m + 1) F_far) (ball 0 ρ) :=
    contDiffOn_iteratedFDeriv_of_succ (m + 1) hFar_z.1
  have hFfar_lip : ∀ s : ℝ, |s| ≤ ε * r₀ →
      ‖fderiv ℝ (iteratedFDeriv ℝ m F_far) (s • EuclideanSpace.single a 1) -
          fderiv ℝ (iteratedFDeriv ℝ m F_far) 0‖ ≤
        (C_far * Λ⁻¹ * r₀⁻¹ ^ (m + 1) * Real.exp (-κ * ‖z‖)) * |s| := by
    intro s hs
    have hs_mem :
        s • EuclideanSpace.single a (1 : ℝ) ∈
          ball (0 : EuclideanSpace ℝ (Fin 3)) ρ := by
      rw [mem_ball_zero_iff, norm_smul, Real.norm_eq_abs, norm_euclideanSingle a, mul_one]
      exact hs.trans_lt (by dsimp [ρ]; nlinarith [hz, hε_le])
    have hfd_eq : ∀ u : EuclideanSpace ℝ (Fin 3),
        fderiv ℝ (iteratedFDeriv ℝ m F_far) u = cL (iteratedFDeriv ℝ (m + 1) F_far u) :=
      fun u ↦ by ext w x; simp [cL, iteratedFDeriv_succ_apply_left]
    rw [hfd_eq _, hfd_eq 0, ← cL.map_sub, cL.norm_map]
    have hmvt := mvt_norm_sub_zero_smul_le (by positivity : 0 < ρ) hFfar_m1
      (fun u hu ↦ by
        rw [norm_fderiv_iteratedFDeriv]
        exact hFar_z.2 u hu) hs_mem
    simpa [norm_euclideanSingle a] using hmvt
  have hFfar_osc :=
    (norm_diffQuot_sub_diffQuot_of_fderiv_lip_le (by positivity : 0 < ε * r₀)
      (by positivity) (hFfar_m.mono (ball_subset_ball h2er_le_ρ)) a hFfar_lip
      hs₁0 hs₂0 hs₁ hs₂).trans (by
      have hpow : r₀⁻¹ ^ (m + 1) * (ε * r₀) = ε * r₀⁻¹ ^ m := by
        rw [pow_succ']; field_simp [hz.ne']
      have hΛinv1 : Λ⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hΛ1
      calc 2 * (C_far * Λ⁻¹ * r₀⁻¹ ^ (m + 1) * Real.exp (-κ * ‖z‖)) *
            (ε * r₀)
          = 2 * C_far * Λ⁻¹ * (r₀⁻¹ ^ (m + 1) * (ε * r₀)) *
              Real.exp (-κ * ‖z‖) := by ring
        _ = 2 * C_far * Λ⁻¹ * ε * r₀⁻¹ ^ m * Real.exp (-κ * ‖z‖) := by
            rw [hpow]; ring
        _ ≤ 2 * C_far * 1 * ε ^ (1 / 2 : ℝ) * r₀⁻¹ ^ m *
              Real.exp (-κ * ‖z‖) := by gcongr
        _ = 2 * C_far * r₀⁻¹ ^ m * Real.exp (-κ * ‖z‖) *
              ε ^ (1 / 2 : ℝ) := by ring)
  let L₂ : ℝ := L_coef * r₀⁻¹ ^ m * Real.exp (-κ * ‖z‖)
  have hL₂_nn : 0 ≤ L₂ := by positivity
  have hL₂_bd :
      ∀ w : Config N, ‖w‖ < 17 * δ → ∀ a' : Fin 3, ∀ s : ℝ, |s| < ρ →
      ‖iteratedFDeriv ℝ m (fun v ↦ ψ' (z - w + particleEmbed i v))
            (s • EuclideanSpace.single a' 1) -
          iteratedFDeriv ℝ m (fun v ↦ ψ' (z - w + particleEmbed i v)) 0‖ ≤
        L₂ * |s| := fun w hw a' s hs ↦ by
    have hbd := bootstrap_L2_shift_bd R i hκ hCk hLip hIH hM_unif_pos hdq_unif_bd hz hw a' hs
    rwa [← hL_eq] at hbd
  have hTlin_osc :=
    (hLin_z.2 hL₂_nn hL₂_bd hε (hε_le.trans (by norm_num))
      a hs₁0 hs₂0 hs₁ hs₂).trans (by
      have hif : (if m = 0 then (0 : ℝ) else K_rem_lip * r₀⁻¹ * L₂ * (ε * r₀)) ≤
          K_rem_lip * L_coef * r₀⁻¹ ^ m * Real.exp (-κ * ‖z‖) *
            ε ^ (1 / 2 : ℝ) := by
        split_ifs
        · positivity
        · have hr1 : r₀⁻¹ * (ε * r₀) = ε := by field_simp [hz.ne']
          calc K_rem_lip * r₀⁻¹ *
                (L_coef * r₀⁻¹ ^ m * Real.exp (-κ * ‖z‖)) * (ε * r₀)
              = K_rem_lip * L_coef * r₀⁻¹ ^ m * Real.exp (-κ * ‖z‖) *
                  (r₀⁻¹ * (ε * r₀)) := by ring
            _ = K_rem_lip * L_coef * r₀⁻¹ ^ m * Real.exp (-κ * ‖z‖) * ε := by
                rw [hr1]
            _ ≤ K_rem_lip * L_coef * r₀⁻¹ ^ m * Real.exp (-κ * ‖z‖) *
                  ε ^ (1 / 2 : ℝ) := by gcongr
      calc K_hold * Λ ^ (3 / 2 : ℝ) * r₀⁻¹ ^ m * Real.exp (-κ * ‖z‖) *
              ε ^ (1 / 2 : ℝ) +
            (if m = 0 then (0 : ℝ) else K_rem_lip * r₀⁻¹ * L₂ * (ε * r₀))
          ≤ (K_hold * Λ ^ (3 / 2 : ℝ) + K_rem_lip * L_coef) * r₀⁻¹ ^ m *
              Real.exp (-κ * ‖z‖) * ε ^ (1 / 2 : ℝ) := by linarith only [hif])
  have hshift_geom : ∀ w : Config N, ‖w‖ < 4 * δ →
      r₀ / 2 < rDist R i (z - w) ∧
      Real.exp (-κ * ‖z - w‖) ≤ Real.exp κ * Real.exp (-κ * ‖z‖) ∧
      (rDist R i (z - w))⁻¹ ^ m ≤ 2 ^ m * r₀⁻¹ ^ m := fun w hw ↦ by
    have hw' : ‖w‖ < 17 * (r₀ / 128) := by dsimp [δ] at hw; linarith
    have hrzw := (rDist_shift_gt_half R i hz hw'
      (mem_ball_self (by positivity : 0 < ρ) :
        (0 : EuclideanSpace ℝ (Fin 3)) ∈ ball 0 ρ)).2.1
    refine ⟨hrzw, exp_neg_sub_le hκ.le (by dsimp [δ] at hw; linarith [rDist_le_one R i z]),
      inv_rDist_pow_le R i hz hrzw m⟩
  have hM_shift_2e : ∀ w : Config N, ‖w‖ < 4 * δ → ∀ a' : Fin 3,
      ∀ s : ℝ, s ≠ 0 → |s| ≤ 2 * (ε * r₀) →
      ‖s⁻¹ • (iteratedFDeriv ℝ m (fun v ↦ ψ' (z - w + particleEmbed i v))
            (s • EuclideanSpace.single a' 1) -
          iteratedFDeriv ℝ m (fun v ↦ ψ' (z - w + particleEmbed i v)) 0)‖ ≤
        (c_sh * M_unif) * r₀⁻¹ ^ m * Real.exp (-κ * ‖z‖) := by
    intro w hw a' s hs0 hs
    obtain ⟨hrzw, hexp_zw, hinv⟩ := hshift_geom w hw
    have hs_zw : |s| ≤ rDist R i (z - w) / 4096 := hs.trans (by nlinarith only [hz, hε_le, hrzw])
    have hbd := hdq_unif_bd (lt_trans (by positivity) hrzw) a' hs0 hs_zw
    rw [dqSingle_shift_eq]
    have h1 : M_unif * (rDist R i (z - w))⁻¹ ^ m * Real.exp (-κ * ‖z - w‖) ≤
        M_unif * (2 ^ m * r₀⁻¹ ^ m) * (Real.exp κ * Real.exp (-κ * ‖z‖)) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hinv hM_unif_pos.le) hexp_zw
        (Real.exp_pos _).le (by positivity)
    exact (hbd.trans h1).trans_eq (by dsimp [c_sh]; ring)
  have hD_shift_e :
      ∀ w : Config N, ‖w‖ < 4 * δ → ∀ a' : Fin 3, ∀ {s₁' s₂' : ℝ},
      s₁' ≠ 0 → s₂' ≠ 0 → |s₁'| ≤ ε * r₀ → |s₂'| ≤ ε * r₀ →
      ‖s₁'⁻¹ • (iteratedFDeriv ℝ m (fun v ↦ ψ' (z - w + particleEmbed i v))
            (s₁' • EuclideanSpace.single a' 1) -
            iteratedFDeriv ℝ m (fun v ↦ ψ' (z - w + particleEmbed i v)) 0) -
          s₂'⁻¹ • (iteratedFDeriv ℝ m (fun v ↦ ψ' (z - w + particleEmbed i v))
            (s₂' • EuclideanSpace.single a' 1) -
            iteratedFDeriv ℝ m (fun v ↦ ψ' (z - w + particleEmbed i v)) 0)‖ ≤
        (c_sh * D_2ε) * r₀⁻¹ ^ m * Real.exp (-κ * ‖z‖) := by
    intro w hw a' s₁' s₂' hs₁'0 hs₂'0 hs₁' hs₂'
    obtain ⟨hrzw, hexp_zw, hinv⟩ := hshift_geom w hw
    have hs₁_zw : |s₁'| ≤ 2 * ε * rDist R i (z - w) := hs₁'.trans (by nlinarith only [hε, hrzw])
    have hs₂_zw : |s₂'| ≤ 2 * ε * rDist R i (z - w) := hs₂'.trans (by nlinarith only [hε, hrzw])
    have hbd := hD_2ε_mem (lt_trans (by positivity) hrzw) a' hs₁'0 hs₂'0 hs₁_zw hs₂_zw
    rw [dqSingle_shift_eq, dqSingle_shift_eq]
    have h1 : D_2ε * (rDist R i (z - w))⁻¹ ^ m * Real.exp (-κ * ‖z - w‖) ≤
        D_2ε * (2 ^ m * r₀⁻¹ ^ m) * (Real.exp κ * Real.exp (-κ * ‖z‖)) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hinv hD_2ε_nn) hexp_zw
        (Real.exp_pos _).le (by positivity)
    exact (hbd.trans h1).trans_eq (by dsimp [c_sh]; ring)
  have hTVi_osc := hVi_z.2 (M_bd := c_sh * M_unif) (D_osc := c_sh * D_2ε)
    (by positivity) (by positivity) hε (hε_le.trans (by norm_num))
    hM_shift_2e hD_shift_e a hs₁0 hs₂0 hs₁ hs₂
  have hTVhat_osc := hVhat_z.2 (D_osc := c_sh * D_2ε)
    (by positivity) hε (hε_le.trans (by norm_num)) hD_shift_e a hs₁0 hs₂0 hs₁ hs₂
  have hdiff_dq : ‖dqSingle ψ' i m z a s₁ - dqSingle ψ' i m z a s₂‖ ≤
      (K₁ * ε ^ (1 / 2 : ℝ) + θ * D_2ε) *
        r₀⁻¹ ^ m * Real.exp (-κ * ‖z‖) := by
    rw [hsplit a hs₁0 hs₁_rho, hsplit a hs₂0 hs₂_rho]
    rw [show ∀ a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂ :
          EuclideanSpace ℝ (Fin 3) [×m]→L[ℝ] ℂ,
        (a₁ + b₁ - c₁ - d₁) - (a₂ + b₂ - c₂ - d₂) =
          (a₁ - a₂) + (b₁ - b₂) - (c₁ - c₂) - (d₁ - d₂) from
        fun _ _ _ _ _ _ _ _ ↦ by abel]
    refine ((norm_sub_le _ _).trans (add_le_add ((norm_sub_le _ _).trans
      (add_le_add ((norm_add_le _ _).trans (add_le_add hFfar_osc hTlin_osc)) hTVi_osc))
        hTVhat_osc)).trans ?_
    have hVi_c : K_Vi_step * (1 + c_sh * M_unif) * ε ≤
        K_Vi_step * (1 + c_sh * M_unif) * ε ^ (1 / 2 : ℝ) := by gcongr
    have h_abs : (K_Vi * Λ⁻¹ ^ 2 + K_Vhat * Λ⁻¹) * c_sh * D_2ε ≤ θ * D_2ε := by
      nlinarith only [hΛ_absorb, hD_2ε_nn]
    have hr_nn : 0 ≤ r₀⁻¹ ^ m * Real.exp (-κ * ‖z‖) := by positivity
    calc 2 * C_far * r₀⁻¹ ^ m * Real.exp (-κ * ‖z‖) * ε ^ (1 / 2 : ℝ) +
          (K_hold * Λ ^ (3 / 2 : ℝ) + K_rem_lip * L_coef) * r₀⁻¹ ^ m *
            Real.exp (-κ * ‖z‖) * ε ^ (1 / 2 : ℝ) +
          (K_Vi_step * (1 + c_sh * M_unif) * ε +
            K_Vi * Λ⁻¹ ^ 2 * (c_sh * D_2ε)) *
              r₀⁻¹ ^ m * Real.exp (-κ * ‖z‖) +
          K_Vhat * Λ⁻¹ * (c_sh * D_2ε) * r₀⁻¹ ^ m * Real.exp (-κ * ‖z‖)
        = (2 * C_far * ε ^ (1 / 2 : ℝ) +
            (K_hold * Λ ^ (3 / 2 : ℝ) + K_rem_lip * L_coef) * ε ^ (1 / 2 : ℝ) +
            K_Vi_step * (1 + c_sh * M_unif) * ε +
            (K_Vi * Λ⁻¹ ^ 2 + K_Vhat * Λ⁻¹) * c_sh * D_2ε) *
              (r₀⁻¹ ^ m * Real.exp (-κ * ‖z‖)) := by ring
      _ ≤ (K₁ * ε ^ (1 / 2 : ℝ) + θ * D_2ε) *
            (r₀⁻¹ ^ m * Real.exp (-κ * ‖z‖)) := by
          refine mul_le_mul_of_nonneg_right ?_ hr_nn
          rw [hK₁_eq]
          nlinarith only [hVi_c, h_abs, rpow_nonneg hε.le (1 / 2 : ℝ)]
      _ = (K₁ * ε ^ (1 / 2 : ℝ) + θ * D_2ε) * r₀⁻¹ ^ m * Real.exp (-κ * ‖z‖) := by ring
  exact mul_pow_exp_le_of_le hz m hdiff_dq

/-- Cauchy oscillation bound `K₂ * ε^(1/2) * r₀⁻¹ ^ m * exp (-κ * ‖z‖)` for `dqSingle`
via scale-doubling contraction. -/
lemma bootstrap_dq_cauchy_bound {N M : ℕ}
    (R : Fin M → EuclideanSpace ℝ (Fin 3)) (Z : Fin M → ℝ) (i : Fin N)
    {E κ C_kato M₀ : ℝ} (hκ : 0 < κ) (hCk : 0 ≤ C_kato) (hM₀ : 0 ≤ M₀)
    {ψ' : Config N → ℂ} (hcont : Continuous ψ')
    (hdec : ∀ y, ‖ψ' y‖ ≤ M₀ * Real.exp (-κ * ‖y‖))
    (hLip : ∀ x y, ‖x - y‖ ≤ 1 →
      ‖ψ' x - ψ' y‖ ≤ C_kato * Real.exp (-κ * ‖x‖) * ‖x - y‖)
    (hres : ∀ lam > 0, ∀ x : Config N, ψ' x = yukawaConv lam
      (fun y ↦ ((lam ^ 2 + E - coulombPotential R Z y : ℝ) : ℂ) * ψ' y) x)
    {m : ℕ} {B : ℕ → ℝ} (hIH : SingleParticleBound R i κ ψ' m B)
    {Λ : ℝ} (hΛ_far : max (8 * κ + |E| + 1) 1 ≤ Λ)
    {C_far : ℝ} (hCfar_nn : 0 ≤ C_far)
    (hFar : ∀ z : Config N, 0 < rDist R i z →
      let r₀ := rDist R i z; let δ := r₀ / 128
      let lam := 128 * Λ / r₀; let ρ := r₀ / 2048
      let g_far : Config N → ℂ := fun y ↦
        ((lam ^ 2 + E : ℝ) : ℂ) *
            ((1 - radialCutoff (16 * δ) (z - y)) • (ψ' y - ψ' z)) -
          ((coulombPotential R Z y : ℝ) : ℂ) * ψ' y
      let F_far : EuclideanSpace ℝ (Fin 3) → ℂ := fun u ↦
        ∫ y, farYukawaKernel lam (4 * δ) (z + particleEmbed i u - y) • g_far y
      ContDiffOn ℝ (m + 2) F_far (ball 0 ρ) ∧
      ∀ u ∈ ball 0 ρ,
        ‖iteratedFDeriv ℝ (m + 2) F_far u‖ ≤
          C_far * Λ⁻¹ * r₀⁻¹ ^ (m + 1) * Real.exp (-κ * ‖z‖))
    {K_hold K_rem_lip : ℝ} (hKh_nn : 0 ≤ K_hold) (hKrl_nn : 0 ≤ K_rem_lip)
    (hLin : ∀ z : Config N, 0 < rDist R i z →
      let r₀ := rDist R i z; let δ := r₀ / 128
      let lam := 128 * Λ / r₀; let ρ := r₀ / 2048
      let g_lin : Config N → ℂ := fun y ↦ radialCutoff (16 * δ) (z - y) • (ψ' y - ψ' z)
      let T_lin : EuclideanSpace ℝ (Fin 3) → ℂ := fun u ↦ ((lam ^ 2 + E : ℝ) : ℂ) *
        ∫ w, yukawaKernel lam w • g_lin (z - w + particleEmbed i u)
      ContDiffOn ℝ m T_lin (ball 0 ρ) ∧
      ∀ {L₂ : ℝ}, 0 ≤ L₂ →
        (∀ w : Config N, ‖w‖ < 17 * δ → ∀ a : Fin 3, ∀ s : ℝ, |s| < ρ →
          ‖iteratedFDeriv ℝ m (fun v ↦ ψ' (z - w + particleEmbed i v))
              (s • EuclideanSpace.single a 1) -
            iteratedFDeriv ℝ m (fun v ↦ ψ' (z - w + particleEmbed i v)) 0‖ ≤ L₂ * |s|) →
        ∀ {ε : ℝ}, 0 < ε → ε ≤ 1 / 4096 → ∀ (a : Fin 3) {s₁ s₂ : ℝ},
          s₁ ≠ 0 → s₂ ≠ 0 → |s₁| ≤ ε * r₀ → |s₂| ≤ ε * r₀ →
          ‖s₁⁻¹ • (iteratedFDeriv ℝ m T_lin (s₁ • EuclideanSpace.single a 1) -
              iteratedFDeriv ℝ m T_lin 0) -
            s₂⁻¹ • (iteratedFDeriv ℝ m T_lin (s₂ • EuclideanSpace.single a 1) -
              iteratedFDeriv ℝ m T_lin 0)‖ ≤
            (K_hold * Λ ^ (3 / 2 : ℝ) * r₀⁻¹ ^ m * Real.exp (-κ * ‖z‖)) *
              ε ^ (1 / 2 : ℝ) +
            (if m = 0 then 0 else K_rem_lip * r₀⁻¹ * L₂ * (ε * r₀)))
    {K_Vi K_Vi_step : ℝ} (hKVi_nn : 0 ≤ K_Vi) (hKVis_nn : 0 ≤ K_Vi_step)
    (hVi : ∀ z : Config N, 0 < rDist R i z →
      let r₀ := rDist R i z; let δ := r₀ / 128
      let lam := 128 * Λ / r₀; let ρ := r₀ / 2048
      let g_Vi : Config N → ℂ := fun y ↦
        radialCutoff (16 * δ) (z - y) • (((particlePotential R Z i y : ℝ) : ℂ) * ψ' y)
      let T_Vi : EuclideanSpace ℝ (Fin 3) → ℂ := fun u ↦
        ∫ w, nearYukawaKernel lam (4 * δ) w • g_Vi (z - w + particleEmbed i u)
      ContDiffOn ℝ m T_Vi (ball 0 ρ) ∧
      ∀ {M_bd D_osc ε : ℝ}, 0 ≤ M_bd → 0 ≤ D_osc → 0 < ε → ε ≤ 1 / 8192 →
        (∀ w : Config N, ‖w‖ < 4 * δ → ∀ a : Fin 3, ∀ s : ℝ,
          s ≠ 0 → |s| ≤ 2 * (ε * r₀) →
          ‖s⁻¹ • (iteratedFDeriv ℝ m (fun v ↦ ψ' (z - w + particleEmbed i v))
              (s • EuclideanSpace.single a 1) -
            iteratedFDeriv ℝ m (fun v ↦ ψ' (z - w + particleEmbed i v)) 0)‖ ≤
            M_bd * r₀⁻¹ ^ m * Real.exp (-κ * ‖z‖)) →
        (∀ w : Config N, ‖w‖ < 4 * δ → ∀ a : Fin 3, ∀ {s₁ s₂ : ℝ},
          s₁ ≠ 0 → s₂ ≠ 0 → |s₁| ≤ ε * r₀ → |s₂| ≤ ε * r₀ →
          ‖s₁⁻¹ • (iteratedFDeriv ℝ m (fun v ↦ ψ' (z - w + particleEmbed i v))
              (s₁ • EuclideanSpace.single a 1) -
            iteratedFDeriv ℝ m (fun v ↦ ψ' (z - w + particleEmbed i v)) 0) -
            s₂⁻¹ • (iteratedFDeriv ℝ m (fun v ↦ ψ' (z - w + particleEmbed i v))
              (s₂ • EuclideanSpace.single a 1) -
            iteratedFDeriv ℝ m (fun v ↦ ψ' (z - w + particleEmbed i v)) 0)‖ ≤
            D_osc * r₀⁻¹ ^ m * Real.exp (-κ * ‖z‖)) →
        ∀ (a : Fin 3) {s₁ s₂ : ℝ},
          s₁ ≠ 0 → s₂ ≠ 0 → |s₁| ≤ ε * r₀ → |s₂| ≤ ε * r₀ →
          ‖s₁⁻¹ • (iteratedFDeriv ℝ m T_Vi (s₁ • EuclideanSpace.single a 1) -
              iteratedFDeriv ℝ m T_Vi 0) -
            s₂⁻¹ • (iteratedFDeriv ℝ m T_Vi (s₂ • EuclideanSpace.single a 1) -
              iteratedFDeriv ℝ m T_Vi 0)‖ ≤
            (K_Vi_step * (1 + M_bd) * ε + K_Vi * Λ⁻¹ ^ 2 * D_osc) *
              r₀⁻¹ ^ m * Real.exp (-κ * ‖z‖))
    {K_Vhat : ℝ} (hKVhat_nn : 0 ≤ K_Vhat)
    (hVhat : ∀ z : Config N, 0 < rDist R i z →
      let r₀ := rDist R i z; let δ := r₀ / 128
      let lam := 128 * Λ / r₀; let ρ := r₀ / 2048
      let T_Vhat : EuclideanSpace ℝ (Fin 3) → ℂ := fun u ↦
        ∫ w, nearYukawaKernel lam (4 * δ) w •
          (((coulombPotentialWithout R Z i (z - w) : ℝ) : ℂ) *
            ψ' (z - w + particleEmbed i u))
      ContDiffOn ℝ m T_Vhat (ball 0 ρ) ∧
      ∀ {D_osc ε : ℝ}, 0 ≤ D_osc → 0 < ε → ε ≤ 1 / 8192 →
        (∀ w : Config N, ‖w‖ < 4 * δ → ∀ a : Fin 3, ∀ {s₁ s₂ : ℝ},
          s₁ ≠ 0 → s₂ ≠ 0 → |s₁| ≤ ε * r₀ → |s₂| ≤ ε * r₀ →
          ‖s₁⁻¹ • (iteratedFDeriv ℝ m (fun v ↦ ψ' (z - w + particleEmbed i v))
              (s₁ • EuclideanSpace.single a 1) -
            iteratedFDeriv ℝ m (fun v ↦ ψ' (z - w + particleEmbed i v)) 0) -
            s₂⁻¹ • (iteratedFDeriv ℝ m (fun v ↦ ψ' (z - w + particleEmbed i v))
              (s₂ • EuclideanSpace.single a 1) -
            iteratedFDeriv ℝ m (fun v ↦ ψ' (z - w + particleEmbed i v)) 0)‖ ≤
            D_osc * r₀⁻¹ ^ m * Real.exp (-κ * ‖z‖)) →
        ∀ (a : Fin 3) {s₁ s₂ : ℝ},
          s₁ ≠ 0 → s₂ ≠ 0 → |s₁| ≤ ε * r₀ → |s₂| ≤ ε * r₀ →
          ‖s₁⁻¹ • (iteratedFDeriv ℝ m T_Vhat (s₁ • EuclideanSpace.single a 1) -
              iteratedFDeriv ℝ m T_Vhat 0) -
            s₂⁻¹ • (iteratedFDeriv ℝ m T_Vhat (s₂ • EuclideanSpace.single a 1) -
              iteratedFDeriv ℝ m T_Vhat 0)‖ ≤
            K_Vhat * Λ⁻¹ * D_osc * r₀⁻¹ ^ m * Real.exp (-κ * ‖z‖))
    {θ : ℝ} (hθ : θ < 1 / 2)
    (hΛ_absorb : (K_Vi * Λ⁻¹ ^ 2 + K_Vhat * Λ⁻¹) * (2 ^ m * Real.exp κ) ≤ θ)
    {M_unif : ℝ} (hM_unif_pos : 0 < M_unif)
    (hdq_unif_bd : ∀ {z : Config N}, 0 < rDist R i z → ∀ (a : Fin 3) {s : ℝ},
      s ≠ 0 → |s| ≤ rDist R i z / 4096 →
      ‖dqSingle ψ' i m z a s‖ ≤ M_unif * (rDist R i z)⁻¹ ^ m * Real.exp (-κ * ‖z‖)) :
    ∃ K₂ > 0, ∀ {ε : ℝ} {z : Config N}, 0 < ε → ε ≤ 1 / 8192 → 0 < rDist R i z →
      ∀ (a : Fin 3) {s₁ s₂ : ℝ}, s₁ ≠ 0 → s₂ ≠ 0 →
      |s₁| ≤ ε * rDist R i z → |s₂| ≤ ε * rDist R i z →
      ‖dqSingle ψ' i m z a s₁ - dqSingle ψ' i m z a s₂‖ ≤
        K₂ * ε ^ (1 / 2 : ℝ) * (rDist R i z)⁻¹ ^ m * Real.exp (-κ * ‖z‖) := by
  have hΛ1 : 1 ≤ Λ := le_trans (le_max_right _ _) hΛ_far
  have hΛ_pos : 0 < Λ := lt_of_lt_of_le zero_lt_one hΛ1
  have hθ_nn : 0 ≤ θ := le_trans (by positivity) hΛ_absorb
  have h12θ_pos : 0 < 1 - 2 * θ := by linarith only [hθ]
  set c_sh : ℝ := 2 ^ m * Real.exp κ
  let D_set (ε : ℝ) : Set ℝ :=
    { y : ℝ | ∃ (x : Config N) (a : Fin 3) (s₁ s₂ : ℝ),
      0 < rDist R i x ∧ s₁ ≠ 0 ∧ s₂ ≠ 0 ∧
      |s₁| ≤ ε * rDist R i x ∧ |s₂| ≤ ε * rDist R i x ∧
      y = (rDist R i x) ^ m * Real.exp (κ * ‖x‖) *
        ‖dqSingle ψ' i m x a s₁ - dqSingle ψ' i m x a s₂‖ }
  let D (ε : ℝ) : ℝ := max 0 (sSup (D_set ε))
  have hD_nn : ∀ ε, 0 ≤ D ε := fun ε ↦ le_max_left _ _
  have hD_elt :
      ∀ {ε : ℝ}, 0 < ε → ε ≤ 1 / 8192 → ∀ y ∈ D_set ε, y ≤ 2 * M_unif := by
    rintro ε _ hε_le y ⟨x, a, s₁, s₂, hx, hs₁0, hs₂0, hs₁, hs₂, rfl⟩
    have h1 := hdq_unif_bd hx a hs₁0 (hs₁.trans (by nlinarith [hx]))
    have h2 := hdq_unif_bd hx a hs₂0 (hs₂.trans (by nlinarith [hx]))
    have hdiff : ‖dqSingle ψ' i m x a s₁ - dqSingle ψ' i m x a s₂‖ ≤
        2 * M_unif * (rDist R i x)⁻¹ ^ m * Real.exp (-κ * ‖x‖) :=
      (norm_sub_le _ _).trans (by linarith only [h1, h2])
    exact mul_pow_exp_le_of_le hx m hdiff
  have hD_bdd : ∀ {ε : ℝ}, 0 < ε → ε ≤ 1 / 8192 → BddAbove (D_set ε) :=
    fun hε hε_le ↦ ⟨2 * M_unif, hD_elt hε hε_le⟩
  have hD_le_2M : ∀ {ε : ℝ}, 0 < ε → ε ≤ 1 / 8192 → D ε ≤ 2 * M_unif :=
    fun {ε} hε hε_le ↦ by
    refine max_le (by positivity) ?_
    by_cases hne : (D_set ε).Nonempty
    · exact csSup_le hne (hD_elt hε hε_le)
    · rw [Set.not_nonempty_iff_eq_empty.mp hne, Real.sSup_empty]; positivity
  have hD_le_of_mem : ∀ {ε : ℝ} {z : Config N},
      0 < ε → ε ≤ 1 / 8192 → 0 < rDist R i z →
      ∀ (a : Fin 3) {s₁ s₂ : ℝ}, s₁ ≠ 0 → s₂ ≠ 0 →
        |s₁| ≤ ε * rDist R i z → |s₂| ≤ ε * rDist R i z →
      ‖dqSingle ψ' i m z a s₁ - dqSingle ψ' i m z a s₂‖ ≤
        D ε * (rDist R i z)⁻¹ ^ m * Real.exp (-κ * ‖z‖) := by
    intro ε z hε hε_le hz a s₁ s₂ hs₁0 hs₂0 hs₁ hs₂
    have hmem :
        (rDist R i z) ^ m * Real.exp (κ * ‖z‖) *
          ‖dqSingle ψ' i m z a s₁ - dqSingle ψ' i m z a s₂‖ ∈ D_set ε :=
      ⟨z, a, s₁, s₂, hz, hs₁0, hs₂0, hs₁, hs₂, rfl⟩
    exact le_mul_inv_pow_exp_of_mul_le hz m
      ((le_csSup (hD_bdd hε hε_le) hmem).trans (le_max_right 0 _))
  let L_coef : ℝ := max (C_kato * Real.exp κ)
    (max (16384 * B m * 2 ^ (m - 1) * Real.exp κ) (c_sh * M_unif))
  have hBm_pos : 0 < B m := (hIH.2 m le_rfl).1
  have hLcoef_nn : 0 ≤ L_coef := by positivity
  let K₁ : ℝ := 2 * C_far + K_hold * Λ ^ (3 / 2 : ℝ) + K_rem_lip * L_coef +
    K_Vi_step * (1 + c_sh * M_unif) + 1
  have hK₁_pos : 0 < K₁ := by positivity
  have hD_step : ∀ {ε : ℝ}, 0 < ε → ε ≤ 1 / 16384 →
      D ε ≤ K₁ * ε ^ (1 / 2 : ℝ) + θ * D (2 * ε) := by
    intro ε hε hε_le
    have h2ε : 0 < 2 * ε := by positivity
    have h2ε_le : 2 * ε ≤ 1 / 8192 := by linarith
    refine max_le (by have := hD_nn (2 * ε); positivity) ?_
    by_cases hne : (D_set ε).Nonempty
    · refine csSup_le hne ?_
      rintro y ⟨z, a, s₁, s₂, hz, hs₁0, hs₂0, hs₁, hs₂, rfl⟩
      exact bootstrap_dq_cauchy_pt R Z i hκ hCk hM₀ hcont hdec hLip hres hIH hΛ_far
        hCfar_nn hFar hKrl_nn hLin hKVis_nn hVi hVhat hΛ_absorb hM_unif_pos
        hdq_unif_bd rfl rfl (hD_nn (2 * ε))
        (fun {z'} hz' a' {s₁' s₂'} hs₁'0 hs₂'0 hs₁' hs₂' ↦
          hD_le_of_mem h2ε h2ε_le hz' a' hs₁'0 hs₂'0
            (by linarith only [hs₁']) (by linarith only [hs₂']))
        hε hε_le hz a hs₁0 hs₂0 hs₁ hs₂
    · rw [Set.not_nonempty_iff_eq_empty.mp hne, Real.sSup_empty]
      have := hD_nn (2 * ε); positivity
  let K₂ : ℝ := max (K₁ / (1 - 2 * θ)) (2 * M_unif * Real.sqrt 16384)
  have hK₂_pos : 0 < K₂ := by positivity
  have hD_large : ∀ {ε : ℝ}, 1 / 16384 ≤ ε → ε ≤ 1 / 8192 →
      D ε ≤ K₂ * ε ^ (1 / 2 : ℝ) := fun {ε} hge hε_le ↦ by
    have hε : 0 < ε := lt_of_lt_of_le (by norm_num) hge
    have hsqrt_le : 1 / Real.sqrt 16384 ≤ ε ^ (1 / 2 : ℝ) := by
      rw [← Real.sqrt_eq_rpow, one_div, ← Real.sqrt_inv]
      exact Real.sqrt_le_sqrt (by linarith only [hge])
    calc D ε ≤ 2 * M_unif := hD_le_2M hε hε_le
      _ = (2 * M_unif * Real.sqrt 16384) * (1 / Real.sqrt 16384) := by
          field_simp [(Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 16384)).ne']
      _ ≤ K₂ * ε ^ (1 / 2 : ℝ) :=
          mul_le_mul (le_max_right _ _) hsqrt_le (by positivity) hK₂_pos.le
  have hD_iter : ∀ n : ℕ, ∀ {ε : ℝ}, 0 < ε → ε ≤ 1 / 8192 →
      (1 : ℝ) / ((2 : ℝ) ^ n * 8192) ≤ ε → D ε ≤ K₂ * ε ^ (1 / 2 : ℝ) := by
    intro n; induction n with
    | zero =>
      intro ε hε hε_le hge
      simp only [pow_zero, one_mul] at hge
      exact hD_large (by linarith) hε_le
    | succ n ih =>
      intro ε hε hε_le hge
      by_cases hbig : 1 / 16384 < ε
      · exact hD_large hbig.le hε_le
      · push Not at hbig
        have h2ε_ge : (1 : ℝ) / ((2 : ℝ) ^ n * 8192) ≤ 2 * ε := by
          rw [pow_succ'] at hge
          have hpos2 : (0 : ℝ) < (2 : ℝ) ^ n * 8192 := by positivity
          rw [div_le_iff₀ hpos2]
          rw [div_le_iff₀ (by positivity : (0 : ℝ) < 2 * (2 : ℝ) ^ n * 8192)] at hge
          linarith
        have hih := ih (by positivity : 0 < 2 * ε) (by linarith) h2ε_ge
        have h2ε_rpow : (2 * ε) ^ (1 / 2 : ℝ) = Real.sqrt 2 * ε ^ (1 / 2 : ℝ) := by
          rw [mul_rpow (by norm_num) hε.le, Real.sqrt_eq_rpow]
        have hsqrt2 : Real.sqrt 2 ≤ 2 := by rw [Real.sqrt_le_iff]; constructor <;> norm_num
        have hK1_le : K₁ ≤ (1 - 2 * θ) * K₂ := by
          have h := (div_le_iff₀ h12θ_pos).mp
            (le_max_left (K₁ / (1 - 2 * θ)) (2 * M_unif * Real.sqrt 16384))
          exact h.trans_eq (mul_comm _ _)
        calc D ε ≤ K₁ * ε ^ (1 / 2 : ℝ) + θ * D (2 * ε) := hD_step hε hbig
          _ ≤ K₁ * ε ^ (1 / 2 : ℝ) +
                θ * (K₂ * (Real.sqrt 2 * ε ^ (1 / 2 : ℝ))) := by
              rw [h2ε_rpow] at hih; gcongr
          _ ≤ ((1 - 2 * θ) * K₂) * ε ^ (1 / 2 : ℝ) +
                θ * (K₂ * (2 * ε ^ (1 / 2 : ℝ))) := by gcongr
          _ = K₂ * ε ^ (1 / 2 : ℝ) := by ring
  have hD_bound : ∀ {ε : ℝ}, 0 < ε → ε ≤ 1 / 8192 →
      D ε ≤ K₂ * ε ^ (1 / 2 : ℝ) := fun {ε} hε hε_le ↦ by
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (show 0 < 8192 * ε by positivity)
    have hn2 : (n : ℝ) + 1 ≤ (2 : ℝ) ^ n := by exact_mod_cast Nat.lt_two_pow_self (n := n)
    have hge : (1 : ℝ) / ((2 : ℝ) ^ n * 8192) ≤ ε := by
      have h2 : (1 : ℝ) / (2 : ℝ) ^ n < 8192 * ε :=
        (one_div_le_one_div_of_le (by positivity) hn2).trans_lt hn
      rw [div_lt_iff₀ (by positivity : (0 : ℝ) < 2 ^ n)] at h2
      rw [div_le_iff₀ (by positivity : (0 : ℝ) < 2 ^ n * 8192)]; linarith
    exact hD_iter n hε hε_le hge
  exact ⟨K₂, hK₂_pos, fun {ε z} hε hε_le hz a {s₁ s₂} hs₁0 hs₂0 hs₁ hs₂ ↦
    (hD_le_of_mem hε hε_le hz a hs₁0 hs₂0 hs₁ hs₂).trans (by
      have := hD_bound hε hε_le; gcongr)⟩

end DerivativeBootstrapStep

end PaperLib.Analysis.PDE.CoulombEigenfunction
