/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.PDE.CoulombEigenfunction.NearFarSplit
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Leading Term and Dominated Differentiation for Near-Linear Yukawa Integrals

Provides $C^m$ dominated-differentiation estimates and leading global Yukawa convolution
estimates for localized single-particle difference quotients
$g_{\mathrm{lin}}(y) = \chi_\delta(z - y) (\psi'(y) - \psi'(z))$ and their leading $m$-th
derivative approximations, supporting single-particle derivative bounds for multi-center
Coulomb eigenfunctions.

All results are proved unconditionally under standard Lean axioms.

## Main declarations

* `nearLinBndCoef`, `nearLinBndCoef_def`, `nearLinBndCoef_nonneg`: derivative-order coefficient
  envelope for the near-linear difference quotient.
* `norm_iteratedFDeriv_radialCutoff_sub_embed_le`, `near_lin_phi1_bd`: scale-generalized
  derivative bounds for the shifted radial cutoff $v \mapsto \chi_\delta(w - e_i(v))$.
* `near_lin_norm_sub_ge`: support separation outside $\{w : \delta + \rho \le \|w\|\}$.
* `near_lin_phi2_cd_bd`: $C^m$ regularity and derivative bounds for shifted differences
  $v \mapsto \psi'(z - w + e_i(v)) - \psi'(z)$ on `ball 0 ρ`.
* `near_lin_g_iteratedFDeriv_le`, `near_lin_int_aestronglyMeasurable`, `near_lin_int_contDiffOn`,
  `near_lin_int_iteratedFDeriv_eq`: dominated $C^m$ regularity and differentiation under the
  integral sign for the near-linear Yukawa integral at arbitrary radii `(δ, ρ, lam)`.
* `near_lin_gLead_aestronglyMeasurable`, `near_lin_gLead_norm_le`, `near_lin_lead_contDiff`,
  `near_lin_lead_norm_fderiv_le`, `near_lin_lead_fderiv_holder`: measurability, $L^\infty$ bound,
  $C^1$ regularity, gradient bound, and $C^{1, 1/2}$ Hölder modulus estimate for the leading
  global Yukawa convolution term.
-/

public section
noncomputable section

namespace PaperLib.Analysis.PDE.CoulombEigenfunction

open _root_.CoulombEigenfunction
open Filter InnerProductSpace MeasureTheory Metric Real Set Topology
open scoped ContDiff Convolution ENNReal NNReal RealInnerProductSpace

section NearLinearLead

/-- Coefficient envelope bounding the $k$-th derivative of $y \mapsto \psi'(y) - \psi'(z)$ on the
near-linear support. -/
def nearLinBndCoef (C_kato κ : ℝ) (B : ℕ → ℝ) (m k : ℕ) : ℝ :=
  if k = 0 then C_kato else if k ≤ m then B k * 2 ^ (k - 1) * Real.exp κ else 0

/-- Unfolding identity for `nearLinBndCoef`. -/
theorem nearLinBndCoef_def (C_kato κ : ℝ) (B : ℕ → ℝ) (m k : ℕ) :
    nearLinBndCoef C_kato κ B m k =
      if k = 0 then C_kato else if k ≤ m then B k * 2 ^ (k - 1) * Real.exp κ else 0 := by
  rfl

/-- Nonnegativity of `nearLinBndCoef` when `0 ≤ C_kato` and `0 ≤ B k` for `k ≤ m`. -/
theorem nearLinBndCoef_nonneg {C_kato κ : ℝ} (hCk : 0 ≤ C_kato) {m : ℕ} {B : ℕ → ℝ}
    (hB : ∀ k ≤ m, 0 ≤ B k) (k : ℕ) :
    0 ≤ nearLinBndCoef C_kato κ B m k := by
  dsimp only [nearLinBndCoef]
  split_ifs with hk0 hkm
  · exact hCk
  · exact mul_nonneg (mul_nonneg (hB k hkm) (by positivity)) (exp_pos _).le
  · exact le_rfl

/-- Pointwise comparison between the $j$-th derivative of
$v \mapsto \chi_\delta(w - e_i(v))$ and the unshifted radial cutoff derivative at
$w - e_i(u)$. -/
theorem norm_iteratedFDeriv_radialCutoff_sub_embed_le {N : ℕ} (i : Fin N)
    (δ : ℝ) (w : Config N) (j : ℕ) (u : EuclideanSpace ℝ (Fin 3)) :
    ‖iteratedFDeriv ℝ j (fun v ↦ radialCutoff δ (w - particleEmbedCLM i v)) u‖ ≤
      ‖iteratedFDeriv ℝ j (radialCutoff δ) (w - particleEmbedCLM i u)‖ := by
  let L : EuclideanSpace ℝ (Fin 3) →L[ℝ] Config N := -particleEmbedCLM i
  have hL_norm : ‖L‖ ≤ 1 := by rw [norm_neg]; exact norm_particleEmbedCLM_le i
  have heq : (fun v ↦ radialCutoff δ (w - particleEmbedCLM i v)) =
      (fun y : Config N ↦ radialCutoff δ (w + y)) ∘ L := by
    ext v; simp [L, sub_eq_add_neg]
  have hcd_rc : ContDiff ℝ (j : ℕ∞ω) (fun y : Config N ↦ radialCutoff δ (w + y)) :=
    ((contDiff_radialCutoff δ).comp (contDiff_const.add contDiff_id)).of_le (by simp)
  rw [heq, L.iteratedFDeriv_comp_right hcd_rc u le_rfl]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  have hprod : ∏ _ : Fin j, ‖L‖ ≤ 1 := by
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    exact pow_le_one₀ (norm_nonneg _) hL_norm
  rw [iteratedFDeriv_comp_add_left]
  calc ‖iteratedFDeriv ℝ j (radialCutoff δ) (w + L u)‖ * ∏ _ : Fin j, ‖L‖
      ≤ ‖iteratedFDeriv ℝ j (radialCutoff δ) (w + L u)‖ * 1 :=
        mul_le_mul_of_nonneg_left hprod (norm_nonneg _)
    _ = ‖iteratedFDeriv ℝ j (radialCutoff δ) (w - particleEmbedCLM i u)‖ := by
        rw [mul_one]; simp [L, sub_eq_add_neg]

/-- Uniform derivative bound `C * δ⁻¹ ^ j` for the shifted radial cutoff
$v \mapsto \chi_\delta(w - e_i(v))$ at arbitrary scale `δ > 0`. -/
theorem near_lin_phi1_bd {N : ℕ} (i : Fin N) (j : ℕ) :
    ∃ C > 0, ∀ {δ : ℝ}, 0 < δ → ∀ (w : Config N) (u : EuclideanSpace ℝ (Fin 3)),
      ‖iteratedFDeriv ℝ j (fun v ↦ radialCutoff δ (w - particleEmbedCLM i v)) u‖ ≤
        C * δ⁻¹ ^ j := by
  obtain ⟨C, hC_pos, hC⟩ := exists_norm_iteratedFDeriv_radialCutoff_le (Config N) j
  exact ⟨C, hC_pos, fun {δ} hδ w u ↦
    (norm_iteratedFDeriv_radialCutoff_sub_embed_le i δ w j u).trans (hC hδ _)⟩

/-- Lower bound `δ ≤ ‖z - (z - w + e_i(v))‖` for `v ∈ ball 0 ρ` whenever `δ + ρ ≤ ‖w‖`. -/
theorem near_lin_norm_sub_ge {N : ℕ} (i : Fin N) {δ ρ : ℝ} {z w : Config N}
    {v : EuclideanSpace ℝ (Fin 3)} (hw : δ + ρ ≤ ‖w‖) (hv : v ∈ ball 0 ρ) :
    δ ≤ ‖z - (z - w + particleEmbed i v)‖ := by
  have hv_n : ‖particleEmbed i v‖ < ρ := by
    rw [norm_particleEmbed]; exact mem_ball_zero_iff.mp hv
  rw [show z - (z - w + particleEmbed i v) = w - particleEmbed i v by abel]
  have htri := norm_sub_le (w - particleEmbed i v) (-particleEmbed i v)
  rw [sub_neg_eq_add, sub_add_cancel, norm_neg] at htri
  linarith

private lemma rDist_shift_bounds {N M : ℕ} (R : Fin M → EuclideanSpace ℝ (Fin 3)) (i : Fin N)
    {ρ : ℝ} {z w : Config N} (hρ : 0 < ρ) (hρ_le : ρ ≤ rDist R i z / 8)
    (hw : ‖w‖ + ρ ≤ rDist R i z / 4) :
    rDist R i z / 2 < rDist R i (z - w) ∧
      ball (0 : EuclideanSpace ℝ (Fin 3)) ρ ⊆ ball 0 (rDist R i (z - w) / 4) ∧
      ∀ u ∈ ball (0 : EuclideanSpace ℝ (Fin 3)) ρ,
        rDist R i z / 2 < rDist R i (z - w + particleEmbed i u) ∧
          ‖z - (z - w + particleEmbed i u)‖ ≤ rDist R i z / 4 := by
  set r₀ := rDist R i z
  have hrzw : r₀ / 2 < rDist R i (z - w) := by
    have hlip := abs_rDist_sub_le R i z (z - w); rw [sub_sub_cancel] at hlip
    linarith [(abs_sub_le_iff.mp hlip).1]
  refine ⟨hrzw, fun v hv ↦ ?_, fun u hu ↦ ?_⟩
  · rw [mem_ball_zero_iff] at hv ⊢; linarith
  · have hu_n : ‖particleEmbed i u‖ < ρ := by
      rw [norm_particleEmbed]; exact mem_ball_zero_iff.mp hu
    have hdiff : ‖z - (z - w + particleEmbed i u)‖ < r₀ / 4 := by
      rw [show z - (z - w + particleEmbed i u) = w - particleEmbed i u by abel]
      exact (norm_sub_le _ _).trans_lt (by linarith)
    have hrzwu : r₀ / 2 < rDist R i (z - w + particleEmbed i u) := by
      have hlip := abs_rDist_sub_le R i z (z - w + particleEmbed i u)
      linarith [(abs_sub_le_iff.mp hlip).1]
    exact ⟨hrzwu, hdiff.le⟩

/-- $C^m$ regularity and derivative bounds for $v \mapsto \psi'(z - w + e_i(v)) - \psi'(z)$ on
`ball 0 ρ` whenever `0 < ρ`, `ρ ≤ rDist R i z / 8`, and `‖w‖ + ρ ≤ rDist R i z / 4`. -/
theorem near_lin_phi2_cd_bd {N M : ℕ} (R : Fin M → EuclideanSpace ℝ (Fin 3)) (i : Fin N)
    {κ C_kato : ℝ} (hκ : 0 < κ) (hCk : 0 ≤ C_kato)
    {ψ' : Config N → ℂ}
    (hLip : ∀ x y, ‖x - y‖ ≤ 1 →
      ‖ψ' x - ψ' y‖ ≤ C_kato * Real.exp (-κ * ‖x‖) * ‖x - y‖)
    {m : ℕ} {B : ℕ → ℝ} (hIH : SingleParticleBound R i κ ψ' m B)
    {ρ : ℝ} {z w : Config N} (hρ : 0 < ρ) (hρ_le : ρ ≤ rDist R i z / 8)
    (hz : 0 < rDist R i z) (hw : ‖w‖ + ρ ≤ rDist R i z / 4) :
    ContDiffOn ℝ m (fun v ↦ ψ' (z - w + particleEmbed i v) - ψ' z) (ball 0 ρ) ∧
      ∀ k ≤ m, ∀ u ∈ ball 0 ρ,
        ‖iteratedFDeriv ℝ k (fun v ↦ ψ' (z - w + particleEmbed i v) - ψ' z) u‖ ≤
          nearLinBndCoef C_kato κ B m k * rDist R i z * (rDist R i z)⁻¹ ^ k *
            Real.exp (-κ * ‖z‖) := by
  set r₀ := rDist R i z
  have hr₀1 : r₀ ≤ 1 := rDist_le_one R i z
  obtain ⟨hrzw, hball_sub, hpt⟩ := rDist_shift_bounds R i hρ hρ_le hw
  have hcd_ψ : ContDiffOn ℝ m (fun v ↦ ψ' (z - w + particleEmbed i v)) (ball 0 ρ) :=
    (hIH.1 (z - w) (lt_trans (by positivity) hrzw)).mono hball_sub
  refine ⟨hcd_ψ.sub contDiffOn_const, fun k hk u hu ↦ ?_⟩
  obtain ⟨hrzwu, hdiff_le⟩ := hpt u hu
  have hdist1 : ‖z - (z - w + particleEmbed i u)‖ ≤ 1 :=
    hdiff_le.trans ((by linarith : r₀ / 4 ≤ r₀).trans hr₀1)
  by_cases hk0 : k = 0
  · subst hk0
    have hlip := hLip z (z - w + particleEmbed i u) hdist1
    rw [norm_sub_rev (ψ' z)] at hlip
    rw [norm_iteratedFDeriv_zero]
    calc ‖ψ' (z - w + particleEmbed i u) - ψ' z‖
        ≤ C_kato * Real.exp (-κ * ‖z‖) * ‖z - (z - w + particleEmbed i u)‖ := hlip
      _ ≤ C_kato * Real.exp (-κ * ‖z‖) * (r₀ / 4) :=
          mul_le_mul_of_nonneg_left hdiff_le (by positivity)
      _ ≤ C_kato * Real.exp (-κ * ‖z‖) * r₀ :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = nearLinBndCoef C_kato κ B m 0 * r₀ * r₀⁻¹ ^ 0 * Real.exp (-κ * ‖z‖) := by
          simp [nearLinBndCoef]; ring
  · have hconst0 : iteratedFDeriv ℝ k (fun _ : EuclideanSpace ℝ (Fin 3) ↦ ψ' z) u = 0 :=
      congrFun (iteratedFDeriv_const_of_ne hk0 (ψ' z)) u
    have heq : iteratedFDeriv ℝ k (fun v ↦ ψ' (z - w + particleEmbed i v) - ψ' z) u =
        iteratedFDeriv ℝ k (fun v ↦ ψ' (z - w + particleEmbed i v)) u := by
      change iteratedFDeriv ℝ k
          ((fun v ↦ ψ' (z - w + particleEmbed i v)) - fun _ ↦ ψ' z) u =
        iteratedFDeriv ℝ k (fun v ↦ ψ' (z - w + particleEmbed i v)) u
      rw [iteratedFDeriv_sub_apply ((hcd_ψ.contDiffAt (isOpen_ball.mem_nhds hu)).of_le
        (by exact_mod_cast hk)) contDiffAt_const, hconst0, sub_zero]
    rw [heq]
    obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk0
    have hsd := (hIH.2 (k' + 1) hk).2 (z - w + particleEmbed i u) (lt_trans (by positivity) hrzwu)
    have hBk_nn : 0 ≤ B (k' + 1) := (hIH.2 (k' + 1) hk).1.le
    rw [singleDeriv_add_particleEmbed] at hsd
    have hinv_le : (rDist R i (z - w + particleEmbed i u))⁻¹ ^ k' ≤ 2 ^ k' * r₀⁻¹ ^ k' := by
      rw [← mul_pow]; refine pow_le_pow_left₀ (inv_nonneg.mpr (rDist_nonneg R i _)) ?_ k'
      rw [show (2 : ℝ) * r₀⁻¹ = (r₀ / 2)⁻¹ by rw [inv_div]; ring]
      exact inv_anti₀ (by positivity) hrzwu.le
    have htri : Real.exp (-κ * ‖z - w + particleEmbed i u‖) ≤
        Real.exp (-κ * ‖z‖) * Real.exp (κ * ‖z - (z - w + particleEmbed i u)‖) := by
      rw [← Real.exp_add]; refine Real.exp_le_exp.mpr ?_
      have := norm_add_le (z - (z - w + particleEmbed i u)) (z - w + particleEmbed i u)
      rw [sub_add_cancel] at this; nlinarith [hκ.le]
    have hexp_le : Real.exp (-κ * ‖z - w + particleEmbed i u‖) ≤
        Real.exp κ * Real.exp (-κ * ‖z‖) := by
      have hexp1 : Real.exp (κ * ‖z - (z - w + particleEmbed i u)‖) ≤ Real.exp κ :=
        Real.exp_le_exp.mpr (by nlinarith)
      calc Real.exp (-κ * ‖z - w + particleEmbed i u‖)
          ≤ Real.exp (-κ * ‖z‖) * Real.exp (κ * ‖z - (z - w + particleEmbed i u)‖) := htri
        _ ≤ Real.exp (-κ * ‖z‖) * Real.exp κ :=
            mul_le_mul_of_nonneg_left hexp1 (Real.exp_pos _).le
        _ = Real.exp κ * Real.exp (-κ * ‖z‖) := by ring
    have hpow : r₀⁻¹ ^ k' = r₀ * r₀⁻¹ ^ (k' + 1) := by
      rw [pow_succ']; field_simp [hz.ne']
    have hle : B (k' + 1) * 2 ^ k' * Real.exp κ = nearLinBndCoef C_kato κ B m (k' + 1) := by
      simp [nearLinBndCoef, hk]
    calc ‖iteratedFDeriv ℝ (k' + 1) (fun v ↦ ψ' (z - w + particleEmbed i v)) u‖
        ≤ B (k' + 1) * (rDist R i (z - w + particleEmbed i u))⁻¹ ^ k' *
            Real.exp (-κ * ‖z - w + particleEmbed i u‖) := by
          simpa using hsd
      _ ≤ B (k' + 1) * (2 ^ k' * r₀⁻¹ ^ k') * (Real.exp κ * Real.exp (-κ * ‖z‖)) := by
          gcongr
      _ = nearLinBndCoef C_kato κ B m (k' + 1) * r₀ * r₀⁻¹ ^ (k' + 1) *
            Real.exp (-κ * ‖z‖) := by
          rw [← hle, hpow]; ring

private lemma near_lin_g_bound_aux {N M : ℕ} (R : Fin M → EuclideanSpace ℝ (Fin 3)) (i : Fin N)
    {κ C_kato : ℝ} (hκ : 0 < κ) (hCk : 0 ≤ C_kato) {ψ' : Config N → ℂ}
    (hLip : ∀ x y, ‖x - y‖ ≤ 1 →
      ‖ψ' x - ψ' y‖ ≤ C_kato * Real.exp (-κ * ‖x‖) * ‖x - y‖)
    {m : ℕ} {B : ℕ → ℝ} (hIH : SingleParticleBound R i κ ψ' m B)
    {δ ρ : ℝ} (hδ : 0 < δ) (hρ : 0 < ρ)
    {z : Config N} (hz : 0 < rDist R i z) (hδρ : δ + 2 * ρ ≤ rDist R i z / 4) :
    let g_lin : Config N → ℂ := fun y ↦ radialCutoff δ (z - y) • (ψ' y - ψ' z)
    ∃ C_prod : ℕ → ℝ, (∀ k, 0 ≤ C_prod k) ∧
      (∀ k ≤ m, ∀ w, ∀ u ∈ ball 0 ρ,
        ‖iteratedFDeriv ℝ k (fun v ↦ g_lin (z - w + particleEmbed i v)) u‖ ≤ C_prod k) ∧
      (∀ w : Config N, ‖w‖ < δ + ρ →
        ContDiffOn ℝ m (fun v ↦ g_lin (z - w + particleEmbed i v)) (ball 0 ρ)) ∧
      (∀ w : Config N, δ + ρ ≤ ‖w‖ → ∀ v ∈ ball 0 ρ,
        g_lin (z - w + particleEmbed i v) = 0) := by
  set r₀ := rDist R i z
  have hρ_le : ρ ≤ r₀ / 8 := by linarith
  choose Crc hCrc_pos hCrc using
    fun j : ℕ ↦ near_lin_phi1_bd i j
  let g_lin : Config N → ℂ := fun y ↦ radialCutoff δ (z - y) • (ψ' y - ψ' z)
  let φ₁ : Config N → EuclideanSpace ℝ (Fin 3) → ℝ :=
    fun w v ↦ radialCutoff δ (w - particleEmbedCLM i v)
  let φ₂ : Config N → EuclideanSpace ℝ (Fin 3) → ℂ :=
    fun w v ↦ ψ' (z - w + particleEmbed i v) - ψ' z
  have hφ₁_cd : ∀ w, ContDiff ℝ ∞ (φ₁ w) := fun w ↦
    (contDiff_radialCutoff δ).comp (contDiff_const.sub (particleEmbedCLM i).contDiff)
  have hφ₁_bd : ∀ w j u, ‖iteratedFDeriv ℝ j (φ₁ w) u‖ ≤ Crc j * δ⁻¹ ^ j :=
    fun w j u ↦ hCrc j hδ w u
  have hvanish : ∀ w : Config N, δ + ρ ≤ ‖w‖ → ∀ v ∈ ball 0 ρ,
      g_lin (z - w + particleEmbed i v) = 0 := fun w hw v hv ↦ by
    simp [g_lin, radialCutoff_eq_zero_of_norm_ge hδ (near_lin_norm_sub_ge i hw hv)]
  have hφ₂_cd_bd : ∀ w : Config N, ‖w‖ < δ + ρ →
      ContDiffOn ℝ m (φ₂ w) (ball 0 ρ) ∧
      ∀ k ≤ m, ∀ u ∈ ball 0 ρ,
        ‖iteratedFDeriv ℝ k (φ₂ w) u‖ ≤
          nearLinBndCoef C_kato κ B m k * r₀ * r₀⁻¹ ^ k * Real.exp (-κ * ‖z‖) :=
    fun w hw ↦ near_lin_phi2_cd_bd R i hκ hCk hLip hIH hρ hρ_le hz (by linarith)
  let C_prod : ℕ → ℝ := fun k ↦
    ∑ j ∈ Finset.range (k + 1),
      (Nat.choose k j : ℝ) * (Crc j * δ⁻¹ ^ j) *
        (nearLinBndCoef C_kato κ B m (k - j) * r₀ * r₀⁻¹ ^ (k - j) *
          Real.exp (-κ * ‖z‖))
  have hB_nn : ∀ k ≤ m, 0 ≤ B k := fun k hk ↦ (hIH.2 k hk).1.le
  have hC_prod_nn : ∀ k, 0 ≤ C_prod k := fun k ↦
    Finset.sum_nonneg fun j _ ↦ by
      have := nearLinBndCoef_nonneg (κ := κ) hCk hB_nn (k - j); have := (hCrc_pos j).le; positivity
  refine ⟨C_prod, hC_prod_nn, fun k hk w u hu ↦ ?_, fun w hw ↦ ?_, hvanish⟩
  · by_cases hw : ‖w‖ < δ + ρ
    · have hpt : EqOn (fun v ↦ g_lin (z - w + particleEmbed i v))
          (fun v ↦ φ₁ w v • φ₂ w v) (ball 0 ρ) := fun v _ ↦ by
        dsimp [g_lin, φ₁, φ₂]; rw [particleEmbedCLM_apply]; congr 2; abel_nf
      rw [((Filter.eventuallyEq_of_mem (isOpen_ball.mem_nhds hu) hpt).iteratedFDeriv
        ℝ k).eq_of_nhds]
      have hcd1_fn : ContDiffAt ℝ k (φ₁ w) u := ((hφ₁_cd w).of_le (by simp)).contDiffAt
      have hcd2_fn : ContDiffAt ℝ k (φ₂ w) u :=
        ((hφ₂_cd_bd w hw).1.contDiffAt (isOpen_ball.mem_nhds hu)).of_le (by exact_mod_cast hk)
      have hcd_smul : ContDiffAt ℝ k (fun v ↦ φ₁ w v • φ₂ w v) u := hcd1_fn.smul hcd2_fn
      rw [← iteratedFDerivWithin_eq_iteratedFDeriv isOpen_ball.uniqueDiffOn hcd_smul hu]
      refine (norm_iteratedFDerivWithin_smul_le
        ((hφ₁_cd w).contDiffOn.of_le (by simp))
        ((hφ₂_cd_bd w hw).1.of_le (by exact_mod_cast hk))
        isOpen_ball.uniqueDiffOn hu le_rfl).trans ?_
      refine Finset.sum_le_sum fun j hj ↦ ?_
      have hj_le : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      rw [iteratedFDerivWithin_eq_iteratedFDeriv isOpen_ball.uniqueDiffOn
          (hcd1_fn.of_le (by exact_mod_cast hj_le)) hu,
        iteratedFDerivWithin_eq_iteratedFDeriv isOpen_ball.uniqueDiffOn
          (hcd2_fn.of_le (by exact_mod_cast (Nat.sub_le k j))) hu]
      have hkj_le : k - j ≤ m := (Nat.sub_le k j).trans hk
      have h1 := hφ₁_bd w j u
      have h2 := (hφ₂_cd_bd w hw).2 (k - j) hkj_le u hu
      have := nearLinBndCoef_nonneg (κ := κ) hCk hB_nn (k - j); have := (hCrc_pos j).le
      gcongr
    · push Not at hw
      have hzero : EventuallyEq (𝓝 u) (fun v ↦ g_lin (z - w + particleEmbed i v)) 0 :=
        Filter.eventuallyEq_of_mem (isOpen_ball.mem_nhds hu) fun v hv ↦ hvanish w hw v hv
      rw [(hzero.iteratedFDeriv ℝ k).eq_of_nhds, iteratedFDeriv_zero, Pi.zero_apply, norm_zero]
      exact hC_prod_nn k
  · have hpt : EqOn (fun v ↦ g_lin (z - w + particleEmbed i v))
        (fun v ↦ φ₁ w v • φ₂ w v) (ball 0 ρ) := fun v _ ↦ by
      dsimp [g_lin, φ₁, φ₂]; rw [particleEmbedCLM_apply]; congr 2; abel_nf
    exact (((hφ₁_cd w).of_le (by simp)).contDiffOn.smul (hφ₂_cd_bd w hw).1).congr hpt

private lemma near_lin_int_aux {N M : ℕ} (R : Fin M → EuclideanSpace ℝ (Fin 3)) (i : Fin N)
    {κ C_kato : ℝ} (hκ : 0 < κ) (hCk : 0 ≤ C_kato) {ψ' : Config N → ℂ}
    (hcont : Continuous ψ')
    (hLip : ∀ x y, ‖x - y‖ ≤ 1 →
      ‖ψ' x - ψ' y‖ ≤ C_kato * Real.exp (-κ * ‖x‖) * ‖x - y‖)
    {m : ℕ} {B : ℕ → ℝ} (hIH : SingleParticleBound R i κ ψ' m B)
    {δ ρ lam : ℝ} (hδ : 0 < δ) (hρ : 0 < ρ) (hlam : 0 < lam)
    {z : Config N} (hz : 0 < rDist R i z) (hδρ : δ + 2 * ρ ≤ rDist R i z / 4) :
    let g_lin : Config N → ℂ := fun y ↦ radialCutoff δ (z - y) • (ψ' y - ψ' z)
    let G_lin : Config N → EuclideanSpace ℝ (Fin 3) → ℂ := fun w u ↦
      yukawaKernel lam w • g_lin (z - w + particleEmbed i u)
    ContDiffOn ℝ m (fun u ↦ ∫ w, G_lin w u) (ball 0 ρ) ∧
      (∀ k ≤ m, ∀ u ∈ ball 0 ρ,
        iteratedFDeriv ℝ k (fun u ↦ ∫ w, G_lin w u) u =
          ∫ w, iteratedFDeriv ℝ k (G_lin w) u) ∧
      (∀ k ≤ m, ∀ u ∈ ball 0 ρ,
        AEStronglyMeasurable (fun w ↦ iteratedFDeriv ℝ k (G_lin w) u) volume) := by
  let g_lin : Config N → ℂ := fun y ↦ radialCutoff δ (z - y) • (ψ' y - ψ' z)
  let G_lin : Config N → EuclideanSpace ℝ (Fin 3) → ℂ := fun w u ↦
    yukawaKernel lam w • g_lin (z - w + particleEmbed i u)
  obtain ⟨C_prod, _, hg_bd_all, hg_cd, hvanish⟩ :=
    near_lin_g_bound_aux R i hκ hCk hLip hIH hδ hρ hz hδρ
  have hG_cd : ∀ w, ContDiffOn ℝ m (G_lin w) (ball 0 ρ) := fun w ↦ by
    by_cases hw : ‖w‖ < δ + ρ
    · exact (hg_cd w hw).const_smul (yukawaKernel lam w)
    · push Not at hw
      exact (contDiffOn_const (c := (0 : ℂ))).congr fun u hu ↦ by
        have h0 := hvanish w hw u hu
        dsimp only at h0
        dsimp only [G_lin, g_lin]
        rw [h0, smul_zero]
  have hG_meas0 : ∀ u ∈ ball 0 ρ, AEStronglyMeasurable (fun w ↦ G_lin w u) volume :=
    fun u _ ↦
      (integrable_yukawaKernel (E := Config N) hlam).aestronglyMeasurable.smul
        ((((contDiff_radialCutoff δ).continuous.comp
          (continuous_const.sub ((continuous_const.sub continuous_id).add continuous_const))).smul
          ((hcont.comp ((continuous_const.sub continuous_id).add continuous_const)).sub
            continuous_const)).aestronglyMeasurable)
  have hG_meas := aestronglyMeasurable_iteratedFDeriv_of_contDiffOn hG_cd hG_meas0
  let B_lin : ℕ → Config N → ℝ := fun k w ↦ yukawaKernel lam w * C_prod k
  have hB_lin_int : ∀ k ≤ m, Integrable (B_lin k) volume := fun k _ ↦
    (integrable_yukawaKernel (E := Config N) hlam).mul_const _
  have hG_bd_all : ∀ k ≤ m, ∀ w, ∀ u ∈ ball 0 ρ,
      ‖iteratedFDeriv ℝ k (G_lin w) u‖ ≤ B_lin k w := fun k hk w u hu ↦ by
    have hcd_g : ContDiffAt ℝ k (fun v ↦ g_lin (z - w + particleEmbed i v)) u := by
      by_cases hw : ‖w‖ < δ + ρ
      · exact ((hg_cd w hw).contDiffAt (isOpen_ball.mem_nhds hu)).of_le (by exact_mod_cast hk)
      · push Not at hw
        exact contDiffAt_const.congr_of_eventuallyEq
          (Filter.eventuallyEq_of_mem (isOpen_ball.mem_nhds hu) fun v hv ↦ hvanish w hw v hv)
    rw [show G_lin w = fun v ↦ yukawaKernel lam w • g_lin (z - w + particleEmbed i v) from rfl,
      iteratedFDeriv_const_smul_apply' (R := ℝ) hcd_g, norm_smul,
      Real.norm_of_nonneg (yukawaKernel_nonneg lam w)]
    exact mul_le_mul_of_nonneg_left (hg_bd_all k hk w u hu) (yukawaKernel_nonneg lam w)
  obtain ⟨hInt_cd, hInt_eq⟩ := contDiffOn_integral_of_dominated_iteratedFDeriv m hG_cd
    hG_meas hB_lin_int (fun k hk ↦ ae_of_all _ (hG_bd_all k hk))
  exact ⟨hInt_cd, hInt_eq, hG_meas⟩

/-- Uniform $m$-th derivative bound on `ball 0 ρ` for the localized difference-quotient
integrand $v \mapsto \chi_\delta(z - y)(\psi'(y) - \psi'(z))$ with $y = z - w + e_i(v)$. -/
theorem near_lin_g_iteratedFDeriv_le {N M : ℕ} (R : Fin M → EuclideanSpace ℝ (Fin 3)) (i : Fin N)
    {κ C_kato : ℝ} (hκ : 0 < κ) (hCk : 0 ≤ C_kato) {ψ' : Config N → ℂ}
    (hLip : ∀ x y, ‖x - y‖ ≤ 1 →
      ‖ψ' x - ψ' y‖ ≤ C_kato * Real.exp (-κ * ‖x‖) * ‖x - y‖)
    {m : ℕ} {B : ℕ → ℝ} (hIH : SingleParticleBound R i κ ψ' m B)
    {δ ρ : ℝ} (hδ : 0 < δ) (hρ : 0 < ρ)
    {z : Config N} (hz : 0 < rDist R i z) (hδρ : δ + 2 * ρ ≤ rDist R i z / 4) :
    ∃ C ≥ 0, ∀ (w : Config N), ∀ u ∈ ball 0 ρ,
      ‖iteratedFDeriv ℝ m (fun v ↦
        radialCutoff δ (z - (z - w + particleEmbed i v)) •
          (ψ' (z - w + particleEmbed i v) - ψ' z)) u‖ ≤ C := by
  obtain ⟨C_prod, hC_nn, hbd, _⟩ := near_lin_g_bound_aux R i hκ hCk hLip hIH hδ hρ hz hδρ
  exact ⟨C_prod m, hC_nn m, hbd m le_rfl⟩

/-- Almost-everywhere strong measurability of the $m$-th parametric derivative
$w \mapsto D_u^m \bigl(\Phi_\lambda(w)\,\chi_\delta(z - y)(\psi'(y) - \psi'(z))\bigr)(u)$
with $y = z - w + e_i(v)$. -/
theorem near_lin_int_aestronglyMeasurable {N M : ℕ} (R : Fin M → EuclideanSpace ℝ (Fin 3))
    (i : Fin N) {κ C_kato : ℝ} (hκ : 0 < κ) (hCk : 0 ≤ C_kato) {ψ' : Config N → ℂ}
    (hcont : Continuous ψ')
    (hLip : ∀ x y, ‖x - y‖ ≤ 1 →
      ‖ψ' x - ψ' y‖ ≤ C_kato * Real.exp (-κ * ‖x‖) * ‖x - y‖)
    {m : ℕ} {B : ℕ → ℝ} (hIH : SingleParticleBound R i κ ψ' m B)
    {δ ρ lam : ℝ} (hδ : 0 < δ) (hρ : 0 < ρ) (hlam : 0 < lam)
    {z : Config N} (hz : 0 < rDist R i z) (hδρ : δ + 2 * ρ ≤ rDist R i z / 4) :
    ∀ u ∈ ball 0 ρ,
      AEStronglyMeasurable (fun w ↦ iteratedFDeriv ℝ m (fun v ↦
        yukawaKernel lam w •
          (radialCutoff δ (z - (z - w + particleEmbed i v)) •
            (ψ' (z - w + particleEmbed i v) - ψ' z))) u) volume :=
  (near_lin_int_aux R i hκ hCk hcont hLip hIH hδ hρ hlam hz hδρ).2.2 m le_rfl

/-- $C^m$ regularity on `ball 0 ρ` of the near-linear Yukawa parameter integral. -/
theorem near_lin_int_contDiffOn {N M : ℕ} (R : Fin M → EuclideanSpace ℝ (Fin 3)) (i : Fin N)
    {κ C_kato : ℝ} (hκ : 0 < κ) (hCk : 0 ≤ C_kato) {ψ' : Config N → ℂ}
    (hcont : Continuous ψ')
    (hLip : ∀ x y, ‖x - y‖ ≤ 1 →
      ‖ψ' x - ψ' y‖ ≤ C_kato * Real.exp (-κ * ‖x‖) * ‖x - y‖)
    {m : ℕ} {B : ℕ → ℝ} (hIH : SingleParticleBound R i κ ψ' m B)
    {δ ρ lam : ℝ} (hδ : 0 < δ) (hρ : 0 < ρ) (hlam : 0 < lam)
    {z : Config N} (hz : 0 < rDist R i z) (hδρ : δ + 2 * ρ ≤ rDist R i z / 4) :
    ContDiffOn ℝ m (fun u ↦ ∫ w, yukawaKernel lam w •
      (radialCutoff δ (z - (z - w + particleEmbed i u)) •
        (ψ' (z - w + particleEmbed i u) - ψ' z))) (ball 0 ρ) :=
  (near_lin_int_aux R i hκ hCk hcont hLip hIH hδ hρ hlam hz hδρ).1

/-- Differentiation under the integral sign on `ball 0 ρ` for the near-linear Yukawa parameter
integral. -/
theorem near_lin_int_iteratedFDeriv_eq {N M : ℕ} (R : Fin M → EuclideanSpace ℝ (Fin 3))
    (i : Fin N) {κ C_kato : ℝ} (hκ : 0 < κ) (hCk : 0 ≤ C_kato) {ψ' : Config N → ℂ}
    (hcont : Continuous ψ')
    (hLip : ∀ x y, ‖x - y‖ ≤ 1 →
      ‖ψ' x - ψ' y‖ ≤ C_kato * Real.exp (-κ * ‖x‖) * ‖x - y‖)
    {m : ℕ} {B : ℕ → ℝ} (hIH : SingleParticleBound R i κ ψ' m B)
    {δ ρ lam : ℝ} (hδ : 0 < δ) (hρ : 0 < ρ) (hlam : 0 < lam)
    {z : Config N} (hz : 0 < rDist R i z) (hδρ : δ + 2 * ρ ≤ rDist R i z / 4) :
    ∀ u ∈ ball 0 ρ,
      iteratedFDeriv ℝ m (fun u ↦ ∫ w, yukawaKernel lam w •
        (radialCutoff δ (z - (z - w + particleEmbed i u)) •
          (ψ' (z - w + particleEmbed i u) - ψ' z))) u =
      ∫ w, iteratedFDeriv ℝ m (fun v ↦ yukawaKernel lam w •
        (radialCutoff δ (z - (z - w + particleEmbed i v)) •
          (ψ' (z - w + particleEmbed i v) - ψ' z))) u :=
  (near_lin_int_aux R i hκ hCk hcont hLip hIH hδ hρ hlam hz hδρ).2.1 m le_rfl

/-- Almost-everywhere strong measurability of the leading localized single-particle derivative
term $y \mapsto \chi_\delta(z - y)\, \mathbf{1}_{r_{\mathrm{dist}} > 0}(y)\, D_{x_i}^m(\psi' -
\psi'(z))(y)$. -/
theorem near_lin_gLead_aestronglyMeasurable {N M : ℕ}
    (R : Fin M → EuclideanSpace ℝ (Fin 3)) (i : Fin N)
    {κ : ℝ} {ψ' : Config N → ℂ} (hcont : Continuous ψ')
    {m : ℕ} {B : ℕ → ℝ} (hIH : SingleParticleBound R i κ ψ' m B)
    (z : Config N) (δ : ℝ) :
    AEStronglyMeasurable (fun y : Config N ↦
      radialCutoff δ (z - y) •
        ({x : Config N | 0 < rDist R i x}.indicator
          (singleDeriv (fun y ↦ ψ' y - ψ' z) i m) y)) volume := by
  have hU : MeasurableSet {x : Config N | 0 < rDist R i x} :=
    measurableSet_lt measurable_const (continuous_rDist R i).measurable
  have hrc_meas : Continuous (fun y : Config N ↦ radialCutoff δ (z - y)) :=
    (contDiff_radialCutoff δ).continuous.comp (continuous_const.sub continuous_id)
  refine hrc_meas.aestronglyMeasurable.smul ?_
  cases m with
  | zero =>
    have hS0 : Continuous (singleDeriv (fun y ↦ ψ' y - ψ' z) i 0) := by
      let e0 := (continuousMultilinearCurryFin0 ℝ (EuclideanSpace ℝ (Fin 3)) ℂ).symm
      rw [show singleDeriv (fun y ↦ ψ' y - ψ' z) i 0 = fun x ↦ e0 (ψ' x - ψ' z) by
        ext x w; simp [singleDeriv_def, iteratedFDeriv_zero_apply, e0]]
      exact e0.continuous.comp (hcont.sub continuous_const)
    exact hS0.aestronglyMeasurable.indicator hU
  | succ k =>
    have hSk : {x : Config N | 0 < rDist R i x}.indicator
          (singleDeriv (fun y ↦ ψ' y - ψ' z) i (k + 1)) =
        {x : Config N | 0 < rDist R i x}.indicator (singleDeriv ψ' i (k + 1)) := by
      ext x w
      by_cases hx : x ∈ {x : Config N | 0 < rDist R i x}
      · simp only [Set.indicator_of_mem hx, singleDeriv_def]
        change (iteratedFDeriv ℝ (k + 1) ((fun u ↦ ψ' (x + particleEmbed i u)) -
            fun _ ↦ ψ' z) 0) w =
          (iteratedFDeriv ℝ (k + 1) (fun u ↦ ψ' (x + particleEmbed i u)) 0) w
        have hconst0 : iteratedFDeriv ℝ (k + 1)
            (fun _ : EuclideanSpace ℝ (Fin 3) ↦ ψ' z) 0 = 0 :=
          congrFun (iteratedFDeriv_const_of_ne (Nat.succ_ne_zero k) (ψ' z)) 0
        rw [iteratedFDeriv_sub_apply ((((hIH.1 x hx).contDiffAt
          (isOpen_ball.mem_nhds (mem_ball_self (div_pos hx (by norm_num))))).of_le
            (by exact_mod_cast Nat.le_refl (k + 1)))) contDiffAt_const,
          hconst0, sub_zero]
      · simp [Set.indicator_of_notMem hx]
    have hU_eq : {x : Config N | 0 < rDist R i x} = {x : Config N | 0 < rDist R i x / 4} := by
      ext x; simp only [Set.mem_ofPred_eq]; constructor <;> intro h <;> linarith
    rw [hSk, hU_eq]
    exact aestronglyMeasurable_indicator_singleDeriv ψ' i hcont
      (r := fun x ↦ rDist R i x / 4) ((continuous_rDist R i).div_const 4) (Lr := 1 / 2)
      (fun x y ↦ by
        have := abs_rDist_sub_le R i x y
        rw [← sub_div, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
        linarith)
      (m := k + 1) (fun x hx ↦ hIH.1 x (by linarith)) (k + 1) le_rfl

/-- Pointwise $L^\infty$ norm bound for the leading localized single-particle derivative term
at arbitrary cutoff radius `δ` satisfying `0 < δ` and `δ ≤ rDist R i z / 4`. -/
theorem near_lin_gLead_norm_le {N M : ℕ} (R : Fin M → EuclideanSpace ℝ (Fin 3)) (i : Fin N)
    {κ C_kato : ℝ} (hκ : 0 < κ) (hCk : 0 ≤ C_kato) {ψ' : Config N → ℂ}
    (hLip : ∀ x y, ‖x - y‖ ≤ 1 →
      ‖ψ' x - ψ' y‖ ≤ C_kato * Real.exp (-κ * ‖x‖) * ‖x - y‖)
    {m : ℕ} {B : ℕ → ℝ} (hIH : SingleParticleBound R i κ ψ' m B)
    {z : Config N} (hz : 0 < rDist R i z)
    {δ : ℝ} (hδ : 0 < δ) (hδ_le : δ ≤ rDist R i z / 4) (y : Config N) :
    ‖radialCutoff δ (z - y) •
      ({x : Config N | 0 < rDist R i x}.indicator
        (singleDeriv (fun y ↦ ψ' y - ψ' z) i m) y)‖ ≤
      nearLinBndCoef C_kato κ B m m * rDist R i z * (rDist R i z)⁻¹ ^ m *
        Real.exp (-κ * ‖z‖) := by
  set r₀ := rDist R i z
  have hr₀1 : r₀ ≤ 1 := rDist_le_one R i z
  set K_lead := nearLinBndCoef C_kato κ B m m
  have hKlead_nn : 0 ≤ K_lead :=
    nearLinBndCoef_nonneg hCk (fun k hk ↦ (hIH.2 k hk).1.le) m
  by_cases hy : δ ≤ ‖z - y‖
  · rw [radialCutoff_eq_zero_of_norm_ge hδ hy, zero_smul, norm_zero]
    positivity
  · push Not at hy
    have hry : r₀ / 2 < rDist R i y := by
      have hlip := abs_rDist_sub_le R i z y
      have := (abs_sub_le_iff.mp hlip).1
      linarith
    have hry_pos : 0 < rDist R i y := lt_trans (by positivity) hry
    have hdist1 : ‖z - y‖ ≤ 1 := hy.le.trans (hδ_le.trans ((by linarith : r₀ / 4 ≤ r₀).trans hr₀1))
    have hS_bd : ‖singleDeriv (fun y ↦ ψ' y - ψ' z) i m y‖ ≤
        K_lead * r₀ * r₀⁻¹ ^ m * Real.exp (-κ * ‖z‖) := by
      cases m with
      | zero =>
        have hlip := hLip z y hdist1
        rw [norm_sub_rev (ψ' z)] at hlip
        have h0 : ‖singleDeriv (fun y ↦ ψ' y - ψ' z) i 0 y‖ = ‖ψ' y - ψ' z‖ := by
          rw [singleDeriv_def, norm_iteratedFDeriv_zero, particleEmbed_zero, add_zero]
        rw [h0]
        calc ‖ψ' y - ψ' z‖ ≤ C_kato * Real.exp (-κ * ‖z‖) * ‖z - y‖ := hlip
          _ ≤ C_kato * Real.exp (-κ * ‖z‖) * r₀ :=
              mul_le_mul_of_nonneg_left (hy.le.trans (hδ_le.trans (by linarith))) (by positivity)
          _ = K_lead * r₀ * r₀⁻¹ ^ 0 * Real.exp (-κ * ‖z‖) := by
              simp [K_lead, nearLinBndCoef]; ring
      | succ k =>
        have hSk : singleDeriv (fun y ↦ ψ' y - ψ' z) i (k + 1) y = singleDeriv ψ' i (k + 1) y := by
          simp only [singleDeriv_def]
          change iteratedFDeriv ℝ (k + 1) ((fun u ↦ ψ' (y + particleEmbed i u)) -
              fun _ ↦ ψ' z) 0 =
            iteratedFDeriv ℝ (k + 1) (fun u ↦ ψ' (y + particleEmbed i u)) 0
          have hconst0 : iteratedFDeriv ℝ (k + 1)
              (fun _ : EuclideanSpace ℝ (Fin 3) ↦ ψ' z) 0 = 0 :=
            congrFun (iteratedFDeriv_const_of_ne (Nat.succ_ne_zero k) (ψ' z)) 0
          rw [iteratedFDeriv_sub_apply ((((hIH.1 y hry_pos).contDiffAt
            (isOpen_ball.mem_nhds (mem_ball_self (div_pos hry_pos (by norm_num))))).of_le
              (by exact_mod_cast Nat.le_refl (k + 1)))) contDiffAt_const,
            hconst0, sub_zero]
        have hsd := (hIH.2 (k + 1) le_rfl).2 y hry_pos
        have hBk_nn : 0 ≤ B (k + 1) := (hIH.2 (k + 1) le_rfl).1.le
        have hinv_le : (rDist R i y)⁻¹ ^ k ≤ 2 ^ k * r₀⁻¹ ^ k := by
          rw [← mul_pow]; refine pow_le_pow_left₀ (by positivity) ?_ k
          rw [show (2 : ℝ) * r₀⁻¹ = (r₀ / 2)⁻¹ by rw [inv_div]; ring]
          exact inv_anti₀ (by positivity) hry.le
        have htri : Real.exp (-κ * ‖y‖) ≤ Real.exp (-κ * ‖z‖) * Real.exp (κ * ‖z - y‖) := by
          rw [← Real.exp_add]; refine Real.exp_le_exp.mpr ?_
          have := norm_add_le (z - y) y; rw [sub_add_cancel] at this; nlinarith [hκ.le]
        have hexp_le : Real.exp (-κ * ‖y‖) ≤ Real.exp κ * Real.exp (-κ * ‖z‖) := by
          have hexp1 : Real.exp (κ * ‖z - y‖) ≤ Real.exp κ :=
            Real.exp_le_exp.mpr (by nlinarith)
          calc Real.exp (-κ * ‖y‖)
              ≤ Real.exp (-κ * ‖z‖) * Real.exp (κ * ‖z - y‖) := htri
            _ ≤ Real.exp (-κ * ‖z‖) * Real.exp κ :=
                mul_le_mul_of_nonneg_left hexp1 (Real.exp_pos _).le
            _ = Real.exp κ * Real.exp (-κ * ‖z‖) := by ring
        have hpow : r₀⁻¹ ^ k = r₀ * r₀⁻¹ ^ (k + 1) := by
          rw [pow_succ']; field_simp [hz.ne']
        have hle : B (k + 1) * 2 ^ k * Real.exp κ = K_lead := by
          simp [K_lead, nearLinBndCoef]
        rw [hSk]
        calc ‖singleDeriv ψ' i (k + 1) y‖
            ≤ B (k + 1) * (rDist R i y)⁻¹ ^ k * Real.exp (-κ * ‖y‖) := by
              simpa using hsd
          _ ≤ B (k + 1) * (2 ^ k * r₀⁻¹ ^ k) * (Real.exp κ * Real.exp (-κ * ‖z‖)) := by gcongr
          _ = K_lead * r₀ * r₀⁻¹ ^ (k + 1) * Real.exp (-κ * ‖z‖) := by
              rw [← hle, hpow]; ring
    rw [Set.indicator_of_mem (hry_pos : y ∈ {x : Config N | 0 < rDist R i x}),
      norm_smul, Real.norm_of_nonneg (radialCutoff_nonneg _ _)]
    exact (mul_le_of_le_one_left (norm_nonneg _) (radialCutoff_le_one _ _)).trans hS_bd

/-- Global `ContDiff ℝ 1` regularity for the leading near-linear Yukawa convolution slice
$u \mapsto \mathrm{mulComplexCLM}\, m\, c\, \bigl(G_\lambda \star g_{\mathrm{lead}}\bigr)(z +
e_i(u))$. -/
theorem near_lin_lead_contDiff {N M : ℕ} (R : Fin M → EuclideanSpace ℝ (Fin 3)) (i : Fin N)
    {κ C_kato : ℝ} (hκ : 0 < κ) (hCk : 0 ≤ C_kato) {ψ' : Config N → ℂ}
    (hcont : Continuous ψ')
    (hLip : ∀ x y, ‖x - y‖ ≤ 1 →
      ‖ψ' x - ψ' y‖ ≤ C_kato * Real.exp (-κ * ‖x‖) * ‖x - y‖)
    {m : ℕ} {B : ℕ → ℝ} (hIH : SingleParticleBound R i κ ψ' m B)
    {z : Config N} (hz : 0 < rDist R i z)
    {δ lam : ℝ} (hδ : 0 < δ) (hδ_le : δ ≤ rDist R i z / 4) (hlam : 0 < lam)
    (c : ℂ) :
    ContDiff ℝ 1 (fun u : EuclideanSpace ℝ (Fin 3) ↦
      mulComplexCLM m c (yukawaConv lam (fun y : Config N ↦
        radialCutoff δ (z - y) •
          ({x : Config N | 0 < rDist R i x}.indicator
            (singleDeriv (fun y ↦ ψ' y - ψ' z) i m) y))
        (z + particleEmbed i u))) := by
  obtain ⟨_, _, hYuk1⟩ := exists_hasFDerivAt_yukawaConv (E := Config N)
  obtain ⟨C_h, hCh_pos, hYuk_h⟩ := exists_norm_fderiv_yukawaConv_sub_le (Config N)
  have hg_meas := near_lin_gLead_aestronglyMeasurable R i hcont hIH z δ
  have hg_bd := near_lin_gLead_norm_le R i hκ hCk hLip hIH hz hδ hδ_le
  have hLead_cd1 : ContDiff ℝ 1 (yukawaConv lam (fun y : Config N ↦
      radialCutoff δ (z - y) •
        ({x : Config N | 0 < rDist R i x}.indicator
          (singleDeriv (fun y ↦ ψ' y - ψ' z) i m) y))) :=
    yukawaConv_contDiff_one hlam (ae_of_all _ hg_bd) hCh_pos
      (hYuk_h hlam hg_meas (ae_of_all _ hg_bd))
      (hYuk1 hlam hg_meas (ae_of_all _ hg_bd)).1
  exact (mulComplexCLM m c).contDiff.comp
    (hLead_cd1.comp (contDiff_const.add (particleEmbedCLM i).contDiff))

/-- Uniform first-derivative bound for the leading near-linear Yukawa convolution slice at
arbitrary cutoff and Yukawa parameters `(δ, lam)` and multiplier `c : ℂ`. -/
theorem near_lin_lead_norm_fderiv_le {N M : ℕ} (R : Fin M → EuclideanSpace ℝ (Fin 3)) (i : Fin N)
    {κ C_kato : ℝ} (hκ : 0 < κ) (hCk : 0 ≤ C_kato) {ψ' : Config N → ℂ}
    (hcont : Continuous ψ')
    (hLip : ∀ x y, ‖x - y‖ ≤ 1 →
      ‖ψ' x - ψ' y‖ ≤ C_kato * Real.exp (-κ * ‖x‖) * ‖x - y‖)
    {m : ℕ} {B : ℕ → ℝ} (hIH : SingleParticleBound R i κ ψ' m B) :
    ∃ C₁ > 0, ∀ {z : Config N}, 0 < rDist R i z →
      ∀ {δ lam : ℝ}, 0 < δ → δ ≤ rDist R i z / 4 → 0 < lam →
      ∀ (c : ℂ) (u : EuclideanSpace ℝ (Fin 3)),
        ‖fderiv ℝ (fun v : EuclideanSpace ℝ (Fin 3) ↦
          mulComplexCLM m c (yukawaConv lam (fun y : Config N ↦
            radialCutoff δ (z - y) •
              ({x : Config N | 0 < rDist R i x}.indicator
                (singleDeriv (fun y ↦ ψ' y - ψ' z) i m) y))
            (z + particleEmbed i v))) u‖ ≤
          C₁ * ‖c‖ * lam⁻¹ *
            (nearLinBndCoef C_kato κ B m m * rDist R i z * (rDist R i z)⁻¹ ^ m *
              Real.exp (-κ * ‖z‖)) := by
  obtain ⟨C₁, hC₁_pos, hYuk1⟩ := exists_hasFDerivAt_yukawaConv (E := Config N)
  refine ⟨C₁, hC₁_pos, fun {z} hz {δ lam} hδ hδ_le hlam c u ↦ ?_⟩
  set r₀ := rDist R i z
  set M_lead : ℝ := nearLinBndCoef C_kato κ B m m * r₀ * r₀⁻¹ ^ m * Real.exp (-κ * ‖z‖)
  have hKlead_nn : 0 ≤ nearLinBndCoef C_kato κ B m m :=
    nearLinBndCoef_nonneg hCk (fun k hk ↦ (hIH.2 k hk).1.le) m
  have hM_lead_nn : 0 ≤ M_lead := by positivity
  let g_lead := fun y : Config N ↦ radialCutoff δ (z - y) •
    ({x : Config N | 0 < rDist R i x}.indicator (singleDeriv (fun y ↦ ψ' y - ψ' z) i m) y)
  have hg_meas := near_lin_gLead_aestronglyMeasurable R i hcont hIH z δ
  have hg_bd := near_lin_gLead_norm_le R i hκ hCk hLip hIH hz hδ hδ_le
  let φ : EuclideanSpace ℝ (Fin 3) → Config N := fun v ↦ z + particleEmbedCLM i v
  have hφ_cd : HasFDerivAt φ (particleEmbedCLM i) u :=
    (particleEmbedCLM i).hasFDerivAt.const_add z
  have hYuk_fd := (hYuk1 hlam hg_meas (ae_of_all _ hg_bd)).1 (φ u)
  have hYuk_bd := (hYuk1 hlam hg_meas (ae_of_all _ hg_bd)).2.1 (φ u)
  have hcomp : HasFDerivAt (fun v ↦ mulComplexCLM m c (yukawaConv lam g_lead (φ v)))
      ((mulComplexCLM m c).comp
        ((fderiv ℝ (yukawaConv lam g_lead) (φ u)).comp (particleEmbedCLM i))) u :=
    (mulComplexCLM m c).hasFDerivAt.comp u ((hYuk_fd.differentiableAt.hasFDerivAt).comp u hφ_cd)
  change ‖fderiv ℝ (fun v ↦ mulComplexCLM m c (yukawaConv lam g_lead (φ v))) u‖ ≤ _
  rw [hcomp.fderiv]
  refine ((ContinuousLinearMap.opNorm_comp_le _ _).trans
    (mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _)
      (norm_nonneg _))).trans ?_
  have hn1 := norm_mulComplexCLM_le m c
  have hn2 := norm_particleEmbedCLM_le i
  calc ‖mulComplexCLM m c‖ * (‖fderiv ℝ (yukawaConv lam g_lead) (φ u)‖ * ‖particleEmbedCLM i‖)
      ≤ ‖c‖ * ((C₁ * lam⁻¹ * M_lead) * 1) :=
        mul_le_mul hn1 (mul_le_mul hYuk_bd hn2 (norm_nonneg _) (by positivity))
          (by positivity) (norm_nonneg _)
    _ = C₁ * ‖c‖ * lam⁻¹ * M_lead := by ring

/-- Global $C^{1, 1/2}$ Hölder modulus estimate on `fderiv` for the leading near-linear Yukawa
convolution slice at arbitrary cutoff and Yukawa parameters `(δ, lam)` and multiplier `c : ℂ`. -/
theorem near_lin_lead_fderiv_holder {N M : ℕ} (R : Fin M → EuclideanSpace ℝ (Fin 3)) (i : Fin N)
    {κ C_kato : ℝ} (hκ : 0 < κ) (hCk : 0 ≤ C_kato) {ψ' : Config N → ℂ}
    (hcont : Continuous ψ')
    (hLip : ∀ x y, ‖x - y‖ ≤ 1 →
      ‖ψ' x - ψ' y‖ ≤ C_kato * Real.exp (-κ * ‖x‖) * ‖x - y‖)
    {m : ℕ} {B : ℕ → ℝ} (hIH : SingleParticleBound R i κ ψ' m B) :
    ∃ C_h > 0, ∀ {z : Config N}, 0 < rDist R i z →
      ∀ {δ lam : ℝ}, 0 < δ → δ ≤ rDist R i z / 4 → 0 < lam →
      ∀ (c : ℂ) (u₁ u₂ : EuclideanSpace ℝ (Fin 3)),
        ‖fderiv ℝ (fun v : EuclideanSpace ℝ (Fin 3) ↦
          mulComplexCLM m c (yukawaConv lam (fun y : Config N ↦
            radialCutoff δ (z - y) •
              ({x : Config N | 0 < rDist R i x}.indicator
                (singleDeriv (fun y ↦ ψ' y - ψ' z) i m) y))
            (z + particleEmbed i v))) u₁ -
        fderiv ℝ (fun v : EuclideanSpace ℝ (Fin 3) ↦
          mulComplexCLM m c (yukawaConv lam (fun y : Config N ↦
            radialCutoff δ (z - y) •
              ({x : Config N | 0 < rDist R i x}.indicator
                (singleDeriv (fun y ↦ ψ' y - ψ' z) i m) y))
            (z + particleEmbed i v))) u₂‖ ≤
          C_h * ‖c‖ * lam ^ (-1 / 2 : ℝ) *
            (nearLinBndCoef C_kato κ B m m * rDist R i z * (rDist R i z)⁻¹ ^ m *
              Real.exp (-κ * ‖z‖)) * ‖u₁ - u₂‖ ^ (1 / 2 : ℝ) := by
  obtain ⟨_, _, hYuk1⟩ := exists_hasFDerivAt_yukawaConv (E := Config N)
  obtain ⟨C_h, hCh_pos, hYuk_h⟩ := exists_norm_fderiv_yukawaConv_sub_le (Config N)
  refine ⟨C_h, hCh_pos, fun {z} hz {δ lam} hδ hδ_le hlam c u₁ u₂ ↦ ?_⟩
  set r₀ := rDist R i z
  set M_lead : ℝ := nearLinBndCoef C_kato κ B m m * r₀ * r₀⁻¹ ^ m * Real.exp (-κ * ‖z‖)
  have hKlead_nn : 0 ≤ nearLinBndCoef C_kato κ B m m :=
    nearLinBndCoef_nonneg hCk (fun k hk ↦ (hIH.2 k hk).1.le) m
  have hM_lead_nn : 0 ≤ M_lead := by positivity
  let g_lead := fun y : Config N ↦ radialCutoff δ (z - y) •
    ({x : Config N | 0 < rDist R i x}.indicator (singleDeriv (fun y ↦ ψ' y - ψ' z) i m) y)
  have hg_meas := near_lin_gLead_aestronglyMeasurable R i hcont hIH z δ
  have hg_bd := near_lin_gLead_norm_le R i hκ hCk hLip hIH hz hδ hδ_le
  let φ : EuclideanSpace ℝ (Fin 3) → Config N := fun v ↦ z + particleEmbedCLM i v
  have hfd_at : ∀ v,
      fderiv ℝ (fun w ↦ mulComplexCLM m c (yukawaConv lam g_lead (φ w))) v =
        (mulComplexCLM m c).comp
          ((fderiv ℝ (yukawaConv lam g_lead) (φ v)).comp (particleEmbedCLM i)) := fun v ↦
    ((mulComplexCLM m c).hasFDerivAt.comp v
      (((hYuk1 hlam hg_meas (ae_of_all _ hg_bd)).1
        (φ v)).differentiableAt.hasFDerivAt.comp v
        ((particleEmbedCLM i).hasFDerivAt.const_add z))).fderiv
  change ‖fderiv ℝ (fun w ↦ mulComplexCLM m c (yukawaConv lam g_lead (φ w))) u₁ -
    fderiv ℝ (fun w ↦ mulComplexCLM m c (yukawaConv lam g_lead (φ w))) u₂‖ ≤ _
  rw [hfd_at u₁, hfd_at u₂]
  have hdiff_eq : (mulComplexCLM m c).comp
        ((fderiv ℝ (yukawaConv lam g_lead) (φ u₁)).comp (particleEmbedCLM i)) -
      (mulComplexCLM m c).comp
        ((fderiv ℝ (yukawaConv lam g_lead) (φ u₂)).comp (particleEmbedCLM i)) =
      (mulComplexCLM m c).comp
        ((fderiv ℝ (yukawaConv lam g_lead) (φ u₁) -
          fderiv ℝ (yukawaConv lam g_lead) (φ u₂)).comp (particleEmbedCLM i)) := by
    ext v w; simp [ContinuousLinearMap.comp_apply]
  rw [hdiff_eq]
  refine ((ContinuousLinearMap.opNorm_comp_le _ _).trans
    (mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _)
      (norm_nonneg _))).trans ?_
  have hmod_yuk := hYuk_h hlam hg_meas (ae_of_all _ hg_bd) (φ u₁) (φ u₂)
  have hφ_sub : ‖φ u₁ - φ u₂‖ = ‖u₁ - u₂‖ := by
    dsimp [φ]; rw [add_sub_add_left_eq_sub, ← map_sub, particleEmbedCLM_apply, norm_particleEmbed]
  rw [hφ_sub] at hmod_yuk
  have hn1 := norm_mulComplexCLM_le m c
  have hn2 := norm_particleEmbedCLM_le i
  calc ‖mulComplexCLM m c‖ *
        (‖fderiv ℝ (yukawaConv lam g_lead) (φ u₁) - fderiv ℝ (yukawaConv lam g_lead) (φ u₂)‖ *
          ‖particleEmbedCLM i‖)
      ≤ ‖c‖ * ((C_h * lam ^ (-1 / 2 : ℝ) * M_lead * ‖u₁ - u₂‖ ^ (1 / 2 : ℝ)) * 1) :=
        mul_le_mul hn1 (mul_le_mul hmod_yuk hn2 (norm_nonneg _) (by positivity))
          (by positivity) (norm_nonneg _)
    _ = C_h * ‖c‖ * lam ^ (-1 / 2 : ℝ) * M_lead * ‖u₁ - u₂‖ ^ (1 / 2 : ℝ) := by ring

end NearLinearLead

end PaperLib.Analysis.PDE.CoulombEigenfunction
