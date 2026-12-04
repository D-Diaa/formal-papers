/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.PDE.CoulombEigenfunction.NearLinearLead
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.MeanValue
import TauCeti.MeasureTheory.Integral.Exp.Decay

/-!
# Near-Linear Yukawa Term Estimate for Coulomb Eigenfunctions

Establishes $C^m$ regularity, coordinate difference-quotient bounds, and Cauchy oscillation
estimates for the near-linear Yukawa contribution
$$
  T_{\mathrm{lin}}(u)
  = (\lambda^2 + E) \int \Phi_\lambda(w)\,
      \chi_{16\delta}(z - y)\bigl(\psi'(y) - \psi'(z)\bigr)\,dw,
  \qquad y = z - w + e_i(u),
$$
by splitting $D_u^m T_{\mathrm{lin}}$ into a leading global Yukawa convolution (controlled via
the $C^{1, 1/2}$ Yukawa Hölder modulus) and a product-commutator remainder (controlled via
`smul_iteratedFDeriv_sub_lip`).

## Main declarations

* `near_lin_term_bounds`: $C^m$ regularity, uniform $\Lambda r_0^{-m} e^{-\kappa\|z\|}$
  difference-quotient bound, and $\Lambda^{3/2} \varepsilon^{1/2}$ plus remainder-Lipschitz
  oscillation estimate for the near-linear term.
-/

public section
noncomputable section

namespace CoulombEigenfunction

open Filter InnerProductSpace MeasureTheory Metric Real Set TauCeti Topology
open PaperLib.Analysis.PDE.CoulombEigenfunction
open scoped ContDiff Convolution ENNReal NNReal RealInnerProductSpace

section NearLinearEstimate

private instance isNegInvariant_volume_config' (N : ℕ) :
    (volume : Measure (Config N)).IsNegInvariant :=
  ⟨(LinearIsometryEquiv.neg ℝ).measurePreserving.map_eq⟩

private lemma near_lin_rem_R_smul_prop {N M : ℕ} (R : Fin M → EuclideanSpace ℝ (Fin 3))
    (i : Fin N) {κ C_kato : ℝ} (hκ : 0 < κ) (hCk : 0 ≤ C_kato) {ψ' : Config N → ℂ}
    (hLip : ∀ x y, ‖x - y‖ ≤ 1 →
      ‖ψ' x - ψ' y‖ ≤ C_kato * Real.exp (-κ * ‖x‖) * ‖x - y‖)
    {m : ℕ} {B : ℕ → ℝ} (hIH : SingleParticleBound R i κ ψ' m B)
    {K_smul : ℝ}
    (hSmul : ∀ {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {ρ : ℝ},
      0 < ρ →
      ∀ {f₁ : EuclideanSpace ℝ (Fin 3) → ℝ} {f₂ : EuclideanSpace ℝ (Fin 3) → F},
        ContDiffOn ℝ (m + 2) f₁ (ball 0 ρ) → ContDiffOn ℝ m f₂ (ball 0 ρ) →
        ∀ {A Bnd : ℕ → ℝ}, (∀ a, 0 ≤ A a) → (∀ b, 0 ≤ Bnd b) →
          (∀ a ≤ m + 2, ∀ u ∈ ball 0 ρ, ‖iteratedFDeriv ℝ a f₁ u‖ ≤ A a) →
          (∀ b ≤ m, ∀ u ∈ ball 0 ρ, ‖iteratedFDeriv ℝ b f₂ u‖ ≤ Bnd b) →
          let R := fun u ↦ iteratedFDeriv ℝ m (fun y ↦ f₁ y • f₂ y) u -
            f₁ u • iteratedFDeriv ℝ m f₂ u
          (ContDiffOn ℝ 1 R (ball 0 ρ) ∧
            ∀ u ∈ ball 0 ρ,
              ‖fderiv ℝ R u‖ ≤
                K_smul * ∑ j ∈ Finset.Ico 1 (m + 2), A j * Bnd (m + 1 - j)) ∧
          ∀ {v : EuclideanSpace ℝ (Fin 3)} {L₂ : ℝ}, 0 ≤ L₂ →
            (∀ s : ℝ, s • v ∈ ball 0 ρ →
              ‖iteratedFDeriv ℝ m f₂ (s • v) - iteratedFDeriv ℝ m f₂ 0‖ ≤
                L₂ * |s|) →
            ∀ s : ℝ, s • v ∈ ball 0 ρ →
              ‖fderiv ℝ R (s • v) - fderiv ℝ R 0‖ ≤
                K_smul * (‖v‖ * ∑ j ∈ Finset.Ico 2 (m + 3), A j * Bnd (m + 2 - j) +
                  (if m = 0 then 0 else A 1 * L₂)) * |s|)
    {Crc : ℕ → ℝ} (hCrc_pos : ∀ j : ℕ, 0 < Crc j)
    (hCrc : ∀ (j : ℕ) {δ : ℝ}, 0 < δ → ∀ z : Config N,
      ‖iteratedFDeriv ℝ j (radialCutoff δ) z‖ ≤ Crc j * δ⁻¹ ^ j)
    {z : Config N} (hz : 0 < rDist R i z) :
    let r₀ := rDist R i z
    let δ := r₀ / 128
    let ρ := r₀ / 2048
    let S_A := ∑ j ∈ Finset.Ico 1 (m + 2),
      Crc j * 8 ^ j * nearLinBndCoef C_kato κ B m (m + 1 - j)
    let S_B := ∑ j ∈ Finset.Ico 2 (m + 3),
      Crc j * 8 ^ j * nearLinBndCoef C_kato κ B m (m + 2 - j)
    ∀ w, ‖w‖ < 17 * δ →
      let φ₁ : EuclideanSpace ℝ (Fin 3) → ℝ :=
        fun v ↦ radialCutoff (16 * δ) (w - particleEmbedCLM i v)
      let φ₂ : EuclideanSpace ℝ (Fin 3) → ℂ :=
        fun v ↦ ψ' (z - w + particleEmbed i v) - ψ' z
      let R_w := fun u ↦ iteratedFDeriv ℝ m (fun v ↦ φ₁ v • φ₂ v) u -
        φ₁ u • iteratedFDeriv ℝ m φ₂ u
      (ContDiffOn ℝ 1 R_w (ball 0 ρ) ∧
        ∀ u ∈ ball 0 ρ,
          ‖fderiv ℝ R_w u‖ ≤ K_smul * S_A * r₀⁻¹ ^ m * Real.exp (-κ * ‖z‖)) ∧
      (∀ {v : EuclideanSpace ℝ (Fin 3)} {L₂ : ℝ}, 0 ≤ L₂ →
        (∀ s : ℝ, s • v ∈ ball 0 ρ →
          ‖iteratedFDeriv ℝ m φ₂ (s • v) - iteratedFDeriv ℝ m φ₂ 0‖ ≤
            L₂ * |s|) →
        ∀ s : ℝ, s • v ∈ ball 0 ρ →
          ‖fderiv ℝ R_w (s • v) - fderiv ℝ R_w 0‖ ≤
            K_smul * (‖v‖ * (S_B * r₀⁻¹ ^ (m + 1) * Real.exp (-κ * ‖z‖)) +
              (if m = 0 then 0 else Crc 1 * 8 * r₀⁻¹ * L₂)) * |s|) := by
  dsimp only
  set r₀ := rDist R i z; set δ := r₀ / 128; set ρ := r₀ / 2048
  have hρ : 0 < ρ := by positivity
  let S_A :=
    ∑ j ∈ Finset.Ico 1 (m + 2), Crc j * 8 ^ j * nearLinBndCoef C_kato κ B m (m + 1 - j)
  let S_B :=
    ∑ j ∈ Finset.Ico 2 (m + 3), Crc j * 8 ^ j * nearLinBndCoef C_kato κ B m (m + 2 - j)
  intro w hw
  have hφ₁_cd : ContDiff ℝ ∞ (fun v ↦ radialCutoff (16 * δ) (w - particleEmbedCLM i v)) :=
    (contDiff_radialCutoff (16 * δ)).comp (contDiff_const.sub (particleEmbedCLM i).contDiff)
  have hφ₁_bd : ∀ j u,
      ‖iteratedFDeriv ℝ j (fun v ↦ radialCutoff (16 * δ) (w - particleEmbedCLM i v)) u‖ ≤
        Crc j * (8 * r₀⁻¹) ^ j := fun j u ↦
    (norm_iteratedFDeriv_radialCutoff_sub_embed_le i (16 * δ) w j u).trans
      ((hCrc j (by positivity : 0 < 16 * δ) _).trans_eq (by
        rw [show (16 * δ)⁻¹ = 8 * r₀⁻¹ by dsimp [δ]; ring]))
  have hφ₂ := near_lin_phi2_cd_bd R i hκ hCk hLip hIH (z := z) (w := w) hρ
    (by dsimp [r₀, ρ]; linarith) hz (by dsimp [r₀, δ, ρ] at hw ⊢; linarith)
  have hB_nn : ∀ k ≤ m, 0 ≤ B k := fun k hk ↦ (hIH.2 k hk).1.le
  have hres := hSmul hρ ((hφ₁_cd.of_le (by simp)).contDiffOn) hφ₂.1
    (A := fun j ↦ Crc j * (8 * r₀⁻¹) ^ j)
    (Bnd := fun k ↦
      nearLinBndCoef C_kato κ B m k * r₀ * r₀⁻¹ ^ k * Real.exp (-κ * ‖z‖))
    (fun j ↦ by have := (hCrc_pos j).le; positivity)
    (fun k ↦ mul_nonneg (mul_nonneg (mul_nonneg (nearLinBndCoef_nonneg hCk hB_nn k) hz.le)
      (by positivity)) (Real.exp_pos _).le)
    (fun j _ u _ ↦ hφ₁_bd j u)
    (fun k hk u hu ↦ hφ₂.2 k hk u hu)
  have hSA_eq : (∑ j ∈ Finset.Ico 1 (m + 2),
        (Crc j * (8 * r₀⁻¹) ^ j) *
          (nearLinBndCoef C_kato κ B m (m + 1 - j) * r₀ * r₀⁻¹ ^ (m + 1 - j) *
            Real.exp (-κ * ‖z‖))) =
      S_A * r₀⁻¹ ^ m * Real.exp (-κ * ‖z‖) := by
    rw [Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hj1 : 1 ≤ j := (Finset.mem_Ico.mp hj).1
    have hjm : j ≤ m + 1 := Nat.lt_succ_iff.mp (Finset.mem_Ico.mp hj).2
    have hpow : r₀⁻¹ ^ j * (r₀ * r₀⁻¹ ^ (m + 1 - j)) = r₀⁻¹ ^ m := by
      rw [mul_left_comm, ← pow_add, show j + (m + 1 - j) = m + 1 by omega, pow_succ']
      field_simp [hz.ne']
    rw [mul_pow]
    calc Crc j * (8 ^ j * r₀⁻¹ ^ j) *
          (nearLinBndCoef C_kato κ B m (m + 1 - j) * r₀ * r₀⁻¹ ^ (m + 1 - j) *
            Real.exp (-κ * ‖z‖))
        = Crc j * 8 ^ j * nearLinBndCoef C_kato κ B m (m + 1 - j) *
            (r₀⁻¹ ^ j * (r₀ * r₀⁻¹ ^ (m + 1 - j))) * Real.exp (-κ * ‖z‖) := by ring
      _ = _ := by rw [hpow]
  have hSB_eq : (∑ j ∈ Finset.Ico 2 (m + 3),
        (Crc j * (8 * r₀⁻¹) ^ j) *
          (nearLinBndCoef C_kato κ B m (m + 2 - j) * r₀ * r₀⁻¹ ^ (m + 2 - j) *
            Real.exp (-κ * ‖z‖))) =
      S_B * r₀⁻¹ ^ (m + 1) * Real.exp (-κ * ‖z‖) := by
    rw [Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hj2 : 2 ≤ j := (Finset.mem_Ico.mp hj).1
    have hjm : j ≤ m + 2 := Nat.lt_succ_iff.mp (Finset.mem_Ico.mp hj).2
    have hpow : r₀⁻¹ ^ j * (r₀ * r₀⁻¹ ^ (m + 2 - j)) = r₀⁻¹ ^ (m + 1) := by
      rw [mul_left_comm, ← pow_add, show j + (m + 2 - j) = m + 2 by omega, pow_succ']
      field_simp [hz.ne']
    rw [mul_pow]
    calc Crc j * (8 ^ j * r₀⁻¹ ^ j) *
          (nearLinBndCoef C_kato κ B m (m + 2 - j) * r₀ * r₀⁻¹ ^ (m + 2 - j) *
            Real.exp (-κ * ‖z‖))
        = Crc j * 8 ^ j * nearLinBndCoef C_kato κ B m (m + 2 - j) *
            (r₀⁻¹ ^ j * (r₀ * r₀⁻¹ ^ (m + 2 - j))) * Real.exp (-κ * ‖z‖) := by ring
      _ = _ := by rw [hpow]
  refine ⟨⟨hres.1.1, fun u hu ↦ (hres.1.2 u hu).trans_eq (by rw [hSA_eq]; ring)⟩,
    fun {v L₂} hL₂ hlip s hs ↦ ?_⟩
  refine (hres.2 hL₂ hlip s hs).trans_eq ?_
  rw [hSB_eq]; dsimp only [S_B]; simp only [pow_one, mul_assoc]

private lemma near_lin_g_cdAt {N M : ℕ} (R : Fin M → EuclideanSpace ℝ (Fin 3)) (i : Fin N)
    {κ : ℝ} (hκ : 0 < κ) {ψ' : Config N → ℂ} {m : ℕ} {B : ℕ → ℝ}
    (hIH : SingleParticleBound R i κ ψ' m B) {z w : Config N} (hz : 0 < rDist R i z)
    (hw : ‖w‖ < 17 * (rDist R i z / 128)) {u : EuclideanSpace ℝ (Fin 3)}
    (hu : u ∈ ball 0 (rDist R i z / 2048)) :
    let δ := rDist R i z / 128
    ContDiffAt ℝ m
      (fun v ↦ radialCutoff (16 * δ) (z - (z - w + particleEmbed i v)) •
        (ψ' (z - w + particleEmbed i v) - ψ' z)) u := by
  extract_lets δ
  have hpt : EqOn
      (fun v ↦ radialCutoff (16 * δ) (z - (z - w + particleEmbed i v)) •
        (ψ' (z - w + particleEmbed i v) - ψ' z))
      (fun v ↦ radialCutoff (16 * δ) (w - particleEmbedCLM i v) •
        (ψ' (z - w + particleEmbed i v) - ψ' z))
      (ball 0 (rDist R i z / 2048)) := fun v _ ↦ by
    dsimp only; rw [particleEmbedCLM_apply]; congr 2; abel_nf
  have hφ₁ : ContDiff ℝ ∞ (fun v ↦ radialCutoff (16 * δ) (w - particleEmbedCLM i v)) :=
    (contDiff_radialCutoff (16 * δ)).comp (contDiff_const.sub (particleEmbedCLM i).contDiff)
  have hφ₂ := (psi_shift_bound_of_ih R i hκ hIH hz hw).1.sub (contDiffOn_const (c := ψ' z))
  exact (((hφ₁.contDiffOn.of_le (by simp)).smul hφ₂).congr hpt).contDiffAt
    (isOpen_ball.mem_nhds hu)

private noncomputable def nearLinG_lin {N : ℕ} (ψ' : Config N → ℂ) (z : Config N)
    (δ : ℝ) (y : Config N) : ℂ :=
  radialCutoff (16 * δ) (z - y) • (ψ' y - ψ' z)

private noncomputable def nearLinG_lead {N M : ℕ} (R : Fin M → EuclideanSpace ℝ (Fin 3))
    (i : Fin N) (ψ' : Config N → ℂ) (m : ℕ) (z : Config N) (δ : ℝ) (y : Config N) :
    ContinuousMultilinearMap ℝ (fun _ : Fin m ↦ EuclideanSpace ℝ (Fin 3)) ℂ :=
  radialCutoff (16 * δ) (z - y) •
    ({x : Config N | 0 < rDist R i x}.indicator (singleDeriv (fun y ↦ ψ' y - ψ' z) i m) y)

private noncomputable def nearLinG_rem {N M : ℕ} (R : Fin M → EuclideanSpace ℝ (Fin 3))
    (i : Fin N) (ψ' : Config N → ℂ) (m : ℕ) (lam : ℝ) (z : Config N) (δ : ℝ)
    (w : Config N) (u : EuclideanSpace ℝ (Fin 3)) :
    ContinuousMultilinearMap ℝ (fun _ : Fin m ↦ EuclideanSpace ℝ (Fin 3)) ℂ :=
  yukawaKernel lam w •
    (iteratedFDeriv ℝ m (fun v ↦ nearLinG_lin ψ' z δ (z - w + particleEmbed i v)) u -
      nearLinG_lead R i ψ' m z δ (z - w + particleEmbed i u))

private lemma near_lin_R_eq_smul {N M : ℕ} (R : Fin M → EuclideanSpace ℝ (Fin 3)) (i : Fin N)
    {ψ' : Config N → ℂ} {m : ℕ} {z w : Config N} (hz : 0 < rDist R i z)
    (hw : ‖w‖ < 17 * (rDist R i z / 128)) {u : EuclideanSpace ℝ (Fin 3)}
    (hu : u ∈ ball 0 (rDist R i z / 2048)) :
    let δ := rDist R i z / 128
    let φ₁ : EuclideanSpace ℝ (Fin 3) → ℝ :=
      fun v ↦ radialCutoff (16 * δ) (w - particleEmbedCLM i v)
    let φ₂ : EuclideanSpace ℝ (Fin 3) → ℂ :=
      fun v ↦ ψ' (z - w + particleEmbed i v) - ψ' z
    iteratedFDeriv ℝ m (fun v ↦ nearLinG_lin ψ' z δ (z - w + particleEmbed i v)) u -
        nearLinG_lead R i ψ' m z δ (z - w + particleEmbed i u) =
      iteratedFDeriv ℝ m (fun v ↦ φ₁ v • φ₂ v) u -
        φ₁ u • iteratedFDeriv ℝ m φ₂ u := by
  extract_lets δ φ₁ φ₂
  have hpt : EqOn (fun v ↦ nearLinG_lin ψ' z δ (z - w + particleEmbed i v))
      (fun v ↦ φ₁ v • φ₂ v) (ball 0 (rDist R i z / 2048)) := fun v _ ↦ by
    dsimp [nearLinG_lin, φ₁, φ₂]; rw [particleEmbedCLM_apply]; congr 2; abel_nf
  have h1 :=
    ((Filter.eventuallyEq_of_mem (isOpen_ball.mem_nhds hu) hpt).iteratedFDeriv ℝ m).eq_of_nhds
  have hpos_zwu : 0 < rDist R i (z - w + particleEmbed i u) :=
    lt_trans (by positivity) (rDist_shift_gt_half R i hz hw hu).1
  have h2 : nearLinG_lead R i ψ' m z δ (z - w + particleEmbed i u) =
      φ₁ u • iteratedFDeriv ℝ m φ₂ u := by
    dsimp only [nearLinG_lead]
    have hzmem : z - w + particleEmbed i u ∈ {x : Config N | 0 < rDist R i x} := hpos_zwu
    rw [Set.indicator_of_mem hzmem, singleDeriv_add_particleEmbed]
    dsimp only [φ₁, φ₂]; rw [particleEmbedCLM_apply]; congr 1; congr 1; abel
  rw [h1, h2]

private lemma near_lin_rem_int_cd {N M : ℕ} (R : Fin M → EuclideanSpace ℝ (Fin 3)) (i : Fin N)
    {κ : ℝ} (hκ : 0 < κ) {ψ' : Config N → ℂ} {m : ℕ} {B : ℕ → ℝ}
    (hIH : SingleParticleBound R i κ ψ' m B)
    {lam : ℝ} (hlam : 0 < lam) {z : Config N} (hz : 0 < rDist R i z)
    (hG_meas : ∀ u ∈ ball 0 (rDist R i z / 2048),
      AEStronglyMeasurable (fun w ↦ iteratedFDeriv ℝ m
        (fun v ↦ yukawaKernel lam w •
          (radialCutoff (16 * (rDist R i z / 128)) (z - (z - w + particleEmbed i v)) •
            (ψ' (z - w + particleEmbed i v) - ψ' z))) u) volume)
    {C_prod C_lead C_rem1 : ℝ}
    (hg_bd : ∀ w, ∀ u ∈ ball 0 (rDist R i z / 2048), ‖iteratedFDeriv ℝ m
      (fun v ↦ radialCutoff (16 * (rDist R i z / 128)) (z - (z - w + particleEmbed i v)) •
        (ψ' (z - w + particleEmbed i v) - ψ' z)) u‖ ≤ C_prod)
    (hC_rem1_nn : 0 ≤ C_rem1)
    (hg_lead_meas : AEStronglyMeasurable (fun y ↦
      radialCutoff (16 * (rDist R i z / 128)) (z - y) •
        ({x : Config N | 0 < rDist R i x}.indicator
          (singleDeriv (fun y ↦ ψ' y - ψ' z) i m) y)) volume)
    (hg_lead_bd : ∀ y : Config N,
      ‖radialCutoff (16 * (rDist R i z / 128)) (z - y) •
        ({x : Config N | 0 < rDist R i x}.indicator
          (singleDeriv (fun y ↦ ψ' y - ψ' z) i m) y)‖ ≤ C_lead)
    (hR_smul_prop :
      let r₀ := rDist R i z; let δ := r₀ / 128; let ρ := r₀ / 2048
      ∀ w, ‖w‖ < 17 * δ →
        let φ₁ : EuclideanSpace ℝ (Fin 3) → ℝ :=
          fun v ↦ radialCutoff (16 * δ) (w - particleEmbedCLM i v)
        let φ₂ : EuclideanSpace ℝ (Fin 3) → ℂ :=
          fun v ↦ ψ' (z - w + particleEmbed i v) - ψ' z
        let R_w := fun u ↦
          iteratedFDeriv ℝ m (fun v ↦ φ₁ v • φ₂ v) u -
            φ₁ u • iteratedFDeriv ℝ m φ₂ u
        ContDiffOn ℝ 1 R_w (ball 0 ρ) ∧
          ∀ u ∈ ball 0 ρ, ‖fderiv ℝ R_w u‖ ≤ C_rem1) :
    let r₀ := rDist R i z; let δ := r₀ / 128; let ρ := r₀ / 2048
    let G_rem := nearLinG_rem R i ψ' m lam z δ
    let C_rem0 := C_prod + C_lead
    ContDiffOn ℝ 1 (fun u ↦ ∫ w, G_rem w u) (ball 0 ρ) ∧
      (∀ (k : ℕ), k ≤ 1 → ∀ u ∈ ball 0 ρ,
        iteratedFDeriv ℝ k (fun u ↦ ∫ w, G_rem w u) u =
          ∫ w, iteratedFDeriv ℝ k (G_rem w) u) ∧
      (∀ u ∈ ball 0 ρ, AEStronglyMeasurable (fun w ↦ G_rem w u) volume) ∧
      (∀ (k : ℕ), k ≤ 1 → ∀ u ∈ ball 0 ρ,
        AEStronglyMeasurable (fun w ↦ iteratedFDeriv ℝ k (G_rem w) u) volume) ∧
      (∀ (k : ℕ), k ≤ 1 → ∀ᵐ (w : Config N), ∀ u ∈ ball 0 ρ,
        ‖iteratedFDeriv ℝ k (G_rem w) u‖ ≤
          yukawaKernel lam w * (if k = 0 then C_rem0 else C_rem1)) ∧
      (∀ (k : ℕ), k ≤ 1 → Integrable (fun w : Config N ↦
        yukawaKernel lam w * (if k = 0 then C_rem0 else C_rem1)) volume) := by
  extract_lets r₀ δ ρ G_rem C_rem0
  have hρ : 0 < ρ := by positivity
  let φ₁ : Config N → EuclideanSpace ℝ (Fin 3) → ℝ :=
    fun w v ↦ radialCutoff (16 * δ) (w - particleEmbedCLM i v)
  let φ₂ : Config N → EuclideanSpace ℝ (Fin 3) → ℂ :=
    fun w v ↦ ψ' (z - w + particleEmbed i v) - ψ' z
  let G_lin : Config N → EuclideanSpace ℝ (Fin 3) → ℂ :=
    fun w u ↦ yukawaKernel lam w • nearLinG_lin ψ' z δ (z - w + particleEmbed i u)
  have hvanish : ∀ w : Config N, 17 * δ ≤ ‖w‖ → ∀ v ∈ ball 0 ρ,
      nearLinG_lin ψ' z δ (z - w + particleEmbed i v) = 0 := fun w hw v hv ↦ by
    have hw' : 16 * δ + ρ ≤ ‖w‖ := by dsimp [δ, ρ] at hw ⊢; linarith
    simp [nearLinG_lin, radialCutoff_eq_zero_of_norm_ge (by positivity : 0 < 16 * δ)
      (near_lin_norm_sub_ge i (z := z) hw' hv)]
  have hGrem_cd : ∀ w, ContDiffOn ℝ 1 (G_rem w) (ball 0 ρ) := fun w ↦ by
    by_cases hw : ‖w‖ < 17 * δ
    · have h_eq : EqOn (G_rem w) (fun u ↦ yukawaKernel lam w •
          (iteratedFDeriv ℝ m (fun v ↦ φ₁ w v • φ₂ w v) u -
            φ₁ w u • iteratedFDeriv ℝ m (φ₂ w) u)) (ball 0 ρ) := fun u hu ↦ by
        dsimp only [G_rem]; rw [nearLinG_rem, near_lin_R_eq_smul R i hz hw hu]
      exact ((hR_smul_prop w hw).1.const_smul (yukawaKernel lam w)).congr h_eq
    · push Not at hw
      refine (contDiffOn_const (c := (0 : ContinuousMultilinearMap ℝ
        (fun _ : Fin m ↦ EuclideanSpace ℝ (Fin 3)) ℂ))).congr fun u hu ↦ ?_
      have hzero_g : EventuallyEq (𝓝 u)
          (fun v ↦ nearLinG_lin ψ' z δ (z - w + particleEmbed i v)) 0 :=
        Filter.eventuallyEq_of_mem (isOpen_ball.mem_nhds hu) fun v hv ↦ hvanish w hw v hv
      have hg_m : iteratedFDeriv ℝ m
          (fun v ↦ nearLinG_lin ψ' z δ (z - w + particleEmbed i v)) u = 0 := by
        rw [(hzero_g.iteratedFDeriv ℝ m).eq_of_nhds, iteratedFDeriv_zero, Pi.zero_apply]
      have hg_l : nearLinG_lead R i ψ' m z δ (z - w + particleEmbed i u) = 0 := by
        have hw' : 16 * δ + ρ ≤ ‖w‖ := by dsimp [δ, ρ] at hw ⊢; linarith
        simp [nearLinG_lead, radialCutoff_eq_zero_of_norm_ge (by positivity : 0 < 16 * δ)
          (near_lin_norm_sub_ge i (z := z) hw' hu)]
      dsimp only [G_rem]; rw [nearLinG_rem, hg_m, hg_l, sub_zero, smul_zero]
  have hGrem_meas0 : ∀ u ∈ ball 0 ρ, AEStronglyMeasurable (fun w ↦ G_rem w u) volume :=
    fun u hu ↦ by
      have hdiff : (fun w ↦ G_rem w u) = fun w ↦
          iteratedFDeriv ℝ m (G_lin w) u -
            yukawaKernel lam w • nearLinG_lead R i ψ' m z δ (z - w + particleEmbed i u) :=
        funext fun w ↦ by
          dsimp only [G_rem]; rw [nearLinG_rem]
          by_cases hw : ‖w‖ < 17 * δ
          · have h1 : iteratedFDeriv ℝ m (G_lin w) u =
                yukawaKernel lam w •
                  iteratedFDeriv ℝ m
                    (fun v ↦ nearLinG_lin ψ' z δ (z - w + particleEmbed i v)) u :=
              iteratedFDeriv_const_smul_apply' (R := ℝ) (near_lin_g_cdAt R i hκ hIH hz hw hu)
            rw [h1, smul_sub]
          · push Not at hw
            have hzero : EventuallyEq (𝓝 u) (G_lin w) 0 :=
              Filter.eventuallyEq_of_mem (isOpen_ball.mem_nhds hu) fun v hv ↦ by
                simp [G_lin, hvanish w hw v hv]
            have hzero_g : EventuallyEq (𝓝 u)
                (fun v ↦ nearLinG_lin ψ' z δ (z - w + particleEmbed i v)) 0 :=
              Filter.eventuallyEq_of_mem (isOpen_ball.mem_nhds hu) fun v hv ↦ hvanish w hw v hv
            rw [(hzero.iteratedFDeriv ℝ m).eq_of_nhds, (hzero_g.iteratedFDeriv ℝ m).eq_of_nhds,
              iteratedFDeriv_zero, Pi.zero_apply, smul_sub, smul_zero]
      rw [hdiff]
      have hlead_sh : AEStronglyMeasurable
          (fun w ↦ nearLinG_lead R i ψ' m z δ ((z + particleEmbed i u) - w)) volume :=
        hg_lead_meas.comp_quasiMeasurePreserving
          (quasiMeasurePreserving_sub_left_of_right_invariant volume (z + particleEmbed i u))
      refine (hG_meas u hu).sub
        ((integrable_yukawaKernel (E := Config N) hlam).aestronglyMeasurable.smul ?_)
      refine hlead_sh.congr (ae_of_all _ fun w ↦ ?_)
      change nearLinG_lead R i ψ' m z δ (z + particleEmbed i u - w) = _
      rw [show z + particleEmbed i u - w = z - w + particleEmbed i u by abel]
  have hGrem_meas := aestronglyMeasurable_iteratedFDeriv_of_contDiffOn hGrem_cd hGrem_meas0
  let B_rem : ℕ → Config N → ℝ := fun k w ↦
    yukawaKernel lam w * (if k = 0 then C_rem0 else C_rem1)
  have hB_rem_int : ∀ k ≤ 1, Integrable (B_rem k) volume := fun k _ ↦
    (integrable_yukawaKernel (E := Config N) hlam).mul_const _
  have hGrem_bd : ∀ k ≤ 1, ∀ᵐ w, ∀ u ∈ ball 0 ρ,
      ‖iteratedFDeriv ℝ k (G_rem w) u‖ ≤ B_rem k w :=
    fun k hk ↦ ae_of_all _ fun w u hu ↦ by
      cases k with
      | zero =>
        rw [norm_iteratedFDeriv_zero]
        dsimp only [B_rem, G_rem]; rw [nearLinG_rem]
        simp only [↓reduceIte, norm_smul, Real.norm_of_nonneg (yukawaKernel_nonneg lam w)]
        refine mul_le_mul_of_nonneg_left ?_ (yukawaKernel_nonneg lam w)
        exact (norm_sub_le _ _).trans (add_le_add (hg_bd w u hu) (hg_lead_bd _))
      | succ k' =>
        obtain rfl : k' = 0 := by omega
        dsimp only [B_rem]
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (Nat.succ_ne_zero 0)),
          norm_iteratedFDeriv_one]
        by_cases hw : ‖w‖ < 17 * δ
        · have hcd_rw := (hR_smul_prop w hw).1
          have hev : EventuallyEq (𝓝 u) (G_rem w) (fun v ↦ yukawaKernel lam w •
              (iteratedFDeriv ℝ m (fun v' ↦ φ₁ w v' • φ₂ w v') v -
                φ₁ w v • iteratedFDeriv ℝ m (φ₂ w) v)) :=
            Filter.eventuallyEq_of_mem (isOpen_ball.mem_nhds hu) fun v hv ↦ by
              dsimp only [G_rem]; rw [nearLinG_rem, near_lin_R_eq_smul R i hz hw hv]
          have hda := ((hcd_rw.differentiableOn one_ne_zero u hu).differentiableAt
            (isOpen_ball.mem_nhds hu)).hasFDerivAt.fun_const_smul (yukawaKernel lam w)
          rw [hev.fderiv_eq, hda.fderiv, norm_smul, Real.norm_of_nonneg (yukawaKernel_nonneg lam w)]
          exact mul_le_mul_of_nonneg_left ((hR_smul_prop w hw).2 u hu)
            (yukawaKernel_nonneg lam w)
        · push Not at hw
          have hev : EventuallyEq (𝓝 u) (G_rem w) (Function.const _ 0) :=
            Filter.eventuallyEq_of_mem (isOpen_ball.mem_nhds hu) fun v hv ↦ by
              have hzero_g : EventuallyEq (𝓝 v)
                  (fun v' ↦ nearLinG_lin ψ' z δ (z - w + particleEmbed i v')) 0 :=
                Filter.eventuallyEq_of_mem (isOpen_ball.mem_nhds hv) fun v' hv' ↦
                  hvanish w hw v' hv'
              have hg_m : iteratedFDeriv ℝ m
                  (fun v' ↦ nearLinG_lin ψ' z δ (z - w + particleEmbed i v')) v = 0 := by
                rw [(hzero_g.iteratedFDeriv ℝ m).eq_of_nhds, iteratedFDeriv_zero, Pi.zero_apply]
              have hg_l : nearLinG_lead R i ψ' m z δ (z - w + particleEmbed i v) = 0 := by
                have hw' : 16 * δ + ρ ≤ ‖w‖ := by dsimp [δ, ρ] at hw ⊢; linarith
                simp [nearLinG_lead, radialCutoff_eq_zero_of_norm_ge (by positivity : 0 < 16 * δ)
                  (near_lin_norm_sub_ge i (z := z) hw' hv)]
              dsimp only [G_rem]; rw [nearLinG_rem, hg_m, hg_l, sub_zero, smul_zero]; rfl
          rw [hev.fderiv_eq, fderiv_const, Pi.zero_apply, norm_zero]
          exact mul_nonneg (yukawaKernel_nonneg lam w) hC_rem1_nn
  obtain ⟨hRem_int_cd, hRem_int_eq⟩ := contDiffOn_integral_of_dominated_iteratedFDeriv 1
    hGrem_cd hGrem_meas hB_rem_int hGrem_bd
  exact ⟨hRem_int_cd, hRem_int_eq, hGrem_meas0, hGrem_meas, hGrem_bd, hB_rem_int⟩

private lemma near_lin_rem_fderiv_lip {N M : ℕ} (R : Fin M → EuclideanSpace ℝ (Fin 3))
    (i : Fin N) {E κ : ℝ} (hκ : 0 < κ) {ψ' : Config N → ℂ}
    {m : ℕ} (hm0 : m ≠ 0) {B : ℕ → ℝ} (hIH : SingleParticleBound R i κ ψ' m B)
    {K_smul : ℝ} (hKsmul_nn : 0 ≤ K_smul) {Crc1 : ℝ} (hCrc1_nn : 0 ≤ Crc1)
    {S_B : ℝ} (hSB_nn : 0 ≤ S_B) {lam : ℝ} (hlam : 0 < lam)
    (hlamE_bd : ‖((lam ^ 2 + E : ℝ) : ℂ)‖ ≤ 2 * lam ^ 2)
    {z : Config N} (hz : 0 < rDist R i z)
    (hvanish : ∀ w : Config N, 17 * (rDist R i z / 128) ≤ ‖w‖ →
      ∀ v ∈ ball 0 (rDist R i z / 2048),
        nearLinG_lin ψ' z (rDist R i z / 128) (z - w + particleEmbed i v) = 0)
    (hR_smul_cd : ∀ w, ‖w‖ < 17 * (rDist R i z / 128) →
      ContDiffOn ℝ 1 (fun u ↦
        iteratedFDeriv ℝ m
          (fun v ↦ radialCutoff (16 * (rDist R i z / 128)) (w - particleEmbedCLM i v) •
            (ψ' (z - w + particleEmbed i v) - ψ' z)) u -
        radialCutoff (16 * (rDist R i z / 128)) (w - particleEmbedCLM i u) •
          iteratedFDeriv ℝ m (fun v ↦ ψ' (z - w + particleEmbed i v) - ψ' z) u)
        (ball 0 (rDist R i z / 2048)))
    (hR_smul_lip : ∀ w, ‖w‖ < 17 * (rDist R i z / 128) →
      ∀ {v : EuclideanSpace ℝ (Fin 3)} {L₂ : ℝ}, 0 ≤ L₂ →
        (∀ s : ℝ, s • v ∈ ball 0 (rDist R i z / 2048) →
          ‖iteratedFDeriv ℝ m (fun y ↦ ψ' (z - w + particleEmbed i y) - ψ' z) (s • v) -
            iteratedFDeriv ℝ m (fun y ↦ ψ' (z - w + particleEmbed i y) - ψ' z) 0‖ ≤
            L₂ * |s|) →
        ∀ s : ℝ, s • v ∈ ball 0 (rDist R i z / 2048) →
          ‖fderiv ℝ (fun u ↦
              iteratedFDeriv ℝ m
                (fun y ↦ radialCutoff (16 * (rDist R i z / 128)) (w - particleEmbedCLM i y) •
                  (ψ' (z - w + particleEmbed i y) - ψ' z)) u -
              radialCutoff (16 * (rDist R i z / 128)) (w - particleEmbedCLM i u) •
                iteratedFDeriv ℝ m (fun y ↦ ψ' (z - w + particleEmbed i y) - ψ' z) u)
              (s • v) -
            fderiv ℝ (fun u ↦
              iteratedFDeriv ℝ m
                (fun y ↦ radialCutoff (16 * (rDist R i z / 128)) (w - particleEmbedCLM i y) •
                  (ψ' (z - w + particleEmbed i y) - ψ' z)) u -
              radialCutoff (16 * (rDist R i z / 128)) (w - particleEmbedCLM i u) •
                iteratedFDeriv ℝ m (fun y ↦ ψ' (z - w + particleEmbed i y) - ψ' z) u) 0‖ ≤
            K_smul * (‖v‖ * (S_B * (rDist R i z)⁻¹ ^ (m + 1) * Real.exp (-κ * ‖z‖)) +
              (if m = 0 then 0 else Crc1 * 8 * (rDist R i z)⁻¹ * L₂)) * |s|)
    {C_rem0 C_rem1 : ℝ}
    (hRem_int_cd : ContDiffOn ℝ 1
      (fun u ↦ ∫ w, nearLinG_rem R i ψ' m lam z (rDist R i z / 128) w u)
      (ball 0 (rDist R i z / 2048)))
    (hRem_int_eq : ∀ u ∈ ball 0 (rDist R i z / 2048),
      iteratedFDeriv ℝ 1
        (fun u ↦ ∫ w, nearLinG_rem R i ψ' m lam z (rDist R i z / 128) w u) u =
      ∫ w, iteratedFDeriv ℝ 1 (nearLinG_rem R i ψ' m lam z (rDist R i z / 128) w) u)
    (hGrem_meas : ∀ u ∈ ball 0 (rDist R i z / 2048),
      AEStronglyMeasurable
        (fun w ↦ iteratedFDeriv ℝ 1 (nearLinG_rem R i ψ' m lam z (rDist R i z / 128) w) u)
        volume)
    (hGrem_bd : ∀ᵐ (w : Config N), ∀ u ∈ ball 0 (rDist R i z / 2048),
      ‖iteratedFDeriv ℝ 1 (nearLinG_rem R i ψ' m lam z (rDist R i z / 128) w) u‖ ≤
        yukawaKernel lam w * (if (1 : ℕ) = 0 then C_rem0 else C_rem1))
    (hB_rem_int : Integrable
      (fun w : Config N ↦ yukawaKernel lam w * (if (1 : ℕ) = 0 then C_rem0 else C_rem1)) volume)
    {L₂ : ℝ} (hL₂ : 0 ≤ L₂)
    (hL₂_bd : ∀ w : Config N, ‖w‖ < 17 * (rDist R i z / 128) → ∀ a : Fin 3, ∀ s : ℝ,
      |s| < rDist R i z / 2048 →
        ‖iteratedFDeriv ℝ m (fun v ↦ ψ' (z - w + particleEmbed i v))
            (s • EuclideanSpace.single a 1) -
          iteratedFDeriv ℝ m (fun v ↦ ψ' (z - w + particleEmbed i v)) 0‖ ≤ L₂ * |s|)
    {ε : ℝ} (hε : 0 < ε) (hε_le : ε ≤ 1 / 4096) (a : Fin 3) {s : ℝ}
    (hs : |s| ≤ ε * rDist R i z) :
    let r₀ := rDist R i z
    let δ := r₀ / 128
    let F_m := ContinuousMultilinearMap ℝ (fun _ : Fin m ↦ EuclideanSpace ℝ (Fin 3)) ℂ
    let G_rem := nearLinG_rem R i ψ' m lam z δ
    let Rem_int : EuclideanSpace ℝ (Fin 3) → F_m := fun u ↦
      mulComplexCLM m ((lam ^ 2 + E : ℝ) : ℂ) (∫ w, G_rem w u)
    let L_rem : ℝ := 2 * K_smul * (S_B * r₀⁻¹ ^ (m + 1) * Real.exp (-κ * ‖z‖) +
      Crc1 * 8 * r₀⁻¹ * L₂)
    ‖fderiv ℝ Rem_int (s • EuclideanSpace.single a 1) - fderiv ℝ Rem_int 0‖ ≤
      L_rem * |s| := by
  dsimp only
  set r₀ := rDist R i z; set δ := r₀ / 128; set ρ := r₀ / 2048
  set F_m := ContinuousMultilinearMap ℝ (fun _ : Fin m ↦ EuclideanSpace ℝ (Fin 3)) ℂ
  set G_rem := nearLinG_rem R i ψ' m lam z δ
  let φ₁ : Config N → EuclideanSpace ℝ (Fin 3) → ℝ :=
    fun w v ↦ radialCutoff (16 * δ) (w - particleEmbedCLM i v)
  let φ₂ : Config N → EuclideanSpace ℝ (Fin 3) → ℂ :=
    fun w v ↦ ψ' (z - w + particleEmbed i v) - ψ' z
  let Rem_int : EuclideanSpace ℝ (Fin 3) → F_m := fun u ↦
    mulComplexCLM m ((lam ^ 2 + E : ℝ) : ℂ) (∫ w, G_rem w u)
  let L_rem : ℝ := 2 * K_smul * (S_B * r₀⁻¹ ^ (m + 1) * Real.exp (-κ * ‖z‖) +
    Crc1 * 8 * r₀⁻¹ * L₂)
  have hρ : 0 < ρ := by positivity
  have h0 : (0 : EuclideanSpace ℝ (Fin 3)) ∈ ball 0 ρ := mem_ball_self hρ
  have hs_mem : s • EuclideanSpace.single a (1 : ℝ) ∈ ball 0 ρ := by
    rw [mem_ball_zero_iff, norm_smul, Real.norm_eq_abs, norm_euclideanSingle a, mul_one]
    have : ε * r₀ < ρ := by dsimp [ρ]; nlinarith [hz, hε_le]
    exact hs.trans_lt this
  let e₁ := (continuousMultilinearCurryFin1 ℝ (EuclideanSpace ℝ (Fin 3)) F_m)
  have hfd_at : ∀ v ∈ ball 0 ρ, fderiv ℝ Rem_int v =
      (mulComplexCLM m ((lam ^ 2 + E : ℝ) : ℂ)).comp
        (e₁ (∫ w, iteratedFDeriv ℝ 1 (G_rem w) v)) := fun v hv ↦ by
    have hfd1 := (mulComplexCLM m ((lam ^ 2 + E : ℝ) : ℂ)).hasFDerivAt.comp v
      ((hRem_int_cd.differentiableOn one_ne_zero v hv).differentiableAt
        (isOpen_ball.mem_nhds hv)).hasFDerivAt
    have heq_f : fderiv ℝ (fun v' ↦ ∫ w, G_rem w v') v =
        e₁ (iteratedFDeriv ℝ 1 (fun v' ↦ ∫ w, G_rem w v') v) := by
      ext x; simp [e₁, iteratedFDeriv_one_apply]
    change fderiv ℝ ((mulComplexCLM m ((lam ^ 2 + E : ℝ) : ℂ)) ∘
      (fun v' ↦ ∫ w, G_rem w v')) v = _
    rw [hfd1.fderiv, heq_f, hRem_int_eq v hv]
  rw [hfd_at _ hs_mem, hfd_at 0 h0]
  have hdiff_eq : (mulComplexCLM m ((lam ^ 2 + E : ℝ) : ℂ)).comp
        (e₁ (∫ w, iteratedFDeriv ℝ 1 (G_rem w) (s • EuclideanSpace.single a 1))) -
      (mulComplexCLM m ((lam ^ 2 + E : ℝ) : ℂ)).comp
        (e₁ (∫ w, iteratedFDeriv ℝ 1 (G_rem w) 0)) =
      (mulComplexCLM m ((lam ^ 2 + E : ℝ) : ℂ)).comp
        (e₁ ((∫ w, iteratedFDeriv ℝ 1 (G_rem w) (s • EuclideanSpace.single a 1)) -
          (∫ w, iteratedFDeriv ℝ 1 (G_rem w) 0))) := by
    ext v w; simp [ContinuousLinearMap.comp_apply]
  rw [hdiff_eq]
  have hint_s : Integrable
      (fun w ↦ iteratedFDeriv ℝ 1 (G_rem w) (s • EuclideanSpace.single a 1)) volume :=
    hB_rem_int.mono' (hGrem_meas _ hs_mem) (hGrem_bd.mono fun w hw ↦ hw _ hs_mem)
  have hint_0 : Integrable (fun w ↦ iteratedFDeriv ℝ 1 (G_rem w) 0) volume :=
    hB_rem_int.mono' (hGrem_meas 0 h0) (hGrem_bd.mono fun w hw ↦ hw 0 h0)
  set C_lip_int : ℝ := K_smul * (S_B * r₀⁻¹ ^ (m + 1) * Real.exp (-κ * ‖z‖) +
    Crc1 * 8 * r₀⁻¹ * L₂) * |s|
  have hClip_nn : 0 ≤ C_lip_int := mul_nonneg (mul_nonneg hKsmul_nn
    (add_nonneg (mul_nonneg (mul_nonneg hSB_nn (by positivity)) (Real.exp_pos _).le)
      (mul_nonneg (mul_nonneg (mul_nonneg hCrc1_nn (by norm_num)) (by positivity)) hL₂)))
    (abs_nonneg s)
  have hpt_lip : ∀ w : Config N,
      ‖iteratedFDeriv ℝ 1 (G_rem w) (s • EuclideanSpace.single a 1) -
        iteratedFDeriv ℝ 1 (G_rem w) 0‖ ≤ yukawaKernel lam w * C_lip_int := fun w ↦ by
    rw [← e₁.norm_map]
    have he1_sub : e₁ (iteratedFDeriv ℝ 1 (G_rem w) (s • EuclideanSpace.single a 1) -
          iteratedFDeriv ℝ 1 (G_rem w) 0) =
        fderiv ℝ (G_rem w) (s • EuclideanSpace.single a 1) - fderiv ℝ (G_rem w) 0 := by
      ext x; simp [e₁, iteratedFDeriv_one_apply]
    rw [he1_sub]
    by_cases hw : ‖w‖ < 17 * δ
    · have hcd_rw := hR_smul_cd w hw
      have hev : ∀ v ∈ ball 0 ρ, fderiv ℝ (G_rem w) v =
          yukawaKernel lam w • fderiv ℝ (fun v' ↦ iteratedFDeriv ℝ m
            (fun y ↦ φ₁ w y • φ₂ w y) v' -
              φ₁ w v' • iteratedFDeriv ℝ m (φ₂ w) v') v :=
        fun v hv ↦ by
          have hpe : EventuallyEq (𝓝 v) (G_rem w) (fun v' ↦ yukawaKernel lam w •
              (iteratedFDeriv ℝ m (fun y ↦ φ₁ w y • φ₂ w y) v' -
                φ₁ w v' • iteratedFDeriv ℝ m (φ₂ w) v')) :=
            Filter.eventuallyEq_of_mem (isOpen_ball.mem_nhds hv) fun v' hv' ↦ by
              dsimp only [G_rem]; rw [nearLinG_rem, near_lin_R_eq_smul R i hz hw hv']
          rw [hpe.fderiv_eq, ((hcd_rw.differentiableOn one_ne_zero v hv).differentiableAt
            (isOpen_ball.mem_nhds hv)).hasFDerivAt.fun_const_smul (yukawaKernel lam w)
            |>.fderiv]
      rw [hev _ hs_mem, hev 0 h0, ← smul_sub, norm_smul,
        Real.norm_of_nonneg (yukawaKernel_nonneg lam w)]
      refine mul_le_mul_of_nonneg_left ?_ (yukawaKernel_nonneg lam w)
      have hφ₂_lip : ∀ s' : ℝ, s' • EuclideanSpace.single a (1 : ℝ) ∈ ball 0 ρ →
          ‖iteratedFDeriv ℝ m (φ₂ w) (s' • EuclideanSpace.single a (1 : ℝ)) -
            iteratedFDeriv ℝ m (φ₂ w) 0‖ ≤ L₂ * |s'| := fun s' hs' ↦ by
        have hs'_abs : |s'| < ρ := by
          rw [mem_ball_zero_iff, norm_smul, Real.norm_eq_abs, norm_euclideanSingle a,
            mul_one] at hs'; exact hs'
        have hconst0 : ∀ v, iteratedFDeriv ℝ m
              (fun _ : EuclideanSpace ℝ (Fin 3) ↦ ψ' z) v = 0 := fun v ↦
            congrFun (iteratedFDeriv_const_of_ne hm0 (ψ' z)) v
        have hcd_ψw := (psi_shift_bound_of_ih R i hκ hIH hz hw).1
        have heq_m : ∀ v ∈ ball 0 ρ, iteratedFDeriv ℝ m (φ₂ w) v =
            iteratedFDeriv ℝ m (fun y ↦ ψ' (z - w + particleEmbed i y)) v := fun v hv ↦ by
          dsimp only [φ₂]
          change iteratedFDeriv ℝ m ((fun y ↦ ψ' (z - w + particleEmbed i y)) -
              fun _ ↦ ψ' z) v =
            iteratedFDeriv ℝ m (fun y ↦ ψ' (z - w + particleEmbed i y)) v
          rw [iteratedFDeriv_sub_apply (hcd_ψw.contDiffAt (isOpen_ball.mem_nhds hv))
            contDiffAt_const, hconst0 v, sub_zero]
        rw [heq_m _ hs', heq_m 0 h0]; exact hL₂_bd w hw a s' hs'_abs
      have hsm := hR_smul_lip w hw hL₂ hφ₂_lip s hs_mem
      simp only [norm_euclideanSingle a, one_mul, hm0, ↓reduceIte] at hsm
      exact hsm
    · push Not at hw
      have hzero : ∀ v ∈ ball 0 ρ, fderiv ℝ (G_rem w) v = 0 := fun v hv ↦ by
        have hev : EventuallyEq (𝓝 v) (G_rem w) (Function.const _ 0) :=
          Filter.eventuallyEq_of_mem (isOpen_ball.mem_nhds hv) fun v' hv' ↦ by
            have hzero_g : EventuallyEq (𝓝 v')
                (fun y ↦ nearLinG_lin ψ' z δ (z - w + particleEmbed i y)) 0 :=
              Filter.eventuallyEq_of_mem (isOpen_ball.mem_nhds hv') fun y hy ↦ by
                dsimp only [nearLinG_lin]; exact hvanish w hw y hy
            have hg_m : iteratedFDeriv ℝ m
                (fun y ↦ nearLinG_lin ψ' z δ (z - w + particleEmbed i y)) v' = 0 := by
              rw [(hzero_g.iteratedFDeriv ℝ m).eq_of_nhds, iteratedFDeriv_zero, Pi.zero_apply]
            have hg_l : nearLinG_lead R i ψ' m z δ (z - w + particleEmbed i v') = 0 := by
              have hw' : 16 * δ + ρ ≤ ‖w‖ := by dsimp [δ, ρ] at hw ⊢; linarith
              rw [nearLinG_lead, radialCutoff_eq_zero_of_norm_ge (by positivity : 0 < 16 * δ)
                (near_lin_norm_sub_ge i (z := z) hw' hv'), zero_smul]
            dsimp only [G_rem]; rw [nearLinG_rem, hg_m, hg_l, sub_zero, smul_zero]; rfl
        rw [hev.fderiv_eq, fderiv_const, Pi.zero_apply]
      rw [hzero _ hs_mem, hzero 0 h0, sub_zero, norm_zero]
      exact mul_nonneg (yukawaKernel_nonneg lam w) hClip_nn
  have hint_bd : ‖∫ w, iteratedFDeriv ℝ 1 (G_rem w) (s • EuclideanSpace.single a 1) -
        iteratedFDeriv ℝ 1 (G_rem w) 0‖ ≤ (lam ^ 2)⁻¹ * C_lip_int := by
    refine (norm_integral_le_of_norm_le
      ((integrable_yukawaKernel (E := Config N) hlam).mul_const C_lip_int)
      (ae_of_all _ hpt_lip)).trans_eq ?_
    rw [integral_mul_const, integral_yukawaKernel hlam]
  have hlam_cancel : (2 * lam ^ 2) * ((lam ^ 2)⁻¹ * C_lip_int) = 2 * C_lip_int := by
    rw [← mul_assoc, mul_assoc 2, mul_inv_cancel₀ (pow_ne_zero 2 hlam.ne'), mul_one]
  calc ‖(mulComplexCLM m ((lam ^ 2 + E : ℝ) : ℂ)).comp
        (e₁ ((∫ w, iteratedFDeriv ℝ 1 (G_rem w) (s • EuclideanSpace.single a 1)) -
          (∫ w, iteratedFDeriv ℝ 1 (G_rem w) 0)))‖
      ≤ ‖mulComplexCLM m ((lam ^ 2 + E : ℝ) : ℂ)‖ *
          ‖e₁ ((∫ w, iteratedFDeriv ℝ 1 (G_rem w) (s • EuclideanSpace.single a 1)) -
            (∫ w, iteratedFDeriv ℝ 1 (G_rem w) 0))‖ :=
        ContinuousLinearMap.opNorm_comp_le _ _
    _ = ‖mulComplexCLM m ((lam ^ 2 + E : ℝ) : ℂ)‖ *
          ‖∫ w, iteratedFDeriv ℝ 1 (G_rem w) (s • EuclideanSpace.single a 1) -
            iteratedFDeriv ℝ 1 (G_rem w) 0‖ := by
        rw [e₁.norm_map, ← integral_sub hint_s hint_0]
    _ ≤ (2 * lam ^ 2) * ((lam ^ 2)⁻¹ * C_lip_int) :=
        mul_le_mul ((norm_mulComplexCLM_le m _).trans hlamE_bd) hint_bd (norm_nonneg _)
          (by positivity)
    _ = L_rem * |s| := by rw [hlam_cancel]; dsimp [L_rem, C_lip_int]; ring

private lemma near_lin_rem_prop {N M : ℕ} (R : Fin M → EuclideanSpace ℝ (Fin 3)) (i : Fin N)
    {E κ C_kato : ℝ} (hκ : 0 < κ) (hCk : 0 ≤ C_kato) {ψ' : Config N → ℂ}
    {m : ℕ} {B : ℕ → ℝ} (hIH : SingleParticleBound R i κ ψ' m B)
    {K_smul : ℝ} (hKsmul_nn : 0 ≤ K_smul)
    {Crc : ℕ → ℝ} (hCrc_pos : ∀ j : ℕ, 0 < Crc j)
    {S_A S_B : ℝ} (hSA_nn : 0 ≤ S_A) (hSB_nn : 0 ≤ S_B)
    {Λ : ℝ} (hΛ1 : 1 ≤ Λ) (hΛ_ge : 8 * κ + |E| + 1 ≤ Λ)
    {z : Config N} (hz : 0 < rDist R i z)
    (hR_smul_prop :
      let r₀ := rDist R i z; let δ := r₀ / 128; let ρ := r₀ / 2048
      ∀ w, ‖w‖ < 17 * δ →
        let φ₁ : EuclideanSpace ℝ (Fin 3) → ℝ :=
          fun v ↦ radialCutoff (16 * δ) (w - particleEmbedCLM i v)
        let φ₂ : EuclideanSpace ℝ (Fin 3) → ℂ :=
          fun v ↦ ψ' (z - w + particleEmbed i v) - ψ' z
        let R_w := fun u ↦
          iteratedFDeriv ℝ m (fun v ↦ φ₁ v • φ₂ v) u -
            φ₁ u • iteratedFDeriv ℝ m φ₂ u
        (ContDiffOn ℝ 1 R_w (ball 0 ρ) ∧
          ∀ u ∈ ball 0 ρ,
            ‖fderiv ℝ R_w u‖ ≤ K_smul * S_A * r₀⁻¹ ^ m * Real.exp (-κ * ‖z‖)) ∧
        (∀ {v : EuclideanSpace ℝ (Fin 3)} {L₂ : ℝ}, 0 ≤ L₂ →
          (∀ s : ℝ, s • v ∈ ball 0 ρ →
            ‖iteratedFDeriv ℝ m φ₂ (s • v) - iteratedFDeriv ℝ m φ₂ 0‖ ≤
              L₂ * |s|) →
          ∀ s : ℝ, s • v ∈ ball 0 ρ →
            ‖fderiv ℝ R_w (s • v) - fderiv ℝ R_w 0‖ ≤
              K_smul * (‖v‖ * (S_B * r₀⁻¹ ^ (m + 1) * Real.exp (-κ * ‖z‖)) +
                (if m = 0 then 0 else Crc 1 * 8 * r₀⁻¹ * L₂)) * |s|))
    (hInt_cd : ContDiffOn ℝ m (fun u ↦ ∫ w, yukawaKernel (128 * Λ / rDist R i z) w •
      (radialCutoff (16 * (rDist R i z / 128)) (z - (z - w + particleEmbed i u)) •
        (ψ' (z - w + particleEmbed i u) - ψ' z))) (ball 0 (rDist R i z / 2048)))
    (hInt_eq : ∀ u ∈ ball 0 (rDist R i z / 2048),
      iteratedFDeriv ℝ m (fun u ↦ ∫ w, yukawaKernel (128 * Λ / rDist R i z) w •
        (radialCutoff (16 * (rDist R i z / 128)) (z - (z - w + particleEmbed i u)) •
          (ψ' (z - w + particleEmbed i u) - ψ' z))) u =
      ∫ w, iteratedFDeriv ℝ m (fun v ↦ yukawaKernel (128 * Λ / rDist R i z) w •
        (radialCutoff (16 * (rDist R i z / 128)) (z - (z - w + particleEmbed i v)) •
          (ψ' (z - w + particleEmbed i v) - ψ' z))) u)
    (hG_meas : ∀ u ∈ ball 0 (rDist R i z / 2048),
      AEStronglyMeasurable (fun w ↦ iteratedFDeriv ℝ m
        (fun v ↦ yukawaKernel (128 * Λ / rDist R i z) w •
          (radialCutoff (16 * (rDist R i z / 128)) (z - (z - w + particleEmbed i v)) •
            (ψ' (z - w + particleEmbed i v) - ψ' z))) u) volume)
    {C_prod : ℝ}
    (hg_bd : ∀ w, ∀ u ∈ ball 0 (rDist R i z / 2048), ‖iteratedFDeriv ℝ m
      (fun v ↦ radialCutoff (16 * (rDist R i z / 128)) (z - (z - w + particleEmbed i v)) •
        (ψ' (z - w + particleEmbed i v) - ψ' z)) u‖ ≤ C_prod)
    (hg_lead_meas : AEStronglyMeasurable (fun y ↦
      radialCutoff (16 * (rDist R i z / 128)) (z - y) •
        ({x : Config N | 0 < rDist R i x}.indicator
          (singleDeriv (fun y ↦ ψ' y - ψ' z) i m) y)) volume)
    (hg_lead_bd : ∀ y : Config N,
      ‖radialCutoff (16 * (rDist R i z / 128)) (z - y) •
        ({x : Config N | 0 < rDist R i x}.indicator
          (singleDeriv (fun y ↦ ψ' y - ψ' z) i m) y)‖ ≤
        nearLinBndCoef C_kato κ B m m * rDist R i z * (rDist R i z)⁻¹ ^ m *
          Real.exp (-κ * ‖z‖)) :
    let r₀ := rDist R i z
    let δ := r₀ / 128
    let lam := 128 * Λ / r₀
    let ρ := r₀ / 2048
    let F_m := ContinuousMultilinearMap ℝ (fun _ : Fin m ↦ EuclideanSpace ℝ (Fin 3)) ℂ
    let g_lin : Config N → ℂ := fun y ↦ radialCutoff (16 * δ) (z - y) • (ψ' y - ψ' z)
    let g_lead : Config N → F_m := fun y ↦
      radialCutoff (16 * δ) (z - y) •
        ({x : Config N | 0 < rDist R i x}.indicator (singleDeriv (fun y ↦ ψ' y - ψ' z) i m) y)
    let Lead : EuclideanSpace ℝ (Fin 3) → F_m := fun u ↦
      mulComplexCLM m ((lam ^ 2 + E : ℝ) : ℂ) (yukawaConv lam g_lead (z + particleEmbed i u))
    let Rem_lin : EuclideanSpace ℝ (Fin 3) → F_m := fun u ↦
      iteratedFDeriv ℝ m (fun v ↦ ((lam ^ 2 + E : ℝ) : ℂ) *
        ∫ w, yukawaKernel lam w • g_lin (z - w + particleEmbed i v)) u - Lead u
    ContDiffOn ℝ 1 Rem_lin (ball 0 ρ) ∧
      (∀ u ∈ ball 0 ρ,
        ‖fderiv ℝ Rem_lin u‖ ≤
          2 * K_smul * S_A * r₀⁻¹ ^ m * Real.exp (-κ * ‖z‖)) ∧
      (∀ {L₂ : ℝ}, 0 ≤ L₂ →
        (∀ w : Config N, ‖w‖ < 17 * δ → ∀ a : Fin 3, ∀ s : ℝ, |s| < ρ →
          ‖iteratedFDeriv ℝ m (fun v ↦ ψ' (z - w + particleEmbed i v))
              (s • EuclideanSpace.single a 1) -
            iteratedFDeriv ℝ m (fun v ↦ ψ' (z - w + particleEmbed i v)) 0‖ ≤
              L₂ * |s|) →
        ∀ {ε : ℝ}, 0 < ε → ε ≤ 1 / 4096 →
          ∀ (a : Fin 3) {s₁ s₂ : ℝ}, s₁ ≠ 0 → s₂ ≠ 0 →
            |s₁| ≤ ε * r₀ → |s₂| ≤ ε * r₀ →
            ‖s₁⁻¹ • (Rem_lin (s₁ • EuclideanSpace.single a 1) - Rem_lin 0) -
              s₂⁻¹ • (Rem_lin (s₂ • EuclideanSpace.single a 1) - Rem_lin 0)‖ ≤
              4 * K_smul * S_B * r₀⁻¹ ^ m * Real.exp (-κ * ‖z‖) * ε ^ (1 / 2 : ℝ) +
              (if m = 0 then 0 else
                (4 * K_smul * (Crc 1 * 8) + 1) * r₀⁻¹ * L₂ * (ε * r₀))) := by
  extract_lets r₀ δ lam ρ F_m g_lin g_lead Lead Rem_lin
  have hδ : 0 < δ := by positivity
  have hlam : 0 < lam := by positivity
  have hρ : 0 < ρ := by positivity
  have hr₀1 : r₀ ≤ 1 := rDist_le_one R i z
  have hlam_ge_Λ : Λ ≤ lam := by dsimp [lam]; rw [le_div_iff₀ hz]; nlinarith
  have hlamE_bd : ‖((lam ^ 2 + E : ℝ) : ℂ)‖ ≤ 2 * lam ^ 2 := by
    rw [Complex.norm_real, Real.norm_eq_abs]
    have h1 : 1 ≤ lam := hΛ1.trans hlam_ge_Λ
    have hE : |E| ≤ lam := by linarith [hΛ_ge, hlam_ge_Λ]
    exact (abs_add_le _ _).trans (by rw [abs_of_pos (sq_pos_of_pos hlam)]; nlinarith)
  let G_lin : Config N → EuclideanSpace ℝ (Fin 3) → ℂ :=
    fun w u ↦ yukawaKernel lam w • g_lin (z - w + particleEmbed i u)
  set K_lead := nearLinBndCoef C_kato κ B m m
  set M_lead : ℝ := K_lead * r₀ * r₀⁻¹ ^ m * Real.exp (-κ * ‖z‖)
  have hB_nn : ∀ k ≤ m, 0 ≤ B k := fun k hk ↦ (hIH.2 k hk).1.le
  have hM_lead_nn : 0 ≤ M_lead := by
    have := nearLinBndCoef_nonneg (κ := κ) hCk hB_nn m; positivity
  let C_rem1 : ℝ := K_smul * S_A * r₀⁻¹ ^ m * Real.exp (-κ * ‖z‖)
  have hCrem1_nn : 0 ≤ C_rem1 := by positivity
  have hvanish : ∀ w : Config N, 17 * δ ≤ ‖w‖ → ∀ v ∈ ball 0 ρ,
      g_lin (z - w + particleEmbed i v) = 0 := fun w hw v hv ↦ by
    have hw' : 16 * δ + ρ ≤ ‖w‖ := by dsimp [δ, ρ] at hw ⊢; linarith
    simp [g_lin, radialCutoff_eq_zero_of_norm_ge (by positivity : 0 < 16 * δ)
      (near_lin_norm_sub_ge i (z := z) hw' hv)]
  let G_rem := nearLinG_rem R i ψ' m lam z δ
  obtain ⟨hRem_int_cd, hRem_int_eq, hGrem_meas0, hGrem_meas, hGrem_bd, hB_rem_int⟩ :=
    near_lin_rem_int_cd R i hκ hIH hlam hz hG_meas hg_bd (C_rem1 := C_rem1) hCrem1_nn
      hg_lead_meas hg_lead_bd (fun w hw ↦ (hR_smul_prop w hw).1)
  let Rem_int : EuclideanSpace ℝ (Fin 3) → F_m := fun u ↦
    mulComplexCLM m ((lam ^ 2 + E : ℝ) : ℂ) (∫ w, G_rem w u)
  have hRem_int_cd' : ContDiffOn ℝ 1 Rem_int (ball 0 ρ) :=
    (mulComplexCLM m ((lam ^ 2 + E : ℝ) : ℂ)).contDiff.comp_contDiffOn hRem_int_cd
  have hRem_eqOn : EqOn Rem_lin Rem_int (ball 0 ρ) := fun u hu ↦ by
    let L : ℂ →L[ℝ] ℂ := mulCLM ((lam ^ 2 + E : ℝ) : ℂ)
    have hL_eq : (fun v ↦ ((lam ^ 2 + E : ℝ) : ℂ) *
          ∫ w, yukawaKernel lam w • g_lin (z - w + particleEmbed i v)) =
        L ∘ (fun u ↦ ∫ w, yukawaKernel lam w •
          (radialCutoff (16 * δ) (z - (z - w + particleEmbed i u)) •
            (ψ' (z - w + particleEmbed i u) - ψ' z))) := rfl
    dsimp only [Rem_lin]
    rw [hL_eq,
      L.iteratedFDeriv_comp_left (hInt_cd.contDiffAt (isOpen_ball.mem_nhds hu)) (i := m) le_rfl,
      hInt_eq u hu]
    have hI_lead : Integrable (fun w ↦ yukawaKernel lam w • g_lead (z - w + particleEmbed i u))
        volume := by
      have hlead_sh : AEStronglyMeasurable (fun w ↦ g_lead ((z + particleEmbed i u) - w))
          volume :=
        hg_lead_meas.comp_quasiMeasurePreserving
          (quasiMeasurePreserving_sub_left_of_right_invariant volume (z + particleEmbed i u))
      refine ((integrable_yukawaKernel (E := Config N) hlam).mul_const M_lead).mono'
        ((integrable_yukawaKernel (E := Config N) hlam).aestronglyMeasurable.smul
          (hlead_sh.congr (ae_of_all _ fun w ↦ by
            change g_lead (z + particleEmbed i u - w) = g_lead (z - w + particleEmbed i u)
            rw [show z + particleEmbed i u - w = z - w + particleEmbed i u by abel])))
        (ae_of_all _ fun w ↦ ?_)
      rw [norm_smul, Real.norm_of_nonneg (yukawaKernel_nonneg lam w)]
      exact mul_le_mul_of_nonneg_left (hg_lead_bd _) (yukawaKernel_nonneg lam w)
    have hI_rem : Integrable (fun w ↦ G_rem w u) volume :=
      (hB_rem_int 0 (by simp)).mono' (hGrem_meas0 u hu)
        ((hGrem_bd 0 (by simp)).mono fun w hw ↦ by simpa [norm_iteratedFDeriv_zero] using hw u hu)
    have hpt_G : (fun w ↦ iteratedFDeriv ℝ m (fun v ↦ yukawaKernel lam w •
          (radialCutoff (16 * δ) (z - (z - w + particleEmbed i v)) •
            (ψ' (z - w + particleEmbed i v) - ψ' z))) u) =
        (fun w ↦ yukawaKernel lam w • g_lead (z - w + particleEmbed i u) + G_rem w u) := by
      ext w
      dsimp only [G_rem]; rw [nearLinG_rem]
      have hglin_eq : G_lin w = fun v ↦ yukawaKernel lam w •
          (radialCutoff (16 * δ) (z - (z - w + particleEmbed i v)) •
            (ψ' (z - w + particleEmbed i v) - ψ' z)) := rfl
      have hg_eq : g_lead (z - w + particleEmbed i u) =
          nearLinG_lead R i ψ' m z δ (z - w + particleEmbed i u) := rfl
      by_cases hw : ‖w‖ < 17 * δ
      · have h1 : iteratedFDeriv ℝ m (G_lin w) u =
            yukawaKernel lam w •
              iteratedFDeriv ℝ m
                (fun v ↦ nearLinG_lin ψ' z δ (z - w + particleEmbed i v)) u :=
          iteratedFDeriv_const_smul_apply' (R := ℝ) (near_lin_g_cdAt R i hκ hIH hz hw hu)
        rw [← hglin_eq, h1, hg_eq, smul_sub]; abel_nf
      · push Not at hw
        have hzero : EventuallyEq (𝓝 u) (G_lin w) 0 :=
          Filter.eventuallyEq_of_mem (isOpen_ball.mem_nhds hu) fun v hv ↦ by
            simp [G_lin, hvanish w hw v hv]
        have hzero_g : EventuallyEq (𝓝 u)
            (fun v ↦ nearLinG_lin ψ' z δ (z - w + particleEmbed i v)) 0 :=
          Filter.eventuallyEq_of_mem (isOpen_ball.mem_nhds hu) fun v hv ↦ hvanish w hw v hv
        rw [← hglin_eq, (hzero.iteratedFDeriv ℝ m).eq_of_nhds,
          (hzero_g.iteratedFDeriv ℝ m).eq_of_nhds, iteratedFDeriv_zero, Pi.zero_apply,
          hg_eq, smul_sub, smul_zero]; abel_nf
    have hcov : (∫ w, yukawaKernel lam w • g_lead (z - w + particleEmbed i u)) =
        yukawaConv lam g_lead (z + particleEmbed i u) := by
      rw [yukawaConv_def, ← integral_sub_left_eq_self
        (fun w ↦ yukawaKernel lam w • g_lead (z - w + particleEmbed i u)) volume
        (z + particleEmbed i u)]
      refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
      change yukawaKernel lam _ • g_lead (z - (z + particleEmbed i u - y) + particleEmbed i u) =
        yukawaKernel lam _ • g_lead y
      rw [show z - (z + particleEmbed i u - y) + particleEmbed i u = y by abel]
    have hcomp_eq : ∀ M : F_m,
        L.compContinuousMultilinearMap M =
          mulComplexCLM m ((lam ^ 2 + E : ℝ) : ℂ) M := fun M ↦ by
      ext w; simp [L, mulCLM_apply, mulComplexCLM_apply]
    rw [hpt_G, integral_add hI_lead hI_rem, hcov, hcomp_eq, map_add]
    dsimp only [Lead, Rem_int]; abel
  have hRem_cd : ContDiffOn ℝ 1 Rem_lin (ball 0 ρ) := hRem_int_cd'.congr hRem_eqOn
  have hRem_fderiv : ∀ u ∈ ball 0 ρ, ‖fderiv ℝ Rem_lin u‖ ≤
      2 * K_smul * S_A * r₀⁻¹ ^ m * Real.exp (-κ * ‖z‖) := fun u hu ↦ by
    have hev : EventuallyEq (𝓝 u) Rem_lin Rem_int :=
      Filter.eventuallyEq_of_mem (isOpen_ball.mem_nhds hu) hRem_eqOn
    rw [hev.fderiv_eq]
    have hfd : HasFDerivAt Rem_int
        ((mulComplexCLM m ((lam ^ 2 + E : ℝ) : ℂ)).comp
          (fderiv ℝ (fun v ↦ ∫ w, G_rem w v) u)) u :=
      (mulComplexCLM m ((lam ^ 2 + E : ℝ) : ℂ)).hasFDerivAt.comp u
        ((hRem_int_cd.differentiableOn one_ne_zero u hu).differentiableAt
          (isOpen_ball.mem_nhds hu)).hasFDerivAt
    rw [hfd.fderiv]
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
    have hbd_int : ‖fderiv ℝ (fun v ↦ ∫ w, G_rem w v) u‖ ≤
        (lam ^ 2)⁻¹ * (K_smul * S_A * r₀⁻¹ ^ m * Real.exp (-κ * ‖z‖)) := by
      rw [← norm_iteratedFDeriv_one, hRem_int_eq 1 le_rfl u hu]
      refine (norm_integral_le_of_norm_le (hB_rem_int 1 le_rfl)
        ((hGrem_bd 1 le_rfl).mono fun w hw ↦ hw u hu)).trans_eq ?_
      simp only [one_ne_zero, ↓reduceIte, integral_mul_const, integral_yukawaKernel hlam]
      rfl
    have hlam_cancel : (2 * lam ^ 2) *
        ((lam ^ 2)⁻¹ * (K_smul * S_A * r₀⁻¹ ^ m * Real.exp (-κ * ‖z‖))) =
        2 * K_smul * S_A * r₀⁻¹ ^ m * Real.exp (-κ * ‖z‖) := by
      rw [← mul_assoc, mul_assoc 2, mul_inv_cancel₀ (pow_ne_zero 2 hlam.ne'), mul_one]
      ring
    calc ‖mulComplexCLM m ((lam ^ 2 + E : ℝ) : ℂ)‖ *
          ‖fderiv ℝ (fun v ↦ ∫ w, G_rem w v) u‖
        ≤ (2 * lam ^ 2) *
            ((lam ^ 2)⁻¹ * (K_smul * S_A * r₀⁻¹ ^ m * Real.exp (-κ * ‖z‖))) :=
          mul_le_mul ((norm_mulComplexCLM_le m _).trans hlamE_bd) hbd_int
            (norm_nonneg (fderiv ℝ (fun v ↦ ∫ w, G_rem w v) u)) (by positivity)
      _ = 2 * K_smul * S_A * r₀⁻¹ ^ m * Real.exp (-κ * ‖z‖) := hlam_cancel
  refine ⟨hRem_cd, hRem_fderiv,
    fun {L₂} hL₂ hL₂_bd {ε} hε hε_le a {s₁ s₂} hs₁0 hs₂0 hs₁ hs₂ ↦ ?_⟩
  have h0 : (0 : EuclideanSpace ℝ (Fin 3)) ∈ ball 0 ρ := mem_ball_self hρ
  have h2er : 2 * (ε * r₀) ≤ ρ := by dsimp [ρ]; nlinarith [hz, hε_le]
  have hs₁_mem : s₁ • EuclideanSpace.single a (1 : ℝ) ∈ ball 0 ρ := by
    rw [mem_ball_zero_iff, norm_smul, Real.norm_eq_abs, norm_euclideanSingle a, mul_one]
    have : ε * r₀ < ρ := by dsimp [ρ]; nlinarith [hz, hε_le]
    exact hs₁.trans_lt this
  have hs₂_mem : s₂ • EuclideanSpace.single a (1 : ℝ) ∈ ball 0 ρ := by
    rw [mem_ball_zero_iff, norm_smul, Real.norm_eq_abs, norm_euclideanSingle a, mul_one]
    have : ε * r₀ < ρ := by dsimp [ρ]; nlinarith [hz, hε_le]
    exact hs₂.trans_lt this
  rw [hRem_eqOn hs₁_mem, hRem_eqOn hs₂_mem, hRem_eqOn h0]
  by_cases hm0 : m = 0
  · subst hm0
    have hRem0 : ∀ u ∈ ball 0 ρ, Rem_int u = 0 := fun u hu ↦ by
      have hz_eq : ∀ w' : Config N, G_rem w' u = 0 := fun w' ↦ by
        dsimp only [G_rem]; rw [nearLinG_rem]
        by_cases hw' : ‖w'‖ < 17 * δ
        · rw [near_lin_R_eq_smul R i hz hw' hu]
          ext x; simp
        · push Not at hw'
          have hzero_g : EventuallyEq (𝓝 u)
              (fun v ↦ nearLinG_lin ψ' z δ (z - w' + particleEmbed i v)) 0 :=
            Filter.eventuallyEq_of_mem (isOpen_ball.mem_nhds hu) fun v hv ↦ by
              dsimp only [nearLinG_lin]; exact hvanish w' hw' v hv
          have hg_m : iteratedFDeriv ℝ 0
              (fun v ↦ nearLinG_lin ψ' z δ (z - w' + particleEmbed i v)) u = 0 := by
            rw [(hzero_g.iteratedFDeriv ℝ 0).eq_of_nhds, iteratedFDeriv_zero, Pi.zero_apply]
          have hg_l : nearLinG_lead R i ψ' 0 z δ (z - w' + particleEmbed i u) = 0 := by
            have hw'' : 16 * δ + ρ ≤ ‖w'‖ := by dsimp [δ, ρ] at hw' ⊢; linarith
            rw [nearLinG_lead, radialCutoff_eq_zero_of_norm_ge (by positivity : 0 < 16 * δ)
              (near_lin_norm_sub_ge i (z := z) hw'' hu), zero_smul]
          rw [hg_m, hg_l, sub_zero, smul_zero]
      dsimp only [Rem_int]; simp [hz_eq]
    rw [hRem0 _ hs₁_mem, hRem0 _ hs₂_mem, hRem0 0 h0, sub_self, smul_zero, smul_zero,
      sub_self, norm_zero]
    simp only [↓reduceIte, add_zero]
    exact mul_nonneg (mul_nonneg (by positivity) (Real.exp_pos _).le) (by positivity)
  · simp only [hm0, ↓reduceIte]
    set L_rem : ℝ := 2 * K_smul * (S_B * r₀⁻¹ ^ (m + 1) * Real.exp (-κ * ‖z‖) +
      Crc 1 * 8 * r₀⁻¹ * L₂)
    have hCrc1_nn : 0 ≤ Crc 1 := (hCrc_pos 1).le
    have hLrem_nn : 0 ≤ L_rem := by positivity
    have hRem_lip : ∀ s : ℝ, |s| ≤ ε * r₀ →
        ‖fderiv ℝ Rem_int (s • EuclideanSpace.single a 1) - fderiv ℝ Rem_int 0‖ ≤
          L_rem * |s| :=
      fun s hs ↦
        near_lin_rem_fderiv_lip R i hκ hm0 hIH hKsmul_nn hCrc1_nn hSB_nn hlam hlamE_bd hz
          hvanish (fun w hw ↦ (hR_smul_prop w hw).1.1)
          (fun w hw {v L2} hL2 hlip s' hs' ↦ (hR_smul_prop w hw).2 hL2 hlip s' hs')
          hRem_int_cd (hRem_int_eq 1 le_rfl) (hGrem_meas 1 le_rfl)
          (hGrem_bd 1 le_rfl) (hB_rem_int 1 le_rfl) hL₂ hL₂_bd hε hε_le a hs
    have hdiff_dq := norm_diffQuot_sub_diffQuot_of_fderiv_lip_le (by positivity : 0 < ε * r₀)
      hLrem_nn (hRem_int_cd'.mono (ball_subset_ball h2er)) a hRem_lip hs₁0 hs₂0 hs₁ hs₂
    have hε_le1 : ε ≤ ε ^ (1 / 2 : ℝ) := by
      have hε1 : ε ≤ 1 := hε_le.trans (by norm_num)
      simpa using Real.rpow_le_rpow_of_exponent_ge hε hε1 (by norm_num : (1 / 2 : ℝ) ≤ 1)
    calc ‖s₁⁻¹ • (Rem_int (s₁ • EuclideanSpace.single a 1) - Rem_int 0) -
          s₂⁻¹ • (Rem_int (s₂ • EuclideanSpace.single a 1) - Rem_int 0)‖
        ≤ 2 * L_rem * (ε * r₀) := hdiff_dq
      _ = 4 * K_smul * S_B * r₀⁻¹ ^ m * Real.exp (-κ * ‖z‖) * ε +
            (4 * K_smul * (Crc 1 * 8)) * r₀⁻¹ * L₂ * (ε * r₀) := by
          dsimp [L_rem]
          have hrpow : r₀⁻¹ ^ (m + 1) * (ε * r₀) = r₀⁻¹ ^ m * ε := by
            rw [pow_succ, mul_assoc,
              show r₀⁻¹ * (ε * r₀) = ε by
                rw [mul_comm ε r₀, ← mul_assoc, inv_mul_cancel₀ hz.ne', one_mul]]
          calc 2 * (2 * K_smul * (S_B * r₀⁻¹ ^ (m + 1) * Real.exp (-κ * ‖z‖) +
                  Crc 1 * 8 * r₀⁻¹ * L₂)) * (ε * r₀)
              = 4 * K_smul * S_B * (r₀⁻¹ ^ (m + 1) * (ε * r₀)) * Real.exp (-κ * ‖z‖) +
                  4 * K_smul * (Crc 1 * 8) * r₀⁻¹ * L₂ * (ε * r₀) := by ring
            _ = _ := by rw [hrpow]; ring
      _ ≤ 4 * K_smul * S_B * r₀⁻¹ ^ m * Real.exp (-κ * ‖z‖) * ε ^ (1 / 2 : ℝ) +
            (4 * K_smul * (Crc 1 * 8) + 1) * r₀⁻¹ * L₂ * (ε * r₀) := by
          have h1 : 4 * K_smul * S_B * r₀⁻¹ ^ m * Real.exp (-κ * ‖z‖) * ε ≤
              4 * K_smul * S_B * r₀⁻¹ ^ m * Real.exp (-κ * ‖z‖) * ε ^ (1 / 2 : ℝ) :=
            mul_le_mul_of_nonneg_left hε_le1 (by positivity)
          have h2 : (4 * K_smul * (Crc 1 * 8)) * r₀⁻¹ * L₂ * (ε * r₀) ≤
              (4 * K_smul * (Crc 1 * 8) + 1) * r₀⁻¹ * L₂ * (ε * r₀) := by
            gcongr; linarith
          exact add_le_add h1 h2

/-- Regularity, uniform difference-quotient bound, and Cauchy oscillation estimate for the
near-linear Yukawa term `T_lin` on `ball 0 (rDist R i z / 2048)`. -/
theorem near_lin_term_bounds {N M : ℕ} (R : Fin M → EuclideanSpace ℝ (Fin 3))
    (i : Fin N) {E κ C_kato : ℝ} (hκ : 0 < κ) (hCk : 0 ≤ C_kato)
    {ψ' : Config N → ℂ} (hcont : Continuous ψ')
    (hLip : ∀ x y, ‖x - y‖ ≤ 1 →
      ‖ψ' x - ψ' y‖ ≤ C_kato * Real.exp (-κ * ‖x‖) * ‖x - y‖)
    {m : ℕ} {B : ℕ → ℝ} (hIH : SingleParticleBound R i κ ψ' m B) :
    ∃ K_fderiv > 0, ∃ K_hold > 0, ∃ K_rem_lip > 0,
      ∀ {Λ : ℝ}, max (8 * κ + |E| + 1) 1 ≤ Λ → ∀ z : Config N, 0 < rDist R i z →
        let r₀ := rDist R i z
        let δ := r₀ / 128
        let lam := 128 * Λ / r₀
        let ρ := r₀ / 2048
        let g_lin : Config N → ℂ := fun y ↦ radialCutoff (16 * δ) (z - y) • (ψ' y - ψ' z)
        let T_lin : EuclideanSpace ℝ (Fin 3) → ℂ := fun u ↦
          ((lam ^ 2 + E : ℝ) : ℂ) *
            ∫ w, yukawaKernel lam w • g_lin (z - w + particleEmbed i u)
        ContDiffOn ℝ m T_lin (ball 0 ρ) ∧
        (∀ a : Fin 3, ∀ s : ℝ, s ≠ 0 → |s| < ρ →
          ‖s⁻¹ • (iteratedFDeriv ℝ m T_lin (s • EuclideanSpace.single a 1) -
              iteratedFDeriv ℝ m T_lin 0)‖ ≤
            K_fderiv * Λ * r₀⁻¹ ^ m * Real.exp (-κ * ‖z‖)) ∧
        (∀ {L₂ : ℝ}, 0 ≤ L₂ →
          (∀ w : Config N, ‖w‖ < 17 * δ → ∀ a : Fin 3, ∀ s : ℝ, |s| < ρ →
            ‖iteratedFDeriv ℝ m (fun v ↦ ψ' (z - w + particleEmbed i v))
                (s • EuclideanSpace.single a 1) -
              iteratedFDeriv ℝ m (fun v ↦ ψ' (z - w + particleEmbed i v)) 0‖ ≤
              L₂ * |s|) →
          ∀ {ε : ℝ}, 0 < ε → ε ≤ 1 / 4096 →
            ∀ (a : Fin 3) {s₁ s₂ : ℝ},
              s₁ ≠ 0 → s₂ ≠ 0 → |s₁| ≤ ε * r₀ → |s₂| ≤ ε * r₀ →
              ‖s₁⁻¹ • (iteratedFDeriv ℝ m T_lin (s₁ • EuclideanSpace.single a 1) -
                  iteratedFDeriv ℝ m T_lin 0) -
                s₂⁻¹ • (iteratedFDeriv ℝ m T_lin (s₂ • EuclideanSpace.single a 1) -
                  iteratedFDeriv ℝ m T_lin 0)‖ ≤
                (K_hold * Λ ^ (3 / 2 : ℝ) * r₀⁻¹ ^ m * Real.exp (-κ * ‖z‖)) *
                  ε ^ (1 / 2 : ℝ) +
                (if m = 0 then 0 else K_rem_lip * r₀⁻¹ * L₂ * (ε * r₀))) := by
  obtain ⟨C₁, hC₁_pos, hLead_fd⟩ :=
    near_lin_lead_norm_fderiv_le R i hκ hCk hcont hLip hIH
  obtain ⟨C_h, hCh_pos, hLead_hold⟩ :=
    near_lin_lead_fderiv_holder R i hκ hCk hcont hLip hIH
  obtain ⟨K_smul, hKsmul_nn, hSmul⟩ := smul_iteratedFDeriv_sub_lip m
  choose Crc hCrc_pos hCrc using
    fun j : ℕ ↦ exists_norm_iteratedFDeriv_radialCutoff_le (Config N) j
  let K_lead : ℝ := nearLinBndCoef C_kato κ B m m
  let S_A : ℝ := ∑ j ∈ Finset.Ico 1 (m + 2),
    Crc j * 8 ^ j * nearLinBndCoef C_kato κ B m (m + 1 - j)
  let S_B : ℝ := ∑ j ∈ Finset.Ico 2 (m + 3),
    Crc j * 8 ^ j * nearLinBndCoef C_kato κ B m (m + 2 - j)
  let K_fderiv : ℝ := 2 * C₁ * 128 * K_lead + 2 * K_smul * S_A + 1
  let K_hold : ℝ := 4 * C_h * (128 : ℝ) ^ (3 / 2 : ℝ) * K_lead + 4 * K_smul * S_B + 1
  let K_rem_lip : ℝ := 4 * K_smul * (Crc 1 * 8) + 1
  have hB_nn : ∀ k ≤ m, 0 ≤ B k := fun k hk ↦ (hIH.2 k hk).1.le
  have hKlead_nn : 0 ≤ K_lead := nearLinBndCoef_nonneg (κ := κ) hCk hB_nn m
  have hSA_nn : 0 ≤ S_A := Finset.sum_nonneg fun j _ ↦ by
    have := (hCrc_pos j).le
    have := nearLinBndCoef_nonneg (κ := κ) hCk hB_nn (m + 1 - j); positivity
  have hSB_nn : 0 ≤ S_B := Finset.sum_nonneg fun j _ ↦ by
    have := (hCrc_pos j).le
    have := nearLinBndCoef_nonneg (κ := κ) hCk hB_nn (m + 2 - j); positivity
  have hCrc1_pos : 0 < Crc 1 := hCrc_pos 1
  refine ⟨K_fderiv, by positivity, K_hold, by positivity, K_rem_lip, by positivity, ?_⟩
  intro Λ hΛ z hz
  dsimp only
  set r₀ := rDist R i z; set δ := r₀ / 128; set lam := 128 * Λ / r₀; set ρ := r₀ / 2048
  have hΛ1 : 1 ≤ Λ := le_trans (le_max_right _ _) hΛ
  have hΛ_ge : 8 * κ + |E| + 1 ≤ Λ := le_trans (le_max_left _ _) hΛ
  have hδ16 : 0 < 16 * δ := by positivity
  have hδ16_le : 16 * δ ≤ r₀ / 4 := by dsimp [δ]; linarith
  have hρ : 0 < ρ := by positivity
  have hδρ : 16 * δ + 2 * ρ ≤ r₀ / 4 := by dsimp [δ, ρ]; linarith
  have hlam : 0 < lam := by positivity
  have hlam_ge_Λ : Λ ≤ lam := by
    have hr₀1 : r₀ ≤ 1 := rDist_le_one R i z
    dsimp [lam]; rw [le_div_iff₀ hz]; nlinarith
  have hlamE_bd : ‖((lam ^ 2 + E : ℝ) : ℂ)‖ ≤ 2 * lam ^ 2 := by
    rw [Complex.norm_real, Real.norm_eq_abs]
    have h1 : 1 ≤ lam := hΛ1.trans hlam_ge_Λ
    have hE : |E| ≤ lam := by linarith [hΛ_ge, hlam_ge_Λ]
    exact (abs_add_le _ _).trans (by rw [abs_of_pos (sq_pos_of_pos hlam)]; nlinarith)
  have hInt_cd := near_lin_int_contDiffOn R i hκ hCk hcont hLip hIH hδ16 hρ hlam hz hδρ
  have hInt_eq :=
    near_lin_int_iteratedFDeriv_eq R i hκ hCk hcont hLip hIH hδ16 hρ hlam hz hδρ
  have hG_meas :=
    near_lin_int_aestronglyMeasurable R i hκ hCk hcont hLip hIH hδ16 hρ hlam hz hδρ
  obtain ⟨C_prod, _, hg_bd⟩ :=
    near_lin_g_iteratedFDeriv_le R i hκ hCk hLip hIH hδ16 hρ hz hδρ
  have hg_lead_meas := near_lin_gLead_aestronglyMeasurable R i hcont hIH z (16 * δ)
  have hg_lead_bd := near_lin_gLead_norm_le R i hκ hCk hLip hIH hz hδ16 hδ16_le
  have hLead_cd :=
    (near_lin_lead_contDiff R i hκ hCk hcont hLip hIH hz hδ16 hδ16_le hlam
      ((lam ^ 2 + E : ℝ) : ℂ)).contDiffOn (s := ball 0 ρ)
  have hLead_fderiv : ∀ u ∈ ball 0 ρ,
      ‖fderiv ℝ (fun v : EuclideanSpace ℝ (Fin 3) ↦
        mulComplexCLM m ((lam ^ 2 + E : ℝ) : ℂ) (yukawaConv lam (fun y : Config N ↦
          radialCutoff (16 * δ) (z - y) •
            ({x : Config N | 0 < rDist R i x}.indicator
              (singleDeriv (fun y ↦ ψ' y - ψ' z) i m) y))
          (z + particleEmbed i v))) u‖ ≤
        2 * C₁ * 128 * K_lead * Λ * r₀⁻¹ ^ m * Real.exp (-κ * ‖z‖) := fun u hu ↦ by
    have hfd := hLead_fd hz hδ16 hδ16_le hlam ((lam ^ 2 + E : ℝ) : ℂ) u
    have hsc : C₁ * (2 * lam ^ 2) * lam⁻¹ *
          (K_lead * r₀ * r₀⁻¹ ^ m * Real.exp (-κ * ‖z‖)) =
        2 * C₁ * 128 * K_lead * Λ * r₀⁻¹ ^ m * Real.exp (-κ * ‖z‖) := by
      have hlam_r0 : lam * r₀ = 128 * Λ := by
        dsimp [lam]; rw [div_mul_cancel₀ _ hz.ne']
      calc C₁ * (2 * lam ^ 2) * lam⁻¹ * (K_lead * r₀ * r₀⁻¹ ^ m * Real.exp (-κ * ‖z‖))
          = 2 * C₁ * K_lead * (lam * r₀) * (lam * lam⁻¹) * r₀⁻¹ ^ m * Real.exp (-κ * ‖z‖) := by
            ring
        _ = 2 * C₁ * K_lead * (128 * Λ) * 1 * r₀⁻¹ ^ m * Real.exp (-κ * ‖z‖) := by
            rw [hlam_r0, mul_inv_cancel₀ hlam.ne']
        _ = _ := by ring
    refine hfd.trans ?_
    refine le_trans ?_ hsc.le
    gcongr
  have hLead_mod : ∀ u ∈ ball 0 ρ,
      ‖fderiv ℝ (fun w : EuclideanSpace ℝ (Fin 3) ↦
        mulComplexCLM m ((lam ^ 2 + E : ℝ) : ℂ) (yukawaConv lam (fun y : Config N ↦
          radialCutoff (16 * δ) (z - y) •
            ({x : Config N | 0 < rDist R i x}.indicator
              (singleDeriv (fun y ↦ ψ' y - ψ' z) i m) y))
          (z + particleEmbed i w))) u -
        fderiv ℝ (fun w : EuclideanSpace ℝ (Fin 3) ↦
        mulComplexCLM m ((lam ^ 2 + E : ℝ) : ℂ) (yukawaConv lam (fun y : Config N ↦
          radialCutoff (16 * δ) (z - y) •
            ({x : Config N | 0 < rDist R i x}.indicator
              (singleDeriv (fun y ↦ ψ' y - ψ' z) i m) y))
          (z + particleEmbed i w))) 0‖ ≤
        2 * C_h * (128 : ℝ) ^ (3 / 2 : ℝ) * K_lead * Λ ^ (3 / 2 : ℝ) *
          r₀⁻¹ ^ (m + 1 / 2 : ℝ) * Real.exp (-κ * ‖z‖) * ‖u‖ ^ (1 / 2 : ℝ) := fun u _ ↦ by
    have hhd := by
      simpa only [sub_zero] using hLead_hold hz hδ16 hδ16_le hlam ((lam ^ 2 + E : ℝ) : ℂ) u 0
    have hlam32 : lam ^ (3 / 2 : ℝ) = (128 : ℝ) ^ (3 / 2 : ℝ) * Λ ^ (3 / 2 : ℝ) *
        r₀ ^ (-3 / 2 : ℝ) := by
      dsimp [lam]
      rw [div_eq_mul_inv, mul_rpow (by positivity) (by positivity),
        mul_rpow (by positivity) (by positivity), ← rpow_neg_one r₀, ← rpow_mul hz.le]
      norm_num
    have hlam2_neg : (lam ^ 2) * lam ^ (-1 / 2 : ℝ) = lam ^ (3 / 2 : ℝ) := by
      rw [← rpow_natCast lam 2, ← rpow_add hlam]
      norm_num
    have hr0_pow : r₀ ^ (-3 / 2 : ℝ) * r₀ * r₀⁻¹ ^ m = r₀⁻¹ ^ (m + 1 / 2 : ℝ) := by
      rw [← rpow_natCast (r₀⁻¹) m, ← rpow_neg_one r₀, ← rpow_mul hz.le, ← rpow_mul hz.le]
      nth_rw 2 [← rpow_one r₀]
      rw [← rpow_add hz, ← rpow_add hz]
      congr 1; ring
    have hsc : C_h * (2 * lam ^ 2) * lam ^ (-1 / 2 : ℝ) *
          (K_lead * r₀ * r₀⁻¹ ^ m * Real.exp (-κ * ‖z‖)) * ‖u‖ ^ (1 / 2 : ℝ) =
        2 * C_h * (128 : ℝ) ^ (3 / 2 : ℝ) * K_lead * Λ ^ (3 / 2 : ℝ) *
          r₀⁻¹ ^ (m + 1 / 2 : ℝ) * Real.exp (-κ * ‖z‖) * ‖u‖ ^ (1 / 2 : ℝ) := by
      calc C_h * (2 * lam ^ 2) * lam ^ (-1 / 2 : ℝ) *
            (K_lead * r₀ * r₀⁻¹ ^ m * Real.exp (-κ * ‖z‖)) * ‖u‖ ^ (1 / 2 : ℝ)
          = 2 * C_h * K_lead * (lam ^ 2 * lam ^ (-1 / 2 : ℝ)) * r₀ * r₀⁻¹ ^ m *
              Real.exp (-κ * ‖z‖) * ‖u‖ ^ (1 / 2 : ℝ) := by ring
        _ = 2 * C_h * K_lead * ((128 : ℝ) ^ (3 / 2 : ℝ) * Λ ^ (3 / 2 : ℝ) *
              r₀ ^ (-3 / 2 : ℝ)) * r₀ * r₀⁻¹ ^ m * Real.exp (-κ * ‖z‖) *
              ‖u‖ ^ (1 / 2 : ℝ) := by rw [hlam2_neg, hlam32]
        _ = 2 * C_h * (128 : ℝ) ^ (3 / 2 : ℝ) * K_lead * Λ ^ (3 / 2 : ℝ) *
              (r₀ ^ (-3 / 2 : ℝ) * r₀ * r₀⁻¹ ^ m) * Real.exp (-κ * ‖z‖) *
              ‖u‖ ^ (1 / 2 : ℝ) := by ring
        _ = _ := by rw [hr0_pow]
    refine hhd.trans (le_trans ?_ hsc.le)
    gcongr
  obtain ⟨hRem_cd, hRem_fderiv, hRem_osc⟩ :=
    near_lin_rem_prop R i hκ hCk hIH hKsmul_nn hCrc_pos hSA_nn hSB_nn hΛ1 hΛ_ge hz
      (near_lin_rem_R_smul_prop R i hκ hCk hLip hIH hSmul hCrc_pos hCrc hz)
      hInt_cd hInt_eq hG_meas hg_bd hg_lead_meas hg_lead_bd
  let F_m := ContinuousMultilinearMap ℝ (fun _ : Fin m ↦ EuclideanSpace ℝ (Fin 3)) ℂ
  let g_lead : Config N → F_m := fun y ↦
    radialCutoff (16 * δ) (z - y) •
      ({x : Config N | 0 < rDist R i x}.indicator (singleDeriv (fun y ↦ ψ' y - ψ' z) i m) y)
  let T_int : EuclideanSpace ℝ (Fin 3) → ℂ := fun u ↦
    ((lam ^ 2 + E : ℝ) : ℂ) * ∫ w, yukawaKernel lam w •
      (radialCutoff (16 * δ) (z - (z - w + particleEmbed i u)) •
        (ψ' (z - w + particleEmbed i u) - ψ' z))
  let Lead : EuclideanSpace ℝ (Fin 3) → F_m := fun u ↦
    mulComplexCLM m ((lam ^ 2 + E : ℝ) : ℂ) (yukawaConv lam g_lead (z + particleEmbed i u))
  refine ⟨contDiffOn_const.mul hInt_cd, fun a s hs0 hs ↦ ?_,
    fun {L₂} hL₂ hL₂_bd {ε} hε hε_le a {s₁ s₂} hs₁0 hs₂0 hs₁ hs₂ ↦ ?_⟩
  · have h1 := norm_diffQuot_le_of_fderiv_le hLead_cd hLead_fderiv a hs0 hs
    have h2 := norm_diffQuot_le_of_fderiv_le hRem_cd hRem_fderiv a hs0 hs
    have hsum : s⁻¹ • (iteratedFDeriv ℝ m T_int (s • EuclideanSpace.single a 1) -
          iteratedFDeriv ℝ m T_int 0) =
        s⁻¹ • (Lead (s • EuclideanSpace.single a 1) - Lead 0) +
        s⁻¹ • ((iteratedFDeriv ℝ m T_int (s • EuclideanSpace.single a 1) -
            Lead (s • EuclideanSpace.single a 1)) -
          (iteratedFDeriv ℝ m T_int 0 - Lead 0)) := by
      rw [← smul_add]; congr 1; abel
    rw [hsum]
    refine (norm_add_le _ _).trans ((add_le_add h1 h2).trans ?_)
    have h1L : 2 * K_smul * S_A ≤ (2 * K_smul * S_A) * Λ :=
      le_mul_of_one_le_right (by positivity) hΛ1
    have hpos : 0 ≤ r₀⁻¹ ^ m * Real.exp (-κ * ‖z‖) := by positivity
    dsimp [K_fderiv]; nlinarith
  · have h2er : 2 * (ε * r₀) ≤ ρ := by dsimp [ρ]; nlinarith [hz, hε_le]
    have hLead_osc := norm_diffQuot_sub_diffQuot_holder_le (by positivity : 0 < ε * r₀)
      (by positivity) (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (hLead_cd.mono (ball_subset_ball h2er))
      (fun u hu ↦ hLead_mod u (ball_subset_ball h2er hu)) a hs₁0 hs₂0 hs₁ hs₂
    have hLead_pow : (r₀⁻¹ ^ (m + 1 / 2 : ℝ)) * (ε * r₀) ^ (1 / 2 : ℝ) =
        r₀⁻¹ ^ m * ε ^ (1 / 2 : ℝ) := by
      rw [mul_rpow hε.le hz.le]
      have hr : r₀⁻¹ ^ (m + 1 / 2 : ℝ) * r₀ ^ (1 / 2 : ℝ) = r₀⁻¹ ^ m := by
        rw [← rpow_natCast (r₀⁻¹) m, ← rpow_neg_one r₀, ← rpow_mul hz.le,
          show (-1 : ℝ) * ((m : ℝ) + 1 / 2) = (-1 : ℝ) * m + -(1 / 2 : ℝ) by ring,
          rpow_add hz, mul_assoc, ← rpow_add hz, show -(1 / 2 : ℝ) + 1 / 2 = 0 by norm_num,
          rpow_zero, mul_one, rpow_mul hz.le, rpow_neg_one]
      calc (r₀⁻¹ ^ (m + 1 / 2 : ℝ)) * (ε ^ (1 / 2 : ℝ) * r₀ ^ (1 / 2 : ℝ))
          = (r₀⁻¹ ^ (m + 1 / 2 : ℝ) * r₀ ^ (1 / 2 : ℝ)) * ε ^ (1 / 2 : ℝ) := by ring
        _ = _ := by rw [hr]
    have hLead_osc' : ‖s₁⁻¹ • (Lead (s₁ • EuclideanSpace.single a 1) - Lead 0) -
          s₂⁻¹ • (Lead (s₂ • EuclideanSpace.single a 1) - Lead 0)‖ ≤
        4 * C_h * (128 : ℝ) ^ (3 / 2 : ℝ) * K_lead * Λ ^ (3 / 2 : ℝ) *
          r₀⁻¹ ^ m * Real.exp (-κ * ‖z‖) * ε ^ (1 / 2 : ℝ) := by
      refine hLead_osc.trans_eq ?_
      calc 2 * (2 * C_h * (128 : ℝ) ^ (3 / 2 : ℝ) * K_lead * Λ ^ (3 / 2 : ℝ) *
              r₀⁻¹ ^ (m + 1 / 2 : ℝ) * Real.exp (-κ * ‖z‖) *
                (ε * r₀) ^ (1 / 2 : ℝ))
          = 4 * C_h * (128 : ℝ) ^ (3 / 2 : ℝ) * K_lead * Λ ^ (3 / 2 : ℝ) *
              Real.exp (-κ * ‖z‖) *
              (r₀⁻¹ ^ (m + 1 / 2 : ℝ) * (ε * r₀) ^ (1 / 2 : ℝ)) := by ring
        _ = _ := by rw [hLead_pow]; ring
    have hR := hRem_osc hL₂ hL₂_bd hε hε_le a hs₁0 hs₂0 hs₁ hs₂
    have hsum : s₁⁻¹ • (iteratedFDeriv ℝ m T_int (s₁ • EuclideanSpace.single a 1) -
          iteratedFDeriv ℝ m T_int 0) -
        s₂⁻¹ • (iteratedFDeriv ℝ m T_int (s₂ • EuclideanSpace.single a 1) -
          iteratedFDeriv ℝ m T_int 0) =
      (s₁⁻¹ • (Lead (s₁ • EuclideanSpace.single a 1) - Lead 0) -
        s₂⁻¹ • (Lead (s₂ • EuclideanSpace.single a 1) - Lead 0)) +
      (s₁⁻¹ • ((iteratedFDeriv ℝ m T_int (s₁ • EuclideanSpace.single a 1) -
            Lead (s₁ • EuclideanSpace.single a 1)) -
          (iteratedFDeriv ℝ m T_int 0 - Lead 0)) -
        s₂⁻¹ • ((iteratedFDeriv ℝ m T_int (s₂ • EuclideanSpace.single a 1) -
            Lead (s₂ • EuclideanSpace.single a 1)) -
          (iteratedFDeriv ℝ m T_int 0 - Lead 0))) := by
      simp only [smul_sub]; abel
    rw [hsum]
    refine (norm_add_le _ _).trans ((add_le_add hLead_osc' hR).trans ?_)
    have hΛ32 : 1 ≤ Λ ^ (3 / 2 : ℝ) := Real.one_le_rpow hΛ1 (by positivity)
    have hpos : 0 ≤ r₀⁻¹ ^ m * Real.exp (-κ * ‖z‖) * ε ^ (1 / 2 : ℝ) := by positivity
    have hSB_le : 4 * K_smul * S_B ≤ 4 * K_smul * S_B * Λ ^ (3 / 2 : ℝ) :=
      le_mul_of_one_le_right (by positivity) hΛ32
    have hK_eq :
        K_hold * Λ ^ (3 / 2 : ℝ) * r₀⁻¹ ^ m * Real.exp (-κ * ‖z‖) *
            ε ^ (1 / 2 : ℝ) =
        (4 * C_h * (128 : ℝ) ^ (3 / 2 : ℝ) * K_lead + 4 * K_smul * S_B + 1) *
          (Λ ^ (3 / 2 : ℝ) *
            (r₀⁻¹ ^ m * Real.exp (-κ * ‖z‖) * ε ^ (1 / 2 : ℝ))) := by
      dsimp [K_hold]; ring
    nlinarith

end NearLinearEstimate

end CoulombEigenfunction

