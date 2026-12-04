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
# Near Single-Particle Potential Estimates

Under standard Lean axioms, establishes $C^m$ regularity, Yukawa-scale contraction bounds on
coordinate difference quotients, and Cauchy oscillation estimates for the localized near
single-particle Coulomb potential integral
$$
  T_{V_i}(u) = \int_{(\mathbb{R}^3)^N}
    K_{\lambda, \delta_{\mathrm{ker}}}^{\mathrm{near}}(w)\,
    \chi_{\delta_{\mathrm{cut}}}(z - y)\, V_i(y)\, \psi'(y)\, dw,
  \qquad y = z - w + e_i(u),
$$
for arbitrary positive kernel parameter $\lambda$, kernel cutoff $\delta_{\mathrm{ker}}$, integrand
cutoff $\delta_{\mathrm{cut}}$, and ball radius $\rho$ satisfying
$\delta_{\mathrm{ker}} + \rho \le \delta_{\mathrm{cut}} / 2$,
$\delta_{\mathrm{ker}} + \rho \le r_0 / 4$, and $\rho \le r_0 / 8$ where $r_0 = r_i(z) > 0$.
Splitting $D_u^m(V_i \psi')$ into the leading term $V_i D_u^m \psi'$ and the product
commutator remainder controlled via `smul_iteratedFDeriv_sub_lip` yields the dimensionless
$(r_0 \lambda)^{-2}$ scaling factor on the near single-particle contribution.

## Main declarations

* `near_Vi_term_bounds`: $C^m$ regularity, $(r_0 \lambda)^{-2}$ coordinate difference-quotient
  contraction, and Cauchy oscillation estimates for `T_Vi` at general positive scales
  `(lam δ_ker δ_cut ρ)`.

## References

* T. Kato, *On the eigenfunctions of many-particle systems in quantum mechanics*, Comm. Pure Appl.
  Math. **10** (1957), 151–177.
* M. Reed and B. Simon, *Methods of Modern Mathematical Physics*, Academic Press, New York, 1972.
* H. L. Cycon, R. G. Froese, W. Kirsch, and B. Simon, *Schrödinger Operators*, Springer-Verlag,
  Berlin, 1987.
* S. Fournais, M. Hoffmann-Ostenhof, T. Hoffmann-Ostenhof, and T. Ø. Sørensen, *Sharp Regularity
  Results for Coulombic Many-Electron Wave Functions*, Comm. Math. Phys. **255** (2005), 183–227.
-/

public section
noncomputable section

namespace PaperLib.Analysis.PDE.CoulombEigenfunction

open _root_.CoulombEigenfunction
open Filter InnerProductSpace MeasureTheory Metric Real Set Topology
open scoped ContDiff Convolution ENNReal NNReal RealInnerProductSpace

section NearPotentialEstimate

private noncomputable def nearViPotConst {N M : ℕ}
    (R : Fin M → EuclideanSpace ℝ (Fin 3)) (Z : Fin M → ℝ) (i : Fin N) (j : ℕ) : ℝ :=
  (exists_norm_iteratedFDeriv_particlePotential_le R Z i j).choose

private lemma nearViPotConst_pos {N M : ℕ}
    (R : Fin M → EuclideanSpace ℝ (Fin 3)) (Z : Fin M → ℝ) (i : Fin N) (j : ℕ) :
    0 < nearViPotConst R Z i j :=
  (exists_norm_iteratedFDeriv_particlePotential_le R Z i j).choose_spec.1

private lemma nearViPotConst_spec {N M : ℕ}
    (R : Fin M → EuclideanSpace ℝ (Fin 3)) (Z : Fin M → ℝ) (i : Fin N)
    (j : ℕ) (x : Config N) (u : EuclideanSpace ℝ (Fin 3))
    (hx : 0 < particleDist R i (x + particleEmbed i u)) :
    ContDiffAt ℝ j (fun v ↦ particlePotential R Z i (x + particleEmbed i v)) u ∧
      ‖iteratedFDeriv ℝ j
          (fun v ↦ particlePotential R Z i (x + particleEmbed i v)) u‖ ≤
        nearViPotConst R Z i j * (particleDist R i (x + particleEmbed i u))⁻¹ ^ (j + 1) :=
  (exists_norm_iteratedFDeriv_particlePotential_le R Z i j).choose_spec.2 x u hx

private noncomputable def nearViSmulConst (m : ℕ) : ℝ :=
  (smul_iteratedFDeriv_sub_lip m).choose

private lemma nearViSmulConst_nonneg (m : ℕ) : 0 ≤ nearViSmulConst m :=
  (smul_iteratedFDeriv_sub_lip m).choose_spec.1

private lemma nearViSmulConst_spec (m : ℕ) {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {ρ : ℝ} (hρ : 0 < ρ) {f₁ : EuclideanSpace ℝ (Fin 3) → ℝ} {f₂ : EuclideanSpace ℝ (Fin 3) → F}
    (hf₁ : ContDiffOn ℝ (m + 2) f₁ (ball 0 ρ)) (hf₂ : ContDiffOn ℝ m f₂ (ball 0 ρ))
    {A Bnd : ℕ → ℝ} (hA : ∀ a, 0 ≤ A a) (hB : ∀ b, 0 ≤ Bnd b)
    (hA_bd : ∀ a ≤ m + 2, ∀ u ∈ ball 0 ρ, ‖iteratedFDeriv ℝ a f₁ u‖ ≤ A a)
    (hB_bd : ∀ b ≤ m, ∀ u ∈ ball 0 ρ, ‖iteratedFDeriv ℝ b f₂ u‖ ≤ Bnd b) :
    let R : EuclideanSpace ℝ (Fin 3) →
        ContinuousMultilinearMap ℝ (fun _ : Fin m ↦ EuclideanSpace ℝ (Fin 3)) F :=
      fun u ↦ iteratedFDeriv ℝ m (fun y ↦ f₁ y • f₂ y) u - f₁ u • iteratedFDeriv ℝ m f₂ u
    (ContDiffOn ℝ 1 R (ball 0 ρ) ∧
      ∀ u ∈ ball 0 ρ,
        ‖fderiv ℝ R u‖ ≤
          nearViSmulConst m * ∑ j ∈ Finset.Ico 1 (m + 2), A j * Bnd (m + 1 - j)) ∧
    (∀ {v : EuclideanSpace ℝ (Fin 3)} {L₂ : ℝ}, 0 ≤ L₂ →
      (∀ s : ℝ, s • v ∈ ball 0 ρ →
        ‖iteratedFDeriv ℝ m f₂ (s • v) - iteratedFDeriv ℝ m f₂ 0‖ ≤ L₂ * |s|) →
      ∀ s : ℝ, s • v ∈ ball 0 ρ → ‖fderiv ℝ R (s • v) - fderiv ℝ R 0‖ ≤
        nearViSmulConst m * (‖v‖ * ∑ j ∈ Finset.Ico 2 (m + 3), A j * Bnd (m + 2 - j) +
          (if m = 0 then 0 else A 1 * L₂)) * |s|) :=
  (smul_iteratedFDeriv_sub_lip m).choose_spec.2 hρ hf₁ hf₂ hA hB hA_bd hB_bd

private def nearViBcoef (κ : ℝ) (B : ℕ → ℝ) (m k : ℕ) : ℝ :=
  if k ≤ m then B k * 2 ^ (k - 1) * Real.exp κ else 0

private lemma nearViBcoef_nonneg {N M : ℕ} {R : Fin M → EuclideanSpace ℝ (Fin 3)}
    {i : Fin N} {κ : ℝ} {ψ' : Config N → ℂ} {m : ℕ} {B : ℕ → ℝ}
    (hIH : SingleParticleBound R i κ ψ' m B) (k : ℕ) : 0 ≤ nearViBcoef κ B m k := by
  dsimp only [nearViBcoef]
  split_ifs with hkm
  · exact mul_nonneg (mul_nonneg (hIH.2 k hkm).1.le (by positivity)) (exp_pos _).le
  · exact le_rfl

private def nearViIntegrand {N M : ℕ} (R : Fin M → EuclideanSpace ℝ (Fin 3))
    (Z : Fin M → ℝ) (i : Fin N) (z : Config N) (δ_cut : ℝ) (ψ' : Config N → ℂ)
    (y : Config N) : ℂ :=
  radialCutoff δ_cut (z - y) • (((particlePotential R Z i y : ℝ) : ℂ) * ψ' y)

private def nearViKernelTerm {N M : ℕ} (R : Fin M → EuclideanSpace ℝ (Fin 3))
    (Z : Fin M → ℝ) (i : Fin N) (z : Config N) (lam δ_ker δ_cut : ℝ) (ψ' : Config N → ℂ)
    (w : Config N) (u : EuclideanSpace ℝ (Fin 3)) : ℂ :=
  nearYukawaKernel lam δ_ker w •
    nearViIntegrand R Z i z δ_cut ψ' (z - w + particleEmbed i u)

private def nearViTerm {N M : ℕ} (R : Fin M → EuclideanSpace ℝ (Fin 3))
    (Z : Fin M → ℝ) (i : Fin N) (z : Config N) (lam δ_ker δ_cut : ℝ) (ψ' : Config N → ℂ)
    (u : EuclideanSpace ℝ (Fin 3)) : ℂ :=
  ∫ w, nearViKernelTerm R Z i z lam δ_ker δ_cut ψ' w u

private lemma near_Vi_alg_one {F : Type*} [AddCommGroup F] [Module ℝ F]
    (s a₁ a₀ : ℝ) (d₁ d₀ r₁ r₀ : F) :
    s⁻¹ • ((a₁ • d₁ + r₁) - (a₀ • d₀ + r₀)) =
      (a₀ • (s⁻¹ • (d₁ - d₀)) + (s⁻¹ * (a₁ - a₀)) • d₁) +
        s⁻¹ • (r₁ - r₀) := by
  simp only [smul_add, smul_sub, sub_smul, smul_smul, mul_sub, mul_comm a₀]
  abel

private lemma near_Vi_alg_split {F : Type*} [AddCommGroup F] [Module ℝ F]
    (s₁ s₂ a₁ a₂ a₀ : ℝ) (d₁ d₂ d₀ r₁ r₂ r₀ : F) :
    s₁⁻¹ • ((a₁ • d₁ + r₁) - (a₀ • d₀ + r₀)) -
        s₂⁻¹ • ((a₂ • d₂ + r₂) - (a₀ • d₀ + r₀)) =
      a₀ • (s₁⁻¹ • (d₁ - d₀) - s₂⁻¹ • (d₂ - d₀)) +
        ((s₁⁻¹ * (a₁ - a₀) - s₂⁻¹ * (a₂ - a₀)) • d₁ +
          (s₂⁻¹ * (a₂ - a₀)) • (d₁ - d₂)) +
        (s₁⁻¹ • (r₁ - r₀) - s₂⁻¹ • (r₂ - r₀)) := by
  simp only [smul_add, smul_sub, sub_smul, smul_smul, mul_sub, mul_comm a₀]
  abel

private lemma near_Vi_rDist_shift_gt_half {N M : ℕ}
    (R : Fin M → EuclideanSpace ℝ (Fin 3)) (i : Fin N) {z w : Config N}
    {u : EuclideanSpace ℝ (Fin 3)} {r_w ρ : ℝ}
    (hgeom : r_w + ρ ≤ rDist R i z / 4) (hw : ‖w‖ < r_w) (hu : u ∈ ball 0 ρ) :
    rDist R i z / 2 < rDist R i (z - w + particleEmbed i u) ∧
      rDist R i z / 2 < rDist R i (z - w) ∧
      ‖z - (z - w + particleEmbed i u)‖ < r_w + ρ := by
  have hu_n : ‖particleEmbed i u‖ < ρ := by
    rw [norm_particleEmbed]; exact mem_ball_zero_iff.mp hu
  have hdiff : ‖z - (z - w + particleEmbed i u)‖ < r_w + ρ := by
    rw [show z - (z - w + particleEmbed i u) = w - particleEmbed i u by abel]
    exact (norm_sub_le _ _).trans_lt (add_lt_add hw hu_n)
  have hρ_nn : 0 ≤ ρ := (norm_nonneg (particleEmbed i u)).trans_lt hu_n |>.le
  have hr_zw : rDist R i z / 2 < rDist R i (z - w) := by
    have hlip := abs_rDist_sub_le R i z (z - w)
    rw [sub_sub_cancel] at hlip
    linarith [(abs_sub_le_iff.mp hlip).1, hw, hgeom, hρ_nn]
  have hr_zwu : rDist R i z / 2 < rDist R i (z - w + particleEmbed i u) := by
    have hlip := abs_rDist_sub_le R i z (z - w + particleEmbed i u)
    linarith [(abs_sub_le_iff.mp hlip).1, hdiff, hgeom]
  exact ⟨hr_zwu, hr_zw, hdiff⟩

private lemma near_Vi_psi_shift_bd {N M : ℕ} (R : Fin M → EuclideanSpace ℝ (Fin 3))
    (i : Fin N) {κ : ℝ} (hκ : 0 < κ) {ψ' : Config N → ℂ} {m : ℕ} {B : ℕ → ℝ}
    (hIH : SingleParticleBound R i κ ψ' m B) {z w : Config N}
    (hz : 0 < rDist R i z) {r_w ρ : ℝ} (hρ : 0 < ρ)
    (hgeom : r_w + ρ ≤ rDist R i z / 4) (hρ_le : ρ ≤ rDist R i z / 8) (hw : ‖w‖ < r_w) :
    let r₀ := rDist R i z
    ContDiffOn ℝ m (fun u ↦ ψ' (z - w + particleEmbed i u)) (ball 0 ρ) ∧
    ∀ k ≤ m, ∀ u ∈ ball 0 ρ,
      ‖iteratedFDeriv ℝ k (fun v ↦ ψ' (z - w + particleEmbed i v)) u‖ ≤
        nearViBcoef κ B m k * r₀⁻¹ ^ (k - 1) * Real.exp (-κ * ‖z‖) := by
  extract_lets r₀
  have hgeom0 := near_Vi_rDist_shift_gt_half R i hgeom hw (mem_ball_self hρ)
  have hrzw : 0 < rDist R i (z - w) := lt_trans (by positivity) hgeom0.2.1
  have hball_sub : ball (0 : EuclideanSpace ℝ (Fin 3)) ρ ⊆ ball 0 (rDist R i (z - w) / 4) := by
    intro v hv; rw [mem_ball_zero_iff] at hv ⊢; linarith [hgeom0.2.1, hρ_le]
  refine ⟨(hIH.1 (z - w) hrzw).mono hball_sub, fun k hk u hu ↦ ?_⟩
  have hgeom_u := near_Vi_rDist_shift_gt_half R i hgeom hw hu
  have hsd := (hIH.2 k hk).2 (z - w + particleEmbed i u) (lt_trans (by positivity) hgeom_u.1)
  have hBk_nn : 0 ≤ B k := (hIH.2 k hk).1.le
  rw [singleDeriv_add_particleEmbed] at hsd
  have hinv_le :
      (rDist R i (z - w + particleEmbed i u))⁻¹ ^ (k - 1) ≤
        2 ^ (k - 1) * r₀⁻¹ ^ (k - 1) := by
    rw [← mul_pow]; refine pow_le_pow_left₀ (inv_nonneg.mpr (rDist_nonneg R i _)) ?_ (k - 1)
    rw [show (2 : ℝ) * r₀⁻¹ = (r₀ / 2)⁻¹ by rw [inv_div]; ring]
    exact inv_anti₀ (by positivity) hgeom_u.1.le
  have hexp_le :
      Real.exp (-κ * ‖z - w + particleEmbed i u‖) ≤
        Real.exp κ * Real.exp (-κ * ‖z‖) := by
    have htri : Real.exp (-κ * ‖z - w + particleEmbed i u‖) ≤
        Real.exp (-κ * ‖z‖) * Real.exp (κ * ‖z - (z - w + particleEmbed i u)‖) := by
      rw [← Real.exp_add]; refine Real.exp_le_exp.mpr ?_
      have := norm_add_le (z - (z - w + particleEmbed i u)) (z - w + particleEmbed i u)
      rw [sub_add_cancel] at this; nlinarith [hκ.le]
    have hdist1 : ‖z - (z - w + particleEmbed i u)‖ ≤ 1 :=
      hgeom_u.2.2.le.trans (hgeom.trans (by linarith [rDist_le_one R i z]))
    have hexp1 : Real.exp (κ * ‖z - (z - w + particleEmbed i u)‖) ≤ Real.exp κ :=
      Real.exp_le_exp.mpr (by nlinarith [hκ.le])
    calc Real.exp (-κ * ‖z - w + particleEmbed i u‖)
        ≤ Real.exp (-κ * ‖z‖) * Real.exp (κ * ‖z - (z - w + particleEmbed i u)‖) := htri
      _ ≤ Real.exp (-κ * ‖z‖) * Real.exp κ :=
          mul_le_mul_of_nonneg_left hexp1 (Real.exp_pos _).le
      _ = Real.exp κ * Real.exp (-κ * ‖z‖) := by ring
  calc ‖iteratedFDeriv ℝ k (fun v ↦ ψ' (z - w + particleEmbed i v)) u‖
      ≤ B k * (rDist R i (z - w + particleEmbed i u))⁻¹ ^ (k - 1) *
          Real.exp (-κ * ‖z - w + particleEmbed i u‖) := hsd
    _ ≤ B k * (2 ^ (k - 1) * r₀⁻¹ ^ (k - 1)) * (Real.exp κ * Real.exp (-κ * ‖z‖)) := by
        gcongr
    _ = nearViBcoef κ B m k * r₀⁻¹ ^ (k - 1) * Real.exp (-κ * ‖z‖) := by
        simp only [nearViBcoef, hk, ↓reduceIte]; ring

private lemma near_Vi_phi1_cd_bd {N M : ℕ} (R : Fin M → EuclideanSpace ℝ (Fin 3))
    (Z : Fin M → ℝ) (i : Fin N) (m : ℕ) {z w : Config N} (hz : 0 < rDist R i z)
    {r_w ρ : ℝ} (hgeom : r_w + ρ ≤ rDist R i z / 4) (hw : ‖w‖ < r_w) :
    let r₀ := rDist R i z
    ContDiffOn ℝ (m + 2) (fun v ↦ particlePotential R Z i (z - w + particleEmbed i v))
        (ball 0 ρ) ∧
      ∀ j ≤ m + 2, ∀ v ∈ ball 0 ρ,
        ‖iteratedFDeriv ℝ j
            (fun v ↦ particlePotential R Z i (z - w + particleEmbed i v)) v‖ ≤
          nearViPotConst R Z i j * 2 ^ (j + 1) * r₀⁻¹ ^ (j + 1) := by
  extract_lets r₀
  have hpt : ∀ (j : ℕ), ∀ v ∈ ball 0 ρ,
      ContDiffAt ℝ (j : ℕ)
        (fun v' ↦ particlePotential R Z i (z - w + particleEmbed i v')) v ∧
      ‖iteratedFDeriv ℝ j
          (fun v' ↦ particlePotential R Z i (z - w + particleEmbed i v')) v‖ ≤
        nearViPotConst R Z i j * 2 ^ (j + 1) * r₀⁻¹ ^ (j + 1) := fun j v hv ↦ by
    have hgeom_v := near_Vi_rDist_shift_gt_half R i hgeom hw hv
    have hp_gt : r₀ / 2 < particleDist R i (z - w + particleEmbed i v) :=
      lt_of_lt_of_le hgeom_v.1 (rDist_le_particleDist R i _)
    have hp_pos : 0 < particleDist R i ((z - w) + particleEmbed i v) :=
      lt_trans (by positivity) hp_gt
    obtain ⟨hcd_at, hbd_at⟩ := nearViPotConst_spec R Z i j (z - w) v hp_pos
    refine ⟨hcd_at, hbd_at.trans ?_⟩
    have hinv : (particleDist R i (z - w + particleEmbed i v))⁻¹ ^ (j + 1) ≤
        (2 * r₀⁻¹) ^ (j + 1) := by
      refine pow_le_pow_left₀ (by positivity) ?_ (j + 1)
      rw [show (2 : ℝ) * r₀⁻¹ = (r₀ / 2)⁻¹ by rw [inv_div]; ring]
      exact inv_anti₀ (by positivity) hp_gt.le
    calc nearViPotConst R Z i j * (particleDist R i (z - w + particleEmbed i v))⁻¹ ^ (j + 1)
        ≤ nearViPotConst R Z i j * (2 * r₀⁻¹) ^ (j + 1) :=
          mul_le_mul_of_nonneg_left hinv (nearViPotConst_pos R Z i j).le
      _ = nearViPotConst R Z i j * 2 ^ (j + 1) * r₀⁻¹ ^ (j + 1) := by rw [mul_pow]; ring
  exact ⟨fun v hv ↦ (hpt (m + 2) v hv).1.contDiffWithinAt, fun j _ v hv ↦ (hpt j v hv).2⟩

private lemma near_Vi_phi1_dq_bd {N M : ℕ} (R : Fin M → EuclideanSpace ℝ (Fin 3))
    (Z : Fin M → ℝ) (i : Fin N) (m : ℕ) {z w : Config N} (hz : 0 < rDist R i z)
    {r_w ρ : ℝ} (hgeom : r_w + ρ ≤ rDist R i z / 4) (hw : ‖w‖ < r_w)
    (a : Fin 3) {s : ℝ} (hs0 : s ≠ 0) (hs : |s| < ρ) :
    let φ₁ : EuclideanSpace ℝ (Fin 3) → ℝ :=
      fun v ↦ particlePotential R Z i (z - w + particleEmbed i v)
    |s⁻¹ * (φ₁ (s • EuclideanSpace.single a 1) - φ₁ 0)| ≤
      nearViPotConst R Z i 1 * 4 * (rDist R i z)⁻¹ ^ 2 := by
  extract_lets φ₁
  have hcd := near_Vi_phi1_cd_bd R Z i m hz hgeom hw
  have h1 := norm_diffQuot_le_of_fderiv_le
    (hcd.1.of_le (by exact_mod_cast (by omega : 1 ≤ m + 2)))
    (fun u hu ↦ by rw [← norm_iteratedFDeriv_one]; simpa using hcd.2 1 (by omega) u hu)
    a hs0 hs
  simpa [φ₁, Real.norm_eq_abs, smul_eq_mul, show (2 : ℝ) ^ 2 = 4 by norm_num] using h1

private lemma near_Vi_int_cd {N M : ℕ} (R : Fin M → EuclideanSpace ℝ (Fin 3))
    (Z : Fin M → ℝ) (i : Fin N) {κ : ℝ} (hκ : 0 < κ)
    {ψ' : Config N → ℂ} (hcont : Continuous ψ')
    {m : ℕ} {B : ℕ → ℝ} (hIH : SingleParticleBound R i κ ψ' m B)
    {z : Config N} (hz : 0 < rDist R i z) {lam δ_ker δ_cut ρ : ℝ}
    (hlam : 0 < lam) (hδ_ker : 0 < δ_ker) (hδ_cut : 0 < δ_cut) (hρ : 0 < ρ)
    (hcut : δ_ker + ρ ≤ δ_cut / 2)
    (hgeom : δ_ker + ρ ≤ rDist R i z / 4) (hρ_le : ρ ≤ rDist R i z / 8) :
    let T_Vi := nearViTerm R Z i z lam δ_ker δ_cut ψ'
    let G_Vi := nearViKernelTerm R Z i z lam δ_ker δ_cut ψ'
    let φ₁ : Config N → EuclideanSpace ℝ (Fin 3) → ℝ := fun w v ↦
      particlePotential R Z i (z - w + particleEmbed i v)
    let φ₂ : Config N → EuclideanSpace ℝ (Fin 3) → ℂ := fun w v ↦
      ψ' (z - w + particleEmbed i v)
    Integrable (nearYukawaKernel lam δ_ker) (volume : Measure (Config N)) ∧
      (∫ w : Config N, nearYukawaKernel lam δ_ker w) ≤ lam⁻¹ ^ 2 ∧
      ContDiffOn ℝ m T_Vi (ball 0 ρ) ∧
      (∀ u ∈ ball 0 ρ, iteratedFDeriv ℝ m T_Vi u - iteratedFDeriv ℝ m T_Vi 0 =
        ∫ w, iteratedFDeriv ℝ m (G_Vi w) u - iteratedFDeriv ℝ m (G_Vi w) 0) ∧
      (∀ u ∈ ball 0 ρ, Integrable (fun w ↦ iteratedFDeriv ℝ m (G_Vi w) u) volume) ∧
      (∀ w : Config N, ‖w‖ < δ_ker → ∀ {u : EuclideanSpace ℝ (Fin 3)},
        u ∈ ball 0 ρ →
        iteratedFDeriv ℝ m (G_Vi w) u =
          nearYukawaKernel lam δ_ker w •
            (φ₁ w u • iteratedFDeriv ℝ m (φ₂ w) u +
              (iteratedFDeriv ℝ m (fun v ↦ φ₁ w v • φ₂ w v) u -
                φ₁ w u • iteratedFDeriv ℝ m (φ₂ w) u))) ∧
      (∀ w : Config N, δ_ker ≤ ‖w‖ → ∀ v ∈ ball 0 ρ,
        iteratedFDeriv ℝ m (G_Vi w) v = 0) := by
  extract_lets T_Vi G_Vi φ₁ φ₂
  set r₀ := rDist R i z
  have hnear_meas : AEStronglyMeasurable (fun w : Config N ↦ nearYukawaKernel lam δ_ker w)
      volume := by
    simp_rw [nearYukawaKernel_def]
    exact (contDiff_radialCutoff δ_ker).continuous.aestronglyMeasurable.mul
      (integrable_yukawaKernel (E := Config N) hlam).aestronglyMeasurable
  have hnear_int : Integrable (nearYukawaKernel lam δ_ker) volume :=
    (integrable_yukawaKernel (E := Config N) hlam).mono' hnear_meas
      (ae_of_all _ fun w ↦ by
        rw [Real.norm_of_nonneg (nearYukawaKernel_nonneg _ _ _)]
        exact nearYukawaKernel_le_yukawaKernel _ _ _)
  have hnear_integral_le : (∫ w : Config N, nearYukawaKernel lam δ_ker w) ≤ lam⁻¹ ^ 2 := by
    have hle := integral_mono hnear_int (integrable_yukawaKernel (E := Config N) hlam)
      (nearYukawaKernel_le_yukawaKernel lam δ_ker)
    rw [integral_yukawaKernel hlam] at hle
    exact hle.trans_eq (by ring)
  have hcutoff_one : ∀ w : Config N, ‖w‖ < δ_ker → ∀ v ∈ ball 0 ρ,
      radialCutoff δ_cut (z - (z - w + particleEmbed i v)) = 1 := fun w hw v hv ↦ by
    have hv_n : ‖particleEmbed i v‖ < ρ := by
      rw [norm_particleEmbed]; exact mem_ball_zero_iff.mp hv
    have hnorm : ‖z - (z - w + particleEmbed i v)‖ ≤ δ_cut / 2 := by
      rw [show z - (z - w + particleEmbed i v) = w - particleEmbed i v by abel]
      exact (norm_sub_le w (particleEmbed i v)).trans (by linarith [hw, hv_n, hcut])
    exact radialCutoff_eq_one_of_norm_le hδ_cut hnorm
  have hφ₁_cd_bd : ∀ w : Config N, ‖w‖ < δ_ker →
      ContDiffOn ℝ (m + 2) (φ₁ w) (ball 0 ρ) ∧
      ∀ j ≤ m + 2, ∀ v ∈ ball 0 ρ,
        ‖iteratedFDeriv ℝ j (φ₁ w) v‖ ≤ nearViPotConst R Z i j * 2 ^ (j + 1) * r₀⁻¹ ^ (j + 1) :=
    fun w hw ↦ near_Vi_phi1_cd_bd R Z i m hz hgeom hw
  have hφ₂_cd_bd : ∀ w : Config N, ‖w‖ < δ_ker →
      ContDiffOn ℝ m (φ₂ w) (ball 0 ρ) ∧
      ∀ k ≤ m, ∀ u ∈ ball 0 ρ,
        ‖iteratedFDeriv ℝ k (φ₂ w) u‖ ≤
          nearViBcoef κ B m k * r₀⁻¹ ^ (k - 1) * Real.exp (-κ * ‖z‖) :=
    fun w hw ↦ near_Vi_psi_shift_bd R i hκ hIH hz hρ hgeom hρ_le hw
  have hG_eq : ∀ w, ‖w‖ < δ_ker →
      EqOn (G_Vi w) (fun u ↦ nearYukawaKernel lam δ_ker w • (φ₁ w u • φ₂ w u))
        (ball 0 ρ) := fun w hw u hu ↦ by
    dsimp [G_Vi, nearViKernelTerm, nearViIntegrand, φ₁, φ₂]
    rw [hcutoff_one w hw u hu]; simp
  have hG_cd : ∀ w, ContDiffOn ℝ m (G_Vi w) (ball 0 ρ) := fun w ↦ by
    by_cases hw : ‖w‖ < δ_ker
    · exact ((((hφ₁_cd_bd w hw).1.of_le (by exact_mod_cast Nat.le_add_right m 2)).smul
        (hφ₂_cd_bd w hw).1).const_smul (nearYukawaKernel lam δ_ker w)).congr
          (fun u hu ↦ hG_eq w hw hu)
    · push Not at hw
      exact (contDiffOn_const (c := (0 : ℂ))).congr fun u _ ↦ by
        simp [G_Vi, nearViKernelTerm, nearYukawaKernel_eq_zero_of_norm_ge hδ_ker hw]
  have hG_meas0 : ∀ u ∈ ball 0 ρ, AEStronglyMeasurable (fun w ↦ G_Vi w u) volume :=
    fun u _ ↦ by
      have hrc_meas : AEStronglyMeasurable
          (fun w : Config N ↦ radialCutoff δ_cut (z - (z - w + particleEmbed i u))) volume :=
        ((contDiff_radialCutoff δ_cut).continuous.comp
          (continuous_const.sub ((continuous_const.sub continuous_id).add
            continuous_const))).aestronglyMeasurable
      have hV_real : AEStronglyMeasurable
          (fun w : Config N ↦ particlePotential R Z i (z - w + particleEmbed i u)) volume :=
        ((particlePotential_measurable R Z i).aestronglyMeasurable.comp_quasiMeasurePreserving
          (quasiMeasurePreserving_sub_left_of_right_invariant volume (z + particleEmbed i u))).congr
          (ae_of_all _ fun w ↦ by
            change particlePotential R Z i ((z + particleEmbed i u) - w) =
              particlePotential R Z i (z - w + particleEmbed i u)
            exact congr_arg (particlePotential R Z i) (by abel))
      have hV_meas : AEStronglyMeasurable
          (fun w : Config N ↦
            (particlePotential R Z i (z - w + particleEmbed i u) : ℂ)) volume :=
        Complex.continuous_ofReal.comp_aestronglyMeasurable hV_real
      have hψ_meas : AEStronglyMeasurable
          (fun w : Config N ↦ ψ' (z - w + particleEmbed i u)) volume :=
        (hcont.comp ((continuous_const.sub continuous_id).add
          continuous_const)).aestronglyMeasurable
      dsimp only [G_Vi, nearViKernelTerm, nearViIntegrand]
      exact hnear_meas.smul (hrc_meas.smul (hV_meas.mul hψ_meas))
  have hG_meas := aestronglyMeasurable_iteratedFDeriv_of_contDiffOn hG_cd hG_meas0
  let C_prod : ℕ → ℝ := fun k ↦
    ∑ j ∈ Finset.range (k + 1),
      (Nat.choose k j : ℝ) * (nearViPotConst R Z i j * 2 ^ (j + 1) * r₀⁻¹ ^ (j + 1)) *
        (nearViBcoef κ B m (k - j) * r₀⁻¹ ^ (k - j - 1) * Real.exp (-κ * ‖z‖))
  have hC_prod_nn : ∀ k, 0 ≤ C_prod k := fun k ↦ Finset.sum_nonneg fun j _ ↦ by
    have := nearViBcoef_nonneg hIH (k - j); have := (nearViPotConst_pos R Z i j).le; positivity
  let B_Vi : ℕ → Config N → ℝ := fun k w ↦ nearYukawaKernel lam δ_ker w * C_prod k
  have hB_int : ∀ k ≤ m, Integrable (B_Vi k) volume := fun k _ ↦ hnear_int.mul_const _
  have hG_bd : ∀ k ≤ m, ∀ᵐ w, ∀ u ∈ ball 0 ρ,
      ‖iteratedFDeriv ℝ k (G_Vi w) u‖ ≤ B_Vi k w :=
    fun k hk ↦ ae_of_all _ fun w u hu ↦ by
      by_cases hw : ‖w‖ < δ_ker
      · have heq_k : iteratedFDeriv ℝ k (G_Vi w) u =
            nearYukawaKernel lam δ_ker w •
              iteratedFDeriv ℝ k (fun v ↦ φ₁ w v • φ₂ w v) u := by
          have hcd_prod : ContDiffAt ℝ k (fun v ↦ φ₁ w v • φ₂ w v) u :=
            (((hφ₁_cd_bd w hw).1.of_le (by exact_mod_cast Nat.le_add_right m 2)).smul
              (hφ₂_cd_bd w hw).1).contDiffAt (isOpen_ball.mem_nhds hu) |>.of_le
                (by exact_mod_cast hk)
          have hev : EventuallyEq (𝓝 u) (G_Vi w)
              (fun v ↦ nearYukawaKernel lam δ_ker w • (φ₁ w v • φ₂ w v)) :=
            Filter.eventuallyEq_of_mem (isOpen_ball.mem_nhds hu) fun v hv ↦ hG_eq w hw hv
          rw [(hev.iteratedFDeriv ℝ k).eq_of_nhds,
            iteratedFDeriv_const_smul_apply' (R := ℝ) hcd_prod]
        rw [heq_k, norm_smul, Real.norm_of_nonneg (nearYukawaKernel_nonneg _ _ _)]
        refine mul_le_mul_of_nonneg_left ?_ (nearYukawaKernel_nonneg _ _ _)
        have hcd1_fn : ContDiffAt ℝ k (φ₁ w) u :=
          ((hφ₁_cd_bd w hw).1.contDiffAt (isOpen_ball.mem_nhds hu)).of_le
            (by exact_mod_cast (by omega : k ≤ m + 2))
        have hcd2_fn : ContDiffAt ℝ k (φ₂ w) u :=
          ((hφ₂_cd_bd w hw).1.contDiffAt (isOpen_ball.mem_nhds hu)).of_le (by exact_mod_cast hk)
        have hcd_smul : ContDiffAt ℝ k (fun v ↦ φ₁ w v • φ₂ w v) u :=
          hcd1_fn.smul hcd2_fn
        rw [← iteratedFDerivWithin_eq_iteratedFDeriv isOpen_ball.uniqueDiffOn hcd_smul hu]
        refine (norm_iteratedFDerivWithin_smul_le
          ((hφ₁_cd_bd w hw).1.of_le (by exact_mod_cast (by omega : k ≤ m + 2)))
          ((hφ₂_cd_bd w hw).1.of_le (by exact_mod_cast hk))
          isOpen_ball.uniqueDiffOn hu le_rfl).trans ?_
        refine Finset.sum_le_sum fun j hj ↦ ?_
        have hj_le : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        rw [iteratedFDerivWithin_eq_iteratedFDeriv isOpen_ball.uniqueDiffOn
            (hcd1_fn.of_le (by exact_mod_cast hj_le)) hu,
          iteratedFDerivWithin_eq_iteratedFDeriv isOpen_ball.uniqueDiffOn
            (hcd2_fn.of_le (by exact_mod_cast (Nat.sub_le k j))) hu]
        have h1 := (hφ₁_cd_bd w hw).2 j (by omega) u hu
        have h2 := (hφ₂_cd_bd w hw).2 (k - j) (by omega) u hu
        have := nearViBcoef_nonneg hIH (k - j); have := (nearViPotConst_pos R Z i j).le
        gcongr
      · push Not at hw
        have hzero : EventuallyEq (𝓝 u) (G_Vi w) 0 :=
          Filter.eventuallyEq_of_mem (isOpen_ball.mem_nhds hu) fun v _ ↦ by
            simp [G_Vi, nearViKernelTerm, nearYukawaKernel_eq_zero_of_norm_ge hδ_ker hw]
        rw [(hzero.iteratedFDeriv ℝ k).eq_of_nhds, iteratedFDeriv_zero, Pi.zero_apply, norm_zero]
        exact mul_nonneg (nearYukawaKernel_nonneg _ _ _) (hC_prod_nn k)
  obtain ⟨hInt_cd, hInt_eq⟩ :=
    contDiffOn_integral_of_dominated_iteratedFDeriv m hG_cd hG_meas hB_int hG_bd
  have hG_int :
      ∀ u ∈ ball 0 ρ, Integrable (fun w ↦ iteratedFDeriv ℝ m (G_Vi w) u) volume :=
    fun u hu ↦ (hB_int m le_rfl).mono' (hG_meas m le_rfl u hu)
      ((hG_bd m le_rfl).mono fun w hw ↦ hw u hu)
  have hInt_diff_eq : ∀ u ∈ ball 0 ρ,
      iteratedFDeriv ℝ m T_Vi u - iteratedFDeriv ℝ m T_Vi 0 =
        ∫ w, iteratedFDeriv ℝ m (G_Vi w) u - iteratedFDeriv ℝ m (G_Vi w) 0 := fun u hu ↦ by
    have h0 : (0 : EuclideanSpace ℝ (Fin 3)) ∈ ball 0 ρ := mem_ball_self hρ
    change iteratedFDeriv ℝ m (fun y ↦ ∫ w, G_Vi w y) u -
        iteratedFDeriv ℝ m (fun y ↦ ∫ w, G_Vi w y) 0 = _
    rw [hInt_eq m le_rfl u hu, hInt_eq m le_rfl 0 h0]
    exact (integral_sub (hG_int u hu) (hG_int 0 h0)).symm
  have hG_m_eq : ∀ w : Config N, ‖w‖ < δ_ker → ∀ {u : EuclideanSpace ℝ (Fin 3)},
      u ∈ ball 0 ρ →
      iteratedFDeriv ℝ m (G_Vi w) u =
        nearYukawaKernel lam δ_ker w •
          (φ₁ w u • iteratedFDeriv ℝ m (φ₂ w) u +
            (iteratedFDeriv ℝ m (fun v ↦ φ₁ w v • φ₂ w v) u -
              φ₁ w u • iteratedFDeriv ℝ m (φ₂ w) u)) := fun w hw {u} hu ↦ by
    have hev : EventuallyEq (𝓝 u) (G_Vi w)
        (fun v ↦ nearYukawaKernel lam δ_ker w • (φ₁ w v • φ₂ w v)) :=
      Filter.eventuallyEq_of_mem (isOpen_ball.mem_nhds hu) fun v hv ↦ hG_eq w hw hv
    have hcd_prod : ContDiffAt ℝ m (fun v ↦ φ₁ w v • φ₂ w v) u :=
      (((hφ₁_cd_bd w hw).1.of_le (by exact_mod_cast Nat.le_add_right m 2)).smul
        (hφ₂_cd_bd w hw).1).contDiffAt (isOpen_ball.mem_nhds hu)
    rw [(hev.iteratedFDeriv ℝ m).eq_of_nhds,
      iteratedFDeriv_const_smul_apply' (R := ℝ) hcd_prod]
    congr 1; abel
  have hG_zero : ∀ w : Config N, δ_ker ≤ ‖w‖ → ∀ v ∈ ball 0 ρ,
      iteratedFDeriv ℝ m (G_Vi w) v = 0 := fun w hw v hv ↦ by
    have hev : EventuallyEq (𝓝 v) (G_Vi w) 0 :=
      Filter.eventuallyEq_of_mem (isOpen_ball.mem_nhds hv) fun v' _ ↦ by
        simp [G_Vi, nearViKernelTerm, nearYukawaKernel_eq_zero_of_norm_ge hδ_ker hw]
    rw [(hev.iteratedFDeriv ℝ m).eq_of_nhds, iteratedFDeriv_zero, Pi.zero_apply]
  exact ⟨hnear_int, hnear_integral_le, hInt_cd, hInt_diff_eq, hG_int, hG_m_eq, hG_zero⟩

private lemma near_Vi_R_prop {N M : ℕ} (R : Fin M → EuclideanSpace ℝ (Fin 3))
    (Z : Fin M → ℝ) (i : Fin N) {κ : ℝ} (hκ : 0 < κ) {ψ' : Config N → ℂ}
    {m : ℕ} {B : ℕ → ℝ} (hIH : SingleParticleBound R i κ ψ' m B)
    {z : Config N} (hz : 0 < rDist R i z)
    {r_w ρ' : ℝ} (hρ'_pos : 0 < ρ')
    (hgeom : r_w + ρ' ≤ rDist R i z / 4) (hρ'_le : ρ' ≤ rDist R i z / 8)
    (w : Config N) (hw : ‖w‖ < r_w) :
    let r₀ := rDist R i z
    let S_A := ∑ j ∈ Finset.Ico 1 (m + 2),
      nearViPotConst R Z i j * 2 ^ (j + 1) * nearViBcoef κ B m (m + 1 - j)
    let S_B := ∑ j ∈ Finset.Ico 2 (m + 3),
      nearViPotConst R Z i j * 2 ^ (j + 1) * nearViBcoef κ B m (m + 2 - j)
    let φ₁ : EuclideanSpace ℝ (Fin 3) → ℝ :=
      fun v ↦ particlePotential R Z i (z - w + particleEmbed i v)
    let φ₂ : EuclideanSpace ℝ (Fin 3) → ℂ := fun v ↦ ψ' (z - w + particleEmbed i v)
    let R_w := fun u ↦ iteratedFDeriv ℝ m (fun v ↦ φ₁ v • φ₂ v) u -
      φ₁ u • iteratedFDeriv ℝ m φ₂ u
    (ContDiffOn ℝ 1 R_w (ball 0 ρ') ∧ ∀ u ∈ ball 0 ρ',
      ‖fderiv ℝ R_w u‖ ≤ nearViSmulConst m * S_A * r₀⁻¹ ^ (m + 2) * Real.exp (-κ * ‖z‖)) ∧
    (∀ {v : EuclideanSpace ℝ (Fin 3)} {L₂ : ℝ}, 0 ≤ L₂ →
      (∀ s : ℝ, s • v ∈ ball 0 ρ' →
        ‖iteratedFDeriv ℝ m φ₂ (s • v) -
          iteratedFDeriv ℝ m φ₂ 0‖ ≤ L₂ * |s|) →
      ∀ s : ℝ, s • v ∈ ball 0 ρ' →
        ‖fderiv ℝ R_w (s • v) - fderiv ℝ R_w 0‖ ≤
          nearViSmulConst m * (‖v‖ * (S_B * r₀⁻¹ ^ (m + 3) * Real.exp (-κ * ‖z‖)) +
            (if m = 0 then 0 else nearViPotConst R Z i 1 * 4 * r₀⁻¹ ^ 2 * L₂)) * |s|) := by
  extract_lets r₀ S_A S_B φ₁ φ₂ R_w
  have hr₀1 : r₀ ≤ 1 := rDist_le_one R i z
  have hr_inv1 : 1 ≤ r₀⁻¹ := (one_le_inv₀ hz).mpr hr₀1
  have hφ₁ := near_Vi_phi1_cd_bd R Z i m hz hgeom hw
  obtain ⟨hφ₂_cd, hφ₂_bd⟩ := near_Vi_psi_shift_bd R i hκ hIH hz hρ'_pos hgeom hρ'_le hw
  have hKsmul_nn : 0 ≤ nearViSmulConst m := nearViSmulConst_nonneg m
  have hres := nearViSmulConst_spec m hρ'_pos hφ₁.1 hφ₂_cd
    (A := fun j ↦ nearViPotConst R Z i j * 2 ^ (j + 1) * r₀⁻¹ ^ (j + 1))
    (Bnd := fun k ↦ nearViBcoef κ B m k * r₀⁻¹ ^ (k - 1) * Real.exp (-κ * ‖z‖))
    (fun j ↦ by have := (nearViPotConst_pos R Z i j).le; positivity)
    (fun k ↦ by have := nearViBcoef_nonneg hIH k; positivity)
    hφ₁.2 hφ₂_bd
  have hSA_le : (∑ j ∈ Finset.Ico 1 (m + 2),
        (nearViPotConst R Z i j * 2 ^ (j + 1) * r₀⁻¹ ^ (j + 1)) *
          (nearViBcoef κ B m (m + 1 - j) * r₀⁻¹ ^ (m + 1 - j - 1) *
            Real.exp (-κ * ‖z‖))) ≤
      S_A * r₀⁻¹ ^ (m + 2) * Real.exp (-κ * ‖z‖) := by
    rw [Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_le_sum fun j hj ↦ ?_
    have hjm : j ≤ m + 1 := Nat.lt_succ_iff.mp (Finset.mem_Ico.mp hj).2
    have hpow : r₀⁻¹ ^ (j + 1) * r₀⁻¹ ^ (m + 1 - j - 1) ≤ r₀⁻¹ ^ (m + 2) := by
      rw [← pow_add]; exact pow_le_pow_right₀ hr_inv1 (by omega)
    have := (nearViPotConst_pos R Z i j).le; have := nearViBcoef_nonneg hIH (m + 1 - j)
    calc (nearViPotConst R Z i j * 2 ^ (j + 1) * r₀⁻¹ ^ (j + 1)) *
          (nearViBcoef κ B m (m + 1 - j) * r₀⁻¹ ^ (m + 1 - j - 1) * Real.exp (-κ * ‖z‖))
        = (nearViPotConst R Z i j * 2 ^ (j + 1) * nearViBcoef κ B m (m + 1 - j)) *
            (r₀⁻¹ ^ (j + 1) * r₀⁻¹ ^ (m + 1 - j - 1)) *
            Real.exp (-κ * ‖z‖) := by ring
      _ ≤ _ := by gcongr
  have hSB_le : (∑ j ∈ Finset.Ico 2 (m + 3),
        (nearViPotConst R Z i j * 2 ^ (j + 1) * r₀⁻¹ ^ (j + 1)) *
          (nearViBcoef κ B m (m + 2 - j) * r₀⁻¹ ^ (m + 2 - j - 1) *
            Real.exp (-κ * ‖z‖))) ≤
      S_B * r₀⁻¹ ^ (m + 3) * Real.exp (-κ * ‖z‖) := by
    rw [Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_le_sum fun j hj ↦ ?_
    have hjm : j ≤ m + 2 := Nat.lt_succ_iff.mp (Finset.mem_Ico.mp hj).2
    have hpow : r₀⁻¹ ^ (j + 1) * r₀⁻¹ ^ (m + 2 - j - 1) ≤ r₀⁻¹ ^ (m + 3) := by
      rw [← pow_add]; exact pow_le_pow_right₀ hr_inv1 (by omega)
    have := (nearViPotConst_pos R Z i j).le; have := nearViBcoef_nonneg hIH (m + 2 - j)
    calc (nearViPotConst R Z i j * 2 ^ (j + 1) * r₀⁻¹ ^ (j + 1)) *
          (nearViBcoef κ B m (m + 2 - j) * r₀⁻¹ ^ (m + 2 - j - 1) * Real.exp (-κ * ‖z‖))
        = (nearViPotConst R Z i j * 2 ^ (j + 1) * nearViBcoef κ B m (m + 2 - j)) *
            (r₀⁻¹ ^ (j + 1) * r₀⁻¹ ^ (m + 2 - j - 1)) *
            Real.exp (-κ * ‖z‖) := by ring
      _ ≤ _ := by gcongr
  refine ⟨⟨hres.1.1, fun u hu ↦ (hres.1.2 u hu).trans
    ((mul_le_mul_of_nonneg_left hSA_le hKsmul_nn).trans_eq (by ring))⟩,
    fun {v L₂} hL₂ hlip s hs ↦ ?_⟩
  refine (hres.2 hL₂ hlip s hs).trans ?_
  have h2sq : nearViPotConst R Z i 1 * 2 ^ (1 + 1) * r₀⁻¹ ^ (1 + 1) =
      nearViPotConst R Z i 1 * 4 * r₀⁻¹ ^ 2 := by ring
  rw [h2sq]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (add_le_add
    (mul_le_mul_of_nonneg_left hSB_le (norm_nonneg v)) le_rfl) hKsmul_nn) (abs_nonneg s)

private lemma near_Vi_dq_step {N M : ℕ} (R : Fin M → EuclideanSpace ℝ (Fin 3))
    (Z : Fin M → ℝ) (i : Fin N) {κ : ℝ} (hκ : 0 < κ) {ψ' : Config N → ℂ}
    (hcont : Continuous ψ') {m : ℕ} {B : ℕ → ℝ} (hIH : SingleParticleBound R i κ ψ' m B)
    {z : Config N} (hz : 0 < rDist R i z) {lam δ_ker δ_cut ρ : ℝ}
    (hlam : 0 < lam) (hδ_ker : 0 < δ_ker) (hδ_cut : 0 < δ_cut) (hρ : 0 < ρ)
    (hcut : δ_ker + ρ ≤ δ_cut / 2)
    (hgeom : δ_ker + ρ ≤ rDist R i z / 4) (hρ_le : ρ ≤ rDist R i z / 8)
    {K_Vi K_Vi_step : ℝ}
    (hK_Vi : nearViPotConst R Z i 0 * 2 ≤ K_Vi)
    (hK_Vi_step : nearViPotConst R Z i 1 * 4 * nearViBcoef κ B m m + nearViSmulConst m *
      ∑ j ∈ Finset.Ico 1 (m + 2),
        nearViPotConst R Z i j * 2 ^ (j + 1) * nearViBcoef κ B m (m + 1 - j) ≤ K_Vi_step)
    {M_bd : ℝ} (hM_bd_nn : 0 ≤ M_bd) (a : Fin 3) {s : ℝ} (hs0 : s ≠ 0) (hs : |s| < ρ)
    (hM_bd : ∀ w : Config N, ‖w‖ < δ_ker →
      ‖s⁻¹ • (iteratedFDeriv ℝ m (fun v ↦ ψ' (z - w + particleEmbed i v))
          (s • EuclideanSpace.single a 1) -
        iteratedFDeriv ℝ m (fun v ↦ ψ' (z - w + particleEmbed i v)) 0)‖ ≤
        M_bd * (rDist R i z)⁻¹ ^ m * Real.exp (-κ * ‖z‖)) :
    let r₀ := rDist R i z
    let T_Vi := nearViTerm R Z i z lam δ_ker δ_cut ψ'
    ‖s⁻¹ • (iteratedFDeriv ℝ m T_Vi (s • EuclideanSpace.single a 1) -
        iteratedFDeriv ℝ m T_Vi 0)‖ ≤
      (K_Vi_step + K_Vi * M_bd) * (r₀ * lam)⁻¹ ^ 2 * r₀⁻¹ ^ m * Real.exp (-κ * ‖z‖) := by
  extract_lets r₀ T_Vi
  obtain ⟨hnear_int, hnear_integral_le, _, hInt_diff_eq, _, hG_m_eq, hG_zero⟩ :=
    near_Vi_int_cd R Z i hκ hcont hIH hz hlam hδ_ker hδ_cut hρ hcut hgeom hρ_le
  set K_smul := nearViSmulConst m
  let S_A := ∑ j ∈ Finset.Ico 1 (m + 2),
    nearViPotConst R Z i j * 2 ^ (j + 1) * nearViBcoef κ B m (m + 1 - j)
  have hr₀1 : r₀ ≤ 1 := rDist_le_one R i z
  have hr_inv1 : 1 ≤ r₀⁻¹ := (one_le_inv₀ hz).mpr hr₀1
  have hKsmul_nn : 0 ≤ K_smul := nearViSmulConst_nonneg m
  have hSA_nn : 0 ≤ S_A := Finset.sum_nonneg fun j _ ↦ by
    have := (nearViPotConst_pos R Z i j).le; have := nearViBcoef_nonneg hIH (m + 1 - j); positivity
  have hBm_nn : 0 ≤ nearViBcoef κ B m m := nearViBcoef_nonneg hIH m
  have hs_mem : s • EuclideanSpace.single a (1 : ℝ) ∈ ball 0 ρ := by
    rw [mem_ball_zero_iff, norm_smul, Real.norm_eq_abs, norm_euclideanSingle a, mul_one]; exact hs
  have h0 : (0 : EuclideanSpace ℝ (Fin 3)) ∈ ball 0 ρ := mem_ball_self hρ
  rw [hInt_diff_eq _ hs_mem, ← integral_smul]
  set G_Vi := nearViKernelTerm R Z i z lam δ_ker δ_cut ψ'
  set C_pt : ℝ := (nearViPotConst R Z i 0 * 2 * M_bd +
    nearViPotConst R Z i 1 * 4 * nearViBcoef κ B m m + K_smul * S_A) *
    r₀⁻¹ ^ (m + 2) * Real.exp (-κ * ‖z‖)
  have hC_pt_nn : 0 ≤ C_pt := by
    have := (nearViPotConst_pos R Z i 0).le; have := (nearViPotConst_pos R Z i 1).le; positivity
  have hpt : ∀ w : Config N,
      ‖s⁻¹ • (iteratedFDeriv ℝ m (G_Vi w) (s • EuclideanSpace.single a 1) -
        iteratedFDeriv ℝ m (G_Vi w) 0)‖ ≤
      nearYukawaKernel lam δ_ker w * C_pt := fun w ↦ by
    by_cases hw : ‖w‖ < δ_ker
    · rw [hG_m_eq w hw hs_mem, hG_m_eq w hw h0, ← smul_sub, smul_comm s⁻¹]
      rw [norm_smul, Real.norm_of_nonneg (nearYukawaKernel_nonneg _ _ _)]
      refine mul_le_mul_of_nonneg_left ?_ (nearYukawaKernel_nonneg _ _ _)
      let e := EuclideanSpace.single a (1 : ℝ)
      let φ₁ : EuclideanSpace ℝ (Fin 3) → ℝ :=
        fun v ↦ particlePotential R Z i (z - w + particleEmbed i v)
      let D := iteratedFDeriv ℝ m (fun v ↦ ψ' (z - w + particleEmbed i v))
      let R_w := fun u ↦
        iteratedFDeriv ℝ m (fun v ↦ φ₁ v • ψ' (z - w + particleEmbed i v)) u - φ₁ u • D u
      rw [near_Vi_alg_one s (φ₁ (s • e)) (φ₁ 0) (D (s • e)) (D 0) (R_w (s • e)) (R_w 0)]
      refine (norm_add_le _ _).trans ?_
      have hQ1 : ‖φ₁ 0 • (s⁻¹ • (D (s • e) - D 0))‖ ≤
          nearViPotConst R Z i 0 * 2 * M_bd * r₀⁻¹ ^ (m + 1) * Real.exp (-κ * ‖z‖) := by
        rw [norm_smul, Real.norm_eq_abs]
        have hV0 := (near_Vi_phi1_cd_bd R Z i m hz hgeom hw).2 0 (by omega) 0 h0
        simp only [norm_iteratedFDeriv_zero, Real.norm_eq_abs, zero_add, pow_one] at hV0
        calc |φ₁ 0| * ‖s⁻¹ • (D (s • e) - D 0)‖
            ≤ (nearViPotConst R Z i 0 * 2 * r₀⁻¹) * (M_bd * r₀⁻¹ ^ m * Real.exp (-κ * ‖z‖)) :=
              mul_le_mul hV0 (hM_bd w hw) (norm_nonneg _)
                (by have := (nearViPotConst_pos R Z i 0).le; positivity)
          _ = nearViPotConst R Z i 0 * 2 * M_bd * (r₀⁻¹ * r₀⁻¹ ^ m) * Real.exp (-κ * ‖z‖) := by
              ring
          _ = nearViPotConst R Z i 0 * 2 * M_bd * r₀⁻¹ ^ (m + 1) * Real.exp (-κ * ‖z‖) := by
              rw [← pow_succ']
      have hQ2 : ‖(s⁻¹ * (φ₁ (s • e) - φ₁ 0)) • D (s • e)‖ ≤
          nearViPotConst R Z i 1 * 4 * nearViBcoef κ B m m * r₀⁻¹ ^ (m + 2) *
            Real.exp (-κ * ‖z‖) := by
        rw [norm_smul, Real.norm_eq_abs]
        have hdv := near_Vi_phi1_dq_bd R Z i m hz hgeom hw a hs0 hs
        have hDm : ‖D (s • e)‖ ≤
            nearViBcoef κ B m m * r₀⁻¹ ^ (m - 1) * Real.exp (-κ * ‖z‖) :=
          (near_Vi_psi_shift_bd R i hκ hIH hz hρ hgeom hρ_le hw).2 m le_rfl _ hs_mem
        have hpow1 : r₀⁻¹ ^ 2 * r₀⁻¹ ^ (m - 1) ≤ r₀⁻¹ ^ (m + 2) := by
          rw [← pow_add]; exact pow_le_pow_right₀ hr_inv1 (by omega)
        calc |s⁻¹ * (φ₁ (s • e) - φ₁ 0)| * ‖D (s • e)‖
            ≤ (nearViPotConst R Z i 1 * 4 * r₀⁻¹ ^ 2) *
                (nearViBcoef κ B m m * r₀⁻¹ ^ (m - 1) * Real.exp (-κ * ‖z‖)) :=
              mul_le_mul hdv hDm (norm_nonneg _)
                (by have := (nearViPotConst_pos R Z i 1).le; positivity)
          _ = nearViPotConst R Z i 1 * 4 * nearViBcoef κ B m m * (r₀⁻¹ ^ 2 * r₀⁻¹ ^ (m - 1)) *
                Real.exp (-κ * ‖z‖) := by ring
          _ ≤ nearViPotConst R Z i 1 * 4 * nearViBcoef κ B m m * r₀⁻¹ ^ (m + 2) *
                Real.exp (-κ * ‖z‖) := by
              have := (nearViPotConst_pos R Z i 1).le; gcongr
      have hRp := (near_Vi_R_prop R Z i hκ hIH hz hρ hgeom hρ_le w hw).1
      have hR_bd : ‖s⁻¹ • (R_w (s • e) - R_w 0)‖ ≤
          K_smul * S_A * r₀⁻¹ ^ (m + 2) * Real.exp (-κ * ‖z‖) :=
        norm_diffQuot_le_of_fderiv_le hRp.1 hRp.2 a hs0 hs
      have hr_le : r₀⁻¹ ^ (m + 1) ≤ r₀⁻¹ ^ (m + 2) :=
        pow_le_pow_right₀ hr_inv1 (Nat.le_succ _)
      calc ‖φ₁ 0 • (s⁻¹ • (D (s • e) - D 0)) +
              (s⁻¹ * (φ₁ (s • e) - φ₁ 0)) • D (s • e)‖ +
            ‖s⁻¹ • (R_w (s • e) - R_w 0)‖
          ≤ (‖φ₁ 0 • (s⁻¹ • (D (s • e) - D 0))‖ +
              ‖(s⁻¹ * (φ₁ (s • e) - φ₁ 0)) • D (s • e)‖) +
              ‖s⁻¹ • (R_w (s • e) - R_w 0)‖ := add_le_add (norm_add_le _ _) le_rfl
        _ ≤ (nearViPotConst R Z i 0 * 2 * M_bd * r₀⁻¹ ^ (m + 1) * Real.exp (-κ * ‖z‖) +
              nearViPotConst R Z i 1 * 4 * nearViBcoef κ B m m * r₀⁻¹ ^ (m + 2) *
                Real.exp (-κ * ‖z‖)) +
              K_smul * S_A * r₀⁻¹ ^ (m + 2) * Real.exp (-κ * ‖z‖) :=
            add_le_add (add_le_add hQ1 hQ2) hR_bd
        _ ≤ (nearViPotConst R Z i 0 * 2 * M_bd * r₀⁻¹ ^ (m + 2) * Real.exp (-κ * ‖z‖) +
              nearViPotConst R Z i 1 * 4 * nearViBcoef κ B m m * r₀⁻¹ ^ (m + 2) *
                Real.exp (-κ * ‖z‖)) +
              K_smul * S_A * r₀⁻¹ ^ (m + 2) * Real.exp (-κ * ‖z‖) := by
            have := (nearViPotConst_pos R Z i 0).le; gcongr
        _ = C_pt := by dsimp [C_pt]; ring
    · push Not at hw
      rw [hG_zero w hw _ hs_mem, hG_zero w hw 0 h0, sub_zero, smul_zero, norm_zero]
      exact mul_nonneg (nearYukawaKernel_nonneg _ _ _) hC_pt_nn
  have hint_bd :
      ‖∫ w, s⁻¹ • (iteratedFDeriv ℝ m (G_Vi w) (s • EuclideanSpace.single a 1) -
        iteratedFDeriv ℝ m (G_Vi w) 0)‖ ≤ lam⁻¹ ^ 2 * C_pt := by
    refine (norm_integral_le_of_norm_le (hnear_int.mul_const C_pt) (ae_of_all _ hpt)).trans ?_
    rw [integral_mul_const]; exact mul_le_mul_of_nonneg_right hnear_integral_le hC_pt_nn
  have hrlam_eq : lam⁻¹ ^ 2 * r₀⁻¹ ^ (m + 2) = (r₀ * lam)⁻¹ ^ 2 * r₀⁻¹ ^ m := by
    rw [mul_inv, mul_pow, pow_add]; ring
  calc ‖∫ w, s⁻¹ • (iteratedFDeriv ℝ m (G_Vi w) (s • EuclideanSpace.single a 1) -
          iteratedFDeriv ℝ m (G_Vi w) 0)‖
      ≤ lam⁻¹ ^ 2 * C_pt := hint_bd
    _ = ((nearViPotConst R Z i 1 * 4 * nearViBcoef κ B m m + K_smul * S_A) +
          (nearViPotConst R Z i 0 * 2) * M_bd) *
          (lam⁻¹ ^ 2 * r₀⁻¹ ^ (m + 2)) * Real.exp (-κ * ‖z‖) := by dsimp [C_pt]; ring
    _ = ((nearViPotConst R Z i 1 * 4 * nearViBcoef κ B m m + K_smul * S_A) +
          (nearViPotConst R Z i 0 * 2) * M_bd) *
          (r₀ * lam)⁻¹ ^ 2 * r₀⁻¹ ^ m * Real.exp (-κ * ‖z‖) := by rw [hrlam_eq]; ring
    _ ≤ (K_Vi_step + K_Vi * M_bd) * (r₀ * lam)⁻¹ ^ 2 * r₀⁻¹ ^ m * Real.exp (-κ * ‖z‖) := by
        gcongr

private lemma near_Vi_osc_step {N M : ℕ} (R : Fin M → EuclideanSpace ℝ (Fin 3))
    (Z : Fin M → ℝ) (i : Fin N) {κ : ℝ} (hκ : 0 < κ) {ψ' : Config N → ℂ}
    (hcont : Continuous ψ') {m : ℕ} {B : ℕ → ℝ} (hIH : SingleParticleBound R i κ ψ' m B)
    {z : Config N} (hz : 0 < rDist R i z) {lam δ_ker δ_cut ρ : ℝ}
    (hlam : 0 < lam) (hδ_ker : 0 < δ_ker) (hδ_cut : 0 < δ_cut) (hρ : 0 < ρ)
    (hcut : δ_ker + ρ ≤ δ_cut / 2)
    (hgeom : δ_ker + ρ ≤ rDist R i z / 4) (hρ_le : ρ ≤ rDist R i z / 8)
    {K_Vi K_Vi_step : ℝ}
    (hK_Vi : nearViPotConst R Z i 0 * 2 ≤ K_Vi)
    (hK_Vi_step : 2 * nearViPotConst R Z i 2 * 8 * nearViBcoef κ B m m + 4 * nearViSmulConst m *
      ∑ j ∈ Finset.Ico 2 (m + 3),
        nearViPotConst R Z i j * 2 ^ (j + 1) * nearViBcoef κ B m (m + 2 - j) +
      4 * nearViSmulConst m * (nearViPotConst R Z i 1 * 4) + 2 * nearViPotConst R Z i 1 * 4 ≤
      K_Vi_step)
    {M_bd D_osc η : ℝ} (hM_bd_nn : 0 ≤ M_bd) (hD_osc_nn : 0 ≤ D_osc)
    (hη : 0 < η) (h2η : 2 * η ≤ ρ)
    (hM_bd : ∀ w : Config N, ‖w‖ < δ_ker → ∀ a : Fin 3, ∀ s : ℝ,
      s ≠ 0 → |s| ≤ 2 * η →
      ‖s⁻¹ • (iteratedFDeriv ℝ m (fun v ↦ ψ' (z - w + particleEmbed i v))
          (s • EuclideanSpace.single a 1) -
        iteratedFDeriv ℝ m (fun v ↦ ψ' (z - w + particleEmbed i v)) 0)‖ ≤
        M_bd * (rDist R i z)⁻¹ ^ m * Real.exp (-κ * ‖z‖))
    (hD_osc : ∀ w : Config N, ‖w‖ < δ_ker →
      ∀ a : Fin 3, ∀ {s₁ s₂ : ℝ},
      s₁ ≠ 0 → s₂ ≠ 0 → |s₁| ≤ η → |s₂| ≤ η →
      ‖s₁⁻¹ • (iteratedFDeriv ℝ m (fun v ↦ ψ' (z - w + particleEmbed i v))
          (s₁ • EuclideanSpace.single a 1) -
        iteratedFDeriv ℝ m (fun v ↦ ψ' (z - w + particleEmbed i v)) 0) -
        s₂⁻¹ • (iteratedFDeriv ℝ m (fun v ↦ ψ' (z - w + particleEmbed i v))
          (s₂ • EuclideanSpace.single a 1) -
        iteratedFDeriv ℝ m (fun v ↦ ψ' (z - w + particleEmbed i v)) 0)‖ ≤
        D_osc * (rDist R i z)⁻¹ ^ m * Real.exp (-κ * ‖z‖))
    (a : Fin 3) {s₁ s₂ : ℝ} (hs₁0 : s₁ ≠ 0) (hs₂0 : s₂ ≠ 0)
    (hs₁ : |s₁| ≤ η) (hs₂ : |s₂| ≤ η) :
    let r₀ := rDist R i z
    let T_Vi := nearViTerm R Z i z lam δ_ker δ_cut ψ'
    ‖s₁⁻¹ • (iteratedFDeriv ℝ m T_Vi (s₁ • EuclideanSpace.single a 1) -
        iteratedFDeriv ℝ m T_Vi 0) -
      s₂⁻¹ • (iteratedFDeriv ℝ m T_Vi (s₂ • EuclideanSpace.single a 1) -
        iteratedFDeriv ℝ m T_Vi 0)‖ ≤
      (K_Vi_step * (1 + M_bd) * (η / r₀) + K_Vi * D_osc) *
        (r₀ * lam)⁻¹ ^ 2 * r₀⁻¹ ^ m * Real.exp (-κ * ‖z‖) := by
  extract_lets r₀ T_Vi
  obtain ⟨hnear_int, hnear_integral_le, _, hInt_diff_eq, hG_int, hG_m_eq, hG_zero⟩ :=
    near_Vi_int_cd R Z i hκ hcont hIH hz hlam hδ_ker hδ_cut hρ hcut hgeom hρ_le
  set K_smul := nearViSmulConst m
  let S_B := ∑ j ∈ Finset.Ico 2 (m + 3),
    nearViPotConst R Z i j * 2 ^ (j + 1) * nearViBcoef κ B m (m + 2 - j)
  have hr₀1 : r₀ ≤ 1 := rDist_le_one R i z
  have hr_inv1 : 1 ≤ r₀⁻¹ := (one_le_inv₀ hz).mpr hr₀1
  have hKsmul_nn : 0 ≤ K_smul := nearViSmulConst_nonneg m
  have hSB_nn : 0 ≤ S_B := Finset.sum_nonneg fun j _ ↦ by
    have := (nearViPotConst_pos R Z i j).le; have := nearViBcoef_nonneg hIH (m + 2 - j); positivity
  have hBm_nn : 0 ≤ nearViBcoef κ B m m := nearViBcoef_nonneg hIH m
  have hs₁_rho : |s₁| < ρ := hs₁.trans_lt (by linarith)
  have hs₂_rho : |s₂| < ρ := hs₂.trans_lt (by linarith)
  have hs₁_mem : s₁ • EuclideanSpace.single a (1 : ℝ) ∈ ball 0 ρ := by
    rw [mem_ball_zero_iff, norm_smul, Real.norm_eq_abs, norm_euclideanSingle a, mul_one]
    exact hs₁_rho
  have hs₂_mem : s₂ • EuclideanSpace.single a (1 : ℝ) ∈ ball 0 ρ := by
    rw [mem_ball_zero_iff, norm_smul, Real.norm_eq_abs, norm_euclideanSingle a, mul_one]
    exact hs₂_rho
  have h0 : (0 : EuclideanSpace ℝ (Fin 3)) ∈ ball 0 ρ := mem_ball_self hρ
  set G_Vi := nearViKernelTerm R Z i z lam δ_ker δ_cut ψ'
  have hint1 : Integrable (fun w ↦ s₁⁻¹ • (iteratedFDeriv ℝ m (G_Vi w)
        (s₁ • EuclideanSpace.single a 1) - iteratedFDeriv ℝ m (G_Vi w) 0)) volume :=
    ((hG_int _ hs₁_mem).sub (hG_int 0 h0)).smul s₁⁻¹
  have hint2 : Integrable (fun w ↦ s₂⁻¹ • (iteratedFDeriv ℝ m (G_Vi w)
        (s₂ • EuclideanSpace.single a 1) - iteratedFDeriv ℝ m (G_Vi w) 0)) volume :=
    ((hG_int _ hs₂_mem).sub (hG_int 0 h0)).smul s₂⁻¹
  rw [hInt_diff_eq _ hs₁_mem, hInt_diff_eq _ hs₂_mem, ← integral_smul, ← integral_smul,
    ← integral_sub hint1 hint2]
  set C_osc : ℝ := (nearViPotConst R Z i 0 * 2 * D_osc * r₀⁻¹ ^ (m + 1) +
      (2 * nearViPotConst R Z i 2 * 8 * nearViBcoef κ B m m + 4 * K_smul * S_B +
        (4 * K_smul * (nearViPotConst R Z i 1 * 4) + 2 * nearViPotConst R Z i 1 * 4) * M_bd) *
        η * r₀⁻¹ ^ (m + 3)) * Real.exp (-κ * ‖z‖)
  have hC_osc_nn : 0 ≤ C_osc := by
    have := (nearViPotConst_pos R Z i 0).le
    have := (nearViPotConst_pos R Z i 1).le
    have := (nearViPotConst_pos R Z i 2).le
    positivity
  have hpt : ∀ w : Config N,
      ‖s₁⁻¹ • (iteratedFDeriv ℝ m (G_Vi w) (s₁ • EuclideanSpace.single a 1) -
          iteratedFDeriv ℝ m (G_Vi w) 0) -
        s₂⁻¹ • (iteratedFDeriv ℝ m (G_Vi w) (s₂ • EuclideanSpace.single a 1) -
          iteratedFDeriv ℝ m (G_Vi w) 0)‖ ≤
      nearYukawaKernel lam δ_ker w * C_osc := fun w ↦ by
    by_cases hw : ‖w‖ < δ_ker
    · rw [hG_m_eq w hw hs₁_mem, hG_m_eq w hw hs₂_mem, hG_m_eq w hw h0]
      rw [← smul_sub, ← smul_sub, smul_comm s₁⁻¹ _, smul_comm s₂⁻¹ _, ← smul_sub]
      rw [norm_smul, Real.norm_of_nonneg (nearYukawaKernel_nonneg _ _ _)]
      refine mul_le_mul_of_nonneg_left ?_ (nearYukawaKernel_nonneg _ _ _)
      let e := EuclideanSpace.single a (1 : ℝ)
      let φ₁ : EuclideanSpace ℝ (Fin 3) → ℝ :=
        fun v ↦ particlePotential R Z i (z - w + particleEmbed i v)
      let D := iteratedFDeriv ℝ m (fun v ↦ ψ' (z - w + particleEmbed i v))
      let R_w := fun u ↦
        iteratedFDeriv ℝ m (fun v ↦ φ₁ v • ψ' (z - w + particleEmbed i v)) u - φ₁ u • D u
      rw [near_Vi_alg_split s₁ s₂ (φ₁ (s₁ • e)) (φ₁ (s₂ • e)) (φ₁ 0)
        (D (s₁ • e)) (D (s₂ • e)) (D 0) (R_w (s₁ • e)) (R_w (s₂ • e)) (R_w 0)]
      have hφ1_cd_bd := near_Vi_phi1_cd_bd R Z i m hz hgeom hw
      have hT1 :
          ‖φ₁ 0 • (s₁⁻¹ • (D (s₁ • e) - D 0) - s₂⁻¹ • (D (s₂ • e) - D 0))‖ ≤
          nearViPotConst R Z i 0 * 2 * D_osc * r₀⁻¹ ^ (m + 1) * Real.exp (-κ * ‖z‖) := by
        rw [norm_smul, Real.norm_eq_abs]
        have hV0 := hφ1_cd_bd.2 0 (by omega) 0 h0
        simp only [norm_iteratedFDeriv_zero, Real.norm_eq_abs, zero_add, pow_one] at hV0
        calc |φ₁ 0| *
              ‖s₁⁻¹ • (D (s₁ • e) - D 0) - s₂⁻¹ • (D (s₂ • e) - D 0)‖
            ≤ (nearViPotConst R Z i 0 * 2 * r₀⁻¹) * (D_osc * r₀⁻¹ ^ m * Real.exp (-κ * ‖z‖)) :=
              mul_le_mul hV0 (hD_osc w hw a hs₁0 hs₂0 hs₁ hs₂) (norm_nonneg _)
                (by have := (nearViPotConst_pos R Z i 0).le; positivity)
          _ = nearViPotConst R Z i 0 * 2 * D_osc * (r₀⁻¹ * r₀⁻¹ ^ m) * Real.exp (-κ * ‖z‖) := by
              ring
          _ = nearViPotConst R Z i 0 * 2 * D_osc * r₀⁻¹ ^ (m + 1) * Real.exp (-κ * ‖z‖) := by
              rw [← pow_succ']
      have hT2a : ‖(s₁⁻¹ * (φ₁ (s₁ • e) - φ₁ 0) -
            s₂⁻¹ * (φ₁ (s₂ • e) - φ₁ 0)) • D (s₁ • e)‖ ≤
          2 * nearViPotConst R Z i 2 * 8 * nearViBcoef κ B m m * η * r₀⁻¹ ^ (m + 3) *
            Real.exp (-κ * ‖z‖) := by
        rw [norm_smul, Real.norm_eq_abs]
        have hφ1_cd2 : ContDiffOn ℝ 2 φ₁ (ball 0 ρ) :=
          hφ1_cd_bd.1.of_le (by exact_mod_cast (by omega : 2 ≤ m + 2))
        have hφ1_2bd : ∀ u ∈ ball 0 ρ,
            ‖fderiv ℝ (fderiv ℝ φ₁) u‖ ≤ nearViPotConst R Z i 2 * 8 * r₀⁻¹ ^ 3 :=
          fun u hu ↦ by
            rw [← norm_iteratedFDeriv_one, norm_iteratedFDeriv_fderiv]
            simpa [show (2 : ℝ) ^ 3 = 8 by norm_num] using hφ1_cd_bd.2 2 (by omega) u hu
        have hφ1_lip : ∀ s : ℝ, |s| ≤ η →
            ‖fderiv ℝ φ₁ (s • e) - fderiv ℝ φ₁ 0‖ ≤
              (nearViPotConst R Z i 2 * 8 * r₀⁻¹ ^ 3) * |s| := fun s hs ↦ by
          have hs_m : s • e ∈ ball 0 ρ := by
            rw [mem_ball_zero_iff, norm_smul, Real.norm_eq_abs, norm_euclideanSingle a, mul_one]
            linarith
          exact (mvt_norm_sub_zero_smul_le hρ
            (hφ1_cd2.fderiv_of_isOpen isOpen_ball (by norm_cast))
            hφ1_2bd hs_m).trans_eq (by rw [norm_euclideanSingle a]; ring)
        have hdq_V := norm_diffQuot_sub_diffQuot_of_fderiv_lip_le hη
          (by have := (nearViPotConst_pos R Z i 2).le; positivity)
          ((hφ1_cd2.of_le (by norm_num)).mono (ball_subset_ball h2η))
          a hφ1_lip hs₁0 hs₂0 hs₁ hs₂
        rw [Real.norm_eq_abs] at hdq_V
        have hDm : ‖D (s₁ • e)‖ ≤
            nearViBcoef κ B m m * r₀⁻¹ ^ (m - 1) * Real.exp (-κ * ‖z‖) :=
          (near_Vi_psi_shift_bd R i hκ hIH hz hρ hgeom hρ_le hw).2 m le_rfl _ hs₁_mem
        have hpow2 : r₀⁻¹ ^ 3 * r₀⁻¹ ^ (m - 1) ≤ r₀⁻¹ ^ (m + 3) := by
          rw [← pow_add]; exact pow_le_pow_right₀ hr_inv1 (by omega)
        calc |s₁⁻¹ * (φ₁ (s₁ • e) - φ₁ 0) - s₂⁻¹ * (φ₁ (s₂ • e) - φ₁ 0)| *
              ‖D (s₁ • e)‖
            ≤ (2 * (nearViPotConst R Z i 2 * 8 * r₀⁻¹ ^ 3) * η) *
                (nearViBcoef κ B m m * r₀⁻¹ ^ (m - 1) * Real.exp (-κ * ‖z‖)) :=
              mul_le_mul (by simpa [smul_eq_mul] using hdq_V) hDm (norm_nonneg _)
                (by have := (nearViPotConst_pos R Z i 2).le; positivity)
          _ = 2 * nearViPotConst R Z i 2 * 8 * nearViBcoef κ B m m * η *
                (r₀⁻¹ ^ 3 * r₀⁻¹ ^ (m - 1)) * Real.exp (-κ * ‖z‖) := by ring
          _ ≤ 2 * nearViPotConst R Z i 2 * 8 * nearViBcoef κ B m m * η * r₀⁻¹ ^ (m + 3) *
                Real.exp (-κ * ‖z‖) := by
              have := (nearViPotConst_pos R Z i 2).le; gcongr
      have hD_lip : ∀ s : ℝ, |s| ≤ 2 * η →
          ‖D (s • e) - D 0‖ ≤
            (M_bd * r₀⁻¹ ^ m * Real.exp (-κ * ‖z‖)) * |s| := fun s hs ↦ by
        by_cases hs0 : s = 0
        · subst hs0; simp
        · have h1 := hM_bd w hw a s hs0 hs
          have heq : D (s • e) - D 0 = s • (s⁻¹ • (D (s • e) - D 0)) := by
            rw [smul_smul, mul_inv_cancel₀ hs0, one_smul]
          rw [heq, norm_smul, Real.norm_eq_abs, mul_comm]
          exact mul_le_mul_of_nonneg_right h1 (abs_nonneg s)
      have hT2b : ‖(s₂⁻¹ * (φ₁ (s₂ • e) - φ₁ 0)) • (D (s₁ • e) - D (s₂ • e))‖ ≤
          2 * nearViPotConst R Z i 1 * 4 * M_bd * η * r₀⁻¹ ^ (m + 3) *
            Real.exp (-κ * ‖z‖) := by
        rw [norm_smul, Real.norm_eq_abs]
        have hdv := near_Vi_phi1_dq_bd R Z i m hz hgeom hw a hs₂0 hs₂_rho
        have hd_diff : ‖D (s₁ • e) - D (s₂ • e)‖ ≤
            2 * (M_bd * r₀⁻¹ ^ m * Real.exp (-κ * ‖z‖)) * η := by
          have h1 := hD_lip s₁ (by linarith)
          have h2 := hD_lip s₂ (by linarith)
          calc ‖D (s₁ • e) - D (s₂ • e)‖
              ≤ ‖D (s₁ • e) - D 0‖ + ‖D (s₂ • e) - D 0‖ := by
                rw [show D (s₁ • e) - D (s₂ • e) =
                  (D (s₁ • e) - D 0) - (D (s₂ • e) - D 0) by abel]
                exact norm_sub_le _ _
            _ ≤ (M_bd * r₀⁻¹ ^ m * Real.exp (-κ * ‖z‖)) * |s₁| +
                  (M_bd * r₀⁻¹ ^ m * Real.exp (-κ * ‖z‖)) * |s₂| := add_le_add h1 h2
            _ ≤ (M_bd * r₀⁻¹ ^ m * Real.exp (-κ * ‖z‖)) * η +
                  (M_bd * r₀⁻¹ ^ m * Real.exp (-κ * ‖z‖)) * η := by gcongr
            _ = _ := by ring
        have hpow2 : r₀⁻¹ ^ 2 * r₀⁻¹ ^ m ≤ r₀⁻¹ ^ (m + 3) := by
          rw [← pow_add]; exact pow_le_pow_right₀ hr_inv1 (by omega)
        calc |s₂⁻¹ * (φ₁ (s₂ • e) - φ₁ 0)| * ‖D (s₁ • e) - D (s₂ • e)‖
            ≤ (nearViPotConst R Z i 1 * 4 * r₀⁻¹ ^ 2) *
                (2 * (M_bd * r₀⁻¹ ^ m * Real.exp (-κ * ‖z‖)) * η) :=
              mul_le_mul hdv hd_diff (norm_nonneg _)
                (by have := (nearViPotConst_pos R Z i 1).le; positivity)
          _ = 2 * nearViPotConst R Z i 1 * 4 * M_bd * η * (r₀⁻¹ ^ 2 * r₀⁻¹ ^ m) *
                Real.exp (-κ * ‖z‖) := by ring
          _ ≤ 2 * nearViPotConst R Z i 1 * 4 * M_bd * η * r₀⁻¹ ^ (m + 3) *
                Real.exp (-κ * ‖z‖) := by
              have := (nearViPotConst_pos R Z i 1).le; gcongr
      have hT3 :
          ‖s₁⁻¹ • (R_w (s₁ • e) - R_w 0) - s₂⁻¹ • (R_w (s₂ • e) - R_w 0)‖ ≤
          (4 * K_smul * S_B + 4 * K_smul * (nearViPotConst R Z i 1 * 4) * M_bd) *
            η * r₀⁻¹ ^ (m + 3) * Real.exp (-κ * ‖z‖) := by
        have hRp := near_Vi_R_prop R Z i hκ hIH hz (by positivity : 0 < 2 * η)
          (by linarith) (by linarith) w hw
        set L_R : ℝ := K_smul * (S_B * r₀⁻¹ ^ (m + 3) * Real.exp (-κ * ‖z‖) +
          nearViPotConst R Z i 1 * 4 * r₀⁻¹ ^ 2 * (M_bd * r₀⁻¹ ^ m * Real.exp (-κ * ‖z‖)))
        have hLR_nn : 0 ≤ L_R := by have := (nearViPotConst_pos R Z i 1).le; positivity
        have hR_lip : ∀ s : ℝ, |s| ≤ η →
            ‖fderiv ℝ R_w (s • e) - fderiv ℝ R_w 0‖ ≤ L_R * |s| := fun s hs ↦ by
          have hs_m : s • e ∈ ball 0 (2 * η) := by
            rw [mem_ball_zero_iff, norm_smul, Real.norm_eq_abs, norm_euclideanSingle a, mul_one]
            linarith
          have hD_lip' : ∀ t : ℝ, t • e ∈ ball 0 (2 * η) →
              ‖D (t • e) - D 0‖ ≤
                (M_bd * r₀⁻¹ ^ m * Real.exp (-κ * ‖z‖)) * |t| := fun t ht ↦ by
            rw [mem_ball_zero_iff, norm_smul, Real.norm_eq_abs, norm_euclideanSingle a,
              mul_one] at ht
            exact hD_lip t ht.le
          have hsm := hRp.2 (by positivity : 0 ≤ M_bd * r₀⁻¹ ^ m * Real.exp (-κ * ‖z‖))
            hD_lip' s hs_m
          rw [norm_euclideanSingle a, one_mul] at hsm
          refine hsm.trans ?_
          have hif : (if m = 0 then (0 : ℝ) else
                nearViPotConst R Z i 1 * 4 * r₀⁻¹ ^ 2 * (M_bd * r₀⁻¹ ^ m * Real.exp (-κ * ‖z‖))) ≤
              nearViPotConst R Z i 1 * 4 * r₀⁻¹ ^ 2 * (M_bd * r₀⁻¹ ^ m * Real.exp (-κ * ‖z‖)) := by
            have := (nearViPotConst_pos R Z i 1).le; split_ifs; exacts [by positivity, le_rfl]
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (add_le_add le_rfl hif) hKsmul_nn) (abs_nonneg s)
        have hdq_R := norm_diffQuot_sub_diffQuot_of_fderiv_lip_le hη
          hLR_nn hRp.1.1 a hR_lip hs₁0 hs₂0 hs₁ hs₂
        refine hdq_R.trans ?_
        have hpow2 : r₀⁻¹ ^ 2 * r₀⁻¹ ^ m ≤ r₀⁻¹ ^ (m + 3) := by
          rw [← pow_add]; exact pow_le_pow_right₀ hr_inv1 (by omega)
        calc 2 * L_R * η
            = 2 * K_smul * S_B * η * r₀⁻¹ ^ (m + 3) * Real.exp (-κ * ‖z‖) +
                2 * K_smul * (nearViPotConst R Z i 1 * 4) * M_bd * η * (r₀⁻¹ ^ 2 * r₀⁻¹ ^ m) *
                  Real.exp (-κ * ‖z‖) := by dsimp [L_R]; ring
          _ ≤ 4 * K_smul * S_B * η * r₀⁻¹ ^ (m + 3) * Real.exp (-κ * ‖z‖) +
                4 * K_smul * (nearViPotConst R Z i 1 * 4) * M_bd * η * (r₀⁻¹ ^ 2 * r₀⁻¹ ^ m) *
                  Real.exp (-κ * ‖z‖) := by
              have hS_nn : 0 ≤ K_smul * S_B * η * r₀⁻¹ ^ (m + 3) * Real.exp (-κ * ‖z‖) := by
                positivity
              have hM_nn : 0 ≤ K_smul * (nearViPotConst R Z i 1 * 4) * M_bd * η *
                  (r₀⁻¹ ^ 2 * r₀⁻¹ ^ m) * Real.exp (-κ * ‖z‖) := by
                have := (nearViPotConst_pos R Z i 1).le; positivity
              linarith
          _ ≤ 4 * K_smul * S_B * η * r₀⁻¹ ^ (m + 3) * Real.exp (-κ * ‖z‖) +
                4 * K_smul * (nearViPotConst R Z i 1 * 4) * M_bd * η * r₀⁻¹ ^ (m + 3) *
                  Real.exp (-κ * ‖z‖) := by
              refine add_le_add le_rfl (mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hpow2 ?_) (Real.exp_pos _).le)
              have := (nearViPotConst_pos R Z i 1).le; positivity
          _ = _ := by ring
      calc ‖φ₁ 0 • (s₁⁻¹ • (D (s₁ • e) - D 0) - s₂⁻¹ • (D (s₂ • e) - D 0)) +
              ((s₁⁻¹ * (φ₁ (s₁ • e) - φ₁ 0) -
                  s₂⁻¹ * (φ₁ (s₂ • e) - φ₁ 0)) • D (s₁ • e) +
                (s₂⁻¹ * (φ₁ (s₂ • e) - φ₁ 0)) • (D (s₁ • e) - D (s₂ • e))) +
              (s₁⁻¹ • (R_w (s₁ • e) - R_w 0) - s₂⁻¹ • (R_w (s₂ • e) - R_w 0))‖
          ≤ ‖φ₁ 0 • (s₁⁻¹ • (D (s₁ • e) - D 0) - s₂⁻¹ • (D (s₂ • e) - D 0))‖ +
              (‖(s₁⁻¹ * (φ₁ (s₁ • e) - φ₁ 0) -
                  s₂⁻¹ * (φ₁ (s₂ • e) - φ₁ 0)) • D (s₁ • e)‖ +
                ‖(s₂⁻¹ * (φ₁ (s₂ • e) - φ₁ 0)) •
                  (D (s₁ • e) - D (s₂ • e))‖) +
              ‖s₁⁻¹ • (R_w (s₁ • e) - R_w 0) -
                s₂⁻¹ • (R_w (s₂ • e) - R_w 0)‖ :=
            (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans
              (add_le_add le_rfl (norm_add_le _ _))) le_rfl)
        _ ≤ nearViPotConst R Z i 0 * 2 * D_osc * r₀⁻¹ ^ (m + 1) * Real.exp (-κ * ‖z‖) +
              (2 * nearViPotConst R Z i 2 * 8 * nearViBcoef κ B m m * η * r₀⁻¹ ^ (m + 3) *
                  Real.exp (-κ * ‖z‖) +
                2 * nearViPotConst R Z i 1 * 4 * M_bd * η * r₀⁻¹ ^ (m + 3) *
                  Real.exp (-κ * ‖z‖)) +
              (4 * K_smul * S_B + 4 * K_smul * (nearViPotConst R Z i 1 * 4) * M_bd) *
                η * r₀⁻¹ ^ (m + 3) * Real.exp (-κ * ‖z‖) :=
            add_le_add (add_le_add hT1 (add_le_add hT2a hT2b)) hT3
        _ = C_osc := by dsimp [C_osc]; ring
    · push Not at hw
      rw [hG_zero w hw _ hs₁_mem, hG_zero w hw _ hs₂_mem, hG_zero w hw 0 h0]
      simp only [sub_self, smul_zero, norm_zero]
      exact mul_nonneg (nearYukawaKernel_nonneg _ _ _) hC_osc_nn
  have hint_bd : ‖∫ w,
      s₁⁻¹ • (iteratedFDeriv ℝ m (G_Vi w) (s₁ • EuclideanSpace.single a 1) -
        iteratedFDeriv ℝ m (G_Vi w) 0) -
      s₂⁻¹ • (iteratedFDeriv ℝ m (G_Vi w) (s₂ • EuclideanSpace.single a 1) -
        iteratedFDeriv ℝ m (G_Vi w) 0)‖ ≤ lam⁻¹ ^ 2 * C_osc := by
    refine (norm_integral_le_of_norm_le (hnear_int.mul_const C_osc) (ae_of_all _ hpt)).trans ?_
    rw [integral_mul_const]; exact mul_le_mul_of_nonneg_right hnear_integral_le hC_osc_nn
  have h1 : 2 * nearViPotConst R Z i 2 * 8 * nearViBcoef κ B m m + 4 * K_smul * S_B ≤
      K_Vi_step := by
    have := (nearViPotConst_pos R Z i 1).le
    linarith [show 0 ≤ 4 * K_smul * (nearViPotConst R Z i 1 * 4) +
      2 * nearViPotConst R Z i 1 * 4 by positivity]
  have h2 : 4 * K_smul * (nearViPotConst R Z i 1 * 4) + 2 * nearViPotConst R Z i 1 * 4 ≤
      K_Vi_step := by
    have := (nearViPotConst_pos R Z i 2).le
    linarith [show 0 ≤ 2 * nearViPotConst R Z i 2 * 8 * nearViBcoef κ B m m +
      4 * K_smul * S_B by positivity]
  have hcoef : 2 * nearViPotConst R Z i 2 * 8 * nearViBcoef κ B m m + 4 * K_smul * S_B +
      (4 * K_smul * (nearViPotConst R Z i 1 * 4) + 2 * nearViPotConst R Z i 1 * 4) * M_bd ≤
      K_Vi_step * (1 + M_bd) := by
    calc _ = (2 * nearViPotConst R Z i 2 * 8 * nearViBcoef κ B m m + 4 * K_smul * S_B) +
            (4 * K_smul * (nearViPotConst R Z i 1 * 4) + 2 * nearViPotConst R Z i 1 * 4) *
              M_bd := by ring
      _ ≤ K_Vi_step + K_Vi_step * M_bd := add_le_add h1 (mul_le_mul_of_nonneg_right h2 hM_bd_nn)
      _ = K_Vi_step * (1 + M_bd) := by ring
  have hr1_le : r₀⁻¹ ^ (m + 1) ≤ r₀⁻¹ ^ (m + 2) :=
    pow_le_pow_right₀ hr_inv1 (Nat.le_succ _)
  have hrlam_m1 : lam⁻¹ ^ 2 * r₀⁻¹ ^ (m + 1) ≤ (r₀ * lam)⁻¹ ^ 2 * r₀⁻¹ ^ m := by
    calc lam⁻¹ ^ 2 * r₀⁻¹ ^ (m + 1)
        ≤ lam⁻¹ ^ 2 * r₀⁻¹ ^ (m + 2) := by gcongr
      _ = (r₀ * lam)⁻¹ ^ 2 * r₀⁻¹ ^ m := by rw [mul_inv, mul_pow, pow_add]; ring
  have hrlam_m3 : lam⁻¹ ^ 2 * (η * r₀⁻¹ ^ (m + 3)) =
      (η / r₀) * (r₀ * lam)⁻¹ ^ 2 * r₀⁻¹ ^ m := by
    rw [mul_inv, mul_pow, pow_add]
    field_simp [hz.ne', hlam.ne']
  calc ‖∫ w, s₁⁻¹ • (iteratedFDeriv ℝ m (G_Vi w) (s₁ • EuclideanSpace.single a 1) -
          iteratedFDeriv ℝ m (G_Vi w) 0) -
        s₂⁻¹ • (iteratedFDeriv ℝ m (G_Vi w) (s₂ • EuclideanSpace.single a 1) -
          iteratedFDeriv ℝ m (G_Vi w) 0)‖
      ≤ lam⁻¹ ^ 2 * C_osc := hint_bd
    _ = (nearViPotConst R Z i 0 * 2 * D_osc * (lam⁻¹ ^ 2 * r₀⁻¹ ^ (m + 1)) +
          (2 * nearViPotConst R Z i 2 * 8 * nearViBcoef κ B m m + 4 * K_smul * S_B +
            (4 * K_smul * (nearViPotConst R Z i 1 * 4) +
              2 * nearViPotConst R Z i 1 * 4) * M_bd) *
            (lam⁻¹ ^ 2 * (η * r₀⁻¹ ^ (m + 3)))) * Real.exp (-κ * ‖z‖) := by
        dsimp [C_osc]; ring
    _ ≤ (K_Vi * D_osc * ((r₀ * lam)⁻¹ ^ 2 * r₀⁻¹ ^ m) +
          (K_Vi_step * (1 + M_bd)) *
            ((η / r₀) * (r₀ * lam)⁻¹ ^ 2 * r₀⁻¹ ^ m)) * Real.exp (-κ * ‖z‖) := by
        rw [hrlam_m3]
        have hcv0 := (nearViPotConst_pos R Z i 0).le
        have hK_Vi_nn : 0 ≤ K_Vi := le_trans (by positivity) hK_Vi
        have hexp_nn : 0 ≤ Real.exp (-κ * ‖z‖) := (Real.exp_pos _).le
        have hfac_nn : 0 ≤ (η / r₀) * (r₀ * lam)⁻¹ ^ 2 * r₀⁻¹ ^ m := by positivity
        refine mul_le_mul_of_nonneg_right (add_le_add ?_ ?_) hexp_nn
        · exact mul_le_mul (mul_le_mul_of_nonneg_right hK_Vi hD_osc_nn) hrlam_m1
            (by positivity) (mul_nonneg hK_Vi_nn hD_osc_nn)
        · exact mul_le_mul_of_nonneg_right hcoef hfac_nn
    _ = (K_Vi_step * (1 + M_bd) * (η / r₀) + K_Vi * D_osc) *
          (r₀ * lam)⁻¹ ^ 2 * r₀⁻¹ ^ m * Real.exp (-κ * ‖z‖) := by ring

/-- Regularity, `(r₀ * lam)⁻¹ ^ 2` contraction difference-quotient bound, and Cauchy oscillation
estimate for the near single-particle potential integral `T_Vi` at general positive kernel
parameter `lam`, cutoff radii `δ_ker`, `δ_cut`, and ball radius `ρ`. -/
theorem near_Vi_term_bounds {N M : ℕ} (R : Fin M → EuclideanSpace ℝ (Fin 3))
    (Z : Fin M → ℝ) (i : Fin N) {κ : ℝ} (hκ : 0 < κ)
    {ψ' : Config N → ℂ} (hcont : Continuous ψ')
    {m : ℕ} {B : ℕ → ℝ} (hIH : SingleParticleBound R i κ ψ' m B) :
    ∃ K_Vi > 0, ∃ K_Vi_step > 0,
      ∀ {z : Config N}, 0 < rDist R i z →
        ∀ {lam δ_ker δ_cut ρ : ℝ},
          0 < lam → 0 < δ_ker → 0 < δ_cut → 0 < ρ →
          δ_ker + ρ ≤ δ_cut / 2 → δ_ker + ρ ≤ rDist R i z / 4 → ρ ≤ rDist R i z / 8 →
          let r₀ := rDist R i z
          let g_Vi : Config N → ℂ := fun y ↦
            radialCutoff δ_cut (z - y) • (((particlePotential R Z i y : ℝ) : ℂ) * ψ' y)
          let T_Vi : EuclideanSpace ℝ (Fin 3) → ℂ := fun u ↦
            ∫ w, nearYukawaKernel lam δ_ker w • g_Vi (z - w + particleEmbed i u)
          ContDiffOn ℝ m T_Vi (ball 0 ρ) ∧
          (∀ {M_bd : ℝ}, 0 ≤ M_bd →
            ∀ (a : Fin 3) {s : ℝ}, s ≠ 0 → |s| < ρ →
            (∀ w : Config N, ‖w‖ < δ_ker →
              ‖s⁻¹ • (iteratedFDeriv ℝ m (fun v ↦ ψ' (z - w + particleEmbed i v))
                  (s • EuclideanSpace.single a 1) -
                iteratedFDeriv ℝ m (fun v ↦ ψ' (z - w + particleEmbed i v)) 0)‖ ≤
                M_bd * r₀⁻¹ ^ m * Real.exp (-κ * ‖z‖)) →
            ‖s⁻¹ • (iteratedFDeriv ℝ m T_Vi (s • EuclideanSpace.single a 1) -
                iteratedFDeriv ℝ m T_Vi 0)‖ ≤
              (K_Vi_step + K_Vi * M_bd) * (r₀ * lam)⁻¹ ^ 2 * r₀⁻¹ ^ m * Real.exp (-κ * ‖z‖)) ∧
          (∀ {M_bd D_osc η : ℝ}, 0 ≤ M_bd → 0 ≤ D_osc → 0 < η → 2 * η ≤ ρ →
            (∀ w : Config N, ‖w‖ < δ_ker →
              ∀ a : Fin 3, ∀ s : ℝ, s ≠ 0 → |s| ≤ 2 * η →
              ‖s⁻¹ • (iteratedFDeriv ℝ m (fun v ↦ ψ' (z - w + particleEmbed i v))
                  (s • EuclideanSpace.single a 1) -
                iteratedFDeriv ℝ m (fun v ↦ ψ' (z - w + particleEmbed i v)) 0)‖ ≤
                M_bd * r₀⁻¹ ^ m * Real.exp (-κ * ‖z‖)) →
            (∀ w : Config N, ‖w‖ < δ_ker → ∀ a : Fin 3, ∀ {s₁ s₂ : ℝ},
              s₁ ≠ 0 → s₂ ≠ 0 → |s₁| ≤ η → |s₂| ≤ η →
              ‖s₁⁻¹ • (iteratedFDeriv ℝ m (fun v ↦ ψ' (z - w + particleEmbed i v))
                  (s₁ • EuclideanSpace.single a 1) -
                iteratedFDeriv ℝ m (fun v ↦ ψ' (z - w + particleEmbed i v)) 0) -
                s₂⁻¹ • (iteratedFDeriv ℝ m (fun v ↦ ψ' (z - w + particleEmbed i v))
                  (s₂ • EuclideanSpace.single a 1) -
                iteratedFDeriv ℝ m (fun v ↦ ψ' (z - w + particleEmbed i v)) 0)‖ ≤
                D_osc * r₀⁻¹ ^ m * Real.exp (-κ * ‖z‖)) →
            ∀ (a : Fin 3) {s₁ s₂ : ℝ},
              s₁ ≠ 0 → s₂ ≠ 0 → |s₁| ≤ η → |s₂| ≤ η →
              ‖s₁⁻¹ • (iteratedFDeriv ℝ m T_Vi (s₁ • EuclideanSpace.single a 1) -
                  iteratedFDeriv ℝ m T_Vi 0) -
                s₂⁻¹ • (iteratedFDeriv ℝ m T_Vi (s₂ • EuclideanSpace.single a 1) -
                  iteratedFDeriv ℝ m T_Vi 0)‖ ≤
                (K_Vi_step * (1 + M_bd) * (η / r₀) + K_Vi * D_osc) *
                  (r₀ * lam)⁻¹ ^ 2 * r₀⁻¹ ^ m * Real.exp (-κ * ‖z‖)) := by
  let K_smul := nearViSmulConst m
  let S_A : ℝ := ∑ j ∈ Finset.Ico 1 (m + 2),
    nearViPotConst R Z i j * 2 ^ (j + 1) * nearViBcoef κ B m (m + 1 - j)
  let S_B : ℝ := ∑ j ∈ Finset.Ico 2 (m + 3),
    nearViPotConst R Z i j * 2 ^ (j + 1) * nearViBcoef κ B m (m + 2 - j)
  let K_Vi : ℝ := nearViPotConst R Z i 0 * 2 + 1
  let K_Vi_step : ℝ :=
    nearViPotConst R Z i 1 * 4 * nearViBcoef κ B m m + K_smul * S_A +
      2 * nearViPotConst R Z i 2 * 8 * nearViBcoef κ B m m +
      4 * K_smul * S_B + 4 * K_smul * (nearViPotConst R Z i 1 * 4) +
      2 * nearViPotConst R Z i 1 * 4 + 1
  have hKsmul_nn : 0 ≤ K_smul := nearViSmulConst_nonneg m
  have hCV0 := nearViPotConst_pos R Z i 0
  have hCV1 := nearViPotConst_pos R Z i 1
  have hCV2 := nearViPotConst_pos R Z i 2
  have hBm_nn := nearViBcoef_nonneg hIH m
  have hSA_nn : 0 ≤ S_A := Finset.sum_nonneg fun j _ ↦ by
    have := (nearViPotConst_pos R Z i j).le; have := nearViBcoef_nonneg hIH (m + 1 - j); positivity
  have hSB_nn : 0 ≤ S_B := Finset.sum_nonneg fun j _ ↦ by
    have := (nearViPotConst_pos R Z i j).le; have := nearViBcoef_nonneg hIH (m + 2 - j); positivity
  refine ⟨K_Vi, by positivity, K_Vi_step, by positivity,
    fun {z} hz {lam δ_ker δ_cut ρ} hlam hδ_ker hδ_cut hρ hcut hgeom hρ_le ↦ ?_⟩
  have hcd := (near_Vi_int_cd R Z i hκ hcont hIH hz hlam hδ_ker hδ_cut hρ hcut hgeom hρ_le).2.2.1
  have hK_Vi : nearViPotConst R Z i 0 * 2 ≤ K_Vi := by dsimp [K_Vi]; linarith
  have hK_Vi_step1 : nearViPotConst R Z i 1 * 4 * nearViBcoef κ B m m + K_smul * S_A ≤
      K_Vi_step := by
    have hnn : 0 ≤ 2 * nearViPotConst R Z i 2 * 8 * nearViBcoef κ B m m + 4 * K_smul * S_B +
        4 * K_smul * (nearViPotConst R Z i 1 * 4) + 2 * nearViPotConst R Z i 1 * 4 := by
      positivity
    dsimp [K_Vi_step]; linarith
  have hK_Vi_step2 : 2 * nearViPotConst R Z i 2 * 8 * nearViBcoef κ B m m + 4 * K_smul * S_B +
      4 * K_smul * (nearViPotConst R Z i 1 * 4) + 2 * nearViPotConst R Z i 1 * 4 ≤
      K_Vi_step := by
    have hnn : 0 ≤ nearViPotConst R Z i 1 * 4 * nearViBcoef κ B m m + K_smul * S_A := by
      positivity
    dsimp [K_Vi_step]; linarith
  refine ⟨hcd, ?_, ?_⟩
  · intro M_bd hM_bd_nn a s hs0 hs hM_bd
    exact near_Vi_dq_step R Z i hκ hcont hIH hz hlam hδ_ker hδ_cut hρ hcut hgeom hρ_le
      hK_Vi hK_Vi_step1 hM_bd_nn a hs0 hs hM_bd
  · intro M_bd D_osc η hM_bd_nn hD_osc_nn hη h2η hM_bd hD_osc a s₁ s₂ hs₁0 hs₂0 hs₁ hs₂
    exact near_Vi_osc_step R Z i hκ hcont hIH hz hlam hδ_ker hδ_cut hρ hcut hgeom hρ_le
      hK_Vi hK_Vi_step2 hM_bd_nn hD_osc_nn hη h2η hM_bd hD_osc a hs₁0 hs₂0 hs₁ hs₂

end NearPotentialEstimate

end PaperLib.Analysis.PDE.CoulombEigenfunction
