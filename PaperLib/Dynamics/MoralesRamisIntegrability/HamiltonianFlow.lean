module

public import PaperLib.Dynamics.MoralesRamisIntegrability.HamiltonianVectorField

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Topology.MetricSpace.Thickening

/-!
# Local Complex Hamiltonian Flows and First-Integral Transport Along Curves

This module proves `Dynamics.exists_hamFlow_along_curve`: along any $C^1$ complex-time
reparameterized trajectory $Z : [0, 1] \to \mathbb{C}^n \times \Omega$ of a natural complex
Hamiltonian system $H(p, q) = \frac{1}{2}\sum_j p_j^2 + U(q)$, there exist a local holomorphic
flow $\Phi_t$ around $Z(0)$ and a symplectic fundamental variational matrix $M(t)$ such that
$D\Phi_1(Z(0)) = M(1)$ and $\Phi_1$ locally preserves every complex-meromorphic first integral of
$H$ across the singular locus.

## Main declarations

- `Dynamics.exists_hamFlow_along_curve`: existence of the local holomorphic Hamiltonian flow
  $\Phi_t$, its symplectic variational matrix $M(t)$, and local invariance of every
  complex-meromorphic first integral.
-/

@[expose] public section

namespace Dynamics

open Set Metric Filter
open scoped Topology NNReal Matrix

section HamiltonianFlowTheorem

private lemma hasDerivWithinAt_matToPhaseCLM {n : ℕ}
    {M : ℝ → Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ}
    {M' : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ} {s : Set ℝ} {t : ℝ}
    (hM : ∀ i j, HasDerivWithinAt (fun u ↦ M u i j) (M' i j) s t)
    (v : (Fin n → ℂ) × (Fin n → ℂ)) :
    HasDerivWithinAt (fun u ↦ matToPhaseCLM (M u) v) (matToPhaseCLM M' v) s t := by
  refine HasDerivWithinAt.prodMk ?_ ?_
  · rw [hasDerivWithinAt_pi]
    intro i
    have hsum : HasDerivWithinAt
        (fun u ↦ ∑ j : Fin n ⊕ Fin n, M u (Sum.inl i) j * phaseEquiv n v j)
        (∑ j : Fin n ⊕ Fin n, M' (Sum.inl i) j * phaseEquiv n v j) s t :=
      HasDerivWithinAt.fun_sum fun j _ ↦ (hM (Sum.inl i) j).mul_const (phaseEquiv n v j)
    convert hsum using 1
    · ext u; simp [Matrix.mulVec, dotProduct]
    · simp [Matrix.mulVec, dotProduct]
  · rw [hasDerivWithinAt_pi]
    intro i
    have hsum : HasDerivWithinAt
        (fun u ↦ ∑ j : Fin n ⊕ Fin n, M u (Sum.inr i) j * phaseEquiv n v j)
        (∑ j : Fin n ⊕ Fin n, M' (Sum.inr i) j * phaseEquiv n v j) s t :=
      HasDerivWithinAt.fun_sum fun j _ ↦ (hM (Sum.inr i) j).mul_const (phaseEquiv n v j)
    convert hsum using 1
    · ext u; simp [Matrix.mulVec, dotProduct]
    · simp [Matrix.mulVec, dotProduct]

private lemma symplectic_of_variational_ode {n : ℕ}
    {U : (Fin n → ℂ) → ℂ} {Ω : Set (Fin n → ℂ)}
    (hU : AnalyticOnNhd ℂ U Ω)
    {Z : ℝ → (Fin n → ℂ) × (Fin n → ℂ)} {μ : ℝ → ℂ}
    (hZ_mem : ∀ t ∈ Icc (0 : ℝ) 1, Z t ∈ complexPhaseDomain Ω)
    {M : ℝ → Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ}
    (hM0 : M 0 = 1)
    (hMd : ∀ t ∈ Icc (0 : ℝ) 1, ∀ i j,
      HasDerivWithinAt (fun u ↦ M u i j) ((μ t • hamMatrix U (Z t).2 * M t) i j) (Icc 0 1) t) :
    ∀ t ∈ Icc (0 : ℝ) 1, IsSymplecticMatrix (M t) := by
  have hconst : ∀ i j, ∀ t ∈ Icc (0 : ℝ) 1,
      ((M t)ᵀ * symplecticJ n * M t) i j = ((M 0)ᵀ * symplecticJ n * M 0) i j := by
    intro i j
    refine isConst_Icc_of_hasDerivWithinAt_zero zero_lt_one fun t ht ↦ ?_
    let A := hamMatrix U (Z t).2
    have hMt_d : ∀ a b, HasDerivWithinAt (fun u ↦ (M u)ᵀ a b)
        ((μ t • A * M t)ᵀ a b) (Icc 0 1) t := fun a b ↦ hMd t ht b a
    have hJ_d : ∀ a b, HasDerivWithinAt (fun _ : ℝ ↦ symplecticJ n a b)
        ((0 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ) a b) (Icc 0 1) t :=
      fun a b ↦ hasDerivWithinAt_const t (Icc 0 1) (symplecticJ n a b)
    have h1 := hasDerivWithinAt_mat_mul hMt_d hJ_d
    have h2 := hasDerivWithinAt_mat_mul h1 (hMd t ht) i j
    have hzero : ((μ t • A * M t)ᵀ * symplecticJ n + (M t)ᵀ * 0) * M t +
        (M t)ᵀ * symplecticJ n * (μ t • A * M t) = 0 := by
      have hinf : Aᵀ * symplecticJ n + symplecticJ n * A = 0 :=
        hamMatrix_infinitesimalSymplectic (hU (Z t).2 (mem_complexPhaseDomain_iff.mp (hZ_mem t ht)))
      rw [Matrix.mul_zero, add_zero, Matrix.transpose_mul, Matrix.transpose_smul,
        Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mul, Matrix.smul_mul,
        Matrix.mul_smul, ← smul_add]
      have hfac : (M t)ᵀ * Aᵀ * symplecticJ n * M t + (M t)ᵀ * symplecticJ n * (A * M t) =
          (M t)ᵀ * (Aᵀ * symplecticJ n + symplecticJ n * A) * M t := by
        simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
      rw [hfac, hinf, Matrix.mul_zero, Matrix.zero_mul, smul_zero]
    rwa [hzero] at h2
  intro t ht
  rw [isSymplecticMatrix_iff]
  ext i j
  rw [hconst i j t ht, hM0, Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one]

private lemma hamVec_lip_on_closedBall {n : ℕ}
    {U : (Fin n → ℂ) → ℂ} {Ω : Set (Fin n → ℂ)}
    (hΩ : IsOpen Ω) (hU : AnalyticOnNhd ℂ U Ω)
    {Z : ℝ → (Fin n → ℂ) × (Fin n → ℂ)} {μ : ℝ → ℂ} {δ Bμ BX : ℝ}
    {K : Set ((Fin n → ℂ) × (Fin n → ℂ))}
    (hK_sub : K ⊆ complexPhaseDomain Ω)
    (hball_K : ∀ t ∈ Icc (0 : ℝ) 1, closedBall (Z t) δ ⊆ K)
    (hBμ_ge : 1 ≤ Bμ) (hμ_le : ∀ t ∈ Icc (0 : ℝ) 1, ‖μ t‖ ≤ Bμ)
    (hX_fderiv_le : ∀ x ∈ K, ‖fderiv ℂ (hamVec U) x‖ ≤ BX) :
    ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ closedBall (Z t) δ, ∀ y ∈ closedBall (Z t) δ,
      ‖μ t • hamVec U x - μ t • hamVec U y‖ ≤ (Bμ * BX) * ‖x - y‖ := by
  intro t ht x hx y hy
  rw [← smul_sub, norm_smul]
  have hdiff := (convex_closedBall (Z t) δ).norm_image_sub_le_of_norm_fderiv_le
    (fun w hw ↦ (analyticOnNhd_hamVec hΩ hU w (hK_sub (hball_K t ht hw))).differentiableAt)
    (fun w hw ↦ hX_fderiv_le w (hball_K t ht hw)) hy hx
  calc
    ‖μ t‖ * ‖hamVec U x - hamVec U y‖ ≤ Bμ * (BX * ‖x - y‖) :=
      mul_le_mul (hμ_le t ht) hdiff (norm_nonneg _) (by linarith)
    _ = (Bμ * BX) * ‖x - y‖ := by ring

private lemma hasStrictFDerivAt_flow_of_variational {n : ℕ}
    {U : (Fin n → ℂ) → ℂ} {Ω : Set (Fin n → ℂ)}
    (hΩ : IsOpen Ω) (hU : AnalyticOnNhd ℂ U Ω)
    {Z : ℝ → (Fin n → ℂ) × (Fin n → ℂ)} {μ : ℝ → ℂ} {δ r Bμ BX : ℝ}
    {K : Set ((Fin n → ℂ) × (Fin n → ℂ))}
    (hK_comp : IsCompact K) (hK_sub : K ⊆ complexPhaseDomain Ω)
    (hball_K : ∀ t ∈ Icc (0 : ℝ) 1, closedBall (Z t) δ ⊆ K)
    (hBμ_ge : 1 ≤ Bμ) (hμ_le : ∀ t ∈ Icc (0 : ℝ) 1, ‖μ t‖ ≤ Bμ)
    (hBX_ge : 1 ≤ BX) (hX_fderiv_le : ∀ x ∈ K, ‖fderiv ℂ (hamVec U) x‖ ≤ BX)
    {Φ : ℝ → ((Fin n → ℂ) × (Fin n → ℂ)) → (Fin n → ℂ) × (Fin n → ℂ)}
    (hΦ0 : ∀ z ∈ ball (Z 0) r, Φ 0 z = z)
    (hΦ_ball : ∀ z ∈ ball (Z 0) r, ∀ t ∈ Icc (0 : ℝ) 1, Φ t z ∈ closedBall (Z t) δ)
    (hΦ_d : ∀ z ∈ ball (Z 0) r, ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivWithinAt (fun u ↦ Φ u z) (μ t • hamVec U (Φ t z)) (Icc 0 1) t)
    {z₀ : (Fin n → ℂ) × (Fin n → ℂ)} (hz₀ : z₀ ∈ ball (Z 0) r)
    {M : ℝ → Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ}
    (hM0 : M 0 = 1)
    (hMd : ∀ t ∈ Icc (0 : ℝ) 1, ∀ i j,
      HasDerivWithinAt (fun u ↦ M u i j)
        ((μ t • hamMatrix U (Φ t z₀).2 * M t) i j) (Icc 0 1) t) :
    ∀ t ∈ Icc (0 : ℝ) 1, HasStrictFDerivAt (Φ t) (matToPhaseCLM (M t)) z₀ := by
  let L : ℝ := Bμ * BX
  have hL_ge : 1 ≤ L := by dsimp [L]; nlinarith
  have hL_pos : 0 < L := by linarith
  have hlip_X := hamVec_lip_on_closedBall hΩ hU hK_sub hball_K hBμ_ge hμ_le hX_fderiv_le
  have hΦ_lip : ∀ z₁ ∈ ball (Z 0) r, ∀ z₂ ∈ ball (Z 0) r, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖Φ t z₁ - Φ t z₂‖ ≤ ‖z₁ - z₂‖ * Real.exp L := by
    intro z₁ hz₁ z₂ hz₂ t ht
    have hgron := gronwall_ode_dist (a := 0) (b := 1) hL_pos.le hlip_X
      (hΦ_ball z₁ hz₁) (hΦ_ball z₂ hz₂) (hΦ_d z₁ hz₁) (hΦ_d z₂ hz₂) t ht
    rw [hΦ0 z₁ hz₁, hΦ0 z₂ hz₂, sub_zero] at hgron
    have hexp : Real.exp (L * t) ≤ Real.exp L := Real.exp_le_exp.mpr (by nlinarith [ht.2])
    exact hgron.trans (mul_le_mul_of_nonneg_left hexp (norm_nonneg _))
  have hDX_cont : ContinuousOn (fderiv ℂ (hamVec U)) K :=
    ((analyticOnNhd_hamVec hΩ hU).fderiv_of_isOpen
      (isOpen_complexPhaseDomain hΩ)).continuousOn.mono hK_sub
  have hDX_uc : UniformContinuousOn (fderiv ℂ (hamVec U)) K :=
    hK_comp.uniformContinuousOn_of_continuous hDX_cont
  intro t ht
  rw [HasStrictFDerivAt, hasFDerivAtFilter_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro ε hε
  let η₀ : ℝ := ε * L / (Bμ * Real.exp L * Real.exp L)
  have hη₀_pos : 0 < η₀ := by dsimp [η₀]; positivity
  obtain ⟨ρ₀, hρ₀_pos, hρ₀⟩ :=
    Metric.uniformContinuousOn_iff.mp hDX_uc η₀ hη₀_pos
  obtain ⟨ρ_b, hρ_b_pos, hρ_b⟩ := Metric.isOpen_iff.mp isOpen_ball z₀ hz₀
  let ρ₁ : ℝ := min ρ_b (ρ₀ / (2 * Real.exp L))
  have hρ₁_pos : 0 < ρ₁ := lt_min hρ_b_pos (by positivity)
  have hmem : ball z₀ ρ₁ ×ˢ ball z₀ ρ₁ ∈ 𝓝 (z₀, z₀) := by
    rw [nhds_prod_eq]
    exact Filter.prod_mem_prod (ball_mem_nhds z₀ hρ₁_pos) (ball_mem_nhds z₀ hρ₁_pos)
  filter_upwards [hmem] with ⟨z₁, z₂⟩ ⟨hz₁_ball, hz₂_ball⟩
  have hz₁ : z₁ ∈ ball (Z 0) r := hρ_b (Metric.ball_subset_ball (min_le_left _ _) hz₁_ball)
  have hz₂ : z₂ ∈ ball (Z 0) r := hρ_b (Metric.ball_subset_ball (min_le_left _ _) hz₂_ball)
  let e : ℝ → (Fin n → ℂ) × (Fin n → ℂ) :=
    fun u ↦ Φ u z₁ - Φ u z₂ - matToPhaseCLM (M u) (z₁ - z₂)
  have he0 : ‖e 0‖ = 0 := by
    change ‖Φ 0 z₁ - Φ 0 z₂ - matToPhaseCLM (M 0) (z₁ - z₂)‖ = 0
    rw [hΦ0 z₁ hz₁, hΦ0 z₂ hz₂, hM0, matToPhaseCLM_one, sub_self, norm_zero]
  have he_d : ∀ u ∈ Icc (0 : ℝ) 1,
      HasDerivWithinAt e
        (μ u • (hamVec U (Φ u z₁) - hamVec U (Φ u z₂) -
            matToPhaseCLM (hamMatrix U (Φ u z₀).2) (Φ u z₁ - Φ u z₂)) +
          μ u • matToPhaseCLM (hamMatrix U (Φ u z₀).2) (e u)) (Icc 0 1) u := by
    intro u hu
    have h1 := (hΦ_d z₁ hz₁ u hu).sub (hΦ_d z₂ hz₂ u hu)
    have h2 := hasDerivWithinAt_matToPhaseCLM (hMd u hu) (z₁ - z₂)
    convert h1.sub h2 using 1
    rw [matToPhaseCLM_mul, matToPhaseCLM_smul]
    change μ u • (hamVec U (Φ u z₁) - hamVec U (Φ u z₂) -
        matToPhaseCLM (hamMatrix U (Φ u z₀).2) (Φ u z₁ - Φ u z₂)) +
      μ u • matToPhaseCLM (hamMatrix U (Φ u z₀).2)
        (Φ u z₁ - Φ u z₂ - matToPhaseCLM (M u) (z₁ - z₂)) = _
    simp only [map_sub, smul_sub]
    abel
  have he_cont : ContinuousOn e (Icc 0 1) := fun u hu ↦ (he_d u hu).continuousWithinAt
  let ε_g : ℝ := Bμ * η₀ * Real.exp L * ‖z₁ - z₂‖
  have hgron := norm_le_gronwallBound_of_norm_deriv_right_le (a := 0) (b := 1)
    (δ := 0) (K := L) (ε := ε_g) he_cont
    (fun u hu ↦ by
      have hI : Icc (0 : ℝ) 1 ∈ 𝓝[Ici u] u := by
        rw [mem_nhdsWithin]
        refine ⟨Ioo (-1) 1, isOpen_Ioo, ⟨by linarith [hu.1], hu.2⟩, fun v hv ↦ ?_⟩
        have hv2 : u ≤ v := hv.2
        exact ⟨by linarith [hu.1, hv2], hv.1.2.le⟩
      exact (he_d u ⟨hu.1, hu.2.le⟩).mono_of_mem_nhdsWithin hI)
    (by linarith [he0])
    (fun u hu ↦ by
      have hu' : u ∈ Icc (0 : ℝ) 1 := ⟨hu.1, hu.2.le⟩
      have hΦz₀_K : Φ u z₀ ∈ K := hball_K u hu' (hΦ_ball z₀ hz₀ u hu')
      have hfderiv_eq :
          fderiv ℂ (hamVec U) (Φ u z₀) = matToPhaseCLM (hamMatrix U (Φ u z₀).2) :=
        (hasStrictFDerivAt_hamVec hΩ hU (hK_sub hΦz₀_K)).hasFDerivAt.fderiv
      have hΦ_dist : ∀ z ∈ ball z₀ ρ₁, dist (Φ u z) (Φ u z₀) ≤ ρ₀ / 2 := by
        intro z hz_b
        have hz_r : z ∈ ball (Z 0) r := hρ_b (Metric.ball_subset_ball (min_le_left _ _) hz_b)
        rw [dist_eq_norm]
        have hlt : ‖z - z₀‖ < ρ₀ / (2 * Real.exp L) := by
          rw [← dist_eq_norm]
          exact lt_of_lt_of_le (mem_ball.mp hz_b) (min_le_right _ _)
        calc
          ‖Φ u z - Φ u z₀‖ ≤ ‖z - z₀‖ * Real.exp L :=
            hΦ_lip z hz_r z₀ hz₀ u hu'
          _ ≤ (ρ₀ / (2 * Real.exp L)) * Real.exp L :=
            mul_le_mul_of_nonneg_right hlt.le (Real.exp_pos _).le
          _ = ρ₀ / 2 := by field_simp [(Real.exp_pos L).ne']
      have hrem : ‖hamVec U (Φ u z₁) - hamVec U (Φ u z₂) -
          matToPhaseCLM (hamMatrix U (Φ u z₀).2) (Φ u z₁ - Φ u z₂)‖ ≤
          η₀ * ‖Φ u z₁ - Φ u z₂‖ := by
        rw [← hfderiv_eq]
        let g : ((Fin n → ℂ) × (Fin n → ℂ)) → (Fin n → ℂ) × (Fin n → ℂ) :=
          fun w ↦ hamVec U w - fderiv ℂ (hamVec U) (Φ u z₀) w
        have hconv : Convex ℝ (closedBall (Z u) δ ∩ closedBall (Φ u z₀) (ρ₀ / 2)) :=
          (convex_closedBall (Z u) δ).inter (convex_closedBall (Φ u z₀) (ρ₀ / 2))
        have hg_sub := Convex.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℂ)
          (s := closedBall (Z u) δ ∩ closedBall (Φ u z₀) (ρ₀ / 2)) (f := g) (C := η₀)
          (fun w hw ↦
            ((analyticOnNhd_hamVec hΩ hU w
              (hK_sub (hball_K u hu' hw.1))).differentiableAt.sub
              (fderiv ℂ (hamVec U) (Φ u z₀)).differentiableAt))
          (fun w hw ↦ by
            have hfd_w : HasFDerivAt g
                (fderiv ℂ (hamVec U) w - fderiv ℂ (hamVec U) (Φ u z₀)) w :=
              ((analyticOnNhd_hamVec hΩ hU w
                (hK_sub (hball_K u hu' hw.1))).differentiableAt.hasFDerivAt).sub
                (fderiv ℂ (hamVec U) (Φ u z₀)).hasFDerivAt
            rw [hfd_w.fderiv]
            have hd := hρ₀ w (hball_K u hu' hw.1) (Φ u z₀) hΦz₀_K (by
              have : dist w (Φ u z₀) ≤ ρ₀ / 2 := mem_closedBall.mp hw.2
              linarith)
            rw [dist_eq_norm] at hd
            exact hd.le)
          hconv
          ⟨hΦ_ball z₂ hz₂ u hu', mem_closedBall.mpr (hΦ_dist z₂ hz₂_ball)⟩
          ⟨hΦ_ball z₁ hz₁ u hu', mem_closedBall.mpr (hΦ_dist z₁ hz₁_ball)⟩
        have hgeq : g (Φ u z₁) - g (Φ u z₂) =
            hamVec U (Φ u z₁) - hamVec U (Φ u z₂) -
              fderiv ℂ (hamVec U) (Φ u z₀) (Φ u z₁ - Φ u z₂) := by
          dsimp [g]; rw [map_sub]; abel
        rwa [hgeq] at hg_sub
      have hterm1 : ‖μ u • (hamVec U (Φ u z₁) - hamVec U (Φ u z₂) -
          matToPhaseCLM (hamMatrix U (Φ u z₀).2) (Φ u z₁ - Φ u z₂))‖ ≤ ε_g := by
        rw [norm_smul]
        calc
          ‖μ u‖ * ‖hamVec U (Φ u z₁) - hamVec U (Φ u z₂) -
              matToPhaseCLM (hamMatrix U (Φ u z₀).2) (Φ u z₁ - Φ u z₂)‖
              ≤ Bμ * (η₀ * ‖Φ u z₁ - Φ u z₂‖) :=
                mul_le_mul (hμ_le u hu') hrem (norm_nonneg _) (by linarith)
          _ ≤ Bμ * (η₀ * (‖z₁ - z₂‖ * Real.exp L)) := by
                gcongr; exact hΦ_lip z₁ hz₁ z₂ hz₂ u hu'
          _ = ε_g := by dsimp [ε_g]; ring
      have hterm2 :
          ‖μ u • matToPhaseCLM (hamMatrix U (Φ u z₀).2) (e u)‖ ≤ L * ‖e u‖ := by
        rw [norm_smul, ← hfderiv_eq]
        calc
          ‖μ u‖ * ‖fderiv ℂ (hamVec U) (Φ u z₀) (e u)‖
              ≤ Bμ * (‖fderiv ℂ (hamVec U) (Φ u z₀)‖ * ‖e u‖) :=
                mul_le_mul (hμ_le u hu') (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
                  (by linarith)
          _ ≤ Bμ * (BX * ‖e u‖) := by gcongr; exact hX_fderiv_le _ hΦz₀_K
          _ = L * ‖e u‖ := by dsimp [L]; ring
      calc
        ‖μ u • (hamVec U (Φ u z₁) - hamVec U (Φ u z₂) -
              matToPhaseCLM (hamMatrix U (Φ u z₀).2) (Φ u z₁ - Φ u z₂)) +
            μ u • matToPhaseCLM (hamMatrix U (Φ u z₀).2) (e u)‖
            ≤ ‖μ u • (hamVec U (Φ u z₁) - hamVec U (Φ u z₂) -
                matToPhaseCLM (hamMatrix U (Φ u z₀).2) (Φ u z₁ - Φ u z₂))‖ +
              ‖μ u • matToPhaseCLM (hamMatrix U (Φ u z₀).2) (e u)‖ := norm_add_le _ _
        _ ≤ ε_g + L * ‖e u‖ := add_le_add hterm1 hterm2
        _ = L * ‖e u‖ + ε_g := add_comm _ _)
    t ht
  rw [sub_zero, gronwallBound_of_K_ne_0 hL_pos.ne'] at hgron
  dsimp only at hgron
  rw [zero_mul, zero_add] at hgron
  have hexp_le : Real.exp (L * t) - 1 ≤ Real.exp L := by
    have : Real.exp (L * t) ≤ Real.exp L := Real.exp_le_exp.mpr (by nlinarith [ht.2])
    linarith
  have hε_g_nn : 0 ≤ ε_g / L := by dsimp [ε_g]; positivity
  calc
    ‖e t‖ ≤ ε_g / L * (Real.exp (L * t) - 1) := hgron
    _ ≤ ε_g / L * Real.exp L := mul_le_mul_of_nonneg_left hexp_le hε_g_nn
    _ = ε * ‖z₁ - z₂‖ := by
      dsimp [ε_g, η₀]
      field_simp [hL_pos.ne', (by linarith : Bμ ≠ 0), (Real.exp_pos L).ne']

private lemma firstIntegral_invariance_of_flow {n : ℕ}
    {U : (Fin n → ℂ) → ℂ} {Ω : Set (Fin n → ℂ)}
    (hΩ : IsOpen Ω) (hU : AnalyticOnNhd ℂ U Ω)
    {Z : ℝ → (Fin n → ℂ) × (Fin n → ℂ)} {μ : ℝ → ℂ} {r L : ℝ}
    (hr : 0 < r)
    (hZ_mem : ∀ t ∈ Icc (0 : ℝ) 1, Z t ∈ complexPhaseDomain Ω)
    (hZ_cont : ContinuousOn Z (Icc (0 : ℝ) 1))
    {Φ : ℝ → ((Fin n → ℂ) × (Fin n → ℂ)) → (Fin n → ℂ) × (Fin n → ℂ)}
    (hΦZ : ∀ t ∈ Icc (0 : ℝ) 1, Φ t (Z 0) = Z t)
    (hΦ0 : ∀ z ∈ ball (Z 0) r, Φ 0 z = z)
    (hΦ_lip : ∀ z₁ ∈ ball (Z 0) r, ∀ z₂ ∈ ball (Z 0) r, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖Φ t z₁ - Φ t z₂‖ ≤ ‖z₁ - z₂‖ * Real.exp L)
    (hΦ_d : ∀ z ∈ ball (Z 0) r, ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivWithinAt (fun u ↦ Φ u z) (μ t • hamVec U (Φ t z)) (Icc 0 1) t)
    (hΦ_hol : ∀ z ∈ ball (Z 0) r, ∀ t ∈ Icc (0 : ℝ) 1, DifferentiableAt ℂ (Φ t) z)
    (hΦ_gl : ∀ t ∈ Icc (0 : ℝ) 1, ∃ A : GL (Fin n ⊕ Fin n) ℂ,
      HasStrictFDerivAt (Φ t) (matToPhaseCLM A.val) (Z 0))
    {F : ((Fin n → ℂ) × (Fin n → ℂ)) → ℂ}
    {R : Set ((Fin n → ℂ) × (Fin n → ℂ))}
    (hFI : IsComplexMeromorphicFirstIntegral (naturalHamiltonian U) F (complexPhaseDomain Ω) R) :
    ∀ᶠ z in 𝓝 (Z 0), z ∈ R → Φ 1 z ∈ R → F (Φ 1 z) = F z := by
  let P_inv : ℝ → Prop := fun t ↦
    ∀ᶠ z in 𝓝 (Z 0), z ∈ R → Φ t z ∈ R → F (Φ t z) = F z
  have hP0 : P_inv 0 := by
    filter_upwards [ball_mem_nhds (Z 0) hr] with z hz _ _
    rw [hΦ0 z hz]
  have hlocal : ∀ t₀ ∈ Icc (0 : ℝ) 1, ∃ δ > 0,
      ∀ t ∈ Icc (0 : ℝ) 1 ∩ ball t₀ δ, P_inv t ↔ P_inv t₀ := by
    intro t₀ ht₀
    obtain ⟨W, P, Q, hW_open, hZt₀W, hW_sub, hP, hQ, hPQ⟩ :=
      hFI.meromorphicOn.2.2.2.2 (Z t₀) (hZ_mem t₀ ht₀)
    obtain ⟨εW, hεW_pos, hεW⟩ := Metric.isOpen_iff.mp hW_open (Z t₀) hZt₀W
    obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ :=
      Metric.continuousWithinAt_iff.mp (hZ_cont t₀ ht₀) (εW / 2) (half_pos hεW_pos)
    let ρ : ℝ := min r ((εW / 2) / Real.exp L)
    have hρ_pos : 0 < ρ := lt_min hr (by positivity)
    have hΦ_in_W :
        ∀ t ∈ Icc (0 : ℝ) 1 ∩ ball t₀ δ₁, ∀ z ∈ ball (Z 0) ρ, Φ t z ∈ W := by
      intro t ht z hz
      apply hεW
      rw [mem_ball]
      have h1 : dist (Φ t z) (Z t) < εW / 2 := by
        rw [← hΦZ t ht.1, dist_eq_norm]
        have hz_r : z ∈ ball (Z 0) r := Metric.ball_subset_ball (min_le_left _ _) hz
        have hlt : ‖z - Z 0‖ < (εW / 2) / Real.exp L := by
          rw [← dist_eq_norm]
          exact lt_of_lt_of_le (mem_ball.mp hz) (min_le_right _ _)
        calc
          ‖Φ t z - Φ t (Z 0)‖ ≤ ‖z - Z 0‖ * Real.exp L :=
            hΦ_lip z hz_r (Z 0) (mem_ball_self hr) t ht.1
          _ < ((εW / 2) / Real.exp L) * Real.exp L :=
            mul_lt_mul_of_pos_right hlt (Real.exp_pos L)
          _ = εW / 2 := div_mul_cancel₀ _ (Real.exp_pos L).ne'
      have h2 : dist (Z t) (Z t₀) < εW / 2 := hδ₁ ht.1 (mem_ball.mp ht.2)
      linarith [dist_triangle (Φ t z) (Z t) (Z t₀)]
    obtain ⟨A₀, hA₀⟩ := hΦ_gl t₀ ht₀
    have hA₀_cle : HasStrictFDerivAt (Φ t₀) ((glToPhaseCLE A₀ : _ →L[ℂ] _)) (Z 0) := by
      rwa [← glToPhaseCLE_toCLM A₀] at hA₀
    let e₀ := hA₀_cle.toOpenPartialHomeomorph (Φ t₀)
    obtain ⟨ρ₀, hρ₀_pos, hρ₀_sub⟩ := Metric.isOpen_iff.mp
      (isOpen_ball.inter e₀.open_source) (Z 0)
      ⟨mem_ball_self hρ_pos, hA₀_cle.mem_toOpenPartialHomeomorph_source⟩
    have hRne := open_preimage_nonempty_of_equiv hFI.meromorphicOn.isOpen_regularLocus
      hFI.meromorphicOn.subset_closure hA₀_cle isOpen_ball ⟨Z 0, mem_ball_self hρ₀_pos⟩
      (fun z hz ↦ (hρ₀_sub hz).2)
      (by
        rintro _ ⟨z, hz, rfl⟩
        exact hW_sub (hΦ_in_W t₀ ⟨ht₀, mem_ball_self hδ₁_pos⟩ z (hρ₀_sub hz).1))
    obtain ⟨zstar, hzstar_b, hzstar_R⟩ := hRne.2
    have hzstar_ρ : zstar ∈ ball (Z 0) ρ := (hρ₀_sub hzstar_b).1
    have hzstar_r : zstar ∈ ball (Z 0) r := Metric.ball_subset_ball (min_le_left _ _) hzstar_ρ
    have hQzstar : Q (Φ t₀ zstar) ≠ 0 :=
      (hPQ (Φ t₀ zstar)
        ⟨hΦ_in_W t₀ ⟨ht₀, mem_ball_self hδ₁_pos⟩ zstar hzstar_ρ, hzstar_R⟩).1
    have hQ_open : IsOpen {x ∈ W | Q x ≠ 0} :=
      hQ.continuousOn.isOpen_inter_preimage hW_open isOpen_ne
    obtain ⟨εQ, hεQ_pos, hεQ⟩ := Metric.isOpen_iff.mp hQ_open (Φ t₀ zstar)
      ⟨hΦ_in_W t₀ ⟨ht₀, mem_ball_self hδ₁_pos⟩ zstar hzstar_ρ, hQzstar⟩
    have hΦzstar_cont : ContinuousOn (fun u ↦ Φ u zstar) (Icc 0 1) :=
      fun u hu ↦ (hΦ_d zstar hzstar_r u hu).continuousWithinAt
    obtain ⟨δ₂, hδ₂_pos, hδ₂⟩ :=
      Metric.continuousWithinAt_iff.mp (hΦzstar_cont t₀ ht₀) (εQ / 2) (half_pos hεQ_pos)
    let δ : ℝ := min δ₁ δ₂
    have hδ_pos : 0 < δ := lt_min hδ₁_pos hδ₂_pos
    obtain ⟨ρ_s, hρ_s_pos, hρ_s_sub⟩ := Metric.isOpen_iff.mp isOpen_ball zstar hzstar_ρ
    let ρstar : ℝ := min ρ_s ((εQ / 2) / Real.exp L)
    have hρstar_pos : 0 < ρstar := lt_min hρ_s_pos (by positivity)
    have hQ_ne :
        ∀ t ∈ Icc (0 : ℝ) 1 ∩ ball t₀ δ,
          ∀ z ∈ ball zstar ρstar, Q (Φ t z) ≠ 0 := by
      intro t ht z hz
      have hz_ρ : z ∈ ball (Z 0) ρ := hρ_s_sub (Metric.ball_subset_ball (min_le_left _ _) hz)
      have hz_r : z ∈ ball (Z 0) r := Metric.ball_subset_ball (min_le_left _ _) hz_ρ
      have h1 : dist (Φ t z) (Φ t zstar) < εQ / 2 := by
        rw [dist_eq_norm]
        have hlt : ‖z - zstar‖ < (εQ / 2) / Real.exp L := by
          rw [← dist_eq_norm]
          exact lt_of_lt_of_le (mem_ball.mp hz) (min_le_right _ _)
        calc
          ‖Φ t z - Φ t zstar‖ ≤ ‖z - zstar‖ * Real.exp L :=
            hΦ_lip z hz_r zstar hzstar_r t ht.1
          _ < ((εQ / 2) / Real.exp L) * Real.exp L :=
            mul_lt_mul_of_pos_right hlt (Real.exp_pos L)
          _ = εQ / 2 := div_mul_cancel₀ _ (Real.exp_pos L).ne'
      have h2 : dist (Φ t zstar) (Φ t₀ zstar) < εQ / 2 :=
        hδ₂ ht.1 (lt_of_lt_of_le (mem_ball.mp ht.2) (min_le_right _ _))
      have htri : dist (Φ t z) (Φ t₀ zstar) < εQ := by
        linarith [dist_triangle (Φ t z) (Φ t zstar) (Φ t₀ zstar)]
      exact (hεQ (mem_ball.mpr htri)).2
    have hsame_t : ∀ t ∈ Icc (0 : ℝ) 1 ∩ ball t₀ δ,
        ∀ᶠ z in 𝓝 (Z 0),
          Φ t₀ z ∈ R → Φ t z ∈ R → F (Φ t z) = F (Φ t₀ z) := by
      intro t ht
      have hnum_zero : ∀ z ∈ ball (Z 0) ρ,
          P (Φ t z) * Q (Φ t₀ z) - P (Φ t₀ z) * Q (Φ t z) = 0 := by
        have hg_diff : DifferentiableOn ℂ
            (fun z ↦ P (Φ t z) * Q (Φ t₀ z) - P (Φ t₀ z) * Q (Φ t z))
            (ball (Z 0) ρ) := by
          intro z hz
          have hz_r : z ∈ ball (Z 0) r := Metric.ball_subset_ball (min_le_left _ _) hz
          have ht1 : t ∈ Icc (0 : ℝ) 1 ∩ ball t₀ δ₁ :=
            ⟨ht.1, Metric.ball_subset_ball (min_le_left _ _) ht.2⟩
          have ht01 : t₀ ∈ Icc (0 : ℝ) 1 ∩ ball t₀ δ₁ :=
            ⟨ht₀, mem_ball_self hδ₁_pos⟩
          have hPt := (hP _ (hΦ_in_W t ht1 z hz)).differentiableAt.comp z (hΦ_hol z hz_r t ht.1)
          have hQt₀ :=
            (hQ _ (hΦ_in_W t₀ ht01 z hz)).differentiableAt.comp z (hΦ_hol z hz_r t₀ ht₀)
          have hPt₀ :=
            (hP _ (hΦ_in_W t₀ ht01 z hz)).differentiableAt.comp z (hΦ_hol z hz_r t₀ ht₀)
          have hQt := (hQ _ (hΦ_in_W t ht1 z hz)).differentiableAt.comp z (hΦ_hol z hz_r t ht.1)
          exact ((hPt.mul hQt₀).sub (hPt₀.mul hQt)).differentiableWithinAt
        refine analytic_ball_zero_of_open_subset hg_diff isOpen_ball
          (fun z hz ↦ hρ_s_sub (Metric.ball_subset_ball (min_le_left _ _) hz))
          ⟨zstar, mem_ball_self hρstar_pos⟩ fun z hz ↦ ?_
        have hz_ρ : z ∈ ball (Z 0) ρ := hρ_s_sub (Metric.ball_subset_ball (min_le_left _ _) hz)
        have hz_r : z ∈ ball (Z 0) r := Metric.ball_subset_ball (min_le_left _ _) hz_ρ
        let a := min t₀ t
        let b := max t₀ t
        have hab_sub : Icc a b ⊆ Icc (0 : ℝ) 1 ∩ ball t₀ δ := by
          intro u hu
          refine ⟨⟨le_trans (le_min ht₀.1 ht.1.1) hu.1,
            le_trans hu.2 (max_le ht₀.2 ht.1.2)⟩, ?_⟩
          rw [Metric.mem_ball, Real.dist_eq]
          have ht_dist : |t - t₀| < δ := by simpa [Real.dist_eq] using mem_ball.mp ht.2
          rw [abs_lt] at ht_dist ⊢
          rcases le_total t₀ t with hle | hle
          · have ha_eq : a = t₀ := min_eq_left hle
            have hb_eq : b = t := max_eq_right hle
            have hu1 : t₀ ≤ u := ha_eq ▸ hu.1
            have hu2 : u ≤ t := hb_eq ▸ hu.2
            constructor <;> linarith
          · have ha_eq : a = t := min_eq_right hle
            have hb_eq : b = t₀ := max_eq_left hle
            have hu1 : t ≤ u := ha_eq ▸ hu.1
            have hu2 : u ≤ t₀ := hb_eq ▸ hu.2
            constructor <;> linarith
        have hquo_d : ∀ u ∈ Icc a b,
            HasDerivWithinAt (fun s ↦ P (Φ s z) / Q (Φ s z)) 0 (Icc a b) u := by
          intro u hu
          have hu_in := hab_sub hu
          have hu1 : u ∈ Icc (0 : ℝ) 1 ∩ ball t₀ δ₁ :=
            ⟨hu_in.1, Metric.ball_subset_ball (min_le_left _ _) hu_in.2⟩
          have hΦuW : Φ u z ∈ W := hΦ_in_W u hu1 z hz_ρ
          have hP_f : HasFDerivAt P ((fderiv ℂ P (Φ u z)).restrictScalars ℝ) (Φ u z) :=
            (hP (Φ u z) hΦuW).differentiableAt.hasFDerivAt.restrictScalars ℝ
          have hP_comp : HasDerivWithinAt (fun s ↦ P (Φ s z))
              (fderiv ℂ P (Φ u z) (μ u • hamVec U (Φ u z))) (Icc a b) u := by
            have h := hP_f.comp_hasDerivWithinAt u
              ((hΦ_d z hz_r u hu_in.1).mono fun s hs ↦ (hab_sub hs).1)
            simpa [Function.comp_def] using h
          have hQ_f : HasFDerivAt Q ((fderiv ℂ Q (Φ u z)).restrictScalars ℝ) (Φ u z) :=
            (hQ (Φ u z) hΦuW).differentiableAt.hasFDerivAt.restrictScalars ℝ
          have hQ_comp : HasDerivWithinAt (fun s ↦ Q (Φ s z))
              (fderiv ℂ Q (Φ u z) (μ u • hamVec U (Φ u z))) (Icc a b) u := by
            have h := hQ_f.comp_hasDerivWithinAt u
              ((hΦ_d z hz_r u hu_in.1).mono fun s hs ↦ (hab_sub hs).1)
            simpa [Function.comp_def] using h
          have hdiv := hP_comp.div hQ_comp (hQ_ne u hu_in z hz)
          have hnum0 : (fderiv ℂ P (Φ u z) (μ u • hamVec U (Φ u z)) * Q (Φ u z) -
              P (Φ u z) * fderiv ℂ Q (Φ u z) (μ u • hamVec U (Φ u z))) /
              Q (Φ u z) ^ 2 = 0 := by
            have hpoiss := meromorphic_poisson_num_eq_zero hΩ hU hFI hW_open hW_sub hP hQ hPQ
              (Φ u z) hΦuW
            simp only [map_smul, smul_eq_mul]
            have hfac : μ u * fderiv ℂ P (Φ u z) (hamVec U (Φ u z)) * Q (Φ u z) -
                P (Φ u z) * (μ u * fderiv ℂ Q (Φ u z) (hamVec U (Φ u z))) =
                μ u * (Q (Φ u z) * fderiv ℂ P (Φ u z) (hamVec U (Φ u z)) -
                  P (Φ u z) * fderiv ℂ Q (Φ u z) (hamVec U (Φ u z))) := by ring
            rw [hfac, hpoiss, mul_zero, zero_div]
          rwa [hnum0] at hdiv
        have hquo_eq : P (Φ t z) / Q (Φ t z) = P (Φ t₀ z) / Q (Φ t₀ z) := by
          by_cases hteq : t = t₀
          · rw [hteq]
          · have hab : a < b := by
              dsimp [a, b]
              rcases lt_or_gt_of_ne hteq with hlt | hgt
              · rw [min_eq_right hlt.le, max_eq_left hlt.le]; exact hlt
              · rw [min_eq_left hgt.le, max_eq_right hgt.le]; exact hgt
            have hc1 := isConst_Icc_of_hasDerivWithinAt_zero hab hquo_d t
              ⟨min_le_right _ _, le_max_right _ _⟩
            have hc2 := isConst_Icc_of_hasDerivWithinAt_zero hab hquo_d t₀
              ⟨min_le_left _ _, le_max_left _ _⟩
            rw [hc1, hc2]
        have hQt : Q (Φ t z) ≠ 0 := hQ_ne t ht z hz
        have hQt₀ : Q (Φ t₀ z) ≠ 0 := hQ_ne t₀ ⟨ht₀, mem_ball_self hδ_pos⟩ z hz
        rw [div_eq_div_iff hQt hQt₀] at hquo_eq
        exact sub_eq_zero.mpr hquo_eq
      filter_upwards [ball_mem_nhds (Z 0) hρ_pos] with z hz ht₀R htR
      have ht1 : t ∈ Icc (0 : ℝ) 1 ∩ ball t₀ δ₁ :=
        ⟨ht.1, Metric.ball_subset_ball (min_le_left _ _) ht.2⟩
      have ht01 : t₀ ∈ Icc (0 : ℝ) 1 ∩ ball t₀ δ₁ :=
        ⟨ht₀, mem_ball_self hδ₁_pos⟩
      have h1 := hPQ (Φ t₀ z) ⟨hΦ_in_W t₀ ht01 z hz, ht₀R⟩
      have h2 := hPQ (Φ t z) ⟨hΦ_in_W t ht1 z hz, htR⟩
      have hnz : P (Φ t z) * Q (Φ t₀ z) = P (Φ t₀ z) * Q (Φ t z) :=
        sub_eq_zero.mp (hnum_zero z hz)
      have hmul : (Q (Φ t₀ z) * Q (Φ t z)) * F (Φ t z) =
          (Q (Φ t₀ z) * Q (Φ t z)) * F (Φ t₀ z) := by
        calc
          (Q (Φ t₀ z) * Q (Φ t z)) * F (Φ t z)
              = (Q (Φ t z) * F (Φ t z)) * Q (Φ t₀ z) := by ring
          _ = P (Φ t z) * Q (Φ t₀ z) := by rw [h2.2]
          _ = P (Φ t₀ z) * Q (Φ t z) := hnz
          _ = (Q (Φ t₀ z) * F (Φ t₀ z)) * Q (Φ t z) := by rw [h1.2]
          _ = (Q (Φ t₀ z) * Q (Φ t z)) * F (Φ t₀ z) := by ring
      exact mul_left_cancel₀ (mul_ne_zero h1.1 h2.1) hmul
    refine ⟨δ, hδ_pos, fun t ht ↦ ?_⟩
    obtain ⟨At, hAt⟩ := hΦ_gl t ht.1
    have hid_d : HasStrictFDerivAt (id : ((Fin n → ℂ) × (Fin n → ℂ)) → _)
        (matToPhaseCLM (1 : GL (Fin n ⊕ Fin n) ℂ).val) (Z 0) := by
      have h1 : matToPhaseCLM (1 : GL (Fin n ⊕ Fin n) ℂ).val =
          ContinuousLinearMap.id ℂ ((Fin n → ℂ) × (Fin n → ℂ)) := by
        apply ContinuousLinearMap.ext; intro v; exact matToPhaseCLM_one v
      rw [h1]; exact hasStrictFDerivAt_id (Z 0)
    have hhol_id :
        ∀ᶠ z in 𝓝 (Z 0),
          DifferentiableAt ℂ (id : ((Fin n → ℂ) × (Fin n → ℂ)) → _) z :=
      Filter.Eventually.of_forall fun _ ↦ differentiableAt_id
    have hhol_t₀ : ∀ᶠ z in 𝓝 (Z 0), DifferentiableAt ℂ (Φ t₀) z :=
      Filter.eventually_of_mem (ball_mem_nhds (Z 0) hr) fun z hz ↦ hΦ_hol z hz t₀ ht₀
    have hhol_t : ∀ᶠ z in 𝓝 (Z 0), DifferentiableAt ℂ (Φ t) z :=
      Filter.eventually_of_mem (ball_mem_nhds (Z 0) hr) fun z hz ↦ hΦ_hol z hz t ht.1
    have hsym :
        ∀ᶠ z in 𝓝 (Z 0),
          Φ t z ∈ R → Φ t₀ z ∈ R → F (Φ t₀ z) = F (Φ t z) := by
      filter_upwards [hsame_t t ht] with z hz htR ht₀R
      exact (hz ht₀R htR).symm
    constructor
    · intro hPt
      exact meromorphic_eq_trans (isOpen_complexPhaseDomain hΩ) hFI.meromorphicOn
        (hZ_mem 0 ⟨le_rfl, zero_le_one⟩) (by rw [hΦZ t ht.1]; exact hZ_mem t ht.1)
        (by rw [hΦZ t₀ ht₀]; exact hZ_mem t₀ ht₀)
        hid_d hAt hA₀ hhol_id hhol_t₀ hPt hsym
    · intro hPt₀
      exact meromorphic_eq_trans (isOpen_complexPhaseDomain hΩ) hFI.meromorphicOn
        (hZ_mem 0 ⟨le_rfl, zero_le_one⟩) (by rw [hΦZ t₀ ht₀]; exact hZ_mem t₀ ht₀)
        (by rw [hΦZ t ht.1]; exact hZ_mem t ht.1)
        hid_d hA₀ hAt hhol_id hhol_t hPt₀ (hsame_t t ht)
  let U₁ : Set ℝ := {t : ℝ | ∃ ε > 0, ∀ u ∈ Icc (0 : ℝ) 1 ∩ ball t ε, P_inv u}
  let U₂ : Set ℝ := {t : ℝ | ∃ ε > 0, ∀ u ∈ Icc (0 : ℝ) 1 ∩ ball t ε, ¬ P_inv u}
  have hU₁_open : IsOpen U₁ := by
    rw [Metric.isOpen_iff]
    rintro t ⟨ε, hε, ht⟩
    refine ⟨ε / 2, half_pos hε,
      fun s hs ↦ ⟨ε / 2, half_pos hε, fun u hu ↦ ht u ⟨hu.1, ?_⟩⟩⟩
    have hu2 : dist u s < ε / 2 := mem_ball.mp hu.2
    rw [mem_ball] at hs ⊢; linarith [dist_triangle u s t]
  have hU₂_open : IsOpen U₂ := by
    rw [Metric.isOpen_iff]
    rintro t ⟨ε, hε, ht⟩
    refine ⟨ε / 2, half_pos hε,
      fun s hs ↦ ⟨ε / 2, half_pos hε, fun u hu ↦ ht u ⟨hu.1, ?_⟩⟩⟩
    have hu2 : dist u s < ε / 2 := mem_ball.mp hu.2
    rw [mem_ball] at hs ⊢; linarith [dist_triangle u s t]
  have hcover : Icc (0 : ℝ) 1 ⊆ U₁ ∪ U₂ := by
    intro t ht
    obtain ⟨δ, hδ, hiff⟩ := hlocal t ht
    by_cases hPt : P_inv t
    · exact Or.inl ⟨δ, hδ, fun u hu ↦ (hiff u hu).mpr hPt⟩
    · exact Or.inr ⟨δ, hδ, fun u hu ↦ fun hPu ↦ hPt ((hiff u hu).mp hPu)⟩
  have h0U₁ : (0 : ℝ) ∈ Icc (0 : ℝ) 1 ∩ U₁ := by
    obtain ⟨δ, hδ, hiff⟩ := hlocal 0 ⟨le_rfl, zero_le_one⟩
    exact ⟨⟨le_rfl, zero_le_one⟩, δ, hδ, fun u hu ↦ (hiff u hu).mpr hP0⟩
  by_contra hnot1
  obtain ⟨δ₁, hδ₁, hiff₁⟩ := hlocal 1 ⟨zero_le_one, le_rfl⟩
  have h1U₂ : (1 : ℝ) ∈ Icc (0 : ℝ) 1 ∩ U₂ :=
    ⟨⟨zero_le_one, le_rfl⟩, δ₁, hδ₁, fun u hu hPu ↦ hnot1 ((hiff₁ u hu).mp hPu)⟩
  obtain ⟨t, htI, ⟨ε₁, hε₁, h1⟩, ⟨ε₂, hε₂, h2⟩⟩ :=
    isPreconnected_Icc U₁ U₂ hU₁_open hU₂_open hcover ⟨0, h0U₁⟩ ⟨1, h1U₂⟩
  exact h2 t ⟨htI, mem_ball_self hε₂⟩ (h1 t ⟨htI, mem_ball_self hε₁⟩)

/-- Local complex Hamiltonian flow and symplectic variational transport along any $C^1$
complex-time-reparameterized trajectory $Z : [0, 1] \to \mathbb{C}^n \times \Omega$ solving
$\dot{Z}(t) = \mu(t) X_H(Z(t))$: produces a holomorphic local flow $\Phi_t$ around $Z(0)$, its
symplectic fundamental variational matrix $M(t)$, and local invariance of every complex-meromorphic
first integral of $H$. -/
theorem exists_hamFlow_along_curve {n : ℕ}
    {U : (Fin n → ℂ) → ℂ} {Ω : Set (Fin n → ℂ)}
    (hΩ : IsOpen Ω) (hU : AnalyticOnNhd ℂ U Ω)
    {Z : ℝ → (Fin n → ℂ) × (Fin n → ℂ)} {μ : ℝ → ℂ}
    (hμ : ContinuousOn μ (Icc (0 : ℝ) 1))
    (hZ_mem : ∀ t ∈ Icc (0 : ℝ) 1, Z t ∈ complexPhaseDomain Ω)
    (hZ_d : ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivWithinAt Z (μ t • hamVec U (Z t)) (Icc 0 1) t) :
    ∃ (r : ℝ)
      (Φ : ℝ → ((Fin n → ℂ) × (Fin n → ℂ)) → (Fin n → ℂ) × (Fin n → ℂ))
      (M : ℝ → Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ),
      0 < r ∧
      (∀ t ∈ Icc (0 : ℝ) 1, Φ t (Z 0) = Z t) ∧
      (∀ z ∈ ball (Z 0) r, Φ 0 z = z) ∧
      (∀ z ∈ ball (Z 0) r, DifferentiableAt ℂ (Φ 1) z) ∧
      HasStrictFDerivAt (Φ 1) (matToPhaseCLM (M 1)) (Z 0) ∧
      M 0 = 1 ∧
      (∀ t ∈ Icc (0 : ℝ) 1, ∀ i j,
        HasDerivWithinAt (fun u ↦ M u i j)
          ((μ t • hamMatrix U (Z t).2 * M t) i j) (Icc 0 1) t) ∧
      IsSymplecticMatrix (M 1) ∧
      ∀ {F : ((Fin n → ℂ) × (Fin n → ℂ)) → ℂ}
        {R : Set ((Fin n → ℂ) × (Fin n → ℂ))},
        IsComplexMeromorphicFirstIntegral (naturalHamiltonian U) F (complexPhaseDomain Ω) R →
        ∀ᶠ z in 𝓝 (Z 0), z ∈ R → Φ 1 z ∈ R → F (Φ 1 z) = F z := by
  have hZ_cont : ContinuousOn Z (Icc (0 : ℝ) 1) := fun t ht ↦ (hZ_d t ht).continuousWithinAt
  have hS_comp : IsCompact (Z '' Icc (0 : ℝ) 1) := isCompact_Icc.image_of_continuousOn hZ_cont
  have hS_sub : Z '' Icc (0 : ℝ) 1 ⊆ complexPhaseDomain Ω := by
    rintro _ ⟨t, ht, rfl⟩; exact hZ_mem t ht
  obtain ⟨δ₁, hδ₁_pos, hδ₁_sub⟩ :=
    hS_comp.exists_cthickening_subset_open (isOpen_complexPhaseDomain hΩ) hS_sub
  obtain ⟨δ₂, hδ₂_pos, hδ₂_comp⟩ := hS_comp.exists_isCompact_cthickening
  let δ : ℝ := min δ₁ δ₂
  have hδ_pos : 0 < δ := lt_min hδ₁_pos hδ₂_pos
  let K : Set ((Fin n → ℂ) × (Fin n → ℂ)) := cthickening δ (Z '' Icc (0 : ℝ) 1)
  have hK_comp : IsCompact K :=
    hδ₂_comp.of_isClosed_subset isClosed_cthickening (cthickening_mono (min_le_right _ _) _)
  have hK_sub : K ⊆ complexPhaseDomain Ω :=
    (cthickening_mono (min_le_left _ _) _).trans hδ₁_sub
  have hball_K : ∀ t ∈ Icc (0 : ℝ) 1, closedBall (Z t) δ ⊆ K := fun t ht ↦
    closedBall_subset_cthickening (mem_image_of_mem Z ht) δ
  obtain ⟨Bμ₀, hBμ₀⟩ := isCompact_Icc.exists_bound_of_continuousOn hμ
  let Bμ : ℝ := max Bμ₀ 1
  have hBμ_ge : 1 ≤ Bμ := le_max_right _ _
  have hμ_le : ∀ t ∈ Icc (0 : ℝ) 1, ‖μ t‖ ≤ Bμ :=
    fun t ht ↦ (hBμ₀ t ht).trans (le_max_left _ _)
  have hhamVec_df :=
    ((analyticOnNhd_hamVec hΩ hU).fderiv_of_isOpen (isOpen_complexPhaseDomain hΩ)).continuousOn
  obtain ⟨BX₀, hBX₀⟩ := hK_comp.exists_bound_of_continuousOn (hhamVec_df.mono hK_sub)
  let BX : ℝ := max BX₀ 1
  have hBX_ge : 1 ≤ BX := le_max_right _ _
  have hX_fderiv_le : ∀ x ∈ K, ‖fderiv ℂ (hamVec U) x‖ ≤ BX :=
    fun x hx ↦ (hBX₀ x hx).trans (le_max_left _ _)
  obtain ⟨BM₀, hBM₀⟩ := hK_comp.exists_bound_of_continuousOn
    ((analyticOnNhd_hamVec hΩ hU).continuousOn.mono hK_sub)
  let BM : ℝ := max BM₀ 1
  have hBM_ge : 1 ≤ BM := le_max_right _ _
  have hX_le : ∀ x ∈ K, ‖hamVec U x‖ ≤ BM :=
    fun x hx ↦ (hBM₀ x hx).trans (le_max_left _ _)
  let L_nn : ℝ≥0 := ⟨Bμ * BX, by positivity⟩
  let K_nn : ℝ≥0 := ⟨Bμ * BM, by positivity⟩
  have hlip_X := hamVec_lip_on_closedBall hΩ hU hK_sub hball_K hBμ_ge hμ_le hX_fderiv_le
  have hZ_uc : UniformContinuousOn Z (Icc (0 : ℝ) 1) :=
    isCompact_Icc.uniformContinuousOn_of_continuous hZ_cont
  obtain ⟨ηZ, hηZ_pos, hηZ⟩ :=
    Metric.uniformContinuousOn_iff.mp hZ_uc (δ / 4) (by positivity)
  obtain ⟨N₀, hN₀⟩ := exists_nat_ge (max (1 / ηZ) (2 * (K_nn : ℝ) / δ))
  let N : ℕ := N₀ + 1
  have hN_pos : 0 < N := Nat.succ_pos N₀
  have hN_real : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN_pos
  have hN_gt : max (1 / ηZ) (2 * (K_nn : ℝ) / δ) < (N : ℝ) := by
    have : (N₀ : ℝ) < (N : ℝ) := by exact_mod_cast Nat.lt_succ_self N₀
    linarith
  have hZ_osc : ∀ j : ℕ, j < N → ∀ t ∈ Icc ((j : ℝ) / N) (((j + 1 : ℕ) : ℝ) / N),
      dist (Z t) (Z ((j : ℝ) / N)) ≤ δ / 4 := by
    intro j hj t ht
    have h0j : 0 ≤ (j : ℝ) / N := by positivity
    have hj1 : ((j + 1 : ℕ) : ℝ) / N ≤ 1 := by
      rw [div_le_one hN_real]; exact_mod_cast hj
    have hj_le : (j : ℝ) / N ≤ ((j + 1 : ℕ) : ℝ) / N := by
      gcongr; exact_mod_cast Nat.le_succ j
    have hdist_t : dist t ((j : ℝ) / N) < ηZ := by
      rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr ht.1)]
      have h1 : t - (j : ℝ) / N ≤ 1 / (N : ℝ) := by
        have hdiff : ((j + 1 : ℕ) : ℝ) / N - (j : ℝ) / N = 1 / (N : ℝ) := by
          push_cast; field_simp [hN_real.ne']; ring
        linarith [ht.2]
      have h2 : 1 / (N : ℝ) < ηZ := by
        rw [div_lt_iff₀ hN_real]
        have hlt := (le_max_left _ _).trans_lt hN_gt
        rw [div_lt_iff₀ hηZ_pos] at hlt
        linarith
      linarith
    have ht_I : t ∈ Icc (0 : ℝ) 1 := ⟨h0j.trans ht.1, ht.2.trans hj1⟩
    have hj_I : (j : ℝ) / N ∈ Icc (0 : ℝ) 1 := ⟨h0j, hj_le.trans hj1⟩
    exact (hηZ t ht_I ((j : ℝ) / N) hj_I hdist_t).le
  have hstep : (K_nn : ℝ) * (1 / (N : ℝ)) ≤ δ / 2 := by
    have hlt := (le_max_right _ _).trans_lt hN_gt
    rw [div_lt_iff₀ hδ_pos] at hlt
    rw [mul_one_div, div_le_iff₀ hN_real]
    linarith
  let r : ℝ := (δ / 4) * Real.exp (-(L_nn : ℝ))
  have hr_pos : 0 < r := by dsimp [r]; positivity
  have hsol : ∀ z : (Fin n → ℂ) × (Fin n → ℂ), z ∈ ball (Z 0) r →
      ∃ γ : ℝ → (Fin n → ℂ) × (Fin n → ℂ), γ 0 = z ∧
        (∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ closedBall (Z t) δ) ∧
        (∀ t ∈ Icc (0 : ℝ) 1,
          HasDerivWithinAt γ (μ t • hamVec U (γ t)) (Icc 0 1) t) := by
    intro z hz
    have hres := exists_tube_ode_steps (f := fun t x ↦ μ t • hamVec U x) (Z := Z) (δ := δ)
      (L := L_nn) (K := K_nn) hδ_pos
      (fun t ht ↦ LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ by
        rw [dist_eq_norm, dist_eq_norm]
        exact hlip_X t ht x hx y hy)
      (fun _ _ x _ ↦ hμ.smul continuousOn_const)
      (fun t ht x hx ↦ by
        rw [norm_smul]
        exact mul_le_mul (hμ_le t ht) (hX_le x (hball_K t ht hx)) (norm_nonneg _) (by linarith))
      hZ_d hN_pos hZ_osc hstep N le_rfl z (mem_ball.mp hz)
    have hNN : (N : ℝ) / (N : ℝ) = 1 := div_self hN_real.ne'
    simpa [hNN] using hres
  have hsol_all : ∀ z : (Fin n → ℂ) × (Fin n → ℂ),
      ∃ γ : ℝ → (Fin n → ℂ) × (Fin n → ℂ), z ∈ ball (Z 0) r →
        γ 0 = z ∧
        (∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ closedBall (Z t) δ) ∧
        (∀ t ∈ Icc (0 : ℝ) 1,
          HasDerivWithinAt γ (μ t • hamVec U (γ t)) (Icc 0 1) t) := by
    intro z
    by_cases hz : z ∈ ball (Z 0) r
    · obtain ⟨γ, hγ⟩ := hsol z hz; exact ⟨γ, fun _ ↦ hγ⟩
    · exact ⟨fun _ ↦ z, fun h ↦ (hz h).elim⟩
  let Φ : ℝ → ((Fin n → ℂ) × (Fin n → ℂ)) → (Fin n → ℂ) × (Fin n → ℂ) :=
    fun t z ↦ (hsol_all z).choose t
  have hΦ0 : ∀ z ∈ ball (Z 0) r, Φ 0 z = z := fun z hz ↦
    ((hsol_all z).choose_spec hz).1
  have hΦ_ball : ∀ z ∈ ball (Z 0) r,
      ∀ t ∈ Icc (0 : ℝ) 1, Φ t z ∈ closedBall (Z t) δ :=
    fun z hz t ht ↦ ((hsol_all z).choose_spec hz).2.1 t ht
  have hΦ_d : ∀ z ∈ ball (Z 0) r, ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivWithinAt (fun u ↦ Φ u z) (μ t • hamVec U (Φ t z)) (Icc 0 1) t :=
    fun z hz t ht ↦ ((hsol_all z).choose_spec hz).2.2 t ht
  have hΦ_lip : ∀ z₁ ∈ ball (Z 0) r, ∀ z₂ ∈ ball (Z 0) r, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖Φ t z₁ - Φ t z₂‖ ≤ ‖z₁ - z₂‖ * Real.exp (L_nn : ℝ) := by
    intro z₁ hz₁ z₂ hz₂ t ht
    have hgron := gronwall_ode_dist (a := 0) (b := 1) L_nn.coe_nonneg
      (S := fun u ↦ closedBall (Z u) δ) hlip_X
      (hΦ_ball z₁ hz₁) (hΦ_ball z₂ hz₂) (hΦ_d z₁ hz₁) (hΦ_d z₂ hz₂) t ht
    rw [hΦ0 z₁ hz₁, hΦ0 z₂ hz₂, sub_zero] at hgron
    have hexp : Real.exp ((L_nn : ℝ) * t) ≤ Real.exp (L_nn : ℝ) :=
      Real.exp_le_exp.mpr (by nlinarith [L_nn.coe_nonneg, ht.2])
    exact hgron.trans (mul_le_mul_of_nonneg_left hexp (norm_nonneg _))
  have hΦZ : ∀ t ∈ Icc (0 : ℝ) 1, Φ t (Z 0) = Z t := by
    intro t ht
    have hgron := gronwall_ode_dist (a := 0) (b := 1) L_nn.coe_nonneg
      (S := fun u ↦ closedBall (Z u) δ) hlip_X
      (hΦ_ball (Z 0) (mem_ball_self hr_pos)) (fun u _ ↦ mem_closedBall_self hδ_pos.le)
      (hΦ_d (Z 0) (mem_ball_self hr_pos)) hZ_d t ht
    rw [hΦ0 (Z 0) (mem_ball_self hr_pos), sub_self, norm_zero, zero_mul] at hgron
    exact sub_eq_zero.mp (norm_le_zero_iff.mp hgron)
  have hvar_exists : ∀ z₀ ∈ ball (Z 0) r,
      ∃ Mz : ℝ → Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ, Mz 0 = 1 ∧
        ∀ t ∈ Icc (0 : ℝ) 1, ∀ i j,
          HasDerivWithinAt (fun u ↦ Mz u i j)
            ((μ t • hamMatrix U (Φ t z₀).2 * Mz t) i j) (Icc 0 1) t := by
    intro z₀ hz₀
    have hΦz₀_cont : ContinuousOn (fun t ↦ Φ t z₀) (Icc 0 1) :=
      fun t ht ↦ (hΦ_d z₀ hz₀ t ht).continuousWithinAt
    have hA_cont : ∀ i j,
        ContinuousOn (fun t ↦ (μ t • hamMatrix U (Φ t z₀).2) i j) (Icc 0 1) := by
      intro i j
      have hH_cont : ContinuousOn (fun t ↦ hamMatrix U (Φ t z₀).2 i j) (Icc 0 1) := by
        have hfderiv_cont : ContinuousOn (fun t ↦ fderiv ℂ (hamVec U) (Φ t z₀)) (Icc 0 1) :=
          (hhamVec_df.mono hK_sub).comp hΦz₀_cont fun t ht ↦
            hball_K t ht (hΦ_ball z₀ hz₀ t ht)
        have hcomp : ContinuousOn
            (fun t ↦ phaseEquiv n (fderiv ℂ (hamVec U) (Φ t z₀)
              ((phaseEquiv n).symm (Pi.single j (1 : ℂ)))) i) (Icc 0 1) := by
          let evj := ContinuousLinearMap.apply ℂ ((Fin n → ℂ) × (Fin n → ℂ))
            ((phaseEquiv n).symm (Pi.single j (1 : ℂ)))
          have h1 := evj.continuous.comp_continuousOn hfderiv_cont
          exact ((continuous_apply i).comp (phaseEquiv n).continuous).comp_continuousOn h1
        refine hcomp.congr fun t ht ↦ ?_
        dsimp only
        have hKmem := hK_sub (hball_K t ht (hΦ_ball z₀ hz₀ t ht))
        rw [(hasStrictFDerivAt_hamVec hΩ hU hKmem).hasFDerivAt.fderiv, matToPhaseCLM_apply,
          ContinuousLinearEquiv.apply_symm_apply, ContinuousLinearEquiv.apply_symm_apply,
          Matrix.mulVec_single_one]
        rfl
      exact hμ.mul hH_cont
    exact exists_mat_linearODE_Icc hA_cont
  obtain ⟨M, hM0, hMd_raw⟩ := hvar_exists (Z 0) (mem_ball_self hr_pos)
  have hMd : ∀ t ∈ Icc (0 : ℝ) 1, ∀ i j,
      HasDerivWithinAt (fun u ↦ M u i j) ((μ t • hamMatrix U (Z t).2 * M t) i j) (Icc 0 1) t :=
    fun t ht i j ↦ by
      have h := hMd_raw t ht i j
      rwa [hΦZ t ht] at h
  have hM_symp : ∀ t ∈ Icc (0 : ℝ) 1, IsSymplecticMatrix (M t) :=
    symplectic_of_variational_ode hU hZ_mem hM0 hMd
  have hΦ_strict_Z0 : ∀ t ∈ Icc (0 : ℝ) 1,
      HasStrictFDerivAt (Φ t) (matToPhaseCLM (M t)) (Z 0) :=
    hasStrictFDerivAt_flow_of_variational hΩ hU hK_comp hK_sub hball_K hBμ_ge hμ_le
      hBX_ge hX_fderiv_le hΦ0 hΦ_ball hΦ_d (mem_ball_self hr_pos) hM0 hMd_raw
  have hΦ_hol : ∀ z ∈ ball (Z 0) r,
      ∀ t ∈ Icc (0 : ℝ) 1, DifferentiableAt ℂ (Φ t) z := by
    intro z hz t ht
    obtain ⟨Mz, hMz0, hMzd⟩ := hvar_exists z hz
    exact (hasStrictFDerivAt_flow_of_variational hΩ hU hK_comp hK_sub hball_K hBμ_ge hμ_le
      hBX_ge hX_fderiv_le hΦ0 hΦ_ball hΦ_d hz hMz0 hMzd t ht).differentiableAt
  refine ⟨r, Φ, M, hr_pos, hΦZ, hΦ0, fun z hz ↦ hΦ_hol z hz 1 ⟨zero_le_one, le_rfl⟩,
    hΦ_strict_Z0 1 ⟨zero_le_one, le_rfl⟩, hM0, hMd, hM_symp 1 ⟨zero_le_one, le_rfl⟩, ?_⟩
  intro F R hFI
  exact firstIntegral_invariance_of_flow hΩ hU hr_pos hZ_mem hZ_cont hΦZ hΦ0 hΦ_lip hΦ_d
    hΦ_hol (fun t ht ↦ ⟨(hM_symp t ht).toGL, hΦ_strict_Z0 t ht⟩) hFI

end HamiltonianFlowTheorem

end Dynamics
