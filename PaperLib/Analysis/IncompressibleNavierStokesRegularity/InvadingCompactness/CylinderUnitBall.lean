module

public import PaperLib.Analysis.IncompressibleNavierStokesRegularity.Defs

import PaperLib.Analysis.IncompressibleNavierStokesRegularity.Basic.Interpolation
import PaperLib.Analysis.IncompressibleNavierStokesRegularity.Compactness.Diagonal
import PaperLib.Analysis.IncompressibleNavierStokesRegularity.Compactness.HeatCompactness
import PaperLib.Analysis.IncompressibleNavierStokesRegularity.Compactness.WeakCompact
import PaperLib.Analysis.Normed.Lp.WeakCompactness
import PaperLib.Analysis.IncompressibleNavierStokesRegularity.InvadingCompactness.CylinderPairing
import PaperLib.Analysis.IncompressibleNavierStokesRegularity.InvadingCompactness.PressurePoissonBall
import PaperLib.Analysis.IncompressibleNavierStokesRegularity.ParabolicScaling
import PaperLib.Analysis.IncompressibleNavierStokesRegularity.ScaledEnergy.LocalEnergy
import PaperLib.Analysis.IncompressibleNavierStokesRegularity.SuitabilityScaling
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Function.AEEqOfIntegral
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.UniformSpace.UniformApproximation

/-!
# Unit-Cylinder Subsequence Extraction for Suitable Weak Solutions

Extracts a strongly $L^3$, uniformly slicewise $L^{9/8}$, weakly $L^2$ gradient, and weakly
$L^{3/2}$ pressure convergent subsequence from any sequence of suitable weak solutions $(u_k,
\pi_k)$ on the unit parabolic cylinder $Q((0, 0), 1)$ with a uniform bound
$C(u_k; 0, 1) + D(\pi_k; 0, 1) \le M$, producing a suitable weak solution $(u_{\lim}, \pi_{\lim})$
on $Q((0, 0), 3/4)$.

## Main declarations
* `IncompressibleNavierStokes.exists_unitBall_uniform_l98_and_weak_limits`
* `IncompressibleNavierStokes.ae_hasWeakVelGradOn_unitBall_limit`

## Source correspondence
* Unit-ball extraction steps underlying `InvadingCompactness/CylinderCompactness.lean`, built on
  `InvadingCompactness/PressurePoissonBall.lean`, `InvadingCompactness/CylinderPairing.lean`,
  and `Compactness/HeatCompactness.lean`.
-/

public section

noncomputable section

namespace IncompressibleNavierStokes

open PaperLib.Analysis.IncompressibleNavierStokesRegularity
open EuclideanSpace Filter MeasureTheory Metric Set Topology
open scoped ContDiff ENNReal Gradient Laplacian NNReal RealInnerProductSpace

private lemma exists_bound_of_cont_cs {α E : Type*} [TopologicalSpace α] [NormedAddCommGroup E]
    {f : α → E} (hf : Continuous f) (hcs : HasCompactSupport f) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ x, ‖f x‖ ≤ B := by
  obtain ⟨B, hB⟩ := hcs.exists_bound_of_continuous hf
  exact ⟨max B 0, le_max_right _ _, fun x ↦ (hB x).trans (le_max_left _ _)⟩

private lemma measurePreserving_restrict_preimage {α β : Type*} [MeasurableSpace α]
    [MeasurableSpace β] {μ : Measure α} {ν : Measure β} (e : α ≃ᵐ β)
    (hmap : Measure.map e μ = ν) {S : Set α} {T : Set β} (hT : MeasurableSet T)
    (hpre : e ⁻¹' T = S) : MeasurePreserving e (μ.restrict S) (ν.restrict T) :=
  ⟨e.measurable, Measure.ext fun E hE ↦ by
    rw [Measure.map_apply e.measurable hE, Measure.restrict_apply (e.measurable hE),
      Measure.restrict_apply hE, ← hmap, Measure.map_apply e.measurable (hE.inter hT), ← hpre,
      preimage_inter]⟩

private lemma velGrad_exists_of_suitable {Ω : Set Vec3} {t₁ t₂ : ℝ}
    {u : Spacetime3 → Vec3} {π : Spacetime3 → ℝ} (h : IsSuitableWeakSolutionOn Ω t₁ t₂ u π) :
    ∃ G : Spacetime3 → VelGrad3, ∃ E₀ ≥ 0,
      (∀ᵐ t ∂volume.restrict (Ioo t₁ t₂),
        MemLp (fun x ↦ u (x, t)) 2 (volume.restrict Ω) ∧
        (∫ x in Ω, ‖u (x, t)‖ ^ 2) ≤ E₀ ∧
        HasWeakVelGradOn Ω (fun x ↦ u (x, t)) (fun x ↦ G (x, t))) ∧
      AEStronglyMeasurable G (volume.restrict (Ω ×ˢ Ioo t₁ t₂)) ∧
      IntegrableOn (fun z ↦ velGradNormSq (G z)) (Ω ×ˢ Ioo t₁ t₂) volume ∧
      IsDistributionalMomentumOn Ω t₁ t₂ u G π ∧
      ∀ φ, IsLocalEnergyCutoffOn Ω t₁ φ → ∀ᵐ t ∂volume.restrict (Ioc t₁ t₂),
        (∫ x in Ω, ‖u (x, t)‖ ^ 2 * φ (x, t)) +
          2 * (∫ z in Ω ×ˢ Ioo t₁ t, velGradNormSq (G z) * φ z) ≤
        ∫ z in Ω ×ˢ Ioo t₁ t,
          (‖u z‖ ^ 2 * (deriv (fun s ↦ φ (z.1, s)) z.2 + Δ (fun x ↦ φ (x, z.2)) z.1) +
            ⟪u z, ∇ (fun x ↦ φ (x, z.2)) z.1⟫ * (‖u z‖ ^ 2 + 2 * π z)) := by
  obtain ⟨_, _, _, _, _, _, _, _, E₀, G, hE₀, hslice, hGm, hGint, hmom, hlocE⟩ :=
    isSuitableWeakSolutionOn_iff.mp h
  exact ⟨G, E₀, hE₀, hslice, hGm, hGint, hmom, hlocE⟩

/-! ### Step A: Uniform $L^{9/8}$, $L^{10/3}$, slicewise $L^2$, and weak gradient/pressure limits -/

/-- Extracts a subsequence `φ`, a limit velocity `u_lim`, weak gradient sequence `G_seq`, weak
gradient limit `G_lim`, and pressure limit `π_lim` on `Q((0, 0), 3/4)` with uniform slicewise
$L^{9/8}$ convergence, uniform $L^{10/3}$ and slicewise $L^2$ bounds, and weak $L^2$/$L^{3/2}$
convergence. -/
theorem exists_unitBall_uniform_l98_and_weak_limits {M : ℝ} (hM : 0 ≤ M)
    {u : ℕ → Spacetime3 → Vec3} {π : ℕ → Spacetime3 → ℝ}
    (hsw : ∀ k, IsSuitableWeakSolutionOn (euclidBall 0 1) (-1) 0 (u k) (π k))
    (hbdd : ∀ k, scaledL3VelC (u k) (0, 0) 1 + scaledPressureD (π k) (0, 0) 1 ≤ M) :
    ∃ (φ : ℕ → ℕ) (u_lim : Spacetime3 → Vec3) (π_lim : Spacetime3 → ℝ)
      (G_seq : ℕ → Spacetime3 → VelGrad3) (G_lim : Spacetime3 → VelGrad3)
      (K₁₀ E₃ C_G C_π : ℝ),
      StrictMono φ ∧ 0 ≤ K₁₀ ∧ 0 ≤ E₃ ∧ 0 ≤ C_G ∧ 0 ≤ C_π ∧
      AEStronglyMeasurable u_lim (volume.restrict (parabolicCyl (0, 0) (3 / 4))) ∧
      (∀ t ∈ Icc (-(3 / 4 : ℝ) ^ 2) 0,
        AEStronglyMeasurable (fun x ↦ u_lim (x, t)) (volume.restrict (euclidBall 0 (3 / 4))) ∧
        LocallyIntegrableOn (fun x ↦ u_lim (x, t)) (euclidBall 0 (3 / 4)) volume) ∧
      (∀ ε : ℝ, 0 < ε → ∀ᶠ k in atTop, ∀ t ∈ Icc (-(3 / 4 : ℝ) ^ 2) 0,
        IntegrableOn (fun x ↦ ‖u (φ k) (x, t) - u_lim (x, t)‖ ^ (9 / 8 : ℝ))
          (euclidBall 0 (3 / 4)) volume ∧
        (∫ x in euclidBall 0 (3 / 4), ‖u (φ k) (x, t) - u_lim (x, t)‖ ^ (9 / 8 : ℝ)) < ε) ∧
      (∀ k, IntegrableOn (fun z ↦ ‖u (φ k) z‖ ^ (10 / 3 : ℝ)) (parabolicCyl (0, 0) (3 / 4))
          volume ∧
        (∫ z in parabolicCyl (0, 0) (3 / 4), ‖u (φ k) z‖ ^ (10 / 3 : ℝ)) ≤ K₁₀) ∧
      (∀ᵐ t ∂volume.restrict (Ioo (-(3 / 4 : ℝ) ^ 2) 0),
        MemLp (fun x ↦ u_lim (x, t)) 2 (volume.restrict (euclidBall 0 (3 / 4))) ∧
        (∫ x in euclidBall 0 (3 / 4), ‖u_lim (x, t)‖ ^ 2) ≤ E₃) ∧
      (∀ k, (∀ᵐ t ∂volume.restrict (Ioo (-1) 0),
          MemLp (fun x ↦ u (φ k) (x, t)) 2 (volume.restrict (euclidBall 0 1)) ∧
          HasWeakVelGradOn (euclidBall 0 1) (fun x ↦ u (φ k) (x, t)) (fun x ↦ G_seq k (x, t))) ∧
        AEStronglyMeasurable (G_seq k) (volume.restrict (parabolicCyl (0, 0) (3 / 4))) ∧
        IntegrableOn (fun z ↦ velGradNormSq (G_seq k z)) (parabolicCyl (0, 0) (3 / 4)) volume ∧
        (∫ z in parabolicCyl (0, 0) (3 / 4), velGradNormSq (G_seq k z)) ≤ C_G ∧
        IsDistributionalMomentumOn (euclidBall 0 1) (-1) 0 (u (φ k)) (G_seq k) (π (φ k)) ∧
        ∀ φ_e, IsLocalEnergyCutoffOn (euclidBall 0 1) (-1) φ_e →
          ∀ᵐ t ∂volume.restrict (Ioc (-1) 0),
            (∫ x in euclidBall 0 1, ‖u (φ k) (x, t)‖ ^ 2 * φ_e (x, t)) +
              2 * (∫ z in euclidBall 0 1 ×ˢ Ioo (-1) t, velGradNormSq (G_seq k z) * φ_e z) ≤
            ∫ z in euclidBall 0 1 ×ˢ Ioo (-1) t,
              (‖u (φ k) z‖ ^ 2 *
                  (deriv (fun s ↦ φ_e (z.1, s)) z.2 + Δ (fun x ↦ φ_e (x, z.2)) z.1) +
                ⟪u (φ k) z, ∇ (fun x ↦ φ_e (x, z.2)) z.1⟫ * (‖u (φ k) z‖ ^ 2 + 2 * π (φ k) z))) ∧
      AEStronglyMeasurable G_lim (volume.restrict (parabolicCyl (0, 0) (3 / 4))) ∧
      IntegrableOn (fun z ↦ velGradNormSq (G_lim z)) (parabolicCyl (0, 0) (3 / 4)) volume ∧
      (∀ i j : Fin 3, ∀ h : Spacetime3 → ℝ,
        MemLp h 2 (volume.restrict (parabolicCyl (0, 0) (3 / 4))) →
        Tendsto (fun k ↦ ∫ z in parabolicCyl (0, 0) (3 / 4), G_seq k z i j * h z) atTop
          (𝓝 (∫ z in parabolicCyl (0, 0) (3 / 4), G_lim z i j * h z))) ∧
      (∀ k, AEStronglyMeasurable (π (φ k)) (volume.restrict (parabolicCyl (0, 0) (3 / 4))) ∧
        IntegrableOn (fun z ↦ |π (φ k) z| ^ (3 / 2 : ℝ)) (parabolicCyl (0, 0) (3 / 4)) volume ∧
        (∫ z in parabolicCyl (0, 0) (3 / 4), |π (φ k) z| ^ (3 / 2 : ℝ)) ≤ C_π) ∧
      AEStronglyMeasurable π_lim (volume.restrict (parabolicCyl (0, 0) (3 / 4))) ∧
      IntegrableOn (fun z ↦ |π_lim z| ^ (3 / 2 : ℝ)) (parabolicCyl (0, 0) (3 / 4)) volume ∧
      (∀ h : Spacetime3 → ℝ, MemLp h 3 (volume.restrict (parabolicCyl (0, 0) (3 / 4))) →
        Tendsto (fun k ↦ ∫ z in parabolicCyl (0, 0) (3 / 4), π (φ k) z * h z) atTop
          (𝓝 (∫ z in parabolicCyl (0, 0) (3 / 4), π_lim z * h z))) := by
  classical
  let B₃ : Set Vec3 := euclidBall 0 (3 / 4)
  let I₃ : Set ℝ := Ioo (-(3 / 4 : ℝ) ^ 2) 0
  let Q₃ : Set Spacetime3 := parabolicCyl (0, 0) (3 / 4)
  have hQ₃_eq : Q₃ = B₃ ×ˢ I₃ := by
    dsimp [Q₃, B₃, I₃]; rw [parabolicCyl_def, euclidBall_def, zero_sub]
  have hB₃_open : IsOpen B₃ := isOpen_euclidBall 0 (3 / 4)
  have hB₃_meas : MeasurableSet B₃ := hB₃_open.measurableSet
  have hB₃_fin : volume B₃ < ⊤ := by dsimp [B₃]; rw [euclidBall_def]; exact measure_ball_lt_top
  have hQ₃_fin : volume Q₃ < ⊤ := volume_parabolicCyl_lt_top (0, 0) (3 / 4)
  have hB₃_sub_1 : B₃ ⊆ euclidBall 0 1 := ball_subset_ball (by norm_num)
  have hI₃_sub_1 : I₃ ⊆ Ioo (-1) 0 := Ioo_subset_Ioo (by norm_num) le_rfl
  have hQ₃_sub_1 : Q₃ ⊆ euclidBall 0 1 ×ˢ Ioo (-1) 0 := by
    rw [hQ₃_eq]; exact prod_mono hB₃_sub_1 hI₃_sub_1
  obtain ⟨K, hK_nn, hK_bound⟩ := unitBall_interior_subcyl_energy_bound hM
  obtain ⟨X, J, hX_mem, hX_cov, hJ_mem, hJ_cov, hJ_cov_open⟩ :=
    exists_unit_interior_finite_cover
  let W : Finset Spacetime3 := X ×ˢ J
  have hW_mem : ∀ w ∈ W, w ∈ closedBall (0 : Vec3) (3 / 4) ×ˢ Icc (-(3 / 4 : ℝ) ^ 2) 0 :=
    fun w hw ↦ ⟨hX_mem _ (Finset.mem_product.mp hw).1, hJ_mem _ (Finset.mem_product.mp hw).2⟩
  -- 1. Finite induction extracting uniform L^{9/8} Cauchy on every Q(w, 1/32), w ∈ W
  have ha32 : (0 : ℝ) < 1 / 32 := by norm_num
  have h_cauchy_sub : ∀ S : Finset Spacetime3, (∀ w ∈ S, w ∈ closedBall (0 : Vec3) (3 / 4) ×ˢ
      Icc (-(3 / 4 : ℝ) ^ 2) 0) →
      ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∀ w ∈ S, ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ k ≥ N, ∀ l ≥ N,
        ∀ t ∈ Icc (w.2 - (1 / 32 : ℝ) ^ 2) w.2,
          IntegrableOn (fun x ↦ ‖u (ψ k) (x, t) - u (ψ l) (x, t)‖ ^ (9 / 8 : ℝ))
            (euclidBall w.1 (1 / 32)) volume ∧
          (∫ x in euclidBall w.1 (1 / 32),
            ‖u (ψ k) (x, t) - u (ψ l) (x, t)‖ ^ (9 / 8 : ℝ)) < ε := by
    intro S hS_mem
    induction S using Finset.induction_on with
    | empty => exact ⟨id, strictMono_id, fun _ hw ↦ (Finset.notMem_empty _ hw).elim⟩
    | @insert w₀ S' hw₀ ih =>
        obtain ⟨ψ₁, hψ₁_mono, hψ₁_c⟩ := ih fun w hw ↦ hS_mem w (Finset.mem_insert_of_mem hw)
        have hw₀_mem := hS_mem w₀ (Finset.mem_insert_self w₀ S')
        have hw₀_ball : ‖w₀.1‖ ≤ 3 / 4 := mem_closedBall_zero_iff.mp hw₀_mem.1
        have hw₀_lo : -(3 / 4 : ℝ) ^ 2 ≤ w₀.2 := hw₀_mem.2.1
        have hw₀_hi : w₀.2 ≤ 0 := hw₀_mem.2.2
        let u_tr : ℕ → Spacetime3 → Vec3 := fun k z ↦ u (ψ₁ k) (translateSpacetime w₀ z)
        let π_tr : ℕ → Spacetime3 → ℝ := fun k z ↦ π (ψ₁ k) (translateSpacetime w₀ z)
        have hsw_tr : ∀ k, IsSuitableWeakSolutionOn (unitBall (2 * (1 / 32))) (-(1 / 256 : ℝ)) 0
            (u_tr k) (π_tr k) := fun k ↦ by
          have hsubΩ : unitBall (2 * (1 / 32 : ℝ)) ⊆ (fun x ↦ x + w₀.1) ⁻¹' euclidBall 0 1 := by
            intro x hx
            rw [mem_preimage, mem_euclidBall_iff, dist_zero_right]
            rw [mem_unitBall_iff] at hx
            exact (norm_add_le x w₀.1).trans_lt (by linarith)
          exact ((hsw (ψ₁ k)).translate w₀).mono (isOpen_euclidBall 0 _) hsubΩ (by norm_num)
            (by linarith) (by linarith)
        have hbdd_tr : ∀ k, HasSliceL2BoundOn (u_tr k) (0, 0) (2 * (1 / 32)) ∧
            scaledEnergyA (u_tr k) (0, 0) (2 * (1 / 32)) +
              scaledL3VelC (u_tr k) (0, 0) (2 * (1 / 32)) +
              scaledPressureD (π_tr k) (0, 0) (2 * (1 / 32)) +
              scaledDirichletE (u_tr k) (0, 0) (2 * (1 / 32)) ≤ K := fun k ↦ by
          obtain ⟨hL2, hle⟩ := hK_bound (hsw (ψ₁ k)) (hbdd (ψ₁ k)) w₀ hw₀_mem
          have h0_tr : translateSpacetime w₀ (0, 0) = w₀ := by ext <;> simp [translateSpacetime_def]
          rw [show (2 * (1 / 32 : ℝ)) = 1 / 16 by norm_num,
            hasSliceL2BoundOn_translate_iff, scaledEnergyA_translate, scaledL3VelC_translate,
            scaledPressureD_translate, scaledDirichletE_translate, h0_tr]
          exact ⟨hL2, hle⟩
        obtain ⟨r, hr_mono, hr_c⟩ := exists_subseq_uniform_l98_cauchy_on_ball ha32 hK_nn
          (T := fun _ ↦ (1 / 256 : ℝ)) (u := u_tr) (π := π_tr)
          (Eventually.of_forall fun _ ↦ by norm_num)
          (Eventually.of_forall fun k ↦ by
            simpa only [show -(1 / 256 : ℝ) = -((fun _ : ℕ ↦ (1 / 256 : ℝ)) k) from rfl] using
              hsw_tr k)
          (Eventually.of_forall hbdd_tr)
        refine ⟨ψ₁ ∘ r, hψ₁_mono.comp hr_mono, fun w hw ε hε ↦ ?_⟩
        rcases Finset.mem_insert.mp hw with rfl | hw_S'
        · obtain ⟨N, hN⟩ := hr_c ε hε
          refine ⟨N, fun k hk l hl t ht ↦ ?_⟩
          have ht' : t - w.2 ∈ Icc (-(1 / 32 : ℝ) ^ 2) 0 := ⟨by linarith [ht.1], by linarith [ht.2]⟩
          obtain ⟨hint_0, hlt_0⟩ := hN k hk l hl (t - w.2) ht'
          let ex := (Homeomorph.addRight (-w.1)).toMeasurableEquiv
          have hmap : Measure.map ex volume = volume := map_add_right_eq_self volume (-w.1)
          have hpre : ex ⁻¹' unitBall (1 / 32) = euclidBall w.1 (1 / 32) := by
            ext x; simp [ex, unitBall_def, euclidBall_def, mem_ball, dist_eq_norm, sub_eq_add_neg]
          have hch : ∀ f : Vec3 → ℝ,
              (∫ x in euclidBall w.1 (1 / 32), f (x - w.1)) = ∫ y in unitBall (1 / 32), f y :=
            fun f ↦ by
              have := setIntegral_map_equiv (μ := volume) ex f (unitBall (1 / 32))
              rw [hmap, hpre] at this
              simpa [ex, sub_eq_add_neg] using this.symm
          have hint_w : IntegrableOn
              (fun x ↦ ‖u ((ψ₁ ∘ r) k) (x, t) - u ((ψ₁ ∘ r) l) (x, t)‖ ^ (9 / 8 : ℝ))
              (euclidBall w.1 (1 / 32)) volume := by
            have hmp := measurePreserving_restrict_preimage ex hmap
              (isOpen_euclidBall 0 (1 / 32)).measurableSet hpre
            have hint_mp := memLp_one_iff_integrable.mp
              ((memLp_one_iff_integrable.mpr hint_0).comp_measurePreserving hmp)
            rw [IntegrableOn]
            simpa [ex, Function.comp_def, u_tr, translateSpacetime_def, sub_eq_add_neg,
              neg_add_cancel_right] using hint_mp
          refine ⟨hint_w, ?_⟩
          have heq_int : (∫ x in euclidBall w.1 (1 / 32),
                ‖u ((ψ₁ ∘ r) k) (x, t) - u ((ψ₁ ∘ r) l) (x, t)‖ ^ (9 / 8 : ℝ)) =
              ∫ y in unitBall (1 / 32), ‖u_tr (r k) (y, t - w.2) - u_tr (r l) (y, t - w.2)‖ ^
                (9 / 8 : ℝ) := by
            simpa [Function.comp_apply, u_tr, translateSpacetime_def, sub_eq_add_neg] using
              hch (fun y ↦ ‖u_tr (r k) (y, t - w.2) - u_tr (r l) (y, t - w.2)‖ ^ (9 / 8 : ℝ))
          rw [heq_int]; exact hlt_0
        · obtain ⟨N, hN⟩ := hψ₁_c w hw_S' ε hε
          exact ⟨N, fun k hk l hl t ht ↦ hN (r k) (hk.trans (hr_mono.id_le k))
            (r l) (hl.trans (hr_mono.id_le l)) t ht⟩
  obtain ⟨φ₁, hφ₁_mono, hφ₁_c⟩ := h_cauchy_sub W hW_mem
  have hB₃_cauchy : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ k ≥ N, ∀ l ≥ N,
      ∀ t ∈ Icc (-(3 / 4 : ℝ) ^ 2) 0,
        IntegrableOn (fun x ↦ ‖u (φ₁ k) (x, t) - u (φ₁ l) (x, t)‖ ^ (9 / 8 : ℝ)) B₃ volume ∧
        (∫ x in B₃, ‖u (φ₁ k) (x, t) - u (φ₁ l) (x, t)‖ ^ (9 / 8 : ℝ)) < ε := by
    intro ε hε
    let m : ℕ := X.card + 1
    have hm : 0 < (m : ℝ) := by positivity
    have hN_all : ∃ N : ℕ, ∀ w ∈ W, ∀ k ≥ N, ∀ l ≥ N, ∀ t ∈ Icc (w.2 - (1 / 32 : ℝ) ^ 2) w.2,
        IntegrableOn (fun y ↦ ‖u (φ₁ k) (y, t) - u (φ₁ l) (y, t)‖ ^ (9 / 8 : ℝ))
          (euclidBall w.1 (1 / 32)) volume ∧
        (∫ y in euclidBall w.1 (1 / 32),
          ‖u (φ₁ k) (y, t) - u (φ₁ l) (y, t)‖ ^ (9 / 8 : ℝ)) < ε / (2 * m) := by
      let N_fn : Spacetime3 → ℕ := fun w ↦
        if hw : w ∈ W then Classical.choose (hφ₁_c w hw (ε / (2 * m)) (by positivity)) else 0
      refine ⟨W.sup N_fn, fun w hw k hk l hl t ht ↦ ?_⟩
      have hle : N_fn w ≤ W.sup N_fn := Finset.le_sup hw
      have hspec := Classical.choose_spec (hφ₁_c w hw (ε / (2 * m)) (by positivity))
      simp only [N_fn, hw, ↓reduceDIte] at hle
      exact hspec k (hle.trans hk) l (hle.trans hl) t ht
    obtain ⟨N, hN⟩ := hN_all
    refine ⟨N, fun k hk l hl t ht ↦ ?_⟩
    obtain ⟨s, hsJ, hts⟩ := mem_iUnion₂.mp (hJ_cov ht)
    have hB_cov : B₃ ⊆ ⋃ x ∈ X, euclidBall x (1 / 32) := by
      refine Subset.trans ball_subset_closedBall ?_
      simpa only [euclidBall_def] using hX_cov
    obtain ⟨hint, hle⟩ := setIntegral_finset_biUnion_le X (fun x ↦ euclidBall x (1 / 32)) B₃ hB_cov
      (fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _) fun x hx ↦
        (hN (x, s) (Finset.mem_product.mpr ⟨hx, hsJ⟩) k hk l hl t hts).1
    refine ⟨hint, hle.trans_lt ?_⟩
    calc ∑ x ∈ X, ∫ y in euclidBall x (1 / 32),
            ‖u (φ₁ k) (y, t) - u (φ₁ l) (y, t)‖ ^ (9 / 8 : ℝ)
        ≤ ∑ _ ∈ X, (ε / (2 * m)) := Finset.sum_le_sum fun x hx ↦
            (hN (x, s) (Finset.mem_product.mpr ⟨hx, hsJ⟩) k hk l hl t hts).2.le
      _ = (X.card : ℝ) * (ε / (2 * m)) := by simp
      _ < (m : ℝ) * (ε / (2 * m)) := mul_lt_mul_of_pos_right (by dsimp [m]; norm_cast; omega)
            (by positivity)
      _ = ε / 2 := by field_simp [hm.ne']
      _ < ε := half_lt_self hε
  -- 2. Uniform L^{10/3} bound on Q₃
  have hQ₃_cov : Q₃ ⊆ ⋃ w ∈ W, parabolicCyl w (1 / 16) := by
    intro z hz; rw [hQ₃_eq] at hz
    obtain ⟨x, hxX, hzx⟩ := mem_iUnion₂.mp (hX_cov (ball_subset_closedBall hz.1))
    obtain ⟨s, hsJ, hzs⟩ := mem_iUnion₂.mp (hJ_cov_open hz.2)
    refine mem_iUnion₂.mpr ⟨(x, s), Finset.mem_product.mpr ⟨hxX, hsJ⟩, ?_⟩
    rw [parabolicCyl_def]; exact ⟨ball_subset_ball (by norm_num) hzx, hzs⟩
  have h103_bound : ∃ K₁₀ : ℝ, 0 ≤ K₁₀ ∧ ∀ k,
      IntegrableOn (fun z ↦ ‖u k z‖ ^ (10 / 3 : ℝ)) Q₃ volume ∧
      (∫ z in Q₃, ‖u k z‖ ^ (10 / 3 : ℝ)) ≤ K₁₀ := by
    have hpos_bc : 0 ≤ ballH1L6Const := ballH1L6Const_pos.le
    let C₁₀ : ℝ := ballH1L6Const * ((1 / 16 : ℝ) ^ (5 / 3 : ℝ)) * (K ^ (2 / 3 : ℝ)) * (K + K)
    have hC₁₀_nn : 0 ≤ C₁₀ := by positivity
    refine ⟨(W.card : ℝ) * C₁₀, by positivity, fun k ↦ ?_⟩
    have h_each : ∀ w ∈ W, IntegrableOn (fun z ↦ ‖u k z‖ ^ (10 / 3 : ℝ)) (parabolicCyl w (1 / 16))
        volume ∧ (∫ z in parabolicCyl w (1 / 16), ‖u k z‖ ^ (10 / 3 : ℝ)) ≤ C₁₀ := by
      intro w hw
      obtain ⟨hL2_w, hK_w⟩ := hK_bound (hsw k) (hbdd k) w (hW_mem w hw)
      have hw1 : ‖w.1‖ ≤ 3 / 4 := mem_closedBall_zero_iff.mp (hW_mem w hw).1
      have hw2_lo : -(3 / 4 : ℝ) ^ 2 ≤ w.2 := (hW_mem w hw).2.1
      have hw2_hi : w.2 ≤ 0 := (hW_mem w hw).2.2
      have hsub_w : parabolicCyl w (1 / 16) ⊆ euclidBall 0 1 ×ˢ Ioo (-1) 0 := by
        have hsub1 : parabolicCyl w (1 / 16) ⊆ parabolicCyl (0, 0) 1 :=
          parabolicCyl_subset_parabolicCyl (by rw [dist_zero_right]; linarith) (by nlinarith)
            hw2_hi
        exact hsub1.trans (by rw [parabolicCyl_def, euclidBall_def]; norm_num)
      have hsw_flat := isSuitableWeakSolutionOn_iff.mp (hsw k)
      have hum_w : AEStronglyMeasurable (u k) (volume.restrict (parabolicCyl w (1 / 16))) :=
        hsw_flat.2.2.1.mono_measure (Measure.restrict_mono hsub_w le_rfl)
      obtain ⟨G_k, _, _, hslice_k, _, hGk_int, _, _⟩ := velGrad_exists_of_suitable (hsw k)
      have hsub_Iw : Ioo (w.2 - (1 / 16 : ℝ) ^ 2) w.2 ⊆ Ioo (-1) 0 :=
        Ioo_subset_Ioo (by linarith) hw2_hi
      have hsub_Bw : euclidBall w.1 (1 / 16) ⊆ euclidBall 0 1 := fun y hy ↦ by
        rw [mem_euclidBall_iff, dist_zero_right]
        rw [mem_euclidBall_iff, dist_eq_norm] at hy
        have := norm_add_le (y - w.1) w.1; rw [sub_add_cancel] at this; linarith
      have hw_grad : ∀ᵐ t ∂volume.restrict (Ioo (w.2 - (1 / 16 : ℝ) ^ 2) w.2),
          HasWeakVelGradOn (euclidBall w.1 (1 / 16)) (fun x ↦ u k (x, t)) (fun x ↦ G_k (x, t)) :=
        (ae_restrict_of_ae_restrict_of_subset hsub_Iw hslice_k).mono fun _ ht ↦ ht.2.2.mono hsub_Bw
      have hGk_w : IntegrableOn (fun z ↦ velGradNormSq (G_k z)) (parabolicCyl w (1 / 16)) volume :=
        hGk_int.mono_set hsub_w
      refine ⟨integrableOn_parabolicCyl_norm_rpow_ten_div_three (by norm_num) hum_w hL2_w hGk_w
        hw_grad, ?_⟩
      have hA_nn := scaledEnergyA_nonneg (u k) w (r := 1 / 16) (by norm_num)
      have hC_nn := scaledL3VelC_nonneg (u k) w (1 / 16)
      have hD_nn := scaledPressureD_nonneg (π k) w (1 / 16)
      have hE_nn := scaledDirichletE_nonneg (u k) w (by norm_num : (0 : ℝ) ≤ 1 / 16)
      exact (setIntegral_parabolicCyl_norm_rpow_ten_div_three_le (by norm_num) hum_w hL2_w hGk_w
        hw_grad).trans (mul_le_mul (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow hA_nn (by linarith) (by norm_num))
          (mul_nonneg hpos_bc (Real.rpow_nonneg (by norm_num) _)))
          (add_le_add (by linarith) (by linarith)) (add_nonneg hE_nn hA_nn)
          (mul_nonneg (mul_nonneg hpos_bc (Real.rpow_nonneg (by norm_num) _))
            (Real.rpow_nonneg hK_nn _)))
    obtain ⟨hint, hle⟩ := setIntegral_finset_biUnion_le W (fun w ↦ parabolicCyl w (1 / 16)) Q₃
      hQ₃_cov (fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _) fun w hw ↦ (h_each w hw).1
    exact ⟨hint, hle.trans ((Finset.sum_le_sum fun w hw ↦ (h_each w hw).2).trans_eq (by simp))⟩
  obtain ⟨K₁₀, hK₁₀_nn, h103_all⟩ := h103_bound
  -- 3. Weak L² gradient and weak L^{3/2} pressure extraction on Q₃
  let G₀ : ℕ → Spacetime3 → VelGrad3 := fun k ↦
    Classical.choose (velGrad_exists_of_suitable (hsw k))
  have hG₀ : ∀ k, ∃ E₀ ≥ 0,
      (∀ᵐ t ∂volume.restrict (Ioo (-1) 0),
        MemLp (fun x ↦ u k (x, t)) 2 (volume.restrict (euclidBall 0 1)) ∧
        (∫ x in euclidBall 0 1, ‖u k (x, t)‖ ^ 2) ≤ E₀ ∧
        HasWeakVelGradOn (euclidBall 0 1) (fun x ↦ u k (x, t)) (fun x ↦ G₀ k (x, t))) ∧
      AEStronglyMeasurable (G₀ k) (volume.restrict (euclidBall 0 1 ×ˢ Ioo (-1) 0)) ∧
      IntegrableOn (fun z ↦ velGradNormSq (G₀ k z)) (euclidBall 0 1 ×ˢ Ioo (-1) 0) volume ∧
      IsDistributionalMomentumOn (euclidBall 0 1) (-1) 0 (u k) (G₀ k) (π k) ∧
      ∀ φ_e, IsLocalEnergyCutoffOn (euclidBall 0 1) (-1) φ_e → ∀ᵐ t ∂volume.restrict (Ioc (-1) 0),
        (∫ x in euclidBall 0 1, ‖u k (x, t)‖ ^ 2 * φ_e (x, t)) +
          2 * (∫ z in euclidBall 0 1 ×ˢ Ioo (-1) t, velGradNormSq (G₀ k z) * φ_e z) ≤
        ∫ z in euclidBall 0 1 ×ˢ Ioo (-1) t,
          (‖u k z‖ ^ 2 * (deriv (fun s ↦ φ_e (z.1, s)) z.2 + Δ (fun x ↦ φ_e (x, z.2)) z.1) +
            ⟪u k z, ∇ (fun x ↦ φ_e (x, z.2)) z.1⟫ * (‖u k z‖ ^ 2 + 2 * π k z)) := fun k ↦
    Classical.choose_spec (velGrad_exists_of_suitable (hsw k))
  have hG_bd : ∃ C_G : ℝ, 0 ≤ C_G ∧ ∀ k,
      AEStronglyMeasurable (G₀ k) (volume.restrict Q₃) ∧
      IntegrableOn (fun z ↦ velGradNormSq (G₀ k z)) Q₃ volume ∧
      (∫ z in Q₃, velGradNormSq (G₀ k z)) ≤ C_G := by
    let C_G : ℝ := (W.card : ℝ) * ((1 / 16 : ℝ) * K)
    refine ⟨C_G, by positivity, fun k ↦ ?_⟩
    obtain ⟨_, _, hslice_k, hG_m, hG_int, _, _⟩ := hG₀ k
    have h_each : ∀ w ∈ W, IntegrableOn (fun z ↦ velGradNormSq (G₀ k z)) (parabolicCyl w (1 / 16))
        volume ∧ (∫ z in parabolicCyl w (1 / 16), velGradNormSq (G₀ k z)) ≤ (1 / 16 : ℝ) * K := by
      intro w hw
      obtain ⟨_, hK_w⟩ := hK_bound (hsw k) (hbdd k) w (hW_mem w hw)
      have hw1 : ‖w.1‖ ≤ 3 / 4 := mem_closedBall_zero_iff.mp (hW_mem w hw).1
      have hw2_hi : w.2 ≤ 0 := (hW_mem w hw).2.2
      have hsub_w : parabolicCyl w (1 / 16) ⊆ euclidBall 0 1 ×ˢ Ioo (-1) 0 := by
        have hsub1 : parabolicCyl w (1 / 16) ⊆ parabolicCyl (0, 0) 1 :=
          parabolicCyl_subset_parabolicCyl (by rw [dist_zero_right]; linarith)
            (by nlinarith [(hW_mem w hw).2.1]) hw2_hi
        exact hsub1.trans (by rw [parabolicCyl_def, euclidBall_def]; norm_num)
      have hint_w := hG_int.mono_set hsub_w
      have hsub_Iw : Ioo (w.2 - (1 / 16 : ℝ) ^ 2) w.2 ⊆ Ioo (-1) 0 :=
        Ioo_subset_Ioo (by linarith [(hW_mem w hw).2.1]) hw2_hi
      have hsub_Bw : euclidBall w.1 (1 / 16) ⊆ euclidBall 0 1 := fun y hy ↦ by
        rw [mem_euclidBall_iff, dist_zero_right]
        rw [mem_euclidBall_iff, dist_eq_norm] at hy
        have := norm_add_le (y - w.1) w.1; rw [sub_add_cancel] at this; linarith
      have hw_grad : ∀ᵐ t ∂volume.restrict (Ioo (w.2 - (1 / 16 : ℝ) ^ 2) w.2),
          HasWeakVelGradOn (euclidBall w.1 (1 / 16)) (fun x ↦ u k (x, t)) (fun x ↦ G₀ k (x, t)) :=
        (ae_restrict_of_ae_restrict_of_subset hsub_Iw hslice_k).mono fun _ ht ↦ ht.2.2.mono hsub_Bw
      have hE_eq := scaledDirichletE_eq_of_hasWeakVelGradOn hint_w hw_grad
      have hE_le : scaledDirichletE (u k) w (1 / 16) ≤ K := by
        have hA := scaledEnergyA_nonneg (u k) w (r := 1 / 16) (by norm_num)
        have hC := scaledL3VelC_nonneg (u k) w (1 / 16)
        have hD := scaledPressureD_nonneg (π k) w (1 / 16)
        linarith
      rw [hE_eq] at hE_le
      exact ⟨hint_w, (inv_mul_le_iff₀ (by norm_num : (0 : ℝ) < 1 / 16)).mp hE_le⟩
    obtain ⟨_, hle⟩ := setIntegral_finset_biUnion_le W (fun w ↦ parabolicCyl w (1 / 16)) Q₃
      hQ₃_cov (fun _ ↦ velGradNormSq_nonneg _) fun w hw ↦ (h_each w hw).1
    exact ⟨hG_m.mono_measure (Measure.restrict_mono hQ₃_sub_1 le_rfl), hG_int.mono_set hQ₃_sub_1,
      hle.trans ((Finset.sum_le_sum fun w hw ↦ (h_each w hw).2).trans_eq (by simp [C_G]))⟩
  obtain ⟨C_G, hCG_nn, hG_all⟩ := hG_bd
  obtain ⟨φ₂, G_lim, hφ₂_mono, hGlim_m, hGlim_int, _, hG_weak⟩ :=
    PaperLib.Analysis.IncompressibleNavierStokesRegularity.exists_subseq_weak_velGrad
      (μ := volume.restrict Q₃) (G := fun k ↦ G₀ (φ₁ k))
      (fun k ↦ (hG_all (φ₁ k)).1) (fun k ↦ (hG_all (φ₁ k)).2.1) (fun k ↦ (hG_all (φ₁ k)).2.2)
  have _ : IsFiniteMeasure (volume.restrict Q₃) := ⟨by rwa [Measure.restrict_apply_univ]⟩
  have hπ_bd : ∃ C_π : ℝ, 0 ≤ C_π ∧ ∀ k,
      AEStronglyMeasurable (π k) (volume.restrict Q₃) ∧
      IntegrableOn (fun z ↦ |π k z| ^ (3 / 2 : ℝ)) Q₃ volume ∧
      (∫ z in Q₃, |π k z| ^ (3 / 2 : ℝ)) ≤ C_π := by
    refine ⟨M, hM, fun k ↦ ?_⟩
    have hsw_flat := isSuitableWeakSolutionOn_iff.mp (hsw k)
    have hD_le : ∫ z in parabolicCyl (0, 0) 1, |π k z| ^ (3 / 2 : ℝ) ≤ M := by
      have hD : scaledPressureD (π k) (0, 0) 1 ≤ M := by
        linarith [hbdd k, scaledL3VelC_nonneg (u k) (0, 0) 1]
      rw [scaledPressureD_apply, one_pow, inv_one, one_mul] at hD
      exact hD
    have hQ₃_sub_Q1 : Q₃ ⊆ parabolicCyl (0, 0) 1 :=
      parabolicCyl_mono (0, 0) (by norm_num) (by norm_num)
    have hQ1_sub : parabolicCyl (0, 0) 1 ⊆ euclidBall 0 1 ×ˢ Ioo (-1) 0 := by
      rw [parabolicCyl_def, euclidBall_def]; norm_num
    have hπ_int1 := hsw_flat.2.2.2.2.1.mono_set hQ1_sub
    exact ⟨hsw_flat.2.2.2.1.mono_measure (Measure.restrict_mono hQ₃_sub_1 le_rfl),
      hsw_flat.2.2.2.2.1.mono_set hQ₃_sub_1,
      (setIntegral_mono_set hπ_int1 (Eventually.of_forall fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _)
        (Eventually.of_forall hQ₃_sub_Q1)).trans hD_le⟩
  obtain ⟨C_π, hCπ_nn, hπ_all⟩ := hπ_bd
  obtain ⟨φ₃, π_lim, hφ₃_mono, hπlim_m, hπlim_int, _, hπ_weak'⟩ :=
    PaperLib.Analysis.Normed.Lp.exists_subseq_weak_lp
      (Real.holderConjugate_iff.mpr ⟨by norm_num, by norm_num⟩ :
        Real.HolderConjugate (3 / 2 : ℝ) 3)
      (μ := volume.restrict Q₃) (f := fun k ↦ π (φ₁ (φ₂ k)))
      (fun k ↦ (hπ_all (φ₁ (φ₂ k))).1) (fun k ↦ (hπ_all (φ₁ (φ₂ k))).2.1)
      (fun k ↦ (hπ_all (φ₁ (φ₂ k))).2.2)
  have hπ_weak : ∀ h : Spacetime3 → ℝ, MemLp h 3 (volume.restrict Q₃) →
      Tendsto (fun k ↦ ∫ z in Q₃, π (φ₁ (φ₂ (φ₃ k))) z * h z) atTop
        (𝓝 (∫ z in Q₃, π_lim z * h z)) := fun h hh ↦
    hπ_weak' h (by simpa only [show ENNReal.ofReal (3 : ℝ) = (3 : ℝ≥0∞) by norm_num] using hh)
  let φ : ℕ → ℕ := fun k ↦ φ₁ (φ₂ (φ₃ k))
  have hφ_mono : StrictMono φ := hφ₁_mono.comp (hφ₂_mono.comp hφ₃_mono)
  have hG_weak_φ : ∀ i j : Fin 3, ∀ h : Spacetime3 → ℝ, MemLp h 2 (volume.restrict Q₃) →
      Tendsto (fun k ↦ ∫ z in Q₃, G₀ (φ k) z i j * h z) atTop
        (𝓝 (∫ z in Q₃, G_lim z i j * h z)) := fun i j h hh ↦
    (hG_weak i j h hh).comp hφ₃_mono.tendsto_atTop
  have hφ_cauchy : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ k ≥ N, ∀ l ≥ N,
      ∀ t ∈ Icc (-(3 / 4 : ℝ) ^ 2) 0,
        IntegrableOn (fun x ↦ ‖u (φ k) (x, t) - u (φ l) (x, t)‖ ^ (9 / 8 : ℝ)) B₃ volume ∧
        (∫ x in B₃, ‖u (φ k) (x, t) - u (φ l) (x, t)‖ ^ (9 / 8 : ℝ)) < ε := fun ε hε ↦ by
    obtain ⟨N, hN⟩ := hB₃_cauchy ε hε
    exact ⟨N, fun k hk l hl t ht ↦ hN (φ₂ (φ₃ k)) (hk.trans ((hφ₂_mono.comp hφ₃_mono).id_le k))
      (φ₂ (φ₃ l)) (hl.trans ((hφ₂_mono.comp hφ₃_mono).id_le l)) t ht⟩
  -- 4. Fast Cauchy subsequence ψ of φ for pointwise construction of u_lim
  let rad : ℕ → ℝ := fun j ↦ (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ j / (volume.real B₃ + 1)
  have hrad_pos : ∀ j, 0 < rad j := fun j ↦ by
    dsimp [rad]; have : 0 ≤ volume.real B₃ := measureReal_nonneg; positivity
  let eps : ℕ → ℝ := fun j ↦ (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ j * (rad j) ^ (1 / 8 : ℝ)
  have hN_ex : ∀ j : ℕ, ∃ N : ℕ, ∀ k ≥ N, ∀ l ≥ N, ∀ t ∈ Icc (-(3 / 4 : ℝ) ^ 2) 0,
      IntegrableOn (fun x ↦ ‖u (φ k) (x, t) - u (φ l) (x, t)‖ ^ (9 / 8 : ℝ)) B₃ volume ∧
      (∫ x in B₃, ‖u (φ k) (x, t) - u (φ l) (x, t)‖ ^ (9 / 8 : ℝ)) < eps j :=
    fun j ↦ hφ_cauchy (eps j)
      (by dsimp [eps]; exact mul_pos (by positivity) (Real.rpow_pos_of_pos (hrad_pos j) _))
  let base : ℕ → ℕ := fun j ↦ Classical.choose (hN_ex j)
  let ψ : ℕ → ℕ := Nat.rec (base 0) fun j prev ↦ max (prev + 1) (base (j + 1))
  have hψ_mono : StrictMono ψ := strictMono_nat_of_lt_succ fun j ↦
    Nat.lt_of_succ_le (le_max_left _ _)
  have hψ_base : ∀ j, base j ≤ ψ j := fun j ↦ by
    cases j with | zero => exact le_rfl | succ j => exact le_max_right _ _
  have hψ_l1 : ∀ j : ℕ, ∀ k ≥ ψ j, ∀ l ≥ ψ j, ∀ t ∈ Icc (-(3 / 4 : ℝ) ^ 2) 0,
      IntegrableOn (fun x ↦ ‖u (φ k) (x, t) - u (φ l) (x, t)‖ ^ (9 / 8 : ℝ)) B₃ volume ∧
      IntegrableOn (fun x ↦ ‖u (φ k) (x, t) - u (φ l) (x, t)‖) B₃ volume ∧
      (∫ x in B₃, ‖u (φ k) (x, t) - u (φ l) (x, t)‖) < (1 / 2 : ℝ) ^ j := by
    intro j k hk l hl t ht
    obtain ⟨h98_int, h98_lt⟩ :=
      Classical.choose_spec (hN_ex j) k ((hψ_base j).trans hk) l ((hψ_base j).trans hl) t ht
    have hnorm_m : AEStronglyMeasurable (fun x ↦ ‖u (φ k) (x, t) - u (φ l) (x, t)‖)
        (volume.restrict B₃) := by
      refine ((Real.continuous_rpow_const (by norm_num : (0 : ℝ) ≤ 8 / 9)).comp_aestronglyMeasurable
        h98_int.aestronglyMeasurable).congr (Eventually.of_forall fun x ↦ ?_)
      dsimp only [Function.comp_apply]; rw [← Real.rpow_mul (norm_nonneg _)]; norm_num
    have hc_rad : IntegrableOn (fun _ : Vec3 ↦ rad j) B₃ volume :=
      integrableOn_const (C := rad j) (hs := hB₃_fin.ne)
    have hdom : IntegrableOn
        (fun x ↦ rad j + ((rad j) ^ (1 / 8 : ℝ))⁻¹ * ‖u (φ k) (x, t) - u (φ l) (x, t)‖ ^
          (9 / 8 : ℝ)) B₃ volume :=
      hc_rad.add (h98_int.const_mul ((rad j) ^ (1 / 8 : ℝ))⁻¹)
    have hl1_int : IntegrableOn (fun x ↦ ‖u (φ k) (x, t) - u (φ l) (x, t)‖) B₃ volume :=
      hdom.mono' hnorm_m (Eventually.of_forall fun x ↦ by
        rw [Real.norm_of_nonneg (norm_nonneg _)]
        exact le_add_rpow_nine_eighths (norm_nonneg _) (hrad_pos j))
    refine ⟨h98_int, hl1_int, ?_⟩
    have hmon := setIntegral_mono_on hl1_int hdom hB₃_meas fun x _ ↦
      le_add_rpow_nine_eighths (norm_nonneg _) (hrad_pos j)
    rw [integral_add hc_rad (h98_int.const_mul _), setIntegral_const, smul_eq_mul,
      integral_const_mul] at hmon
    have ht1 : volume.real B₃ * rad j ≤ (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ j := by
      dsimp [rad]
      have hpos : 0 < volume.real B₃ + 1 := by
        linarith [measureReal_nonneg (μ := (volume : Measure Vec3)) (s := B₃)]
      rw [mul_div_assoc', div_le_iff₀ hpos]
      nlinarith [show (0 : ℝ) ≤ (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ j by positivity]
    have hrp : 0 < (rad j) ^ (1 / 8 : ℝ) := Real.rpow_pos_of_pos (hrad_pos j) _
    have ht2 : ((rad j) ^ (1 / 8 : ℝ))⁻¹ *
        ∫ x in B₃, ‖u (φ k) (x, t) - u (φ l) (x, t)‖ ^ (9 / 8 : ℝ) <
          (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ j :=
      (mul_lt_mul_of_pos_left h98_lt (inv_pos.mpr hrp)).trans_eq
        (by dsimp [eps]; field_simp [hrp.ne'])
    calc ∫ x in B₃, ‖u (φ k) (x, t) - u (φ l) (x, t)‖
        ≤ volume.real B₃ * rad j + ((rad j) ^ (1 / 8 : ℝ))⁻¹ *
            ∫ x in B₃, ‖u (φ k) (x, t) - u (φ l) (x, t)‖ ^ (9 / 8 : ℝ) := hmon
      _ < (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ j + (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ j :=
          add_lt_add_of_le_of_lt ht1 ht2
      _ = (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ j := by ring
      _ ≤ (1 / 2 : ℝ) ^ j := mul_le_of_le_one_left (by positivity) (by norm_num)
  let u_lim : Spacetime3 → Vec3 := fun z ↦ limUnder atTop (fun j ↦ u (φ (ψ j)) z)
  have hae_slice : ∀ t ∈ Icc (-(3 / 4 : ℝ) ^ 2) 0, ∀ᵐ x ∂volume.restrict B₃,
      Tendsto (fun j ↦ u (φ (ψ j)) (x, t)) atTop (𝓝 (u_lim (x, t))) := by
    intro t ht
    let f : ℕ → Vec3 → ℝ≥0∞ := fun j x ↦ ‖u (φ (ψ (j + 1))) (x, t) - u (φ (ψ j)) (x, t)‖ₑ
    have hf_m : ∀ j, AEMeasurable (f j) (volume.restrict B₃) := fun j ↦
      ((hψ_l1 j (ψ (j + 1)) (hψ_mono (Nat.lt_succ_self j)).le (ψ j) le_rfl t
        ht).2.1.aestronglyMeasurable.eNorm).congr
        (Eventually.of_forall fun x ↦ by simp [f, eNorm_eq_nnNorm])
    have htsum_lt : (∫⁻ x in B₃, ∑' j, f j x) < ⊤ := by
      rw [lintegral_tsum hf_m]
      refine (tsum_le_tsum fun j ↦ ?_).trans_lt (by
        have hs : Summable (fun j : ℕ ↦ (1 / 2 : ℝ) ^ j) :=
          summable_geometric_of_lt_one (by norm_num) (by norm_num)
        rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) hs]
        exact ENNReal.ofReal_lt_top)
      obtain ⟨_, hint_j, hlt_j⟩ :=
        hψ_l1 j (ψ (j + 1)) (hψ_mono (Nat.lt_succ_self j)).le (ψ j) le_rfl t ht
      have hlin := ofReal_integral_eq_lintegral_ofReal hint_j
        (Eventually.of_forall fun _ ↦ norm_nonneg _)
      have hfeq : (∫⁻ x in B₃, f j x) =
          ∫⁻ x in B₃, ENNReal.ofReal ‖u (φ (ψ (j + 1))) (x, t) - u (φ (ψ j)) (x, t)‖ :=
        lintegral_congr fun _ ↦ by simp [f, ofReal_norm]
      rw [hfeq, ← hlin]
      exact ENNReal.ofReal_le_ofReal hlt_j.le
    filter_upwards [ae_lt_top' (AEMeasurable.tsum hf_m) htsum_lt.ne] with x hx
    have hnn : Summable (fun j ↦ ‖u (φ (ψ (j + 1))) (x, t) - u (φ (ψ j)) (x, t)‖₊) :=
      ENNReal.tsum_coe_ne_top_iff_summable.mp (by simpa [f, eNorm_eq_nnNorm] using hx.ne)
    have h_eq : ∀ j, dist (u (φ (ψ j)) (x, t)) (u (φ (ψ (j + 1))) (x, t)) =
        (‖u (φ (ψ (j + 1))) (x, t) - u (φ (ψ j)) (x, t)‖₊ : ℝ) := fun j ↦ by
      rw [dist_comm, dist_eq_norm, coe_nnNorm]
    obtain ⟨L, hL⟩ := cauchySeq_tendsto_of_complete (cauchySeq_of_summable_dist
      (f := fun j ↦ u (φ (ψ j)) (x, t))
      ((NNReal.summable_coe.mpr hnn).congr fun j ↦ (h_eq j).symm))
    dsimp only [u_lim]; rwa [hL.limUnder_eq]
  have hae_Q₃ : ∀ᵐ z ∂volume.restrict Q₃,
      Tendsto (fun j ↦ u (φ (ψ j)) z) atTop (𝓝 (u_lim z)) := by
    have hprod : (volume : Measure Spacetime3).restrict Q₃ =
        (volume.restrict B₃).prod (volume.restrict I₃) := by
      rw [hQ₃_eq, Measure.volume_eq_prod, Measure.prod_restrict]
    let f : ℕ → Spacetime3 → ℝ≥0∞ := fun j z ↦ ‖u (φ (ψ (j + 1))) z - u (φ (ψ j)) z‖ₑ
    have hf_m : ∀ j, AEMeasurable (f j) (volume.restrict Q₃) := fun j ↦
      ((((isSuitableWeakSolutionOn_iff.mp (hsw (φ (ψ (j + 1))))).2.2.1.mono_measure
        (Measure.restrict_mono hQ₃_sub_1 le_rfl)).sub
        ((isSuitableWeakSolutionOn_iff.mp (hsw (φ (ψ j)))).2.2.1.mono_measure
          (Measure.restrict_mono hQ₃_sub_1 le_rfl)))).eNorm
    have htsum_lt : (∫⁻ z in Q₃, ∑' j, f j z) < ⊤ := by
      rw [lintegral_tsum hf_m]
      refine (tsum_le_tsum fun j ↦ ?_).trans_lt (by
        have hs : Summable (fun j : ℕ ↦ (3 / 4 : ℝ) ^ 2 * (1 / 2 : ℝ) ^ j) :=
          (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
        rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) hs]
        exact ENNReal.ofReal_lt_top)
      rw [hprod, lintegral_prod_symm _ (hprod ▸ hf_m j)]
      calc ∫⁻ t in I₃, ∫⁻ x in B₃, f j (x, t)
          ≤ ∫⁻ _ in I₃, ENNReal.ofReal ((1 / 2 : ℝ) ^ j) :=
            setLIntegral_mono_ae' measurableSet_Ioo (Eventually.of_forall fun t ht ↦ by
              obtain ⟨_, hint_j, hlt_j⟩ := hψ_l1 j (ψ (j + 1)) (hψ_mono (Nat.lt_succ_self j)).le
                (ψ j) le_rfl t ⟨ht.1.le, ht.2.le⟩
              have hlin := ofReal_integral_eq_lintegral_ofReal hint_j
                (Eventually.of_forall fun _ ↦ norm_nonneg _)
              have hfeq : (∫⁻ x in B₃, f j (x, t)) =
                  ∫⁻ x in B₃, ENNReal.ofReal ‖u (φ (ψ (j + 1))) (x, t) - u (φ (ψ j)) (x, t)‖ :=
                lintegral_congr fun _ ↦ by simp [f, ofReal_norm]
              rw [hfeq, ← hlin]
              exact ENNReal.ofReal_le_ofReal hlt_j.le)
        _ = ENNReal.ofReal ((3 / 4 : ℝ) ^ 2 * (1 / 2 : ℝ) ^ j) := by
            rw [setLIntegral_const, Real.volume_Ioo, sub_neg_eq_add, zero_add, mul_comm,
              ENNReal.ofReal_mul (sq_nonneg _)]
    filter_upwards [ae_lt_top' (AEMeasurable.tsum hf_m) htsum_lt.ne] with z hz
    have hnn : Summable (fun j ↦ ‖u (φ (ψ (j + 1))) z - u (φ (ψ j)) z‖₊) :=
      ENNReal.tsum_coe_ne_top_iff_summable.mp (by simpa [f, eNorm_eq_nnNorm] using hz.ne)
    have h_eq : ∀ j, dist (u (φ (ψ j)) z) (u (φ (ψ (j + 1))) z) =
        (‖u (φ (ψ (j + 1))) z - u (φ (ψ j)) z‖₊ : ℝ) := fun j ↦ by
      rw [dist_comm, dist_eq_norm, coe_nnNorm]
    obtain ⟨L, hL⟩ := cauchySeq_tendsto_of_complete (cauchySeq_of_summable_dist
      (f := fun j ↦ u (φ (ψ j)) z)
      ((NNReal.summable_coe.mpr hnn).congr fun j ↦ (h_eq j).symm))
    dsimp only [u_lim]; rwa [hL.limUnder_eq]
  have hulim_m : AEStronglyMeasurable u_lim (volume.restrict Q₃) :=
    aestronglyMeasurable_of_tendsto_ae atTop (fun j ↦
      (isSuitableWeakSolutionOn_iff.mp (hsw (φ (ψ j)))).2.2.1.mono_measure
        (Measure.restrict_mono hQ₃_sub_1 le_rfl)) hae_Q₃
  have hulim_slice_m : ∀ t ∈ Icc (-(3 / 4 : ℝ) ^ 2) 0,
      AEStronglyMeasurable (fun x ↦ u_lim (x, t)) (volume.restrict B₃) := fun t ht ↦
    aestronglyMeasurable_of_tendsto_ae atTop (fun j ↦
      (((isSuitableWeakSolutionOn_iff.mp (hsw (φ (ψ j)))).2.2.2.2.2.1 t
        ⟨by linarith [ht.1], ht.2⟩).mono_set hB₃_sub_1).aestronglyMeasurable) (hae_slice t ht)
  -- 5. Uniform-in-t L^{9/8}(B₃) convergence u (φ k) -> u_lim via Fatou
  have hunif_l98 : ∀ ε : ℝ, 0 < ε → ∀ᶠ k in atTop, ∀ t ∈ Icc (-(3 / 4 : ℝ) ^ 2) 0,
      IntegrableOn (fun x ↦ ‖u (φ k) (x, t) - u_lim (x, t)‖ ^ (9 / 8 : ℝ)) B₃ volume ∧
      (∫ x in B₃, ‖u (φ k) (x, t) - u_lim (x, t)‖ ^ (9 / 8 : ℝ)) < ε := by
    intro ε hε
    obtain ⟨N, hN⟩ := hφ_cauchy (ε / 2) (half_pos hε)
    refine eventually_atTop.mpr ⟨N, fun k hk t ht ↦ ?_⟩
    have huk_m : AEStronglyMeasurable (fun x ↦ u (φ k) (x, t)) (volume.restrict B₃) :=
      (((isSuitableWeakSolutionOn_iff.mp (hsw (φ k))).2.2.2.2.2.1 t
        ⟨by linarith [ht.1], ht.2⟩).mono_set hB₃_sub_1).aestronglyMeasurable
    have hdiff_m : AEStronglyMeasurable (fun x ↦ ‖u (φ k) (x, t) - u_lim (x, t)‖ ^ (9 / 8 : ℝ))
        (volume.restrict B₃) :=
      (Real.continuous_rpow_const (by norm_num : (0 : ℝ) ≤ 9 / 8)).comp_aestronglyMeasurable
        (huk_m.sub (hulim_slice_m t ht)).norm
    have hlim_ae : (fun x ↦ ENNReal.ofReal (‖u (φ k) (x, t) - u_lim (x, t)‖ ^ (9 / 8 : ℝ)))
        =ᵐ[volume.restrict B₃]
        fun x ↦ liminf (fun j ↦ ENNReal.ofReal
          (‖u (φ k) (x, t) - u (φ (ψ (j + N))) (x, t)‖ ^ (9 / 8 : ℝ))) atTop := by
      filter_upwards [hae_slice t ht] with x hx
      have htend : Tendsto (fun j ↦ ENNReal.ofReal
          (‖u (φ k) (x, t) - u (φ (ψ (j + N))) (x, t)‖ ^ (9 / 8 : ℝ))) atTop
          (𝓝 (ENNReal.ofReal (‖u (φ k) (x, t) - u_lim (x, t)‖ ^ (9 / 8 : ℝ)))) :=
        ENNReal.continuous_ofReal.continuousAt.tendsto.comp
          ((Real.continuous_rpow_const (by norm_num : (0 : ℝ) ≤ 9 / 8)).continuousAt.tendsto.comp
            (tendsto_const_nhds.sub (hx.comp (tendsto_add_atTop_nat N))).norm)
      exact htend.liminf_eq.symm
    have hfatou : ∫⁻ x in B₃, ENNReal.ofReal (‖u (φ k) (x, t) - u_lim (x, t)‖ ^ (9 / 8 : ℝ)) ≤
        ENNReal.ofReal (ε / 2) := by
      rw [lintegral_congr_ae hlim_ae]
      refine (lintegral_liminf_le' fun j ↦ ENNReal.continuous_ofReal.measurable.comp_aemeasurable
        (hN k hk (ψ (j + N)) (Nat.le_trans (Nat.le_add_left N j) (hψ_mono.id_le (j + N)))
          t ht).1.aestronglyMeasurable.aemeasurable).trans ?_
      refine liminf_le_of_frequently_le' (Eventually.of_forall fun j ↦ ?_).frequently
      obtain ⟨hint_j, hlt_j⟩ := hN k hk (ψ (j + N))
        (Nat.le_trans (Nat.le_add_left N j) (hψ_mono.id_le (j + N))) t ht
      have hlin := ofReal_integral_eq_lintegral_ofReal hint_j
        (Eventually.of_forall fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _)
      have hcongr : (∫⁻ x in B₃, (ENNReal.ofReal ∘ fun x ↦
            ‖u (φ k) (x, t) - u (φ (ψ (j + N))) (x, t)‖ ^ (9 / 8 : ℝ)) x) =
          ∫⁻ x in B₃, ENNReal.ofReal
            (‖u (φ k) (x, t) - u (φ (ψ (j + N))) (x, t)‖ ^ (9 / 8 : ℝ)) :=
        lintegral_congr fun _ ↦ rfl
      rw [hcongr, ← hlin]
      exact ENNReal.ofReal_le_ofReal hlt_j.le
    have hint_k : IntegrableOn (fun x ↦ ‖u (φ k) (x, t) - u_lim (x, t)‖ ^ (9 / 8 : ℝ)) B₃ volume :=
      ⟨hdiff_m, (lintegral_congr fun _ ↦ by
        rw [← ofReal_norm, Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]).trans_lt
        (hfatou.trans_lt ENNReal.ofReal_lt_top)⟩
    refine ⟨hint_k, ?_⟩
    have hle_half : (∫ x in B₃, ‖u (φ k) (x, t) - u_lim (x, t)‖ ^ (9 / 8 : ℝ)) ≤ ε / 2 := by
      have hlin := ofReal_integral_eq_lintegral_ofReal hint_k
        (Eventually.of_forall fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _)
      rw [← ENNReal.ofReal_le_ofReal_iff (half_pos hε).le, hlin]
      exact hfatou
    exact hle_half.trans_lt (half_lt_self hε)
  -- 6. Slicewise L² bound on B₃ for u_lim and locally integrable slices
  let E₃ : ℝ := (X.card : ℝ) * ((1 / 16 : ℝ) * K)
  have hE₃_nn : 0 ≤ E₃ := by positivity
  have hB_cov16 : B₃ ⊆ ⋃ x ∈ X, euclidBall x (1 / 16) := by
    refine Subset.trans ball_subset_closedBall (hX_cov.trans ?_)
    exact iUnion₂_mono fun x _ ↦ ball_subset_ball (by norm_num)
  have huk_ae : ∀ k, ∀ᵐ t ∂volume.restrict I₃,
      MemLp (fun x ↦ u k (x, t)) 2 (volume.restrict B₃) ∧
      (∫ x in B₃, ‖u k (x, t)‖ ^ 2) ≤ E₃ := by
    intro k
    have hw_ae : ∀ w ∈ W, ∀ᵐ t ∂volume.restrict (Ioo (w.2 - (1 / 16 : ℝ) ^ 2) w.2),
        MemLp (fun x ↦ u k (x, t)) 2 (volume.restrict (euclidBall w.1 (1 / 16))) ∧
        (∫ x in euclidBall w.1 (1 / 16), ‖u k (x, t)‖ ^ 2) ≤ (1 / 16 : ℝ) * K := by
      intro w hw
      obtain ⟨hL2_w, hK_w⟩ := hK_bound (hsw k) (hbdd k) w (hW_mem w hw)
      have hA_le : scaledEnergyA (u k) w (1 / 16) ≤ K := by
        linarith [scaledL3VelC_nonneg (u k) w (1 / 16), scaledPressureD_nonneg (π k) w (1 / 16),
          scaledDirichletE_nonneg (u k) w (by norm_num : (0 : ℝ) ≤ 1 / 16)]
      exact (ae_setIntegral_ball_norm_sq_le_scaledEnergyA (by norm_num) hL2_w).mono
        fun t ⟨hlp, hle⟩ ↦ ⟨hlp, hle.trans (mul_le_mul_of_nonneg_left hA_le (by norm_num))⟩
    have hbad_null : volume ((⋃ w ∈ W, {t : ℝ | t ∈ Ioo (w.2 - (1 / 16 : ℝ) ^ 2) w.2 ∧
        ¬ (MemLp (fun x ↦ u k (x, t)) 2 (volume.restrict (euclidBall w.1 (1 / 16))) ∧
        (∫ x in euclidBall w.1 (1 / 16), ‖u k (x, t)‖ ^ 2) ≤ (1 / 16 : ℝ) * K)}) ∩ I₃) = 0 := by
      refine measure_mono_null inter_subset_left ?_
      refine (measure_biUnion_null_iff W.countable_toSet).mpr fun w hw ↦ ?_
      have h0 := ae_iff.mp (hw_ae w hw)
      rw [Measure.restrict_apply' measurableSet_Ioo] at h0
      have hset : {t : ℝ | t ∈ Ioo (w.2 - (1 / 16 : ℝ) ^ 2) w.2 ∧
          ¬ (MemLp (fun x ↦ u k (x, t)) 2 (volume.restrict (euclidBall w.1 (1 / 16))) ∧
            (∫ x in euclidBall w.1 (1 / 16), ‖u k (x, t)‖ ^ 2) ≤ (1 / 16 : ℝ) * K)} =
          {a | ¬ (MemLp (fun x ↦ u k (x, a)) 2 (volume.restrict (euclidBall w.1 (1 / 16))) ∧
            (∫ x in euclidBall w.1 (1 / 16), ‖u k (x, a)‖ ^ 2) ≤ (1 / 16 : ℝ) * K)} ∩
            Ioo (w.2 - (1 / 16 : ℝ) ^ 2) w.2 := by
        ext t; simp [and_comm]
      rw [hset]; exact h0
    rw [ae_iff, Measure.restrict_apply' measurableSet_Ioo]
    refine measure_mono_null (fun t (ht : ¬ (MemLp (fun x ↦ u k (x, t)) 2 (volume.restrict B₃) ∧
        (∫ x in B₃, ‖u k (x, t)‖ ^ 2) ≤ E₃) ∧ t ∈ I₃) ↦ ?_) hbad_null
    obtain ⟨s, hsJ, hts⟩ := mem_iUnion₂.mp (hJ_cov_open ht.2)
    have hbad_ex : ∃ w ∈ W, t ∈ Ioo (w.2 - (1 / 16 : ℝ) ^ 2) w.2 ∧
        ¬ (MemLp (fun x ↦ u k (x, t)) 2 (volume.restrict (euclidBall w.1 (1 / 16))) ∧
          (∫ x in euclidBall w.1 (1 / 16), ‖u k (x, t)‖ ^ 2) ≤ (1 / 16 : ℝ) * K) := by
      by_contra hnone
      have hgood_X : ∀ x ∈ X,
          MemLp (fun y ↦ u k (y, t)) 2 (volume.restrict (euclidBall x (1 / 16))) ∧
          (∫ y in euclidBall x (1 / 16), ‖u k (y, t)‖ ^ 2) ≤ (1 / 16 : ℝ) * K := by
        intro x hx
        by_contra hbad
        exact hnone ⟨(x, s), Finset.mem_product.mpr ⟨hx, hsJ⟩, hts, hbad⟩
      have hu_m_t : AEStronglyMeasurable (fun x ↦ u k (x, t)) (volume.restrict B₃) :=
        (((isSuitableWeakSolutionOn_iff.mp (hsw k)).2.2.2.2.2.1 t
          ⟨by linarith [ht.2.1], ht.2.2.le⟩).mono_set hB₃_sub_1).aestronglyMeasurable
      obtain ⟨hint_sq, hle_sq⟩ := setIntegral_finset_biUnion_le X (fun x ↦ euclidBall x (1 / 16)) B₃
        hB_cov16 (fun _ ↦ sq_nonneg _) fun x hx ↦
          (memLp_two_iff_integrable_sq_norm (hgood_X x hx).1.aestronglyMeasurable).mp
            (hgood_X x hx).1
      exact ht.1 ⟨(memLp_two_iff_integrable_sq_norm hu_m_t).mpr hint_sq,
        hle_sq.trans ((Finset.sum_le_sum fun x hx ↦ (hgood_X x hx).2).trans_eq (by simp [E₃]))⟩
    obtain ⟨w, hwW, hwt⟩ := hbad_ex
    exact ⟨mem_iUnion₂.mpr ⟨w, hwW, hwt⟩, ht.2⟩
  have hulim_l2_ae : ∀ᵐ t ∂volume.restrict I₃,
      MemLp (fun x ↦ u_lim (x, t)) 2 (volume.restrict B₃) ∧
      (∫ x in B₃, ‖u_lim (x, t)‖ ^ 2) ≤ E₃ := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo, ae_all_iff.mpr fun j ↦ huk_ae (φ (ψ j))]
      with t ht hall
    have hconv_x := hae_slice t ⟨ht.1.le, ht.2.le⟩
    have hv_m : AEStronglyMeasurable (fun x ↦ u_lim (x, t)) (volume.restrict B₃) :=
      hulim_slice_m t ⟨ht.1.le, ht.2.le⟩
    let f : ℕ → Vec3 → ENNReal := fun j x ↦ ENNReal.ofReal (‖u (φ (ψ j)) (x, t)‖ ^ 2)
    have hlim_ae : (fun x ↦ ENNReal.ofReal (‖u_lim (x, t)‖ ^ 2)) =ᵐ[volume.restrict B₃]
        fun x ↦ liminf (fun j ↦ f j x) atTop := by
      filter_upwards [hconv_x] with x hx
      exact (ENNReal.continuous_ofReal.continuousAt.tendsto.comp (hx.norm.pow 2)).liminf_eq.symm
    have hfatou : ∫⁻ x in B₃, ENNReal.ofReal (‖u_lim (x, t)‖ ^ 2) ≤ ENNReal.ofReal E₃ := by
      rw [lintegral_congr_ae hlim_ae]
      refine (lintegral_liminf_le' fun j ↦ ENNReal.continuous_ofReal.measurable.comp_aemeasurable
        ((hall j).1.aestronglyMeasurable.norm.pow 2).aemeasurable).trans ?_
      refine liminf_le_of_frequently_le' (Eventually.of_forall fun j ↦ ?_).frequently
      have hj_int := (memLp_two_iff_integrable_sq_norm
        (hall j).1.aestronglyMeasurable).mp (hall j).1
      have hlin := ofReal_integral_eq_lintegral_ofReal hj_int
        (Eventually.of_forall fun _ ↦ sq_nonneg _)
      have hcongr : (∫⁻ a in B₃, (ENNReal.ofReal ∘ ((fun x ↦ ‖u (φ (ψ j)) (x, t)‖) ^ 2)) a) =
          ∫⁻ x in B₃, ENNReal.ofReal (‖u (φ (ψ j)) (x, t)‖ ^ 2) :=
        lintegral_congr fun _ ↦ rfl
      rw [hcongr, ← hlin]
      exact ENNReal.ofReal_le_ofReal (hall j).2
    have hv_sq_int : Integrable (fun x ↦ ‖u_lim (x, t)‖ ^ 2) (volume.restrict B₃) :=
      ⟨hv_m.norm.pow 2, (lintegral_congr fun _ ↦ by
        rw [← ofReal_norm, Real.norm_of_nonneg (sq_nonneg _)]).trans_lt
        (hfatou.trans_lt ENNReal.ofReal_lt_top)⟩
    refine ⟨(memLp_two_iff_integrable_sq_norm hv_m).mpr hv_sq_int, ?_⟩
    have hlin_v := ofReal_integral_eq_lintegral_ofReal hv_sq_int
      (Eventually.of_forall fun _ ↦ sq_nonneg _)
    rw [← ENNReal.ofReal_le_ofReal_iff hE₃_nn, hlin_v]
    exact hfatou
  have hulim_slice_loc : ∀ t ∈ Icc (-(3 / 4 : ℝ) ^ 2) 0,
      LocallyIntegrableOn (fun x ↦ u_lim (x, t)) B₃ volume := by
    intro t ht
    obtain ⟨k, hk⟩ := (hunif_l98 1 zero_lt_one).exists
    have h98 := (hk t ht).1
    have hdiff_m : AEStronglyMeasurable (fun x ↦ u (φ k) (x, t) - u_lim (x, t))
        (volume.restrict B₃) :=
      ((((isSuitableWeakSolutionOn_iff.mp (hsw (φ k))).2.2.2.2.2.1 t
        ⟨by linarith [ht.1], ht.2⟩).mono_set hB₃_sub_1).aestronglyMeasurable).sub
        (hulim_slice_m t ht)
    have hdiff_l1 : IntegrableOn (fun x ↦ u (φ k) (x, t) - u_lim (x, t)) B₃ volume := by
      refine (integrable_norm_iff hdiff_m).mp ?_
      have hdom := (integrableOn_const (C := (1 : ℝ)) (hs := hB₃_fin.ne)).add h98
      exact hdom.mono' hdiff_m.norm (Eventually.of_forall fun x ↦ by
        rw [Real.norm_of_nonneg (norm_nonneg _)]
        simpa using le_add_rpow_nine_eighths (norm_nonneg (u (φ k) (x, t) - u_lim (x, t)))
          zero_lt_one)
    have huk_loc := ((isSuitableWeakSolutionOn_iff.mp (hsw (φ k))).2.2.2.2.2.1 t
      ⟨by linarith [ht.1], ht.2⟩).mono_set hB₃_sub_1
    exact (huk_loc.sub hdiff_l1.locallyIntegrableOn).congr
      (Eventually.of_forall fun x ↦ sub_sub_cancel _ _)
  refine ⟨φ, u_lim, π_lim, fun k ↦ G₀ (φ k), G_lim, K₁₀, E₃, C_G, C_π, hφ_mono, hK₁₀_nn, hE₃_nn,
    hCG_nn, hCπ_nn, hulim_m, fun t ht ↦ ⟨hulim_slice_m t ht, hulim_slice_loc t ht⟩, hunif_l98,
    fun k ↦ h103_all (φ k), hulim_l2_ae, fun k ↦ ?_, hGlim_m, hGlim_int, hG_weak_φ,
    fun k ↦ hπ_all (φ k), hπlim_m, hπlim_int, hπ_weak⟩
  obtain ⟨_, _, hslice_k, _, _, hmom_k, hlocE_k⟩ := hG₀ (φ k)
  exact ⟨hslice_k.mono fun _ ht ↦ ⟨ht.1, ht.2.2⟩, (hG_all (φ k)).1, (hG_all (φ k)).2.1,
    (hG_all (φ k)).2.2, hmom_k, hlocE_k⟩

/-! ### Step B: Weak spatial velocity gradient of the unit-ball limit via Mazur's lemma -/

/-- Identifies the weak $L^2$ gradient limit `G_lim` as the slicewise weak spatial velocity
gradient of `u_lim` on $B(0, 3/4)$ for almost every $t \in (-(3/4)^2, 0)$ via Mazur's lemma. -/
theorem ae_hasWeakVelGradOn_unitBall_limit
    {u_seq : ℕ → Spacetime3 → Vec3} {u_lim : Spacetime3 → Vec3}
    {G_seq : ℕ → Spacetime3 → VelGrad3} {G_lim : Spacetime3 → VelGrad3}
    (hulim_loc : ∀ t ∈ Icc (-(3 / 4 : ℝ) ^ 2) 0,
      LocallyIntegrableOn (fun x ↦ u_lim (x, t)) (euclidBall 0 (3 / 4)) volume)
    (hunif_l98 : ∀ ε : ℝ, 0 < ε → ∀ᶠ k in atTop, ∀ t ∈ Icc (-(3 / 4 : ℝ) ^ 2) 0,
      IntegrableOn (fun x ↦ ‖u_seq k (x, t) - u_lim (x, t)‖ ^ (9 / 8 : ℝ))
        (euclidBall 0 (3 / 4)) volume ∧
      (∫ x in euclidBall 0 (3 / 4), ‖u_seq k (x, t) - u_lim (x, t)‖ ^ (9 / 8 : ℝ)) < ε)
    (hulim_l2 : ∀ᵐ t ∂volume.restrict (Ioo (-(3 / 4 : ℝ) ^ 2) 0),
      MemLp (fun x ↦ u_lim (x, t)) 2 (volume.restrict (euclidBall 0 (3 / 4))))
    (hu_slice : ∀ k, ∀ᵐ t ∂volume.restrict (Ioo (-(3 / 4 : ℝ) ^ 2) 0),
      MemLp (fun x ↦ u_seq k (x, t)) 2 (volume.restrict (euclidBall 0 (3 / 4))) ∧
      HasWeakVelGradOn (euclidBall 0 (3 / 4)) (fun x ↦ u_seq k (x, t)) (fun x ↦ G_seq k (x, t)))
    (hG_m : ∀ k, AEStronglyMeasurable (G_seq k) (volume.restrict (parabolicCyl (0, 0) (3 / 4))))
    (hG_int : ∀ k, IntegrableOn (fun z ↦ velGradNormSq (G_seq k z))
      (parabolicCyl (0, 0) (3 / 4)) volume)
    (hGlim_m : AEStronglyMeasurable G_lim (volume.restrict (parabolicCyl (0, 0) (3 / 4))))
    (hGlim_int : IntegrableOn (fun z ↦ velGradNormSq (G_lim z))
      (parabolicCyl (0, 0) (3 / 4)) volume)
    (hG_weak : ∀ i j : Fin 3, ∀ h : Spacetime3 → ℝ,
      MemLp h 2 (volume.restrict (parabolicCyl (0, 0) (3 / 4))) →
      Tendsto (fun k ↦ ∫ z in parabolicCyl (0, 0) (3 / 4), G_seq k z i j * h z) atTop
        (𝓝 (∫ z in parabolicCyl (0, 0) (3 / 4), G_lim z i j * h z))) :
    ∀ᵐ t ∂volume.restrict (Ioo (-(3 / 4 : ℝ) ^ 2) 0),
      HasWeakVelGradOn (euclidBall 0 (3 / 4)) (fun x ↦ u_lim (x, t)) (fun x ↦ G_lim (x, t)) := by
  classical
  let B₃ : Set Vec3 := euclidBall 0 (3 / 4)
  let I₃ : Set ℝ := Ioo (-(3 / 4 : ℝ) ^ 2) 0
  let Q₃ : Set Spacetime3 := parabolicCyl (0, 0) (3 / 4)
  have hQ₃_eq : Q₃ = B₃ ×ˢ I₃ := by
    dsimp [Q₃, B₃, I₃]; rw [parabolicCyl_def, euclidBall_def, zero_sub]
  have hB₃_meas : MeasurableSet B₃ := (isOpen_euclidBall 0 (3 / 4)).measurableSet
  have hB₃_fin : volume B₃ < ⊤ := by dsimp [B₃]; rw [euclidBall_def]; exact measure_ball_lt_top
  have hQ₃_fin : volume Q₃ < ⊤ := volume_parabolicCyl_lt_top (0, 0) (3 / 4)
  let μB := volume.restrict B₃
  let νI := volume.restrict I₃
  have _ : IsFiniteMeasure μB := ⟨by rw [Measure.restrict_apply_univ]; exact hB₃_fin⟩
  have _ : IsFiniteMeasure (volume.restrict Q₃) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hQ₃_fin⟩
  have hprod : (volume : Measure Spacetime3).restrict Q₃ = μB.prod νI := by
    rw [hQ₃_eq, Measure.volume_eq_prod, Measure.prod_restrict]
  have hmazur : ∀ n : ℕ, ∃ (F : Finset ℕ) (c : ℕ → ℝ),
      (∀ k ∈ F, n ≤ k) ∧ (∀ k ∈ F, 0 ≤ c k) ∧ (∑ k ∈ F, c k = 1) ∧
      ∫ z, velGradNormSq (fun i j ↦ (∑ k ∈ F, c k * G_seq k z i j) - G_lim z i j)
        ∂volume.restrict Q₃ < (1 / 2 : ℝ) ^ n := fun n ↦
    PaperLib.Analysis.IncompressibleNavierStokesRegularity.exists_convex_comb_velGrad_close
      hG_m hG_int hGlim_m hGlim_int hG_weak n (by positivity)
  let F : ℕ → Finset ℕ := fun n ↦ Classical.choose (hmazur n)
  let c : ℕ → ℕ → ℝ := fun n ↦ Classical.choose (Classical.choose_spec (hmazur n))
  have hFc : ∀ n, (∀ k ∈ F n, n ≤ k) ∧ (∀ k ∈ F n, 0 ≤ c n k) ∧ (∑ k ∈ F n, c n k = 1) ∧
      ∫ z, velGradNormSq (fun i j ↦ (∑ k ∈ F n, c n k * G_seq k z i j) - G_lim z i j)
        ∂volume.restrict Q₃ < (1 / 2 : ℝ) ^ n :=
    fun n ↦ Classical.choose_spec (Classical.choose_spec (hmazur n))
  let K_n : ℕ → Spacetime3 → VelGrad3 := fun n z i j ↦ ∑ k ∈ F n, c n k * G_seq k z i j
  let d : ℕ → Spacetime3 → ℝ := fun n z ↦ velGradNormSq (fun i j ↦ K_n n z i j - G_lim z i j)
  have hd_int : ∀ n, Integrable (d n) (volume.restrict Q₃) := fun n ↦ by
    have hent : ∀ i j : Fin 3, MemLp (fun z ↦ K_n n z i j - G_lim z i j) 2 (volume.restrict Q₃) :=
      fun i j ↦ by
        have hK_lp_gen : ∀ T : Finset ℕ,
            MemLp (fun z ↦ ∑ k ∈ T, c n k * G_seq k z i j) 2 (volume.restrict Q₃) := by
          intro T
          induction T using Finset.induction_on with
          | empty => simp
          | @insert a s ha ih =>
              have h1 := (memLp_velGrad_entry_restrict (hG_m a) (hG_int a) i j).const_mul (c n a)
              exact (h1.add ih).ae_eq (Eventually.of_forall fun z ↦ (Finset.sum_insert ha).symm)
        exact (hK_lp_gen (F n)).sub (memLp_velGrad_entry_restrict hGlim_m hGlim_int i j)
    rw [show d n = fun z ↦ ∑ i : Fin 3, ∑ j : Fin 3, (K_n n z i j - G_lim z i j) ^ 2 from
      funext fun z ↦ velGradNormSq_apply _]
    exact integrable_finsetSum Finset.univ fun i _ ↦ integrable_finsetSum Finset.univ fun j _ ↦
      (memLp_two_iff_integrable_sq (hent i j).aestronglyMeasurable).mp (hent i j)
  have hd_meas : ∀ n, AEMeasurable (fun z ↦ ENNReal.ofReal (d n z)) (μB.prod νI) := fun n ↦
    ENNReal.continuous_ofReal.measurable.comp_aemeasurable
      (hprod ▸ (hd_int n).aestronglyMeasurable.aemeasurable)
  have hsum_lint : ∫⁻ t, (∑' n : ℕ, ∫⁻ x, ENNReal.ofReal (d n (x, t)) ∂μB) ∂νI < ⊤ := by
    rw [lintegral_tsum fun n ↦ AEMeasurable.lintegral_prod_left' (hd_meas n)]
    refine (tsum_le_tsum fun n ↦ ?_).trans_lt (by
      have hs : Summable (fun n : ℕ ↦ (1 / 2 : ℝ) ^ n) :=
        summable_geometric_of_lt_one (by norm_num) (by norm_num)
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) hs]
      exact ENNReal.ofReal_lt_top)
    rw [← lintegral_prod_symm _ (hd_meas n), ← hprod,
      ← ofReal_integral_eq_lintegral_ofReal (hd_int n)
        (Eventually.of_forall fun _ ↦ velGradNormSq_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (hFc n).2.2.2.le
  have hae_sum_lt : ∀ᵐ t ∂νI, (∑' n : ℕ, ∫⁻ x, ENNReal.ofReal (d n (x, t)) ∂μB) < ⊤ :=
    ae_lt_top' (AEMeasurable.tsum fun n ↦ AEMeasurable.lintegral_prod_left' (hd_meas n))
      hsum_lint.ne
  have hH_entry_slice : ∀ i j : Fin 3, ∀ᵐ t ∂νI, Integrable (fun x ↦ G_lim (x, t) i j) μB :=
    fun i j ↦ by
      have hint_ij : Integrable (fun z ↦ G_lim z i j) (μB.prod νI) := by
        rw [← hprod]
        exact (memLp_velGrad_entry_restrict hGlim_m hGlim_int i j).integrable one_le_two
      exact ((integrable_prod_iff' hint_ij.aestronglyMeasurable).mp hint_ij).1
  have hG_entry_slice : ∀ k (i j : Fin 3), ∀ᵐ t ∂νI,
      Integrable (fun x ↦ G_seq k (x, t) i j) μB := fun k i j ↦ by
    have hint_ij : Integrable (fun z ↦ G_seq k z i j) (μB.prod νI) := by
      rw [← hprod]
      exact (memLp_velGrad_entry_restrict (hG_m k) (hG_int k) i j).integrable one_le_two
    exact ((integrable_prod_iff' hint_ij.aestronglyMeasurable).mp hint_ij).1
  have hd_slice_int : ∀ n : ℕ, ∀ᵐ t ∂νI, Integrable (fun x ↦ d n (x, t)) μB := fun n ↦
    ((integrable_prod_iff' (hprod ▸ hd_int n).aestronglyMeasurable).mp (hprod ▸ hd_int n)).1
  filter_upwards [ae_restrict_mem measurableSet_Ioo, hae_sum_lt,
    ae_all_iff.mpr fun i ↦ ae_all_iff.mpr fun j ↦ hH_entry_slice i j,
    ae_all_iff.mpr fun k ↦ ae_all_iff.mpr fun i ↦ ae_all_iff.mpr fun j ↦ hG_entry_slice k i j,
    ae_all_iff.mpr hd_slice_int, ae_all_iff.mpr hu_slice, hulim_l2]
    with t ht hsum_t hH_ent_t hG_ent_t hd_t huk_t hulim_t
  have ht_icc : t ∈ Icc (-(3 / 4 : ℝ) ^ 2) 0 := ⟨ht.1.le, ht.2.le⟩
  have hv_loc : LocallyIntegrableOn (fun x ↦ u_lim (x, t)) B₃ volume := hulim_loc t ht_icc
  have hH_loc : ∀ i j : Fin 3, LocallyIntegrableOn (fun x ↦ G_lim (x, t) i j) B₃ volume :=
    fun i j ↦ IntegrableOn.locallyIntegrableOn (hH_ent_t i j)
  have hv_int : Integrable (fun x ↦ u_lim (x, t)) μB := hulim_t.integrable one_le_two
  have hl1_u : Tendsto (fun k ↦ ∫ x in B₃, ‖u_seq k (x, t) - u_lim (x, t)‖) atTop (𝓝 0) :=
    tendsto_setIntegral_ball_norm_sub_of_uniform_l98 (by norm_num) ht_icc fun ε hε ↦ by
      simpa only [unitBall_def, B₃] using hunif_l98 ε hε
  have hd_tend : Tendsto (fun n ↦ ∫ x in B₃, d n (x, t)) atTop (𝓝 0) := by
    let nn : ℕ → ℝ≥0 := fun n ↦ ⟨∫ x in B₃, d n (x, t),
      setIntegral_nonneg hB₃_meas fun _ _ ↦ velGradNormSq_nonneg _⟩
    have hcoe : ∀ n, (nn n : ENNReal) = ∫⁻ x, ENNReal.ofReal (d n (x, t)) ∂μB := fun n ↦ by
      rw [← ofReal_integral_eq_lintegral_ofReal (hd_t n)
        (Eventually.of_forall fun _ ↦ velGradNormSq_nonneg _)]
      exact (ENNReal.ofReal_eq_coe_nnreal _).symm
    have hsum_nn : Summable nn := ENNReal.tsum_coe_ne_top_iff_summable.mp (by
      rw [tsum_congr hcoe]; exact hsum_t.ne)
    exact (NNReal.summable_coe.mpr hsum_nn).tendsto_atTop_zero
  refine ⟨hv_loc, hH_loc, fun i φ_t hφ_cd hφ_cs hφ_sub ↦ ?_⟩
  obtain ⟨Cφ, _, hCφ⟩ := exists_bound_of_cont_cs hφ_cd.continuous hφ_cs
  have hgrad_cs : HasCompactSupport (∇ φ_t) :=
    hφ_cs.of_isClosed_subset (isClosed_tsupport _)
      (closure_minimal (fun _ hx ↦ by_contra fun h ↦ hx (TauCeti.gradient_of_notMem_tsupport h))
        (isClosed_tsupport _))
  obtain ⟨Cφ', hCφ'_nn, hCφ'⟩ := exists_bound_of_cont_cs (continuous_gradient_slice hφ_cd) hgrad_cs
  let w : ℕ → Vec3 → Vec3 := fun n x ↦ ∑ k ∈ F n, c n k • u_seq k (x, t)
  have hsum_coord : ∀ (T : Finset ℕ) (f : ℕ → Vec3), (∑ k ∈ T, f k) i = ∑ k ∈ T, f k i := by
    intro T f; induction T using Finset.induction_on with
    | empty => simp
    | insert a s ha ih => rw [Finset.sum_insert ha, PiLp.add_apply, Finset.sum_insert ha, ih]
  have hK_vec_eq : ∀ (n : ℕ) (T : Finset ℕ) (x : Vec3),
      WithLp.toLp 2 (fun j ↦ ∑ k ∈ T, c n k * G_seq k (x, t) i j) =
        ∑ k ∈ T, c n k • WithLp.toLp 2 (G_seq k (x, t) i) := by
    intro n T x; induction T using Finset.induction_on with
    | empty => ext j; simp
    | insert a s ha ih =>
        ext j
        simp only [Finset.sum_insert ha, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        rw [← ih]
  have hibp_n : ∀ n, (∫ x in B₃, w n x i • ∇ φ_t x) =
      -∫ x in B₃, φ_t x • WithLp.toLp 2 (K_n n (x, t) i) := fun n ↦ by
    have hL_pt : (fun x ↦ w n x i • ∇ φ_t x) =
        fun x ↦ ∑ k ∈ F n, c n k • (u_seq k (x, t) i • ∇ φ_t x) := by
      funext x; dsimp only [w]
      rw [hsum_coord (F n) (fun k ↦ c n k • u_seq k (x, t)), Finset.sum_smul]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [PiLp.smul_apply, smul_eq_mul, mul_smul]
    have hR_pt : (fun x ↦ φ_t x • WithLp.toLp 2 (K_n n (x, t) i)) =
        fun x ↦ ∑ k ∈ F n, c n k • (φ_t x • WithLp.toLp 2 (G_seq k (x, t) i)) := by
      funext x
      have hK_eq : WithLp.toLp 2 (K_n n (x, t) i) =
          ∑ k ∈ F n, c n k • WithLp.toLp 2 (G_seq k (x, t) i) := hK_vec_eq n (F n) x
      rw [hK_eq, Finset.smul_sum]
      exact Finset.sum_congr rfl fun k _ ↦ smul_comm (φ_t x) (c n k) _
    have hint_l : ∀ k ∈ F n, Integrable (fun x ↦ c n k • (u_seq k (x, t) i • ∇ φ_t x)) μB :=
      fun k _ ↦ by
        have hu_i : Integrable (fun x ↦ u_seq k (x, t) i) μB :=
          (EuclideanSpace.proj i : Vec3 →L[ℝ] ℝ).integrable_comp
            ((huk_t k).1.integrable one_le_two)
        have hm : AEStronglyMeasurable (fun x ↦ c n k • (u_seq k (x, t) i • ∇ φ_t x)) μB :=
          continuous_smul.comp_aestronglyMeasurable
            (aestronglyMeasurable_const.prodMk (continuous_smul.comp_aestronglyMeasurable
              (hu_i.aestronglyMeasurable.prodMk
                (continuous_gradient_slice hφ_cd).aestronglyMeasurable)))
        refine (hu_i.norm.const_mul (|c n k| * Cφ')).mono' hm (Eventually.of_forall fun x ↦ ?_)
        rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
        exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hCφ' x) (abs_nonneg _))
          (abs_nonneg _)).trans_eq (by ring)
    have hint_r : ∀ k ∈ F n,
        Integrable (fun x ↦ c n k • (φ_t x • WithLp.toLp 2 (G_seq k (x, t) i))) μB :=
      fun k _ ↦ by
        have hGv : Integrable (fun x ↦ WithLp.toLp 2 (G_seq k (x, t) i)) μB :=
          integrable_piLp_iff.mpr fun j ↦ hG_ent_t k i j
        have hm : AEStronglyMeasurable
            (fun x ↦ c n k • (φ_t x • WithLp.toLp 2 (G_seq k (x, t) i))) μB :=
          continuous_smul.comp_aestronglyMeasurable
            (aestronglyMeasurable_const.prodMk (continuous_smul.comp_aestronglyMeasurable
              (hφ_cd.continuous.aestronglyMeasurable.prodMk hGv.aestronglyMeasurable)))
        refine (hGv.norm.const_mul (|c n k| * Cφ)).mono' hm (Eventually.of_forall fun x ↦ ?_)
        rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
        exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
          (by simpa only [Real.norm_eq_abs] using hCφ x) (norm_nonneg _))
          (abs_nonneg _)).trans_eq (by ring)
    rw [hL_pt, integral_finsetSum (F n) hint_l, hR_pt, integral_finsetSum (F n) hint_r,
      ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [integral_smul, integral_smul, ← smul_neg]
    exact congrArg (c n k • ·) ((huk_t k).2.2.2 i φ_t hφ_cd hφ_cs hφ_sub)
  have hLHS_tend : Tendsto (fun n ↦ ∫ x in B₃, w n x i • ∇ φ_t x) atTop
      (𝓝 (∫ x in B₃, u_lim (x, t) i • ∇ φ_t x)) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    have hpos_C : 0 < Cφ' + 1 := by linarith
    obtain ⟨N, hN⟩ := eventually_atTop.mp ((tendsto_order.mp hl1_u).2 (ε / (Cφ' + 1))
      (div_pos hε hpos_C))
    refine eventually_atTop.mpr ⟨N, fun n hn ↦ ?_⟩
    rw [dist_eq_norm]
    have hint_w : Integrable (fun x ↦ w n x i • ∇ φ_t x) μB := by
      have hw_i : Integrable (fun x ↦ w n x i) μB := by
        have hpt : (fun x ↦ w n x i) = fun x ↦ ∑ k ∈ F n, c n k * u_seq k (x, t) i := by
          funext x; dsimp only [w]
          rw [hsum_coord (F n) (fun k ↦ c n k • u_seq k (x, t))]
          exact Finset.sum_congr rfl fun k _ ↦ by rw [PiLp.smul_apply, smul_eq_mul]
        rw [hpt]
        exact integrable_finsetSum (F n) fun k _ ↦
          ((EuclideanSpace.proj i : Vec3 →L[ℝ] ℝ).integrable_comp
            ((huk_t k).1.integrable one_le_two)).const_mul _
      refine (hw_i.norm.const_mul Cφ').mono'
        (continuous_smul.comp_aestronglyMeasurable
          (hw_i.aestronglyMeasurable.prodMk
            (continuous_gradient_slice hφ_cd).aestronglyMeasurable))
        (Eventually.of_forall fun x ↦ by
          rw [norm_smul]
          exact (mul_le_mul_of_nonneg_left (hCφ' x) (norm_nonneg _)).trans_eq (mul_comm _ _))
    have hint_v : Integrable (fun x ↦ u_lim (x, t) i • ∇ φ_t x) μB := by
      have hv_i := (EuclideanSpace.proj i : Vec3 →L[ℝ] ℝ).integrable_comp hv_int
      refine (hv_i.norm.const_mul Cφ').mono'
        (continuous_smul.comp_aestronglyMeasurable
          (hv_i.aestronglyMeasurable.prodMk
            (continuous_gradient_slice hφ_cd).aestronglyMeasurable))
        (Eventually.of_forall fun x ↦ by
          rw [norm_smul]
          exact (mul_le_mul_of_nonneg_left (hCφ' x) (norm_nonneg _)).trans_eq (mul_comm _ _))
    rw [← integral_sub hint_w hint_v]
    have hpt_bd : ∀ x : Vec3, ‖w n x i • ∇ φ_t x - u_lim (x, t) i • ∇ φ_t x‖ ≤
        Cφ' * ∑ k ∈ F n, c n k * ‖u_seq k (x, t) - u_lim (x, t)‖ := fun x ↦ by
      rw [show w n x i • ∇ φ_t x - u_lim (x, t) i • ∇ φ_t x =
        (w n x - u_lim (x, t)) i • ∇ φ_t x by rw [PiLp.sub_apply, sub_smul],
        norm_smul, Real.norm_eq_abs]
      have hconv : w n x - u_lim (x, t) =
          ∑ k ∈ F n, c n k • (u_seq k (x, t) - u_lim (x, t)) := by
        conv_lhs => rw [show u_lim (x, t) = ∑ k ∈ F n, c n k • u_lim (x, t) by
          rw [← Finset.sum_smul, (hFc n).2.2.1, one_smul]]
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun k _ ↦ (smul_sub _ _ _).symm
      have hcoord : |(w n x - u_lim (x, t)) i| ≤ ‖w n x - u_lim (x, t)‖ := by
        simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le (w n x - u_lim (x, t)) i
      have htri : ‖w n x - u_lim (x, t)‖ ≤
          ∑ k ∈ F n, c n k * ‖u_seq k (x, t) - u_lim (x, t)‖ := by
        rw [hconv]; refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k hk ↦ ?_)
        rw [norm_smul, Real.norm_of_nonneg ((hFc n).2.1 k hk)]
      exact ((mul_le_mul hcoord (hCφ' x) (norm_nonneg _) (norm_nonneg _)).trans
        (mul_le_mul_of_nonneg_right htri hCφ'_nn)).trans_eq (mul_comm _ _)
    have hint_k : ∀ k ∈ F n, Integrable (fun x ↦ c n k * ‖u_seq k (x, t) - u_lim (x, t)‖) μB :=
      fun k _ ↦ (((huk_t k).1.integrable one_le_two).sub hv_int).norm.const_mul _
    have hnorm_le : ‖∫ x in B₃, (w n x i • ∇ φ_t x - u_lim (x, t) i • ∇ φ_t x)‖ ≤
        Cφ' * ∑ k ∈ F n, c n k * ∫ x in B₃, ‖u_seq k (x, t) - u_lim (x, t)‖ := by
      refine (norm_integral_le_integral_norm _).trans ((integral_mono (hint_w.sub hint_v).norm
        ((integrable_finsetSum (F n) hint_k).const_mul Cφ') hpt_bd).trans_eq ?_)
      rw [integral_const_mul, integral_finsetSum (F n) hint_k]
      exact congrArg (Cφ' * ·) (Finset.sum_congr rfl fun k _ ↦ integral_const_mul _ _)
    have hsum_le : ∑ k ∈ F n, c n k * ∫ x in B₃, ‖u_seq k (x, t) - u_lim (x, t)‖ ≤
        ε / (Cφ' + 1) := by
      calc ∑ k ∈ F n, c n k * ∫ x in B₃, ‖u_seq k (x, t) - u_lim (x, t)‖
          ≤ ∑ k ∈ F n, c n k * (ε / (Cφ' + 1)) :=
            Finset.sum_le_sum fun k hk ↦ mul_le_mul_of_nonneg_left
              (hN k (le_trans hn ((hFc n).1 k hk))).le ((hFc n).2.1 k hk)
        _ = ε / (Cφ' + 1) := by rw [← Finset.sum_mul, (hFc n).2.2.1, one_mul]
    calc ‖∫ x in B₃, (w n x i • ∇ φ_t x - u_lim (x, t) i • ∇ φ_t x)‖
        ≤ Cφ' * (ε / (Cφ' + 1)) := hnorm_le.trans (mul_le_mul_of_nonneg_left hsum_le hCφ'_nn)
      _ < (Cφ' + 1) * (ε / (Cφ' + 1)) :=
          mul_lt_mul_of_pos_right (by linarith) (div_pos hε hpos_C)
      _ = ε := mul_div_cancel₀ ε hpos_C.ne'
  have hRHS_tend : Tendsto (fun n ↦ -∫ x in B₃, φ_t x • WithLp.toLp 2 (K_n n (x, t) i)) atTop
      (𝓝 (-∫ x in B₃, φ_t x • WithLp.toLp 2 (G_lim (x, t) i))) := by
    refine Tendsto.neg ?_
    rw [Metric.tendsto_nhds]
    intro ε hε
    let Mφ : ℝ := Cφ + 1
    have hMφ : 0 < Mφ := by linarith
    let δ : ℝ := ε / (2 * Mφ * (volume.real B₃ + 1))
    have hδ : 0 < δ := by have : 0 ≤ volume.real B₃ := measureReal_nonneg; positivity
    obtain ⟨N, hN⟩ := eventually_atTop.mp ((tendsto_order.mp hd_tend).2 (δ * ε / (2 * Mφ))
      (by positivity))
    refine eventually_atTop.mpr ⟨N, fun n hn ↦ ?_⟩
    rw [dist_eq_norm]
    have hK_vec : Integrable (fun x ↦ WithLp.toLp 2 (K_n n (x, t) i)) μB :=
      integrable_piLp_iff.mpr fun j ↦
        integrable_finsetSum (F n) fun k _ ↦ (hG_ent_t k i j).const_mul (c n k)
    have hH_vec : Integrable (fun x ↦ WithLp.toLp 2 (G_lim (x, t) i)) μB :=
      integrable_piLp_iff.mpr fun j ↦ hH_ent_t i j
    have hint_K : Integrable (fun x ↦ φ_t x • WithLp.toLp 2 (K_n n (x, t) i)) μB :=
      (hK_vec.norm.const_mul Cφ).mono'
        (continuous_smul.comp_aestronglyMeasurable
          (hφ_cd.continuous.aestronglyMeasurable.prodMk hK_vec.aestronglyMeasurable))
        (Eventually.of_forall fun x ↦ by
          rw [norm_smul, Real.norm_eq_abs]
          exact mul_le_mul_of_nonneg_right (by simpa only [Real.norm_eq_abs] using hCφ x)
            (norm_nonneg _))
    have hint_H : Integrable (fun x ↦ φ_t x • WithLp.toLp 2 (G_lim (x, t) i)) μB :=
      (hH_vec.norm.const_mul Cφ).mono'
        (continuous_smul.comp_aestronglyMeasurable
          (hφ_cd.continuous.aestronglyMeasurable.prodMk hH_vec.aestronglyMeasurable))
        (Eventually.of_forall fun x ↦ by
          rw [norm_smul, Real.norm_eq_abs]
          exact mul_le_mul_of_nonneg_right (by simpa only [Real.norm_eq_abs] using hCφ x)
            (norm_nonneg _))
    rw [← integral_sub hint_K hint_H]
    have hc_δ : IntegrableOn (fun _ : Vec3 ↦ δ) B₃ volume :=
      integrableOn_const (C := δ) (hs := hB₃_fin.ne)
    have hdom : IntegrableOn (fun x ↦ Mφ * (δ + δ⁻¹ * d n (x, t))) B₃ volume :=
      (hc_δ.add ((hd_t n).const_mul δ⁻¹)).const_mul Mφ
    have hpt : ∀ x : Vec3, ‖φ_t x • WithLp.toLp 2 (K_n n (x, t) i) -
        φ_t x • WithLp.toLp 2 (G_lim (x, t) i)‖ ≤ Mφ * (δ + δ⁻¹ * d n (x, t)) := fun x ↦ by
      rw [← smul_sub, norm_smul, Real.norm_eq_abs]
      have hvec : WithLp.toLp 2 (K_n n (x, t) i) - WithLp.toLp 2 (G_lim (x, t) i) =
          WithLp.toLp 2 (fun j ↦ K_n n (x, t) i j - G_lim (x, t) i j) := by ext j; rfl
      have hsq : ‖WithLp.toLp 2 (K_n n (x, t) i) - WithLp.toLp 2 (G_lim (x, t) i)‖ ^ 2 ≤
          d n (x, t) := by
        rw [hvec]; exact velGrad_row_norm_sq_le (fun a b ↦ K_n n (x, t) a b - G_lim (x, t) a b) i
      have hlin : ‖WithLp.toLp 2 (K_n n (x, t) i) - WithLp.toLp 2 (G_lim (x, t) i)‖ ≤
          δ + δ⁻¹ * d n (x, t) := by
        by_cases h : ‖WithLp.toLp 2 (K_n n (x, t) i) - WithLp.toLp 2 (G_lim (x, t) i)‖ ≤ δ
        · linarith [mul_nonneg (inv_nonneg.mpr hδ.le)
            (velGradNormSq_nonneg (fun a b ↦ K_n n (x, t) a b - G_lim (x, t) a b))]
        · push Not at h
          have h1 : 1 ≤ δ⁻¹ * ‖WithLp.toLp 2 (K_n n (x, t) i) -
              WithLp.toLp 2 (G_lim (x, t) i)‖ := by
            rw [inv_mul_eq_div, one_le_div hδ]; exact h.le
          have h2 : ‖WithLp.toLp 2 (K_n n (x, t) i) - WithLp.toLp 2 (G_lim (x, t) i)‖ ≤
              ‖WithLp.toLp 2 (K_n n (x, t) i) - WithLp.toLp 2 (G_lim (x, t) i)‖ *
                (δ⁻¹ * ‖WithLp.toLp 2 (K_n n (x, t) i) - WithLp.toLp 2 (G_lim (x, t) i)‖) :=
            (mul_one _).symm.trans_le (mul_le_mul_of_nonneg_left h1 (norm_nonneg _))
          nlinarith [inv_nonneg.mpr hδ.le]
      have hφ_le : |φ_t x| ≤ Mφ := by
        have hx := hCφ x; rw [Real.norm_eq_abs] at hx; dsimp [Mφ]; linarith
      exact mul_le_mul hφ_le hlin (norm_nonneg _) hMφ.le
    have hbd_int : ‖∫ x in B₃, (φ_t x • WithLp.toLp 2 (K_n n (x, t) i) -
        φ_t x • WithLp.toLp 2 (G_lim (x, t) i))‖ ≤
        Mφ * (volume.real B₃ * δ + δ⁻¹ * ∫ x in B₃, d n (x, t)) := by
      refine (norm_integral_le_integral_norm _).trans
        ((integral_mono (hint_K.sub hint_H).norm hdom hpt).trans_eq ?_)
      rw [integral_const_mul, integral_add hc_δ ((hd_t n).const_mul δ⁻¹),
        setIntegral_const, smul_eq_mul, integral_const_mul]
    have h1 : Mφ * (volume.real B₃ * δ) ≤ ε / 2 := by
      have hpos_v : 0 < volume.real B₃ + 1 := by
        linarith [measureReal_nonneg (μ := (volume : Measure Vec3)) (s := B₃)]
      dsimp [δ]
      rw [show Mφ * (volume.real B₃ * (ε / (2 * Mφ * (volume.real B₃ + 1)))) =
        (ε / 2) * (volume.real B₃ / (volume.real B₃ + 1)) by
          field_simp [hMφ.ne', hpos_v.ne']]
      exact (mul_le_mul_of_nonneg_left ((div_le_one hpos_v).mpr (by linarith))
        (half_pos hε).le).trans_eq (mul_one _)
    have h2 : Mφ * (δ⁻¹ * ∫ x in B₃, d n (x, t)) < ε / 2 :=
      (mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left (hN n hn) (inv_pos.mpr hδ)) hMφ).trans_eq
        (by field_simp [hMφ.ne', hδ.ne'])
    linarith [hbd_int, mul_add Mφ (volume.real B₃ * δ) (δ⁻¹ * ∫ x in B₃, d n (x, t))]
  exact tendsto_nhds_unique hLHS_tend (hRHS_tend.congr fun n ↦ (hibp_n n).symm)

end IncompressibleNavierStokes

end
