module

public import PaperLib.Analysis.IncompressibleNavierStokesRegularity.Defs
public import PaperLib.Analysis.IncompressibleNavierStokesRegularity.ScaledEnergy

import PaperLib.Analysis.IncompressibleNavierStokesRegularity.Basic.Interpolation
import PaperLib.Analysis.IncompressibleNavierStokesRegularity.Compactness.Diagonal
import PaperLib.Analysis.IncompressibleNavierStokesRegularity.Compactness.InvadingLimit
import PaperLib.Analysis.IncompressibleNavierStokesRegularity.Compactness.StrongLimit
import PaperLib.Analysis.IncompressibleNavierStokesRegularity.Compactness.WeakCompact
import PaperLib.Analysis.Normed.Lp.WeakCompactness
import PaperLib.Analysis.IncompressibleNavierStokesRegularity.InvadingCompactness.CylinderPairing
import PaperLib.Analysis.IncompressibleNavierStokesRegularity.InvadingCompactness.CylinderUnitBall
import PaperLib.Analysis.IncompressibleNavierStokesRegularity.ParabolicScaling
import PaperLib.Analysis.IncompressibleNavierStokesRegularity.ScaledEnergy.LocalEnergy
import PaperLib.Analysis.IncompressibleNavierStokesRegularity.SuitabilityScaling
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Function.AEEqOfIntegral
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Local Parabolic Cylinder Compactness for Suitable Weak Solutions

Extracts a strongly $L^3_{\mathrm{loc}}$, uniformly slicewise $L^{9/8}$, weakly $L^2$ gradient,
and weakly $L^{3/2}$ pressure convergent subsequence from any sequence of suitable weak solutions
$(u_k, \pi_k)$ on a single fixed parabolic cylinder $Q(z_0, R_0)$ satisfying a uniform bound
$C(u_k; z_0, R_0) + D(\pi_k; z_0, R_0) \le M$, producing a suitable weak solution $(u_{\lim},
\pi_{\lim})$ on the interior cylinder $Q(z_0, \frac{3}{4} R_0)$, together with its subset
specialization and the unconditional (under standard Lean axioms) invading-slab compactness
theorems.

## Main declarations
* `IncompressibleNavierStokes.extract_suitable_subseq_on_unitBall`
* `IncompressibleNavierStokes.extract_suitable_subseq_on_cyl`
* `IncompressibleNavierStokes.extract_suitable_subseq_on_cyl_of_subset`
* `IncompressibleNavierStokes.ess_invading_stokes_compactness_proof`
* `IncompressibleNavierStokes.extract_invading_ancient_with_strong_l3`

## Source correspondence
* Localized cylinder compactness counterpart to `Compactness/InvadingLimit.lean` built on
  `InvadingCompactness/PressurePoissonBall.lean`, `InvadingCompactness/CylinderPairing.lean`,
  `InvadingCompactness/CylinderUnitBall.lean`, and `Compactness/HeatCompactness.lean`.
-/

public section

noncomputable section

namespace IncompressibleNavierStokes

open EuclideanSpace Filter MeasureTheory Metric Set Topology
open scoped ContDiff ENNReal Gradient Laplacian NNReal RealInnerProductSpace

private lemma exists_bound_of_cont_cs {α E : Type*} [TopologicalSpace α] [NormedAddCommGroup E]
    {f : α → E} (hf : Continuous f) (hcs : HasCompactSupport f) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ x, ‖f x‖ ≤ B := by
  obtain ⟨B, hB⟩ := hcs.exists_bound_of_continuous hf
  exact ⟨max B 0, le_max_right _ _, fun x ↦ (hB x).trans (le_max_left _ _)⟩

private lemma memLp_of_quasiMeasurePreserving_smul {α β E : Type*} [MeasurableSpace α]
    [MeasurableSpace β] [NormedAddCommGroup E] {μ : Measure α} {ν : Measure β} {f : β → E}
    {p : ℝ≥0∞} (e : α ≃ᵐ β) {c : ℝ≥0∞} (hc : c ≠ ⊤) (hmap : Measure.map e μ = c • ν)
    {S : Set α} {T : Set β} (hT : MeasurableSet T) (hpre : e ⁻¹' T = S)
    (hf : MemLp f p (ν.restrict T)) : MemLp (f ∘ e) p (μ.restrict S) := by
  have heq : Measure.map e (μ.restrict S) = c • (ν.restrict T) := Measure.ext fun A hA ↦ by
    rw [Measure.map_apply e.measurable hA, Measure.restrict_apply (e.measurable hA), ← hpre,
      ← preimage_inter, ← Measure.map_apply e.measurable (hA.inter hT), hmap, smul_apply,
      smul_apply, Measure.restrict_apply hA]
  have hf_smul : MemLp f p (c • (ν.restrict T)) := hf.smul_measure hc
  rw [← heq] at hf_smul
  exact (memLp_map_measure_iff hf_smul.aestronglyMeasurable e.measurable.aemeasurable).mp hf_smul

private lemma integrable_of_quasiMeasurePreserving_smul {α β E : Type*} [MeasurableSpace α]
    [MeasurableSpace β] [NormedAddCommGroup E] {μ : Measure α} {ν : Measure β} {f : β → E}
    (e : α ≃ᵐ β) {c : ℝ≥0∞} (hc : c ≠ ⊤) (hmap : Measure.map e μ = c • ν)
    {S : Set α} {T : Set β} (hT : MeasurableSet T) (hpre : e ⁻¹' T = S)
    (hf : Integrable f (ν.restrict T)) : Integrable (f ∘ e) (μ.restrict S) :=
  memLp_one_iff_integrable.mp
    (memLp_of_quasiMeasurePreserving_smul e hc hmap hT hpre (memLp_one_iff_integrable.mpr hf))

private lemma quasiMeasurePreserving_restrict_preimage {α β : Type*} [MeasurableSpace α]
    [MeasurableSpace β] {μ : Measure α} {ν : Measure β} (e : α ≃ᵐ β) {c : ℝ≥0∞}
    (hmap : Measure.map e μ = c • ν) {S : Set α} {T : Set β} (hT : MeasurableSet T)
    (hpre : e ⁻¹' T = S) : QuasiMeasurePreserving e (μ.restrict S) (ν.restrict T) :=
  ⟨e.measurable.aemeasurable, Measure.AbsolutelyContinuous.mk fun E hE hνE ↦ by
    rw [Measure.restrict_apply hE] at hνE
    rw [Measure.map_apply e.measurable hE, Measure.restrict_apply (e.measurable hE), ← hpre,
      ← preimage_inter, ← Measure.map_apply e.measurable (hE.inter hT), hmap, smul_apply,
      smul_eq_mul, hνE, mul_zero]⟩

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

private lemma unitBall_three_quarters_geom :
    parabolicCyl (0, 0) (3 / 4) = euclidBall (0 : Vec3) (3 / 4) ×ˢ Ioo (-(3 / 4 : ℝ) ^ 2) 0 ∧
    volume (euclidBall (0 : Vec3) (3 / 4)) < ⊤ ∧
    volume (parabolicCyl (0, 0) (3 / 4)) < ⊤ ∧
    euclidBall (0 : Vec3) (3 / 4) ⊆ euclidBall (0 : Vec3) 1 ∧
    Ioo (-(3 / 4 : ℝ) ^ 2) 0 ⊆ Ioo (-1 : ℝ) 0 ∧
    parabolicCyl (0, 0) (3 / 4) ⊆ euclidBall (0 : Vec3) 1 ×ˢ Ioo (-1 : ℝ) 0 := by
  have hQ : parabolicCyl (0, 0) (3 / 4) =
      euclidBall (0 : Vec3) (3 / 4) ×ˢ Ioo (-(3 / 4 : ℝ) ^ 2) 0 := by
    rw [parabolicCyl_def, euclidBall_def, zero_sub]
  have hB_fin : volume (euclidBall (0 : Vec3) (3 / 4)) < ⊤ := by
    rw [euclidBall_def]; exact measure_ball_lt_top
  have hQ_fin : volume (parabolicCyl (0, 0) (3 / 4)) < ⊤ :=
    volume_parabolicCyl_lt_top (0, 0) (3 / 4)
  have hB_sub : euclidBall (0 : Vec3) (3 / 4) ⊆ euclidBall (0 : Vec3) 1 :=
    ball_subset_ball (by norm_num)
  have hI_sub : Ioo (-(3 / 4 : ℝ) ^ 2) 0 ⊆ Ioo (-1 : ℝ) 0 := Ioo_subset_Ioo (by norm_num) le_rfl
  exact ⟨hQ, hB_fin, hQ_fin, hB_sub, hI_sub, hQ ▸ prod_mono hB_sub hI_sub⟩

/-! ### Step C: Distributional momentum and local energy inequality on $Q(0, 3/4)$ -/

private lemma isDistributionalMomentumOn_unitBall_limit {K₃ : ℝ} (hK₃_nn : 0 ≤ K₃)
    {u_seq : ℕ → Spacetime3 → Vec3} {u_lim : Spacetime3 → Vec3}
    {π_seq : ℕ → Spacetime3 → ℝ} {π_lim : Spacetime3 → ℝ}
    {G_seq : ℕ → Spacetime3 → VelGrad3} {G_lim : Spacetime3 → VelGrad3}
    (hu_m : ∀ k, AEStronglyMeasurable (u_seq k) (volume.restrict (parabolicCyl (0, 0) (3 / 4))))
    (hu_3 : ∀ k, IntegrableOn (fun z ↦ ‖u_seq k z‖ ^ 3) (parabolicCyl (0, 0) (3 / 4)) volume ∧
      (∫ z in parabolicCyl (0, 0) (3 / 4), ‖u_seq k z‖ ^ 3) ≤ K₃)
    (hulim_m : AEStronglyMeasurable u_lim (volume.restrict (parabolicCyl (0, 0) (3 / 4))))
    (hulim_3 : IntegrableOn (fun z ↦ ‖u_lim z‖ ^ 3) (parabolicCyl (0, 0) (3 / 4)) volume)
    (hl3 : Tendsto (fun k ↦ ∫ z in parabolicCyl (0, 0) (3 / 4), ‖u_seq k z - u_lim z‖ ^ 3)
      atTop (𝓝 0))
    (hG_m : ∀ k, AEStronglyMeasurable (G_seq k) (volume.restrict (parabolicCyl (0, 0) (3 / 4))))
    (hG_int : ∀ k, IntegrableOn (fun z ↦ velGradNormSq (G_seq k z))
      (parabolicCyl (0, 0) (3 / 4)) volume)
    (hGlim_m : AEStronglyMeasurable G_lim (volume.restrict (parabolicCyl (0, 0) (3 / 4))))
    (hGlim_int : IntegrableOn (fun z ↦ velGradNormSq (G_lim z))
      (parabolicCyl (0, 0) (3 / 4)) volume)
    (hG_weak : ∀ i j : Fin 3, ∀ h : Spacetime3 → ℝ,
      MemLp h 2 (volume.restrict (parabolicCyl (0, 0) (3 / 4))) →
      Tendsto (fun k ↦ ∫ z in parabolicCyl (0, 0) (3 / 4), G_seq k z i j * h z) atTop
        (𝓝 (∫ z in parabolicCyl (0, 0) (3 / 4), G_lim z i j * h z)))
    (hπ_m : ∀ k, AEStronglyMeasurable (π_seq k) (volume.restrict (parabolicCyl (0, 0) (3 / 4))))
    (hπ_int : ∀ k, IntegrableOn (fun z ↦ |π_seq k z| ^ (3 / 2 : ℝ))
      (parabolicCyl (0, 0) (3 / 4)) volume)
    (hπlim_m : AEStronglyMeasurable π_lim (volume.restrict (parabolicCyl (0, 0) (3 / 4))))
    (hπlim_int : IntegrableOn (fun z ↦ |π_lim z| ^ (3 / 2 : ℝ))
      (parabolicCyl (0, 0) (3 / 4)) volume)
    (hπ_weak : ∀ h : Spacetime3 → ℝ, MemLp h 3 (volume.restrict (parabolicCyl (0, 0) (3 / 4))) →
      Tendsto (fun k ↦ ∫ z in parabolicCyl (0, 0) (3 / 4), π_seq k z * h z) atTop
        (𝓝 (∫ z in parabolicCyl (0, 0) (3 / 4), π_lim z * h z)))
    (hmom_k : ∀ k, IsDistributionalMomentumOn (euclidBall 0 1) (-1) 0
      (u_seq k) (G_seq k) (π_seq k)) :
    IsDistributionalMomentumOn (euclidBall 0 (3 / 4)) (-(3 / 4 : ℝ) ^ 2) 0 u_lim G_lim π_lim := by
  let B₃ : Set Vec3 := euclidBall 0 (3 / 4)
  let I₃ : Set ℝ := Ioo (-(3 / 4 : ℝ) ^ 2) 0
  let Q₃ : Set Spacetime3 := parabolicCyl (0, 0) (3 / 4)
  obtain ⟨hQ₃_eq, _, hQ₃_fin, _, _, hQ₃_sub_1⟩ := unitBall_three_quarters_geom
  have hB₃_meas : MeasurableSet B₃ := (isOpen_euclidBall 0 (3 / 4)).measurableSet
  have hw_ev_Q₃ : ∀ᶠ k in atTop, AEStronglyMeasurable (u_seq k) (volume.restrict Q₃) ∧
      IntegrableOn (fun z ↦ ‖u_seq k z‖ ^ 3) Q₃ volume ∧
      (∫ z in Q₃, ‖u_seq k z‖ ^ 3) ≤ K₃ :=
    Eventually.of_forall fun k ↦ ⟨hu_m k, (hu_3 k).1, (hu_3 k).2⟩
  intro ψ_t hψ_cd hψ_cs hψ_sub
  obtain ⟨hvt1, hvt2, hvt3, hvt4⟩ := integrableOn_momentum_terms hQ₃_fin hulim_m hulim_3
    hGlim_m hGlim_int hπlim_m hπlim_int hψ_cd hψ_cs
  rw [← hQ₃_eq]
  refine ⟨((hvt1.add hvt2).sub hvt3).sub hvt4, ?_⟩
  have hdt_cd := contDiff_deriv_time hψ_cd
  obtain ⟨Bdt, hBdt_nn, hBdt⟩ := exists_bound_of_cont_cs hdt_cd.continuous
    (hasCompactSupport_deriv_time hψ_cs)
  have htend1 : Tendsto (fun k ↦ ∫ z in Q₃, -⟪u_seq k z, timeDerivSpacetime ψ_t z⟫) atTop
      (𝓝 (∫ z in Q₃, -⟪u_lim z, timeDerivSpacetime ψ_t z⟫)) := by
    have h := (tendsto_weighted_inner_cyl hQ₃_fin hBdt_nn hdt_cd.continuous.aestronglyMeasurable
      hBdt hulim_m hulim_3 (hw_ev_Q₃.mono fun k ⟨hm_k, h3_k, _⟩ ↦ ⟨hm_k, h3_k⟩) hl3).neg
    simpa only [integral_neg, timeDerivSpacetime_apply] using h
  have htend2 : Tendsto (fun k ↦ ∫ z in Q₃, velGradPairing (G_seq k z) (spatialVelGrad ψ_t z))
      atTop (𝓝 (∫ z in Q₃, velGradPairing (G_lim z) (spatialVelGrad ψ_t z))) := by
    have hterm : ∀ i j : Fin 3,
        Tendsto (fun k ↦ ∫ z in Q₃, G_seq k z i j * spatialVelGrad ψ_t z i j) atTop
          (𝓝 (∫ z in Q₃, G_lim z i j * spatialVelGrad ψ_t z i j)) := fun i j ↦
      hG_weak i j _ (memLp_of_cont_cs_restrict hQ₃_fin
        (contDiff_spatialVelGrad_entry hψ_cd i j).continuous
        (hasCompactSupport_spatialVelGrad_entry hψ_cs i j))
    have hsum := tendsto_finsetSum Finset.univ fun i _ ↦
      tendsto_finsetSum Finset.univ fun j _ ↦ hterm i j
    have hlim_eq : (∑ i : Fin 3, ∑ j : Fin 3, ∫ z in Q₃, G_lim z i j * spatialVelGrad ψ_t z i j) =
        ∫ z in Q₃, velGradPairing (G_lim z) (spatialVelGrad ψ_t z) := by
      simp_rw [velGradPairing_apply]
      have hint : ∀ i j : Fin 3,
          IntegrableOn (fun z ↦ G_lim z i j * spatialVelGrad ψ_t z i j) Q₃ volume := fun i j ↦
        (memLp_velGrad_entry_restrict hGlim_m hGlim_int i j).integrable_mul
          (memLp_of_cont_cs_restrict hQ₃_fin (p := 2)
            (contDiff_spatialVelGrad_entry hψ_cd i j).continuous
            (hasCompactSupport_spatialVelGrad_entry hψ_cs i j))
      rw [integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hint i j]
      exact Finset.sum_congr rfl fun i _ ↦ (integral_finsetSum _ fun j _ ↦ hint i j).symm
    rw [← hlim_eq]
    refine hsum.congr fun k ↦ ?_
    simp_rw [velGradPairing_apply]
    have hint : ∀ i j : Fin 3,
        IntegrableOn (fun z ↦ G_seq k z i j * spatialVelGrad ψ_t z i j) Q₃ volume :=
      fun i j ↦ (memLp_velGrad_entry_restrict (hG_m k) (hG_int k) i j).integrable_mul
        (memLp_of_cont_cs_restrict hQ₃_fin (p := 2)
          (contDiff_spatialVelGrad_entry hψ_cd i j).continuous
          (hasCompactSupport_spatialVelGrad_entry hψ_cs i j))
    rw [integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hint i j]
    exact Finset.sum_congr rfl fun i _ ↦ (integral_finsetSum _ fun j _ ↦ hint i j).symm
  have hvg_bd : ∃ B_vg : ℝ, 0 ≤ B_vg ∧ ∀ z i j, |spatialVelGrad ψ_t z i j| ≤ B_vg := by
    let Bfn : Fin 3 × Fin 3 → ℝ := fun p ↦ Classical.choose (exists_bound_of_cont_cs
      (contDiff_spatialVelGrad_entry hψ_cd p.1 p.2).continuous
      (hasCompactSupport_spatialVelGrad_entry hψ_cs p.1 p.2))
    refine ⟨Finset.univ.sup' Finset.univ_nonempty Bfn, ?_, fun z i j ↦ ?_⟩
    · exact (Classical.choose_spec (exists_bound_of_cont_cs
        (contDiff_spatialVelGrad_entry hψ_cd 0 0).continuous
        (hasCompactSupport_spatialVelGrad_entry hψ_cs 0 0))).1.trans
        (Finset.le_sup' Bfn (Finset.mem_univ (0, 0)))
    · have hbd := (Classical.choose_spec (exists_bound_of_cont_cs
        (contDiff_spatialVelGrad_entry hψ_cd i j).continuous
        (hasCompactSupport_spatialVelGrad_entry hψ_cs i j))).2 z
      rw [Real.norm_eq_abs] at hbd
      exact hbd.trans (Finset.le_sup' Bfn (Finset.mem_univ (i, j)))
  obtain ⟨B_vg, _, hBvg⟩ := hvg_bd
  have htend3 : Tendsto (fun k ↦ ∫ z in Q₃, convPairing (u_seq k z) (spatialVelGrad ψ_t z)) atTop
      (𝓝 (∫ z in Q₃, convPairing (u_lim z) (spatialVelGrad ψ_t z))) := by
    refine tendsto_quadratic_error_cyl hQ₃_fin (w := u_seq) (v := u_lim)
      (B := 9 * B_vg) (by positivity) hK₃_nn hulim_m hulim_3 hw_ev_Q₃ hl3
      (hQ₃_eq ▸ hvt3) ?_ fun k z ↦ ?_
    · refine hw_ev_Q₃.mono fun k ⟨hm_k, h3_k, _⟩ ↦ ?_
      rw [show (fun z ↦ convPairing (u_seq k z) (spatialVelGrad ψ_t z)) =
        fun z ↦ ∑ i : Fin 3, ∑ j : Fin 3, u_seq k z i * u_seq k z j * spatialVelGrad ψ_t z i j from
        funext fun _ ↦ convPairing_apply _ _]
      refine integrable_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦
        ((integrableOn_norm_sq_of_cube_of_lt_top hQ₃_fin hm_k h3_k).const_mul B_vg).mono'
          ((((proj i : Vec3 →L[ℝ] ℝ).continuous.comp_aestronglyMeasurable hm_k).mul
            ((proj j : Vec3 →L[ℝ] ℝ).continuous.comp_aestronglyMeasurable hm_k)).mul
            (contDiff_spatialVelGrad_entry hψ_cd i j).continuous.aestronglyMeasurable)
          (Eventually.of_forall fun z ↦ by
            rw [Real.norm_eq_abs, abs_mul, abs_mul]
            have hsq : |u_seq k z i| * |u_seq k z j| ≤ ‖u_seq k z‖ ^ 2 := by
              rw [sq]; exact mul_le_mul (by simpa using PiLp.norm_apply_le (u_seq k z) i)
                (by simpa using PiLp.norm_apply_le (u_seq k z) j) (abs_nonneg _) (norm_nonneg _)
            exact (mul_le_mul hsq (hBvg z i j) (abs_nonneg _) (sq_nonneg _)).trans_eq
              (mul_comm _ B_vg))
    · rw [convPairing_apply, convPairing_apply, ← Finset.sum_sub_distrib]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      have hrow : ∀ i : Fin 3,
          |∑ j : Fin 3, u_seq k z i * u_seq k z j * spatialVelGrad ψ_t z i j -
            ∑ j : Fin 3, u_lim z i * u_lim z j * spatialVelGrad ψ_t z i j| ≤
          3 * B_vg * (‖u_seq k z - u_lim z‖ * (‖u_seq k z‖ + ‖u_lim z‖)) := fun i ↦ by
        rw [← Finset.sum_sub_distrib]
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        have hterm : ∀ j : Fin 3,
            |u_seq k z i * u_seq k z j * spatialVelGrad ψ_t z i j -
              u_lim z i * u_lim z j * spatialVelGrad ψ_t z i j| ≤
            B_vg * (‖u_seq k z - u_lim z‖ * (‖u_seq k z‖ + ‖u_lim z‖)) := fun j ↦ by
          have hsp : u_seq k z i * u_seq k z j * spatialVelGrad ψ_t z i j -
              u_lim z i * u_lim z j * spatialVelGrad ψ_t z i j =
              ((u_seq k z i - u_lim z i) * u_seq k z j +
                u_lim z i * (u_seq k z j - u_lim z j)) * spatialVelGrad ψ_t z i j := by ring
          rw [hsp, abs_mul]
          have hi1 : |u_seq k z i - u_lim z i| ≤ ‖u_seq k z - u_lim z‖ := by
            simpa [Real.norm_eq_abs, PiLp.sub_apply] using
              PiLp.norm_apply_le (u_seq k z - u_lim z) i
          have hj1 : |u_seq k z j - u_lim z j| ≤ ‖u_seq k z - u_lim z‖ := by
            simpa [Real.norm_eq_abs, PiLp.sub_apply] using
              PiLp.norm_apply_le (u_seq k z - u_lim z) j
          have hi2 : |u_seq k z j| ≤ ‖u_seq k z‖ := by
            simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (u_seq k z) j
          have hj2 : |u_lim z i| ≤ ‖u_lim z‖ := by
            simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (u_lim z) i
          have hbd1 : |(u_seq k z i - u_lim z i) * u_seq k z j +
              u_lim z i * (u_seq k z j - u_lim z j)| ≤
              ‖u_seq k z - u_lim z‖ * (‖u_seq k z‖ + ‖u_lim z‖) := by
            calc |(u_seq k z i - u_lim z i) * u_seq k z j +
                  u_lim z i * (u_seq k z j - u_lim z j)|
                ≤ |u_seq k z i - u_lim z i| * |u_seq k z j| +
                  |u_lim z i| * |u_seq k z j - u_lim z j| := by
                    rw [← abs_mul, ← abs_mul]; exact abs_add_le _ _
              _ ≤ ‖u_seq k z - u_lim z‖ * ‖u_seq k z‖ + ‖u_lim z‖ * ‖u_seq k z - u_lim z‖ :=
                  add_le_add (mul_le_mul hi1 hi2 (abs_nonneg _) (norm_nonneg _))
                    (mul_le_mul hj2 hj1 (abs_nonneg _) (norm_nonneg _))
              _ = ‖u_seq k z - u_lim z‖ * (‖u_seq k z‖ + ‖u_lim z‖) := by ring
          calc |((u_seq k z i - u_lim z i) * u_seq k z j +
                  u_lim z i * (u_seq k z j - u_lim z j))| * |spatialVelGrad ψ_t z i j|
              ≤ (‖u_seq k z - u_lim z‖ * (‖u_seq k z‖ + ‖u_lim z‖)) * B_vg :=
                mul_le_mul hbd1 (hBvg z i j) (abs_nonneg _) (by positivity)
            _ = B_vg * (‖u_seq k z - u_lim z‖ * (‖u_seq k z‖ + ‖u_lim z‖)) := by ring
        exact (Finset.sum_le_sum fun j _ ↦ hterm j).trans_eq (by simp; ring)
      exact (Finset.sum_le_sum fun i _ ↦ hrow i).trans_eq (by simp; ring)
  have htend4 : Tendsto (fun k ↦ ∫ z in Q₃, π_seq k z * spatialDiv (fun x ↦ ψ_t (x, z.2)) z.1)
      atTop (𝓝 (∫ z in Q₃, π_lim z * spatialDiv (fun x ↦ ψ_t (x, z.2)) z.1)) :=
    hπ_weak _ (memLp_of_cont_cs_restrict hQ₃_fin (contDiff_spatialDiv_spacetime hψ_cd).continuous
      (hasCompactSupport_spatialDiv_spacetime hψ_cs))
  have htend_sum := ((htend1.add htend2).sub htend3).sub htend4
  have hev_zero : ∀ᶠ k in atTop,
      (∫ z in Q₃, -⟪u_seq k z, timeDerivSpacetime ψ_t z⟫) +
        (∫ z in Q₃, velGradPairing (G_seq k z) (spatialVelGrad ψ_t z)) -
        (∫ z in Q₃, convPairing (u_seq k z) (spatialVelGrad ψ_t z)) -
        (∫ z in Q₃, π_seq k z * spatialDiv (fun x ↦ ψ_t (x, z.2)) z.1) = 0 := by
    refine Eventually.of_forall fun k ↦ ?_
    obtain ⟨ht1, ht2, ht3, ht4⟩ := integrableOn_momentum_terms hQ₃_fin (hu_m k) (hu_3 k).1
      (hG_m k) (hG_int k) (hπ_m k) (hπ_int k) hψ_cd hψ_cs
    have hisum : (∫ z in Q₃, (-⟪u_seq k z, timeDerivSpacetime ψ_t z⟫ +
          velGradPairing (G_seq k z) (spatialVelGrad ψ_t z) -
          convPairing (u_seq k z) (spatialVelGrad ψ_t z) -
          π_seq k z * spatialDiv (fun x ↦ ψ_t (x, z.2)) z.1)) =
        (∫ z in Q₃, -⟪u_seq k z, timeDerivSpacetime ψ_t z⟫) +
          (∫ z in Q₃, velGradPairing (G_seq k z) (spatialVelGrad ψ_t z)) -
          (∫ z in Q₃, convPairing (u_seq k z) (spatialVelGrad ψ_t z)) -
          (∫ z in Q₃, π_seq k z * spatialDiv (fun x ↦ ψ_t (x, z.2)) z.1) := by
      have h12 := integral_add ht1 ht2
      have h123 := integral_sub (ht1.add ht2) ht3
      have h1234 := integral_sub ((ht1.add ht2).sub ht3) ht4
      exact h1234.trans (congrArg (· - ∫ z in Q₃, π_seq k z * spatialDiv (fun x ↦ ψ_t (x, z.2)) z.1)
        (h123.trans (congrArg (· - ∫ z in Q₃, convPairing (u_seq k z) (spatialVelGrad ψ_t z)) h12)))
    rw [← hisum]
    have hmom_1' := (hmom_k k ψ_t hψ_cd hψ_cs ((hQ₃_eq ▸ hψ_sub).trans hQ₃_sub_1)).2
    have hQ1_meas : MeasurableSet (euclidBall 0 1 ×ˢ Ioo (-1 : ℝ) 0) :=
      (isOpen_euclidBall 0 1).measurableSet.prod measurableSet_Ioo
    refine (setIntegral_subset_eq_of_sdiff_zero
      (by rw [hQ₃_eq]; exact hB₃_meas.prod measurableSet_Ioo)
      hQ1_meas hQ₃_sub_1 fun z hz ↦ ?_).trans hmom_1'
    have hnot : z ∉ tsupport ψ_t := fun hm ↦ hz.2 (hQ₃_eq ▸ hψ_sub hm)
    rw [timeDerivSpacetime_apply, deriv_time_eq_zero_of_notMem_tsupport hnot,
      spatialVelGrad_eq_zero_of_notMem_tsupport hnot,
      spatialDiv_spacetime_eq_zero_of_notMem_tsupport hnot]
    simp [velGradPairing_apply, convPairing_apply]
  have hvsum : (∫ z in Q₃, (-⟪u_lim z, timeDerivSpacetime ψ_t z⟫ +
        velGradPairing (G_lim z) (spatialVelGrad ψ_t z) -
        convPairing (u_lim z) (spatialVelGrad ψ_t z) -
        π_lim z * spatialDiv (fun x ↦ ψ_t (x, z.2)) z.1)) =
      (∫ z in Q₃, -⟪u_lim z, timeDerivSpacetime ψ_t z⟫) +
        (∫ z in Q₃, velGradPairing (G_lim z) (spatialVelGrad ψ_t z)) -
        (∫ z in Q₃, convPairing (u_lim z) (spatialVelGrad ψ_t z)) -
        (∫ z in Q₃, π_lim z * spatialDiv (fun x ↦ ψ_t (x, z.2)) z.1) := by
    have h12 := integral_add hvt1 hvt2
    have h123 := integral_sub (hvt1.add hvt2) hvt3
    have h1234 := integral_sub ((hvt1.add hvt2).sub hvt3) hvt4
    exact h1234.trans (congrArg (· - ∫ z in Q₃, π_lim z * spatialDiv (fun x ↦ ψ_t (x, z.2)) z.1)
      (h123.trans (congrArg (· - ∫ z in Q₃, convPairing (u_lim z) (spatialVelGrad ψ_t z)) h12)))
  rw [hvsum]
  exact tendsto_nhds_unique htend_sum (tendsto_const_nhds.congr' (hev_zero.mono fun _ h ↦ h.symm))

private lemma ae_localEnergy_unitBall_limit {K₃ : ℝ} (hK₃_nn : 0 ≤ K₃)
    {u_seq : ℕ → Spacetime3 → Vec3} {u_lim : Spacetime3 → Vec3}
    {π_seq : ℕ → Spacetime3 → ℝ} {π_lim : Spacetime3 → ℝ}
    {G_seq : ℕ → Spacetime3 → VelGrad3} {G_lim : Spacetime3 → VelGrad3}
    (hu_m : ∀ k, AEStronglyMeasurable (u_seq k) (volume.restrict (parabolicCyl (0, 0) (3 / 4))))
    (hu_3 : ∀ k, IntegrableOn (fun z ↦ ‖u_seq k z‖ ^ 3) (parabolicCyl (0, 0) (3 / 4)) volume ∧
      (∫ z in parabolicCyl (0, 0) (3 / 4), ‖u_seq k z‖ ^ 3) ≤ K₃)
    (hulim_m : AEStronglyMeasurable u_lim (volume.restrict (parabolicCyl (0, 0) (3 / 4))))
    (hulim_3 : IntegrableOn (fun z ↦ ‖u_lim z‖ ^ 3) (parabolicCyl (0, 0) (3 / 4)) volume)
    (hl3 : Tendsto (fun k ↦ ∫ z in parabolicCyl (0, 0) (3 / 4), ‖u_seq k z - u_lim z‖ ^ 3)
      atTop (𝓝 0))
    (hG_m : ∀ k, AEStronglyMeasurable (G_seq k) (volume.restrict (parabolicCyl (0, 0) (3 / 4))))
    (hG_int : ∀ k, IntegrableOn (fun z ↦ velGradNormSq (G_seq k z))
      (parabolicCyl (0, 0) (3 / 4)) volume)
    (hGlim_m : AEStronglyMeasurable G_lim (volume.restrict (parabolicCyl (0, 0) (3 / 4))))
    (hGlim_int : IntegrableOn (fun z ↦ velGradNormSq (G_lim z))
      (parabolicCyl (0, 0) (3 / 4)) volume)
    (hG_weak : ∀ i j : Fin 3, ∀ h : Spacetime3 → ℝ,
      MemLp h 2 (volume.restrict (parabolicCyl (0, 0) (3 / 4))) →
      Tendsto (fun k ↦ ∫ z in parabolicCyl (0, 0) (3 / 4), G_seq k z i j * h z) atTop
        (𝓝 (∫ z in parabolicCyl (0, 0) (3 / 4), G_lim z i j * h z)))
    (hπ_m : ∀ k, AEStronglyMeasurable (π_seq k) (volume.restrict (parabolicCyl (0, 0) (3 / 4))))
    (hπ_int : ∀ k, IntegrableOn (fun z ↦ |π_seq k z| ^ (3 / 2 : ℝ))
      (parabolicCyl (0, 0) (3 / 4)) volume)
    {C_π : ℝ}
    (hπ_bd : ∀ k, (∫ z in parabolicCyl (0, 0) (3 / 4), |π_seq k z| ^ (3 / 2 : ℝ)) ≤ C_π)
    (hπlim_m : AEStronglyMeasurable π_lim (volume.restrict (parabolicCyl (0, 0) (3 / 4))))
    (hπlim_int : IntegrableOn (fun z ↦ |π_lim z| ^ (3 / 2 : ℝ))
      (parabolicCyl (0, 0) (3 / 4)) volume)
    (hπ_weak : ∀ h : Spacetime3 → ℝ, MemLp h 3 (volume.restrict (parabolicCyl (0, 0) (3 / 4))) →
      Tendsto (fun k ↦ ∫ z in parabolicCyl (0, 0) (3 / 4), π_seq k z * h z) atTop
        (𝓝 (∫ z in parabolicCyl (0, 0) (3 / 4), π_lim z * h z)))
    (hlocE_k : ∀ k, ∀ φ_e : Spacetime3 → ℝ, IsLocalEnergyCutoffOn (euclidBall 0 1) (-1) φ_e →
      ∀ᵐ t ∂volume.restrict (Ioc (-1) 0),
        (∫ x in euclidBall 0 1, ‖u_seq k (x, t)‖ ^ 2 * φ_e (x, t)) +
          2 * (∫ z in euclidBall 0 1 ×ˢ Ioo (-1) t, velGradNormSq (G_seq k z) * φ_e z) ≤
        ∫ z in euclidBall 0 1 ×ˢ Ioo (-1) t,
          (‖u_seq k z‖ ^ 2 *
              (deriv (fun s ↦ φ_e (z.1, s)) z.2 + Δ (fun x ↦ φ_e (x, z.2)) z.1) +
            ⟪u_seq k z, ∇ (fun x ↦ φ_e (x, z.2)) z.1⟫ * (‖u_seq k z‖ ^ 2 + 2 * π_seq k z))) :
    ∀ φ_e : Spacetime3 → ℝ, IsLocalEnergyCutoffOn (euclidBall 0 (3 / 4)) (-(3 / 4 : ℝ) ^ 2) φ_e →
      ∀ᵐ t ∂volume.restrict (Ioc (-(3 / 4 : ℝ) ^ 2) 0),
        (∫ x in euclidBall 0 (3 / 4), ‖u_lim (x, t)‖ ^ 2 * φ_e (x, t)) +
          2 * (∫ z in euclidBall 0 (3 / 4) ×ˢ Ioo (-(3 / 4 : ℝ) ^ 2) t,
            velGradNormSq (G_lim z) * φ_e z) ≤
        ∫ z in euclidBall 0 (3 / 4) ×ˢ Ioo (-(3 / 4 : ℝ) ^ 2) t,
          (‖u_lim z‖ ^ 2 * (deriv (fun s ↦ φ_e (z.1, s)) z.2 + Δ (fun x ↦ φ_e (x, z.2)) z.1) +
            ⟪u_lim z, ∇ (fun x ↦ φ_e (x, z.2)) z.1⟫ * (‖u_lim z‖ ^ 2 + 2 * π_lim z)) := by
  let B₃ : Set Vec3 := euclidBall 0 (3 / 4)
  let I₃ : Set ℝ := Ioo (-(3 / 4 : ℝ) ^ 2) 0
  let Q₃ : Set Spacetime3 := parabolicCyl (0, 0) (3 / 4)
  obtain ⟨hQ₃_eq0, _, hQ₃_fin, hB₃_sub_1, _, _⟩ := unitBall_three_quarters_geom
  have hQ₃_eq : Q₃ = B₃ ×ˢ I₃ := hQ₃_eq0
  have hB₃_meas : MeasurableSet B₃ := (isOpen_euclidBall 0 (3 / 4)).measurableSet
  have hQ₃_meas : MeasurableSet Q₃ := measurableSet_parabolicCyl (0, 0) (3 / 4)
  have hw_ev_Q₃ : ∀ᶠ k in atTop, AEStronglyMeasurable (u_seq k) (volume.restrict Q₃) ∧
      IntegrableOn (fun z ↦ ‖u_seq k z‖ ^ 3) Q₃ volume ∧ (∫ z in Q₃, ‖u_seq k z‖ ^ 3) ≤ K₃ :=
    Eventually.of_forall fun k ↦ ⟨hu_m k, (hu_3 k).1, (hu_3 k).2⟩
  intro φ_e hφ_e
  obtain ⟨hφ_cd, hφ_cs, hφ_sub, hφ_nn⟩ := isLocalEnergyCutoffOn_iff.mp hφ_e
  rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
  obtain ⟨hv1, hv2, hv3', hv4', hv5'⟩ := integrableOn_localEnergy_pieces hQ₃_fin
    hulim_m hulim_3 hGlim_int hπlim_m hπlim_int hφ_cd hφ_cs
  have hvR_int : IntegrableOn (fun z ↦
      ‖u_lim z‖ ^ 2 * (deriv (fun s ↦ φ_e (z.1, s)) z.2 + Δ (fun x ↦ φ_e (x, z.2)) z.1) +
        ⟪u_lim z, ∇ (fun x ↦ φ_e (x, z.2)) z.1⟫ * (‖u_lim z‖ ^ 2 + 2 * π_lim z)) Q₃ volume :=
    ((hv3'.add hv4').add (hv5'.const_mul 2)).congr (Eventually.of_forall fun z ↦
      (localEnergy_rhs_eq u_lim π_lim φ_e z).symm)
  have hL1_int := (setIntegral_prod_slice (hQ₃_eq0 ▸ hv1)).1
  have hL2_int :=
    ((setIntegral_Ioo_swap measurableSet_Ioo Subset.rfl (hQ₃_eq0 ▸ hv2)).1).const_mul 2
  have hR_int := (setIntegral_Ioo_swap measurableSet_Ioo Subset.rfl (hQ₃_eq ▸ hvR_int)).1
  refine ae_le_of_forall_setIntegral_le (hL1_int.add hL2_int) hR_int fun s hs _ ↦ ?_
  let E : Set ℝ := s ∩ I₃
  have hE : MeasurableSet E := hs.inter measurableSet_Ioo
  have hE_sub : E ⊆ I₃ := inter_subset_right
  have hBE_sub : B₃ ×ˢ E ⊆ Q₃ := by rw [hQ₃_eq]; exact prod_mono Subset.rfl hE_sub
  have hBE_fin : volume (B₃ ×ˢ E) < ⊤ := (measure_mono hBE_sub).trans_lt hQ₃_fin
  rw [Measure.restrict_restrict hs]
  change (∫ t in E, ((∫ x in B₃, ‖u_lim (x, t)‖ ^ 2 * φ_e (x, t)) +
      2 * ∫ z in B₃ ×ˢ Ioo (-(3 / 4 : ℝ) ^ 2) t, velGradNormSq (G_lim z) * φ_e z)) ≤
    ∫ t in E, ∫ z in B₃ ×ˢ Ioo (-(3 / 4 : ℝ) ^ 2) t,
      (‖u_lim z‖ ^ 2 * (deriv (fun s ↦ φ_e (z.1, s)) z.2 + Δ (fun x ↦ φ_e (x, z.2)) z.1) +
        ⟪u_lim z, ∇ (fun x ↦ φ_e (x, z.2)) z.1⟫ * (‖u_lim z‖ ^ 2 + 2 * π_lim z))
  let w₁ : Spacetime3 → ℝ := fun z ↦ volume.real (E ∩ Ioi z.2)
  let M₁ : ℝ := volume.real I₃
  have hw₁_m : Measurable w₁ := measurable_tail_vol hE_sub
  have hw₁_nn : ∀ z, 0 ≤ w₁ z := fun _ ↦ measureReal_nonneg
  have hw₁_bd : ∀ z, w₁ z ≤ M₁ := tail_vol_le hE_sub
  have hM₁_nn : 0 ≤ M₁ := measureReal_nonneg
  have hv_lhs1_swap := setIntegral_prod_slice (hv1.mono_set hBE_sub)
  have hv_lhs2_swap := setIntegral_Ioo_swap hE hE_sub (hQ₃_eq0 ▸ hv2)
  have hv_rhs_swap := setIntegral_Ioo_swap hE hE_sub (hQ₃_eq ▸ hvR_int)
  rw [integral_add hv_lhs1_swap.1 (hv_lhs2_swap.1.const_mul 2), integral_const_mul,
    hv_lhs1_swap.2, hv_lhs2_swap.2, hv_rhs_swap.2, ← hQ₃_eq]
  obtain ⟨Cφ, hCφ_nn, hCφ⟩ := exists_bound_of_cont_cs hφ_cd.continuous hφ_cs
  have hdt_cd := contDiff_deriv_time hφ_cd
  have hlap_cd := contDiff_spatialLaplacian hφ_cd
  obtain ⟨Cdt, hCdt_nn, hCdt⟩ := exists_bound_of_cont_cs (hdt_cd.continuous.add hlap_cd.continuous)
    ((hasCompactSupport_deriv_time hφ_cs).add (hasCompactSupport_spatialLaplacian hφ_cs))
  have hg_cont := continuous_spatialGrad hφ_cd
  obtain ⟨Cg, hCg_nn, hCg⟩ := exists_bound_of_cont_cs hg_cont (hasCompactSupport_spatialGrad hφ_cs)
  have ht_L1 : Tendsto (fun k ↦ ∫ z in B₃ ×ˢ E, ‖u_seq k z‖ ^ 2 * φ_e z) atTop
      (𝓝 (∫ z in B₃ ×ˢ E, ‖u_lim z‖ ^ 2 * φ_e z)) := by
    have hw_ev_BE : ∀ᶠ k in atTop, AEStronglyMeasurable (u_seq k) (volume.restrict (B₃ ×ˢ E)) ∧
        IntegrableOn (fun z ↦ ‖u_seq k z‖ ^ 3) (B₃ ×ˢ E) volume ∧
        (∫ z in B₃ ×ˢ E, ‖u_seq k z‖ ^ 3) ≤ K₃ :=
      hw_ev_Q₃.mono fun k ⟨hm_k, h3_k, hle_k⟩ ↦
        ⟨hm_k.mono_measure (Measure.restrict_mono hBE_sub le_rfl), h3_k.mono_set hBE_sub,
          (setIntegral_mono_set h3_k (Eventually.of_forall fun _ ↦ pow_nonneg (norm_nonneg _) 3)
            (Eventually.of_forall hBE_sub)).trans hle_k⟩
    have hl3_BE : Tendsto (fun k ↦ ∫ z in B₃ ×ˢ E, ‖u_seq k z - u_lim z‖ ^ 3) atTop (𝓝 0) :=
      squeeze_zero' (Eventually.of_forall fun _ ↦ setIntegral_nonneg (hB₃_meas.prod hE)
        fun _ _ ↦ pow_nonneg (norm_nonneg _) 3)
        (hw_ev_Q₃.mono fun k ⟨hm_k, h3_k, _⟩ ↦ by
          have hdiff_3 : IntegrableOn (fun z ↦ ‖u_seq k z - u_lim z‖ ^ 3) Q₃ volume :=
            ((h3_k.add hulim_3).const_mul 8).mono' ((hm_k.sub hulim_m).norm.pow 3)
              (Eventually.of_forall fun z ↦ by
                rw [Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) 3)]; exact norm_sub_cube_le _ _)
          exact setIntegral_mono_set hdiff_3
            (Eventually.of_forall fun _ ↦ pow_nonneg (norm_nonneg _) 3)
            (Eventually.of_forall hBE_sub)) hl3
    refine tendsto_quadratic_error_cyl hBE_fin hCφ_nn hK₃_nn
      (hulim_m.mono_measure (Measure.restrict_mono hBE_sub le_rfl))
      (hulim_3.mono_set hBE_sub) hw_ev_BE hl3_BE (hv1.mono_set hBE_sub)
      (hw_ev_BE.mono fun k ⟨hm_k, h3_k, _⟩ ↦
        ((integrableOn_norm_sq_of_cube_of_lt_top hBE_fin hm_k h3_k).const_mul Cφ).mono'
          ((hm_k.norm.pow 2).mul hφ_cd.continuous.aestronglyMeasurable)
          (Eventually.of_forall fun z ↦ by
            rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg _), mul_comm Cφ]
            exact mul_le_mul_of_nonneg_left (by simpa only [Real.norm_eq_abs] using hCφ z)
              (sq_nonneg _)))
      fun k z ↦ by
        rw [← sub_mul, abs_mul]
        have hfac : |‖u_seq k z‖ ^ 2 - ‖u_lim z‖ ^ 2| ≤
            ‖u_seq k z - u_lim z‖ * (‖u_seq k z‖ + ‖u_lim z‖) := by
          rw [show ‖u_seq k z‖ ^ 2 - ‖u_lim z‖ ^ 2 =
            (‖u_seq k z‖ - ‖u_lim z‖) * (‖u_seq k z‖ + ‖u_lim z‖) by ring, abs_mul,
            abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
          exact mul_le_mul_of_nonneg_right (abs_norm_sub_norm_le _ _)
            (add_nonneg (norm_nonneg _) (norm_nonneg _))
        exact (mul_le_mul hfac (by simpa only [Real.norm_eq_abs] using hCφ z)
          (abs_nonneg _) (by positivity)).trans_eq (mul_comm _ Cφ)
  have hg1_bd : ∀ z, |w₁ z * (deriv (fun s ↦ φ_e (z.1, s)) z.2 + Δ (fun x ↦ φ_e (x, z.2)) z.1)| ≤
      M₁ * Cdt := fun z ↦ by
    rw [abs_mul, abs_of_nonneg (hw₁_nn z)]
    exact mul_le_mul (hw₁_bd z) (by simpa only [Pi.add_apply, Real.norm_eq_abs] using hCdt z)
      (abs_nonneg _) hM₁_nn
  have ht_R1 : Tendsto (fun k ↦ ∫ z in Q₃, ‖u_seq k z‖ ^ 2 * (w₁ z *
        (deriv (fun s ↦ φ_e (z.1, s)) z.2 + Δ (fun x ↦ φ_e (x, z.2)) z.1))) atTop
      (𝓝 (∫ z in Q₃, ‖u_lim z‖ ^ 2 * (w₁ z *
        (deriv (fun s ↦ φ_e (z.1, s)) z.2 + Δ (fun x ↦ φ_e (x, z.2)) z.1)))) := by
    have hg_int1 : IntegrableOn (fun z ↦ ‖u_lim z‖ ^ 2 * (w₁ z *
        (deriv (fun s ↦ φ_e (z.1, s)) z.2 + Δ (fun x ↦ φ_e (x, z.2)) z.1))) Q₃ volume :=
      ((integrableOn_norm_sq_of_cube_of_lt_top hQ₃_fin hulim_m hulim_3).const_mul (M₁ * Cdt)).mono'
        ((hulim_m.norm.pow 2).mul (hw₁_m.aestronglyMeasurable.mul
          (hdt_cd.continuous.add hlap_cd.continuous).aestronglyMeasurable))
        (Eventually.of_forall fun z ↦ by
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg _), mul_comm (M₁ * Cdt)]
          exact mul_le_mul_of_nonneg_left (hg1_bd z) (sq_nonneg _))
    refine tendsto_quadratic_error_cyl hQ₃_fin (w := u_seq) (v := u_lim)
      (B := M₁ * Cdt) (mul_nonneg hM₁_nn hCdt_nn) hK₃_nn hulim_m hulim_3 hw_ev_Q₃ hl3 hg_int1
      (hw_ev_Q₃.mono fun k ⟨hm_k, h3_k, _⟩ ↦
        ((integrableOn_norm_sq_of_cube_of_lt_top hQ₃_fin hm_k h3_k).const_mul (M₁ * Cdt)).mono'
          ((hm_k.norm.pow 2).mul (hw₁_m.aestronglyMeasurable.mul
            (hdt_cd.continuous.add hlap_cd.continuous).aestronglyMeasurable))
          (Eventually.of_forall fun z ↦ by
            rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg _), mul_comm (M₁ * Cdt)]
            exact mul_le_mul_of_nonneg_left (hg1_bd z) (sq_nonneg _)))
      fun k z ↦ by
        rw [← sub_mul, abs_mul]
        have hfac : |‖u_seq k z‖ ^ 2 - ‖u_lim z‖ ^ 2| ≤
            ‖u_seq k z - u_lim z‖ * (‖u_seq k z‖ + ‖u_lim z‖) := by
          rw [show ‖u_seq k z‖ ^ 2 - ‖u_lim z‖ ^ 2 =
            (‖u_seq k z‖ - ‖u_lim z‖) * (‖u_seq k z‖ + ‖u_lim z‖) by ring, abs_mul,
            abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
          exact mul_le_mul_of_nonneg_right (abs_norm_sub_norm_le _ _)
            (add_nonneg (norm_nonneg _) (norm_nonneg _))
        exact (mul_le_mul hfac (hg1_bd z) (abs_nonneg _) (by positivity)).trans_eq
          (mul_comm _ (M₁ * Cdt))
  let Wv : Spacetime3 → Vec3 := fun z ↦ w₁ z • ∇ (fun x ↦ φ_e (x, z.2)) z.1
  have hW_m : AEStronglyMeasurable Wv (volume.restrict Q₃) :=
    hw₁_m.aestronglyMeasurable.smul hg_cont.aestronglyMeasurable
  have hW_bd : ∀ z, ‖Wv z‖ ≤ M₁ * Cg := fun z ↦ by
    dsimp only [Wv]; rw [norm_smul, Real.norm_of_nonneg (hw₁_nn z)]
    exact mul_le_mul (hw₁_bd z) (hCg z) (norm_nonneg _) hM₁_nn
  have hMC_nn : 0 ≤ M₁ * Cg := mul_nonneg hM₁_nn hCg_nn
  have ht_R2 : Tendsto (fun k ↦ ∫ z in Q₃, ⟪u_seq k z, Wv z⟫ * ‖u_seq k z‖ ^ 2) atTop
      (𝓝 (∫ z in Q₃, ⟪u_lim z, Wv z⟫ * ‖u_lim z‖ ^ 2)) :=
    tendsto_weighted_inner_norm_sq_cyl hQ₃_meas hMC_nn hK₃_nn hW_m hW_bd
      hulim_m hulim_3 hw_ev_Q₃ hl3
  have ht_R3 : Tendsto (fun k ↦ ∫ z in Q₃, π_seq k z * ⟪u_seq k z, Wv z⟫) atTop
      (𝓝 (∫ z in Q₃, π_lim z * ⟪u_lim z, Wv z⟫)) := by
    have hlp3 : ∀ {f : Spacetime3 → Vec3}, AEStronglyMeasurable f (volume.restrict Q₃) →
        IntegrableOn (fun z ↦ ‖f z‖ ^ 3) Q₃ volume →
        MemLp (fun z ↦ ⟪f z, Wv z⟫) (ENNReal.ofReal (3 : ℝ)) (volume.restrict Q₃) :=
      fun {f} hf_m hf_3 ↦
        (integrable_norm_rpow_iff (hf_m.inner hW_m) (by positivity) ENNReal.ofReal_ne_top).mp <| by
          rw [ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 3)]
          refine (hf_3.const_mul ((M₁ * Cg) ^ 3)).mono'
            ((Real.continuous_rpow_const (by norm_num : (0 : ℝ) ≤ 3)).comp_aestronglyMeasurable
              (hf_m.inner hW_m).norm)
            (Eventually.of_forall fun z ↦ by
              rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _),
                show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, Real.norm_eq_abs]
              calc |⟪f z, Wv z⟫| ^ 3 ≤ (‖f z‖ * (M₁ * Cg)) ^ 3 :=
                    pow_le_pow_left₀ (abs_nonneg _) ((abs_real_inner_le_norm _ _).trans
                      (mul_le_mul_of_nonneg_left (hW_bd z) (norm_nonneg _))) 3
                _ = (M₁ * Cg) ^ 3 * ‖f z‖ ^ 3 := by ring)
    have hdiff_tend : Tendsto (fun k ↦ ∫ z in Q₃,
        |⟪u_seq k z, Wv z⟫ - ⟪u_lim z, Wv z⟫| ^ (3 : ℝ)) atTop (𝓝 0) := by
      have hdom : Tendsto (fun k ↦ (M₁ * Cg) ^ 3 * ∫ z in Q₃, ‖u_seq k z - u_lim z‖ ^ 3)
          atTop (𝓝 0) := by simpa using hl3.const_mul ((M₁ * Cg) ^ 3)
      refine squeeze_zero' (Eventually.of_forall fun _ ↦ setIntegral_nonneg hQ₃_meas fun _ _ ↦
        Real.rpow_nonneg (abs_nonneg _) _) ?_ hdom
      refine hw_ev_Q₃.mono fun k ⟨hm_k, h3_k, _⟩ ↦ ?_
      have hdiff_3 : IntegrableOn (fun z ↦ ‖u_seq k z - u_lim z‖ ^ 3) Q₃ volume :=
        ((h3_k.add hulim_3).const_mul 8).mono' ((hm_k.sub hulim_m).norm.pow 3)
          (Eventually.of_forall fun z ↦ by
            rw [Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) 3)]; exact norm_sub_cube_le _ _)
      refine (integral_mono ?_ (hdiff_3.const_mul ((M₁ * Cg) ^ 3)) fun z ↦ ?_).trans_eq
          (integral_const_mul _ _)
      · have hd_lp := (hlp3 hm_k h3_k).sub (hlp3 hulim_m hulim_3)
        have hd_int := (integrable_norm_rpow_iff ((hm_k.inner hW_m).sub (hulim_m.inner hW_m))
          (by positivity) ENNReal.ofReal_ne_top).mpr hd_lp
        simpa only [ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 3), Real.norm_eq_abs,
          Pi.sub_apply] using hd_int
      · rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, ← inner_sub_left]
        calc |⟪u_seq k z - u_lim z, Wv z⟫| ^ 3 ≤ (‖u_seq k z - u_lim z‖ * (M₁ * Cg)) ^ 3 :=
              pow_le_pow_left₀ (abs_nonneg _) ((abs_real_inner_le_norm _ _).trans
                (mul_le_mul_of_nonneg_left (hW_bd z) (norm_nonneg _))) 3
          _ = (M₁ * Cg) ^ 3 * ‖u_seq k z - u_lim z‖ ^ 3 := by ring
    exact PaperLib.Analysis.Normed.Lp.tendsto_integral_mul_of_weak_lp_strong_lq
      (Real.holderConjugate_iff.mpr ⟨by norm_num, by norm_num⟩ :
        Real.HolderConjugate (3 / 2 : ℝ) 3)
      hπ_m hπ_int (Eventually.of_forall hπ_bd)
      (fun ψ hψ ↦ hπ_weak ψ (by
        simpa only [show ENNReal.ofReal (3 : ℝ) = (3 : ℝ≥0∞) by norm_num] using hψ))
      (fun k ↦ hlp3 (hu_m k) (hu_3 k).1) (hlp3 hulim_m hulim_3) hdiff_tend
  let rhsSeq : ℕ → ℝ := fun k ↦
    (∫ z in Q₃, ‖u_seq k z‖ ^ 2 * (w₁ z *
      (deriv (fun s ↦ φ_e (z.1, s)) z.2 + Δ (fun x ↦ φ_e (x, z.2)) z.1))) +
    (∫ z in Q₃, ⟪u_seq k z, Wv z⟫ * ‖u_seq k z‖ ^ 2) +
    2 * (∫ z in Q₃, π_seq k z * ⟪u_seq k z, Wv z⟫)
  let rhsLim : ℝ :=
    (∫ z in Q₃, ‖u_lim z‖ ^ 2 * (w₁ z *
      (deriv (fun s ↦ φ_e (z.1, s)) z.2 + Δ (fun x ↦ φ_e (x, z.2)) z.1))) +
    (∫ z in Q₃, ⟪u_lim z, Wv z⟫ * ‖u_lim z‖ ^ 2) +
    2 * (∫ z in Q₃, π_lim z * ⟪u_lim z, Wv z⟫)
  have hrhs_tend : Tendsto rhsSeq atTop (𝓝 rhsLim) := (ht_R1.add ht_R2).add (ht_R3.const_mul 2)
  have hRHS_lim_eq : (∫ z in Q₃, w₁ z *
      (‖u_lim z‖ ^ 2 * (deriv (fun s ↦ φ_e (z.1, s)) z.2 + Δ (fun x ↦ φ_e (x, z.2)) z.1) +
        ⟪u_lim z, ∇ (fun x ↦ φ_e (x, z.2)) z.1⟫ * (‖u_lim z‖ ^ 2 + 2 * π_lim z))) = rhsLim :=
    localEnergy_weighted_split hQ₃_fin hulim_m hulim_3 hGlim_int hπlim_m hπlim_int
      hφ_cd hφ_cs hw₁_m hw₁_nn hw₁_bd
  let aSeq : ℕ → ℝ := fun k ↦ (rhsSeq k - ∫ z in B₃ ×ˢ E, ‖u_seq k z‖ ^ 2 * φ_e z) / 2
  have ha_tend : Tendsto aSeq atTop (𝓝 ((rhsLim - ∫ z in B₃ ×ˢ E, ‖u_lim z‖ ^ 2 * φ_e z) / 2)) :=
    (hrhs_tend.sub ht_L1).div_const 2
  have hle_k : ∀ k : ℕ, ∫ z in Q₃, (w₁ z * φ_e z) * velGradNormSq (G_seq k z) ≤ aSeq k := by
    intro k
    have hm_k := hu_m k
    have h3_k := (hu_3 k).1
    have hG_int_k := hG_int k
    have hπ_m_k := hπ_m k
    have hπ_int_k := hπ_int k
    obtain ⟨hk1, hk2, hk3, hk4, hk5⟩ := integrableOn_localEnergy_pieces hQ₃_fin hm_k h3_k
      hG_int_k hπ_m_k hπ_int_k hφ_cd hφ_cs
    have hkR_int : IntegrableOn (fun z ↦
        ‖u_seq k z‖ ^ 2 * (deriv (fun s ↦ φ_e (z.1, s)) z.2 + Δ (fun x ↦ φ_e (x, z.2)) z.1) +
          ⟪u_seq k z, ∇ (fun x ↦ φ_e (x, z.2)) z.1⟫ * (‖u_seq k z‖ ^ 2 + 2 * π_seq k z))
        Q₃ volume :=
      ((hk3.add hk4).add (hk5.const_mul 2)).congr (Eventually.of_forall fun z ↦
        (localEnergy_rhs_eq _ _ φ_e z).symm)
    have hφ_k : IsLocalEnergyCutoffOn (euclidBall 0 1) (-1) φ_e :=
      isLocalEnergyCutoffOn_iff.mpr ⟨hφ_cd, hφ_cs,
        hφ_sub.trans (prod_mono hB₃_sub_1 (Ioi_subset_Ioi (by norm_num))), hφ_nn⟩
    have hae_E := ae_restrict_of_ae_restrict_of_subset
      (hE_sub.trans (Ioo_subset_Ioc_self.trans (Ioc_subset_Ioc_left (by norm_num))))
      (hlocE_k k φ_e hφ_k)
    have hswap_l1 := setIntegral_prod_slice (hk1.mono_set hBE_sub)
    have hswap_l2 := setIntegral_Ioo_swap hE hE_sub (hQ₃_eq0 ▸ hk2)
    have hswap_r := setIntegral_Ioo_swap hE hE_sub (hQ₃_eq ▸ hkR_int)
    have hle_ae_E : ∀ᵐ t ∂volume.restrict E,
        (∫ x in B₃, ‖u_seq k (x, t)‖ ^ 2 * φ_e (x, t)) +
          2 * (∫ z in B₃ ×ˢ Ioo (-(3 / 4 : ℝ) ^ 2) t, velGradNormSq (G_seq k z) * φ_e z) ≤
        ∫ z in B₃ ×ˢ Ioo (-(3 / 4 : ℝ) ^ 2) t,
          (‖u_seq k z‖ ^ 2 * (deriv (fun s ↦ φ_e (z.1, s)) z.2 + Δ (fun x ↦ φ_e (x, z.2)) z.1) +
            ⟪u_seq k z, ∇ (fun x ↦ φ_e (x, z.2)) z.1⟫ * (‖u_seq k z‖ ^ 2 + 2 * π_seq k z)) := by
      filter_upwards [ae_restrict_mem hE, hae_E] with t ht hkt
      have hB1_m : MeasurableSet (euclidBall (0 : Vec3) 1) := (isOpen_euclidBall 0 1).measurableSet
      have hsub_t : B₃ ×ˢ Ioo (-(3 / 4 : ℝ) ^ 2) t ⊆ euclidBall 0 1 ×ˢ Ioo (-1) t :=
        prod_mono hB₃_sub_1 (Ioo_subset_Ioo_left (by norm_num))
      have hnot_sdiff : ∀ z ∈ (euclidBall 0 1 ×ˢ Ioo (-1) t) \ (B₃ ×ˢ Ioo (-(3 / 4 : ℝ) ^ 2) t),
          z ∉ tsupport φ_e := fun z hz hm ↦
        hz.2 ⟨(hφ_sub hm).1, (hφ_sub hm).2, hz.1.2.2⟩
      have heq_l0 : (∫ x in B₃, ‖u_seq k (x, t)‖ ^ 2 * φ_e (x, t)) =
          ∫ x in euclidBall 0 1, ‖u_seq k (x, t)‖ ^ 2 * φ_e (x, t) :=
        setIntegral_subset_eq_of_sdiff_zero hB₃_meas hB1_m hB₃_sub_1 fun x hx ↦ by
          have hnot : (x, t) ∉ tsupport φ_e := fun hm ↦ hx.2 (hφ_sub hm).1
          rw [image_eq_zero_of_notMem_tsupport hnot, mul_zero]
      have heq_l : (∫ z in B₃ ×ˢ Ioo (-(3 / 4 : ℝ) ^ 2) t, velGradNormSq (G_seq k z) * φ_e z) =
          ∫ z in euclidBall 0 1 ×ˢ Ioo (-1) t, velGradNormSq (G_seq k z) * φ_e z :=
        setIntegral_subset_eq_of_sdiff_zero (hB₃_meas.prod measurableSet_Ioo)
          (hB1_m.prod measurableSet_Ioo) hsub_t fun z hz ↦ by
            rw [image_eq_zero_of_notMem_tsupport (hnot_sdiff z hz), mul_zero]
      have heq_r : (∫ z in B₃ ×ˢ Ioo (-(3 / 4 : ℝ) ^ 2) t,
            (‖u_seq k z‖ ^ 2 *
                (deriv (fun s ↦ φ_e (z.1, s)) z.2 + Δ (fun x ↦ φ_e (x, z.2)) z.1) +
              ⟪u_seq k z, ∇ (fun x ↦ φ_e (x, z.2)) z.1⟫ * (‖u_seq k z‖ ^ 2 + 2 * π_seq k z))) =
          ∫ z in euclidBall 0 1 ×ˢ Ioo (-1) t,
            (‖u_seq k z‖ ^ 2 *
                (deriv (fun s ↦ φ_e (z.1, s)) z.2 + Δ (fun x ↦ φ_e (x, z.2)) z.1) +
              ⟪u_seq k z, ∇ (fun x ↦ φ_e (x, z.2)) z.1⟫ * (‖u_seq k z‖ ^ 2 + 2 * π_seq k z)) :=
        setIntegral_subset_eq_of_sdiff_zero (hB₃_meas.prod measurableSet_Ioo)
          (hB1_m.prod measurableSet_Ioo) hsub_t fun z hz ↦ by
            have hnot := hnot_sdiff z hz
            rw [deriv_time_eq_zero_of_notMem_tsupport hnot,
              spatialLaplacian_eq_zero_of_notMem_tsupport hnot,
              spatialGrad_eq_zero_of_notMem_tsupport hnot]
            simp
      rw [heq_l0, heq_l, heq_r]; exact hkt
    have hsum_l_int : IntegrableOn (fun t ↦
        (∫ x in B₃, ‖u_seq k (x, t)‖ ^ 2 * φ_e (x, t)) +
          2 * (∫ z in B₃ ×ˢ Ioo (-(3 / 4 : ℝ) ^ 2) t, velGradNormSq (G_seq k z) * φ_e z))
        E volume :=
      hswap_l1.1.add (hswap_l2.1.const_mul 2)
    have hint_le := integral_mono_ae hsum_l_int hswap_r.1 hle_ae_E
    rw [integral_add hswap_l1.1 (hswap_l2.1.const_mul 2), integral_const_mul,
      hswap_l1.2, hswap_l2.2, hswap_r.2, ← hQ₃_eq] at hint_le
    have hsplit_k := localEnergy_weighted_split hQ₃_fin hm_k h3_k hG_int_k
      hπ_m_k hπ_int_k hφ_cd hφ_cs hw₁_m hw₁_nn hw₁_bd
    have hmul_comm : (∫ z in Q₃, w₁ z * (velGradNormSq (G_seq k z) * φ_e z)) =
        ∫ z in Q₃, (w₁ z * φ_e z) * velGradNormSq (G_seq k z) :=
      integral_congr_ae (Eventually.of_forall fun z ↦ by ring)
    rw [hmul_comm] at hint_le
    dsimp only [aSeq]; linarith [hsplit_k]
  have hw_m : AEStronglyMeasurable (fun z ↦ w₁ z * φ_e z) (volume.restrict Q₃) :=
    hw₁_m.aestronglyMeasurable.mul hφ_cd.continuous.aestronglyMeasurable
  have hw_nn : ∀ᵐ z ∂volume.restrict Q₃, 0 ≤ w₁ z * φ_e z :=
    Eventually.of_forall fun z ↦ mul_nonneg (hw₁_nn z) (hφ_nn z)
  have hw_bd : ∀ᵐ z ∂volume.restrict Q₃, w₁ z * φ_e z ≤ M₁ * Cφ :=
    Eventually.of_forall fun z ↦
      mul_le_mul (hw₁_bd z) ((le_abs_self _).trans (by simpa only [Real.norm_eq_abs] using hCφ z))
        (hφ_nn z) hM₁_nn
  have hlsc := PaperLib.Analysis.IncompressibleNavierStokesRegularity.velGradNormSq_weighted_lsc
    hG_m hG_int hGlim_m hGlim_int hG_weak hw_m hw_nn hw_bd ha_tend (Eventually.of_forall hle_k)
  have hmul_comm_H : (∫ z in Q₃, w₁ z * (velGradNormSq (G_lim z) * φ_e z)) =
      ∫ z in Q₃, (w₁ z * φ_e z) * velGradNormSq (G_lim z) :=
    integral_congr_ae (Eventually.of_forall fun z ↦ by ring)
  rw [hmul_comm_H, hRHS_lim_eq]; linarith

/-! ### Unit-ball compactness assembly -/

/-- Unit-ball local parabolic cylinder compactness: extracts a subsequence from suitable weak
solutions $(u_k, \pi_k)$ on $Q((0, 0), 1)$ with $C(u_k; 0, 1) + D(\pi_k; 0, 1) \le M$ converging
to a suitable weak solution $(u_{\lim}, \pi_{\lim})$ on $Q((0, 0), 3/4)$ strongly in $L^3$,
uniformly across slices in $L^{9/8}$, weakly in $L^2$ for the spatial velocity gradient, and weakly
in $L^{3/2}$ for the pressure. -/
theorem extract_suitable_subseq_on_unitBall {M : ℝ} (hM : 0 ≤ M)
    {u : ℕ → Spacetime3 → Vec3} {π : ℕ → Spacetime3 → ℝ}
    (hsw : ∀ k, IsSuitableWeakSolutionOn (euclidBall 0 1) (-1) 0 (u k) (π k))
    (hbdd : ∀ k, scaledL3VelC (u k) (0, 0) 1 + scaledPressureD (π k) (0, 0) 1 ≤ M) :
    ∃ (φ : ℕ → ℕ) (u_lim : Spacetime3 → Vec3) (π_lim : Spacetime3 → ℝ),
      StrictMono φ ∧
      IsSuitableWeakSolutionOn (euclidBall 0 (3 / 4)) (-(3 / 4 : ℝ) ^ 2) 0 u_lim π_lim ∧
      Tendsto (fun k ↦ ∫ z in parabolicCyl (0, 0) (3 / 4), ‖u (φ k) z - u_lim z‖ ^ 3)
        atTop (𝓝 0) ∧
      (∀ ε : ℝ, 0 < ε → ∀ᶠ k in atTop, ∀ t ∈ Ioo (-(3 / 4 : ℝ) ^ 2) 0,
        IntegrableOn (fun x ↦ ‖u (φ k) (x, t) - u_lim (x, t)‖ ^ (9 / 8 : ℝ))
          (euclidBall 0 (3 / 4)) volume ∧
        (∫ x in euclidBall 0 (3 / 4), ‖u (φ k) (x, t) - u_lim (x, t)‖ ^ (9 / 8 : ℝ)) < ε) ∧
      (∃ (G : ℕ → Spacetime3 → VelGrad3) (G_lim : Spacetime3 → VelGrad3),
        (∀ k, (∀ᵐ t ∂volume.restrict (Ioo (-(3 / 4 : ℝ) ^ 2) 0),
          HasWeakVelGradOn (euclidBall 0 (3 / 4)) (fun x ↦ u (φ k) (x, t)) (fun x ↦ G k (x, t))) ∧
          AEStronglyMeasurable (G k) (volume.restrict (parabolicCyl (0, 0) (3 / 4))) ∧
          IntegrableOn (fun z ↦ velGradNormSq (G k z)) (parabolicCyl (0, 0) (3 / 4)) volume) ∧
        (∀ᵐ t ∂volume.restrict (Ioo (-(3 / 4 : ℝ) ^ 2) 0),
          HasWeakVelGradOn (euclidBall 0 (3 / 4)) (fun x ↦ u_lim (x, t)) (fun x ↦ G_lim (x, t))) ∧
        AEStronglyMeasurable G_lim (volume.restrict (parabolicCyl (0, 0) (3 / 4))) ∧
        IntegrableOn (fun z ↦ velGradNormSq (G_lim z)) (parabolicCyl (0, 0) (3 / 4)) volume ∧
        ∀ i j : Fin 3, ∀ h : Spacetime3 → ℝ,
          MemLp h 2 (volume.restrict (parabolicCyl (0, 0) (3 / 4))) →
          Tendsto (fun k ↦ ∫ z in parabolicCyl (0, 0) (3 / 4), G k z i j * h z) atTop
            (𝓝 (∫ z in parabolicCyl (0, 0) (3 / 4), G_lim z i j * h z))) ∧
      (∀ h : Spacetime3 → ℝ, MemLp h 3 (volume.restrict (parabolicCyl (0, 0) (3 / 4))) →
        Tendsto (fun k ↦ ∫ z in parabolicCyl (0, 0) (3 / 4), π (φ k) z * h z) atTop
          (𝓝 (∫ z in parabolicCyl (0, 0) (3 / 4), π_lim z * h z))) := by
  classical
  let B₃ : Set Vec3 := euclidBall 0 (3 / 4)
  let I₃ : Set ℝ := Ioo (-(3 / 4 : ℝ) ^ 2) 0
  let Q₃ : Set Spacetime3 := parabolicCyl (0, 0) (3 / 4)
  obtain ⟨hQ₃_eq, hB₃_fin, hQ₃_fin, hB₃_sub_1, hI₃_sub_1, hQ₃_sub_1⟩ := unitBall_three_quarters_geom
  have hB₃_open : IsOpen B₃ := isOpen_euclidBall 0 (3 / 4)
  obtain ⟨φ, u_lim, π_lim, G_seq, G_lim, K₁₀, E₃, C_G, C_π, hφ_mono, _, hE₃_nn, _, _,
    hulim_m, hulim_slice, hunif_l98, h103_all, hulim_l2_ae, hG_all, hGlim_m, hGlim_int, hG_weak,
    hπ_all, hπlim_m, hπlim_int, hπ_weak⟩ :=
    exists_unitBall_uniform_l98_and_weak_limits hM hsw hbdd
  have hu_slice_B₃ : ∀ k, ∀ᵐ t ∂volume.restrict I₃,
      MemLp (fun x ↦ u (φ k) (x, t)) 2 (volume.restrict B₃) ∧
      HasWeakVelGradOn B₃ (fun x ↦ u (φ k) (x, t)) (fun x ↦ G_seq k (x, t)) := fun k ↦
    (ae_restrict_of_ae_restrict_of_subset hI₃_sub_1 (hG_all k).1).mono fun t ⟨hlp, hwg⟩ ↦
      ⟨hlp.mono_measure (Measure.restrict_mono hB₃_sub_1 le_rfl), hwg.mono hB₃_sub_1⟩
  have hae_grad_ulim : ∀ᵐ t ∂volume.restrict I₃,
      HasWeakVelGradOn B₃ (fun x ↦ u_lim (x, t)) (fun x ↦ G_lim (x, t)) :=
    ae_hasWeakVelGradOn_unitBall_limit (fun t ht ↦ (hulim_slice t ht).2) hunif_l98
      (hulim_l2_ae.mono fun _ ht ↦ ht.1) hu_slice_B₃
      (fun k ↦ (hG_all k).2.1) (fun k ↦ (hG_all k).2.2.1) hGlim_m hGlim_int hG_weak
  have hulim_bdd : HasSliceL2BoundOn u_lim (0, 0) (3 / 4) :=
    ⟨E₃, hE₃_nn, by simpa [zero_sub] using hulim_l2_ae⟩
  have hulim_103 : IntegrableOn (fun z ↦ ‖u_lim z‖ ^ (10 / 3 : ℝ)) Q₃ volume := by
    refine integrableOn_parabolicCyl_norm_rpow_ten_div_three (by norm_num) hulim_m hulim_bdd
      hGlim_int ?_
    change ∀ᵐ t ∂volume.restrict (Ioo ((0, 0).2 - (3 / 4 : ℝ) ^ 2) (0, 0).2),
      HasWeakVelGradOn (euclidBall (0, 0).1 (3 / 4)) (fun x ↦ u_lim (x, t)) (fun x ↦ G_lim (x, t))
    simpa only [zero_sub] using hae_grad_ulim
  have hulim_3 : IntegrableOn (fun z ↦ ‖u_lim z‖ ^ 3) Q₃ volume :=
    integrableOn_norm_pow_three_of_ten_div_three hQ₃_fin hulim_m hulim_103
  have hu_φ_meas : ∀ k, AEStronglyMeasurable (u (φ k)) (volume.restrict Q₃) := fun k ↦
    (isSuitableWeakSolutionOn_iff.mp (hsw (φ k))).2.2.1.mono_measure
      (Measure.restrict_mono hQ₃_sub_1 le_rfl)
  have hl3 : Tendsto (fun k ↦ ∫ z in Q₃, ‖u (φ k) z - u_lim z‖ ^ 3) atTop (𝓝 0) :=
    tendsto_setIntegral_parabolicCyl_norm_pow_three_of_uniform_l98 (by norm_num) hu_φ_meas hulim_m
      (Eventually.of_forall h103_all) hulim_103 fun ε hε ↦
        (hunif_l98 ε hε).mono fun k hk t ht ↦ hk t ⟨by linarith [ht.1], ht.2.le⟩
  have hu3_bound : ∃ K₃ : ℝ, 0 ≤ K₃ ∧ ∀ k,
      IntegrableOn (fun z ↦ ‖u (φ k) z‖ ^ 3) Q₃ volume ∧
      (∫ z in Q₃, ‖u (φ k) z‖ ^ 3) ≤ K₃ := by
    refine ⟨M, hM, fun k ↦ ?_⟩
    have h3 := integrableOn_norm_pow_three_of_ten_div_three hQ₃_fin (hu_φ_meas k) (h103_all k).1
    have hQ₃_sub_Q1 : Q₃ ⊆ parabolicCyl (0, 0) 1 :=
      parabolicCyl_mono (0, 0) (by norm_num) (by norm_num)
    have hC1 : ∫ z in parabolicCyl (0, 0) 1, ‖u (φ k) z‖ ^ 3 ≤ M := by
      have hC : scaledL3VelC (u (φ k)) (0, 0) 1 ≤ M := by
        linarith [hbdd (φ k), scaledPressureD_nonneg (π (φ k)) (0, 0) 1]
      rwa [scaledL3VelC_apply, one_pow, inv_one, one_mul] at hC
    have h1 : IntegrableOn (fun z ↦ ‖u (φ k) z‖ ^ 3) (parabolicCyl (0, 0) 1) volume := by
      have hQ1_eq : parabolicCyl (0, 0) 1 = euclidBall 0 1 ×ˢ Ioo (-1 : ℝ) 0 := by
        rw [parabolicCyl_def, euclidBall_def, zero_sub, one_pow]
      obtain ⟨_, _, hu_m0, _, _, _, _, _, E₀, G_k, hE₀, hslice_k, _, hGk_int, _, _⟩ :=
        isSuitableWeakSolutionOn_iff.mp (hsw (φ k))
      have hu_m1 : AEStronglyMeasurable (u (φ k)) (volume.restrict (parabolicCyl (0, 0) 1)) :=
        hQ1_eq ▸ hu_m0
      have hw_1 := integrableOn_parabolicCyl_norm_rpow_ten_div_three zero_lt_one hu_m1
        ⟨E₀, hE₀, by
          change ∀ᵐ t ∂volume.restrict (Ioo ((0, 0).2 - 1 ^ 2) (0, 0).2),
            MemLp (fun x ↦ u (φ k) (x, t)) 2 (volume.restrict (euclidBall (0, 0).1 1)) ∧
            (∫ x in euclidBall (0, 0).1 1, ‖u (φ k) (x, t)‖ ^ 2) ≤ E₀
          simpa only [zero_sub, one_pow] using hslice_k.mono fun _ ht ↦ ⟨ht.1, ht.2.1⟩⟩
        (hQ1_eq ▸ hGk_int) (by
          change ∀ᵐ t ∂volume.restrict (Ioo ((0, 0).2 - 1 ^ 2) (0, 0).2),
            HasWeakVelGradOn (euclidBall (0, 0).1 1) (fun x ↦ u (φ k) (x, t)) (fun x ↦ G_k (x, t))
          simpa only [one_pow, zero_sub] using hslice_k.mono fun _ ht ↦ ht.2.2)
      exact integrableOn_norm_pow_three_of_ten_div_three (volume_parabolicCyl_lt_top (0, 0) 1)
        hu_m1 hw_1
    exact ⟨h3, (setIntegral_mono_set h1 (Eventually.of_forall fun _ ↦ pow_nonneg (norm_nonneg _) 3)
      (Eventually.of_forall hQ₃_sub_Q1)).trans hC1⟩
  obtain ⟨K₃, hK₃_nn, hu3_all⟩ := hu3_bound
  have hu_lim_cont : ∀ ψ_t : Vec3 → Vec3, ContDiff ℝ ∞ ψ_t → HasCompactSupport ψ_t →
      tsupport ψ_t ⊆ B₃ → ContinuousOn (fun t ↦ ∫ x in B₃, ⟪u_lim (x, t), ψ_t x⟫)
        (Ioc (-(3 / 4 : ℝ) ^ 2) 0) := by
    intro ψ_t hψ_cd hψ_cs hψ_sub
    obtain ⟨C, hC_nn, hC⟩ := exists_bound_of_cont_cs hψ_cd.continuous hψ_cs
    have hcont_ev : ∀ k, ContinuousOn (fun t ↦ ∫ x in B₃, ⟪u (φ k) (x, t), ψ_t x⟫)
        (Ioc (-(3 / 4 : ℝ) ^ 2) 0) := fun k ↦ by
      have heq : (fun t ↦ ∫ x in B₃, ⟪u (φ k) (x, t), ψ_t x⟫) =
          fun t ↦ ∫ x in euclidBall 0 1, ⟪u (φ k) (x, t), ψ_t x⟫ := funext fun t ↦
        setIntegral_subset_eq_of_sdiff_zero hB₃_open.measurableSet
          (isOpen_euclidBall 0 1).measurableSet hB₃_sub_1 fun x hx ↦ by
            rw [image_eq_zero_of_notMem_tsupport fun hm ↦ hx.2 (hψ_sub hm), inner_zero_right]
      rw [heq]
      exact ((isSuitableWeakSolutionOn_iff.mp (hsw (φ k))).2.2.2.2.2.2.1 ψ_t hψ_cd hψ_cs
        (hψ_sub.trans hB₃_sub_1)).mono (Ioc_subset_Ioc_left (by norm_num))
    have hunif : TendstoUniformlyOn (fun k t ↦ ∫ x in B₃, ⟪u (φ k) (x, t), ψ_t x⟫)
        (fun t ↦ ∫ x in B₃, ⟪u_lim (x, t), ψ_t x⟫) atTop (Ioc (-(3 / 4 : ℝ) ^ 2) 0) := by
      rw [Metric.tendstoUniformlyOn_iff]
      intro ε hε
      let C' : ℝ := C + 1
      have hC'_pos : 0 < C' := by dsimp [C']; linarith
      let r : ℝ := ε / (2 * C' * (volume.real B₃ + 1))
      have hr_pos : 0 < r := by have : 0 ≤ volume.real B₃ := measureReal_nonneg; positivity
      refine (hunif_l98 (r ^ (1 / 8 : ℝ) * ε / (2 * C')) (by positivity)).mono fun k hk t ht ↦ ?_
      have ht_icc : t ∈ Icc (-(3 / 4 : ℝ) ^ 2) 0 := ⟨ht.1.le, ht.2⟩
      have hu_int := integrableOn_inner_of_locallyIntegrableOn
        (((isSuitableWeakSolutionOn_iff.mp (hsw (φ k))).2.2.2.2.2.1 t
          ⟨by linarith [ht.1], ht.2⟩).mono_set hB₃_sub_1) hψ_cd.continuous hψ_cs hψ_sub
      have hv_int := integrableOn_inner_of_locallyIntegrableOn (hulim_slice t ht_icc).2
        hψ_cd.continuous hψ_cs hψ_sub
      obtain ⟨h98_int, h98_lt⟩ := hk t ht_icc
      have hc_r : IntegrableOn (fun _ : Vec3 ↦ r) B₃ volume :=
        integrableOn_const (C := r) (hs := hB₃_fin.ne)
      have hdom : IntegrableOn (fun x ↦
          C' * (r + (r ^ (1 / 8 : ℝ))⁻¹ * ‖u (φ k) (x, t) - u_lim (x, t)‖ ^ (9 / 8 : ℝ)))
          B₃ volume :=
        (hc_r.add (h98_int.const_mul (r ^ (1 / 8 : ℝ))⁻¹)).const_mul C'
      rw [dist_comm, Real.dist_eq, ← integral_sub hu_int hv_int]
      have hpt : ∀ x, ‖⟪u (φ k) (x, t), ψ_t x⟫ - ⟪u_lim (x, t), ψ_t x⟫‖ ≤
          C' * (r + (r ^ (1 / 8 : ℝ))⁻¹ * ‖u (φ k) (x, t) - u_lim (x, t)‖ ^ (9 / 8 : ℝ)) :=
        fun x ↦ by
          rw [Real.norm_eq_abs, ← inner_sub_left]
          calc |⟪u (φ k) (x, t) - u_lim (x, t), ψ_t x⟫|
              ≤ ‖u (φ k) (x, t) - u_lim (x, t)‖ * ‖ψ_t x‖ := abs_real_inner_le_norm _ _
            _ ≤ (r + (r ^ (1 / 8 : ℝ))⁻¹ * ‖u (φ k) (x, t) - u_lim (x, t)‖ ^ (9 / 8 : ℝ)) * C' :=
                mul_le_mul (le_add_rpow_nine_eighths (norm_nonneg _) hr_pos)
                  ((hC x).trans (by dsimp [C']; linarith)) (norm_nonneg _) (by positivity)
            _ = _ := mul_comm _ _
      have hbd : |∫ x in B₃, (⟪u (φ k) (x, t), ψ_t x⟫ - ⟪u_lim (x, t), ψ_t x⟫)| ≤
          C' * (volume.real B₃ * r + (r ^ (1 / 8 : ℝ))⁻¹ *
            ∫ x in B₃, ‖u (φ k) (x, t) - u_lim (x, t)‖ ^ (9 / 8 : ℝ)) := by
        rw [← Real.norm_eq_abs]
        refine (norm_integral_le_integral_norm _).trans
          ((integral_mono (hu_int.sub hv_int).norm hdom hpt).trans_eq ?_)
        rw [integral_const_mul, integral_add hc_r (h98_int.const_mul _),
          setIntegral_const, smul_eq_mul, integral_const_mul]
      have h1 : C' * (volume.real B₃ * r) ≤ ε / 2 := by
        have hpos : 0 < volume.real B₃ + 1 := by
          linarith [measureReal_nonneg (μ := (volume : Measure Vec3)) (s := B₃)]
        have heq_r : C' * (volume.real B₃ * r) =
            (ε / 2) * (volume.real B₃ / (volume.real B₃ + 1)) := by
          dsimp only [r]; field_simp [hC'_pos.ne', hpos.ne']
        rw [heq_r]
        exact (mul_le_mul_of_nonneg_left ((div_le_one hpos).mpr (by linarith))
          (half_pos hε).le).trans_eq (mul_one _)
      have h2 : C' * ((r ^ (1 / 8 : ℝ))⁻¹ *
          ∫ x in B₃, ‖u (φ k) (x, t) - u_lim (x, t)‖ ^ (9 / 8 : ℝ)) < ε / 2 := by
        have hr8 : 0 < r ^ (1 / 8 : ℝ) := Real.rpow_pos_of_pos hr_pos _
        exact (mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left h98_lt (inv_pos.mpr hr8))
          hC'_pos).trans_eq (by field_simp [hC'_pos.ne', hr8.ne'])
      linarith [hbd, mul_add C' (volume.real B₃ * r) ((r ^ (1 / 8 : ℝ))⁻¹ *
        ∫ x in B₃, ‖u (φ k) (x, t) - u_lim (x, t)‖ ^ (9 / 8 : ℝ))]
    exact hunif.continuousOn (Eventually.of_forall hcont_ev).frequently
  have hu_lim_div : ∀ᵐ t ∂volume.restrict I₃,
      IsDistributionalDivFreeOn B₃ (fun x ↦ u_lim (x, t)) := by
    have hdiv_k : ∀ k, ∀ᵐ t ∂volume.restrict I₃,
        IsDistributionalDivFreeOn B₃ (fun x ↦ u (φ k) (x, t)) :=
      fun k ↦ (ae_restrict_of_ae_restrict_of_subset hI₃_sub_1
        (isSuitableWeakSolutionOn_iff.mp (hsw (φ k))).2.2.2.2.2.2.2.1).mono
          fun _ hd ↦ hd.mono hB₃_sub_1
    filter_upwards [ae_restrict_mem measurableSet_Ioo, ae_all_iff.mpr hdiv_k] with t ht hdiv_t
    have ht_icc : t ∈ Icc (-(3 / 4 : ℝ) ^ 2) 0 := ⟨ht.1.le, ht.2.le⟩
    refine isDistributionalDivFreeOn_iff.mpr
      ⟨(hulim_slice t ht_icc).2, fun φ_t hφ_cd hφ_cs hφ_sub ↦ ?_⟩
    have hgrad_tsub : tsupport (∇ φ_t) ⊆ tsupport φ_t :=
      closure_minimal (fun _ hx ↦ by_contra fun h ↦ hx (TauCeti.gradient_of_notMem_tsupport h))
        (isClosed_tsupport _)
    have hgrad_cs : HasCompactSupport (∇ φ_t) :=
      hφ_cs.of_isClosed_subset (isClosed_tsupport _) hgrad_tsub
    have hgrad_sub : tsupport (∇ φ_t) ⊆ B₃ := hgrad_tsub.trans hφ_sub
    obtain ⟨C, _, hC⟩ := exists_bound_of_cont_cs (continuous_gradient_slice hφ_cd) hgrad_cs
    have hl1_tend : Tendsto (fun k ↦ ∫ x in B₃, ‖u (φ k) (x, t) - u_lim (x, t)‖) atTop (𝓝 0) :=
      tendsto_setIntegral_ball_norm_sub_of_uniform_l98 (by norm_num) ht_icc fun ε hε ↦ by
        simpa only [unitBall_def, B₃] using hunif_l98 ε hε
    have hl1_ev : ∀ᶠ k in atTop,
        IntegrableOn (fun x ↦ ‖u (φ k) (x, t) - u_lim (x, t)‖) B₃ volume :=
      (hunif_l98 1 zero_lt_one).mono fun k hk ↦ by
        have h98 := (hk t ht_icc).1
        have hdiff_m := ((((isSuitableWeakSolutionOn_iff.mp (hsw (φ k))).2.2.2.2.2.1 t
          ⟨by linarith [ht.1], ht.2.le⟩).mono_set hB₃_sub_1).aestronglyMeasurable).sub
          (hulim_slice t ht_icc).1
        exact ((integrableOn_const (C := (1 : ℝ)) (hs := hB₃_fin.ne)).add h98).mono' hdiff_m.norm
          (Eventually.of_forall fun x ↦ by
            rw [Real.norm_of_nonneg (norm_nonneg _)]
            simpa using le_add_rpow_nine_eighths (norm_nonneg (u (φ k) (x, t) - u_lim (x, t)))
              zero_lt_one)
    have hv_int := integrableOn_inner_of_locallyIntegrableOn (hulim_slice t ht_icc).2
      (continuous_gradient_slice hφ_cd) hgrad_cs hgrad_sub
    have htend : Tendsto (fun k ↦ ∫ x in B₃, ⟪u (φ k) (x, t), ∇ φ_t x⟫) atTop
        (𝓝 (∫ x in B₃, ⟪u_lim (x, t), ∇ φ_t x⟫)) := by
      refine tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero'
        (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ (by simpa using hl1_tend.const_mul C))
      refine hl1_ev.mono fun k hk_l1 ↦ ?_
      have hu_int := integrableOn_inner_of_locallyIntegrableOn
        (isDistributionalDivFreeOn_iff.mp (hdiv_t k)).1 (continuous_gradient_slice hφ_cd)
        hgrad_cs hgrad_sub
      rw [← integral_sub hu_int hv_int]
      refine (norm_integral_le_integral_norm _).trans ((integral_mono (hu_int.sub hv_int).norm
        (hk_l1.const_mul C) fun x ↦ ?_).trans_eq (integral_const_mul C _))
      rw [Real.norm_eq_abs, Pi.sub_apply, ← inner_sub_left, mul_comm C]
      exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (hC x) (norm_nonneg _))
    exact tendsto_nhds_unique htend (tendsto_const_nhds.congr fun k ↦
      ((isDistributionalDivFreeOn_iff.mp (hdiv_t k)).2 φ_t hφ_cd hφ_cs hφ_sub).symm)
  have hu_lim_mom : IsDistributionalMomentumOn B₃ (-(3 / 4 : ℝ) ^ 2) 0 u_lim G_lim π_lim :=
    isDistributionalMomentumOn_unitBall_limit hK₃_nn hu_φ_meas hu3_all hulim_m hulim_3 hl3
      (fun k ↦ (hG_all k).2.1) (fun k ↦ (hG_all k).2.2.1) hGlim_m hGlim_int hG_weak
      (fun k ↦ (hπ_all k).1) (fun k ↦ (hπ_all k).2.1)
      hπlim_m hπlim_int hπ_weak (fun k ↦ (hG_all k).2.2.2.2.1)
  have hu_lim_locE : ∀ φ_e : Spacetime3 → ℝ, IsLocalEnergyCutoffOn B₃ (-(3 / 4 : ℝ) ^ 2) φ_e →
      ∀ᵐ t ∂volume.restrict (Ioc (-(3 / 4 : ℝ) ^ 2) 0),
        (∫ x in B₃, ‖u_lim (x, t)‖ ^ 2 * φ_e (x, t)) +
          2 * (∫ z in B₃ ×ˢ Ioo (-(3 / 4 : ℝ) ^ 2) t, velGradNormSq (G_lim z) * φ_e z) ≤
        ∫ z in B₃ ×ˢ Ioo (-(3 / 4 : ℝ) ^ 2) t,
          (‖u_lim z‖ ^ 2 * (deriv (fun s ↦ φ_e (z.1, s)) z.2 + Δ (fun x ↦ φ_e (x, z.2)) z.1) +
            ⟪u_lim z, ∇ (fun x ↦ φ_e (x, z.2)) z.1⟫ * (‖u_lim z‖ ^ 2 + 2 * π_lim z)) :=
    ae_localEnergy_unitBall_limit hK₃_nn hu_φ_meas hu3_all hulim_m hulim_3 hl3
      (fun k ↦ (hG_all k).2.1) (fun k ↦ (hG_all k).2.2.1) hGlim_m hGlim_int hG_weak
      (fun k ↦ (hπ_all k).1) (fun k ↦ (hπ_all k).2.1) (fun k ↦ (hπ_all k).2.2)
      hπlim_m hπlim_int hπ_weak (fun k ↦ (hG_all k).2.2.2.2.2)
  have hsw_lim : IsSuitableWeakSolutionOn B₃ (-(3 / 4 : ℝ) ^ 2) 0 u_lim π_lim :=
    isSuitableWeakSolutionOn_iff.mpr
      ⟨hB₃_open, by norm_num, hQ₃_eq ▸ hulim_m, hQ₃_eq ▸ hπlim_m, hQ₃_eq ▸ hπlim_int,
        fun t ht ↦ (hulim_slice t ⟨ht.1.le, ht.2⟩).2, hu_lim_cont, hu_lim_div,
        E₃, G_lim, hE₃_nn,
        (hulim_l2_ae.and hae_grad_ulim).mono fun t ⟨⟨hlp, hle⟩, hwg⟩ ↦ ⟨hlp, hle, hwg⟩,
        hQ₃_eq ▸ hGlim_m, hQ₃_eq ▸ hGlim_int, hu_lim_mom, hu_lim_locE⟩
  refine ⟨φ, u_lim, π_lim, hφ_mono, hsw_lim, hl3,
    fun ε hε ↦ (hunif_l98 ε hε).mono fun k hk t ht ↦ hk t ⟨ht.1.le, ht.2.le⟩,
    ⟨G_seq, G_lim, fun k ↦ ⟨(hu_slice_B₃ k).mono fun _ h ↦ h.2, (hG_all k).2.1,
      (hG_all k).2.2.1⟩, hae_grad_ulim, hGlim_m, hGlim_int, hG_weak⟩,
    hπ_weak⟩

/-! ### Rescaled and translated local cylinder compactness theorem -/

/-- Local parabolic cylinder compactness for suitable weak solutions on any cylinder $Q(z_0, R_0)$:
given a sequence of suitable weak solutions $(u_k, \pi_k)$ on $Q(z_0, R_0)$ with uniform bound
$C(u_k; z_0, R_0) + D(\pi_k; z_0, R_0) \le M$, extracts a subsequence $(u_{\varphi(k)},
\pi_{\varphi(k)})$ and a suitable weak solution $(u_{\lim}, \pi_{\lim})$ on the interior cylinder
$Q(z_0, \frac{3}{4} R_0)$ converging strongly in $L^3(Q(z_0, \frac{3}{4} R_0))$, uniformly across
slices in $L^{9/8}(B(z_{0,x}, \frac{3}{4} R_0))$, weakly in $L^2$ for the spatial velocity gradient,
and weakly in $L^{3/2}$ for the pressure. -/
theorem extract_suitable_subseq_on_cyl {z₀ : Spacetime3} {R₀ M : ℝ} (hR₀ : 0 < R₀) (hM : 0 ≤ M)
    {u : ℕ → Spacetime3 → Vec3} {π : ℕ → Spacetime3 → ℝ}
    (hsw : ∀ k, IsSuitableWeakSolutionOn (euclidBall z₀.1 R₀) (z₀.2 - R₀ ^ 2) z₀.2 (u k) (π k))
    (hbdd : ∀ k, scaledL3VelC (u k) z₀ R₀ + scaledPressureD (π k) z₀ R₀ ≤ M) :
    ∃ (φ : ℕ → ℕ) (u_lim : Spacetime3 → Vec3) (π_lim : Spacetime3 → ℝ),
      StrictMono φ ∧
      IsSuitableWeakSolutionOn (euclidBall z₀.1 (3 * R₀ / 4)) (z₀.2 - (3 * R₀ / 4) ^ 2) z₀.2
        u_lim π_lim ∧
      Tendsto (fun k ↦ ∫ z in parabolicCyl z₀ (3 * R₀ / 4), ‖u (φ k) z - u_lim z‖ ^ 3)
        atTop (𝓝 0) ∧
      (∀ ε : ℝ, 0 < ε → ∀ᶠ k in atTop, ∀ t ∈ Ioo (z₀.2 - (3 * R₀ / 4) ^ 2) z₀.2,
        IntegrableOn (fun x ↦ ‖u (φ k) (x, t) - u_lim (x, t)‖ ^ (9 / 8 : ℝ))
          (euclidBall z₀.1 (3 * R₀ / 4)) volume ∧
        (∫ x in euclidBall z₀.1 (3 * R₀ / 4), ‖u (φ k) (x, t) - u_lim (x, t)‖ ^ (9 / 8 : ℝ)) <
          ε) ∧
      (∃ (G : ℕ → Spacetime3 → VelGrad3) (G_lim : Spacetime3 → VelGrad3),
        (∀ k, (∀ᵐ t ∂volume.restrict (Ioo (z₀.2 - (3 * R₀ / 4) ^ 2) z₀.2),
          HasWeakVelGradOn (euclidBall z₀.1 (3 * R₀ / 4)) (fun x ↦ u (φ k) (x, t))
            (fun x ↦ G k (x, t))) ∧
          AEStronglyMeasurable (G k) (volume.restrict (parabolicCyl z₀ (3 * R₀ / 4))) ∧
          IntegrableOn (fun z ↦ velGradNormSq (G k z)) (parabolicCyl z₀ (3 * R₀ / 4)) volume) ∧
        (∀ᵐ t ∂volume.restrict (Ioo (z₀.2 - (3 * R₀ / 4) ^ 2) z₀.2),
          HasWeakVelGradOn (euclidBall z₀.1 (3 * R₀ / 4)) (fun x ↦ u_lim (x, t))
            (fun x ↦ G_lim (x, t))) ∧
        AEStronglyMeasurable G_lim (volume.restrict (parabolicCyl z₀ (3 * R₀ / 4))) ∧
        IntegrableOn (fun z ↦ velGradNormSq (G_lim z)) (parabolicCyl z₀ (3 * R₀ / 4)) volume ∧
        ∀ i j : Fin 3, ∀ h : Spacetime3 → ℝ,
          MemLp h 2 (volume.restrict (parabolicCyl z₀ (3 * R₀ / 4))) →
          Tendsto (fun k ↦ ∫ z in parabolicCyl z₀ (3 * R₀ / 4), G k z i j * h z) atTop
            (𝓝 (∫ z in parabolicCyl z₀ (3 * R₀ / 4), G_lim z i j * h z))) ∧
      (∀ h : Spacetime3 → ℝ, MemLp h 3 (volume.restrict (parabolicCyl z₀ (3 * R₀ / 4))) →
        Tendsto (fun k ↦ ∫ z in parabolicCyl z₀ (3 * R₀ / 4), π (φ k) z * h z) atTop
          (𝓝 (∫ z in parabolicCyl z₀ (3 * R₀ / 4), π_lim z * h z))) := by
  classical
  have hR₀2 : 0 < R₀ ^ 2 := sq_pos_of_pos hR₀
  let u' : ℕ → Spacetime3 → Vec3 := fun k ↦ rescaleVel R₀ (fun w ↦ u k (translateSpacetime z₀ w))
  let π' : ℕ → Spacetime3 → ℝ := fun k ↦ rescalePress R₀ (fun w ↦ π k (translateSpacetime z₀ w))
  have hsw' : ∀ k, IsSuitableWeakSolutionOn (euclidBall 0 1) (-1) 0 (u' k) (π' k) := fun k ↦ by
    have htr := (hsw k).translate z₀
    have hB : (fun x : Vec3 ↦ x + z₀.1) ⁻¹' euclidBall z₀.1 R₀ = euclidBall 0 R₀ := by
      ext x; simp [euclidBall_def, dist_eq_norm]
    have ht1 : z₀.2 - R₀ ^ 2 - z₀.2 = -R₀ ^ 2 := by ring
    have ht2 : z₀.2 - z₀.2 = 0 := sub_self z₀.2
    rw [hB, ht1, ht2] at htr
    have hsc := htr.rescale hR₀
    have hB1 : (fun x : Vec3 ↦ R₀ • x) ⁻¹' euclidBall 0 R₀ = euclidBall 0 1 := by
      ext x; simp only [mem_preimage, mem_euclidBall_iff, dist_zero_right, norm_smul,
        Real.norm_of_nonneg hR₀.le]
      exact ⟨fun h ↦ (mul_lt_iff_lt_one_right hR₀).mp h, fun h ↦
        (mul_lt_iff_lt_one_right hR₀).mpr h⟩
    have ht1' : (R₀ ^ 2)⁻¹ * (-R₀ ^ 2) = -1 := by field_simp [hR₀.ne']
    have ht2' : (R₀ ^ 2)⁻¹ * (0 : ℝ) = 0 := mul_zero _
    rwa [hB1, ht1', ht2'] at hsc
  have hbdd' : ∀ k, scaledL3VelC (u' k) (0, 0) 1 + scaledPressureD (π' k) (0, 0) 1 ≤ M :=
    fun k ↦ by
      have h0 : parabolicPointScale R₀ (0, 0) = (0, 0) := by ext <;> simp [parabolicPointScale_def]
      have hz : translateSpacetime z₀ (0, 0) = z₀ := by ext <;> simp [translateSpacetime_def]
      dsimp only [u', π']
      rw [scaledL3VelC_rescaleVel hR₀, scaledPressureD_rescalePress hR₀, h0, mul_one,
        scaledL3VelC_translate, scaledPressureD_translate, hz]
      exact hbdd k
  obtain ⟨φ, u'_lim, π'_lim, hφ_mono, hsw'_lim, hl3', hl98', ⟨G', G'_lim, hG'k, hG'lim_slice,
      hG'lim_m, hG'lim_int, hG'_weak⟩, hπ'_weak⟩ :=
    extract_suitable_subseq_on_unitBall hM hsw' hbdd'
  let R₃ : ℝ := 3 * R₀ / 4
  let Q₀ : Set Spacetime3 := parabolicCyl (0, 0) (3 / 4)
  have hQ₀_meas : MeasurableSet Q₀ := measurableSet_parabolicCyl (0, 0) (3 / 4)
  have hQ₃_meas : MeasurableSet (parabolicCyl z₀ R₃) := measurableSet_parabolicCyl z₀ R₃
  let u_lim : Spacetime3 → Vec3 := fun z ↦ rescaleVel R₀⁻¹ u'_lim (translateSpacetime (-z₀) z)
  let π_lim : Spacetime3 → ℝ := fun z ↦ rescalePress R₀⁻¹ π'_lim (translateSpacetime (-z₀) z)
  let G : ℕ → Spacetime3 → VelGrad3 :=
    fun k z ↦ rescaleVelGrad R₀⁻¹ (G' k) (translateSpacetime (-z₀) z)
  let G_lim : Spacetime3 → VelGrad3 :=
    fun z ↦ rescaleVelGrad R₀⁻¹ G'_lim (translateSpacetime (-z₀) z)
  have hu_inv : ∀ k z, u (φ k) z = rescaleVel R₀⁻¹ (u' (φ k)) (translateSpacetime (-z₀) z) :=
    fun k z ↦ by
      dsimp only [u']
      rw [rescaleVel_rescaleVel, mul_inv_cancel₀ hR₀.ne', rescaleVel_one,
        translateSpacetime_translateSpacetime, neg_add_cancel, translateSpacetime_zero]
  have hπ_inv : ∀ k z, π (φ k) z = rescalePress R₀⁻¹ (π' (φ k)) (translateSpacetime (-z₀) z) :=
    fun k z ↦ by
      dsimp only [π']
      rw [rescalePress_rescalePress, mul_inv_cancel₀ hR₀.ne', rescalePress_one,
        translateSpacetime_translateSpacetime, neg_add_cancel, translateSpacetime_zero]
  have hsw_lim : IsSuitableWeakSolutionOn (euclidBall z₀.1 R₃) (z₀.2 - R₃ ^ 2) z₀.2
      u_lim π_lim := by
    have hsc := hsw'_lim.rescale (inv_pos.mpr hR₀)
    have hB' : (fun x : Vec3 ↦ R₀⁻¹ • x) ⁻¹' euclidBall 0 (3 / 4) = euclidBall 0 R₃ := by
      ext x; simp only [mem_preimage, mem_euclidBall_iff, dist_zero_right, norm_smul,
        Real.norm_of_nonneg (inv_pos.mpr hR₀).le, R₃]
      rw [inv_mul_lt_iff₀ hR₀]; ring_nf
    have ht1' : ((R₀⁻¹) ^ 2)⁻¹ * (-(3 / 4 : ℝ) ^ 2) = -R₃ ^ 2 := by
      dsimp [R₃]; rw [inv_pow, inv_inv]; ring
    have ht2' : ((R₀⁻¹) ^ 2)⁻¹ * (0 : ℝ) = 0 := mul_zero _
    rw [hB', ht1', ht2'] at hsc
    have htr := hsc.translate (-z₀)
    have hB'' : (fun x : Vec3 ↦ x + (-z₀).1) ⁻¹' euclidBall 0 R₃ = euclidBall z₀.1 R₃ := by
      ext x; simp [euclidBall_def, dist_eq_norm, sub_eq_add_neg]
    have ht1'' : -R₃ ^ 2 - (-z₀).2 = z₀.2 - R₃ ^ 2 := by simp; ring
    have ht2'' : (0 : ℝ) - (-z₀).2 = z₀.2 := by simp
    rwa [hB'', ht1'', ht2''] at htr
  -- Space-time pullback e_pb : Q(z₀, R₃) ≃ Q(0, 3/4) and forward e_fw = e_pb.symm
  let etr : Spacetime3 ≃ᵐ Spacetime3 := (Homeomorph.addRight (-z₀)).toMeasurableEquiv
  let esc : Spacetime3 ≃ᵐ Spacetime3 := parabolicPointScaleMeasurableEquiv (inv_pos.mpr hR₀)
  let e_pb : Spacetime3 ≃ᵐ Spacetime3 := etr.trans esc
  let e_fw : Spacetime3 ≃ᵐ Spacetime3 :=
    (parabolicPointScaleMeasurableEquiv hR₀).trans (Homeomorph.addRight z₀).toMeasurableEquiv
  have he_pb_fn : ∀ z, e_pb z = parabolicPointScale R₀⁻¹ (translateSpacetime (-z₀) z) := fun z ↦ by
    ext <;> simp [e_pb, etr, esc, translateSpacetime_def]
  have he_fw_fn : ∀ w, e_fw w = translateSpacetime z₀ (parabolicPointScale R₀ w) := fun w ↦ by
    ext <;> simp [e_fw, translateSpacetime_def]
  have hfw_pb : ∀ w, e_pb (e_fw w) = w := fun w ↦ by
    rw [he_pb_fn, he_fw_fn, translateSpacetime_translateSpacetime, add_neg_cancel,
      translateSpacetime_zero, parabolicPointScale_parabolicPointScale,
      mul_inv_cancel₀ hR₀.ne', parabolicPointScale_one]
  have hpb_fw : ∀ z, e_fw (e_pb z) = z := fun z ↦ by
    rw [he_pb_fn, he_fw_fn, parabolicPointScale_parabolicPointScale, inv_mul_cancel₀ hR₀.ne',
      parabolicPointScale_one, translateSpacetime_translateSpacetime, neg_add_cancel,
      translateSpacetime_zero]
  have hQ_pre_etr : etr ⁻¹' parabolicCyl (0, 0) R₃ = parabolicCyl z₀ R₃ := by
    have h := preimage_translateSpacetime_parabolicCyl (-z₀) z₀ R₃
    have hz' : translateSpacetime (-z₀) z₀ = (0, 0) := by ext <;> simp [translateSpacetime_def]
    rw [hz'] at h
    have hetr_fn : (etr : Spacetime3 → Spacetime3) = translateSpacetime (-z₀) := rfl
    rwa [hetr_fn]
  have hQ_pre_esc : esc ⁻¹' Q₀ = parabolicCyl (0, 0) R₃ := by
    have h := preimage_parabolicPointScale_parabolicCyl (inv_pos.mpr hR₀) (0, 0) R₃
    have h0' : parabolicPointScale R₀⁻¹ (0, 0) = (0, 0) := by
      ext <;> simp [parabolicPointScale_def]
    have hr' : R₀⁻¹ * R₃ = 3 / 4 := by dsimp [R₃]; field_simp [hR₀.ne']
    rwa [h0', hr', ← funext (parabolicPointScaleMeasurableEquiv_apply (inv_pos.mpr hR₀))] at h
  have hQ_pre : e_pb ⁻¹' Q₀ = parabolicCyl z₀ R₃ := by
    rw [show (e_pb : Spacetime3 → Spacetime3) = esc ∘ etr from rfl, preimage_comp,
      hQ_pre_esc, hQ_pre_etr]
  have hQ_pre_fw : e_fw ⁻¹' parabolicCyl z₀ R₃ = Q₀ := by
    ext w; rw [mem_preimage, ← hQ_pre, mem_preimage, hfw_pb]
  have hmap_pb : Measure.map e_pb volume = ENNReal.ofReal (R₀ ^ 5) • volume := by
    have hesc_map : Measure.map esc volume = ENNReal.ofReal (R₀ ^ 5) • volume := by
      have h := map_parabolicPointScale_volume (inv_pos.mpr hR₀)
      rw [inv_pow, inv_inv] at h
      simpa only [esc, funext (parabolicPointScaleMeasurableEquiv_apply (inv_pos.mpr hR₀))] using h
    rw [show (e_pb : Spacetime3 → Spacetime3) = esc ∘ etr from rfl,
      ← Measure.map_map esc.measurable etr.measurable, map_addRight_spacetime_volume (-z₀),
      hesc_map]
  have hmap_fw : Measure.map e_fw volume = ENNReal.ofReal ((R₀ ^ 5)⁻¹) • volume := by
    let esc_fw := parabolicPointScaleMeasurableEquiv hR₀
    let etr_fw := (Homeomorph.addRight z₀).toMeasurableEquiv
    have hesc_fw : Measure.map esc_fw volume = ENNReal.ofReal ((R₀ ^ 5)⁻¹) • volume := by
      simpa only [esc_fw, funext (parabolicPointScaleMeasurableEquiv_apply hR₀)] using
        map_parabolicPointScale_volume hR₀
    have hetr_fw : Measure.map etr_fw volume = volume := map_addRight_spacetime_volume z₀
    rw [show (e_fw : Spacetime3 → Spacetime3) = etr_fw ∘ esc_fw from rfl,
      ← Measure.map_map etr_fw.measurable esc_fw.measurable, hesc_fw, Measure.map_smul, hetr_fw]
    exact etr_fw.measurable.aemeasurable
  have hsetInt_pb : ∀ f : Spacetime3 → ℝ,
      ∫ z in parabolicCyl z₀ R₃, f (e_pb z) = R₀ ^ 5 * ∫ w in Q₀, f w := fun f ↦ by
    have heq := setIntegral_map_equiv (μ := volume) e_pb f Q₀
    rw [hmap_pb, hQ_pre, Measure.restrict_smul, integral_smul_measure,
      ENNReal.toReal_ofReal (by positivity), smul_eq_mul] at heq
    exact heq.symm
  have hqm_pb := quasiMeasurePreserving_restrict_preimage e_pb hmap_pb hQ₀_meas hQ_pre
  -- 1. Strong L³ convergence on Q(z₀, R₃)
  have hl3_res : Tendsto (fun k ↦ ∫ z in parabolicCyl z₀ R₃, ‖u (φ k) z - u_lim z‖ ^ 3)
      atTop (𝓝 0) := by
    have heq : ∀ k, (∫ z in parabolicCyl z₀ R₃, ‖u (φ k) z - u_lim z‖ ^ 3) =
        R₀ ^ 2 * ∫ w in Q₀, ‖u' (φ k) w - u'_lim w‖ ^ 3 := fun k ↦ by
      have hpt : ∀ z, ‖u (φ k) z - u_lim z‖ ^ 3 =
          R₀⁻¹ ^ 3 * ‖u' (φ k) (e_pb z) - u'_lim (e_pb z)‖ ^ 3 := fun z ↦ by
        rw [hu_inv k z]
        dsimp only [u_lim]
        rw [rescaleVel_apply, rescaleVel_apply, ← smul_sub, norm_smul,
          Real.norm_of_nonneg (inv_pos.mpr hR₀).le, mul_pow, he_pb_fn]
      rw [setIntegral_congr_fun hQ₃_meas fun z _ ↦ hpt z, integral_const_mul,
        hsetInt_pb (fun w ↦ ‖u' (φ k) w - u'_lim w‖ ^ 3)]
      field_simp [hR₀.ne']
    simp_rw [heq]
    simpa only [mul_zero] using hl3'.const_mul (R₀ ^ 2)
  -- 2. Uniform slicewise L^{9/8} convergence on euclidBall z₀.1 R₃
  let ex_tr : Vec3 ≃ᵐ Vec3 := (Homeomorph.addRight (-z₀.1)).toMeasurableEquiv
  let ex_sc : Vec3 ≃ᵐ Vec3 :=
    (Homeomorph.smul (Units.mk0 R₀⁻¹ (inv_ne_zero hR₀.ne'))).toMeasurableEquiv
  let ex_pb : Vec3 ≃ᵐ Vec3 := ex_tr.trans ex_sc
  have hex_fn : ∀ x, ex_pb x = R₀⁻¹ • (x - z₀.1) := fun x ↦ by
    simp [ex_pb, ex_tr, ex_sc, sub_eq_add_neg]
  have hmap_x : Measure.map ex_pb volume = ENNReal.ofReal (R₀ ^ 3) • volume := by
    have htr_x : Measure.map ex_tr volume = volume := map_add_right_eq_self volume (-z₀.1)
    have hsc_x : Measure.map ex_sc volume = ENNReal.ofReal ((R₀⁻¹ ^ 3)⁻¹) • volume :=
      map_smul_vec3_volume (inv_pos.mpr hR₀)
    rw [inv_pow, inv_inv] at hsc_x
    rw [show (ex_pb : Vec3 → Vec3) = ex_sc ∘ ex_tr from rfl,
      ← Measure.map_map ex_sc.measurable ex_tr.measurable, htr_x, hsc_x]
  have hB_pre_x : ex_pb ⁻¹' euclidBall 0 (3 / 4) = euclidBall z₀.1 R₃ := by
    ext x
    simp only [mem_preimage, hex_fn, mem_euclidBall_iff, dist_zero_right]
    rw [dist_eq_norm, norm_smul, Real.norm_of_nonneg (inv_pos.mpr hR₀).le, inv_mul_lt_iff₀ hR₀]
    dsimp [R₃]; ring_nf
  have hl98_res : ∀ ε : ℝ, 0 < ε → ∀ᶠ k in atTop, ∀ t ∈ Ioo (z₀.2 - R₃ ^ 2) z₀.2,
      IntegrableOn (fun x ↦ ‖u (φ k) (x, t) - u_lim (x, t)‖ ^ (9 / 8 : ℝ))
        (euclidBall z₀.1 R₃) volume ∧
      (∫ x in euclidBall z₀.1 R₃, ‖u (φ k) (x, t) - u_lim (x, t)‖ ^ (9 / 8 : ℝ)) < ε := by
    intro ε hε
    have hc_pos : 0 < R₀ ^ (15 / 8 : ℝ) := Real.rpow_pos_of_pos hR₀ _
    refine (hl98' (ε / R₀ ^ (15 / 8 : ℝ)) (div_pos hε hc_pos)).mono fun k hk t ht ↦ ?_
    let s : ℝ := R₀⁻¹ ^ 2 * (t - z₀.2)
    have hs_mem : s ∈ Ioo (-(3 / 4 : ℝ) ^ 2) 0 := by
      dsimp [s, R₃] at ht ⊢
      refine ⟨?_, mul_neg_of_pos_of_neg (by positivity) (by linarith [ht.2])⟩
      rw [inv_pow, lt_inv_mul_iff₀ hR₀2]; nlinarith [ht.1]
    obtain ⟨hint_s, hlt_s⟩ := hk s hs_mem
    have hpt_x : ∀ x : Vec3, ‖u (φ k) (x, t) - u_lim (x, t)‖ ^ (9 / 8 : ℝ) =
        (R₀ ^ (9 / 8 : ℝ))⁻¹ * ‖u' (φ k) (ex_pb x, s) - u'_lim (ex_pb x, s)‖ ^ (9 / 8 : ℝ) :=
      fun x ↦ by
        rw [hu_inv k (x, t)]
        dsimp only [u_lim]
        have hst : parabolicPointScale R₀⁻¹ (translateSpacetime (-z₀) (x, t)) = (ex_pb x, s) := by
          ext <;> simp [parabolicPointScale_def, translateSpacetime_def, hex_fn, s, sub_eq_add_neg]
        rw [rescaleVel_apply, rescaleVel_apply, hst, ← smul_sub, norm_smul,
          Real.norm_of_nonneg (inv_pos.mpr hR₀).le,
          Real.mul_rpow (inv_pos.mpr hR₀).le (norm_nonneg _), Real.inv_rpow hR₀.le]
    have hint_x : IntegrableOn (fun x ↦ ‖u (φ k) (x, t) - u_lim (x, t)‖ ^ (9 / 8 : ℝ))
        (euclidBall z₀.1 R₃) volume := by
      have hc := (integrable_of_quasiMeasurePreserving_smul ex_pb ENNReal.ofReal_ne_top hmap_x
        (isOpen_euclidBall 0 (3 / 4)).measurableSet hB_pre_x hint_s).const_mul
        (R₀ ^ (9 / 8 : ℝ))⁻¹
      exact hc.congr (Eventually.of_forall fun x ↦ (hpt_x x).symm)
    refine ⟨hint_x, ?_⟩
    have hcov_x := setIntegral_map_equiv (μ := volume) ex_pb
      (fun y ↦ ‖u' (φ k) (y, s) - u'_lim (y, s)‖ ^ (9 / 8 : ℝ)) (euclidBall 0 (3 / 4))
    rw [hmap_x, hB_pre_x, Measure.restrict_smul, integral_smul_measure,
      ENNReal.toReal_ofReal (by positivity), smul_eq_mul] at hcov_x
    have hint_eq : (∫ x in euclidBall z₀.1 R₃, ‖u (φ k) (x, t) - u_lim (x, t)‖ ^ (9 / 8 : ℝ)) =
        R₀ ^ (15 / 8 : ℝ) *
          ∫ y in euclidBall 0 (3 / 4), ‖u' (φ k) (y, s) - u'_lim (y, s)‖ ^ (9 / 8 : ℝ) := by
      rw [setIntegral_congr_fun (isOpen_euclidBall z₀.1 R₃).measurableSet fun x _ ↦ hpt_x x,
        integral_const_mul, ← hcov_x, ← mul_assoc]
      congr 1
      have hpow : (R₀ ^ 3 : ℝ) = R₀ ^ (3 : ℝ) := (Real.rpow_natCast R₀ 3).symm
      rw [inv_mul_eq_div, hpow, ← Real.rpow_sub hR₀]
      norm_num
    rw [hint_eq]
    exact (mul_lt_mul_of_pos_left hlt_s hc_pos).trans_eq (mul_div_cancel₀ _ hc_pos.ne')
  -- 3. Weak spatial velocity gradients, measurability, L², and weak L² convergence
  let et_tr : ℝ ≃ᵐ ℝ := (Homeomorph.addRight (-z₀.2)).toMeasurableEquiv
  let et_sc : ℝ ≃ᵐ ℝ :=
    (Homeomorph.mulLeft₀ (R₀⁻¹ ^ 2) (sq_pos_of_pos (inv_pos.mpr hR₀)).ne').toMeasurableEquiv
  let et_pb : ℝ ≃ᵐ ℝ := et_tr.trans et_sc
  have het_fn : ∀ t, et_pb t = R₀⁻¹ ^ 2 * (t - z₀.2) := fun t ↦ by
    simp [et_pb, et_tr, et_sc, sub_eq_add_neg]
  have hmap_t : Measure.map et_pb volume = ENNReal.ofReal (R₀ ^ 2) • volume := by
    have htr_t : Measure.map et_tr volume = volume := map_add_right_eq_self volume (-z₀.2)
    have hsc_t : Measure.map et_sc volume = ENNReal.ofReal ((R₀⁻¹ ^ 2)⁻¹) • volume :=
      map_mul_real_volume (sq_pos_of_pos (inv_pos.mpr hR₀))
    rw [inv_pow, inv_inv] at hsc_t
    rw [show (et_pb : ℝ → ℝ) = et_sc ∘ et_tr from rfl,
      ← Measure.map_map et_sc.measurable et_tr.measurable, htr_t, hsc_t]
  have hI_pre_t : et_pb ⁻¹' Ioo (-(3 / 4 : ℝ) ^ 2) 0 = Ioo (z₀.2 - R₃ ^ 2) z₀.2 := by
    ext t; simp only [mem_preimage, het_fn, mem_Ioo, R₃]
    refine ⟨fun ⟨h1, h2⟩ ↦ ⟨?_, ?_⟩, fun ⟨h1, h2⟩ ↦ ⟨?_, ?_⟩⟩
    · rw [inv_pow, lt_inv_mul_iff₀ hR₀2] at h1; nlinarith
    · have := mul_lt_mul_of_pos_left h2 hR₀2
      rw [← mul_assoc, inv_pow, mul_inv_cancel₀ hR₀2.ne', one_mul, mul_zero] at this; linarith
    · rw [inv_pow, lt_inv_mul_iff₀ hR₀2]; nlinarith
    · exact mul_neg_of_pos_of_neg (by positivity) (by linarith)
  have hqm_t := quasiMeasurePreserving_restrict_preimage et_pb hmap_t measurableSet_Ioo hI_pre_t
  have hgrad_pullback : ∀ {w₀ : Spacetime3 → Vec3} {H₀ : Spacetime3 → VelGrad3},
      (∀ᵐ s ∂volume.restrict (Ioo (-(3 / 4 : ℝ) ^ 2) 0),
        HasWeakVelGradOn (euclidBall 0 (3 / 4)) (fun y ↦ w₀ (y, s)) (fun y ↦ H₀ (y, s))) →
      ∀ᵐ t ∂volume.restrict (Ioo (z₀.2 - R₃ ^ 2) z₀.2),
        HasWeakVelGradOn (euclidBall z₀.1 R₃)
          (fun x ↦ rescaleVel R₀⁻¹ w₀ (translateSpacetime (-z₀) (x, t)))
          (fun x ↦ rescaleVelGrad R₀⁻¹ H₀ (translateSpacetime (-z₀) (x, t))) := by
    intro w₀ H₀ hae
    refine (hqm_t.ae hae).mono fun t hwg ↦ ?_
    have hpre_sc : (fun x : Vec3 ↦ (R₀⁻¹)⁻¹ • x) ⁻¹' euclidBall 0 R₃ = euclidBall 0 (3 / 4) := by
      ext y; simp only [inv_inv, mem_preimage, mem_euclidBall_iff, dist_zero_right, norm_smul,
        Real.norm_of_nonneg hR₀.le, R₃]
      exact ⟨fun h ↦ by nlinarith, fun h ↦ by nlinarith⟩
    have hsc_wg := hasWeakVelGradOn_comp_scale (isOpen_euclidBall 0 R₃) (inv_pos.mpr hR₀)
      (by rwa [hpre_sc] : HasWeakVelGradOn ((fun x ↦ (R₀⁻¹)⁻¹ • x) ⁻¹' euclidBall 0 R₃)
        (fun y ↦ w₀ (y, et_pb t)) (fun y ↦ H₀ (y, et_pb t)))
    have hpre_tr : (fun x : Vec3 ↦ x + z₀.1) ⁻¹' euclidBall z₀.1 R₃ = euclidBall 0 R₃ := by
      ext y; simp [euclidBall_def, dist_eq_norm]
    have htr_wg := hasWeakVelGradOn_comp_translate (isOpen_euclidBall z₀.1 R₃) z₀.1
      (by rwa [hpre_tr] : HasWeakVelGradOn ((fun x ↦ x + z₀.1) ⁻¹' euclidBall z₀.1 R₃)
        (fun x ↦ R₀⁻¹ • w₀ (R₀⁻¹ • x, et_pb t))
        (fun x i j ↦ R₀⁻¹ ^ 2 * H₀ (R₀⁻¹ • x, et_pb t) i j))
    have heq_w : (fun x ↦ R₀⁻¹ • w₀ (R₀⁻¹ • (x - z₀.1), et_pb t)) =
        fun x ↦ rescaleVel R₀⁻¹ w₀ (translateSpacetime (-z₀) (x, t)) := by
      ext x i
      simp [rescaleVel_apply, parabolicPointScale_def, translateSpacetime_def, het_fn,
        sub_eq_add_neg]
    have heq_H : (fun x i j ↦ R₀⁻¹ ^ 2 * H₀ (R₀⁻¹ • (x - z₀.1), et_pb t) i j) =
        fun x ↦ rescaleVelGrad R₀⁻¹ H₀ (translateSpacetime (-z₀) (x, t)) := by
      ext x i j
      simp [rescaleVelGrad_apply, parabolicPointScale_def, translateSpacetime_def, het_fn,
        sub_eq_add_neg]
    rwa [heq_w, heq_H] at htr_wg
  have hG_meas_pb : ∀ {H₀ : Spacetime3 → VelGrad3},
      AEStronglyMeasurable H₀ (volume.restrict Q₀) →
      AEStronglyMeasurable (fun z ↦ rescaleVelGrad R₀⁻¹ H₀ (translateSpacetime (-z₀) z))
        (volume.restrict (parabolicCyl z₀ R₃)) := fun {H₀} hH₀_m ↦
    ((hH₀_m.comp_quasiMeasurePreserving hqm_pb).const_smul (R₀⁻¹ ^ 2)).congr
      (Eventually.of_forall fun z ↦ by
        ext i j; simp [Function.comp_def, he_pb_fn, rescaleVelGrad_apply])
  have hG_int_pb : ∀ {H₀ : Spacetime3 → VelGrad3},
      IntegrableOn (fun w ↦ velGradNormSq (H₀ w)) Q₀ volume →
      IntegrableOn (fun z ↦ velGradNormSq (rescaleVelGrad R₀⁻¹ H₀ (translateSpacetime (-z₀) z)))
        (parabolicCyl z₀ R₃) volume := fun {H₀} hH₀_int ↦
    ((integrable_of_quasiMeasurePreserving_smul e_pb ENNReal.ofReal_ne_top hmap_pb hQ₀_meas
      hQ_pre hH₀_int).const_mul (R₀⁻¹ ^ 4)).congr
      (Eventually.of_forall fun z ↦ by
        dsimp only [Function.comp_def]; rw [he_pb_fn]
        simp only [velGradNormSq_apply, rescaleVelGrad_apply, mul_pow, ← Finset.mul_sum]
        congr 1; ring)
  have heq_int_sq : ∀ (F₀ : Spacetime3 → ℝ) (h : Spacetime3 → ℝ),
      (∫ z in parabolicCyl z₀ R₃, R₀⁻¹ ^ 2 * F₀ (e_pb z) * h z) =
      R₀ ^ 3 * ∫ w in Q₀, F₀ w * (h ∘ e_fw) w := fun F₀ h ↦ by
    have hpt : ∀ z, R₀⁻¹ ^ 2 * F₀ (e_pb z) * h z =
        R₀⁻¹ ^ 2 * (F₀ (e_pb z) * (h ∘ e_fw) (e_pb z)) := fun z ↦ by
      rw [Function.comp_apply, hpb_fw, mul_assoc]
    rw [setIntegral_congr_fun hQ₃_meas fun z _ ↦ hpt z, integral_const_mul,
      hsetInt_pb (fun w ↦ F₀ w * (h ∘ e_fw) w)]
    field_simp [hR₀.ne']
  have hG_weak_res : ∀ i j : Fin 3, ∀ h : Spacetime3 → ℝ,
      MemLp h 2 (volume.restrict (parabolicCyl z₀ R₃)) →
      Tendsto (fun k ↦ ∫ z in parabolicCyl z₀ R₃, G k z i j * h z) atTop
        (𝓝 (∫ z in parabolicCyl z₀ R₃, G_lim z i j * h z)) := by
    intro i j h hh
    have hh_fw := memLp_of_quasiMeasurePreserving_smul e_fw ENNReal.ofReal_ne_top hmap_fw hQ₃_meas
      hQ_pre_fw hh
    have heq_G : ∀ H₀ : Spacetime3 → VelGrad3,
        (∫ z in parabolicCyl z₀ R₃,
          rescaleVelGrad R₀⁻¹ H₀ (translateSpacetime (-z₀) z) i j * h z) =
        R₀ ^ 3 * ∫ w in Q₀, H₀ w i j * (h ∘ e_fw) w := fun H₀ ↦ by
      rw [setIntegral_congr_fun hQ₃_meas fun z _ ↦ by rw [rescaleVelGrad_apply, ← he_pb_fn]]
      exact heq_int_sq (fun w ↦ H₀ w i j) h
    simp_rw [show ∀ k, (∫ z in parabolicCyl z₀ R₃, G k z i j * h z) =
        R₀ ^ 3 * ∫ w in Q₀, G' k w i j * (h ∘ e_fw) w from fun k ↦ heq_G (G' k),
      show (∫ z in parabolicCyl z₀ R₃, G_lim z i j * h z) =
        R₀ ^ 3 * ∫ w in Q₀, G'_lim w i j * (h ∘ e_fw) w from heq_G G'_lim]
    exact (hG'_weak i j (h ∘ e_fw) hh_fw).const_mul (R₀ ^ 3)
  have hπ_weak_res : ∀ h : Spacetime3 → ℝ,
      MemLp h 3 (volume.restrict (parabolicCyl z₀ R₃)) →
      Tendsto (fun k ↦ ∫ z in parabolicCyl z₀ R₃, π (φ k) z * h z) atTop
        (𝓝 (∫ z in parabolicCyl z₀ R₃, π_lim z * h z)) := by
    intro h hh
    have hh_fw := memLp_of_quasiMeasurePreserving_smul e_fw ENNReal.ofReal_ne_top hmap_fw hQ₃_meas
      hQ_pre_fw hh
    have heq_P : ∀ P₀ : Spacetime3 → ℝ,
        (∫ z in parabolicCyl z₀ R₃, rescalePress R₀⁻¹ P₀ (translateSpacetime (-z₀) z) * h z) =
        R₀ ^ 3 * ∫ w in Q₀, P₀ w * (h ∘ e_fw) w := fun P₀ ↦ by
      rw [setIntegral_congr_fun hQ₃_meas fun z _ ↦ by rw [rescalePress_apply, ← he_pb_fn]]
      exact heq_int_sq P₀ h
    have hseq_eq : ∀ k, (∫ z in parabolicCyl z₀ R₃, π (φ k) z * h z) =
        R₀ ^ 3 * ∫ w in Q₀, π' (φ k) w * (h ∘ e_fw) w := fun k ↦ by
      rw [setIntegral_congr_fun hQ₃_meas fun z _ ↦ by rw [hπ_inv k z]]; exact heq_P (π' (φ k))
    simp_rw [hseq_eq, show (∫ z in parabolicCyl z₀ R₃, π_lim z * h z) =
        R₀ ^ 3 * ∫ w in Q₀, π'_lim w * (h ∘ e_fw) w from heq_P π'_lim]
    exact (hπ'_weak (h ∘ e_fw) hh_fw).const_mul (R₀ ^ 3)
  refine ⟨φ, u_lim, π_lim, hφ_mono, hsw_lim, hl3_res, hl98_res,
    ⟨G, G_lim, fun k ↦ ⟨?_, hG_meas_pb (hG'k k).2.1, hG_int_pb (hG'k k).2.2⟩,
      hgrad_pullback hG'lim_slice, hG_meas_pb hG'lim_m, hG_int_pb hG'lim_int, hG_weak_res⟩,
    hπ_weak_res⟩
  refine (hgrad_pullback (hG'k k).1).mono fun t hwg ↦ ?_
  have heq_uk : (fun x ↦ rescaleVel R₀⁻¹ (u' (φ k)) (translateSpacetime (-z₀) (x, t))) =
      fun x ↦ u (φ k) (x, t) := funext fun x ↦ (hu_inv k (x, t)).symm
  rwa [heq_uk] at hwg

/-- Subset specialization of local parabolic cylinder compactness: if $(u_k, \pi_k)$ are suitable
weak solutions on an ambient domain $\Omega \times (t_1, t_2)$ containing $Q(z_0, R_0)$ with
$C(u_k; z_0, R_0) + D(\pi_k; z_0, R_0) \le M$, then a subsequence converges on $Q(z_0, \frac{3}{4}
R_0)$ to a suitable weak solution $(u_{\lim}, \pi_{\lim})$ in all norms of
`extract_suitable_subseq_on_cyl`. -/
theorem extract_suitable_subseq_on_cyl_of_subset {Ω : Set Vec3} {t₁ t₂ : ℝ}
    {z₀ : Spacetime3} {R₀ M : ℝ} (hR₀ : 0 < R₀) (hM : 0 ≤ M)
    (hsub : parabolicCyl z₀ R₀ ⊆ Ω ×ˢ Ioo t₁ t₂)
    {u : ℕ → Spacetime3 → Vec3} {π : ℕ → Spacetime3 → ℝ}
    (hsw : ∀ k, IsSuitableWeakSolutionOn Ω t₁ t₂ (u k) (π k))
    (hbdd : ∀ k, scaledL3VelC (u k) z₀ R₀ + scaledPressureD (π k) z₀ R₀ ≤ M) :
    ∃ (φ : ℕ → ℕ) (u_lim : Spacetime3 → Vec3) (π_lim : Spacetime3 → ℝ),
      StrictMono φ ∧
      IsSuitableWeakSolutionOn (euclidBall z₀.1 (3 * R₀ / 4)) (z₀.2 - (3 * R₀ / 4) ^ 2) z₀.2
        u_lim π_lim ∧
      Tendsto (fun k ↦ ∫ z in parabolicCyl z₀ (3 * R₀ / 4), ‖u (φ k) z - u_lim z‖ ^ 3)
        atTop (𝓝 0) ∧
      (∀ ε : ℝ, 0 < ε → ∀ᶠ k in atTop, ∀ t ∈ Ioo (z₀.2 - (3 * R₀ / 4) ^ 2) z₀.2,
        IntegrableOn (fun x ↦ ‖u (φ k) (x, t) - u_lim (x, t)‖ ^ (9 / 8 : ℝ))
          (euclidBall z₀.1 (3 * R₀ / 4)) volume ∧
        (∫ x in euclidBall z₀.1 (3 * R₀ / 4), ‖u (φ k) (x, t) - u_lim (x, t)‖ ^ (9 / 8 : ℝ)) <
          ε) ∧
      (∃ (G : ℕ → Spacetime3 → VelGrad3) (G_lim : Spacetime3 → VelGrad3),
        (∀ k, (∀ᵐ t ∂volume.restrict (Ioo (z₀.2 - (3 * R₀ / 4) ^ 2) z₀.2),
          HasWeakVelGradOn (euclidBall z₀.1 (3 * R₀ / 4)) (fun x ↦ u (φ k) (x, t))
            (fun x ↦ G k (x, t))) ∧
          AEStronglyMeasurable (G k) (volume.restrict (parabolicCyl z₀ (3 * R₀ / 4))) ∧
          IntegrableOn (fun z ↦ velGradNormSq (G k z)) (parabolicCyl z₀ (3 * R₀ / 4)) volume) ∧
        (∀ᵐ t ∂volume.restrict (Ioo (z₀.2 - (3 * R₀ / 4) ^ 2) z₀.2),
          HasWeakVelGradOn (euclidBall z₀.1 (3 * R₀ / 4)) (fun x ↦ u_lim (x, t))
            (fun x ↦ G_lim (x, t))) ∧
        AEStronglyMeasurable G_lim (volume.restrict (parabolicCyl z₀ (3 * R₀ / 4))) ∧
        IntegrableOn (fun z ↦ velGradNormSq (G_lim z)) (parabolicCyl z₀ (3 * R₀ / 4)) volume ∧
        ∀ i j : Fin 3, ∀ h : Spacetime3 → ℝ,
          MemLp h 2 (volume.restrict (parabolicCyl z₀ (3 * R₀ / 4))) →
          Tendsto (fun k ↦ ∫ z in parabolicCyl z₀ (3 * R₀ / 4), G k z i j * h z) atTop
            (𝓝 (∫ z in parabolicCyl z₀ (3 * R₀ / 4), G_lim z i j * h z))) ∧
      (∀ h : Spacetime3 → ℝ, MemLp h 3 (volume.restrict (parabolicCyl z₀ (3 * R₀ / 4))) →
        Tendsto (fun k ↦ ∫ z in parabolicCyl z₀ (3 * R₀ / 4), π (φ k) z * h z) atTop
          (𝓝 (∫ z in parabolicCyl z₀ (3 * R₀ / 4), π_lim z * h z))) := by
  have hB_sub : euclidBall z₀.1 R₀ ⊆ Ω := fun x hx ↦
    (hsub (by
      rw [parabolicCyl_def, ← euclidBall_def]
      exact ⟨hx, by nlinarith [sq_pos_of_pos hR₀], by nlinarith [sq_pos_of_pos hR₀]⟩ :
        (x, z₀.2 - R₀ ^ 2 / 2) ∈ parabolicCyl z₀ R₀)).1
  have hI_sub : Ioo (z₀.2 - R₀ ^ 2) z₀.2 ⊆ Ioo t₁ t₂ := fun t ht ↦
    (hsub (by
      rw [parabolicCyl_def]
      exact ⟨mem_ball_self hR₀, ht⟩ : (z₀.1, t) ∈ parabolicCyl z₀ R₀)).2
  obtain ⟨ht1_le, ht2_le⟩ := (Ioo_subset_Ioo_iff (by nlinarith [sq_pos_of_pos hR₀])).mp hI_sub
  exact extract_suitable_subseq_on_cyl hR₀ hM
    (fun k ↦ (hsw k).mono (isOpen_euclidBall _ _) hB_sub
      (by nlinarith [sq_pos_of_pos hR₀]) ht1_le ht2_le)
    hbdd

/-! ### Unconditional invading-slab compactness theorems -/

/-- Pure-proof under standard Lean axioms of the Solonnikov / Escauriaza–Seregin–Šverák
invading-slab compactness
clause `ESSInvadingStokesCompactnessClause T u π` for sequences of locally suitable weak
solutions on invading slabs `ℝ³ × (-T k, 0)` (`T k → +∞`). -/
theorem ess_invading_stokes_compactness_proof (T : ℕ → ℝ) (u : ℕ → Spacetime3 → Vec3)
    (π : ℕ → Spacetime3 → ℝ) :
    ESSInvadingStokesCompactnessClause T u π := by
  refine essInvadingStokesCompactnessClause_iff.mpr fun _ hT_tend hsw hbdd ↦ ?_
  obtain ⟨L⟩ := exists_invading_diagonal_limits hT_tend hsw hbdd
  refine ⟨L.φ, L.v, L.π', L.φ_mono, L.isAncientSuitableWeakSolution hT_tend hsw hbdd,
    L.uniform_l98, ?_, ?_⟩
  · intro a ha ψ hψ_cd hψ_cs _
    exact L.tendsto_pressure_unitParabolicCyl ha hψ_cd hψ_cs
  · intro z₀ hz₀ a ha M _ hM_ev
    exact L.scaled_bound_transfer hT_tend hsw hbdd hz₀ ha hM_ev

/-- Unconditional strong-$L^3$ invading-slab extraction theorem: given $T_k > 0$ with $T_k \to
+\infty$ and locally suitable weak solutions $(u_k, \pi_k)$ on $\mathbb{R}^3 \times (-T_k, 0)$
whose scaled functionals $A + C + D + E$ are eventually bounded by $M \ge 0$ on every backward
parabolic cylinder $Q(z_0, a)$ ($z_0.2 \le 0$, $a > 0$), extracts a subsequence $(u_{\varphi(k)},
\pi_{\varphi(k)})$ and an ancient suitable weak solution $(v, \pi')$ preserving the $M$-bound on
all backward cylinders and converging to $v$ in $L^1(B_a)$ at $t = 0$, strongly in $L^3(Q_a)$, and
in coordinatewise cube integrals on $Q_a$ for every $a > 0$. -/
theorem extract_invading_ancient_with_strong_l3
    {T : ℕ → ℝ} {u : ℕ → Spacetime3 → Vec3} {π : ℕ → Spacetime3 → ℝ} {M : ℝ}
    (hT_pos : ∀ k, 0 < T k) (hT_top : Tendsto T atTop atTop) (hM : 0 ≤ M)
    (hsw : ∀ k, IsLocallySuitableWeakSolutionOnSlab (-T k) 0 (u k) (π k))
    (hbdd : ∀ z₀ : Spacetime3, z₀.2 ≤ 0 → ∀ a : ℝ, 0 < a → ∀ᶠ k in atTop,
      HasSliceL2BoundOn (u k) z₀ a ∧
        scaledEnergyA (u k) z₀ a + scaledL3VelC (u k) z₀ a +
          scaledPressureD (π k) z₀ a + scaledDirichletE (u k) z₀ a ≤ M) :
    ∃ (φ : ℕ → ℕ) (v : Spacetime3 → Vec3) (π' : Spacetime3 → ℝ),
      StrictMono φ ∧ IsAncientSuitableWeakSolution v π' ∧
      (∀ z₀ : Spacetime3, z₀.2 ≤ 0 → ∀ a : ℝ, 0 < a →
        HasSliceL2BoundOn v z₀ a ∧
          scaledEnergyA v z₀ a + scaledL3VelC v z₀ a +
            scaledPressureD π' z₀ a + scaledDirichletE v z₀ a ≤ M) ∧
      (∀ a : ℝ, 0 < a →
        Tendsto (fun k ↦ ∫ x in unitBall a, ‖u (φ k) (x, 0) - v (x, 0)‖) atTop (𝓝 0)) ∧
      (∀ a : ℝ, 0 < a →
        Tendsto (fun k ↦ ∫ z in unitParabolicCyl a, ‖u (φ k) z - v z‖ ^ 3) atTop (𝓝 0)) ∧
      (∀ a : ℝ, 0 < a → ∀ i : Fin 3,
        Tendsto (fun k ↦ ∫ z in unitParabolicCyl a, |u (φ k) z i| ^ 3) atTop
          (𝓝 (∫ z in unitParabolicCyl a, |v z i| ^ 3))) :=
  (essInvadingStokesCompactness_iff.mpr ess_invading_stokes_compactness_proof)
    |>.extract_with_strong_l3 hT_pos hT_top hM hsw hbdd

end IncompressibleNavierStokes

end
