module

public import PaperLib.Analysis.IncompressibleNavierStokesRegularity.Compactness.LimitSolution
public import PaperLib.Analysis.IncompressibleNavierStokesRegularity.ScaledEnergy

import PaperLib.Analysis.IncompressibleNavierStokesRegularity.Compactness.WeakCompact
import PaperLib.Analysis.Normed.Lp.WeakCompactness
import Mathlib.Topology.Sequences

/-!
# Final Assembly of the Invading-Slab Compactness Theorem

Completes the pure-proof under standard Lean axioms of
`IncompressibleNavierStokes.ess_invading_stokes_compactness` from
the diagonal extraction bundle `L : InvadingLimits T u π` (`Compactness.Diagonal`) and the ancient
suitable weak solution verification (`Compactness.LimitSolution`):

* Distributional weak convergence of the pressures $\pi_{\varphi(k)} \rightharpoonup \pi'$ against
  smooth compactly supported scalar test functions on every unit parabolic cylinder $Q_a$.
* Eventual preservation of any uniform local scaled bound
  $A + C + D + E \le M$ on every backward parabolic cylinder $Q(z_0, a)$ ($z_0.2 \le 0$, $a > 0$),
  combining strong $L^3$ convergence for $C$, sequential compactness on $[0, M]^3$ for $(A, D, E)$,
  Fatou lower semicontinuity for $A$, weak-$L^{3/2}$ lower semicontinuity for $D$, and weak-$L^2$
  lower semicontinuity for $E$.
* Top-level proof `ess_invading_stokes_compactness_proved` matching the exact signature of
  `ESSInvadingStokesCompactnessClause T u π`.

## Main declarations
* `IncompressibleNavierStokes.InvadingLimits.tendsto_pressure_unitParabolicCyl`
* `IncompressibleNavierStokes.InvadingLimits.scaled_bound_transfer`
* `IncompressibleNavierStokes.ess_invading_stokes_compactness_proved`
-/

@[expose] public section

noncomputable section

namespace IncompressibleNavierStokes

open Filter MeasureTheory Metric Set Topology
open scoped ContDiff

variable {T : ℕ → ℝ} {u : ℕ → Spacetime3 → Vec3} {π : ℕ → Spacetime3 → ℝ}

private lemma exists_subseq_tendsto_Icc_triple {M : ℝ} {f₁ f₂ f₃ : ℕ → ℝ}
    (hf₁ : ∀ k, f₁ k ∈ Icc 0 M) (hf₂ : ∀ k, f₂ k ∈ Icc 0 M) (hf₃ : ∀ k, f₃ k ∈ Icc 0 M) :
    ∃ (α δ η : ℝ) (σ : ℕ → ℕ),
      α ∈ Icc 0 M ∧ δ ∈ Icc 0 M ∧ η ∈ Icc 0 M ∧ StrictMono σ ∧
      Tendsto (fun k ↦ f₁ (σ k)) atTop (𝓝 α) ∧
      Tendsto (fun k ↦ f₂ (σ k)) atTop (𝓝 δ) ∧
      Tendsto (fun k ↦ f₃ (σ k)) atTop (𝓝 η) := by
  obtain ⟨α, hα, ρ₁, hρ₁, ht₁⟩ := isCompact_Icc.isSeqCompact hf₁
  obtain ⟨δ, hδ, ρ₂, hρ₂, ht₂⟩ := isCompact_Icc.isSeqCompact (fun k ↦ hf₂ (ρ₁ k))
  obtain ⟨η, hη, ρ₃, hρ₃, ht₃⟩ := isCompact_Icc.isSeqCompact (fun k ↦ hf₃ (ρ₁ (ρ₂ k)))
  exact ⟨α, δ, η, ρ₁ ∘ ρ₂ ∘ ρ₃, hα, hδ, hη, hρ₁.comp (hρ₂.comp hρ₃),
    ht₁.comp (hρ₂.comp hρ₃).tendsto_atTop, ht₂.comp hρ₃.tendsto_atTop, ht₃⟩

private lemma parabolicCyl_subset_cover {z₀ : Spacetime3} (hz₀ : z₀.2 ≤ 0) {a : ℝ} :
    euclidBall z₀.1 a ⊆ unitBall (‖z₀.1‖ + a + 1) ∧
    Ioo (z₀.2 - a ^ 2) z₀.2 ⊆ Ioo (-(-z₀.2 + a ^ 2 + 1)) 0 ∧
    parabolicCyl z₀ a ⊆ unitBall (‖z₀.1‖ + a + 1) ×ˢ Ioo (-(-z₀.2 + a ^ 2 + 1)) 0 := by
  have hB : euclidBall z₀.1 a ⊆ unitBall (‖z₀.1‖ + a + 1) := by
    intro x hx
    rw [mem_unitBall_iff]
    rw [mem_euclidBall_iff, dist_eq_norm] at hx
    have htri : ‖x‖ ≤ ‖x - z₀.1‖ + ‖z₀.1‖ := by
      simpa [sub_add_cancel] using norm_add_le (x - z₀.1) z₀.1
    linarith
  have hI : Ioo (z₀.2 - a ^ 2) z₀.2 ⊆ Ioo (-(-z₀.2 + a ^ 2 + 1)) 0 :=
    fun t ht ↦ ⟨by linarith [ht.1], lt_of_lt_of_le ht.2 hz₀⟩
  refine ⟨hB, hI, ?_⟩
  rw [parabolicCyl_def, ← euclidBall_def]
  exact prod_mono hB hI

/-- Weak distributional pressure convergence on every unit parabolic cylinder $Q_a$ against smooth
compactly supported scalar test functions. -/
theorem InvadingLimits.tendsto_pressure_unitParabolicCyl (L : InvadingLimits T u π)
    {a : ℝ} (ha : 0 < a) {ψ : Spacetime3 → ℝ}
    (hψ_cd : ContDiff ℝ ∞ ψ) (hψ_cs : HasCompactSupport ψ) :
    Tendsto (fun k ↦ ∫ z in unitParabolicCyl a, π (L.φ k) z * ψ z) atTop
      (𝓝 (∫ z in unitParabolicCyl a, L.π' z * ψ z)) := by
  have hQ_eq : unitParabolicCyl a = unitBall a ×ˢ Ioo (-(a ^ 2)) 0 := by
    rw [unitParabolicCyl_def, parabolicCyl_def, unitBall_def, euclidBall_def]; simp
  rw [hQ_eq]
  have hQ_fin : volume (unitBall a ×ˢ Ioo (-(a ^ 2)) 0) < ⊤ := volume_cyl_lt_top a (a ^ 2)
  have _ : IsFiniteMeasure (volume.restrict (unitBall a ×ˢ Ioo (-(a ^ 2)) 0)) :=
    ⟨by rwa [Measure.restrict_apply_univ]⟩
  obtain ⟨B, hB⟩ := hψ_cs.exists_bound_of_continuous hψ_cd.continuous
  have hψ_lp : MemLp ψ 3 (volume.restrict (unitBall a ×ˢ Ioo (-(a ^ 2)) 0)) :=
    (memLp_top_of_bound hψ_cd.continuous.aestronglyMeasurable (max B 0)
      (Eventually.of_forall fun z ↦ (hB z).trans (le_max_left _ _))).mono_exponent le_top
  exact L.π_weak a ha (a ^ 2) (sq_pos_of_pos ha) ψ hψ_lp

/-- Preservation of any eventual local scaled functional bound
$A + C + D + E \le M$ on a backward parabolic cylinder $Q(z_0, a)$ ($z_0.2 \le 0$, $a > 0$). -/
theorem InvadingLimits.scaled_bound_transfer (L : InvadingLimits T u π)
    (hT_tend : Tendsto T atTop atTop)
    (hsw : ∀ k, IsLocallySuitableWeakSolutionOnSlab (-T k) 0 (u k) (π k))
    (hbdd : ∀ z₀ : Spacetime3, z₀.2 ≤ 0 → ∀ a : ℝ, 0 < a → ∃ M : ℝ, 0 ≤ M ∧
      ∀ᶠ k in atTop, HasSliceL2BoundOn (u k) z₀ a ∧ scaledEnergyA (u k) z₀ a +
        scaledL3VelC (u k) z₀ a + scaledPressureD (π k) z₀ a + scaledDirichletE (u k) z₀ a ≤ M)
    {z₀ : Spacetime3} (hz₀ : z₀.2 ≤ 0) {a M : ℝ} (ha : 0 < a)
    (hM_ev : ∀ᶠ k in atTop, HasSliceL2BoundOn (u (L.φ k)) z₀ a ∧
      scaledEnergyA (u (L.φ k)) z₀ a + scaledL3VelC (u (L.φ k)) z₀ a +
        scaledPressureD (π (L.φ k)) z₀ a + scaledDirichletE (u (L.φ k)) z₀ a ≤ M) :
    HasSliceL2BoundOn L.v z₀ a ∧ scaledEnergyA L.v z₀ a + scaledL3VelC L.v z₀ a +
      scaledPressureD L.π' z₀ a + scaledDirichletE L.v z₀ a ≤ M := by
  let E : Set Spacetime3 := parabolicCyl z₀ a
  let R : ℝ := ‖z₀.1‖ + a + 1
  let S : ℝ := -z₀.2 + a ^ 2 + 1
  have hR : 0 < R := by have := norm_nonneg z₀.1; linarith
  have hS : 0 < S := by nlinarith [sq_pos_of_pos ha]
  let Q : Set Spacetime3 := unitBall R ×ˢ Ioo (-S) 0
  obtain ⟨hB_sub, hI_sub, hE_sub⟩ := parabolicCyl_subset_cover (a := a) hz₀
  have hE_meas : MeasurableSet E := measurableSet_parabolicCyl z₀ a
  have hrestrict : (volume.restrict Q).restrict E = volume.restrict E := by
    rw [Measure.restrict_restrict hE_meas, inter_eq_left.mpr hE_sub]
  have hT_sub : Tendsto (fun k ↦ T (L.φ k)) atTop atTop := hT_tend.comp L.φ_mono.tendsto_atTop
  obtain ⟨K₀, hK₀⟩ := eventually_atTop.mp ((hT_sub.eventually_gt_atTop (S + 1)).and hM_ev)
  have hA_mem : ∀ k, scaledEnergyA (u (L.φ (k + K₀))) z₀ a ∈ Icc 0 M := fun k ↦ by
    have hk := (hK₀ (k + K₀) (by omega)).2.2
    have hC := essScaledC_nonneg (u (L.φ (k + K₀))) z₀ a
    have hD := essScaledD_nonneg (π (L.φ (k + K₀))) z₀ a
    have hE := essScaledE_nonneg (u (L.φ (k + K₀))) z₀ ha.le
    exact ⟨scaledEnergyA_nonneg _ z₀ ha.le, by linarith⟩
  have hD_mem : ∀ k, scaledPressureD (π (L.φ (k + K₀))) z₀ a ∈ Icc 0 M := fun k ↦ by
    have hk := (hK₀ (k + K₀) (by omega)).2.2
    have hA := scaledEnergyA_nonneg (u (L.φ (k + K₀))) z₀ ha.le
    have hC := essScaledC_nonneg (u (L.φ (k + K₀))) z₀ a
    have hE := essScaledE_nonneg (u (L.φ (k + K₀))) z₀ ha.le
    exact ⟨essScaledD_nonneg _ z₀ a, by linarith⟩
  have hE_mem : ∀ k, scaledDirichletE (u (L.φ (k + K₀))) z₀ a ∈ Icc 0 M := fun k ↦ by
    have hk := (hK₀ (k + K₀) (by omega)).2.2
    have hA := scaledEnergyA_nonneg (u (L.φ (k + K₀))) z₀ ha.le
    have hC := essScaledC_nonneg (u (L.φ (k + K₀))) z₀ a
    have hD := essScaledD_nonneg (π (L.φ (k + K₀))) z₀ a
    exact ⟨essScaledE_nonneg _ z₀ ha.le, by linarith⟩
  obtain ⟨α, δ, η, σ, hα, hδ, hη, hσ_mono, htA, htD, htE⟩ :=
    exists_subseq_tendsto_Icc_triple hA_mem hD_mem hE_mem
  let ρ : ℕ → ℕ := fun k ↦ σ k + K₀
  have hρ_mono : StrictMono ρ := hσ_mono.add_const K₀
  have hρ_ge : ∀ k, K₀ ≤ ρ k := fun k ↦ by dsimp only [ρ]; omega
  obtain ⟨_, _, _, _, _, htC_int⟩ := L.strong_l3_parabolicCyl hT_tend hsw hbdd hz₀ ha
  have htC : Tendsto (fun k ↦ scaledL3VelC (u (L.φ (ρ k))) z₀ a) atTop
      (𝓝 (scaledL3VelC L.v z₀ a)) := by
    have h := (htC_int.comp hρ_mono.tendsto_atTop).const_mul (a ^ 2)⁻¹
    simpa only [Function.comp_apply, scaledL3VelC_apply] using h
  have hsum_le : α + scaledL3VelC L.v z₀ a + δ + η ≤ M :=
    le_of_tendsto (((htA.add htC).add htD).add htE)
      (Eventually.of_forall fun k ↦ (hK₀ (ρ k) (hρ_ge k)).2.2)
  have hA_eps : ∀ ε : ℝ, 0 < ε →
      HasSliceL2BoundOn L.v z₀ a ∧ scaledEnergyA L.v z₀ a ≤ α + ε := by
    intro ε hε
    have hev_A : ∀ᶠ k in atTop, HasSliceL2BoundOn (u (L.φ (ρ k))) z₀ a ∧
        scaledEnergyA (u (L.φ (ρ k))) z₀ a ≤ α + ε :=
      (htA.eventually (gt_mem_nhds (lt_add_of_pos_right α hε))).mono fun k hk ↦
        ⟨(hK₀ (ρ k) (hρ_ge k)).2.1, hk.le⟩
    exact L.hasSliceL2BoundOn_and_scaledEnergyA_le hz₀ ha (by linarith [hα.1]) hρ_mono hev_A
  have hslice_v : HasSliceL2BoundOn L.v z₀ a := (hA_eps 1 zero_lt_one).1
  have hA_le : scaledEnergyA L.v z₀ a ≤ α :=
    le_of_forall_pos_le_add fun ε hε ↦ (hA_eps ε hε).2
  have hD_le : scaledPressureD L.π' z₀ a ≤ δ := by
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    have hQ_sub_k : ∀ k, Q ⊆ unitBall R ×ˢ Ioo (-T (L.φ (ρ k))) 0 := fun k ↦
      prod_mono Subset.rfl (Ioo_subset_Ioo_left (by linarith [(hK₀ (ρ k) (hρ_ge k)).1]))
    have hπm : ∀ k, AEStronglyMeasurable (π (L.φ (ρ k))) (volume.restrict Q) := fun k ↦
      (isSuitableWeakSolutionOn_iff.mp
        ((isLocallySuitableWeakSolutionOnSlab_iff.mp
          (hsw (L.φ (ρ k)))).2 R hR)).2.2.2.1.mono_measure
        (Measure.restrict_mono (hQ_sub_k k) le_rfl)
    have hπint : ∀ k, Integrable (fun z ↦ |π (L.φ (ρ k)) z| ^ (3 / 2 : ℝ)) (volume.restrict Q) :=
      fun k ↦ (isSuitableWeakSolutionOn_iff.mp
        ((isLocallySuitableWeakSolutionOnSlab_iff.mp
          (hsw (L.φ (ρ k)))).2 R hR)).2.2.2.2.1.mono_set (hQ_sub_k k)
    have hweak_π : ∀ h : Spacetime3 → ℝ, MemLp h 3 (volume.restrict Q) →
        Tendsto (fun k ↦ ∫ z in Q, π (L.φ (ρ k)) z * h z) atTop
          (𝓝 (∫ z in Q, L.π' z * h z)) :=
      fun h hh ↦ (L.π_weak R hR S hS h hh).comp hρ_mono.tendsto_atTop
    have hle_ev : ∀ᶠ k in atTop,
        ∫ z in E, |π (L.φ (ρ k)) z| ^ (3 / 2 : ℝ) ∂(volume.restrict Q) ≤ a ^ 2 * (δ + ε) := by
      refine (htD.eventually (gt_mem_nhds (lt_add_of_pos_right δ hε))).mono fun k hk ↦ ?_
      rw [hrestrict]
      rw [scaledPressureD_apply] at hk
      exact (inv_mul_le_iff₀ (sq_pos_of_pos ha)).mp hk.le
    have hpq : Real.HolderConjugate (3 / 2 : ℝ) 3 :=
      Real.holderConjugate_iff.mpr ⟨by norm_num, by norm_num⟩
    have h3 : (ENNReal.ofReal (3 : ℝ)) = 3 := by norm_num
    have hlsc := PaperLib.Analysis.Normed.Lp.weak_lp_setIntegral_lsc hpq hE_meas
      hπm hπint (L.π'_meas R hR S hS) (L.π'_int R hR S hS)
      (fun h hh ↦ hweak_π h (h3 ▸ hh)) hle_ev
    rw [hrestrict] at hlsc
    rw [scaledPressureD_apply]
    exact (inv_mul_le_iff₀ (sq_pos_of_pos ha)).mpr hlsc
  have hE_le : scaledDirichletE L.v z₀ a ≤ η := by
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    have hQ_sub_k : ∀ k, Q ⊆ unitBall R ×ˢ Ioo (-T (L.φ (ρ k))) 0 := fun k ↦
      prod_mono Subset.rfl (Ioo_subset_Ioo_left (by linarith [(hK₀ (ρ k) (hρ_ge k)).1]))
    have hGm : ∀ k, AEStronglyMeasurable (L.G (L.φ (ρ k))) (volume.restrict Q) := fun k ↦
      (L.global_G (L.φ (ρ k)) R hR).2.1.mono_measure (Measure.restrict_mono (hQ_sub_k k) le_rfl)
    have hGint : ∀ k, Integrable (fun z ↦ velGradNormSq (L.G (L.φ (ρ k)) z))
        (volume.restrict Q) := fun k ↦
      (L.global_G (L.φ (ρ k)) R hR).2.2.1.mono_set (hQ_sub_k k)
    have hweak_G : ∀ i j : Fin 3, ∀ h : Spacetime3 → ℝ, MemLp h 2 (volume.restrict Q) →
        Tendsto (fun k ↦ ∫ z in Q, L.G (L.φ (ρ k)) z i j * h z) atTop
          (𝓝 (∫ z in Q, L.H z i j * h z)) :=
      fun i j h hh ↦ (L.G_weak R hR S hS i j h hh).comp hρ_mono.tendsto_atTop
    have hE_eq_k : ∀ k, scaledDirichletE (u (L.φ (ρ k))) z₀ a =
        a⁻¹ * ∫ z in E, velGradNormSq (L.G (L.φ (ρ k)) z) := fun k ↦ by
      have hI_k : Ioo (z₀.2 - a ^ 2) z₀.2 ⊆ Ioo (-T (L.φ (ρ k))) 0 :=
        hI_sub.trans (Ioo_subset_Ioo_left (by linarith [(hK₀ (ρ k) (hρ_ge k)).1]))
      obtain ⟨_, _, hgk_ae⟩ := (L.global_G (L.φ (ρ k)) R hR).1
      have hw_k : ∀ᵐ t ∂volume.restrict (Ioo (z₀.2 - a ^ 2) z₀.2),
          HasWeakVelGradOn (euclidBall z₀.1 a)
            (fun x ↦ u (L.φ (ρ k)) (x, t)) (fun x ↦ L.G (L.φ (ρ k)) (x, t)) :=
        (ae_restrict_of_ae_restrict_of_subset hI_k hgk_ae).mono
          fun _ ht ↦ ht.2.2.mono hB_sub
      exact scaledDirichletE_eq_of_hasWeakVelGradOn
        ((L.global_G (L.φ (ρ k)) R hR).2.2.1.mono_set (hE_sub.trans (hQ_sub_k k))) hw_k
    have hE_eq_v : scaledDirichletE L.v z₀ a = a⁻¹ * ∫ z in E, velGradNormSq (L.H z) := by
      have hw_v : ∀ᵐ t ∂volume.restrict (Ioo (z₀.2 - a ^ 2) z₀.2),
          HasWeakVelGradOn (euclidBall z₀.1 a) (fun x ↦ L.v (x, t)) (fun x ↦ L.H (x, t)) :=
        (ae_restrict_of_ae_restrict_of_subset hI_sub
          (L.ae_hasWeakVelGradOn_limit hT_tend hsw hR hS)).mono fun _ ht ↦ ht.mono hB_sub
      exact scaledDirichletE_eq_of_hasWeakVelGradOn ((L.H_int R hR S hS).mono_set hE_sub) hw_v
    have hle_ev : ∀ᶠ k in atTop,
        ∫ z in E, velGradNormSq (L.G (L.φ (ρ k)) z) ∂(volume.restrict Q) ≤ a * (η + ε) := by
      refine (htE.eventually (gt_mem_nhds (lt_add_of_pos_right η hε))).mono fun k hk ↦ ?_
      rw [hrestrict]
      rw [hE_eq_k k] at hk
      exact (inv_mul_le_iff₀ ha).mp hk.le
    have hlsc :=
      PaperLib.Analysis.IncompressibleNavierStokesRegularity.velGradNormSq_setIntegral_lsc
        hE_meas hGm hGint (L.H_meas R hR S hS) (L.H_int R hR S hS) hweak_G hle_ev
    rw [hrestrict] at hlsc
    rw [hE_eq_v]
    exact (inv_mul_le_iff₀ ha).mpr hlsc
  exact ⟨hslice_v, by linarith⟩

/-- Pure-proof under standard Lean axioms of the Solonnikov / Escauriaza–Seregin–Šverák
invading-slab compactness
theorem (`ESSInvadingStokesCompactnessClause`). -/
theorem ess_invading_stokes_compactness_proved (T : ℕ → ℝ) (u : ℕ → Spacetime3 → Vec3)
    (π : ℕ → Spacetime3 → ℝ) :
    ESSInvadingStokesCompactnessClause T u π := by
  intro _hT_pos hT_tend hsw hbdd
  obtain ⟨L⟩ := exists_invading_diagonal_limits hT_tend hsw hbdd
  refine ⟨L.φ, L.v, L.π', L.φ_mono, L.isAncientSuitableWeakSolution hT_tend hsw hbdd,
    L.uniform_l98, ?_, ?_⟩
  · intro a ha ψ hψ_cd hψ_cs _hψ_sub
    exact L.tendsto_pressure_unitParabolicCyl ha hψ_cd hψ_cs
  · intro z₀ hz₀ a ha M _hM hM_ev
    exact L.scaled_bound_transfer hT_tend hsw hbdd hz₀ ha hM_ev

end IncompressibleNavierStokes

end
