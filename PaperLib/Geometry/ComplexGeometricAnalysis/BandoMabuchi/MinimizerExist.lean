/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.ComplexGeometricAnalysis.BandoMabuchi.AutCompactness
public import PaperLib.Geometry.ComplexGeometricAnalysis.BandoMabuchi.AubinVariation
public import PaperLib.Geometry.ComplexGeometricAnalysis.BandoMabuchi.CalabiThirdOrder
public import PaperLib.Geometry.ComplexGeometricAnalysis.BandoMabuchi.FlowPotential
public import PaperLib.Geometry.ComplexGeometricAnalysis.BandoMabuchi.RicciPotential
public import PaperLib.Geometry.ComplexGeometricAnalysis.BandoMabuchi.UniformC0

import PaperLib.Geometry.ComplexGeometricAnalysis.MabuchiEnergy.DelignePairing

/-!
# Existence of a Minimizer of Aubin's `J`-Functional on `Aut₀(M)` (Bando–Mabuchi Step A)

Proves Step A of the Bando–Mabuchi (1987) uniqueness theorem for Kähler–Einstein Fano metrics:
given two Kähler–Einstein forms `σ₁, σ₂` with `Ric(σᵢ) = σᵢ` on a compact connected Hausdorff
complex manifold `M` of complex dimension `n ≥ 1`, the Aubin functional
`g ↦ J_{σ₁}(0, -log((g^* σ₂)^n / σ₁^n))` attains its global minimum on the identity component
`Aut₀(M) = identityComponent E M`. At any minimizer `g₀ ∈ Aut₀(M)`, the potential
`φ₀ := -log((g₀^* σ₂)^n / σ₁^n)` is `L²(dV_{g₀^* σ₂})`-orthogonal to the first eigenspace
`kahlerEigenOneSpace (hσ₂.mpullback_diffeomorph g₀)`.

## Main results

- `TauCeti.BandoMabuchi.exists_minimizer_archimedeanAubinJ_identityComponent`:
  existence of a global minimizer `g₀ ∈ identityComponent E M` of
  `g ↦ σ₁.archimedeanAubinJ hn 0 (-logVolumeRatio hσ₁ (hσ₂.mpullback_diffeomorph g) hn)`.
- `TauCeti.BandoMabuchi.exists_mem_identityComponent_logVolumeRatio_ortho_eigenOne`:
  existence of `g₀ ∈ identityComponent E M` such that
  `φ₀ := -logVolumeRatio hσ₁ (hσ₂.mpullback_diffeomorph g₀) hn` satisfies
  `∫ φ₀ v dV_{g₀^* σ₂} = 0` for every `v ∈ kahlerEigenOneSpace (hσ₂.mpullback_diffeomorph g₀)`.
-/

@[expose] public section
noncomputable section

open Bundle Filter Function Manifold MeasureTheory Set Topology
open PaperLib.Geometry.Complex (IsKahlerEinstein IsKahlerEinstein.mpullback)
open PaperLib.Diffeomorph (identityComponent isPseudoholomorphic_ofComplexManifold)
open scoped ContDiff Manifold TauCeti.ComplexManifold

namespace TauCeti
namespace BandoMabuchi

section MinimizerExistence

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]

private theorem inner_mpullback_diffeomorph {σ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : σ.IsKahler E)
    (g : M ≃ₘ^∞⟮𝓘(ℂ, E), 𝓘(ℂ, E)⟯ M) (x : M) (v : TangentSpace 𝓘(ℝ, E) x) :
    (hσ.mpullback_diffeomorph g).toContMDiffRiemannianMetric.inner x v v =
      hσ.toContMDiffRiemannianMetric.inner (g x)
        (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) g x v) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) g x v) := by
  have hJ :=
    (isPseudoholomorphic_iff.mp (isPseudoholomorphic_ofComplexManifold g) x).mfderiv_apply_commute v
  rw [(hσ.mpullback_diffeomorph g).toContMDiffRiemannianMetric_inner,
    hσ.toContMDiffRiemannianMetric_inner, SmoothForm.eval₂_mpullback, hJ]

omit [FiniteDimensional ℂ E] in
private theorem mpullback_mul_diffeomorph (σ : SmoothTwoForm 𝓘(ℝ, E) M)
    (g₁ g₂ : M ≃ₘ^∞⟮𝓘(ℂ, E), 𝓘(ℂ, E)⟯ M) :
    SmoothForm.mpullback (g₁ * g₂) ((g₁ * g₂).isLocalDiffeomorph.restrictScalars ℝ).contMDiff σ =
      SmoothForm.mpullback g₂ (g₂.isLocalDiffeomorph.restrictScalars ℝ).contMDiff
        (SmoothForm.mpullback g₁ (g₁.isLocalDiffeomorph.restrictScalars ℝ).contMDiff σ) := by
  have hcoe : (⇑(g₁ * g₂) : M → M) = g₁ ∘ g₂ := Diffeomorph.coe_mul g₁ g₂
  have hd₁ := (g₁.isLocalDiffeomorph.restrictScalars ℝ).contMDiff.mdifferentiable (by simp)
  have hd₂ := (g₂.isLocalDiffeomorph.restrictScalars ℝ).contMDiff.mdifferentiable (by simp)
  apply SmoothBundleForm.ext_eval₂
  intro x u v
  simp only [SmoothForm.eval₂_mpullback, hcoe, Function.comp_apply,
    mfderiv_comp_apply x (hd₁ (g₂ x)) (hd₂ x)]

private theorem exists_add_const_of_perturbedForm_eq [CompactSpace M] [ConnectedSpace M] [T2Space M]
    {σ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : σ.IsKahler E) {n : ℕ} (hn : Module.finrank ℂ E = n)
    {φ ψ : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯}
    (hφ : φ ∈ σ.kahlerPotentials) (hψ : ψ ∈ σ.kahlerPotentials)
    (heq : σ.perturbedForm φ = σ.perturbedForm ψ) :
    ∃ c : ℝ, φ = ψ + ContMDiffMap.const c := by
  have hI : σ.archimedeanAubinI hn φ ψ = 0 := by
    rw [SmoothTwoForm.archimedeanAubinI_def, heq, sub_self, map_zero]
    have hz : integralTopForm (complexOrientationFin E M hn)
        (0 : SmoothForm 𝓘(ℝ, E) M ℝ (2 * n)).1 = 0 := by
      have : (0 : SmoothForm 𝓘(ℝ, E) M ℝ (2 * n)).1 =
          (0 : ℝ) • (0 : SmoothForm 𝓘(ℝ, E) M ℝ (2 * n)).1 := (zero_smul ℝ _).symm
      rw [this, integralTopForm_smul, zero_mul]
    rw [hz, mul_zero]
  obtain ⟨c, hc⟩ := eq_const_of_archimedeanAubinI_eq_zero hσ hn hφ hψ hI
  refine ⟨c, ?_⟩
  ext x
  change φ x = ψ x + c
  linarith [hc x]

private theorem volumeRatioFun_eq_exp_neg_one_mul [T2Space M]
    {σ τ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : σ.IsKahler E) (hτ : τ.IsKahler E)
    {n : ℕ} (hn : Module.finrank ℂ E = n)
    (hKEσ : IsKahlerEinstein hσ 1) (hKEτ : IsKahlerEinstein hτ 1) :
    let φ : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯ := -logVolumeRatio hσ hτ hn
    τ = σ.perturbedForm φ ∧
      φ ∈ σ.kahlerPotentials ∧
      (∀ x, volumeRatioFun σ (σ.perturbedForm φ) hn x = Real.exp (-1 * φ x)) := by
  intro φ
  obtain ⟨hτ_eq, hφ_mem, _⟩ :=
    exists_potential_mongeAmpere_of_isKahlerEinstein_one hσ hτ hn hKEσ hKEτ
  refine ⟨hτ_eq, hφ_mem, fun x ↦ ?_⟩
  rw [← hτ_eq]
  change volumeRatioFun σ τ hn x = Real.exp (-1 * -logVolumeRatio hσ hτ hn x)
  rw [logVolumeRatio_apply, show -1 * -Real.log (volumeRatioFun σ τ hn x) =
    Real.log (volumeRatioFun σ τ hn x) by ring, Real.exp_log (volumeRatioFun_pos hσ hτ hn x)]

/-- **Existence of a global minimizer of Aubin's `J`-functional on `Aut₀(M)`** (Bando–Mabuchi):
given two Kähler–Einstein(1) forms `σ₁, σ₂` on a compact connected Hausdorff complex manifold `M`
of complex dimension `n ≥ 1`, there exists `g₀ ∈ identityComponent E M` minimizing
`g ↦ σ₁.archimedeanAubinJ hn 0 (-logVolumeRatio hσ₁ (hσ₂.mpullback_diffeomorph g) hn)` over all
`g ∈ identityComponent E M`. -/
theorem exists_minimizer_archimedeanAubinJ_identityComponent
    [CompactSpace M] [ConnectedSpace M] [T2Space M]
    {σ₁ σ₂ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ₁ : σ₁.IsKahler E) (hσ₂ : σ₂.IsKahler E)
    {n : ℕ} (hn : Module.finrank ℂ E = n) (hn1 : 1 ≤ n)
    (hKE₁ : IsKahlerEinstein hσ₁ 1) (hKE₂ : IsKahlerEinstein hσ₂ 1) :
    ∃ g₀ : M ≃ₘ^∞⟮𝓘(ℂ, E), 𝓘(ℂ, E)⟯ M,
      g₀ ∈ identityComponent E M ∧
      ∀ g ∈ identityComponent E M,
        σ₁.archimedeanAubinJ hn 0 (-logVolumeRatio hσ₁ (hσ₂.mpullback_diffeomorph g₀) hn) ≤
          σ₁.archimedeanAubinJ hn 0 (-logVolumeRatio hσ₁ (hσ₂.mpullback_diffeomorph g) hn) := by
  let F : (M ≃ₘ^∞⟮𝓘(ℂ, E), 𝓘(ℂ, E)⟯ M) → ℝ := fun g ↦
    σ₁.archimedeanAubinJ hn 0 (-logVolumeRatio hσ₁ (hσ₂.mpullback_diffeomorph g) hn)
  have h0_mem : (0 : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯) ∈ σ₁.kahlerPotentials :=
    (hσ₁.isKahler_perturbedForm_iff 0).mp (by rwa [SmoothTwoForm.perturbedForm_zero])
  have hF_nn : ∀ g : M ≃ₘ^∞⟮𝓘(ℂ, E), 𝓘(ℂ, E)⟯ M, 0 ≤ F g := fun g ↦ by
    obtain ⟨_, hφ_mem, _⟩ :=
      volumeRatioFun_eq_exp_neg_one_mul hσ₁ (hσ₂.mpullback_diffeomorph g) hn hKE₁ (hKE₂.mpullback g)
    have hVSP := isArchimedeanVerticallySemipositive_kahlerPotentials hσ₁ hn
    have hI_nn := SmoothTwoForm.archimedeanAubinI_nonneg hσ₁.isClosed hσ₁.invariant hn hVSP
      h0_mem hφ_mem
    have hIJ := SmoothTwoForm.one_div_succ_mul_archimedeanAubinI_le_archimedeanAubinJ
      hσ₁.isClosed hσ₁.invariant hn hVSP h0_mem hφ_mem
    exact (mul_nonneg (by positivity) hI_nn).trans hIJ
  let S : Set ℝ := F '' (identityComponent E M : Set (M ≃ₘ^∞⟮𝓘(ℂ, E), 𝓘(ℂ, E)⟯ M))
  have hS_ne : S.Nonempty := ⟨F 1, 1, Subgroup.one_mem _, rfl⟩
  have hS_bdd : BddBelow S := ⟨0, by rintro _ ⟨g, _, rfl⟩; exact hF_nn g⟩
  set m := sInf S
  have hex_seq : ∀ k : ℕ, ∃ g : M ≃ₘ^∞⟮𝓘(ℂ, E), 𝓘(ℂ, E)⟯ M,
      g ∈ identityComponent E M ∧ F g < m + ((k : ℝ) + 1)⁻¹ := fun k ↦ by
    have hpos : (0 : ℝ) < ((k : ℝ) + 1)⁻¹ := by positivity
    obtain ⟨_, ⟨g, hg, rfl⟩, hlt⟩ := exists_lt_of_csInf_lt hS_ne (lt_add_of_pos_right m hpos)
    exact ⟨g, hg, hlt⟩
  choose g hg_mem hg_lt using hex_seq
  have hm_le : ∀ k : ℕ, m ≤ F (g k) := fun k ↦ csInf_le hS_bdd ⟨g k, hg_mem k, rfl⟩
  have hJ_le : ∀ k : ℕ, F (g k) ≤ m + 1 := fun k ↦ by
    have hinv_le : ((k : ℝ) + 1)⁻¹ ≤ 1 :=
      inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) k])
    linarith [hg_lt k]
  -- Uniform `C⁰` bound along the minimizing sequence at `t = 1`.
  obtain ⟨B₀, _, hC0⟩ := exists_uniform_c0_bound_of_continuity_mongeAmpere hσ₁ hn hn1 hKE₁ (m + 1)
  -- Uniform metric equivalence `c₁ g_{σ₁} ≤ g_{(g k)^* σ₂} ≤ C₂ g_{σ₁}` via Calabi / Chern–Lu.
  obtain ⟨c₁, C₂, _, hc₁, hC₂, _, hCalabi⟩ := exists_connDiffTauNormSq_bound hσ₁ hn hKE₁ B₀
  have hmet : ∀ (k : ℕ) (x : M) (v : TangentSpace 𝓘(ℝ, E) x),
      c₁ * hσ₁.toContMDiffRiemannianMetric.inner x v v ≤
        hσ₂.toContMDiffRiemannianMetric.inner (g k x) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (g k) x v)
          (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (g k) x v) ∧
      hσ₂.toContMDiffRiemannianMetric.inner (g k x) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (g k) x v)
          (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (g k) x v) ≤
        C₂ * hσ₁.toContMDiffRiemannianMetric.inner x v v := fun k x v ↦ by
    set hσk := hσ₂.mpullback_diffeomorph (g k)
    set φk := -logVolumeRatio hσ₁ hσk hn
    obtain ⟨hσk_eq, hφk_mem, hMAk⟩ :=
      volumeRatioFun_eq_exp_neg_one_mul hσ₁ hσk hn hKE₁ (hKE₂.mpullback (g k))
    have hτk : (σ₁.perturbedForm φk).IsKahler E := (hσ₁.isKahler_perturbedForm_iff φk).mpr hφk_mem
    have hφk_c0 : ∀ y, |φk y| ≤ B₀ := hC0 1 zero_lt_one le_rfl φk hτk hMAk (hJ_le k)
    have hbd := (hCalabi 1 zero_le_one le_rfl φk hτk hφk_c0 hMAk).1 x v
    have hinner_eq : hτk.toContMDiffRiemannianMetric.inner x v v =
        hσ₂.toContMDiffRiemannianMetric.inner (g k x) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (g k) x v)
          (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (g k) x v) := by
      rw [← inner_mpullback_diffeomorph hσ₂ (g k) x v,
        hτk.toContMDiffRiemannianMetric_inner, hσk.toContMDiffRiemannianMetric_inner, hσk_eq]
    rwa [hinner_eq] at hbd
  -- Subsequential compactness in `Aut₀(M)` and continuity of Aubin's `J`-functional.
  obtain ⟨ψ, g₀, hψ, hg₀_mem, hlim⟩ :=
    exists_subseq_mem_identityComponent_of_metric_bounds hσ₁ hσ₂ hc₁ hC₂ g hg_mem hmet
  have hF_tendsto : Tendsto (fun k ↦ F (g k)) atTop (𝓝 m) := by
    have hhi : Tendsto (fun k : ℕ ↦ m + ((k : ℝ) + 1)⁻¹) atTop (𝓝 m) := by
      simpa only [add_zero, one_div] using
        (tendsto_const_nhds (x := m)).add (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hhi hm_le
      fun k ↦ (hg_lt k).le
  have hFg₀_lim : Tendsto (fun k ↦ F (g (ψ k))) atTop (𝓝 (F g₀)) :=
    tendsto_archimedeanAubinJ_neg_logVolumeRatio_of_tendsto_diffeomorph hσ₁ hσ₂ hn hlim
  have hFg₀_eq : F g₀ = m := tendsto_nhds_unique hFg₀_lim (hF_tendsto.comp hψ.tendsto_atTop)
  refine ⟨g₀, hg₀_mem, fun h hh ↦ ?_⟩
  change F g₀ ≤ F h
  rw [hFg₀_eq]
  exact csInf_le hS_bdd ⟨h, hh, rfl⟩

/-- **Bando–Mabuchi Step A (orthogonality to the first eigenspace at a minimizer)**:
given two Kähler–Einstein(1) forms `σ₁, σ₂` on a compact connected Hausdorff complex manifold `M`
of complex dimension `n ≥ 1`, there exists `g₀ ∈ identityComponent E M` such that
`φ₀ := -logVolumeRatio hσ₁ (hσ₂.mpullback_diffeomorph g₀) hn` is `L²`-orthogonal to the first
eigenspace `kahlerEigenOneSpace (hσ₂.mpullback_diffeomorph g₀)`. -/
theorem exists_mem_identityComponent_logVolumeRatio_ortho_eigenOne
    [CompactSpace M] [ConnectedSpace M] [T2Space M]
    {σ₁ σ₂ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ₁ : σ₁.IsKahler E) (hσ₂ : σ₂.IsKahler E)
    {n : ℕ} (hn : Module.finrank ℂ E = n) (hn1 : 1 ≤ n)
    (hKE₁ : IsKahlerEinstein hσ₁ 1) (hKE₂ : IsKahlerEinstein hσ₂ 1) :
    ∃ g₀ : M ≃ₘ^∞⟮𝓘(ℂ, E), 𝓘(ℂ, E)⟯ M,
      g₀ ∈ identityComponent E M ∧
      let hσ₂' := hσ₂.mpullback_diffeomorph g₀
      let φ₀ := -logVolumeRatio hσ₁ hσ₂' hn
      ∀ v ∈ kahlerEigenOneSpace hσ₂',
        ∫ x : KahlerSpace hσ₂', φ₀ x.ofWithMetric * v x.ofWithMetric ∂kahlerVolume hσ₂' = 0 := by
  obtain ⟨g₀, hg₀_mem, hmin⟩ :=
    exists_minimizer_archimedeanAubinJ_identityComponent hσ₁ hσ₂ hn hn1 hKE₁ hKE₂
  refine ⟨g₀, hg₀_mem, ?_⟩
  intro hσ₂' φ₀ v hv
  have hKE₂' : IsKahlerEinstein hσ₂' 1 := hKE₂.mpullback g₀
  obtain ⟨hσ₂'_eq, _, _⟩ := volumeRatioFun_eq_exp_neg_one_mul hσ₁ hσ₂' hn hKE₁ hKE₂'
  have hlocMin : IsLocalMin
      (fun s ↦ σ₁.archimedeanAubinJ hn 0 (flowPotential hσ₂' hKE₂' φ₀ v hv s)) 0 := by
    refine Filter.Eventually.of_forall fun s ↦ ?_
    set Φs := halfGradFlow hσ₂' hKE₂' v hv s
    set φs := flowPotential hσ₂' hKE₂' φ₀ v hv s
    have hΦs_mem : Φs ∈ identityComponent E M :=
      halfGradFlow_mem_identityComponent hσ₂' hKE₂' v hv s
    have hgΦ_mem : g₀ * Φs ∈ identityComponent E M :=
      Subgroup.mul_mem _ hg₀_mem hΦs_mem
    set hσs := hσ₂.mpullback_diffeomorph (g₀ * Φs)
    set φ_gs := -logVolumeRatio hσ₁ hσs hn
    obtain ⟨hσs_eq, hφ_gs_mem, _⟩ :=
      volumeRatioFun_eq_exp_neg_one_mul hσ₁ hσs hn hKE₁ (hKE₂.mpullback (g₀ * Φs))
    have hpull_eq : σ₁.perturbedForm φs = σ₁.perturbedForm φ_gs := by
      rw [← hσs_eq, mpullback_mul_diffeomorph σ₂ g₀ Φs]
      exact (mpullback_halfGradFlow_eq_perturbedForm hσ₂' hKE₂' hσ₂'_eq v hv s).symm
    have hφs_mem : φs ∈ σ₁.kahlerPotentials :=
      (hσ₁.isKahler_perturbedForm_iff φs).mp
        (hpull_eq ▸ (hσ₁.isKahler_perturbedForm_iff φ_gs).mpr hφ_gs_mem)
    obtain ⟨c, hc⟩ := exists_add_const_of_perturbedForm_eq hσ₁ hn hφs_mem hφ_gs_mem hpull_eq
    have hJs : σ₁.archimedeanAubinJ hn 0 φs = σ₁.archimedeanAubinJ hn 0 φ_gs := by
      rw [hc, archimedeanAubinJ_zero_add_const hσ₁ hn φ_gs c]
    dsimp only
    rw [flowPotential_zero, hJs]
    exact hmin (g₀ * Φs) hgΦ_mem
  exact integral_mul_eq_zero_of_isLocalMin_flowPotential hσ₁ hσ₂' hn hKE₂' hσ₂'_eq hv hlocMin

end MinimizerExistence

end BandoMabuchi
end TauCeti
