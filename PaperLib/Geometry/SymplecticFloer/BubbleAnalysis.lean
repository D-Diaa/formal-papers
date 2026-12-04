/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.SymplecticFloer.PlaneBubble
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# Connected bubble extraction at a concentration point

Building on `PaperLib.Geometry.SymplecticFloer.PlaneBubble`, this module proves
`DarbouxAtlas.exists_connected_bubble_at_zero`: whenever a sequence of smooth `J`-holomorphic
curves on a disc `ball 0 R ⊆ ℂ` has uniformly bounded energy, converges in compact-open and
`L¹_loc` topologies on `ball 0 R \ {0}` to a smooth limit `u_inf`, and concentrates at least
`δ_M` of energy at `0`, there exists a nonconstant smooth `J`-holomorphic sphere `v : S² → M`
whose image contains `u_inf 0`.

## References

* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, 2nd ed., AMS
  Colloquium Publications **52**, 2012, Section 4.6–4.7.
-/

public section

noncomputable section

open Complex Filter MeasureTheory Metric Set Topology
open scoped ContDiff EuclideanSpace Manifold Real RealInnerProductSpace

namespace TauCeti

local notation "S²" => Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1

section BubbleExtraction

variable {E' H' M : Type*}
  [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  [TopologicalSpace M] [ChartedSpace H' M] [IsManifold I' ∞ M] [T2Space M]
  {σ : SmoothTwoForm I' M} {J : SmoothAlmostComplexStructure I' M}

omit [T2Space M] in
/-- **Step 1–3 of connected bubble extraction.**
Extracts the exact concentrating energy mass `m ≥ δ_M`, a Darboux chart `i₀` containing
`u_inf '' closedBall 0 (2 * ε₀)`, a subsequence `ψ₁`, and minimal-energy balls `(c k, lam k)`
shrinking to `(0, 0)` with neck energy strictly below `η = min (δ_M / 4) (δ_neck / 4)`. -/
private theorem exists_concentrating_mass_and_scale
    (A : DarbouxAtlas σ J) (htame : σ.Tames J)
    {δ_M δ_neck R E : ℝ} (hδ_M : 0 < δ_M) (hδ_neck : 0 < δ_neck) (hR : 0 < R)
    {u : ℕ → ℂ → M} {u_inf : ℂ → M}
    (hu_sm : ∀ k, ContMDiffOn 𝓘(ℝ, ℂ) I' ∞ (u k) (ball (0 : ℂ) R))
    (hu_hol : ∀ k, ∀ z ∈ ball (0 : ℂ) R,
      IsPseudoholomorphicAt complexAlmostComplexStructure J (u k) z)
    (hu_int : ∀ k, IntegrableOn (complexAreaDensity σ (u k)) (ball (0 : ℂ) R))
    (hE_bd : ∀ k, ∫ z in ball (0 : ℂ) R, complexAreaDensity σ (u k) z ≤ E)
    (hu_inf_sm : ContMDiffOn 𝓘(ℝ, ℂ) I' ∞ u_inf (ball (0 : ℂ) R))
    (hu_inf_hol : ∀ z ∈ ball (0 : ℂ) R,
      IsPseudoholomorphicAt complexAlmostComplexStructure J u_inf z)
    (hL1 : ∀ K, IsCompact K → K ⊆ ball (0 : ℂ) R \ {0} →
      Tendsto (fun k ↦ ∫ z in K, |complexAreaDensity σ (u k) z - complexAreaDensity σ u_inf z|)
        atTop (𝓝 0))
    (hconc : ∀ ε > 0, ∀ᶠ k in atTop,
      δ_M ≤ ∫ z in ball (0 : ℂ) ε ∩ ball (0 : ℂ) R, complexAreaDensity σ (u k) z) :
    let η : ℝ := min (δ_M / 4) (δ_neck / 4)
    ∃ (m : ℝ) (i₀ : Fin A.N) (ε₀ : ℝ) (ψ₁ : ℕ → ℕ) (c : ℕ → ℂ) (lam : ℕ → ℝ),
      δ_M ≤ m ∧ 0 < ε₀ ∧ 4 * ε₀ < R / 2 ∧ StrictMono ψ₁ ∧
      (∀ w ∈ closedBall (0 : ℂ) (2 * ε₀),
        u_inf w ∈ (A.ψ i₀).source ∧ ‖A.ψ i₀ (u_inf w)‖ < A.r i₀) ∧
      (∀ r, 0 < r → r < R / 2 →
        Tendsto (fun k ↦ ∫ z in ball (0 : ℂ) r, complexAreaDensity σ (u (ψ₁ k)) z) atTop
          (𝓝 (m + ∫ z in ball (0 : ℂ) r, complexAreaDensity σ u_inf z))) ∧
      (∀ k, c k ∈ closedBall (0 : ℂ) (ε₀ / 2)) ∧
      (∀ k, 0 < lam k) ∧ (∀ k, lam k < ε₀ / 2) ∧
      (∀ k, m - η / 2 ≤ ∫ z in ball (c k) (lam k), complexAreaDensity σ (u (ψ₁ k)) z) ∧
      (∀ k, ∀ c' ∈ closedBall (0 : ℂ) (ε₀ / 2),
        ∫ z in ball c' (lam k / 2), complexAreaDensity σ (u (ψ₁ k)) z < m - η / 2) ∧
      Tendsto c atTop (𝓝 (0 : ℂ)) ∧ Tendsto lam atTop (𝓝 0) ∧
      (∀ k, ∫ z in ball (c k) (2 * ε₀) \ ball (c k) (lam k),
        complexAreaDensity σ (u (ψ₁ k)) z < η) := by
  intro η
  have hnn_u : ∀ k, ∀ z ∈ ball (0 : ℂ) R, 0 ≤ complexAreaDensity σ (u k) z := fun k z hz ↦
    complexAreaDensity_nonneg_of_isPseudoholomorphicAt htame (hu_hol k z hz)
  have hnn_inf : ∀ z ∈ ball (0 : ℂ) R, 0 ≤ complexAreaDensity σ u_inf z := fun z hz ↦
    complexAreaDensity_nonneg_of_isPseudoholomorphicAt htame (hu_inf_hol z hz)
  -- Step 1: Extract concentrating energy `m ≥ δ_M` at `0` via Bolzano–Weierstrass.
  have hhalf_sub : ball (0 : ℂ) (R / 2) ⊆ ball (0 : ℂ) R := ball_subset_ball (by linarith)
  have hhalf_mem : ∀ k, ∫ z in ball (0 : ℂ) (R / 2), complexAreaDensity σ (u k) z ∈ Icc 0 E :=
    fun k ↦ ⟨setIntegral_nonneg measurableSet_ball fun z hz ↦ hnn_u k z (hhalf_sub hz),
      (setIntegral_mono_set (hu_int k)
        (ae_restrict_of_forall_mem measurableSet_ball (hnn_u k))
        hhalf_sub.eventuallySubset).trans (hE_bd k)⟩
  obtain ⟨L₀, _, ψ₀, hψ₀_mono, hL₀_lim⟩ := isCompact_Icc.tendsto_subseq hhalf_mem
  have hinf_int_half : IntegrableOn (complexAreaDensity σ u_inf) (ball (0 : ℂ) (R / 2)) :=
    (((continuousOn_complexAreaDensity isOpen_ball hu_inf_sm).mono
      (closedBall_subset_ball (by linarith : R / 2 < R))).integrableOn_compact
      (isCompact_closedBall _ _)).mono_set ball_subset_closedBall
  let m : ℝ := L₀ - ∫ z in ball (0 : ℂ) (R / 2), complexAreaDensity σ u_inf z
  have hball_lim : ∀ r, 0 < r → r < R / 2 →
      Tendsto (fun k ↦ ∫ z in ball (0 : ℂ) r, complexAreaDensity σ (u (ψ₀ k)) z) atTop
        (𝓝 (m + ∫ z in ball (0 : ℂ) r, complexAreaDensity σ u_inf z)) := by
    intro r hr hrR
    let S_ann := ball (0 : ℂ) (R / 2) \ ball (0 : ℂ) r
    let K_ann := closedBall (0 : ℂ) (R / 2) \ ball (0 : ℂ) r
    have hK_comp : IsCompact K_ann :=
      (isCompact_closedBall (0 : ℂ) (R / 2)).diff isOpen_ball
    have hK_sub : K_ann ⊆ ball (0 : ℂ) R \ {0} := fun z hz ↦
      ⟨closedBall_subset_ball (by linarith) hz.1, fun h0 ↦ by
        rw [mem_singleton_iff] at h0; subst h0
        exact hz.2 (mem_ball_self hr)⟩
    have hSK : S_ann ⊆ K_ann := sdiff_subset_sdiff_left ball_subset_closedBall
    have hlim_ann : Tendsto (fun k ↦ ∫ z in S_ann, complexAreaDensity σ (u (ψ₀ k)) z) atTop
        (𝓝 (∫ z in S_ann, complexAreaDensity σ u_inf z)) :=
      (tendsto_setIntegral_of_tendsto_abs_zero hSK
        (fun k ↦ (hu_int k).mono_set (hK_sub.trans sdiff_subset))
        (((continuousOn_complexAreaDensity isOpen_ball hu_inf_sm).mono
          (hK_sub.trans sdiff_subset)).integrableOn_compact hK_comp)
        (hL1 K_ann hK_comp hK_sub)).comp hψ₀_mono.tendsto_atTop
    have hsplit_u : ∀ k, ∫ z in ball (0 : ℂ) r, complexAreaDensity σ (u (ψ₀ k)) z =
        (∫ z in ball (0 : ℂ) (R / 2), complexAreaDensity σ (u (ψ₀ k)) z) -
          ∫ z in S_ann, complexAreaDensity σ (u (ψ₀ k)) z := fun k ↦ by
      have hunion : ball (0 : ℂ) (R / 2) = ball (0 : ℂ) r ∪ S_ann :=
        (union_sdiff_cancel (ball_subset_ball hrR.le)).symm
      have hadd := setIntegral_union (s := ball (0 : ℂ) r) (t := S_ann)
        disjoint_sdiff_self_right (measurableSet_ball.diff measurableSet_ball)
        ((hu_int (ψ₀ k)).mono_set ((ball_subset_ball hrR.le).trans hhalf_sub))
        ((hu_int (ψ₀ k)).mono_set (sdiff_subset.trans hhalf_sub))
      rw [← hunion] at hadd; linarith
    have hsplit_inf : m + ∫ z in ball (0 : ℂ) r, complexAreaDensity σ u_inf z =
        L₀ - ∫ z in S_ann, complexAreaDensity σ u_inf z := by
      have hunion : ball (0 : ℂ) (R / 2) = ball (0 : ℂ) r ∪ S_ann :=
        (union_sdiff_cancel (ball_subset_ball hrR.le)).symm
      have hadd := setIntegral_union (s := ball (0 : ℂ) r) (t := S_ann)
        disjoint_sdiff_self_right (measurableSet_ball.diff measurableSet_ball)
        (hinf_int_half.mono_set (ball_subset_ball hrR.le))
        (hinf_int_half.mono_set sdiff_subset)
      rw [← hunion] at hadd; dsimp [m]; linarith
    simp_rw [hsplit_u, hsplit_inf]
    exact hL₀_lim.sub hlim_ann
  obtain ⟨B_inf0, hB_inf0⟩ := (isCompact_closedBall (0 : ℂ) (R / 2)).exists_bound_of_continuousOn
    ((continuousOn_complexAreaDensity isOpen_ball hu_inf_sm).mono
      (closedBall_subset_ball (by linarith)))
  let B_inf : ℝ := max B_inf0 1
  have hB_inf_pos : 0 < B_inf := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hinf_ball_le : ∀ r, 0 < r → r ≤ R / 2 →
      ∫ z in ball (0 : ℂ) r, complexAreaDensity σ u_inf z ≤ r ^ 2 * Real.pi * B_inf := by
    intro r hr hrR
    have hle : ∫ z in ball (0 : ℂ) r, complexAreaDensity σ u_inf z ≤
        ∫ _ in ball (0 : ℂ) r, B_inf :=
      setIntegral_mono_on (hinf_int_half.mono_set (ball_subset_ball hrR))
        (integrableOn_const measure_ball_lt_top.ne) measurableSet_ball fun z hz ↦
          (le_abs_self _).trans ((hB_inf0 z
            (ball_subset_closedBall (ball_subset_ball hrR hz))).trans (le_max_left _ _))
    rw [setIntegral_const, smul_eq_mul, Measure.real_def, Complex.volume_ball,
      ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal hr.le,
      ENNReal.coe_toReal, NNReal.coe_real_pi] at hle
    exact hle
  have hm_ge : δ_M ≤ m := by
    by_contra hlt
    push Not at hlt
    have hdiff_pos : 0 < δ_M - m := by linarith
    let r : ℝ := min (R / 4) (√((δ_M - m) / (2 * Real.pi * B_inf)))
    have hr : 0 < r := lt_min (by positivity) (Real.sqrt_pos.mpr (by positivity))
    have hr_half : r < R / 2 := lt_of_le_of_lt (min_le_left _ _) (by linarith)
    have hev_c : ∀ᶠ k in atTop,
        δ_M ≤ ∫ z in ball (0 : ℂ) r, complexAreaDensity σ (u (ψ₀ k)) z := by
      have h1 := hψ₀_mono.tendsto_atTop.eventually (hconc r hr)
      rwa [inter_eq_left.mpr (ball_subset_ball (by linarith))] at h1
    have hge := ge_of_tendsto (hball_lim r hr hr_half) hev_c
    have hsq : r ^ 2 ≤ (δ_M - m) / (2 * Real.pi * B_inf) := by
      have h1 := mul_self_le_mul_self hr.le (min_le_right _ _)
      simpa [sq, Real.mul_self_sqrt (by positivity : 0 ≤ (δ_M - m) / (2 * Real.pi * B_inf))]
        using h1
    have hmul : r ^ 2 * (2 * Real.pi * B_inf) ≤ δ_M - m :=
      (le_div_iff₀ (by positivity)).mp hsq
    have hinf_le := hinf_ball_le r hr hr_half.le
    linarith
  -- Step 2: Choose chart `i₀` around `u_inf 0` and `ε₀` small enough for energy + chart.
  have hη_pos : 0 < η := lt_min (by positivity) (by positivity)
  have hη_δM : η ≤ δ_M / 4 := min_le_left _ _
  have hθ_pos : 0 < m - η / 2 := by linarith
  obtain ⟨i₀, hi₀_src, hi₀_nrm⟩ := A.hcov (u_inf 0)
  have hopen_u0 : IsOpen ((A.ψ i₀).source ∩ (A.ψ i₀) ⁻¹' ball 0 (A.r i₀)) :=
    (A.ψ i₀).toOpenPartialHomeomorph.continuousOn_toFun.isOpen_inter_preimage
      (A.ψ i₀).open_source isOpen_ball
  have hu0_cont : ContinuousAt u_inf 0 := hu_inf_sm.continuousOn.continuousAt (ball_mem_nhds 0 hR)
  obtain ⟨r_ch, hr_ch, hr_ch_sub⟩ := Metric.mem_nhds_iff.mp
    (hu0_cont.preimage_mem_nhds (hopen_u0.mem_nhds ⟨hi₀_src, by
      simpa [mem_ball, dist_zero_right] using hi₀_nrm⟩))
  let ε₀ : ℝ := min (min (R / 16) (r_ch / 4)) (√(η / (128 * Real.pi * B_inf)))
  have hε₀_pos : 0 < ε₀ :=
    lt_min (lt_min (by positivity) (by positivity)) (Real.sqrt_pos.mpr (by positivity))
  have hε₀_1 : ε₀ ≤ min (R / 16) (r_ch / 4) := min_le_left _ _
  have h4ε₀_R : 4 * ε₀ < R / 2 := by linarith [hε₀_1.trans (min_le_left _ _)]
  have h2ε₀_ch : ∀ w ∈ closedBall (0 : ℂ) (2 * ε₀),
      u_inf w ∈ (A.ψ i₀).source ∧ ‖A.ψ i₀ (u_inf w)‖ < A.r i₀ := fun w hw ↦ by
    have hlt : w ∈ ball (0 : ℂ) r_ch :=
      closedBall_subset_ball (by linarith [hε₀_1.trans (min_le_right _ _)]) hw
    have hm := hr_ch_sub hlt
    exact ⟨hm.1, by simpa [mem_ball, dist_zero_right] using hm.2⟩
  have hinf_4ε₀ : ∫ z in ball (0 : ℂ) (4 * ε₀), complexAreaDensity σ u_inf z < η / 4 := by
    have hsq : ε₀ ^ 2 ≤ η / (128 * Real.pi * B_inf) := by
      have h1 := mul_self_le_mul_self hε₀_pos.le (min_le_right _ _)
      simpa [sq, Real.mul_self_sqrt (by positivity : 0 ≤ η / (128 * Real.pi * B_inf))] using h1
    have hmul : ε₀ ^ 2 * (128 * Real.pi * B_inf) ≤ η :=
      (le_div_iff₀ (by positivity)).mp hsq
    have hle := hinf_ball_le (4 * ε₀) (by positivity) h4ε₀_R.le
    linarith
  -- Step 3: Pass to a tail of `ψ₀` and select minimal-energy balls `(c k, lam k)`.
  have hev_0 : ∀ᶠ k in atTop,
      m - η / 2 ≤ ∫ z in ball (0 : ℂ) (ε₀ / 4), complexAreaDensity σ (u (ψ₀ k)) z ∧
      ∫ z in ball (0 : ℂ) (4 * ε₀), complexAreaDensity σ (u (ψ₀ k)) z < m + η / 4 := by
    have hnn_ε4 : 0 ≤ ∫ z in ball (0 : ℂ) (ε₀ / 4), complexAreaDensity σ u_inf z :=
      setIntegral_nonneg measurableSet_ball fun z hz ↦
        hnn_inf z (ball_subset_ball (by linarith : ε₀ / 4 ≤ R) hz)
    have h1 := (hball_lim (ε₀ / 4) (by positivity) (by linarith)).eventually
      (lt_mem_nhds (by linarith : m - η / 2 < m + ∫ z in ball (0 : ℂ) (ε₀ / 4),
        complexAreaDensity σ u_inf z))
    have h2 := (hball_lim (4 * ε₀) (by positivity) h4ε₀_R).eventually
      (gt_mem_nhds (by linarith : m + ∫ z in ball (0 : ℂ) (4 * ε₀),
        complexAreaDensity σ u_inf z < m + η / 4))
    exact (h1.and h2).mono fun k ⟨hk1, hk2⟩ ↦ ⟨hk1.le, hk2⟩
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp hev_0
  let ψ₁ : ℕ → ℕ := fun k ↦ ψ₀ (k + N₁)
  have hψ₁_mono : StrictMono ψ₁ := fun a b hab ↦ hψ₀_mono (Nat.add_lt_add_right hab N₁)
  have hψ₁_lim : ∀ r, 0 < r → r < R / 2 →
      Tendsto (fun k ↦ ∫ z in ball (0 : ℂ) r, complexAreaDensity σ (u (ψ₁ k)) z) atTop
        (𝓝 (m + ∫ z in ball (0 : ℂ) r, complexAreaDensity σ u_inf z)) := fun r hr hrR ↦
    (hball_lim r hr hrR).comp (tendsto_add_atTop_nat N₁)
  have hball_sel : ∀ k : ℕ, ∃ (c : ℂ) (lam : ℝ),
      c ∈ closedBall (0 : ℂ) (ε₀ / 2) ∧ 0 < lam ∧ lam < ε₀ / 2 ∧
      m - η / 2 ≤ ∫ z in ball c lam, complexAreaDensity σ (u (ψ₁ k)) z ∧
      (∀ c' ∈ closedBall (0 : ℂ) (ε₀ / 2),
        ∫ z in ball c' (lam / 2), complexAreaDensity σ (u (ψ₁ k)) z < m - η / 2) ∧
      (∀ δ > 0, (∃ c' ∈ closedBall (0 : ℂ) (ε₀ / 2),
        m - η / 2 ≤ ∫ z in ball c' δ, complexAreaDensity σ (u (ψ₁ k)) z) → lam < 2 * δ) :=
    fun k ↦ exists_minimal_energy_ball hε₀_pos (by linarith) hθ_pos
      (continuousOn_complexAreaDensity isOpen_ball (hu_sm _))
      (hN₁ (k + N₁) (Nat.le_add_left _ _)).1
  choose c lam hc_cb hlam_pos hlam_lt hlam_ge hlam_min hlam_ub using hball_sel
  have hlam_lim : Tendsto lam atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    let δ : ℝ := min (ε / 2) (ε₀ / 4)
    have hδ : 0 < δ := lt_min (half_pos hε) (by positivity)
    have hδ_le : δ ≤ ε₀ / 4 := min_le_right _ _
    have hnn_δ : 0 ≤ ∫ z in ball (0 : ℂ) δ, complexAreaDensity σ u_inf z :=
      setIntegral_nonneg measurableSet_ball fun z hz ↦
        hnn_inf z (ball_subset_ball (by linarith : δ ≤ R) hz)
    have hev := (hψ₁_lim δ hδ (by linarith)).eventually
      (lt_mem_nhds (by linarith : m - η / 2 < m + ∫ z in ball (0 : ℂ) δ,
        complexAreaDensity σ u_inf z))
    obtain ⟨K, hK⟩ := eventually_atTop.mp hev
    refine ⟨K, fun k hk ↦ ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_pos (hlam_pos k)]
    have hlt := hlam_ub k δ hδ ⟨0, mem_closedBall_self (by positivity), (hK k hk).le⟩
    linarith [min_le_left (ε / 2) (ε₀ / 4)]
  have hc_lim : Tendsto c atTop (𝓝 (0 : ℂ)) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    let ρ : ℝ := min (ε / 2) (ε₀ / 4)
    have hρ : 0 < ρ := lt_min (half_pos hε) (by positivity)
    have hρ_le : ρ ≤ ε₀ / 4 := min_le_right _ _
    have hev1 : ∀ᶠ k in atTop, lam k < ρ := by
      have := Metric.tendsto_nhds.1 hlam_lim ρ hρ
      exact this.mono fun k hk ↦ by rwa [Real.dist_eq, sub_zero, abs_of_pos (hlam_pos k)] at hk
    have hnn_ρ : 0 ≤ ∫ z in ball (0 : ℂ) ρ, complexAreaDensity σ u_inf z :=
      setIntegral_nonneg measurableSet_ball fun z hz ↦
        hnn_inf z (ball_subset_ball (by linarith : ρ ≤ R) hz)
    have hev2 := (hψ₁_lim ρ hρ (by linarith)).eventually
      (lt_mem_nhds (by linarith : m - η / 4 < m + ∫ z in ball (0 : ℂ) ρ,
        complexAreaDensity σ u_inf z))
    obtain ⟨K, hK⟩ := eventually_atTop.mp (hev1.and hev2)
    refine ⟨K, fun k hk ↦ ?_⟩
    rw [dist_zero_right]
    by_contra hge
    push Not at hge
    have hdisj : Disjoint (ball (c k) (lam k)) (ball (0 : ℂ) ρ) :=
      ball_disjoint_ball (by
        rw [dist_zero_right]; linarith [(hK k hk).1, min_le_left (ε / 2) (ε₀ / 4)])
    have hsub1 : ball (c k) (lam k) ⊆ ball (0 : ℂ) (4 * ε₀) := fun z hz ↦ by
      rw [mem_ball, dist_zero_right]
      rw [mem_ball, dist_eq_norm] at hz
      have hck : ‖c k‖ ≤ ε₀ / 2 := by simpa [mem_closedBall, dist_zero_right] using hc_cb k
      have htri : ‖z‖ ≤ ‖z - c k‖ + ‖c k‖ := by
        simpa [sub_add_cancel] using norm_add_le (z - c k) (c k)
      linarith [hlam_lt k]
    have hsub2 : ball (0 : ℂ) ρ ⊆ ball (0 : ℂ) (4 * ε₀) := ball_subset_ball (by linarith)
    have hunion_le : (∫ z in ball (c k) (lam k), complexAreaDensity σ (u (ψ₁ k)) z) +
        ∫ z in ball (0 : ℂ) ρ, complexAreaDensity σ (u (ψ₁ k)) z ≤
        ∫ z in ball (0 : ℂ) (4 * ε₀), complexAreaDensity σ (u (ψ₁ k)) z := by
      rw [← setIntegral_union hdisj measurableSet_ball
        ((hu_int _).mono_set (hsub1.trans (ball_subset_ball (by linarith))))
        ((hu_int _).mono_set (hsub2.trans (ball_subset_ball (by linarith))))]
      exact setIntegral_mono_set ((hu_int _).mono_set (ball_subset_ball (by linarith)))
        (ae_restrict_of_forall_mem measurableSet_ball fun z hz ↦
          hnn_u _ z (ball_subset_ball (by linarith) hz))
        (union_subset hsub1 hsub2).eventuallySubset
    have hlt_4 : ∫ z in ball (0 : ℂ) (4 * ε₀), complexAreaDensity σ (u (ψ₁ k)) z < m + η / 4 :=
      (hN₁ (k + N₁) (Nat.le_add_left _ _)).2
    linarith [hlam_ge k, (hK k hk).2]
  have hneck_lt : ∀ k,
      ∫ z in ball (c k) (2 * ε₀) \ ball (c k) (lam k), complexAreaDensity σ (u (ψ₁ k)) z < η := by
    intro k
    have h2sub4 : ball (c k) (2 * ε₀) ⊆ ball (0 : ℂ) (4 * ε₀) := fun z hz ↦ by
      rw [mem_ball, dist_zero_right]
      rw [mem_ball, dist_eq_norm] at hz
      have hck : ‖c k‖ ≤ ε₀ / 2 := by simpa [mem_closedBall, dist_zero_right] using hc_cb k
      have htri : ‖z‖ ≤ ‖z - c k‖ + ‖c k‖ := by
        simpa [sub_add_cancel] using norm_add_le (z - c k) (c k)
      linarith
    have hunion : ball (c k) (2 * ε₀) =
        ball (c k) (lam k) ∪ (ball (c k) (2 * ε₀) \ ball (c k) (lam k)) :=
      (union_sdiff_cancel (ball_subset_ball (by linarith [hlam_lt k]))).symm
    have hadd := setIntegral_union (s := ball (c k) (lam k))
      (t := ball (c k) (2 * ε₀) \ ball (c k) (lam k))
      disjoint_sdiff_self_right (measurableSet_ball.diff measurableSet_ball)
      ((hu_int (ψ₁ k)).mono_set ((ball_subset_ball (by linarith [hlam_lt k])).trans
        (h2sub4.trans (ball_subset_ball (by linarith)))))
      ((hu_int (ψ₁ k)).mono_set (sdiff_subset.trans
        (h2sub4.trans (ball_subset_ball (by linarith)))))
    rw [← hunion] at hadd
    have hle4 : ∫ z in ball (c k) (2 * ε₀), complexAreaDensity σ (u (ψ₁ k)) z ≤
        ∫ z in ball (0 : ℂ) (4 * ε₀), complexAreaDensity σ (u (ψ₁ k)) z :=
      setIntegral_mono_set ((hu_int (ψ₁ k)).mono_set (ball_subset_ball (by linarith)))
        (ae_restrict_of_forall_mem measurableSet_ball fun z hz ↦
          hnn_u (ψ₁ k) z (ball_subset_ball (by linarith) hz)) h2sub4.eventuallySubset
    have hlt_4 : ∫ z in ball (0 : ℂ) (4 * ε₀), complexAreaDensity σ (u (ψ₁ k)) z < m + η / 4 :=
      (hN₁ (k + N₁) (Nat.le_add_left _ _)).2
    linarith [hlam_ge k]
  exact ⟨m, i₀, ε₀, ψ₁, c, lam, hm_ge, hε₀_pos, h4ε₀_R, hψ₁_mono, h2ε₀_ch, hψ₁_lim,
    hc_cb, hlam_pos, hlam_lt, hlam_ge, hlam_min, hc_lim, hlam_lim, hneck_lt⟩

/-- **Step 5 of connected bubble extraction.**
Combines manifold neck trapping with exponential annular oscillation decay to identify the
point at infinity `v southPole` of the compactified bubble with the basepoint `u_inf 0`. -/
private theorem sphere_southPole_eq_of_neck_decay
    (A : DarbouxAtlas σ J)
    {R ε₀ η : ℝ} (hε₀_pos : 0 < ε₀) (h4ε₀_R : 4 * ε₀ < R / 2)
    (i₀ : Fin A.N)
    {u₁ : ℕ → ℂ → M} {u_inf : ℂ → M} {c : ℕ → ℂ} {lam : ℕ → ℝ} {φ : ℕ → ℕ}
    {Z' : Finset ℂ} {w_inf : ℂ → M} {v : S² → M}
    (hφ_mono : StrictMono φ)
    (hlam_pos : ∀ k, 0 < lam k)
    (hc_lim : Tendsto c atTop (𝓝 (0 : ℂ)))
    (hlam_lim : Tendsto lam atTop (𝓝 0))
    (hu_inf_sm : ContMDiffOn 𝓘(ℝ, ℂ) I' ∞ u_inf (ball (0 : ℂ) R))
    (h2ε₀_ch : ∀ w ∈ closedBall (0 : ℂ) (2 * ε₀),
      u_inf w ∈ (A.ψ i₀).source ∧ ‖A.ψ i₀ (u_inf w)‖ < A.r i₀)
    (hco₁ : ∀ K, IsCompact K → K ⊆ ball (0 : ℂ) R \ {0} →
      ∀ V, IsOpen V → MapsTo u_inf K V → ∀ᶠ k in atTop, MapsTo (u₁ (φ k)) K V)
    (hZ'_cb : (Z' : Set ℂ) ⊆ closedBall (0 : ℂ) 1)
    (hw_conv : ∀ K, IsCompact K → K ⊆ (Z' : Set ℂ)ᶜ →
      (∀ V, IsOpen V → MapsTo w_inf K V →
        ∀ᶠ k in atTop, MapsTo (fun y ↦ u₁ (φ k) (c (φ k) + (lam (φ k) : ℂ) * y)) K V) ∧
      Tendsto (fun k ↦ ∫ y in K,
        |complexAreaDensity σ (fun y ↦ u₁ (φ k) (c (φ k) + (lam (φ k) : ℂ) * y)) y -
          complexAreaDensity σ w_inf y|) atTop (𝓝 0))
    (hv_sm : ContMDiff (𝓡 2) I' ∞ v)
    (hv_eq : ∀ z : ℂ, v (stereoSphere z) = w_inf z)
    (hneck_app : ∀ S : ℝ, 4 ≤ S → ∀ᶠ k in atTop,
      let a := 2 * lam (φ k)
      let β : ℝ := 2 * A.cTame / (1 + A.boundJ) ^ 2
      let C_osc : ℝ := (4 / β + 4 * Real.pi) * (1 + A.boundJ) * √(32 / Real.pi)
      (∀ z, a ≤ ‖z - c (φ k)‖ → ‖z - c (φ k)‖ ≤ ε₀ →
        u₁ (φ k) z ∈ (A.ψ i₀).source ∧ ‖A.ψ i₀ (u₁ (φ k) z)‖ < 3 * A.r i₀) ∧
      (∫ z in {z | S * a ≤ ‖z - c (φ k)‖ ∧ ‖z - c (φ k)‖ ≤ ε₀ / S},
        complexAreaDensity σ (u₁ (φ k)) z) ≤
        (A.boundJ / A.cTame) * Real.exp (-β * Real.log S) * η ∧
      (∀ z₁ z₂, 2 * S * a ≤ ‖z₁ - c (φ k)‖ → ‖z₁ - c (φ k)‖ ≤ ε₀ / (2 * S) →
        2 * S * a ≤ ‖z₂ - c (φ k)‖ → ‖z₂ - c (φ k)‖ ≤ ε₀ / (2 * S) →
        ‖A.ψ i₀ (u₁ (φ k) z₁) - A.ψ i₀ (u₁ (φ k) z₂)‖ ≤
          C_osc * √(Real.exp (-β * Real.log S) * (η / A.cTame)))) :
    v southPole = u_inf 0 := by
  let β : ℝ := 2 * A.cTame / (1 + A.boundJ) ^ 2
  let C_osc : ℝ := (4 / β + 4 * Real.pi) * (1 + A.boundJ) * √(32 / Real.pi)
  have hM0 : 0 < 1 + A.boundJ := by linarith [A.hM_J]
  have hc_pos := A.hc_tame
  have hβ_pos : 0 < β := by positivity
  have hR : 0 < R := by linarith
  have hi₀_src : u_inf 0 ∈ (A.ψ i₀).source :=
    (h2ε₀_ch 0 (mem_closedBall_self (by positivity))).1
  have hu0_cont : ContinuousAt u_inf 0 := hu_inf_sm.continuousOn.continuousAt (ball_mem_nhds 0 hR)
  let w : ℕ → ℂ → M := fun k z ↦ u₁ (φ k) (c (φ k) + (lam (φ k) : ℂ) * z)
  have hosc_S : ∀ n : ℕ,
      let S : ℝ := (n : ℝ) + 4
      v (stereoSphere ((4 * S : ℝ) : ℂ)) ∈ (A.ψ i₀).source ∧
      ‖A.ψ i₀ (v (stereoSphere ((4 * S : ℝ) : ℂ)))‖ ≤ 3 * A.r i₀ ∧
      ‖A.ψ i₀ (v (stereoSphere ((4 * S : ℝ) : ℂ))) -
        A.ψ i₀ (u_inf ((ε₀ / (2 * S) : ℝ) : ℂ))‖ ≤
        C_osc * √(Real.exp (-β * Real.log S) * (η / A.cTame)) := by
    intro n
    let S : ℝ := (n : ℝ) + 4
    have hS4 : 4 ≤ S := by dsimp [S]; linarith
    have hS_pos : 0 < S := by linarith
    have h4S_not : ((4 * S : ℝ) : ℂ) ∉ Z' := fun hm ↦ by
      have h1 : ‖((4 * S : ℝ) : ℂ)‖ ≤ 1 := by
        simpa [mem_closedBall, dist_zero_right] using hZ'_cb hm
      rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)] at h1
      linarith
    have hw_lim : Tendsto (fun k ↦ w k ((4 * S : ℝ) : ℂ)) atTop
        (𝓝 (w_inf ((4 * S : ℝ) : ℂ))) := by
      rw [_root_.tendsto_nhds]
      intro V hV hV_mem
      have hev := (hw_conv {((4 * S : ℝ) : ℂ)} isCompact_singleton
        (singleton_subset_iff.mpr h4S_not)).1 V hV (by simpa [MapsTo] using hV_mem)
      exact hev.mono fun k hk ↦ hk rfl
    have hu_lim : Tendsto (fun k ↦ u₁ (φ k) (c (φ k) + ((ε₀ / (2 * S) : ℝ) : ℂ))) atTop
        (𝓝 (u_inf ((ε₀ / (2 * S) : ℝ) : ℂ))) := by
      have hp_lim : Tendsto (fun k ↦ c (φ k) + ((ε₀ / (2 * S) : ℝ) : ℂ)) atTop
          (𝓝 ((ε₀ / (2 * S) : ℝ) : ℂ)) := by
        simpa using (hc_lim.comp hφ_mono.tendsto_atTop).add tendsto_const_nhds
      have hmem : ((ε₀ / (2 * S) : ℝ) : ℂ) ∈ ball (0 : ℂ) R \ {0} := by
        refine ⟨?_, Complex.ofReal_ne_zero.mpr (by positivity)⟩
        rw [mem_ball, dist_zero_right, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
        have hle : ε₀ / (2 * S) ≤ ε₀ := div_le_self hε₀_pos.le (by linarith)
        linarith
      exact tendsto_apply_of_compact_mapsTo (isOpen_ball.sdiff isClosed_singleton)
        (hu_inf_sm.continuousOn.mono sdiff_subset) hco₁ hmem hp_lim
    have hlam_small : ∀ᶠ k in atTop, 4 * S * lam (φ k) ≤ ε₀ / (2 * S) := by
      have hpos : 0 < ε₀ / (8 * S ^ 2) := by positivity
      have hev := Metric.tendsto_nhds.1 (hlam_lim.comp hφ_mono.tendsto_atTop)
        (ε₀ / (8 * S ^ 2)) hpos
      exact hev.mono fun k hk ↦ by
        simp only [Function.comp_apply, Real.dist_eq, sub_zero,
          abs_of_pos (hlam_pos (φ k))] at hk
        rw [le_div_iff₀ (by positivity : 0 < 2 * S)]
        have h1 := (lt_div_iff₀ (by positivity : 0 < 8 * S ^ 2)).mp hk
        nlinarith
    have hcap_w : ∀ᶠ k in atTop, w k ((4 * S : ℝ) : ℂ) ∈ (A.ψ i₀).source ∧
        ‖A.ψ i₀ (w k ((4 * S : ℝ) : ℂ))‖ ≤ 3 * A.r i₀ := by
      filter_upwards [hneck_app S hS4, hlam_small] with k hnk hls
      have hnorm_eq : ‖(c (φ k) + (lam (φ k) : ℂ) * ((4 * S : ℝ) : ℂ)) - c (φ k)‖ =
          4 * S * lam (φ k) := by
        rw [add_sub_cancel_left, norm_mul, Complex.norm_real, Complex.norm_real,
          Real.norm_of_nonneg (hlam_pos (φ k)).le, Real.norm_of_nonneg (by positivity)]
        ring
      have hle_ε : 4 * S * lam (φ k) ≤ ε₀ := hls.trans (div_le_self hε₀_pos.le (by linarith))
      have hres := hnk.1 (c (φ k) + (lam (φ k) : ℂ) * ((4 * S : ℝ) : ℂ))
        (by rw [hnorm_eq]; nlinarith [hlam_pos (φ k)]) (by rw [hnorm_eq]; exact hle_ε)
      exact ⟨hres.1, hres.2.le⟩
    have hcap_u : ∀ᶠ k in atTop,
        u₁ (φ k) (c (φ k) + ((ε₀ / (2 * S) : ℝ) : ℂ)) ∈ (A.ψ i₀).source ∧
        ‖A.ψ i₀ (u₁ (φ k) (c (φ k) + ((ε₀ / (2 * S) : ℝ) : ℂ)))‖ ≤ 3 * A.r i₀ := by
      filter_upwards [hneck_app S hS4, hlam_small] with k hnk hls
      have hnorm_eq : ‖(c (φ k) + ((ε₀ / (2 * S) : ℝ) : ℂ)) - c (φ k)‖ = ε₀ / (2 * S) := by
        rw [add_sub_cancel_left, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      have hres := hnk.1 (c (φ k) + ((ε₀ / (2 * S) : ℝ) : ℂ))
        (by rw [hnorm_eq]; nlinarith [hlam_pos (φ k)])
        (by rw [hnorm_eq]; exact div_le_self hε₀_pos.le (by linarith))
      exact ⟨hres.1, hres.2.le⟩
    obtain ⟨hw_src, hw_nrm, hw_ψ⟩ := A.mem_source_and_norm_le_of_tendsto i₀ hw_lim hcap_w
    obtain ⟨-, -, hu_ψ⟩ := A.mem_source_and_norm_le_of_tendsto i₀ hu_lim hcap_u
    have hdiff_ev : ∀ᶠ k in atTop,
        ‖A.ψ i₀ (w k ((4 * S : ℝ) : ℂ)) -
          A.ψ i₀ (u₁ (φ k) (c (φ k) + ((ε₀ / (2 * S) : ℝ) : ℂ)))‖ ≤
          C_osc * √(Real.exp (-β * Real.log S) * (η / A.cTame)) := by
      filter_upwards [hneck_app S hS4, hlam_small] with k hnk hls
      have hn1 : ‖(c (φ k) + (lam (φ k) : ℂ) * ((4 * S : ℝ) : ℂ)) - c (φ k)‖ =
          4 * S * lam (φ k) := by
        rw [add_sub_cancel_left, norm_mul, Complex.norm_real, Complex.norm_real,
          Real.norm_of_nonneg (hlam_pos (φ k)).le, Real.norm_of_nonneg (by positivity)]
        ring
      have hn2 : ‖(c (φ k) + ((ε₀ / (2 * S) : ℝ) : ℂ)) - c (φ k)‖ = ε₀ / (2 * S) := by
        rw [add_sub_cancel_left, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      exact hnk.2.2 _ _ (by rw [hn1]; ring_nf; rfl) (by rw [hn1]; exact hls)
        (by rw [hn2]; linarith) (by rw [hn2])
    have hbd_S := le_of_tendsto (hw_ψ.sub hu_ψ).norm hdiff_ev
    rw [← hv_eq] at hw_src hw_nrm hbd_S
    exact ⟨hw_src, hw_nrm, hbd_S⟩
  have h4n_top : Tendsto (fun n : ℕ ↦ 4 * ((n : ℝ) + 4)) atTop atTop :=
    (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).const_mul_atTop (by positivity)
  have hv_sp_lim : Tendsto (fun n : ℕ ↦ v (stereoSphere ((4 * ((n : ℝ) + 4) : ℝ) : ℂ))) atTop
      (𝓝 (v southPole)) :=
    (hv_sm.continuous.continuousAt (x := southPole)).tendsto.comp
      (tendsto_stereoSphere_atTop_southPole.comp h4n_top)
  obtain ⟨hsp_src, -, hsp_ψ⟩ := A.mem_source_and_norm_le_of_tendsto i₀ hv_sp_lim
    (Eventually.of_forall fun n ↦ ⟨(hosc_S n).1, (hosc_S n).2.1⟩)
  have hu0_seq : Tendsto (fun n : ℕ ↦ ((ε₀ / (2 * ((n : ℝ) + 4)) : ℝ) : ℂ))
      atTop (𝓝 (0 : ℂ)) := by
    have htop : Tendsto (fun n : ℕ ↦ 2 * ((n : ℝ) + 4)) atTop atTop :=
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).const_mul_atTop two_pos
    have hr0 : Tendsto (fun n : ℕ ↦ ε₀ / (2 * ((n : ℝ) + 4))) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop htop
    simpa only [Function.comp_def, Complex.ofReal_zero] using
      (Complex.continuous_ofReal.continuousAt (x := (0 : ℝ))).tendsto.comp hr0
  have hu0_ψ : Tendsto (fun n : ℕ ↦ A.ψ i₀ (u_inf ((ε₀ / (2 * ((n : ℝ) + 4)) : ℝ) : ℂ))) atTop
      (𝓝 (A.ψ i₀ (u_inf 0))) := by
    have hcont_ψ : ContinuousAt (A.ψ i₀) (u_inf 0) :=
      (A.ψ i₀).toOpenPartialHomeomorph.continuousOn_toFun.continuousAt
        ((A.ψ i₀).open_source.mem_nhds hi₀_src)
    exact hcont_ψ.tendsto.comp (hu0_cont.tendsto.comp hu0_seq)
  have hrhs_zero : Tendsto (fun n : ℕ ↦
      C_osc * √(Real.exp (-β * Real.log ((n : ℝ) + 4)) * (η / A.cTame))) atTop (𝓝 0) := by
    have hlog_top : Tendsto (fun n : ℕ ↦ Real.log ((n : ℝ) + 4)) atTop atTop :=
      Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have hexp0 : Tendsto (fun n : ℕ ↦ Real.exp (-β * Real.log ((n : ℝ) + 4))) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp
        (Tendsto.const_mul_atTop_of_neg (by linarith : -β < 0) hlog_top)
    have hmul0 : Tendsto (fun n : ℕ ↦
        Real.exp (-β * Real.log ((n : ℝ) + 4)) * (η / A.cTame)) atTop (𝓝 0) := by
      simpa using hexp0.mul_const (η / A.cTame)
    simpa using (Real.continuous_sqrt.continuousAt.tendsto.comp hmul0).const_mul C_osc
  have hnorm_zero : ‖A.ψ i₀ (v southPole) - A.ψ i₀ (u_inf 0)‖ ≤ 0 :=
    le_of_tendsto_of_tendsto (hsp_ψ.sub hu0_ψ).norm hrhs_zero
      (Eventually.of_forall fun n ↦ (hosc_S n).2.2)
  have hψ_eq : A.ψ i₀ (v southPole) = A.ψ i₀ (u_inf 0) :=
    sub_eq_zero.mp (norm_le_zero_iff.mp hnorm_zero)
  calc v southPole = (A.ψ i₀).symm (A.ψ i₀ (v southPole)) := ((A.ψ i₀).left_inv hsp_src).symm
    _ = (A.ψ i₀).symm (A.ψ i₀ (u_inf 0)) := by rw [hψ_eq]
    _ = u_inf 0 := (A.ψ i₀).left_inv hi₀_src

omit [T2Space M] in
/-- **Subcases 2a & 2b of connected bubble extraction.**
When the rescaled plane limit `w_inf` is constant, minimal-energy ball selection and exponential
neck decay force the rescaled bubbling set `Z'` to contain at least two distinct points. -/
private theorem two_le_card_bubbling_of_const_limit
    (A : DarbouxAtlas σ J) (htame : σ.Tames J)
    {R ε₀ m η : ℝ} (hε₀_pos : 0 < ε₀) (h4ε₀_R : 4 * ε₀ < R / 2)
    (hη_pos : 0 < η) (hθ_pos : 0 < m - η / 2)
    {u₁ : ℕ → ℂ → M} {u_inf : ℂ → M} {c : ℕ → ℂ} {lam : ℕ → ℝ} {φ : ℕ → ℕ}
    {Z' : Finset ℂ} {w_inf : ℂ → M}
    (hφ_mono : StrictMono φ)
    (hu_sm : ∀ k, ContMDiffOn 𝓘(ℝ, ℂ) I' ∞ (u₁ k) (ball (0 : ℂ) R))
    (hu_hol : ∀ k, ∀ z ∈ ball (0 : ℂ) R,
      IsPseudoholomorphicAt complexAlmostComplexStructure J (u₁ k) z)
    (hu_int : ∀ k, IntegrableOn (complexAreaDensity σ (u₁ k)) (ball (0 : ℂ) R))
    (hu_inf_hol : ∀ z ∈ ball (0 : ℂ) R,
      IsPseudoholomorphicAt complexAlmostComplexStructure J u_inf z)
    (hψ₁_lim : ∀ r, 0 < r → r < R / 2 →
      Tendsto (fun k ↦ ∫ z in ball (0 : ℂ) r, complexAreaDensity σ (u₁ k) z) atTop
        (𝓝 (m + ∫ z in ball (0 : ℂ) r, complexAreaDensity σ u_inf z)))
    (hc_cb : ∀ k, c k ∈ closedBall (0 : ℂ) (ε₀ / 2))
    (hlam_pos : ∀ k, 0 < lam k) (hlam_lt : ∀ k, lam k < ε₀ / 2)
    (hlam_ge : ∀ k, m - η / 2 ≤ ∫ z in ball (c k) (lam k), complexAreaDensity σ (u₁ k) z)
    (hlam_min : ∀ k, ∀ c' ∈ closedBall (0 : ℂ) (ε₀ / 2),
      ∫ z in ball c' (lam k / 2), complexAreaDensity σ (u₁ k) z < m - η / 2)
    (hc_lim : Tendsto c atTop (𝓝 (0 : ℂ)))
    (hlam_lim : Tendsto lam atTop (𝓝 0))
    (hZ'_cb : (Z' : Set ℂ) ⊆ closedBall (0 : ℂ) 1)
    (hw_inf_sm : ContMDiff 𝓘(ℝ, ℂ) I' ∞ w_inf)
    (hw_const : ∀ z : ℂ, w_inf z = u_inf 0)
    (hw_conv : ∀ K, IsCompact K → K ⊆ (Z' : Set ℂ)ᶜ →
      (∀ V, IsOpen V → MapsTo w_inf K V →
        ∀ᶠ k in atTop, MapsTo (fun y ↦ u₁ (φ k) (c (φ k) + (lam (φ k) : ℂ) * y)) K V) ∧
      Tendsto (fun k ↦ ∫ y in K,
        |complexAreaDensity σ (fun y ↦ u₁ (φ k) (c (φ k) + (lam (φ k) : ℂ) * y)) y -
          complexAreaDensity σ w_inf y|) atTop (𝓝 0))
    (hneck_en : ∀ S : ℝ, 4 ≤ S → ∀ᶠ k in atTop,
      let β : ℝ := 2 * A.cTame / (1 + A.boundJ) ^ 2
      ∫ z in {z | S * (2 * lam (φ k)) ≤ ‖z - c (φ k)‖ ∧ ‖z - c (φ k)‖ ≤ ε₀ / S},
        complexAreaDensity σ (u₁ (φ k)) z ≤
        (A.boundJ / A.cTame) * Real.exp (-β * Real.log S) * η) :
    2 ≤ Z'.card := by
  let β : ℝ := 2 * A.cTame / (1 + A.boundJ) ^ 2
  have hM0 : 0 < 1 + A.boundJ := by linarith [A.hM_J]
  have hc_pos := A.hc_tame
  have hβ_pos : 0 < β := by positivity
  let w : ℕ → ℂ → M := fun k z ↦ u₁ (φ k) (c (φ k) + (lam (φ k) : ℂ) * z)
  have hnn_u : ∀ k, ∀ z ∈ ball (0 : ℂ) R, 0 ≤ complexAreaDensity σ (u₁ k) z := fun k z hz ↦
    complexAreaDensity_nonneg_of_isPseudoholomorphicAt htame (hu_hol k z hz)
  have hnn_inf : ∀ z ∈ ball (0 : ℂ) R, 0 ≤ complexAreaDensity σ u_inf z := fun z hz ↦
    complexAreaDensity_nonneg_of_isPseudoholomorphicAt htame (hu_inf_hol z hz)
  have hdens_zero : ∀ z : ℂ, complexAreaDensity σ w_inf z = 0 := fun z ↦ by
    have hfn : w_inf = fun _ ↦ u_inf 0 := funext hw_const
    rw [hfn, complexAreaDensity_def, mfderiv_const, SmoothBundleForm.eval₂_apply]
    exact (σ.1 (u_inf 0)).map_coord_zero (0 : Fin 2) rfl
  -- Subcase 2a: `Z'` cannot be empty.
  have hZ'_ne : Z'.Nonempty := by
    by_contra hmt
    rw [Finset.not_nonempty_iff_eq_empty] at hmt
    have hcb_sub : closedBall (0 : ℂ) 1 ⊆ (Z' : Set ℂ)ᶜ := by simp [hmt]
    have hlim_cb := (hw_conv (closedBall 0 1) (isCompact_closedBall _ _) hcb_sub).2
    have hlim_ball : Tendsto (fun k ↦ ∫ y in ball (0 : ℂ) 1, complexAreaDensity σ (w k) y)
        atTop (𝓝 0) := by
      have h0 : ∫ y in ball (0 : ℂ) 1, complexAreaDensity σ w_inf y = 0 := by simp [hdens_zero]
      rw [← h0]
      have hint_cb : ∀ k, IntegrableOn (complexAreaDensity σ (w k)) (closedBall (0 : ℂ) 1) := by
        intro k
        have hmap : ∀ z ∈ ball (0 : ℂ) 2, c (φ k) + (lam (φ k) : ℂ) * z ∈ ball (0 : ℂ) R :=
          fun z hz ↦ by
            rw [mem_ball, dist_zero_right] at hz ⊢
            have hck : ‖c (φ k)‖ ≤ ε₀ / 2 := by
              simpa [mem_closedBall, dist_zero_right] using hc_cb (φ k)
            have h1 : ‖(lam (φ k) : ℂ) * z‖ < ε₀ := by
              rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hlam_pos _).le]
              nlinarith [hlam_lt (φ k), hlam_pos (φ k), norm_nonneg z]
            have htri := norm_add_le (c (φ k)) ((lam (φ k) : ℂ) * z)
            linarith
        have hsm_k : ContMDiffOn 𝓘(ℝ, ℂ) I' ∞ (w k) (ball (0 : ℂ) 2) :=
          (hu_sm _).comp
            (contMDiff_iff_contDiff.mpr
              (contDiff_const.add (contDiff_const.mul contDiff_id))).contMDiffOn hmap
        exact ((continuousOn_complexAreaDensity isOpen_ball hsm_k).mono
          (closedBall_subset_ball one_lt_two)).integrableOn_compact (isCompact_closedBall _ _)
      exact tendsto_setIntegral_of_tendsto_abs_zero ball_subset_closedBall hint_cb
        (((continuousOn_complexAreaDensity isOpen_univ hw_inf_sm.contMDiffOn).mono
          (subset_univ _)).integrableOn_compact (isCompact_closedBall _ _)) hlim_cb
    have hge_ball : ∀ k, m - η / 2 ≤ ∫ y in ball (0 : ℂ) 1, complexAreaDensity σ (w k) y := by
      intro k
      have hmap : ∀ z ∈ ball (0 : ℂ) 1, c (φ k) + (lam (φ k) : ℂ) * z ∈ ball (0 : ℂ) R :=
        fun z hz ↦ by
          rw [mem_ball, dist_zero_right] at hz ⊢
          have hck : ‖c (φ k)‖ ≤ ε₀ / 2 := by
            simpa [mem_closedBall, dist_zero_right] using hc_cb (φ k)
          have h1 : ‖(lam (φ k) : ℂ) * z‖ < ε₀ / 2 := by
            rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hlam_pos _).le]
            nlinarith [hlam_lt (φ k), hlam_pos (φ k), norm_nonneg z]
          have htri := norm_add_le (c (φ k)) ((lam (φ k) : ℂ) * z)
          linarith
      have hsub_img : ball (c (φ k)) (lam (φ k) * 1) ⊆ ball (0 : ℂ) R := by
        rw [← image_affine_ball (c (φ k)) (hlam_pos (φ k))]
        rintro _ ⟨z, hz, rfl⟩
        simpa [Complex.real_smul] using hmap z hz
      have harea : ∫ y in ball (0 : ℂ) 1, complexAreaDensity σ (w k) y =
          ∫ z in ball (c (φ k)) (lam (φ k)), complexAreaDensity σ (u₁ (φ k)) z := by
        simpa [w, Complex.real_smul, mul_one] using
          setIntegral_ball_complexAreaDensity_comp_affine σ (z₀ := c (φ k)) (R := 1)
            (hlam_pos (φ k)) (fun z hz ↦ (hu_hol _ _ (hsub_img hz)).mdifferentiableAt)
      rw [harea]
      exact hlam_ge (φ k)
    have h0_ge := ge_of_tendsto hlim_ball (Eventually.of_forall hge_ball)
    linarith
  -- Subcase 2b: `Z'.card ≠ 1` (3-piece cover contradicts minimal-energy radius `lam k`).
  by_contra hlt2
  have hcard1 : Z'.card = 1 := by
    have hpos := Finset.card_pos.mpr hZ'_ne; omega
  obtain ⟨z₀, hz₀_eq⟩ := Finset.card_eq_one.mp hcard1
  have hz₀_cb : ‖z₀‖ ≤ 1 := by
    have hz₀_mem : z₀ ∈ Z' := by simp [hz₀_eq]
    simpa [mem_closedBall, dist_zero_right] using hZ'_cb hz₀_mem
  have hex_S : ∃ S : ℝ, 4 ≤ S ∧
      (A.boundJ / A.cTame) * Real.exp (-β * Real.log S) * η < η / 8 := by
    have hexp0 : Tendsto (fun t : ℝ ↦
        (A.boundJ / A.cTame) * Real.exp (-β * Real.log t) * η) atTop (𝓝 0) := by
      have h1 : Tendsto (fun t : ℝ ↦ Real.exp (-β * Real.log t)) atTop (𝓝 0) :=
        Real.tendsto_exp_atBot.comp
          (Tendsto.const_mul_atTop_of_neg (by linarith : -β < 0) Real.tendsto_log_atTop)
      simpa using (h1.const_mul (A.boundJ / A.cTame)).mul_const η
    obtain ⟨S, hS4, hSlt⟩ :=
      ((eventually_ge_atTop (4 : ℝ)).and
        (hexp0.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < η / 8)))).exists
    exact ⟨S, hS4, hSlt⟩
  obtain ⟨S, hS4, hS_dec⟩ := hex_S
  have hS_pos : 0 < S := by linarith
  let K_mid : Set ℂ := closedBall (0 : ℂ) (2 * S) \ ball z₀ (1 / 2)
  have hK_mid_comp : IsCompact K_mid := (isCompact_closedBall _ _).diff isOpen_ball
  have hK_mid_sub : K_mid ⊆ (Z' : Set ℂ)ᶜ := fun y hy hm ↦ by
    have : y = z₀ := by simpa [hz₀_eq] using hm
    subst this
    exact hy.2 (mem_ball_self (by positivity))
  have hlim_mid : Tendsto (fun k ↦ ∫ y in K_mid, complexAreaDensity σ (w k) y) atTop (𝓝 0) := by
    have h0 : ∫ y in K_mid, complexAreaDensity σ w_inf y = 0 := by simp [hdens_zero]
    rw [← h0]
    have hev_map : ∀ᶠ k in atTop,
        ∀ y ∈ ball (0 : ℂ) (2 * S + 1), c (φ k) + (lam (φ k) : ℂ) * y ∈ ball (0 : ℂ) R := by
      have hev_lam : ∀ᶠ k in atTop, lam (φ k) < ε₀ / (2 * S + 1) := by
        have := Metric.tendsto_nhds.1 (hlam_lim.comp hφ_mono.tendsto_atTop)
          (ε₀ / (2 * S + 1)) (by positivity)
        exact this.mono fun k hk ↦ by
          simpa only [Function.comp_apply, Real.dist_eq, sub_zero,
            abs_of_pos (hlam_pos (φ k))] using hk
      exact hev_lam.mono fun k hlk y hy ↦ by
        rw [mem_ball, dist_zero_right] at hy ⊢
        have hck : ‖c (φ k)‖ ≤ ε₀ / 2 := by
          simpa [mem_closedBall, dist_zero_right] using hc_cb (φ k)
        have h1 : lam (φ k) * ‖y‖ < ε₀ := by
          calc lam (φ k) * ‖y‖ ≤ lam (φ k) * (2 * S + 1) :=
                mul_le_mul_of_nonneg_left hy.le (hlam_pos _).le
            _ < (ε₀ / (2 * S + 1)) * (2 * S + 1) :=
                mul_lt_mul_of_pos_right hlk (by positivity)
            _ = ε₀ := div_mul_cancel₀ ε₀ (by positivity)
        have h2 : ‖(lam (φ k) : ℂ) * y‖ = lam (φ k) * ‖y‖ := by
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hlam_pos _).le]
        have htri := norm_add_le (c (φ k)) ((lam (φ k) : ℂ) * y)
        linarith
    obtain ⟨K₀, hK₀⟩ := eventually_atTop.mp hev_map
    rw [← tendsto_add_atTop_iff_nat K₀]
    refine tendsto_setIntegral_of_tendsto_abs_zero Subset.rfl (fun k ↦ ?_)
      (((continuousOn_complexAreaDensity isOpen_univ hw_inf_sm.contMDiffOn).mono
        (subset_univ _)).integrableOn_compact hK_mid_comp)
      ((hw_conv K_mid hK_mid_comp hK_mid_sub).2.comp (tendsto_add_atTop_nat K₀))
    have hsm_k : ContMDiffOn 𝓘(ℝ, ℂ) I' ∞ (w (k + K₀)) (ball (0 : ℂ) (2 * S + 1)) :=
      (hu_sm _).comp
        (contMDiff_iff_contDiff.mpr
          (contDiff_const.add (contDiff_const.mul contDiff_id))).contMDiffOn
        (hK₀ (k + K₀) (Nat.le_add_left _ _))
    exact ((continuousOn_complexAreaDensity isOpen_ball hsm_k).mono
      (sdiff_subset.trans (closedBall_subset_ball (by linarith)))).integrableOn_compact hK_mid_comp
  have hev_c_small : ∀ᶠ k in atTop, ‖c (φ k)‖ < ε₀ / (2 * S) := by
    have := Metric.tendsto_nhds.1 (hc_lim.comp hφ_mono.tendsto_atTop)
      (ε₀ / (2 * S)) (by positivity)
    simpa only [Function.comp_apply, dist_zero_right] using this
  have hev_lam_small : ∀ᶠ k in atTop, lam (φ k) < ε₀ / (4 * S ^ 2) := by
    have := Metric.tendsto_nhds.1 (hlam_lim.comp hφ_mono.tendsto_atTop)
      (ε₀ / (4 * S ^ 2)) (by positivity)
    exact this.mono fun k hk ↦ by
      simpa only [Function.comp_apply, Real.dist_eq, sub_zero,
        abs_of_pos (hlam_pos (φ k))] using hk
  have hev_ball0 : ∀ᶠ k in atTop,
      m - η / 8 < ∫ z in ball (0 : ℂ) (ε₀ / (2 * S)), complexAreaDensity σ (u₁ (φ k)) z := by
    have hle_ε : ε₀ / (2 * S) ≤ ε₀ := div_le_self hε₀_pos.le (by linarith)
    have hnn_b : 0 ≤ ∫ z in ball (0 : ℂ) (ε₀ / (2 * S)), complexAreaDensity σ u_inf z :=
      setIntegral_nonneg measurableSet_ball fun z hz ↦
        hnn_inf z (ball_subset_ball (by linarith : ε₀ / (2 * S) ≤ R) hz)
    exact ((hψ₁_lim (ε₀ / (2 * S)) (by positivity) (by linarith)).comp
      hφ_mono.tendsto_atTop).eventually
      (lt_mem_nhds (by linarith : m - η / 8 < m + ∫ z in ball (0 : ℂ) (ε₀ / (2 * S)),
        complexAreaDensity σ u_inf z))
  have hev_mid : ∀ᶠ k in atTop, ∫ y in K_mid, complexAreaDensity σ (w k) y < η / 8 :=
    hlim_mid.eventually (gt_mem_nhds (by positivity))
  obtain ⟨k, hnk, hcs, hls, hb0, hmid⟩ :=
    ((hneck_en S hS4).and (hev_c_small.and (hev_lam_small.and (hev_ball0.and hev_mid)))).exists
  have hc'_mem : c (φ k) + (lam (φ k) : ℂ) * z₀ ∈ closedBall (0 : ℂ) (ε₀ / 2) := by
    rw [mem_closedBall, dist_zero_right]
    have h1 : ‖(lam (φ k) : ℂ) * z₀‖ ≤ lam (φ k) := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hlam_pos _).le]
      exact mul_le_of_le_one_right (hlam_pos _).le hz₀_cb
    have h2 : ε₀ / (2 * S) ≤ ε₀ / 8 :=
      div_le_div_of_nonneg_left hε₀_pos.le (by positivity) (by linarith)
    have h3 : ε₀ / (4 * S ^ 2) ≤ ε₀ / 64 :=
      div_le_div_of_nonneg_left hε₀_pos.le (by positivity) (by nlinarith)
    have htri := norm_add_le (c (φ k)) ((lam (φ k) : ℂ) * z₀)
    linarith
  let B₁ : Set ℂ := ball (c (φ k) + (lam (φ k) : ℂ) * z₀) (lam (φ k) / 2)
  have hB₁_lt : ∫ z in B₁, complexAreaDensity σ (u₁ (φ k)) z < m - η / 2 :=
    hlam_min (φ k) _ hc'_mem
  let B₂ : Set ℂ := (fun y : ℂ ↦ c (φ k) + (lam (φ k) : ℂ) * y) '' K_mid
  have hB₂_sub_R : B₂ ⊆ ball (0 : ℂ) R := by
    rintro _ ⟨y, hy, rfl⟩
    rw [mem_ball, dist_zero_right]
    have hy2 : ‖y‖ ≤ 2 * S := by simpa [mem_closedBall, dist_zero_right] using hy.1
    have h1 : lam (φ k) * ‖y‖ < ε₀ / (2 * S) := by
      have hle : lam (φ k) * ‖y‖ ≤ lam (φ k) * (2 * S) :=
        mul_le_mul_of_nonneg_left hy2 (hlam_pos _).le
      have hlt : lam (φ k) * (2 * S) < (ε₀ / (4 * S ^ 2)) * (2 * S) :=
        mul_lt_mul_of_pos_right hls (by positivity)
      have heq : (ε₀ / (4 * S ^ 2)) * (2 * S) = ε₀ / (2 * S) := by field_simp; ring
      linarith
    have h2 : ‖(lam (φ k) : ℂ) * y‖ = lam (φ k) * ‖y‖ := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hlam_pos _).le]
    have hle_ε : ε₀ / (2 * S) ≤ ε₀ := div_le_self hε₀_pos.le (by linarith)
    have htri := norm_add_le (c (φ k)) ((lam (φ k) : ℂ) * y)
    linarith
  have hB₂_eq : ∫ z in B₂, complexAreaDensity σ (u₁ (φ k)) z =
      ∫ y in K_mid, complexAreaDensity σ (w k) y := by
    have hB₂_smul : B₂ = (fun y : ℂ ↦ c (φ k) + lam (φ k) • y) '' K_mid := by
      simp [B₂, Complex.real_smul]
    rw [hB₂_smul, ← setIntegral_sq_mul_comp_affine hK_mid_comp.measurableSet
      (c (φ k)) (hlam_pos (φ k))]
    refine (setIntegral_congr_fun hK_mid_comp.measurableSet fun y hy ↦ ?_).symm
    have hmd := (hu_hol (φ k) _ (hB₂_sub_R (mem_image_of_mem _ hy))).mdifferentiableAt
    simpa [w, Complex.real_smul] using
      complexAreaDensity_comp_affine σ (z₀ := c (φ k)) (w := y) (lam := lam (φ k))
        (by simpa [Complex.real_smul] using hmd)
  let B₃ : Set ℂ := {z : ℂ | S * (2 * lam (φ k)) ≤ ‖z - c (φ k)‖ ∧ ‖z - c (φ k)‖ ≤ ε₀ / S}
  have hB₃_lt : ∫ z in B₃, complexAreaDensity σ (u₁ (φ k)) z < η / 8 := hnk.trans_lt hS_dec
  have hcov3 : ball (0 : ℂ) (ε₀ / (2 * S)) ⊆ B₁ ∪ B₂ ∪ B₃ := by
    intro z hz
    rw [mem_ball, dist_zero_right] at hz
    have hz_c : ‖z - c (φ k)‖ < ε₀ / S := by
      have htri : ‖z - c (φ k)‖ ≤ ‖z‖ + ‖c (φ k)‖ := norm_sub_le _ _
      have hhalf : ε₀ / (2 * S) + ε₀ / (2 * S) = ε₀ / S := by ring
      linarith
    by_cases hbig : S * (2 * lam (φ k)) ≤ ‖z - c (φ k)‖
    · exact Or.inr ⟨hbig, hz_c.le⟩
    · push Not at hbig
      by_cases hin : z ∈ B₁
      · exact Or.inl (Or.inl hin)
      · refine Or.inl (Or.inr ⟨((lam (φ k) : ℂ)⁻¹) * (z - c (φ k)), ⟨?_, ?_⟩, ?_⟩)
        · rw [mem_closedBall, dist_zero_right, norm_mul, norm_inv, Complex.norm_real,
            Real.norm_of_nonneg (hlam_pos _).le, inv_mul_le_iff₀ (hlam_pos _)]
          linarith
        · intro hmem_b
          apply hin
          rw [mem_ball, dist_eq_norm] at hmem_b ⊢
          have hne : (lam (φ k) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hlam_pos _).ne'
          have hdiff : z - (c (φ k) + (lam (φ k) : ℂ) * z₀) =
              (lam (φ k) : ℂ) * (((lam (φ k) : ℂ)⁻¹) * (z - c (φ k)) - z₀) := by
            field_simp [hne]; ring
          rw [hdiff, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hlam_pos _).le]
          have := mul_lt_mul_of_pos_left hmem_b (hlam_pos (φ k))
          linarith
        · have hne : (lam (φ k) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hlam_pos _).ne'
          field_simp [hne]; ring
  have hB₁_sub_R : B₁ ⊆ ball (0 : ℂ) R := fun z hz ↦ by
    rw [mem_ball, dist_eq_norm] at hz
    rw [mem_ball, dist_zero_right]
    have hc' : ‖c (φ k) + (lam (φ k) : ℂ) * z₀‖ ≤ ε₀ / 2 := by
      simpa [mem_closedBall, dist_zero_right] using hc'_mem
    have htri := norm_add_le (z - (c (φ k) + (lam (φ k) : ℂ) * z₀))
      (c (φ k) + (lam (φ k) : ℂ) * z₀)
    rw [sub_add_cancel] at htri
    linarith [hlam_lt (φ k)]
  have hB₃_sub_R : B₃ ⊆ ball (0 : ℂ) R := fun z hz ↦ by
    rw [mem_ball, dist_zero_right]
    have hle : ε₀ / S ≤ ε₀ := div_le_self hε₀_pos.le (by linarith)
    have hck : ‖c (φ k)‖ ≤ ε₀ / 2 := by
      simpa [mem_closedBall, dist_zero_right] using hc_cb (φ k)
    have htri : ‖z‖ ≤ ‖z - c (φ k)‖ + ‖c (φ k)‖ := by
      simpa [sub_add_cancel] using norm_add_le (z - c (φ k)) (c (φ k))
    linarith [hz.2]
  have hB₂_meas : MeasurableSet B₂ :=
    (hK_mid_comp.image
      (continuous_const.add (continuous_const.mul continuous_id))).measurableSet
  have hB₃_meas : MeasurableSet B₃ :=
    ((isClosed_le continuous_const (continuous_id.sub continuous_const).norm).inter
      (isClosed_le (continuous_id.sub continuous_const).norm continuous_const)).measurableSet
  let f_pos : ℂ → ℝ := (ball (0 : ℂ) R).indicator (complexAreaDensity σ (u₁ (φ k)))
  have hf_nn : ∀ z, 0 ≤ f_pos z := indicator_nonneg (hnn_u _)
  have hf_eq : ∀ s : Set ℂ, MeasurableSet s → s ⊆ ball (0 : ℂ) R →
      ∫ z in s, f_pos z = ∫ z in s, complexAreaDensity σ (u₁ (φ k)) z := fun s hs hsub ↦
    setIntegral_congr_fun hs fun z hz ↦ indicator_of_mem (hsub hz) _
  have hf_int : ∀ s : Set ℂ, MeasurableSet s → s ⊆ ball (0 : ℂ) R → IntegrableOn f_pos s :=
    fun s hs hsub ↦
      ((hu_int _).mono_set hsub).congr_fun (fun z hz ↦ (indicator_of_mem (hsub hz) _).symm) hs
  let Bs : Fin 3 → Set ℂ := ![B₁, B₂, B₃]
  have hball0_sub_R : ball (0 : ℂ) (ε₀ / (2 * S)) ⊆ ball (0 : ℂ) R :=
    ball_subset_ball (by
      have hle : ε₀ / (2 * S) ≤ ε₀ := div_le_self hε₀_pos.le (by linarith)
      linarith)
  have hsub3 : ∫ z in ball (0 : ℂ) (ε₀ / (2 * S)), f_pos z ≤
      ∑ i ∈ (Finset.univ : Finset (Fin 3)), ∫ z in Bs i, f_pos z := by
    refine setIntegral_le_sum_of_subset_biUnion hf_nn (fun i _ ↦ ?_) (fun i _ ↦ ?_) ?_
    · fin_cases i
      · exact measurableSet_ball
      · exact hB₂_meas
      · exact hB₃_meas
    · fin_cases i
      · exact hf_int B₁ measurableSet_ball hB₁_sub_R
      · exact hf_int B₂ hB₂_meas hB₂_sub_R
      · exact hf_int B₃ hB₃_meas hB₃_sub_R
    · intro z hz
      rcases hcov3 hz with (h1 | h2) | h3
      · exact mem_biUnion (Finset.mem_univ (0 : Fin 3)) h1
      · exact mem_biUnion (Finset.mem_univ (1 : Fin 3)) h2
      · exact mem_biUnion (Finset.mem_univ (2 : Fin 3)) h3
  rw [Fin.sum_univ_three] at hsub3
  dsimp [Bs] at hsub3
  rw [hf_eq _ measurableSet_ball hball0_sub_R, hf_eq _ measurableSet_ball hB₁_sub_R,
    hf_eq _ hB₂_meas hB₂_sub_R, hf_eq _ hB₃_meas hB₃_sub_R, hB₂_eq] at hsub3
  linarith

/-- **Connected bubble extraction at a concentration point.**
If smooth `J`-holomorphic curves `u k` on `ball 0 R` have energy `≤ E`, converge in compact-open
and `L¹_loc` topologies on `ball 0 R \ {0}` to a smooth `J`-holomorphic limit `u_inf` on
`ball 0 R`, and concentrate at least `δ_M` of energy at `0`, then there exists a **nonconstant**
smooth `J`-holomorphic sphere `v : S² → M` whose image contains `u_inf 0`. -/
theorem DarbouxAtlas.exists_connected_bubble_at_zero [BoundarylessManifold I' M]
    (A : DarbouxAtlas σ J) (htame : σ.Tames J)
    {δ_M C_M : ℝ} (hδ_M : 0 < δ_M) (hC_M : 0 < C_M)
    (hmean : ∀ {v : ℂ → M} {z₀ : ℂ} {r : ℝ}, 0 < r →
      ContMDiffOn 𝓘(ℝ, ℂ) I' ∞ v (ball z₀ r) →
      (∀ z ∈ ball z₀ r, IsPseudoholomorphicAt complexAlmostComplexStructure J v z) →
      IntegrableOn (complexAreaDensity σ v) (ball z₀ r) →
      (∫ z in ball z₀ r, complexAreaDensity σ v z) < δ_M →
      r ^ 2 * complexAreaDensity σ v z₀ ≤ C_M * ∫ z in ball z₀ r, complexAreaDensity σ v z)
    {R E : ℝ} (hR : 0 < R)
    {u : ℕ → ℂ → M} {u_inf : ℂ → M}
    (hu_sm : ∀ k, ContMDiffOn 𝓘(ℝ, ℂ) I' ∞ (u k) (ball (0 : ℂ) R))
    (hu_hol : ∀ k, ∀ z ∈ ball (0 : ℂ) R,
      IsPseudoholomorphicAt complexAlmostComplexStructure J (u k) z)
    (hu_int : ∀ k, IntegrableOn (complexAreaDensity σ (u k)) (ball (0 : ℂ) R))
    (hE_bd : ∀ k, ∫ z in ball (0 : ℂ) R, complexAreaDensity σ (u k) z ≤ E)
    (hu_inf_sm : ContMDiffOn 𝓘(ℝ, ℂ) I' ∞ u_inf (ball (0 : ℂ) R))
    (hu_inf_hol : ∀ z ∈ ball (0 : ℂ) R,
      IsPseudoholomorphicAt complexAlmostComplexStructure J u_inf z)
    (hco : ∀ K, IsCompact K → K ⊆ ball (0 : ℂ) R \ {0} →
      ∀ V, IsOpen V → MapsTo u_inf K V → ∀ᶠ k in atTop, MapsTo (u k) K V)
    (hL1 : ∀ K, IsCompact K → K ⊆ ball (0 : ℂ) R \ {0} →
      Tendsto (fun k ↦ ∫ z in K, |complexAreaDensity σ (u k) z - complexAreaDensity σ u_inf z|)
        atTop (𝓝 0))
    (hconc : ∀ ε > 0, ∀ᶠ k in atTop,
      δ_M ≤ ∫ z in ball (0 : ℂ) ε ∩ ball (0 : ℂ) R, complexAreaDensity σ (u k) z) :
    ∃ (v : S² → M), ContMDiff (𝓡 2) I' ∞ v ∧
      IsPseudoholomorphic
        isSymplectic_sphereAreaForm.isNondegenerate.polarComplexStructure J v ∧
      (¬ ∀ x y, v x = v y) ∧
      u_inf 0 ∈ Set.range v := by
  obtain ⟨δ_neck, hδ_neck, _, hC_osc_pos, hneck_dec⟩ :=
    A.neck_energy_decay_and_oscillation htame
  let β : ℝ := 2 * A.cTame / (1 + A.boundJ) ^ 2
  let C_osc : ℝ := (4 / β + 4 * Real.pi) * (1 + A.boundJ) * √(32 / Real.pi)
  let η : ℝ := min (δ_M / 4) (δ_neck / 4)
  have hη_pos : 0 < η := lt_min (by positivity) (by positivity)
  have hη_δM : η ≤ δ_M / 4 := min_le_left _ _
  have hη_neck : η ≤ δ_neck / 4 := min_le_right _ _
  suffices hstrong : ∀ N : ℕ, ∀ {R E : ℝ} (_hR : 0 < R) (_hE_lt : E < (N : ℝ) * (δ_M / 2))
      {u : ℕ → ℂ → M} {u_inf : ℂ → M}
      (_hu_sm : ∀ k, ContMDiffOn 𝓘(ℝ, ℂ) I' ∞ (u k) (ball (0 : ℂ) R))
      (_hu_hol : ∀ k, ∀ z ∈ ball (0 : ℂ) R,
        IsPseudoholomorphicAt complexAlmostComplexStructure J (u k) z)
      (_hu_int : ∀ k, IntegrableOn (complexAreaDensity σ (u k)) (ball (0 : ℂ) R))
      (_hE_bd : ∀ k, ∫ z in ball (0 : ℂ) R, complexAreaDensity σ (u k) z ≤ E)
      (_hu_inf_sm : ContMDiffOn 𝓘(ℝ, ℂ) I' ∞ u_inf (ball (0 : ℂ) R))
      (_hu_inf_hol : ∀ z ∈ ball (0 : ℂ) R,
        IsPseudoholomorphicAt complexAlmostComplexStructure J u_inf z)
      (_hco : ∀ K, IsCompact K → K ⊆ ball (0 : ℂ) R \ {0} →
        ∀ V, IsOpen V → MapsTo u_inf K V → ∀ᶠ k in atTop, MapsTo (u k) K V)
      (_hL1 : ∀ K, IsCompact K → K ⊆ ball (0 : ℂ) R \ {0} →
        Tendsto (fun k ↦ ∫ z in K, |complexAreaDensity σ (u k) z - complexAreaDensity σ u_inf z|)
          atTop (𝓝 0))
      (_hconc : ∀ ε > 0, ∀ᶠ k in atTop,
        δ_M ≤ ∫ z in ball (0 : ℂ) ε ∩ ball (0 : ℂ) R, complexAreaDensity σ (u k) z),
      ∃ (v : S² → M), ContMDiff (𝓡 2) I' ∞ v ∧
        IsPseudoholomorphic
          isSymplectic_sphereAreaForm.isNondegenerate.polarComplexStructure J v ∧
        (¬ ∀ x y, v x = v y) ∧ u_inf 0 ∈ Set.range v by
    obtain ⟨N, hN⟩ := exists_nat_gt (E / (δ_M / 2))
    exact hstrong N hR ((div_lt_iff₀ (half_pos hδ_M)).mp hN) hu_sm hu_hol hu_int hE_bd
      hu_inf_sm hu_inf_hol hco hL1 hconc
  intro N
  induction N using Nat.strong_induction_on with
  | ind N ih =>
    intro R E hR hE_lt u u_inf hu_sm hu_hol hu_int hE_bd hu_inf_sm hu_inf_hol hco hL1 hconc
    have hnn_u : ∀ k, ∀ z ∈ ball (0 : ℂ) R, 0 ≤ complexAreaDensity σ (u k) z := fun k z hz ↦
      complexAreaDensity_nonneg_of_isPseudoholomorphicAt htame (hu_hol k z hz)
    have hE_ge_δ : δ_M ≤ E := by
      obtain ⟨k, hk⟩ := (hconc R hR).exists
      rw [inter_self] at hk
      exact hk.trans (hE_bd k)
    obtain ⟨m, i₀, ε₀, ψ₁, c, lam, hm_ge, hε₀_pos, h4ε₀_R, hψ₁_mono, h2ε₀_ch, hψ₁_lim,
      hc_cb, hlam_pos, hlam_lt, hlam_ge, hlam_min, hc_lim, hlam_lim, hneck_lt⟩ :=
      exists_concentrating_mass_and_scale A htame hδ_M hδ_neck hR hu_sm hu_hol hu_int hE_bd
        hu_inf_sm hu_inf_hol hL1 hconc
    let u₁ : ℕ → ℂ → M := fun k ↦ u (ψ₁ k)
    obtain ⟨φ, Z', w_inf, hφ_mono, hZ'_cb, hw_inf_sm, hw_inf_hol, hw_inf_int,
      hZ'_conc, hw_conv⟩ :=
      A.exists_rescaled_plane_limit htame hδ_M hC_M hmean hε₀_pos (by linarith) (by linarith)
        (fun k ↦ hu_sm _) (fun k ↦ hu_hol _) (fun k ↦ hu_int _) (fun k ↦ hE_bd _)
        hlam_pos hc_lim hlam_lim (Eventually.of_forall hneck_lt)
    let w : ℕ → ℂ → M := fun k z ↦ u₁ (φ k) (c (φ k) + (lam (φ k) : ℂ) * z)
    obtain ⟨v, hv_sm, hv_hol, hv_eq⟩ :=
      A.exists_sphere_compactification_of_plane htame hw_inf_sm hw_inf_hol hw_inf_int
    have hco₁ : ∀ K, IsCompact K → K ⊆ ball (0 : ℂ) R \ {0} →
        ∀ V, IsOpen V → MapsTo u_inf K V → ∀ᶠ k in atTop, MapsTo (u₁ (φ k)) K V :=
      fun K hK hKD V hV hmaps ↦
        (hψ₁_mono.comp hφ_mono).tendsto_atTop.eventually (hco K hK hKD V hV hmaps)
    have hopen_u0 : IsOpen ((A.ψ i₀).source ∩ (A.ψ i₀) ⁻¹' ball 0 (A.r i₀)) :=
      (A.ψ i₀).toOpenPartialHomeomorph.continuousOn_toFun.isOpen_inter_preimage
        (A.ψ i₀).open_source isOpen_ball
    -- Apply neck trapping + exponential decay/oscillation on `{2 * lam_k ≤ |z - c_k| ≤ ε₀}`.
    have hneck_app : ∀ S : ℝ, 4 ≤ S → ∀ᶠ k in atTop,
        let a := 2 * lam (φ k)
        (∀ z, a ≤ ‖z - c (φ k)‖ → ‖z - c (φ k)‖ ≤ ε₀ →
          u₁ (φ k) z ∈ (A.ψ i₀).source ∧ ‖A.ψ i₀ (u₁ (φ k) z)‖ < 3 * A.r i₀) ∧
        (∫ z in {z | S * a ≤ ‖z - c (φ k)‖ ∧ ‖z - c (φ k)‖ ≤ ε₀ / S},
          complexAreaDensity σ (u₁ (φ k)) z) ≤
          (A.boundJ / A.cTame) * Real.exp (-β * Real.log S) * η ∧
        (∀ z₁ z₂, 2 * S * a ≤ ‖z₁ - c (φ k)‖ → ‖z₁ - c (φ k)‖ ≤ ε₀ / (2 * S) →
          2 * S * a ≤ ‖z₂ - c (φ k)‖ → ‖z₂ - c (φ k)‖ ≤ ε₀ / (2 * S) →
          ‖A.ψ i₀ (u₁ (φ k) z₁) - A.ψ i₀ (u₁ (φ k) z₂)‖ ≤
            C_osc * √(Real.exp (-β * Real.log S) * (η / A.cTame))) := by
      intro S hS
      have hbase_lim : Tendsto (fun k ↦ u₁ (φ k) (c (φ k) + (ε₀ : ℂ))) atTop
          (𝓝 (u_inf (ε₀ : ℂ))) := by
        have hp_lim : Tendsto (fun k ↦ c (φ k) + (ε₀ : ℂ)) atTop (𝓝 (ε₀ : ℂ)) := by
          simpa using (hc_lim.comp hφ_mono.tendsto_atTop).add tendsto_const_nhds
        have hε₀_mem : (ε₀ : ℂ) ∈ ball (0 : ℂ) R \ {0} :=
          ⟨by rw [mem_ball, dist_zero_right, Complex.norm_real,
                Real.norm_of_nonneg hε₀_pos.le]; linarith,
            Complex.ofReal_ne_zero.mpr hε₀_pos.ne'⟩
        exact tendsto_apply_of_compact_mapsTo (isOpen_ball.sdiff isClosed_singleton)
          (hu_inf_sm.continuousOn.mono sdiff_subset) hco₁ hε₀_mem hp_lim
      have hbase_ev : ∀ᶠ k in atTop,
          u₁ (φ k) (c (φ k) + (ε₀ : ℂ)) ∈ (A.ψ i₀).source ∧
            ‖A.ψ i₀ (u₁ (φ k) (c (φ k) + (ε₀ : ℂ)))‖ < A.r i₀ := by
        have hmem := h2ε₀_ch (ε₀ : ℂ) (by
          rw [mem_closedBall, dist_zero_right, Complex.norm_real, Real.norm_of_nonneg hε₀_pos.le]
          linarith)
        have hev := hbase_lim.eventually (hopen_u0.mem_nhds ⟨hmem.1, by
          simpa [mem_ball, dist_zero_right] using hmem.2⟩)
        exact hev.mono fun k hk ↦ ⟨hk.1, by simpa [mem_ball, dist_zero_right] using hk.2⟩
      have hlam_small : ∀ᶠ k in atTop, 4 * S ^ 2 * (2 * lam (φ k)) ≤ ε₀ := by
        have hpos : 0 < ε₀ / (8 * S ^ 2) := by positivity
        have hev := Metric.tendsto_nhds.1 (hlam_lim.comp hφ_mono.tendsto_atTop)
          (ε₀ / (8 * S ^ 2)) hpos
        exact hev.mono fun k hk ↦ by
          simp only [Function.comp_apply, Real.dist_eq, sub_zero,
            abs_of_pos (hlam_pos (φ k))] at hk
          have h1 := (lt_div_iff₀ (by positivity : 0 < 8 * S ^ 2)).mp hk
          linarith
      filter_upwards [hbase_ev, hlam_small] with k hbase hls
      let a := 2 * lam (φ k)
      have ha_pos : 0 < a := mul_pos two_pos (hlam_pos (φ k))
      let Ω_k := {z : ℂ | a / 2 < ‖z - c (φ k)‖ ∧ ‖z - c (φ k)‖ < 2 * ε₀}
      have hΩ_sub_nk : Ω_k ⊆ ball (c (φ k)) (2 * ε₀) \ ball (c (φ k)) (lam (φ k)) := fun z hz ↦ by
        refine ⟨by simpa [mem_ball, dist_eq_norm] using hz.2, ?_⟩
        rw [mem_ball, dist_eq_norm, not_lt]
        have : a / 2 = lam (φ k) := by dsimp [a]; ring
        linarith [hz.1]
      have hnk_sub_R : ball (c (φ k)) (2 * ε₀) \ ball (c (φ k)) (lam (φ k)) ⊆ ball (0 : ℂ) R :=
        fun z hz ↦ by
          rw [mem_ball, dist_zero_right]
          have h1 : ‖z - c (φ k)‖ < 2 * ε₀ := by simpa [mem_ball, dist_eq_norm] using hz.1
          have h2 : ‖c (φ k)‖ ≤ ε₀ / 2 := by
            simpa [mem_closedBall, dist_zero_right] using hc_cb (φ k)
          have htri : ‖z‖ ≤ ‖z - c (φ k)‖ + ‖c (φ k)‖ := by
            simpa [sub_add_cancel] using norm_add_le (z - c (φ k)) (c (φ k))
          linarith
      have hΩ_sub_R : Ω_k ⊆ ball (0 : ℂ) R := hΩ_sub_nk.trans hnk_sub_R
      have hE_k_lt_η : ∫ z in Ω_k, complexAreaDensity σ (u₁ (φ k)) z < η := by
        have hle := setIntegral_mono_set ((hu_int (ψ₁ (φ k))).mono_set hnk_sub_R)
          (ae_restrict_of_forall_mem (measurableSet_ball.diff measurableSet_ball) fun z hz ↦
            hnn_u (ψ₁ (φ k)) z (hnk_sub_R hz)) hΩ_sub_nk.eventuallySubset
        exact hle.trans_lt (hneck_lt (φ k))
      have hres := hneck_dec ha_pos hS hls ((hu_sm (ψ₁ (φ k))).mono hΩ_sub_R)
        (fun z h1 h2 ↦ hu_hol (ψ₁ (φ k)) z (hΩ_sub_R ⟨h1, h2⟩))
        ((hu_int (ψ₁ (φ k))).mono_set hΩ_sub_R)
        (hE_k_lt_η.trans (by linarith)) hbase.1 hbase.2
      refine ⟨hres.1, ?_, fun z₁ z₂ h1a h1b h2a h2b ↦ ?_⟩
      · have hfac_nn : 0 ≤ (A.boundJ / A.cTame) * Real.exp (-β * Real.log S) :=
          mul_nonneg (div_nonneg (by linarith [A.hM_J]) A.hc_tame.le) (Real.exp_pos _).le
        exact hres.2.1.trans (mul_le_mul_of_nonneg_left hE_k_lt_η.le hfac_nn)
      · refine (hres.2.2 z₁ z₂ h1a h1b h2a h2b).trans ?_
        refine mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) hC_osc_pos.le
        exact mul_le_mul_of_nonneg_left
          (div_le_div_of_nonneg_right hE_k_lt_η.le A.hc_tame.le) (Real.exp_pos _).le
    have hsp_eq : v southPole = u_inf 0 :=
      sphere_southPole_eq_of_neck_decay A hε₀_pos h4ε₀_R i₀ hφ_mono hlam_pos hc_lim hlam_lim
        hu_inf_sm h2ε₀_ch hco₁ hZ'_cb hw_conv hv_sm hv_eq hneck_app
    by_cases hv_const : ∀ x y : S², v x = v y
    · -- Case 2: `v` (and `w_inf`) is constant; `2 ≤ Z'.card`, so recurse with `E - δ_M`.
      have hw_const : ∀ z : ℂ, w_inf z = u_inf 0 := fun z ↦ by
        rw [← hv_eq z, hv_const (stereoSphere z) southPole, hsp_eq]
      have hdens_zero : ∀ z : ℂ, complexAreaDensity σ w_inf z = 0 := fun z ↦ by
        have hfn : w_inf = fun _ ↦ u_inf 0 := funext hw_const
        rw [hfn, complexAreaDensity_def, mfderiv_const, SmoothBundleForm.eval₂_apply]
        exact (σ.1 (u_inf 0)).map_coord_zero (0 : Fin 2) rfl
      have hZ'_ge2 : 2 ≤ Z'.card :=
        two_le_card_bubbling_of_const_limit A htame hε₀_pos h4ε₀_R hη_pos (by linarith) hφ_mono
          (fun k ↦ hu_sm _) (fun k ↦ hu_hol _) (fun k ↦ hu_int _) hu_inf_hol hψ₁_lim hc_cb
          hlam_pos hlam_lt hlam_ge hlam_min hc_lim hlam_lim hZ'_cb hw_inf_sm hw_const hw_conv
          (fun S hS ↦ (hneck_app S hS).mono fun k hk ↦ hk.2.1)
      obtain ⟨z₁, hz₁, z₂, hz₂, hne⟩ := Finset.one_lt_card.mp (by omega : 1 < Z'.card)
      have hr'_ex : ∃ r' : ℝ, 0 < r' ∧ r' ≤ 1 / 2 ∧ (∀ z ∈ Z', ball z r' ⊆ ball (0 : ℂ) 2) ∧
          ∀ a ∈ Z', ∀ b ∈ Z', a ≠ b → 2 * r' ≤ dist a b := by
        let S_dist : Finset ℝ :=
          ((Z' ×ˢ Z').filter fun p ↦ p.1 ≠ p.2).image fun p ↦ dist p.1 p.2
        have hS_ne : S_dist.Nonempty := ⟨dist z₁ z₂, Finset.mem_image.mpr
          ⟨(z₁, z₂), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hz₁, hz₂⟩, hne⟩, rfl⟩⟩
        let d₀ := S_dist.min' hS_ne
        have hd₀_pos : 0 < d₀ := by
          obtain ⟨⟨a, b⟩, hab, hEq⟩ := Finset.mem_image.mp (Finset.min'_mem S_dist hS_ne)
          dsimp only [d₀]
          rw [← hEq]; exact dist_pos.mpr (Finset.mem_filter.mp hab).2
        refine ⟨min (1 / 2) (d₀ / 2), lt_min (by positivity) (half_pos hd₀_pos), min_le_left _ _,
          fun z hz y hy ↦ ?_, fun a ha b hb hab ↦ ?_⟩
        · rw [mem_ball, dist_zero_right]
          have hz1 : ‖z‖ ≤ 1 := by simpa [mem_closedBall, dist_zero_right] using hZ'_cb hz
          have hyz : ‖y - z‖ < 1 / 2 :=
            lt_of_lt_of_le (by simpa [mem_ball, dist_eq_norm] using hy) (min_le_left _ _)
          have htri : ‖y‖ ≤ ‖y - z‖ + ‖z‖ := by
            simpa [sub_add_cancel] using norm_add_le (y - z) z
          linarith
        · have hle : d₀ ≤ dist a b := Finset.min'_le _ _ (Finset.mem_image.mpr
            ⟨(a, b), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨ha, hb⟩, hab⟩, rfl⟩)
          linarith [min_le_right (1 / 2) (d₀ / 2)]
      obtain ⟨r', hr', hr'_half, hball_sub2, hr'_sep⟩ := hr'_ex
      have hdisj12 : Disjoint (ball z₁ r') (ball z₂ r') :=
        ball_disjoint_ball (by linarith [hr'_sep z₁ hz₁ z₂ hz₂ hne])
      have hpunct1 : ball z₁ r' \ {z₁} ⊆ (Z' : Set ℂ)ᶜ := fun y hy hyZ ↦ by
        have hne_y : y ≠ z₁ := fun h ↦ hy.2 (mem_singleton_iff.mpr h)
        have hsep := hr'_sep y hyZ z₁ hz₁ hne_y
        have hlt : dist y z₁ < r' := by simpa [mem_ball] using hy.1
        linarith
      have hmap2 : ∀ k, ∀ y ∈ ball (0 : ℂ) 2,
          c (φ k) + (lam (φ k) : ℂ) * y ∈ ball (0 : ℂ) R := fun k y hy ↦ by
        rw [mem_ball, dist_zero_right] at hy ⊢
        have hck : ‖c (φ k)‖ ≤ ε₀ / 2 := by
          simpa [mem_closedBall, dist_zero_right] using hc_cb (φ k)
        have h1 : ‖(lam (φ k) : ℂ) * y‖ < ε₀ := by
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hlam_pos _).le]
          nlinarith [hlam_lt (φ k), hlam_pos (φ k), norm_nonneg y]
        have htri := norm_add_le (c (φ k)) ((lam (φ k) : ℂ) * y)
        linarith
      have hw_sm2 : ∀ k, ContMDiffOn 𝓘(ℝ, ℂ) I' ∞ (w k) (ball (0 : ℂ) 2) := fun k ↦
        (hu_sm (ψ₁ (φ k))).comp
          (contMDiff_iff_contDiff.mpr
            (contDiff_const.add (contDiff_const.mul contDiff_id))).contMDiffOn (hmap2 k)
      have hw_hol2 : ∀ k, ∀ y ∈ ball (0 : ℂ) 2,
          IsPseudoholomorphicAt complexAlmostComplexStructure J (w k) y := fun k y hy ↦ by
        have h1 := isPseudoholomorphicAt_comp_affine (lam := lam (φ k)) (z₀ := c (φ k))
          (w := y) (hu_hol (ψ₁ (φ k)) _ (by simpa [Complex.real_smul] using hmap2 k y hy))
        simpa [w, u₁, Complex.real_smul] using h1
      have hw_nn2 : ∀ k, ∀ y ∈ ball (0 : ℂ) 2, 0 ≤ complexAreaDensity σ (w k) y := fun k y hy ↦
        complexAreaDensity_nonneg_of_isPseudoholomorphicAt htame (hw_hol2 k y hy)
      have hw_int2 : ∀ k, IntegrableOn (complexAreaDensity σ (w k)) (ball (0 : ℂ) 2) ∧
          ∫ y in ball (0 : ℂ) 2, complexAreaDensity σ (w k) y ≤ E := by
        intro k
        have hsub_img : ball (c (φ k)) (lam (φ k) * 2) ⊆ ball (0 : ℂ) R := by
          rw [← image_affine_ball (c (φ k)) (hlam_pos (φ k))]
          rintro _ ⟨y, hy, rfl⟩
          simpa [Complex.real_smul] using hmap2 k y hy
        have hint : IntegrableOn (complexAreaDensity σ (w k)) (ball (0 : ℂ) 2) := by
          refine (integrableOn_and_setIntegral_le_of_compact_exhaustion (C := E) isOpen_ball
            (continuousOn_complexAreaDensity isOpen_ball (hw_sm2 k)) (hw_nn2 k)
            (by linarith : 0 ≤ E) fun K hK hKsub ↦ ?_).1
          have hK_img : (fun y : ℂ ↦ c (φ k) + (lam (φ k)) • y) '' K ⊆ ball (0 : ℂ) R := by
            rintro _ ⟨y, hy, rfl⟩
            simpa [Complex.real_smul] using hmap2 k y (hKsub hy)
          have h1 : ∫ y in K, complexAreaDensity σ (w k) y =
              ∫ z in (fun y : ℂ ↦ c (φ k) + (lam (φ k)) • y) '' K,
                complexAreaDensity σ (u₁ (φ k)) z := by
            rw [← setIntegral_sq_mul_comp_affine hK.measurableSet (c (φ k)) (hlam_pos (φ k))]
            refine setIntegral_congr_fun hK.measurableSet fun y hy ↦ ?_
            have hmd := (hu_hol (ψ₁ (φ k)) _
              (by simpa [Complex.real_smul] using hmap2 k y (hKsub hy))).mdifferentiableAt
            simpa [w, u₁, Complex.real_smul] using
              complexAreaDensity_comp_affine σ (z₀ := c (φ k)) (w := y) (lam := lam (φ k)) hmd
          rw [h1]
          exact (setIntegral_mono_set (hu_int (ψ₁ (φ k)))
            (ae_restrict_of_forall_mem measurableSet_ball (hnn_u (ψ₁ (φ k))))
            hK_img.eventuallySubset).trans (hE_bd (ψ₁ (φ k)))
        have harea : ∫ y in ball (0 : ℂ) 2, complexAreaDensity σ (w k) y =
            ∫ z in ball (c (φ k)) (lam (φ k) * 2), complexAreaDensity σ (u₁ (φ k)) z := by
          simpa [w, u₁, Complex.real_smul] using
            setIntegral_ball_complexAreaDensity_comp_affine σ (z₀ := c (φ k)) (R := 2)
              (hlam_pos (φ k)) (fun z hz ↦ (hu_hol (ψ₁ (φ k)) _ (hsub_img hz)).mdifferentiableAt)
        refine ⟨hint, ?_⟩
        rw [harea]
        exact (setIntegral_mono_set (hu_int (ψ₁ (φ k)))
          (ae_restrict_of_forall_mem measurableSet_ball (hnn_u (ψ₁ (φ k))))
          hsub_img.eventuallySubset).trans (hE_bd (ψ₁ (φ k)))
      have hconc2 : ∀ᶠ k in atTop, δ_M ≤ ∫ y in ball z₂ r', complexAreaDensity σ (w k) y := by
        have h1 := hZ'_conc z₂ hz₂ r' hr'
        rwa [inter_eq_left.mpr (hball_sub2 z₂ hz₂)] at h1
      obtain ⟨K₀, hK₀⟩ := eventually_atTop.mp hconc2
      let uShift : ℕ → ℂ → M := fun k z ↦ w (k + K₀) (z₁ + z)
      let uShift_inf : ℂ → M := fun _ ↦ u_inf 0
      have hshift_sub : ∀ z ∈ ball (0 : ℂ) r', z₁ + z ∈ ball z₁ r' := fun z hz ↦ by
        simpa [mem_ball, dist_eq_norm] using hz
      have huShift_sm : ∀ k, ContMDiffOn 𝓘(ℝ, ℂ) I' ∞ (uShift k) (ball (0 : ℂ) r') := fun k ↦
        (hw_sm2 (k + K₀)).comp
          (contMDiff_iff_contDiff.mpr (contDiff_const.add contDiff_id)).contMDiffOn
          fun z hz ↦ hball_sub2 z₁ hz₁ (hshift_sub z hz)
      have huShift_hol : ∀ k, ∀ z ∈ ball (0 : ℂ) r',
          IsPseudoholomorphicAt complexAlmostComplexStructure J (uShift k) z := fun k z hz ↦ by
        have h1 := isPseudoholomorphicAt_comp_affine (lam := (1 : ℝ)) (z₀ := z₁) (w := z)
          (by simpa using hw_hol2 (k + K₀) (z₁ + z) (hball_sub2 z₁ hz₁ (hshift_sub z hz)))
        simpa [uShift] using h1
      have huShift_dens : ∀ k, ∀ z ∈ ball (0 : ℂ) r',
          complexAreaDensity σ (uShift k) z = complexAreaDensity σ (w (k + K₀)) (z₁ + z) :=
        fun k z hz ↦ by
          have hmd := (hw_hol2 (k + K₀) (z₁ + z)
            (hball_sub2 z₁ hz₁ (hshift_sub z hz))).mdifferentiableAt
          have h1 := complexAreaDensity_comp_affine σ (z₀ := z₁) (w := z) (lam := (1 : ℝ))
            (by simpa using hmd)
          simpa [uShift] using h1
      have huShift_int : ∀ k, IntegrableOn (complexAreaDensity σ (uShift k)) (ball (0 : ℂ) r') := by
        intro k
        have hsm_big : ContMDiffOn 𝓘(ℝ, ℂ) I' ∞ (uShift k) (ball (0 : ℂ) (r' + 1 / 4)) := by
          refine (hw_sm2 (k + K₀)).comp
            (contMDiff_iff_contDiff.mpr (contDiff_const.add contDiff_id)).contMDiffOn fun z hz ↦ ?_
          rw [mem_ball, dist_zero_right] at hz
          rw [mem_preimage, mem_ball, dist_zero_right]
          have hz1 : ‖z₁‖ ≤ 1 := by simpa [mem_closedBall, dist_zero_right] using hZ'_cb hz₁
          have htri := norm_add_le z₁ z
          linarith
        exact (((continuousOn_complexAreaDensity isOpen_ball hsm_big).mono
          (closedBall_subset_ball (by linarith : r' < r' + 1 / 4))).integrableOn_compact
            (isCompact_closedBall _ _)).mono_set ball_subset_closedBall
      have hE'_bd : ∀ k, ∫ z in ball (0 : ℂ) r', complexAreaDensity σ (uShift k) z ≤ E - δ_M := by
        intro k
        have harea : ∫ z in ball (0 : ℂ) r', complexAreaDensity σ (uShift k) z =
            ∫ y in ball z₁ r', complexAreaDensity σ (w (k + K₀)) y := by
          have h1 := setIntegral_ball_complexAreaDensity_comp_affine σ (u := w (k + K₀))
            (z₀ := z₁) (lam := (1 : ℝ)) (R := r') one_pos
            (fun y hy ↦ (hw_hol2 (k + K₀) y
              (hball_sub2 z₁ hz₁ (by simpa using hy))).mdifferentiableAt)
          simpa [uShift] using h1
        rw [harea]
        have hunion_le : (∫ y in ball z₁ r', complexAreaDensity σ (w (k + K₀)) y) +
            ∫ y in ball z₂ r', complexAreaDensity σ (w (k + K₀)) y ≤ E := by
          rw [← setIntegral_union hdisj12 measurableSet_ball
            ((hw_int2 (k + K₀)).1.mono_set (hball_sub2 z₁ hz₁))
            ((hw_int2 (k + K₀)).1.mono_set (hball_sub2 z₂ hz₂))]
          exact (setIntegral_mono_set (hw_int2 (k + K₀)).1
            (ae_restrict_of_forall_mem measurableSet_ball (hw_nn2 (k + K₀)))
            (union_subset (hball_sub2 z₁ hz₁) (hball_sub2 z₂ hz₂)).eventuallySubset).trans
              (hw_int2 (k + K₀)).2
        have hge2 := hK₀ (k + K₀) (Nat.le_add_left K₀ k)
        linarith
      have huShift_inf_sm : ContMDiffOn 𝓘(ℝ, ℂ) I' ∞ uShift_inf (ball (0 : ℂ) r') :=
        contMDiffOn_const
      have huShift_inf_hol : ∀ z ∈ ball (0 : ℂ) r',
          IsPseudoholomorphicAt complexAlmostComplexStructure J uShift_inf z := fun z _ ↦ by
        simp [uShift_inf]
      have huShift_co : ∀ K, IsCompact K → K ⊆ ball (0 : ℂ) r' \ {0} →
          ∀ V, IsOpen V → MapsTo uShift_inf K V → ∀ᶠ k in atTop, MapsTo (uShift k) K V := by
        intro K hK hKsub V hV hmaps
        let K' : Set ℂ := (fun z : ℂ ↦ z₁ + z) '' K
        have hK'_comp : IsCompact K' := hK.image (continuous_const.add continuous_id)
        have hK'_sub : K' ⊆ (Z' : Set ℂ)ᶜ := by
          rintro _ ⟨z, hz, rfl⟩
          exact hpunct1 ⟨hshift_sub z (hKsub hz).1, fun h ↦ (hKsub hz).2 (by simpa using h)⟩
        have hmaps' : MapsTo w_inf K' V := by
          rintro _ ⟨z, hz, rfl⟩
          rw [hw_const]; exact hmaps hz
        have hev := (hw_conv K' hK'_comp hK'_sub).1 V hV hmaps'
        refine ((tendsto_add_atTop_nat K₀).eventually hev).mono fun k hk z hz ↦ ?_
        exact hk (mem_image_of_mem _ hz)
      have huShift_L1 : ∀ K, IsCompact K → K ⊆ ball (0 : ℂ) r' \ {0} →
          Tendsto (fun k ↦ ∫ z in K, |complexAreaDensity σ (uShift k) z -
            complexAreaDensity σ uShift_inf z|) atTop (𝓝 0) := by
        intro K hK hKsub
        let K' : Set ℂ := (fun z : ℂ ↦ z₁ + z) '' K
        have hK'_comp : IsCompact K' := hK.image (continuous_const.add continuous_id)
        have hK'_sub : K' ⊆ (Z' : Set ℂ)ᶜ := by
          rintro _ ⟨z, hz, rfl⟩
          exact hpunct1 ⟨hshift_sub z (hKsub hz).1, fun h ↦ (hKsub hz).2 (by simpa using h)⟩
        have hdens_uinf : ∀ z, complexAreaDensity σ uShift_inf z = 0 := fun z ↦ by
          rw [complexAreaDensity_def, mfderiv_const, SmoothBundleForm.eval₂_apply]
          exact (σ.1 (u_inf 0)).map_coord_zero (0 : Fin 2) rfl
        have heq_int : ∀ k, ∫ z in K, |complexAreaDensity σ (uShift k) z -
              complexAreaDensity σ uShift_inf z| =
            ∫ y in K', |complexAreaDensity σ (w (k + K₀)) y -
              complexAreaDensity σ w_inf y| := fun k ↦ by
          have h1 := setIntegral_sq_mul_comp_affine
            (f := fun y ↦ |complexAreaDensity σ (w (k + K₀)) y - complexAreaDensity σ w_inf y|)
            hK.measurableSet z₁ one_pos
          simp only [one_pow, one_mul, one_smul] at h1
          rw [← h1]
          exact setIntegral_congr_fun hK.measurableSet fun z hz ↦ by
            rw [huShift_dens k z (hKsub hz).1, hdens_uinf z, hdens_zero (z₁ + z)]
        simp_rw [heq_int]
        exact (hw_conv K' hK'_comp hK'_sub).2.comp (tendsto_add_atTop_nat K₀)
      have huShift_conc : ∀ ε > 0, ∀ᶠ k in atTop,
          δ_M ≤ ∫ z in ball (0 : ℂ) ε ∩ ball (0 : ℂ) r', complexAreaDensity σ (uShift k) z := by
        intro ε hε
        let ρ := min ε r'
        have hρ : 0 < ρ := lt_min hε hr'
        have hinter : ball (0 : ℂ) ε ∩ ball (0 : ℂ) r' = ball (0 : ℂ) ρ := by
          ext z; simp [mem_ball, ρ, lt_min_iff]
        rw [hinter]
        have hev := (tendsto_add_atTop_nat K₀).eventually (hZ'_conc z₁ hz₁ ρ hρ)
        have hball_ρ : ball z₁ ρ ∩ ball (0 : ℂ) 2 = ball z₁ ρ :=
          inter_eq_left.mpr ((ball_subset_ball (min_le_right ε r')).trans (hball_sub2 z₁ hz₁))
        rw [hball_ρ] at hev
        refine hev.mono fun k hk ↦ ?_
        have harea : ∫ z in ball (0 : ℂ) ρ, complexAreaDensity σ (uShift k) z =
            ∫ y in ball z₁ ρ, complexAreaDensity σ (w (k + K₀)) y := by
          have h1 := setIntegral_ball_complexAreaDensity_comp_affine σ (u := w (k + K₀))
            (z₀ := z₁) (lam := (1 : ℝ)) (R := ρ) one_pos
            (fun y hy ↦ (hw_hol2 (k + K₀) y
              ((ball_subset_ball (min_le_right ε r')).trans (hball_sub2 z₁ hz₁)
                (by simpa only [one_mul] using hy))).mdifferentiableAt)
          simpa [uShift] using h1
        rwa [harea]
      have hN_pos : 1 ≤ N := by
        by_contra h0
        have hN0 : N = 0 := by omega
        rw [hN0] at hE_lt
        simp at hE_lt
        linarith
      have hE'_lt : E - δ_M < ((N - 1 : ℕ) : ℝ) * (δ_M / 2) := by
        rw [Nat.cast_sub hN_pos, Nat.cast_one]
        linarith
      obtain ⟨v', hv'_sm, hv'_hol, hv'_nc, hv'_mem⟩ :=
        ih (N - 1) (by omega) hr' hE'_lt huShift_sm huShift_hol huShift_int hE'_bd
          huShift_inf_sm huShift_inf_hol huShift_co huShift_L1 huShift_conc
      exact ⟨v', hv'_sm, hv'_hol, hv'_nc, hv'_mem⟩
    · -- Case 1: `v` is nonconstant, and `u_inf 0 = v southPole ∈ Set.range v`!
      exact ⟨v, hv_sm, hv_hol, hv_const, ⟨southPole, hsp_eq⟩⟩

end BubbleExtraction

end TauCeti

end
