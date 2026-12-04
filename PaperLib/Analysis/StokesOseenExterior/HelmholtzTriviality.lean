module

public import PaperLib.Analysis.StokesOseenExterior.ResolventSpaces

import PaperLib.Analysis.StokesOseenExterior.BoundaryFlattening
import PaperLib.Analysis.StokesOseenExterior.ExteriorSobolev
import PaperLib.Analysis.StokesOseenExterior.HarmonicDecay
import PaperLib.Analysis.StokesOseenExterior.NeumannBootstrap
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.Sobolev.W1p.Restriction
import TauCeti.Analysis.Sobolev.W1p.Zero

/-!
# Exterior Helmholtz Triviality (Conjunct 2)

This module proves Conjunct 2 of `exterior_sobolev_and_helmholtz_stokes_uniqueness`:
on a uniformly $C^{1,1}$ exterior domain $\Omega \subset \mathbb{R}^3$, if $w, Dp \in L^q(\Omega)^3$
($1 < q < \infty$) satisfy $w + Dp = 0$ a.e. and $w$ is the local weak limit in $L^q(\Omega_R)$ of
divergence-free zero-trace fields $v_n$, then $w = 0$ and $Dp = 0$ a.e. on $\Omega$.

## Main declarations

* `TauCeti.PDE.helmholtz_triviality_conjunct2`: Conjunct 2 of the exterior Helmholtz/Stokes
  megatheorem.
-/

open MeasureTheory Metric Set Filter Topology TopologicalSpace
open PaperLib.Analysis.StokesOseenExterior
open scoped ENNReal ContDiff Gradient InnerProductSpace Distributions

namespace TauCeti.PDE

public section

section GlobalNeumannTriviality

private lemma memLp_restrict_union' {E : Type*} [NormedAddCommGroup E]
    {f : Euclid3 → E} {p : ℝ≥0∞} {s t : Set Euclid3}
    (hs : MemLp f p (volume.restrict s)) (ht : MemLp f p (volume.restrict t)) :
    MemLp f p (volume.restrict (s ∪ t)) := by
  exact (memLp_add_measure.2 ⟨hs, ht⟩).mono_measure (Measure.restrict_union_le s t)


/-- Global $L^2(\Omega)$ integrability of a weak Neumann harmonic gradient $g \in L^q(\Omega)$
($1 < q < \infty$) on a uniformly $C^{1,1}$ exterior domain. -/
private theorem memLp_two_of_neumann_harmonic_real {Ω : Set Euclid3}
    (hΩ : IsExteriorCkHolderDomain 1 1 Ω) {q : ℝ} (hq1 : 1 < q)
    {u : Euclid3 → ℝ} {g : Euclid3 → Euclid3}
    (hu : HasWeakFDerivOn volume ⟨Ω, hΩ.isOpen⟩ u (fun x ↦ innerSL ℝ (g x)))
    (hg : MemLp g (ENNReal.ofReal q) (volume.restrict Ω))
    (hneum : ∀ φ : 𝓓((⊤ : Opens Euclid3), ℝ),
      ∫ x in Ω, ⟪g x, ∇ (φ : Euclid3 → ℝ) x⟫_ℝ = 0) :
    MemLp g 2 (volume.restrict Ω) := by
  have hneum_c1 : ∀ ψ : Euclid3 → ℝ, ContDiff ℝ 1 ψ → HasCompactSupport ψ →
      ∫ x in Ω, ⟪g x, ∇ ψ x⟫_ℝ = 0 :=
    fun ψ hψ hψc ↦ integral_inner_grad_eq_zero_of_contDiff_one hq1 hg hneum hψ hψc
  have hharm : WeaklyHarmonicOn volume ⟨Ω, hΩ.isOpen⟩ u :=
    weaklyHarmonicOn_of_integral_inner_grad_eq_zero hΩ.isOpen hu fun φ ↦ by
      rw [← setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ ?_]
      · exact hneum_c1 (φ : Euclid3 → ℝ) (φ.contDiff.of_le (by simp)) φ.hasCompactSupport
      · have hnot : x ∉ tsupport (φ : Euclid3 → ℝ) := fun hm ↦ hx (φ.tsupport_subset hm)
        have hev : (φ : Euclid3 → ℝ) =ᶠ[𝓝 x] 0 := by
          rw [Filter.EventuallyEq, Filter.eventually_iff_exists_mem]
          exact ⟨(tsupport (φ : Euclid3 → ℝ))ᶜ,
            (isClosed_tsupport _).isOpen_compl.mem_nhds hnot,
            fun y hy ↦ image_eq_zero_of_notMem_tsupport hy⟩
        have hfd0 : fderiv ℝ (φ : Euclid3 → ℝ) x = 0 :=
          hev.fderiv_eq.trans (fderiv_const_apply (0 : ℝ))
        simp [gradient, hfd0]
  obtain ⟨uH, _, _, R₀, C, hR₀_pos, hC_pos, hcompl_R₀,
      huH_harm, _, hgrad_ae, hgrad_decay, _⟩ :=
    exterior_harmonic_decay_real hΩ.isExteriorOpenSet hq1 hu hg hharm
  -- Far field: `g ∈ L²(Ω \ ball 0 (2 R₀))`.
  have hfar_sub : (ball (0 : Euclid3) (2 * R₀))ᶜ ⊆ Ω := fun x hx ↦
    hcompl_R₀ (by
      simp only [mem_compl_iff, mem_ball_zero_iff, mem_closedBall_zero_iff,
        not_lt, not_le] at hx ⊢
      linarith)
  have hgrad_cont_Ω : ContinuousOn (∇ uH) Ω :=
    (InnerProductSpace.toDual ℝ Euclid3).symm.continuous.comp_continuousOn
      ((huH_harm.contDiffOn.of_le
        (by norm_num : (1 : WithTop ℕ∞) ≤ 2)).continuousOn_fderiv_of_isOpen hΩ.isOpen le_rfl)
  have hfar_uH : MemLp (∇ uH) 2 (volume.restrict (ball (0 : Euclid3) (2 * R₀))ᶜ) :=
    memLp_two_compl_ball_of_norm_le_zpow_neg_two hR₀_pos hC_pos.le
      ((hgrad_cont_Ω.mono hfar_sub).aestronglyMeasurable isOpen_ball.isClosed_compl.measurableSet)
      hgrad_decay
  have hfar_g : MemLp g 2 (volume.restrict (ball (0 : Euclid3) (2 * R₀))ᶜ) :=
    hfar_uH.ae_eq (ae_restrict_of_ae_restrict_of_subset hfar_sub hgrad_ae)
  -- Near field: `g ∈ L²(Ω ∩ ball 0 (2 R₀))`.
  have hnear_g : MemLp g 2 (volume.restrict (Ω ∩ ball (0 : Euclid3) (2 * R₀))) := by
    by_cases hq2 : 2 ≤ q
    · have hfin : IsFiniteMeasure (volume.restrict (Ω ∩ ball (0 : Euclid3) (2 * R₀))) := ⟨by
        rw [Measure.restrict_apply_univ]
        exact (measure_mono inter_subset_right).trans_lt measure_ball_lt_top⟩
      have h2_mem : MemLp g (ENNReal.ofReal 2)
          (volume.restrict (Ω ∩ ball (0 : Euclid3) (2 * R₀))) :=
        (hg.mono_measure (Measure.restrict_mono inter_subset_left le_rfl)).mono_exponent
          (ENNReal.ofReal_le_ofReal hq2)
      rwa [show ENNReal.ofReal 2 = (2 : ℝ≥0∞) by norm_num] at h2_mem
    · push Not at hq2
      -- Compactness of `frontier Ω ⊆ Ωᶜ`.
      have hfr_sub : frontier Ω ⊆ Ωᶜ := by
        rw [hΩ.isOpen.frontier_eq]; exact sdiff_subset_compl _ _
      have hfr_comp : IsCompact (frontier Ω) :=
        hΩ.isExteriorOpenSet.isCompact_compl.of_isClosed_subset isClosed_frontier hfr_sub
      -- Cover `frontier Ω` by finitely many boundary charts where `g ∈ L²(Ω ∩ U_i)`.
      choose U hU_open hU_mem hU_L2 using fun z (hz : z ∈ frontier Ω) ↦
        exists_nhds_memLp_two_at_frontier hΩ hq1 hq2 hu hg hneum_c1 hz
      have hcov : frontier Ω ⊆ ⋃ z : frontier Ω, U z.1 z.2 := fun z hz ↦
        mem_iUnion.2 ⟨⟨z, hz⟩, hU_mem z hz⟩
      obtain ⟨F, hF_cov⟩ := hfr_comp.elim_finite_subcover
        (fun z : frontier Ω ↦ U z.1 z.2) (fun z ↦ hU_open z.1 z.2) hcov
      let W : Set Euclid3 := ⋃ z ∈ F, U z.1 z.2
      have hW_open : IsOpen W := isOpen_biUnion fun z _ ↦ hU_open z.1 z.2
      have hg_finset : ∀ S : Finset (frontier Ω),
          MemLp g 2 (volume.restrict (⋃ z ∈ S, (Ω ∩ U z.1 z.2))) := fun S ↦ by
        induction S using Finset.induction_on with
        | empty => simp
        | @insert a s _ ih =>
            have hbi : (⋃ z ∈ insert a s, Ω ∩ U z.1 z.2) =
                (Ω ∩ U a.1 a.2) ∪ (⋃ z ∈ s, Ω ∩ U z.1 z.2) := by
              ext x; simp
            rw [hbi]
            exact memLp_restrict_union' (hU_L2 a.1 a.2) ih
      have hg_W : MemLp g 2 (volume.restrict (Ω ∩ W)) := by
        have hEq : Ω ∩ W = ⋃ z ∈ F, (Ω ∩ U z.1 z.2) := by
          ext x; simp [W]
        rw [hEq]
        exact hg_finset F
      -- Compact interior piece `K = closure (Ω ∩ ball 0 (2 R₀)) \ W ⊆ Ω`.
      let K : Set Euclid3 := closure (Ω ∩ ball (0 : Euclid3) (2 * R₀)) \ W
      have hK_sub_clBall : K ⊆ closedBall (0 : Euclid3) (2 * R₀) :=
        sdiff_subset.trans (closure_minimal (inter_subset_right.trans ball_subset_closedBall)
          isClosed_closedBall)
      have hK_comp : IsCompact K :=
        (isCompact_closedBall (0 : Euclid3) (2 * R₀)).of_isClosed_subset
          (isClosed_closure.sdiff hW_open) hK_sub_clBall
      have hK_sub_Ω : K ⊆ Ω := fun x ⟨hxcl, hxnW⟩ ↦ by
        have hxclΩ : x ∈ closure Ω := closure_mono inter_subset_left hxcl
        by_contra hxnΩ
        have hxfr : x ∈ frontier Ω := by
          rw [hΩ.isOpen.frontier_eq]; exact ⟨hxclΩ, hxnΩ⟩
        exact hxnW (hF_cov hxfr)
      have hg_K : MemLp g 2 (volume.restrict K) := by
        have hK_fin : IsFiniteMeasure (volume.restrict K) := ⟨by
          rw [Measure.restrict_apply_univ]; exact hK_comp.measure_lt_top⟩
        have hbd : ∃ M : ℝ, ∀ x ∈ K, ‖∇ uH x‖ ≤ M := by
          by_cases hne : K.Nonempty
          · obtain ⟨x₀, _, hmax⟩ := hK_comp.exists_isMaxOn hne
              (continuous_norm.comp_continuousOn (hgrad_cont_Ω.mono hK_sub_Ω))
            exact ⟨‖∇ uH x₀‖, fun x hx ↦ hmax hx⟩
          · rw [not_nonempty_iff_eq_empty] at hne
            exact ⟨0, fun x hx ↦ by simp [hne] at hx⟩
        obtain ⟨M, hM⟩ := hbd
        have huH_K : MemLp (∇ uH) 2 (volume.restrict K) := by
          refine (memLp_const M).mono'
            ((hgrad_cont_Ω.mono hK_sub_Ω).aestronglyMeasurable hK_comp.isClosed.measurableSet) ?_
          filter_upwards [ae_restrict_mem hK_comp.isClosed.measurableSet] with x hx
          exact hM x hx
        exact huH_K.ae_eq (ae_restrict_of_ae_restrict_of_subset hK_sub_Ω hgrad_ae)
      have hsub_near : Ω ∩ ball (0 : Euclid3) (2 * R₀) ⊆ (Ω ∩ W) ∪ K := fun x hx ↦ by
        by_cases hxW : x ∈ W
        · exact Or.inl ⟨hx.1, hxW⟩
        · exact Or.inr ⟨subset_closure hx, hxW⟩
      exact (memLp_restrict_union' hg_W hg_K).mono_measure (Measure.restrict_mono hsub_near le_rfl)
  -- Combine near-field and far-field `L²` bounds.
  have hΩ_sub :
      Ω ⊆ (Ω ∩ ball (0 : Euclid3) (2 * R₀)) ∪ (ball (0 : Euclid3) (2 * R₀))ᶜ :=
    fun x hx ↦ by
      by_cases hb : x ∈ ball (0 : Euclid3) (2 * R₀)
      · exact Or.inl ⟨hx, hb⟩
      · exact Or.inr hb
  exact (memLp_restrict_union' hnear_g hfar_g).mono_measure (Measure.restrict_mono hΩ_sub le_rfl)

/-- Real scalar Neumann harmonic vanishing: on a uniformly $C^{1,1}$ exterior domain $\Omega$,
if $u$ has weak gradient $g \in L^q(\Omega)$ ($1 < q < \infty$) and
$\int_\Omega \langle g, \nabla \varphi \rangle = 0$ for all $\varphi \in \mathcal{D}(\mathbb{R}^3)$,
then $g = 0$ a.e. on $\Omega$. -/
private theorem neumann_harmonic_grad_eq_zero_real {Ω : Set Euclid3}
    (hΩ : IsExteriorCkHolderDomain 1 1 Ω) {q : ℝ} (hq1 : 1 < q)
    {u : Euclid3 → ℝ} {g : Euclid3 → Euclid3}
    (hu : HasWeakFDerivOn volume ⟨Ω, hΩ.isOpen⟩ u (fun x ↦ innerSL ℝ (g x)))
    (hg : MemLp g (ENNReal.ofReal q) (volume.restrict Ω))
    (hneum : ∀ φ : 𝓓((⊤ : Opens Euclid3), ℝ),
      ∫ x in Ω, ⟪g x, ∇ (φ : Euclid3 → ℝ) x⟫_ℝ = 0) :
    g =ᵐ[volume.restrict Ω] 0 := by
  -- Step 1: upgrade `g` to `L²(Ω)` and shift `u` into `L⁶(Ω)`.
  have hg2 : MemLp g 2 (volume.restrict Ω) :=
    memLp_two_of_neumann_harmonic_real hΩ hq1 hu hg hneum
  have h2eq : (2 : ℝ≥0∞) = ENNReal.ofReal 2 := by norm_num
  have hg2' : MemLp g (ENNReal.ofReal 2) (volume.restrict Ω) := by rwa [← h2eq]
  obtain ⟨_, _, hsob⟩ := exterior_sobolev_scalar_real hΩ (by norm_num : (1 : ℝ) < 2)
    (by norm_num : (2 : ℝ) < 3)
  obtain ⟨c, hu₁_6, _⟩ := hsob u g hu hg2'
  let u₁ : Euclid3 → ℝ := fun x ↦ u x - c
  have hu₁_wfd :
      HasWeakFDerivOn volume ⟨Ω, hΩ.isOpen⟩ u₁ (fun x ↦ innerSL ℝ (g x)) := by
    have hconst : HasWeakFDerivOn volume ⟨Ω, hΩ.isOpen⟩ (fun _ : Euclid3 ↦ c)
        (fun _ ↦ (0 : Euclid3 →L[ℝ] ℝ)) :=
      hasWeakFDerivOn_iff.2 fun v ↦ hasWeakLineDerivOn_const c
    exact (hu.sub hconst).congr_ae_deriv (ae_of_all _ fun _ ↦ sub_zero _)
  have h6eq : ENNReal.ofReal (3 * 2 / (3 - 2 : ℝ)) = 6 := by norm_num
  rw [h6eq] at hu₁_6
  -- Step 2: radial cutoffs `χ_n` (`R_n = R₀ + n + 1`) and energy identity.
  obtain ⟨R₀, hR₀_pos, hcompl_R₀⟩ := hΩ.isExteriorOpenSet.exists_closedBall_compl_subset
  obtain ⟨C_cut, hCcut0, hcut⟩ := exists_forall_contDiff_cutoff_closedBall (E := Euclid3)
  let _ : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
  have hEnergy : ∀ (R : ℝ), R₀ ≤ R →
      ∀ (χ : Euclid3 → ℝ), ContDiff ℝ ∞ χ →
        tsupport χ ⊆ closedBall (0 : Euclid3) ((3 / 2 : ℝ) * R) →
      ∫ x in Ω, χ x * ‖g x‖ ^ 2 = -∫ x in Ω, ⟪g x, u₁ x • ∇ χ x⟫_ℝ := by
    intro R hR χ hχ_cd hχ_supp
    have hR_pos : 0 < R := hR₀_pos.trans_le hR
    have hcompl_R : (closedBall (0 : Euclid3) R)ᶜ ⊆ Ω := fun x hx ↦
      hcompl_R₀ (fun hmem ↦ hx (closedBall_subset_closedBall hR hmem))
    let Ω2R : Opens Euclid3 :=
      ⟨truncatedDomain Ω (2 * R), isOpen_truncatedDomain hΩ.isOpen (2 * R)⟩
    have hΩ2R_fin : IsFiniteMeasure (volume.restrict (Ω2R : Set Euclid3)) := ⟨by
      rw [Measure.restrict_apply_univ]
      exact volume_truncatedDomain_lt_top Ω (2 * R)⟩
    have hu₁_2 : MemLp u₁ 2 (volume.restrict (Ω2R : Set Euclid3)) :=
      (hu₁_6.mono_measure
        (Measure.restrict_mono (truncatedDomain_subset Ω (2 * R)) le_rfl)).mono_exponent
        (by norm_num)
    have hg_2_loc : MemLp g 2 (volume.restrict (Ω2R : Set Euclid3)) :=
      hg2.mono_measure (Measure.restrict_mono (truncatedDomain_subset Ω (2 * R)) le_rfl)
    have hD_2_loc : MemLp (fun x ↦ innerSL ℝ (g x)) 2 (volume.restrict (Ω2R : Set Euclid3)) :=
      (InnerProductSpace.toDual ℝ Euclid3).toContinuousLinearMap.comp_memLp' hg_2_loc
    obtain ⟨w, hw_val, hw_grad⟩ :=
      W1p.exists_value_gradient_ae_eq_of_hasWeakFDerivOn hu₁_2 hD_2_loc
        (hu₁_wfd.mono (truncatedDomain_subset Ω (2 * R)))
    have hw_grad' : W1p.gradient w =ᵐ[volume.restrict (Ω2R : Set Euclid3)] g := by
      filter_upwards [hw_grad] with x hx
      rw [hx]
      exact (InnerProductSpace.toDual ℝ Euclid3).symm_apply_apply (g x)
    -- Approximate `w` in `W^{1,2}(Ω2R)` by restrictions of test functions `φ_n`.
    obtain ⟨r₀, M, hLip⟩ := hΩ.hasLipschitzBoundary
    have hdense := denseRange_restrictL_truncatedDomain (by omega) hLip hR_pos.le
      (by linarith : R < 2 * R) hcompl_R (p := (2 : ℝ≥0∞)) ENNReal.ofNat_ne_top
    have hmem_cl : w ∈ closure (range fun φ : 𝓓((⊤ : Opens Euclid3), ℝ) ↦
        W1p.restrictL (le_top : Ω2R ≤ ⊤) (W1p.ofTestFunctionₗ volume ⊤ 2 φ)) :=
      hdense w
    obtain ⟨φseq, hφ_lim⟩ := mem_closure_iff_seq_limit.1 hmem_cl
    choose ψseq hψseq using fun n ↦ (hφ_lim.1 n)
    have hlim_W : Tendsto (fun n ↦ W1p.restrictL (le_top : Ω2R ≤ ⊤)
        (W1p.ofTestFunctionₗ volume ⊤ 2 (ψseq n))) atTop (𝓝 w) := by
      simpa only [hψseq] using hφ_lim.2
    -- Each `χ * ψseq n` is a test function in `𝓓(⊤, ℝ)` with zero Neumann pairing.
    have hχ_cs : HasCompactSupport χ :=
      HasCompactSupport.of_support_subset_isCompact
        (isCompact_closedBall (0 : Euclid3) ((3 / 2 : ℝ) * R))
        ((subset_tsupport χ).trans hχ_supp)
    have hχ_grad_cont : Continuous (∇ χ) :=
      (InnerProductSpace.toDual ℝ Euclid3).symm.continuous.comp
        (hχ_cd.continuous_fderiv (by simp))
    have hχ_grad_cs : HasCompactSupport (∇ χ) :=
      HasCompactSupport.of_support_subset_isCompact hχ_cs.isCompact fun x hx ↦ by
        by_contra hnot
        have hev : χ =ᶠ[𝓝 x] 0 := by
          rw [Filter.EventuallyEq, Filter.eventually_iff_exists_mem]
          exact ⟨(tsupport χ)ᶜ, (isClosed_tsupport χ).isOpen_compl.mem_nhds hnot,
            fun y hy ↦ image_eq_zero_of_notMem_tsupport hy⟩
        exact hx (by simp [gradient, hev.fderiv_eq.trans (fderiv_const_apply (0 : ℝ))])
    have hχ_sub_ball : tsupport χ ⊆ ball (0 : Euclid3) (2 * R) :=
      hχ_supp.trans (closedBall_subset_ball (by linarith))
    have hχ_zero_off : ∀ x ∉ ball (0 : Euclid3) (2 * R), χ x = 0 := fun x hx ↦
      image_eq_zero_of_notMem_tsupport fun hmem ↦ hx (hχ_sub_ball hmem)
    have hgradχ_zero_off : ∀ x ∉ ball (0 : Euclid3) (2 * R), ∇ χ x = 0 := fun x hx ↦ by
      have hnot : x ∉ tsupport χ := fun hmem ↦ hx (hχ_sub_ball hmem)
      have hev : χ =ᶠ[𝓝 x] 0 := by
        rw [Filter.EventuallyEq, Filter.eventually_iff_exists_mem]
        exact ⟨(tsupport χ)ᶜ, (isClosed_tsupport χ).isOpen_compl.mem_nhds hnot,
          fun y hy ↦ image_eq_zero_of_notMem_tsupport hy⟩
      simp [gradient, hev.fderiv_eq.trans (fderiv_const_apply (0 : ℝ))]
    -- Bounded continuous functionals on `W^{1,2}(Ω2R)`:
    -- `L(v) = ∫_{Ω2R} ⟪g, χ • gradient v + value v • ∇ χ⟫`.
    let g_χ : Euclid3 → Euclid3 := fun x ↦ χ x • g x
    let g_dχ : Euclid3 → ℝ := fun x ↦ ⟪g x, ∇ χ x⟫_ℝ
    obtain ⟨Mχ, hMχ⟩ := hχ_cd.continuous.bounded_above_of_compact_support hχ_cs
    obtain ⟨Mgχ, hMgχ⟩ := hχ_grad_cont.bounded_above_of_compact_support hχ_grad_cs
    have hgχ_2 : MemLp g_χ 2 (volume.restrict (Ω2R : Set Euclid3)) := by
      refine (hg_2_loc.norm.const_mul Mχ).mono'
        (hχ_cd.continuous.aestronglyMeasurable.smul hg_2_loc.aestronglyMeasurable)
        (ae_of_all _ fun x ↦ ?_)
      simp only [g_χ, norm_smul]
      exact mul_le_mul_of_nonneg_right (hMχ x) (norm_nonneg _)
    have hgdχ_2 : MemLp g_dχ 2 (volume.restrict (Ω2R : Set Euclid3)) := by
      refine (hg_2_loc.norm.const_mul Mgχ).mono'
        (hg_2_loc.aestronglyMeasurable.inner hχ_grad_cont.aestronglyMeasurable)
        (ae_of_all _ fun x ↦ ?_)
      exact (norm_inner_le_norm _ _).trans (by
        rw [mul_comm]; exact mul_le_mul_of_nonneg_right (hMgχ x) (norm_nonneg _))
    let F : W1p volume Ω2R 2 → ℝ := fun v ↦
      ⟪hgχ_2.toLp g_χ, W1p.gradient v⟫_ℝ + ⟪hgdχ_2.toLp g_dχ, W1p.value v⟫_ℝ
    have hF_cont : Continuous F := by
      have h1 : Continuous (W1p.gradient : W1p volume Ω2R 2 → _) := by
        convert (W1p.gradientL (mu := volume) (Omega := Ω2R) (p := 2)).continuous
        funext v; exact (W1p.gradientL_apply v).symm
      have h2 : Continuous (W1p.value : W1p volume Ω2R 2 → _) := by
        convert (W1p.valueL (mu := volume) (Omega := Ω2R) (p := 2)).continuous
        funext v; exact (W1p.valueL_apply v).symm
      exact Continuous.add (Continuous.inner continuous_const h1)
        (Continuous.inner continuous_const h2)
    have hF_zero : ∀ n, F (W1p.restrictL (le_top : Ω2R ≤ ⊤)
        (W1p.ofTestFunctionₗ volume ⊤ 2 (ψseq n))) = 0 := fun n ↦ by
      let v_n :=
        W1p.restrictL (le_top : Ω2R ≤ ⊤) (W1p.ofTestFunctionₗ volume ⊤ 2 (ψseq n))
      have hv_ae :
          W1p.value v_n =ᵐ[volume.restrict (Ω2R : Set Euclid3)] (ψseq n : Euclid3 → ℝ) :=
        W1p.value_restrictL_ofTestFunctionₗ_ae le_top (ψseq n)
      have hgv_ae : W1p.gradient v_n =ᵐ[volume.restrict (Ω2R : Set Euclid3)]
          ∇ (ψseq n : Euclid3 → ℝ) :=
        (W1p.gradient_restrictL_ae le_top _).trans
          (ae_restrict_of_ae (W1p.gradient_ofTestFunctionₗ_top_ae (ψseq n)))
      have h1 : ⟪hgχ_2.toLp g_χ, W1p.gradient v_n⟫_ℝ =
          ∫ x in (Ω2R : Set Euclid3), ⟪g_χ x, ∇ (ψseq n : Euclid3 → ℝ) x⟫_ℝ := by
        rw [L2.inner_def]
        refine integral_congr_ae ?_
        filter_upwards [hgχ_2.coeFn_toLp, hgv_ae] with x hx1 hx2
        rw [hx1, hx2, real_inner_comm]
      have h2 : ⟪hgdχ_2.toLp g_dχ, W1p.value v_n⟫_ℝ =
          ∫ x in (Ω2R : Set Euclid3), g_dχ x * (ψseq n : Euclid3 → ℝ) x := by
        rw [L2.inner_def]
        refine integral_congr_ae ?_
        filter_upwards [hgdχ_2.coeFn_toLp, hv_ae] with x hx1 hx2
        rw [hx1, hx2, RCLike.inner_apply, conj_trivial, mul_comm]
      have hI1 : IntegrableOn (fun x ↦ ⟪g_χ x, ∇ (ψseq n : Euclid3 → ℝ) x⟫_ℝ)
          (Ω2R : Set Euclid3) volume := by
        have h := L2.integrable_inner (𝕜 := ℝ) (hgχ_2.toLp g_χ) (W1p.gradient v_n)
        refine h.congr ?_
        filter_upwards [hgχ_2.coeFn_toLp, hgv_ae] with x hx1 hx2
        rw [hx1, hx2, real_inner_comm]
      have hI2 : IntegrableOn (fun x ↦ g_dχ x * (ψseq n : Euclid3 → ℝ) x)
          (Ω2R : Set Euclid3) volume := by
        have h := L2.integrable_inner (𝕜 := ℝ) (hgdχ_2.toLp g_dχ) (W1p.value v_n)
        refine h.congr ?_
        filter_upwards [hgdχ_2.coeFn_toLp, hv_ae] with x hx1 hx2
        rw [hx1, hx2, RCLike.inner_apply, conj_trivial, mul_comm]
      let φn : 𝓓((⊤ : Opens Euclid3), ℝ) :=
        TestFunction.mk (fun x ↦ χ x * (ψseq n : Euclid3 → ℝ) x)
          (hχ_cd.mul (ψseq n).contDiff) hχ_cs.mul_right (subset_univ _)
      have hgrad_φn : ∀ x, ∇ (φn : Euclid3 → ℝ) x =
          χ x • ∇ (ψseq n : Euclid3 → ℝ) x +
            (ψseq n : Euclid3 → ℝ) x • ∇ χ x := fun x ↦ by
        have h1d := (hχ_cd.differentiable (by simp) x).hasFDerivAt
        have h2d := ((ψseq n).contDiff.differentiable (by simp) x).hasFDerivAt
        have hmul : HasFDerivAt (φn : Euclid3 → ℝ)
            (χ x • fderiv ℝ (ψseq n : Euclid3 → ℝ) x +
              (ψseq n : Euclid3 → ℝ) x • fderiv ℝ χ x) x := h1d.mul h2d
        change (InnerProductSpace.toDual ℝ Euclid3).symm
          (fderiv ℝ (φn : Euclid3 → ℝ) x) = _
        rw [hmul.fderiv, map_add, map_smul, map_smul]
        rfl
      have hF_eq : F v_n = ∫ x in Ω, ⟪g x, ∇ (φn : Euclid3 → ℝ) x⟫_ℝ := by
        change ⟪hgχ_2.toLp g_χ, W1p.gradient v_n⟫_ℝ +
          ⟪hgdχ_2.toLp g_dχ, W1p.value v_n⟫_ℝ = _
        rw [h1, h2, ← integral_add hI1 hI2]
        have hpt_eq : ∀ x, ⟪g_χ x, ∇ (ψseq n : Euclid3 → ℝ) x⟫_ℝ +
            g_dχ x * (ψseq n : Euclid3 → ℝ) x =
            ⟪g x, ∇ (φn : Euclid3 → ℝ) x⟫_ℝ := fun x ↦ by
          rw [hgrad_φn x, inner_add_right, inner_smul_right, inner_smul_right]
          simp [g_χ, g_dχ, mul_comm]
        simp_rw [hpt_eq]
        rw [← integral_indicator Ω2R.isOpen.measurableSet,
          ← integral_indicator hΩ.isOpen.measurableSet]
        congr 1; funext x
        by_cases hxΩ : x ∈ Ω
        · by_cases hxB : x ∈ ball (0 : Euclid3) (2 * R)
          · have hxtr : x ∈ (Ω2R : Set Euclid3) :=
              mem_truncatedDomain.2 ⟨hxΩ, mem_ball_zero_iff.1 hxB⟩
            rw [indicator_of_mem hxtr, indicator_of_mem hxΩ]
          · have h0 : ∇ (φn : Euclid3 → ℝ) x = 0 := by
              rw [hgrad_φn x, hχ_zero_off x hxB, hgradχ_zero_off x hxB]; simp
            rw [indicator_of_notMem
                (fun hmem : x ∈ (Ω2R : Set Euclid3) ↦
                  hxB (mem_ball_zero_iff.2 (mem_truncatedDomain.1 hmem).2)),
              indicator_of_mem hxΩ, h0, inner_zero_right]
        · rw [indicator_of_notMem
              (fun hmem : x ∈ (Ω2R : Set Euclid3) ↦ hxΩ (mem_truncatedDomain.1 hmem).1),
            indicator_of_notMem hxΩ]
      rw [hF_eq]
      exact hneum φn
    have hFw0 : F w = 0 :=
      tendsto_nhds_unique ((hF_cont.tendsto w).comp hlim_W)
        (by simpa only [Function.comp_def, hF_zero] using tendsto_const_nhds)
    have hw1 : ⟪hgχ_2.toLp g_χ, W1p.gradient w⟫_ℝ = ∫ x in Ω, χ x * ‖g x‖ ^ 2 := by
      rw [L2.inner_def]
      have hloc :
          ∫ x in (Ω2R : Set Euclid3), ⟪(hgχ_2.toLp g_χ) x, (W1p.gradient w) x⟫_ℝ =
          ∫ x in (Ω2R : Set Euclid3), χ x * ‖g x‖ ^ 2 := by
        refine integral_congr_ae ?_
        filter_upwards [hgχ_2.coeFn_toLp, hw_grad'] with x hx1 hx2
        rw [hx1, hx2, real_inner_comm]
        simp only [g_χ, inner_smul_right, real_inner_self_eq_norm_sq]
      rw [hloc, ← integral_indicator Ω2R.isOpen.measurableSet,
        ← integral_indicator hΩ.isOpen.measurableSet]
      congr 1; funext x
      by_cases hxΩ : x ∈ Ω
      · by_cases hxB : x ∈ ball (0 : Euclid3) (2 * R)
        · have hxtr : x ∈ (Ω2R : Set Euclid3) :=
            mem_truncatedDomain.2 ⟨hxΩ, mem_ball_zero_iff.1 hxB⟩
          rw [indicator_of_mem hxtr, indicator_of_mem hxΩ]
        · rw [indicator_of_notMem
              (fun hmem : x ∈ (Ω2R : Set Euclid3) ↦
                hxB (mem_ball_zero_iff.2 (mem_truncatedDomain.1 hmem).2)),
            indicator_of_mem hxΩ, hχ_zero_off x hxB, zero_mul]
      · rw [indicator_of_notMem
            (fun hmem : x ∈ (Ω2R : Set Euclid3) ↦ hxΩ (mem_truncatedDomain.1 hmem).1),
          indicator_of_notMem hxΩ]
    have hw2 : ⟪hgdχ_2.toLp g_dχ, W1p.value w⟫_ℝ =
        ∫ x in Ω, ⟪g x, u₁ x • ∇ χ x⟫_ℝ := by
      rw [L2.inner_def]
      have hloc : ∫ x in (Ω2R : Set Euclid3), ⟪(hgdχ_2.toLp g_dχ) x, (W1p.value w) x⟫_ℝ =
          ∫ x in (Ω2R : Set Euclid3), ⟪g x, u₁ x • ∇ χ x⟫_ℝ := by
        refine integral_congr_ae ?_
        filter_upwards [hgdχ_2.coeFn_toLp, hw_val] with x hx1 hx2
        rw [hx1, hx2, RCLike.inner_apply, conj_trivial, inner_smul_right]
      rw [hloc, ← integral_indicator Ω2R.isOpen.measurableSet,
        ← integral_indicator hΩ.isOpen.measurableSet]
      congr 1; funext x
      by_cases hxΩ : x ∈ Ω
      · by_cases hxB : x ∈ ball (0 : Euclid3) (2 * R)
        · have hxtr : x ∈ (Ω2R : Set Euclid3) :=
            mem_truncatedDomain.2 ⟨hxΩ, mem_ball_zero_iff.1 hxB⟩
          rw [indicator_of_mem hxtr, indicator_of_mem hxΩ]
        · rw [indicator_of_notMem
              (fun hmem : x ∈ (Ω2R : Set Euclid3) ↦
                hxB (mem_ball_zero_iff.2 (mem_truncatedDomain.1 hmem).2)),
            indicator_of_mem hxΩ, hgradχ_zero_off x hxB, smul_zero, inner_zero_right]
      · rw [indicator_of_notMem
            (fun hmem : x ∈ (Ω2R : Set Euclid3) ↦ hxΩ (mem_truncatedDomain.1 hmem).1),
          indicator_of_notMem hxΩ]
    change ⟪hgχ_2.toLp g_χ, W1p.gradient w⟫_ℝ +
      ⟪hgdχ_2.toLp g_dχ, W1p.value w⟫_ℝ = 0 at hFw0
    rw [hw1, hw2] at hFw0
    linarith
  -- Step 3: choose sequence of cutoffs `χ_n` for `R_n = R₀ + n + 1` and let `n → ∞`.
  let Rn : ℕ → ℝ := fun n ↦ R₀ + (n : ℝ) + 1
  have hRn_ge : ∀ n, R₀ ≤ Rn n := fun n ↦ by
    dsimp [Rn]; linarith [Nat.cast_nonneg (α := ℝ) n]
  have hRn_pos : ∀ n, 0 < Rn n := fun n ↦ hR₀_pos.trans_le (hRn_ge n)
  choose χ hχ_cd hχ_rng hχ_one hχ_supp hχ_grad _ using fun n ↦
    hcut (0 : Euclid3) (r := Rn n) (R := (3 / 2 : ℝ) * Rn n) (hRn_pos n).le
      (by linarith [hRn_pos n])
  -- LHS converges to `∫_Ω ‖g‖²` by dominated convergence.
  have hg_sq_int : Integrable (fun x ↦ ‖g x‖ ^ 2) (volume.restrict Ω) :=
    hg2.norm.integrable_sq
  have hLHS_lim : Tendsto (fun n ↦ ∫ x in Ω, χ n x * ‖g x‖ ^ 2) atTop
      (𝓝 (∫ x in Ω, ‖g x‖ ^ 2)) := by
    refine tendsto_integral_of_dominated_convergence (fun x ↦ ‖g x‖ ^ 2)
      (fun n ↦ ((hχ_cd n).continuous.aestronglyMeasurable.mul
        (hg2.aestronglyMeasurable.norm.pow 2)))
      hg_sq_int (fun n ↦ ae_of_all _ fun x ↦ ?_) (ae_of_all _ fun x ↦ ?_)
    · have h01 := hχ_rng n (mem_range_self x)
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg h01.1, abs_of_nonneg (sq_nonneg _)]
      exact mul_le_of_le_one_left (sq_nonneg _) h01.2
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [Filter.eventually_ge_atTop (Nat.ceil ‖x‖)] with n hn
      have hx_le : ‖x‖ ≤ Rn n := by
        have h1 : ‖x‖ ≤ (Nat.ceil ‖x‖ : ℝ) := Nat.le_ceil ‖x‖
        have h2 : (Nat.ceil ‖x‖ : ℝ) ≤ (n : ℝ) := Nat.cast_le.2 hn
        dsimp [Rn]; linarith
      rw [hχ_one n (by simpa [mem_closedBall_zero_iff] using hx_le), Pi.one_apply, one_mul]
  -- RHS converges to `0` via Hölder (`L² × L⁶ × L³`) on `B(0, 2 R_n) \ B(0, R_n)`.
  have hvol_ball_1 : (volume (ball (0 : Euclid3) 1)).toReal ≥ 0 := ENNReal.toReal_nonneg
  let V1 : ℝ := (volume (ball (0 : Euclid3) 1)).toReal
  let U6 : ℝ := (∫ x in Ω, ‖u₁ x‖ ^ 6) ^ ((1 : ℝ) / 6)
  have hU6_nn : 0 ≤ U6 := Real.rpow_nonneg (integral_nonneg fun _ ↦ by positivity) _
  have hU6_pow6 : U6 ^ 6 = ∫ x in Ω, ‖u₁ x‖ ^ 6 := by
    have hnn : 0 ≤ ∫ x in Ω, ‖u₁ x‖ ^ 6 := integral_nonneg fun _ ↦ by positivity
    dsimp only [U6]
    rw [← Real.rpow_natCast _ 6, ← Real.rpow_mul hnn]
    norm_num
  have hRHS_bound : ∀ n, |∫ x in Ω, ⟪g x, u₁ x • ∇ (χ n) x⟫_ℝ| ≤
      (2 * C_cut * (2 * V1 ^ ((1 : ℝ) / 3)) * U6) *
        Real.sqrt (∫ x in Ω,
          (ball (0 : Euclid3) (Rn n))ᶜ.indicator (fun y ↦ ‖g y‖ ^ 2) x) := by
    intro n
    let A_n : Set Euclid3 := (ball (0 : Euclid3) (2 * Rn n)) \ ball (0 : Euclid3) (Rn n)
    have hAn_meas : MeasurableSet A_n := isOpen_ball.measurableSet.diff isOpen_ball.measurableSet
    have hgrad_zero_in : ∀ x ∈ ball (0 : Euclid3) (Rn n), ∇ (χ n) x = 0 := fun x hx ↦ by
      have hev : χ n =ᶠ[𝓝 x] fun _ ↦ (1 : ℝ) := by
        rw [Filter.EventuallyEq, Filter.eventually_iff_exists_mem]
        exact ⟨ball (0 : Euclid3) (Rn n), isOpen_ball.mem_nhds hx,
          fun y hy ↦ hχ_one n (ball_subset_closedBall hy)⟩
      simp [gradient, hev.fderiv_eq.trans (fderiv_const_apply (1 : ℝ))]
    have hgrad_zero_out : ∀ x ∉ ball (0 : Euclid3) (2 * Rn n), ∇ (χ n) x = 0 :=
      fun x hx ↦ by
      have hnot : x ∉ tsupport (χ n) := fun hmem ↦
        hx (closedBall_subset_ball (by linarith [hRn_pos n]) (hχ_supp n hmem))
      have hev : χ n =ᶠ[𝓝 x] 0 := by
        rw [Filter.EventuallyEq, Filter.eventually_iff_exists_mem]
        exact ⟨(tsupport (χ n))ᶜ, (isClosed_tsupport _).isOpen_compl.mem_nhds hnot,
          fun y hy ↦ image_eq_zero_of_notMem_tsupport hy⟩
      simp [gradient, hev.fderiv_eq.trans (fderiv_const_apply (0 : ℝ))]
    have hgrad_bd_n : ∀ x, ‖∇ (χ n) x‖ ≤ 2 * C_cut / Rn n := fun x ↦ by
      have h1 := hχ_grad n x
      have hgap : (3 / 2 : ℝ) * Rn n - Rn n = Rn n / 2 := by ring
      rw [hgap, div_div_eq_mul_div, mul_comm C_cut 2] at h1
      exact h1
    -- Pointwise bound using indicators on `B(0, R_n)^c` and `A_n`.
    let f1 : Euclid3 → ℝ := (ball (0 : Euclid3) (Rn n))ᶜ.indicator (fun x ↦ ‖g x‖)
    let f2 : Euclid3 → ℝ := A_n.indicator (fun x ↦ ‖u₁ x‖)
    have hf1_2 : MemLp f1 2 (volume.restrict Ω) :=
      hg2.norm.indicator isOpen_ball.isClosed_compl.measurableSet.nullMeasurableSet
    have hAn_vol : (volume.restrict Ω A_n).toReal ≤ (2 * Rn n) ^ 3 * V1 := by
      have hle : volume.restrict Ω A_n ≤ volume (ball (0 : Euclid3) (2 * Rn n)) :=
        (Measure.restrict_apply_le Ω A_n).trans (measure_mono sdiff_subset)
      have hball_vol : volume (ball (0 : Euclid3) (2 * Rn n)) =
          ENNReal.ofReal ((2 * Rn n) ^ 3) * volume (ball (0 : Euclid3) 1) := by
        have hpos : 0 < 2 * Rn n := by linarith [hRn_pos n]
        rw [Measure.addHaar_ball_of_pos volume (0 : Euclid3) hpos, finrank_euclideanSpace_fin]
      calc (volume.restrict Ω A_n).toReal
          ≤ (volume (ball (0 : Euclid3) (2 * Rn n))).toReal :=
            ENNReal.toReal_mono measure_ball_lt_top.ne hle
        _ = (ENNReal.ofReal ((2 * Rn n) ^ 3) * volume (ball (0 : Euclid3) 1)).toReal := by
            rw [hball_vol]
        _ = (2 * Rn n) ^ 3 * V1 := by
            have hnn : 0 ≤ (2 * Rn n) ^ 3 := by positivity
            rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hnn]
    have hf2_2 : MemLp f2 2 (volume.restrict Ω) := by
      have hfin : IsFiniteMeasure ((volume.restrict Ω).restrict A_n) := ⟨by
        rw [Measure.restrict_apply_univ]
        exact (Measure.restrict_apply_le Ω A_n).trans_lt
          ((measure_mono sdiff_subset).trans_lt measure_ball_lt_top)⟩
      rw [show f2 = A_n.indicator (fun x ↦ ‖u₁ x‖) from rfl,
        memLp_indicator_iff_restrict hAn_meas.nullMeasurableSet]
      exact (hu₁_6.norm.restrict A_n).mono_exponent (by norm_num)
    have hf2_2_le : Real.sqrt (∫ x in Ω, f2 x ^ 2) ≤
        ((2 * Rn n) * V1 ^ ((1 : ℝ) / 3)) * U6 := by
      have hcube : (∫ x in Ω, f2 x ^ 2) ^ 3 ≤
          ((volume.restrict Ω A_n).toReal) ^ 2 * (∫ x in Ω, ‖u₁ x‖ ^ 6) := by
        have hholder := MeasureTheory.integral_mul_le_Lp_mul_Lq_of_nonneg
          (p := (3 / 2 : ℝ)) (q := (3 : ℝ))
          (Real.holderConjugate_iff.2 ⟨by norm_num, by norm_num⟩)
          (ae_of_all _ fun x ↦ indicator_nonneg (fun _ _ ↦ zero_le_one) x)
          (ae_of_all _ fun x ↦ sq_nonneg ‖u₁ x‖)
          (f := A_n.indicator (fun _ : Euclid3 ↦ (1 : ℝ)))
          (g := fun x ↦ ‖u₁ x‖ ^ 2)
          (by
            have hfinA : volume.restrict Ω A_n ≠ (⊤ : ℝ≥0∞) :=
              ((Measure.restrict_apply_le Ω A_n).trans_lt
                ((measure_mono sdiff_subset).trans_lt measure_ball_lt_top)).ne
            exact memLp_indicator_const _ hAn_meas.nullMeasurableSet (1 : ℝ) (Or.inr hfinA))
          (by
            have hpow_rpow :
                MemLp (fun x ↦ ‖u₁ x‖ ^ (2 : ℝ)) (6 / 2) (volume.restrict Ω) :=
              hu₁_6.norm_rpow_div (2 : ℝ≥0∞)
            have h62 : (6 : ℝ≥0∞) / 2 = ENNReal.ofReal 3 := by
              rw [← ENNReal.ofReal_ofNat 6, ← ENNReal.ofReal_ofNat 2,
                ← ENNReal.ofReal_div_of_pos (by norm_num)]
              norm_num
            rw [h62] at hpow_rpow
            exact hpow_rpow.ae_eq (ae_of_all _ fun x ↦ by rw [Real.rpow_two]))
        have hlhs_eq : ∫ x in Ω, f2 x ^ 2 =
            ∫ x in Ω, A_n.indicator (fun _ ↦ (1 : ℝ)) x * ‖u₁ x‖ ^ 2 := by
          congr 1; funext x
          by_cases hx : x ∈ A_n <;> simp [f2, hx]
        rw [hlhs_eq]
        have h1 : (∫ x in Ω, (A_n.indicator (fun _ : Euclid3 ↦ (1 : ℝ)) x) ^ (3 / 2 : ℝ)) =
            (volume.restrict Ω A_n).toReal := by
          have hEq : (fun x ↦ (A_n.indicator (fun _ : Euclid3 ↦ (1 : ℝ)) x) ^ (3 / 2 : ℝ)) =
              A_n.indicator (fun _ ↦ (1 : ℝ)) := by
            funext x; by_cases hx : x ∈ A_n <;> simp [hx]
          rw [hEq, integral_indicator_const _ hAn_meas, smul_eq_mul, mul_one, Measure.real]
        have h2 :
            (∫ x in Ω, (‖u₁ x‖ ^ 2) ^ (3 : ℝ)) = ∫ x in Ω, ‖u₁ x‖ ^ 6 := by
          congr 1; funext x
          rw [← Real.rpow_natCast ‖u₁ x‖ 2, ← Real.rpow_mul (norm_nonneg _)]
          norm_num
        rw [h1, h2] at hholder
        have hnn1 : 0 ≤ (volume.restrict Ω A_n).toReal := ENNReal.toReal_nonneg
        have hnn2 : 0 ≤ ∫ x in Ω, ‖u₁ x‖ ^ 6 := integral_nonneg fun _ ↦ by positivity
        have hnn_lhs :
            0 ≤ ∫ x in Ω, A_n.indicator (fun _ ↦ (1 : ℝ)) x * ‖u₁ x‖ ^ 2 :=
          integral_nonneg fun x ↦ mul_nonneg (indicator_nonneg (fun _ _ ↦ zero_le_one) x)
            (sq_nonneg _)
        calc (∫ x in Ω, A_n.indicator (fun _ ↦ (1 : ℝ)) x * ‖u₁ x‖ ^ 2) ^ 3
            ≤ ((volume.restrict Ω A_n).toReal ^ (1 / (3 / 2 : ℝ)) *
                (∫ x in Ω, ‖u₁ x‖ ^ 6) ^ (1 / (3 : ℝ))) ^ 3 :=
              pow_le_pow_left₀ hnn_lhs hholder 3
          _ = ((volume.restrict Ω A_n).toReal ^ (2 / 3 : ℝ)) ^ 3 *
                ((∫ x in Ω, ‖u₁ x‖ ^ 6) ^ (1 / 3 : ℝ)) ^ 3 := by
              rw [mul_pow]; norm_num
          _ = (volume.restrict Ω A_n).toReal ^ 2 * (∫ x in Ω, ‖u₁ x‖ ^ 6) := by
              rw [← Real.rpow_natCast _ 3, ← Real.rpow_mul hnn1,
                ← Real.rpow_natCast _ 3, ← Real.rpow_mul hnn2]
              norm_num
      have hpow6 : (Real.sqrt (∫ x in Ω, f2 x ^ 2)) ^ 6 ≤
          (((2 * Rn n) * V1 ^ ((1 : ℝ) / 3)) * U6) ^ 6 := by
        have hLHS6 : (Real.sqrt (∫ x in Ω, f2 x ^ 2)) ^ 6 = (∫ x in Ω, f2 x ^ 2) ^ 3 := by
          rw [show (6 : ℕ) = 2 * 3 from rfl, pow_mul,
            Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _)]
        have hRHS6 : (((2 * Rn n) * V1 ^ ((1 : ℝ) / 3)) * U6) ^ 6 =
            ((2 * Rn n) ^ 3 * V1) ^ 2 * (∫ x in Ω, ‖u₁ x‖ ^ 6) := by
          rw [mul_pow, mul_pow, hU6_pow6]
          have hV6 : (V1 ^ ((1 : ℝ) / 3)) ^ 6 = V1 ^ 2 := by
            rw [← Real.rpow_natCast _ 6, ← Real.rpow_mul hvol_ball_1]
            norm_num
            rfl
          rw [hV6]; ring
        rw [hLHS6, hRHS6]
        exact hcube.trans (mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ ENNReal.toReal_nonneg hAn_vol 2)
          (integral_nonneg fun _ ↦ by positivity))
      have hRHS_nn : 0 ≤ ((2 * Rn n) * V1 ^ ((1 : ℝ) / 3)) * U6 :=
        mul_nonneg (mul_nonneg (by linarith [hRn_pos n]) (Real.rpow_nonneg hvol_ball_1 _)) hU6_nn
      exact le_of_pow_le_pow_left₀ (by norm_num) hRHS_nn hpow6
    -- Apply Cauchy--Schwarz (`L² × L²`) to bound `|∫_Ω ⟪g, u₁ • ∇ χ_n⟫|`.
    have hprod_int : Integrable (fun x ↦ f1 x * f2 x) (volume.restrict Ω) :=
      hf1_2.integrable_mul hf2_2
    have hpt_le : ∀ x,
        ‖⟪g x, u₁ x • ∇ (χ n) x⟫_ℝ‖ ≤ (2 * C_cut / Rn n) * (f1 x * f2 x) :=
      fun x ↦ by
      by_cases hx1 : x ∈ ball (0 : Euclid3) (Rn n)
      · rw [hgrad_zero_in x hx1, smul_zero, inner_zero_right, norm_zero]
        exact mul_nonneg (by positivity)
          (mul_nonneg (indicator_nonneg (fun _ _ ↦ norm_nonneg _) x)
            (indicator_nonneg (fun _ _ ↦ norm_nonneg _) x))
      · by_cases hx2 : x ∈ ball (0 : Euclid3) (2 * Rn n)
        · have hxA : x ∈ A_n := ⟨hx2, hx1⟩
          have hxC : x ∈ (ball (0 : Euclid3) (Rn n))ᶜ := hx1
          simp only [f1, f2, indicator_of_mem hxC, indicator_of_mem hxA]
          calc ‖⟪g x, u₁ x • ∇ (χ n) x⟫_ℝ‖
              ≤ ‖g x‖ * ‖u₁ x • ∇ (χ n) x‖ := norm_inner_le_norm _ _
            _ = ‖g x‖ * (‖u₁ x‖ * ‖∇ (χ n) x‖) := by rw [norm_smul]
            _ ≤ ‖g x‖ * (‖u₁ x‖ * (2 * C_cut / Rn n)) :=
                mul_le_mul_of_nonneg_left
                  (mul_le_mul_of_nonneg_left (hgrad_bd_n x) (norm_nonneg _)) (norm_nonneg _)
            _ = (2 * C_cut / Rn n) * (‖g x‖ * ‖u₁ x‖) := by ring
        · rw [hgrad_zero_out x hx2, smul_zero, inner_zero_right, norm_zero]
          exact mul_nonneg (by positivity)
            (mul_nonneg (indicator_nonneg (fun _ _ ↦ norm_nonneg _) x)
              (indicator_nonneg (fun _ _ ↦ norm_nonneg _) x))
    have hCS : ∫ x in Ω, f1 x * f2 x ≤
        Real.sqrt (∫ x in Ω, f1 x ^ 2) * Real.sqrt (∫ x in Ω, f2 x ^ 2) := by
      have hf1_2' : MemLp f1 (ENNReal.ofReal 2) (volume.restrict Ω) := by
        rwa [show ENNReal.ofReal 2 = (2 : ℝ≥0∞) by norm_num]
      have hf2_2' : MemLp f2 (ENNReal.ofReal 2) (volume.restrict Ω) := by
        rwa [show ENNReal.ofReal 2 = (2 : ℝ≥0∞) by norm_num]
      have h := MeasureTheory.integral_mul_le_Lp_mul_Lq_of_nonneg
        (p := (2 : ℝ)) (q := (2 : ℝ))
        (Real.holderConjugate_iff.2 ⟨by norm_num, by norm_num⟩)
        (ae_of_all _ fun x ↦ indicator_nonneg (fun _ _ ↦ norm_nonneg _) x)
        (ae_of_all _ fun x ↦ indicator_nonneg (fun _ _ ↦ norm_nonneg _) x)
        hf1_2' hf2_2'
      simpa only [Real.rpow_two, Real.sqrt_eq_rpow] using h
    have hf1_sq_eq : ∫ x in Ω, f1 x ^ 2 =
        ∫ x in Ω, (ball (0 : Euclid3) (Rn n))ᶜ.indicator (fun y ↦ ‖g y‖ ^ 2) x := by
      congr 1; funext x
      by_cases hx : x ∈ (ball (0 : Euclid3) (Rn n))ᶜ <;> simp [f1, hx]
    calc |∫ x in Ω, ⟪g x, u₁ x • ∇ (χ n) x⟫_ℝ|
        = ‖∫ x in Ω, ⟪g x, u₁ x • ∇ (χ n) x⟫_ℝ‖ := (Real.norm_eq_abs _).symm
      _ ≤ ∫ x in Ω, ‖⟪g x, u₁ x • ∇ (χ n) x⟫_ℝ‖ :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ x in Ω, (2 * C_cut / Rn n) * (f1 x * f2 x) :=
          integral_mono_of_nonneg (ae_of_all _ fun _ ↦ norm_nonneg _)
            (hprod_int.const_mul _) (ae_of_all _ hpt_le)
      _ = (2 * C_cut / Rn n) * ∫ x in Ω, f1 x * f2 x := integral_const_mul _ _
      _ ≤ (2 * C_cut / Rn n) *
            (Real.sqrt (∫ x in Ω, f1 x ^ 2) * Real.sqrt (∫ x in Ω, f2 x ^ 2)) :=
          mul_le_mul_of_nonneg_left hCS (by positivity)
      _ ≤ (2 * C_cut / Rn n) * (Real.sqrt (∫ x in Ω, f1 x ^ 2) *
            (((2 * Rn n) * V1 ^ ((1 : ℝ) / 3)) * U6)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hf2_2_le (Real.sqrt_nonneg _)) (by positivity)
      _ = (2 * C_cut * (2 * V1 ^ ((1 : ℝ) / 3)) * U6) *
            Real.sqrt (∫ x in Ω,
              (ball (0 : Euclid3) (Rn n))ᶜ.indicator (fun y ↦ ‖g y‖ ^ 2) x) := by
          rw [hf1_sq_eq]
          have hRn_ne : Rn n ≠ 0 := (hRn_pos n).ne'
          field_simp [hRn_ne]
  -- Tail `∫_Ω 1_{B(0, R_n)^c} ‖g‖² → 0` by DCT.
  have htail_lim : Tendsto
      (fun n ↦ ∫ x in Ω, (ball (0 : Euclid3) (Rn n))ᶜ.indicator (fun y ↦ ‖g y‖ ^ 2) x)
      atTop (𝓝 0) := by
    have h0 : (0 : ℝ) = ∫ _ in Ω, (0 : ℝ) := by simp
    rw [h0]
    refine tendsto_integral_of_dominated_convergence (fun x ↦ ‖g x‖ ^ 2)
      (fun n ↦ (hg2.aestronglyMeasurable.norm.pow 2).indicator
        isOpen_ball.isClosed_compl.measurableSet)
      hg_sq_int (fun n ↦ ae_of_all _ fun x ↦ ?_) (ae_of_all _ fun x ↦ ?_)
    · by_cases hx : x ∈ (ball (0 : Euclid3) (Rn n))ᶜ <;> simp [hx]
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [Filter.eventually_ge_atTop (Nat.ceil ‖x‖ + 1)] with n hn
      have hx_lt : ‖x‖ < Rn n := by
        have h1 : ‖x‖ ≤ (Nat.ceil ‖x‖ : ℝ) := Nat.le_ceil ‖x‖
        have h2 : (Nat.ceil ‖x‖ + 1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        dsimp [Rn]; linarith
      have hx_mem : x ∈ ball (0 : Euclid3) (Rn n) := by simpa [mem_ball_zero_iff] using hx_lt
      simp [hx_mem]
  have hRHS_lim :
      Tendsto (fun n ↦ -∫ x in Ω, ⟪g x, u₁ x • ∇ (χ n) x⟫_ℝ) atTop (𝓝 0) := by
    have hsqrt_lim : Tendsto
        (fun n ↦ (2 * C_cut * (2 * V1 ^ ((1 : ℝ) / 3)) * U6) *
          Real.sqrt (∫ x in Ω,
            (ball (0 : Euclid3) (Rn n))ᶜ.indicator (fun y ↦ ‖g y‖ ^ 2) x))
        atTop (𝓝 0) := by
      have h1 := (Real.continuous_sqrt.tendsto 0).comp htail_lim
      rw [Real.sqrt_zero] at h1
      simpa using h1.const_mul (2 * C_cut * (2 * V1 ^ ((1 : ℝ) / 3)) * U6)
    have habs_lim :
        Tendsto (fun n ↦ |∫ x in Ω, ⟪g x, u₁ x • ∇ (χ n) x⟫_ℝ|) atTop (𝓝 0) :=
      squeeze_zero (fun _ ↦ abs_nonneg _) hRHS_bound hsqrt_lim
    have hraw := (tendsto_zero_iff_abs_tendsto_zero _).2 habs_lim
    simpa using hraw.neg
  have hLHS_eq_RHS : (fun n ↦ ∫ x in Ω, χ n x * ‖g x‖ ^ 2) =
      fun n ↦ -∫ x in Ω, ⟪g x, u₁ x • ∇ (χ n) x⟫_ℝ :=
    funext fun n ↦ hEnergy (Rn n) (hRn_ge n) (χ n) (hχ_cd n) (hχ_supp n)
  rw [hLHS_eq_RHS] at hLHS_lim
  have hint_zero : ∫ x in Ω, ‖g x‖ ^ 2 = 0 := tendsto_nhds_unique hLHS_lim hRHS_lim
  have hsq_ae : (fun x ↦ ‖g x‖ ^ 2) =ᵐ[volume.restrict Ω] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae (ae_of_all _ fun _ ↦ sq_nonneg _) hg_sq_int).1 hint_zero
  filter_upwards [hsq_ae] with x hx
  have hnorm0 : ‖g x‖ = 0 := sq_eq_zero_iff.1 hx
  exact norm_eq_zero.1 hnorm0

/-- **Exterior Helmholtz Triviality (Conjunct 2)**: on a uniformly $C^{1,1}$ exterior domain
$\Omega \subset \mathbb{R}^3$, if $w, Dp \in L^q(\Omega)^3$ ($1 < q < \infty$) satisfy
$w + Dp = 0$ a.e. and $w$ is the local weak limit in $L^q(\Omega_R)$ of divergence-free zero-trace
fields $v_n$, then $w = 0$ and $Dp = 0$ a.e. on $\Omega$. -/
theorem helmholtz_triviality_conjunct2
    {Ω : Set Euclid3} (hΩ : IsExteriorCkHolderDomain 1 1 Ω) :
    ∀ (q : ℝ) (w : Euclid3 → Vec3C) (p : Euclid3 → ℂ) (Dp : Euclid3 → Vec3C)
        (v_seq : ℕ → Euclid3 → Vec3C) (Dv_seq : ℕ → Euclid3 → Mat3C),
      1 < q →
      MemLp w (ENNReal.ofReal q) (volume.restrict Ω) →
      HasWeakGradScalarOn Ω p Dp →
      MemLp Dp (ENNReal.ofReal q) (volume.restrict Ω) →
      (∀ n, HasZeroDirichletTraceOn Ω q (v_seq n) (Dv_seq n) ∧
        (∀ᵐ x ∂(volume.restrict Ω), divOfGrad (Dv_seq n x) = 0)) →
      (∀ R : ℝ, 0 < R → Ωᶜ ⊆ ball 0 R →
        ∀ Ψ : Euclid3 → Vec3C,
          MemLp Ψ (ENNReal.ofReal (q / (q - 1))) (volume.restrict (truncatedDomain Ω R)) →
          Tendsto
            (fun n ↦ ∫ x in truncatedDomain Ω R, ∑ j : Fin 3, v_seq n x j * Ψ x j) atTop
            (𝓝 (∫ x in truncatedDomain Ω R, ∑ j : Fin 3, w x j * Ψ x j))) →
      (∀ᵐ x ∂(volume.restrict Ω), w x + Dp x = 0) →
      w =ᵐ[volume.restrict Ω] 0 ∧ Dp =ᵐ[volume.restrict Ω] 0 := by
  intro q w p Dp v_seq Dv_seq hq1 hw_mem hp_wgrad hDp_mem hv_div hweak hsum
  -- Step 1: derive the complex global weak Neumann identity
  -- `∫_Ω ∑ j, Dp x j * ∂_j φ x = 0`.
  obtain ⟨R₀, hR₀_pos, hcompl_R₀⟩ := hΩ.isExteriorOpenSet.exists_closedBall_compl_subset
  have hcompl_ball : ∀ R : ℝ, R₀ < R → Ωᶜ ⊆ ball (0 : Euclid3) R :=
    fun R hR x hx ↦ by
    have hx' : x ∈ closedBall (0 : Euclid3) R₀ := by
      by_contra hnot; exact hx (hcompl_R₀ hnot)
    exact closedBall_subset_ball hR hx'
  have hneum_C : ∀ φ : 𝓓((⊤ : Opens Euclid3), ℝ),
      ∫ x in Ω, ∑ j : Fin 3,
        Dp x j * (partialDerivReal j (φ : Euclid3 → ℝ) x : ℂ) = 0 := by
    intro φ
    obtain ⟨R₁, hR₁⟩ :=
      φ.hasCompactSupport.isCompact.isBounded.subset_closedBall (0 : Euclid3)
    let R : ℝ := max R₀ (max R₁ 0) + 1
    have hR_pos : 0 < R := by dsimp [R]; positivity
    have hR_gt : R₀ < R := by dsimp [R]; linarith [le_max_left R₀ (max R₁ 0)]
    have hφ_supp_ball : tsupport (φ : Euclid3 → ℝ) ⊆ ball (0 : Euclid3) R :=
      hR₁.trans (closedBall_subset_ball (by
        dsimp [R]; linarith [le_max_left R₁ 0, le_max_right R₀ (max R₁ 0)]))
    have hφ_sc : IsSmoothCompactSupportedOn (ball (0 : Euclid3) R) (φ : Euclid3 → ℝ) :=
      ⟨φ.hasCompactSupport, φ.contDiff, hφ_supp_ball⟩
    let Ψ : Euclid3 → Vec3C := fun x ↦
      WithLp.toLp 2 fun j : Fin 3 ↦ (partialDerivReal j (φ : Euclid3 → ℝ) x : ℂ)
    have hΨ_cont : Continuous Ψ := by
      refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun j ↦ ?_)
      exact Complex.continuous_ofReal.comp ((hφ_sc.partialDerivReal j).2.1.continuous)
    have hΨ_cs : HasCompactSupport Ψ := by
      refine HasCompactSupport.of_support_subset_isCompact
        φ.hasCompactSupport.isCompact fun x hx ↦ ?_
      by_contra hnot
      have hev : (φ : Euclid3 → ℝ) =ᶠ[𝓝 x] 0 := by
        rw [Filter.EventuallyEq, Filter.eventually_iff_exists_mem]
        exact ⟨(tsupport (φ : Euclid3 → ℝ))ᶜ,
          (isClosed_tsupport _).isOpen_compl.mem_nhds hnot,
          fun y hy ↦ image_eq_zero_of_notMem_tsupport hy⟩
      have hfd0 : fderiv ℝ (φ : Euclid3 → ℝ) x = 0 :=
        hev.fderiv_eq.trans (fderiv_const_apply (0 : ℝ))
      apply hx
      ext j
      simp [Ψ, partialDerivReal, hfd0]
    have hΨ_mem : MemLp Ψ (ENNReal.ofReal (q / (q - 1)))
        (volume.restrict (truncatedDomain Ω R)) := by
      obtain ⟨MΨ, hMΨ⟩ := hΨ_cont.bounded_above_of_compact_support hΨ_cs
      have hfin : IsFiniteMeasure (volume.restrict (truncatedDomain Ω R)) := ⟨by
        rw [Measure.restrict_apply_univ]; exact volume_truncatedDomain_lt_top Ω R⟩
      exact (memLp_const MΨ).mono' hΨ_cont.aestronglyMeasurable
        (ae_of_all _ fun x ↦ hMΨ x)
    have hvn_zero : ∀ n, ∫ x in truncatedDomain Ω R, ∑ j : Fin 3, v_seq n x j * Ψ x j = 0 :=
      fun n ↦ setIntegral_sum_mul_partialDeriv_eq_zero_of_hasZeroDirichletTraceOn hq1 hR_pos
        (hv_div n).1
        (ae_restrict_of_ae_restrict_of_subset (truncatedDomain_subset Ω R) (hv_div n).2)
        hφ_sc
    have hw_zero : ∫ x in truncatedDomain Ω R, ∑ j : Fin 3, w x j * Ψ x j = 0 :=
      tendsto_nhds_unique (hweak R hR_pos (hcompl_ball R hR_gt) Ψ hΨ_mem)
        (by simpa only [hvn_zero] using tendsto_const_nhds)
    have hDp_trunc : ∫ x in truncatedDomain Ω R, ∑ j : Fin 3, Dp x j * Ψ x j = 0 := by
      have hae : ∀ᵐ x ∂(volume.restrict (truncatedDomain Ω R)),
          ∑ j : Fin 3, Dp x j * Ψ x j = -(∑ j : Fin 3, w x j * Ψ x j) := by
        filter_upwards [ae_restrict_of_ae_restrict_of_subset (truncatedDomain_subset Ω R) hsum]
          with x hx
        have hDp_neg : Dp x = -w x := eq_neg_of_add_eq_zero_right hx
        rw [hDp_neg, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        simp
      rw [integral_congr_ae hae, integral_neg, hw_zero, neg_zero]
    rw [← integral_indicator hΩ.isOpen.measurableSet]
    rw [← integral_indicator (isOpen_truncatedDomain hΩ.isOpen R).measurableSet] at hDp_trunc
    rw [← hDp_trunc]
    congr 1; funext x
    by_cases hxΩ : x ∈ Ω
    · by_cases hxB : x ∈ ball (0 : Euclid3) R
      · have hxtr : x ∈ truncatedDomain Ω R :=
          mem_truncatedDomain.2 ⟨hxΩ, mem_ball_zero_iff.1 hxB⟩
        rw [indicator_of_mem hxΩ, indicator_of_mem hxtr]
      · have hnot : x ∉ tsupport (φ : Euclid3 → ℝ) := fun hmem ↦ hxB (hφ_supp_ball hmem)
        have hev : (φ : Euclid3 → ℝ) =ᶠ[𝓝 x] 0 := by
          rw [Filter.EventuallyEq, Filter.eventually_iff_exists_mem]
          exact ⟨(tsupport (φ : Euclid3 → ℝ))ᶜ,
            (isClosed_tsupport _).isOpen_compl.mem_nhds hnot,
            fun y hy ↦ image_eq_zero_of_notMem_tsupport hy⟩
        have hfd0 : fderiv ℝ (φ : Euclid3 → ℝ) x = 0 :=
          hev.fderiv_eq.trans (fderiv_const_apply (0 : ℝ))
        have hnottr : x ∉ truncatedDomain Ω R :=
          fun hmem ↦ hxB (mem_ball_zero_iff.2 (mem_truncatedDomain.1 hmem).2)
        rw [indicator_of_mem hxΩ, indicator_of_notMem hnottr]
        simp [partialDerivReal, hfd0]
    · rw [indicator_of_notMem hxΩ,
        indicator_of_notMem (fun hmem ↦ hxΩ (mem_truncatedDomain.1 hmem).1)]
  -- Step 2: split into real and imaginary parts and apply `neumann_harmonic_grad_eq_zero_real`.
  obtain ⟨hwfd_re, hwfd_im⟩ := hasWeakFDerivOn_re_im_of_hasWeakGradScalarOn hΩ.isOpen hp_wgrad
  have hre_mem : MemLp (fun x ↦ reVecC (Dp x)) (ENNReal.ofReal q) (volume.restrict Ω) :=
    reVecC.comp_memLp' hDp_mem
  have him_mem : MemLp (fun x ↦ imVecC (Dp x)) (ENNReal.ofReal q) (volume.restrict Ω) :=
    imVecC.comp_memLp' hDp_mem
  have hgrad_coord : ∀ (φ : 𝓓((⊤ : Opens Euclid3), ℝ)) (x : Euclid3) (j : Fin 3),
      ∇ (φ : Euclid3 → ℝ) x j = partialDerivReal j (φ : Euclid3 → ℝ) x :=
    fun φ x j ↦ by
    have he : ⟪∇ (φ : Euclid3 → ℝ) x, EuclideanSpace.single j (1 : ℝ)⟫_ℝ =
        fderiv ℝ (φ : Euclid3 → ℝ) x (EuclideanSpace.single j (1 : ℝ)) :=
      inner_gradient_left
    rw [EuclideanSpace.inner_single_right, one_mul] at he
    simpa [partialDerivReal] using he
  have hint_φ : ∀ φ : 𝓓((⊤ : Opens Euclid3), ℝ), IntegrableOn
      (fun x ↦ ∑ j : Fin 3,
        Dp x j * (partialDerivReal j (φ : Euclid3 → ℝ) x : ℂ)) Ω volume := by
    intro φ
    have hfin_supp :
        IsFiniteMeasure (volume.restrict (Ω ∩ tsupport (φ : Euclid3 → ℝ))) := ⟨by
      rw [Measure.restrict_apply_univ]
      exact (measure_mono inter_subset_right).trans_lt
        φ.hasCompactSupport.isCompact.measure_lt_top⟩
    have hq_ge1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal q := ENNReal.one_le_ofReal.mpr hq1.le
    have hterm : ∀ j : Fin 3, IntegrableOn
        (fun x ↦ Dp x j * (partialDerivReal j (φ : Euclid3 → ℝ) x : ℂ)) Ω volume :=
      fun j ↦ by
      have hDp_j : MemLp (fun x ↦ Dp x j) (ENNReal.ofReal q) (volume.restrict Ω) :=
        hDp_mem.norm.mono'
          ((PiLp.continuous_apply 2 _ j).comp_aestronglyMeasurable hDp_mem.aestronglyMeasurable)
          (ae_of_all _ fun x ↦ PiLp.norm_apply_le (Dp x) j)
      have hcont : Continuous (partialDerivReal j (φ : Euclid3 → ℝ)) := by
        have h := φ.contDiff.continuous_fderiv (by simp)
        exact (ContinuousLinearMap.apply ℝ ℝ
          (EuclideanSpace.single j (1 : ℝ))).continuous.comp h
      have hcs : HasCompactSupport (partialDerivReal j (φ : Euclid3 → ℝ)) :=
        HasCompactSupport.of_support_subset_isCompact
          φ.hasCompactSupport.isCompact fun x hx ↦ by
          by_contra hnot
          have hev : (φ : Euclid3 → ℝ) =ᶠ[𝓝 x] 0 := by
            rw [Filter.EventuallyEq, Filter.eventually_iff_exists_mem]
            exact ⟨(tsupport (φ : Euclid3 → ℝ))ᶜ,
              (isClosed_tsupport _).isOpen_compl.mem_nhds hnot,
              fun y hy ↦ image_eq_zero_of_notMem_tsupport hy⟩
          have hfd0 : fderiv ℝ (φ : Euclid3 → ℝ) x = 0 :=
            hev.fderiv_eq.trans (fderiv_const_apply (0 : ℝ))
          exact hx (by simp [partialDerivReal, hfd0])
      obtain ⟨Mj, hMj⟩ := hcont.bounded_above_of_compact_support hcs
      have hDp_loc :
          IntegrableOn (fun x ↦ Dp x j) (Ω ∩ tsupport (φ : Euclid3 → ℝ)) volume := by
        have hsub : MemLp (fun x ↦ Dp x j) (ENNReal.ofReal q)
            (volume.restrict (Ω ∩ tsupport (φ : Euclid3 → ℝ))) :=
          hDp_j.mono_measure (Measure.restrict_mono inter_subset_left le_rfl)
        exact hsub.integrable hq_ge1
      have hdom : Integrable
          ((tsupport (φ : Euclid3 → ℝ)).indicator (fun x ↦ ‖Dp x j‖ * Mj))
          (volume.restrict Ω) := by
        rw [integrable_indicator_iff (isClosed_tsupport _).measurableSet, IntegrableOn,
          Measure.restrict_restrict (isClosed_tsupport _).measurableSet, inter_comm]
        exact hDp_loc.norm.mul_const Mj
      refine hdom.mono' (hDp_j.aestronglyMeasurable.mul
        (Complex.continuous_ofReal.comp hcont).aestronglyMeasurable) (ae_of_all _ fun x ↦ ?_)
      by_cases hx : x ∈ tsupport (φ : Euclid3 → ℝ)
      · rw [indicator_of_mem hx, norm_mul, Complex.norm_real]
        exact mul_le_mul_of_nonneg_left (hMj x) (norm_nonneg _)
      · have hev : (φ : Euclid3 → ℝ) =ᶠ[𝓝 x] 0 := by
          rw [Filter.EventuallyEq, Filter.eventually_iff_exists_mem]
          exact ⟨(tsupport (φ : Euclid3 → ℝ))ᶜ,
            (isClosed_tsupport _).isOpen_compl.mem_nhds hx,
            fun y hy ↦ image_eq_zero_of_notMem_tsupport hy⟩
        have hfd0 : fderiv ℝ (φ : Euclid3 → ℝ) x = 0 :=
          hev.fderiv_eq.trans (fderiv_const_apply (0 : ℝ))
        rw [indicator_of_notMem hx]
        simp [partialDerivReal, hfd0]
    have hsum3 :
        (fun x ↦ ∑ j : Fin 3, Dp x j * (partialDerivReal j (φ : Euclid3 → ℝ) x : ℂ)) =
        fun x ↦ Dp x 0 * (partialDerivReal 0 (φ : Euclid3 → ℝ) x : ℂ) +
          Dp x 1 * (partialDerivReal 1 (φ : Euclid3 → ℝ) x : ℂ) +
          Dp x 2 * (partialDerivReal 2 (φ : Euclid3 → ℝ) x : ℂ) := by
      funext x; simp [Fin.sum_univ_three]
    rw [hsum3]
    exact ((hterm 0).add (hterm 1)).add (hterm 2)
  have hre_neum : ∀ φ : 𝓓((⊤ : Opens Euclid3), ℝ),
      ∫ x in Ω, ⟪reVecC (Dp x), ∇ (φ : Euclid3 → ℝ) x⟫_ℝ = 0 := fun φ ↦ by
    have h0 : Complex.reCLM
        (∫ x in Ω, ∑ j : Fin 3,
          Dp x j * (partialDerivReal j (φ : Euclid3 → ℝ) x : ℂ)) = 0 := by
      simpa using congrArg Complex.re (hneum_C φ)
    rw [← Complex.reCLM.integral_comp_comm (hint_φ φ)] at h0
    convert h0 using 1
    refine setIntegral_congr_fun hΩ.isOpen.measurableSet fun x _ ↦ ?_
    rw [PiLp.inner_apply]
    simp only [Complex.reCLM_apply, Complex.re_sum, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, mul_zero, sub_zero, RCLike.inner_apply, conj_trivial]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [reVecC_apply, hgrad_coord φ x j, mul_comm]
  have him_neum : ∀ φ : 𝓓((⊤ : Opens Euclid3), ℝ),
      ∫ x in Ω, ⟪imVecC (Dp x), ∇ (φ : Euclid3 → ℝ) x⟫_ℝ = 0 := fun φ ↦ by
    have h0 : Complex.imCLM
        (∫ x in Ω, ∑ j : Fin 3,
          Dp x j * (partialDerivReal j (φ : Euclid3 → ℝ) x : ℂ)) = 0 := by
      simpa using congrArg Complex.im (hneum_C φ)
    rw [← Complex.imCLM.integral_comp_comm (hint_φ φ)] at h0
    convert h0 using 1
    refine setIntegral_congr_fun hΩ.isOpen.measurableSet fun x _ ↦ ?_
    rw [PiLp.inner_apply]
    simp only [Complex.imCLM_apply, Complex.im_sum, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, mul_zero, zero_add, RCLike.inner_apply, conj_trivial]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [imVecC_apply, hgrad_coord φ x j, mul_comm]
  have hre0 := neumann_harmonic_grad_eq_zero_real hΩ hq1 hwfd_re hre_mem hre_neum
  have him0 := neumann_harmonic_grad_eq_zero_real hΩ hq1 hwfd_im him_mem him_neum
  have hDp0 : Dp =ᵐ[volume.restrict Ω] 0 := by
    filter_upwards [hre0, him0] with x hx1 hx2
    ext j
    apply Complex.ext
    · have := congrArg (fun v : Euclid3 ↦ v j) hx1
      simpa [reVecC_apply] using this
    · have := congrArg (fun v : Euclid3 ↦ v j) hx2
      simpa [imVecC_apply] using this
  have hw0 : w =ᵐ[volume.restrict Ω] 0 := by
    filter_upwards [hsum, hDp0] with x hx1 hx2
    simpa [hx2] using hx1
  exact ⟨hw0, hDp0⟩

end GlobalNeumannTriviality

end

end TauCeti.PDE
