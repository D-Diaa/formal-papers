module

public import PaperLib.Analysis.HarmonicMapping.ChoquetCosine
public import PaperLib.Analysis.HarmonicMapping.Convolution

import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import TauCeti.Topology.Covering.Convex
import TauCeti.Topology.Covering.Proper

/-!
# The Radó--Kneser--Choquet Theorem on the Unit Disk

This module proves the Radó--Kneser--Choquet theorem for orientation-preserving $C^\infty$ circle
diffeomorphisms on the open unit disk $\mathbb{D} = \{z \in \mathbb{C} : |z| < 1\}$ under standard
Lean axioms, building on `PaperLib.Analysis.HarmonicMapping.ChoquetCosine`:

1. **Disk Radó--Kneser--Choquet theorem (`Complex.bijOn_complexPoissonIntegral_ball`,
   `Complex.isSensePreservingOn_complexPoissonIntegral_ball`,
   `Complex.isHarmonicDiffeomorphOn_complexPoissonIntegral_ball`)**:
   Properness of $U|_{\mathbb{D}} : \mathbb{D} \to \mathbb{D}$ together with nonvanishing
   complex Jacobian (`Complex.complexJacobian_complexPoissonIntegral_ne_zero`) makes
   $U|_{\mathbb{D}}$ a covering map over the convex disk $\mathbb{D}$, hence a bijection;
   radial boundary degree $+1$ forces $J_U > 0$ on $\mathbb{D}$, so $U$ is a sense-preserving
   harmonic $C^\infty$ diffeomorphism of $\mathbb{D}$ onto $\mathbb{D}$.
2. **Normalized convex harmonic mappings
   (`Complex.isConvexHarmonicZero_planarRealLinear_sub_zero`)**:
   Postcomposing $U - U(0)$ with an orientation-preserving real-linear map
   $T(w) = \alpha w + \beta \bar w$ ($|\beta| < |\alpha|$) yields an element of $\mathcal{K}_H^0$.

## Main declarations

* `Complex.bijOn_complexPoissonIntegral_ball`: global bijectivity $U(\mathbb{D}) = \mathbb{D}$.
* `Complex.isSensePreservingOn_complexPoissonIntegral_ball`: sense-preservation $J_U(z) > 0$ on
  $\mathbb{D}$.
* `Complex.isHarmonicDiffeomorphOn_complexPoissonIntegral_ball`: full harmonic $C^\infty$
  diffeomorphism property on $\mathbb{D}$.
* `Complex.isConvexHarmonicZero_planarRealLinear_sub_zero`: membership in $\mathcal{K}_H^0$ after
  real-affine normalization.
-/

@[expose] public section

namespace Complex

open Filter InnerProductSpace Metric Real Set Topology
open scoped ComplexConjugate ContDiff unitInterval


section BoundaryHelpers

private lemma continuousOn_of_circleExp_eq {Γ : Circle → Circle}
    (hΓ : IsOrientationPreservingCircleDiffeo Γ) {γ : ℂ → ℂ}
    (hγ : ∀ t : ℝ, γ (Circle.exp t) = (Γ (Circle.exp t) : ℂ)) :
    ContinuousOn γ (Metric.sphere (0 : ℂ) 1) := by
  let φ : Icc (0 : ℝ) (2 * Real.pi) → Metric.sphere (0 : ℂ) 1 := fun t ↦
    ⟨(Circle.exp t.1 : ℂ), Metric.mem_sphere.mpr (by rw [dist_zero_right, Circle.norm_coe])⟩
  have hφ_cont : Continuous φ :=
    (continuous_subtype_val.comp (Circle.exp.continuous.comp continuous_subtype_val)).subtype_mk _
  have hφ_surj : Function.Surjective φ := by
    rintro ⟨ζ, hζ⟩
    let zc : Circle := ⟨ζ, Metric.mem_sphere.mpr (by simpa [Metric.mem_sphere] using hζ)⟩
    obtain ⟨t, ht⟩ := Circle.exp_surjective zc
    let s : ℝ := t - 2 * Real.pi * ⌊t / (2 * Real.pi)⌋
    have h2pi_pos : 0 < 2 * Real.pi := by positivity
    have hs_mem : s ∈ Icc (0 : ℝ) (2 * Real.pi) := by
      have h1 := Int.floor_le (t / (2 * Real.pi))
      have h2 := Int.lt_floor_add_one (t / (2 * Real.pi))
      rw [le_div_iff₀ h2pi_pos] at h1
      rw [div_lt_iff₀ h2pi_pos] at h2
      exact ⟨by dsimp only [s]; linarith, by dsimp only [s]; linarith⟩
    refine ⟨⟨s, hs_mem⟩, Subtype.ext ?_⟩
    have hexp_s : Circle.exp s = Circle.exp t := by
      have heq : t = s + ⌊t / (2 * Real.pi)⌋ * (2 * Real.pi) := by
        dsimp only [s]
        ring
      rw [heq, Circle.exp_add, Circle.exp_int_mul_two_pi, mul_one]
    change (Circle.exp s : ℂ) = ζ
    rw [hexp_s, ht]
  have : CompactSpace (Icc (0 : ℝ) (2 * Real.pi)) := isCompact_iff_compactSpace.mp isCompact_Icc
  have hquot : Topology.IsQuotientMap φ := hφ_cont.isClosedMap.isQuotientMap hφ_cont hφ_surj
  rw [continuousOn_iff_continuous_domRestrict]
  change Continuous (γ ∘ (Subtype.val : Metric.sphere (0 : ℂ) 1 → ℂ))
  rw [hquot.continuous_iff]
  have hcomp_eq : (γ ∘ (Subtype.val : Metric.sphere (0 : ℂ) 1 → ℂ)) ∘ φ =
      fun t : Icc (0 : ℝ) (2 * Real.pi) ↦ (Γ (Circle.exp t.1) : ℂ) := by
    ext t
    exact hγ t.1
  rw [hcomp_eq]
  exact continuous_subtype_val.comp
    (hΓ.continuous.comp (Circle.exp.continuous.comp continuous_subtype_val))

private lemma norm_eq_one_of_circleExp_eq {Γ : Circle → Circle} {γ : ℂ → ℂ}
    (hγ : ∀ t : ℝ, γ (Circle.exp t) = (Γ (Circle.exp t) : ℂ))
    {ζ : ℂ} (hζ : ζ ∈ Metric.sphere (0 : ℂ) 1) :
    ‖γ ζ‖ = 1 := by
  let zc : Circle := ⟨ζ, Metric.mem_sphere.mpr (by simpa [Metric.mem_sphere] using hζ)⟩
  obtain ⟨t, ht⟩ := Circle.exp_surjective zc
  have hζ_eq : ζ = (Circle.exp t : ℂ) := congrArg Subtype.val ht.symm
  rw [hζ_eq, hγ t, Circle.norm_coe]

end BoundaryHelpers

/-! ### Disk Radó--Kneser--Choquet theorem (`\label{rkc:thm-disk-rkc}`) -/

section DiskRadoKneserChoquet

/-- **Disk Radó--Kneser--Choquet theorem (bijectivity, `\label{rkc:thm-disk-rkc}`)**: for any
orientation-preserving $C^\infty$ circle diffeomorphism $\Gamma$ and boundary function $\gamma$
agreeing with $\Gamma$ on the unit circle, $U = \mathcal{P}[\gamma]$ maps
`Metric.ball (0 : ℂ) 1` bijectively onto `Metric.ball (0 : ℂ) 1`. -/
theorem bijOn_complexPoissonIntegral_ball {Γ : Circle → Circle}
    (hΓ : IsOrientationPreservingCircleDiffeo Γ) {γ : ℂ → ℂ}
    (hγ : ∀ t : ℝ, γ (Circle.exp t) = (Γ (Circle.exp t) : ℂ)) :
    Set.BijOn (complexPoissonIntegral γ) (Metric.ball (0 : ℂ) 1) (Metric.ball (0 : ℂ) 1) := by
  have hγ_cont : ContinuousOn γ (Metric.sphere (0 : ℂ) 1) :=
    continuousOn_of_circleExp_eq hΓ hγ
  set U : ℂ → ℂ := complexPoissonIntegral γ
  have hU_harm : HarmonicOnNhd U (Metric.ball (0 : ℂ) 1) :=
    harmonicOnNhd_complexPoissonIntegral hγ_cont
  have hU_cont : ContinuousOn U (Metric.closedBall (0 : ℂ) 1) :=
    continuousOn_complexPoissonIntegral hγ_cont
  let fD : Metric.ball (0 : ℂ) 1 → Metric.ball (0 : ℂ) 1 := fun z ↦
    ⟨U z.1, mem_ball_zero_iff.mpr
      (norm_complexPoissonIntegral_lt_one_of_circleDiffeo hΓ hγ z.2)⟩
  have hfD_cont : Continuous fD := by
    refine continuous_induced_rng.mpr ?_
    exact (hU_cont.mono Metric.ball_subset_closedBall).comp_continuous
      continuous_subtype_val fun z ↦ z.2
  have hU_loc : IsLocalHomeomorphOn U (Metric.ball (0 : ℂ) 1) := by
    intro z₀ hz₀
    have hU_ana : AnalyticAt ℝ U z₀ := by
      have hre : AnalyticAt ℝ (fun w ↦ (U w).re) z₀ :=
        _root_.HarmonicAt.analyticAt ((hU_harm z₀ hz₀).comp_CLM reCLM)
      have him : AnalyticAt ℝ (fun w ↦ (U w).im) z₀ :=
        _root_.HarmonicAt.analyticAt ((hU_harm z₀ hz₀).comp_CLM imCLM)
      have heq : U = fun w ↦ planarRealLinear 1 0 (ofRealCLM ((U w).re)) +
          planarRealLinear Complex.I 0 (ofRealCLM ((U w).im)) := by
        ext w
        simp [mul_comm Complex.I]
      rw [heq]
      exact (((planarRealLinear 1 0).analyticAt _).comp
          ((ofRealCLM.analyticAt _).comp hre)).add
        (((planarRealLinear Complex.I 0).analyticAt _).comp
          ((ofRealCLM.analyticAt _).comp him))
    have hdet : ‖planarWirtingerDeriv U z₀‖ ^ 2 - ‖planarWirtingerDerivBar U z₀‖ ^ 2 ≠ 0 := by
      simpa only [complexJacobian_apply] using
        complexJacobian_complexPoissonIntegral_ne_zero hΓ hγ hz₀
    let e : ℂ ≃L[ℝ] ℂ :=
      planarRealLinearEquiv (planarWirtingerDeriv U z₀) (planarWirtingerDerivBar U z₀) hdet
    have hfderiv_eq : fderiv ℝ U z₀ = (e : ℂ →L[ℝ] ℂ) := by
      ext v
      rw [fderiv_apply_eq_planarWirtingerDeriv_add_planarWirtingerDerivBar U z₀ v,
        ContinuousLinearEquiv.coe_coe, planarRealLinearEquiv_apply]
    have hf' : HasStrictFDerivAt U (e : ℂ →L[ℝ] ℂ) z₀ := hfderiv_eq ▸ hU_ana.hasStrictFDerivAt
    exact ⟨hf'.toOpenPartialHomeomorph U, hf'.mem_toOpenPartialHomeomorph_source,
      (hf'.toOpenPartialHomeomorph_coe).symm⟩
  have hfD_loc : IsLocalHomeomorph fD := by
    rw [isLocalHomeomorph_iff_isLocalHomeomorphOn_univ,
      isLocalHomeomorphOn_iff_isOpenEmbedding_restrict]
    intro z _
    obtain ⟨e, hze, heU⟩ := hU_loc z.1 z.2
    let V : Set (Metric.ball (0 : ℂ) 1) := Subtype.val ⁻¹' (e.source ∩ Metric.ball (0 : ℂ) 1)
    refine ⟨V, (e.open_source.inter isOpen_ball).preimage continuous_subtype_val |>.mem_nhds
      ⟨hze, z.2⟩, ?_⟩
    have hemb1 : IsOpenEmbedding (Subtype.val : Metric.ball (0 : ℂ) 1 → ℂ) :=
      isOpen_ball.isOpenEmbedding_subtypeVal
    refine (hemb1.of_comp_iff (V.domRestrict fD)).mp ?_
    have hcomp : (Subtype.val : Metric.ball (0 : ℂ) 1 → ℂ) ∘ V.domRestrict fD =
        e.source.domRestrict e ∘ fun x : V ↦ ⟨x.1.1, x.2.1⟩ := by
      ext x
      exact congrFun heU x.1.1
    rw [hcomp]
    refine e.isOpenEmbedding_restrict.comp
      { toIsEmbedding :=
          ((IsEmbedding.subtypeVal (p := (· ∈ e.source))).of_comp_iff
            (f := fun x : V ↦ (⟨x.1.1, x.2.1⟩ : e.source))).mp
            ((IsEmbedding.subtypeVal (p := (· ∈ Metric.ball (0 : ℂ) 1))).comp
              (IsEmbedding.subtypeVal (p := (· ∈ V))))
        isOpen_range := by
          have hr : Set.range (fun x : V ↦ (⟨x.1.1, x.2.1⟩ : e.source)) =
              {y : e.source | (y : ℂ) ∈ Metric.ball (0 : ℂ) 1} := by
            ext ⟨y, hy⟩
            constructor
            · rintro ⟨⟨⟨w, hwB⟩, ⟨_, _⟩⟩, h⟩
              cases h
              exact hwB
            · intro hyB
              exact ⟨⟨⟨y, hyB⟩, ⟨hy, hyB⟩⟩, rfl⟩
          rw [hr]
          exact isOpen_ball.preimage continuous_subtype_val }
  have hcompact_pre : ∀ K : Set (Metric.ball (0 : ℂ) 1), IsCompact K → IsCompact (fD ⁻¹' K) := by
    intro K hK
    let K' : Set ℂ := Subtype.val '' K
    have hK'_comp : IsCompact K' := hK.image continuous_subtype_val
    have hK'_closed : IsClosed K' := hK'_comp.isClosed
    have hpre_eq : (Subtype.val : Metric.ball (0 : ℂ) 1 → ℂ) '' (fD ⁻¹' K) =
        Metric.closedBall (0 : ℂ) 1 ∩ U ⁻¹' K' := by
      ext z
      constructor
      · rintro ⟨⟨w, hwB⟩, hwK, rfl⟩
        exact ⟨Metric.ball_subset_closedBall hwB, ⟨fD ⟨w, hwB⟩, hwK, rfl⟩⟩
      · rintro ⟨hzCl, ⟨w, hwK, hUw⟩⟩
        have hU_norm_lt : ‖U z‖ < 1 := by
          rw [← hUw]
          exact mem_ball_zero_iff.mp w.2
        have hzD : z ∈ Metric.ball (0 : ℂ) 1 := by
          rcases eq_or_lt_of_le (Metric.mem_closedBall.mp hzCl) with hdist | hdist
          · have hzsph : z ∈ Metric.sphere (0 : ℂ) 1 := Metric.mem_sphere.mpr hdist
            have h1 : ‖U z‖ = 1 := by
              dsimp only [U]
              rw [complexPoissonIntegral_eq_self_of_mem_sphere hzsph]
              exact norm_eq_one_of_circleExp_eq hγ hzsph
            linarith
          · exact Metric.mem_ball.mpr hdist
        refine ⟨⟨z, hzD⟩, ?_, rfl⟩
        have heq_w : fD ⟨z, hzD⟩ = w := Subtype.ext hUw.symm
        change fD ⟨z, hzD⟩ ∈ K
        rwa [heq_w]
    rw [IsEmbedding.subtypeVal.isCompact_iff, hpre_eq]
    exact (isCompact_closedBall (0 : ℂ) 1).of_isClosed_subset
      (hU_cont.preimage_isClosed_of_isClosed isClosed_closedBall hK'_closed) Set.inter_subset_left
  have : LocallyCompactSpace (Metric.ball (0 : ℂ) 1) := isOpen_ball.locallyCompactSpace
  have hfD_cov : IsCoveringMap fD :=
    isCoveringMap_iff_isCoveringMapOn_univ.mpr
      (IsCoveringMapOn.of_isLocalHomeomorph_of_isCompact_preimage isOpen_univ
        (isLocalHomeomorph_iff_isLocalHomeomorphOn_univ.mp hfD_loc)
        fun K _ hK ↦ hcompact_pre K hK)
  have hfD_bij : Function.Bijective fD := by
    refine ⟨?_, ?_⟩
    · intro z₁ z₂ heq
      let w₀ : Metric.ball (0 : ℂ) 1 := fD z₁
      obtain ⟨F, ⟨hFw₀, hFsec⟩, _⟩ :=
        hfD_cov.existsUnique_continuousMap_lifts_of_convex (convex_ball (0 : ℂ) 1)
          (ContinuousMap.id (Metric.ball (0 : ℂ) 1)) w₀ z₁ rfl
      let fD_cm : C(Metric.ball (0 : ℂ) 1, Metric.ball (0 : ℂ) 1) := ⟨fD, hfD_cont⟩
      obtain ⟨_, _, huniq⟩ :=
        hfD_cov.existsUnique_continuousMap_lifts_of_convex (convex_ball (0 : ℂ) 1)
          fD_cm z₁ z₁ rfl
      have hG₁ : F.comp fD_cm z₁ = z₁ ∧ fD ∘ (F.comp fD_cm) = fD_cm := by
        refine ⟨hFw₀, ?_⟩
        ext x
        exact congrArg Subtype.val (congrFun hFsec (fD x))
      have hG₂ : ContinuousMap.id (Metric.ball (0 : ℂ) 1) z₁ = z₁ ∧
          fD ∘ (ContinuousMap.id (Metric.ball (0 : ℂ) 1)) = fD_cm := ⟨rfl, rfl⟩
      have hG_eq : F.comp fD_cm = ContinuousMap.id (Metric.ball (0 : ℂ) 1) :=
        (huniq (F.comp fD_cm) hG₁).trans (huniq (ContinuousMap.id _) hG₂).symm
      have hleft (x : Metric.ball (0 : ℂ) 1) : F (fD x) = x := DFunLike.congr_fun hG_eq x
      calc
        z₁ = F (fD z₁) := (hleft z₁).symm
        _ = F (fD z₂) := by rw [heq]
        _ = z₂ := hleft z₂
    · intro w
      have : ConnectedSpace (Metric.ball (0 : ℂ) 1) :=
        Subtype.connectedSpace ((convex_ball (0 : ℂ) 1).isConnected (nonempty_ball.mpr one_pos))
      have hopen : IsOpen (Set.range fD) := by
        rw [← Set.image_univ]
        exact hfD_loc.isOpenMap _ isOpen_univ
      have hclosed : IsClosed (Set.range fD) := by
        rw [← isSeqClosed_iff_isClosed]
        intro u y hu hy
        choose z hz using hu
        have hcomp : IsCompact (Metric.closedBall (0 : ℂ) 1) := isCompact_closedBall (0 : ℂ) 1
        obtain ⟨z₀, hz₀_cl, φ, hφ_mono, hφ_lim⟩ :=
          hcomp.tendsto_subseq fun n ↦ Metric.ball_subset_closedBall (z n).2
        have hU_lim : Tendsto (fun n ↦ U (z (φ n)).1) atTop (𝓝 (U z₀)) :=
          (hU_cont z₀ hz₀_cl).tendsto.comp
            (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hφ_lim
              (Filter.Eventually.of_forall fun n ↦ Metric.ball_subset_closedBall (z (φ n)).2))
        have hU_lim' : Tendsto (fun n ↦ U (z (φ n)).1) atTop (𝓝 (y : ℂ)) := by
          have heq : (fun n ↦ U (z (φ n)).1) = fun n ↦ ((u (φ n) : Metric.ball (0 : ℂ) 1) : ℂ) := by
            ext n
            exact congrArg Subtype.val (hz (φ n))
          rw [heq]
          exact (continuous_subtype_val.tendsto y).comp (hy.comp hφ_mono.tendsto_atTop)
        have hUz₀ : U z₀ = (y : ℂ) := tendsto_nhds_unique hU_lim hU_lim'
        have hz₀_ball : z₀ ∈ Metric.ball (0 : ℂ) 1 := by
          rcases eq_or_lt_of_le (Metric.mem_closedBall.mp hz₀_cl) with hdist | hdist
          · have hzsph : z₀ ∈ Metric.sphere (0 : ℂ) 1 := Metric.mem_sphere.mpr hdist
            have h1 : ‖U z₀‖ = 1 := by
              dsimp only [U]
              rw [complexPoissonIntegral_eq_self_of_mem_sphere hzsph]
              exact norm_eq_one_of_circleExp_eq hγ hzsph
            have h2 : ‖(y : ℂ)‖ < 1 := mem_ball_zero_iff.mp y.2
            rw [hUz₀] at h1
            linarith
          · exact Metric.mem_ball.mpr hdist
        exact ⟨⟨z₀, hz₀_ball⟩, Subtype.ext hUz₀⟩
      have hrange : Set.range fD = Set.univ :=
        IsClopen.eq_univ ⟨hclosed, hopen⟩ (Set.range_nonempty fD)
      have hw_mem : w ∈ Set.range fD := by
        rw [hrange]
        exact Set.mem_univ w
      exact hw_mem
  refine ⟨fun z hz ↦ (fD ⟨z, hz⟩).2, fun z₁ hz₁ z₂ hz₂ heq ↦ ?_, fun w hw ↦ ?_⟩
  · have heq' : fD ⟨z₁, hz₁⟩ = fD ⟨z₂, hz₂⟩ := Subtype.ext heq
    exact congrArg Subtype.val (hfD_bij.1 heq')
  · obtain ⟨z, hz⟩ := hfD_bij.2 ⟨w, hw⟩
    exact ⟨z.1, z.2, congrArg Subtype.val hz⟩

/-- **Disk Radó--Kneser--Choquet theorem (sense-preservation, `\label{rkc:thm-disk-rkc}`)**: for
any orientation-preserving $C^\infty$ circle diffeomorphism $\Gamma$ and boundary function $\gamma$
agreeing with $\Gamma$ on the unit circle, $U = \mathcal{P}[\gamma]$ is sense-preserving on
`Metric.ball (0 : ℂ) 1` ($J_U(z) > 0$ for all $z \in \mathrm{Metric.ball}\ (0 : \mathbb{C})\ 1$). -/
theorem isSensePreservingOn_complexPoissonIntegral_ball {Γ : Circle → Circle}
    (hΓ : IsOrientationPreservingCircleDiffeo Γ) {γ : ℂ → ℂ}
    (hγ : ∀ t : ℝ, γ (Circle.exp t) = (Γ (Circle.exp t) : ℂ)) :
    IsSensePreservingOn (complexPoissonIntegral γ) (Metric.ball (0 : ℂ) 1) := by
  have hγ_cont : ContinuousOn γ (Metric.sphere (0 : ℂ) 1) :=
    continuousOn_of_circleExp_eq hΓ hγ
  set U : ℂ → ℂ := complexPoissonIntegral γ
  have hU_harm : HarmonicOnNhd U (Metric.ball (0 : ℂ) 1) :=
    harmonicOnNhd_complexPoissonIntegral hγ_cont
  have hU_cont : ContinuousOn U (Metric.closedBall (0 : ℂ) 1) :=
    continuousOn_complexPoissonIntegral hγ_cont
  have hJ_cont : ContinuousOn (complexJacobian U) (Metric.ball (0 : ℂ) 1) := by
    intro z hz
    rw [complexJacobian_def]
    have h1 : ContinuousAt (planarWirtingerDeriv U) z := by
      have heq : planarWirtingerDeriv U =ᶠ[𝓝 z] deriv (harmonicAnalyticPart U) :=
        Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds hz)
          fun w hw ↦ (deriv_harmonicAnalyticPart hU_harm hw).symm
      exact ((analyticOnNhd_harmonicAnalyticPart hU_harm).deriv z hz).continuousAt.congr heq.symm
    have h2 : ContinuousAt (planarWirtingerDerivBar U) z := by
      have heq : planarWirtingerDerivBar U =ᶠ[𝓝 z]
          fun w ↦ starRingEnd ℂ (deriv (harmonicCoanalyticPart U) w) :=
        Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds hz) fun w hw ↦ by
          dsimp only
          rw [deriv_harmonicCoanalyticPart hU_harm hw, starRingEnd_self_apply]
      exact (Complex.continuous_conj.continuousAt.comp
        ((analyticOnNhd_harmonicCoanalyticPart hU_harm).deriv z hz).continuousAt).congr heq.symm
    exact ((h1.norm.pow 2).sub (h2.norm.pow 2)).continuousWithinAt
  have hJ0_pos : 0 < complexJacobian U 0 := by
    by_contra hle
    push Not at hle
    have hJ0_ne : complexJacobian U 0 ≠ 0 :=
      complexJacobian_complexPoissonIntegral_ne_zero hΓ hγ (Metric.mem_ball_self zero_lt_one)
    have hJ0_neg : complexJacobian U 0 < 0 := lt_of_le_of_ne hle hJ0_ne
    let a : ℂ := planarWirtingerDeriv U 0
    let b : ℂ := planarWirtingerDerivBar U 0
    have hab : ‖a‖ < ‖b‖ := by
      rw [complexJacobian_apply] at hJ0_neg
      nlinarith [norm_nonneg a, norm_nonneg b]
    have hgap : 0 < (‖b‖ - ‖a‖) / 2 := by linarith
    have hU_diff0 : DifferentiableAt ℝ U 0 :=
      (hU_harm 0 (Metric.mem_ball_self zero_lt_one)).1.differentiableAt (by norm_num)
    have hU_fderiv : HasFDerivAt U (planarRealLinear a b) 0 := by
      have h := hU_diff0.hasFDerivAt
      have heq_fderiv : fderiv ℝ U 0 = planarRealLinear a b := by
        ext v
        rw [fderiv_apply_eq_planarWirtingerDeriv_add_planarWirtingerDerivBar U 0 v,
          planarRealLinear_apply]
      rwa [heq_fderiv] at h
    have hrem : (fun w : ℂ ↦ U w - U 0 - planarRealLinear a b w) =o[𝓝 (0 : ℂ)] id := by
      change (fun w : ℂ ↦ U w - U 0 - planarRealLinear a b w) =o[𝓝 (0 : ℂ)] (fun w : ℂ ↦ w)
      simpa [planarRealLinear_apply] using hU_fderiv.isLittleO
    obtain ⟨δ, hδ_pos, hδ_bound⟩ := Metric.eventually_nhds_iff.mp (hrem.bound hgap)
    let r₀ : ℝ := min (δ / 2) (1 / 2)
    have hr₀_pos : 0 < r₀ := lt_min (half_pos hδ_pos) (by norm_num)
    have hr₀_lt_one : r₀ < 1 := (min_le_right _ _).trans_lt (by norm_num)
    let unitC : ℂ → Circle := fun z ↦
      if hz : z = 0 then 1 else ⟨z / (‖z‖ : ℂ), Metric.mem_sphere.mpr (by
        rw [dist_zero_right, norm_div, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos (norm_pos_iff.mpr hz)]
        exact div_self (norm_pos_iff.mpr hz).ne')⟩
    have hnormC_cont : ContinuousOn unitC {z : ℂ | z ≠ 0} := by
      rw [continuousOn_iff_continuous_domRestrict]
      let g : {z : ℂ // z ≠ 0} → Circle := fun z ↦ ⟨z.1 / (‖z.1‖ : ℂ), Metric.mem_sphere.mpr (by
        rw [dist_zero_right, norm_div, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos (norm_pos_iff.mpr z.2)]
        exact div_self (norm_pos_iff.mpr z.2).ne')⟩
      have heq : ({z : ℂ | z ≠ 0}.domRestrict unitC) = g := by
        ext z
        have hz_ne : (z.1 : ℂ) ≠ 0 := z.2
        change (unitC z.1 : ℂ) = (z.1 : ℂ) / (‖(z.1 : ℂ)‖ : ℂ)
        simp [unitC, hz_ne]
      rw [heq]
      exact Continuous.subtype_mk
        (continuous_subtype_val.div
          (Complex.continuous_ofReal.comp (continuous_norm.comp continuous_subtype_val))
          fun z ↦ Complex.ofReal_ne_zero.mpr (norm_pos_iff.mpr z.2).ne') _
    have hbij := bijOn_complexPoissonIntegral_ball hΓ hγ
    have hU0_lt : ‖U 0‖ < 1 :=
      norm_complexPoissonIntegral_lt_one_of_circleDiffeo hΓ hγ (Metric.mem_ball_self zero_lt_one)
    have hexpLoop_val : Continuous (fun t : I ↦ (Circle.expLoop t : ℂ)) :=
      continuous_subtype_val.comp Circle.expLoop.continuous
    let L₁ : Path (unitC (U ((r₀ : ℂ) * (Circle.expLoop 0 : ℂ)) - U 0))
        (unitC (U ((r₀ : ℂ) * (Circle.expLoop 0 : ℂ)) - U 0)) :=
      { toFun := fun t ↦ unitC (U ((r₀ : ℂ) * (Circle.expLoop t : ℂ)) - U 0)
        continuous_toFun := by
          refine ContinuousOn.comp_continuous hnormC_cont ?_ fun t ↦ ?_
          · have hmap_mem : ∀ t : I,
                (r₀ : ℂ) * (Circle.expLoop t : ℂ) ∈ Metric.closedBall (0 : ℂ) 1 := by
              intro t
              rw [Metric.mem_closedBall, dist_zero_right, norm_mul, Complex.norm_real,
                Real.norm_eq_abs, abs_of_pos hr₀_pos, Circle.norm_coe, mul_one]
              exact hr₀_lt_one.le
            exact (hU_cont.comp_continuous (continuous_const.mul hexpLoop_val) hmap_mem).sub
              continuous_const
          · intro heq0
            have hmem_ball : (r₀ : ℂ) * (Circle.expLoop t : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by
              rw [Metric.mem_ball, dist_zero_right, norm_mul, Complex.norm_real,
                Real.norm_eq_abs, abs_of_pos hr₀_pos, Circle.norm_coe, mul_one]
              exact hr₀_lt_one
            have hinj := hbij.injOn hmem_ball (Metric.mem_ball_self zero_lt_one)
              (sub_eq_zero.mp heq0)
            have hnorm0 := congrArg norm hinj
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr₀_pos,
              Circle.norm_coe, mul_one, norm_zero] at hnorm0
            linarith
        source' := rfl
        target' := by rw [Circle.expLoop.target, Circle.expLoop.source] }
    have hdeg_pos : Circle.degree L₁ = 1 := by
      let L₂ : Path (unitC (U (Circle.expLoop 0 : ℂ) - U 0))
          (unitC (U (Circle.expLoop 0 : ℂ) - U 0)) :=
        { toFun := fun t ↦ unitC (U (Circle.expLoop t : ℂ) - U 0)
          continuous_toFun := by
            refine ContinuousOn.comp_continuous hnormC_cont ?_ fun t ↦ ?_
            · exact (hU_cont.comp_continuous hexpLoop_val
                fun t ↦ Metric.sphere_subset_closedBall (Metric.mem_sphere.mpr (by
                  rw [dist_zero_right]; exact Circle.norm_coe _))).sub continuous_const
            · intro heq0
              have h1 : ‖U (Circle.expLoop t : ℂ)‖ = 1 := by
                have hsph : (Circle.expLoop t : ℂ) ∈ Metric.sphere (0 : ℂ) 1 :=
                  Metric.mem_sphere.mpr (by rw [dist_zero_right]; exact Circle.norm_coe _)
                dsimp only [U]
                rw [complexPoissonIntegral_eq_self_of_mem_sphere hsph]
                exact norm_eq_one_of_circleExp_eq hγ hsph
              have h2 := congrArg norm (sub_eq_zero.mp heq0)
              linarith
          source' := rfl
          target' := by rw [Circle.expLoop.target, Circle.expLoop.source] }
      let L₃ := Circle.expLoop.map hΓ.continuous
      let F₁ : C(I × I, Circle) :=
        ⟨fun p ↦
          let rad : ℝ := (1 - (p.1 : ℝ)) * r₀ + (p.1 : ℝ)
          unitC (U ((rad : ℂ) * (Circle.expLoop p.2 : ℂ)) - U 0), by
          refine ContinuousOn.comp_continuous hnormC_cont ?_ fun p ↦ ?_
          · let radFn : I × I → ℝ := fun p ↦ (1 - (p.1 : ℝ)) * r₀ + (p.1 : ℝ)
            have hrad_cont : Continuous radFn :=
              ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul
                continuous_const).add (continuous_subtype_val.comp continuous_fst)
            have hmap_mem : ∀ p : I × I,
                ((radFn p : ℝ) : ℂ) * (Circle.expLoop p.2 : ℂ) ∈ Metric.closedBall (0 : ℂ) 1 := by
              intro p
              have hrad_nonneg : 0 ≤ radFn p := by
                dsimp only [radFn]
                nlinarith [p.1.2.1, p.1.2.2, hr₀_pos]
              have hrad_le : radFn p ≤ 1 := by
                dsimp only [radFn]
                nlinarith [p.1.2.1, p.1.2.2, hr₀_lt_one]
              rw [Metric.mem_closedBall, dist_zero_right, norm_mul, Complex.norm_real,
                Real.norm_eq_abs, abs_of_nonneg hrad_nonneg, Circle.norm_coe, mul_one]
              exact hrad_le
            exact (hU_cont.comp_continuous ((Complex.continuous_ofReal.comp hrad_cont).mul
              (continuous_subtype_val.comp (Circle.expLoop.continuous.comp continuous_snd)))
              hmap_mem).sub continuous_const
          · intro heq0
            let rad : ℝ := (1 - (p.1 : ℝ)) * r₀ + (p.1 : ℝ)
            have hrad_pos : 0 < rad := by
              dsimp only [rad]
              nlinarith [p.1.2.1, p.1.2.2, hr₀_pos]
            have hrad_le : rad ≤ 1 := by
              dsimp only [rad]
              nlinarith [p.1.2.1, p.1.2.2, hr₀_lt_one]
            rcases eq_or_lt_of_le hrad_le with hrad1 | hrad_lt
            · have hsph : ((rad : ℂ) * (Circle.expLoop p.2 : ℂ)) ∈ Metric.sphere (0 : ℂ) 1 := by
                rw [Metric.mem_sphere, dist_zero_right, norm_mul, Complex.norm_real,
                  Real.norm_eq_abs, abs_of_pos hrad_pos, hrad1, Circle.norm_coe, mul_one]
              have h1 : ‖U ((rad : ℂ) * (Circle.expLoop p.2 : ℂ))‖ = 1 := by
                dsimp only [U]
                rw [complexPoissonIntegral_eq_self_of_mem_sphere hsph]
                exact norm_eq_one_of_circleExp_eq hγ hsph
              have h2 := congrArg norm (sub_eq_zero.mp heq0)
              linarith
            · have hball : ((rad : ℂ) * (Circle.expLoop p.2 : ℂ)) ∈ Metric.ball (0 : ℂ) 1 := by
                rw [Metric.mem_ball, dist_zero_right, norm_mul, Complex.norm_real,
                  Real.norm_eq_abs, abs_of_pos hrad_pos, Circle.norm_coe, mul_one]
                exact hrad_lt
              have hinj := hbij.injOn hball (Metric.mem_ball_self zero_lt_one) (sub_eq_zero.mp heq0)
              have hnorm0 := congrArg norm hinj
              rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hrad_pos,
                Circle.norm_coe, mul_one, norm_zero] at hnorm0
              linarith⟩
      let F₂ : C(I × I, Circle) :=
        ⟨fun p ↦ unitC (U (Circle.expLoop p.2 : ℂ) - ((1 - (p.1 : ℝ) : ℝ) : ℂ) * U 0), by
          refine ContinuousOn.comp_continuous hnormC_cont ?_ fun p ↦ ?_
          · exact (hU_cont.comp_continuous
              (continuous_subtype_val.comp (Circle.expLoop.continuous.comp continuous_snd))
              fun p ↦ Metric.sphere_subset_closedBall (Metric.mem_sphere.mpr (by
                rw [dist_zero_right]
                exact Circle.norm_coe (Circle.expLoop p.2)))).sub
              ((Complex.continuous_ofReal.comp
                (continuous_const.sub (continuous_subtype_val.comp continuous_fst))).mul
                continuous_const)
          · intro heq0
            have hsph : (Circle.expLoop p.2 : ℂ) ∈ Metric.sphere (0 : ℂ) 1 :=
              Metric.mem_sphere.mpr (by rw [dist_zero_right, Circle.norm_coe])
            have h1 : ‖U (Circle.expLoop p.2 : ℂ)‖ = 1 := by
              dsimp only [U]
              rw [complexPoissonIntegral_eq_self_of_mem_sphere hsph]
              exact norm_eq_one_of_circleExp_eq hγ hsph
            have h2 := congrArg norm (sub_eq_zero.mp heq0)
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
              abs_of_nonneg (sub_nonneg.mpr p.1.2.2)] at h2
            nlinarith [p.1.2.1, norm_nonneg (U 0)]⟩
      have hdeg12 : Circle.degree L₁ = Circle.degree L₂ :=
        Circle.degree_eq_of_homotopy L₁ L₂ F₁
          (fun t ↦ by
            apply Subtype.ext
            simp [L₁, F₁])
          (fun t ↦ by
            apply Subtype.ext
            simp [L₂, F₁])
          (fun s ↦ by
            apply Subtype.ext
            simp [F₁, Circle.expLoop_apply])
      have hdeg23 : Circle.degree L₂ = Circle.degree L₃ :=
        Circle.degree_eq_of_homotopy L₂ L₃ F₂
          (fun t ↦ by
            apply Subtype.ext
            simp [L₂, F₂])
          (fun t ↦ by
            apply Subtype.ext
            have hsph : (Circle.expLoop t : ℂ) ∈ Metric.sphere (0 : ℂ) 1 :=
              Metric.mem_sphere.mpr (by rw [dist_zero_right, Circle.norm_coe])
            have hU_val : U (Circle.expLoop t : ℂ) = (Γ (Circle.expLoop t) : ℂ) := by
              dsimp only [U]
              rw [complexPoissonIntegral_eq_self_of_mem_sphere hsph, Circle.expLoop_apply, hγ]
            have hne : (Γ (Circle.expLoop t) : ℂ) ≠ 0 := Circle.coe_ne_zero _
            change (unitC (U (Circle.expLoop t : ℂ) - ((1 - (1 : ℝ) : ℝ) : ℂ) * U 0) : ℂ) =
              (Γ (Circle.expLoop t) : ℂ)
            rw [hU_val]
            simp only [sub_self, Complex.ofReal_zero, zero_mul, sub_zero, unitC, hne,
              ↓reduceDIte, Circle.norm_coe, Complex.ofReal_one, div_one])
          (fun s ↦ by
            apply Subtype.ext
            simp [F₂, Circle.expLoop_apply])
      rw [hdeg12, hdeg23]
      exact hΓ.degree_expLoop
    let L₄ : Path (unitC (a * (Circle.expLoop 0 : ℂ) + b * starRingEnd ℂ (Circle.expLoop 0 : ℂ)))
        (unitC (a * (Circle.expLoop 0 : ℂ) + b * starRingEnd ℂ (Circle.expLoop 0 : ℂ))) :=
      { toFun := fun t ↦
          unitC (a * (Circle.expLoop t : ℂ) + b * starRingEnd ℂ (Circle.expLoop t : ℂ))
        continuous_toFun := by
          refine ContinuousOn.comp_continuous hnormC_cont ?_ fun t ↦ ?_
          · have hexp_c : Continuous (fun t : I ↦ (Circle.expLoop t : ℂ)) :=
              continuous_subtype_val.comp Circle.expLoop.continuous
            exact (continuous_const.mul hexp_c).add
              (continuous_const.mul (Complex.continuous_conj.comp hexp_c))
          · intro heq0
            have hnorm_b : ‖b * starRingEnd ℂ (Circle.expLoop t : ℂ)‖ = ‖b‖ := by
              rw [norm_mul, Complex.norm_conj, Circle.norm_coe, mul_one]
            have hnorm_a : ‖a * (Circle.expLoop t : ℂ)‖ = ‖a‖ := by
              rw [norm_mul, Circle.norm_coe, mul_one]
            have hrev := norm_sub_norm_le (b * starRingEnd ℂ (Circle.expLoop t : ℂ))
              (-(a * (Circle.expLoop t : ℂ)))
            rw [sub_neg_eq_add, add_comm, heq0, norm_zero, norm_neg, hnorm_b, hnorm_a] at hrev
            linarith
        source' := rfl
        target' := by rw [Circle.expLoop.target, Circle.expLoop.source] }
    have hdeg14 : Circle.degree L₁ = Circle.degree L₄ := by
      have hU_cf : ContDiffOn ℝ ∞ U (Metric.ball (0 : ℂ) 1) := by
        intro z hz
        have hre : AnalyticAt ℝ (fun w ↦ (U w).re) z :=
          _root_.HarmonicAt.analyticAt ((hU_harm z hz).comp_CLM reCLM)
        have him : AnalyticAt ℝ (fun w ↦ (U w).im) z :=
          _root_.HarmonicAt.analyticAt ((hU_harm z hz).comp_CLM imCLM)
        have heq : U = fun w ↦ planarRealLinear 1 0 (ofRealCLM ((U w).re)) +
            planarRealLinear Complex.I 0 (ofRealCLM ((U w).im)) := by
          ext w
          simp [mul_comm Complex.I]
        rw [heq]
        exact ((((planarRealLinear 1 0).analyticAt _).comp
            ((ofRealCLM.analyticAt _).comp hre)).contDiffAt (n := ∞) |>.add
          ((((planarRealLinear Complex.I 0).analyticAt _).comp
            ((ofRealCLM.analyticAt _).comp him)).contDiffAt (n := ∞))).contDiffWithinAt
      let H_int : I × I → ℂ := fun p ↦
        let ζ : ℂ := (Circle.expLoop p.2 : ℂ)
        ∫ u in (0 : ℝ)..1,
          fderiv ℝ U (((u * (p.1 : ℝ) * r₀ : ℝ) : ℂ) * ζ) ζ
      have hH_val (p : I × I) :
          H_int p =
            let ζ : ℂ := (Circle.expLoop p.2 : ℂ)
            if (p.1 : ℝ) = 0 then
              a * ζ + b * starRingEnd ℂ ζ
            else
              (U (((p.1 : ℝ) * r₀ : ℝ) * ζ) - U 0) / (((p.1 : ℝ) * r₀ : ℝ) : ℂ) := by
        let ζ : ℂ := (Circle.expLoop p.2 : ℂ)
        dsimp only [H_int]
        split_ifs with hp0
        · have hint : (∫ u in (0 : ℝ)..1,
              fderiv ℝ U (((u * (p.1 : ℝ) * r₀ : ℝ) : ℂ) * ζ) ζ) =
            ∫ _ in (0 : ℝ)..1, fderiv ℝ U 0 ζ := by
            refine intervalIntegral.integral_congr fun u _ ↦ ?_
            simp [hp0]
          rw [hint, intervalIntegral.integral_const, sub_zero, one_smul,
            fderiv_apply_eq_planarWirtingerDeriv_add_planarWirtingerDerivBar
              (complexPoissonIntegral γ) 0 ζ]
        · let s : ℝ := (p.1 : ℝ) * r₀
          have hs_pos : 0 < s := mul_pos (lt_of_le_of_ne p.1.2.1 (Ne.symm hp0)) hr₀_pos
          have hs_lt_one : s < 1 :=
            (mul_le_of_le_one_left hr₀_pos.le p.1.2.2).trans_lt hr₀_lt_one
          have hseg_mem : ∀ u ∈ Icc (0 : ℝ) 1, ((u * s : ℝ) : ℂ) * ζ ∈ Metric.ball (0 : ℂ) 1 := by
            intro u hu
            rw [Metric.mem_ball, dist_zero_right, norm_mul, Complex.norm_real,
              Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hu.1 hs_pos.le), Circle.norm_coe, mul_one]
            exact (mul_le_of_le_one_left hs_pos.le hu.2).trans_lt hs_lt_one
          have hderiv_u : ∀ u ∈ uIcc (0 : ℝ) 1,
              HasDerivAt (fun τ : ℝ ↦ U (((τ * s : ℝ) : ℂ) * ζ))
                ((s : ℂ) * fderiv ℝ U (((u * s : ℝ) : ℂ) * ζ) ζ) u := by
            intro u hu
            rw [uIcc_of_le zero_le_one] at hu
            have hlin : HasDerivAt (fun τ : ℝ ↦ ((τ * s : ℝ) : ℂ) * ζ) ((s : ℂ) * ζ) u := by
              have h1 : HasDerivAt (fun τ : ℝ ↦ ((τ * s : ℝ) : ℂ)) (((1 * s : ℝ) : ℂ)) u :=
                ((hasDerivAt_id u).mul_const s).ofReal_comp
              convert h1.mul_const ζ using 1
              push_cast
              ring
            have hU_at : HasFDerivAt U (fderiv ℝ U (((u * s : ℝ) : ℂ) * ζ))
                (((u * s : ℝ) : ℂ) * ζ) :=
              ((hU_harm _ (hseg_mem u hu)).1.differentiableAt (by norm_num)).hasFDerivAt
            have hcomp := hU_at.comp_hasDerivAt u hlin
            have hsmul : ((s : ℂ) * ζ) = s • ζ := by rw [Complex.real_smul]
            rw [hsmul, ContinuousLinearMap.map_smul, Complex.real_smul] at hcomp
            exact hcomp
          have hint_cont : ContinuousOn
              (fun u : ℝ ↦ (s : ℂ) * fderiv ℝ U (((u * s : ℝ) : ℂ) * ζ) ζ) (uIcc (0 : ℝ) 1) := by
            rw [uIcc_of_le zero_le_one]
            have hfderiv_cont := hU_cf.continuousOn_fderiv_of_isOpen Metric.isOpen_ball (by simp)
            refine continuousOn_const.mul ?_
            have harg_cont : ContinuousOn (fun u : ℝ ↦ ((u * s : ℝ) : ℂ) * ζ) (Icc (0 : ℝ) 1) :=
              ((Complex.continuous_ofReal.comp (continuous_id.mul continuous_const)).mul
                continuous_const).continuousOn
            exact (hfderiv_cont.comp harg_cont hseg_mem).clm_apply continuousOn_const
          have hftc :=
            intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv_u hint_cont.intervalIntegrable
          simp only [zero_mul, Complex.ofReal_zero, one_mul] at hftc
          rw [intervalIntegral.integral_const_mul] at hftc
          have hs_ne : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs_pos.ne'
          have hftc' : (∫ u in (0 : ℝ)..1,
              fderiv ℝ U (((u * (p.1 : ℝ) * r₀ : ℝ) : ℂ) * (Circle.expLoop p.2 : ℂ))
                (Circle.expLoop p.2 : ℂ)) * (((p.1 : ℝ) * r₀ : ℝ) : ℂ) =
              U ((((p.1 : ℝ) * r₀ : ℝ) : ℂ) * (Circle.expLoop p.2 : ℂ)) - U 0 := by
            have hftc_assoc : (∫ u in (0 : ℝ)..1, fderiv ℝ U (((u * s : ℝ) : ℂ) * ζ) ζ) * (s : ℂ) =
                U ((s : ℂ) * ζ) - U 0 := by
              rw [mul_comm]
              exact hftc
            simpa only [s, ζ, mul_assoc] using hftc_assoc
          exact eq_div_of_mul_eq hs_ne hftc'
      have hH_bound (p : I × I) : (‖b‖ - ‖a‖) / 2 ≤ ‖H_int p‖ := by
        rw [hH_val p]
        let ζ : ℂ := (Circle.expLoop p.2 : ℂ)
        have hζnorm : ‖ζ‖ = 1 := Circle.norm_coe _
        have hlin_ge : ‖b‖ - ‖a‖ ≤ ‖a * ζ + b * starRingEnd ℂ ζ‖ := by
          have h1 := norm_sub_norm_le (b * starRingEnd ℂ ζ) (-(a * ζ))
          rw [sub_neg_eq_add, add_comm, norm_neg, norm_mul, Complex.norm_conj, hζnorm, mul_one,
            norm_mul, hζnorm, mul_one] at h1
          exact h1
        dsimp only
        split_ifs with hp0
        · linarith
        · have hp_pos : 0 < (p.1 : ℝ) := lt_of_le_of_ne p.1.2.1 (Ne.symm hp0)
          let s : ℝ := (p.1 : ℝ) * r₀
          have hs_pos : 0 < s := mul_pos hp_pos hr₀_pos
          have hs_lt_δ : s < δ := by
            have h1 : s ≤ r₀ := mul_le_of_le_one_left hr₀_pos.le p.1.2.2
            have h2 : r₀ ≤ δ / 2 := min_le_left _ _
            linarith
          have hw_dist : dist ((s : ℂ) * ζ) 0 < δ := by
            rw [dist_zero_right, norm_mul, Complex.norm_real, Real.norm_eq_abs,
              abs_of_pos hs_pos, hζnorm, mul_one]
            exact hs_lt_δ
          have hbnd := hδ_bound hw_dist
          rw [id_eq, norm_mul, Complex.norm_real, Real.norm_eq_abs,
            abs_of_pos hs_pos, hζnorm, mul_one] at hbnd
          have hlin_eq : planarRealLinear a b ((s : ℂ) * ζ) =
              (s : ℂ) * (a * ζ + b * starRingEnd ℂ ζ) := by
            simp only [planarRealLinear_apply, map_mul, Complex.conj_ofReal]
            ring
          rw [hlin_eq] at hbnd
          have hdiv_diff :
              (U ((s : ℂ) * ζ) - U 0) / (s : ℂ) - (a * ζ + b * starRingEnd ℂ ζ) =
                (U ((s : ℂ) * ζ) - U 0 - (s : ℂ) * (a * ζ + b * starRingEnd ℂ ζ)) / (s : ℂ) := by
            field_simp [Complex.ofReal_ne_zero.mpr hs_pos.ne']
          have herr_le : ‖(U ((s : ℂ) * ζ) - U 0) / (s : ℂ) -
              (a * ζ + b * starRingEnd ℂ ζ)‖ ≤ (‖b‖ - ‖a‖) / 2 := by
            rw [hdiv_diff, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs_pos,
              div_le_iff₀ hs_pos]
            exact hbnd
          have htri := norm_sub_norm_le (a * ζ + b * starRingEnd ℂ ζ)
            ((a * ζ + b * starRingEnd ℂ ζ) - (U ((s : ℂ) * ζ) - U 0) / (s : ℂ))
          rw [sub_sub_cancel, norm_sub_rev] at htri
          linarith
      have hH_cont : Continuous H_int := by
        have hfderiv_cont := hU_cf.continuousOn_fderiv_of_isOpen Metric.isOpen_ball (by simp)
        let clamp01 : ℝ → ℝ := fun u ↦ max 0 (min 1 u)
        have hclamp_cont : Continuous clamp01 :=
          continuous_const.max (continuous_const.min continuous_id)
        have hH_eq : H_int = fun p : I × I ↦ ∫ u in (0 : ℝ)..1,
            fderiv ℝ U (((clamp01 u * (p.1 : ℝ) * r₀ : ℝ) : ℂ) * (Circle.expLoop p.2 : ℂ))
              (Circle.expLoop p.2 : ℂ) := by
          ext p
          refine intervalIntegral.integral_congr fun u hu ↦ ?_
          rw [uIcc_of_le zero_le_one] at hu
          have hc : clamp01 u = u :=
            (max_eq_right (le_min zero_le_one hu.1)).trans (min_eq_right hu.2)
          simp only [hc]
        rw [hH_eq]
        refine intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
          (μ := MeasureTheory.volume)
          (f := fun p : I × I ↦ fun u : ℝ ↦
            fderiv ℝ U (((clamp01 u * (p.1 : ℝ) * r₀ : ℝ) : ℂ) * (Circle.expLoop p.2 : ℂ))
              (Circle.expLoop p.2 : ℂ)) ?_ 0 1
        refine continuousOn_univ.mp ?_
        have h1 : Continuous (fun q : (I × I) × ℝ ↦
            ((clamp01 q.2 * (q.1.1 : ℝ) * r₀ : ℝ) : ℂ)) :=
          Complex.continuous_ofReal.comp
            (((hclamp_cont.comp continuous_snd).mul
              (continuous_subtype_val.comp (continuous_fst.comp continuous_fst))).mul
              continuous_const)
        have h2 : Continuous (fun q : (I × I) × ℝ ↦ (Circle.expLoop q.1.2 : ℂ)) :=
          continuous_subtype_val.comp (Circle.expLoop.continuous.comp
            (continuous_snd.comp continuous_fst))
        refine (hfderiv_cont.comp (h1.continuousOn.mul h2.continuousOn) fun q _ ↦ ?_).clm_apply
          h2.continuousOn
        have hcl_nonneg : 0 ≤ clamp01 q.2 := le_max_left 0 _
        have hcl_le : clamp01 q.2 ≤ 1 := max_le zero_le_one (min_le_left 1 q.2)
        rw [Metric.mem_ball, dist_zero_right]
        change ‖((clamp01 q.2 * (q.1.1 : ℝ) * r₀ : ℝ) : ℂ) * (Circle.expLoop q.1.2 : ℂ)‖ < 1
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (mul_nonneg (mul_nonneg hcl_nonneg q.1.1.2.1) hr₀_pos.le),
          Circle.norm_coe, mul_one]
        have h1' : clamp01 q.2 * (q.1.1 : ℝ) ≤ 1 := by
          nlinarith [hcl_nonneg, hcl_le, q.1.1.2.1, q.1.1.2.2]
        calc
          clamp01 q.2 * (q.1.1 : ℝ) * r₀ ≤ 1 * r₀ :=
            mul_le_mul_of_nonneg_right h1' hr₀_pos.le
          _ = r₀ := one_mul _
          _ < 1 := hr₀_lt_one
      have hunitC_div (w : ℂ) : unitC (w / (r₀ : ℂ)) = unitC w := by
        by_cases hw : w = 0
        · simp [unitC, hw]
        · have hr₀_ne : (r₀ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr₀_pos.ne'
          have hw_div : w / (r₀ : ℂ) ≠ 0 := div_ne_zero hw hr₀_ne
          apply Subtype.ext
          simp only [unitC, hw_div, hw, ↓reduceDIte, norm_div, Complex.norm_real,
            Real.norm_eq_abs, abs_of_pos hr₀_pos]
          push_cast
          field_simp [hr₀_ne, Complex.ofReal_ne_zero.mpr (norm_pos_iff.mpr hw).ne']
      let F₃ : C(I × I, Circle) :=
        ⟨fun p ↦ unitC (H_int p),
          ContinuousOn.comp_continuous hnormC_cont hH_cont fun p heq0 ↦ by
            have h1 := hH_bound p
            rw [heq0, norm_zero] at h1
            linarith⟩
      exact (Circle.degree_eq_of_homotopy L₄ L₁ F₃
        (fun t ↦ by
          apply Subtype.ext
          have hv := hH_val (0, t)
          simp only [Set.Icc.coe_zero, ↓reduceIte] at hv
          simp [L₄, F₃, hv])
        (fun t ↦ by
          apply Subtype.ext
          have hv := hH_val (1, t)
          simp only [Set.Icc.coe_one, one_ne_zero, ↓reduceIte, one_mul] at hv
          change (unitC (H_int (1, t)) : ℂ) =
            (unitC (U ((r₀ : ℂ) * (Circle.expLoop t : ℂ)) - U 0) : ℂ)
          rw [hv, hunitC_div])
        (fun s ↦ by
          apply Subtype.ext
          simp [F₃, H_int, Circle.expLoop_apply])).symm
    let L₅ : Path (unitC (b * starRingEnd ℂ (Circle.expLoop 0 : ℂ)))
        (unitC (b * starRingEnd ℂ (Circle.expLoop 0 : ℂ))) :=
      { toFun := fun t ↦ unitC (b * starRingEnd ℂ (Circle.expLoop t : ℂ))
        continuous_toFun := by
          refine ContinuousOn.comp_continuous hnormC_cont ?_ fun t ↦ ?_
          · exact continuous_const.mul (Complex.continuous_conj.comp
              (continuous_subtype_val.comp Circle.expLoop.continuous))
          · intro heq0
            have h1 : ‖b * starRingEnd ℂ (Circle.expLoop t : ℂ)‖ = ‖b‖ := by
              rw [norm_mul, Complex.norm_conj, Circle.norm_coe, mul_one]
            rw [heq0, norm_zero] at h1
            linarith [norm_nonneg a]
        source' := rfl
        target' := by rw [Circle.expLoop.target, Circle.expLoop.source] }
    have hdeg45 : Circle.degree L₄ = Circle.degree L₅ := by
      let F₄ : C(I × I, Circle) :=
        ⟨fun p ↦ unitC (((1 - (p.1 : ℝ) : ℝ) : ℂ) * a * (Circle.expLoop p.2 : ℂ) +
            b * starRingEnd ℂ (Circle.expLoop p.2 : ℂ)), by
          refine ContinuousOn.comp_continuous hnormC_cont ?_ fun p ↦ ?_
          · have hexp_c : Continuous (fun p : I × I ↦ (Circle.expLoop p.2 : ℂ)) :=
              continuous_subtype_val.comp (Circle.expLoop.continuous.comp continuous_snd)
            exact (((Complex.continuous_ofReal.comp
              (continuous_const.sub (continuous_subtype_val.comp continuous_fst))).mul
              continuous_const).mul hexp_c).add
              (continuous_const.mul (Complex.continuous_conj.comp hexp_c))
          · intro heq0
            let ζ : ℂ := (Circle.expLoop p.2 : ℂ)
            have hnorm_b : ‖b * starRingEnd ℂ ζ‖ = ‖b‖ := by
              rw [norm_mul, Complex.norm_conj, Circle.norm_coe, mul_one]
            have hnorm_a : ‖((1 - (p.1 : ℝ) : ℝ) : ℂ) * a * ζ‖ ≤ ‖a‖ := by
              rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
                abs_of_nonneg (sub_nonneg.mpr p.1.2.2), Circle.norm_coe, mul_one]
              exact mul_le_of_le_one_left (norm_nonneg a) (sub_le_self _ p.1.2.1)
            have hrev := norm_sub_norm_le (b * starRingEnd ℂ ζ)
              (-(((1 - (p.1 : ℝ) : ℝ) : ℂ) * a * ζ))
            rw [sub_neg_eq_add, add_comm, heq0, norm_zero, norm_neg, hnorm_b] at hrev
            linarith⟩
      exact Circle.degree_eq_of_homotopy L₄ L₅ F₄
        (fun t ↦ by
          apply Subtype.ext
          simp [L₄, F₄])
        (fun t ↦ by
          apply Subtype.ext
          simp [L₅, F₄])
        (fun s ↦ by
          apply Subtype.ext
          simp [F₄, Circle.expLoop_apply])
    have hb_ne : b ≠ 0 := by
      intro hb0
      rw [hb0, norm_zero] at hab
      linarith [norm_nonneg a]
    have hdeg5 : Circle.degree L₅ = -1 := by
      let u_b : ℂ := b / (‖b‖ : ℂ)
      have hub_norm : ‖u_b‖ = 1 := by
        simp only [u_b, norm_div, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos (norm_pos_iff.mpr hb_ne)]
        exact div_self (norm_pos_iff.mpr hb_ne).ne'
      have hub_polar : Complex.exp ((Complex.arg u_b : ℂ) * Complex.I) = u_b := by
        have h := Complex.norm_mul_exp_arg_mul_I u_b
        rwa [hub_norm, Complex.ofReal_one, one_mul] at h
      refine Circle.degree_eq_of_sub_eq L₅
        (θ := fun t : I ↦ Complex.arg u_b - 2 * Real.pi * (t : ℝ)) (by fun_prop) (fun t ↦ ?_) ?_
      · apply Subtype.ext
        have hconj_exp : starRingEnd ℂ (Circle.expLoop t : ℂ) =
            Complex.exp (((-(2 * Real.pi * (t : ℝ)) : ℝ) : ℂ) * Complex.I) := by
          rw [Circle.expLoop_apply, Circle.coe_exp, ← Complex.exp_conj]
          congr 1
          simp only [map_mul, Complex.conj_ofReal, Complex.conj_I]
          push_cast
          ring
        have hterm_ne : b * Complex.exp (((-(2 * Real.pi * (t : ℝ)) : ℝ) : ℂ) * Complex.I) ≠ 0 :=
          mul_ne_zero hb_ne (Complex.exp_ne_zero _)
        have hnorm_term :
            ‖b * Complex.exp (((-(2 * Real.pi * (t : ℝ)) : ℝ) : ℂ) * Complex.I)‖ = ‖b‖ := by
          rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]
        change (Circle.exp (Complex.arg u_b - 2 * Real.pi * (t : ℝ)) : ℂ) =
          (unitC (b * starRingEnd ℂ (Circle.expLoop t : ℂ)) : ℂ)
        rw [hconj_exp]
        simp only [unitC, hterm_ne, ↓reduceDIte, hnorm_term, Circle.coe_exp]
        calc
          Complex.exp (((Complex.arg u_b - 2 * Real.pi * (t : ℝ) : ℝ) : ℂ) * Complex.I)
              = Complex.exp ((Complex.arg u_b : ℂ) * Complex.I) *
                  Complex.exp (((-(2 * Real.pi * (t : ℝ)) : ℝ) : ℂ) * Complex.I) := by
                rw [← Complex.exp_add]
                congr 1
                push_cast
                ring
          _ = u_b * Complex.exp (((-(2 * Real.pi * (t : ℝ)) : ℝ) : ℂ) * Complex.I) := by
                rw [hub_polar]
          _ = b * Complex.exp (((-(2 * Real.pi * (t : ℝ)) : ℝ) : ℂ) * Complex.I) / (‖b‖ : ℂ) := by
                dsimp only [u_b]
                ring
      · simp only [Set.Icc.coe_one, mul_one, Set.Icc.coe_zero, mul_zero, sub_zero,
          Int.cast_neg, Int.cast_one]
        ring
    linarith [hdeg_pos, hdeg14, hdeg45, hdeg5]
  rw [isSensePreservingOn_iff_complexJacobian_pos]
  intro z hz
  by_contra hle
  push Not at hle
  have hJz_ne : complexJacobian U z ≠ 0 := complexJacobian_complexPoissonIntegral_ne_zero hΓ hγ hz
  have hJz_neg : complexJacobian U z < 0 := lt_of_le_of_ne hle hJz_ne
  let seg : ℝ → ℂ := fun t ↦ (t : ℂ) * z
  have hseg_maps : ∀ t ∈ Icc (0 : ℝ) 1, seg t ∈ Metric.ball (0 : ℂ) 1 := by
    intro t ht
    rw [Metric.mem_ball, dist_zero_right] at hz ⊢
    dsimp only [seg]
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht.1]
    exact (mul_le_of_le_one_left (norm_nonneg z) ht.2).trans_lt hz
  have hcomp_cont : ContinuousOn (fun t : ℝ ↦ complexJacobian U (seg t)) (Icc (0 : ℝ) 1) :=
    hJ_cont.comp (by fun_prop) hseg_maps
  have h0_mem_iv : (0 : ℝ) ∈ Icc (complexJacobian U (seg 1)) (complexJacobian U (seg 0)) := by
    simp only [seg, Complex.ofReal_one, one_mul, Complex.ofReal_zero, zero_mul, Set.mem_Icc]
    exact ⟨hJz_neg.le, hJ0_pos.le⟩
  obtain ⟨t₀, ht₀_mem, ht₀_zero⟩ := intermediate_value_Icc' zero_le_one hcomp_cont h0_mem_iv
  exact complexJacobian_complexPoissonIntegral_ne_zero hΓ hγ (hseg_maps t₀ ht₀_mem) ht₀_zero

/-- **Disk Radó--Kneser--Choquet theorem (full harmonic diffeomorphism,
`\label{rkc:thm-disk-rkc}`)**: for any orientation-preserving $C^\infty$ circle diffeomorphism
$\Gamma$ and boundary function $\gamma$ agreeing with $\Gamma$ on the unit circle,
$U = \mathcal{P}[\gamma]$ is a harmonic $C^\infty$ diffeomorphism from `Metric.ball (0 : ℂ) 1` onto
`Metric.ball (0 : ℂ) 1`. -/
theorem isHarmonicDiffeomorphOn_complexPoissonIntegral_ball {Γ : Circle → Circle}
    (hΓ : IsOrientationPreservingCircleDiffeo Γ) {γ : ℂ → ℂ}
    (hγ : ∀ t : ℝ, γ (Circle.exp t) = (Γ (Circle.exp t) : ℂ)) :
    IsHarmonicDiffeomorphOn (complexPoissonIntegral γ)
      (Metric.ball (0 : ℂ) 1) (Metric.ball (0 : ℂ) 1) :=
  isHarmonicDiffeomorphOn_of_bijOn isOpen_ball isOpen_ball
    (harmonicOnNhd_complexPoissonIntegral (continuousOn_of_circleExp_eq hΓ hγ))
    (bijOn_complexPoissonIntegral_ball hΓ hγ)

end DiskRadoKneserChoquet

/-! ### Normalized convex harmonic mappings via real-linear postcomposition -/

section NormalizedConvex

/-- **Normalized convex harmonic mappings via real-linear postcomposition
(`\label{rkc:prop-normalized-convex}`)**: if $U$ is a sense-preserving harmonic diffeomorphism from
$\mathbb{D}$ onto $\mathbb{D}$ and $T(w) = \alpha w + \beta \overline{w}$ ($|\beta| < |\alpha|$)
satisfies $\alpha U_z(0) + \beta \overline{U_{\bar z}(0)} = 1$ and
$\alpha U_{\bar z}(0) + \beta \overline{U_z(0)} = 0$, then $f(z) = T(U(z) - U(0))$ belongs to
$\mathcal{K}_H^0$. -/
theorem isConvexHarmonicZero_planarRealLinear_sub_zero {U : ℂ → ℂ}
    (hU_diffeo : IsHarmonicDiffeomorphOn U (Metric.ball (0 : ℂ) 1) (Metric.ball (0 : ℂ) 1))
    (hU_sp : IsSensePreservingOn U (Metric.ball (0 : ℂ) 1))
    {α β : ℂ} (hαβ : ‖β‖ < ‖α‖)
    (h1 : α * planarWirtingerDeriv U 0 + β * starRingEnd ℂ (planarWirtingerDerivBar U 0) = 1)
    (h2 : α * planarWirtingerDerivBar U 0 + β * starRingEnd ℂ (planarWirtingerDeriv U 0) = 0) :
    IsConvexHarmonicZero (fun z ↦ planarRealLinear α β (U z - U 0)) := by
  have hdet_pos : 0 < ‖α‖ ^ 2 - ‖β‖ ^ 2 := by
    nlinarith [norm_nonneg α, norm_nonneg β]
  have hsub_diffeo := isHarmonicDiffeomorphOn_sub_const hU_diffeo (U 0)
  have hf_diffeo := isHarmonicDiffeomorphOn_planarRealLinear_comp hdet_pos.ne' hsub_diffeo
  have hsub_sp : IsSensePreservingOn (fun z ↦ U z - U 0) (Metric.ball (0 : ℂ) 1) :=
    isSensePreservingOn_sub_const hU_sp (U 0)
  have hf_sp : IsSensePreservingOn (fun z ↦ planarRealLinear α β (U z - U 0))
      (Metric.ball (0 : ℂ) 1) :=
    isSensePreservingOn_planarRealLinear_comp hαβ hsub_sp
  have hconv : Convex ℝ ((fun z ↦ planarRealLinear α β (U z - U 0)) '' Metric.ball (0 : ℂ) 1) := by
    rw [hf_diffeo.bijOn.image_eq]
    have hball_sub : Convex ℝ ((fun w ↦ w - U 0) '' Metric.ball (0 : ℂ) 1) := by
      have heq : (fun w : ℂ ↦ w - U 0) '' Metric.ball (0 : ℂ) 1 =
          Metric.ball (-U 0) 1 := by
        ext w
        simp only [Set.mem_image, Metric.mem_ball, dist_eq_norm]
        exact ⟨by rintro ⟨z, hz, rfl⟩; simpa [sub_eq_add_neg, add_comm] using hz,
          fun hw ↦ ⟨w + U 0, by simpa [sub_eq_add_neg, add_comm] using hw, by ring⟩⟩
      rw [heq]
      exact convex_ball (-U 0) 1
    exact hball_sub.linear_image (planarRealLinear α β).toLinearMap
  have h0_mem : (0 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := Metric.mem_ball_self zero_lt_one
  have hU_diff0 : DifferentiableAt ℝ U 0 :=
    (hU_diffeo.harmonicOnNhd 0 h0_mem).1.differentiableAt (by norm_num)
  have hsub_diff0 : DifferentiableAt ℝ (fun z ↦ U z - U 0) 0 :=
    hU_diff0.sub (differentiableAt_const _)
  have hdz0 : planarWirtingerDeriv (fun z ↦ planarRealLinear α β (U z - U 0)) 0 = 1 := by
    change planarWirtingerDeriv (planarRealLinear α β ∘ fun z ↦ U z - U 0) 0 = 1
    rw [planarWirtingerDeriv_comp (planarRealLinear α β).differentiableAt hsub_diff0,
      planarWirtingerDeriv_planarRealLinear, planarWirtingerDerivBar_planarRealLinear,
      planarWirtingerDeriv_sub_const, planarWirtingerDerivBar_sub_const]
    exact h1
  have hdzb0 : planarWirtingerDerivBar (fun z ↦ planarRealLinear α β (U z - U 0)) 0 = 0 := by
    change planarWirtingerDerivBar (planarRealLinear α β ∘ fun z ↦ U z - U 0) 0 = 0
    rw [planarWirtingerDerivBar_comp (planarRealLinear α β).differentiableAt hsub_diff0,
      planarWirtingerDeriv_planarRealLinear, planarWirtingerDerivBar_planarRealLinear,
      planarWirtingerDeriv_sub_const, planarWirtingerDerivBar_sub_const]
    exact h2
  exact ⟨⟨⟨hf_diffeo.harmonicOnNhd, hf_diffeo.bijOn.injOn, hf_sp, by simp, hdz0⟩, hconv⟩, hdzb0⟩

end NormalizedConvex

end Complex

end
