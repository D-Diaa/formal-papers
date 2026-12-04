module

public import Mathlib.Analysis.Complex.RemovableSingularity
public import Mathlib.MeasureTheory.Function.Jacobian
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Integral.MeanInequalities
public import PaperLib.Analysis.CoronaCauchyBeltrami.BeltramiPullback
public import PaperLib.Analysis.CoronaCauchyBeltrami.StoilowFactorize
public import PaperLib.Dynamics.Complex.ClassK.Properties
public import PaperLib.Dynamics.Complex.FatouSullivan.ConstantRank
public import TauCeti.Analysis.Complex.Wirtinger.Weyl
public import TauCeti.Analysis.Sobolev.WeakDeriv.Basic

/-!
# Beltrami Conjugacy and Holomorphy on the Riemann Sphere

This module supplies the planar-to-sphere homeomorphism extension and local-to-global Beltrami
holomorphy lemmas for Sullivan's no-wandering-domains theorem:

1. `onePointHomeomorphOfHomeomorph` and `continuousOn_onePointHomeomorph`: extending planar
   homeomorphisms `ρ : ℂ ≃ₜ ℂ` to `OnePoint ℂ ≃ₜ OnePoint ℂ` fixing `∞`.
2. `differentiableOn_smooth_comp_symm`: if `G` is `C¹` and solves the same Beltrami equation as
   `ρ`, then `G ∘ ρ.symm` is holomorphic.
3. `isClassK_empty_conj_of_beltrami_invariant`: if `ρ` solves the Beltrami equation for an
   `f`-invariant compactly supported coefficient `μ`, then `Φ ∘ f ∘ Φ.symm` is globally holomorphic
   on `OnePoint ℂ` (of class `IsClassK ∅`).

## References

- Dennis Sullivan, *Quasiconformal homeomorphisms and dynamics I. Solution of the Fatou–Julia
  problem on wandering domains*, Annals of Mathematics (2) **122** (1985), no. 3, 401–418,
  DOI `10.2307/1971308`.
-/

public section

namespace PaperLib.Dynamics

open Complex _root_.Dynamics Filter MeasureTheory Metric Set Topology TopologicalSpace
open scoped ENNReal NNReal ComplexConjugate ContDiff Distributions Manifold

section BeltramiHolomorphy

/-! ### Section 1: Extension of planar homeomorphisms to `OnePoint ℂ` -/

/-- Extend a self-homeomorphism `ρ : ℂ ≃ₜ ℂ` to a self-homeomorphism `OnePoint ℂ ≃ₜ OnePoint ℂ`
fixing `OnePoint.infty`. -/
@[expose] noncomputable def onePointHomeomorphOfHomeomorph (ρ : ℂ ≃ₜ ℂ) :
    OnePoint ℂ ≃ₜ OnePoint ℂ where
  toFun := OnePoint.map ρ
  invFun := OnePoint.map ρ.symm
  left_inv z := by cases z <;> simp [OnePoint.map_infty, OnePoint.map_some]
  right_inv z := by cases z <;> simp [OnePoint.map_infty, OnePoint.map_some]
  continuous_toFun := by
    rw [OnePoint.continuous_iff]
    refine ⟨?_, OnePoint.continuous_coe.comp ρ.continuous⟩
    have hprop : Tendsto ρ (coclosedCompact ℂ) (coclosedCompact ℂ) := by
      rw [hasBasis_coclosedCompact.tendsto_iff hasBasis_coclosedCompact]
      intro K ⟨hK_cl, hK_cpt⟩
      refine ⟨ρ.symm '' K, ⟨ρ.symm.isClosedMap K hK_cl, hK_cpt.image ρ.symm.continuous⟩, ?_⟩
      intro x hx hmem
      exact hx ⟨ρ x, hmem, ρ.symm_apply_apply x⟩
    exact OnePoint.tendsto_coe_infty.comp hprop
  continuous_invFun := by
    rw [OnePoint.continuous_iff]
    refine ⟨?_, OnePoint.continuous_coe.comp ρ.symm.continuous⟩
    have hprop : Tendsto ρ.symm (coclosedCompact ℂ) (coclosedCompact ℂ) := by
      rw [hasBasis_coclosedCompact.tendsto_iff hasBasis_coclosedCompact]
      intro K ⟨hK_cl, hK_cpt⟩
      refine ⟨ρ '' K, ⟨ρ.isClosedMap K hK_cl, hK_cpt.image ρ.continuous⟩, ?_⟩
      intro x hx hmem
      exact hx ⟨ρ.symm x, hmem, ρ.apply_symm_apply x⟩
    exact OnePoint.tendsto_coe_infty.comp hprop

@[simp]
lemma onePointHomeomorphOfHomeomorph_coe (ρ : ℂ ≃ₜ ℂ) (z : ℂ) :
    onePointHomeomorphOfHomeomorph ρ (z : OnePoint ℂ) = ((ρ z : ℂ) : OnePoint ℂ) := rfl

@[simp]
lemma onePointHomeomorphOfHomeomorph_infty (ρ : ℂ ≃ₜ ℂ) :
    onePointHomeomorphOfHomeomorph ρ (OnePoint.infty : OnePoint ℂ) = OnePoint.infty := rfl

@[simp]
lemma onePointHomeomorphOfHomeomorph_symm (ρ : ℂ ≃ₜ ℂ) :
    (onePointHomeomorphOfHomeomorph ρ).symm = onePointHomeomorphOfHomeomorph ρ.symm := rfl

@[simp]
lemma onePointHomeomorphOfHomeomorph_refl :
    onePointHomeomorphOfHomeomorph (Homeomorph.refl ℂ) = Homeomorph.refl (OnePoint ℂ) := by
  ext z; cases z <;> rfl

/-- If `t ↦ ρ t w` is continuous on `s` for every `w : ℂ`, then `t ↦ Φ t z` is continuous on `s`
for every `z : OnePoint ℂ`. -/
theorem continuousOn_onePointHomeomorph {X : Type*} [TopologicalSpace X] {s : Set X}
    {ρ : X → (ℂ ≃ₜ ℂ)} (hcont : ∀ w : ℂ, ContinuousOn (fun t ↦ ρ t w) s) (z : OnePoint ℂ) :
    ContinuousOn (fun t ↦ onePointHomeomorphOfHomeomorph (ρ t) z) s := by
  cases z with
  | infty => exact continuousOn_const
  | coe w => exact OnePoint.continuous_coe.comp_continuousOn (hcont w)

/-! ### Section 2: Local Beltrami conjugacy for smooth and holomorphic maps -/

/-- If `F : ℂ → ℂ` is `ℂ`-differentiable at `z`, then `wirtingerCLM (fderiv ℝ F z) = deriv F z`
and `wirtingerBarCLM (fderiv ℝ F z) = 0`. -/
theorem wirtingerCLM_fderiv_of_differentiableAt {F : ℂ → ℂ} {z : ℂ}
    (hF : DifferentiableAt ℂ F z) :
    wirtingerCLM (fderiv ℝ F z) = deriv F z ∧ wirtingerBarCLM (fderiv ℝ F z) = 0 := by
  have h1 : fderiv ℝ F z 1 = deriv F z := by
    have := hF.hasDerivAt.hasFDerivAt.restrictScalars ℝ |>.fderiv
    rw [this]; simp
  have hI : fderiv ℝ F z I = I * deriv F z := by
    have := hF.hasDerivAt.hasFDerivAt.restrictScalars ℝ |>.fderiv
    rw [this]; simp
  constructor
  · rw [wirtingerCLM_apply, h1, hI]; ring_nf; simp [Complex.I_sq]; ring
  · rw [wirtingerBarCLM_apply, h1, hI]; ring_nf; simp [Complex.I_sq]

/-- For a `ℂ`-differentiable map `F` at `z`, `|(fderiv ℝ F z).det| = ‖deriv F z‖ ^ 2`. -/
private lemma abs_det_fderiv_of_differentiableAt {F : ℂ → ℂ} {z : ℂ}
    (hF : DifferentiableAt ℂ F z) :
    |(fderiv ℝ F z).det| = ‖deriv F z‖ ^ 2 := by
  have h1 : fderiv ℝ F z 1 = deriv F z := by
    rw [(hF.hasDerivAt.hasFDerivAt.restrictScalars ℝ).fderiv]; simp
  have hI : fderiv ℝ F z I = I * deriv F z := by
    rw [(hF.hasDerivAt.hasFDerivAt.restrictScalars ℝ).fderiv]; simp
  have hmat : LinearMap.toMatrix Complex.basisOneI Complex.basisOneI
      (fderiv ℝ F z).toLinearMap =
      !![(deriv F z).re, -(deriv F z).im; (deriv F z).im, (deriv F z).re] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [LinearMap.toMatrix_apply, Complex.coe_basisOneI, Complex.coe_basisOneI_repr, h1, hI]
  have hdet : (fderiv ℝ F z).det = Complex.normSq (deriv F z) := by
    change LinearMap.det (fderiv ℝ F z).toLinearMap = _
    rw [← LinearMap.det_toMatrix Complex.basisOneI, hmat, Matrix.det_fin_two_of,
      Complex.normSq_apply]
    ring
  rw [hdet, abs_of_nonneg (Complex.normSq_nonneg _), Complex.normSq_eq_norm_sq]

private lemma continuous_planarWirtingerDeriv_of_contDiff {f : ℂ → ℂ} (hf : ContDiff ℝ 1 f) :
    Continuous (planarWirtingerDeriv f) := by
  have heq : planarWirtingerDeriv f =
      fun z ↦ (2 : ℂ)⁻¹ * (fderiv ℝ f z 1 - I * fderiv ℝ f z I) :=
    funext (planarWirtingerDeriv_eq_fderiv f)
  rw [heq]
  have hfd := hf.continuous_fderiv one_ne_zero
  exact continuous_const.mul ((hfd.clm_apply continuous_const).sub
    (continuous_const.mul (hfd.clm_apply continuous_const)))

/-- If `G : ℂ → ℂ` is `C¹` on an open set `W` and satisfies the Beltrami equation for `μ₁` a.e.
on `W`, and `ρ₁` solves the Beltrami equation for `μ₁`, then `G ∘ ρ₁.symm` is holomorphic on
`ρ₁ '' W`. -/
theorem differentiableOn_smooth_comp_symm {k₁ : ℝ} {μ₁ G : ℂ → ℂ} {ρ₁ : ℂ ≃ₜ ℂ}
    (hρ₁ : IsCompactBeltramiSolution k₁ μ₁ ρ₁) (W : Opens ℂ)
    (hG_cd : ContDiffOn ℝ 1 G (W : Set ℂ))
    (hG_belt : ∀ᵐ z : ℂ ∂volume.restrict (W : Set ℂ),
      planarWirtingerDerivBar G z = μ₁ z * planarWirtingerDeriv G z) :
    DifferentiableOn ℂ (fun w : ℂ ↦ G (ρ₁.symm w)) (ρ₁ '' (W : Set ℂ)) := by
  set H : ℂ → ℂ := fun w ↦ G (ρ₁.symm w)
  let V : Opens ℂ := ⟨ρ₁ '' (W : Set ℂ), ρ₁.isOpenMap W W.isOpen⟩
  have hH_cont : ContinuousOn H (V : Set ℂ) := by
    refine hG_cd.continuousOn.comp ρ₁.symm.continuous.continuousOn ?_
    rintro w ⟨z, hz, rfl⟩; simpa using hz
  have hDG_cont : ContinuousOn (fderiv ℝ G) (W : Set ℂ) := by
    have h1 := hG_cd.continuousOn_fderivWithin W.isOpen.uniqueDiffOn (by simp)
    exact h1.congr fun z hz ↦ (fderivWithin_of_isOpen W.isOpen hz).symm
  have hG_diff : ∀ z ∈ (W : Set ℂ), DifferentiableAt ℝ G z := fun z hz ↦
    (hG_cd.differentiableOn one_ne_zero z hz).differentiableAt (W.isOpen.mem_nhds hz)
  have hG_weak : TauCeti.HasWeakFDerivOn volume W G (fderiv ℝ G) :=
    TauCeti.hasWeakFDerivOn_of_differentiableOn
      (hDG_cont.locallyIntegrableOn W.isOpen.measurableSet) hG_diff
  have hDG_l2 : TauCeti.MemLpLoc 2 (W : Set ℂ) (fderiv ℝ G) :=
    TauCeti.memLpLoc_iff.2 fun C hCW hC_cpt ↦
      (hDG_cont.mono hCW).memLp_restrict_of_subset_isCompact hC_cpt hC_cpt.measurableSet
        subset_rfl 2
  obtain ⟨p₁, _hp₁_fact, _hp₁1, hp₁_top, _R₁, hp₁_gt2, _hp₁_lt4, _hR₁_pos, _μ₁s, ρ₁s,
    _hμ₁s_prop, _hμ₁s_lim, hρ₁s_prop, hρ₁_unif, hρ₁_symm_unif, _hbar₁_Lp, _hμ₁_out,
    hbar₁_tend, hpart₁_tend⟩ := hρ₁.exists_smooth_approx
  have hweak0 : TauCeti.HasWeakConjWirtingerDerivOn volume V H 0 := by
    refine TauCeti.hasWeakConjWirtingerDerivOn_iff.2
      ⟨inferInstance, hH_cont.locallyIntegrableOn V.isOpen.measurableSet,
        locallyIntegrableOn_zero, fun φ ↦ ?_⟩
    have hibp := integral_conjWirtinger_comp_symm_of_approx
      (fun m ↦ (hρ₁s_prop m).1) (fun m ↦ (hρ₁s_prop m).2.1) (fun m ↦ (hρ₁s_prop m).2.2.1)
      hρ₁_unif hρ₁_symm_unif hp₁_gt2.le hp₁_top
      (measurable_planarWirtingerDeriv ρ₁).aestronglyMeasurable
      (measurable_planarWirtingerDerivBar ρ₁).aestronglyMeasurable
      hpart₁_tend hbar₁_tend hG_cd.continuousOn hG_weak hDG_l2 φ
    have hzero : ∫ z in (W : Set ℂ), (φ : ℂ → ℝ) (ρ₁ z) •
        (wirtingerBarCLM (fderiv ℝ G z) * planarWirtingerDeriv ρ₁ z -
          wirtingerCLM (fderiv ℝ G z) * planarWirtingerDerivBar ρ₁ z) = 0 := by
      refine integral_eq_zero_of_ae ?_
      filter_upwards [hG_belt, ae_restrict_of_ae hρ₁.ae_planarWirtingerDerivBar_eq] with z hGz hρz
      rw [wirtingerBarCLM_fderiv, wirtingerCLM_fderiv, hGz, hρz]
      have h0 : μ₁ z * planarWirtingerDeriv G z * planarWirtingerDeriv ρ₁ z -
          planarWirtingerDeriv G z * (μ₁ z * planarWirtingerDeriv ρ₁ z) = 0 := by ring
      rw [h0, smul_zero]; rfl
    rw [hibp, hzero, smul_zero]; simp
  exact hweak0.differentiableOn hH_cont

/-- If `F : ℂ → ℂ` is holomorphic and injective on an open set `W ⊆ ℂ` and intertwines `μ₁` and
`μ₂` via `μ₁ z * deriv F z = μ₂ (F z) * conj (deriv F z)` a.e. on `W`, then `ρ₂ ∘ F ∘ ρ₁.symm` is
holomorphic on `ρ₁ '' W`. -/
private lemma differentiableOn_beltrami_comp_holo_comp_symm {k₁ k₂ : ℝ} {μ₁ μ₂ F : ℂ → ℂ}
    {ρ₁ ρ₂ : ℂ ≃ₜ ℂ} (hρ₁ : IsCompactBeltramiSolution k₁ μ₁ ρ₁)
    (hρ₂ : IsCompactBeltramiSolution k₂ μ₂ ρ₂) (W : Opens ℂ)
    (hF_diff : DifferentiableOn ℂ F (W : Set ℂ)) (hF_inj : Set.InjOn F (W : Set ℂ))
    (hF_pb : ∀ᵐ z : ℂ ∂volume.restrict (W : Set ℂ),
      μ₁ z * deriv F z = μ₂ (F z) * conj (deriv F z)) :
    DifferentiableOn ℂ (fun w : ℂ ↦ ρ₂ (F (ρ₁.symm w))) (ρ₁ '' (W : Set ℂ)) := by
  set H : ℂ → ℂ := fun w ↦ ρ₂ (F (ρ₁.symm w))
  let V : Opens ℂ := ⟨ρ₁ '' (W : Set ℂ), ρ₁.isOpenMap W W.isOpen⟩
  have hF_cd : ContDiffOn ℝ 1 F (W : Set ℂ) :=
    (hF_diff.contDiffOn W.isOpen).restrict_scalars ℝ |>.of_le le_top
  have hF_cont : ContinuousOn F (W : Set ℂ) := hF_diff.continuousOn
  have hH_cont : ContinuousOn H (V : Set ℂ) := by
    refine (ρ₂.continuous.comp_continuousOn hF_cont).comp ρ₁.symm.continuous.continuousOn ?_
    rintro w ⟨z, hz, rfl⟩; simpa using hz
  obtain ⟨p₁, _hp₁_fact, _hp₁1, hp₁_top, _R₁, hp₁_gt2, _hp₁_lt4, _hR₁_pos, _μ₁s, ρ₁s,
    _hμ₁s_prop, _hμ₁s_lim, hρ₁s_prop, hρ₁_unif, hρ₁_symm_unif, _hbar₁_Lp, _hμ₁_out,
    hbar₁_tend, hpart₁_tend⟩ := hρ₁.exists_smooth_approx
  obtain ⟨p₂, _hp₂_fact, hp₂1, hp₂_top, _R₂, hp₂_gt2, _hp₂_lt4, _hR₂_pos, μ₂s, ρ₂s,
    hμ₂s_prop, hμ₂s_lim, hρ₂s_prop, hρ₂_unif, _hρ₂_symm_unif, _hbar₂_Lp, _hμ₂_out,
    _hbar₂_tend, hpart₂_tend⟩ := hρ₂.exists_smooth_approx
  have hGn_cd : ∀ n, ContDiffOn ℝ 1 (fun z ↦ ρ₂s n (F z)) (W : Set ℂ) := fun n ↦
    (hρ₂s_prop n).1.comp_contDiffOn hF_cd
  have hGn_fderiv : ∀ n, ∀ z ∈ (W : Set ℂ),
      fderiv ℝ (fun u ↦ ρ₂s n (F u)) z =
        (fderiv ℝ (ρ₂s n : ℂ → ℂ) (F z)).comp (fderiv ℝ F z) := fun n z hz ↦
    (((hρ₂s_prop n).1.differentiable one_ne_zero (F z)).hasFDerivAt.comp z
      ((hF_cd.differentiableOn one_ne_zero z hz).differentiableAt
        (W.isOpen.mem_nhds hz)).hasFDerivAt).fderiv
  have hGn_weak : ∀ n, TauCeti.HasWeakFDerivOn volume W (fun z ↦ ρ₂s n (F z))
      (fun z ↦ (fderiv ℝ (ρ₂s n : ℂ → ℂ) (F z)).comp (fderiv ℝ F z)) := fun n ↦ by
    have hcont : ContinuousOn (fderiv ℝ (fun u ↦ ρ₂s n (F u))) (W : Set ℂ) :=
      ((hGn_cd n).continuousOn_fderivWithin W.isOpen.uniqueDiffOn (by simp)).congr
        fun z hz ↦ (fderivWithin_of_isOpen W.isOpen hz).symm
    have hw : TauCeti.HasWeakFDerivOn volume W (fun z ↦ ρ₂s n (F z))
        (fderiv ℝ (fun u ↦ ρ₂s n (F u))) :=
      TauCeti.hasWeakFDerivOn_of_differentiableOn
        (hcont.locallyIntegrableOn W.isOpen.measurableSet) fun z hz ↦
        ((hGn_cd n).differentiableOn one_ne_zero z hz).differentiableAt (W.isOpen.mem_nhds hz)
    refine hw.congr_ae_deriv ?_
    filter_upwards [ae_restrict_mem W.isOpen.measurableSet] with z hz
    exact hGn_fderiv n z hz
  have hDGn_l2 : ∀ n, TauCeti.MemLpLoc 2 (W : Set ℂ)
      (fun z ↦ (fderiv ℝ (ρ₂s n : ℂ → ℂ) (F z)).comp (fderiv ℝ F z)) := fun n ↦ by
    have hcont : ContinuousOn (fun z ↦ (fderiv ℝ (ρ₂s n : ℂ → ℂ) (F z)).comp (fderiv ℝ F z))
        (W : Set ℂ) := by
      have h1 : ContinuousOn (fderiv ℝ (fun u ↦ ρ₂s n (F u))) (W : Set ℂ) :=
        ((hGn_cd n).continuousOn_fderivWithin W.isOpen.uniqueDiffOn (by simp)).congr
          fun z hz ↦ (fderivWithin_of_isOpen W.isOpen hz).symm
      exact h1.congr fun z hz ↦ (hGn_fderiv n z hz).symm
    exact TauCeti.memLpLoc_iff.2 fun C hCW hC_cpt ↦
      (hcont.mono hCW).memLp_restrict_of_subset_isCompact hC_cpt hC_cpt.measurableSet
        subset_rfl 2
  have hweak0 : TauCeti.HasWeakConjWirtingerDerivOn volume V H 0 := by
    refine TauCeti.hasWeakConjWirtingerDerivOn_iff.2
      ⟨inferInstance, hH_cont.locallyIntegrableOn V.isOpen.measurableSet,
        locallyIntegrableOn_zero, fun φ ↦ ?_⟩
    set K_supp : Set ℂ := tsupport (φ : ℂ → ℝ)
    have hK_cpt : IsCompact K_supp := φ.hasCompactSupport
    set K_W : Set ℂ := ρ₁.symm '' K_supp
    have hKW_cpt : IsCompact K_W := hK_cpt.image ρ₁.symm.continuous
    have hKW_sub : K_W ⊆ (W : Set ℂ) := by
      rintro z ⟨w, hw, rfl⟩
      rcases φ.tsupport_subset hw with ⟨z', hz', rfl⟩
      simpa [ρ₁.symm_apply_apply] using hz'
    have hibp : ∀ n,
        (∫ w, lineDeriv ℝ (φ : ℂ → ℝ) w 1 • ρ₂s n (F (ρ₁.symm w))) +
          I • (∫ w, lineDeriv ℝ (φ : ℂ → ℝ) w I • ρ₂s n (F (ρ₁.symm w))) =
        -(2 : ℂ) • ∫ z in (W : Set ℂ), (φ : ℂ → ℝ) (ρ₁ z) •
          (wirtingerBarCLM ((fderiv ℝ (ρ₂s n : ℂ → ℂ) (F z)).comp (fderiv ℝ F z)) *
              planarWirtingerDeriv ρ₁ z -
            wirtingerCLM ((fderiv ℝ (ρ₂s n : ℂ → ℂ) (F z)).comp (fderiv ℝ F z)) *
              planarWirtingerDerivBar ρ₁ z) := fun n ↦
      integral_conjWirtinger_comp_symm_of_approx
        (fun m ↦ (hρ₁s_prop m).1) (fun m ↦ (hρ₁s_prop m).2.1) (fun m ↦ (hρ₁s_prop m).2.2.1)
        hρ₁_unif hρ₁_symm_unif hp₁_gt2.le hp₁_top
        (measurable_planarWirtingerDeriv ρ₁).aestronglyMeasurable
        (measurable_planarWirtingerDerivBar ρ₁).aestronglyMeasurable
        hpart₁_tend hbar₁_tend ((hρ₂s_prop n).1.continuous.comp_continuousOn hF_cont)
        (hGn_weak n) (hDGn_l2 n) φ
    -- LHS converges to the weak ∂̄ pairing of `H`.
    have hLHS_dir : ∀ v : ℂ,
        Tendsto (fun n ↦ ∫ w, lineDeriv ℝ (φ : ℂ → ℝ) w v • ρ₂s n (F (ρ₁.symm w))) atTop
          (𝓝 (∫ w, lineDeriv ℝ (φ : ℂ → ℝ) w v • H w)) := by
      intro v
      have hld_cont : Continuous (fun w ↦ lineDeriv ℝ (φ : ℂ → ℝ) w v) := by
        have heq : (fun w ↦ lineDeriv ℝ (φ : ℂ → ℝ) w v) =
            fun w ↦ fderiv ℝ (φ : ℂ → ℝ) w v :=
          funext fun w ↦ (φ.contDiff.differentiable (by simp) w).lineDeriv_eq_fderiv
        rw [heq]
        exact (φ.contDiff.continuous_fderiv (by simp)).clm_apply continuous_const
      let bound : ℂ → ℝ :=
        K_supp.indicator fun w ↦ ‖lineDeriv ℝ (φ : ℂ → ℝ) w v‖ * (‖H w‖ + 1)
      have hbound_int : Integrable bound volume := by
        rw [integrable_indicator_iff hK_cpt.measurableSet]
        exact ((hld_cont.continuousOn.norm.mul
          ((hH_cont.mono φ.tsupport_subset).norm.add continuousOn_const))).integrableOn_compact
          hK_cpt
      have hev_close : ∀ᶠ n in atTop, ∀ y : ℂ, dist (ρ₂ y) (ρ₂s n y) < 1 :=
        (Metric.tendstoUniformly_iff.1 hρ₂_unif) 1 one_pos
      refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence bound ?_ ?_
        hbound_int ?_
      · refine Eventually.of_forall fun n ↦ ?_
        have hsupp_eq : (fun w ↦ lineDeriv ℝ (φ : ℂ → ℝ) w v • ρ₂s n (F (ρ₁.symm w))) =
            K_supp.indicator (fun w ↦ lineDeriv ℝ (φ : ℂ → ℝ) w v • ρ₂s n (F (ρ₁.symm w))) := by
          ext w
          by_cases hw : w ∈ K_supp
          · simp [indicator_of_mem hw]
          · simp [indicator_of_notMem hw, TauCeti.lineDeriv_of_notMem_tsupport hw v]
        rw [hsupp_eq]
        have hc : ContinuousOn (fun w ↦ lineDeriv ℝ (φ : ℂ → ℝ) w v • ρ₂s n (F (ρ₁.symm w)))
            K_supp :=
          hld_cont.continuousOn.smul
            ((((hρ₂s_prop n).1.continuous.comp_continuousOn hF_cont).comp
              ρ₁.symm.continuous.continuousOn (by
                rintro w hw; exact hKW_sub ⟨w, hw, rfl⟩)))
        exact (aestronglyMeasurable_indicator_iff hK_cpt.measurableSet).mpr
          (hc.aestronglyMeasurable hK_cpt.measurableSet)
      · filter_upwards [hev_close] with n hn
        refine ae_of_all _ fun w ↦ ?_
        by_cases hw : w ∈ K_supp
        · dsimp only [bound]
          rw [Set.indicator_of_mem hw, norm_smul]
          gcongr
          have hdist := hn (F (ρ₁.symm w))
          rw [dist_comm, dist_eq_norm] at hdist
          have htri : ‖ρ₂s n (F (ρ₁.symm w))‖ ≤
              ‖ρ₂s n (F (ρ₁.symm w)) - H w‖ + ‖H w‖ := norm_le_norm_sub_add _ _
          linarith
        · dsimp only [bound]
          rw [Set.indicator_of_notMem hw, TauCeti.lineDeriv_of_notMem_tsupport hw v,
            zero_smul, norm_zero]
      · refine ae_of_all _ fun w ↦ ?_
        exact (hρ₂_unif.tendsto_at (F (ρ₁.symm w))).const_smul (lineDeriv ℝ (φ : ℂ → ℝ) w v)
    have hLHS : Tendsto (fun n ↦
        (∫ w, lineDeriv ℝ (φ : ℂ → ℝ) w 1 • ρ₂s n (F (ρ₁.symm w))) +
          I • (∫ w, lineDeriv ℝ (φ : ℂ → ℝ) w I • ρ₂s n (F (ρ₁.symm w)))) atTop
        (𝓝 ((∫ w, lineDeriv ℝ (φ : ℂ → ℝ) w 1 • H w) +
          I • (∫ w, lineDeriv ℝ (φ : ℂ → ℝ) w I • H w))) :=
      (hLHS_dir 1).add ((hLHS_dir I).const_smul I)
    -- RHS converges to `0` via area formula + Cauchy–Schwarz + Hölder.
    have hRHS : Tendsto (fun n ↦
        -(2 : ℂ) • ∫ z in (W : Set ℂ), (φ : ℂ → ℝ) (ρ₁ z) •
          (wirtingerBarCLM ((fderiv ℝ (ρ₂s n : ℂ → ℂ) (F z)).comp (fderiv ℝ F z)) *
              planarWirtingerDeriv ρ₁ z -
            wirtingerCLM ((fderiv ℝ (ρ₂s n : ℂ → ℂ) (F z)).comp (fderiv ℝ F z)) *
              planarWirtingerDerivBar ρ₁ z)) atTop (𝓝 0) := by
      have hint_restrict : ∀ n,
          (∫ z in (W : Set ℂ), (φ : ℂ → ℝ) (ρ₁ z) •
            (wirtingerBarCLM ((fderiv ℝ (ρ₂s n : ℂ → ℂ) (F z)).comp (fderiv ℝ F z)) *
                planarWirtingerDeriv ρ₁ z -
              wirtingerCLM ((fderiv ℝ (ρ₂s n : ℂ → ℂ) (F z)).comp (fderiv ℝ F z)) *
                planarWirtingerDerivBar ρ₁ z)) =
          ∫ z in K_W, (φ : ℂ → ℝ) (ρ₁ z) •
            (wirtingerBarCLM ((fderiv ℝ (ρ₂s n : ℂ → ℂ) (F z)).comp (fderiv ℝ F z)) *
                planarWirtingerDeriv ρ₁ z -
              wirtingerCLM ((fderiv ℝ (ρ₂s n : ℂ → ℂ) (F z)).comp (fderiv ℝ F z)) *
                planarWirtingerDerivBar ρ₁ z) := by
        intro n
        refine setIntegral_eq_of_subset_of_ae_sdiff_eq_zero
          W.isOpen.measurableSet.nullMeasurableSet hKW_sub (ae_of_all _ fun z hz ↦ ?_)
        have hnotK : ρ₁ z ∉ K_supp := fun hmem ↦ hz.2 ⟨ρ₁ z, hmem, ρ₁.symm_apply_apply z⟩
        rw [image_eq_zero_of_notMem_tsupport hnotK, zero_smul]
      let μ₂₀ : ℂ → ℂ := hρ₂.isCompactBeltramiCoeff.aestronglyMeasurable.mk μ₂
      have hμ₂₀_sm : StronglyMeasurable μ₂₀ :=
        hρ₂.isCompactBeltramiCoeff.aestronglyMeasurable.stronglyMeasurable_mk
      have hμ₂₀_ae : μ₂ =ᵐ[volume] μ₂₀ :=
        hρ₂.isCompactBeltramiCoeff.aestronglyMeasurable.ae_eq_mk
      have hS2_null : volume {w : ℂ | μ₂ w ≠ μ₂₀ w} = 0 := ae_iff.1 hμ₂₀_ae
      obtain ⟨M₂, hM₂_sub, hM₂_meas, hM₂_vol⟩ := exists_measurable_superset_of_null hS2_null
      have hF_diff_KW : ∀ z ∈ K_W, DifferentiableAt ℂ F z := fun z hz ↦
        (hF_diff z (hKW_sub hz)).differentiableAt (W.isOpen.mem_nhds (hKW_sub hz))
      have hF_rdiff_KW : ∀ z ∈ K_W, DifferentiableAt ℝ F z := fun z hz ↦
        (hF_diff_KW z hz).restrictScalars ℝ
      have hnull_area :
          ∫⁻ z in K_W, ENNReal.ofReal |(fderiv ℝ F z).det| * M₂.indicator 1 (F z) ∂volume = 0 := by
        rw [← MeasureTheory.lintegral_image_eq_lintegral_abs_det_fderiv_mul volume
          hKW_cpt.measurableSet (fun z hz ↦ (hF_rdiff_KW z hz).hasFDerivAt.hasFDerivWithinAt)
          (hF_inj.mono hKW_sub) (M₂.indicator 1)]
        have hle : ∫⁻ w in F '' K_W, M₂.indicator 1 w ∂volume ≤ volume M₂ := by
          calc ∫⁻ w in F '' K_W, M₂.indicator 1 w ∂volume
              ≤ ∫⁻ w in (Set.univ : Set ℂ), M₂.indicator 1 w ∂volume :=
                lintegral_mono_set (subset_univ _)
            _ = volume M₂ := by rw [Measure.restrict_univ, lintegral_indicator_one hM₂_meas]
        exact nonpos_iff_eq_zero.1 (hle.trans hM₂_vol.le)
      have hF_meas_KW : AEMeasurable F (volume.restrict K_W) :=
        (hF_cont.mono hKW_sub).aemeasurable hKW_cpt.measurableSet
      have hdet_or_notM₂ : ∀ᵐ z : ℂ ∂volume.restrict K_W,
          |(fderiv ℝ F z).det| = 0 ∨ F z ∉ M₂ := by
        have hdet_meas : AEMeasurable (fun z ↦ ENNReal.ofReal |(fderiv ℝ F z).det|)
            (volume.restrict K_W) := by
          refine (ENNReal.continuous_ofReal.comp_continuousOn
            (((hF_diff.deriv W.isOpen).continuousOn.mono hKW_sub).norm.pow 2)).aemeasurable
            hKW_cpt.measurableSet |>.congr ?_
          filter_upwards [ae_restrict_mem hKW_cpt.measurableSet] with z hz
          exact congrArg ENNReal.ofReal (abs_det_fderiv_of_differentiableAt (hF_diff_KW z hz)).symm
        have hmeas_prod : AEMeasurable
            (fun z ↦ ENNReal.ofReal |(fderiv ℝ F z).det| * M₂.indicator 1 (F z))
            (volume.restrict K_W) :=
          hdet_meas.mul ((measurable_const.indicator hM₂_meas).comp_aemeasurable hF_meas_KW)
        have hae0 := (lintegral_eq_zero_iff' hmeas_prod).1 hnull_area
        filter_upwards [hae0] with z hz
        by_cases hM : F z ∈ M₂
        · left
          rw [Set.indicator_of_mem hM, Pi.one_apply, mul_one, Pi.zero_apply,
            ENNReal.ofReal_eq_zero] at hz
          exact le_antisymm hz (abs_nonneg _)
        · exact Or.inr hM
      obtain ⟨M_φ0, hM_φ0⟩ := hK_cpt.exists_bound_of_continuousOn φ.continuous.continuousOn
      set M_φ : ℝ := max M_φ0 0
      have hM_φ_nn : 0 ≤ M_φ := le_max_right _ _
      have hφ_le : ∀ w : ℂ, ‖(φ : ℂ → ℝ) w‖ ≤ M_φ := fun w ↦ by
        by_cases hw : w ∈ K_supp
        · exact (hM_φ0 w hw).trans (le_max_left _ _)
        · rw [image_eq_zero_of_notMem_tsupport hw, norm_zero]; exact hM_φ_nn
      let A : ℂ → ℝ≥0∞ := fun z ↦ ‖planarWirtingerDeriv ρ₁ z‖ₑ
      let B : ℕ → ℂ → ℝ≥0∞ := fun n z ↦
        ‖deriv F z‖ₑ * (‖planarWirtingerDeriv (ρ₂s n) (F z)‖ₑ * ‖μ₂s n (F z) - μ₂₀ (F z)‖ₑ)
      have hae_bound : ∀ n, ∀ᵐ z : ℂ ∂volume.restrict K_W,
          ‖(φ : ℂ → ℝ) (ρ₁ z) •
            (wirtingerBarCLM ((fderiv ℝ (ρ₂s n : ℂ → ℂ) (F z)).comp (fderiv ℝ F z)) *
                planarWirtingerDeriv ρ₁ z -
              wirtingerCLM ((fderiv ℝ (ρ₂s n : ℂ → ℂ) (F z)).comp (fderiv ℝ F z)) *
                planarWirtingerDerivBar ρ₁ z)‖ₑ ≤
          ENNReal.ofReal M_φ * (A z * B n z) := by
        intro n
        filter_upwards [ae_restrict_mem hKW_cpt.measurableSet,
          ae_restrict_of_ae hρ₁.ae_planarWirtingerDerivBar_eq,
          ae_restrict_of_ae_restrict_of_subset hKW_sub hF_pb,
          hdet_or_notM₂] with z hzKW hρ₁_b hpb_z hor
        have ⟨hFw, hFwb⟩ := wirtingerCLM_fderiv_of_differentiableAt (hF_diff_KW z hzKW)
        have hcomp_w : wirtingerCLM ((fderiv ℝ (ρ₂s n : ℂ → ℂ) (F z)).comp (fderiv ℝ F z)) =
            planarWirtingerDeriv (ρ₂s n) (F z) * deriv F z := by
          rw [wirtingerCLM_comp, hFw, hFwb, wirtingerCLM_fderiv, map_zero, mul_zero, add_zero]
        have hcomp_wb : wirtingerBarCLM ((fderiv ℝ (ρ₂s n : ℂ → ℂ) (F z)).comp (fderiv ℝ F z)) =
            planarWirtingerDerivBar (ρ₂s n) (F z) * conj (deriv F z) := by
          rw [wirtingerBarCLM_comp, hFw, hFwb, wirtingerBarCLM_fderiv, mul_zero, zero_add]
        rw [hcomp_w, hcomp_wb, hρ₁_b, (hρ₂s_prop n).2.2.2 (F z)]
        rcases hor with hdet0 | hnotM₂
        · have hd0 : deriv F z = 0 := by
            rw [abs_det_fderiv_of_differentiableAt (hF_diff_KW z hzKW), sq_eq_zero_iff,
              norm_eq_zero] at hdet0
            exact hdet0
          simp [hd0]
        · have hμ₂_eq : μ₂ (F z) = μ₂₀ (F z) := by_contra fun hne ↦ hnotM₂ (hM₂_sub hne)
          have halg : μ₂s n (F z) * planarWirtingerDeriv (ρ₂s n) (F z) * conj (deriv F z) *
                planarWirtingerDeriv ρ₁ z -
              planarWirtingerDeriv (ρ₂s n) (F z) * deriv F z *
                (μ₁ z * planarWirtingerDeriv ρ₁ z) =
              planarWirtingerDeriv ρ₁ z * conj (deriv F z) *
                planarWirtingerDeriv (ρ₂s n) (F z) * (μ₂s n (F z) - μ₂₀ (F z)) := by
            rw [← hμ₂_eq]
            linear_combination -planarWirtingerDeriv (ρ₂s n) (F z) *
              planarWirtingerDeriv ρ₁ z * hpb_z
          rw [halg, ← ofReal_norm, norm_smul, norm_mul, norm_mul, norm_mul, Complex.norm_conj]
          have hnorm_le : ‖(φ : ℂ → ℝ) (ρ₁ z)‖ *
              (‖planarWirtingerDeriv ρ₁ z‖ * ‖deriv F z‖ *
                ‖planarWirtingerDeriv (ρ₂s n) (F z)‖ * ‖μ₂s n (F z) - μ₂₀ (F z)‖) ≤
              M_φ * (‖planarWirtingerDeriv ρ₁ z‖ *
                (‖deriv F z‖ * (‖planarWirtingerDeriv (ρ₂s n) (F z)‖ *
                  ‖μ₂s n (F z) - μ₂₀ (F z)‖))) := by
            have := mul_le_mul_of_nonneg_right (hφ_le (ρ₁ z)) (by positivity :
              0 ≤ ‖planarWirtingerDeriv ρ₁ z‖ * ‖deriv F z‖ *
                ‖planarWirtingerDeriv (ρ₂s n) (F z)‖ * ‖μ₂s n (F z) - μ₂₀ (F z)‖)
            linarith
          refine (ENNReal.ofReal_le_ofReal hnorm_le).trans_eq ?_
          dsimp only [A, B]
          rw [ENNReal.ofReal_mul hM_φ_nn, ENNReal.ofReal_mul (norm_nonneg _),
            ENNReal.ofReal_mul (norm_nonneg _), ENNReal.ofReal_mul (norm_nonneg _),
            ofReal_norm, ofReal_norm, ofReal_norm, ofReal_norm]
      have hA_fin : (∫⁻ z in K_W, A z ^ (2 : ℝ) ∂volume) ^ (1 / (2 : ℝ)) ≠ ⊤ := by
        have hKW_int : IntegrableOn (fun z : ℂ ↦ ‖fderiv ℝ (ρ₁ : ℂ → ℂ) z‖ ^ 2) K_W volume :=
          hρ₁.isQuasiconformalHomeomorphOn.locallyIntegrableOn.integrableOn_compact_subset
            (subset_univ _) hKW_cpt
        have hlt : ∫⁻ z in K_W, A z ^ (2 : ℝ) ∂volume < ⊤ := by
          calc ∫⁻ z in K_W, A z ^ (2 : ℝ) ∂volume
              ≤ ∫⁻ z in K_W, ENNReal.ofReal (‖fderiv ℝ (ρ₁ : ℂ → ℂ) z‖ ^ 2) ∂volume := by
                refine lintegral_mono fun z ↦ ?_
                dsimp only [A]
                rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num),
                  Real.rpow_two]
                refine ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (norm_nonneg _) ?_ 2)
                rw [← wirtingerCLM_fderiv]; exact norm_wirtingerCLM_le _
            _ = ∫⁻ z in K_W, ‖‖fderiv ℝ (ρ₁ : ℂ → ℂ) z‖ ^ 2‖ₑ ∂volume := by
                refine lintegral_congr fun z ↦ ?_
                rw [← ofReal_norm, Real.norm_of_nonneg (sq_nonneg _)]
            _ < ⊤ := hKW_int.2
        exact ENNReal.rpow_ne_top_of_nonneg (by positivity) hlt.ne
      obtain ⟨R_img, hR_img⟩ := (hKW_cpt.image_of_continuousOn
        (hF_cont.mono hKW_sub)).isBounded.subset_closedBall (0 : ℂ)
      set B_img : Set ℂ := closedBall (0 : ℂ) R_img
      have hBimg_cpt : IsCompact B_img := isCompact_closedBall 0 R_img
      have hB_sq_le : ∀ n, ∫⁻ z in K_W, B n z ^ (2 : ℝ) ∂volume ≤
          ∫⁻ w in B_img,
            ‖planarWirtingerDeriv (ρ₂s n) w‖ₑ ^ (2 : ℝ) *
              ‖μ₂s n w - μ₂₀ w‖ₑ ^ (2 : ℝ) ∂volume := by
        intro n
        have hrew : ∀ z ∈ K_W, B n z ^ (2 : ℝ) =
            ENNReal.ofReal |(fderiv ℝ F z).det| *
              (‖planarWirtingerDeriv (ρ₂s n) (F z)‖ₑ ^ (2 : ℝ) *
                ‖μ₂s n (F z) - μ₂₀ (F z)‖ₑ ^ (2 : ℝ)) := fun z hz ↦ by
          dsimp only [B]
          rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),
            ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),
            abs_det_fderiv_of_differentiableAt (hF_diff_KW z hz), ← ofReal_norm,
            ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num), Real.rpow_two]
        rw [setLIntegral_congr_fun hKW_cpt.measurableSet hrew,
          ← MeasureTheory.lintegral_image_eq_lintegral_abs_det_fderiv_mul volume
            hKW_cpt.measurableSet (fun z hz ↦ (hF_rdiff_KW z hz).hasFDerivAt.hasFDerivWithinAt)
            (hF_inj.mono hKW_sub)
            (fun w ↦ ‖planarWirtingerDeriv (ρ₂s n) w‖ₑ ^ (2 : ℝ) *
              ‖μ₂s n w - μ₂₀ w‖ₑ ^ (2 : ℝ))]
        exact lintegral_mono_set hR_img
      have hp₂_gt2_real : 2 < p₂.toReal := by
        simpa using ENNReal.toReal_strict_mono hp₂_top hp₂_gt2
      set r : ℝ := p₂.toReal / 2
      have hr_gt1 : 1 < r := by dsimp [r]; linarith
      set s : ℝ := r / (r - 1)
      have hs_pos : 0 < s := div_pos (by linarith) (by linarith)
      have hrs : Real.HolderConjugate r s :=
        ⟨by dsimp [s]; rw [inv_one]; field_simp; ring, by linarith, hs_pos⟩
      have h22 : Real.HolderConjugate (2 : ℝ) 2 := ⟨by norm_num, by norm_num, by norm_num⟩
      obtain ⟨n₀, hn₀⟩ :=
        (hpart₂_tend.eventually (gt_mem_nhds (by norm_num : (0 : ℝ≥0∞) < 1))).exists
      have hpart₂_B_lt : eLpNorm (planarWirtingerDeriv ρ₂) p₂ (volume.restrict B_img) < ⊤ := by
        have hd0 : MemLp (planarWirtingerDeriv (ρ₂s n₀)) p₂ (volume.restrict B_img) :=
          (continuous_planarWirtingerDeriv_of_contDiff
            (hρ₂s_prop n₀).1).continuousOn.memLp_restrict_of_subset_isCompact hBimg_cpt
            hBimg_cpt.measurableSet subset_rfl p₂
        have hdiff0 : MemLp (fun w ↦ planarWirtingerDeriv (ρ₂s n₀) w - planarWirtingerDeriv ρ₂ w)
            p₂ (volume.restrict B_img) := by
          rw [memLp_iff]
          exact (eLpNorm_mono_measure _ Measure.restrict_le_self).trans_lt
            (hn₀.trans ENNReal.one_lt_top)
        have heq : planarWirtingerDeriv ρ₂ = fun w ↦
            planarWirtingerDeriv (ρ₂s n₀) w -
              (planarWirtingerDeriv (ρ₂s n₀) w - planarWirtingerDeriv ρ₂ w) :=
          funext fun _ ↦ by ring
        rw [heq]; exact (hd0.sub hdiff0).eLpNorm_lt_top
      set M_d2 : ℝ≥0∞ := 1 + eLpNorm (planarWirtingerDeriv ρ₂) p₂ (volume.restrict B_img)
      have hMd2_ne_top : M_d2 ≠ ⊤ :=
        (ENNReal.add_lt_top.2 ⟨ENNReal.one_lt_top, hpart₂_B_lt⟩).ne
      have hev_d2 : ∀ᶠ n in atTop,
          eLpNorm (planarWirtingerDeriv (ρ₂s n)) p₂ (volume.restrict B_img) ≤ M_d2 := by
        filter_upwards [hpart₂_tend.eventually
          (gt_mem_nhds (by norm_num : (0 : ℝ≥0∞) < 1))] with n hn
        have heq : planarWirtingerDeriv (ρ₂s n) = fun w ↦
            (planarWirtingerDeriv (ρ₂s n) w - planarWirtingerDeriv ρ₂ w) +
              planarWirtingerDeriv ρ₂ w := funext fun _ ↦ by ring
        rw [heq]
        refine (eLpNorm_add_le hp₂1.le).trans ?_
        dsimp only [M_d2]
        gcongr
        exact (eLpNorm_mono_measure _ Measure.restrict_le_self).trans hn.le
      have hμ_int_tend : Tendsto (fun n ↦
          ∫⁻ w in B_img, ‖μ₂s n w - μ₂₀ w‖ₑ ^ (2 * s) ∂volume) atTop (𝓝 0) := by
        have hconst_fin :
            ∫⁻ _ in B_img, (ENNReal.ofReal (2 * k₂)) ^ (2 * s) ∂volume ≠ ⊤ := by
          rw [setLIntegral_const]
          exact ENNReal.mul_ne_top
            (ENNReal.rpow_ne_top_of_nonneg (by positivity) ENNReal.ofReal_ne_top)
            hBimg_cpt.measure_lt_top.ne
        have h := tendsto_lintegral_of_dominated_convergence'
          (μ := volume.restrict B_img)
          (F := fun n w ↦ ‖μ₂s n w - μ₂₀ w‖ₑ ^ (2 * s))
          (fun _ ↦ (ENNReal.ofReal (2 * k₂)) ^ (2 * s))
          (fun n ↦ (((hμ₂s_prop n).1.continuous.measurable.sub
            hμ₂₀_sm.measurable).eNorm.pow_const (2 * s)).aemeasurable)
          (fun n ↦ by
            filter_upwards [ae_restrict_of_ae hρ₂.isCompactBeltramiCoeff.ae_norm_le,
              ae_restrict_of_ae hμ₂₀_ae] with w hw_le hw_eq
            refine ENNReal.rpow_le_rpow ?_ (by positivity)
            rw [← ofReal_norm]
            refine ENNReal.ofReal_le_ofReal ?_
            rw [← hw_eq]
            calc ‖μ₂s n w - μ₂ w‖ ≤ ‖μ₂s n w‖ + ‖μ₂ w‖ := norm_sub_le _ _
              _ ≤ k₂ + k₂ := add_le_add ((hμ₂s_prop n).2.2 w) hw_le
              _ = 2 * k₂ := by ring)
          hconst_fin
          (by
            filter_upwards [ae_restrict_of_ae hμ₂s_lim, ae_restrict_of_ae hμ₂₀_ae] with w hw heq
            have h0 : Tendsto (fun n ↦ μ₂s n w - μ₂₀ w) atTop (𝓝 0) := by
              rw [← heq]
              simpa [sub_self] using hw.sub (tendsto_const_nhds (x := μ₂ w))
            have h1 : Tendsto (fun n ↦ ‖μ₂s n w - μ₂₀ w‖ₑ) atTop (𝓝 0) := by
              simpa [Function.comp_def] using (continuous_eNorm.tendsto (0 : ℂ)).comp h0
            simpa [Function.comp_def, ENNReal.zero_rpow_of_pos (by positivity : (0 : ℝ) < 2 * s)]
              using (ENNReal.continuous_rpow_const (y := 2 * s)).continuousAt.tendsto.comp h1)
        simpa only [lintegral_zero] using h
      set C_tot : ℝ≥0∞ := 2 * ENNReal.ofReal M_φ *
        (∫⁻ z in K_W, A z ^ (2 : ℝ) ∂volume) ^ (1 / (2 : ℝ)) * M_d2
      have hCtot_ne_top : C_tot ≠ ⊤ :=
        ENNReal.mul_ne_top
          (ENNReal.mul_ne_top
            (ENNReal.mul_ne_top (by norm_num) ENNReal.ofReal_ne_top) hA_fin)
          hMd2_ne_top
      have hbound_real : ∀ᶠ n in atTop,
          ‖-(2 : ℂ) • ∫ z in (W : Set ℂ), (φ : ℂ → ℝ) (ρ₁ z) •
            (wirtingerBarCLM ((fderiv ℝ (ρ₂s n : ℂ → ℂ) (F z)).comp (fderiv ℝ F z)) *
                planarWirtingerDeriv ρ₁ z -
              wirtingerCLM ((fderiv ℝ (ρ₂s n : ℂ → ℂ) (F z)).comp (fderiv ℝ F z)) *
                planarWirtingerDerivBar ρ₁ z)‖ ≤
          C_tot.toReal *
            ((∫⁻ w in B_img, ‖μ₂s n w - μ₂₀ w‖ₑ ^ (2 * s) ∂volume) ^
              (1 / (2 * s))).toReal := by
        filter_upwards [hev_d2] with n hn_d2
        have hA_meas : AEMeasurable A (volume.restrict K_W) :=
          (measurable_planarWirtingerDeriv ρ₁).eNorm.aemeasurable
        have hB_meas : AEMeasurable (B n) (volume.restrict K_W) :=
          (((hF_diff.deriv W.isOpen).continuousOn.mono hKW_sub).eNorm.aemeasurable
            hKW_cpt.measurableSet).mul
            ((((continuous_planarWirtingerDeriv_of_contDiff
                (hρ₂s_prop n).1).measurable.comp_aemeasurable hF_meas_KW).eNorm).mul
              ((((hμ₂s_prop n).1.continuous.measurable.sub hμ₂₀_sm.measurable).comp_aemeasurable
                hF_meas_KW).eNorm))
        have hHolder_B : ∫⁻ w in B_img,
            ‖planarWirtingerDeriv (ρ₂s n) w‖ₑ ^ (2 : ℝ) *
              ‖μ₂s n w - μ₂₀ w‖ₑ ^ (2 : ℝ) ∂volume ≤
            M_d2 ^ (2 : ℝ) *
              (∫⁻ w in B_img, ‖μ₂s n w - μ₂₀ w‖ₑ ^ (2 * s) ∂volume) ^ (1 / s) := by
          have hm1 : AEMeasurable (fun w ↦ ‖planarWirtingerDeriv (ρ₂s n) w‖ₑ ^ (2 : ℝ))
              (volume.restrict B_img) :=
            ((continuous_planarWirtingerDeriv_of_contDiff
              (hρ₂s_prop n).1).measurable.eNorm.pow_const 2).aemeasurable
          have hm2 : AEMeasurable (fun w ↦ ‖μ₂s n w - μ₂₀ w‖ₑ ^ (2 : ℝ))
              (volume.restrict B_img) :=
            (((hμ₂s_prop n).1.continuous.measurable.sub
              hμ₂₀_sm.measurable).eNorm.pow_const 2).aemeasurable
          refine (ENNReal.lintegral_mul_le_Lp_mul_Lq (volume.restrict B_img) hrs hm1 hm2).trans
            (mul_le_mul' ?_ ?_)
          · have hpow1 : (fun w ↦ (‖planarWirtingerDeriv (ρ₂s n) w‖ₑ ^ (2 : ℝ)) ^ r) =
                fun w ↦ ‖planarWirtingerDeriv (ρ₂s n) w‖ₑ ^ p₂.toReal := by
              ext w; rw [← ENNReal.rpow_mul]; congr 1; dsimp [r]; ring
            rw [hpow1]
            have heq_r : (∫⁻ w in B_img, ‖planarWirtingerDeriv (ρ₂s n) w‖ₑ ^ p₂.toReal ∂volume) ^
                (1 / r) =
                (eLpNorm (planarWirtingerDeriv (ρ₂s n)) p₂ (volume.restrict B_img)) ^ (2 : ℝ) := by
              rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp₂1.ne_bot hp₂_top
                (continuous_planarWirtingerDeriv_of_contDiff
                  (hρ₂s_prop n).1).aestronglyMeasurable, ← ENNReal.rpow_mul]
              congr 1; have hp₂_pos : 0 < p₂.toReal := by linarith
              dsimp [r]; field_simp
            rw [heq_r]; exact ENNReal.rpow_le_rpow hn_d2 (by norm_num)
          · have hpow2 : (fun w ↦ (‖μ₂s n w - μ₂₀ w‖ₑ ^ (2 : ℝ)) ^ s) =
                fun w ↦ ‖μ₂s n w - μ₂₀ w‖ₑ ^ (2 * s) := by
              ext w; rw [← ENNReal.rpow_mul]
            rw [hpow2]
        have hen_le :
            ‖-(2 : ℂ) • ∫ z in (W : Set ℂ), (φ : ℂ → ℝ) (ρ₁ z) •
              (wirtingerBarCLM ((fderiv ℝ (ρ₂s n : ℂ → ℂ) (F z)).comp (fderiv ℝ F z)) *
                  planarWirtingerDeriv ρ₁ z -
                wirtingerCLM ((fderiv ℝ (ρ₂s n : ℂ → ℂ) (F z)).comp (fderiv ℝ F z)) *
                  planarWirtingerDerivBar ρ₁ z)‖ₑ ≤
            C_tot * (∫⁻ w in B_img, ‖μ₂s n w - μ₂₀ w‖ₑ ^ (2 * s) ∂volume) ^
              (1 / (2 * s)) := by
          have h2en : ‖(2 : ℂ)‖ₑ = (2 : ℝ≥0∞) := by
            rw [← ofReal_norm, Complex.norm_ofNat, ENNReal.ofReal_ofNat]
          rw [hint_restrict n, eNorm_smul, eNorm_neg, h2en]
          calc (2 : ℝ≥0∞) * ‖∫ z in K_W, _‖ₑ
              ≤ 2 * ∫⁻ z in K_W, ‖_‖ₑ ∂volume := by
                gcongr; exact eNorm_integral_le_lintegral_eNorm _
            _ ≤ 2 * ∫⁻ z in K_W, ENNReal.ofReal M_φ * (A z * B n z) ∂volume :=
                mul_le_mul_right (lintegral_mono_ae (hae_bound n)) 2
            _ = 2 * ENNReal.ofReal M_φ * ∫⁻ z in K_W, (A * B n) z ∂volume := by
                rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, mul_assoc]; rfl
            _ ≤ 2 * ENNReal.ofReal M_φ *
                  ((∫⁻ z in K_W, A z ^ (2 : ℝ) ∂volume) ^ (1 / (2 : ℝ)) *
                    (∫⁻ z in K_W, B n z ^ (2 : ℝ) ∂volume) ^ (1 / (2 : ℝ))) := by
                gcongr
                exact ENNReal.lintegral_mul_le_Lp_mul_Lq (volume.restrict K_W) h22
                  hA_meas hB_meas
            _ ≤ 2 * ENNReal.ofReal M_φ *
                  ((∫⁻ z in K_W, A z ^ (2 : ℝ) ∂volume) ^ (1 / (2 : ℝ)) *
                    (M_d2 ^ (2 : ℝ) *
                      (∫⁻ w in B_img, ‖μ₂s n w - μ₂₀ w‖ₑ ^ (2 * s) ∂volume) ^ (1 / s)) ^
                        (1 / (2 : ℝ))) := by
                gcongr; exact (hB_sq_le n).trans hHolder_B
            _ = C_tot * (∫⁻ w in B_img, ‖μ₂s n w - μ₂₀ w‖ₑ ^ (2 * s) ∂volume) ^
                  (1 / (2 * s)) := by
                rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul,
                  ← ENNReal.rpow_mul]
                have h2half : (2 : ℝ) * (1 / 2) = 1 := by norm_num
                have hs2 : 1 / s * (1 / 2) = 1 / (2 * s) := by ring
                rw [h2half, ENNReal.rpow_one, hs2]; dsimp only [C_tot]; ring
        have hfin_rhs : C_tot *
            (∫⁻ w in B_img, ‖μ₂s n w - μ₂₀ w‖ₑ ^ (2 * s) ∂volume) ^ (1 / (2 * s)) ≠ ⊤ := by
          have hterm_fin :
              ∫⁻ w in B_img, ‖μ₂s n w - μ₂₀ w‖ₑ ^ (2 * s) ∂volume ≠ ⊤ := by
            have hle : ∫⁻ w in B_img, ‖μ₂s n w - μ₂₀ w‖ₑ ^ (2 * s) ∂volume ≤
                ∫⁻ _ in B_img, (ENNReal.ofReal (2 * k₂)) ^ (2 * s) ∂volume := by
              refine lintegral_mono_ae ?_
              filter_upwards [ae_restrict_of_ae hρ₂.isCompactBeltramiCoeff.ae_norm_le,
                ae_restrict_of_ae hμ₂₀_ae] with w hw_le hw_eq
              refine ENNReal.rpow_le_rpow ?_ (by positivity)
              rw [← ofReal_norm]; refine ENNReal.ofReal_le_ofReal ?_; rw [← hw_eq]
              calc ‖μ₂s n w - μ₂ w‖ ≤ ‖μ₂s n w‖ + ‖μ₂ w‖ := norm_sub_le _ _
                _ ≤ k₂ + k₂ := add_le_add ((hμ₂s_prop n).2.2 w) hw_le
                _ = 2 * k₂ := by ring
            rw [setLIntegral_const] at hle
            exact ne_top_of_le_ne_top
              (ENNReal.mul_ne_top
                (ENNReal.rpow_ne_top_of_nonneg (by positivity) ENNReal.ofReal_ne_top)
                hBimg_cpt.measure_lt_top.ne) hle
          exact ENNReal.mul_ne_top hCtot_ne_top
            (ENNReal.rpow_ne_top_of_nonneg (by positivity) hterm_fin)
        rw [← toReal_eNorm]
        exact (ENNReal.toReal_mono hfin_rhs hen_le).trans_eq (ENNReal.toReal_mul)
      have hlim_rhs : Tendsto (fun n ↦
          C_tot.toReal *
            ((∫⁻ w in B_img, ‖μ₂s n w - μ₂₀ w‖ₑ ^ (2 * s) ∂volume) ^
              (1 / (2 * s))).toReal) atTop (𝓝 0) := by
        have hp : Tendsto (fun n ↦
            (∫⁻ w in B_img, ‖μ₂s n w - μ₂₀ w‖ₑ ^ (2 * s) ∂volume) ^ (1 / (2 * s)))
            atTop (𝓝 0) := by
          have h0 : (0 : ℝ≥0∞) ^ (1 / (2 * s)) = 0 := ENNReal.zero_rpow_of_pos (by positivity)
          have ht :=
            (ENNReal.continuous_rpow_const (y := 1 / (2 * s))).continuousAt.tendsto.comp
              hμ_int_tend
          simpa only [Function.comp_def, h0] using ht
        have htr := (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp hp
        simpa [Function.comp_def] using htr.const_mul C_tot.toReal
      exact squeeze_zero_norm' hbound_real hlim_rhs
    have hLHS_zero : (∫ w, lineDeriv ℝ (φ : ℂ → ℝ) w 1 • H w) +
        I • (∫ w, lineDeriv ℝ (φ : ℂ → ℝ) w I • H w) = 0 :=
      tendsto_nhds_unique hLHS (hRHS.congr fun n ↦ (hibp n).symm)
    rw [hLHS_zero]; simp
  exact hweak0.differentiableOn hH_cont

/-! ### Section 3: Removable singularities and holomorphicity of the Beltrami conjugate -/

/-- Removable singularity on `OnePoint ℂ`: a map continuous at `z₀` and `MDifferentiableAt` on
a punctured neighborhood `𝓝[≠] z₀` is `MDifferentiableAt` at `z₀`. -/
private lemma mdifferentiableAt_of_continuousAt_of_punctured_mdifferentiableAt
    {g : OnePoint ℂ → OnePoint ℂ} {z₀ : OnePoint ℂ}
    (hcont : ContinuousAt g z₀) (hpunc : ∀ᶠ z in 𝓝[≠] z₀, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) g z) :
    MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) g z₀ := by
  let c₁ := chartAt ℂ z₀
  let c₂ := chartAt ℂ (g z₀)
  have hz₁ : z₀ ∈ c₁.source := mem_chart_source ℂ z₀
  have hgz₂ : g z₀ ∈ c₂.source := mem_chart_source ℂ (g z₀)
  obtain ⟨U, hU_sub, hU_open, hzU⟩ := mem_nhds_iff.mp (eventually_nhdsWithin_iff.mp hpunc)
  have hnbhd : c₁.symm ⁻¹' (U ∩ c₁.source ∩ g ⁻¹' c₂.source) ∈ 𝓝 (c₁ z₀) := by
    refine (c₁.continuousAt_symm (c₁.map_source hz₁)).preimage_mem_nhds ?_
    rw [c₁.left_inv hz₁]
    exact inter_mem (inter_mem (hU_open.mem_nhds hzU) (c₁.open_source.mem_nhds hz₁))
      (hcont.preimage_mem_nhds (c₂.open_source.mem_nhds hgz₂))
  let F : ℂ → ℂ := fun w ↦ c₂ (g (c₁.symm w))
  have hF_cont : ContinuousAt F (c₁ z₀) := by
    have h1 := c₁.continuousAt_symm (c₁.map_source hz₁)
    have h2 : ContinuousAt g (c₁.symm (c₁ z₀)) := by rwa [c₁.left_inv hz₁]
    have h3 : ContinuousAt c₂ ((g ∘ c₁.symm) (c₁ z₀)) := by
      change ContinuousAt c₂ (g (c₁.symm (c₁ z₀)))
      rw [c₁.left_inv hz₁]; exact c₂.continuousAt hgz₂
    exact h3.comp (x := c₁ z₀) (h2.comp (x := c₁ z₀) h1)
  have hF_bdd_nhds : ∀ᶠ w in 𝓝 (c₁ z₀), ‖F w‖ ≤ ‖F (c₁ z₀)‖ + 1 := by
    filter_upwards [Metric.tendsto_nhds.mp hF_cont.tendsto 1 one_pos] with w hw
    have : ‖F w‖ - ‖F (c₁ z₀)‖ ≤ ‖F w - F (c₁ z₀)‖ := norm_sub_norm_le _ _
    rw [dist_eq_norm] at hw; linarith
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.nhds_basis_ball.mem_iff.mp
    (inter_mem (inter_mem hnbhd hF_bdd_nhds) (c₁.open_target.mem_nhds (c₁.map_source hz₁)))
  have hF_diff : DifferentiableOn ℂ F (ball (c₁ z₀) r \ {c₁ z₀}) := by
    intro w ⟨hw_ball, hw_ne⟩
    have hmem := hr_sub hw_ball
    have hcs_ne : c₁.symm w ≠ z₀ := fun h ↦ hw_ne (by
      have := congrArg c₁ h; rwa [c₁.right_inv hmem.2] at this)
    have hg_at : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) g (c₁.symm w) := hU_sub hmem.1.1.1.1 hcs_ne
    have h1 : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) c₁.symm w :=
      mdifferentiableAt_atlas_symm (chart_mem_atlas ℂ z₀) hmem.2
    have h2 : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) c₂ (g (c₁.symm w)) :=
      mdifferentiableAt_atlas (chart_mem_atlas ℂ (g z₀)) hmem.1.1.2
    exact (mdifferentiableAt_iff_differentiableAt.mp (h2.comp w (hg_at.comp w h1)))
      |>.differentiableWithinAt
  have hF_bdd : BddAbove (norm ∘ F '' (ball (c₁ z₀) r \ {c₁ z₀})) := by
    refine ⟨‖F (c₁ z₀)‖ + 1, ?_⟩
    rintro _ ⟨w, hw, rfl⟩; exact (hr_sub hw.1).1.2
  have hH_diff : DifferentiableOn ℂ (Function.update F (c₁ z₀) (limUnder (𝓝[≠] (c₁ z₀)) F))
      (ball (c₁ z₀) r) :=
    Complex.differentiableOn_update_limUnder_of_bddAbove (ball_mem_nhds (c₁ z₀) hr_pos)
      hF_diff hF_bdd
  have hlim_eq : limUnder (𝓝[≠] (c₁ z₀)) F = F (c₁ z₀) :=
    (hF_cont.tendsto.mono_left nhdsWithin_le_nhds).limUnder_eq
  have hF_at : DifferentiableAt ℂ F (c₁ z₀) := by
    have hup : Function.update F (c₁ z₀) (limUnder (𝓝[≠] (c₁ z₀)) F) = F := by
      rw [hlim_eq, Function.update_eq_self]
    rw [hup] at hH_diff
    exact hH_diff.differentiableAt (isOpen_ball.mem_nhds (mem_ball_self hr_pos))
  have hcomp_md : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (c₂.symm ∘ F ∘ c₁) z₀ := by
    have h1 : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) c₁ z₀ :=
      mdifferentiableAt_atlas (chart_mem_atlas ℂ z₀) hz₁
    have h2 : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) F (c₁ z₀) :=
      mdifferentiableAt_iff_differentiableAt.mpr hF_at
    have h3 : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) c₂.symm (F (c₁ z₀)) := by
      have : F (c₁ z₀) = c₂ (g z₀) := by simp [F, c₁.left_inv hz₁]
      rw [this]
      exact mdifferentiableAt_atlas_symm (chart_mem_atlas ℂ (g z₀)) (c₂.map_source hgz₂)
    exact h3.comp z₀ (h2.comp z₀ h1)
  refine hcomp_md.congr_of_eventuallyEq ?_
  filter_upwards [inter_mem (c₁.open_source.mem_nhds hz₁)
    (hcont.preimage_mem_nhds (c₂.open_source.mem_nhds hgz₂))] with z ⟨hz1, hz2⟩
  change g z = c₂.symm (c₂ (g (c₁.symm (c₁ z))))
  rw [c₁.left_inv hz1, c₂.left_inv hz2]

/-- **Beltrami conjugacy preserves class `IsClassK ∅`**: if `f` is globally holomorphic nonconstant
on `OnePoint ℂ`, `ρ : ℂ ≃ₜ ℂ` solves the Beltrami equation for `μ`, and `μ` is `f`-invariant on
every finite open set `W ⊆ ℂ` where `f` takes finite values, then `Φ ∘ f ∘ Φ.symm` belongs to
`IsClassK ∅`, where `Φ := onePointHomeomorphOfHomeomorph ρ`. -/
theorem isClassK_empty_conj_of_beltrami_invariant {f : OnePoint ℂ → OnePoint ℂ}
    (hf : IsClassK ∅ f) {k : ℝ} {μ : ℂ → ℂ} {ρ : ℂ ≃ₜ ℂ}
    (hρ : IsCompactBeltramiSolution k μ ρ)
    (hinv : ∀ (W : Opens ℂ) (F : ℂ → ℂ),
      (∀ z ∈ (W : Set ℂ), f (z : OnePoint ℂ) = (F z : OnePoint ℂ)) →
      ∀ᵐ z : ℂ ∂volume.restrict (W : Set ℂ),
        μ z * deriv F z = μ (F z) * conj (deriv F z)) :
    IsClassK ∅ (onePointHomeomorphOfHomeomorph ρ ∘ f ∘
      (onePointHomeomorphOfHomeomorph ρ).symm) := by
  let Φ : OnePoint ℂ ≃ₜ OnePoint ℂ := onePointHomeomorphOfHomeomorph ρ
  let g : OnePoint ℂ → OnePoint ℂ := Φ ∘ f ∘ Φ.symm
  have hf_md : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) f := fun z ↦ hf.mdifferentiableAt (by simp)
  have hf_nc : ∃ x y, f x ≠ f y := by
    by_contra h
    push Not at h
    exact hf.not_eventuallyConst (z := (OnePoint.infty : OnePoint ℂ)) (by simp)
      (eventuallyConst_iff_exists_eventuallyEq.mpr
        ⟨f OnePoint.infty, Eventually.of_forall fun z ↦ h z OnePoint.infty⟩)
  have _ : ConnectedSpace (OnePoint ℂ) := by
    have h1 : DenseRange (OnePoint.some : ℂ → OnePoint ℂ) := OnePoint.denseRange_coe
    have hpre : IsPreconnected (Set.univ : Set (OnePoint ℂ)) := by
      rw [← h1.closure_range, ← Set.image_univ]
      exact (isPreconnected_univ.image OnePoint.some OnePoint.continuous_coe.continuousOn).closure
    exact connectedSpace_iff_univ.mpr ⟨Set.univ_nonempty, hpre⟩
  let F_map := TauCeti.RiemannSurface.FiniteHolomorphicMap.ofMDifferentiable hf_md hf_nc
  have hF_coe : (F_map : OnePoint ℂ → OnePoint ℂ) = f :=
    TauCeti.RiemannSurface.FiniteHolomorphicMap.coe_ofMDifferentiable hf_md hf_nc
  have hpre_inf_fin : (f ⁻¹' {(OnePoint.infty : OnePoint ℂ)}).Finite := by
    simpa [hF_coe] using F_map.finite_fiber OnePoint.infty
  have hram_fin : {z : OnePoint ℂ | 1 < TauCeti.RiemannSurface.localMultiplicity f z}.Finite :=
    finite_ramificationPts_of_isClassK_empty hf
  let S : Set (OnePoint ℂ) :=
    {(OnePoint.infty : OnePoint ℂ)} ∪ (f ⁻¹' {(OnePoint.infty : OnePoint ℂ)}) ∪
      {z : OnePoint ℂ | 1 < TauCeti.RiemannSurface.localMultiplicity f z}
  have hS_fin : S.Finite := ((finite_singleton OnePoint.infty).union hpre_inf_fin).union hram_fin
  have hg_md_off : ∀ w ∉ Φ '' S, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) g w := by
    intro w hwS
    set z : OnePoint ℂ := Φ.symm w
    have hzS : z ∉ S := fun h ↦ hwS ⟨z, h, Φ.apply_symm_apply w⟩
    have hz_ne : z ≠ OnePoint.infty := fun h ↦ hzS (Or.inl (Or.inl h))
    have hfz_ne : f z ≠ OnePoint.infty := fun h ↦ hzS (Or.inl (Or.inr h))
    have hmult_le : TauCeti.RiemannSurface.localMultiplicity f z ≤ 1 :=
      not_lt.mp fun h ↦ hzS (Or.inr h)
    have hmult_pos : 0 < TauCeti.RiemannSurface.localMultiplicity f z := by
      simpa [hF_coe] using TauCeti.RiemannSurface.localMultiplicity_pos F_map z
    have hmult_eq : TauCeti.RiemannSurface.localMultiplicity f z = 1 := by omega
    obtain ⟨U_inj, hU_inj_nhds, hU_inj⟩ :=
      (TauCeti.RiemannSurface.localMultiplicity_eq_one_iff
        (Eventually.of_forall fun u ↦ hf_md u)).mp hmult_eq
    obtain ⟨U₀, hU₀_sub, hU₀_open, hzU₀⟩ := mem_nhds_iff.mp hU_inj_nhds
    let U : Set (OnePoint ℂ) :=
      U₀ ∩ {(OnePoint.infty : OnePoint ℂ)}ᶜ ∩ f ⁻¹' ({(OnePoint.infty : OnePoint ℂ)}ᶜ)
    have hU_open : IsOpen U :=
      (hU₀_open.inter OnePoint.isClosed_infty.isOpen_compl).inter
        (OnePoint.isClosed_infty.isOpen_compl.preimage hf_md.continuous)
    have hzU : z ∈ U := ⟨⟨hzU₀, hz_ne⟩, hfz_ne⟩
    let W : Opens ℂ := ⟨OnePoint.some ⁻¹' U, hU_open.preimage OnePoint.continuous_coe⟩
    cases hz_eq : z with
    | infty => exact absurd hz_eq hz_ne
    | coe z₀ =>
      have hz₀W : z₀ ∈ (W : Set ℂ) := by simpa [W, hz_eq] using hzU
      let F : ℂ → ℂ := fun u ↦ OnePoint.affineChart (f (u : OnePoint ℂ))
      have hF_eq : ∀ u ∈ (W : Set ℂ), f (u : OnePoint ℂ) = (F u : OnePoint ℂ) := by
        intro u hu
        have hfu : f (u : OnePoint ℂ) ≠ OnePoint.infty := hu.2
        cases hfx : f (u : OnePoint ℂ) with
        | infty => exact absurd hfx hfu
        | coe v => simp [F, hfx]
      have hF_diff : DifferentiableOn ℂ F (W : Set ℂ) := by
        intro u hu
        have hmd : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (fun x : ℂ ↦ (F x : OnePoint ℂ)) u := by
          have hev : (fun x : ℂ ↦ (F x : OnePoint ℂ)) =ᶠ[𝓝 u] fun x ↦ f (x : OnePoint ℂ) := by
            filter_upwards [W.isOpen.mem_nhds hu] with x hx
            exact (hF_eq x hx).symm
          have hcoe_md : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (OnePoint.some : ℂ → OnePoint ℂ) u :=
            OnePoint.mdifferentiableAt_coe_comp_iff.mpr mdifferentiableAt_id
          exact ((hf_md (u : OnePoint ℂ)).comp u hcoe_md).congr_of_eventuallyEq hev
        exact (mdifferentiableAt_iff_differentiableAt.mp
          (OnePoint.mdifferentiableAt_coe_comp_iff.mp hmd)).differentiableWithinAt
      have hF_inj : Set.InjOn F (W : Set ℂ) := by
        intro u₁ hu₁ u₂ hu₂ hEq
        have h1 : f (u₁ : OnePoint ℂ) = f (u₂ : OnePoint ℂ) := by
          rw [hF_eq u₁ hu₁, hF_eq u₂ hu₂, hEq]
        exact OnePoint.coe_injective (hU_inj (hU₀_sub hu₁.1.1) (hU₀_sub hu₂.1.1) h1)
      have hconj_diff : DifferentiableOn ℂ (fun y : ℂ ↦ ρ (F (ρ.symm y))) (ρ '' (W : Set ℂ)) :=
        differentiableOn_beltrami_comp_holo_comp_symm hρ hρ W hF_diff hF_inj (hinv W F hF_eq)
      have hw_eq : w = ((ρ z₀ : ℂ) : OnePoint ℂ) := by
        have := Φ.apply_symm_apply w
        rw [← this]; change Φ z = _; rw [hz_eq]; rfl
      have hρW_open : IsOpen (ρ '' (W : Set ℂ)) := ρ.isOpenMap W W.isOpen
      have hρz₀ : ρ z₀ ∈ ρ '' (W : Set ℂ) := ⟨z₀, hz₀W, rfl⟩
      have hmd_at : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ)
          (fun y : ℂ ↦ ((ρ (F (ρ.symm y)) : ℂ) : OnePoint ℂ)) (ρ z₀) :=
        OnePoint.mdifferentiableAt_coe_comp_iff.mpr
          (mdifferentiableAt_iff_differentiableAt.mpr
            (hconj_diff.differentiableAt (hρW_open.mem_nhds hρz₀)))
      have hev_g : g =ᶠ[𝓝 w]
          (fun y : ℂ ↦ ((ρ (F (ρ.symm y)) : ℂ) : OnePoint ℂ)) ∘ OnePoint.affineChart := by
        have hopen_nbhd : IsOpen (OnePoint.some '' (ρ '' (W : Set ℂ))) :=
          OnePoint.isOpenEmbedding_coe.isOpenMap _ hρW_open
        have hw_mem : w ∈ OnePoint.some '' (ρ '' (W : Set ℂ)) := ⟨ρ z₀, hρz₀, hw_eq.symm⟩
        filter_upwards [hopen_nbhd.mem_nhds hw_mem] with x hx
        rcases hx with ⟨y, ⟨u, huW, rfl⟩, rfl⟩
        change Φ (f (Φ.symm ((ρ u : ℂ) : OnePoint ℂ))) = _
        have hsymm : Φ.symm ((ρ u : ℂ) : OnePoint ℂ) = (u : OnePoint ℂ) := by
          change ((ρ.symm (ρ u) : ℂ) : OnePoint ℂ) = _; simp
        rw [hsymm, hF_eq u huW]
        simp [Φ, OnePoint.affineChart_coe]
      have haff : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) OnePoint.affineChart w := by
        rw [hw_eq]; exact mdifferentiableAt_atlas (Or.inl rfl) (by simp)
      have hcomp := (show MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ)
          (fun y : ℂ ↦ ((ρ (F (ρ.symm y)) : ℂ) : OnePoint ℂ)) (OnePoint.affineChart w) by
        rw [hw_eq, OnePoint.affineChart_coe]; exact hmd_at).comp w haff
      exact hcomp.congr_of_eventuallyEq hev_g
  have hg_cont : Continuous g := Φ.continuous.comp (hf_md.continuous.comp Φ.symm.continuous)
  have hg_md : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) g := by
    intro w
    by_cases hw : w ∈ Φ '' S
    · refine mdifferentiableAt_of_continuousAt_of_punctured_mdifferentiableAt
        hg_cont.continuousAt ?_
      have hcl : IsClosed ((Φ '' S) \ {w}) := ((hS_fin.image Φ).sdiff).isClosed
      have hnot : w ∉ (Φ '' S) \ {w} := fun h ↦ h.2 rfl
      refine eventually_nhdsWithin_iff.mpr ?_
      filter_upwards [hcl.isOpen_compl.mem_nhds hnot] with u hu hune
      exact hg_md_off u fun hmem ↦ hu ⟨hmem, hune⟩
    · exact hg_md_off w hw
  obtain ⟨x, y, hxy⟩ := hf_nc
  exact isClassK_empty_of_mdifferentiable_of_ne hg_md
    (show g (Φ x) ≠ g (Φ y) from fun h ↦ hxy (Φ.injective (by simpa [g] using h)))

end BeltramiHolomorphy

end PaperLib.Dynamics
