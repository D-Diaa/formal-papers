module

public import PaperLib.Analysis.PDE.CylindricalPullback

import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.InnerProductSpace.Laplacian.Integral

/-!
# Boundary Reflection and Cylindrical Fermi Pullback

Establishes classical Green's first identity on open subsets of Euclidean space, pullback of
`stationaryDriftOp k u = g` under a lifted Fermi chart `C.cylΦ`, and `C¹` regularity with
explicit gradient formulas for even, odd, and corner (even-odd) coordinate reflections.

## Main declarations

* `TauCeti.PDE.setIntegral_inner_gradient_eq_setIntegral_neg_laplacian_mul`: classical Green's
  first identity on an open subset of `ℝ^k`.
* `TauCeti.PDE.setIntegral_stationaryDriftOp_weak`: weak formulation of `stationaryDriftOp k u = g`
  against compactly supported `C¹` test functions.
* `TauCeti.PDE.gradient_comp_eq_adjoint_fderiv`: gradient chain rule via the adjoint Fréchet
  derivative.
* `TauCeti.PDE.CrossFermiChart.isOpen_cylΦ_image`,
  `TauCeti.PDE.CrossFermiChart.setIntegral_cylΦ_pullback_weak`: open-image property and pullback
  weak divergence-form PDE under a lifted cylindrical Fermi chart `C.cylΦ`.
* `TauCeti.PDE.evenReflect`, `TauCeti.PDE.oddReflect`, `TauCeti.PDE.cornerReflect`: even, odd, and
  corner coordinate reflections across hyperplanes, together with their evaluation and reflection
  symmetry lemmas.
* `TauCeti.PDE.contDiffOn_evenReflect`, `TauCeti.PDE.contDiffOn_oddReflect`,
  `TauCeti.PDE.contDiffOn_cornerReflect`: `C¹` regularity and half-space/quadrant gradient formulas
  for reflected functions.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set Topology
open scoped ContDiff Distributions Gradient InnerProductSpace Laplacian Matrix NNReal

namespace TauCeti.PDE

open PaperLib.Analysis.PDE PaperLib.Analysis.PDE.CrossFermiChart

/-! ### Section 1: Classical Green's first identity and cylindrical Fermi pullback -/

section ClassicalWeakAndPullback

private lemma eventuallyEq_laplacian {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {u₁ u₂ : E → ℝ} {x : E} (h : u₁ =ᶠ[𝓝 x] u₂) :
    Δ u₁ x = Δ u₂ x := by
  have hf : fderiv ℝ u₁ =ᶠ[𝓝 x] fderiv ℝ u₂ :=
    h.eventuallyEq_nhds.mono fun _ hy ↦ hy.fderiv_eq
  rw [TauCeti.laplacian_eq_traceL, TauCeti.laplacian_eq_traceL, hf.fderiv_eq]

/-- **Green's first identity on an open set `V ⊆ ℝⁿ`** for a `C²` function `u` on `V` and a
compactly supported `C¹` test function `ψ` with `tsupport ψ ⊆ V`. -/
theorem setIntegral_inner_gradient_eq_setIntegral_neg_laplacian_mul {k : ℕ}
    {V : Set (EuclideanSpace ℝ (Fin k))} (hV : IsOpen V)
    {u ψ : EuclideanSpace ℝ (Fin k) → ℝ} (hu : ContDiffOn ℝ 2 u V)
    (hψ : ContDiff ℝ 1 ψ) (hψc : HasCompactSupport ψ) (hψs : tsupport ψ ⊆ V) :
    ∫ x in V, ⟪∇ ψ x, ∇ u x⟫_ℝ = ∫ x in V, (-Δ u x) * ψ x := by
  obtain ⟨χ, hχ, -, hχ1, -, hχs⟩ :=
    hψc.isCompact.exists_contDiff_cutoff_eventuallyEq_one hV hψs
  let u' : EuclideanSpace ℝ (Fin k) → ℝ := fun x ↦ χ x * u x
  have hu' : ContDiff ℝ 2 u' := by
    have h := hu.contDiff_smul_of_tsupport_subset hV
      ((hχ.of_le (by simp : (2 : WithTop ℕ∞) ≤ ∞)).contDiffOn) hχs
    simpa [u', smul_eq_mul] using h
  have hgreen := TauCeti.integral_inner_gradient_eq_neg_integral_mul_laplacian
    (μ := volume) hu' hψ hψc
  have hL_eq : ∀ x, ⟪∇ u' x, ∇ ψ x⟫_ℝ = ⟪∇ ψ x, ∇ u x⟫_ℝ := fun x ↦ by
    by_cases hx : x ∈ tsupport ψ
    · have heq : u' =ᶠ[𝓝 x] u := (hχ1 x hx).mono fun y hy ↦ by simp [u', hy]
      have hg : ∇ u' x = ∇ u x := by simp only [gradient, heq.fderiv_eq]
      rw [hg, real_inner_comm]
    · have h0 : ∇ ψ x = 0 := by simp [gradient, fderiv_of_notMem_tsupport ℝ hx]
      simp [h0]
  have hR_eq : ∀ x, -(ψ x * Δ u' x) = (-Δ u x) * ψ x := fun x ↦ by
    by_cases hx : x ∈ tsupport ψ
    · have heq : u' =ᶠ[𝓝 x] u := (hχ1 x hx).mono fun y hy ↦ by simp [u', hy]
      rw [eventuallyEq_laplacian heq]; ring
    · have h0 : ψ x = 0 := image_eq_zero_of_notMem_tsupport hx
      simp [h0]
  have hL_zero : ∀ x ∉ V, ⟪∇ ψ x, ∇ u x⟫_ℝ = 0 := fun x hx ↦ by
    have hnt : x ∉ tsupport ψ := fun h ↦ hx (hψs h)
    have h0 : ∇ ψ x = 0 := by simp [gradient, fderiv_of_notMem_tsupport ℝ hnt]
    simp [h0]
  have hR_zero : ∀ x ∉ V, (-Δ u x) * ψ x = 0 := fun x hx ↦ by
    have hnt : x ∉ tsupport ψ := fun h ↦ hx (hψs h)
    simp [image_eq_zero_of_notMem_tsupport hnt]
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero hL_zero,
    setIntegral_eq_integral_of_forall_compl_eq_zero hR_zero]
  calc ∫ x, ⟪∇ ψ x, ∇ u x⟫_ℝ = ∫ x, ⟪∇ u' x, ∇ ψ x⟫_ℝ :=
        integral_congr_ae (.of_forall fun x ↦ (hL_eq x).symm)
    _ = -∫ x, ψ x * Δ u' x := hgreen
    _ = ∫ x, -(ψ x * Δ u' x) := (integral_neg _).symm
    _ = ∫ x, (-Δ u x) * ψ x := integral_congr_ae (.of_forall hR_eq)

/-- Weak formulation of `stationaryDriftOp k u = g` on an open set `V ⊆ ℝⁿ` against any
compactly supported `C¹` test function `ψ` with `tsupport ψ ⊆ V`. -/
theorem setIntegral_stationaryDriftOp_weak {m : ℕ}
    {V : Set (EuclideanSpace ℝ (Fin m))} (hV : IsOpen V)
    {u g ψ : EuclideanSpace ℝ (Fin m) → ℝ}
    {k : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)}
    (hu : ContDiffOn ℝ 2 u V) (hk : ContinuousOn k V)
    (hpde : ∀ x ∈ V, stationaryDriftOp k u x = g x)
    (hψ : ContDiff ℝ 1 ψ) (hψc : HasCompactSupport ψ) (hψs : tsupport ψ ⊆ V) :
    ∫ x in V, (⟪∇ ψ x, ∇ u x⟫_ℝ + ⟪k x, ∇ u x⟫_ℝ * ψ x) = ∫ x in V, g x * ψ x := by
  have hgu : ContinuousOn (∇ u) V := by
    have h1 := hu.continuousOn_fderiv_of_isOpen hV (by norm_num)
    exact (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin m))).symm.continuous.comp_continuousOn
      h1
  have hΔu : ContinuousOn (Δ u) V := hu.continuousOn_laplacian hV
  have hK : IsCompact (tsupport ψ) := hψc.isCompact
  have hint_on : ∀ {F : EuclideanSpace ℝ (Fin m) → ℝ}, ContinuousOn F V →
      (∀ x ∉ tsupport ψ, F x = 0) → IntegrableOn F V volume := by
    intro F hF hF0
    have hK_int : IntegrableOn F (tsupport ψ) volume :=
      (hF.mono hψs).integrableOn_compact hK
    refine (integrableOn_congr_fun (fun x _ ↦ ?_) hV.measurableSet).2
      (hK_int.integrable_indicator hK.measurableSet).integrableOn
    by_cases hxt : x ∈ tsupport ψ
    · simp [indicator_of_mem hxt]
    · simp [indicator_of_notMem hxt, hF0 x hxt]
  have h1_int : IntegrableOn (fun x ↦ ⟪∇ ψ x, ∇ u x⟫_ℝ) V volume := by
    have hgψ : Continuous (∇ ψ) :=
      (InnerProductSpace.toDual ℝ _).symm.continuous.comp (hψ.continuous_fderiv one_ne_zero)
    exact hint_on (hgψ.continuousOn.inner hgu) fun x hx ↦ by
      simp [gradient, fderiv_of_notMem_tsupport ℝ hx]
  have h2_int : IntegrableOn (fun x ↦ ⟪k x, ∇ u x⟫_ℝ * ψ x) V volume :=
    hint_on ((hk.inner hgu).mul hψ.continuous.continuousOn) fun x hx ↦ by
      simp [image_eq_zero_of_notMem_tsupport hx]
  have h3_int : IntegrableOn (fun x ↦ (-Δ u x) * ψ x) V volume :=
    hint_on (hΔu.neg.mul hψ.continuous.continuousOn) fun x hx ↦ by
      simp [image_eq_zero_of_notMem_tsupport hx]
  rw [integral_add h1_int h2_int,
    setIntegral_inner_gradient_eq_setIntegral_neg_laplacian_mul hV hu hψ hψc hψs,
    ← integral_add h3_int h2_int]
  refine setIntegral_congr_fun hV.measurableSet fun x hx ↦ ?_
  rw [← hpde x hx, stationaryDriftOp_apply]
  ring

/-- Gradient chain rule for composition with a differentiable map on Euclidean space. -/
theorem gradient_comp_eq_adjoint_fderiv {k : ℕ}
    {Φ : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin k)}
    {u : EuclideanSpace ℝ (Fin k) → ℝ} {y : EuclideanSpace ℝ (Fin k)}
    (hu : DifferentiableAt ℝ u (Φ y)) (hΦ : DifferentiableAt ℝ Φ y) :
    ∇ (u ∘ Φ) y = (fderiv ℝ Φ y).adjoint (∇ u (Φ y)) := by
  refine ext_inner_right ℝ fun w ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_left, gradient, InnerProductSpace.toDual_symm_apply,
    gradient, InnerProductSpace.toDual_symm_apply, fderiv_comp y hu hΦ,
    ContinuousLinearMap.comp_apply]

/-- Image of any open subset `W ⊆ C.cylTubeBig` under `C.cylΦ` is open. -/
theorem CrossFermiChart.isOpen_cylΦ_image {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin (d + 1)))}
    {y₀ : EuclideanSpace ℝ (Fin (d + 1))} (C : CrossFermiChart Ω y₀)
    {W : Set (EuclideanSpace ℝ (Fin (d + 2)))} (hW : IsOpen W) (hWsub : W ⊆ cylTubeBig C) :
    IsOpen (cylΦ C '' W) := by
  have heq : cylΦ C '' W = cylImageBig C ∩ cylΨ C ⁻¹' W := by
    ext x
    constructor
    · rintro ⟨y, hyW, rfl⟩
      exact ⟨cylΦ_mapsTo C (hWsub hyW), by simpa [cylΨ_cylΦ C (hWsub hyW)] using hyW⟩
    · rintro ⟨hxImg, hxW⟩
      exact ⟨cylΨ C x, hxW, cylΦ_cylΨ C hxImg⟩
  rw [heq]
  exact (contDiffOn_cylΨ C).continuousOn.isOpen_inter_preimage (isOpen_cylImageBig C) hW

/-- **Pullback weak divergence-form PDE under a lifted Fermi chart `C.cylΦ`**: if `u` solves
`stationaryDriftOp k u = g` classically on `C.cylΦ '' W`, then `v = u ∘ C.cylΦ` solves the
pulled-back weak divergence-form equation on `W` against all compactly supported `C¹` test
functions supported in `W`. -/
theorem CrossFermiChart.setIntegral_cylΦ_pullback_weak {d : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin (d + 1)))} {y₀ : EuclideanSpace ℝ (Fin (d + 1))}
    (C : CrossFermiChart Ω y₀) {W : Set (EuclideanSpace ℝ (Fin (d + 2)))}
    (hW : IsOpen W) (hWsub : W ⊆ cylTubeBig C)
    {u g φ : EuclideanSpace ℝ (Fin (d + 2)) → ℝ}
    {k : EuclideanSpace ℝ (Fin (d + 2)) → EuclideanSpace ℝ (Fin (d + 2))}
    (hu : ContDiffOn ℝ 2 u (cylΦ C '' W)) (hk : ContinuousOn k (cylΦ C '' W))
    (hpde : ∀ x ∈ cylΦ C '' W, stationaryDriftOp k u x = g x)
    (hφ : ContDiff ℝ 1 φ) (hφc : HasCompactSupport φ) (hφs : tsupport φ ⊆ W) :
    ∫ y in W, (matrixBilinearForm (cylA C y) (∇ φ y) (∇ (u ∘ cylΦ C) y) +
        ⟪pullbackDrift (cylΦ C) k y, ∇ (u ∘ cylΦ C) y⟫_ℝ * φ y) =
      ∫ y in W, pullbackDensity (cylΦ C) g y * φ y := by
  let V : Set (EuclideanSpace ℝ (Fin (d + 2))) := cylΦ C '' W
  have hV : IsOpen V := C.isOpen_cylΦ_image hW hWsub
  let K : Set (EuclideanSpace ℝ (Fin (d + 2))) := cylΦ C '' tsupport φ
  have hK_cpt : IsCompact K :=
    hφc.isCompact.image_of_continuousOn
      ((contDiffOn_cylΦ C).continuousOn.mono (hφs.trans hWsub))
  have hK_sub_V : K ⊆ V := image_mono hφs
  have hK_sub_Img : K ⊆ cylImageBig C :=
    hK_sub_V.trans ((cylΦ_mapsTo C).image_subset.trans' (image_mono hWsub))
  let ψ : EuclideanSpace ℝ (Fin (d + 2)) → ℝ := (cylImageBig C).indicator (φ ∘ cylΨ C)
  have hψ_eq_zero : ∀ x ∉ K, ψ x = 0 := fun x hxK ↦ by
    by_cases hxI : x ∈ cylImageBig C
    · dsimp only [ψ]
      rw [indicator_of_mem hxI, Function.comp_apply]
      refine image_eq_zero_of_notMem_tsupport fun hmem ↦ hxK ?_
      exact ⟨cylΨ C x, hmem, cylΦ_cylΨ C hxI⟩
    · exact indicator_of_notMem hxI _
  have hψ_ts : tsupport ψ ⊆ K :=
    closure_minimal (fun x hx ↦ by_contra fun hnot ↦ hx (hψ_eq_zero x hnot)) hK_cpt.isClosed
  have hψc : HasCompactSupport ψ := hK_cpt.of_isClosed_subset isClosed_closure hψ_ts
  have hψs : tsupport ψ ⊆ V := hψ_ts.trans hK_sub_V
  have hψ_cd : ContDiff ℝ 1 ψ := by
    refine contDiff_iff_contDiffAt.2 fun x ↦ ?_
    by_cases hxI : x ∈ cylImageBig C
    · have hev : ψ =ᶠ[𝓝 x] (φ ∘ cylΨ C) := by
        filter_upwards [(isOpen_cylImageBig C).mem_nhds hxI] with z hz
        exact indicator_of_mem hz _
      exact (hφ.contDiffAt.comp x
        (((contDiffOn_cylΨ C).of_le one_le_two).contDiffAt
          ((isOpen_cylImageBig C).mem_nhds hxI))).congr_of_eventuallyEq hev
    · have hnotK : x ∉ K := fun h ↦ hxI (hK_sub_Img h)
      have hev : ψ =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ) := by
        filter_upwards [hK_cpt.isClosed.isOpen_compl.mem_nhds hnotK] with z hz
        exact hψ_eq_zero z hz
      exact contDiffAt_const.congr_of_eventuallyEq hev
  have hweak := setIntegral_stationaryDriftOp_weak hV hu hk hpde hψ_cd hψc hψs
  have hfd_W : ∀ y ∈ W, HasFDerivWithinAt (cylΦ C) (fderiv ℝ (cylΦ C) y) W y := fun y hy ↦
    (((differentiableOn_cylΦ C).differentiableAt
      ((isOpen_cylTubeBig C).mem_nhds (hWsub hy))).hasFDerivAt).hasFDerivWithinAt
  have hinj_W : InjOn (cylΦ C) W := (cylΦ_injOn C).mono hWsub
  have hL_cov := integral_image_eq_integral_abs_det_fderiv_smul volume hW.measurableSet hfd_W
    hinj_W (fun x ↦ ⟪∇ ψ x, ∇ u x⟫_ℝ + ⟪k x, ∇ u x⟫_ℝ * ψ x)
  have hR_cov := integral_image_eq_integral_abs_det_fderiv_smul volume hW.measurableSet hfd_W
    hinj_W (fun x ↦ g x * ψ x)
  rw [hL_cov, hR_cov] at hweak
  have hψΦ : ∀ y ∈ W, ψ (cylΦ C y) = φ y := fun y hy ↦ by
    dsimp only [ψ]
    rw [indicator_of_mem (cylΦ_mapsTo C (hWsub hy)), Function.comp_apply,
      cylΨ_cylΦ C (hWsub hy)]
  have hL_pt : EqOn
      (fun y ↦ matrixBilinearForm (cylA C y) (∇ φ y) (∇ (u ∘ cylΦ C) y) +
        ⟪pullbackDrift (cylΦ C) k y, ∇ (u ∘ cylΦ C) y⟫_ℝ * φ y)
      (fun y ↦ |(fderiv ℝ (cylΦ C) y).det| •
        (⟪∇ ψ (cylΦ C y), ∇ u (cylΦ C y)⟫_ℝ +
          ⟪k (cylΦ C y), ∇ u (cylΦ C y)⟫_ℝ * ψ (cylΦ C y)))
      W := fun y hy ↦ by
    dsimp only
    have hyT : y ∈ cylTubeBig C := hWsub hy
    have hΦd : DifferentiableAt ℝ (cylΦ C) y :=
      (differentiableOn_cylΦ C).differentiableAt ((isOpen_cylTubeBig C).mem_nhds hyT)
    have hud : DifferentiableAt ℝ u (cylΦ C y) :=
      (hu.differentiableOn (by norm_num)).differentiableAt (hV.mem_nhds ⟨y, hy, rfl⟩)
    have hψd : DifferentiableAt ℝ ψ (cylΦ C y) := hψ_cd.differentiable one_ne_zero _
    have hφ_eq : φ =ᶠ[𝓝 y] ψ ∘ cylΦ C := by
      filter_upwards [hW.mem_nhds hy] with z hz
      exact (hψΦ z hz).symm
    have hgrad_φ : ∇ φ y = (fderiv ℝ (cylΦ C) y).adjoint (∇ ψ (cylΦ C y)) := by
      calc ∇ φ y = ∇ (ψ ∘ cylΦ C) y := by simp only [gradient, hφ_eq.fderiv_eq]
        _ = (fderiv ℝ (cylΦ C) y).adjoint (∇ ψ (cylΦ C y)) :=
            gradient_comp_eq_adjoint_fderiv hψd hΦd
    have hgrad_v : ∇ (u ∘ cylΦ C) y = (fderiv ℝ (cylΦ C) y).adjoint (∇ u (cylΦ C y)) :=
      gradient_comp_eq_adjoint_fderiv hud hΦd
    have hdet := det_fderiv_cylΦ_ne_zero C hyT
    rw [hgrad_φ, hgrad_v, hψΦ y hy, cylA_eq C,
      matrixBilinearForm_pullbackPrincipal _ hdet, matrixBilinearForm_one_eq_inner,
      inner_pullbackDrift_adjoint _ hdet]
    simp only [smul_eq_mul]
    ring
  have hR_pt : EqOn (fun y ↦ pullbackDensity (cylΦ C) g y * φ y)
      (fun y ↦ |(fderiv ℝ (cylΦ C) y).det| • (g (cylΦ C y) * ψ (cylΦ C y))) W := fun y hy ↦ by
    dsimp only
    rw [pullbackDensity_apply, hψΦ y hy, smul_eq_mul, mul_assoc]
  rw [setIntegral_congr_fun hW.measurableSet hL_pt,
    setIntegral_congr_fun hW.measurableSet hR_pt, hweak]

end ClassicalWeakAndPullback

/-! ### Section 2: `C¹` coordinate reflections (even, odd, and corner) -/

section CoordReflectionRegularity

variable {k : ℕ}

/-- Pointwise `HasFDerivAt` for a function whose values at every point belong to one of two
branches sharing the same value and Fréchet derivative at `y`. -/
private lemma hasFDerivAt_of_two_branches {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {h f₁ f₂ : E → F} {L : E →L[ℝ] F} {y : E}
    (hy₁ : h y = f₁ y) (hy₂ : h y = f₂ y)
    (hbr : ∀ᶠ z in 𝓝 y, h z = f₁ z ∨ h z = f₂ z)
    (hf₁ : HasFDerivAt f₁ L y) (hf₂ : HasFDerivAt f₂ L y) :
    HasFDerivAt h L y := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero] at hf₁ hf₂ ⊢
  rw [Asymptotics.isLittleO_iff] at hf₁ hf₂ ⊢
  intro c hc
  have hbr0 : ∀ᶠ w in 𝓝 (0 : E), h (y + w) = f₁ (y + w) ∨ h (y + w) = f₂ (y + w) := by
    have hcont : ContinuousAt (fun w : E ↦ y + w) 0 := continuousAt_const.add continuousAt_id
    exact hcont.eventually (by simpa using hbr)
  filter_upwards [hf₁ hc, hf₂ hc, hbr0] with w h1 h2 hcases
  rcases hcases with heq | heq
  · rwa [heq, hy₁]
  · rwa [heq, hy₂]

/-- Pointwise `ContinuousAt` for a function whose values eventually belong to one of two
branches sharing the same limit at `y`. -/
private lemma continuousAt_of_two_branches {E F : Type*} [TopologicalSpace E] [MetricSpace F]
    {h f₁ f₂ : E → F} {y : E} (hy₁ : h y = f₁ y) (hy₂ : h y = f₂ y)
    (hbr : ∀ᶠ z in 𝓝 y, h z = f₁ z ∨ h z = f₂ z)
    (hf₁ : ContinuousAt f₁ y) (hf₂ : ContinuousAt f₂ y) :
    ContinuousAt h y := by
  rw [ContinuousAt, Metric.tendsto_nhds] at hf₁ hf₂ ⊢
  intro ε hε
  filter_upwards [hf₁ ε hε, hf₂ ε hε, hbr] with z hz1 hz2 hcases
  rcases hcases with heq | heq
  · rwa [heq, hy₁]
  · rwa [heq, hy₂]

/-- Even reflection of `v` across `{y i = c}` from `{y i ≥ c}`. -/
def evenReflect (i : Fin k) (c : ℝ) (v : EuclideanSpace ℝ (Fin k) → ℝ)
    (y : EuclideanSpace ℝ (Fin k)) : ℝ :=
  if c ≤ y i then v y else v (reflectCoordAt i c y)

/-- Odd reflection of `v` across `{y i = c}` from `{y i ≤ c}`. -/
def oddReflect (i : Fin k) (c : ℝ) (v : EuclideanSpace ℝ (Fin k) → ℝ)
    (y : EuclideanSpace ℝ (Fin k)) : ℝ :=
  if y i ≤ c then v y else -v (reflectCoordAt i c y)

/-- On `{y i ≥ c}`, `evenReflect i c v y` agrees with `v y`. -/
theorem evenReflect_of_ge {i : Fin k} {c : ℝ} {v : EuclideanSpace ℝ (Fin k) → ℝ}
    {y : EuclideanSpace ℝ (Fin k)} (hy : c ≤ y i) : evenReflect i c v y = v y := by
  simp [evenReflect, hy]

/-- On `{y i < c}`, `evenReflect i c v y` evaluates `v` at `reflectCoordAt i c y`. -/
theorem evenReflect_of_lt {i : Fin k} {c : ℝ} {v : EuclideanSpace ℝ (Fin k) → ℝ}
    {y : EuclideanSpace ℝ (Fin k)} (hy : y i < c) :
    evenReflect i c v y = v (reflectCoordAt i c y) := by
  simp [evenReflect, not_le.2 hy]

/-- `evenReflect i c v` is invariant under coordinate reflection across `{y i = c}`. -/
@[simp] theorem evenReflect_reflectCoordAt (i : Fin k) (c : ℝ) (v : EuclideanSpace ℝ (Fin k) → ℝ)
    (y : EuclideanSpace ℝ (Fin k)) :
    evenReflect i c v (reflectCoordAt i c y) = evenReflect i c v y := by
  rcases lt_trichotomy (y i) c with hlt | heq | hgt
  · have hge : c ≤ reflectCoordAt i c y i := by rw [reflectCoordAt_apply_self]; linarith
    rw [evenReflect_of_ge hge, evenReflect_of_lt hlt]
  · rw [reflectCoordAt_eq_self heq]
  · have hlt' : reflectCoordAt i c y i < c := by rw [reflectCoordAt_apply_self]; linarith
    rw [evenReflect_of_lt hlt', reflectCoordAt_involutive, evenReflect_of_ge hgt.le]

/-- On `{y i ≤ c}`, `oddReflect i c v y` agrees with `v y`. -/
theorem oddReflect_of_le {i : Fin k} {c : ℝ} {v : EuclideanSpace ℝ (Fin k) → ℝ}
    {y : EuclideanSpace ℝ (Fin k)} (hy : y i ≤ c) : oddReflect i c v y = v y := by
  simp [oddReflect, hy]

/-- On `{y i > c}`, `oddReflect i c v y` equals `-v (reflectCoordAt i c y)`. -/
theorem oddReflect_of_gt {i : Fin k} {c : ℝ} {v : EuclideanSpace ℝ (Fin k) → ℝ}
    {y : EuclideanSpace ℝ (Fin k)} (hy : c < y i) :
    oddReflect i c v y = -v (reflectCoordAt i c y) := by
  simp [oddReflect, not_le.2 hy]

/-- `oddReflect i c v` is anti-invariant under coordinate reflection across `{y i = c}`,
assuming `v y = 0` when `y i = c`. -/
theorem oddReflect_reflectCoordAt {i : Fin k} {c : ℝ} {v : EuclideanSpace ℝ (Fin k) → ℝ}
    {y : EuclideanSpace ℝ (Fin k)} (h0 : y i = c → v y = 0) :
    oddReflect i c v (reflectCoordAt i c y) = -oddReflect i c v y := by
  rcases lt_trichotomy (y i) c with hlt | heq | hgt
  · have hgt' : c < reflectCoordAt i c y i := by rw [reflectCoordAt_apply_self]; linarith
    rw [oddReflect_of_gt hgt', reflectCoordAt_involutive, oddReflect_of_le hlt.le]
  · rw [reflectCoordAt_eq_self heq, oddReflect_of_le heq.le, h0 heq, neg_zero]
  · have hle' : reflectCoordAt i c y i ≤ c := by rw [reflectCoordAt_apply_self]; linarith
    rw [oddReflect_of_le hle', oddReflect_of_gt hgt, neg_neg]

private lemma reflectCoordLinear_toCLM_apply (i : Fin k) (w : EuclideanSpace ℝ (Fin k)) :
    (reflectCoordLinear i).toContinuousLinearMap w = reflectCoordLinear i w := rfl

private lemma fderiv_comp_reflectCoordLinear_of_single_eq_zero
    {L : EuclideanSpace ℝ (Fin k) →L[ℝ] ℝ} {i : Fin k} (hL : L (EuclideanSpace.single i 1) = 0) :
    L.comp (reflectCoordLinear i).toContinuousLinearMap = L := by
  ext w
  simp only [ContinuousLinearMap.comp_apply, reflectCoordLinear_toCLM_apply,
    reflectCoordLinear_eq_sub_smul, map_sub, map_smul, hL, smul_zero, sub_zero]

private lemma neg_fderiv_comp_reflectCoordLinear_of_zero_on_hyperplane
    {U : Set (EuclideanSpace ℝ (Fin k))} (hU : IsOpen U) {i : Fin k} {c : ℝ}
    {v : EuclideanSpace ℝ (Fin k) → ℝ} {y : EuclideanSpace ℝ (Fin k)}
    (hyU : y ∈ U) (hyc : y i = c) (hvd : DifferentiableAt ℝ v y)
    (hv0 : ∀ z ∈ U, z i = c → v z = 0) :
    (-(fderiv ℝ v y)).comp (reflectCoordLinear i).toContinuousLinearMap = fderiv ℝ v y := by
  have htan : ∀ w : EuclideanSpace ℝ (Fin k), w i = 0 → fderiv ℝ v y w = 0 := by
    intro w hw
    have hline : HasDerivAt (fun t : ℝ ↦ v (y + t • w)) (fderiv ℝ v y w) 0 := by
      have harg : HasDerivAt (fun t : ℝ ↦ y + t • w) w 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const w).const_add y
      have h0 : y + (0 : ℝ) • w = y := by simp
      have hfd' : HasFDerivAt v (fderiv ℝ v y) (y + (0 : ℝ) • w) := by
        rw [h0]; exact hvd.hasFDerivAt
      exact hfd'.comp_hasDerivAt 0 harg
    have hzero : HasDerivAt (fun t : ℝ ↦ v (y + t • w)) 0 0 := by
      have hcont : ContinuousAt (fun t : ℝ ↦ y + t • w) 0 :=
        continuousAt_const.add (continuousAt_id.smul continuousAt_const)
      have h0U : y + (0 : ℝ) • w ∈ U := by simpa using hyU
      have hev : (fun t : ℝ ↦ v (y + t • w)) =ᶠ[𝓝 (0 : ℝ)] fun _ ↦ (0 : ℝ) := by
        filter_upwards [hcont.eventually (hU.mem_nhds h0U)] with t ht
        exact hv0 _ ht (by simp [hyc, hw])
      exact (hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq hev
    exact hline.unique hzero
  ext w
  let w_tan : EuclideanSpace ℝ (Fin k) := w - (w i) • EuclideanSpace.single i (1 : ℝ)
  have hw_tan_i : w_tan i = 0 := by simp [w_tan]
  have hw_eq : w = w_tan + (w i) • EuclideanSpace.single i (1 : ℝ) := by
    dsimp only [w_tan]; abel
  have hLw : fderiv ℝ v y w = (w i) * fderiv ℝ v y (EuclideanSpace.single i 1) := by
    conv_lhs => rw [hw_eq]
    rw [map_add, htan w_tan hw_tan_i, zero_add, map_smul, smul_eq_mul]
  have hLRw : fderiv ℝ v y (reflectCoordLinear i w) =
      -(w i) * fderiv ℝ v y (EuclideanSpace.single i 1) := by
    have h1 : reflectCoordLinear i w = w_tan - (w i) • EuclideanSpace.single i (1 : ℝ) := by
      rw [reflectCoordLinear_eq_sub_smul]; dsimp only [w_tan]; module
    rw [h1, map_sub, htan w_tan hw_tan_i, zero_sub, map_smul, smul_eq_mul]; ring
  simp only [ContinuousLinearMap.comp_apply, neg_apply, reflectCoordLinear_toCLM_apply, hLRw, hLw]
  ring

/-- `evenReflect i c v` is `C¹` on any open `R_{i,c}`-invariant set `U` when `v` is `C¹` on
`U ∩ {y i ≥ c}` with vanishing `i`-th partial derivative on `U ∩ {y i = c}`. -/
theorem contDiffOn_evenReflect {i : Fin k} {c : ℝ}
    {U : Set (EuclideanSpace ℝ (Fin k))} (hU : IsOpen U)
    (hU_sym : ∀ y ∈ U, reflectCoordAt i c y ∈ U)
    {v : EuclideanSpace ℝ (Fin k) → ℝ}
    (hv_cd : ∀ y ∈ U, c ≤ y i → ContDiffAt ℝ 1 v y)
    (hv_neu : ∀ y ∈ U, y i = c → (∇ v y) i = 0) :
    ContDiffOn ℝ 1 (evenReflect i c v) U ∧
      (∀ y ∈ U, c ≤ y i → ∇ (evenReflect i c v) y = ∇ v y) ∧
      (∀ y ∈ U, y i < c →
        ∇ (evenReflect i c v) y = reflectCoordLinear i (∇ v (reflectCoordAt i c y))) := by
  have hfd : ∀ y ∈ U, HasFDerivAt (evenReflect i c v)
      (if c ≤ y i then fderiv ℝ v y
        else (fderiv ℝ v (reflectCoordAt i c y)).comp
          (reflectCoordLinear i).toContinuousLinearMap) y := by
    intro y hyU
    rcases lt_trichotomy c (y i) with hgt | heq | hlt
    · simp only [hgt.le, ↓reduceIte]
      have hev : evenReflect i c v =ᶠ[𝓝 y] v := by
        have hopen : IsOpen {z : EuclideanSpace ℝ (Fin k) | c < z i} :=
          isOpen_lt continuous_const (EuclideanSpace.proj i :
            EuclideanSpace ℝ (Fin k) →L[ℝ] ℝ).continuous
        filter_upwards [hopen.mem_nhds hgt] with z hz
        exact evenReflect_of_ge (show c < z i from hz).le
      exact ((hv_cd y hyU hgt.le).differentiableAt one_ne_zero).hasFDerivAt.congr_of_eventuallyEq
        hev
    · simp only [heq.le, ↓reduceIte]
      have hvd : DifferentiableAt ℝ v y := (hv_cd y hyU heq.le).differentiableAt one_ne_zero
      have hL0 : fderiv ℝ v y (EuclideanSpace.single i 1) = 0 := by
        rw [← inner_gradient_left, EuclideanSpace.inner_single_right, one_mul]
        exact hv_neu y hyU heq.symm
      have hRfd : HasFDerivAt (v ∘ reflectCoordAt i c) (fderiv ℝ v y) y := by
        have h1 : HasFDerivAt v (fderiv ℝ v y) (reflectCoordAt i c y) := by
          rw [reflectCoordAt_eq_self heq.symm]; exact hvd.hasFDerivAt
        have h2 := h1.comp y (hasFDerivAt_reflectCoordAt i c y)
        rwa [fderiv_comp_reflectCoordLinear_of_single_eq_zero hL0] at h2
      refine hasFDerivAt_of_two_branches
        (evenReflect_of_ge heq.le)
        (by rw [evenReflect_of_ge heq.le, Function.comp_apply, reflectCoordAt_eq_self heq.symm])
        (.of_forall fun z ↦ ?_) hvd.hasFDerivAt hRfd
      by_cases hz : c ≤ z i
      · exact Or.inl (evenReflect_of_ge hz)
      · exact Or.inr (evenReflect_of_lt (not_le.1 hz))
    · simp only [not_le.2 hlt, ↓reduceIte]
      have hyR : reflectCoordAt i c y ∈ U := hU_sym y hyU
      have hgeR : c ≤ reflectCoordAt i c y i := by rw [reflectCoordAt_apply_self]; linarith
      have hvd : DifferentiableAt ℝ v (reflectCoordAt i c y) :=
        (hv_cd _ hyR hgeR).differentiableAt one_ne_zero
      have hev : evenReflect i c v =ᶠ[𝓝 y] (v ∘ reflectCoordAt i c) := by
        have hopen : IsOpen {z : EuclideanSpace ℝ (Fin k) | z i < c} :=
          isOpen_lt (EuclideanSpace.proj i :
            EuclideanSpace ℝ (Fin k) →L[ℝ] ℝ).continuous continuous_const
        filter_upwards [hopen.mem_nhds hlt] with z hz
        exact evenReflect_of_lt hz
      exact (hvd.hasFDerivAt.comp y (hasFDerivAt_reflectCoordAt i c y)).congr_of_eventuallyEq hev
  have hgrad_ge : ∀ y ∈ U, c ≤ y i → ∇ (evenReflect i c v) y = ∇ v y := fun y hyU hge ↦ by
    have h := (hfd y hyU).fderiv
    simp only [hge, ↓reduceIte] at h
    simp only [gradient, h]
  have hgrad_lt : ∀ y ∈ U, y i < c →
      ∇ (evenReflect i c v) y = reflectCoordLinear i (∇ v (reflectCoordAt i c y)) := by
    intro y hyU hlt
    have h := (hfd y hyU).fderiv
    simp only [not_le.2 hlt, ↓reduceIte] at h
    refine ext_inner_right ℝ fun w ↦ ?_
    rw [gradient, InnerProductSpace.toDual_symm_apply, h, ContinuousLinearMap.comp_apply,
      reflectCoordLinear_toCLM_apply, ← inner_gradient_left,
      real_inner_comm, inner_reflectCoordLinear_left, real_inner_comm]
  have hcont : ContinuousOn (fderiv ℝ (evenReflect i c v)) U := by
    intro y hyU
    refine ContinuousAt.continuousWithinAt ?_
    rcases lt_trichotomy c (y i) with hgt | heq | hlt
    · have hopen : IsOpen (U ∩ {z : EuclideanSpace ℝ (Fin k) | c < z i}) :=
        hU.inter (isOpen_lt continuous_const
          (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin k) →L[ℝ] ℝ).continuous)
      have hev : fderiv ℝ (evenReflect i c v) =ᶠ[𝓝 y] fderiv ℝ v := by
        filter_upwards [hopen.mem_nhds ⟨hyU, hgt⟩] with z ⟨hzU, hzgt⟩
        have h := (hfd z hzU).fderiv
        simpa [(show c < z i from hzgt).le] using h
      exact ((hv_cd y hyU hgt.le).continuousAt_fderiv one_ne_zero).congr hev.symm
    · have hL0 : fderiv ℝ v y (EuclideanSpace.single i 1) = 0 := by
        rw [← inner_gradient_left, EuclideanSpace.inner_single_right, one_mul]
        exact hv_neu y hyU heq.symm
      have hf1 : ContinuousAt (fderiv ℝ v) y := (hv_cd y hyU heq.le).continuousAt_fderiv one_ne_zero
      let g2 : EuclideanSpace ℝ (Fin k) → (EuclideanSpace ℝ (Fin k) →L[ℝ] ℝ) :=
        fun z ↦ (fderiv ℝ v (reflectCoordAt i c z)).comp
          (reflectCoordLinear i).toContinuousLinearMap
      have hf2 : ContinuousAt g2 y := by
        have hcompL : Continuous (fun L : EuclideanSpace ℝ (Fin k) →L[ℝ] ℝ ↦
            L.comp (reflectCoordLinear i).toContinuousLinearMap) :=
          ((ContinuousLinearMap.compL ℝ _ _ ℝ).flip
            (reflectCoordLinear i).toContinuousLinearMap).continuous
        have hRcont : ContinuousAt (reflectCoordAt i c) y :=
          (contDiff_reflectCoordAt i c).continuous.continuousAt
        have h1 : ContinuousAt (fderiv ℝ v) (reflectCoordAt i c y) := by
          rw [reflectCoordAt_eq_self heq.symm]; exact hf1
        exact hcompL.continuousAt.comp (h1.comp hRcont)
      have hy1 : fderiv ℝ (evenReflect i c v) y = fderiv ℝ v y := by
        have h := (hfd y hyU).fderiv; simpa [heq.le] using h
      have hy2 : fderiv ℝ (evenReflect i c v) y = g2 y := by
        rw [hy1]; dsimp only [g2]; rw [reflectCoordAt_eq_self heq.symm,
          fderiv_comp_reflectCoordLinear_of_single_eq_zero hL0]
      refine continuousAt_of_two_branches hy1 hy2 ?_ hf1 hf2
      filter_upwards [hU.mem_nhds hyU] with z hzU
      have h := (hfd z hzU).fderiv
      by_cases hzc : c ≤ z i
      · exact Or.inl (by simpa [hzc] using h)
      · exact Or.inr (by simpa [g2, hzc] using h)
    · have hyR : reflectCoordAt i c y ∈ U := hU_sym y hyU
      have hgeR : c ≤ reflectCoordAt i c y i := by rw [reflectCoordAt_apply_self]; linarith
      have hopen : IsOpen (U ∩ {z : EuclideanSpace ℝ (Fin k) | z i < c}) :=
        hU.inter (isOpen_lt
          (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin k) →L[ℝ] ℝ).continuous continuous_const)
      let g2 : EuclideanSpace ℝ (Fin k) → (EuclideanSpace ℝ (Fin k) →L[ℝ] ℝ) :=
        fun z ↦ (fderiv ℝ v (reflectCoordAt i c z)).comp
          (reflectCoordLinear i).toContinuousLinearMap
      have hev : fderiv ℝ (evenReflect i c v) =ᶠ[𝓝 y] g2 := by
        filter_upwards [hopen.mem_nhds ⟨hyU, hlt⟩] with z ⟨hzU, hzlt⟩
        have h := (hfd z hzU).fderiv
        simpa [g2, not_le.2 (show z i < c from hzlt)] using h
      have hcompL : Continuous (fun L : EuclideanSpace ℝ (Fin k) →L[ℝ] ℝ ↦
          L.comp (reflectCoordLinear i).toContinuousLinearMap) :=
        ((ContinuousLinearMap.compL ℝ _ _ ℝ).flip
          (reflectCoordLinear i).toContinuousLinearMap).continuous
      have hRcont : ContinuousAt (reflectCoordAt i c) y :=
        (contDiff_reflectCoordAt i c).continuous.continuousAt
      exact (hcompL.continuousAt.comp
        (((hv_cd _ hyR hgeR).continuousAt_fderiv one_ne_zero).comp hRcont)).congr hev.symm
  refine ⟨(contDiffOn_succ_iff_fderiv_of_isOpen (n := 0) hU).2
    ⟨fun y hyU ↦ (hfd y hyU).differentiableAt.differentiableWithinAt, by simp,
      by simpa only [contDiffOn_zero] using hcont⟩, hgrad_ge, hgrad_lt⟩

/-- `oddReflect i c v` is `C¹` on any open `R_{i,c}`-invariant set `U` when `v` is `C¹` on
`U ∩ {y i ≤ c}` and vanishes on `U ∩ {y i = c}`. -/
theorem contDiffOn_oddReflect {i : Fin k} {c : ℝ}
    {U : Set (EuclideanSpace ℝ (Fin k))} (hU : IsOpen U)
    (hU_sym : ∀ y ∈ U, reflectCoordAt i c y ∈ U)
    {v : EuclideanSpace ℝ (Fin k) → ℝ}
    (hv_cd : ∀ y ∈ U, y i ≤ c → ContDiffAt ℝ 1 v y)
    (hv_dir : ∀ y ∈ U, y i = c → v y = 0) :
    ContDiffOn ℝ 1 (oddReflect i c v) U ∧
      (∀ y ∈ U, y i ≤ c → ∇ (oddReflect i c v) y = ∇ v y) ∧
      (∀ y ∈ U, c < y i →
        ∇ (oddReflect i c v) y = -(reflectCoordLinear i (∇ v (reflectCoordAt i c y)))) := by
  have hfd : ∀ y ∈ U, HasFDerivAt (oddReflect i c v)
      (if y i ≤ c then fderiv ℝ v y
        else (-(fderiv ℝ v (reflectCoordAt i c y))).comp
          (reflectCoordLinear i).toContinuousLinearMap) y := by
    intro y hyU
    rcases lt_trichotomy (y i) c with hlt | heq | hgt
    · simp only [hlt.le, ↓reduceIte]
      have hev : oddReflect i c v =ᶠ[𝓝 y] v := by
        have hopen : IsOpen {z : EuclideanSpace ℝ (Fin k) | z i < c} :=
          isOpen_lt (EuclideanSpace.proj i :
            EuclideanSpace ℝ (Fin k) →L[ℝ] ℝ).continuous continuous_const
        filter_upwards [hopen.mem_nhds hlt] with z hz
        exact oddReflect_of_le (show z i < c from hz).le
      exact ((hv_cd y hyU hlt.le).differentiableAt one_ne_zero).hasFDerivAt.congr_of_eventuallyEq
        hev
    · simp only [heq.le, ↓reduceIte]
      have hvd : DifferentiableAt ℝ v y := (hv_cd y hyU heq.le).differentiableAt one_ne_zero
      have hLsym := neg_fderiv_comp_reflectCoordLinear_of_zero_on_hyperplane
        hU hyU heq hvd hv_dir
      have hRfd : HasFDerivAt (fun z ↦ -v (reflectCoordAt i c z)) (fderiv ℝ v y) y := by
        have h1 : HasFDerivAt v (fderiv ℝ v y) (reflectCoordAt i c y) := by
          rw [reflectCoordAt_eq_self heq]; exact hvd.hasFDerivAt
        have h2 := (h1.neg).comp y (hasFDerivAt_reflectCoordAt i c y)
        rwa [hLsym] at h2
      refine hasFDerivAt_of_two_branches
        (oddReflect_of_le heq.le)
        (by rw [oddReflect_of_le heq.le, reflectCoordAt_eq_self heq, hv_dir y hyU heq, neg_zero])
        (.of_forall fun z ↦ ?_) hvd.hasFDerivAt hRfd
      by_cases hz : z i ≤ c
      · exact Or.inl (oddReflect_of_le hz)
      · exact Or.inr (oddReflect_of_gt (not_le.1 hz))
    · simp only [not_le.2 hgt, ↓reduceIte]
      have hyR : reflectCoordAt i c y ∈ U := hU_sym y hyU
      have hleR : reflectCoordAt i c y i ≤ c := by rw [reflectCoordAt_apply_self]; linarith
      have hvd : DifferentiableAt ℝ v (reflectCoordAt i c y) :=
        (hv_cd _ hyR hleR).differentiableAt one_ne_zero
      have hev : oddReflect i c v =ᶠ[𝓝 y] (fun z ↦ -v (reflectCoordAt i c z)) := by
        have hopen : IsOpen {z : EuclideanSpace ℝ (Fin k) | c < z i} :=
          isOpen_lt continuous_const (EuclideanSpace.proj i :
            EuclideanSpace ℝ (Fin k) →L[ℝ] ℝ).continuous
        filter_upwards [hopen.mem_nhds hgt] with z hz
        exact oddReflect_of_gt hz
      exact ((hvd.hasFDerivAt.neg).comp y
        (hasFDerivAt_reflectCoordAt i c y)).congr_of_eventuallyEq hev
  have hgrad_le : ∀ y ∈ U, y i ≤ c → ∇ (oddReflect i c v) y = ∇ v y := fun y hyU hle ↦ by
    have h := (hfd y hyU).fderiv
    simp only [hle, ↓reduceIte] at h
    simp only [gradient, h]
  have hgrad_gt : ∀ y ∈ U, c < y i →
      ∇ (oddReflect i c v) y = -(reflectCoordLinear i (∇ v (reflectCoordAt i c y))) := by
    intro y hyU hgt
    have h := (hfd y hyU).fderiv
    simp only [not_le.2 hgt, ↓reduceIte] at h
    refine ext_inner_right ℝ fun w ↦ ?_
    rw [gradient, InnerProductSpace.toDual_symm_apply, h, ContinuousLinearMap.comp_apply,
      neg_apply, reflectCoordLinear_toCLM_apply, ← inner_gradient_left,
      inner_neg_left, real_inner_comm, inner_reflectCoordLinear_left, real_inner_comm]
  have hcont : ContinuousOn (fderiv ℝ (oddReflect i c v)) U := by
    intro y hyU
    refine ContinuousAt.continuousWithinAt ?_
    rcases lt_trichotomy (y i) c with hlt | heq | hgt
    · have hopen : IsOpen (U ∩ {z : EuclideanSpace ℝ (Fin k) | z i < c}) :=
        hU.inter (isOpen_lt
          (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin k) →L[ℝ] ℝ).continuous continuous_const)
      have hev : fderiv ℝ (oddReflect i c v) =ᶠ[𝓝 y] fderiv ℝ v := by
        filter_upwards [hopen.mem_nhds ⟨hyU, hlt⟩] with z ⟨hzU, hzlt⟩
        have h := (hfd z hzU).fderiv
        simpa [(show z i < c from hzlt).le] using h
      exact ((hv_cd y hyU hlt.le).continuousAt_fderiv one_ne_zero).congr hev.symm
    · have hvd : DifferentiableAt ℝ v y := (hv_cd y hyU heq.le).differentiableAt one_ne_zero
      have hLsym := neg_fderiv_comp_reflectCoordLinear_of_zero_on_hyperplane
        hU hyU heq hvd hv_dir
      have hf1 : ContinuousAt (fderiv ℝ v) y := (hv_cd y hyU heq.le).continuousAt_fderiv one_ne_zero
      let g2 : EuclideanSpace ℝ (Fin k) → (EuclideanSpace ℝ (Fin k) →L[ℝ] ℝ) :=
        fun z ↦ (-(fderiv ℝ v (reflectCoordAt i c z))).comp
          (reflectCoordLinear i).toContinuousLinearMap
      have hf2 : ContinuousAt g2 y := by
        have hcompL : Continuous (fun L : EuclideanSpace ℝ (Fin k) →L[ℝ] ℝ ↦
            (-L).comp (reflectCoordLinear i).toContinuousLinearMap) :=
          ((ContinuousLinearMap.compL ℝ _ _ ℝ).flip
            (reflectCoordLinear i).toContinuousLinearMap).continuous.comp continuous_neg
        have hRcont : ContinuousAt (reflectCoordAt i c) y :=
          (contDiff_reflectCoordAt i c).continuous.continuousAt
        have h1 : ContinuousAt (fderiv ℝ v) (reflectCoordAt i c y) := by
          rw [reflectCoordAt_eq_self heq]; exact hf1
        exact hcompL.continuousAt.comp (h1.comp hRcont)
      have hy1 : fderiv ℝ (oddReflect i c v) y = fderiv ℝ v y := by
        have h := (hfd y hyU).fderiv; simpa [heq.le] using h
      have hy2 : fderiv ℝ (oddReflect i c v) y = g2 y := by
        rw [hy1]; dsimp only [g2]; rw [reflectCoordAt_eq_self heq, hLsym]
      refine continuousAt_of_two_branches hy1 hy2 ?_ hf1 hf2
      filter_upwards [hU.mem_nhds hyU] with z hzU
      have h := (hfd z hzU).fderiv
      by_cases hzc : z i ≤ c
      · exact Or.inl (by simpa [hzc] using h)
      · exact Or.inr (by simpa [g2, hzc] using h)
    · have hyR : reflectCoordAt i c y ∈ U := hU_sym y hyU
      have hleR : reflectCoordAt i c y i ≤ c := by rw [reflectCoordAt_apply_self]; linarith
      have hopen : IsOpen (U ∩ {z : EuclideanSpace ℝ (Fin k) | c < z i}) :=
        hU.inter (isOpen_lt continuous_const
          (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin k) →L[ℝ] ℝ).continuous)
      let g2 : EuclideanSpace ℝ (Fin k) → (EuclideanSpace ℝ (Fin k) →L[ℝ] ℝ) :=
        fun z ↦ (-(fderiv ℝ v (reflectCoordAt i c z))).comp
          (reflectCoordLinear i).toContinuousLinearMap
      have hev : fderiv ℝ (oddReflect i c v) =ᶠ[𝓝 y] g2 := by
        filter_upwards [hopen.mem_nhds ⟨hyU, hgt⟩] with z ⟨hzU, hzgt⟩
        have h := (hfd z hzU).fderiv
        simpa [g2, not_le.2 (show c < z i from hzgt)] using h
      have hcompL : Continuous (fun L : EuclideanSpace ℝ (Fin k) →L[ℝ] ℝ ↦
          (-L).comp (reflectCoordLinear i).toContinuousLinearMap) :=
        ((ContinuousLinearMap.compL ℝ _ _ ℝ).flip
          (reflectCoordLinear i).toContinuousLinearMap).continuous.comp continuous_neg
      have hRcont : ContinuousAt (reflectCoordAt i c) y :=
        (contDiff_reflectCoordAt i c).continuous.continuousAt
      exact (hcompL.continuousAt.comp
        (((hv_cd _ hyR hleR).continuousAt_fderiv one_ne_zero).comp hRcont)).congr hev.symm
  refine ⟨(contDiffOn_succ_iff_fderiv_of_isOpen (n := 0) hU).2
    ⟨fun y hyU ↦ (hfd y hyU).differentiableAt.differentiableWithinAt, by simp,
      by simpa only [contDiffOn_zero] using hcont⟩, hgrad_le, hgrad_gt⟩

/-- Corner double reflection: even across `{y_{last} = 0}` and odd across `{y_0 = a}`. -/
def cornerReflect {d : ℕ} (a : ℝ) (v : EuclideanSpace ℝ (Fin (d + 2)) → ℝ)
    (y : EuclideanSpace ℝ (Fin (d + 2))) : ℝ :=
  oddReflect (0 : Fin (d + 2)) a (evenReflect (Fin.last (d + 1)) 0 v) y

/-- Evaluation formula for `cornerReflect`. -/
theorem cornerReflect_apply {d : ℕ} (a : ℝ) (v : EuclideanSpace ℝ (Fin (d + 2)) → ℝ)
    (y : EuclideanSpace ℝ (Fin (d + 2))) :
    cornerReflect a v y =
      oddReflect (0 : Fin (d + 2)) a (evenReflect (Fin.last (d + 1)) 0 v) y := by
  rw [cornerReflect]

private lemma zero_ne_last_succ (d : ℕ) :
    (0 : Fin (d + 2)) ≠ Fin.last (d + 1) := by
  intro h; have := congrArg Fin.val h; simp [Fin.val_last] at this

private lemma hasFDerivAt_of_four_branches {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {h f₁ f₂ f₃ f₄ : E → F} {L : E →L[ℝ] F} {y : E}
    (hy₁ : h y = f₁ y) (hy₂ : h y = f₂ y) (hy₃ : h y = f₃ y) (hy₄ : h y = f₄ y)
    (hbr : ∀ᶠ z in 𝓝 y, h z = f₁ z ∨ h z = f₂ z ∨ h z = f₃ z ∨ h z = f₄ z)
    (hf₁ : HasFDerivAt f₁ L y) (hf₂ : HasFDerivAt f₂ L y)
    (hf₃ : HasFDerivAt f₃ L y) (hf₄ : HasFDerivAt f₄ L y) :
    HasFDerivAt h L y := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero] at hf₁ hf₂ hf₃ hf₄ ⊢
  rw [Asymptotics.isLittleO_iff] at hf₁ hf₂ hf₃ hf₄ ⊢
  intro c hc
  have hbr0 : ∀ᶠ w in 𝓝 (0 : E), h (y + w) = f₁ (y + w) ∨ h (y + w) = f₂ (y + w) ∨
      h (y + w) = f₃ (y + w) ∨ h (y + w) = f₄ (y + w) := by
    have hcont : ContinuousAt (fun w : E ↦ y + w) 0 := continuousAt_const.add continuousAt_id
    exact hcont.eventually (by simpa using hbr)
  filter_upwards [hf₁ hc, hf₂ hc, hf₃ hc, hf₄ hc, hbr0] with w h1 h2 h3 h4 hcases
  rcases hcases with heq | heq | heq | heq
  · rwa [heq, hy₁]
  · rwa [heq, hy₂]
  · rwa [heq, hy₃]
  · rwa [heq, hy₄]

private lemma continuousAt_of_four_branches {E F : Type*} [TopologicalSpace E] [MetricSpace F]
    {h f₁ f₂ f₃ f₄ : E → F} {y : E}
    (hy₁ : h y = f₁ y) (hy₂ : h y = f₂ y) (hy₃ : h y = f₃ y) (hy₄ : h y = f₄ y)
    (hbr : ∀ᶠ z in 𝓝 y, h z = f₁ z ∨ h z = f₂ z ∨ h z = f₃ z ∨ h z = f₄ z)
    (hf₁ : ContinuousAt f₁ y) (hf₂ : ContinuousAt f₂ y)
    (hf₃ : ContinuousAt f₃ y) (hf₄ : ContinuousAt f₄ y) :
    ContinuousAt h y := by
  rw [ContinuousAt, Metric.tendsto_nhds] at hf₁ hf₂ hf₃ hf₄ ⊢
  intro ε hε
  filter_upwards [hf₁ ε hε, hf₂ ε hε, hf₃ ε hε, hf₄ ε hε, hbr] with
    z hz1 hz2 hz3 hz4 hcases
  rcases hcases with heq | heq | heq | heq
  · rwa [heq, hy₁]
  · rwa [heq, hy₂]
  · rwa [heq, hy₃]
  · rwa [heq, hy₄]

/-- `cornerReflect a v` is `C¹` on any open set `U` symmetric under both `R_{last, 0}` and
`R_{0, a}` when `v` is `C¹` on `U ∩ {y_0 ≤ a, y_{last} ≥ 0}`, vanishes on `{y_0 = a, y_{last} ≥ 0}`,
and has vanishing normal derivative `(∇ v y)_{last} = 0` on `{y_0 ≤ a, y_{last} = 0}`. -/
theorem contDiffOn_cornerReflect {d : ℕ} {a : ℝ}
    {U : Set (EuclideanSpace ℝ (Fin (d + 2)))} (hU : IsOpen U)
    (hU_last : ∀ y ∈ U, reflectCoordLinear (Fin.last (d + 1)) y ∈ U)
    (hU_zero : ∀ y ∈ U, reflectCoordAt (0 : Fin (d + 2)) a y ∈ U)
    {v : EuclideanSpace ℝ (Fin (d + 2)) → ℝ}
    (hv_cd : ∀ y ∈ U, y 0 ≤ a → 0 ≤ y (Fin.last (d + 1)) → ContDiffAt ℝ 1 v y)
    (hv_dir : ∀ y ∈ U, y 0 = a → 0 ≤ y (Fin.last (d + 1)) → v y = 0)
    (hv_neu : ∀ y ∈ U, y 0 ≤ a → y (Fin.last (d + 1)) = 0 → (∇ v y) (Fin.last (d + 1)) = 0) :
    ContDiffOn ℝ 1 (cornerReflect a v) U ∧
      (∀ y ∈ U, y 0 ≤ a → 0 ≤ y (Fin.last (d + 1)) → ∇ (cornerReflect a v) y = ∇ v y) ∧
      (∀ y ∈ U, y 0 ≤ a → y (Fin.last (d + 1)) < 0 →
        ∇ (cornerReflect a v) y =
          reflectCoordLinear (Fin.last (d + 1))
            (∇ v (reflectCoordLinear (Fin.last (d + 1)) y))) ∧
      (∀ y ∈ U, a < y 0 → 0 ≤ y (Fin.last (d + 1)) →
        ∇ (cornerReflect a v) y =
          -(reflectCoordLinear (0 : Fin (d + 2))
            (∇ v (reflectCoordAt (0 : Fin (d + 2)) a y)))) ∧
      (∀ y ∈ U, a < y 0 → y (Fin.last (d + 1)) < 0 →
        ∇ (cornerReflect a v) y =
          -(reflectCoordLinear (0 : Fin (d + 2))
            (reflectCoordLinear (Fin.last (d + 1))
              (∇ v (reflectCoordLinear (Fin.last (d + 1))
                (reflectCoordAt (0 : Fin (d + 2)) a y)))))) := by
  let i0 : Fin (d + 2) := 0
  let il : Fin (d + 2) := Fin.last (d + 1)
  have hne : i0 ≠ il := zero_ne_last_succ d
  let R0 := reflectCoordAt i0 a
  let Rl := reflectCoordLinear il
  let L0 := (reflectCoordLinear i0).toContinuousLinearMap
  let Ll := (reflectCoordLinear il).toContinuousLinearMap
  let f1 : EuclideanSpace ℝ (Fin (d + 2)) → ℝ := v
  let f2 : EuclideanSpace ℝ (Fin (d + 2)) → ℝ := fun z ↦ v (Rl z)
  let f3 : EuclideanSpace ℝ (Fin (d + 2)) → ℝ := fun z ↦ -v (R0 z)
  let f4 : EuclideanSpace ℝ (Fin (d + 2)) → ℝ := fun z ↦ -v (Rl (R0 z))
  let D1 : EuclideanSpace ℝ (Fin (d + 2)) → (EuclideanSpace ℝ (Fin (d + 2)) →L[ℝ] ℝ) :=
    fun z ↦ fderiv ℝ v z
  let D2 : EuclideanSpace ℝ (Fin (d + 2)) → (EuclideanSpace ℝ (Fin (d + 2)) →L[ℝ] ℝ) :=
    fun z ↦ (fderiv ℝ v (Rl z)).comp Ll
  let D3 : EuclideanSpace ℝ (Fin (d + 2)) → (EuclideanSpace ℝ (Fin (d + 2)) →L[ℝ] ℝ) :=
    fun z ↦ (-(fderiv ℝ v (R0 z))).comp L0
  let D4 : EuclideanSpace ℝ (Fin (d + 2)) → (EuclideanSpace ℝ (Fin (d + 2)) →L[ℝ] ℝ) :=
    fun z ↦ (-(fderiv ℝ v (Rl (R0 z)))).comp (Ll.comp L0)
  let Dcor : EuclideanSpace ℝ (Fin (d + 2)) → (EuclideanSpace ℝ (Fin (d + 2)) →L[ℝ] ℝ) :=
    fun z ↦ if z i0 ≤ a then (if 0 ≤ z il then D1 z else D2 z)
            else (if 0 ≤ z il then D3 z else D4 z)
  have hcor_eq : ∀ z, cornerReflect a v z =
      if z i0 ≤ a then (if 0 ≤ z il then f1 z else f2 z)
      else (if 0 ≤ z il then f3 z else f4 z) := fun z ↦ by
    dsimp only [cornerReflect, oddReflect, evenReflect, f1, f2, f3, f4, R0, Rl, i0, il]
    by_cases h0 : z 0 ≤ a <;> by_cases hl : 0 ≤ z (Fin.last (d + 1)) <;>
      simp [h0, hl, reflectCoordAt_zero]
  -- At any corner `y ∈ U` with `y i0 = a, y il = 0`, `fderiv ℝ v y` depends only on `i0`.
  have hcorner_L : ∀ y ∈ U, y i0 = a → y il = 0 →
      D2 y = D1 y ∧ D3 y = D1 y ∧ D4 y = D1 y := by
    intro y hyU hy0 hyl
    have hvd : DifferentiableAt ℝ v y := (hv_cd y hyU hy0.le hyl.ge).differentiableAt one_ne_zero
    have hL_il : fderiv ℝ v y (EuclideanSpace.single il 1) = 0 := by
      rw [← inner_gradient_left, EuclideanSpace.inner_single_right, one_mul]
      exact hv_neu y hyU hy0.le hyl
    have hL_tan : ∀ w : EuclideanSpace ℝ (Fin (d + 2)), w i0 = 0 → w il = 0 →
        fderiv ℝ v y w = 0 := by
      intro w hw0 hwl
      have hline : HasDerivAt (fun t : ℝ ↦ v (y + t • w)) (fderiv ℝ v y w) 0 := by
        have harg : HasDerivAt (fun t : ℝ ↦ y + t • w) w 0 := by
          simpa using ((hasDerivAt_id (0 : ℝ)).smul_const w).const_add y
        have h0 : y + (0 : ℝ) • w = y := by simp
        have hfd' : HasFDerivAt v (fderiv ℝ v y) (y + (0 : ℝ) • w) := by
          rw [h0]; exact hvd.hasFDerivAt
        exact hfd'.comp_hasDerivAt 0 harg
      have hzero : HasDerivAt (fun t : ℝ ↦ v (y + t • w)) 0 0 := by
        have hcont : ContinuousAt (fun t : ℝ ↦ y + t • w) 0 :=
          continuousAt_const.add (continuousAt_id.smul continuousAt_const)
        have h0U : y + (0 : ℝ) • w ∈ U := by simpa using hyU
        have hev : (fun t : ℝ ↦ v (y + t • w)) =ᶠ[𝓝 (0 : ℝ)] fun _ ↦ (0 : ℝ) := by
          filter_upwards [hcont.eventually (hU.mem_nhds h0U)] with t ht
          dsimp only [i0, il] at hy0 hyl hw0 hwl
          exact hv_dir _ ht (by simp [hy0, hw0]) (by simp [hyl, hwl])
        exact (hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq hev
      exact hline.unique hzero
    have hL_only0 : ∀ w : EuclideanSpace ℝ (Fin (d + 2)),
        fderiv ℝ v y w = (w i0) * fderiv ℝ v y (EuclideanSpace.single i0 1) := fun w ↦ by
      let w' := w - (w i0) • EuclideanSpace.single i0 (1 : ℝ) -
        (w il) • EuclideanSpace.single il (1 : ℝ)
      have hw'0 : w' i0 = 0 := by simp [w', hne]
      have hw'l : w' il = 0 := by simp [w', hne.symm]
      have hw_eq : w = w' + (w i0) • EuclideanSpace.single i0 (1 : ℝ) +
          (w il) • EuclideanSpace.single il (1 : ℝ) := by
        dsimp only [w']; abel
      conv_lhs => rw [hw_eq]
      rw [map_add, map_add, hL_tan w' hw'0 hw'l, map_smul, map_smul, hL_il]
      simp [smul_eq_mul]
    have hRly : Rl y = y := by
      dsimp only [Rl]; rw [← reflectCoordAt_zero]; exact reflectCoordAt_eq_self hyl
    have hR0y : R0 y = y := reflectCoordAt_eq_self hy0
    refine ⟨?_, ?_, ?_⟩
    · ext w
      simp only [D2, D1, Ll, hRly, ContinuousLinearMap.comp_apply, reflectCoordLinear_toCLM_apply]
      rw [hL_only0 (reflectCoordLinear il w), hL_only0 w, reflectCoordLinear_apply_of_ne hne]
    · ext w
      simp only [D3, D1, L0, hR0y, ContinuousLinearMap.comp_apply, neg_apply,
        reflectCoordLinear_toCLM_apply]
      rw [hL_only0 (reflectCoordLinear i0 w), hL_only0 w, reflectCoordLinear_apply_self]
      ring
    · ext w
      simp only [D4, D1, L0, Ll, hR0y, hRly, ContinuousLinearMap.comp_apply, neg_apply,
        reflectCoordLinear_toCLM_apply]
      rw [hL_only0 (reflectCoordLinear il (reflectCoordLinear i0 w)), hL_only0 w,
        reflectCoordLinear_apply_of_ne hne, reflectCoordLinear_apply_self]
      ring
  -- Check `HasFDerivAt (cornerReflect a v) (Dcor y) y` at every `y ∈ U` by case split on signs.
  have hfd_f1 : ∀ y ∈ U, y i0 ≤ a → 0 ≤ y il → HasFDerivAt f1 (D1 y) y := fun y hyU h0 hl ↦
    ((hv_cd y hyU h0 hl).differentiableAt one_ne_zero).hasFDerivAt
  have hfd_f2 : ∀ y ∈ U, y i0 ≤ a → y il ≤ 0 → HasFDerivAt f2 (D2 y) y := fun y hyU h0 hl ↦ by
    have hRl0 : (Rl y) i0 ≤ a := by rwa [reflectCoordLinear_apply_of_ne hne]
    have hRll : 0 ≤ (Rl y) il := by simp [Rl, hl]
    exact (((hv_cd _ (hU_last y hyU) hRl0 hRll).differentiableAt one_ne_zero).hasFDerivAt).comp y
      (reflectCoordLinear il).toContinuousLinearMap.hasFDerivAt
  have hfd_f3 : ∀ y ∈ U, a ≤ y i0 → 0 ≤ y il → HasFDerivAt f3 (D3 y) y := fun y hyU h0 hl ↦ by
    have hR00 : (R0 y) i0 ≤ a := by dsimp only [R0]; rw [reflectCoordAt_apply_self]; linarith
    have hR0l : 0 ≤ (R0 y) il := by rwa [reflectCoordAt_apply_of_ne hne.symm]
    exact (((hv_cd _ (hU_zero y hyU) hR00 hR0l).differentiableAt
      one_ne_zero).hasFDerivAt.neg).comp y (hasFDerivAt_reflectCoordAt i0 a y)
  have hfd_f4 : ∀ y ∈ U, a ≤ y i0 → y il ≤ 0 → HasFDerivAt f4 (D4 y) y := fun y hyU h0 hl ↦ by
    have hR00 : (R0 y) i0 ≤ a := by dsimp only [R0]; rw [reflectCoordAt_apply_self]; linarith
    have hR0l : (R0 y) il ≤ 0 := by rwa [reflectCoordAt_apply_of_ne hne.symm]
    have h40 : (Rl (R0 y)) i0 ≤ a := by rwa [reflectCoordLinear_apply_of_ne hne]
    have h4l : 0 ≤ (Rl (R0 y)) il := by simp [Rl, hR0l]
    have hcomp_R : HasFDerivAt (fun z ↦ Rl (R0 z)) (Ll.comp L0) y :=
      (reflectCoordLinear il).toContinuousLinearMap.hasFDerivAt.comp y
        (hasFDerivAt_reflectCoordAt i0 a y)
    exact ((((hv_cd _ (hU_last _ (hU_zero y hyU)) h40 h4l).differentiableAt
      one_ne_zero).hasFDerivAt).neg).comp y hcomp_R
  have hopen_lt0 : IsOpen {z : EuclideanSpace ℝ (Fin (d + 2)) | z i0 < a} :=
    isOpen_lt (EuclideanSpace.proj i0 : EuclideanSpace ℝ (Fin (d + 2)) →L[ℝ] ℝ).continuous
      continuous_const
  have hopen_gt0 : IsOpen {z : EuclideanSpace ℝ (Fin (d + 2)) | a < z i0} :=
    isOpen_lt continuous_const
      (EuclideanSpace.proj i0 : EuclideanSpace ℝ (Fin (d + 2)) →L[ℝ] ℝ).continuous
  have hopen_gtl : IsOpen {z : EuclideanSpace ℝ (Fin (d + 2)) | 0 < z il} :=
    isOpen_lt continuous_const
      (EuclideanSpace.proj il : EuclideanSpace ℝ (Fin (d + 2)) →L[ℝ] ℝ).continuous
  have hopen_ltl : IsOpen {z : EuclideanSpace ℝ (Fin (d + 2)) | z il < 0} :=
    isOpen_lt (EuclideanSpace.proj il : EuclideanSpace ℝ (Fin (d + 2)) →L[ℝ] ℝ).continuous
      continuous_const
  have hfd : ∀ y ∈ U, HasFDerivAt (cornerReflect a v) (Dcor y) y := by
    intro y hyU
    rcases lt_trichotomy (y i0) a with h0lt | h0eq | h0gt <;>
      rcases lt_trichotomy (0 : ℝ) (y il) with hlgt | hleq | hllt
    · -- `y i0 < a, 0 < y il`: branch `f1`
      have hev : cornerReflect a v =ᶠ[𝓝 y] f1 := by
        filter_upwards [(hopen_lt0.inter hopen_gtl).mem_nhds ⟨h0lt, hlgt⟩] with z ⟨hz0, hzl⟩
        rw [hcor_eq]; simp [(show z i0 < a from hz0).le, (show 0 < z il from hzl).le]
      have hD : Dcor y = D1 y := by simp [Dcor, h0lt.le, hlgt.le]
      rw [hD]; exact (hfd_f1 y hyU h0lt.le hlgt.le).congr_of_eventuallyEq hev
    · -- `y i0 < a, y il = 0`: branches `f1, f2`
      have hD : Dcor y = D1 y := by simp [Dcor, h0lt.le, hleq.le]
      have hD2 : D2 y = D1 y := by
        dsimp only [D2, D1, Ll, Rl]
        rw [← reflectCoordAt_zero, reflectCoordAt_eq_self hleq.symm]
        refine fderiv_comp_reflectCoordLinear_of_single_eq_zero ?_
        rw [← inner_gradient_left, EuclideanSpace.inner_single_right, one_mul]
        exact hv_neu y hyU h0lt.le hleq.symm
      rw [hD]
      refine hasFDerivAt_of_two_branches
        (by rw [hcor_eq]; simp [h0lt.le, hleq.le])
        (by rw [hcor_eq]; simp [h0lt.le, hleq.le, f1, f2, Rl, ← reflectCoordAt_zero,
          reflectCoordAt_eq_self hleq.symm])
        ?_ (hfd_f1 y hyU h0lt.le hleq.le) (hD2 ▸ hfd_f2 y hyU h0lt.le hleq.ge)
      filter_upwards [hopen_lt0.mem_nhds h0lt] with z hz0
      rw [hcor_eq]; by_cases hzl : 0 ≤ z il <;> simp [(show z i0 < a from hz0).le, hzl]
    · -- `y i0 < a, y il < 0`: branch `f2`
      have hev : cornerReflect a v =ᶠ[𝓝 y] f2 := by
        filter_upwards [(hopen_lt0.inter hopen_ltl).mem_nhds ⟨h0lt, hllt⟩] with z ⟨hz0, hzl⟩
        rw [hcor_eq]; simp [(show z i0 < a from hz0).le, not_le.2 (show z il < 0 from hzl)]
      have hD : Dcor y = D2 y := by simp [Dcor, h0lt.le, not_le.2 hllt]
      rw [hD]; exact (hfd_f2 y hyU h0lt.le hllt.le).congr_of_eventuallyEq hev
    · -- `y i0 = a, 0 < y il`: branches `f1, f3`
      have hD : Dcor y = D1 y := by simp [Dcor, h0eq.le, hlgt.le]
      have hD3 : D3 y = D1 y := by
        dsimp only [D3, D1, L0, R0]
        rw [reflectCoordAt_eq_self h0eq]
        exact neg_fderiv_comp_reflectCoordLinear_of_zero_on_hyperplane
          (hU.inter hopen_gtl) ⟨hyU, hlgt⟩ h0eq
          ((hv_cd y hyU h0eq.le hlgt.le).differentiableAt one_ne_zero)
          (fun z ⟨hzU, hzl⟩ hz0 ↦ hv_dir z hzU hz0 (show 0 < z il from hzl).le)
      rw [hD]
      refine hasFDerivAt_of_two_branches
        (by rw [hcor_eq]; simp [h0eq.le, hlgt.le])
        (by rw [hcor_eq]; simp [h0eq.le, hlgt.le, f1, f3, R0, reflectCoordAt_eq_self h0eq,
          hv_dir y hyU h0eq hlgt.le])
        ?_ (hfd_f1 y hyU h0eq.le hlgt.le) (hD3 ▸ hfd_f3 y hyU h0eq.ge hlgt.le)
      filter_upwards [hopen_gtl.mem_nhds hlgt] with z hzl
      rw [hcor_eq]; by_cases hz0 : z i0 ≤ a <;> simp [hz0, (show 0 < z il from hzl).le]
    · -- `y i0 = a, y il = 0`: all 4 branches coincide!
      have hD : Dcor y = D1 y := by simp [Dcor, h0eq.le, hleq.le]
      obtain ⟨hD2, hD3, hD4⟩ := hcorner_L y hyU h0eq hleq.symm
      have hR0y : R0 y = y := reflectCoordAt_eq_self h0eq
      have hRly : Rl y = y := by
        dsimp only [Rl]; rw [← reflectCoordAt_zero]; exact reflectCoordAt_eq_self hleq.symm
      have hvy0 : v y = 0 := hv_dir y hyU h0eq hleq.le
      rw [hD]
      refine hasFDerivAt_of_four_branches
        (by rw [hcor_eq]; simp [h0eq.le, hleq.le])
        (by rw [hcor_eq]; simp [h0eq.le, hleq.le, f1, f2, hRly])
        (by rw [hcor_eq]; simp [h0eq.le, hleq.le, f1, f3, hR0y, hvy0])
        (by rw [hcor_eq]; simp [h0eq.le, hleq.le, f1, f4, hR0y, hRly, hvy0])
        (.of_forall fun z ↦ by
          rw [hcor_eq]
          by_cases hz0 : z i0 ≤ a <;> by_cases hzl : 0 ≤ z il <;> simp [hz0, hzl])
        (hfd_f1 y hyU h0eq.le hleq.le) (hD2 ▸ hfd_f2 y hyU h0eq.le hleq.ge)
        (hD3 ▸ hfd_f3 y hyU h0eq.ge hleq.le) (hD4 ▸ hfd_f4 y hyU h0eq.ge hleq.ge)
    · -- `y i0 = a, y il < 0`: branches `f2, f4`
      have hD : Dcor y = D2 y := by simp [Dcor, h0eq.le, not_le.2 hllt]
      have hRlyU : Rl y ∈ U := hU_last y hyU
      have hRly0 : (Rl y) i0 = a := by rw [reflectCoordLinear_apply_of_ne hne]; exact h0eq
      have hRlyl : 0 < (Rl y) il := by simp [Rl, hllt]
      have hsym_Rly : (-(fderiv ℝ v (Rl y))).comp L0 = fderiv ℝ v (Rl y) :=
        neg_fderiv_comp_reflectCoordLinear_of_zero_on_hyperplane
          (hU.inter hopen_gtl) ⟨hRlyU, hRlyl⟩ hRly0
          ((hv_cd _ hRlyU hRly0.le hRlyl.le).differentiableAt one_ne_zero)
          (fun z ⟨hzU, hzl⟩ hz0 ↦ hv_dir z hzU hz0 (show 0 < z il from hzl).le)
      have hD4 : D4 y = D2 y := by
        dsimp only [D4, D2, R0]
        rw [reflectCoordAt_eq_self h0eq]
        ext w
        have hcomm : Ll (L0 w) = L0 (Ll w) := reflectCoordLinear_comm il i0 w
        simp only [ContinuousLinearMap.comp_apply, neg_apply, hcomm]
        exact congrArg (fun M ↦ M (Ll w)) hsym_Rly
      rw [hD]
      refine hasFDerivAt_of_two_branches
        (by rw [hcor_eq]; simp [h0eq.le, not_le.2 hllt])
        (by rw [hcor_eq]; simp [h0eq.le, not_le.2 hllt, f2, f4, R0,
          reflectCoordAt_eq_self h0eq, hv_dir _ hRlyU hRly0 hRlyl.le])
        ?_ (hfd_f2 y hyU h0eq.le hllt.le) (hD4 ▸ hfd_f4 y hyU h0eq.ge hllt.le)
      filter_upwards [hopen_ltl.mem_nhds hllt] with z hzl
      rw [hcor_eq]; by_cases hz0 : z i0 ≤ a <;> simp [hz0, not_le.2 (show z il < 0 from hzl)]
    · -- `a < y i0, 0 < y il`: branch `f3`
      have hev : cornerReflect a v =ᶠ[𝓝 y] f3 := by
        filter_upwards [(hopen_gt0.inter hopen_gtl).mem_nhds ⟨h0gt, hlgt⟩] with z ⟨hz0, hzl⟩
        rw [hcor_eq]; simp [not_le.2 (show a < z i0 from hz0), (show 0 < z il from hzl).le]
      have hD : Dcor y = D3 y := by simp [Dcor, not_le.2 h0gt, hlgt.le]
      rw [hD]; exact (hfd_f3 y hyU h0gt.le hlgt.le).congr_of_eventuallyEq hev
    · -- `a < y i0, y il = 0`: branches `f3, f4`
      have hD : Dcor y = D3 y := by simp [Dcor, not_le.2 h0gt, hleq.le]
      have hR0yU : R0 y ∈ U := hU_zero y hyU
      have hR0y0 : (R0 y) i0 ≤ a := by dsimp only [R0]; rw [reflectCoordAt_apply_self]; linarith
      have hR0yl : (R0 y) il = 0 := by rw [reflectCoordAt_apply_of_ne hne.symm]; exact hleq.symm
      have hRl_R0y : Rl (R0 y) = R0 y := by
        dsimp only [Rl]; rw [← reflectCoordAt_zero]; exact reflectCoordAt_eq_self hR0yl
      have hL0_il : fderiv ℝ v (R0 y) (EuclideanSpace.single il 1) = 0 := by
        rw [← inner_gradient_left, EuclideanSpace.inner_single_right, one_mul]
        exact hv_neu _ hR0yU hR0y0 hR0yl
      have hD4 : D4 y = D3 y := by
        dsimp only [D4, D3]
        rw [hRl_R0y]
        ext w
        simp only [ContinuousLinearMap.comp_apply, neg_apply]
        congr 1
        exact congrArg (fun M ↦ M (L0 w))
          (fderiv_comp_reflectCoordLinear_of_single_eq_zero hL0_il)
      rw [hD]
      refine hasFDerivAt_of_two_branches
        (by rw [hcor_eq]; simp [not_le.2 h0gt, hleq.le])
        (by rw [hcor_eq]; simp [not_le.2 h0gt, hleq.le, f3, f4, hRl_R0y])
        ?_ (hfd_f3 y hyU h0gt.le hleq.le) (hD4 ▸ hfd_f4 y hyU h0gt.le hleq.ge)
      filter_upwards [hopen_gt0.mem_nhds h0gt] with z hz0
      rw [hcor_eq]; by_cases hzl : 0 ≤ z il <;> simp [not_le.2 (show a < z i0 from hz0), hzl]
    · -- `a < y i0, y il < 0`: branch `f4`
      have hev : cornerReflect a v =ᶠ[𝓝 y] f4 := by
        filter_upwards [(hopen_gt0.inter hopen_ltl).mem_nhds ⟨h0gt, hllt⟩] with z ⟨hz0, hzl⟩
        rw [hcor_eq]; simp [not_le.2 (show a < z i0 from hz0), not_le.2 (show z il < 0 from hzl)]
      have hD : Dcor y = D4 y := by simp [Dcor, not_le.2 h0gt, not_le.2 hllt]
      rw [hD]; exact (hfd_f4 y hyU h0gt.le hllt.le).congr_of_eventuallyEq hev
  -- Continuity of `fderiv ℝ (cornerReflect a v) = Dcor` on `U`.
  have hcont_D1 : ∀ y ∈ U, y i0 ≤ a → 0 ≤ y il → ContinuousAt D1 y := fun y hyU h0 hl ↦
    (hv_cd y hyU h0 hl).continuousAt_fderiv one_ne_zero
  have hcont_D2 : ∀ y ∈ U, y i0 ≤ a → y il ≤ 0 → ContinuousAt D2 y := fun y hyU h0 hl ↦ by
    have hRl0 : (Rl y) i0 ≤ a := by rwa [reflectCoordLinear_apply_of_ne hne]
    have hRll : 0 ≤ (Rl y) il := by simp [Rl, hl]
    exact (((ContinuousLinearMap.compL ℝ _ _ ℝ).flip Ll).continuous.continuousAt).comp
      (((hv_cd _ (hU_last y hyU) hRl0 hRll).continuousAt_fderiv one_ne_zero).comp
        (reflectCoordLinear il).continuous.continuousAt)
  have hcont_D3 : ∀ y ∈ U, a ≤ y i0 → 0 ≤ y il → ContinuousAt D3 y := fun y hyU h0 hl ↦ by
    have hR00 : (R0 y) i0 ≤ a := by dsimp only [R0]; rw [reflectCoordAt_apply_self]; linarith
    have hR0l : 0 ≤ (R0 y) il := by rwa [reflectCoordAt_apply_of_ne hne.symm]
    exact ((((ContinuousLinearMap.compL ℝ _ _ ℝ).flip L0).continuous.comp
      continuous_neg).continuousAt).comp
      (((hv_cd _ (hU_zero y hyU) hR00 hR0l).continuousAt_fderiv one_ne_zero).comp
        (contDiff_reflectCoordAt i0 a).continuous.continuousAt)
  have hcont_D4 : ∀ y ∈ U, a ≤ y i0 → y il ≤ 0 → ContinuousAt D4 y := fun y hyU h0 hl ↦ by
    have hR00 : (R0 y) i0 ≤ a := by dsimp only [R0]; rw [reflectCoordAt_apply_self]; linarith
    have hR0l : (R0 y) il ≤ 0 := by rwa [reflectCoordAt_apply_of_ne hne.symm]
    have h40 : (Rl (R0 y)) i0 ≤ a := by rwa [reflectCoordLinear_apply_of_ne hne]
    have h4l : 0 ≤ (Rl (R0 y)) il := by simp [Rl, hR0l]
    exact ((((ContinuousLinearMap.compL ℝ _ _ ℝ).flip (Ll.comp L0)).continuous.comp
      continuous_neg).continuousAt).comp
      ((((hv_cd _ (hU_last _ (hU_zero y hyU)) h40 h4l).continuousAt_fderiv one_ne_zero).comp
        (reflectCoordLinear il).continuous.continuousAt).comp
        (contDiff_reflectCoordAt i0 a).continuous.continuousAt)
  have hcont : ContinuousOn (fderiv ℝ (cornerReflect a v)) U := by
    intro y hyU
    refine ContinuousAt.continuousWithinAt ?_
    have hevD : fderiv ℝ (cornerReflect a v) =ᶠ[𝓝 y] Dcor := by
      filter_upwards [hU.mem_nhds hyU] with z hzU
      exact (hfd z hzU).fderiv
    refine ContinuousAt.congr ?_ hevD.symm
    rcases lt_trichotomy (y i0) a with h0lt | h0eq | h0gt <;>
      rcases lt_trichotomy (0 : ℝ) (y il) with hlgt | hleq | hllt
    · exact (hcont_D1 y hyU h0lt.le hlgt.le).congr (by
        filter_upwards [(hopen_lt0.inter hopen_gtl).mem_nhds ⟨h0lt, hlgt⟩] with z ⟨hz0, hzl⟩
        simp [Dcor, (show z i0 < a from hz0).le, (show 0 < z il from hzl).le])
    · have hD2 : D2 y = D1 y := by
        dsimp only [D2, D1, Ll, Rl]
        rw [← reflectCoordAt_zero, reflectCoordAt_eq_self hleq.symm]
        refine fderiv_comp_reflectCoordLinear_of_single_eq_zero ?_
        rw [← inner_gradient_left, EuclideanSpace.inner_single_right, one_mul]
        exact hv_neu y hyU h0lt.le hleq.symm
      refine continuousAt_of_two_branches
        (by simp [Dcor, h0lt.le, hleq.le]) (by simp [Dcor, h0lt.le, hleq.le, hD2]) ?_
        (hcont_D1 y hyU h0lt.le hleq.le) (hcont_D2 y hyU h0lt.le hleq.ge)
      filter_upwards [hopen_lt0.mem_nhds h0lt] with z hz0
      by_cases hzl : 0 ≤ z il <;> simp [Dcor, (show z i0 < a from hz0).le, hzl]
    · exact (hcont_D2 y hyU h0lt.le hllt.le).congr (by
        filter_upwards [(hopen_lt0.inter hopen_ltl).mem_nhds ⟨h0lt, hllt⟩] with z ⟨hz0, hzl⟩
        simp [Dcor, (show z i0 < a from hz0).le, not_le.2 (show z il < 0 from hzl)])
    · have hD3 : D3 y = D1 y := by
        dsimp only [D3, D1, L0, R0]
        rw [reflectCoordAt_eq_self h0eq]
        exact neg_fderiv_comp_reflectCoordLinear_of_zero_on_hyperplane
          (hU.inter hopen_gtl) ⟨hyU, hlgt⟩ h0eq
          ((hv_cd y hyU h0eq.le hlgt.le).differentiableAt one_ne_zero)
          (fun z ⟨hzU, hzl⟩ hz0 ↦ hv_dir z hzU hz0 (show 0 < z il from hzl).le)
      refine continuousAt_of_two_branches
        (by simp [Dcor, h0eq.le, hlgt.le]) (by simp [Dcor, h0eq.le, hlgt.le, hD3]) ?_
        (hcont_D1 y hyU h0eq.le hlgt.le) (hcont_D3 y hyU h0eq.ge hlgt.le)
      filter_upwards [hopen_gtl.mem_nhds hlgt] with z hzl
      by_cases hz0 : z i0 ≤ a <;> simp [Dcor, hz0, (show 0 < z il from hzl).le]
    · obtain ⟨hD2, hD3, hD4⟩ := hcorner_L y hyU h0eq hleq.symm
      refine continuousAt_of_four_branches
        (by simp [Dcor, h0eq.le, hleq.le]) (by simp [Dcor, h0eq.le, hleq.le, hD2])
        (by simp [Dcor, h0eq.le, hleq.le, hD3]) (by simp [Dcor, h0eq.le, hleq.le, hD4])
        (.of_forall fun z ↦ by
          by_cases hz0 : z i0 ≤ a <;> by_cases hzl : 0 ≤ z il <;> simp [Dcor, hz0, hzl])
        (hcont_D1 y hyU h0eq.le hleq.le) (hcont_D2 y hyU h0eq.le hleq.ge)
        (hcont_D3 y hyU h0eq.ge hleq.le) (hcont_D4 y hyU h0eq.ge hleq.ge)
    · have hRlyU : Rl y ∈ U := hU_last y hyU
      have hRly0 : (Rl y) i0 = a := by rw [reflectCoordLinear_apply_of_ne hne]; exact h0eq
      have hRlyl : 0 < (Rl y) il := by simp [Rl, hllt]
      have hsym_Rly : (-(fderiv ℝ v (Rl y))).comp L0 = fderiv ℝ v (Rl y) :=
        neg_fderiv_comp_reflectCoordLinear_of_zero_on_hyperplane
          (hU.inter hopen_gtl) ⟨hRlyU, hRlyl⟩ hRly0
          ((hv_cd _ hRlyU hRly0.le hRlyl.le).differentiableAt one_ne_zero)
          (fun z ⟨hzU, hzl⟩ hz0 ↦ hv_dir z hzU hz0 (show 0 < z il from hzl).le)
      have hD4 : D4 y = D2 y := by
        dsimp only [D4, D2, R0]
        rw [reflectCoordAt_eq_self h0eq]
        ext w
        have hcomm : Ll (L0 w) = L0 (Ll w) := reflectCoordLinear_comm il i0 w
        simp only [ContinuousLinearMap.comp_apply, neg_apply, hcomm]
        exact congrArg (fun M ↦ M (Ll w)) hsym_Rly
      refine continuousAt_of_two_branches
        (by simp [Dcor, h0eq.le, not_le.2 hllt])
        (by simp [Dcor, h0eq.le, not_le.2 hllt, hD4]) ?_
        (hcont_D2 y hyU h0eq.le hllt.le) (hcont_D4 y hyU h0eq.ge hllt.le)
      filter_upwards [hopen_ltl.mem_nhds hllt] with z hzl
      by_cases hz0 : z i0 ≤ a <;> simp [Dcor, hz0, not_le.2 (show z il < 0 from hzl)]
    · exact (hcont_D3 y hyU h0gt.le hlgt.le).congr (by
        filter_upwards [(hopen_gt0.inter hopen_gtl).mem_nhds ⟨h0gt, hlgt⟩] with z ⟨hz0, hzl⟩
        simp [Dcor, not_le.2 (show a < z i0 from hz0), (show 0 < z il from hzl).le])
    · have hR0yU : R0 y ∈ U := hU_zero y hyU
      have hR0y0 : (R0 y) i0 ≤ a := by dsimp only [R0]; rw [reflectCoordAt_apply_self]; linarith
      have hR0yl : (R0 y) il = 0 := by rw [reflectCoordAt_apply_of_ne hne.symm]; exact hleq.symm
      have hRl_R0y : Rl (R0 y) = R0 y := by
        dsimp only [Rl]; rw [← reflectCoordAt_zero]; exact reflectCoordAt_eq_self hR0yl
      have hL0_il : fderiv ℝ v (R0 y) (EuclideanSpace.single il 1) = 0 := by
        rw [← inner_gradient_left, EuclideanSpace.inner_single_right, one_mul]
        exact hv_neu _ hR0yU hR0y0 hR0yl
      have hD4 : D4 y = D3 y := by
        dsimp only [D4, D3]; rw [hRl_R0y]
        ext w
        simp only [ContinuousLinearMap.comp_apply, neg_apply]
        congr 1
        exact congrArg (fun M ↦ M (L0 w))
          (fderiv_comp_reflectCoordLinear_of_single_eq_zero hL0_il)
      refine continuousAt_of_two_branches
        (by simp [Dcor, not_le.2 h0gt, hleq.le])
        (by simp [Dcor, not_le.2 h0gt, hleq.le, hD4]) ?_
        (hcont_D3 y hyU h0gt.le hleq.le) (hcont_D4 y hyU h0gt.le hleq.ge)
      filter_upwards [hopen_gt0.mem_nhds h0gt] with z hz0
      by_cases hzl : 0 ≤ z il <;> simp [Dcor, not_le.2 (show a < z i0 from hz0), hzl]
    · exact (hcont_D4 y hyU h0gt.le hllt.le).congr (by
        filter_upwards [(hopen_gt0.inter hopen_ltl).mem_nhds ⟨h0gt, hllt⟩] with z ⟨hz0, hzl⟩
        simp [Dcor, not_le.2 (show a < z i0 from hz0), not_le.2 (show z il < 0 from hzl)])
  -- Extract the four quadrant gradient identities.
  refine ⟨(contDiffOn_succ_iff_fderiv_of_isOpen (n := 0) hU).2
    ⟨fun y hyU ↦ (hfd y hyU).differentiableAt.differentiableWithinAt, by simp,
      by simpa only [contDiffOn_zero] using hcont⟩, ?_, ?_, ?_, ?_⟩
  · intro y hyU h0 hl
    have h := (hfd y hyU).fderiv
    simp only [Dcor, i0, il, h0, hl, ↓reduceIte] at h
    simp only [gradient, h, D1]
  · intro y hyU h0 hl
    have h := (hfd y hyU).fderiv
    simp only [Dcor, i0, il, h0, not_le.2 hl, ↓reduceIte] at h
    refine ext_inner_right ℝ fun w ↦ ?_
    rw [gradient, InnerProductSpace.toDual_symm_apply, h]
    simp only [D2, Ll, Rl, il, ContinuousLinearMap.comp_apply,
      reflectCoordLinear_toCLM_apply, ← inner_gradient_left]
    rw [real_inner_comm, inner_reflectCoordLinear_left, real_inner_comm]
  · intro y hyU h0 hl
    have h := (hfd y hyU).fderiv
    simp only [Dcor, i0, il, not_le.2 h0, hl, ↓reduceIte] at h
    refine ext_inner_right ℝ fun w ↦ ?_
    rw [gradient, InnerProductSpace.toDual_symm_apply, h]
    simp only [D3, L0, R0, i0, ContinuousLinearMap.comp_apply, neg_apply,
      reflectCoordLinear_toCLM_apply, ← inner_gradient_left, inner_neg_left]
    rw [real_inner_comm, inner_reflectCoordLinear_left, real_inner_comm]
  · intro y hyU h0 hl
    have h := (hfd y hyU).fderiv
    simp only [Dcor, i0, il, not_le.2 h0, not_le.2 hl, ↓reduceIte] at h
    refine ext_inner_right ℝ fun w ↦ ?_
    rw [gradient, InnerProductSpace.toDual_symm_apply, h]
    simp only [D4, L0, Ll, R0, Rl, i0, il, ContinuousLinearMap.comp_apply, neg_apply,
      reflectCoordLinear_toCLM_apply, ← inner_gradient_left, inner_neg_left]
    rw [real_inner_comm, inner_reflectCoordLinear_left, inner_reflectCoordLinear_left,
      real_inner_comm]

end CoordReflectionRegularity

end TauCeti.PDE
