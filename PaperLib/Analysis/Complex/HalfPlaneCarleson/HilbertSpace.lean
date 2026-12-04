module

public import PaperLib.Analysis.Complex.HalfPlaneCarleson.VerticalHardy
public import Mathlib.Analysis.InnerProductSpace.Projection.Submodule

import Mathlib.MeasureTheory.Constructions.Polish.StronglyMeasurable
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

/-!
# Bundled Right Half-Plane Hardy Hilbert Space and Canonical Extension

Packages `Complex.HalfPlaneH2Space` as a closed complex Hilbert subspace of
`Lp ℂ 2 Complex.imagAxisMeasure` isometrically isomorphic to `L²(0, ∞)` via the unilateral Laplace
transform (`Complex.laplaceToHardyEquiv`), develops interior evaluation `eval`, vertical-bound
constructors, bounded holomorphic multiplication `mulBoundedHolomorphic`, and constructs the Borel
measurable canonical extension `canonicalExt` on `ℂ` with Cauchy and Poisson integral
representations.

## Main declarations

- Bundled Hilbert space & constructors:
  `Complex.HalfPlaneH2Space`, `Complex.halfPlaneH2Space_def`,
  `Complex.mem_halfPlaneH2Space_iff`, `Complex.laplaceToHardyEquiv`,
  `Complex.laplaceToHardyEquiv_def`, `Complex.isClosed_halfPlaneH2Space`,
  `Complex.HalfPlaneH2Space.eval`, `Complex.HalfPlaneH2Space.mkOfIsInHalfPlaneHardy`,
  `Complex.HalfPlaneH2Space.mkOfIsInHalfPlaneHardy_def`,
  `Complex.HalfPlaneH2Space.mkOfVerticalBound`, `Complex.HalfPlaneH2Space.mkOfVerticalBound_def`.
- Bounded holomorphic multipliers:
  `Complex.HalfPlaneH2Space.mulBoundedHolomorphic`,
  `Complex.HalfPlaneH2Space.mulBoundedHolomorphic_def`,
  `Complex.HalfPlaneH2Space.norm_mulBoundedHolomorphic_le`,
  `Complex.HalfPlaneH2Space.norm_mulBoundedHolomorphic_apply_le`.
- Canonical measurable extension & integral formulas:
  `Complex.HalfPlaneH2Space.canonicalExt`, `Complex.HalfPlaneH2Space.measurable_canonicalExt`,
  `Complex.HalfPlaneH2Space.canonicalExt_ae_eq_coeLp`,
  `Complex.HalfPlaneH2Space.norm_sq_eq_integral_canonicalExt`,
  `Complex.HalfPlaneH2Space.inner_eq_integral_canonicalExt`,
  `Complex.HalfPlaneH2Space.eval_eq_integral_inv_sub_canonicalExt`,
  `Complex.HalfPlaneH2Space.eval_eq_poisson_integral_canonicalExt`,
  `Complex.HalfPlaneH2Space.canonicalExt_eq_of_continuousOn`.
-/

public section
noncomputable section

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal InnerProductSpace

namespace Complex

section Helpers

private lemma vertical_mem_openRightHalfPlane {x : ℝ} (hx : 0 < x) (ω : ℝ) :
    (x : ℂ) + I * (ω : ℂ) ∈ openRightHalfPlane := by
  rw [mem_openRightHalfPlane_iff]; simp [hx]

private lemma continuous_vertical_slice {F : ℂ → ℂ} (hF : DifferentiableOn ℂ F openRightHalfPlane)
    {x : ℝ} (hx : 0 < x) : Continuous (fun ω : ℝ ↦ F ((x : ℂ) + I * (ω : ℂ))) :=
  hF.continuousOn.comp_continuous (continuous_const.add (continuous_const.mul continuous_ofReal))
    (vertical_mem_openRightHalfPlane hx)

private lemma integral_norm_sq_Lp_eq {α : Type*} {m : MeasurableSpace α} {μ : Measure α}
    (f : Lp ℂ 2 μ) : ∫ a : α, ‖f a‖ ^ 2 ∂μ = ‖f‖ ^ 2 := by
  have h := L2.inner_def (𝕜 := ℂ) f f
  rw [inner_self_eq_norm_sq_to_K, show (fun a : α ↦ ⟪f a, f a⟫_ℂ) =
      fun a : α ↦ ((‖f a‖ ^ 2 : ℝ) : ℂ) by ext a; simp [inner_self_eq_norm_sq_to_K],
    integral_complex_ofReal] at h
  simpa [← Complex.ofReal_pow] using congrArg Complex.re h.symm

private lemma integral_norm_sq_toLp_eq {α : Type*} {m : MeasurableSpace α} {μ : Measure α}
    {f : α → ℂ} (hf : MemLp f 2 μ) : ∫ a : α, ‖f a‖ ^ 2 ∂μ = ‖hf.toLp f‖ ^ 2 := by
  rw [← integral_norm_sq_Lp_eq (hf.toLp f)]
  exact integral_congr_ae (hf.coeFn_toLp.mono fun _ h ↦ by dsimp only; rw [h])


private lemma exists_seq_ae_of_tendsto_integral_sq {f : ℕ → ℝ → ℂ} {g : ℝ → ℂ}
    (hf_mem : ∀ k : ℕ, MemLp (f k) 2 volume) (hg_mem : MemLp g 2 volume)
    (htend : Tendsto (fun k : ℕ ↦ ∫ ω : ℝ, ‖f k ω - g ω‖ ^ 2) atTop (𝓝 0)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ᵐ ω : ℝ, Tendsto (fun k : ℕ ↦ f (φ k) ω) atTop (𝓝 (g ω)) := by
  let F : ℕ → Lp ℂ 2 (volume : Measure ℝ) := fun k ↦ (hf_mem k).toLp (f k)
  let G : Lp ℂ 2 (volume : Measure ℝ) := hg_mem.toLp g
  have hF_tend : Tendsto F atTop (𝓝 G) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hnorm_eq : (fun k : ℕ ↦ ‖F k - G‖) =
        fun k : ℕ ↦ Real.sqrt (∫ ω : ℝ, ‖f k ω - g ω‖ ^ 2) := funext fun k ↦ by
      have hsub_ae : ⇑(F k - G) =ᵐ[volume] fun ω ↦ f k ω - g ω := by
        filter_upwards [Lp.coeFn_sub (F k) G, (hf_mem k).coeFn_toLp, hg_mem.coeFn_toLp]
          with ω h1 h2 h3; rw [h1, Pi.sub_apply, h2, h3]
      rw [← Real.sqrt_sq (norm_nonneg (F k - G)), ← integral_norm_sq_Lp_eq (F k - G)]
      exact congrArg Real.sqrt (integral_congr_ae (hsub_ae.mono fun _ h ↦ by dsimp only; rw [h]))
    rw [hnorm_eq]; simpa using htend.sqrt
  obtain ⟨φ, hφ_mono, hφ_ae⟩ := (tendstoInMeasure_of_tendsto_Lp hF_tend).exists_seq_tendsto_ae
  refine ⟨φ, hφ_mono, ?_⟩
  filter_upwards [hφ_ae, ae_all_iff.mpr fun k ↦ (hf_mem (φ k)).coeFn_toLp,
    hg_mem.coeFn_toLp] with ω hlim hfk hg
  exact (hlim.congr' (Eventually.of_forall fun k ↦ hfk k)).trans (by rw [hg])

end Helpers

/-! ### Bundled Hardy Hilbert Space and Canonical Extension -/

section BundledHardy

/-- The bundled half-plane Hardy Hilbert space `H²(ℂ_+)` as a submodule of
`Lp ℂ 2 imagAxisMeasure`. -/
def HalfPlaneH2Space : Submodule ℂ (Lp ℂ 2 imagAxisMeasure) where
  carrier := {f : Lp ℂ 2 imagAxisMeasure |
    ∃ F : ℂ → ℂ, IsInHalfPlaneHardy F ∧ (f : ℂ → ℂ) =ᵐ[imagAxisMeasure] F}
  zero_mem' := ⟨fun _ ↦ 0, isInHalfPlaneHardy_zero, Lp.coeFn_zero ℂ 2 imagAxisMeasure⟩
  add_mem' := by
    rintro f g ⟨F, hF, hf⟩ ⟨G, hG, hg⟩
    refine ⟨fun s ↦ F s + G s, hF.add hG, ?_⟩
    filter_upwards [Lp.coeFn_add f g, hf, hg] with s h1 h2 h3; rw [h1, Pi.add_apply, h2, h3]
  smul_mem' := by
    rintro c f ⟨F, hF, hf⟩
    refine ⟨fun s ↦ c • F s, hF.smul c, ?_⟩
    filter_upwards [Lp.coeFn_smul c f, hf] with s h1 h2; rw [h1, Pi.smul_apply, h2]

/-- Definitional carrier expansion of `Complex.HalfPlaneH2Space`. -/
theorem halfPlaneH2Space_def :
    (HalfPlaneH2Space : Set (Lp ℂ 2 imagAxisMeasure)) =
      {f : Lp ℂ 2 imagAxisMeasure |
        ∃ F : ℂ → ℂ, IsInHalfPlaneHardy F ∧ (f : ℂ → ℂ) =ᵐ[imagAxisMeasure] F} := by
  rw [HalfPlaneH2Space]; rfl

@[simp]
theorem mem_halfPlaneH2Space_iff {f : Lp ℂ 2 imagAxisMeasure} :
    f ∈ HalfPlaneH2Space ↔
      ∃ F : ℂ → ℂ, IsInHalfPlaneHardy F ∧ (f : ℂ → ℂ) =ᵐ[imagAxisMeasure] F := Iff.rfl

/-- The unitary Laplace-transform isomorphism
`Lp ℂ 2 (volume.restrict (Ioi 0)) ≃ₗᵢ[ℂ] HalfPlaneH2Space`. -/
def laplaceToHardyEquiv : Lp ℂ 2 (volume.restrict (Ioi (0 : ℝ))) ≃ₗᵢ[ℂ] HalfPlaneH2Space :=
  LinearIsometryEquiv.ofSurjective
    { toFun := fun σ ↦
        ⟨(memLp_of_isInHalfPlaneHardy
            (isInHalfPlaneHardy_halfPlaneLaplaceExt (Lp.memLp σ))).toLp
            (halfPlaneLaplaceExt (σ : ℝ → ℂ)),
          mem_halfPlaneH2Space_iff.mpr ⟨halfPlaneLaplaceExt (σ : ℝ → ℂ),
            isInHalfPlaneHardy_halfPlaneLaplaceExt (Lp.memLp σ),
            (memLp_of_isInHalfPlaneHardy
              (isInHalfPlaneHardy_halfPlaneLaplaceExt (Lp.memLp σ))).coeFn_toLp⟩⟩
      map_add' := fun σ μ ↦ by
        have hσ := isInHalfPlaneHardy_halfPlaneLaplaceExt (Lp.memLp σ)
        have hμ := isInHalfPlaneHardy_halfPlaneLaplaceExt (Lp.memLp μ)
        have hsum := isInHalfPlaneHardy_halfPlaneLaplaceExt (Lp.memLp (σ + μ))
        have hae : halfPlaneLaplaceExt (⇑(σ + μ)) =ᵐ[imagAxisMeasure]
            fun s ↦ halfPlaneLaplaceExt (σ : ℝ → ℂ) s + halfPlaneLaplaceExt (μ : ℝ → ℂ) s :=
          isInHalfPlaneHardy_ae_eq_of_eqOn hsum (hσ.add hμ) fun z hz ↦ by
            rw [halfPlaneLaplaceExt_of_mem_openRightHalfPlane _ hz,
              halfPlaneLaplaceExt_of_mem_openRightHalfPlane _ hz,
              halfPlaneLaplaceExt_of_mem_openRightHalfPlane _ hz,
              congrFun (halfPlaneLaplace_congr_ae (Lp.coeFn_add σ μ)) z,
              halfPlaneLaplace_add (Lp.memLp σ) (Lp.memLp μ) hz]
        apply Subtype.ext; ext1; dsimp only; rw [Submodule.coe_add]
        filter_upwards [(memLp_of_isInHalfPlaneHardy hsum).coeFn_toLp,
          Lp.coeFn_add ((memLp_of_isInHalfPlaneHardy hσ).toLp _)
            ((memLp_of_isInHalfPlaneHardy hμ).toLp _),
          (memLp_of_isInHalfPlaneHardy hσ).coeFn_toLp,
          (memLp_of_isInHalfPlaneHardy hμ).coeFn_toLp, hae] with s h1 h2 h3 h4 h5
        rw [h1, h2, Pi.add_apply, h3, h4, h5]
      map_smul' := fun c σ ↦ by
        have hσ := isInHalfPlaneHardy_halfPlaneLaplaceExt (Lp.memLp σ)
        have hsm := isInHalfPlaneHardy_halfPlaneLaplaceExt (Lp.memLp (c • σ))
        have hae : halfPlaneLaplaceExt (⇑(c • σ)) =ᵐ[imagAxisMeasure]
            fun s ↦ c • halfPlaneLaplaceExt (σ : ℝ → ℂ) s :=
          isInHalfPlaneHardy_ae_eq_of_eqOn hsm (hσ.smul c) fun z hz ↦ by
            rw [halfPlaneLaplaceExt_of_mem_openRightHalfPlane _ hz,
              halfPlaneLaplaceExt_of_mem_openRightHalfPlane _ hz,
              congrFun (halfPlaneLaplace_congr_ae (Lp.coeFn_smul c σ)) z,
              halfPlaneLaplace_smul c (σ : ℝ → ℂ) z, smul_eq_mul]
        apply Subtype.ext; ext1; dsimp only; rw [RingHom.id_apply, Submodule.coe_smul]
        filter_upwards [(memLp_of_isInHalfPlaneHardy hsm).coeFn_toLp,
          Lp.coeFn_smul c ((memLp_of_isInHalfPlaneHardy hσ).toLp _),
          (memLp_of_isInHalfPlaneHardy hσ).coeFn_toLp, hae] with s h1 h2 h3 h4
        rw [h1, h2, Pi.smul_apply, h3, h4]
      norm_map' := fun σ ↦ by
        have hσ := isInHalfPlaneHardy_halfPlaneLaplaceExt (Lp.memLp σ)
        have hL : ∫ s, ‖(memLp_of_isInHalfPlaneHardy hσ).toLp
            (halfPlaneLaplaceExt ⇑σ) s‖ ^ 2 ∂imagAxisMeasure =
            ‖(memLp_of_isInHalfPlaneHardy hσ).toLp (halfPlaneLaplaceExt ⇑σ)‖ ^ 2 := by
          have h := L2.inner_def (𝕜 := ℂ)
            ((memLp_of_isInHalfPlaneHardy hσ).toLp (halfPlaneLaplaceExt ⇑σ))
            ((memLp_of_isInHalfPlaneHardy hσ).toLp (halfPlaneLaplaceExt ⇑σ))
          rw [inner_self_eq_norm_sq_to_K, show (fun a : ℂ ↦ ⟪_, _⟫_ℂ) =
              fun a : ℂ ↦ ((‖(memLp_of_isInHalfPlaneHardy hσ).toLp
                (halfPlaneLaplaceExt ⇑σ) a‖ ^ 2 : ℝ) : ℂ) by
              ext a; simp [inner_self_eq_norm_sq_to_K], integral_complex_ofReal] at h
          simpa [← Complex.ofReal_pow] using congrArg Complex.re h.symm
        have hR : ∫ t in Ioi (0 : ℝ), ‖σ t‖ ^ 2 = ‖σ‖ ^ 2 := by
          have h := L2.inner_def (𝕜 := ℂ) σ σ
          rw [inner_self_eq_norm_sq_to_K, show (fun a : ℝ ↦ ⟪σ a, σ a⟫_ℂ) =
              fun a : ℝ ↦ ((‖σ a‖ ^ 2 : ℝ) : ℂ) by ext a; simp [inner_self_eq_norm_sq_to_K],
            integral_complex_ofReal] at h
          simpa [← Complex.ofReal_pow] using congrArg Complex.re h.symm
        have hsq : ‖(⟨(memLp_of_isInHalfPlaneHardy hσ).toLp (halfPlaneLaplaceExt ⇑σ),
            mem_halfPlaneH2Space_iff.mpr ⟨halfPlaneLaplaceExt ⇑σ, hσ,
              (memLp_of_isInHalfPlaneHardy hσ).coeFn_toLp⟩⟩ :
            HalfPlaneH2Space)‖ ^ 2 = ‖σ‖ ^ 2 := by
          change ‖(memLp_of_isInHalfPlaneHardy hσ).toLp (halfPlaneLaplaceExt ⇑σ)‖ ^ 2 = ‖σ‖ ^ 2
          rw [← hL]
          calc ∫ s, ‖((memLp_of_isInHalfPlaneHardy hσ).toLp (halfPlaneLaplaceExt ⇑σ)) s‖ ^ 2
                  ∂imagAxisMeasure
              = ∫ s, ‖halfPlaneLaplaceExt ⇑σ s‖ ^ 2 ∂imagAxisMeasure :=
                integral_congr_ae ((memLp_of_isInHalfPlaneHardy hσ).coeFn_toLp.mono
                  fun _ h ↦ congrArg (fun z : ℂ ↦ ‖z‖ ^ 2) h)
            _ = halfPlaneHardyNormSq (halfPlaneLaplaceExt ⇑σ) := (halfPlaneHardyNormSq_def _).symm
            _ = ∫ t in Ioi (0 : ℝ), ‖σ t‖ ^ 2 :=
                halfPlaneHardyNormSq_halfPlaneLaplaceExt (Lp.memLp σ)
            _ = ‖σ‖ ^ 2 := hR
        exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg σ)).mp hsq }
    fun ⟨f, F, hF, hf⟩ ↦ by
      obtain ⟨σ, hσ, -, -, hbdry, -⟩ := paleyWiener_converse hF
      let σLp : Lp ℂ 2 (volume.restrict (Ioi (0 : ℝ))) := hσ.toLp σ
      refine ⟨σLp, Subtype.ext ?_⟩
      have hσLp := isInHalfPlaneHardy_halfPlaneLaplaceExt (Lp.memLp σLp)
      have hlap_im : halfPlaneLaplaceExt ⇑σLp =ᵐ[imagAxisMeasure] halfPlaneLaplaceExt σ :=
        isInHalfPlaneHardy_ae_eq_of_eqOn hσLp (isInHalfPlaneHardy_halfPlaneLaplaceExt hσ)
          fun z hz ↦ by
            rw [halfPlaneLaplaceExt_of_mem_openRightHalfPlane _ hz,
              halfPlaneLaplaceExt_of_mem_openRightHalfPlane _ hz]
            exact congrFun (halfPlaneLaplace_congr_ae hσ.coeFn_toLp) z
      ext1
      change ((memLp_of_isInHalfPlaneHardy hσLp).toLp
        (halfPlaneLaplaceExt ⇑σLp) : ℂ → ℂ) =ᵐ[imagAxisMeasure] f
      filter_upwards [(memLp_of_isInHalfPlaneHardy hσLp).coeFn_toLp, hlap_im,
        ae_imagAxisMeasure_iff.mpr hbdry, hf] with s h1 h2 h3 h4
      rw [h1, h2, ← h3, ← h4]

/-- Definitional coercion formula for `Complex.laplaceToHardyEquiv`. -/
theorem laplaceToHardyEquiv_def :
    (laplaceToHardyEquiv : Lp ℂ 2 (volume.restrict (Ioi (0 : ℝ))) → HalfPlaneH2Space) =
      fun σ ↦
        ⟨(memLp_of_isInHalfPlaneHardy
            (isInHalfPlaneHardy_halfPlaneLaplaceExt (Lp.memLp σ))).toLp
            (halfPlaneLaplaceExt (σ : ℝ → ℂ)),
          mem_halfPlaneH2Space_iff.mpr ⟨halfPlaneLaplaceExt (σ : ℝ → ℂ),
            isInHalfPlaneHardy_halfPlaneLaplaceExt (Lp.memLp σ),
            (memLp_of_isInHalfPlaneHardy
              (isInHalfPlaneHardy_halfPlaneLaplaceExt (Lp.memLp σ))).coeFn_toLp⟩⟩ := by
  ext σ : 1; rw [laplaceToHardyEquiv]; rfl

/-- `Complex.HalfPlaneH2Space` is a closed subspace of `Lp ℂ 2 imagAxisMeasure`. -/
theorem isClosed_halfPlaneH2Space :
    IsClosed (HalfPlaneH2Space : Set (Lp ℂ 2 imagAxisMeasure)) := by
  let f := HalfPlaneH2Space.subtypeₗᵢ.comp laplaceToHardyEquiv.toLinearIsometry
  have hrange : Set.range f = (HalfPlaneH2Space : Set (Lp ℂ 2 imagAxisMeasure)) := by
    ext x
    exact ⟨fun ⟨σ, hσ⟩ ↦ hσ ▸ (laplaceToHardyEquiv σ).2,
      fun hx ↦ ⟨laplaceToHardyEquiv.symm ⟨x, hx⟩, by simp [f]⟩⟩
  rw [← hrange, ← image_univ]
  exact (_root_.isComplete_image_iff f.isometry.isUniformInducing |>.mpr
    (completeSpace_iff_isComplete_univ.mp inferInstance)).isClosed

/-- `Complex.HalfPlaneH2Space` is a complete complex Hilbert space. -/
instance : CompleteSpace HalfPlaneH2Space :=
  isClosed_halfPlaneH2Space.completeSpace_coe

@[simp]
theorem coe_laplaceToHardyEquiv_ae (σ : Lp ℂ 2 (volume.restrict (Ioi (0 : ℝ)))) :
    ((laplaceToHardyEquiv σ : Lp ℂ 2 imagAxisMeasure) : ℂ → ℂ) =ᵐ[imagAxisMeasure]
      halfPlaneLaplaceExt (σ : ℝ → ℂ) :=
  (memLp_of_isInHalfPlaneHardy (isInHalfPlaneHardy_halfPlaneLaplaceExt (Lp.memLp σ))).coeFn_toLp

namespace HalfPlaneH2Space

/-- Interior holomorphic evaluation of `F : HalfPlaneH2Space` on `ℂ` (defined via the
Laplace transform of `laplaceToHardyEquiv.symm F`). -/
def eval (F : HalfPlaneH2Space) (s : ℂ) : ℂ :=
  halfPlaneLaplace (laplaceToHardyEquiv.symm F : ℝ → ℂ) s

/-- Definitional expansion of `Complex.HalfPlaneH2Space.eval`. -/
theorem eval_def (F : HalfPlaneH2Space) (s : ℂ) :
    eval F s = halfPlaneLaplace (laplaceToHardyEquiv.symm F : ℝ → ℂ) s := by rw [eval]

@[simp]
theorem eval_laplaceToHardyEquiv (σ : Lp ℂ 2 (volume.restrict (Ioi (0 : ℝ)))) (s : ℂ) :
    eval (laplaceToHardyEquiv σ) s = halfPlaneLaplace (σ : ℝ → ℂ) s := by
  rw [eval_def, laplaceToHardyEquiv.symm_apply_apply]

@[simp]
theorem eval_zero (s : ℂ) : eval (0 : HalfPlaneH2Space) s = 0 := by
  rw [eval_def, map_zero]
  exact (congrFun (halfPlaneLaplace_congr_ae (Lp.coeFn_zero ℂ 2 _)) s).trans
    (halfPlaneLaplace_zero s)

@[simp]
theorem eval_neg (F : HalfPlaneH2Space) (s : ℂ) : eval (-F) s = -eval F s := by
  rw [eval_def, map_neg, congrFun (halfPlaneLaplace_congr_ae (Lp.coeFn_neg _)) s,
    halfPlaneLaplace_neg, eval_def]

@[simp]
theorem eval_smul (c : ℂ) (F : HalfPlaneH2Space) (s : ℂ) : eval (c • F) s = c * eval F s := by
  rw [eval_def, map_smul, congrFun (halfPlaneLaplace_congr_ae (Lp.coeFn_smul c _)) s,
    halfPlaneLaplace_smul, eval_def]

@[simp]
theorem eval_add (F G : HalfPlaneH2Space) {s : ℂ} (hs : s ∈ openRightHalfPlane) :
    eval (F + G) s = eval F s + eval G s := by
  rw [eval_def, map_add, congrFun (halfPlaneLaplace_congr_ae (Lp.coeFn_add _ _)) s,
    halfPlaneLaplace_add (Lp.memLp _) (Lp.memLp _) hs, eval_def, eval_def]

@[simp]
theorem eval_sub (F G : HalfPlaneH2Space) {s : ℂ} (hs : s ∈ openRightHalfPlane) :
    eval (F - G) s = eval F s - eval G s := by
  rw [sub_eq_add_neg, eval_add _ _ hs, eval_neg, sub_eq_add_neg]

/-- `eval F` is complex differentiable on `openRightHalfPlane`. -/
theorem differentiableOn_eval (F : HalfPlaneH2Space) :
    DifferentiableOn ℂ (eval F) openRightHalfPlane :=
  differentiableOn_halfPlaneLaplace (Lp.memLp (laplaceToHardyEquiv.symm F))

/-- Every `F : HalfPlaneH2Space` satisfies the uniform vertical-`L²` condition on
`openRightHalfPlane`. -/
theorem hasHalfPlaneVerticalL2Bound_eval (F : HalfPlaneH2Space) :
    HasHalfPlaneVerticalL2Bound (eval F) := by
  refine (isInHalfPlaneHardy_halfPlaneLaplaceExt
    (Lp.memLp (laplaceToHardyEquiv.symm F))).hasHalfPlaneVerticalL2Bound.congr fun z hz ↦ ?_
  rw [halfPlaneLaplaceExt_of_mem_openRightHalfPlane _ hz, eval_def]

/-- **Sharp pointwise evaluation bound** on `HalfPlaneH2Space`:
`‖eval F s‖ ≤ (√(2 * s.re))⁻¹ * ‖F‖` for all `s ∈ openRightHalfPlane`. -/
theorem norm_eval_le (F : HalfPlaneH2Space) {s : ℂ} (hs : s ∈ openRightHalfPlane) :
    ‖eval F s‖ ≤ (Real.sqrt (2 * s.re))⁻¹ * ‖F‖ := by
  have hs0 : 0 < 2 * s.re := by linarith [mem_openRightHalfPlane_iff.mp hs]
  have hle := norm_halfPlaneLaplace_le (Lp.memLp (laplaceToHardyEquiv.symm F)) hs
  rwa [← eval_def, integral_norm_sq_Lp_eq (laplaceToHardyEquiv.symm F), ← Real.sqrt_eq_rpow,
    Real.sqrt_sq (norm_nonneg _), laplaceToHardyEquiv.symm.norm_map, Real.rpow_neg hs0.le,
    ← Real.sqrt_eq_rpow] at hle

/-- Two elements of `HalfPlaneH2Space` agree iff their interior evaluations agree on
`openRightHalfPlane`. -/
theorem ext_eval {F G : HalfPlaneH2Space}
    (h : ∀ s ∈ openRightHalfPlane, eval F s = eval G s) : F = G := by
  apply laplaceToHardyEquiv.symm.injective; ext1
  exact ae_eq_Ioi_of_halfPlaneLaplace_eq (Lp.memLp _) (Lp.memLp _) h

/-- An element of `HalfPlaneH2Space` is zero iff its interior evaluation vanishes on
`openRightHalfPlane`. -/
theorem eq_zero_iff_forall_eval_eq_zero (F : HalfPlaneH2Space) :
    F = 0 ↔ ∀ s ∈ openRightHalfPlane, eval F s = 0 :=
  ⟨fun h s _ ↦ by rw [h, eval_zero], fun h ↦ ext_eval fun s hs ↦ by rw [h s hs, eval_zero]⟩

/-- Construct an element of `HalfPlaneH2Space` from a witness of `IsInHalfPlaneHardy`. -/
def mkOfIsInHalfPlaneHardy {F : ℂ → ℂ} (hF : IsInHalfPlaneHardy F) : HalfPlaneH2Space :=
  ⟨(memLp_of_isInHalfPlaneHardy hF).toLp F,
    ⟨F, hF, (memLp_of_isInHalfPlaneHardy hF).coeFn_toLp⟩⟩

/-- Definitional expansion of `Complex.HalfPlaneH2Space.mkOfIsInHalfPlaneHardy`. -/
theorem mkOfIsInHalfPlaneHardy_def {F : ℂ → ℂ} (hF : IsInHalfPlaneHardy F) :
    mkOfIsInHalfPlaneHardy hF =
      ⟨(memLp_of_isInHalfPlaneHardy hF).toLp F,
        mem_halfPlaneH2Space_iff.mpr ⟨F, hF, (memLp_of_isInHalfPlaneHardy hF).coeFn_toLp⟩⟩ := by
  rw [mkOfIsInHalfPlaneHardy]

/-- Boundary `imagAxisMeasure`-a.e. equality between `mkOfIsInHalfPlaneHardy hF` and `F`. -/
theorem mkOfIsInHalfPlaneHardy_coeLp {F : ℂ → ℂ} (hF : IsInHalfPlaneHardy F) :
    ((mkOfIsInHalfPlaneHardy hF : Lp ℂ 2 imagAxisMeasure) : ℂ → ℂ) =ᵐ[imagAxisMeasure] F :=
  (memLp_of_isInHalfPlaneHardy hF).coeFn_toLp

@[simp]
theorem mkOfIsInHalfPlaneHardy_eval {F : ℂ → ℂ} (hF : IsInHalfPlaneHardy F) {s : ℂ}
    (hs : s ∈ openRightHalfPlane) : eval (mkOfIsInHalfPlaneHardy hF) s = F s := by
  obtain ⟨σ, hσ, hrep, -, hbdry, -⟩ := paleyWiener_converse hF
  have heq : laplaceToHardyEquiv (hσ.toLp σ) = mkOfIsInHalfPlaneHardy hF := by
    apply Subtype.ext; ext1
    have hlap_im : halfPlaneLaplaceExt ⇑(hσ.toLp σ) =ᵐ[imagAxisMeasure] halfPlaneLaplaceExt σ :=
      isInHalfPlaneHardy_ae_eq_of_eqOn
        (isInHalfPlaneHardy_halfPlaneLaplaceExt (Lp.memLp (hσ.toLp σ)))
        (isInHalfPlaneHardy_halfPlaneLaplaceExt hσ) fun z hz ↦ by
          rw [halfPlaneLaplaceExt_of_mem_openRightHalfPlane _ hz,
            halfPlaneLaplaceExt_of_mem_openRightHalfPlane _ hz]
          exact congrFun (halfPlaneLaplace_congr_ae hσ.coeFn_toLp) z
    filter_upwards [coe_laplaceToHardyEquiv_ae (hσ.toLp σ), hlap_im,
      ae_imagAxisMeasure_iff.mpr hbdry, mkOfIsInHalfPlaneHardy_coeLp hF] with z h1 h2 h3 h4
    rw [h1, h2, ← h3, ← h4]
  rw [← heq, eval_laplaceToHardyEquiv,
    congrFun (halfPlaneLaplace_congr_ae hσ.coeFn_toLp) s, ← hrep s hs]

/-- Squared norm identity `‖mkOfIsInHalfPlaneHardy hF‖ ^ 2 = halfPlaneHardyNormSq F`. -/
theorem norm_mkOfIsInHalfPlaneHardy_sq {F : ℂ → ℂ} (hF : IsInHalfPlaneHardy F) :
    ‖mkOfIsInHalfPlaneHardy hF‖ ^ 2 = halfPlaneHardyNormSq F := by
  rw [← Submodule.norm_coe, mkOfIsInHalfPlaneHardy,
    ← integral_norm_sq_toLp_eq (memLp_of_isInHalfPlaneHardy hF), halfPlaneHardyNormSq_def]

/-- Construct an element of `HalfPlaneH2Space` from an intrinsic vertical-`L²` bound
(`HasHalfPlaneVerticalL2Bound`). -/
def mkOfVerticalBound {F₀ : ℂ → ℂ} (hF₀ : HasHalfPlaneVerticalL2Bound F₀) :
    HalfPlaneH2Space :=
  let h := exists_memLp_halfPlaneLaplace_of_vertical_bound
    (hasHalfPlaneVerticalL2Bound_iff.mp hF₀).1
    (hasHalfPlaneVerticalL2Bound_iff.mp hF₀).2.choose_spec.1
    (hasHalfPlaneVerticalL2Bound_iff.mp hF₀).2.choose_spec.2
  laplaceToHardyEquiv (h.choose_spec.1.toLp h.choose)

/-- Definitional expansion of `Complex.HalfPlaneH2Space.mkOfVerticalBound`. -/
theorem mkOfVerticalBound_def {F₀ : ℂ → ℂ} (hF₀ : HasHalfPlaneVerticalL2Bound F₀) :
    mkOfVerticalBound hF₀ =
      let h := exists_memLp_halfPlaneLaplace_of_vertical_bound
        (hasHalfPlaneVerticalL2Bound_iff.mp hF₀).1
        (hasHalfPlaneVerticalL2Bound_iff.mp hF₀).2.choose_spec.1
        (hasHalfPlaneVerticalL2Bound_iff.mp hF₀).2.choose_spec.2
      laplaceToHardyEquiv (h.choose_spec.1.toLp h.choose) := by
  rw [mkOfVerticalBound]

@[simp]
theorem mkOfVerticalBound_eval {F₀ : ℂ → ℂ} (hF₀ : HasHalfPlaneVerticalL2Bound F₀) {s : ℂ}
    (hs : s ∈ openRightHalfPlane) : eval (mkOfVerticalBound hF₀) s = F₀ s := by
  let h := exists_memLp_halfPlaneLaplace_of_vertical_bound
    (hasHalfPlaneVerticalL2Bound_iff.mp hF₀).1
    (hasHalfPlaneVerticalL2Bound_iff.mp hF₀).2.choose_spec.1
    (hasHalfPlaneVerticalL2Bound_iff.mp hF₀).2.choose_spec.2
  change eval (laplaceToHardyEquiv (h.choose_spec.1.toLp h.choose)) s = F₀ s
  rw [eval_laplaceToHardyEquiv, congrFun (halfPlaneLaplace_congr_ae h.choose_spec.1.coeFn_toLp) s,
    ← h.choose_spec.2.1 s hs]

/-- Exact vertical supremum squared-norm identity for `mkOfVerticalBound hF₀`. -/
theorem norm_mkOfVerticalBound_sq {F₀ : ℂ → ℂ} (hF₀ : HasHalfPlaneVerticalL2Bound F₀) :
    ‖mkOfVerticalBound hF₀‖ ^ 2 =
      ⨆ x : Ioi (0 : ℝ), (2 * Real.pi)⁻¹ * ∫ ω : ℝ, ‖F₀ (((x : ℝ) : ℂ) + I * (ω : ℂ))‖ ^ 2 := by
  let h := exists_memLp_halfPlaneLaplace_of_vertical_bound
    (hasHalfPlaneVerticalL2Bound_iff.mp hF₀).1
    (hasHalfPlaneVerticalL2Bound_iff.mp hF₀).2.choose_spec.1
    (hasHalfPlaneVerticalL2Bound_iff.mp hF₀).2.choose_spec.2
  change ‖laplaceToHardyEquiv (h.choose_spec.1.toLp h.choose)‖ ^ 2 = _
  rw [laplaceToHardyEquiv.norm_map, ← integral_norm_sq_toLp_eq h.choose_spec.1]
  exact h.choose_spec.2.2.2.2.2.1

/-- Upper bound `‖mkOfVerticalBound hF₀‖ ^ 2 ≤ M / (2π)` from a uniform vertical `L²` bound `M`. -/
theorem norm_mkOfVerticalBound_sq_le {F₀ : ℂ → ℂ} (hF₀ : HasHalfPlaneVerticalL2Bound F₀)
    {M : ℝ} (hM : ∀ x : ℝ, 0 < x → (∫ ω : ℝ, ‖F₀ ((x : ℂ) + I * (ω : ℂ))‖ ^ 2) ≤ M) :
    ‖mkOfVerticalBound hF₀‖ ^ 2 ≤ M / (2 * Real.pi) := by
  rw [norm_mkOfVerticalBound_sq hF₀]
  refine ciSup_le fun x ↦ ?_
  calc (2 * Real.pi)⁻¹ * ∫ ω : ℝ, ‖F₀ (((x : ℝ) : ℂ) + I * (ω : ℂ))‖ ^ 2
      ≤ (2 * Real.pi)⁻¹ * M := by gcongr; exact hM x.1 x.2
    _ = M / (2 * Real.pi) := by ring

/-- Bounded holomorphic multiplication on `HalfPlaneH2Space`: if `m` is holomorphic on
`openRightHalfPlane` and `‖m s‖ ≤ B`, then `G ↦ m · G` is a bounded `ℂ`-linear operator on
`HalfPlaneH2Space` of norm at most `B`. -/
def mulBoundedHolomorphic {m : ℂ → ℂ} {B : ℝ}
    (hm_diff : DifferentiableOn ℂ m openRightHalfPlane)
    (hm_le : ∀ s ∈ openRightHalfPlane, ‖m s‖ ≤ B) :
    HalfPlaneH2Space →L[ℂ] HalfPlaneH2Space :=
  LinearMap.mkContinuous
    { toFun := fun G ↦ mkOfVerticalBound ((hasHalfPlaneVerticalL2Bound_eval G).mul_of_norm_le
        hm_diff hm_le)
      map_add' := fun G₁ G₂ ↦ ext_eval fun s hs ↦ by
        simp only [mkOfVerticalBound_eval _ hs, eval_add _ _ hs, mul_add]
      map_smul' := fun c G ↦ ext_eval fun s hs ↦ by
        simp only [RingHom.id_apply, mkOfVerticalBound_eval _ hs, eval_smul]; ring }
    B fun G ↦ by
      have hB : 0 ≤ B := (norm_nonneg (m 1)).trans (hm_le 1 (by simp))
      have hsq_le : ‖mkOfVerticalBound
          ((hasHalfPlaneVerticalL2Bound_eval G).mul_of_norm_le hm_diff hm_le)‖ ^ 2 ≤
          (B * ‖G‖) ^ 2 := by
        calc ‖mkOfVerticalBound
              ((hasHalfPlaneVerticalL2Bound_eval G).mul_of_norm_le hm_diff hm_le)‖ ^ 2
            ≤ ((B * ‖G‖) ^ 2 * (2 * Real.pi)) / (2 * Real.pi) := by
              refine norm_mkOfVerticalBound_sq_le _ fun x hx ↦ ?_
              have hG_int := ((hasHalfPlaneVerticalL2Bound_iff.mp
                (hasHalfPlaneVerticalL2Bound_eval G)).2.choose_spec.2 x hx).1
              have hσ_sq : ∫ t in Ioi (0 : ℝ), ‖(laplaceToHardyEquiv.symm G) t‖ ^ 2 = ‖G‖ ^ 2 := by
                have h := L2.inner_def (𝕜 := ℂ) (laplaceToHardyEquiv.symm G)
                  (laplaceToHardyEquiv.symm G)
                rw [inner_self_eq_norm_sq_to_K, show (fun a : ℝ ↦ ⟪_, _⟫_ℂ) =
                    fun a : ℝ ↦ ((‖(laplaceToHardyEquiv.symm G) a‖ ^ 2 : ℝ) : ℂ) by
                    ext a; simp [inner_self_eq_norm_sq_to_K], integral_complex_ofReal,
                  laplaceToHardyEquiv.symm.norm_map] at h
                simpa [← Complex.ofReal_pow] using congrArg Complex.re h.symm
              have hG_le : (2 * Real.pi)⁻¹ * ∫ ω : ℝ, ‖eval G ((x : ℂ) + I * (ω : ℂ))‖ ^ 2 ≤
                  ‖G‖ ^ 2 := by
                have h := integral_norm_halfPlaneLaplace_sq_le
                  (Lp.memLp (laplaceToHardyEquiv.symm G)) hx
                simpa only [eval, hσ_sq] using h
              have hG_bound : ∫ ω : ℝ, ‖eval G ((x : ℂ) + I * (ω : ℂ))‖ ^ 2 ≤
                  2 * Real.pi * ‖G‖ ^ 2 := by
                calc ∫ ω : ℝ, ‖eval G ((x : ℂ) + I * (ω : ℂ))‖ ^ 2
                    = (2 * Real.pi) * ((2 * Real.pi)⁻¹ *
                        ∫ ω : ℝ, ‖eval G ((x : ℂ) + I * (ω : ℂ))‖ ^ 2) := by
                      field_simp [Real.pi_pos.ne']
                  _ ≤ 2 * Real.pi * ‖G‖ ^ 2 := by gcongr
              have hmG_int := ((hasHalfPlaneVerticalL2Bound_iff.mp
                ((hasHalfPlaneVerticalL2Bound_eval G).mul_of_norm_le hm_diff hm_le)).2.choose_spec.2
                x hx).1
              calc ∫ ω : ℝ, ‖m ((x : ℂ) + I * (ω : ℂ)) * eval G ((x : ℂ) + I * (ω : ℂ))‖ ^ 2
                  ≤ ∫ ω : ℝ, B ^ 2 * ‖eval G ((x : ℂ) + I * (ω : ℂ))‖ ^ 2 :=
                    integral_mono hmG_int (hG_int.const_mul (B ^ 2)) fun ω ↦ by
                      rw [norm_mul, mul_pow]
                      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _)
                        (hm_le _ (by rw [mem_openRightHalfPlane_iff]; simp [hx])) 2) (sq_nonneg _)
                _ = B ^ 2 * ∫ ω : ℝ, ‖eval G ((x : ℂ) + I * (ω : ℂ))‖ ^ 2 := integral_const_mul _ _
                _ ≤ B ^ 2 * (2 * Real.pi * ‖G‖ ^ 2) := by gcongr
                _ = (B * ‖G‖) ^ 2 * (2 * Real.pi) := by ring
          _ = (B * ‖G‖) ^ 2 := by field_simp [Real.pi_pos.ne']
      calc ‖mkOfVerticalBound
            ((hasHalfPlaneVerticalL2Bound_eval G).mul_of_norm_le hm_diff hm_le)‖
          = Real.sqrt (‖mkOfVerticalBound
              ((hasHalfPlaneVerticalL2Bound_eval G).mul_of_norm_le hm_diff hm_le)‖ ^ 2) :=
            (Real.sqrt_sq (norm_nonneg _)).symm
        _ ≤ B * ‖G‖ := Real.sqrt_le_iff.mpr ⟨mul_nonneg hB (norm_nonneg G), hsq_le⟩

/-- Definitional coercion formula for `Complex.HalfPlaneH2Space.mulBoundedHolomorphic`. -/
theorem mulBoundedHolomorphic_def {m : ℂ → ℂ} {B : ℝ}
    (hm_diff : DifferentiableOn ℂ m openRightHalfPlane)
    (hm_le : ∀ s ∈ openRightHalfPlane, ‖m s‖ ≤ B) :
    (mulBoundedHolomorphic hm_diff hm_le : HalfPlaneH2Space → HalfPlaneH2Space) =
      fun G ↦ mkOfVerticalBound ((hasHalfPlaneVerticalL2Bound_eval G).mul_of_norm_le
        hm_diff hm_le) := by
  ext G : 1; rw [mulBoundedHolomorphic]; rfl

@[simp]
theorem mulBoundedHolomorphic_eval {m : ℂ → ℂ} {B : ℝ}
    (hm_diff : DifferentiableOn ℂ m openRightHalfPlane)
    (hm_le : ∀ s ∈ openRightHalfPlane, ‖m s‖ ≤ B)
    (G : HalfPlaneH2Space) {s : ℂ} (hs : s ∈ openRightHalfPlane) :
    eval (mulBoundedHolomorphic hm_diff hm_le G) s = m s * eval G s :=
  mkOfVerticalBound_eval ((hasHalfPlaneVerticalL2Bound_eval G).mul_of_norm_le hm_diff hm_le) hs

/-- Operator norm bound `‖mulBoundedHolomorphic hm_diff hm_le‖ ≤ B`. -/
theorem norm_mulBoundedHolomorphic_le {m : ℂ → ℂ} {B : ℝ}
    (hm_diff : DifferentiableOn ℂ m openRightHalfPlane)
    (hm_le : ∀ s ∈ openRightHalfPlane, ‖m s‖ ≤ B) :
    ‖mulBoundedHolomorphic hm_diff hm_le‖ ≤ B := by
  dsimp only [mulBoundedHolomorphic]
  exact LinearMap.mkContinuous_norm_le _ ((norm_nonneg (m 1)).trans (hm_le 1 (by simp))) _

/-- Pointwise norm bound `‖mulBoundedHolomorphic hm_diff hm_le G‖ ≤ B * ‖G‖`. -/
theorem norm_mulBoundedHolomorphic_apply_le {m : ℂ → ℂ} {B : ℝ}
    (hm_diff : DifferentiableOn ℂ m openRightHalfPlane)
    (hm_le : ∀ s ∈ openRightHalfPlane, ‖m s‖ ≤ B) (G : HalfPlaneH2Space) :
    ‖mulBoundedHolomorphic hm_diff hm_le G‖ ≤ B * ‖G‖ :=
  (ContinuousLinearMap.le_opNorm _ G).trans
    (mul_le_mul_of_nonneg_right (norm_mulBoundedHolomorphic_le hm_diff hm_le) (norm_nonneg G))

/-- The canonical Borel measurable extension of `F : HalfPlaneH2Space` to `ℂ`: equal to
`eval F` on `openRightHalfPlane`, the vertical radial limit `lim_{n → ∞} eval F ((n + 1)⁻¹ + s)`
where it exists on `imagAxisSet`, the canonical measurable representative of `(F : Lp ...)` on the
remaining null part of `imagAxisSet`, and `0` outside `closedRightHalfPlane`. -/
def canonicalExt (F : HalfPlaneH2Space) (s : ℂ) : ℂ :=
  let _ := Classical.propDecidable
  if s ∈ openRightHalfPlane then eval F s
  else if s ∈ imagAxisSet then
    if ∃ c : ℂ, Tendsto (fun n : ℕ ↦ eval F (((((n : ℝ) + 1)⁻¹ : ℝ) : ℂ) + s)) atTop (𝓝 c) then
      limUnder atTop (fun n : ℕ ↦ eval F (((((n : ℝ) + 1)⁻¹ : ℝ) : ℂ) + s))
    else
      (Lp.aestronglyMeasurable (F : Lp ℂ 2 imagAxisMeasure)).mk (F : Lp ℂ 2 imagAxisMeasure) s
  else 0

/-- Definitional expansion of `Complex.HalfPlaneH2Space.canonicalExt`. -/
theorem canonicalExt_def (F : HalfPlaneH2Space) (s : ℂ) :
    canonicalExt F s =
      let _ := Classical.propDecidable
      if s ∈ openRightHalfPlane then eval F s
      else if s ∈ imagAxisSet then
        if ∃ c : ℂ, Tendsto (fun n : ℕ ↦ eval F (((((n : ℝ) + 1)⁻¹ : ℝ) : ℂ) + s))
            atTop (𝓝 c) then
          limUnder atTop (fun n : ℕ ↦ eval F (((((n : ℝ) + 1)⁻¹ : ℝ) : ℂ) + s))
        else
          (Lp.aestronglyMeasurable (F : Lp ℂ 2 imagAxisMeasure)).mk
            (F : Lp ℂ 2 imagAxisMeasure) s
      else 0 := by
  rw [canonicalExt]

@[simp]
theorem canonicalExt_of_mem_openRightHalfPlane (F : HalfPlaneH2Space) {s : ℂ}
    (hs : s ∈ openRightHalfPlane) : canonicalExt F s = eval F s := by
  classical simp only [canonicalExt_def, hs, ↓reduceIte]

@[simp]
theorem canonicalExt_of_notMem_closedRightHalfPlane (F : HalfPlaneH2Space) {s : ℂ}
    (hs : s ∉ closedRightHalfPlane) : canonicalExt F s = 0 := by
  classical
  have hs1 : s ∉ openRightHalfPlane := fun h ↦ hs (openRightHalfPlane_subset_closedRightHalfPlane h)
  have hs2 : s ∉ imagAxisSet := fun h ↦ hs (by
    rw [mem_closedRightHalfPlane_iff]; exact (mem_imagAxisSet_iff.mp h).ge)
  simp only [canonicalExt_def, hs1, hs2, ↓reduceIte]

/-- `canonicalExt F` is Borel measurable on `ℂ`. -/
theorem measurable_canonicalExt (F : HalfPlaneH2Space) : Measurable (canonicalExt F) := by
  classical
  let g : ℕ → ℂ → ℂ := fun n s ↦
    if s ∈ imagAxisSet then eval F (((((n : ℝ) + 1)⁻¹ : ℝ) : ℂ) + s) else 0
  have hg_sm : ∀ n : ℕ, StronglyMeasurable (g n) := fun n ↦ by
    have hpiece : g n = imagAxisSet.piecewise
        (fun s ↦ eval F (((((n : ℝ) + 1)⁻¹ : ℝ) : ℂ) + s)) 0 := rfl
    rw [hpiece]
    exact (ContinuousOn.measurable_piecewise ((differentiableOn_eval F).continuousOn.comp
      (Continuous.continuousOn (by fun_prop)) fun s hs ↦ by
        rw [mem_openRightHalfPlane_iff, add_re, Complex.ofReal_re,
          mem_imagAxisSet_iff.mp hs, add_zero]
        positivity)
      continuousOn_const isClosed_imagAxisSet.measurableSet).stronglyMeasurable
  have heq : canonicalExt F = fun s : ℂ ↦
      if s ∈ openRightHalfPlane then (if s ∈ openRightHalfPlane then eval F s else 0)
      else if s ∈ imagAxisSet then
        if s ∈ {s : ℂ | ∃ c : ℂ, Tendsto (fun n : ℕ ↦ g n s) atTop (𝓝 c)} then
          limUnder atTop (fun n : ℕ ↦ g n s)
        else
          (Lp.aestronglyMeasurable (F : Lp ℂ 2 imagAxisMeasure)).mk (F : Lp ℂ 2 imagAxisMeasure) s
      else 0 := by
    ext s
    by_cases hs1 : s ∈ openRightHalfPlane
    · simp only [canonicalExt_def, hs1, ↓reduceIte]
    · by_cases hs2 : s ∈ imagAxisSet
      · simp only [canonicalExt_def, g, hs1, hs2, Set.mem_ofPred_eq, ↓reduceIte]
      · simp only [canonicalExt_def, hs1, hs2, ↓reduceIte]
  rw [heq]
  have hpiece0 : (fun s : ℂ ↦ if s ∈ openRightHalfPlane then eval F s else 0) =
      openRightHalfPlane.piecewise (eval F) 0 := rfl
  have hmeas0 : Measurable (fun s : ℂ ↦ if s ∈ openRightHalfPlane then eval F s else 0) := by
    rw [hpiece0]
    exact ContinuousOn.measurable_piecewise (differentiableOn_eval F).continuousOn
      continuousOn_const isOpen_openRightHalfPlane.measurableSet
  exact Measurable.ite isOpen_openRightHalfPlane.measurableSet hmeas0
    (Measurable.ite isClosed_imagAxisSet.measurableSet
      (Measurable.ite (StronglyMeasurable.measurableSet_exists_tendsto hg_sm)
        (StronglyMeasurable.limUnder hg_sm).measurable
        (Lp.aestronglyMeasurable (F : Lp ℂ 2 imagAxisMeasure)).stronglyMeasurable_mk.measurable)
      measurable_const)

private lemma tendsto_integral_norm_eval_sub_laplace_sq (F : HalfPlaneH2Space) :
    Tendsto (fun η : ℝ ↦ ∫ ω : ℝ, ‖eval F ((η : ℂ) + I * (ω : ℂ)) -
        halfPlaneLaplaceExt (laplaceToHardyEquiv.symm F : ℝ → ℂ) (I * (ω : ℂ))‖ ^ 2)
      (𝓝[>] (0 : ℝ)) (𝓝 0) :=
  (isInHalfPlaneHardy_halfPlaneLaplaceExt
    (Lp.memLp (laplaceToHardyEquiv.symm F))).tendsto_boundary.congr'
    (eventually_nhdsWithin_of_forall fun η (hη : 0 < η) ↦ integral_congr_ae (ae_of_all _ fun ω ↦ by
      rw [halfPlaneLaplaceExt_of_mem_openRightHalfPlane _ (vertical_mem_openRightHalfPlane hη ω),
        ← eval_def]))

private lemma memLp_vertical_eval (F : HalfPlaneH2Space) {x : ℝ} (hx : 0 < x) :
    MemLp (fun ω : ℝ ↦ eval F ((x : ℂ) + I * (ω : ℂ))) 2 volume :=
  (memLp_two_iff_integrable_sq_norm
    (continuous_vertical_slice (differentiableOn_eval F) hx).aestronglyMeasurable).mpr
    ((hasHalfPlaneVerticalL2Bound_iff.mp
      (hasHalfPlaneVerticalL2Bound_eval F)).2.choose_spec.2 x hx).1

/-- `canonicalExt F` agrees almost everywhere on `imagAxisMeasure` with the boundary `L²` element
`(F : Lp ℂ 2 imagAxisMeasure)`. -/
theorem canonicalExt_ae_eq_coeLp (F : HalfPlaneH2Space) :
    canonicalExt F =ᵐ[imagAxisMeasure] (F : Lp ℂ 2 imagAxisMeasure) := by
  classical
  let σ := laplaceToHardyEquiv.symm F
  let F_lap := halfPlaneLaplaceExt (σ : ℝ → ℂ)
  have hσ := isInHalfPlaneHardy_halfPlaneLaplaceExt (Lp.memLp σ)
  let δ : ℕ → ℝ := fun k ↦ ((k : ℝ) + 1)⁻¹
  have hδ_pos : ∀ k : ℕ, 0 < δ k := fun k ↦ inv_pos.mpr (by positivity)
  have hδ_lim : Tendsto δ atTop (𝓝 (0 : ℝ)) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  obtain ⟨φ, hφ_mono, hφ_ae⟩ := exists_seq_ae_of_tendsto_integral_sq
    (fun k ↦ memLp_vertical_eval F (hδ_pos k))
    ((memLp_two_iff_integrable_sq_norm hσ.aestronglyMeasurable_boundary).mpr
      hσ.integrable_sq_boundary)
    ((tendsto_integral_norm_eval_sub_laplace_sq F).comp
      (tendsto_nhdsWithin_iff.mpr ⟨hδ_lim, Eventually.of_forall hδ_pos⟩))
  have hF_lap_eq : (F : Lp ℂ 2 imagAxisMeasure) =ᵐ[imagAxisMeasure] F_lap := by
    simpa [σ] using coe_laplaceToHardyEquiv_ae σ
  rw [ae_imagAxisMeasure_iff]
  filter_upwards [hφ_ae,
    ae_imagAxisMeasure_iff.mp
      (((Lp.aestronglyMeasurable (F : Lp ℂ 2 imagAxisMeasure)).ae_eq_mk.symm).trans hF_lap_eq),
    ae_imagAxisMeasure_iff.mp hF_lap_eq] with ω hlim hmk hcoe
  have h1 : I * (ω : ℂ) ∉ openRightHalfPlane := by rw [mem_openRightHalfPlane_iff]; simp
  have h2 : I * (ω : ℂ) ∈ imagAxisSet := by rw [mem_imagAxisSet_iff]; simp
  simp only [canonicalExt_def, h1, h2, ↓reduceIte]
  split_ifs with hex
  · obtain ⟨c, hc⟩ := hex
    rw [hc.limUnder_eq, hcoe]
    exact tendsto_nhds_unique (hc.comp hφ_mono.tendsto_atTop) hlim
  · rw [hmk, hcoe]

/-- Boundary agreement of `canonicalExt F` along the imaginary axis `ω ↦ I * ω`. -/
theorem canonicalExt_imagAxisParam_ae (F : HalfPlaneH2Space) :
    ∀ᵐ ω : ℝ, canonicalExt F (I * (ω : ℂ)) = (F : Lp ℂ 2 imagAxisMeasure) (I * (ω : ℂ)) :=
  ae_imagAxisMeasure_iff.mp (canonicalExt_ae_eq_coeLp F)

private lemma canonicalExt_imagAxisParam_ae_laplace (F : HalfPlaneH2Space) :
    (fun ω : ℝ ↦ canonicalExt F (I * (ω : ℂ))) =ᵐ[volume]
      fun ω : ℝ ↦ halfPlaneLaplaceExt (laplaceToHardyEquiv.symm F : ℝ → ℂ) (I * (ω : ℂ)) :=
  ae_imagAxisMeasure_iff.mp ((canonicalExt_ae_eq_coeLp F).trans (by
    simpa using coe_laplaceToHardyEquiv_ae (laplaceToHardyEquiv.symm F)))

/-- `L²(ℝ)` boundary convergence of vertical slices `eval F (η + iω) → canonicalExt F (iω)` as
`η → 0⁺`. -/
theorem tendsto_integral_norm_eval_sub_canonicalExt_sq (F : HalfPlaneH2Space) :
    Tendsto (fun η : ℝ ↦ ∫ ω : ℝ,
        ‖eval F ((η : ℂ) + I * (ω : ℂ)) - canonicalExt F (I * (ω : ℂ))‖ ^ 2)
      (𝓝[>] (0 : ℝ)) (𝓝 0) :=
  (tendsto_integral_norm_eval_sub_laplace_sq F).congr'
    (eventually_nhdsWithin_of_forall fun _ _ ↦ integral_congr_ae
      ((canonicalExt_imagAxisParam_ae_laplace F).mono fun _ hω ↦ by
        dsimp only at hω ⊢; rw [← hω]))

/-- Existence of a positive sequence `u k → 0⁺` along which
`eval F (u k + iω) → canonicalExt F (iω)` almost everywhere on `ℝ`. -/
theorem exists_seq_tendsto_eval_canonicalExt_ae (F : HalfPlaneH2Space) :
    ∃ u : ℕ → ℝ, (∀ k : ℕ, 0 < u k) ∧ Tendsto u atTop (𝓝 0) ∧
      ∀ᵐ ω : ℝ, Tendsto (fun k : ℕ ↦ eval F ((u k : ℂ) + I * (ω : ℂ)))
        atTop (𝓝 (canonicalExt F (I * (ω : ℂ)))) := by
  let δ : ℕ → ℝ := fun k ↦ ((k : ℝ) + 1)⁻¹
  have hδ_pos : ∀ k : ℕ, 0 < δ k := fun k ↦ inv_pos.mpr (by positivity)
  have hδ_lim : Tendsto δ atTop (𝓝 (0 : ℝ)) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hF_lap := isInHalfPlaneHardy_halfPlaneLaplaceExt (Lp.memLp (laplaceToHardyEquiv.symm F))
  obtain ⟨φ, hφ_mono, hφ_ae⟩ := exists_seq_ae_of_tendsto_integral_sq
    (fun k ↦ memLp_vertical_eval F (hδ_pos k))
    (((memLp_two_iff_integrable_sq_norm hF_lap.aestronglyMeasurable_boundary).mpr
      hF_lap.integrable_sq_boundary).ae_eq (canonicalExt_imagAxisParam_ae_laplace F).symm)
    ((tendsto_integral_norm_eval_sub_canonicalExt_sq F).comp
      (tendsto_nhdsWithin_iff.mpr ⟨hδ_lim, Eventually.of_forall hδ_pos⟩))
  exact ⟨fun k ↦ δ (φ k), fun k ↦ hδ_pos (φ k), hδ_lim.comp hφ_mono.tendsto_atTop, hφ_ae⟩

/-- `ω ↦ ‖canonicalExt F (iω)‖²` is Lebesgue integrable on `ℝ`. -/
theorem integrable_norm_canonicalExt_sq (F : HalfPlaneH2Space) :
    Integrable (fun ω : ℝ ↦ ‖canonicalExt F (I * (ω : ℂ))‖ ^ 2) volume :=
  (isInHalfPlaneHardy_halfPlaneLaplaceExt
    (Lp.memLp (laplaceToHardyEquiv.symm F))).integrable_sq_boundary.congr
    ((canonicalExt_imagAxisParam_ae_laplace F).symm.mono fun _ hω ↦ by
      dsimp only at hω ⊢; rw [hω])

/-- Exact boundary `L²` norm identity in terms of `canonicalExt`:
`‖F‖² = (2π)⁻¹ ∫_{-∞}^∞ ‖canonicalExt F (iω)‖² dω`. -/
theorem norm_sq_eq_integral_canonicalExt (F : HalfPlaneH2Space) :
    ‖F‖ ^ 2 = (2 * Real.pi)⁻¹ * ∫ ω : ℝ, ‖canonicalExt F (I * (ω : ℂ))‖ ^ 2 := by
  have hint : ∫ a : ℂ, ‖(F : Lp ℂ 2 imagAxisMeasure) a‖ ^ 2 ∂imagAxisMeasure =
      ∫ a : ℂ, ‖canonicalExt F a‖ ^ 2 ∂imagAxisMeasure :=
    integral_congr_ae ((canonicalExt_ae_eq_coeLp F).symm.mono fun _ h ↦ by dsimp only; rw [h])
  rw [← Submodule.norm_coe, ← integral_norm_sq_Lp_eq (F : Lp ℂ 2 imagAxisMeasure), hint,
    integral_imagAxisMeasure_eq, smul_eq_mul]

/-- Exact boundary `L²` inner product identity in terms of `canonicalExt`:
`⟪F, G⟫_ℂ = (2π)⁻¹ ∫_{-∞}^∞ conj(canonicalExt F (iω)) * canonicalExt G (iω) dω`. -/
theorem inner_eq_integral_canonicalExt (F G : HalfPlaneH2Space) :
    ⟪F, G⟫_ℂ = ((2 * Real.pi)⁻¹ : ℝ) *
      ∫ ω : ℝ, star (canonicalExt F (I * (ω : ℂ))) * canonicalExt G (I * (ω : ℂ)) := by
  change ⟪(F : Lp ℂ 2 imagAxisMeasure), (G : Lp ℂ 2 imagAxisMeasure)⟫_ℂ = _
  rw [L2.inner_def]
  have hae : (fun s : ℂ ↦ ⟪(F : Lp ℂ 2 imagAxisMeasure) s, (G : Lp ℂ 2 imagAxisMeasure) s⟫_ℂ)
      =ᵐ[imagAxisMeasure] fun s : ℂ ↦ star (canonicalExt F s) * canonicalExt G s := by
    filter_upwards [canonicalExt_ae_eq_coeLp F, canonicalExt_ae_eq_coeLp G] with s hF hG
    rw [← hF, ← hG, RCLike.inner_apply']; rfl
  rw [integral_congr_ae hae, integral_imagAxisMeasure_eq, Complex.real_smul]

/-- **Cauchy reproducing integral** in terms of `canonicalExt`: for `s ∈ openRightHalfPlane`,
`eval F s = (2π)⁻¹ ∫_{-∞}^∞ (s - iω)⁻¹ canonicalExt F (iω) dω`. -/
theorem eval_eq_integral_inv_sub_canonicalExt (F : HalfPlaneH2Space) {s : ℂ}
    (hs : s ∈ openRightHalfPlane) :
    eval F s = ((2 * Real.pi)⁻¹ : ℝ) *
      ∫ ω : ℝ, (s - I * (ω : ℂ))⁻¹ * canonicalExt F (I * (ω : ℂ)) := by
  let σ := laplaceToHardyEquiv.symm F
  have hcauchy := integral_inv_sub_smul_imagAxisMeasure
    (isInHalfPlaneHardy_halfPlaneLaplaceExt (Lp.memLp σ)) hs
  rw [halfPlaneLaplaceExt_of_mem_openRightHalfPlane _ hs, ← eval_def] at hcauchy
  have h1 : ((F : Lp ℂ 2 imagAxisMeasure) : ℂ → ℂ) =ᵐ[imagAxisMeasure]
      halfPlaneLaplaceExt (σ : ℝ → ℂ) := by simpa [σ] using coe_laplaceToHardyEquiv_ae σ
  have hae : (fun z : ℂ ↦ (s - z)⁻¹ • halfPlaneLaplaceExt (σ : ℝ → ℂ) z) =ᵐ[imagAxisMeasure]
      fun z : ℂ ↦ (s - z)⁻¹ * canonicalExt F z := by
    filter_upwards [h1, (canonicalExt_ae_eq_coeLp F).symm] with z hz1 hz2
    simp only [smul_eq_mul]; rw [← hz1, hz2]
  rw [← hcauchy, integral_congr_ae hae, integral_imagAxisMeasure_eq, Complex.real_smul]

private lemma integrable_inv_sub_mul_canonicalExt (F : HalfPlaneH2Space) {s : ℂ}
    (hs : s ∈ openRightHalfPlane) :
    Integrable (fun ω : ℝ ↦ (s - I * (ω : ℂ))⁻¹ * canonicalExt F (I * (ω : ℂ))) volume :=
  (integrable_imagAxisMeasure_iff.mp (integrable_inv_sub_smul_imagAxisMeasure
    (isInHalfPlaneHardy_halfPlaneLaplaceExt (Lp.memLp (laplaceToHardyEquiv.symm F))) hs)).congr
    ((canonicalExt_imagAxisParam_ae_laplace F).symm.mono fun _ hω ↦ by
      simp only [smul_eq_mul] at *; rw [hω])

private lemma canonicalExt_mulBoundedHolomorphic_ae {m : ℂ → ℂ} {B : ℝ}
    (hm_diff : DifferentiableOn ℂ m openRightHalfPlane)
    (hm_cont : ContinuousOn m closedRightHalfPlane)
    (hm_le : ∀ s ∈ openRightHalfPlane, ‖m s‖ ≤ B) (F : HalfPlaneH2Space) :
    ∀ᵐ ω : ℝ, canonicalExt (mulBoundedHolomorphic hm_diff hm_le F) (I * (ω : ℂ)) =
      m (I * (ω : ℂ)) * canonicalExt F (I * (ω : ℂ)) := by
  let G := mulBoundedHolomorphic hm_diff hm_le F
  obtain ⟨u, hu_pos, hu_lim, hu_ae⟩ := exists_seq_tendsto_eval_canonicalExt_ae F
  have hG_lap := isInHalfPlaneHardy_halfPlaneLaplaceExt (Lp.memLp (laplaceToHardyEquiv.symm G))
  obtain ⟨φ, hφ_mono, hφ_ae⟩ := exists_seq_ae_of_tendsto_integral_sq
    (fun k ↦ memLp_vertical_eval G (hu_pos k))
    (((memLp_two_iff_integrable_sq_norm hG_lap.aestronglyMeasurable_boundary).mpr
      hG_lap.integrable_sq_boundary).ae_eq (canonicalExt_imagAxisParam_ae_laplace G).symm)
    ((tendsto_integral_norm_eval_sub_canonicalExt_sq G).comp
      (tendsto_nhdsWithin_iff.mpr ⟨hu_lim, Eventually.of_forall hu_pos⟩))
  filter_upwards [hu_ae, hφ_ae] with ω hF_lim hG_lim
  have hm_lim : Tendsto (fun k : ℕ ↦ m ((u (φ k) : ℂ) + I * (ω : ℂ))) atTop
      (𝓝 (m (I * (ω : ℂ)))) :=
    (hm_cont (I * (ω : ℂ)) (by rw [mem_closedRightHalfPlane_iff]; simp)).tendsto.comp
      (tendsto_nhdsWithin_iff.mpr ⟨by simpa using (Complex.continuous_ofReal.tendsto 0 |>.comp
        (hu_lim.comp hφ_mono.tendsto_atTop)).add tendsto_const_nhds,
        Eventually.of_forall fun k ↦ by
          rw [mem_closedRightHalfPlane_iff]; simp [(hu_pos (φ k)).le]⟩)
  have hprod_lim : Tendsto (fun k : ℕ ↦ eval G ((u (φ k) : ℂ) + I * (ω : ℂ))) atTop
      (𝓝 (m (I * (ω : ℂ)) * canonicalExt F (I * (ω : ℂ)))) := by
    rw [show (fun k : ℕ ↦ eval G ((u (φ k) : ℂ) + I * (ω : ℂ))) =
        fun k : ℕ ↦ m ((u (φ k) : ℂ) + I * (ω : ℂ)) * eval F ((u (φ k) : ℂ) + I * (ω : ℂ)) from
      funext fun k ↦ mulBoundedHolomorphic_eval hm_diff hm_le F
        (vertical_mem_openRightHalfPlane (hu_pos (φ k)) ω)]
    exact hm_lim.mul (hF_lim.comp hφ_mono.tendsto_atTop)
  exact tendsto_nhds_unique hG_lim hprod_lim

/-- **Poisson integral representation** in terms of `canonicalExt`: for `0 < x` and `y : ℝ`,
`eval F (x + iy) = π⁻¹ ∫_{-∞}^∞ (x / (x² + (y - ω)²)) canonicalExt F (iω) dω`. -/
theorem eval_eq_poisson_integral_canonicalExt (F : HalfPlaneH2Space) {x y : ℝ} (hx : 0 < x) :
    eval F ((x : ℂ) + I * (y : ℂ)) = Real.pi⁻¹ * ∫ ω : ℝ,
      ((x / (x ^ 2 + (y - ω) ^ 2) : ℝ) : ℂ) * canonicalExt F (I * (ω : ℂ)) := by
  let s : ℂ := (x : ℂ) + I * (y : ℂ)
  have hs : s ∈ openRightHalfPlane := vertical_mem_openRightHalfPlane hx y
  let w : ℂ := star s
  have hw_re : w.re = x := by simp [w, s]
  have hw : w ∈ openRightHalfPlane := by rw [mem_openRightHalfPlane_iff, hw_re]; exact hx
  let m : ℂ → ℂ := fun z ↦ (z + w)⁻¹
  have hne : ∀ z ∈ closedRightHalfPlane, z + w ≠ 0 := fun z hz h0 ↦ by
    have hre := congrArg Complex.re h0
    rw [add_re, hw_re, zero_re] at hre; linarith [mem_closedRightHalfPlane_iff.mp hz]
  have hm_diff : DifferentiableOn ℂ m openRightHalfPlane :=
    (differentiableOn_id.add (differentiableOn_const w)).inv fun z hz ↦
      hne z (openRightHalfPlane_subset_closedRightHalfPlane hz)
  have hm_cont : ContinuousOn m closedRightHalfPlane :=
    (continuousOn_id.add continuousOn_const).inv₀ hne
  have hm_le : ∀ z ∈ openRightHalfPlane, ‖m z‖ ≤ x⁻¹ := fun z hz ↦ by
    rw [norm_inv]; refine inv_anti₀ hx ?_
    have hre : x ≤ (z + w).re := by
      rw [add_re, hw_re]; linarith [mem_openRightHalfPlane_iff.mp hz]
    exact hre.trans (Complex.re_le_norm _)
  let G := mulBoundedHolomorphic hm_diff hm_le F
  have hG_eval : eval G w = (2 * w)⁻¹ * eval F w := by
    rw [mulBoundedHolomorphic_eval hm_diff hm_le F hw, show m w = (2 * w)⁻¹ by simp [m, two_mul]]
  have hF_cauchy := eval_eq_integral_inv_sub_canonicalExt F hw
  have hG_cauchy := eval_eq_integral_inv_sub_canonicalExt G hw
  have hw_ne : w ≠ 0 := fun h0 ↦ hx.ne' (by simpa [hw_re] using congrArg Complex.re h0)
  have hG_pf : (fun ω : ℝ ↦ (w - I * (ω : ℂ))⁻¹ * canonicalExt G (I * (ω : ℂ))) =ᵐ[volume]
      fun ω : ℝ ↦ (2 * w)⁻¹ * ((w - I * (ω : ℂ))⁻¹ * canonicalExt F (I * (ω : ℂ))) +
        (2 * w)⁻¹ * ((w + I * (ω : ℂ))⁻¹ * canonicalExt F (I * (ω : ℂ))) := by
    filter_upwards [canonicalExt_mulBoundedHolomorphic_ae hm_diff hm_cont hm_le F] with ω hω
    rw [hω]
    have hm1 : w - I * (ω : ℂ) ≠ 0 := fun h0 ↦
      hx.ne' (by simpa [hw_re] using congrArg Complex.re h0)
    have hp1 : I * (ω : ℂ) + w ≠ 0 := hne _ (by rw [mem_closedRightHalfPlane_iff]; simp)
    have hp2 : w + I * (ω : ℂ) ≠ 0 := by rwa [add_comm] at hp1
    dsimp only [m]; field_simp [hm1, hp1, hp2, hw_ne]; ring
  have hint_plus : Integrable (fun ω : ℝ ↦
      (w + I * (ω : ℂ))⁻¹ * canonicalExt F (I * (ω : ℂ))) volume := by
    have heq : (fun ω : ℝ ↦ (w + I * (ω : ℂ))⁻¹ * canonicalExt F (I * (ω : ℂ))) =ᵐ[volume]
        fun ω : ℝ ↦ (2 * w) * ((w - I * (ω : ℂ))⁻¹ * canonicalExt G (I * (ω : ℂ)) -
          (2 * w)⁻¹ * ((w - I * (ω : ℂ))⁻¹ * canonicalExt F (I * (ω : ℂ)))) := by
      filter_upwards [hG_pf] with ω hω; rw [hω]; field_simp [hw_ne]; ring
    exact (((integrable_inv_sub_mul_canonicalExt G hw).sub
      ((integrable_inv_sub_mul_canonicalExt F hw).const_mul _)).const_mul (2 * w)).congr heq.symm
  have hzero_int : ∫ ω : ℝ, (w + I * (ω : ℂ))⁻¹ * canonicalExt F (I * (ω : ℂ)) = 0 := by
    rw [integral_congr_ae hG_pf,
      integral_add ((integrable_inv_sub_mul_canonicalExt F hw).const_mul _)
        (hint_plus.const_mul _),
      integral_const_mul, integral_const_mul, hG_eval, hF_cauchy] at hG_cauchy
    have hpi_ne : (((2 * Real.pi)⁻¹ : ℝ) : ℂ) ≠ 0 := by
      exact_mod_cast (inv_pos.mpr Real.two_pi_pos).ne'
    have hlin : (2 * w)⁻¹ * ((((2 * Real.pi)⁻¹ : ℝ) : ℂ) *
        ∫ ω : ℝ, (w + I * (ω : ℂ))⁻¹ * canonicalExt F (I * (ω : ℂ))) = 0 := by
      linear_combination -hG_cauchy
    exact (mul_eq_zero.mp ((mul_eq_zero.mp hlin).resolve_left
      (inv_ne_zero (mul_ne_zero two_ne_zero hw_ne)))).resolve_left hpi_ne
  rw [eval_eq_integral_inv_sub_canonicalExt F hs]
  have hadd_zero :
      (∫ ω : ℝ, (s - I * (ω : ℂ))⁻¹ * canonicalExt F (I * (ω : ℂ))) +
        (∫ ω : ℝ, (w + I * (ω : ℂ))⁻¹ * canonicalExt F (I * (ω : ℂ))) =
      ∫ ω : ℝ, ((s - I * (ω : ℂ))⁻¹ + (w + I * (ω : ℂ))⁻¹) * canonicalExt F (I * (ω : ℂ)) := by
    rw [← integral_add (integrable_inv_sub_mul_canonicalExt F hs) hint_plus]
    exact integral_congr_ae (ae_of_all _ fun _ ↦ by ring)
  rw [hzero_int, add_zero] at hadd_zero
  rw [hadd_zero]
  have hker : ∀ ω : ℝ, (s - I * (ω : ℂ))⁻¹ + (w + I * (ω : ℂ))⁻¹ =
      (2 : ℂ) * ((x / (x ^ 2 + (y - ω) ^ 2) : ℝ) : ℂ) := fun ω ↦ by
    have hs1 : s - I * (ω : ℂ) = (x : ℂ) + I * ((y - ω : ℝ) : ℂ) := by
      dsimp only [s]; push_cast; ring
    have hw1 : w + I * (ω : ℂ) = (x : ℂ) - I * ((y - ω : ℝ) : ℂ) := by
      dsimp only [w, s]; simp; ring
    have hs_ne : s - I * (ω : ℂ) ≠ 0 := fun h0 ↦
      hx.ne' (by simpa [hs1] using congrArg Complex.re h0)
    have hw_ne' : w + I * (ω : ℂ) ≠ 0 := fun h0 ↦
      hx.ne' (by simpa [hw1] using congrArg Complex.re h0)
    have hprod : (s - I * (ω : ℂ)) * (w + I * (ω : ℂ)) = ((x ^ 2 + (y - ω) ^ 2 : ℝ) : ℂ) := by
      rw [hs1, hw1]
      calc ((x : ℂ) + I * ((y - ω : ℝ) : ℂ)) * ((x : ℂ) - I * ((y - ω : ℝ) : ℂ))
          = (x : ℂ) ^ 2 - I * I * ((y - ω : ℝ) : ℂ) ^ 2 := by ring
        _ = ((x ^ 2 + (y - ω) ^ 2 : ℝ) : ℂ) := by rw [I_mul_I]; push_cast; ring
    rw [inv_add_inv hs_ne hw_ne', hprod, show (s - I * (ω : ℂ)) + (w + I * (ω : ℂ)) =
      (2 : ℂ) * (x : ℂ) by rw [hs1, hw1]; ring, Complex.ofReal_div]
    ring
  have heq_int : (fun ω : ℝ ↦
      ((s - I * (ω : ℂ))⁻¹ + (w + I * (ω : ℂ))⁻¹) * canonicalExt F (I * (ω : ℂ))) =
      fun ω : ℝ ↦ (2 : ℂ) * (((x / (x ^ 2 + (y - ω) ^ 2) : ℝ) : ℂ) *
        canonicalExt F (I * (ω : ℂ))) := funext fun ω ↦ by rw [hker ω]; ring
  rw [heq_int, integral_const_mul, ← mul_assoc]
  congr 1; exact_mod_cast (by field_simp [Real.pi_pos.ne'] : (2 * Real.pi)⁻¹ * 2 = Real.pi⁻¹)

/-- If `G : ℂ → ℂ` is continuous on `closedRightHalfPlane` and agrees with `eval F` on
`openRightHalfPlane`, then `canonicalExt F = G` everywhere on `closedRightHalfPlane`. -/
theorem canonicalExt_eq_of_continuousOn (F : HalfPlaneH2Space) {G : ℂ → ℂ}
    (hcont : ContinuousOn G closedRightHalfPlane)
    (heval : ∀ s ∈ openRightHalfPlane, eval F s = G s)
    {s : ℂ} (hs : s ∈ closedRightHalfPlane) : canonicalExt F s = G s := by
  classical
  by_cases hs_open : s ∈ openRightHalfPlane
  · rw [canonicalExt_of_mem_openRightHalfPlane F hs_open, heval s hs_open]
  · have hs_im : s ∈ imagAxisSet := by
      rw [mem_imagAxisSet_iff]
      linarith [mem_closedRightHalfPlane_iff.mp hs,
        show ¬ 0 < s.re by simpa [mem_openRightHalfPlane_iff] using hs_open]
    have hseq_eq : (fun n : ℕ ↦ eval F (((((n : ℝ) + 1)⁻¹ : ℝ) : ℂ) + s)) =
        fun n : ℕ ↦ G (((((n : ℝ) + 1)⁻¹ : ℝ) : ℂ) + s) := funext fun n ↦
      heval _ (by
        rw [mem_openRightHalfPlane_iff]; simp only [add_re, ofReal_re]
        rw [mem_imagAxisSet_iff.mp hs_im, add_zero]; positivity)
    have hlim_G : Tendsto (fun n : ℕ ↦ G (((((n : ℝ) + 1)⁻¹ : ℝ) : ℂ) + s)) atTop (𝓝 (G s)) := by
      refine (hcont s hs).tendsto.comp
        (tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall fun n ↦ ?_⟩)
      · have h0 : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝 (0 : ℝ)) :=
          tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
        simpa using (Complex.continuous_ofReal.tendsto 0 |>.comp h0).add tendsto_const_nhds
      · rw [mem_closedRightHalfPlane_iff]; simp only [add_re, ofReal_re]
        rw [mem_imagAxisSet_iff.mp hs_im, add_zero]; positivity
    have hex : ∃ c : ℂ, Tendsto (fun n : ℕ ↦ eval F (((((n : ℝ) + 1)⁻¹ : ℝ) : ℂ) + s))
        atTop (𝓝 c) := ⟨G s, hseq_eq ▸ hlim_G⟩
    simp only [canonicalExt_def, hs_open, hs_im, hex, ↓reduceIte]
    exact (hseq_eq ▸ hlim_G).limUnder_eq

@[simp]
theorem canonicalExt_zero (s : ℂ) : canonicalExt (0 : HalfPlaneH2Space) s = 0 := by
  by_cases hs : s ∈ closedRightHalfPlane
  · exact canonicalExt_eq_of_continuousOn 0 continuousOn_const (fun z _ ↦ eval_zero z) hs
  · exact canonicalExt_of_notMem_closedRightHalfPlane 0 hs

/-- Almost-everywhere additivity of `canonicalExt` on `imagAxisMeasure`. -/
theorem canonicalExt_add_ae (F G : HalfPlaneH2Space) :
    canonicalExt (F + G) =ᵐ[imagAxisMeasure] fun s ↦ canonicalExt F s + canonicalExt G s := by
  filter_upwards [canonicalExt_ae_eq_coeLp (F + G), canonicalExt_ae_eq_coeLp F,
    canonicalExt_ae_eq_coeLp G, Lp.coeFn_add (F : Lp ℂ 2 imagAxisMeasure)
    (G : Lp ℂ 2 imagAxisMeasure)] with s h1 h2 h3 h4
  simp only [Submodule.coe_add] at h1; rw [h1, h4, Pi.add_apply, h2, h3]

/-- Almost-everywhere subtraction identity for `canonicalExt` on `imagAxisMeasure`. -/
theorem canonicalExt_sub_ae (F G : HalfPlaneH2Space) :
    canonicalExt (F - G) =ᵐ[imagAxisMeasure] fun s ↦ canonicalExt F s - canonicalExt G s := by
  filter_upwards [canonicalExt_ae_eq_coeLp (F - G), canonicalExt_ae_eq_coeLp F,
    canonicalExt_ae_eq_coeLp G, Lp.coeFn_sub (F : Lp ℂ 2 imagAxisMeasure)
    (G : Lp ℂ 2 imagAxisMeasure)] with s h1 h2 h3 h4
  simp only [Submodule.coe_sub] at h1; rw [h1, h4, Pi.sub_apply, h2, h3]

/-- Almost-everywhere `ℂ`-scalar homogeneity of `canonicalExt` on `imagAxisMeasure`. -/
theorem canonicalExt_smul_ae (c : ℂ) (F : HalfPlaneH2Space) :
    canonicalExt (c • F) =ᵐ[imagAxisMeasure] fun s ↦ c * canonicalExt F s := by
  filter_upwards [canonicalExt_ae_eq_coeLp (c • F), canonicalExt_ae_eq_coeLp F,
    Lp.coeFn_smul c (F : Lp ℂ 2 imagAxisMeasure)] with s h1 h2 h3
  simp only [Submodule.coe_smul] at h1; rw [h1, h3, Pi.smul_apply, smul_eq_mul, h2]

end HalfPlaneH2Space

end BundledHardy


end Complex

end
