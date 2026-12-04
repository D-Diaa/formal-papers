module

public import PaperLib.Analysis.Complex.HolomorphicForm
public import Mathlib.Geometry.Manifold.Algebra.Structures
public import TauCeti.Geometry.Manifold.Instances.OnePoint.Projectivization

import Mathlib.Analysis.Complex.Liouville
import TauCeti.Geometry.Manifold.ContMDiff.Subtype

/-!
# Local Logarithmic One-Forms, Cauchy Lasso Residues, and Liouville Vanishing

General local analytic infrastructure for logarithmic `1`-forms on two-dimensional complex
manifolds, Cauchy contour-integral residue extraction along polydisc circles and lasso loops,
logarithmic derivative decompositions for holomorphic ratios, and Liouville vanishing of global
holomorphic `1`-forms on the Riemann sphere `OnePoint ℂ` and on `ℙ ℂ (Fin 3 → ℂ) \ F` for
finite `F`.

## Main declarations

* `Complex.polydiscOpens`, `Complex.puncturedPolydiscOpens`,
  `Complex.dlogFirstCoord`, `Complex.dlogFirstCoord_apply`, `Complex.dlogFirstCoord_inChartAt`,
  `Complex.restrictPolydisc`, `Complex.restrictPolydisc_apply`, `Complex.restrictPolydisc_inChartAt`
* `Complex.polydiscCircleLoop`, `Complex.isPiecewiseContMDiffOn_polydiscCircleLoop`,
  `Complex.iteratedIntegralList_polydiscCircleLoop_dlogFirstCoord`,
  `Complex.iteratedIntegralList_polydiscCircleLoop_holomorphic`,
  `Complex.iteratedIntegralList_polydiscCircleLoop_logDecomp`,
  `Complex.eq_of_dlogFirstCoord_add_restrictPolydisc_eq`
* `Complex.exists_piecewiseContMDiffOn_path_of_connected`,
  `Complex.iteratedIntegralList_pushforward_polydiscCircleLoop`,
  `Complex.exists_lasso_loop_eq_two_pi_I_mul`
* `Complex.dlogOfNonvanishing`, `Complex.dlogOfNonvanishing_apply`,
  `Complex.dlogOfNonvanishing_const`, `Complex.dlogOfNonvanishing_mul`,
  `Complex.dlogOfNonvanishing_div`, `Complex.dlogOfNonvanishing_pow`,
  `Complex.dlogOfNonvanishing_pullback`, `Complex.dlogOnPuncturedPlane_pullback_ratio`,
  `Complex.dlogOfNonvanishing_firstCoord_pow_mul`, `Complex.dlog_ratio_polydisc_decomp`
* `Complex.holomorphicOneForm_onePoint_eq_zero`,
  `Complex.holomorphicOneForm_compl_finite_projPlane_eq_zero`
-/

public section

open Filter MeasureTheory Metric Set Topology
open scoped ContDiff Interval Manifold OnePoint LinearAlgebra.Projectivization

noncomputable section

namespace Complex

/-! ### Open-subset chart helpers -/

section OpensChartHelpers

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

private lemma opens_extChartAt_apply_general (U : TopologicalSpace.Opens E) (y₀ z : U) :
    extChartAt 𝓘(ℂ, E) y₀ z = z.1 := rfl

private lemma opens_extChartAt_target_general (U : TopologicalSpace.Opens E) (y₀ : U) :
    (extChartAt 𝓘(ℂ, E) y₀).target = (U : Set E) := by
  ext w; constructor
  · intro hw
    have hmem : ((extChartAt 𝓘(ℂ, E) y₀).symm w).1 ∈ (U : Set E) :=
      ((extChartAt 𝓘(ℂ, E) y₀).symm w).2
    have hval : ((extChartAt 𝓘(ℂ, E) y₀).symm w).1 = w := by
      simpa [extChartAt, TopologicalSpace.Opens.chartAt_eq] using
        (OpenPartialHomeomorph.refl E).subtypeRestr_symm_apply (U := U) ⟨y₀⟩
          (by simpa [extChartAt, TopologicalSpace.Opens.chartAt_eq] using hw)
    rwa [hval] at hmem
  · intro hw
    have hms := (OpenPartialHomeomorph.refl E).map_subtype_source (s := U) ⟨y₀⟩
      (x := ⟨w, hw⟩) (mem_chart_source E w)
    simpa [extChartAt, TopologicalSpace.Opens.chartAt_eq] using hms

private lemma opens_extChartAt_symm_val_general (U : TopologicalSpace.Opens E) (y₀ : U) {w : E}
    (hw : w ∈ (U : Set E)) : ((extChartAt 𝓘(ℂ, E) y₀).symm w).1 = w := by
  have htgt : w ∈ ((OpenPartialHomeomorph.refl E).subtypeRestr (s := U) ⟨y₀⟩).target := by
    have h := (opens_extChartAt_target_general U y₀).symm ▸ hw
    simpa [extChartAt, TopologicalSpace.Opens.chartAt_eq] using h
  simpa [extChartAt, TopologicalSpace.Opens.chartAt_eq] using
    (OpenPartialHomeomorph.refl E).subtypeRestr_symm_apply (U := U) ⟨y₀⟩ htgt

private lemma opens_extChartAt_symm_eq (U : TopologicalSpace.Opens E) (y₀ : U) {w : E}
    (hw : w ∈ (U : Set E)) : (extChartAt 𝓘(ℂ, E) y₀).symm w = ⟨w, hw⟩ :=
  Subtype.ext (opens_extChartAt_symm_val_general U y₀ hw)

private lemma opens_inChartAt_eq_apply (U : TopologicalSpace.Opens E)
    (θ : HolomorphicOneForm E U) (y₀ : U) {w : E} (hw : w ∈ (U : Set E)) (v : E) :
    θ.inChartAt y₀ w v =
      θ (⟨w, hw⟩ : U) ((tangentSpaceCastModel 𝓘(ℂ, E) (⟨w, hw⟩ : U)).symm v) := by
  have htgt : w ∈ (extChartAt 𝓘(ℂ, E) y₀).target :=
    (opens_extChartAt_target_general U y₀).symm ▸ hw
  have hmd : MDifferentiableAt 𝓘(ℂ, E) 𝓘(ℂ, E) (extChartAt 𝓘(ℂ, E) y₀).symm w :=
    ((contMDiffOn_extChartAt_symm y₀).mdifferentiableOn WithTop.top_ne_zero w
      htgt).mdifferentiableAt ((isOpen_extChartAt_target y₀).mem_nhds htgt)
  have heq : (extChartAt 𝓘(ℂ, E) y₀).symm w = ⟨w, hw⟩ := opens_extChartAt_symm_eq U y₀ hw
  have hval : tangentSpaceCastModel 𝓘(ℂ, E) ((extChartAt 𝓘(ℂ, E) y₀).symm w)
      (mfderiv 𝓘(ℂ, E) 𝓘(ℂ, E) (extChartAt 𝓘(ℂ, E) y₀).symm w
        ((tangentSpaceCastModel 𝓘(ℂ, E) w).symm v)) = v := by
    rw [hmd.mfderiv]
    simp only [ContinuousLinearMap.comp_apply, modelWithCornersSelf_coe, range_id,
      fderivWithin_univ]
    have hev : writtenInExtChartAt 𝓘(ℂ, E) 𝓘(ℂ, E) w (extChartAt 𝓘(ℂ, E) y₀).symm =ᶠ[𝓝 w] id :=
      Filter.eventually_of_mem (U.isOpen.mem_nhds hw) fun u hu ↦
        opens_extChartAt_symm_val_general U y₀ hu
    change fderiv ℂ (writtenInExtChartAt 𝓘(ℂ, E) 𝓘(ℂ, E) w (extChartAt 𝓘(ℂ, E) y₀).symm) w v = v
    rw [hev.fderiv_eq, fderiv_id]; rfl
  have hcast : ∀ {a b : U} (_ : a = b) (u : E),
      θ a ((tangentSpaceCastModel 𝓘(ℂ, E) a).symm u) =
        θ b ((tangentSpaceCastModel 𝓘(ℂ, E) b).symm u) := by rintro a _ rfl u; rfl
  change θ ((extChartAt 𝓘(ℂ, E) y₀).symm w)
      (mfderiv 𝓘(ℂ, E) 𝓘(ℂ, E) (extChartAt 𝓘(ℂ, E) y₀).symm w
        ((tangentSpaceCastModel 𝓘(ℂ, E) w).symm v)) = _
  rw [← (tangentSpaceCastModel 𝓘(ℂ, E) ((extChartAt 𝓘(ℂ, E) y₀).symm w)).symm_apply_apply
    (mfderiv 𝓘(ℂ, E) 𝓘(ℂ, E) (extChartAt 𝓘(ℂ, E) y₀).symm w
      ((tangentSpaceCastModel 𝓘(ℂ, E) w).symm v)), hval]
  exact hcast heq v

private lemma opens_mfderiv_inclusion {U V : TopologicalSpace.Opens E} (hUV : (U : Set E) ⊆ V)
    (z : U) (v : TangentSpace 𝓘(ℂ, E) z) :
    mfderiv 𝓘(ℂ, E) 𝓘(ℂ, E) (fun x : U ↦ (⟨x.1, hUV x.2⟩ : V)) z v =
      (tangentSpaceCastModel 𝓘(ℂ, E) (⟨z.1, hUV z.2⟩ : V)).symm
        (tangentSpaceCastModel 𝓘(ℂ, E) z v) := by
  let inc : U → V := fun x ↦ ⟨x.1, hUV x.2⟩
  have hinc : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, E) ω inc :=
    (TauCeti.ContMDiff.subtypeVal_comp_iff V inc).mp
      (contMDiff_subtype_val (I := 𝓘(ℂ, E)) (n := ω) (U := U))
  have hmd : MDifferentiableAt 𝓘(ℂ, E) 𝓘(ℂ, E) inc z := (hinc z).mdifferentiableAt (by simp)
  rw [hmd.mfderiv]
  simp only [ContinuousLinearMap.comp_apply, modelWithCornersSelf_coe, range_id, fderivWithin_univ]
  have hev : writtenInExtChartAt 𝓘(ℂ, E) 𝓘(ℂ, E) z inc =ᶠ[𝓝 z.1] id :=
    Filter.eventually_of_mem (U.isOpen.mem_nhds z.2) fun w hw ↦
      opens_extChartAt_symm_val_general U z hw
  change (tangentSpaceCastModel 𝓘(ℂ, E) (⟨z.1, hUV z.2⟩ : V)).symm
      (fderiv ℂ (writtenInExtChartAt 𝓘(ℂ, E) 𝓘(ℂ, E) z inc) z.1
        (tangentSpaceCastModel 𝓘(ℂ, E) z v)) = _
  rw [hev.fderiv_eq, fderiv_id]; rfl

end OpensChartHelpers

/-! ### 1. Polydisc and punctured polydisc opens on `Fin 2 → ℂ` -/

section PolydiscOpens

/-- The open polydisc `D(0, ε) × D(0, ε)` in `Fin 2 → ℂ`. -/
@[expose] def polydiscOpens (ε : ℝ) : TopologicalSpace.Opens (Fin 2 → ℂ) :=
  ⟨{z : Fin 2 → ℂ | ‖z 0‖ < ε ∧ ‖z 1‖ < ε},
    (isOpen_lt (continuous_norm.comp (continuous_apply 0)) continuous_const).inter
      (isOpen_lt (continuous_norm.comp (continuous_apply 1)) continuous_const)⟩

@[simp, grind =] theorem mem_polydiscOpens_iff (ε : ℝ) (z : Fin 2 → ℂ) :
    z ∈ polydiscOpens ε ↔ ‖z 0‖ < ε ∧ ‖z 1‖ < ε := Iff.rfl

/-- The punctured open polydisc `(D(0, ε) \ {0}) × D(0, ε)` in `Fin 2 → ℂ`. -/
@[expose] def puncturedPolydiscOpens (ε : ℝ) : TopologicalSpace.Opens (Fin 2 → ℂ) :=
  ⟨{z : Fin 2 → ℂ | ‖z 0‖ < ε ∧ z 0 ≠ 0 ∧ ‖z 1‖ < ε},
    (isOpen_lt (continuous_norm.comp (continuous_apply 0)) continuous_const).inter
      ((isOpen_ne.preimage (continuous_apply 0)).inter
        (isOpen_lt (continuous_norm.comp (continuous_apply 1)) continuous_const))⟩

@[simp, grind =] theorem mem_puncturedPolydiscOpens_iff (ε : ℝ) (z : Fin 2 → ℂ) :
    z ∈ puncturedPolydiscOpens ε ↔ ‖z 0‖ < ε ∧ z 0 ≠ 0 ∧ ‖z 1‖ < ε := Iff.rfl

private def puncturedPolydiscFirstCoord (ε : ℝ) :
    puncturedPolydiscOpens ε → puncturedPlaneOpens (![0] : Fin 1 → ℂ) :=
  fun z ↦ ⟨z.1 0, (mem_puncturedPlaneOpens_iff ![0] (z.1 0)).mpr fun i ↦ by
    fin_cases i; exact z.2.2.1⟩

private lemma contMDiff_puncturedPolydiscFirstCoord (ε : ℝ) :
    ContMDiff 𝓘(ℂ, Fin 2 → ℂ) 𝓘(ℂ, ℂ) ω (puncturedPolydiscFirstCoord ε) :=
  (TauCeti.ContMDiff.subtypeVal_comp_iff (puncturedPlaneOpens (![0] : Fin 1 → ℂ))
    (puncturedPolydiscFirstCoord ε)).mp
    (((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 ↦ ℂ) 0).contDiff.contMDiff).comp
      (contMDiff_subtype_val (I := 𝓘(ℂ, Fin 2 → ℂ)) (n := ω) (U := puncturedPolydiscOpens ε)))

/-- The logarithmic `1`-form `dz₀ / z₀` on `puncturedPolydiscOpens ε`, defined as the pullback of
`dlogOnPuncturedPlane ![0] 0` along the first coordinate projection. -/
def dlogFirstCoord (ε : ℝ) : HolomorphicOneForm (Fin 2 → ℂ) (puncturedPolydiscOpens ε) :=
  (dlogOnPuncturedPlane (![0] : Fin 1 → ℂ) 0).pullback (contMDiff_puncturedPolydiscFirstCoord ε)

@[simp, grind =] theorem dlogFirstCoord_apply (ε : ℝ) (z : puncturedPolydiscOpens ε)
    (v : TangentSpace 𝓘(ℂ, Fin 2 → ℂ) z) :
    dlogFirstCoord ε z v = (z.1 0)⁻¹ * (tangentSpaceCastModel 𝓘(ℂ, Fin 2 → ℂ) z v) 0 := by
  have hmd1 : MDifferentiableAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ)
      (Subtype.val : puncturedPlaneOpens (![0] : Fin 1 → ℂ) → ℂ)
      (puncturedPolydiscFirstCoord ε z) :=
    (contMDiff_subtype_val (I := 𝓘(ℂ, ℂ)) (n := ω)
      (U := puncturedPlaneOpens (![0] : Fin 1 → ℂ)) _).mdifferentiableAt (by simp)
  have hmd2 : MDifferentiableAt 𝓘(ℂ, Fin 2 → ℂ) 𝓘(ℂ, ℂ) (puncturedPolydiscFirstCoord ε) z :=
    (contMDiff_puncturedPolydiscFirstCoord ε z).mdifferentiableAt (by simp)
  rw [dlogFirstCoord, HolomorphicOneForm.pullback_apply, dlogOnPuncturedPlane_apply,
    ← ContinuousLinearMap.comp_apply, ← mfderiv_comp z hmd1 hmd2]
  have hcomp_md : MDifferentiableAt 𝓘(ℂ, Fin 2 → ℂ) 𝓘(ℂ, ℂ)
      (Subtype.val ∘ puncturedPolydiscFirstCoord ε) z := hmd1.comp z hmd2
  change (z.1 0 - 0)⁻¹ *
      tangentSpaceCastModel 𝓘(ℂ, ℂ) ((Subtype.val ∘ puncturedPolydiscFirstCoord ε) z)
      (mfderiv 𝓘(ℂ, Fin 2 → ℂ) 𝓘(ℂ, ℂ) (Subtype.val ∘ puncturedPolydiscFirstCoord ε) z v) = _
  rw [sub_zero, hcomp_md.mfderiv]
  simp only [ContinuousLinearMap.comp_apply, modelWithCornersSelf_coe, range_id, fderivWithin_univ]
  congr 1
  have hev : writtenInExtChartAt 𝓘(ℂ, Fin 2 → ℂ) 𝓘(ℂ, ℂ) z
      (Subtype.val ∘ puncturedPolydiscFirstCoord ε) =ᶠ[𝓝 z.1]
      (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 ↦ ℂ) 0) :=
    Filter.eventually_of_mem ((puncturedPolydiscOpens ε).isOpen.mem_nhds z.2) fun w hw ↦
      congrArg (fun u : Fin 2 → ℂ ↦ u 0)
        (opens_extChartAt_symm_val_general (puncturedPolydiscOpens ε) z hw)
  change fderiv ℂ (writtenInExtChartAt 𝓘(ℂ, Fin 2 → ℂ) 𝓘(ℂ, ℂ) z
      (Subtype.val ∘ puncturedPolydiscFirstCoord ε)) z.1
      (tangentSpaceCastModel 𝓘(ℂ, Fin 2 → ℂ) z v) = _
  rw [hev.fderiv_eq, ContinuousLinearMap.fderiv]; rfl

/-- Chart expression of `dlogFirstCoord ε` on `puncturedPolydiscOpens ε`. -/
theorem dlogFirstCoord_inChartAt (ε : ℝ) (y₀ : puncturedPolydiscOpens ε)
    {w : Fin 2 → ℂ} (hw : w ∈ (puncturedPolydiscOpens ε : Set (Fin 2 → ℂ))) (v : Fin 2 → ℂ) :
    (dlogFirstCoord ε).inChartAt y₀ w v = (w 0)⁻¹ * v 0 := by
  rw [opens_inChartAt_eq_apply (puncturedPolydiscOpens ε) (dlogFirstCoord ε) y₀ hw v,
    dlogFirstCoord_apply, ContinuousLinearEquiv.apply_symm_apply]

private def puncturedPolydiscIncl (ε : ℝ) : puncturedPolydiscOpens ε → polydiscOpens ε :=
  fun z ↦ ⟨z.1, z.2.1, z.2.2.2⟩

private lemma contMDiff_puncturedPolydiscIncl (ε : ℝ) :
    ContMDiff 𝓘(ℂ, Fin 2 → ℂ) 𝓘(ℂ, Fin 2 → ℂ) ω (puncturedPolydiscIncl ε) :=
  (TauCeti.ContMDiff.subtypeVal_comp_iff (polydiscOpens ε) (puncturedPolydiscIncl ε)).mp
    (contMDiff_subtype_val (I := 𝓘(ℂ, Fin 2 → ℂ)) (n := ω) (U := puncturedPolydiscOpens ε))

/-- Restriction of a holomorphic `1`-form from `polydiscOpens ε` to `puncturedPolydiscOpens ε`. -/
def restrictPolydisc (ε : ℝ) (θ : HolomorphicOneForm (Fin 2 → ℂ) (polydiscOpens ε)) :
    HolomorphicOneForm (Fin 2 → ℂ) (puncturedPolydiscOpens ε) :=
  θ.pullback (contMDiff_puncturedPolydiscIncl ε)

@[simp] theorem restrictPolydisc_zero (ε : ℝ) : restrictPolydisc ε 0 = 0 := by
  ext z v; simp [restrictPolydisc]

@[simp] theorem restrictPolydisc_add (ε : ℝ)
    (θ₁ θ₂ : HolomorphicOneForm (Fin 2 → ℂ) (polydiscOpens ε)) :
    restrictPolydisc ε (θ₁ + θ₂) = restrictPolydisc ε θ₁ + restrictPolydisc ε θ₂ := by
  ext z v; simp [restrictPolydisc]

@[simp] theorem restrictPolydisc_sub (ε : ℝ)
    (θ₁ θ₂ : HolomorphicOneForm (Fin 2 → ℂ) (polydiscOpens ε)) :
    restrictPolydisc ε (θ₁ - θ₂) = restrictPolydisc ε θ₁ - restrictPolydisc ε θ₂ := by
  ext z v; simp [restrictPolydisc]

@[simp] theorem restrictPolydisc_smul (ε : ℝ) (c : ℂ)
    (θ : HolomorphicOneForm (Fin 2 → ℂ) (polydiscOpens ε)) :
    restrictPolydisc ε (c • θ) = c • restrictPolydisc ε θ := by
  ext z v; simp [restrictPolydisc]

@[simp, grind =] theorem restrictPolydisc_apply (ε : ℝ)
    (θ : HolomorphicOneForm (Fin 2 → ℂ) (polydiscOpens ε))
    (z : puncturedPolydiscOpens ε) (v : TangentSpace 𝓘(ℂ, Fin 2 → ℂ) z) :
    restrictPolydisc ε θ z v =
      θ ⟨z.1, z.2.1, z.2.2.2⟩
        ((tangentSpaceCastModel 𝓘(ℂ, Fin 2 → ℂ) (⟨z.1, z.2.1, z.2.2.2⟩ : polydiscOpens ε)).symm
          (tangentSpaceCastModel 𝓘(ℂ, Fin 2 → ℂ) z v)) := by
  rw [restrictPolydisc, HolomorphicOneForm.pullback_apply]
  exact congrArg (θ ⟨z.1, z.2.1, z.2.2.2⟩)
    (opens_mfderiv_inclusion (U := puncturedPolydiscOpens ε) (V := polydiscOpens ε)
      (fun _ hw ↦ ⟨hw.1, hw.2.2⟩) z v)

/-- Chart expression of `restrictPolydisc ε θ` coincides with that of `θ` on
`puncturedPolydiscOpens ε`. -/
theorem restrictPolydisc_inChartAt (ε : ℝ)
    (θ : HolomorphicOneForm (Fin 2 → ℂ) (polydiscOpens ε))
    (y₀ : puncturedPolydiscOpens ε) (p₀ : polydiscOpens ε)
    {w : Fin 2 → ℂ} (hw : w ∈ (puncturedPolydiscOpens ε : Set (Fin 2 → ℂ))) (v : Fin 2 → ℂ) :
    (restrictPolydisc ε θ).inChartAt y₀ w v = θ.inChartAt p₀ w v := by
  rw [opens_inChartAt_eq_apply (puncturedPolydiscOpens ε) (restrictPolydisc ε θ) y₀ hw v,
    restrictPolydisc_apply, ContinuousLinearEquiv.apply_symm_apply,
    opens_inChartAt_eq_apply (polydiscOpens ε) θ p₀ ⟨hw.1, hw.2.2⟩ v]

end PolydiscOpens

/-! ### 2. Polydisc circle contour integrals and lasso loop residues -/

section LassoResidue

private lemma norm_mul_exp_two_pi_I_mul {ρ : ℝ} (hρ0 : 0 < ρ) (t : ℝ) :
    ‖(ρ : ℂ) * Complex.exp (2 * Real.pi * I * t)‖ = ρ := by
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hρ0.le,
    show (2 : ℂ) * Real.pi * I * t = ((2 * Real.pi * t : ℝ) : ℂ) * I by push_cast; ring,
    Complex.norm_exp_ofReal_mul_I, mul_one]

/-- Positively oriented circular loop `t ↦ (ρ e^{2π i t}, w₁)` in `puncturedPolydiscOpens ε`. -/
@[expose] def polydiscCircleLoop (ε : ℝ) {ρ : ℝ} (hρ0 : 0 < ρ) (hρε : ρ < ε)
    {w₁ : ℂ} (hw₁ : ‖w₁‖ < ε) (t : ℝ) : puncturedPolydiscOpens ε :=
  ⟨![(ρ : ℂ) * Complex.exp (2 * Real.pi * I * t), w₁], by
    refine ⟨?_, ?_, ?_⟩
    · change ‖(ρ : ℂ) * Complex.exp (2 * Real.pi * I * t)‖ < ε
      rw [norm_mul_exp_two_pi_I_mul hρ0 t]; exact hρε
    · change (ρ : ℂ) * Complex.exp (2 * Real.pi * I * t) ≠ 0
      exact mul_ne_zero (Complex.ofReal_ne_zero.mpr hρ0.ne') (Complex.exp_ne_zero _)
    · change ‖w₁‖ < ε; exact hw₁⟩

@[simp, grind =] theorem polydiscCircleLoop_val (ε : ℝ) {ρ : ℝ} (hρ0 : 0 < ρ) (hρε : ρ < ε)
    {w₁ : ℂ} (hw₁ : ‖w₁‖ < ε) (t : ℝ) :
    (polydiscCircleLoop ε hρ0 hρε hw₁ t).1 =
      ![(ρ : ℂ) * Complex.exp (2 * Real.pi * I * t), w₁] := rfl

@[simp] theorem polydiscCircleLoop_zero (ε : ℝ) {ρ : ℝ} (hρ0 : 0 < ρ) (hρε : ρ < ε)
    {w₁ : ℂ} (hw₁ : ‖w₁‖ < ε) :
    polydiscCircleLoop ε hρ0 hρε hw₁ 0 =
      ⟨![(ρ : ℂ), w₁], by
        simp [Complex.norm_real, Real.norm_of_nonneg hρ0.le, hρε, hρ0.ne', hw₁]⟩ := by
  ext i; fin_cases i <;> simp [polydiscCircleLoop]

@[simp] theorem polydiscCircleLoop_one (ε : ℝ) {ρ : ℝ} (hρ0 : 0 < ρ) (hρε : ρ < ε)
    {w₁ : ℂ} (hw₁ : ‖w₁‖ < ε) :
    polydiscCircleLoop ε hρ0 hρε hw₁ 1 =
      ⟨![(ρ : ℂ), w₁], by
        simp [Complex.norm_real, Real.norm_of_nonneg hρ0.le, hρε, hρ0.ne', hw₁]⟩ := by
  ext i; fin_cases i <;> simp [polydiscCircleLoop, Complex.exp_two_pi_mul_I]

private lemma contDiff_polydiscCircleLoop_val (ρ : ℝ) (w₁ : ℂ) :
    ContDiff ℝ 1 (fun t : ℝ ↦ (![(ρ : ℂ) * Complex.exp (2 * Real.pi * I * t), w₁] : Fin 2 → ℂ)) :=
  contDiff_pi.mpr fun i ↦ by
    fin_cases i
    · exact contDiff_const.mul
        (Complex.contDiff_exp.comp (contDiff_const.mul Complex.ofRealCLM.contDiff))
    · exact contDiff_const

private lemma contMDiff_polydiscCircleLoop (ε : ℝ) {ρ : ℝ} (hρ0 : 0 < ρ) (hρε : ρ < ε)
    {w₁ : ℂ} (hw₁ : ‖w₁‖ < ε) :
    ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, Fin 2 → ℂ) 1 (polydiscCircleLoop ε hρ0 hρε hw₁) :=
  (TauCeti.ContMDiff.subtypeVal_comp_iff (puncturedPolydiscOpens ε)
    (polydiscCircleLoop ε hρ0 hρε hw₁)).mp (contDiff_polydiscCircleLoop_val ρ w₁).contMDiff

/-- `polydiscCircleLoop ε hρ0 hρε hw₁` is piecewise-`C¹` on `[0, 1]`. -/
theorem isPiecewiseContMDiffOn_polydiscCircleLoop (ε : ℝ) {ρ : ℝ} (hρ0 : 0 < ρ) (hρε : ρ < ε)
    {w₁ : ℂ} (hw₁ : ‖w₁‖ < ε) :
    TauCeti.Manifold.IsPiecewiseContMDiffOn 𝓘(ℝ, Fin 2 → ℂ) 1
      (polydiscCircleLoop ε hρ0 hρε hw₁) 0 1 :=
  .of_contMDiffOn zero_lt_one (contMDiff_polydiscCircleLoop ε hρ0 hρε hw₁).contMDiffOn

private lemma hasDerivAt_polydiscCircleLoop_val (ρ : ℝ) (w₁ : ℂ) (t : ℝ) :
    HasDerivAt
      (fun s : ℝ ↦ (![(ρ : ℂ) * Complex.exp (2 * Real.pi * I * s), w₁] : Fin 2 → ℂ))
      (![2 * Real.pi * I * (ρ : ℂ) * Complex.exp (2 * Real.pi * I * t), 0] : Fin 2 → ℂ) t := by
  rw [hasDerivAt_iff_hasFDerivAt]
  have hpi : HasFDerivAt
      (fun s : ℝ ↦ (![(ρ : ℂ) * Complex.exp (2 * Real.pi * I * s), w₁] : Fin 2 → ℂ))
      (ContinuousLinearMap.pi fun i : Fin 2 ↦
        ContinuousLinearMap.toSpanSingleton ℝ
          ((![2 * Real.pi * I * (ρ : ℂ) * Complex.exp (2 * Real.pi * I * t), 0] : Fin 2 → ℂ) i))
      t := by
    rw [hasFDerivAt_pi]
    intro i
    rw [← hasDerivAt_iff_hasFDerivAt]
    fin_cases i
    · have hd1 : HasDerivAt (fun s : ℝ ↦ (2 * Real.pi * I : ℂ) * s) (2 * Real.pi * I) t := by
        simpa using (Complex.ofRealCLM.hasFDerivAt.hasDerivAt).const_mul (2 * Real.pi * I : ℂ)
      exact ((hd1.cexp).const_mul (ρ : ℂ)).congr_deriv (by
        change (ρ : ℂ) * (Complex.exp (2 * Real.pi * I * t) * (2 * Real.pi * I)) =
          2 * Real.pi * I * (ρ : ℂ) * Complex.exp (2 * Real.pi * I * t); ring)
    · exact hasDerivAt_const t w₁
  convert hpi using 1
  ext r; simp

/-- The contour integral of `dz₀ / z₀` around a polydisc circle equals `2πi`. -/
theorem iteratedIntegralList_polydiscCircleLoop_dlogFirstCoord (ε : ℝ) {ρ : ℝ} (hρ0 : 0 < ρ)
    (hρε : ρ < ε) {w₁ : ℂ} (hw₁ : ‖w₁‖ < ε) :
    iteratedIntegralList (polydiscCircleLoop ε hρ0 hρε hw₁) [dlogFirstCoord ε] 1 =
      2 * Real.pi * I := by
  let γ := polydiscCircleLoop ε hρ0 hρε hw₁
  have hpb (t : ℝ) : pathPullback γ (dlogFirstCoord ε) t = 2 * Real.pi * I := by
    have hγ_md : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, Fin 2 → ℂ) γ t :=
      (contMDiff_polydiscCircleLoop ε hρ0 hρε hw₁ t).mdifferentiableAt one_ne_zero
    rw [pathPullback_eq_inChartAt (γ t) (dlogFirstCoord ε) hγ_md (mem_extChartAt_source _),
      opens_extChartAt_apply_general, dlogFirstCoord_inChartAt ε (γ t) (γ t).2]
    have hcomp : extChartAt 𝓘(ℂ, Fin 2 → ℂ) (γ t) ∘ γ =
        fun s : ℝ ↦ (![(ρ : ℂ) * Complex.exp (2 * Real.pi * I * s), w₁] : Fin 2 → ℂ) := rfl
    rw [hcomp, (hasDerivAt_polydiscCircleLoop_val ρ w₁ t).deriv]
    change ((ρ : ℂ) * Complex.exp (2 * Real.pi * I * t))⁻¹ *
      (2 * Real.pi * I * (ρ : ℂ) * Complex.exp (2 * Real.pi * I * t)) = 2 * Real.pi * I
    field_simp [hρ0.ne', Complex.exp_ne_zero]
  simp only [iteratedIntegralList_cons, iteratedIntegralList_nil, mul_one]
  rw [intervalIntegral.integral_congr fun t _ ↦ hpb t, intervalIntegral.integral_const,
    sub_zero, one_smul]

/-- The contour integral of any holomorphic `1`-form on `polydiscOpens ε` around a polydisc
circle vanishes by Cauchy's integral theorem. -/
theorem iteratedIntegralList_polydiscCircleLoop_holomorphic (ε : ℝ) {ρ : ℝ} (hρ0 : 0 < ρ)
    (hρε : ρ < ε) {w₁ : ℂ} (hw₁ : ‖w₁‖ < ε)
    (θ : HolomorphicOneForm (Fin 2 → ℂ) (polydiscOpens ε)) :
    iteratedIntegralList (polydiscCircleLoop ε hρ0 hρε hw₁) [restrictPolydisc ε θ] 1 = 0 := by
  let γ := polydiscCircleLoop ε hρ0 hρε hw₁
  let p₀ : polydiscOpens ε := ⟨![0, w₁], by simp [hρ0.trans hρε, hw₁]⟩
  let g : ℂ → ℂ := fun z ↦ θ.inChartAt p₀ ![z, w₁] ![1, 0]
  have hg_diff : DifferentiableOn ℂ g (ball (0 : ℂ) ε) := by
    have hslice : ContDiff ℂ ω (fun z : ℂ ↦ (![z, w₁] : Fin 2 → ℂ)) :=
      contDiff_pi.mpr fun i ↦ by fin_cases i <;> [exact contDiff_id; exact contDiff_const]
    have hθ_on : ContDiffOn ℂ ω (θ.inChartAt p₀) (polydiscOpens ε : Set (Fin 2 → ℂ)) := by
      rw [← opens_extChartAt_target_general (polydiscOpens ε) p₀]
      exact θ.contDiffOn_chartExpr p₀
    have hcomp : ContDiffOn ℂ ω (fun z : ℂ ↦ θ.inChartAt p₀ ![z, w₁]) (ball (0 : ℂ) ε) :=
      hθ_on.comp hslice.contDiffOn fun z hz ↦ by
        simpa [mem_ball_zero_iff, mem_polydiscOpens_iff] using And.intro hz hw₁
    exact (hcomp.clm_apply contDiffOn_const).differentiableOn (by simp)
  have hcircle : ∮ z in C(0, ρ), g z = 0 := by
    refine Complex.circleIntegral_eq_zero_of_differentiable_on_off_countable hρ0.le
      Set.countable_empty
      (hg_diff.continuousOn.mono (closedBall_subset_ball hρε))
      fun z hz ↦ (hg_diff z (ball_subset_ball hρε.le hz.1)).differentiableAt
        (isOpen_ball.mem_nhds (ball_subset_ball hρε.le hz.1))
  have hpb (t : ℝ) : pathPullback γ (restrictPolydisc ε θ) t =
      (2 * Real.pi : ℂ) * (deriv (circleMap 0 ρ) (2 * Real.pi * t) •
        g (circleMap 0 ρ (2 * Real.pi * t))) := by
    have hγ_md : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, Fin 2 → ℂ) γ t :=
      (contMDiff_polydiscCircleLoop ε hρ0 hρε hw₁ t).mdifferentiableAt one_ne_zero
    rw [pathPullback_eq_inChartAt (γ t) (restrictPolydisc ε θ) hγ_md (mem_extChartAt_source _),
      opens_extChartAt_apply_general, restrictPolydisc_inChartAt ε θ (γ t) p₀ (γ t).2]
    have hcomp : extChartAt 𝓘(ℂ, Fin 2 → ℂ) (γ t) ∘ γ =
        fun s : ℝ ↦ (![(ρ : ℂ) * Complex.exp (2 * Real.pi * I * s), w₁] : Fin 2 → ℂ) := rfl
    rw [hcomp, (hasDerivAt_polydiscCircleLoop_val ρ w₁ t).deriv]
    have hvec :
        (![2 * Real.pi * I * (ρ : ℂ) * Complex.exp (2 * Real.pi * I * t), 0] : Fin 2 → ℂ) =
          (2 * Real.pi * I * (ρ : ℂ) * Complex.exp (2 * Real.pi * I * t)) •
            (![1, 0] : Fin 2 → ℂ) := by
      ext i; fin_cases i <;> simp
    rw [hvec, map_smul, smul_eq_mul]
    have hdc : deriv (circleMap 0 ρ) (2 * Real.pi * t) =
        circleMap 0 ρ (2 * Real.pi * t) * I := by simp
    change (2 * Real.pi * I * (ρ : ℂ) * Complex.exp (2 * Real.pi * I * t)) *
        g ((ρ : ℂ) * Complex.exp (2 * Real.pi * I * t)) =
      (2 * Real.pi : ℂ) * (deriv (circleMap 0 ρ) (2 * Real.pi * t) *
        g (circleMap 0 ρ (2 * Real.pi * t)))
    rw [hdc]
    simp only [circleMap, zero_add,
      show ((2 * Real.pi * t : ℝ) : ℂ) * I = 2 * Real.pi * I * t by push_cast; ring]
    ring
  simp only [iteratedIntegralList_cons, iteratedIntegralList_nil, mul_one]
  rw [intervalIntegral.integral_congr fun t _ ↦ hpb t, intervalIntegral.integral_const_mul]
  have hsub := intervalIntegral.integral_comp_mul_left
    (fun s : ℝ ↦ deriv (circleMap 0 ρ) s • g (circleMap 0 ρ s))
    (mul_ne_zero two_ne_zero Real.pi_ne_zero) (a := (0 : ℝ)) (b := 1)
  rw [mul_zero, mul_one] at hsub
  change (2 * Real.pi : ℂ) * _ = 0
  rw [hsub, show (∫ s in (0 : ℝ)..2 * Real.pi,
      deriv (circleMap 0 ρ) s • g (circleMap 0 ρ s)) = ∮ z in C(0, ρ), g z from rfl,
    hcircle, smul_zero, mul_zero]

private lemma iteratedIntegralList_singleton_add {E Y : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [TopologicalSpace Y] [ChartedSpace E Y] [IsManifold 𝓘(ℂ, E) ω Y]
    {γ : ℝ → Y} (hγ : TauCeti.Manifold.IsPiecewiseContMDiffOn 𝓘(ℝ, E) 1 γ 0 1)
    (η₁ η₂ : HolomorphicOneForm E Y) :
    iteratedIntegralList γ [η₁ + η₂] 1 =
      iteratedIntegralList γ [η₁] 1 + iteratedIntegralList γ [η₂] 1 := by
  simp only [iteratedIntegralList_cons, iteratedIntegralList_nil, mul_one, pathPullback_add]
  exact intervalIntegral.integral_add (intervalIntegrable_pathPullback η₁ hγ)
    (intervalIntegrable_pathPullback η₂ hγ)

private lemma iteratedIntegralList_singleton_smul {E Y : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [TopologicalSpace Y] [ChartedSpace E Y] [IsManifold 𝓘(ℂ, E) ω Y]
    (γ : ℝ → Y) (c : ℂ) (η : HolomorphicOneForm E Y) :
    iteratedIntegralList γ [c • η] 1 = c * iteratedIntegralList γ [η] 1 := by
  simp only [iteratedIntegralList_cons, iteratedIntegralList_nil, mul_one, pathPullback_smul,
    intervalIntegral.integral_const_mul]

/-- The contour integral of `c • dz₀ / z₀ + θ` around a polydisc circle equals `2πi c`. -/
theorem iteratedIntegralList_polydiscCircleLoop_logDecomp (ε : ℝ) {ρ : ℝ} (hρ0 : 0 < ρ)
    (hρε : ρ < ε) {w₁ : ℂ} (hw₁ : ‖w₁‖ < ε) {c : ℂ}
    {θ : HolomorphicOneForm (Fin 2 → ℂ) (polydiscOpens ε)}
    {η : HolomorphicOneForm (Fin 2 → ℂ) (puncturedPolydiscOpens ε)}
    (hη : η = c • dlogFirstCoord ε + restrictPolydisc ε θ) :
    iteratedIntegralList (polydiscCircleLoop ε hρ0 hρε hw₁) [η] 1 = 2 * Real.pi * I * c := by
  rw [hη,
    iteratedIntegralList_singleton_add (isPiecewiseContMDiffOn_polydiscCircleLoop ε hρ0 hρε hw₁),
    iteratedIntegralList_singleton_smul,
    iteratedIntegralList_polydiscCircleLoop_dlogFirstCoord ε hρ0 hρε hw₁,
    iteratedIntegralList_polydiscCircleLoop_holomorphic ε hρ0 hρε hw₁ θ]
  ring

/-- The logarithmic residue scalar `c` in `c • dz₀ / z₀ + θ` on a punctured polydisc (`0 < ε`) is
uniquely determined. -/
theorem eq_of_dlogFirstCoord_add_restrictPolydisc_eq {ε : ℝ} (hε : 0 < ε)
    {c₁ c₂ : ℂ} {θ₁ θ₂ : HolomorphicOneForm (Fin 2 → ℂ) (polydiscOpens ε)}
    (h : c₁ • dlogFirstCoord ε + restrictPolydisc ε θ₁ =
      c₂ • dlogFirstCoord ε + restrictPolydisc ε θ₂) : c₁ = c₂ := by
  have hρ0 : 0 < ε / 2 := half_pos hε
  have hρε : ε / 2 < ε := half_lt_self hε
  have hw₁ : ‖(0 : ℂ)‖ < ε := by simpa using hε
  have h1 := iteratedIntegralList_polydiscCircleLoop_logDecomp ε hρ0 hρε hw₁ (θ := θ₁) (c := c₁) rfl
  have h2 := iteratedIntegralList_polydiscCircleLoop_logDecomp ε hρ0 hρε hw₁ (θ := θ₂) (c := c₂) rfl
  rw [h] at h1
  exact mul_left_cancel₀ two_pi_I_ne_zero (h1.symm.trans h2)

private lemma isPiecewiseContMDiffOn_affine_pos_real {E M : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace M] [ChartedSpace E M]
    {γ : ℝ → M} {a b u v : ℝ} (ha : 0 < a)
    (hγ : TauCeti.Manifold.IsPiecewiseContMDiffOn 𝓘(ℝ, E) 1 γ (a * u + b) (a * v + b)) :
    TauCeti.Manifold.IsPiecewiseContMDiffOn 𝓘(ℝ, E) 1 (fun t ↦ γ (a * t + b)) u v := by
  have hre := hγ.induction_on
    (P := fun s₁ s₂ ↦ TauCeti.Manifold.IsPiecewiseContMDiffOn 𝓘(ℝ, E) 1
      (fun t ↦ γ (a * t + b)) ((s₁ - b) / a) ((s₂ - b) / a))
    (fun s₁ s₂ hs₁₂ hp ↦ .of_contMDiffOn (div_lt_div_of_pos_right (sub_lt_sub_right hs₁₂ b) ha)
      (hp.comp ((contDiff_id.const_smul a).add contDiff_const).contMDiff.contMDiffOn fun t ht ↦
        ⟨by have := mul_le_mul_of_nonneg_left ht.1 ha.le
            rw [mul_div_cancel₀ _ ha.ne'] at this; linarith,
         by have := mul_le_mul_of_nonneg_left ht.2 ha.le
            rw [mul_div_cancel₀ _ ha.ne'] at this; linarith⟩))
    (fun _ _ _ _ _ h₁ h₂ ↦ h₁.trans h₂)
  simpa [ha.ne'] using hre

private lemma exists_piecewiseContMDiffOn_trans_real {E M : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace M] [ChartedSpace E M]
    {γ₁ γ₂ : ℝ → M}
    (hγ₁ : TauCeti.Manifold.IsPiecewiseContMDiffOn 𝓘(ℝ, E) 1 γ₁ 0 1)
    (hγ₂ : TauCeti.Manifold.IsPiecewiseContMDiffOn 𝓘(ℝ, E) 1 γ₂ 0 1) (hjoin : γ₁ 1 = γ₂ 0) :
    ∃ γ : ℝ → M, TauCeti.Manifold.IsPiecewiseContMDiffOn 𝓘(ℝ, E) 1 γ 0 1 ∧
      γ 0 = γ₁ 0 ∧ γ 1 = γ₂ 1 := by
  let γ : ℝ → M := fun t ↦ if t ≤ 1 / 2 then γ₁ (2 * t) else γ₂ (2 * t - 1)
  have hp1 : TauCeti.Manifold.IsPiecewiseContMDiffOn 𝓘(ℝ, E) 1
      (fun t ↦ γ₁ (2 * t)) 0 (1 / 2) := by
    simpa using isPiecewiseContMDiffOn_affine_pos_real (E := E) (γ := γ₁) (a := 2) (b := 0)
      (u := 0) (v := 1 / 2) (by norm_num) (by simpa using hγ₁)
  have hp2 : TauCeti.Manifold.IsPiecewiseContMDiffOn 𝓘(ℝ, E) 1
      (fun t ↦ γ₂ (2 * t - 1)) (1 / 2) 1 := by
    simpa [sub_eq_add_neg] using isPiecewiseContMDiffOn_affine_pos_real (E := E) (γ := γ₂)
      (a := 2) (b := -1) (u := 1 / 2) (v := 1) (by norm_num) (by norm_num; exact hγ₂)
  refine ⟨γ, (hp1.congr (δ := γ) fun t ht ↦ ?_).trans (hp2.congr (δ := γ) fun t ht ↦ ?_),
    by simp [γ], by norm_num [γ]⟩
  · dsimp only [γ]; split_ifs with h <;> first | rfl | linarith [ht.2]
  · dsimp only [γ]; split_ifs with h
    · obtain rfl : t = 1 / 2 := le_antisymm h ht.1; norm_num [hjoin]
    · rfl

private lemma isPiecewiseContMDiffOn_pathReverse_real {E M : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace M] [ChartedSpace E M]
    {γ : ℝ → M} (hγ : TauCeti.Manifold.IsPiecewiseContMDiffOn 𝓘(ℝ, E) 1 γ 0 1) :
    TauCeti.Manifold.IsPiecewiseContMDiffOn 𝓘(ℝ, E) 1 (fun t ↦ γ (1 - t)) 0 1 := by
  simpa using hγ.induction_on
    (P := fun s₁ s₂ ↦ TauCeti.Manifold.IsPiecewiseContMDiffOn 𝓘(ℝ, E) 1
      (fun t ↦ γ (1 - t)) (1 - s₂) (1 - s₁))
    (fun s₁ s₂ hs₁₂ hpiece ↦ .of_contMDiffOn (by linarith)
      (hpiece.comp ((contDiff_const.sub contDiff_id).contMDiff.contMDiffOn)
        fun t ht ↦ ⟨by linarith [ht.2], by linarith [ht.1]⟩))
    (fun _ _ _ _ _ h₁ h₂ ↦ h₂.trans h₁)

/-- Any two points in a connected `C¹` manifold are joined by a piecewise-`C¹` path on `[0, 1]`. -/
theorem exists_piecewiseContMDiffOn_path_of_connected
    {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) 1 M]
    [ConnectedSpace M] (x y : M) :
    ∃ α : ℝ → M,
      TauCeti.Manifold.IsPiecewiseContMDiffOn 𝓘(ℝ, E) 1 α 0 1 ∧ α 0 = x ∧ α 1 = y := by
  let R : M → M → Prop := fun a b ↦
    ∃ α : ℝ → M, TauCeti.Manifold.IsPiecewiseContMDiffOn 𝓘(ℝ, E) 1 α 0 1 ∧ α 0 = a ∧ α 1 = b
  have hrefl (a : M) : R a a :=
    ⟨fun _ ↦ a, .of_contMDiffOn zero_lt_one contMDiffOn_const, rfl, rfl⟩
  have hsymm {a b : M} (h : R a b) : R b a :=
    let ⟨α, hα, h0, h1⟩ := h
    ⟨fun t ↦ α (1 - t), isPiecewiseContMDiffOn_pathReverse_real hα, by simp [h1], by simp [h0]⟩
  have htrans {a b c : M} (h₁ : R a b) (h₂ : R b c) : R a c :=
    let ⟨α, hα, hα0, hα1⟩ := h₁
    let ⟨β, hβ, hβ0, hβ1⟩ := h₂
    let ⟨γ, hγ, hγ0, hγ1⟩ := exists_piecewiseContMDiffOn_trans_real hα hβ (hα1.trans hβ0.symm)
    ⟨γ, hγ, hγ0.trans hα0, hγ1.trans hβ1⟩
  have hloc (z : M) : ∃ U : Set M, IsOpen U ∧ z ∈ U ∧ ∀ w ∈ U, R z w := by
    let e := extChartAt 𝓘(ℝ, E) z
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (extChartAt_target_mem_nhds (I := 𝓘(ℝ, E)) z)
    refine ⟨e.source ∩ e ⁻¹' ball (e z) r,
      (continuousOn_extChartAt z).isOpen_inter_preimage (isOpen_extChartAt_source z) isOpen_ball,
      ⟨mem_extChartAt_source z, mem_ball_self hr⟩, fun w hw ↦ ?_⟩
    let seg : ℝ → E := fun t ↦ (1 - t) • e z + t • e w
    have hseg : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, E) 1 seg (Icc 0 1) :=
      (((contDiff_const.sub contDiff_id).smul contDiff_const).add
        (contDiff_id.smul contDiff_const)).contMDiff.contMDiffOn
    have hmaps : MapsTo seg (Icc 0 1) e.target := fun t ht ↦
      hball (convex_ball (e z) r (mem_ball_self hr) hw.2 (sub_nonneg.mpr ht.2) ht.1
        (sub_add_cancel 1 t))
    refine ⟨e.symm ∘ seg,
      .of_contMDiffOn zero_lt_one ((contMDiffOn_extChartAt_symm z).comp hseg hmaps), ?_, ?_⟩
    · simp [seg, e]
    · simpa [seg, e] using e.left_inv hw.1
  let S : Set M := {w : M | R x w}
  have hS_open : IsOpen S := isOpen_iff_forall_mem_open.mpr fun z hz ↦ by
    obtain ⟨U, hU_open, hzU, hU⟩ := hloc z
    exact ⟨U, fun w hw ↦ htrans hz (hU w hw), hU_open, hzU⟩
  have hSc_open : IsOpen Sᶜ := isOpen_iff_forall_mem_open.mpr fun z hz ↦ by
    obtain ⟨U, hU_open, hzU, hU⟩ := hloc z
    exact ⟨U, fun w hw hwx ↦ hz (htrans hwx (hsymm (hU w hw))), hU_open, hzU⟩
  have hclopen : IsClopen S := ⟨isOpen_compl_iff.mp hSc_open, hS_open⟩
  have hSu : S = Set.univ := hclopen.eq_univ ⟨x, hrefl x⟩
  have hyS : y ∈ S := by rw [hSu]; trivial
  exact hyS

/-- Pushforward of a polydisc circle loop under a holomorphic map `ψ` pulling `η` back to
`c • dz₀ / z₀ + θ` integrates `η` to `2πi c`. -/
theorem iteratedIntegralList_pushforward_polydiscCircleLoop
    {Y : Type*} [TopologicalSpace Y] [ChartedSpace (Fin 2 → ℂ) Y]
    [IsManifold 𝓘(ℂ, Fin 2 → ℂ) ω Y]
    (η : HolomorphicOneForm (Fin 2 → ℂ) Y) {ε : ℝ}
    {ψ : puncturedPolydiscOpens ε → Y}
    (hψ : ContMDiff 𝓘(ℂ, Fin 2 → ℂ) 𝓘(ℂ, Fin 2 → ℂ) ω ψ)
    {c : ℂ} {θ : HolomorphicOneForm (Fin 2 → ℂ) (polydiscOpens ε)}
    (hdecomp : η.pullback hψ = c • dlogFirstCoord ε + restrictPolydisc ε θ)
    {ρ : ℝ} (hρ0 : 0 < ρ) (hρε : ρ < ε) {w₁ : ℂ} (hw₁ : ‖w₁‖ < ε) :
    iteratedIntegralList (ψ ∘ polydiscCircleLoop ε hρ0 hρε hw₁) [η] 1 = 2 * Real.pi * I * c := by
  have hpb := iteratedIntegralList_pullback hψ
    (isPiecewiseContMDiffOn_polydiscCircleLoop ε hρ0 hρε hw₁) [η] ⟨zero_le_one, le_rfl⟩
  simp only [List.map_cons, List.map_nil] at hpb
  rw [← hpb, iteratedIntegralList_polydiscCircleLoop_logDecomp ε hρ0 hρε hw₁ hdecomp]

/-- **Lasso loop residue theorem**: on a connected complex surface `Y`, if `η` pulls back along a
holomorphic map `ψ` on a punctured polydisc (`0 < ε`) to `c • dz₀ / z₀ + θ`, then for every
basepoint `y₀ : Y` there exists a piecewise-`C¹` loop `γ` at `y₀` with `∫_γ η = 2πi c`. -/
theorem exists_lasso_loop_eq_two_pi_I_mul
    {Y : Type*} [TopologicalSpace Y] [ChartedSpace (Fin 2 → ℂ) Y]
    [IsManifold 𝓘(ℂ, Fin 2 → ℂ) ω Y] [ConnectedSpace Y]
    (η : HolomorphicOneForm (Fin 2 → ℂ) Y) {ε : ℝ} (hε : 0 < ε)
    {ψ : puncturedPolydiscOpens ε → Y}
    (hψ : ContMDiff 𝓘(ℂ, Fin 2 → ℂ) 𝓘(ℂ, Fin 2 → ℂ) ω ψ)
    {c : ℂ} {θ : HolomorphicOneForm (Fin 2 → ℂ) (polydiscOpens ε)}
    (hdecomp : η.pullback hψ = c • dlogFirstCoord ε + restrictPolydisc ε θ)
    (y₀ : Y) :
    ∃ γ : ℝ → Y,
      TauCeti.Manifold.IsPiecewiseContMDiffOn 𝓘(ℝ, Fin 2 → ℂ) 1 γ 0 1 ∧
        γ 0 = y₀ ∧ γ 1 = y₀ ∧ iteratedIntegralList γ [η] 1 = 2 * Real.pi * I * c := by
  have : IsManifold 𝓘(ℝ, Fin 2 → ℂ) 1 Y :=
    (IsManifold.restrictScalars ℝ (inferInstance : IsManifold 𝓘(ℂ, Fin 2 → ℂ) ω Y)).of_le le_top
  have hρ0 : 0 < ε / 2 := half_pos hε
  have hρε : ε / 2 < ε := half_lt_self hε
  have hw₁ : ‖(0 : ℂ)‖ < ε := by simpa using hε
  let δ : ℝ → Y := ψ ∘ polydiscCircleLoop ε hρ0 hρε hw₁
  have hδ_pw : TauCeti.Manifold.IsPiecewiseContMDiffOn 𝓘(ℝ, Fin 2 → ℂ) 1 δ 0 1 :=
    isPiecewiseContMDiffOn_comp hψ (isPiecewiseContMDiffOn_polydiscCircleLoop ε hρ0 hρε hw₁)
  obtain ⟨α, hα_pw, hα0, hα1⟩ := exists_piecewiseContMDiffOn_path_of_connected
    (E := Fin 2 → ℂ) y₀ (δ 0)
  have hδ10 : δ 1 = δ 0 := by
    simp only [δ, Function.comp_apply, polydiscCircleLoop_zero, polydiscCircleLoop_one]
  have hjoin₂ : pathConcat α δ 1 = pathReverse α 0 := by
    rw [pathConcat_one, pathReverse_zero, hδ10, hα1]
  refine ⟨pathConcat (pathConcat α δ) (pathReverse α),
    isPiecewiseContMDiffOn_pathConcat (isPiecewiseContMDiffOn_pathConcat hα_pw hδ_pw hα1)
      (isPiecewiseContMDiffOn_pathReverse hα_pw) hjoin₂,
    by rw [pathConcat_zero, pathConcat_zero, hα0],
    by rw [pathConcat_one, pathReverse_one, hα0], ?_⟩
  have hcat1 := iteratedIntegralList_chen_concat
    (isPiecewiseContMDiffOn_pathConcat hα_pw hδ_pw hα1)
    (isPiecewiseContMDiffOn_pathReverse hα_pw) hjoin₂ [η]
  have hcat2 := iteratedIntegralList_chen_concat hα_pw hδ_pw hα1 [η]
  simp only [List.length_singleton, Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
    List.take_zero, List.take_succ_cons, List.drop_zero, List.drop_succ_cons,
    iteratedIntegralList_nil, one_mul, mul_one] at hcat1 hcat2
  rw [hcat1, hcat2, iteratedIntegralList_pathReverse_singleton hα_pw η,
    iteratedIntegralList_pushforward_polydiscCircleLoop η hψ hdecomp hρ0 hρε hw₁]
  ring

end LassoResidue

/-! ### 3. Local logarithmic derivative decomposition for holomorphic functions and ratios -/

section DlogNonvanishing

section GeneralManifold

variable {E Y : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
variable [TopologicalSpace Y] [ChartedSpace E Y] [IsManifold 𝓘(ℂ, E) ω Y]

/-- Logarithmic differential `du / u` of a nowhere-vanishing holomorphic function `u : Y → ℂ`,
defined as the pullback of `dlogOnPuncturedPlane ![0] 0`. -/
def dlogOfNonvanishing {u : Y → ℂ} (hu : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, ℂ) ω u)
    (hne : ∀ y, u y ≠ 0) : HolomorphicOneForm E Y :=
  (dlogOnPuncturedPlane (![0] : Fin 1 → ℂ) 0).pullback
    ((TauCeti.ContMDiff.subtypeVal_comp_iff (puncturedPlaneOpens (![0] : Fin 1 → ℂ))
      (fun y : Y ↦ ⟨u y, (mem_puncturedPlaneOpens_iff ![0] (u y)).mpr fun i ↦ by
        fin_cases i; exact hne y⟩)).mp hu)

@[simp, grind =] theorem dlogOfNonvanishing_apply {u : Y → ℂ}
    (hu : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, ℂ) ω u) (hne : ∀ y, u y ≠ 0)
    (y : Y) (v : TangentSpace 𝓘(ℂ, E) y) :
    dlogOfNonvanishing hu hne y v =
      (u y)⁻¹ * tangentSpaceCastModel 𝓘(ℂ, ℂ) (u y) (mfderiv 𝓘(ℂ, E) 𝓘(ℂ, ℂ) u y v) := by
  let φ : Y → puncturedPlaneOpens (![0] : Fin 1 → ℂ) :=
    fun z ↦ ⟨u z, (mem_puncturedPlaneOpens_iff ![0] (u z)).mpr fun i ↦ by
      fin_cases i; exact hne z⟩
  have hφ : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, ℂ) ω φ :=
    (TauCeti.ContMDiff.subtypeVal_comp_iff (puncturedPlaneOpens (![0] : Fin 1 → ℂ)) φ).mp hu
  have hmd1 : MDifferentiableAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ)
      (Subtype.val : puncturedPlaneOpens (![0] : Fin 1 → ℂ) → ℂ) (φ y) :=
    (contMDiff_subtype_val (I := 𝓘(ℂ, ℂ)) (n := ω)
      (U := puncturedPlaneOpens (![0] : Fin 1 → ℂ)) (φ y)).mdifferentiableAt (by simp)
  have hmd2 : MDifferentiableAt 𝓘(ℂ, E) 𝓘(ℂ, ℂ) φ y := (hφ y).mdifferentiableAt (by simp)
  rw [dlogOfNonvanishing, HolomorphicOneForm.pullback_apply, dlogOnPuncturedPlane_apply]
  change (u y - 0)⁻¹ * tangentSpaceCastModel 𝓘(ℂ, ℂ) (u y)
      (mfderiv 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) Subtype.val (φ y) (mfderiv 𝓘(ℂ, E) 𝓘(ℂ, ℂ) φ y v)) = _
  rw [sub_zero, ← ContinuousLinearMap.comp_apply, ← mfderiv_comp y hmd1 hmd2]
  rfl

omit [IsManifold 𝓘(ℂ, E) ω Y] in
private lemma scalar_mfderiv_eq_fderiv {u : Y → ℂ} (hu : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, ℂ) ω u)
    (y : Y) (v : TangentSpace 𝓘(ℂ, E) y) :
    tangentSpaceCastModel 𝓘(ℂ, ℂ) (u y) (mfderiv 𝓘(ℂ, E) 𝓘(ℂ, ℂ) u y v) =
      fderiv ℂ (u ∘ (extChartAt 𝓘(ℂ, E) y).symm) ((extChartAt 𝓘(ℂ, E) y) y)
        (tangentSpaceCastModel 𝓘(ℂ, E) y v) := by
  have hmd : MDifferentiableAt 𝓘(ℂ, E) 𝓘(ℂ, ℂ) u y := (hu y).mdifferentiableAt (by simp)
  rw [hmd.mfderiv]
  simp only [ContinuousLinearMap.comp_apply, modelWithCornersSelf_coe, range_id, fderivWithin_univ]
  rfl

private lemma scalar_chart_differentiableAt {u : Y → ℂ} (hu : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, ℂ) ω u)
    (y : Y) :
    DifferentiableAt ℂ (u ∘ (extChartAt 𝓘(ℂ, E) y).symm) ((extChartAt 𝓘(ℂ, E) y) y) := by
  have hcomp : ContDiffOn ℂ ω (u ∘ (extChartAt 𝓘(ℂ, E) y).symm) (extChartAt 𝓘(ℂ, E) y).target := by
    simpa [contMDiffOn_iff_contDiffOn] using hu.comp_contMDiffOn (contMDiffOn_extChartAt_symm y)
  exact (hcomp.differentiableOn WithTop.top_ne_zero _ (mem_extChartAt_target y)).differentiableAt
    ((isOpen_extChartAt_target y).mem_nhds (mem_extChartAt_target y))

/-- Extensional congruence for `dlogOfNonvanishing`. -/
theorem dlogOfNonvanishing_congr {u v : Y → ℂ}
    (hu : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, ℂ) ω u) (hne_u : ∀ y, u y ≠ 0)
    (hv : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, ℂ) ω v) (hne_v : ∀ y, v y ≠ 0)
    (huv : ∀ y, u y = v y) :
    dlogOfNonvanishing hu hne_u = dlogOfNonvanishing hv hne_v := by
  have heq : u = v := funext huv
  subst heq; rfl

/-- The logarithmic differential of a nonzero constant function is `0`. -/
@[simp] theorem dlogOfNonvanishing_const {c : ℂ} (hc : c ≠ 0) :
    dlogOfNonvanishing (E := E) (Y := Y) (contMDiff_const (c := c)) (fun _ ↦ hc) = 0 := by
  ext y v
  rw [dlogOfNonvanishing_apply, HolomorphicOneForm.zero_apply, zero_apply,
    scalar_mfderiv_eq_fderiv (u := fun _ : Y ↦ c) contMDiff_const y v]
  change c⁻¹ * fderiv ℂ (fun _ : E ↦ c) ((extChartAt 𝓘(ℂ, E) y) y)
      (tangentSpaceCastModel 𝓘(ℂ, E) y v) = 0
  simp

/-- Multiplicativity of `dlogOfNonvanishing`: `dlog(u * v) = dlog u + dlog v`. -/
theorem dlogOfNonvanishing_mul {u v : Y → ℂ}
    (hu : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, ℂ) ω u) (hne_u : ∀ y, u y ≠ 0)
    (hv : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, ℂ) ω v) (hne_v : ∀ y, v y ≠ 0) :
    dlogOfNonvanishing (hu.mul hv) (fun y ↦ mul_ne_zero (hne_u y) (hne_v y)) =
      dlogOfNonvanishing hu hne_u + dlogOfNonvanishing hv hne_v := by
  ext y w
  rw [HolomorphicOneForm.add_apply, add_apply,
    dlogOfNonvanishing_apply, dlogOfNonvanishing_apply, dlogOfNonvanishing_apply,
    scalar_mfderiv_eq_fderiv (hu.mul hv) y w,
    scalar_mfderiv_eq_fderiv hu y w, scalar_mfderiv_eq_fderiv hv y w]
  let e := extChartAt 𝓘(ℂ, E) y
  have hdu := (scalar_chart_differentiableAt hu y).hasFDerivAt
  have hdv := (scalar_chart_differentiableAt hv y).hasFDerivAt
  have hdmul : fderiv ℂ ((u * v) ∘ e.symm) (e y) =
      u y • fderiv ℂ (v ∘ e.symm) (e y) + v y • fderiv ℂ (u ∘ e.symm) (e y) := by
    have hcomp : (u * v) ∘ e.symm = (u ∘ e.symm) * (v ∘ e.symm) := rfl
    rw [hcomp]
    simpa [Function.comp_def, e] using (hdu.mul hdv).fderiv
  rw [hdmul]
  simp only [Pi.mul_apply, add_apply, smul_apply, smul_eq_mul]
  field_simp [hne_u y, hne_v y]
  ring

/-- Quotient rule for `dlogOfNonvanishing`: `dlog(u / v) = dlog u - dlog v`. -/
theorem dlogOfNonvanishing_div {u v : Y → ℂ}
    (hu : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, ℂ) ω u) (hne_u : ∀ y, u y ≠ 0)
    (hv : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, ℂ) ω v) (hne_v : ∀ y, v y ≠ 0) :
    dlogOfNonvanishing (hu.div₀ hv hne_v) (fun y ↦ div_ne_zero (hne_u y) (hne_v y)) =
      dlogOfNonvanishing hu hne_u - dlogOfNonvanishing hv hne_v := by
  have hmul : dlogOfNonvanishing ((hu.div₀ hv hne_v).mul hv)
      (fun y ↦ mul_ne_zero (div_ne_zero (hne_u y) (hne_v y)) (hne_v y)) =
      dlogOfNonvanishing (hu.div₀ hv hne_v) (fun y ↦ div_ne_zero (hne_u y) (hne_v y)) +
        dlogOfNonvanishing hv hne_v :=
    dlogOfNonvanishing_mul (hu.div₀ hv hne_v) _ hv hne_v
  have heq : dlogOfNonvanishing ((hu.div₀ hv hne_v).mul hv)
      (fun y ↦ mul_ne_zero (div_ne_zero (hne_u y) (hne_v y)) (hne_v y)) =
      dlogOfNonvanishing hu hne_u :=
    dlogOfNonvanishing_congr _ _ hu hne_u fun y ↦ div_mul_cancel₀ (u y) (hne_v y)
  exact eq_sub_of_add_eq (hmul.symm.trans heq)

/-- Power rule for `dlogOfNonvanishing`: `dlog(u ^ n) = n • dlog u`. -/
theorem dlogOfNonvanishing_pow {u : Y → ℂ}
    (hu : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, ℂ) ω u) (hne : ∀ y, u y ≠ 0) (n : ℕ) :
    dlogOfNonvanishing (hu.pow n) (fun y ↦ pow_ne_zero n (hne y)) =
      (n : ℂ) • dlogOfNonvanishing hu hne := by
  induction n with
  | zero =>
    calc dlogOfNonvanishing (hu.pow 0) (fun y ↦ pow_ne_zero 0 (hne y))
        = dlogOfNonvanishing (E := E) (Y := Y) (contMDiff_const (c := (1 : ℂ)))
            (fun _ ↦ one_ne_zero) :=
          dlogOfNonvanishing_congr _ _ _ _ fun y ↦ by simp
      _ = 0 := dlogOfNonvanishing_const one_ne_zero
      _ = ((0 : ℕ) : ℂ) • dlogOfNonvanishing hu hne := by simp
  | succ k ih =>
    calc dlogOfNonvanishing (hu.pow (k + 1)) (fun y ↦ pow_ne_zero (k + 1) (hne y))
        = dlogOfNonvanishing ((hu.pow k).mul hu)
            (fun y ↦ mul_ne_zero (pow_ne_zero k (hne y)) (hne y)) :=
          dlogOfNonvanishing_congr _ _ _ _ fun y ↦ by simp [pow_succ]
      _ = dlogOfNonvanishing (hu.pow k) (fun y ↦ pow_ne_zero k (hne y)) +
            dlogOfNonvanishing hu hne :=
          dlogOfNonvanishing_mul (hu.pow k) _ hu hne
      _ = (k : ℂ) • dlogOfNonvanishing hu hne + dlogOfNonvanishing hu hne := by rw [ih]
      _ = ((k + 1 : ℕ) : ℂ) • dlogOfNonvanishing hu hne := by
          push_cast; rw [add_smul, one_smul]

/-- Pullback naturality of `dlogOfNonvanishing`. -/
theorem dlogOfNonvanishing_pullback {F Z : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    [TopologicalSpace Z] [ChartedSpace F Z] [IsManifold 𝓘(ℂ, F) ω Z]
    {φ : Y → Z} (hφ : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, F) ω φ)
    {u : Z → ℂ} (hu : ContMDiff 𝓘(ℂ, F) 𝓘(ℂ, ℂ) ω u) (hne : ∀ z, u z ≠ 0) :
    (dlogOfNonvanishing hu hne).pullback hφ =
      dlogOfNonvanishing (hu.comp hφ) (fun y ↦ hne (φ y)) := by
  rw [dlogOfNonvanishing, ← HolomorphicOneForm.pullback_comp]
  rfl

/-- Pullback of `dz / (z - σ_k)` along a holomorphic map `φ` satisfying `φ(y) - σ_k = f(y) / g(y)`
with nonvanishing holomorphic `f, g` decomposes as `df / f - dg / g`. -/
theorem dlogOnPuncturedPlane_pullback_ratio {m : ℕ} {σ : Fin m → ℂ} (k : Fin m)
    {φ : Y → puncturedPlaneOpens σ} (hφ : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, ℂ) ω φ)
    {f g : Y → ℂ} (hf : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, ℂ) ω f) (hf_ne : ∀ y, f y ≠ 0)
    (hg : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, ℂ) ω g) (hg_ne : ∀ y, g y ≠ 0)
    (hratio : ∀ y, (φ y).1 - σ k = f y / g y) :
    (dlogOnPuncturedPlane σ k).pullback hφ =
      dlogOfNonvanishing hf hf_ne - dlogOfNonvanishing hg hg_ne := by
  have hval : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, ℂ) ω (Subtype.val ∘ φ) :=
    (TauCeti.ContMDiff.subtypeVal_comp_iff (puncturedPlaneOpens σ) φ).mpr hφ
  have hsub : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, ℂ) ω (fun y ↦ (φ y).1 - σ k) :=
    hval.sub contMDiff_const
  have hsub_ne : ∀ y, (φ y).1 - σ k ≠ 0 := fun y ↦
    sub_ne_zero.mpr ((mem_puncturedPlaneOpens_iff σ (φ y).1).mp (φ y).2 k)
  have hpb : (dlogOnPuncturedPlane σ k).pullback hφ = dlogOfNonvanishing hsub hsub_ne := by
    ext y v
    have hmd1 : MDifferentiableAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ)
        (Subtype.val : puncturedPlaneOpens σ → ℂ) (φ y) :=
      (contMDiff_subtype_val (I := 𝓘(ℂ, ℂ)) (n := ω)
        (U := puncturedPlaneOpens σ) (φ y)).mdifferentiableAt (by simp)
    have hmd2 : MDifferentiableAt 𝓘(ℂ, E) 𝓘(ℂ, ℂ) φ y := (hφ y).mdifferentiableAt (by simp)
    rw [HolomorphicOneForm.pullback_apply, dlogOnPuncturedPlane_apply, dlogOfNonvanishing_apply,
      ← ContinuousLinearMap.comp_apply, ← mfderiv_comp y hmd1 hmd2]
    have h1 := scalar_mfderiv_eq_fderiv hval y v
    have h2 := scalar_mfderiv_eq_fderiv hsub y v
    change ((φ y).1 - σ k)⁻¹ * tangentSpaceCastModel 𝓘(ℂ, ℂ) ((Subtype.val ∘ φ) y)
        (mfderiv 𝓘(ℂ, E) 𝓘(ℂ, ℂ) (Subtype.val ∘ φ) y v) = _
    rw [h1, h2]
    congr 1
    let e := extChartAt 𝓘(ℂ, E) y
    have hfc : ((fun z ↦ (φ z).1 - σ k) ∘ e.symm) =
        fun w ↦ ((Subtype.val ∘ φ) ∘ e.symm) w - σ k := rfl
    rw [hfc, fderiv_sub_const]
  rw [hpb, dlogOfNonvanishing_congr hsub hsub_ne (hf.div₀ hg hg_ne)
      (fun y ↦ div_ne_zero (hf_ne y) (hg_ne y)) hratio,
    dlogOfNonvanishing_div hf hf_ne hg hg_ne]

end GeneralManifold

/-- On a punctured polydisc, `dlog(z₀^a · u(z)) = a · dz₀ / z₀ + dlog u`. -/
theorem dlogOfNonvanishing_firstCoord_pow_mul {ε : ℝ} {a : ℕ}
    {u : polydiscOpens ε → ℂ} (hu : ContMDiff 𝓘(ℂ, Fin 2 → ℂ) 𝓘(ℂ, ℂ) ω u)
    (hu_ne : ∀ z, u z ≠ 0)
    {h : puncturedPolydiscOpens ε → ℂ} (hh : ContMDiff 𝓘(ℂ, Fin 2 → ℂ) 𝓘(ℂ, ℂ) ω h)
    (hh_ne : ∀ z, h z ≠ 0)
    (hfac : ∀ z : puncturedPolydiscOpens ε, h z = (z.1 0) ^ a * u ⟨z.1, z.2.1, z.2.2.2⟩) :
    dlogOfNonvanishing hh hh_ne =
      (a : ℂ) • dlogFirstCoord ε + restrictPolydisc ε (dlogOfNonvanishing hu hu_ne) := by
  let z0 : puncturedPolydiscOpens ε → ℂ := fun z ↦ z.1 0
  have hz0 : ContMDiff 𝓘(ℂ, Fin 2 → ℂ) 𝓘(ℂ, ℂ) ω z0 :=
    ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 ↦ ℂ) 0).contDiff.contMDiff).comp
      (contMDiff_subtype_val (I := 𝓘(ℂ, Fin 2 → ℂ)) (n := ω) (U := puncturedPolydiscOpens ε))
  have hz0_ne : ∀ z : puncturedPolydiscOpens ε, z0 z ≠ 0 := fun z ↦ z.2.2.1
  have hu' : ContMDiff 𝓘(ℂ, Fin 2 → ℂ) 𝓘(ℂ, ℂ) ω (u ∘ puncturedPolydiscIncl ε) :=
    hu.comp (contMDiff_puncturedPolydiscIncl ε)
  have hu'_ne : ∀ z : puncturedPolydiscOpens ε, (u ∘ puncturedPolydiscIncl ε) z ≠ 0 :=
    fun z ↦ hu_ne ⟨z.1, z.2.1, z.2.2.2⟩
  have hdz0 : dlogOfNonvanishing hz0 hz0_ne = dlogFirstCoord ε := rfl
  calc dlogOfNonvanishing hh hh_ne
      = dlogOfNonvanishing ((hz0.pow a).mul hu')
          (fun z ↦ mul_ne_zero (pow_ne_zero a (hz0_ne z)) (hu'_ne z)) :=
        dlogOfNonvanishing_congr hh hh_ne _ _ hfac
    _ = dlogOfNonvanishing (hz0.pow a) (fun z ↦ pow_ne_zero a (hz0_ne z)) +
          dlogOfNonvanishing hu' hu'_ne :=
        dlogOfNonvanishing_mul (hz0.pow a) _ hu' hu'_ne
    _ = (a : ℂ) • dlogFirstCoord ε +
          restrictPolydisc ε (dlogOfNonvanishing hu hu_ne) := by
        rw [dlogOfNonvanishing_pow hz0 hz0_ne a, hdz0, restrictPolydisc,
          dlogOfNonvanishing_pullback (contMDiff_puncturedPolydiscIncl ε) hu hu_ne]

/-- Local logarithmic derivative decomposition of a ratio `(z₀^a u) / (z₀^b v)` on a punctured
polydisc, exhibiting residue `a - b ∈ ℤ` and holomorphic remainder `du / u - dv / v`. -/
theorem dlog_ratio_polydisc_decomp {ε : ℝ} {a b : ℕ}
    {u v : polydiscOpens ε → ℂ}
    (hu : ContMDiff 𝓘(ℂ, Fin 2 → ℂ) 𝓘(ℂ, ℂ) ω u) (hu_ne : ∀ z, u z ≠ 0)
    (hv : ContMDiff 𝓘(ℂ, Fin 2 → ℂ) 𝓘(ℂ, ℂ) ω v) (hv_ne : ∀ z, v z ≠ 0)
    {f g : puncturedPolydiscOpens ε → ℂ}
    (hf : ContMDiff 𝓘(ℂ, Fin 2 → ℂ) 𝓘(ℂ, ℂ) ω f) (hf_ne : ∀ z, f z ≠ 0)
    (hg : ContMDiff 𝓘(ℂ, Fin 2 → ℂ) 𝓘(ℂ, ℂ) ω g) (hg_ne : ∀ z, g z ≠ 0)
    (hfac_f : ∀ z : puncturedPolydiscOpens ε, f z = (z.1 0) ^ a * u ⟨z.1, z.2.1, z.2.2.2⟩)
    (hfac_g : ∀ z : puncturedPolydiscOpens ε, g z = (z.1 0) ^ b * v ⟨z.1, z.2.1, z.2.2.2⟩) :
    dlogOfNonvanishing hf hf_ne - dlogOfNonvanishing hg hg_ne =
      (((a : ℤ) - (b : ℤ) : ℤ) : ℂ) • dlogFirstCoord ε +
        restrictPolydisc ε (dlogOfNonvanishing hu hu_ne - dlogOfNonvanishing hv hv_ne) := by
  rw [dlogOfNonvanishing_firstCoord_pow_mul hu hu_ne hf hf_ne hfac_f,
    dlogOfNonvanishing_firstCoord_pow_mul hv hv_ne hg hg_ne hfac_g,
    restrictPolydisc_sub]
  push_cast
  module

end DlogNonvanishing

/-! ### 4. Liouville vanishing on `OnePoint ℂ` and `ℙ ℂ (Fin 3 → ℂ) \ F` -/

section LiouvilleVanishing

private lemma onePoint_extChartAt_symm_coe (z : ℂ) :
    (extChartAt 𝓘(ℂ, ℂ) ((0 : ℂ) : OnePoint ℂ)).symm z = (z : OnePoint ℂ) := by
  simp [extChartAt, OnePoint.chartAt_coe]

private lemma onePoint_extChartAt_symm_infty (w : ℂ) :
    (extChartAt 𝓘(ℂ, ℂ) (∞ : OnePoint ℂ)).symm w = OnePoint.invChart.symm w := by
  simp [extChartAt, OnePoint.chartAt_infty]

private lemma onePoint_inChartAt_coe_eq_apply (η : HolomorphicOneForm ℂ (OnePoint ℂ)) (z : ℂ) :
    η.inChartAt ((0 : ℂ) : OnePoint ℂ) z 1 =
      η (z : OnePoint ℂ) ((tangentSpaceCastModel 𝓘(ℂ, ℂ) (z : OnePoint ℂ)).symm 1) := by
  let p0 : OnePoint ℂ := ((0 : ℂ) : OnePoint ℂ)
  have hsymm0 : ((extChartAt 𝓘(ℂ, ℂ) p0).symm : ℂ → OnePoint ℂ) = ((↑) : ℂ → OnePoint ℂ) :=
    funext onePoint_extChartAt_symm_coe
  have hmd : MDifferentiableAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) (extChartAt 𝓘(ℂ, ℂ) p0).symm z := by
    rw [hsymm0]; exact (OnePoint.contMDiff_coe z).mdifferentiableAt (by simp)
  have hderiv_id : mfderiv 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ)
      (extChartAt 𝓘(ℂ, ℂ) p0).symm z ((tangentSpaceCastModel 𝓘(ℂ, ℂ) z).symm 1) =
      (tangentSpaceCastModel 𝓘(ℂ, ℂ) ((extChartAt 𝓘(ℂ, ℂ) p0).symm z)).symm 1 := by
    rw [hmd.mfderiv]
    simp only [ContinuousLinearMap.comp_apply, modelWithCornersSelf_coe, range_id,
      fderivWithin_univ]
    have hwid : writtenInExtChartAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) z (extChartAt 𝓘(ℂ, ℂ) p0).symm = id := by
      funext u; simp [writtenInExtChartAt, extChartAt, p0, OnePoint.chartAt_coe]
    change (tangentSpaceCastModel 𝓘(ℂ, ℂ) ((extChartAt 𝓘(ℂ, ℂ) p0).symm z)).symm
        (fderiv ℂ (writtenInExtChartAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) z
          (extChartAt 𝓘(ℂ, ℂ) p0).symm) z 1) = _
    rw [hwid, fderiv_id]; rfl
  have hcast : ∀ {a b : OnePoint ℂ} (_ : a = b),
      η a ((tangentSpaceCastModel 𝓘(ℂ, ℂ) a).symm 1) =
        η b ((tangentSpaceCastModel 𝓘(ℂ, ℂ) b).symm 1) := by rintro a _ rfl; rfl
  change η ((extChartAt 𝓘(ℂ, ℂ) p0).symm z) (mfderiv 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ)
      (extChartAt 𝓘(ℂ, ℂ) p0).symm z ((tangentSpaceCastModel 𝓘(ℂ, ℂ) z).symm 1)) = _
  rw [hderiv_id]; exact hcast (onePoint_extChartAt_symm_coe z)

private lemma onePoint_inChartAt_infty_zero_eq_apply (η : HolomorphicOneForm ℂ (OnePoint ℂ)) :
    η.inChartAt (∞ : OnePoint ℂ) 0 1 =
      η (∞ : OnePoint ℂ) ((tangentSpaceCastModel 𝓘(ℂ, ℂ) (∞ : OnePoint ℂ)).symm 1) := by
  let pinf : OnePoint ℂ := (∞ : OnePoint ℂ)
  have hsymm_inf : ((extChartAt 𝓘(ℂ, ℂ) pinf).symm : ℂ → OnePoint ℂ) =
      (OnePoint.invChart.symm : ℂ → OnePoint ℂ) := funext onePoint_extChartAt_symm_infty
  have hmd : MDifferentiableAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) (extChartAt 𝓘(ℂ, ℂ) pinf).symm 0 := by
    rw [hsymm_inf]; exact (OnePoint.contMDiff_invChart_symm 0).mdifferentiableAt (by simp)
  have hderiv_id : mfderiv 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ)
      (extChartAt 𝓘(ℂ, ℂ) pinf).symm 0 ((tangentSpaceCastModel 𝓘(ℂ, ℂ) 0).symm 1) =
      (tangentSpaceCastModel 𝓘(ℂ, ℂ) ((extChartAt 𝓘(ℂ, ℂ) pinf).symm 0)).symm 1 := by
    rw [hmd.mfderiv]
    simp only [ContinuousLinearMap.comp_apply, modelWithCornersSelf_coe, range_id,
      fderivWithin_univ]
    have hwid : writtenInExtChartAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) 0 (extChartAt 𝓘(ℂ, ℂ) pinf).symm = id := by
      funext u
      simp only [writtenInExtChartAt, extChartAt, pinf, OnePoint.chartAt_infty,
        OpenPartialHomeomorph.extend_coe, OpenPartialHomeomorph.extend_coe_symm,
        modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, Function.comp_apply, id_eq,
        OnePoint.invChart_symm_zero, chartAt_self_eq, OpenPartialHomeomorph.refl_symm,
        OpenPartialHomeomorph.refl_apply]
      exact (OnePoint.invChart (𝕜 := ℂ)).right_inv (by rw [OnePoint.invChart_target]; trivial)
    change (tangentSpaceCastModel 𝓘(ℂ, ℂ) ((extChartAt 𝓘(ℂ, ℂ) pinf).symm 0)).symm
        (fderiv ℂ (writtenInExtChartAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) 0
          (extChartAt 𝓘(ℂ, ℂ) pinf).symm) 0 1) = _
    rw [hwid, fderiv_id]; rfl
  have hpt : (extChartAt 𝓘(ℂ, ℂ) pinf).symm 0 = pinf := by
    rw [onePoint_extChartAt_symm_infty, OnePoint.invChart_symm_zero]
  have hcast : ∀ {a b : OnePoint ℂ} (_ : a = b),
      η a ((tangentSpaceCastModel 𝓘(ℂ, ℂ) a).symm 1) =
        η b ((tangentSpaceCastModel 𝓘(ℂ, ℂ) b).symm 1) := by rintro a _ rfl; rfl
  change η ((extChartAt 𝓘(ℂ, ℂ) pinf).symm 0) (mfderiv 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ)
      (extChartAt 𝓘(ℂ, ℂ) pinf).symm 0 ((tangentSpaceCastModel 𝓘(ℂ, ℂ) 0).symm 1)) = _
  rw [hderiv_id]; exact hcast hpt

private lemma onePoint_inChartAt_transition (η : HolomorphicOneForm ℂ (OnePoint ℂ))
    {z : ℂ} (hz : z ≠ 0) :
    η.inChartAt ((0 : ℂ) : OnePoint ℂ) z 1 =
      (-(z ^ 2)⁻¹) * η.inChartAt (∞ : OnePoint ℂ) z⁻¹ 1 := by
  let p0 : OnePoint ℂ := ((0 : ℂ) : OnePoint ℂ)
  let pinf : OnePoint ℂ := (∞ : OnePoint ℂ)
  have hsymm_inf : ((extChartAt 𝓘(ℂ, ℂ) pinf).symm : ℂ → OnePoint ℂ) =
      (OnePoint.invChart.symm : ℂ → OnePoint ℂ) := funext onePoint_extChartAt_symm_infty
  have hev : (extChartAt 𝓘(ℂ, ℂ) p0).symm =ᶠ[𝓝 z]
      (extChartAt 𝓘(ℂ, ℂ) pinf).symm ∘ (fun u : ℂ ↦ u⁻¹) := by
    filter_upwards [isOpen_ne.mem_nhds hz] with u hu
    simp only [Function.comp_apply, onePoint_extChartAt_symm_coe, onePoint_extChartAt_symm_infty,
      p0, pinf]
    rw [OnePoint.invChart_symm_of_ne_zero (inv_ne_zero hu), inv_inv]
  have hmd_inv : MDifferentiableAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) (extChartAt 𝓘(ℂ, ℂ) pinf).symm z⁻¹ := by
    rw [hsymm_inf]; exact (OnePoint.contMDiff_invChart_symm z⁻¹).mdifferentiableAt (by simp)
  have hmd_rec : MDifferentiableAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) (fun u : ℂ ↦ u⁻¹) z :=
    (hasDerivAt_inv hz).differentiableAt.mdifferentiableAt
  have hpt : (extChartAt 𝓘(ℂ, ℂ) p0).symm z = (extChartAt 𝓘(ℂ, ℂ) pinf).symm z⁻¹ := by
    simp only [onePoint_extChartAt_symm_coe, onePoint_extChartAt_symm_infty, p0, pinf]
    rw [OnePoint.invChart_symm_of_ne_zero (inv_ne_zero hz), inv_inv]
  have hrec_deriv : mfderiv 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) (fun u : ℂ ↦ u⁻¹) z
      ((tangentSpaceCastModel 𝓘(ℂ, ℂ) z).symm 1) =
      (-(z ^ 2)⁻¹) • ((tangentSpaceCastModel 𝓘(ℂ, ℂ) z⁻¹).symm 1) := by
    have hfderiv : fderiv ℂ (fun u : ℂ ↦ u⁻¹) z =
        ContinuousLinearMap.toSpanSingleton ℂ (-(z ^ 2)⁻¹) :=
      (hasDerivAt_inv hz).hasFDerivAt.fderiv
    rw [mfderiv_eq_fderiv, hfderiv]
    apply (tangentSpaceCastModel 𝓘(ℂ, ℂ) z⁻¹).injective
    change (1 : ℂ) * (-(z ^ 2)⁻¹) = (-(z ^ 2)⁻¹) * 1; ring
  have hcast : ∀ {a b : OnePoint ℂ} (_ : a = b) (u : TangentSpace 𝓘(ℂ, ℂ) a),
      η a u = η b (tangentSpaceCast 𝓘(ℂ, ℂ) a b u) := by rintro a _ rfl u; rfl
  have hcancel : ∀ {a b : OnePoint ℂ} (u : TangentSpace 𝓘(ℂ, ℂ) a),
      tangentSpaceCast 𝓘(ℂ, ℂ) b a (tangentSpaceCast 𝓘(ℂ, ℂ) a b u) = u := fun _ ↦ rfl
  change η ((extChartAt 𝓘(ℂ, ℂ) p0).symm z)
      (mfderiv 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) (extChartAt 𝓘(ℂ, ℂ) p0).symm z
        ((tangentSpaceCastModel 𝓘(ℂ, ℂ) z).symm 1)) = _
  rw [hcast hpt, hev.mfderiv_eq]
  change η ((extChartAt 𝓘(ℂ, ℂ) pinf).symm z⁻¹)
      (tangentSpaceCast 𝓘(ℂ, ℂ) ((extChartAt 𝓘(ℂ, ℂ) p0).symm z)
        ((extChartAt 𝓘(ℂ, ℂ) pinf).symm z⁻¹)
        (tangentSpaceCast 𝓘(ℂ, ℂ) ((extChartAt 𝓘(ℂ, ℂ) pinf).symm z⁻¹)
          ((extChartAt 𝓘(ℂ, ℂ) p0).symm z)
          (mfderiv 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ((extChartAt 𝓘(ℂ, ℂ) pinf).symm ∘ fun u : ℂ ↦ u⁻¹) z
            ((tangentSpaceCastModel 𝓘(ℂ, ℂ) z).symm 1)))) = _
  rw [hcancel, mfderiv_comp z hmd_inv hmd_rec, ContinuousLinearMap.comp_apply, hrec_deriv,
    map_smul, map_smul, smul_eq_mul]; rfl

/-- Every global holomorphic `1`-form on the Riemann sphere `OnePoint ℂ` vanishes identically. -/
theorem holomorphicOneForm_onePoint_eq_zero (η : HolomorphicOneForm ℂ (OnePoint ℂ)) : η = 0 := by
  let p0 : OnePoint ℂ := ((0 : ℂ) : OnePoint ℂ)
  let pinf : OnePoint ℂ := (∞ : OnePoint ℂ)
  let f : ℂ → ℂ := fun z ↦ η.inChartAt p0 z 1
  let g : ℂ → ℂ := fun w ↦ η.inChartAt pinf w 1
  have htarget0 : (extChartAt 𝓘(ℂ, ℂ) p0).target = Set.univ := by
    simp [extChartAt, p0, OnePoint.chartAt_coe]
  have htarget_inf : (extChartAt 𝓘(ℂ, ℂ) pinf).target = Set.univ := by
    simp [extChartAt, pinf, OnePoint.chartAt_infty]
  have hf_diff : Differentiable ℂ f :=
    ((contDiffOn_univ.mp (htarget0 ▸ η.contDiffOn_chartExpr p0)).clm_apply
      contDiff_const).differentiable (by simp)
  have hg_cont : Continuous g :=
    ((contDiffOn_univ.mp (htarget_inf ▸ η.contDiffOn_chartExpr pinf)).clm_apply
      contDiff_const).continuous
  have hlim : Tendsto f (cocompact ℂ) (𝓝 0) := by
    rw [← Metric.cobounded_eq_cocompact]
    have hinv : Tendsto (fun z : ℂ ↦ z⁻¹) (Bornology.cobounded ℂ) (𝓝 0) := tendsto_inv₀_cobounded
    have hsq : Tendsto (fun z : ℂ ↦ -(z ^ 2)⁻¹) (Bornology.cobounded ℂ) (𝓝 0) :=
      (by simpa using (hinv.mul hinv).neg :
        Tendsto (fun z : ℂ ↦ -(z⁻¹ * z⁻¹)) (Bornology.cobounded ℂ) (𝓝 0)).congr
        fun z ↦ by rw [← mul_inv, ← sq]
    have hprod : Tendsto (fun z : ℂ ↦ -(z ^ 2)⁻¹ * g z⁻¹) (Bornology.cobounded ℂ) (𝓝 0) := by
      simpa using hsq.mul (hg_cont.continuousAt.tendsto.comp hinv)
    refine hprod.congr' ?_
    filter_upwards [Bornology.eventually_ne_cobounded (0 : ℂ)] with z hz
    exact (onePoint_inChartAt_transition η hz).symm
  have hf_zero (z : ℂ) : f z = 0 := congrFun (hf_diff.eq_const_of_tendsto_cocompact hlim) z
  have hvanish (x : OnePoint ℂ) (hx : η x ((tangentSpaceCastModel 𝓘(ℂ, ℂ) x).symm 1) = 0)
      (v : TangentSpace 𝓘(ℂ, ℂ) x) : η x v = 0 := by
    have hv : v = (tangentSpaceCastModel 𝓘(ℂ, ℂ) x v) • (tangentSpaceCastModel 𝓘(ℂ, ℂ) x).symm 1 :=
      (tangentSpaceCastModel 𝓘(ℂ, ℂ) x).injective (by simp)
    rw [hv, map_smul, hx, smul_zero]
  have hcoeff_coe (z : ℂ) (v : TangentSpace 𝓘(ℂ, ℂ) (z : OnePoint ℂ)) : η (z : OnePoint ℂ) v = 0 :=
    hvanish (z : OnePoint ℂ) ((onePoint_inChartAt_coe_eq_apply η z).symm.trans (hf_zero z)) v
  have hg_zero : g 0 = 0 := by
    have hgw {w : ℂ} (hw : w ≠ 0) : g w = 0 := by
      have hpt : (extChartAt 𝓘(ℂ, ℂ) pinf).symm w = ((w⁻¹ : ℂ) : OnePoint ℂ) := by
        rw [onePoint_extChartAt_symm_infty, OnePoint.invChart_symm_of_ne_zero hw]
      have hcast : ∀ {a b : OnePoint ℂ} (_ : a = b) (u : TangentSpace 𝓘(ℂ, ℂ) a),
          η a u = η b (tangentSpaceCast 𝓘(ℂ, ℂ) a b u) := by rintro a _ rfl u; rfl
      change η ((extChartAt 𝓘(ℂ, ℂ) pinf).symm w) _ = 0
      rw [hcast hpt]; exact hcoeff_coe w⁻¹ _
    have hreal : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have htend : Tendsto (fun n : ℕ ↦ ((((n : ℝ) + 1)⁻¹ : ℝ) : ℂ)) atTop (𝓝 0) := by
      simpa only [Function.comp_def, Complex.ofReal_zero] using
        (Complex.continuous_ofReal.tendsto (0 : ℝ)).comp hreal
    have hseq : Tendsto (fun n : ℕ ↦ g ((((n : ℝ) + 1)⁻¹ : ℝ) : ℂ)) atTop (𝓝 (g 0)) :=
      hg_cont.continuousAt.tendsto.comp htend
    have hseq0 : (fun n : ℕ ↦ g ((((n : ℝ) + 1)⁻¹ : ℝ) : ℂ)) = fun _ ↦ 0 := funext fun n ↦
      hgw (Complex.ofReal_ne_zero.mpr (inv_ne_zero (by positivity)))
    rw [hseq0] at hseq
    exact tendsto_nhds_unique hseq tendsto_const_nhds
  apply HolomorphicOneForm.ext; intro x; apply ContinuousLinearMap.ext; intro v
  rw [HolomorphicOneForm.zero_apply]; change η x v = 0
  induction x using OnePoint.rec with
  | coe z => exact hcoeff_coe z v
  | infty =>
    exact hvanish pinf ((onePoint_inChartAt_infty_zero_eq_apply η).symm.trans hg_zero) v

private lemma contMDiff_projLineEmbed (f : (Fin 2 → ℂ) →ₗ[ℂ] (Fin 3 → ℂ))
    (hf : Function.Injective f) :
    ContMDiff 𝓘(ℂ, Fin 1 → ℂ) 𝓘(ℂ, Fin 2 → ℂ) ω (Projectivization.map f hf) := fun x ↦ by
  obtain ⟨k, hk⟩ := Projectivization.exists_mem_affineOpen x
  let G : (Fin 1 → ℂ) → Fin 3 → ℂ := fun z ↦ f (Fin.insertNth (α := fun _ ↦ ℂ) k 1 z)
  have hG : ContMDiff 𝓘(ℂ, Fin 1 → ℂ) 𝓘(ℂ, Fin 3 → ℂ) ω G :=
    (f.toContinuousLinearMap.contDiff.comp
      ((contDiff_const (c := (1 : ℂ))).finInsertNth (F := fun _ ↦ ℂ) k contDiff_id)).contMDiff
  have hck := (Projectivization.contMDiffOn_affineChart k ω).contMDiffAt
    ((Projectivization.isOpen_affineOpen k).mem_nhds hk)
  let F := G ∘ Projectivization.affineChart k
  have hF : ContMDiffAt 𝓘(ℂ, Fin 1 → ℂ) 𝓘(ℂ, Fin 3 → ℂ) ω F x := hG.contMDiffAt.comp x hck
  have hFx_ne : F x ≠ 0 := (map_ne_zero_iff f hf).mpr (Fin.insertNth_one_ne_zero k _)
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hFx_ne
  have hc (a : Fin 3) : ContMDiffAt 𝓘(ℂ, Fin 1 → ℂ) 𝓘(ℂ, ℂ) ω (fun y ↦ F y a) x :=
    ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 3 ↦ ℂ) a).contDiff.contMDiff.contMDiffAt
      ).comp x hF
  have hR : ContMDiffAt 𝓘(ℂ, Fin 1 → ℂ) 𝓘(ℂ, Fin 2 → ℂ) ω
      (fun y (a : Fin 2) ↦ F y (j.succAbove a) / F y j) x :=
    contMDiffAt_pi_module_iff.mpr fun a ↦ (hc (j.succAbove a)).div₀ (hc j) hj
  refine (((Projectivization.contMDiff_affineChart_symm j ω).contMDiffAt).comp x
    hR).congr_of_eventuallyEq ?_
  filter_upwards [Filter.inter_mem ((Projectivization.isOpen_affineOpen k).mem_nhds hk)
    ((hc j).continuousAt.preimage_mem_nhds (isOpen_compl_singleton.mem_nhds hj))] with y ⟨hyk, hyj⟩
  have hmk_k : Projectivization.mk ℂ
      (Fin.insertNth (α := fun _ ↦ ℂ) k 1 (Projectivization.affineChart k y))
      (Fin.insertNth_one_ne_zero k _) = y := by
    rw [← Projectivization.affineChart_symm_apply]
    exact (Projectivization.affineChart k).left_inv (by rwa [Projectivization.affineChart_source])
  have hFy_ne : F y ≠ 0 := (map_ne_zero_iff f hf).mpr (Fin.insertNth_one_ne_zero k _)
  have hmap_y : Projectivization.map f hf y = Projectivization.mk ℂ (F y) hFy_ne := by
    conv_lhs => rw [← hmk_k]
    simp [Projectivization.map_mk, F, G]
  have hmk_j := Projectivization.affineChart_mk j (hv := hFy_ne)
  simp only [Function.comp_apply, hmap_y, ← hmk_j]
  exact ((Projectivization.affineChart j).left_inv
    (by rw [Projectivization.affineChart_source, Projectivization.mk_mem_affineOpen_iff];
        exact hyj)).symm

private lemma projPlane_pullback_affine_vanish_along_dir
    {F : Set (ℙ ℂ (Fin 3 → ℂ))} (hF : F.Finite)
    (η : HolomorphicOneForm (Fin 2 → ℂ)
      (⟨Fᶜ, hF.isClosed.isOpen_compl⟩ : TopologicalSpace.Opens (ℙ ℂ (Fin 3 → ℂ))))
    (i : Fin 3) {a w : Fin 2 → ℂ} (hw0 : w 0 = 1)
    (haW : (Projectivization.affineChart i).symm a ∈ Fᶜ)
    (havoid : ∀ p ∈ F,
      w 0 * (p.rep (i.succAbove 1) - p.rep i * a 1) -
        w 1 * (p.rep (i.succAbove 0) - p.rep i * a 0) ≠ 0) :
    let U : TopologicalSpace.Opens (ℙ ℂ (Fin 3 → ℂ)) := ⟨Fᶜ, hF.isClosed.isOpen_compl⟩
    let W : TopologicalSpace.Opens (Fin 2 → ℂ) :=
      ⟨(Projectivization.affineChart i).symm ⁻¹' Fᶜ,
        hF.isClosed.isOpen_compl.preimage
          (Projectivization.contMDiff_affineChart_symm i ω).continuous⟩
    let ι : W → U := fun z ↦ ⟨(Projectivization.affineChart i).symm z.1, z.2⟩
    let hι : ContMDiff 𝓘(ℂ, Fin 2 → ℂ) 𝓘(ℂ, Fin 2 → ℂ) ω ι :=
      (TauCeti.ContMDiff.subtypeVal_comp_iff U ι).mp
        ((Projectivization.contMDiff_affineChart_symm i ω).comp
          (contMDiff_subtype_val (I := 𝓘(ℂ, Fin 2 → ℂ)) (n := ω) (U := W)))
    (η.pullback hι) ⟨a, haW⟩
      ((tangentSpaceCastModel 𝓘(ℂ, Fin 2 → ℂ) (⟨a, haW⟩ : W)).symm w) = 0 := by
  intro U W ι hι
  let Lw : (Fin 2 → ℂ) →ₗ[ℂ] (Fin 3 → ℂ) :=
    { toFun := fun u ↦ u 0 • Fin.insertNth (α := fun _ ↦ ℂ) i 0 w +
          u 1 • Fin.insertNth (α := fun _ ↦ ℂ) i 1 a
      map_add' := fun u₁ u₂ ↦ by
        funext m; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
      map_smul' := fun c u ↦ by
        funext m; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring }
  have hLw_inj : Function.Injective Lw := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]; intro u hu
    have h0 := congrFun hu i
    simp only [Lw, LinearMap.coe_mk, AddHom.coe_mk, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Fin.insertNth_apply_same, mul_zero, mul_one, zero_add, Pi.zero_apply] at h0
    have h1 := congrFun hu (i.succAbove 0)
    simp only [Lw, LinearMap.coe_mk, AddHom.coe_mk, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Fin.insertNth_apply_succAbove, h0, zero_mul, add_zero, hw0, mul_one, Pi.zero_apply] at h1
    funext k; fin_cases k <;> assumption
  let ℓ : OnePoint ℂ → ℙ ℂ (Fin 3 → ℂ) :=
    Projectivization.map Lw hLw_inj ∘ OnePoint.equivProjectivization ℂ
  have hℓ_coe (t : ℂ) :
      ℓ (t : OnePoint ℂ) = (Projectivization.affineChart i).symm (a + t • w) := by
    simp only [ℓ, Function.comp_apply, OnePoint.equivProjectivization_apply_coe,
      Projectivization.map_mk, Projectivization.affineChart_symm_apply]
    congr 1; funext m; rcases eq_or_ne m i with rfl | hm
    · simp [Lw]
    · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hm; simp [Lw, add_comm]
  have hw_ins_ne : Fin.insertNth (α := fun _ ↦ ℂ) i 0 w ≠ 0 :=
    fun h ↦ by simpa [hw0] using congrFun h (i.succAbove 0)
  have hℓ_infty : ℓ (∞ : OnePoint ℂ) =
      Projectivization.mk ℂ (Fin.insertNth (α := fun _ ↦ ℂ) i 0 w) hw_ins_ne := by
    simp only [ℓ, Function.comp_apply, OnePoint.equivProjectivization_apply_infinity,
      Projectivization.map_mk]
    congr 1; funext m; rcases eq_or_ne m i with rfl | hm
    · simp [Lw]
    · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hm; simp [Lw]
  have hℓ_mem (x : OnePoint ℂ) : ℓ x ∈ Fᶜ := by
    intro hxF; apply havoid (ℓ x) hxF
    induction x using OnePoint.rec with
    | coe t =>
      rw [hℓ_coe t, Projectivization.affineChart_symm_apply]
      obtain ⟨c, hc⟩ := Projectivization.exists_smul_eq_mk_rep ℂ
        (Fin.insertNth (α := fun _ ↦ ℂ) i 1 (a + t • w)) (Fin.insertNth_one_ne_zero i _)
      have hci : (Projectivization.mk ℂ (Fin.insertNth (α := fun _ ↦ ℂ) i 1 (a + t • w))
          (Fin.insertNth_one_ne_zero i _)).rep i = (c : ℂ) := by
        have := congrFun hc i; simpa [Units.smul_def] using this.symm
      have hcj (j : Fin 2) :
          (Projectivization.mk ℂ (Fin.insertNth (α := fun _ ↦ ℂ) i 1 (a + t • w))
            (Fin.insertNth_one_ne_zero i _)).rep (i.succAbove j) = (c : ℂ) * (a j + t * w j) := by
        have := congrFun hc (i.succAbove j)
        simp only [Units.smul_def, Pi.smul_apply, smul_eq_mul, Fin.insertNth_apply_succAbove,
          Pi.add_apply] at this
        exact this.symm
      simp only [hci, hcj]; ring
    | infty =>
      rw [hℓ_infty]
      obtain ⟨c, hc⟩ := Projectivization.exists_smul_eq_mk_rep ℂ
        (Fin.insertNth (α := fun _ ↦ ℂ) i 0 w) hw_ins_ne
      have hci : (Projectivization.mk ℂ (Fin.insertNth (α := fun _ ↦ ℂ) i 0 w) hw_ins_ne).rep i =
          0 := by have := congrFun hc i; simpa [Units.smul_def] using this.symm
      have hcj (j : Fin 2) :
          (Projectivization.mk ℂ (Fin.insertNth (α := fun _ ↦ ℂ) i 0 w)
            hw_ins_ne).rep (i.succAbove j) = (c : ℂ) * w j := by
        have := congrFun hc (i.succAbove j); simpa [Units.smul_def] using this.symm
      simp only [hci, hcj]; ring
  let ℓU : OnePoint ℂ → U := fun x ↦ ⟨ℓ x, hℓ_mem x⟩
  have hℓU : ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, Fin 2 → ℂ) ω ℓU :=
    (TauCeti.ContMDiff.subtypeVal_comp_iff U ℓU).mp
      ((contMDiff_projLineEmbed Lw hLw_inj).comp OnePoint.contMDiff_equivProjectivization)
  have hpb0 : η.pullback hℓU = 0 := holomorphicOneForm_onePoint_eq_zero (η.pullback hℓU)
  let lineW : ℂ → W := fun t ↦ ⟨a + t • w, by
    change (Projectivization.affineChart i).symm (a + t • w) ∈ Fᶜ
    rw [← hℓ_coe t]; exact hℓ_mem (t : OnePoint ℂ)⟩
  have hlineW : ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, Fin 2 → ℂ) ω lineW :=
    (TauCeti.ContMDiff.subtypeVal_comp_iff W lineW).mp
      (contDiff_const.add (contDiff_id.smul contDiff_const)).contMDiff
  have hcomp_eq : ℓU ∘ ((↑) : ℂ → OnePoint ℂ) = ι ∘ lineW := funext fun t ↦ Subtype.ext (hℓ_coe t)
  have hpb_line : (η.pullback hι).pullback hlineW = 0 := by
    have hcongr : ∀ {f₁ f₂ : ℂ → U} (hf₁ : ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, Fin 2 → ℂ) ω f₁)
        (hf₂ : ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, Fin 2 → ℂ) ω f₂), f₁ = f₂ →
        η.pullback hf₁ = η.pullback hf₂ := by rintro f _ hf₁ hf₂ rfl; rfl
    have h0pull :
        (0 : HolomorphicOneForm ℂ (OnePoint ℂ)).pullback OnePoint.contMDiff_coe = 0 := by
      apply HolomorphicOneForm.ext; intro z; apply ContinuousLinearMap.ext; intro u; simp
    calc (η.pullback hι).pullback hlineW
        = η.pullback (hι.comp hlineW) := (HolomorphicOneForm.pullback_comp hlineW hι η).symm
      _ = η.pullback (hℓU.comp OnePoint.contMDiff_coe) :=
          hcongr (hι.comp hlineW) (hℓU.comp OnePoint.contMDiff_coe) hcomp_eq.symm
      _ = (η.pullback hℓU).pullback OnePoint.contMDiff_coe :=
          HolomorphicOneForm.pullback_comp OnePoint.contMDiff_coe hℓU η
      _ = (0 : HolomorphicOneForm ℂ (OnePoint ℂ)).pullback OnePoint.contMDiff_coe := by rw [hpb0]
      _ = 0 := h0pull
  have h0 : (η.pullback hι) (lineW 0) (mfderiv 𝓘(ℂ, ℂ) 𝓘(ℂ, Fin 2 → ℂ) lineW 0
      ((tangentSpaceCastModel 𝓘(ℂ, ℂ) (0 : ℂ)).symm 1)) = 0 :=
    congrArg (fun ω' : HolomorphicOneForm ℂ ℂ ↦
      ω' (0 : ℂ) ((tangentSpaceCastModel 𝓘(ℂ, ℂ) (0 : ℂ)).symm 1)) hpb_line
  have hlineW_deriv : mfderiv 𝓘(ℂ, ℂ) 𝓘(ℂ, Fin 2 → ℂ) lineW 0
      ((tangentSpaceCastModel 𝓘(ℂ, ℂ) (0 : ℂ)).symm 1) =
      (tangentSpaceCastModel 𝓘(ℂ, Fin 2 → ℂ) (lineW 0)).symm w := by
    have hmd : MDifferentiableAt 𝓘(ℂ, ℂ) 𝓘(ℂ, Fin 2 → ℂ) lineW 0 :=
      (hlineW 0).mdifferentiableAt (by simp)
    rw [hmd.mfderiv]
    simp only [ContinuousLinearMap.comp_apply, modelWithCornersSelf_coe, range_id,
      fderivWithin_univ]
    have hwid : writtenInExtChartAt 𝓘(ℂ, ℂ) 𝓘(ℂ, Fin 2 → ℂ) (0 : ℂ) lineW =
        fun t : ℂ ↦ a + t • w := rfl
    change (tangentSpaceCastModel 𝓘(ℂ, Fin 2 → ℂ) (lineW 0)).symm
        (fderiv ℂ (writtenInExtChartAt 𝓘(ℂ, ℂ) 𝓘(ℂ, Fin 2 → ℂ) (0 : ℂ) lineW) 0 1) = _
    have hd : HasDerivAt (fun t : ℂ ↦ a + t • w) w 0 := by
      simpa using (hasDerivAt_id (0 : ℂ) |>.smul_const w).const_add a
    rw [hwid, hd.hasFDerivAt.fderiv]; simp
  rw [hlineW_deriv] at h0
  have hlineW_0 : lineW 0 = ⟨a, haW⟩ := Subtype.ext (by simp [lineW])
  have hcast_W : ∀ {z₁ z₂ : W} (_ : z₁ = z₂),
      (η.pullback hι) z₁ ((tangentSpaceCastModel 𝓘(ℂ, Fin 2 → ℂ) z₁).symm w) =
        (η.pullback hι) z₂ ((tangentSpaceCastModel 𝓘(ℂ, Fin 2 → ℂ) z₂).symm w) := by
    rintro z₁ _ rfl; rfl
  exact (hcast_W hlineW_0.symm).trans h0

/-- Every holomorphic `1`-form on the complement of a finite subset `F ⊆ ℙ²(ℂ)` vanishes
identically (via Liouville vanishing along complex projective lines avoiding `F`). -/
theorem holomorphicOneForm_compl_finite_projPlane_eq_zero
    {F : Set (ℙ ℂ (Fin 3 → ℂ))} (hF : F.Finite)
    (η : HolomorphicOneForm (Fin 2 → ℂ)
      (⟨Fᶜ, hF.isClosed.isOpen_compl⟩ : TopologicalSpace.Opens (ℙ ℂ (Fin 3 → ℂ)))) :
    η = 0 := by
  classical
  let U : TopologicalSpace.Opens (ℙ ℂ (Fin 3 → ℂ)) := ⟨Fᶜ, hF.isClosed.isOpen_compl⟩
  apply HolomorphicOneForm.ext; intro q; apply ContinuousLinearMap.ext; intro v
  rw [HolomorphicOneForm.zero_apply]; change η q v = 0
  obtain ⟨i, hi⟩ := Projectivization.exists_mem_affineOpen q.1
  let a : Fin 2 → ℂ := Projectivization.affineChart i q.1
  have ha_eq : (Projectivization.affineChart i).symm a = q.1 :=
    (Projectivization.affineChart i).left_inv (by rwa [Projectivization.affineChart_source])
  let W : TopologicalSpace.Opens (Fin 2 → ℂ) :=
    ⟨(Projectivization.affineChart i).symm ⁻¹' Fᶜ,
      hF.isClosed.isOpen_compl.preimage
        (Projectivization.contMDiff_affineChart_symm i ω).continuous⟩
  have haW : a ∈ (W : Set (Fin 2 → ℂ)) := by
    change (Projectivization.affineChart i).symm a ∈ Fᶜ; rw [ha_eq]; exact q.2
  let ι : W → U := fun z ↦ ⟨(Projectivization.affineChart i).symm z.1, z.2⟩
  have hι : ContMDiff 𝓘(ℂ, Fin 2 → ℂ) 𝓘(ℂ, Fin 2 → ℂ) ω ι :=
    (TauCeti.ContMDiff.subtypeVal_comp_iff U ι).mp
      ((Projectivization.contMDiff_affineChart_symm i ω).comp
        (contMDiff_subtype_val (I := 𝓘(ℂ, Fin 2 → ℂ)) (n := ω) (U := W)))
  let ηW : HolomorphicOneForm (Fin 2 → ℂ) W := η.pullback hι
  let α : (Fin 2 → ℂ) →L[ℂ] ℂ :=
    (ηW ⟨a, haW⟩).comp
      (tangentSpaceCastModel 𝓘(ℂ, Fin 2 → ℂ) (⟨a, haW⟩ : W)).symm.toContinuousLinearMap
  let d : ℙ ℂ (Fin 3 → ℂ) → Fin 2 → ℂ := fun p j ↦ p.rep (i.succAbove j) - p.rep i * a j
  have hd_ne {p : ℙ ℂ (Fin 3 → ℂ)} (hpF : p ∈ F) : d p ≠ 0 := by
    intro hzero
    have hcoord (j : Fin 2) : p.rep (i.succAbove j) = p.rep i * a j :=
      sub_eq_zero.mp (congrFun hzero j)
    have hpi : p.rep i ≠ 0 := by
      intro h0; apply p.rep_ne_zero; funext m
      rcases eq_or_ne m i with rfl | hm
      · exact h0
      · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hm; simp [hcoord j, h0]
    have hrep : p.rep = p.rep i • Fin.insertNth (α := fun _ ↦ ℂ) i 1 a := by
      funext m; rcases eq_or_ne m i with rfl | hm
      · simp
      · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hm; simp [hcoord j]
    have hpq : p = q.1 := by
      rw [← p.mk_rep, ← ha_eq, Projectivization.affineChart_symm_apply]
      exact (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).mpr ⟨p.rep i, hrep.symm⟩
    exact q.2 (hpq ▸ hpF)
  let bad : Set ℂ := (fun p : ℙ ℂ (Fin 3 → ℂ) ↦ d p 1 / d p 0) '' F
  obtain ⟨t₁, ht₁⟩ := (hF.image _ : bad.Finite).infinite_compl.nonempty
  obtain ⟨t₂, ht₂⟩ := ((hF.image _ : bad.Finite).insert t₁).infinite_compl.nonempty
  have ht₁₂' : t₂ ≠ t₁ := fun h ↦ ht₂ (Or.inl h)
  have ht₂_not : t₂ ∉ bad := fun h ↦ ht₂ (Or.inr h)
  have havoid_slope {t : ℂ} (ht : t ∉ bad) :
      ∀ p ∈ F, (![1, t] : Fin 2 → ℂ) 0 * d p 1 - (![1, t] : Fin 2 → ℂ) 1 * d p 0 ≠ 0 := by
    intro p hpF heq
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, one_mul] at heq
    by_cases hd0 : d p 0 = 0
    · have hd1 : d p 1 = 0 := by simpa [hd0] using heq
      exact hd_ne hpF (by funext j; fin_cases j <;> assumption)
    · exact ht ⟨p, hpF, (div_eq_iff hd0).mpr (sub_eq_zero.mp heq)⟩
  have hα1 : α ![1, t₁] = 0 :=
    projPlane_pullback_affine_vanish_along_dir hF η i rfl haW (havoid_slope ht₁)
  have hα2 : α ![1, t₂] = 0 :=
    projPlane_pullback_affine_vanish_along_dir hF η i rfl haW (havoid_slope ht₂_not)
  have hηW_zero : ηW ⟨a, haW⟩ = 0 := by
    apply ContinuousLinearMap.ext; intro u
    have hα_zero (w : Fin 2 → ℂ) : α w = 0 := by
      have hne : t₂ - t₁ ≠ 0 := sub_ne_zero.mpr ht₁₂'
      have hlin : w = ((t₂ * w 0 - w 1) / (t₂ - t₁)) • (![1, t₁] : Fin 2 → ℂ) +
          ((w 1 - t₁ * w 0) / (t₂ - t₁)) • (![1, t₂] : Fin 2 → ℂ) := by
        funext j; fin_cases j
        · change w 0 = ((t₂ * w 0 - w 1) / (t₂ - t₁)) * 1 + ((w 1 - t₁ * w 0) / (t₂ - t₁)) * 1
          field_simp [hne]; ring
        · change w 1 = ((t₂ * w 0 - w 1) / (t₂ - t₁)) * t₁ + ((w 1 - t₁ * w 0) / (t₂ - t₁)) * t₂
          field_simp [hne]; ring
      rw [hlin, map_add, map_smul, map_smul, hα1, hα2, smul_zero, smul_zero, add_zero]
    simpa [α] using hα_zero (tangentSpaceCastModel 𝓘(ℂ, Fin 2 → ℂ) (⟨a, haW⟩ : W) u)
  let V : TopologicalSpace.Opens U :=
    ⟨Subtype.val ⁻¹' Projectivization.affineOpen i,
      (Projectivization.isOpen_affineOpen i).preimage continuous_subtype_val⟩
  let π : U → W := fun u ↦
    if hu : u.1 ∈ Projectivization.affineOpen i then
      ⟨Projectivization.affineChart i u.1, by
        change (Projectivization.affineChart i).symm (Projectivization.affineChart i u.1) ∈ Fᶜ
        rw [(Projectivization.affineChart i).left_inv
          (by rwa [Projectivization.affineChart_source])]
        exact u.2⟩
    else ⟨a, haW⟩
  have hπ_at : ContMDiffAt 𝓘(ℂ, Fin 2 → ℂ) 𝓘(ℂ, Fin 2 → ℂ) ω π q := by
    rw [← TauCeti.ContMDiffAt.subtypeVal_comp_iff W π q]
    have hchart_at : ContMDiffAt 𝓘(ℂ, Fin 2 → ℂ) 𝓘(ℂ, Fin 2 → ℂ) ω
        (Projectivization.affineChart i ∘ (Subtype.val : U → ℙ ℂ (Fin 3 → ℂ))) q :=
      ((Projectivization.contMDiffOn_affineChart i ω).contMDiffAt
        ((Projectivization.isOpen_affineOpen i).mem_nhds hi)).comp q
        (contMDiff_subtype_val (I := 𝓘(ℂ, Fin 2 → ℂ)) (n := ω) (U := U) q)
    refine hchart_at.congr_of_eventuallyEq ?_
    filter_upwards [V.isOpen.mem_nhds hi] with u hu
    simp [π, show u.1 ∈ Projectivization.affineOpen i from hu]
  have hιπ : ι ∘ π =ᶠ[𝓝 q] id := by
    filter_upwards [V.isOpen.mem_nhds hi] with u hu
    have hu' : u.1 ∈ Projectivization.affineOpen i := hu
    apply Subtype.ext
    simp only [Function.comp_apply, id_eq, ι, π, hu', ↓reduceDIte]
    exact (Projectivization.affineChart i).left_inv
      (by rwa [Projectivization.affineChart_source])
  have hπq : π q = ⟨a, haW⟩ := Subtype.ext (by simp [π, hi, a])
  have hmf_id : mfderiv 𝓘(ℂ, Fin 2 → ℂ) 𝓘(ℂ, Fin 2 → ℂ) (ι ∘ π) q v = v := by
    rw [hιπ.mfderiv_eq, mfderiv_id]; rfl
  have hmf_comp := mfderiv_comp q ((hι (π q)).mdifferentiableAt (by simp))
    (hπ_at.mdifferentiableAt (by simp))
  have hv_eq : mfderiv 𝓘(ℂ, Fin 2 → ℂ) 𝓘(ℂ, Fin 2 → ℂ) ι (π q)
      (mfderiv 𝓘(ℂ, Fin 2 → ℂ) 𝓘(ℂ, Fin 2 → ℂ) π q v) = v := by
    rw [← ContinuousLinearMap.comp_apply, ← hmf_comp, hmf_id]
  have hι_πq : ι (π q) = q := Subtype.ext (by rw [hπq]; exact ha_eq)
  have hηW_πq : ηW (π q) = 0 := by rw [hπq]; exact hηW_zero
  have hη_πq : η (ι (π q)) (mfderiv 𝓘(ℂ, Fin 2 → ℂ) 𝓘(ℂ, Fin 2 → ℂ) ι (π q)
      (mfderiv 𝓘(ℂ, Fin 2 → ℂ) 𝓘(ℂ, Fin 2 → ℂ) π q v)) = 0 := by
    change ηW (π q) (mfderiv 𝓘(ℂ, Fin 2 → ℂ) 𝓘(ℂ, Fin 2 → ℂ) π q v) = 0
    rw [hηW_πq]; rfl
  have hcast_q : ∀ {x₁ x₂ : U} (_ : x₁ = x₂) (u₁ : TangentSpace 𝓘(ℂ, Fin 2 → ℂ) x₁)
      (u₂ : TangentSpace 𝓘(ℂ, Fin 2 → ℂ) x₂),
      tangentSpaceCast 𝓘(ℂ, Fin 2 → ℂ) x₁ x₂ u₁ = u₂ → η x₁ u₁ = η x₂ u₂ := by
    rintro x₁ _ rfl u₁ _ rfl; rfl
  exact (hcast_q hι_πq.symm v _ hv_eq.symm).trans hη_πq

end LiouvilleVanishing

end Complex
