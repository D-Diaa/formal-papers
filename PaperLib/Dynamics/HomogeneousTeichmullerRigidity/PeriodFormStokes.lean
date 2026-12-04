module

public import PaperLib.Dynamics.HomogeneousTeichmullerRigidity.TranslationAreaMeasure
public import TauCeti.Geometry.Manifold.DifferentialForm.Integration.BoundarylessStokes

import Mathlib.Geometry.Manifold.BumpFunction
import Mathlib.Topology.Compactness.Compact
import TauCeti.Geometry.Manifold.DifferentialForm.Integration.Path
import TauCeti.Geometry.Manifold.ExtChartAt

/-!
# Continuous Families of Area Measures and Generalized $C^1$ Stokes Identities

Under standard Lean axioms, continuous-family and generalized $C^1$ Stokes infrastructure for
marked
`Dynamics.TranslationStructure`s on a compact connected smooth surface `S₀`:

1. **Continuous families**: proves that any two members of a continuous family over a connected
   parameter space induce the same orientation
   (`Dynamics.isOrientationPreserving_of_continuousFamily`), establishes total variation continuity
   of `Dynamics.areaMeasure` along any `TranslationStructure.IsContinuousFamily`
   (`Dynamics.tendsto_areaMeasure_totalVariation_of_continuousFamily`), and deduces continuity of
   `Dynamics.flatArea` (`Dynamics.continuous_flatArea_of_continuousFamily`).
2. **Generalized $C^1$ Stokes theorem (`Dynamics.exists_stokesPotential_of_re_relPeriod_eq`)**:
   for any orientation-preserving marked $C^1$-diffeomorphism `f` equating real relative periods of
   `α₁` and `α₂`, constructs a $C^1$ telescoping potential `φ` vanishing at every `p₀ i` and
   continuous weights `ψV, ψH : S₀ → ℝ` vanishing on an open neighborhood `W` of `Set.range p₀`
   such that `∫ ψV d(areaMeasure α₁) = flatArea α₂ - flatArea α₁`, the imaginary period difference
   is exact on `W` (equal to `Δφ`) for arbitrary continuous paths, and along any $C^1$ curve
   avoiding `Set.range p₀` it equals `∫ ((Re ω₁(c')) ψH + (Im ω₁(c')) ψV) + Δφ`.
-/

@[expose] public section

noncomputable section

open Bundle Filter MeasureTheory Module Set Topology
open scoped ContDiff Dynamics ENNReal Manifold

namespace Dynamics

/-! ### 1. Continuous families: orientation invariance and total variation continuity -/

section ContinuousFamilies

variable {S₀ : Type} [TopologicalSpace S₀] [T2Space S₀] [CompactSpace S₀] [ConnectedSpace S₀]
  [ChartedSpace ℂ S₀] [IsManifold 𝓘(ℝ, ℂ) ((⊤ : ℕ∞) : WithTop ℕ∞) S₀]
  {m : ℕ} {p₀ : Fin m → S₀} {κ : Fin m → ℕ}

/-- Any two members of a continuous family of translation structures over a connected parameter
space induce the same orientation on `S₀`. -/
theorem isOrientationPreserving_of_continuousFamily {T : Type*} [TopologicalSpace T]
    [ConnectedSpace T] {β : T → TranslationStructure S₀ p₀ κ}
    (hβ : TranslationStructure.IsContinuousFamily β) (t₁ t₂ : T) :
    ∀ x : ComplexSurface (β t₁), TauCeti.Manifold.Orientation.IsOrientationPreservingAt
      (complexSurfaceOrientation (β t₁)) (complexSurfaceOrientation (β t₂))
      (liftDiffeo (β t₁) (β t₂) (Diffeomorph.refl 𝓘(ℝ, ℂ) S₀ 1)) x := by
  obtain ⟨y, _⟩ := (β t₁).ne_zero
  obtain ⟨x₀, -, hx₀⟩ := exists_notMem_range_of_isOpen (p₀ := p₀) isOpen_univ
    ⟨(toComplexSurface (β t₁)).symm y, trivial⟩
  set c := chartAt ℂ x₀
  have hc_mem : c ∈ atlas ℂ S₀ := chart_mem_atlas ℂ x₀
  have hx₀c : x₀ ∈ c.source := mem_chart_source ℂ x₀
  have hcx₀ : c x₀ ∈ c.target := c.map_source hx₀c
  set v₁ : TangentSpace 𝓘(ℝ, ℂ) x₀ :=
    mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) c.symm (c x₀) ((NormedSpace.fromTangentSpace (c x₀)).symm 1)
  set v₂ : TangentSpace 𝓘(ℝ, ℂ) x₀ :=
    mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) c.symm (c x₀) ((NormedSpace.fromTangentSpace (c x₀)).symm Complex.I)
  let D : T → ℝ := fun t ↦
    (β t).realCovector x₀ v₁ 0 * (β t).realCovector x₀ v₂ 1 -
      (β t).realCovector x₀ v₂ 0 * (β t).realCovector x₀ v₁ 1
  have hD_cont : Continuous D := by
    have h1 := (hβ c hc_mem 1).comp_continuous
      (continuous_id.prodMk continuous_const) (fun _ ↦ ⟨trivial, hcx₀⟩)
    have h2 := (hβ c hc_mem Complex.I).comp_continuous
      (continuous_id.prodMk continuous_const) (fun _ ↦ ⟨trivial, hcx₀⟩)
    have hpt : ∀ (t : T) (a b : S₀) (hab : a = b) (u : ℂ),
        (β t).realCovector a u = (β t).realCovector b u := fun _ _ _ hab _ ↦ hab ▸ rfl
    have h1' : Continuous (fun t ↦ (β t).realCovector x₀ v₁) :=
      h1.congr fun t ↦ hpt t (c.symm (c x₀)) x₀ (c.left_inv hx₀c) _
    have h2' : Continuous (fun t ↦ (β t).realCovector x₀ v₂) :=
      h2.congr fun t ↦ hpt t (c.symm (c x₀)) x₀ (c.left_inv hx₀c) _
    have hc10 : Continuous (fun t ↦ (β t).realCovector x₀ v₁ 0) := (continuous_apply 0).comp h1'
    have hc11 : Continuous (fun t ↦ (β t).realCovector x₀ v₁ 1) := (continuous_apply 1).comp h1'
    have hc20 : Continuous (fun t ↦ (β t).realCovector x₀ v₂ 0) := (continuous_apply 0).comp h2'
    have hc21 : Continuous (fun t ↦ (β t).realCovector x₀ v₂ 1) := (continuous_apply 1).comp h2'
    exact (hc10.mul hc21).sub (hc20.mul hc11)
  have hD_eq : ∀ t : T, D t = baseAreaForm (β t) x₀ ![v₁, v₂] :=
    fun t ↦ (baseAreaForm_apply_pair (β t) x₀ v₁ v₂).symm
  have hto_equiv : ∀ t : T, ∃ E : TangentSpace 𝓘(ℝ, ℂ) x₀ ≃L[ℝ]
      TangentSpace 𝓘(ℝ, ℂ) (toComplexSurface (β t) x₀),
      (E : TangentSpace 𝓘(ℝ, ℂ) x₀ →L[ℝ] TangentSpace 𝓘(ℝ, ℂ) (toComplexSurface (β t) x₀)) =
        mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (toComplexSurface (β t)) x₀ ∧
      (E.symm : TangentSpace 𝓘(ℝ, ℂ) (toComplexSurface (β t) x₀) →L[ℝ]
        TangentSpace 𝓘(ℝ, ℂ) x₀) =
        mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (toComplexSurface (β t)).symm
          (toComplexSurface (β t) x₀) := by
    intro t
    have h1 : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (toComplexSurface (β t)) x₀ :=
      ((contMDiff_toComplexSurface (β t)).mdifferentiable one_ne_zero) x₀
    have h2 : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (toComplexSurface (β t)).symm
        (toComplexSurface (β t) x₀) :=
      ((contMDiff_fromComplexSurface (β t)).mdifferentiable one_ne_zero) _
    set L₁ := mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (toComplexSurface (β t)) x₀
    set L₂ := mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (toComplexSurface (β t)).symm
      (toComplexSurface (β t) x₀)
    refine ⟨{ toFun := L₁
              map_add' := L₁.map_add
              map_smul' := L₁.map_smul
              continuous_toFun := L₁.continuous
              invFun := L₂
              left_inv := fun v ↦ by
                have hid : (toComplexSurface (β t)).symm ∘ (toComplexSurface (β t)) = id :=
                  funext (toComplexSurface (β t)).symm_apply_apply
                have h := mfderiv_comp x₀ h2 h1
                rw [hid, mfderiv_id] at h
                exact congrArg (fun L ↦ L v) h.symm
              right_inv := fun v ↦ by
                have hid : (toComplexSurface (β t)) ∘ (toComplexSurface (β t)).symm = id :=
                  funext (toComplexSurface (β t)).apply_symm_apply
                have h := mfderiv_comp (toComplexSurface (β t) x₀)
                  (by rwa [(toComplexSurface (β t)).symm_apply_apply x₀]) h2
                rw [hid, mfderiv_id, (toComplexSurface (β t)).symm_apply_apply x₀] at h
                exact congrArg (fun L ↦ L v) h.symm
              continuous_invFun := L₂.continuous }, rfl, rfl⟩
  have hv_basis : LinearIndependent ℝ ![v₁, v₂] := by
    have h1 : ![v₁, v₂] =
        fun i ↦ mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) c.symm (c x₀) (Complex.basisOneI i) := by
      ext i; fin_cases i
      · change v₁ = mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) c.symm (c x₀) (Complex.basisOneI 0)
        rw [show Complex.basisOneI 0 = (1 : ℂ) by simp]; rfl
      · change v₂ = mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) c.symm (c x₀) (Complex.basisOneI 1)
        rw [show Complex.basisOneI 1 = Complex.I by simp]; rfl
    rw [h1]
    have hmd1 : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) c x₀ :=
      mdifferentiableAt_atlas (I := 𝓘(ℝ, ℂ)) hc_mem hx₀c
    have hmd2 : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) c.symm (c x₀) :=
      mdifferentiableAt_atlas_symm (I := 𝓘(ℝ, ℂ)) hc_mem hcx₀
    have hinj : Function.Injective (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) c.symm (c x₀)) := by
      intro u₁ u₂ hu
      have hev : c ∘ c.symm =ᶠ[𝓝 (c x₀)] id := by
        filter_upwards [c.open_target.mem_nhds hcx₀] with z hz; exact c.right_inv hz
      have hcomp := mfderiv_comp (c x₀) (by rwa [c.left_inv hx₀c]) hmd2
      rw [hev.mfderiv_eq, mfderiv_id] at hcomp
      have h3 := congrArg (fun L : ℂ →L[ℝ] ℂ ↦ L u₁) hcomp
      have h4 := congrArg (fun L : ℂ →L[ℝ] ℂ ↦ L u₂) hcomp
      change u₁ = (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) c (c.symm (c x₀)))
        (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) c.symm (c x₀) u₁) at h3
      change u₂ = (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) c (c.symm (c x₀)))
        (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) c.symm (c x₀) u₂) at h4
      rw [h3, h4, hu]
    exact Complex.basisOneI.linearIndependent.map'
      (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) c.symm (c x₀)).toLinearMap
      (LinearMap.ker_eq_bot.mpr hinj)
  let b₀ : Module.Basis (Fin 2) ℝ (TangentSpace 𝓘(ℝ, ℂ) x₀) :=
    basisOfLinearIndependentOfCardEqFinrank hv_basis
      (by rw [Fintype.card_fin]; exact Complex.finrank_real_complex.symm)
  have hD_sign : ∀ t : T,
      let Et := (hto_equiv t).choose
      let bt : Module.Basis (Fin 2) ℝ (TangentSpace 𝓘(ℝ, ℂ) (toComplexSurface (β t) x₀)) :=
        b₀.map Et.toLinearEquiv
      D t ≠ 0 ∧ (0 < D t ↔ bt.orientation = (complexSurfaceOrientation (β t)).orientationAt
        (toComplexSurface (β t) x₀)) := by
    intro t
    set Et := (hto_equiv t).choose
    have hEt := (hto_equiv t).choose_spec.1
    set bt := b₀.map Et.toLinearEquiv
    have hDt_area : D t = areaForm (β t).complexOneForm (toComplexSurface (β t) x₀) bt := by
      rw [hD_eq t]
      change TauCeti.mpullback 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (toComplexSurface (β t))
        (areaForm (β t).complexOneForm) x₀ ![v₁, v₂] = _
      rw [TauCeti.mpullback_apply]
      congr 1
      ext i
      have hbi : b₀ i = ![v₁, v₂] i := by simp [b₀]
      simp only [bt, Module.Basis.map_apply, ContinuousLinearEquiv.coe_toLinearEquiv, hbi]
      rw [← hEt]
      rfl
    have hpos_ref : 0 < areaForm (β t).complexOneForm (toComplexSurface (β t) x₀)
        Complex.basisOneI := by
      rw [areaForm_apply_basisOneI, Complex.normSq_pos]
      exact complexOneForm_coeff_ne_zero_of_notMem_range (β t)
        (IsManifold.chart_mem_maximalAtlas _) hx₀ (mem_chart_source ℂ _)
    have hdet : (Orientation.signBasis bt.orientation Complex.basisOneI : ℝ) *
        areaForm (β t).complexOneForm (toComplexSurface (β t) x₀) Complex.basisOneI =
        |bt.det Complex.basisOneI| *
          areaForm (β t).complexOneForm (toComplexSurface (β t) x₀) bt :=
      ((areaForm (β t).complexOneForm) (toComplexSurface (β t) x₀)).toAlternatingMap
        |>.signBasis_mul_apply_eq_abs_det_mul bt Complex.basisOneI
    have habs_pos : 0 < |bt.det Complex.basisOneI| :=
      abs_pos.mpr (bt.isUnit_det Complex.basisOneI).ne_zero
    have hor_eq : (complexSurfaceOrientation (β t)).orientationAt (toComplexSurface (β t) x₀) =
        Complex.basisOneI.orientation :=
      complexSurfaceOrientation_orientationAt (β t) (toComplexSurface (β t) x₀)
    rcases bt.orientation.eq_or_eq_neg Complex.basisOneI.orientation
      (by simp [Complex.finrank_real_complex]) with h | h
    · have hsign : Orientation.signBasis bt.orientation Complex.basisOneI = 1 := by
        rw [h]
        exact _root_.Orientation.signBasis_orientation Complex.basisOneI
      rw [hsign, Units.val_one, Int.cast_one, one_mul] at hdet
      have hpos : 0 < D t := by rw [hDt_area]; nlinarith
      exact ⟨hpos.ne', ⟨fun _ ↦ h.trans hor_eq.symm, fun _ ↦ hpos⟩⟩
    · have hsign : Orientation.signBasis bt.orientation Complex.basisOneI = -1 := by
        rw [h]
        exact (_root_.Orientation.signBasis_neg _ _).trans
          (congrArg Neg.neg (_root_.Orientation.signBasis_orientation Complex.basisOneI))
      rw [hsign, Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_one_mul] at hdet
      have hneg : D t < 0 := by rw [hDt_area]; nlinarith
      refine ⟨hneg.ne, ⟨fun hpos ↦ absurd hpos (not_lt.mpr hneg.le), fun hor ↦ ?_⟩⟩
      exact absurd (h.symm.trans (hor.trans hor_eq)) (Module.Ray.ne_neg_self _).symm
  have hsame : 0 < D t₁ ↔ 0 < D t₂ := by
    have hclopen : IsClopen {t : T | 0 < D t} := by
      refine ⟨?_, isOpen_lt continuous_const hD_cont⟩
      have heq : {t : T | 0 < D t} = {t : T | D t < 0}ᶜ := by
        ext t; simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, not_lt]
        exact ⟨le_of_lt, fun hle ↦ lt_of_le_of_ne hle (hD_sign t).1.symm⟩
      rw [heq]
      exact (isOpen_lt hD_cont continuous_const).isClosed_compl
    rcases isClopen_iff.mp hclopen with hemp | huniv
    · constructor <;> intro h
      · exact False.elim (by simpa [hemp] using show t₁ ∈ {t : T | 0 < D t} from h)
      · exact False.elim (by simpa [hemp] using show t₂ ∈ {t : T | 0 < D t} from h)
    · exact ⟨fun _ ↦ by have h2 : t₂ ∈ {t : T | 0 < D t} := huniv ▸ Set.mem_univ t₂; exact h2,
        fun _ ↦ by have h1 : t₁ ∈ {t : T | 0 < D t} := huniv ▸ Set.mem_univ t₁; exact h1⟩
  set g := liftDiffeo (β t₁) (β t₂) (Diffeomorph.refl 𝓘(ℝ, ℂ) S₀ 1)
  refine isOrientationPreservingAt_of_exists g (x₀ := toComplexSurface (β t₁) x₀) ?_
  set E₁ := (hto_equiv t₁).choose
  set E₂ := (hto_equiv t₂).choose
  have hE₁_symm := (hto_equiv t₁).choose_spec.2
  have hE₂ := (hto_equiv t₂).choose_spec.1
  set b₁ := b₀.map E₁.toLinearEquiv
  set b₂ := b₀.map E₂.toLinearEquiv
  have hbb : ∀ i, mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) g (toComplexSurface (β t₁) x₀) (b₁ i) = b₂ i := by
    intro i
    have hfrom_md : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (toComplexSurface (β t₁)).symm
        (toComplexSurface (β t₁) x₀) :=
      ((contMDiff_fromComplexSurface (β t₁)).mdifferentiable one_ne_zero) _
    have hto2_md : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (toComplexSurface (β t₂)) x₀ :=
      ((contMDiff_toComplexSurface (β t₂)).mdifferentiable one_ne_zero) x₀
    have hcomp := mfderiv_comp (M := ComplexSurface (β t₁)) (M' := S₀)
      (M'' := ComplexSurface (β t₂)) (toComplexSurface (β t₁) x₀)
      (by simpa [(toComplexSurface (β t₁)).symm_apply_apply x₀] using hto2_md) hfrom_md
    have hinv : mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (toComplexSurface (β t₁)).symm
        (toComplexSurface (β t₁) x₀) (E₁ (b₀ i)) = b₀ i := by
      rw [← hE₁_symm]
      exact E₁.symm_apply_apply (b₀ i)
    have hcomp' : mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) g (toComplexSurface (β t₁) x₀) (E₁ (b₀ i)) =
        mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (toComplexSurface (β t₂)) x₀
          (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (toComplexSurface (β t₁)).symm
            (toComplexSurface (β t₁) x₀) (E₁ (b₀ i))) := by
      change mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ((toComplexSurface (β t₂)) ∘ (toComplexSurface (β t₁)).symm)
        (toComplexSurface (β t₁) x₀) (E₁ (b₀ i)) = _
      rw [hcomp, ContinuousLinearMap.comp_apply]
      congr 1
    change mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) g (toComplexSurface (β t₁) x₀) (E₁ (b₀ i)) = E₂ (b₀ i)
    rw [hcomp', hinv, ← hE₂]
    rfl
  have hgx₀ : g (toComplexSurface (β t₁) x₀) = toComplexSurface (β t₂) x₀ :=
    congrArg (toComplexSurface (β t₂)) ((toComplexSurface (β t₁)).symm_apply_apply x₀)
  rw [TauCeti.Manifold.Orientation.isOrientationPreservingAt_iff_of_basis (f := g) b₁
    (hgx₀ ▸ b₂) (by intro i; rw [hbb i]; cases hgx₀; rfl)]
  have hstep := (hD_sign t₁).2.symm.trans (hsame.trans (hD_sign t₂).2)
  cases hgx₀
  exact hstep

/-- Total variation continuity of `areaMeasure (β t)` along a continuous family `β`. -/
theorem tendsto_areaMeasure_totalVariation_of_continuousFamily [MeasurableSpace S₀] [BorelSpace S₀]
    {T : Type*} [TopologicalSpace T] {β : T → TranslationStructure S₀ p₀ κ}
    (hβ : TranslationStructure.IsContinuousFamily β) (t₀ : T) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ t in 𝓝 t₀, ∀ (A : Set S₀), MeasurableSet A →
      |(areaMeasure (β t) A).toReal - (areaMeasure (β t₀) A).toReal| ≤ ε := by
  let _ : Fact (Module.finrank ℝ ℂ = 2) := ⟨Complex.finrank_real_complex⟩
  let _ : MeasurableSpace ℂ := borel ℂ
  let _ : BorelSpace ℂ := ⟨rfl⟩
  set b := Module.finBasisOfFinrankEq ℝ ℂ Complex.finrank_real_complex
  obtain ⟨k, c, u, K, hu, hcover⟩ :=
    TauCeti.exists_finite_precompact_chart_cover (I := 𝓘(ℝ, ℂ)) (s := (Set.univ : Set S₀))
      isCompact_univ
  have hs_meas : ∀ i : Fin k, MeasurableSet (disjointed u i) := by
    intro i
    rw [disjointed_apply, Finset.sup_set_eq_biUnion]
    exact (hu i).1.measurableSet.diff (isOpen_biUnion fun j _ ↦ (hu j).1).measurableSet
  have hdisj : Pairwise (Function.onFun Disjoint fun i : Fin k ↦ disjointed u i) :=
    disjoint_disjointed u
  have huniv : (⋃ i ∈ (Finset.univ : Finset (Fin k)), disjointed u i) = Set.univ := by
    simp only [Finset.mem_univ, Set.iUnion_true, iUnion_disjointed]
    exact Set.univ_subset_iff.mp hcover
  let M : ℝ := ∑ i : Fin k, (b.addHaar (K i)).toReal
  have hM_nn : 0 ≤ M := Finset.sum_nonneg fun _ _ ↦ ENNReal.toReal_nonneg
  let δ : ℝ := ε / (M + 1)
  have hδ : 0 < δ := div_pos hε (by linarith)
  let ρ : (i : Fin k) → T × ℂ → ℝ := fun i tz ↦
    |(baseAreaForm (β tz.1)).inChartAt (c i) tz.2 b|
  have hρ_cont : ∀ i : Fin k, ContinuousOn (ρ i) (Set.univ ×ˢ (chartAt ℂ (c i)).target) := by
    intro i
    have h0 := hβ (chartAt ℂ (c i)) (chart_mem_atlas ℂ (c i)) (b 0)
    have h1 := hβ (chartAt ℂ (c i)) (chart_mem_atlas ℂ (c i)) (b 1)
    have hform : Set.EqOn (ρ i)
        (fun tz : T × ℂ ↦
          |((β tz.1).realCovector ((chartAt ℂ (c i)).symm tz.2)
              (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (chartAt ℂ (c i)).symm tz.2
                ((NormedSpace.fromTangentSpace tz.2).symm (b 0))) 0) *
            ((β tz.1).realCovector ((chartAt ℂ (c i)).symm tz.2)
              (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (chartAt ℂ (c i)).symm tz.2
                ((NormedSpace.fromTangentSpace tz.2).symm (b 1))) 1) -
            ((β tz.1).realCovector ((chartAt ℂ (c i)).symm tz.2)
              (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (chartAt ℂ (c i)).symm tz.2
                ((NormedSpace.fromTangentSpace tz.2).symm (b 1))) 0) *
            ((β tz.1).realCovector ((chartAt ℂ (c i)).symm tz.2)
              (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (chartAt ℂ (c i)).symm tz.2
                ((NormedSpace.fromTangentSpace tz.2).symm (b 0))) 1)|)
        (Set.univ ×ˢ (chartAt ℂ (c i)).target) := by
      rintro ⟨t, z⟩ _
      dsimp only [ρ]
      rw [TauCeti.RoughForm.inChartAt_apply]
      have hvec : (fun j : Fin 2 ↦ mfderivWithin 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (extChartAt 𝓘(ℝ, ℂ) (c i)).symm
          (Set.range 𝓘(ℝ, ℂ)) z (b j)) =
          ![mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (chartAt ℂ (c i)).symm z
              ((NormedSpace.fromTangentSpace z).symm (b 0)),
            mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (chartAt ℂ (c i)).symm z
              ((NormedSpace.fromTangentSpace z).symm (b 1))] := by
        funext j; fin_cases j <;>
          (simp [extChartAt, modelWithCornersSelf_coe, Set.range_id, mfderivWithin_univ]; rfl)
      refine (congrArg (fun v ↦ |baseAreaForm (β t) ((chartAt ℂ (c i)).symm z) v|) hvec).trans ?_
      rw [baseAreaForm_apply_pair]
    refine ContinuousOn.congr ?_ hform
    exact continuous_abs.comp_continuousOn
      ((((continuous_apply 0).comp_continuousOn h0).mul
        ((continuous_apply 1).comp_continuousOn h1)).sub
      (((continuous_apply 0).comp_continuousOn h1).mul
        ((continuous_apply 1).comp_continuousOn h0)))
  have hK_tgt : ∀ i : Fin k, K i ⊆ (chartAt ℂ (c i)).target := fun i ↦ by
    simpa [extChartAt_target] using (hu i).2.2.2.1
  have htube : ∀ i : Fin k, ∀ᶠ t in 𝓝 t₀, ∀ z ∈ K i, |ρ i (t, z) - ρ i (t₀, z)| ≤ δ := by
    intro i
    have hK_sub : Set.univ ×ˢ K i ⊆ Set.univ ×ˢ (chartAt ℂ (c i)).target :=
      Set.prod_mono (Subset.rfl : (Set.univ : Set T) ⊆ Set.univ) (hK_tgt i)
    have hcont_K : ContinuousOn (fun tz : T × ℂ ↦ |ρ i tz - ρ i (t₀, tz.2)|)
        (Set.univ ×ˢ K i) := by
      refine continuous_abs.comp_continuousOn (((hρ_cont i).mono hK_sub).sub ?_)
      exact ((hρ_cont i).mono hK_sub).comp (continuous_const.prodMk continuous_snd).continuousOn
        (fun tz htz ↦ ⟨trivial, htz.2⟩)
    have hopen_set : ∀ z : K i, ∃ U V, IsOpen U ∧ t₀ ∈ U ∧ IsOpen V ∧ (z : ℂ) ∈ V ∧
        ∀ t ∈ U, ∀ w ∈ V ∩ K i, |ρ i (t, w) - ρ i (t₀, w)| < δ := by
      intro z
      have hca : ContinuousWithinAt (fun tz : T × ℂ ↦ |ρ i tz - ρ i (t₀, tz.2)|)
          (Set.univ ×ˢ K i) (t₀, (z : ℂ)) := hcont_K (t₀, z) ⟨trivial, z.2⟩
      have hlt : |ρ i (t₀, (z : ℂ)) - ρ i (t₀, (z : ℂ))| < δ := by simpa using hδ
      have hmem := hca.eventually (gt_mem_nhds hlt)
      rw [eventually_nhdsWithin_iff, nhds_prod_eq, Filter.eventually_prod_iff] at hmem
      obtain ⟨p, hp, q, hq, hpq⟩ := hmem
      obtain ⟨U, hUp, hUo, ht₀U⟩ := mem_nhds_iff.mp hp
      obtain ⟨V, hVq, hVo, hzV⟩ := mem_nhds_iff.mp hq
      exact ⟨U, V, hUo, ht₀U, hVo, hzV, fun t ht w ⟨hwV, hwK⟩ ↦
        hpq (hUp ht) (hVq hwV) ⟨trivial, hwK⟩⟩
    choose U V hUo ht₀U hVo hzV hUV using hopen_set
    obtain ⟨F, hF⟩ := (hu i).2.2.1.elim_finite_subcover V hVo
      (fun z hz ↦ Set.mem_iUnion.mpr ⟨⟨z, hz⟩, hzV ⟨z, hz⟩⟩)
    have hN : (⋂ z ∈ F, U z) ∈ 𝓝 t₀ :=
      (Filter.biInter_mem F.finite_toSet).mpr fun z _ ↦ (hUo z).mem_nhds (ht₀U z)
    filter_upwards [hN] with t ht z hzK
    obtain ⟨w, hwF, hzw⟩ := Set.mem_iUnion₂.mp (hF hzK)
    exact le_of_lt (hUV w t (Set.mem_iInter₂.mp ht w hwF) z ⟨hzw, hzK⟩)
  have hall : ∀ᶠ t in 𝓝 t₀, ∀ i : Fin k, ∀ z ∈ K i, |ρ i (t, z) - ρ i (t₀, z)| ≤ δ :=
    Filter.eventually_all.mpr htube
  filter_upwards [hall] with t ht A hA
  have himg_meas : ∀ i : Fin k,
      MeasurableSet ((extChartAt 𝓘(ℝ, ℂ) (c i)) '' (A ∩ disjointed u i)) := fun i ↦ by
    have hme := TauCeti.measurableEmbedding_extChartAt_restrict (I := 𝓘(ℝ, ℂ)) (c i)
    have hsub : A ∩ disjointed u i ⊆ (extChartAt 𝓘(ℝ, ℂ) (c i)).source :=
      inter_subset_right.trans ((disjointed_subset u i).trans (hu i).2.1)
    have hset : (extChartAt 𝓘(ℝ, ℂ) (c i)) '' (A ∩ disjointed u i) =
        ((extChartAt 𝓘(ℝ, ℂ) (c i)).source.domRestrict (extChartAt 𝓘(ℝ, ℂ) (c i))) ''
          (Subtype.val ⁻¹' (A ∩ disjointed u i)) := by
      ext y; constructor
      · rintro ⟨x, hx, rfl⟩; exact ⟨⟨x, hsub hx⟩, hx, rfl⟩
      · rintro ⟨⟨x, _⟩, hx, rfl⟩; exact ⟨x, hx, rfl⟩
    rw [hset]
    exact hme.measurableSet_image.mpr ((hA.inter (hs_meas i)).preimage measurable_subtype_coe)
  have hpiece_eq : ∀ s : T, (areaMeasure (β s) A).toReal =
      ∑ i : Fin k, ∫ z in (extChartAt 𝓘(ℝ, ℂ) (c i)) '' (A ∩ disjointed u i),
        ρ i (s, z) ∂b.addHaar := by
    intro s
    have hAs : A = ⋃ i ∈ (Finset.univ : Finset (Fin k)), A ∩ disjointed u i := by
      rw [← Set.inter_iUnion₂, huniv, Set.inter_univ]
    have _ : IsFiniteMeasure (areaMeasure (β s)) := isFiniteMeasure_areaMeasure (β s)
    conv_lhs => rw [hAs]
    rw [measure_biUnion_finset (fun i _ j _ hij ↦
        (hdisj hij).mono inter_subset_right inter_subset_right)
        (fun i _ ↦ hA.inter (hs_meas i)),
      ENNReal.toReal_sum (fun i _ ↦ measure_ne_top _ _)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [areaMeasure_eq_baseAreaForm_measure (β s),
      TauCeti.RoughForm.measure_apply_of_subset _ (hA.inter (hs_meas i))
        (inter_subset_right.trans ((disjointed_subset u i).trans (hu i).2.1))]
    have himg_sub : (extChartAt 𝓘(ℝ, ℂ) (c i)) '' (A ∩ disjointed u i) ⊆ K i :=
      (image_mono (inter_subset_right.trans (disjointed_subset u i))).trans (hu i).2.2.2.2
    have hcont_s : ContinuousOn (fun z ↦ ρ i (s, z)) (K i) :=
      (hρ_cont i).comp (continuous_const.prodMk continuous_id).continuousOn
        (fun z hz ↦ ⟨trivial, hK_tgt i hz⟩)
    have hint_s : IntegrableOn (fun z ↦ ρ i (s, z))
        ((extChartAt 𝓘(ℝ, ℂ) (c i)) '' (A ∩ disjointed u i)) b.addHaar :=
      (hcont_s.integrableOn_compact (hu i).2.2.1).mono_set himg_sub
    rw [← ofReal_integral_eq_lintegral_ofReal hint_s
        (Filter.Eventually.of_forall fun _ ↦ abs_nonneg _),
      ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ abs_nonneg _)]
  rw [hpiece_eq t, hpiece_eq t₀, ← Finset.sum_sub_distrib]
  calc |∑ i : Fin k, ((∫ z in (extChartAt 𝓘(ℝ, ℂ) (c i)) '' (A ∩ disjointed u i),
            ρ i (t, z) ∂b.addHaar) -
          (∫ z in (extChartAt 𝓘(ℝ, ℂ) (c i)) '' (A ∩ disjointed u i),
            ρ i (t₀, z) ∂b.addHaar))|
      ≤ ∑ i : Fin k, |(∫ z in (extChartAt 𝓘(ℝ, ℂ) (c i)) '' (A ∩ disjointed u i),
            ρ i (t, z) ∂b.addHaar) -
          (∫ z in (extChartAt 𝓘(ℝ, ℂ) (c i)) '' (A ∩ disjointed u i),
            ρ i (t₀, z) ∂b.addHaar)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i : Fin k, δ * (b.addHaar (K i)).toReal := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        set S_i := (extChartAt 𝓘(ℝ, ℂ) (c i)) '' (A ∩ disjointed u i)
        have hS_sub : S_i ⊆ K i :=
          (image_mono (inter_subset_right.trans (disjointed_subset u i))).trans (hu i).2.2.2.2
        have hcont_t : ContinuousOn (fun z ↦ ρ i (t, z)) (K i) :=
          (hρ_cont i).comp (continuous_const.prodMk continuous_id).continuousOn
            (fun z hz ↦ ⟨trivial, hK_tgt i hz⟩)
        have hcont_t0 : ContinuousOn (fun z ↦ ρ i (t₀, z)) (K i) :=
          (hρ_cont i).comp (continuous_const.prodMk continuous_id).continuousOn
            (fun z hz ↦ ⟨trivial, hK_tgt i hz⟩)
        have hint_t : IntegrableOn (fun z ↦ ρ i (t, z)) S_i b.addHaar :=
          (hcont_t.integrableOn_compact (hu i).2.2.1).mono_set hS_sub
        have hint_t0 : IntegrableOn (fun z ↦ ρ i (t₀, z)) S_i b.addHaar :=
          (hcont_t0.integrableOn_compact (hu i).2.2.1).mono_set hS_sub
        rw [← integral_sub hint_t hint_t0]
        calc |∫ z in S_i, (ρ i (t, z) - ρ i (t₀, z)) ∂b.addHaar|
            ≤ ∫ z in S_i, |ρ i (t, z) - ρ i (t₀, z)| ∂b.addHaar :=
              abs_integral_le_integral_abs
          _ ≤ ∫ _ in S_i, δ ∂b.addHaar := by
              have hS_fin : b.addHaar S_i < ⊤ :=
                (measure_mono hS_sub).trans_lt (hu i).2.2.1.measure_lt_top
              exact setIntegral_mono_on (hint_t.sub hint_t0).abs
                (integrableOn_const hS_fin.ne) (himg_meas i) (fun z hz ↦ ht i z (hS_sub hz))
          _ = δ * (b.addHaar S_i).toReal := by
              rw [setIntegral_const, smul_eq_mul, mul_comm, Measure.real]
          _ ≤ δ * (b.addHaar (K i)).toReal :=
              mul_le_mul_of_nonneg_left
                (ENNReal.toReal_mono (hu i).2.2.1.measure_lt_top.ne (measure_mono hS_sub)) hδ.le
    _ = δ * M := by rw [← Finset.mul_sum]
    _ ≤ ε := by
        dsimp only [δ]
        rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith : 0 < M + 1)]
        nlinarith

/-- `flatArea (β t)` varies continuously along any continuous family `β`. -/
theorem continuous_flatArea_of_continuousFamily {T : Type*} [TopologicalSpace T]
    {β : T → TranslationStructure S₀ p₀ κ}
    (hβ : TranslationStructure.IsContinuousFamily β) :
    Continuous (fun t ↦ flatArea (β t)) := by
  let _ : MeasurableSpace S₀ := borel S₀
  let _ : BorelSpace S₀ := ⟨rfl⟩
  rw [continuous_iff_continuousAt]
  intro t₀
  rw [ContinuousAt, Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [tendsto_areaMeasure_totalVariation_of_continuousFamily hβ t₀
    (half_pos hε)] with t ht
  rw [Real.dist_eq, ← areaMeasure_univ (β t), ← areaMeasure_univ (β t₀)]
  exact (ht Set.univ MeasurableSet.univ).trans_lt (half_lt_self hε)

end ContinuousFamilies

/-! ### 2. Generalized $C^1$ Stokes theorem and telescoping period-difference identities -/

section GeneralizedStokes

variable {S₀ : Type} [TopologicalSpace S₀] [T2Space S₀] [CompactSpace S₀] [ConnectedSpace S₀]
  [PathConnectedSpace S₀] [ChartedSpace ℂ S₀] [IsManifold 𝓘(ℝ, ℂ) ((⊤ : ℕ∞) : WithTop ℕ∞) S₀]
  {m : ℕ} {p₀ : Fin m → S₀} {κ : Fin m → ℕ}

private lemma integralTopForm_neg_form {M : Type} [TopologicalSpace M] [ChartedSpace ℂ M]
    (o : TauCeti.Manifold.Orientation 𝓘(ℝ, ℂ) M (Fin 2))
    (φ : TauCeti.RoughForm 𝓘(ℝ, ℂ) M ℝ 2) :
    TauCeti.integralTopForm o (-φ) = -TauCeti.integralTopForm o φ := by
  simpa [neg_one_smul] using TauCeti.integralTopForm_smul o (-1 : ℝ) φ

/-- Rescaled unit-interval path traversing `c : ℝ → S₀` from `c a` to `c b`. -/
def segmentPath {c : ℝ → S₀} (hc : Continuous c) (a b : ℝ) : Path (c a) (c b) where
  toFun t := c ((1 - (t : ℝ)) * a + (t : ℝ) * b)
  continuous_toFun := hc.comp (by fun_prop)
  source' := by simp
  target' := by simp

omit [T2Space S₀] [CompactSpace S₀] [ConnectedSpace S₀] [PathConnectedSpace S₀]
  [ChartedSpace ℂ S₀] [IsManifold 𝓘(ℝ, ℂ) ∞ S₀] in
@[simp] lemma segmentPath_apply {c : ℝ → S₀} (hc : Continuous c) (a b : ℝ) (t : unitInterval) :
    segmentPath hc a b t = c ((1 - (t : ℝ)) * a + (t : ℝ) * b) := rfl

omit [PathConnectedSpace S₀] in
/-- Helper: continuity of evaluating a continuous `1`-form `η` vanishing on an open neighborhood
`W` of `Set.range p₀` on a constant multiple `c • ω⁻¹` of the canonical flat frame. -/
private lemma continuous_eval_flatFrame {α : TranslationStructure S₀ p₀ κ}
    {η : TauCeti.RoughForm 𝓘(ℝ, ℂ) (ComplexSurface α) ℝ 1}
    (hη : TauCeti.IsSmoothForm 𝓘(ℝ, ℂ) 0 η) {W : Set S₀} (hWo : IsOpen W)
    (hWrange : Set.range p₀ ⊆ W) {ψ : S₀ → ℝ} (hψW : ∀ x ∈ W, ψ x = 0)
    (coeffNum : ℂ)
    (hψ_eq : ∀ (x₀ : ComplexSurface α) (y : S₀), y ∉ Set.range p₀ →
      toComplexSurface α y ∈ (chartAt ℂ x₀).source →
      ψ y = η (toComplexSurface α y)
        ![(trivializationAt ℂ (TangentSpace 𝓘(ℝ, ℂ)) x₀).symmL ℝ (toComplexSurface α y)
          (coeffNum / α.complexOneForm.coeff (chartAt ℂ x₀)
            (chartAt ℂ x₀ (toComplexSurface α y)))]) :
    Continuous ψ := by
  rw [continuous_iff_continuousAt]
  intro x
  by_cases hxW : x ∈ W
  · exact continuousAt_const.congr (Filter.eventually_of_mem (hWo.mem_nhds hxW)
      fun y hy ↦ (hψW y hy).symm)
  · have hxnot : x ∉ Set.range p₀ := fun h ↦ hxW (hWrange h)
    set x' := toComplexSurface α x
    have hopen_nc : IsOpen ((Set.range p₀)ᶜ : Set S₀) :=
      (Set.finite_range p₀).isClosed.isOpen_compl
    have hev : ψ =ᶠ[𝓝 x] fun y ↦
        η (toComplexSurface α y) ![(trivializationAt ℂ (TangentSpace 𝓘(ℝ, ℂ)) x').symmL ℝ
          (toComplexSurface α y) (coeffNum / α.complexOneForm.coeff (chartAt ℂ x')
            (chartAt ℂ x' (toComplexSurface α y)))] := by
      filter_upwards [hopen_nc.mem_nhds hxnot,
        ((chartAt ℂ x').open_source.preimage (toComplexSurface α).continuous).mem_nhds
          (mem_chart_source ℂ x')] with y hynot hys
      exact hψ_eq x' y hynot hys
    refine ContinuousAt.congr ?_ hev.symm
    have hcoeff_cont : ContinuousAt (fun y : ComplexSurface α ↦
        coeffNum / α.complexOneForm.coeff (chartAt ℂ x') (chartAt ℂ x' y)) x' := by
      refine continuousAt_const.div ?_ (complexOneForm_coeff_ne_zero_of_notMem_range α
        (IsManifold.chart_mem_maximalAtlas x') hxnot (mem_chart_source ℂ x'))
      have hana := (α.complexOneForm.holomorphicAt_iff_of_mem_maximalAtlas
        (IsManifold.chart_mem_maximalAtlas x') (mem_chart_source ℂ x')).mp
          (α.complexOneForm_holomorphic x')
      exact hana.continuousAt.comp ((chartAt ℂ x').continuousAt (mem_chart_source ℂ x'))
    have hη_triv : ∀ u : ℂ, ContinuousAt (fun y : ComplexSurface α ↦
        η y ![(trivializationAt ℂ (TangentSpace 𝓘(ℝ, ℂ)) x').symmL ℝ y u]) x' := fun u ↦ by
      have h := (TauCeti.isSmoothForm_iff_forall_contMDiffAt_trivializationAt_apply (n := 0)).mp
        hη x' ![u]
      have heq : (fun y : ComplexSurface α ↦
            η y ![(trivializationAt ℂ (TangentSpace 𝓘(ℝ, ℂ)) x').symmL ℝ y u]) =
          fun y : ComplexSurface α ↦
            η y (fun _ ↦ (trivializationAt ℂ (TangentSpace 𝓘(ℝ, ℂ)) x').symmL ℝ y u) := by
        funext y; congr 1; ext i; fin_cases i; rfl
      rw [heq]
      simpa [Function.comp_def] using h.continuousAt
    have hdecomp : (fun y : S₀ ↦ η (toComplexSurface α y)
          ![(trivializationAt ℂ (TangentSpace 𝓘(ℝ, ℂ)) x').symmL ℝ (toComplexSurface α y)
            (coeffNum / α.complexOneForm.coeff (chartAt ℂ x')
              (chartAt ℂ x' (toComplexSurface α y)))]) =
        fun y : S₀ ↦
          (coeffNum / α.complexOneForm.coeff (chartAt ℂ x')
            (chartAt ℂ x' (toComplexSurface α y))).re *
            η (toComplexSurface α y) ![(trivializationAt ℂ (TangentSpace 𝓘(ℝ, ℂ)) x').symmL ℝ
              (toComplexSurface α y) 1] +
          (coeffNum / α.complexOneForm.coeff (chartAt ℂ x')
            (chartAt ℂ x' (toComplexSurface α y))).im *
            η (toComplexSurface α y) ![(trivializationAt ℂ (TangentSpace 𝓘(ℝ, ℂ)) x').symmL ℝ
              (toComplexSurface α y) Complex.I] := by
      funext y
      set z := coeffNum / α.complexOneForm.coeff (chartAt ℂ x')
        (chartAt ℂ x' (toComplexSurface α y))
      set L := (trivializationAt ℂ (TangentSpace 𝓘(ℝ, ℂ)) x').symmL ℝ (toComplexSurface α y)
      have hz : z = z.re • (1 : ℂ) + z.im • Complex.I := by
        rw [Complex.real_smul, Complex.real_smul, mul_one, Complex.re_add_im]
      have hLz : L z = z.re • L 1 + z.im • L Complex.I := by
        conv_lhs => rw [hz]
        rw [map_add, map_smul, map_smul]
      rw [hLz]
      simpa only [smul_eq_mul] using
        altMap_fin1_smul_add (η (toComplexSurface α y)) z.re z.im (L 1) (L Complex.I)
    rw [hdecomp]
    have hto : ContinuousAt (toComplexSurface α) x := (toComplexSurface α).continuous.continuousAt
    exact ((Complex.continuous_re.continuousAt.comp (hcoeff_cont.comp hto)).mul
        ((hη_triv 1).comp hto)).add
      ((Complex.continuous_im.continuousAt.comp (hcoeff_cont.comp hto)).mul
        ((hη_triv Complex.I).comp hto))

/-- **Generalized $C^1$ Stokes Theorem**: for any orientation-preserving marked $C^1$
diffeomorphism `f` whose induced relative-homology map equates real relative periods of `α₁` and
`α₂`, there exist an open neighborhood `W` of `Set.range p₀`, a $C^1$ potential `φ` vanishing at
every `p₀ i`, and continuous functions `ψV, ψH : S₀ → ℝ` vanishing on `W` such that
`∫ ψV d(areaMeasure α₁) = flatArea α₂ - flatArea α₁`, the difference of imaginary periods is exact
on `W` (equal to `Δφ`) for arbitrary continuous paths, and along any $C^1$ curve avoiding
`Set.range p₀` it equals `∫ ((Re ω₁(c')) ψH + (Im ω₁(c')) ψV) + Δφ`. -/
theorem exists_stokesPotential_of_re_relPeriod_eq [MeasurableSpace S₀] [BorelSpace S₀]
    (hp₀ : Function.Injective p₀) (hm : 1 ≤ m)
    {α₁ α₂ : TranslationStructure S₀ p₀ κ}
    (f : S₀ ≃ₘ^(1 : WithTop ℕ∞)⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ S₀)
    (hfp : ∀ i : Fin m, f (p₀ i) = p₀ i)
    (hor : ∀ x, TauCeti.Manifold.Orientation.IsOrientationPreservingAt
      (complexSurfaceOrientation α₁) (complexSurfaceOrientation α₂) (liftDiffeo α₁ α₂ f) x)
    (hre : ∀ z : RelHomology S₀ m,
      (relPeriod hm p₀ α₂ (relMap hm p₀ ⟨f, f.continuous⟩ hfp z)).re =
        (relPeriod hm p₀ α₁ z).re) :
    ∃ (W : Set S₀) (φ : ComplexSurface α₁ → ℝ) (ψV ψH : S₀ → ℝ),
      IsOpen W ∧ Set.range p₀ ⊆ W ∧
      ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) 1 φ ∧
      Continuous ψV ∧ Continuous ψH ∧
      (∀ i : Fin m, φ (toComplexSurface α₁ (p₀ i)) = 0) ∧
      (∀ x ∈ W, ψV x = 0 ∧ ψH x = 0) ∧
      (∫ x, ψV x ∂(areaMeasure α₁) = flatArea α₂ - flatArea α₁) ∧
      (∀ {x y : S₀} (γ : Path x y), (∀ t : unitInterval, γ t ∈ W) →
        (translationPathPeriod α₂
          ((Path.Homotopic.Quotient.mk γ).map ⟨f, f.continuous⟩)).im -
          (translationPathPeriod α₁ (.mk γ)).im =
          φ (toComplexSurface α₁ y) - φ (toComplexSurface α₁ x)) ∧
      (∀ {c : ℝ → S₀} (hc : ContMDiff 𝓘(ℝ) 𝓘(ℝ, ℂ) 1 c) (a b : ℝ),
        (∀ t ∈ Set.uIcc a b, c t ∉ Set.range p₀) →
        (translationPathPeriod α₂
          ((Path.Homotopic.Quotient.mk (segmentPath hc.continuous a b)).map
            ⟨f, f.continuous⟩)).im -
          (translationPathPeriod α₁ (.mk (segmentPath hc.continuous a b))).im =
          (∫ t in a..b,
            (α₁.complexCovector (c t) (TauCeti.Manifold.curveVelocity 𝓘(ℝ, ℂ) c t)).re *
              ψH (c t) +
            (α₁.complexCovector (c t) (TauCeti.Manifold.curveVelocity 𝓘(ℝ, ℂ) c t)).im *
              ψV (c t)) +
          (φ (toComplexSurface α₁ (c b)) - φ (toComplexSurface α₁ (c a)))) := by
  set g := liftDiffeo α₁ α₂ f
  set x₀ : S₀ := p₀ ⟨0, hm⟩
  -- Step 1: Global `C¹` primitive `F₂` on `ComplexSurface α₂` for `Re ω₂ - (g⁻¹)^*(Re ω₁)`.
  have hloop_re : ∀ ℓ : Path x₀ x₀,
      (translationPathPeriod α₂ ((Path.Homotopic.Quotient.mk ℓ).map ⟨f, f.continuous⟩)).re =
        (translationPathPeriod α₁ (.mk ℓ)).re := by
    intro ℓ
    have hz := hre (relClass hm p₀ ℓ)
    rw [relMap_relClass, relPeriod_relClass, relPeriod_relClass,
      Path.Homotopic.Quotient.mk_cast, translationPathPeriod_cast,
      Path.Homotopic.Quotient.mk_map] at hz
    exact hz
  let F : S₀ → ℝ := fun x ↦
    let δ := PathConnectedSpace.somePath x₀ x
    (translationPathPeriod α₂ ((Path.Homotopic.Quotient.mk δ).map ⟨f, f.continuous⟩)).re -
      (translationPathPeriod α₁ (.mk δ)).re
  have hF_diff : ∀ {x y : S₀} (γ : Path x y),
      (translationPathPeriod α₂ ((Path.Homotopic.Quotient.mk γ).map ⟨f, f.continuous⟩)).re -
        (translationPathPeriod α₁ (.mk γ)).re = F y - F x := by
    intro x y γ
    set δx := PathConnectedSpace.somePath x₀ x
    set δy := PathConnectedSpace.somePath x₀ y
    have hℓ := hloop_re (δx.trans (γ.trans δy.symm))
    rw [← Path.Homotopic.Quotient.mk_map, Path.map_trans, Path.map_trans, ← Path.map_symm] at hℓ
    simp only [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm,
      Path.Homotopic.Quotient.mk_map, translationPathPeriod_trans, translationPathPeriod_symm,
      Complex.add_re, Complex.neg_re] at hℓ
    dsimp only [F]
    linarith
  let F₂ : ComplexSurface α₂ → ℝ := fun y ↦ F (f.symm ((toComplexSurface α₂).symm y))
  have hF₂_local : ∀ y₀ : ComplexSurface α₂, ∃ (h₁ : ComplexSurface α₁ → ℝ)
      (h₂ : ComplexSurface α₂ → ℝ) (U₁ : Set (ComplexSurface α₁)) (U₂ : Set (ComplexSurface α₂)),
      ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) ∞ h₁ ∧ ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) ∞ h₂ ∧
      g.symm y₀ ∈ U₁ ∧ y₀ ∈ U₂ ∧
      TauCeti.IsPrimitiveOn (reForm α₁.complexOneForm) h₁ U₁ ∧
      TauCeti.IsPrimitiveOn (reForm α₂.complexOneForm) h₂ U₂ ∧
      F₂ =ᶠ[𝓝 y₀] fun y ↦ h₂ y - h₁ (g.symm y) + (F₂ y₀ - h₂ y₀ + h₁ (g.symm y₀)) := by
    intro y₀
    obtain ⟨h₁, hh₁_cd, U₁, hx₁U₁, hh₁U₁⟩ := TauCeti.exists_contMDiff_isPrimitiveOn (r := (⊤ : ℕ∞))
      (by simp) (isSmoothForm_reForm α₁.complexOneForm α₁.complexOneForm_holomorphic)
      (mextDeriv_reForm α₁.complexOneForm α₁.complexOneForm_holomorphic) (g.symm y₀)
    obtain ⟨h₂, hh₂_cd, U₂, hy₀U₂, hh₂U₂⟩ := TauCeti.exists_contMDiff_isPrimitiveOn (r := (⊤ : ℕ∞))
      (by simp) (isSmoothForm_reForm α₂.complexOneForm α₂.complexOneForm_holomorphic)
      (mextDeriv_reForm α₂.complexOneForm α₂.complexOneForm_holomorphic) y₀
    refine ⟨h₁, h₂, U₁, U₂, hh₁_cd, hh₂_cd, hx₁U₁, hy₀U₂, hh₁U₁, hh₂U₂, ?_⟩
    set e := chartAt ℂ y₀
    set V := U₂ ∩ g.symm ⁻¹' U₁ ∩ e.source
    have hVo : IsOpen V := (hh₂U₂.isOpen.inter (hh₁U₁.isOpen.preimage g.symm.continuous)).inter
      e.open_source
    have hy₀V : y₀ ∈ V := ⟨⟨hy₀U₂, hx₁U₁⟩, mem_chart_source ℂ y₀⟩
    obtain ⟨r, hrpos, hrball⟩ := Metric.isOpen_iff.mp
      (e.isOpen_image_of_subset_source hVo inter_subset_right) (e y₀) ⟨y₀, hy₀V, rfl⟩
    set B := e.source ∩ e ⁻¹' Metric.ball (e y₀) r
    have hBo : IsOpen B := e.continuousOn.isOpen_inter_preimage e.open_source Metric.isOpen_ball
    have hy₀B : y₀ ∈ B := ⟨mem_chart_source ℂ y₀, Metric.mem_ball_self hrpos⟩
    filter_upwards [hBo.mem_nhds hy₀B] with y hyB
    let γ₂ : Path y₀ y :=
      { toFun t := e.symm ((1 - (t : ℝ)) • e y₀ + (t : ℝ) • e y)
        continuous_toFun := by
          have hline :
              Continuous (fun t : unitInterval ↦ (1 - (t : ℝ)) • e y₀ + (t : ℝ) • e y) := by
            fun_prop
          refine e.continuousOn_symm.comp_continuous hline fun t ↦ ?_
          have hmem_ball : (1 - (t : ℝ)) • e y₀ + (t : ℝ) • e y ∈ Metric.ball (e y₀) r :=
            (convex_ball (e y₀) r) (Metric.mem_ball_self hrpos) hyB.2
              (sub_nonneg.mpr t.2.2) t.2.1 (by ring)
          obtain ⟨w, hwV, hwe⟩ := hrball hmem_ball
          exact hwe ▸ e.map_source hwV.2
        source' := by simp [e.left_inv (mem_chart_source ℂ y₀)]
        target' := by simp [e.left_inv hyB.1] }
    have hγ₂_mem : ∀ t : unitInterval, γ₂ t ∈ V := by
      intro t
      have hmem_ball : (1 - (t : ℝ)) • e y₀ + (t : ℝ) • e y ∈ Metric.ball (e y₀) r :=
        (convex_ball (e y₀) r) (Metric.mem_ball_self hrpos) hyB.2
          (sub_nonneg.mpr t.2.2) t.2.1 (by ring)
      obtain ⟨w, hwV, hwe⟩ := hrball hmem_ball
      have hsymm : e.symm ((1 - (t : ℝ)) • e y₀ + (t : ℝ) • e y) = w := by
        rw [← hwe, e.left_inv hwV.2]
      change e.symm ((1 - (t : ℝ)) • e y₀ + (t : ℝ) • e y) ∈ V
      rw [hsymm]
      exact hwV
    let γ_base : Path (f.symm ((toComplexSurface α₂).symm y₀))
        (f.symm ((toComplexSurface α₂).symm y)) :=
      γ₂.map (f.symm.continuous.comp (toComplexSurface α₂).symm.continuous)
    have hdiff := hF_diff γ_base
    have h2eq : (translationPathPeriod α₂ ((Path.Homotopic.Quotient.mk γ_base).map
        ⟨f, f.continuous⟩)).re = h₂ y - h₂ y₀ := by
      have hre2 : (translationPathPeriod α₂ ((Path.Homotopic.Quotient.mk γ_base).map
          ⟨f, f.continuous⟩)).re = TauCeti.pathClassIntegral (reForm α₂.complexOneForm)
            (.mk ((γ_base.map f.continuous).map (toComplexSurface α₂).continuous)) := by
        change (holomorphicPathPeriod α₂.complexOneForm _).re = _
        rw [← Path.Homotopic.Quotient.mk_map, ← Path.Homotopic.Quotient.mk_map]
        exact (pathClassIntegral_reForm α₂.complexOneForm α₂.complexOneForm_holomorphic _).symm
      rw [hre2]
      have hsub := TauCeti.pathClassIntegral_mk_eq_sub_of_isPrimitiveOn
        ((isSmoothForm_reForm α₂.complexOneForm α₂.complexOneForm_holomorphic).of_le (by simp))
        (mextDeriv_reForm α₂.complexOneForm α₂.complexOneForm_holomorphic) hh₂U₂
        ((γ_base.map f.continuous).map (toComplexSurface α₂).continuous)
        (fun t ↦ by
          change toComplexSurface α₂ (f (f.symm ((toComplexSurface α₂).symm (γ₂ t)))) ∈ U₂
          rw [f.apply_symm_apply, (toComplexSurface α₂).apply_symm_apply]
          exact (hγ₂_mem t).1.1)
      simpa [f.apply_symm_apply, (toComplexSurface α₂).apply_symm_apply] using hsub
    have h1eq : (translationPathPeriod α₁ (.mk γ_base)).re = h₁ (g.symm y) - h₁ (g.symm y₀) := by
      have hre1 : (translationPathPeriod α₁ (.mk γ_base)).re =
          TauCeti.pathClassIntegral (reForm α₁.complexOneForm)
            (.mk (γ_base.map (toComplexSurface α₁).continuous)) := by
        change (holomorphicPathPeriod α₁.complexOneForm _).re = _
        rw [← Path.Homotopic.Quotient.mk_map]
        exact (pathClassIntegral_reForm α₁.complexOneForm α₁.complexOneForm_holomorphic _).symm
      rw [hre1]
      exact TauCeti.pathClassIntegral_mk_eq_sub_of_isPrimitiveOn
        ((isSmoothForm_reForm α₁.complexOneForm α₁.complexOneForm_holomorphic).of_le (by simp))
        (mextDeriv_reForm α₁.complexOneForm α₁.complexOneForm_holomorphic) hh₁U₁
        (γ_base.map (toComplexSurface α₁).continuous)
        (fun t ↦ (hγ₂_mem t).1.2)
    rw [h2eq, h1eq] at hdiff
    dsimp only [F₂]
    linarith
  have hF₂_cd : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) 1 F₂ := by
    intro y₀
    obtain ⟨h₁, h₂, _, _, hh₁, hh₂, _, _, _, _, hev⟩ := hF₂_local y₀
    refine ContMDiffAt.congr_of_eventuallyEq ?_ hev
    exact (((hh₂.of_le (by simp) y₀).sub
      ((hh₁.of_le (by simp) (g.symm y₀)).comp y₀ (g.symm.contMDiff y₀))).add contMDiffAt_const)
  have hdF₂ : TauCeti.mextDeriv (TauCeti.RoughForm.ofFunction 𝓘(ℝ, ℂ) F₂) =
      reForm α₂.complexOneForm -
        TauCeti.mpullback 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) g.symm (reForm α₁.complexOneForm) := by
    funext y₀
    obtain ⟨h₁, h₂, U₁, U₂, hh₁, hh₂, hx₁U₁, hy₀U₂, hh₁U₁, hh₂U₂, hev⟩ := hF₂_local y₀
    ext v
    set L₂ : TangentSpace 𝓘(ℝ, ℂ) y₀ →L[ℝ] ℝ := mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) h₂ y₀
    set L₁ : TangentSpace 𝓘(ℝ, ℂ) y₀ →L[ℝ] ℝ :=
      (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) h₁ (g.symm y₀)).comp (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) g.symm y₀)
    have h2d : HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) h₂ y₀ L₂ :=
      (hh₂.mdifferentiable (by simp) y₀).hasMFDerivAt
    have h1d : HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) (fun y ↦ h₁ (g.symm y)) y₀ L₁ :=
      (hh₁.mdifferentiable (by simp) (g.symm y₀)).hasMFDerivAt.comp y₀
        (g.symm.mdifferentiable one_ne_zero y₀).hasMFDerivAt
    have hFd : HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) F₂ y₀ (L₂ - L₁) := by
      have h := (h2d.sub h1d).add
        (hasMFDerivAt_const (F₂ y₀ - h₂ y₀ + h₁ (g.symm y₀)) y₀ :
          HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) _ y₀ (0 : TangentSpace 𝓘(ℝ, ℂ) y₀ →L[ℝ] ℝ))
      exact (h.congr_mfderiv (add_zero (L₂ - L₁))).congr_of_eventuallyEq hev
    rw [TauCeti.mextDeriv_ofFunction, ContinuousAlternatingMap.ofSubsingleton_apply_apply,
      mvfderiv_apply_eq_mfderiv_apply, hFd.mfderiv]
    change (L₂ - L₁) (v 0) = _
    rw [FunLike.coe_sub, Pi.sub_apply,
      Pi.sub_apply, ContinuousAlternatingMap.sub_apply,
      TauCeti.mpullback_apply, ← hh₂U₂.mextDeriv_eq y₀ hy₀U₂,
      ← hh₁U₁.mextDeriv_eq (g.symm y₀) hx₁U₁,
      TauCeti.mextDeriv_ofFunction, TauCeti.mextDeriv_ofFunction,
      ContinuousAlternatingMap.ofSubsingleton_apply_apply,
      ContinuousAlternatingMap.ofSubsingleton_apply_apply,
      mvfderiv_apply_eq_mfderiv_apply, mvfderiv_apply_eq_mfderiv_apply]
    rfl
  -- Step 2: Apply Stokes on `ComplexSurface α₂` to `F₂ • Im ω₂` and pull back by `g`.
  have hstokes_area : flatArea α₂ - flatArea α₁ =
      TauCeti.integralTopForm (complexSurfaceOrientation α₁)
        ((reForm α₁.complexOneForm).wedge
          (TauCeti.mpullback 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) g (imForm α₂.complexOneForm) -
            imForm α₁.complexOneForm)) := by
    have hF₂im_sm : TauCeti.IsSmoothForm 𝓘(ℝ, ℂ) 1
        (fun y ↦ F₂ y • imForm α₂.complexOneForm y) :=
      ((isSmoothForm_imForm α₂.complexOneForm α₂.complexOneForm_holomorphic).of_le
        (m := 1) (by simp)).fun_smul hF₂_cd
    have hzero2 : TauCeti.integralTopForm (complexSurfaceOrientation α₂)
        (TauCeti.mextDeriv (fun y ↦ F₂ y • imForm α₂.complexOneForm y)) = 0 :=
      TauCeti.integralTopForm_mextDeriv_eq_zero (complexSurfaceOrientation α₂) hF₂im_sm
        (isClosed_tsupport _).isCompact
    have hd_eq : TauCeti.mextDeriv (fun y ↦ F₂ y • imForm α₂.complexOneForm y) =
        areaForm α₂.complexOneForm -
          (TauCeti.mpullback 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) g.symm (reForm α₁.complexOneForm)).wedge
            (imForm α₂.complexOneForm) := by
      funext y
      ext w
      have hw : w = ![w 0, w 1] := by ext i; fin_cases i <;> rfl
      rw [hw, TauCeti.mextDeriv_fun_smul_apply (hF₂_cd.mdifferentiable one_ne_zero y)
        ((isSmoothForm_imForm α₂.complexOneForm
          α₂.complexOneForm_holomorphic).contMDiff.mdifferentiable (by simp) y),
        mextDeriv_imForm α₂.complexOneForm α₂.complexOneForm_holomorphic]
      simp only [Pi.zero_apply, ContinuousAlternatingMap.coe_zero, mul_zero, add_zero,
        Pi.sub_apply, ContinuousAlternatingMap.sub_apply, areaForm_apply_pair,
        TauCeti.RoughForm.wedge_apply_one_one, imForm_apply, Matrix.cons_val_zero]
      have hmv : ∀ u : TangentSpace 𝓘(ℝ, ℂ) y,
          mvfderiv 𝓘(ℝ, ℂ) F₂ y u =
            (holomorphicRealCovector α₂.complexOneForm y u).re -
              TauCeti.mpullback 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) g.symm (reForm α₁.complexOneForm) y ![u] := by
        intro u
        have h1 := congrArg (fun A ↦ A ![u]) (congrFun hdF₂ y)
        simpa [TauCeti.mextDeriv_ofFunction] using h1
      rw [hmv (w 0), hmv (w 1)]
      ring
    have hint_a2 : TauCeti.IntegrableTopForm (areaForm α₂.complexOneForm) :=
      ((isSmoothForm_areaForm α₂.complexOneForm α₂.complexOneForm_holomorphic).of_le
        (m := 0) (by simp)).integrableTopForm (isClosed_tsupport _).isCompact Complex.basisOneI
    have hint_mix2 : TauCeti.IntegrableTopForm
        ((TauCeti.mpullback 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) g.symm (reForm α₁.complexOneForm)).wedge
          (imForm α₂.complexOneForm)) :=
      ((((isSmoothForm_reForm α₁.complexOneForm α₁.complexOneForm_holomorphic).of_le
          (m := 0) (by simp)).mpullback (by simpa using g.symm.contMDiff)).wedge
        ((isSmoothForm_imForm α₂.complexOneForm α₂.complexOneForm_holomorphic).of_le
          (m := 0) (by simp))).integrableTopForm (isClosed_tsupport _).isCompact Complex.basisOneI
    rw [hd_eq, sub_eq_add_neg,
      TauCeti.integralTopForm_add_of_integrable (complexSurfaceOrientation α₂) hint_a2
        hint_mix2.neg,
      integralTopForm_neg_form] at hzero2
    have hcoe : (g.toHomeomorph : ComplexSurface α₁ → ComplexSurface α₂) = g := rfl
    have hcov := g.toHomeomorph.isOpenEmbedding
      |>.integralTopForm_mpullback_of_isOrientationPreservingAt hor
        (φ := (TauCeti.mpullback 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) g.symm (reForm α₁.complexOneForm)).wedge
          (imForm α₂.complexOneForm))
        (by rw [g.toHomeomorph.surjective.range_eq]; exact subset_univ _)
    have hpb_re : TauCeti.mpullback 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) g
        (TauCeti.mpullback 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) g.symm (reForm α₁.complexOneForm)) =
        reForm α₁.complexOneForm := by
      rw [← TauCeti.mpullback_comp (g.mdifferentiable one_ne_zero)
        (g.symm.mdifferentiable one_ne_zero),
        show (g.symm : ComplexSurface α₂ → ComplexSurface α₁) ∘ g = id from
          funext g.symm_apply_apply,
        TauCeti.mpullback_id]
    rw [hcoe, TauCeti.mpullback_wedge, hpb_re] at hcov
    have harea2_eq : flatArea α₂ = TauCeti.integralTopForm (complexSurfaceOrientation α₁)
        ((reForm α₁.complexOneForm).wedge
          (TauCeti.mpullback 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) g (imForm α₂.complexOneForm))) := by
      change TauCeti.integralTopForm (complexSurfaceOrientation α₂)
        (areaForm α₂.complexOneForm) = _
      linarith
    have hint_mix1 : TauCeti.IntegrableTopForm
        ((reForm α₁.complexOneForm).wedge
          (TauCeti.mpullback 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) g (imForm α₂.complexOneForm))) :=
      (((isSmoothForm_reForm α₁.complexOneForm α₁.complexOneForm_holomorphic).of_le
        (m := 0) (by simp)).wedge
        (((isSmoothForm_imForm α₂.complexOneForm α₂.complexOneForm_holomorphic).of_le
          (m := 0) (by simp)).mpullback (by simpa using g.contMDiff))).integrableTopForm
        (isClosed_tsupport _).isCompact Complex.basisOneI
    have hint_a1 : TauCeti.IntegrableTopForm (areaForm α₁.complexOneForm) :=
      ((isSmoothForm_areaForm α₁.complexOneForm α₁.complexOneForm_holomorphic).of_le
        (m := 0) (by simp)).integrableTopForm (isClosed_tsupport _).isCompact Complex.basisOneI
    have hwedge_sub : (reForm α₁.complexOneForm).wedge
        (TauCeti.mpullback 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) g (imForm α₂.complexOneForm) -
          imForm α₁.complexOneForm) =
        (reForm α₁.complexOneForm).wedge
          (TauCeti.mpullback 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) g (imForm α₂.complexOneForm)) +
          -(areaForm α₁.complexOneForm) := by
      rw [sub_eq_add_neg, TauCeti.RoughForm.wedge_add_right]
      congr 1
      change (reForm α₁.complexOneForm).wedge (-imForm α₁.complexOneForm) =
        -((reForm α₁.complexOneForm).wedge (imForm α₁.complexOneForm))
      simpa [neg_one_smul] using
        TauCeti.RoughForm.wedge_smul_right (-1 : ℝ) (reForm α₁.complexOneForm)
          (imForm α₁.complexOneForm)
    rw [hwedge_sub, TauCeti.integralTopForm_add_of_integrable (complexSurfaceOrientation α₁)
        hint_mix1 hint_a1.neg,
      integralTopForm_neg_form, ← harea2_eq, sub_eq_add_neg]
    rfl
  -- Step 3: Local primitives of `Im ω₁, Im ω₂` at each marked point `p₀ i`, cut off by disjoint
  -- smooth bump functions `χ_i`.
  have hsep : ∀ i : Fin m, ∃ (U : Set (ComplexSurface α₁)) (h₁ : ComplexSurface α₁ → ℝ)
      (h₂ : ComplexSurface α₂ → ℝ) (V : Set (ComplexSurface α₂)),
      IsOpen U ∧ toComplexSurface α₁ (p₀ i) ∈ U ∧ U ⊆ g ⁻¹' V ∧
      (∀ j : Fin m, j ≠ i → toComplexSurface α₁ (p₀ j) ∉ closure U) ∧
      ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) ∞ h₁ ∧ ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) ∞ h₂ ∧
      h₁ (toComplexSurface α₁ (p₀ i)) = 0 ∧ h₂ (toComplexSurface α₂ (p₀ i)) = 0 ∧
      TauCeti.IsPrimitiveOn (imForm α₁.complexOneForm) h₁ U ∧
      TauCeti.IsPrimitiveOn (imForm α₂.complexOneForm) h₂ V := by
    intro i
    obtain ⟨h₁₀, hh₁₀, U₁, hiU₁, hprim₁⟩ := TauCeti.exists_contMDiff_isPrimitiveOn (r := (⊤ : ℕ∞))
      (by simp) (isSmoothForm_imForm α₁.complexOneForm α₁.complexOneForm_holomorphic)
      (mextDeriv_imForm α₁.complexOneForm α₁.complexOneForm_holomorphic)
      (toComplexSurface α₁ (p₀ i))
    obtain ⟨h₂₀, hh₂₀, V, hiV, hprim₂⟩ := TauCeti.exists_contMDiff_isPrimitiveOn (r := (⊤ : ℕ∞))
      (by simp) (isSmoothForm_imForm α₂.complexOneForm α₂.complexOneForm_holomorphic)
      (mextDeriv_imForm α₂.complexOneForm α₂.complexOneForm_holomorphic)
      (toComplexSurface α₂ (p₀ i))
    have hgi : g (toComplexSurface α₁ (p₀ i)) = toComplexSurface α₂ (p₀ i) := by
      change toComplexSurface α₂ (f (p₀ i)) = toComplexSurface α₂ (p₀ i)
      rw [hfp i]
    set S_excl : Set (ComplexSurface α₁) :=
      (fun j : Fin m ↦ toComplexSurface α₁ (p₀ j)) '' {j : Fin m | j ≠ i}
    have hopen0 : IsOpen ((U₁ ∩ g ⁻¹' V) \ S_excl) := by
      refine (hprim₁.isOpen.inter (hprim₂.isOpen.preimage g.continuous)).sdiff ?_
      exact ((Set.finite_range (fun j : Fin m ↦ toComplexSurface α₁ (p₀ j))).subset
        (by rintro _ ⟨j, -, rfl⟩; exact ⟨j, rfl⟩)).isClosed
    have hmem0 : toComplexSurface α₁ (p₀ i) ∈ (U₁ ∩ g ⁻¹' V) \ S_excl := by
      refine ⟨⟨hiU₁, ?_⟩, ?_⟩
      · simpa [hgi] using hiV
      · rintro ⟨j, hji, hj⟩; exact hji (hp₀ hj)
    obtain ⟨U, hUo, hiU_sub, hclU⟩ :=
      normal_exists_closure_subset isClosed_singleton hopen0 (Set.singleton_subset_iff.mpr hmem0)
    have hiU : toComplexSurface α₁ (p₀ i) ∈ U := hiU_sub rfl
    refine ⟨U, fun x ↦ h₁₀ x - h₁₀ (toComplexSurface α₁ (p₀ i)),
      fun y ↦ h₂₀ y - h₂₀ (toComplexSurface α₂ (p₀ i)), V,
      hUo, hiU, (subset_closure.trans hclU).trans (sdiff_subset.trans inter_subset_right),
      fun j hji hjcl ↦ (hclU hjcl).2 ⟨j, hji, rfl⟩,
      hh₁₀.sub contMDiff_const, hh₂₀.sub contMDiff_const, sub_self _, sub_self _,
      (hprim₁.add_const (-h₁₀ (toComplexSurface α₁ (p₀ i)))).mono hUo
        ((subset_closure.trans hclU).trans (sdiff_subset.trans inter_subset_left)),
      hprim₂.add_const (-h₂₀ (toComplexSurface α₂ (p₀ i)))⟩
  choose U₀ h₁ h₂ V hU₀o hiU₀ hU₀V _ hh₁ hh₂ hh₁0 hh₂0 hprim₁ hprim₂ using hsep
  have hdisj_U : ∃ U : Fin m → Set (ComplexSurface α₁),
      (∀ i, IsOpen (U i) ∧ toComplexSurface α₁ (p₀ i) ∈ U i ∧ U i ⊆ U₀ i) ∧
      Pairwise (Function.onFun Disjoint U) := by
    have hpair : ∀ i j : Fin m, i ≠ j →
        ∃ A B : Set (ComplexSurface α₁), IsOpen A ∧ IsOpen B ∧
          toComplexSurface α₁ (p₀ i) ∈ A ∧ toComplexSurface α₁ (p₀ j) ∈ B ∧ Disjoint A B :=
      fun _ _ hij ↦ t2_separation (fun h ↦ hij (hp₀ h))
    choose A B hAo hBo hiA hjB hAB using hpair
    refine ⟨fun i ↦ U₀ i ∩ (⋂ (j : Fin m) (hij : i ≠ j), A i j hij) ∩
        (⋂ (j : Fin m) (hji : j ≠ i), B j i hji), ?_, ?_⟩
    · intro i
      refine ⟨((hU₀o i).inter (isOpen_iInter_of_finite fun j ↦
          isOpen_iInter_of_finite fun hij ↦ hAo i j hij)).inter
        (isOpen_iInter_of_finite fun j ↦ isOpen_iInter_of_finite fun hji ↦ hBo j i hji),
        ⟨⟨hiU₀ i, Set.mem_iInter₂.mpr fun j hij ↦ hiA i j hij⟩,
          Set.mem_iInter₂.mpr fun j hji ↦ hjB j i hji⟩,
        inter_subset_left.trans inter_subset_left⟩
    · intro i j hij
      rw [Function.onFun, Set.disjoint_left]
      intro x hxi hxj
      exact Set.disjoint_left.mp (hAB i j hij)
        (Set.mem_iInter₂.mp hxi.1.2 j hij) (Set.mem_iInter₂.mp hxj.2 i hij)
  obtain ⟨U, hU, hUdisj⟩ := hdisj_U
  have hbump : ∀ i : Fin m, ∃ χ : SmoothBumpFunction 𝓘(ℝ, ℂ) (toComplexSurface α₁ (p₀ i)),
      tsupport (χ : ComplexSurface α₁ → ℝ) ⊆ U i := fun i ↦ by
    obtain ⟨χ, -, hχ⟩ := (SmoothBumpFunction.nhds_basis_tsupport (I := 𝓘(ℝ, ℂ))
      (toComplexSurface α₁ (p₀ i))).mem_iff.mp ((hU i).1.mem_nhds (hU i).2.1)
    exact ⟨χ, hχ⟩
  choose χ hχsub using hbump
  have hWi : ∀ i : Fin m, ∃ W_i : Set (ComplexSurface α₁),
      IsOpen W_i ∧ toComplexSurface α₁ (p₀ i) ∈ W_i ∧ W_i ⊆ U i ∧
      ∀ x ∈ W_i, (χ i : ComplexSurface α₁ → ℝ) x = 1 := fun i ↦ by
    obtain ⟨W_i, hW_sub, hWo, hiW⟩ := mem_nhds_iff.mp
      (Filter.inter_mem ((hU i).1.mem_nhds (hU i).2.1) (χ i).eventuallyEq_one)
    exact ⟨W_i, hWo, hiW, hW_sub.trans inter_subset_left, fun x hx ↦ (hW_sub hx).2⟩
  choose Wc hWco hiWc hWcU hWc1 using hWi
  let φ : ComplexSurface α₁ → ℝ := fun x ↦ ∑ i : Fin m, (χ i x) * (h₂ i (g x) - h₁ i x)
  have hφ_cd : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) 1 φ := by
    refine ContMDiff.sum fun i _ ↦ ?_
    exact contMDiff_of_tsupport fun x _ ↦
      ((χ i).contMDiff.of_le (by simp) x).mul
        ((((hh₂ i).of_le (by simp) (g x)).comp x (g.contMDiff x)).sub ((hh₁ i).of_le (by simp) x))
  have hφ_on_Wc : ∀ i : Fin m, ∀ x ∈ Wc i, φ x = h₂ i (g x) - h₁ i x := by
    intro i x hx
    dsimp only [φ]
    rw [Finset.sum_eq_single i]
    · rw [hWc1 i x hx, one_mul]
    · intro j _ hji
      have hxnot : x ∉ tsupport (χ j : ComplexSurface α₁ → ℝ) := fun hxts ↦
        Set.disjoint_left.mp (hUdisj hji) (hχsub j hxts) (hWcU i hx)
      rw [image_eq_zero_of_notMem_tsupport hxnot, zero_mul]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  have hφ_marked : ∀ i : Fin m, φ (toComplexSurface α₁ (p₀ i)) = 0 := by
    intro i
    rw [hφ_on_Wc i _ (hiWc i)]
    have hgi : g (toComplexSurface α₁ (p₀ i)) = toComplexSurface α₂ (p₀ i) := by
      change toComplexSurface α₂ (f (p₀ i)) = toComplexSurface α₂ (p₀ i); rw [hfp i]
    rw [hgi, hh₂0 i, hh₁0 i, sub_self]
  let dφ : TauCeti.RoughForm 𝓘(ℝ, ℂ) (ComplexSurface α₁) ℝ 1 :=
    TauCeti.mextDeriv (TauCeti.RoughForm.ofFunction 𝓘(ℝ, ℂ) φ)
  let η : TauCeti.RoughForm 𝓘(ℝ, ℂ) (ComplexSurface α₁) ℝ 1 :=
    TauCeti.mpullback 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) g (imForm α₂.complexOneForm) -
      imForm α₁.complexOneForm - dφ
  have hη_sm : TauCeti.IsSmoothForm 𝓘(ℝ, ℂ) 0 η := by
    have h1 : TauCeti.IsSmoothForm 𝓘(ℝ, ℂ) 0
        (TauCeti.mpullback 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) g (imForm α₂.complexOneForm)) :=
      ((isSmoothForm_imForm α₂.complexOneForm α₂.complexOneForm_holomorphic).of_le
        (m := 0) (by simp)).mpullback (by simpa using g.contMDiff)
    have h2 : TauCeti.IsSmoothForm 𝓘(ℝ, ℂ) 0 (imForm α₁.complexOneForm) :=
      (isSmoothForm_imForm α₁.complexOneForm α₁.complexOneForm_holomorphic).of_le (m := 0) (by simp)
    have h3 : TauCeti.IsSmoothForm 𝓘(ℝ, ℂ) 0 dφ :=
      TauCeti.IsSmoothForm.continuous_mextDeriv (TauCeti.isSmoothForm_ofFunction_iff.mpr hφ_cd)
    simpa only [η, sub_eq_add_neg] using (h1.add h2.neg).add h3.neg
  have hη_zero_on_Wc : ∀ i : Fin m, ∀ x ∈ Wc i, η x = 0 := by
    intro i x hx
    have hev : φ =ᶠ[𝓝 x] fun z ↦ h₂ i (g z) - h₁ i z :=
      Filter.eventually_of_mem ((hWco i).mem_nhds hx) (hφ_on_Wc i)
    have hd_x : dφ x =
        TauCeti.mpullback 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) g (imForm α₂.complexOneForm) x -
          imForm α₁.complexOneForm x := by
      ext v
      set L₂ : TangentSpace 𝓘(ℝ, ℂ) x →L[ℝ] ℝ :=
        (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) (h₂ i) (g x)).comp (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) g x)
      set L₁ : TangentSpace 𝓘(ℝ, ℂ) x →L[ℝ] ℝ := mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) (h₁ i) x
      have h2d : HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) (fun z ↦ h₂ i (g z)) x L₂ :=
        ((hh₂ i).mdifferentiable (by simp) (g x)).hasMFDerivAt.comp x
          (g.mdifferentiable one_ne_zero x).hasMFDerivAt
      have h1d : HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) (h₁ i) x L₁ :=
        ((hh₁ i).mdifferentiable (by simp) x).hasMFDerivAt
      have hφd : HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) φ x (L₂ - L₁) :=
        (h2d.sub h1d).congr_of_eventuallyEq hev
      have hxU0 : x ∈ U₀ i := (hU i).2.2 (hWcU i hx)
      have hgxV : g x ∈ V i := hU₀V i hxU0
      dsimp only [dφ]
      rw [TauCeti.mextDeriv_ofFunction, ContinuousAlternatingMap.ofSubsingleton_apply_apply,
        mvfderiv_apply_eq_mfderiv_apply, hφd.mfderiv]
      change (L₂ - L₁) (v 0) = _
      rw [FunLike.coe_sub, Pi.sub_apply,
        ContinuousAlternatingMap.sub_apply,
        TauCeti.mpullback_apply, ← (hprim₂ i).mextDeriv_eq (g x) hgxV,
        ← (hprim₁ i).mextDeriv_eq x hxU0, TauCeti.mextDeriv_ofFunction,
        TauCeti.mextDeriv_ofFunction, ContinuousAlternatingMap.ofSubsingleton_apply_apply,
        ContinuousAlternatingMap.ofSubsingleton_apply_apply,
        mvfderiv_apply_eq_mfderiv_apply, mvfderiv_apply_eq_mfderiv_apply]
      rfl
    simp [η, hd_x]
  -- Step 4: Stokes on `φ • Re ω₁` shows `∫ Re ω₁ ∧ dφ = 0`.
  have hstokes_dφ : TauCeti.integralTopForm (complexSurfaceOrientation α₁)
      ((reForm α₁.complexOneForm).wedge dφ) = 0 := by
    have hφre_sm : TauCeti.IsSmoothForm 𝓘(ℝ, ℂ) 1
        (fun x ↦ φ x • reForm α₁.complexOneForm x) :=
      ((isSmoothForm_reForm α₁.complexOneForm α₁.complexOneForm_holomorphic).of_le
        (m := 1) (by simp)).fun_smul hφ_cd
    have hzero1 : TauCeti.integralTopForm (complexSurfaceOrientation α₁)
        (TauCeti.mextDeriv (fun x ↦ φ x • reForm α₁.complexOneForm x)) = 0 :=
      TauCeti.integralTopForm_mextDeriv_eq_zero (complexSurfaceOrientation α₁) hφre_sm
        (isClosed_tsupport _).isCompact
    have hneg : TauCeti.mextDeriv (fun x ↦ φ x • reForm α₁.complexOneForm x) =
        -((reForm α₁.complexOneForm).wedge dφ) := by
      funext x
      ext w
      have hw : w = ![w 0, w 1] := by ext i; fin_cases i <;> rfl
      rw [hw, TauCeti.mextDeriv_fun_smul_apply (hφ_cd.mdifferentiable one_ne_zero x)
        ((isSmoothForm_reForm α₁.complexOneForm
          α₁.complexOneForm_holomorphic).contMDiff.mdifferentiable (by simp) x),
        mextDeriv_reForm α₁.complexOneForm α₁.complexOneForm_holomorphic]
      simp only [Pi.zero_apply, ContinuousAlternatingMap.coe_zero, mul_zero, add_zero,
        Pi.neg_apply, ContinuousAlternatingMap.neg_apply, TauCeti.RoughForm.wedge_apply_one_one,
        dφ, TauCeti.mextDeriv_ofFunction, ContinuousAlternatingMap.ofSubsingleton_apply_apply,
        Matrix.cons_val_zero]
      ring
    rw [hneg, integralTopForm_neg_form] at hzero1
    linarith
  -- Step 5: Define `W`, `ψV`, `ψH` and verify continuity and all conclusions.
  let W : Set S₀ := (toComplexSurface α₁) ⁻¹' (⋃ i : Fin m, Wc i)
  let ψV : S₀ → ℝ := fun x ↦
    η (toComplexSurface α₁ x) ![complexVerticalVec α₁ (toComplexSurface α₁ x)]
  let ψH : S₀ → ℝ := fun x ↦
    η (toComplexSurface α₁ x) ![complexHorizontalVec α₁ (toComplexSurface α₁ x)]
  have hWo : IsOpen W := (isOpen_iUnion hWco).preimage (toComplexSurface α₁).continuous
  have hWrange : Set.range p₀ ⊆ W := by
    rintro _ ⟨i, rfl⟩
    exact Set.mem_iUnion.mpr ⟨i, hiWc i⟩
  have hψ_zero_W : ∀ x ∈ W, ψV x = 0 ∧ ψH x = 0 := by
    intro x hx
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hx
    simp [ψV, ψH, hη_zero_on_Wc i (toComplexSurface α₁ x) hi]
  have hψV_cont : Continuous ψV :=
    continuous_eval_flatFrame hη_sm hWo hWrange (fun x hx ↦ (hψ_zero_W x hx).1) Complex.I
      (fun x₀ y hynot hys ↦ by
        dsimp only [ψV]
        rw [complexVerticalVec_eq_symmL α₁ x₀ hynot hys])
  have hψH_cont : Continuous ψH :=
    continuous_eval_flatFrame hη_sm hWo hWrange (fun x hx ↦ (hψ_zero_W x hx).2) 1
      (fun x₀ y hynot hys ↦ by
        dsimp only [ψH]
        rw [complexHorizontalVec_eq_symmL α₁ x₀ hynot hys, one_div])
  have hint_ψV : ∫ x, ψV x ∂(areaMeasure α₁) = flatArea α₂ - flatArea α₁ := by
    rw [integral_areaMeasure_eq_integralTopForm α₁ hψV_cont, hstokes_area]
    have hwedge_eq : (fun x : ComplexSurface α₁ ↦
        ψV ((toComplexSurface α₁).symm x) • areaForm α₁.complexOneForm x) =
        (reForm α₁.complexOneForm).wedge η := by
      funext x
      have h1 := wedge_reForm_eq_smul_areaForm α₁ η (fun i ↦ hη_zero_on_Wc i _ (hiWc i)) x
      dsimp only [ψV]
      rw [(toComplexSurface α₁).apply_symm_apply]
      exact h1.symm
    rw [hwedge_eq]
    have hη_split : (reForm α₁.complexOneForm).wedge η =
        (reForm α₁.complexOneForm).wedge
          (TauCeti.mpullback 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) g (imForm α₂.complexOneForm) -
            imForm α₁.complexOneForm) +
        -((reForm α₁.complexOneForm).wedge dφ) := by
      rw [show η = (TauCeti.mpullback 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) g (imForm α₂.complexOneForm) -
          imForm α₁.complexOneForm) + (-dφ) from sub_eq_add_neg _ _,
        TauCeti.RoughForm.wedge_add_right]
      congr 1
      simpa [neg_one_smul] using
        TauCeti.RoughForm.wedge_smul_right (-1 : ℝ) (reForm α₁.complexOneForm) dφ
    have h1_int : TauCeti.IntegrableTopForm
        ((reForm α₁.complexOneForm).wedge
          (TauCeti.mpullback 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) g (imForm α₂.complexOneForm) -
            imForm α₁.complexOneForm)) := by
      have hdiff_sm : TauCeti.IsSmoothForm 𝓘(ℝ, ℂ) 0
          (TauCeti.mpullback 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) g (imForm α₂.complexOneForm) -
            imForm α₁.complexOneForm) := by
        simpa only [sub_eq_add_neg] using
          (((isSmoothForm_imForm α₂.complexOneForm α₂.complexOneForm_holomorphic).of_le
            (m := 0) (by simp)).mpullback (by simpa using g.contMDiff)).add
            ((isSmoothForm_imForm α₁.complexOneForm α₁.complexOneForm_holomorphic).of_le
              (m := 0) (by simp)).neg
      exact (((isSmoothForm_reForm α₁.complexOneForm α₁.complexOneForm_holomorphic).of_le
        (m := 0) (by simp)).wedge hdiff_sm).integrableTopForm
        (isClosed_tsupport _).isCompact Complex.basisOneI
    have h2_int : TauCeti.IntegrableTopForm ((reForm α₁.complexOneForm).wedge dφ) :=
      (((isSmoothForm_reForm α₁.complexOneForm α₁.complexOneForm_holomorphic).of_le
        (m := 0) (by simp)).wedge
        (TauCeti.IsSmoothForm.continuous_mextDeriv
          (TauCeti.isSmoothForm_ofFunction_iff.mpr hφ_cd))).integrableTopForm
        (isClosed_tsupport _).isCompact Complex.basisOneI
    rw [hη_split, TauCeti.integralTopForm_add_of_integrable (complexSurfaceOrientation α₁)
        h1_int h2_int.neg,
      integralTopForm_neg_form, hstokes_dφ, neg_zero, add_zero]
  have hW_exact : ∀ {x y : S₀} (γ : Path x y), (∀ t : unitInterval, γ t ∈ W) →
      (translationPathPeriod α₂ ((Path.Homotopic.Quotient.mk γ).map ⟨f, f.continuous⟩)).im -
        (translationPathPeriod α₁ (.mk γ)).im =
        φ (toComplexSurface α₁ y) - φ (toComplexSurface α₁ x) := by
    intro x y γ hγW
    obtain ⟨i, hi0⟩ := Set.mem_iUnion.mp (hγW 0)
    have hγ_in_i : ∀ t : unitInterval, toComplexSurface α₁ (γ t) ∈ Wc i := by
      set S_in : Set unitInterval := {t | toComplexSurface α₁ (γ t) ∈ Wc i}
      have hopen_in : IsOpen S_in :=
        (hWco i).preimage ((toComplexSurface α₁).continuous.comp γ.continuous)
      have hopen_out : IsOpen S_inᶜ := by
        have heq : S_inᶜ = ⋃ (j : Fin m) (_ : j ≠ i),
            ((toComplexSurface α₁).continuous.comp γ.continuous |> fun _ ↦
              (toComplexSurface α₁ ∘ γ) ⁻¹' Wc j) := by
          ext t; simp only [Set.mem_compl_iff, Set.mem_iUnion, Set.mem_preimage,
            Function.comp_apply]
          constructor
          · intro ht
            obtain ⟨j, hj⟩ := Set.mem_iUnion.mp (hγW t)
            exact ⟨j, fun hji ↦ ht (by change toComplexSurface α₁ (γ t) ∈ Wc i; rwa [← hji]), hj⟩
          · rintro ⟨j, hji, hj⟩ hti
            exact Set.disjoint_left.mp (hUdisj hji) (hWcU j hj) (hWcU i hti)
        rw [heq]
        exact isOpen_iUnion fun j ↦ isOpen_iUnion fun _ ↦
          (hWco j).preimage ((toComplexSurface α₁).continuous.comp γ.continuous)
      have hclopen : IsClopen S_in := ⟨isOpen_compl_iff.mp hopen_out, hopen_in⟩
      have huniv : S_in = Set.univ := hclopen.eq_univ ⟨0, hi0⟩
      intro t
      change t ∈ S_in
      rw [huniv]
      exact Set.mem_univ t
    have h1 : (translationPathPeriod α₁ (.mk γ)).im =
        h₁ i (toComplexSurface α₁ y) - h₁ i (toComplexSurface α₁ x) := by
      have him1 : (translationPathPeriod α₁ (.mk γ)).im =
          TauCeti.pathClassIntegral (imForm α₁.complexOneForm)
            (.mk (γ.map (toComplexSurface α₁).continuous)) := by
        change (holomorphicPathPeriod α₁.complexOneForm _).im = _
        rw [← Path.Homotopic.Quotient.mk_map]
        exact (pathClassIntegral_imForm α₁.complexOneForm α₁.complexOneForm_holomorphic _).symm
      rw [him1]
      exact TauCeti.pathClassIntegral_mk_eq_sub_of_isPrimitiveOn
        ((isSmoothForm_imForm α₁.complexOneForm α₁.complexOneForm_holomorphic).of_le (by simp))
        (mextDeriv_imForm α₁.complexOneForm α₁.complexOneForm_holomorphic) (hprim₁ i)
        (γ.map (toComplexSurface α₁).continuous)
        (fun t ↦ (hU i).2.2 (hWcU i (hγ_in_i t)))
    have h2 : (translationPathPeriod α₂ ((Path.Homotopic.Quotient.mk γ).map
        ⟨f, f.continuous⟩)).im =
        h₂ i (g (toComplexSurface α₁ y)) - h₂ i (g (toComplexSurface α₁ x)) := by
      have him2 : (translationPathPeriod α₂ ((Path.Homotopic.Quotient.mk γ).map
          ⟨f, f.continuous⟩)).im = TauCeti.pathClassIntegral (imForm α₂.complexOneForm)
            (.mk ((γ.map f.continuous).map (toComplexSurface α₂).continuous)) := by
        change (holomorphicPathPeriod α₂.complexOneForm _).im = _
        rw [← Path.Homotopic.Quotient.mk_map, ← Path.Homotopic.Quotient.mk_map]
        exact (pathClassIntegral_imForm α₂.complexOneForm α₂.complexOneForm_holomorphic _).symm
      rw [him2]
      exact TauCeti.pathClassIntegral_mk_eq_sub_of_isPrimitiveOn
        ((isSmoothForm_imForm α₂.complexOneForm α₂.complexOneForm_holomorphic).of_le (by simp))
        (mextDeriv_imForm α₂.complexOneForm α₂.complexOneForm_holomorphic) (hprim₂ i)
        ((γ.map f.continuous).map (toComplexSurface α₂).continuous)
        (fun t ↦ hU₀V i ((hU i).2.2 (hWcU i (hγ_in_i t))))
    have hx_in : toComplexSurface α₁ x ∈ Wc i := by simpa using hγ_in_i 0
    have hy_in : toComplexSurface α₁ y ∈ Wc i := by simpa using hγ_in_i 1
    rw [h1, h2, hφ_on_Wc i _ hx_in, hφ_on_Wc i _ hy_in]
    ring
  have hC1_seg : ∀ {c : ℝ → S₀} (hc : ContMDiff 𝓘(ℝ) 𝓘(ℝ, ℂ) 1 c) (a b : ℝ),
      (∀ t ∈ Set.uIcc a b, c t ∉ Set.range p₀) →
      (translationPathPeriod α₂
        ((Path.Homotopic.Quotient.mk (segmentPath hc.continuous a b)).map
          ⟨f, f.continuous⟩)).im -
        (translationPathPeriod α₁ (.mk (segmentPath hc.continuous a b))).im =
        (∫ t in a..b,
          (α₁.complexCovector (c t) (TauCeti.Manifold.curveVelocity 𝓘(ℝ, ℂ) c t)).re *
            ψH (c t) +
          (α₁.complexCovector (c t) (TauCeti.Manifold.curveVelocity 𝓘(ℝ, ℂ) c t)).im *
            ψV (c t)) +
        (φ (toComplexSurface α₁ (c b)) - φ (toComplexSurface α₁ (c a))) := by
    intro c hc a b hcnot
    set c₁ : ℝ → ComplexSurface α₁ := toComplexSurface α₁ ∘ c
    have hc₁ : ContMDiff 𝓘(ℝ) 𝓘(ℝ, ℂ) 1 c₁ := (contMDiff_toComplexSurface α₁).comp hc
    set σ : ℝ → ℝ := fun t ↦ (b - a) * t + a
    have hσ_eq : ∀ t : unitInterval, (segmentPath hc.continuous a b) t = c (σ t) := fun t ↦ by
      change c ((1 - (t : ℝ)) * a + (t : ℝ) * b) = c ((b - a) * (t : ℝ) + a)
      congr 1; ring
    have hc₁σ : ContMDiff 𝓘(ℝ) 𝓘(ℝ, ℂ) 1 (fun t ↦ c₁ (σ t)) :=
      hc₁.comp (by fun_prop : ContDiff ℝ 1 σ).contMDiff
    have h1 : (translationPathPeriod α₁ (.mk (segmentPath hc.continuous a b))).im =
        TauCeti.pathIntegral (imForm α₁.complexOneForm) c₁ a b := by
      have him1 : (translationPathPeriod α₁ (.mk (segmentPath hc.continuous a b))).im =
          TauCeti.pathClassIntegral (imForm α₁.complexOneForm)
            (.mk ((segmentPath hc.continuous a b).map (toComplexSurface α₁).continuous)) := by
        change (holomorphicPathPeriod α₁.complexOneForm _).im = _
        rw [← Path.Homotopic.Quotient.mk_map]
        exact (pathClassIntegral_imForm α₁.complexOneForm α₁.complexOneForm_holomorphic _).symm
      rw [him1,
        TauCeti.pathClassIntegral_mk_eq_pathIntegral
          ((isSmoothForm_imForm α₁.complexOneForm α₁.complexOneForm_holomorphic).of_le (by simp))
          (mextDeriv_imForm α₁.complexOneForm α₁.complexOneForm_holomorphic) hc₁σ
          (fun t ↦ congrArg (toComplexSurface α₁) (hσ_eq t)),
        TauCeti.pathIntegral_comp_mul_add
          ((isSmoothForm_imForm α₁.complexOneForm α₁.complexOneForm_holomorphic).of_le (by simp))
          hc₁]
      simp
    have h2 : (translationPathPeriod α₂
        ((Path.Homotopic.Quotient.mk (segmentPath hc.continuous a b)).map
          ⟨f, f.continuous⟩)).im =
        TauCeti.pathIntegral (TauCeti.mpullback 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) g (imForm α₂.complexOneForm))
          c₁ a b := by
      have hgc₁ : ContMDiff 𝓘(ℝ) 𝓘(ℝ, ℂ) 1 (g ∘ c₁) := g.contMDiff.comp hc₁
      have hgc₁σ : ContMDiff 𝓘(ℝ) 𝓘(ℝ, ℂ) 1 (fun t ↦ (g ∘ c₁) (σ t)) :=
        hgc₁.comp (by fun_prop : ContDiff ℝ 1 σ).contMDiff
      have him2 : (translationPathPeriod α₂
          ((Path.Homotopic.Quotient.mk (segmentPath hc.continuous a b)).map
            ⟨f, f.continuous⟩)).im =
          TauCeti.pathClassIntegral (imForm α₂.complexOneForm)
            (.mk (((segmentPath hc.continuous a b).map f.continuous).map
              (toComplexSurface α₂).continuous)) := by
        change (holomorphicPathPeriod α₂.complexOneForm _).im = _
        rw [← Path.Homotopic.Quotient.mk_map, ← Path.Homotopic.Quotient.mk_map]
        exact (pathClassIntegral_imForm α₂.complexOneForm α₂.complexOneForm_holomorphic _).symm
      rw [him2,
        TauCeti.pathClassIntegral_mk_eq_pathIntegral
          ((isSmoothForm_imForm α₂.complexOneForm α₂.complexOneForm_holomorphic).of_le (by simp))
          (mextDeriv_imForm α₂.complexOneForm α₂.complexOneForm_holomorphic) hgc₁σ
          (fun t ↦ by
            change toComplexSurface α₂ (f ((segmentPath hc.continuous a b) t)) =
              g (toComplexSurface α₁ (c (σ t)))
            rw [hσ_eq t]; rfl),
        TauCeti.pathIntegral_comp_mul_add
          ((isSmoothForm_imForm α₂.complexOneForm α₂.complexOneForm_holomorphic).of_le (by simp))
          hgc₁,
        TauCeti.pathIntegral_mpullback _ (fun t _ ↦ g.mdifferentiable one_ne_zero (c₁ t))
          (fun t _ ↦ hc₁.mdifferentiable one_ne_zero t)]
      simp
    have h3 : TauCeti.pathIntegral dφ c₁ a b =
        φ (toComplexSurface α₁ (c b)) - φ (toComplexSurface α₁ (c a)) :=
      TauCeti.pathIntegral_mextDeriv_ofFunction hφ_cd hc₁ a b
    have hint1 : IntervalIntegrable (fun t ↦ TauCeti.mpullback 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) g
        (imForm α₂.complexOneForm) (c₁ t) fun _ ↦ TauCeti.Manifold.curveVelocity 𝓘(ℝ, ℂ) c₁ t)
        volume a b :=
      (((isSmoothForm_imForm α₂.complexOneForm α₂.complexOneForm_holomorphic).of_le
        (by simp)).mpullback (by simpa using g.contMDiff)).intervalIntegrable_apply_curveVelocity
        hc₁ a b
    have hint2 : IntervalIntegrable (fun t ↦ imForm α₁.complexOneForm (c₁ t)
        fun _ ↦ TauCeti.Manifold.curveVelocity 𝓘(ℝ, ℂ) c₁ t) volume a b :=
      ((isSmoothForm_imForm α₁.complexOneForm α₁.complexOneForm_holomorphic).of_le
        (by simp)).intervalIntegrable_apply_curveVelocity hc₁ a b
    have hint3 : IntervalIntegrable (fun t ↦ dφ (c₁ t)
        fun _ ↦ TauCeti.Manifold.curveVelocity 𝓘(ℝ, ℂ) c₁ t) volume a b :=
      (TauCeti.IsSmoothForm.continuous_mextDeriv
        (TauCeti.isSmoothForm_ofFunction_iff.mpr hφ_cd)).intervalIntegrable_apply_curveVelocity
        hc₁ a b
    have hη_int : TauCeti.pathIntegral η c₁ a b =
        TauCeti.pathIntegral (TauCeti.mpullback 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) g (imForm α₂.complexOneForm))
          c₁ a b -
        TauCeti.pathIntegral (imForm α₁.complexOneForm) c₁ a b -
        TauCeti.pathIntegral dφ c₁ a b := by
      dsimp only [η]
      rw [TauCeti.pathIntegral_sub (hint1.sub hint2) hint3, TauCeti.pathIntegral_sub hint1 hint2]
    have hη_eval : TauCeti.pathIntegral η c₁ a b = ∫ t in a..b,
        (α₁.complexCovector (c t) (TauCeti.Manifold.curveVelocity 𝓘(ℝ, ℂ) c t)).re * ψH (c t) +
        (α₁.complexCovector (c t) (TauCeti.Manifold.curveVelocity 𝓘(ℝ, ℂ) c t)).im * ψV (c t) := by
      rw [TauCeti.pathIntegral_def]
      refine intervalIntegral.integral_congr fun t ht ↦ ?_
      set v₁ : TangentSpace 𝓘(ℝ, ℂ) (c₁ t) := TauCeti.Manifold.curveVelocity 𝓘(ℝ, ℂ) c₁ t
      have hv_eq : holomorphicRealCovector α₁.complexOneForm (c₁ t) v₁ =
          α₁.complexCovector (c t) (TauCeti.Manifold.curveVelocity 𝓘(ℝ, ℂ) c t) := by
        rw [complexCovector_eq_holomorphicRealCovector α₁]
        congr 1
        dsimp only [v₁]
        rw [TauCeti.Manifold.curveVelocity_apply, TauCeti.Manifold.curveVelocity_apply]
        have hcomp := mfderiv_comp (M := ℝ) (M' := S₀) (M'' := ComplexSurface α₁) t
          ((contMDiff_toComplexSurface α₁).mdifferentiable one_ne_zero (c t))
          (hc.mdifferentiable one_ne_zero t)
        exact congrArg (fun L : TangentSpace 𝓘(ℝ) t →L[ℝ] TangentSpace 𝓘(ℝ, ℂ) (c₁ t) ↦
          L (1 : TangentSpace 𝓘(ℝ) t)) hcomp
      have hdecomp := tangent_eq_re_smul_horiz_add_im_smul_vert α₁ (hcnot t ht) v₁
      have hvec1 : (fun _ : Fin 1 ↦ v₁) = ![v₁] := by ext i; fin_cases i; rfl
      rw [hvec1]
      conv_lhs => rw [hdecomp]
      dsimp only [c₁, Function.comp_apply] at hv_eq
      rw [altMap_fin1_smul_add, smul_eq_mul, smul_eq_mul, hv_eq]
      rfl
    rw [h1, h2]
    linarith [hη_int, hη_eval, h3]
  exact ⟨W, φ, ψV, ψH, hWo, hWrange, hφ_cd, hψV_cont, hψH_cont, hφ_marked, hψ_zero_W,
    hint_ψV, hW_exact, hC1_seg⟩

end GeneralizedStokes

end Dynamics
