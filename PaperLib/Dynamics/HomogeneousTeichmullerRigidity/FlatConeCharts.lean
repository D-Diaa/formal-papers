module

public import PaperLib.Dynamics.HomogeneousTeichmullerRigidity.PeriodFormStokes

import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import TauCeti.Geometry.Manifold.Connected
import TauCeti.Geometry.Manifold.ExtChartAt

/-!
# Flat Charts and Global Covector Comparability

Under standard Lean axioms, flat-geometry infrastructure for marked
`Dynamics.TranslationStructure`s on a compact
connected smooth surface `S₀`:

1. **Regular locus and connectedness**: defines `Dynamics.regularOpens` and
   `Dynamics.RegularSurface`, proving connectedness and path-connectedness of `(Set.range p₀)ᶜ`.
2. **Local flat charts and area-measure pushforward**: `Dynamics.exists_complexFlatChart` and
   `Dynamics.exists_flatChart` construct local flat charts sending `ω` to `dz` and pushing
   `Dynamics.areaMeasure` forward to Lebesgue `volume` on a Euclidean ball.
3. **Global covector comparability**: `Dynamics.exists_norm_complexCovector_le_mul` compares any
   two translation structures in the same stratum `(S₀, p₀, κ)` globally via analytic zero-order
   matching and compactness of `S₀`.
-/

@[expose] public section

noncomputable section

open Bundle Filter MeasureTheory Module Set Topology
open scoped ContDiff Dynamics ENNReal Manifold

namespace Dynamics

/-! ### 1. Regular locus and connectedness -/

section RegularLocus

variable {S₀ : Type} [TopologicalSpace S₀] [T2Space S₀] [CompactSpace S₀] [ConnectedSpace S₀]
  [ChartedSpace ℂ S₀] [IsManifold 𝓘(ℝ, ℂ) ((⊤ : ℕ∞) : WithTop ℕ∞) S₀]
  {m : ℕ} {p₀ : Fin m → S₀} {κ : Fin m → ℕ}

omit [T2Space S₀] [CompactSpace S₀] [IsManifold 𝓘(ℝ, ℂ) ((⊤ : ℕ∞) : WithTop ℕ∞) S₀] in
/-- Removing the finite marked set `Set.range p₀` from `S₀` leaves it connected. -/
theorem isConnected_compl_range : IsConnected (Set.range p₀)ᶜ := by
  have hrank : (1 : Cardinal) < Module.rank ℝ ℂ := by
    rw [← Module.finrank_eq_rank, Complex.finrank_real_complex]
    norm_num
  exact TauCeti.isConnected_compl_of_finite_of_one_lt_rank (E := ℂ) hrank (Set.finite_range p₀)

omit [T2Space S₀] [CompactSpace S₀] [IsManifold 𝓘(ℝ, ℂ) ((⊤ : ℕ∞) : WithTop ℕ∞) S₀] in
/-- Removing the finite marked set `Set.range p₀` from `S₀` leaves it path-connected. -/
theorem isPathConnected_compl_range : IsPathConnected (Set.range p₀)ᶜ := by
  have hrank : (1 : Cardinal) < Module.rank ℝ ℂ := by
    rw [← Module.finrank_eq_rank, Complex.finrank_real_complex]
    norm_num
  exact TauCeti.isPathConnected_compl_of_finite_of_one_lt_rank (E := ℂ) hrank (Set.finite_range p₀)

/-- The open regular locus `(toComplexSurface α '' Set.range p₀)ᶜ` inside `ComplexSurface α`. -/
def regularOpens (α : TranslationStructure S₀ p₀ κ) :
    TopologicalSpace.Opens (ComplexSurface α) :=
  ⟨(toComplexSurface α '' Set.range p₀)ᶜ,
    ((Set.finite_range p₀).image (toComplexSurface α)).isClosed.isOpen_compl⟩

/-- The regular open submanifold of `ComplexSurface α` obtained by removing the marked points. -/
abbrev RegularSurface (α : TranslationStructure S₀ p₀ κ) : Type := regularOpens α

@[simp] lemma mem_regularOpens_iff (α : TranslationStructure S₀ p₀ κ) (y : ComplexSurface α) :
    y ∈ regularOpens α ↔ (toComplexSurface α).symm y ∉ Set.range p₀ := by
  constructor
  · intro hy ⟨i, hi⟩
    apply hy
    exact ⟨p₀ i, ⟨i, rfl⟩, by simpa [← hi] using (toComplexSurface α).apply_symm_apply y⟩
  · rintro hy ⟨x, hx, rfl⟩
    apply hy
    simpa [(toComplexSurface α).symm_apply_apply x] using hx

/-- `RegularSurface α` is connected. -/
instance instConnectedSpaceRegularSurface (α : TranslationStructure S₀ p₀ κ) :
    ConnectedSpace (RegularSurface α) := by
  have hconn : IsConnected (regularOpens α : Set (ComplexSurface α)) := by
    have heq : (regularOpens α : Set (ComplexSurface α)) =
        toComplexSurface α '' (Set.range p₀)ᶜ := by
      ext y
      simp only [SetLike.mem_coe, mem_regularOpens_iff, Set.mem_image, Set.mem_compl_iff]
      exact ⟨fun h ↦ ⟨(toComplexSurface α).symm y, h, (toComplexSurface α).apply_symm_apply y⟩,
        fun ⟨x, hx, hxy⟩ ↦ by rwa [← hxy, (toComplexSurface α).symm_apply_apply]⟩
    rw [heq]
    exact isConnected_compl_range.image _ (toComplexSurface α).continuous.continuousOn
  exact isConnected_iff_connectedSpace.mp hconn

end RegularLocus

/-! ### 2. Local flat charts and Lebesgue pushforward of `areaMeasure` -/

section FlatCharts

variable {S₀ : Type} [TopologicalSpace S₀] [T2Space S₀] [CompactSpace S₀] [ConnectedSpace S₀]
  [ChartedSpace ℂ S₀] [IsManifold 𝓘(ℝ, ℂ) ((⊤ : ℕ∞) : WithTop ℕ∞) S₀]
  {m : ℕ} {p₀ : Fin m → S₀} {κ : Fin m → ℕ}

/-- Multiplication by a nonzero complex number as an `ℝ`-linear homeomorphism `ℂ ≃L[ℝ] ℂ`. -/
private def mulLeftRealCLE {c : ℂ} (hc : c ≠ 0) : ℂ ≃L[ℝ] ℂ :=
  { toFun := fun v ↦ c * v
    invFun := fun v ↦ c⁻¹ * v
    map_add' := fun u v ↦ mul_add c u v
    map_smul' := fun r v ↦ by simp [Complex.real_smul]; ring
    left_inv := fun v ↦ by simp [hc]
    right_inv := fun v ↦ by simp [hc]
    continuous_toFun := continuous_const.mul continuous_id
    continuous_invFun := continuous_const.mul continuous_id }

/-- The constant Euclidean area `2`-form `dx ∧ dy` on `ℂ`. -/
private def stdComplexAreaForm : TauCeti.RoughForm 𝓘(ℝ, ℂ) ℂ ℝ 2 :=
  TauCeti.RoughForm.wedge
    (fun z : ℂ ↦ (ContinuousAlternatingMap.ofSubsingleton ℝ ℂ ℝ (0 : Fin 1)
      Complex.reCLM).compContinuousLinearMap
        ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z) : TangentSpace 𝓘(ℝ, ℂ) z →L[ℝ] ℂ))
    (fun z : ℂ ↦ (ContinuousAlternatingMap.ofSubsingleton ℝ ℂ ℝ (0 : Fin 1)
      Complex.imCLM).compContinuousLinearMap
        ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z) : TangentSpace 𝓘(ℝ, ℂ) z →L[ℝ] ℂ))

private lemma stdComplexAreaForm_apply_pair (z : ℂ) (u v : TangentSpace 𝓘(ℝ, ℂ) z) :
    stdComplexAreaForm z ![u, v] =
      (NormedSpace.fromTangentSpace (𝕜 := ℝ) z u).re *
          (NormedSpace.fromTangentSpace (𝕜 := ℝ) z v).im -
        (NormedSpace.fromTangentSpace (𝕜 := ℝ) z v).re *
          (NormedSpace.fromTangentSpace (𝕜 := ℝ) z u).im := by
  rw [stdComplexAreaForm, TauCeti.RoughForm.wedge_apply_one_one]
  simp [ContinuousAlternatingMap.ofSubsingleton_apply_apply]

private lemma stdComplexAreaForm_measure_eq_volume :
    (let _ : Fact (Module.finrank ℝ ℂ = 2) := ⟨Complex.finrank_real_complex⟩;
      stdComplexAreaForm.measure = volume) := by
  let _ : Fact (Module.finrank ℝ ℂ = 2) := ⟨Complex.finrank_real_complex⟩
  dsimp only
  have hval : ∀ z : ℂ, stdComplexAreaForm z
      (fun i ↦ (NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm (Complex.basisOneI i)) = 1 := by
    intro z
    have hcomp : (fun i : Fin 2 ↦
          (NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm (Complex.basisOneI i)) =
        ![(NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm (1 : ℂ),
          (NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm Complex.I] := by
      funext i; fin_cases i <;> simp
    rw [hcomp, stdComplexAreaForm_apply_pair]
    simp
  rw [TauCeti.RoughForm.measure_eq_smul_addHaar Complex.basisOneI hval]
  rw [← Complex.toBasis_orthonormalBasisOneI, Complex.orthonormalBasisOneI.addHaar_eq_volume]
  change ENNReal.ofReal |(1 : ℝ)| • volume = volume
  simp

/-- Local smooth flat chart on `ComplexSurface α` around any regular point `toComplexSurface α x₀`,
identifying `α.complexOneForm` with `dz` and pushing `(areaForm α.complexOneForm).measure`
forward to Lebesgue `volume` on `Metric.ball 0 r`. -/
theorem exists_complexFlatChart [MeasurableSpace S₀] [BorelSpace S₀]
    (α : TranslationStructure S₀ p₀ κ) {x₀ : S₀} (hx₀ : x₀ ∉ Set.range p₀) :
    ∃ (Φ : OpenPartialHomeomorph (ComplexSurface α) ℂ) (r : ℝ),
      0 < r ∧ toComplexSurface α x₀ ∈ Φ.source ∧ Φ (toComplexSurface α x₀) = 0 ∧
      Φ.source ⊆ (regularOpens α : Set (ComplexSurface α)) ∧
      Φ.target = Metric.ball 0 r ∧
      ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ Φ Φ.source ∧
      ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ Φ.symm (Metric.ball 0 r) ∧
      (∀ y ∈ Φ.source, ∀ v : TangentSpace 𝓘(ℝ, ℂ) y,
        mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) Φ y v = holomorphicRealCovector α.complexOneForm y v) ∧
      (let _ : Fact (Module.finrank ℝ ℂ = 2) := ⟨Complex.finrank_real_complex⟩;
        Measure.map Φ ((areaForm α.complexOneForm).measure.restrict Φ.source) =
          volume.restrict (Metric.ball 0 r)) := by
  let _ : Fact (Module.finrank ℝ ℂ = 2) := ⟨Complex.finrank_real_complex⟩
  set y₀ : ComplexSurface α := toComplexSurface α x₀
  obtain ⟨hre, hhre_cd, U₁, hy₀U₁, hhreU₁⟩ := TauCeti.exists_contMDiff_isPrimitiveOn (r := (⊤ : ℕ∞))
    (by simp) (isSmoothForm_reForm α.complexOneForm α.complexOneForm_holomorphic)
    (mextDeriv_reForm α.complexOneForm α.complexOneForm_holomorphic) y₀
  obtain ⟨him, hhim_cd, U₂, hy₀U₂, hhimU₂⟩ := TauCeti.exists_contMDiff_isPrimitiveOn (r := (⊤ : ℕ∞))
    (by simp) (isSmoothForm_imForm α.complexOneForm α.complexOneForm_holomorphic)
    (mextDeriv_imForm α.complexOneForm α.complexOneForm_holomorphic) y₀
  let F : ComplexSurface α → ℂ := fun y ↦
    ((hre y - hre y₀ : ℝ) : ℂ) + ((him y - him y₀ : ℝ) : ℂ) * Complex.I
  have hFy₀ : F y₀ = 0 := by simp [F]
  have hF_cd : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ F := by
    have hre' : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) ∞ (fun y ↦ hre y - hre y₀) := hhre_cd.sub contMDiff_const
    have him' : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) ∞ (fun y ↦ him y - him y₀) := hhim_cd.sub contMDiff_const
    let mulI : ℝ →L[ℝ] ℂ :=
      { toFun := fun t ↦ (t : ℂ) * Complex.I
        map_add' := fun a b ↦ by simp [add_mul]
        map_smul' := fun r t ↦ by simp [Complex.real_smul]; ring }
    have hF_eq : F = (fun y ↦ Complex.ofRealCLM (hre y - hre y₀) + mulI (him y - him y₀)) := rfl
    rw [hF_eq]
    exact (Complex.ofRealCLM.contDiff.contMDiff.comp hre').add
      (mulI.contDiff.contMDiff.comp him')
  set e := chartAt ℂ y₀
  set U₀ : Set (ComplexSurface α) := U₁ ∩ U₂ ∩ (regularOpens α : Set (ComplexSurface α)) ∩ e.source
  have hU₀_open : IsOpen U₀ :=
    ((hhreU₁.isOpen.inter hhimU₂.isOpen).inter (regularOpens α).isOpen).inter e.open_source
  have hy₀U₀ : y₀ ∈ U₀ :=
    ⟨⟨⟨hy₀U₁, hy₀U₂⟩, (mem_regularOpens_iff α y₀).mpr (by simpa [y₀] using hx₀)⟩,
      mem_chart_source ℂ y₀⟩
  have hF_deriv : ∀ y ∈ U₀, ∀ v : TangentSpace 𝓘(ℝ, ℂ) y,
      mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) F y v = holomorphicRealCovector α.complexOneForm y v := by
    intro y hy v
    have hre_comp : Complex.reCLM ∘ F = hre - fun _ ↦ hre y₀ := by
      funext z; simp [F]
    have him_comp : Complex.imCLM ∘ F = him - fun _ ↦ him y₀ := by
      funext z; simp [F]
    have hF_md : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) F y := (hF_cd.mdifferentiable (by simp)) y
    have hre_md : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) hre y := (hhre_cd.mdifferentiable (by simp)) y
    have him_md : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) him y := (hhim_cd.mdifferentiable (by simp)) y
    have hre_eq : (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) F y v).re =
        (holomorphicRealCovector α.complexOneForm y v).re := by
      have hre_mf : HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) Complex.reCLM (F y) Complex.reCLM :=
        (Complex.reCLM.hasFDerivAt (x := F y)).hasMFDerivAt
      have hc := mfderiv_comp (I := 𝓘(ℝ, ℂ)) (I' := 𝓘(ℝ, ℂ)) (I'' := 𝓘(ℝ, ℝ)) y
        hre_mf.mdifferentiableAt hF_md
      have h1 := congrArg (fun L : TangentSpace 𝓘(ℝ, ℂ) y →L[ℝ] ℝ ↦ L v) hc
      rw [hre_comp, hre_mf.mfderiv] at h1
      have hsub : (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) (hre - fun _ ↦ hre y₀) y v : ℝ) =
          (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) hre y v : ℝ) := by
        have htr : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun t : ℝ ↦ t - hre y₀) (hre y)
            (ContinuousLinearMap.id ℝ ℝ) :=
          ((hasFDerivAt_id (hre y)).sub_const (hre y₀)).hasMFDerivAt
        have hcomp := mfderiv_comp (I := 𝓘(ℝ, ℂ)) (I' := 𝓘(ℝ, ℝ)) (I'' := 𝓘(ℝ, ℝ)) y
          htr.mdifferentiableAt hre_md
        have heq : (fun t : ℝ ↦ t - hre y₀) ∘ hre = hre - fun _ ↦ hre y₀ := rfl
        rw [heq, htr.mfderiv] at hcomp
        exact congrArg (fun L ↦ L v) hcomp
      have hprim := congrArg (fun A ↦ A ![v]) (hhreU₁.mextDeriv_eq y hy.1.1.1)
      simp only [TauCeti.mextDeriv_ofFunction, ContinuousAlternatingMap.ofSubsingleton_apply_apply,
        mvfderiv_apply_eq_mfderiv_apply, Matrix.cons_val_zero] at hprim
      rw [reForm_apply] at hprim
      exact h1.symm.trans (hsub.trans hprim)
    have him_eq : (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) F y v).im =
        (holomorphicRealCovector α.complexOneForm y v).im := by
      have him_mf : HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) Complex.imCLM (F y) Complex.imCLM :=
        (Complex.imCLM.hasFDerivAt (x := F y)).hasMFDerivAt
      have hc := mfderiv_comp (I := 𝓘(ℝ, ℂ)) (I' := 𝓘(ℝ, ℂ)) (I'' := 𝓘(ℝ, ℝ)) y
        him_mf.mdifferentiableAt hF_md
      have h1 := congrArg (fun L : TangentSpace 𝓘(ℝ, ℂ) y →L[ℝ] ℝ ↦ L v) hc
      rw [him_comp, him_mf.mfderiv] at h1
      have hsub : (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) (him - fun _ ↦ him y₀) y v : ℝ) =
          (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) him y v : ℝ) := by
        have htr : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun t : ℝ ↦ t - him y₀) (him y)
            (ContinuousLinearMap.id ℝ ℝ) :=
          ((hasFDerivAt_id (him y)).sub_const (him y₀)).hasMFDerivAt
        have hcomp := mfderiv_comp (I := 𝓘(ℝ, ℂ)) (I' := 𝓘(ℝ, ℝ)) (I'' := 𝓘(ℝ, ℝ)) y
          htr.mdifferentiableAt him_md
        have heq : (fun t : ℝ ↦ t - him y₀) ∘ him = him - fun _ ↦ him y₀ := rfl
        rw [heq, htr.mfderiv] at hcomp
        exact congrArg (fun L ↦ L v) hcomp
      have hprim := congrArg (fun A ↦ A ![v]) (hhimU₂.mextDeriv_eq y hy.1.1.2)
      simp only [TauCeti.mextDeriv_ofFunction, ContinuousAlternatingMap.ofSubsingleton_apply_apply,
        mvfderiv_apply_eq_mfderiv_apply, Matrix.cons_val_zero] at hprim
      rw [imForm_apply] at hprim
      exact h1.symm.trans (hsub.trans hprim)
    exact Complex.ext hre_eq him_eq
  -- Express `F` in `chartAt ℂ y₀` and apply the `C^∞` inverse function theorem.
  let f : ℂ → ℂ := F ∘ e.symm
  set z₀ : ℂ := e y₀
  have hz₀_tgt : z₀ ∈ e.target := e.map_source (mem_chart_source ℂ y₀)
  have hf_cd : ContDiffOn ℝ ∞ f e.target := by
    have he_cd : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ e.symm e.target :=
      contMDiffOn_chart_symm (I := 𝓘(ℝ, ℂ)) (H := ℂ) (x := y₀)
    have hcomp : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ f e.target :=
      hF_cd.comp_contMDiffOn he_cd
    exact contMDiffOn_iff_contDiffOn.mp hcomp
  have hf_fderiv : ∀ y (hyU₀ : y ∈ U₀),
      HasFDerivAt f
        ((mulLeftRealCLE (complexOneForm_coeff_ne_zero_of_notMem_range α
          (IsManifold.chart_mem_maximalAtlas y₀)
          ((mem_regularOpens_iff α y).mp hyU₀.1.2) hyU₀.2)) : ℂ →L[ℝ] ℂ) (e y) := by
    intro y hyU₀
    have hye : y ∈ e.source := hyU₀.2
    have hez : e y ∈ e.target := e.map_source hye
    have hf_diff : DifferentiableAt ℝ f (e y) :=
      ((hf_cd (e y) hez).contDiffAt (e.open_target.mem_nhds hez)).differentiableAt (by simp)
    refine hf_diff.hasFDerivAt.congr_fderiv ?_
    ext v
    set y' : ComplexSurface α := e.symm (e y)
    have hy' : y' = y := e.left_inv hye
    have hF_md : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) F y' :=
      (hF_cd.mdifferentiable (by simp)) y'
    have he_md : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) e.symm (e y) :=
      ((contMDiffOn_chart_symm (I := 𝓘(ℝ, ℂ)) (H := ℂ) (x := y₀) (n := (1 : WithTop ℕ∞))
        (e y) hez).mdifferentiableWithinAt one_ne_zero).mdifferentiableAt
        (e.open_target.mem_nhds hez)
    have hmf := mfderiv_comp (I := 𝓘(ℝ, ℂ)) (I' := 𝓘(ℝ, ℂ)) (I'' := 𝓘(ℝ, ℂ))
      (g := F) (f := (e.symm : ℂ → ComplexSurface α)) (e y) hF_md he_md
    set w₀ : TangentSpace 𝓘(ℝ, ℂ) (e y) := (NormedSpace.fromTangentSpace (𝕜 := ℝ) (e y)).symm v
    have h1 : fderiv ℝ f (e y) v =
        mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) F y' (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) e.symm (e y) w₀) := by
      have h2 := congrArg (fun L ↦ NormedSpace.fromTangentSpace (𝕜 := ℝ) (f (e y)) (L w₀)) hmf
      change NormedSpace.fromTangentSpace (𝕜 := ℝ) (f (e y))
          (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f (e y) w₀) =
        NormedSpace.fromTangentSpace (𝕜 := ℝ) (f (e y))
          (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) F y' (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) e.symm (e y) w₀)) at h2
      rw [mfderiv_eq_fderiv] at h2
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.apply_symm_apply,
        ContinuousLinearEquiv.coe_coe, w₀] at h2
      exact h2
    have hy'U₀ : y' ∈ U₀ := hy' ▸ hyU₀
    have hy'e : y' ∈ e.source := hy' ▸ hye
    rw [h1, hF_deriv y' hy'U₀,
      holomorphicRealCovector_eq_coeff_mul_mfderiv α.complexOneForm y₀ hy'e]
    have hcomp_id :
        mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) e y' (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) e.symm (e y) w₀) = w₀ := by
      have hev : (e : ComplexSurface α → ℂ) ∘ (e.symm : ℂ → ComplexSurface α) =ᶠ[𝓝 (e y)] id := by
        filter_upwards [e.open_target.mem_nhds hez] with w hw; exact e.right_inv hw
      have he_md' : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) e y' :=
        ((contMDiffOn_chart (I := 𝓘(ℝ, ℂ)) (H := ℂ) (x := y₀) (n := (1 : WithTop ℕ∞))
          y' hy'e).mdifferentiableWithinAt one_ne_zero).mdifferentiableAt
          (e.open_source.mem_nhds hy'e)
      have hc := mfderiv_comp (I := 𝓘(ℝ, ℂ)) (I' := 𝓘(ℝ, ℂ)) (I'' := 𝓘(ℝ, ℂ))
        (g := (e : ComplexSurface α → ℂ)) (f := (e.symm : ℂ → ComplexSurface α))
        (e y) he_md' he_md
      rw [hev.mfderiv_eq, mfderiv_id] at hc
      exact (congrArg (fun L ↦ L w₀) hc).symm
    change α.complexOneForm.coeff e (e y') *
      NormedSpace.fromTangentSpace (𝕜 := ℝ) (e y')
        (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) e y' (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) e.symm (e y) w₀)) =
      α.complexOneForm.coeff e (e y) * v
    rw [hcomp_id, hy']
    simp [w₀]
  have hf_at : ContDiffAt ℝ ∞ f z₀ := (hf_cd z₀ hz₀_tgt).contDiffAt (e.open_target.mem_nhds hz₀_tgt)
  have hf'_at := hf_fderiv y₀ hy₀U₀
  set ψ := hf_at.toOpenPartialHomeomorph f hf'_at (by simp)
  have hz₀_ψ : z₀ ∈ ψ.source := hf_at.mem_toOpenPartialHomeomorph_source hf'_at (by simp)
  have hf_z₀ : f z₀ = 0 := by simp [f, z₀, e.left_inv (mem_chart_source ℂ y₀), hFy₀]
  have hψ_z₀ : ψ z₀ = 0 := hf_z₀
  have h0_ψ : (0 : ℂ) ∈ ψ.target := hf_z₀ ▸ hf_at.image_mem_toOpenPartialHomeomorph_target hf'_at
    (by simp)
  have heU₀_open : IsOpen (e '' U₀) :=
    e.isOpen_image_of_subset_source hU₀_open (fun _ h ↦ h.2)
  set V_tgt : Set ℂ := ψ.target ∩ ψ.symm ⁻¹' (e '' U₀)
  have hV_open : IsOpen V_tgt :=
    ψ.continuousOn_symm.isOpen_inter_preimage ψ.open_target heU₀_open
  have h0_V : (0 : ℂ) ∈ V_tgt := by
    refine ⟨h0_ψ, ?_⟩
    have hinv : ψ.symm 0 = z₀ := by
      simpa [hψ_z₀] using ψ.left_inv hz₀_ψ
    rw [Set.mem_preimage, hinv]
    exact ⟨y₀, hy₀U₀, rfl⟩
  obtain ⟨r, hrpos, hrball⟩ := Metric.isOpen_iff.mp hV_open 0 h0_V
  let Φ : OpenPartialHomeomorph (ComplexSurface α) ℂ :=
    (e.trans ψ).trans (OpenPartialHomeomorph.ofSet (Metric.ball 0 r) Metric.isOpen_ball)
  have hΦ_tgt : Φ.target = Metric.ball 0 r := by
    ext w
    simp only [Φ, OpenPartialHomeomorph.trans_target, OpenPartialHomeomorph.ofSet_target,
      OpenPartialHomeomorph.ofSet_symm, OpenPartialHomeomorph.ofSet_apply, Set.mem_inter_iff,
      Set.mem_preimage]
    constructor
    · exact fun h ↦ h.1
    · intro hw
      have hwV := hrball hw
      refine ⟨hw, hwV.1, ?_⟩
      obtain ⟨y, hyU₀, hye⟩ := hwV.2
      exact hye ▸ e.map_source hyU₀.2
  have hΦ_src_sub : Φ.source ⊆ U₀ := by
    intro y hy
    have hye : y ∈ e.source := hy.1.1
    have hΦy : Φ y ∈ Metric.ball 0 r := hy.2
    have hwV := hrball hΦy
    have hψ_eq : ψ.symm (Φ y) = e y := ψ.left_inv hy.1.2
    have he_mem : e y ∈ e '' U₀ := hψ_eq ▸ hwV.2
    obtain ⟨y', hy'U₀, hy'e⟩ := he_mem
    have : y' = y := e.injOn hy'U₀.2 hye hy'e
    exact this ▸ hy'U₀
  have hΦ_eq_F : ∀ y ∈ Φ.source, Φ y = F y := by
    intro y hy
    change ψ (e y) = F y
    change f (e y) = F y
    simp [f, e.left_inv hy.1.1]
  have hy₀_Φ : y₀ ∈ Φ.source := by
    refine ⟨⟨mem_chart_source ℂ y₀, hz₀_ψ⟩, ?_⟩
    change ψ z₀ ∈ Metric.ball 0 r
    rw [hψ_z₀]; exact Metric.mem_ball_self hrpos
  have hΦ_y₀ : Φ y₀ = 0 := (hΦ_eq_F y₀ hy₀_Φ).trans hFy₀
  have hΦ_cd : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ Φ Φ.source :=
    hF_cd.contMDiffOn.congr hΦ_eq_F
  have hψ_symm_cd : ContDiffOn ℝ ∞ ψ.symm (Metric.ball 0 r) := by
    intro w hw
    have hwV := hrball hw
    obtain ⟨y, hyU₀, hye⟩ := hwV.2
    have hψw_etgt : ψ.symm w ∈ e.target := hye ▸ e.map_source hyU₀.2
    have hf'_w : HasFDerivAt f
        ((mulLeftRealCLE (complexOneForm_coeff_ne_zero_of_notMem_range α
          (IsManifold.chart_mem_maximalAtlas y₀)
          ((mem_regularOpens_iff α y).mp hyU₀.1.2) hyU₀.2)) : ℂ →L[ℝ] ℂ) (ψ.symm w) := by
      rw [← hye]; exact hf_fderiv y hyU₀
    exact (ψ.contDiffAt_symm hwV.1 hf'_w
      ((hf_cd (ψ.symm w) hψw_etgt).contDiffAt (e.open_target.mem_nhds hψw_etgt))).contDiffWithinAt
  have hΦ_symm_cd : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ Φ.symm (Metric.ball 0 r) := by
    have he_cd : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ e.symm e.target :=
      contMDiffOn_chart_symm (I := 𝓘(ℝ, ℂ)) (H := ℂ) (x := y₀)
    have hmaps : Set.MapsTo ψ.symm (Metric.ball 0 r) e.target := by
      intro w hw
      obtain ⟨y, hyU₀, hye⟩ := (hrball hw).2
      exact hye ▸ e.map_source hyU₀.2
    exact he_cd.comp (contMDiffOn_iff_contDiffOn.mpr hψ_symm_cd) hmaps
  have hΦ_deriv : ∀ y ∈ Φ.source, ∀ v : TangentSpace 𝓘(ℝ, ℂ) y,
      mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) Φ y v = holomorphicRealCovector α.complexOneForm y v := by
    intro y hy v
    have hev : Φ =ᶠ[𝓝 y] F := Filter.eventuallyEq_of_mem (Φ.open_source.mem_nhds hy) hΦ_eq_F
    rw [hev.mfderiv_eq]
    exact hF_deriv y (hΦ_src_sub hy) v
  refine ⟨Φ, r, hrpos, hy₀_Φ, hΦ_y₀, fun y hy ↦ (hΦ_src_sub hy).1.2, hΦ_tgt, hΦ_cd, hΦ_symm_cd,
    hΦ_deriv, ?_⟩
  dsimp only
  have hΦ_pull : ∀ y ∈ Φ.source,
      TauCeti.mpullback 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) Φ stdComplexAreaForm y = areaForm α.complexOneForm y := by
    intro y hy
    ext w
    have hw : w = ![w 0, w 1] := by ext i; fin_cases i <;> rfl
    rw [hw, TauCeti.mpullback_apply]
    have hcomp : (fun i ↦ mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) Φ y (![w 0, w 1] i)) =
        ![mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) Φ y (w 0), mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) Φ y (w 1)] := by
      ext i; fin_cases i <;> rfl
    rw [hcomp, stdComplexAreaForm_apply_pair, areaForm_apply_pair,
      hΦ_deriv y hy (w 0), hΦ_deriv y hy (w 1)]
    rfl
  have hΦ_aem : AEMeasurable Φ ((areaForm α.complexOneForm).measure.restrict Φ.source) :=
    Φ.continuousOn.aemeasurable Φ.open_source.measurableSet
  ext A hA
  rw [Measure.map_apply_of_aemeasurable hΦ_aem hA,
    Measure.restrict_apply' Φ.open_source.measurableSet,
    ← stdComplexAreaForm_measure_eq_volume, Measure.restrict_apply hA]
  set s : Set (ComplexSurface α) := Φ ⁻¹' A ∩ Φ.source
  have hS_meas : MeasurableSet s := by
    have hset : s = Subtype.val '' (Φ.source.domRestrict Φ ⁻¹' A) := by
      ext y; constructor
      · rintro ⟨hyA, hyS⟩; exact ⟨⟨y, hyS⟩, hyA, rfl⟩
      · rintro ⟨⟨y, hyS⟩, hyA, rfl⟩; exact ⟨hyA, hyS⟩
    rw [hset]
    exact (MeasurableEmbedding.subtype_coe Φ.open_source.measurableSet).measurableSet_image.mpr
      (hA.preimage Φ.continuousOn.domRestrict.measurable)
  have hS_sub_src : s ⊆ (extChartAt 𝓘(ℝ, ℂ) y₀).source := by
    intro y hy
    simpa [extChartAt_source] using (hΦ_src_sub hy.2).2
  have hS_sub : s ⊆ (extChartAt 𝓘(ℝ, ℂ) y₀).source ∩
      Φ ⁻¹' (extChartAt 𝓘(ℝ, ℂ) (0 : ℂ)).source := fun y hy ↦ ⟨hS_sub_src hy, by simp⟩
  have hΦ_img : Φ '' s = A ∩ Metric.ball 0 r := by
    rw [← hΦ_tgt]
    ext w; constructor
    · rintro ⟨y, ⟨hyA, hyS⟩, rfl⟩; exact ⟨hyA, Φ.map_source hyS⟩
    · rintro ⟨hwA, hwT⟩
      exact ⟨Φ.symm w, ⟨by simpa [Φ.right_inv hwT] using hwA, Φ.map_target hwT⟩, Φ.right_inv hwT⟩
  have himg_meas : MeasurableSet (extChartAt 𝓘(ℝ, ℂ) y₀ '' s) := by
    have hme := TauCeti.measurableEmbedding_extChartAt_restrict (I := 𝓘(ℝ, ℂ)) y₀
    have hset : extChartAt 𝓘(ℝ, ℂ) y₀ '' s =
        ((extChartAt 𝓘(ℝ, ℂ) y₀).source.domRestrict (extChartAt 𝓘(ℝ, ℂ) y₀)) ''
          (Subtype.val ⁻¹' s) := by
      ext z; constructor
      · rintro ⟨y, hys, rfl⟩; exact ⟨⟨y, hS_sub_src hys⟩, hys, rfl⟩
      · rintro ⟨⟨y, _⟩, hys, rfl⟩; exact ⟨y, hys, rfl⟩
    rw [hset]
    exact hme.measurableSet_image.mpr (hS_meas.preimage measurable_subtype_coe)
  set b := Module.finBasisOfFinrankEq ℝ ℂ Complex.finrank_real_complex
  have hcongr : ∫⁻ z in extChartAt 𝓘(ℝ, ℂ) y₀ '' s,
        ENNReal.ofReal |(areaForm α.complexOneForm).inChartAt y₀ z b| ∂b.addHaar =
      ∫⁻ z in extChartAt 𝓘(ℝ, ℂ) y₀ '' s,
        ENNReal.ofReal |(TauCeti.mpullback 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) Φ stdComplexAreaForm).inChartAt y₀ z b|
          ∂b.addHaar := by
    refine setLIntegral_congr_fun himg_meas ?_
    rintro _ ⟨y, hys, rfl⟩
    dsimp only
    rw [TauCeti.RoughForm.inChartAt_apply, TauCeti.RoughForm.inChartAt_apply,
      (extChartAt 𝓘(ℝ, ℂ) y₀).left_inv (hS_sub_src hys), hΦ_pull y hys.2]
  have hcov := stdComplexAreaForm.setLIntegral_ofReal_abs_inChartAt_mpullback b
    (ContinuousLinearEquiv.refl ℝ ℂ) (Φ.injOn.mono inter_subset_right)
    (fun y hy ↦ ((hΦ_cd y hy.2).mdifferentiableWithinAt (by simp)).mdifferentiableAt
      (Φ.open_source.mem_nhds hy.2))
    hS_meas.isChartMeasurable hS_sub b.addHaar
  have hb_refl : b.map (ContinuousLinearEquiv.refl ℝ ℂ).toLinearEquiv = b := by ext i; rfl
  have hμ_refl : b.addHaar.map (ContinuousLinearEquiv.refl ℝ ℂ) = b.addHaar := Measure.map_id
  rw [hb_refl, hμ_refl, hΦ_img] at hcov
  rw [TauCeti.RoughForm.measure_apply_of_subset _ hS_meas hS_sub_src, hcongr, hcov,
    stdComplexAreaForm.measure_apply_of_subset (hA.inter Metric.isOpen_ball.measurableSet)
      (by simp)]

/-- Local flat chart on the base surface `S₀` around any regular point `x₀ ∉ Set.range p₀`,
sending `α.complexCovector` to `dΨ` and pushing `areaMeasure α` forward to Lebesgue `volume` on
`Metric.ball 0 r`. -/
theorem exists_flatChart [MeasurableSpace S₀] [BorelSpace S₀]
    (α : TranslationStructure S₀ p₀ κ) {x₀ : S₀} (hx₀ : x₀ ∉ Set.range p₀) :
    ∃ (Ψ : OpenPartialHomeomorph S₀ ℂ) (r : ℝ),
      0 < r ∧ x₀ ∈ Ψ.source ∧ Ψ x₀ = 0 ∧
      Ψ.source ⊆ (Set.range p₀)ᶜ ∧
      Ψ.target = Metric.ball 0 r ∧
      ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 Ψ Ψ.source ∧
      ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 Ψ.symm (Metric.ball 0 r) ∧
      (∀ x ∈ Ψ.source, ∀ v : TangentSpace 𝓘(ℝ, ℂ) x,
        mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) Ψ x v = α.complexCovector x v) ∧
      Measure.map Ψ ((areaMeasure α).restrict Ψ.source) = volume.restrict (Metric.ball 0 r) := by
  let _ : Fact (Module.finrank ℝ ℂ = 2) := ⟨Complex.finrank_real_complex⟩
  obtain ⟨Φ, r, hrpos, hy₀Φ, hΦy₀, hΦreg, hΦtgt, hΦcd, hΦsymmcd, hΦderiv, hΦmap⟩ :=
    exists_complexFlatChart α hx₀
  let Ψ : OpenPartialHomeomorph S₀ ℂ := (toComplexSurface α).toOpenPartialHomeomorph.trans Φ
  have hΨ_src : Ψ.source = toComplexSurface α ⁻¹' Φ.source := by
    ext x; simp [Ψ]
  have hΨ_tgt : Ψ.target = Metric.ball 0 r := by
    rw [← hΦtgt]; ext w; simp [Ψ]
  have hx₀Ψ : x₀ ∈ Ψ.source := by simpa [hΨ_src] using hy₀Φ
  have hΨx₀ : Ψ x₀ = 0 := hΦy₀
  have hΨreg : Ψ.source ⊆ (Set.range p₀)ᶜ := by
    intro x hx
    have hreg := hΦreg (by simpa [hΨ_src] using hx)
    simpa [mem_regularOpens_iff] using hreg
  have hΨcd : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 Ψ Ψ.source :=
    (hΦcd.of_le (by simp)).comp (contMDiff_toComplexSurface α).contMDiffOn
      (fun x hx ↦ by simpa [hΨ_src] using hx)
  have hΨsymmcd : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 Ψ.symm (Metric.ball 0 r) := by
    have hcomp : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 ((toComplexSurface α).symm ∘ Φ.symm)
        (Metric.ball 0 r) :=
      (contMDiff_fromComplexSurface α).comp_contMDiffOn (hΦsymmcd.of_le (by simp))
    exact hcomp.congr fun w _ ↦ rfl
  have hΨderiv : ∀ x ∈ Ψ.source, ∀ v : TangentSpace 𝓘(ℝ, ℂ) x,
      mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) Ψ x v = α.complexCovector x v := by
    intro x hx v
    have hΦx : toComplexSurface α x ∈ Φ.source := by simpa [hΨ_src] using hx
    have hΦ_md : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) Φ (toComplexSurface α x) :=
      ((hΦcd _ hΦx).mdifferentiableWithinAt (by simp)).mdifferentiableAt
        (Φ.open_source.mem_nhds hΦx)
    have hto_md : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (toComplexSurface α) x :=
      ((contMDiff_toComplexSurface α).mdifferentiable one_ne_zero) x
    have hc := mfderiv_comp (I := 𝓘(ℝ, ℂ)) (I' := 𝓘(ℝ, ℂ)) (I'' := 𝓘(ℝ, ℂ)) x hΦ_md hto_md
    change (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (Φ ∘ toComplexSurface α) x) v = α.complexCovector x v
    rw [hc, ContinuousLinearMap.comp_apply, hΦderiv _ hΦx,
      ← complexCovector_eq_holomorphicRealCovector α]
  refine ⟨Ψ, r, hrpos, hx₀Ψ, hΨx₀, hΨreg, hΨ_tgt, hΨcd, hΨsymmcd, hΨderiv, ?_⟩
  have hΨ_aem : AEMeasurable Ψ ((areaMeasure α).restrict Ψ.source) :=
    Ψ.continuousOn.aemeasurable Ψ.open_source.measurableSet
  have hΦ_aem : AEMeasurable Φ ((areaForm α.complexOneForm).measure.restrict Φ.source) :=
    Φ.continuousOn.aemeasurable Φ.open_source.measurableSet
  ext A hA
  rw [Measure.map_apply_of_aemeasurable hΨ_aem hA,
    Measure.restrict_apply' Ψ.open_source.measurableSet, ← hΦmap,
    Measure.map_apply_of_aemeasurable hΦ_aem hA,
    Measure.restrict_apply' Φ.open_source.measurableSet]
  have hpre_meas : MeasurableSet (Ψ ⁻¹' A ∩ Ψ.source) := by
    have hset : Ψ ⁻¹' A ∩ Ψ.source = Subtype.val '' (Ψ.source.domRestrict Ψ ⁻¹' A) := by
      ext x; constructor
      · rintro ⟨hxA, hxS⟩; exact ⟨⟨x, hxS⟩, hxA, rfl⟩
      · rintro ⟨⟨x, hxS⟩, hxA, rfl⟩; exact ⟨hxA, hxS⟩
    rw [hset]
    exact (MeasurableEmbedding.subtype_coe Ψ.open_source.measurableSet).measurableSet_image.mpr
      (hA.preimage Ψ.continuousOn.domRestrict.measurable)
  have hdef : areaMeasure α =
      (TauCeti.RoughForm.measure (areaForm α.complexOneForm)).map (toComplexSurface α).symm := rfl
  rw [hdef, Measure.map_apply (toComplexSurface α).symm.continuous.measurable hpre_meas]
  congr 1
  ext y
  simp [Ψ]

end FlatCharts

/-! ### 3. Global covector comparability across a stratum -/

section GlobalCovectorComparability

variable {S₀ : Type} [TopologicalSpace S₀] [T2Space S₀] [CompactSpace S₀] [ConnectedSpace S₀]
  [ChartedSpace ℂ S₀] [IsManifold 𝓘(ℝ, ℂ) ((⊤ : ℕ∞) : WithTop ℕ∞) S₀]
  {m : ℕ} {p₀ : Fin m → S₀} {κ : Fin m → ℕ}

/-- Local analytic factorization of `α.complexOneForm.coeff` at a point `x₀` whose order is `k`. -/
private lemma exists_coeff_pow_factor (α : TranslationStructure S₀ p₀ κ) {x₀ : S₀} {k : ℕ}
    (hord : α.complexOneForm.order (toComplexSurface α x₀) = (k : ℤ)) :
    let e := chartAt ℂ (toComplexSurface α x₀)
    let w₀ := e (toComplexSurface α x₀)
    ∃ g : ℂ → ℂ, ContinuousAt g w₀ ∧ g w₀ ≠ 0 ∧
      ∀ᶠ w in 𝓝 w₀, α.complexOneForm.coeff e w = (w - w₀) ^ k * g w := by
  intro e w₀
  have hy₀ : toComplexSurface α x₀ ∈ e.source := mem_chart_source ℂ (toComplexSurface α x₀)
  have he : e ∈ IsManifold.maximalAtlas 𝓘(ℂ) 1 (ComplexSurface α) :=
    IsManifold.chart_mem_maximalAtlas (toComplexSurface α x₀)
  have hana : AnalyticAt ℂ (α.complexOneForm.coeff e) w₀ :=
    (α.complexOneForm.holomorphicAt_iff_of_mem_maximalAtlas he hy₀).mp
      (α.complexOneForm_holomorphic (toComplexSurface α x₀))
  have hmer : meromorphicOrderAt (α.complexOneForm.coeff e) w₀ = (k : ℤ) := by
    rw [← α.complexOneForm.order_eq_of_mem_maximalAtlas he hy₀]
    exact hord
  rw [hana.meromorphicOrderAt_eq] at hmer
  have hnat : analyticOrderAt (α.complexOneForm.coeff e) w₀ = (k : ℕ) := by
    have hne : analyticOrderAt (α.complexOneForm.coeff e) w₀ ≠ ⊤ := by
      intro ht; simp [ht] at hmer
    obtain ⟨n, hn⟩ := WithTop.ne_top_iff_exists.mp hne
    rw [← hn] at hmer ⊢
    change ((n : ℤ) : WithTop ℤ) = ((k : ℤ) : WithTop ℤ) at hmer
    have hnk : n = k := by exact_mod_cast WithTop.coe_injective hmer
    rw [hnk]; rfl
  obtain ⟨g, hga, hgne, hfg⟩ := hana.analyticOrderAt_eq_natCast.mp hnat
  refine ⟨g, hga.continuousAt, hgne, ?_⟩
  filter_upwards [hfg] with w hw
  simpa [smul_eq_mul] using hw

/-- Local covector comparability around a point `x₀ : S₀` where `α₁` and `α₂` share the same
vanishing order `k`. -/
private lemma exists_nhds_norm_complexCovector_le_mul (α₁ α₂ : TranslationStructure S₀ p₀ κ)
    {x₀ : S₀} {k : ℕ}
    (hord₁ : α₁.complexOneForm.order (toComplexSurface α₁ x₀) = (k : ℤ))
    (hord₂ : α₂.complexOneForm.order (toComplexSurface α₂ x₀) = (k : ℤ)) :
    ∃ U : Set S₀, IsOpen U ∧ x₀ ∈ U ∧ ∃ C : ℝ, 0 < C ∧
      ∀ x ∈ U, ∀ v : TangentSpace 𝓘(ℝ, ℂ) x,
        ‖α₂.complexCovector x v‖ ≤ C * ‖α₁.complexCovector x v‖ := by
  set y₁₀ : ComplexSurface α₁ := toComplexSurface α₁ x₀
  set y₂₀ : ComplexSurface α₂ := toComplexSurface α₂ x₀
  set e₁ := chartAt ℂ y₁₀
  set e₂ := chartAt ℂ y₂₀
  set w₁₀ : ℂ := e₁ y₁₀
  set w₂₀ : ℂ := e₂ y₂₀
  let φ : ComplexSurface α₁ → ComplexSurface α₂ := toComplexSurface α₂ ∘ (toComplexSurface α₁).symm
  have hφ_cd : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 φ :=
    (contMDiff_toComplexSurface α₂).comp (contMDiff_fromComplexSurface α₁)
  let h : ℂ → ℂ := e₂ ∘ φ ∘ e₁.symm
  set V : Set ℂ := e₁.target ∩ e₁.symm ⁻¹' (φ ⁻¹' e₂.source)
  have hV_open : IsOpen V :=
    e₁.continuousOn_symm.isOpen_inter_preimage e₁.open_target
      (e₂.open_source.preimage hφ_cd.continuous)
  have hw₁₀_V : w₁₀ ∈ V := by
    refine ⟨e₁.map_source (mem_chart_source ℂ y₁₀), ?_⟩
    simp only [Set.mem_preimage, w₁₀, e₁.left_inv (mem_chart_source ℂ y₁₀), φ, Function.comp_apply,
      y₁₀, (toComplexSurface α₁).symm_apply_apply]
    exact mem_chart_source ℂ y₂₀
  have hh_w₁₀ : h w₁₀ = w₂₀ := by
    simp only [h, Function.comp_apply, w₁₀, e₁.left_inv (mem_chart_source ℂ y₁₀), φ, y₁₀,
      (toComplexSurface α₁).symm_apply_apply, y₂₀, w₂₀]
  have hh_cd : ContDiffOn ℝ 1 h V := by
    have he₁_cd : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 e₁.symm V :=
      (contMDiffOn_chart_symm (I := 𝓘(ℝ, ℂ)) (H := ℂ) (x := y₁₀)).mono inter_subset_left
    have hφe₁_cd : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 (φ ∘ e₁.symm) V :=
      hφ_cd.comp_contMDiffOn he₁_cd
    have he₂_cd : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 e₂ e₂.source :=
      contMDiffOn_chart (I := 𝓘(ℝ, ℂ)) (H := ℂ) (x := y₂₀)
    exact contMDiffOn_iff_contDiffOn.mp (he₂_cd.comp hφe₁_cd (fun _ hw ↦ hw.2))
  have hh_at : ContDiffAt ℝ 1 h w₁₀ := (hh_cd w₁₀ hw₁₀_V).contDiffAt (hV_open.mem_nhds hw₁₀_V)
  set M : ℝ := ‖fderiv ℝ h w₁₀‖ + 1
  have hM_pos : 0 < M := by positivity
  have hderiv_ev : ∀ᶠ w in 𝓝 w₁₀, ‖fderiv ℝ h w‖ ≤ M := by
    have hcont_f : ContinuousAt (fun w ↦ ‖fderiv ℝ h w‖) w₁₀ :=
      continuous_norm.continuousAt.comp (hh_at.continuousAt_fderiv one_ne_zero)
    exact hcont_f.eventually (ge_mem_nhds (lt_add_one ‖fderiv ℝ h w₁₀‖))
  obtain ⟨g₁, hg₁_cont, hg₁_ne, hfg₁⟩ := exists_coeff_pow_factor α₁ hord₁
  obtain ⟨g₂, hg₂_cont, hg₂_ne, hfg₂⟩ := exists_coeff_pow_factor α₂ hord₂
  change ContinuousAt g₁ w₁₀ at hg₁_cont
  change g₁ w₁₀ ≠ 0 at hg₁_ne
  change ∀ᶠ w in 𝓝 w₁₀, α₁.complexOneForm.coeff e₁ w = (w - w₁₀) ^ k * g₁ w at hfg₁
  change ContinuousAt g₂ w₂₀ at hg₂_cont
  change g₂ w₂₀ ≠ 0 at hg₂_ne
  change ∀ᶠ z in 𝓝 w₂₀, α₂.complexOneForm.coeff e₂ z = (z - w₂₀) ^ k * g₂ z at hfg₂
  set c₁ : ℝ := ‖g₁ w₁₀‖ / 2
  set c₂ : ℝ := ‖g₂ w₂₀‖ + 1
  have hc₁_pos : 0 < c₁ := half_pos (norm_pos_iff.mpr hg₁_ne)
  have hc₂_pos : 0 < c₂ := by positivity
  have hg₁_ev : ∀ᶠ w in 𝓝 w₁₀, c₁ ≤ ‖g₁ w‖ :=
    (continuous_norm.continuousAt.comp hg₁_cont).eventually
      (le_mem_nhds (half_lt_self (norm_pos_iff.mpr hg₁_ne)))
  have hg₂_ev : ∀ᶠ z in 𝓝 w₂₀, ‖g₂ z‖ ≤ c₂ :=
    (continuous_norm.continuousAt.comp hg₂_cont).eventually
      (ge_mem_nhds (lt_add_one ‖g₂ w₂₀‖))
  have hh_cont : ContinuousAt h w₁₀ := hh_at.continuousAt
  have hfg₂_pull : ∀ᶠ w in 𝓝 w₁₀, α₂.complexOneForm.coeff e₂ (h w) = (h w - w₂₀) ^ k * g₂ (h w) :=
    hh_cont.tendsto.eventually (by rw [hh_w₁₀]; exact hfg₂)
  have hg₂_pull : ∀ᶠ w in 𝓝 w₁₀, ‖g₂ (h w)‖ ≤ c₂ :=
    hh_cont.tendsto.eventually (by rw [hh_w₁₀]; exact hg₂_ev)
  have hall : ∀ᶠ w in 𝓝 w₁₀,
      w ∈ V ∧ ‖fderiv ℝ h w‖ ≤ M ∧
      α₁.complexOneForm.coeff e₁ w = (w - w₁₀) ^ k * g₁ w ∧ c₁ ≤ ‖g₁ w‖ ∧
      α₂.complexOneForm.coeff e₂ (h w) = (h w - w₂₀) ^ k * g₂ (h w) ∧ ‖g₂ (h w)‖ ≤ c₂ :=
    (show ∀ᶠ w in 𝓝 w₁₀, w ∈ V from hV_open.mem_nhds hw₁₀_V).and <|
      hderiv_ev.and <| hfg₁.and <| hg₁_ev.and <| hfg₂_pull.and hg₂_pull
  obtain ⟨r, hrpos, hrball⟩ := Metric.eventually_nhds_iff_ball.mp hall
  have hh_diff : ∀ w ∈ Metric.ball w₁₀ r, DifferentiableAt ℝ h w := fun w hw ↦
    ((hh_cd w (hrball w hw).1).contDiffAt (hV_open.mem_nhds (hrball w hw).1)).differentiableAt
      one_ne_zero
  have hh_lip : ∀ w ∈ Metric.ball w₁₀ r, ‖h w - w₂₀‖ ≤ M * ‖w - w₁₀‖ := fun w hw ↦ by
    rw [← hh_w₁₀]
    exact (convex_ball w₁₀ r).norm_image_sub_le_of_norm_fderiv_le hh_diff
      (fun z hz ↦ (hrball z hz).2.1) (Metric.mem_ball_self hrpos) hw
  set U : Set S₀ := toComplexSurface α₁ ⁻¹' (e₁.source ∩ e₁ ⁻¹' Metric.ball w₁₀ r)
  have hU_open : IsOpen U :=
    (e₁.continuousOn.isOpen_inter_preimage e₁.open_source Metric.isOpen_ball).preimage
      (toComplexSurface α₁).continuous
  have hx₀U : x₀ ∈ U := ⟨mem_chart_source ℂ y₁₀, Metric.mem_ball_self hrpos⟩
  set C : ℝ := M ^ (k + 1) * (c₂ / c₁)
  have hC_pos : 0 < C := by positivity
  refine ⟨U, hU_open, hx₀U, C, hC_pos, fun x hx v ↦ ?_⟩
  set y₁ : ComplexSurface α₁ := toComplexSurface α₁ x
  set y₂ : ComplexSurface α₂ := toComplexSurface α₂ x
  have hy₁e₁ : y₁ ∈ e₁.source := hx.1
  set w : ℂ := e₁ y₁
  have hw_ball : w ∈ Metric.ball w₁₀ r := hx.2
  have hw_prop := hrball w hw_ball
  have hy₂e₂ : y₂ ∈ e₂.source := by
    have hmem : e₁.symm w ∈ φ ⁻¹' e₂.source := hw_prop.1.2
    simpa [w, e₁.left_inv hy₁e₁, φ, y₁, y₂] using hmem
  have hhw : h w = e₂ y₂ := by
    simp [h, w, e₁.left_inv hy₁e₁, φ, y₁, y₂]
  set u₁ : TangentSpace 𝓘(ℝ, ℂ) w :=
    mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (e₁ ∘ toComplexSurface α₁) x v
  have hcov₁ : α₁.complexCovector x v =
      α₁.complexOneForm.coeff e₁ w * NormedSpace.fromTangentSpace (𝕜 := ℝ) w u₁ := by
    rw [complexCovector_eq_holomorphicRealCovector α₁,
      holomorphicRealCovector_eq_coeff_mul_mfderiv α₁.complexOneForm y₁₀ hy₁e₁]
    have he₁_md : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) e₁ y₁ :=
      ((contMDiffOn_chart (I := 𝓘(ℝ, ℂ)) (H := ℂ) (x := y₁₀) (n := (1 : WithTop ℕ∞))
        y₁ hy₁e₁).mdifferentiableWithinAt one_ne_zero).mdifferentiableAt
        (e₁.open_source.mem_nhds hy₁e₁)
    have hto₁_md : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (toComplexSurface α₁) x :=
      ((contMDiff_toComplexSurface α₁).mdifferentiable one_ne_zero) x
    have hc := mfderiv_comp (I := 𝓘(ℝ, ℂ)) (I' := 𝓘(ℝ, ℂ)) (I'' := 𝓘(ℝ, ℂ)) x he₁_md hto₁_md
    change α₁.complexOneForm.coeff e₁ w *
        NormedSpace.fromTangentSpace (𝕜 := ℝ) w
          (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) e₁ y₁ (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (toComplexSurface α₁) x v)) =
      α₁.complexOneForm.coeff e₁ w * NormedSpace.fromTangentSpace (𝕜 := ℝ) w u₁
    congr 2
    exact (congrArg (fun L ↦ L v) hc).symm
  have hcov₂ : α₂.complexCovector x v =
      α₂.complexOneForm.coeff e₂ (h w) *
        fderiv ℝ h w (NormedSpace.fromTangentSpace (𝕜 := ℝ) w u₁) := by
    rw [complexCovector_eq_holomorphicRealCovector α₂,
      holomorphicRealCovector_eq_coeff_mul_mfderiv α₂.complexOneForm y₂₀ hy₂e₂, hhw]
    have he₂_md : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) e₂ y₂ :=
      ((contMDiffOn_chart (I := 𝓘(ℝ, ℂ)) (H := ℂ) (x := y₂₀) (n := (1 : WithTop ℕ∞))
        y₂ hy₂e₂).mdifferentiableWithinAt one_ne_zero).mdifferentiableAt
        (e₂.open_source.mem_nhds hy₂e₂)
    have hto₂_md : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (toComplexSurface α₂) x :=
      ((contMDiff_toComplexSurface α₂).mdifferentiable one_ne_zero) x
    have hc₂ := mfderiv_comp (I := 𝓘(ℝ, ℂ)) (I' := 𝓘(ℝ, ℂ)) (I'' := 𝓘(ℝ, ℂ)) x he₂_md hto₂_md
    let q₁ : S₀ → ℂ := (e₁ : ComplexSurface α₁ → ℂ) ∘ toComplexSurface α₁
    have hev : (e₂ : ComplexSurface α₂ → ℂ) ∘ toComplexSurface α₂ =ᶠ[𝓝 x] h ∘ q₁ := by
      filter_upwards [hU_open.mem_nhds hx] with z hz
      simp only [Function.comp_apply, q₁, h, e₁.left_inv hz.1, φ,
        (toComplexSurface α₁).symm_apply_apply]
    have he₁_md : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) e₁ y₁ :=
      ((contMDiffOn_chart (I := 𝓘(ℝ, ℂ)) (H := ℂ) (x := y₁₀) (n := (1 : WithTop ℕ∞))
        y₁ hy₁e₁).mdifferentiableWithinAt one_ne_zero).mdifferentiableAt
        (e₁.open_source.mem_nhds hy₁e₁)
    have hto₁_md : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (toComplexSurface α₁) x :=
      ((contMDiff_toComplexSurface α₁).mdifferentiable one_ne_zero) x
    have hq₁_md : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) q₁ x :=
      MDifferentiableAt.comp (I := 𝓘(ℝ, ℂ)) (I' := 𝓘(ℝ, ℂ)) (I'' := 𝓘(ℝ, ℂ)) x he₁_md hto₁_md
    have hc₁ := mfderiv_comp (I := 𝓘(ℝ, ℂ)) (I' := 𝓘(ℝ, ℂ)) (I'' := 𝓘(ℝ, ℂ)) x he₁_md hto₁_md
    have hh_md : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) h w :=
      (hh_diff w hw_ball).mdifferentiableAt
    have hc_h := mfderiv_comp (I := 𝓘(ℝ, ℂ)) (I' := 𝓘(ℝ, ℂ)) (I'' := 𝓘(ℝ, ℂ))
      (g := h) (f := q₁) x hh_md hq₁_md
    have hmf_eq : mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) e₂ y₂
        (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (toComplexSurface α₂) x v) =
        mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) h w u₁ := by
      have h1 := congrArg (fun L ↦ L v) hc₂
      have h2 := congrArg (fun L ↦ L v) (hev.mfderiv_eq.trans hc_h)
      exact h1.symm.trans h2
    change α₂.complexOneForm.coeff e₂ (e₂ y₂) *
        NormedSpace.fromTangentSpace (𝕜 := ℝ) (e₂ y₂)
          (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) e₂ y₂ (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (toComplexSurface α₂) x v)) =
      α₂.complexOneForm.coeff e₂ (e₂ y₂) *
        fderiv ℝ h w (NormedSpace.fromTangentSpace (𝕜 := ℝ) w u₁)
    congr 1
    rw [hmf_eq, ← hhw, mfderiv_eq_fderiv]
    simp
  rw [hcov₁, hcov₂, norm_mul, norm_mul]
  have hcoeff_le : ‖α₂.complexOneForm.coeff e₂ (h w)‖ ≤
      M ^ k * (c₂ / c₁) * ‖α₁.complexOneForm.coeff e₁ w‖ := by
    rw [hw_prop.2.2.2.2.1, hw_prop.2.2.1, norm_mul, norm_mul, norm_pow, norm_pow]
    have hpow : ‖h w - w₂₀‖ ^ k ≤ (M * ‖w - w₁₀‖) ^ k :=
      pow_le_pow_left₀ (norm_nonneg _) (hh_lip w hw_ball) k
    have h1 : ‖h w - w₂₀‖ ^ k * ‖g₂ (h w)‖ ≤ (M * ‖w - w₁₀‖) ^ k * c₂ :=
      mul_le_mul hpow hw_prop.2.2.2.2.2 (norm_nonneg _) (by positivity)
    have h2 : M ^ k * (c₂ / c₁) * (‖w - w₁₀‖ ^ k * c₁) ≤
        M ^ k * (c₂ / c₁) * (‖w - w₁₀‖ ^ k * ‖g₁ w‖) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hw_prop.2.2.2.1 (by positivity)) (by positivity)
    calc ‖h w - w₂₀‖ ^ k * ‖g₂ (h w)‖ ≤ (M * ‖w - w₁₀‖) ^ k * c₂ := h1
      _ = M ^ k * (c₂ / c₁) * (‖w - w₁₀‖ ^ k * c₁) := by
          rw [mul_pow]; field_simp [hc₁_pos.ne']
      _ ≤ M ^ k * (c₂ / c₁) * (‖w - w₁₀‖ ^ k * ‖g₁ w‖) := h2
  have hvec_le : ‖fderiv ℝ h w (NormedSpace.fromTangentSpace (𝕜 := ℝ) w u₁)‖ ≤
      M * ‖NormedSpace.fromTangentSpace (𝕜 := ℝ) w u₁‖ :=
    (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul_of_nonneg_right hw_prop.2.1 (norm_nonneg _))
  calc ‖α₂.complexOneForm.coeff e₂ (h w)‖ *
          ‖fderiv ℝ h w (NormedSpace.fromTangentSpace (𝕜 := ℝ) w u₁)‖
      ≤ (M ^ k * (c₂ / c₁) * ‖α₁.complexOneForm.coeff e₁ w‖) *
          (M * ‖NormedSpace.fromTangentSpace (𝕜 := ℝ) w u₁‖) :=
        mul_le_mul hcoeff_le hvec_le (norm_nonneg _) (by positivity)
    _ = C * (‖α₁.complexOneForm.coeff e₁ w‖ * ‖NormedSpace.fromTangentSpace (𝕜 := ℝ) w u₁‖) := by
        simp only [C, pow_succ]; ring

/-- Global covector comparability: for any two translation structures `α₁, α₂` in the same stratum
`(S₀, p₀, κ)` with injective marking `p₀`, there exists `C > 0` such that
`‖α₂.complexCovector x v‖ ≤ C * ‖α₁.complexCovector x v‖` for all `x : S₀` and all tangent
vectors `v : TangentSpace 𝓘(ℝ, ℂ) x`. -/
theorem exists_norm_complexCovector_le_mul (hp₀ : Function.Injective p₀)
    (α₁ α₂ : TranslationStructure S₀ p₀ κ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (x : S₀) (v : TangentSpace 𝓘(ℝ, ℂ) x),
      ‖α₂.complexCovector x v‖ ≤ C * ‖α₁.complexCovector x v‖ := by
  have hloc : ∀ x₀ : S₀, ∃ U : Set S₀, IsOpen U ∧ x₀ ∈ U ∧ ∃ C : ℝ, 0 < C ∧
      ∀ x ∈ U, ∀ v : TangentSpace 𝓘(ℝ, ℂ) x,
        ‖α₂.complexCovector x v‖ ≤ C * ‖α₁.complexCovector x v‖ := by
    intro x₀
    by_cases hx₀ : x₀ ∈ Set.range p₀
    · obtain ⟨i, rfl⟩ := hx₀
      exact exists_nhds_norm_complexCovector_le_mul α₁ α₂
        (complexOneForm_order_at_marked hp₀ α₁ i) (complexOneForm_order_at_marked hp₀ α₂ i)
    · exact exists_nhds_norm_complexCovector_le_mul α₁ α₂
        (complexOneForm_order_eq_zero_of_notMem_range α₁ hx₀)
        (complexOneForm_order_eq_zero_of_notMem_range α₂ hx₀)
  choose U hU_open hU_mem C hC_pos hC_le using hloc
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover U hU_open
    (fun x _ ↦ Set.mem_iUnion.mpr ⟨x, hU_mem x⟩)
  refine ⟨1 + ∑ x₀ ∈ t, C x₀,
    add_pos_of_pos_of_nonneg zero_lt_one (Finset.sum_nonneg fun y _ ↦ (hC_pos y).le), fun x v ↦ ?_⟩
  have hx_mem : x ∈ ⋃ x₀ ∈ t, U x₀ := ht (Set.mem_univ x)
  rw [Set.mem_iUnion₂] at hx_mem
  obtain ⟨x₀, hx₀t, hxx₀⟩ := hx_mem
  have hC_bound : C x₀ ≤ 1 + ∑ y ∈ t, C y := by
    have hle : C x₀ ≤ ∑ y ∈ t, C y :=
      Finset.single_le_sum (fun y _ ↦ (hC_pos y).le) hx₀t
    linarith
  exact (hC_le x₀ x hxx₀ v).trans (mul_le_mul_of_nonneg_right hC_bound (norm_nonneg _))

end GlobalCovectorComparability

end Dynamics
