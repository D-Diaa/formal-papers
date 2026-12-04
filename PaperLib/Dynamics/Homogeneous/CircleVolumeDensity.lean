module

public import PaperLib.Dynamics.Homogeneous.SmoothVolumeDensity
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
public import TauCeti.Geometry.Manifold.Instances.AddCircle
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup

/-!
# Circle Smooth Volume-Density Benchmark and $\mathrm{SL}_3(\mathbb{Z})$ Zimmer Witness

This module provides concrete positive and negative benchmarks under standard Lean axioms for
`PaperLib.Dynamics.Zimmer.HasSmoothPositiveVolumeDensity` on $S^1 = \mathbb{R}/\mathbb{Z}$,
together with a compiled non-degenerate joint-hypothesis witness on $S^1 = \mathbb{R}/\mathbb{Z}$
for $\mathrm{SL}_3(\mathbb{Z})$ acting by volume-preserving $C^2$ diffeomorphisms below the
Zimmer dimension cutoffs.

## Main definitions

- `PaperLib.Dynamics.Zimmer.addCircleSmoothVolumeForm`

## Main results

- `PaperLib.Dynamics.Zimmer.not_hasSmoothPositiveVolumeDensity_dirac`
- `PaperLib.Dynamics.Zimmer.hasSmoothPositiveVolumeDensity_addCircle`

## References

* A. Brown, D. Fisher, and S. Hurtado,
  *Zimmer's conjecture for actions of $\mathrm{SL}(m, \mathbb{Z})$*,
  Invent. Math. 221 (2020), no. 3, 1001–1060.
-/

public section

open Filter Function Matrix MeasureTheory Set Topology
open scoped ContDiff ENNReal Manifold NNReal

namespace PaperLib.Dynamics.Zimmer

/-- Negative benchmark: a Dirac point mass on $S^1 = \mathbb{R}/\mathbb{Z}$ does not admit a
smooth positive chart volume density. -/
theorem not_hasSmoothPositiveVolumeDensity_dirac (x : AddCircle (1 : ℝ)) :
    ¬ HasSmoothPositiveVolumeDensity 𝓘(ℝ) (volume : Measure ℝ) (Measure.dirac x) := by
  intro h
  have h0 := h.measure_singleton_eq_zero (by simp : 1 ≤ Module.finrank ℝ ℝ) x
  simp at h0

private lemma measurableSet_inter_preimage_of_continuousOn {X Y : Type*}
    [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    [TopologicalSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    {t : Set X} (ht : IsOpen t) {f : X → Y} (hf : ContinuousOn f t)
    {s : Set Y} (hs : MeasurableSet s) :
    MeasurableSet (t ∩ f ⁻¹' s) := by
  have hsub : MeasurableSet ((t.domRestrict f) ⁻¹' s) :=
    (continuousOn_iff_continuous_domRestrict.mp hf).measurable hs
  have himg := (MeasurableEmbedding.subtype_coe ht.measurableSet).measurableSet_image.mpr hsub
  have heq : ((↑) : t → X) '' ((t.domRestrict f) ⁻¹' s) = t ∩ f ⁻¹' s := by
    ext x
    constructor
    · rintro ⟨⟨x, hx⟩, hfx, rfl⟩; exact ⟨hx, hfx⟩
    · rintro ⟨hx, hfx⟩; exact ⟨⟨x, hx⟩, hfx, rfl⟩
  rwa [← heq]

/-- Positive benchmark: the canonical Haar/Lebesgue probability measure `volume` on
$S^1 = \mathbb{R}/\mathbb{Z}$ has a smooth ($C^1$) positive chart volume density ($\rho \equiv 1$)
with respect to Lebesgue measure on $\mathbb{R}$. -/
theorem hasSmoothPositiveVolumeDensity_addCircle :
    HasSmoothPositiveVolumeDensity 𝓘(ℝ) (volume : Measure ℝ)
      (volume : Measure (AddCircle (1 : ℝ))) := by
  rw [hasSmoothPositiveVolumeDensity_iff]
  intro α
  refine ⟨fun _ ↦ (1 : ℝ), contDiffOn_const, fun _ _ ↦ zero_lt_one, fun s hs hsub ↦ ?_⟩
  let e := extChartAt 𝓘(ℝ) α
  have hA_meas : MeasurableSet (e '' s) := by
    have hsub' : s ⊆ e.source := by simpa [e, extChartAt_source] using hsub
    have hpre : e.target ∩ e.symm ⁻¹' s = e '' s := by
      ext u
      constructor
      · rintro ⟨hu1, hu2⟩
        exact ⟨e.symm u, hu2, e.right_inv hu1⟩
      · rintro ⟨y, hy, rfl⟩
        refine ⟨e.map_source (hsub' hy), ?_⟩
        rw [Set.mem_preimage, e.left_inv (hsub' hy)]
        exact hy
    rw [← hpre]
    exact measurableSet_inter_preimage_of_continuousOn (isOpen_extChartAt_target α)
      (continuousOn_extChartAt_symm α) hs
  have hRHS : ∫⁻ _ in e '' s, ENNReal.ofReal (1 : ℝ) ∂(volume : Measure ℝ) =
      (volume : Measure ℝ) (e '' s) := by
    simp
  rw [hRHS]
  let A : Set ℝ := e '' s
  let Ak : ℤ → Set ℝ := fun k ↦ A ∩ Set.Ioc (k : ℝ) ((k : ℝ) + 1)
  have hA_sub_target : A ⊆ e.target := by
    rintro u ⟨y, hy, rfl⟩
    exact e.map_source (by simpa [e, extChartAt_source] using hsub hy)
  have hcoe_eq : ∀ u ∈ e.target, (u : AddCircle (1 : ℝ)) = e.symm u := fun u hu ↦
    (AddCircle.extChartAt_symm_apply α hu).symm
  have hinj_target : Set.InjOn ((↑) : ℝ → AddCircle (1 : ℝ)) e.target := by
    intro u hu v hv huv
    rw [hcoe_eq u hu, hcoe_eq v hv] at huv
    have := congrArg e huv
    rwa [e.right_inv hu, e.right_inv hv] at this
  have hAk_meas : ∀ k : ℤ, MeasurableSet (Ak k) := fun k ↦
    hA_meas.inter measurableSet_Ioc
  have hAk_disj : Pairwise (Disjoint on Ak) := by
    intro k₁ k₂ hne
    rw [Function.onFun, Set.disjoint_left]
    intro u hu1 hu2
    have h1 : (k₁ : ℝ) < u ∧ u ≤ (k₁ : ℝ) + 1 := hu1.2
    have h2 : (k₂ : ℝ) < u ∧ u ≤ (k₂ : ℝ) + 1 := hu2.2
    have hlt1 : k₁ < k₂ + 1 := by exact_mod_cast (by linarith : (k₁ : ℝ) < (k₂ : ℝ) + 1)
    have hlt2 : k₂ < k₁ + 1 := by exact_mod_cast (by linarith : (k₂ : ℝ) < (k₁ : ℝ) + 1)
    omega
  have hA_union : A = ⋃ k : ℤ, Ak k := by
    ext u
    simp only [Set.mem_iUnion, Ak, Set.mem_inter_iff, Set.mem_Ioc]
    constructor
    · intro hu
      refine ⟨⌈u⌉ - 1, hu, ?_, ?_⟩
      · push_cast
        linarith [Int.ceil_lt_add_one u]
      · push_cast
        linarith [Int.le_ceil u]
    · rintro ⟨_, hu, _⟩; exact hu
  have hs_union : s = ⋃ k : ℤ, ((↑) : ℝ → AddCircle (1 : ℝ)) '' Ak k := by
    have hs_eq : s = ((↑) : ℝ → AddCircle (1 : ℝ)) '' A := by
      ext y
      constructor
      · intro hy
        refine ⟨e y, ⟨y, hy, rfl⟩, ?_⟩
        exact AddCircle.coe_extChartAt_apply α (by simpa [e, extChartAt_source] using hsub hy)
      · rintro ⟨u, ⟨y, hy, rfl⟩, rfl⟩
        rwa [AddCircle.coe_extChartAt_apply α (by simpa [e, extChartAt_source] using hsub hy)]
    rw [hs_eq, hA_union, Set.image_iUnion]
  have himg_disj : Pairwise (Disjoint on fun k : ℤ ↦ ((↑) : ℝ → AddCircle (1 : ℝ)) '' Ak k) := by
    intro k₁ k₂ hne
    rw [Function.onFun, Set.disjoint_left]
    rintro y ⟨u₁, hu₁, rfl⟩ ⟨u₂, hu₂, huv⟩
    have heq : u₁ = u₂ := hinj_target (hA_sub_target hu₁.1) (hA_sub_target hu₂.1) huv.symm
    exact Set.disjoint_left.mp (hAk_disj hne) hu₁ (heq ▸ hu₂)
  have himg_meas : ∀ k : ℤ, MeasurableSet (((↑) : ℝ → AddCircle (1 : ℝ)) '' Ak k) := by
    intro k
    have hAk_sub : Ak k ⊆ e.target := fun u hu ↦ hA_sub_target hu.1
    have himg_eq : ((↑) : ℝ → AddCircle (1 : ℝ)) '' Ak k = e.source ∩ e ⁻¹' Ak k := by
      ext y
      constructor
      · rintro ⟨u, hu, rfl⟩
        rw [hcoe_eq u (hAk_sub hu)]
        exact ⟨e.map_target (hAk_sub hu), by simpa [e.right_inv (hAk_sub hu)] using hu⟩
      · rintro ⟨hy1, hy2⟩
        exact ⟨e y, hy2, AddCircle.coe_extChartAt_apply α hy1⟩
    rw [himg_eq]
    exact measurableSet_inter_preimage_of_continuousOn (isOpen_extChartAt_source α)
      (continuousOn_extChartAt α) (hAk_meas k)
  have himg_vol : ∀ k : ℤ,
      (volume : Measure (AddCircle (1 : ℝ))) (((↑) : ℝ → AddCircle (1 : ℝ)) '' Ak k) =
        (volume : Measure ℝ) (Ak k) := by
    intro k
    rw [AddCircle.add_projection_respects_measure (T := (1 : ℝ)) (k : ℝ) (himg_meas k)]
    congr 1
    ext u
    simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_image]
    constructor
    · rintro ⟨⟨v, hv, huv⟩, huIoc⟩
      have hvd : v ∈ Set.Ioc (k : ℝ) ((k : ℝ) + 1) := hv.2
      have hsub_zero : ((v - u : ℝ) : AddCircle (1 : ℝ)) = 0 := by
        rw [AddCircle.coe_sub, huv, sub_self]
      rw [AddCircle.coe_eq_zero_iff] at hsub_zero
      obtain ⟨m, hm⟩ := hsub_zero
      rw [zsmul_one] at hm
      have hm0 : m = 0 := by
        have h1 : (-1 : ℤ) < m := by exact_mod_cast (by linarith [hvd.1, huIoc.2] : (-1 : ℝ) < m)
        have h2 : m < (1 : ℤ) := by exact_mod_cast (by linarith [hvd.2, huIoc.1] : (m : ℝ) < 1)
        omega
      have huv_eq : v = u := by rw [hm0, Int.cast_zero] at hm; linarith
      rwa [← huv_eq]
    · intro hu
      exact ⟨⟨u, hu, rfl⟩, hu.2⟩
  calc (volume : Measure (AddCircle (1 : ℝ))) s
      = (volume : Measure (AddCircle (1 : ℝ))) (⋃ k : ℤ, ((↑) : ℝ → AddCircle (1 : ℝ)) '' Ak k) :=
        congrArg _ hs_union
    _ = ∑' k : ℤ, (volume : Measure (AddCircle (1 : ℝ)))
          (((↑) : ℝ → AddCircle (1 : ℝ)) '' Ak k) :=
        measure_iUnion himg_disj himg_meas
    _ = ∑' k : ℤ, (volume : Measure ℝ) (Ak k) := by simp_rw [himg_vol]
    _ = (volume : Measure ℝ) (⋃ k : ℤ, Ak k) := (measure_iUnion hAk_disj hAk_meas).symm
    _ = (volume : Measure ℝ) A := congrArg _ hA_union.symm

/-- Canonical smooth positive volume form on $S^1 = \mathbb{R}/\mathbb{Z}$ induced by normalized
Haar/Lebesgue measure `volume`. -/
noncomputable def addCircleSmoothVolumeForm :
    SmoothVolumeForm (AddCircle (1 : ℝ)) 𝓘(ℝ) (volume : Measure ℝ) where
  toMeasure := (volume : Measure (AddCircle (1 : ℝ)))
  hasSmoothPositiveVolumeDensity := hasSmoothPositiveVolumeDensity_addCircle

@[simp]
theorem toMeasure_addCircleSmoothVolumeForm :
    addCircleSmoothVolumeForm.toMeasure = (volume : Measure (AddCircle (1 : ℝ))) := by rfl

/- Non-degenerate joint-hypothesis witness under standard Lean axioms on $n = 3$,
$\Gamma = \mathrm{SL}_3(\mathbb{Z}) \le \mathrm{SL}_3(\mathbb{Z})$ (finite index), and the
compact boundaryless 1-manifold $S^1 = \mathbb{R}/\mathbb{Z}$ equipped with its smooth positive
volume form `addCircleSmoothVolumeForm`. -/
example :
    ∃ (Γ : Subgroup (SpecialLinearGroup (Fin 3) ℤ))
      (_ : Γ.FiniteIndex)
      (act : HigherRankLatticeAction Γ (AddCircle (1 : ℝ)) 𝓘(ℝ))
      (vol : SmoothVolumeForm (AddCircle (1 : ℝ)) 𝓘(ℝ) (volume : Measure ℝ)),
      Module.finrank ℝ ℝ < zimmerGeneralCutoff 3 ∧
      Module.finrank ℝ ℝ < zimmerVolumePreservingCutoff 3 ∧
      (∀ γ : Γ, Measure.map (act.toHom γ) vol.toMeasure = vol.toMeasure) := by
  let Γ : Subgroup (SpecialLinearGroup (Fin 3) ℤ) := ⊤
  let act : HigherRankLatticeAction Γ (AddCircle (1 : ℝ)) 𝓘(ℝ) :=
    { toHom := 1
      contMDiff_apply := fun _ ↦ contMDiff_id
      contMDiff_symm := fun _ ↦ contMDiff_id }
  refine ⟨Γ, inferInstance, act, addCircleSmoothVolumeForm,
    by rw [Module.finrank_self]; decide, by rw [Module.finrank_self]; decide,
    fun _ ↦ by simp [act]⟩

end PaperLib.Dynamics.Zimmer
