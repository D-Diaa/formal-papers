module

public import PaperLib.Analysis.NonlinearParabolicRegularity.HeatResolventBounds
public import TauCeti.MeasureTheory.Function.Lp.Convolution

import TauCeti.Analysis.Sobolev.Wkp.Classical

/-!
# Smooth Whole-Space Parabolic Heat Resolvent Maps

Constructs the cylinder resolvent CLM `wholeSpaceResolventCyl`, Sobolev norm splitting helpers
(`wkp2GradL`, `norm_wkp2_le`, `norm_lp_wkp2_le`), and the linear resolvent maps
`smoothResolventDtMap`, `smoothResolventTmMap`, `smoothResolventSpMap` on the dense space of test
functions `𝓓(ℝ^N × (0, T), ℝ)` together with their sharp `Lᵖ` bounds, zero initial trace, and
exact parabolic PDE identity.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set TauCeti Real TopologicalSpace
open scoped ContDiff Distributions ENNReal Laplacian NNReal RealInnerProductSpace Topology

namespace TauCeti.PDE

private abbrev Euc (N : ℕ) := EuclideanSpace ℝ (Fin N)

/-! ### Section 1: Cylinder resolvent CLM and basic norm helpers -/

section CylinderResolvent

/-- Whole-space heat resolvent on the cylinder `Lᵖ(ℝ^N × (0, T))` via extension by zero,
space-time convolution with `heatResolventKernel lam`, and restriction back to `ℝ^N × (0, T)`. -/
def wholeSpaceResolventCyl (N : ℕ) (T lam : ℝ) (p : ℝ≥0∞) [Fact (1 ≤ p)] (hpt : p ≠ ⊤) :
    Lp ℝ p (parabolicCylinderMeasure (Set.univ : Set (EuclideanSpace ℝ (Fin N))) T) →L[ℝ]
      Lp ℝ p (parabolicCylinderMeasure (Set.univ : Set (EuclideanSpace ℝ (Fin N))) T) :=
  (restrictCylL N T p).comp
    ((convolutionLp (F := ℝ) (p := p) hpt (heatResolventKernel lam) volume).comp
      (extZeroCylL N T p).toContinuousLinearMap)

theorem wholeSpaceResolventCyl_apply {N : ℕ} {T lam : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hpt : p ≠ ⊤)
    (f : Lp ℝ p (parabolicCylinderMeasure (Set.univ : Set (EuclideanSpace ℝ (Fin N))) T)) :
    wholeSpaceResolventCyl N T lam p hpt f =
      restrictCylL N T p
        (convolutionLp (F := ℝ) (p := p) hpt (heatResolventKernel lam) volume
          (extZeroCylL N T p f)) := by
  rfl

/-- Sharp zero-order operator norm bound `‖R_λ‖_{Lᵖ → Lᵖ} ≤ λ⁻¹`. -/
theorem norm_wholeSpaceResolventCyl_le {N : ℕ} {T lam : ℝ} (hlam : 0 < lam)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hpt : p ≠ ⊤) :
    ‖wholeSpaceResolventCyl N T lam p hpt‖ ≤ lam⁻¹ := by
  have h1 : ‖restrictCylL N T p‖ ≤ 1 := norm_restrictCylL_le N T p
  have h2 : ‖convolutionLp (F := ℝ) (p := p) hpt (heatResolventKernel lam)
      (volume : Measure (Euc N × ℝ))‖ ≤ lam⁻¹ :=
    (norm_convolutionLp_le hpt _).trans_eq (integral_norm_heatResolventKernel hlam)
  have h3 : ‖(extZeroCylL N T p).toContinuousLinearMap‖ ≤ 1 :=
    (extZeroCylL N T p).norm_toContinuousLinearMap_le
  have h23 := (ContinuousLinearMap.opNorm_comp_le _ _).trans
    (mul_le_mul h2 h3 (norm_nonneg _) (inv_nonneg.2 hlam.le))
  have h123 := (ContinuousLinearMap.opNorm_comp_le _ _).trans
    (mul_le_mul h1 h23 (norm_nonneg _) zero_le_one)
  simpa only [wholeSpaceResolventCyl, one_mul, mul_one] using h123

private lemma indicator_testFunction_eq {N : ℕ} {T : ℝ} (φ : 𝓓(spaceTimeCylOpen N T, ℝ)) :
    (Set.univ ×ˢ Ioo (0 : ℝ) T).indicator (φ : Euc N × ℝ → ℝ) = (φ : Euc N × ℝ → ℝ) := by
  funext z
  by_cases hz : z ∈ Set.univ ×ˢ Ioo (0 : ℝ) T
  · simp [hz]
  · rw [Set.indicator_of_notMem hz]
    exact (image_eq_zero_of_notMem_tsupport fun h => by
      have hm := φ.tsupport_subset h
      rw [coe_spaceTimeCylOpen] at hm
      exact hz hm).symm

private lemma extZeroCylL_ambientToLp {N : ℕ} {T : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (φ : 𝓓(spaceTimeCylOpen N T, ℝ)) :
    extZeroCylL N T p
        (TestFunction.ambientToLp p (parabolicCylinderMeasure (Set.univ : Set (Euc N)) T) φ) =
      (φ.continuous.memLp_of_hasCompactSupport φ.hasCompactSupport).toLp (φ : Euc N × ℝ → ℝ) := by
  refine Lp.ext ?_
  have h1 := coeFn_extZeroCylL N T p
    (TestFunction.ambientToLp p (parabolicCylinderMeasure (Set.univ : Set (Euc N)) T) φ)
  have h2 : (TestFunction.ambientToLp p (parabolicCylinderMeasure (Set.univ : Set (Euc N)) T) φ :
        Euc N × ℝ → ℝ) =ᵐ[(volume : Measure (Euc N × ℝ)).restrict (Set.univ ×ˢ Ioo 0 T)]
      (φ : Euc N × ℝ → ℝ) := by
    rw [← parabolicCylinderMeasure_univ_eq_restrict]
    exact TestFunction.coeFn_ambientToLp (p := p) φ
  have h3 := (ae_eq_restrict_iff_indicator_ae_eq
    (MeasurableSet.univ.prod measurableSet_Ioo)).1 h2
  rw [indicator_testFunction_eq] at h3
  have h4 := (φ.continuous.memLp_of_hasCompactSupport (p := p)
    (μ := (volume : Measure (Euc N × ℝ))) φ.hasCompactSupport).coeFn_toLp
  exact h1.trans (h3.trans h4.symm)

theorem lpNorm_testFunction_eq_norm_ambientToLp {N : ℕ} {T : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (φ : 𝓓(spaceTimeCylOpen N T, ℝ)) :
    lpNorm (φ : EuclideanSpace ℝ (Fin N) × ℝ → ℝ) p
        (volume : Measure (EuclideanSpace ℝ (Fin N) × ℝ)) =
      ‖TestFunction.ambientToLp p
        (parabolicCylinderMeasure (Set.univ : Set (EuclideanSpace ℝ (Fin N))) T) φ‖ := by
  rw [← norm_extZeroCylL N T p, extZeroCylL_ambientToLp, Lp.norm_toLp, lpNorm]

/-- On test functions `φ ∈ 𝓓(ℝ^N × (0, T))`, `wholeSpaceResolventCyl` agrees a.e. with
`smoothHeatResolvent lam φ`. -/
theorem coeFn_wholeSpaceResolventCyl_testFunction {N : ℕ} {T lam : ℝ} (hlam : 0 < lam)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hpt : p ≠ ⊤) (φ : 𝓓(spaceTimeCylOpen N T, ℝ)) :
    (wholeSpaceResolventCyl N T lam p hpt
        (TestFunction.ambientToLp p
          (parabolicCylinderMeasure (Set.univ : Set (EuclideanSpace ℝ (Fin N))) T) φ) :
      EuclideanSpace ℝ (Fin N) × ℝ → ℝ) =ᵐ[
        parabolicCylinderMeasure (Set.univ : Set (EuclideanSpace ℝ (Fin N))) T]
      smoothHeatResolvent lam (φ : EuclideanSpace ℝ (Fin N) × ℝ → ℝ) := by
  rw [wholeSpaceResolventCyl_apply, extZeroCylL_ambientToLp]
  have h1 := coeFn_restrictCylL N T p
    (convolutionLp (F := ℝ) (p := p) hpt (heatResolventKernel lam) volume
      ((φ.continuous.memLp_of_hasCompactSupport φ.hasCompactSupport).toLp (φ : Euc N × ℝ → ℝ)))
  have h2 := smoothHeatResolvent_ae_eq_convolutionLp hlam hpt φ.continuous φ.hasCompactSupport
  have h2' : (convolutionLp (F := ℝ) (p := p) hpt (heatResolventKernel lam) volume
      ((φ.continuous.memLp_of_hasCompactSupport φ.hasCompactSupport).toLp (φ : Euc N × ℝ → ℝ)) :
      Euc N × ℝ → ℝ) =ᵐ[parabolicCylinderMeasure (Set.univ : Set (Euc N)) T]
      smoothHeatResolvent lam (φ : Euc N × ℝ → ℝ) := by
    rw [parabolicCylinderMeasure_univ_eq_restrict]
    exact ae_restrict_of_ae h2.symm
  exact h1.trans h2'

private lemma ae_slice_of_ae_cyl {N : ℕ} {T : ℝ} {f g : Euc N × ℝ → ℝ}
    (h : f =ᵐ[parabolicCylinderMeasure (Set.univ : Set (Euc N)) T] g) :
    ∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) T),
      (fun x : Euc N => f (x, t)) =ᵐ[volume.restrict (Set.univ : Set (Euc N))]
        fun x => g (x, t) := by
  rw [parabolicCylinderMeasure_def] at h
  have hswap := Measure.measurePreserving_swap
    (μ := volume.restrict (Ioo (0 : ℝ) T))
    (ν := volume.restrict (Set.univ : Set (Euc N)))
  exact Measure.ae_ae_of_ae_prod (hswap.quasiMeasurePreserving.ae h)

private lemma memLp_finset_sum_aux {α ι E : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] {p : ℝ≥0∞} {s : Finset ι} {f : ι → α → E}
    (hf : ∀ i ∈ s, MemLp (f i) p μ) :
    MemLp (fun x => ∑ i ∈ s, f i x) p μ := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih =>
      simp only [Finset.sum_cons]
      exact (hf a (Finset.mem_cons_self a s)).add
        (ih fun i hi => hf i (Finset.mem_cons_of_mem hi))

private lemma continuous_finset_sum_aux {α ι E : Type*} [TopologicalSpace α]
    [AddCommMonoid E] [TopologicalSpace E] [ContinuousAdd E]
    (s : Finset ι) {f : ι → α → E} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x => ∑ i ∈ s, f i x) := by
  induction s using Finset.cons_induction with
  | empty => simpa using continuous_const
  | cons a s ha ih =>
      simp only [Finset.sum_cons]
      exact (hf a (Finset.mem_cons_self a s)).add
        (ih fun i hi => hf i (Finset.mem_cons_of_mem hi))

theorem memLp_restrict_Ioo_of_continuous {X : Type*} [NormedAddCommGroup X]
    {T : ℝ} {p : ℝ≥0∞} {f : ℝ → X} (hf : Continuous f) :
    MemLp f p (volume.restrict (Ioo (0 : ℝ) T)) := by
  have _ : IsFiniteMeasure (volume.restrict (Ioo (0 : ℝ) T)) :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioo]; exact ENNReal.ofReal_lt_top⟩
  obtain ⟨B, hB⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := T)).exists_bound_of_continuousOn
    hf.continuousOn
  exact MemLp.of_bound hf.aestronglyMeasurable B
    (ae_mono (Measure.restrict_mono Ioo_subset_Icc_self le_rfl)
      ((ae_restrict_mem isClosed_Icc.measurableSet).mono fun t ht => hB t ht))

theorem lpNorm_time_le_lpNorm_full {N : ℕ} {T : ℝ} {p : ℝ≥0∞} {F : ℝ → ℝ}
    (hF : AEStronglyMeasurable F (volume.restrict (Ioo (0 : ℝ) T)))
    {h : EuclideanSpace ℝ (Fin N) × ℝ → ℝ}
    (hm : MemLp h p (volume : Measure (EuclideanSpace ℝ (Fin N) × ℝ)))
    (hle : ∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) T),
      ‖F t‖ ≤ lpNorm (fun x => h (x, t)) p (volume : Measure (EuclideanSpace ℝ (Fin N)))) :
    lpNorm F p (volume.restrict (Ioo (0 : ℝ) T)) ≤
      lpNorm h p (volume : Measure (EuclideanSpace ℝ (Fin N) × ℝ)) := by
  set μX : Measure (Euc N) := volume.restrict (Set.univ : Set (Euc N))
  set νT : Measure ℝ := volume.restrict (Ioo (0 : ℝ) T)
  have hm_cyl : MemLp h p (parabolicCylinderMeasure (Set.univ : Set (Euc N)) T) :=
    hm.mono_measure (by
      rw [parabolicCylinderMeasure_univ_eq_restrict]
      exact Measure.restrict_le_self)
  have hswap := Measure.measurePreserving_swap (μ := νT) (ν := μX)
  have hhm_prod : MemLp h p (μX.prod νT) := by rwa [← parabolicCylinderMeasure_def]
  have hslice_mem : ∀ᵐ t ∂νT, MemLp (fun x => h (x, t)) p μX :=
    (hhm_prod.comp_measurePreserving hswap).ae_memLp_prod_right
  have hmeas_en : AEStronglyMeasurable (fun t => eLpNorm (fun x => h (x, t)) p μX) νT :=
    (hhm_prod.aestronglyMeasurable.comp_measurePreserving hswap).eLpNorm_prod_right
  have hmeas_real : AEStronglyMeasurable
      (fun t => (eLpNorm (fun x => h (x, t)) p μX).toReal) νT :=
    (ENNReal.measurable_toReal.comp_aemeasurable hmeas_en.aemeasurable).aestronglyMeasurable
  have h1 : eLpNorm F p νT ≤
      eLpNorm (fun t => (eLpNorm (fun x => h (x, t)) p μX).toReal) p νT :=
    eLpNorm_mono_ae_real hF (hle.mono fun t ht => by
      simpa only [lpNorm, μX, Measure.restrict_univ] using ht)
  have h2 : eLpNorm (fun t => (eLpNorm (fun x => h (x, t)) p μX).toReal) p νT =
      eLpNorm h p (parabolicCylinderMeasure (Set.univ : Set (Euc N)) T) := by
    rw [eLpNorm_cyl_eq_eLpNorm_time hm_cyl.aestronglyMeasurable, ← eLpNorm_eNorm _ hmeas_real]
    refine eLpNorm_congr_ae (hslice_mem.mono fun t ht => ?_)
    dsimp only
    rw [Real.eNorm_eq_ofReal ENNReal.toReal_nonneg, ENNReal.ofReal_toReal ht.eLpNorm_ne_top]
  have h3 : eLpNorm h p (parabolicCylinderMeasure (Set.univ : Set (Euc N)) T) ≤
      eLpNorm h p (volume : Measure (Euc N × ℝ)) := by
    rw [parabolicCylinderMeasure_univ_eq_restrict]
    exact eLpNorm_mono_measure _ Measure.restrict_le_self
  rw [lpNorm, lpNorm]
  exact ENNReal.toReal_mono hm.eLpNorm_ne_top ((h1.trans_eq h2).trans h3)

/-- Continuous linear `Lᵖ` value projection `W^{2,p}(Ω) →L[ℝ] L^p(Ω)`. -/
def wkp2ValL {N : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin N))) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    TauCeti.Wkp volume Ω p 2 →L[ℝ]
      Lp ℝ p (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))) :=
  TauCeti.Wkp.valueL 2

theorem wkp2ValL_apply {N : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin N))} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (u : TauCeti.Wkp volume Ω p 2) :
    wkp2ValL Ω p u = TauCeti.Wkp.value 2 u :=
  TauCeti.Wkp.valueL_apply 2 u

/-- Continuous linear first-order weak gradient `∇_w : W^{2,p}(Ω) →L[ℝ] L^p(Ω; ℝ^N)`. -/
def wkp2GradL {N : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin N))) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    TauCeti.Wkp volume Ω p 2 →L[ℝ]
      Lp (EuclideanSpace ℝ (Fin N)) p (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))) :=
  TauCeti.W1p.gradientL.comp (TauCeti.Wkp.firstOrderL 1)

theorem wkp2GradL_apply {N : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin N))} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (u : TauCeti.Wkp volume Ω p 2) :
    wkp2GradL Ω p u = TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 u) :=
  (TauCeti.W1p.gradientL_apply _).trans
    (congrArg TauCeti.W1p.gradient (TauCeti.Wkp.firstOrderL_apply 1 u))

/-- Continuous linear second-order weak Hessian `D²_w : W^{2,p}(Ω) →L[ℝ] L^p(Ω; ℝ^N →L[ℝ] ℝ^N)`. -/
def wkp2HessL {N : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin N))) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    TauCeti.Wkp volume Ω p 2 →L[ℝ]
      Lp (TauCeti.IteratedGradient (EuclideanSpace ℝ (Fin N)) 1) p
        (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))) :=
  TauCeti.Wkp.iteratedGradientL 1

theorem wkp2HessL_apply {N : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin N))} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (u : TauCeti.Wkp volume Ω p 2) :
    wkp2HessL Ω p u = TauCeti.Wkp.iteratedGradient 1 u :=
  TauCeti.Wkp.iteratedGradientL_apply 1 u

/-- Continuous linear value projection `BochnerW1p T p X →L[ℝ] L^p(0, T; X)`. -/
def bochnerW1pValueL (T : ℝ) (p : ℝ≥0∞) [Fact (1 ≤ p)] (X : Type*)
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X] :
    BochnerW1p T p X →L[ℝ] Lp X p (volume.restrict (Ioo (0 : ℝ) T)) :=
  TauCeti.WeakDerivStep.prevL (mu := volume) (Omega := ⟨Ioo (0 : ℝ) T, isOpen_Ioo⟩)
    (ContinuousLinearMap.id ℝ (Lp X p (volume.restrict (Ioo (0 : ℝ) T))))

@[simp]
theorem bochnerW1pValueL_apply {T : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X] (U : BochnerW1p T p X) :
    bochnerW1pValueL T p X U = bochnerW1pValue U := by
  rw [bochnerW1pValueL, TauCeti.WeakDerivStep.prevL_apply, bochnerW1pValue_def]

theorem bochnerW1p_ext {T : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    {U V : BochnerW1p T p X} (h : bochnerW1pValue U = bochnerW1pValue V) : U = V :=
  TauCeti.WeakDerivStep.ext (mu := volume) (Omega := ⟨Ioo (0 : ℝ) T, isOpen_Ioo⟩)
    (by simpa only [bochnerW1pValue_def] using h)

theorem bochnerW1pValue_add {T : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    (U V : BochnerW1p T p X) :
    bochnerW1pValue (U + V) = bochnerW1pValue U + bochnerW1pValue V := by
  rw [← bochnerW1pValueL_apply, map_add, bochnerW1pValueL_apply, bochnerW1pValueL_apply]

theorem bochnerW1pValue_smul {T : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    (c : ℝ) (U : BochnerW1p T p X) :
    bochnerW1pValue (c • U) = c • bochnerW1pValue U := by
  rw [← bochnerW1pValueL_apply, map_smul, bochnerW1pValueL_apply]

private lemma norm_apply_one_eq {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (L : ℝ →L[ℝ] X) : ‖L‖ = ‖L 1‖ := by
  refine le_antisymm (ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun s => ?_)
    (by simpa using L.le_opNorm 1)
  have hs := map_smul L s (1 : ℝ)
  simp only [smul_eq_mul, mul_one] at hs
  rw [hs, norm_smul, mul_comm]

private lemma norm_compLpL_apply_one {α X : Type*} [MeasurableSpace α] {ν : Measure α}
    [NormedAddCommGroup X] [NormedSpace ℝ X] {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (D : Lp (ℝ →L[ℝ] X) p ν) :
    ‖D‖ = ‖(ContinuousLinearMap.apply ℝ X (1 : ℝ)).compLpL p ν D‖ := by
  rw [Lp.norm_def, Lp.norm_def]
  congr 1
  refine eLpNorm_congr_norm_ae (Lp.aestronglyMeasurable D) (Lp.aestronglyMeasurable _) ?_
  filter_upwards [(ContinuousLinearMap.apply ℝ X (1 : ℝ)).coeFn_compLpL D] with t ht
  rw [ht, ContinuousLinearMap.apply_apply, norm_apply_one_eq]

theorem norm_bochnerW1p_le {T : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    (U : BochnerW1p T p X) :
    ‖U‖ ≤ ‖bochnerW1pValue U‖ + ‖bochnerW1pDeriv U‖ := by
  have h1 := TauCeti.WeakDerivStep.norm_le_norm_prev_add_norm_weakFDeriv (mu := volume)
    (Omega := (⟨Ioo (0 : ℝ) T, isOpen_Ioo⟩ : Opens ℝ)) (p := p)
    (ContinuousLinearMap.id ℝ (Lp X p (volume.restrict (Ioo (0 : ℝ) T)))) U
  rw [← bochnerW1pValue_def, norm_compLpL_apply_one] at h1
  simpa only [bochnerW1pDeriv_def, Opens.coe_mk] using h1

theorem norm_wkp2_le {N : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin N))} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (u : TauCeti.Wkp volume Ω p 2) :
    ‖u‖ ≤ ‖wkp2ValL Ω p u‖ + ‖wkp2GradL Ω p u‖ + ‖wkp2HessL Ω p u‖ := by
  have h1 := TauCeti.Wkp.norm_le_norm_lowerOrder_add_norm_iteratedGradient 1 u
  have h2 :=
    TauCeti.Wkp.norm_le_norm_lowerOrder_add_norm_iteratedGradient 0 (TauCeti.Wkp.lowerOrder 1 u)
  rw [TauCeti.Wkp.lowerOrder_zero, TauCeti.Wkp.iteratedGradient_zero] at h2
  have hv : TauCeti.W1p.value (TauCeti.Wkp.lowerOrder 1 u) = wkp2ValL Ω p u := by
    rw [wkp2ValL_apply, ← TauCeti.Wkp.value_one, ← TauCeti.Wkp.value_succ]
  have hg : TauCeti.W1p.gradient (TauCeti.Wkp.lowerOrder 1 u) = wkp2GradL Ω p u := by
    rw [wkp2GradL_apply, TauCeti.Wkp.firstOrder_one]
  rw [hv, hg] at h2
  rw [wkp2HessL_apply]
  linarith

private lemma norm_toLp_norm_eq {α E : Type*} [MeasurableSpace α] {ν : Measure α}
    [NormedAddCommGroup E] {p : ℝ≥0∞} (g : Lp E p ν) :
    ‖(Lp.memLp g).norm.toLp (fun t => ‖g t‖)‖ = ‖g‖ := by
  rw [Lp.norm_toLp, Lp.norm_def, eLpNorm_norm _ (Lp.aestronglyMeasurable g)]

private lemma norm_lp_le_three {α E E0 E1 E2 : Type*} [MeasurableSpace α] {ν : Measure α}
    [NormedAddCommGroup E] [NormedAddCommGroup E0] [NormedAddCommGroup E1]
    [NormedAddCommGroup E2] {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (g : Lp E p ν) (g0 : Lp E0 p ν) (g1 : Lp E1 p ν) (g2 : Lp E2 p ν)
    (hae : ∀ᵐ t ∂ν, ‖g t‖ ≤ ‖g0 t‖ + ‖g1 t‖ + ‖g2 t‖) :
    ‖g‖ ≤ ‖g0‖ + ‖g1‖ + ‖g2‖ := by
  set f0 : Lp ℝ p ν := (Lp.memLp g0).norm.toLp (fun t => ‖g0 t‖)
  set f1 : Lp ℝ p ν := (Lp.memLp g1).norm.toLp (fun t => ‖g1 t‖)
  set f2 : Lp ℝ p ν := (Lp.memLp g2).norm.toLp (fun t => ‖g2 t‖)
  have hle : ‖g‖ ≤ ‖f0 + f1 + f2‖ := by
    rw [Lp.norm_def, Lp.norm_def]
    refine ENNReal.toReal_mono (Lp.eLpNorm_ne_top _)
      (eLpNorm_mono_ae_real (Lp.aestronglyMeasurable g) ?_)
    filter_upwards [hae, Lp.coeFn_add (f0 + f1) f2, Lp.coeFn_add f0 f1,
      (Lp.memLp g0).norm.coeFn_toLp, (Lp.memLp g1).norm.coeFn_toLp,
      (Lp.memLp g2).norm.coeFn_toLp] with t ht ha1 ha2 h0 h1 h2
    rw [ha1, Pi.add_apply, ha2, Pi.add_apply, h0, h1, h2]
    exact ht
  have htri : ‖f0 + f1 + f2‖ ≤ ‖f0‖ + ‖f1‖ + ‖f2‖ :=
    (norm_add_le (f0 + f1) f2).trans (add_le_add (norm_add_le f0 f1) le_rfl)
  rw [norm_toLp_norm_eq g0, norm_toLp_norm_eq g1, norm_toLp_norm_eq g2] at htri
  exact hle.trans htri

theorem norm_lp_wkp2_le {N : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin N))} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {α : Type*} [MeasurableSpace α] {ν : Measure α}
    (U : Lp (TauCeti.Wkp volume Ω p 2) p ν) :
    ‖U‖ ≤ ‖(wkp2ValL Ω p).compLpL p ν U‖ +
        ‖(wkp2GradL Ω p).compLpL p ν U‖ +
        ‖(wkp2HessL Ω p).compLpL p ν U‖ := by
  refine norm_lp_le_three U ((wkp2ValL Ω p).compLpL p ν U)
    ((wkp2GradL Ω p).compLpL p ν U) ((wkp2HessL Ω p).compLpL p ν U) ?_
  filter_upwards [(wkp2ValL Ω p).coeFn_compLpL U,
    (wkp2GradL Ω p).coeFn_compLpL U, (wkp2HessL Ω p).coeFn_compLpL U] with t h0 h1 h2
  exact (norm_wkp2_le (U t)).trans_eq
    (congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg norm h0.symm) (congrArg norm h1.symm))
      (congrArg norm h2.symm))

end CylinderResolvent

/-! ### Section 2: Smooth resolvent maps on `𝓓(ℝ^N × (0, T), ℝ)` -/

section SmoothMaps

private lemma testFunction_deriv_cont {N : ℕ} {T : ℝ} (φ : 𝓓(spaceTimeCylOpen N T, ℝ))
    (v : Euc N × ℝ) : Continuous (fun z => fderiv ℝ (φ : Euc N × ℝ → ℝ) z v) :=
  ((φ.contDiff.of_le (by simp)).continuous_fderiv one_ne_zero).clm_apply continuous_const

private lemma testFunction_deriv_supp {N : ℕ} {T : ℝ} (φ : 𝓓(spaceTimeCylOpen N T, ℝ))
    (v : Euc N × ℝ) : HasCompactSupport (fun z => fderiv ℝ (φ : Euc N × ℝ → ℝ) z v) :=
  HasCompactSupport.comp_left (φ.hasCompactSupport.fderiv (𝕜 := ℝ)) (by simp)
    (g := fun L : (Euc N × ℝ) →L[ℝ] ℝ => L v)

private lemma testFunction_deriv_deriv_cont {N : ℕ} {T : ℝ} (φ : 𝓓(spaceTimeCylOpen N T, ℝ))
    (v w : Euc N × ℝ) :
    Continuous (fun z => fderiv ℝ (fun z' => fderiv ℝ (φ : Euc N × ℝ → ℝ) z' w) z v) := by
  have hφ2 : ContDiff ℝ 2 (φ : Euc N × ℝ → ℝ) := φ.contDiff.of_le (by simp)
  exact (((hφ2.fderiv_right (m := 1) (by norm_num)).clm_apply
    contDiff_const).continuous_fderiv one_ne_zero).clm_apply continuous_const

private lemma testFunction_deriv_deriv_supp {N : ℕ} {T : ℝ} (φ : 𝓓(spaceTimeCylOpen N T, ℝ))
    (v w : Euc N × ℝ) :
    HasCompactSupport (fun z => fderiv ℝ (fun z' => fderiv ℝ (φ : Euc N × ℝ → ℝ) z' w) z v) :=
  HasCompactSupport.comp_left ((testFunction_deriv_supp φ w).fderiv (𝕜 := ℝ)) (by simp)
    (g := fun L : (Euc N × ℝ) →L[ℝ] ℝ => L v)

private lemma testFunction_nonpos_eq_zero {N : ℕ} {T : ℝ} (φ : 𝓓(spaceTimeCylOpen N T, ℝ))
    (x : Euc N) {s : ℝ} (hs : s ≤ 0) : (φ : Euc N × ℝ → ℝ) (x, s) = 0 :=
  image_eq_zero_of_notMem_tsupport fun h => by
    have hmem := φ.tsupport_subset h
    rw [coe_spaceTimeCylOpen] at hmem
    linarith [hmem.2.1]

private lemma memLp_smoothHeatResolvent_dt {N : ℕ} {T lam : ℝ} (hlam : 0 < lam)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hpt : p ≠ ⊤) (φ : 𝓓(spaceTimeCylOpen N T, ℝ)) :
    MemLp (fun z : Euc N × ℝ => fderiv ℝ (smoothHeatResolvent lam (φ : Euc N × ℝ → ℝ)) z (0, 1))
      p (volume : Measure (Euc N × ℝ)) := by
  have heq : (fun z : Euc N × ℝ =>
        fderiv ℝ (smoothHeatResolvent lam (φ : Euc N × ℝ → ℝ)) z (0, 1)) =
      smoothHeatResolvent lam (fun z => fderiv ℝ (φ : Euc N × ℝ → ℝ) z (0, 1)) :=
    funext fun z => fderiv_smoothHeatResolvent_apply hlam (φ.contDiff.of_le (by simp))
      φ.hasCompactSupport z (0, 1)
  rw [heq]
  exact (Lp.memLp _).ae_eq (smoothHeatResolvent_ae_eq_convolutionLp hlam hpt
    (testFunction_deriv_cont φ (0, 1)) (testFunction_deriv_supp φ (0, 1))).symm

/-- Linear map sending a test function `φ ∈ 𝓓(ℝ^N × (0, T))` to the time derivative
`∂_t (R_λ φ)` in `Lᵖ(ℝ^N × (0, T))`. -/
def smoothResolventDtMap (N : ℕ) (T lam : ℝ) (hlam : 0 < lam)
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (hpt : p ≠ ⊤) :
    𝓓(spaceTimeCylOpen N T, ℝ) →ₗ[ℝ]
      Lp ℝ p (parabolicCylinderMeasure (Set.univ : Set (EuclideanSpace ℝ (Fin N))) T) where
  toFun φ := restrictCylL N T p ((memLp_smoothHeatResolvent_dt hlam hpt φ).toLp _)
  map_add' φ ψ := by
    rw [← map_add]
    congr 1
    rw [← MemLp.toLp_add]
    refine MemLp.toLp_congr _ _ (ae_of_all _ fun z => ?_)
    dsimp only [Pi.add_apply]
    have hadd : smoothHeatResolvent lam ((φ + ψ : 𝓓(spaceTimeCylOpen N T, ℝ)) :
          Euc N × ℝ → ℝ) =
        smoothHeatResolvent lam (φ : Euc N × ℝ → ℝ) +
        smoothHeatResolvent lam (ψ : Euc N × ℝ → ℝ) :=
      smoothHeatResolvent_add hlam φ.continuous φ.hasCompactSupport
        ψ.continuous ψ.hasCompactSupport
    have hdφ := (contDiff_smoothHeatResolvent hlam (φ.contDiff.of_le (by simp))
      φ.hasCompactSupport).differentiable one_ne_zero z
    have hdψ := (contDiff_smoothHeatResolvent hlam (ψ.contDiff.of_le (by simp))
      ψ.hasCompactSupport).differentiable one_ne_zero z
    rw [hadd, fderiv_add hdφ hdψ]
    rfl
  map_smul' c φ := by
    rw [RingHom.id_apply, ← map_smul]
    congr 1
    rw [← MemLp.toLp_const_smul]
    refine MemLp.toLp_congr _ _ (ae_of_all _ fun z => ?_)
    dsimp only [Pi.smul_apply]
    have hsm : smoothHeatResolvent lam ((c • φ : 𝓓(spaceTimeCylOpen N T, ℝ)) :
          Euc N × ℝ → ℝ) =
        c • smoothHeatResolvent lam (φ : Euc N × ℝ → ℝ) :=
      smoothHeatResolvent_smul lam c (φ : Euc N × ℝ → ℝ)
    have hdφ := (contDiff_smoothHeatResolvent hlam (φ.contDiff.of_le (by simp))
      φ.hasCompactSupport).differentiable one_ne_zero z
    rw [hsm, fderiv_const_smul hdφ]
    rfl

theorem coeFn_smoothResolventDtMap {N : ℕ} {T lam : ℝ} (hlam : 0 < lam)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hpt : p ≠ ⊤) (φ : 𝓓(spaceTimeCylOpen N T, ℝ)) :
    (smoothResolventDtMap N T lam hlam p hpt φ :
        EuclideanSpace ℝ (Fin N) × ℝ → ℝ)
      =ᵐ[parabolicCylinderMeasure (Set.univ : Set (EuclideanSpace ℝ (Fin N))) T]
      fun z => fderiv ℝ (smoothHeatResolvent lam (φ : EuclideanSpace ℝ (Fin N) × ℝ → ℝ))
        z (0, 1) := by
  have h1 := coeFn_restrictCylL N T p ((memLp_smoothHeatResolvent_dt hlam hpt φ).toLp _)
  have h2 := (memLp_smoothHeatResolvent_dt hlam hpt φ).coeFn_toLp
  have h2' : ((memLp_smoothHeatResolvent_dt hlam hpt φ).toLp _ : Euc N × ℝ → ℝ)
      =ᵐ[parabolicCylinderMeasure (Set.univ : Set (Euc N)) T]
      fun z => fderiv ℝ (smoothHeatResolvent lam (φ : Euc N × ℝ → ℝ)) z (0, 1) := by
    rw [parabolicCylinderMeasure_univ_eq_restrict]
    exact ae_restrict_of_ae h2
  exact h1.trans h2'

theorem norm_smoothResolventDtMap_le {N : ℕ} {T lam : ℝ} (hlam : 0 < lam)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hpt : p ≠ ⊤) (φ : 𝓓(spaceTimeCylOpen N T, ℝ)) :
    ‖smoothResolventDtMap N T lam hlam p hpt φ‖ ≤
      lpNorm (fun z : EuclideanSpace ℝ (Fin N) × ℝ =>
          fderiv ℝ (smoothHeatResolvent lam (φ : EuclideanSpace ℝ (Fin N) × ℝ → ℝ)) z (0, 1))
        p (volume : Measure (EuclideanSpace ℝ (Fin N) × ℝ)) := by
  calc ‖restrictCylL N T p ((memLp_smoothHeatResolvent_dt hlam hpt φ).toLp _)‖
      ≤ ‖restrictCylL N T p‖ * ‖(memLp_smoothHeatResolvent_dt hlam hpt φ).toLp _‖ :=
        (restrictCylL N T p).le_opNorm _
    _ ≤ 1 * ‖(memLp_smoothHeatResolvent_dt hlam hpt φ).toLp _‖ :=
        mul_le_mul_of_nonneg_right (norm_restrictCylL_le N T p) (norm_nonneg _)
    _ = lpNorm (fun z : Euc N × ℝ =>
          fderiv ℝ (smoothHeatResolvent lam (φ : Euc N × ℝ → ℝ)) z (0, 1))
          p (volume : Measure (Euc N × ℝ)) := by
        rw [one_mul, Lp.norm_toLp, lpNorm]

private def smoothTmCurve {N : ℕ} {T : ℝ} (lam : ℝ)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (φ : 𝓓(spaceTimeCylOpen N T, ℝ)) (t : ℝ) :
    Lp ℝ p (volume.restrict (Set.univ : Set (Euc N))) :=
  (lpRestrictUnivEquiv N ℝ p).symm (sliceConv lam (p := p) φ.continuous φ.hasCompactSupport t)

private def smoothTmDerivCurve {N : ℕ} {T : ℝ} (lam : ℝ)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (φ : 𝓓(spaceTimeCylOpen N T, ℝ)) (t : ℝ) :
    Lp ℝ p (volume.restrict (Set.univ : Set (Euc N))) :=
  (lpRestrictUnivEquiv N ℝ p).symm
    (sliceConv lam (p := p) (testFunction_deriv_cont φ (0, 1))
      (testFunction_deriv_supp φ (0, 1)) t)

private def smoothTmDerivDfun {N : ℕ} {T : ℝ} (lam : ℝ)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (φ : 𝓓(spaceTimeCylOpen N T, ℝ)) (t : ℝ) :
    ℝ →L[ℝ] Lp ℝ p (volume.restrict (Set.univ : Set (Euc N))) :=
  (ContinuousLinearMap.id ℝ ℝ).smulRight (smoothTmDerivCurve lam (p := p) φ t)

private lemma continuous_smoothTmCurve {N : ℕ} {T lam : ℝ} (hlam : 0 < lam)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hpt : p ≠ ⊤) (φ : 𝓓(spaceTimeCylOpen N T, ℝ)) :
    Continuous (smoothTmCurve lam (p := p) φ) :=
  (lpRestrictUnivEquiv N ℝ p).symm.continuous.comp
    (continuous_sliceConv hlam (p := p) hpt φ.continuous φ.hasCompactSupport)

private lemma continuous_smoothTmDerivDfun {N : ℕ} {T lam : ℝ} (hlam : 0 < lam)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hpt : p ≠ ⊤) (φ : 𝓓(spaceTimeCylOpen N T, ℝ)) :
    Continuous (smoothTmDerivDfun lam (p := p) φ) :=
  (ContinuousLinearMap.smulRightL ℝ ℝ _ (ContinuousLinearMap.id ℝ ℝ)).continuous.comp
    ((lpRestrictUnivEquiv N ℝ p).symm.continuous.comp
      (continuous_sliceConv hlam (p := p) hpt (testFunction_deriv_cont φ (0, 1))
        (testFunction_deriv_supp φ (0, 1))))

private lemma memLp_smoothTmCurve {N : ℕ} {T lam : ℝ} (hlam : 0 < lam)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hpt : p ≠ ⊤) (φ : 𝓓(spaceTimeCylOpen N T, ℝ)) :
    MemLp (smoothTmCurve lam (p := p) φ) p (volume.restrict (Ioo (0 : ℝ) T)) :=
  memLp_restrict_Ioo_of_continuous (continuous_smoothTmCurve hlam hpt φ)

private lemma memLp_smoothTmDerivDfun {N : ℕ} {T lam : ℝ} (hlam : 0 < lam)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hpt : p ≠ ⊤) (φ : 𝓓(spaceTimeCylOpen N T, ℝ)) :
    MemLp (smoothTmDerivDfun lam (p := p) φ) p (volume.restrict (Ioo (0 : ℝ) T)) :=
  memLp_restrict_Ioo_of_continuous (continuous_smoothTmDerivDfun hlam hpt φ)

private lemma hasDerivAt_smoothTmCurve {N : ℕ} {T lam : ℝ} (hlam : 0 < lam)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hpt : p ≠ ⊤) (φ : 𝓓(spaceTimeCylOpen N T, ℝ)) (t : ℝ) :
    HasDerivAt (smoothTmCurve lam (p := p) φ) (smoothTmDerivCurve lam (p := p) φ t) t := by
  have hd := hasDerivAt_sliceConv hlam (p := p) hpt (φ.contDiff.of_le (by simp))
    φ.hasCompactSupport t
  exact ((lpRestrictUnivEquiv N ℝ p).symm.toContinuousLinearEquiv.toContinuousLinearMap
    ).hasFDerivAt.comp_hasDerivAt t hd

private lemma hasWeakFDerivOn_smoothTmCurve {N : ℕ} {T lam : ℝ} (hlam : 0 < lam)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hpt : p ≠ ⊤) (φ : 𝓓(spaceTimeCylOpen N T, ℝ)) :
    TauCeti.HasWeakFDerivOn volume ⟨Ioo (0 : ℝ) T, isOpen_Ioo⟩
      ((ContinuousLinearMap.id ℝ
        (Lp (Lp ℝ p (volume.restrict (Set.univ : Set (Euc N)))) p
          (volume.restrict (Ioo (0 : ℝ) T))))
        ((memLp_smoothTmCurve hlam hpt φ).toLp _))
      ((memLp_smoothTmDerivDfun hlam hpt φ).toLp _) := by
  have hfd : ∀ t : ℝ, fderiv ℝ (smoothTmCurve lam (p := p) φ) t =
      smoothTmDerivDfun lam (p := p) φ t := fun t =>
    (hasDerivAt_smoothTmCurve hlam hpt φ t).hasFDerivAt.fderiv
  have hraw := TauCeti.hasWeakFDerivOn_of_differentiableOn (μ := volume)
    (Ω := ⟨Ioo (0 : ℝ) T, isOpen_Ioo⟩) (u := smoothTmCurve lam (p := p) φ)
    (by
      rw [show fderiv ℝ (smoothTmCurve lam (p := p) φ) = smoothTmDerivDfun lam (p := p) φ from
        funext hfd]
      exact (continuous_smoothTmDerivDfun hlam hpt φ).continuousOn.locallyIntegrableOn
        isOpen_Ioo.measurableSet)
    (fun t _ => (hasDerivAt_smoothTmCurve hlam hpt φ t).differentiableAt)
  have hraw' : TauCeti.HasWeakFDerivOn volume ⟨Ioo (0 : ℝ) T, isOpen_Ioo⟩
      (smoothTmCurve lam (p := p) φ) (smoothTmDerivDfun lam (p := p) φ) := by
    rwa [show fderiv ℝ (smoothTmCurve lam (p := p) φ) = smoothTmDerivDfun lam (p := p) φ from
      funext hfd] at hraw
  exact (hraw'.congr_ae (memLp_smoothTmCurve hlam hpt φ).coeFn_toLp.symm).congr_ae_deriv
    (memLp_smoothTmDerivDfun hlam hpt φ).coeFn_toLp.symm

private def smoothResolventTmVal {N : ℕ} {T lam : ℝ} (hlam : 0 < lam)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hpt : p ≠ ⊤) (φ : 𝓓(spaceTimeCylOpen N T, ℝ)) :
    BochnerW1p T p (Lp ℝ p (volume.restrict (Set.univ : Set (Euc N)))) :=
  bochnerW1pMk ((memLp_smoothTmCurve hlam hpt φ).toLp _)
    ((memLp_smoothTmDerivDfun hlam hpt φ).toLp _)
    (hasWeakFDerivOn_smoothTmCurve hlam hpt φ)

private lemma bochnerW1pValue_smoothResolventTmVal {N : ℕ} {T lam : ℝ} (hlam : 0 < lam)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hpt : p ≠ ⊤) (φ : 𝓓(spaceTimeCylOpen N T, ℝ)) :
    bochnerW1pValue (smoothResolventTmVal hlam (T := T) (p := p) hpt φ) =
      curryCylL N T p (wholeSpaceResolventCyl N T lam p hpt
        (TestFunction.ambientToLp p (parabolicCylinderMeasure (Set.univ : Set (Euc N)) T) φ)) := by
  refine eq_curryCylL_of_ae_slice hpt ?_
  have hval : (bochnerW1pValue (smoothResolventTmVal hlam (T := T) (p := p) hpt φ) :
      ℝ → Lp ℝ p (volume.restrict (Set.univ : Set (Euc N)))) =ᵐ[volume.restrict (Ioo (0 : ℝ) T)]
      smoothTmCurve lam (p := p) φ := by
    rw [smoothResolventTmVal, bochnerW1pValue_mk]
    exact (memLp_smoothTmCurve hlam hpt φ).coeFn_toLp
  have hcyl_ae := ae_slice_of_ae_cyl (coeFn_wholeSpaceResolventCyl_testFunction hlam hpt φ)
  filter_upwards [hval, hcyl_ae] with t ht hct
  rw [ht, smoothTmCurve]
  have h1 := coeFn_lpRestrictUnivEquiv_symm (p := p)
    (sliceConv lam (p := p) φ.continuous φ.hasCompactSupport t)
  have h2 : (sliceConv lam (p := p) φ.continuous φ.hasCompactSupport t : Euc N → ℝ)
      =ᵐ[volume.restrict (Set.univ : Set (Euc N))]
      fun x => smoothHeatResolvent lam (φ : Euc N × ℝ → ℝ) (x, t) := by
    rw [Measure.restrict_univ]
    exact coeFn_sliceConv hlam (p := p) hpt φ.continuous φ.hasCompactSupport t
  exact (h1.trans h2).trans hct.symm

private lemma bochnerW1pDeriv_smoothResolventTmVal {N : ℕ} {T lam : ℝ} (hlam : 0 < lam)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hpt : p ≠ ⊤) (φ : 𝓓(spaceTimeCylOpen N T, ℝ)) :
    bochnerW1pDeriv (smoothResolventTmVal hlam (T := T) (p := p) hpt φ) =
      curryCylL N T p (smoothResolventDtMap N T lam hlam p hpt φ) := by
  refine eq_curryCylL_of_ae_slice hpt ?_
  have hder : (bochnerW1pDeriv (smoothResolventTmVal hlam (T := T) (p := p) hpt φ) :
      ℝ → Lp ℝ p (volume.restrict (Set.univ : Set (Euc N)))) =ᵐ[volume.restrict (Ioo (0 : ℝ) T)]
      smoothTmDerivCurve lam (p := p) φ := by
    rw [smoothResolventTmVal, bochnerW1pDeriv_mk]
    filter_upwards [(ContinuousLinearMap.apply ℝ _ (1 : ℝ)).coeFn_compLpL
        ((memLp_smoothTmDerivDfun hlam hpt φ).toLp _),
      (memLp_smoothTmDerivDfun hlam hpt φ).coeFn_toLp] with t h1 h2
    rw [h1, h2]
    simp [smoothTmDerivDfun]
  have hdt_ae := ae_slice_of_ae_cyl (coeFn_smoothResolventDtMap hlam (T := T) (p := p) hpt φ)
  filter_upwards [hder, hdt_ae] with t ht hct
  rw [ht, smoothTmDerivCurve]
  have h1 := coeFn_lpRestrictUnivEquiv_symm (p := p)
    (sliceConv lam (p := p) (testFunction_deriv_cont φ (0, 1))
      (testFunction_deriv_supp φ (0, 1)) t)
  have h2 : (sliceConv lam (p := p) (testFunction_deriv_cont φ (0, 1))
        (testFunction_deriv_supp φ (0, 1)) t : Euc N → ℝ)
      =ᵐ[volume.restrict (Set.univ : Set (Euc N))]
      fun x => fderiv ℝ (smoothHeatResolvent lam (φ : Euc N × ℝ → ℝ)) (x, t) (0, 1) := by
    rw [Measure.restrict_univ]
    filter_upwards [coeFn_sliceConv hlam (p := p) hpt (testFunction_deriv_cont φ (0, 1))
      (testFunction_deriv_supp φ (0, 1)) t] with x hx
    rw [hx, fderiv_smoothHeatResolvent_apply hlam (φ.contDiff.of_le (by simp))
      φ.hasCompactSupport (x, t) (0, 1)]
  exact (h1.trans h2).trans hct.symm

private lemma bochnerW1pHasTraceZero_smoothResolventTmVal {N : ℕ} {T lam : ℝ} (hT : 0 < T)
    (hlam : 0 < lam) {p : ℝ≥0∞} [Fact (1 ≤ p)] (hpt : p ≠ ⊤)
    (φ : 𝓓(spaceTimeCylOpen N T, ℝ)) :
    bochnerW1pHasTraceZero (smoothResolventTmVal hlam (T := T) (p := p) hpt φ) 0 := by
  rw [bochnerW1pHasTraceZero_iff]
  refine ⟨hT, smoothTmCurve lam (p := p) φ, (continuous_smoothTmCurve hlam hpt φ).continuousOn,
    ?_, ?_⟩
  · rw [smoothResolventTmVal, bochnerW1pValue_mk]
    exact (memLp_smoothTmCurve hlam hpt φ).coeFn_toLp
  · rw [smoothTmCurve, sliceConv_eq_zero_of_nonpos lam φ.continuous φ.hasCompactSupport
      (fun x s hs => testFunction_nonpos_eq_zero φ x hs) le_rfl, map_zero]

/-- Linear map sending a test function `φ ∈ 𝓓(ℝ^N × (0, T))` to the time-regularity
Bochner `W^{1,p}` curve `t ↦ (R_λ φ)(·, t)`. -/
def smoothResolventTmMap (N : ℕ) (T lam : ℝ) (hlam : 0 < lam)
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (hpt : p ≠ ⊤) :
    𝓓(spaceTimeCylOpen N T, ℝ) →ₗ[ℝ]
      BochnerW1p T p
        (Lp ℝ p (volume.restrict (Set.univ : Set (EuclideanSpace ℝ (Fin N))))) where
  toFun φ := smoothResolventTmVal hlam (T := T) (p := p) hpt φ
  map_add' φ ψ := bochnerW1p_ext <| by
    have h1 := bochnerW1pValue_smoothResolventTmVal hlam (T := T) (p := p) hpt (φ + ψ)
    have h2 := bochnerW1pValue_smoothResolventTmVal hlam (T := T) (p := p) hpt φ
    have h3 := bochnerW1pValue_smoothResolventTmVal hlam (T := T) (p := p) hpt ψ
    have hlin := ((curryCylL N T p).comp ((wholeSpaceResolventCyl N T lam p hpt).comp
      (TestFunction.ambientToLp p (parabolicCylinderMeasure Set.univ T)))).map_add φ ψ
    exact h1.trans (hlin.trans ((congrArg₂ (· + ·) h2.symm h3.symm).trans
      (bochnerW1pValue_add _ _).symm))
  map_smul' c φ := bochnerW1p_ext <| by
    have h1 := bochnerW1pValue_smoothResolventTmVal hlam (T := T) (p := p) hpt (c • φ)
    have h2 := bochnerW1pValue_smoothResolventTmVal hlam (T := T) (p := p) hpt φ
    have hlin := ((curryCylL N T p).comp ((wholeSpaceResolventCyl N T lam p hpt).comp
      (TestFunction.ambientToLp p (parabolicCylinderMeasure Set.univ T)))).map_smul c φ
    exact h1.trans (hlin.trans ((congrArg (c • ·) h2.symm).trans
      (bochnerW1pValue_smul c _).symm))

theorem bochnerW1pValue_smoothResolventTmMap {N : ℕ} {T lam : ℝ} (hlam : 0 < lam)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hpt : p ≠ ⊤) (φ : 𝓓(spaceTimeCylOpen N T, ℝ)) :
    bochnerW1pValue (smoothResolventTmMap N T lam hlam p hpt φ) =
      curryCylL N T p (wholeSpaceResolventCyl N T lam p hpt
        (TestFunction.ambientToLp p
          (parabolicCylinderMeasure (Set.univ : Set (EuclideanSpace ℝ (Fin N))) T) φ)) :=
  bochnerW1pValue_smoothResolventTmVal hlam hpt φ

theorem bochnerW1pDeriv_smoothResolventTmMap {N : ℕ} {T lam : ℝ} (hlam : 0 < lam)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hpt : p ≠ ⊤) (φ : 𝓓(spaceTimeCylOpen N T, ℝ)) :
    bochnerW1pDeriv (smoothResolventTmMap N T lam hlam p hpt φ) =
      curryCylL N T p (smoothResolventDtMap N T lam hlam p hpt φ) :=
  bochnerW1pDeriv_smoothResolventTmVal hlam hpt φ

theorem bochnerW1pHasTraceZero_smoothResolventTmMap {N : ℕ} {T lam : ℝ} (hT : 0 < T)
    (hlam : 0 < lam) {p : ℝ≥0∞} [Fact (1 ≤ p)] (hpt : p ≠ ⊤)
    (φ : 𝓓(spaceTimeCylOpen N T, ℝ)) :
    bochnerW1pHasTraceZero (smoothResolventTmMap N T lam hlam p hpt φ) 0 :=
  bochnerW1pHasTraceZero_smoothResolventTmVal hT hlam hpt φ

theorem norm_smoothResolventTmMap_le {N : ℕ} {T lam : ℝ} (hlam : 0 < lam)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hpt : p ≠ ⊤) (φ : 𝓓(spaceTimeCylOpen N T, ℝ)) :
    ‖smoothResolventTmMap N T lam hlam p hpt φ‖ ≤
      ‖wholeSpaceResolventCyl N T lam p hpt
          (TestFunction.ambientToLp p
            (parabolicCylinderMeasure (Set.univ : Set (EuclideanSpace ℝ (Fin N))) T) φ)‖ +
        ‖smoothResolventDtMap N T lam hlam p hpt φ‖ := by
  have hle_val : ‖bochnerW1pValue (smoothResolventTmMap N T lam hlam p hpt φ)‖ ≤
      ‖wholeSpaceResolventCyl N T lam p hpt
        (TestFunction.ambientToLp p (parabolicCylinderMeasure (Set.univ : Set (Euc N)) T) φ)‖ := by
    rw [bochnerW1pValue_smoothResolventTmMap]
    exact ((curryCylL N T p).le_opNorm _).trans
      (by simpa using mul_le_mul_of_nonneg_right (norm_curryCylL_le N T p hpt) (norm_nonneg _))
  have hle_der : ‖bochnerW1pDeriv (smoothResolventTmMap N T lam hlam p hpt φ)‖ ≤
      ‖smoothResolventDtMap N T lam hlam p hpt φ‖ := by
    rw [bochnerW1pDeriv_smoothResolventTmMap]
    exact ((curryCylL N T p).le_opNorm _).trans
      (by simpa using mul_le_mul_of_nonneg_right (norm_curryCylL_le N T p hpt) (norm_nonneg _))
  exact (norm_bochnerW1p_le _).trans (add_le_add hle_val hle_der)

private lemma exists_smoothResolventSpSlice {N : ℕ} {T lam : ℝ} (hlam : 0 < lam)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hpt : p ≠ ⊤) (φ : 𝓓(spaceTimeCylOpen N T, ℝ)) (t : ℝ) :
    ∃ w : TauCeti.Wkp (volume : Measure (Euc N)) (⊤ : Opens (Euc N)) p 2,
      (TauCeti.Wkp.value 2 w : Euc N → ℝ) =ᵐ[volume.restrict (Set.univ : Set (Euc N))]
        fun x => smoothHeatResolvent lam (φ : Euc N × ℝ → ℝ) (x, t) := by
  have hu_c2 : ContDiff ℝ 2 (smoothHeatResolvent lam (φ : Euc N × ℝ → ℝ)) :=
    contDiff_smoothHeatResolvent hlam (φ.contDiff.of_le (by simp)) φ.hasCompactSupport
  have hu_diff : Differentiable ℝ (smoothHeatResolvent lam (φ : Euc N × ℝ → ℝ)) :=
    hu_c2.differentiable (by norm_num)
  have hut_c2 : ContDiff ℝ 2
      (fun x : Euc N => smoothHeatResolvent lam (φ : Euc N × ℝ → ℝ) (x, t)) :=
    hu_c2.comp (contDiff_id.prodMk contDiff_const)
  refine TauCeti.Wkp.exists_value_ae_eq_of_contDiffOn 2 hut_c2.contDiffOn fun i hi => ?_
  rw [Opens.coe_top, Measure.restrict_univ]
  have hmeas_i : AEStronglyMeasurable
      (iteratedFDeriv ℝ i (fun x : Euc N => smoothHeatResolvent lam (φ : Euc N × ℝ → ℝ) (x, t)))
      (volume : Measure (Euc N)) :=
    (hut_c2.continuous_iteratedFDeriv (by exact_mod_cast hi)).aestronglyMeasurable
  interval_cases i
  · have hmem0 : MemLp (fun x : Euc N => smoothHeatResolvent lam (φ : Euc N × ℝ → ℝ) (x, t))
        p (volume : Measure (Euc N)) :=
      (Lp.memLp _).ae_eq (coeFn_sliceConv hlam (p := p) hpt φ.continuous φ.hasCompactSupport t)
    exact hmem0.congr_norm hmeas_i (ae_of_all _ fun x =>
      (norm_iteratedFDeriv_zero
        (f := fun x' : Euc N => smoothHeatResolvent lam (φ : Euc N × ℝ → ℝ) (x', t)) (x := x)).symm)
  · have hsum_mem : MemLp (fun x : Euc N => ∑ j : Fin N,
        ‖smoothHeatResolvent lam
          (fun z => fderiv ℝ (φ : Euc N × ℝ → ℝ) z (EuclideanSpace.single j 1, 0)) (x, t)‖)
        p (volume : Measure (Euc N)) := by
      have hterm : ∀ j : Fin N, MemLp (fun x : Euc N =>
          ‖smoothHeatResolvent lam
            (fun z => fderiv ℝ (φ : Euc N × ℝ → ℝ) z (EuclideanSpace.single j 1, 0)) (x, t)‖)
          p (volume : Measure (Euc N)) := fun j =>
        ((Lp.memLp _).ae_eq (coeFn_sliceConv hlam (p := p) hpt
          (testFunction_deriv_cont φ (EuclideanSpace.single j 1, 0))
          (testFunction_deriv_supp φ (EuclideanSpace.single j 1, 0)) t)).norm
      exact memLp_finset_sum_aux fun j _ => hterm j
    refine hsum_mem.mono' hmeas_i (ae_of_all _ fun x => ?_)
    refine (norm_iteratedFDeriv_one_le_sum _ x).trans_eq ?_
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [fderiv_slice_eq hu_diff x (EuclideanSpace.single j 1) t,
      fderiv_smoothHeatResolvent_apply hlam (φ.contDiff.of_le (by simp)) φ.hasCompactSupport]
  · have hsum_mem : MemLp (fun x : Euc N => ∑ j : Fin N, ∑ k : Fin N,
        ‖smoothHeatResolvent lam (fun z =>
          fderiv ℝ (fun z' => fderiv ℝ (φ : Euc N × ℝ → ℝ) z' (EuclideanSpace.single k 1, 0)) z
            (EuclideanSpace.single j 1, 0)) (x, t)‖) p (volume : Measure (Euc N)) := by
      refine memLp_finset_sum_aux fun j _ => memLp_finset_sum_aux fun k _ => ?_
      exact ((Lp.memLp _).ae_eq (coeFn_sliceConv hlam (p := p) hpt
        (testFunction_deriv_deriv_cont φ (EuclideanSpace.single j 1, 0)
          (EuclideanSpace.single k 1, 0))
        (testFunction_deriv_deriv_supp φ (EuclideanSpace.single j 1, 0)
          (EuclideanSpace.single k 1, 0)) t)).norm
    refine hsum_mem.mono' hmeas_i (ae_of_all _ fun x => ?_)
    refine (norm_iteratedFDeriv_two_le_sum hut_c2 x).trans_eq ?_
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
    rw [fderiv_fderiv_slice_eq hu_c2 x (EuclideanSpace.single j 1) (EuclideanSpace.single k 1) t,
      fderiv_fderiv_smoothHeatResolvent_apply hlam (φ.contDiff.of_le (by simp)) φ.hasCompactSupport]

private def smoothResolventSpSlice {N : ℕ} {T lam : ℝ} (hlam : 0 < lam)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hpt : p ≠ ⊤) (φ : 𝓓(spaceTimeCylOpen N T, ℝ)) (t : ℝ) :
    TauCeti.Wkp (volume : Measure (Euc N)) (⊤ : Opens (Euc N)) p 2 :=
  Classical.choose (exists_smoothResolventSpSlice hlam (T := T) (p := p) hpt φ t)

private lemma value_smoothResolventSpSlice {N : ℕ} {T lam : ℝ} (hlam : 0 < lam)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hpt : p ≠ ⊤) (φ : 𝓓(spaceTimeCylOpen N T, ℝ)) (t : ℝ) :
    (TauCeti.Wkp.value 2 (smoothResolventSpSlice hlam (T := T) (p := p) hpt φ t) : Euc N → ℝ)
      =ᵐ[volume.restrict (Set.univ : Set (Euc N))]
      fun x => smoothHeatResolvent lam (φ : Euc N × ℝ → ℝ) (x, t) :=
  Classical.choose_spec (exists_smoothResolventSpSlice hlam (T := T) (p := p) hpt φ t)

private lemma lpNorm_slice_deriv_sub_le {N : ℕ} {T lam : ℝ} (hlam : 0 < lam)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hpt : p ≠ ⊤) (φ : 𝓓(spaceTimeCylOpen N T, ℝ)) (t s : ℝ) :
    ‖smoothResolventSpSlice hlam (T := T) (p := p) hpt φ t -
        smoothResolventSpSlice hlam (T := T) (p := p) hpt φ s‖ ≤
      ‖sliceConv lam (p := p) φ.continuous φ.hasCompactSupport t -
          sliceConv lam (p := p) φ.continuous φ.hasCompactSupport s‖ +
      (∑ j : Fin N,
        ‖sliceConv lam (p := p) (testFunction_deriv_cont φ (EuclideanSpace.single j 1, 0))
            (testFunction_deriv_supp φ (EuclideanSpace.single j 1, 0)) t -
          sliceConv lam (p := p) (testFunction_deriv_cont φ (EuclideanSpace.single j 1, 0))
            (testFunction_deriv_supp φ (EuclideanSpace.single j 1, 0)) s‖) +
      (∑ j : Fin N, ∑ k : Fin N,
        ‖sliceConv lam (p := p)
            (testFunction_deriv_deriv_cont φ (EuclideanSpace.single j 1, 0)
              (EuclideanSpace.single k 1, 0))
            (testFunction_deriv_deriv_supp φ (EuclideanSpace.single j 1, 0)
              (EuclideanSpace.single k 1, 0)) t -
          sliceConv lam (p := p)
            (testFunction_deriv_deriv_cont φ (EuclideanSpace.single j 1, 0)
              (EuclideanSpace.single k 1, 0))
            (testFunction_deriv_deriv_supp φ (EuclideanSpace.single j 1, 0)
              (EuclideanSpace.single k 1, 0)) s‖) := by
  have hp_le : 1 ≤ p := Fact.out
  have hu_c2 : ContDiff ℝ 2 (smoothHeatResolvent lam (φ : Euc N × ℝ → ℝ)) :=
    contDiff_smoothHeatResolvent hlam (φ.contDiff.of_le (by simp)) φ.hasCompactSupport
  have hu_diff : Differentiable ℝ (smoothHeatResolvent lam (φ : Euc N × ℝ → ℝ)) :=
    hu_c2.differentiable (by norm_num)
  let diff : Euc N → ℝ := fun x =>
    smoothHeatResolvent lam (φ : Euc N × ℝ → ℝ) (x, t) -
    smoothHeatResolvent lam (φ : Euc N × ℝ → ℝ) (x, s)
  have hdiff_c2 : ContDiff ℝ 2 diff :=
    (hu_c2.comp (contDiff_id.prodMk contDiff_const)).sub
      (hu_c2.comp (contDiff_id.prodMk contDiff_const))
  have hval_sub : (TauCeti.Wkp.value 2
        (smoothResolventSpSlice hlam (T := T) (p := p) hpt φ t -
         smoothResolventSpSlice hlam (T := T) (p := p) hpt φ s) : Euc N → ℝ)
      =ᵐ[volume.restrict ((⊤ : Opens (Euc N)) : Set (Euc N))] diff := by
    have hsubL : TauCeti.Wkp.value 2
          (smoothResolventSpSlice hlam (T := T) (p := p) hpt φ t -
           smoothResolventSpSlice hlam (T := T) (p := p) hpt φ s) =
        TauCeti.Wkp.value 2 (smoothResolventSpSlice hlam (T := T) (p := p) hpt φ t) -
        TauCeti.Wkp.value 2 (smoothResolventSpSlice hlam (T := T) (p := p) hpt φ s) := by
      rw [← wkp2ValL_apply, map_sub, wkp2ValL_apply, wkp2ValL_apply]
    rw [hsubL]
    have ht_ae := value_smoothResolventSpSlice hlam (T := T) (p := p) hpt φ t
    have hs_ae := value_smoothResolventSpSlice hlam (T := T) (p := p) hpt φ s
    rw [← Opens.coe_top] at ht_ae hs_ae
    filter_upwards [Lp.coeFn_sub
      (TauCeti.Wkp.value 2 (smoothResolventSpSlice hlam (T := T) (p := p) hpt φ t))
      (TauCeti.Wkp.value 2 (smoothResolventSpSlice hlam (T := T) (p := p) hpt φ s)),
      ht_ae, hs_ae] with x h1 h2 h3
    rw [h1, Pi.sub_apply, h2, h3]
  have hsum := TauCeti.Wkp.norm_le_sum_lpNorm_iteratedFDeriv_of_contDiffOn 2 _
    hdiff_c2.contDiffOn hval_sub
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one,
    Opens.coe_top, Measure.restrict_univ] at hsum
  have h0 : lpNorm (iteratedFDeriv ℝ 0 diff) p (volume : Measure (Euc N)) =
      ‖sliceConv lam (p := p) φ.continuous φ.hasCompactSupport t -
        sliceConv lam (p := p) φ.continuous φ.hasCompactSupport s‖ := by
    rw [lpNorm, Lp.norm_def]
    congr 1
    refine eLpNorm_congr_norm_ae
      (hdiff_c2.continuous_iteratedFDeriv (by simp)).aestronglyMeasurable
      (Lp.aestronglyMeasurable _) ?_
    filter_upwards [Lp.coeFn_sub
        (sliceConv lam (p := p) φ.continuous φ.hasCompactSupport t)
        (sliceConv lam (p := p) φ.continuous φ.hasCompactSupport s),
      coeFn_sliceConv hlam (p := p) hpt φ.continuous φ.hasCompactSupport t,
      coeFn_sliceConv hlam (p := p) hpt φ.continuous φ.hasCompactSupport s] with x h1 h2 h3
    rw [norm_iteratedFDeriv_zero, h1, Pi.sub_apply, h2, h3]
  have h1 : lpNorm (iteratedFDeriv ℝ 1 diff) p (volume : Measure (Euc N)) ≤
      ∑ j : Fin N,
        ‖sliceConv lam (p := p) (testFunction_deriv_cont φ (EuclideanSpace.single j 1, 0))
            (testFunction_deriv_supp φ (EuclideanSpace.single j 1, 0)) t -
          sliceConv lam (p := p) (testFunction_deriv_cont φ (EuclideanSpace.single j 1, 0))
            (testFunction_deriv_supp φ (EuclideanSpace.single j 1, 0)) s‖ := by
    let s1 (j : Fin N) (r : ℝ) := sliceConv lam (p := p)
      (testFunction_deriv_cont φ (EuclideanSpace.single j 1, 0))
      (testFunction_deriv_supp φ (EuclideanSpace.single j 1, 0)) r
    let g1 : Fin N → Euc N → ℝ := fun j x =>
      ‖smoothHeatResolvent lam
          (fun z => fderiv ℝ (φ : Euc N × ℝ → ℝ) z (EuclideanSpace.single j 1, 0)) (x, t) -
        smoothHeatResolvent lam
          (fun z => fderiv ℝ (φ : Euc N × ℝ → ℝ) z (EuclideanSpace.single j 1, 0)) (x, s)‖
    have hg1_ae : ∀ j : Fin N, ((s1 j t - s1 j s : Lp ℝ p volume) : Euc N → ℝ) =ᵐ[volume]
        fun x => smoothHeatResolvent lam
            (fun z => fderiv ℝ (φ : Euc N × ℝ → ℝ) z (EuclideanSpace.single j 1, 0)) (x, t) -
          smoothHeatResolvent lam
            (fun z => fderiv ℝ (φ : Euc N × ℝ → ℝ) z (EuclideanSpace.single j 1, 0)) (x, s) :=
      fun j => by
        filter_upwards [Lp.coeFn_sub (s1 j t) (s1 j s),
          coeFn_sliceConv hlam (p := p) hpt _ _ t,
          coeFn_sliceConv hlam (p := p) hpt _ _ s] with x ha hb hc
        rw [ha, Pi.sub_apply, hb, hc]
    have hg1_mem : ∀ j : Fin N, MemLp (g1 j) p (volume : Measure (Euc N)) := fun j =>
      ((Lp.memLp (s1 j t - s1 j s)).ae_eq (hg1_ae j)).norm
    have hpt1 : ∀ x : Euc N, ‖iteratedFDeriv ℝ 1 diff x‖ ≤ (∑ j : Fin N, g1 j) x := by
      intro x
      simp only [Finset.sum_apply, g1]
      refine (norm_iteratedFDeriv_one_le_sum diff x).trans_eq ?_
      refine Finset.sum_congr rfl fun j _ => ?_
      have hdt : DifferentiableAt ℝ
          (fun x' : Euc N => smoothHeatResolvent lam (φ : Euc N × ℝ → ℝ) (x', t)) x :=
        (hu_c2.comp (contDiff_id.prodMk contDiff_const)).differentiable (by norm_num) x
      have hds : DifferentiableAt ℝ
          (fun x' : Euc N => smoothHeatResolvent lam (φ : Euc N × ℝ → ℝ) (x', s)) x :=
        (hu_c2.comp (contDiff_id.prodMk contDiff_const)).differentiable (by norm_num) x
      have hfd : fderiv ℝ diff x (EuclideanSpace.single j 1) =
          smoothHeatResolvent lam
            (fun z => fderiv ℝ (φ : Euc N × ℝ → ℝ) z (EuclideanSpace.single j 1, 0)) (x, t) -
          smoothHeatResolvent lam
            (fun z => fderiv ℝ (φ : Euc N × ℝ → ℝ) z (EuclideanSpace.single j 1, 0)) (x, s) := by
        have hsub : fderiv ℝ diff x =
            fderiv ℝ (fun x' => smoothHeatResolvent lam (φ : Euc N × ℝ → ℝ) (x', t)) x -
            fderiv ℝ (fun x' => smoothHeatResolvent lam (φ : Euc N × ℝ → ℝ) (x', s)) x :=
          fderiv_sub hdt hds
        rw [hsub, sub_apply,
          fderiv_slice_eq hu_diff x (EuclideanSpace.single j 1) t,
          fderiv_slice_eq hu_diff x (EuclideanSpace.single j 1) s,
          fderiv_smoothHeatResolvent_apply hlam (φ.contDiff.of_le (by simp)) φ.hasCompactSupport,
          fderiv_smoothHeatResolvent_apply hlam (φ.contDiff.of_le (by simp)) φ.hasCompactSupport]
      rw [hfd]
    have hsum_mem : MemLp (∑ j : Fin N, g1 j) p (volume : Measure (Euc N)) := by
      have : (∑ j : Fin N, g1 j) = fun x => ∑ j : Fin N, g1 j x := by ext x; simp
      rw [this]; exact memLp_finset_sum_aux fun j _ => hg1_mem j
    have hle1 : lpNorm (iteratedFDeriv ℝ 1 diff) p (volume : Measure (Euc N)) ≤
        lpNorm (∑ j : Fin N, g1 j) p (volume : Measure (Euc N)) := by
      rw [lpNorm, lpNorm]
      exact ENNReal.toReal_mono hsum_mem.eLpNorm_ne_top
        (eLpNorm_mono_ae_real (hdiff_c2.continuous_iteratedFDeriv (by simp)).aestronglyMeasurable
          (ae_of_all _ hpt1))
    calc lpNorm (iteratedFDeriv ℝ 1 diff) p (volume : Measure (Euc N))
        ≤ lpNorm (∑ j : Fin N, g1 j) p (volume : Measure (Euc N)) := hle1
      _ ≤ ∑ j : Fin N, lpNorm (g1 j) p (volume : Measure (Euc N)) :=
          lpNorm_sum_le (fun j _ => hg1_mem j) hp_le
      _ = _ := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [lpNorm, Lp.norm_def]
          congr 1
          refine eLpNorm_congr_norm_ae (hg1_mem j).aestronglyMeasurable
            (Lp.aestronglyMeasurable _) ?_
          filter_upwards [hg1_ae j] with x hx
          dsimp only [g1]; rw [hx, norm_norm]
  have h2 : lpNorm (iteratedFDeriv ℝ 2 diff) p (volume : Measure (Euc N)) ≤
      ∑ j : Fin N, ∑ k : Fin N,
        ‖sliceConv lam (p := p)
            (testFunction_deriv_deriv_cont φ (EuclideanSpace.single j 1, 0)
              (EuclideanSpace.single k 1, 0))
            (testFunction_deriv_deriv_supp φ (EuclideanSpace.single j 1, 0)
              (EuclideanSpace.single k 1, 0)) t -
          sliceConv lam (p := p)
            (testFunction_deriv_deriv_cont φ (EuclideanSpace.single j 1, 0)
              (EuclideanSpace.single k 1, 0))
            (testFunction_deriv_deriv_supp φ (EuclideanSpace.single j 1, 0)
              (EuclideanSpace.single k 1, 0)) s‖ := by
    let s2 (jk : Fin N × Fin N) (r : ℝ) := sliceConv lam (p := p)
      (testFunction_deriv_deriv_cont φ (EuclideanSpace.single jk.1 1, 0)
        (EuclideanSpace.single jk.2 1, 0))
      (testFunction_deriv_deriv_supp φ (EuclideanSpace.single jk.1 1, 0)
        (EuclideanSpace.single jk.2 1, 0)) r
    let g2 : Fin N × Fin N → Euc N → ℝ := fun jk x =>
      ‖smoothHeatResolvent lam (fun z =>
          fderiv ℝ (fun z' => fderiv ℝ (φ : Euc N × ℝ → ℝ) z' (EuclideanSpace.single jk.2 1, 0)) z
            (EuclideanSpace.single jk.1 1, 0)) (x, t) -
        smoothHeatResolvent lam (fun z =>
          fderiv ℝ (fun z' => fderiv ℝ (φ : Euc N × ℝ → ℝ) z' (EuclideanSpace.single jk.2 1, 0)) z
            (EuclideanSpace.single jk.1 1, 0)) (x, s)‖
    have hg2_ae : ∀ jk : Fin N × Fin N,
        ((s2 jk t - s2 jk s : Lp ℝ p volume) : Euc N → ℝ) =ᵐ[volume] fun x =>
          smoothHeatResolvent lam (fun z =>
            fderiv ℝ (fun z' => fderiv ℝ (φ : Euc N × ℝ → ℝ) z'
              (EuclideanSpace.single jk.2 1, 0)) z (EuclideanSpace.single jk.1 1, 0)) (x, t) -
          smoothHeatResolvent lam (fun z =>
            fderiv ℝ (fun z' => fderiv ℝ (φ : Euc N × ℝ → ℝ) z'
              (EuclideanSpace.single jk.2 1, 0)) z (EuclideanSpace.single jk.1 1, 0)) (x, s) :=
      fun jk => by
        filter_upwards [Lp.coeFn_sub (s2 jk t) (s2 jk s),
          coeFn_sliceConv hlam (p := p) hpt _ _ t,
          coeFn_sliceConv hlam (p := p) hpt _ _ s] with x ha hb hc
        rw [ha, Pi.sub_apply, hb, hc]
    have hg2_mem : ∀ jk : Fin N × Fin N, MemLp (g2 jk) p (volume : Measure (Euc N)) := fun jk =>
      ((Lp.memLp (s2 jk t - s2 jk s)).ae_eq (hg2_ae jk)).norm
    have hpt2 : ∀ x : Euc N, ‖iteratedFDeriv ℝ 2 diff x‖ ≤ (∑ jk : Fin N × Fin N, g2 jk) x := by
      intro x
      simp only [Finset.sum_apply, Fintype.sum_prod_type, g2]
      refine (norm_iteratedFDeriv_two_le_sum hdiff_c2 x).trans_eq ?_
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
      have hfd1 : (fun y : Euc N => fderiv ℝ diff y (EuclideanSpace.single k 1)) =
          (fun y => fderiv ℝ (fun x' => smoothHeatResolvent lam (φ : Euc N × ℝ → ℝ) (x', t)) y
              (EuclideanSpace.single k 1)) -
          (fun y => fderiv ℝ (fun x' => smoothHeatResolvent lam (φ : Euc N × ℝ → ℝ) (x', s)) y
              (EuclideanSpace.single k 1)) := by
        funext y
        have hdt : DifferentiableAt ℝ
            (fun x' : Euc N => smoothHeatResolvent lam (φ : Euc N × ℝ → ℝ) (x', t)) y :=
          (hu_c2.comp (contDiff_id.prodMk (contDiff_const (c := t)))).differentiable
            (by norm_num) y
        have hds : DifferentiableAt ℝ
            (fun x' : Euc N => smoothHeatResolvent lam (φ : Euc N × ℝ → ℝ) (x', s)) y :=
          (hu_c2.comp (contDiff_id.prodMk (contDiff_const (c := s)))).differentiable
            (by norm_num) y
        rw [show diff = (fun x' => smoothHeatResolvent lam (φ : Euc N × ℝ → ℝ) (x', t)) -
            (fun x' => smoothHeatResolvent lam (φ : Euc N × ℝ → ℝ) (x', s)) from rfl,
          fderiv_sub hdt hds]
        rfl
      have hdt2 : DifferentiableAt ℝ
          (fun y : Euc N => fderiv ℝ (fun x' => smoothHeatResolvent lam (φ : Euc N × ℝ → ℝ)
            (x', t)) y (EuclideanSpace.single k 1)) x :=
        (((hu_c2.comp (contDiff_id.prodMk contDiff_const)).fderiv_right (m := 1)
          (by norm_num)).clm_apply contDiff_const).differentiable one_ne_zero x
      have hds2 : DifferentiableAt ℝ
          (fun y : Euc N => fderiv ℝ (fun x' => smoothHeatResolvent lam (φ : Euc N × ℝ → ℝ)
            (x', s)) y (EuclideanSpace.single k 1)) x :=
        (((hu_c2.comp (contDiff_id.prodMk contDiff_const)).fderiv_right (m := 1)
          (by norm_num)).clm_apply contDiff_const).differentiable one_ne_zero x
      rw [hfd1, fderiv_sub hdt2 hds2, sub_apply,
        fderiv_fderiv_slice_eq hu_c2 x (EuclideanSpace.single j 1) (EuclideanSpace.single k 1) t,
        fderiv_fderiv_slice_eq hu_c2 x (EuclideanSpace.single j 1) (EuclideanSpace.single k 1) s,
        fderiv_fderiv_smoothHeatResolvent_apply hlam (φ.contDiff.of_le (by simp))
          φ.hasCompactSupport,
        fderiv_fderiv_smoothHeatResolvent_apply hlam (φ.contDiff.of_le (by simp))
          φ.hasCompactSupport]
    have hsum_mem : MemLp (∑ jk : Fin N × Fin N, g2 jk) p (volume : Measure (Euc N)) := by
      have : (∑ jk : Fin N × Fin N, g2 jk) = fun x => ∑ jk : Fin N × Fin N, g2 jk x := by
        ext x; simp
      rw [this]; exact memLp_finset_sum_aux fun jk _ => hg2_mem jk
    have hle2 : lpNorm (iteratedFDeriv ℝ 2 diff) p (volume : Measure (Euc N)) ≤
        lpNorm (∑ jk : Fin N × Fin N, g2 jk) p (volume : Measure (Euc N)) := by
      rw [lpNorm, lpNorm]
      exact ENNReal.toReal_mono hsum_mem.eLpNorm_ne_top
        (eLpNorm_mono_ae_real (hdiff_c2.continuous_iteratedFDeriv (by simp)).aestronglyMeasurable
          (ae_of_all _ hpt2))
    calc lpNorm (iteratedFDeriv ℝ 2 diff) p (volume : Measure (Euc N))
        ≤ lpNorm (∑ jk : Fin N × Fin N, g2 jk) p (volume : Measure (Euc N)) := hle2
      _ ≤ ∑ jk : Fin N × Fin N, lpNorm (g2 jk) p (volume : Measure (Euc N)) :=
          lpNorm_sum_le (fun jk _ => hg2_mem jk) hp_le
      _ = ∑ j : Fin N, ∑ k : Fin N, ‖s2 (j, k) t - s2 (j, k) s‖ := by
          rw [Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
          rw [lpNorm, Lp.norm_def]
          congr 1
          refine eLpNorm_congr_norm_ae (hg2_mem (j, k)).aestronglyMeasurable
            (Lp.aestronglyMeasurable _) ?_
          filter_upwards [hg2_ae (j, k)] with x hx
          dsimp only [g2]; rw [hx, norm_norm]
  linarith [hsum, h0, h1, h2]

private lemma continuous_smoothResolventSpSlice {N : ℕ} {T lam : ℝ} (hlam : 0 < lam)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hpt : p ≠ ⊤) (φ : 𝓓(spaceTimeCylOpen N T, ℝ)) :
    Continuous (smoothResolventSpSlice hlam (T := T) (p := p) hpt φ) := by
  rw [continuous_iff_continuousAt]
  intro s
  let c0 := sliceConv lam (p := p) φ.continuous φ.hasCompactSupport
  let c1 (j : Fin N) := sliceConv lam (p := p)
    (testFunction_deriv_cont φ (EuclideanSpace.single j 1, 0))
    (testFunction_deriv_supp φ (EuclideanSpace.single j 1, 0))
  let c2 (j k : Fin N) := sliceConv lam (p := p)
    (testFunction_deriv_deriv_cont φ (EuclideanSpace.single j 1, 0) (EuclideanSpace.single k 1, 0))
    (testFunction_deriv_deriv_supp φ (EuclideanSpace.single j 1, 0) (EuclideanSpace.single k 1, 0))
  have hc0 : Continuous c0 := continuous_sliceConv hlam hpt _ _
  have hc1 : ∀ j, Continuous (c1 j) := fun j => continuous_sliceConv hlam hpt _ _
  have hc2 : ∀ j k, Continuous (c2 j k) := fun j k => continuous_sliceConv hlam hpt _ _
  have hc : Continuous (fun t : ℝ => ‖c0 t - c0 s‖ +
      (∑ j : Fin N, ‖c1 j t - c1 j s‖) + ∑ j : Fin N, ∑ k : Fin N, ‖c2 j k t - c2 j k s‖) :=
    (((hc0.sub continuous_const).norm.add
      (continuous_finset_sum_aux Finset.univ fun j _ => ((hc1 j).sub continuous_const).norm)).add
      (continuous_finset_sum_aux Finset.univ fun j _ =>
        continuous_finset_sum_aux Finset.univ fun k _ => ((hc2 j k).sub continuous_const).norm))
  have hlim := hc.tendsto s
  simp only [sub_self, norm_zero, Finset.sum_const_zero, add_zero] at hlim
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  exact squeeze_zero (fun _ => norm_nonneg _)
    (fun t => lpNorm_slice_deriv_sub_le hlam hpt φ t s) hlim

/-- Linear map sending a test function `φ ∈ 𝓓(ℝ^N × (0, T))` to the spatial-regularity
curve `t ↦ (R_λ φ)(·, t)` in `Lᵖ(0, T; W^{2,p}(ℝ^N))`. -/
def smoothResolventSpMap (N : ℕ) (T lam : ℝ) (hlam : 0 < lam)
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (hpt : p ≠ ⊤) :
    𝓓(spaceTimeCylOpen N T, ℝ) →ₗ[ℝ]
      Lp (TauCeti.Wkp (volume : Measure (EuclideanSpace ℝ (Fin N)))
          (⊤ : Opens (EuclideanSpace ℝ (Fin N))) p 2) p
        (volume.restrict (Ioo (0 : ℝ) T)) where
  toFun φ :=
    (memLp_restrict_Ioo_of_continuous (T := T) (p := p)
      (continuous_smoothResolventSpSlice hlam (T := T) (p := p) hpt φ)).toLp _
  map_add' φ ψ := by
    rw [← MemLp.toLp_add]
    refine MemLp.toLp_congr _ _ (ae_of_all _ fun t => ?_)
    dsimp only [Pi.add_apply]
    apply TauCeti.Wkp.ext 2
    have haddL : TauCeti.Wkp.value 2
          (smoothResolventSpSlice hlam (T := T) (p := p) hpt φ t +
           smoothResolventSpSlice hlam (T := T) (p := p) hpt ψ t) =
        TauCeti.Wkp.value 2 (smoothResolventSpSlice hlam (T := T) (p := p) hpt φ t) +
        TauCeti.Wkp.value 2 (smoothResolventSpSlice hlam (T := T) (p := p) hpt ψ t) := by
      rw [← wkp2ValL_apply, map_add, wkp2ValL_apply, wkp2ValL_apply]
    rw [haddL]
    refine Lp.ext ?_
    have h1 := value_smoothResolventSpSlice hlam (T := T) (p := p) hpt (φ + ψ) t
    have h3 := value_smoothResolventSpSlice hlam (T := T) (p := p) hpt φ t
    have h4 := value_smoothResolventSpSlice hlam (T := T) (p := p) hpt ψ t
    rw [← Opens.coe_top] at h1 h3 h4
    have hadd := smoothHeatResolvent_add hlam φ.continuous φ.hasCompactSupport
      ψ.continuous ψ.hasCompactSupport
    filter_upwards [h1,
      Lp.coeFn_add (TauCeti.Wkp.value 2 (smoothResolventSpSlice hlam hpt φ t))
        (TauCeti.Wkp.value 2 (smoothResolventSpSlice hlam hpt ψ t)), h3, h4] with x hx1 hx2 hx3 hx4
    rw [hx1, hx2, Pi.add_apply, hx3, hx4]
    exact congrFun hadd (x, t)
  map_smul' c φ := by
    rw [RingHom.id_apply, ← MemLp.toLp_const_smul]
    refine MemLp.toLp_congr _ _ (ae_of_all _ fun t => ?_)
    dsimp only [Pi.smul_apply]
    apply TauCeti.Wkp.ext 2
    have hsmL : TauCeti.Wkp.value 2
          (c • smoothResolventSpSlice hlam (T := T) (p := p) hpt φ t) =
        c • TauCeti.Wkp.value 2 (smoothResolventSpSlice hlam (T := T) (p := p) hpt φ t) := by
      rw [← wkp2ValL_apply, map_smul, wkp2ValL_apply]
    rw [hsmL]
    refine Lp.ext ?_
    have h1 := value_smoothResolventSpSlice hlam (T := T) (p := p) hpt (c • φ) t
    have h3 := value_smoothResolventSpSlice hlam (T := T) (p := p) hpt φ t
    rw [← Opens.coe_top] at h1 h3
    have hsm := smoothHeatResolvent_smul lam c (φ : Euc N × ℝ → ℝ)
    filter_upwards [h1,
      Lp.coeFn_smul c (TauCeti.Wkp.value 2 (smoothResolventSpSlice hlam hpt φ t)), h3] with
      x hx1 hx2 hx3
    rw [hx1, hx2, Pi.smul_apply, hx3]
    exact congrFun hsm (x, t)

private lemma coeFn_smoothResolventSpMap {N : ℕ} {T lam : ℝ} (hlam : 0 < lam)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hpt : p ≠ ⊤) (φ : 𝓓(spaceTimeCylOpen N T, ℝ)) :
    (smoothResolventSpMap N T lam hlam p hpt φ : ℝ → TauCeti.Wkp volume (⊤ : Opens (Euc N)) p 2)
      =ᵐ[volume.restrict (Ioo (0 : ℝ) T)]
      smoothResolventSpSlice hlam (T := T) (p := p) hpt φ :=
  (memLp_restrict_Ioo_of_continuous (T := T) (p := p)
    (continuous_smoothResolventSpSlice hlam (T := T) (p := p) hpt φ)).coeFn_toLp

theorem valueL_compLpL_smoothResolventSpMap {N : ℕ} {T lam : ℝ} (hlam : 0 < lam)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hpt : p ≠ ⊤) (φ : 𝓓(spaceTimeCylOpen N T, ℝ)) :
    (wkp2ValL (⊤ : Opens (EuclideanSpace ℝ (Fin N))) p).compLpL p
        (volume.restrict (Ioo (0 : ℝ) T))
        (smoothResolventSpMap N T lam hlam p hpt φ) =
      curryCylL N T p (wholeSpaceResolventCyl N T lam p hpt
        (TestFunction.ambientToLp p
          (parabolicCylinderMeasure (Set.univ : Set (EuclideanSpace ℝ (Fin N))) T) φ)) := by
  refine eq_curryCylL_of_ae_slice hpt ?_
  have hcyl_ae := ae_slice_of_ae_cyl (coeFn_wholeSpaceResolventCyl_testFunction hlam hpt φ)
  filter_upwards [(wkp2ValL (⊤ : Opens (Euc N)) p).coeFn_compLpL
      (smoothResolventSpMap N T lam hlam p hpt φ),
    coeFn_smoothResolventSpMap hlam hpt φ, hcyl_ae] with t h1 h2 hct
  rw [h1, h2, wkp2ValL_apply]
  exact (value_smoothResolventSpSlice hlam hpt φ t).trans hct.symm

theorem norm_grad_smoothResolventSpMap_le {N : ℕ} {T lam : ℝ} (hlam : 0 < lam)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hpt : p ≠ ⊤) (φ : 𝓓(spaceTimeCylOpen N T, ℝ)) :
    ‖(wkp2GradL (⊤ : Opens (EuclideanSpace ℝ (Fin N))) p).compLpL p
        (volume.restrict (Ioo (0 : ℝ) T))
        (smoothResolventSpMap N T lam hlam p hpt φ)‖ ≤
      ∑ j : Fin N, lpNorm (fun z : EuclideanSpace ℝ (Fin N) × ℝ =>
        fderiv ℝ (smoothHeatResolvent lam (φ : EuclideanSpace ℝ (Fin N) × ℝ → ℝ)) z
          (EuclideanSpace.single j 1, 0))
        p (volume : Measure (EuclideanSpace ℝ (Fin N) × ℝ)) := by
  have hp_le : 1 ≤ p := Fact.out
  have hu_c2 : ContDiff ℝ 2 (smoothHeatResolvent lam (φ : Euc N × ℝ → ℝ)) :=
    contDiff_smoothHeatResolvent hlam (φ.contDiff.of_le (by simp)) φ.hasCompactSupport
  have hu_diff : Differentiable ℝ (smoothHeatResolvent lam (φ : Euc N × ℝ → ℝ)) :=
    hu_c2.differentiable (by norm_num)
  let gj : Fin N → Euc N × ℝ → ℝ := fun j z =>
    fderiv ℝ (smoothHeatResolvent lam (φ : Euc N × ℝ → ℝ)) z (EuclideanSpace.single j 1, 0)
  have hgj_mem : ∀ j : Fin N, MemLp (gj j) p (volume : Measure (Euc N × ℝ)) := fun j => by
    have heq : gj j = smoothHeatResolvent lam (fun z =>
        fderiv ℝ (φ : Euc N × ℝ → ℝ) z (EuclideanSpace.single j 1, 0)) :=
      funext fun z => fderiv_smoothHeatResolvent_apply hlam (φ.contDiff.of_le (by simp))
        φ.hasCompactSupport z _
    rw [heq]
    exact (Lp.memLp _).ae_eq (smoothHeatResolvent_ae_eq_convolutionLp hlam hpt
      (testFunction_deriv_cont φ (EuclideanSpace.single j 1, 0))
      (testFunction_deriv_supp φ (EuclideanSpace.single j 1, 0))).symm
  let Fj : Fin N → ℝ → ℝ := fun j t =>
    ‖sliceConv lam (p := p) (testFunction_deriv_cont φ (EuclideanSpace.single j 1, 0))
      (testFunction_deriv_supp φ (EuclideanSpace.single j 1, 0)) t‖
  have hFj_cont : ∀ j : Fin N, Continuous (Fj j) := fun j =>
    (continuous_sliceConv hlam (p := p) hpt
      (testFunction_deriv_cont φ (EuclideanSpace.single j 1, 0))
      (testFunction_deriv_supp φ (EuclideanSpace.single j 1, 0))).norm
  have hFj_mem : ∀ j : Fin N, MemLp (Fj j) p (volume.restrict (Ioo (0 : ℝ) T)) := fun j =>
    memLp_restrict_Ioo_of_continuous (hFj_cont j)
  have hFj_eq : ∀ (j : Fin N) (t : ℝ),
      Fj j t = lpNorm (fun x => gj j (x, t)) p (volume : Measure (Euc N)) := fun j t => by
    dsimp only [Fj]
    rw [lpNorm, Lp.norm_def]
    congr 1
    refine eLpNorm_congr_ae ?_
    filter_upwards [coeFn_sliceConv hlam (p := p) hpt
      (testFunction_deriv_cont φ (EuclideanSpace.single j 1, 0))
      (testFunction_deriv_supp φ (EuclideanSpace.single j 1, 0)) t] with x hx
    dsimp only [gj]
    rw [hx, fderiv_smoothHeatResolvent_apply hlam (φ.contDiff.of_le (by simp))
      φ.hasCompactSupport]
  have hpt_le : ∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) T),
      ‖((wkp2GradL (⊤ : Opens (Euc N)) p).compLpL p (volume.restrict (Ioo (0 : ℝ) T))
        (smoothResolventSpMap N T lam hlam p hpt φ)) t‖ ≤ (∑ j : Fin N, Fj j) t := by
    filter_upwards [(wkp2GradL (⊤ : Opens (Euc N)) p).coeFn_compLpL
        (smoothResolventSpMap N T lam hlam p hpt φ),
      coeFn_smoothResolventSpMap hlam hpt φ] with t h1 h2
    rw [h1, h2, wkp2GradL_apply, TauCeti.Wkp.firstOrder_one, ← TauCeti.Wkp.iteratedGradient_zero,
      Finset.sum_apply]
    have hut_c1 : ContDiff ℝ 1 (fun x : Euc N =>
        smoothHeatResolvent lam (φ : Euc N × ℝ → ℝ) (x, t)) :=
      (hu_c2.comp (contDiff_id.prodMk contDiff_const)).of_le (by norm_num)
    have hval1 : (TauCeti.Wkp.value 1
          (TauCeti.Wkp.lowerOrder 1 (smoothResolventSpSlice hlam hpt φ t)) : Euc N → ℝ) =ᵐ[
          volume.restrict ((⊤ : Opens (Euc N)) : Set (Euc N))]
        fun x => smoothHeatResolvent lam (φ : Euc N × ℝ → ℝ) (x, t) := by
      have hv := value_smoothResolventSpSlice hlam (T := T) (p := p) hpt φ t
      rw [← Opens.coe_top] at hv
      simpa only [← TauCeti.Wkp.value_succ] using hv
    have hnorm := TauCeti.Wkp.norm_iteratedGradient_eq_lpNorm_of_contDiffOn 0
      (TauCeti.Wkp.lowerOrder 1 (smoothResolventSpSlice hlam hpt φ t)) hut_c1.contDiffOn hval1
    rw [hnorm, Opens.coe_top, Measure.restrict_univ]
    let g1 : Fin N → Euc N → ℝ := fun j x => ‖gj j (x, t)‖
    have hg1_mem : ∀ j : Fin N, MemLp (g1 j) p (volume : Measure (Euc N)) := fun j => by
      have hae : (sliceConv lam (p := p)
            (testFunction_deriv_cont φ (EuclideanSpace.single j 1, 0))
            (testFunction_deriv_supp φ (EuclideanSpace.single j 1, 0)) t : Euc N → ℝ)
          =ᵐ[volume] fun x => gj j (x, t) := by
        filter_upwards [coeFn_sliceConv hlam (p := p) hpt
          (testFunction_deriv_cont φ (EuclideanSpace.single j 1, 0))
          (testFunction_deriv_supp φ (EuclideanSpace.single j 1, 0)) t] with x hx
        dsimp only [gj]
        rw [hx, fderiv_smoothHeatResolvent_apply hlam (φ.contDiff.of_le (by simp))
          φ.hasCompactSupport]
      exact ((Lp.memLp _).ae_eq hae).norm
    have hsum_mem : MemLp (∑ j : Fin N, g1 j) p (volume : Measure (Euc N)) := by
      have : (∑ j : Fin N, g1 j) = fun x => ∑ j : Fin N, g1 j x := by ext x; simp
      rw [this]; exact memLp_finset_sum_aux fun j _ => hg1_mem j
    have hpt1 : ∀ x : Euc N,
        ‖iteratedFDeriv ℝ 1 (fun x' => smoothHeatResolvent lam (φ : Euc N × ℝ → ℝ) (x', t)) x‖ ≤
        (∑ j : Fin N, g1 j) x := fun x => by
      simp only [Finset.sum_apply, g1, gj]
      refine (norm_iteratedFDeriv_one_le_sum _ x).trans_eq ?_
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [fderiv_slice_eq hu_diff x (EuclideanSpace.single j 1) t]
    have hle1 : lpNorm (iteratedFDeriv ℝ 1 (fun x' =>
          smoothHeatResolvent lam (φ : Euc N × ℝ → ℝ) (x', t))) p (volume : Measure (Euc N)) ≤
        lpNorm (∑ j : Fin N, g1 j) p (volume : Measure (Euc N)) := by
      rw [lpNorm, lpNorm]
      exact ENNReal.toReal_mono hsum_mem.eLpNorm_ne_top
        (eLpNorm_mono_ae_real (hut_c1.continuous_iteratedFDeriv le_rfl).aestronglyMeasurable
          (ae_of_all _ hpt1))
    calc lpNorm (iteratedFDeriv ℝ 1 (fun x' =>
            smoothHeatResolvent lam (φ : Euc N × ℝ → ℝ) (x', t))) p (volume : Measure (Euc N))
        ≤ lpNorm (∑ j : Fin N, g1 j) p (volume : Measure (Euc N)) := hle1
      _ ≤ ∑ j : Fin N, lpNorm (g1 j) p (volume : Measure (Euc N)) :=
          lpNorm_sum_le (fun j _ => hg1_mem j) hp_le
      _ = ∑ j : Fin N, Fj j t := by
          refine Finset.sum_congr rfl fun j _ => ?_
          dsimp only [g1]; rw [hFj_eq j t, lpNorm, lpNorm]; congr 1
          exact eLpNorm_norm _ ((((hu_c2.continuous_fderiv (by norm_num)).comp
            (continuous_id.prodMk continuous_const)).clm_apply
            continuous_const).aestronglyMeasurable)
  have hsumF_mem : MemLp (∑ j : Fin N, Fj j) p (volume.restrict (Ioo (0 : ℝ) T)) := by
    rw [show (∑ j : Fin N, Fj j) = fun t => ∑ j : Fin N, Fj j t by ext t; simp]
    exact memLp_finset_sum_aux fun j _ => hFj_mem j
  have hle_sum : ‖(wkp2GradL (⊤ : Opens (Euc N)) p).compLpL p (volume.restrict (Ioo (0 : ℝ) T))
        (smoothResolventSpMap N T lam hlam p hpt φ)‖ ≤
      lpNorm (∑ j : Fin N, Fj j) p (volume.restrict (Ioo (0 : ℝ) T)) := by
    rw [Lp.norm_def, lpNorm]
    exact ENNReal.toReal_mono hsumF_mem.eLpNorm_ne_top
      (eLpNorm_mono_ae_real (Lp.aestronglyMeasurable _) hpt_le)
  calc ‖(wkp2GradL (⊤ : Opens (Euc N)) p).compLpL p (volume.restrict (Ioo (0 : ℝ) T))
          (smoothResolventSpMap N T lam hlam p hpt φ)‖
      ≤ lpNorm (∑ j : Fin N, Fj j) p (volume.restrict (Ioo (0 : ℝ) T)) := hle_sum
    _ ≤ ∑ j : Fin N, lpNorm (Fj j) p (volume.restrict (Ioo (0 : ℝ) T)) :=
        lpNorm_sum_le (fun j _ => hFj_mem j) hp_le
    _ ≤ ∑ j : Fin N, lpNorm (gj j) p (volume : Measure (Euc N × ℝ)) := by
        refine Finset.sum_le_sum fun j _ =>
          lpNorm_time_le_lpNorm_full (hFj_cont j).aestronglyMeasurable (hgj_mem j)
            (ae_of_all _ fun t => ?_)
        rw [Real.norm_of_nonneg (norm_nonneg _)]; exact (hFj_eq j t).le

theorem norm_hess_smoothResolventSpMap_le {N : ℕ} {T lam : ℝ} (hlam : 0 < lam)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hpt : p ≠ ⊤) (φ : 𝓓(spaceTimeCylOpen N T, ℝ)) :
    ‖(wkp2HessL (⊤ : Opens (EuclideanSpace ℝ (Fin N))) p).compLpL p
        (volume.restrict (Ioo (0 : ℝ) T))
        (smoothResolventSpMap N T lam hlam p hpt φ)‖ ≤
      ∑ j : Fin N, ∑ k : Fin N,
        lpNorm (fun z : EuclideanSpace ℝ (Fin N) × ℝ =>
          fderiv ℝ (fun z' => fderiv ℝ
            (smoothHeatResolvent lam (φ : EuclideanSpace ℝ (Fin N) × ℝ → ℝ)) z'
            (EuclideanSpace.single k 1, 0)) z (EuclideanSpace.single j 1, 0))
          p (volume : Measure (EuclideanSpace ℝ (Fin N) × ℝ)) := by
  have hp_le : 1 ≤ p := Fact.out
  have hu_c2 : ContDiff ℝ 2 (smoothHeatResolvent lam (φ : Euc N × ℝ → ℝ)) :=
    contDiff_smoothHeatResolvent hlam (φ.contDiff.of_le (by simp)) φ.hasCompactSupport
  let gjk : Fin N × Fin N → Euc N × ℝ → ℝ := fun jk z =>
    fderiv ℝ (fun z' => fderiv ℝ (smoothHeatResolvent lam (φ : Euc N × ℝ → ℝ)) z'
      (EuclideanSpace.single jk.2 1, 0)) z (EuclideanSpace.single jk.1 1, 0)
  have hgjk_mem : ∀ jk : Fin N × Fin N, MemLp (gjk jk) p (volume : Measure (Euc N × ℝ)) :=
    fun jk => by
      have heq : gjk jk = smoothHeatResolvent lam (fun z =>
          fderiv ℝ (fun z' => fderiv ℝ (φ : Euc N × ℝ → ℝ) z'
            (EuclideanSpace.single jk.2 1, 0)) z (EuclideanSpace.single jk.1 1, 0)) :=
        funext fun z => fderiv_fderiv_smoothHeatResolvent_apply hlam (φ.contDiff.of_le (by simp))
          φ.hasCompactSupport z _ _
      rw [heq]
      exact (Lp.memLp _).ae_eq (smoothHeatResolvent_ae_eq_convolutionLp hlam hpt
        (testFunction_deriv_deriv_cont φ (EuclideanSpace.single jk.1 1, 0)
          (EuclideanSpace.single jk.2 1, 0))
        (testFunction_deriv_deriv_supp φ (EuclideanSpace.single jk.1 1, 0)
          (EuclideanSpace.single jk.2 1, 0))).symm
  let Fjk : Fin N × Fin N → ℝ → ℝ := fun jk t =>
    ‖sliceConv lam (p := p)
      (testFunction_deriv_deriv_cont φ (EuclideanSpace.single jk.1 1, 0)
        (EuclideanSpace.single jk.2 1, 0))
      (testFunction_deriv_deriv_supp φ (EuclideanSpace.single jk.1 1, 0)
        (EuclideanSpace.single jk.2 1, 0)) t‖
  have hFjk_cont : ∀ jk : Fin N × Fin N, Continuous (Fjk jk) := fun jk =>
    (continuous_sliceConv hlam (p := p) hpt
      (testFunction_deriv_deriv_cont φ (EuclideanSpace.single jk.1 1, 0)
        (EuclideanSpace.single jk.2 1, 0))
      (testFunction_deriv_deriv_supp φ (EuclideanSpace.single jk.1 1, 0)
        (EuclideanSpace.single jk.2 1, 0))).norm
  have hFjk_mem : ∀ jk : Fin N × Fin N, MemLp (Fjk jk) p (volume.restrict (Ioo (0 : ℝ) T)) :=
    fun jk => memLp_restrict_Ioo_of_continuous (hFjk_cont jk)
  have hFjk_eq : ∀ (jk : Fin N × Fin N) (t : ℝ),
      Fjk jk t = lpNorm (fun x => gjk jk (x, t)) p (volume : Measure (Euc N)) := fun jk t => by
    dsimp only [Fjk]; rw [lpNorm, Lp.norm_def]; congr 1; refine eLpNorm_congr_ae ?_
    filter_upwards [coeFn_sliceConv hlam (p := p) hpt
      (testFunction_deriv_deriv_cont φ (EuclideanSpace.single jk.1 1, 0)
        (EuclideanSpace.single jk.2 1, 0))
      (testFunction_deriv_deriv_supp φ (EuclideanSpace.single jk.1 1, 0)
        (EuclideanSpace.single jk.2 1, 0)) t] with x hx
    dsimp only [gjk]
    rw [hx, fderiv_fderiv_smoothHeatResolvent_apply hlam (φ.contDiff.of_le (by simp))
      φ.hasCompactSupport]
  have hpt_le : ∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) T),
      ‖((wkp2HessL (⊤ : Opens (Euc N)) p).compLpL p (volume.restrict (Ioo (0 : ℝ) T))
        (smoothResolventSpMap N T lam hlam p hpt φ)) t‖ ≤
        (∑ jk : Fin N × Fin N, Fjk jk) t := by
    filter_upwards [(wkp2HessL (⊤ : Opens (Euc N)) p).coeFn_compLpL
        (smoothResolventSpMap N T lam hlam p hpt φ),
      coeFn_smoothResolventSpMap hlam hpt φ] with t h1 h2
    rw [h1, h2, wkp2HessL_apply, Finset.sum_apply]
    have hut_c2 : ContDiff ℝ 2 (fun x : Euc N =>
        smoothHeatResolvent lam (φ : Euc N × ℝ → ℝ) (x, t)) :=
      hu_c2.comp (contDiff_id.prodMk contDiff_const)
    have hval2 := value_smoothResolventSpSlice hlam (T := T) (p := p) hpt φ t
    rw [← Opens.coe_top] at hval2
    have hnorm := TauCeti.Wkp.norm_iteratedGradient_eq_lpNorm_of_contDiffOn 1
      (smoothResolventSpSlice hlam hpt φ t) hut_c2.contDiffOn hval2
    rw [hnorm, Opens.coe_top, Measure.restrict_univ]
    let g2 : Fin N × Fin N → Euc N → ℝ := fun jk x => ‖gjk jk (x, t)‖
    have hg2_mem : ∀ jk : Fin N × Fin N, MemLp (g2 jk) p (volume : Measure (Euc N)) := fun jk => by
      have hae : (sliceConv lam (p := p)
            (testFunction_deriv_deriv_cont φ (EuclideanSpace.single jk.1 1, 0)
              (EuclideanSpace.single jk.2 1, 0))
            (testFunction_deriv_deriv_supp φ (EuclideanSpace.single jk.1 1, 0)
              (EuclideanSpace.single jk.2 1, 0)) t : Euc N → ℝ)
          =ᵐ[volume] fun x => gjk jk (x, t) := by
        filter_upwards [coeFn_sliceConv hlam (p := p) hpt
          (testFunction_deriv_deriv_cont φ (EuclideanSpace.single jk.1 1, 0)
            (EuclideanSpace.single jk.2 1, 0))
          (testFunction_deriv_deriv_supp φ (EuclideanSpace.single jk.1 1, 0)
            (EuclideanSpace.single jk.2 1, 0)) t] with x hx
        dsimp only [gjk]
        rw [hx, fderiv_fderiv_smoothHeatResolvent_apply hlam (φ.contDiff.of_le (by simp))
          φ.hasCompactSupport]
      exact ((Lp.memLp _).ae_eq hae).norm
    have hsum_mem : MemLp (∑ jk : Fin N × Fin N, g2 jk) p (volume : Measure (Euc N)) := by
      rw [show (∑ jk : Fin N × Fin N, g2 jk) = fun x => ∑ jk : Fin N × Fin N, g2 jk x by
        ext x; simp]
      exact memLp_finset_sum_aux fun jk _ => hg2_mem jk
    have hpt2 : ∀ x : Euc N,
        ‖iteratedFDeriv ℝ 2 (fun x' => smoothHeatResolvent lam (φ : Euc N × ℝ → ℝ) (x', t)) x‖ ≤
        (∑ jk : Fin N × Fin N, g2 jk) x := fun x => by
      simp only [Finset.sum_apply, Fintype.sum_prod_type, g2, gjk]
      refine (norm_iteratedFDeriv_two_le_sum hut_c2 x).trans_eq ?_
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
      rw [fderiv_fderiv_slice_eq hu_c2 x (EuclideanSpace.single j 1) (EuclideanSpace.single k 1) t]
    have hle2 : lpNorm (iteratedFDeriv ℝ 2 (fun x' =>
          smoothHeatResolvent lam (φ : Euc N × ℝ → ℝ) (x', t))) p (volume : Measure (Euc N)) ≤
        lpNorm (∑ jk : Fin N × Fin N, g2 jk) p (volume : Measure (Euc N)) := by
      rw [lpNorm, lpNorm]
      exact ENNReal.toReal_mono hsum_mem.eLpNorm_ne_top
        (eLpNorm_mono_ae_real (hut_c2.continuous_iteratedFDeriv le_rfl).aestronglyMeasurable
          (ae_of_all _ hpt2))
    calc lpNorm (iteratedFDeriv ℝ 2 (fun x' =>
            smoothHeatResolvent lam (φ : Euc N × ℝ → ℝ) (x', t))) p (volume : Measure (Euc N))
        ≤ lpNorm (∑ jk : Fin N × Fin N, g2 jk) p (volume : Measure (Euc N)) := hle2
      _ ≤ ∑ jk : Fin N × Fin N, lpNorm (g2 jk) p (volume : Measure (Euc N)) :=
          lpNorm_sum_le (fun jk _ => hg2_mem jk) hp_le
      _ = ∑ jk : Fin N × Fin N, Fjk jk t := by
          refine Finset.sum_congr rfl fun jk _ => ?_
          dsimp only [g2]; rw [hFjk_eq jk t, lpNorm, lpNorm]; congr 1
          exact eLpNorm_norm _ (((((hu_c2.fderiv_right (m := 1) (by norm_num)).clm_apply
            contDiff_const).continuous_fderiv one_ne_zero).comp
            (continuous_id.prodMk continuous_const)).clm_apply
            continuous_const).aestronglyMeasurable
  have hsumF_mem : MemLp (∑ jk : Fin N × Fin N, Fjk jk) p (volume.restrict (Ioo (0 : ℝ) T)) := by
    rw [show (∑ jk : Fin N × Fin N, Fjk jk) = fun t => ∑ jk : Fin N × Fin N, Fjk jk t by
      ext t; simp]
    exact memLp_finset_sum_aux fun jk _ => hFjk_mem jk
  have hle_sum : ‖(wkp2HessL (⊤ : Opens (Euc N)) p).compLpL p (volume.restrict (Ioo (0 : ℝ) T))
        (smoothResolventSpMap N T lam hlam p hpt φ)‖ ≤
      lpNorm (∑ jk : Fin N × Fin N, Fjk jk) p (volume.restrict (Ioo (0 : ℝ) T)) := by
    rw [Lp.norm_def, lpNorm]
    exact ENNReal.toReal_mono hsumF_mem.eLpNorm_ne_top
      (eLpNorm_mono_ae_real (Lp.aestronglyMeasurable _) hpt_le)
  calc ‖(wkp2HessL (⊤ : Opens (Euc N)) p).compLpL p (volume.restrict (Ioo (0 : ℝ) T))
          (smoothResolventSpMap N T lam hlam p hpt φ)‖
      ≤ lpNorm (∑ jk : Fin N × Fin N, Fjk jk) p (volume.restrict (Ioo (0 : ℝ) T)) := hle_sum
    _ ≤ ∑ jk : Fin N × Fin N, lpNorm (Fjk jk) p (volume.restrict (Ioo (0 : ℝ) T)) :=
        lpNorm_sum_le (fun jk _ => hFjk_mem jk) hp_le
    _ ≤ ∑ jk : Fin N × Fin N, lpNorm (gjk jk) p (volume : Measure (Euc N × ℝ)) := by
        refine Finset.sum_le_sum fun jk _ =>
          lpNorm_time_le_lpNorm_full (hFjk_cont jk).aestronglyMeasurable (hgjk_mem jk)
            (ae_of_all _ fun t => ?_)
        rw [Real.norm_of_nonneg (norm_nonneg _)]; exact (hFjk_eq jk t).le
    _ = ∑ j : Fin N, ∑ k : Fin N, lpNorm (gjk (j, k)) p (volume : Measure (Euc N × ℝ)) :=
        Fintype.sum_prod_type _

theorem norm_smoothResolventSpMap_le {N : ℕ} {T lam : ℝ} (hlam : 0 < lam)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hpt : p ≠ ⊤) (φ : 𝓓(spaceTimeCylOpen N T, ℝ)) :
    ‖smoothResolventSpMap N T lam hlam p hpt φ‖ ≤
      ‖wholeSpaceResolventCyl N T lam p hpt
          (TestFunction.ambientToLp p
            (parabolicCylinderMeasure (Set.univ : Set (EuclideanSpace ℝ (Fin N))) T) φ)‖ +
        ‖(wkp2GradL (⊤ : Opens (EuclideanSpace ℝ (Fin N))) p).compLpL p
          (volume.restrict (Ioo (0 : ℝ) T))
          (smoothResolventSpMap N T lam hlam p hpt φ)‖ +
        ‖(wkp2HessL (⊤ : Opens (EuclideanSpace ℝ (Fin N))) p).compLpL p
          (volume.restrict (Ioo (0 : ℝ) T))
          (smoothResolventSpMap N T lam hlam p hpt φ)‖ := by
  have h1 := norm_lp_wkp2_le (smoothResolventSpMap N T lam hlam p hpt φ)
  have hval : ‖(wkp2ValL (⊤ : Opens (Euc N)) p).compLpL p (volume.restrict (Ioo (0 : ℝ) T))
        (smoothResolventSpMap N T lam hlam p hpt φ)‖ ≤
      ‖wholeSpaceResolventCyl N T lam p hpt
        (TestFunction.ambientToLp p (parabolicCylinderMeasure (Set.univ : Set (Euc N)) T) φ)‖ := by
    rw [valueL_compLpL_smoothResolventSpMap]
    exact ((curryCylL N T p).le_opNorm _).trans
      (by simpa using mul_le_mul_of_nonneg_right (norm_curryCylL_le N T p hpt) (norm_nonneg _))
  linarith

/-- Continuous linear weak Laplacian on `ℝ^N` valued in `L^p(volume.restrict Set.univ)`. -/
def wkpWeakLaplacianUnivL (N : ℕ) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    TauCeti.Wkp volume (⊤ : Opens (EuclideanSpace ℝ (Fin N))) p 2 →L[ℝ]
      Lp ℝ p (volume.restrict (Set.univ : Set (EuclideanSpace ℝ (Fin N)))) :=
  ((Lp.compMeasurePreservingₗᵢ (E := ℝ) (p := p) ℝ id
    ⟨measurable_id, by simp [Opens.coe_top]⟩).toContinuousLinearMap).comp
    (wkpWeakLaplacianL (⊤ : Opens (EuclideanSpace ℝ (Fin N))) p)

theorem coeFn_wkpWeakLaplacianUnivL {N : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (u : TauCeti.Wkp volume (⊤ : Opens (EuclideanSpace ℝ (Fin N))) p 2) :
    (wkpWeakLaplacianUnivL N p u : EuclideanSpace ℝ (Fin N) → ℝ)
      =ᵐ[volume.restrict (Set.univ : Set (EuclideanSpace ℝ (Fin N)))]
      (wkpWeakLaplacian u : EuclideanSpace ℝ (Fin N) → ℝ) := by
  have hmp : MeasurePreserving (id : Euc N → Euc N)
      (volume.restrict (Set.univ : Set (Euc N)))
      (volume.restrict ((⊤ : Opens (Euc N)) : Set (Euc N))) :=
    ⟨measurable_id, by simp [Opens.coe_top]⟩
  have h1 : (wkpWeakLaplacianUnivL N p u : Euc N → ℝ)
      =ᵐ[volume.restrict (Set.univ : Set (Euc N))]
      (wkpWeakLaplacianL (⊤ : Opens (Euc N)) p u : Euc N → ℝ) := by
    change ((Lp.compMeasurePreserving id hmp (wkpWeakLaplacianL (⊤ : Opens (Euc N)) p u) :
      Lp ℝ p (volume.restrict (Set.univ : Set (Euc N)))) : Euc N → ℝ)
      =ᵐ[volume.restrict (Set.univ : Set (Euc N))] _
    simpa only [Function.comp_id] using
      Lp.coeFn_compMeasurePreserving (wkpWeakLaplacianL (⊤ : Opens (Euc N)) p u) hmp
  rwa [wkpWeakLaplacianL_apply] at h1

theorem coeFn_wkpWeakLaplacianUnivL_smoothResolventSpMap {N : ℕ} {T lam : ℝ} (hlam : 0 < lam)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hpt : p ≠ ⊤) (φ : 𝓓(spaceTimeCylOpen N T, ℝ)) :
    ∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) T),
      ((wkpWeakLaplacianUnivL N p).compLpL p (volume.restrict (Ioo (0 : ℝ) T))
        (smoothResolventSpMap N T lam hlam p hpt φ) t : EuclideanSpace ℝ (Fin N) → ℝ)
      =ᵐ[volume.restrict (Set.univ : Set (EuclideanSpace ℝ (Fin N)))]
        fun x => Δ (fun y => smoothHeatResolvent lam
          (φ : EuclideanSpace ℝ (Fin N) × ℝ → ℝ) (y, t)) x := by
  have hu_c2 : ContDiff ℝ 2 (smoothHeatResolvent lam (φ : Euc N × ℝ → ℝ)) :=
    contDiff_smoothHeatResolvent hlam (φ.contDiff.of_le (by simp)) φ.hasCompactSupport
  filter_upwards [(wkpWeakLaplacianUnivL N p).coeFn_compLpL
      (smoothResolventSpMap N T lam hlam p hpt φ),
    coeFn_smoothResolventSpMap hlam hpt φ] with t hlap_comp hsp_t
  rw [hlap_comp, hsp_t]
  have hval2 := value_smoothResolventSpSlice hlam (T := T) (p := p) hpt φ t
  rw [← Opens.coe_top] at hval2
  exact (coeFn_wkpWeakLaplacianUnivL (smoothResolventSpSlice hlam hpt φ t)).trans
    (wkpWeakLaplacian_ae_eq_of_contDiffOn (smoothResolventSpSlice hlam hpt φ t)
      (hu_c2.comp (contDiff_id.prodMk (contDiff_const (c := t)))).contDiffOn hval2)

end SmoothMaps

end TauCeti.PDE
