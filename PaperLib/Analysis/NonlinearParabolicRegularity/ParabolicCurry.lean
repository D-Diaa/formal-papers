module

public import PaperLib.Analysis.NonlinearParabolicRegularity.HalfSpaceResolvent
public import PaperLib.Analysis.NonlinearParabolicRegularity.NeumannAtlas

/-!
# Open-Domain Parabolic Cylinder Currying and Finite-Overlap `L^p` Bounds

Provides:
1. `curryCylOpenL` and `uncurryCylOpenL`: isometric mutual inverses between
   `L^p(Ω × (0, T))` and `L^p(0, T; L^p(Ω))` for any open `Ω ⊆ ℝ^N` and `1 ≤ p < ∞`.
2. Dimension-only finite-overlap and partition-of-unity `L^p` summation bounds
   (`sum_norm_rpow_le_of_ae_weight`, `norm_sum_rpow_le_of_ae_card_support_le`,
   `norm_sum_le_of_ae_card_support_le`), plus finite-sum closure of `bochnerW1pHasTraceZero`
   and `IsNeumannCompatibleW2p`.
-/

public section
noncomputable section

open Filter MeasureTheory Metric Set TauCeti Real TopologicalSpace
open scoped ContDiff Distributions ENNReal Gradient NNReal InnerProductSpace Topology

namespace TauCeti.PDE

open PaperLib.PDE
open PaperLib.Analysis.NonlinearParabolicRegularity.NeumannSobolev

private abbrev Euc (N : ℕ) := EuclideanSpace ℝ (Fin N)

/-! ### Section 1: Open-Domain Parabolic Cylinder Currying and Uncurrying -/

section OpenCylCurry

/-- Fubini currying CLM `L^p(Ω × (0, T)) →L[ℝ] L^p(0, T; L^p(Ω))` for any open `Ω ⊆ ℝ^N`. -/
def curryCylOpenL {N : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin N))) (T : ℝ) (p : ℝ≥0∞)
    [Fact (1 ≤ p)] :
    Lp ℝ p (parabolicCylinderMeasure (Ω : Set (EuclideanSpace ℝ (Fin N))) T) →L[ℝ]
      Lp (Lp ℝ p (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))))) p
        (volume.restrict (Ioo (0 : ℝ) T)) :=
  ((restrictSpaceL Ω p).compLpL p (volume.restrict (Ioo (0 : ℝ) T))).comp
    ((curryCylL N T p).comp (extZeroCylOpenL Ω T p))

/-- Almost every time slice of `curryCylOpenL Ω T p f` agrees a.e. in `Ω` with `x ↦ f (x, t)`. -/
theorem coeFn_curryCylOpenL {N : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin N))} {T : ℝ}
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hpt : p ≠ ⊤)
    (f : Lp ℝ p (parabolicCylinderMeasure (Ω : Set (EuclideanSpace ℝ (Fin N))) T)) :
    ∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) T),
      ((curryCylOpenL Ω T p f t :
          Lp ℝ p (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))))) :
        EuclideanSpace ℝ (Fin N) → ℝ)
        =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))]
        fun x => (f : EuclideanSpace ℝ (Fin N) × ℝ → ℝ) (x, t) := by
  have h1 := (restrictSpaceL Ω p).coeFn_compLpL (curryCylL N T p (extZeroCylOpenL Ω T p f))
  have h2 := coeFn_curryCylL hpt (extZeroCylOpenL Ω T p f)
  have h3 := slice_ae_of_ae_eq_parabolicCylinderMeasure (coeFn_extZeroCylOpenL Ω T p f)
  filter_upwards [h1, h2, h3] with t ht1 ht2 ht3
  change ((restrictSpaceL Ω p).compLpL p (volume.restrict (Ioo (0 : ℝ) T))
      (curryCylL N T p (extZeroCylOpenL Ω T p f)) t : Euc N → ℝ) =ᵐ[volume.restrict ↑Ω] _
  rw [ht1]
  have hsub : (Ω : Set (Euc N)) ⊆ Set.univ := Set.subset_univ _
  filter_upwards [coeFn_restrictSpaceL Ω p (curryCylL N T p (extZeroCylOpenL Ω T p f) t),
    ae_restrict_of_ae_restrict_of_subset hsub ht2,
    ae_restrict_of_ae_restrict_of_subset hsub ht3,
    ae_restrict_mem Ω.isOpen.measurableSet] with x hx1 hx2 hx3 hxΩ
  rw [hx1, hx2, hx3]
  have hz : (x, t) ∈ (Ω : Set (Euc N)) ×ˢ (Set.univ : Set ℝ) := ⟨hxΩ, trivial⟩
  exact Set.indicator_of_mem hz _

/-- Characterization of `curryCylOpenL Ω T p f` by a.e. equality of time slices. -/
theorem eq_curryCylOpenL_of_ae_slice {N : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin N))} {T : ℝ}
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hpt : p ≠ ⊤)
    {f : Lp ℝ p (parabolicCylinderMeasure (Ω : Set (EuclideanSpace ℝ (Fin N))) T)}
    {U : Lp (Lp ℝ p (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))))) p
      (volume.restrict (Ioo (0 : ℝ) T))}
    (h : ∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) T),
      (U t : EuclideanSpace ℝ (Fin N) → ℝ)
        =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))]
        fun x => (f : EuclideanSpace ℝ (Fin N) × ℝ → ℝ) (x, t)) :
    U = curryCylOpenL Ω T p f := by
  refine Lp.ext ?_
  filter_upwards [h, coeFn_curryCylOpenL hpt f] with t ht1 ht2
  exact Lp.ext (ht1.trans ht2.symm)

/-- `curryCylOpenL` is an exact isometry for `1 ≤ p < ∞`. -/
theorem norm_curryCylOpenL {N : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin N))} {T : ℝ}
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hpt : p ≠ ⊤)
    (f : Lp ℝ p (parabolicCylinderMeasure (Ω : Set (EuclideanSpace ℝ (Fin N))) T)) :
    ‖curryCylOpenL Ω T p f‖ = ‖f‖ := by
  rw [Lp.norm_def, Lp.norm_def]
  congr 1
  rw [eLpNorm_cyl_eq_eLpNorm_time (Lp.aestronglyMeasurable f),
    ← eLpNorm_eNorm _ (Lp.aestronglyMeasurable (curryCylOpenL Ω T p f))]
  refine eLpNorm_congr_ae ?_
  filter_upwards [coeFn_curryCylOpenL hpt f] with t ht
  rw [← ofReal_norm, Lp.norm_def, ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top _)]
  exact eLpNorm_congr_ae ht

theorem opNorm_curryCylOpenL_le {N : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin N))) (T : ℝ)
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (hpt : p ≠ ⊤) :
    ‖curryCylOpenL Ω T p‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun f => by
    rw [one_mul, norm_curryCylOpenL hpt]

theorem curryCylOpenL_injective {N : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin N))} {T : ℝ}
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hpt : p ≠ ⊤) :
    Function.Injective (curryCylOpenL Ω T p) := by
  intro f g hfg
  have h0 : ‖f - g‖ = 0 := by
    rw [← norm_curryCylOpenL hpt, map_sub, hfg, sub_self, norm_zero]
  exact sub_eq_zero.1 (norm_eq_zero.1 h0)

private lemma memLp_finset_sum_aux {X : Type*} [MeasurableSpace X] {μ : Measure X} {p : ℝ≥0∞}
    {ι : Type*} (S : Finset ι) {f : ι → X → ℝ} (hf : ∀ i ∈ S, MemLp (f i) p μ) :
    MemLp (fun x => ∑ i ∈ S, f i x) p μ := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    simp_rw [Finset.sum_empty]
    exact MemLp.zero
  | @insert a s ha ih =>
    have hfun : (fun x => ∑ i ∈ insert a s, f i x) = fun x => f a x + ∑ i ∈ s, f i x := by
      funext x; exact Finset.sum_insert ha
    rw [hfun]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma exists_curryCylOpenL_eq_of_simpleFunc {N : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin N))} {T : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hpt : p ≠ ⊤)
    (s : Lp.simpleFunc (Lp ℝ p (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))))) p
      (volume.restrict (Ioo (0 : ℝ) T))) :
    ∃ f : Lp ℝ p (parabolicCylinderMeasure (Ω : Set (EuclideanSpace ℝ (Fin N))) T),
      curryCylOpenL Ω T p f = (s : Lp _ p _) := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le Fact.out).ne'
  have hfin : IsFiniteMeasure (volume.restrict (Ioo (0 : ℝ) T)) :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioo]; exact ENNReal.ofReal_lt_top⟩
  let sf := Lp.simpleFunc.toSimpleFunc s
  let F : EuclideanSpace ℝ (Fin N) × ℝ → ℝ :=
    fun z => (sf z.2 : EuclideanSpace ℝ (Fin N) → ℝ) z.1
  have hmem : MemLp F p (parabolicCylinderMeasure (Ω : Set (EuclideanSpace ℝ (Fin N))) T) := by
    have heq : F = fun z : EuclideanSpace ℝ (Fin N) × ℝ =>
        ∑ v ∈ sf.range,
          (sf ⁻¹' {v}).indicator (fun _ => (1 : ℝ)) z.2 *
            (v : EuclideanSpace ℝ (Fin N) → ℝ) z.1 := by
      funext z
      change (sf z.2 : EuclideanSpace ℝ (Fin N) → ℝ) z.1 = _
      rw [Finset.sum_eq_single (sf z.2)]
      · rw [Set.indicator_of_mem (Set.mem_preimage.2 rfl), one_mul]
      · intro v _ hv
        rw [Set.indicator_of_notMem (by simp [hv.symm]), zero_mul]
      · intro hnot
        exact absurd (SimpleFunc.mem_range_self sf z.2) hnot
    rw [heq]
    refine memLp_finset_sum_aux sf.range fun v _ => ?_
    have hg : MemLp ((sf ⁻¹' {v}).indicator (fun _ => (1 : ℝ))) p
        (volume.restrict (Ioo (0 : ℝ) T)) :=
      (memLp_const (1 : ℝ)).indicator (sf.measurableSet_fiber v).nullMeasurableSet
    exact (memLp_prod_mul_of_ne_top hp0 hpt hg (Lp.memLp v)).1
  refine ⟨hmem.toLp F, (eq_curryCylOpenL_of_ae_slice hpt ?_).symm⟩
  have hsf := Lp.simpleFunc.toSimpleFunc_eq_toFun s
  have hto := slice_ae_of_ae_eq_parabolicCylinderMeasure hmem.coeFn_toLp
  filter_upwards [hsf, hto] with t ht1 ht2
  rw [← ht1]
  exact ht2.symm

private lemma curryCylOpenL_bijective {N : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin N))) (T : ℝ)
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (hpt : p ≠ ⊤) :
    Function.Bijective (curryCylOpenL Ω T p) := by
  refine ⟨curryCylOpenL_injective hpt, ?_⟩
  have hiso : Isometry (curryCylOpenL Ω T p) :=
    AddMonoidHomClass.isometry_of_norm (curryCylOpenL Ω T p) (norm_curryCylOpenL hpt)
  have hclosed : IsClosed (Set.range (curryCylOpenL Ω T p)) :=
    hiso.isUniformInducing.isComplete_range.isClosed
  have hsub : (Lp.simpleFunc (Lp ℝ p (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))))) p
      (volume.restrict (Ioo (0 : ℝ) T)) : Set _) ⊆ Set.range (curryCylOpenL Ω T p) := by
    intro x hx
    exact exists_curryCylOpenL_eq_of_simpleFunc hpt ⟨x, hx⟩
  have hcl : closure (Lp.simpleFunc
      (Lp ℝ p (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))))) p
      (volume.restrict (Ioo (0 : ℝ) T)) : Set _) ⊆ Set.range (curryCylOpenL Ω T p) :=
    closure_minimal hsub hclosed
  rw [(Lp.simpleFunc.dense hpt).closure_eq] at hcl
  intro y
  exact hcl (Set.mem_univ y)

private noncomputable def curryCylOpenEquiv {N : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin N)))
    (T : ℝ) (p : ℝ≥0∞) [Fact (1 ≤ p)] (hpt : p ≠ ⊤) :
    Lp ℝ p (parabolicCylinderMeasure (Ω : Set (EuclideanSpace ℝ (Fin N))) T) ≃ₗ[ℝ]
      Lp (Lp ℝ p (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))))) p
        (volume.restrict (Ioo (0 : ℝ) T)) :=
  LinearEquiv.ofBijective (curryCylOpenL Ω T p).toLinearMap (curryCylOpenL_bijective Ω T p hpt)

/-- Uncurrying CLM `L^p(0, T; L^p(Ω)) →L[ℝ] L^p(Ω × (0, T))` (`1 ≤ p < ∞`), exact inverse to
`curryCylOpenL`. -/
def uncurryCylOpenL {N : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin N))) (T : ℝ) (p : ℝ≥0∞)
    [Fact (1 ≤ p)] (hpt : p ≠ ⊤) :
    Lp (Lp ℝ p (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))))) p
        (volume.restrict (Ioo (0 : ℝ) T)) →L[ℝ]
      Lp ℝ p (parabolicCylinderMeasure (Ω : Set (EuclideanSpace ℝ (Fin N))) T) :=
  (curryCylOpenEquiv Ω T p hpt).symm.toLinearMap.mkContinuous 1 fun U => by
    rw [one_mul, ← norm_curryCylOpenL hpt]
    have h := (curryCylOpenEquiv Ω T p hpt).apply_symm_apply U
    exact le_of_eq (congrArg norm h)

theorem opNorm_uncurryCylOpenL_le {N : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin N))) (T : ℝ)
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (hpt : p ≠ ⊤) :
    ‖uncurryCylOpenL Ω T p hpt‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

theorem curryCylOpenL_uncurryCylOpenL {N : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin N))) (T : ℝ)
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (hpt : p ≠ ⊤)
    (U : Lp (Lp ℝ p (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))))) p
      (volume.restrict (Ioo (0 : ℝ) T))) :
    curryCylOpenL Ω T p (uncurryCylOpenL Ω T p hpt U) = U :=
  (curryCylOpenEquiv Ω T p hpt).apply_symm_apply U

theorem curryCylOpenL_comp_uncurryCylOpenL {N : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin N)))
    (T : ℝ) (p : ℝ≥0∞) [Fact (1 ≤ p)] (hpt : p ≠ ⊤) :
    (curryCylOpenL Ω T p).comp (uncurryCylOpenL Ω T p hpt) = ContinuousLinearMap.id ℝ _ :=
  ContinuousLinearMap.ext (curryCylOpenL_uncurryCylOpenL Ω T p hpt)

theorem uncurryCylOpenL_curryCylOpenL {N : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin N))) (T : ℝ)
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (hpt : p ≠ ⊤)
    (f : Lp ℝ p (parabolicCylinderMeasure (Ω : Set (EuclideanSpace ℝ (Fin N))) T)) :
    uncurryCylOpenL Ω T p hpt (curryCylOpenL Ω T p f) = f :=
  (curryCylOpenEquiv Ω T p hpt).symm_apply_apply f

theorem uncurryCylOpenL_comp_curryCylOpenL {N : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin N)))
    (T : ℝ) (p : ℝ≥0∞) [Fact (1 ≤ p)] (hpt : p ≠ ⊤) :
    (uncurryCylOpenL Ω T p hpt).comp (curryCylOpenL Ω T p) = ContinuousLinearMap.id ℝ _ :=
  ContinuousLinearMap.ext (uncurryCylOpenL_curryCylOpenL Ω T p hpt)

theorem norm_uncurryCylOpenL {N : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin N))} {T : ℝ}
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hpt : p ≠ ⊤)
    (U : Lp (Lp ℝ p (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))))) p
      (volume.restrict (Ioo (0 : ℝ) T))) :
    ‖uncurryCylOpenL Ω T p hpt U‖ = ‖U‖ := by
  rw [← norm_curryCylOpenL hpt, curryCylOpenL_uncurryCylOpenL]

theorem coeFn_uncurryCylOpenL_slice {N : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin N))} {T : ℝ}
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hpt : p ≠ ⊤)
    (U : Lp (Lp ℝ p (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))))) p
      (volume.restrict (Ioo (0 : ℝ) T))) :
    ∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) T),
      (U t : EuclideanSpace ℝ (Fin N) → ℝ)
        =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))]
        fun x => (uncurryCylOpenL Ω T p hpt U : EuclideanSpace ℝ (Fin N) × ℝ → ℝ) (x, t) := by
  have h := coeFn_curryCylOpenL hpt (uncurryCylOpenL Ω T p hpt U)
  rwa [curryCylOpenL_uncurryCylOpenL] at h

end OpenCylCurry

/-! ### Section 2: Finite-Overlap & Partition-of-Unity `L^p` Summation Bounds -/

section OverlapBounds

private lemma aemeasurable_finset_sum_ennreal {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {ι : Type*} (S : Finset ι) {f : ι → X → ℝ≥0∞}
    (hf : ∀ i ∈ S, AEMeasurable (f i) μ) :
    AEMeasurable (fun x => ∑ i ∈ S, f i x) μ := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    simp_rw [Finset.sum_empty]
    exact aemeasurable_const
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma lintegral_finset_sum_aemeas {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {ι : Type*} (S : Finset ι) {f : ι → X → ℝ≥0∞}
    (hf : ∀ i ∈ S, AEMeasurable (f i) μ) :
    ∫⁻ x, ∑ i ∈ S, f i x ∂μ = ∑ i ∈ S, ∫⁻ x, f i x ∂μ := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    rw [lintegral_add_left' (hf a (Finset.mem_insert_self a s)),
      ih fun i hi => hf i (Finset.mem_insert_of_mem hi)]

private lemma norm_rpow_eq_lintegral_toReal {X E : Type*} [MeasurableSpace X]
    [NormedAddCommGroup E] {μ : Measure X} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hpt : p ≠ ⊤)
    (u : Lp E p μ) :
    ‖u‖ ^ p.toReal = (∫⁻ x, ‖u x‖ₑ ^ p.toReal ∂μ).toReal := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le Fact.out).ne'
  have hpr : 0 < p.toReal := ENNReal.toReal_pos hp0 hpt
  rw [Lp.norm_def, eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hpt (Lp.aestronglyMeasurable u),
    ENNReal.toReal_rpow, ← ENNReal.rpow_mul, one_div_mul_cancel hpr.ne', ENNReal.rpow_one]

private lemma lintegral_enorm_rpow_ne_top {X E : Type*} [MeasurableSpace X]
    [NormedAddCommGroup E] {μ : Measure X} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hpt : p ≠ ⊤)
    (u : Lp E p μ) :
    (∫⁻ x, ‖u x‖ₑ ^ p.toReal ∂μ) ≠ ⊤ := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le Fact.out).ne'
  have hpr : 0 < p.toReal := ENNReal.toReal_pos hp0 hpt
  have hlt := Lp.eLpNorm_lt_top u
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hpt (Lp.aestronglyMeasurable u)] at hlt
  intro htop
  rw [htop, ENNReal.top_rpow_of_pos (one_div_pos.2 hpr)] at hlt
  exact lt_irrefl _ hlt

private lemma one_le_toReal_of_fact {p : ℝ≥0∞} [Fact (1 ≤ p)] (hpt : p ≠ ⊤) : 1 ≤ p.toReal := by
  simpa only [ENNReal.toReal_one] using ENNReal.toReal_mono hpt (Fact.out : (1 : ℝ≥0∞) ≤ p)

/-- Partition-of-unity `L^p` summation bound: if `0 ≤ w_i`, `∑ w_i ≤ 1`, and
`‖g_i(x)‖ ≤ w_i(x) ‖f(x)‖` a.e., then `∑ ‖g_i‖^p ≤ ‖f‖^p`. -/
theorem sum_norm_rpow_le_of_ae_weight {X E : Type*} [MeasurableSpace X]
    [NormedAddCommGroup E] {μ : Measure X} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hpt : p ≠ ⊤)
    {ι : Type*} (S : Finset ι) {w : ι → X → ℝ}
    (hw0 : ∀ i ∈ S, ∀ᵐ x ∂μ, 0 ≤ w i x)
    (hsum : ∀ᵐ x ∂μ, ∑ i ∈ S, w i x ≤ 1)
    {f : Lp E p μ} {g : ι → Lp E p μ}
    (hg : ∀ i ∈ S, ∀ᵐ x ∂μ, ‖g i x‖ ≤ w i x * ‖f x‖) :
    ∑ i ∈ S, ‖g i‖ ^ p.toReal ≤ ‖f‖ ^ p.toReal := by
  have hp1 : 1 ≤ p.toReal := one_le_toReal_of_fact hpt
  have hpr : 0 < p.toReal := zero_lt_one.trans_le hp1
  simp_rw [norm_rpow_eq_lintegral_toReal hpt]
  rw [← ENNReal.toReal_sum (fun i _ => lintegral_enorm_rpow_ne_top hpt (g i))]
  refine ENNReal.toReal_mono (lintegral_enorm_rpow_ne_top hpt f) ?_
  rw [← lintegral_finset_sum_aemeas S fun i _ =>
    (Lp.aestronglyMeasurable (g i)).eNorm.pow_const p.toReal]
  refine lintegral_mono_ae ?_
  have hw0_all : ∀ᵐ x ∂μ, ∀ i ∈ S, 0 ≤ w i x := (ae_ball_iff S.countable_toSet).2 hw0
  have hg_all : ∀ᵐ x ∂μ, ∀ i ∈ S, ‖g i x‖ ≤ w i x * ‖f x‖ := (ae_ball_iff S.countable_toSet).2 hg
  filter_upwards [hw0_all, hg_all, hsum] with x h0 hgx hsx
  have hreal : ∑ i ∈ S, ‖g i x‖ ^ p.toReal ≤ ‖f x‖ ^ p.toReal := by
    calc ∑ i ∈ S, ‖g i x‖ ^ p.toReal
        ≤ ∑ i ∈ S, (w i x * ‖f x‖) ^ p.toReal :=
          Finset.sum_le_sum fun i hi =>
            Real.rpow_le_rpow (norm_nonneg _) (hgx i hi) hpr.le
      _ = ∑ i ∈ S, w i x ^ p.toReal * ‖f x‖ ^ p.toReal :=
          Finset.sum_congr rfl fun i hi =>
            Real.mul_rpow (h0 i hi) (norm_nonneg _)
      _ ≤ ∑ i ∈ S, w i x * ‖f x‖ ^ p.toReal :=
          Finset.sum_le_sum fun i hi => by
            have hwi_le : w i x ≤ 1 :=
              (Finset.single_le_sum (fun j hj => h0 j hj) hi).trans hsx
            exact mul_le_mul_of_nonneg_right
              (Real.rpow_le_self_of_le_one (h0 i hi) hwi_le hp1)
              (Real.rpow_nonneg (norm_nonneg _) _)
      _ = (∑ i ∈ S, w i x) * ‖f x‖ ^ p.toReal := (Finset.sum_mul S _ _).symm
      _ ≤ 1 * ‖f x‖ ^ p.toReal :=
          mul_le_mul_of_nonneg_right hsx (Real.rpow_nonneg (norm_nonneg _) _)
      _ = ‖f x‖ ^ p.toReal := one_mul _
  have hcast : ∀ i : ι, ‖g i x‖ₑ ^ p.toReal = ENNReal.ofReal (‖g i x‖ ^ p.toReal) := fun i => by
    rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hpr.le]
  simp_rw [hcast]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => Real.rpow_nonneg (norm_nonneg _) _),
    ← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hpr.le]
  exact ENNReal.ofReal_le_ofReal hreal

/-- A.e. pointwise evaluation of a finite sum in `Lp`. -/
theorem coeFn_finset_sum_lp {X E : Type*} [MeasurableSpace X] [NormedAddCommGroup E]
    {μ : Measure X} {p : ℝ≥0∞} {ι : Type*} (S : Finset ι) (g : ι → Lp E p μ) :
    (⇑(∑ i ∈ S, g i) : X → E) =ᵐ[μ] fun x => ∑ i ∈ S, g i x := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    simp_rw [Finset.sum_empty]
    exact Lp.coeFn_zero E p μ
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    filter_upwards [Lp.coeFn_add (g a) (∑ i ∈ s, g i), ih] with x hx1 hx2
    rw [hx1, Pi.add_apply, hx2]

/-- Finite-overlap `L^p` summation bound: if a.e. at most `M` summands `g_i(x)` are nonzero, then
`‖∑ g_i‖^p ≤ M^p ∑ ‖g_i‖^p`, completely independent of `S.card`. -/
theorem norm_sum_rpow_le_of_ae_card_support_le {X E : Type*} [MeasurableSpace X]
    [NormedAddCommGroup E] {μ : Measure X} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hpt : p ≠ ⊤)
    {ι : Type*} (S : Finset ι) (M : ℕ) (g : ι → Lp E p μ)
    (hcard : ∀ᵐ x ∂μ, ∃ F ⊆ S, F.card ≤ M ∧ ∀ i ∈ S, i ∉ F → g i x = 0) :
    ‖∑ i ∈ S, g i‖ ^ p.toReal ≤ (M : ℝ) ^ p.toReal * ∑ i ∈ S, ‖g i‖ ^ p.toReal := by
  have hp1 : 1 ≤ p.toReal := one_le_toReal_of_fact hpt
  have hpr : 0 < p.toReal := zero_lt_one.trans_le hp1
  simp_rw [norm_rpow_eq_lintegral_toReal hpt]
  rw [← ENNReal.toReal_sum (fun i _ => lintegral_enorm_rpow_ne_top hpt (g i)),
    ← ENNReal.toReal_ofReal (Real.rpow_nonneg (Nat.cast_nonneg M) p.toReal),
    ← ENNReal.toReal_mul]
  have hrhs_ne : ENNReal.ofReal ((M : ℝ) ^ p.toReal) *
      ∑ i ∈ S, ∫⁻ x, ‖g i x‖ₑ ^ p.toReal ∂μ ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ENNReal.sum_ne_top.2 fun i _ => lintegral_enorm_rpow_ne_top hpt (g i))
  refine ENNReal.toReal_mono hrhs_ne ?_
  rw [← lintegral_finset_sum_aemeas S fun i _ =>
      (Lp.aestronglyMeasurable (g i)).eNorm.pow_const p.toReal,
    ← lintegral_const_mul'' _ (aemeasurable_finset_sum_ennreal S fun i _ =>
      (Lp.aestronglyMeasurable (g i)).eNorm.pow_const p.toReal)]
  refine lintegral_mono_ae ?_
  filter_upwards [coeFn_finset_sum_lp S g, hcard] with x hsum_x hcard_x
  rw [hsum_x]
  rcases hcard_x with ⟨F, hFS, hFcard, hFzero⟩
  have hreal : ‖∑ i ∈ S, g i x‖ ^ p.toReal ≤ (M : ℝ) ^ p.toReal * ∑ i ∈ S, ‖g i x‖ ^ p.toReal := by
    have hsumF : ∑ i ∈ S, g i x = ∑ i ∈ F, g i x :=
      (Finset.sum_subset hFS fun i hiS hiF => hFzero i hiS hiF).symm
    rw [hsumF]
    rcases F.eq_empty_or_nonempty with hFe | hFne
    · rw [hFe, Finset.sum_empty, norm_zero, Real.zero_rpow hpr.ne']
      exact mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg M) _)
        (Finset.sum_nonneg fun i _ => Real.rpow_nonneg (norm_nonneg _) _)
    · obtain ⟨i₀, hi₀F, hi₀_max⟩ := F.exists_max_image (fun i => ‖g i x‖) hFne
      have hi₀S : i₀ ∈ S := hFS hi₀F
      have hnorm_le : ‖∑ i ∈ F, g i x‖ ≤ (M : ℝ) * ‖g i₀ x‖ := by
        calc ‖∑ i ∈ F, g i x‖
            ≤ ∑ i ∈ F, ‖g i x‖ := norm_sum_le F _
          _ ≤ ∑ _i ∈ F, ‖g i₀ x‖ := Finset.sum_le_sum fun i hi => hi₀_max i hi
          _ = (F.card : ℝ) * ‖g i₀ x‖ := by rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ (M : ℝ) * ‖g i₀ x‖ :=
            mul_le_mul_of_nonneg_right (Nat.cast_le.2 hFcard) (norm_nonneg _)
      calc ‖∑ i ∈ F, g i x‖ ^ p.toReal
          ≤ ((M : ℝ) * ‖g i₀ x‖) ^ p.toReal :=
            Real.rpow_le_rpow (norm_nonneg _) hnorm_le hpr.le
        _ = (M : ℝ) ^ p.toReal * ‖g i₀ x‖ ^ p.toReal :=
            Real.mul_rpow (Nat.cast_nonneg M) (norm_nonneg _)
        _ ≤ (M : ℝ) ^ p.toReal * ∑ i ∈ S, ‖g i x‖ ^ p.toReal :=
            mul_le_mul_of_nonneg_left
              (Finset.single_le_sum (f := fun i => ‖g i x‖ ^ p.toReal)
                (fun i _ => Real.rpow_nonneg (norm_nonneg _) _) hi₀S)
              (Real.rpow_nonneg (Nat.cast_nonneg M) _)
  have hcast : ∀ i : ι, ‖g i x‖ₑ ^ p.toReal = ENNReal.ofReal (‖g i x‖ ^ p.toReal) := fun i => by
    rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hpr.le]
  simp_rw [hcast]
  rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hpr.le,
    ← ENNReal.ofReal_sum_of_nonneg (fun i _ => Real.rpow_nonneg (norm_nonneg _) _),
    ← ENNReal.ofReal_mul (Real.rpow_nonneg (Nat.cast_nonneg M) _)]
  exact ENNReal.ofReal_le_ofReal hreal

/-- Finite-overlap `L^p` norm bound in `L^p` norm form (taking `p⁻¹`-th power). -/
theorem norm_sum_le_of_ae_card_support_le {X E : Type*} [MeasurableSpace X]
    [NormedAddCommGroup E] {μ : Measure X} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hpt : p ≠ ⊤)
    {ι : Type*} (S : Finset ι) (M : ℕ) (g : ι → Lp E p μ)
    (hcard : ∀ᵐ x ∂μ, ∃ F ⊆ S, F.card ≤ M ∧ ∀ i ∈ S, i ∉ F → g i x = 0) :
    ‖∑ i ∈ S, g i‖ ≤ (M : ℝ) * (∑ i ∈ S, ‖g i‖ ^ p.toReal) ^ p.toReal⁻¹ := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le Fact.out).ne'
  have hpr : 0 < p.toReal := ENNReal.toReal_pos hp0 hpt
  have hpow := norm_sum_rpow_le_of_ae_card_support_le hpt S M g hcard
  have h1 := Real.rpow_le_rpow (Real.rpow_nonneg (norm_nonneg _) _) hpow (inv_nonneg.2 hpr.le)
  rw [← Real.rpow_mul (norm_nonneg _), mul_inv_cancel₀ hpr.ne', Real.rpow_one,
    Real.mul_rpow (Real.rpow_nonneg (Nat.cast_nonneg M) _)
      (Finset.sum_nonneg fun i _ => Real.rpow_nonneg (norm_nonneg _) _),
    ← Real.rpow_mul (Nat.cast_nonneg M), mul_inv_cancel₀ hpr.ne', Real.rpow_one] at h1
  exact h1

/-- Finite-sum closure of `bochnerW1pHasTraceZero`. -/
theorem bochnerW1pHasTraceZero_sum {T : ℝ} (hT : 0 < T) {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    {ι : Type*} (S : Finset ι) (U : ι → BochnerW1p T p X) (x₀ : ι → X)
    (h : ∀ i ∈ S, bochnerW1pHasTraceZero (U i) (x₀ i)) :
    bochnerW1pHasTraceZero (∑ i ∈ S, U i) (∑ i ∈ S, x₀ i) := by
  rw [← bochnerW1pTraceZeroL_eq_iff hT, map_sum]
  exact Finset.sum_congr rfl fun i hi => (bochnerW1pTraceZeroL_eq_iff hT).2 (h i hi)

/-- Finite-sum closure of `IsNeumannCompatibleW2p` on a bounded open domain `Ω`. -/
theorem isNeumannCompatibleW2p_sum {N : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    (_hΩ : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin N))))
    {p : ℝ≥0∞} [Fact (1 ≤ p)] {ι : Type*} (S : Finset ι)
    (u : ι → TauCeti.Wkp volume Ω p 2)
    (h : ∀ i ∈ S, IsNeumannCompatibleW2p Ω p (u i)) :
    IsNeumannCompatibleW2p Ω p (∑ i ∈ S, u i) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]
    exact isNeumannCompatibleW2p_zero Ω p
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact isNeumannCompatibleW2p_add (h a (Finset.mem_insert_self a s))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

end OverlapBounds

end TauCeti.PDE
