module

public import PaperLib.Analysis.Fourier.PontryaginTopology
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
public import Mathlib.MeasureTheory.Measure.FiniteMeasure
public import Mathlib.Topology.ContinuousMap.CompactlySupported
public import TauCeti.MeasureTheory.Function.Lp.Translation
public import TauCeti.MeasureTheory.Group.TypeTags

import PaperLib.Analysis.MaximalDuality.ConvolutionLCA
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Measure.Haar.Unique
import TauCeti.Analysis.Fourier.Pontryagin.Uniqueness
import TauCeti.MeasureTheory.Function.StronglyMeasurable.InnerRegular
import TauCeti.MeasureTheory.Measure.Regular

/-!
# Convolution Calculus, Spectral Proportionality, and Dual Haar Measure on General LCA Groups

This module constructs the dual Haar measure on `PontryaginDual (Multiplicative G)` for an arbitrary
locally compact Hausdorff abelian (LCA) additive group `G` equipped with a regular Haar measure `m`,
without any second countability or compactness assumption:

1. **Additive $L^1$ Fourier transform, convolution, and star-reflection**:
   `MeasureTheory.addL1FourierTransform`, `MeasureTheory.addConv`, `MeasureTheory.starReflect`,
   `MeasureTheory.addConvCC`, `MeasureTheory.starReflectCC`, and the dense $L^2$ embedding
   `MeasureTheory.ccToLp` (`MeasureTheory.denseRange_ccToLp`).
2. **Spectral proportionality**: via Bochner spectral measures of $L^2$ translates and
   inner-regular Fourier–Stieltjes uniqueness, `MeasureTheory.spectralMeasure_withDensity_eq`
   proves proportionality `‖φ̂‖^2 • σ_g = ‖ĝ‖^2 • σ_φ` across `C_c(G, ℂ)`.
3. **Dual Haar functional and measure**: applying real Riesz–Markov–Kakutani representation to
   `MeasureTheory.dualHaarFunctional` constructs `MeasureTheory.dualHaarMeasure m` on
   `PontryaginDual (Multiplicative G)`, satisfying `MeasureTheory.regular_dualHaarMeasure`,
   `MeasureTheory.isHaarMeasure_dualHaarMeasure`, and the Plancherel norm identity
   `MeasureTheory.norm_addL1FourierTransform_sq_eq`.

## Main declarations

* `MeasureTheory.addL1FourierTransform`, `MeasureTheory.addConv`, `MeasureTheory.starReflect`,
  `MeasureTheory.addConvCC`, `MeasureTheory.starReflectCC`, `MeasureTheory.ccToLp`
* `MeasureTheory.addL1FourierTransform_addConv`, `MeasureTheory.addL1FourierTransform_starReflect`
* `MeasureTheory.spectralMeasure_withDensity_eq`
* `MeasureTheory.dualHaarFunctional`, `MeasureTheory.dualHaarMeasure`
* `MeasureTheory.dualHaarMeasure_withDensity_eq`, `MeasureTheory.memLp_addL1FourierTransform`,
  `MeasureTheory.norm_addL1FourierTransform_sq_eq`
-/

public section

noncomputable section

open ComplexConjugate Filter MeasureTheory PontryaginDual Set Topology
open scoped CompactlySupported ENNReal InnerProductSpace NNReal Pointwise

namespace MeasureTheory

/-! ### 1. Additive $L^1$ Fourier Transform, Convolution, and `C_c(G, ℂ)` -/

section Convolution

/-- The $L^1$ Fourier transform on an additive topological group `G` with measure `m`, evaluated at
`χ : PontryaginDual (Multiplicative G)`: `∫ x, f x * star (χ (.ofAdd x) : ℂ) ∂m`. -/
@[expose]
def addL1FourierTransform {G : Type*} [AddCommGroup G] [TopologicalSpace G] [MeasurableSpace G]
    (m : Measure G) (f : G → ℂ) (χ : PontryaginDual (Multiplicative G)) : ℂ :=
  l1FourierTransform (G := Multiplicative G) m (fun x : Multiplicative G ↦ f x.toAdd) χ

/-- Definitional unfolding of `addL1FourierTransform`. -/
theorem addL1FourierTransform_def {G : Type*} [AddCommGroup G] [TopologicalSpace G]
    [MeasurableSpace G] (m : Measure G) (f : G → ℂ)
    (χ : PontryaginDual (Multiplicative G)) :
    addL1FourierTransform m f χ =
      l1FourierTransform (G := Multiplicative G) m (fun x : Multiplicative G ↦ f x.toAdd) χ :=
  rfl

/-- Evaluation formula for `addL1FourierTransform`. -/
@[simp, grind =]
theorem addL1FourierTransform_apply {G : Type*} [AddCommGroup G] [TopologicalSpace G]
    [MeasurableSpace G] (m : Measure G) (f : G → ℂ)
    (χ : PontryaginDual (Multiplicative G)) :
    addL1FourierTransform m f χ = ∫ x, f x * star (χ (.ofAdd x) : ℂ) ∂m :=
  rfl

/-- `L¹` norm bound for `addL1FourierTransform`. -/
theorem norm_addL1FourierTransform_le {G : Type*} [AddCommGroup G] [TopologicalSpace G]
    [MeasurableSpace G] (m : Measure G) (f : G → ℂ)
    (χ : PontryaginDual (Multiplicative G)) :
    ‖addL1FourierTransform m f χ‖ ≤ ∫ x, ‖f x‖ ∂m :=
  norm_l1FourierTransform_le (G := Multiplicative G) m _ χ

/-- Continuity of `addL1FourierTransform m f` when `m` is regular and `f` is integrable. -/
theorem continuous_addL1FourierTransform {G : Type*} [AddCommGroup G] [TopologicalSpace G]
    [T2Space G] [MeasurableSpace G] [BorelSpace G] {m : Measure G} [m.Regular]
    {f : G → ℂ} (hf : Integrable f m) :
    Continuous (addL1FourierTransform m f) := by
  have : T2Space (Multiplicative G) := ‹T2Space G›
  have : IsFiniteMeasureOnCompacts (m : Measure (Multiplicative G)) := inferInstance
  have : Measure.OuterRegular (α := Multiplicative G) m := ⟨‹m.Regular›.outerRegular⟩
  have : Measure.Regular (α := Multiplicative G) m := ⟨‹m.Regular›.innerRegular⟩
  exact continuous_l1FourierTransform (G := Multiplicative G) hf

/-- Pointwise additive group convolution `(f * g)(x) = ∫ y, f y * g (x - y) ∂m`. -/
@[expose]
def addConv {G : Type*} [Sub G] [MeasurableSpace G] (m : Measure G) (f g : G → ℂ) (x : G) : ℂ :=
  ∫ y, f y * g (x - y) ∂m

/-- Definitional unfolding of `addConv`. -/
theorem addConv_def {G : Type*} [Sub G] [MeasurableSpace G] (m : Measure G) (f g : G → ℂ)
    (x : G) : addConv m f g x = ∫ y, f y * g (x - y) ∂m :=
  rfl

/-- Evaluation formula for `addConv`. -/
@[simp, grind =]
theorem addConv_apply {G : Type*} [Sub G] [MeasurableSpace G] (m : Measure G) (f g : G → ℂ)
    (x : G) : addConv m f g x = ∫ y, f y * g (x - y) ∂m :=
  rfl

/-- Conjugate reflection `(starReflect f)(x) = star (f (-x))`. -/
@[expose]
def starReflect {G : Type*} [Neg G] (f : G → ℂ) (x : G) : ℂ :=
  star (f (-x))

/-- Definitional unfolding of `starReflect`. -/
theorem starReflect_def {G : Type*} [Neg G] (f : G → ℂ) (x : G) :
    starReflect f x = star (f (-x)) :=
  rfl

/-- Evaluation formula for `starReflect`. -/
@[simp, grind =]
theorem starReflect_apply {G : Type*} [Neg G] (f : G → ℂ) (x : G) :
    starReflect f x = star (f (-x)) :=
  rfl

/-- Conjugate reflection as a compactly supported continuous map. -/
@[expose]
def starReflectCC {G : Type*} [AddCommGroup G] [TopologicalSpace G] [ContinuousNeg G]
    (f : C_c(G, ℂ)) : C_c(G, ℂ) where
  toFun := starReflect f
  continuous_toFun := continuous_star.comp (f.continuous.comp continuous_neg)
  hasCompactSupport' :=
    (f.hasCompactSupport.comp_homeomorph (Homeomorph.neg G)).comp_left (star_zero _)

@[simp, grind =]
theorem starReflectCC_apply {G : Type*} [AddCommGroup G] [TopologicalSpace G] [ContinuousNeg G]
    (f : C_c(G, ℂ)) (x : G) : starReflectCC f x = star (f (-x)) :=
  rfl

variable {G : Type*} [AddCommGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G]
  [LocallyCompactSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
  (m : Measure G) [m.IsAddHaarMeasure] [m.Regular]

/-- Convolution of two compactly supported continuous maps `u v : C_c(G, ℂ)`. -/
@[expose]
def addConvCC (u v : C_c(G, ℂ)) : C_c(G, ℂ) where
  toFun := addConv m u v
  continuous_toFun := by
    rw [continuous_iff_continuousAt]
    intro x₀
    obtain ⟨T, _, hT_nhds⟩ := exists_compact_mem_nhds x₀
    have hcontOn : ContinuousOn (addConv m u v) T := by
      refine continuousOn_integral_of_compact_support u.hasCompactSupport
        ((u.continuous.comp continuous_snd).mul
          (v.continuous.comp (continuous_fst.sub continuous_snd))).continuousOn ?_
      intro _ y _ hy; simp [image_eq_zero_of_notMem_tsupport hy]
    exact hcontOn.continuousAt hT_nhds
  hasCompactSupport' := by
    have hK : IsCompact (tsupport u + tsupport v) :=
      IsCompact.add u.hasCompactSupport v.hasCompactSupport
    refine HasCompactSupport.intro' hK hK.isClosed fun x hx ↦
      integral_eq_zero_of_ae (.of_forall fun y ↦ ?_)
    by_cases hy : y ∈ tsupport u
    · have hxy : x - y ∉ tsupport v := fun hm ↦
        hx (Set.mem_add.mpr ⟨y, hy, x - y, hm, add_sub_cancel y x⟩)
      simp [image_eq_zero_of_notMem_tsupport hxy]
    · simp [image_eq_zero_of_notMem_tsupport hy]

omit [m.Regular] in
@[simp, grind =]
theorem addConvCC_apply (u v : C_c(G, ℂ)) (x : G) :
    addConvCC m u v x = addConv m u v x :=
  rfl

omit [IsTopologicalAddGroup G] [LocallyCompactSpace G] [T2Space G] [m.Regular] in
/-- Embedding of `C_c(G, ℂ)` into `Lp ℂ 2 m`. -/
@[expose]
def ccToLp (f : C_c(G, ℂ)) : Lp ℂ 2 m :=
  (f.continuous.memLp_of_hasCompactSupport f.hasCompactSupport).toLp f

omit [IsTopologicalAddGroup G] [LocallyCompactSpace G] [T2Space G] [m.Regular] in
/-- Definitional unfolding of `ccToLp`. -/
theorem ccToLp_def (f : C_c(G, ℂ)) :
    ccToLp m f = (f.continuous.memLp_of_hasCompactSupport f.hasCompactSupport).toLp f :=
  rfl

omit [IsTopologicalAddGroup G] [LocallyCompactSpace G] [T2Space G] [m.Regular] in
/-- Almost-everywhere representative of `ccToLp m f`. -/
theorem coeFn_ccToLp (f : C_c(G, ℂ)) : ⇑(ccToLp m f) =ᵐ[m] ⇑f :=
  (f.continuous.memLp_of_hasCompactSupport f.hasCompactSupport).coeFn_toLp

omit [IsTopologicalAddGroup G] [LocallyCompactSpace G] [T2Space G] [m.Regular] in
/-- `ccToLp` as a `ℂ`-linear map `C_c(G, ℂ) →ₗ[ℂ] Lp ℂ 2 m`. -/
@[expose]
def ccToLpLM : C_c(G, ℂ) →ₗ[ℂ] Lp ℂ 2 m where
  toFun := ccToLp m
  map_add' u v := Lp.ext <| by
    filter_upwards [coeFn_ccToLp m (u + v), Lp.coeFn_add (ccToLp m u) (ccToLp m v),
      coeFn_ccToLp m u, coeFn_ccToLp m v] with x h1 h2 h3 h4
    rw [h1, h2, Pi.add_apply, h3, h4]; rfl
  map_smul' c u := Lp.ext <| by
    filter_upwards [coeFn_ccToLp m (c • u), Lp.coeFn_smul c (ccToLp m u),
      coeFn_ccToLp m u] with x h1 h2 h3
    rw [RingHom.id_apply, h1, h2, Pi.smul_apply, h3]; rfl

omit [IsTopologicalAddGroup G] [LocallyCompactSpace G] [T2Space G] [m.Regular] in
@[simp, grind =]
theorem ccToLpLM_apply (f : C_c(G, ℂ)) : ccToLpLM m f = ccToLp m f :=
  rfl

/-- `C_c(G, ℂ)` maps densely into `Lp ℂ 2 m` for any regular Haar measure `m`. -/
theorem denseRange_ccToLp : DenseRange (ccToLpLM m) := by
  rw [Metric.denseRange_iff]
  intro f ε hε
  have hε0 : ENNReal.ofReal (ε / 2) ≠ 0 := (ENNReal.ofReal_pos.mpr (half_pos hε)).ne'
  have hmem_approx : ∃ g : G → ℂ, eLpNorm (⇑f - g) 2 m ≤ ENNReal.ofReal (ε / 2) ∧
      Continuous g ∧ HasCompactSupport g := by
    apply (Lp.memLp f).induction_dense (by norm_num : (2 : ℝ≥0∞) ≠ ∞)
      (fun g ↦ Continuous g ∧ HasCompactSupport g) _ _ hε0
    · intro c t ht htμ ε' hε'
      rcases exists_Lp_half ℂ m 2 hε' with ⟨δ, δpos, hδ⟩
      obtain ⟨η, ηpos, hη⟩ := exists_eLpNorm_indicator_le (α := G) (μ := m) (p := 2)
        (by norm_num) c δpos.ne'
      have hη_pos' : (0 : ℝ≥0∞) < η := ENNReal.coe_pos.mpr ηpos
      obtain ⟨s, st, s_compact, s_closed, μs⟩ :=
        ht.exists_isCompact_isClosed_sdiff_lt htμ.ne hη_pos'.ne'
      have hsμ : m s ≠ ∞ := ((measure_mono st).trans_lt htμ).ne
      obtain ⟨V, sV, V_open, _, hV⟩ := s_closed.measurableSet.exists_isOpen_sdiff_lt hsμ hη_pos'.ne'
      obtain ⟨φ, hφs, hφV, hφ_supp, hφ_range⟩ :=
        exists_continuous_one_zero_of_isCompact s_compact V_open.isClosed_compl
          (Set.disjoint_compl_right_iff_subset.mpr sV)
      let g : G → ℂ := fun x ↦ (φ x : ℂ) • c
      have hg_cont : Continuous g :=
        (Complex.continuous_ofReal.comp φ.continuous).smul continuous_const
      have hg_supp : HasCompactSupport g :=
        HasCompactSupport.intro' hφ_supp hφ_supp.isClosed fun x hx ↦ by
          simp [g, image_eq_zero_of_notMem_tsupport hx]
      have hI1 : eLpNorm (s.indicator (fun _ ↦ c) - t.indicator (fun _ ↦ c)) 2 m ≤ δ := by
        rw [← eLpNorm_neg, neg_sub, ← indicator_sdiff st]
        exact hη _ μs.le (ht.diff s_closed.measurableSet).nullMeasurableSet
      have hbd : ∀ x, ‖g x - s.indicator (fun _ ↦ c) x‖ ≤
          ‖(V \ s).indicator (fun _ ↦ c) x‖ := by
        intro x
        by_cases hv : x ∈ V
        · rw [← Set.sdiff_union_of_subset sV] at hv
          rcases hv with hvs | hxs
          · simp only [g, hvs.2, Set.indicator_of_notMem, not_false_eq_true, sub_zero, hvs,
              Set.indicator_of_mem, norm_smul, Complex.norm_real, Real.norm_of_nonneg
              (hφ_range x).1]
            exact mul_le_of_le_one_left (norm_nonneg _) (hφ_range x).2
          · simp [g, hφs hxs, hxs]
        · have hxs : x ∉ s := fun h ↦ hv (sV h)
          simp [g, hφV (Set.mem_compl hv), hxs]
      have hI2 : eLpNorm (g - s.indicator (fun _ ↦ c)) 2 m ≤ δ := by
        have hg_mem : MemLp g 2 m := hg_cont.memLp_of_hasCompactSupport hg_supp
        refine (eLpNorm_mono (hg_mem.aestronglyMeasurable.sub
          (aestronglyMeasurable_const.indicator s_closed.measurableSet)) hbd).trans ?_
        exact hη _ hV.le (V_open.measurableSet.diff s_closed.measurableSet).nullMeasurableSet
      refine ⟨g, ?_, hg_cont, hg_supp⟩
      convert (hδ _ _ hI2 hI1).le using 2
      ext x; simp
    · intro f₁ f₂ ⟨hf₁c, hf₁s⟩ ⟨hf₂c, hf₂s⟩
      exact ⟨hf₁c.add hf₂c, hf₁s.add hf₂s⟩
  obtain ⟨g, hg_norm, hg_cont, hg_supp⟩ := hmem_approx
  let gc : C_c(G, ℂ) := ⟨⟨g, hg_cont⟩, hg_supp⟩
  refine ⟨gc, ?_⟩
  rw [dist_eq_norm, ccToLpLM_apply]
  have heq : ‖f - ccToLp m gc‖ₑ = eLpNorm (⇑f - g) 2 m := by
    rw [Lp.eNorm_def]
    refine eLpNorm_congr_ae ?_
    filter_upwards [Lp.coeFn_sub f (ccToLp m gc), coeFn_ccToLp m gc] with x hx1 hx2
    rw [hx1, Pi.sub_apply, hx2]; rfl
  have hle : ‖f - ccToLp m gc‖ ≤ ε / 2 := by
    have h1 := ENNReal.toReal_mono ENNReal.ofReal_ne_top (heq ▸ hg_norm)
    simpa [toReal_eNorm, ENNReal.toReal_ofReal (half_pos hε).le] using h1
  exact hle.trans_lt (half_lt_self hε)

omit [T2Space G] in
/-- Commutativity of additive convolution on an LCA group. -/
theorem addConv_comm (u v : C_c(G, ℂ)) : addConv m u v = addConv m v u := by
  ext x
  rw [addConv_apply, addConv_apply, ← integral_sub_left_eq_self (μ := m) _ x]
  exact integral_congr_ae (.of_forall fun y ↦ by dsimp only; rw [sub_sub_cancel, mul_comm])

omit [T2Space G] in
/-- Fourier transform of conjugate reflection `starReflect v` at `χ` equals
`star (addL1FourierTransform m v χ)`. -/
theorem addL1FourierTransform_starReflect (v : C_c(G, ℂ))
    (χ : PontryaginDual (Multiplicative G)) :
    addL1FourierTransform m (starReflect v) χ = star (addL1FourierTransform m v χ) := by
  rw [addL1FourierTransform_apply, addL1FourierTransform_apply, ← integral_neg_eq_self _ m]
  change ∫ x, star (v (-(-x))) * star (χ (.ofAdd (-x)) : ℂ) ∂m =
    (starRingEnd ℂ) (∫ x, v x * star (χ (.ofAdd x) : ℂ) ∂m)
  rw [← integral_conj]
  exact integral_congr_ae (.of_forall fun x ↦ by
    simp only [neg_neg, ofAdd_neg, map_inv, Circle.coe_inv_eq_conj, RCLike.star_def,
      _root_.map_mul, Complex.conj_conj])

omit [LocallyCompactSpace G] [m.Regular] in
/-- Convolution theorem for `addL1FourierTransform` on `C_c(G, ℂ)`. -/
theorem addL1FourierTransform_addConv (u v : C_c(G, ℂ))
    (χ : PontryaginDual (Multiplicative G)) :
    addL1FourierTransform m (addConv m u v) χ =
      addL1FourierTransform m u χ * addL1FourierTransform m v χ := by
  rw [addL1FourierTransform_apply]
  simp_rw [show ∀ x : G, addConv m u v x * star (χ (.ofAdd x) : ℂ) =
      ∫ y, u y * v (x - y) * star (χ (.ofAdd x) : ℂ) ∂m from
    fun x ↦ by rw [addConv_apply, ← integral_mul_const]]
  have hK : IsCompact ((tsupport u + tsupport v) ×ˢ tsupport u) :=
    (IsCompact.add u.hasCompactSupport v.hasCompactSupport).prod u.hasCompactSupport
  have hF_cont : Continuous (fun p : G × G ↦
      u p.2 * v (p.1 - p.2) * star (χ (.ofAdd p.1) : ℂ)) :=
    ((u.continuous.comp continuous_snd).mul
      (v.continuous.comp (continuous_fst.sub continuous_snd))).mul
      ((continuous_star.comp (continuous_subtype_val.comp
        (χ.continuous.comp continuous_ofAdd))).comp continuous_fst)
  have hF_supp : HasCompactSupport (fun p : G × G ↦
      u p.2 * v (p.1 - p.2) * star (χ (.ofAdd p.1) : ℂ)) := by
    refine HasCompactSupport.intro' hK hK.isClosed fun p hp ↦ ?_
    by_cases hy : p.2 ∈ tsupport u
    · have hxy : p.1 - p.2 ∉ tsupport v := fun hm ↦
        hp ⟨Set.mem_add.mpr ⟨p.2, hy, p.1 - p.2, hm, add_sub_cancel p.2 p.1⟩, hy⟩
      simp [image_eq_zero_of_notMem_tsupport hxy]
    · simp [image_eq_zero_of_notMem_tsupport hy]
  rw [integral_integral_swap_of_hasCompactSupport (f := fun x y ↦
      u y * v (x - y) * star (χ (.ofAdd x) : ℂ)) hF_cont hF_supp]
  have hy_eq : ∀ y : G, (∫ x, u y * v (x - y) * star (χ (.ofAdd x) : ℂ) ∂m) =
      (u y * star (χ (.ofAdd y) : ℂ)) * addL1FourierTransform m v χ := fun y ↦ by
    rw [← integral_add_right_eq_self (fun x ↦ u y * v (x - y) * star (χ (.ofAdd x) : ℂ)) y
      (μ := m), addL1FourierTransform_apply, ← integral_const_mul]
    refine integral_congr_ae (.of_forall fun z ↦ ?_)
    dsimp only
    rw [add_sub_cancel_right, ofAdd_add, _root_.map_mul, Circle.coe_mul, star_mul',
      mul_comm (star (χ (.ofAdd z) : ℂ))]
    ring
  simp_rw [hy_eq, integral_mul_const, addL1FourierTransform_apply]

omit [LocallyCompactSpace G] [T2Space G] [m.Regular] in
/-- Convolution with `starReflect` computes the $L^2$ translate inner product. -/
theorem addConv_starReflect_eq_inner_translateLp (u v : C_c(G, ℂ)) (h : G) :
    addConv m u (starReflect v) h = ⟪m.translateLp 2 (-h) (ccToLp m v), ccToLp m u⟫_ℂ := by
  rw [addConv_apply, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [m.coeFn_translateLp (-h) (ccToLp m v),
    (measurePreserving_add_right m (-h)).quasiMeasurePreserving.ae_eq_comp (coeFn_ccToLp m v),
    coeFn_ccToLp m u] with y hy1 hy2 hy3
  have htr : (m.translateLp 2 (-h) (ccToLp m v)) y = v (y - h) := by
    simpa [Function.comp_apply, sub_eq_add_neg] using hy1.trans hy2
  rw [RCLike.inner_apply, htr, hy3, starReflect_apply, neg_sub, RCLike.star_def, mul_comm]

omit [LocallyCompactSpace G] [T2Space G] [m.Regular] in
/-- Left shift of `v : C_c(G, ℂ)` by `-x` multiplies its Fourier transform by
`star (χ (.ofAdd x))`. -/
theorem addL1FourierTransform_translate_neg (v : C_c(G, ℂ)) (x : G)
    (χ : PontryaginDual (Multiplicative G)) :
    addL1FourierTransform m (fun y ↦ v (y - x)) χ =
      star (χ (.ofAdd x) : ℂ) * addL1FourierTransform m v χ := by
  rw [addL1FourierTransform_apply, addL1FourierTransform_apply,
    ← integral_add_right_eq_self (fun y ↦ v (y - x) * star (χ (.ofAdd y) : ℂ)) x (μ := m),
    ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun z ↦ ?_)
  dsimp only
  rw [add_sub_cancel_right, ofAdd_add, _root_.map_mul, Circle.coe_mul, star_mul']
  ring

end Convolution

/-! ### 2. Spectral Proportionality and Construction of the Dual Haar Measure -/

section DualHaar

private lemma aestronglyMeasurable_prod_of_continuous {X Y : Type*}
    [TopologicalSpace X] [RegularSpace X] [LocallyCompactSpace X] [MeasurableSpace X]
    [BorelSpace X] [TopologicalSpace Y] [RegularSpace Y] [LocallyCompactSpace Y]
    [MeasurableSpace Y] [BorelSpace Y] {μ : Measure X} {ν : Measure Y} [IsFiniteMeasure μ]
    [μ.InnerRegular] [IsFiniteMeasure ν] [ν.InnerRegular] {F : X × Y → ℂ} (hF : Continuous F) :
    AEStronglyMeasurable F (μ.prod ν) := by
  choose K₀ _ hK₀ _ hK₀_lt using fun n : ℕ ↦
    MeasurableSet.univ.exists_isCompact_isClosed_sdiff_lt (μ := μ)
      (measure_ne_top μ Set.univ) (ε := (n + 1 : ℝ≥0∞)⁻¹) (by simp)
  choose L₀ _ hL₀ _ hL₀_lt using fun n : ℕ ↦
    MeasurableSet.univ.exists_isCompact_isClosed_sdiff_lt (μ := ν)
      (measure_ne_top ν Set.univ) (ε := (n + 1 : ℝ≥0∞)⁻¹) (by simp)
  let K : ℕ → Set X := fun n ↦ ⋃ i ≤ n, K₀ i
  let L : ℕ → Set Y := fun n ↦ ⋃ i ≤ n, L₀ i
  choose χ hχ1 _ hχs _ using fun n : ℕ ↦ exists_continuous_one_zero_of_isCompact
    (((Set.finite_le_nat n).isCompact_biUnion fun i _ ↦ hK₀ i).prod
      ((Set.finite_le_nat n).isCompact_biUnion fun i _ ↦ hL₀ i)) isClosed_empty (disjoint_empty _)
  have hsm : ∀ n, AEStronglyMeasurable (fun p : X × Y ↦ (χ n p : ℂ) * F p) (μ.prod ν) := fun n ↦
    (((hχs n).comp_left Complex.ofReal_zero).mul_right.stronglyMeasurable_of_prod
      ((Complex.continuous_ofReal.comp (χ n).continuous).mul hF)).aestronglyMeasurable
  have htend : Tendsto (fun n : ℕ ↦
      ((n + 1 : ℕ) : ℝ≥0∞)⁻¹ * ν Set.univ + μ Set.univ * ((n + 1 : ℕ) : ℝ≥0∞)⁻¹)
      atTop (𝓝 0) := by
    have h0 := ENNReal.tendsto_inv_nat_nhds_zero.comp (tendsto_add_atTop_nat 1)
    simpa using (ENNReal.Tendsto.mul_const h0 (Or.inr (measure_ne_top ν Set.univ))).add
      (ENNReal.Tendsto.const_mul h0 (Or.inr (measure_ne_top μ Set.univ)))
  have hSc : (μ.prod ν) (⋃ n, K n ×ˢ L n)ᶜ = 0 := by
    refine nonpos_iff_eq_zero.mp (ge_of_tendsto' htend fun n ↦ ?_)
    have hsub : (⋃ n, K n ×ˢ L n)ᶜ ⊆
        (Set.univ \ K₀ n) ×ˢ Set.univ ∪ Set.univ ×ˢ (Set.univ \ L₀ n) := by
      intro p hp
      simp only [Set.mem_compl_iff, Set.mem_iUnion, not_exists, Set.mem_prod, not_and_or] at hp
      rcases hp n with hx | hy
      · exact Or.inl ⟨⟨trivial, fun h ↦ hx (Set.mem_iUnion₂.mpr ⟨n, le_rfl, h⟩)⟩, trivial⟩
      · exact Or.inr ⟨trivial, ⟨trivial, fun h ↦ hy (Set.mem_iUnion₂.mpr ⟨n, le_rfl, h⟩)⟩⟩
    calc (μ.prod ν) (⋃ n, K n ×ˢ L n)ᶜ
        ≤ (μ.prod ν) ((Set.univ \ K₀ n) ×ˢ Set.univ) +
            (μ.prod ν) (Set.univ ×ˢ (Set.univ \ L₀ n)) :=
          (measure_mono hsub).trans (measure_union_le _ _)
      _ = μ (Set.univ \ K₀ n) * ν Set.univ + μ Set.univ * ν (Set.univ \ L₀ n) := by
          rw [Measure.prod_prod, Measure.prod_prod]
      _ ≤ ((n + 1 : ℕ) : ℝ≥0∞)⁻¹ * ν Set.univ + μ Set.univ * ((n + 1 : ℕ) : ℝ≥0∞)⁻¹ := by
          gcongr
          · simpa [Nat.cast_add, Nat.cast_one] using (hK₀_lt n).le
          · simpa [Nat.cast_add, Nat.cast_one] using (hL₀_lt n).le
  have hmemS : ∀ᵐ p ∂(μ.prod ν), p ∈ ⋃ n, K n ×ˢ L n :=
    ae_iff.mpr (by simpa [Set.compl_def] using hSc)
  refine aestronglyMeasurable_of_tendsto_ae atTop hsm (hmemS.mono fun p hp ↦ ?_)
  rcases Set.mem_iUnion.mp hp with ⟨N, hNx, hNy⟩
  refine tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨N, fun k hk ↦ ?_⟩)
  have h1 : χ k p = 1 := hχ1 k ⟨let ⟨i, hi, hxi⟩ := Set.mem_iUnion₂.mp hNx;
      Set.mem_iUnion₂.mpr ⟨i, hi.trans hk, hxi⟩,
    let ⟨i, hi, hyi⟩ := Set.mem_iUnion₂.mp hNy; Set.mem_iUnion₂.mpr ⟨i, hi.trans hk, hyi⟩⟩
  simp [h1]

variable {G : Type*} [AddCommGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G]
  [LocallyCompactSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
  (m : Measure G) [m.IsAddHaarMeasure] [m.Regular]
  [MeasurableSpace (PontryaginDual (Multiplicative G))]
  [BorelSpace (PontryaginDual (Multiplicative G))]

private lemma inner_translateLp_addConvCC (φ g : C_c(G, ℂ))
    (σ : FiniteMeasure (PontryaginDual (Multiplicative G))) [σ.toMeasure.InnerRegular]
    (hσ : ∀ h : G, ∫ χ, (χ (.ofAdd h) : ℂ) ∂σ.toMeasure =
      ⟪m.translateLp 2 (-h) (ccToLp m g), ccToLp m g⟫_ℂ)
    (h : G) :
    ⟪m.translateLp 2 (-h) (ccToLp m (addConvCC m φ g)), ccToLp m (addConvCC m φ g)⟫_ℂ =
      ∫ χ, (χ (.ofAdd h) : ℂ) * ((‖addL1FourierTransform m φ χ‖ ^ 2 : ℝ) : ℂ) ∂σ.toMeasure := by
  let F := addConvCC m φ g
  rw [(addConv_starReflect_eq_inner_translateLp m F F h).symm, addConv_apply]
  simp_rw [show ∀ x : G, F x * starReflect F (h - x) =
      ∫ z, F x * star (φ z) * star (g (x - h - z)) ∂m from fun x ↦ by
    have hstar : starReflect F (h - x) = ∫ z, star (φ z) * star (g (x - h - z)) ∂m := by
      rw [starReflect_apply, neg_sub]
      change (starRingEnd ℂ) (∫ z, φ z * g (x - h - z) ∂m) = _
      rw [← integral_conj]
      exact integral_congr_ae (.of_forall fun z ↦ by simp [_root_.map_mul])
    rw [hstar, ← integral_const_mul]
    exact integral_congr_ae (.of_forall fun z ↦ by ring)]
  have hK1 : IsCompact (tsupport F ×ˢ tsupport φ) := F.hasCompactSupport.prod φ.hasCompactSupport
  rw [integral_integral_swap_of_hasCompactSupport
    (f := fun x z ↦ F x * star (φ z) * star (g (x - h - z))) (by fun_prop)
    (HasCompactSupport.intro' hK1 hK1.isClosed fun p hp ↦ by
      dsimp only [Function.uncurry]
      by_cases hx : p.1 ∈ tsupport F
      · simp [image_eq_zero_of_notMem_tsupport (fun hm ↦ hp ⟨hx, hm⟩)]
      · simp [image_eq_zero_of_notMem_tsupport hx])]
  have hz_step : ∀ z : G, (∫ x, F x * star (φ z) * star (g (x - h - z)) ∂m) =
      ∫ y, φ y * star (φ z) * (∫ χ, (χ (.ofAdd (h + z - y)) : ℂ) ∂σ.toMeasure) ∂m := by
    intro z
    simp_rw [show ∀ x : G, F x * star (φ z) * star (g (x - h - z)) =
        ∫ y, φ y * g (x - y) * (star (φ z) * star (g (x - h - z))) ∂m from fun x ↦ by
      change (∫ y, φ y * g (x - y) ∂m) * star (φ z) * star (g (x - h - z)) = _
      rw [← integral_mul_const, ← integral_mul_const]
      exact integral_congr_ae (.of_forall fun y ↦ by ring)]
    have hK2 : IsCompact ((tsupport φ + tsupport g) ×ˢ tsupport φ) :=
      (IsCompact.add φ.hasCompactSupport g.hasCompactSupport).prod φ.hasCompactSupport
    rw [integral_integral_swap_of_hasCompactSupport
      (f := fun x y ↦ φ y * g (x - y) * (star (φ z) * star (g (x - h - z)))) (by fun_prop)
      (HasCompactSupport.intro' hK2 hK2.isClosed fun p hp ↦ by
        dsimp only [Function.uncurry]
        by_cases hy : p.2 ∈ tsupport φ
        · have hxy : p.1 - p.2 ∉ tsupport g := fun hm ↦
            hp ⟨Set.mem_add.mpr ⟨p.2, hy, p.1 - p.2, hm, add_sub_cancel p.2 p.1⟩, hy⟩
          simp [image_eq_zero_of_notMem_tsupport hxy]
        · simp [image_eq_zero_of_notMem_tsupport hy])]
    refine integral_congr_ae (.of_forall fun y ↦ ?_)
    dsimp only
    rw [← integral_add_right_eq_self
      (fun x ↦ φ y * g (x - y) * (star (φ z) * star (g (x - h - z)))) y (μ := m)]
    have hpull : (∫ w, φ y * g ((w + y) - y) * (star (φ z) * star (g ((w + y) - h - z))) ∂m) =
        φ y * star (φ z) * ∫ w, g w * star (g (w - (h + z - y))) ∂m := by
      simp_rw [show ∀ w : G, φ y * g ((w + y) - y) * (star (φ z) * star (g ((w + y) - h - z))) =
          (φ y * star (φ z)) * (g w * star (g (w - (h + z - y)))) from fun w ↦ by
        rw [add_sub_cancel_right, show (w + y) - h - z = w - (h + z - y) by abel]; ring,
        integral_const_mul]
    rw [hpull, hσ (h + z - y), ← addConv_starReflect_eq_inner_translateLp m g g (h + z - y),
      addConv_apply]
    congr 2; ext w; rw [starReflect_apply, neg_sub]
  simp_rw [hz_step]
  let K : Set G := tsupport φ
  have hK_comp : IsCompact K := φ.hasCompactSupport
  have : IsFiniteMeasure (m.restrict K) := ⟨by simpa using hK_comp.measure_lt_top⟩
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := K) (fun z hz ↦ by
    have hz' : z ∉ tsupport φ := hz; simp [image_eq_zero_of_notMem_tsupport hz'])]
  simp_rw [show ∀ z : G, (∫ y, φ y * star (φ z) *
      (∫ χ, (χ (.ofAdd (h + z - y)) : ℂ) ∂σ.toMeasure) ∂m) =
      ∫ y in K, φ y * star (φ z) *
        (∫ χ, (χ (.ofAdd (h + z - y)) : ℂ) ∂σ.toMeasure) ∂m from fun z ↦
    (setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy ↦ by
      have hy' : y ∉ tsupport φ := hy; simp [image_eq_zero_of_notMem_tsupport hy']).symm]
  obtain ⟨Cφ, hCφ⟩ := φ.continuous.bounded_above_of_compact_support φ.hasCompactSupport
  have hy_swap : ∀ z : G, (∫ y in K, φ y * star (φ z) *
      (∫ χ, (χ (.ofAdd (h + z - y)) : ℂ) ∂σ.toMeasure) ∂m) =
      ∫ χ, (χ (.ofAdd (h + z)) : ℂ) * star (φ z) *
        addL1FourierTransform m φ χ ∂σ.toMeasure := fun z ↦ by
    simp_rw [show ∀ y : G, φ y * star (φ z) * (∫ χ, (χ (.ofAdd (h + z - y)) : ℂ) ∂σ.toMeasure) =
      ∫ χ, φ y * star (φ z) * (χ (.ofAdd (h + z - y)) : ℂ) ∂σ.toMeasure from
        fun y ↦ (integral_const_mul _ _).symm]
    have hcont : Continuous (fun p : G × PontryaginDual (Multiplicative G) ↦
        φ p.1 * star (φ z) * (p.2 (.ofAdd (h + z - p.1)) : ℂ)) :=
      ((φ.continuous.comp continuous_fst).mul continuous_const).mul
        ((continuous_subtype_val.comp
          ((continuous_eval (F := Multiplicative G →ₜ* Circle)).comp continuous_swap)).comp
          ((continuous_ofAdd.comp (continuous_const.sub continuous_fst)).prodMk continuous_snd))
    rw [integral_integral_swap (Integrable.of_bound
      (aestronglyMeasurable_prod_of_continuous hcont) (Cφ * ‖φ z‖) (.of_forall fun p ↦ by
        dsimp only [Function.uncurry]
        rw [norm_mul, norm_mul, norm_star, Circle.norm_coe, mul_one]
        exact mul_le_mul_of_nonneg_right (hCφ p.1) (norm_nonneg _)))]
    refine integral_congr_ae (.of_forall fun χ ↦ ?_)
    dsimp only
    have h_eq : ∀ y : G, φ y * star (φ z) * (χ (.ofAdd (h + z - y)) : ℂ) =
        ((χ (.ofAdd (h + z)) : ℂ) * star (φ z)) * (φ y * star (χ (.ofAdd y) : ℂ)) := fun y ↦ by
      rw [ofAdd_sub, div_eq_mul_inv, _root_.map_mul, map_inv, Circle.coe_mul,
        Circle.coe_inv_eq_conj, RCLike.star_def]; ring
    simp_rw [h_eq, integral_const_mul, addL1FourierTransform_apply]
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy ↦ by
      have hy' : y ∉ tsupport φ := hy; simp [image_eq_zero_of_notMem_tsupport hy']]
  simp_rw [hy_swap]
  have hcont2 : Continuous (fun p : G × PontryaginDual (Multiplicative G) ↦
      (p.2 (.ofAdd (h + p.1)) : ℂ) * star (φ p.1) * addL1FourierTransform m φ p.2) :=
    (((continuous_subtype_val.comp
        ((continuous_eval (F := Multiplicative G →ₜ* Circle)).comp continuous_swap)).comp
        ((continuous_ofAdd.comp (continuous_const.add continuous_fst)).prodMk continuous_snd)).mul
        (continuous_star.comp (φ.continuous.comp continuous_fst))).mul
        ((continuous_addL1FourierTransform (φ.continuous.integrable_of_hasCompactSupport
          φ.hasCompactSupport)).comp continuous_snd)
  rw [integral_integral_swap (Integrable.of_bound
    (aestronglyMeasurable_prod_of_continuous hcont2) (Cφ * ∫ y, ‖φ y‖ ∂m)
    (.of_forall fun p ↦ by
      dsimp only [Function.uncurry]
      rw [norm_mul, norm_mul, Circle.norm_coe, one_mul, norm_star]
      exact mul_le_mul (hCφ p.1) (norm_addL1FourierTransform_le m φ p.2) (norm_nonneg _)
        (le_trans (norm_nonneg _) (hCφ p.1))))]
  refine integral_congr_ae (.of_forall fun χ ↦ ?_)
  dsimp only
  simp_rw [show ∀ z : G, (χ (.ofAdd (h + z)) : ℂ) * star (φ z) * addL1FourierTransform m φ χ =
      ((χ (.ofAdd h) : ℂ) * addL1FourierTransform m φ χ) * (star (φ z) * (χ (.ofAdd z) : ℂ)) from
    fun z ↦ by rw [ofAdd_add, _root_.map_mul, Circle.coe_mul]; ring, integral_const_mul]
  have hz_conj : (∫ z in K, star (φ z) * (χ (.ofAdd z) : ℂ) ∂m) =
      star (addL1FourierTransform m φ χ) := by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz ↦ by
      have hz' : z ∉ tsupport φ := hz; simp [image_eq_zero_of_notMem_tsupport hz'],
      addL1FourierTransform_apply]
    simp_rw [RCLike.star_def, ← integral_conj]
    exact integral_congr_ae (.of_forall fun z ↦ by simp [_root_.map_mul])
  rw [hz_conj, mul_assoc, RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]

omit [IsTopologicalAddGroup G] [LocallyCompactSpace G] in
private lemma integral_withDensity_normSq {f : C_c(G, ℂ)}
    (σ : FiniteMeasure (PontryaginDual (Multiplicative G)))
    (q : PontryaginDual (Multiplicative G) → ℝ) :
    ∫ χ, q χ ∂(σ.toMeasure.withDensity
      (fun χ ↦ ENNReal.ofReal (‖addL1FourierTransform m f χ‖ ^ 2))) =
      ∫ χ, q χ * ‖addL1FourierTransform m f χ‖ ^ 2 ∂σ.toMeasure := by
  have hf_cont : Continuous (fun χ ↦ ENNReal.ofReal (‖addL1FourierTransform m f χ‖ ^ 2)) :=
    ENNReal.continuous_ofReal.comp ((continuous_addL1FourierTransform
      (f.continuous.integrable_of_hasCompactSupport f.hasCompactSupport)).norm.pow 2)
  rw [integral_withDensity_eq_integral_toReal_smul hf_cont.measurable
    (.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (.of_forall fun χ ↦ ?_)
  dsimp only
  rw [ENNReal.toReal_ofReal (sq_nonneg _), smul_eq_mul, mul_comm]

/-- **Spectral proportionality**: for any `φ, g : C_c(G, ℂ)` and spectral measures `σ_φ, σ_g`,
`‖φ̂‖^2 • σ_g = ‖ĝ‖^2 • σ_φ`. -/
theorem spectralMeasure_withDensity_eq (φ g : C_c(G, ℂ))
    (σ_φ σ_g : FiniteMeasure (PontryaginDual (Multiplicative G)))
    [σ_φ.toMeasure.InnerRegular] [σ_g.toMeasure.InnerRegular]
    (hσ_φ : ∀ h : G, ∫ χ, (χ (.ofAdd h) : ℂ) ∂σ_φ.toMeasure =
      ⟪m.translateLp 2 (-h) (ccToLp m φ), ccToLp m φ⟫_ℂ)
    (hσ_g : ∀ h : G, ∫ χ, (χ (.ofAdd h) : ℂ) ∂σ_g.toMeasure =
      ⟪m.translateLp 2 (-h) (ccToLp m g), ccToLp m g⟫_ℂ) :
    σ_g.toMeasure.withDensity (fun χ ↦ ENNReal.ofReal (‖addL1FourierTransform m φ χ‖ ^ 2)) =
      σ_φ.toMeasure.withDensity (fun χ ↦ ENNReal.ofReal (‖addL1FourierTransform m g χ‖ ^ 2)) := by
  have mkFin : ∀ (f : C_c(G, ℂ)) (σ : FiniteMeasure (PontryaginDual (Multiplicative G))),
      IsFiniteMeasure (σ.toMeasure.withDensity
        (fun χ ↦ ENNReal.ofReal (‖addL1FourierTransform m f χ‖ ^ 2))) := fun f σ ↦ ⟨by
    rw [withDensity_apply _ MeasurableSet.univ]
    calc ∫⁻ χ in Set.univ, ENNReal.ofReal (‖addL1FourierTransform m f χ‖ ^ 2) ∂σ.toMeasure
        ≤ ∫⁻ _ in Set.univ, ENNReal.ofReal ((∫ x, ‖f x‖ ∂m) ^ 2) ∂σ.toMeasure :=
          lintegral_mono fun χ ↦ ENNReal.ofReal_le_ofReal
            (pow_le_pow_left₀ (norm_nonneg _) (norm_addL1FourierTransform_le m f χ) 2)
      _ = ENNReal.ofReal ((∫ x, ‖f x‖ ∂m) ^ 2) * σ.toMeasure Set.univ := by simp
      _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)⟩
  have hfin1 := mkFin φ σ_g; have hfin2 := mkFin g σ_φ
  have hreg1 : (σ_g.toMeasure.withDensity
      (fun χ ↦ ENNReal.ofReal (‖addL1FourierTransform m φ χ‖ ^ 2))).InnerRegular :=
    (withDensity_absolutelyContinuous _ _).innerRegular
  have hreg2 : (σ_φ.toMeasure.withDensity
      (fun χ ↦ ENNReal.ofReal (‖addL1FourierTransform m g χ‖ ^ 2))).InnerRegular :=
    (withDensity_absolutelyContinuous _ _).innerRegular
  let P : FiniteMeasure (PontryaginDual (Multiplicative G)) :=
    ⟨σ_g.toMeasure.withDensity (fun χ ↦ ENNReal.ofReal (‖addL1FourierTransform m φ χ‖ ^ 2)), hfin1⟩
  let Q : FiniteMeasure (PontryaginDual (Multiplicative G)) :=
    ⟨σ_φ.toMeasure.withDensity (fun χ ↦ ENNReal.ofReal (‖addL1FourierTransform m g χ‖ ^ 2)), hfin2⟩
  have hP_eq : P.pontryaginMeasureTransform = Q.pontryaginMeasureTransform := by
    ext h
    have hdens : ∀ (f : C_c(G, ℂ)) (σ : FiniteMeasure (PontryaginDual (Multiplicative G))),
        ∫ χ, (χ (.ofAdd h) : ℂ) ∂(σ.toMeasure.withDensity
          (fun χ ↦ ENNReal.ofReal (‖addL1FourierTransform m f χ‖ ^ 2))) =
        ∫ χ, (χ (.ofAdd h) : ℂ) * ((‖addL1FourierTransform m f χ‖ ^ 2 : ℝ) : ℂ) ∂σ.toMeasure := by
      intro f σ
      have hf_cont : Continuous (fun χ ↦ ENNReal.ofReal (‖addL1FourierTransform m f χ‖ ^ 2)) :=
        ENNReal.continuous_ofReal.comp ((continuous_addL1FourierTransform
          (f.continuous.integrable_of_hasCompactSupport f.hasCompactSupport)).norm.pow 2)
      rw [integral_withDensity_eq_integral_toReal_smul hf_cont.measurable
        (.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
      refine integral_congr_ae (.of_forall fun χ ↦ ?_)
      dsimp only; rw [ENNReal.toReal_ofReal (sq_nonneg _), Complex.real_smul, mul_comm]
    rw [FiniteMeasure.pontryaginMeasureTransform_apply,
      FiniteMeasure.pontryaginMeasureTransform_apply]
    change ∫ χ, (χ (.ofAdd h) : ℂ) ∂(σ_g.toMeasure.withDensity _) =
      ∫ χ, (χ (.ofAdd h) : ℂ) ∂(σ_φ.toMeasure.withDensity _)
    rw [hdens φ σ_g, hdens g σ_φ,
      ← inner_translateLp_addConvCC m φ g σ_g hσ_g h,
      ← inner_translateLp_addConvCC m g φ σ_φ hσ_φ h]
    have hcomm : ccToLp m (addConvCC m φ g) = ccToLp m (addConvCC m g φ) := Lp.ext <| by
      filter_upwards [coeFn_ccToLp m (addConvCC m φ g), coeFn_ccToLp m (addConvCC m g φ)]
        with x hx1 hx2
      rw [hx1, hx2, addConvCC_apply, addConvCC_apply, addConv_comm]
    rw [hcomm]
  exact congrArg FiniteMeasure.toMeasure
    (FiniteMeasure.pontryaginMeasureTransform_injOn_innerRegular hreg1 hreg2 hP_eq)

omit [IsTopologicalAddGroup G] [m.Regular]
  [MeasurableSpace (PontryaginDual (Multiplicative G))]
  [BorelSpace (PontryaginDual (Multiplicative G))] in
/-- For every character `χ₀`, there is `g : C_c(G, ℂ)` with
`addL1FourierTransform m g χ₀ ≠ 0`. -/
theorem exists_cc_addL1FourierTransform_ne_zero (χ₀ : PontryaginDual (Multiplicative G)) :
    ∃ g : C_c(G, ℂ), addL1FourierTransform m g χ₀ ≠ 0 := by
  obtain ⟨u, hu0, _, hu_supp, hu_range⟩ :=
    exists_continuous_one_zero_of_isCompact (isCompact_singleton (x := (0 : G)))
      isClosed_empty (disjoint_empty _)
  let gfun : G → ℂ := fun x ↦ (u x : ℂ) * (χ₀ (.ofAdd x) : ℂ)
  have hg_cont : Continuous gfun :=
    (Complex.continuous_ofReal.comp u.continuous).mul
      (continuous_subtype_val.comp (χ₀.continuous.comp continuous_ofAdd))
  have hg_supp : HasCompactSupport gfun :=
    HasCompactSupport.intro' hu_supp hu_supp.isClosed fun x hx ↦ by
      simp [gfun, image_eq_zero_of_notMem_tsupport hx]
  refine ⟨⟨⟨gfun, hg_cont⟩, hg_supp⟩, ?_⟩
  have hval : addL1FourierTransform m (⟨⟨gfun, hg_cont⟩, hg_supp⟩ : C_c(G, ℂ)) χ₀ =
      ∫ x, (u x : ℂ) ∂m := by
    rw [addL1FourierTransform_apply]
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    change (u x : ℂ) * (χ₀ (.ofAdd x) : ℂ) * star (χ₀ (.ofAdd x) : ℂ) = (u x : ℂ)
    have hu1 : (χ₀ (.ofAdd x) : ℂ) * star (χ₀ (.ofAdd x) : ℂ) = 1 := by
      rw [RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Circle.norm_coe]; norm_num
    rw [mul_assoc, hu1, mul_one]
  have hpos : 0 < ∫ x, u x ∂m :=
    u.continuous.integral_pos_of_hasCompactSupport_nonneg_ne_zero hu_supp
      (fun x ↦ (hu_range x).1) (x := 0) (by simp [hu0 (Set.mem_singleton 0)])
  have hreal : (∫ x, (u x : ℂ) ∂m) = ((∫ x, u x ∂m : ℝ) : ℂ) :=
    Complex.ofRealCLM.integral_comp_comm (u.continuous.integrable_of_hasCompactSupport hu_supp)
  rw [hval, hreal]; exact Complex.ofReal_ne_zero.mpr hpos.ne'

omit [IsTopologicalAddGroup G] [MeasurableSpace (PontryaginDual (Multiplicative G))]
  [BorelSpace (PontryaginDual (Multiplicative G))] in
/-- Any compact subset of `PontryaginDual (Multiplicative G)` is covered by finitely many
`addL1FourierTransform` nonvanishing loci. -/
theorem exists_fin_cc_sum_norm_sq_pos {K : Set (PontryaginDual (Multiplicative G))}
    (hK : IsCompact K) :
    ∃ (n : ℕ) (g : Fin n → C_c(G, ℂ)),
      ∀ χ ∈ K, 0 < ∑ i, ‖addL1FourierTransform m (g i) χ‖ ^ 2 := by
  classical
  choose g₀ hg₀ using exists_cc_addL1FourierTransform_ne_zero m
  let U : PontryaginDual (Multiplicative G) → Set (PontryaginDual (Multiplicative G)) :=
    fun γ ↦ {χ | addL1FourierTransform m (g₀ γ) χ ≠ 0}
  have hU_open : ∀ γ, IsOpen (U γ) := fun γ ↦
    isClosed_singleton.isOpen_compl.preimage (continuous_addL1FourierTransform
      ((g₀ γ).continuous.integrable_of_hasCompactSupport (g₀ γ).hasCompactSupport))
  obtain ⟨t, ht⟩ := hK.elim_finite_subcover U hU_open (fun χ _ ↦ Set.mem_iUnion.mpr ⟨χ, hg₀ χ⟩)
  let e := t.equivFin
  refine ⟨t.card, fun i ↦ g₀ (e.symm i).1, fun χ hχ ↦ ?_⟩
  obtain ⟨γ, hγt, hγU⟩ := Set.mem_iUnion₂.mp (ht hχ)
  refine Finset.sum_pos' (fun _ _ ↦ sq_nonneg _) ⟨e ⟨γ, hγt⟩, Finset.mem_univ _, ?_⟩
  simpa [e.symm_apply_apply] using sq_pos_of_pos (norm_pos_iff.mpr hγU)

private def divQuot (F : C_c(PontryaginDual (Multiplicative G), ℝ))
    (ψ : PontryaginDual (Multiplicative G) → ℝ) (hψ : Continuous ψ)
    (hpos : ∀ χ ∈ tsupport F, 0 < ψ χ) : C_c(PontryaginDual (Multiplicative G), ℝ) where
  toFun χ := F χ / ψ χ
  continuous_toFun := by
    rw [continuous_iff_continuousAt]
    intro χ₀
    by_cases hmem : χ₀ ∈ tsupport F
    · exact F.continuous.continuousAt.div hψ.continuousAt (hpos χ₀ hmem).ne'
    · exact (continuousAt_const (y := (0 : ℝ))).congr
        (Eventually.mono ((isClosed_tsupport F).isOpen_compl.mem_nhds hmem) fun χ hχ ↦ by
          simp [image_eq_zero_of_notMem_tsupport hχ])
  hasCompactSupport' := F.hasCompactSupport.mono fun χ hχ h0 ↦ hχ (by simp [h0])

private lemma spectralIntegral_eq_of_cover
    (F : C_c(PontryaginDual (Multiplicative G), ℝ))
    {n₁ n₂ : ℕ} (g₁ : Fin n₁ → C_c(G, ℂ)) (g₂ : Fin n₂ → C_c(G, ℂ))
    (h₁ : ∀ χ ∈ tsupport F, 0 < ∑ i, ‖addL1FourierTransform m (g₁ i) χ‖ ^ 2)
    (h₂ : ∀ χ ∈ tsupport F, 0 < ∑ j, ‖addL1FourierTransform m (g₂ j) χ‖ ^ 2)
    (σ₁ : Fin n₁ → FiniteMeasure (PontryaginDual (Multiplicative G)))
    (σ₂ : Fin n₂ → FiniteMeasure (PontryaginDual (Multiplicative G)))
    [∀ i, (σ₁ i).toMeasure.InnerRegular] [∀ j, (σ₂ j).toMeasure.InnerRegular]
    (hσ₁ : ∀ i h, ∫ χ, (χ (.ofAdd h) : ℂ) ∂(σ₁ i).toMeasure =
      ⟪m.translateLp 2 (-h) (ccToLp m (g₁ i)), ccToLp m (g₁ i)⟫_ℂ)
    (hσ₂ : ∀ j h, ∫ χ, (χ (.ofAdd h) : ℂ) ∂(σ₂ j).toMeasure =
      ⟪m.translateLp 2 (-h) (ccToLp m (g₂ j)), ccToLp m (g₂ j)⟫_ℂ) :
    (∑ i, ∫ χ, F χ / (∑ k, ‖addL1FourierTransform m (g₁ k) χ‖ ^ 2) ∂(σ₁ i).toMeasure) =
      ∑ j, ∫ χ, F χ / (∑ k, ‖addL1FourierTransform m (g₂ k) χ‖ ^ 2) ∂(σ₂ j).toMeasure := by
  let ψ₁ : PontryaginDual (Multiplicative G) → ℝ :=
    fun χ ↦ ∑ k, ‖addL1FourierTransform m (g₁ k) χ‖ ^ 2
  let ψ₂ : PontryaginDual (Multiplicative G) → ℝ :=
    fun χ ↦ ∑ k, ‖addL1FourierTransform m (g₂ k) χ‖ ^ 2
  have hcont₁ : Continuous ψ₁ := continuous_finsetSum _ fun k _ ↦
    (continuous_addL1FourierTransform
      ((g₁ k).continuous.integrable_of_hasCompactSupport (g₁ k).hasCompactSupport)).norm.pow 2
  have hcont₂ : Continuous ψ₂ := continuous_finsetSum _ fun k _ ↦
    (continuous_addL1FourierTransform
      ((g₂ k).continuous.integrable_of_hasCompactSupport (g₂ k).hasCompactSupport)).norm.pow 2
  let q := divQuot F (fun χ ↦ ψ₁ χ * ψ₂ χ) (hcont₁.mul hcont₂)
    fun χ hχ ↦ mul_pos (h₁ χ hχ) (h₂ χ hχ)
  have hint : ∀ (σ : FiniteMeasure (PontryaginDual (Multiplicative G))) (f : C_c(G, ℂ)),
      Integrable (fun χ ↦ q χ * ‖addL1FourierTransform m f χ‖ ^ 2) σ.toMeasure := fun σ f ↦
    (q.continuous.mul ((continuous_addL1FourierTransform
      (f.continuous.integrable_of_hasCompactSupport f.hasCompactSupport)).norm.pow
        2)).integrable_of_hasCompactSupport q.hasCompactSupport.mul_right
  have hsumL : (∑ i, ∫ χ, F χ / ψ₁ χ ∂(σ₁ i).toMeasure) =
      ∑ i, ∑ j, ∫ χ, q χ * ‖addL1FourierTransform m (g₂ j) χ‖ ^ 2 ∂(σ₁ i).toMeasure := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← integral_finsetSum _ fun j _ ↦ hint (σ₁ i) (g₂ j)]
    refine integral_congr_ae (.of_forall fun χ ↦ ?_)
    dsimp only; rw [← Finset.mul_sum]
    change F χ / ψ₁ χ = (F χ / (ψ₁ χ * ψ₂ χ)) * ψ₂ χ
    by_cases hmem : χ ∈ tsupport F
    · rw [div_mul_eq_mul_div, mul_div_mul_right _ _ (h₂ χ hmem).ne']
    · simp [image_eq_zero_of_notMem_tsupport hmem]
  have hsumR : (∑ j, ∫ χ, F χ / ψ₂ χ ∂(σ₂ j).toMeasure) =
      ∑ j, ∑ i, ∫ χ, q χ * ‖addL1FourierTransform m (g₁ i) χ‖ ^ 2 ∂(σ₂ j).toMeasure := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← integral_finsetSum _ fun i _ ↦ hint (σ₂ j) (g₁ i)]
    refine integral_congr_ae (.of_forall fun χ ↦ ?_)
    dsimp only; rw [← Finset.mul_sum]
    change F χ / ψ₂ χ = (F χ / (ψ₁ χ * ψ₂ χ)) * ψ₁ χ
    by_cases hmem : χ ∈ tsupport F
    · rw [mul_comm (ψ₁ χ), div_mul_eq_mul_div, mul_div_mul_right _ _ (h₁ χ hmem).ne']
    · simp [image_eq_zero_of_notMem_tsupport hmem]
  rw [hsumL, hsumR, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← integral_withDensity_normSq m (σ₁ i) q, ← integral_withDensity_normSq m (σ₂ j) q,
    spectralMeasure_withDensity_eq m (g₂ j) (g₁ i) (σ₂ j) (σ₁ i) (hσ₂ j) (hσ₁ i)]

/-- Positive linear functional on `C_c(PontryaginDual (Multiplicative G), ℝ)` defining the dual
Haar measure associated to `m`. -/
def dualHaarFunctional : C_c(PontryaginDual (Multiplicative G), ℝ) →ₚ[ℝ] ℝ :=
  let L : C_c(PontryaginDual (Multiplicative G), ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun F ↦
        let ex := exists_fin_cc_sum_norm_sq_pos m F.hasCompactSupport
        let n := Classical.choose ex
        let g := Classical.choose (Classical.choose_spec ex)
        ∑ i : Fin n, ∫ χ, F χ / (∑ k, ‖addL1FourierTransform m (g k) χ‖ ^ 2) ∂
          (Classical.choose (exists_spectralMeasure_l2_translate m (ccToLp m (g i)))).toMeasure
      map_add' := fun F₁ F₂ ↦ by
        obtain ⟨n, g, hg⟩ := exists_fin_cc_sum_norm_sq_pos m
          ((F₁.hasCompactSupport).union F₂.hasCompactSupport)
        have h1 : ∀ χ ∈ tsupport F₁, 0 < ∑ k, ‖addL1FourierTransform m (g k) χ‖ ^ 2 :=
          fun χ hχ ↦ hg χ (Set.subset_union_left hχ)
        have h2 : ∀ χ ∈ tsupport F₂, 0 < ∑ k, ‖addL1FourierTransform m (g k) χ‖ ^ 2 :=
          fun χ hχ ↦ hg χ (Set.subset_union_right hχ)
        let σ := fun i ↦ Classical.choose (exists_spectralMeasure_l2_translate m (ccToLp m (g i)))
        have : ∀ f : C_c(G, ℂ), (Classical.choose
            (exists_spectralMeasure_l2_translate m (ccToLp m f))).toMeasure.InnerRegular :=
          fun f ↦ (Classical.choose_spec
            (exists_spectralMeasure_l2_translate m (ccToLp m f))).1
        have eq_cov : ∀ (F : C_c(PontryaginDual (Multiplicative G), ℝ)),
            (∀ χ ∈ tsupport F, 0 < ∑ k, ‖addL1FourierTransform m (g k) χ‖ ^ 2) →
            (let ex := exists_fin_cc_sum_norm_sq_pos m F.hasCompactSupport
             let n₀ := Classical.choose ex
             let g₀ := Classical.choose (Classical.choose_spec ex)
             ∑ i : Fin n₀, ∫ χ, F χ / (∑ k, ‖addL1FourierTransform m (g₀ k) χ‖ ^ 2) ∂
               (Classical.choose (exists_spectralMeasure_l2_translate m
                 (ccToLp m (g₀ i)))).toMeasure) =
            ∑ i : Fin n, ∫ χ, F χ / (∑ k, ‖addL1FourierTransform m (g k) χ‖ ^ 2) ∂
              (σ i).toMeasure := fun F hF ↦ by
            let ex := exists_fin_cc_sum_norm_sq_pos m F.hasCompactSupport
            let g₀ := Classical.choose (Classical.choose_spec ex)
            exact spectralIntegral_eq_of_cover m F g₀ g
              (Classical.choose_spec (Classical.choose_spec ex)) hF
              (fun i ↦ Classical.choose (exists_spectralMeasure_l2_translate m (ccToLp m (g₀ i))))
              σ
              (fun i ↦ (Classical.choose_spec (exists_spectralMeasure_l2_translate m
                (ccToLp m (g₀ i)))).2.2)
              (fun i ↦ (Classical.choose_spec (exists_spectralMeasure_l2_translate m
                (ccToLp m (g i)))).2.2)
        rw [eq_cov (F₁ + F₂) (fun χ hχ ↦ hg χ ((tsupport_add (f := ⇑F₁) (g := ⇑F₂)) hχ)),
          eq_cov F₁ h1, eq_cov F₂ h2, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        let ψ : PontryaginDual (Multiplicative G) → ℝ :=
          fun χ ↦ ∑ k, ‖addL1FourierTransform m (g k) χ‖ ^ 2
        have hcont : Continuous ψ := continuous_finsetSum _ fun k _ ↦
          (continuous_addL1FourierTransform
            ((g k).continuous.integrable_of_hasCompactSupport (g k).hasCompactSupport)).norm.pow 2
        have hint1 : Integrable (fun χ ↦ divQuot F₁ ψ hcont h1 χ) (σ i).toMeasure :=
          (divQuot F₁ ψ hcont h1).continuous.integrable_of_hasCompactSupport
            (divQuot F₁ ψ hcont h1).hasCompactSupport
        have hint2 : Integrable (fun χ ↦ divQuot F₂ ψ hcont h2 χ) (σ i).toMeasure :=
          (divQuot F₂ ψ hcont h2).continuous.integrable_of_hasCompactSupport
            (divQuot F₂ ψ hcont h2).hasCompactSupport
        change (∫ χ, (F₁ χ + F₂ χ) / ψ χ ∂(σ i).toMeasure) =
          (∫ χ, divQuot F₁ ψ hcont h1 χ ∂(σ i).toMeasure) +
            (∫ χ, divQuot F₂ ψ hcont h2 χ ∂(σ i).toMeasure)
        rw [show (∫ χ, (F₁ χ + F₂ χ) / ψ χ ∂(σ i).toMeasure) =
            ∫ χ, (divQuot F₁ ψ hcont h1 χ + divQuot F₂ ψ hcont h2 χ) ∂(σ i).toMeasure from
          integral_congr_ae (.of_forall fun χ ↦ by
            change (F₁ χ + F₂ χ) / ψ χ = F₁ χ / ψ χ + F₂ χ / ψ χ; rw [add_div]),
          integral_add hint1 hint2]
      map_smul' := fun c F ↦ by
        obtain ⟨n, g, hg⟩ := exists_fin_cc_sum_norm_sq_pos m F.hasCompactSupport
        let σ := fun i ↦ Classical.choose (exists_spectralMeasure_l2_translate m (ccToLp m (g i)))
        have : ∀ f : C_c(G, ℂ), (Classical.choose
            (exists_spectralMeasure_l2_translate m (ccToLp m f))).toMeasure.InnerRegular :=
          fun f ↦ (Classical.choose_spec
            (exists_spectralMeasure_l2_translate m (ccToLp m f))).1
        let ex₁ := exists_fin_cc_sum_norm_sq_pos m (c • F).hasCompactSupport
        let ex₂ := exists_fin_cc_sum_norm_sq_pos m F.hasCompactSupport
        let g₁ := Classical.choose (Classical.choose_spec ex₁)
        let g₂ := Classical.choose (Classical.choose_spec ex₂)
        have hcF : ∀ χ ∈ tsupport (c • F), 0 < ∑ k, ‖addL1FourierTransform m (g k) χ‖ ^ 2 :=
          fun χ hχ ↦ hg χ ((closure_mono (Function.support_const_smul_subset c (⇑F))) hχ)
        rw [spectralIntegral_eq_of_cover m (c • F) g₁ g
            (Classical.choose_spec (Classical.choose_spec ex₁)) hcF _ σ
            (fun i ↦ (Classical.choose_spec (exists_spectralMeasure_l2_translate m
              (ccToLp m (g₁ i)))).2.2)
            (fun i ↦ (Classical.choose_spec (exists_spectralMeasure_l2_translate m
              (ccToLp m (g i)))).2.2),
          spectralIntegral_eq_of_cover m F g₂ g
            (Classical.choose_spec (Classical.choose_spec ex₂)) hg _ σ
            (fun i ↦ (Classical.choose_spec (exists_spectralMeasure_l2_translate m
              (ccToLp m (g₂ i)))).2.2)
            (fun i ↦ (Classical.choose_spec (exists_spectralMeasure_l2_translate m
              (ccToLp m (g i)))).2.2),
          RingHom.id_apply, smul_eq_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [← integral_const_mul]
        exact integral_congr_ae (.of_forall fun χ ↦ by
          change (c * F χ) / _ = c * (F χ / _); ring) }
  PositiveLinearMap.mk₀ L fun F hF ↦ by
    change 0 ≤ L.toFun F
    dsimp only [L]
    exact Finset.sum_nonneg fun i _ ↦ integral_nonneg fun χ ↦
      div_nonneg (hF χ) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

private lemma dualHaarFunctional_eq_sum (F : C_c(PontryaginDual (Multiplicative G), ℝ))
    {n : ℕ} (g : Fin n → C_c(G, ℂ))
    (hg : ∀ χ ∈ tsupport F, 0 < ∑ k, ‖addL1FourierTransform m (g k) χ‖ ^ 2)
    (σ : Fin n → FiniteMeasure (PontryaginDual (Multiplicative G)))
    [∀ i, (σ i).toMeasure.InnerRegular]
    (hσ : ∀ i h, ∫ χ, (χ (.ofAdd h) : ℂ) ∂(σ i).toMeasure =
      ⟪m.translateLp 2 (-h) (ccToLp m (g i)), ccToLp m (g i)⟫_ℂ) :
    dualHaarFunctional m F =
      ∑ i, ∫ χ, F χ / (∑ k, ‖addL1FourierTransform m (g k) χ‖ ^ 2) ∂(σ i).toMeasure := by
  let ex := exists_fin_cc_sum_norm_sq_pos m F.hasCompactSupport
  let g₀ := Classical.choose (Classical.choose_spec ex)
  have : ∀ f : C_c(G, ℂ), (Classical.choose
      (exists_spectralMeasure_l2_translate m (ccToLp m f))).toMeasure.InnerRegular :=
    fun f ↦ (Classical.choose_spec
      (exists_spectralMeasure_l2_translate m (ccToLp m f))).1
  exact spectralIntegral_eq_of_cover m F g₀ g
    (Classical.choose_spec (Classical.choose_spec ex)) hg _ σ
    (fun i ↦ (Classical.choose_spec (exists_spectralMeasure_l2_translate m
      (ccToLp m (g₀ i)))).2.2) hσ

/-- **Dual Haar measure** on `PontryaginDual (Multiplicative G)` associated to `m`, constructed via
Riesz–Markov–Kakutani representation from `dualHaarFunctional m`. -/
@[expose]
def dualHaarMeasure : Measure (PontryaginDual (Multiplicative G)) :=
  RealRMK.rieszMeasure (dualHaarFunctional m)

/-- Definitional unfolding of `dualHaarMeasure`. -/
theorem dualHaarMeasure_def :
    dualHaarMeasure m = RealRMK.rieszMeasure (dualHaarFunctional m) :=
  rfl

/-- Integration of `C_c(PontryaginDual (Multiplicative G), ℝ)` against `dualHaarMeasure m`. -/
@[simp, grind =]
theorem integral_dualHaarMeasure (F : C_c(PontryaginDual (Multiplicative G), ℝ)) :
    ∫ χ, F χ ∂(dualHaarMeasure m) = dualHaarFunctional m F :=
  RealRMK.integral_rieszMeasure (dualHaarFunctional m) F

/-- The dual Haar measure `dualHaarMeasure m` is regular. -/
instance regular_dualHaarMeasure : (dualHaarMeasure m).Regular :=
  RealRMK.regular_rieszMeasure (dualHaarFunctional m)

/-! ### 3. Plancherel Weight, `L²` Membership, and Dual Haar Invariance -/

/-- Level-set finiteness plus uniform level bound implies finiteness and inner regularity for a
weighted measure with respect to an `InnerRegularCompactLTTop` base measure. -/
theorem innerRegular_withDensity_of_level_fin
    {X : Type*} [TopologicalSpace X] [T2Space X] [MeasurableSpace X] [BorelSpace X]
    {ν : Measure X} [ν.InnerRegularCompactLTTop] {w : X → ℝ} (hw_m : Measurable w)
    (hw0 : ∀ x, 0 ≤ w x) (hU_fin : ∀ n : ℕ, ν {x | (1 : ℝ) / ((n : ℝ) + 1) < w x} < ∞)
    {C : ℝ≥0∞} (hC : C < ∞)
    (h_le : ∀ n : ℕ, (ν.withDensity (fun x ↦ ENNReal.ofReal (w x)))
      {x | (1 : ℝ) / ((n : ℝ) + 1) < w x} ≤ C) :
    IsFiniteMeasure (ν.withDensity (fun x ↦ ENNReal.ofReal (w x))) ∧
      (ν.withDensity (fun x ↦ ENNReal.ofReal (w x))).InnerRegular := by
  let ρ := ν.withDensity (fun x ↦ ENNReal.ofReal (w x))
  let U : ℕ → Set X := fun n ↦ {x | (1 : ℝ) / ((n : ℝ) + 1) < w x}
  have hU_meas : ∀ n, MeasurableSet (U n) := fun n ↦ hw_m measurableSet_Ioi
  have hU_mono : Monotone U := fun a b hab x hx ↦ by
    have h_ab : (a : ℝ) + 1 ≤ (b : ℝ) + 1 := by exact_mod_cast Nat.add_le_add_right hab 1
    exact lt_of_le_of_lt (one_div_le_one_div_of_le (by positivity) h_ab) hx
  have hρ_compl : ρ (⋃ n, U n)ᶜ = 0 := by
    rw [withDensity_apply _ (MeasurableSet.iUnion hU_meas).compl]
    have h0 : Set.EqOn (fun x ↦ ENNReal.ofReal (w x)) (fun _ ↦ 0) (⋃ n, U n)ᶜ := fun x hx ↦ by
      have hnot : ¬ 0 < w x := fun hp ↦
        let ⟨n, hn⟩ := exists_nat_one_div_lt hp; hx (Set.mem_iUnion.mpr ⟨n, hn⟩)
      simp [le_antisymm (not_lt.mp hnot) (hw0 x)]
    rw [setLIntegral_congr_fun (MeasurableSet.iUnion hU_meas).compl h0, lintegral_zero]
  have hfin : IsFiniteMeasure ρ := ⟨by
    have hsub : Set.univ ⊆ (⋃ n, U n) ∪ (⋃ n, U n)ᶜ := fun x _ ↦
      Classical.em (x ∈ ⋃ n, U n)
    calc ρ Set.univ ≤ ρ (⋃ n, U n) + ρ (⋃ n, U n)ᶜ :=
          (measure_mono hsub).trans (measure_union_le _ _)
      _ = ⨆ n, ρ (U n) := by rw [hρ_compl, add_zero, hU_mono.measure_iUnion]
      _ ≤ C := iSup_le h_le
      _ < ⊤ := hC⟩
  have hinner : ρ.InnerRegular := ⟨fun A hA r hr ↦ by
    have hA_eq : ρ A = ⨆ n, ρ (A ∩ U n) := by
      have h1 : ρ A = ρ (A ∩ ⋃ n, U n) := by
        rw [← measure_inter_add_sdiff A (MeasurableSet.iUnion hU_meas),
          measure_mono_null (Set.sdiff_subset_compl _ _) hρ_compl, add_zero]
      rw [h1, Set.inter_iUnion]
      exact (Monotone.inter monotone_const hU_mono).measure_iUnion
    rw [hA_eq, lt_iSup_iff] at hr
    obtain ⟨n, hn⟩ := hr
    have : IsFiniteMeasure (ν.restrict (U n)) := ⟨by simpa [U] using hU_fin n⟩
    have : IsFiniteMeasure (ρ.restrict (U n)) := ⟨by
      rw [Measure.restrict_apply_univ]
      exact (measure_mono (Set.subset_univ _)).trans_lt hfin.measure_univ_lt_top⟩
    have hac : ρ.restrict (U n) ≪ ν.restrict (U n) := by
      dsimp only [ρ]
      rw [restrict_withDensity (hU_meas n)]
      exact withDensity_absolutelyContinuous _ _
    have hinner_n : (ρ.restrict (U n)).InnerRegular := hac.innerRegular
    rw [← Measure.restrict_apply hA] at hn
    obtain ⟨K, hKA, hK_comp, hKr⟩ := hinner_n.innerRegular hA r hn
    exact ⟨K, hKA, hK_comp, hKr.trans_le (Measure.restrict_le_self K)⟩⟩
  exact ⟨hfin, hinner⟩

/-- Exact Plancherel spectral weight identity: for any `φ : C_c(G, ℂ)` and spectral measure `σ_φ`
of `ccToLp m φ`, weighting `dualHaarMeasure m` by `‖addL1FourierTransform m φ‖ ^ 2` recovers
`σ_φ`. -/
theorem dualHaarMeasure_withDensity_eq (φ : C_c(G, ℂ))
    (σ_φ : FiniteMeasure (PontryaginDual (Multiplicative G))) [σ_φ.toMeasure.InnerRegular]
    (hσ_φ : ∀ h : G, ∫ χ, (χ (.ofAdd h) : ℂ) ∂σ_φ.toMeasure =
      ⟪m.translateLp 2 (-h) (ccToLp m φ), ccToLp m φ⟫_ℂ) :
    (dualHaarMeasure m).withDensity
        (fun χ ↦ ENNReal.ofReal (‖addL1FourierTransform m φ χ‖ ^ 2)) =
      σ_φ.toMeasure := by
  let ν := dualHaarMeasure m
  let w : PontryaginDual (Multiplicative G) → ℝ := fun χ ↦ ‖addL1FourierTransform m φ χ‖ ^ 2
  let μ_φ := ν.withDensity (fun χ ↦ ENNReal.ofReal (w χ))
  have hw_cont : Continuous w := (continuous_addL1FourierTransform
    (φ.continuous.integrable_of_hasCompactSupport φ.hasCompactSupport)).norm.pow 2
  have hw_nonneg : ∀ χ, 0 ≤ w χ := fun _ ↦ sq_nonneg _
  have hint_eq : ∀ F : C_c(PontryaginDual (Multiplicative G), ℝ),
      ∫ χ, F χ * w χ ∂ν = ∫ χ, F χ ∂σ_φ.toMeasure := by
    intro F
    let Fw : C_c(PontryaginDual (Multiplicative G), ℝ) :=
      { toFun := fun χ ↦ F χ * w χ
        continuous_toFun := F.continuous.mul hw_cont
        hasCompactSupport' := F.hasCompactSupport.mul_right }
    obtain ⟨n, g, hg⟩ := exists_fin_cc_sum_norm_sq_pos m F.hasCompactSupport
    have hFw_supp : ∀ χ ∈ tsupport Fw, 0 < ∑ k, ‖addL1FourierTransform m (g k) χ‖ ^ 2 :=
      fun χ hχ ↦ hg χ ((tsupport_mul_subset_left (f := ⇑F) (g := w)) hχ)
    let σg := fun i ↦ Classical.choose (exists_spectralMeasure_l2_translate m (ccToLp m (g i)))
    have : ∀ i, (σg i).toMeasure.InnerRegular :=
      fun i ↦ (Classical.choose_spec (exists_spectralMeasure_l2_translate m (ccToLp m (g i)))).1
    change ∫ χ, Fw χ ∂ν = _
    rw [integral_dualHaarMeasure, dualHaarFunctional_eq_sum m Fw g hFw_supp σg
      (fun i ↦ (Classical.choose_spec (exists_spectralMeasure_l2_translate m
        (ccToLp m (g i)))).2.2)]
    let ψ : PontryaginDual (Multiplicative G) → ℝ :=
      fun χ ↦ ∑ k, ‖addL1FourierTransform m (g k) χ‖ ^ 2
    have hψ_cont : Continuous ψ := continuous_finsetSum _ fun k _ ↦
      (continuous_addL1FourierTransform
        ((g k).continuous.integrable_of_hasCompactSupport (g k).hasCompactSupport)).norm.pow 2
    let q := divQuot F ψ hψ_cont hg
    have hswap : ∀ i, (∫ χ, Fw χ / ψ χ ∂(σg i).toMeasure) =
        ∫ χ, q χ * ‖addL1FourierTransform m (g i) χ‖ ^ 2 ∂σ_φ.toMeasure := fun i ↦ by
      have hq_eq : (fun χ ↦ q χ * w χ) = fun χ ↦ Fw χ / ψ χ := by
        ext χ; change (F χ / ψ χ) * w χ = (F χ * w χ) / ψ χ; ring
      rw [← hq_eq, ← integral_withDensity_normSq m (σg i) q,
        spectralMeasure_withDensity_eq m φ (g i) σ_φ (σg i) hσ_φ
          (fun h ↦ (Classical.choose_spec (exists_spectralMeasure_l2_translate m
            (ccToLp m (g i)))).2.2 h),
        integral_withDensity_normSq m σ_φ q]
    change ∑ i, ∫ χ, Fw χ / ψ χ ∂(σg i).toMeasure = _
    simp_rw [hswap]
    have hint_gi : ∀ i, Integrable
        (fun χ ↦ q χ * ‖addL1FourierTransform m (g i) χ‖ ^ 2) σ_φ.toMeasure := fun i ↦
      (q.continuous.mul ((continuous_addL1FourierTransform
        ((g i).continuous.integrable_of_hasCompactSupport
          (g i).hasCompactSupport)).norm.pow 2)).integrable_of_hasCompactSupport
        q.hasCompactSupport.mul_right
    rw [← integral_finsetSum _ fun i _ ↦ hint_gi i]
    refine integral_congr_ae (.of_forall fun χ ↦ ?_)
    dsimp only; rw [← Finset.mul_sum]
    by_cases hmem : χ ∈ tsupport F
    · change (F χ / ψ χ) * ψ χ = F χ; exact div_mul_cancel₀ _ (hg χ hmem).ne'
    · change q χ * ψ χ = F χ
      simp [q, divQuot, image_eq_zero_of_notMem_tsupport hmem]
  have hcomp_le : ∀ K : Set (PontryaginDual (Multiplicative G)), IsCompact K →
      μ_φ K ≤ σ_φ.toMeasure Set.univ := fun K hK ↦ by
    obtain ⟨F, hFK, _, hF_supp, hF_range⟩ :=
      exists_continuous_one_zero_of_isCompact hK isClosed_empty (disjoint_empty _)
    let FC : C_c(PontryaginDual (Multiplicative G), ℝ) := ⟨F, hF_supp⟩
    have h1 : μ_φ K ≤ ∫⁻ χ, ENNReal.ofReal (FC χ * w χ) ∂ν := by
      rw [withDensity_apply _ hK.isClosed.measurableSet,
        ← lintegral_indicator hK.isClosed.measurableSet]
      refine lintegral_mono fun χ ↦ ?_
      by_cases hχ : χ ∈ K
      · simp only [hχ, Set.indicator_of_mem]
        have hFx : FC χ = 1 := hFK hχ
        rw [hFx, one_mul]
      · simp [hχ]
    have h2 : ∫⁻ χ, ENNReal.ofReal (FC χ * w χ) ∂ν = ENNReal.ofReal (∫ χ, FC χ * w χ ∂ν) :=
      (ofReal_integral_eq_lintegral_ofReal
        ((FC.continuous.mul hw_cont).integrable_of_hasCompactSupport
          FC.hasCompactSupport.mul_right)
        (.of_forall fun χ ↦ mul_nonneg (hF_range χ).1 (hw_nonneg χ))).symm
    have h4 : ∫ χ, FC χ * w χ ∂ν ≤ σ_φ.toMeasure.real Set.univ := by
      rw [hint_eq FC]
      exact (integral_mono (FC.continuous.integrable_of_hasCompactSupport FC.hasCompactSupport)
        (integrable_const 1) fun χ ↦ (hF_range χ).2).trans_eq (by simp)
    exact (h1.trans_eq h2).trans ((ENNReal.ofReal_le_ofReal h4).trans_eq
      (ofReal_measureReal (measure_ne_top _ _)))
  let U : ℕ → Set (PontryaginDual (Multiplicative G)) :=
    fun n ↦ {χ | (1 : ℝ) / ((n : ℝ) + 1) < w χ}
  have hU_open : ∀ n, IsOpen (U n) := fun n ↦ isOpen_lt continuous_const hw_cont
  have hU_fin : ∀ n, ν (U n) < ∞ := fun n ↦ by
    rw [(hU_open n).measure_eq_iSup_isCompact]
    have hle : ∀ K, K ⊆ U n → IsCompact K →
        ν K ≤ ENNReal.ofReal (((n : ℝ) + 1) * σ_φ.toMeasure.real Set.univ) := by
      intro K hKU hK
      obtain ⟨F, hFK, _, hF_supp, hF_range⟩ :=
        exists_continuous_one_zero_of_isCompact hK (hU_open n).isClosed_compl
          (Set.disjoint_compl_right_iff_subset.mpr hKU)
      let FC : C_c(PontryaginDual (Multiplicative G), ℝ) := ⟨F, hF_supp⟩
      have hpt : ∀ χ, (1 / ((n : ℝ) + 1)) * K.indicator (fun _ ↦ (1 : ℝ)) χ ≤ FC χ * w χ := by
        intro χ
        by_cases hχK : χ ∈ K
        · have hlt : (1 : ℝ) / ((n : ℝ) + 1) < w χ := hKU hχK
          have hFx : FC χ = 1 := hFK hχK
          rw [Set.indicator_of_mem hχK, hFx, mul_one, one_mul]
          exact hlt.le
        · rw [Set.indicator_of_notMem hχK, mul_zero]; exact mul_nonneg (hF_range χ).1 (hw_nonneg χ)
      have hint_K : Integrable
          (fun χ ↦ (1 / ((n : ℝ) + 1)) * K.indicator (fun _ ↦ (1 : ℝ)) χ) ν :=
        ((integrableOn_const (C := (1 : ℝ)) (μ := ν) (s := K)
          (hs := hK.measure_lt_top.ne)).integrable_indicator
            hK.isClosed.measurableSet).const_mul _
      have h_int_le : (1 / ((n : ℝ) + 1)) * ν.real K ≤ σ_φ.toMeasure.real Set.univ := calc
        (1 / ((n : ℝ) + 1)) * ν.real K
            = ∫ χ, (1 / ((n : ℝ) + 1)) * K.indicator (fun _ ↦ (1 : ℝ)) χ ∂ν := by
              rw [integral_const_mul,
                show K.indicator (fun _ ↦ (1 : ℝ)) = K.indicator 1 from rfl,
                integral_indicator_one hK.isClosed.measurableSet]
        _ ≤ ∫ χ, FC χ * w χ ∂ν := integral_mono hint_K
            ((FC.continuous.mul hw_cont).integrable_of_hasCompactSupport
              FC.hasCompactSupport.mul_right) hpt
        _ = ∫ χ, FC χ ∂σ_φ.toMeasure := hint_eq FC
        _ ≤ ∫ _ : PontryaginDual (Multiplicative G), (1 : ℝ) ∂σ_φ.toMeasure :=
            integral_mono (FC.continuous.integrable_of_hasCompactSupport FC.hasCompactSupport)
              (integrable_const 1) fun χ ↦ (hF_range χ).2
        _ = σ_φ.toMeasure.real Set.univ := by simp
      have hpos_n : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      have hreal_K : ν.real K ≤ ((n : ℝ) + 1) * σ_φ.toMeasure.real Set.univ := by
        have := mul_le_mul_of_nonneg_left h_int_le hpos_n.le
        rwa [← mul_assoc, mul_one_div_cancel hpos_n.ne', one_mul] at this
      rw [← ofReal_measureReal (μ := ν) (s := K) hK.measure_lt_top.ne]
      exact ENNReal.ofReal_le_ofReal hreal_K
    calc ⨆ K, ⨆ (_ : K ⊆ U n), ⨆ (_ : IsCompact K), ν K
        ≤ ENNReal.ofReal (((n : ℝ) + 1) * σ_φ.toMeasure.real Set.univ) :=
          iSup₂_le fun K hKU ↦ iSup_le fun hK ↦ hle K hKU hK
      _ < ∞ := ENNReal.ofReal_lt_top
  have hμ_le : ∀ n, μ_φ (U n) ≤ σ_φ.toMeasure Set.univ := fun n ↦ by
    have : IsFiniteMeasure (ν.restrict (U n)) := ⟨by simpa using hU_fin n⟩
    have : IsFiniteMeasure (μ_φ.restrict (U n)) := ⟨by
      rw [Measure.restrict_apply_univ, withDensity_apply _ (hU_open n).measurableSet]
      calc ∫⁻ χ in U n, ENNReal.ofReal (w χ) ∂ν
          ≤ ∫⁻ _ in U n, ENNReal.ofReal ((∫ x, ‖φ x‖ ∂m) ^ 2) ∂ν :=
            lintegral_mono fun χ ↦ ENNReal.ofReal_le_ofReal
              (pow_le_pow_left₀ (norm_nonneg _) (norm_addL1FourierTransform_le m φ χ) 2)
        _ = ENNReal.ofReal ((∫ x, ‖φ x‖ ∂m) ^ 2) * ν (U n) := by simp
        _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top (hU_fin n)⟩
    have hac : μ_φ.restrict (U n) ≪ ν.restrict (U n) := by
      dsimp only [μ_φ]
      rw [restrict_withDensity (hU_open n).measurableSet]
      exact withDensity_absolutelyContinuous _ _
    have := hac.innerRegular
    rw [show μ_φ (U n) = (μ_φ.restrict (U n)) Set.univ from (Measure.restrict_apply_univ _).symm,
      MeasurableSet.univ.measure_eq_iSup_isCompact]
    exact iSup₂_le fun K _ ↦ iSup_le fun hK ↦
      (Measure.restrict_apply_le (U n) K).trans (hcomp_le K hK)
  obtain ⟨hμ_fin, hμ_inner⟩ := innerRegular_withDensity_of_level_fin hw_cont.measurable
    hw_nonneg hU_fin (measure_lt_top σ_φ.toMeasure Set.univ) hμ_le
  have : μ_φ.Regular := inferInstance
  have : σ_φ.toMeasure.Regular := inferInstance
  refine Measure.ext_of_integral_eq_on_compactlySupported fun F ↦ ?_
  change ∫ χ, F χ ∂μ_φ = _
  dsimp only [μ_φ]
  rw [integral_withDensity_eq_integral_toReal_smul (f := fun χ ↦ ENNReal.ofReal (w χ))
    (ENNReal.continuous_ofReal.comp hw_cont).measurable (.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  have hrew : (fun χ ↦ (ENNReal.ofReal (w χ)).toReal • F χ) = fun χ ↦ F χ * w χ := by
    ext χ; rw [ENNReal.toReal_ofReal (hw_nonneg χ), smul_eq_mul, mul_comm]
  rw [hrew]; exact hint_eq F

/-- Every `φ : C_c(G, ℂ)` has `L²`-integrable Fourier transform on `dualHaarMeasure m`. -/
theorem memLp_addL1FourierTransform (φ : C_c(G, ℂ)) :
    MemLp (addL1FourierTransform m φ) 2 (dualHaarMeasure m) := by
  obtain ⟨σ, hσ_reg, -, hσ_eq⟩ := exists_spectralMeasure_l2_translate m (ccToLp m φ)
  have hdens := dualHaarMeasure_withDensity_eq m φ σ hσ_eq
  let ν := dualHaarMeasure m
  let w : PontryaginDual (Multiplicative G) → ℝ := fun χ ↦ ‖addL1FourierTransform m φ χ‖ ^ 2
  have hw_cont : Continuous w := (continuous_addL1FourierTransform
    (φ.continuous.integrable_of_hasCompactSupport φ.hasCompactSupport)).norm.pow 2
  let U : ℕ → Set (PontryaginDual (Multiplicative G)) :=
    fun n ↦ {χ | (1 : ℝ) / ((n : ℝ) + 1) < w χ}
  have hU_open : ∀ n, IsOpen (U n) := fun n ↦ isOpen_lt continuous_const hw_cont
  have hU_fin : ∀ n, ν (U n) < ∞ := fun n ↦ by
    have h1 : ν (U n) * ENNReal.ofReal (1 / ((n : ℝ) + 1)) ≤
        ∫⁻ χ in U n, ENNReal.ofReal (w χ) ∂ν := by
      rw [mul_comm, ← setLIntegral_const]
      exact setLIntegral_mono' (hU_open n).measurableSet fun χ hχ ↦ ENNReal.ofReal_le_ofReal hχ.le
    have h2 : ∫⁻ χ in U n, ENNReal.ofReal (w χ) ∂ν ≤ σ.toMeasure Set.univ := by
      rw [← withDensity_apply _ (hU_open n).measurableSet, hdens]
      exact measure_mono (Set.subset_univ _)
    have hpos : (0 : ℝ≥0∞) < ENNReal.ofReal (1 / ((n : ℝ) + 1)) :=
      ENNReal.ofReal_pos.mpr (by positivity)
    calc ν (U n)
        ≤ σ.toMeasure Set.univ / ENNReal.ofReal (1 / ((n : ℝ) + 1)) := by
          rw [ENNReal.le_div_iff_mul_le (Or.inl hpos.ne') (Or.inl ENNReal.ofReal_ne_top)]
          exact h1.trans h2
      _ < ⊤ := ENNReal.div_lt_top (measure_lt_top _ _).ne hpos.ne'
  let S : Set (PontryaginDual (Multiplicative G)) := ⋃ n, U n
  have h_ae : AEStronglyMeasurable (addL1FourierTransform m φ) ν := by
    have hS_asm : AEStronglyMeasurable (addL1FourierTransform m φ) (ν.restrict S) := by
      dsimp only [S]
      rw [aestronglyMeasurable_iUnion_iff]
      intro n
      exact (continuous_addL1FourierTransform
        (φ.continuous.integrable_of_hasCompactSupport
          φ.hasCompactSupport)).continuousOn.aestronglyMeasurable_of_measure_ne_top
        (hU_open n).measurableSet (hU_fin n).ne
    have hind : S.indicator (addL1FourierTransform m φ) = addL1FourierTransform m φ := by
      ext χ
      by_cases hχ : χ ∈ S
      · simp [hχ]
      · have hw0 : w χ = 0 := by
          by_contra hne
          obtain ⟨n, hn⟩ := exists_nat_one_div_lt (lt_of_le_of_ne (sq_nonneg _) (Ne.symm hne))
          exact hχ (Set.mem_iUnion.mpr ⟨n, hn⟩)
        have h0 : addL1FourierTransform m φ χ = 0 := by simpa [w] using hw0
        rw [Set.indicator_of_notMem hχ]
        exact h0.symm
    rw [← hind]
    exact (aestronglyMeasurable_indicator_iff
      (MeasurableSet.iUnion fun n ↦ (hU_open n).measurableSet)).mpr hS_asm
  rw [memLp_iff, eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top (by norm_num) (by norm_num) h_ae]
  have heq : (∫⁻ χ, ‖addL1FourierTransform m φ χ‖ₑ ^ (2 : ℝ≥0∞).toReal ∂ν) =
      ∫⁻ χ, ENNReal.ofReal (‖addL1FourierTransform m φ χ‖ ^ 2) ∂ν :=
    lintegral_congr fun χ ↦ by simp [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  rw [heq, ← setLIntegral_univ, ← withDensity_apply _ MeasurableSet.univ, hdens]
  exact measure_lt_top _ _

/-- **Plancherel identity on `C_c(G, ℂ)`**:
`∫ χ, ‖addL1FourierTransform m φ χ‖ ^ 2 ∂(dualHaarMeasure m) = ‖ccToLp m φ‖ ^ 2`. -/
theorem norm_addL1FourierTransform_sq_eq (φ : C_c(G, ℂ)) :
    ∫ χ, ‖addL1FourierTransform m φ χ‖ ^ 2 ∂(dualHaarMeasure m) = ‖ccToLp m φ‖ ^ 2 := by
  obtain ⟨σ, hσ_reg, hσ_mass, hσ_eq⟩ := exists_spectralMeasure_l2_translate m (ccToLp m φ)
  have hdens := dualHaarMeasure_withDensity_eq m φ σ hσ_eq
  have hint : Integrable (fun χ ↦ ‖addL1FourierTransform m φ χ‖ ^ 2) (dualHaarMeasure m) := by
    simpa [← memLp_one_iff_integrable] using
      (memLp_addL1FourierTransform m φ).norm_rpow two_ne_zero ENNReal.ofNat_ne_top
  rw [integral_eq_lintegral_of_nonneg_ae (.of_forall fun _ ↦ sq_nonneg _)
    hint.aestronglyMeasurable]
  have heq : ∫⁻ χ, ENNReal.ofReal (‖addL1FourierTransform m φ χ‖ ^ 2) ∂(dualHaarMeasure m) =
      σ.toMeasure Set.univ := by
    rw [← setLIntegral_univ, ← withDensity_apply _ MeasurableSet.univ, hdens]
  rw [heq, ← measureReal_def, hσ_mass]

/-- The dual Haar measure `dualHaarMeasure m` is a left-invariant Haar measure on
`PontryaginDual (Multiplicative G)`. -/
instance isHaarMeasure_dualHaarMeasure : (dualHaarMeasure m).IsHaarMeasure := by
  let ν := dualHaarMeasure m
  have hmul : ν.IsMulLeftInvariant := ⟨fun γ ↦ by
    have hreg_map : (ν.map (γ * ·)).Regular := Measure.Regular.map (Homeomorph.mulLeft γ)
    refine Measure.ext_of_integral_eq_on_compactlySupported fun F ↦ ?_
    rw [integral_map (f := (F : PontryaginDual (Multiplicative G) → ℝ))
      (continuous_const_mul γ).aemeasurable F.continuous.aestronglyMeasurable,
      integral_dualHaarMeasure]
    let Fγ : C_c(PontryaginDual (Multiplicative G), ℝ) :=
      ⟨⟨fun χ ↦ F (γ * χ), F.continuous.comp (continuous_const_mul γ)⟩,
        F.hasCompactSupport.comp_homeomorph (Homeomorph.mulLeft γ)⟩
    change ∫ χ, Fγ χ ∂ν = dualHaarFunctional m F
    rw [integral_dualHaarMeasure]
    obtain ⟨n, g, hg⟩ := exists_fin_cc_sum_norm_sq_pos m F.hasCompactSupport
    let mod : PontryaginDual (Multiplicative G) → C_c(G, ℂ) → C_c(G, ℂ) := fun η f ↦
      { toFun := fun x ↦ (η (.ofAdd x) : ℂ) * f x
        continuous_toFun :=
          (continuous_subtype_val.comp (η.continuous.comp continuous_ofAdd)).mul f.continuous
        hasCompactSupport' := f.hasCompactSupport.mul_left }
    have hmod_ft : ∀ η f χ, addL1FourierTransform m (mod η f) χ =
        addL1FourierTransform m f (η⁻¹ * χ) := fun η f χ ↦ by
      rw [addL1FourierTransform_apply, addL1FourierTransform_apply]
      refine integral_congr_ae (.of_forall fun x ↦ ?_)
      change (η (.ofAdd x) : ℂ) * f x * star (χ (.ofAdd x) : ℂ) =
        f x * star ((η⁻¹ * χ) (.ofAdd x) : ℂ)
      have hmul : ((η⁻¹ * χ) (.ofAdd x) : ℂ) =
          star (η (.ofAdd x) : ℂ) * (χ (.ofAdd x) : ℂ) := by
        change (((η (.ofAdd x))⁻¹ * χ (.ofAdd x) : Circle) : ℂ) = _
        rw [Circle.coe_mul, Circle.coe_inv_eq_conj, RCLike.star_def]
      rw [hmul, star_mul', star_star]; ring
    have hmod_supp : ∀ χ ∈ tsupport Fγ,
        0 < ∑ k, ‖addL1FourierTransform m (mod γ⁻¹ (g k)) χ‖ ^ 2 := fun χ hχ ↦ by
      have hmem : γ * χ ∈ tsupport F := by
        have : tsupport Fγ ⊆ (fun x ↦ γ * x) ⁻¹' tsupport F :=
          closure_minimal (fun x hx ↦ subset_tsupport F (by exact hx))
            ((isClosed_tsupport F).preimage (continuous_const_mul γ))
        exact this hχ
      have hsum := hg (γ * χ) hmem
      have hft : ∀ k, addL1FourierTransform m (mod γ⁻¹ (g k)) χ =
          addL1FourierTransform m (g k) (γ * χ) := fun k ↦ by rw [hmod_ft, inv_inv]
      simp_rw [hft]; exact hsum
    let σg := fun i ↦ Classical.choose (exists_spectralMeasure_l2_translate m (ccToLp m (g i)))
    have : ∀ i, (σg i).toMeasure.InnerRegular :=
      fun i ↦ (Classical.choose_spec (exists_spectralMeasure_l2_translate m (ccToLp m (g i)))).1
    have hσ_map : ∀ i, ∃ (σ' : FiniteMeasure (PontryaginDual (Multiplicative G))),
        σ'.toMeasure = (σg i).toMeasure.map (γ⁻¹ * ·) ∧ σ'.toMeasure.InnerRegular ∧
        ∀ h : G, ∫ χ, (χ (.ofAdd h) : ℂ) ∂σ'.toMeasure =
          ⟪m.translateLp 2 (-h) (ccToLp m (mod γ⁻¹ (g i))), ccToLp m (mod γ⁻¹ (g i))⟫_ℂ := by
      intro i
      let σ' : FiniteMeasure (PontryaginDual (Multiplicative G)) :=
        ⟨(σg i).toMeasure.map (γ⁻¹ * ·), by infer_instance⟩
      have hreg' : σ'.toMeasure.InnerRegular :=
        Measure.InnerRegular.map_of_continuous (continuous_const_mul γ⁻¹)
      refine ⟨σ', rfl, hreg', fun h ↦ ?_⟩
      change ∫ χ, (χ (.ofAdd h) : ℂ) ∂((σg i).toMeasure.map (γ⁻¹ * ·)) = _
      rw [integral_map (f := fun χ : PontryaginDual (Multiplicative G) ↦ (χ (.ofAdd h) : ℂ))
        (continuous_const_mul γ⁻¹).aemeasurable
        (TauCeti.PontryaginDual.continuous_coe_eval_const
          (Multiplicative.ofAdd h)).aestronglyMeasurable]
      have h1 : (∫ χ, ((γ⁻¹ * χ) (.ofAdd h) : ℂ) ∂(σg i).toMeasure) =
          (γ⁻¹ (.ofAdd h) : ℂ) * ∫ χ, (χ (.ofAdd h) : ℂ) ∂(σg i).toMeasure := by
        rw [← integral_const_mul]
        refine integral_congr_ae (.of_forall fun χ ↦ ?_)
        change (((γ⁻¹ (.ofAdd h) * χ (.ofAdd h) : Circle)) : ℂ) = _
        rw [Circle.coe_mul]
      rw [h1, (Classical.choose_spec (exists_spectralMeasure_l2_translate m
          (ccToLp m (g i)))).2.2 h, L2.inner_def, L2.inner_def, ← integral_const_mul]
      refine integral_congr_ae ?_
      filter_upwards [m.coeFn_translateLp (-h) (ccToLp m (g i)),
        (measurePreserving_add_right m (-h)).quasiMeasurePreserving.ae_eq_comp
          (coeFn_ccToLp m (g i)),
        coeFn_ccToLp m (g i),
        m.coeFn_translateLp (-h) (ccToLp m (mod γ⁻¹ (g i))),
        (measurePreserving_add_right m (-h)).quasiMeasurePreserving.ae_eq_comp
          (coeFn_ccToLp m (mod γ⁻¹ (g i))),
        coeFn_ccToLp m (mod γ⁻¹ (g i))] with x hx1 hx2 hx3 hy1 hy2 hy3
      have hgx : (m.translateLp 2 (-h) (ccToLp m (g i))) x = g i (x - h) := by
        simpa [Function.comp_apply, sub_eq_add_neg] using hx1.trans hx2
      have hmx : (m.translateLp 2 (-h) (ccToLp m (mod γ⁻¹ (g i)))) x =
          mod γ⁻¹ (g i) (x - h) := by
        simpa [Function.comp_apply, sub_eq_add_neg] using hy1.trans hy2
      rw [RCLike.inner_apply, RCLike.inner_apply, hgx, hx3, hmx, hy3]
      dsimp [mod]
      have hchar : star (γ⁻¹ (.ofAdd (x - h)) : ℂ) * (γ⁻¹ (.ofAdd x) : ℂ) =
          (γ⁻¹ (.ofAdd h) : ℂ) := by
        rw [ofAdd_sub, div_eq_mul_inv, _root_.map_mul, map_inv, Circle.coe_mul,
          Circle.coe_inv_eq_conj, RCLike.star_def, _root_.map_mul, Complex.conj_conj,
          mul_right_comm, Complex.conj_mul', Circle.norm_coe]
        norm_num
      calc (γ⁻¹ (.ofAdd h) : ℂ) * (g i x * (starRingEnd ℂ) (g i (x - h)))
          = (star (γ⁻¹ (.ofAdd (x - h)) : ℂ) * (γ⁻¹ (.ofAdd x) : ℂ)) *
              (g i x * (starRingEnd ℂ) (g i (x - h))) := by rw [hchar]
        _ = (γ⁻¹ (.ofAdd x) : ℂ) * g i x *
              (starRingEnd ℂ) ((γ⁻¹ (.ofAdd (x - h)) : ℂ) * g i (x - h)) := by
            rw [_root_.map_mul, RCLike.star_def]; ring
    choose σ' hσ'_eq hσ'_reg hσ'_tr using hσ_map
    rw [dualHaarFunctional_eq_sum m Fγ (fun i ↦ mod γ⁻¹ (g i)) hmod_supp σ' hσ'_tr,
      dualHaarFunctional_eq_sum m F g hg σg
        (fun i ↦ (Classical.choose_spec (exists_spectralMeasure_l2_translate m
          (ccToLp m (g i)))).2.2)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hσ'_eq i]
    have hcont_quot : Continuous (fun χ ↦
        Fγ χ / (∑ k, ‖addL1FourierTransform m (mod γ⁻¹ (g k)) χ‖ ^ 2)) := by
      let ψ := fun χ ↦ ∑ k, ‖addL1FourierTransform m (mod γ⁻¹ (g k)) χ‖ ^ 2
      have hψ : Continuous ψ := continuous_finsetSum _ fun k _ ↦
        (continuous_addL1FourierTransform
          ((mod γ⁻¹ (g k)).continuous.integrable_of_hasCompactSupport
            (mod γ⁻¹ (g k)).hasCompactSupport)).norm.pow 2
      exact (divQuot Fγ ψ hψ hmod_supp).continuous
    rw [integral_map (continuous_const_mul γ⁻¹).aemeasurable hcont_quot.aestronglyMeasurable]
    refine integral_congr_ae (.of_forall fun χ ↦ ?_)
    have hft : ∀ k, addL1FourierTransform m (mod γ⁻¹ (g k)) (γ⁻¹ * χ) =
        addL1FourierTransform m (g k) χ := fun k ↦ by rw [hmod_ft, inv_inv, mul_inv_cancel_left]
    have hFγ : Fγ (γ⁻¹ * χ) = F χ := by
      change F (γ * (γ⁻¹ * χ)) = F χ; rw [mul_inv_cancel_left]
    dsimp only; rw [hFγ]; simp_rw [hft]⟩
  have hop : ν.IsOpenPosMeasure := ⟨fun U hU_open hU_ne ↦ by
    by_contra hU_zero
    obtain ⟨γ₀, hγ₀⟩ := hU_ne
    have hK_zero : ∀ K : Set (PontryaginDual (Multiplicative G)), IsCompact K → ν K = 0 := by
      intro K hK
      obtain ⟨t, ht⟩ := hK.elim_finite_subcover (fun γ ↦ (γ * γ₀⁻¹) • U)
        (fun γ ↦ hU_open.leftCoset (γ * γ₀⁻¹))
        (fun γ _ ↦ Set.mem_iUnion.mpr ⟨γ, γ₀, hγ₀, by simp⟩)
      refine le_antisymm ((measure_mono ht).trans ((measure_biUnion_finset_le _ _).trans_eq ?_))
        bot_le
      exact Finset.sum_eq_zero fun γ _ ↦ by
        have hinv : ν ((γ * γ₀⁻¹) • U) = ν ((fun x ↦ (γ * γ₀⁻¹)⁻¹ * x) ⁻¹' U) := by
          congr 1; ext x; simp [Set.mem_smul_set_iff_inv_smul_mem]
        rw [hinv, measure_preimage_mul ν, hU_zero]
    have h_univ0 : ν Set.univ = 0 := by
      rw [isOpen_univ.measure_eq_iSup_isCompact]
      exact le_antisymm (iSup₂_le fun K _ ↦ iSup_le fun hK ↦ (hK_zero K hK).le) bot_le
    obtain ⟨φ, hφ⟩ := exists_cc_addL1FourierTransform_ne_zero m 1
    have hsq := norm_addL1FourierTransform_sq_eq m φ
    have hzero : ∫ χ, ‖addL1FourierTransform m φ χ‖ ^ 2 ∂ν = 0 := by
      have : ν = 0 := Measure.measure_univ_eq_zero.mp h_univ0; simp [this]
    have hφ_pos : 0 < ‖ccToLp m φ‖ := by
      rw [norm_pos_iff]
      intro h0
      apply hφ
      rw [addL1FourierTransform_apply]
      refine integral_eq_zero_of_ae ?_
      filter_upwards [coeFn_ccToLp m φ, Lp.coeFn_zero ℂ 2 m] with x hx1 hx2
      have hfx : φ x = 0 := by rw [← hx1, h0, hx2]; rfl
      simp [hfx]
    exact (sq_pos_of_pos hφ_pos).ne' (hsq.symm.trans hzero)⟩
  exact { }

end DualHaar

end MeasureTheory

end
