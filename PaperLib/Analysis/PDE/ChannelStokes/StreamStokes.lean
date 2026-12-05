module

public import PaperLib.Analysis.PDE.ChannelStokes.StreamBiharmonic
public import PaperLib.Analysis.PDE.ChannelStokes.StreamReconstruction

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Global Weak Channel Stokes Existence via Clamped Biharmonic Modes

This module builds on `PaperLib.Analysis.PDE.ChannelStokes.StreamBiharmonic` and
`PaperLib.Analysis.PDE.ChannelStokes.StreamReconstruction` to establish:

* `exists_stripH2Solenoidal_of_biharmonic_rhs`: global existence of `H²(S; ℝ²) ∩ H₀¹(S; ℝ²)`
  solenoidal solutions to the weak channel Stokes problem on `S = ℝ × (-1, 1)` for arbitrary
  `L²(S; ℝ²)` forcing, together with a universal `H²` energy bound.
-/

@[expose] public section

noncomputable section

open Bornology Filter MeasureTheory Metric Set TopologicalSpace intervalIntegral
open scoped ComplexConjugate ContDiff Distributions ENNReal InnerProductSpace NNReal Topology

namespace TauCeti.PDE.ChannelStokes

open PaperLib.Analysis.PDE.ChannelStokes

/-! ### Private Cross-Sectional, Conjugation, and Sobolev Helpers -/

private abbrev I1 : Set ℝ := Set.Icc (-1 : ℝ) 1

private abbrev O1 : Set ℝ := Set.Ioo (-1 : ℝ) 1

private abbrev Ioo1 : Opens ℝ := ⟨O1, isOpen_Ioo⟩

private abbrev μY : Measure ℝ := volume.restrict O1

private abbrev μStrip : Measure (EuclideanSpace ℝ (Fin 2)) :=
  volume.restrict (channelStrip : Set (EuclideanSpace ℝ (Fin 2)))

private lemma neg_one_le_one : (-1 : ℝ) ≤ 1 := by norm_num

private lemma intervalIntegral_congr_Ioo {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : ℝ → E} (h : ∀ y ∈ O1, f y = g y) :
    ∫ y in (-1 : ℝ)..1, f y = ∫ y in (-1 : ℝ)..1, g y := by
  rw [intervalIntegral.integral_of_le neg_one_le_one,
    intervalIntegral.integral_of_le neg_one_le_one,
    MeasureTheory.integral_Ioc_eq_integral_Ioo, MeasureTheory.integral_Ioc_eq_integral_Ioo]
  exact setIntegral_congr_fun measurableSet_Ioo h

private lemma intervalIntegral_congr_ae_Ioo {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : ℝ → E} (h : f =ᵐ[μY] g) :
    ∫ y in (-1 : ℝ)..1, f y = ∫ y in (-1 : ℝ)..1, g y := by
  rw [intervalIntegral.integral_of_le neg_one_le_one,
    intervalIntegral.integral_of_le neg_one_le_one,
    MeasureTheory.integral_Ioc_eq_integral_Ioo, MeasureTheory.integral_Ioc_eq_integral_Ioo]
  exact integral_congr_ae h

private lemma integrable_norm_sq_of_isInL2 {f : ℝ → ℂ} (hf : TauCeti.IsInL2Interval (-1) 1 f) :
    IntervalIntegrable (fun y ↦ ‖f y‖ ^ 2) volume (-1) 1 :=
  (intervalIntegrable_iff_integrableOn_Ioo_of_le neg_one_le_one).2
    (TauCeti.isInL2Interval_iff_integrableOn_norm_sq.1 hf).2

private lemma intervalIntegrable_mul_of_isInL2 {f g : ℝ → ℂ}
    (hf : TauCeti.IsInL2Interval (-1) 1 f) (hg : TauCeti.IsInL2Interval (-1) 1 g) :
    IntervalIntegrable (fun y ↦ f y * g y) volume (-1) 1 := by
  simpa only [star_star] using
    TauCeti.intervalIntegrable_mul_star_of_isInL2Interval neg_one_le_one hf hg.star

private lemma intervalIntegral_star_eq (f : ℝ → ℂ) :
    ∫ y in (-1 : ℝ)..1, star (f y) = star (∫ y in (-1 : ℝ)..1, f y) := by
  rw [intervalIntegral.integral_of_le neg_one_le_one,
    intervalIntegral.integral_of_le neg_one_le_one, Complex.star_def, integral_conj]

private lemma derivWithin_I1_eq_deriv_ae (u : ℝ → ℂ) :
    derivWithin u I1 =ᵐ[μY] deriv u := by
  rw [EventuallyEq, ae_restrict_iff' measurableSet_Ioo]
  exact Eventually.of_forall fun y hy ↦ derivWithin_of_mem_nhds
    (Filter.mem_of_superset (Ioo_mem_nhds hy.1 hy.2) Ioo_subset_Icc_self)

private lemma deriv_derivWithin_I1_eq_deriv2_ae (u : ℝ → ℂ) :
    deriv (derivWithin u I1) =ᵐ[μY] deriv (deriv u) := by
  rw [EventuallyEq, ae_restrict_iff' measurableSet_Ioo]
  exact Eventually.of_forall fun y hy ↦ Filter.EventuallyEq.deriv_eq <|
    Filter.eventually_of_mem (Ioo_mem_nhds hy.1 hy.2) fun t ht ↦
      derivWithin_of_mem_nhds (Filter.mem_of_superset (Ioo_mem_nhds ht.1 ht.2) Ioo_subset_Icc_self)

private lemma deriv2Within_I1_eq_deriv2_ae (u : ℝ → ℂ) :
    derivWithin (derivWithin u I1) I1 =ᵐ[μY] deriv (deriv u) :=
  (derivWithin_I1_eq_deriv_ae _).trans (deriv_derivWithin_I1_eq_deriv2_ae u)

private lemma deriv_deriv2Within_I1_eq_deriv3_ae (u : ℝ → ℂ) :
    deriv (derivWithin (derivWithin u I1) I1) =ᵐ[μY] deriv (deriv (deriv u)) := by
  rw [EventuallyEq, ae_restrict_iff' measurableSet_Ioo]
  exact Eventually.of_forall fun y hy ↦ Filter.EventuallyEq.deriv_eq <|
    Filter.eventually_of_mem (Ioo_mem_nhds hy.1 hy.2) fun t ht ↦ by
      rw [derivWithin_of_mem_nhds
        (Filter.mem_of_superset (Ioo_mem_nhds ht.1 ht.2) Ioo_subset_Icc_self)]
      exact Filter.EventuallyEq.deriv_eq <|
        Filter.eventually_of_mem (Ioo_mem_nhds ht.1 ht.2) fun s hs ↦
          derivWithin_of_mem_nhds
            (Filter.mem_of_superset (Ioo_mem_nhds hs.1 hs.2) Ioo_subset_Icc_self)

private lemma deriv_star_ae_of_isInH1 {u : ℝ → ℂ} (hu : TauCeti.IsInH1Interval (-1) 1 u) :
    deriv (fun y ↦ star (u y)) =ᵐ[μY] fun y ↦ star (deriv u y) := by
  rw [EventuallyEq, ae_restrict_iff' measurableSet_Ioo]
  filter_upwards [hu.ae_hasDerivAt neg_one_le_one] with y hy hyI
  have hI : y ∈ uIoc (-1 : ℝ) 1 := by rw [uIoc_of_le neg_one_le_one]; exact Ioo_subset_Ioc_self hyI
  exact (by simpa only [Function.comp_def, ContinuousLinearEquiv.coe_coe, Complex.conjCLE_apply,
    Complex.star_def] using
    Complex.conjCLE.hasFDerivAt.comp_hasDerivAt y (hy hI) :
    HasDerivAt (fun t ↦ star (u t)) (star (deriv u y)) y).deriv

private lemma eqOn_I1_of_ae {f g : ℝ → ℂ} (hf : ContinuousOn f I1) (hg : ContinuousOn g I1)
    (hae : f =ᵐ[μY] g) : EqOn f g I1 := by
  have h := hae
  dsimp only [μY, O1] at h
  rw [Measure.restrict_congr_set Ioo_ae_eq_Icc] at h
  exact Measure.eqOn_Icc_of_ae_eq volume (by norm_num) h hf hg

private lemma deriv_eq_ae_of_h1_ae {u v : ℝ → ℂ}
    (hu : TauCeti.IsInH1Interval (-1) 1 u) (hv : TauCeti.IsInH1Interval (-1) 1 v)
    (hae : u =ᵐ[μY] v) : deriv u =ᵐ[μY] deriv v := by
  have hOn := eqOn_I1_of_ae (TauCeti.isInH1Interval_iff.1 hu).1
    (TauCeti.isInH1Interval_iff.1 hv).1 hae
  rw [EventuallyEq, ae_restrict_iff' measurableSet_Ioo]
  exact Eventually.of_forall fun y hy ↦ Filter.EventuallyEq.deriv_eq <|
    Filter.eventually_of_mem (Ioo_mem_nhds hy.1 hy.2) fun t ht ↦
      hOn (Ioo_subset_Icc_self ht)

private def h2ZeroStar (u : H2ZeroComplex) : H2ZeroComplex :=
  ⟨fun y ↦ star (u.1 y), u.2.star, fun y hy ↦ by simp [u.3 y hy]⟩

private lemma deriv_h2ZeroStar_ae (u : H2ZeroComplex) :
    deriv (h2ZeroStar u).1 =ᵐ[μY] fun y ↦ star (deriv u.1 y) :=
  deriv_star_ae_of_isInH1 u.2.isInH2Interval.1

private lemma deriv2_h2ZeroStar_ae (u : H2ZeroComplex) :
    deriv (deriv (h2ZeroStar u).1) =ᵐ[μY] fun y ↦ star (deriv (deriv u.1) y) := by
  have h2 := deriv_star_ae_of_isInH1 u.2.isInH2Interval.isInH1Interval_derivWithin
  have hcongr : derivWithin (h2ZeroStar u).1 I1 =ᵐ[μY] fun y ↦ star (derivWithin u.1 I1 y) := by
    filter_upwards [derivWithin_I1_eq_deriv_ae (h2ZeroStar u).1,
      deriv_h2ZeroStar_ae u, derivWithin_I1_eq_deriv_ae u.1] with y h1 h2' h3
    rw [h1, h2', h3]
  have hd_eq := deriv_eq_ae_of_h1_ae
    (h2ZeroStar u).2.isInH2Interval.isInH1Interval_derivWithin
    u.2.isInH2Interval.isInH1Interval_derivWithin.star hcongr
  filter_upwards [deriv_derivWithin_I1_eq_deriv2_ae (h2ZeroStar u).1, hd_eq, h2,
    deriv_derivWithin_I1_eq_deriv2_ae u.1] with y ha hb hc hd
  rw [← ha, hb, hc, hd]

private lemma deriv3_l2_of_h3 {u : ℝ → ℂ} (hu : IsInH3ZeroInterval u) :
    TauCeti.IsInL2Interval (-1) 1 (deriv (deriv (deriv u))) :=
  (TauCeti.isInL2Interval_iff.2 hu.1.2.memLp_deriv).congr_ae
    (deriv_deriv2Within_I1_eq_deriv3_ae u)

private lemma lp_norm_sq_eq_integral' {α E : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] (f : Lp E 2 μ) :
    ‖f‖ ^ 2 = ∫ x, ‖f x‖ ^ 2 ∂μ := by
  rw [Lp.norm_def, eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num)
    (Lp.aestronglyMeasurable f)]
  simp only [ENNReal.toReal_ofNat, one_div]
  rw [← ENNReal.toReal_rpow, ← Real.rpow_natCast, ← Real.rpow_mul ENNReal.toReal_nonneg,
    Nat.cast_ofNat, show (2 : ℝ)⁻¹ * 2 = 1 from by norm_num, Real.rpow_one]
  rw [integral_eq_lintegral_of_nonneg_ae (.of_forall fun _ ↦ sq_nonneg _)
    ((Lp.aestronglyMeasurable f).norm.pow 2)]
  congr 1
  refine lintegral_congr_ae (.of_forall fun p ↦ ?_)
  dsimp only
  rw [ENNReal.rpow_two, ← eNorm_norm, Real.eNorm_eq_ofReal (norm_nonneg _),
    ← ENNReal.ofReal_pow (norm_nonneg _)]

private lemma crossSectionL2_norm_sq (f : CrossSectionL2) :
    ‖f‖ ^ 2 = ∫ y in (-1 : ℝ)..1, ‖(f : ℝ → ℂ) y‖ ^ 2 := by
  rw [lp_norm_sq_eq_integral', intervalIntegral.integral_of_le neg_one_le_one,
    integral_Ioc_eq_integral_Ioo]

private lemma crossSectionL2_inner_eq (f g : CrossSectionL2) :
    ⟪f, g⟫_ℂ = ∫ y in (-1 : ℝ)..1, star ((f : ℝ → ℂ) y) * (g : ℝ → ℂ) y := by
  rw [MeasureTheory.L2.inner_def, intervalIntegral.integral_of_le neg_one_le_one,
    integral_Ioc_eq_integral_Ioo]
  refine integral_congr_ae (.of_forall fun y ↦ ?_)
  dsimp only
  rw [RCLike.inner_apply', Complex.star_def]

private def crossL2OfMemLp {f : ℝ → ℂ} (hf : TauCeti.IsInL2Interval (-1) 1 f) : CrossSectionL2 :=
  (TauCeti.isInL2Interval_iff.1 hf).toLp f

private lemma coeFn_crossL2OfMemLp {f : ℝ → ℂ} (hf : TauCeti.IsInL2Interval (-1) 1 f) :
    (crossL2OfMemLp hf : ℝ → ℂ) =ᵐ[μY] f :=
  (TauCeti.isInL2Interval_iff.1 hf).coeFn_toLp

private lemma norm_sq_crossL2OfMemLp {f : ℝ → ℂ} (hf : TauCeti.IsInL2Interval (-1) 1 f) :
    ‖crossL2OfMemLp hf‖ ^ 2 = ∫ y in (-1 : ℝ)..1, ‖f y‖ ^ 2 := by
  rw [crossSectionL2_norm_sq, intervalIntegral.integral_of_le neg_one_le_one,
    intervalIntegral.integral_of_le neg_one_le_one, integral_Ioc_eq_integral_Ioo,
    integral_Ioc_eq_integral_Ioo]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_crossL2OfMemLp hf] with y hy
  rw [hy]

private lemma intervalIntegral_norm_sq_h2ZeroToCrossL2 (φ : H2ZeroComplex) :
    ‖h2ZeroToCrossL2 φ‖ ^ 2 = ∫ y in (-1 : ℝ)..1, ‖φ.1 y‖ ^ 2 := by
  rw [crossSectionL2_norm_sq, intervalIntegral.integral_of_le neg_one_le_one,
    intervalIntegral.integral_of_le neg_one_le_one, integral_Ioc_eq_integral_Ioo,
    integral_Ioc_eq_integral_Ioo]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_h2ZeroToCrossL2 φ] with y hy
  rw [hy]

private lemma conjCrossL2_inner (f g : CrossSectionL2) :
    ⟪conjCrossL2 f, g⟫_ℂ = ∫ y in (-1 : ℝ)..1, (f : ℝ → ℂ) y * (g : ℝ → ℂ) y := by
  rw [crossSectionL2_inner_eq]
  refine intervalIntegral_congr_ae_Ioo ?_
  filter_upwards [coeFn_conjCrossL2 f] with y hy
  rw [hy, star_star]

private lemma deriv2_sub_ae (u v : H2ZeroComplex) :
    deriv (deriv (u - v).1) =ᵐ[μY] deriv (deriv u.1) - deriv (deriv v.1) := by
  have h1 : derivWithin (u - v).1 I1 =ᵐ[μY] derivWithin u.1 I1 - derivWithin v.1 I1 := by
    filter_upwards [derivWithin_I1_eq_deriv_ae (u - v).1,
      deriv_sub_ae_on_Ioo u.2.isInH2Interval.1 v.2.isInH2Interval.1,
      derivWithin_I1_eq_deriv_ae u.1, derivWithin_I1_eq_deriv_ae v.1] with y ha hb hc hd
    change derivWithin (u.1 - v.1) I1 y = derivWithin u.1 I1 y - derivWithin v.1 I1 y
    have ha' : derivWithin (u.1 - v.1) I1 y = deriv (u.1 - v.1) y := ha
    rw [ha', hb, Pi.sub_apply, hc, hd]
  have h2 := deriv_eq_ae_of_h1_ae (u - v).2.isInH2Interval.isInH1Interval_derivWithin
    (u.2.isInH2Interval.isInH1Interval_derivWithin.sub
      v.2.isInH2Interval.isInH1Interval_derivWithin) h1
  filter_upwards [deriv_derivWithin_I1_eq_deriv2_ae (u - v).1, h2,
    deriv_sub_ae_on_Ioo u.2.isInH2Interval.isInH1Interval_derivWithin
      v.2.isInH2Interval.isInH1Interval_derivWithin,
    deriv_derivWithin_I1_eq_deriv2_ae u.1,
    deriv_derivWithin_I1_eq_deriv2_ae v.1] with y ha hb hc hd he
  change deriv (deriv (u.1 - v.1)) y = deriv (deriv u.1) y - deriv (deriv v.1) y
  have ha' : deriv (derivWithin (u.1 - v.1) I1) y = deriv (deriv (u.1 - v.1)) y := ha
  have hb' : deriv (derivWithin (u.1 - v.1) I1) y =
      deriv (derivWithin u.1 I1 - derivWithin v.1 I1) y := hb
  have hc' : deriv (derivWithin u.1 I1 - derivWithin v.1 I1) y =
      deriv (derivWithin u.1 I1) y - deriv (derivWithin v.1 I1) y := hc
  rw [← ha', hb', hc', hd, he]

private noncomputable def derivCrossL2 : H2ZeroComplex →L[ℂ] CrossSectionL2 :=
  LinearMap.mkContinuous
    ({ toFun := fun u ↦
         crossL2OfMemLp (TauCeti.isInL2Interval_iff.2 u.2.isInH2Interval.1.memLp_deriv)
       map_add' := fun u v ↦ by
         apply Lp.ext
         filter_upwards [coeFn_crossL2OfMemLp _,
           Lp.coeFn_add (crossL2OfMemLp _) (crossL2OfMemLp _),
           coeFn_crossL2OfMemLp (TauCeti.isInL2Interval_iff.2 u.2.isInH2Interval.1.memLp_deriv),
           coeFn_crossL2OfMemLp (TauCeti.isInL2Interval_iff.2 v.2.isInH2Interval.1.memLp_deriv),
           deriv_add_ae_on_Ioo u.2.isInH2Interval.1 v.2.isInH2Interval.1] with y h1 h2 h3 h4 hd
         rw [h1, h2, Pi.add_apply, h3, h4]
         exact hd
       map_smul' := fun c u ↦ by
         apply Lp.ext
         filter_upwards [coeFn_crossL2OfMemLp _, Lp.coeFn_smul c (crossL2OfMemLp _),
           coeFn_crossL2OfMemLp (TauCeti.isInL2Interval_iff.2 u.2.isInH2Interval.1.memLp_deriv),
           deriv_smul_ae_on_Ioo c u.2.isInH2Interval.1] with y h1 h2 h3 hd
         rw [h1, RingHom.id_apply, h2, Pi.smul_apply, h3]
         exact hd } : H2ZeroComplex →ₗ[ℂ] CrossSectionL2)
    1 fun u ↦ by
      rw [one_mul, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)]
      change ‖crossL2OfMemLp (TauCeti.isInL2Interval_iff.2 u.2.isInH2Interval.1.memLp_deriv)‖ ^ 2 ≤
        ‖u‖ ^ 2
      rw [norm_sq_crossL2OfMemLp, h2ZeroComplex_norm_sq_apply]
      exact integral_deriv_sq_le_integral_deriv2_sq_of_h2Zero u.2

private lemma coeFn_derivCrossL2 (u : H2ZeroComplex) :
    (derivCrossL2 u : ℝ → ℂ) =ᵐ[μY] deriv u.1 :=
  coeFn_crossL2OfMemLp (TauCeti.isInL2Interval_iff.2 u.2.isInH2Interval.1.memLp_deriv)

/-! ### Global Weak Channel Stokes Solver -/

section WeakChannelStokesSolver

private lemma testFun_isInL2 (ψ : 𝓓(Ioo1, ℝ)) :
    TauCeti.IsInL2Interval (-1) 1 (fun y : ℝ ↦ (ψ y : ℂ)) :=
  TauCeti.isInL2Interval_of_continuousOn
    (Complex.continuous_ofReal.comp ψ.contDiff.continuous).continuousOn

private noncomputable def biharmonicTestMode (ψ : 𝓓(Ioo1, ℝ)) (ξ : ℝ) : H2ZeroComplex :=
  Classical.choose (existsUnique_clamped_biharmonic ξ
    (l2ToHMinusOne (fun y : ℝ ↦ (ψ y : ℂ)) (testFun_isInL2 ψ))).exists

private lemma biharmonicTestMode_eq (ψ : 𝓓(Ioo1, ℝ)) (ξ : ℝ) (v : H2ZeroComplex) :
    ∫ y in (-1 : ℝ)..1,
        (deriv (deriv (biharmonicTestMode ψ ξ).1) y * deriv (deriv v.1) y +
          2 * (ξ : ℂ) ^ 2 * (deriv (biharmonicTestMode ψ ξ).1 y * deriv v.1 y) +
          (ξ : ℂ) ^ 4 * ((biharmonicTestMode ψ ξ).1 y * v.1 y)) =
      ∫ y in (-1 : ℝ)..1, (ψ y : ℂ) * v.1 y := by
  have h := (Classical.choose_spec (existsUnique_clamped_biharmonic ξ
    (l2ToHMinusOne (fun y : ℝ ↦ (ψ y : ℂ)) (testFun_isInL2 ψ))).exists).2 v
  rwa [l2ToHMinusOne_apply, h2ZeroToH1ZeroL_apply_val] at h

private lemma biharmonicTestMode_continuous (ψ : 𝓓(Ioo1, ℝ)) :
    Continuous (biharmonicTestMode ψ) := by
  rw [continuous_iff_continuousAt]
  intro ξ₀
  let w₀ := biharmonicTestMode ψ ξ₀
  have hbound : ∀ ξ : ℝ,
      ‖biharmonicTestMode ψ ξ - w₀‖ ≤
        (2 * ‖(ξ₀ : ℂ) ^ 2 - (ξ : ℂ) ^ 2‖ + 2 * ‖(ξ₀ : ℂ) ^ 4 - (ξ : ℂ) ^ 4‖) * ‖w₀‖ := by
    intro ξ
    let w := biharmonicTestMode ψ ξ
    let c₂ : ℂ := -(2 * ((ξ₀ : ℂ) ^ 2 - (ξ : ℂ) ^ 2))
    let c₄ : ℂ := (ξ₀ : ℂ) ^ 4 - (ξ : ℂ) ^ 4
    let d₁ : HMinusOneComplex := derivL2ToHMinusOne (deriv w₀.1)
      (TauCeti.isInL2Interval_iff.2 w₀.2.isInH2Interval.1.memLp_deriv)
    let d₀ : HMinusOneComplex := l2ToHMinusOne w₀.1 w₀.2.isInH2Interval.1.isInL2Interval
    let hdiff : HMinusOneComplex := c₂ • d₁ + c₄ • d₀
    have hsol_diff : ∀ v : H2ZeroComplex,
        ∫ y in (-1 : ℝ)..1,
            (deriv (deriv (w - w₀).1) y * deriv (deriv v.1) y +
              2 * (ξ : ℂ) ^ 2 * (deriv (w - w₀).1 y * deriv v.1 y) +
              (ξ : ℂ) ^ 4 * ((w - w₀).1 y * v.1 y)) =
          hdiff (h2ZeroToH1ZeroL v) := by
      intro v
      have iw2 := intervalIntegrable_mul_of_isInL2 w.2.isInH2Interval.isInL2Interval_deriv2
        v.2.isInH2Interval.isInL2Interval_deriv2
      have iw1 := intervalIntegrable_mul_of_isInL2
        (TauCeti.isInL2Interval_iff.2 w.2.isInH2Interval.1.memLp_deriv)
        (TauCeti.isInL2Interval_iff.2 v.2.isInH2Interval.1.memLp_deriv)
      have iw0 := intervalIntegrable_mul_of_isInL2 w.2.isInH2Interval.1.isInL2Interval
        v.2.isInH2Interval.1.isInL2Interval
      have iw02 := intervalIntegrable_mul_of_isInL2 w₀.2.isInH2Interval.isInL2Interval_deriv2
        v.2.isInH2Interval.isInL2Interval_deriv2
      have iw01 := intervalIntegrable_mul_of_isInL2
        (TauCeti.isInL2Interval_iff.2 w₀.2.isInH2Interval.1.memLp_deriv)
        (TauCeti.isInL2Interval_iff.2 v.2.isInH2Interval.1.memLp_deriv)
      have iw00 := intervalIntegrable_mul_of_isInL2 w₀.2.isInH2Interval.1.isInL2Interval
        v.2.isInH2Interval.1.isInL2Interval
      have hae : (fun y ↦
            deriv (deriv (w - w₀).1) y * deriv (deriv v.1) y +
              2 * (ξ : ℂ) ^ 2 * (deriv (w - w₀).1 y * deriv v.1 y) +
              (ξ : ℂ) ^ 4 * ((w - w₀).1 y * v.1 y)) =ᵐ[μY]
          fun y ↦
            (deriv (deriv w.1) y * deriv (deriv v.1) y +
              2 * (ξ : ℂ) ^ 2 * (deriv w.1 y * deriv v.1 y) +
              (ξ : ℂ) ^ 4 * (w.1 y * v.1 y)) -
            (deriv (deriv w₀.1) y * deriv (deriv v.1) y +
              2 * (ξ₀ : ℂ) ^ 2 * (deriv w₀.1 y * deriv v.1 y) +
              (ξ₀ : ℂ) ^ 4 * (w₀.1 y * v.1 y)) +
            (2 * ((ξ₀ : ℂ) ^ 2 - (ξ : ℂ) ^ 2) * (deriv w₀.1 y * deriv v.1 y) +
              ((ξ₀ : ℂ) ^ 4 - (ξ : ℂ) ^ 4) * (w₀.1 y * v.1 y)) := by
        filter_upwards [deriv2_sub_ae w w₀,
          deriv_sub_ae_on_Ioo w.2.isInH2Interval.1 w₀.2.isInH2Interval.1] with y hd2 hd1
        have h0 : (w - w₀).1 y = w.1 y - w₀.1 y := rfl
        have hd1' : deriv (w - w₀).1 y = deriv w.1 y - deriv w₀.1 y := hd1
        rw [hd2, hd1', Pi.sub_apply, h0]; ring
      have iA := (iw2.add (iw1.const_mul (2 * (ξ : ℂ) ^ 2))).add (iw0.const_mul ((ξ : ℂ) ^ 4))
      have iB :=
        (iw02.add (iw01.const_mul (2 * (ξ₀ : ℂ) ^ 2))).add (iw00.const_mul ((ξ₀ : ℂ) ^ 4))
      have iC := (iw01.const_mul (2 * ((ξ₀ : ℂ) ^ 2 - (ξ : ℂ) ^ 2))).add
        (iw00.const_mul ((ξ₀ : ℂ) ^ 4 - (ξ : ℂ) ^ 4))
      rw [intervalIntegral_congr_ae_Ioo hae, intervalIntegral.integral_add (iA.sub iB) iC,
        intervalIntegral.integral_sub iA iB, biharmonicTestMode_eq ψ ξ v,
        biharmonicTestMode_eq ψ ξ₀ v, sub_self, zero_add,
        intervalIntegral.integral_add (iw01.const_mul (2 * ((ξ₀ : ℂ) ^ 2 - (ξ : ℂ) ^ 2)))
          (iw00.const_mul ((ξ₀ : ℂ) ^ 4 - (ξ : ℂ) ^ 4)),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
      have hd_app : hdiff (h2ZeroToH1ZeroL v) =
          c₂ * d₁ (h2ZeroToH1ZeroL v) + c₄ * d₀ (h2ZeroToH1ZeroL v) := rfl
      have hd₁ : d₁ (h2ZeroToH1ZeroL v) =
          -(∫ y in (-1 : ℝ)..1, deriv w₀.1 y * deriv v.1 y) := by
        rw [derivL2ToHMinusOne_apply, h2ZeroToH1ZeroL_apply_val]
      have hd₀ : d₀ (h2ZeroToH1ZeroL v) = ∫ y in (-1 : ℝ)..1, w₀.1 y * v.1 y := by
        rw [l2ToHMinusOne_apply, h2ZeroToH1ZeroL_apply_val]
      rw [hd_app, hd₁, hd₀]
      simp only [c₂, c₄]; ring
    have hest := biharmonic_apriori_estimate ξ hdiff hsol_diff
    have hlow : ‖w - w₀‖ ^ 2 ≤ ‖hdiff‖ ^ 2 := by
      have i2 := integrable_norm_sq_of_isInL2 (w - w₀).2.isInH2Interval.isInL2Interval_deriv2
      have i1 := integrable_norm_sq_of_isInL2
        (TauCeti.isInL2Interval_iff.2 (w - w₀).2.isInH2Interval.1.memLp_deriv)
      have i0 := integrable_norm_sq_of_isInL2 (w - w₀).2.isInH2Interval.1.isInL2Interval
      rw [h2ZeroComplex_norm_sq_apply]
      rw [intervalIntegral.integral_add (i2.add (i1.const_mul _)) (i0.const_mul _),
        intervalIntegral.integral_add i2 (i1.const_mul _)] at hest
      have nn1 : 0 ≤ ∫ y in (-1 : ℝ)..1, 2 * ξ ^ 2 * ‖deriv (w - w₀).1 y‖ ^ 2 :=
        intervalIntegral.integral_nonneg neg_one_le_one fun _ _ ↦ by positivity
      have nn0 : 0 ≤ ∫ y in (-1 : ℝ)..1, ξ ^ 4 * ‖(w - w₀).1 y‖ ^ 2 :=
        intervalIntegral.integral_nonneg neg_one_le_one fun _ _ ↦ by positivity
      linarith only [hest, nn1, nn0]
    have hnorm_le : ‖w - w₀‖ ≤ ‖hdiff‖ := by
      nlinarith only [hlow, norm_nonneg (w - w₀), norm_nonneg hdiff]
    have h1 : ‖d₁‖ ≤ ‖w₀‖ := by
      refine (norm_derivL2ToHMinusOne_le _ _).trans ?_
      rw [← Real.sqrt_sq (norm_nonneg w₀), h2ZeroComplex_norm_sq_apply]
      exact Real.sqrt_le_sqrt (integral_deriv_sq_le_integral_deriv2_sq_of_h2Zero w₀.2)
    have h0 : ‖d₀‖ ≤ 2 * ‖w₀‖ := by
      refine (norm_l2ToHMinusOne_le _ _).trans ?_
      rw [← Real.sqrt_sq (norm_nonneg w₀), h2ZeroComplex_norm_sq_apply]
      gcongr
      exact integral_norm_sq_le_integral_deriv2_sq_of_h2Zero w₀.2
    have hhd : ‖hdiff‖ ≤
        (2 * ‖(ξ₀ : ℂ) ^ 2 - (ξ : ℂ) ^ 2‖ + 2 * ‖(ξ₀ : ℂ) ^ 4 - (ξ : ℂ) ^ 4‖) * ‖w₀‖ := by
      have htri : ‖hdiff‖ ≤ ‖c₂‖ * ‖d₁‖ + ‖c₄‖ * ‖d₀‖ := by
        calc ‖hdiff‖ = ‖c₂ • d₁ + c₄ • d₀‖ := rfl
          _ ≤ ‖c₂ • d₁‖ + ‖c₄ • d₀‖ := norm_add_le _ _
          _ = ‖c₂‖ * ‖d₁‖ + ‖c₄‖ * ‖d₀‖ := by rw [norm_smul, norm_smul]
      have hc2_n : ‖c₂‖ = 2 * ‖(ξ₀ : ℂ) ^ 2 - (ξ : ℂ) ^ 2‖ := by
        simp only [c₂, norm_neg, norm_mul, show (‖(2 : ℂ)‖ : ℝ) = 2 from by norm_num]
      rw [hc2_n] at htri
      have hmul1 : 2 * ‖(ξ₀ : ℂ) ^ 2 - (ξ : ℂ) ^ 2‖ * ‖d₁‖ ≤
          2 * ‖(ξ₀ : ℂ) ^ 2 - (ξ : ℂ) ^ 2‖ * ‖w₀‖ :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
      have hmul2 : ‖c₄‖ * ‖d₀‖ ≤ ‖c₄‖ * (2 * ‖w₀‖) :=
        mul_le_mul_of_nonneg_left h0 (norm_nonneg _)
      dsimp only [c₄] at hmul2
      linarith only [htri, hmul1, hmul2]
    exact hnorm_le.trans hhd
  refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun _ ↦ norm_nonneg _) hbound ?_)
  have hc : Continuous (fun ξ : ℝ ↦
      (2 * ‖(ξ₀ : ℂ) ^ 2 - (ξ : ℂ) ^ 2‖ + 2 * ‖(ξ₀ : ℂ) ^ 4 - (ξ : ℂ) ^ 4‖) * ‖w₀‖) := by
    fun_prop
  simpa only [sub_self, norm_zero, mul_zero, add_zero, zero_mul] using
    (hc.continuousAt (x := ξ₀)).tendsto

private noncomputable def biharmonicRhsFunctional (F₀ F₁ : Lp ℝ 2 μStrip) (ξ : ℝ) :
    HMinusOneComplex :=
  let G₀ := stripRealFourierLI F₀ ξ
  let G₁ := stripRealFourierLI F₁ ξ
  l2ToHMinusOne (fun y ↦ Complex.I * (ξ : ℂ) * (G₁ : ℝ → ℂ) y)
      ((TauCeti.isInL2Interval_iff.2 (Lp.memLp G₁)).const_smul _) -
    derivL2ToHMinusOne (G₀ : ℝ → ℂ) (TauCeti.isInL2Interval_iff.2 (Lp.memLp G₀))

private lemma biharmonicRhsFunctional_apply (F₀ F₁ : Lp ℝ 2 μStrip) (ξ : ℝ)
    (v : H2ZeroComplex) :
    biharmonicRhsFunctional F₀ F₁ ξ (h2ZeroToH1ZeroL v) =
      ∫ y in (-1 : ℝ)..1,
        ((stripRealFourierLI F₀ ξ : ℝ → ℂ) y * deriv v.1 y +
          Complex.I * (ξ : ℂ) * (stripRealFourierLI F₁ ξ : ℝ → ℂ) y * v.1 y) := by
  let G₀ := stripRealFourierLI F₀ ξ
  let G₁ := stripRealFourierLI F₁ ξ
  change l2ToHMinusOne (fun y ↦ Complex.I * (ξ : ℂ) * (G₁ : ℝ → ℂ) y) _ (h2ZeroToH1ZeroL v) -
    derivL2ToHMinusOne (G₀ : ℝ → ℂ) _ (h2ZeroToH1ZeroL v) = _
  have i0 := intervalIntegrable_mul_of_isInL2
    (TauCeti.isInL2Interval_iff.2 (Lp.memLp G₀))
    (TauCeti.isInL2Interval_iff.2 v.2.isInH2Interval.1.memLp_deriv)
  have i1 : IntervalIntegrable
      (fun y ↦ Complex.I * (ξ : ℂ) * (G₁ : ℝ → ℂ) y * v.1 y) volume (-1) 1 := by
    simpa only [mul_assoc] using
      (intervalIntegrable_mul_of_isInL2
        (TauCeti.isInL2Interval_iff.2 (Lp.memLp G₁))
        v.2.isInH2Interval.1.isInL2Interval).const_mul (Complex.I * (ξ : ℂ))
  rw [l2ToHMinusOne_apply, derivL2ToHMinusOne_apply, h2ZeroToH1ZeroL_apply_val, sub_neg_eq_add,
    ← intervalIntegral.integral_add i1 i0]
  exact intervalIntegral_congr_Ioo fun y _ ↦ by ring

private noncomputable def biharmonicSolMode (F₀ F₁ : Lp ℝ 2 μStrip) (ξ : ℝ) : H2ZeroComplex :=
  Classical.choose (existsUnique_clamped_biharmonic ξ (biharmonicRhsFunctional F₀ F₁ ξ)).exists

private lemma biharmonicSolMode_eq (F₀ F₁ : Lp ℝ 2 μStrip) (ξ : ℝ) (v : H2ZeroComplex) :
    ∫ y in (-1 : ℝ)..1,
        (deriv (deriv (biharmonicSolMode F₀ F₁ ξ).1) y * deriv (deriv v.1) y +
          2 * (ξ : ℂ) ^ 2 * (deriv (biharmonicSolMode F₀ F₁ ξ).1 y * deriv v.1 y) +
          (ξ : ℂ) ^ 4 * ((biharmonicSolMode F₀ F₁ ξ).1 y * v.1 y)) =
      ∫ y in (-1 : ℝ)..1,
        ((stripRealFourierLI F₀ ξ : ℝ → ℂ) y * deriv v.1 y +
          Complex.I * (ξ : ℂ) * (stripRealFourierLI F₁ ξ : ℝ → ℂ) y * v.1 y) := by
  have h := (Classical.choose_spec
    (existsUnique_clamped_biharmonic ξ (biharmonicRhsFunctional F₀ F₁ ξ)).exists).2 v
  exact h.trans (biharmonicRhsFunctional_apply F₀ F₁ ξ v)

private lemma biharmonicSolMode_meas (F₀ F₁ : Lp ℝ 2 μStrip) :
    AEStronglyMeasurable (fun ξ : ℝ ↦ h2ZeroToCrossL2 (biharmonicSolMode F₀ F₁ ξ)) volume := by
  refine aestronglyMeasurable_crossSectionL2_of_forall_inner_testCrossToL2 fun ψ ↦ ?_
  let w := biharmonicTestMode ψ
  let φ := biharmonicSolMode F₀ F₁
  let A : ℝ → CrossSectionL2 := fun ξ ↦ conjCrossL2 (derivCrossL2 (w ξ))
  let B : ℝ → CrossSectionL2 := fun ξ ↦
    conjCrossL2 ((Complex.I * (ξ : ℂ)) • h2ZeroToCrossL2 (w ξ))
  have hA_cont : Continuous A :=
    conjCrossL2.continuous.comp (derivCrossL2.continuous.comp (biharmonicTestMode_continuous ψ))
  have hB_cont : Continuous B := by
    have hsm : Continuous (fun ξ : ℝ ↦ (Complex.I * (ξ : ℂ)) • h2ZeroToCrossL2 (w ξ)) :=
      (continuous_const.mul Complex.continuous_ofReal).smul
        (h2ZeroToCrossL2.continuous.comp (biharmonicTestMode_continuous ψ))
    exact conjCrossL2.continuous.comp hsm
  have h_eq : (fun ξ : ℝ ↦ ⟪testCrossToL2 ψ, h2ZeroToCrossL2 (φ ξ)⟫_ℂ) =
      fun ξ : ℝ ↦ ⟪A ξ, stripRealFourierLI F₀ ξ⟫_ℂ + ⟪B ξ, stripRealFourierLI F₁ ξ⟫_ℂ := by
    ext ξ
    have hL : ⟪testCrossToL2 ψ, h2ZeroToCrossL2 (φ ξ)⟫_ℂ =
        ∫ y in (-1 : ℝ)..1, (ψ y : ℂ) * (φ ξ).1 y := by
      rw [crossSectionL2_inner_eq]
      refine intervalIntegral_congr_ae_Ioo ?_
      filter_upwards [coeFn_testCrossToL2 ψ, coeFn_h2ZeroToCrossL2 (φ ξ)] with y h1 h2
      rw [h1, h2, Complex.star_def, Complex.conj_ofReal]
    have hsymm : ∫ y in (-1 : ℝ)..1, (ψ y : ℂ) * (φ ξ).1 y =
        ∫ y in (-1 : ℝ)..1,
          ((stripRealFourierLI F₀ ξ : ℝ → ℂ) y * deriv (w ξ).1 y +
            Complex.I * (ξ : ℂ) * (stripRealFourierLI F₁ ξ : ℝ → ℂ) y * (w ξ).1 y) := by
      rw [← biharmonicTestMode_eq ψ ξ (φ ξ), ← biharmonicSolMode_eq F₀ F₁ ξ (w ξ)]
      exact intervalIntegral_congr_Ioo fun y _ ↦ by ring
    have hA_in : ⟪A ξ, stripRealFourierLI F₀ ξ⟫_ℂ =
        ∫ y in (-1 : ℝ)..1, deriv (w ξ).1 y * (stripRealFourierLI F₀ ξ : ℝ → ℂ) y := by
      rw [conjCrossL2_inner]
      refine intervalIntegral_congr_ae_Ioo ?_
      filter_upwards [coeFn_derivCrossL2 (w ξ)] with y hy; rw [hy]
    have hB_in : ⟪B ξ, stripRealFourierLI F₁ ξ⟫_ℂ =
        ∫ y in (-1 : ℝ)..1,
          (Complex.I * (ξ : ℂ) * (w ξ).1 y) * (stripRealFourierLI F₁ ξ : ℝ → ℂ) y := by
      rw [conjCrossL2_inner]
      refine intervalIntegral_congr_ae_Ioo ?_
      filter_upwards [Lp.coeFn_smul (Complex.I * (ξ : ℂ)) (h2ZeroToCrossL2 (w ξ)),
        coeFn_h2ZeroToCrossL2 (w ξ)] with y h1 h2
      rw [h1, Pi.smul_apply, smul_eq_mul, h2]
    have i0 := intervalIntegrable_mul_of_isInL2
      (TauCeti.isInL2Interval_iff.2 (w ξ).2.isInH2Interval.1.memLp_deriv)
      (TauCeti.isInL2Interval_iff.2 (Lp.memLp (stripRealFourierLI F₀ ξ)))
    have i1 : IntervalIntegrable
        (fun y ↦ Complex.I * (ξ : ℂ) * (w ξ).1 y * (stripRealFourierLI F₁ ξ : ℝ → ℂ) y)
        volume (-1) 1 := by
      simpa only [mul_assoc] using
        (intervalIntegrable_mul_of_isInL2 (w ξ).2.isInH2Interval.1.isInL2Interval
          (TauCeti.isInL2Interval_iff.2 (Lp.memLp (stripRealFourierLI F₁ ξ)))).const_mul
          (Complex.I * (ξ : ℂ))
    rw [hL, hsymm, hA_in, hB_in, ← intervalIntegral.integral_add i0 i1]
    exact intervalIntegral_congr_Ioo fun y _ ↦ by ring
  rw [h_eq]
  have hm0 : AEStronglyMeasurable (fun ξ : ℝ ↦ ⟪A ξ, stripRealFourierLI F₀ ξ⟫_ℂ) volume :=
    continuous_inner.comp_aestronglyMeasurable
      (hA_cont.aestronglyMeasurable.prodMk (Lp.aestronglyMeasurable (stripRealFourierLI F₀)))
  have hm1 : AEStronglyMeasurable (fun ξ : ℝ ↦ ⟪B ξ, stripRealFourierLI F₁ ξ⟫_ℂ) volume :=
    continuous_inner.comp_aestronglyMeasurable
      (hB_cont.aestronglyMeasurable.prodMk (Lp.aestronglyMeasurable (stripRealFourierLI F₁)))
  exact hm0.add hm1

private lemma biharmonicSolMode_conj (F₀ F₁ : Lp ℝ 2 μStrip) :
    ∀ᵐ ξ : ℝ ∂volume,
      conjCrossL2 (h2ZeroToCrossL2 (biharmonicSolMode F₀ F₁ (-ξ))) =
        h2ZeroToCrossL2 (biharmonicSolMode F₀ F₁ ξ) := by
  let φ := biharmonicSolMode F₀ F₁
  filter_upwards [conjCrossL2_stripRealFourierLI_ae F₀,
    conjCrossL2_stripRealFourierLI_ae F₁] with ξ hc₀ hc₁
  have hstar_sol : h2ZeroStar (φ (-ξ)) = φ ξ := by
    refine clamped_biharmonic_unique ξ (biharmonicRhsFunctional F₀ F₁ ξ) (fun v ↦ ?_)
      (fun v ↦ (biharmonicSolMode_eq F₀ F₁ ξ v).trans
        (biharmonicRhsFunctional_apply F₀ F₁ ξ v).symm)
    rw [biharmonicRhsFunctional_apply]
    have hs := congrArg star (biharmonicSolMode_eq F₀ F₁ (-ξ) (h2ZeroStar v))
    rw [← intervalIntegral_star_eq, ← intervalIntegral_star_eq] at hs
    have hL : ∫ y in (-1 : ℝ)..1,
          (deriv (deriv (h2ZeroStar (φ (-ξ))).1) y * deriv (deriv v.1) y +
            2 * (ξ : ℂ) ^ 2 * (deriv (h2ZeroStar (φ (-ξ))).1 y * deriv v.1 y) +
            (ξ : ℂ) ^ 4 * ((h2ZeroStar (φ (-ξ))).1 y * v.1 y)) =
        ∫ y in (-1 : ℝ)..1,
          star (deriv (deriv (φ (-ξ)).1) y * deriv (deriv (h2ZeroStar v).1) y +
            2 * ((-ξ : ℝ) : ℂ) ^ 2 * (deriv (φ (-ξ)).1 y * deriv (h2ZeroStar v).1 y) +
            ((-ξ : ℝ) : ℂ) ^ 4 * ((φ (-ξ)).1 y * (h2ZeroStar v).1 y)) := by
      refine intervalIntegral_congr_ae_Ioo ?_
      filter_upwards [deriv2_h2ZeroStar_ae (φ (-ξ)), deriv_h2ZeroStar_ae (φ (-ξ)),
        deriv2_h2ZeroStar_ae v, deriv_h2ZeroStar_ae v] with y ha hb hc hd
      have hv0 : (h2ZeroStar (φ (-ξ))).1 y = star ((φ (-ξ)).1 y) := rfl
      have hv1 : (h2ZeroStar v).1 y = star (v.1 y) := rfl
      rw [ha, hb, hc, hd, hv0, hv1]
      simp only [star_add, star_mul', map_pow, Complex.star_def, map_neg, Complex.conj_ofReal,
        Complex.conj_conj, Complex.ofReal_neg, star_ofNat]
      ring
    have hR : ∫ y in (-1 : ℝ)..1,
          star ((stripRealFourierLI F₀ (-ξ) : ℝ → ℂ) y * deriv (h2ZeroStar v).1 y +
            Complex.I * ((-ξ : ℝ) : ℂ) * (stripRealFourierLI F₁ (-ξ) : ℝ → ℂ) y *
              (h2ZeroStar v).1 y) =
        ∫ y in (-1 : ℝ)..1,
          ((stripRealFourierLI F₀ ξ : ℝ → ℂ) y * deriv v.1 y +
            Complex.I * (ξ : ℂ) * (stripRealFourierLI F₁ ξ : ℝ → ℂ) y * v.1 y) := by
      refine intervalIntegral_congr_ae_Ioo ?_
      filter_upwards [deriv_h2ZeroStar_ae v,
        coeFn_conjCrossL2 (stripRealFourierLI F₀ (-ξ)), Lp.ext_iff.1 hc₀,
        coeFn_conjCrossL2 (stripRealFourierLI F₁ (-ξ)), Lp.ext_iff.1 hc₁]
        with y hd hf0 h0 hf1 h1
      have hv1 : (h2ZeroStar v).1 y = star (v.1 y) := rfl
      have hs0 : star ((stripRealFourierLI F₀ (-ξ) : ℝ → ℂ) y) =
          (stripRealFourierLI F₀ ξ : ℝ → ℂ) y := by
        rw [← hf0, h0]
      have hs1 : star ((stripRealFourierLI F₁ (-ξ) : ℝ → ℂ) y) =
          (stripRealFourierLI F₁ ξ : ℝ → ℂ) y := by
        rw [← hf1, h1]
      have hIc : star (Complex.I * ((-ξ : ℝ) : ℂ)) = Complex.I * (ξ : ℂ) := by
        simp [Complex.conj_I]
      have hsm : star (Complex.I * ((-ξ : ℝ) : ℂ) * (stripRealFourierLI F₁ (-ξ) : ℝ → ℂ) y) =
          star ((stripRealFourierLI F₁ (-ξ) : ℝ → ℂ) y) * star (Complex.I * ((-ξ : ℝ) : ℂ)) :=
        star_mul _ _
      rw [hd, hv1, star_add, star_mul', star_mul', star_star, star_star, hs0, hsm, hs1, hIc]
      ring
    rw [hL, hs, hR]
  apply Lp.ext
  filter_upwards [coeFn_conjCrossL2 (h2ZeroToCrossL2 (φ (-ξ))),
    coeFn_h2ZeroToCrossL2 (φ (-ξ)), coeFn_h2ZeroToCrossL2 (φ ξ)] with y h1 h2 h3
  have hs : star ((φ (-ξ)).1 y) = (h2ZeroStar (φ (-ξ))).1 y := rfl
  rw [h1, h2, hs, hstar_sol, h3]

private lemma biharmonicSolMode_h3_energy (C₀ : ℝ)
    (hC₀ : ∀ (ξ : ℝ) {F₁ F₂ : ℝ → ℂ},
      TauCeti.IsInL2Interval (-1) 1 F₁ → TauCeti.IsInL2Interval (-1) 1 F₂ →
      ∀ {φ : H2ZeroComplex},
      (∀ v : H2ZeroComplex,
        ∫ y in (-1 : ℝ)..1,
            (deriv (deriv φ.1) y * deriv (deriv v.1) y +
              2 * (ξ : ℂ) ^ 2 * (deriv φ.1 y * deriv v.1 y) +
              (ξ : ℂ) ^ 4 * (φ.1 y * v.1 y)) =
          ∫ y in (-1 : ℝ)..1, (F₁ y * deriv v.1 y + Complex.I * (ξ : ℂ) * F₂ y * v.1 y)) →
      IsInH3ZeroInterval φ.1 ∧
      ∫ y in (-1 : ℝ)..1,
        (‖deriv (deriv (deriv φ.1)) y‖ ^ 2 +
          (1 + ξ ^ 2) * ‖deriv (deriv φ.1) y‖ ^ 2 +
          (ξ ^ 2 + ξ ^ 4) * ‖deriv φ.1 y‖ ^ 2 +
          (ξ ^ 4 + ξ ^ 6) * ‖φ.1 y‖ ^ 2) ≤
        C₀ * ∫ y in (-1 : ℝ)..1, (‖F₁ y‖ ^ 2 + ‖F₂ y‖ ^ 2))
    (F₀ F₁ : Lp ℝ 2 μStrip) :
    let φ := biharmonicSolMode F₀ F₁
    (∀ᵐ ξ : ℝ ∂volume, IsInH3ZeroInterval (φ ξ).1) ∧
    Integrable (fun ξ : ℝ ↦
      ∫ y in (-1 : ℝ)..1,
        (‖deriv (deriv (deriv (φ ξ).1)) y‖ ^ 2 +
          (1 + ξ ^ 2) * ‖deriv (deriv (φ ξ).1) y‖ ^ 2 +
          (ξ ^ 2 + ξ ^ 4) * ‖deriv (φ ξ).1 y‖ ^ 2 +
          (ξ ^ 4 + ξ ^ 6) * ‖(φ ξ).1 y‖ ^ 2)) volume ∧
    ∫ ξ : ℝ, ∫ y in (-1 : ℝ)..1,
      (‖deriv (deriv (deriv (φ ξ).1)) y‖ ^ 2 +
        (1 + ξ ^ 2) * ‖deriv (deriv (φ ξ).1) y‖ ^ 2 +
        (ξ ^ 2 + ξ ^ 4) * ‖deriv (φ ξ).1 y‖ ^ 2 +
        (ξ ^ 4 + ξ ^ 6) * ‖(φ ξ).1 y‖ ^ 2) ≤
      C₀ * (‖F₀‖ ^ 2 + ‖F₁‖ ^ 2) := by
  let φ := biharmonicSolMode F₀ F₁
  have hh3 : ∀ ξ : ℝ, IsInH3ZeroInterval (φ ξ).1 := fun ξ ↦
    (hC₀ ξ (TauCeti.isInL2Interval_iff.2 (Lp.memLp (stripRealFourierLI F₀ ξ)))
      (TauCeti.isInL2Interval_iff.2 (Lp.memLp (stripRealFourierLI F₁ ξ)))
      (biharmonicSolMode_eq F₀ F₁ ξ)).1
  have hbd : ∀ ξ : ℝ,
      ∫ y in (-1 : ℝ)..1,
        (‖deriv (deriv (deriv (φ ξ).1)) y‖ ^ 2 +
          (1 + ξ ^ 2) * ‖deriv (deriv (φ ξ).1) y‖ ^ 2 +
          (ξ ^ 2 + ξ ^ 4) * ‖deriv (φ ξ).1 y‖ ^ 2 +
          (ξ ^ 4 + ξ ^ 6) * ‖(φ ξ).1 y‖ ^ 2) ≤
      C₀ * (‖stripRealFourierLI F₀ ξ‖ ^ 2 + ‖stripRealFourierLI F₁ ξ‖ ^ 2) := by
    intro ξ
    have h := (hC₀ ξ (TauCeti.isInL2Interval_iff.2 (Lp.memLp (stripRealFourierLI F₀ ξ)))
      (TauCeti.isInL2Interval_iff.2 (Lp.memLp (stripRealFourierLI F₁ ξ)))
      (biharmonicSolMode_eq F₀ F₁ ξ)).2
    have hsum : ∫ y in (-1 : ℝ)..1,
          (‖(stripRealFourierLI F₀ ξ : ℝ → ℂ) y‖ ^ 2 +
            ‖(stripRealFourierLI F₁ ξ : ℝ → ℂ) y‖ ^ 2) =
        ‖stripRealFourierLI F₀ ξ‖ ^ 2 + ‖stripRealFourierLI F₁ ξ‖ ^ 2 := by
      rw [intervalIntegral.integral_add
        (integrable_norm_sq_of_isInL2 (TauCeti.isInL2Interval_iff.2 (Lp.memLp _)))
        (integrable_norm_sq_of_isInL2 (TauCeti.isInL2Interval_iff.2 (Lp.memLp _))),
        ← crossSectionL2_norm_sq, ← crossSectionL2_norm_sq]
    rwa [hsum] at h
  have hF₀_meas : AEStronglyMeasurable (fun ξ : ℝ ↦ h2ZeroToCrossL2 (φ ξ)) volume :=
    biharmonicSolMode_meas F₀ F₁
  have hF₁_meas : AEStronglyMeasurable (fun ξ : ℝ ↦ derivCrossL2 (φ ξ)) volume := by
    refine aestronglyMeasurable_deriv_crossSectionL2 hF₀_meas (.of_forall fun ξ ↦ ?_)
    exact ⟨(φ ξ).1, (φ ξ).2.isInH2Interval.isInH1Interval,
      (coeFn_h2ZeroToCrossL2 (φ ξ)).symm, (coeFn_derivCrossL2 (φ ξ)).symm⟩
  have hF₂_meas :
      AEStronglyMeasurable (fun ξ : ℝ ↦ (h2ZeroToL2 (φ ξ) : CrossSectionL2)) volume := by
    refine aestronglyMeasurable_deriv_crossSectionL2 hF₁_meas (.of_forall fun ξ ↦ ?_)
    refine ⟨derivWithin (φ ξ).1 I1, (φ ξ).2.isInH2Interval.isInH1Interval_derivWithin,
      (derivWithin_I1_eq_deriv_ae (φ ξ).1).trans (coeFn_derivCrossL2 (φ ξ)).symm, ?_⟩
    exact (deriv_derivWithin_I1_eq_deriv2_ae (φ ξ).1).trans
      ((TauCeti.isInL2Interval_iff.1 (φ ξ).2.isInH2Interval.isInL2Interval_deriv2).coeFn_toLp.symm)
  have hF₃_meas : AEStronglyMeasurable
      (fun ξ : ℝ ↦ crossL2OfMemLp (deriv3_l2_of_h3 (hh3 ξ))) volume := by
    refine aestronglyMeasurable_deriv_crossSectionL2 hF₂_meas (.of_forall fun ξ ↦ ?_)
    refine ⟨derivWithin (derivWithin (φ ξ).1 I1) I1, (hh3 ξ).1.2, ?_, ?_⟩
    · exact (deriv2Within_I1_eq_deriv2_ae (φ ξ).1).trans
        ((TauCeti.isInL2Interval_iff.1
          (φ ξ).2.isInH2Interval.isInL2Interval_deriv2).coeFn_toLp.symm)
    · exact (deriv_deriv2Within_I1_eq_deriv3_ae (φ ξ).1).trans (coeFn_crossL2OfMemLp _).symm
  have hE3_eq (ξ : ℝ) :
      ∫ y in (-1 : ℝ)..1,
        (‖deriv (deriv (deriv (φ ξ).1)) y‖ ^ 2 +
          (1 + ξ ^ 2) * ‖deriv (deriv (φ ξ).1) y‖ ^ 2 +
          (ξ ^ 2 + ξ ^ 4) * ‖deriv (φ ξ).1 y‖ ^ 2 +
          (ξ ^ 4 + ξ ^ 6) * ‖(φ ξ).1 y‖ ^ 2) =
      ‖crossL2OfMemLp (deriv3_l2_of_h3 (hh3 ξ))‖ ^ 2 +
        (1 + ξ ^ 2) * ‖(h2ZeroToL2 (φ ξ) : CrossSectionL2)‖ ^ 2 +
        (ξ ^ 2 + ξ ^ 4) * ‖derivCrossL2 (φ ξ)‖ ^ 2 +
        (ξ ^ 4 + ξ ^ 6) * ‖h2ZeroToCrossL2 (φ ξ)‖ ^ 2 := by
    have i3 := integrable_norm_sq_of_isInL2 (deriv3_l2_of_h3 (hh3 ξ))
    have i2 := integrable_norm_sq_of_isInL2 (φ ξ).2.isInH2Interval.isInL2Interval_deriv2
    have i1 := integrable_norm_sq_of_isInL2
      (TauCeti.isInL2Interval_iff.2 (φ ξ).2.isInH2Interval.1.memLp_deriv)
    have i0 := integrable_norm_sq_of_isInL2 (φ ξ).2.isInH2Interval.1.isInL2Interval
    have hd1_n : ‖derivCrossL2 (φ ξ)‖ ^ 2 = ∫ y in (-1 : ℝ)..1, ‖deriv (φ ξ).1 y‖ ^ 2 :=
      norm_sq_crossL2OfMemLp (TauCeti.isInL2Interval_iff.2 (φ ξ).2.isInH2Interval.1.memLp_deriv)
    rw [intervalIntegral.integral_add ((i3.add (i2.const_mul _)).add (i1.const_mul _))
        (i0.const_mul _),
      intervalIntegral.integral_add (i3.add (i2.const_mul _)) (i1.const_mul _),
      intervalIntegral.integral_add i3 (i2.const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, norm_sq_crossL2OfMemLp,
      show ‖(h2ZeroToL2 (φ ξ) : CrossSectionL2)‖ ^ 2 =
        ∫ y in (-1 : ℝ)..1, ‖deriv (deriv (φ ξ).1) y‖ ^ 2 from
        h2ZeroComplex_norm_sq_apply (φ ξ),
      hd1_n, intervalIntegral_norm_sq_h2ZeroToCrossL2]
  have hE3_meas : AEStronglyMeasurable (fun ξ : ℝ ↦
      ∫ y in (-1 : ℝ)..1,
        (‖deriv (deriv (deriv (φ ξ).1)) y‖ ^ 2 +
          (1 + ξ ^ 2) * ‖deriv (deriv (φ ξ).1) y‖ ^ 2 +
          (ξ ^ 2 + ξ ^ 4) * ‖deriv (φ ξ).1 y‖ ^ 2 +
          (ξ ^ 4 + ξ ^ 6) * ‖(φ ξ).1 y‖ ^ 2)) volume := by
    simp_rw [hE3_eq]
    have h0m : AEStronglyMeasurable (fun ξ : ℝ ↦ ‖h2ZeroToCrossL2 (φ ξ)‖ ^ 2) volume :=
      hF₀_meas.norm.pow 2
    have h1m : AEStronglyMeasurable (fun ξ : ℝ ↦ ‖derivCrossL2 (φ ξ)‖ ^ 2) volume :=
      hF₁_meas.norm.pow 2
    have h2m : AEStronglyMeasurable
        (fun ξ : ℝ ↦ ‖(h2ZeroToL2 (φ ξ) : CrossSectionL2)‖ ^ 2) volume := hF₂_meas.norm.pow 2
    have h3m : AEStronglyMeasurable
        (fun ξ : ℝ ↦ ‖crossL2OfMemLp (deriv3_l2_of_h3 (hh3 ξ))‖ ^ 2) volume :=
      hF₃_meas.norm.pow 2
    exact ((h3m.add ((continuous_const.add (continuous_pow 2)).aestronglyMeasurable.mul h2m)).add
      (((continuous_pow 2).add (continuous_pow 4)).aestronglyMeasurable.mul h1m)).add
      (((continuous_pow 4).add (continuous_pow 6)).aestronglyMeasurable.mul h0m)
  have hG0 := (Lp.memLp (stripRealFourierLI F₀)).integrable_norm_pow two_ne_zero
  have hG1 := (Lp.memLp (stripRealFourierLI F₁)).integrable_norm_pow two_ne_zero
  have hRHS_int : Integrable
      (fun ξ : ℝ ↦ C₀ * (‖stripRealFourierLI F₀ ξ‖ ^ 2 + ‖stripRealFourierLI F₁ ξ‖ ^ 2))
      volume := (hG0.add hG1).const_mul C₀
  have hE3_int : Integrable (fun ξ : ℝ ↦
      ∫ y in (-1 : ℝ)..1,
        (‖deriv (deriv (deriv (φ ξ).1)) y‖ ^ 2 +
          (1 + ξ ^ 2) * ‖deriv (deriv (φ ξ).1) y‖ ^ 2 +
          (ξ ^ 2 + ξ ^ 4) * ‖deriv (φ ξ).1 y‖ ^ 2 +
          (ξ ^ 4 + ξ ^ 6) * ‖(φ ξ).1 y‖ ^ 2)) volume := by
    refine hRHS_int.mono' hE3_meas (.of_forall fun ξ ↦ ?_)
    have hnn : 0 ≤ ∫ y in (-1 : ℝ)..1,
        (‖deriv (deriv (deriv (φ ξ).1)) y‖ ^ 2 +
          (1 + ξ ^ 2) * ‖deriv (deriv (φ ξ).1) y‖ ^ 2 +
          (ξ ^ 2 + ξ ^ 4) * ‖deriv (φ ξ).1 y‖ ^ 2 +
          (ξ ^ 4 + ξ ^ 6) * ‖(φ ξ).1 y‖ ^ 2) :=
      intervalIntegral.integral_nonneg neg_one_le_one fun _ _ ↦ by positivity
    rw [Real.norm_eq_abs, abs_of_nonneg hnn]
    exact hbd ξ
  refine ⟨.of_forall hh3, hE3_int, ?_⟩
  have hRHS_eq : ∫ ξ : ℝ, C₀ * (‖stripRealFourierLI F₀ ξ‖ ^ 2 + ‖stripRealFourierLI F₁ ξ‖ ^ 2) =
      C₀ * (‖F₀‖ ^ 2 + ‖F₁‖ ^ 2) := by
    rw [MeasureTheory.integral_const_mul, integral_add hG0 hG1, ← lp_norm_sq_eq_integral',
      ← lp_norm_sq_eq_integral', stripRealFourierLI.norm_map, stripRealFourierLI.norm_map]
  rw [← hRHS_eq]
  exact integral_mono hE3_int hRHS_int hbd

private lemma weak_stokes_mode_ptwise (v : StripH2Solenoidal) (w : StripH1Solenoidal)
    (F₀ F₁ : Lp ℝ 2 μStrip) (φ η : ℝ → H2ZeroComplex)
    (hv0 : ∀ᵐ ξ : ℝ ∂volume,
      (stripRealFourierLI (Wkp.value 2 (v.1 0)) ξ : ℝ → ℂ) =ᵐ[μY] deriv (φ ξ).1)
    (hv1 : ∀ᵐ ξ : ℝ ∂volume,
      (stripRealFourierLI (Wkp.value 2 (v.1 1)) ξ : ℝ → ℂ) =ᵐ[μY]
        fun y ↦ -(Complex.I * (ξ : ℂ)) * (φ ξ).1 y)
    (hw0 : ∀ᵐ ξ : ℝ ∂volume,
      (stripRealFourierLI (Wkp.value 1 (w.1 0)) ξ : ℝ → ℂ) =ᵐ[μY] deriv (η ξ).1)
    (hw1 : ∀ᵐ ξ : ℝ ∂volume,
      (stripRealFourierLI (Wkp.value 1 (w.1 1)) ξ : ℝ → ℂ) =ᵐ[μY]
        fun y ↦ -(Complex.I * (ξ : ℂ)) * (η ξ).1 y)
    (hsol : ∀ (ξ : ℝ) (u : H2ZeroComplex),
      ∫ y in (-1 : ℝ)..1,
          (deriv (deriv (φ ξ).1) y * deriv (deriv u.1) y +
            2 * (ξ : ℂ) ^ 2 * (deriv (φ ξ).1 y * deriv u.1 y) +
            (ξ : ℂ) ^ 4 * ((φ ξ).1 y * u.1 y)) =
        ∫ y in (-1 : ℝ)..1,
          ((stripRealFourierLI F₀ ξ : ℝ → ℂ) y * deriv u.1 y +
            Complex.I * (ξ : ℂ) * (stripRealFourierLI F₁ ξ : ℝ → ℂ) y * u.1 y)) :
    ∀ᵐ ξ : ℝ ∂volume,
      (⟪stripRealFourierLI (Wkp.value 0 (partXL 0 (Wkp.lowerOrder 1 (v.1 0)))) ξ,
          stripRealFourierLI (Wkp.value 0 (partXL 0 (w.1 0))) ξ⟫_ℂ +
        ⟪stripRealFourierLI (Wkp.value 0 (partYL 0 (Wkp.lowerOrder 1 (v.1 0)))) ξ,
          stripRealFourierLI (Wkp.value 0 (partYL 0 (w.1 0))) ξ⟫_ℂ) +
      (⟪stripRealFourierLI (Wkp.value 0 (partXL 0 (Wkp.lowerOrder 1 (v.1 1)))) ξ,
          stripRealFourierLI (Wkp.value 0 (partXL 0 (w.1 1))) ξ⟫_ℂ +
        ⟪stripRealFourierLI (Wkp.value 0 (partYL 0 (Wkp.lowerOrder 1 (v.1 1)))) ξ,
          stripRealFourierLI (Wkp.value 0 (partYL 0 (w.1 1))) ξ⟫_ℂ) =
      ⟪stripRealFourierLI F₀ ξ, stripRealFourierLI (Wkp.value 1 (w.1 0)) ξ⟫_ℂ +
        ⟪stripRealFourierLI F₁ ξ, stripRealFourierLI (Wkp.value 1 (w.1 1)) ξ⟫_ℂ := by
  let vLo0 := Wkp.lowerOrder 1 (v.1 0)
  let vLo1 := Wkp.lowerOrder 1 (v.1 1)
  have hv0_eq : Wkp.value 1 vLo0 = Wkp.value 2 (v.1 0) := (Wkp.value_succ 1 (v.1 0)).symm
  have hv1_eq : Wkp.value 1 vLo1 = Wkp.value 2 (v.1 1) := (Wkp.value_succ 1 (v.1 1)).symm
  have hy_ae (u : Wkp volume channelStrip 2 1) (ψ : ℝ → H2ZeroComplex)
      (hu : ∀ᵐ ξ : ℝ ∂volume,
        (stripRealFourierLI (Wkp.value 1 u) ξ : ℝ → ℂ) =ᵐ[μY] deriv (ψ ξ).1) :
      ∀ᵐ ξ : ℝ ∂volume,
        (stripRealFourierLI (Wkp.value 0 (partYL 0 u)) ξ : ℝ → ℂ) =ᵐ[μY]
          deriv (deriv (ψ ξ).1) := by
    filter_upwards [hu, exists_h1_stripRealFourierLI_ae 0 u] with ξ h0 ⟨g, hg_h1, hg_ae, hdg_ae⟩
    have hd := deriv_eq_ae_of_h1_ae (ψ ξ).2.isInH2Interval.2 hg_h1
      ((derivWithin_I1_eq_deriv_ae (ψ ξ).1).trans (h0.symm.trans hg_ae.symm))
    filter_upwards [deriv_derivWithin_I1_eq_deriv2_ae (ψ ξ).1, hd, hdg_ae] with y ha hb hc
    rw [← ha, hb, hc]
  have hy1_ae (u : Wkp volume channelStrip 2 1) (ψ : ℝ → H2ZeroComplex)
      (hu : ∀ᵐ ξ : ℝ ∂volume,
        (stripRealFourierLI (Wkp.value 1 u) ξ : ℝ → ℂ) =ᵐ[μY]
          fun y ↦ -(Complex.I * (ξ : ℂ)) * (ψ ξ).1 y) :
      ∀ᵐ ξ : ℝ ∂volume,
        (stripRealFourierLI (Wkp.value 0 (partYL 0 u)) ξ : ℝ → ℂ) =ᵐ[μY]
          fun y ↦ -(Complex.I * (ξ : ℂ)) * deriv (ψ ξ).1 y := by
    filter_upwards [hu, exists_h1_stripRealFourierLI_ae 0 u] with ξ h1 ⟨g, hg_h1, hg_ae, hdg_ae⟩
    have hd := deriv_eq_ae_of_h1_ae ((ψ ξ).2.isInH2Interval.1.const_smul (-(Complex.I * (ξ : ℂ))))
      hg_h1 (h1.symm.trans hg_ae.symm)
    filter_upwards [deriv_smul_ae_on_Ioo (-(Complex.I * (ξ : ℂ))) (ψ ξ).2.isInH2Interval.1,
      hd, hdg_ae] with y ha hb hc
    rw [← hc, ← hb, ha, Pi.smul_apply, smul_eq_mul]
  have hvy0 := hy_ae vLo0 φ (hv0_eq ▸ hv0)
  have hwy0 := hy_ae (w.1 0) η hw0
  have hvy1 := hy1_ae vLo1 φ (hv1_eq ▸ hv1)
  have hwy1 := hy1_ae (w.1 1) η hw1
  have hvx0 := stripRealFourierLI_partXL_ae 0 vLo0
  have hwx0 := stripRealFourierLI_partXL_ae 0 (w.1 0)
  have hvx1 := stripRealFourierLI_partXL_ae 0 vLo1
  have hwx1 := stripRealFourierLI_partXL_ae 0 (w.1 1)
  filter_upwards [hv0, hv1, hw0, hw1, hvy0, hwy0, hvy1, hwy1,
    hvx0, hwx0, hvx1, hwx1] with ξ h0 h1 hw0' hw1' hy0 hyw0 hy1 hyw1 hx0 hxw0 hx1 hxw1
  rw [hv0_eq] at hx0; rw [hv1_eq] at hx1
  have hL_x0 :
      ⟪stripRealFourierLI (Wkp.value 0 (partXL 0 vLo0)) ξ,
        stripRealFourierLI (Wkp.value 0 (partXL 0 (w.1 0))) ξ⟫_ℂ =
      ∫ y in (-1 : ℝ)..1,
        (ξ : ℂ) ^ 2 * (star (deriv (φ ξ).1 y) * deriv (η ξ).1 y) := by
    rw [crossSectionL2_inner_eq]
    refine intervalIntegral_congr_ae_Ioo ?_
    filter_upwards [Lp.ext_iff.1 hx0,
      Lp.coeFn_smul (Complex.I * (ξ : ℂ)) (stripRealFourierLI (Wkp.value 2 (v.1 0)) ξ), h0,
      Lp.ext_iff.1 hxw0,
      Lp.coeFn_smul (Complex.I * (ξ : ℂ)) (stripRealFourierLI (Wkp.value (0 + 1) (w.1 0)) ξ),
      hw0'] with y ha1 ha2 ha3 hb1 hb2 hb3
    rw [ha1, ha2, Pi.smul_apply, smul_eq_mul, ha3, hb1, hb2, Pi.smul_apply, smul_eq_mul, hb3]
    simp only [star_mul', Complex.star_def, Complex.conj_I, Complex.conj_ofReal]
    calc (-Complex.I * (ξ : ℂ)) * star (deriv (φ ξ).1 y) * (Complex.I * (ξ : ℂ) * deriv (η ξ).1 y)
        = (-(Complex.I ^ 2)) * (ξ : ℂ) ^ 2 * (star (deriv (φ ξ).1 y) * deriv (η ξ).1 y) := by
          ring
      _ = (ξ : ℂ) ^ 2 * (star (deriv (φ ξ).1 y) * deriv (η ξ).1 y) := by
          rw [Complex.I_sq]; ring
  have hL_y0 :
      ⟪stripRealFourierLI (Wkp.value 0 (partYL 0 vLo0)) ξ,
        stripRealFourierLI (Wkp.value 0 (partYL 0 (w.1 0))) ξ⟫_ℂ =
      ∫ y in (-1 : ℝ)..1, star (deriv (deriv (φ ξ).1) y) * deriv (deriv (η ξ).1) y := by
    rw [crossSectionL2_inner_eq]
    refine intervalIntegral_congr_ae_Ioo ?_
    filter_upwards [hy0, hyw0] with y ha hb; rw [ha, hb]
  have hL_x1 :
      ⟪stripRealFourierLI (Wkp.value 0 (partXL 0 vLo1)) ξ,
        stripRealFourierLI (Wkp.value 0 (partXL 0 (w.1 1))) ξ⟫_ℂ =
      ∫ y in (-1 : ℝ)..1, (ξ : ℂ) ^ 4 * (star ((φ ξ).1 y) * (η ξ).1 y) := by
    rw [crossSectionL2_inner_eq]
    refine intervalIntegral_congr_ae_Ioo ?_
    filter_upwards [Lp.ext_iff.1 hx1,
      Lp.coeFn_smul (Complex.I * (ξ : ℂ)) (stripRealFourierLI (Wkp.value 2 (v.1 1)) ξ), h1,
      Lp.ext_iff.1 hxw1,
      Lp.coeFn_smul (Complex.I * (ξ : ℂ)) (stripRealFourierLI (Wkp.value (0 + 1) (w.1 1)) ξ),
      hw1'] with y ha1 ha2 ha3 hb1 hb2 hb3
    rw [ha1, ha2, Pi.smul_apply, smul_eq_mul, ha3, hb1, hb2, Pi.smul_apply, smul_eq_mul, hb3]
    have hc : Complex.I * (ξ : ℂ) * (-(Complex.I * (ξ : ℂ)) * (φ ξ).1 y) =
        (ξ : ℂ) ^ 2 * (φ ξ).1 y := by
      calc Complex.I * (ξ : ℂ) * (-(Complex.I * (ξ : ℂ)) * (φ ξ).1 y)
          = -(Complex.I ^ 2) * (ξ : ℂ) ^ 2 * (φ ξ).1 y := by ring
        _ = (ξ : ℂ) ^ 2 * (φ ξ).1 y := by rw [Complex.I_sq]; ring
    have hc' : Complex.I * (ξ : ℂ) * (-(Complex.I * (ξ : ℂ)) * (η ξ).1 y) =
        (ξ : ℂ) ^ 2 * (η ξ).1 y := by
      calc Complex.I * (ξ : ℂ) * (-(Complex.I * (ξ : ℂ)) * (η ξ).1 y)
          = -(Complex.I ^ 2) * (ξ : ℂ) ^ 2 * (η ξ).1 y := by ring
        _ = (ξ : ℂ) ^ 2 * (η ξ).1 y := by rw [Complex.I_sq]; ring
    rw [hc, hc']
    simp only [star_mul', map_pow, Complex.star_def, Complex.conj_ofReal]
    ring
  have hL_y1 :
      ⟪stripRealFourierLI (Wkp.value 0 (partYL 0 vLo1)) ξ,
        stripRealFourierLI (Wkp.value 0 (partYL 0 (w.1 1))) ξ⟫_ℂ =
      ∫ y in (-1 : ℝ)..1,
        (ξ : ℂ) ^ 2 * (star (deriv (φ ξ).1 y) * deriv (η ξ).1 y) := by
    rw [crossSectionL2_inner_eq]
    refine intervalIntegral_congr_ae_Ioo ?_
    filter_upwards [hy1, hyw1] with y ha hb
    rw [ha, hb]
    simp only [star_neg, star_mul', Complex.star_def, Complex.conj_I, Complex.conj_ofReal]
    calc (-(-Complex.I * (ξ : ℂ))) * star (deriv (φ ξ).1 y) *
          (-(Complex.I * (ξ : ℂ)) * deriv (η ξ).1 y)
        = -(Complex.I ^ 2) * (ξ : ℂ) ^ 2 * (star (deriv (φ ξ).1 y) * deriv (η ξ).1 y) := by ring
      _ = (ξ : ℂ) ^ 2 * (star (deriv (φ ξ).1 y) * deriv (η ξ).1 y) := by
          rw [Complex.I_sq]; ring
  have hR_0 : ⟪stripRealFourierLI F₀ ξ, stripRealFourierLI (Wkp.value 1 (w.1 0)) ξ⟫_ℂ =
      ∫ y in (-1 : ℝ)..1, star ((stripRealFourierLI F₀ ξ : ℝ → ℂ) y) * deriv (η ξ).1 y := by
    rw [crossSectionL2_inner_eq]
    refine intervalIntegral_congr_ae_Ioo ?_
    filter_upwards [hw0'] with y hy; rw [hy]
  have hR_1 : ⟪stripRealFourierLI F₁ ξ, stripRealFourierLI (Wkp.value 1 (w.1 1)) ξ⟫_ℂ =
      ∫ y in (-1 : ℝ)..1,
        star ((stripRealFourierLI F₁ ξ : ℝ → ℂ) y) * (-(Complex.I * (ξ : ℂ)) * (η ξ).1 y) := by
    rw [crossSectionL2_inner_eq]
    refine intervalIntegral_congr_ae_Ioo ?_
    filter_upwards [hw1'] with y hy; rw [hy]
  have hs_pde := congrArg star (hsol ξ (h2ZeroStar (η ξ)))
  rw [← intervalIntegral_star_eq, ← intervalIntegral_star_eq] at hs_pde
  have hsL : ∫ y in (-1 : ℝ)..1,
        star (deriv (deriv (φ ξ).1) y * deriv (deriv (h2ZeroStar (η ξ)).1) y +
          2 * (ξ : ℂ) ^ 2 * (deriv (φ ξ).1 y * deriv (h2ZeroStar (η ξ)).1 y) +
          (ξ : ℂ) ^ 4 * ((φ ξ).1 y * (h2ZeroStar (η ξ)).1 y)) =
      (∫ y in (-1 : ℝ)..1,
        (ξ : ℂ) ^ 2 * (star (deriv (φ ξ).1 y) * deriv (η ξ).1 y)) +
      (∫ y in (-1 : ℝ)..1, star (deriv (deriv (φ ξ).1) y) * deriv (deriv (η ξ).1) y) +
      ((∫ y in (-1 : ℝ)..1, (ξ : ℂ) ^ 4 * (star ((φ ξ).1 y) * (η ξ).1 y)) +
      (∫ y in (-1 : ℝ)..1,
        (ξ : ℂ) ^ 2 * (star (deriv (φ ξ).1 y) * deriv (η ξ).1 y))) := by
    have i2 := intervalIntegrable_mul_of_isInL2 (φ ξ).2.isInH2Interval.isInL2Interval_deriv2.star
      (η ξ).2.isInH2Interval.isInL2Interval_deriv2
    have i1 := (intervalIntegrable_mul_of_isInL2
      (TauCeti.isInL2Interval_iff.2 (φ ξ).2.isInH2Interval.1.memLp_deriv).star
      (TauCeti.isInL2Interval_iff.2 (η ξ).2.isInH2Interval.1.memLp_deriv)).const_mul
      ((ξ : ℂ) ^ 2)
    have i0 := (intervalIntegrable_mul_of_isInL2 (φ ξ).2.isInH2Interval.1.isInL2Interval.star
      (η ξ).2.isInH2Interval.1.isInL2Interval).const_mul ((ξ : ℂ) ^ 4)
    have hc : ∫ y in (-1 : ℝ)..1,
          star (deriv (deriv (φ ξ).1) y * deriv (deriv (h2ZeroStar (η ξ)).1) y +
            2 * (ξ : ℂ) ^ 2 * (deriv (φ ξ).1 y * deriv (h2ZeroStar (η ξ)).1 y) +
            (ξ : ℂ) ^ 4 * ((φ ξ).1 y * (h2ZeroStar (η ξ)).1 y)) =
        ∫ y in (-1 : ℝ)..1,
          ((ξ : ℂ) ^ 2 * (star (deriv (φ ξ).1 y) * deriv (η ξ).1 y) +
            star (deriv (deriv (φ ξ).1) y) * deriv (deriv (η ξ).1) y +
            ((ξ : ℂ) ^ 4 * (star ((φ ξ).1 y) * (η ξ).1 y) +
            (ξ : ℂ) ^ 2 * (star (deriv (φ ξ).1 y) * deriv (η ξ).1 y))) := by
      refine intervalIntegral_congr_ae_Ioo ?_
      filter_upwards [deriv2_h2ZeroStar_ae (η ξ), deriv_h2ZeroStar_ae (η ξ)] with y ha hb
      have hc0 : (h2ZeroStar (η ξ)).1 y = star ((η ξ).1 y) := rfl
      rw [ha, hb, hc0]
      simp only [star_add, star_mul', map_pow, Complex.star_def, Complex.conj_ofReal,
        Complex.conj_conj, star_ofNat]
      ring
    rw [hc, intervalIntegral.integral_add (i1.add i2) (i0.add i1),
      intervalIntegral.integral_add i1 i2, intervalIntegral.integral_add i0 i1]
  have hsR : ∫ y in (-1 : ℝ)..1,
        star ((stripRealFourierLI F₀ ξ : ℝ → ℂ) y * deriv (h2ZeroStar (η ξ)).1 y +
          Complex.I * (ξ : ℂ) * (stripRealFourierLI F₁ ξ : ℝ → ℂ) y *
            (h2ZeroStar (η ξ)).1 y) =
      (∫ y in (-1 : ℝ)..1, star ((stripRealFourierLI F₀ ξ : ℝ → ℂ) y) * deriv (η ξ).1 y) +
      ∫ y in (-1 : ℝ)..1,
        star ((stripRealFourierLI F₁ ξ : ℝ → ℂ) y) * (-(Complex.I * (ξ : ℂ)) * (η ξ).1 y) := by
    have i0 := intervalIntegrable_mul_of_isInL2
      (TauCeti.isInL2Interval_iff.2 (Lp.memLp (stripRealFourierLI F₀ ξ))).star
      (TauCeti.isInL2Interval_iff.2 (η ξ).2.isInH2Interval.1.memLp_deriv)
    have i1 : IntervalIntegrable
        (fun y ↦ star ((stripRealFourierLI F₁ ξ : ℝ → ℂ) y) *
          (-(Complex.I * (ξ : ℂ)) * (η ξ).1 y)) volume (-1) 1 := by
      have h_eq : (fun y ↦ -(Complex.I * (ξ : ℂ)) *
            (star ((stripRealFourierLI F₁ ξ : ℝ → ℂ) y) * (η ξ).1 y)) =
          fun y ↦ star ((stripRealFourierLI F₁ ξ : ℝ → ℂ) y) *
            (-(Complex.I * (ξ : ℂ)) * (η ξ).1 y) := by
        ext y; ring
      rw [← h_eq]
      exact (intervalIntegrable_mul_of_isInL2
        (TauCeti.isInL2Interval_iff.2 (Lp.memLp (stripRealFourierLI F₁ ξ))).star
        (η ξ).2.isInH2Interval.1.isInL2Interval).const_mul (-(Complex.I * (ξ : ℂ)))
    have hc : ∫ y in (-1 : ℝ)..1,
          star ((stripRealFourierLI F₀ ξ : ℝ → ℂ) y * deriv (h2ZeroStar (η ξ)).1 y +
            Complex.I * (ξ : ℂ) * (stripRealFourierLI F₁ ξ : ℝ → ℂ) y *
              (h2ZeroStar (η ξ)).1 y) =
        ∫ y in (-1 : ℝ)..1,
          (star ((stripRealFourierLI F₀ ξ : ℝ → ℂ) y) * deriv (η ξ).1 y +
            star ((stripRealFourierLI F₁ ξ : ℝ → ℂ) y) *
              (-(Complex.I * (ξ : ℂ)) * (η ξ).1 y)) := by
      refine intervalIntegral_congr_ae_Ioo ?_
      filter_upwards [deriv_h2ZeroStar_ae (η ξ)] with y ha
      have hc0 : (h2ZeroStar (η ξ)).1 y = star ((η ξ).1 y) := rfl
      rw [ha, hc0]
      simp only [star_add, star_mul', Complex.star_def, Complex.conj_I, Complex.conj_ofReal,
        Complex.conj_conj]
      ring
    rw [hc, intervalIntegral.integral_add i0 i1]
  rw [hL_x0, hL_y0, hL_x1, hL_y1, hR_0, hR_1, ← hsL, hs_pde, hsR]

private lemma weak_stokes_mode_inner_eq (v : StripH2Solenoidal) (w : StripH1Solenoidal)
    (F₀ F₁ : Lp ℝ 2 μStrip) (φ η : ℝ → H2ZeroComplex)
    (hv0 : ∀ᵐ ξ : ℝ ∂volume,
      (stripRealFourierLI (Wkp.value 2 (v.1 0)) ξ : ℝ → ℂ) =ᵐ[μY] deriv (φ ξ).1)
    (hv1 : ∀ᵐ ξ : ℝ ∂volume,
      (stripRealFourierLI (Wkp.value 2 (v.1 1)) ξ : ℝ → ℂ) =ᵐ[μY]
        fun y ↦ -(Complex.I * (ξ : ℂ)) * (φ ξ).1 y)
    (hw0 : ∀ᵐ ξ : ℝ ∂volume,
      (stripRealFourierLI (Wkp.value 1 (w.1 0)) ξ : ℝ → ℂ) =ᵐ[μY] deriv (η ξ).1)
    (hw1 : ∀ᵐ ξ : ℝ ∂volume,
      (stripRealFourierLI (Wkp.value 1 (w.1 1)) ξ : ℝ → ℂ) =ᵐ[μY]
        fun y ↦ -(Complex.I * (ξ : ℂ)) * (η ξ).1 y)
    (hsol : ∀ (ξ : ℝ) (u : H2ZeroComplex),
      ∫ y in (-1 : ℝ)..1,
          (deriv (deriv (φ ξ).1) y * deriv (deriv u.1) y +
            2 * (ξ : ℂ) ^ 2 * (deriv (φ ξ).1 y * deriv u.1 y) +
            (ξ : ℂ) ^ 4 * ((φ ξ).1 y * u.1 y)) =
        ∫ y in (-1 : ℝ)..1,
          ((stripRealFourierLI F₀ ξ : ℝ → ℂ) y * deriv u.1 y +
            Complex.I * (ξ : ℂ) * (stripRealFourierLI F₁ ξ : ℝ → ℂ) y * u.1 y)) :
    (⟪Wkp.value 0 (partXL 0 (Wkp.lowerOrder 1 (v.1 0))),
        Wkp.value 0 (partXL 0 (w.1 0))⟫_ℝ +
      ⟪Wkp.value 0 (partYL 0 (Wkp.lowerOrder 1 (v.1 0))),
        Wkp.value 0 (partYL 0 (w.1 0))⟫_ℝ) +
    (⟪Wkp.value 0 (partXL 0 (Wkp.lowerOrder 1 (v.1 1))),
        Wkp.value 0 (partXL 0 (w.1 1))⟫_ℝ +
      ⟪Wkp.value 0 (partYL 0 (Wkp.lowerOrder 1 (v.1 1))),
        Wkp.value 0 (partYL 0 (w.1 1))⟫_ℝ) =
    ⟪F₀, Wkp.value 1 (w.1 0)⟫_ℝ + ⟪F₁, Wkp.value 1 (w.1 1)⟫_ℝ := by
  have h_pt := weak_stokes_mode_ptwise v w F₀ F₁ φ η hv0 hv1 hw0 hw1 hsol
  have hi (a b : Lp (α := ℝ) CrossSectionL2 2 volume) :
      Integrable (fun ξ : ℝ ↦ ⟪a ξ, b ξ⟫_ℂ) volume := by
    refine ((Lp.memLp a).integrable_norm_pow two_ne_zero |>.add
      ((Lp.memLp b).integrable_norm_pow two_ne_zero)).mono'
      ((Lp.aestronglyMeasurable a).inner (Lp.aestronglyMeasurable b)) (.of_forall fun ξ ↦ ?_)
    have h1 : ‖⟪a ξ, b ξ⟫_ℂ‖ ≤ ‖a ξ‖ * ‖b ξ‖ := norm_inner_le_norm (a ξ) (b ξ)
    have h2 : ‖a ξ‖ * ‖b ξ‖ ≤ ‖a ξ‖ ^ 2 + ‖b ξ‖ ^ 2 := by
      nlinarith [norm_nonneg (a ξ), norm_nonneg (b ξ), sq_nonneg (‖a ξ‖ - ‖b ξ‖)]
    exact h1.trans h2
  let a₁ := stripRealFourierLI (Wkp.value 0 (partXL 0 (Wkp.lowerOrder 1 (v.1 0))))
  let b₁ := stripRealFourierLI (Wkp.value 0 (partXL 0 (w.1 0)))
  let a₂ := stripRealFourierLI (Wkp.value 0 (partYL 0 (Wkp.lowerOrder 1 (v.1 0))))
  let b₂ := stripRealFourierLI (Wkp.value 0 (partYL 0 (w.1 0)))
  let a₃ := stripRealFourierLI (Wkp.value 0 (partXL 0 (Wkp.lowerOrder 1 (v.1 1))))
  let b₃ := stripRealFourierLI (Wkp.value 0 (partXL 0 (w.1 1)))
  let a₄ := stripRealFourierLI (Wkp.value 0 (partYL 0 (Wkp.lowerOrder 1 (v.1 1))))
  let b₄ := stripRealFourierLI (Wkp.value 0 (partYL 0 (w.1 1)))
  let c₁ := stripRealFourierLI F₀
  let d₁ := stripRealFourierLI (Wkp.value 1 (w.1 0))
  let c₂ := stripRealFourierLI F₁
  let d₂ := stripRealFourierLI (Wkp.value 1 (w.1 1))
  have hL_eq : ((∫ ξ : ℝ, ⟪a₁ ξ, b₁ ξ⟫_ℂ) + ∫ ξ : ℝ, ⟪a₂ ξ, b₂ ξ⟫_ℂ) +
        ((∫ ξ : ℝ, ⟪a₃ ξ, b₃ ξ⟫_ℂ) + ∫ ξ : ℝ, ⟪a₄ ξ, b₄ ξ⟫_ℂ) =
      ∫ ξ : ℝ, ((⟪a₁ ξ, b₁ ξ⟫_ℂ + ⟪a₂ ξ, b₂ ξ⟫_ℂ) +
        (⟪a₃ ξ, b₃ ξ⟫_ℂ + ⟪a₄ ξ, b₄ ξ⟫_ℂ)) := by
    have h12 : (∫ ξ : ℝ, ⟪a₁ ξ, b₁ ξ⟫_ℂ) + ∫ ξ : ℝ, ⟪a₂ ξ, b₂ ξ⟫_ℂ =
        ∫ ξ : ℝ, (⟪a₁ ξ, b₁ ξ⟫_ℂ + ⟪a₂ ξ, b₂ ξ⟫_ℂ) :=
      (integral_add (hi a₁ b₁) (hi a₂ b₂)).symm
    have h34 : (∫ ξ : ℝ, ⟪a₃ ξ, b₃ ξ⟫_ℂ) + ∫ ξ : ℝ, ⟪a₄ ξ, b₄ ξ⟫_ℂ =
        ∫ ξ : ℝ, (⟪a₃ ξ, b₃ ξ⟫_ℂ + ⟪a₄ ξ, b₄ ξ⟫_ℂ) :=
      (integral_add (hi a₃ b₃) (hi a₄ b₄)).symm
    rw [h12, h34]
    exact (integral_add ((hi a₁ b₁).add (hi a₂ b₂)) ((hi a₃ b₃).add (hi a₄ b₄))).symm
  have hR_eq : (∫ ξ : ℝ, ⟪c₁ ξ, d₁ ξ⟫_ℂ) + ∫ ξ : ℝ, ⟪c₂ ξ, d₂ ξ⟫_ℂ =
      ∫ ξ : ℝ, (⟪c₁ ξ, d₁ ξ⟫_ℂ + ⟪c₂ ξ, d₂ ξ⟫_ℂ) :=
    (integral_add (hi c₁ d₁) (hi c₂ d₂)).symm
  have hC : (((⟪Wkp.value 0 (partXL 0 (Wkp.lowerOrder 1 (v.1 0))),
          Wkp.value 0 (partXL 0 (w.1 0))⟫_ℝ +
        ⟪Wkp.value 0 (partYL 0 (Wkp.lowerOrder 1 (v.1 0))),
          Wkp.value 0 (partYL 0 (w.1 0))⟫_ℝ) +
      (⟪Wkp.value 0 (partXL 0 (Wkp.lowerOrder 1 (v.1 1))),
          Wkp.value 0 (partXL 0 (w.1 1))⟫_ℝ +
        ⟪Wkp.value 0 (partYL 0 (Wkp.lowerOrder 1 (v.1 1))),
          Wkp.value 0 (partYL 0 (w.1 1))⟫_ℝ) : ℝ) : ℂ) =
      (((⟪F₀, Wkp.value 1 (w.1 0)⟫_ℝ + ⟪F₁, Wkp.value 1 (w.1 1)⟫_ℝ : ℝ) : ℂ)) := by
    simp only [Complex.ofReal_add, inner_stripRealFourierLI]
    change ((⟪a₁, b₁⟫_ℂ + ⟪a₂, b₂⟫_ℂ) + (⟪a₃, b₃⟫_ℂ + ⟪a₄, b₄⟫_ℂ)) = ⟪c₁, d₁⟫_ℂ + ⟪c₂, d₂⟫_ℂ
    rw [L2.inner_def a₁ b₁, L2.inner_def a₂ b₂, L2.inner_def a₃ b₃, L2.inner_def a₄ b₄,
      L2.inner_def c₁ d₁, L2.inner_def c₂ d₂, hL_eq, hR_eq]
    exact integral_congr_ae h_pt
  exact Complex.ofReal_injective hC

/-- **Global weak Stokes solvability on the channel strip**: there exists a universal constant
`C > 0` such that for any forcing `(F₀, F₁) ∈ L²(S; ℝ)²`, there is a solenoidal velocity field
`v ∈ StripH2Solenoidal` solving the weak Stokes variational problem against all
`w ∈ StripH1Solenoidal` and satisfying `‖v 0‖² + ‖v 1‖² ≤ C * (‖F₀‖² + ‖F₁‖²)`. -/
theorem exists_stripH2Solenoidal_of_biharmonic_rhs :
    ∃ C : ℝ, 0 < C ∧
      ∀ (F₀ F₁ : Lp ℝ 2 (volume.restrict (channelStrip : Set (EuclideanSpace ℝ (Fin 2))))),
        ∃ v : StripH2Solenoidal,
          (∀ w : StripH1Solenoidal,
            (⟪Wkp.value 0 (partXL 0 (Wkp.lowerOrder 1 (v.1 0))),
                Wkp.value 0 (partXL 0 (w.1 0))⟫_ℝ +
              ⟪Wkp.value 0 (partYL 0 (Wkp.lowerOrder 1 (v.1 0))),
                Wkp.value 0 (partYL 0 (w.1 0))⟫_ℝ) +
            (⟪Wkp.value 0 (partXL 0 (Wkp.lowerOrder 1 (v.1 1))),
                Wkp.value 0 (partXL 0 (w.1 1))⟫_ℝ +
              ⟪Wkp.value 0 (partYL 0 (Wkp.lowerOrder 1 (v.1 1))),
                Wkp.value 0 (partYL 0 (w.1 1))⟫_ℝ) =
            ⟪F₀, Wkp.value 1 (w.1 0)⟫_ℝ + ⟪F₁, Wkp.value 1 (w.1 1)⟫_ℝ) ∧
          ‖v.1 0‖ ^ 2 + ‖v.1 1‖ ^ 2 ≤ C * (‖F₀‖ ^ 2 + ‖F₁‖ ^ 2) := by
  obtain ⟨C₀, hC₀_pos, hC₀⟩ := clamped_biharmonic_h3_apriori
  refine ⟨3 * C₀, by linarith only [hC₀_pos], fun F₀ F₁ ↦ ?_⟩
  let φ := biharmonicSolMode F₀ F₁
  obtain ⟨hh3, hE3_int, hE3_bd⟩ := biharmonicSolMode_h3_energy C₀ hC₀ F₀ F₁
  obtain ⟨v, hv0, hv1, hv_bd⟩ := exists_stripH2Solenoidal_of_streamModes φ
    (biharmonicSolMode_meas F₀ F₁) (biharmonicSolMode_conj F₀ F₁) hh3 hE3_int
  refine ⟨v, fun w ↦ ?_, hv_bd.trans (by linarith only [hE3_bd])⟩
  obtain ⟨η, _, _, _, hw0, hw1, _⟩ := exists_streamModes_of_stripH1Solenoidal w
  exact weak_stokes_mode_inner_eq v w F₀ F₁ φ η hv0 hv1 hw0 hw1
    (biharmonicSolMode_eq F₀ F₁)

end WeakChannelStokesSolver

end TauCeti.PDE.ChannelStokes
