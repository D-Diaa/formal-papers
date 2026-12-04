module

public import PaperLib.Analysis.PDE.ChannelStokes.SliceCutoff

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Distribution.TestFunction.LineDeriv
import TauCeti.Analysis.Sobolev.Wkp.LineDeriv
import TauCeti.Analysis.Sobolev.Wkp.MeyersSerrin

/-!
# Vertical Primitives and Cross-Sectional Flux on Finite Channel Slices `S_{a, b}`

This module establishes the foundational vertical-primitive weak-derivative identities and the
general cross-sectional flux functional on any finite rectangular channel slice
$S_{a, b} = (a, b) \times (-1, 1)$ ($a < b$) with base cross-section $x_0 \in (a, b)$.

## Main declarations

* `PaperLib.Analysis.PDE.ChannelStokes.integral_hasWeakLineDerivOn_mul_wkp0_slice`: integration by
  parts on $S_{a, b}$ between an $L^2$ weak-differentiable function and any $u \in H_0^1(S_{a, b})$.
* `PaperLib.Analysis.PDE.ChannelStokes.hasWeakLineDerivOn_vertPrim_smooth`: weak-derivative
  identities $\partial_y H = \Phi$ and $\partial_x H = H_x$ for the vertical primitive of a smooth
  function $\Phi \in C^\infty(\mathbb{R}^2)$ on $S_{a, b}$.
* `PaperLib.Analysis.PDE.ChannelStokes.crossSectionFluxOnSliceL`: continuous vertical
  cross-sectional flux functional $u \mapsto \int_{-1}^1 u(x_0, y)\,dy$ on $W^{1,2}(S_{a, b})$ for
  any $x_0 \in (a, b)$.
* `PaperLib.Analysis.PDE.ChannelStokes.crossSectionFluxOnSliceL_eq_intervalIntegral`,
  `PaperLib.Analysis.PDE.ChannelStokes.integral_partXL_ramp_eq_crossSectionFluxOnSlice`,
  `PaperLib.Analysis.PDE.ChannelStokes.crossSectionFluxOnSliceL_eq_crossSectionFluxSliceL`:
  smooth-representative evaluation, general horizontal-ramp representation, and agreement with
  `crossSectionFluxSliceL`.
* `PaperLib.Analysis.PDE.ChannelStokes.sliceStream_flux_ae_zero`: a divergence-free velocity field
  in $W^{1,2}(S_{a, b}; \mathbb{R}^2)$ with zero wall trace on $y = \pm 1$ and zero cross-sectional
  flux at $x_0 \in (a, b)$ has zero cross-sectional flux for almost every $x \in (a, b)$.
-/

public section

noncomputable section

open MeasureTheory Topology TopologicalSpace Filter Set Function
open scoped ContDiff Distributions ENNReal InnerProductSpace

open TauCeti TauCeti.PDE.ChannelStokes

namespace PaperLib.Analysis.PDE.ChannelStokes

section SliceFluxAndPrimitives

private abbrev μYSlice : Measure ℝ := volume.restrict (Ioo (-1 : ℝ) 1)

private lemma continuous_pt2D_snd_loc (x : ℝ) : Continuous (fun t : ℝ ↦ pt2D x t) := by
  have h : (fun t : ℝ ↦ pt2D x t) = fun t ↦ x • eX + t • eY := by
    ext t i; fin_cases i <;> simp [pt2D_def, eX_def, eY_def]
  rw [h]; fun_prop

private lemma continuous_pt2D_fst_loc (s : ℝ) : Continuous (fun t : ℝ ↦ pt2D t s) := by
  have h : (fun t : ℝ ↦ pt2D t s) = fun t ↦ t • eX + s • eY := by
    ext t i; fin_cases i <;> simp [pt2D_def, eX_def, eY_def]
  rw [h]; fun_prop

private lemma proj0_contDiff : ContDiff ℝ ∞ (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 0) :=
  (EuclideanSpace.proj (0 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).contDiff

private lemma hasDerivAt_pt2D_fst_vec (y x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ pt2D t y) eX x := by
  have h : (fun t : ℝ ↦ pt2D t y) = fun t ↦ t • eX + y • eY := by
    ext t i; fin_cases i <;> simp [pt2D_def, eX_def, eY_def]
  rw [h]; simpa using ((hasDerivAt_id x).smul_const eX).add_const (y • eY)

private lemma hasDerivAt_pt2D_snd_loc {f : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hf : ContDiff ℝ ∞ f) (x y : ℝ) :
    HasDerivAt (fun t ↦ f (pt2D x t)) (fderiv ℝ f (pt2D x y) eY) y := by
  have hpt : HasDerivAt (fun t ↦ pt2D x t) eY y := by
    have h : (fun t ↦ pt2D x t) = fun t ↦ x • eX + t • eY := by
      ext t i; fin_cases i <;> simp [pt2D_def, eX_def, eY_def]
    rw [h]; simpa using ((hasDerivAt_id y).smul_const eY).const_add (x • eX)
  exact (hf.differentiable (by simp) (pt2D x y)).hasFDerivAt.comp_hasDerivAt y hpt

private lemma hasDerivAt_pt2D_fst_loc {f : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hf : ContDiff ℝ ∞ f) (x y : ℝ) :
    HasDerivAt (fun t ↦ f (pt2D t y)) (fderiv ℝ f (pt2D x y) eX) x :=
  (hf.differentiable (by simp) (pt2D x y)).hasFDerivAt.comp_hasDerivAt x
    (hasDerivAt_pt2D_fst_vec y x)

private lemma integrable_mul_continuous_slice (a b : ℝ) {f g : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hf : Continuous f)
    (hg : MemLp g 2 (volume.restrict (channelSlice a b : Set (EuclideanSpace ℝ (Fin 2))))) :
    Integrable (fun p ↦ f p * g p)
      (volume.restrict (channelSlice a b : Set (EuclideanSpace ℝ (Fin 2)))) := by
  have : IsFiniteMeasure
      (volume.restrict (channelSlice a b : Set (EuclideanSpace ℝ (Fin 2)))) :=
    isFiniteMeasure_channelSlice a b
  obtain ⟨M, hM⟩ :=
    (isBounded_channelSlice a b).isCompact_closure.exists_bound_of_continuousOn hf.continuousOn
  refine (hg.integrable one_le_two).bdd_mul (c := max M 0) hf.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem (measurableSet_channelSlice a b)] with p hp
  exact (hM p (subset_closure hp)).trans (le_max_left _ _)

/-- Integration by parts on `channelSlice a b` between an `L²`-valued weak-differentiable function
`H` and any `u ∈ wkp0Submodule volume (channelSlice a b) 2 1`. -/
theorem integral_hasWeakLineDerivOn_mul_wkp0_slice (a b : ℝ)
    {ξ : EuclideanSpace ℝ (Fin 2)} {H Hξ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hH_mem : MemLp H 2 (volume.restrict (channelSlice a b : Set (EuclideanSpace ℝ (Fin 2)))))
    (hHξ_mem : MemLp Hξ 2 (volume.restrict (channelSlice a b : Set (EuclideanSpace ℝ (Fin 2)))))
    (hweak : HasWeakLineDerivOn volume (channelSlice a b) H Hξ ξ)
    {u : Wkp volume (channelSlice a b) 2 1}
    (hu : u ∈ wkp0Submodule volume (channelSlice a b) 2 1) :
    ∫ p in (channelSlice a b : Set _), H p * (wkpLineDerivL ξ 0 u : _ → ℝ) p =
      -∫ p in (channelSlice a b : Set _), Hξ p * (Wkp.value 1 u : _ → ℝ) p := by
  let Ω := channelSlice a b
  let μΩ := volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2)))
  let HLp : Lp ℝ 2 μΩ := hH_mem.toLp H
  let HξLp : Lp ℝ 2 μΩ := hHξ_mem.toLp Hξ
  have hcL : Continuous fun z : Wkp volume Ω 2 1 ↦ ⟪HLp, wkpLineDerivL ξ 0 z⟫_ℝ :=
    (innerSL ℝ HLp).continuous.comp (wkpLineDerivL ξ 0).continuous
  have hcR : Continuous fun z : Wkp volume Ω 2 1 ↦ -⟪HξLp, Wkp.valueL 1 z⟫_ℝ :=
    ((innerSL ℝ HξLp).continuous.comp (Wkp.valueL 1).continuous).neg
  have hinner : ⟪HLp, wkpLineDerivL ξ 0 u⟫_ℝ = -⟪HξLp, Wkp.valueL 1 u⟫_ℝ := by
    refine wkp0Submodule_subset_of_isClosed 1 (isClosed_eq hcL hcR) (fun ψ ↦ ?_) hu
    rw [mem_ofPred_eq, Wkp.valueL_apply]
    simp only [L2.inner_def, RCLike.inner_apply, conj_trivial]
    have hψ := hweak.integral_lineDeriv_smul_eq_neg_integral_smul ψ
    let dψ : 𝓓(Ω, ℝ) := TestFunction.lineDerivCLM ℝ ξ ψ
    have hd_ae :
        (wkpLineDerivL ξ 0 (Wkp.ofTestFunctionₗ (mu := volume) (p := 2) 1 ψ) : _ → ℝ)
          =ᵐ[μΩ] (dψ : _ → ℝ) := by
      rw [wkpLineDerivL_ofTestFunctionₗ]
      have h0 := Wkp.value_ofTestFunctionₗ (mu := volume) (Omega := Ω) (p := 2) 0 dψ
      rw [Wkp.value_zero] at h0
      rw [h0]; exact testFunctionLp_apply_ae 2 dψ
    have hv_ae : (Wkp.value 1 (Wkp.ofTestFunctionₗ (mu := volume) (p := 2) 1 ψ) : _ → ℝ)
        =ᵐ[μΩ] (ψ : _ → ℝ) := by
      rw [Wkp.value_ofTestFunctionₗ (mu := volume) (Omega := Ω) (p := 2) 1 ψ]
      exact testFunctionLp_apply_ae 2 ψ
    have hL : ∫ p in (Ω : Set _),
        wkpLineDerivL ξ 0 (Wkp.ofTestFunctionₗ (mu := volume) (p := 2) 1 ψ) p * HLp p =
        ∫ p, lineDeriv ℝ (ψ : _ → ℝ) p ξ • H p := by
      have h1 : ∫ p in (Ω : Set _),
          wkpLineDerivL ξ 0 (Wkp.ofTestFunctionₗ (mu := volume) (p := 2) 1 ψ) p * HLp p =
          ∫ p in (Ω : Set _), lineDeriv ℝ (ψ : _ → ℝ) p ξ • H p := by
        refine integral_congr_ae ?_
        filter_upwards [hd_ae, hH_mem.coeFn_toLp] with p h1 h2
        rw [h1, h2, smul_eq_mul]
        simp only [dψ, TestFunction.coe_lineDerivCLM]
      rw [h1]
      exact setIntegral_eq_integral_of_forall_compl_eq_zero fun p hp ↦ by
        have hz : (dψ : _ → ℝ) p = 0 :=
          image_eq_zero_of_notMem_tsupport fun hm ↦ hp (dψ.tsupport_subset hm)
        have hld : lineDeriv ℝ (ψ : _ → ℝ) p ξ = 0 := by
          simpa only [dψ, TestFunction.coe_lineDerivCLM] using hz
        rw [hld, zero_smul]
    have hR : ∫ p in (Ω : Set _),
        Wkp.value 1 (Wkp.ofTestFunctionₗ (mu := volume) (p := 2) 1 ψ) p * HξLp p =
        ∫ p, (ψ : _ → ℝ) p • Hξ p := by
      have h1 : ∫ p in (Ω : Set _),
          Wkp.value 1 (Wkp.ofTestFunctionₗ (mu := volume) (p := 2) 1 ψ) p * HξLp p =
          ∫ p in (Ω : Set _), (ψ : _ → ℝ) p • Hξ p := by
        refine integral_congr_ae ?_
        filter_upwards [hv_ae, hHξ_mem.coeFn_toLp] with p h1 h2
        rw [h1, h2, smul_eq_mul]
      rw [h1]
      exact setIntegral_eq_integral_of_forall_compl_eq_zero fun p hp ↦ by
        have hz : (ψ : _ → ℝ) p = 0 :=
          image_eq_zero_of_notMem_tsupport fun hm ↦ hp (ψ.tsupport_subset hm)
        rw [hz, zero_smul]
    rw [hL, hR, hψ]
  rw [Wkp.valueL_apply, L2.inner_def, L2.inner_def] at hinner
  have hL_eq : ∫ p in (Ω : Set _), H p * (wkpLineDerivL ξ 0 u : _ → ℝ) p =
      ∫ p in (Ω : Set _), ⟪HLp p, (wkpLineDerivL ξ 0 u : _ → ℝ) p⟫_ℝ := by
    refine integral_congr_ae ?_
    filter_upwards [hH_mem.coeFn_toLp] with p hp
    rw [RCLike.inner_apply, conj_trivial, hp, mul_comm]
  have hR_eq : ∫ p in (Ω : Set _), Hξ p * (Wkp.value 1 u : _ → ℝ) p =
      ∫ p in (Ω : Set _), ⟪HξLp p, (Wkp.value 1 u : _ → ℝ) p⟫_ℝ := by
    refine integral_congr_ae ?_
    filter_upwards [hHξ_mem.coeFn_toLp] with p hp
    rw [RCLike.inner_apply, conj_trivial, hp, mul_comm]
  rw [hL_eq, hR_eq, hinner]

/-- Vertical-primitive weak-derivative identity on `channelSlice a b`: given `a ≤ b` and a
smooth function `Φ ∈ C^∞(ℝ²)`, the vertical primitives `H(x, y) = ∫_{-1}^y Φ(x, s) ds` and
`Hx(x, y) = ∫_{-1}^y (∂_x Φ)(x, s) ds` are continuous, with weak derivatives
`∂_y H = Φ` and `∂_x H = Hx` on `channelSlice a b`. -/
theorem hasWeakLineDerivOn_vertPrim_smooth {a b : ℝ} (hab : a ≤ b)
    {Φ : EuclideanSpace ℝ (Fin 2) → ℝ} (hΦ : ContDiff ℝ ∞ Φ) :
    let H : EuclideanSpace ℝ (Fin 2) → ℝ :=
      fun p ↦ ∫ s in (-1 : ℝ)..p 1, Φ (pt2D (p 0) s)
    let Hx : EuclideanSpace ℝ (Fin 2) → ℝ := fun p ↦
      ∫ s in (-1 : ℝ)..p 1, fderiv ℝ Φ (pt2D (p 0) s) eX
    Continuous H ∧ Continuous Hx ∧
      HasWeakLineDerivOn volume (channelSlice a b) H Φ eY ∧
      HasWeakLineDerivOn volume (channelSlice a b) H Hx eX := by
  let Ω := channelSlice a b
  let μΩ := volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2)))
  have : IsFiniteMeasure μΩ := isFiniteMeasure_channelSlice a b
  let H : EuclideanSpace ℝ (Fin 2) → ℝ :=
    fun p ↦ ∫ s in (-1 : ℝ)..p 1, Φ (pt2D (p 0) s)
  let Φx : EuclideanSpace ℝ (Fin 2) → ℝ := fun p ↦ fderiv ℝ Φ p eX
  let Hx : EuclideanSpace ℝ (Fin 2) → ℝ :=
    fun p ↦ ∫ s in (-1 : ℝ)..p 1, Φx (pt2D (p 0) s)
  have hΦx_cont : Continuous Φx :=
    (hΦ.continuous_fderiv (by simp)).clm_apply continuous_const
  have hcont_prim {G : EuclideanSpace ℝ (Fin 2) → ℝ} (hG : Continuous G) :
      Continuous
        (fun p : EuclideanSpace ℝ (Fin 2) ↦ ∫ s in (-1 : ℝ)..p 1, G (pt2D (p 0) s)) := by
    have hrew :
        (fun p : EuclideanSpace ℝ (Fin 2) ↦ ∫ s in (-1 : ℝ)..p 1, G (pt2D (p 0) s)) =
        fun p ↦ (p 1 + 1) * ∫ u in (0 : ℝ)..1, G (pt2D (p 0) (-1 + u * (p 1 + 1))) := by
      ext p
      by_cases hp1 : p 1 + 1 = 0
      · have heq1 : p 1 = -1 := by linarith
        simp [heq1]
      · have h1 := intervalIntegral.integral_comp_mul_add (f := fun s ↦ G (pt2D (p 0) s))
          (a := (0 : ℝ)) (b := 1) (c := p 1 + 1) (d := -1)
        have hcongr : ∫ u in (0 : ℝ)..1, G (pt2D (p 0) (-1 + u * (p 1 + 1))) =
            ∫ u in (0 : ℝ)..1, G (pt2D (p 0) ((p 1 + 1) * u + -1)) :=
          intervalIntegral.integral_congr fun u _ ↦ by ring_nf
        have heq_a : (p 1 + 1) * 0 + -1 = -1 := by ring
        have heq_b : (p 1 + 1) * 1 + -1 = p 1 := by ring
        have h1' := h1 hp1
        rw [hcongr, h1', smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hp1, one_mul, heq_a, heq_b]
    rw [hrew]
    refine ((EuclideanSpace.proj (1 : Fin 2) :
      EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).continuous.add continuous_const).mul ?_
    have hF : Continuous (fun q : EuclideanSpace ℝ (Fin 2) × ℝ ↦
        G (pt2D (q.1 0) (-1 + q.2 * (q.1 1 + 1)))) := by
      refine hG.comp ?_
      have h : (fun q : EuclideanSpace ℝ (Fin 2) × ℝ ↦
            pt2D (q.1 0) (-1 + q.2 * (q.1 1 + 1))) =
          fun q ↦ (q.1 0) • eX + (-1 + q.2 * (q.1 1 + 1)) • eY := by
        ext ⟨p, u⟩ i; fin_cases i <;> simp [pt2D_def, eX_def, eY_def]
      rw [h]
      exact ((proj0_contDiff.continuous.comp continuous_fst).smul
        continuous_const).add
        ((continuous_const.add (continuous_snd.mul
          (((EuclideanSpace.proj (1 : Fin 2) :
            EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).continuous.comp continuous_fst).add
            continuous_const))).smul continuous_const)
    exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hF 0 1
  have hH_cont : Continuous H := hcont_prim hΦ.continuous
  have hHx_cont : Continuous Hx := hcont_prim hΦx_cont
  have hweak_y : HasWeakLineDerivOn volume Ω H Φ eY := by
    refine hasWeakLineDerivOn_iff_testFunction.2 ⟨inferInstance,
      hH_cont.locallyIntegrable.locallyIntegrableOn _,
      hΦ.continuous.locallyIntegrable.locallyIntegrableOn _, fun φ ↦ ?_⟩
    let φy : 𝓓(Ω, ℝ) := TestFunction.lineDerivCLM ℝ eY φ
    have hL_int : Integrable (fun p ↦ (φy : _ → ℝ) p * H p) μΩ :=
      (φy.contDiff.continuous.mul hH_cont).integrable_of_hasCompactSupport
        φy.hasCompactSupport.mul_right |>.integrableOn
    have hR_int : Integrable (fun p ↦ (φ : _ → ℝ) p * Φ p) μΩ :=
      (φ.contDiff.continuous.mul hΦ.continuous).integrable_of_hasCompactSupport
        φ.hasCompactSupport.mul_right |>.integrableOn
    have hL : ∫ p, lineDeriv ℝ (φ : _ → ℝ) p eY • H p =
        ∫ x in a..b, ∫ y in (-1 : ℝ)..1, (φy : _ → ℝ) (pt2D x y) * H (pt2D x y) := by
      have heq : (fun p ↦ lineDeriv ℝ (φ : _ → ℝ) p eY • H p) =
          fun p ↦ (φy : _ → ℝ) p * H p := by
        ext p; simp [φy, smul_eq_mul]
      rw [heq, ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := (Ω : Set _))
        fun p hp ↦ by
          rw [image_eq_zero_of_notMem_tsupport fun hm ↦ hp (φy.tsupport_subset hm), zero_mul]]
      exact integral_slice_eq_iterated hab hL_int
    have hR : ∫ p, (φ : _ → ℝ) p • Φ p =
        ∫ x in a..b, ∫ y in (-1 : ℝ)..1, (φ : _ → ℝ) (pt2D x y) * Φ (pt2D x y) := by
      simp_rw [smul_eq_mul]
      rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := (Ω : Set _))
        fun p hp ↦ by
          rw [image_eq_zero_of_notMem_tsupport fun hm ↦ hp (φ.tsupport_subset hm), zero_mul]]
      exact integral_slice_eq_iterated hab hR_int
    rw [hL, hR, ← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr fun x _ ↦ ?_
    have hd_y (y : ℝ) :
        HasDerivAt (fun t ↦ (φ : _ → ℝ) (pt2D x t)) ((φy : _ → ℝ) (pt2D x y)) y := by
      have hc := hasDerivAt_pt2D_snd_loc φ.contDiff x y
      have hld : fderiv ℝ (φ : _ → ℝ) (pt2D x y) eY = (φy : _ → ℝ) (pt2D x y) := by
        rw [← (φ.contDiff.differentiable (by simp) (pt2D x y)).lineDeriv_eq_fderiv]
        exact (congrFun (TestFunction.coe_lineDerivCLM φ eY) (pt2D x y)).symm
      rwa [hld] at hc
    have hφ_p1 : (φ : _ → ℝ) (pt2D x 1) = 0 :=
      image_eq_zero_of_notMem_tsupport fun hm ↦ by
        have h := φ.tsupport_subset hm
        rw [SetLike.mem_coe, mem_channelSlice_iff, pt2D_one] at h; linarith
    have hΦ_int : IntegrableOn (fun s ↦ Φ (pt2D x s)) (Ioo (-1 : ℝ) 1) volume :=
      ((hΦ.continuous.comp (continuous_pt2D_snd_loc x)).continuousOn.integrableOn_Icc).mono_set
        Ioo_subset_Icc_self
    simpa only [H, pt2D_zero, pt2D_one] using integral_deriv_mul_primitive_eq_neg
      (by norm_num : (-1 : ℝ) ≤ 1) hΦ_int (fun y _ ↦ hd_y y)
      (φy.contDiff.continuous.comp (continuous_pt2D_snd_loc x)).continuousOn hφ_p1
  have hweak_x : HasWeakLineDerivOn volume Ω H Hx eX := by
    refine hasWeakLineDerivOn_iff_testFunction.2 ⟨inferInstance,
      hH_cont.locallyIntegrable.locallyIntegrableOn _,
      hHx_cont.locallyIntegrable.locallyIntegrableOn _, fun φ ↦ ?_⟩
    let φx : 𝓓(Ω, ℝ) := TestFunction.lineDerivCLM ℝ eX φ
    have hiter_yx {f : EuclideanSpace ℝ (Fin 2) → ℝ} (hf : Integrable f μΩ) :
        ∫ p in (Ω : Set _), f p =
          ∫ y in (-1 : ℝ)..1, ∫ x in a..b, f (pt2D x y) := by
      have hmp := mpProdSlice a b
      have hprod : Integrable (fun q : ℝ × ℝ ↦ f (pt2D q.1 q.2))
          ((volume.restrict (Ioo a b)).prod μYSlice) := by
        simpa only [Function.comp_def, prodToStripEquiv_apply] using
          hmp.integrable_comp_of_integrable hf
      rw [← hmp.integral_comp']
      have hfun : (fun q : ℝ × ℝ ↦ f (prodToStripEquiv q)) = fun q ↦ f (pt2D q.1 q.2) :=
        funext fun q ↦ by rw [prodToStripEquiv_apply]
      change ∫ q, f (prodToStripEquiv q) ∂_ = _
      rw [hfun, integral_prod_symm _ hprod,
        intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1),
        integral_Ioc_eq_integral_Ioo]
      refine setIntegral_congr_fun measurableSet_Ioo fun y _ ↦ ?_
      rw [intervalIntegral.integral_of_le hab, integral_Ioc_eq_integral_Ioo]
    have hL : ∫ p, lineDeriv ℝ (φ : _ → ℝ) p eX • H p =
        ∫ y in (-1 : ℝ)..1,
          ∫ x in a..b, (φx : _ → ℝ) (pt2D x y) * H (pt2D x y) := by
      have heq : (fun p ↦ lineDeriv ℝ (φ : _ → ℝ) p eX • H p) =
          fun p ↦ (φx : _ → ℝ) p * H p := by
        ext p; simp [φx, smul_eq_mul]
      rw [heq, ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := (Ω : Set _))
        fun p hp ↦ by
          rw [image_eq_zero_of_notMem_tsupport fun hm ↦ hp (φx.tsupport_subset hm), zero_mul]]
      exact hiter_yx ((φx.contDiff.continuous.mul hH_cont).integrable_of_hasCompactSupport
        φx.hasCompactSupport.mul_right |>.integrableOn)
    have hR : ∫ p, (φ : _ → ℝ) p • Hx p =
        ∫ y in (-1 : ℝ)..1,
          ∫ x in a..b, (φ : _ → ℝ) (pt2D x y) * Hx (pt2D x y) := by
      simp_rw [smul_eq_mul]
      rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := (Ω : Set _))
        fun p hp ↦ by
          rw [image_eq_zero_of_notMem_tsupport fun hm ↦ hp (φ.tsupport_subset hm), zero_mul]]
      exact hiter_yx ((φ.contDiff.continuous.mul hHx_cont).integrable_of_hasCompactSupport
        φ.hasCompactSupport.mul_right |>.integrableOn)
    rw [hL, hR, ← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr fun y hy ↦ ?_
    rw [uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hy
    have hpt_xs : Continuous (fun q : ℝ × ℝ ↦ pt2D q.1 q.2) := by
      have h : (fun q : ℝ × ℝ ↦ pt2D q.1 q.2) = fun q ↦ q.1 • eX + q.2 • eY := by
        ext ⟨x, s⟩ i; fin_cases i <;> simp [pt2D_def, eX_def, eY_def]
      rw [h]; fun_prop
    have hswap {A B : EuclideanSpace ℝ (Fin 2) → ℝ} (hA : Continuous A) (hB : Continuous B) :
        ∫ x in a..b, A (pt2D x y) * (∫ s in (-1 : ℝ)..y, B (pt2D x s)) =
          ∫ s in (-1 : ℝ)..y, ∫ x in a..b, A (pt2D x y) * B (pt2D x s) := by
      have hF : Integrable (fun q : ℝ × ℝ ↦ A (pt2D q.1 y) * B (pt2D q.1 q.2))
          ((volume.restrict (Ioo a b)).prod (volume.restrict (Ioo (-1 : ℝ) y))) := by
        have hcont : Continuous (fun q : ℝ × ℝ ↦ A (pt2D q.1 y) * B (pt2D q.1 q.2)) :=
          ((hA.comp (continuous_pt2D_fst_loc y)).comp continuous_fst).mul (hB.comp hpt_xs)
        rw [Measure.prod_restrict]
        exact (hcont.continuousOn.integrableOn_compact
          (isCompact_Icc.prod isCompact_Icc)).mono_set
          (prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self)
      have h1 : ∫ x in a..b, A (pt2D x y) * (∫ s in (-1 : ℝ)..y, B (pt2D x s)) =
          ∫ q, A (pt2D q.1 y) * B (pt2D q.1 q.2)
            ∂((volume.restrict (Ioo a b)).prod (volume.restrict (Ioo (-1 : ℝ) y))) := by
        rw [integral_prod _ hF, intervalIntegral.integral_of_le hab,
          integral_Ioc_eq_integral_Ioo]
        refine setIntegral_congr_fun measurableSet_Ioo fun x _ ↦ ?_
        rw [intervalIntegral.integral_of_le hy.1, integral_Ioc_eq_integral_Ioo,
          ← integral_const_mul]
      rw [h1, integral_prod_symm _ hF, intervalIntegral.integral_of_le hy.1,
        integral_Ioc_eq_integral_Ioo]
      refine setIntegral_congr_fun measurableSet_Ioo fun s _ ↦ ?_
      rw [intervalIntegral.integral_of_le hab, integral_Ioc_eq_integral_Ioo]
    have hswapL : ∫ x in a..b, (φx : _ → ℝ) (pt2D x y) * H (pt2D x y) =
        ∫ s in (-1 : ℝ)..y,
          ∫ x in a..b, (φx : _ → ℝ) (pt2D x y) * Φ (pt2D x s) := by
      simpa only [H, pt2D_zero, pt2D_one] using hswap φx.contDiff.continuous hΦ.continuous
    have hswapR : ∫ x in a..b, (φ : _ → ℝ) (pt2D x y) * Hx (pt2D x y) =
        ∫ s in (-1 : ℝ)..y,
          ∫ x in a..b, (φ : _ → ℝ) (pt2D x y) * Φx (pt2D x s) := by
      simpa only [Hx, pt2D_zero, pt2D_one] using hswap φ.contDiff.continuous hΦx_cont
    rw [hswapL, hswapR, ← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    have hd_φ (x : ℝ) :
        HasDerivAt (fun t ↦ (φ : _ → ℝ) (pt2D t y)) ((φx : _ → ℝ) (pt2D x y)) x := by
      have hc := hasDerivAt_pt2D_fst_loc φ.contDiff x y
      have hld : fderiv ℝ (φ : _ → ℝ) (pt2D x y) eX = (φx : _ → ℝ) (pt2D x y) := by
        rw [← (φ.contDiff.differentiable (by simp) (pt2D x y)).lineDeriv_eq_fderiv]
        exact (congrFun (TestFunction.coe_lineDerivCLM φ eX) (pt2D x y)).symm
      rwa [hld] at hc
    have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul
      (u := fun x ↦ (φ : _ → ℝ) (pt2D x y)) (u' := fun x ↦ (φx : _ → ℝ) (pt2D x y))
      (v := fun x ↦ Φ (pt2D x s)) (v' := fun x ↦ Φx (pt2D x s))
      (a := a) (b := b)
      (fun x _ ↦ hd_φ x) (fun x _ ↦ hasDerivAt_pt2D_fst_loc hΦ x s)
      ((φx.contDiff.continuous.comp (continuous_pt2D_fst_loc y)).intervalIntegrable _ _)
      ((hΦx_cont.comp (continuous_pt2D_fst_loc s)).intervalIntegrable _ _)
    have hφ_a : (φ : _ → ℝ) (pt2D a y) = 0 :=
      image_eq_zero_of_notMem_tsupport fun hm ↦ by
        have h := φ.tsupport_subset hm
        rw [SetLike.mem_coe, mem_channelSlice_iff, pt2D_zero] at h; linarith
    have hφ_b : (φ : _ → ℝ) (pt2D b y) = 0 :=
      image_eq_zero_of_notMem_tsupport fun hm ↦ by
        have h := φ.tsupport_subset hm
        rw [SetLike.mem_coe, mem_channelSlice_iff, pt2D_zero] at h; linarith
    rw [hφ_a, hφ_b, zero_mul, zero_mul, sub_self, zero_sub] at hibp
    linarith
  exact ⟨hH_cont, hHx_cont, hweak_y, hweak_x⟩

private def sliceSetIntegralL (a b : ℝ) :
    Lp ℝ 2 (volume.restrict (channelSlice a b : Set (EuclideanSpace ℝ (Fin 2)))) →L[ℝ] ℝ :=
  Set.setIntegralLp (𝕜 := ℝ) (p := 2) univ <| by
    rw [Measure.restrict_apply_univ]
    exact (isBounded_channelSlice a b).measure_lt_top (μ := (volume : Measure _))

private lemma sliceSetIntegralL_apply (a b : ℝ)
    (g : Lp ℝ 2 (volume.restrict (channelSlice a b : Set (EuclideanSpace ℝ (Fin 2))))) :
    sliceSetIntegralL a b g = ∫ p in (channelSlice a b : Set _), g p := by
  simp [sliceSetIntegralL, Set.setIntegralLp_apply]

private def sliceFluxRamp (a x₀ x : ℝ) : ℝ :=
  Real.smoothTransition ((3 * x - (2 * a + x₀)) / (x₀ - a))

private lemma contDiff_sliceFluxRamp (a x₀ : ℝ) : ContDiff ℝ ∞ (sliceFluxRamp a x₀) := by
  unfold sliceFluxRamp; fun_prop

private lemma sliceFluxRamp_eq_zero {a x₀ x : ℝ} (ha : a < x₀) (hx : x ≤ (2 * a + x₀) / 3) :
    sliceFluxRamp a x₀ x = 0 :=
  Real.smoothTransition.zero_of_nonpos
    (div_nonpos_of_nonpos_of_nonneg (by linarith) (sub_pos.mpr ha).le)

private lemma sliceFluxRamp_eq_one {a x₀ x : ℝ} (ha : a < x₀) (hx : (a + 2 * x₀) / 3 ≤ x) :
    sliceFluxRamp a x₀ x = 1 :=
  Real.smoothTransition.one_of_one_le
    ((one_le_div (sub_pos.mpr ha)).2 (by linarith))

/-- Continuous vertical cross-sectional flux functional `u ↦ ∫_{-1}^1 u(x₀, y) dy` on
`W^{1,2}(S_{a, b})` for any base cross-section `x₀ ∈ (a, b)`. -/
def crossSectionFluxOnSliceL {a b : ℝ} (x₀ : ℝ) (hx₀ : x₀ ∈ Ioo a b) :
    Wkp volume (channelSlice a b) 2 1 →L[ℝ] ℝ :=
  (sliceSetIntegralL a x₀).comp <|
    (partXL 0).comp <|
      (Wkp.restrictL (channelSlice_mono le_rfl hx₀.2.le) 1).comp <|
        horizCutoffSliceL 1 (sliceFluxRamp a x₀) (contDiff_sliceFluxRamp a x₀)

private lemma integral_partXL_ramp_smooth
    {a b c' c x₀ : ℝ} (hac' : a ≤ c') (hc'c : c' < c) (hcx₀ : c < x₀) (hx₀b : x₀ < b)
    (ζ : ℝ → ℝ) (hζ : ContDiff ℝ ∞ ζ) (hζ0 : ∀ x ≤ c, ζ x = 0) (hζ1 : ζ x₀ = 1)
    (u : Wkp volume (channelSlice a b) 2 1)
    {f : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hf : ContDiffOn ℝ ∞ f (channelSlice a b))
    (hu : (Wkp.value 1 u : EuclideanSpace ℝ (Fin 2) → ℝ)
      =ᵐ[volume.restrict (channelSlice a b : Set _)] f) :
    ∫ p in (channelSlice c' x₀ : Set (EuclideanSpace ℝ (Fin 2))),
      (partXL 0 (Wkp.restrictL (channelSlice_mono hac' hx₀b.le) 1
        (horizCutoffSliceL 1 ζ hζ u)) : _ → ℝ) p =
      ∫ y in (-1 : ℝ)..1, f (pt2D x₀ y) := by
  have : IsFiniteMeasure μYSlice := isFiniteMeasure_restrict_Ioo (-1) 1
  have hsub : channelSlice c' x₀ ≤ channelSlice a b := channelSlice_mono hac' hx₀b.le
  have hsmooth : ContDiffOn ℝ ∞ (fun p : EuclideanSpace ℝ (Fin 2) ↦ ζ (p 0) * f p)
      (channelSlice c' x₀) :=
    (hζ.comp proj0_contDiff).contDiffOn.mul (hf.mono hsub)
  have hval_ae :
      (Wkp.value 1 (Wkp.restrictL hsub 1 (horizCutoffSliceL 1 ζ hζ u)) : _ → ℝ)
        =ᵐ[volume.restrict (channelSlice c' x₀ : Set _)]
        fun p ↦ ζ (p 0) * f p := by
    filter_upwards [Wkp.value_restrictL_ae hsub 1 (horizCutoffSliceL 1 ζ hζ u),
      ae_restrict_of_ae_restrict_of_subset hsub (value_horizCutoffSliceL_ae 1 ζ hζ u),
      ae_restrict_of_ae_restrict_of_subset hsub hu] with p h1 h2 h3
    rw [h1, h2, h3]
  have hpx_ae := value_wkpLineDerivL_ae_of_contDiffOn eX 0 _ hsmooth hval_ae
  rw [Wkp.value_zero, ← partXL_def] at hpx_ae
  have hint_f : IntegrableOn (fun p ↦ fderiv ℝ (fun q ↦ ζ (q 0) * f q) p eX)
      (channelSlice c' x₀ : Set _) volume := by
    have : IsFiniteMeasure (volume.restrict
        (channelSlice c' x₀ : Set (EuclideanSpace ℝ (Fin 2)))) :=
      isFiniteMeasure_channelSlice c' x₀
    exact ((Lp.memLp (partXL 0 (Wkp.restrictL hsub 1
      (horizCutoffSliceL 1 ζ hζ u)))).integrable one_le_two).congr hpx_ae
  have hprod_int : Integrable (fun q : ℝ × ℝ ↦
        fderiv ℝ (fun r ↦ ζ (r 0) * f r) (pt2D q.1 q.2) eX)
      ((volume.restrict (Ioo c' x₀)).prod μYSlice) := by
    simpa only [Function.comp_def, prodToStripEquiv_apply] using
      (mpProdSlice c' x₀).integrable_comp_of_integrable hint_f
  let c₀ : ℝ := (c' + c) / 2
  have hc₀1 : c' < c₀ := by dsimp only [c₀]; linarith
  have hc₀2 : c₀ < c := by dsimp only [c₀]; linarith
  have hiter : ∫ p in (channelSlice c' x₀ : Set _),
        fderiv ℝ (fun q ↦ ζ (q 0) * f q) p eX =
      ∫ y in (-1 : ℝ)..1, f (pt2D x₀ y) := by
    rw [← (mpProdSlice c' x₀).integral_comp']
    have hfun : (fun q : ℝ × ℝ ↦ fderiv ℝ (fun r ↦ ζ (r 0) * f r)
          (prodToStripEquiv q) eX) =
        fun q ↦ fderiv ℝ (fun r ↦ ζ (r 0) * f r) (pt2D q.1 q.2) eX :=
      funext fun q ↦ by rw [prodToStripEquiv_apply]
    change ∫ q, fderiv ℝ (fun r ↦ ζ (r 0) * f r) (prodToStripEquiv q) eX ∂_ = _
    rw [hfun, integral_prod_symm _ hprod_int,
      intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1),
      integral_Ioc_eq_integral_Ioo]
    refine setIntegral_congr_fun measurableSet_Ioo fun y hy ↦ ?_
    rw [← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le (by linarith : c' ≤ x₀)]
    have hcd_all : ContDiffOn ℝ ∞ (fun r ↦ ζ (r 0) * f r) (channelSlice a b) :=
      (hζ.comp proj0_contDiff).contDiffOn.mul hf
    have hzero_left : ∀ x ≤ c₀,
        fderiv ℝ (fun r ↦ ζ (r 0) * f r) (pt2D x y) eX = 0 := by
      intro x hx
      have hzr : (fun r : EuclideanSpace ℝ (Fin 2) ↦ ζ (r 0) * f r) =ᶠ[𝓝 (pt2D x y)] 0 := by
        refine Filter.eventually_of_mem
          ((proj0_contDiff.continuous.isOpen_preimage _ isOpen_Iio).mem_nhds
            (by change pt2D x y 0 < c; simp only [pt2D_zero]; linarith))
          fun r hr ↦ ?_
        have hr' : r 0 < c := hr
        simp [hζ0 (r 0) hr'.le]
      rw [hzr.fderiv_eq]; simp
    have hmap : MapsTo (fun x : ℝ ↦ pt2D x y) (Icc c₀ x₀) (channelSlice a b) := fun x hx ↦ by
      rw [SetLike.mem_coe, mem_channelSlice_iff, pt2D_zero, pt2D_one]
      exact ⟨by linarith [hx.1], by linarith [hx.2], hy.1, hy.2⟩
    have hcd_d : ContinuousOn
        (fun x ↦ fderiv ℝ (fun r ↦ ζ (r 0) * f r) (pt2D x y) eX) (uIcc c₀ x₀) := by
      rw [uIcc_of_le (by linarith : c₀ ≤ x₀)]
      exact ((hcd_all.continuousOn_fderiv_of_isOpen (channelSlice a b).isOpen (by simp)).comp
        (continuous_pt2D_fst_loc y).continuousOn hmap).clm_apply continuousOn_const
    have hzero_int : ∫ x in c'..c₀,
        fderiv ℝ (fun r ↦ ζ (r 0) * f r) (pt2D x y) eX = 0 :=
      (intervalIntegral.integral_congr fun x hx ↦ by
        rw [uIcc_of_le (by linarith : c' ≤ c₀)] at hx
        exact hzero_left x hx.2).trans intervalIntegral.integral_zero
    have hz_int : IntervalIntegrable
        (fun x ↦ fderiv ℝ (fun r ↦ ζ (r 0) * f r) (pt2D x y) eX) volume c' c₀ :=
      (intervalIntegrable_const (c := (0 : ℝ))).congr fun x hx ↦ by
        rw [uIoc_of_le (by linarith : c' ≤ c₀)] at hx
        exact (hzero_left x hx.2).symm
    rw [← intervalIntegral.integral_add_adjacent_intervals hz_int hcd_d.intervalIntegrable,
      hzero_int, zero_add]
    have hd_x (x : ℝ) (hx : x ∈ uIcc c₀ x₀) :
        HasDerivAt (fun t ↦ ζ t * f (pt2D t y))
          (fderiv ℝ (fun r ↦ ζ (r 0) * f r) (pt2D x y) eX) x := by
      rw [uIcc_of_le (by linarith : c₀ ≤ x₀)] at hx
      have hdiff : DifferentiableAt ℝ (fun r ↦ ζ (r 0) * f r) (pt2D x y) :=
        (hcd_all.differentiableOn (by simp)).differentiableAt
          ((channelSlice a b).isOpen.mem_nhds (hmap hx))
      simpa only [Function.comp_def, pt2D_zero] using
        hdiff.hasFDerivAt.comp_hasDerivAt x (hasDerivAt_pt2D_fst_vec y x)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd_x hcd_d.intervalIntegrable,
      hζ1, hζ0 c₀ (by linarith)]
    ring
  rw [integral_congr_ae hpx_ae, hiter]

/-- On any `C^∞` representative `f` of `u ∈ W^{1,2}(S_{a, b})`, `crossSectionFluxOnSliceL x₀`
equals `∫_{-1}^1 f(x₀, y) dy`. -/
theorem crossSectionFluxOnSliceL_eq_intervalIntegral {a b : ℝ} (x₀ : ℝ)
    (hx₀ : x₀ ∈ Ioo a b)
    (u : Wkp volume (channelSlice a b) 2 1)
    {f : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hf : ContDiffOn ℝ ∞ f (channelSlice a b))
    (hu : (Wkp.value 1 u : EuclideanSpace ℝ (Fin 2) → ℝ)
      =ᵐ[volume.restrict (channelSlice a b : Set (EuclideanSpace ℝ (Fin 2)))] f) :
    crossSectionFluxOnSliceL x₀ hx₀ u = ∫ y in (-1 : ℝ)..1, f (pt2D x₀ y) := by
  simp only [crossSectionFluxOnSliceL, ContinuousLinearMap.comp_apply, sliceSetIntegralL_apply]
  exact integral_partXL_ramp_smooth le_rfl (by linarith [hx₀.1] : a < (2 * a + x₀) / 3)
    (by linarith [hx₀.1] : (2 * a + x₀) / 3 < x₀) hx₀.2 (sliceFluxRamp a x₀)
    (contDiff_sliceFluxRamp a x₀) (fun _ hx ↦ sliceFluxRamp_eq_zero hx₀.1 hx)
    (sliceFluxRamp_eq_one hx₀.1 (by linarith [hx₀.1])) u hf hu

/-- General horizontal-ramp representation of `crossSectionFluxOnSliceL x₀`: integrating
`∂_x (ζ(x) v)` over `S_{c', x₀}` equals `crossSectionFluxOnSliceL x₀ v` for any smooth ramp `ζ`
vanishing on `(-∞, c]` and equal to `1` at `x₀`. -/
theorem integral_partXL_ramp_eq_crossSectionFluxOnSlice
    {a b c' c x₀ : ℝ} (hac' : a ≤ c') (hc'c : c' < c) (hcx₀ : c < x₀) (hx₀b : x₀ < b)
    (ζ : ℝ → ℝ) (hζ : ContDiff ℝ ∞ ζ) (hζ0 : ∀ x ≤ c, ζ x = 0) (hζ1 : ζ x₀ = 1)
    (v : Wkp volume (channelSlice a b) 2 1) :
    ∫ p in (channelSlice c' x₀ : Set (EuclideanSpace ℝ (Fin 2))),
      (partXL 0 (Wkp.restrictL (channelSlice_mono hac' hx₀b.le) 1
        (horizCutoffSliceL 1 ζ hζ v)) : EuclideanSpace ℝ (Fin 2) → ℝ) p =
      crossSectionFluxOnSliceL x₀ ⟨by linarith, hx₀b⟩ v := by
  let L1 : Wkp volume (channelSlice a b) 2 1 →L[ℝ] ℝ :=
    (sliceSetIntegralL c' x₀).comp <|
      (partXL 0).comp <|
        (Wkp.restrictL (channelSlice_mono hac' hx₀b.le) 1).comp <|
          horizCutoffSliceL 1 ζ hζ
  have hL_eq : L1 v = crossSectionFluxOnSliceL x₀ ⟨by linarith, hx₀b⟩ v :=
    closure_minimal
      (s := {u : Wkp volume (channelSlice a b) 2 1 |
        ∃ f : EuclideanSpace ℝ (Fin 2) → ℝ,
          ContDiffOn ℝ ∞ f (channelSlice a b) ∧
          (Wkp.value 1 u : _ → ℝ) =ᵐ[volume.restrict (channelSlice a b : Set _)] f})
      (fun u ⟨f, hf, hu⟩ ↦ by
        change L1 u = crossSectionFluxOnSliceL x₀ ⟨by linarith, hx₀b⟩ u
        dsimp only [L1, ContinuousLinearMap.comp_apply]
        rw [sliceSetIntegralL_apply]
        exact (integral_partXL_ramp_smooth hac' hc'c hcx₀ hx₀b ζ hζ hζ0 hζ1 u hf hu).trans
          (crossSectionFluxOnSliceL_eq_intervalIntegral x₀ ⟨by linarith, hx₀b⟩ u hf hu).symm)
      (isClosed_eq L1.continuous (crossSectionFluxOnSliceL x₀ ⟨by linarith, hx₀b⟩).continuous)
      (Wkp.dense_contDiffOn_representatives (by norm_num) 1 v)
  simpa only [L1, ContinuousLinearMap.comp_apply, sliceSetIntegralL_apply] using hL_eq

/-- Compatibility of `crossSectionFluxOnSliceL` with `crossSectionFluxSliceL` whenever
`(x₀ - 1/2, x₀ + 1/2) ⊆ (a, b)`. -/
theorem crossSectionFluxOnSliceL_eq_crossSectionFluxSliceL {a b : ℝ} (x₀ : ℝ)
    (ha : a ≤ x₀ - 1 / 2) (hb : x₀ + 1 / 2 ≤ b)
    (u : Wkp volume (channelSlice a b) 2 1) :
    crossSectionFluxOnSliceL x₀ ⟨by linarith, by linarith⟩ u =
      crossSectionFluxSliceL x₀ (Wkp.restrictL (channelSlice_mono ha hb) 1 u) := by
  let hsub : channelSlice (x₀ - 1 / 2) (x₀ + 1 / 2) ≤ channelSlice a b :=
    channelSlice_mono ha hb
  let L2 : Wkp volume (channelSlice a b) 2 1 →L[ℝ] ℝ :=
    (crossSectionFluxSliceL x₀).comp (Wkp.restrictL hsub 1)
  refine closure_minimal
    (s := {v : Wkp volume (channelSlice a b) 2 1 |
      ∃ f : EuclideanSpace ℝ (Fin 2) → ℝ,
        ContDiffOn ℝ ∞ f (channelSlice a b) ∧
        (Wkp.value 1 v : _ → ℝ) =ᵐ[volume.restrict (channelSlice a b : Set _)] f})
    (fun v ⟨f, hf, hv⟩ ↦ ?_)
    (isClosed_eq (crossSectionFluxOnSliceL x₀ ⟨by linarith, by linarith⟩).continuous L2.continuous)
    (Wkp.dense_contDiffOn_representatives (by norm_num) 1 u)
  change crossSectionFluxOnSliceL x₀ ⟨by linarith, by linarith⟩ v = L2 v
  dsimp only [L2, ContinuousLinearMap.comp_apply]
  have hv_sub : (Wkp.value 1 (Wkp.restrictL hsub 1 v) : _ → ℝ)
      =ᵐ[volume.restrict (channelSlice (x₀ - 1 / 2) (x₀ + 1 / 2) : Set _)] f :=
    (Wkp.value_restrictL_ae hsub 1 v).trans (ae_restrict_of_ae_restrict_of_subset hsub hv)
  rw [crossSectionFluxOnSliceL_eq_intervalIntegral x₀ ⟨by linarith, by linarith⟩ v hf hv,
    (crossSectionFluxSliceL_eq_intervalIntegral x₀ (Wkp.restrictL hsub 1 v)
      (hf.mono hsub) hv_sub).2]

/-- If `w ∈ W^{1,2}(S_{a, b}; ℝ²)` has zero wall trace on `y = ±1`, `div w = 0`, and zero
cross-sectional flux at `x₀ ∈ (a, b)`, then `∫_{-1}^1 w₀(x, y) dy = 0` for a.e. `x ∈ (a, b)`. -/
theorem sliceStream_flux_ae_zero {a b x₀ : ℝ} (hx₀ : x₀ ∈ Ioo a b)
    (w : Fin 2 → Wkp volume (channelSlice a b) 2 1)
    (hw_wall : ∀ i : Fin 2, HasZeroWallTraceSlice a b (w i))
    (hw_div : weakDivL w = 0)
    (hw_flux0 : crossSectionFluxOnSliceL x₀ hx₀ (w 0) = 0) :
    ∀ᵐ x : ℝ ∂volume.restrict (Ioo a b),
      ∫ y in (-1 : ℝ)..1,
        (Wkp.value 1 (w 0) : EuclideanSpace ℝ (Fin 2) → ℝ) (pt2D x y) = 0 := by
  let Ω := channelSlice a b
  let μΩ := volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2)))
  have ha : a < x₀ := hx₀.1
  have hb : x₀ < b := hx₀.2
  have : IsFiniteMeasure μYSlice := isFiniteMeasure_restrict_Ioo (-1) 1
  have : IsFiniteMeasure μΩ := isFiniteMeasure_channelSlice a b
  let g₀ : EuclideanSpace ℝ (Fin 2) → ℝ := Wkp.value 1 (w 0)
  have hg₀_mem : MemLp g₀ 2 μΩ := Lp.memLp (Wkp.value 1 (w 0))
  let F : ℝ → ℝ := fun x ↦ ∫ y in (-1 : ℝ)..1, g₀ (pt2D x y)
  have hF_int : IntegrableOn F (Ioo a b) volume := by
    have hprod : Integrable (fun q : ℝ × ℝ ↦ g₀ (pt2D q.1 q.2))
        ((volume.restrict (Ioo a b)).prod μYSlice) := by
      simpa only [Function.comp_def, prodToStripEquiv_apply] using
        (mpProdSlice a b).integrable_comp_of_integrable (hg₀_mem.integrable one_le_two)
    refine hprod.integral_prod_left.congr (.of_forall fun x ↦ ?_)
    dsimp only [F]
    rw [intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1),
      integral_Ioc_eq_integral_Ioo]
  have hint_zero_wkp0 (ξ : EuclideanSpace ℝ (Fin 2)) (u : Wkp volume Ω 2 1)
      (hu : u ∈ wkp0Submodule volume Ω 2 1) :
      ∫ p in (Ω : Set _), (wkpLineDerivL ξ 0 u : _ → ℝ) p = 0 := by
    have h := integral_hasWeakLineDerivOn_mul_wkp0_slice a b (memLp_const (1 : ℝ))
      (memLp_const (0 : ℝ)) (hasWeakLineDerivOn_const (v := ξ) (1 : ℝ)) hu
    simpa only [one_mul, zero_mul, integral_zero, neg_zero] using h
  have hdiv_sum (ζ : ℝ → ℝ) (hζ : ContDiff ℝ ∞ ζ) :
      (fun p ↦ (partXL 0 (horizCutoffSliceL 1 ζ hζ (w 0)) : _ → ℝ) p +
        (partYL 0 (horizCutoffSliceL 1 ζ hζ (w 1)) : _ → ℝ) p)
        =ᵐ[μΩ] fun p ↦ deriv ζ (p 0) * g₀ p := by
    have hprod0 := (partX_partY_mul_sep hζ (contDiff_const (c := (1 : ℝ)))
      ((value_horizCutoffSliceL_ae 1 ζ hζ (w 0)).mono fun p hp ↦ by
        simpa only [mul_one] using hp)).1
    have hprod1 := (partX_partY_mul_sep hζ (contDiff_const (c := (1 : ℝ)))
      ((value_horizCutoffSliceL_ae 1 ζ hζ (w 1)).mono fun p hp ↦ by
        simpa only [mul_one] using hp)).2
    have hdiv_ae : (weakDivL w : _ → ℝ) =ᵐ[μΩ] 0 := by
      rw [hw_div]; exact Lp.coeFn_zero _ _ _
    rw [weakDivL_def] at hdiv_ae
    filter_upwards [hprod0, hprod1, hdiv_ae,
      Lp.coeFn_add (partXL 0 (w 0)) (partYL 0 (w 1))] with p hp0 hp1 hd hadd
    have hsum0 : partXL 0 (w 0) p + partYL 0 (w 1) p = 0 := by
      have h0' : (partXL 0 (w 0) + partYL 0 (w 1)) p = 0 := hd
      rwa [hadd, Pi.add_apply] at h0'
    rw [hp0, hp1]
    simp only [deriv_const', mul_zero, zero_mul, add_zero, mul_one]
    linear_combination ζ (p 0) * hsum0
  have hIBP_F (ζ : ℝ → ℝ) (hζ : ContDiff ℝ ∞ ζ) (hζ_cs : HasCompactSupport ζ)
      (hζ_sub : tsupport ζ ⊆ Ioo a b) :
      ∫ x in Ioo a b, deriv ζ x * F x = 0 := by
    have h0x := hint_zero_wkp0 eX (horizCutoffSliceL 1 ζ hζ (w 0))
      ((hasZeroWallTraceSlice_def a b (w 0)).1 (hw_wall 0) ζ hζ hζ_cs hζ_sub)
    have h1y := hint_zero_wkp0 eY (horizCutoffSliceL 1 ζ hζ (w 1))
      ((hasZeroWallTraceSlice_def a b (w 1)).1 (hw_wall 1) ζ hζ hζ_cs hζ_sub)
    have hint_S : ∫ p in (Ω : Set _), deriv ζ (p 0) * g₀ p = 0 := by
      rw [← integral_congr_ae (hdiv_sum ζ hζ),
        integral_add ((Lp.memLp _).integrable one_le_two) ((Lp.memLp _).integrable one_le_two),
        partXL_def, partYL_def, h0x, h1y, add_zero]
    have hderiv_int : Integrable (fun p ↦ deriv ζ (p 0) * g₀ p) μΩ :=
      integrable_mul_continuous_slice a b
        ((contDiff_infty_iff_deriv.1 hζ).2.continuous.comp proj0_contDiff.continuous) hg₀_mem
    have hiter := integral_slice_eq_iterated (ha.trans hb).le hderiv_int
    rw [hint_S, intervalIntegral.integral_of_le (ha.trans hb).le,
      integral_Ioc_eq_integral_Ioo] at hiter
    symm
    refine hiter.trans (setIntegral_congr_fun measurableSet_Ioo fun x _ ↦ ?_)
    simp only [pt2D_zero, intervalIntegral.integral_const_mul, F]
  let Iab : Opens ℝ := ⟨Ioo a b, isOpen_Ioo⟩
  have hweak_F : HasWeakLineDerivOn volume Iab F (fun _ ↦ (0 : ℝ)) (1 : ℝ) := by
    refine hasWeakLineDerivOn_iff_testFunction.2 ⟨inferInstance,
      hF_int.locallyIntegrableOn, locallyIntegrableOn_const 0, fun η ↦ ?_⟩
    have h0 := hIBP_F η η.contDiff η.hasCompactSupport η.tsupport_subset
    have hL : ∫ x, lineDeriv ℝ (η : ℝ → ℝ) x 1 • F x =
        ∫ x in Ioo a b, deriv (η : ℝ → ℝ) x * F x := by
      symm
      refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ ?_).trans
        (integral_congr_ae (.of_forall fun x ↦ ?_))
      · have hz : deriv (η : ℝ → ℝ) x = 0 :=
          image_eq_zero_of_notMem_tsupport fun hm ↦
            hx (η.tsupport_subset (tsupport_deriv_subset hm))
        rw [hz, zero_mul]
      · dsimp only
        rw [(η.contDiff.differentiable (by simp) x).lineDeriv_eq_fderiv,
          ((η.contDiff.differentiable (by simp) x).hasDerivAt.hasFDerivAt).fderiv]
        simp [smul_eq_mul]
    rw [hL, h0]; simp
  obtain ⟨c, hc_ae⟩ := hweak_F.exists_ae_eq_const
  have hc_zero : c = 0 := by
    let ζ0 : ℝ → ℝ := sliceFluxRamp a x₀
    have hζ0 : ContDiff ℝ ∞ ζ0 := contDiff_sliceFluxRamp a x₀
    have hsub_h : channelSlice a x₀ ≤ Ω := channelSlice_mono le_rfl hb.le
    let x₁ : ℝ := (2 * a + x₀) / 3
    let δ : ℝ := min ((x₁ - a) / 2) ((b - x₀) / 2)
    have hδ_pos : 0 < δ := lt_min (by dsimp only [x₁]; linarith) (by linarith)
    have hint_y0 :
        ∫ p in (channelSlice a x₀ : Set _),
          (partYL 0 (horizCutoffSliceL 1 ζ0 hζ0 (w 1)) : _ → ℝ) p = 0 := by
      let β : ℝ → ℝ := fun x ↦
        Real.smoothTransition (2 * (x - (x₁ - δ)) / δ) *
          Real.smoothTransition (2 * ((x₀ + δ) - x) / δ)
      have hβ : ContDiff ℝ ∞ β := by unfold β; fun_prop
      have hβ_supp : Function.support β ⊆ Icc (x₁ - δ) (x₀ + δ) := fun x hx ↦
        ⟨by by_contra h
            exact hx (mul_eq_zero_of_left
              (Real.smoothTransition.zero_of_nonpos
                (div_nonpos_of_nonpos_of_nonneg (by linarith) hδ_pos.le)) _),
         by by_contra h
            exact hx (mul_eq_zero_of_right _
              (Real.smoothTransition.zero_of_nonpos
                (div_nonpos_of_nonpos_of_nonneg (by linarith) hδ_pos.le)))⟩
      have hβ_one {x : ℝ} (h1 : x₁ ≤ x) (h2 : x ≤ x₀) : β x = 1 := by
        dsimp only [β]
        rw [Real.smoothTransition.one_of_one_le (by rw [le_div_iff₀ hδ_pos]; linarith),
          Real.smoothTransition.one_of_one_le (by rw [le_div_iff₀ hδ_pos]; linarith), one_mul]
      have hβζ_mem : horizCutoffSliceL 1 β hβ (horizCutoffSliceL 1 ζ0 hζ0 (w 1)) ∈
          wkp0Submodule volume Ω 2 1 := by
        have hmem := (hasZeroWallTraceSlice_def a b (w 1)).1 (hw_wall 1)
          (fun x ↦ β x * ζ0 x) (hβ.mul hζ0)
          (HasCompactSupport.of_support_subset_isCompact isCompact_Icc hβ_supp).mul_right
          ((tsupport_mul_subset_left (f := β) (g := ζ0)).trans
            ((closure_minimal hβ_supp isClosed_Icc).trans fun x hx ↦
              ⟨by linarith [hx.1, min_le_left ((x₁ - a) / 2) ((b - x₀) / 2)],
               by linarith [hx.2, min_le_right ((x₁ - a) / 2) ((b - x₀) / 2)]⟩))
        have heq : horizCutoffSliceL 1 β hβ (horizCutoffSliceL 1 ζ0 hζ0 (w 1)) =
            horizCutoffSliceL 1 (fun x ↦ β x * ζ0 x) (hβ.mul hζ0) (w 1) := by
          apply Wkp.ext 1; apply Lp.ext
          filter_upwards [value_horizCutoffSliceL_ae 1 β hβ _,
            value_horizCutoffSliceL_ae 1 ζ0 hζ0 (w 1),
            value_horizCutoffSliceL_ae 1 (fun x ↦ β x * ζ0 x) (hβ.mul hζ0) (w 1)]
            with p h1 h2 h3
          rw [h1, h2, h3]; ring
        rwa [heq]
      have hβ_res : Wkp.restrictL hsub_h 1
          (horizCutoffSliceL 1 β hβ (horizCutoffSliceL 1 ζ0 hζ0 (w 1))) =
          Wkp.restrictL hsub_h 1 (horizCutoffSliceL 1 ζ0 hζ0 (w 1)) := by
        apply Wkp.ext 1; apply Lp.ext
        filter_upwards [Wkp.value_restrictL_ae hsub_h 1
            (horizCutoffSliceL 1 β hβ (horizCutoffSliceL 1 ζ0 hζ0 (w 1))),
          ae_restrict_of_ae_restrict_of_subset hsub_h
            (value_horizCutoffSliceL_ae 1 β hβ (horizCutoffSliceL 1 ζ0 hζ0 (w 1))),
          Wkp.value_restrictL_ae hsub_h 1 (horizCutoffSliceL 1 ζ0 hζ0 (w 1)),
          ae_restrict_of_ae_restrict_of_subset hsub_h
            (value_horizCutoffSliceL_ae 1 ζ0 hζ0 (w 1)),
          ae_restrict_mem (measurableSet_channelSlice a x₀)] with p h1 h2 h3 h4 hp
        rw [SetLike.mem_coe, mem_channelSlice_iff] at hp
        rw [h1, h2, h3, h4]
        by_cases hx1 : p 0 ≤ x₁
        · have hz : ζ0 (p 0) = 0 := sliceFluxRamp_eq_zero ha hx1
          rw [hz, zero_mul, mul_zero]
        · push Not at hx1
          rw [hβ_one hx1.le hp.2.1.le, one_mul]
      let Ψ : Wkp volume Ω 2 1 →L[ℝ] ℝ :=
        (sliceSetIntegralL a x₀).comp ((partYL 0).comp (Wkp.restrictL hsub_h 1))
      have hΨ_eq : ∫ p in (channelSlice a x₀ : Set _),
          (partYL 0 (horizCutoffSliceL 1 ζ0 hζ0 (w 1)) : _ → ℝ) p =
          Ψ (horizCutoffSliceL 1 β hβ (horizCutoffSliceL 1 ζ0 hζ0 (w 1))) := by
        dsimp only [Ψ, ContinuousLinearMap.comp_apply]
        rw [sliceSetIntegralL_apply, hβ_res]
        simp only [partYL_def]
        rw [← restrictL_wkpLineDerivL]
        have hae := Wkp.value_restrictL_ae hsub_h 0
          (wkpLineDerivL eY 0 (horizCutoffSliceL 1 ζ0 hζ0 (w 1)))
        rw [Wkp.value_zero, Wkp.value_zero] at hae
        exact (integral_congr_ae hae).symm
      rw [hΨ_eq]
      refine wkp0Submodule_subset_of_isClosed 1
        (isClosed_eq Ψ.continuous continuous_const) (fun ψ ↦ ?_) hβζ_mem
      rw [mem_ofPred_eq]
      dsimp only [Ψ, ContinuousLinearMap.comp_apply]
      rw [partYL_def, ← restrictL_wkpLineDerivL, wkpLineDerivL_ofTestFunctionₗ,
        sliceSetIntegralL_apply]
      let dψ : 𝓓(Ω, ℝ) := TestFunction.lineDerivCLM ℝ eY ψ
      have hae0 := Wkp.value_restrictL_ae hsub_h 0
        (Wkp.ofTestFunctionₗ (mu := volume) (p := 2) 0 dψ)
      rw [Wkp.value_zero, Wkp.value_ofTestFunctionₗ] at hae0
      rw [integral_congr_ae (hae0.trans (ae_restrict_of_ae_restrict_of_subset
        hsub_h (testFunctionLp_apply_ae (mu := volume) 2 dψ)))]
      have hint_dψ : IntegrableOn (dψ : _ → ℝ) (channelSlice a x₀ : Set _) volume :=
        (dψ.contDiff.continuous.integrable_of_hasCompactSupport dψ.hasCompactSupport).integrableOn
      rw [integral_slice_eq_iterated ha.le hint_dψ]
      have hzx (x : ℝ) : ∫ y in (-1 : ℝ)..1, (dψ : _ → ℝ) (pt2D x y) = 0 := by
        have hd (y : ℝ) (_ : y ∈ uIcc (-1 : ℝ) 1) :
            HasDerivAt (fun t ↦ (ψ : _ → ℝ) (pt2D x t)) ((dψ : _ → ℝ) (pt2D x y)) y := by
          have hc := hasDerivAt_pt2D_snd_loc ψ.contDiff x y
          have hld : fderiv ℝ (ψ : _ → ℝ) (pt2D x y) eY = (dψ : _ → ℝ) (pt2D x y) := by
            rw [← (ψ.contDiff.differentiable (by simp) (pt2D x y)).lineDeriv_eq_fderiv]
            exact (congrFun (TestFunction.coe_lineDerivCLM ψ eY) (pt2D x y)).symm
          rwa [hld] at hc
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
          ((dψ.contDiff.continuous.comp (continuous_pt2D_snd_loc x)).intervalIntegrable _ _)]
        have hb' (y : ℝ) (hy : |y| = 1) : (ψ : _ → ℝ) (pt2D x y) = 0 :=
          image_eq_zero_of_notMem_tsupport fun hm ↦ by
            have h := ψ.tsupport_subset hm
            rw [SetLike.mem_coe, mem_channelSlice_iff, pt2D_one] at h
            rcases abs_eq (by norm_num : (0 : ℝ) ≤ 1) |>.1 hy with rfl | rfl <;> simp at h
        rw [hb' 1 (by norm_num), hb' (-1) (by norm_num), sub_self]
      simp [hzx]
    have hflux_id :
        ∫ p in (channelSlice a x₀ : Set _),
          (partXL 0 (horizCutoffSliceL 1 ζ0 hζ0 (w 0)) : _ → ℝ) p = 0 := by
      have h1 : ∫ p in (channelSlice a x₀ : Set _),
          (partXL 0 (horizCutoffSliceL 1 ζ0 hζ0 (w 0)) : _ → ℝ) p =
          crossSectionFluxOnSliceL x₀ hx₀ (w 0) := by
        simp only [crossSectionFluxOnSliceL, ContinuousLinearMap.comp_apply,
          sliceSetIntegralL_apply, partXL_def]
        rw [← restrictL_wkpLineDerivL]
        have hae := Wkp.value_restrictL_ae hsub_h 0
          (wkpLineDerivL eX 0 (horizCutoffSliceL 1 ζ0 hζ0 (w 0)))
        rw [Wkp.value_zero, Wkp.value_zero] at hae
        exact (integral_congr_ae hae).symm
      rw [h1, hw_flux0]
    have hint_deriv :
        ∫ p in (channelSlice a x₀ : Set _), deriv ζ0 (p 0) * g₀ p = 0 := by
      rw [← integral_congr_ae (ae_restrict_of_ae_restrict_of_subset hsub_h (hdiv_sum ζ0 hζ0)),
        integral_add (((Lp.memLp _).integrable one_le_two).mono_measure
            (Measure.restrict_mono hsub_h le_rfl))
          (((Lp.memLp _).integrable one_le_two).mono_measure
            (Measure.restrict_mono hsub_h le_rfl)),
        hflux_id, hint_y0, add_zero]
    have hderiv_int : IntegrableOn (fun p ↦ deriv ζ0 (p 0) * g₀ p)
        (channelSlice a x₀ : Set _) volume :=
      (integrable_mul_continuous_slice a b
        ((contDiff_infty_iff_deriv.1 hζ0).2.continuous.comp proj0_contDiff.continuous)
        hg₀_mem).mono_measure (Measure.restrict_mono hsub_h le_rfl)
    have hiter_c : ∫ p in (channelSlice a x₀ : Set _), deriv ζ0 (p 0) * g₀ p =
        ∫ x in a..x₀, deriv ζ0 x * F x := by
      rw [integral_slice_eq_iterated ha.le hderiv_int]
      refine intervalIntegral.integral_congr fun x _ ↦ ?_
      simp only [pt2D_zero, intervalIntegral.integral_const_mul, F]
    have hF_c : ∫ x in a..x₀, deriv ζ0 x * F x = c := by
      have hc_sub : F =ᵐ[volume.restrict (Ioo a x₀)] fun _ ↦ c :=
        ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo_right hb.le) hc_ae
      have h1 : ∫ x in a..x₀, deriv ζ0 x * F x = ∫ x in a..x₀, deriv ζ0 x * c := by
        rw [intervalIntegral.integral_of_le ha.le, integral_Ioc_eq_integral_Ioo,
          intervalIntegral.integral_of_le ha.le, integral_Ioc_eq_integral_Ioo]
        exact integral_congr_ae (hc_sub.mono fun x hx ↦ by dsimp only; rw [hx])
      rw [h1, intervalIntegral.integral_mul_const]
      have hftc : ∫ x in a..x₀, deriv ζ0 x = ζ0 x₀ - ζ0 a :=
        intervalIntegral.integral_eq_sub_of_hasDerivAt
          (fun x _ ↦ (hζ0.differentiable (by simp) x).hasDerivAt)
          ((contDiff_infty_iff_deriv.1 hζ0).2.continuous.intervalIntegrable _ _)
      rw [hftc]
      dsimp only [ζ0]
      rw [sliceFluxRamp_eq_one ha (by linarith), sliceFluxRamp_eq_zero ha (by linarith)]
      ring
    linarith
  filter_upwards [hc_ae] with x hx
  simpa only [F, hc_zero] using hx

end SliceFluxAndPrimitives

end PaperLib.Analysis.PDE.ChannelStokes
