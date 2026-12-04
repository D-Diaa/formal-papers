/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.PolyhedralSteklovRegularity.ChartReflection
public import PaperLib.Analysis.PolyhedralSteklovRegularity.TraceLinfty
public import TauCeti.Analysis.PDE.Regularity.Inhomogeneous

import Mathlib.Analysis.Calculus.BumpFunction.Basic
import TauCeti.Analysis.Calculus.FDeriv.WithLp
import TauCeti.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Boundary Continuity of Steklov Eigenfunctions on Bounded Connected Lipschitz Domains

This module proves that every Steklov eigenfunction `u ∈ H¹(Ω)` on a bounded connected Lipschitz
domain `Ω ⊂ ℝ × E` (`dim E ≥ 1`) admits a representative `U` continuous on `closure Ω` that
agrees with `W1p.value u` almost everywhere on `Ω` and with `W1p.frontierTrace u` almost
everywhere on `frontier Ω`.

## Strategy

1. **Interior continuity**: Steklov eigenfunctions are weakly harmonic in `Ω` (since `H¹₀(Ω)` lies
   in the kernel of the frontier trace), so De Giorgi interior continuity with `f = 0` yields a
   continuous representative on `Ω`.
2. **Local boundary continuity via flattening and even reflection**: Near `x₀ ∈ frontier Ω`, we
   localize `u` inside a Lipschitz boundary chart `(e, φ, a, b)`, flatten the graph via
   `graphFlattening φ`, and extend across `{t = 0}` by even reflection `W1p.extendByReflectionL 0`.
   Using the essential boundedness of `W1p.frontierTrace u` (`TraceLinfty.lean`) and the helpers in
   `ChartReflection.lean`, the reflected function satisfies a uniformly elliptic divergence-form
   equation `-div(A ∇u_V) = -div F` with `F ∈ L^∞` on a small ball `V` around `0`. Transporting to
   `ℝ^d` via an orthonormal basis and applying De Giorgi regularity (`DivergenceRegularity.lean`)
   gives continuity on an open neighborhood of `x₀`.
3. **Gluing**: Local continuous representatives agree on overlaps of `closure Ω` because nonempty
   open subsets of `Ω` have positive Lebesgue measure, yielding a global continuous representative
   on `closure Ω` whose trace equals `U` a.e. on `frontier Ω`.
-/

public section

noncomputable section

open Bornology Filter MeasureTheory Metric Module Set TopologicalSpace Topology
open TauCeti.MeasureTheory
open scoped ContDiff Distributions ENNReal Gradient InnerProductSpace Matrix NNReal
open PaperLib (frontierSurfaceMeasure)

namespace TauCeti

/-! ### Section 1: De Giorgi continuity from the reflected chart weak equation -/

section ReflectedDeGiorgi

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Transporting a weak solution of `-div(reflectedChartOp φ · ∇u_V) = -div F` on an open set `V`
with bounded measurable `F` to `ℝ^d` via an orthonormal basis yields a continuous representative
on `V`. -/
private lemma exists_continuousOn_of_reflectedChart_weakEq
    {L : ℝ≥0} {φ : E → ℝ} (hφLip : LipschitzWith L φ)
    {V : Opens (WithLp 2 (ℝ × E))} (u_V : W1p volume V 2)
    {F : WithLp 2 (ℝ × E) → WithLp 2 (ℝ × E)} {M : ℝ}
    (hF_meas : Measurable F) (hF_bd : ∀ z, ‖F z‖ ≤ M)
    (hweak_V : ∀ χ : 𝓓(V, ℝ),
      ∫ z in V, ⟪∇ (χ : WithLp 2 (ℝ × E) → ℝ) z,
        reflectedChartOp φ z (W1p.gradient u_V z)⟫_ℝ =
      -∫ z in V, ⟪F z, ∇ (χ : WithLp 2 (ℝ × E) → ℝ) z⟫_ℝ) :
    ∃ w : WithLp 2 (ℝ × E) → ℝ,
      ContinuousOn w (V : Set (WithLp 2 (ℝ × E))) ∧
      W1p.value u_V =ᵐ[volume.restrict (V : Set (WithLp 2 (ℝ × E)))] w := by
  set d := finrank ℝ (WithLp 2 (ℝ × E))
  have : Nonempty (Fin d) := ⟨⟨0, Module.finrank_pos⟩⟩
  let b_iso : WithLp 2 (ℝ × E) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d) :=
    (stdOrthonormalBasis ℝ (WithLp 2 (ℝ × E))).repr
  let g_iso : EuclideanSpace ℝ (Fin d) ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × E) :=
    b_iso.symm.toAffineIsometryEquiv
  let V' : Opens (EuclideanSpace ℝ (Fin d)) := ⟨g_iso ⁻¹' V, V.isOpen.preimage g_iso.continuous⟩
  let u' : W1p volume V' 2 := W1p.compAffineIsometryEquivL g_iso (U := V') rfl u_V
  let a_mat : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ :=
    fun y ↦ linToMatrix b_iso (reflectedChartOp φ (b_iso.symm y))
  let F' : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) := fun y ↦ b_iso (F (b_iso.symm y))
  have hlam_le : ((1 + (L : ℝ))⁻¹) ^ 2 ≤ (1 + (L : ℝ)) ^ 2 := by
    have h1L : (1 : ℝ) ≤ 1 + (L : ℝ) := by linarith [L.coe_nonneg]
    have hinv_le : (1 + (L : ℝ))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ h1L
    have hinv_nn : 0 ≤ (1 + (L : ℝ))⁻¹ := by positivity
    nlinarith
  have ha_ell : PDE.UniformlyEllipticOn (V' : Set (EuclideanSpace ℝ (Fin d))) a_mat
      (((1 + (L : ℝ))⁻¹) ^ 2) ((1 + (L : ℝ)) ^ 2) :=
    uniformlyEllipticOn_linToMatrix b_iso (by positivity) hlam_le
      (fun z _ ξ ↦ reflectedChartOp_coercive hφLip z ξ)
      (fun z _ η ξ ↦ reflectedChartOp_upper hφLip z η ξ)
  have ha_meas : AEStronglyMeasurable a_mat (volume.restrict V') :=
    (continuous_linToMatrix b_iso).comp_aestronglyMeasurable
      ((measurable_reflectedChartOp φ).comp b_iso.symm.continuous.measurable).aestronglyMeasurable
  let q : ℝ≥0 := max 3 ((d : ℝ≥0) + 2)
  have hq2 : (2 : ℝ) < (q : ℝ) := by
    have h1 : (3 : ℝ≥0) ≤ q := le_max_left _ _
    have h2 : (3 : ℝ) ≤ (q : ℝ) := by exact_mod_cast h1
    linarith
  have hqd : (Fintype.card (Fin d) : ℝ) < (q : ℝ) := by
    rw [Fintype.card_fin]
    have h1 : (d : ℝ≥0) + 2 ≤ q := le_max_right _ _
    have h2 : (d : ℝ) + 2 ≤ (q : ℝ) := by exact_mod_cast h1
    linarith
  have hF'_mem : ∀ K, IsCompact K → K ⊆ (V' : Set (EuclideanSpace ℝ (Fin d))) →
      MemLp F' (q : ℝ≥0∞) (volume.restrict K) := by
    intro K hK _
    have hfin : IsFiniteMeasure (volume.restrict K) := ⟨by
      rw [Measure.restrict_apply_univ]; exact hK.measure_lt_top⟩
    have htop : MemLp F' ∞ (volume.restrict K) :=
      memLp_top_of_bound
        (b_iso.continuous.measurable.comp
          (hF_meas.comp b_iso.symm.continuous.measurable)).aestronglyMeasurable
        M (Eventually.of_forall fun y ↦ by
          simpa only [F', LinearIsometryEquiv.norm_map] using hF_bd _)
    exact htop.mono_exponent le_top
  have hu'_weak : ∀ φ' : 𝓓(V', ℝ),
      PDE.energyFormH1 a_mat 0 0 u' (W1p.ofTestFunctionₗ volume V' 2 φ') =
        -∫ y in V', ⟪F' y, ∇ (φ' : EuclideanSpace ℝ (Fin d) → ℝ) y⟫_ℝ := by
    intro φ'
    let χ : 𝓓(V, ℝ) :=
      { toFun := fun z ↦ φ' (b_iso z)
        contDiff' := φ'.contDiff.comp b_iso.contDiff
        hasCompactSupport' := φ'.hasCompactSupport.comp_homeomorph b_iso.toHomeomorph
        tsupport_subset' := fun z hz ↦ by
          have hsub : tsupport (fun w ↦ (φ' : EuclideanSpace ℝ (Fin d) → ℝ) (b_iso w)) ⊆
              b_iso ⁻¹' tsupport (φ' : EuclideanSpace ℝ (Fin d) → ℝ) :=
            closure_minimal (fun w hw ↦ subset_closure hw)
              ((isClosed_tsupport _).preimage b_iso.continuous)
          have hV' := φ'.tsupport_subset (hsub hz)
          simpa [V', g_iso] using hV' }
    have hgrad_χ (z : WithLp 2 (ℝ × E)) :
        ∇ (χ : WithLp 2 (ℝ × E) → ℝ) z =
          b_iso.symm (∇ (φ' : EuclideanSpace ℝ (Fin d) → ℝ) (b_iso z)) := by
      have hφ'd := φ'.contDiff.differentiable (by simp)
      have hfd : HasFDerivAt (χ : WithLp 2 (ℝ × E) → ℝ)
          ((fderiv ℝ (φ' : EuclideanSpace ℝ (Fin d) → ℝ) (b_iso z)).comp
            b_iso.toContinuousLinearMap) z :=
        (hφ'd (b_iso z)).hasFDerivAt.comp z b_iso.hasFDerivAt
      refine ext_inner_right ℝ fun v ↦ ?_
      rw [inner_gradient_left, hfd.fderiv, ContinuousLinearMap.comp_apply,
        ← b_iso.inner_map_map, LinearIsometryEquiv.apply_symm_apply, inner_gradient_left]
      rfl
    have hmp_b : MeasurePreserving b_iso.symm volume volume := b_iso.symm.measurePreserving
    have hLHS_eq : PDE.energyFormH1 a_mat 0 0 u' (W1p.ofTestFunctionₗ volume V' 2 φ') =
        ∫ z in V, ⟪∇ (χ : WithLp 2 (ℝ × E) → ℝ) z,
          reflectedChartOp φ z (W1p.gradient u_V z)⟫_ℝ := by
      rw [PDE.energyFormH1_zero_zero_eq_setIntegral]
      have h1 : ∫ y in V', PDE.matrixBilinearForm (a_mat y)
            (W1p.gradient (W1p.ofTestFunctionₗ volume V' 2 φ') y) (W1p.gradient u' y) =
          ∫ y in V', ⟪∇ (χ : WithLp 2 (ℝ × E) → ℝ) (b_iso.symm y),
            reflectedChartOp φ (b_iso.symm y) (W1p.gradient u_V (b_iso.symm y))⟫_ℝ := by
        refine integral_congr_ae ?_
        filter_upwards [gradientTestFunctionLp_apply_ae (mu := volume) (Omega := V') 2 φ',
          W1p.gradient_compAffineIsometryEquivL_ae g_iso (U := V') rfl u_V] with y hφy huy
        rw [W1p.gradient_ofTestFunctionₗ, hφy, huy]
        dsimp only [a_mat]
        rw [matrixBilinearForm_linToMatrix, hgrad_χ]
        have hg : g_iso.linearIsometryEquiv.symm = b_iso := by
          ext v; simp [g_iso]
        simp only [hg, g_iso, LinearIsometryEquiv.coe_toAffineIsometryEquiv,
          LinearIsometryEquiv.apply_symm_apply, LinearIsometryEquiv.symm_apply_apply]
      rw [h1]
      have hpre : b_iso.symm ⁻¹' (V : Set (WithLp 2 (ℝ × E))) = V' := rfl
      rw [← hpre]
      exact hmp_b.setIntegral_preimage_emb b_iso.symm.toHomeomorph.measurableEmbedding
        (fun z ↦ ⟪∇ (χ : WithLp 2 (ℝ × E) → ℝ) z, reflectedChartOp φ z (W1p.gradient u_V z)⟫_ℝ) V
    have hRHS_eq : -∫ y in V', ⟪F' y, ∇ (φ' : EuclideanSpace ℝ (Fin d) → ℝ) y⟫_ℝ =
        -∫ z in V, ⟪F z, ∇ (χ : WithLp 2 (ℝ × E) → ℝ) z⟫_ℝ := by
      congr 1
      have hcongr : ∀ y, ⟪F' y, ∇ (φ' : EuclideanSpace ℝ (Fin d) → ℝ) y⟫_ℝ =
          ⟪F (b_iso.symm y), ∇ (χ : WithLp 2 (ℝ × E) → ℝ) (b_iso.symm y)⟫_ℝ := fun y ↦ by
        rw [hgrad_χ, LinearIsometryEquiv.apply_symm_apply]
        dsimp only [F']
        rw [← b_iso.inner_map_map, LinearIsometryEquiv.apply_symm_apply]
      simp_rw [hcongr]
      have hpre : b_iso.symm ⁻¹' (V : Set (WithLp 2 (ℝ × E))) = V' := rfl
      rw [← hpre]
      exact hmp_b.setIntegral_preimage_emb b_iso.symm.toHomeomorph.measurableEmbedding
        (fun z ↦ ⟪F z, ∇ (χ : WithLp 2 (ℝ × E) → ℝ) z⟫_ℝ) V
    rw [hLHS_eq, hRHS_eq]
    exact hweak_V χ
  have hw_cont : ContinuousOn (preciseRepresentative volume (W1p.value u' :
      EuclideanSpace ℝ (Fin d) → ℝ)) V' :=
    PDE.continuousOn_preciseRepresentative_of_forall_divergence_memLp hq2 hqd ha_ell ha_meas
      hF'_mem hu'_weak
  set w' := preciseRepresentative volume (W1p.value u' : EuclideanSpace ℝ (Fin d) → ℝ)
  have hu'w : W1p.value u' =ᵐ[volume.restrict V'] w' := W1p.ae_eq_preciseRepresentative u'
  refine ⟨fun z ↦ w' (b_iso z), hw_cont.comp b_iso.continuous.continuousOn fun z hz ↦ by
    simpa [V', g_iso] using hz, ?_⟩
  have hmp : MeasurePreserving b_iso (volume.restrict V) (volume.restrict V') := by
    have hpre : (V : Set (WithLp 2 (ℝ × E))) = b_iso ⁻¹' V' := by
      ext z; simp [V', g_iso]
    rw [hpre]
    exact b_iso.measurePreserving.restrict_preimage V'.isOpen.measurableSet
  filter_upwards [hmp.quasiMeasurePreserving.ae_eq_comp
    ((W1p.value_compAffineIsometryEquivL_ae g_iso (U := V') rfl u_V).symm.trans hu'w)] with z hz
  simpa [g_iso] using hz

end ReflectedDeGiorgi

/-! ### Section 2: Local boundary continuity via flattening and even reflection -/

section LocalBoundaryContinuity

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- The topological support of `∇ f` is contained in `tsupport f`. -/
private lemma tsupport_gradient_subset {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [CompleteSpace X] {f : X → ℝ} : tsupport (∇ f) ⊆ tsupport f := by
  refine closure_minimal (fun x hx ↦ ?_) (isClosed_tsupport f)
  by_contra hnot
  have hev : f =ᶠ[𝓝 x] 0 := notMem_tsupport_iff_eventuallyEq.1 hnot
  have hf0 : fderiv ℝ f x = 0 := by rw [hev.fderiv_eq]; simp
  exact hx (by simp [gradient, hf0])

/-- Evaluate the Steklov boundary surface integral against the evenly reflected chart test function
as `-∫ z in V, ⟪F z, ∇ χ z⟫_ℝ`. -/
private lemma localChart_surface_rhs_eq
    {Ω : Opens (WithLp 2 (ℝ × E))} {L : ℝ≥0}
    {e : WithLp 2 (ℝ × E) ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × E)} {φ : E → ℝ} {a b : ℝ}
    (h : (Ω : Set (WithLp 2 (ℝ × E))).IsLipschitzChartWith L e φ a b)
    (hΩ : (Ω : Set (WithLp 2 (ℝ × E))).IsLipschitzDomainWith L)
    (hb : IsBounded (Ω : Set (WithLp 2 (ℝ × E))))
    {σ : ℝ} {u : W1p volume Ω 2}
    {V : Opens (WithLp 2 (ℝ × E))}
    (hΦsymm_cyl : ∀ z ∈ (V : Set (WithLp 2 (ℝ × E))),
      (graphFlattening (⟨φ, h.toIsLipschitzChart.lipschitzWith.continuous⟩ : C(E, ℝ))
        h.toIsLipschitzChart.lipschitzWith.continuous).symm z ∈ normalCylinder a b)
    (hV_refl : ∀ z, normalLinearReflection E z ∈ (V : Set (WithLp 2 (ℝ × E))) ↔
      z ∈ (V : Set (WithLp 2 (ℝ × E))))
    {g₀ : WithLp 2 (ℝ × E) → ℝ} (hg₀_meas : Measurable g₀)
    (hg₀_ae : (W1p.frontierTrace (p := 2) ENNReal.ofNat_ne_top hΩ hb u :
      WithLp 2 (ℝ × E) → ℝ) =ᵐ[frontierSurfaceMeasure (Ω : Set _)] g₀)
    {J_clamped : E → ℝ} (hJ_ae : J_clamped =ᵐ[volume] chartBoundaryJacobian e φ)
    {h_bdry : E → ℝ} {M_bdry : ℝ}
    (hh_bdry_eq : h_bdry = (normalGraphEmbedding φ ⁻¹' normalCylinder a b).indicator
      fun y ↦ 2 * σ * J_clamped y * g₀ (e.symm (normalGraphEmbedding φ y)))
    (hh_bdry_meas : Measurable h_bdry) (hh_bdry_bd : ∀ y, |h_bdry y| ≤ M_bdry)
    (χ : 𝓓(V, ℝ)) {v_χ : W1p volume Ω 2}
    (hvχ_val : W1p.value v_χ =ᵐ[volume.restrict (Ω : Set _)] fun x ↦
      (evenReflectTestFunction χ : WithLp 2 (ℝ × E) → ℝ)
        (graphFlattening (⟨φ, h.toIsLipschitzChart.lipschitzWith.continuous⟩ : C(E, ℝ))
          h.toIsLipschitzChart.lipschitzWith.continuous (e x))) :
    σ * ∫ x in frontier (Ω : Set (WithLp 2 (ℝ × E))),
        (W1p.frontierTrace (p := 2) ENNReal.ofNat_ne_top hΩ hb u : WithLp 2 (ℝ × E) → ℝ) x *
          (W1p.frontierTrace (p := 2) ENNReal.ofNat_ne_top hΩ hb v_χ : WithLp 2 (ℝ × E) → ℝ) x
        ∂μHE[finrank ℝ E] =
      -∫ z in V, ⟪(fun z : WithLp 2 (ℝ × E) ↦
        if 0 < z.fst then WithLp.toLp 2 (h_bdry z.snd, 0) else 0) z,
        ∇ (χ : WithLp 2 (ℝ × E) → ℝ) z⟫_ℝ := by
  let φC : C(E, ℝ) := ⟨φ, h.toIsLipschitzChart.lipschitzWith.continuous⟩
  let Φ := graphFlattening φC φC.continuous
  let R := normalLinearReflection E
  let T := W1p.frontierTrace (p := 2) ENNReal.ofNat_ne_top hΩ hb
  let χe : 𝓓((⊤ : Opens (WithLp 2 (ℝ × E))), ℝ) := evenReflectTestFunction χ
  let P_cyl : Set E := normalGraphEmbedding φ ⁻¹' normalCylinder a b
  have hP_meas : MeasurableSet P_cyl := h.measurableSet_normalGraphEmbedding_preimage_normalCylinder
  have hcont_test : Continuous (fun x ↦ (χe : WithLp 2 (ℝ × E) → ℝ) (Φ (e x))) :=
    χe.continuous.comp (Φ.continuous.comp e.continuous)
  have hTvχ : (T v_χ : WithLp 2 (ℝ × E) → ℝ) =ᵐ[frontierSurfaceMeasure (Ω : Set _)]
      fun x ↦ (χe : WithLp 2 (ℝ × E) → ℝ) (Φ (e x)) :=
    W1p.frontierTrace_ae_eq_of_continuousOn ENNReal.ofNat_ne_top hΩ hb
      hcont_test.continuousOn hvχ_val
  have hzero_out : ∀ x, x ∉ e ⁻¹' normalCylinder a b → χe (Φ (e x)) = 0 := by
    intro x hx
    have hnotV : Φ (e x) ∉ (V : Set (WithLp 2 (ℝ × E))) := fun hmem ↦ by
      have := hΦsymm_cyl (Φ (e x)) hmem
      rw [Φ.symm_apply_apply] at this
      exact hx this
    have hnotRV : R (Φ (e x)) ∉ (V : Set (WithLp 2 (ℝ × E))) := by rwa [hV_refl]
    have h1 : χ (Φ (e x)) = 0 :=
      (notMem_tsupport_iff_eventuallyEq.1 (fun hmem ↦ hnotV (χ.tsupport_subset hmem))).eq_of_nhds
    have h2 : χ (R (Φ (e x))) = 0 :=
      (notMem_tsupport_iff_eventuallyEq.1 (fun hmem ↦ hnotRV (χ.tsupport_subset hmem))).eq_of_nhds
    rw [evenReflectTestFunction_apply, h1, h2, add_zero]
  have hint_surf : Integrable (fun x ↦ g₀ x * χe (Φ (e x)))
      (frontierSurfaceMeasure (Ω : Set (WithLp 2 (ℝ × E)))) := by
    have hint_Tu : Integrable (fun x ↦ (T u : WithLp 2 (ℝ × E) → ℝ) x *
        (T v_χ : WithLp 2 (ℝ × E) → ℝ) x) (frontierSurfaceMeasure (Ω : Set _)) :=
      (Lp.memLp (T u)).integrable_mul (Lp.memLp (T v_χ))
    refine hint_Tu.congr ?_
    filter_upwards [hg₀_ae, hTvχ] with x hx1 hx2
    rw [hx1, hx2]
  have hcongr1 : ∫ x in frontier (Ω : Set (WithLp 2 (ℝ × E))),
        (T u : WithLp 2 (ℝ × E) → ℝ) x * (T v_χ : WithLp 2 (ℝ × E) → ℝ) x
        ∂μHE[finrank ℝ E] =
      ∫ x in frontier (Ω : Set (WithLp 2 (ℝ × E))) ∩ e ⁻¹' normalCylinder a b,
        g₀ x * χe (Φ (e x)) ∂μHE[finrank ℝ E] := by
    have h1 : ∫ x in frontier (Ω : Set (WithLp 2 (ℝ × E))),
          (T u : WithLp 2 (ℝ × E) → ℝ) x * (T v_χ : WithLp 2 (ℝ × E) → ℝ) x
          ∂μHE[finrank ℝ E] =
        ∫ x in frontier (Ω : Set (WithLp 2 (ℝ × E))),
          g₀ x * χe (Φ (e x)) ∂μHE[finrank ℝ E] := by
      refine integral_congr_ae ?_
      filter_upwards [hg₀_ae, hTvχ] with x hx1 hx2
      rw [hx1, hx2]
    rw [h1, inter_comm, ← Measure.restrict_restrict
      ((isOpen_normalCylinder a b).preimage e.continuous).measurableSet]
    symm
    refine setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ ?_
    rw [hzero_out x hx, mul_zero]
  rw [hcongr1]
  have hint_inter : Integrable (fun x ↦ g₀ x * χe (Φ (e x)))
      ((μHE[finrank ℝ E] : Measure (WithLp 2 (ℝ × E))).restrict
        (frontier (Ω : Set (WithLp 2 (ℝ × E))) ∩ e ⁻¹' normalCylinder a b)) :=
    hint_surf.mono_measure (Measure.restrict_mono inter_subset_left le_rfl)
  have hm_prod : Measurable (fun x ↦ g₀ x * χe (Φ (e x))) :=
    hg₀_meas.mul hcont_test.measurable
  rw [integral_frontier_inter_eq h hm_prod hint_inter,
    ← integral_const_mul, ← integral_indicator hP_meas]
  have hsimp : ∫ y : E, P_cyl.indicator (fun y ↦
        σ * (chartBoundaryJacobian e φ y *
          (g₀ (e.symm (normalGraphEmbedding φ y)) *
            χe (Φ (e (e.symm (normalGraphEmbedding φ y))))))) y =
      ∫ y : E, h_bdry y * χ (WithLp.toLp 2 (0, y)) := by
    refine integral_congr_ae ?_
    filter_upwards [hJ_ae] with y hy
    have hΦng : Φ (e (e.symm (normalGraphEmbedding φ y))) = WithLp.toLp 2 ((0 : ℝ), y) := by
      rw [e.apply_symm_apply]
      apply (WithLp.ext_iff 2).2
      apply Prod.ext <;> simp [Φ, φC, normalGraphEmbedding_fst, normalGraphEmbedding_snd]
    have hχe_ng : χe (Φ (e (e.symm (normalGraphEmbedding φ y)))) =
        2 * χ (WithLp.toLp 2 ((0 : ℝ), y)) := by
      rw [hΦng, evenReflectTestFunction_apply, normalLinearReflection_toLp_zero, two_mul]
    rw [hh_bdry_eq]
    by_cases hyP : y ∈ P_cyl
    · rw [indicator_of_mem hyP, indicator_of_mem hyP, hχe_ng, hy]
      ring
    · rw [indicator_of_notMem hyP, indicator_of_notMem hyP, zero_mul]
  rw [hsimp]
  exact integral_mul_testFunction_zero_eq_neg_setIntegral_inner χ hh_bdry_meas hh_bdry_bd

/-- Evaluate the bulk Dirichlet integral `∫_Ω ⟪∇u, ∇v_χ⟫` against the evenly reflected chart test
function as the reflected divergence-form integral `∫_V ⟪∇χ, reflectedChartOp φ · ∇u_V⟫`. -/
private lemma localChart_bulk_lhs_eq
    {Ω : Opens (WithLp 2 (ℝ × E))} {L : ℝ≥0}
    {e : WithLp 2 (ℝ × E) ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × E)} {φ : E → ℝ} {a b : ℝ}
    (h : (Ω : Set (WithLp 2 (ℝ × E))).IsLipschitzChartWith L e φ a b)
    {u : W1p volume Ω 2}
    {ψ : WithLp 2 (ℝ × E) → ℝ} (hψ_smooth : ContDiff ℝ ∞ ψ)
    {Mψ : ℝ} (hMψ_nonneg : 0 ≤ Mψ)
    (hψM : ∀ x ∈ Ω, |ψ x| ≤ Mψ) (hgM : ∀ x ∈ Ω, ‖∇ ψ x‖ ≤ Mψ)
    (hψ_supp_cyl : tsupport ψ ⊆ e ⁻¹' normalCylinder a b)
    {δ r₂ : ℝ} {V : Opens (WithLp 2 (ℝ × E))} (hV_eq : (V : Set (WithLp 2 (ℝ × E))) = ball 0 δ)
    (hψ_one : ∀ w ∈ ball (0 : WithLp 2 (ℝ × E)) (r₂ / 2), ψ (e.symm w) = 1)
    (hgradψ_zero : ∀ w ∈ ball (0 : WithLp 2 (ℝ × E)) (r₂ / 2), ∇ ψ (e.symm w) = 0)
    (hΦsymm_ball : ∀ z ∈ (V : Set (WithLp 2 (ℝ × E))),
      (graphFlattening (⟨φ, h.toIsLipschitzChart.lipschitzWith.continuous⟩ : C(E, ℝ))
        h.toIsLipschitzChart.lipschitzWith.continuous).symm z ∈ ball 0 (r₂ / 2))
    (hV_refl : ∀ z, normalLinearReflection E z ∈ (V : Set (WithLp 2 (ℝ × E))) ↔
      z ∈ (V : Set (WithLp 2 (ℝ × E))))
    (hmem_Ω_iff : ∀ z ∈ (V : Set (WithLp 2 (ℝ × E))),
      e.symm ((graphFlattening (⟨φ, h.toIsLipschitzChart.lipschitzWith.continuous⟩ : C(E, ℝ))
        h.toIsLipschitzChart.lipschitzWith.continuous).symm z) ∈ (Ω : Set (WithLp 2 (ℝ × E))) ↔
        0 < z.fst)
    (χ : 𝓓(V, ℝ)) :
    let hφLip := h.toIsLipschitzChart.lipschitzWith
    let φC : C(E, ℝ) := ⟨φ, hφLip.continuous⟩
    let u_loc := W1p.lipschitzChartLocalizeL h ψ hψ_smooth hMψ_nonneg hψM hgM hψ_supp_cyl u
    let u_flat := W1p.normalEpigraphEquivL (φ := φC) hφLip u_loc
    let u_V := W1p.restrictL (le_top : V ≤ ⊤) (W1p.extendByReflectionL 0 u_flat)
    let v_χ := W1p.restrictL (le_top : Ω ≤ ⊤)
      (W1p.compAffineIsometryEquivL e (U := ⊤) rfl
        (unflattenWholeL (φ := φC) hφLip
          (W1p.ofTestFunctionₗ volume ⊤ 2 (evenReflectTestFunction χ))))
    ∫ x in Ω, ⟪W1p.gradient u x, W1p.gradient v_χ x⟫_ℝ =
      ∫ z in V, ⟪∇ (χ : WithLp 2 (ℝ × E) → ℝ) z,
        reflectedChartOp φ z (W1p.gradient u_V z)⟫_ℝ := by
  intro hφLip φC u_loc u_flat u_V v_χ
  let Φ := graphFlattening φC φC.continuous
  let R := normalLinearReflection E
  let χe : 𝓓((⊤ : Opens (WithLp 2 (ℝ × E))), ℝ) := evenReflectTestFunction χ
  let v_top : W1p volume (⊤ : Opens (WithLp 2 (ℝ × E))) 2 :=
    W1p.ofTestFunctionₗ volume ⊤ 2 χe
  let v_unflat : W1p volume (⊤ : Opens (WithLp 2 (ℝ × E))) 2 :=
    unflattenWholeL (φ := φC) hφLip v_top
  let v_rot : W1p volume (⊤ : Opens (WithLp 2 (ℝ × E))) 2 :=
    W1p.compAffineIsometryEquivL e (U := ⊤) rfl v_unflat
  have hmemH (z : WithLp 2 (ℝ × E)) :
      z ∈ (normalHalfSpace (E := E) 0 : Set (WithLp 2 (ℝ × E))) ↔ 0 < z.fst := by
    rw [SetLike.mem_coe, mem_normalHalfSpace]
  have hv_top_grad : W1p.gradient v_top =ᵐ[volume] ∇ (χe : WithLp 2 (ℝ × E) → ℝ) := by
    rw [show W1p.gradient v_top = gradientTestFunctionLp (mu := volume) (Omega := ⊤) 2 χe from
      W1p.gradient_ofTestFunctionₗ _]
    have h1 : ∀ᵐ x ∂volume, gradientTestFunctionLp (mu := volume) (Omega := ⊤) 2 χe x =
        ∇ (χe : WithLp 2 (ℝ × E) → ℝ) x := by
      simpa only [Opens.coe_top, Measure.restrict_univ] using
        gradientTestFunctionLp_apply_ae (mu := volume) (Omega := ⊤) 2 χe
    exact h1
  have hv_unflat_grad : W1p.gradient v_unflat =ᵐ[volume] fun w ↦
      (graphFlatteningL (fderiv ℝ φ w.snd)).toContinuousLinearMap.adjoint
        (∇ (χe : WithLp 2 (ℝ × E) → ℝ) (Φ w)) := by
    filter_upwards [gradient_unflattenWholeL_ae (φ := φC) hφLip v_top,
      (measurePreserving_graphFlattening φC φC.continuous).quasiMeasurePreserving.ae hv_top_grad,
      ae_differentiableAt_snd hφLip] with w hw1 hw2 hw_diff
    rw [hw1, hw2, fderiv_graphFlattening φC.continuous hw_diff]
    rfl
  have hv_rot_grad : W1p.gradient v_rot =ᵐ[volume] fun x ↦
      e.linearIsometryEquiv.symm
        ((graphFlatteningL (fderiv ℝ φ (e x).snd)).toContinuousLinearMap.adjoint
          (∇ (χe : WithLp 2 (ℝ × E) → ℝ) (Φ (e x)))) := by
    have h1 : W1p.gradient v_rot =ᵐ[volume] fun x ↦
        e.linearIsometryEquiv.symm (W1p.gradient v_unflat (e x)) := by
      simpa only [Opens.coe_top, Measure.restrict_univ] using
        W1p.gradient_compAffineIsometryEquivL_ae e (U := ⊤) rfl v_unflat
    filter_upwards [h1, e.measurePreserving.quasiMeasurePreserving.ae hv_unflat_grad] with x hx1 hx2
    rw [hx1, hx2]
  have hvχ_grad : W1p.gradient v_χ =ᵐ[volume.restrict (Ω : Set _)] fun x ↦
      e.linearIsometryEquiv.symm
        ((graphFlatteningL (fderiv ℝ φ (e x).snd)).toContinuousLinearMap.adjoint
          (∇ (χe : WithLp 2 (ℝ × E) → ℝ) (Φ (e x)))) :=
    (W1p.gradient_restrictL_ae (le_top : Ω ≤ ⊤) v_rot).trans (ae_restrict_of_ae hv_rot_grad)
  let Vpos : Set (WithLp 2 (ℝ × E)) :=
    (V : Set (WithLp 2 (ℝ × E))) ∩ (normalHalfSpace (E := E) 0 : Set (WithLp 2 (ℝ × E)))
  let Vneg : Set (WithLp 2 (ℝ × E)) :=
    (V : Set (WithLp 2 (ℝ × E))) ∩ {z | z.fst < 0}
  have hVpos_meas : MeasurableSet Vpos :=
    V.isOpen.measurableSet.inter (normalHalfSpace (E := E) 0).isOpen.measurableSet
  have hVneg_meas : MeasurableSet Vneg :=
    V.isOpen.measurableSet.inter
      (isOpen_lt (WithLp.fstL 2 ℝ ℝ E).continuous continuous_const).measurableSet
  have hΦe_mp : MeasurePreserving (fun z ↦ e.symm (Φ.symm z)) volume volume :=
    e.symm.measurePreserving.comp (measurePreserving_graphFlattening_symm φC φC.continuous)
  have hu_flat_grad_Vpos : ∀ᵐ z ∂volume.restrict Vpos,
      e.linearIsometryEquiv (W1p.gradient u (e.symm (Φ.symm z))) =
        (graphFlatteningL (fderiv ℝ φ z.snd)).toContinuousLinearMap.adjoint
          (W1p.gradient u_flat z) := by
    have hloc :=
      gradient_lipschitzChartLocalizeL_ae_of_supp h hψ_smooth hMψ_nonneg hψM hgM hψ_supp_cyl u
    have hflat := W1p.gradient_normalEpigraphEquivL_ae (φ := φC) hφLip u_loc
    have hΦsymm_pre : (normalHalfSpace (E := E) 0 : Set (WithLp 2 (ℝ × E))) =
        Φ.symm ⁻¹' (normalEpigraph φC : Set (WithLp 2 (ℝ × E))) := by
      ext z; simp [Φ, φC]
    have hmp_H : MeasurePreserving Φ.symm
        (volume.restrict (normalHalfSpace (E := E) 0))
        (volume.restrict (normalEpigraph φC)) := by
      rw [hΦsymm_pre]
      exact (measurePreserving_graphFlattening_symm φC φC.continuous).restrict_preimage
        (normalEpigraph φC).isOpen.measurableSet
    have hloc_pull : ∀ᵐ z ∂volume.restrict (normalHalfSpace (E := E) 0),
        W1p.gradient u_loc (Φ.symm z) =
          (Ω : Set _).indicator (fun x ↦
            e.linearIsometryEquiv (ψ x • W1p.gradient u x + W1p.value u x • ∇ ψ x))
            (e.symm (Φ.symm z)) := hmp_H.quasiMeasurePreserving.ae hloc
    filter_upwards [ae_restrict_of_ae_restrict_of_subset inter_subset_right hflat,
      ae_restrict_of_ae_restrict_of_subset inter_subset_right hloc_pull,
      ae_restrict_of_ae (ae_differentiableAt_snd hφLip), ae_restrict_mem hVpos_meas]
      with z hfz hlz hdiff hz
    have hzΩ : e.symm (Φ.symm z) ∈ (Ω : Set (WithLp 2 (ℝ × E))) :=
      (hmem_Ω_iff z hz.1).2 ((hmemH z).1 hz.2)
    have hball := hΦsymm_ball z hz.1
    rw [indicator_of_mem hzΩ, hψ_one _ hball, hgradψ_zero _ hball, one_smul, smul_zero,
      add_zero] at hlz
    have hfd_symm : fderiv ℝ Φ.symm z =
        (graphFlatteningL (-fderiv ℝ φ z.snd)).toContinuousLinearMap := by
      have hsymm_eq : Φ.symm = graphFlattening (-φC) (-φC).continuous :=
        graphFlattening_symm φC φC.continuous
      rw [hsymm_eq, fderiv_graphFlattening (-φC).continuous hdiff.neg]
      have hfn : fderiv ℝ (⇑(-φC)) z.snd = -fderiv ℝ φ z.snd := by
        change fderiv ℝ (fun y ↦ -φ y) z.snd = -fderiv ℝ φ z.snd
        exact fderiv_neg
      rw [hfn]
    rw [hfz, hlz, hfd_symm]
    have hinv : (graphFlatteningL (fderiv ℝ φ z.snd)).toContinuousLinearMap.adjoint.comp
        (graphFlatteningL (-fderiv ℝ φ z.snd)).toContinuousLinearMap.adjoint =
        ContinuousLinearMap.id ℝ _ := by
      rw [← ContinuousLinearMap.adjoint_comp]
      have hc : (graphFlatteningL (-fderiv ℝ φ z.snd)).toContinuousLinearMap.comp
          (graphFlatteningL (fderiv ℝ φ z.snd)).toContinuousLinearMap =
          ContinuousLinearMap.id ℝ _ := by
        ext w; simp [← graphFlatteningL_symm]
      rw [hc, ContinuousLinearMap.adjoint_id]
    exact (congrFun (congrArg DFunLike.coe hinv)
      (e.linearIsometryEquiv (W1p.gradient u (e.symm (Φ.symm z))))).symm
  have hΩ_to_Vpos : ∫ x in Ω, ⟪W1p.gradient u x, W1p.gradient v_χ x⟫_ℝ =
      ∫ z in Vpos, ⟪∇ (χe : WithLp 2 (ℝ × E) → ℝ) z,
        reflectedChartOp φ z (W1p.gradient u_flat z)⟫_ℝ := by
    let ΩV : Set (WithLp 2 (ℝ × E)) :=
      (Ω : Set (WithLp 2 (ℝ × E))) ∩ {x | Φ (e x) ∈ (V : Set (WithLp 2 (ℝ × E)))}
    have hΩV_meas : MeasurableSet ΩV :=
      Ω.isOpen.measurableSet.inter
        (V.isOpen.preimage (Φ.continuous.comp e.continuous)).measurableSet
    have hzero_grad : ∀ x, Φ (e x) ∉ (V : Set (WithLp 2 (ℝ × E))) →
        ∇ (χe : WithLp 2 (ℝ × E) → ℝ) (Φ (e x)) = 0 := by
      intro x hx
      have hnotRV : R (Φ (e x)) ∉ (V : Set (WithLp 2 (ℝ × E))) := by rwa [hV_refl]
      have h1 : ∇ (χ : WithLp 2 (ℝ × E) → ℝ) (Φ (e x)) = 0 := by
        have h0 := notMem_tsupport_iff_eventuallyEq.1 (fun hm ↦ hx (χ.tsupport_subset hm))
        simp [gradient, h0.fderiv_eq]
      have h2 : ∇ (χ : WithLp 2 (ℝ × E) → ℝ) (R (Φ (e x))) = 0 := by
        have h0 := notMem_tsupport_iff_eventuallyEq.1 (fun hm ↦ hnotRV (χ.tsupport_subset hm))
        simp [gradient, h0.fderiv_eq]
      rw [gradient_evenReflectTestFunction, h1, h2, map_zero, add_zero]
    have hstep1 : ∫ x in Ω, ⟪W1p.gradient u x, W1p.gradient v_χ x⟫_ℝ =
        ∫ x in ΩV, ⟪W1p.gradient u x,
          e.linearIsometryEquiv.symm
            ((graphFlatteningL (fderiv ℝ φ (e x).snd)).toContinuousLinearMap.adjoint
              (∇ (χe : WithLp 2 (ℝ × E) → ℝ) (Φ (e x))))⟫_ℝ := by
      rw [integral_congr_ae (hvχ_grad.mono fun x hx ↦ by rw [hx]),
        ← integral_indicator Ω.isOpen.measurableSet, ← integral_indicator hΩV_meas]
      refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
      by_cases hxΩ : x ∈ (Ω : Set (WithLp 2 (ℝ × E)))
      · by_cases hxV : Φ (e x) ∈ (V : Set (WithLp 2 (ℝ × E)))
        · rw [indicator_of_mem hxΩ, indicator_of_mem (s := ΩV) ⟨hxΩ, hxV⟩]
        · rw [indicator_of_mem hxΩ, indicator_of_notMem (s := ΩV) (fun h' ↦ hxV h'.2)]
          dsimp only
          rw [hzero_grad x hxV, map_zero, map_zero, inner_zero_right]
      · rw [indicator_of_notMem hxΩ, indicator_of_notMem (s := ΩV) (fun h' ↦ hxΩ h'.1)]
    have hpre : (fun z ↦ e.symm (Φ.symm z)) ⁻¹' ΩV = Vpos := by
      ext z
      simp only [mem_preimage, ΩV, Vpos, mem_inter_iff, mem_ofPred_eq, e.apply_symm_apply,
        Φ.apply_symm_apply, hmemH]
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h2, (hmem_Ω_iff z h2).1 h1⟩,
        fun ⟨h2, h1⟩ ↦ ⟨(hmem_Ω_iff z h2).2 h1, h2⟩⟩
    have hemb : MeasurableEmbedding (fun z ↦ e.symm (Φ.symm z)) :=
      (Φ.symm.trans e.symm.toHomeomorph).measurableEmbedding
    rw [hstep1, ← hΦe_mp.setIntegral_preimage_emb hemb (fun x ↦
      ⟪W1p.gradient u x, e.linearIsometryEquiv.symm
        ((graphFlatteningL (fderiv ℝ φ (e x).snd)).toContinuousLinearMap.adjoint
          (∇ (χe : WithLp 2 (ℝ × E) → ℝ) (Φ (e x))))⟫_ℝ) ΩV, hpre]
    refine integral_congr_ae ?_
    filter_upwards [hu_flat_grad_Vpos, ae_restrict_mem hVpos_meas] with z hzu hz
    have hfst : 0 ≤ z.fst := le_of_lt ((hmemH z).1 hz.2)
    have h1 : (e (e.symm (Φ.symm z))).snd = z.snd := by
      rw [e.apply_symm_apply]; simp [Φ, φC]
    have h2 : Φ (e (e.symm (Φ.symm z))) = z := by
      rw [e.apply_symm_apply, Φ.apply_symm_apply]
    rw [h1, h2, ← e.linearIsometryEquiv.inner_map_map, LinearIsometryEquiv.apply_symm_apply,
      hzu, reflectedChartOp_apply_of_nonneg φ hfst,
      ← ContinuousLinearMap.adjoint_inner_left, ContinuousLinearMap.adjoint_adjoint,
      real_inner_comm]
  have hG_bound (z : WithLp 2 (ℝ × E)) :
      ‖reflectedChartOp φ z (W1p.gradient u_flat z)‖ ≤
        (1 + (L : ℝ)) ^ 2 * ‖W1p.gradient u_flat z‖ := by
    have h1 := reflectedChartOp_upper hφLip z (reflectedChartOp φ z (W1p.gradient u_flat z))
      (W1p.gradient u_flat z)
    rw [real_inner_self_eq_norm_sq, abs_of_nonneg (sq_nonneg _)] at h1
    by_cases h0 : ‖reflectedChartOp φ z (W1p.gradient u_flat z)‖ = 0
    · rw [h0]; positivity
    · have hpos : 0 < ‖reflectedChartOp φ z (W1p.gradient u_flat z)‖ :=
        lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
      nlinarith
  have hint_term (w : WithLp 2 (ℝ × E) → WithLp 2 (ℝ × E))
      (hw_cont : Continuous w) (hw_comp : HasCompactSupport w) :
      IntegrableOn (fun z ↦ ⟪w z, reflectedChartOp φ z (W1p.gradient u_flat z)⟫_ℝ) Vpos volume := by
    obtain ⟨Mw, hMw⟩ := hw_comp.exists_bound_of_continuous hw_cont
    have hA_meas : AEStronglyMeasurable (fun z ↦ reflectedChartOp φ z (W1p.gradient u_flat z))
        (volume.restrict Vpos) :=
      isBoundedBilinearMap_apply.continuous.comp_aestronglyMeasurable
        ((measurable_reflectedChartOp φ).aestronglyMeasurable.prodMk
          ((Lp.aestronglyMeasurable _).mono_measure
            (Measure.restrict_mono inter_subset_right le_rfl)))
    have hdom_mem : IntegrableOn
        (fun z ↦ (Mw * (1 + (L : ℝ)) ^ 2) * ‖W1p.gradient u_flat z‖) Vpos volume := by
      have hfin : IsFiniteMeasure (volume.restrict Vpos) := by
        refine ⟨?_⟩
        rw [Measure.restrict_apply_univ]
        exact (measure_mono ((inter_subset_left.trans hV_eq.subset).trans
          ball_subset_closedBall)).trans_lt
          (isCompact_closedBall (0 : WithLp 2 (ℝ × E)) δ).measure_lt_top
      exact (((Lp.memLp (W1p.gradient u_flat)).mono_measure
        (Measure.restrict_mono inter_subset_right le_rfl)).norm.integrable one_le_two).const_mul _
    refine hdom_mem.mono' (hw_cont.aestronglyMeasurable.inner hA_meas)
      (Eventually.of_forall fun z ↦ ?_)
    rw [Real.norm_eq_abs]
    calc |⟪w z, reflectedChartOp φ z (W1p.gradient u_flat z)⟫_ℝ|
        ≤ ‖w z‖ * ‖reflectedChartOp φ z (W1p.gradient u_flat z)‖ := abs_real_inner_le_norm _ _
      _ ≤ Mw * ((1 + (L : ℝ)) ^ 2 * ‖W1p.gradient u_flat z‖) :=
        mul_le_mul (hMw z) (hG_bound z) (norm_nonneg _) (le_trans (norm_nonneg _) (hMw z))
      _ = Mw * (1 + (L : ℝ)) ^ 2 * ‖W1p.gradient u_flat z‖ := by ring
  have hgradχ_cont : Continuous (∇ (χ : WithLp 2 (ℝ × E) → ℝ)) :=
    (InnerProductSpace.toDual ℝ _).symm.continuous.comp (χ.contDiff.continuous_fderiv (by simp))
  have hgradχ_comp : HasCompactSupport (∇ (χ : WithLp 2 (ℝ × E) → ℝ)) :=
    HasCompactSupport.of_support_subset_isCompact χ.hasCompactSupport
      ((subset_tsupport _).trans tsupport_gradient_subset)
  have hRgrad_cont : Continuous (fun z ↦ R (∇ (χ : WithLp 2 (ℝ × E) → ℝ) (R z))) :=
    R.continuous.comp (hgradχ_cont.comp R.continuous)
  have hRgrad_comp : HasCompactSupport (fun z ↦ R (∇ (χ : WithLp 2 (ℝ × E) → ℝ) (R z))) :=
    (hgradχ_comp.comp_homeomorph R.toHomeomorph).comp_left R.map_zero
  have hsplit_Vpos : ∫ z in Vpos, ⟪∇ (χe : WithLp 2 (ℝ × E) → ℝ) z,
        reflectedChartOp φ z (W1p.gradient u_flat z)⟫_ℝ =
      (∫ z in Vpos, ⟪∇ (χ : WithLp 2 (ℝ × E) → ℝ) z,
        reflectedChartOp φ z (W1p.gradient u_flat z)⟫_ℝ) +
      (∫ z in Vpos, ⟪R (∇ (χ : WithLp 2 (ℝ × E) → ℝ) (R z)),
        reflectedChartOp φ z (W1p.gradient u_flat z)⟫_ℝ) := by
    rw [← integral_add (hint_term _ hgradχ_cont hgradχ_comp)
      (hint_term _ hRgrad_cont hRgrad_comp)]
    refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
    dsimp only
    rw [gradient_evenReflectTestFunction, inner_add_left]
  have huV_grad : W1p.gradient u_V =ᵐ[volume.restrict (V : Set _)] fun z ↦
      (normalHalfSpace (E := E) 0 : Set _).indicator (W1p.gradient u_flat) z +
        R ((normalHalfSpace (E := E) 0 : Set _).indicator (W1p.gradient u_flat) (R z)) := by
    have hR0 : ∀ z, normalReflection E 0 z = R z := fun z ↦ by
      simp [R, normalReflection_apply, normalLinearReflection_apply]
    filter_upwards [W1p.gradient_restrictL_ae (le_top : V ≤ ⊤) (W1p.extendByReflectionL 0 u_flat),
      ae_restrict_of_ae (W1p.gradient_extendByReflectionL_ae 0 u_flat)] with z hz1 hz2
    rw [hz1, hz2, hR0 z]
  have hpos_ae : (fun z ↦ ⟪∇ (χ : WithLp 2 (ℝ × E) → ℝ) z,
        reflectedChartOp φ z (W1p.gradient u_flat z)⟫_ℝ) =ᵐ[volume.restrict Vpos]
      fun z ↦ ⟪∇ (χ : WithLp 2 (ℝ × E) → ℝ) z,
        reflectedChartOp φ z (W1p.gradient u_V z)⟫_ℝ := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset inter_subset_left huV_grad,
      ae_restrict_mem hVpos_meas] with z hzu hz
    have hzH : z ∈ (normalHalfSpace (E := E) 0 : Set (WithLp 2 (ℝ × E))) := hz.2
    have hRzH : R z ∉ (normalHalfSpace (E := E) 0 : Set (WithLp 2 (ℝ × E))) := by
      rw [hmemH]
      have hpos : 0 < z.fst := (hmemH z).1 hz.2
      simp only [R, normalLinearReflection_apply, WithLp.toLp_fst, not_lt]
      linarith
    rw [hzu, indicator_of_mem hzH, indicator_of_notMem hRzH, map_zero, add_zero]
  have hpreR : R ⁻¹' Vpos = Vneg := by
    ext z
    simp only [mem_preimage, Vpos, Vneg, mem_inter_iff, mem_ofPred_eq, hmemH]
    rw [hV_refl, normalLinearReflection_apply, WithLp.toLp_fst, neg_pos]
  have hneg_ae : (fun z ↦ ⟪R (∇ (χ : WithLp 2 (ℝ × E) → ℝ) (R (R z))),
        reflectedChartOp φ (R z) (W1p.gradient u_flat (R z))⟫_ℝ) =ᵐ[volume.restrict Vneg]
      fun z ↦ ⟪∇ (χ : WithLp 2 (ℝ × E) → ℝ) z,
        reflectedChartOp φ z (W1p.gradient u_V z)⟫_ℝ := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset inter_subset_left huV_grad,
      ae_restrict_mem hVneg_meas] with z hzu hz
    have hz_neg : z.fst < 0 := hz.2
    have hzH : z ∉ (normalHalfSpace (E := E) 0 : Set (WithLp 2 (ℝ × E))) := by
      rw [hmemH]; linarith
    have hRzH : R z ∈ (normalHalfSpace (E := E) 0 : Set (WithLp 2 (ℝ × E))) := by
      rw [hmemH, normalLinearReflection_apply, WithLp.toLp_fst, neg_pos]; exact hz_neg
    have huVz : W1p.gradient u_V z = R (W1p.gradient u_flat (R z)) := by
      rw [hzu, indicator_of_notMem hzH, indicator_of_mem hRzH, zero_add]
    have hRz_fst : 0 ≤ (R z).fst := by
      simp only [R, normalLinearReflection_apply, WithLp.toLp_fst]; linarith
    have hRz_snd : (R z).snd = z.snd := by
      simp only [R, normalLinearReflection_apply, WithLp.toLp_snd]
    rw [normalLinearReflection_normalLinearReflection, huVz,
      reflectedChartOp_apply_of_nonneg φ hRz_fst, reflectedChartOp_apply_of_neg φ hz_neg,
      hRz_snd, normalLinearReflection_normalLinearReflection]
    exact inner_normalLinearReflection_left_eq_right _ _
  have hpos_eq : ∫ z in Vpos, ⟪∇ (χ : WithLp 2 (ℝ × E) → ℝ) z,
        reflectedChartOp φ z (W1p.gradient u_flat z)⟫_ℝ =
      ∫ z in Vpos, ⟪∇ (χ : WithLp 2 (ℝ × E) → ℝ) z,
        reflectedChartOp φ z (W1p.gradient u_V z)⟫_ℝ := integral_congr_ae hpos_ae
  have hneg_eq : ∫ z in Vpos, ⟪R (∇ (χ : WithLp 2 (ℝ × E) → ℝ) (R z)),
        reflectedChartOp φ z (W1p.gradient u_flat z)⟫_ℝ =
      ∫ z in Vneg, ⟪∇ (χ : WithLp 2 (ℝ × E) → ℝ) z,
        reflectedChartOp φ z (W1p.gradient u_V z)⟫_ℝ := by
    rw [← R.measurePreserving.setIntegral_preimage_emb R.toHomeomorph.measurableEmbedding
      (fun z ↦ ⟪R (∇ (χ : WithLp 2 (ℝ × E) → ℝ) (R z)),
        reflectedChartOp φ z (W1p.gradient u_flat z)⟫_ℝ) Vpos, hpreR]
    exact integral_congr_ae hneg_ae
  have hV_union : (V : Set (WithLp 2 (ℝ × E))) =ᵐ[volume] (Vpos ∪ Vneg : Set _) := by
    have hdiff : ((V : Set (WithLp 2 (ℝ × E))) \ (Vpos ∪ Vneg)) ⊆ {z | z.fst = 0} := by
      intro z ⟨hzV, hnot⟩
      by_contra hne0
      rcases lt_or_gt_of_ne hne0 with hlt | hgt
      · exact hnot (Or.inr ⟨hzV, hlt⟩)
      · exact hnot (Or.inl ⟨hzV, (hmemH z).2 hgt⟩)
    have hsub : Vpos ∪ Vneg ⊆ (V : Set (WithLp 2 (ℝ × E))) :=
      union_subset inter_subset_left inter_subset_left
    rw [ae_eq_set]
    exact ⟨measure_mono_null hdiff volume_fst_eq_zero, by simp [sdiff_eq_empty.2 hsub]⟩
  have hdisj : Disjoint Vpos Vneg := Set.disjoint_left.2 fun z h1 h2 ↦
    not_lt.2 (le_of_lt ((hmemH z).1 h1.2)) h2.2
  have hint_Vpos : IntegrableOn
      (fun z ↦ ⟪∇ (χ : WithLp 2 (ℝ × E) → ℝ) z, reflectedChartOp φ z (W1p.gradient u_V z)⟫_ℝ)
      Vpos volume := (hint_term _ hgradχ_cont hgradχ_comp).congr hpos_ae
  have hint_Vneg : IntegrableOn
      (fun z ↦ ⟪∇ (χ : WithLp 2 (ℝ × E) → ℝ) z, reflectedChartOp φ z (W1p.gradient u_V z)⟫_ℝ)
      Vneg volume := by
    have hmp : MeasurePreserving R (volume.restrict Vneg) (volume.restrict Vpos) := by
      rw [← hpreR]; exact R.measurePreserving.restrict_preimage hVpos_meas
    exact (hmp.integrable_comp_of_integrable (hint_term _ hRgrad_cont hRgrad_comp)).congr hneg_ae
  rw [hΩ_to_Vpos, hsplit_Vpos, hpos_eq, hneg_eq, ← setIntegral_union hdisj hVneg_meas
    hint_Vpos hint_Vneg, setIntegral_congr_set hV_union.symm]

/-- Local continuity of a Steklov eigenfunction in an open neighborhood of any boundary point. -/
private lemma exists_local_boundary_continuousOn_of_isSteklovEigenfunction
    {Ω : Opens (WithLp 2 (ℝ × E))} {L : ℝ≥0}
    (hΩ : (Ω : Set (WithLp 2 (ℝ × E))).IsLipschitzDomainWith L)
    (hb : IsBounded (Ω : Set (WithLp 2 (ℝ × E))))
    (hconn : IsPreconnected (Ω : Set (WithLp 2 (ℝ × E))))
    (hne : (Ω : Set (WithLp 2 (ℝ × E))).Nonempty)
    {σ : ℝ} {u : W1p volume Ω 2} (hu : IsSteklovEigenfunction hΩ hb σ u)
    {x₀ : WithLp 2 (ℝ × E)} (hx₀ : x₀ ∈ frontier (Ω : Set (WithLp 2 (ℝ × E)))) :
    ∃ U : Set (WithLp 2 (ℝ × E)), IsOpen U ∧ x₀ ∈ U ∧
      ∃ g : WithLp 2 (ℝ × E) → ℝ, ContinuousOn g U ∧
        W1p.value u =ᵐ[volume.restrict ((Ω : Set (WithLp 2 (ℝ × E))) ∩ U)] g := by
  -- Extract a centered Lipschitz boundary chart `(e, φ, a, b)` at `x₀`.
  obtain ⟨e, φ, a, b, hex₀, h⟩ :=
    (Set.isLipschitzDomainAtWith_iff ..).1 (((Set.isLipschitzDomainWith_iff _ _).1 hΩ).2 x₀ hx₀)
  have hφ0 : φ 0 = 0 := ((Set.isLipschitzChartWith_iff _ L e φ a b).1 h).2.2.1
  have hφLip : LipschitzWith L φ := h.toIsLipschitzChart.lipschitzWith
  have ha_pos : 0 < a := h.toIsLipschitzChart.height_pos
  have hb_pos : 0 < b := h.toIsLipschitzChart.radius_pos
  let φC : C(E, ℝ) := ⟨φ, hφLip.continuous⟩
  let Φ := graphFlattening φC φC.continuous
  let R := normalLinearReflection E
  -- Build a smooth bump cutoff `ψ` supported in `e ⁻¹' normalCylinder a b` and `= 1` near `x₀`.
  let r₂ : ℝ := min a b / 2
  have hr₂ : 0 < r₂ := half_pos (lt_min ha_pos hb_pos)
  let cb : ContDiffBump (0 : WithLp 2 (ℝ × E)) := ⟨r₂ / 2, r₂, half_pos hr₂, half_lt_self hr₂⟩
  let ψ : WithLp 2 (ℝ × E) → ℝ := fun x ↦ cb (e x)
  have he_smooth : ContDiff ℝ ∞ (e : WithLp 2 (ℝ × E) → WithLp 2 (ℝ × E)) := by
    have he_eq : (e : WithLp 2 (ℝ × E) → WithLp 2 (ℝ × E)) =
        fun x ↦ e.linearIsometryEquiv x + e 0 := by
      ext x; simpa [vadd_eq_add] using e.map_vadd (0 : WithLp 2 (ℝ × E)) x
    rw [he_eq]
    exact e.linearIsometryEquiv.contDiff.add contDiff_const
  have hψ_smooth : ContDiff ℝ ∞ ψ := cb.contDiff.comp he_smooth
  have hψ_tsupp : tsupport ψ ⊆ e ⁻¹' closedBall 0 r₂ := by
    have hcomp : tsupport ψ ⊆ e ⁻¹' tsupport cb :=
      closure_minimal (fun x hx ↦ subset_closure hx) ((isClosed_tsupport _).preimage e.continuous)
    have hcb : tsupport cb = closedBall 0 r₂ := by simpa [cb] using cb.tsupport_eq
    simpa [hcb] using hcomp
  have hclosedBall_cyl : closedBall (0 : WithLp 2 (ℝ × E)) r₂ ⊆ normalCylinder a b := by
    intro w hw
    rw [mem_closedBall_zero_iff] at hw
    rw [mem_normalCylinder]
    have hfst : |w.fst| ≤ r₂ := (WithLp.norm_fst_le (x := w)).trans hw
    have hsnd : ‖w.snd‖ ≤ r₂ := (WithLp.norm_snd_le (x := w)).trans hw
    have ha_lt : r₂ < a := (half_lt_self (lt_min ha_pos hb_pos)).trans_le (min_le_left a b)
    have hb_lt : r₂ < b := (half_lt_self (lt_min ha_pos hb_pos)).trans_le (min_le_right a b)
    exact ⟨by linarith [neg_abs_le w.fst], by linarith [le_abs_self w.fst], hsnd.trans_lt hb_lt⟩
  have hψ_supp_cyl : tsupport ψ ⊆ e ⁻¹' normalCylinder a b :=
    hψ_tsupp.trans (preimage_mono hclosedBall_cyl)
  have hψ_compact : HasCompactSupport ψ :=
    HasCompactSupport.of_support_subset_isCompact
      (e.toHomeomorph.isCompact_preimage.2 (isCompact_closedBall (0 : WithLp 2 (ℝ × E)) r₂))
      ((subset_tsupport ψ).trans hψ_tsupp)
  obtain ⟨M₁, hM₁⟩ := hψ_compact.exists_bound_of_continuous hψ_smooth.continuous
  have hgrad_compact : HasCompactSupport (∇ ψ) :=
    HasCompactSupport.of_support_subset_isCompact hψ_compact
      ((subset_tsupport _).trans tsupport_gradient_subset)
  have hgrad_cont : Continuous (∇ ψ) :=
    (InnerProductSpace.toDual ℝ _).symm.continuous.comp (hψ_smooth.continuous_fderiv (by simp))
  obtain ⟨M₂, hM₂⟩ := hgrad_compact.exists_bound_of_continuous hgrad_cont
  let Mψ : ℝ := max (max M₁ M₂) 0
  have hMψ_nonneg : 0 ≤ Mψ := le_max_right _ _
  have hψM : ∀ x ∈ Ω, |ψ x| ≤ Mψ := fun x _ ↦
    (hM₁ x).trans ((le_max_left M₁ M₂).trans (le_max_left _ 0))
  have hgM : ∀ x ∈ Ω, ‖∇ ψ x‖ ≤ Mψ := fun x _ ↦
    (hM₂ x).trans ((le_max_right M₁ M₂).trans (le_max_left _ 0))
  have hψ_one : ∀ w ∈ ball (0 : WithLp 2 (ℝ × E)) (r₂ / 2), ψ (e.symm w) = 1 := fun w hw ↦ by
    dsimp only [ψ]
    rw [e.apply_symm_apply]
    exact cb.one_of_mem_closedBall (ball_subset_closedBall hw)
  have hgradψ_zero : ∀ w ∈ ball (0 : WithLp 2 (ℝ × E)) (r₂ / 2), ∇ ψ (e.symm w) = 0 :=
    fun w hw ↦ by
      have hmem_pre : e.symm w ∈ e ⁻¹' ball (0 : WithLp 2 (ℝ × E)) (r₂ / 2) := by
        simpa only [mem_preimage, e.apply_symm_apply] using hw
      have hev : ψ =ᶠ[𝓝 (e.symm w)] fun _ ↦ (1 : ℝ) := by
        filter_upwards [(isOpen_ball.preimage e.continuous).mem_nhds hmem_pre] with y hy
        dsimp only [ψ]
        exact cb.one_of_mem_closedBall (ball_subset_closedBall hy)
      have hf0 : fderiv ℝ ψ (e.symm w) = 0 := by rw [hev.fderiv_eq]; simp
      simp [gradient, hf0]
  -- Choose the reflection-invariant open ball `V = ball 0 δ` mapped by `Φ.symm` into `B(0, r₂/2)`.
  let δ : ℝ := r₂ / (4 * (1 + (L : ℝ)))
  have hδ : 0 < δ := by positivity
  let V : Opens (WithLp 2 (ℝ × E)) := ⟨ball 0 δ, isOpen_ball⟩
  have hΦsymm_zero : Φ.symm 0 = 0 := by
    apply (WithLp.ext_iff 2).2; apply Prod.ext <;> simp [Φ, φC, hφ0]
  have hΦsymm_ball : ∀ z ∈ (V : Set (WithLp 2 (ℝ × E))), Φ.symm z ∈ ball 0 (r₂ / 2) := by
    intro z hz
    change z ∈ ball 0 δ at hz
    rw [mem_ball_zero_iff] at hz ⊢
    have hLip := (lipschitzWith_graphFlattening_symm (γ := φC) hφLip).dist_le_mul z 0
    rw [hΦsymm_zero, dist_zero_right, dist_zero_right] at hLip
    have h1L : 0 < 1 + (L : ℝ) := by positivity
    have hlt : (1 + (L : ℝ)) * ‖z‖ < r₂ / 4 := by
      calc (1 + (L : ℝ)) * ‖z‖ < (1 + (L : ℝ)) * δ := mul_lt_mul_of_pos_left hz h1L
        _ = r₂ / 4 := by dsimp only [δ]; field_simp
    have hcoef : (((1 + L : ℝ≥0) : ℝ)) = 1 + (L : ℝ) := by push_cast; rfl
    rw [hcoef] at hLip
    linarith [hLip.trans_lt hlt]
  have hΦsymm_cyl : ∀ z ∈ (V : Set (WithLp 2 (ℝ × E))), Φ.symm z ∈ normalCylinder a b :=
    fun z hz ↦ hclosedBall_cyl (ball_subset_closedBall (by
      have := hΦsymm_ball z hz
      rw [mem_ball_zero_iff] at this ⊢; linarith))
  have hV_refl : ∀ z, R z ∈ (V : Set (WithLp 2 (ℝ × E))) ↔ z ∈ (V : Set (WithLp 2 (ℝ × E))) :=
    fun z ↦ by
      change R z ∈ ball 0 δ ↔ z ∈ ball 0 δ
      rw [mem_ball_zero_iff, mem_ball_zero_iff, LinearIsometryEquiv.norm_map]
  have hmem_Ω_iff : ∀ z ∈ (V : Set (WithLp 2 (ℝ × E))),
      e.symm (Φ.symm z) ∈ (Ω : Set (WithLp 2 (ℝ × E))) ↔ 0 < z.fst := by
    intro z hz
    have hm := ((Set.isLipschitzChartWith_iff _ L e φ a b).1 h).2.2.2.2 (Φ.symm z)
      (hΦsymm_cyl z hz)
    rw [hm]; simp [Φ, φC]
  -- Localize, flatten, evenly reflect, and restrict `u` to `V`.
  let u_loc : W1p volume (normalEpigraph φC) 2 :=
    W1p.lipschitzChartLocalizeL h ψ hψ_smooth hMψ_nonneg hψM hgM hψ_supp_cyl u
  let u_flat : W1p volume (normalHalfSpace (E := E) 0) 2 :=
    W1p.normalEpigraphEquivL (φ := φC) hφLip u_loc
  let u_ext : W1p volume (⊤ : Opens (WithLp 2 (ℝ × E))) 2 := W1p.extendByReflectionL 0 u_flat
  let u_V : W1p volume V 2 := W1p.restrictL (le_top : V ≤ ⊤) u_ext
  -- Extract `L^∞` bound and measurable clamped representative of `W1p.frontierTrace u`.
  obtain ⟨Mtr, hMtr_pos, htr_bd, -⟩ :=
    exists_ae_abs_value_le_of_isSteklovEigenfunction hΩ hb hconn hne hu
  let T := W1p.frontierTrace (p := 2) ENNReal.ofNat_ne_top hΩ hb
  let g₀_raw : WithLp 2 (ℝ × E) → ℝ := (Lp.aestronglyMeasurable (T u)).mk (T u)
  have hg₀_raw_meas : Measurable g₀_raw :=
    (Lp.aestronglyMeasurable (T u)).stronglyMeasurable_mk.measurable
  have hg₀_raw_ae : (T u : WithLp 2 (ℝ × E) → ℝ) =ᵐ[frontierSurfaceMeasure (Ω : Set _)] g₀_raw :=
    (Lp.aestronglyMeasurable (T u)).ae_eq_mk
  let g₀ : WithLp 2 (ℝ × E) → ℝ := fun x ↦ max (-Mtr) (min Mtr (g₀_raw x))
  have hg₀_meas : Measurable g₀ := measurable_const.max (measurable_const.min hg₀_raw_meas)
  have hg₀_bd : ∀ x, |g₀ x| ≤ Mtr := fun x ↦ by
    rw [abs_le]; exact ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
  have hg₀_ae : (T u : WithLp 2 (ℝ × E) → ℝ) =ᵐ[frontierSurfaceMeasure (Ω : Set _)] g₀ := by
    filter_upwards [hg₀_raw_ae, htr_bd] with x hx hbd
    have hraw : |g₀_raw x| ≤ Mtr := by rwa [← hx]
    rw [abs_le] at hraw
    dsimp only [g₀]; rw [min_eq_right hraw.2, max_eq_right hraw.1, hx]
  -- Define the clamped boundary weight `h_bdry : E → ℝ` and divergence source `F : X → X`.
  let J_clamped : E → ℝ := fun y ↦ min (√(1 + (L : ℝ) ^ 2)) (chartBoundaryJacobian e φ y)
  have hJ_meas : Measurable J_clamped :=
    measurable_const.min (measurable_chartBoundaryJacobian e φ)
  have hJ_ae : J_clamped =ᵐ[volume] chartBoundaryJacobian e φ :=
    (chartBoundaryJacobian_le_ae (e := e) hφLip).mono fun _ hy ↦ min_eq_right hy
  have hJ_bd : ∀ y, |J_clamped y| ≤ √(1 + (L : ℝ) ^ 2) := fun y ↦ by
    rw [abs_of_nonneg (le_min (Real.sqrt_nonneg _) (chartBoundaryJacobian_nonneg e φ y))]
    exact min_le_left _ _
  let P_cyl : Set E := normalGraphEmbedding φ ⁻¹' normalCylinder a b
  have hP_meas : MeasurableSet P_cyl := h.measurableSet_normalGraphEmbedding_preimage_normalCylinder
  let h_bdry : E → ℝ := P_cyl.indicator fun y ↦
    2 * σ * J_clamped y * g₀ (e.symm (normalGraphEmbedding φ y))
  have hh_bdry_meas : Measurable h_bdry := by
    have hψ_cont : Continuous (fun y : E ↦ e.symm (normalGraphEmbedding φ y)) :=
      e.symm.continuous.comp hφLip.normalGraphEmbedding.continuous
    exact ((measurable_const.mul hJ_meas).mul
      (hg₀_meas.comp hψ_cont.measurable)).indicator hP_meas
  let M_bdry : ℝ := 2 * |σ| * √(1 + (L : ℝ) ^ 2) * Mtr
  have hh_bdry_bd : ∀ y, |h_bdry y| ≤ M_bdry := fun y ↦ by
    dsimp only [h_bdry]
    by_cases hy : y ∈ P_cyl
    · rw [indicator_of_mem hy, abs_mul, abs_mul, abs_mul,
        abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2)]
      have h3 : 2 * |σ| * |J_clamped y| ≤ 2 * |σ| * √(1 + (L : ℝ) ^ 2) :=
        mul_le_mul_of_nonneg_left (hJ_bd y) (by positivity)
      exact mul_le_mul h3 (hg₀_bd _) (abs_nonneg _) (by positivity)
    · rw [indicator_of_notMem hy, abs_zero]; dsimp only [M_bdry]; positivity
  let F : WithLp 2 (ℝ × E) → WithLp 2 (ℝ × E) :=
    fun z ↦ if 0 < z.fst then WithLp.toLp 2 (h_bdry z.snd, 0) else 0
  have hF_meas : Measurable F :=
    Measurable.ite (measurableSet_lt measurable_const (WithLp.fstL 2 ℝ ℝ E).continuous.measurable)
      ((WithLp.homeomorphProd 2 ℝ E).symm.continuous.measurable.comp
        ((hh_bdry_meas.comp (WithLp.sndL 2 ℝ ℝ E).continuous.measurable).prodMk measurable_const))
      measurable_const
  have hF_bd : ∀ z, ‖F z‖ ≤ M_bdry := fun z ↦ by
    dsimp only [F]
    split_ifs
    · have hn : ‖WithLp.toLp 2 (h_bdry z.snd, (0 : E))‖ = |h_bdry z.snd| := by
        refine (sq_eq_sq₀ (norm_nonneg _) (abs_nonneg _)).1 ?_
        rw [WithLp.prod_norm_sq_eq_of_L2]; simp [sq_abs]
      rw [hn]; exact hh_bdry_bd z.snd
    · rw [norm_zero]; dsimp only [M_bdry]; positivity
  -- Verify the divergence-form weak equation on `V` for every test function `χ : 𝓓(V, ℝ)`.
  have hweak_V : ∀ χ : 𝓓(V, ℝ),
      ∫ z in V, ⟪∇ (χ : WithLp 2 (ℝ × E) → ℝ) z,
        reflectedChartOp φ z (W1p.gradient u_V z)⟫_ℝ =
      -∫ z in V, ⟪F z, ∇ (χ : WithLp 2 (ℝ × E) → ℝ) z⟫_ℝ := by
    intro χ
    let χe : 𝓓((⊤ : Opens (WithLp 2 (ℝ × E))), ℝ) := evenReflectTestFunction χ
    let v_top : W1p volume (⊤ : Opens (WithLp 2 (ℝ × E))) 2 := W1p.ofTestFunctionₗ volume ⊤ 2 χe
    let v_unflat : W1p volume (⊤ : Opens (WithLp 2 (ℝ × E))) 2 :=
      unflattenWholeL (φ := φC) hφLip v_top
    let v_rot : W1p volume (⊤ : Opens (WithLp 2 (ℝ × E))) 2 :=
      W1p.compAffineIsometryEquivL e (U := ⊤) rfl v_unflat
    let v_χ : W1p volume Ω 2 := W1p.restrictL (le_top : Ω ≤ ⊤) v_rot
    have hstek : ∫ x in Ω, ⟪W1p.gradient u x, W1p.gradient v_χ x⟫_ℝ =
        σ * ∫ x in frontier (Ω : Set (WithLp 2 (ℝ × E))),
          (T u : WithLp 2 (ℝ × E) → ℝ) x * (T v_χ : WithLp 2 (ℝ × E) → ℝ) x
          ∂μHE[finrank ℝ E] := by
      have heig := ((isSteklovEigenfunction_iff hΩ hb σ u).1 hu).2 v_χ
      rw [L2.inner_def, L2.inner_def] at heig
      have h2 : ∫ x in frontier (Ω : Set (WithLp 2 (ℝ × E))),
            (T u : WithLp 2 (ℝ × E) → ℝ) x * (T v_χ : WithLp 2 (ℝ × E) → ℝ) x
            ∂μHE[finrank ℝ E] =
          ∫ x in frontier (Ω : Set (WithLp 2 (ℝ × E))),
            ⟪(T u : WithLp 2 (ℝ × E) → ℝ) x, (T v_χ : WithLp 2 (ℝ × E) → ℝ) x⟫_ℝ
            ∂μHE[finrank ℝ E] :=
        integral_congr_ae (Eventually.of_forall fun _ ↦ mul_comm _ _)
      rw [h2]
      exact heig
    have hvχ_val : W1p.value v_χ =ᵐ[volume.restrict (Ω : Set _)] fun x ↦ χe (Φ (e x)) := by
      have h1 : W1p.value v_top =ᵐ[volume] (χe : WithLp 2 (ℝ × E) → ℝ) := by
        simpa only [Opens.coe_top, Measure.restrict_univ] using
          W1p.value_ofTestFunctionₗ_ae (mu := volume) (Omega := ⊤) (p := 2) χe
      have h2 : W1p.value v_unflat =ᵐ[volume] fun w ↦ χe (Φ w) := by
        filter_upwards [value_unflattenWholeL_ae (φ := φC) hφLip v_top,
          (measurePreserving_graphFlattening φC φC.continuous).quasiMeasurePreserving.ae h1]
          with w hw1 hw2
        rw [hw1, hw2]
      have h3 : W1p.value v_rot =ᵐ[volume] fun x ↦ χe (Φ (e x)) := by
        have hrot : W1p.value v_rot =ᵐ[volume] fun x ↦ W1p.value v_unflat (e x) := by
          simpa only [Opens.coe_top, Measure.restrict_univ] using
            W1p.value_compAffineIsometryEquivL_ae e (U := ⊤) rfl v_unflat
        filter_upwards [hrot, e.measurePreserving.quasiMeasurePreserving.ae h2] with x hx1 hx2
        rw [hx1, hx2]
      filter_upwards [W1p.value_restrictL_ae (le_top : Ω ≤ ⊤) v_rot, ae_restrict_of_ae h3]
        with x hx1 hx2
      exact hx1.trans hx2
    have hRHS := localChart_surface_rhs_eq h hΩ hb hΦsymm_cyl hV_refl hg₀_meas hg₀_ae hJ_ae
      rfl hh_bdry_meas hh_bdry_bd χ hvχ_val
    have hLHS := localChart_bulk_lhs_eq (u := u) h hψ_smooth hMψ_nonneg hψM hgM hψ_supp_cyl rfl
      hψ_one hgradψ_zero hΦsymm_ball hV_refl hmem_Ω_iff χ
    rw [← hLHS, hstek, hRHS]
  -- Apply De Giorgi interior continuity to `u_V` on `V`.
  obtain ⟨w, hw_cont, hV_ae⟩ :=
    exists_continuousOn_of_reflectedChart_weakEq hφLip u_V hF_meas hF_bd hweak_V
  -- Pull `w` back to the open neighborhood `U := (Φ ∘ e) ⁻¹' V` of `x₀`.
  let U : Set (WithLp 2 (ℝ × E)) := (fun x ↦ Φ (e x)) ⁻¹' (V : Set (WithLp 2 (ℝ × E)))
  have hU_open : IsOpen U := V.isOpen.preimage (Φ.continuous.comp e.continuous)
  have hx₀_U : x₀ ∈ U := by
    simp only [U, mem_preimage, hex₀, V, Opens.coe_mk, mem_ball_zero_iff]
    have hΦ0 : Φ 0 = 0 := by apply (WithLp.ext_iff 2).2; apply Prod.ext <;> simp [Φ, φC, hφ0]
    rw [hΦ0, norm_zero]
    exact hδ
  let g : WithLp 2 (ℝ × E) → ℝ := fun x ↦ w (Φ (e x))
  have hg_cont : ContinuousOn g U :=
    hw_cont.comp (Φ.continuous.comp e.continuous).continuousOn fun x hx ↦ hx
  refine ⟨U, hU_open, hx₀_U, g, hg_cont, ?_⟩
  have hmemH (z : WithLp 2 (ℝ × E)) :
      z ∈ (normalHalfSpace (E := E) 0 : Set (WithLp 2 (ℝ × E))) ↔ 0 < z.fst := by
    rw [SetLike.mem_coe, mem_normalHalfSpace]
  have hmp_Φe : MeasurePreserving (fun x ↦ Φ (e x)) volume volume :=
    (measurePreserving_graphFlattening φC φC.continuous).comp e.measurePreserving
  have hV_ae' : ∀ᵐ z ∂volume, z ∈ (V : Set (WithLp 2 (ℝ × E))) → W1p.value u_V z = w z :=
    (ae_restrict_iff' V.isOpen.measurableSet).1 hV_ae
  have huV_val : ∀ᵐ z ∂volume, z ∈ (V : Set (WithLp 2 (ℝ × E))) → 0 < z.fst →
      W1p.value u_V z = W1p.value u_flat z := by
    have hR0 : ∀ z, normalReflection E 0 z = R z := fun z ↦ by
      simp [R, normalReflection_apply, normalLinearReflection_apply]
    filter_upwards [(ae_restrict_iff' V.isOpen.measurableSet).1
        (W1p.value_restrictL_ae (le_top : V ≤ ⊤) u_ext),
      W1p.value_extendByReflectionL_ae 0 u_flat] with z hz1 hz2 hzV hzpos
    have hzH : z ∈ (normalHalfSpace (E := E) 0 : Set (WithLp 2 (ℝ × E))) := (hmemH z).2 hzpos
    have hRzH : R z ∉ (normalHalfSpace (E := E) 0 : Set (WithLp 2 (ℝ × E))) := by
      rw [hmemH, normalLinearReflection_apply, WithLp.toLp_fst, not_lt]; linarith
    rw [hz1 hzV, hz2, hR0 z, indicator_of_mem hzH, indicator_of_notMem hRzH, add_zero]
  have hu_flat_val : ∀ᵐ z ∂volume, 0 < z.fst → W1p.value u_flat z = W1p.value u_loc (Φ.symm z) :=
    ((ae_restrict_iff' (normalHalfSpace (E := E) 0).isOpen.measurableSet).1
      (W1p.value_normalEpigraphEquivL_ae (φ := φC) hφLip u_loc)).mono
        fun z hz hpos ↦ hz ((hmemH z).2 hpos)
  have hu_loc_val : ∀ᵐ y ∂volume, φ y.snd < y.fst →
      W1p.value u_loc y = (Ω : Set _).indicator (fun x ↦ ψ x • W1p.value u x) (e.symm y) :=
    ((ae_restrict_iff' (normalEpigraph φC).isOpen.measurableSet).1
      (W1p.value_lipschitzChartLocalizeL_ae h hψ_smooth hMψ_nonneg hψM hgM hψ_supp_cyl u)).mono
        fun y hy hlt ↦ hy ((SetLike.mem_coe.trans (mem_normalEpigraph φC y)).2 hlt)
  refine (ae_restrict_iff' (Ω.isOpen.inter hU_open).measurableSet).2 ?_
  filter_upwards [hmp_Φe.quasiMeasurePreserving.ae hV_ae',
    hmp_Φe.quasiMeasurePreserving.ae huV_val,
    hmp_Φe.quasiMeasurePreserving.ae hu_flat_val,
    e.measurePreserving.quasiMeasurePreserving.ae hu_loc_val] with x h1 h2 h3 h4 hx
  have hxΩ : x ∈ (Ω : Set (WithLp 2 (ℝ × E))) := hx.1
  have hxV : Φ (e x) ∈ (V : Set (WithLp 2 (ℝ × E))) := hx.2
  have hpos : 0 < (Φ (e x)).fst := by
    have := (hmem_Ω_iff (Φ (e x)) hxV).1
    rw [Φ.symm_apply_apply, e.symm_apply_apply] at this
    exact this hxΩ
  have hlt : φ (e x).snd < (e x).fst := by
    have : 0 < (e x).fst - φ (e x).snd := by simpa [Φ, φC] using hpos
    linarith
  have hball : e x ∈ ball (0 : WithLp 2 (ℝ × E)) (r₂ / 2) := by
    simpa [Φ.symm_apply_apply] using hΦsymm_ball (Φ (e x)) hxV
  have hψx : ψ x = 1 := by simpa [e.symm_apply_apply] using hψ_one (e x) hball
  have hv1 := h1 hxV
  have hv2 := h2 hxV hpos
  have hv3 := h3 hpos
  have hv4 := h4 hlt
  rw [Φ.symm_apply_apply] at hv3
  rw [e.symm_apply_apply, indicator_of_mem hxΩ, hψx, one_smul] at hv4
  exact hv4.symm.trans (hv3.symm.trans (hv2.symm.trans hv1))

end LocalBoundaryContinuity

/-! ### Section 3: Interior continuity, gluing, and global boundary continuity -/

section GlobalContinuity

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [Nontrivial E]

/-- Every Steklov eigenfunction has a continuous representative on the open interior `Ω`. -/
private lemma exists_interior_continuousOn_of_isSteklovEigenfunction
    {Ω : Opens (WithLp 2 (ℝ × E))} {L : ℝ≥0}
    (hΩ : (Ω : Set (WithLp 2 (ℝ × E))).IsLipschitzDomainWith L)
    (hb : IsBounded (Ω : Set (WithLp 2 (ℝ × E))))
    {σ : ℝ} {u : W1p volume Ω 2} (hu : IsSteklovEigenfunction hΩ hb σ u) :
    ∃ g : WithLp 2 (ℝ × E) → ℝ,
      ContinuousOn g (Ω : Set (WithLp 2 (ℝ × E))) ∧
      W1p.value u =ᵐ[volume.restrict (Ω : Set (WithLp 2 (ℝ × E)))] g := by
  let r : ℝ≥0 := max 2 ((finrank ℝ (WithLp 2 (ℝ × E)) : ℝ≥0) + 1)
  have hr : (2 : ℝ≥0) ≤ r := le_max_left _ _
  have hrn : (finrank ℝ (WithLp 2 (ℝ × E)) : ℝ) < 2 * (r : ℝ) := by
    have h1 : (finrank ℝ (WithLp 2 (ℝ × E)) : ℝ≥0) + 1 ≤ r := le_max_right _ _
    have h2 : (finrank ℝ (WithLp 2 (ℝ × E)) : ℝ) + 1 ≤ (r : ℝ) := by exact_mod_cast h1
    linarith
  refine PDE.exists_continuousOn_ae_eq_of_forall_integral_inner_gradient_eq hr hrn
    (f := fun _ ↦ (0 : ℝ)) (fun K _ _ ↦ MemLp.zero) fun φ ↦ ?_
  have hmem0 : W1p.ofTestFunctionₗ volume Ω 2 φ ∈ w1p0Submodule volume Ω 2 :=
    W1p.ofTestFunctionₗ_mem_w1p0Submodule φ
  have htr0 : W1p.frontierTrace (p := 2) ENNReal.ofNat_ne_top hΩ hb
      (W1p.ofTestFunctionₗ volume Ω 2 φ) = 0 :=
    W1p.w1p0Submodule_le_ker_frontierTrace ENNReal.ofNat_ne_top hΩ hb hmem0
  have heig := ((isSteklovEigenfunction_iff hΩ hb σ u).1 hu).2 (W1p.ofTestFunctionₗ volume Ω 2 φ)
  rw [htr0, inner_zero_right, mul_zero, L2.inner_def] at heig
  have hcongr : ∫ x in Ω, ⟪W1p.gradient u x, ∇ (φ : WithLp 2 (ℝ × E) → ℝ) x⟫_ℝ =
      ∫ x in Ω, ⟪W1p.gradient u x, W1p.gradient (W1p.ofTestFunctionₗ volume Ω 2 φ) x⟫_ℝ := by
    refine integral_congr_ae ?_
    filter_upwards [gradientTestFunctionLp_apply_ae (mu := volume) (Omega := Ω) 2 φ] with x hx
    rw [W1p.gradient_ofTestFunctionₗ, hx]
  rw [hcongr]
  simpa only [real_inner_eq_re_inner, RCLike.re_to_real, zero_mul, integral_zero] using heig

/-- Gluing local continuous representatives agreeing a.e. with `W1p.value u` on `Ω ∩ U` into a
single continuous representative on `closure Ω`. -/
private lemma glue_continuousOn_closure_of_local_ae_eq
    {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]
    [MeasurableSpace X] [BorelSpace X] {Ω : Opens X} {u : W1p volume Ω 2}
    (hloc : ∀ x ∈ closure (Ω : Set X),
      ∃ U : Set X, IsOpen U ∧ x ∈ U ∧
        ∃ g : X → ℝ, ContinuousOn g U ∧ W1p.value u =ᵐ[volume.restrict ((Ω : Set X) ∩ U)] g) :
    ∃ U : X → ℝ, ContinuousOn U (closure (Ω : Set X)) ∧
      W1p.value u =ᵐ[volume.restrict (Ω : Set X)] U := by
  choose V hV_open hxV g hg_cont hgae using fun x : closure (Ω : Set X) ↦ hloc x.1 x.2
  have hagree : ∀ (x y : closure (Ω : Set X)) {z : X},
      z ∈ closure (Ω : Set X) → z ∈ V x → z ∈ V y → g x z = g y z := by
    intro x y z hz hzx hzy
    by_contra hne
    have hcx : ContinuousAt (g x) z := (hg_cont x).continuousAt ((hV_open x).mem_nhds hzx)
    have hcy : ContinuousAt (g y) z := (hg_cont y).continuousAt ((hV_open y).mem_nhds hzy)
    have hne_ev : ∀ᶠ w in 𝓝 z, g x w ≠ g y w :=
      ((hcx.sub hcy).eventually_ne (sub_ne_zero.2 hne)).mono fun w hw ↦ sub_ne_zero.1 hw
    obtain ⟨W, hW_sub, hW_open, hzW⟩ := _root_.mem_nhds_iff.1
      (Filter.inter_mem hne_ev
        (Filter.inter_mem ((hV_open x).mem_nhds hzx) ((hV_open y).mem_nhds hzy)))
    have hne_ΩW : ((Ω : Set X) ∩ W).Nonempty :=
      inter_comm W (Ω : Set X) ▸ _root_.mem_closure_iff.1 hz W hW_open hzW
    have hpos : volume ((Ω : Set X) ∩ W) ≠ 0 :=
      (Ω.isOpen.inter hW_open).measure_ne_zero volume hne_ΩW
    have hneBot : NeBot (ae (volume.restrict ((Ω : Set X) ∩ W))) := by
      rw [ae_neBot]
      intro h0
      exact hpos (by
        simpa [Measure.restrict_apply_univ] using congrArg (fun m : Measure X ↦ m univ) h0)
    have hWx : (Ω : Set X) ∩ W ⊆ (Ω : Set X) ∩ V x :=
      inter_subset_inter_right _ (fun w hw ↦ (hW_sub hw).2.1)
    have hWy : (Ω : Set X) ∩ W ⊆ (Ω : Set X) ∩ V y :=
      inter_subset_inter_right _ (fun w hw ↦ (hW_sub hw).2.2)
    have hae_eq : ∀ᵐ w ∂volume.restrict ((Ω : Set X) ∩ W), g x w = g y w := by
      filter_upwards [ae_restrict_of_ae_restrict_of_subset hWx (hgae x),
        ae_restrict_of_ae_restrict_of_subset hWy (hgae y)] with w h1 h2
      exact h1.symm.trans h2
    have hae_ne : ∀ᵐ w ∂volume.restrict ((Ω : Set X) ∩ W), g x w ≠ g y w := by
      filter_upwards [ae_restrict_mem (Ω.isOpen.inter hW_open).measurableSet] with w hw
      exact (hW_sub hw.2).1
    obtain ⟨w, hweq, hwne⟩ := (hae_eq.and hae_ne).exists
    exact hwne hweq
  let U : X → ℝ := fun z ↦
    @dite _ (z ∈ closure (Ω : Set X)) (Classical.propDecidable _) (fun hz ↦ g ⟨z, hz⟩ z) (fun _ ↦ 0)
  have hU_eq : ∀ (x : closure (Ω : Set X)) {z : X},
      z ∈ closure (Ω : Set X) → z ∈ V x → U z = g x z := by
    intro x z hz hzx
    dsimp only [U]
    simp only [hz, ↓reduceDIte]
    exact hagree ⟨z, hz⟩ x hz (hxV ⟨z, hz⟩) hzx
  refine ⟨U, ?_, ?_⟩
  · intro z hz
    have hev : U =ᶠ[𝓝[closure (Ω : Set X)] z] g ⟨z, hz⟩ := by
      filter_upwards [Filter.inter_mem self_mem_nhdsWithin
        (nhdsWithin_le_nhds ((hV_open ⟨z, hz⟩).mem_nhds (hxV ⟨z, hz⟩)))] with w hw
      exact hU_eq ⟨z, hz⟩ hw.1 hw.2
    exact ((hg_cont ⟨z, hz⟩).continuousAt
      ((hV_open ⟨z, hz⟩).mem_nhds (hxV ⟨z, hz⟩))).continuousWithinAt.congr_of_eventuallyEq
      hev (hU_eq ⟨z, hz⟩ hz (hxV ⟨z, hz⟩))
  · obtain ⟨s, hs_count, hs_union⟩ :=
      TopologicalSpace.isOpen_iUnion_countable V hV_open
    have hΩ_sub : (Ω : Set X) ⊆ ⋃ x ∈ s, (Ω : Set X) ∩ V x := by
      intro z hz
      have hmem : z ∈ ⋃ x, V x :=
        mem_iUnion.2 ⟨⟨z, subset_closure hz⟩, hxV ⟨z, subset_closure hz⟩⟩
      rw [← hs_union] at hmem
      obtain ⟨x, hxs, hzx⟩ := mem_iUnion₂.1 hmem
      exact mem_iUnion₂.2 ⟨x, hxs, hz, hzx⟩
    have hpiece : ∀ x ∈ s, W1p.value u =ᵐ[volume.restrict ((Ω : Set X) ∩ V x)] U := by
      intro x _
      filter_upwards [hgae x, ae_restrict_mem (Ω.isOpen.inter (hV_open x)).measurableSet]
        with z hz hmem
      rw [hz, hU_eq x (subset_closure hmem.1) hmem.2]
    have hunion : W1p.value u =ᵐ[volume.restrict (⋃ x ∈ s, (Ω : Set X) ∩ V x)] U :=
      (ae_restrict_biUnion_iff (μ := volume) (fun x ↦ (Ω : Set X) ∩ V x) hs_count
        (fun z ↦ W1p.value u z = U z)).2 hpiece
    exact ae_restrict_of_ae_restrict_of_subset hΩ_sub hunion

/-- **Boundary continuity of Steklov eigenfunctions**: on a bounded connected Lipschitz domain
`Ω ⊂ ℝ × E` (`dim E ≥ 1`), every Steklov eigenfunction `u ∈ H¹(Ω)` admits a representative `U`
continuous on `closure Ω` agreeing a.e. with `W1p.value u` on `Ω` and a.e. with
`W1p.frontierTrace u` on `frontier Ω`. -/
theorem exists_continuousOn_closure_of_isSteklovEigenfunction
    {Ω : Opens (WithLp 2 (ℝ × E))} {L : ℝ≥0}
    (hΩ : (Ω : Set (WithLp 2 (ℝ × E))).IsLipschitzDomainWith L)
    (hb : IsBounded (Ω : Set (WithLp 2 (ℝ × E))))
    (hconn : IsPreconnected (Ω : Set (WithLp 2 (ℝ × E))))
    (hne : (Ω : Set (WithLp 2 (ℝ × E))).Nonempty)
    {σ : ℝ} {u : W1p volume Ω 2} (hu : IsSteklovEigenfunction hΩ hb σ u) :
    ∃ U : WithLp 2 (ℝ × E) → ℝ,
      ContinuousOn U (closure (Ω : Set (WithLp 2 (ℝ × E)))) ∧
      W1p.value u =ᵐ[volume.restrict (Ω : Set (WithLp 2 (ℝ × E)))] U ∧
      (W1p.frontierTrace (p := 2) ENNReal.ofNat_ne_top hΩ hb u :
        WithLp 2 (ℝ × E) → ℝ) =ᵐ[frontierSurfaceMeasure (Ω : Set (WithLp 2 (ℝ × E)))] U := by
  obtain ⟨g_int, hg_int_cont, hg_int_ae⟩ :=
    exists_interior_continuousOn_of_isSteklovEigenfunction hΩ hb hu
  obtain ⟨U, hU_cont, hU_ae⟩ := glue_continuousOn_closure_of_local_ae_eq (u := u) fun x hx ↦ by
    rw [closure_eq_self_union_frontier] at hx
    rcases hx with hxΩ | hxfr
    · exact ⟨Ω, Ω.isOpen, hxΩ, g_int, hg_int_cont, by simpa only [inter_self] using hg_int_ae⟩
    · exact exists_local_boundary_continuousOn_of_isSteklovEigenfunction hΩ hb hconn hne hu hxfr
  exact ⟨U, hU_cont, hU_ae,
    W1p.frontierTrace_ae_eq_of_continuousOn ENNReal.ofNat_ne_top hΩ hb hU_cont hU_ae⟩

end GlobalContinuity

end TauCeti
