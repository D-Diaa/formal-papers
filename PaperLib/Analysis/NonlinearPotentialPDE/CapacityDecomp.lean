/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.NonlinearPotentialPDE.DiffuseExtraction

import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Data.Nat.Pairing
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.MeasureTheory.Function.Lp.ApproximateIdentity

/-!
# Boccardo–Gallouët–Orsina Capacity Decomposition

Pure-proof under standard Lean axioms of the Boccardo–Gallouët–Orsina (1996) / Dal
Maso–Murat–Orsina–Prignet (1999,
Lemma 2.1) capacity decomposition theorem for finite Borel measures on bounded open domains
$\Omega \subseteq \mathbb{R}^N$:

1. Smooth Urysohn cutoffs and mollifier redistribution: for a compactly supported finite Borel
   measure $\eta = -\mathrm{div}\,g$ on $\Omega$ with $g \in L^{p'}(\Omega; \mathbb{R}^N)$ and
   any $\delta > 0$, mollification produces $\tilde{f} \in L^1(\Omega)$ and
   $\tilde{g} \in L^{p'}(\Omega; \mathbb{R}^N)$ with $\eta = \tilde{f} - \mathrm{div}\,\tilde{g}$,
   $\|\tilde{f}\|_{L^1(\Omega)} \le \eta(\mathbb{R}^N) + \delta$, and
   $\|\tilde{g}\|_{L^{p'}(\Omega)} \le \delta$.
2. Compact exhaustion, Banach-space summation, and `C¹` approximation
   (`TauCeti.PDE.boccardoGallouetOrsina_capacityDecomp_proof`): combines
   `exists_diffuse_singular_decomp`, `exists_diffuse_divergence_series`, and mollifier
   redistribution on disjoint compact shells $B_m = K_m \setminus K_{m-1}$ exhausting $\Omega$ to
   obtain $\mu|_\Omega = \mu_0|_\Omega + \mu_s|_\Omega$ with $\mu_0 = f - \mathrm{div}\,g$,
   $f \in L^1(\Omega)$, $g \in L^{p/(p-1)}(\Omega; \mathbb{R}^N)$.
-/

public section
noncomputable section

open Filter Function MeasureTheory Metric Set TopologicalSpace
open scoped ContDiff Convolution Distributions ENNReal Gradient InnerProductSpace NNReal Topology

namespace TauCeti.PDE

/-! ### 1. Finite-Measure Helpers and Smooth Urysohn Cutoff -/

section Helpers

variable {N : ℕ}

private lemma memLp_integrable_of_isFinite {α E : Type*} [MeasurableSpace α]
    [NormedAddCommGroup E] {μ : Measure α} [hμ : IsFiniteMeasure μ] {q : ℝ≥0∞} {f : α → E}
    (hf : MemLp f q μ) (hq : 1 ≤ q) : Integrable f μ :=
  hf.integrable hq

private lemma integrable_of_bound_of_isFinite {α E : Type*} [MeasurableSpace α]
    [NormedAddCommGroup E] {μ : Measure α} [hμ : IsFiniteMeasure μ] {f : α → E}
    (hf : AEStronglyMeasurable f μ) (C : ℝ) (hC : ∀ᵐ x ∂μ, ‖f x‖ ≤ C) : Integrable f μ :=
  Integrable.of_bound hf C hC

private lemma integrable_const_of_isFinite {α E : Type*} [MeasurableSpace α]
    [NormedAddCommGroup E] {μ : Measure α} [hμ : IsFiniteMeasure μ] (c : E) :
    Integrable (fun _ : α ↦ c) μ :=
  integrable_const c

private lemma aestronglyMeasurable_clm_apply {α E F : Type*} [MeasurableSpace α]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {μ : Measure α} {A : α → E →L[ℝ] F} {v : α → E}
    (hA : AEStronglyMeasurable A μ) (hv : AEStronglyMeasurable v μ) :
    AEStronglyMeasurable (fun x ↦ A x (v x)) μ :=
  (isBoundedBilinearMap_apply (𝕜 := ℝ) (E := E) (F := F)).continuous.comp_aestronglyMeasurable₂
    hA hv

private lemma tendsto_eLpNorm_normed_convolution_sub_of_ge_one {E F : Type*} [MeasurableSpace E]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {μ : Measure E} [μ.IsAddHaarMeasure] {q : ℝ≥0∞} [hq : Fact (1 ≤ q)] (hq_top : q ≠ (∞ : ℝ≥0∞))
    {phi : ℕ → ContDiffBump (0 : E)} (hphi : Tendsto (fun i ↦ (phi i).rOut) atTop (𝓝 0))
    {f : E → F} (hf : MemLp f q μ) :
    Tendsto (fun i ↦ eLpNorm ((phi i).normed μ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] f - f) q μ)
      atTop (𝓝 0) :=
  TauCeti.tendsto_eLpNorm_normed_convolution_sub hq_top hphi hf

private lemma memLp_normed_convolution_of_ge_one {E F : Type*} [MeasurableSpace E]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {μ : Measure E} [μ.IsAddHaarMeasure] {q : ℝ≥0∞} [hq : Fact (1 ≤ q)] (hq_top : q ≠ (∞ : ℝ≥0∞))
    (phi : ContDiffBump (0 : E)) {f : E → F} (hf : MemLp f q μ) :
    MemLp (phi.normed μ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] f) q μ :=
  (Lp.memLp (TauCeti.normedBumpLp hq_top phi μ (hf.toLp f))).ae_eq
    (TauCeti.normedBumpLp_ae_eq_convolution hq_top phi hf)

/-- Smooth Urysohn cutoff: for compact `K ⊆ U` open in `ℝ^N`, there exists `χ ∈ C_c^∞(U)` with
`0 ≤ χ ≤ 1` everywhere and `χ = 1` on `K`. -/
private lemma exists_smoothUrysohn_subset_open
    {K U : Set (EuclideanSpace ℝ (Fin N))} (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U) :
    ∃ χ : EuclideanSpace ℝ (Fin N) → ℝ,
      ContDiff ℝ ∞ χ ∧ HasCompactSupport χ ∧ tsupport χ ⊆ U ∧
      (∀ x, 0 ≤ χ x ∧ χ x ≤ 1) ∧ (∀ x ∈ K, χ x = 1) := by
  have hloc : ∀ x : K, ∃ f : EuclideanSpace ℝ (Fin N) → ℝ,
      tsupport f ⊆ U ∧ HasCompactSupport f ∧ ContDiff ℝ (⊤ : ℕ∞) f ∧
      (∀ y, 0 ≤ f y ∧ f y ≤ 1) ∧ f x.1 = 1 := fun x ↦ by
    obtain ⟨f, hts, hcs, hcd, hrng, hfx⟩ :=
      exists_contDiff_tsupport_subset (n := (⊤ : ℕ∞)) (hU.mem_nhds (hKU x.2))
    exact ⟨f, hts, hcs, hcd, fun y ↦ hrng ⟨y, rfl⟩, hfx⟩
  choose f hts hcs hcd hbdd hfx using hloc
  let V : K → Set (EuclideanSpace ℝ (Fin N)) := fun x ↦ {y | (1 / 2 : ℝ) < f x y}
  have hV_open : ∀ x : K, IsOpen (V x) := fun x ↦
    isOpen_lt continuous_const (hcd x).continuous
  have hK_cov : K ⊆ ⋃ x : K, V x := fun y hy ↦
    mem_iUnion.mpr ⟨⟨y, hy⟩, by
      change (1 / 2 : ℝ) < f ⟨y, hy⟩ y; rw [hfx ⟨y, hy⟩]; norm_num⟩
  obtain ⟨s, hs_cov⟩ := hK.elim_finite_subcover V hV_open hK_cov
  let g : K → EuclideanSpace ℝ (Fin N) → ℝ := fun x y ↦ 2 * f x y
  let S : EuclideanSpace ℝ (Fin N) → ℝ := fun y ↦ ∑ x ∈ s, g x y
  have hS_cd : ContDiff ℝ ∞ S :=
    ContDiff.sum fun x _ ↦ contDiff_const.mul (hcd x)
  have hS_cs : HasCompactSupport S := by
    have hEq : S = ∑ x ∈ s, g x := by ext y; simp [S]
    rw [hEq]
    exact HasCompactSupport.finset_sum fun x _ ↦ (hcs x).mul_left
  have hS_ts : tsupport S ⊆ U := by
    let C : Set (EuclideanSpace ℝ (Fin N)) := ⋃ x ∈ s, tsupport (f x)
    have hC_closed : IsClosed C := s.finite_toSet.isClosed_biUnion fun x _ ↦ isClosed_closure
    have hC_sub : C ⊆ U := iUnion₂_subset fun x _ ↦ hts x
    have hsupp_sub : Function.support S ⊆ C := fun y hy ↦ by
      by_contra hnot
      refine hy ?_
      refine Finset.sum_eq_zero fun x hx ↦ ?_
      have h0 : f x y = 0 :=
        image_eq_zero_of_notMem_tsupport fun hmem ↦ hnot (mem_biUnion hx hmem)
      simp only [g, h0, mul_zero]
    exact (hC_closed.closure_subset_iff.mpr hsupp_sub).trans hC_sub
  let χ : EuclideanSpace ℝ (Fin N) → ℝ := fun y ↦ Real.smoothTransition (S y)
  have hsupp : Function.support χ ⊆ Function.support S := fun y hy ↦ by
    simp only [Function.mem_support, ne_eq, χ] at hy ⊢
    exact fun h0 ↦ hy (by rw [h0, Real.smoothTransition.zero])
  have hcd_st : ContDiff ℝ ∞ Real.smoothTransition := Real.smoothTransition.contDiff
  refine ⟨χ, hcd_st.comp hS_cd,
    hS_cs.mono' (hsupp.trans subset_closure), (closure_mono hsupp).trans hS_ts,
    fun y ↦ ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩,
    fun y hyK ↦ ?_⟩
  obtain ⟨x, hxs, hyV⟩ := mem_iUnion₂.mp (hs_cov hyK)
  have hy_gt : (1 / 2 : ℝ) < f x y := hyV
  have h1 : 1 ≤ S y := by
    have hsingle : g x y ≤ S y :=
      Finset.single_le_sum (f := fun z ↦ g z y)
        (fun z _ ↦ by dsimp only [g]; linarith [(hbdd z y).1]) hxs
    dsimp only [g] at hsingle
    linarith
  exact Real.smoothTransition.one_of_one_le h1

end Helpers

/-! ### 2. Mollifier Redistribution for Compactly Supported Divergence Measures -/

section MollifierRedistribution

variable {N : ℕ}

/-- Helper: product integrability of `(x, y) ↦ ρ.normed volume (x - y) * ‖F y‖` on
`volume.prod volume` for any integrable `F`. -/
private lemma integrable_normedBump_sub_mul_norm {E : Type*} [NormedAddCommGroup E]
    (ρ : ContDiffBump (0 : EuclideanSpace ℝ (Fin N)))
    {F : EuclideanSpace ℝ (Fin N) → E} (hF : Integrable F volume) :
    Integrable (fun z : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N) ↦
      ρ.normed volume (z.1 - z.2) * ‖F z.2‖) (volume.prod volume) := by
  have hmeas : AEStronglyMeasurable
      (fun z : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N) ↦
        ρ.normed volume (z.1 - z.2) * ‖F z.2‖) (volume.prod volume) :=
    (ρ.continuous_normed.comp (continuous_fst.sub continuous_snd)).aestronglyMeasurable.mul
      hF.norm.aestronglyMeasurable.comp_snd
  refine (integrable_prod_iff' hmeas).mpr ⟨Eventually.of_forall fun y ↦ ?_, ?_⟩
  · exact (ρ.integrable_normed.comp_sub_right y).mul_const ‖F y‖
  · refine hF.norm.congr (Eventually.of_forall fun y ↦ ?_)
    dsimp only
    have hpos : ∀ x, ‖ρ.normed volume (x - y) * ‖F y‖‖ = ρ.normed volume (x - y) * ‖F y‖ :=
      fun x ↦ Real.norm_of_nonneg (mul_nonneg (ρ.nonneg_normed _) (norm_nonneg _))
    simp_rw [hpos, integral_mul_const, integral_sub_right_eq_self, ρ.integral_normed, one_mul]

/-- Mollifier redistribution: if a finite Borel measure `η` is supported on a compact subset
`K ⊆ Ω` (`Ω` open) and satisfies `η = -div g` against `𝓓(Ω, ℝ)` for some `g ∈ L^{p/(p-1)}(Ω)`,
then for every `δ > 0` there exist `fTilde ∈ L¹(Ω)` and `gTilde ∈ L^{p/(p-1)}(Ω)` such that
`η = fTilde - div gTilde` against `𝓓(Ω, ℝ)`, `‖fTilde‖_{L¹(Ω)} ≤ η(ℝ^N) + δ`, and
`‖gTilde‖_{L^{p/(p-1)}(Ω)} ≤ δ`. -/
private lemma exists_l1_lp_approx_of_compact_divergence {p : ℝ} (hp1 : 1 < p)
    {Ω K : Set (EuclideanSpace ℝ (Fin N))} (hΩ : IsOpen Ω) (hK : IsCompact K) (hKΩ : K ⊆ Ω)
    {η : Measure (EuclideanSpace ℝ (Fin N))} [IsFiniteMeasure η] (hηK : η Kᶜ = 0)
    {g : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    (hg : MemLp g (ENNReal.ofReal (p / (p - 1))) (volume.restrict Ω))
    (hdiv : ∀ φ : 𝓓(⟨Ω, hΩ⟩, ℝ),
      ∫ x, φ x ∂η =
        ∫ x in Ω, (fderiv ℝ (φ : EuclideanSpace ℝ (Fin N) → ℝ) x) (g x) ∂volume)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ (fTilde : EuclideanSpace ℝ (Fin N) → ℝ)
      (gTilde : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)),
      IntegrableOn fTilde Ω volume ∧
      (∫ x in Ω, |fTilde x| ∂volume ≤ η.real univ + δ) ∧
      MemLp gTilde (ENNReal.ofReal (p / (p - 1))) (volume.restrict Ω) ∧
      (eLpNorm gTilde (ENNReal.ofReal (p / (p - 1))) (volume.restrict Ω)).toReal ≤ δ ∧
      ∀ φ : 𝓓(⟨Ω, hΩ⟩, ℝ),
        ∫ x, φ x ∂η =
          (∫ x in Ω, fTilde x * φ x ∂volume) +
            ∫ x in Ω, (fderiv ℝ (φ : EuclideanSpace ℝ (Fin N) → ℝ) x) (gTilde x) ∂volume := by
  let q : ℝ := p / (p - 1)
  let qE : ℝ≥0∞ := ENNReal.ofReal q
  have hq1 : 1 < q := by
    have hp_sub : 0 < p - 1 := sub_pos.mpr hp1
    exact (one_lt_div hp_sub).mpr (sub_lt_self p one_pos)
  have hqE_ge1 : Fact (1 ≤ qE) :=
    ⟨by simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hq1.le⟩
  have hqE_ne_top : qE ≠ (∞ : ℝ≥0∞) := ENNReal.ofReal_ne_top
  obtain ⟨χ, hχ_cd, hχ_cs, hχ_tsub, hχ_bd, hχ_one⟩ :=
    exists_smoothUrysohn_subset_open hK hΩ hKΩ
  let L : Set (EuclideanSpace ℝ (Fin N)) := tsupport χ
  have hL_compact : IsCompact L := hχ_cs
  have hL_meas : MeasurableSet L := hL_compact.isClosed.measurableSet
  have hL_fin : IsFiniteMeasure (volume.restrict L) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hL_compact.measure_lt_top⟩
  let gExt : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N) := Ω.indicator g
  have hgExt_mem : MemLp gExt qE volume :=
    (memLp_indicator_iff_restrict hΩ.measurableSet.nullMeasurableSet).mpr hg
  have hgExt_intL : IntegrableOn gExt L volume :=
    memLp_integrable_of_isFinite (hμ := hL_fin) (hgExt_mem.restrict L) hqE_ge1.out
  let h : EuclideanSpace ℝ (Fin N) → ℝ := fun x ↦ (fderiv ℝ χ x) (gExt x)
  let H : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N) := fun x ↦ χ x • gExt x
  have hh_zero : ∀ x ∉ L, h x = 0 := fun x hxL ↦ by
    have h0 : fderiv ℝ χ x = 0 :=
      image_eq_zero_of_notMem_tsupport fun hmem ↦ hxL (tsupport_fderiv_subset ℝ hmem)
    simp only [h, h0, zero_apply]
  have hH_zero : ∀ x ∉ L, H x = 0 := fun x hxL ↦ by
    have h0 : χ x = 0 := image_eq_zero_of_notMem_tsupport hxL
    simp only [H, h0, zero_smul]
  have hh_meas : AEStronglyMeasurable h volume :=
    aestronglyMeasurable_clm_apply
      (hχ_cd.continuous_fderiv (by simp)).aestronglyMeasurable
      hgExt_mem.aestronglyMeasurable
  have hH_meas : AEStronglyMeasurable H volume :=
    hχ_cd.continuous.aestronglyMeasurable.smul hgExt_mem.aestronglyMeasurable
  have hH_mem : MemLp H qE volume :=
    hgExt_mem.norm.mono' hH_meas (Eventually.of_forall fun x ↦ by
      dsimp only [H]
      rw [norm_smul, Real.norm_of_nonneg (hχ_bd x).1]
      exact mul_le_of_le_one_left (norm_nonneg _) (hχ_bd x).2)
  obtain ⟨Cχ, hCχ⟩ := (hχ_cs.fderiv ℝ).exists_bound_of_continuous
    (hχ_cd.continuous_fderiv (by simp))
  have hh_int : Integrable h volume := by
    have hL_ind : h = L.indicator h := by
      ext x; by_cases hx : x ∈ L <;> simp [hx, hh_zero]
    rw [hL_ind, integrable_indicator_iff hL_meas]
    exact (hgExt_intL.norm.const_mul Cχ).mono' hh_meas.restrict (Eventually.of_forall fun x ↦ by
      dsimp only [h]
      calc ‖(fderiv ℝ χ x) (gExt x)‖ ≤ ‖fderiv ℝ χ x‖ * ‖gExt x‖ :=
            ContinuousLinearMap.le_opNorm _ _
        _ ≤ Cχ * ‖gExt x‖ := mul_le_mul_of_nonneg_right (hCχ x) (norm_nonneg _))
  have hH_int : Integrable H volume := by
    have hL_ind : H = L.indicator H := by
      ext x; by_cases hx : x ∈ L <;> simp [hx, hH_zero]
    rw [hL_ind, integrable_indicator_iff hL_meas]
    exact hgExt_intL.norm.mono' hH_meas.restrict (Eventually.of_forall fun x ↦ by
      dsimp only [H]
      rw [norm_smul, Real.norm_of_nonneg (hχ_bd x).1]
      exact mul_le_of_le_one_left (norm_nonneg _) (hχ_bd x).2)
  have hglobal : ∀ ψ : EuclideanSpace ℝ (Fin N) → ℝ, ContDiff ℝ ∞ ψ →
      ∫ y, ψ y ∂η =
        (∫ y, h y * ψ y ∂volume) + ∫ y, (fderiv ℝ ψ y) (H y) ∂volume := fun ψ hψ ↦ by
    let φψ : 𝓓(⟨Ω, hΩ⟩, ℝ) :=
      ⟨χ * ψ, hχ_cd.mul hψ, hχ_cs.mul_right,
        Set.Subset.trans (tsupport_mul_subset_left (f := χ) (g := ψ)) hχ_tsub⟩
    have h1 := hdiv φψ
    have hη_ae : ∀ᵐ y ∂η, y ∈ K := by
      rw [ae_iff]; exact hηK
    have hLHS : ∫ y, φψ y ∂η = ∫ y, ψ y ∂η := by
      refine integral_congr_ae (hη_ae.mono fun y hyK ↦ ?_)
      change χ y * ψ y = ψ y
      rw [hχ_one y hyK, one_mul]
    have hpt : ∀ y ∈ Ω,
        (fderiv ℝ (φψ : EuclideanSpace ℝ (Fin N) → ℝ) y) (g y) =
          h y * ψ y + (fderiv ℝ ψ y) (H y) := fun y hyΩ ↦ by
      have hdχ : HasFDerivAt χ (fderiv ℝ χ y) y :=
        (hχ_cd.differentiable (by simp) y).hasFDerivAt
      have hdψ : HasFDerivAt ψ (fderiv ℝ ψ y) y :=
        (hψ.differentiable (by simp) y).hasFDerivAt
      have hdmul : HasFDerivAt (χ * ψ) (χ y • fderiv ℝ ψ y + ψ y • fderiv ℝ χ y) y :=
        hdχ.mul hdψ
      change (fderiv ℝ (χ * ψ) y) (g y) = _
      rw [hdmul.fderiv]
      simp only [add_apply, smul_apply, smul_eq_mul, h, H, gExt, indicator_of_mem hyΩ, map_smul]
      ring
    obtain ⟨Mψ, hMψ⟩ := hL_compact.exists_bound_of_continuousOn hψ.continuous.continuousOn
    obtain ⟨Mdψ, hMdψ⟩ := hL_compact.exists_bound_of_continuousOn
      (hψ.continuous_fderiv (by simp)).continuousOn
    have hhψ_int : Integrable (fun y ↦ h y * ψ y) volume := by
      refine (hh_int.norm.const_mul (max Mψ 0)).mono'
        (hh_meas.mul hψ.continuous.aestronglyMeasurable) (Eventually.of_forall fun y ↦ ?_)
      by_cases hyL : y ∈ L
      · rw [norm_mul, mul_comm (max Mψ 0)]
        exact mul_le_mul_of_nonneg_left ((hMψ y hyL).trans (le_max_left _ _)) (norm_nonneg _)
      · simp [hh_zero y hyL]
    have hdψH_int : Integrable (fun y ↦ (fderiv ℝ ψ y) (H y)) volume := by
      refine (hH_int.norm.const_mul (max Mdψ 0)).mono'
        (aestronglyMeasurable_clm_apply
          (hψ.continuous_fderiv (by simp)).aestronglyMeasurable hH_meas)
        (Eventually.of_forall fun y ↦ ?_)
      by_cases hyL : y ∈ L
      · calc ‖(fderiv ℝ ψ y) (H y)‖ ≤ ‖fderiv ℝ ψ y‖ * ‖H y‖ :=
              ContinuousLinearMap.le_opNorm _ _
          _ ≤ max Mdψ 0 * ‖H y‖ :=
              mul_le_mul_of_nonneg_right ((hMdψ y hyL).trans (le_max_left _ _)) (norm_nonneg _)
      · simp [hH_zero y hyL]
    have hRHS_eq : ∫ y in Ω, (fderiv ℝ (φψ : EuclideanSpace ℝ (Fin N) → ℝ) y) (g y) ∂volume =
        (∫ y in Ω, h y * ψ y ∂volume) + ∫ y in Ω, (fderiv ℝ ψ y) (H y) ∂volume := by
      rw [setIntegral_congr_fun hΩ.measurableSet hpt,
        integral_add hhψ_int.integrableOn hdψH_int.integrableOn]
    have hhψ_set : ∫ y in Ω, h y * ψ y ∂volume = ∫ y, h y * ψ y ∂volume :=
      setIntegral_eq_integral_of_forall_compl_eq_zero fun y hyΩ ↦ by
        simp [hh_zero y (fun hyL ↦ hyΩ (hχ_tsub hyL))]
    have hdψH_set : ∫ y in Ω, (fderiv ℝ ψ y) (H y) ∂volume =
        ∫ y, (fderiv ℝ ψ y) (H y) ∂volume :=
      setIntegral_eq_integral_of_forall_compl_eq_zero fun y hyΩ ↦ by
        simp [hH_zero y (fun hyL ↦ hyΩ (hχ_tsub hyL))]
    rw [hLHS, hRHS_eq, hhψ_set, hdψH_set] at h1
    exact h1
  let ρSeq : ℕ → ContDiffBump (0 : EuclideanSpace ℝ (Fin N)) := fun k ↦
    ⟨1 / (2 * ((k : ℝ) + 1)), 1 / ((k : ℝ) + 1), by positivity, by
      have hk : (0 : ℝ) < (k : ℝ) + 1 := by positivity
      have h2 : (k : ℝ) + 1 < 2 * ((k : ℝ) + 1) := by linarith
      exact one_div_lt_one_div_of_lt hk h2⟩
  have hρ_tendsto : Tendsto (fun k ↦ (ρSeq k).rOut) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  have ht_h : Tendsto (fun k ↦
      eLpNorm ((ρSeq k).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] h - h)
        1 volume) atTop (𝓝 0) :=
    TauCeti.tendsto_eLpNorm_normed_convolution_sub ENNReal.one_ne_top hρ_tendsto
      (memLp_one_iff_integrable.mpr hh_int)
  have ht_H : Tendsto (fun k ↦
      eLpNorm ((ρSeq k).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] H - H)
        qE volume) atTop (𝓝 0) :=
    tendsto_eLpNorm_normed_convolution_sub_of_ge_one (hq := hqE_ge1) hqE_ne_top hρ_tendsto hH_mem
  have hδE_pos : (0 : ℝ≥0∞) < ENNReal.ofReal δ := ENNReal.ofReal_pos.mpr hδ
  have hev_h : ∀ᶠ k in atTop,
      eLpNorm ((ρSeq k).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] h - h)
        1 volume < ENNReal.ofReal δ :=
    ht_h.eventually (Iio_mem_nhds hδE_pos)
  have hev_H : ∀ᶠ k in atTop,
      eLpNorm ((ρSeq k).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] H - H)
        qE volume < ENNReal.ofReal δ :=
    ht_H.eventually (Iio_mem_nhds hδE_pos)
  obtain ⟨k₀, hk₀_h, hk₀_H⟩ := (hev_h.and hev_H).exists
  let ρ : ContDiffBump (0 : EuclideanSpace ℝ (Fin N)) := ρSeq k₀
  let ρn : EuclideanSpace ℝ (Fin N) → ℝ := ρ.normed volume
  let conv_h : EuclideanSpace ℝ (Fin N) → ℝ :=
    ρn ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] h
  let conv_H : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N) :=
    ρn ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] H
  let fη : EuclideanSpace ℝ (Fin N) → ℝ := fun x ↦ ∫ y, ρn (x - y) ∂η
  have hρ_prod_η : Integrable
      (fun z : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N) ↦ ρn (z.1 - z.2))
      (volume.prod η) := by
    have hmeas : AEStronglyMeasurable
        (fun z : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N) ↦ ρn (z.1 - z.2))
        (volume.prod η) :=
      (ρ.continuous_normed.comp (continuous_fst.sub continuous_snd)).aestronglyMeasurable
    refine (integrable_prod_iff' hmeas).mpr ⟨Eventually.of_forall fun y ↦ ?_, ?_⟩
    · exact ρ.integrable_normed.comp_sub_right y
    · refine (integrable_const (1 : ℝ)).congr (Eventually.of_forall fun y ↦ ?_)
      dsimp only
      symm
      have hpos : ∀ x, ‖ρn (x - y)‖ = ρn (x - y) := fun x ↦
        Real.norm_of_nonneg (ρ.nonneg_normed _)
      simp_rw [hpos]
      rw [integral_sub_right_eq_self (f := ρn) y]
      exact ρ.integral_normed (μ := volume)
  have hfη_nn : ∀ x, 0 ≤ fη x := fun x ↦ integral_nonneg fun y ↦ ρ.nonneg_normed (x - y)
  have hfη_int : Integrable fη volume := by
    refine hρ_prod_η.integral_norm_prod_left.congr (Eventually.of_forall fun x ↦ ?_)
    dsimp only [fη]
    refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
    exact Real.norm_of_nonneg (ρ.nonneg_normed _)
  have hfη_mass : ∫ x, fη x ∂volume = η.real univ := by
    dsimp only [fη]
    rw [integral_integral_swap hρ_prod_η]
    have hinner : ∀ y, ∫ x, ρn (x - y) ∂volume = 1 := fun y ↦ by
      rw [integral_sub_right_eq_self]; exact ρ.integral_normed
    simp_rw [hinner]
    simp [Measure.real]
  have hconvh_int : Integrable conv_h volume :=
    ρ.integrable_normed.integrable_convolution (ContinuousLinearMap.lsmul ℝ ℝ) hh_int
  have hconvH_mem : MemLp conv_H qE volume :=
    memLp_normed_convolution_of_ge_one (hq := hqE_ge1) hqE_ne_top ρ hH_mem
  have hconvH_int : Integrable conv_H volume :=
    ρ.integrable_normed.integrable_convolution (ContinuousLinearMap.lsmul ℝ ℝ) hH_int
  let fTilde : EuclideanSpace ℝ (Fin N) → ℝ := fun x ↦ fη x + (h x - conv_h x)
  let gTilde : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N) := fun x ↦ H x - conv_H x
  have hfTilde_int : Integrable fTilde volume := hfη_int.add (hh_int.sub hconvh_int)
  have hdiff_h_int : Integrable (fun x ↦ h x - conv_h x) volume := hh_int.sub hconvh_int
  have hdiff_h_norm : ∫ x, |h x - conv_h x| ∂volume ≤ δ := by
    have h1 : ENNReal.ofReal (∫ x, ‖h x - conv_h x‖ ∂volume) =
        eLpNorm (h - conv_h) 1 volume := by
      rw [ofReal_integral_norm_eq_lintegral_eNorm hdiff_h_int]
      exact (eLpNorm_one_eq_lintegral_eNorm hdiff_h_int.aestronglyMeasurable).symm
    have h2 : eLpNorm (h - conv_h) 1 volume = eLpNorm (conv_h - h) 1 volume := by
      have hneg : h - conv_h = -(conv_h - h) := (neg_sub conv_h h).symm
      rw [hneg, eLpNorm_neg]
    have h3 : ENNReal.ofReal (∫ x, ‖h x - conv_h x‖ ∂volume) ≤ ENNReal.ofReal δ := by
      rw [h1, h2]; exact hk₀_h.le
    simpa only [Real.norm_eq_abs] using (ENNReal.ofReal_le_ofReal_iff hδ.le).mp h3
  have hfTilde_bound : ∫ x in Ω, |fTilde x| ∂volume ≤ η.real univ + δ := by
    have htri : ∫ x in Ω, |fTilde x| ∂volume ≤
        (∫ x in Ω, fη x ∂volume) + ∫ x in Ω, |h x - conv_h x| ∂volume := by
      rw [← integral_add hfη_int.integrableOn hdiff_h_int.abs.integrableOn]
      refine integral_mono hfTilde_int.abs.integrableOn
        (hfη_int.integrableOn.add hdiff_h_int.abs.integrableOn) fun x ↦ ?_
      dsimp only [fTilde]
      calc |fη x + (h x - conv_h x)| ≤ |fη x| + |h x - conv_h x| := abs_add_le _ _
        _ = fη x + |h x - conv_h x| := by rw [abs_of_nonneg (hfη_nn x)]
    have h1 : ∫ x in Ω, fη x ∂volume ≤ η.real univ := by
      rw [← hfη_mass]
      exact setIntegral_le_integral hfη_int (Eventually.of_forall hfη_nn)
    have h2 : ∫ x in Ω, |h x - conv_h x| ∂volume ≤ δ :=
      (setIntegral_le_integral hdiff_h_int.abs (Eventually.of_forall fun _ ↦ abs_nonneg _)).trans
        hdiff_h_norm
    linarith
  have hgTilde_mem_vol : MemLp gTilde qE volume := hH_mem.sub hconvH_mem
  have hgTilde_bound : (eLpNorm gTilde qE (volume.restrict Ω)).toReal ≤ δ := by
    have hle : eLpNorm gTilde qE (volume.restrict Ω) ≤ ENNReal.ofReal δ := by
      calc eLpNorm gTilde qE (volume.restrict Ω)
          ≤ eLpNorm gTilde qE volume := eLpNorm_mono_measure _ Measure.restrict_le_self
        _ = eLpNorm (conv_H - H) qE volume := by
            have hneg : gTilde = -(conv_H - H) := (neg_sub conv_H H).symm
            rw [hneg, eLpNorm_neg]
        _ ≤ ENNReal.ofReal δ := hk₀_H.le
    calc (eLpNorm gTilde qE (volume.restrict Ω)).toReal
        ≤ (ENNReal.ofReal δ).toReal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hle
      _ = δ := ENNReal.toReal_ofReal hδ.le
  refine ⟨fTilde, gTilde, hfTilde_int.integrableOn, hfTilde_bound, hgTilde_mem_vol.restrict Ω,
    hgTilde_bound, fun φ ↦ ?_⟩
  let φf : EuclideanSpace ℝ (Fin N) → ℝ := φ
  have hφ_cd : ContDiff ℝ ∞ φf := φ.contDiff
  have hφ_cs : HasCompactSupport φf := φ.hasCompactSupport
  have hφ_tsub : tsupport φf ⊆ Ω := φ.tsupport_subset
  have hφ_zero : ∀ x ∉ Ω, φf x = 0 := fun x hxΩ ↦
    image_eq_zero_of_notMem_tsupport fun hmem ↦ hxΩ (hφ_tsub hmem)
  have hdφ_zero : ∀ x ∉ Ω, fderiv ℝ φf x = 0 := fun x hxΩ ↦
    image_eq_zero_of_notMem_tsupport fun hmem ↦ hxΩ (hφ_tsub (tsupport_fderiv_subset ℝ hmem))
  obtain ⟨Mφ, hMφ⟩ := hφ_cs.exists_bound_of_continuous hφ_cd.continuous
  obtain ⟨Mdφ, hMdφ⟩ := (hφ_cs.fderiv ℝ).exists_bound_of_continuous
    (hφ_cd.continuous_fderiv (by simp))
  obtain ⟨Mρ, hMρ⟩ := (ρ.hasCompactSupport_normed (μ := volume)).exists_bound_of_continuous
    (ρ.continuous_normed (μ := volume))
  let ψ : EuclideanSpace ℝ (Fin N) → ℝ := ρn ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] φf
  have hψ_cd : ContDiff ℝ ∞ ψ :=
    ρ.hasCompactSupport_normed.contDiff_convolution_left (ContinuousLinearMap.lsmul ℝ ℝ)
      ρ.contDiff_normed hφ_cd.continuous.locallyIntegrable
  have hψ_eq : ∀ y, ψ y = ∫ x, ρn (x - y) * φf x ∂volume := fun y ↦ by
    dsimp only [ψ]
    rw [convolution_eq_swap]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    have hsym : ρn (y - x) = ρn (x - y) := by
      simpa only [neg_sub] using ρ.normed_neg (μ := volume) (x - y)
    simp only [ContinuousLinearMap.lsmul_apply, smul_eq_mul, hsym]
  have htermA : ∫ y, ψ y ∂η = ∫ x in Ω, fη x * φf x ∂volume := by
    have hintA : Integrable
        (fun z : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N) ↦ ρn (z.1 - z.2) * φf z.1)
        (volume.prod η) := by
      have hmeas : AEStronglyMeasurable
          (fun z : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N) ↦ ρn (z.1 - z.2) * φf z.1)
          (volume.prod η) :=
        ((ρ.continuous_normed.comp (continuous_fst.sub continuous_snd)).mul
          (hφ_cd.continuous.comp continuous_fst)).aestronglyMeasurable
      refine (hρ_prod_η.const_mul Mφ).mono' hmeas (Eventually.of_forall fun z ↦ ?_)
      rw [norm_mul, Real.norm_of_nonneg (ρ.nonneg_normed _), mul_comm Mφ]
      exact mul_le_mul_of_nonneg_left (hMφ z.1) (ρ.nonneg_normed _)
    calc ∫ y, ψ y ∂η = ∫ y, (∫ x, ρn (x - y) * φf x ∂volume) ∂η := by simp_rw [hψ_eq]
      _ = ∫ x, (∫ y, ρn (x - y) * φf x ∂η) ∂volume := (integral_integral_swap hintA).symm
      _ = ∫ x, fη x * φf x ∂volume := by
          refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
          exact integral_mul_const (φf x) _
      _ = ∫ x in Ω, fη x * φf x ∂volume :=
          (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hxΩ ↦ by
            simp [hφ_zero x hxΩ]).symm
  have htermB : ∫ y, h y * ψ y ∂volume = ∫ x in Ω, conv_h x * φf x ∂volume := by
    have hintB : Integrable
        (fun z : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N) ↦
          ρn (z.1 - z.2) * h z.2 * φf z.1)
        (volume.prod volume) := by
      have hmeas : AEStronglyMeasurable
          (fun z : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N) ↦
            ρn (z.1 - z.2) * h z.2 * φf z.1)
          (volume.prod volume) :=
        (((ρ.continuous_normed.comp (continuous_fst.sub continuous_snd)).aestronglyMeasurable.mul
          hh_meas.comp_snd).mul (hφ_cd.continuous.comp continuous_fst).aestronglyMeasurable)
      refine ((integrable_normedBump_sub_mul_norm ρ hh_int).const_mul Mφ).mono' hmeas
        (Eventually.of_forall fun z ↦ ?_)
      rw [norm_mul, norm_mul, Real.norm_of_nonneg (ρ.nonneg_normed _), mul_comm Mφ]
      exact mul_le_mul_of_nonneg_left (hMφ z.1)
        (mul_nonneg (ρ.nonneg_normed _) (norm_nonneg _))
    calc ∫ y, h y * ψ y ∂volume
        = ∫ y, (∫ x, ρn (x - y) * h y * φf x ∂volume) ∂volume := by
          refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
          dsimp only
          rw [hψ_eq y, ← integral_const_mul]
          refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
          ring
      _ = ∫ x, (∫ y, ρn (x - y) * h y * φf x ∂volume) ∂volume :=
          (integral_integral_swap hintB).symm
      _ = ∫ x, conv_h x * φf x ∂volume := by
          refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
          dsimp only
          rw [integral_mul_const]
          congr 1
          dsimp only [conv_h]
          rw [convolution_eq_swap]
          simp only [ContinuousLinearMap.lsmul_apply, smul_eq_mul]
      _ = ∫ x in Ω, conv_h x * φf x ∂volume :=
          (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hxΩ ↦ by
            simp [hφ_zero x hxΩ]).symm
  have htermC : ∫ y, (fderiv ℝ ψ y) (H y) ∂volume =
      ∫ x in Ω, (fderiv ℝ φf x) (conv_H x) ∂volume := by
    let BL : ℝ →L[ℝ] ℝ →L[ℝ] ℝ := ContinuousLinearMap.lsmul ℝ ℝ
    have hfd_ψ : ∀ y, fderiv ℝ ψ y = ∫ x, ρn (x - y) • fderiv ℝ φf x ∂volume := by
      intro y
      have hfd1 : fderiv ℝ ψ y =
          (ρn ⋆[BL.precompR (EuclideanSpace ℝ (Fin N)), volume] fderiv ℝ φf) y :=
        (hφ_cs.hasFDerivAt_convolution_right BL
          (ρ.continuous_normed (μ := volume)).locallyIntegrable
          (hφ_cd.of_le (by simp)) y).fderiv
      rw [hfd1, convolution_eq_swap]
      refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
      have hsym : ρn (y - x) = ρn (x - y) := by
        simpa only [neg_sub] using ρ.normed_neg (μ := volume) (x - y)
      dsimp only
      ext v
      change ρn (y - x) * (fderiv ℝ φf x) v = ρn (x - y) * (fderiv ℝ φf x) v
      rw [hsym]
    have hint_fd_y : ∀ y, Integrable (fun x ↦ ρn (x - y) • fderiv ℝ φf x) volume := fun y ↦ by
      refine ((ρ.integrable_normed.comp_sub_right y).const_mul Mdφ).mono'
        (((ρ.continuous_normed.comp (continuous_id.sub continuous_const)).smul
          (hφ_cd.continuous_fderiv (by simp))).aestronglyMeasurable)
        (Eventually.of_forall fun x ↦ ?_)
      rw [norm_smul, Real.norm_of_nonneg (ρ.nonneg_normed _), mul_comm Mdφ]
      exact mul_le_mul_of_nonneg_left (hMdφ x) (ρ.nonneg_normed _)
    have hint_H_x : ∀ x, Integrable (fun y ↦ ρn (x - y) • H y) volume := fun x ↦ by
      refine (hH_int.norm.const_mul Mρ).mono'
        ((ρ.continuous_normed.comp (continuous_const.sub continuous_id)).aestronglyMeasurable.smul
          hH_meas)
        (Eventually.of_forall fun y ↦ ?_)
      rw [norm_smul]
      exact mul_le_mul_of_nonneg_right (hMρ (x - y)) (norm_nonneg _)
    have hintC : Integrable
        (fun z : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N) ↦
          (fderiv ℝ φf z.1) (ρn (z.1 - z.2) • H z.2))
        (volume.prod volume) := by
      have hmeas : AEStronglyMeasurable
          (fun z : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N) ↦
            (fderiv ℝ φf z.1) (ρn (z.1 - z.2) • H z.2))
          (volume.prod volume) :=
        aestronglyMeasurable_clm_apply
          ((hφ_cd.continuous_fderiv (by simp)).comp continuous_fst).aestronglyMeasurable
          ((ρ.continuous_normed.comp (continuous_fst.sub continuous_snd)).aestronglyMeasurable.smul
            hH_meas.comp_snd)
      refine ((integrable_normedBump_sub_mul_norm ρ hH_int).const_mul Mdφ).mono' hmeas
        (Eventually.of_forall fun z ↦ ?_)
      calc ‖(fderiv ℝ φf z.1) (ρn (z.1 - z.2) • H z.2)‖
          ≤ ‖fderiv ℝ φf z.1‖ * ‖ρn (z.1 - z.2) • H z.2‖ :=
            ContinuousLinearMap.le_opNorm _ _
        _ = ‖fderiv ℝ φf z.1‖ * (ρn (z.1 - z.2) * ‖H z.2‖) := by
            rw [norm_smul, Real.norm_of_nonneg (ρ.nonneg_normed _)]
        _ ≤ Mdφ * (ρn (z.1 - z.2) * ‖H z.2‖) :=
            mul_le_mul_of_nonneg_right (hMdφ z.1)
              (mul_nonneg (ρ.nonneg_normed _) (norm_nonneg _))
    calc ∫ y, (fderiv ℝ ψ y) (H y) ∂volume
        = ∫ y, (∫ x, (fderiv ℝ φf x) (ρn (x - y) • H y) ∂volume) ∂volume := by
          refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
          dsimp only
          rw [hfd_ψ y, ContinuousLinearMap.integral_apply (hint_fd_y y) (H y)]
          refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
          simp only [smul_apply, map_smul]
      _ = ∫ x, (∫ y, (fderiv ℝ φf x) (ρn (x - y) • H y) ∂volume) ∂volume :=
          (integral_integral_swap hintC).symm
      _ = ∫ x, (fderiv ℝ φf x) (conv_H x) ∂volume := by
          refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
          dsimp only
          rw [(fderiv ℝ φf x).integral_comp_comm (hint_H_x x)]
          congr 1
          dsimp only [conv_H]
          rw [convolution_eq_swap]
          simp only [ContinuousLinearMap.lsmul_apply]
      _ = ∫ x in Ω, (fderiv ℝ φf x) (conv_H x) ∂volume :=
          (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hxΩ ↦ by
            simp [hdφ_zero x hxΩ]).symm
  have hId_ψ : ∫ x in Ω, fη x * φf x ∂volume =
      (∫ x in Ω, conv_h x * φf x ∂volume) +
        ∫ x in Ω, (fderiv ℝ φf x) (conv_H x) ∂volume := by
    have h0 := hglobal ψ hψ_cd
    rw [htermA, htermB, htermC] at h0
    exact h0
  have hId_φ : ∫ y, φf y ∂η =
      (∫ x in Ω, h x * φf x ∂volume) + ∫ x in Ω, (fderiv ℝ φf x) (H x) ∂volume := by
    have h0 := hglobal φf hφ_cd
    have h1 : ∫ x in Ω, h x * φf x ∂volume = ∫ x, h x * φf x ∂volume :=
      setIntegral_eq_integral_of_forall_compl_eq_zero fun x hxΩ ↦ by simp [hφ_zero x hxΩ]
    have h2 : ∫ x in Ω, (fderiv ℝ φf x) (H x) ∂volume = ∫ x, (fderiv ℝ φf x) (H x) ∂volume :=
      setIntegral_eq_integral_of_forall_compl_eq_zero fun x hxΩ ↦ by simp [hdφ_zero x hxΩ]
    rw [h1, h2]
    exact h0
  have hint_mul : ∀ F : EuclideanSpace ℝ (Fin N) → ℝ, Integrable F volume →
      IntegrableOn (fun x ↦ F x * φf x) Ω volume := fun F hF ↦
    ((hF.norm.const_mul Mφ).mono'
      (hF.aestronglyMeasurable.mul hφ_cd.continuous.aestronglyMeasurable)
      (Eventually.of_forall fun x ↦ by
        change ‖F x * φf x‖ ≤ Mφ * ‖F x‖
        rw [norm_mul, mul_comm Mφ]
        exact mul_le_mul_of_nonneg_left (hMφ x) (norm_nonneg _))).integrableOn
  have hint_df : ∀ F : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N), Integrable F volume →
      IntegrableOn (fun x ↦ (fderiv ℝ φf x) (F x)) Ω volume := fun F hF ↦
    ((hF.norm.const_mul Mdφ).mono'
      (aestronglyMeasurable_clm_apply
        (hφ_cd.continuous_fderiv (by simp)).aestronglyMeasurable hF.aestronglyMeasurable)
      (Eventually.of_forall fun x ↦
        (ContinuousLinearMap.le_opNorm _ _).trans
          (mul_le_mul_of_nonneg_right (hMdφ x) (norm_nonneg _)))).integrableOn
  have hfTilde_split : ∫ x in Ω, fTilde x * φf x ∂volume =
      (∫ x in Ω, fη x * φf x ∂volume) +
        ((∫ x in Ω, h x * φf x ∂volume) - ∫ x in Ω, conv_h x * φf x ∂volume) := by
    have heq : (fun x ↦ fTilde x * φf x) =
        fun x ↦ fη x * φf x + (h x * φf x - conv_h x * φf x) := by
      ext x; dsimp only [fTilde]; ring
    have hsub_int : IntegrableOn (fun x ↦ h x * φf x - conv_h x * φf x) Ω volume :=
      (hint_mul h hh_int).sub (hint_mul conv_h hconvh_int)
    rw [heq, integral_add (hint_mul fη hfη_int) hsub_int,
      integral_sub (hint_mul h hh_int) (hint_mul conv_h hconvh_int)]
  have hgTilde_split : ∫ x in Ω, (fderiv ℝ φf x) (gTilde x) ∂volume =
      (∫ x in Ω, (fderiv ℝ φf x) (H x) ∂volume) -
        ∫ x in Ω, (fderiv ℝ φf x) (conv_H x) ∂volume := by
    have heq : (fun x ↦ (fderiv ℝ φf x) (gTilde x)) =
        fun x ↦ (fderiv ℝ φf x) (H x) - (fderiv ℝ φf x) (conv_H x) := by
      ext x; dsimp only [gTilde]; exact map_sub _ _ _
    rw [heq, integral_sub (hint_df H hH_int) (hint_df conv_H hconvH_int)]
  change ∫ y, φf y ∂η = _
  rw [hfTilde_split, hgTilde_split]
  linarith

end MollifierRedistribution

/-! ### 3. Exhaustion, Banach Summation, and `C¹` Approximation -/

section ExhaustionAndSummation

/-- Disjoint measurable shell exhaustion `B m ⊆ K m ⊆ Ω` of a bounded open set `Ω ⊆ ℝ^N` (`N ≥ 1`)
by compact sets `K m`. -/
private lemma exists_compact_shell_exhaustion {N : ℕ} [NeZero N]
    {Ω : Set (EuclideanSpace ℝ (Fin N))} (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω) :
    ∃ K B : ℕ → Set (EuclideanSpace ℝ (Fin N)),
      (∀ m, IsCompact (K m)) ∧
      (∀ m, K m ⊆ Ω) ∧
      (∀ m, MeasurableSet (B m)) ∧
      (∀ m, B m ⊆ K m) ∧
      Pairwise (Disjoint on B) ∧
      (⋃ m, B m) = Ω := by
  have hΩc_ne : Ωᶜ.Nonempty := by
    obtain ⟨R, hR⟩ := hΩb.subset_closedBall (0 : EuclideanSpace ℝ (Fin N))
    let i0 : Fin N := ⟨0, Nat.pos_of_ne_zero (NeZero.ne N)⟩
    let v : EuclideanSpace ℝ (Fin N) :=
      (max R 0 + 1) • PiLp.single 2 i0 (1 : ℝ)
    refine ⟨v, fun hvΩ ↦ ?_⟩
    have hv_le : ‖v‖ ≤ R := by simpa [dist_eq_norm] using hR hvΩ
    have hv_norm : ‖v‖ = max R 0 + 1 := by
      dsimp only [v]
      rw [norm_smul, Real.norm_of_nonneg (by positivity), PiLp.norm_single,
        norm_one, mul_one]
    linarith [le_max_left R 0]
  let K : ℕ → Set (EuclideanSpace ℝ (Fin N)) := fun m ↦
    {x | 1 / ((m : ℝ) + 1) ≤ Metric.infDist x Ωᶜ}
  have hK_sub : ∀ m, K m ⊆ Ω := fun m x hx ↦ by
    have hpos : 0 < Metric.infDist x Ωᶜ := lt_of_lt_of_le (by positivity) hx
    have hnot : x ∉ closure Ωᶜ := (Metric.infDist_pos_iff_notMem_closure hΩc_ne).mpr hpos
    exact by_contra fun hxΩ ↦ hnot (subset_closure hxΩ)
  have hK_closed : ∀ m, IsClosed (K m) := fun m ↦
    isClosed_le continuous_const (Metric.continuous_infDist_pt Ωᶜ)
  have hK_compact : ∀ m, IsCompact (K m) := fun m ↦
    Metric.isCompact_of_isClosed_isBounded (hK_closed m) (hΩb.subset (hK_sub m))
  have hK_mono : Monotone K := fun m n hmn x hx ↦ by
    have hle : (1 : ℝ) / ((n : ℝ) + 1) ≤ 1 / ((m : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hmn 1)
    exact hle.trans hx
  have hK_union : ⋃ m, K m = Ω := by
    refine subset_antisymm (iUnion_subset hK_sub) fun x hxΩ ↦ ?_
    have hnot : x ∉ closure Ωᶜ := by
      rw [hΩ.isClosed_compl.closure_eq]; exact fun hc ↦ hc hxΩ
    have hpos : 0 < Metric.infDist x Ωᶜ := (Metric.infDist_pos_iff_notMem_closure hΩc_ne).mp hnot
    obtain ⟨m, hm⟩ := exists_nat_one_div_lt hpos
    exact mem_iUnion.mpr ⟨m, hm.le⟩
  let B : ℕ → Set (EuclideanSpace ℝ (Fin N))
    | 0 => K 0
    | m + 1 => K (m + 1) \ K m
  have hB_meas : ∀ m, MeasurableSet (B m) := fun m ↦ by
    cases m with
    | zero => exact (hK_closed 0).measurableSet
    | succ m => exact (hK_closed (m + 1)).measurableSet.diff (hK_closed m).measurableSet
  have hB_sub_K : ∀ m, B m ⊆ K m := fun m ↦ by
    cases m with
    | zero => exact subset_rfl
    | succ m => exact sdiff_subset
  have hB_disj : Pairwise (Disjoint on B) := by
    intro m n hmn
    rcases lt_or_gt_of_ne hmn with hlt | hgt
    · cases n with
      | zero => exact absurd hlt (Nat.not_lt_zero _)
      | succ k =>
        have hmk : m ≤ k := Nat.lt_succ_iff.mp hlt
        refine Set.disjoint_left.mpr fun x hxm hxk ↦ hxk.2 (hK_mono hmk (hB_sub_K m hxm))
    · cases m with
      | zero => exact absurd hgt (Nat.not_lt_zero _)
      | succ k =>
        have hnk : n ≤ k := Nat.lt_succ_iff.mp hgt
        refine Set.disjoint_right.mpr fun x hxn hxk ↦ hxk.2 (hK_mono hnk (hB_sub_K n hxn))
  have hB_union : ⋃ m, B m = Ω := by
    refine subset_antisymm (iUnion_subset fun m ↦ (hB_sub_K m).trans (hK_sub m)) fun x hxΩ ↦ ?_
    have hex : ∃ m, x ∈ K m := mem_iUnion.mp (hK_union ▸ hxΩ)
    let m₀ := Nat.find hex
    have hm₀ : x ∈ K m₀ := Nat.find_spec hex
    refine mem_iUnion.mpr ⟨m₀, ?_⟩
    cases hm : m₀ with
    | zero => simpa [B, hm] using hm₀
    | succ k =>
      have hk_not : x ∉ K k := Nat.find_min hex (by omega)
      exact ⟨by simpa [hm] using hm₀, hk_not⟩
  exact ⟨K, B, hK_compact, hK_sub, hB_meas, hB_sub_K, hB_disj, hB_union⟩

/-- Upgrades a divergence representation `μ₀ = f - div g` from smooth test functions `𝓓(Ω, ℝ)`
to all compactly supported `C¹` functions on a bounded open set `Ω`. -/
private lemma hasDivergenceRepOn_of_testFunction_eq {N : ℕ} {p : ℝ} (hp1 : 1 < p)
    {Ω : Set (EuclideanSpace ℝ (Fin N))} (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    {μ₀ : Measure (EuclideanSpace ℝ (Fin N))} [hμ₀_fin : IsFiniteMeasure (μ₀.restrict Ω)]
    {f : EuclideanSpace ℝ (Fin N) → ℝ}
    {g : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    (hf_int : IntegrableOn f Ω volume)
    (hg_mem : MemLp g (ENNReal.ofReal (p / (p - 1))) (volume.restrict Ω))
    (hrep_test : ∀ φ : 𝓓(⟨Ω, hΩ⟩, ℝ),
      ∫ x in Ω, φ x ∂μ₀ =
        (∫ x in Ω, f x * φ x ∂volume) +
          ∫ x in Ω, (fderiv ℝ (φ : EuclideanSpace ℝ (Fin N) → ℝ) x) (g x) ∂volume) :
    HasDivergenceRepOn p Ω μ₀ f g := by
  have hq1 : 1 < p / (p - 1) := by
    have hp_sub : 0 < p - 1 := sub_pos.mpr hp1
    exact (one_lt_div hp_sub).mpr (sub_lt_self p one_pos)
  have hqE_ge1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (p / (p - 1)) := by
    simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hq1.le
  have hμV_fin : IsFiniteMeasure (volume.restrict Ω) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hΩb.measure_lt_top⟩
  have hg_int : Integrable g (volume.restrict Ω) :=
    memLp_integrable_of_isFinite (hμ := hμV_fin) hg_mem hqE_ge1
  refine hasDivergenceRepOn_iff.mpr ⟨hf_int, hg_mem, fun φ hφ hsupp htsub ↦ ?_⟩
  have happrox : ∀ n : ℕ, ∃ ψ : 𝓓(⟨Ω, hΩ⟩, ℝ),
      (∀ x, |ψ x - φ x| ≤ 1 / ((n : ℝ) + 1)) ∧
      ∀ x, ‖gradient (ψ : EuclideanSpace ℝ (Fin N) → ℝ) x - gradient φ x‖ ≤
        1 / ((n : ℝ) + 1) := fun n ↦
    exists_testFunction_approx_of_contDiff_one hΩ hφ hsupp htsub (by positivity)
  choose ψ hψ_val hψ_grad using happrox
  have hψ_fderiv : ∀ n x,
      ‖fderiv ℝ (ψ n : EuclideanSpace ℝ (Fin N) → ℝ) x - fderiv ℝ φ x‖ ≤
        1 / ((n : ℝ) + 1) := fun n x ↦ by
    have heq : fderiv ℝ (ψ n : EuclideanSpace ℝ (Fin N) → ℝ) x - fderiv ℝ φ x =
        InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin N))
          (gradient (ψ n : EuclideanSpace ℝ (Fin N) → ℝ) x - gradient φ x) := by
      simp [gradient, map_sub]
    rw [heq, LinearIsometryEquiv.norm_map]
    exact hψ_grad n x
  obtain ⟨Mφ, hMφ⟩ := hsupp.exists_bound_of_continuous hφ.continuous
  obtain ⟨Mdφ, hMdφ⟩ := (hsupp.fderiv ℝ).exists_bound_of_continuous
    (hφ.continuous_fderiv one_ne_zero)
  have hinv_zero : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  have hlim_lhs : Tendsto (fun n ↦ ∫ x in Ω, (ψ n) x ∂μ₀) atTop (𝓝 (∫ x in Ω, φ x ∂μ₀)) := by
    refine tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero (fun _ ↦ norm_nonneg _)
      (fun n ↦ ?_) (by simpa only [zero_mul] using hinv_zero.mul_const (μ₀.real Ω)))
    have hψ_int : IntegrableOn (ψ n : EuclideanSpace ℝ (Fin N) → ℝ) Ω μ₀ := by
      obtain ⟨Mn, hMn⟩ := (ψ n).hasCompactSupport.exists_bound_of_continuous
        (ψ n).contDiff.continuous
      exact integrable_of_bound_of_isFinite (hμ := hμ₀_fin)
        (ψ n).contDiff.continuous.aestronglyMeasurable Mn (Eventually.of_forall hMn)
    have hφ_int : IntegrableOn φ Ω μ₀ :=
      integrable_of_bound_of_isFinite (hμ := hμ₀_fin)
        hφ.continuous.aestronglyMeasurable Mφ (Eventually.of_forall hMφ)
    rw [← integral_sub hψ_int hφ_int]
    calc ‖∫ x in Ω, ((ψ n) x - φ x) ∂μ₀‖
        ≤ ∫ x in Ω, ‖(ψ n) x - φ x‖ ∂μ₀ := norm_integral_le_integral_norm _
      _ ≤ ∫ _ in Ω, (1 / ((n : ℝ) + 1)) ∂μ₀ :=
          integral_mono (hψ_int.sub hφ_int).norm
            (integrable_const_of_isFinite (hμ := hμ₀_fin) _) fun x ↦ by
              simpa [Real.norm_eq_abs] using hψ_val n x
      _ = (1 / ((n : ℝ) + 1)) * μ₀.real Ω := by simp [Measure.real, mul_comm]
  have hlim_f : Tendsto (fun n ↦ ∫ x in Ω, f x * (ψ n) x ∂volume) atTop
      (𝓝 (∫ x in Ω, f x * φ x ∂volume)) := by
    refine tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero (fun _ ↦ norm_nonneg _)
      (fun n ↦ ?_) (by simpa only [zero_mul] using hinv_zero.mul_const (∫ x in Ω, ‖f x‖ ∂volume)))
    have hψ_f_int : IntegrableOn (fun x ↦ f x * (ψ n) x) Ω volume := by
      obtain ⟨Mn, hMn⟩ := (ψ n).hasCompactSupport.exists_bound_of_continuous
        (ψ n).contDiff.continuous
      exact (hf_int.norm.const_mul Mn).mono'
        (hf_int.aestronglyMeasurable.mul (ψ n).contDiff.continuous.aestronglyMeasurable)
        (Eventually.of_forall fun x ↦ by
          rw [norm_mul, mul_comm Mn]
          exact mul_le_mul_of_nonneg_left (hMn x) (norm_nonneg _))
    have hφ_f_int : IntegrableOn (fun x ↦ f x * φ x) Ω volume :=
      (hf_int.norm.const_mul Mφ).mono'
        (hf_int.aestronglyMeasurable.mul hφ.continuous.aestronglyMeasurable)
        (Eventually.of_forall fun x ↦ by
          rw [norm_mul, mul_comm Mφ]
          exact mul_le_mul_of_nonneg_left (hMφ x) (norm_nonneg _))
    rw [← integral_sub hψ_f_int hφ_f_int]
    calc ‖∫ x in Ω, (f x * (ψ n) x - f x * φ x) ∂volume‖
        ≤ ∫ x in Ω, ‖f x * (ψ n) x - f x * φ x‖ ∂volume := norm_integral_le_integral_norm _
      _ ≤ ∫ x in Ω, (1 / ((n : ℝ) + 1)) * ‖f x‖ ∂volume :=
          integral_mono (hψ_f_int.sub hφ_f_int).norm (hf_int.norm.const_mul _) fun x ↦ by
            dsimp only
            rw [← mul_sub, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs,
              mul_comm (1 / ((n : ℝ) + 1))]
            exact mul_le_mul_of_nonneg_left (hψ_val n x) (abs_nonneg (f x))
      _ = (1 / ((n : ℝ) + 1)) * ∫ x in Ω, ‖f x‖ ∂volume := integral_const_mul _ _
  have hlim_g : Tendsto
      (fun n ↦ ∫ x in Ω, (fderiv ℝ (ψ n : EuclideanSpace ℝ (Fin N) → ℝ) x) (g x) ∂volume) atTop
      (𝓝 (∫ x in Ω, (fderiv ℝ φ x) (g x) ∂volume)) := by
    refine tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero (fun _ ↦ norm_nonneg _)
      (fun n ↦ ?_) (by simpa only [zero_mul] using hinv_zero.mul_const (∫ x in Ω, ‖g x‖ ∂volume)))
    have hψ_g_int : IntegrableOn
        (fun x ↦ (fderiv ℝ (ψ n : EuclideanSpace ℝ (Fin N) → ℝ) x) (g x)) Ω volume := by
      obtain ⟨Mn, hMn⟩ := ((ψ n).hasCompactSupport.fderiv ℝ).exists_bound_of_continuous
        ((ψ n).contDiff.continuous_fderiv (by simp))
      exact (hg_int.norm.const_mul Mn).mono'
        (aestronglyMeasurable_clm_apply
          ((ψ n).contDiff.continuous_fderiv (by simp)).aestronglyMeasurable
          hg_int.aestronglyMeasurable)
        (Eventually.of_forall fun x ↦
          (ContinuousLinearMap.le_opNorm _ _).trans
            (mul_le_mul_of_nonneg_right (hMn x) (norm_nonneg _)))
    have hφ_g_int : IntegrableOn (fun x ↦ (fderiv ℝ φ x) (g x)) Ω volume :=
      (hg_int.norm.const_mul Mdφ).mono'
        (aestronglyMeasurable_clm_apply
          (hφ.continuous_fderiv one_ne_zero).aestronglyMeasurable
          hg_int.aestronglyMeasurable)
        (Eventually.of_forall fun x ↦
          (ContinuousLinearMap.le_opNorm _ _).trans
            (mul_le_mul_of_nonneg_right (hMdφ x) (norm_nonneg _)))
    rw [← integral_sub hψ_g_int hφ_g_int]
    calc ‖∫ x in Ω, ((fderiv ℝ (ψ n : EuclideanSpace ℝ (Fin N) → ℝ) x) (g x) -
            (fderiv ℝ φ x) (g x)) ∂volume‖
        ≤ ∫ x in Ω, ‖(fderiv ℝ (ψ n : EuclideanSpace ℝ (Fin N) → ℝ) x) (g x) -
            (fderiv ℝ φ x) (g x)‖ ∂volume := norm_integral_le_integral_norm _
      _ ≤ ∫ x in Ω, (1 / ((n : ℝ) + 1)) * ‖g x‖ ∂volume :=
          integral_mono (hψ_g_int.sub hφ_g_int).norm (hg_int.norm.const_mul _) fun x ↦ by
            dsimp only
            rw [← sub_apply]
            exact (ContinuousLinearMap.le_opNorm _ _).trans
              (mul_le_mul_of_nonneg_right (hψ_fderiv n x) (norm_nonneg _))
      _ = (1 / ((n : ℝ) + 1)) * ∫ x in Ω, ‖g x‖ ∂volume := integral_const_mul _ _
  have hlim_rhs : Tendsto (fun n ↦ ∫ x in Ω, (ψ n) x ∂μ₀) atTop
      (𝓝 ((∫ x in Ω, f x * φ x ∂volume) + ∫ x in Ω, (fderiv ℝ φ x) (g x) ∂volume)) :=
    (hlim_f.add hlim_g).congr fun n ↦ (hrep_test (ψ n)).symm
  exact tendsto_nhds_unique hlim_lhs hlim_rhs

/-- Sums an absolutely summable series of divergence representations in the Banach spaces
`L¹(Ω)` and `L^{p/(p-1)}(Ω; ℝ^N)` and passes the weak identity to the limit on `𝓓(Ω, ℝ)`. -/
private lemma exists_l1_lp_sum_of_series {N : ℕ} {p : ℝ} (hp1 : 1 < p)
    {Ω : Set (EuclideanSpace ℝ (Fin N))} (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    {μ₀ : Measure (EuclideanSpace ℝ (Fin N))} [hμ₀_fin : IsFiniteMeasure (μ₀.restrict Ω)]
    {η : ℕ → Measure (EuclideanSpace ℝ (Fin N))}
    (hη_mass_summ : Summable (fun k : ℕ ↦ (η k).real univ))
    (hη_hasSum : ∀ φ : 𝓓(⟨Ω, hΩ⟩, ℝ),
      HasSum (fun k : ℕ ↦ ∫ x, φ x ∂(η k)) (∫ x in Ω, φ x ∂μ₀))
    {fSeq : ℕ → EuclideanSpace ℝ (Fin N) → ℝ}
    {gSeq : ℕ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    (hf_int : ∀ k, IntegrableOn (fSeq k) Ω volume)
    (hf_norm : ∀ k, ∫ x in Ω, |fSeq k x| ∂volume ≤ (η k).real univ + (1 / 2 : ℝ) ^ (k + 1))
    (hg_mem : ∀ k, MemLp (gSeq k) (ENNReal.ofReal (p / (p - 1))) (volume.restrict Ω))
    (hg_norm : ∀ k, (eLpNorm (gSeq k) (ENNReal.ofReal (p / (p - 1)))
      (volume.restrict Ω)).toReal ≤ (1 / 2 : ℝ) ^ (k + 1))
    (hfg_eq : ∀ k (φ : 𝓓(⟨Ω, hΩ⟩, ℝ)),
      ∫ x, φ x ∂(η k) =
        (∫ x in Ω, fSeq k x * φ x ∂volume) +
          ∫ x in Ω, (fderiv ℝ (φ : EuclideanSpace ℝ (Fin N) → ℝ) x) (gSeq k x) ∂volume) :
    ∃ (f : EuclideanSpace ℝ (Fin N) → ℝ)
      (g : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)),
      HasDivergenceRepOn p Ω μ₀ f g := by
  let q : ℝ := p / (p - 1)
  let qE : ℝ≥0∞ := ENNReal.ofReal q
  have hq1 : 1 < q := by
    have hp_sub : 0 < p - 1 := sub_pos.mpr hp1
    exact (one_lt_div hp_sub).mpr (sub_lt_self p one_pos)
  have hqE_ge1 : Fact (1 ≤ qE) :=
    ⟨by simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hq1.le⟩
  let μV : Measure (EuclideanSpace ℝ (Fin N)) := volume.restrict Ω
  have hμV_fin : IsFiniteMeasure μV :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hΩb.measure_lt_top⟩
  let F : ℕ → Lp ℝ 1 μV := fun k ↦ (memLp_one_iff_integrable.mpr (hf_int k)).toLp (fSeq k)
  let G : ℕ → Lp (EuclideanSpace ℝ (Fin N)) qE μV := fun k ↦ (hg_mem k).toLp (gSeq k)
  have hhalf_summ : Summable (fun k : ℕ ↦ (1 / 2 : ℝ) ^ (k + 1)) := by
    have hgeom : Summable (fun k : ℕ ↦ (1 / 2 : ℝ) ^ k) :=
      summable_geometric_of_lt_one (by norm_num) (by norm_num)
    exact (hgeom.mul_right (1 / 2 : ℝ)).congr fun k ↦ by ring
  have hF_summ : Summable F := by
    refine Summable.of_norm_bounded (g := fun k ↦ (η k).real univ + (1 / 2 : ℝ) ^ (k + 1))
      (hη_mass_summ.add hhalf_summ) fun k ↦ ?_
    have hnormF : ‖F k‖ = ∫ x in Ω, |fSeq k x| ∂volume := by
      rw [Lp.norm_def, eLpNorm_congr_ae (memLp_one_iff_integrable.mpr (hf_int k)).coeFn_toLp,
        eLpNorm_one_eq_lintegral_eNorm (hf_int k).aestronglyMeasurable,
        ← ofReal_integral_norm_eq_lintegral_eNorm (hf_int k),
        ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ norm_nonneg _)]
      simp only [Real.norm_eq_abs]
    rw [hnormF]
    exact hf_norm k
  have hG_summ : Summable G := by
    refine Summable.of_norm_bounded (g := fun k ↦ (1 / 2 : ℝ) ^ (k + 1)) hhalf_summ fun k ↦ ?_
    have hnormG : ‖G k‖ = (eLpNorm (gSeq k) qE μV).toReal := by
      rw [Lp.norm_def, eLpNorm_congr_ae (hg_mem k).coeFn_toLp]
    rw [hnormG]
    exact hg_norm k
  let Fsum : Lp ℝ 1 μV := ∑' k, F k
  let Gsum : Lp (EuclideanSpace ℝ (Fin N)) qE μV := ∑' k, G k
  let f : EuclideanSpace ℝ (Fin N) → ℝ := Fsum
  let g : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N) := Gsum
  have hf_int_sum : IntegrableOn f Ω volume := memLp_one_iff_integrable.mp (Lp.memLp Fsum)
  have hg_mem_sum : MemLp g qE μV := Lp.memLp Gsum
  refine ⟨f, g, hasDivergenceRepOn_of_testFunction_eq hp1 hΩ hΩb hf_int_sum hg_mem_sum fun φ ↦ ?_⟩
  obtain ⟨Mφ, hMφ⟩ := φ.hasCompactSupport.exists_bound_of_continuous φ.contDiff.continuous
  obtain ⟨Mdφ, hMdφ⟩ := (φ.hasCompactSupport.fderiv ℝ).exists_bound_of_continuous
    (φ.contDiff.continuous_fderiv (by simp))
  have hMdφ_nn : 0 ≤ Mdφ := (norm_nonneg (fderiv ℝ (φ : EuclideanSpace ℝ (Fin N) → ℝ) 0)).trans
    (hMdφ 0)
  have hL1_int : ∀ u : Lp ℝ 1 μV, Integrable (fun x ↦ u x * φ x) μV := fun u ↦
    ((memLp_one_iff_integrable.mp (Lp.memLp u)).norm.const_mul Mφ).mono'
      ((Lp.aestronglyMeasurable u).mul φ.contDiff.continuous.aestronglyMeasurable)
      (Eventually.of_forall fun x ↦ by
        rw [norm_mul, mul_comm Mφ]
        exact mul_le_mul_of_nonneg_left (hMφ x) (norm_nonneg _))
  let L₁ : Lp ℝ 1 μV →L[ℝ] ℝ := LinearMap.mkContinuous
    { toFun := fun u ↦ ∫ x, u x * φ x ∂μV
      map_add' := fun u₁ u₂ ↦ by
        have hae : (fun x ↦ (u₁ + u₂ : Lp ℝ 1 μV) x * φ x) =ᵐ[μV]
            fun x ↦ u₁ x * φ x + u₂ x * φ x :=
          (Lp.coeFn_add u₁ u₂).mono fun x hx ↦ by
            dsimp only; rw [hx, Pi.add_apply, add_mul]
        rw [integral_congr_ae hae, integral_add (hL1_int u₁) (hL1_int u₂)]
      map_smul' := fun c u ↦ by
        have hae : (fun x ↦ (c • u : Lp ℝ 1 μV) x * φ x) =ᵐ[μV]
            fun x ↦ c * (u x * φ x) :=
          (Lp.coeFn_smul c u).mono fun x hx ↦ by
            dsimp only; rw [hx, Pi.smul_apply, smul_eq_mul, mul_assoc]
        rw [integral_congr_ae hae, integral_const_mul, RingHom.id_apply, smul_eq_mul] }
    Mφ fun u ↦ by
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      have hu_int : Integrable (u : EuclideanSpace ℝ (Fin N) → ℝ) μV :=
        memLp_one_iff_integrable.mp (Lp.memLp u)
      calc ‖∫ x, u x * φ x ∂μV‖ ≤ ∫ x, ‖u x * φ x‖ ∂μV := norm_integral_le_integral_norm _
        _ ≤ ∫ x, Mφ * ‖u x‖ ∂μV :=
            integral_mono (hL1_int u).norm (hu_int.norm.const_mul Mφ) fun x ↦ by
              dsimp only; rw [norm_mul, mul_comm Mφ]
              exact mul_le_mul_of_nonneg_left (hMφ x) (norm_nonneg _)
        _ = Mφ * ‖u‖ := by
            rw [integral_const_mul, Lp.norm_def,
              eLpNorm_one_eq_lintegral_eNorm (Lp.aestronglyMeasurable u),
              ← ofReal_integral_norm_eq_lintegral_eNorm hu_int,
              ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ norm_nonneg _)]
  have hL2_int : ∀ v : Lp (EuclideanSpace ℝ (Fin N)) qE μV,
      Integrable (fun x ↦ (fderiv ℝ (φ : EuclideanSpace ℝ (Fin N) → ℝ) x) (v x)) μV := fun v ↦
    have hv_int : Integrable (v : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)) μV :=
      memLp_integrable_of_isFinite (hμ := hμV_fin) (Lp.memLp v) hqE_ge1.out
    (hv_int.norm.const_mul Mdφ).mono'
      (aestronglyMeasurable_clm_apply
        (φ.contDiff.continuous_fderiv (by simp)).aestronglyMeasurable
        (Lp.aestronglyMeasurable v))
      (Eventually.of_forall fun x ↦
        (ContinuousLinearMap.le_opNorm _ _).trans
          (mul_le_mul_of_nonneg_right (hMdφ x) (norm_nonneg _)))
  let Cvol : ℝ := ((μV univ) ^ (1 / (1 : ℝ≥0∞).toReal - 1 / qE.toReal)).toReal
  let L₂ : Lp (EuclideanSpace ℝ (Fin N)) qE μV →L[ℝ] ℝ := LinearMap.mkContinuous
    { toFun := fun v ↦ ∫ x, (fderiv ℝ (φ : EuclideanSpace ℝ (Fin N) → ℝ) x) (v x) ∂μV
      map_add' := fun v₁ v₂ ↦ by
        have hae : (fun x ↦ (fderiv ℝ (φ : EuclideanSpace ℝ (Fin N) → ℝ) x)
              ((v₁ + v₂ : Lp (EuclideanSpace ℝ (Fin N)) qE μV) x)) =ᵐ[μV]
            fun x ↦ (fderiv ℝ (φ : EuclideanSpace ℝ (Fin N) → ℝ) x) (v₁ x) +
              (fderiv ℝ (φ : EuclideanSpace ℝ (Fin N) → ℝ) x) (v₂ x) :=
          (Lp.coeFn_add v₁ v₂).mono fun x hx ↦ by
            dsimp only; rw [hx, Pi.add_apply, map_add]
        rw [integral_congr_ae hae, integral_add (hL2_int v₁) (hL2_int v₂)]
      map_smul' := fun c v ↦ by
        have hae : (fun x ↦ (fderiv ℝ (φ : EuclideanSpace ℝ (Fin N) → ℝ) x)
              ((c • v : Lp (EuclideanSpace ℝ (Fin N)) qE μV) x)) =ᵐ[μV]
            fun x ↦ c * (fderiv ℝ (φ : EuclideanSpace ℝ (Fin N) → ℝ) x) (v x) :=
          (Lp.coeFn_smul c v).mono fun x hx ↦ by
            dsimp only; rw [hx, Pi.smul_apply, map_smul, smul_eq_mul]
        rw [integral_congr_ae hae, integral_const_mul, RingHom.id_apply, smul_eq_mul] }
    (Mdφ * Cvol) fun v ↦ by
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      have hv_int : Integrable (v : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)) μV :=
        memLp_integrable_of_isFinite (hμ := hμV_fin) (Lp.memLp v) hqE_ge1.out
      have hholder : ∫ x, ‖v x‖ ∂μV ≤ ‖v‖ * Cvol := by
        have hle := eLpNorm_le_eLpNorm_mul_rpow_measure_univ hqE_ge1.out
          (Lp.aestronglyMeasurable v)
        have hfin1 : eLpNorm (v : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)) qE μV ≠
            (∞ : ℝ≥0∞) := (Lp.memLp v).eLpNorm_ne_top
        have hexp_nn : 0 ≤ 1 / (1 : ℝ≥0∞).toReal - 1 / qE.toReal := by
          have hqE_toReal : 1 ≤ qE.toReal := by
            rw [ENNReal.toReal_ofReal (by linarith)]; exact hq1.le
          simp only [ENNReal.toReal_one, div_one]
          exact sub_nonneg.mpr (div_le_one_of_le₀ hqE_toReal (by linarith))
        have hfin2 : (μV univ) ^ (1 / (1 : ℝ≥0∞).toReal - 1 / qE.toReal) ≠ (∞ : ℝ≥0∞) :=
          ENNReal.rpow_ne_top_of_nonneg hexp_nn (@measure_ne_top _ _ μV hμV_fin univ)
        have htoReal := ENNReal.toReal_mono (ENNReal.mul_ne_top hfin1 hfin2) hle
        rw [ENNReal.toReal_mul, ← Lp.norm_def] at htoReal
        have hl1_eq : (eLpNorm (v : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
            1 μV).toReal = ∫ x, ‖v x‖ ∂μV := by
          rw [eLpNorm_one_eq_lintegral_eNorm (Lp.aestronglyMeasurable v),
            ← ofReal_integral_norm_eq_lintegral_eNorm hv_int,
            ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ norm_nonneg _)]
        rw [← hl1_eq]
        exact htoReal
      calc ‖∫ x, (fderiv ℝ (φ : EuclideanSpace ℝ (Fin N) → ℝ) x) (v x) ∂μV‖
          ≤ ∫ x, ‖(fderiv ℝ (φ : EuclideanSpace ℝ (Fin N) → ℝ) x) (v x)‖ ∂μV :=
            norm_integral_le_integral_norm _
        _ ≤ ∫ x, Mdφ * ‖v x‖ ∂μV :=
            integral_mono (hL2_int v).norm (hv_int.norm.const_mul Mdφ) fun x ↦ by
              dsimp only
              exact (ContinuousLinearMap.le_opNorm _ _).trans
                (mul_le_mul_of_nonneg_right (hMdφ x) (norm_nonneg _))
        _ = Mdφ * ∫ x, ‖v x‖ ∂μV := integral_const_mul _ _
        _ ≤ Mdφ * (‖v‖ * Cvol) := mul_le_mul_of_nonneg_left hholder hMdφ_nn
        _ = Mdφ * Cvol * ‖v‖ := by ring
  have hsum1 : HasSum (fun k ↦ L₁ (F k)) (L₁ Fsum) :=
    hF_summ.hasSum.map L₁ L₁.continuous
  have hsum2 : HasSum (fun k ↦ L₂ (G k)) (L₂ Gsum) :=
    hG_summ.hasSum.map L₂ L₂.continuous
  have hsum_add : HasSum (fun k ↦ L₁ (F k) + L₂ (G k)) (L₁ Fsum + L₂ Gsum) :=
    hsum1.add hsum2
  have hterm_eq : ∀ k, L₁ (F k) + L₂ (G k) = ∫ x, φ x ∂(η k) := fun k ↦ by
    have h1 : L₁ (F k) = ∫ x in Ω, fSeq k x * φ x ∂volume :=
      integral_congr_ae ((memLp_one_iff_integrable.mpr (hf_int k)).coeFn_toLp.mono fun x hx ↦ by
        dsimp only [F]; rw [hx])
    have h2 : L₂ (G k) =
        ∫ x in Ω, (fderiv ℝ (φ : EuclideanSpace ℝ (Fin N) → ℝ) x) (gSeq k x) ∂volume :=
      integral_congr_ae ((hg_mem k).coeFn_toLp.mono fun x hx ↦ by
        dsimp only [G]; rw [hx])
    rw [h1, h2, ← hfg_eq k φ]
  simp_rw [hterm_eq] at hsum_add
  exact (hη_hasSum φ).unique hsum_add

end ExhaustionAndSummation

/-! ### 4. Main Boccardo–Gallouët–Orsina Capacity Decomposition Theorem -/

section MainTheorem

/-- **Boccardo–Gallouët–Orsina / Dal Maso–Murat–Orsina–Prignet capacity decomposition.**
Every nonnegative finite Borel measure `μ` on a bounded open domain `Ω ⊆ ℝ^N` (`N ≥ 1`, `1 < p`)
admits a decomposition `μ.restrict Ω = μ₀.restrict Ω + μs.restrict Ω` with finite `p`-capacity
diffuse `μ₀ = f - div g` (`f ∈ L¹(Ω)`, `g ∈ L^{p/(p-1)}(Ω; ℝ^N)`) and finite `p`-capacity
concentrated `μs`. -/
theorem boccardoGallouetOrsina_capacityDecomp_proof {N : ℕ} [NeZero N] {p : ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin N))} {μ : Measure (EuclideanSpace ℝ (Fin N))}
    (hp1 : 1 < p) (_hpN : p ≤ (N : ℝ)) (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    (hμ : μ Ω < ⊤) :
    ∃ (μ₀ μs : Measure (EuclideanSpace ℝ (Fin N))) (f : EuclideanSpace ℝ (Fin N) → ℝ)
      (g : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)),
      IsCapacityDecomp p Ω μ μ₀ μs f g := by
  have hp_pos : 0 < p := zero_lt_one.trans hp1
  by_cases hΩe : Ω = ∅
  · subst hΩe
    refine ⟨0, 0, 0, 0, isCapacityDecomp_iff.mpr
      ⟨by simp, by infer_instance, by infer_instance, isPCapDiffuseOn_zero p ∅,
        hasDivergenceRepOn_iff.mpr ⟨integrableOn_empty, MemLp.zero, fun _ _ _ _ ↦ by simp⟩,
        isPCapConcentratedOn_zero hp_pos ∅⟩⟩
  let qE : ℝ≥0∞ := ENNReal.ofReal (p / (p - 1))
  obtain ⟨μ₀, μs, hsplit, hμ₀_fin, hμs_fin, hμ₀_diff, hμs_conc⟩ :=
    exists_diffuse_singular_decomp hp_pos hΩ.measurableSet hμ
  have hμ₀_lt_top : μ₀ Ω < (∞ : ℝ≥0∞) := by
    simpa [Measure.restrict_apply_univ] using @measure_lt_top _ _ (μ₀.restrict Ω) hμ₀_fin univ
  obtain ⟨K, B, hK_compact, hK_sub, hB_meas, hB_sub_K, hB_disj, hB_union⟩ :=
    exists_compact_shell_exhaustion hΩ hΩb
  have hB_sub_Ω : ∀ m, B m ⊆ Ω := fun m ↦ (hB_sub_K m).trans (hK_sub m)
  have hres_Bm : ∀ m, (μ₀.restrict (B m)).restrict Ω = μ₀.restrict (B m) := fun m ↦ by
    rw [Measure.restrict_restrict hΩ.measurableSet, inter_eq_right.mpr (hB_sub_Ω m)]
  have hν_fin : ∀ m, IsFiniteMeasure ((μ₀.restrict (B m)).restrict Ω) := fun m ↦
    ⟨by
      rw [hres_Bm m, Measure.restrict_apply_univ]
      exact (measure_mono (hB_sub_Ω m)).trans_lt hμ₀_lt_top⟩
  have hseries : ∀ m,
      ∃ (um : ℕ → EuclideanSpace ℝ (Fin N) → ℝ)
        (gm : ℕ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)),
        (∀ n, Measurable (um n)) ∧
        (∀ n x, 0 ≤ um n x) ∧
        (∀ x, (∑' n, um n x) ≤ 1) ∧
        (∀ᵐ x ∂((μ₀.restrict (B m)).restrict Ω), HasSum (fun n ↦ um n x) 1) ∧
        (∀ n, MemLp (gm n) qE (volume.restrict Ω)) ∧
        (∀ n (φ : 𝓓(⟨Ω, hΩ⟩, ℝ)),
          ∫ x in Ω, um n x * φ x ∂(μ₀.restrict (B m)) =
            ∫ x in Ω, (fderiv ℝ (φ : EuclideanSpace ℝ (Fin N) → ℝ) x) (gm n x) ∂volume) :=
    fun m ↦ @exists_diffuse_divergence_series _ _ hp1 _ hΩ (μ₀.restrict (B m)) (hν_fin m)
      (isPCapDiffuseOn_restrict hμ₀_diff)
  choose u g₀ hu_meas hu_nn _hu_tsum hu_hasSum hg₀_mem hg₀_eq using hseries
  let η : ℕ → Measure (EuclideanSpace ℝ (Fin N)) := fun k ↦
    let p := Nat.unpair k
    (μ₀.restrict (B p.1)).withDensity (fun x ↦ ENNReal.ofReal (u p.1 p.2 x))
  have hu_le_one_ae : ∀ m, ∀ᵐ x ∂(μ₀.restrict (B m)), ∀ n, u m n x ≤ 1 := fun m ↦ by
    have h1 := hu_hasSum m
    rw [hres_Bm m] at h1
    filter_upwards [h1] with x hx n
    have hle : u m n x ≤ ∑' j, u m j x := hx.summable.le_tsum n (fun j _ ↦ hu_nn m j x)
    linarith [hx.tsum_eq]
  have hη_fin : ∀ k, IsFiniteMeasure (η k) := fun k ↦ by
    refine ⟨?_⟩
    dsimp only [η]
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    have hle : ∫⁻ x, ENNReal.ofReal (u (Nat.unpair k).1 (Nat.unpair k).2 x)
        ∂(μ₀.restrict (B (Nat.unpair k).1)) ≤ μ₀ (B (Nat.unpair k).1) := by
      calc ∫⁻ x, ENNReal.ofReal (u (Nat.unpair k).1 (Nat.unpair k).2 x)
              ∂(μ₀.restrict (B (Nat.unpair k).1))
          ≤ ∫⁻ _, (1 : ℝ≥0∞) ∂(μ₀.restrict (B (Nat.unpair k).1)) :=
            lintegral_mono_ae ((hu_le_one_ae (Nat.unpair k).1).mono fun x hx ↦
              ENNReal.ofReal_le_one.mpr (hx _))
        _ = μ₀ (B (Nat.unpair k).1) := by simp
    exact hle.trans_lt ((measure_mono (hB_sub_Ω _)).trans_lt hμ₀_lt_top)
  have hη_supp : ∀ k, η k (K (Nat.unpair k).1)ᶜ = 0 := fun k ↦ by
    dsimp only [η]
    rw [withDensity_apply _ (hK_compact _).isClosed.measurableSet.compl]
    have h0 : (μ₀.restrict (B (Nat.unpair k).1)) (K (Nat.unpair k).1)ᶜ = 0 := by
      rw [Measure.restrict_apply (hK_compact _).isClosed.measurableSet.compl]
      have hemp : (K (Nat.unpair k).1)ᶜ ∩ B (Nat.unpair k).1 = ∅ := by
        ext x; exact ⟨fun ⟨hc, hB⟩ ↦ hc (hB_sub_K _ hB), False.elim⟩
      rw [hemp, measure_empty]
    exact setLIntegral_measure_zero _ _ h0
  have hη_int_eq : ∀ k (φ : EuclideanSpace ℝ (Fin N) → ℝ),
      ∫ x, φ x ∂(η k) = ∫ x in B (Nat.unpair k).1, u (Nat.unpair k).1 (Nat.unpair k).2 x * φ x
        ∂μ₀ := fun k φ ↦ by
    dsimp only [η]
    rw [integral_withDensity_eq_integral_toReal_smul
      (hu_meas _ _).ennreal_ofReal (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    dsimp only
    rw [ENNReal.toReal_ofReal (hu_nn _ _ x), smul_eq_mul]
  have hη_div : ∀ k (φ : 𝓓(⟨Ω, hΩ⟩, ℝ)),
      ∫ x, φ x ∂(η k) =
        ∫ x in Ω, (fderiv ℝ (φ : EuclideanSpace ℝ (Fin N) → ℝ) x)
          (g₀ (Nat.unpair k).1 (Nat.unpair k).2 x) ∂volume := fun k φ ↦ by
    rw [hη_int_eq k φ]
    have h1 := hg₀_eq (Nat.unpair k).1 (Nat.unpair k).2 φ
    rw [hres_Bm (Nat.unpair k).1] at h1
    exact h1
  have hη_tsum_enn : (∑' k : ℕ, η k univ) = μ₀ Ω := by
    have hpair : (∑' k : ℕ, η k univ) = ∑' p : ℕ × ℕ, η (Nat.pair p.1 p.2) univ :=
      (Nat.pairEquiv.tsum_eq fun k ↦ η k univ).symm
    rw [hpair, tsum_prod']
    have hinner : ∀ m, (∑' n : ℕ, η (Nat.pair m n) univ) = μ₀ (B m) := fun m ↦ by
      have hterm : ∀ n, η (Nat.pair m n) univ =
          ∫⁻ x in B m, ENNReal.ofReal (u m n x) ∂μ₀ := fun n ↦ by
        dsimp only [η]
        rw [Nat.unpair_pair, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
      simp_rw [hterm]
      rw [← lintegral_tsum (fun n ↦ (hu_meas m n).ennreal_ofReal.aemeasurable)]
      have hae1 : ∀ᵐ x ∂(μ₀.restrict (B m)),
          (∑' n, ENNReal.ofReal (u m n x)) = (1 : ℝ≥0∞) := by
        have h1 := hu_hasSum m
        rw [hres_Bm m] at h1
        filter_upwards [h1] with x hx
        rw [← ENNReal.ofReal_tsum_of_nonneg (fun n ↦ hu_nn m n x) hx.summable, hx.tsum_eq,
          ENNReal.ofReal_one]
      rw [lintegral_congr_ae hae1]
      simp
    simp_rw [hinner]
    rw [← measure_iUnion hB_disj hB_meas, hB_union]
  have hη_mass_summ : Summable (fun k : ℕ ↦ (η k).real univ) := by
    have hne : (∑' k : ℕ, η k univ) ≠ (∞ : ℝ≥0∞) := hη_tsum_enn ▸ hμ₀_lt_top.ne
    exact ENNReal.summable_toReal hne
  have hη_hasSum_φ : ∀ φ : 𝓓(⟨Ω, hΩ⟩, ℝ),
      HasSum (fun k : ℕ ↦ ∫ x, φ x ∂(η k)) (∫ x in Ω, φ x ∂μ₀) := fun φ ↦ by
    obtain ⟨Mφ, hMφ⟩ := φ.hasCompactSupport.exists_bound_of_continuous φ.contDiff.continuous
    have hMφ_nn : 0 ≤ Mφ := (norm_nonneg (φ 0)).trans (hMφ 0)
    have hsumm_k : Summable (fun k : ℕ ↦ ∫ x, φ x ∂(η k)) := by
      refine Summable.of_norm_bounded (g := fun k ↦ Mφ * (η k).real univ)
        (hη_mass_summ.mul_left Mφ) fun k ↦ ?_
      have hφ_int_k : Integrable (φ : EuclideanSpace ℝ (Fin N) → ℝ) (η k) :=
        integrable_of_bound_of_isFinite (hμ := hη_fin k)
          φ.contDiff.continuous.aestronglyMeasurable Mφ (Eventually.of_forall hMφ)
      calc ‖∫ x, φ x ∂(η k)‖ ≤ ∫ x, ‖(φ : EuclideanSpace ℝ (Fin N) → ℝ) x‖ ∂(η k) :=
            norm_integral_le_integral_norm _
        _ ≤ ∫ _, Mφ ∂(η k) :=
            integral_mono hφ_int_k.norm (integrable_const_of_isFinite (hμ := hη_fin k) Mφ) hMφ
        _ = Mφ * (η k).real univ := by simp [Measure.real, mul_comm]
    have hsumm_prod : Summable (fun p : ℕ × ℕ ↦ ∫ x, φ x ∂(η (Nat.pairEquiv p))) :=
      Nat.pairEquiv.summable_iff.mpr hsumm_k
    have htsum_eq : (∑' k : ℕ, ∫ x, φ x ∂(η k)) = ∫ x in Ω, φ x ∂μ₀ := by
      have hsumm_inner : ∀ b : ℕ,
          Summable (fun c : ℕ ↦ ∫ x, φ x ∂(η (Nat.pairEquiv (b, c)))) := fun b ↦
        hsumm_prod.comp_injective (i := fun c ↦ (b, c)) (fun _ _ h ↦ (Prod.mk.inj h).2)
      rw [← Nat.pairEquiv.tsum_eq (fun k ↦ ∫ x, φ x ∂(η k)), hsumm_prod.tsum_prod' hsumm_inner]
      have hinner : ∀ m, (∑' n : ℕ, ∫ x, φ x ∂(η (Nat.pairEquiv (m, n)))) =
          ∫ x in B m, φ x ∂μ₀ := fun m ↦ by
        have hterm : ∀ n, ∫ x, φ x ∂(η (Nat.pairEquiv (m, n))) =
            ∫ x in B m, u m n x * φ x ∂μ₀ := fun n ↦ by
          change ∫ x, φ x ∂(η (Nat.pair m n)) = _
          rw [hη_int_eq (Nat.pair m n) φ, Nat.unpair_pair]
        simp_rw [hterm]
        have hBm_fin : IsFiniteMeasure (μ₀.restrict (B m)) := by
          rw [← hres_Bm m]; exact hν_fin m
        have hterm_int : ∀ n, IntegrableOn (fun x ↦ u m n x * φ x) (B m) μ₀ := fun n ↦
          integrable_of_bound_of_isFinite (hμ := hBm_fin)
            ((hu_meas m n).aestronglyMeasurable.mul φ.contDiff.continuous.aestronglyMeasurable)
            Mφ ((hu_le_one_ae m).mono fun x hx ↦ by
              rw [norm_mul, Real.norm_of_nonneg (hu_nn m n x)]
              exact (mul_le_mul_of_nonneg_left (hMφ x) (hu_nn m n x)).trans
                (mul_le_of_le_one_left hMφ_nn (hx n)))
        have hnorm_summ : Summable (fun n ↦ ∫ x in B m, ‖u m n x * φ x‖ ∂μ₀) := by
          have hmass_m : Summable (fun n ↦ (η (Nat.pair m n)).real univ) :=
            (Nat.pairEquiv.summable_iff.mpr hη_mass_summ).comp_injective (i := fun n ↦ (m, n))
              (fun _ _ h ↦ (Prod.mk.inj h).2)
          refine Summable.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _)
            (fun n ↦ ?_) (hmass_m.mul_left Mφ)
          calc ∫ x in B m, ‖u m n x * φ x‖ ∂μ₀
              ≤ ∫ x in B m, u m n x * Mφ ∂μ₀ := by
                refine integral_mono (hterm_int n).norm ?_ fun x ↦ ?_
                · exact integrable_of_bound_of_isFinite (hμ := hBm_fin)
                    ((hu_meas m n).aestronglyMeasurable.mul aestronglyMeasurable_const) Mφ
                    ((hu_le_one_ae m).mono fun x hx ↦ by
                      rw [Real.norm_of_nonneg (mul_nonneg (hu_nn m n x) hMφ_nn)]
                      exact mul_le_of_le_one_left hMφ_nn (hx n))
                · rw [norm_mul, Real.norm_of_nonneg (hu_nn m n x)]
                  exact mul_le_mul_of_nonneg_left (hMφ x) (hu_nn m n x)
            _ = Mφ * (η (Nat.pair m n)).real univ := by
                have h1 := hη_int_eq (Nat.pair m n) (fun _ ↦ (1 : ℝ))
                rw [Nat.unpair_pair] at h1
                simp only [mul_one, integral_const, smul_eq_mul] at h1
                rw [integral_mul_const, mul_comm, ← h1]
        have hhas := hasSum_integral_of_summable_integral_norm hterm_int hnorm_summ
        have hlim_ae : (fun x ↦ ∑' n, u m n x * φ x) =ᵐ[μ₀.restrict (B m)]
            (φ : EuclideanSpace ℝ (Fin N) → ℝ) := by
          have h1 := hu_hasSum m
          rw [hres_Bm m] at h1
          filter_upwards [h1] with x hx
          have hmul : HasSum (fun n ↦ u m n x * φ x) (1 * φ x) := hx.mul_right (φ x)
          simpa using hmul.tsum_eq
        rw [integral_congr_ae hlim_ae] at hhas
        exact hhas.tsum_eq
      simp_rw [hinner]
      have hφ_int_Ω : IntegrableOn (φ : EuclideanSpace ℝ (Fin N) → ℝ) (⋃ m, B m) μ₀ := by
        rw [hB_union]
        exact integrable_of_bound_of_isFinite (hμ := hμ₀_fin)
          φ.contDiff.continuous.aestronglyMeasurable Mφ (Eventually.of_forall hMφ)
      rw [← integral_iUnion hB_meas hB_disj hφ_int_Ω, hB_union]
    exact htsum_eq ▸ hsumm_k.hasSum
  have hstep : ∀ k : ℕ,
      ∃ (fk : EuclideanSpace ℝ (Fin N) → ℝ)
        (gk : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)),
        IntegrableOn fk Ω volume ∧
        (∫ x in Ω, |fk x| ∂volume ≤ (η k).real univ + (1 / 2 : ℝ) ^ (k + 1)) ∧
        MemLp gk qE (volume.restrict Ω) ∧
        (eLpNorm gk qE (volume.restrict Ω)).toReal ≤ (1 / 2 : ℝ) ^ (k + 1) ∧
        ∀ φ : 𝓓(⟨Ω, hΩ⟩, ℝ),
          ∫ x, φ x ∂(η k) =
            (∫ x in Ω, fk x * φ x ∂volume) +
              ∫ x in Ω, (fderiv ℝ (φ : EuclideanSpace ℝ (Fin N) → ℝ) x) (gk x) ∂volume :=
    fun k ↦ @exists_l1_lp_approx_of_compact_divergence N p hp1 Ω (K (Nat.unpair k).1) hΩ
      (hK_compact _) (hK_sub _) (η k) (hη_fin k) (hη_supp k)
      (g₀ (Nat.unpair k).1 (Nat.unpair k).2) (hg₀_mem _ _) (hη_div k)
      ((1 / 2 : ℝ) ^ (k + 1)) (by positivity)
  choose fSeq gSeq hf_int hf_norm hg_mem hg_norm hfg_eq using hstep
  obtain ⟨f, g, hrep⟩ := @exists_l1_lp_sum_of_series N p hp1 Ω hΩ hΩb μ₀ hμ₀_fin η
    hη_mass_summ hη_hasSum_φ fSeq gSeq hf_int hf_norm hg_mem hg_norm hfg_eq
  exact ⟨μ₀, μs, f, g, isCapacityDecomp_iff.mpr
    ⟨hsplit, hμ₀_fin, hμs_fin, hμ₀_diff, hrep, hμs_conc⟩⟩

end MainTheorem

end TauCeti.PDE
