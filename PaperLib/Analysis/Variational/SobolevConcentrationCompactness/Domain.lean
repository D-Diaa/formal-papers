module

public import Mathlib.Analysis.LocallyConvex.WeakSpace
public import Mathlib.MeasureTheory.Measure.Dirac.Basic
public import Mathlib.MeasureTheory.Measure.Regular
public import Mathlib.Topology.ContinuousMap.CompactlySupported
public import TauCeti.Analysis.Sobolev.D1p0.Basic

import PaperLib.Analysis.Variational.SobolevConcentrationCompactness.Atoms
import PaperLib.MeasureTheory.Measure.VagueCompactness
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Integral.CompactlySupported
import Mathlib.Order.Filter.AtTopBot.CountablyGenerated
import Mathlib.Topology.UrysohnsLemma
import TauCeti.Analysis.Convex.Uniform.Basic
import TauCeti.Analysis.Normed.Module.Dual.Reflexive.WeakCompact
import TauCeti.Analysis.Normed.Module.WeakSpace.Bounded
import TauCeti.Analysis.Normed.Module.WeakSpace.SeqCompact
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Function.Lp.UniformConvex
import TauCeti.Topology.Algebra.Module.WeakSpace

/-!
# Lions' Sobolev Concentration-Compactness Principle on Domains

This module formalizes Lions' second concentration-compactness principle (Lemma I.1) for bounded
sequences in the homogeneous Sobolev space `D^{1,p}_0(Ω)` under standard Lean axioms, building on
`BrezisLieb`, `Cutoff`, `Commutator`, `DefectMeasure`, and `Atoms`:

* `Variational.lions_sobolev_concentration_compactness` and
  `Variational.exists_subseq_lions_sobolev_concentration_compactness`: Lions' concentration-
  compactness atomic decomposition for `|u_k|^{p⋆} dx` and `|∇u_k|^p dx` into
  `|u_0|^{p⋆} dx + ∑_j ν_j δ_{x_j}` and `μ ≥ |∇u_0|^p dx + ∑_j μ_j δ_{x_j}` with reverse
  Hölder coupling `ν_j^{p/p⋆} ≤ C^p μ_j` at each concentration point.
* `Variational.d1p0_tendsto_sobolevEmbeddingL_of_no_atoms` and
  `Variational.d1p0_tendsto_sobolevEmbeddingL_of_no_atoms_of_isBounded`: strong `L^{p⋆}`
  compactness when all concentration weights vanish (under tightness or on bounded domains).
-/

open Filter MeasureTheory Module Set TopologicalSpace
open scoped CompactlySupported ContDiff ENNReal Gradient NNReal Topology

public section

noncomputable section

namespace Variational

private lemma tendsto_of_strictMono_subseq {α : Type*} {f : ℕ → α} {l : Filter α}
    (h : ∀ σ : ℕ → ℕ, StrictMono σ → ∃ ψ : ℕ → ℕ, StrictMono ψ ∧
      Tendsto (fun k ↦ f (σ (ψ k))) atTop l) : Tendsto f atTop l := by
  refine Filter.tendsto_of_subseq_tendsto fun ns hns ↦ ?_
  obtain ⟨τ, -, hmono⟩ := strictMono_subseq_of_tendsto_atTop hns
  obtain ⟨ψ, -, hlim⟩ := h (ns ∘ τ) hmono
  exact ⟨τ ∘ ψ, hlim⟩

private lemma withDensity_univ_eq_restrict {E : Type*} [MeasurableSpace E] [TopologicalSpace E]
    [BorelSpace E] {ρ : Measure E} {Ω : Opens E} {f g : E → ℝ} {r : ℝ} (hr : r ≠ 0)
    (hae : f =ᵐ[ρ] (Ω : Set E).indicator g) :
    ρ.withDensity (fun x ↦ ENNReal.ofReal (|f x| ^ r)) =
      (ρ.restrict Ω).withDensity (fun x ↦ ENNReal.ofReal (|g x| ^ r)) := by
  refine Measure.ext fun s hs ↦ ?_
  rw [withDensity_apply _ hs, withDensity_apply _ hs, Measure.restrict_restrict hs,
    ← lintegral_indicator hs, ← lintegral_indicator (hs.inter Ω.isOpen.measurableSet)]
  refine lintegral_congr_ae (hae.mono fun x hx ↦ ?_)
  by_cases hxs : x ∈ s
  · rw [Set.indicator_of_mem hxs]
    by_cases hxΩ : x ∈ (Ω : Set E)
    · rw [Set.indicator_of_mem (Set.mem_inter hxs hxΩ), hx, Set.indicator_of_mem hxΩ]
    · have hnot : x ∉ s ∩ (Ω : Set E) := fun h ↦ hxΩ h.2
      rw [Set.indicator_of_notMem hnot, hx, Set.indicator_of_notMem hxΩ, abs_zero,
        Real.zero_rpow hr, ENNReal.ofReal_zero]
  · have hnot : x ∉ s ∩ (Ω : Set E) := fun h ↦ hxs h.1
    rw [Set.indicator_of_notMem hxs, Set.indicator_of_notMem hnot]

section LionsConcentrationCompactness

variable {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [BorelSpace E]

private lemma d1p0_exists_subseq_tendsto_toWeakSpace {ρ : Measure E}
    [IsFiniteMeasureOnCompacts ρ] {Ω : Opens E} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : 1 < p) (hp_top : p ≠ ⊤) {u : ℕ → TauCeti.D1p0 ρ Ω p}
    (hu : Bornology.IsBounded (Set.range u)) :
    ∃ (u₀ : TauCeti.D1p0 ρ Ω p) (φ : ℕ → ℕ), StrictMono φ ∧
      Tendsto (fun k ↦ toWeakSpace ℝ (TauCeti.D1p0 ρ Ω p) (u (φ k)))
        atTop (𝓝 (toWeakSpace ℝ (TauCeti.D1p0 ρ Ω p) u₀)) := by
  have : UniformConvexSpace (Lp E p (ρ.restrict Ω)) := MeasureTheory.Lp.uniformConvexSpace hp hp_top
  have : UniformConvexSpace (TauCeti.D1p0 ρ Ω p) := Submodule.uniformConvexSpace _
  have hrefl : Function.Surjective
      (NormedSpace.inclusionInDoubleDual ℝ (TauCeti.D1p0 ρ Ω p)) :=
    TauCeti.surjective_inclusionInDoubleDual_of_uniformConvexSpace
  obtain ⟨R, hR⟩ := hu.subset_closedBall (0 : TauCeti.D1p0 ρ Ω p)
  have hK : IsCompact (toWeakSpace ℝ (TauCeti.D1p0 ρ Ω p) '' Metric.closedBall 0 R) :=
    TauCeti.isCompact_toWeakSpace_closedBall hrefl 0 R
  have hseq := TauCeti.isSeqCompact_toWeakSpace_of_isCompact hK
  obtain ⟨y, ⟨u₀, _, rfl⟩, φ, hφ, hlim⟩ := hseq fun k ↦ ⟨u k, hR (Set.mem_range_self k), rfl⟩
  exact ⟨u₀, φ, hφ, hlim⟩

private lemma d1p0_atom_subset_closure {ρ : Measure E} [ρ.IsAddHaarMeasure]
    {Ω : Opens E} {p pstar : ℝ≥0∞}
    [Fact (1 ≤ p)] (hexp : pstar⁻¹ + (finrank ℝ E : ℝ≥0∞)⁻¹ = p⁻¹)
    {u : ℕ → TauCeti.D1p0 ρ Ω p} {u₀ : TauCeti.D1p0 ρ Ω p}
    {ν : Measure E} [IsFiniteMeasure ν]
    (hν : ∀ f : C_c(E, ℝ), Tendsto (fun k ↦ ∫ x in Ω, f x *
      |(TauCeti.D1p0.sobolevEmbeddingL hexp (u k) : E → ℝ) x| ^ pstar.toReal ∂ρ)
      atTop (𝓝 (∫ x, f x ∂ν)))
    {J : Set E} {νj : E → ℝ} (hJ_pos : ∀ x ∈ J, 0 < νj x)
    (hν_eq : ν = (ρ.restrict Ω).withDensity (fun x ↦
        ENNReal.ofReal (|(TauCeti.D1p0.sobolevEmbeddingL hexp u₀ : E → ℝ) x| ^ pstar.toReal)) +
      Measure.sum (fun x : J ↦ ENNReal.ofReal (νj x) • Measure.dirac x.1)) :
    J ⊆ closure (Ω : Set E) := by
  intro x hx
  by_contra hxcl
  obtain ⟨f, hf1, hfc, hf_supp, hfr⟩ := exists_continuousMap_one_of_isCompact_subset_isOpen
    isCompact_singleton isClosed_closure.isOpen_compl (Set.singleton_subset_iff.mpr hxcl)
  let fc : C_c(E, ℝ) := ⟨f, hfc⟩
  have hzero (k : ℕ) : ∫ y in Ω, fc y *
      |(TauCeti.D1p0.sobolevEmbeddingL hexp (u k) : E → ℝ) y| ^ pstar.toReal ∂ρ = 0 := by
    refine setIntegral_eq_zero_of_forall_eq_zero fun y hy ↦ ?_
    have hynot : y ∉ tsupport (fc : E → ℝ) := fun h ↦ hf_supp h (subset_closure hy)
    rw [image_eq_zero_of_notMem_tsupport hynot, zero_mul]
  have hlim0 : ∫ y, fc y ∂ν = 0 := tendsto_nhds_unique (hν fc) (by simp [hzero])
  have hle_fc : (0 : ℝ) < ν.real {x} := by
    have hνx : 0 < ν {x} := by
      have hsum_pos : 0 < (Measure.sum fun z : J ↦
          ENNReal.ofReal (νj z.1) • Measure.dirac z.1) {x} := by
        rw [Measure.sum_apply _ (MeasurableSingletonClass.measurableSet_singleton x)]
        have h1 : (ENNReal.ofReal (νj x) • Measure.dirac x) {x} = ENNReal.ofReal (νj x) := by
          simp
        have hpos : 0 < ENNReal.ofReal (νj x) := ENNReal.ofReal_pos.mpr (hJ_pos x hx)
        have htsum := le_tsum
          (fun z : J ↦ (ENNReal.ofReal (νj z.1) • Measure.dirac z.1) {x}) ⟨x, hx⟩
        rw [h1] at htsum
        exact hpos.trans_le htsum
      rw [hν_eq]
      exact hsum_pos.trans_le le_add_self
    exact ENNReal.toReal_pos hνx.ne' (measure_ne_top ν {x})
  have hint_le : ν.real {x} ≤ ∫ y, fc y ∂ν := by
    rw [← integral_indicator_one (MeasurableSingletonClass.measurableSet_singleton x)]
    refine integral_mono ((integrable_const (1 : ℝ)).indicator
      (MeasurableSingletonClass.measurableSet_singleton x)) fc.integrable fun y ↦ ?_
    by_cases hy : y = x
    · subst hy
      rw [Set.indicator_of_mem (Set.mem_singleton y)]
      exact (hf1 (Set.mem_singleton y)).ge
    · rw [Set.indicator_of_notMem hy]
      exact (hfr y).1
  linarith

/-- **Lions' Sobolev Concentration-Compactness Principle (Lemma I.1)**:
if `u_k ⇀ u₀` weakly in `D^{1,p}_0(Ω)` (`1 ≤ p < ∞`, `1/p⋆ + 1/n = 1/p`, `p⋆ ≠ ∞`),
`|∇u_k|^p dx ⇀ μ` vaguely and `|u_k|^{p⋆} dx ⇀ ν` vaguely on `E`, then `ν` and `μ` decompose
across a countable set `J ⊆ closure Ω` of concentration points as
`ν = |u₀|^{p⋆} dx + ∑_{x ∈ J} ν_x δ_x` and `μ ≥ |∇u₀|^p dx + ∑_{x ∈ J} μ_x δ_x` with
`ν_x^{p/p⋆} ≤ C^p μ_x` for every `x ∈ J`. -/
theorem lions_sobolev_concentration_compactness {ρ : Measure E} [ρ.IsAddHaarMeasure]
    {Ω : Opens E} {p pstar : ℝ≥0∞} [Fact (1 ≤ p)] (hpstar : pstar ≠ ⊤)
    (hexp : pstar⁻¹ + (finrank ℝ E : ℝ≥0∞)⁻¹ = p⁻¹)
    {C : ℝ} (hC : 0 ≤ C)
    (hSob : ∀ u' : TauCeti.D1p0 ρ ⊤ p, ‖TauCeti.D1p0.sobolevEmbeddingL hexp u'‖ ≤ C * ‖u'‖)
    {u : ℕ → TauCeti.D1p0 ρ Ω p} {u₀ : TauCeti.D1p0 ρ Ω p}
    (hweak : Tendsto (fun k ↦ toWeakSpace ℝ (TauCeti.D1p0 ρ Ω p) (u k))
      atTop (𝓝 (toWeakSpace ℝ (TauCeti.D1p0 ρ Ω p) u₀)))
    {μ ν : Measure E} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hμ : ∀ f : C_c(E, ℝ), Tendsto (fun k ↦ ∫ x in Ω, f x *
      ‖(u k : Lp E p (ρ.restrict Ω)) x‖ ^ p.toReal ∂ρ) atTop (𝓝 (∫ x, f x ∂μ)))
    (hν : ∀ f : C_c(E, ℝ), Tendsto (fun k ↦ ∫ x in Ω, f x *
      |(TauCeti.D1p0.sobolevEmbeddingL hexp (u k) : E → ℝ) x| ^ pstar.toReal ∂ρ)
      atTop (𝓝 (∫ x, f x ∂ν))) :
    ∃ (J : Set E) (νj μj : E → ℝ),
      J.Countable ∧
      J ⊆ closure (Ω : Set E) ∧
      (∀ x ∈ J, 0 < νj x ∧ 0 ≤ μj x) ∧
      (∀ x ∉ J, νj x = 0 ∧ μj x = 0) ∧
      ν = (ρ.restrict Ω).withDensity (fun x ↦
        ENNReal.ofReal (|(TauCeti.D1p0.sobolevEmbeddingL hexp u₀ : E → ℝ) x| ^ pstar.toReal)) +
        Measure.sum (fun x : J ↦ ENNReal.ofReal (νj x) • Measure.dirac x.1) ∧
      (ρ.restrict Ω).withDensity (fun x ↦
        ENNReal.ofReal (‖(u₀ : Lp E p (ρ.restrict Ω)) x‖ ^ p.toReal)) +
        Measure.sum (fun x : J ↦ ENNReal.ofReal (μj x) • Measure.dirac x.1) ≤ μ ∧
      (∀ x ∈ J, νj x ^ (p.toReal / pstar.toReal) ≤ C ^ p.toReal * μj x) := by
  let _ := Fact.mk (TauCeti.one_le_of_inv_add_eq_inv hexp)
  obtain ⟨-, -, -, -, -, hp_real, hp_lt_pstar_real, -⟩ :=
    sobolev_exp_props (E := E) hpstar hexp
  have hp₀_pos : 0 < p.toReal := zero_lt_one.trans_le hp_real
  have hq₀_pos : 0 < pstar.toReal := hp₀_pos.trans hp_lt_pstar_real
  let u' : ℕ → TauCeti.D1p0 ρ ⊤ p := fun k ↦ d1p0ExtendByZeroₗᵢ (u k)
  let u₀' : TauCeti.D1p0 ρ ⊤ p := d1p0ExtendByZeroₗᵢ u₀
  have hweak' : Tendsto (fun k ↦ toWeakSpace ℝ (TauCeti.D1p0 ρ ⊤ p) (u' k))
      atTop (𝓝 (toWeakSpace ℝ (TauCeti.D1p0 ρ ⊤ p) u₀')) := by
    rw [TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto] at hweak ⊢
    intro ℓ
    simpa [u', u₀'] using
      hweak (ℓ.comp (d1p0ExtendByZeroₗᵢ (μ := ρ) (Ω := Ω) (p := p)).toContinuousLinearMap)
  have hgrad_int (w : TauCeti.D1p0 ρ Ω p) (f : C_c(E, ℝ)) :
      ∫ x, f x * ‖(d1p0ExtendByZeroₗᵢ w : Lp E p (ρ.restrict (⊤ : Opens E))) x‖ ^ p.toReal ∂ρ =
        ∫ x in Ω, f x * ‖(w : Lp E p (ρ.restrict Ω)) x‖ ^ p.toReal ∂ρ := by
    rw [← integral_indicator Ω.isOpen.measurableSet]
    refine integral_congr_ae ((coe_d1p0ExtendByZeroₗᵢ_ae w).mono fun x hx ↦ ?_)
    dsimp only
    rw [hx]
    by_cases hxΩ : x ∈ (Ω : Set E)
    · simp only [hxΩ, Set.indicator_of_mem]
    · simp only [hxΩ, Set.indicator_of_notMem, not_false_eq_true, norm_zero,
        Real.zero_rpow hp₀_pos.ne', mul_zero]
  have hval_int (w : TauCeti.D1p0 ρ Ω p) (f : C_c(E, ℝ)) :
      ∫ x, f x * |(TauCeti.D1p0.sobolevEmbeddingL hexp (d1p0ExtendByZeroₗᵢ w) : E → ℝ) x| ^
        pstar.toReal ∂ρ =
        ∫ x in Ω, f x * |(TauCeti.D1p0.sobolevEmbeddingL hexp w : E → ℝ) x| ^ pstar.toReal ∂ρ := by
    rw [← integral_indicator Ω.isOpen.measurableSet]
    refine integral_congr_ae
      ((sobolevEmbeddingL_d1p0ExtendByZeroₗᵢ_ae hpstar hexp w).mono fun x hx ↦ ?_)
    dsimp only
    rw [hx]
    by_cases hxΩ : x ∈ (Ω : Set E)
    · simp only [hxΩ, Set.indicator_of_mem]
    · simp only [hxΩ, Set.indicator_of_notMem, not_false_eq_true, abs_zero,
        Real.zero_rpow hq₀_pos.ne', mul_zero]
  have hμ' (f : C_c(E, ℝ)) : Tendsto (fun k ↦ ∫ x, f x *
      ‖(u' k : Lp E p (ρ.restrict (⊤ : Opens E))) x‖ ^ p.toReal ∂ρ) atTop (𝓝 (∫ x, f x ∂μ)) := by
    simpa only [u', hgrad_int] using hμ f
  have hν' (f : C_c(E, ℝ)) : Tendsto (fun k ↦ ∫ x, f x *
      |(TauCeti.D1p0.sobolevEmbeddingL hexp (u' k) : E → ℝ) x| ^ pstar.toReal ∂ρ)
      atTop (𝓝 (∫ x, f x ∂ν)) := by
    simpa only [u', hval_int] using hν f
  obtain ⟨J, νj, μj, hJ_ct, hJ_pos, hJ_zero, hν_eq, hμ_le, hRH⟩ :=
    d1p0_lions_concentration_compactness_top hpstar hexp hC hSob hweak' hμ' hν'
  have hwd_val : ρ.withDensity (fun x ↦
      ENNReal.ofReal (|(TauCeti.D1p0.sobolevEmbeddingL hexp u₀' : E → ℝ) x| ^ pstar.toReal)) =
      (ρ.restrict Ω).withDensity (fun x ↦
        ENNReal.ofReal (|(TauCeti.D1p0.sobolevEmbeddingL hexp u₀ : E → ℝ) x| ^ pstar.toReal)) := by
    simpa only [abs_abs] using withDensity_univ_eq_restrict hq₀_pos.ne'
      (sobolevEmbeddingL_d1p0ExtendByZeroₗᵢ_ae hpstar hexp u₀)
  have hwd_grad : ρ.withDensity (fun x ↦
      ENNReal.ofReal (‖(u₀' : Lp E p (ρ.restrict (⊤ : Opens E))) x‖ ^ p.toReal)) =
      (ρ.restrict Ω).withDensity (fun x ↦
        ENNReal.ofReal (‖(u₀ : Lp E p (ρ.restrict Ω)) x‖ ^ p.toReal)) := by
    have hae : (fun x ↦ ‖(u₀' : Lp E p (ρ.restrict (⊤ : Opens E))) x‖) =ᵐ[ρ]
        (Ω : Set E).indicator (fun x ↦ ‖(u₀ : Lp E p (ρ.restrict Ω)) x‖) :=
      (coe_d1p0ExtendByZeroₗᵢ_ae u₀).mono fun x hx ↦ by
        dsimp only [u₀']
        rw [hx]
        by_cases hxΩ : x ∈ (Ω : Set E)
        · simp only [hxΩ, Set.indicator_of_mem]
        · simp only [hxΩ, Set.indicator_of_notMem, not_false_eq_true, norm_zero]
    have heq := withDensity_univ_eq_restrict hp₀_pos.ne' hae
    simpa only [abs_of_nonneg (norm_nonneg _)] using heq
  rw [hwd_val] at hν_eq
  rw [hwd_grad] at hμ_le
  have hJ_sub : J ⊆ closure (Ω : Set E) :=
    d1p0_atom_subset_closure hexp hν (fun x hx ↦ (hJ_pos x hx).1) hν_eq
  exact ⟨J, νj, μj, hJ_ct, hJ_sub, hJ_pos, hJ_zero, hν_eq, hμ_le, hRH⟩

/-- **Subsequential Lions' Concentration-Compactness Principle**: every bounded sequence in
`D^{1,p}_0(Ω)` (`1 < p < ∞`, `1/p⋆ + 1/n = 1/p`, `p⋆ ≠ ∞`) admits a subsequence converging weakly
to `u₀` whose gradient-energy and critical-integrability measures converge vaguely to finite
regular Borel measures `μ, ν` satisfying the atomic decomposition of
`Variational.lions_sobolev_concentration_compactness`. -/
theorem exists_subseq_lions_sobolev_concentration_compactness {ρ : Measure E} [ρ.IsAddHaarMeasure]
    {Ω : Opens E} {p pstar : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p) (hpstar : pstar ≠ ⊤)
    (hexp : pstar⁻¹ + (finrank ℝ E : ℝ≥0∞)⁻¹ = p⁻¹)
    {C : ℝ} (hC : 0 ≤ C)
    (hSob : ∀ u' : TauCeti.D1p0 ρ ⊤ p, ‖TauCeti.D1p0.sobolevEmbeddingL hexp u'‖ ≤ C * ‖u'‖)
    {u : ℕ → TauCeti.D1p0 ρ Ω p} (hu : Bornology.IsBounded (Set.range u)) :
    ∃ (φ : ℕ → ℕ) (u₀ : TauCeti.D1p0 ρ Ω p) (μ ν : Measure E) (J : Set E) (νj μj : E → ℝ),
      StrictMono φ ∧
      IsFiniteMeasure μ ∧ μ.Regular ∧
      IsFiniteMeasure ν ∧ ν.Regular ∧
      Tendsto (fun k ↦ toWeakSpace ℝ (TauCeti.D1p0 ρ Ω p) (u (φ k)))
        atTop (𝓝 (toWeakSpace ℝ (TauCeti.D1p0 ρ Ω p) u₀)) ∧
      (∀ f : C_c(E, ℝ), Tendsto (fun k ↦ ∫ x in Ω, f x *
        ‖(u (φ k) : Lp E p (ρ.restrict Ω)) x‖ ^ p.toReal ∂ρ) atTop (𝓝 (∫ x, f x ∂μ))) ∧
      (∀ f : C_c(E, ℝ), Tendsto (fun k ↦ ∫ x in Ω, f x *
        |(TauCeti.D1p0.sobolevEmbeddingL hexp (u (φ k)) : E → ℝ) x| ^ pstar.toReal ∂ρ)
        atTop (𝓝 (∫ x, f x ∂ν))) ∧
      J.Countable ∧
      J ⊆ closure (Ω : Set E) ∧
      (∀ x ∈ J, 0 < νj x ∧ 0 ≤ μj x) ∧
      (∀ x ∉ J, νj x = 0 ∧ μj x = 0) ∧
      ν = (ρ.restrict Ω).withDensity (fun x ↦
        ENNReal.ofReal (|(TauCeti.D1p0.sobolevEmbeddingL hexp u₀ : E → ℝ) x| ^ pstar.toReal)) +
        Measure.sum (fun x : J ↦ ENNReal.ofReal (νj x) • Measure.dirac x.1) ∧
      (ρ.restrict Ω).withDensity (fun x ↦
        ENNReal.ofReal (‖(u₀ : Lp E p (ρ.restrict Ω)) x‖ ^ p.toReal)) +
        Measure.sum (fun x : J ↦ ENNReal.ofReal (μj x) • Measure.dirac x.1) ≤ μ ∧
      (∀ x ∈ J, νj x ^ (p.toReal / pstar.toReal) ≤ C ^ p.toReal * μj x) := by
  let _ := Fact.mk (TauCeti.one_le_of_inv_add_eq_inv hexp)
  obtain ⟨_, hp_top, _, _, _, _, _, _⟩ := sobolev_exp_props (E := E) hpstar hexp
  obtain ⟨u₀, φ₁, hφ₁, hweak₁⟩ := d1p0_exists_subseq_tendsto_toWeakSpace hp hp_top hu
  obtain ⟨M, hM⟩ := hu.subset_closedBall (0 : TauCeti.D1p0 ρ Ω p)
  have hu_norm : ∀ k, ‖u k‖ ≤ M := fun k ↦ by
    simpa [Metric.mem_closedBall, dist_zero_right] using hM (Set.mem_range_self k)
  let σ : ℕ → Measure E := fun k ↦ (ρ.restrict Ω).withDensity fun x ↦
    ENNReal.ofReal (‖(u (φ₁ k) : Lp E p (ρ.restrict Ω)) x‖ ^ p.toReal)
  have hσ_mass : ∀ k, σ k Set.univ ≤ ENNReal.ofReal (M ^ p.toReal) := fun k ↦
    d1p0_grad_withDensity_univ_le hp_top (u (φ₁ k)) (hu_norm _)
  obtain ⟨μ, φ₂, hμ_reg, hμ_fin, -, hφ₂, hμ_lim⟩ :=
    MeasureTheory.exists_subseq_vague_tendsto σ ENNReal.ofReal_ne_top hσ_mass
  let τ : ℕ → Measure E := fun k ↦ (ρ.restrict Ω).withDensity fun x ↦
    ENNReal.ofReal (|(TauCeti.D1p0.sobolevEmbeddingL hexp (u (φ₁ (φ₂ k))) : E → ℝ) x| ^
      pstar.toReal)
  have hτ_mass : ∀ k, τ k Set.univ ≤ ENNReal.ofReal ((C * M) ^ pstar.toReal) := fun k ↦ by
    refine d1p0_val_withDensity_univ_le hpstar hexp (u (φ₁ (φ₂ k))) ?_
    have hemb : ‖TauCeti.D1p0.sobolevEmbeddingL hexp (u (φ₁ (φ₂ k)))‖ =
        ‖TauCeti.D1p0.sobolevEmbeddingL hexp (d1p0ExtendByZeroₗᵢ (u (φ₁ (φ₂ k))))‖ := by
      rw [sobolevEmbeddingL_d1p0ExtendByZeroₗᵢ hpstar hexp]
      exact ((TauCeti.extendByZeroLpₗᵢ ℝ ρ Ω.isOpen.nullMeasurableSet _).norm_map _).symm
    rw [hemb]
    exact (hSob _).trans (by
      rw [norm_d1p0ExtendByZeroₗᵢ]
      exact mul_le_mul_of_nonneg_left (hu_norm _) hC)
  obtain ⟨ν, φ₃, hν_reg, hν_fin, -, hφ₃, hν_lim⟩ :=
    MeasureTheory.exists_subseq_vague_tendsto τ ENNReal.ofReal_ne_top hτ_mass
  let φ : ℕ → ℕ := φ₁ ∘ φ₂ ∘ φ₃
  have hφ_strict : StrictMono φ := hφ₁.comp (hφ₂.comp hφ₃)
  have hweak_φ : Tendsto (fun k ↦ toWeakSpace ℝ (TauCeti.D1p0 ρ Ω p) (u (φ k)))
      atTop (𝓝 (toWeakSpace ℝ (TauCeti.D1p0 ρ Ω p) u₀)) :=
    hweak₁.comp (hφ₂.comp hφ₃).tendsto_atTop
  have hμ_φ (f : C_c(E, ℝ)) : Tendsto (fun k ↦ ∫ x in Ω, f x *
      ‖(u (φ k) : Lp E p (ρ.restrict Ω)) x‖ ^ p.toReal ∂ρ) atTop (𝓝 (∫ x, f x ∂μ)) := by
    have heq (k : ℕ) : ∫ x in Ω, f x * ‖(u (φ k) : Lp E p (ρ.restrict Ω)) x‖ ^ p.toReal ∂ρ =
        ∫ x, f x ∂σ (φ₂ (φ₃ k)) :=
      (d1p0_integral_grad_withDensity hp_top (u (φ k)) f).symm
    simpa only [Function.comp_def, heq] using (hμ_lim f).comp hφ₃.tendsto_atTop
  have hν_φ (f : C_c(E, ℝ)) : Tendsto (fun k ↦ ∫ x in Ω, f x *
      |(TauCeti.D1p0.sobolevEmbeddingL hexp (u (φ k)) : E → ℝ) x| ^ pstar.toReal ∂ρ)
      atTop (𝓝 (∫ x, f x ∂ν)) := by
    have heq (k : ℕ) : ∫ x in Ω, f x *
        |(TauCeti.D1p0.sobolevEmbeddingL hexp (u (φ k)) : E → ℝ) x| ^ pstar.toReal ∂ρ =
        ∫ x, f x ∂τ (φ₃ k) :=
      (d1p0_integral_val_withDensity hpstar hexp (u (φ k)) f).symm
    simpa only [Function.comp_def, heq] using hν_lim f
  obtain ⟨J, νj, μj, hJ_ct, hJ_sub, hJ_pos, hJ_zero, hν_eq, hμ_le, hRH⟩ :=
    lions_sobolev_concentration_compactness hpstar hexp hC hSob hweak_φ hμ_φ hν_φ
  exact ⟨φ, u₀, μ, ν, J, νj, μj, hφ_strict, hμ_fin, hμ_reg, hν_fin, hν_reg, hweak_φ, hμ_φ, hν_φ,
    hJ_ct, hJ_sub, hJ_pos, hJ_zero, hν_eq, hμ_le, hRH⟩

private lemma d1p0_no_atoms_limit_measure {ρ : Measure E} [ρ.IsAddHaarMeasure]
    {Ω : Opens E} {p pstar : ℝ≥0∞} [Fact (1 ≤ p)] (hpstar : pstar ≠ ⊤)
    (hexp : pstar⁻¹ + (finrank ℝ E : ℝ≥0∞)⁻¹ = p⁻¹)
    {u : ℕ → TauCeti.D1p0 ρ Ω p} {u₀ : TauCeti.D1p0 ρ Ω p}
    (hweak : Tendsto (fun k ↦ toWeakSpace ℝ (TauCeti.D1p0 ρ Ω p) (u k))
      atTop (𝓝 (toWeakSpace ℝ (TauCeti.D1p0 ρ Ω p) u₀)))
    {ν : Measure E} [IsFiniteMeasure ν]
    (hν : ∀ f : C_c(E, ℝ), Tendsto (fun k ↦ ∫ x in Ω, f x *
      |(TauCeti.D1p0.sobolevEmbeddingL hexp (u k) : E → ℝ) x| ^ pstar.toReal ∂ρ)
      atTop (𝓝 (∫ x, f x ∂ν)))
    (hno_atoms : ∀ x : E, ν {x} = 0)
    {M : ℝ} (hu_norm : ∀ k, ‖u k‖ ≤ M) :
    ν = (ρ.restrict Ω).withDensity (fun x ↦
      ENNReal.ofReal (|(TauCeti.D1p0.sobolevEmbeddingL hexp u₀ : E → ℝ) x| ^ pstar.toReal)) := by
  let _ := Fact.mk (TauCeti.one_le_of_inv_add_eq_inv hexp)
  obtain ⟨_, hp_top, _, _, _, _, _, _⟩ := sobolev_exp_props (E := E) hpstar hexp
  let σ : ℕ → Measure E := fun k ↦ (ρ.restrict Ω).withDensity fun x ↦
    ENNReal.ofReal (‖(u k : Lp E p (ρ.restrict Ω)) x‖ ^ p.toReal)
  have hσ_mass : ∀ k, σ k Set.univ ≤ ENNReal.ofReal ((max M 0) ^ p.toReal) := fun k ↦
    d1p0_grad_withDensity_univ_le hp_top (u k) ((hu_norm k).trans (le_max_left _ _))
  obtain ⟨μ, φ, -, hμ_fin, -, hφ, hμ_lim⟩ :=
    MeasureTheory.exists_subseq_vague_tendsto σ ENNReal.ofReal_ne_top hσ_mass
  have hμ_φ (f : C_c(E, ℝ)) : Tendsto (fun k ↦ ∫ x in Ω, f x *
      ‖(u (φ k) : Lp E p (ρ.restrict Ω)) x‖ ^ p.toReal ∂ρ) atTop (𝓝 (∫ x, f x ∂μ)) := by
    have heq (k : ℕ) := d1p0_integral_grad_withDensity hp_top (u (φ k)) f
    simpa only [σ, heq] using hμ_lim f
  obtain ⟨J, νj, _, _, _, hJ_pos, _, hdecomp, _, _⟩ :=
    lions_sobolev_concentration_compactness hpstar hexp (by positivity)
      (TauCeti.D1p0.norm_sobolevEmbeddingL_le hpstar hexp)
      (hweak.comp hφ.tendsto_atTop) hμ_φ (fun f ↦ (hν f).comp hφ.tendsto_atTop)
  have hJ_empty : J = ∅ := by
    rw [Set.eq_empty_iff_forall_notMem]
    intro x hx
    have hpos : 0 < ENNReal.ofReal (νj x) := ENNReal.ofReal_pos.mpr (hJ_pos x hx).1
    have hle : ENNReal.ofReal (νj x) ≤ ν {x} := by
      rw [hdecomp, add_apply,
        Measure.sum_apply _ (MeasurableSingletonClass.measurableSet_singleton x)]
      refine le_add_left ?_
      have h1 : (ENNReal.ofReal (νj x) • Measure.dirac x) {x} = ENNReal.ofReal (νj x) := by simp
      have htsum := le_tsum
        (fun z : J ↦ (ENNReal.ofReal (νj z.1) • Measure.dirac z.1) {x}) ⟨x, hx⟩
      rw [h1] at htsum
      exact htsum
    rw [hno_atoms x] at hle
    exact (hle.trans_lt hpos).false
  rw [hdecomp, hJ_empty]
  simp

private lemma d1p0_tail_tendsto_zero {ρ : Measure E} [ρ.IsAddHaarMeasure]
    {Ω : Opens E} {p pstar : ℝ≥0∞}
    [Fact (1 ≤ p)] (hexp : pstar⁻¹ + (finrank ℝ E : ℝ≥0∞)⁻¹ = p⁻¹)
    {u₀ : TauCeti.D1p0 ρ Ω p}
    (hu₀_int : Integrable (fun x ↦
      |(TauCeti.D1p0.sobolevEmbeddingL hexp u₀ : E → ℝ) x| ^ pstar.toReal) (ρ.restrict Ω)) :
    Tendsto (fun m : ℕ ↦
      ∫ x in (Ω : Set E) ∩ (Metric.closedBall (0 : E) (m : ℝ))ᶜ,
        |(TauCeti.D1p0.sobolevEmbeddingL hexp u₀ : E → ℝ) x| ^ pstar.toReal ∂ρ)
      atTop (𝓝 0) := by
  have h_int_lim : Tendsto (fun m : ℕ ↦ ∫ x in Ω,
      ((Metric.closedBall (0 : E) (m : ℝ))ᶜ).indicator
        (fun y ↦ |(TauCeti.D1p0.sobolevEmbeddingL hexp u₀ : E → ℝ) y| ^ pstar.toReal) x ∂ρ)
      atTop (𝓝 (∫ _ in Ω, (0 : ℝ) ∂ρ)) := by
    refine tendsto_integral_of_dominated_convergence
      (fun y ↦ |(TauCeti.D1p0.sobolevEmbeddingL hexp u₀ : E → ℝ) y| ^ pstar.toReal)
      (fun m ↦ hu₀_int.aestronglyMeasurable.indicator
        Metric.isClosed_closedBall.measurableSet.compl)
      hu₀_int
      (fun m ↦ Eventually.of_forall fun y ↦ by
        rw [Real.norm_of_nonneg (Set.indicator_nonneg (fun _ _ ↦
          Real.rpow_nonneg (abs_nonneg _) _) _)]
        by_cases hy : y ∈ (Metric.closedBall (0 : E) (m : ℝ))ᶜ
        · rw [Set.indicator_of_mem hy]
        · rw [Set.indicator_of_notMem hy]
          exact Real.rpow_nonneg (abs_nonneg _) _)
      (Eventually.of_forall fun y ↦ by
        obtain ⟨m₀, hm₀⟩ := exists_nat_ge ‖y‖
        refine tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨m₀, fun m hm ↦ ?_⟩)
        have hy_mem : y ∈ Metric.closedBall (0 : E) (m : ℝ) := by
          rw [Metric.mem_closedBall, dist_zero_right]
          exact hm₀.trans (Nat.cast_le.mpr hm)
        dsimp only
        rw [Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hy_mem)])
  rw [integral_zero] at h_int_lim
  refine h_int_lim.congr fun m ↦ ?_
  rw [setIntegral_indicator Metric.isClosed_closedBall.measurableSet.compl]

private lemma d1p0_no_atoms_norm_tendsto {ρ : Measure E} [ρ.IsAddHaarMeasure]
    {Ω : Opens E} {p pstar : ℝ≥0∞}
    [Fact (1 ≤ p)] (hpstar : pstar ≠ ⊤)
    (hexp : pstar⁻¹ + (finrank ℝ E : ℝ≥0∞)⁻¹ = p⁻¹)
    {u : ℕ → TauCeti.D1p0 ρ Ω p} {u₀ : TauCeti.D1p0 ρ Ω p}
    {ν : Measure E}
    (hν : ∀ f : C_c(E, ℝ), Tendsto (fun k ↦ ∫ x in Ω, f x *
      |(TauCeti.D1p0.sobolevEmbeddingL hexp (u k) : E → ℝ) x| ^ pstar.toReal ∂ρ)
      atTop (𝓝 (∫ x, f x ∂ν)))
    (htight : ∀ ε : ℝ, 0 < ε → ∃ K : Set E, IsCompact K ∧ ∀ k,
      ∫ x in (Ω : Set E) ∩ Kᶜ,
        |(TauCeti.D1p0.sobolevEmbeddingL hexp (u k) : E → ℝ) x| ^ pstar.toReal ∂ρ ≤ ε)
    (hν_eq : ν = (ρ.restrict Ω).withDensity (fun x ↦
      ENNReal.ofReal (|(TauCeti.D1p0.sobolevEmbeddingL hexp u₀ : E → ℝ) x| ^ pstar.toReal))) :
    Tendsto (fun k ↦
      ∫ x in Ω, |(TauCeti.D1p0.sobolevEmbeddingL hexp (u k) : E → ℝ) x| ^ pstar.toReal ∂ρ)
      atTop (𝓝 (∫ x in Ω,
        |(TauCeti.D1p0.sobolevEmbeddingL hexp u₀ : E → ℝ) x| ^ pstar.toReal ∂ρ)) := by
  let _ := Fact.mk (TauCeti.one_le_of_inv_add_eq_inv hexp)
  obtain ⟨_, _, hpstar0, _, _, _, _, _⟩ := sobolev_exp_props (E := E) hpstar hexp
  have hu₀_int : Integrable (fun x ↦
      |(TauCeti.D1p0.sobolevEmbeddingL hexp u₀ : E → ℝ) x| ^ pstar.toReal) (ρ.restrict Ω) := by
    have h :=
      (Lp.memLp (TauCeti.D1p0.sobolevEmbeddingL hexp u₀)).integrable_norm_rpow hpstar0 hpstar
    simpa only [Real.norm_eq_abs] using h
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨K₂, hK₂, hK₂_tight⟩ := htight (ε / 4) (by positivity)
  obtain ⟨m₁, hm₁⟩ :=
    ((d1p0_tail_tendsto_zero hexp hu₀_int).eventually
      (Iio_mem_nhds (by positivity : (0 : ℝ) < ε / 4))).exists
  let K : Set E := Metric.closedBall (0 : E) (m₁ : ℝ) ∪ K₂
  have hK_cpt : IsCompact K := (isCompact_closedBall 0 _).union hK₂
  obtain ⟨f0, hf1, hfc, _, hfr⟩ :=
    exists_continuousMap_one_of_isCompact_subset_isOpen hK_cpt isOpen_univ (Set.subset_univ K)
  let f : C_c(E, ℝ) := ⟨f0, hfc⟩
  have hf_lim : Tendsto (fun k ↦ ∫ x in Ω, f x *
      |(TauCeti.D1p0.sobolevEmbeddingL hexp (u k) : E → ℝ) x| ^ pstar.toReal ∂ρ)
      atTop (𝓝 (∫ x in Ω, f x *
        |(TauCeti.D1p0.sobolevEmbeddingL hexp u₀ : E → ℝ) x| ^ pstar.toReal ∂ρ)) := by
    have h1 := hν f
    have hν_f : ∫ x, f x ∂ν = ∫ x in Ω, f x *
        |(TauCeti.D1p0.sobolevEmbeddingL hexp u₀ : E → ℝ) x| ^ pstar.toReal ∂ρ := by
      rw [hν_eq, integral_withDensity_eq_integral_toReal_smul₀
        hu₀_int.aemeasurable.ennreal_ofReal (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
      refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
      dsimp only
      rw [ENNReal.toReal_ofReal (Real.rpow_nonneg (abs_nonneg _) _), smul_eq_mul, mul_comm]
    rwa [hν_f] at h1
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 hf_lim (ε / 4) (by positivity)
  refine ⟨N, fun k hk ↦ ?_⟩
  have h_uk_int : Integrable (fun x ↦
      |(TauCeti.D1p0.sobolevEmbeddingL hexp (u k) : E → ℝ) x| ^ pstar.toReal) (ρ.restrict Ω) := by
    have h := (Lp.memLp (TauCeti.D1p0.sobolevEmbeddingL hexp (u k))).integrable_norm_rpow
      hpstar0 hpstar
    simpa only [Real.norm_eq_abs] using h
  have h_diff_cut (w : TauCeti.D1p0 ρ Ω p)
      (hw_int : Integrable (fun x ↦
        |(TauCeti.D1p0.sobolevEmbeddingL hexp w : E → ℝ) x| ^ pstar.toReal) (ρ.restrict Ω))
      (S : Set E) (hS : MeasurableSet S) (hKS : S ⊆ K) :
      |∫ x in Ω, |(TauCeti.D1p0.sobolevEmbeddingL hexp w : E → ℝ) x| ^ pstar.toReal ∂ρ -
        ∫ x in Ω, f x * |(TauCeti.D1p0.sobolevEmbeddingL hexp w : E → ℝ) x| ^ pstar.toReal ∂ρ| ≤
        ∫ x in (Ω : Set E) ∩ Sᶜ,
          |(TauCeti.D1p0.sobolevEmbeddingL hexp w : E → ℝ) x| ^ pstar.toReal ∂ρ := by
    have h_one : ∀ x, (1 - f x) * |(TauCeti.D1p0.sobolevEmbeddingL hexp w : E → ℝ) x| ^
        pstar.toReal ≤ Sᶜ.indicator (fun y ↦
          |(TauCeti.D1p0.sobolevEmbeddingL hexp w : E → ℝ) y| ^ pstar.toReal) x := fun x ↦ by
      by_cases hx : x ∈ S
      · have hfx : f x = 1 := hf1 (hKS hx)
        rw [Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hx), hfx, sub_self, zero_mul]
      · rw [Set.indicator_of_mem hx]
        have h0 : 0 ≤ f x := (hfr x).1
        exact mul_le_of_le_one_left (Real.rpow_nonneg (abs_nonneg _) _) (by linarith)
    have h_nonneg : 0 ≤ ∫ x in Ω, (1 - f x) *
        |(TauCeti.D1p0.sobolevEmbeddingL hexp w : E → ℝ) x| ^ pstar.toReal ∂ρ :=
      integral_nonneg fun x ↦ by
        have h1 : f x ≤ 1 := (hfr x).2
        exact mul_nonneg (by linarith) (Real.rpow_nonneg (abs_nonneg _) _)
    have hf_int : Integrable (fun x ↦ f x *
        |(TauCeti.D1p0.sobolevEmbeddingL hexp w : E → ℝ) x| ^ pstar.toReal) (ρ.restrict Ω) :=
      hw_int.bdd_mul f.continuous.aestronglyMeasurable (ae_of_all _ fun x ↦ by
        have hle_b := BoundedContinuousFunction.norm_coe_le_norm f.toBoundedContinuousFunction x
        simpa [CompactlySupportedContinuousMap.toBoundedContinuousFunction_apply,
          Real.norm_eq_abs] using hle_b)
    have hsub_eq : ∫ x in Ω, |(TauCeti.D1p0.sobolevEmbeddingL hexp w : E →
      ℝ) x| ^ pstar.toReal ∂ρ -
        ∫ x in Ω, f x * |(TauCeti.D1p0.sobolevEmbeddingL hexp w : E → ℝ) x| ^ pstar.toReal ∂ρ =
        ∫ x in Ω, (1 - f x) *
          |(TauCeti.D1p0.sobolevEmbeddingL hexp w : E → ℝ) x| ^ pstar.toReal ∂ρ := by
      rw [← integral_sub hw_int hf_int]
      refine integral_congr_ae (ae_of_all _ fun x ↦ ?_); ring
    rw [hsub_eq, abs_of_nonneg h_nonneg]
    calc ∫ x in Ω, (1 - f x) *
          |(TauCeti.D1p0.sobolevEmbeddingL hexp w : E → ℝ) x| ^ pstar.toReal ∂ρ
        ≤ ∫ x in Ω, Sᶜ.indicator (fun y ↦
            |(TauCeti.D1p0.sobolevEmbeddingL hexp w : E → ℝ) y| ^ pstar.toReal) x ∂ρ :=
          integral_mono (hw_int.sub hf_int |>.congr
            (ae_of_all _ fun x ↦ by simp only [Pi.sub_apply]; ring))
            (hw_int.indicator hS.compl) h_one
      _ = ∫ x in (Ω : Set E) ∩ Sᶜ,
            |(TauCeti.D1p0.sobolevEmbeddingL hexp w : E → ℝ) x| ^ pstar.toReal ∂ρ := by
          rw [setIntegral_indicator hS.compl]
  have h1 := h_diff_cut (u k) h_uk_int K₂ hK₂.measurableSet Set.subset_union_right
  have h2 : |∫ x in Ω, f x * |(TauCeti.D1p0.sobolevEmbeddingL hexp (u k) : E → ℝ) x| ^
      pstar.toReal ∂ρ -
      ∫ x in Ω, f x * |(TauCeti.D1p0.sobolevEmbeddingL hexp u₀ : E → ℝ) x| ^
      pstar.toReal ∂ρ| < ε / 4 := by
    simpa [Real.dist_eq] using hN k hk
  have h3 := h_diff_cut u₀ hu₀_int (Metric.closedBall 0 (m₁ : ℝ))
    Metric.isClosed_closedBall.measurableSet Set.subset_union_left
  have h_uk_tail := hK₂_tight k
  rw [Real.dist_eq]
  calc |∫ x in Ω, |(TauCeti.D1p0.sobolevEmbeddingL hexp (u k) : E → ℝ) x| ^ pstar.toReal ∂ρ -
        ∫ x in Ω, |(TauCeti.D1p0.sobolevEmbeddingL hexp u₀ : E → ℝ) x| ^ pstar.toReal ∂ρ|
      ≤ |∫ x in Ω, |(TauCeti.D1p0.sobolevEmbeddingL hexp (u k) : E → ℝ) x| ^ pstar.toReal ∂ρ -
          ∫ x in Ω, f x * |(TauCeti.D1p0.sobolevEmbeddingL hexp (u k) : E → ℝ) x| ^
          pstar.toReal ∂ρ| +
        (|∫ x in Ω, f x * |(TauCeti.D1p0.sobolevEmbeddingL hexp (u k) : E → ℝ) x| ^
          pstar.toReal ∂ρ -
          ∫ x in Ω, f x * |(TauCeti.D1p0.sobolevEmbeddingL hexp u₀ : E → ℝ) x| ^
          pstar.toReal ∂ρ| +
        |∫ x in Ω, |(TauCeti.D1p0.sobolevEmbeddingL hexp u₀ : E → ℝ) x| ^ pstar.toReal ∂ρ -
          ∫ x in Ω, f x * |(TauCeti.D1p0.sobolevEmbeddingL hexp u₀ : E → ℝ) x| ^
          pstar.toReal ∂ρ|) := by
        have hsp : ∀ a b c d : ℝ, a - d = (a - b) + ((b - c) - (d - c)) := fun _ _ _ _ ↦ by ring
        rw [hsp _ (∫ x in Ω, f x * |(TauCeti.D1p0.sobolevEmbeddingL hexp (u k) : E → ℝ) x| ^
          pstar.toReal ∂ρ) (∫ x in Ω, f x * |(TauCeti.D1p0.sobolevEmbeddingL hexp u₀ : E → ℝ) x| ^
          pstar.toReal ∂ρ) _]
        exact (abs_add_le _ _).trans (by gcongr; exact abs_sub _ _)
    _ < ε / 4 + (ε / 4 + ε / 4) := by linarith
    _ < ε := by linarith

private lemma d1p0_tendsto_subseq_of_norm_tendsto {ρ : Measure E} [ρ.IsAddHaarMeasure]
    {Ω : Opens E} {p pstar : ℝ≥0∞} [Fact (1 ≤ p)] (hpstar : pstar ≠ ⊤)
    (hexp : pstar⁻¹ + (finrank ℝ E : ℝ≥0∞)⁻¹ = p⁻¹)
    {u : ℕ → TauCeti.D1p0 ρ Ω p} {u₀ : TauCeti.D1p0 ρ Ω p}
    (hweak : Tendsto (fun k ↦ toWeakSpace ℝ (TauCeti.D1p0 ρ Ω p) (u k))
      atTop (𝓝 (toWeakSpace ℝ (TauCeti.D1p0 ρ Ω p) u₀)))
    {M : ℝ} (hu_norm : ∀ k, ‖u k‖ ≤ M)
    (hnorm_lim : Tendsto (fun k ↦
      ∫ x in Ω, |(TauCeti.D1p0.sobolevEmbeddingL hexp (u k) : E → ℝ) x| ^ pstar.toReal ∂ρ)
      atTop (𝓝 (∫ x in Ω,
        |(TauCeti.D1p0.sobolevEmbeddingL hexp u₀ : E → ℝ) x| ^ pstar.toReal ∂ρ)))
    {σ : ℕ → ℕ} (hσ : StrictMono σ) :
    let _ := Fact.mk (TauCeti.one_le_of_inv_add_eq_inv hexp)
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧
      Tendsto (fun k ↦ TauCeti.D1p0.sobolevEmbeddingL hexp (u (σ (ψ k))))
        atTop (𝓝 (TauCeti.D1p0.sobolevEmbeddingL hexp u₀)) := by
  let _ := Fact.mk (TauCeti.one_le_of_inv_add_eq_inv hexp)
  obtain ⟨_, _, hpstar0, _, _, hp_real, hp_lt_pstar_real, _⟩ :=
    sobolev_exp_props (E := E) hpstar hexp
  have hp₀_pos : 0 < p.toReal := zero_lt_one.trans_le hp_real
  have hq₀_pos : 0 < pstar.toReal := hp₀_pos.trans hp_lt_pstar_real
  have hweak_σ : Tendsto (fun k ↦ toWeakSpace ℝ (TauCeti.D1p0 ρ ⊤ p)
      (d1p0ExtendByZeroₗᵢ (u (σ k))))
      atTop (𝓝 (toWeakSpace ℝ (TauCeti.D1p0 ρ ⊤ p) (d1p0ExtendByZeroₗᵢ u₀))) := by
    rw [TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto] at hweak ⊢
    intro ℓ
    exact (hweak (ℓ.comp (d1p0ExtendByZeroₗᵢ (μ := ρ) (Ω := Ω) (p :=
      p)).toContinuousLinearMap)).comp hσ.tendsto_atTop
  obtain ⟨ψ, hψ, hae_top⟩ := d1p0_top_exists_subseq_tendsto_ae hpstar hexp hweak_σ
  have hae : ∀ᵐ x ∂(ρ.restrict Ω),
      Tendsto (fun k ↦ (TauCeti.D1p0.sobolevEmbeddingL hexp (u (σ (ψ k))) : E → ℝ) x)
        atTop (𝓝 ((TauCeti.D1p0.sobolevEmbeddingL hexp u₀ : E → ℝ) x)) := by
    have h1 (k : ℕ) :=
      (sobolevEmbeddingL_d1p0ExtendByZeroₗᵢ_ae hpstar hexp (u (σ (ψ k)))).filter_mono
      (ae_mono (Measure.restrict_le_self (s := (Ω : Set E))))
    have h2 := (sobolevEmbeddingL_d1p0ExtendByZeroₗᵢ_ae hpstar hexp u₀).filter_mono
      (ae_mono (Measure.restrict_le_self (s := (Ω : Set E))))
    have hae_res := hae_top.filter_mono (ae_mono (Measure.restrict_le_self (s := (Ω : Set E))))
    filter_upwards [ae_all_iff.mpr h1, h2, hae_res, ae_restrict_mem Ω.isOpen.measurableSet]
      with x hx1 hx2 hlim hxΩ
    refine hlim.congr' (Eventually.of_forall fun k ↦ ?_) |>.trans_eq ?_
    · rw [hx1 k, Set.indicator_of_mem hxΩ]
    · rw [hx2, Set.indicator_of_mem hxΩ]
  let C₀ : ℝ := SNormLESNormFDerivOfEqConst ℝ ρ p.toReal
  have hbound : ∀ k, ∫ x in Ω,
      ‖(TauCeti.D1p0.sobolevEmbeddingL hexp (u (σ (ψ k))) : E → ℝ) x‖ ^ pstar.toReal ∂ρ ≤
      (C₀ * M) ^ pstar.toReal := fun k ↦ by
    have h1 := Lp.integral_norm_rpow_eq_norm_rpow hpstar0 hpstar
      (TauCeti.D1p0.sobolevEmbeddingL hexp (u (σ (ψ k))))
    rw [h1]
    refine Real.rpow_le_rpow (norm_nonneg _) ?_ hq₀_pos.le
    exact (TauCeti.D1p0.norm_sobolevEmbeddingL_le hpstar hexp _).trans
      (mul_le_mul_of_nonneg_left (hu_norm _) (by positivity))
  have hBL := brezisLieb_tendsto_integral_mul_sub_rpow (μ := ρ.restrict Ω) hq₀_pos
    (fun k ↦ Lp.aestronglyMeasurable (TauCeti.D1p0.sobolevEmbeddingL hexp (u (σ (ψ k)))))
    (Lp.aestronglyMeasurable (TauCeti.D1p0.sobolevEmbeddingL hexp u₀))
    (fun k ↦ (Lp.memLp (TauCeti.D1p0.sobolevEmbeddingL hexp (u (σ (ψ k))))).integrable_norm_rpow
      hpstar0 hpstar)
    ((Lp.memLp (TauCeti.D1p0.sobolevEmbeddingL hexp u₀)).integrable_norm_rpow hpstar0 hpstar)
    ⟨(C₀ * M) ^ pstar.toReal, hbound⟩ hae (w := fun _ ↦ (1 : ℝ))
    aestronglyMeasurable_const ⟨1, fun _ ↦ by norm_num⟩
  have hnorm_sub := hnorm_lim.comp (hσ.comp hψ).tendsto_atTop
  have hdiff0 : Tendsto (fun k ↦ ∫ x in Ω,
      ‖(TauCeti.D1p0.sobolevEmbeddingL hexp (u (σ (ψ k))) : E → ℝ) x -
        (TauCeti.D1p0.sobolevEmbeddingL hexp u₀ : E → ℝ) x‖ ^ pstar.toReal ∂ρ)
      atTop (𝓝 0) := by
    simp only [Real.norm_eq_abs, one_mul] at hBL
    have hsub := hnorm_sub.sub hBL
    simp only [sub_self] at hsub
    refine hsub.congr fun k ↦ ?_
    simp only [Function.comp_def, Real.norm_eq_abs]; ring
  have hnorm_diff0 : Tendsto (fun k ↦
      ‖TauCeti.D1p0.sobolevEmbeddingL hexp (u (σ (ψ k))) -
        TauCeti.D1p0.sobolevEmbeddingL hexp u₀‖) atTop (𝓝 0) := by
    have hp_lim : Tendsto (fun k ↦ (∫ x in Ω,
        ‖(TauCeti.D1p0.sobolevEmbeddingL hexp (u (σ (ψ k))) : E → ℝ) x -
          (TauCeti.D1p0.sobolevEmbeddingL hexp u₀ : E → ℝ) x‖ ^ pstar.toReal ∂ρ) ^
        (1 / pstar.toReal)) atTop (𝓝 0) := by
      simpa only [Function.comp_def, Real.zero_rpow (one_div_ne_zero hq₀_pos.ne')] using
        (Continuous.continuousAt (Real.continuous_rpow_const (q := 1 / pstar.toReal)
          (by positivity))).tendsto.comp hdiff0
    refine hp_lim.congr fun k ↦ ?_
    have h1 := Lp.integral_norm_rpow_eq_norm_rpow hpstar0 hpstar
      (TauCeti.D1p0.sobolevEmbeddingL hexp (u (σ (ψ k))) -
        TauCeti.D1p0.sobolevEmbeddingL hexp u₀)
    have h2 : ∫ x in Ω,
        ‖(TauCeti.D1p0.sobolevEmbeddingL hexp (u (σ (ψ k))) : E → ℝ) x -
          (TauCeti.D1p0.sobolevEmbeddingL hexp u₀ : E → ℝ) x‖ ^ pstar.toReal ∂ρ =
        ‖TauCeti.D1p0.sobolevEmbeddingL hexp (u (σ (ψ k))) -
          TauCeti.D1p0.sobolevEmbeddingL hexp u₀‖ ^ pstar.toReal := by
      rw [← h1]
      refine integral_congr_ae ((Lp.coeFn_sub
        (TauCeti.D1p0.sobolevEmbeddingL hexp (u (σ (ψ k))))
        (TauCeti.D1p0.sobolevEmbeddingL hexp u₀)).mono fun x hx ↦ ?_)
      dsimp only
      rw [hx, Pi.sub_apply]
    rw [h2, ← Real.rpow_mul (norm_nonneg _), mul_one_div_cancel hq₀_pos.ne', Real.rpow_one]
  exact ⟨ψ, hψ, tendsto_iff_norm_sub_tendsto_zero.mpr hnorm_diff0⟩

/-- **Strong `L^{p⋆}` compactness from vanishing concentration weights (tight case)**:
if `u_k ⇀ u₀` weakly in `D^{1,p}_0(Ω)`, `|u_k|^{p⋆} dx ⇀ ν` vaguely to an atomless measure `ν`,
and `|u_k|^{p⋆} dx` is tight at infinity, then `u_k → u₀` strongly in `L^{p⋆}(Ω)`. -/
theorem d1p0_tendsto_sobolevEmbeddingL_of_no_atoms {ρ : Measure E} [ρ.IsAddHaarMeasure]
    {Ω : Opens E} {p pstar : ℝ≥0∞} [Fact (1 ≤ p)] (hpstar : pstar ≠ ⊤)
    (hexp : pstar⁻¹ + (finrank ℝ E : ℝ≥0∞)⁻¹ = p⁻¹)
    {u : ℕ → TauCeti.D1p0 ρ Ω p} {u₀ : TauCeti.D1p0 ρ Ω p}
    (hweak : Tendsto (fun k ↦ toWeakSpace ℝ (TauCeti.D1p0 ρ Ω p) (u k))
      atTop (𝓝 (toWeakSpace ℝ (TauCeti.D1p0 ρ Ω p) u₀)))
    {ν : Measure E} [IsFiniteMeasure ν]
    (hν : ∀ f : C_c(E, ℝ), Tendsto (fun k ↦ ∫ x in Ω, f x *
      |(TauCeti.D1p0.sobolevEmbeddingL hexp (u k) : E → ℝ) x| ^ pstar.toReal ∂ρ)
      atTop (𝓝 (∫ x, f x ∂ν)))
    (hno_atoms : ∀ x : E, ν {x} = 0)
    (htight : ∀ ε : ℝ, 0 < ε → ∃ K : Set E, IsCompact K ∧ ∀ k,
      ∫ x in (Ω : Set E) ∩ Kᶜ,
        |(TauCeti.D1p0.sobolevEmbeddingL hexp (u k) : E → ℝ) x| ^ pstar.toReal ∂ρ ≤ ε) :
    let _ := Fact.mk (TauCeti.one_le_of_inv_add_eq_inv hexp)
    Tendsto (fun k ↦ TauCeti.D1p0.sobolevEmbeddingL hexp (u k))
      atTop (𝓝 (TauCeti.D1p0.sobolevEmbeddingL hexp u₀)) := by
  let _ := Fact.mk (TauCeti.one_le_of_inv_add_eq_inv hexp)
  obtain ⟨M, hM⟩ :=
    (hweak.isBounded_range_of_toWeakSpace).subset_closedBall (0 : TauCeti.D1p0 ρ Ω p)
  have hu_norm : ∀ k, ‖u k‖ ≤ M := fun k ↦ by
    simpa [Metric.mem_closedBall, dist_zero_right] using hM (Set.mem_range_self k)
  have hν_eq := d1p0_no_atoms_limit_measure hpstar hexp hweak hν hno_atoms hu_norm
  have hnorm_lim := d1p0_no_atoms_norm_tendsto hpstar hexp hν htight hν_eq
  refine tendsto_of_strictMono_subseq fun _ hσ ↦
    d1p0_tendsto_subseq_of_norm_tendsto hpstar hexp hweak hu_norm hnorm_lim hσ

/-- **Strong `L^{p⋆}` compactness from vanishing concentration weights on bounded domains**:
on a bounded open domain `Ω`, tightness is automatic, so weak convergence in `D^{1,p}_0(Ω)`
together with vague convergence of `|u_k|^{p⋆} dx` to an atomless measure yields strong
convergence in `L^{p⋆}(Ω)`. -/
theorem d1p0_tendsto_sobolevEmbeddingL_of_no_atoms_of_isBounded {ρ : Measure E}
    [ρ.IsAddHaarMeasure]
    {Ω : Opens E} (hΩ : Bornology.IsBounded (Ω : Set E)) {p pstar : ℝ≥0∞} [Fact (1 ≤ p)]
    (hpstar : pstar ≠ ⊤)
    (hexp : pstar⁻¹ + (finrank ℝ E : ℝ≥0∞)⁻¹ = p⁻¹)
    {u : ℕ → TauCeti.D1p0 ρ Ω p} {u₀ : TauCeti.D1p0 ρ Ω p}
    (hweak : Tendsto (fun k ↦ toWeakSpace ℝ (TauCeti.D1p0 ρ Ω p) (u k))
      atTop (𝓝 (toWeakSpace ℝ (TauCeti.D1p0 ρ Ω p) u₀)))
    {ν : Measure E} [IsFiniteMeasure ν]
    (hν : ∀ f : C_c(E, ℝ), Tendsto (fun k ↦ ∫ x in Ω, f x *
      |(TauCeti.D1p0.sobolevEmbeddingL hexp (u k) : E → ℝ) x| ^ pstar.toReal ∂ρ)
      atTop (𝓝 (∫ x, f x ∂ν)))
    (hno_atoms : ∀ x : E, ν {x} = 0) :
    let _ := Fact.mk (TauCeti.one_le_of_inv_add_eq_inv hexp)
    Tendsto (fun k ↦ TauCeti.D1p0.sobolevEmbeddingL hexp (u k))
      atTop (𝓝 (TauCeti.D1p0.sobolevEmbeddingL hexp u₀)) := by
  refine d1p0_tendsto_sobolevEmbeddingL_of_no_atoms hpstar hexp hweak hν hno_atoms
    fun ε hε ↦ ⟨closure (Ω : Set E), hΩ.isCompact_closure, fun k ↦ ?_⟩
  have hempty : (Ω : Set E) ∩ (closure (Ω : Set E))ᶜ = ∅ :=
    Set.eq_empty_of_forall_notMem fun x ⟨hx1, hx2⟩ ↦ hx2 (subset_closure hx1)
  rw [hempty, Measure.restrict_empty, integral_zero_measure]
  exact hε.le

end LionsConcentrationCompactness

end Variational
