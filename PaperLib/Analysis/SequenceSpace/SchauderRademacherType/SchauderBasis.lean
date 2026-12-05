/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.RCLike.Basic
public import TauCeti.Analysis.Normed.Module.Bases.Monotone

import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Topology.MetricSpace.CauSeqFilter
import TauCeti.Analysis.Normed.Lp.Basis
import TauCeti.Analysis.Normed.Module.Bases.Unconditional
import TauCeti.Topology.ContinuousMap.ZeroAtInfty.Basis

/-!
# Schauder Bases, Banach's Basis-Constant Theorem, and Unconditional Renormings

Foundational theory of Schauder and unconditional bases in Banach spaces, proved unconditionally
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Schauder bases and Banach's basis-constant theorem**: unbundled topological Schauder bases
   (`PaperLib.Analysis.SequenceSpace.IsSchauderBasis`), algebraic coordinate functionals
   (`IsSchauderBasis.coordFun`), completeness of the maximal partial-sum sequence space
   (`PaperLib.Analysis.SequenceSpace.SchauderCoeffSeq`), continuity of coordinate functionals
   (`IsSchauderBasis.coordCLM`) via the bounded inverse theorem, uniform projection bounds
   (`PaperLib.Analysis.SequenceSpace.schauderBasis_uniformProjectionBound`,
   `PaperLib.Analysis.SequenceSpace.isSchauderBasis_uniformProjectionBound`), and monotone renorming
   (`PaperLib.Analysis.SequenceSpace.schauderBasis_monotoneRenorm`).
2. **Unconditional bases and renorming**: unbundled unconditional bases
   (`PaperLib.Analysis.SequenceSpace.IsUnconditionalBasis`), upgrade to
   `UnconditionalSchauderBasis` (`IsUnconditionalBasis.toUnconditionalSchauderBasis`), signed
   multiplier and projection-bound characterizations
   (`PaperLib.Analysis.SequenceSpace.isUnconditionalBasis_iff_signedMultiplierBound`,
   `PaperLib.Analysis.SequenceSpace.isUnconditionalBasis_iff_projBound`), and unconditional
   monotone renorming (`PaperLib.Analysis.SequenceSpace.UnconditionalMonotoneRenorm`,
   `PaperLib.Analysis.SequenceSpace.unconditionalBasis_monotoneRenorm`).

## Main definitions

* `PaperLib.Analysis.SequenceSpace.IsSchauderBasis`: unbundled Schauder basis predicate for a
  sequence `e : ℕ → X` via unique conditional series expansions.
* `PaperLib.Analysis.SequenceSpace.IsSchauderBasis.coordFun`: algebraic linear coordinate
  functionals of a Schauder basis.
* `PaperLib.Analysis.SequenceSpace.SchauderCoeffSeq`: Banach space of conditionally summable
  coefficient sequences equipped with the maximal partial-sum norm.
* `PaperLib.Analysis.SequenceSpace.SchauderCoeffSeq.sumCLM`: contractive summation operator from
  `SchauderCoeffSeq` into `X`.
* `PaperLib.Analysis.SequenceSpace.IsSchauderBasis.coeffEquiv`: continuous linear equivalence
  between `SchauderCoeffSeq` and `X` in a Banach space over a complete field.
* `PaperLib.Analysis.SequenceSpace.IsSchauderBasis.coordCLM`: continuous biorthogonal coordinate
  functionals in `StrongDual 𝕜 X`.
* `PaperLib.Analysis.SequenceSpace.IsSchauderBasis.toSchauderBasis`: upgrade of `IsSchauderBasis`
  to Mathlib's `SchauderBasis 𝕜 X`.
* `PaperLib.Analysis.SequenceSpace.IsUnconditionalBasis`: unbundled unconditional basis predicate
  via unique unconditionally convergent expansions.
* `PaperLib.Analysis.SequenceSpace.IsUnconditionalBasis.coordFun`: algebraic linear coordinate
  functionals of an unconditional basis.
* `PaperLib.Analysis.SequenceSpace.IsUnconditionalBasis.toUnconditionalSchauderBasis`: upgrade to
  Mathlib's `UnconditionalSchauderBasis β 𝕜 X`.
* `PaperLib.Analysis.SequenceSpace.UnconditionalMonotoneRenorm`: equivalent renorming
  `‖x‖_u = ⨆ A, ‖b.proj A x‖` making all finite coordinate projections contractive.

## Main results

* `PaperLib.Analysis.SequenceSpace.schauderBasis_uniformProjectionBound`,
  `PaperLib.Analysis.SequenceSpace.isSchauderBasis_uniformProjectionBound`: Banach's basis-constant
  theorem yielding uniform projection and biorthogonal product bounds.
* `PaperLib.Analysis.SequenceSpace.schauderBasis_monotoneRenorm`: equivalent monotone renorming of
  a Schauder basis with exact basis constant `1`.
* `PaperLib.Analysis.SequenceSpace.isUnconditionalBasis_iff_signedMultiplierBound`,
  `PaperLib.Analysis.SequenceSpace.isUnconditionalBasis_iff_projBound`: signed multiplier and
  uniform projection-bound characterizations of unconditional bases.
* `PaperLib.Analysis.SequenceSpace.unconditionalBasis_monotoneRenorm`: equivalent unconditional
  monotone renorming with contractive finite coordinate projections.

## References

* [F. Albiac and N. J. Kalton, *Topics in Banach Space Theory*][Albiac_Kalton_2016] (2016), Graduate
  Texts in Mathematics 233, Chapter 1 (§§1.1–1.2) and Chapter 3 (§3.1), ISBN 3-319-31557-9.
-/

public section

noncomputable section

open Filter Finset Function Set Topology
open scoped BigOperators ENNReal NNReal lp ZeroAtInfty

namespace PaperLib.Analysis.SequenceSpace

section PartialSumSpaces

private theorem supNormSpaceCore {𝕜 E ι X : Type*} [NormedField 𝕜] [AddCommGroup E] [Module 𝕜 E]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] [Nonempty ι] [Norm E]
    (F : E →ₗ[𝕜] (ι → X)) (hnorm : ∀ x, ‖x‖ = ⨆ k, ‖F x k‖)
    (hbdd : ∀ x, BddAbove (Set.range fun k ↦ ‖F x k‖)) (hinj : Function.Injective F) :
    NormedSpace.Core 𝕜 E where
  norm_nonneg x := by
    rw [hnorm]
    exact (norm_nonneg _).trans (le_ciSup (hbdd x) (Classical.arbitrary ι))
  norm_smul c x := by
    rw [hnorm, hnorm]
    have hfun : (fun k ↦ ‖F (c • x) k‖) = fun k ↦ ‖c‖ * ‖F x k‖ := by
      ext k
      simp [map_smul, norm_smul]
    rw [hfun]
    rcases eq_or_lt_of_le (norm_nonneg c) with hc0 | hcpos
    · simp [← hc0]
    · refine le_antisymm
        (ciSup_le fun k ↦ mul_le_mul_of_nonneg_left (le_ciSup (hbdd x) k) hcpos.le) ?_
      rw [← le_div_iff₀' hcpos]
      refine ciSup_le fun k ↦ ?_
      rw [le_div_iff₀' hcpos]
      obtain ⟨M, hM⟩ := hbdd x
      exact le_ciSup ⟨‖c‖ * M, by
        rintro _ ⟨m, rfl⟩
        exact mul_le_mul_of_nonneg_left (hM ⟨m, rfl⟩) hcpos.le⟩ k
  norm_triangle x y := by
    rw [hnorm]
    refine ciSup_le fun k ↦ ?_
    rw [map_add, Pi.add_apply]
    exact (norm_add_le _ _).trans (add_le_add ((hnorm x).symm ▸ le_ciSup (hbdd x) k)
      ((hnorm y).symm ▸ le_ciSup (hbdd y) k))
  norm_eq_zero_iff x := by
    refine ⟨fun hx ↦ hinj ?_, fun hx ↦ by subst hx; simp [hnorm]⟩
    ext k
    rw [map_zero, Pi.zero_apply]
    exact norm_le_zero_iff.1 ((le_ciSup (hbdd x) k).trans_eq ((hnorm x).symm.trans hx))

private lemma hasSum_of_map_atTop {β ι X : Type*} [AddCommMonoid X] [TopologicalSpace X]
    [Preorder ι] {ℱ : ι → Finset β} {L : SummationFilter β}
    (hL : L.filter = Filter.map ℱ atTop) {f : β → X} {x : X} :
    HasSum f x L ↔ Tendsto (fun k ↦ ∑ i ∈ ℱ k, f i) atTop (𝓝 x) := by
  rw [HasSum, hL, Filter.tendsto_map'_iff]
  rfl

private lemma cauchySeq_coord_of_partialSum {𝕜 β ι X S : Type*}
    [NontriviallyNormedField 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    [NormedAddCommGroup S]
    (ℱ : ι → Finset β) (e : β → X) (he : ∀ i, e i ≠ 0) (coe : S → β → 𝕜)
    (hcoe_sub : ∀ a b : S, ∀ i, coe (a - b) i = coe a i - coe b i)
    (hle : ∀ (a : S) (k : ι), ‖∑ i ∈ ℱ k, coe a i • e i‖ ≤ ‖a‖)
    (hsingle : ∀ i : β, ∃ s t : ι, ∀ a : S,
      (∑ j ∈ ℱ s, coe a j • e j) - (∑ j ∈ ℱ t, coe a j • e j) = coe a i • e i)
    {u : ℕ → S} (hu : CauchySeq u) (i : β) : CauchySeq fun k ↦ coe (u k) i := by
  -- Step 1: Isolate the `i`-th term as a difference of two partial sums.
  have hei_pos : 0 < ‖e i‖ := norm_pos_iff.2 (he i)
  obtain ⟨s, t, hst⟩ := hsingle i
  rw [Metric.cauchySeq_iff] at hu ⊢
  intro ε hε
  obtain ⟨K, hK⟩ := hu (ε * ‖e i‖ / 2) (by positivity)
  refine ⟨K, fun k hk m hm ↦ ?_⟩
  have hid : (coe (u k) i - coe (u m) i) • e i =
      (∑ j ∈ ℱ s, coe (u k - u m) j • e j) - ∑ j ∈ ℱ t, coe (u k - u m) j • e j := by
    rw [hst, hcoe_sub]
  -- Step 2: Bound `‖coe (u k) i - coe (u m) i‖ * ‖e i‖` by `2 * dist (u k) (u m)`.
  have hdiff : ‖coe (u k) i - coe (u m) i‖ * ‖e i‖ ≤ 2 * dist (u k) (u m) := by
    rw [← norm_smul, hid]
    have h1 := (hle (u k - u m) s).trans_eq (dist_eq_norm (u k) (u m)).symm
    have h2 := (hle (u k - u m) t).trans_eq (dist_eq_norm (u k) (u m)).symm
    exact (norm_sub_le _ _).trans (by linarith)
  have hkm := hK k hk m hm
  rw [dist_eq_norm]
  exact lt_of_mul_lt_mul_right (by linarith : ‖coe (u k) i - coe (u m) i‖ * ‖e i‖ < ε * ‖e i‖)
    hei_pos.le

private lemma hasSum_limit_of_partialSum {𝕜 β ι X S : Type*}
    [NontriviallyNormedField 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    [NormedAddCommGroup S] [NormedSpace 𝕜 S] [Preorder ι] [IsDirectedOrder ι] [Nonempty ι]
    (ℱ : ι → Finset β) (L : SummationFilter β)
    (hL : L.filter = Filter.map ℱ atTop) (e : β → X) (coe : S → β → 𝕜)
    (hcoe_sub : ∀ a b : S, ∀ i, coe (a - b) i = coe a i - coe b i)
    (hle : ∀ (a : S) (k : ι), ‖∑ i ∈ ℱ k, coe a i • e i‖ ≤ ‖a‖)
    (sumCLM : S →L[𝕜] X) (hsum : ∀ a : S, HasSum (fun i ↦ coe a i • e i) (sumCLM a) L)
    {u : ℕ → S} (hu : CauchySeq u) {a : β → 𝕜}
    (ha : ∀ i, Tendsto (fun k ↦ coe (u k) i) atTop (𝓝 (a i)))
    {x : X} (hx : Tendsto (fun k ↦ sumCLM (u k)) atTop (𝓝 x)) :
    HasSum (fun i ↦ a i • e i) x L := by
  -- Step 1: Pass the uniform Cauchy bound to the limit partial sums.
  have hpart (r : ι) {K : ℕ} {δ : ℝ} (hδ : ∀ k ≥ K, ∀ m ≥ K, dist (u k) (u m) < δ)
      (k : ℕ) (hk : K ≤ k) :
      ‖(∑ i ∈ ℱ r, a i • e i) - ∑ i ∈ ℱ r, coe (u k) i • e i‖ ≤ δ := by
    refine le_of_tendsto (((tendsto_finsetSum (ℱ r) fun i _ ↦
      (ha i).smul tendsto_const_nhds).sub tendsto_const_nhds).norm)
      (eventually_atTop.2 ⟨K, fun m hm ↦ ?_⟩)
    have hsub : (∑ i ∈ ℱ r, coe (u m) i • e i) - ∑ i ∈ ℱ r, coe (u k) i • e i =
        ∑ i ∈ ℱ r, coe (u m - u k) i • e i := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [hcoe_sub, sub_smul]
    rw [hsub]
    exact (hle (u m - u k) r).trans (by simpa [dist_eq_norm] using (hδ m hm k hk).le)
  -- Step 2: Combine `‖S_r(a) - S_r(u_k)‖`, `‖S_r(u_k) - sumCLM(u_k)‖`, and `‖sumCLM(u_k) - x‖`.
  rw [hasSum_of_map_atTop hL, Metric.tendsto_nhds]
  intro ε hε
  rw [Metric.cauchySeq_iff] at hu
  obtain ⟨K₁, hK₁⟩ := hu (ε / 4) (by positivity)
  obtain ⟨K₂, hK₂⟩ := eventually_atTop.1 (Metric.tendsto_nhds.1 hx (ε / 4) (by positivity))
  set k := max K₁ K₂
  have hk_x : ‖sumCLM (u k) - x‖ < ε / 4 := by
    simpa [dist_eq_norm] using hK₂ k (le_max_right _ _)
  have hSk : Tendsto (fun r ↦ ∑ i ∈ ℱ r, coe (u k) i • e i) atTop (𝓝 (sumCLM (u k))) :=
    (hasSum_of_map_atTop hL).1 (hsum (u k))
  obtain ⟨r₀, hr₀⟩ := eventually_atTop.1 (Metric.tendsto_nhds.1 hSk (ε / 4) (by positivity))
  refine eventually_atTop.2 ⟨r₀, fun r hr ↦ ?_⟩
  have h1 := hpart r hK₁ k (le_max_left _ _)
  have h2 : ‖(∑ i ∈ ℱ r, coe (u k) i • e i) - sumCLM (u k)‖ < ε / 4 := by
    simpa [dist_eq_norm] using hr₀ r hr
  rw [dist_eq_norm]
  calc ‖(∑ i ∈ ℱ r, a i • e i) - x‖
      = ‖((∑ i ∈ ℱ r, a i • e i) - ∑ i ∈ ℱ r, coe (u k) i • e i) +
          (((∑ i ∈ ℱ r, coe (u k) i • e i) - sumCLM (u k)) + (sumCLM (u k) - x))‖ := by
        congr 1
        abel
    _ ≤ ‖(∑ i ∈ ℱ r, a i • e i) - ∑ i ∈ ℱ r, coe (u k) i • e i‖ +
          (‖(∑ i ∈ ℱ r, coe (u k) i • e i) - sumCLM (u k)‖ + ‖sumCLM (u k) - x‖) :=
        (norm_add_le _ _).trans (add_le_add le_rfl (norm_add_le _ _))
    _ < ε := by linarith

private lemma completeSpace_of_partialSum {𝕜 β ι X S : Type*}
    [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    [CompleteSpace X] [NormedAddCommGroup S] [NormedSpace 𝕜 S]
    [Preorder ι] [IsDirectedOrder ι] [Nonempty ι]
    (ℱ : ι → Finset β) (L : SummationFilter β)
    (hL : L.filter = Filter.map ℱ atTop) (e : β → X) (he : ∀ i, e i ≠ 0)
    (coe : S → β → 𝕜) (hcoe_sub : ∀ a b : S, ∀ i, coe (a - b) i = coe a i - coe b i)
    (hnorm : ∀ a : S, ‖a‖ = ⨆ k : ι, ‖∑ i ∈ ℱ k, coe a i • e i‖)
    (hbdd : ∀ a : S, BddAbove (Set.range fun k : ι ↦ ‖∑ i ∈ ℱ k, coe a i • e i‖))
    (sumCLM : S →L[𝕜] X) (hsum : ∀ a : S, HasSum (fun i ↦ coe a i • e i) (sumCLM a) L)
    (hsingle : ∀ i : β, ∃ s t : ι, ∀ a : S,
      (∑ j ∈ ℱ s, coe a j • e j) - (∑ j ∈ ℱ t, coe a j • e j) = coe a i • e i)
    (hmk : ∀ (a : β → 𝕜) (x : X), HasSum (fun i ↦ a i • e i) x L →
      ∃ s : S, ∀ i, coe s i = a i) :
    CompleteSpace S := by
  refine Metric.complete_of_cauchySeq_tendsto fun u hu ↦ ?_
  have hle (a : S) (k : ι) : ‖∑ i ∈ ℱ k, coe a i • e i‖ ≤ ‖a‖ :=
    (hnorm a).symm ▸ le_ciSup (hbdd a) k
  -- Step 1: Extract coordinatewise and total-sum limits in `𝕜` and `X`.
  choose a ha using fun i ↦
    cauchySeq_tendsto_of_complete
      (cauchySeq_coord_of_partialSum ℱ e he coe hcoe_sub hle hsingle hu i)
  obtain ⟨x, hx⟩ := cauchySeq_tendsto_of_complete (sumCLM.uniformContinuous.comp_cauchySeq hu)
  -- Step 2: Show the limiting sequence `a` converges to `x` along `L`, giving `aSeq : S`.
  have hasum_a := hasSum_limit_of_partialSum ℱ L hL e coe hcoe_sub hle sumCLM hsum hu ha hx
  obtain ⟨aSeq, haSeq⟩ := hmk a x hasum_a
  -- Step 3: Deduce norm convergence `u k → aSeq` by taking the supremum over `r : ι`.
  refine ⟨aSeq, Metric.tendsto_atTop.2 fun ε hε ↦ ?_⟩
  rw [Metric.cauchySeq_iff] at hu
  obtain ⟨K, hK⟩ := hu (ε / 4) (by positivity)
  refine ⟨K, fun k hk ↦ ?_⟩
  rw [dist_eq_norm]
  have hle' : ‖u k - aSeq‖ ≤ ε / 4 := by
    rw [hnorm]
    refine ciSup_le fun r ↦ ?_
    have ht : Tendsto (fun m ↦ ‖∑ i ∈ ℱ r, coe (u k - u m) i • e i‖) atTop
        (𝓝 ‖∑ i ∈ ℱ r, coe (u k - aSeq) i • e i‖) := by
      simp only [hcoe_sub, haSeq]
      exact (tendsto_finsetSum (ℱ r) fun i _ ↦
        ((tendsto_const_nhds.sub (ha i)).smul tendsto_const_nhds)).norm
    refine le_of_tendsto ht (eventually_atTop.2 ⟨K, fun m hm ↦ ?_⟩)
    exact (hle (u k - u m) r).trans (by simpa [dist_eq_norm] using (hK k hk m hm).le)
  linarith

private def partialSumCLM {𝕜 β X S : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] [NormedAddCommGroup S] [NormedSpace 𝕜 S]
    (L : SummationFilter β) [L.NeBot] (e : β → X) (coe : S → β → 𝕜)
    (hcoe_add : ∀ a b : S, ∀ i, coe (a + b) i = coe a i + coe b i)
    (hcoe_smul : ∀ (c : 𝕜) (a : S) (i : β), coe (c • a) i = c * coe a i)
    (hHasSum : ∀ a : S, ∃ x : X, HasSum (fun i ↦ coe a i • e i) x L)
    (hbound : ∀ a : S, ‖Classical.choose (hHasSum a)‖ ≤ ‖a‖) :
    S →L[𝕜] X :=
  LinearMap.mkContinuous
    { toFun := fun a ↦ Classical.choose (hHasSum a)
      map_add' := fun a b ↦ by
        have ha := Classical.choose_spec (hHasSum a)
        have hb := Classical.choose_spec (hHasSum b)
        have hab := Classical.choose_spec (hHasSum (a + b))
        exact hab.unique (by simpa only [hcoe_add, add_smul] using ha.add hb)
      map_smul' := fun c a ↦ by
        have ha := Classical.choose_spec (hHasSum a)
        have hca := Classical.choose_spec (hHasSum (c • a))
        exact hca.unique (by
          simpa only [hcoe_smul, mul_smul, RingHom.id_apply] using ha.const_smul c) }
    1 (fun a ↦ by
      rw [one_mul]
      exact hbound a)

end PartialSumSpaces

section GeneralBasisHelpers

private lemma generalBasis_ne_zero {𝕜 β X : Type*} [Semiring 𝕜] [Nontrivial 𝕜] [AddCommMonoid X]
    [Module 𝕜 X] [TopologicalSpace X] {L : SummationFilter β} {e : β → X}
    (he : ∀ x : X, ∃! a : β → 𝕜, HasSum (fun i ↦ a i • e i) x L) (i : β) : e i ≠ 0 := by
  classical
  intro h0
  have hzero : HasSum (fun j : β ↦ (0 : 𝕜) • e j) 0 L := by
    simp only [zero_smul]
    exact hasSum_zero
  have hsingle : HasSum (fun j : β ↦ (Pi.single i (1 : 𝕜) : β → 𝕜) j • e j) 0 L := by
    have hterm : ∀ j : β, (Pi.single i (1 : 𝕜) : β → 𝕜) j • e j = 0 := fun j ↦ by
      by_cases hj : j = i <;> simp [hj, h0]
    simp_rw [hterm]
    exact hasSum_zero
  have huniq := congrFun ((he 0).unique hsingle hzero) i
  simp only [Pi.single_eq_same] at huniq
  exact one_ne_zero huniq

private def generalBasisCoordFun {𝕜 β X : Type*} [Semiring 𝕜] [AddCommMonoid X] [Module 𝕜 X]
    [TopologicalSpace X] [ContinuousAdd X] [ContinuousConstSMul 𝕜 X]
    {L : SummationFilter β} {e : β → X}
    (he : ∀ x : X, ∃! a : β → 𝕜, HasSum (fun i ↦ a i • e i) x L) (i : β) : X →ₗ[𝕜] 𝕜 where
  toFun x := Classical.choose (he x).exists i
  map_add' x y := by
    have hxy : HasSum (fun j ↦ (Classical.choose (he x).exists j +
        Classical.choose (he y).exists j) • e j) (x + y) L := by
      simpa only [add_smul] using
        (Classical.choose_spec (he x).exists).add (Classical.choose_spec (he y).exists)
    exact congrFun ((he (x + y)).unique hxy (Classical.choose_spec (he (x + y)).exists)).symm i
  map_smul' c x := by
    have hcx : HasSum (fun j ↦ (c * Classical.choose (he x).exists j) • e j) (c • x) L := by
      simpa only [mul_smul] using (Classical.choose_spec (he x).exists).const_smul c
    simpa [smul_eq_mul] using
      congrFun ((he (c • x)).unique hcx (Classical.choose_spec (he (c • x)).exists)).symm i

private lemma generalBasisCoordFun_apply {𝕜 β X : Type*} [Semiring 𝕜] [AddCommMonoid X] [Module 𝕜 X]
    [TopologicalSpace X] [ContinuousAdd X] [ContinuousConstSMul 𝕜 X]
    {L : SummationFilter β} {e : β → X}
    (he : ∀ x : X, ∃! a : β → 𝕜, HasSum (fun i ↦ a i • e i) x L) (i : β) (x : X) :
    generalBasisCoordFun he i x = Classical.choose (he x).exists i :=
  rfl

private lemma generalBasis_hasSum_coordFun {𝕜 β X : Type*} [Semiring 𝕜] [AddCommMonoid X]
    [Module 𝕜 X] [TopologicalSpace X] [ContinuousAdd X] [ContinuousConstSMul 𝕜 X]
    {L : SummationFilter β} {e : β → X}
    (he : ∀ x : X, ∃! a : β → 𝕜, HasSum (fun i ↦ a i • e i) x L) (x : X) :
    HasSum (fun i ↦ generalBasisCoordFun he i x • e i) x L := by
  simpa only [generalBasisCoordFun_apply] using Classical.choose_spec (he x).exists

private lemma generalBasis_coordFun_eq_of_hasSum {𝕜 β X : Type*} [Semiring 𝕜] [AddCommMonoid X]
    [Module 𝕜 X] [TopologicalSpace X] [ContinuousAdd X] [ContinuousConstSMul 𝕜 X]
    {L : SummationFilter β} {e : β → X}
    (he : ∀ x : X, ∃! a : β → 𝕜, HasSum (fun i ↦ a i • e i) x L) {a : β → 𝕜} {x : X}
    (ha : HasSum (fun i ↦ a i • e i) x L) (i : β) :
    generalBasisCoordFun he i x = a i := by
  rw [generalBasisCoordFun_apply]
  exact congrFun ((he x).unique (Classical.choose_spec (he x).exists) ha) i

private lemma norm_smul_norm_le_of_partialSum_bound {𝕜 X : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] (e : ℕ → X) (f : ℕ → X → 𝕜)
    {K : ℝ} (hproj : ∀ n x, ‖∑ i ∈ Finset.range n, f i x • e i‖ ≤ K * ‖x‖)
    (n : ℕ) (x : X) : ‖f n x‖ * ‖e n‖ ≤ 2 * K * ‖x‖ := by
  have hterm : f n x • e n = (∑ i ∈ Finset.range (n + 1), f i x • e i) -
      ∑ i ∈ Finset.range n, f i x • e i := by
    rw [Finset.sum_range_succ, add_sub_cancel_left]
  rw [← norm_smul, hterm]
  exact (norm_sub_le _ _).trans (by linarith [hproj (n + 1) x, hproj n x])

end GeneralBasisHelpers

/-! ### Part 1: Schauder Bases and Banach's Basis-Constant Theorem -/

section SchauderBasisDef

variable (𝕜 : Type*) {X : Type*} [Semiring 𝕜] [AddCommMonoid X] [Module 𝕜 X] [TopologicalSpace X]

/-- A sequence `e : ℕ → X` is a *Schauder basis* over `𝕜` if every `x : X` has a unique
scalar expansion `x = ∑_{n=0}^∞ a_n e_n` converging along `SummationFilter.conditional ℕ`. -/
@[expose] def IsSchauderBasis (e : ℕ → X) : Prop :=
  ∀ x : X, ∃! a : ℕ → 𝕜, HasSum (fun n ↦ a n • e n) x (SummationFilter.conditional ℕ)

/-- Definitional unfolding of `IsSchauderBasis`. -/
theorem isSchauderBasis_def (e : ℕ → X) :
    IsSchauderBasis 𝕜 e =
      (∀ x : X, ∃! a : ℕ → 𝕜,
        HasSum (fun n ↦ a n • e n) x (SummationFilter.conditional ℕ)) :=
  rfl

/-- Logical characterization of `IsSchauderBasis`. -/
theorem isSchauderBasis_iff (e : ℕ → X) :
    IsSchauderBasis 𝕜 e ↔
      ∀ x : X, ∃! a : ℕ → 𝕜,
        HasSum (fun n ↦ a n • e n) x (SummationFilter.conditional ℕ) :=
  Iff.rfl

end SchauderBasisDef

section SchauderCoord

/-- Every vector in a Schauder basis is nonzero. -/
theorem IsSchauderBasis.ne_zero {𝕜 X : Type*} [Semiring 𝕜] [Nontrivial 𝕜] [AddCommMonoid X]
    [Module 𝕜 X] [TopologicalSpace X] {e : ℕ → X} (he : IsSchauderBasis 𝕜 e) (n : ℕ) :
    e n ≠ 0 :=
  generalBasis_ne_zero he n

/-- The unique linear coordinate functional `X →ₗ[𝕜] 𝕜` associated to a Schauder basis. -/
def IsSchauderBasis.coordFun {𝕜 X : Type*} [Semiring 𝕜] [AddCommMonoid X] [Module 𝕜 X]
    [TopologicalSpace X] [ContinuousAdd X] [ContinuousConstSMul 𝕜 X] {e : ℕ → X}
    (he : IsSchauderBasis 𝕜 e) (n : ℕ) : X →ₗ[𝕜] 𝕜 :=
  generalBasisCoordFun he n

/-- Pointwise evaluation of `IsSchauderBasis.coordFun`. -/
theorem IsSchauderBasis.coordFun_apply {𝕜 X : Type*} [Semiring 𝕜] [AddCommMonoid X]
    [Module 𝕜 X] [TopologicalSpace X] [ContinuousAdd X] [ContinuousConstSMul 𝕜 X] {e : ℕ → X}
    (he : IsSchauderBasis 𝕜 e) (n : ℕ) (x : X) :
    he.coordFun n x = Classical.choose (he x).exists n :=
  generalBasisCoordFun_apply he n x

/-- Conditional series expansion of any vector along `coordFun`. -/
theorem IsSchauderBasis.hasSum_coordFun {𝕜 X : Type*} [Semiring 𝕜] [AddCommMonoid X]
    [Module 𝕜 X] [TopologicalSpace X] [ContinuousAdd X] [ContinuousConstSMul 𝕜 X] {e : ℕ → X}
    (he : IsSchauderBasis 𝕜 e) (x : X) :
    HasSum (fun n ↦ he.coordFun n x • e n) x (SummationFilter.conditional ℕ) :=
  generalBasis_hasSum_coordFun he x

/-- Uniqueness of coordinates in a conditional series expansion. -/
theorem IsSchauderBasis.coordFun_eq_of_hasSum {𝕜 X : Type*} [Semiring 𝕜] [AddCommMonoid X]
    [Module 𝕜 X] [TopologicalSpace X] [ContinuousAdd X] [ContinuousConstSMul 𝕜 X] {e : ℕ → X}
    (he : IsSchauderBasis 𝕜 e) {a : ℕ → 𝕜} {x : X}
    (ha : HasSum (fun n ↦ a n • e n) x (SummationFilter.conditional ℕ)) (n : ℕ) :
    he.coordFun n x = a n :=
  generalBasis_coordFun_eq_of_hasSum he ha n

/-- Biorthogonality of the Schauder coordinate functionals and basis vectors. -/
@[simp]
theorem IsSchauderBasis.coordFun_apply_basis {𝕜 X : Type*} [Semiring 𝕜] [AddCommMonoid X]
    [Module 𝕜 X] [TopologicalSpace X] [ContinuousAdd X] [ContinuousConstSMul 𝕜 X] {e : ℕ → X}
    (he : IsSchauderBasis 𝕜 e) (i j : ℕ) :
    he.coordFun i (e j) = (Pi.single j (1 : 𝕜) : ℕ → 𝕜) i := by
  classical
  have hs : HasSum (fun k ↦ (Pi.single j (1 : 𝕜) : ℕ → 𝕜) k • e k) (e j)
      (SummationFilter.conditional ℕ) := by
    rw [hasSum_of_map_atTop SummationFilter.conditional_filter_eq_map_range]
    refine tendsto_const_nhds.congr' (eventually_atTop.2 ⟨j + 1, fun n hn ↦ ?_⟩)
    dsimp only
    rw [Finset.sum_eq_single j]
    · simp
    · intro k _ hkj
      simp [hkj]
    · intro hj
      exact absurd (Finset.mem_range.2 (by omega)) hj
  exact he.coordFun_eq_of_hasSum hs i

end SchauderCoord

section BanachBasisConstant

/-- Normed space of sequences `a : ℕ → 𝕜` whose series `∑ a_n e_n` converges conditionally in
`X`, equipped with the maximal partial-sum norm `‖a‖ = ⨆ n, ‖∑ i ∈ Finset.range n, a i • e i‖`. -/
structure SchauderCoeffSeq (𝕜 : Type*) {X : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] {e : ℕ → X} (he : ∀ n, e n ≠ 0) where
  /-- Underlying coefficient sequence. -/
  toFun : ℕ → 𝕜
  /-- Conditional convergence in `X`. -/
  hasSum' : ∃ x : X, HasSum (fun n ↦ toFun n • e n) x (SummationFilter.conditional ℕ)

namespace SchauderCoeffSeq

variable {𝕜 X : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]
  {e : ℕ → X} {he : ∀ n, e n ≠ 0}

instance : FunLike (SchauderCoeffSeq 𝕜 he) ℕ 𝕜 where
  coe a := a.toFun
  coe_injective a b h := by
    cases a
    cases b
    congr

/-- Extensionality for `SchauderCoeffSeq`. -/
@[ext]
theorem ext {a b : SchauderCoeffSeq 𝕜 he} (h : ∀ n, a n = b n) : a = b :=
  DFunLike.ext a b h

instance : Zero (SchauderCoeffSeq 𝕜 he) :=
  ⟨⟨fun _ ↦ 0, ⟨0, by simp only [zero_smul]; exact hasSum_zero⟩⟩⟩

instance : Add (SchauderCoeffSeq 𝕜 he) :=
  ⟨fun a b ↦ ⟨fun n ↦ a.toFun n + b.toFun n,
    ⟨Classical.choose a.hasSum' + Classical.choose b.hasSum', by
      simpa only [add_smul] using
        (Classical.choose_spec a.hasSum').add (Classical.choose_spec b.hasSum')⟩⟩⟩

instance : Neg (SchauderCoeffSeq 𝕜 he) :=
  ⟨fun a ↦ ⟨fun n ↦ -a.toFun n, ⟨-Classical.choose a.hasSum', by
    simpa only [neg_smul] using (Classical.choose_spec a.hasSum').neg⟩⟩⟩

instance : Sub (SchauderCoeffSeq 𝕜 he) :=
  ⟨fun a b ↦ ⟨fun n ↦ a.toFun n - b.toFun n,
    ⟨Classical.choose a.hasSum' - Classical.choose b.hasSum', by
      simpa only [sub_smul] using
        (Classical.choose_spec a.hasSum').sub (Classical.choose_spec b.hasSum')⟩⟩⟩

instance : SMul ℕ (SchauderCoeffSeq 𝕜 he) :=
  ⟨fun k a ↦ ⟨fun n ↦ k • a.toFun n, ⟨(k : 𝕜) • Classical.choose a.hasSum', by
    simpa only [nsmul_eq_mul, mul_smul] using
      (Classical.choose_spec a.hasSum').const_smul (k : 𝕜)⟩⟩⟩

instance : SMul ℤ (SchauderCoeffSeq 𝕜 he) :=
  ⟨fun k a ↦ ⟨fun n ↦ k • a.toFun n, ⟨(k : 𝕜) • Classical.choose a.hasSum', by
    simpa only [zsmul_eq_mul, mul_smul] using
      (Classical.choose_spec a.hasSum').const_smul (k : 𝕜)⟩⟩⟩

instance : SMul 𝕜 (SchauderCoeffSeq 𝕜 he) :=
  ⟨fun c a ↦ ⟨fun n ↦ c * a.toFun n, ⟨c • Classical.choose a.hasSum', by
    simpa only [mul_smul] using (Classical.choose_spec a.hasSum').const_smul c⟩⟩⟩

instance : AddCommGroup (SchauderCoeffSeq 𝕜 he) :=
  DFunLike.coe_injective.addCommGroup _ (funext fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ ↦ rfl)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

instance : Module 𝕜 (SchauderCoeffSeq 𝕜 he) :=
  DFunLike.coe_injective.module 𝕜
    ({ toFun := fun a ↦ (a : ℕ → 𝕜)
       map_add' := fun _ _ ↦ rfl
       map_zero' := funext fun _ ↦ rfl } : SchauderCoeffSeq 𝕜 he →+ (ℕ → 𝕜))
    (fun _ _ ↦ rfl)

instance : Norm (SchauderCoeffSeq 𝕜 he) :=
  ⟨fun a ↦ ⨆ n : ℕ, ‖∑ i ∈ Finset.range n, a i • e i‖⟩

/-- Definitional unfolding of the norm on `SchauderCoeffSeq`. -/
theorem norm_def (a : SchauderCoeffSeq 𝕜 he) :
    ‖a‖ = ⨆ n : ℕ, ‖∑ i ∈ Finset.range n, a i • e i‖ :=
  rfl

private lemma bddAbove_partialSum (a : SchauderCoeffSeq 𝕜 he) :
    BddAbove (Set.range fun n : ℕ ↦ ‖∑ i ∈ Finset.range n, a i • e i‖) := by
  obtain ⟨x, hx⟩ := a.hasSum'
  obtain ⟨M, hM⟩ := isBounded_iff_forall_norm_le.1 (Metric.isBounded_range_of_tendsto _
    ((hasSum_of_map_atTop SummationFilter.conditional_filter_eq_map_range).1 hx))
  exact ⟨M, by rintro _ ⟨n, rfl⟩; exact hM _ ⟨n, rfl⟩⟩

/-- Every partial sum is bounded in norm by `‖a‖`. -/
theorem norm_partialSum_le (a : SchauderCoeffSeq 𝕜 he) (n : ℕ) :
    ‖∑ i ∈ Finset.range n, a i • e i‖ ≤ ‖a‖ :=
  le_ciSup (bddAbove_partialSum a) n

/-- `NormedSpace.Core` witness for `SchauderCoeffSeq`. -/
theorem normedSpaceCore (he : ∀ n, e n ≠ 0) : NormedSpace.Core 𝕜 (SchauderCoeffSeq 𝕜 he) :=
  supNormSpaceCore
    { toFun := fun a n ↦ ∑ i ∈ Finset.range n, a i • e i
      map_add' := fun a b ↦ by
        ext n
        exact (Finset.sum_congr rfl fun i _ ↦ add_smul (a i) (b i) (e i)).trans
          Finset.sum_add_distrib
      map_smul' := fun c a ↦ by
        ext n
        exact (Finset.sum_congr rfl fun i _ ↦ mul_smul c (a i) (e i)).trans
          Finset.smul_sum.symm }
    norm_def bddAbove_partialSum fun a b hab ↦ ext fun n ↦ by
      have hdiff : (a - b) n • e n = 0 := by
        have h1 := congrFun hab (n + 1)
        have h2 := congrFun hab n
        dsimp at h1 h2
        have hd : ∑ i ∈ Finset.range (n + 1), (a - b) i • e i -
            ∑ i ∈ Finset.range n, (a - b) i • e i = 0 := by
          rw [sub_eq_add_neg a b]
          have hsub : ∀ i, (a + -b) i = a i - b i := fun i ↦ (sub_eq_add_neg (a i) (b i)).symm
          simp only [hsub, sub_smul, Finset.sum_sub_distrib, h1, h2, sub_self]
        rwa [Finset.sum_range_succ, add_sub_cancel_left] at hd
      exact sub_eq_zero.1 ((smul_eq_zero.1 hdiff).resolve_right (he n))

instance : NormedAddCommGroup (SchauderCoeffSeq 𝕜 he) :=
  NormedAddCommGroup.ofCore (normedSpaceCore he)

instance : NormedSpace 𝕜 (SchauderCoeffSeq 𝕜 he) :=
  NormedSpace.ofCore (normedSpaceCore he)

/-- Pointwise zero on `SchauderCoeffSeq`. -/
@[simp] theorem coe_zero (n : ℕ) : (0 : SchauderCoeffSeq 𝕜 he) n = 0 :=
  rfl

/-- Pointwise addition on `SchauderCoeffSeq`. -/
@[simp] theorem coe_add (a b : SchauderCoeffSeq 𝕜 he) (n : ℕ) : (a + b) n = a n + b n :=
  rfl

/-- Pointwise negation on `SchauderCoeffSeq`. -/
@[simp] theorem coe_neg (a : SchauderCoeffSeq 𝕜 he) (n : ℕ) : (-a) n = -a n :=
  rfl

/-- Pointwise subtraction on `SchauderCoeffSeq`. -/
@[simp] theorem coe_sub (a b : SchauderCoeffSeq 𝕜 he) (n : ℕ) : (a - b) n = a n - b n := by
  rw [sub_eq_add_neg a b]
  exact (sub_eq_add_neg (a n) (b n)).symm

/-- Pointwise scalar multiplication on `SchauderCoeffSeq`. -/
@[simp] theorem coe_smul (c : 𝕜) (a : SchauderCoeffSeq 𝕜 he) (n : ℕ) : (c • a) n = c * a n :=
  rfl

/-- Summation map `SchauderCoeffSeq 𝕜 he →L[𝕜] X`, of operator norm at most `1`. -/
def sumCLM (he : ∀ n, e n ≠ 0) : SchauderCoeffSeq 𝕜 he →L[𝕜] X :=
  partialSumCLM (SummationFilter.conditional ℕ) e (fun a i ↦ a i) coe_add coe_smul
    (fun a ↦ a.hasSum') fun a ↦
      le_of_tendsto ((hasSum_of_map_atTop
        SummationFilter.conditional_filter_eq_map_range).1 (Classical.choose_spec a.hasSum')).norm
        (Eventually.of_forall (norm_partialSum_le a))

/-- `sumCLM` has operator norm at most `1`. -/
theorem norm_sumCLM_le (he : ∀ n, e n ≠ 0) :
    ‖(sumCLM he : SchauderCoeffSeq 𝕜 he →L[𝕜] X)‖ ≤ 1 := by
  rw [sumCLM, partialSumCLM]
  exact LinearMap.mkContinuous_norm_le _ zero_le_one _

/-- `sumCLM` evaluates to the conditional sum of the series. -/
theorem hasSum_sumCLM (a : SchauderCoeffSeq 𝕜 he) :
    HasSum (fun n ↦ a n • e n) (sumCLM he a) (SummationFilter.conditional ℕ) := by
  rw [sumCLM, partialSumCLM]
  exact Classical.choose_spec a.hasSum'

/-- Uniqueness characterization of `sumCLM`. -/
theorem sumCLM_eq_of_hasSum {a : SchauderCoeffSeq 𝕜 he} {x : X}
    (hx : HasSum (fun n ↦ a n • e n) x (SummationFilter.conditional ℕ)) : sumCLM he a = x :=
  (hasSum_sumCLM a).unique hx

/-- Completeness of `SchauderCoeffSeq` under `[CompleteSpace 𝕜]` and `[CompleteSpace X]`. -/
instance [CompleteSpace 𝕜] [CompleteSpace X] : CompleteSpace (SchauderCoeffSeq 𝕜 he) :=
  completeSpace_of_partialSum Finset.range (SummationFilter.conditional ℕ)
    SummationFilter.conditional_filter_eq_map_range e he (fun a i ↦ a i)
    coe_sub norm_def bddAbove_partialSum (sumCLM he) hasSum_sumCLM
    (fun i ↦ ⟨i + 1, i, fun a ↦ by rw [Finset.sum_range_succ, add_sub_cancel_left]⟩)
    (fun a x hx ↦ ⟨⟨a, ⟨x, hx⟩⟩, fun _ ↦ rfl⟩)

end SchauderCoeffSeq

variable {𝕜 X : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]

/-- Bounded Inverse equivalence `SchauderCoeffSeq 𝕜 he.ne_zero ≃L[𝕜] X`. -/
def IsSchauderBasis.coeffEquiv [CompleteSpace 𝕜] [CompleteSpace X] {e : ℕ → X}
    (he : IsSchauderBasis 𝕜 e) : SchauderCoeffSeq 𝕜 he.ne_zero ≃L[𝕜] X :=
  ContinuousLinearEquiv.ofBijective (SchauderCoeffSeq.sumCLM he.ne_zero)
    (LinearMap.ker_eq_bot.2 fun a b hab ↦ by
      have ha := SchauderCoeffSeq.hasSum_sumCLM a
      have hb := SchauderCoeffSeq.hasSum_sumCLM b
      change SchauderCoeffSeq.sumCLM he.ne_zero a = SchauderCoeffSeq.sumCLM he.ne_zero b at hab
      rw [hab] at ha
      exact SchauderCoeffSeq.ext (congrFun ((he _).unique ha hb)))
    (LinearMap.range_eq_top.2 fun x ↦
      ⟨⟨fun n ↦ he.coordFun n x, ⟨x, he.hasSum_coordFun x⟩⟩,
        SchauderCoeffSeq.sumCLM_eq_of_hasSum (he.hasSum_coordFun x)⟩)

/-- Forward evaluation of `IsSchauderBasis.coeffEquiv`. -/
theorem IsSchauderBasis.coeffEquiv_apply [CompleteSpace 𝕜] [CompleteSpace X] {e : ℕ → X}
    (he : IsSchauderBasis 𝕜 e) (a : SchauderCoeffSeq 𝕜 he.ne_zero) :
    he.coeffEquiv a = SchauderCoeffSeq.sumCLM he.ne_zero a := by
  rw [coeffEquiv]
  rfl

/-- Inverse of `coeffEquiv` recovers the Schauder coordinates. -/
@[simp]
theorem IsSchauderBasis.coeffEquiv_symm_apply [CompleteSpace 𝕜] [CompleteSpace X] {e : ℕ → X}
    (he : IsSchauderBasis 𝕜 e) (x : X) (n : ℕ) : (he.coeffEquiv.symm x) n = he.coordFun n x := by
  have hsum : HasSum (fun k ↦ he.coeffEquiv.symm x k • e k) x (SummationFilter.conditional ℕ) := by
    have h := SchauderCoeffSeq.hasSum_sumCLM (he.coeffEquiv.symm x)
    have h2 := he.coeffEquiv.apply_symm_apply x
    rw [coeffEquiv_apply] at h2
    rwa [h2] at h
  exact (he.coordFun_eq_of_hasSum hsum n).symm

private lemma norm_partialSum_coordFun_le [CompleteSpace 𝕜] [CompleteSpace X] {e : ℕ → X}
    (he : IsSchauderBasis 𝕜 e) (m : ℕ) (x : X) :
    ‖∑ i ∈ Finset.range m, he.coordFun i x • e i‖ ≤
      ‖(he.coeffEquiv.symm : X →L[𝕜] SchauderCoeffSeq 𝕜 he.ne_zero)‖ * ‖x‖ := by
  have h1 : ‖∑ i ∈ Finset.range m, he.coeffEquiv.symm x i • e i‖ ≤ ‖he.coeffEquiv.symm x‖ :=
    SchauderCoeffSeq.norm_partialSum_le _ m
  simp_rw [he.coeffEquiv_symm_apply] at h1
  exact h1.trans ((he.coeffEquiv.symm : X →L[𝕜] SchauderCoeffSeq 𝕜 he.ne_zero).le_opNorm x)

/-- Biorthogonal coordinate continuity: `IsSchauderBasis.coordCLM (n : ℕ) : StrongDual 𝕜 X`. -/
def IsSchauderBasis.coordCLM [CompleteSpace 𝕜] [CompleteSpace X] {e : ℕ → X}
    (he : IsSchauderBasis 𝕜 e) (n : ℕ) : StrongDual 𝕜 X :=
  let K := ‖(he.coeffEquiv.symm : X →L[𝕜] SchauderCoeffSeq 𝕜 he.ne_zero)‖
  (he.coordFun n).mkContinuous (2 * K / ‖e n‖) fun x ↦ by
    have hmul := norm_smul_norm_le_of_partialSum_bound e (fun i y ↦ he.coordFun i y)
      (norm_partialSum_coordFun_le he) n x
    have he_pos : 0 < ‖e n‖ := norm_pos_iff.2 (he.ne_zero n)
    rw [div_mul_eq_mul_div, le_div_iff₀ he_pos]
    linarith

/-- Pointwise evaluation of `IsSchauderBasis.coordCLM`. -/
@[simp]
theorem IsSchauderBasis.coordCLM_apply [CompleteSpace 𝕜] [CompleteSpace X] {e : ℕ → X}
    (he : IsSchauderBasis 𝕜 e) (n : ℕ) (x : X) : he.coordCLM n x = he.coordFun n x := by
  rw [coordCLM]
  rfl

/-- Explicit partial-sum projection bound in terms of the basis constant `‖coeffEquiv.symm‖`. -/
theorem IsSchauderBasis.norm_partialSum_coordCLM_le [CompleteSpace 𝕜] [CompleteSpace X]
    {e : ℕ → X} (he : IsSchauderBasis 𝕜 e) (m : ℕ) (x : X) :
    ‖∑ i ∈ Finset.range m, he.coordCLM i x • e i‖ ≤
      ‖(he.coeffEquiv.symm : X →L[𝕜] SchauderCoeffSeq 𝕜 he.ne_zero)‖ * ‖x‖ := by
  simpa only [coordCLM_apply] using norm_partialSum_coordFun_le he m x

/-- Biorthogonality of `coordCLM` and the basis vectors. -/
theorem IsSchauderBasis.coordCLM_apply_basis [CompleteSpace 𝕜] [CompleteSpace X] {e : ℕ → X}
    (he : IsSchauderBasis 𝕜 e) (i j : ℕ) :
    he.coordCLM i (e j) = (Pi.single j (1 : 𝕜) : ℕ → 𝕜) i := by
  rw [coordCLM_apply, coordFun_apply_basis]

/-- Biorthogonal product bound `‖f_n‖ * ‖e_n‖ ≤ 2K` from projection bound `K`. -/
theorem IsSchauderBasis.norm_coordCLM_mul_norm_le_of_proj_bound [CompleteSpace 𝕜] [CompleteSpace X]
    {e : ℕ → X} (he : IsSchauderBasis 𝕜 e) {K : ℝ} (hK : 0 ≤ K)
    (hproj : ∀ n x, ‖∑ i ∈ Finset.range n, he.coordCLM i x • e i‖ ≤ K * ‖x‖) (n : ℕ) :
    ‖he.coordCLM n‖ * ‖e n‖ ≤ 2 * K := by
  have he_pos : 0 < ‖e n‖ := norm_pos_iff.2 (he.ne_zero n)
  have hop : ‖he.coordCLM n‖ ≤ 2 * K / ‖e n‖ := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x ↦ ?_
    have hmul := norm_smul_norm_le_of_partialSum_bound e (fun i y ↦ he.coordCLM i y) hproj n x
    rw [div_mul_eq_mul_div, le_div_iff₀ he_pos]
    linarith
  exact (mul_le_mul_of_nonneg_right hop (norm_nonneg _)).trans_eq (div_mul_cancel₀ _ he_pos.ne')

/-- Biorthogonal product bound in terms of the basis constant. -/
theorem IsSchauderBasis.norm_coordCLM_mul_norm_le [CompleteSpace 𝕜] [CompleteSpace X] {e : ℕ → X}
    (he : IsSchauderBasis 𝕜 e) (n : ℕ) :
    ‖he.coordCLM n‖ * ‖e n‖ ≤
      2 * ‖(he.coeffEquiv.symm : X →L[𝕜] SchauderCoeffSeq 𝕜 he.ne_zero)‖ :=
  he.norm_coordCLM_mul_norm_le_of_proj_bound (norm_nonneg _)
    (fun m x ↦ by simpa only [coordCLM_apply] using norm_partialSum_coordFun_le he m x) n

/-- Upgrade `IsSchauderBasis` on a Banach space over a complete field to `SchauderBasis 𝕜 X`. -/
def IsSchauderBasis.toSchauderBasis [CompleteSpace 𝕜] [CompleteSpace X] {e : ℕ → X}
    (he : IsSchauderBasis 𝕜 e) : SchauderBasis 𝕜 X where
  basis := e
  coord := he.coordCLM
  ortho i j := by
    rw [he.coordCLM_apply_basis]
    by_cases hij : i = j
    · subst hij
      simp
    · simp [hij]
  expansion x := by simpa only [coordCLM_apply] using he.hasSum_coordFun x

/-- Underlying sequence of `toSchauderBasis`. -/
@[simp] theorem IsSchauderBasis.coe_toSchauderBasis [CompleteSpace 𝕜] [CompleteSpace X]
    {e : ℕ → X} (he : IsSchauderBasis 𝕜 e) : ⇑he.toSchauderBasis = e := by
  rw [toSchauderBasis]

/-- Coordinate functionals of `toSchauderBasis`. -/
@[simp] theorem IsSchauderBasis.toSchauderBasis_coord [CompleteSpace 𝕜] [CompleteSpace X]
    {e : ℕ → X} (he : IsSchauderBasis 𝕜 e) : he.toSchauderBasis.coord = he.coordCLM := by
  rw [toSchauderBasis]

/-- Every Mathlib `SchauderBasis 𝕜 X` satisfies `IsSchauderBasis 𝕜 b`. -/
theorem SchauderBasis.isSchauderBasis (b : SchauderBasis 𝕜 X) : IsSchauderBasis 𝕜 b := fun x ↦
  ⟨fun n ↦ b.coord n x, b.expansion x, fun _ ha ↦
    funext fun n ↦ (b.coord_eq_of_hasSum ha n).symm⟩

/-- **Banach's Basis-Constant Theorem**: uniform projection bound for `SchauderBasis`. -/
theorem schauderBasis_uniformProjectionBound [CompleteSpace X] (b : SchauderBasis 𝕜 X) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ n : ℕ, ‖b.proj n‖ ≤ K := by
  obtain ⟨K, hK⟩ := b.exists_norm_proj_le
  exact ⟨K, by simpa [SchauderBasis.proj_zero] using hK 0, hK⟩

/-- **Banach's Basis-Constant Theorem for `IsSchauderBasis`** from `coeffEquiv`. -/
theorem isSchauderBasis_uniformProjectionBound [CompleteSpace 𝕜] [CompleteSpace X] {e : ℕ → X}
    (he : IsSchauderBasis 𝕜 e) :
    ∃ K : ℝ, 0 ≤ K ∧
      (∀ n x, ‖∑ i ∈ Finset.range n, he.coordCLM i x • e i‖ ≤ K * ‖x‖) ∧
      (∀ n, ‖he.coordCLM n‖ * ‖e n‖ ≤ 2 * K) :=
  ⟨‖(he.coeffEquiv.symm : X →L[𝕜] SchauderCoeffSeq 𝕜 he.ne_zero)‖, norm_nonneg _,
    fun m x ↦ by
      simpa only [IsSchauderBasis.coordCLM_apply] using norm_partialSum_coordFun_le he m x,
    he.norm_coordCLM_mul_norm_le⟩

/-- **Monotone renorming of a Schauder basis**, bridging `TauCeti`'s
`SchauderBasis.monotoneRenormEquiv` and `SchauderBasis.monotoneBasis`. -/
theorem schauderBasis_monotoneRenorm [CompleteSpace X] (b : SchauderBasis 𝕜 X) :
    (∀ x : X, ‖b.monotoneRenormEquiv x‖ = ⨆ n, ‖b.proj n x‖) ∧
    (∀ x : X, ‖x‖ ≤ ‖b.monotoneRenormEquiv x‖ ∧
      ‖b.monotoneRenormEquiv x‖ ≤ b.nnNormProjBound * ‖x‖) ∧
    (∀ n : ℕ, ‖b.monotoneBasis.proj n‖ ≤ 1) ∧
    b.monotoneBasis.nnNormProjBound = 1 ∧
    (∀ x : b.MonotoneRenorm, Monotone fun n ↦ ‖b.monotoneBasis.proj n x‖) := by
  -- Step 1: Gather norm, equivalence, contraction, and monotonicity properties from TauCeti.
  refine ⟨b.norm_monotoneRenormEquiv,
    fun x ↦ ⟨b.norm_le_norm_monotoneRenormEquiv x, b.norm_monotoneRenormEquiv_le x⟩,
    b.norm_monotoneBasis_proj_le, ?_, b.monotone_norm_monotoneBasis_proj⟩
  -- Step 2: Establish the exact basis constant `1` via `P_1(b_0) = b_0 ≠ 0`.
  have hle : b.monotoneBasis.nnNormProjBound ≤ 1 := ciSup_le fun n ↦ by
    rw [← NNReal.coe_le_coe, coe_nnNorm, NNReal.coe_one]
    exact b.norm_monotoneBasis_proj_le n
  have hge : 1 ≤ b.monotoneBasis.nnNormProjBound := by
    have hb0 : b.monotoneBasis 0 ≠ 0 := (SchauderBasis.isSchauderBasis b.monotoneBasis).ne_zero 0
    have h1 : (1 : ℝ) ≤ ‖b.monotoneBasis.proj 1‖ := by
      have hfix : b.monotoneBasis.proj 1 (b.monotoneBasis 0) = b.monotoneBasis 0 := by
        rw [b.monotoneBasis.proj_apply_basis_mem]
        simp
      have hbound := (b.monotoneBasis.proj 1).le_opNorm (b.monotoneBasis 0)
      rw [hfix] at hbound
      exact le_of_mul_le_mul_right (by simpa using hbound) (norm_pos_iff.2 hb0)
    exact_mod_cast h1.trans (b.monotoneBasis.norm_proj_le_nnNormProjBound 1)
  exact le_antisymm hle hge

end BanachBasisConstant

/-! ### Part 2: Unconditional Bases, Signed Multipliers, and Unconditional Renorming -/

section UnconditionalBasisDef

/-- A family `e : β → X` is an *unconditional basis* over `𝕜` if every `x : X` has a unique
unconditionally convergent expansion `x = ∑' i, a i • e i`. -/
@[expose] def IsUnconditionalBasis (𝕜 : Type*) {β X : Type*} [Semiring 𝕜] [AddCommMonoid X]
    [Module 𝕜 X] [TopologicalSpace X] (e : β → X) : Prop :=
  ∀ x : X, ∃! a : β → 𝕜, HasSum (fun i ↦ a i • e i) x

/-- Definitional unfolding of `IsUnconditionalBasis`. -/
theorem isUnconditionalBasis_def (𝕜 : Type*) {β X : Type*} [Semiring 𝕜] [AddCommMonoid X]
    [Module 𝕜 X] [TopologicalSpace X] (e : β → X) :
    IsUnconditionalBasis 𝕜 e = (∀ x : X, ∃! a : β → 𝕜, HasSum (fun i ↦ a i • e i) x) :=
  rfl

/-- Logical characterization of `IsUnconditionalBasis`. -/
theorem isUnconditionalBasis_iff (𝕜 : Type*) {β X : Type*} [Semiring 𝕜] [AddCommMonoid X]
    [Module 𝕜 X] [TopologicalSpace X] (e : β → X) :
    IsUnconditionalBasis 𝕜 e ↔ ∀ x : X, ∃! a : β → 𝕜, HasSum (fun i ↦ a i • e i) x :=
  Iff.rfl

/-- Every vector in an unconditional basis is nonzero. -/
theorem IsUnconditionalBasis.ne_zero {𝕜 β X : Type*} [Semiring 𝕜] [Nontrivial 𝕜]
    [AddCommMonoid X] [Module 𝕜 X] [TopologicalSpace X] {e : β → X}
    (he : IsUnconditionalBasis 𝕜 e) (i : β) : e i ≠ 0 :=
  generalBasis_ne_zero he i

/-- Linear coordinate functional associated to an unconditional basis. -/
def IsUnconditionalBasis.coordFun {𝕜 β X : Type*} [Semiring 𝕜] [AddCommMonoid X] [Module 𝕜 X]
    [TopologicalSpace X] [ContinuousAdd X] [ContinuousConstSMul 𝕜 X] {e : β → X}
    (he : IsUnconditionalBasis 𝕜 e) (i : β) : X →ₗ[𝕜] 𝕜 :=
  generalBasisCoordFun he i

/-- Pointwise evaluation of `IsUnconditionalBasis.coordFun`. -/
theorem IsUnconditionalBasis.coordFun_apply {𝕜 β X : Type*} [Semiring 𝕜] [AddCommMonoid X]
    [Module 𝕜 X] [TopologicalSpace X] [ContinuousAdd X] [ContinuousConstSMul 𝕜 X] {e : β → X}
    (he : IsUnconditionalBasis 𝕜 e) (i : β) (x : X) :
    he.coordFun i x = Classical.choose (he x).exists i :=
  generalBasisCoordFun_apply he i x

/-- Unconditional series expansion along `coordFun`. -/
theorem IsUnconditionalBasis.hasSum_coordFun {𝕜 β X : Type*} [Semiring 𝕜] [AddCommMonoid X]
    [Module 𝕜 X] [TopologicalSpace X] [ContinuousAdd X] [ContinuousConstSMul 𝕜 X] {e : β → X}
    (he : IsUnconditionalBasis 𝕜 e) (x : X) :
    HasSum (fun i ↦ he.coordFun i x • e i) x :=
  generalBasis_hasSum_coordFun he x

/-- Uniqueness of coordinates in an unconditional expansion. -/
theorem IsUnconditionalBasis.coordFun_eq_of_hasSum {𝕜 β X : Type*} [Semiring 𝕜] [AddCommMonoid X]
    [Module 𝕜 X] [TopologicalSpace X] [ContinuousAdd X] [ContinuousConstSMul 𝕜 X] {e : β → X}
    (he : IsUnconditionalBasis 𝕜 e) {a : β → 𝕜} {x : X}
    (ha : HasSum (fun i ↦ a i • e i) x) (i : β) : he.coordFun i x = a i :=
  generalBasis_coordFun_eq_of_hasSum he ha i

/-- Biorthogonality of `IsUnconditionalBasis.coordFun`. -/
@[simp]
theorem IsUnconditionalBasis.coordFun_apply_basis {𝕜 β X : Type*} [Semiring 𝕜] [AddCommMonoid X]
    [Module 𝕜 X] [TopologicalSpace X] [ContinuousAdd X] [ContinuousConstSMul 𝕜 X]
    [DecidableEq β] {e : β → X} (he : IsUnconditionalBasis 𝕜 e) (i j : β) :
    he.coordFun i (e j) = if i = j then 1 else 0 := by
  have hs : HasSum (fun k : β ↦ (if k = j then (1 : 𝕜) else 0) • e k) (e j) := by
    have hfun : (fun k : β ↦ (if k = j then (1 : 𝕜) else 0) • e k) =
        fun k ↦ if k = j then e j else 0 := by
      ext k
      by_cases hk : k = j <;> simp [hk]
    rw [hfun]
    exact hasSum_ite_eq j (e j)
  exact he.coordFun_eq_of_hasSum hs i

end UnconditionalBasisDef

section UncondCoeffSpace

private structure UncondCoeffSeq (𝕜 : Type*) {β X : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] {e : β → X} (he : ∀ i, e i ≠ 0) where
  toFun : β → 𝕜
  hasSum' : ∃ x : X, HasSum (fun i ↦ toFun i • e i) x

namespace UncondCoeffSeq

variable {𝕜 β X : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]
  {e : β → X} {he : ∀ i, e i ≠ 0}

private instance : FunLike (UncondCoeffSeq 𝕜 he) β 𝕜 where
  coe a := a.toFun
  coe_injective a b h := by
    cases a
    cases b
    congr

private lemma ext {a b : UncondCoeffSeq 𝕜 he} (h : ∀ i, a i = b i) : a = b :=
  DFunLike.ext a b h

private lemma hasSum_smul' (c : 𝕜) (a : UncondCoeffSeq 𝕜 he) :
    ∃ x : X, HasSum (fun i ↦ (c * a.toFun i) • e i) x :=
  ⟨c • Classical.choose a.hasSum', by
    simpa only [mul_smul] using (Classical.choose_spec a.hasSum').const_smul c⟩

private instance : Zero (UncondCoeffSeq 𝕜 he) :=
  ⟨⟨fun _ ↦ 0, ⟨0, by simp only [zero_smul]; exact hasSum_zero⟩⟩⟩

private instance : Add (UncondCoeffSeq 𝕜 he) :=
  ⟨fun a b ↦ ⟨fun i ↦ a.toFun i + b.toFun i,
    ⟨Classical.choose a.hasSum' + Classical.choose b.hasSum', by
      simpa only [add_smul] using
        (Classical.choose_spec a.hasSum').add (Classical.choose_spec b.hasSum')⟩⟩⟩

private instance : Neg (UncondCoeffSeq 𝕜 he) :=
  ⟨fun a ↦ ⟨fun i ↦ -a.toFun i, ⟨-Classical.choose a.hasSum', by
    simpa only [neg_smul] using (Classical.choose_spec a.hasSum').neg⟩⟩⟩

private instance : Sub (UncondCoeffSeq 𝕜 he) :=
  ⟨fun a b ↦ ⟨fun i ↦ a.toFun i - b.toFun i,
    ⟨Classical.choose a.hasSum' - Classical.choose b.hasSum', by
      simpa only [sub_smul] using
        (Classical.choose_spec a.hasSum').sub (Classical.choose_spec b.hasSum')⟩⟩⟩

private instance : SMul ℕ (UncondCoeffSeq 𝕜 he) :=
  ⟨fun k a ↦ ⟨fun i ↦ k • a.toFun i, by simpa only [nsmul_eq_mul] using hasSum_smul' (k : 𝕜) a⟩⟩

private instance : SMul ℤ (UncondCoeffSeq 𝕜 he) :=
  ⟨fun k a ↦ ⟨fun i ↦ k • a.toFun i, by simpa only [zsmul_eq_mul] using hasSum_smul' (k : 𝕜) a⟩⟩

private instance : SMul 𝕜 (UncondCoeffSeq 𝕜 he) :=
  ⟨fun c a ↦ ⟨fun i ↦ c * a.toFun i, hasSum_smul' c a⟩⟩

private instance : AddCommGroup (UncondCoeffSeq 𝕜 he) :=
  DFunLike.coe_injective.addCommGroup _ (funext fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ ↦ rfl)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

private instance : Module 𝕜 (UncondCoeffSeq 𝕜 he) :=
  DFunLike.coe_injective.module 𝕜
    ({ toFun := fun a ↦ (a : β → 𝕜)
       map_add' := fun _ _ ↦ rfl
       map_zero' := funext fun _ ↦ rfl } : UncondCoeffSeq 𝕜 he →+ (β → 𝕜))
    (fun _ _ ↦ rfl)

private instance : Norm (UncondCoeffSeq 𝕜 he) :=
  ⟨fun a ↦ ⨆ A : Finset β, ‖∑ i ∈ A, a i • e i‖⟩

private lemma norm_def (a : UncondCoeffSeq 𝕜 he) :
    ‖a‖ = ⨆ A : Finset β, ‖∑ i ∈ A, a i • e i‖ :=
  rfl

private lemma bddAbove_partialSum (a : UncondCoeffSeq 𝕜 he) :
    BddAbove (Set.range fun A : Finset β ↦ ‖∑ i ∈ A, a i • e i‖) := by
  classical
  -- Step 1: Choose `A₀` beyond which disjoint finite tails have norm at most `1`.
  obtain ⟨x, hx⟩ := a.hasSum'
  have hx' : Tendsto (fun B : Finset β ↦ ∑ i ∈ B, a i • e i) atTop (𝓝 x) := by
    rw [← HasSum, ← SummationFilter.unconditional_filter]
    exact hx
  obtain ⟨A₀, hA₀⟩ := eventually_atTop.1 (Metric.tendsto_nhds.1 hx' (1 / 2) (by norm_num))
  have hvan : ∀ B : Finset β, Disjoint B A₀ → ‖∑ i ∈ B, a i • e i‖ ≤ 1 := fun B hB ↦ by
    have h1 := (hA₀ (A₀ ∪ B) Finset.subset_union_left).le
    have h2 := (hA₀ A₀ Finset.Subset.rfl).le
    have hsum : ∑ i ∈ B, a i • e i =
        (∑ i ∈ A₀ ∪ B, a i • e i - x) - (∑ i ∈ A₀, a i • e i - x) := by
      rw [Finset.sum_union hB.symm]
      abel
    rw [dist_eq_norm] at h1 h2
    rw [hsum]
    exact (norm_sub_le _ _).trans (by linarith)
  -- Step 2: Split any `A` into `A ∩ A₀` (bounded over `A₀.powerset`) and `A \ A₀`.
  refine ⟨(A₀.powerset.image fun B ↦ ‖∑ i ∈ B, a i • e i‖).sup'
    ((Finset.powerset_nonempty A₀).image _) id + 1, ?_⟩
  rintro _ ⟨A, rfl⟩
  have hsplit : ∑ i ∈ A, a i • e i = (∑ i ∈ A ∩ A₀, a i • e i) + ∑ i ∈ A \ A₀, a i • e i := by
    rw [← Finset.sum_union (Finset.disjoint_sdiff_inter A A₀).symm,
      Finset.union_comm, Finset.sdiff_union_inter]
  have hhead : ‖∑ i ∈ A ∩ A₀, a i • e i‖ ≤
      (A₀.powerset.image fun B ↦ ‖∑ i ∈ B, a i • e i‖).sup'
        ((Finset.powerset_nonempty A₀).image _) id :=
    Finset.le_sup' id (Finset.mem_image_of_mem (fun B ↦ ‖∑ i ∈ B, a i • e i‖)
      (Finset.mem_powerset.2 Finset.inter_subset_right))
  dsimp only
  rw [hsplit]
  exact (norm_add_le _ _).trans (add_le_add hhead (hvan (A \ A₀) Finset.sdiff_disjoint))

private lemma norm_partialSum_le (a : UncondCoeffSeq 𝕜 he) (A : Finset β) :
    ‖∑ i ∈ A, a i • e i‖ ≤ ‖a‖ :=
  le_ciSup (bddAbove_partialSum a) A

private lemma normedSpaceCore (he : ∀ i, e i ≠ 0) : NormedSpace.Core 𝕜 (UncondCoeffSeq 𝕜 he) :=
  supNormSpaceCore
    { toFun := fun a A ↦ ∑ i ∈ A, a i • e i
      map_add' := fun a b ↦ by
        ext A
        exact (Finset.sum_congr rfl fun i _ ↦ add_smul _ _ _).trans Finset.sum_add_distrib
      map_smul' := fun c a ↦ by
        ext A
        exact (Finset.sum_congr rfl fun i _ ↦ mul_smul _ _ _).trans Finset.smul_sum.symm }
    norm_def bddAbove_partialSum fun a b hab ↦ ext fun i ↦ by
      have hdiff : (a - b) i • e i = 0 := by
        have h1 : a i • e i = b i • e i := by simpa using congrFun hab {i}
        rw [sub_eq_add_neg a b]
        have hsub : (a + -b) i = a i - b i := (sub_eq_add_neg (a i) (b i)).symm
        rw [hsub, sub_smul, h1, sub_self]
      exact sub_eq_zero.1 ((smul_eq_zero.1 hdiff).resolve_right (he i))

private instance : NormedAddCommGroup (UncondCoeffSeq 𝕜 he) :=
  NormedAddCommGroup.ofCore (normedSpaceCore he)

private instance : NormedSpace 𝕜 (UncondCoeffSeq 𝕜 he) :=
  NormedSpace.ofCore (normedSpaceCore he)

private lemma coe_add (a b : UncondCoeffSeq 𝕜 he) (i : β) : (a + b) i = a i + b i :=
  rfl

private lemma coe_sub (a b : UncondCoeffSeq 𝕜 he) (i : β) : (a - b) i = a i - b i := by
  rw [sub_eq_add_neg a b]
  exact (sub_eq_add_neg (a i) (b i)).symm

private lemma coe_smul (c : 𝕜) (a : UncondCoeffSeq 𝕜 he) (i : β) : (c • a) i = c * a i :=
  rfl

private def sumCLM (he : ∀ n, e n ≠ 0) : UncondCoeffSeq 𝕜 he →L[𝕜] X :=
  partialSumCLM (SummationFilter.unconditional β) e (fun a i ↦ a i) coe_add coe_smul
    (fun a ↦ a.hasSum') fun a ↦
      le_of_tendsto (Classical.choose_spec a.hasSum').norm
        (Eventually.of_forall (norm_partialSum_le a))

private lemma hasSum_sumCLM (a : UncondCoeffSeq 𝕜 he) :
    HasSum (fun i ↦ a i • e i) (sumCLM he a) := by
  rw [sumCLM, partialSumCLM]
  exact Classical.choose_spec a.hasSum'

private instance [CompleteSpace 𝕜] [CompleteSpace X] : CompleteSpace (UncondCoeffSeq 𝕜 he) :=
  completeSpace_of_partialSum id (SummationFilter.unconditional β)
    (by rw [SummationFilter.unconditional_filter, Filter.map_id]) e he (fun a i ↦ a i)
    coe_sub norm_def bddAbove_partialSum (sumCLM he) hasSum_sumCLM
    (fun i ↦ ⟨{i}, ∅, fun a ↦ by simp⟩) (fun a x hx ↦ ⟨⟨a, ⟨x, hx⟩⟩, fun _ ↦ rfl⟩)

end UncondCoeffSeq

variable {𝕜 β X : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]

private def uncondCoeffEquiv [CompleteSpace 𝕜] [CompleteSpace X] {e : β → X}
    (he : IsUnconditionalBasis 𝕜 e) : UncondCoeffSeq 𝕜 he.ne_zero ≃L[𝕜] X :=
  ContinuousLinearEquiv.ofBijective (UncondCoeffSeq.sumCLM he.ne_zero)
    (LinearMap.ker_eq_bot.2 fun a b hab ↦ by
      have ha := UncondCoeffSeq.hasSum_sumCLM a
      have hb := UncondCoeffSeq.hasSum_sumCLM b
      change UncondCoeffSeq.sumCLM he.ne_zero a = UncondCoeffSeq.sumCLM he.ne_zero b at hab
      rw [hab] at ha
      exact UncondCoeffSeq.ext (congrFun ((he _).unique ha hb)))
    (LinearMap.range_eq_top.2 fun x ↦
      ⟨⟨fun i ↦ he.coordFun i x, ⟨x, he.hasSum_coordFun x⟩⟩,
        (UncondCoeffSeq.hasSum_sumCLM _).unique (he.hasSum_coordFun x)⟩)

private lemma uncondCoeffEquiv_symm_apply [CompleteSpace 𝕜] [CompleteSpace X] {e : β → X}
    (he : IsUnconditionalBasis 𝕜 e) (x : X) (i : β) :
    (uncondCoeffEquiv he).symm x i = he.coordFun i x := by
  have hsum : HasSum (fun j ↦ (uncondCoeffEquiv he).symm x j • e j) x := by
    have h := UncondCoeffSeq.hasSum_sumCLM ((uncondCoeffEquiv he).symm x)
    have h2 : UncondCoeffSeq.sumCLM he.ne_zero ((uncondCoeffEquiv he).symm x) = x := by
      simp [uncondCoeffEquiv]
    rwa [h2] at h
  exact (he.coordFun_eq_of_hasSum hsum i).symm

/-- Upgrade `IsUnconditionalBasis` on a Banach space over a complete field to
`UnconditionalSchauderBasis β 𝕜 X`. -/
def IsUnconditionalBasis.toUnconditionalSchauderBasis [CompleteSpace 𝕜] [CompleteSpace X]
    {e : β → X} (he : IsUnconditionalBasis 𝕜 e) : UnconditionalSchauderBasis β 𝕜 X where
  basis := e
  coord i :=
    let K := ‖((uncondCoeffEquiv he).symm : X →L[𝕜] UncondCoeffSeq 𝕜 he.ne_zero)‖
    (he.coordFun i).mkContinuous (K / ‖e i‖) fun x ↦ by
      have h1 : ‖he.coordFun i x • e i‖ ≤ K * ‖x‖ := by
        have h0 := UncondCoeffSeq.norm_partialSum_le ((uncondCoeffEquiv he).symm x) {i}
        simp only [Finset.sum_singleton, uncondCoeffEquiv_symm_apply] at h0
        exact h0.trans (((uncondCoeffEquiv he).symm :
          X →L[𝕜] UncondCoeffSeq 𝕜 he.ne_zero).le_opNorm x)
      have he_pos : 0 < ‖e i‖ := norm_pos_iff.2 (he.ne_zero i)
      rw [norm_smul] at h1
      rw [div_mul_eq_mul_div, le_div_iff₀ he_pos]
      exact h1
  ortho i j := by
    classical
    simp only [LinearMap.mkContinuous_apply, he.coordFun_apply_basis]
    by_cases hij : i = j <;> simp [hij]
  expansion x := by simpa only [LinearMap.mkContinuous_apply] using he.hasSum_coordFun x

/-- Every `UnconditionalSchauderBasis` satisfies `IsUnconditionalBasis`. -/
theorem UnconditionalSchauderBasis.isUnconditionalBasis
    (b : UnconditionalSchauderBasis β 𝕜 X) : IsUnconditionalBasis 𝕜 b := fun x ↦
  ⟨fun i ↦ b.coord i x, b.expansion x, fun _ ha ↦
    funext fun i ↦ (b.coord_eq_of_hasSum ha i).symm⟩

end UncondCoeffSpace

section SignedMultiplierAndRenorm

private lemma isUnconditionalBasis_general_iff {β 𝕜 X : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] {L : SummationFilter β}
    (b : GeneralSchauderBasis β 𝕜 X L) :
    IsUnconditionalBasis 𝕜 b ↔ ∀ x : X, HasSum (fun i ↦ b.coord i x • b i) x :=
  ⟨fun hb x ↦ by
    obtain ⟨a, ha, _⟩ := hb x
    have hcoeff : ∀ i, a i = b.coord i x := fun i ↦ (b.coord_eq_of_hasSum ha i).symm
    simpa only [hcoeff] using ha,
  fun h x ↦ ⟨fun i ↦ b.coord i x, h x, fun _ ha ↦
    funext fun i ↦ (b.coord_eq_of_hasSum ha i).symm⟩⟩

/-- **Signed multiplier characterization of unconditional bases** (bridging
`TauCeti.Analysis.Normed.Module.Bases.Unconditional`). -/
theorem isUnconditionalBasis_iff_signedMultiplierBound {β 𝕜 X : Type*} [RCLike 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] [CompleteSpace X] {L : SummationFilter β}
    [L.NeBot] (b : GeneralSchauderBasis β 𝕜 X L) :
    IsUnconditionalBasis 𝕜 b ↔
      ∃ C : ℝ, ∀ (A : Finset β) (ε : β → ℝ), (∀ i, ε i = 1 ∨ ε i = -1) →
        ∀ x, ‖∑ i ∈ A, (ε i : 𝕜) • b.coord i x • b i‖ ≤ C * ‖x‖ :=
  (isUnconditionalBasis_general_iff b).trans b.forall_hasSum_iff_exists_signed_multiplier_le

/-- Projection-bound characterization of unconditional bases. -/
theorem isUnconditionalBasis_iff_projBound {β 𝕜 X : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] [CompleteSpace X] {L : SummationFilter β}
    [L.NeBot] (b : GeneralSchauderBasis β 𝕜 X L) :
    IsUnconditionalBasis 𝕜 b ↔ ∃ C : ℝ, ∀ A : Finset β, ‖b.proj A‖ ≤ C :=
  (isUnconditionalBasis_general_iff b).trans b.forall_hasSum_iff_exists_forall_norm_proj_le

/-- Wrapper type carrying the unconditional monotone norm `‖x‖_u = ⨆ A : Finset β, ‖b.proj A x‖`. -/
structure UnconditionalMonotoneRenorm {β 𝕜 X : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] (b : UnconditionalSchauderBasis β 𝕜 X) where
  /-- Underlying vector in `X`. -/
  toVec : X

namespace UnconditionalMonotoneRenorm

variable {β 𝕜 X : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]
  {b : UnconditionalSchauderBasis β 𝕜 X}

/-- Extensionality for `UnconditionalMonotoneRenorm`. -/
@[ext] theorem ext {x y : UnconditionalMonotoneRenorm b} (h : x.toVec = y.toVec) : x = y := by
  cases x
  cases y
  congr

instance : Zero (UnconditionalMonotoneRenorm b) := ⟨⟨0⟩⟩

instance : Add (UnconditionalMonotoneRenorm b) := ⟨fun x y ↦ ⟨x.toVec + y.toVec⟩⟩

instance : Neg (UnconditionalMonotoneRenorm b) := ⟨fun x ↦ ⟨-x.toVec⟩⟩

instance : Sub (UnconditionalMonotoneRenorm b) := ⟨fun x y ↦ ⟨x.toVec - y.toVec⟩⟩

instance : SMul ℕ (UnconditionalMonotoneRenorm b) := ⟨fun n x ↦ ⟨n • x.toVec⟩⟩

instance : SMul ℤ (UnconditionalMonotoneRenorm b) := ⟨fun n x ↦ ⟨n • x.toVec⟩⟩

instance : SMul 𝕜 (UnconditionalMonotoneRenorm b) := ⟨fun c x ↦ ⟨c • x.toVec⟩⟩

instance : AddCommGroup (UnconditionalMonotoneRenorm b) :=
  Function.Injective.addCommGroup (toVec : UnconditionalMonotoneRenorm b → X)
    (fun _ _ h ↦ ext h) rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

instance : Module 𝕜 (UnconditionalMonotoneRenorm b) :=
  Function.Injective.module 𝕜
    ({ toFun := fun x ↦ x.toVec
       map_add' := fun _ _ ↦ rfl
       map_zero' := rfl } :
      UnconditionalMonotoneRenorm b →+ X)
    (fun _ _ h ↦ ext h) (fun _ _ ↦ rfl)

/-- Zero on `UnconditionalMonotoneRenorm` acts on `toVec`. -/
@[simp] theorem toVec_zero : (0 : UnconditionalMonotoneRenorm b).toVec = 0 :=
  rfl

/-- Addition on `UnconditionalMonotoneRenorm` acts on `toVec`. -/
@[simp] theorem toVec_add (x y : UnconditionalMonotoneRenorm b) :
    (x + y).toVec = x.toVec + y.toVec :=
  rfl

/-- Negation on `UnconditionalMonotoneRenorm` acts on `toVec`. -/
@[simp] theorem toVec_neg (x : UnconditionalMonotoneRenorm b) :
    (-x).toVec = -x.toVec :=
  rfl

/-- Subtraction on `UnconditionalMonotoneRenorm` acts on `toVec`. -/
@[simp] theorem toVec_sub (x y : UnconditionalMonotoneRenorm b) :
    (x - y).toVec = x.toVec - y.toVec :=
  rfl

/-- Scalar multiplication on `UnconditionalMonotoneRenorm` acts on `toVec`. -/
@[simp] theorem toVec_smul (c : 𝕜) (x : UnconditionalMonotoneRenorm b) :
    (c • x).toVec = c • x.toVec :=
  rfl

instance : Norm (UnconditionalMonotoneRenorm b) :=
  ⟨fun x ↦ ⨆ A : Finset β, ‖b.proj A x.toVec‖⟩

/-- Definitional unfolding of the unconditional monotone norm. -/
theorem norm_def (x : UnconditionalMonotoneRenorm b) :
    ‖x‖ = ⨆ A : Finset β, ‖b.proj A x.toVec‖ :=
  rfl

variable [CompleteSpace X]

/-- Finite coordinate projections of `x` are norm-bounded. -/
theorem bddAbove_proj (x : X) : BddAbove (Set.range fun A : Finset β ↦ ‖b.proj A x‖) :=
  ⟨b.nnNormProjBound * ‖x‖, by
    rintro _ ⟨A, rfl⟩
    exact ((b.proj A).le_opNorm x).trans
      (mul_le_mul_of_nonneg_right (b.norm_proj_le_nnNormProjBound A) (norm_nonneg x))⟩

/-- Original norm is bounded by the unconditional monotone norm. -/
theorem norm_toVec_le (x : UnconditionalMonotoneRenorm b) : ‖x.toVec‖ ≤ ‖x‖ :=
  le_of_tendsto (b.tendsto_proj x.toVec).norm
    (Eventually.of_forall fun A ↦ le_ciSup (bddAbove_proj x.toVec) A)

/-- `NormedSpace.Core` witness for `UnconditionalMonotoneRenorm`. -/
theorem normedSpaceCore (b : UnconditionalSchauderBasis β 𝕜 X) :
    NormedSpace.Core 𝕜 (UnconditionalMonotoneRenorm b) :=
  supNormSpaceCore
    { toFun := fun x A ↦ b.proj A x.toVec
      map_add' := fun x y ↦ by
        ext A
        exact (b.proj A).map_add x.toVec y.toVec
      map_smul' := fun c x ↦ by
        ext A
        exact (b.proj A).map_smul c x.toVec }
    norm_def (fun x ↦ bddAbove_proj x.toVec) fun x y hxy ↦ ext <|
      tendsto_nhds_unique (b.tendsto_proj x.toVec)
        ((b.tendsto_proj y.toVec).congr fun A ↦ (congrFun hxy A).symm)

instance : NormedAddCommGroup (UnconditionalMonotoneRenorm b) :=
  NormedAddCommGroup.ofCore (normedSpaceCore b)

instance : NormedSpace 𝕜 (UnconditionalMonotoneRenorm b) :=
  NormedSpace.ofCore (normedSpaceCore b)

/-- Continuous linear equivalence to `UnconditionalMonotoneRenorm`. -/
def equiv (b : UnconditionalSchauderBasis β 𝕜 X) : X ≃L[𝕜] UnconditionalMonotoneRenorm b :=
  ({ toFun := fun x ↦ ⟨x⟩
     invFun := fun x ↦ x.toVec
     left_inv := fun _ ↦ rfl
     right_inv := fun ⟨_⟩ ↦ rfl
     map_add' := fun _ _ ↦ rfl
     map_smul' := fun _ _ ↦ rfl }
       : X ≃ₗ[𝕜] UnconditionalMonotoneRenorm b).toContinuousLinearEquivOfBounds
    b.nnNormProjBound 1
    (fun x ↦ by
      rw [norm_def]
      exact ciSup_le fun A ↦ ((b.proj A).le_opNorm x).trans
        (mul_le_mul_of_nonneg_right (b.norm_proj_le_nnNormProjBound A) (norm_nonneg x)))
    (fun x ↦ by simpa [one_mul] using norm_toVec_le x)

/-- Completeness of `UnconditionalMonotoneRenorm`. -/
instance : CompleteSpace (UnconditionalMonotoneRenorm b) := by
  let e : X ≃ᵤ UnconditionalMonotoneRenorm b :=
    { (equiv b).toEquiv with
      uniformContinuous_toFun := (equiv b).toContinuousLinearMap.uniformContinuous
      uniformContinuous_invFun := (equiv b).symm.toContinuousLinearMap.uniformContinuous }
  exact e.completeSpace_iff.mp inferInstance

/-- Underlying vector of `equiv b x`. -/
@[simp] theorem toVec_equiv (b : UnconditionalSchauderBasis β 𝕜 X) (x : X) :
    (equiv b x).toVec = x := by
  rw [equiv]
  rfl

/-- Inverse of `equiv` extracts the underlying vector. -/
@[simp] theorem equiv_symm_apply (b : UnconditionalSchauderBasis β 𝕜 X)
    (x : UnconditionalMonotoneRenorm b) :
    (equiv b).symm x = x.toVec := by
  rw [equiv]
  rfl

/-- Applying `equiv` to `x.toVec` recovers `x`. -/
@[simp] theorem equiv_toVec (b : UnconditionalSchauderBasis β 𝕜 X)
    (x : UnconditionalMonotoneRenorm b) :
    equiv b x.toVec = x := by
  rw [equiv]
  rfl

/-- Norm formula for `equiv b x`. -/
theorem norm_equiv_apply (b : UnconditionalSchauderBasis β 𝕜 X) (x : X) :
    ‖equiv b x‖ = ⨆ A : Finset β, ‖b.proj A x‖ := by
  rw [equiv]
  rfl

/-- Transported unconditional basis on `UnconditionalMonotoneRenorm`. -/
def basis (b : UnconditionalSchauderBasis β 𝕜 X) :
    UnconditionalSchauderBasis β 𝕜 (UnconditionalMonotoneRenorm b) :=
  b.map (equiv b)

/-- Basis vectors of `UnconditionalMonotoneRenorm.basis`. -/
@[simp] theorem basis_apply (b : UnconditionalSchauderBasis β 𝕜 X) (i : β) :
    basis b i = equiv b (b i) :=
  b.map_apply (equiv b) i

/-- Coordinate functionals of `UnconditionalMonotoneRenorm.basis`. -/
@[simp] theorem basis_coord_apply (b : UnconditionalSchauderBasis β 𝕜 X) (i : β)
    (x : UnconditionalMonotoneRenorm b) :
    (basis b).coord i x = b.coord i x.toVec :=
  b.map_coord_apply (equiv b) i x

/-- Finite coordinate projections of `UnconditionalMonotoneRenorm.basis`. -/
theorem basis_proj_apply (b : UnconditionalSchauderBasis β 𝕜 X) (A : Finset β)
    (x : UnconditionalMonotoneRenorm b) :
    (basis b).proj A x = equiv b (b.proj A x.toVec) :=
  b.map_proj_apply (equiv b) A x

/-- Every finite coordinate projection is contractive on `UnconditionalMonotoneRenorm`. -/
theorem norm_basis_proj_apply_le (b : UnconditionalSchauderBasis β 𝕜 X) (A : Finset β)
    (x : UnconditionalMonotoneRenorm b) :
    ‖(basis b).proj A x‖ ≤ ‖x‖ := by
  classical
  rw [basis_proj_apply, norm_equiv_apply, norm_def]
  refine ciSup_le fun B ↦ ?_
  rw [b.proj_comp]
  exact le_ciSup (bddAbove_proj x.toVec) (B ∩ A)

/-- Operator norm of every finite coordinate projection of `basis b` is at most `1`. -/
theorem norm_basis_proj_le (b : UnconditionalSchauderBasis β 𝕜 X) (A : Finset β) :
    ‖(basis b).proj A‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ by
    simpa only [one_mul] using norm_basis_proj_apply_le b A x

end UnconditionalMonotoneRenorm

/-- **Unconditional monotone renorming**: the equivalent norm `‖x‖_u = ⨆ A, ‖b.proj A x‖`
makes every finite coordinate projection contractive (`‖b_u.proj A‖ ≤ 1`). -/
theorem unconditionalBasis_monotoneRenorm {β 𝕜 X : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] [CompleteSpace X]
    (b : UnconditionalSchauderBasis β 𝕜 X) :
    (∀ x : X, ‖UnconditionalMonotoneRenorm.equiv b x‖ = ⨆ A : Finset β, ‖b.proj A x‖) ∧
    (∀ x : X, ‖x‖ ≤ ‖UnconditionalMonotoneRenorm.equiv b x‖ ∧
      ‖UnconditionalMonotoneRenorm.equiv b x‖ ≤ b.nnNormProjBound * ‖x‖) ∧
    (∀ A : Finset β, ‖(UnconditionalMonotoneRenorm.basis b).proj A‖ ≤ 1) :=
  ⟨UnconditionalMonotoneRenorm.norm_equiv_apply b,
    fun x ↦ ⟨UnconditionalMonotoneRenorm.norm_toVec_le _,
      by
        rw [UnconditionalMonotoneRenorm.norm_equiv_apply]
        exact ciSup_le fun B ↦ ((b.proj B).le_opNorm x).trans
          (mul_le_mul_of_nonneg_right (b.norm_proj_le_nnNormProjBound B) (norm_nonneg x))⟩,
    UnconditionalMonotoneRenorm.norm_basis_proj_le b⟩

end SignedMultiplierAndRenorm

section BasisExamples

private theorem lpTwo_schauderBasis_witness (𝕜 : Type*) [RCLike 𝕜] :
    Nontrivial (lp (fun _ : ℕ ↦ 𝕜) 2) ∧
    (∃ b : SchauderBasis 𝕜 (lp (fun _ : ℕ ↦ 𝕜) 2), IsSchauderBasis 𝕜 b) ∧
    (∃ b : UnconditionalSchauderBasis ℕ 𝕜 (lp (fun _ : ℕ ↦ 𝕜) 2), IsUnconditionalBasis 𝕜 b) := by
  have hne : lp.single (E := fun _ : ℕ ↦ 𝕜) 2 0 1 ≠ 0 := fun h ↦ by
    have hn := congrArg norm h
    rw [lp.norm_single (by norm_num : (0 : ℝ≥0∞) < 2), norm_one, norm_zero] at hn
    norm_num at hn
  let hb : HilbertBasis ℕ 𝕜 (lp (fun _ : ℕ ↦ 𝕜) 2) :=
    HilbertBasis.ofRepr (LinearIsometryEquiv.refl 𝕜 _)
  let ub := lp.unconditionalBasis (ι := ℕ) (𝕜 := 𝕜) (p := 2) ENNReal.ofNat_ne_top
  exact ⟨⟨⟨lp.single 2 0 1, 0, hne⟩⟩, ⟨hb.toSchauderBasis, SchauderBasis.isSchauderBasis _⟩,
    ⟨ub, UnconditionalSchauderBasis.isUnconditionalBasis _⟩⟩

private theorem zeroAtInfty_unconditionalBasis_witness (𝕜 : Type*) [NontriviallyNormedField 𝕜] :
    Nontrivial (ZeroAtInftyContinuousMap ℕ 𝕜) ∧
    (∃ b : UnconditionalSchauderBasis ℕ 𝕜 (ZeroAtInftyContinuousMap ℕ 𝕜),
      IsUnconditionalBasis 𝕜 b) ∧
    (∃ b : SchauderBasis 𝕜 (ZeroAtInftyContinuousMap ℕ 𝕜), IsSchauderBasis 𝕜 b) := by
  have hne : ZeroAtInftyContinuousMap.single (0 : ℕ) (1 : 𝕜) ≠ 0 := fun h ↦ by
    have hn := congrArg norm h
    rw [ZeroAtInftyContinuousMap.norm_single, norm_one, norm_zero] at hn
    norm_num at hn
  let ub : UnconditionalSchauderBasis ℕ 𝕜 (ZeroAtInftyContinuousMap ℕ 𝕜) :=
    ZeroAtInftyContinuousMap.unconditionalBasis
  exact ⟨⟨⟨ZeroAtInftyContinuousMap.single 0 1, 0, hne⟩⟩,
    ⟨ub, UnconditionalSchauderBasis.isUnconditionalBasis ub⟩,
    ⟨ub.toSchauderBasis, SchauderBasis.isSchauderBasis ub.toSchauderBasis⟩⟩

end BasisExamples

end PaperLib.Analysis.SequenceSpace
