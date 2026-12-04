/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.LectureErgodicTransformations.Mixing
public import PaperLib.Dynamics.HyperbolicMarkovCoding.AxiomADiffeo
public import PaperLib.Dynamics.HyperbolicMarkovCoding.MarkovExistence
public import Mathlib.MeasureTheory.Measure.Support

import Mathlib.Analysis.Convex.Cone.Extension
import Mathlib.Dynamics.Ergodic.Conservative
import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed
import Mathlib.MeasureTheory.Measure.RegularityCompacts
import Mathlib.Order.Filter.Ultrafilter.Defs

/-!
# Spectral Decomposition, Invariant-Measure Lifting, and Primitive Markov Components

Standard Lean axioms ergodic and symbolic-dynamics bridge for compact topological Anosov
homeomorphisms with
dense periodic points (in particular, Smale Axiom A diffeomorphisms restricted to their
nonwandering sets):

1. **Poincaré Recurrence and Nonwandering Support**: every finite $f$-invariant Borel measure
   on a second-countable topological space satisfies `μ.support ⊆ nonwanderingSet f` and
   `μ (nonwanderingSet f)ᶜ = 0`.
2. **Invariant-Measure Lifting**: every $T$-invariant Borel probability measure on a compact metric
   space lifts along a continuous surjective semiconjugacy `π : Y → X` from a compact metric
   homeomorphism `(Y, S)` via Riesz positive linear extension, Cesàro ultrafilter limits, and
   Riesz–Markov–Kakutani representation.
3. **Complete Reducibility & Primitivity of Mixing Markov Components**: for any compact topological
   Anosov homeomorphism `f` with dense periodic points and any finite Markov partition `R`, the
   transition relation `T = markovTransitionRel f R` is completely reducible (every walk has a
   return walk). Given a strongly mixing $f$-invariant probability measure `μ`, the Smale basic
   sets and Frobenius cyclic slices are pairwise disjoint and clopen, so strong mixing isolates a
   single primitive Markov component `Ω` of full `μ`-measure with a finite-to-one continuous
   surjective primitive SFT coding `(Fin m, T, π, νHat)`.

## Main declarations

- `Dynamics.support_subset_nonwanderingSet_of_measurePreserving`,
  `Dynamics.measure_compl_nonwanderingSet_eq_zero`,
  `Dynamics.image_support_eq_of_measurePreserving`.
- `Dynamics.exists_lift_measure_of_continuous_surjective_semiconj`.
- `Dynamics.exists_primitive_markovCoding_of_isTopologicalAnosov_isStronglyMixing`.
-/

@[expose] public section

open BoundedContinuousFunction CompactlySupportedContinuousMap Filter Function MeasureTheory Metric
  Set Topology
open scoped BoundedContinuousFunction CompactlySupported ENNReal NNReal Topology

namespace Dynamics

/-! ### 1. Poincaré Recurrence and Nonwandering Support -/

section NonwanderingSupport

variable {X : Type*} [TopologicalSpace X] [SecondCountableTopology X]
  [MeasurableSpace X] [OpensMeasurableSpace X]

omit [SecondCountableTopology X] in
/-- Any point in the support of a finite `f`-invariant Borel measure is nonwandering
(Poincaré recurrence). -/
lemma isNonwanderingPt_of_mem_support {f : X → X} {μ : Measure X} [IsFiniteMeasure μ]
    (hf : MeasurePreserving f μ μ) {x : X} (hx : x ∈ μ.support) :
    IsNonwanderingPt f x := by
  rw [isNonwanderingPt_iff_isOpen]
  intro U hUo hxU
  have hpos : μ U ≠ 0 := ((Measure.mem_support_iff_forall x).mp hx U (hUo.mem_nhds hxU)).ne'
  obtain ⟨y, hyU, n, hn, hfny⟩ :=
    hf.conservative.exists_mem_iterate_mem hUo.measurableSet.nullMeasurableSet hpos
  exact ⟨n, Nat.pos_of_ne_zero hn, ⟨y, hyU, hfny⟩⟩

omit [SecondCountableTopology X] in
/-- For any finite `f`-invariant Borel measure `μ`, `μ.support ⊆ nonwanderingSet f`. -/
theorem support_subset_nonwanderingSet_of_measurePreserving {f : X → X} {μ : Measure X}
    [IsFiniteMeasure μ] (hf : MeasurePreserving f μ μ) :
    μ.support ⊆ nonwanderingSet f :=
  fun _ hx ↦ isNonwanderingPt_of_mem_support hf hx

/-- For any finite `f`-invariant Borel measure `μ` on a second-countable space,
`μ (nonwanderingSet f)ᶜ = 0`. -/
theorem measure_compl_nonwanderingSet_eq_zero {f : X → X} {μ : Measure X}
    [IsFiniteMeasure μ] (hf : MeasurePreserving f μ μ) :
    μ (nonwanderingSet f)ᶜ = 0 :=
  measure_mono_null (Set.compl_subset_compl.mpr
    (support_subset_nonwanderingSet_of_measurePreserving hf)) Measure.measure_compl_support

omit [SecondCountableTopology X] in
/-- For a homeomorphism `f : X ≃ₜ X` preserving `μ`, `f '' μ.support = μ.support`. -/
theorem image_support_eq_of_measurePreserving {f : X ≃ₜ X} {μ : Measure X}
    (hf : MeasurePreserving ⇑f μ μ) : ⇑f '' μ.support = μ.support := by
  have hmem : ∀ x : X, x ∈ μ.support ↔ f x ∈ μ.support := fun x ↦ by
    simp only [Measure.mem_support_iff_forall]
    constructor
    · intro hx U hU
      obtain ⟨V, hVU, hVo, hxV⟩ := mem_nhds_iff.mp (f.continuous.continuousAt.preimage_mem_nhds hU)
      have hpos : 0 < μ V := hx V (hVo.mem_nhds hxV)
      have hOpen : IsOpen (f '' V) := f.isOpenMap V hVo
      have heq : μ (f '' V) = μ V := by
        rw [← hf.measure_preimage hOpen.measurableSet.nullMeasurableSet,
          Set.preimage_image_eq V f.injective]
      exact lt_of_lt_of_le (heq.symm ▸ hpos) (measure_mono (Set.image_subset_iff.mpr hVU))
    · intro hfx U hU
      obtain ⟨V, hVU, hVo, hxV⟩ := mem_nhds_iff.mp hU
      have hOpen : IsOpen (f '' V) := f.isOpenMap V hVo
      have hpos : 0 < μ (f '' V) := hfx (f '' V) (hOpen.mem_nhds ⟨x, hxV, rfl⟩)
      have heq : μ (f '' V) = μ V := by
        rw [← hf.measure_preimage hOpen.measurableSet.nullMeasurableSet,
          Set.preimage_image_eq V f.injective]
      exact lt_of_lt_of_le (heq ▸ hpos) (measure_mono hVU)
  ext y; constructor
  · rintro ⟨x, hx, rfl⟩; exact (hmem x).mp hx
  · intro hy; exact ⟨f.symm y, (hmem (f.symm y)).mpr (by simpa using hy), f.apply_symm_apply y⟩

end NonwanderingSupport

/-! ### 2. Invariant-Measure Lifting for Continuous Surjective Semiconjugacies -/

section MeasureLiftingDiscrete

variable {Y X : Type*} [MetricSpace Y] [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y]
  [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]

omit [MetricSpace Y] [CompactSpace Y] [BorelSpace Y] [MetricSpace X] [CompactSpace X]
  [BorelSpace X] in
private lemma isCompact_Icc_ultrafilter_lim {a b : ℝ} {u : ℕ → ℝ} (hu : ∀ N, u N ∈ Set.Icc a b)
    (𝒰 : Ultrafilter ℕ) : ∃ l : ℝ, Tendsto u (𝒰 : Filter ℕ) (𝓝 l) := by
  have hle : ((𝒰.map u : Ultrafilter ℝ) : Filter ℝ) ≤ 𝓟 (Set.Icc a b) :=
    Filter.le_principal_iff.mpr (Filter.mem_map.mpr (Filter.Eventually.of_forall hu))
  obtain ⟨l, -, hl⟩ := isCompact_Icc.ultrafilter_le_nhds (𝒰.map u) hle
  exact ⟨l, hl⟩

/-- **Invariant-Measure Lifting (under standard Lean axioms)**: given continuous self-maps `S : Y →
  Y`, `T : X → X` on
compact metric spaces and a continuous surjection `π : Y → X` with `π ∘ S = T ∘ π`, every
`T`-invariant Borel probability measure `μ` on `X` lifts to an `S`-invariant Borel probability
measure `ν` on `Y` with `ν.map π = μ`. -/
theorem exists_lift_measure_of_continuous_surjective_semiconj
    {S : Y → Y} (hS : Continuous S) {T : X → X} (hT : Continuous T)
    {π : Y → X} (hπ_cont : Continuous π) (hπ_surj : Function.Surjective π)
    (hconj : Function.Semiconj π S T)
    {μ : Measure X} [IsProbabilityMeasure μ] (hμ : MeasurePreserving T μ μ) :
    ∃ ν : Measure Y, IsProbabilityMeasure ν ∧ MeasurePreserving S ν ν ∧ Measure.map π ν = μ := by
  classical
  let pullMap : C(X, ℝ) →ₗ[ℝ] C(Y, ℝ) :=
    { toFun := fun φ ↦ φ.comp ⟨π, hπ_cont⟩
      map_add' := fun _ _ ↦ by ext y; rfl
      map_smul' := fun _ _ ↦ by ext y; rfl }
  have hpull_inj : Function.Injective pullMap := fun φ₁ φ₂ h ↦ by
    ext x; obtain ⟨y, rfl⟩ := hπ_surj x; exact DFunLike.congr_fun h y
  let coneY : PointedCone ℝ C(Y, ℝ) :=
    { carrier := {f : C(Y, ℝ) | ∀ y, 0 ≤ f y}
      zero_mem' := fun _ ↦ le_rfl
      smul_mem' := fun hc _ hf y ↦ mul_nonneg hc.2 (hf y)
      add_mem' := fun hf hg y ↦ add_nonneg (hf y) (hg y) }
  let W : Submodule ℝ C(Y, ℝ) := LinearMap.range pullMap
  have hchoose : ∀ f : W, ∃ φ : C(X, ℝ), pullMap φ = f.1 := fun f ↦ f.2
  let invPull : W → C(X, ℝ) := fun f ↦ (hchoose f).choose
  have hinvPull_spec : ∀ f : W, pullMap (invPull f) = f.1 := fun f ↦ (hchoose f).choose_spec
  have hinvPull_apply : ∀ (φ : C(X, ℝ)), invPull ⟨pullMap φ, ⟨φ, rfl⟩⟩ = φ := fun φ ↦
    hpull_inj (hinvPull_spec ⟨pullMap φ, ⟨φ, rfl⟩⟩)
  let L_W : W →ₗ[ℝ] ℝ :=
    { toFun := fun f ↦ ∫ x, invPull f x ∂μ
      map_add' := fun f₁ f₂ ↦ by
        have hadd : invPull (f₁ + f₂) = invPull f₁ + invPull f₂ := hpull_inj <| by
          rw [hinvPull_spec, map_add, hinvPull_spec, hinvPull_spec]; rfl
        rw [hadd]
        exact integral_add
          ((invPull f₁).continuous.integrable_of_hasCompactSupport
            (HasCompactSupport.of_compactSpace _))
          ((invPull f₂).continuous.integrable_of_hasCompactSupport
            (HasCompactSupport.of_compactSpace _))
      map_smul' := fun c f ↦ by
        have hsmul : invPull (c • f) = c • invPull f := hpull_inj <| by
          rw [hinvPull_spec, map_smul, hinvPull_spec]; rfl
        rw [hsmul, RingHom.id_apply, smul_eq_mul]
        exact integral_smul c (invPull f) }
  have hLW_nonneg : ∀ f : W, (f : C(Y, ℝ)) ∈ coneY → 0 ≤ L_W f := fun f hf ↦ by
    refine integral_nonneg fun x ↦ ?_
    obtain ⟨y, rfl⟩ := hπ_surj x
    have h1 : (invPull f) (π y) = f.1 y := DFunLike.congr_fun (hinvPull_spec f) y
    rw [h1]; exact hf y
  have hW_cofinal : ∀ g : C(Y, ℝ), ∃ f : W, (f : C(Y, ℝ)) + g ∈ coneY := fun g ↦ by
    let C : ℝ := ‖BoundedContinuousFunction.mkOfCompact g‖
    refine ⟨⟨pullMap (ContinuousMap.const X C), ⟨ContinuousMap.const X C, rfl⟩⟩, fun y ↦ ?_⟩
    have hnorm : |g y| ≤ C := by
      simpa [C] using BoundedContinuousFunction.norm_coe_le_norm
        (BoundedContinuousFunction.mkOfCompact g) y
    change C + g y ≥ 0
    linarith [neg_abs_le (g y)]
  obtain ⟨L₀, hL₀_ext, hL₀_nonneg⟩ := riesz_extension coneY ⟨W, L_W⟩ hLW_nonneg hW_cofinal
  have hL₀_pull : ∀ φ : C(X, ℝ), L₀ (pullMap φ) = ∫ x, φ x ∂μ := fun φ ↦ by
    have h1 := hL₀_ext ⟨pullMap φ, ⟨φ, rfl⟩⟩
    simpa [L_W, hinvPull_apply] using h1
  have hL₀_const : ∀ c : ℝ, L₀ (ContinuousMap.const Y c) = c := fun c ↦ by
    have heq : ContinuousMap.const Y c = pullMap (ContinuousMap.const X c) := by ext y; rfl
    rw [heq, hL₀_pull]; simp [probReal_univ]
  have hL₀_abs_le : ∀ (f : C(Y, ℝ)) (C : ℝ), (∀ y, |f y| ≤ C) → |L₀ f| ≤ C := fun f C hC ↦ by
    have h1 : 0 ≤ L₀ (ContinuousMap.const Y C - f) := hL₀_nonneg _ fun y ↦ by
      change 0 ≤ C - f y; linarith [(abs_le.mp (hC y)).2]
    have h2 : 0 ≤ L₀ (ContinuousMap.const Y C + f) := hL₀_nonneg _ fun y ↦ by
      change 0 ≤ C + f y; linarith [(abs_le.mp (hC y)).1]
    rw [map_sub, hL₀_const C] at h1
    rw [map_add, hL₀_const C] at h2
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  let U : C(Y, ℝ) →ₗ[ℝ] C(Y, ℝ) :=
    { toFun := fun f ↦ f.comp ⟨S, hS⟩
      map_add' := fun _ _ ↦ by ext y; rfl
      map_smul' := fun _ _ ↦ by ext y; rfl }
  let Lseq : ℕ → C(Y, ℝ) →ₗ[ℝ] ℝ := fun N ↦
    (((N + 1 : ℕ) : ℝ)⁻¹) • ∑ k ∈ Finset.range (N + 1), L₀.comp (U ^ k)
  have hU_pow_apply : ∀ (k : ℕ) (f : C(Y, ℝ)) (y : Y), ((U ^ k) f) y = f (S^[k] y) := fun k ↦ by
    induction k with
    | zero => intro f y; rfl
    | succ k ih =>
      intro f y
      rw [pow_succ, mul_apply_eq_comp, ih, Function.iterate_succ_apply']
      rfl
  have hLseq_apply : ∀ (N : ℕ) (f : C(Y, ℝ)),
      Lseq N f = (((N + 1 : ℕ) : ℝ)⁻¹) * ∑ k ∈ Finset.range (N + 1), L₀ ((U ^ k) f) := fun N f ↦ by
    simp [Lseq, LinearMap.sum_apply]
  have hLseq_abs_le : ∀ (N : ℕ) (f : C(Y, ℝ)),
      |Lseq N f| ≤ ‖BoundedContinuousFunction.mkOfCompact f‖ := fun N f ↦ by
    set C := ‖BoundedContinuousFunction.mkOfCompact f‖
    have hNpos : (0 : ℝ) < ((N + 1 : ℕ) : ℝ) := by positivity
    rw [hLseq_apply, abs_mul, abs_of_pos (inv_pos.mpr hNpos)]
    have hsum : |∑ k ∈ Finset.range (N + 1), L₀ ((U ^ k) f)| ≤ ((N + 1 : ℕ) : ℝ) * C :=
      (Finset.abs_sum_le_sum_abs _ _).trans <|
        (Finset.sum_le_sum fun k _ ↦ hL₀_abs_le ((U ^ k) f) C fun y ↦ by
          rw [hU_pow_apply]
          simpa [C] using BoundedContinuousFunction.norm_coe_le_norm
            (BoundedContinuousFunction.mkOfCompact f) (S^[k] y)).trans_eq (by simp)
    calc (((N + 1 : ℕ) : ℝ)⁻¹) * |∑ k ∈ Finset.range (N + 1), L₀ ((U ^ k) f)|
        ≤ (((N + 1 : ℕ) : ℝ)⁻¹) * (((N + 1 : ℕ) : ℝ) * C) :=
          mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hNpos.le)
      _ = C := inv_mul_cancel_left₀ hNpos.ne' C
  let 𝒰 : Ultrafilter ℕ := Ultrafilter.of (atTop : Filter ℕ)
  have h𝒰_le : (𝒰 : Filter ℕ) ≤ atTop := Ultrafilter.of_le atTop
  have hL_exists : ∀ f : C(Y, ℝ), ∃ l : ℝ, Tendsto (fun N ↦ Lseq N f) (𝒰 : Filter ℕ) (𝓝 l) := by
    intro f
    exact isCompact_Icc_ultrafilter_lim (fun N ↦ abs_le.mp (hLseq_abs_le N f)) 𝒰
  let Lfun : C(Y, ℝ) → ℝ := fun f ↦ (hL_exists f).choose
  have hL_tendsto : ∀ f : C(Y, ℝ), Tendsto (fun N ↦ Lseq N f) (𝒰 : Filter ℕ) (𝓝 (Lfun f)) :=
    fun f ↦ (hL_exists f).choose_spec
  let L : C(Y, ℝ) →ₗ[ℝ] ℝ :=
    { toFun := Lfun
      map_add' := fun f₁ f₂ ↦ by
        have h1 := (hL_tendsto f₁).add (hL_tendsto f₂)
        have h2 : (fun N ↦ Lseq N (f₁ + f₂)) = fun N ↦ Lseq N f₁ + Lseq N f₂ :=
          funext fun N ↦ (Lseq N).map_add f₁ f₂
        exact tendsto_nhds_unique (h2 ▸ hL_tendsto (f₁ + f₂)) h1
      map_smul' := fun c f ↦ by
        have h1 := (hL_tendsto f).const_mul c
        have h2 : (fun N ↦ Lseq N (c • f)) = fun N ↦ c * Lseq N f :=
          funext fun N ↦ by simp [smul_eq_mul]
        exact tendsto_nhds_unique (h2 ▸ hL_tendsto (c • f)) h1 }
  have hL_nonneg : ∀ f : C(Y, ℝ), (∀ y, 0 ≤ f y) → 0 ≤ L f := fun f hf ↦ by
    refine ge_of_tendsto (hL_tendsto f) (Filter.Eventually.of_forall fun N ↦ ?_)
    rw [hLseq_apply]
    refine mul_nonneg (by positivity) (Finset.sum_nonneg fun k _ ↦ hL₀_nonneg ((U ^ k) f) ?_)
    intro y; rw [hU_pow_apply]; exact hf _
  have hL_pull : ∀ φ : C(X, ℝ), L (pullMap φ) = ∫ x, φ x ∂μ := fun φ ↦ by
    have hconst : ∀ N : ℕ, Lseq N (pullMap φ) = ∫ x, φ x ∂μ := fun N ↦ by
      rw [hLseq_apply]
      have hterm : ∀ k : ℕ, L₀ ((U ^ k) (pullMap φ)) = ∫ x, φ x ∂μ := fun k ↦ by
        have hcomp : (U ^ k) (pullMap φ) = pullMap (φ.comp ⟨T^[k], hT.iterate k⟩) := by
          ext y; rw [hU_pow_apply]
          change φ (π (S^[k] y)) = φ (T^[k] (π y)); rw [hconj.iterate_right k y]
        rw [hcomp, hL₀_pull]
        have hmp := hμ.iterate k
        have hmap := integral_map hmp.aemeasurable φ.continuous.aestronglyMeasurable
        rw [hmp.map_eq] at hmap; exact hmap.symm
      simp_rw [hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      exact inv_mul_cancel_left₀ (by positivity : (((N + 1 : ℕ) : ℝ)) ≠ 0) _
    exact tendsto_nhds_unique (hL_tendsto (pullMap φ))
      (by simp_rw [hconst]; exact tendsto_const_nhds)
  have hL_inv : ∀ f : C(Y, ℝ), L (U f) = L f := fun f ↦ by
    set C := ‖BoundedContinuousFunction.mkOfCompact f‖
    have hdiff : Tendsto (fun N ↦ Lseq N (U f) - Lseq N f) atTop (𝓝 0) := by
      have hbound : ∀ N : ℕ, |Lseq N (U f) - Lseq N f| ≤ (2 * C) / ((N + 1 : ℕ) : ℝ) := fun N ↦ by
        have hNpos : (0 : ℝ) < ((N + 1 : ℕ) : ℝ) := by positivity
        rw [hLseq_apply, hLseq_apply, ← mul_sub, abs_mul, abs_of_pos (inv_pos.mpr hNpos),
          inv_mul_eq_div]
        refine div_le_div_of_nonneg_right ?_ hNpos.le
        have htele : ∑ k ∈ Finset.range (N + 1), L₀ ((U ^ k) (U f)) -
            ∑ k ∈ Finset.range (N + 1), L₀ ((U ^ k) f) =
            L₀ ((U ^ (N + 1)) f) - L₀ f := by
          have h1 : ∀ k, (U ^ k) (U f) = (U ^ (k + 1)) f := fun k ↦ by rw [pow_succ]; rfl
          simp_rw [h1]
          have hs1 := Finset.sum_range_succ (fun k ↦ L₀ ((U ^ k) f)) (N + 1)
          have hs2 := Finset.sum_range_succ' (fun k ↦ L₀ ((U ^ k) f)) (N + 1)
          rw [pow_zero, one_apply_eq_self] at hs2; linarith
        rw [htele]
        have hb1 := hL₀_abs_le ((U ^ (N + 1)) f) C fun y ↦ by
          rw [hU_pow_apply]
          simpa [C] using BoundedContinuousFunction.norm_coe_le_norm
            (BoundedContinuousFunction.mkOfCompact f) _
        have hb2 := hL₀_abs_le f C fun y ↦ by
          simpa [C] using BoundedContinuousFunction.norm_coe_le_norm
            (BoundedContinuousFunction.mkOfCompact f) y
        linarith [abs_sub (L₀ ((U ^ (N + 1)) f)) (L₀ f)]
      exact squeeze_zero_norm (fun N ↦ by simpa [Real.norm_eq_abs] using hbound N)
        ((tendsto_const_nhds (x := 2 * C)).div_atTop
          ((tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))))
    exact sub_eq_zero.mp (tendsto_nhds_unique ((hL_tendsto (U f)).sub (hL_tendsto f))
      (hdiff.mono_left h𝒰_le))
  let ΛRMK : C_c(Y, ℝ) →ₚ[ℝ] ℝ :=
    { toFun := fun f ↦ L f.toContinuousMap
      map_add' := fun f₁ f₂ ↦ L.map_add f₁.toContinuousMap f₂.toContinuousMap
      map_smul' := fun c f ↦ L.map_smul c f.toContinuousMap
      monotone' := fun f₁ f₂ h12 ↦ by
        have h0 : 0 ≤ L (f₂.toContinuousMap - f₁.toContinuousMap) :=
          hL_nonneg _ fun y ↦ sub_nonneg.mpr (h12 y)
        rw [map_sub] at h0; linarith }
  let ν : Measure Y := RealRMK.rieszMeasure ΛRMK
  have hν_int : ∀ f : C(Y, ℝ), ∫ y, f y ∂ν = L f := fun f ↦
    RealRMK.integral_rieszMeasure ΛRMK ⟨f, HasCompactSupport.of_compactSpace f⟩
  have hν_prob : IsProbabilityMeasure ν := ⟨by
    have hint := hν_int (ContinuousMap.const Y (1 : ℝ))
    have hL1 : L (ContinuousMap.const Y (1 : ℝ)) = 1 := by
      have heq : ContinuousMap.const Y (1 : ℝ) = pullMap (ContinuousMap.const X 1) := by ext y; rfl
      rw [heq, hL_pull]; simp [probReal_univ]
    simp only [ContinuousMap.const_apply, integral_const, measureReal_def, smul_eq_mul, mul_one,
      hL1] at hint
    exact (ENNReal.toReal_eq_one_iff _).mp hint⟩
  have hν_inv : MeasurePreserving S ν ν := by
    refine ⟨hS.measurable, ?_⟩
    have _ : IsProbabilityMeasure (Measure.map S ν) :=
      ⟨by rw [Measure.map_apply hS.measurable MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
    refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun φ ↦ ?_
    rw [integral_map hS.measurable.aemeasurable φ.continuous.aestronglyMeasurable]
    calc ∫ y, φ (S y) ∂ν = ∫ y, (U φ.toContinuousMap) y ∂ν := rfl
      _ = L (U φ.toContinuousMap) := hν_int (U φ.toContinuousMap)
      _ = L φ.toContinuousMap := hL_inv φ.toContinuousMap
      _ = ∫ y, φ y ∂ν := (hν_int φ.toContinuousMap).symm
  have hν_map : Measure.map π ν = μ := by
    have _ : IsProbabilityMeasure (Measure.map π ν) :=
      ⟨by rw [Measure.map_apply hπ_cont.measurable MeasurableSet.univ, Set.preimage_univ,
        measure_univ]⟩
    refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun φ ↦ ?_
    rw [integral_map hπ_cont.measurable.aemeasurable φ.continuous.aestronglyMeasurable]
    simpa [pullMap] using (hν_int (pullMap φ.toContinuousMap)).trans (hL_pull φ.toContinuousMap)
  exact ⟨ν, hν_prob, hν_inv, hν_map⟩

end MeasureLiftingDiscrete

/-! ### 3. Complete Reducibility, Frobenius Period, and Primitive Markov Component -/

section PrimitiveMarkovComponent

/-- Schur's theorem for additive subsemigroups of `ℕ`: any nonempty additive subsemigroup `S ⊆ ℕ`
of positive integers has a greatest common divisor `d ≥ 1` with `k * d ∈ S` for all large `k`. -/
private lemma exists_period_and_schur {S : Set ℕ} (hne : S.Nonempty) (hpos : ∀ n ∈ S, 0 < n)
    (hadd : ∀ a ∈ S, ∀ b ∈ S, a + b ∈ S) :
    ∃ d : ℕ, 0 < d ∧ (∀ n ∈ S, d ∣ n) ∧ ∃ K : ℕ, ∀ k ≥ K, k * d ∈ S := by
  classical
  have hmul : ∀ {a : ℕ}, a ∈ S → ∀ m : ℕ, 1 ≤ m → m * a ∈ S := fun ha m hm ↦ by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm
    induction k with
    | zero => simpa using ha
    | succ k ih =>
      rw [show k + 1 + 1 = (k + 1) + 1 by omega, Nat.add_mul, one_mul]
      exact hadd _ (ih (by omega)) _ ha
  let H : AddSubgroup ℤ :=
    { carrier := {z : ℤ | ∃ a ∈ S, ∃ b ∈ S, z = (a : ℤ) - (b : ℤ)}
      zero_mem' := by obtain ⟨a, ha⟩ := hne; exact ⟨a, ha, a, ha, by ring⟩
      add_mem' := by
        rintro _ _ ⟨a₁, ha₁, b₁, hb₁, rfl⟩ ⟨a₂, ha₂, b₂, hb₂, rfl⟩
        exact ⟨a₁ + a₂, hadd _ ha₁ _ ha₂, b₁ + b₂, hadd _ hb₁ _ hb₂, by push_cast; ring⟩
      neg_mem' := by
        rintro _ ⟨a, ha, b, hb, rfl⟩; exact ⟨b, hb, a, ha, by ring⟩ }
  have hS_mem : ∀ n ∈ S, (n : ℤ) ∈ H := fun n hn ↦
    ⟨n + n, hadd n hn n hn, n, hn, by push_cast; ring⟩
  have hex : ∃ d : ℕ, 0 < d ∧ (d : ℤ) ∈ H := by
    obtain ⟨n, hn⟩ := hne; exact ⟨n, hpos n hn, hS_mem n hn⟩
  let d : ℕ := Nat.find hex
  have hd_pos : 0 < d := (Nat.find_spec hex).1
  have hd_mem : (d : ℤ) ∈ H := (Nat.find_spec hex).2
  have hd_dvd : ∀ n ∈ S, d ∣ n := fun n hn ↦ by
    rw [Nat.dvd_iff_mod_eq_zero]; by_contra hrem
    have hrem_pos : 0 < n % d := Nat.pos_of_ne_zero hrem
    have hrem_lt : n % d < d := Nat.mod_lt n hd_pos
    have hdiv_eq : ((n % d : ℕ) : ℤ) = (n : ℤ) - ((n / d : ℕ) : ℤ) * (d : ℤ) := by
      have h1 : (n / d) * d + n % d = n := by rw [mul_comm]; exact Nat.div_add_mod n d
      have h2 : ((n / d : ℕ) : ℤ) * (d : ℤ) + ((n % d : ℕ) : ℤ) = (n : ℤ) := by exact_mod_cast h1
      linarith
    have hrem_mem : ((n % d : ℕ) : ℤ) ∈ H := by
      rw [hdiv_eq]
      exact H.sub_mem (hS_mem n hn) (by simpa [zsmul_eq_mul] using H.zsmul_mem hd_mem (n / d : ℕ))
    exact Nat.find_min hex hrem_lt ⟨hrem_pos, hrem_mem⟩
  obtain ⟨p, hpS, q, hqS, hpq⟩ := hd_mem
  have hp_eq : p = q + d := by omega
  obtain ⟨r, hr_eq⟩ := hd_dvd q hqS
  have hr_pos : 0 < r := by
    have := hpos q hqS; by_contra hr0; have : r = 0 := by omega
    rw [this, mul_zero] at hr_eq; omega
  refine ⟨d, hd_pos, hd_dvd, r * r, fun k hk ↦ ?_⟩
  let a : ℕ := k / r; let b : ℕ := k % r
  have hb_lt : b < r := Nat.mod_lt k hr_pos
  have ha_ge : r ≤ a := (Nat.le_div_iff_mul_le hr_pos).mpr hk
  have hab_eq : a * r + b = k := by have := Nat.div_add_mod k r; dsimp only [a, b]; linarith
  have hk_decomp : k * d = (a - b) * q + b * p := by
    rw [hp_eq, hr_eq]
    have h1 : (a - b) * (d * r) + b * (d * r + d) = (a * r + b) * d := by
      have hle : b ≤ a := hb_lt.le.trans ha_ge; zify [hle]; ring
    rw [h1, hab_eq]
  rw [hk_decomp]
  rcases eq_or_lt_of_le (Nat.zero_le b) with hb0 | hbpos
  · rw [← hb0, zero_mul, add_zero]; exact hmul hqS (a - 0) (by omega)
  · exact hadd _ (hmul hqS (a - b) (by omega)) _ (hmul hpS b hbpos)

private lemma iterate_mul_fixed {α : Type*} {f : α → α} {x : α} {P : ℕ}
    (hP : f^[P] x = x) (q : ℕ) : f^[q * P] x = x := by
  induction q with
  | zero => simp
  | succ q ih => rw [Nat.succ_mul, Function.iterate_add_apply, hP, ih]

private def HasWalk {A : Type*} (T : A → A → Prop) (n : ℕ) (a b : A) : Prop :=
  ∃ v : Fin (n + 1) → A, IsMarkovWord T v ∧ v 0 = a ∧ v (Fin.last n) = b

private lemma hasWalk_step {A : Type*} {T : A → A → Prop} {a b : A} (hab : T a b) :
    HasWalk T 1 a b :=
  ⟨fun j ↦ if j.1 = 0 then a else b, fun j ↦ by
    change T (if (j.castSucc : Fin 2).1 = 0 then a else b) (if j.succ.1 = 0 then a else b)
    have hj : j.1 = 0 := by omega
    simp only [Fin.val_castSucc, Fin.val_succ, hj, ↓reduceIte, zero_add, one_ne_zero]
    exact hab, rfl, rfl⟩

private lemma hasWalk_concat {A : Type*} {T : A → A → Prop} {m n : ℕ} {a b c : A}
    (h1 : HasWalk T m a b) (h2 : HasWalk T n b c) : HasWalk T (m + n) a c := by
  obtain ⟨v, hv, hv0, hvm⟩ := h1
  obtain ⟨w, hw, hw0, hwn⟩ := h2
  refine ⟨fun j ↦ if h : j.1 ≤ m then v ⟨j.1, Nat.lt_succ_of_le h⟩ else w ⟨j.1 - m, by omega⟩,
    fun j ↦ ?_, by simp [hv0], ?_⟩
  · by_cases hlt : j.1 < m
    · have h1' : j.1 ≤ m := hlt.le
      have h2' : j.1 + 1 ≤ m := hlt
      simp only [Fin.val_castSucc, Fin.val_succ, h1', h2', ↓reduceDIte]
      exact hv ⟨j.1, hlt⟩
    · by_cases heq : j.1 = m
      · have h2' : ¬ (j.1 + 1 ≤ m) := by omega
        simp only [Fin.val_castSucc, Fin.val_succ, heq.le, h2', ↓reduceDIte]
        have hv_last : v ⟨j.1, Nat.lt_succ_of_le heq.le⟩ = w 0 := by
          have : (⟨j.1, Nat.lt_succ_of_le heq.le⟩ : Fin (m + 1)) = Fin.last m := Fin.ext heq
          rw [this, hvm, hw0]
        rw [hv_last]
        have hw1 : (⟨j.1 + 1 - m, by omega⟩ : Fin (n + 1)) = (⟨0, by omega⟩ : Fin n).succ :=
          Fin.ext (by dsimp; omega)
        rw [hw1]; exact hw ⟨0, by omega⟩
      · have h1' : ¬ (j.1 ≤ m) := by omega
        have h2' : ¬ (j.1 + 1 ≤ m) := by omega
        simp only [Fin.val_castSucc, Fin.val_succ, h1', h2', ↓reduceDIte]
        have hsub : (⟨j.1 + 1 - m, by omega⟩ : Fin (n + 1)) =
            (⟨j.1 - m, by omega⟩ : Fin n).succ := Fin.ext (by dsimp; omega)
        rw [hsub]; exact hw ⟨j.1 - m, by omega⟩
  · by_cases hn0 : n = 0
    · subst hn0; simp only [Nat.add_zero, Fin.val_last, le_rfl, ↓reduceDIte]
      exact (show v ⟨m, Nat.lt_succ_self m⟩ = v (Fin.last m) from rfl).trans
        (hvm.trans (hw0.symm.trans hwn))
    · have hgt : ¬ (m + n ≤ m) := by omega
      simp only [Fin.val_last, hgt, ↓reduceDIte]
      have hidx : (⟨m + n - m, by omega⟩ : Fin (n + 1)) = Fin.last n := Fin.ext (by dsimp; omega)
      rw [hidx, hwn]

private lemma hasWalk_iff_pow_transitionMatrix_pos {A : Type*} [Fintype A] [DecidableEq A]
    {T : A → A → Prop} {n : ℕ} {a b : A} :
    HasWalk T n a b ↔ 0 < (Matrix.transitionMatrix ℝ T ^ n) a b := by
  classical
  have hcast : (((Matrix.transitionMatrix ℕ T ^ n) a b : ℕ) : ℝ) =
      (Matrix.transitionMatrix ℝ T ^ n) a b := by
    have hmap : (Nat.castRingHom ℝ).mapMatrix (Matrix.transitionMatrix ℕ T ^ n) =
        Matrix.transitionMatrix ℝ T ^ n := by
      rw [map_pow, RingHom.mapMatrix_apply, Matrix.transitionMatrix_map]
    exact congrFun (congrFun hmap a) b
  rw [← hcast, pow_transitionMatrix_nat_apply_eq_card, Nat.cast_pos]
  constructor
  · rintro ⟨v, hv, hv0, hvn⟩
    have _ : Nonempty {w : Fin (n + 1) → A | IsMarkovWord T w ∧ w 0 = a ∧ w (Fin.last n) = b} :=
      ⟨⟨v, hv, hv0, hvn⟩⟩
    exact Nat.card_pos
  · intro hcard; by_contra hall
    have hemp : IsEmpty {w : Fin (n + 1) → A | IsMarkovWord T w ∧ w 0 = a ∧ w (Fin.last n) = b} :=
      ⟨fun ⟨w, hw⟩ ↦ hall ⟨w, hw.1, hw.2.1, hw.2.2⟩⟩
    rw [@Nat.card_of_isEmpty _ hemp] at hcard; exact lt_irrefl 0 hcard

/-- In a compact topological Anosov space `(X, f)` with dense periodic points, the transition
relation `T = markovTransitionRel f R` of any small Markov partition `R` is completely reducible:
every walk from `i` to `j` admits a positive-length return walk from `j` to `i`. -/
private lemma exists_return_walk_of_markovPartition_dense_periodic {X : Type*} [MetricSpace X]
    [CompactSpace X] {c ε δ : ℝ} {f : X ≃ₜ X}
    (hfc : IsTwoSidedExpansiveWith c f) (hscale : IsSmaleBracketScale f ε δ) (h4ε : 4 * ε ≤ c)
    {m : ℕ} {R : Fin m → Set X} (hpart : IsMarkovPartition f ε R)
    (hdiam : ∀ i, ∀ ⦃x y : X⦄, x ∈ R i → y ∈ R i → dist x y < δ)
    (hdense : Dense (Function.periodicPts ⇑f)) :
    let T := markovTransitionRel f R
    ∀ (i j : Fin m) (n : ℕ), HasWalk T n i j → ∃ k : ℕ, 0 < k ∧ HasWalk T k j i := by
  intro T i j n ⟨w, hw, hw0, hwn⟩
  obtain ⟨z₀, hz₀⟩ := nonempty_iInter_iterate_interior_of_isMarkovWord hfc hscale h4ε hpart hdiam hw
  let U : Set X := ⋂ r : Fin (n + 1), (⇑f)^[r.1] ⁻¹' interior (R (w r))
  have hUo : IsOpen U := isOpen_iInter_of_finite fun r ↦
    isOpen_interior.preimage (f.continuous.iterate r.1)
  obtain ⟨p, hpU, P, hP_pos, hP_fix⟩ := dense_iff_inter_open.mp hdense U hUo ⟨z₀, hz₀⟩
  have hp_i : p ∈ interior (R i) := by simpa [hw0] using mem_iInter.mp hpU 0
  have hfn_j : (⇑f)^[n] p ∈ interior (R j) := by simpa [hwn] using mem_iInter.mp hpU (Fin.last n)
  let q : ℕ := n + 1
  have hqP : n + 1 ≤ q * P := Nat.le_mul_of_pos_right q hP_pos
  let k : ℕ := q * P - n
  have hk_pos : 0 < k := by omega
  have hfk_eq : (⇑f)^[k] ((⇑f)^[n] p) = p := by
    rw [← Function.iterate_add_apply, show k + n = q * P by omega]
    exact iterate_mul_fixed hP_fix q
  let V : Set X := interior (R j) ∩ (⇑f)^[k] ⁻¹' interior (R i)
  have hVo : IsOpen V := isOpen_interior.inter (isOpen_interior.preimage (f.continuous.iterate k))
  obtain ⟨x, hxV, hxCore⟩ := dense_iff_inter_open.mp (dense_markovResidualCore hpart) V hVo
    ⟨(⇑f)^[n] p, hfn_j, by simpa only [mem_preimage, hfk_eq] using hp_i⟩
  choose u hu using fun r : Fin (k + 1) ↦
    (existsUnique_mem_interior_of_mem_markovResidualCore hpart hxCore (r.1 : ℤ)).exists
  have hu0 : u 0 = j := by
    by_contra hne
    exact Set.disjoint_left.mp (hpart.pairwise_disjoint_interior hne)
      (by simpa only [Fin.val_zero, Nat.cast_zero, zpow_zero, Homeomorph.one_apply] using hu 0)
      hxV.1
  have huk : u (Fin.last k) = i := by
    by_contra hne
    have hfk := hu (Fin.last k); rw [homeomorph_zpow_natCast_eq_iterate] at hfk
    exact Set.disjoint_left.mp (hpart.pairwise_disjoint_interior hne) hfk hxV.2
  have hu_word : IsMarkovWord T u := fun r ↦ by
    refine markovTransitionRel_iff.mpr ⟨(f ^ (r.1 : ℤ)) x, hu r.castSucc, ?_⟩
    rw [mem_preimage, show f ((f ^ (r.1 : ℤ)) x) = (f ^ ((r.1 + 1 : ℕ) : ℤ)) x by
      rw [Nat.cast_add, Nat.cast_one, add_comm (r.1 : ℤ) 1, homeomorph_zpow_add_apply, zpow_one]]
    exact hu r.succ
  exact ⟨k, hk_pos, u, hu_word, hu0, huk⟩

private lemma exists_walk_of_iterate_interior_inter_nonempty {X : Type*} [MetricSpace X]
    [CompactSpace X] {ε : ℝ} {f : X ≃ₜ X} {m : ℕ} {R : Fin m → Set X}
    (hpart : IsMarkovPartition f ε R) {k : ℕ} {i j : Fin m}
    (hit : ((⇑f)^[k] '' interior (R i) ∩ interior (R j)).Nonempty) :
    HasWalk (markovTransitionRel f R) k i j := by
  let V : Set X := interior (R i) ∩ (⇑f)^[k] ⁻¹' interior (R j)
  have hVo : IsOpen V := isOpen_interior.inter (isOpen_interior.preimage (f.continuous.iterate k))
  obtain ⟨x, hxV, hxCore⟩ :=
    dense_iff_inter_open.mp (dense_markovResidualCore hpart) V hVo
      (Set.image_inter_nonempty_iff.mp hit)
  choose u hu using fun r : Fin (k + 1) ↦
    (existsUnique_mem_interior_of_mem_markovResidualCore hpart hxCore (r.1 : ℤ)).exists
  have hu0 : u 0 = i := by
    by_contra hne
    exact Set.disjoint_left.mp (hpart.pairwise_disjoint_interior hne)
      (by simpa only [Fin.val_zero, Nat.cast_zero, zpow_zero, Homeomorph.one_apply] using hu 0)
      hxV.1
  have huk : u (Fin.last k) = j := by
    by_contra hne
    have hfk := hu (Fin.last k); rw [homeomorph_zpow_natCast_eq_iterate] at hfk
    exact Set.disjoint_left.mp (hpart.pairwise_disjoint_interior hne) hfk hxV.2
  refine ⟨u, fun r ↦ ?_, hu0, huk⟩
  refine markovTransitionRel_iff.mpr ⟨(f ^ (r.1 : ℤ)) x, hu r.castSucc, ?_⟩
  rw [mem_preimage, show f ((f ^ (r.1 : ℤ)) x) = (f ^ ((r.1 + 1 : ℕ) : ℤ)) x by
    rw [Nat.cast_add, Nat.cast_one, add_comm (r.1 : ℤ) 1, homeomorph_zpow_add_apply, zpow_one]]
  exact hu r.succ

/-- If two Markov partition rectangles `R i` and `R j` intersect, then for any periodic points
`p ∈ interior (R i)` (period `P`) and `q ∈ interior (R j)` (period `Q`) within `δ`, there is a
Markov walk from `j` to `i` whose length is a positive multiple of `P * Q` (and in particular a
walk from `i` to `i` of length `P` and from `j` to `j` of length `Q`). -/
private lemma exists_walk_mul_period_of_inter_nonempty {X : Type*} [MetricSpace X] [CompactSpace X]
    {c ε δ : ℝ} {f : X ≃ₜ X} (hfc : IsTwoSidedExpansiveWith c f)
    (hscale : IsSmaleBracketScale f ε δ) (h2ε : 2 * ε ≤ c)
    {m : ℕ} {R : Fin m → Set X} (hpart : IsMarkovPartition f ε R)
    (hdense : Dense (Function.periodicPts ⇑f)) {i j : Fin m} (hij : (R i ∩ R j).Nonempty) :
    ∃ (P Q k : ℕ), 0 < P ∧ 0 < Q ∧ 0 < k ∧
      HasWalk (markovTransitionRel f R) P i i ∧
      HasWalk (markovTransitionRel f R) Q j j ∧
      HasWalk (markovTransitionRel f R) (2 * k * (P * Q)) j i := by
  obtain ⟨x, hxi, hxj⟩ := hij
  have hi_ne : (interior (R i) ∩ Metric.ball x (δ / 2)).Nonempty := by
    have hcl : closure (interior (R i)) = R i := (hpart.isProperMarkovRectangle i).2.1
    rw [← hcl, Metric.mem_closure_iff] at hxi
    obtain ⟨u, hui, hxu⟩ := hxi (δ / 2) (half_pos hscale.delta_pos)
    exact ⟨u, hui, by rw [Metric.mem_ball, dist_comm]; exact hxu⟩
  have hj_ne : (interior (R j) ∩ Metric.ball x (δ / 2)).Nonempty := by
    have hcl : closure (interior (R j)) = R j := (hpart.isProperMarkovRectangle j).2.1
    rw [← hcl, Metric.mem_closure_iff] at hxj
    obtain ⟨v, hvj, hxv⟩ := hxj (δ / 2) (half_pos hscale.delta_pos)
    exact ⟨v, hvj, by rw [Metric.mem_ball, dist_comm]; exact hxv⟩
  obtain ⟨p, ⟨hpi, hpx⟩, P, hP_pos, hP_fix⟩ := dense_iff_inter_open.mp hdense _
    (isOpen_interior.inter Metric.isOpen_ball) hi_ne
  obtain ⟨q, ⟨hqj, hqx⟩, Q, hQ_pos, hQ_fix⟩ := dense_iff_inter_open.mp hdense _
    (isOpen_interior.inter Metric.isOpen_ball) hj_ne
  have hpq : dist p q < δ := by
    have h1 := Metric.mem_ball.mp hpx
    have h2 := Metric.mem_ball.mp hqx
    linarith [dist_triangle_right p q x]
  let w : X := localBracket f ε p q
  have hεc : ε ≤ c := by linarith [hscale.eps_pos]
  have hws : w ∈ stableSet f p :=
    hfc.localStableSet_subset_stableSet hεc p (hscale.mem_localStableSet hpq)
  have hwu : w ∈ unstableSet f q :=
    hfc.localUnstableSet_subset_unstableSet hεc q (hscale.mem_localUnstableSet hpq)
  have hP_walk : HasWalk (markovTransitionRel f R) P i i :=
    exists_walk_of_iterate_interior_inter_nonempty hpart ⟨p, ⟨p, hpi, hP_fix⟩, hpi⟩
  have hQ_walk : HasWalk (markovTransitionRel f R) Q j j :=
    exists_walk_of_iterate_interior_inter_nonempty hpart ⟨q, ⟨q, hqj, hQ_fix⟩, hqj⟩
  obtain ⟨ri, hri, hball_i⟩ := Metric.isOpen_iff.mp isOpen_interior p hpi
  obtain ⟨rj, hrj, hball_j⟩ := Metric.isOpen_iff.mp isOpen_interior q hqj
  have hs_tend : Tendsto (fun n : ℕ ↦ dist ((⇑f)^[n] w) ((⇑f)^[n] p)) atTop (𝓝 0) := by
    simpa only [mem_stableSet_iff, homeomorph_zpow_natCast_eq_iterate, dist_comm] using hws
  have hu_tend : Tendsto (fun n : ℕ ↦ dist ((⇑f.symm)^[n] w) ((⇑f.symm)^[n] q)) atTop (𝓝 0) := by
    simpa only [mem_unstableSet_iff, ← homeomorph_symm_zpow_apply,
      homeomorph_zpow_natCast_eq_iterate, dist_comm] using hwu
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp ((tendsto_order.mp hs_tend).2 ri hri)
  obtain ⟨N₂, hN₂⟩ := eventually_atTop.mp ((tendsto_order.mp hu_tend).2 rj hrj)
  let k : ℕ := max N₁ N₂ + 1
  have hk_pos : 0 < k := Nat.succ_pos _
  have hPQ_pos : 0 < P * Q := Nat.mul_pos hP_pos hQ_pos
  have hkPQ_ge₁ : N₁ ≤ k * (P * Q) :=
    (le_trans (le_max_left _ _) (Nat.le_succ _)).trans (Nat.le_mul_of_pos_right k hPQ_pos)
  have hkPQ_ge₂ : N₂ ≤ k * (P * Q) :=
    (le_trans (le_max_right _ _) (Nat.le_succ _)).trans (Nat.le_mul_of_pos_right k hPQ_pos)
  have hfp_k : (⇑f)^[k * (P * Q)] p = p := by
    rw [show k * (P * Q) = (k * Q) * P by ring]; exact iterate_mul_fixed hP_fix _
  have hfq_symm : (⇑f.symm)^[Q] q = q := by
    have h1 := congrArg ((⇑f.symm)^[Q]) hQ_fix.symm
    rwa [Function.LeftInverse.iterate f.symm_apply_apply Q q] at h1
  have hfq_k : (⇑f.symm)^[k * (P * Q)] q = q := by
    rw [show k * (P * Q) = (k * P) * Q by ring]
    exact iterate_mul_fixed hfq_symm _
  have hu_mem : (⇑f.symm)^[k * (P * Q)] w ∈ interior (R j) :=
    hball_j (by rw [Metric.mem_ball, ← hfq_k]; exact hN₂ _ hkPQ_ge₂)
  have hv_mem : (⇑f)^[k * (P * Q)] w ∈ interior (R i) :=
    hball_i (by rw [Metric.mem_ball, ← hfp_k]; exact hN₁ _ hkPQ_ge₁)
  have hit : ((⇑f)^[2 * k * (P * Q)] '' interior (R j) ∩ interior (R i)).Nonempty := by
    refine ⟨(⇑f)^[k * (P * Q)] w, ⟨(⇑f.symm)^[k * (P * Q)] w, hu_mem, ?_⟩, hv_mem⟩
    rw [show 2 * k * (P * Q) = k * (P * Q) + k * (P * Q) by ring, Function.iterate_add_apply,
      Function.RightInverse.iterate f.apply_symm_apply]
  exact ⟨P, Q, k, hP_pos, hQ_pos, hk_pos, hP_walk, hQ_walk,
    exists_walk_of_iterate_interior_inter_nonempty hpart hit⟩

/-- **Primitive Markov Coding for Strongly Mixing Measures**: on any compact topological Anosov
space `(X, f)` with dense periodic points and any strongly mixing `f`-invariant Borel probability
measure `μ`, there exist a clopen `f`-invariant subset `Ω ⊆ X` with `μ Ωᶜ = 0`, a finite nonempty
primitive two-sided Markov shift `(Fin m_C, T_C)` (`(Matrix.transitionMatrix ℝ T_C).IsPrimitive`),
a continuous surjection `π : TwoSidedMarkovSpace T_C → Ω` semiconjugating `twoSidedMarkovShift T_C`
to `f|_Ω` with uniformly bounded finite fibers (`≤ B`) and `c`-bounded cylinder step diameter, and
a `twoSidedMarkovShift T_C`-invariant Borel probability measure `νHat` lifting `μ|_Ω`. -/
theorem exists_primitive_markovCoding_of_isTopologicalAnosov_isStronglyMixing
    {X : Type*} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    {f : X ≃ₜ X} (hf : IsTopologicalAnosov f) (hdense : Dense (Function.periodicPts ⇑f))
    {μ : Measure X} [IsProbabilityMeasure μ] (hmix : IsStronglyMixing (⇑f) μ)
    {η : ℝ} (hη : 0 < η) :
    ∃ (m : ℕ) (T : Fin m → Fin m → Prop) (Ω : Set X)
      (π : TwoSidedMarkovSpace T → X) (νHat : Measure (TwoSidedMarkovSpace T)),
      Nonempty (Fin m) ∧
      IsClopen Ω ∧
      ⇑f '' Ω = Ω ∧
      μ Ωᶜ = 0 ∧
      (Matrix.transitionMatrix ℝ T).IsPrimitive ∧
      Continuous π ∧
      Set.range π = Ω ∧
      Function.Semiconj π ⇑(twoSidedMarkovShift T) ⇑f ∧
      (∃ B : ℕ, 1 ≤ B ∧ ∀ x : X, (π ⁻¹' {x}).encard ≤ B) ∧
      (∀ ω₁ ω₂ : TwoSidedMarkovSpace T, ω₁.1 0 = ω₂.1 0 → dist (π ω₁) (π ω₂) < η) ∧
      IsProbabilityMeasure νHat ∧
      MeasurePreserving ⇑(twoSidedMarkovShift T) νHat νHat ∧
      Measure.map π νHat = μ := by
  classical
  obtain ⟨c, hfc⟩ := hf.isTwoSidedExpansive
  let ε : ℝ := c / 4
  have hε : 0 < ε := by dsimp [ε]; linarith [hfc.1]
  have h2ε : 2 * ε ≤ c := by dsimp [ε]; linarith [hfc.1]
  have h4ε : 4 * ε ≤ c := by dsimp [ε]; linarith
  obtain ⟨δ, hscale⟩ := hf.exists_isSmaleBracketScale hfc hε h2ε
  let η' : ℝ := min η (min δ (ε / 3))
  have hη' : 0 < η' := lt_min hη (lt_min hscale.delta_pos (by positivity))
  obtain ⟨m, R, hpart, -, -, hdist⟩ :=
    exists_isMarkovPartition_of_isSmaleBracketScale hfc hf.hasTwoSidedShadowing hscale h4ε hη'
  have hdiam_δ : ∀ i, ∀ ⦃x y : X⦄, x ∈ R i → y ∈ R i → dist x y < δ :=
    fun i _ _ hx hy ↦ (hdist i hx hy).trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hdiam_ε3 : ∀ i, ∀ ⦃x y : X⦄, x ∈ R i → y ∈ R i → dist x y < ε / 3 :=
    fun i _ _ hx hy ↦ (hdist i hx hy).trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have hdiam_η : ∀ i, ∀ ⦃x y : X⦄, x ∈ R i → y ∈ R i → dist x y < η :=
    fun i _ _ hx hy ↦ (hdist i hx hy).trans_le (min_le_left _ _)
  let T := markovTransitionRel f R
  have hret := exists_return_walk_of_markovPartition_dense_periodic hfc hscale h4ε hpart hdiam_δ
    hdense
  let Reach : Fin m → Fin m → Prop := fun i j ↦ ∃ n : ℕ, HasWalk T n i j
  have hReach_refl : ∀ i, Reach i i := fun i ↦ ⟨0, fun _ ↦ i, fun j ↦ Fin.elim0 j, rfl, rfl⟩
  have hReach_symm : ∀ {i j}, Reach i j → Reach j i := fun ⟨n, hw⟩ ↦
    let ⟨k, _, hwk⟩ := hret _ _ n hw; ⟨k, hwk⟩
  have hReach_trans : ∀ {i j k}, Reach i j → Reach j k → Reach i k :=
    fun ⟨n₁, h1⟩ ⟨n₂, h2⟩ ↦ ⟨n₁ + n₂, hasWalk_concat h1 h2⟩
  let compSet : Fin m → Set X := fun a ↦ ⋃ (i : Fin m) (_ : Reach a i), R i
  have hcomp_closed : ∀ a, IsClosed (compSet a) := fun a ↦
    isClosed_iUnion_of_finite fun i ↦ isClosed_iUnion_of_finite fun _ ↦
      (hpart.isProperMarkovRectangle i).1
  have hcomp_disj : ∀ a b, ¬ Reach a b → Disjoint (compSet a) (compSet b) := by
    intro a b hnot
    refine Set.disjoint_left.mpr fun x hxa hxb ↦ ?_
    obtain ⟨i, hi, hxi⟩ := Set.mem_iUnion₂.mp hxa
    obtain ⟨j, hj, hxj⟩ := Set.mem_iUnion₂.mp hxb
    obtain ⟨_, _, _, _, _, _, _, _, hji⟩ :=
      exists_walk_mul_period_of_inter_nonempty hfc hscale h2ε hpart hdense ⟨x, hxi, hxj⟩
    exact hnot (hReach_trans hi (hReach_trans (hReach_symm ⟨_, hji⟩) (hReach_symm hj)))
  have hcomp_eq : ∀ a b, Reach a b → compSet a = compSet b := fun a b hab ↦ by
    ext x; simp only [compSet, Set.mem_iUnion, exists_prop]
    exact ⟨fun ⟨i, hai, hxi⟩ ↦ ⟨i, hReach_trans (hReach_symm hab) hai, hxi⟩,
      fun ⟨i, hbi, hxi⟩ ↦ ⟨i, hReach_trans hab hbi, hxi⟩⟩
  have hcomp_cover : (⋃ a : Fin m, compSet a) = Set.univ := by
    ext x; simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hpart.2.2.1.symm ▸ Set.mem_univ x)
    exact ⟨i, Set.mem_iUnion₂.mpr ⟨i, hReach_refl i, hi⟩⟩
  have hcomp_clopen : ∀ a, IsClopen (compSet a) := fun a ↦ by
    refine ⟨hcomp_closed a, ?_⟩
    rw [← isClosed_compl_iff]
    have hcompl : (compSet a)ᶜ = ⋃ (b : Fin m) (_ : ¬ Reach a b), compSet b := by
      ext x; constructor
      · intro hx
        obtain ⟨b, hxb⟩ := Set.mem_iUnion.mp (hcomp_cover.symm ▸ Set.mem_univ x)
        refine Set.mem_iUnion₂.mpr ⟨b, fun hab ↦ hx (hcomp_eq a b hab ▸ hxb), hxb⟩
      · intro hx hxa
        obtain ⟨b, hnot, hxb⟩ := Set.mem_iUnion₂.mp hx
        exact Set.disjoint_left.mp (hcomp_disj a b hnot) hxa hxb
    rw [hcompl]
    exact isClosed_iUnion_of_finite fun b ↦ isClosed_iUnion_of_finite fun _ ↦ hcomp_closed b
  have hcomp_inv : ∀ a, ⇑f '' compSet a = compSet a := fun a ↦ by
    have hmaps : ∀ a, MapsTo ⇑f (compSet a) (compSet a) := fun a x hxa ↦ by
      obtain ⟨i, hai, hxi⟩ := Set.mem_iUnion₂.mp hxa
      have hcore_cl : x ∈ closure (interior (R i) ∩ markovResidualCore f R) := by
        rw [Metric.mem_closure_iff]
        intro r hr
        have hopen : IsOpen (interior (R i) ∩ Metric.ball x r) :=
          isOpen_interior.inter Metric.isOpen_ball
        have hne : (interior (R i) ∩ Metric.ball x r).Nonempty := by
          have hcl : closure (interior (R i)) = R i := (hpart.isProperMarkovRectangle i).2.1
          rw [← hcl, Metric.mem_closure_iff] at hxi
          obtain ⟨u, hui, hxu⟩ := hxi r hr
          exact ⟨u, hui, by rw [Metric.mem_ball, dist_comm]; exact hxu⟩
        obtain ⟨u, ⟨hui, hux⟩, huCore⟩ :=
          dense_iff_inter_open.mp (dense_markovResidualCore hpart) _ hopen hne
        exact ⟨u, ⟨hui, huCore⟩, by rw [dist_comm]; exact Metric.mem_ball.mp hux⟩
      have hsub : ⇑f '' (interior (R i) ∩ markovResidualCore f R) ⊆ compSet a := by
        rintro _ ⟨u, ⟨hui, huCore⟩, rfl⟩
        obtain ⟨j, huj⟩ :=
          (existsUnique_mem_interior_of_mem_markovResidualCore hpart huCore 1).exists
        rw [zpow_one] at huj
        have hTij : T i j := markovTransitionRel_iff.mpr ⟨u, hui, huj⟩
        exact Set.mem_iUnion₂.mpr ⟨j, hReach_trans hai ⟨1, hasWalk_step hTij⟩, interior_subset huj⟩
      exact (hcomp_closed a).closure_subset_iff.mpr hsub
        (image_closure_subset_closure_image f.continuous ⟨x, hcore_cl, rfl⟩)
    refine Subset.antisymm (Set.image_subset_iff.mpr (hmaps a)) fun y hya ↦ ?_
    refine ⟨f.symm y, ?_, f.apply_symm_apply y⟩
    by_contra hnot
    obtain ⟨b, hyb⟩ := Set.mem_iUnion.mp (hcomp_cover.symm ▸ Set.mem_univ (f.symm y))
    have hnotR : ¬ Reach a b := fun hab ↦ hnot (hcomp_eq a b hab ▸ hyb)
    have hfy_b : y ∈ compSet b := by
      have := hmaps b hyb; rwa [f.apply_symm_apply] at this
    exact Set.disjoint_left.mp (hcomp_disj a b hnotR) hya hfy_b
  have hex_pos : ∃ a₀ : Fin m, μ (compSet a₀) ≠ 0 := by
    by_contra hall; push Not at hall
    have h0 : μ (Set.univ : Set X) = 0 := by
      rw [← hcomp_cover]
      exact measure_iUnion_null hall
    exact (one_ne_zero : (1 : ℝ≥0∞) ≠ 0) (by simpa [h0] using (measure_univ (μ := μ)))
  obtain ⟨a₀, ha₀_pos⟩ := hex_pos
  have ha₀_pre : ⇑f ⁻¹' compSet a₀ = compSet a₀ := by
    conv_lhs => rw [← hcomp_inv a₀]
    exact Set.preimage_image_eq _ f.injective
  have ha₀_compl : μ (compSet a₀)ᶜ = 0 := by
    have hdisj := hmix.ergodic.ae_empty_or_univ
      (hcomp_clopen a₀).isClosed.measurableSet.nullMeasurableSet (by rw [ha₀_pre])
    rcases hdisj with hemp | huniv
    · exact absurd (MeasureTheory.ae_eq_empty.mp hemp) ha₀_pos
    · exact MeasureTheory.ae_eq_univ.mp huniv
  let Cyc : Set ℕ := {n : ℕ | 0 < n ∧ HasWalk T n a₀ a₀}
  have hCyc_ne : Cyc.Nonempty := by
    obtain ⟨k, hk, hwk⟩ := hret a₀ a₀ 0 ⟨fun _ ↦ a₀, fun j ↦ Fin.elim0 j, rfl, rfl⟩
    exact ⟨k, hk, hwk⟩
  have hCyc_add : ∀ n₁ ∈ Cyc, ∀ n₂ ∈ Cyc, n₁ + n₂ ∈ Cyc := fun n₁ h1 n₂ h2 ↦
    ⟨Nat.add_pos_left h1.1 n₂, hasWalk_concat h1.2 h2.2⟩
  obtain ⟨d, hd_pos, hd_dvd, K_schur, hSchur⟩ :=
    exists_period_and_schur hCyc_ne (fun _ h ↦ h.1) hCyc_add
  let walkFrom : ∀ i : Fin m, Reach a₀ i → ℕ := fun i hi ↦ hi.choose
  have hwalkFrom : ∀ i (hi : Reach a₀ i), HasWalk T (walkFrom i hi) a₀ i :=
    fun i hi ↦ hi.choose_spec
  have hwalkTo_ex : ∀ i, Reach a₀ i → ∃ n : ℕ, 0 < n ∧ HasWalk T n i a₀ := fun i hi ↦
    hret a₀ i (walkFrom i hi) (hwalkFrom i hi)
  let walkTo : ∀ i : Fin m, Reach a₀ i → ℕ := fun i hi ↦ (hwalkTo_ex i hi).choose
  have hwalkTo : ∀ i (hi : Reach a₀ i), 0 < walkTo i hi ∧ HasWalk T (walkTo i hi) i a₀ :=
    fun i hi ↦ (hwalkTo_ex i hi).choose_spec
  let cls : ∀ i : Fin m, Reach a₀ i → ℕ := fun i hi ↦ walkFrom i hi % d
  have hcls_walk : ∀ {i j : Fin m} (hi : Reach a₀ i) (hj : Reach a₀ j) {n : ℕ},
      HasWalk T n i j → (cls i hi + n) % d = cls j hj := by
    intro i j hi hj n hij
    have h1 : walkFrom i hi + n + walkTo j hj ∈ Cyc :=
      ⟨by have := (hwalkTo j hj).1; omega,
        hasWalk_concat (hasWalk_concat (hwalkFrom i hi) hij) (hwalkTo j hj).2⟩
    have h2 : walkFrom j hj + walkTo j hj ∈ Cyc :=
      ⟨by have := (hwalkTo j hj).1; omega,
        hasWalk_concat (hwalkFrom j hj) (hwalkTo j hj).2⟩
    have hm1 : ((walkFrom i hi + n) % d + walkTo j hj % d) % d = 0 := by
      have := Nat.mod_eq_zero_of_dvd (hd_dvd _ h1)
      rwa [Nat.add_mod] at this
    have hm2 : (walkFrom j hj % d + walkTo j hj % d) % d = 0 := by
      have := Nat.mod_eq_zero_of_dvd (hd_dvd _ h2)
      rwa [Nat.add_mod] at this
    have hmod_eq : (walkFrom i hi + n) % d = walkFrom j hj % d := by
      have hsub_mod : ∀ a b c : ℕ, a < d → b < d → c < d →
          (a + c) % d = 0 → (b + c) % d = 0 → a = b := fun a b c ha hb hc hac hbc ↦ by
        obtain ⟨q₁, hq₁⟩ := Nat.dvd_of_mod_eq_zero hac
        obtain ⟨q₂, hq₂⟩ := Nat.dvd_of_mod_eq_zero hbc
        have hq₁_le : q₁ ≤ 1 := by nlinarith
        have hq₂_le : q₂ ≤ 1 := by nlinarith
        interval_cases q₁ <;> interval_cases q₂ <;> omega
      exact hsub_mod _ _ _ (Nat.mod_lt _ hd_pos) (Nat.mod_lt _ hd_pos) (Nat.mod_lt _ hd_pos) hm1 hm2
    dsimp only [cls]; rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]; exact hmod_eq
  have hd_eq_one : d = 1 := by
    let cycSet : Fin d → Set X := fun r ↦
      ⋃ (i : Fin m) (hi : Reach a₀ i) (_ : cls i hi = r.1), R i
    have hcyc_closed : ∀ r : Fin d, IsClosed (cycSet r) := fun r ↦
      isClosed_iUnion_of_finite fun i ↦ isClosed_iUnion_of_finite fun _ ↦
        isClosed_iUnion_of_finite fun _ ↦ (hpart.isProperMarkovRectangle i).1
    have hcyc_disj : ∀ r s : Fin d, r ≠ s → Disjoint (cycSet r) (cycSet s) := by
      intro r s hrs
      refine Set.disjoint_left.mpr fun x hxr hxs ↦ ?_
      obtain ⟨i, hi, hci, hxi⟩ := by
        simpa only [cycSet, Set.mem_iUnion, exists_prop] using hxr
      obtain ⟨j, hj, hcj, hxj⟩ := by
        simpa only [cycSet, Set.mem_iUnion, exists_prop] using hxs
      obtain ⟨P, Q, k, hP, hQ, _, hPw, hQw, hji⟩ :=
        exists_walk_mul_period_of_inter_nonempty hfc hscale h2ε hpart hdense ⟨x, hxi, hxj⟩
      have hdP : d ∣ P := by
        have hcy := hcls_walk hi hi hPw
        have hlt : cls i hi < d := Nat.mod_lt _ hd_pos
        have hltP : P % d < d := Nat.mod_lt P hd_pos
        have h1 : (cls i hi + P % d) % d = cls i hi := by
          calc (cls i hi + P % d) % d
              = (cls i hi % d + (P % d) % d) % d := Nat.add_mod _ _ _
            _ = (cls i hi % d + P % d) % d := by rw [Nat.mod_mod P d]
            _ = (cls i hi + P) % d := (Nat.add_mod _ _ _).symm
            _ = cls i hi := hcy
        obtain ⟨q, hq⟩ : ∃ q, cls i hi + P % d = d * q + cls i hi := by
          refine ⟨(cls i hi + P % d) / d, ?_⟩
          have := Nat.div_add_mod (cls i hi + P % d) d
          linarith
        have hq0 : q = 0 := by
          by_contra hne
          have h1' : 1 ≤ q := Nat.pos_of_ne_zero hne
          nlinarith
        rw [hq0, mul_zero, zero_add] at hq
        exact Nat.dvd_of_mod_eq_zero (by omega)
      have hcls_eq : cls j hj = cls i hi := by
        have hstep := hcls_walk hj hi hji
        have hd_mul : d ∣ 2 * k * (P * Q) := dvd_mul_of_dvd_right (dvd_mul_of_dvd_left hdP Q) _
        rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd hd_mul, add_zero, Nat.mod_mod,
          Nat.mod_eq_of_lt (Nat.mod_lt _ hd_pos)] at hstep
        exact hstep
      exact hrs (Fin.ext (by omega))
    have hcyc_cover : (⋃ r : Fin d, cycSet r) = compSet a₀ := by
      ext x; simp only [cycSet, compSet, Set.mem_iUnion, exists_prop]
      exact ⟨fun ⟨_, i, hi, _, hxi⟩ ↦ ⟨i, hi, hxi⟩,
        fun ⟨i, hi, hxi⟩ ↦ ⟨⟨cls i hi, Nat.mod_lt _ hd_pos⟩, i, hi, rfl, hxi⟩⟩
    have hcyc_maps : ∀ r : Fin d,
        MapsTo ⇑f (cycSet r) (cycSet ⟨(r.1 + 1) % d, Nat.mod_lt _ hd_pos⟩) := by
      intro r x hxr
      obtain ⟨i, hi, hci, hxi⟩ := by
        simpa only [cycSet, Set.mem_iUnion, exists_prop] using hxr
      have hcore_cl : x ∈ closure (interior (R i) ∩ markovResidualCore f R) := by
        rw [Metric.mem_closure_iff]; intro ρ hρ
        have hne : (interior (R i) ∩ Metric.ball x ρ).Nonempty := by
          have hcl : closure (interior (R i)) = R i := (hpart.isProperMarkovRectangle i).2.1
          rw [← hcl, Metric.mem_closure_iff] at hxi
          obtain ⟨u, hui, hxu⟩ := hxi ρ hρ
          exact ⟨u, hui, by rw [Metric.mem_ball, dist_comm]; exact hxu⟩
        obtain ⟨u, ⟨hui, hux⟩, huCore⟩ :=
          dense_iff_inter_open.mp (dense_markovResidualCore hpart) _
            (isOpen_interior.inter Metric.isOpen_ball) hne
        exact ⟨u, ⟨hui, huCore⟩, by rw [dist_comm]; exact Metric.mem_ball.mp hux⟩
      have hsub : ⇑f '' (interior (R i) ∩ markovResidualCore f R) ⊆
          cycSet ⟨(r.1 + 1) % d, Nat.mod_lt _ hd_pos⟩ := by
        rintro _ ⟨u, ⟨hui, huCore⟩, rfl⟩
        obtain ⟨j, huj⟩ :=
          (existsUnique_mem_interior_of_mem_markovResidualCore hpart huCore 1).exists
        rw [zpow_one] at huj
        have hTij : T i j := markovTransitionRel_iff.mpr ⟨u, hui, huj⟩
        have hstep : HasWalk T 1 i j := hasWalk_step hTij
        have hj : Reach a₀ j := hReach_trans hi ⟨1, hstep⟩
        have hcj : cls j hj = (r.1 + 1) % d := by rw [← hcls_walk hi hj hstep, hci]
        exact Set.mem_iUnion.mpr
          ⟨j, Set.mem_iUnion.mpr ⟨hj, Set.mem_iUnion.mpr ⟨hcj, interior_subset huj⟩⟩⟩
      exact (hcyc_closed _).closure_subset_iff.mpr hsub
        (image_closure_subset_closure_image f.continuous ⟨x, hcore_cl, rfl⟩)
    have hcyc_iter : ∀ (n : ℕ) (r : Fin d),
        MapsTo ((⇑f)^[n]) (cycSet r) (cycSet ⟨(r.1 + n) % d, Nat.mod_lt _ hd_pos⟩) := fun n ↦ by
      induction n with
      | zero => intro r x hx; simpa [Nat.mod_eq_of_lt r.2] using hx
      | succ n ih =>
        intro r x hx
        rw [Function.iterate_succ_apply']
        have h1 := hcyc_maps ⟨(r.1 + n) % d, Nat.mod_lt _ hd_pos⟩ (ih r hx)
        have hmod : ((r.1 + n) % d + 1) % d = (r.1 + (n + 1)) % d := by
          rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, add_assoc]
        simpa only [hmod] using h1
    have hcyc_pre_sub : ∀ r : Fin d,
        cycSet r ⊆ ⇑f ⁻¹' cycSet ⟨(r.1 + 1) % d, Nat.mod_lt _ hd_pos⟩ :=
      fun r _ hx ↦ hcyc_maps r hx
    have hcyc_le : ∀ r : Fin d,
        μ (cycSet r) ≤ μ (cycSet ⟨(r.1 + 1) % d, Nat.mod_lt _ hd_pos⟩) := fun r ↦ by
      calc μ (cycSet r) ≤ μ (⇑f ⁻¹' cycSet ⟨(r.1 + 1) % d, Nat.mod_lt _ hd_pos⟩) :=
            measure_mono (hcyc_pre_sub r)
        _ = μ (cycSet ⟨(r.1 + 1) % d, Nat.mod_lt _ hd_pos⟩) :=
            hmix.measurePreserving.measure_preimage (hcyc_closed _).measurableSet.nullMeasurableSet
    have hcyc_le_iter : ∀ (n : ℕ) (r : Fin d),
        μ (cycSet r) ≤ μ (cycSet ⟨(r.1 + n) % d, Nat.mod_lt _ hd_pos⟩) := fun n ↦ by
      induction n with
      | zero => intro r; simp [Nat.mod_eq_of_lt r.2]
      | succ n ih =>
        intro r
        have hmod : ((r.1 + n) % d + 1) % d = (r.1 + (n + 1)) % d := by
          rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, add_assoc]
        exact (ih r).trans (by simpa only [hmod] using hcyc_le ⟨(r.1 + n) % d, Nat.mod_lt _ hd_pos⟩)
    let r₀ : Fin d := ⟨0, hd_pos⟩
    have hcyc_eq : ∀ r : Fin d, μ (cycSet r) = μ (cycSet r₀) := fun r ↦ by
      refine le_antisymm ?_ ?_
      · have := hcyc_le_iter (d - r.1) r
        have hmod : (r.1 + (d - r.1)) % d = 0 := by rw [Nat.add_sub_of_le r.2.le, Nat.mod_self]
        simpa only [hmod] using this
      · have := hcyc_le_iter r.1 r₀
        simpa only [r₀, zero_add, Nat.mod_eq_of_lt r.2] using this
    have hsum_one : ∑ r : Fin d, μ.real (cycSet r) = 1 := by
      have h1 : μ (⋃ r : Fin d, cycSet r) = 1 := by
        rw [hcyc_cover]
        have hadd := measure_add_measure_compl (μ := μ) (hcomp_clopen a₀).isClosed.measurableSet
        rw [ha₀_compl, add_zero, measure_univ] at hadd; exact hadd
      have hdisj : Set.PairwiseDisjoint (Finset.univ : Finset (Fin d)) cycSet :=
        fun r _ s _ hrs ↦ hcyc_disj r s hrs
      have hsum := measureReal_biUnion_finset (μ := μ) hdisj
        (fun r _ ↦ (hcyc_closed r).measurableSet)
      have hunion : (⋃ r ∈ (Finset.univ : Finset (Fin d)), cycSet r) = ⋃ r : Fin d, cycSet r := by
        simp
      rw [hunion, Measure.real, h1, ENNReal.toReal_one] at hsum
      exact hsum.symm
    have hr₀_val : μ.real (cycSet r₀) = (d : ℝ)⁻¹ := by
      have h1 : ∑ _r : Fin d, μ.real (cycSet r₀) = 1 := by
        rw [← hsum_one]; refine Finset.sum_congr rfl fun r _ ↦ ?_
        rw [Measure.real, Measure.real, hcyc_eq r]
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h1
      have hdR : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd_pos.ne'
      field_simp [hdR]; linarith
    have hmix_r₀ := hmix.tendsto_measureReal_inter (hcyc_closed r₀).measurableSet
      (hcyc_closed r₀).measurableSet
    simp only [probReal_univ, mul_one] at hmix_r₀
    have hkd_tend : Tendsto (fun k : ℕ ↦ k * d) atTop atTop :=
      Filter.tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun k hk ↦
        hk.trans (Nat.le_mul_of_pos_right k hd_pos)⟩
    have hlim1 : Tendsto (fun k : ℕ ↦ μ.real ((⇑f)^[k * d] ⁻¹' cycSet r₀ ∩ cycSet r₀))
        atTop (𝓝 (μ.real (cycSet r₀) * μ.real (cycSet r₀))) :=
      hmix_r₀.comp hkd_tend
    have hconst : ∀ k : ℕ, μ.real ((⇑f)^[k * d] ⁻¹' cycSet r₀ ∩ cycSet r₀) = μ.real (cycSet r₀) :=
      fun k ↦ by
        have hsub : cycSet r₀ ⊆ (⇑f)^[k * d] ⁻¹' cycSet r₀ := fun x hx ↦ by
          have h1 := hcyc_iter (k * d) r₀ hx
          have hmod : (0 + k * d) % d = 0 := by rw [zero_add, Nat.mul_mod_left]
          have hfin : (⟨(r₀.1 + k * d) % d, Nat.mod_lt _ hd_pos⟩ : Fin d) = r₀ := Fin.ext hmod
          rw [Set.mem_preimage, ← hfin]; exact h1
        rw [Set.inter_eq_right.mpr hsub]
    have heq_lim : μ.real (cycSet r₀) = μ.real (cycSet r₀) * μ.real (cycSet r₀) :=
      tendsto_nhds_unique (by simp_rw [hconst]; exact tendsto_const_nhds) hlim1
    rw [hr₀_val] at heq_lim
    have hdR : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd_pos.ne'
    have hd1 : (d : ℝ) = (1 : ℕ) := by
      have := mul_left_cancel₀ (inv_ne_zero hdR) (by linarith [mul_one ((d : ℝ)⁻¹)] :
        (d : ℝ)⁻¹ * 1 = (d : ℝ)⁻¹ * (d : ℝ)⁻¹)
      simpa using (inv_eq_one.mp this.symm)
    exact Nat.cast_injective hd1
  let C : Finset (Fin m) := Finset.univ.filter (fun i ↦ Reach a₀ i)
  have ha₀_memC : a₀ ∈ C := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hReach_refl a₀⟩
  let eC : Fin C.card ≃ ↥(C : Set (Fin m)) :=
    (finCongr (Fintype.card_coe C)).symm.trans (Fintype.equivFin ↥(C : Set (Fin m))).symm
  let emb : Fin C.card → Fin m := fun a ↦ (eC a).1
  have hemb_inj : Function.Injective emb := fun a b hab ↦ eC.injective (Subtype.ext hab)
  have hemb_reach : ∀ a : Fin C.card, Reach a₀ (emb a) := fun a ↦
    (Finset.mem_filter.mp (eC a).2).2
  let TC : Fin C.card → Fin C.card → Prop := fun a b ↦ T (emb a) (emb b)
  have hwalk_C : ∀ {n : ℕ} {a b : Fin C.card}, HasWalk T n (emb a) (emb b) → HasWalk TC n a b := by
    intro n a b ⟨v, hv, hv0, hvn⟩
    have hv_mem : ∀ r : Fin (n + 1), v r ∈ C := fun r ↦ by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      have hpref : HasWalk T r.1 (emb a) (v r) :=
        ⟨fun s ↦ v ⟨s.1, by omega⟩, fun s ↦ by
            have := hv ⟨s.1, by omega⟩; exact this,
          by simpa using hv0, rfl⟩
      exact hReach_trans (hemb_reach a) ⟨r.1, hpref⟩
    let u : Fin (n + 1) → Fin C.card := fun r ↦ eC.symm ⟨v r, hv_mem r⟩
    have hu_emb : ∀ r, emb (u r) = v r := fun r ↦ by
      dsimp only [emb, u]; rw [Equiv.apply_symm_apply]
    refine ⟨u, fun r ↦ ?_, hemb_inj ((hu_emb 0).trans hv0), hemb_inj ((hu_emb _).trans hvn)⟩
    change T (emb (u r.castSucc)) (emb (u r.succ))
    rw [hu_emb, hu_emb]; exact hv r
  have hTC_prim : (Matrix.transitionMatrix ℝ TC).IsPrimitive := by
    rw [Matrix.isPrimitive_iff]
    refine ⟨Matrix.transitionMatrix_nonneg ℝ TC, ?_⟩
    let M_from : ℕ := Finset.univ.sup fun a : Fin C.card ↦ walkFrom (emb a) (hemb_reach a)
    let M_to : ℕ := Finset.univ.sup fun a : Fin C.card ↦ walkTo (emb a) (hemb_reach a)
    let K : ℕ := M_to + M_from + K_schur + 1
    refine ⟨K, by omega, fun a b ↦ hasWalk_iff_pow_transitionMatrix_pos.mp (hwalk_C ?_)⟩
    have hto := (hwalkTo (emb a) (hemb_reach a)).2
    have hfrom := hwalkFrom (emb b) (hemb_reach b)
    have hle_to : walkTo (emb a) (hemb_reach a) ≤ M_to :=
      Finset.le_sup (f := fun x : Fin C.card ↦ walkTo (emb x) (hemb_reach x)) (Finset.mem_univ a)
    have hle_from : walkFrom (emb b) (hemb_reach b) ≤ M_from :=
      Finset.le_sup (f := fun x : Fin C.card ↦ walkFrom (emb x) (hemb_reach x)) (Finset.mem_univ b)
    let rem : ℕ := K - walkTo (emb a) (hemb_reach a) - walkFrom (emb b) (hemb_reach b)
    have hrem_ge : K_schur ≤ rem := by omega
    have hrem_cyc : rem ∈ Cyc := by
      have := hSchur rem hrem_ge
      rwa [hd_eq_one, mul_one] at this
    have hsum : walkTo (emb a) (hemb_reach a) + rem + walkFrom (emb b) (hemb_reach b) = K := by
      omega
    rw [← hsum]
    exact hasWalk_concat (hasWalk_concat hto hrem_cyc.2) hfrom
  let ιC : TwoSidedMarkovSpace TC → TwoSidedMarkovSpace T := fun ω ↦
    ⟨fun k ↦ emb (ω.1 k), fun k ↦ ω.2 k⟩
  have hιC_inj : Function.Injective ιC := fun ω₁ ω₂ h ↦ Subtype.ext (funext fun k ↦
    hemb_inj (congrFun (congrArg Subtype.val h) k))
  have hιC_cont : Continuous ιC := Continuous.subtype_mk
    (continuous_pi fun k ↦ (continuous_of_discreteTopology (f := emb)).comp
      ((continuous_apply k).comp
        (continuous_subtype_val : Continuous fun ω : TwoSidedMarkovSpace TC ↦ ω.1))) _
  let πC : TwoSidedMarkovSpace TC → X := fun ω ↦ markovCodingMap f R (ιC ω)
  have hπC_cont : Continuous πC :=
    (continuous_markovCodingMap hfc hscale h4ε hpart hdiam_δ).comp hιC_cont
  have hπC_semiconj : Function.Semiconj πC ⇑(twoSidedMarkovShift TC) ⇑f := fun ω ↦
    semiconj_markovCodingMap hfc hscale h4ε hpart hdiam_δ (ιC ω)
  have hπC_range : Set.range πC = compSet a₀ := by
    ext x; constructor
    · rintro ⟨ω, rfl⟩
      refine Set.mem_iUnion₂.mpr ⟨emb (ω.1 0), hemb_reach (ω.1 0), ?_⟩
      simpa only [zpow_zero, Homeomorph.one_apply] using
        zpow_markovCodingMap_mem hfc hscale h4ε hpart hdiam_δ (ιC ω) 0
    · intro hxa
      obtain ⟨ω, hω⟩ := surjective_markovCodingMap hfc hscale h4ε hpart hdiam_δ x
      have hω0_in : ω.1 0 ∈ C := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        by_contra hnot
        have hx0 : x ∈ R (ω.1 0) := by
          rw [← hω]
          simpa only [zpow_zero, Homeomorph.one_apply] using
            zpow_markovCodingMap_mem hfc hscale h4ε hpart hdiam_δ ω 0
        exact Set.disjoint_left.mp (hcomp_disj a₀ (ω.1 0) hnot) hxa
          (Set.mem_iUnion₂.mpr ⟨ω.1 0, hReach_refl _, hx0⟩)
      have hω_all : ∀ k : ℤ, ω.1 k ∈ C := fun k ↦ by
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        have h0 : Reach a₀ (ω.1 0) := (Finset.mem_filter.mp hω0_in).2
        cases k with
        | ofNat n =>
          have hwn : HasWalk T n (ω.1 0) (ω.1 (n : ℤ)) :=
            ⟨fun r ↦ ω.1 (r.1 : ℤ), fun r ↦ by
              change T (ω.1 (r.1 : ℤ)) (ω.1 (((r.1 + 1 : ℕ) : ℤ)))
              rw [Nat.cast_add, Nat.cast_one]
              exact twoSidedMarkovSpace_step ω (r.1 : ℤ),
              rfl, rfl⟩
          exact hReach_trans h0 ⟨n, hwn⟩
        | negSucc n =>
          have hwn : HasWalk T (n + 1) (ω.1 (Int.negSucc n)) (ω.1 0) :=
            ⟨fun r ↦ ω.1 (Int.negSucc n + (r.1 : ℤ)), fun r ↦ by
                change T (ω.1 (Int.negSucc n + (r.1 : ℤ)))
                  (ω.1 (Int.negSucc n + ((r.1 + 1 : ℕ) : ℤ)))
                rw [Nat.cast_add, Nat.cast_one, ← add_assoc]
                exact twoSidedMarkovSpace_step ω (Int.negSucc n + (r.1 : ℤ)),
              by simp, by
                change ω.1 (Int.negSucc n + ((n + 1 : ℕ) : ℤ)) = ω.1 0
                exact congrArg ω.1 (by omega)⟩
          exact hReach_trans h0 (hReach_symm ⟨n + 1, hwn⟩)
      let ωC : TwoSidedMarkovSpace TC :=
        ⟨fun k ↦ eC.symm ⟨ω.1 k, hω_all k⟩, fun k ↦ by
          change T (emb (eC.symm ⟨ω.1 k, hω_all k⟩)) (emb (eC.symm ⟨ω.1 (k + 1), hω_all (k + 1)⟩))
          simp only [emb, Equiv.apply_symm_apply]; exact ω.2 k⟩
      refine ⟨ωC, ?_⟩
      have hι_eq : ιC ωC = ω := Subtype.ext (funext fun k ↦ by
        simp only [ιC, ωC, emb, Equiv.apply_symm_apply])
      rw [show πC ωC = markovCodingMap f R (ιC ωC) from rfl, hι_eq, hω]
  have hfib : ∀ x : X, (πC ⁻¹' {x}).encard ≤ (m ^ 2 : ℕ) := fun x ↦ by
    have hsub : ιC '' (πC ⁻¹' {x}) ⊆ markovCodingMap f R ⁻¹' {x} := by
      rintro _ ⟨ω, hω, rfl⟩; exact hω
    have hfin := finite_fiber_markovCodingMap hfc hscale h4ε hpart hdiam_δ hdiam_ε3 x
    have hcard := card_fiber_markovCodingMap_le_sq hfc hscale h4ε hpart hdiam_δ hdiam_ε3 x
    rw [Fintype.card_fin] at hcard
    calc (πC ⁻¹' {x}).encard
        = (ιC '' (πC ⁻¹' {x})).encard := (hιC_inj.encard_image _).symm
      _ ≤ (markovCodingMap f R ⁻¹' {x}).encard := Set.encard_le_encard hsub
      _ = ((markovCodingMap f R ⁻¹' {x}).ncard : ℕ∞) := hfin.encard_eq_coe_toFinset_card.trans
            (by rw [Set.ncard_eq_toFinset_card _ hfin])
      _ ≤ ((m ^ 2 : ℕ) : ℕ∞) := by
            rw [Nat.cast_le, ← Nat.card_coe_set_eq]
            exact hcard
  have hm_pos : 1 ≤ m ^ 2 := by
    have h1 : 0 < m := Fin.pos a₀
    nlinarith
  let Ω := compSet a₀
  have hΩ_comp : CompactSpace Ω :=
    isCompact_iff_compactSpace.mp (hcomp_clopen a₀).isClosed.isCompact
  let fΩ : Ω ≃ₜ Ω := restrictHomeomorph f (hcomp_inv a₀)
  let πΩ : TwoSidedMarkovSpace TC → Ω := fun ω ↦
    ⟨πC ω, show πC ω ∈ compSet a₀ from hπC_range ▸ mem_range_self ω⟩
  have hπΩ_cont : Continuous πΩ := hπC_cont.subtype_mk _
  have hπΩ_surj : Function.Surjective πΩ := fun ⟨x, hx⟩ ↦ by
    have hx' : x ∈ Set.range πC := hπC_range.symm ▸ hx
    obtain ⟨ω, hω⟩ := hx'; exact ⟨ω, Subtype.ext hω⟩
  have hπΩ_conj : Function.Semiconj πΩ ⇑(twoSidedMarkovShift TC) ⇑fΩ := fun ω ↦
    Subtype.ext (hπC_semiconj ω)
  let μΩ : Measure Ω := μ.comap Subtype.val
  have hemb_meas : MeasurableEmbedding (Subtype.val : Ω → X) :=
    MeasurableEmbedding.subtype_coe (hcomp_clopen a₀).isClosed.measurableSet
  have hμΩ_prob : IsProbabilityMeasure μΩ := ⟨by
    rw [hemb_meas.comap_apply, Subtype.coe_image_univ]
    have hadd := measure_add_measure_compl (μ := μ) (hcomp_clopen a₀).isClosed.measurableSet
    rw [ha₀_compl, add_zero, measure_univ] at hadd; exact hadd⟩
  have hval_mp : MeasurePreserving (Subtype.val : Ω → X) μΩ μ := by
    refine ⟨measurable_subtype_coe, Measure.ext fun E hE ↦ ?_⟩
    rw [Measure.map_apply measurable_subtype_coe hE, hemb_meas.comap_apply,
      Subtype.image_preimage_coe]
    have hle : μ E ≤ μ (Ω ∩ E) := calc
      μ E ≤ μ (Ω ∩ E ∪ Ωᶜ) := measure_mono fun x hx ↦
        if hxΩ : x ∈ Ω then Or.inl ⟨hxΩ, hx⟩ else Or.inr hxΩ
      _ ≤ μ (Ω ∩ E) + μ Ωᶜ := measure_union_le _ _
      _ = μ (Ω ∩ E) := by rw [ha₀_compl, add_zero]
    exact le_antisymm (measure_mono Set.inter_subset_right) hle
  have hμΩ_inv : MeasurePreserving ⇑fΩ μΩ μΩ := by
    refine ⟨fΩ.continuous.measurable, Measure.ext fun A hA ↦ ?_⟩
    rw [Measure.map_apply fΩ.continuous.measurable hA, hemb_meas.comap_apply, hemb_meas.comap_apply]
    have himg : Subtype.val '' (⇑fΩ ⁻¹' A) = ⇑f ⁻¹' (Subtype.val '' A) := by
      ext x; constructor
      · rintro ⟨⟨y, hy⟩, hyA, rfl⟩; exact ⟨fΩ ⟨y, hy⟩, hyA, rfl⟩
      · rintro ⟨⟨y, hy⟩, hyA, hfx⟩
        have hxΩ : x ∈ Ω := by
          have : f x ∈ compSet a₀ := hfx.symm ▸ hy
          change x ∈ compSet a₀
          rwa [← ha₀_pre]
        exact ⟨⟨x, hxΩ⟩, by
          have hEq : fΩ ⟨x, hxΩ⟩ = ⟨y, hy⟩ := Subtype.ext hfx.symm
          rwa [mem_preimage, hEq], rfl⟩
    rw [himg]
    exact hmix.measurePreserving.measure_preimage
      (hemb_meas.measurableSet_image.mpr hA).nullMeasurableSet
  let _ : MetricSpace (TwoSidedMarkovSpace TC) := twoSidedMarkovMetricSpace TC
  have _ : BorelSpace (TwoSidedMarkovSpace TC) := inferInstance
  obtain ⟨νHat, hνHat_prob, hνHat_inv, hνHat_map⟩ :=
    exists_lift_measure_of_continuous_surjective_semiconj (twoSidedMarkovShift TC).continuous
      fΩ.continuous hπΩ_cont hπΩ_surj hπΩ_conj hμΩ_inv
  have hmap_X : Measure.map πC νHat = μ := by
    have hcomp : πC = Subtype.val ∘ πΩ := rfl
    rw [hcomp, ← Measure.map_map measurable_subtype_coe hπΩ_cont.measurable, hνHat_map,
      hval_mp.map_eq]
  refine ⟨C.card, TC, Ω, πC, νHat, ⟨eC.symm ⟨a₀, ha₀_memC⟩⟩, hcomp_clopen a₀, hcomp_inv a₀,
    ha₀_compl, hTC_prim, hπC_cont, hπC_range, hπC_semiconj, ⟨m ^ 2, hm_pos, hfib⟩,
    fun ω₁ ω₂ h0 ↦ ?_, hνHat_prob, hνHat_inv, hmap_X⟩
  have h1 : πC ω₁ ∈ R (emb (ω₁.1 0)) := by
    simpa only [zpow_zero, Homeomorph.one_apply] using
      zpow_markovCodingMap_mem hfc hscale h4ε hpart hdiam_δ (ιC ω₁) 0
  have h2 : πC ω₂ ∈ R (emb (ω₁.1 0)) := by
    rw [h0]
    simpa only [zpow_zero, Homeomorph.one_apply] using
      zpow_markovCodingMap_mem hfc hscale h4ε hpart hdiam_δ (ιC ω₂) 0
  exact hdiam_η (emb (ω₁.1 0)) h1 h2

end PrimitiveMarkovComponent

end Dynamics
