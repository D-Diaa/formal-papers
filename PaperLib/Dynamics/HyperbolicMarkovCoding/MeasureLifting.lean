/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Dynamics.HyperbolicMarkovCoding.BowenCodingBridge

import Mathlib.Analysis.Convex.Cone.Extension
import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed
import Mathlib.MeasureTheory.Measure.RegularityCompacts
import Mathlib.Order.Filter.Ultrafilter.Defs
import PaperLib.Dynamics.HyperbolicMarkovCoding.SuspensionDisintegration

/-!
# Invariant Measure Lifting and Bowen Markov Coding Assembly

Given the purely geometric and topological data of a Bowen Markov suspension coding
(`PaperLib.Dynamics.GeometricBowenCoding`) of a continuous flow `g` on `Λ ⊆ M`, this module lifts
flow-invariant probability measures to the symbolic base and bridges between
`PaperLib.Dynamics.GeometricBowenCoding` and `PaperLib.Dynamics.IsBowenMarkovCoding`:

1. **Invariant-measure lifting**: lifts any `g`-invariant Borel probability measure `μ` supported
   on `Λ` to a `σ`-invariant probability measure `νHat` on `TwoSidedMarkovSpace T` with
   `pushforwardFlowMeasure roof proj νHat = μ`, using Riesz positive linear extension
   (`riesz_extension`), dyadic Cesàro ultrafilter limits, Riesz–Markov–Kakutani representation
   (`RealRMK.rieszMeasure`), and `PaperLib.Dynamics.ambrose_kakutani_disintegration`.
2. **Bowen Markov coding assembly and conversion**: promotes
   `PaperLib.Dynamics.GeometricBowenCoding` for a continuous flow `g` satisfying the flow group
   law to `PaperLib.Dynamics.IsBowenMarkovCoding`
   (`PaperLib.Dynamics.isBowenMarkovCoding_of_geometric`), and conversely extracts
   `PaperLib.Dynamics.GeometricBowenCoding`
   (`PaperLib.Dynamics.IsBowenMarkovCoding.toGeometricBowenCoding`) and invariant-measure lifting
   (`PaperLib.Dynamics.IsBowenMarkovCoding.exists_lift_measure`) from any
   `PaperLib.Dynamics.IsBowenMarkovCoding`.

All results are proved `sorry`-free under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main declarations
- `PaperLib.Dynamics.GeometricBowenCoding`
- `PaperLib.Dynamics.bowenBaseProj`
- `PaperLib.Dynamics.exists_lift_measure_of_geometricBowenCoding`
- `PaperLib.Dynamics.isBowenMarkovCoding_of_geometric`
- `PaperLib.Dynamics.IsBowenMarkovCoding.toGeometricBowenCoding`
- `PaperLib.Dynamics.IsBowenMarkovCoding.exists_lift_measure`

## References
- W. Ambrose and S. Kakutani, *Structure and continuity of measurable flows*, Duke Math. J. 9
  (1942), 25–42.
- R. Bowen, *Symbolic dynamics for hyperbolic flows*, Amer. J. Math. 95 (1973), 429–460.
- R. Bowen and D. Ruelle, *The ergodic theory of Axiom A flows*, Invent. Math. 29 (1975), 181–202.
-/

open BoundedContinuousFunction CompactlySupportedContinuousMap Dynamics Filter MeasureTheory Set
open scoped BoundedContinuousFunction CompactlySupported ENNReal Topology

namespace PaperLib.Dynamics

/-! ### Geometric Bowen Coding Data -/

section GeometricData

variable {ι M : Type*} [Fintype ι] [DecidableEq ι] [TopologicalSpace ι] [MetricSpace M]

/-- Geometric and topological data of a Bowen Markov suspension coding of a flow `g` on `Λ ⊆ M`,
comprising all geometric, topological, and coding clauses of
`PaperLib.Dynamics.IsBowenMarkovCoding` except the continuous flow group axioms (`continuous_flow`,
`flow_zero`, `flow_add`) and the alphabet/ambient measurability typeclasses (`MeasurableSpace`,
`MeasurableSingletonClass`). -/
public structure GeometricBowenCoding (g : ℝ → M → M) (Λ : Set M) (T : ι → ι → Prop)
    (roof : TwoSidedMarkovSpace T → ℝ) (τMin τMax ρ₀ Cπ Lf : ℝ) (K : ℕ)
    (proj : TwoSidedMarkovSpace T × ℝ → M) : Prop where
  isPrimitive : (Matrix.transitionMatrix ℝ T).IsPrimitive
  nonempty : Nonempty (TwoSidedMarkovSpace T)
  τMin_pos : 0 < τMin
  τMin_le_τMax : τMin ≤ τMax
  roof_bounds : ∀ w, τMin ≤ roof w ∧ roof w ≤ τMax
  ρ₀_pos : 0 < ρ₀
  ρ₀_lt_one : ρ₀ < 1
  isTwoSidedHolder_roof : IsTwoSidedHolder ρ₀ roof
  continuous_proj : Continuous proj
  image_specialPhaseSpace : proj '' specialPhaseSpace roof = Λ
  K_pos : 0 < K
  fiber_encard_le : ∀ y ∈ Λ, Set.encard {p : TwoSidedMarkovSpace T × ℝ |
    p ∈ specialPhaseSpace roof ∧ proj p = y} ≤ K
  semiconj_specialSemiflow : ∀ t : ℝ, 0 ≤ t → ∀ p ∈ specialPhaseSpace roof,
    proj (specialSemiflow (twoSidedMarkovShift T) roof t p) = g t (proj p)
  proj_eq_flow : ∀ w : TwoSidedMarkovSpace T, ∀ s ∈ Set.Icc (0 : ℝ) τMax,
    proj (w, s) = g s (proj (w, 0))
  Cπ_pos : 0 < Cπ
  dist_proj_zero_le : ∀ n : ℕ, ∀ w₁ w₂ : TwoSidedMarkovSpace T, TwoSidedAgreesUpTo n w₁ w₂ →
    dist (proj (w₁, 0)) (proj (w₂, 0)) ≤ Cπ * ρ₀ ^ n
  Lf_pos : 0 < Lf
  dist_flow_le : ∀ s ∈ Set.Icc (0 : ℝ) τMax, ∀ x ∈ Λ, ∀ y ∈ Λ,
    dist (g s x) (g s y) ≤ Lf * dist x y

variable {g : ℝ → M → M} {Λ : Set M} {T : ι → ι → Prop}
  {roof : TwoSidedMarkovSpace T → ℝ} {τMin τMax ρ₀ Cπ Lf : ℝ} {K : ℕ}
  {proj : TwoSidedMarkovSpace T × ℝ → M}

/-- Strict positivity of the roof function in a geometric Bowen coding. -/
public lemma GeometricBowenCoding.roof_pos
    (h : GeometricBowenCoding g Λ T roof τMin τMax ρ₀ Cπ Lf K proj)
    (w : TwoSidedMarkovSpace T) : 0 < roof w :=
  h.τMin_pos.trans_le (h.roof_bounds w).1

/-- Nonnegativity of the roof function in a geometric Bowen coding. -/
public lemma GeometricBowenCoding.roof_nonneg
    (h : GeometricBowenCoding g Λ T roof τMin τMax ρ₀ Cπ Lf K proj)
    (w : TwoSidedMarkovSpace T) : 0 ≤ roof w :=
  (h.roof_pos w).le

/-- Seam identification `proj (w, roof w) = proj (σ w, 0)` for a geometric Bowen coding. -/
public lemma GeometricBowenCoding.proj_roof_eq
    (h : GeometricBowenCoding g Λ T roof τMin τMax ρ₀ Cπ Lf K proj)
    (w : TwoSidedMarkovSpace T) :
    proj (w, roof w) = proj (twoSidedMarkovShift T w, 0) := by
  have h1 : proj (w, roof w) = g (roof w) (proj (w, 0)) :=
    h.proj_eq_flow w (roof w) ⟨h.roof_nonneg w, (h.roof_bounds w).2⟩
  have h2 := h.semiconj_specialSemiflow (roof w) (h.roof_nonneg w) (w, 0)
    ⟨le_rfl, h.roof_pos w⟩
  have hlap : lapCount (twoSidedMarkovShift T) roof w (0 + roof w) = 1 := by
    rw [zero_add, lapCount_eq_one_iff_of_nonneg (twoSidedMarkovShift T) h.τMin_pos
      (fun y ↦ (h.roof_bounds y).1) w (h.roof_nonneg w)]
    exact ⟨le_rfl, by linarith [h.roof_pos (twoSidedMarkovShift T w)]⟩
  have hsf : specialSemiflow (twoSidedMarkovShift T) roof (roof w) (w, 0) =
      (twoSidedMarkovShift T w, 0) := by
    rw [specialSemiflow_def, hlap, birkhoffSum_one_apply, Function.iterate_one, zero_add, sub_self]
  rw [hsf] at h2
  exact h1.trans h2.symm

end GeometricData

/-- Base-section projection `w ↦ proj (w, 0)` of a Bowen suspension coding. -/
@[expose] public def bowenBaseProj {ι M : Type*} {T : ι → ι → Prop}
    (proj : TwoSidedMarkovSpace T × ℝ → M) (w : TwoSidedMarkovSpace T) : M :=
  proj (w, 0)

/-- Evaluation of `bowenBaseProj`. -/
@[simp] public lemma bowenBaseProj_apply {ι M : Type*} {T : ι → ι → Prop}
    (proj : TwoSidedMarkovSpace T × ℝ → M) (w : TwoSidedMarkovSpace T) :
    bowenBaseProj proj w = proj (w, 0) := rfl

/-! ### Invariant Measure Lifting and Full Bowen Coding Assembly -/

section MeasureLiftingMain

variable {ι M : Type*} [Fintype ι] [DecidableEq ι] [TopologicalSpace ι] [DiscreteTopology ι]
  [MeasurableSpace ι] [MeasurableSingletonClass ι] [MetricSpace M] [MeasurableSpace M]
  [BorelSpace M] {g : ℝ → M → M} {Λ : Set M} {T : ι → ι → Prop}
  {roof : TwoSidedMarkovSpace T → ℝ} {τMin τMax ρ₀ Cπ Lf : ℝ} {K : ℕ}
  {proj : TwoSidedMarkovSpace T × ℝ → M}

/-- **Invariant-Measure Lifting for Geometric Bowen Codings**: given a continuous flow `g` on `M`
with geometric Bowen Markov coding `(T, roof, proj)` on `Λ`, every `g`-invariant Borel probability
measure `μ` on `M` with `μ Λᶜ = 0` lifts to a `twoSidedMarkovShift T`-invariant Borel probability
measure `νHat` such that `pushforwardFlowMeasure roof proj νHat = μ`. -/
public theorem exists_lift_measure_of_geometricBowenCoding
    (h : GeometricBowenCoding g Λ T roof τMin τMax ρ₀ Cπ Lf K proj)
    (hg_cont : ∀ t : ℝ, Continuous (g t))
    {μ : Measure M} [IsProbabilityMeasure μ]
    (hinv : ∀ t : ℝ, MeasurePreserving (g t) μ μ) (hsupp : μ Λᶜ = 0) :
    ∃ νHat : Measure (TwoSidedMarkovSpace T), IsProbabilityMeasure νHat ∧
      MeasurePreserving (twoSidedMarkovShift T) νHat νHat ∧
      pushforwardFlowMeasure roof proj νHat = μ := by
  have : BorelSpace ι :=
    ⟨(eq_top_iff.mpr fun s _ ↦ (Set.toFinite s).measurableSet).trans
      borel_eq_top_of_discrete.symm⟩
  let σ := twoSidedMarkovShift T
  have hlo : ∀ w, τMin ≤ roof w := fun w ↦ (h.roof_bounds w).1
  have hpos : ∀ w, 0 < roof w := h.roof_pos
  have hroof_cont : Continuous roof := h.isTwoSidedHolder_roof.continuous h.ρ₀_lt_one
  have hroof_meas : Measurable roof := hroof_cont.measurable
  let q : TwoSidedMarkovSpace T × SuspUnitIcc → M := fun z ↦ proj (z.1, z.2.1 * roof z.1)
  have hq_cont : Continuous q :=
    h.continuous_proj.comp (continuous_fst.prodMk
      ((continuous_subtype_val.comp continuous_snd).mul (hroof_cont.comp continuous_fst)))
  have hq_eq_unit : ∀ z : TwoSidedMarkovSpace T × SuspUnitIcc,
      q z = proj (unitToSpecial T roof z) := fun z ↦ by
    rw [unitToSpecial_apply]
    dsimp only [q]
    split_ifs with hlt
    · rfl
    · have hz1 : z.2.1 = 1 := le_antisymm z.2.2.2 (le_of_not_gt hlt)
      rw [hz1, one_mul, h.proj_roof_eq z.1]
  have hq_surj : ∀ x ∈ Λ, ∃ z : TwoSidedMarkovSpace T × SuspUnitIcc, q z = x := by
    intro x hx
    rw [← h.image_specialPhaseSpace] at hx
    obtain ⟨⟨w, s⟩, ⟨hs0, hsr⟩, rfl⟩ := hx
    have hdiv : s / roof w ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨div_nonneg hs0 (hpos w).le, (div_le_one (hpos w)).mpr hsr.le⟩
    exact ⟨(w, ⟨s / roof w, hdiv⟩), by
      dsimp only [q]; rw [div_mul_cancel₀ s (hpos w).ne']⟩
  -- Pullback map `pull : (M →ᵇ ℝ) →ₗ[ℝ] suspSubmodule T`.
  let pull : (M →ᵇ ℝ) →ₗ[ℝ] suspSubmodule T :=
    { toFun := fun φ ↦ ⟨⟨fun z ↦ φ (q z), φ.continuous.comp hq_cont⟩, fun w ↦ by
        simp only [ContinuousMap.coe_mk, q, one_mul, zero_mul, h.proj_roof_eq w]⟩
      map_add' := fun φ ψ ↦ Subtype.ext (ContinuousMap.ext fun _ ↦ rfl)
      map_smul' := fun c φ ↦ Subtype.ext (ContinuousMap.ext fun _ ↦ rfl) }
  have hpull_apply : ∀ (φ : M →ᵇ ℝ) (z : TwoSidedMarkovSpace T × SuspUnitIcc),
      (pull φ).1 z = φ (q z) := fun _ _ ↦ rfl
  have hpull_koop : ∀ (t : ℝ) (ht : 0 ≤ t) (φ : M →ᵇ ℝ),
      koopmanOp hroof_cont h.τMin_pos hlo ht (pull φ) =
        pull (φ.compContinuous ⟨g t, hg_cont t⟩) := by
    intro t ht φ
    apply Subtype.ext; apply ContinuousMap.ext; intro z
    rw [koopmanOp_apply, koopmanFun_apply, evalSpecial_apply, hpull_apply, hpull_apply]
    let p := unitToSpecial T roof z
    have hp : p ∈ specialPhaseSpace roof := unitToSpecial_mem_specialPhaseSpace hpos z
    let p' := specialSemiflow σ roof t p
    have hp' : p' ∈ specialPhaseSpace roof :=
      specialSemiflow_mem_specialPhaseSpace σ h.τMin_pos hlo ht hp
    have hcl : (suspClamp (p'.2 / roof p'.1)).1 = p'.2 / roof p'.1 :=
      suspClamp_val_of_mem ⟨div_nonneg hp'.1 (hpos p'.1).le, (div_le_one (hpos p'.1)).mpr hp'.2.le⟩
    change φ (proj (p'.1, (suspClamp (p'.2 / roof p'.1)).1 * roof p'.1)) = φ (g t (q z))
    rw [hcl, div_mul_cancel₀ p'.2 (hpos p'.1).ne', h.semiconj_specialSemiflow t ht p hp,
      ← hq_eq_unit z]
  -- Step 1: Riesz positive linear extension `L₀ : suspSubmodule T →ₗ[ℝ] ℝ` lifting `μ`.
  let coneSusp : PointedCone ℝ (suspSubmodule T) :=
    { carrier := {f | ∀ z, 0 ≤ f.1 z}
      zero_mem' := fun _ ↦ le_rfl
      add_mem' := fun hf hg z ↦ add_nonneg (hf z) (hg z)
      smul_mem' := fun hc _ hf z ↦ mul_nonneg hc.2 (hf z) }
  have hint_eq_of_pull_eq : ∀ {φ₁ φ₂ : M →ᵇ ℝ}, pull φ₁ = pull φ₂ →
      ∫ x, φ₁ x ∂μ = ∫ x, φ₂ x ∂μ := by
    intro φ₁ φ₂ hEq
    refine integral_congr_ae ((ae_iff.mpr hsupp).mono fun x hx ↦ ?_)
    have hxΛ : x ∈ Λ := by simpa using hx
    obtain ⟨z, rfl⟩ := hq_surj x hxΛ
    exact congrArg (fun f : suspSubmodule T ↦ f.1 z) hEq
  let domS : Submodule ℝ (suspSubmodule T) := LinearMap.range pull
  let F₀ : domS →ₗ[ℝ] ℝ :=
    { toFun := fun f ↦ ∫ x, (f.2.choose) x ∂μ
      map_add' := fun f₁ f₂ ↦ by
        have hEq : pull (f₁.2.choose + f₂.2.choose) = pull (f₁ + f₂).2.choose := by
          rw [map_add, f₁.2.choose_spec, f₂.2.choose_spec, (f₁ + f₂).2.choose_spec]; rfl
        rw [← hint_eq_of_pull_eq hEq]
        exact integral_add (f₁.2.choose.integrable (μ := μ)) (f₂.2.choose.integrable (μ := μ))
      map_smul' := fun c f ↦ by
        have hEq : pull (c • f.2.choose) = pull (c • f).2.choose := by
          rw [map_smul, f.2.choose_spec, (c • f).2.choose_spec]; rfl
        rw [← hint_eq_of_pull_eq hEq]
        simpa using integral_smul c (fun x ↦ f.2.choose x) }
  have hF₀_pull : ∀ φ : M →ᵇ ℝ, F₀ ⟨pull φ, ⟨φ, rfl⟩⟩ = ∫ x, φ x ∂μ := fun φ ↦
    hint_eq_of_pull_eq (Exists.choose_spec (⟨φ, rfl⟩ : ∃ ψ, pull ψ = pull φ))
  have hF₀_nonneg : ∀ f : domS, (f : suspSubmodule T) ∈ coneSusp → 0 ≤ F₀ f := by
    rintro ⟨f, φ, rfl⟩ hf
    rw [hF₀_pull φ]
    refine integral_nonneg_of_ae ((ae_iff.mpr hsupp).mono fun x hx ↦ ?_)
    have hxΛ : x ∈ Λ := by simpa using hx
    obtain ⟨z, rfl⟩ := hq_surj x hxΛ
    exact hf z
  have hF₀_dense : ∀ y : suspSubmodule T, ∃ x : domS, (x : suspSubmodule T) + y ∈ coneSusp := by
    intro y
    let C : ℝ := ‖BoundedContinuousFunction.mkOfCompact y.1‖
    refine ⟨⟨pull (BoundedContinuousFunction.const M C), ⟨_, rfl⟩⟩, fun z ↦ ?_⟩
    have hnorm : |y.1 z| ≤ C := by
      simpa [C] using BoundedContinuousFunction.norm_coe_le_norm
        (BoundedContinuousFunction.mkOfCompact y.1) z
    have := neg_abs_le (y.1 z)
    change C + y.1 z ≥ 0
    linarith
  obtain ⟨L₀, hL₀_ext, hL₀_nonneg⟩ := riesz_extension coneSusp ⟨domS, F₀⟩ hF₀_nonneg hF₀_dense
  have hL₀_pull : ∀ φ : M →ᵇ ℝ, L₀ (pull φ) = ∫ x, φ x ∂μ := fun φ ↦ by
    simpa [LinearPMap.mk_apply] using (hL₀_ext ⟨pull φ, ⟨φ, rfl⟩⟩).trans (hF₀_pull φ)
  have hL₀_const : ∀ c : ℝ, L₀ ⟨ContinuousMap.const _ c, const_mem_suspSubmodule T c⟩ = c := by
    intro c
    have heq : (⟨ContinuousMap.const _ c, const_mem_suspSubmodule T c⟩ : suspSubmodule T) =
        pull (BoundedContinuousFunction.const M c) := Subtype.ext (ContinuousMap.ext fun _ ↦ rfl)
    rw [heq, hL₀_pull]
    simp [probReal_univ]
  have hL₀_abs_le : ∀ (f : suspSubmodule T) (C : ℝ), (∀ z, |f.1 z| ≤ C) → |L₀ f| ≤ C := by
    intro f C hC
    let cF : suspSubmodule T := ⟨ContinuousMap.const _ C, const_mem_suspSubmodule T C⟩
    have h1 : 0 ≤ L₀ (cF - f) := hL₀_nonneg _ fun z ↦ by
      have := (abs_le.mp (hC z)).2; change 0 ≤ C - f.1 z; linarith
    have h2 : 0 ≤ L₀ (cF + f) := hL₀_nonneg _ fun z ↦ by
      have := (abs_le.mp (hC z)).1; change 0 ≤ C + f.1 z; linarith
    rw [map_sub, hL₀_const C] at h1
    rw [map_add, hL₀_const C] at h2
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  -- Step 2: Dyadic Cesàro averages + ultrafilter limit `L : suspSubmodule T →ₗ[ℝ] ℝ`.
  let U := fun (t : ℝ) (ht : 0 ≤ t) ↦ koopmanOp hroof_cont h.τMin_pos hlo ht
  let Lseq : ℕ → suspSubmodule T → ℝ := fun N f ↦
    (((N + 1) * 2 ^ (N + 1) : ℕ) : ℝ)⁻¹ *
      ∑ j ∈ Finset.range ((N + 1) * 2 ^ (N + 1)),
        L₀ (U ((j : ℝ) / ((2 ^ (N + 1) : ℕ) : ℝ)) (by positivity) f)
  have hLseq_bound : ∀ (f : suspSubmodule T) (N : ℕ),
      Lseq N f ∈ Set.Icc (-‖BoundedContinuousFunction.mkOfCompact f.1‖)
        ‖BoundedContinuousFunction.mkOfCompact f.1‖ := by
    intro f N
    set C := ‖BoundedContinuousFunction.mkOfCompact f.1‖
    have hM_pos : (0 : ℝ) < (((N + 1) * 2 ^ (N + 1) : ℕ) : ℝ) := by positivity
    rw [Set.mem_Icc, ← abs_le]
    dsimp only [Lseq]
    rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr hM_pos.le)]
    calc (((N + 1) * 2 ^ (N + 1) : ℕ) : ℝ)⁻¹ *
          |∑ j ∈ Finset.range ((N + 1) * 2 ^ (N + 1)),
            L₀ (U ((j : ℝ) / ((2 ^ (N + 1) : ℕ) : ℝ)) (by positivity) f)|
        ≤ (((N + 1) * 2 ^ (N + 1) : ℕ) : ℝ)⁻¹ *
            ∑ j ∈ Finset.range ((N + 1) * 2 ^ (N + 1)), C := by
          gcongr
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
          exact hL₀_abs_le _ C fun z ↦ by
            rw [koopmanOp_apply, koopmanFun_apply, evalSpecial_apply]
            exact BoundedContinuousFunction.norm_coe_le_norm
              (BoundedContinuousFunction.mkOfCompact f.1) _
      _ = C := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul,
            inv_mul_cancel_left₀ hM_pos.ne']
  let 𝒰 : Ultrafilter ℕ := Ultrafilter.of atTop
  have h𝒰_le : (𝒰 : Filter ℕ) ≤ atTop := Ultrafilter.of_le atTop
  have hL_lim_exists : ∀ f : suspSubmodule T,
      ∃ y : ℝ, Tendsto (fun N ↦ Lseq N f) (𝒰 : Filter ℕ) (𝓝 y) := by
    intro f
    set C := ‖BoundedContinuousFunction.mkOfCompact f.1‖
    have hmem : Set.Icc (-C) C ∈ (Ultrafilter.map (fun N ↦ Lseq N f) 𝒰 : Filter ℝ) :=
      Filter.mem_map.mpr (Filter.Eventually.of_forall fun N ↦ hLseq_bound f N)
    obtain ⟨y, _, hy⟩ := (isCompact_Icc (a := -C) (b := C)).ultrafilter_le_nhds' _ hmem
    exact ⟨y, hy⟩
  let Lfun : suspSubmodule T → ℝ := fun f ↦ (hL_lim_exists f).choose
  have hL_tendsto : ∀ f : suspSubmodule T,
      Tendsto (fun N ↦ Lseq N f) (𝒰 : Filter ℕ) (𝓝 (Lfun f)) :=
    fun f ↦ (hL_lim_exists f).choose_spec
  let L : suspSubmodule T →ₗ[ℝ] ℝ :=
    { toFun := Lfun
      map_add' := fun f₁ f₂ ↦ by
        have h1 := (hL_tendsto f₁).add (hL_tendsto f₂)
        have h2 : (fun N ↦ Lseq N (f₁ + f₂)) = fun N ↦ Lseq N f₁ + Lseq N f₂ := by
          ext N; dsimp only [Lseq]
          simp only [map_add, Finset.sum_add_distrib, mul_add]
        rw [← h2] at h1
        exact tendsto_nhds_unique (hL_tendsto (f₁ + f₂)) h1
      map_smul' := fun c f ↦ by
        have h1 := (hL_tendsto f).const_mul c
        have h2 : (fun N ↦ Lseq N (c • f)) = fun N ↦ c * Lseq N f := by
          ext N; dsimp only [Lseq]
          simp only [map_smul, smul_eq_mul, ← Finset.mul_sum]
          ring
        rw [← h2] at h1
        exact tendsto_nhds_unique (hL_tendsto (c • f)) h1 }
  have hL_nonneg : ∀ f : suspSubmodule T, f ∈ coneSusp → 0 ≤ L f := by
    intro f hf
    refine ge_of_tendsto' (hL_tendsto f) fun N ↦ ?_
    dsimp only [Lseq]
    refine mul_nonneg (by positivity) (Finset.sum_nonneg fun j _ ↦ ?_)
    exact hL₀_nonneg _ fun z ↦ by
      rw [koopmanOp_apply, koopmanFun_apply, evalSpecial_apply]
      exact hf _
  have hL_pull : ∀ φ : M →ᵇ ℝ, L (pull φ) = ∫ x, φ x ∂μ := by
    intro φ
    have hconst : ∀ N : ℕ, Lseq N (pull φ) = ∫ x, φ x ∂μ := by
      intro N
      dsimp only [Lseq]
      have hterm : ∀ j : ℕ, L₀ (U ((j : ℝ) / ((2 ^ (N + 1) : ℕ) : ℝ)) (by positivity) (pull φ)) =
          ∫ x, φ x ∂μ := fun j ↦ by
        rw [hpull_koop _ (by positivity) φ, hL₀_pull]
        change ∫ x, φ (g _ x) ∂μ = ∫ x, φ x ∂μ
        rw [← integral_map (hinv _).measurable.aemeasurable φ.continuous.aestronglyMeasurable,
          (hinv _).map_eq]
      simp_rw [hterm]
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      have hM_ne : (((N + 1) * 2 ^ (N + 1) : ℕ) : ℝ) ≠ 0 := by positivity
      exact inv_mul_cancel_left₀ hM_ne _
    have ht : Tendsto (fun N ↦ Lseq N (pull φ)) (𝒰 : Filter ℕ) (𝓝 (∫ x, φ x ∂μ)) := by
      simp_rw [hconst]; exact tendsto_const_nhds
    exact tendsto_nhds_unique (hL_tendsto (pull φ)) ht
  have hL_const : ∀ c : ℝ, L ⟨ContinuousMap.const _ c, const_mem_suspSubmodule T c⟩ = c := by
    intro c
    have heq : (⟨ContinuousMap.const _ c, const_mem_suspSubmodule T c⟩ : suspSubmodule T) =
        pull (BoundedContinuousFunction.const M c) := Subtype.ext (ContinuousMap.ext fun _ ↦ rfl)
    rw [heq, hL_pull]
    simp [probReal_univ]
  have hL_abs_le : ∀ (f : suspSubmodule T) (C : ℝ), (∀ z, |f.1 z| ≤ C) → |L f| ≤ C := by
    intro f C hC
    let cF : suspSubmodule T := ⟨ContinuousMap.const _ C, const_mem_suspSubmodule T C⟩
    have h1 : 0 ≤ L (cF - f) := hL_nonneg _ fun z ↦ by
      have := (abs_le.mp (hC z)).2; change 0 ≤ C - f.1 z; linarith
    have h2 : 0 ≤ L (cF + f) := hL_nonneg _ fun z ↦ by
      have := (abs_le.mp (hC z)).1; change 0 ≤ C + f.1 z; linarith
    rw [map_sub, hL_const C] at h1
    rw [map_add, hL_const C] at h2
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  -- Step 3: Dyadic `U`-invariance of `L`, extended to all `t ≥ 0` by uniform continuity.
  have hL_dyadic : ∀ (a b : ℕ) (f : suspSubmodule T),
      L (U ((a : ℝ) / ((2 ^ b : ℕ) : ℝ)) (by positivity) f) = L f := by
    intro a b f
    set t : ℝ := (a : ℝ) / ((2 ^ b : ℕ) : ℝ)
    have ht0 : 0 ≤ t := by positivity
    set C := ‖BoundedContinuousFunction.mkOfCompact f.1‖
    have hdiff_tendsto : Tendsto (fun N ↦ Lseq N (U t ht0 f) - Lseq N f) atTop (𝓝 0) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨N₀, hN₀⟩ := exists_nat_gt (2 * (a : ℝ) * C / ε)
      refine ⟨max b N₀, fun N hN ↦ ?_⟩
      have hbN : b ≤ N + 1 := (le_max_left b N₀).trans (hN.trans (Nat.le_succ N))
      have hN₀N : N₀ ≤ N := (le_max_right b N₀).trans hN
      let s : ℕ := a * 2 ^ (N + 1 - b)
      let M : ℕ := (N + 1) * 2 ^ (N + 1)
      have hM_pos : (0 : ℝ) < (M : ℝ) := by positivity
      let gN : ℕ → ℝ := fun j ↦
        L₀ (U ((j : ℝ) / ((2 ^ (N + 1) : ℕ) : ℝ)) (by positivity) f)
      have hgN_bound : ∀ j, |gN j| ≤ C := fun j ↦
        hL₀_abs_le _ C fun z ↦ by
          rw [koopmanOp_apply, koopmanFun_apply, evalSpecial_apply]
          exact BoundedContinuousFunction.norm_coe_le_norm
            (BoundedContinuousFunction.mkOfCompact f.1) _
      have hshift : ∀ j : ℕ,
          L₀ (U ((j : ℝ) / ((2 ^ (N + 1) : ℕ) : ℝ)) (by positivity) (U t ht0 f)) =
            gN (j + s) := by
        intro j
        rw [koopmanOp_add hroof_cont h.τMin_pos hlo]
        congr 1
        have hteq : (j : ℝ) / ((2 ^ (N + 1) : ℕ) : ℝ) + t =
            ((j + s : ℕ) : ℝ) / ((2 ^ (N + 1) : ℕ) : ℝ) := by
          dsimp only [t, s]
          have hpowR : (2 : ℝ) ^ b * (2 : ℝ) ^ (N + 1 - b) = (2 : ℝ) ^ (N + 1) := by
            rw [← pow_add, Nat.add_sub_cancel' hbN]
          have h2b_ne : (2 : ℝ) ^ b ≠ 0 := by positivity
          have h2N_ne : (2 : ℝ) ^ (N + 1) ≠ 0 := by positivity
          push_cast
          field_simp [h2b_ne, h2N_ne]
          rw [← hpowR]; ring
        apply Subtype.ext; apply ContinuousMap.ext; intro z
        dsimp only [U]
        rw [koopmanOp_apply, koopmanOp_apply, hteq]
      have hsum_diff :
          ∑ j ∈ Finset.range M, gN (j + s) - ∑ j ∈ Finset.range M, gN j =
            ∑ j ∈ Finset.range s, gN (j + M) - ∑ j ∈ Finset.range s, gN j := by
        have h1 : ∑ j ∈ Finset.range (M + s), gN j =
            ∑ j ∈ Finset.range M, gN j + ∑ j ∈ Finset.range s, gN (j + M) := by
          rw [Finset.sum_range_add]
          congr 1; exact Finset.sum_congr rfl fun j _ ↦ by rw [add_comm]
        have h2 : ∑ j ∈ Finset.range (s + M), gN j =
            ∑ j ∈ Finset.range s, gN j + ∑ j ∈ Finset.range M, gN (j + s) := by
          rw [Finset.sum_range_add]
          congr 1; exact Finset.sum_congr rfl fun j _ ↦ by rw [add_comm]
        rw [add_comm s M] at h2
        linarith
      have hcalc : |Lseq N (U t ht0 f) - Lseq N f| ≤ 2 * (s : ℝ) * C / (M : ℝ) := by
        dsimp only [Lseq]
        simp_rw [hshift]
        rw [← mul_sub, hsum_diff, abs_mul, abs_of_nonneg (inv_nonneg.mpr hM_pos.le),
          inv_mul_eq_div]
        refine div_le_div_of_nonneg_right ?_ hM_pos.le
        calc |∑ j ∈ Finset.range s, gN (j + M) - ∑ j ∈ Finset.range s, gN j|
            ≤ |∑ j ∈ Finset.range s, gN (j + M)| + |∑ j ∈ Finset.range s, gN j| :=
              abs_sub _ _
          _ ≤ ∑ j ∈ Finset.range s, |gN (j + M)| + ∑ j ∈ Finset.range s, |gN j| :=
              add_le_add (Finset.abs_sum_le_sum_abs _ _) (Finset.abs_sum_le_sum_abs _ _)
          _ ≤ ∑ _j ∈ Finset.range s, C + ∑ _j ∈ Finset.range s, C :=
              add_le_add (Finset.sum_le_sum fun j _ ↦ hgN_bound _)
                (Finset.sum_le_sum fun j _ ↦ hgN_bound _)
          _ = 2 * (s : ℝ) * C := by simp; ring
      have hrat : (s : ℝ) / (M : ℝ) ≤ (a : ℝ) / ((N + 1 : ℕ) : ℝ) := by
        dsimp only [s, M]
        have hpow : 2 ^ (N + 1 - b) ≤ 2 ^ (N + 1) :=
          Nat.pow_le_pow_right (by norm_num) (Nat.sub_le _ _)
        push_cast
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        have hpowR : ((2 : ℝ) ^ (N + 1 - b)) ≤ (2 : ℝ) ^ (N + 1) := by exact_mod_cast hpow
        nlinarith [show (0 : ℝ) ≤ (a : ℝ) * ((N : ℝ) + 1) by positivity]
      rw [Real.dist_eq, sub_zero]
      calc |Lseq N (U t ht0 f) - Lseq N f|
          ≤ 2 * (s : ℝ) * C / (M : ℝ) := hcalc
        _ = 2 * C * ((s : ℝ) / (M : ℝ)) := by ring
        _ ≤ 2 * C * ((a : ℝ) / ((N + 1 : ℕ) : ℝ)) :=
            mul_le_mul_of_nonneg_left hrat (by positivity)
        _ = 2 * (a : ℝ) * C / ((N + 1 : ℕ) : ℝ) := by ring
        _ < ε := by
            rw [div_lt_iff₀ (by positivity)]
            have h1 := (div_lt_iff₀ hε).mp hN₀
            have h2 : (N₀ : ℝ) < ((N + 1 : ℕ) : ℝ) := by
              have : (N₀ : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr hN₀N
              push_cast; linarith
            nlinarith
    have h1 := (hL_tendsto (U t ht0 f)).sub (hL_tendsto f)
    have h2 : Tendsto (fun N ↦ Lseq N (U t ht0 f) - Lseq N f) (𝒰 : Filter ℕ) (𝓝 0) :=
      hdiff_tendsto.mono_left h𝒰_le
    exact sub_eq_zero.mp (tendsto_nhds_unique h1 h2)
  have hL_inv : ∀ (t : ℝ) (ht : 0 ≤ t) (f : suspSubmodule T), L (U t ht f) = L f := by
    intro t ht f
    by_contra hne
    have hε : 0 < |L (U t ht f) - L f| := abs_pos.mpr (sub_ne_zero.mpr hne)
    obtain ⟨δ, hδ_pos, hδ⟩ := koopmanFun_uniform_small h.τMin_pos hlo f (half_pos hε)
    obtain ⟨b, hb⟩ := exists_nat_gt (1 / δ)
    have h2b_gt : 1 / δ < ((2 ^ b : ℕ) : ℝ) := by
      have hlt : b < 2 ^ b := Nat.lt_two_pow_self
      exact hb.trans (Nat.cast_lt.mpr hlt)
    have h2b_pos : (0 : ℝ) < ((2 ^ b : ℕ) : ℝ) := by positivity
    have hstep_lt : ((2 ^ b : ℕ) : ℝ)⁻¹ < δ := by
      rw [inv_eq_one_div, div_lt_iff₀ h2b_pos]
      have := (div_lt_iff₀ hδ_pos).mp h2b_gt
      linarith
    let a : ℕ := ⌊t * ((2 ^ b : ℕ) : ℝ)⌋₊
    let d : ℝ := (a : ℝ) / ((2 ^ b : ℕ) : ℝ)
    have hd_nn : 0 ≤ d := by positivity
    have hd_le : d ≤ t := (div_le_iff₀ h2b_pos).mpr (Nat.floor_le (mul_nonneg ht h2b_pos.le))
    have ht_sub_lt : t - d < δ := by
      have hlt := Nat.lt_floor_add_one (t * ((2 ^ b : ℕ) : ℝ))
      have h1 : t < d + ((2 ^ b : ℕ) : ℝ)⁻¹ := by
        dsimp only [d]
        have hadd : (a : ℝ) / ((2 ^ b : ℕ) : ℝ) + ((2 ^ b : ℕ) : ℝ)⁻¹ =
            ((a : ℝ) + 1) / ((2 ^ b : ℕ) : ℝ) := by field_simp
        rw [hadd, lt_div_iff₀ h2b_pos]
        exact hlt
      linarith
    have hdiff_le : |L (U t ht f) - L (U d hd_nn f)| ≤ |L (U t ht f) - L f| / 2 := by
      have hdecomp : U t ht f - U d hd_nn f =
          U d hd_nn (U (t - d) (sub_nonneg.mpr hd_le) f - f) := by
        rw [map_sub, koopmanOp_add hroof_cont h.τMin_pos hlo]
        congr 1
        apply Subtype.ext; apply ContinuousMap.ext; intro z
        dsimp only [U]
        rw [koopmanOp_apply, koopmanOp_apply, add_sub_cancel]
      rw [← map_sub, hdecomp]
      refine hL_abs_le _ _ fun z ↦ ?_
      rw [koopmanOp_apply, koopmanFun_apply, evalSpecial_apply]
      change |(U (t - d) (sub_nonneg.mpr hd_le) f).1 _ - f.1 _| ≤ _
      dsimp only [U]
      rw [koopmanOp_apply]
      exact hδ (t - d) (sub_nonneg.mpr hd_le) ht_sub_lt _
    rw [hL_dyadic a b f] at hdiff_le
    linarith
  -- Step 4: Extend `L` from `suspSubmodule T` to `C(X × [0, 1], ℝ)` and apply RMK.
  let Ksp := TwoSidedMarkovSpace T × SuspUnitIcc
  let coneK : PointedCone ℝ C(Ksp, ℝ) :=
    { carrier := {f | ∀ z, 0 ≤ f z}
      zero_mem' := fun _ ↦ le_rfl
      add_mem' := fun hf hg z ↦ add_nonneg (hf z) (hg z)
      smul_mem' := fun hc _ hf z ↦ mul_nonneg hc.2 (hf z) }
  have hL_dense_K : ∀ y : C(Ksp, ℝ), ∃ x : suspSubmodule T, (x : C(Ksp, ℝ)) + y ∈ coneK := by
    intro y
    let C : ℝ := ‖BoundedContinuousFunction.mkOfCompact y‖
    refine ⟨⟨ContinuousMap.const Ksp C, const_mem_suspSubmodule T C⟩, fun z ↦ ?_⟩
    have hnorm : |y z| ≤ C := by
      simpa [C] using BoundedContinuousFunction.norm_coe_le_norm
        (BoundedContinuousFunction.mkOfCompact y) z
    have := neg_abs_le (y z)
    change C + y z ≥ 0
    linarith
  obtain ⟨LK, hLK_ext, hLK_nonneg⟩ := riesz_extension coneK ⟨suspSubmodule T, L⟩
    (fun f hf ↦ hL_nonneg f hf) hL_dense_K
  let ΛRMK : C_c(Ksp, ℝ) →ₚ[ℝ] ℝ :=
    { toFun := fun f ↦ LK f.toContinuousMap
      map_add' := fun f₁ f₂ ↦ LK.map_add f₁.toContinuousMap f₂.toContinuousMap
      map_smul' := fun c f ↦ LK.map_smul c f.toContinuousMap
      monotone' := fun f₁ f₂ h12 ↦ by
        have h0 : 0 ≤ LK (f₂.toContinuousMap - f₁.toContinuousMap) :=
          hLK_nonneg _ fun z ↦ sub_nonneg.mpr (h12 z)
        rw [map_sub] at h0
        linarith }
  let mK : Measure Ksp := RealRMK.rieszMeasure ΛRMK
  have hmK_int : ∀ f : C(Ksp, ℝ), ∫ z, f z ∂mK = LK f := fun f ↦
    RealRMK.integral_rieszMeasure ΛRMK ⟨f, HasCompactSupport.of_compactSpace f⟩
  have hmK_prob : IsProbabilityMeasure mK := ⟨by
    have hint := hmK_int (ContinuousMap.const Ksp (1 : ℝ))
    have hLK1 : LK (ContinuousMap.const Ksp (1 : ℝ)) = 1 := by
      have h1 := hLK_ext ⟨ContinuousMap.const Ksp (1 : ℝ), const_mem_suspSubmodule T 1⟩
      exact h1.trans (hL_const 1)
    simp only [ContinuousMap.const_apply, integral_const, measureReal_def, smul_eq_mul, mul_one,
      hLK1] at hint
    exact (ENNReal.toReal_eq_one_iff _).mp hint⟩
  -- Step 5: Push `mK` forward via `unitToSpecial` to `m` on `TwoSidedMarkovSpace T × ℝ`.
  let ιMap := unitToSpecial T roof
  have hι_meas : Measurable ιMap := measurable_unitToSpecial hroof_meas
  let m : Measure (TwoSidedMarkovSpace T × ℝ) := Measure.map ιMap mK
  have hm_prob : IsProbabilityMeasure m :=
    ⟨by rw [Measure.map_apply hι_meas MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  have hm_supp : m (specialPhaseSpace roof)ᶜ = 0 := by
    rw [Measure.map_apply hι_meas (measurableSet_specialPhaseSpace hroof_meas).compl]
    have hpre : ιMap ⁻¹' (specialPhaseSpace roof)ᶜ = ∅ := by
      ext z
      simp only [Set.mem_preimage, Set.mem_compl_iff, Set.mem_empty_iff_false, iff_false, not_not]
      exact unitToSpecial_mem_specialPhaseSpace hpos z
    rw [hpre, measure_empty]
  have hm_int : ∀ f : suspSubmodule T, ∫ p, evalSpecial roof f.1 p ∂m = L f := by
    intro f
    rw [integral_map hι_meas.aemeasurable
      (measurable_evalSpecial hroof_meas f.1).aestronglyMeasurable]
    have hcomp : (fun z ↦ evalSpecial roof f.1 (ιMap z)) = fun z ↦ f.1 z :=
      funext fun z ↦ evalSpecial_unitToSpecial hpos f.2 z
    rw [hcomp, hmK_int f.1]
    exact hLK_ext f
  have hm_inv : ∀ t : ℝ, 0 ≤ t → MeasurePreserving (specialSemiflow σ roof t) m m := by
    intro t ht
    have hΦ_meas : Measurable (specialSemiflow σ roof t) :=
      measurable_specialSemiflow σ.continuous.measurable hroof_meas h.τMin_pos hlo t
    refine ⟨hΦ_meas, ?_⟩
    let m' := Measure.map (specialSemiflow σ roof t) m
    have _ : IsProbabilityMeasure m' :=
      ⟨by rw [Measure.map_apply hΦ_meas MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
    have hm'_supp : m' (specialPhaseSpace roof)ᶜ = 0 := by
      rw [Measure.map_apply hΦ_meas (measurableSet_specialPhaseSpace hroof_meas).compl]
      have hsub : specialSemiflow σ roof t ⁻¹' (specialPhaseSpace roof)ᶜ ⊆
          (specialPhaseSpace roof)ᶜ := fun p hp hpin ↦
        hp (specialSemiflow_mem_specialPhaseSpace σ h.τMin_pos hlo ht hpin)
      exact le_antisymm ((measure_mono hsub).trans hm_supp.le) bot_le
    refine measure_eq_of_forall_integral_evalSpecial_eq hroof_cont h.τMin_pos hlo hm'_supp hm_supp
      fun f hf ↦ ?_
    have hLHS : ∫ p, evalSpecial roof f p ∂m' =
        ∫ z, evalSpecial roof f (specialSemiflow σ roof t (ιMap z)) ∂mK := by
      dsimp only [m']
      rw [integral_map hΦ_meas.aemeasurable
        (measurable_evalSpecial hroof_meas f).aestronglyMeasurable]
      exact integral_map hι_meas.aemeasurable
        ((measurable_evalSpecial hroof_meas f).comp hΦ_meas).aestronglyMeasurable
    rw [hLHS]
    have h1 : ∫ z, evalSpecial roof f (specialSemiflow σ roof t (ιMap z)) ∂mK =
        ∫ z, (U t ht ⟨f, hf⟩).1 z ∂mK := by
      refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
      rw [koopmanOp_apply, koopmanFun_apply]
    have hLK_sub : ∀ g : suspSubmodule T, LK g.1 = L g := fun g ↦ hLK_ext g
    rw [h1, hmK_int, hLK_sub, hL_inv t ht ⟨f, hf⟩, ← hm_int ⟨f, hf⟩]
  have hm_proj : Measure.map proj m = μ := by
    have _ : IsProbabilityMeasure (Measure.map proj m) :=
      ⟨by rw [Measure.map_apply h.continuous_proj.measurable MeasurableSet.univ,
        Set.preimage_univ, measure_univ]⟩
    refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun φ ↦ ?_
    rw [integral_map h.continuous_proj.measurable.aemeasurable φ.continuous.aestronglyMeasurable]
    have hLHS : ∫ x, φ (proj x) ∂m = ∫ z, φ (proj (ιMap z)) ∂mK :=
      integral_map hι_meas.aemeasurable
        (φ.continuous.comp h.continuous_proj).measurable.aestronglyMeasurable
    rw [hLHS]
    have hcomp : (fun z ↦ φ (proj (ιMap z))) = fun z ↦ (pull φ).1 z :=
      funext fun z ↦ by rw [hpull_apply, ← hq_eq_unit z]
    have hLK_sub : ∀ g : suspSubmodule T, LK g.1 = L g := fun g ↦ hLK_ext g
    rw [hcomp, hmK_int, hLK_sub, hL_pull φ]
  -- Step 6: Disintegrate `m` into `suspensionMeasure νHat roof`.
  obtain ⟨νHat, hνHat_prob, hνHat_inv, hνHat_eq⟩ :=
    ambrose_kakutani_disintegration hroof_meas h.τMin_pos h.roof_bounds hm_supp hm_inv
  refine ⟨νHat, hνHat_prob, hνHat_inv, Measure.ext fun s hs ↦ ?_⟩
  rw [pushforwardFlowMeasure_apply h.continuous_proj.measurable νHat hs, hνHat_eq, ← hm_proj,
    Measure.map_apply h.continuous_proj.measurable hs]

omit [BorelSpace M] in
/-- **Complete Bowen Markov Coding Assembly**: promotes geometric Bowen coding data of a continuous
flow `g` on `Λ ⊆ M` (satisfying the flow group law `g 0 = id`, `g (s + t) = g s ∘ g t`) to
`PaperLib.Dynamics.IsBowenMarkovCoding`. -/
public theorem isBowenMarkovCoding_of_geometric
    (h : GeometricBowenCoding g Λ T roof τMin τMax ρ₀ Cπ Lf K proj)
    (hg_cont : ∀ t : ℝ, Continuous (g t))
    (hg_zero : ∀ x : M, g 0 x = x)
    (hg_add : ∀ s t : ℝ, ∀ x : M, g (s + t) x = g s (g t x)) :
    IsBowenMarkovCoding g Λ T roof τMin τMax ρ₀ Cπ Lf K proj :=
  ⟨h.isPrimitive, h.nonempty, h.τMin_pos, h.τMin_le_τMax, h.roof_bounds, h.ρ₀_pos, h.ρ₀_lt_one,
    h.isTwoSidedHolder_roof, hg_cont, hg_zero, hg_add, h.continuous_proj,
    h.image_specialPhaseSpace, h.K_pos, h.fiber_encard_le, h.semiconj_specialSemiflow,
    h.proj_eq_flow, h.Cπ_pos, h.dist_proj_zero_le, h.Lf_pos, h.dist_flow_le⟩

end MeasureLiftingMain

/-- Forget the flow axioms of a `PaperLib.Dynamics.IsBowenMarkovCoding` to obtain a
`PaperLib.Dynamics.GeometricBowenCoding`. -/
public lemma IsBowenMarkovCoding.toGeometricBowenCoding {ι M : Type*}
    [Fintype ι] [DecidableEq ι] [TopologicalSpace ι] [DiscreteTopology ι]
    [MeasurableSpace ι] [MeasurableSingletonClass ι] [MetricSpace M] [MeasurableSpace M]
    {g : ℝ → M → M} {Λ : Set M} {T : ι → ι → Prop}
    {roof : TwoSidedMarkovSpace T → ℝ} {τMin τMax ρ₀ Cπ Lf : ℝ} {K : ℕ}
    {proj : TwoSidedMarkovSpace T × ℝ → M}
    (h : IsBowenMarkovCoding g Λ T roof τMin τMax ρ₀ Cπ Lf K proj) :
    GeometricBowenCoding g Λ T roof τMin τMax ρ₀ Cπ Lf K proj :=
  ⟨h.isPrimitive, h.nonempty, h.τMin_pos, h.τMin_le_τMax, h.roof_bounds, h.ρ₀_pos, h.ρ₀_lt_one,
    h.isTwoSidedHolder_roof, h.continuous_proj, h.image_specialPhaseSpace, h.K_pos,
    h.fiber_encard_le, h.semiconj_specialSemiflow, h.proj_eq_flow, h.Cπ_pos, h.dist_proj_zero_le,
    h.Lf_pos, h.dist_flow_le⟩

/-- **Invariant-Measure Lifting for Bowen Markov Codings**: every `g`-invariant Borel probability
measure `μ` supported on `Λ` lifts to a `twoSidedMarkovShift T`-invariant Borel probability
measure `νHat` such that `pushforwardFlowMeasure roof proj νHat = μ`. -/
public theorem IsBowenMarkovCoding.exists_lift_measure {ι M : Type*}
    [Fintype ι] [DecidableEq ι] [TopologicalSpace ι] [DiscreteTopology ι]
    [MeasurableSpace ι] [MeasurableSingletonClass ι]
    [MetricSpace M] [MeasurableSpace M] [BorelSpace M]
    {g : ℝ → M → M} {Λ : Set M} {T : ι → ι → Prop}
    {roof : TwoSidedMarkovSpace T → ℝ} {τMin τMax ρ₀ Cπ Lf : ℝ} {K : ℕ}
    {proj : TwoSidedMarkovSpace T × ℝ → M}
    (h : IsBowenMarkovCoding g Λ T roof τMin τMax ρ₀ Cπ Lf K proj)
    {μ : Measure M} [IsProbabilityMeasure μ]
    (hinv : ∀ t : ℝ, MeasurePreserving (g t) μ μ) (hsupp : μ Λᶜ = 0) :
    ∃ νHat : Measure (TwoSidedMarkovSpace T), IsProbabilityMeasure νHat ∧
      MeasurePreserving (twoSidedMarkovShift T) νHat νHat ∧
      pushforwardFlowMeasure roof proj νHat = μ :=
  exists_lift_measure_of_geometricBowenCoding h.toGeometricBowenCoding
    h.continuous_flow hinv hsupp

end PaperLib.Dynamics
