/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Dynamics.Ergodic.QuasiErgodicMarkov

import Mathlib.MeasureTheory.Measure.MeasuredSets
import Mathlib.Probability.Kernel.WithDensity
import PaperLib.MeasureTheory.Constructions.SuslinProbability
import TauCeti.MeasureTheory.Group.ErgodicExtreme
import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Borel
import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Coding
import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Ext

/-!
# Ergodic Decomposition for Countable Group Actions on Standard Borel Spaces

This module proves, under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), the
ergodic decomposition theorems for measurable actions of countable groups on standard Borel
spaces, building on the action-invariant $\sigma$-algebra, quasi-ergodic action predicate, and
Metropolis--Hastings Markov operator from `PaperLib.Dynamics.Ergodic.QuasiErgodicMarkov`.

## Main results

- `MeasureTheory.exists_ergodicDecomposition_quasiInvariant`:
  the Greschonig--Schmidt ergodic decomposition theorem for quasi-invariant probability measures on
  standard Borel spaces, disintegrating `ν = κ ∘ₘ τ` into pairwise mutually singular,
  `G`-quasi-ergodic fibers sharing the Radon--Nikodym action cocycle of `ν`.
- `MeasureTheory.exists_ergodicDecomposition_invariant`:
  the measure-preserving specialization for `G`-invariant probability measures.
- `MeasureTheory.exists_ergodicSMul_map_eq_of_smulInvariantMeasure`:
  existence of an ergodic invariant lift of an ergodic invariant probability measure along an
  equivariant measurable map.
- `MeasureTheory.exists_ergodicDecomposition_prod_sigmaFinite`:
  the $\sigma$-finite product ergodic decomposition with fixed first marginal.

## References

- G. Greschonig and K. Schmidt, *Ergodic decomposition of quasi-invariant probability measures*,
  Colloquium Mathematicum **84/85** (2000), 495–514, `doi:10.4064/cm-84/85-2-495-514`.
- V. S. Varadarajan, *Groups of automorphisms of Borel spaces*, Transactions of the American
  Mathematical Society **109** (1963), 191–220.
- E. Glasner, *Ergodic Theory via Joinings*, Mathematical Surveys and Monographs **101**,
  American Mathematical Society, Providence, RI, 2003, `doi:10.1090/surv/101`.
- J. Aaronson, *An Introduction to Infinite Ergodic Theory*, Mathematical Surveys and Monographs
  **50**, American Mathematical Society, Providence, RI, 1997, `doi:10.1090/surv/050`.
-/

public section

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Pointwise symmDiff Topology

namespace MeasureTheory

universe uG uX uX₁ uX₂

/-! ### Greschonig--Schmidt ergodic decomposition -/

section GreschonigSchmidt

private lemma measure_eq_one_of_ae_mem' {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsProbabilityMeasure μ] {s : Set α} (hs : MeasurableSet s) (h : ∀ᵐ x ∂μ, x ∈ s) :
    μ s = 1 := by
  have h0 : μ sᶜ = 0 := ae_iff.mp h
  rw [← compl_compl s, measure_compl hs.compl (measure_ne_top μ _), h0, tsub_zero, measure_univ]

private lemma ae_mem_of_measure_eq_one {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsProbabilityMeasure μ] {s : Set α} (hs : MeasurableSet s) (h : μ s = 1) :
    ∀ᵐ x ∂μ, x ∈ s := by
  rw [ae_iff]; have hc := measure_compl hs (measure_ne_top μ _)
  rw [h, measure_univ, tsub_self] at hc; exact hc

private lemma prob_comap_subtype {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsProbabilityMeasure μ] {s : Set α} (hs : MeasurableSet s) (h1 : μ s = 1) :
    IsProbabilityMeasure (μ.comap (Subtype.val : s → α)) ∧
      (μ.comap (Subtype.val : s → α)).map Subtype.val = μ := by
  have hemb := MeasurableEmbedding.subtype_coe hs
  refine ⟨⟨by rw [Measure.comap_apply Subtype.val Subtype.val_injective
    (fun t ht ↦ hemb.measurableSet_image.mpr ht) _ MeasurableSet.univ, image_univ,
    Subtype.range_coe, h1]⟩, ?_⟩
  ext W hW
  rw [Measure.map_apply measurable_subtype_coe hW,
    Measure.comap_apply Subtype.val Subtype.val_injective
      (fun t ht ↦ hemb.measurableSet_image.mpr ht) _ (hW.preimage measurable_subtype_coe),
    show Subtype.val '' (Subtype.val ⁻¹' W) = W ∩ s by ext x; simp [and_comm]]
  have hnull : μ (W \ s) = 0 :=
    measure_mono_null (fun x hx ↦ hx.2) (ae_iff.mp (ae_mem_of_measure_eq_one hs h1))
  rw [← measure_inter_add_sdiff W hs, hnull, add_zero]

private lemma integrable_bounded {α : Type*} [MeasurableSpace α] {η : Measure α}
    [IsProbabilityMeasure η] {u : α → ℝ} (hu : Measurable u) {C : ℝ} (hC : ∀ x, |u x| ≤ C) :
    Integrable u η :=
  Integrable.of_bound hu.aestronglyMeasurable C
    (Eventually.of_forall fun x ↦ by simpa only [Real.norm_eq_abs] using hC x)

private lemma exists_strictMono_ae_tendsto_of_countable {X ι : Type*} [MeasurableSpace X]
    [Countable ι] {ν : Measure X} {u : ι → ℕ → X → ℝ} {v : ι → X → ℝ}
    (htim : ∀ i : ι, TendstoInMeasure ν (u i) atTop (v i)) :
    ∃ ns : ℕ → ℕ, StrictMono ns ∧
      ∀ i : ι, ∀ᵐ x ∂ν, Tendsto (fun m ↦ u i (ns m) x) atTop (𝓝 (v i x)) := by
  classical
  rcases isEmpty_or_nonempty ι with _ | _
  · exact ⟨id, strictMono_id, fun i ↦ isEmptyElim i⟩
  obtain ⟨e, he⟩ := exists_surjective_nat ι
  have hstep : ∀ (k : ℕ) (ψ : ℕ → ℕ), StrictMono ψ →
      ∃ φ : ℕ → ℕ, StrictMono φ ∧
        ∀ᵐ x ∂ν, Tendsto (fun m ↦ u (e k) (ψ (φ m)) x) atTop (𝓝 (v (e k) x)) := fun k ψ hψ ↦
    ((htim (e k)).comp hψ.tendsto_atTop).exists_seq_tendsto_ae
  let build : ℕ → {ψ : ℕ → ℕ // StrictMono ψ} :=
    Nat.rec (⟨(hstep 0 id strictMono_id).choose, (hstep 0 id strictMono_id).choose_spec.1⟩)
      (fun k prev ↦ ⟨prev.1 ∘ (hstep (k + 1) prev.1 prev.2).choose,
        prev.2.comp (hstep (k + 1) prev.1 prev.2).choose_spec.1⟩)
  have hbuild_ae : ∀ k : ℕ, ∀ᵐ x ∂ν,
      Tendsto (fun m ↦ u (e k) ((build k).1 m) x) atTop (𝓝 (v (e k) x)) := fun k ↦ by
    cases k with
    | zero => exact (hstep 0 id strictMono_id).choose_spec.2
    | succ k => exact (hstep (k + 1) (build k).1 (build k).2).choose_spec.2
  have hbuild_sub : ∀ k : ℕ, ∃ φ : ℕ → ℕ, StrictMono φ ∧ (build (k + 1)).1 = (build k).1 ∘ φ :=
    fun k ↦ ⟨(hstep (k + 1) (build k).1 (build k).2).choose,
      (hstep (k + 1) (build k).1 (build k).2).choose_spec.1, rfl⟩
  have hbuild_le : ∀ {k j : ℕ}, k ≤ j →
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ (build j).1 = (build k).1 ∘ φ := by
    intro k j hkj; induction hkj with
    | refl => exact ⟨id, strictMono_id, rfl⟩
    | @step j _ ih =>
      obtain ⟨φ₁, hφ₁, heq₁⟩ := ih; obtain ⟨φ₂, hφ₂, heq₂⟩ := hbuild_sub j
      exact ⟨φ₁ ∘ φ₂, hφ₁.comp hφ₂, by rw [heq₂, heq₁]; rfl⟩
  let diag : ℕ → ℕ := fun m ↦ (build m).1 m
  have hdiag_mono : StrictMono diag := strictMono_nat_of_lt_succ fun m ↦ by
    obtain ⟨φ, hφ, heq⟩ := hbuild_sub m
    change (build m).1 m < (build (m + 1)).1 (m + 1)
    rw [heq, Function.comp_apply]
    exact (build m).2 (lt_of_lt_of_le (Nat.lt_succ_self m) (hφ.id_le (m + 1)))
  refine ⟨diag, hdiag_mono, fun i ↦ ?_⟩
  obtain ⟨k, rfl⟩ := he i
  filter_upwards [hbuild_ae k] with x hx
  rw [Metric.tendsto_atTop] at hx ⊢
  intro ε hε; obtain ⟨N, hN⟩ := hx ε hε
  refine ⟨max N k, fun m hm ↦ ?_⟩
  obtain ⟨φ, hφ, heq⟩ := hbuild_le (le_of_max_le_right hm)
  change dist (u (e k) ((build m).1 m) x) (v (e k) x) < ε
  rw [heq, Function.comp_apply]
  exact hN (φ m) ((le_of_max_le_left hm).trans (hφ.id_le m))

section GreschonigSchmidtMain

private lemma setLIntegral_lintegral_condExpKernel {X : Type uX} {m : MeasurableSpace X}
    [mX : MeasurableSpace X] [StandardBorelSpace X] (hm : m ≤ mX)
    (ν : Measure X) [IsFiniteMeasure ν] {E : Set X} (hE : MeasurableSet[m] E)
    {φ : X → ℝ≥0∞} (hφ : Measurable φ) :
    ∫⁻ x in E, (∫⁻ y, φ y ∂(condExpKernel ν m x)) ∂ν = ∫⁻ x in E, φ x ∂ν := by
  let ψ : X × X → ℝ≥0∞ := fun p ↦ E.indicator (fun _ ↦ (1 : ℝ≥0∞)) p.1 * φ p.2
  have hE_ind : Measurable[m] (E.indicator (fun _ : X ↦ (1 : ℝ≥0∞))) :=
    Measurable.indicator (m := m) measurable_const hE
  have hψm : Measurable[m.prod mX] ψ :=
    (hE_ind.comp (@measurable_fst X X m mX)).mul (hφ.comp (@measurable_snd X X m mX))
  have h1 := Measure.lintegral_compProd (mα := m) (mβ := mX)
    (μ := ν.trim hm) (κ := condExpKernel ν m) hψm
  have hdiag_m : @Measurable X (X × X) mX (m.prod mX) Function.diag :=
    (measurable_id'' hm).prodMk measurable_id
  rw [compProd_trim_condExpKernel hm,
    @lintegral_map X (X × X) mX (m.prod mX) ν ψ Function.diag hψm hdiag_m] at h1
  have hlhs : ∫⁻ x, ψ (Function.diag x) ∂ν = ∫⁻ x in E, φ x ∂ν := by
    rw [← lintegral_indicator (hm E hE)]
    exact lintegral_congr fun x ↦ by by_cases hx : x ∈ E <;> simp [ψ, Function.diag, hx]
  have hker_m : Measurable[m] (fun x ↦ ∫⁻ y, φ y ∂(condExpKernel ν m x)) :=
    Measurable.lintegral_kernel (mα := m) (mβ := mX) (κ := condExpKernel ν m) hφ
  have hker_ind : Measurable[m] (E.indicator fun x ↦ ∫⁻ y, φ y ∂(condExpKernel ν m x)) :=
    Measurable.indicator (m := m) hker_m hE
  have hrhs : ∫⁻ x, ∫⁻ y, ψ (x, y) ∂(condExpKernel ν m x) ∂(ν.trim hm) =
      ∫⁻ x in E, (∫⁻ y, φ y ∂(condExpKernel ν m x)) ∂ν := by
    rw [show (fun x ↦ ∫⁻ y, ψ (x, y) ∂(condExpKernel ν m x)) =
          E.indicator (fun x ↦ ∫⁻ y, φ y ∂(condExpKernel ν m x)) by
        ext x; by_cases hx : x ∈ E <;> simp [ψ, hx],
      lintegral_trim hm hker_ind, lintegral_indicator (hm E hE)]
  rw [← hlhs, h1, hrhs]

variable {G : Type uG} {X : Type uX} [Group G] [Countable G] [MulAction G X]
  [mX : MeasurableSpace X] [MeasurableConstSMul G X] [StandardBorelSpace X]

private lemma ae_condExpKernel_hasCocycle (ν : Measure X) [IsProbabilityMeasure ν]
    [IsSMulQuasiInvariant G X ν] :
    ∀ᵐ x ∂ν, ∀ g : G,
      Measure.map (g⁻¹ • ·) (condExpKernel ν (MeasurableSpace.smulInvariants G X) x) =
        (condExpKernel ν (MeasurableSpace.smulInvariants G X) x).withDensity
          (smulRNCocycle ν g) := by
  have hm : MeasurableSpace.smulInvariants G X ≤ mX := MeasurableSpace.smulInvariants_le G X
  have hpair : ∀ (g : G) (s : TauCeti.MeasureTheory.ProbabilityMeasureCodeIndex X),
      (fun x ↦ Measure.map (g⁻¹ • ·) (condExpKernel ν (MeasurableSpace.smulInvariants G X) x) s.1)
        =ᵐ[ν] fun x ↦ (condExpKernel ν (MeasurableSpace.smulInvariants G X) x).withDensity
          (smulRNCocycle ν g) s.1 := by
    intro g s
    have hs : MeasurableSet s.1 := TauCeti.MeasureTheory.measurableSet_probabilityMeasureCodeIndex s
    have hsg : MeasurableSet ((g⁻¹ • ·) ⁻¹' s.1) := hs.preimage (measurable_const_smul g⁻¹)
    have hLm : Measurable[MeasurableSpace.smulInvariants G X]
        (fun x ↦ Measure.map (g⁻¹ • ·)
          (condExpKernel ν (MeasurableSpace.smulInvariants G X) x) s.1) := by
      rw [show (fun x ↦ Measure.map (g⁻¹ • ·)
          (condExpKernel ν (MeasurableSpace.smulInvariants G X) x) s.1) =
        fun x ↦ condExpKernel ν (MeasurableSpace.smulInvariants G X) x ((g⁻¹ • ·) ⁻¹' s.1) by
          ext x; exact Measure.map_apply (measurable_const_smul g⁻¹) hs]
      exact measurable_condExpKernel hsg
    have hRm : Measurable[MeasurableSpace.smulInvariants G X]
        (fun x ↦ (condExpKernel ν (MeasurableSpace.smulInvariants G X) x).withDensity
          (smulRNCocycle ν g) s.1) := by
      rw [show (fun x ↦ (condExpKernel ν (MeasurableSpace.smulInvariants G X) x).withDensity
          (smulRNCocycle ν g) s.1) =
        fun x ↦ ∫⁻ y, s.1.indicator (smulRNCocycle ν g) y
          ∂(condExpKernel ν (MeasurableSpace.smulInvariants G X) x) by
          ext x; rw [withDensity_apply _ hs, lintegral_indicator hs]]
      exact Measurable.lintegral_kernel (mα := MeasurableSpace.smulInvariants G X) (mβ := mX)
        (κ := condExpKernel ν (MeasurableSpace.smulInvariants G X))
        ((measurable_smulRNCocycle ν g).indicator hs)
    refine ae_of_ae_trim hm (ae_eq_of_forall_setLIntegral_eq_of_sigmaFinite (μ := ν.trim hm) hLm hRm
      fun E hE _ ↦ ?_)
    rw [setLIntegral_trim hm hLm hE, setLIntegral_trim hm hRm hE]
    have h1 : ∫⁻ x in E, Measure.map (g⁻¹ • ·)
          (condExpKernel ν (MeasurableSpace.smulInvariants G X) x) s.1 ∂ν =
        ∫⁻ x in E, ((g⁻¹ • ·) ⁻¹' s.1).indicator (1 : X → ℝ≥0∞) x ∂ν := by
      rw [show (fun x ↦ Measure.map (g⁻¹ • ·)
          (condExpKernel ν (MeasurableSpace.smulInvariants G X) x) s.1) =
        fun x ↦ ∫⁻ y, ((g⁻¹ • ·) ⁻¹' s.1).indicator (1 : X → ℝ≥0∞) y
          ∂(condExpKernel ν (MeasurableSpace.smulInvariants G X) x) by
          ext x; rw [Measure.map_apply (measurable_const_smul g⁻¹) hs, lintegral_indicator_one hsg]]
      exact setLIntegral_lintegral_condExpKernel hm ν hE (measurable_const.indicator hsg)
    have h2 : ∫⁻ x in E, (condExpKernel ν (MeasurableSpace.smulInvariants G X) x).withDensity
          (smulRNCocycle ν g) s.1 ∂ν =
        ∫⁻ x in E, s.1.indicator (smulRNCocycle ν g) x ∂ν := by
      rw [show (fun x ↦ (condExpKernel ν (MeasurableSpace.smulInvariants G X) x).withDensity
          (smulRNCocycle ν g) s.1) =
        fun x ↦ ∫⁻ y, s.1.indicator (smulRNCocycle ν g) y
          ∂(condExpKernel ν (MeasurableSpace.smulInvariants G X) x) by
          ext x; rw [withDensity_apply _ hs, lintegral_indicator hs]]
      exact setLIntegral_lintegral_condExpKernel hm ν hE
        ((measurable_smulRNCocycle ν g).indicator hs)
    rw [h1, h2, ← lintegral_indicator hE.1, ← lintegral_indicator hE.1,
      show E.indicator (((g⁻¹ • ·) ⁻¹' s.1).indicator (1 : X → ℝ≥0∞)) =
        fun x ↦ (E ∩ s.1).indicator (fun _ ↦ (1 : ℝ≥0∞)) (g⁻¹ • x) by
          ext x; have hiff : g⁻¹ • x ∈ E ↔ x ∈ E := by
            change x ∈ (g⁻¹ • ·) ⁻¹' E ↔ x ∈ E; rw [hE.2 g⁻¹]
          by_cases hxE : x ∈ E <;> by_cases hxs : g⁻¹ • x ∈ s.1 <;> simp [hxE, hxs, hiff]]
    change ∫⁻ x, (E ∩ s.1).indicator (fun _ ↦ (1 : ℝ≥0∞)) (g⁻¹ • x) ∂ν = _
    rw [lintegral_comp_inv_smul ν (measurable_const.indicator (hE.1.inter hs)) g]
    exact lintegral_congr fun x ↦ by
      by_cases hxE : x ∈ E <;> by_cases hxs : x ∈ s.1 <;> simp [hxE, hxs]
  have huniv : ∀ᵐ x ∂ν, ∀ g : G,
      (condExpKernel ν (MeasurableSpace.smulInvariants G X) x).withDensity
        (smulRNCocycle ν g) Set.univ = 1 :=
    ae_all_iff.mpr fun g ↦
      (hpair g ⟨Set.univ, isSetAlgebra_generateSetAlgebra.univ_mem⟩).mono fun x hx ↦ by
        have hmap_u : Measure.map (g⁻¹ • ·)
            (condExpKernel ν (MeasurableSpace.smulInvariants G X) x) Set.univ = 1 := by
          rw [Measure.map_apply (measurable_const_smul g⁻¹) MeasurableSet.univ, preimage_univ,
            measure_univ]
        exact hx.symm.trans hmap_u
  filter_upwards [ae_all_iff.mpr fun g ↦ ae_all_iff.mpr fun s ↦ hpair g s, huniv] with x hx hxu g
  have : IsFiniteMeasure
      ((condExpKernel ν (MeasurableSpace.smulInvariants G X) x).withDensity (smulRNCocycle ν g)) :=
    ⟨by rw [hxu g]; exact ENNReal.one_lt_top⟩
  exact ext_of_generate_finite (generateSetAlgebra (MeasurableSpace.countableGeneratingSet X))
    (generateFrom_generateSetAlgebra_eq.trans
      MeasurableSpace.generateFrom_countableGeneratingSet).symm
    isSetAlgebra_generateSetAlgebra.isSetRing.isSetSemiring.isPiSystem
    (fun s hs ↦ hx g ⟨s, hs⟩)
    (by rw [Measure.map_apply (measurable_const_smul g⁻¹) MeasurableSet.univ, preimage_univ,
      measure_univ, hxu g])

private lemma isQuasiErgodic_of_cesaro_ae {ν P : Measure X} [IsProbabilityMeasure P]
    {ns : ℕ → ℕ} (hns : StrictMono ns)
    (hcoc : ∀ g : G, Measure.map (g⁻¹ • ·) P = P.withDensity (smulRNCocycle ν g))
    (hces : ∀ s : TauCeti.MeasureTheory.ProbabilityMeasureCodeIndex X,
      P {y : X | Tendsto (fun m ↦ mhCesaro (G := G) ν s.1 (ns m) y) atTop (𝓝 (P.real s.1))} = 1) :
    IsQuasiErgodicSMul G X P := by
  have : IsSMulQuasiInvariant G X P := hasCocycle_isQuasiInvariant hcoc
  rw [isQuasiErgodicSMul_iff_forall_smul_invariant]
  intro B hB
  let 𝒜 := generateSetAlgebra (MeasurableSpace.countableGeneratingSet X)
  have h𝒜 : IsSetAlgebra 𝒜 := isSetAlgebra_generateSetAlgebra
  have hgen : MeasurableSpace.generateFrom 𝒜 = ‹MeasurableSpace X› :=
    generateFrom_generateSetAlgebra_eq.trans MeasurableSpace.generateFrom_countableGeneratingSet
  have hprod_alg : ∀ A ∈ 𝒜, P.real (A ∩ B) = P.real A * P.real B := by
    intro A hA
    have hAm : MeasurableSet A :=
      TauCeti.MeasureTheory.measurableSet_probabilityMeasureCodeIndex ⟨A, hA⟩
    have hsm : MeasurableSet
        {y : X | Tendsto (fun m ↦ mhCesaro (G := G) ν A (ns m) y) atTop (𝓝 (P.real A))} :=
      MeasureTheory.measurableSet_tendsto_fun
        (fun m ↦ measurable_mhCesaro (G := G) ν hAm (ns m)) measurable_const
    have hdom := tendsto_integral_of_dominated_convergence (μ := P)
      (F := fun m y ↦ mhCesaro (G := G) ν A (ns m) y * B.indicator (fun _ ↦ (1 : ℝ)) y)
      (f := fun y ↦ P.real A * B.indicator (fun _ ↦ (1 : ℝ)) y)
      (fun _ ↦ (1 : ℝ))
      (fun m ↦ ((measurable_mhCesaro (G := G) ν hAm (ns m)).mul
        (measurable_const.indicator hB.1)).aestronglyMeasurable)
      (integrable_const (1 : ℝ))
      (fun m ↦ Eventually.of_forall fun y ↦ by
        rw [Real.norm_eq_abs, abs_mul]
        exact (mul_le_mul (abs_mhCesaro_le_one (G := G) ν A _ y)
          (by by_cases hy : y ∈ B <;> simp [hy]) (abs_nonneg _) zero_le_one).trans_eq (mul_one 1))
      ((ae_mem_of_measure_eq_one hsm (hces ⟨A, hA⟩)).mono fun y hy ↦ hy.mul_const _)
    have hconst_int : ∀ m : ℕ, ns m ≠ 0 →
        ∫ y, mhCesaro (G := G) ν A (ns m) y * B.indicator (fun _ ↦ (1 : ℝ)) y ∂P =
          P.real (A ∩ B) := by
      intro m hm0
      have hpos : (0 : ℝ) < ns m := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm0)
      have hrew : (fun y ↦ mhCesaro (G := G) ν A (ns m) y * B.indicator (fun _ ↦ (1 : ℝ)) y) =
          fun y ↦ (ns m : ℝ)⁻¹ * ∑ k ∈ Finset.range (ns m),
            (mhStep (G := G) ν)^[k] (A.indicator fun _ ↦ (1 : ℝ)) y *
              B.indicator (fun _ ↦ (1 : ℝ)) y := by
        ext y; simp only [mhCesaro_apply, mul_assoc, Finset.sum_mul]
      have hint_k : ∀ k ∈ Finset.range (ns m), Integrable
          (fun y ↦ (mhStep (G := G) ν)^[k] (A.indicator fun _ ↦ (1 : ℝ)) y *
            B.indicator (fun _ ↦ (1 : ℝ)) y) P := fun k _ ↦
        integrable_bounded (C := 1)
          ((measurable_mhStep_iterate ν (measurable_const.indicator hAm) k).mul
            (measurable_const.indicator hB.1)) fun y ↦ by
          rw [abs_mul]
          exact (mul_le_mul (mhStep_iterate_abs_le (G := G) ν
            (fun z ↦ by by_cases hz : z ∈ A <;> simp [hz]) k y)
            (by by_cases hy : y ∈ B <;> simp [hy]) (abs_nonneg _) zero_le_one).trans_eq
            (mul_one 1)
      rw [hrew, integral_const_mul, integral_finsetSum (Finset.range (ns m)) hint_k]
      have hterm : ∀ k ∈ Finset.range (ns m),
          ∫ y, (mhStep (G := G) ν)^[k] (A.indicator fun _ ↦ (1 : ℝ)) y *
            B.indicator (fun _ ↦ (1 : ℝ)) y ∂P = P.real (A ∩ B) := fun k _ ↦ by
        rw [hasCocycle_integral_mhStep_iterate_mul_invariant hcoc (measurable_const.indicator hAm)
          zero_le_one (fun z ↦ by by_cases hz : z ∈ A <;> simp [hz]) hB k]
        have hind : (fun y ↦ A.indicator (fun _ ↦ (1 : ℝ)) y * B.indicator (fun _ ↦ (1 : ℝ)) y) =
            (A ∩ B).indicator fun _ ↦ (1 : ℝ) := by
          ext y; by_cases hyA : y ∈ A <;> by_cases hyB : y ∈ B <;> simp [hyA, hyB]
        rw [hind]
        simpa only [smul_eq_mul, mul_one] using integral_indicator_const (1 : ℝ) (hAm.inter hB.1)
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
        ← mul_assoc, inv_mul_cancel₀ hpos.ne', one_mul]
    have hlim_const : Tendsto
        (fun m ↦ ∫ y, mhCesaro (G := G) ν A (ns m) y * B.indicator (fun _ ↦ (1 : ℝ)) y ∂P)
        atTop (𝓝 (P.real (A ∩ B))) :=
      tendsto_const_nhds.congr' ((eventually_ge_atTop 1).mono fun m hm1 ↦
        (hconst_int m (ne_of_gt (lt_of_lt_of_le hm1 (hns.id_le m)))).symm)
    have hrhs_val : ∫ y, P.real A * B.indicator (fun _ ↦ (1 : ℝ)) y ∂P = P.real A * P.real B := by
      rw [integral_const_mul]
      simpa only [smul_eq_mul, mul_one] using congrArg (P.real A * ·)
        (integral_indicator_const (1 : ℝ) hB.1)
    rw [hrhs_val] at hdom
    exact tendsto_nhds_unique hlim_const hdom
  have hB_sq : P.real B = (P.real B) ^ 2 := by
    suffices h0 : |P.real B - (P.real B) ^ 2| ≤ 0 from sub_eq_zero.mp (abs_nonpos_iff.mp h0)
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_; rw [zero_add]
    have hcov : ∃ D : Set (Set X), D.Countable ∧ D ⊆ 𝒜 ∧ P (⋃₀ D)ᶜ = 0 :=
      ⟨{Set.univ}, countable_singleton Set.univ, singleton_subset_iff.mpr h𝒜.univ_mem, by simp⟩
    obtain ⟨A, hA_mem, hAB_lt⟩ := exists_measure_symmDiff_lt_of_generateFrom_isSetRing (μ := P)
      h𝒜.isSetRing hcov hgen.symm hB.1 (ENNReal.ofReal_pos.mpr (half_pos hε))
    have hAm := TauCeti.MeasureTheory.measurableSet_probabilityMeasureCodeIndex ⟨A, hA_mem⟩
    have hAB_real : P.real (A ∆ B) ≤ ε / 2 :=
      ENNReal.toReal_le_of_le_ofReal (half_pos hε).le hAB_lt.le
    have hd1 : |P.real B - P.real (A ∩ B)| ≤ P.real (A ∆ B) :=
      (abs_measureReal_sub_le_measureReal_symmDiff hB.1.nullMeasurableSet
        (hAm.inter hB.1).nullMeasurableSet).trans (measureReal_mono fun x hx ↦ by
        simp only [mem_symmDiff, mem_inter_iff] at hx ⊢; tauto)
    have hd2 : |P.real A - P.real B| ≤ P.real (A ∆ B) :=
      abs_measureReal_sub_le_measureReal_symmDiff hAm.nullMeasurableSet hB.1.nullMeasurableSet
    have hPB1 : P.real B ≤ 1 := (measureReal_mono (subset_univ B)).trans_eq probReal_univ
    calc |P.real B - (P.real B) ^ 2|
        = |(P.real B - P.real (A ∩ B)) + (P.real A - P.real B) * P.real B| := by
          rw [hprod_alg A hA_mem]; ring_nf
      _ ≤ |P.real B - P.real (A ∩ B)| + |(P.real A - P.real B) * P.real B| := abs_add_le _ _
      _ ≤ P.real (A ∆ B) + P.real (A ∆ B) * 1 := by
          rw [abs_mul, abs_of_nonneg measureReal_nonneg]
          exact add_le_add hd1 (mul_le_mul hd2 hPB1 measureReal_nonneg measureReal_nonneg)
      _ ≤ ε := by linarith
  have hprod0 : P.real B * P.real Bᶜ = 0 := by rw [measureReal_compl hB.1, probReal_univ]; nlinarith
  rcases mul_eq_zero.mp hprod0 with hB0 | hBc0
  · rw [measureReal_def, ENNReal.toReal_eq_zero_iff] at hB0
    exact eventuallyEmptyOrUniv_iff.mpr
      (Or.inr (ae_iff.mpr (by simpa using hB0.resolve_right (measure_ne_top _ _))))
  · rw [measureReal_def, ENNReal.toReal_eq_zero_iff] at hBc0
    exact eventuallyEmptyOrUniv_iff.mpr
      (Or.inl (ae_iff.mpr (hBc0.resolve_right (measure_ne_top _ _))))

/-- **Greschonig--Schmidt Ergodic Decomposition Theorem** for quasi-invariant probability measures
under a countable group action on a standard Borel space.

There exist a standard Borel probability space `(Z, τ)` and a Markov kernel `κ : Kernel Z X` such
that:
1. Every fiber `κ z` is `G`-quasi-ergodic with Radon--Nikodym action cocycle `smulRNCocycle ν`:
   `∀ g : G, Measure.map (g⁻¹ • ·) (κ z) = (κ z).withDensity (smulRNCocycle ν g)`.
2. The fibers are pairwise mutually singular: `Pairwise (fun z₁ z₂ ↦ κ z₁ ⟂ₘ κ z₂)`.
3. Disintegration holds: `κ ∘ₘ τ = ν`. -/
theorem exists_ergodicDecomposition_quasiInvariant (ν : Measure X) [IsProbabilityMeasure ν]
    [IsSMulQuasiInvariant G X ν] :
    ∃ (Z : Type uX) (_ : MeasurableSpace Z) (_ : StandardBorelSpace Z)
      (τ : Measure Z) (_ : IsProbabilityMeasure τ) (κ : Kernel Z X) (_ : IsMarkovKernel κ),
      (∀ z : Z, IsQuasiErgodicSMul G X (κ z)) ∧
      (∀ (z : Z) (g : G), Measure.map (g⁻¹ • ·) (κ z) = (κ z).withDensity (smulRNCocycle ν g)) ∧
      Pairwise (fun z₁ z₂ : Z ↦ κ z₁ ⟂ₘ κ z₂) ∧
      κ ∘ₘ τ = ν := by
  -- Step 1: Build the conditional expectation kernel `κ₀`, prove disintegration, and
  -- diagonalize Metropolis--Hastings Cesàro convergence on a countable generating algebra.
  let _ := upgradeStandardBorel X
  have : PolishSpace (ProbabilityMeasure X) := MeasureTheory.ProbabilityMeasure.instPolishSpace X
  have : StandardBorelSpace (ProbabilityMeasure X) :=
    standardBorel_of_polish (α := ProbabilityMeasure X)
  have hm := MeasurableSpace.smulInvariants_le G X
  let κ₀ : Kernel X X :=
    (condExpKernel ν (MeasurableSpace.smulInvariants G X)).comap id (measurable_id'' hm)
  let Φ : X → ProbabilityMeasure X := fun x ↦ ⟨κ₀ x, inferInstance⟩
  have hΦ_meas : Measurable Φ :=
    (@Kernel.measurable _ _ (MeasurableSpace.smulInvariants G X) _
      (condExpKernel ν (MeasurableSpace.smulInvariants G X))).subtype_mk.mono hm le_rfl
  have hκ₀_comp : κ₀ ∘ₘ ν = ν := by
    ext s hs
    rw [Measure.bind_apply hs κ₀.aemeasurable]
    have hcongr : ∫⁻ x, κ₀ x s ∂(ν.trim hm) =
        ∫⁻ x, condExpKernel ν (MeasurableSpace.smulInvariants G X) x s ∂(ν.trim hm) :=
      lintegral_congr fun x ↦ rfl
    have hmeas_s : Measurable[MeasurableSpace.smulInvariants G X] (fun x ↦ κ₀ x s) :=
      measurable_condExpKernel (m := MeasurableSpace.smulInvariants G X) (μ := ν) hs
    rw [← lintegral_trim hm hmeas_s, hcongr,
      ← Measure.bind_apply hs (condExpKernel ν (MeasurableSpace.smulInvariants G X)).aemeasurable,
      condExpKernel_comp_trim hm]
  obtain ⟨ns, hns_mono, hns_ae⟩ := exists_strictMono_ae_tendsto_of_countable
    (ι := TauCeti.MeasureTheory.ProbabilityMeasureCodeIndex X)
    (u := fun s n ↦ mhCesaro (G := G) ν s.1 n)
    (v := fun s x ↦ (condExpKernel ν (MeasurableSpace.smulInvariants G X) x).real s.1)
    fun s ↦ tendstoInMeasure_mhCesaro (G := G) ν
      (TauCeti.MeasureTheory.measurableSet_probabilityMeasureCodeIndex s)
  -- Step 2: Establish a.e. fiber concentration `κ₀ x (Φ ⁻¹' {Φ x}) = 1` and carve out the
  -- full-measure standard Borel subset `Z_good ⊆ ProbabilityMeasure X`.
  have hΦ_fiber_const : ∀ᵐ x ∂ν, (κ₀ x) (Φ ⁻¹' {Φ x}) = 1 := by
    have hreal_const : ∀ s : TauCeti.MeasureTheory.ProbabilityMeasureCodeIndex X,
        ∀ᵐ x ∂ν, ∀ᵐ y ∂(κ₀ x), (κ₀ y).real s.1 = (κ₀ x).real s.1 := by
      intro s
      have hs := TauCeti.MeasureTheory.measurableSet_probabilityMeasureCodeIndex s
      let g : X → ℝ := fun x ↦ (κ₀ x).real s.1
      have hg_mI : Measurable[MeasurableSpace.smulInvariants G X] g :=
        ENNReal.measurable_toReal.comp
          (measurable_condExpKernel (m := MeasurableSpace.smulInvariants G X) (μ := ν) hs)
      have hg_m : Measurable g := hg_mI.mono hm le_rfl
      have hgb : ∀ x, |g x| ≤ 1 := fun x ↦ by
        rw [abs_of_nonneg measureReal_nonneg]
        exact (measureReal_mono (subset_univ _)).trans_eq probReal_univ
      have hg2b : ∀ x, |(g x) ^ 2| ≤ 1 := fun x ↦ by
        rw [abs_of_nonneg (sq_nonneg _), sq_le_one_iff_abs_le_one]; exact hgb x
      have hce1 : ∀ᵐ x ∂ν, ∫ y, g y ∂(κ₀ x) = g x := by
        have hg_int := integrable_bounded (η := ν) hg_m hgb
        have h1 := condExp_ae_eq_integral_condExpKernel hm hg_int
        rw [condExp_of_stronglyMeasurable hm hg_mI.stronglyMeasurable hg_int] at h1
        exact h1.symm
      have hce2 : ∀ᵐ x ∂ν, ∫ y, (g y) ^ 2 ∂(κ₀ x) = (g x) ^ 2 := by
        have hg2_int := integrable_bounded (η := ν) (hg_m.pow_const 2) hg2b
        have h2 := condExp_ae_eq_integral_condExpKernel hm hg2_int
        rw [condExp_of_stronglyMeasurable hm (hg_mI.pow_const 2).stronglyMeasurable hg2_int] at h2
        exact h2.symm
      filter_upwards [hce1, hce2] with x hx1 hx2
      have h1x : Integrable g (κ₀ x) := integrable_bounded (η := κ₀ x) hg_m hgb
      have h2x : Integrable (fun y ↦ (g y) ^ 2) (κ₀ x) :=
        integrable_bounded (η := κ₀ x) (hg_m.pow_const 2) hg2b
      have hsub_x : Integrable (fun y ↦ (g y) ^ 2 - 2 * g x * g y) (κ₀ x) :=
        h2x.sub (h1x.const_mul (2 * g x))
      have hexp_pt : ∀ y : X, (g y - g x) ^ 2 = ((g y) ^ 2 - 2 * g x * g y) + (g x) ^ 2 :=
        fun y ↦ by ring
      have hsq : Integrable (fun y ↦ (g y - g x) ^ 2) (κ₀ x) :=
        (hsub_x.add (integrable_const ((g x) ^ 2))).congr
          (Eventually.of_forall fun y ↦ (hexp_pt y).symm)
      have h0 : ∫ y, (g y - g x) ^ 2 ∂(κ₀ x) = 0 := by
        rw [integral_congr_ae (Eventually.of_forall hexp_pt),
          integral_add hsub_x (integrable_const ((g x) ^ 2)),
          integral_sub h2x (h1x.const_mul (2 * g x)), integral_const_mul, integral_const,
          probReal_univ, one_smul, hx1, hx2]; ring
      filter_upwards [(integral_eq_zero_iff_of_nonneg_ae
        (Eventually.of_forall fun _ ↦ sq_nonneg _) hsq).mp h0] with y hy
      exact sub_eq_zero.mp (sq_eq_zero_iff.mp hy)
    filter_upwards [ae_all_iff.mpr hreal_const] with x hx
    refine measure_eq_one_of_ae_mem' ((measurableSet_singleton _).preimage hΦ_meas) ?_
    filter_upwards [ae_all_iff.mpr hx] with y hy
    change Φ y = Φ x
    refine TauCeti.MeasureTheory.probabilityMeasureCode_injective (funext fun s ↦ ?_)
    rw [TauCeti.MeasureTheory.probabilityMeasureCode_apply,
      TauCeti.MeasureTheory.probabilityMeasureCode_apply]
    have h1 := hy s
    rwa [measureReal_def, measureReal_def,
      ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)] at h1
  let K_id : Kernel (ProbabilityMeasure X) X := ⟨fun P ↦ (P : Measure X), measurable_subtype_coe⟩
  have : IsMarkovKernel K_id := ⟨fun P ↦ P.2⟩
  let S_coc : Set (ProbabilityMeasure X) :=
    (⋂ (g : G) (s : TauCeti.MeasureTheory.ProbabilityMeasureCodeIndex X),
      {P : ProbabilityMeasure X |
        (P : Measure X) ((g⁻¹ • ·) ⁻¹' s.1) = (P : Measure X).withDensity (smulRNCocycle ν g) s.1})
    ∩ (⋂ g : G, {P : ProbabilityMeasure X |
        (P : Measure X).withDensity (smulRNCocycle ν g) Set.univ = 1})
  let S_conc : Set (ProbabilityMeasure X) :=
    {P : ProbabilityMeasure X | (P : Measure X) (Φ ⁻¹' {P}) = 1}
  let S_erg : Set (ProbabilityMeasure X) :=
    ⋂ s : TauCeti.MeasureTheory.ProbabilityMeasureCodeIndex X,
      {P : ProbabilityMeasure X | (P : Measure X)
        {y : X | Tendsto (fun m ↦ mhCesaro (G := G) ν s.1 (ns m) y) atTop
          (𝓝 ((P : Measure X).real s.1))} = 1}
  let Z_good : Set (ProbabilityMeasure X) := S_coc ∩ S_conc ∩ S_erg
  have hZ_meas : MeasurableSet Z_good := by
    have hS1 : MeasurableSet S_coc := MeasurableSet.inter
      (MeasurableSet.iInter fun g ↦ MeasurableSet.iInter fun s ↦ by
        have hs := TauCeti.MeasureTheory.measurableSet_probabilityMeasureCodeIndex s
        refine measurableSet_eq_fun
          (TauCeti.MeasureTheory.measurable_probabilityMeasure_toMeasure_apply
            (hs.preimage (measurable_const_smul g⁻¹))) ?_
        rw [show (fun P : ProbabilityMeasure X ↦
            (P : Measure X).withDensity (smulRNCocycle ν g) s.1) =
            fun P ↦ ∫⁻ y, s.1.indicator (smulRNCocycle ν g) y ∂(K_id P) by
          ext P; rw [withDensity_apply _ hs, lintegral_indicator hs]; rfl]
        exact ((measurable_smulRNCocycle ν g).indicator hs).lintegral_kernel)
      (MeasurableSet.iInter fun g ↦ by
        refine measurableSet_eq_fun ?_ measurable_const
        rw [show (fun P : ProbabilityMeasure X ↦
            (P : Measure X).withDensity (smulRNCocycle ν g) Set.univ) =
            fun P ↦ ∫⁻ y, smulRNCocycle ν g y ∂(K_id P) by
          ext P; rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]; rfl]
        exact (measurable_smulRNCocycle ν g).lintegral_kernel)
    have hS2 : MeasurableSet S_conc := by
      have hkm := Kernel.measurable_kernel_prodMk_left (κ := K_id)
        (measurableSet_eq_fun (hΦ_meas.comp measurable_snd) measurable_fst)
      have hkm_eq : (fun P : ProbabilityMeasure X ↦ (P : Measure X) (Φ ⁻¹' {P})) =
          fun P ↦ K_id P (Prod.mk P ⁻¹' {p : ProbabilityMeasure X × X | Φ p.2 = p.1}) := rfl
      rw [show S_conc = {P : ProbabilityMeasure X | (P : Measure X) (Φ ⁻¹' {P}) = 1} from rfl]
      exact measurableSet_eq_fun (hkm_eq ▸ hkm) measurable_const
    have hS3 : MeasurableSet S_erg := MeasurableSet.iInter fun s ↦ by
      have hs := TauCeti.MeasureTheory.measurableSet_probabilityMeasureCodeIndex s
      have hset_t : MeasurableSet {p : ProbabilityMeasure X × X |
          Tendsto (fun m ↦ mhCesaro (G := G) ν s.1 (ns m) p.2) atTop
            (𝓝 ((p.1 : Measure X).real s.1))} :=
        MeasureTheory.measurableSet_tendsto_fun
          (fun m ↦ (measurable_mhCesaro (G := G) ν hs (ns m)).comp measurable_snd)
          ((TauCeti.MeasureTheory.measurable_probabilityMeasure_toMeasure_apply_toReal hs).comp
            measurable_fst)
      have hkm := Kernel.measurable_kernel_prodMk_left (κ := K_id) hset_t
      have hkm_eq : (fun P : ProbabilityMeasure X ↦ (P : Measure X)
          {y : X | Tendsto (fun m ↦ mhCesaro (G := G) ν s.1 (ns m) y) atTop
            (𝓝 ((P : Measure X).real s.1))}) =
          fun P ↦ K_id P (Prod.mk P ⁻¹' {p : ProbabilityMeasure X × X |
            Tendsto (fun m ↦ mhCesaro (G := G) ν s.1 (ns m) p.2) atTop
              (𝓝 ((p.1 : Measure X).real s.1))}) := rfl
      rw [hkm_eq] at *
      exact measurableSet_eq_fun hkm measurable_const
    exact (hS1.inter hS2).inter hS3
  have hZ_full : (ν.map Φ) Z_good = 1 := by
    have hae_coc : ∀ᵐ x ∂ν, Φ x ∈ S_coc := by
      filter_upwards [ae_condExpKernel_hasCocycle (G := G) ν] with x hx
      refine ⟨mem_iInter.mpr fun g ↦ mem_iInter.mpr fun s ↦ ?_, mem_iInter.mpr fun g ↦ ?_⟩
      · have hs := TauCeti.MeasureTheory.measurableSet_probabilityMeasureCodeIndex s
        have hg := congrArg (fun μ : Measure X ↦ μ s.1) (hx g)
        rw [Measure.map_apply (measurable_const_smul g⁻¹) hs] at hg; exact hg
      · have hg := congrArg (fun μ : Measure X ↦ μ Set.univ) (hx g)
        rw [Measure.map_apply (measurable_const_smul g⁻¹) MeasurableSet.univ, preimage_univ,
          measure_univ] at hg; exact hg.symm
    have hae_erg : ∀ᵐ x ∂ν, Φ x ∈ S_erg := by
      have hall_ns : ∀ᵐ y ∂(κ₀ ∘ₘ ν), ∀ s : TauCeti.MeasureTheory.ProbabilityMeasureCodeIndex X,
          Tendsto (fun m ↦ mhCesaro (G := G) ν s.1 (ns m) y) atTop (𝓝 ((κ₀ y).real s.1)) := by
        rw [hκ₀_comp]; exact ae_all_iff.mpr hns_ae
      filter_upwards [Measure.ae_ae_of_ae_comp hall_ns, hΦ_fiber_const] with x hx_birk hx_conc
      refine mem_iInter.mpr fun s ↦ ?_
      have hs := TauCeti.MeasureTheory.measurableSet_probabilityMeasureCodeIndex s
      refine measure_eq_one_of_ae_mem' (MeasureTheory.measurableSet_tendsto_fun
        (fun m ↦ measurable_mhCesaro (G := G) ν hs (ns m)) measurable_const) ?_
      filter_upwards [hx_birk, ae_mem_of_measure_eq_one
        ((measurableSet_singleton _).preimage hΦ_meas) hx_conc] with y hy hyΦ
      have hy_eq : (κ₀ y).real s.1 = (Φ x : Measure X).real s.1 :=
        congrArg (fun P : ProbabilityMeasure X ↦ (P : Measure X).real s.1) hyΦ
      simpa only [mem_ofPred_eq, hy_eq] using hy s
    rw [Measure.map_apply hΦ_meas hZ_meas]
    exact measure_eq_one_of_ae_mem' (hZ_meas.preimage hΦ_meas)
      (by filter_upwards [hae_coc, hΦ_fiber_const, hae_erg] with x h1 h2 h3 using ⟨⟨h1, h2⟩, h3⟩)
  -- Step 3: Restrict `ν.map Φ` and `K_id` to `Z_good` and verify quasi-ergodicity, cocycle,
  -- pairwise mutual singularity, and disintegration.
  have hZ_coc : ∀ P ∈ Z_good, ∀ g : G,
      Measure.map (g⁻¹ • ·) (P : Measure X) = (P : Measure X).withDensity (smulRNCocycle ν g) := by
    intro P hP g
    have h2 : (P : Measure X).withDensity (smulRNCocycle ν g) Set.univ = 1 :=
      mem_iInter.mp hP.1.1.2 g
    have : IsFiniteMeasure ((P : Measure X).withDensity (smulRNCocycle ν g)) :=
      ⟨by rw [h2]; exact ENNReal.one_lt_top⟩
    refine ext_of_generate_finite (generateSetAlgebra (MeasurableSpace.countableGeneratingSet X))
      (generateFrom_generateSetAlgebra_eq.trans
        MeasurableSpace.generateFrom_countableGeneratingSet).symm
      isSetAlgebra_generateSetAlgebra.isSetRing.isSetSemiring.isPiSystem (fun s hs ↦ ?_) ?_
    · rw [Measure.map_apply (measurable_const_smul g⁻¹)
        (TauCeti.MeasureTheory.measurableSet_probabilityMeasureCodeIndex ⟨s, hs⟩)]
      exact mem_iInter.mp (mem_iInter.mp hP.1.1.1 g) ⟨s, hs⟩
    · rw [Measure.map_apply (measurable_const_smul g⁻¹) MeasurableSet.univ, preimage_univ,
        measure_univ, h2]
  have : StandardBorelSpace Z_good := hZ_meas.standardBorel
  obtain ⟨hτ_prob, hmap_val⟩ := prob_comap_subtype hZ_meas hZ_full
  let τ : Measure Z_good := (ν.map Φ).comap Subtype.val
  let κ : Kernel Z_good X := K_id.comap Subtype.val measurable_subtype_coe
  refine ⟨↥Z_good, inferInstance, inferInstance, τ, hτ_prob, κ, inferInstance,
    fun z ↦ isQuasiErgodic_of_cesaro_ae hns_mono (hZ_coc z.1 z.2) (mem_iInter.mp z.2.2),
    fun z g ↦ hZ_coc z.1 z.2 g, ?_, ?_⟩
  · intro z₁ z₂ hne
    have hpm1 : MeasurableSet (Φ ⁻¹' {z₁.1}) := (measurableSet_singleton _).preimage hΦ_meas
    refine ⟨(Φ ⁻¹' {z₁.1})ᶜ, hpm1.compl, ae_iff.mp (ae_mem_of_measure_eq_one hpm1 z₁.2.1.2), ?_⟩
    rw [compl_compl]
    have hpm2 : MeasurableSet (Φ ⁻¹' {z₂.1}) := (measurableSet_singleton _).preimage hΦ_meas
    have hsub : Φ ⁻¹' {z₁.1} ⊆ (Φ ⁻¹' {z₂.1})ᶜ := fun x hx1 hx2 ↦
      hne (Subtype.ext (hx1.symm.trans hx2))
    exact measure_mono_null hsub (ae_iff.mp (ae_mem_of_measure_eq_one hpm2 z₂.2.1.2))
  · ext s hs
    rw [Measure.bind_apply hs κ.aemeasurable]
    have hlint : ∫⁻ z : Z_good, κ z s ∂τ =
        ∫⁻ P : ProbabilityMeasure X, (P : Measure X) s ∂(ν.map Φ) := by
      rw [← hmap_val, lintegral_map
        (TauCeti.MeasureTheory.measurable_probabilityMeasure_toMeasure_apply hs)
        measurable_subtype_coe]; rfl
    rw [hlint, lintegral_map
      (TauCeti.MeasureTheory.measurable_probabilityMeasure_toMeasure_apply hs) hΦ_meas]
    change ∫⁻ x, κ₀ x s ∂ν = ν s
    rw [← Measure.bind_apply hs κ₀.aemeasurable, hκ₀_comp]

/-- **Measure-preserving specialization of ergodic decomposition** for a countable group action
preserving a probability measure `ν` on a standard Borel space `X`. -/
theorem exists_ergodicDecomposition_invariant (ν : Measure X) [IsProbabilityMeasure ν]
    [SMulInvariantMeasure G X ν] :
    ∃ (Z : Type uX) (_ : MeasurableSpace Z) (_ : StandardBorelSpace Z)
      (τ : Measure Z) (_ : IsProbabilityMeasure τ) (κ : Kernel Z X) (_ : IsMarkovKernel κ),
      (∀ z : Z, ErgodicSMul G X (κ z)) ∧
      Pairwise (fun z₁ z₂ : Z ↦ κ z₁ ⟂ₘ κ z₂) ∧
      κ ∘ₘ τ = ν := by
  obtain ⟨Z, _, _, τ, _, κ, _, hqe, hcoc, hsing, hcomp⟩ :=
    exists_ergodicDecomposition_quasiInvariant (G := G) ν
  let Z₁ : Set Z := ⋂ (g : G) (s : TauCeti.MeasureTheory.ProbabilityMeasureCodeIndex X),
    {z : Z | κ z ((g⁻¹ • ·) ⁻¹' s.1) = κ z s.1}
  have hZ₁_meas : MeasurableSet Z₁ :=
    MeasurableSet.iInter fun g ↦ MeasurableSet.iInter fun s ↦
      measurableSet_eq_fun (κ.measurable_coe
        ((TauCeti.MeasureTheory.measurableSet_probabilityMeasureCodeIndex s).preimage
          (measurable_const_smul g⁻¹)))
        (κ.measurable_coe (TauCeti.MeasureTheory.measurableSet_probabilityMeasureCodeIndex s))
  have hZ₁_full : τ Z₁ = 1 := measure_eq_one_of_ae_mem' hZ₁_meas <| by
    have hall : ∀ᵐ z ∂τ, ∀ g : G, smulRNCocycle ν g =ᵐ[κ z] 1 :=
      ae_all_iff.mpr fun g ↦ Measure.ae_ae_of_ae_comp (by
        rw [hcomp]; exact (smulInvariantMeasure_iff_smulRNCocycle_ae_eq_one (G := G) ν).mp
          inferInstance g)
    filter_upwards [hall] with z hz
    refine mem_iInter.mpr fun g ↦ mem_iInter.mpr fun s ↦ ?_
    have hmap : Measure.map (g⁻¹ • ·) (κ z) = κ z := by
      rw [hcoc z g, withDensity_congr_ae (hz g), withDensity_one]
    have hs := TauCeti.MeasureTheory.measurableSet_probabilityMeasureCodeIndex s
    have h := congrArg (fun μ : Measure X ↦ μ s.1) hmap
    rw [Measure.map_apply (measurable_const_smul g⁻¹) hs] at h; exact h
  have : StandardBorelSpace Z₁ := hZ₁_meas.standardBorel
  obtain ⟨hτ₁_prob, hmap_val⟩ := prob_comap_subtype hZ₁_meas hZ₁_full
  let τ₁ : Measure Z₁ := τ.comap Subtype.val
  let κ₁ : Kernel Z₁ X := κ.comap Subtype.val measurable_subtype_coe
  refine ⟨↥Z₁, inferInstance, inferInstance, τ₁, hτ₁_prob, κ₁, inferInstance, fun z ↦ ?_,
    fun z₁ z₂ hne ↦ hsing (Subtype.coe_ne_coe.mpr hne), ?_⟩
  · have hinv_z : SMulInvariantMeasure G X (κ₁ z) := ⟨fun g s hs ↦ by
      have hmap : Measure.map (g • ·) (κ z.1) = κ z.1 := by
        have hgi := mem_iInter.mp (mem_iInter.mp z.2 g⁻¹); rw [inv_inv] at hgi
        refine ext_of_generate_finite
          (generateSetAlgebra (MeasurableSpace.countableGeneratingSet X))
          (generateFrom_generateSetAlgebra_eq.trans
            MeasurableSpace.generateFrom_countableGeneratingSet).symm
          isSetAlgebra_generateSetAlgebra.isSetRing.isSetSemiring.isPiSystem
          (fun t ht ↦ ?_) (by rw [Measure.map_apply (measurable_const_smul g) MeasurableSet.univ,
            preimage_univ])
        rw [Measure.map_apply (measurable_const_smul g)
          (TauCeti.MeasureTheory.measurableSet_probabilityMeasureCodeIndex ⟨t, ht⟩)]
        exact hgi ⟨t, ht⟩
      have h := congrArg (fun μ : Measure X ↦ μ s) hmap
      rwa [Measure.map_apply (measurable_const_smul g) hs] at h⟩
    exact (ergodicSMul_iff_smulInvariantMeasure_and_isQuasiErgodicSMul (κ₁ z)).mpr ⟨hinv_z, hqe z.1⟩
  · ext s hs
    rw [Measure.bind_apply hs κ₁.aemeasurable, ← hcomp, Measure.bind_apply hs κ.aemeasurable,
      ← hmap_val, lintegral_map (κ.measurable_coe hs) measurable_subtype_coe]; rfl

end GreschonigSchmidtMain

/-- **Ergodic invariant lift along an equivariant measurable map**: if a countable group `G` acts
measurably on a standard Borel space `X` and a countably generated measurable space `Y`, `μ` is an
ergodic `G`-invariant probability measure on `Y`, `π : X → Y` is measurable and `G`-equivariant,
and `ν` is a `G`-invariant probability measure on `X` with `ν.map π = μ`, then there exists an
ergodic `G`-invariant probability measure `ν'` on `X` with `ν'.map π = μ`. -/
theorem exists_ergodicSMul_map_eq_of_smulInvariantMeasure {G X Y : Type*} [Group G] [Countable G]
    [MulAction G X] [SMul G Y] [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableConstSMul G X] [MeasurableConstSMul G Y] [StandardBorelSpace X]
    [MeasurableSpace.CountablyGenerated Y] {ν : Measure X} [IsProbabilityMeasure ν]
    [SMulInvariantMeasure G X ν] {μ : Measure Y} [IsProbabilityMeasure μ] [ErgodicSMul G Y μ]
    {π : X → Y} (hπ_meas : Measurable π) (hπ_equiv : ∀ (g : G) (x : X), π (g • x) = g • π x)
    (hmap : ν.map π = μ) :
    ∃ ν' : Measure X, IsProbabilityMeasure ν' ∧ ErgodicSMul G X ν' ∧ ν'.map π = μ := by
  obtain ⟨Z, _, _, τ, _, κ, _, herg, _, hcomp⟩ :=
    exists_ergodicDecomposition_invariant (G := G) ν
  have : IsMarkovKernel (κ.map π) := Kernel.IsMarkovKernel.map κ hπ_meas
  have hcomp_map : (κ.map π) ∘ₘ τ = μ := by
    rw [← Measure.map_comp _ _ hπ_meas, hcomp, hmap]
  have hinv_map : ∀ᵐ z ∂τ, SMulInvariantMeasure G Y ((κ.map π) z) :=
    Eventually.of_forall fun z ↦ ⟨fun g s hs ↦ by
      have : ErgodicSMul G X (κ z) := herg z
      rw [Kernel.map_apply _ hπ_meas,
        Measure.map_apply hπ_meas (hs.preimage (measurable_const_smul g)),
        Measure.map_apply hπ_meas hs]
      have hpre : π ⁻¹' ((g • ·) ⁻¹' s) = (g • ·) ⁻¹' (π ⁻¹' s) := by
        ext x; simp [hπ_equiv g x]
      rw [hpre, SMulInvariantMeasure.measure_preimage_smul g (hs.preimage hπ_meas)]⟩
  have hae : ∀ᵐ z ∂τ, (κ z).map π = μ := by
    filter_upwards [ErgodicSMul.ae_eq_of_comp_eq (G := G) hinv_map hcomp_map] with z hz
    simpa only [Kernel.map_apply _ hπ_meas] using hz
  obtain ⟨z, hz⟩ := hae.exists
  exact ⟨κ z, inferInstance, herg z, hz⟩

end GreschonigSchmidt

/-! ### Infinite $\sigma$-finite product ergodic decomposition with fixed first marginal -/

section ProdSigmaFinite

private lemma exists_pos_lt_top_density_lintegral_eq_one {X : Type*} [MeasurableSpace X]
    (ν : Measure X) [SigmaFinite ν] (hν0 : ν ≠ 0) :
    ∃ w : X → ℝ≥0∞, Measurable w ∧ (∀ x, 0 < w x) ∧ (∀ x, w x < ⊤) ∧ ∫⁻ x, w x ∂ν = 1 := by
  let S : ℕ → Set X := spanningSets ν
  let f : X → ℝ≥0∞ := fun x ↦ ∑' n : ℕ,
    (2 : ℝ≥0∞)⁻¹ ^ (n + 1) * (1 + ν (S n))⁻¹ * (S n).indicator (fun _ ↦ (1 : ℝ≥0∞)) x
  have hf_m : Measurable f := Measurable.tsum fun n ↦
    measurable_const.mul (measurable_const.indicator (measurableSet_spanningSets ν n))
  have hf_pos : ∀ x, 0 < f x := fun x ↦ by
    obtain ⟨n, hn⟩ := mem_iUnion.mp (iUnion_spanningSets ν ▸ mem_univ x)
    refine lt_of_lt_of_le ?_ (le_tsum (fun k ↦ (2 : ℝ≥0∞)⁻¹ ^ (k + 1) * (1 + ν (S k))⁻¹ *
      (S k).indicator (fun _ ↦ (1 : ℝ≥0∞)) x) n)
    rw [indicator_of_mem hn, mul_one]
    exact ENNReal.mul_pos (ENNReal.pow_pos (by norm_num) _).ne'
      (ENNReal.inv_pos.mpr (ENNReal.add_ne_top.mpr
        ⟨ENNReal.one_ne_top, (measure_spanningSets_lt_top ν n).ne⟩)).ne'
  have hgeom : (∑' n : ℕ, (2 : ℝ≥0∞)⁻¹ ^ (n + 1)) = 1 := by
    have hshift : (fun n : ℕ ↦ (2 : ℝ≥0∞)⁻¹ ^ (n + 1)) = fun n ↦ (2 : ℝ≥0∞)⁻¹ * (2 : ℝ≥0∞)⁻¹ ^ n :=
      funext fun n ↦ pow_succ' _ n
    rw [hshift, ENNReal.tsum_mul_left, ENNReal.tsum_geometric,
      show (1 : ℝ≥0∞) - 2⁻¹ = 2⁻¹ by
        nth_rw 1 [← ENNReal.inv_two_add_inv_two]
        exact ENNReal.add_sub_cancel_right (by norm_num),
      inv_inv, ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top]
  have hf_lt : ∀ x, f x < ⊤ := fun x ↦
    ((tsum_le_tsum fun n ↦ by
      have h1 : (1 + ν (S n))⁻¹ ≤ 1 := ENNReal.inv_le_one.mpr le_self_add
      have h2 : (S n).indicator (fun _ ↦ (1 : ℝ≥0∞)) x ≤ 1 := by
        by_cases hx : x ∈ S n <;> simp [hx]
      exact (mul_le_mul (mul_le_mul_right h1 _) h2 zero_le zero_le).trans_eq
        (by simp)).trans_eq hgeom).trans_lt ENNReal.one_lt_top
  have hZ_le : ∫⁻ x, f x ∂ν ≤ 1 := by
    have hfn_m : ∀ n : ℕ, AEMeasurable
        (fun x ↦ (2 : ℝ≥0∞)⁻¹ ^ (n + 1) * (1 + ν (S n))⁻¹ *
          (S n).indicator (1 : X → ℝ≥0∞) x) ν := fun n ↦
      (measurable_const.mul
        (measurable_const.indicator (measurableSet_spanningSets ν n))).aemeasurable
    change ∫⁻ x, (∑' n : ℕ, (2 : ℝ≥0∞)⁻¹ ^ (n + 1) * (1 + ν (S n))⁻¹ *
      (S n).indicator (1 : X → ℝ≥0∞) x) ∂ν ≤ 1
    rw [lintegral_tsum hfn_m]
    exact (tsum_le_tsum fun n ↦ by
      rw [lintegral_const_mul _ (measurable_one.indicator (measurableSet_spanningSets ν n)),
        lintegral_indicator_one (measurableSet_spanningSets ν n), mul_assoc]
      have hle : (1 + ν (S n))⁻¹ * ν (S n) ≤ 1 := by
        rw [mul_comm, ← div_eq_mul_inv]
        exact ENNReal.div_le_of_le_mul (by rw [one_mul]; exact le_add_self)
      exact (mul_le_mul_right hle _).trans_eq (mul_one _)).trans_eq hgeom
  have hZ_ne0 : ∫⁻ x, f x ∂ν ≠ 0 := fun h0 ↦
    hν0 (Measure.measure_univ_eq_zero.mp (measure_mono_null (fun x _ ↦ (hf_pos x).ne')
      (ae_iff.mp ((lintegral_eq_zero_iff hf_m).mp h0))))
  have hZ_ne_top : ∫⁻ x, f x ∂ν ≠ ⊤ := (hZ_le.trans_lt ENNReal.one_lt_top).ne
  refine ⟨fun x ↦ (∫⁻ y, f y ∂ν)⁻¹ * f x, measurable_const.mul hf_m,
    fun x ↦ ENNReal.mul_pos (ENNReal.inv_ne_zero.mpr hZ_ne_top) (hf_pos x).ne',
    fun x ↦ ENNReal.mul_lt_top (ENNReal.inv_lt_top.mpr (pos_iff_ne_zero.mpr hZ_ne0)) (hf_lt x),
    by rw [lintegral_const_mul _ hf_m]; exact ENNReal.inv_mul_cancel hZ_ne0 hZ_ne_top⟩

private lemma ae_eq_of_comp_eq_of_isQuasiErgodicSMul {G X₁ Z : Type*} [Group G] [MulAction G X₁]
    [MeasurableSpace X₁] [MeasurableConstSMul G X₁] [MeasurableSpace.CountablyGenerated X₁]
    [MeasurableSpace Z] {μ₁ : Measure X₁} [IsProbabilityMeasure μ₁] [IsQuasiErgodicSMul G X₁ μ₁]
    {τ : Measure Z} [IsProbabilityMeasure τ] {κ : Kernel Z X₁} [IsMarkovKernel κ]
    (hcoc : ∀ᵐ z ∂τ, ∀ g : G,
      Measure.map (g⁻¹ • ·) (κ z) = (κ z).withDensity (smulRNCocycle μ₁ g))
    (hcomp : κ ∘ₘ τ = μ₁) :
    ∀ᵐ z ∂τ, κ z = μ₁ := by
  have hmix : ∀ B : Set Z, MeasurableSet B → κ ∘ₘ τ.restrict B = τ B • μ₁ := by
    intro B _
    let ρ : Measure X₁ := κ ∘ₘ τ.restrict B
    have hρ_le : ρ ≤ μ₁ := Measure.le_iff.mpr fun s hs ↦ by
      rw [Measure.bind_apply hs κ.aemeasurable, ← hcomp, Measure.bind_apply hs κ.aemeasurable]
      exact setLIntegral_le_lintegral _ _
    have : IsFiniteMeasure ρ := isFiniteMeasure_of_le μ₁ hρ_le
    have hρ_ac : ρ ≪ μ₁ := Measure.absolutelyContinuous_of_le hρ_le
    have hρ_coc : ∀ g : G, Measure.map (g⁻¹ • ·) ρ = ρ.withDensity (smulRNCocycle μ₁ g) := by
      intro g; ext s hs
      rw [Measure.map_apply (measurable_const_smul g⁻¹) hs,
        Measure.bind_apply (hs.preimage (measurable_const_smul g⁻¹)) κ.aemeasurable,
        withDensity_apply _ hs, ← lintegral_indicator hs,
        Measure.lintegral_bind κ.aemeasurable
          ((measurable_smulRNCocycle μ₁ g).indicator hs).aemeasurable]
      refine lintegral_congr_ae ((ae_restrict_of_ae hcoc).mono fun z hz ↦ ?_)
      change κ z ((g⁻¹ • ·) ⁻¹' s) = ∫⁻ x, s.indicator (smulRNCocycle μ₁ g) x ∂(κ z)
      rw [← Measure.map_apply (measurable_const_smul g⁻¹) hs, hz g,
        withDensity_apply _ hs, lintegral_indicator hs]
    have hinv_rn : ∀ g : G, (ρ.rnDeriv μ₁) ∘ (g • ·) =ᵐ[μ₁] ρ.rnDeriv μ₁ := fun g ↦ by
      have h1 : Measure.map (g⁻¹ • ·) ρ =
          μ₁.withDensity (fun x ↦ ρ.rnDeriv μ₁ (g • x) * smulRNCocycle μ₁ g x) := by
        nth_rw 1 [← Measure.withDensity_rnDeriv_eq ρ μ₁ hρ_ac]
        exact map_inv_smul_withDensity μ₁ (Measure.measurable_rnDeriv ρ μ₁) g
      have h2 : Measure.map (g⁻¹ • ·) ρ =
          μ₁.withDensity (fun x ↦ ρ.rnDeriv μ₁ x * smulRNCocycle μ₁ g x) := by
        rw [hρ_coc g]
        nth_rw 1 [← Measure.withDensity_rnDeriv_eq ρ μ₁ hρ_ac]
        exact (withDensity_mul μ₁ (Measure.measurable_rnDeriv ρ μ₁)
          (measurable_smulRNCocycle μ₁ g)).symm
      have hae_mul := (withDensity_eq_iff_of_sigmaFinite (μ := μ₁)
        (((Measure.measurable_rnDeriv ρ μ₁).comp (measurable_const_smul g)).mul
          (measurable_smulRNCocycle μ₁ g)).aemeasurable
        ((Measure.measurable_rnDeriv ρ μ₁).mul
          (measurable_smulRNCocycle μ₁ g)).aemeasurable).mp (h1.symm.trans h2)
      filter_upwards [hae_mul, smulRNCocycle_pos_and_lt_top_ae (G := G) μ₁ g] with x hx hpos
      exact (ENNReal.mul_left_inj hpos.1.ne' hpos.2.ne).mp hx
    obtain ⟨c, hc⟩ := IsQuasiErgodicSMul.ae_eq_const_of_forall_ae_eq_comp_smul₀ (G := G) (μ := μ₁)
      (Measure.measurable_rnDeriv ρ μ₁).nullMeasurable hinv_rn
    have hρ_eq : ρ = c • μ₁ := by
      ext s hs
      rw [← Measure.setLIntegral_rnDeriv hρ_ac s,
        setLIntegral_congr_fun_ae hs (hc.mono fun x hx _ ↦ hx.trans (Function.const_apply))]
      simp only [MeasureTheory.setLIntegral_const, smul_apply, smul_eq_mul]
    have hc_eq : c = τ B := by
      have huniv := congrArg (fun ν : Measure X₁ ↦ ν Set.univ) hρ_eq
      simp only [ρ, Measure.bind_apply MeasurableSet.univ κ.aemeasurable, measure_univ,
        lintegral_const, Measure.restrict_apply_univ, one_mul, smul_apply, smul_eq_mul,
        mul_one] at huniv
      exact huniv.symm
    change ρ = τ B • μ₁
    rw [hρ_eq, hc_eq]
  have hset : ∀ s : Set X₁, MeasurableSet s → (fun z ↦ κ z s) =ᵐ[τ] fun _ ↦ μ₁ s := fun s hs ↦
    ae_eq_of_forall_setLIntegral_eq_of_sigmaFinite (κ.measurable_coe hs) measurable_const
      fun B hB _ ↦ by
        rw [← Measure.bind_apply hs κ.aemeasurable, hmix B hB, setLIntegral_const,
          smul_apply, smul_eq_mul, mul_comm]
  filter_upwards [ae_all_iff.mpr fun s : TauCeti.MeasureTheory.ProbabilityMeasureCodeIndex X₁ ↦
    hset _ (TauCeti.MeasureTheory.measurableSet_probabilityMeasureCodeIndex s)] with z hz
  let Pz : ProbabilityMeasure X₁ := ⟨κ z, inferInstance⟩
  let Qz : ProbabilityMeasure X₁ := ⟨μ₁, inferInstance⟩
  have hcode : Pz = Qz :=
    TauCeti.MeasureTheory.probabilityMeasureCode_injective <| funext fun s ↦ by
      rw [TauCeti.MeasureTheory.probabilityMeasureCode_apply,
        TauCeti.MeasureTheory.probabilityMeasureCode_apply]
      exact hz s
  exact congrArg Subtype.val hcode

/-- **Infinite $\sigma$-finite product ergodic decomposition with fixed first marginal**:
for a countable group `G` acting measurably and measure-preservingly on standard Borel spaces
`(X₁, ν₁)` (with `SigmaFinite ν₁`, `ν₁ ≠ 0`, `ErgodicSMul G X₁ ν₁`) and `(X₂, ν₂)` (with
`IsProbabilityMeasure ν₂`), there exist a standard Borel probability space `(Z, τ)` and a
kernel `νz : Kernel Z (X₁ × X₂)` such that:
1. Every fiber `νz z` is $\sigma$-finite and `ErgodicSMul G (X₁ × X₂) (νz z)`.
2. The fibers are pairwise mutually singular: `Pairwise (fun z₁ z₂ ↦ νz z₁ ⟂ₘ νz z₂)`.
3. Disintegration holds: `νz ∘ₘ τ = ν₁.prod ν₂`.
4. Every fiber projects to `ν₁` on the first coordinate:
   `∀ F, MeasurableSet F → ∀ z, νz z (F ×ˢ Set.univ) = ν₁ F`. -/
theorem exists_ergodicDecomposition_prod_sigmaFinite {G : Type uG} {X₁ : Type uX₁} {X₂ : Type uX₂}
    [Group G] [Countable G]
    [MulAction G X₁] [MulAction G X₂] [MeasurableSpace X₁] [MeasurableSpace X₂]
    [MeasurableConstSMul G X₁] [MeasurableConstSMul G X₂]
    [StandardBorelSpace X₁] [StandardBorelSpace X₂]
    (ν₁ : Measure X₁) (ν₂ : Measure X₂) [SigmaFinite ν₁] [ErgodicSMul G X₁ ν₁]
    (hν₁0 : ν₁ ≠ 0) [IsProbabilityMeasure ν₂] [SMulInvariantMeasure G X₂ ν₂] :
    ∃ (Z : Type (max uX₁ uX₂)) (_ : MeasurableSpace Z) (_ : StandardBorelSpace Z)
      (τ : Measure Z) (_ : IsProbabilityMeasure τ) (νz : Kernel Z (X₁ × X₂)),
      (∀ z : Z, SigmaFinite (νz z) ∧ ErgodicSMul G (X₁ × X₂) (νz z)) ∧
      Pairwise (fun z₁ z₂ : Z ↦ νz z₁ ⟂ₘ νz z₂) ∧
      νz ∘ₘ τ = ν₁.prod ν₂ ∧
      ∀ F : Set X₁, MeasurableSet F → ∀ z : Z, νz z (F ×ˢ Set.univ) = ν₁ F := by
  -- Step 1: Normalize a strictly positive finite weight `w` on `X₁` and compute the
  -- coboundary cocycles of `μ₁ = w · ν₁` and `μ = μ₁ ⊗ ν₂`.
  have : MeasurableConstSMul G (X₁ × X₂) :=
    ⟨fun g ↦ (measurable_const_smul g).prodMap (measurable_const_smul g)⟩
  obtain ⟨w, hw_m, hw_pos, hw_lt, hw_int⟩ := exists_pos_lt_top_density_lintegral_eq_one ν₁ hν₁0
  have hw0 : ∀ x, w x ≠ 0 := fun x ↦ (hw_pos x).ne'
  have hwt : ∀ x, w x ≠ ⊤ := fun x ↦ (hw_lt x).ne
  let μ₁ : Measure X₁ := ν₁.withDensity w
  have : IsProbabilityMeasure μ₁ := ⟨by
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, hw_int]⟩
  have : IsQuasiErgodicSMul G X₁ μ₁ := IsQuasiErgodicSMul.withDensity hw_m (ae_of_all _ hw0)
  let μ : Measure (X₁ × X₂) := μ₁.prod ν₂
  have : IsProbabilityMeasure μ := Measure.prod.instIsProbabilityMeasure μ₁ ν₂
  have hprod_inv : SMulInvariantMeasure G (X₁ × X₂) (ν₁.prod ν₂) := ⟨fun g s hs ↦ by
    have hmap : Measure.map (g • ·) (ν₁.prod ν₂) = ν₁.prod ν₂ := by
      rw [show (fun p : X₁ × X₂ ↦ g • p) = Prod.map (g • ·) (g • ·) from rfl,
        ← Measure.map_prod_map _ _ (measurable_const_smul g) (measurable_const_smul g),
        MeasureTheory.map_smul g ν₁, MeasureTheory.map_smul g ν₂]
    simpa only [Measure.map_apply (measurable_const_smul g) hs] using
      congrArg (fun m : Measure (X₁ × X₂) ↦ m s) hmap⟩
  have hμ_wd : μ = (ν₁.prod ν₂).withDensity (fun p : X₁ × X₂ ↦ w p.1) := by
    ext s hs
    have hw_fst : Measurable (fun p : X₁ × X₂ ↦ w p.1) := hw_m.comp measurable_fst
    rw [Measure.prod_apply hs, withDensity_apply _ hs, ← lintegral_indicator hs,
      lintegral_prod _ (hw_fst.indicator hs).aemeasurable,
      lintegral_withDensity_eq_lintegral_mul _ hw_m (measurable_measure_prodMk_left hs)]
    refine lintegral_congr fun x₁ ↦ ?_
    rw [show (fun x₂ ↦ s.indicator (fun p : X₁ × X₂ ↦ w p.1) (x₁, x₂)) =
        fun x₂ ↦ w x₁ * (Prod.mk x₁ ⁻¹' s).indicator (1 : X₂ → ℝ≥0∞) x₂ by
          ext x₂; by_cases h : (x₁, x₂) ∈ s <;> simp [h],
      lintegral_const_mul _ (measurable_one.indicator (measurable_prodMk_left hs)),
      lintegral_indicator_one (measurable_prodMk_left hs), Pi.mul_apply]
  have : IsSMulQuasiInvariant G (X₁ × X₂) μ := by
    rw [hμ_wd]; exact IsSMulQuasiInvariant.withDensity (hw_m.comp measurable_fst)
      (ae_of_all _ fun p ↦ hw0 p.1)
  have hcoc_μ₁ : ∀ g : G, smulRNCocycle μ₁ g =ᵐ[μ₁] fun x₁ ↦ w (g • x₁) * (w x₁)⁻¹ := fun g ↦
    (withDensity_absolutelyContinuous ν₁ w).ae_eq <| by
      filter_upwards [smulRNCocycle_withDensity (G := G) ν₁ hw_m (ae_of_all _ hw0)
        (ae_of_all _ hw_lt) g, (smulInvariantMeasure_iff_smulRNCocycle_ae_eq_one (G := G) ν₁).mp
          inferInstance g] with x₁ hx1 hx2
      have hmul := congrArg (fun a ↦ a * (w x₁)⁻¹) hx1
      rw [hx2, Pi.one_apply, mul_one, mul_comm (w x₁), mul_assoc,
        ENNReal.mul_inv_cancel (hw0 x₁) (hwt x₁), mul_one] at hmul
      exact hmul
  have hcoc_μ : ∀ g : G,
      smulRNCocycle μ g =ᵐ[μ] fun p : X₁ × X₂ ↦ w (g • p.1) * (w p.1)⁻¹ := fun g ↦ by
    rw [hμ_wd]
    refine (withDensity_absolutelyContinuous (ν₁.prod ν₂) _).ae_eq ?_
    filter_upwards [smulRNCocycle_withDensity (G := G) (ν₁.prod ν₂)
      (w := fun p : X₁ × X₂ ↦ w p.1) (hw_m.comp measurable_fst)
      (ae_of_all _ fun p ↦ hw0 p.1) (ae_of_all _ fun p ↦ hw_lt p.1) g,
      (smulInvariantMeasure_iff_smulRNCocycle_ae_eq_one (G := G) (ν₁.prod ν₂)).mp
        inferInstance g] with p hp1 hp2
    have hmul := congrArg (fun a ↦ a * (w p.1)⁻¹) hp1
    rw [hp2, Pi.one_apply, mul_one, mul_comm (w p.1), mul_assoc,
      ENNReal.mul_inv_cancel (hw0 p.1) (hwt p.1), mul_one] at hmul
    exact hmul
  -- Step 2: Apply Greschonig--Schmidt decomposition to `μ` and deduce a.e. first marginal `μ₁`
  -- by cocycle-class extremality of the quasi-ergodic measure `μ₁`.
  obtain ⟨Z₀, _, _, τ₀, _, κ₀, _, hqe₀, hcoc₀, hsing₀, hcomp₀⟩ :=
    exists_ergodicDecomposition_quasiInvariant (G := G) μ
  have hae_coc_w : ∀ᵐ z ∂τ₀, ∀ g : G,
      Measure.map (g⁻¹ • ·) (κ₀ z) =
        (κ₀ z).withDensity (fun p : X₁ × X₂ ↦ w (g • p.1) * (w p.1)⁻¹) := by
    have hall : ∀ᵐ z ∂τ₀, ∀ g : G,
        smulRNCocycle μ g =ᵐ[κ₀ z] fun p : X₁ × X₂ ↦ w (g • p.1) * (w p.1)⁻¹ :=
      ae_all_iff.mpr fun g ↦ Measure.ae_ae_of_ae_comp (by rw [hcomp₀]; exact hcoc_μ g)
    filter_upwards [hall] with z hz g
    rw [hcoc₀ z g, withDensity_congr_ae (hz g)]
  have hfst_comp : (κ₀.map Prod.fst) ∘ₘ τ₀ = μ₁ := by
    rw [← Measure.map_comp _ _ measurable_fst, hcomp₀, Measure.map_fst_prod, measure_univ, one_smul]
  have hae_fst : ∀ᵐ z ∂τ₀, (κ₀ z).map Prod.fst = μ₁ := by
    have : IsMarkovKernel (κ₀.map Prod.fst) := Kernel.IsMarkovKernel.map κ₀ measurable_fst
    have hcoc_fst : ∀ᵐ z ∂τ₀, ∀ g : G,
        Measure.map (g⁻¹ • ·) (κ₀.map Prod.fst z) =
          (κ₀.map Prod.fst z).withDensity (smulRNCocycle μ₁ g) := by
      have hall1 : ∀ᵐ z ∂τ₀, ∀ g : G,
          smulRNCocycle μ₁ g =ᵐ[κ₀.map Prod.fst z] fun x₁ ↦ w (g • x₁) * (w x₁)⁻¹ :=
        ae_all_iff.mpr fun g ↦ Measure.ae_ae_of_ae_comp (by rw [hfst_comp]; exact hcoc_μ₁ g)
      filter_upwards [hae_coc_w, hall1] with z hzw hz1 g
      rw [withDensity_congr_ae (hz1 g), Kernel.map_apply _ measurable_fst]
      ext F hF
      have hwg_m : Measurable (fun x₁ : X₁ ↦ w (g • x₁) * (w x₁)⁻¹) :=
        (hw_m.comp (measurable_const_smul g)).mul hw_m.inv
      rw [Measure.map_apply (measurable_const_smul g⁻¹) hF,
        Measure.map_apply measurable_fst (hF.preimage (measurable_const_smul g⁻¹)),
        withDensity_apply _ hF, ← lintegral_indicator hF,
        lintegral_map (hwg_m.indicator hF) measurable_fst,
        show Prod.fst ⁻¹' ((g⁻¹ • ·) ⁻¹' F) = (g⁻¹ • ·) ⁻¹' (Prod.fst ⁻¹' F) from rfl,
        ← Measure.map_apply (measurable_const_smul g⁻¹) (hF.preimage measurable_fst), hzw g,
        withDensity_apply _ (hF.preimage measurable_fst),
        ← lintegral_indicator (hF.preimage measurable_fst)]
      exact lintegral_congr fun p ↦ by by_cases hp : p.1 ∈ F <;> simp [hp]
    filter_upwards [ae_eq_of_comp_eq_of_isQuasiErgodicSMul hcoc_fst hfst_comp] with z hz
    simpa only [Kernel.map_apply _ measurable_fst] using hz
  -- Step 3: Restrict to the full-measure Borel subset `Z_fin`, unweight by `w⁻¹`, and verify
  -- `σ`-finite ergodicity, mutual singularity, disintegration, and fixed first marginal `ν₁`.
  let Z_fin : Set Z₀ :=
    (⋂ (g : G) (s : TauCeti.MeasureTheory.ProbabilityMeasureCodeIndex (X₁ × X₂)),
      {z : Z₀ | κ₀ z ((g⁻¹ • ·) ⁻¹' s.1) =
        (κ₀ z).withDensity (fun p : X₁ × X₂ ↦ w (g • p.1) * (w p.1)⁻¹) s.1})
    ∩ (⋂ s : TauCeti.MeasureTheory.ProbabilityMeasureCodeIndex X₁,
      {z : Z₀ | κ₀ z (Prod.fst ⁻¹' s.1) = μ₁ s.1})
  have hZ_fin_meas : MeasurableSet Z_fin := MeasurableSet.inter
    (MeasurableSet.iInter fun g ↦ MeasurableSet.iInter fun s ↦ by
      have hs := TauCeti.MeasureTheory.measurableSet_probabilityMeasureCodeIndex s
      refine measurableSet_eq_fun (κ₀.measurable_coe (hs.preimage (measurable_const_smul g⁻¹))) ?_
      rw [show (fun z : Z₀ ↦ (κ₀ z).withDensity (fun p : X₁ × X₂ ↦ w (g • p.1) * (w p.1)⁻¹) s.1) =
          fun z ↦ ∫⁻ p, s.1.indicator (fun p : X₁ × X₂ ↦ w (g • p.1) * (w p.1)⁻¹) p ∂(κ₀ z) by
        ext z; rw [withDensity_apply _ hs, lintegral_indicator hs]]
      exact (((hw_m.comp ((measurable_const_smul g).comp measurable_fst)).mul
        ((hw_m.comp measurable_fst).inv)).indicator hs).lintegral_kernel)
    (MeasurableSet.iInter fun s ↦ measurableSet_eq_fun
      (κ₀.measurable_coe
        ((TauCeti.MeasureTheory.measurableSet_probabilityMeasureCodeIndex s).preimage
          measurable_fst)) measurable_const)
  have hZfin_full : τ₀ Z_fin = 1 := measure_eq_one_of_ae_mem' hZ_fin_meas <| by
    filter_upwards [hae_coc_w, hae_fst] with z hzc hzf
    refine ⟨mem_iInter.mpr fun g ↦ mem_iInter.mpr fun s ↦ ?_, mem_iInter.mpr fun s ↦ ?_⟩
    · have hs := TauCeti.MeasureTheory.measurableSet_probabilityMeasureCodeIndex s
      have h := congrArg (fun m : Measure (X₁ × X₂) ↦ m s.1) (hzc g)
      rw [Measure.map_apply (measurable_const_smul g⁻¹) hs] at h; exact h
    · have hs := TauCeti.MeasureTheory.measurableSet_probabilityMeasureCodeIndex s
      have h := congrArg (fun m : Measure X₁ ↦ m s.1) hzf
      rw [Measure.map_apply measurable_fst hs] at h; exact h
  have : StandardBorelSpace Z_fin := hZ_fin_meas.standardBorel
  obtain ⟨hτ_prob, hmap_val⟩ := prob_comap_subtype hZ_fin_meas hZfin_full
  let τ : Measure Z_fin := τ₀.comap Subtype.val
  let κ₁ : Kernel Z_fin (X₁ × X₂) := κ₀.comap Subtype.val measurable_subtype_coe
  let invW : Z_fin → X₁ × X₂ → ℝ≥0∞ := fun _ p ↦ (w p.1)⁻¹
  have hinvW_m : Measurable (Function.uncurry invW) :=
    (hw_m.comp (measurable_fst.comp measurable_snd)).inv
  let νz : Kernel Z_fin (X₁ × X₂) := Kernel.withDensity κ₁ invW
  have hνz_app : ∀ z : Z_fin, νz z = (κ₀ z.1).withDensity (fun p : X₁ × X₂ ↦ (w p.1)⁻¹) :=
    fun z ↦ Kernel.withDensity_apply κ₁ hinvW_m z
  have hfst_z : ∀ z : Z_fin, (κ₀ z.1).map Prod.fst = μ₁ := fun z ↦
    ext_of_generate_finite (generateSetAlgebra (MeasurableSpace.countableGeneratingSet X₁))
      (generateFrom_generateSetAlgebra_eq.trans
        MeasurableSpace.generateFrom_countableGeneratingSet).symm
      isSetAlgebra_generateSetAlgebra.isSetRing.isSetSemiring.isPiSystem
      (fun s hs ↦ by
        rw [Measure.map_apply measurable_fst
          (TauCeti.MeasureTheory.measurableSet_probabilityMeasureCodeIndex ⟨s, hs⟩)]
        exact mem_iInter.mp z.2.2 ⟨s, hs⟩)
      (by rw [Measure.map_apply measurable_fst MeasurableSet.univ, preimage_univ, measure_univ,
        measure_univ])
  have hcoc_z : ∀ (z : Z_fin) (g : G),
      Measure.map (g⁻¹ • ·) (κ₀ z.1) =
        (κ₀ z.1).withDensity (fun p : X₁ × X₂ ↦ w (g • p.1) * (w p.1)⁻¹) := fun z g ↦ by
    have hwd_u : (κ₀ z.1).withDensity (fun p : X₁ × X₂ ↦ w (g • p.1) * (w p.1)⁻¹) Set.univ = 1 := by
      have h := mem_iInter.mp (mem_iInter.mp z.2.1 g)
        ⟨Set.univ, isSetAlgebra_generateSetAlgebra.univ_mem⟩
      simpa only [preimage_univ, measure_univ] using h.symm
    have : IsFiniteMeasure ((κ₀ z.1).withDensity (fun p : X₁ × X₂ ↦ w (g • p.1) * (w p.1)⁻¹)) :=
      ⟨by rw [hwd_u]; exact ENNReal.one_lt_top⟩
    exact ext_of_generate_finite
      (generateSetAlgebra (MeasurableSpace.countableGeneratingSet (X₁ × X₂)))
      (generateFrom_generateSetAlgebra_eq.trans
        MeasurableSpace.generateFrom_countableGeneratingSet).symm
      isSetAlgebra_generateSetAlgebra.isSetRing.isSetSemiring.isPiSystem
      (fun s hs ↦ by
        rw [Measure.map_apply (measurable_const_smul g⁻¹)
          (TauCeti.MeasureTheory.measurableSet_probabilityMeasureCodeIndex ⟨s, hs⟩)]
        exact mem_iInter.mp (mem_iInter.mp z.2.1 g) ⟨s, hs⟩)
      (by rw [Measure.map_apply (measurable_const_smul g⁻¹) MeasurableSet.univ, preimage_univ,
        measure_univ, hwd_u])
  have hinvW_p : Measurable (fun p : X₁ × X₂ ↦ (w p.1)⁻¹) := (hw_m.comp measurable_fst).inv
  have hw_p : Measurable (fun p : X₁ × X₂ ↦ w p.1) := hw_m.comp measurable_fst
  refine ⟨↥Z_fin, inferInstance, inferInstance, τ, hτ_prob, νz, fun z ↦ ?_, ?_, ?_, ?_⟩
  · rw [hνz_app z]
    have hsf : SigmaFinite ((κ₀ z.1).withDensity (fun p : X₁ × X₂ ↦ (w p.1)⁻¹)) :=
      SigmaFinite.withDensity_of_ne_top
        (ae_of_all _ fun p ↦ (ENNReal.inv_lt_top.mpr (hw_pos p.1)).ne)
    have hqe_z : IsQuasiErgodicSMul G (X₁ × X₂)
        ((κ₀ z.1).withDensity (fun p : X₁ × X₂ ↦ (w p.1)⁻¹)) :=
      @IsQuasiErgodicSMul.withDensity G (X₁ × X₂) _ _ (κ₀ z.1) (hqe₀ z.1) _
        hinvW_p (ae_of_all _ fun p ↦ ENNReal.inv_ne_zero.mpr (hwt p.1))
    have hinv_z : SMulInvariantMeasure G (X₁ × X₂)
        ((κ₀ z.1).withDensity (fun p : X₁ × X₂ ↦ (w p.1)⁻¹)) := by
      have : IsSMulQuasiInvariant G (X₁ × X₂) (κ₀ z.1) := (hqe₀ z.1).toIsSMulQuasiInvariant
      rw [smulInvariantMeasure_withDensity_iff (G := G) (κ₀ z.1) hinvW_p]
      intro g
      have hrn : smulRNCocycle (κ₀ z.1) g =ᵐ[κ₀ z.1]
          fun p : X₁ × X₂ ↦ w (g • p.1) * (w p.1)⁻¹ := by
        rw [smulRNCocycle_def, hcoc_z z g]
        exact Measure.rnDeriv_withDensity (κ₀ z.1)
          ((hw_m.comp ((measurable_const_smul g).comp measurable_fst)).mul hinvW_p)
      filter_upwards [hrn] with p hp
      rw [hp, Prod.smul_fst, ← mul_assoc,
        ENNReal.inv_mul_cancel (hw0 (g • p.1)) (hwt (g • p.1)), one_mul]
    exact ⟨hsf, (ergodicSMul_iff_smulInvariantMeasure_and_isQuasiErgodicSMul _).mpr ⟨hinv_z, hqe_z⟩⟩
  · intro z₁ z₂ hne
    rw [hνz_app z₁, hνz_app z₂]
    obtain ⟨s, hs, h1, h2⟩ := hsing₀ (Subtype.coe_ne_coe.mpr hne)
    exact ⟨s, hs, withDensity_absolutelyContinuous _ _ h1, withDensity_absolutelyContinuous _ _ h2⟩
  · ext B hB
    rw [Measure.bind_apply hB νz.aemeasurable]
    have hrew : (fun z : Z_fin ↦ νz z B) =
        fun z ↦ ∫⁻ p, B.indicator (fun q : X₁ × X₂ ↦ (w q.1)⁻¹) p ∂(κ₀ z.1) := by
      ext z; rw [hνz_app z, withDensity_apply _ hB, lintegral_indicator hB]
    have hfm : Measurable (fun z : Z₀ ↦
        ∫⁻ p, B.indicator (fun q : X₁ × X₂ ↦ (w q.1)⁻¹) p ∂(κ₀ z)) :=
      (hinvW_p.indicator hB).lintegral_kernel
    rw [hrew, ← lintegral_map hfm measurable_subtype_coe, hmap_val,
      ← Measure.lintegral_bind κ₀.aemeasurable (hinvW_p.indicator hB).aemeasurable,
      hcomp₀, hμ_wd, lintegral_withDensity_eq_lintegral_mul _ hw_p (hinvW_p.indicator hB),
      show ((fun p : X₁ × X₂ ↦ w p.1) * B.indicator (fun q : X₁ × X₂ ↦ (w q.1)⁻¹)) =
        B.indicator (1 : X₁ × X₂ → ℝ≥0∞) by
          ext p; rw [Pi.mul_apply]; by_cases hp : p ∈ B
          · simp [hp, ENNReal.mul_inv_cancel (hw0 p.1) (hwt p.1)]
          · simp [hp],
      lintegral_indicator_one hB]
  · intro F hF z
    have hinv1_m : Measurable (fun x₁ : X₁ ↦ (w x₁)⁻¹) := hw_m.inv
    rw [hνz_app z, withDensity_apply _ (hF.prod MeasurableSet.univ),
      ← lintegral_indicator (hF.prod MeasurableSet.univ),
      show (F ×ˢ (Set.univ : Set X₂)).indicator (fun p : X₁ × X₂ ↦ (w p.1)⁻¹) =
        fun p ↦ F.indicator (fun x₁ ↦ (w x₁)⁻¹) p.1 by
          ext ⟨x₁, x₂⟩; by_cases hx : x₁ ∈ F <;> simp [hx],
      ← lintegral_map (hinv1_m.indicator hF) measurable_fst, hfst_z z,
      lintegral_withDensity_eq_lintegral_mul _ hw_m (hinv1_m.indicator hF),
      show (w * F.indicator (fun y ↦ (w y)⁻¹)) = F.indicator (1 : X₁ → ℝ≥0∞) by
        ext x₁; rw [Pi.mul_apply]; by_cases hx : x₁ ∈ F
        · simp [hx, ENNReal.mul_inv_cancel (hw0 x₁) (hwt x₁)]
        · simp [hx],
      lintegral_indicator_one hF]

end ProdSigmaFinite

end MeasureTheory
