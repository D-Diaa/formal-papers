/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
public import Mathlib.Topology.Algebra.Group.Quotient
public import Mathlib.Topology.Algebra.ProperAction.Basic
public import Mathlib.Topology.ContinuousMap.CompactlySupported
public import TauCeti.MeasureTheory.Group.ModularCharacter

/-!
# Weil's Integral Formula on Compactly Supported Continuous Functions

This file constructs the quotient averaging operator `quotientAvg` from a locally compact
Hausdorff topological group `G` to a homogeneous space `G ⧸ H` (for a closed subgroup `H ≤ G`),
proves surjectivity of averaging on compactly supported continuous functions, establishes the
modular-character compatibility criterion, constructs the canonical `G`-invariant regular quotient
Radon measure `quotientRadonMeasure` via the Riesz–Markov–Kakutani representation theorem, and
proves Weil's integral formula on `C_c(G, B)` for every Banach space `B`.

## Main definitions

* `MeasureTheory.quotientAvg`: left-coset averaging `(q : G ⧸ H) ↦ ∫ h : H, f (q.out * h) ∂μH`.
* `MeasureTheory.quotientAvgCc`: the `ℝ`-linear map `C_c(G, ℝ) →ₗ[ℝ] C_c(G ⧸ H, ℝ)` induced by
  `quotientAvg`.
* `MeasureTheory.quotientRadonFunctional`: the positive linear functional on `C_c(G ⧸ H, ℝ)`
  satisfying `Λ (quotientAvgCc μH f) = ∫ x, f x ∂μG` under modular compatibility.
* `MeasureTheory.quotientRadonMeasure`: the regular `G`-invariant quotient Radon measure on `G ⧸ H`
  obtained from `quotientRadonFunctional` via `RealRMK.rieszMeasure`.
* `MeasureTheory.IsWeilQuotientMeasure`: predicate characterizing a regular measure `ν` on `G ⧸ H`
  satisfying Weil's integral formula on `C_c(G, ℝ)`.

## Main results

* `MeasureTheory.surjective_quotientAvgCc` and `MeasureTheory.exists_nonneg_quotientAvgCc_eq`:
  every `φ ∈ C_c(G ⧸ H, ℝ)` (resp. `0 ≤ φ`) lifts to `f ∈ C_c(G, ℝ)` (resp. `0 ≤ f`).
* `MeasureTheory.integral_eq_zero_of_quotientAvg_eq_zero`: Weil's cancellation lemma under modular
  compatibility `∀ h : H, Measure.modularCharacter (h : G) = Measure.modularCharacter h`.
* `MeasureTheory.integral_quotientAvg_quotientRadonMeasure`: Weil's integral formula for
  `quotientRadonMeasure` on `C_c(G, ℝ)`.
* `MeasureTheory.smulInvariantMeasure_quotientRadonMeasure`: `G`-invariance of
  `quotientRadonMeasure`.
* `MeasureTheory.IsWeilQuotientMeasure.eq_quotientRadonMeasure`: uniqueness of the Weil quotient
  measure among regular measures on `G ⧸ H`.
* `MeasureTheory.IsWeilQuotientMeasure.integral_quotientAvg_of_hasCompactSupport`: Banach-space
  Weil's integral formula for `C_c(G, B)`.
* `MeasureTheory.isHaarMeasure_quotientRadonMeasure`: when `H` is normal, `quotientRadonMeasure` is
  a left Haar measure on the quotient group `G ⧸ H`.

## References

* A. Weil, *L'intégration dans les groupes topologiques et ses applications*, Ch. II, §9.
* N. Bourbaki, *Integration*, Ch. VII, §2, No. 2, Theorem 2.
-/

@[expose] public section

open MeasureTheory Set Filter TopologicalSpace CompactlySupportedContinuousMap
open scoped Topology CompactlySupported Pointwise NNReal ENNReal

namespace MeasureTheory

/-! ### Quotient averaging operator -/

section QuotientAvg

variable {G E : Type*} [Group G] [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Left-coset averaging operator `f ↦ (q ↦ ∫ h : H, f (q.out * h) ∂μH)` on `G ⧸ H`. -/
noncomputable def quotientAvg {H : Subgroup G} [MeasurableSpace H] (μH : Measure H)
    (f : G → E) (q : G ⧸ H) : E :=
  ∫ h : H, f (q.out * (h : G)) ∂μH

/-- Coset-invariance of `quotientAvg` when `μH` is a left-invariant measure on `H`:
`quotientAvg μH f (x : G ⧸ H) = ∫ h : H, f (x * h) ∂μH`. -/
@[simp]
theorem quotientAvg_mk {H : Subgroup G} [MeasurableSpace H] [MeasurableMul H]
    (μH : Measure H) [μH.IsMulLeftInvariant] (f : G → E) (x : G) :
    quotientAvg μH f (x : G ⧸ H) = ∫ h : H, f (x * (h : G)) ∂μH := by
  have hrel : (QuotientGroup.mk x : G ⧸ H).out⁻¹ * x ∈ H := by
    rw [← QuotientGroup.eq]
    exact QuotientGroup.out_eq' (QuotientGroup.mk x)
  let h₀ : H := ⟨(QuotientGroup.mk x : G ⧸ H).out⁻¹ * x, hrel⟩
  have hx : (QuotientGroup.mk x : G ⧸ H).out * (h₀ : G) = x := mul_inv_cancel_left _ x
  rw [quotientAvg, ← integral_mul_left_eq_self (fun h : H ↦ f ((QuotientGroup.mk x).out * h)) h₀]
  congr 1 with h
  simp only [Subgroup.coe_mul, ← mul_assoc, hx]

/-- Left-translation equivariance of `quotientAvg`:
`quotientAvg μH (fun y ↦ f (g * y)) q = quotientAvg μH f (g • q)`. -/
theorem quotientAvg_left_translate {H : Subgroup G} [MeasurableSpace H] [MeasurableMul H]
    (μH : Measure H) [μH.IsMulLeftInvariant] (f : G → E) (g : G) (q : G ⧸ H) :
    quotientAvg μH (fun y ↦ f (g * y)) q = quotientAvg μH f (g • q) := by
  induction q using QuotientGroup.induction_on with
  | H x =>
    change quotientAvg μH (fun y ↦ f (g * y)) (x : G ⧸ H) =
      quotientAvg μH f ((g * x : G) : G ⧸ H)
    rw [quotientAvg_mk, quotientAvg_mk]
    congr 1 with h
    rw [mul_assoc]

/-- Pointwise zero law for `quotientAvg`. -/
@[simp]
lemma quotientAvg_zero {H : Subgroup G} [MeasurableSpace H] (μH : Measure H) :
    quotientAvg μH (0 : G → E) = 0 := by
  ext q
  simp [quotientAvg]

/-- Pointwise nonnegativity of `quotientAvg` for nonnegative real-valued functions. -/
lemma quotientAvg_nonneg {H : Subgroup G} [MeasurableSpace H] (μH : Measure H) {f : G → ℝ}
    (hf : ∀ x, 0 ≤ f x) (q : G ⧸ H) : 0 ≤ quotientAvg μH f q :=
  integral_nonneg fun _ ↦ hf _

/-- Pointwise additivity of `quotientAvg` when fibers are integrable. -/
lemma quotientAvg_add {H : Subgroup G} [MeasurableSpace H] (μH : Measure H) {f g : G → E}
    (q : G ⧸ H) (hf : Integrable (fun h : H ↦ f (q.out * h)) μH)
    (hg : Integrable (fun h : H ↦ g (q.out * h)) μH) :
    quotientAvg μH (f + g) q = quotientAvg μH f q + quotientAvg μH g q :=
  integral_add hf hg

/-- Pointwise scalar homogeneity of `quotientAvg`. -/
lemma quotientAvg_smul {H : Subgroup G} [MeasurableSpace H] (μH : Measure H) (c : ℝ)
    (f : G → E) (q : G ⧸ H) :
    quotientAvg μH (c • f) q = c • quotientAvg μH f q :=
  integral_smul c (fun h : H ↦ f (q.out * h))

/-- Pointwise linearity of `quotientAvg` under postcomposition by a continuous linear map. -/
lemma quotientAvg_comp_continuousLinearMap {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace E] [CompleteSpace F] {H : Subgroup G} [MeasurableSpace H] (μH : Measure H)
    (L : E →L[ℝ] F) {f : G → E} (q : G ⧸ H) (hf : Integrable (fun h : H ↦ f (q.out * h)) μH) :
    L (quotientAvg μH f q) = quotientAvg μH (fun x ↦ L (f x)) q :=
  (L.integral_comp_comm hf).symm

/-- Pointwise monotonicity of `quotientAvg` for real-valued functions with integrable fibers. -/
lemma quotientAvg_mono {H : Subgroup G} [MeasurableSpace H] (μH : Measure H) {f g : G → ℝ}
    (q : G ⧸ H) (hf : Integrable (fun h : H ↦ f (q.out * h)) μH)
    (hg : Integrable (fun h : H ↦ g (q.out * h)) μH) (hfg : ∀ x, f x ≤ g x) :
    quotientAvg μH f q ≤ quotientAvg μH g q :=
  integral_mono hf hg fun _ ↦ hfg _

/-- Compact support of `quotientAvg μH f` when `f : G → E` has compact support. -/
theorem HasCompactSupport.quotientAvg [TopologicalSpace G] [IsTopologicalGroup G]
    {H : Subgroup G} [IsClosed (H : Set G)] [MeasurableSpace H] [MeasurableMul H]
    (μH : Measure H) [μH.IsMulLeftInvariant] {f : G → E} (hsupp : HasCompactSupport f) :
    HasCompactSupport (quotientAvg μH f) := by
  refine HasCompactSupport.of_support_subset_isCompact
    (hsupp.image (continuous_coinduced_rng : Continuous ((↑) : G → G ⧸ H))) ?_
  intro q hq
  induction q using QuotientGroup.induction_on with
  | H x =>
    by_contra hx
    apply hq
    rw [quotientAvg_mk]
    have hzero : ∀ h : H, f (x * (h : G)) = 0 := fun h ↦ by
      by_contra hne
      have hmem : x * (h : G) ∈ tsupport f := subset_tsupport f hne
      have hmk : ((x * (h : G) : G) : G ⧸ H) = (x : G ⧸ H) := by
        rw [QuotientGroup.eq]
        simp [h.2]
      exact hx ⟨x * h, hmem, hmk⟩
    simp [hzero]

/-- Continuity of `quotientAvg μH f` for continuous compactly supported `f : G → E`. -/
theorem Continuous.quotientAvg_of_hasCompactSupport [TopologicalSpace G] [IsTopologicalGroup G]
    [LocallyCompactSpace G] {H : Subgroup G} [IsClosed (H : Set G)]
    [MeasurableSpace H] [BorelSpace H] (μH : Measure H) [μH.IsMulLeftInvariant]
    [IsFiniteMeasureOnCompacts μH] {f : G → E}
    (hf : Continuous f) (hsupp : HasCompactSupport f) :
    Continuous (quotientAvg μH f) := by
  rw [(QuotientGroup.isQuotientMap_mk H).continuous_iff]
  have hcomp : (quotientAvg μH f ∘ ((↑) : G → G ⧸ H)) = fun x ↦ ∫ h : H, f (x * h) ∂μH :=
    funext fun x ↦ quotientAvg_mk μH f x
  rw [hcomp, continuous_iff_continuousAt]
  intro x₀
  obtain ⟨K, hK_comp, hK_nhds⟩ := exists_compact_mem_nhds x₀
  let L : Set H := ((↑) : H → G) ⁻¹' (K⁻¹ * tsupport f)
  have hL_comp : IsCompact L := by
    have hmul : IsCompact (K⁻¹ * tsupport f) := hK_comp.inv.mul hsupp
    exact (IsClosed.isClosedEmbedding_subtypeVal ‹IsClosed (H : Set G)›).isCompact_preimage hmul
  have hcontOn : ContinuousOn (fun x ↦ ∫ h : H, f (x * h) ∂μH) K := by
    refine continuousOn_integral_of_compact_support hL_comp ?_ ?_
    · exact (hf.comp (continuous_fst.mul (continuous_subtype_val.comp continuous_snd))).continuousOn
    · intro x h hxK hhL
      apply image_eq_zero_of_notMem_tsupport
      intro hmem
      apply hhL
      change (h : G) ∈ K⁻¹ * tsupport f
      exact ⟨x⁻¹, Set.inv_mem_inv.mpr hxK, x * h, hmem, inv_mul_cancel_left x (h : G)⟩
  exact hcontOn.continuousAt hK_nhds

omit [NormedSpace ℝ E] in
/-- Compact support of each `H`-fiber `h ↦ f (x * h)` for a compactly supported `f : G → E`. -/
theorem HasCompactSupport.comp_mul_subgroup [TopologicalSpace G] [IsTopologicalGroup G]
    {H : Subgroup G} [IsClosed (H : Set G)] {f : G → E} (hsupp : HasCompactSupport f) (x : G) :
    HasCompactSupport (fun h : H ↦ f (x * h)) := by
  have hclosed : Topology.IsClosedEmbedding (fun h : H ↦ x * (h : G)) :=
    (Homeomorph.mulLeft x).isClosedEmbedding.comp
      (IsClosed.isClosedEmbedding_subtypeVal ‹IsClosed (H : Set G)›)
  exact hsupp.comp_isClosedEmbedding hclosed

omit [NormedSpace ℝ E] in
/-- Integrability of each `H`-fiber `h ↦ f (x * h)` for `f ∈ C_c(G, E)`. -/
theorem Continuous.integrable_mul_subgroup_of_hasCompactSupport [TopologicalSpace G]
    [IsTopologicalGroup G] {H : Subgroup G} [IsClosed (H : Set G)]
    [MeasurableSpace H] [OpensMeasurableSpace H] (μH : Measure H)
    [IsFiniteMeasureOnCompacts μH] {f : G → E}
    (hf : Continuous f) (hsupp : HasCompactSupport f) (x : G) :
    Integrable (fun h : H ↦ f (x * h)) μH :=
  (hf.comp (continuous_const.mul continuous_subtype_val)).integrable_of_hasCompactSupport
    (hsupp.comp_mul_subgroup x)

/-- The `ℝ`-linear averaging operator `quotientAvgCc μH : C_c(G, ℝ) →ₗ[ℝ] C_c(G ⧸ H, ℝ)`. -/
noncomputable def quotientAvgCc [TopologicalSpace G] [IsTopologicalGroup G]
    [LocallyCompactSpace G] {H : Subgroup G} [IsClosed (H : Set G)]
    [MeasurableSpace H] [BorelSpace H] (μH : Measure H) [μH.IsMulLeftInvariant]
    [IsFiniteMeasureOnCompacts μH] : C_c(G, ℝ) →ₗ[ℝ] C_c(G ⧸ H, ℝ) where
  toFun f :=
    { toFun := quotientAvg μH f
      continuous_toFun := f.continuous.quotientAvg_of_hasCompactSupport μH f.hasCompactSupport
      hasCompactSupport' := f.hasCompactSupport.quotientAvg μH }
  map_add' f g := by
    ext q
    exact quotientAvg_add μH q
      (f.continuous.integrable_mul_subgroup_of_hasCompactSupport μH f.hasCompactSupport q.out)
      (g.continuous.integrable_mul_subgroup_of_hasCompactSupport μH g.hasCompactSupport q.out)
  map_smul' c f := by
    ext q
    exact quotientAvg_smul μH c f q

@[simp]
lemma quotientAvgCc_apply [TopologicalSpace G] [IsTopologicalGroup G]
    [LocallyCompactSpace G] {H : Subgroup G} [IsClosed (H : Set G)]
    [MeasurableSpace H] [BorelSpace H] (μH : Measure H) [μH.IsMulLeftInvariant]
    [IsFiniteMeasureOnCompacts μH] (f : C_c(G, ℝ)) (q : G ⧸ H) :
    quotientAvgCc μH f q = quotientAvg μH f q := rfl

end QuotientAvg

/-! ### Lifting compact sets and surjectivity of `quotientAvgCc` -/

section Surjectivity

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G] {H : Subgroup G}

/-- Every compact set `K ⊆ G ⧸ H` is contained in the image of a compact set `L ⊆ G` under the
quotient map `G → G ⧸ H`. -/
theorem exists_isCompact_subset_image_mk {K : Set (G ⧸ H)} (hK : IsCompact K) :
    ∃ L : Set G, IsCompact L ∧ K ⊆ ((↑) : G → G ⧸ H) '' L := by
  have hcov : ∀ q ∈ K, ∃ U : Set G, IsOpen U ∧ IsCompact (closure U) ∧
      q ∈ ((↑) : G → G ⧸ H) '' U := fun q _ ↦ by
    obtain ⟨C, hC_comp, hC_nhds⟩ := exists_compact_mem_nhds q.out
    obtain ⟨U, hUC, hU_open, hqU⟩ := mem_nhds_iff.mp hC_nhds
    have hcl_comp : IsCompact (closure U) :=
      hC_comp.of_isClosed_subset isClosed_closure (closure_minimal hUC hC_comp.isClosed)
    exact ⟨U, hU_open, hcl_comp, q.out, hqU, QuotientGroup.out_eq' q⟩
  choose U hU_open hU_comp hU_mem using hcov
  let V : K → Set (G ⧸ H) := fun q ↦ ((↑) : G → G ⧸ H) '' U q.1 q.2
  have hV_open : ∀ q : K, IsOpen (V q) := fun q ↦
    QuotientGroup.isOpenMap_coe _ (hU_open q.1 q.2)
  have hK_sub : K ⊆ ⋃ q : K, V q := fun q hq ↦ mem_iUnion.mpr ⟨⟨q, hq⟩, hU_mem q hq⟩
  obtain ⟨s, hs⟩ := hK.elim_finite_subcover V hV_open hK_sub
  refine ⟨⋃ q ∈ s, closure (U q.1 q.2), s.isCompact_biUnion fun q _ ↦ hU_comp q.1 q.2, ?_⟩
  refine hs.trans ?_
  rintro x hx
  simp only [mem_iUnion] at hx
  rcases hx with ⟨q, hqs, g, hgU, rfl⟩
  exact ⟨g, mem_biUnion hqs (subset_closure hgU), rfl⟩

/-- Nonnegative lifting for `quotientAvgCc`: for every `φ ∈ C_c(G ⧸ H, ℝ)` with `0 ≤ φ`, there
exists `f ∈ C_c(G, ℝ)` with `0 ≤ f` and `quotientAvgCc μH f = φ`. -/
theorem exists_nonneg_quotientAvgCc_eq [IsClosed (H : Set G)] [MeasurableSpace H] [BorelSpace H]
    (μH : Measure H) [μH.IsHaarMeasure] {φ : C_c(G ⧸ H, ℝ)} (hφ : 0 ≤ φ) :
    ∃ f : C_c(G, ℝ), 0 ≤ f ∧ quotientAvgCc μH f = φ := by
  obtain ⟨L, hL_comp, hL_cov⟩ := exists_isCompact_subset_image_mk (H := H) φ.hasCompactSupport
  obtain ⟨ψ_cont, hψ_one, hψ_comp, -, hψ_Icc⟩ :=
    exists_continuousMap_one_of_isCompact_subset_isOpen hL_comp isOpen_univ (subset_univ L)
  let ψ : C_c(G, ℝ) := ⟨ψ_cont, hψ_comp⟩
  have hψ_nonneg : ∀ x : G, 0 ≤ ψ x := fun x ↦ (hψ_Icc x).1
  -- Show `quotientAvgCc μH ψ` is strictly positive on `tsupport φ`.
  have havg_pos : ∀ q ∈ tsupport φ, 0 < quotientAvgCc μH ψ q := by
    intro q hq
    obtain ⟨x, hxL, rfl⟩ := hL_cov hq
    rw [quotientAvgCc_apply, quotientAvg_mk]
    have hcont_fib : Continuous (fun h : H ↦ ψ (x * h)) :=
      ψ.continuous.comp (continuous_const.mul continuous_subtype_val)
    have hsupp_fib : HasCompactSupport (fun h : H ↦ ψ (x * h)) :=
      ψ.hasCompactSupport.comp_mul_subgroup x
    have h1 : ψ (x * (1 : H)) ≠ 0 := by
      simp only [Subgroup.coe_one, mul_one]
      have hx1 : ψ x = 1 := hψ_one hxL
      linarith
    exact hcont_fib.integral_pos_of_hasCompactSupport_nonneg_ne_zero hsupp_fib
      (fun h ↦ hψ_nonneg _) h1
  -- Define `g : G ⧸ H → ℝ` as `φ q / quotientAvgCc μH ψ q` on `tsupport φ`, `0` outside.
  let denom : G ⧸ H → ℝ := quotientAvgCc μH ψ
  let g : G ⧸ H → ℝ := fun q ↦ if denom q = 0 then 0 else φ q / denom q
  have hg_cont : Continuous g := by
    rw [continuous_iff_continuousAt]
    intro q
    by_cases hq : 0 < denom q
    · have hne : denom q ≠ 0 := hq.ne'
      have hopen : IsOpen {p : G ⧸ H | denom p ≠ 0} :=
        isOpen_ne.preimage (quotientAvgCc μH ψ).continuous
      have hEv : g =ᶠ[𝓝 q] fun p ↦ φ p / denom p :=
        Filter.eventually_of_mem (hopen.mem_nhds hne) fun p (hp : denom p ≠ 0) ↦
          ite_eq_right_iff.mpr fun h0 ↦ absurd h0 hp
      exact ((φ.continuous.continuousAt.div
        (quotientAvgCc μH ψ).continuous.continuousAt hne)).congr hEv.symm
    · have hnot : q ∉ tsupport φ := fun hmem ↦ hq (havg_pos q hmem)
      have hEv : g =ᶠ[𝓝 q] fun _ ↦ (0 : ℝ) := by
        refine Filter.eventually_of_mem ((isClosed_tsupport φ).isOpen_compl.mem_nhds hnot)
          fun p hp ↦ ?_
        have hφ0 : φ p = 0 := image_eq_zero_of_notMem_tsupport hp
        by_cases hd : denom p = 0 <;> simp [g, hd, hφ0]
      exact continuousAt_const.congr hEv.symm
  -- Lift via `f(x) := ψ(x) * g(xH)`.
  let f_fun : G → ℝ := fun x ↦ ψ x * g (x : G ⧸ H)
  have hf_cont : Continuous f_fun :=
    ψ.continuous.mul (hg_cont.comp (continuous_coinduced_rng : Continuous ((↑) : G → G ⧸ H)))
  have hf_supp : HasCompactSupport f_fun := ψ.hasCompactSupport.mul_right
  let f : C_c(G, ℝ) := ⟨⟨f_fun, hf_cont⟩, hf_supp⟩
  refine ⟨f, fun x ↦ ?_, ?_⟩
  · apply mul_nonneg (hψ_nonneg x)
    by_cases hd : denom (x : G ⧸ H) = 0
    · simp [g, hd]
    · simp only [g, hd, ↓reduceIte]
      exact div_nonneg (hφ (x : G ⧸ H)) (quotientAvg_nonneg μH hψ_nonneg _)
  · ext q
    induction q using QuotientGroup.induction_on with
    | H x =>
      rw [quotientAvgCc_apply, quotientAvg_mk]
      have hEq : (fun h : H ↦ f (x * h)) = fun h : H ↦ g (x : G ⧸ H) * ψ (x * h) := by
        ext h
        have hmk : ((x * (h : G) : G) : G ⧸ H) = (x : G ⧸ H) := by
          rw [QuotientGroup.eq]; simp [h.2]
        simp only [f, CompactlySupportedContinuousMap.coe_mk, ContinuousMap.coe_mk, f_fun, hmk]
        ring
      rw [hEq, integral_const_mul, ← quotientAvg_mk μH (ψ : G → ℝ) x]
      change g (x : G ⧸ H) * denom (x : G ⧸ H) = φ (x : G ⧸ H)
      by_cases hd : denom (x : G ⧸ H) = 0
      · have hnot : (x : G ⧸ H) ∉ tsupport φ := fun hmem ↦ (havg_pos _ hmem).ne' hd
        have hφ0 : φ (x : G ⧸ H) = 0 := image_eq_zero_of_notMem_tsupport hnot
        simp [g, hd, hφ0]
      · simp only [g, hd, ↓reduceIte]
        exact div_mul_cancel₀ _ hd

/-- Surjectivity of `quotientAvgCc μH : C_c(G, ℝ) →ₗ[ℝ] C_c(G ⧸ H, ℝ)`. -/
theorem surjective_quotientAvgCc [IsClosed (H : Set G)] [MeasurableSpace H] [BorelSpace H]
    (μH : Measure H) [μH.IsHaarMeasure] : Function.Surjective (quotientAvgCc μH) := by
  intro φ
  let φ_pos : C_c(G ⧸ H, ℝ) :=
    { toFun := fun q ↦ max (φ q) 0
      continuous_toFun := φ.continuous.max continuous_const
      hasCompactSupport' := HasCompactSupport.of_support_subset_isCompact φ.hasCompactSupport
        fun q hq ↦ subset_tsupport φ fun h0 ↦ hq (by simp [h0]) }
  let φ_neg : C_c(G ⧸ H, ℝ) :=
    { toFun := fun q ↦ max (-φ q) 0
      continuous_toFun := φ.continuous.neg.max continuous_const
      hasCompactSupport' := HasCompactSupport.of_support_subset_isCompact φ.hasCompactSupport
        fun q hq ↦ subset_tsupport φ fun h0 ↦ hq (by simp [h0]) }
  obtain ⟨f_pos, -, hf_pos⟩ :=
    exists_nonneg_quotientAvgCc_eq μH (φ := φ_pos) fun _ ↦ le_max_right _ _
  obtain ⟨f_neg, -, hf_neg⟩ :=
    exists_nonneg_quotientAvgCc_eq μH (φ := φ_neg) fun _ ↦ le_max_right _ _
  refine ⟨f_pos - f_neg, ?_⟩
  rw [map_sub, hf_pos, hf_neg]
  ext q
  simp only [CompactlySupportedContinuousMap.coe_sub, Pi.sub_apply, φ_pos, φ_neg,
    CompactlySupportedContinuousMap.coe_mk, ContinuousMap.coe_mk]
  exact max_zero_sub_max_neg_zero_eq_self (φ q)

end Surjectivity

/-! ### Modular compatibility and Weil's cancellation lemma -/

section ModularCompatibility

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G]

/-- Helper: if a locally compact group admits a bi-invariant Haar measure, its modular character
is identically `1`. -/
private lemma modularCharacter_eq_one_of_biInvariant {K : Type*} [Group K] [TopologicalSpace K]
    [IsTopologicalGroup K] [LocallyCompactSpace K] [MeasurableSpace K] [BorelSpace K]
    (μ : Measure K) [μ.IsHaarMeasure] [μ.IsMulRightInvariant] (k : K) :
    Measure.modularCharacter k = 1 := by
  change Measure.modularCharacterFun k = 1
  rw [Measure.modularCharacterFun_eq_haarScalarFactor μ k]
  simp only [map_mul_right_eq_self, Measure.haarScalarFactor_self]

/-- Every commutative locally compact group satisfies modular compatibility for every locally
compact subgroup `H`. -/
lemma modularCharacter_eq_of_commGroup {A : Type*} [CommGroup A] [TopologicalSpace A]
    [IsTopologicalGroup A] [LocallyCompactSpace A] (H : Subgroup A)
    [LocallyCompactSpace H] (h : H) :
    Measure.modularCharacter (h : A) = Measure.modularCharacter h := by
  borelize A ↥H
  have hA : Measure.modularCharacter (h : A) = 1 :=
    modularCharacter_eq_one_of_biInvariant (Measure.haar : Measure A) (h : A)
  have hH : Measure.modularCharacter h = 1 :=
    modularCharacter_eq_one_of_biInvariant (Measure.haar : Measure H) h
  rw [hA, hH]

omit [T2Space G] in
/-- Any pair of unimodular locally compact groups (`μG` and `μH` both bi-invariant Haar measures)
satisfies modular compatibility automatically. -/
lemma modularCharacter_eq_of_isMulRightInvariant {H : Subgroup G}
    [LocallyCompactSpace H] [MeasurableSpace G] [BorelSpace G] (μG : Measure G) [μG.IsHaarMeasure]
    [μG.IsMulRightInvariant] [MeasurableSpace H] [BorelSpace H] (μH : Measure H)
    [μH.IsHaarMeasure] [μH.IsMulRightInvariant] (h : H) :
    Measure.modularCharacter (h : G) = Measure.modularCharacter h := by
  rw [modularCharacter_eq_one_of_biInvariant μG (h : G),
    modularCharacter_eq_one_of_biInvariant μH h]

/-- Weil's cancellation lemma: under the modular compatibility condition
`∀ h : H, Measure.modularCharacter (h : G) = Measure.modularCharacter h`, if `f ∈ C_c(G, ℝ)` has
vanishing coset average `quotientAvg μH f = 0`, then `∫ x, f x ∂μG = 0`. -/
theorem integral_eq_zero_of_quotientAvg_eq_zero {H : Subgroup G} [IsClosed (H : Set G)]
    [LocallyCompactSpace H] [MeasurableSpace G] [BorelSpace G] (μG : Measure G) [μG.IsHaarMeasure]
    [MeasurableSpace H] [BorelSpace H] (μH : Measure H) [μH.IsHaarMeasure]
    (hmod : ∀ h : H, Measure.modularCharacter (h : G) = Measure.modularCharacter h)
    {f : C_c(G, ℝ)} (hf : quotientAvg μH f = 0) :
    ∫ x, f x ∂μG = 0 := by
  -- Construct `φ ∈ C_c(G ⧸ H, ℝ)` with `φ = 1` on the image of `tsupport f`.
  have hK_comp : IsCompact (((↑) : G → G ⧸ H) '' tsupport f) :=
    f.hasCompactSupport.image (continuous_coinduced_rng : Continuous ((↑) : G → G ⧸ H))
  obtain ⟨φ_cont, hφ_one, hφ_comp, -, hφ_Icc⟩ :=
    exists_continuousMap_one_of_isCompact_subset_isOpen hK_comp isOpen_univ (subset_univ _)
  let φ : C_c(G ⧸ H, ℝ) := ⟨φ_cont, hφ_comp⟩
  obtain ⟨g, -, hg_eq⟩ := exists_nonneg_quotientAvgCc_eq μH (φ := φ) fun q ↦ (hφ_Icc q).1
  -- For every `x ∈ G`, `f x * quotientAvg μH g (xH) = f x`.
  have hfg_eq : ∀ x : G, f x = f x * ∫ h : H, g (x * h) ∂μH := fun x ↦ by
    by_cases hx : x ∈ tsupport f
    · have h1 : ∫ h : H, g (x * h) ∂μH = 1 := by
        rw [← quotientAvg_mk μH (g : G → ℝ) x, ← quotientAvgCc_apply μH g, hg_eq]
        exact hφ_one (mem_image_of_mem _ hx)
      rw [h1, mul_one]
    · simp [image_eq_zero_of_notMem_tsupport hx]
  -- Fubini on `F(x, h) := f x * g (x * h)` (compactly supported in `G × H`).
  let F : G × H → ℝ := fun p ↦ f p.1 * g (p.1 * p.2)
  have hF_cont : Continuous F :=
    (f.continuous.comp continuous_fst).mul
      (g.continuous.comp (continuous_fst.mul (continuous_subtype_val.comp continuous_snd)))
  have hF_supp : HasCompactSupport F := by
    let L : Set H := ((↑) : H → G) ⁻¹' ((tsupport f)⁻¹ * tsupport g)
    have hL_comp : IsCompact L :=
      (IsClosed.isClosedEmbedding_subtypeVal ‹IsClosed (H : Set G)›).isCompact_preimage
        (f.hasCompactSupport.inv.mul g.hasCompactSupport)
    refine HasCompactSupport.of_support_subset_isCompact (f.hasCompactSupport.prod hL_comp) ?_
    rintro ⟨x, h⟩ hxh
    have hfx : f x ≠ 0 := fun h0 ↦ hxh (by simp [F, h0])
    have hgxh : g (x * h) ≠ 0 := fun h0 ↦ hxh (by simp [F, h0])
    refine ⟨subset_tsupport f hfx, ?_⟩
    exact ⟨x⁻¹, Set.inv_mem_inv.mpr (subset_tsupport f hfx),
      x * h, subset_tsupport g hgxh, inv_mul_cancel_left x (h : G)⟩
  have hstep1 : ∫ x, f x ∂μG = ∫ h : H, (∫ x, f x * g (x * h) ∂μG) ∂μH := by
    calc ∫ x, f x ∂μG
        = ∫ x, (∫ h : H, f x * g (x * h) ∂μH) ∂μG := by
          congr 1 with x
          rw [integral_const_mul, ← hfg_eq x]
      _ = ∫ h : H, (∫ x, f x * g (x * h) ∂μG) ∂μH :=
          integral_integral_swap_of_hasCompactSupport hF_cont hF_supp
  -- Change variables `x ↦ x * h⁻¹` in the inner `G`-integral using `TauCeti.integral_mul_right`.
  let Φ : H → ℝ := fun h ↦ ∫ x, f (x * h) * g x ∂μG
  have hinner : ∀ h : H,
      ∫ x, f x * g (x * h) ∂μG = (Measure.modularCharacter h : ℝ) * Φ h⁻¹ := fun h ↦ by
    let ψh : G → ℝ := fun x ↦ f (x * (h⁻¹ : H)) * g x
    have hψh_cont : Continuous ψh :=
      (f.continuous.comp (continuous_id.mul continuous_const)).mul g.continuous
    have hψh_supp : HasCompactSupport ψh := g.hasCompactSupport.mul_left
    have htrans := TauCeti.integral_mul_right_eq_modularCharacter_smul (μ := μG) hψh_cont hψh_supp
      (h : G)
    have hsimp : (fun x ↦ ψh (x * h)) = fun x ↦ f x * g (x * h) := by
      ext x
      simp [ψh, mul_assoc]
    rw [hsimp, smul_eq_mul, hmod h] at htrans
    exact htrans
  -- Continuity and compact support of `Φ : H → ℝ` for the inversion formula on `H`.
  have hΦ_cont : Continuous Φ := by
    have hcontOn : ContinuousOn Φ univ := by
      refine continuousOn_integral_of_compact_support g.hasCompactSupport ?_ ?_
      · exact ((f.continuous.comp
          (continuous_snd.mul (continuous_subtype_val.comp continuous_fst))).mul
          (g.continuous.comp continuous_snd)).continuousOn
      · intro h x _ hx
        simp [image_eq_zero_of_notMem_tsupport hx]
    rwa [continuousOn_univ] at hcontOn
  have hΦ_supp : HasCompactSupport Φ := by
    let L : Set H := ((↑) : H → G) ⁻¹' ((tsupport g)⁻¹ * tsupport f)
    have hL_comp : IsCompact L :=
      (IsClosed.isClosedEmbedding_subtypeVal ‹IsClosed (H : Set G)›).isCompact_preimage
        (g.hasCompactSupport.inv.mul f.hasCompactSupport)
    refine HasCompactSupport.of_support_subset_isCompact hL_comp fun h hh ↦ ?_
    by_contra hhL
    apply hh
    have hzero : ∀ x : G, f (x * h) * g x = 0 := fun x ↦ by
      by_cases hxg : x ∈ tsupport g
      · have hxnot : x * (h : G) ∉ tsupport f := fun hxf ↦ hhL <| by
          change (h : G) ∈ (tsupport g)⁻¹ * tsupport f
          exact ⟨x⁻¹, Set.inv_mem_inv.mpr hxg, x * h, hxf, inv_mul_cancel_left x (h : G)⟩
        simp [image_eq_zero_of_notMem_tsupport hxnot]
      · simp [image_eq_zero_of_notMem_tsupport hxg]
    simp [Φ, hzero]
  -- Fubini on `F'(h, x) := f (x * h) * g x`.
  let F' : H × G → ℝ := fun p ↦ f (p.2 * p.1) * g p.2
  have hF'_cont : Continuous F' :=
    (f.continuous.comp (continuous_snd.mul (continuous_subtype_val.comp continuous_fst))).mul
      (g.continuous.comp continuous_snd)
  have hF'_supp : HasCompactSupport F' := by
    let L : Set H := ((↑) : H → G) ⁻¹' ((tsupport g)⁻¹ * tsupport f)
    have hL_comp : IsCompact L :=
      (IsClosed.isClosedEmbedding_subtypeVal ‹IsClosed (H : Set G)›).isCompact_preimage
        (g.hasCompactSupport.inv.mul f.hasCompactSupport)
    refine HasCompactSupport.of_support_subset_isCompact (hL_comp.prod g.hasCompactSupport) ?_
    rintro ⟨h, x⟩ hhx
    have hfxh : f (x * h) ≠ 0 := fun h0 ↦ hhx (by simp [F', h0])
    have hgx : g x ≠ 0 := fun h0 ↦ hhx (by simp [F', h0])
    refine ⟨?_, subset_tsupport g hgx⟩
    exact ⟨x⁻¹, Set.inv_mem_inv.mpr (subset_tsupport g hgx),
      x * h, subset_tsupport f hfxh, inv_mul_cancel_left x (h : G)⟩
  calc ∫ x, f x ∂μG
      = ∫ h : H, (Measure.modularCharacter h : ℝ) * Φ h⁻¹ ∂μH := by
        rw [hstep1]
        congr 1 with h
        exact hinner h
    _ = ∫ h : H, Φ h ∂μH :=
        TauCeti.integral_modularCharacter_smul_inv_eq_self (μ := μH) hΦ_cont hΦ_supp
    _ = ∫ x, (∫ h : H, f (x * h) * g x ∂μH) ∂μG :=
        integral_integral_swap_of_hasCompactSupport hF'_cont hF'_supp
    _ = ∫ x, (quotientAvg μH f (x : G ⧸ H)) * g x ∂μG := by
        congr 1 with x
        rw [integral_mul_const, ← quotientAvg_mk μH (f : G → ℝ) x]
    _ = 0 := by
        have hzero : ∀ x : G, quotientAvg μH (f : G → ℝ) (x : G ⧸ H) = 0 :=
          fun x ↦ congrFun hf (x : G ⧸ H)
        simp [hzero]

/-- Monotonicity corollary of Weil's cancellation lemma: if `quotientAvg μH f = quotientAvg μH g`
for `f, g ∈ C_c(G, ℝ)`, then `∫ x, f x ∂μG = ∫ x, g x ∂μG`. -/
theorem integral_eq_of_quotientAvg_eq {H : Subgroup G} [IsClosed (H : Set G)]
    [LocallyCompactSpace H] [MeasurableSpace G] [BorelSpace G] (μG : Measure G) [μG.IsHaarMeasure]
    [MeasurableSpace H] [BorelSpace H] (μH : Measure H) [μH.IsHaarMeasure]
    (hmod : ∀ h : H, Measure.modularCharacter (h : G) = Measure.modularCharacter h)
    {f g : C_c(G, ℝ)} (hfg : quotientAvg μH f = quotientAvg μH g) :
    ∫ x, f x ∂μG = ∫ x, g x ∂μG := by
  have hsub : quotientAvg μH (f - g : C_c(G, ℝ)) = 0 := by
    ext q
    change quotientAvgCc μH (f - g) q = 0
    rw [map_sub]
    simp only [CompactlySupportedContinuousMap.coe_sub, Pi.sub_apply, quotientAvgCc_apply, hfg,
      sub_self]
  have hzero := integral_eq_zero_of_quotientAvg_eq_zero μG μH hmod hsub
  have hint_sub : ∫ x, (f - g : C_c(G, ℝ)) x ∂μG = (∫ x, f x ∂μG) - ∫ x, g x ∂μG :=
    integral_sub f.integrable g.integrable
  linarith

end ModularCompatibility

/-! ### Canonical quotient Radon measure and uniqueness -/

section QuotientRadonMeasure

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G] {H : Subgroup G} [IsClosed (H : Set G)]

/-- The positive `ℝ`-linear functional on `C_c(G ⧸ H, ℝ)` assigning `∫ x, f x ∂μG` to
`quotientAvgCc μH f` whenever the modular compatibility condition `hmod` holds. -/
noncomputable def quotientRadonFunctional [LocallyCompactSpace H] [MeasurableSpace G]
    [BorelSpace G] (μG : Measure G) [μG.IsHaarMeasure] [MeasurableSpace H] [BorelSpace H]
    (μH : Measure H) [μH.IsHaarMeasure]
    (hmod : ∀ h : H, Measure.modularCharacter (h : G) = Measure.modularCharacter h) :
    C_c(G ⧸ H, ℝ) →ₚ[ℝ] ℝ where
  toFun φ := ∫ x, (surjective_quotientAvgCc μH φ).choose x ∂μG
  map_add' φ ψ := by
    let f := (surjective_quotientAvgCc μH φ).choose
    let g := (surjective_quotientAvgCc μH ψ).choose
    let h := (surjective_quotientAvgCc μH (φ + ψ)).choose
    have hf : quotientAvgCc μH f = φ := (surjective_quotientAvgCc μH φ).choose_spec
    have hg : quotientAvgCc μH g = ψ := (surjective_quotientAvgCc μH ψ).choose_spec
    have hh : quotientAvgCc μH h = φ + ψ := (surjective_quotientAvgCc μH (φ + ψ)).choose_spec
    have hEq : quotientAvg μH h = quotientAvg μH (f + g : C_c(G, ℝ)) := by
      ext q
      change quotientAvgCc μH h q = quotientAvgCc μH (f + g) q
      rw [map_add, hh, hf, hg]
    calc ∫ x, h x ∂μG
        = ∫ x, (f + g : C_c(G, ℝ)) x ∂μG := integral_eq_of_quotientAvg_eq μG μH hmod hEq
      _ = (∫ x, f x ∂μG) + ∫ x, g x ∂μG := integral_add f.integrable g.integrable
  map_smul' c φ := by
    let f := (surjective_quotientAvgCc μH φ).choose
    let h := (surjective_quotientAvgCc μH (c • φ)).choose
    have hf : quotientAvgCc μH f = φ := (surjective_quotientAvgCc μH φ).choose_spec
    have hh : quotientAvgCc μH h = c • φ := (surjective_quotientAvgCc μH (c • φ)).choose_spec
    have hEq : quotientAvg μH h = quotientAvg μH (c • f : C_c(G, ℝ)) := by
      ext q
      change quotientAvgCc μH h q = quotientAvgCc μH (c • f) q
      rw [map_smul, hh, hf]
    calc ∫ x, h x ∂μG
        = ∫ x, (c • f : C_c(G, ℝ)) x ∂μG := integral_eq_of_quotientAvg_eq μG μH hmod hEq
      _ = c * ∫ x, f x ∂μG := integral_smul c (f : G → ℝ)
  monotone' φ ψ hφψ := by
    have hnonneg : 0 ≤ ψ - φ := sub_nonneg.mpr hφψ
    obtain ⟨k, hk_nonneg, hk_eq⟩ := exists_nonneg_quotientAvgCc_eq μH hnonneg
    let f := (surjective_quotientAvgCc μH φ).choose
    let g := (surjective_quotientAvgCc μH ψ).choose
    have hf : quotientAvgCc μH f = φ := (surjective_quotientAvgCc μH φ).choose_spec
    have hg : quotientAvgCc μH g = ψ := (surjective_quotientAvgCc μH ψ).choose_spec
    have hEq : quotientAvg μH g = quotientAvg μH (f + k : C_c(G, ℝ)) := by
      ext q
      change quotientAvgCc μH g q = quotientAvgCc μH (f + k) q
      rw [map_add, hg, hf, hk_eq, add_sub_cancel]
    have hadd : ∫ x, g x ∂μG = (∫ x, f x ∂μG) + ∫ x, k x ∂μG := by
      rw [integral_eq_of_quotientAvg_eq μG μH hmod hEq]
      exact integral_add f.integrable k.integrable
    have hk_int : 0 ≤ ∫ x, k x ∂μG := integral_nonneg fun x ↦ hk_nonneg x
    linarith

/-- Evaluation of `quotientRadonFunctional` on any coset average `quotientAvgCc μH f`. -/
@[simp]
theorem quotientRadonFunctional_quotientAvgCc [LocallyCompactSpace H] [MeasurableSpace G]
    [BorelSpace G] (μG : Measure G) [μG.IsHaarMeasure] [MeasurableSpace H] [BorelSpace H]
    (μH : Measure H) [μH.IsHaarMeasure]
    (hmod : ∀ h : H, Measure.modularCharacter (h : G) = Measure.modularCharacter h)
    (f : C_c(G, ℝ)) :
    quotientRadonFunctional μG μH hmod (quotientAvgCc μH f) = ∫ x, f x ∂μG := by
  let g := (surjective_quotientAvgCc μH (quotientAvgCc μH f)).choose
  have hg : quotientAvgCc μH g = quotientAvgCc μH f :=
    (surjective_quotientAvgCc μH (quotientAvgCc μH f)).choose_spec
  have hEq : quotientAvg μH g = quotientAvg μH f := by
    ext q
    exact DFunLike.congr_fun hg q
  exact integral_eq_of_quotientAvg_eq μG μH hmod hEq

/-- The canonical regular `G`-invariant quotient Radon measure on `G ⧸ H` associated with Haar
measures `μG` on `G` and `μH` on `H` satisfying modular compatibility `hmod`. -/
noncomputable def quotientRadonMeasure [LocallyCompactSpace H] [MeasurableSpace G] [BorelSpace G]
    (μG : Measure G) [μG.IsHaarMeasure] [MeasurableSpace H] [BorelSpace H] (μH : Measure H)
    [μH.IsHaarMeasure] [MeasurableSpace (G ⧸ H)] [BorelSpace (G ⧸ H)]
    (hmod : ∀ h : H, Measure.modularCharacter (h : G) = Measure.modularCharacter h) :
    Measure (G ⧸ H) :=
  RealRMK.rieszMeasure (quotientRadonFunctional μG μH hmod)

/-- `quotientRadonMeasure` is a regular Borel measure on `G ⧸ H`. -/
instance regular_quotientRadonMeasure [LocallyCompactSpace H] [MeasurableSpace G] [BorelSpace G]
    (μG : Measure G) [μG.IsHaarMeasure] [MeasurableSpace H] [BorelSpace H] (μH : Measure H)
    [μH.IsHaarMeasure] [MeasurableSpace (G ⧸ H)] [BorelSpace (G ⧸ H)]
    (hmod : ∀ h : H, Measure.modularCharacter (h : G) = Measure.modularCharacter h) :
    (quotientRadonMeasure μG μH hmod).Regular :=
  RealRMK.regular_rieszMeasure _

/-- Weil's integral formula on `C_c(G, ℝ)` for `quotientRadonMeasure`. -/
theorem integral_quotientAvg_quotientRadonMeasure [LocallyCompactSpace H] [MeasurableSpace G]
    [BorelSpace G] (μG : Measure G) [μG.IsHaarMeasure] [MeasurableSpace H] [BorelSpace H]
    (μH : Measure H) [μH.IsHaarMeasure] [MeasurableSpace (G ⧸ H)] [BorelSpace (G ⧸ H)]
    (hmod : ∀ h : H, Measure.modularCharacter (h : G) = Measure.modularCharacter h)
    (f : C_c(G, ℝ)) :
    ∫ q, quotientAvg μH f q ∂(quotientRadonMeasure μG μH hmod) = ∫ x, f x ∂μG := by
  have h1 := RealRMK.integral_rieszMeasure (quotientRadonFunctional μG μH hmod) (quotientAvgCc μH f)
  simpa only [quotientRadonMeasure, quotientAvgCc_apply, quotientRadonFunctional_quotientAvgCc]
    using h1

/-- Predicate characterizing a regular Borel measure `ν` on `G ⧸ H` that satisfies Weil's integral
formula with respect to `μG` on `G` and `μH` on `H` for every compactly supported continuous
real-valued function `f ∈ C_c(G, ℝ)`. -/
def IsWeilQuotientMeasure [MeasurableSpace G] [MeasurableSpace H] [MeasurableSpace (G ⧸ H)]
    (μG : Measure G) (μH : Measure H) (ν : Measure (G ⧸ H)) : Prop :=
  ν.Regular ∧ ∀ f : C_c(G, ℝ), ∫ q, quotientAvg μH f q ∂ν = ∫ x, f x ∂μG

/-- `quotientRadonMeasure` satisfies `IsWeilQuotientMeasure`. -/
theorem isWeilQuotientMeasure_quotientRadonMeasure [LocallyCompactSpace H] [MeasurableSpace G]
    [BorelSpace G] (μG : Measure G) [μG.IsHaarMeasure] [MeasurableSpace H] [BorelSpace H]
    (μH : Measure H) [μH.IsHaarMeasure] [MeasurableSpace (G ⧸ H)] [BorelSpace (G ⧸ H)]
    (hmod : ∀ h : H, Measure.modularCharacter (h : G) = Measure.modularCharacter h) :
    IsWeilQuotientMeasure μG μH (quotientRadonMeasure μG μH hmod) :=
  ⟨inferInstance, integral_quotientAvg_quotientRadonMeasure μG μH hmod⟩

/-- Uniqueness of the Weil quotient measure among regular measures on `G ⧸ H`. -/
theorem IsWeilQuotientMeasure.unique [MeasurableSpace G] {μG : Measure G}
    [MeasurableSpace H] [BorelSpace H] {μH : Measure H} [μH.IsHaarMeasure]
    [MeasurableSpace (G ⧸ H)] [BorelSpace (G ⧸ H)] {ν₁ ν₂ : Measure (G ⧸ H)}
    (h₁ : IsWeilQuotientMeasure μG μH ν₁) (h₂ : IsWeilQuotientMeasure μG μH ν₂) :
    ν₁ = ν₂ := by
  have : ν₁.Regular := h₁.1
  have : ν₂.Regular := h₂.1
  refine Measure.ext_of_integral_eq_on_compactlySupported fun φ ↦ ?_
  obtain ⟨f, rfl⟩ := surjective_quotientAvgCc μH φ
  rw [show (fun q ↦ quotientAvgCc μH f q) = quotientAvg μH f from rfl, h₁.2 f, h₂.2 f]

/-- Every regular measure satisfying Weil's integral formula on `C_c(G, ℝ)` equals
`quotientRadonMeasure`. -/
theorem IsWeilQuotientMeasure.eq_quotientRadonMeasure [LocallyCompactSpace H] [MeasurableSpace G]
    [BorelSpace G] {μG : Measure G} [μG.IsHaarMeasure] [MeasurableSpace H] [BorelSpace H]
    {μH : Measure H} [μH.IsHaarMeasure] [MeasurableSpace (G ⧸ H)] [BorelSpace (G ⧸ H)]
    (hmod : ∀ h : H, Measure.modularCharacter (h : G) = Measure.modularCharacter h)
    {ν : Measure (G ⧸ H)} (hν : IsWeilQuotientMeasure μG μH ν) :
    ν = quotientRadonMeasure μG μH hmod :=
  hν.unique (isWeilQuotientMeasure_quotientRadonMeasure μG μH hmod)

/-- Every Weil quotient measure `ν` is left `G`-invariant (`SMulInvariantMeasure G (G ⧸ H) ν`). -/
theorem IsWeilQuotientMeasure.smulInvariantMeasure [MeasurableSpace G] [BorelSpace G]
    {μG : Measure G} [μG.IsHaarMeasure] [MeasurableSpace H] [BorelSpace H] {μH : Measure H}
    [μH.IsHaarMeasure] [MeasurableSpace (G ⧸ H)] [BorelSpace (G ⧸ H)]
    {ν : Measure (G ⧸ H)} (hν : IsWeilQuotientMeasure μG μH ν) :
    SMulInvariantMeasure G (G ⧸ H) ν := by
  have : ν.Regular := hν.1
  refine ⟨fun g ↦ ?_⟩
  let e : (G ⧸ H) ≃ₜ (G ⧸ H) := Homeomorph.smul g
  have hreg_map : (Measure.map (g • ·) ν).Regular := Measure.Regular.map (μ := ν) e
  have hmap_eq : Measure.map (g • ·) ν = ν := by
    refine Measure.ext_of_integral_eq_on_compactlySupported fun φ ↦ ?_
    obtain ⟨f, rfl⟩ := surjective_quotientAvgCc μH φ
    have hint_map : ∫ x, quotientAvgCc μH f x ∂Measure.map (g • ·) ν =
        ∫ x, quotientAvgCc μH f (g • x) ∂ν :=
      integral_map (continuous_const_smul g).measurable.aemeasurable
        (quotientAvgCc μH f).continuous.aestronglyMeasurable
    rw [hint_map]
    let fg : C_c(G, ℝ) :=
      { toFun := fun x ↦ f (g * x)
        continuous_toFun := f.continuous.comp (continuous_const.mul continuous_id)
        hasCompactSupport' := f.hasCompactSupport.comp_homeomorph (Homeomorph.mulLeft g) }
    have havg : (fun q ↦ quotientAvgCc μH f (g • q)) = quotientAvg μH fg := by
      ext q
      exact (quotientAvg_left_translate μH (f : G → ℝ) g q).symm
    rw [havg, hν.2 fg, show (fun q ↦ quotientAvgCc μH f q) = quotientAvg μH f from rfl, hν.2 f]
    exact integral_mul_left_eq_self (f : G → ℝ) g
  intro s hs
  have hpre : Measure.map (g • ·) ν s = ν ((g • ·) ⁻¹' s) :=
    Measure.map_apply (continuous_const_smul g).measurable hs
  rw [← hpre, hmap_eq]

/-- `quotientRadonMeasure` is left `G`-invariant. -/
instance smulInvariantMeasure_quotientRadonMeasure [LocallyCompactSpace H] [MeasurableSpace G]
    [BorelSpace G] (μG : Measure G) [μG.IsHaarMeasure] [MeasurableSpace H] [BorelSpace H]
    (μH : Measure H) [μH.IsHaarMeasure] [MeasurableSpace (G ⧸ H)] [BorelSpace (G ⧸ H)]
    (hmod : ∀ h : H, Measure.modularCharacter (h : G) = Measure.modularCharacter h) :
    SMulInvariantMeasure G (G ⧸ H) (quotientRadonMeasure μG μH hmod) :=
  (isWeilQuotientMeasure_quotientRadonMeasure μG μH hmod).smulInvariantMeasure

/-- Every Weil quotient measure is positive on nonempty open sets (`IsOpenPosMeasure ν`). -/
theorem IsWeilQuotientMeasure.isOpenPosMeasure [MeasurableSpace G] [BorelSpace G]
    {μG : Measure G} [μG.IsHaarMeasure] [MeasurableSpace H] [BorelSpace H] {μH : Measure H}
    [μH.IsHaarMeasure] [MeasurableSpace (G ⧸ H)]
    {ν : Measure (G ⧸ H)} (hν : IsWeilQuotientMeasure μG μH ν) :
    ν.IsOpenPosMeasure := by
  have : ν.Regular := hν.1
  refine ⟨fun U hU hUne ↦ ?_⟩
  obtain ⟨q₀, hq₀⟩ := hUne
  obtain ⟨φ_cont, hφ_one, hφ_comp, hφ_sub, hφ_Icc⟩ :=
    exists_continuousMap_one_of_isCompact_subset_isOpen isCompact_singleton hU
      (singleton_subset_iff.mpr hq₀)
  let φ : C_c(G ⧸ H, ℝ) := ⟨φ_cont, hφ_comp⟩
  obtain ⟨f, hf_nonneg, hf_eq⟩ := exists_nonneg_quotientAvgCc_eq μH (φ := φ) fun q ↦ (hφ_Icc q).1
  -- Show `∫ q, φ q ∂ν > 0` using positivity of `μG` on `f`.
  have hf_ne : ∃ x : G, f x ≠ 0 := by
    by_contra hall
    push Not at hall
    have h0 : quotientAvgCc μH f q₀ = 0 := by
      rw [quotientAvgCc_apply, quotientAvg]
      simp [hall]
    rw [hf_eq] at h0
    have h1 : φ q₀ = 1 := hφ_one (mem_singleton q₀)
    linarith
  obtain ⟨x₀, hx₀⟩ := hf_ne
  have hpos_G : 0 < ∫ x, f x ∂μG :=
    f.continuous.integral_pos_of_hasCompactSupport_nonneg_ne_zero f.hasCompactSupport hf_nonneg hx₀
  have hpos_Q : 0 < ∫ q, φ q ∂ν := by
    rw [← hf_eq]
    simpa only [quotientAvgCc_apply, hν.2 f] using hpos_G
  intro hU0
  have hzero_Q : ∫ q, φ q ∂ν = 0 := by
    have hae : (fun q ↦ φ q) =ᵐ[ν] fun _ ↦ (0 : ℝ) := by
      filter_upwards [compl_mem_ae_iff.mpr hU0] with q hq
      exact image_eq_zero_of_notMem_tsupport fun hmem ↦ hq (hφ_sub hmem)
    rw [integral_congr_ae hae, integral_zero]
  linarith

omit [T2Space G] in
/-- Banach-space Weil's integral formula for continuous compactly supported functions
`f : G → B`: if `ν` is a Weil quotient measure, then
`∫ q, quotientAvg μH f q ∂ν = ∫ x, f x ∂μG`. -/
theorem IsWeilQuotientMeasure.integral_quotientAvg_of_hasCompactSupport
    {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]
    [MeasurableSpace G] [BorelSpace G] {μG : Measure G} [IsFiniteMeasureOnCompacts μG]
    [MeasurableSpace H] [BorelSpace H] {μH : Measure H} [μH.IsMulLeftInvariant]
    [IsFiniteMeasureOnCompacts μH] [MeasurableSpace (G ⧸ H)] [BorelSpace (G ⧸ H)]
    {ν : Measure (G ⧸ H)} (hν : IsWeilQuotientMeasure μG μH ν)
    {f : G → B} (hf : Continuous f) (hsupp : HasCompactSupport f) :
    ∫ q, quotientAvg μH f q ∂ν = ∫ x, f x ∂μG := by
  have : ν.Regular := hν.1
  by_cases hB : CompleteSpace B
  · refine (SeparatingDual.eq_iff_forall_dual_eq (R := ℝ)).mpr fun L ↦ ?_
    have hcont_avg : Continuous (quotientAvg μH f) :=
      hf.quotientAvg_of_hasCompactSupport μH hsupp
    have hsupp_avg : HasCompactSupport (quotientAvg μH f) := hsupp.quotientAvg μH
    have hint_avg : Integrable (quotientAvg μH f) ν :=
      hcont_avg.integrable_of_hasCompactSupport hsupp_avg
    have hint_f : Integrable f μG := hf.integrable_of_hasCompactSupport hsupp
    rw [← L.integral_comp_comm hint_avg, ← L.integral_comp_comm hint_f]
    have hcomp : (fun q ↦ L (quotientAvg μH f q)) = quotientAvg μH (fun x ↦ L (f x)) := by
      ext q
      exact quotientAvg_comp_continuousLinearMap μH L q
        (hf.integrable_mul_subgroup_of_hasCompactSupport μH hsupp q.out)
    rw [hcomp]
    let Lf : C_c(G, ℝ) := ⟨⟨fun x ↦ L (f x), L.continuous.comp hf⟩, hsupp.comp_left L.map_zero⟩
    exact hν.2 Lf
  · simp [integral_of_not_completeSpace hB]

/-- When `H` is a closed normal subgroup of `G`, `quotientRadonMeasure μG μH hmod` is a left Haar
measure on the quotient topological group `G ⧸ H`. -/
theorem isHaarMeasure_quotientRadonMeasure [H.Normal] [LocallyCompactSpace H] [MeasurableSpace G]
    [BorelSpace G] (μG : Measure G) [μG.IsHaarMeasure] [MeasurableSpace H] [BorelSpace H]
    (μH : Measure H) [μH.IsHaarMeasure] [MeasurableSpace (G ⧸ H)] [BorelSpace (G ⧸ H)]
    (hmod : ∀ h : H, Measure.modularCharacter (h : G) = Measure.modularCharacter h) :
    (quotientRadonMeasure μG μH hmod).IsHaarMeasure := by
  have hweil := isWeilQuotientMeasure_quotientRadonMeasure μG μH hmod
  have : (quotientRadonMeasure μG μH hmod).IsOpenPosMeasure := hweil.isOpenPosMeasure
  have hmul : (quotientRadonMeasure μG μH hmod).IsMulLeftInvariant := by
    refine ⟨fun q ↦ ?_⟩
    induction q using QuotientGroup.induction_on with
    | H g =>
      have heq : (fun x : G ⧸ H ↦ (g : G ⧸ H) * x) = (g • ·) := by
        ext x
        induction x using QuotientGroup.induction_on with
        | H y => rfl
      rw [heq]
      ext s hs
      rw [Measure.map_apply (continuous_const_smul g).measurable hs]
      exact SMulInvariantMeasure.measure_preimage_smul (μ := quotientRadonMeasure μG μH hmod) g hs
  exact {}

omit [T2Space G] in
/-- Necessity of modular compatibility: if there exists a regular Borel measure `ν` on `G ⧸ H`
satisfying Weil's integral formula on `C_c(G, ℝ)` with respect to Haar measures `μG` and `μH`,
then `Measure.modularCharacter (h : G) = Measure.modularCharacter h` for every `h : H`. -/
theorem IsWeilQuotientMeasure.modularCharacter_eq [LocallyCompactSpace H] [MeasurableSpace G]
    [BorelSpace G] {μG : Measure G} [μG.IsHaarMeasure] [MeasurableSpace H] [BorelSpace H]
    {μH : Measure H} [μH.IsHaarMeasure] [MeasurableSpace (G ⧸ H)]
    {ν : Measure (G ⧸ H)} (hν : IsWeilQuotientMeasure μG μH ν) (h₀ : H) :
    Measure.modularCharacter (h₀ : G) = Measure.modularCharacter h₀ := by
  obtain ⟨f_cont, hf1, hf_supp, -, hf_Icc⟩ :=
    exists_continuousMap_one_of_isCompact_subset_isOpen (X := G) isCompact_singleton isOpen_univ
      (subset_univ ({(1 : G)} : Set G))
  let f : C_c(G, ℝ) := ⟨f_cont, hf_supp⟩
  have hf1_ne : f 1 ≠ 0 := by
    have h1 : f 1 = 1 := hf1 (mem_singleton (1 : G))
    linarith
  have hf_pos : 0 < ∫ x, f x ∂μG :=
    f.continuous.integral_pos_of_hasCompactSupport_nonneg_ne_zero f.hasCompactSupport
      (fun x ↦ (hf_Icc x).1) hf1_ne
  let fr : C_c(G, ℝ) :=
    ⟨⟨fun x ↦ f (x * (h₀ : G)), f.continuous.comp (continuous_id.mul continuous_const)⟩,
      f.hasCompactSupport.comp_homeomorph (Homeomorph.mulRight (h₀ : G))⟩
  have hG : ∫ x, fr x ∂μG = (Measure.modularCharacter (h₀ : G) : ℝ) * ∫ x, f x ∂μG := by
    change ∫ x, f.toContinuousMap (x * (h₀ : G)) ∂μG =
      (Measure.modularCharacter (h₀ : G) : ℝ) * ∫ x, f.toContinuousMap x ∂μG
    simpa only [smul_eq_mul] using
      TauCeti.integral_mul_right_eq_modularCharacter_smul (μ := μG) f.continuous f.hasCompactSupport
        (h₀ : G)
  have havg : quotientAvg μH (fr : G → ℝ) =
      fun q ↦ (Measure.modularCharacter h₀ : ℝ) * quotientAvg μH (f : G → ℝ) q := by
    ext q
    change ∫ h : H, f (q.out * (h : G) * (h₀ : G)) ∂μH =
      (Measure.modularCharacter h₀ : ℝ) * ∫ h : H, f (q.out * (h : G)) ∂μH
    have hcont_fib : Continuous (fun h : H ↦ f (q.out * (h : G))) :=
      f.continuous.comp (continuous_const.mul continuous_subtype_val)
    have hsupp_fib : HasCompactSupport (fun h : H ↦ f (q.out * (h : G))) :=
      f.hasCompactSupport.comp_mul_subgroup q.out
    have hH := TauCeti.integral_mul_right_eq_modularCharacter_smul (μ := μH) hcont_fib hsupp_fib h₀
    simpa only [Subgroup.coe_mul, mul_assoc, smul_eq_mul] using hH
  have hQ : ∫ x, fr x ∂μG = (Measure.modularCharacter h₀ : ℝ) * ∫ x, f x ∂μG := by
    rw [← hν.2 fr, havg, integral_const_mul, hν.2 f]
  have hcoe : (Measure.modularCharacter (h₀ : G) : ℝ) = (Measure.modularCharacter h₀ : ℝ) :=
    mul_right_cancel₀ hf_pos.ne' (hG.symm.trans hQ)
  exact NNReal.coe_injective hcoe

/-- Existence and uniqueness of the regular Weil quotient measure on `G ⧸ H` under modular
compatibility. -/
theorem existsUnique_isWeilQuotientMeasure [LocallyCompactSpace H] [MeasurableSpace G]
    [BorelSpace G] (μG : Measure G) [μG.IsHaarMeasure] [MeasurableSpace H] [BorelSpace H]
    (μH : Measure H) [μH.IsHaarMeasure] [MeasurableSpace (G ⧸ H)] [BorelSpace (G ⧸ H)]
    (hmod : ∀ h : H, Measure.modularCharacter (h : G) = Measure.modularCharacter h) :
    ∃! ν : Measure (G ⧸ H), IsWeilQuotientMeasure μG μH ν :=
  ⟨quotientRadonMeasure μG μH hmod, isWeilQuotientMeasure_quotientRadonMeasure μG μH hmod,
    fun _ hν ↦ hν.eq_quotientRadonMeasure hmod⟩

/-- Characterization of the existence of a Weil quotient measure on `G ⧸ H`: a regular Borel
measure satisfying Weil's integral formula on `C_c(G, ℝ)` exists if and only if the modular
character of `G` restricts to the modular character of `H`. -/
theorem exists_isWeilQuotientMeasure_iff_modularCharacter_eq [LocallyCompactSpace H]
    [MeasurableSpace G] [BorelSpace G] (μG : Measure G) [μG.IsHaarMeasure]
    [MeasurableSpace H] [BorelSpace H] (μH : Measure H) [μH.IsHaarMeasure]
    [MeasurableSpace (G ⧸ H)] [BorelSpace (G ⧸ H)] :
    (∃ ν : Measure (G ⧸ H), IsWeilQuotientMeasure μG μH ν) ↔
      ∀ h : H, Measure.modularCharacter (h : G) = Measure.modularCharacter h :=
  ⟨fun ⟨_, hν⟩ ↦ hν.modularCharacter_eq,
    fun hmod ↦ ⟨quotientRadonMeasure μG μH hmod,
      isWeilQuotientMeasure_quotientRadonMeasure μG μH hmod⟩⟩

end QuotientRadonMeasure

end MeasureTheory
