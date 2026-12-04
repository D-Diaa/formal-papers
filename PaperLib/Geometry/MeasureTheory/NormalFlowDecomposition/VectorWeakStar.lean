module

public import PaperLib.Geometry.MeasureTheory.DivergenceMeasureField
public import Mathlib.Topology.ContinuousMap.Bounded.Basic

import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.MeasureTheory.VectorMeasure.Decomposition.RadonNikodym
import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import PaperLib.Optimization.TrustRegion.ProjectedGradient
import TauCeti.MeasureTheory.VectorMeasure.Decomposition.RadonNikodym
import TauCeti.MeasureTheory.VectorMeasure.ScalarIntegral
import TauCeti.MeasureTheory.VectorMeasure.Variation.Basic
import TauCeti.MeasureTheory.VectorMeasure.WithDensity

/-!
# Weak-* Compactness for Compactly Supported Vector Measures and Discrete Star Approximation

This module establishes sequential weak-$*$ compactness for sequences of bounded-variation
$\mathbb{R}^n$-valued vector measures supported on a compact subset $K \subseteq \mathbb{R}^n$
with uniformly bounded total variation, constructs a countable compactly supported test family
determining weak-$*$ convergence of Borel probability measures on $\mathbb{R}^n$, builds discrete
weak-$*$ approximations of compactly supported probability measures, and proves existence of a
supported zero-cost polyhedral limit flux when the branched transport cost vanishes identically
on $[0, \infty)$. All results are proved under standard Lean axioms.

## Main results

- `PaperLib.Geometry.MeasureTheory.exists_subseq_weakStar_measure_of_isCompact_support`:
  sequential weak-$*$ compactness against $C_b(\mathbb{R}^n)$ for finite Borel measures supported
  on a compact set $K \subseteq \mathbb{R}^n$ with uniformly bounded total mass.
- `PaperLib.Geometry.MeasureTheory.exists_subseq_vectorMeasureWeakStarTendsto_of_isCompact_support`:
  sequential weak-$*$ compactness against $C_c(\mathbb{R}^n; \mathbb{R}^n)$ for
  $\mathbb{R}^n$-valued vector measures supported on a compact set $K$ with uniformly bounded
  total variation.
- `PaperLib.Geometry.MeasureTheory.exists_countable_test_measureWeakStarTendsto`:
  existence of a countable sequence in $C_c(\mathbb{R}^n)$ characterizing weak-$*$ convergence of
  Borel probability measures.
- `PaperLib.Geometry.MeasureTheory.exists_discrete_approx_measureWeakStarTendsto`:
  weak-$*$ approximation of any Borel probability measure supported on a compact set $K$ by
  convex combinations of Dirac masses at points of $K$.
- `PaperLib.Geometry.MeasureTheory.exists_supported_zero_cost_flux`:
  existence of a $K$-supported flux $F$ with $\mathrm{div}(F) = \mu_+ - \mu_-$ and zero relaxed
  branched transport cost when $\tau$ vanishes on $[0, \infty)$ and $K$ is compact and convex.

## References

- P. Billingsley, *Convergence of Probability Measures*, 2nd ed., Wiley, 1999, Theorem 5.1.
- A. Brancolini and B. Wirth, *General transport problems with branched minimizers as functionals
  of 1-currents with prescribed boundary*, Calc. Var. Partial Differential Equations **57** (2018),
  no. 3, Art. 82.
-/

public section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal InnerProductSpace BoundedContinuousFunction

namespace PaperLib.Geometry.MeasureTheory

section MeasureWeakStarCompactness

/-- **Sequential weak-$*$ compactness of finite measures supported on a compact set.**
Every sequence of Borel measures on $\mathbb{R}^n$ vanishing outside a compact set $K$ with
uniformly bounded total mass $\nu_k(\mathbb{R}^n) \le C < \infty$ admits a subsequence converging
weakly against all bounded continuous functions $f \in C_b(\mathbb{R}^n)$ to a finite Borel measure
$\mu$ with $\mu(K^c) = 0$ and $\mu(\mathbb{R}^n) \le C$. -/
theorem exists_subseq_weakStar_measure_of_isCompact_support
    {n : ℕ} {K : Set (EuclideanSpace ℝ (Fin n))} (hK : IsCompact K)
    {C : ℝ≥0∞} (hC : C ≠ ⊤)
    {ν : ℕ → Measure (EuclideanSpace ℝ (Fin n))}
    (hνK : ∀ k, ν k Kᶜ = 0) (hνC : ∀ k, ν k Set.univ ≤ C) :
    ∃ (μ : Measure (EuclideanSpace ℝ (Fin n))) (φ : ℕ → ℕ),
      IsFiniteMeasure μ ∧ μ Kᶜ = 0 ∧ μ Set.univ ≤ C ∧ StrictMono φ ∧
      ∀ f : BoundedContinuousFunction (EuclideanSpace ℝ (Fin n)) ℝ,
        Tendsto (fun k ↦ ∫ x, f x ∂ν (φ k)) atTop (𝓝 (∫ x, f x ∂μ)) := by
  have hν_fin : ∀ k, IsFiniteMeasure (ν k) := fun k ↦
    ⟨lt_of_le_of_lt (hνC k) (lt_top_iff_ne_top.mpr hC)⟩
  let c : ℕ → ℝ := fun k ↦ (ν k Set.univ).toReal
  have hc_mem : ∀ k, c k ∈ Icc (0 : ℝ) C.toReal := fun k ↦
    ⟨ENNReal.toReal_nonneg, ENNReal.toReal_mono hC (hνC k)⟩
  obtain ⟨c₀, hc₀_mem, φ₁, hφ₁_mono, hφ₁_lim⟩ :=
    isCompact_Icc.isSeqCompact hc_mem
  by_cases hc₀ : c₀ = 0
  · refine ⟨0, φ₁, inferInstance, by simp, by simp, hφ₁_mono, fun f ↦ ?_⟩
    rw [integral_zero_measure, tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero (g := fun k ↦ ‖f‖ * c (φ₁ k)) (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) ?_
    · have := hν_fin (φ₁ k)
      have hle := norm_integral_le_of_norm_le_const (μ := ν (φ₁ k)) (C := ‖f‖)
        (ae_of_all _ fun x ↦ f.norm_coe_le_norm x)
      simpa [c, measureReal_def, mul_comm] using hle
    · have hlim : Tendsto (fun k ↦ ‖f‖ * c (φ₁ k)) atTop (𝓝 (‖f‖ * 0)) := by
        simpa [hc₀] using hφ₁_lim.const_mul ‖f‖
      simpa using hlim
  · have hc₀_pos : 0 < c₀ := lt_of_le_of_ne hc₀_mem.1 (Ne.symm hc₀)
    have hev_pos : ∀ᶠ k in atTop, 0 < c (φ₁ k) :=
      hφ₁_lim.eventually (Ioi_mem_nhds hc₀_pos)
    obtain ⟨N, hN⟩ := eventually_atTop.mp hev_pos
    let φ₂ : ℕ → ℕ := fun k ↦ φ₁ (k + N)
    have hφ₂_mono : StrictMono φ₂ := fun a b hab ↦ hφ₁_mono (Nat.add_lt_add_right hab N)
    have hφ₂_pos : ∀ k, 0 < c (φ₂ k) := fun k ↦ hN (k + N) (Nat.le_add_left N k)
    have hφ₂_lim : Tendsto (fun k ↦ c (φ₂ k)) atTop (𝓝 c₀) :=
      hφ₁_lim.comp (tendsto_add_atTop_nat N)
    have hν_ne_zero : ∀ k, ν (φ₂ k) Set.univ ≠ 0 := fun k h0 ↦ by
      have hpos := hφ₂_pos k
      simp [c, h0] at hpos
    have hν_ne_top : ∀ k, ν (φ₂ k) Set.univ ≠ ⊤ := fun k ↦
      ne_of_lt (lt_of_le_of_lt (hνC (φ₂ k)) (lt_top_iff_ne_top.mpr hC))
    let ρm : ℕ → Measure (EuclideanSpace ℝ (Fin n)) :=
      fun k ↦ (ν (φ₂ k) Set.univ)⁻¹ • ν (φ₂ k)
    have hρm_prob : ∀ k, IsProbabilityMeasure (ρm k) := fun k ↦ by
      constructor
      simp [ρm, ENNReal.inv_mul_cancel (hν_ne_zero k) (hν_ne_top k)]
    let ρ : ℕ → ProbabilityMeasure (EuclideanSpace ℝ (Fin n)) :=
      fun k ↦ ⟨ρm k, hρm_prob k⟩
    have hρK : ∀ k, (ρ k : Measure (EuclideanSpace ℝ (Fin n))) Kᶜ = 0 := fun k ↦ by
      simp [ρ, ρm, hνK (φ₂ k)]
    have htight : IsTightMeasureSet
        {((p : ProbabilityMeasure (EuclideanSpace ℝ (Fin n))) :
          Measure (EuclideanSpace ℝ (Fin n))) | p ∈ Set.range ρ} := by
      rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
      intro ε _
      refine ⟨K, hK, ?_⟩
      rintro _ ⟨_, ⟨k, rfl⟩, rfl⟩
      simp [hρK k]
    have hcomp : IsCompact (closure (Set.range ρ)) :=
      isCompact_closure_of_isTightMeasureSet htight
    obtain ⟨ρ₀, _, ψ, hψ_mono, hψ_lim⟩ :=
      hcomp.isSeqCompact fun k ↦ subset_closure (Set.mem_range_self k)
    have hρ₀K : (ρ₀ : Measure (EuclideanSpace ℝ (Fin n))) Kᶜ = 0 := by
      have hle : (ρ₀ : Measure (EuclideanSpace ℝ (Fin n))) Kᶜ ≤
          liminf (fun k ↦ (ρ (ψ k) : Measure (EuclideanSpace ℝ (Fin n))) Kᶜ) atTop :=
        ProbabilityMeasure.le_liminf_measure_open_of_tendsto hψ_lim hK.isClosed.isOpen_compl
      have hzero : (fun k ↦ (ρ (ψ k) : Measure (EuclideanSpace ℝ (Fin n))) Kᶜ) = fun _ ↦ 0 :=
        funext fun k ↦ hρK (ψ k)
      rw [hzero, liminf_const] at hle
      exact le_antisymm hle bot_le
    let μ : Measure (EuclideanSpace ℝ (Fin n)) := ENNReal.ofReal c₀ • (ρ₀ : Measure _)
    have hμ_fin : IsFiniteMeasure μ := by
      constructor
      simp [μ]
    have hμK : μ Kᶜ = 0 := by
      simp [μ, hρ₀K]
    have hμC : μ Set.univ ≤ C := by
      have hle : ENNReal.ofReal c₀ ≤ ENNReal.ofReal C.toReal :=
        ENNReal.ofReal_le_ofReal hc₀_mem.2
      rw [ENNReal.ofReal_toReal hC] at hle
      simpa [μ] using hle
    refine ⟨μ, φ₂ ∘ ψ, hμ_fin, hμK, hμC, hφ₂_mono.comp hψ_mono, fun f ↦ ?_⟩
    have hf_lim : Tendsto (fun k ↦ ∫ x, f x ∂(ρ (ψ k) : Measure _)) atTop
        (𝓝 (∫ x, f x ∂(ρ₀ : Measure _))) :=
      (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hψ_lim) f
    have hc_lim : Tendsto (fun k ↦ c (φ₂ (ψ k))) atTop (𝓝 c₀) :=
      hφ₂_lim.comp hψ_mono.tendsto_atTop
    have hprod : Tendsto (fun k ↦ c (φ₂ (ψ k)) * ∫ x, f x ∂(ρ (ψ k) : Measure _)) atTop
        (𝓝 (c₀ * ∫ x, f x ∂(ρ₀ : Measure _))) :=
      hc_lim.mul hf_lim
    have heq_k : ∀ k, ∫ x, f x ∂ν (φ₂ (ψ k)) =
        c (φ₂ (ψ k)) * ∫ x, f x ∂(ρ (ψ k) : Measure _) := fun k ↦ by
      have hsmul : ν (φ₂ (ψ k)) = ν (φ₂ (ψ k)) Set.univ • (ρ (ψ k) : Measure _) := by
        ext s _
        simp [ρ, ρm, ← mul_assoc,
          ENNReal.mul_inv_cancel (hν_ne_zero (ψ k)) (hν_ne_top (ψ k))]
      conv_lhs => rw [hsmul]
      rw [integral_smul_measure]
      simp [c]
    have heq_lim : ∫ x, f x ∂μ = c₀ * ∫ x, f x ∂(ρ₀ : Measure _) := by
      simp [μ, integral_smul_measure, ENNReal.toReal_ofReal hc₀_mem.1]
    simpa [Function.comp_apply, heq_k, heq_lim] using hprod

private lemma exists_subseq_weakStar_measure_fin_of_isCompact_support
    {n : ℕ} {K : Set (EuclideanSpace ℝ (Fin n))} (hK : IsCompact K)
    {C : ℝ≥0∞} (hC : C ≠ ⊤) :
    ∀ {m : ℕ} (ν : Fin m → ℕ → Measure (EuclideanSpace ℝ (Fin n))),
      (∀ i k, ν i k Kᶜ = 0) → (∀ i k, ν i k Set.univ ≤ C) →
      ∃ (μ : Fin m → Measure (EuclideanSpace ℝ (Fin n))) (φ : ℕ → ℕ),
        (∀ i, IsFiniteMeasure (μ i)) ∧ (∀ i, μ i Kᶜ = 0) ∧ StrictMono φ ∧
        ∀ i (f : BoundedContinuousFunction (EuclideanSpace ℝ (Fin n)) ℝ),
          Tendsto (fun k ↦ ∫ x, f x ∂ν i (φ k)) atTop (𝓝 (∫ x, f x ∂μ i))
  | 0, _, _, _ =>
    ⟨Fin.elim0, id, fun i ↦ i.elim0, fun i ↦ i.elim0, strictMono_id, fun i ↦ i.elim0⟩
  | m + 1, ν, hνK, hνC => by
    obtain ⟨μ₀, φ₀, hμ₀_fin, hμ₀K, hφ₀_mono, hφ₀_lim⟩ :=
      exists_subseq_weakStar_measure_fin_of_isCompact_support hK hC
        (fun i : Fin m ↦ ν i.castSucc)
        (fun i k ↦ hνK i.castSucc k)
        (fun i k ↦ hνC i.castSucc k)
    obtain ⟨μ_last, ψ, hμl_fin, hμlK, _, hψ_mono, hψ_lim⟩ :=
      exists_subseq_weakStar_measure_of_isCompact_support hK hC
        (ν := fun k ↦ ν (Fin.last m) (φ₀ k))
        (fun k ↦ hνK (Fin.last m) (φ₀ k))
        (fun k ↦ hνC (Fin.last m) (φ₀ k))
    refine ⟨Fin.snoc μ₀ μ_last, φ₀ ∘ ψ, ?_, ?_, hφ₀_mono.comp hψ_mono, ?_⟩
    · intro i
      refine Fin.lastCases ?_ ?_ i
      · simpa using hμl_fin
      · intro j; simpa using hμ₀_fin j
    · intro i
      refine Fin.lastCases ?_ ?_ i
      · simpa using hμlK
      · intro j; simpa using hμ₀K j
    · intro i f
      refine Fin.lastCases ?_ ?_ i
      · simpa [Function.comp_apply] using hψ_lim f
      · intro j
        rw [Fin.snoc_castSucc]
        exact (hφ₀_lim j f).comp hψ_mono.tendsto_atTop

end MeasureWeakStarCompactness

section VectorMeasureWeakStarCompactness

private lemma norm_euclideanSpace_proj_le_one {n : ℕ} (i : Fin n) :
    ‖(EuclideanSpace.proj i : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_
  simpa [one_mul] using PiLp.norm_apply_le x i

private lemma finset_sum_measure_apply {X : Type*} [MeasurableSpace X] {ι : Type*}
    (s : Finset ι) (μ : ι → Measure X) (A : Set X) :
    (∑ i ∈ s, μ i) A = ∑ i ∈ s, μ i A := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t hat ih => simp [Finset.sum_insert hat, ih]

private lemma integrable_finset_sum_aux {X E : Type*} [MeasurableSpace X]
    [NormedAddCommGroup E] {μ : Measure X} {ι : Type*} (s : Finset ι) (f : ι → X → E)
    (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x ↦ ∑ i ∈ s, f i x) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t hat ih =>
    simp_rw [Finset.sum_insert hat]
    exact (hf a (Finset.mem_insert_self a t)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integral_finset_sum_aux {X E : Type*} [MeasurableSpace X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {μ : Measure X} {ι : Type*} (s : Finset ι)
    (f : ι → X → E) (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ x, (∑ i ∈ s, f i x) ∂μ = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t hat ih =>
    simp_rw [Finset.sum_insert hat]
    rw [integral_add (hf a (Finset.mem_insert_self a t))
      (integrable_finset_sum_aux t f fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private lemma integrable_finset_sum_measure_aux {X E : Type*} [MeasurableSpace X]
    [NormedAddCommGroup E] {ι : Type*} (s : Finset ι) (μ : ι → Measure X) {f : X → E}
    (hf : ∀ i ∈ s, Integrable f (μ i)) :
    Integrable f (∑ i ∈ s, μ i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t hat ih =>
    rw [Finset.sum_insert hat]
    exact (hf a (Finset.mem_insert_self a t)).add_measure
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma tendsto_finset_sum_aux {α ι : Type*} {l : Filter α} (s : Finset ι)
    (f : ι → α → ℝ) (a : ι → ℝ) (hf : ∀ i ∈ s, Tendsto (f i) l (𝓝 (a i))) :
    Tendsto (fun x ↦ ∑ i ∈ s, f i x) l (𝓝 (∑ i ∈ s, a i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using tendsto_const_nhds
  | insert b t hbt ih =>
    simp_rw [Finset.sum_insert hbt]
    exact (hf b (Finset.mem_insert_self b t)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma variation_finset_sum_le {X E : Type*} [MeasurableSpace X]
    [NormedAddCommGroup E] {ι : Type*} (s : Finset ι)
    (F : ι → VectorMeasure X E) :
    (∑ i ∈ s, F i).variation ≤ ∑ i ∈ s, (F i).variation := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t hat ih =>
    rw [Finset.sum_insert hat, Finset.sum_insert hat]
    exact VectorMeasure.variation_add_le.trans (add_le_add le_rfl ih)

private lemma integral_inner_eq_sum_jordan {n : ℕ}
    (G : VectorMeasure (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)))
    [VectorMeasure.HasBoundedVariation G]
    {ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hψ_cont : Continuous ψ) (hψ_cs : HasCompactSupport ψ) :
    ∫ᵛ x, ψ x ∂[innerSL ℝ; G] =
      ∑ i : Fin n,
        (∫ x, ψ x i ∂(SignedMeasure.toJordanDecomposition
            (VectorMeasure.mapRangeL (EuclideanSpace.proj i) G)).posPart -
         ∫ x, ψ x i ∂(SignedMeasure.toJordanDecomposition
            (VectorMeasure.mapRangeL (EuclideanSpace.proj i) G)).negPart) := by
  have hψ_int : Integrable ψ G.variation := hψ_cont.integrable_of_hasCompactSupport hψ_cs
  rw [integral_inner_eq_integral_variation G hψ_int]
  have hinner : ∀ x, ⟪ψ x, vectorRNDeriv G G.variation x⟫_ℝ =
      ∑ i : Fin n, ψ x i * vectorRNDeriv G G.variation x i := fun x ↦ by
    rw [PiLp.inner_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [mul_comm]
  simp_rw [hinner]
  have hterm_int : ∀ i : Fin n,
      Integrable (fun x ↦ ψ x i * vectorRNDeriv G G.variation x i) G.variation := fun i ↦ by
    have hψi_cont : Continuous (fun x ↦ ψ x i) := (EuclideanSpace.proj i).continuous.comp hψ_cont
    have hψi_cs : HasCompactSupport (fun x ↦ ψ x i) :=
      hψ_cs.comp_left (map_zero (EuclideanSpace.proj i))
    obtain ⟨B, hB⟩ := hψi_cont.bounded_above_of_compact_support hψi_cs
    have hrn : Integrable (fun x ↦ vectorRNDeriv G G.variation x i) G.variation := by
      simp_rw [vectorRNDeriv_apply]
      exact SignedMeasure.integrable_rnDeriv _ _
    exact hrn.bdd_mul hψi_cont.aestronglyMeasurable (ae_of_all _ hB)
  rw [integral_finset_sum_aux Finset.univ _ fun i _ ↦ hterm_int i]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  let pᵢ : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ := EuclideanSpace.proj i
  let sᵢ : SignedMeasure (EuclideanSpace ℝ (Fin n)) := VectorMeasure.mapRangeL pᵢ G
  have hsᵢ_ac : sᵢ.variation ≪ G.variation := by
    have hle := VectorMeasure.variation_mapRangeL_le pᵢ G
    exact (Measure.absolutelyContinuous_of_le hle).trans
      (Measure.AbsolutelyContinuous.smul_left Measure.AbsolutelyContinuous.rfl _)
  have hsᵢ_eq : G.variation.withDensityᵥ (SignedMeasure.rnDeriv sᵢ G.variation) = sᵢ :=
    SignedMeasure.withDensityᵥ_rnDeriv_eq_of_variation sᵢ G.variation hsᵢ_ac
  have hψi_cont : Continuous (fun x ↦ ψ x i) := pᵢ.continuous.comp hψ_cont
  have hψi_cs : HasCompactSupport (fun x ↦ ψ x i) := hψ_cs.comp_left (map_zero pᵢ)
  have hsᵢ_int : sᵢ.Integrable (fun x ↦ ψ x i) :=
    hψi_cont.integrable_of_hasCompactSupport hψi_cs
  have hmul : ∫ x, ψ x i * vectorRNDeriv G G.variation x i ∂G.variation =
      ∫ᵛ x, ψ x i ∂[ContinuousLinearMap.mul ℝ ℝ; sᵢ] := by
    simp_rw [vectorRNDeriv_apply]
    conv_rhs => rw [← hsᵢ_eq]
    rw [VectorMeasure.integral_withDensityᵥ (ContinuousLinearMap.mul ℝ ℝ)
      (SignedMeasure.integrable_rnDeriv sᵢ G.variation)
      (by simpa [VectorMeasure.Integrable, hsᵢ_eq] using hsᵢ_int)]
    rfl
  rw [hmul]
  exact VectorMeasure.integral_mul_eq_integral_posPart_sub_integral_negPart sᵢ hsᵢ_int

private lemma integral_finset_sum_vectorMeasure {X E F G : Type*} [MeasurableSpace X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    (L : E →L[ℝ] F →L[ℝ] G) {ι : Type*} (s : Finset ι)
    (μ : ι → VectorMeasure X F) {f : X → E}
    (hf : ∀ i ∈ s, (μ i).Integrable f) :
    ∫ᵛ x, f x ∂[L; ∑ i ∈ s, μ i] = ∑ i ∈ s, ∫ᵛ x, f x ∂[L; μ i] := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t hat ih =>
    rw [Finset.sum_insert hat, Finset.sum_insert hat]
    have hfa : (μ a).Integrable f := hf a (Finset.mem_insert_self a t)
    have hft_each : ∀ i ∈ t, (μ i).Integrable f :=
      fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have hft : (∑ i ∈ t, μ i).Integrable f :=
      (integrable_finset_sum_measure_aux t (fun i ↦ (μ i).variation) hft_each).mono_measure
        (variation_finset_sum_le t μ)
    rw [VectorMeasure.integral_add_vectorMeasure hfa hft, ih hft_each]

/-- **Sequential weak-$*$ compactness of vector measures supported on a compact set.**
Every sequence of $\mathbb{R}^n$-valued Borel vector measures on $\mathbb{R}^n$ with total
variation vanishing outside a compact set $K$ and uniformly bounded by $C < \infty$ admits a
subsequence converging weak-$*$ in duality with $C_c(\mathbb{R}^n; \mathbb{R}^n)$ to a
bounded-variation vector measure $F$ with $|F|(K^c) = 0$. -/
theorem exists_subseq_vectorMeasureWeakStarTendsto_of_isCompact_support
    {n : ℕ} {K : Set (EuclideanSpace ℝ (Fin n))} (hK : IsCompact K)
    {C : ℝ≥0∞} (hC : C ≠ ⊤)
    {Fk : ℕ → VectorMeasure (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n))}
    (hFK : ∀ k, (Fk k).variation Kᶜ = 0) (hFC : ∀ k, (Fk k).variation Set.univ ≤ C) :
    ∃ (F : VectorMeasure (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n))) (φ : ℕ → ℕ),
      VectorMeasure.HasBoundedVariation F ∧ F.variation Kᶜ = 0 ∧ StrictMono φ ∧
      VectorMeasureWeakStarTendsto (fun k ↦ Fk (φ k)) F := by
  have hFk_bv : ∀ k, VectorMeasure.HasBoundedVariation (Fk k) := fun k ↦
    ⟨lt_of_le_of_lt (hFC k) (lt_top_iff_ne_top.mpr hC)⟩
  let s : Fin n → ℕ → SignedMeasure (EuclideanSpace ℝ (Fin n)) :=
    fun i k ↦ VectorMeasure.mapRangeL (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)
      (Fk k)
  let νp : Fin n → ℕ → Measure (EuclideanSpace ℝ (Fin n)) :=
    fun i k ↦ (s i k).toJordanDecomposition.posPart
  let νm : Fin n → ℕ → Measure (EuclideanSpace ℝ (Fin n)) :=
    fun i k ↦ (s i k).toJordanDecomposition.negPart
  have hs_var_le : ∀ i k, (s i k).variation ≤ (Fk k).variation := fun i k ↦ by
    let pᵢ : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ := EuclideanSpace.proj i
    have h1 := VectorMeasure.variation_mapRangeL_le pᵢ (Fk k)
    have hnorm : (‖pᵢ‖₊ : ℝ≥0∞) ≤ 1 := by
      rw [← ENNReal.coe_one, ENNReal.coe_le_coe]
      exact_mod_cast norm_euclideanSpace_proj_le_one i
    refine h1.trans (Measure.le_iff'.mpr fun A ↦ ?_)
    rw [smul_apply, ENNReal.smul_def]
    simpa [one_mul] using mul_le_mul_left hnorm ((Fk k).variation A)
  have hνp_le : ∀ i k, νp i k ≤ (Fk k).variation := fun i k ↦ by
    have htot : (s i k).totalVariation = (s i k).variation :=
      SignedMeasure.totalVariation_eq_variation (s i k)
    have hle : νp i k ≤ (s i k).totalVariation := by
      rw [SignedMeasure.totalVariation]
      exact Measure.le_add_right le_rfl
    exact hle.trans (htot.le.trans (hs_var_le i k))
  have hνm_le : ∀ i k, νm i k ≤ (Fk k).variation := fun i k ↦ by
    have htot : (s i k).totalVariation = (s i k).variation :=
      SignedMeasure.totalVariation_eq_variation (s i k)
    have hle : νm i k ≤ (s i k).totalVariation := by
      rw [SignedMeasure.totalVariation]
      exact Measure.le_add_left le_rfl
    exact hle.trans (htot.le.trans (hs_var_le i k))
  obtain ⟨μp, φ₁, hμp_fin, hμpK, hφ₁_mono, hφ₁_lim⟩ :=
    exists_subseq_weakStar_measure_fin_of_isCompact_support hK hC νp
      (fun i k ↦ le_antisymm ((hνp_le i k Kᶜ).trans (hFK k).le) bot_le)
      (fun i k ↦ (hνp_le i k Set.univ).trans (hFC k))
  obtain ⟨μm, ψ, hμm_fin, hμmK, hψ_mono, hψ_lim⟩ :=
    exists_subseq_weakStar_measure_fin_of_isCompact_support hK hC (fun i k ↦ νm i (φ₁ k))
      (fun i k ↦ le_antisymm ((hνm_le i (φ₁ k) Kᶜ).trans (hFK (φ₁ k)).le) bot_le)
      (fun i k ↦ (hνm_le i (φ₁ k) Set.univ).trans (hFC (φ₁ k)))
  let φ : ℕ → ℕ := φ₁ ∘ ψ
  have hφ_mono : StrictMono φ := hφ₁_mono.comp hψ_mono
  let e : Fin n → EuclideanSpace ℝ (Fin n) := fun i ↦ EuclideanSpace.single i (1 : ℝ)
  have he_norm : ∀ i : Fin n, ‖e i‖ = 1 := fun i ↦ by
    simp [e, EuclideanSpace.single]
  let F : VectorMeasure (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)) :=
    ∑ i : Fin n, ((μp i).withDensityᵥ (fun _ ↦ e i) - (μm i).withDensityᵥ (fun _ ↦ e i))
  have hF_bv : VectorMeasure.HasBoundedVariation F :=
    VectorMeasure.hasBoundedVariation_finset_sum Finset.univ _ fun _ _ ↦ inferInstance
  have hvar_wd : ∀ (μ : Measure (EuclideanSpace ℝ (Fin n))) [IsFiniteMeasure μ] (i : Fin n),
      (μ.withDensityᵥ (fun _ ↦ e i)).variation = μ := fun μ _ i ↦ by
    rw [Measure.variation_withDensityᵥ (integrable_const (e i))]
    have hen : (fun _ : EuclideanSpace ℝ (Fin n) ↦ ‖e i‖ₑ) = fun _ ↦ (1 : ℝ≥0∞) := by
      funext _
      rw [eNorm_eq_nnNorm]
      have : ‖e i‖₊ = 1 := by ext; exact he_norm i
      simp [this]
    simp [hen]
  have hFK_lim : F.variation Kᶜ = 0 := by
    have h1 := variation_finset_sum_le Finset.univ
      (fun i ↦ (μp i).withDensityᵥ (fun _ ↦ e i) - (μm i).withDensityᵥ (fun _ ↦ e i)) Kᶜ
    have h2 : (∑ i : Fin n, ((μp i).withDensityᵥ (fun _ ↦ e i) -
        (μm i).withDensityᵥ (fun _ ↦ e i)).variation) Kᶜ = 0 := by
      rw [finset_sum_measure_apply]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      have := hμp_fin i
      have := hμm_fin i
      have hsub := VectorMeasure.variation_sub_le
        (μ := (μp i).withDensityᵥ (fun _ ↦ e i))
        (ν := (μm i).withDensityᵥ (fun _ ↦ e i)) Kᶜ
      rw [add_apply, hvar_wd (μp i) i, hvar_wd (μm i) i, hμpK i, hμmK i, add_zero] at hsub
      exact le_antisymm hsub bot_le
    exact le_antisymm (h1.trans h2.le) bot_le
  refine ⟨F, φ, hF_bv, hFK_lim, hφ_mono, ?_⟩
  rw [vectorMeasureWeakStarTendsto_def]
  refine ⟨fun k ↦ hFk_bv (φ k), hF_bv, fun ψf hψ_cont hψ_cs ↦ ?_⟩
  have hF_eval : ∫ᵛ x, ψf x ∂[innerSL ℝ; F] =
      ∑ i : Fin n, (∫ x, ψf x i ∂μp i - ∫ x, ψf x i ∂μm i) := by
    have hterm_int : ∀ i ∈ (Finset.univ : Finset (Fin n)),
        ((μp i).withDensityᵥ (fun _ ↦ e i) - (μm i).withDensityᵥ (fun _ ↦ e i)).Integrable ψf :=
      fun i _ ↦ hψ_cont.integrable_of_hasCompactSupport hψ_cs
    rw [integral_finset_sum_vectorMeasure (innerSL ℝ) Finset.univ _ hterm_int]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have := hμp_fin i
    have := hμm_fin i
    have hip : ((μp i).withDensityᵥ (fun _ ↦ e i)).Integrable ψf :=
      hψ_cont.integrable_of_hasCompactSupport hψ_cs
    have him : ((μm i).withDensityᵥ (fun _ ↦ e i)).Integrable ψf :=
      hψ_cont.integrable_of_hasCompactSupport hψ_cs
    rw [VectorMeasure.integral_sub_vectorMeasure hip him,
      VectorMeasure.integral_withDensityᵥ (innerSL ℝ) (integrable_const (e i)) hip,
      VectorMeasure.integral_withDensityᵥ (innerSL ℝ) (integrable_const (e i)) him]
    have hinner_e : ∀ x, ((innerSL ℝ) (ψf x)) (e i) = ψf x i := fun x ↦ by
      change ⟪ψf x, e i⟫_ℝ = ψf x i
      simp [e, EuclideanSpace.inner_single_right]
    simp_rw [hinner_e]
  have hFk_eval : ∀ k, ∫ᵛ x, ψf x ∂[innerSL ℝ; Fk (φ k)] =
      ∑ i : Fin n, (∫ x, ψf x i ∂νp i (φ k) - ∫ x, ψf x i ∂νm i (φ k)) := fun k ↦ by
    have := hFk_bv (φ k)
    exact integral_inner_eq_sum_jordan (Fk (φ k)) hψ_cont hψ_cs
  simp_rw [hFk_eval, hF_eval]
  refine tendsto_finset_sum_aux Finset.univ _ _ fun i _ ↦ ?_
  have hψi_cont : Continuous (fun x ↦ ψf x i) := (EuclideanSpace.proj i).continuous.comp hψ_cont
  have hψi_cs : HasCompactSupport (fun x ↦ ψf x i) :=
    hψ_cs.comp_left (map_zero (EuclideanSpace.proj i))
  let fi : BoundedContinuousFunction (EuclideanSpace ℝ (Fin n)) ℝ :=
    BoundedContinuousFunction.mk ⟨fun x ↦ ψf x i, hψi_cont⟩
      (by
        obtain ⟨B, hB⟩ := hψi_cont.bounded_above_of_compact_support hψi_cs
        refine ⟨2 * max B 0, fun x y ↦ ?_⟩
        have hx : |ψf x i| ≤ max B 0 := (hB x).trans (le_max_left B 0)
        have hy : |ψf y i| ≤ max B 0 := (hB y).trans (le_max_left B 0)
        calc dist (ψf x i) (ψf y i) = |ψf x i - ψf y i| := Real.dist_eq _ _
          _ ≤ |ψf x i| + |ψf y i| := abs_sub _ _
          _ ≤ max B 0 + max B 0 := add_le_add hx hy
          _ = 2 * max B 0 := (two_mul _).symm)
  have hlimp := (hφ₁_lim i fi).comp hψ_mono.tendsto_atTop
  have hlimm := hψ_lim i fi
  exact hlimp.sub hlimm

end VectorMeasureWeakStarCompactness

section CountableTestFamily

/-- **Countable compactly supported test family for weak-$*$ convergence of probability measures.**
For every $n \in \mathbb{N}$, there exists a sequence $(\Phi_m)_{m \in \mathbb{N}}$ in
$C_c(\mathbb{R}^n)$ such that convergence of $\int \Phi_m \, d\nu_k \to \int \Phi_m \, d\mu$ for
all $m$ implies weak-$*$ convergence $\nu_k \rightharpoonup^* \mu$ of Borel probability measures. -/
theorem exists_countable_test_measureWeakStarTendsto (n : ℕ) :
    ∃ Φ : ℕ → EuclideanSpace ℝ (Fin n) → ℝ,
      (∀ m, Continuous (Φ m) ∧ HasCompactSupport (Φ m)) ∧
      ∀ (νk : ℕ → Measure (EuclideanSpace ℝ (Fin n))) (μ : Measure (EuclideanSpace ℝ (Fin n))),
        (∀ k, IsProbabilityMeasure (νk k)) → IsProbabilityMeasure μ →
        (∀ m, Tendsto (fun k ↦ ∫ x, Φ m x ∂νk k) atTop (𝓝 (∫ x, Φ m x ∂μ))) →
        MeasureWeakStarTendsto νk μ := by
  let D : ℕ → Set (EuclideanSpace ℝ (Fin n)) :=
    fun R ↦ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) ((R : ℝ) + 2)
  have hD_comp : ∀ R, IsCompact (D R) := fun R ↦ isCompact_closedBall 0 _
  have hD_closed : ∀ R, IsClosed (D R) := fun R ↦ Metric.isClosed_closedBall
  have hD_conv : ∀ R, Convex ℝ (D R) := fun R ↦ convex_closedBall 0 _
  have hD_ne : ∀ R, (D R).Nonempty := fun R ↦
    ⟨0, Metric.mem_closedBall_self (by positivity)⟩
  have hsep : ∀ R : ℕ, ∃ g : ℕ → C(D R, ℝ), DenseRange g := fun R ↦ by
    have : CompactSpace (D R) := isCompact_iff_compactSpace.mp (hD_comp R)
    exact TopologicalSpace.exists_dense_seq C(D R, ℝ)
  choose g hg_dense using hsep
  let π : ∀ R : ℕ, EuclideanSpace ℝ (Fin n) → D R := fun R x ↦
    ⟨Optimization.metricProj (D R) x,
      Optimization.metricProj_mem (hD_ne R) (hD_closed R) (hD_conv R) x⟩
  have hπ_cont : ∀ R, Continuous (π R) := fun R ↦
    (Optimization.continuous_metricProj (D R)).subtype_mk _
  let χ : ℕ → ContDiffBump (0 : EuclideanSpace ℝ (Fin n)) := fun R ↦
    { rIn := (R : ℝ) + 1
      rOut := (R : ℝ) + 2
      rIn_pos := by positivity
      rIn_lt_rOut := by linarith }
  let Ψ : ℕ → ℕ → EuclideanSpace ℝ (Fin n) → ℝ := fun R j x ↦ χ R x * g R j (π R x)
  let Φ : ℕ → EuclideanSpace ℝ (Fin n) → ℝ :=
    fun m ↦ Ψ (Nat.unpair m).1 (Nat.unpair m).2
  have hΦ_good : ∀ m, Continuous (Φ m) ∧ HasCompactSupport (Φ m) := fun m ↦ by
    set R := (Nat.unpair m).1
    set j := (Nat.unpair m).2
    refine ⟨(χ R).continuous.mul ((g R j).continuous.comp (hπ_cont R)),
      (χ R).hasCompactSupport.mul_right⟩
  refine ⟨Φ, hΦ_good, fun νk μ hνk hμ hΦ_lim ↦ ?_⟩
  rw [measureWeakStarTendsto_def]
  refine ⟨hνk, hμ, fun φ hφ_cont hφ_cs ↦ ?_⟩
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨r, hr⟩ := hφ_cs.isBounded.subset_closedBall (0 : EuclideanSpace ℝ (Fin n))
  let R : ℕ := Nat.ceil (max r 0)
  have hR_ge : r ≤ (R : ℝ) + 1 := by
    have h1 : r ≤ max r 0 := le_max_left r 0
    have h2 : max r 0 ≤ (R : ℝ) := Nat.le_ceil (max r 0)
    linarith
  have hsupp_R : tsupport φ ⊆ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) ((R : ℝ) + 1) :=
    hr.trans (Metric.closedBall_subset_closedBall hR_ge)
  have hχ_mul : ∀ x, χ R x * φ x = φ x := fun x ↦ by
    by_cases hx : x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) ((R : ℝ) + 1)
    · have h1 : χ R x = 1 := (χ R).one_of_mem_closedBall hx
      simp [h1]
    · have h0 : φ x = 0 := image_eq_zero_of_notMem_tsupport fun hmem ↦ hx (hsupp_R hmem)
      simp [h0]
  have : CompactSpace (D R) := isCompact_iff_compactSpace.mp (hD_comp R)
  let φD : C(D R, ℝ) := ⟨fun y ↦ φ y.1, hφ_cont.comp continuous_subtype_val⟩
  obtain ⟨j, hj⟩ := Metric.denseRange_iff.mp (hg_dense R) φD (ε / 3) (by positivity)
  have hpt : ∀ x, |Ψ R j x - φ x| ≤ ε / 3 := fun x ↦ by
    by_cases hx : x ∈ D R
    · have hπx : π R x = ⟨x, hx⟩ := Subtype.ext (Optimization.metricProj_eq_self hx)
      have hdiff : |g R j ⟨x, hx⟩ - φ x| ≤ ε / 3 := by
        have h1 : dist (g R j ⟨x, hx⟩) (φD ⟨x, hx⟩) ≤ dist (g R j) φD :=
          ContinuousMap.dist_apply_le_dist (f := g R j) (g := φD) ⟨x, hx⟩
        rw [Real.dist_eq, dist_comm (g R j) φD] at h1
        exact h1.trans hj.le
      have hχ_nn : 0 ≤ χ R x := (χ R).nonneg
      have hχ_le : χ R x ≤ 1 := (χ R).le_one
      calc |Ψ R j x - φ x| = |χ R x * g R j ⟨x, hx⟩ - χ R x * φ x| := by
            dsimp only [Ψ]
            rw [hπx, hχ_mul x]
        _ = |χ R x * (g R j ⟨x, hx⟩ - φ x)| := by ring_nf
        _ = χ R x * |g R j ⟨x, hx⟩ - φ x| := by rw [abs_mul, abs_of_nonneg hχ_nn]
        _ ≤ 1 * (ε / 3) := mul_le_mul hχ_le hdiff (abs_nonneg _) zero_le_one
        _ = ε / 3 := one_mul _
    · have hgt : (R : ℝ) + 2 < dist x 0 := by
        simpa [D, Metric.mem_closedBall] using hx
      have hχ0 : χ R x = 0 := (χ R).zero_of_le_dist hgt.le
      have hφ0 : φ x = 0 := image_eq_zero_of_notMem_tsupport fun hmem ↦ by
        have hle : dist x 0 ≤ (R : ℝ) + 1 := Metric.mem_closedBall.mp (hsupp_R hmem)
        linarith
      simp only [Ψ, hχ0, hφ0, zero_mul, sub_self, abs_zero]
      positivity
  let m : ℕ := Nat.pair R j
  have hΦm : Φ m = Ψ R j := by
    simp [Φ, m, Nat.unpair_pair]
  have hm_lim := Metric.tendsto_atTop.mp (hΦ_lim m) (ε / 3) (by positivity)
  obtain ⟨N, hN⟩ := hm_lim
  refine ⟨N, fun k hk ↦ ?_⟩
  have hNk : |∫ x, Φ m x ∂νk k - ∫ x, Φ m x ∂μ| < ε / 3 := by
    simpa [Real.dist_eq] using hN k hk
  have := hνk k
  have hφ_int_k : Integrable φ (νk k) := hφ_cont.integrable_of_hasCompactSupport hφ_cs
  have hΦ_int_k : Integrable (Φ m) (νk k) :=
    (hΦ_good m).1.integrable_of_hasCompactSupport (hΦ_good m).2
  have hφ_int_μ : Integrable φ μ := hφ_cont.integrable_of_hasCompactSupport hφ_cs
  have hΦ_int_μ : Integrable (Φ m) μ :=
    (hΦ_good m).1.integrable_of_hasCompactSupport (hΦ_good m).2
  have hbound_k : |∫ x, φ x ∂νk k - ∫ x, Φ m x ∂νk k| ≤ ε / 3 := by
    rw [← integral_sub hφ_int_k hΦ_int_k]
    have h1 := norm_integral_le_of_norm_le_const (μ := νk k)
      (f := fun x ↦ φ x - Φ m x) (C := ε / 3)
      (ae_of_all _ fun x ↦ by
        rw [Real.norm_eq_abs, abs_sub_comm, hΦm]
        exact hpt x)
    simpa [measureReal_def] using h1
  have hbound_μ : |∫ x, Φ m x ∂μ - ∫ x, φ x ∂μ| ≤ ε / 3 := by
    rw [← integral_sub hΦ_int_μ hφ_int_μ]
    have h1 := norm_integral_le_of_norm_le_const (μ := μ)
      (f := fun x ↦ Φ m x - φ x) (C := ε / 3)
      (ae_of_all _ fun x ↦ by
        rw [Real.norm_eq_abs, hΦm]
        exact hpt x)
    simpa [measureReal_def] using h1
  rw [Real.dist_eq]
  calc |∫ x, φ x ∂νk k - ∫ x, φ x ∂μ|
      = |(∫ x, φ x ∂νk k - ∫ x, Φ m x ∂νk k) +
          (∫ x, Φ m x ∂νk k - ∫ x, Φ m x ∂μ) +
          (∫ x, Φ m x ∂μ - ∫ x, φ x ∂μ)| := by ring_nf
    _ ≤ |∫ x, φ x ∂νk k - ∫ x, Φ m x ∂νk k| +
          |∫ x, Φ m x ∂νk k - ∫ x, Φ m x ∂μ| +
          |∫ x, Φ m x ∂μ - ∫ x, φ x ∂μ| :=
        (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    _ < ε / 3 + ε / 3 + ε / 3 := by linarith
    _ = ε := by ring

end CountableTestFamily

section DiscreteApproximation

private lemma list_sum_dirac_univ {X : Type*} [MeasurableSpace X]
    (L : List (ℝ × X)) (hL : ∀ p ∈ L, 0 ≤ p.1) :
    ((L.map fun p ↦ ENNReal.ofReal p.1 • Measure.dirac p.2).sum) Set.univ =
      ENNReal.ofReal (L.map Prod.fst).sum := by
  induction L with
  | nil => simp
  | cons a t ih =>
    have ha : 0 ≤ a.1 := hL a List.mem_cons_self
    have ht : ∀ p ∈ t, 0 ≤ p.1 := fun p hp ↦ hL p (List.mem_cons_of_mem a hp)
    have htsum : 0 ≤ (t.map Prod.fst).sum :=
      List.sum_nonneg fun x hx ↦ by
        obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
        exact ht p hp
    simp only [List.map_cons, List.sum_cons, add_apply, smul_apply,
      Measure.dirac_apply_of_mem (Set.mem_univ _), smul_eq_mul, mul_one, ih ht,
      ENNReal.ofReal_add ha htsum]

private lemma integrable_list_sum_dirac {X : Type*} [MeasurableSpace X] [MeasurableSingletonClass X]
    (L : List (ℝ × X)) (φ : X → ℝ) :
    Integrable φ ((L.map fun p ↦ ENNReal.ofReal p.1 • Measure.dirac p.2).sum) := by
  induction L with
  | nil => simp
  | cons a t ih =>
    simp only [List.map_cons, List.sum_cons]
    have ha : Integrable φ (ENNReal.ofReal a.1 • Measure.dirac a.2) :=
      (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
    exact ha.add_measure ih

private lemma integral_list_sum_dirac {X : Type*} [MeasurableSpace X] [MeasurableSingletonClass X]
    (L : List (ℝ × X)) (hL : ∀ p ∈ L, 0 ≤ p.1)
    {φ : X → ℝ} (hφ : Measurable φ) :
    ∫ x, φ x ∂((L.map fun p ↦ ENNReal.ofReal p.1 • Measure.dirac p.2).sum) =
      (L.map fun p ↦ p.1 * φ p.2).sum := by
  induction L with
  | nil => simp
  | cons a t ih =>
    have ha : 0 ≤ a.1 := hL a List.mem_cons_self
    have ht : ∀ p ∈ t, 0 ≤ p.1 := fun p hp ↦ hL p (List.mem_cons_of_mem a hp)
    have hμa_int : Integrable φ (ENNReal.ofReal a.1 • Measure.dirac a.2) :=
      (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
    have hμt_int : Integrable φ
        ((t.map fun p ↦ ENNReal.ofReal p.1 • Measure.dirac p.2).sum) :=
      integrable_list_sum_dirac t φ
    simp only [List.map_cons, List.sum_cons]
    rw [integral_add_measure hμa_int hμt_int, integral_smul_measure,
      integral_dirac' φ a.2 hφ.stronglyMeasurable, ENNReal.toReal_ofReal ha, smul_eq_mul, ih ht]

/-- **Discrete approximation of compactly supported probability measures.**
Every Borel probability measure $\mu$ on $\mathbb{R}^n$ with $\mu(K^c) = 0$ for a compact set $K$
is the weak-$*$ limit of a sequence of convex combinations of Dirac masses at points of $K$. -/
theorem exists_discrete_approx_measureWeakStarTendsto
    {n : ℕ} {K : Set (EuclideanSpace ℝ (Fin n))} (hK : IsCompact K)
    {μ : Measure (EuclideanSpace ℝ (Fin n))} [IsProbabilityMeasure μ] (hμK : μ Kᶜ = 0) :
    ∃ L : ℕ → List (ℝ × EuclideanSpace ℝ (Fin n)),
      (∀ k, ∀ p ∈ L k, 0 ≤ p.1 ∧ p.2 ∈ K) ∧
      (∀ k, ((L k).map Prod.fst).sum = 1) ∧
      MeasureWeakStarTendsto
        (fun k ↦ ((L k).map fun p ↦ ENNReal.ofReal p.1 • Measure.dirac p.2).sum) μ := by
  have hcover : ∀ k : ℕ, ∃ zs : List (EuclideanSpace ℝ (Fin n)),
      (∀ z ∈ zs, z ∈ K) ∧
      K ⊆ ⋃ i : Fin zs.length, Metric.ball zs[i] (1 / ((k : ℝ) + 1)) := fun k ↦ by
    have hr : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
    obtain ⟨s, hsK, hs_fin, hs_cov⟩ := hK.elim_finite_subcover_image
      (c := fun z ↦ Metric.ball z (1 / ((k : ℝ) + 1)))
      (fun _ _ ↦ Metric.isOpen_ball)
      (fun z hz ↦ Set.mem_biUnion hz (Metric.mem_ball_self hr))
    refine ⟨hs_fin.toFinset.toList,
      fun z hz ↦ hsK (hs_fin.mem_toFinset.mp (Finset.mem_toList.mp hz)), fun x hx ↦ ?_⟩
    obtain ⟨z, hzs, hxz⟩ := Set.mem_iUnion₂.mp (hs_cov hx)
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem
      (Finset.mem_toList.mpr (hs_fin.mem_toFinset.mpr hzs))
    exact Set.mem_iUnion.mpr ⟨⟨i, hi⟩, hxz⟩
  choose zs hzsK hzs_cov using hcover
  let B : ℕ → ℕ → Set (EuclideanSpace ℝ (Fin n)) := fun k i ↦
    if h : i < (zs k).length then K ∩ Metric.ball (zs k)[i] (1 / ((k : ℝ) + 1)) else ∅
  let A : ℕ → ℕ → Set (EuclideanSpace ℝ (Fin n)) := fun k ↦ disjointed (B k)
  have hB_meas : ∀ k i, MeasurableSet (B k i) := fun k i ↦ by
    dsimp [B]
    split_ifs
    · exact hK.isClosed.measurableSet.inter Metric.isOpen_ball.measurableSet
    · exact MeasurableSet.empty
  have hA_meas : ∀ k i, MeasurableSet (A k i) := fun k ↦ MeasurableSet.disjointed (hB_meas k)
  have hA_disj : ∀ k, Pairwise (Function.onFun Disjoint (A k)) := fun k ↦ disjoint_disjointed (B k)
  have hA_sub : ∀ k (i : Fin (zs k).length),
      A k i ⊆ K ∩ Metric.ball (zs k)[i] (1 / ((k : ℝ) + 1)) := fun k i ↦ by
    have h := disjointed_subset (B k) (i : ℕ)
    have hBi : B k (i : ℕ) = K ∩ Metric.ball (zs k)[i] (1 / ((k : ℝ) + 1)) := by
      dsimp only [B]
      exact dite_eq_left i.isLt
    exact h.trans hBi.le
  have hA_union : ∀ k, (⋃ i : Fin (zs k).length, A k i) = K := fun k ↦ by
    have h1 : (⋃ i : ℕ, A k i) = ⋃ i : ℕ, B k i := iUnion_disjointed
    have h2 : (⋃ i : ℕ, A k i) = ⋃ i : Fin (zs k).length, A k i := by
      ext x
      simp only [Set.mem_iUnion]
      constructor
      · rintro ⟨i, hi⟩
        have hBi := disjointed_subset (B k) i hi
        by_cases hlt : i < (zs k).length
        · exact ⟨⟨i, hlt⟩, hi⟩
        · simp [B, hlt] at hBi
      · rintro ⟨i, hi⟩
        exact ⟨i, hi⟩
    have h3 : (⋃ i : ℕ, B k i) = K := by
      ext x
      simp only [Set.mem_iUnion]
      constructor
      · rintro ⟨i, hi⟩
        by_cases hlt : i < (zs k).length
        · dsimp only [B] at hi
          rw [dite_eq_left hlt] at hi
          exact hi.1
        · simp [B, hlt] at hi
      · intro hx
        obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hzs_cov k hx)
        refine ⟨i, ?_⟩
        dsimp only [B]
        rw [dite_eq_left i.isLt]
        exact ⟨hx, hi⟩
    rw [← h2, h1, h3]
  have hμK_eq : μ K = 1 := by
    have hadd := measure_add_measure_compl (μ := μ) hK.isClosed.measurableSet
    rw [hμK, add_zero, measure_univ] at hadd
    exact hadd
  let L : ℕ → List (ℝ × EuclideanSpace ℝ (Fin n)) := fun k ↦
    (List.finRange (zs k).length).map fun (i : Fin (zs k).length) ↦
      (μ.real (A k i), (zs k)[i])
  have hL_mem : ∀ k, ∀ p ∈ L k, 0 ≤ p.1 ∧ p.2 ∈ K := fun k p hp ↦ by
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hp
    exact ⟨measureReal_nonneg, hzsK k _ (List.getElem_mem i.isLt)⟩
  have hL_sum : ∀ k, ((L k).map Prod.fst).sum = 1 := fun k ↦ by
    have hmap : (L k).map Prod.fst =
        (List.finRange (zs k).length).map fun (i : Fin (zs k).length) ↦ μ.real (A k i) := by
      simp [L, List.map_map, Function.comp_def]
    rw [hmap, ← Fin.sum_univ_def]
    have hdisj_fin : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin (zs k).length)))
        (fun i : Fin (zs k).length ↦ A k i) := fun i _ j _ hij ↦
      hA_disj k (Fin.val_ne_of_ne hij)
    rw [← measureReal_biUnion_finset hdisj_fin (fun i _ ↦ hA_meas k i)]
    have hunion : (⋃ i ∈ (Finset.univ : Finset (Fin (zs k).length)), A k i) = K := by
      simpa using hA_union k
    rw [hunion, measureReal_def, hμK_eq, ENNReal.toReal_one]
  let νk : ℕ → Measure (EuclideanSpace ℝ (Fin n)) :=
    fun k ↦ ((L k).map fun p ↦ ENNReal.ofReal p.1 • Measure.dirac p.2).sum
  have hνk_prob : ∀ k, IsProbabilityMeasure (νk k) := fun k ↦ by
    constructor
    rw [list_sum_dirac_univ (L k) (fun p hp ↦ (hL_mem k p hp).1), hL_sum k, ENNReal.ofReal_one]
  refine ⟨L, hL_mem, hL_sum, ?_⟩
  rw [measureWeakStarTendsto_def]
  refine ⟨hνk_prob, inferInstance, fun φ hφ_cont hφ_cs ↦ ?_⟩
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hunif : UniformContinuous φ := hφ_cs.uniformContinuous_of_continuous hφ_cont
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuous_iff.mp hunif (ε / 2) (by positivity)
  obtain ⟨k₀, hk₀⟩ := exists_nat_one_div_lt hδ_pos
  refine ⟨k₀, fun k hk ↦ ?_⟩
  have hr_lt : 1 / ((k : ℝ) + 1) < δ := by
    refine lt_of_le_of_lt ?_ hk₀
    exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hk 1)
  have hint_νk : ∫ x, φ x ∂νk k = ∑ i : Fin (zs k).length, μ.real (A k i) * φ (zs k)[i] := by
    rw [integral_list_sum_dirac (L k) (fun p hp ↦ (hL_mem k p hp).1) hφ_cont.measurable]
    simp [L, List.map_map, Function.comp_def, Fin.sum_univ_def]
  have hφ_int : Integrable φ μ := hφ_cont.integrable_of_hasCompactSupport hφ_cs
  have hint_μ : ∫ x, φ x ∂μ = ∑ i : Fin (zs k).length, ∫ x in A k i, φ x ∂μ := by
    have hK_int : ∫ x, φ x ∂μ = ∫ x in K, φ x ∂μ := by
      rw [← setIntegral_univ, ← Measure.restrict_univ (μ := μ)]
      have hres : μ.restrict K = μ := Measure.restrict_eq_self_of_ae_mem (by
        rwa [ae_iff])
      simp [hres]
    rw [hK_int]
    have hdisj_fin :
        (↑(Finset.univ : Finset (Fin (zs k).length)) : Set (Fin (zs k).length)).Pairwise
          (Function.onFun Disjoint (fun i : Fin (zs k).length ↦ A k i)) := fun i _ j _ hij ↦
      hA_disj k (Fin.val_ne_of_ne hij)
    have hunion : (⋃ i ∈ (Finset.univ : Finset (Fin (zs k).length)), A k i) = K := by
      simpa using hA_union k
    rw [← hunion, integral_biUnion_finset (Finset.univ : Finset (Fin (zs k).length))
      (fun (i : Fin (zs k).length) _ ↦ hA_meas k i) hdisj_fin
      (fun _ _ ↦ hφ_int.integrableOn)]
  rw [Real.dist_eq, hint_νk, hint_μ, ← Finset.sum_sub_distrib]
  have hterm : ∀ i : Fin (zs k).length,
      μ.real (A k i) * φ (zs k)[i] - ∫ x in A k i, φ x ∂μ =
        ∫ x in A k i, (φ (zs k)[i] - φ x) ∂μ := fun i ↦ by
    rw [integral_sub (integrableOn_const (hs := measure_ne_top μ _)) hφ_int.integrableOn,
      setIntegral_const, smul_eq_mul]
  simp_rw [hterm]
  have hsum_bound : |∑ i : Fin (zs k).length, ∫ x in A k i, (φ (zs k)[i] - φ x) ∂μ| ≤
      ∑ i : Fin (zs k).length, (ε / 2) * μ.real (A k i) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
    have hle := norm_setIntegral_le_of_norm_le_const (μ := μ) (s := A k i)
      (f := fun x ↦ φ (zs k)[i] - φ x) (C := ε / 2)
      (measure_lt_top μ _) (fun x hx ↦ ?_)
    · simpa [Real.norm_eq_abs, measureReal_def] using hle
    · have hball : dist x (zs k)[i] < 1 / ((k : ℝ) + 1) :=
        Metric.mem_ball.mp (hA_sub k i hx).2
      have hdist : dist (φ (zs k)[i]) (φ x) < ε / 2 := by
        rw [dist_comm]
        exact hδ (hball.trans hr_lt)
      simpa [Real.norm_eq_abs, Real.dist_eq] using hdist.le
  have hsum_eq : ∑ i : Fin (zs k).length, (ε / 2) * μ.real (A k i) = ε / 2 := by
    rw [← Finset.mul_sum]
    have hdisj_fin : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin (zs k).length)))
        (fun i : Fin (zs k).length ↦ A k i) := fun i _ j _ hij ↦ hA_disj k (Fin.val_ne_of_ne hij)
    have hunion : (⋃ i ∈ (Finset.univ : Finset (Fin (zs k).length)), A k i) = K := by
      simpa using hA_union k
    rw [← measureReal_biUnion_finset hdisj_fin (fun i _ ↦ hA_meas k i), hunion,
      measureReal_def, hμK_eq, ENNReal.toReal_one, mul_one]
  linarith

end DiscreteApproximation

section ZeroCostFlux

private lemma hasDistDiv_polyhedralFlux {n : ℕ}
    (edges : List (ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)))
    (hedges : ∀ e ∈ edges, 0 ≤ e.1) :
    HasDistDiv (polyhedralFlux edges)
      ((edges.map fun e ↦ ENNReal.ofReal e.1 • Measure.dirac e.2.1).sum)
      ((edges.map fun e ↦ ENNReal.ofReal e.1 • Measure.dirac e.2.2).sum) := by
  induction edges with
  | nil =>
    rw [polyhedralFlux_nil]
    exact HasDistDiv.zero
  | cons e es ih =>
    have he : 0 ≤ e.1 := hedges e List.mem_cons_self
    have hes : ∀ e' ∈ es, 0 ≤ e'.1 := fun e' he' ↦ hedges e' (List.mem_cons_of_mem e he')
    simp only [polyhedralFlux_cons, List.map_cons, List.sum_cons]
    exact ((hasDistDiv_segmentVectorMeasure e.2.1 e.2.2).smul_of_nonneg he).add (ih hes)

private lemma variation_polyhedralFlux_univ_le {n : ℕ}
    (edges : List (ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)))
    (hedges : ∀ e ∈ edges, 0 ≤ e.1) :
    (polyhedralFlux edges).variation Set.univ ≤
      (edges.map fun e ↦ ENNReal.ofReal e.1 * edist e.2.1 e.2.2).sum := by
  induction edges with
  | nil => simp
  | cons e es ih =>
    have he : 0 ≤ e.1 := hedges e List.mem_cons_self
    have hes : ∀ e' ∈ es, 0 ≤ e'.1 := fun e' he' ↦ hedges e' (List.mem_cons_of_mem e he')
    simp only [polyhedralFlux_cons, List.map_cons, List.sum_cons]
    have hadd := VectorMeasure.variation_add_le
      (μ := e.1 • segmentVectorMeasure e.2.1 e.2.2) (ν := polyhedralFlux es) Set.univ
    refine hadd.trans ?_
    rw [add_apply, VectorMeasure.variation_smul, smul_apply,
      variation_segmentVectorMeasure_univ, ENNReal.smul_def, ← eNorm_eq_nnNorm,
      Real.eNorm_eq_ofReal he]
    exact add_le_add le_rfl (ih hes)

private lemma variation_polyhedralFlux_compl_eq_zero {n : ℕ}
    {K : Set (EuclideanSpace ℝ (Fin n))} (hK_conv : Convex ℝ K)
    (edges : List (ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)))
    (hedges : ∀ e ∈ edges, e.2.1 ∈ K ∧ e.2.2 ∈ K) :
    (polyhedralFlux edges).variation Kᶜ = 0 := by
  induction edges with
  | nil => simp
  | cons e es ih =>
    have he := hedges e List.mem_cons_self
    have hes : ∀ e' ∈ es, e'.2.1 ∈ K ∧ e'.2.2 ∈ K :=
      fun e' he' ↦ hedges e' (List.mem_cons_of_mem e he')
    have hseg_meas : MeasurableSet (segment ℝ e.2.1 e.2.2) := by
      rw [segment_eq_image_lineMap]
      exact (isCompact_Icc.image
        (lipschitzWith_lineMap e.2.1 e.2.2).continuous).isClosed.measurableSet
    have hseg : (segmentVectorMeasure e.2.1 e.2.2).variation Kᶜ = 0 := by
      rw [variation_segmentVectorMeasure, Measure.restrict_apply' hseg_meas]
      have hempty : Kᶜ ∩ segment ℝ e.2.1 e.2.2 = ∅ := by
        ext x
        simp only [Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_empty_iff_false, iff_false,
          not_and]
        intro hnot hmem
        exact hnot (hK_conv.segment_subset he.1 he.2 hmem)
      rw [hempty, measure_empty]
    have hle : (polyhedralFlux (e :: es)).variation Kᶜ ≤ 0 := by
      rw [polyhedralFlux_cons]
      refine (VectorMeasure.variation_add_le (μ := e.1 • segmentVectorMeasure e.2.1 e.2.2)
        (ν := polyhedralFlux es) Kᶜ).trans ?_
      rw [add_apply, VectorMeasure.variation_smul, smul_apply, hseg, ih hes, smul_zero, add_zero]
    exact le_antisymm hle bot_le

private lemma polyhedralBranchedCost_eq_zero_of_zero {n : ℕ} {τ : ℝ → ℝ}
    (hτ : ∀ m : ℝ, 0 ≤ m → τ m = 0)
    (edges : List (ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)))
    (hedges : ∀ e ∈ edges, 0 ≤ e.1) :
    polyhedralBranchedCost τ edges = 0 := by
  induction edges with
  | nil => simp
  | cons e es ih =>
    have he : 0 ≤ e.1 := hedges e List.mem_cons_self
    have hes : ∀ e' ∈ es, 0 ≤ e'.1 := fun e' he' ↦ hedges e' (List.mem_cons_of_mem e he')
    simp [polyhedralBranchedCost_cons, hτ e.1 he, ih hes]

private lemma hasDistDiv_cancel_add {n : ℕ}
    {F : VectorMeasure (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n))}
    {μp μm ρ : Measure (EuclideanSpace ℝ (Fin n))}
    [IsFiniteMeasure μp] [IsFiniteMeasure μm] [IsFiniteMeasure ρ]
    (h : HasDistDiv F (μp + ρ) (ρ + μm)) :
    HasDistDiv F μp μm := by
  rw [hasDistDiv_def]
  refine ⟨h.hasBoundedVariation, inferInstance, inferInstance, fun φ hφ hK ↦ ?_⟩
  have h1 := h.integral_gradient_eq hφ hK
  have hip : Integrable φ μp := hφ.continuous.integrable_of_hasCompactSupport hK
  have him : Integrable φ μm := hφ.continuous.integrable_of_hasCompactSupport hK
  have hir : Integrable φ ρ := hφ.continuous.integrable_of_hasCompactSupport hK
  rw [integral_add_measure hip hir, integral_add_measure hir him] at h1
  linarith

private lemma list_sum_const_dirac {X : Type*} [MeasurableSpace X]
    (L : List (ℝ × X)) (hL : ∀ p ∈ L, 0 ≤ p.1) (x₀ : X) :
    (L.map fun p ↦ ENNReal.ofReal p.1 • Measure.dirac x₀).sum =
      ENNReal.ofReal (L.map Prod.fst).sum • Measure.dirac x₀ := by
  induction L with
  | nil => simp
  | cons a t ih =>
    have ha : 0 ≤ a.1 := hL a List.mem_cons_self
    have ht : ∀ p ∈ t, 0 ≤ p.1 := fun p hp ↦ hL p (List.mem_cons_of_mem a hp)
    have htsum : 0 ≤ (t.map Prod.fst).sum :=
      List.sum_nonneg fun x hx ↦ by
        obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
        exact ht p hp
    simp only [List.map_cons, List.sum_cons, ih ht, ENNReal.ofReal_add ha htsum, add_smul]

/-- **Zero-cost supported admissible flux for an identically vanishing cost.**
If $\tau$ vanishes on $[0, \infty)$ and $\mu_+, \mu_-$ are Borel probability measures supported on
a compact convex set $K \subseteq \mathbb{R}^n$, then there exists a vector measure $F$ supported on
$K$ with $\mathrm{div}(F) = \mu_+ - \mu_-$ and $\mathcal{J}^{\tau, \mu_+, \mu_-}[F] = 0$. -/
theorem exists_supported_zero_cost_flux
    {n : ℕ} {τ : ℝ → ℝ} (hτ_zero : ∀ m : ℝ, 0 ≤ m → τ m = 0)
    {K : Set (EuclideanSpace ℝ (Fin n))} (hK_comp : IsCompact K) (hK_conv : Convex ℝ K)
    {μp μm : Measure (EuclideanSpace ℝ (Fin n))} [IsProbabilityMeasure μp] [IsProbabilityMeasure μm]
    (hμp : μp Kᶜ = 0) (hμm : μm Kᶜ = 0) :
    ∃ F : VectorMeasure (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)),
      HasDistDiv F μp μm ∧ F.variation Kᶜ = 0 ∧ branchedTransportCost τ μp μm F = 0 := by
  have hK_ne : K.Nonempty := by
    by_contra hempty
    rw [Set.not_nonempty_iff_eq_empty] at hempty
    rw [hempty, Set.compl_empty, measure_univ] at hμp
    exact one_ne_zero hμp
  obtain ⟨x₀, hx₀⟩ := hK_ne
  obtain ⟨Lp, hLp_mem, hLp_sum, hLp_ws⟩ :=
    exists_discrete_approx_measureWeakStarTendsto hK_comp hμp
  obtain ⟨Lm, hLm_mem, hLm_sum, hLm_ws⟩ :=
    exists_discrete_approx_measureWeakStarTendsto hK_comp hμm
  rw [measureWeakStarTendsto_def] at hLp_ws hLm_ws
  let μpk : ℕ → Measure (EuclideanSpace ℝ (Fin n)) :=
    fun k ↦ ((Lp k).map fun p ↦ ENNReal.ofReal p.1 • Measure.dirac p.2).sum
  let μmk : ℕ → Measure (EuclideanSpace ℝ (Fin n)) :=
    fun k ↦ ((Lm k).map fun p ↦ ENNReal.ofReal p.1 • Measure.dirac p.2).sum
  let edges : ℕ → List (ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) := fun k ↦
    ((Lp k).map fun p ↦ (p.1, p.2, x₀)) ++ ((Lm k).map fun p ↦ (p.1, x₀, p.2))
  let Fk : ℕ → VectorMeasure (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)) :=
    fun k ↦ polyhedralFlux (edges k)
  have hedges_nonneg : ∀ k, ∀ e ∈ edges k, 0 ≤ e.1 := fun k e he ↦ by
    rcases List.mem_append.mp he with h | h
    · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp h
      exact (hLp_mem k p hp).1
    · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp h
      exact (hLm_mem k p hp).1
  have hedges_mem : ∀ k, ∀ e ∈ edges k, e.2.1 ∈ K ∧ e.2.2 ∈ K := fun k e he ↦ by
    rcases List.mem_append.mp he with h | h
    · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp h
      exact ⟨(hLp_mem k p hp).2, hx₀⟩
    · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp h
      exact ⟨hx₀, (hLm_mem k p hp).2⟩
  have hFk_div : ∀ k, HasDistDiv (Fk k) (μpk k) (μmk k) := fun k ↦ by
    have hraw := hasDistDiv_polyhedralFlux (edges k) (hedges_nonneg k)
    have hsrc : ((edges k).map fun e ↦ ENNReal.ofReal e.1 • Measure.dirac e.2.1).sum =
        μpk k + Measure.dirac x₀ := by
      simp only [edges, List.map_append, List.sum_append, List.map_map, Function.comp_def]
      rw [list_sum_const_dirac (Lm k) (fun p hp ↦ (hLm_mem k p hp).1) x₀, hLm_sum k,
        ENNReal.ofReal_one, one_smul]
    have hsnk : ((edges k).map fun e ↦ ENNReal.ofReal e.1 • Measure.dirac e.2.2).sum =
        Measure.dirac x₀ + μmk k := by
      simp only [edges, List.map_append, List.sum_append, List.map_map, Function.comp_def]
      rw [list_sum_const_dirac (Lp k) (fun p hp ↦ (hLp_mem k p hp).1) x₀, hLp_sum k,
        ENNReal.ofReal_one, one_smul]
    rw [hsrc, hsnk] at hraw
    have : IsProbabilityMeasure (μpk k) := hLp_ws.1 k
    have : IsProbabilityMeasure (μmk k) := hLm_ws.1 k
    exact hasDistDiv_cancel_add hraw
  have hFk_supp : ∀ k, (Fk k).variation Kᶜ = 0 := fun k ↦
    variation_polyhedralFlux_compl_eq_zero hK_conv (edges k) (hedges_mem k)
  let D : ℝ≥0∞ := Metric.ediam K
  have hD_ne_top : D ≠ ⊤ := hK_comp.isBounded.ediam_ne_top
  have h2D_ne_top : 2 * D ≠ ⊤ := ENNReal.mul_ne_top (by simp) hD_ne_top
  have hFk_bound : ∀ k, (Fk k).variation Set.univ ≤ 2 * D := fun k ↦ by
    refine (variation_polyhedralFlux_univ_le (edges k) (hedges_nonneg k)).trans ?_
    have hlist_le : ∀ (L : List (ℝ × EuclideanSpace ℝ (Fin n))),
        (∀ p ∈ L, 0 ≤ p.1 ∧ p.2 ∈ K) → ((L.map Prod.fst).sum = 1) →
        (L.map fun p ↦ ENNReal.ofReal p.1 * edist p.2 x₀).sum ≤ D := fun L hLm' hLs ↦ by
      have h1 : (L.map fun p ↦ ENNReal.ofReal p.1 * edist p.2 x₀).sum ≤
          (L.map fun p ↦ ENNReal.ofReal p.1 * D).sum := by
        clear hLs
        induction L with
        | nil => simp
        | cons a t ih =>
          have ha := hLm' a List.mem_cons_self
          have ht : ∀ p ∈ t, 0 ≤ p.1 ∧ p.2 ∈ K :=
            fun p hp ↦ hLm' p (List.mem_cons_of_mem a hp)
          simp only [List.map_cons, List.sum_cons]
          exact add_le_add (mul_le_mul_right (Metric.edist_le_ediam_of_mem ha.2 hx₀) _) (ih ht)
      have h2 : (L.map fun p ↦ ENNReal.ofReal p.1 * D).sum =
          ENNReal.ofReal (L.map Prod.fst).sum * D := by
        clear h1 hLs
        induction L with
        | nil => simp
        | cons a t ih =>
          have ha := (hLm' a List.mem_cons_self).1
          have ht : ∀ p ∈ t, 0 ≤ p.1 ∧ p.2 ∈ K :=
            fun p hp ↦ hLm' p (List.mem_cons_of_mem a hp)
          have htsum : 0 ≤ (t.map Prod.fst).sum :=
            List.sum_nonneg fun x hx ↦ by
              obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
              exact (ht p hp).1
          simp only [List.map_cons, List.sum_cons, ih ht, ENNReal.ofReal_add ha htsum, add_mul]
      rw [h2, hLs, ENNReal.ofReal_one, one_mul] at h1
      exact h1
    simp only [edges, List.map_append, List.sum_append, List.map_map, Function.comp_def]
    have hp_le := hlist_le (Lp k) (hLp_mem k) (hLp_sum k)
    have hm_le : ((Lm k).map fun p ↦ ENNReal.ofReal p.1 * edist x₀ p.2).sum ≤ D := by
      simpa only [edist_comm x₀] using hlist_le (Lm k) (hLm_mem k) (hLm_sum k)
    calc ((Lp k).map fun p ↦ ENNReal.ofReal p.1 * edist p.2 x₀).sum +
          ((Lm k).map fun p ↦ ENNReal.ofReal p.1 * edist x₀ p.2).sum
        ≤ D + D := add_le_add hp_le hm_le
      _ = 2 * D := (two_mul D).symm
  obtain ⟨F, φ, _, hFK, hφ_mono, hF_ws⟩ :=
    exists_subseq_vectorMeasureWeakStarTendsto_of_isCompact_support hK_comp h2D_ne_top
      hFk_supp hFk_bound
  have hμp_sub : MeasureWeakStarTendsto (fun k ↦ μpk (φ k)) μp := by
    rw [measureWeakStarTendsto_def]
    exact ⟨fun k ↦ hLp_ws.1 (φ k), hLp_ws.2.1,
      fun f hf_cont hf_cs ↦ (hLp_ws.2.2 f hf_cont hf_cs).comp hφ_mono.tendsto_atTop⟩
  have hμm_sub : MeasureWeakStarTendsto (fun k ↦ μmk (φ k)) μm := by
    rw [measureWeakStarTendsto_def]
    exact ⟨fun k ↦ hLm_ws.1 (φ k), hLm_ws.2.1,
      fun f hf_cont hf_cs ↦ (hLm_ws.2.2 f hf_cont hf_cs).comp hφ_mono.tendsto_atTop⟩
  have hseq : IsApproxGraphSeq (fun k ↦ Fk (φ k)) (fun k ↦ μpk (φ k)) (fun k ↦ μmk (φ k))
      (fun k ↦ edges (φ k)) F μp μm := by
    rw [isApproxGraphSeq_def]
    exact ⟨fun k ↦ ⟨hedges_nonneg (φ k), rfl, hFk_div (φ k)⟩, hF_ws, hμp_sub, hμm_sub⟩
  have hcost_zero : branchedTransportCost τ μp μm F = 0 := by
    refine le_antisymm ?_ bot_le
    rw [branchedTransportCost_def]
    refine (iInf_le _ (fun k ↦ Fk (φ k))).trans ?_
    refine (iInf_le _ (fun k ↦ μpk (φ k))).trans ?_
    refine (iInf_le _ (fun k ↦ μmk (φ k))).trans ?_
    refine (iInf_le _ (fun k ↦ edges (φ k))).trans ?_
    refine (iInf_le _ hseq).trans ?_
    have h0 : (fun k ↦ polyhedralBranchedCost τ (edges (φ k))) = fun _ ↦ 0 :=
      funext fun k ↦ polyhedralBranchedCost_eq_zero_of_zero hτ_zero (edges (φ k))
        (hedges_nonneg (φ k))
    rw [h0, liminf_const]
  have hdiv : HasDistDiv F μp μm :=
    hasDistDiv_of_branchedTransportCost_lt_top (by rw [hcost_zero]; exact ENNReal.zero_lt_top)
  exact ⟨F, hdiv, hFK, hcost_zero⟩

end ZeroCostFlux

end PaperLib.Geometry.MeasureTheory
