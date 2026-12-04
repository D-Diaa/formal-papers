module

public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Probability.Independence.InfinitePi
public import Mathlib.Topology.ContinuousMap.Ordered
public import TauCeti.MeasureTheory.Constructions.Baire.Basic

import PaperLib.MeasureTheory.Constructions.BaireRegularity
import Mathlib.Analysis.Normed.Module.WeakDual
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Topology.ContinuousMap.StoneWeierstrass
import TauCeti.MeasureTheory.Integral.RieszMarkovKakutani.Compact
import TauCeti.MeasureTheory.Measure.ProductKernel

/-!
# Weak Baire Topology, Compactness, Giry Identification, and Baire Weak Mixtures

This module develops the weak Baire topology `PaperLib.ProbabilityTheory.baireWeakTopology`
and its Baire $\sigma$-algebra `PaperLib.ProbabilityTheory.baireWeakMeasurableSpace` on
`@ProbabilityMeasure S (TauCeti.baire S)` for an arbitrary topological space $S$, establishes
Hausdorff separation (`PaperLib.ProbabilityTheory.t2Space_baireWeakTopology`), Banach–Alaoglu
compactness (`PaperLib.ProbabilityTheory.compactSpace_baireWeakTopology`),
Riesz–Markov–Kakutani representation for Baire probability measures
(`PaperLib.ProbabilityTheory.exists_baireProbabilityMeasure_of_positiveLinearFunctional`),
uniqueness from continuous integrals
(`PaperLib.ProbabilityTheory.eq_of_forall_integral_baire_eq`), product Baire coincidences
(`PaperLib.ProbabilityTheory.baire_pi_eq_pi_baire_of_type`,
`PaperLib.ProbabilityTheory.baire_pi_eq_pi_baire`), Giry measurability coincidence
(`PaperLib.ProbabilityTheory.baire_baireWeakTopology_eq_giry`), continuity of i.i.d. product
expectations (`PaperLib.ProbabilityTheory.continuous_integral_infinitePi_baire`), and
finite-prefix Baire weak mixtures (`PaperLib.ProbabilityTheory.baireWeakMixture`) under standard
Lean axioms.

## Main declarations

* `PaperLib.ProbabilityTheory.baireWeakTopology`,
  `PaperLib.ProbabilityTheory.baireWeakTopology_def`,
  `PaperLib.ProbabilityTheory.continuous_integral_baireWeakTopology`,
  `PaperLib.ProbabilityTheory.continuous_iff_forall_integral_baireWeakTopology`: weak Baire
  topology and its universal property.
* `PaperLib.ProbabilityTheory.baireWeakMeasurableSpace`,
  `PaperLib.ProbabilityTheory.baireWeakMeasurableSpace_def`,
  `PaperLib.ProbabilityTheory.continuous_measurable_baire_real`: Baire $\sigma$-algebra of the
  weak Baire topology and Baire measurability of real continuous maps.
* `PaperLib.ProbabilityTheory.t2Space_baireWeakTopology`,
  `PaperLib.ProbabilityTheory.eq_of_forall_integral_baire_eq`,
  `PaperLib.ProbabilityTheory.exists_baireProbabilityMeasure_of_positiveLinearFunctional`,
  `PaperLib.ProbabilityTheory.compactSpace_baireWeakTopology`: separation, Riesz–Baire
  representation, and Banach–Alaoglu compactness.
* `PaperLib.ProbabilityTheory.baire_pi_eq_pi_baire_of_type`,
  `PaperLib.ProbabilityTheory.baire_pi_eq_pi_baire`,
  `PaperLib.ProbabilityTheory.baire_baireWeakTopology_eq_giry`,
  `PaperLib.ProbabilityTheory.continuous_integral_infinitePi_baire`: product Baire and Giry
  coincidences together with continuity of i.i.d. product expectations.
* `PaperLib.ProbabilityTheory.baireWeakMixture`,
  `PaperLib.ProbabilityTheory.baireWeakMixture_def`,
  `PaperLib.ProbabilityTheory.baireWeakMixture_apply`,
  `PaperLib.ProbabilityTheory.isProbabilityMeasure_baireWeakMixture`,
  `PaperLib.ProbabilityTheory.baireWeakMixture_dirac`,
  `PaperLib.ProbabilityTheory.integral_baireWeakMixture`: finite-prefix i.i.d. Baire weak
  mixtures.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set TopologicalSpace
open scoped ENNReal Topology

namespace PaperLib.ProbabilityTheory

/-! ### Weak Baire topology and Baire $\sigma$-algebra -/

section BaireWeakTopology

/-- The weak topology on `@ProbabilityMeasure S (TauCeti.baire S)` induced by integration against
all $f \in C(S, \mathbb{R})$, defined as an explicit `def` rather than an `instance` to avoid
typeclass diamonds. -/
@[instance_reducible]
def baireWeakTopology (S : Type*) [TopologicalSpace S] :
    TopologicalSpace (@ProbabilityMeasure S (TauCeti.baire S)) :=
  TopologicalSpace.induced
    (fun Q : @ProbabilityMeasure S (TauCeti.baire S) ↦
      fun f : C(S, ℝ) ↦ @MeasureTheory.integral S ℝ _ _ (TauCeti.baire S) Q.1 f)
    Pi.topologicalSpace

/-- Definitional formula for `PaperLib.ProbabilityTheory.baireWeakTopology`. -/
lemma baireWeakTopology_def (S : Type*) [TopologicalSpace S] :
    baireWeakTopology S =
      TopologicalSpace.induced
        (fun Q : @ProbabilityMeasure S (TauCeti.baire S) ↦
          fun f : C(S, ℝ) ↦ @MeasureTheory.integral S ℝ _ _ (TauCeti.baire S) Q.1 f)
        Pi.topologicalSpace := by rfl

/-- Integrating any $f \in C(S, \mathbb{R})$ against a Baire probability measure is continuous
with respect to `PaperLib.ProbabilityTheory.baireWeakTopology`. -/
theorem continuous_integral_baireWeakTopology {S : Type*} [TopologicalSpace S] (f : C(S, ℝ)) :
    @Continuous (@ProbabilityMeasure S (TauCeti.baire S)) ℝ (baireWeakTopology S) _
      (fun Q ↦ @MeasureTheory.integral S ℝ _ _ (TauCeti.baire S) Q.1 f) := by
  let : TopologicalSpace (@ProbabilityMeasure S (TauCeti.baire S)) := baireWeakTopology S
  have h1 : @Continuous (@ProbabilityMeasure S (TauCeti.baire S)) (C(S, ℝ) → ℝ)
      (baireWeakTopology S) Pi.topologicalSpace
      (fun Q f ↦ @MeasureTheory.integral S ℝ _ _ (TauCeti.baire S) Q.1 f) := by
    rw [baireWeakTopology_def]; exact continuous_induced_dom
  exact continuous_pi_iff.mp h1 f

/-- Universal property of `PaperLib.ProbabilityTheory.baireWeakTopology`: continuity into Baire
probability measures is equivalent to continuity after integrating against every
$f \in C(S, \mathbb{R})$. -/
theorem continuous_iff_forall_integral_baireWeakTopology {S : Type*} [TopologicalSpace S]
    {T : Type*} [TopologicalSpace T] (φ : T → @ProbabilityMeasure S (TauCeti.baire S)) :
    @Continuous T (@ProbabilityMeasure S (TauCeti.baire S)) _ (baireWeakTopology S) φ ↔
      ∀ f : C(S, ℝ),
        Continuous
          (fun t ↦ @MeasureTheory.integral S ℝ _ _ (TauCeti.baire S) (φ t).1 f) := by
  rw [baireWeakTopology_def, continuous_induced_rng, continuous_pi_iff]; rfl

/-- The Baire $\sigma$-algebra on `@ProbabilityMeasure S (TauCeti.baire S)` induced by
`PaperLib.ProbabilityTheory.baireWeakTopology`. -/
@[expose, instance_reducible]
def baireWeakMeasurableSpace (S : Type*) [TopologicalSpace S] :
    MeasurableSpace (@ProbabilityMeasure S (TauCeti.baire S)) :=
  @TauCeti.baire (@ProbabilityMeasure S (TauCeti.baire S)) (baireWeakTopology S)

/-- Definitional formula for `PaperLib.ProbabilityTheory.baireWeakMeasurableSpace`. -/
lemma baireWeakMeasurableSpace_def (S : Type*) [TopologicalSpace S] :
    baireWeakMeasurableSpace S =
      @TauCeti.baire (@ProbabilityMeasure S (TauCeti.baire S)) (baireWeakTopology S) := by rfl

/-- Every continuous real-valued map on a topological space is Baire measurable with respect to
the canonical real Borel measurable space. -/
theorem continuous_measurable_baire_real {X : Type*} [TopologicalSpace X]
    {f : X → ℝ} (hf : Continuous f) :
    @Measurable X ℝ (TauCeti.baire X) Real.measurableSpace f := by
  have h : @Measurable X ℝ (TauCeti.baire X) (borel ℝ) f := by
    rw [← MeasureTheory.baire_eq_borel ℝ]; exact hf.measurable_baire
  exact h

private theorem isPiSystem_zeroSets (X : Type*) [TopologicalSpace X] :
    IsPiSystem (TopologicalSpace.zeroSets X) := by
  rintro Z₁ hZ₁ Z₂ hZ₂ _
  rw [TopologicalSpace.mem_zeroSets_iff_exists_preimage_singleton] at hZ₁ hZ₂ ⊢
  obtain ⟨f₁, rfl⟩ := hZ₁; obtain ⟨f₂, rfl⟩ := hZ₂
  refine ⟨⟨fun x ↦ |f₁ x| + |f₂ x|, by fun_prop⟩, ?_⟩
  ext x; simp only [mem_inter_iff, mem_preimage, mem_singleton_iff, ContinuousMap.coe_mk]
  exact ⟨fun ⟨h1, h2⟩ ↦ by simp [h1, h2], fun h ↦
    ⟨abs_eq_zero.mp (by linarith [abs_nonneg (f₁ x), abs_nonneg (f₂ x)]),
     abs_eq_zero.mp (by linarith [abs_nonneg (f₁ x), abs_nonneg (f₂ x)])⟩⟩

private theorem exists_continuous_cutoff_tendsto_indicator {X : Type*} [TopologicalSpace X]
    {Z : Set X} (hZ : Z ∈ TopologicalSpace.zeroSets X) :
    ∃ φ : ℕ → C(X, ℝ), (∀ n x, 0 ≤ φ n x ∧ φ n x ≤ 1) ∧
      ∀ x, Tendsto (fun n ↦ φ n x) atTop (𝓝 (Z.indicator (fun _ ↦ (1 : ℝ)) x)) := by
  obtain ⟨g, rfl⟩ := TopologicalSpace.mem_zeroSets_iff_exists_preimage_singleton.mp hZ
  refine ⟨fun n ↦ ⟨fun x ↦ max 0 (1 - ((n : ℝ) + 1) * |g x|), by fun_prop⟩,
    fun n x ↦ ⟨le_max_left _ _, max_le zero_le_one (sub_le_self _ (by positivity))⟩, fun x ↦ ?_⟩
  by_cases hx : g x = 0
  · simp [hx]
  · have hpos : 0 < |g x| := abs_pos.mpr hx
    rw [indicator_of_notMem (by simp [hx]) _]; obtain ⟨N, hN⟩ := exists_nat_gt (1 / |g x|)
    refine tendsto_const_nhds.congr' (eventually_atTop.2 ⟨N, fun n hn ↦ ?_⟩)
    have hn' : 1 / |g x| < (n : ℝ) + 1 := by
      have : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn; linarith
    have hge : 1 ≤ ((n : ℝ) + 1) * |g x| := by rw [div_lt_iff₀ hpos] at hn'; linarith
    simp [max_eq_left (sub_nonpos.mpr hge)]

private theorem tendsto_integral_cutoff_measureReal {X : Type*} [TopologicalSpace X]
    {Z : Set X} (hZ : Z ∈ TopologicalSpace.zeroSets X) :
    ∃ ψ : ℕ → C(X, ℝ), ∀ Q : @ProbabilityMeasure X (TauCeti.baire X),
      Tendsto
        (fun n ↦ let : MeasurableSpace X := TauCeti.baire X; ∫ x, ψ n x ∂(Q : Measure X))
        atTop (𝓝 ((Q : @Measure X (TauCeti.baire X)).real Z)) := by
  let : MeasurableSpace X := TauCeti.baire X
  obtain ⟨ψ, hbound, hψtend⟩ := exists_continuous_cutoff_tendsto_indicator hZ
  refine ⟨ψ, fun Q ↦ ?_⟩
  have hint_eq : ∫ x, Z.indicator (fun _ ↦ (1 : ℝ)) x ∂(Q : Measure X) =
      (Q : Measure X).real Z := by
    rw [integral_indicator_const (1 : ℝ) (MeasureTheory.measurableSet_baire_of_mem_zeroSets hZ),
      smul_eq_mul, mul_one]
  rw [← hint_eq]
  refine tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ))
    (fun n ↦ (ψ n).measurable_baire.aestronglyMeasurable) (integrable_const 1)
    (fun n ↦ Eventually.of_forall fun x ↦ ?_) (Eventually.of_forall hψtend)
  rw [Real.norm_of_nonneg (hbound n x).1]; exact (hbound n x).2

private theorem injective_integral_baireProbabilityMeasure (X : Type*) [TopologicalSpace X] :
    Function.Injective (fun Q : @ProbabilityMeasure X (TauCeti.baire X) ↦
      fun f : C(X, ℝ) ↦ @MeasureTheory.integral X ℝ _ _ (TauCeti.baire X) Q.1 f) := by
  intro Q₁ Q₂ hQ; let : MeasurableSpace X := TauCeti.baire X
  apply ProbabilityMeasure.toMeasure_injective
  refine MeasureTheory.ext_of_generate_finite (TopologicalSpace.zeroSets X)
    (MeasureTheory.generateFrom_zeroSets_eq_baire X).symm (isPiSystem_zeroSets X)
    (fun Z hZ ↦ ?_) (by simp)
  obtain ⟨ψ, hlim⟩ := tendsto_integral_cutoff_measureReal hZ
  have h1 := hlim Q₁; have h2 := hlim Q₂
  have heq_seq : (fun n ↦ ∫ x, ψ n x ∂(Q₁ : Measure X)) =
      (fun n ↦ ∫ x, ψ n x ∂(Q₂ : Measure X)) := by ext n; exact congrFun hQ (ψ n)
  rw [heq_seq] at h1
  rw [← MeasureTheory.ofReal_measureReal (measure_ne_top (Q₁ : Measure X) Z),
    ← MeasureTheory.ofReal_measureReal (measure_ne_top (Q₂ : Measure X) Z),
    tendsto_nhds_unique h1 h2]

/-- Two Baire probability measures on a measurable space whose $\sigma$-algebra coincides with
`TauCeti.baire X` are equal if their integrals against every $f \in C(X, \mathbb{R})$ agree. -/
theorem eq_of_forall_integral_baire_eq {X : Type*} [TopologicalSpace X]
    {m : MeasurableSpace X} (hm : TauCeti.baire X = m) (μ₁ μ₂ : @Measure X m)
    [h1 : @IsProbabilityMeasure X m μ₁] [h2 : @IsProbabilityMeasure X m μ₂]
    (h : ∀ φ : C(X, ℝ),
      @MeasureTheory.integral X ℝ _ _ m μ₁ φ = @MeasureTheory.integral X ℝ _ _ m μ₂ φ) :
    μ₁ = μ₂ := by
  cases hm; let : MeasurableSpace X := TauCeti.baire X
  let Q₁ : ProbabilityMeasure X := ⟨μ₁, h1⟩; let Q₂ : ProbabilityMeasure X := ⟨μ₂, h2⟩
  exact congrArg ProbabilityMeasure.toMeasure
    (injective_integral_baireProbabilityMeasure X (funext h :
      (fun f : C(X, ℝ) ↦ ∫ x, f x ∂(Q₁ : Measure X)) =
      (fun f : C(X, ℝ) ↦ ∫ x, f x ∂(Q₂ : Measure X))))

/-- For any topological space $S$, `PaperLib.ProbabilityTheory.baireWeakTopology S` is
Hausdorff. -/
theorem t2Space_baireWeakTopology (S : Type*) [TopologicalSpace S] :
    @T2Space (@ProbabilityMeasure S (TauCeti.baire S)) (baireWeakTopology S) := by
  let : TopologicalSpace (@ProbabilityMeasure S (TauCeti.baire S)) := baireWeakTopology S
  have hind : Topology.IsInducing
      (fun Q : @ProbabilityMeasure S (TauCeti.baire S) ↦
        fun f : C(S, ℝ) ↦ @MeasureTheory.integral S ℝ _ _ (TauCeti.baire S) Q.1 f) :=
    ⟨baireWeakTopology_def S⟩
  exact (Topology.IsEmbedding.mk hind (injective_integral_baireProbabilityMeasure S)).t2Space

end BaireWeakTopology

/-! ### Riesz–Baire representation and Banach–Alaoglu compactness -/

section BaireWeakCompact

private theorem integrable_continuousMap_of_baire {X : Type*} [TopologicalSpace X]
    [CompactSpace X] [MeasurableSpace X] (hm : TauCeti.baire X = ‹_›) (μ : Measure X)
    [IsFiniteMeasure μ] (f : C(X, ℝ)) : Integrable f μ := by
  subst hm
  exact Integrable.of_bound f.measurable_baire.aestronglyMeasurable ‖f‖
    (Eventually.of_forall fun x ↦ ContinuousMap.norm_coe_le_norm f x)

private theorem abs_integral_continuousMap_le_norm {X : Type*} [TopologicalSpace X]
    [CompactSpace X] [MeasurableSpace X] (hm : TauCeti.baire X = ‹_›) (μ : Measure X)
    [IsProbabilityMeasure μ] (f : C(X, ℝ)) : |∫ x, f x ∂μ| ≤ ‖f‖ := by
  have hint : Integrable f μ := integrable_continuousMap_of_baire hm μ f
  calc |∫ x, f x ∂μ| ≤ ∫ x, |f x| ∂μ := abs_integral_le_integral_abs
    _ ≤ ∫ _ : X, ‖f‖ ∂μ := integral_mono hint.abs (integrable_const ‖f‖) fun x ↦ by
        simpa [Real.norm_eq_abs] using ContinuousMap.norm_coe_le_norm f x
    _ = ‖f‖ := by simp

/-- Riesz–Markov–Kakutani representation for Baire probability measures: every normalized positive
linear functional on $C(X, \mathbb{R})$ over a compact Hausdorff space $X$ is represented by a
Baire probability measure on $X$. -/
theorem exists_baireProbabilityMeasure_of_positiveLinearFunctional
    {X : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    (L : C(X, ℝ) →ₗ[ℝ] ℝ) (hL1 : L 1 = 1) (hLpos : ∀ f : C(X, ℝ), 0 ≤ f → 0 ≤ L f) :
    ∃ Q : @ProbabilityMeasure X (TauCeti.baire X),
      ∀ f : C(X, ℝ),
        (let : MeasurableSpace X := TauCeti.baire X
          ∫ x, f x ∂(Q : Measure X)) = L f := by
  have hborel : ∃ ν : @Measure X (borel X), @IsProbabilityMeasure X (borel X) ν ∧
      ∀ f : C(X, ℝ), @MeasureTheory.integral X ℝ _ _ (borel X) ν f = L f := by
    let : MeasurableSpace X := borel X; have : BorelSpace X := ⟨rfl⟩
    obtain ⟨ν, hνprob, _, hνint⟩ :=
      LinearMap.exists_isProbabilityMeasure_integral_eq_div L (hL1 ▸ zero_lt_one) hLpos
    exact ⟨ν, hνprob, fun f ↦ by rw [hνint f, hL1, div_one]⟩
  obtain ⟨ν, hνprob, hνint⟩ := hborel
  let : MeasurableSpace X := TauCeti.baire X; let Q₀ : Measure X := ν.trim TauCeti.baire_le_borel
  have hQ₀prob : IsProbabilityMeasure Q₀ := ⟨by
    rw [trim_measurableSet_eq TauCeti.baire_le_borel MeasurableSet.univ]
    exact @IsProbabilityMeasure.measure_univ X (borel X) ν hνprob⟩
  refine ⟨⟨Q₀, hQ₀prob⟩, fun f ↦ ?_⟩
  rw [ProbabilityMeasure.coe_mk, ← integral_trim TauCeti.baire_le_borel
    f.measurable_baire.stronglyMeasurable, hνint f]

private def positiveUnitDual (X : Type*) [TopologicalSpace X] : Set (WeakDual ℝ C(X, ℝ)) :=
  {Λ : WeakDual ℝ C(X, ℝ) | Λ 1 = 1 ∧ ∀ f : C(X, ℝ), 0 ≤ f → 0 ≤ Λ f}

private theorem opNorm_le_one_of_mem_positiveUnitDual {X : Type*} [TopologicalSpace X]
    [CompactSpace X] {Λ : WeakDual ℝ C(X, ℝ)} (hΛ : Λ ∈ positiveUnitDual X) (f : C(X, ℝ)) :
    |Λ f| ≤ ‖f‖ := by
  rcases hΛ with ⟨h1, hpos⟩
  have hconst_eq : ContinuousMap.const X ‖f‖ = ‖f‖ • (1 : C(X, ℝ)) := by ext x; simp
  have hupper : Λ f ≤ ‖f‖ := by
    have hΛf := hpos (ContinuousMap.const X ‖f‖ - f) fun x ↦ sub_nonneg.mpr (by
      simpa [Real.norm_eq_abs] using
        le_trans (le_abs_self _) (ContinuousMap.norm_coe_le_norm f x))
    rw [map_sub, hconst_eq, map_smul, h1, smul_eq_mul, mul_one] at hΛf; linarith
  have hlower : -‖f‖ ≤ Λ f := by
    have hΛf := hpos (f + ContinuousMap.const X ‖f‖) fun x ↦ by
      have hx : -‖f‖ ≤ f x :=
        (neg_le_neg (ContinuousMap.norm_coe_le_norm f x)).trans (neg_abs_le (f x))
      change 0 ≤ f x + ‖f‖; linarith
    rw [map_add, hconst_eq, map_smul, h1, smul_eq_mul, mul_one] at hΛf; linarith
  exact abs_le.mpr ⟨hlower, hupper⟩

private theorem isCompact_positiveUnitDual (X : Type*) [TopologicalSpace X] [CompactSpace X] :
    IsCompact (positiveUnitDual X) := by
  have hclosed : IsClosed (positiveUnitDual X) := by
    have heq : positiveUnitDual X = {Λ : WeakDual ℝ C(X, ℝ) | Λ 1 = 1} ∩
        ⋂ (f : C(X, ℝ)) (_ : 0 ≤ f), {Λ : WeakDual ℝ C(X, ℝ) | 0 ≤ Λ f} := by
      ext Λ; simp [positiveUnitDual]
    rw [heq]
    exact IsClosed.inter (isClosed_singleton.preimage (WeakDual.eval_continuous 1))
      (isClosed_iInter fun f ↦ isClosed_iInter fun _ ↦
        isClosed_Ici.preimage (WeakDual.eval_continuous f))
  have hsub : positiveUnitDual X ⊆
      WeakDual.toStrongDual ⁻¹' Metric.closedBall (0 : StrongDual ℝ C(X, ℝ)) 1 := by
    intro Λ hΛ; rw [mem_preimage]
    refine (mem_closedBall_zero_iff (a := WeakDual.toStrongDual Λ)).mpr ?_
    refine ContinuousLinearMap.opNorm_le_bound (WeakDual.toStrongDual Λ) zero_le_one fun f ↦ ?_
    rw [one_mul, WeakDual.toStrongDual_apply, Real.norm_eq_abs]
    exact opNorm_le_one_of_mem_positiveUnitDual hΛ f
  exact (WeakDual.isCompact_closedBall (0 : StrongDual ℝ C(X, ℝ)) 1).of_isClosed_subset
    hclosed hsub

private def baireToWeakDual (X : Type*) [TopologicalSpace X] [CompactSpace X]
    (Q : @ProbabilityMeasure X (TauCeti.baire X)) : WeakDual ℝ C(X, ℝ) :=
  StrongDual.toWeakDual
    (LinearMap.mkContinuous
      { toFun := fun f ↦ @MeasureTheory.integral X ℝ _ _ (TauCeti.baire X) Q.1 f
        map_add' := fun f g ↦ by
          let : MeasurableSpace X := TauCeti.baire X
          exact integral_add (integrable_continuousMap_of_baire rfl (Q : Measure X) f)
            (integrable_continuousMap_of_baire rfl (Q : Measure X) g)
        map_smul' := fun c f ↦ by
          let : MeasurableSpace X := TauCeti.baire X
          simp only [ContinuousMap.coe_smul, smul_eq_mul, RingHom.id_apply]
          exact integral_const_mul c f }
      1 fun f ↦ by
        let : MeasurableSpace X := TauCeti.baire X; rw [one_mul, Real.norm_eq_abs]
        exact abs_integral_continuousMap_le_norm rfl (Q : Measure X) f)

@[simp]
private lemma baireToWeakDual_apply {X : Type*} [TopologicalSpace X] [CompactSpace X]
    (Q : @ProbabilityMeasure X (TauCeti.baire X)) (f : C(X, ℝ)) :
    baireToWeakDual X Q f = @MeasureTheory.integral X ℝ _ _ (TauCeti.baire X) Q.1 f := rfl

/-- For any compact Hausdorff space $S$, `@ProbabilityMeasure S (TauCeti.baire S)` equipped with
`PaperLib.ProbabilityTheory.baireWeakTopology S` is compact. -/
theorem compactSpace_baireWeakTopology (S : Type*) [TopologicalSpace S]
    [CompactSpace S] [T2Space S] :
    @CompactSpace (@ProbabilityMeasure S (TauCeti.baire S)) (baireWeakTopology S) := by
  let : TopologicalSpace (@ProbabilityMeasure S (TauCeti.baire S)) := baireWeakTopology S
  rw [← isCompact_univ_iff]
  have himg : Set.range (baireToWeakDual S) = positiveUnitDual S := by
    ext Λ; refine ⟨?_, fun ⟨h1, hpos⟩ ↦ ?_⟩
    · rintro ⟨Q, rfl⟩; let : MeasurableSpace S := TauCeti.baire S
      refine ⟨?_, fun f hf ↦ integral_nonneg hf⟩
      change ∫ x : S, (1 : C(S, ℝ)) x ∂(Q : Measure S) = 1; simp
    · obtain ⟨Q, hQ⟩ := exists_baireProbabilityMeasure_of_positiveLinearFunctional
        Λ.toLinearMap h1 hpos
      exact ⟨Q, DFunLike.ext _ _ hQ⟩
  have hind : Topology.IsInducing (baireToWeakDual S) :=
    ⟨by
      let : MeasurableSpace S := TauCeti.baire S
      change TopologicalSpace.induced
          (fun Q : ProbabilityMeasure S ↦ fun f : C(S, ℝ) ↦ ∫ x, f x ∂(Q : Measure S))
          Pi.topologicalSpace =
        TopologicalSpace.induced (baireToWeakDual S)
          (TopologicalSpace.induced (fun (Λ : WeakDual ℝ C(S, ℝ)) (f : C(S, ℝ)) ↦ Λ f)
            Pi.topologicalSpace)
      rw [induced_compose]; rfl⟩
  have hemb : Topology.IsEmbedding (baireToWeakDual S) :=
    Topology.IsEmbedding.mk hind fun Q₁ Q₂ hQ ↦
      injective_integral_baireProbabilityMeasure S (funext fun f ↦ DFunLike.congr_fun hQ f)
  rw [hemb.isCompact_iff, image_univ, himg]; exact isCompact_positiveUnitDual S

end BaireWeakCompact

/-! ### Product Baire $\sigma$-algebra, Giry identification, and i.i.d. continuity -/

section BaireProductAndGiry

private theorem measurable_of_uniform_approx {X : Type*} [TopologicalSpace X]
    [CompactSpace X] {m : MeasurableSpace X}
    (A : Subalgebra ℝ C(X, ℝ)) (hAm : ∀ g : A, Measurable[m] (g : C(X, ℝ)))
    (hsep : A.SeparatesPoints) (F : C(X, ℝ)) : Measurable[m] F := by
  have happrox : ∀ n : ℕ, ∃ g : A, ‖(g : C(X, ℝ)) - F‖ < 1 / ((n : ℝ) + 1) :=
    fun n ↦ ContinuousMap.exists_mem_subalgebra_near_continuousMap_of_separatesPoints
      A hsep F (1 / ((n : ℝ) + 1)) (by positivity)
  choose g hg using happrox; let : MeasurableSpace X := m
  refine measurable_of_tendsto_metrizable (fun n ↦ hAm (g n)) ?_
  rw [tendsto_pi_nhds]; intro z; rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε; refine ⟨N, fun n hn ↦ ?_⟩; rw [Real.dist_eq]
  have h1 : |(g n : C(X, ℝ)) z - F z| ≤ ‖(g n : C(X, ℝ)) - F‖ :=
    ContinuousMap.norm_coe_le_norm ((g n : C(X, ℝ)) - F) z
  have h2 : (1 : ℝ) / ((n : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) :=
    one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hn 1)
  linarith [hg n]

/-- For any index type $\iota$ and any compact Hausdorff space $S$, the Baire $\sigma$-algebra on
the product $\iota \to S$ coincides with the product of the Baire $\sigma$-algebras on $S$. -/
theorem baire_pi_eq_pi_baire_of_type (ι S : Type*) [TopologicalSpace S]
    [CompactSpace S] [T2Space S] :
    @TauCeti.baire (ι → S) Pi.topologicalSpace =
      @MeasurableSpace.pi ι (fun _ ↦ S) (fun _ ↦ TauCeti.baire S) := by
  let mPi : MeasurableSpace (ι → S) :=
    @MeasurableSpace.pi ι (fun _ ↦ S) (fun _ ↦ TauCeti.baire S)
  refine le_antisymm ?_ ?_
  · rw [TauCeti.baire_le_iff]; intro f
    let A : Subalgebra ℝ C(ι → S, ℝ) :=
      { carrier := {g : C(ι → S, ℝ) | Measurable[mPi] g}
        mul_mem' := fun hg₁ hg₂ ↦ hg₁.mul hg₂, one_mem' := measurable_const
        add_mem' := fun hg₁ hg₂ ↦ hg₁.add hg₂, zero_mem' := measurable_const
        algebraMap_mem' := fun r ↦ measurable_const }
    have hsep : A.SeparatesPoints := by
      intro x y hxy; obtain ⟨i, hi⟩ := Function.ne_iff.mp hxy
      obtain ⟨h, hhx, hhy, _⟩ := exists_continuous_zero_one_of_isClosed
        (isClosed_singleton : IsClosed ({x i} : Set S))
        (isClosed_singleton : IsClosed ({y i} : Set S)) (disjoint_singleton.mpr hi)
      refine ⟨fun z ↦ h (z i),
        ⟨⟨fun z ↦ h (z i), h.continuous.comp (continuous_apply i)⟩, ?_, rfl⟩, ?_⟩
      · exact h.measurable_baire.comp
          (@measurable_pi_apply ι (fun _ ↦ S) (fun _ ↦ TauCeti.baire S) i)
      · simp [hhx (mem_singleton (x i)), hhy (mem_singleton (y i))]
    exact measurable_of_uniform_approx A (fun g ↦ g.2) hsep f
  · exact iSup_le fun i ↦ (@Continuous.measurable_baire (ι → S) S Pi.topologicalSpace _
      (fun x ↦ x i) (continuous_apply i)).comap_le

/-- For any compact Hausdorff space $S$, the Baire $\sigma$-algebra on $\mathbb{N} \to S$
coincides with the countable product of the Baire $\sigma$-algebra on $S$. -/
theorem baire_pi_eq_pi_baire (S : Type*) [TopologicalSpace S] [CompactSpace S] [T2Space S] :
    @TauCeti.baire (ℕ → S) Pi.topologicalSpace =
      @MeasurableSpace.pi ℕ (fun _ ↦ S) (fun _ ↦ TauCeti.baire S) :=
  baire_pi_eq_pi_baire_of_type ℕ S

private theorem measurable_integral_giry {S : Type*} [TopologicalSpace S] [CompactSpace S]
    (f : C(S, ℝ)) :
    @Measurable (@ProbabilityMeasure S (TauCeti.baire S)) ℝ
      (@ProbabilityMeasure.instMeasurableSpace S (TauCeti.baire S)) _
      (fun Q ↦ @MeasureTheory.integral S ℝ _ _ (TauCeti.baire S) Q.1 f) := by
  let : MeasurableSpace S := TauCeti.baire S
  let s : ℕ → SimpleFunc S ℝ := f.measurable_baire.stronglyMeasurable.approxBounded ‖f‖
  have hs_meas : ∀ n : ℕ,
      Measurable fun Q : ProbabilityMeasure S ↦ ∫ x, s n x ∂(Q : Measure S) := by
    intro n
    have hsum : ∀ Q : ProbabilityMeasure S, ∫ x, s n x ∂(Q : Measure S) =
        ∑ y ∈ (s n).range, ((Q : Measure S) (s n ⁻¹' {y})).toReal * y := fun Q ↦ by
      rw [SimpleFunc.integral_eq_sum _ (SimpleFunc.integrable_of_isFiniteMeasure (s n))]
      exact Finset.sum_congr rfl fun y _ ↦ by rw [measureReal_def, smul_eq_mul]
    simp_rw [hsum]
    exact Finset.measurable_sum (s n).range fun y _ ↦
      ((ENNReal.measurable_toReal.comp ((Measure.measurable_coe
        ((s n).measurableSet_fiber y)).comp measurable_subtype_coe)).mul_const y)
  refine measurable_of_tendsto_metrizable hs_meas ?_; rw [tendsto_pi_nhds]; intro Q
  exact tendsto_integral_of_dominated_convergence (fun _ ↦ ‖f‖)
    (fun n ↦ (s n).aestronglyMeasurable) (integrable_const ‖f‖)
    (fun n ↦ Eventually.of_forall fun x ↦
      StronglyMeasurable.norm_approxBounded_le f.measurable_baire.stronglyMeasurable
        (norm_nonneg f) n x)
    (Eventually.of_forall fun x ↦
      StronglyMeasurable.tendsto_approxBounded_of_norm_le f.measurable_baire.stronglyMeasurable
        (ContinuousMap.norm_coe_le_norm f x))

/-- For any compact Hausdorff space $S$, `PaperLib.ProbabilityTheory.baireWeakMeasurableSpace S`
coincides with the Giry $\sigma$-algebra
`@ProbabilityMeasure.instMeasurableSpace S (TauCeti.baire S)`. -/
theorem baire_baireWeakTopology_eq_giry (S : Type*) [TopologicalSpace S]
    [CompactSpace S] [T2Space S] :
    baireWeakMeasurableSpace S = @ProbabilityMeasure.instMeasurableSpace S (TauCeti.baire S) := by
  let : MeasurableSpace S := TauCeti.baire S
  let : TopologicalSpace (ProbabilityMeasure S) := baireWeakTopology S
  have : T2Space (ProbabilityMeasure S) := t2Space_baireWeakTopology S
  have : CompactSpace (ProbabilityMeasure S) := compactSpace_baireWeakTopology S
  let mWeak : MeasurableSpace (ProbabilityMeasure S) := baireWeakMeasurableSpace S
  let mGiry : MeasurableSpace (ProbabilityMeasure S) := ProbabilityMeasure.instMeasurableSpace
  refine le_antisymm ?_ ?_
  · rw [baireWeakMeasurableSpace_def, TauCeti.baire_le_iff]; intro F
    let A : Subalgebra ℝ C(ProbabilityMeasure S, ℝ) :=
      { carrier := {G : C(ProbabilityMeasure S, ℝ) | Measurable[mGiry] G}
        mul_mem' := fun hG₁ hG₂ ↦ hG₁.mul hG₂, one_mem' := measurable_const
        add_mem' := fun hG₁ hG₂ ↦ hG₁.add hG₂, zero_mem' := measurable_const
        algebraMap_mem' := fun r ↦ measurable_const }
    have hsep : A.SeparatesPoints := by
      intro Q₁ Q₂ hQ
      obtain ⟨f, hf⟩ :=
        Function.ne_iff.mp ((injective_integral_baireProbabilityMeasure S).ne hQ)
      refine ⟨fun Q ↦ ∫ x, f x ∂(Q : Measure S),
        ⟨⟨fun Q ↦ ∫ x, f x ∂(Q : Measure S), continuous_integral_baireWeakTopology f⟩,
          measurable_integral_giry f, rfl⟩, hf⟩
    exact measurable_of_uniform_approx A (fun G ↦ G.2) hsep F
  · change mGiry ≤ mWeak
    rw [← @MeasurableSpace.comap_id (ProbabilityMeasure S) mGiry, ← measurable_iff_comap_le]
    let : MeasurableSpace (ProbabilityMeasure S) := mWeak; refine Measurable.subtype_mk ?_
    refine @Measurable.measure_of_isPiSystem_of_isProbabilityMeasure (ProbabilityMeasure S) S
      mWeak (TauCeti.baire S) (fun Q : ProbabilityMeasure S ↦ (Q : Measure S))
      (fun Q ↦ Q.2) (TopologicalSpace.zeroSets S)
      (MeasureTheory.generateFrom_zeroSets_eq_baire S).symm (isPiSystem_zeroSets S)
      fun Z hZ ↦ ?_
    obtain ⟨ψ, hlim⟩ := tendsto_integral_cutoff_measureReal hZ
    have hreal_meas :
        Measurable[mWeak] (fun Q : ProbabilityMeasure S ↦ (Q : Measure S).real Z) :=
      measurable_of_tendsto_metrizable
        (fun n ↦ continuous_measurable_baire_real (continuous_integral_baireWeakTopology (ψ n)))
        (tendsto_pi_nhds.mpr hlim)
    have heq_ofReal : (fun Q : ProbabilityMeasure S ↦ (Q : Measure S) Z) =
        fun Q : ProbabilityMeasure S ↦ ENNReal.ofReal ((Q : Measure S).real Z) := by
      ext Q; exact (MeasureTheory.ofReal_measureReal (measure_ne_top (Q : Measure S) Z)).symm
    rw [heq_ofReal]; exact ENNReal.measurable_ofReal.comp hreal_meas

private def cylProducts (ι S : Type*) [TopologicalSpace S] : Set C(ι → S, ℝ) :=
  {F : C(ι → S, ℝ) | ∃ (s : Finset ι) (f : ι → C(S, ℝ)), ∀ x, F x = ∏ i ∈ s, f i (x i)}

private theorem one_mem_cylProducts (ι S : Type*) [TopologicalSpace S] :
    (1 : C(ι → S, ℝ)) ∈ cylProducts ι S := ⟨∅, fun _ ↦ 1, fun x ↦ by simp⟩

private theorem mul_mem_cylProducts {ι S : Type*} [TopologicalSpace S]
    {F₁ F₂ : C(ι → S, ℝ)} (h₁ : F₁ ∈ cylProducts ι S) (h₂ : F₂ ∈ cylProducts ι S) :
    F₁ * F₂ ∈ cylProducts ι S := by
  classical
  obtain ⟨s₁, f₁, hf₁⟩ := h₁; obtain ⟨s₂, f₂, hf₂⟩ := h₂
  let g₁ : ι → C(S, ℝ) := fun i ↦ if i ∈ s₁ then f₁ i else 1
  let g₂ : ι → C(S, ℝ) := fun i ↦ if i ∈ s₂ then f₂ i else 1
  refine ⟨s₁ ∪ s₂, fun i ↦ g₁ i * g₂ i, fun x ↦ ?_⟩
  have hp1 : ∏ i ∈ s₁ ∪ s₂, g₁ i (x i) = ∏ i ∈ s₁, f₁ i (x i) := by
    rw [← Finset.prod_subset Finset.subset_union_left (fun i _ hi ↦ by simp [g₁, hi])]
    exact Finset.prod_congr rfl fun i hi ↦ by simp [g₁, hi]
  have hp2 : ∏ i ∈ s₁ ∪ s₂, g₂ i (x i) = ∏ i ∈ s₂, f₂ i (x i) := by
    rw [← Finset.prod_subset Finset.subset_union_right (fun i _ hi ↦ by simp [g₂, hi])]
    exact Finset.prod_congr rfl fun i hi ↦ by simp [g₂, hi]
  simp only [ContinuousMap.mul_apply, hf₁ x, hf₂ x, ← hp1, ← hp2, Finset.prod_mul_distrib]

private def cylSubalgebra (ι S : Type*) [TopologicalSpace S] : Subalgebra ℝ C(ι → S, ℝ) where
  carrier := (Submodule.span ℝ (cylProducts ι S) : Set C(ι → S, ℝ))
  mul_mem' {F₁ F₂} h₁ h₂ := by
    induction h₁ using Submodule.span_induction with
    | mem u hu =>
      induction h₂ using Submodule.span_induction with
      | mem v hv => exact Submodule.subset_span (mul_mem_cylProducts hu hv)
      | zero => simp
      | add v₁ v₂ _ _ ih₁ ih₂ => rw [mul_add]; exact Submodule.add_mem _ ih₁ ih₂
      | smul r v _ ih => rw [mul_smul_comm]; exact Submodule.smul_mem _ r ih
    | zero => simp
    | add u₁ u₂ _ _ ih₁ ih₂ => rw [add_mul]; exact Submodule.add_mem _ ih₁ ih₂
    | smul r u _ ih => rw [smul_mul_assoc]; exact Submodule.smul_mem _ r ih
  one_mem' := Submodule.subset_span (one_mem_cylProducts ι S)
  add_mem' h₁ h₂ := Submodule.add_mem _ h₁ h₂
  zero_mem' := Submodule.zero_mem _
  algebraMap_mem' r := by
    rw [Algebra.algebraMap_eq_smul_one]
    exact Submodule.smul_mem _ r (Submodule.subset_span (one_mem_cylProducts ι S))

private theorem separatesPoints_cylSubalgebra (ι S : Type*) [TopologicalSpace S]
    [CompactSpace S] [T2Space S] : (cylSubalgebra ι S).SeparatesPoints := by
  intro x y hxy; obtain ⟨i, hi⟩ := Function.ne_iff.mp hxy
  obtain ⟨g, hg1, hg2, _⟩ := exists_continuous_zero_one_of_isClosed
    (isClosed_singleton : IsClosed ({x i} : Set S))
    (isClosed_singleton : IsClosed ({y i} : Set S)) (disjoint_singleton.mpr hi)
  refine ⟨fun z ↦ g (z i), ⟨⟨fun z ↦ g (z i), by fun_prop⟩,
    Submodule.subset_span ⟨{i}, fun _ ↦ g, fun z ↦ by simp⟩, rfl⟩, ?_⟩
  simp [hg1 (mem_singleton (x i)), hg2 (mem_singleton (y i))]

private theorem integral_infinitePi_cylProduct {ι S : Type*} [TopologicalSpace S]
    (Q : @ProbabilityMeasure S (TauCeti.baire S)) (s : Finset ι) (f : ι → C(S, ℝ)) :
    (let : MeasurableSpace S := TauCeti.baire S
      ∫ x : ι → S, (∏ i ∈ s, f i (x i)) ∂(Measure.infinitePi fun _ : ι ↦ (Q : Measure S))) =
      ∏ i ∈ s, @MeasureTheory.integral S ℝ _ _ (TauCeti.baire S) Q.1 (f i) := by
  let : MeasurableSpace S := TauCeti.baire S
  have hmap : (Measure.infinitePi fun _ : ι ↦ (Q : Measure S)).map s.restrict =
      Measure.pi fun _ : s ↦ (Q : Measure S) :=
    Measure.infinitePi_map_restrict (fun _ : ι ↦ (Q : Measure S))
  have hmeas_g : Measurable (fun z : s → S ↦ ∏ i : s, f i.1 (z i)) :=
    Finset.measurable_prod Finset.univ fun i _ ↦
      (f i.1).measurable_baire.comp (measurable_pi_apply i)
  rw [show (fun x : ι → S ↦ ∏ i ∈ s, f i (x i)) =
      (fun z : s → S ↦ ∏ i : s, f i.1 (z i)) ∘ s.restrict by
    ext x; exact (Finset.prod_coe_sort s (fun i ↦ f i (x i))).symm]
  refine (integral_map (μ := Measure.infinitePi fun _ : ι ↦ (Q : Measure S))
    s.measurable_restrict.aemeasurable hmeas_g.aestronglyMeasurable).symm.trans ?_
  rw [hmap, integral_fintype_prod_eq_prod (fun (i : s) y ↦ f i.1 y),
    Finset.prod_coe_sort s (fun i ↦ ∫ y, f i y ∂(Q : Measure S))]; rfl

private theorem continuous_finset_prod_aux {X ι : Type*} [TopologicalSpace X]
    (s : Finset ι) (g : ι → X → ℝ) (hg : ∀ i ∈ s, Continuous (g i)) :
    Continuous (fun x ↦ ∏ i ∈ s, g i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [continuous_const]
  | insert a s ha ih =>
    simp_rw [Finset.prod_insert ha]
    exact (hg a (Finset.mem_insert_self a s)).mul
      (ih fun i hi ↦ hg i (Finset.mem_insert_of_mem hi))

/-- For any index type $\iota$, compact Hausdorff space $S$, and continuous observable
$F \in C(\iota \to S, \mathbb{R})$, integrating $F$ against the i.i.d. infinite product measure
$Q^{\otimes \iota}$ varies continuously in $Q$ with respect to
`PaperLib.ProbabilityTheory.baireWeakTopology S`. -/
theorem continuous_integral_infinitePi_baire {ι S : Type*} [TopologicalSpace S]
    [CompactSpace S] [T2Space S] (F : C(ι → S, ℝ)) :
    @Continuous (@ProbabilityMeasure S (TauCeti.baire S)) ℝ (baireWeakTopology S) _
      (fun Q ↦
        let : MeasurableSpace S := TauCeti.baire S
        ∫ x : ι → S, F x ∂(Measure.infinitePi fun _ : ι ↦ (Q : Measure S))) := by
  let : MeasurableSpace S := TauCeti.baire S
  let : TopologicalSpace (ProbabilityMeasure S) := baireWeakTopology S
  have hmPi : @TauCeti.baire (ι → S) Pi.topologicalSpace = MeasurableSpace.pi :=
    baire_pi_eq_pi_baire_of_type ι S
  let μQ : ProbabilityMeasure S → Measure (ι → S) :=
    fun Q ↦ Measure.infinitePi fun _ : ι ↦ (Q : Measure S)
  have hcont_sub : ∀ G : cylSubalgebra ι S,
      Continuous (fun Q : ProbabilityMeasure S ↦ ∫ x, (G : C(ι → S, ℝ)) x ∂(μQ Q)) := by
    rintro ⟨G, hG⟩
    induction hG using Submodule.span_induction with
    | mem H hH =>
      obtain ⟨s, f, hf⟩ := hH
      have heq : (fun Q : ProbabilityMeasure S ↦ ∫ x, H x ∂(μQ Q)) =
          fun Q : ProbabilityMeasure S ↦ ∏ i ∈ s, ∫ y, f i y ∂(Q : Measure S) := by
        ext Q; simp_rw [hf]; exact integral_infinitePi_cylProduct Q s f
      rw [heq]
      exact continuous_finset_prod_aux s _
        fun i _ ↦ continuous_integral_baireWeakTopology (f i)
    | zero => simpa using continuous_const
    | add H₁ H₂ _ _ ih₁ ih₂ =>
      have heq : (fun Q : ProbabilityMeasure S ↦ ∫ x, (H₁ + H₂) x ∂(μQ Q)) =
          fun Q : ProbabilityMeasure S ↦ (∫ x, H₁ x ∂(μQ Q)) + (∫ x, H₂ x ∂(μQ Q)) := by
        ext Q
        exact integral_add (integrable_continuousMap_of_baire hmPi (μQ Q) H₁)
          (integrable_continuousMap_of_baire hmPi (μQ Q) H₂)
      rw [heq]; exact ih₁.add ih₂
    | smul r H _ ih =>
      have heq : (fun Q : ProbabilityMeasure S ↦ ∫ x, (r • H) x ∂(μQ Q)) =
          fun Q : ProbabilityMeasure S ↦ r * ∫ x, H x ∂(μQ Q) := by
        ext Q; simp only [ContinuousMap.coe_smul, Pi.smul_apply, smul_eq_mul]
        exact integral_const_mul r H
      rw [heq]; exact continuous_const.mul ih
  rw [@continuous_iff_continuousAt (ProbabilityMeasure S) ℝ (baireWeakTopology S) _]; intro Q₀
  change Tendsto (fun Q : ProbabilityMeasure S ↦ ∫ x, F x ∂(μQ Q))
    (𝓝 Q₀) (𝓝 (∫ x, F x ∂(μQ Q₀)))
  rw [Metric.tendsto_nhds]; intro ε hε
  obtain ⟨G, hG⟩ := ContinuousMap.exists_mem_subalgebra_near_continuousMap_of_separatesPoints
    (cylSubalgebra ι S) (separatesPoints_cylSubalgebra ι S) F (ε / 3) (by positivity)
  have hnhds : ∀ᶠ Q in 𝓝 Q₀,
      dist (∫ x, (G : C(ι → S, ℝ)) x ∂(μQ Q))
        (∫ x, (G : C(ι → S, ℝ)) x ∂(μQ Q₀)) < ε / 3 :=
    (hcont_sub G).continuousAt (Metric.ball_mem_nhds _ (by positivity))
  filter_upwards [hnhds] with Q hQ
  have hdiff : ∀ Q' : ProbabilityMeasure S,
      |∫ x, F x ∂(μQ Q') - ∫ x, (G : C(ι → S, ℝ)) x ∂(μQ Q')| ≤
        ‖(G : C(ι → S, ℝ)) - F‖ := by
    intro Q'
    rw [abs_sub_comm, ← integral_sub (integrable_continuousMap_of_baire hmPi (μQ Q') G)
      (integrable_continuousMap_of_baire hmPi (μQ Q') F)]
    exact abs_integral_continuousMap_le_norm hmPi (μQ Q') ((G : C(ι → S, ℝ)) - F)
  rw [Real.dist_eq] at hQ ⊢
  have htri1 := abs_sub_le (∫ x, F x ∂(μQ Q)) (∫ x, (G : C(ι → S, ℝ)) x ∂(μQ Q))
    (∫ x, F x ∂(μQ Q₀))
  have htri2 := abs_sub_le (∫ x, (G : C(ι → S, ℝ)) x ∂(μQ Q))
    (∫ x, (G : C(ι → S, ℝ)) x ∂(μQ Q₀)) (∫ x, F x ∂(μQ Q₀))
  have d1 := hdiff Q; have d2 := hdiff Q₀; rw [abs_sub_comm] at d2; linarith

end BaireProductAndGiry

/-! ### Baire weak mixtures and finite-prefix evaluation -/

section BaireWeakMixture

/-- The finite-prefix i.i.d. mixture `baireWeakMixture μ k` on `(Fin k → S, (TauCeti.baire S)^⊗k)`
associated with a measure `μ` on
`(@ProbabilityMeasure S (TauCeti.baire S), baireWeakMeasurableSpace S)`. -/
def baireWeakMixture {S : Type*} [TopologicalSpace S]
    (μ : @Measure (@ProbabilityMeasure S (TauCeti.baire S)) (baireWeakMeasurableSpace S))
    (k : ℕ) :
    @Measure (Fin k → S) (@MeasurableSpace.pi (Fin k) (fun _ ↦ S) (fun _ ↦ TauCeti.baire S)) :=
  (@Measure.map _ _ (baireWeakMeasurableSpace S)
    (@ProbabilityMeasure.instMeasurableSpace S (TauCeti.baire S)) id μ).bind
    fun Q ↦ @Measure.pi (Fin k) (fun _ ↦ S) _ (fun _ ↦ TauCeti.baire S)
      (fun _ ↦ @ProbabilityMeasure.toMeasure S (TauCeti.baire S) Q)

/-- Definitional formula for `PaperLib.ProbabilityTheory.baireWeakMixture`. -/
lemma baireWeakMixture_def {S : Type*} [TopologicalSpace S]
    (μ : @Measure (@ProbabilityMeasure S (TauCeti.baire S)) (baireWeakMeasurableSpace S))
    (k : ℕ) :
    baireWeakMixture μ k =
      (@Measure.map _ _ (baireWeakMeasurableSpace S)
        (@ProbabilityMeasure.instMeasurableSpace S (TauCeti.baire S)) id μ).bind
        fun Q ↦ @Measure.pi (Fin k) (fun _ ↦ S) _ (fun _ ↦ TauCeti.baire S)
          (fun _ ↦ @ProbabilityMeasure.toMeasure S (TauCeti.baire S) Q) := by rfl

private theorem baireWeakMixture_eq_bind {S : Type*} [TopologicalSpace S]
    [CompactSpace S] [T2Space S]
    (μ : @Measure (@ProbabilityMeasure S (TauCeti.baire S)) (baireWeakMeasurableSpace S))
    (k : ℕ) :
    @Measure.bind (@ProbabilityMeasure S (TauCeti.baire S)) (Fin k → S)
      (baireWeakMeasurableSpace S)
      (@MeasurableSpace.pi (Fin k) (fun _ ↦ S) (fun _ ↦ TauCeti.baire S))
      μ (fun Q ↦ @Measure.pi (Fin k) (fun _ ↦ S) _ (fun _ ↦ TauCeti.baire S)
        (fun _ ↦ @ProbabilityMeasure.toMeasure S (TauCeti.baire S) Q)) =
    baireWeakMixture μ k := by
  let : MeasurableSpace S := TauCeti.baire S
  have hid : @Measurable (ProbabilityMeasure S) (ProbabilityMeasure S)
      (baireWeakMeasurableSpace S) ProbabilityMeasure.instMeasurableSpace id := by
    rw [baire_baireWeakTopology_eq_giry S]; exact measurable_id
  have hpi : @Measurable (ProbabilityMeasure S) (Measure (Fin k → S))
      ProbabilityMeasure.instMeasurableSpace _
      (fun Q ↦ Measure.pi fun _ : Fin k ↦ (Q : Measure S)) := by
    simpa only [ProbabilityMeasure.toMeasure_pi, id_eq] using
      TauCeti.MeasureTheory.measurable_probabilityMeasure_pi_const_toMeasure id measurable_id
  have hpi2 : @Measurable (ProbabilityMeasure S) (Measure (Fin k → S))
      (baireWeakMeasurableSpace S) _
      (fun Q ↦ Measure.pi fun _ : Fin k ↦ (Q : Measure S)) := by
    rw [baire_baireWeakTopology_eq_giry S]; exact hpi
  ext s hs
  rw [baireWeakMixture_def, @Measure.bind_apply _ _ ProbabilityMeasure.instMeasurableSpace _
      (@Measure.map _ _ (baireWeakMeasurableSpace S) ProbabilityMeasure.instMeasurableSpace id μ)
      _ s hs hpi.aemeasurable,
    @Measure.bind_apply _ _ (baireWeakMeasurableSpace S) _ μ _ s hs hpi2.aemeasurable]
  exact (@MeasureTheory.lintegral_map _ _ (baireWeakMeasurableSpace S)
    ProbabilityMeasure.instMeasurableSpace μ (fun Q : ProbabilityMeasure S ↦
      (Measure.pi fun _ : Fin k ↦ (Q : Measure S)) s) id
    (Measure.measurable_coe hs |>.comp hpi) hid).symm

/-- Evaluation of `PaperLib.ProbabilityTheory.baireWeakMixture μ k` on any product-Baire
measurable set $s \subseteq S^k$ as a lower integral over `μ`. -/
@[simp, grind =]
theorem baireWeakMixture_apply {S : Type*} [TopologicalSpace S] [CompactSpace S] [T2Space S]
    (μ : @Measure (@ProbabilityMeasure S (TauCeti.baire S)) (baireWeakMeasurableSpace S))
    (k : ℕ) {s : Set (Fin k → S)}
    (hs : MeasurableSet[@MeasurableSpace.pi (Fin k) (fun _ ↦ S) (fun _ ↦ TauCeti.baire S)] s) :
    baireWeakMixture μ k s =
      ∫⁻ Q, (@Measure.pi (Fin k) (fun _ ↦ S) _ (fun _ ↦ TauCeti.baire S)
        (fun _ ↦ @ProbabilityMeasure.toMeasure S (TauCeti.baire S) Q)) s ∂μ := by
  let : MeasurableSpace S := TauCeti.baire S
  have hpi : @Measurable (ProbabilityMeasure S) (Measure (Fin k → S))
      (baireWeakMeasurableSpace S) _
      (fun Q ↦ Measure.pi fun _ : Fin k ↦ (Q : Measure S)) := by
    rw [baire_baireWeakTopology_eq_giry S]
    simpa only [ProbabilityMeasure.toMeasure_pi, id_eq] using
      TauCeti.MeasureTheory.measurable_probabilityMeasure_pi_const_toMeasure id measurable_id
  rw [← baireWeakMixture_eq_bind μ k,
    @Measure.bind_apply _ _ (baireWeakMeasurableSpace S) _ μ _ s hs hpi.aemeasurable]

/-- Mixing against a probability measure produces a probability measure on `Fin k → S`. -/
theorem isProbabilityMeasure_baireWeakMixture {S : Type*} [TopologicalSpace S]
    [CompactSpace S] [T2Space S]
    (μ : @Measure (@ProbabilityMeasure S (TauCeti.baire S)) (baireWeakMeasurableSpace S))
    [hμ : @IsProbabilityMeasure _ (baireWeakMeasurableSpace S) μ] (k : ℕ) :
    @IsProbabilityMeasure (Fin k → S)
      (@MeasurableSpace.pi (Fin k) (fun _ ↦ S) (fun _ ↦ TauCeti.baire S))
      (baireWeakMixture μ k) := by
  let : MeasurableSpace S := TauCeti.baire S; refine IsProbabilityMeasure.mk ?_
  rw [baireWeakMixture_apply μ k MeasurableSet.univ]
  have huniv : ∀ Q : ProbabilityMeasure S,
      (Measure.pi fun _ : Fin k ↦ (Q : Measure S)) Set.univ = 1 := fun Q ↦ by simp
  simp_rw [huniv, lintegral_const]; rw [one_mul]
  exact @IsProbabilityMeasure.measure_univ _ (baireWeakMeasurableSpace S) μ hμ

/-- Mixing against a Dirac mass $\delta_Q$ recovers the $k$-fold product measure
$Q^{\otimes k}$. -/
@[simp, grind =]
theorem baireWeakMixture_dirac {S : Type*} [TopologicalSpace S] [CompactSpace S] [T2Space S]
    (Q : @ProbabilityMeasure S (TauCeti.baire S)) (k : ℕ) :
    baireWeakMixture (@Measure.dirac _ (baireWeakMeasurableSpace S) Q) k =
      @Measure.pi (Fin k) (fun _ ↦ S) _ (fun _ ↦ TauCeti.baire S)
        (fun _ ↦ @ProbabilityMeasure.toMeasure S (TauCeti.baire S) Q) := by
  let : MeasurableSpace S := TauCeti.baire S
  have hpi : @Measurable (ProbabilityMeasure S) (Measure (Fin k → S))
      (baireWeakMeasurableSpace S) _
      (fun Q' ↦ Measure.pi fun _ : Fin k ↦ (Q' : Measure S)) := by
    rw [baire_baireWeakTopology_eq_giry S]
    simpa only [ProbabilityMeasure.toMeasure_pi, id_eq] using
      TauCeti.MeasureTheory.measurable_probabilityMeasure_pi_const_toMeasure id measurable_id
  rw [← baireWeakMixture_eq_bind,
    @Measure.dirac_bind _ _ (baireWeakMeasurableSpace S) _ _ hpi Q]

private theorem continuous_pi_integral {S : Type*} [TopologicalSpace S] [CompactSpace S]
    [T2Space S] (k : ℕ) (ψ : C(Fin k → S, ℝ)) :
    @Continuous (@ProbabilityMeasure S (TauCeti.baire S)) ℝ (baireWeakTopology S) _
      (fun Q ↦
        let : MeasurableSpace S := TauCeti.baire S
        ∫ y : Fin k → S, ψ y ∂(Measure.pi fun _ : Fin k ↦ (Q : Measure S))) := by
  let : MeasurableSpace S := TauCeti.baire S
  have heq : (fun Q : ProbabilityMeasure S ↦
      ∫ y, ψ y ∂(Measure.pi fun _ : Fin k ↦ (Q : Measure S))) =
      fun Q : ProbabilityMeasure S ↦
        ∫ y, ψ y ∂(Measure.infinitePi fun _ : Fin k ↦ (Q : Measure S)) := by
    ext Q; rw [Measure.infinitePi_eq_pi]
  rw [heq]; exact continuous_integral_infinitePi_baire ψ

private theorem integrable_pi_integral {S : Type*} [TopologicalSpace S] [CompactSpace S]
    [T2Space S]
    (μ : @Measure (@ProbabilityMeasure S (TauCeti.baire S)) (baireWeakMeasurableSpace S))
    [IsFiniteMeasure μ] (k : ℕ) (ψ : C(Fin k → S, ℝ)) :
    Integrable[baireWeakMeasurableSpace S]
      (fun Q ↦
        let : MeasurableSpace S := TauCeti.baire S
        ∫ y : Fin k → S, ψ y ∂(Measure.pi fun _ : Fin k ↦ (Q : Measure S))) μ := by
  let : MeasurableSpace S := TauCeti.baire S
  let : TopologicalSpace (ProbabilityMeasure S) := baireWeakTopology S
  let : MeasurableSpace (ProbabilityMeasure S) := baireWeakMeasurableSpace S
  have hmFin : @TauCeti.baire (Fin k → S) Pi.topologicalSpace = MeasurableSpace.pi :=
    baire_pi_eq_pi_baire_of_type (Fin k) S
  have hm : Measurable (fun Q : ProbabilityMeasure S ↦
      ∫ y, ψ y ∂(Measure.pi fun _ : Fin k ↦ (Q : Measure S))) :=
    @continuous_measurable_baire_real (ProbabilityMeasure S) (baireWeakTopology S) _
      (continuous_pi_integral k ψ)
  exact Integrable.of_bound hm.aestronglyMeasurable ‖ψ‖
    (Eventually.of_forall fun Q ↦ abs_integral_continuousMap_le_norm hmFin _ ψ)

private theorem integral_baireWeakMixture_nonneg {S : Type*} [TopologicalSpace S]
    [CompactSpace S] [T2Space S]
    (μ : @Measure (@ProbabilityMeasure S (TauCeti.baire S)) (baireWeakMeasurableSpace S))
    [hμ : @IsProbabilityMeasure _ (baireWeakMeasurableSpace S) μ] (k : ℕ)
    (ψ : C(Fin k → S, ℝ)) (hψ : ∀ y, 0 ≤ ψ y) :
    (let : MeasurableSpace S := TauCeti.baire S
      ∫ y : Fin k → S, ψ y ∂(baireWeakMixture μ k)) =
      @MeasureTheory.integral (@ProbabilityMeasure S (TauCeti.baire S)) ℝ _ _
        (baireWeakMeasurableSpace S) μ
        (fun Q ↦
          let : MeasurableSpace S := TauCeti.baire S
          ∫ y : Fin k → S, ψ y ∂(Measure.pi fun _ : Fin k ↦ (Q : Measure S))) := by
  let : MeasurableSpace S := TauCeti.baire S
  have hmFin : @TauCeti.baire (Fin k → S) Pi.topologicalSpace = MeasurableSpace.pi :=
    baire_pi_eq_pi_baire_of_type (Fin k) S
  have hψm : Measurable ψ := hmFin ▸ ψ.measurable_baire
  have : IsProbabilityMeasure (baireWeakMixture μ k) := isProbabilityMeasure_baireWeakMixture μ k
  have hint_mix : Integrable ψ (baireWeakMixture μ k) :=
    integrable_continuousMap_of_baire hmFin (baireWeakMixture μ k) ψ
  have hint_outer := integrable_pi_integral μ k ψ
  have hpi : @Measurable (ProbabilityMeasure S) (Measure (Fin k → S))
      (baireWeakMeasurableSpace S) _
      (fun Q ↦ Measure.pi fun _ : Fin k ↦ (Q : Measure S)) := by
    rw [baire_baireWeakTopology_eq_giry S]
    simpa only [ProbabilityMeasure.toMeasure_pi, id_eq] using
      TauCeti.MeasureTheory.measurable_probabilityMeasure_pi_const_toMeasure id measurable_id
  have hinner : ∀ Q : ProbabilityMeasure S,
      (∫⁻ y, ENNReal.ofReal (ψ y) ∂(Measure.pi fun _ : Fin k ↦ (Q : Measure S))) =
        ENNReal.ofReal (∫ y, ψ y ∂(Measure.pi fun _ : Fin k ↦ (Q : Measure S))) := fun Q ↦
    (ofReal_integral_eq_lintegral_ofReal
      (integrable_continuousMap_of_baire hmFin _ ψ) (Eventually.of_forall hψ)).symm
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hψ) hint_mix.aestronglyMeasurable,
    ← baireWeakMixture_eq_bind μ k,
    @Measure.lintegral_bind _ _ (baireWeakMeasurableSpace S) _ μ _
      (fun y ↦ ENNReal.ofReal (ψ y)) hpi.aemeasurable
      (ENNReal.measurable_ofReal.comp hψm).aemeasurable]
  simp_rw [hinner]
  exact (@integral_eq_lintegral_of_nonneg_ae _ (baireWeakMeasurableSpace S) μ _
    (Eventually.of_forall fun Q ↦ integral_nonneg hψ) hint_outer.aestronglyMeasurable).symm

/-- Integrating any continuous function $\varphi \in C(\mathrm{Fin}\,k \to S, \mathbb{R})$
against `PaperLib.ProbabilityTheory.baireWeakMixture μ k` disintegrates as the outer integral over
$Q \sim \mu$ of the $k$-fold product integral against $Q^{\otimes k}$. -/
theorem integral_baireWeakMixture {S : Type*} [TopologicalSpace S]
    [CompactSpace S] [T2Space S]
    (μ : @Measure (@ProbabilityMeasure S (TauCeti.baire S)) (baireWeakMeasurableSpace S))
    [hμ : @IsProbabilityMeasure _ (baireWeakMeasurableSpace S) μ] (k : ℕ)
    (φ : C(Fin k → S, ℝ)) :
    (let : MeasurableSpace S := TauCeti.baire S
      ∫ y : Fin k → S, φ y ∂(baireWeakMixture μ k)) =
      @MeasureTheory.integral (@ProbabilityMeasure S (TauCeti.baire S)) ℝ _ _
        (baireWeakMeasurableSpace S) μ
        (fun Q ↦
          let : MeasurableSpace S := TauCeti.baire S
          ∫ y : Fin k → S, φ y ∂(Measure.pi fun _ : Fin k ↦ (Q : Measure S))) := by
  let : MeasurableSpace S := TauCeti.baire S
  have hmFin : @TauCeti.baire (Fin k → S) Pi.topologicalSpace = MeasurableSpace.pi :=
    baire_pi_eq_pi_baire_of_type (Fin k) S
  let φ_pos : C(Fin k → S, ℝ) := φ + ContinuousMap.const (Fin k → S) ‖φ‖
  let φ_const : C(Fin k → S, ℝ) := ContinuousMap.const (Fin k → S) ‖φ‖
  have hpos_nn : ∀ y, 0 ≤ φ_pos y := fun y ↦ by
    have h1 : -‖φ‖ ≤ -|φ y| := neg_le_neg (ContinuousMap.norm_coe_le_norm φ y)
    have h2 : -|φ y| ≤ φ y := neg_abs_le (φ y)
    simp only [φ_pos, ContinuousMap.add_apply, ContinuousMap.const_apply]; linarith
  have hlhs_sub : ∫ y, φ y ∂(baireWeakMixture μ k) =
      ∫ y, φ_pos y ∂(baireWeakMixture μ k) - ∫ y, φ_const y ∂(baireWeakMixture μ k) := by
    have : IsProbabilityMeasure (baireWeakMixture μ k) :=
      isProbabilityMeasure_baireWeakMixture μ k
    rw [← integral_sub (integrable_continuousMap_of_baire hmFin _ φ_pos)
      (integrable_continuousMap_of_baire hmFin _ φ_const)]
    congr 1; ext y; simp [φ_pos, φ_const]
  have heq_fn : (fun Q : ProbabilityMeasure S ↦
        ∫ y, φ y ∂(Measure.pi fun _ : Fin k ↦ (Q : Measure S))) =
      fun Q : ProbabilityMeasure S ↦
        (∫ y, φ_pos y ∂(Measure.pi fun _ : Fin k ↦ (Q : Measure S))) -
        (∫ y, φ_const y ∂(Measure.pi fun _ : Fin k ↦ (Q : Measure S))) := by
    ext Q
    rw [← integral_sub (integrable_continuousMap_of_baire hmFin _ φ_pos)
      (integrable_continuousMap_of_baire hmFin _ φ_const)]
    congr 1; ext y; simp [φ_pos, φ_const]
  rw [hlhs_sub, heq_fn,
    @integral_sub _ _ _ _ (baireWeakMeasurableSpace S) μ _ _
      (integrable_pi_integral μ k φ_pos) (integrable_pi_integral μ k φ_const),
    integral_baireWeakMixture_nonneg μ k φ_pos hpos_nn,
    integral_baireWeakMixture_nonneg μ k φ_const (fun _ ↦ norm_nonneg φ)]

end BaireWeakMixture

end PaperLib.ProbabilityTheory
