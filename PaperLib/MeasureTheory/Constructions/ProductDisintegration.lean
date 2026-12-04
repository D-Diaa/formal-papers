module

public import PaperLib.MeasureTheory.Constructions.MeasureDisintegration
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Topology.UniformSpace.UniformConvergence

import PaperLib.MeasureTheory.Constructions.OpenSection
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.FiniteMeasureProd
import Mathlib.Probability.Kernel.MeasurableIntegral
import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import Mathlib.Topology.ContinuousMap.StoneWeierstrass
import TauCeti.MeasureTheory.Function.AEEqOfIntegralContinuous

/-!
# Product Measures and Weak-* Limits of Product Disintegrations

This module develops the general theory of Borel product probability measures and weak-$*$ limits of
probability measures admitting fiberwise product disintegrations on compact metrizable Borel spaces:

1. **Continuous test-function characterization and weak-$*$ closure of product measures**: on a
   product $X \times Y$ of compact metrizable Borel spaces, a finite Borel measure $\mu$ equals the
   product $(\pi_X)_* \mu \otimes (\pi_Y)_* \mu$ of its marginals if and only if
   $\int_{X \times Y} f(x) g(y) \, d\mu(x, y) =
   \bigl(\int_{X \times Y} f(x) \, d\mu\bigr) \bigl(\int_{X \times Y} g(y) \, d\mu\bigr)$ for all
   $f \in C(X, \mathbb{R})$ and $g \in C(Y, \mathbb{R})$. Consequently, the subset of product
   probability measures is weak-$*$ closed in `MeasureTheory.ProbabilityMeasure` $(X \times Y)$.
2. **Measures with product disintegrations**: building on Rohlin–Williams fiberwise disintegration
   (`MeasureTheory.IsFiberwiseDisintegration` and `MeasureTheory.exists_isFiberwiseDisintegration`),
   a finite Borel measure $\mu$ on $X \times Y \times Z$ has $(\pi_X)_* \mu$-almost-everywhere
   product conditional measures on $Y \times Z$ (`MeasureTheory.HasProductDisintegration`) if and
   only if $\int f(x) g(y) h(z) \, d\mu =
   \int \bigl(\int_Y g \, d(\pi_Y)_* \mu_x\bigr) f(x) h(z) \, d\mu$ for all continuous test
   functions $f \in C(X, \mathbb{R})$, $g \in C(Y, \mathbb{R})$, and $h \in C(Z, \mathbb{R})$.
3. **Weak-$*$ limits of measures with product disintegrations**: although `HasProductDisintegration`
   is not unconditionally weak-$*$ closed, it passes to weak-$*$ limits in
   `MeasureTheory.ProbabilityMeasure` $(X \times Y \times Z)$ under either (i) uniformly convergent
   continuous extensions of the $Y$-marginal conditionals
   $x \mapsto \int_Y g \, d(\pi_Y)_* \mu_{k,x}$ or (ii) uniformly bounded base-marginal domination
   $(\pi_X)_* \mu_k \le C (\pi_X)_* \mu$ paired with $(\pi_X)_* \mu$-almost-everywhere convergence
   of the $Y$-marginal conditionals.
4. **Discrete and Cantor witnesses**: explicit positive and negative witnesses on
   $\mathrm{Bool} \times \mathrm{Bool}$, $\mathrm{Bool} \times \mathrm{Bool} \times \mathrm{Bool}$,
   and $(\mathbb{N} \to \mathrm{Bool}) \times \mathrm{Bool} \times \mathrm{Bool}$ demonstrating
   non-vacuity and failure of unconditional weak-$*$ closure for product disintegrations.

## Main declarations

- `MeasureTheory.measure_eq_map_fst_prod_map_snd_iff_forall_integral_map`,
  `MeasureTheory.measure_eq_map_fst_prod_map_snd_iff`,
  `MeasureTheory.measure_eq_map_fst_prod_map_snd_iff_exists_prod`: characterizations of Borel
  product measures on $X \times Y$ via continuous elementary tensors and factor probability
  measures.
- `MeasureTheory.isClosed_setOf_probabilityMeasure_eq_prod`,
  `MeasureTheory.eq_map_fst_prod_map_snd_of_tendsto_probabilityMeasure`,
  `MeasureTheory.exists_prod_of_tendsto_probabilityMeasure`: weak-$*$ closedness and sequential
  limit stability of Borel product probability measures.
- `MeasureTheory.HasProductDisintegration`,
  `MeasureTheory.IsFiberwiseDisintegration.apply_eq_dirac_prod_map_snd`,
  `MeasureTheory.IsFiberwiseDisintegration.hasProductDisintegration_iff`,
  `MeasureTheory.IsFiberwiseDisintegration.ae_map_snd_eq_prod_iff`,
  `MeasureTheory.IsFiberwiseDisintegration.hasProductDisintegration_iff_forall_integral`,
  `MeasureTheory.hasProductDisintegration_prod`: fiberwise product disintegrations on
  $X \times Y \times Z$ and their three-factor continuous integral characterization.
- `MeasureTheory.ae_map_snd_eq_prod_of_tendsto_of_tendstoUniformly`,
  `MeasureTheory.hasProductDisintegration_of_tendsto_of_tendstoUniformly`,
  `MeasureTheory.ae_map_snd_eq_prod_of_tendsto_of_map_fst_le_smul`,
  `MeasureTheory.ae_map_snd_eq_prod_of_tendsto_of_ae_forall_tendsto`,
  `MeasureTheory.hasProductDisintegration_of_tendsto_of_map_fst_le_smul`: weak-$*$ limit theorems
  for probability measures with product disintegrations under uniform continuous extensions or
  bounded base-marginal domination.
- `MeasureTheory.boolUniform`, `MeasureTheory.boolUniformProd`, `MeasureTheory.boolDiagMeasure`,
  `MeasureTheory.boolUniformCube`, `MeasureTheory.boolFiberDiagMeasure`,
  `MeasureTheory.cantorSplitMeasure`, `MeasureTheory.cantorLimitDiagMeasure`: concrete positive,
  negative, and hypothesis-sharpness witnesses.
-/

open Filter MeasureTheory ProbabilityTheory Set TopologicalSpace
open scoped ENNReal NNReal BoundedContinuousFunction Topology

namespace MeasureTheory

section Helpers

private lemma integrable_continuousMap_of_compact {K : Type*}
    [TopologicalSpace K] [CompactSpace K] [MeasurableSpace K] [OpensMeasurableSpace K]
    (φ : C(K, ℝ)) (ν : Measure K) [IsFiniteMeasure ν] :
    Integrable φ ν :=
  φ.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace φ)

private lemma continuous_integral_continuousMap_of_isFiniteMeasure {K : Type*}
    [TopologicalSpace K] [CompactSpace K] [MeasurableSpace K] [OpensMeasurableSpace K]
    (ν : Measure K) [IsFiniteMeasure ν] :
    Continuous (fun φ : C(K, ℝ) ↦ ∫ u, φ u ∂ν) := by
  let L : C(K, ℝ) →L[ℝ] ℝ := LinearMap.mkContinuous
    { toFun := fun φ ↦ ∫ u, φ u ∂ν
      map_add' := fun φ ψ ↦ integral_add (integrable_continuousMap_of_compact φ ν)
        (integrable_continuousMap_of_compact ψ ν)
      map_smul' := fun c φ ↦ by simp [integral_const_mul] }
    (ν.real Set.univ) fun φ ↦ by
      have h_le := norm_integral_le_of_norm_le_const (μ := ν)
        (Eventually.of_forall fun u ↦ φ.norm_coe_le_norm u)
      simpa [mul_comm] using h_le
  exact L.continuous

private abbrev tensorSet (X Y : Type*) [TopologicalSpace X] [TopologicalSpace Y] :
    Set C(X × Y, ℝ) :=
  {φ : C(X × Y, ℝ) | ∃ (f : C(X, ℝ)) (g : C(Y, ℝ)),
    φ = (f.comp .fst) * (g.comp .snd)}

private lemma mul_mem_span_tensorSet {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {u v : C(X × Y, ℝ)} (hu : u ∈ Submodule.span ℝ (tensorSet X Y))
    (hv : v ∈ Submodule.span ℝ (tensorSet X Y)) :
    u * v ∈ Submodule.span ℝ (tensorSet X Y) := by
  induction hu using Submodule.span_induction with
  | mem u hu =>
    rcases hu with ⟨f₁, g₁, rfl⟩
    induction hv using Submodule.span_induction with
    | mem v hv =>
      rcases hv with ⟨f₂, g₂, rfl⟩
      refine Submodule.subset_span ⟨f₁ * f₂, g₁ * g₂, ?_⟩
      ext p
      simp [mul_mul_mul_comm]
    | zero => simp
    | add v₁ v₂ _ _ ih₁ ih₂ =>
      rw [mul_add]
      exact add_mem ih₁ ih₂
    | smul c v _ ih =>
      rw [mul_smul_comm]
      exact Submodule.smul_mem _ c ih
  | zero => simp
  | add u₁ u₂ _ _ ih₁ ih₂ =>
    rw [add_mul]
    exact add_mem ih₁ ih₂
  | smul c u _ ih =>
    rw [smul_mul_assoc]
    exact Submodule.smul_mem _ c ih

private def tensorSubalgebra (X Y : Type*) [TopologicalSpace X] [TopologicalSpace Y] :
    Subalgebra ℝ C(X × Y, ℝ) where
  carrier := Submodule.span ℝ (tensorSet X Y)
  mul_mem' hu hv := mul_mem_span_tensorSet hu hv
  one_mem' := Submodule.subset_span ⟨1, 1, by ext; simp⟩
  add_mem' hu hv := add_mem hu hv
  zero_mem' := zero_mem _
  algebraMap_mem' r := by
    rw [Algebra.algebraMap_eq_smul_one]
    exact Submodule.smul_mem _ r (Submodule.subset_span ⟨1, 1, by ext; simp⟩)

private lemma separatesPoints_tensorSubalgebra (X Y : Type*) [TopologicalSpace X] [CompactSpace X]
    [T2Space X] [TopologicalSpace Y] [CompactSpace Y] [T2Space Y] :
    (tensorSubalgebra X Y).SeparatesPoints := by
  intro p q hpq
  have h_cases : p.1 ≠ q.1 ∨ p.2 ≠ q.2 := by
    by_contra h
    push Not at h
    exact hpq (Prod.ext h.1 h.2)
  rcases h_cases with h1 | h2
  · obtain ⟨f, hfp, hfq, -⟩ := exists_continuous_zero_one_of_isClosed
      (isClosed_singleton (x := p.1)) (isClosed_singleton (x := q.1))
      (disjoint_singleton.mpr h1)
    let φ : C(X × Y, ℝ) := (f.comp .fst) * ((1 : C(Y, ℝ)).comp .snd)
    have hφ : φ ∈ tensorSubalgebra X Y := Submodule.subset_span ⟨f, 1, rfl⟩
    refine ⟨φ, ⟨φ, hφ, rfl⟩, ?_⟩
    have hp_val : φ p = 0 := by simp [φ, hfp (mem_singleton p.1)]
    have hq_val : φ q = 1 := by simp [φ, hfq (mem_singleton q.1)]
    rw [hp_val, hq_val]
    exact zero_ne_one
  · obtain ⟨g, hgp, hgq, -⟩ := exists_continuous_zero_one_of_isClosed
      (isClosed_singleton (x := p.2)) (isClosed_singleton (x := q.2))
      (disjoint_singleton.mpr h2)
    let φ : C(X × Y, ℝ) := ((1 : C(X, ℝ)).comp .fst) * (g.comp .snd)
    have hφ : φ ∈ tensorSubalgebra X Y := Submodule.subset_span ⟨1, g, rfl⟩
    refine ⟨φ, ⟨φ, hφ, rfl⟩, ?_⟩
    have hp_val : φ p = 0 := by simp [φ, hgp (mem_singleton p.2)]
    have hq_val : φ q = 1 := by simp [φ, hgq (mem_singleton q.2)]
    rw [hp_val, hq_val]
    exact zero_ne_one

private lemma ae_comp_of_ae_map {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {f : α → β} (hf : Measurable f) {u v : β → γ}
    (h : u =ᵐ[μ.map f] v) : (fun a ↦ u (f a)) =ᵐ[μ] (fun a ↦ v (f a)) := by
  rw [EventuallyEq, ae_iff] at h ⊢
  let E : Set β := {b | u b ≠ v b}
  let T : Set β := toMeasurable (μ.map f) E
  have hET : E ⊆ T := subset_toMeasurable (μ.map f) E
  have hT_meas : MeasurableSet T := measurableSet_toMeasurable (μ.map f) E
  have hT_zero : (μ.map f) T = 0 := by
    rw [measure_toMeasurable]
    exact h
  have hpre : {a : α | u (f a) ≠ v (f a)} ⊆ f ⁻¹' T := fun a ha ↦ hET ha
  refine measure_mono_null hpre ?_
  rw [← Measure.map_apply hf hT_meas]
  exact hT_zero

private lemma ae_fst_eq_of_isFiberwiseDisintegration {X W' : Type*} [MeasurableSpace X]
    [MeasurableSpace W'] [TopologicalSpace (X × W')] {μ : Measure (X × W')} {N : Set X}
    {κ : Kernel X (X × W')} (hκ : IsFiberwiseDisintegration Prod.fst μ N κ) (x : X) :
    ∀ᵐ w ∂(κ x), w.1 = x := by
  by_cases hx : x ∈ N
  · simp [hκ.apply_eq_zero_of_mem hx]
  · rw [ae_iff]
    exact hκ.fiber_compl_null_of_notMem hx

private lemma integral_slice_mul_snd {X W' : Type*} [MeasurableSpace X]
    [TopologicalSpace W'] [MeasurableSpace W'] [OpensMeasurableSpace W'] [TopologicalSpace (X × W')]
    {μ : Measure (X × W')} {N : Set X} {κ : Kernel X (X × W')}
    (hκ : IsFiberwiseDisintegration Prod.fst μ N κ)
    (a : X → ℝ) (F : C(W', ℝ)) (x : X) :
    ∫ w, a w.1 * F w.2 ∂(κ x) = a x * ∫ p, F p ∂((κ x).map Prod.snd) := by
  have hae : (fun w : X × W' ↦ a w.1 * F w.2) =ᵐ[κ x] (fun w ↦ a x * F w.2) := by
    filter_upwards [ae_fst_eq_of_isFiberwiseDisintegration hκ x] with w hw
    rw [hw]
  rw [integral_congr_ae hae, integral_const_mul,
    integral_map measurable_snd.aemeasurable F.continuous.aestronglyMeasurable]

private lemma norm_integral_mul_fst_snd_sub_le {X Y Z : Type*}
    [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X]
    [MeasurableSpace Y] [TopologicalSpace Z] [CompactSpace Z] [MeasurableSpace Z]
    (ν : Measure (X × Y × Z)) [IsFiniteMeasure ν]
    {u v : X → ℝ} (hu_sm : StronglyMeasurable u) (hv_sm : StronglyMeasurable v)
    {M : ℝ} (h_bdd : ∀ x : X, ‖u x - v x‖ ≤ M) (f : C(X, ℝ)) (h : C(Z, ℝ)) :
    ‖∫ w, (u w.1 * f w.1 * h w.2.2 - v w.1 * f w.1 * h w.2.2) ∂ν‖ ≤
      ‖f‖ * ‖h‖ * ∫ x, ‖u x - v x‖ ∂(ν.map Prod.fst) := by
  have hdiff_sm : StronglyMeasurable (fun x : X ↦ ‖u x - v x‖) := (hu_sm.sub hv_sm).norm
  have hdiff_int_map : Integrable (fun x : X ↦ ‖u x - v x‖) (ν.map Prod.fst) :=
    Integrable.of_bound hdiff_sm.aestronglyMeasurable M
      (Eventually.of_forall fun x ↦ by simpa using h_bdd x)
  have h_dom_int : Integrable (fun w : X × Y × Z ↦ ‖f‖ * ‖h‖ * ‖u w.1 - v w.1‖) ν :=
    ((integrable_map_measure hdiff_sm.aestronglyMeasurable
      measurable_fst.aemeasurable).mp hdiff_int_map).const_mul (‖f‖ * ‖h‖)
  calc ‖∫ w, (u w.1 * f w.1 * h w.2.2 - v w.1 * f w.1 * h w.2.2) ∂ν‖
    _ ≤ ∫ w, (‖f‖ * ‖h‖ * ‖u w.1 - v w.1‖) ∂ν := by
        refine norm_integral_le_of_norm_le h_dom_int (Eventually.of_forall fun w ↦ ?_)
        have h_alg : u w.1 * f w.1 * h w.2.2 - v w.1 * f w.1 * h w.2.2 =
            (f w.1 * h w.2.2) * (u w.1 - v w.1) := by ring
        rw [h_alg, norm_mul, norm_mul]
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul (f.norm_coe_le_norm w.1) (h.norm_coe_le_norm w.2.2)
            (norm_nonneg _) (norm_nonneg f))
          (norm_nonneg _)
    _ = (‖f‖ * ‖h‖) * ∫ w, ‖u w.1 - v w.1‖ ∂ν := integral_const_mul _ _
    _ = ‖f‖ * ‖h‖ * ∫ x, ‖u x - v x‖ ∂(ν.map Prod.fst) := by
        rw [integral_map measurable_fst.aemeasurable hdiff_sm.aestronglyMeasurable]

private lemma integral_map_snd_fst_eq {X Y Z : Type*} [MeasurableSpace X]
    [TopologicalSpace Y] [MeasurableSpace Y] [OpensMeasurableSpace Y] [MeasurableSpace Z]
    (κ : Kernel X (X × Y × Z)) (g : C(Y, ℝ)) (x : X) :
    ∫ y, g y ∂(((κ x).map Prod.snd).map Prod.fst) = ∫ w, g w.2.1 ∂(κ x) := by
  refine (integral_map measurable_fst.aemeasurable g.continuous.aestronglyMeasurable).trans ?_
  exact integral_map measurable_snd.aemeasurable
    (g.continuous.stronglyMeasurable.comp_measurable measurable_fst).aestronglyMeasurable

private lemma integral_map_snd_snd_eq {X Y Z : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [TopologicalSpace Z] [MeasurableSpace Z] [OpensMeasurableSpace Z]
    (κ : Kernel X (X × Y × Z)) (h : C(Z, ℝ)) (x : X) :
    ∫ z, h z ∂(((κ x).map Prod.snd).map Prod.snd) = ∫ w, h w.2.2 ∂(κ x) := by
  refine (integral_map measurable_snd.aemeasurable h.continuous.aestronglyMeasurable).trans ?_
  exact integral_map measurable_snd.aemeasurable
    (h.continuous.stronglyMeasurable.comp_measurable measurable_snd).aestronglyMeasurable

private lemma stronglyMeasurable_integral_map_snd_fst {X Y Z : Type*} [MeasurableSpace X]
    [TopologicalSpace Y] [MeasurableSpace Y] [OpensMeasurableSpace Y] [MeasurableSpace Z]
    (κ : Kernel X (X × Y × Z)) (g : C(Y, ℝ)) :
    StronglyMeasurable (fun x : X ↦ ∫ y, g y ∂(((κ x).map Prod.snd).map Prod.fst)) := by
  simp_rw [integral_map_snd_fst_eq]
  exact (g.continuous.stronglyMeasurable.comp_measurable
    (measurable_fst.comp measurable_snd)).integral_kernel

private lemma norm_integral_map_snd_fst_le {X Y Z : Type*} [MeasurableSpace X]
    [TopologicalSpace Y] [CompactSpace Y] [MeasurableSpace Y] [OpensMeasurableSpace Y]
    [MeasurableSpace Z] [TopologicalSpace (X × Y × Z)]
    {μ : Measure (X × Y × Z)} {N : Set X} {κ : Kernel X (X × Y × Z)}
    (hκ : IsFiberwiseDisintegration Prod.fst μ N κ) (g : C(Y, ℝ)) (x : X) :
    ‖∫ y, g y ∂(((κ x).map Prod.snd).map Prod.fst)‖ ≤ ‖g‖ := by
  rw [integral_map_snd_fst_eq]
  exact hκ.norm_integral_le (norm_nonneg g) (fun w ↦ g.norm_coe_le_norm w.2.1) x

end Helpers

end MeasureTheory

@[expose] public section

namespace MeasureTheory

section ProductCharacterization

variable {X Y : Type*}
  [TopologicalSpace X] [CompactSpace X] [MetrizableSpace X] [MeasurableSpace X] [BorelSpace X]
  [TopologicalSpace Y] [CompactSpace Y] [MetrizableSpace Y] [MeasurableSpace Y] [BorelSpace Y]

/-- **Continuous test-function characterization of Borel product measures (marginal form)**: on
compact metrizable Borel spaces $X$ and $Y$, a finite Borel measure $\mu$ on $X \times Y$ satisfies
$\mu = (\pi_X)_* \mu \otimes (\pi_Y)_* \mu$ if and only if
$\int_{X \times Y} f(p.1) g(p.2) \, d\mu(p) =
\bigl(\int_X f \, d(\pi_X)_* \mu\bigr) \bigl(\int_Y g \, d(\pi_Y)_* \mu\bigr)$ for all
$f \in C(X, \mathbb{R})$ and $g \in C(Y, \mathbb{R})$. -/
theorem measure_eq_map_fst_prod_map_snd_iff_forall_integral_map
    (μ : Measure (X × Y)) [IsFiniteMeasure μ] :
    μ = (μ.map Prod.fst).prod (μ.map Prod.snd) ↔
      ∀ (f : C(X, ℝ)) (g : C(Y, ℝ)),
        ∫ p, f p.1 * g p.2 ∂μ =
          (∫ x, f x ∂(μ.map Prod.fst)) * (∫ y, g y ∂(μ.map Prod.snd)) := by
  let ν : Measure (X × Y) := (μ.map Prod.fst).prod (μ.map Prod.snd)
  constructor
  · intro hμ f g
    conv_lhs => rw [hμ]
    exact integral_prod_mul (fun x ↦ f x) (fun y ↦ g y)
  · intro h_int
    have h_dense : (tensorSubalgebra X Y).topologicalClosure = ⊤ :=
      ContinuousMap.subalgebra_topologicalClosure_eq_top_of_separatesPoints
        (tensorSubalgebra X Y) (separatesPoints_tensorSubalgebra X Y)
    let E : Set C(X × Y, ℝ) := {φ | ∫ p, φ p ∂μ = ∫ p, φ p ∂ν}
    have hE_closed : IsClosed E :=
      isClosed_eq (continuous_integral_continuousMap_of_isFiniteMeasure μ)
        (continuous_integral_continuousMap_of_isFiniteMeasure ν)
    have h_span_sub : (tensorSubalgebra X Y : Set C(X × Y, ℝ)) ⊆ E := by
      intro φ hφ
      change φ ∈ Submodule.span ℝ (tensorSet X Y) at hφ
      induction hφ using Submodule.span_induction with
      | mem u hu =>
        rcases hu with ⟨f, g, rfl⟩
        change ∫ p, f p.1 * g p.2 ∂μ = ∫ p, f p.1 * g p.2 ∂ν
        rw [h_int f g, integral_prod_mul (fun x ↦ f x) (fun y ↦ g y)]
      | zero => simp [E]
      | add u₁ u₂ _ _ ih₁ ih₂ =>
        change ∫ p, (u₁ p + u₂ p) ∂μ = ∫ p, (u₁ p + u₂ p) ∂ν
        rw [integral_add (integrable_continuousMap_of_compact u₁ μ)
            (integrable_continuousMap_of_compact u₂ μ),
          integral_add (integrable_continuousMap_of_compact u₁ ν)
            (integrable_continuousMap_of_compact u₂ ν), ih₁, ih₂]
      | smul c u _ ih =>
        change ∫ p, c * u p ∂μ = ∫ p, c * u p ∂ν
        rw [integral_const_mul, integral_const_mul, ih]
    have h_all_cont : ∀ φ : C(X × Y, ℝ), ∫ p, φ p ∂μ = ∫ p, φ p ∂ν := fun φ ↦ by
      have h_mem_top : φ ∈ (tensorSubalgebra X Y).topologicalClosure := by
        rw [h_dense]
        exact Algebra.mem_top
      exact closure_minimal h_span_sub hE_closed h_mem_top
    have h_fin_eq : (⟨μ, inferInstance⟩ : FiniteMeasure (X × Y)) = ⟨ν, inferInstance⟩ :=
      FiniteMeasure.ext_of_forall_integral_eq fun ψ ↦ h_all_cont ψ.toContinuousMap
    exact congrArg Subtype.val h_fin_eq

/-- **Continuous test-function characterization of Borel product measures (joint-integral form)**:
on compact metrizable Borel spaces $X$ and $Y$, a finite Borel measure $\mu$ on $X \times Y$
satisfies $\mu = (\pi_X)_* \mu \otimes (\pi_Y)_* \mu$ if and only if
$\int_{X \times Y} f(p.1) g(p.2) \, d\mu(p) =
\bigl(\int_{X \times Y} f(p.1) \, d\mu(p)\bigr) \bigl(\int_{X \times Y} g(p.2) \, d\mu(p)\bigr)$
for all $f \in C(X, \mathbb{R})$ and $g \in C(Y, \mathbb{R})$. -/
theorem measure_eq_map_fst_prod_map_snd_iff (μ : Measure (X × Y)) [IsFiniteMeasure μ] :
    μ = (μ.map Prod.fst).prod (μ.map Prod.snd) ↔
      ∀ (f : C(X, ℝ)) (g : C(Y, ℝ)),
        ∫ p, f p.1 * g p.2 ∂μ = (∫ p, f p.1 ∂μ) * (∫ p, g p.2 ∂μ) := by
  rw [measure_eq_map_fst_prod_map_snd_iff_forall_integral_map]
  refine forall₂_congr fun f g ↦ ?_
  rw [integral_map measurable_fst.aemeasurable f.continuous.aestronglyMeasurable,
    integral_map measurable_snd.aemeasurable g.continuous.aestronglyMeasurable]

/-- A Borel probability measure $\mu$ on $X \times Y$ equals $(\pi_X)_* \mu \otimes (\pi_Y)_* \mu$
if and only if $\mu = \nu_1 \otimes \nu_2$ for some Borel probability measures $\nu_1$ on $X$ and
$\nu_2$ on $Y$. -/
theorem measure_eq_map_fst_prod_map_snd_iff_exists_prod
    {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure (α × β)) [IsProbabilityMeasure μ] :
    μ = (μ.map Prod.fst).prod (μ.map Prod.snd) ↔
      ∃ (ν₁ : Measure α) (ν₂ : Measure β),
        IsProbabilityMeasure ν₁ ∧ IsProbabilityMeasure ν₂ ∧ μ = ν₁.prod ν₂ := by
  constructor
  · intro hμ
    exact ⟨μ.map Prod.fst, μ.map Prod.snd, inferInstance, inferInstance, hμ⟩
  · rintro ⟨ν₁, ν₂, hν₁, hν₂, rfl⟩
    simp [Measure.map_fst_prod, Measure.map_snd_prod]

/-- The set of Borel product probability measures on $X \times Y$ is closed in
`MeasureTheory.ProbabilityMeasure` $(X \times Y)$ under the topology of weak-$*$ convergence. -/
theorem isClosed_setOf_probabilityMeasure_eq_prod :
    IsClosed {μ : ProbabilityMeasure (X × Y) |
      (μ : Measure (X × Y)) =
        ((μ : Measure (X × Y)).map Prod.fst).prod ((μ : Measure (X × Y)).map Prod.snd)} := by
  have h_eq : {μ : ProbabilityMeasure (X × Y) |
      (μ : Measure (X × Y)) =
        ((μ : Measure (X × Y)).map Prod.fst).prod ((μ : Measure (X × Y)).map Prod.snd)} =
      {μ : ProbabilityMeasure (X × Y) |
        μ = (μ.map (Prod.fst : X × Y → X)).prod (μ.map (Prod.snd : X × Y → Y))} := by
    ext μ
    exact ⟨fun h ↦ Subtype.ext h, fun h ↦ congrArg ProbabilityMeasure.toMeasure h⟩
  rw [h_eq]
  refine isClosed_eq continuous_id ?_
  exact ProbabilityMeasure.continuous_prod.comp
    ((ProbabilityMeasure.continuous_map continuous_fst).prodMk
      (ProbabilityMeasure.continuous_map continuous_snd))

/-- **Weak-$*$ closure of Borel product probability measures (marginal form)**: if a sequence
$(\mu_k)_{k \in \mathbb{N}}$ in `MeasureTheory.ProbabilityMeasure` $(X \times Y)$ converges
weakly-$*$ to $\mu$ and each $\mu_k$ equals $(\pi_X)_* \mu_k \otimes (\pi_Y)_* \mu_k$, then $\mu$
equals $(\pi_X)_* \mu \otimes (\pi_Y)_* \mu$. -/
theorem eq_map_fst_prod_map_snd_of_tendsto_probabilityMeasure
    {μSeq : ℕ → ProbabilityMeasure (X × Y)} {μ : ProbabilityMeasure (X × Y)}
    (hlim : Tendsto μSeq atTop (𝓝 μ))
    (hprod : ∀ k : ℕ, (μSeq k : Measure (X × Y)) =
      ((μSeq k : Measure (X × Y)).map Prod.fst).prod
        ((μSeq k : Measure (X × Y)).map Prod.snd)) :
    (μ : Measure (X × Y)) =
      ((μ : Measure (X × Y)).map Prod.fst).prod ((μ : Measure (X × Y)).map Prod.snd) :=
  isClosed_setOf_probabilityMeasure_eq_prod.mem_of_tendsto hlim (Eventually.of_forall hprod)

/-- **Weak-$*$ closure of Borel product probability measures (existential factor form)**: if
$(\mu_k)_{k \in \mathbb{N}}$ converges weakly-$*$ to $\mu$ in
`MeasureTheory.ProbabilityMeasure` $(X \times Y)$ and each $\mu_k$ is a product of two probability
measures, then $\mu$ is also a product of two probability measures. -/
theorem exists_prod_of_tendsto_probabilityMeasure
    {μSeq : ℕ → ProbabilityMeasure (X × Y)} {μ : ProbabilityMeasure (X × Y)}
    (hlim : Tendsto μSeq atTop (𝓝 μ))
    (hprod : ∀ k : ℕ, ∃ (ν₁ : Measure X) (ν₂ : Measure Y),
      IsProbabilityMeasure ν₁ ∧ IsProbabilityMeasure ν₂ ∧
        (μSeq k : Measure (X × Y)) = ν₁.prod ν₂) :
    ∃ (ν₁ : Measure X) (ν₂ : Measure Y),
      IsProbabilityMeasure ν₁ ∧ IsProbabilityMeasure ν₂ ∧
        (μ : Measure (X × Y)) = ν₁.prod ν₂ := by
  rw [← measure_eq_map_fst_prod_map_snd_iff_exists_prod (μ : Measure (X × Y))]
  exact eq_map_fst_prod_map_snd_of_tendsto_probabilityMeasure hlim fun k ↦
    (measure_eq_map_fst_prod_map_snd_iff_exists_prod (μSeq k : Measure (X × Y))).mpr (hprod k)

end ProductCharacterization

section ProductDisintegration

section Defs

variable {X Y Z : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
  [TopologicalSpace (X × Y × Z)]

/-- A measure $\mu$ on $X \times Y \times Z$ *has product disintegrations* along
$\mathrm{Prod.fst} : X \times Y \times Z \to X$ if $\mu$ admits a fiberwise disintegration
$(N, \kappa)$ along $\mathrm{Prod.fst}$ whose conditional fiber measure
$\kappa_{YZ}(x) := (\kappa(x))_* \mathrm{Prod.snd}$ on $Y \times Z$ factors as the product of its
$Y$- and $Z$-marginals for $((\mathrm{Prod.fst})_* \mu)$-almost every $x \in X$. -/
def HasProductDisintegration (μ : Measure (X × Y × Z)) : Prop :=
  ∃ (N : Set X) (κ : Kernel X (X × Y × Z)),
    IsFiberwiseDisintegration Prod.fst μ N κ ∧
      ∀ᵐ x ∂(μ.map Prod.fst),
        (κ x).map Prod.snd =
          (((κ x).map Prod.snd).map Prod.fst).prod (((κ x).map Prod.snd).map Prod.snd)

/-- Definitional unfolding of `MeasureTheory.HasProductDisintegration`. -/
lemma hasProductDisintegration_def {μ : Measure (X × Y × Z)} :
    HasProductDisintegration μ =
      ∃ (N : Set X) (κ : Kernel X (X × Y × Z)),
        IsFiberwiseDisintegration Prod.fst μ N κ ∧
          ∀ᵐ x ∂(μ.map Prod.fst),
            (κ x).map Prod.snd =
              (((κ x).map Prod.snd).map Prod.fst).prod (((κ x).map Prod.snd).map Prod.snd) := rfl

/-- Equivalence characterization of `MeasureTheory.HasProductDisintegration`. -/
@[simp, grind =]
lemma hasProductDisintegration_iff {μ : Measure (X × Y × Z)} :
    HasProductDisintegration μ ↔
      ∃ (N : Set X) (κ : Kernel X (X × Y × Z)),
        IsFiberwiseDisintegration Prod.fst μ N κ ∧
          ∀ᵐ x ∂(μ.map Prod.fst),
            (κ x).map Prod.snd =
              (((κ x).map Prod.snd).map Prod.fst).prod (((κ x).map Prod.snd).map Prod.snd) :=
  Iff.rfl

end Defs

section FiberSlices

/-- Every slice $\kappa(x)$ of a fiberwise disintegration along
$\mathrm{Prod.fst} : X \times W' \to X$ factors as
$\delta_x \otimes ((\kappa(x))_* \mathrm{Prod.snd})$. -/
theorem IsFiberwiseDisintegration.apply_eq_dirac_prod_map_snd {X W' : Type*} [MeasurableSpace X]
    [MeasurableSpace W'] [TopologicalSpace (X × W')] {μ : Measure (X × W')} {N : Set X}
    {κ : Kernel X (X × W')} (hκ : IsFiberwiseDisintegration Prod.fst μ N κ) (x : X) :
    κ x = (Measure.dirac x).prod ((κ x).map Prod.snd) := by
  have : IsFiniteMeasure (κ x) := hκ.isFiniteMeasure x
  symm
  refine Measure.prod_eq fun A B hA hB ↦ ?_
  rw [Measure.dirac_apply' x hA, Measure.map_apply measurable_snd hB]
  by_cases hxN : x ∈ N
  · simp [hκ.apply_eq_zero_of_mem hxN]
  · have h_compl : κ x ((Prod.fst : X × W' → X) ⁻¹' {x})ᶜ = 0 :=
      hκ.fiber_compl_null_of_notMem hxN
    by_cases hxA : x ∈ A
    · simp only [indicator_of_mem hxA, Pi.one_apply, one_mul]
      have h_sub₁ : (A ×ˢ B) \ (Prod.snd ⁻¹' B) ⊆ (∅ : Set (X × W')) :=
        fun _ hw ↦ absurd hw.1.2 hw.2
      have h_sub₂ : (Prod.snd ⁻¹' B) \ (A ×ˢ B) ⊆ ((Prod.fst : X × W' → X) ⁻¹' {x})ᶜ := by
        intro w hw hwx
        have hw1 : w.1 = x := mem_singleton_iff.mp hwx
        exact hw.2 ⟨hw1 ▸ hxA, hw.1⟩
      exact measure_congr (ae_eq_set.mpr
        ⟨measure_mono_null h_sub₁ measure_empty, measure_mono_null h_sub₂ h_compl⟩)
    · simp only [indicator_of_notMem hxA, zero_mul]
      have h_sub : A ×ˢ B ⊆ ((Prod.fst : X × W' → X) ⁻¹' {x})ᶜ := by
        intro w hw hwx
        have hw1 : w.1 = x := mem_singleton_iff.mp hwx
        exact hxA (hw1 ▸ hw.1)
      exact measure_mono_null h_sub h_compl

end FiberSlices

section Characterization

variable {X Y Z : Type*}
  [TopologicalSpace X] [CompactSpace X] [MetrizableSpace X] [MeasurableSpace X] [BorelSpace X]
  [TopologicalSpace Y] [CompactSpace Y] [MetrizableSpace Y] [MeasurableSpace Y] [BorelSpace Y]
  [TopologicalSpace Z] [CompactSpace Z] [MetrizableSpace Z] [MeasurableSpace Z] [BorelSpace Z]

/-- Given any fiberwise disintegration $(N, \kappa)$ of a finite Borel measure $\mu$ on
$X \times Y \times Z$ along $\mathrm{Prod.fst}$, `HasProductDisintegration` $\mu$ holds if and only
if $(\kappa(x))_* \mathrm{Prod.snd}$ is a product measure on $Y \times Z$ for
$((\mathrm{Prod.fst})_* \mu)$-almost every $x \in X$. -/
theorem IsFiberwiseDisintegration.hasProductDisintegration_iff {μ : Measure (X × Y × Z)}
    [IsFiniteMeasure μ] {N : Set X} {κ : Kernel X (X × Y × Z)}
    (hκ : IsFiberwiseDisintegration Prod.fst μ N κ) :
    HasProductDisintegration μ ↔
      ∀ᵐ x ∂(μ.map Prod.fst),
        (κ x).map Prod.snd =
          (((κ x).map Prod.snd).map Prod.fst).prod (((κ x).map Prod.snd).map Prod.snd) := by
  constructor
  · rintro ⟨N', κ', hκ', hprod'⟩
    filter_upwards [hκ.ae_eq measurable_fst hκ', hprod'] with x h_eq hx
    rwa [h_eq]
  · intro hprod
    exact ⟨N, κ, hκ, hprod⟩

/-- **Three-factor continuous test-function characterization of product disintegrations**: for a
finite Borel measure $\mu$ on $X \times Y \times Z$ (in particular, a probability measure) and a
fiberwise disintegration $(N, \kappa)$ of $\mu$ along $\mathrm{Prod.fst}$, the fiber conditional
$(\kappa(x))_* \mathrm{Prod.snd}$ is a product measure on $Y \times Z$ for
$((\mathrm{Prod.fst})_* \mu)$-almost every $x \in X$ if and only if for all
$f \in C(X, \mathbb{R})$, $g \in C(Y, \mathbb{R})$, and $h \in C(Z, \mathbb{R})$,
$\int_W f(w.1) g(w.2.1) h(w.2.2) \, d\mu(w) =
\int_W \bigl(\int_Y g \, d((\kappa(w.1))_* \mathrm{Prod.snd})_* \mathrm{Prod.fst}\bigr)
f(w.1) h(w.2.2) \, d\mu(w)$. -/
theorem IsFiberwiseDisintegration.ae_map_snd_eq_prod_iff {μ : Measure (X × Y × Z)}
    [IsFiniteMeasure μ] {N : Set X} {κ : Kernel X (X × Y × Z)}
    (hκ : IsFiberwiseDisintegration Prod.fst μ N κ) :
    (∀ᵐ x ∂(μ.map Prod.fst),
      (κ x).map Prod.snd =
        (((κ x).map Prod.snd).map Prod.fst).prod (((κ x).map Prod.snd).map Prod.snd)) ↔
      ∀ (f : C(X, ℝ)) (g : C(Y, ℝ)) (h : C(Z, ℝ)),
        ∫ w, f w.1 * g w.2.1 * h w.2.2 ∂μ =
          ∫ w, (∫ y, g y ∂(((κ w.1).map Prod.snd).map Prod.fst)) * f w.1 * h w.2.2 ∂μ := by
  have h_lhs_eq : ∀ (f : C(X, ℝ)) (g : C(Y, ℝ)) (h : C(Z, ℝ)),
      ∫ w, f w.1 * g w.2.1 * h w.2.2 ∂μ =
        ∫ x, f x * (∫ p, g p.1 * h p.2 ∂((κ x).map Prod.snd)) ∂(μ.map Prod.fst) := by
    intro f g h
    let Φ : C(X × Y × Z, ℝ) := ⟨fun w ↦ f w.1 * g w.2.1 * h w.2.2, by fun_prop⟩
    change ∫ w, Φ w ∂μ = _
    rw [hκ.integral_eq (integrable_continuousMap_of_compact Φ μ)]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    dsimp only
    let F : C(Y × Z, ℝ) := (g.comp .fst) * (h.comp .snd)
    have h_mul : (fun w : X × Y × Z ↦ Φ w) = (fun w ↦ f w.1 * F w.2) := by
      ext w
      simp [Φ, F, mul_assoc]
    rw [h_mul, integral_slice_mul_snd hκ f F x]
    rfl
  have h_rhs_eq : ∀ (f : C(X, ℝ)) (g : C(Y, ℝ)) (h : C(Z, ℝ)),
      ∫ w, (∫ y, g y ∂(((κ w.1).map Prod.snd).map Prod.fst)) * f w.1 * h w.2.2 ∂μ =
        ∫ x, f x * ((∫ y, g y ∂(((κ x).map Prod.snd).map Prod.fst)) *
          (∫ z, h z ∂(((κ x).map Prod.snd).map Prod.snd))) ∂(μ.map Prod.fst) := by
    intro f g h
    let α : X → ℝ := fun x ↦ ∫ y, g y ∂(((κ x).map Prod.snd).map Prod.fst)
    have hα_sm : StronglyMeasurable α := stronglyMeasurable_integral_map_snd_fst κ g
    have h_sm : StronglyMeasurable (fun w : X × Y × Z ↦ α w.1 * f w.1 * h w.2.2) :=
      ((hα_sm.comp_measurable measurable_fst).mul
        (f.continuous.comp continuous_fst).stronglyMeasurable).mul
        (h.continuous.comp (continuous_snd.comp continuous_snd)).stronglyMeasurable
    have h_bdd : ∀ w : X × Y × Z, ‖α w.1 * f w.1 * h w.2.2‖ ≤ ‖g‖ * ‖f‖ * ‖h‖ := fun w ↦ by
      rw [norm_mul, norm_mul]
      exact mul_le_mul (mul_le_mul (norm_integral_map_snd_fst_le hκ g w.1)
        (f.norm_coe_le_norm w.1) (norm_nonneg _) (norm_nonneg g))
        (h.norm_coe_le_norm w.2.2) (norm_nonneg _) (by positivity)
    rw [hκ.integral_eq_of_bounded h_sm.aestronglyMeasurable h_bdd]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    dsimp only
    let F : C(Y × Z, ℝ) := h.comp .snd
    have h_mul : (fun w : X × Y × Z ↦ α w.1 * f w.1 * h w.2.2) =
        (fun w ↦ (α w.1 * f w.1) * F w.2) := rfl
    rw [h_mul, integral_slice_mul_snd hκ (fun u ↦ α u * f u) F x]
    have hF_int : ∫ p, F p ∂((κ x).map Prod.snd) =
        ∫ z, h z ∂(((κ x).map Prod.snd).map Prod.snd) :=
      (integral_map measurable_snd.aemeasurable h.continuous.aestronglyMeasurable).symm
    rw [hF_int]
    ring
  constructor
  · intro h_ae f g h
    rw [h_lhs_eq f g h, h_rhs_eq f g h]
    refine integral_congr_ae ?_
    filter_upwards [h_ae] with x hx
    have : IsFiniteMeasure ((κ x).map Prod.snd) := by
      have : IsFiniteMeasure (κ x) := hκ.isFiniteMeasure x
      infer_instance
    rw [(measure_eq_map_fst_prod_map_snd_iff_forall_integral_map ((κ x).map Prod.snd)).mp hx g h]
  · intro h_eq
    have h_pair_ae : ∀ (g : C(Y, ℝ)) (h : C(Z, ℝ)), ∀ᵐ x ∂(μ.map Prod.fst),
        ∫ p, g p.1 * h p.2 ∂((κ x).map Prod.snd) =
          (∫ y, g y ∂(((κ x).map Prod.snd).map Prod.fst)) *
            (∫ z, h z ∂(((κ x).map Prod.snd).map Prod.snd)) := by
      intro g h
      let u : X → ℝ := fun x ↦ ∫ p, g p.1 * h p.2 ∂((κ x).map Prod.snd)
      let v : X → ℝ := fun x ↦ (∫ y, g y ∂(((κ x).map Prod.snd).map Prod.fst)) *
        (∫ z, h z ∂(((κ x).map Prod.snd).map Prod.snd))
      have hu_eq : u = fun x ↦ ∫ w, g w.2.1 * h w.2.2 ∂(κ x) := by
        ext x
        exact integral_map measurable_snd.aemeasurable
          ((g.continuous.comp continuous_fst).mul
            (h.continuous.comp continuous_snd)).aestronglyMeasurable
      have hu_sm : StronglyMeasurable u := by
        rw [hu_eq]
        exact ((g.continuous.comp (continuous_fst.comp continuous_snd)).mul
          (h.continuous.comp
            (continuous_snd.comp continuous_snd))).stronglyMeasurable.integral_kernel
      have hu_int : Integrable u (μ.map Prod.fst) :=
        Integrable.of_bound hu_sm.aestronglyMeasurable (‖g‖ * ‖h‖)
          (Eventually.of_forall fun x ↦ by
            rw [hu_eq]
            exact hκ.norm_integral_le (by positivity) (fun w ↦ by
              rw [norm_mul]
              exact mul_le_mul (g.norm_coe_le_norm w.2.1) (h.norm_coe_le_norm w.2.2)
                (norm_nonneg _) (norm_nonneg g)) x)
      have hv_sm : StronglyMeasurable v :=
        (stronglyMeasurable_integral_map_snd_fst κ g).mul (by
          simp_rw [integral_map_snd_snd_eq]
          exact (h.continuous.comp
            (continuous_snd.comp continuous_snd)).stronglyMeasurable.integral_kernel)
      have hv_int : Integrable v (μ.map Prod.fst) :=
        Integrable.of_bound hv_sm.aestronglyMeasurable (‖g‖ * ‖h‖)
          (Eventually.of_forall fun x ↦ by
            rw [norm_mul]
            refine mul_le_mul (norm_integral_map_snd_fst_le hκ g x) ?_
              (norm_nonneg _) (norm_nonneg g)
            rw [integral_map_snd_snd_eq]
            exact hκ.norm_integral_le (norm_nonneg h) (fun w ↦ h.norm_coe_le_norm w.2.2) x)
      refine hu_int.ae_eq_of_forall_integral_smul_eq hv_int fun φ ↦ ?_
      have h_id := h_eq φ.toContinuousMap g h
      rw [h_lhs_eq φ.toContinuousMap g h, h_rhs_eq φ.toContinuousMap g h] at h_id
      exact h_id
    let gSeq : ℕ → C(Y, ℝ) := denseSeq C(Y, ℝ)
    let hSeq : ℕ → C(Z, ℝ) := denseSeq C(Z, ℝ)
    have hg_dense : DenseRange gSeq := denseRange_denseSeq C(Y, ℝ)
    have hh_dense : DenseRange hSeq := denseRange_denseSeq C(Z, ℝ)
    have h_count_ae : ∀ᵐ x ∂(μ.map Prod.fst), ∀ (m n : ℕ),
        ∫ p, gSeq m p.1 * hSeq n p.2 ∂((κ x).map Prod.snd) =
          (∫ y, gSeq m y ∂(((κ x).map Prod.snd).map Prod.fst)) *
            (∫ z, hSeq n z ∂(((κ x).map Prod.snd).map Prod.snd)) :=
      ae_all_iff.mpr fun m ↦ ae_all_iff.mpr fun n ↦ h_pair_ae (gSeq m) (hSeq n)
    filter_upwards [h_count_ae] with x hx
    have : IsFiniteMeasure (κ x) := hκ.isFiniteMeasure x
    have : IsFiniteMeasure ((κ x).map Prod.snd) := inferInstance
    rw [measure_eq_map_fst_prod_map_snd_iff_forall_integral_map]
    intro g h
    let tensorMap : C(Y, ℝ) × C(Z, ℝ) → C(Y × Z, ℝ) :=
      fun q ↦ (q.1.comp .fst) * (q.2.comp .snd)
    have h_tensor_cont : Continuous tensorMap :=
      ((ContinuousMap.continuous_precomp (.fst : C(Y × Z, Y))).comp continuous_fst).mul
        ((ContinuousMap.continuous_precomp (.snd : C(Y × Z, Z))).comp continuous_snd)
    have hL_cont : Continuous (fun q : C(Y, ℝ) × C(Z, ℝ) ↦
        ∫ p, q.1 p.1 * q.2 p.2 ∂((κ x).map Prod.snd)) :=
      (continuous_integral_continuousMap_of_isFiniteMeasure ((κ x).map Prod.snd)).comp h_tensor_cont
    have hR_cont : Continuous (fun q : C(Y, ℝ) × C(Z, ℝ) ↦
        (∫ y, q.1 y ∂(((κ x).map Prod.snd).map Prod.fst)) *
          (∫ z, q.2 z ∂(((κ x).map Prod.snd).map Prod.snd))) :=
      ((continuous_integral_continuousMap_of_isFiniteMeasure
          (((κ x).map Prod.snd).map Prod.fst)).comp continuous_fst).mul
        ((continuous_integral_continuousMap_of_isFiniteMeasure
          (((κ x).map Prod.snd).map Prod.snd)).comp continuous_snd)
    let S : Set (C(Y, ℝ) × C(Z, ℝ)) := {q |
      ∫ p, q.1 p.1 * q.2 p.2 ∂((κ x).map Prod.snd) =
        (∫ y, q.1 y ∂(((κ x).map Prod.snd).map Prod.fst)) *
          (∫ z, q.2 z ∂(((κ x).map Prod.snd).map Prod.snd))}
    have h_sub : range (fun mn : ℕ × ℕ ↦ (gSeq mn.1, hSeq mn.2)) ⊆ S := by
      rintro _ ⟨⟨m, n⟩, rfl⟩
      exact hx m n
    exact closure_minimal h_sub (isClosed_eq hL_cont hR_cont)
      ((hg_dense.prodMap hh_dense) (g, h))

/-- Equivalence between `MeasureTheory.HasProductDisintegration` $\mu$ and the three-factor
continuous test-function integral identity, given any fiberwise disintegration $(N, \kappa)$ of
$\mu$ along $\mathrm{Prod.fst}$. -/
theorem IsFiberwiseDisintegration.hasProductDisintegration_iff_forall_integral
    {μ : Measure (X × Y × Z)} [IsFiniteMeasure μ] {N : Set X} {κ : Kernel X (X × Y × Z)}
    (hκ : IsFiberwiseDisintegration Prod.fst μ N κ) :
    HasProductDisintegration μ ↔
      ∀ (f : C(X, ℝ)) (g : C(Y, ℝ)) (h : C(Z, ℝ)),
        ∫ w, f w.1 * g w.2.1 * h w.2.2 ∂μ =
          ∫ w, (∫ y, g y ∂(((κ w.1).map Prod.snd).map Prod.fst)) * f w.1 * h w.2.2 ∂μ :=
  hκ.hasProductDisintegration_iff.trans hκ.ae_map_snd_eq_prod_iff

/-- For a Borel measure $\nu_X$ on $X$ and a Borel probability measure $\nu_W$ on $W'$ (compact
metrizable Borel spaces), $(\emptyset, \mathrm{Kernel.id} \times_{\mathrm{k}}
\mathrm{Kernel.const}\, X\, \nu_W)$ is a fiberwise disintegration of $\nu_X \otimes \nu_W$ along
$\mathrm{Prod.fst}$. -/
theorem isFiberwiseDisintegration_fst_prod {W' : Type*}
    [TopologicalSpace W'] [CompactSpace W'] [MetrizableSpace W']
    [MeasurableSpace W'] [BorelSpace W']
    (νX : Measure X) (νW : Measure W') [IsProbabilityMeasure νW] :
    IsFiberwiseDisintegration (Prod.fst : X × W' → X) (νX.prod νW) ∅
      (Kernel.id ×ₖ Kernel.const X νW) := by
  rw [isFiberwiseDisintegration_iff]
  refine ⟨MeasurableSet.empty, measure_empty, fun _ hx ↦ absurd hx (notMem_empty _),
    fun x _ ↦ ?_, fun B hB ↦ ?_⟩
  · rw [Kernel.prod_apply, Kernel.id_apply, Kernel.const_apply]
    refine ⟨inferInstance, inferInstance, inferInstance, ?_⟩
    have h_compl : ((Prod.fst : X × W' → X) ⁻¹' {x})ᶜ = ({x} : Set X)ᶜ ×ˢ Set.univ :=
      Set.ext fun _ ↦ by simp
    rw [h_compl, Measure.prod_prod, Measure.dirac_apply' x (measurableSet_singleton x).compl]
    simp
  · rw [Measure.map_fst_prod, measure_univ, one_smul, Measure.prod_apply hB]
    refine lintegral_congr fun x ↦ ?_
    rw [Kernel.prod_apply, Kernel.id_apply, Kernel.const_apply, Measure.prod_apply hB,
      lintegral_dirac' _ (measurable_measure_prodMk_left hB)]

/-- Every three-fold product $\nu_X \otimes (\nu_Y \otimes \nu_Z)$ of a Borel measure $\nu_X$ and
Borel probability measures $\nu_Y, \nu_Z$ on compact metrizable Borel spaces satisfies
`MeasureTheory.HasProductDisintegration`. -/
theorem hasProductDisintegration_prod (νX : Measure X)
    (νY : Measure Y) [IsProbabilityMeasure νY] (νZ : Measure Z) [IsProbabilityMeasure νZ] :
    HasProductDisintegration (νX.prod (νY.prod νZ)) := by
  refine ⟨∅, Kernel.id ×ₖ Kernel.const X (νY.prod νZ),
    isFiberwiseDisintegration_fst_prod νX (νY.prod νZ), Eventually.of_forall fun x ↦ ?_⟩
  simp [Kernel.prod_apply, Measure.map_fst_prod, Measure.map_snd_prod]

end Characterization

section WeakLimits

variable {X Y Z : Type*}
  [TopologicalSpace X] [CompactSpace X] [MetrizableSpace X] [MeasurableSpace X] [BorelSpace X]
  [TopologicalSpace Y] [CompactSpace Y] [MetrizableSpace Y] [MeasurableSpace Y] [BorelSpace Y]
  [TopologicalSpace Z] [CompactSpace Z] [MetrizableSpace Z] [MeasurableSpace Z] [BorelSpace Z]

private lemma ae_map_snd_eq_prod_of_tendsto_rhs
    {μSeq : ℕ → ProbabilityMeasure (X × Y × Z)} {μ : ProbabilityMeasure (X × Y × Z)}
    (hlim : Tendsto μSeq atTop (𝓝 μ))
    {NSeq : ℕ → Set X} {κSeq : ℕ → Kernel X (X × Y × Z)}
    (hκSeq : ∀ k : ℕ, IsFiberwiseDisintegration Prod.fst (μSeq k : Measure (X × Y × Z))
      (NSeq k) (κSeq k))
    {N : Set X} {κ : Kernel X (X × Y × Z)}
    (hκ : IsFiberwiseDisintegration Prod.fst (μ : Measure (X × Y × Z)) N κ)
    (hprod : ∀ k : ℕ, ∀ᵐ x ∂((μSeq k : Measure (X × Y × Z)).map Prod.fst),
      (κSeq k x).map Prod.snd =
        (((κSeq k x).map Prod.snd).map Prod.fst).prod (((κSeq k x).map Prod.snd).map Prod.snd))
    (hrhs : ∀ (f : C(X, ℝ)) (g : C(Y, ℝ)) (h : C(Z, ℝ)),
      Tendsto (fun k : ℕ ↦
        ∫ w, (∫ y, g y ∂(((κSeq k w.1).map Prod.snd).map Prod.fst)) * f w.1 * h w.2.2
          ∂(μSeq k : Measure (X × Y × Z)))
        atTop (𝓝 (∫ w, (∫ y, g y ∂(((κ w.1).map Prod.snd).map Prod.fst)) * f w.1 * h w.2.2
          ∂(μ : Measure (X × Y × Z))))) :
    ∀ᵐ x ∂((μ : Measure (X × Y × Z)).map Prod.fst),
      (κ x).map Prod.snd =
        (((κ x).map Prod.snd).map Prod.fst).prod (((κ x).map Prod.snd).map Prod.snd) := by
  rw [hκ.ae_map_snd_eq_prod_iff]
  intro f g h
  let Φ : C(X × Y × Z, ℝ) := ⟨fun w ↦ f w.1 * g w.2.1 * h w.2.2, by fun_prop⟩
  have h_lhs_lim := ((ProbabilityMeasure.continuous_integral_continuousMap Φ).tendsto μ).comp hlim
  exact tendsto_nhds_unique h_lhs_lim
    ((hrhs f g h).congr fun k ↦ ((hκSeq k).ae_map_snd_eq_prod_iff.mp (hprod k) f g h).symm)

/-- **Weak-$*$ limit of measures with product disintegrations (Condition 1: uniformly convergent
continuous extensions)**: if $\mu_k \to \mu$ weakly-$*$ in `MeasureTheory.ProbabilityMeasure`
$(X \times Y \times Z)$, each $\mu_k$ has product disintegrations along $\mathrm{Prod.fst}$, and for
every $g \in C(Y, \mathbb{R})$ the $Y$-marginal conditionals admit continuous almost-everywhere
representatives $\alpha_k \to \alpha$ uniformly on $X$, then $(\kappa(x))_* \mathrm{Prod.snd}$ is a
product measure for $((\mathrm{Prod.fst})_* \mu)$-almost every $x \in X$. -/
theorem ae_map_snd_eq_prod_of_tendsto_of_tendstoUniformly
    {μSeq : ℕ → ProbabilityMeasure (X × Y × Z)} {μ : ProbabilityMeasure (X × Y × Z)}
    (hlim : Tendsto μSeq atTop (𝓝 μ))
    {NSeq : ℕ → Set X} {κSeq : ℕ → Kernel X (X × Y × Z)}
    (hκSeq : ∀ k : ℕ, IsFiberwiseDisintegration Prod.fst (μSeq k : Measure (X × Y × Z))
      (NSeq k) (κSeq k))
    {N : Set X} {κ : Kernel X (X × Y × Z)}
    (hκ : IsFiberwiseDisintegration Prod.fst (μ : Measure (X × Y × Z)) N κ)
    (hprod : ∀ k : ℕ, ∀ᵐ x ∂((μSeq k : Measure (X × Y × Z)).map Prod.fst),
      (κSeq k x).map Prod.snd =
        (((κSeq k x).map Prod.snd).map Prod.fst).prod (((κSeq k x).map Prod.snd).map Prod.snd))
    (hunif : ∀ g : C(Y, ℝ), ∃ (αSeq : ℕ → C(X, ℝ)) (α : C(X, ℝ)),
      (∀ k : ℕ, (fun x ↦ αSeq k x) =ᵐ[((μSeq k : Measure (X × Y × Z)).map Prod.fst)]
        fun x ↦ ∫ y, g y ∂(((κSeq k x).map Prod.snd).map Prod.fst)) ∧
      ((fun x ↦ α x) =ᵐ[((μ : Measure (X × Y × Z)).map Prod.fst)]
        fun x ↦ ∫ y, g y ∂(((κ x).map Prod.snd).map Prod.fst)) ∧
      TendstoUniformly (fun k x ↦ αSeq k x) α atTop) :
    ∀ᵐ x ∂((μ : Measure (X × Y × Z)).map Prod.fst),
      (κ x).map Prod.snd =
        (((κ x).map Prod.snd).map Prod.fst).prod (((κ x).map Prod.snd).map Prod.snd) := by
  refine ae_map_snd_eq_prod_of_tendsto_rhs hlim hκSeq hκ hprod fun f g h ↦ ?_
  obtain ⟨αSeq, α, hαSeq_ae, hα_ae, hα_unif⟩ := hunif g
  have h_eq_k (k : ℕ) :
      ∫ w, (∫ y, g y ∂(((κSeq k w.1).map Prod.snd).map Prod.fst)) * f w.1 * h w.2.2
          ∂(μSeq k : Measure (X × Y × Z)) =
        ∫ w, αSeq k w.1 * f w.1 * h w.2.2 ∂(μSeq k : Measure (X × Y × Z)) :=
    integral_congr_ae ((ae_comp_of_ae_map measurable_fst (hαSeq_ae k)).symm.mono
      fun _ hw ↦ by dsimp only at hw ⊢; rw [hw])
  have h_eq_lim :
      ∫ w, (∫ y, g y ∂(((κ w.1).map Prod.snd).map Prod.fst)) * f w.1 * h w.2.2
          ∂(μ : Measure (X × Y × Z)) =
        ∫ w, α w.1 * f w.1 * h w.2.2 ∂(μ : Measure (X × Y × Z)) :=
    integral_congr_ae ((ae_comp_of_ae_map measurable_fst hα_ae).symm.mono
      fun _ hw ↦ by dsimp only at hw ⊢; rw [hw])
  simp_rw [h_eq_k, h_eq_lim]
  let β : C(X × Y × Z, ℝ) := ⟨fun w ↦ α w.1 * f w.1 * h w.2.2, by fun_prop⟩
  have hβ_lim := ((ProbabilityMeasure.continuous_integral_continuousMap β).tendsto μ).comp hlim
  have h_diff_zero : Tendsto (fun k : ℕ ↦
      ∫ w, αSeq k w.1 * f w.1 * h w.2.2 ∂(μSeq k : Measure (X × Y × Z)) -
        ∫ w, β w ∂(μSeq k : Measure (X × Y × Z))) atTop (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    have h_denom : 0 < ‖f‖ * ‖h‖ + 1 := by positivity
    let δ : ℝ := ε / (‖f‖ * ‖h‖ + 1)
    have hδ : 0 < δ := div_pos hε h_denom
    filter_upwards [Metric.tendstoUniformly_iff.mp hα_unif δ hδ] with k hk
    rw [Real.dist_0_eq_abs, ← Real.norm_eq_abs]
    let βk : C(X × Y × Z, ℝ) := ⟨fun w ↦ αSeq k w.1 * f w.1 * h w.2.2, by fun_prop⟩
    change ‖∫ w, βk w ∂(μSeq k : Measure (X × Y × Z)) -
        ∫ w, β w ∂(μSeq k : Measure (X × Y × Z))‖ < ε
    rw [← integral_sub (integrable_continuousMap_of_compact βk _)
      (integrable_continuousMap_of_compact β _)]
    have h_pt (w : X × Y × Z) : ‖βk w - β w‖ ≤ δ * (‖f‖ * ‖h‖) := by
      change ‖αSeq k w.1 * f w.1 * h w.2.2 - α w.1 * f w.1 * h w.2.2‖ ≤ _
      rw [show αSeq k w.1 * f w.1 * h w.2.2 - α w.1 * f w.1 * h w.2.2 =
          (αSeq k w.1 - α w.1) * (f w.1 * h w.2.2) by ring, norm_mul, norm_mul]
      have h_dist : ‖αSeq k w.1 - α w.1‖ ≤ δ := by
        rw [← dist_eq_norm, dist_comm]
        exact (hk w.1).le
      exact mul_le_mul h_dist (mul_le_mul (f.norm_coe_le_norm w.1) (h.norm_coe_le_norm w.2.2)
        (norm_nonneg _) (norm_nonneg f)) (by positivity) hδ.le
    calc ‖∫ w, (βk w - β w) ∂(μSeq k : Measure (X × Y × Z))‖
      _ ≤ (δ * (‖f‖ * ‖h‖)) * (μSeq k : Measure (X × Y × Z)).real Set.univ :=
          norm_integral_le_of_norm_le_const (Eventually.of_forall h_pt)
      _ = δ * (‖f‖ * ‖h‖) := by simp [measureReal_def, measure_univ]
      _ < δ * (‖f‖ * ‖h‖ + 1) := mul_lt_mul_of_pos_left (lt_add_one _) hδ
      _ = ε := div_mul_cancel₀ ε h_denom.ne'
  simpa [β] using h_diff_zero.add hβ_lim

/-- `HasProductDisintegration` formulation of Condition 1 of weak-$*$ limits of product
disintegrations. -/
theorem hasProductDisintegration_of_tendsto_of_tendstoUniformly
    {μSeq : ℕ → ProbabilityMeasure (X × Y × Z)} {μ : ProbabilityMeasure (X × Y × Z)}
    (hlim : Tendsto μSeq atTop (𝓝 μ))
    {NSeq : ℕ → Set X} {κSeq : ℕ → Kernel X (X × Y × Z)}
    (hκSeq : ∀ k : ℕ, IsFiberwiseDisintegration Prod.fst (μSeq k : Measure (X × Y × Z))
      (NSeq k) (κSeq k))
    {N : Set X} {κ : Kernel X (X × Y × Z)}
    (hκ : IsFiberwiseDisintegration Prod.fst (μ : Measure (X × Y × Z)) N κ)
    (hprod : ∀ k : ℕ, HasProductDisintegration (μSeq k : Measure (X × Y × Z)))
    (hunif : ∀ g : C(Y, ℝ), ∃ (αSeq : ℕ → C(X, ℝ)) (α : C(X, ℝ)),
      (∀ k : ℕ, (fun x ↦ αSeq k x) =ᵐ[((μSeq k : Measure (X × Y × Z)).map Prod.fst)]
        fun x ↦ ∫ y, g y ∂(((κSeq k x).map Prod.snd).map Prod.fst)) ∧
      ((fun x ↦ α x) =ᵐ[((μ : Measure (X × Y × Z)).map Prod.fst)]
        fun x ↦ ∫ y, g y ∂(((κ x).map Prod.snd).map Prod.fst)) ∧
      TendstoUniformly (fun k x ↦ αSeq k x) α atTop) :
    HasProductDisintegration (μ : Measure (X × Y × Z)) :=
  hκ.hasProductDisintegration_iff.mpr
    (ae_map_snd_eq_prod_of_tendsto_of_tendstoUniformly hlim hκSeq hκ
      (fun k ↦ (hκSeq k).hasProductDisintegration_iff.mp (hprod k)) hunif)

/-- **Weak-$*$ limit of measures with product disintegrations (Condition 2: uniformly bounded
base-marginal domination and pointwise $Y$-marginal convergence)**: if $\mu_k \to \mu$ weakly-$*$ in
`MeasureTheory.ProbabilityMeasure` $(X \times Y \times Z)$, each $\mu_k$ has product disintegrations
along $\mathrm{Prod.fst}$, $(\mathrm{Prod.fst})_* \mu_k \le C \cdot (\mathrm{Prod.fst})_* \mu$ for
all $k \in \mathbb{N}$, and for every $g \in C(Y, \mathbb{R})$ and
$((\mathrm{Prod.fst})_* \mu)$-a.e. $x \in X$ the $Y$-marginal conditional integrals converge to
that of $\kappa(x)$, then $(\kappa(x))_* \mathrm{Prod.snd}$ is a product measure for
$((\mathrm{Prod.fst})_* \mu)$-almost every $x \in X$. -/
theorem ae_map_snd_eq_prod_of_tendsto_of_map_fst_le_smul
    {μSeq : ℕ → ProbabilityMeasure (X × Y × Z)} {μ : ProbabilityMeasure (X × Y × Z)}
    (hlim : Tendsto μSeq atTop (𝓝 μ))
    {NSeq : ℕ → Set X} {κSeq : ℕ → Kernel X (X × Y × Z)}
    (hκSeq : ∀ k : ℕ, IsFiberwiseDisintegration Prod.fst (μSeq k : Measure (X × Y × Z))
      (NSeq k) (κSeq k))
    {N : Set X} {κ : Kernel X (X × Y × Z)}
    (hκ : IsFiberwiseDisintegration Prod.fst (μ : Measure (X × Y × Z)) N κ)
    (hprod : ∀ k : ℕ, ∀ᵐ x ∂((μSeq k : Measure (X × Y × Z)).map Prod.fst),
      (κSeq k x).map Prod.snd =
        (((κSeq k x).map Prod.snd).map Prod.fst).prod (((κSeq k x).map Prod.snd).map Prod.snd))
    {C : ℝ≥0}
    (hdom : ∀ k : ℕ, (μSeq k : Measure (X × Y × Z)).map Prod.fst ≤
      (C : ℝ≥0∞) • (μ : Measure (X × Y × Z)).map Prod.fst)
    (hconv : ∀ g : C(Y, ℝ), ∀ᵐ x ∂((μ : Measure (X × Y × Z)).map Prod.fst),
      Tendsto (fun k : ℕ ↦ ∫ y, g y ∂(((κSeq k x).map Prod.snd).map Prod.fst)) atTop
        (𝓝 (∫ y, g y ∂(((κ x).map Prod.snd).map Prod.fst)))) :
    ∀ᵐ x ∂((μ : Measure (X × Y × Z)).map Prod.fst),
      (κ x).map Prod.snd =
        (((κ x).map Prod.snd).map Prod.fst).prod (((κ x).map Prod.snd).map Prod.snd) := by
  refine ae_map_snd_eq_prod_of_tendsto_rhs hlim hκSeq hκ hprod fun f g h ↦ ?_
  let ν : Measure X := (μ : Measure (X × Y × Z)).map Prod.fst
  have : IsProbabilityMeasure ν := inferInstance
  have : IsFiniteMeasure ((C : ℝ≥0∞) • ν) :=
    ⟨by simp [smul_apply, measure_univ, ENNReal.coe_lt_top]⟩
  let αk : ℕ → X → ℝ := fun k x ↦ ∫ y, g y ∂(((κSeq k x).map Prod.snd).map Prod.fst)
  let α : X → ℝ := fun x ↦ ∫ y, g y ∂(((κ x).map Prod.snd).map Prod.fst)
  have hαk_sm (k : ℕ) : StronglyMeasurable (αk k) :=
    stronglyMeasurable_integral_map_snd_fst (κSeq k) g
  have hα_sm : StronglyMeasurable α := stronglyMeasurable_integral_map_snd_fst κ g
  have hαk_bdd (k : ℕ) (x : X) : ‖αk k x‖ ≤ ‖g‖ := norm_integral_map_snd_fst_le (hκSeq k) g x
  have hα_bdd (x : X) : ‖α x‖ ≤ ‖g‖ := norm_integral_map_snd_fst_le hκ g x
  have h_prod_int (u : X → ℝ) {B : ℝ} (hB : 0 ≤ B) (hu : StronglyMeasurable u)
      (hu_b : ∀ x, ‖u x‖ ≤ B) (m : Measure (X × Y × Z)) [IsFiniteMeasure m] :
      Integrable (fun w : X × Y × Z ↦ u w.1 * f w.1 * h w.2.2) m :=
    Integrable.of_bound
      ((((hu.comp_measurable measurable_fst).mul
        (f.continuous.comp continuous_fst).stronglyMeasurable).mul
        (h.continuous.comp
          (continuous_snd.comp continuous_snd)).stronglyMeasurable).aestronglyMeasurable)
      (B * ‖f‖ * ‖h‖) (Eventually.of_forall fun w ↦ by
        rw [norm_mul, norm_mul]
        exact mul_le_mul (mul_le_mul (hu_b w.1) (f.norm_coe_le_norm w.1) (norm_nonneg _) hB)
          (h.norm_coe_le_norm w.2.2) (norm_nonneg _) (by positivity))
  have h_dom_sub (k : ℕ) {u v : X → ℝ} {M : ℝ} (hu : StronglyMeasurable u)
      (hv : StronglyMeasurable v) (hM : ∀ x, ‖u x - v x‖ ≤ M)
      (hu_i : Integrable (fun w : X × Y × Z ↦ u w.1 * f w.1 * h w.2.2) (μSeq k : Measure _))
      (hv_i : Integrable (fun w : X × Y × Z ↦ v w.1 * f w.1 * h w.2.2) (μSeq k : Measure _)) :
      ‖∫ w, u w.1 * f w.1 * h w.2.2 ∂(μSeq k : Measure (X × Y × Z)) -
          ∫ w, v w.1 * f w.1 * h w.2.2 ∂(μSeq k : Measure (X × Y × Z))‖ ≤
        (‖f‖ * ‖h‖ * (C : ℝ)) * ∫ x, ‖u x - v x‖ ∂ν := by
    rw [← integral_sub hu_i hv_i]
    have h_smul_int : Integrable (fun x : X ↦ ‖u x - v x‖) ((C : ℝ≥0∞) • ν) :=
      Integrable.of_bound (hu.sub hv).norm.aestronglyMeasurable M
        (Eventually.of_forall fun x ↦ by simpa using hM x)
    calc ‖∫ w : X × Y × Z, (u w.1 * f w.1 * h w.2.2 - v w.1 * f w.1 * h w.2.2)
            ∂(μSeq k : Measure _)‖
      _ ≤ ‖f‖ * ‖h‖ * ∫ x, ‖u x - v x‖ ∂((μSeq k : Measure (X × Y × Z)).map Prod.fst) :=
          norm_integral_mul_fst_snd_sub_le _ hu hv hM f h
      _ ≤ ‖f‖ * ‖h‖ * ∫ x, ‖u x - v x‖ ∂((C : ℝ≥0∞) • ν) :=
          mul_le_mul_of_nonneg_left
            (integral_mono_measure (hdom k) (Eventually.of_forall fun _ ↦ norm_nonneg _) h_smul_int)
            (by positivity)
      _ = (‖f‖ * ‖h‖ * (C : ℝ)) * ∫ x, ‖u x - v x‖ ∂ν := by simp [NNReal.smul_def]; ring
  have h_l1_lim : Tendsto (fun k : ℕ ↦ ∫ x, ‖αk k x - α x‖ ∂ν) atTop (𝓝 0) := by
    simpa using tendsto_integral_of_dominated_convergence (μ := ν)
      (F := fun k x ↦ ‖αk k x - α x‖) (f := fun _ ↦ (0 : ℝ)) (bound := fun _ : X ↦ 2 * ‖g‖)
      (fun k ↦ ((hαk_sm k).sub hα_sm).norm.aestronglyMeasurable) (integrable_const _)
      (fun k ↦ Eventually.of_forall fun x ↦ by
        rw [Real.norm_of_nonneg (norm_nonneg _)]
        exact (norm_sub_le _ _).trans
          ((add_le_add (hαk_bdd k x) (hα_bdd x)).trans_eq (two_mul ‖g‖).symm))
      ((hconv g).mono fun x hx ↦ by
        simpa [αk, α, sub_self] using (hx.sub_const (α x)).norm)
  have h_term1 : Tendsto (fun k : ℕ ↦
      ∫ w, αk k w.1 * f w.1 * h w.2.2 ∂(μSeq k : Measure (X × Y × Z)) -
        ∫ w, α w.1 * f w.1 * h w.2.2 ∂(μSeq k : Measure (X × Y × Z))) atTop (𝓝 0) :=
    squeeze_zero_norm (a := fun k ↦ (‖f‖ * ‖h‖ * (C : ℝ)) * ∫ x, ‖αk k x - α x‖ ∂ν)
      (fun k ↦ h_dom_sub k (hαk_sm k) hα_sm
        (fun x ↦ (norm_sub_le _ _).trans
          ((add_le_add (hαk_bdd k x) (hα_bdd x)).trans_eq (two_mul ‖g‖).symm))
        (h_prod_int (αk k) (norm_nonneg g) (hαk_sm k) (hαk_bdd k) _)
        (h_prod_int α (norm_nonneg g) hα_sm hα_bdd _))
      (by simpa using h_l1_lim.const_mul (‖f‖ * ‖h‖ * (C : ℝ)))
  have h_term2 : Tendsto (fun k : ℕ ↦
      ∫ w, α w.1 * f w.1 * h w.2.2 ∂(μSeq k : Measure (X × Y × Z))) atTop
        (𝓝 (∫ w, α w.1 * f w.1 * h w.2.2 ∂(μ : Measure (X × Y × Z)))) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    have h_denom : 0 < ‖f‖ * ‖h‖ * ((C : ℝ) + 1) + 1 := by positivity
    let δ : ℝ := (ε / 2) / (‖f‖ * ‖h‖ * ((C : ℝ) + 1) + 1)
    have hδ : 0 < δ := div_pos (half_pos hε) h_denom
    have hα_int_ν : Integrable α ν :=
      Integrable.of_bound hα_sm.aestronglyMeasurable ‖g‖ (Eventually.of_forall hα_bdd)
    obtain ⟨αTilde, hαTilde_approx, -⟩ :=
      hα_int_ν.exists_boundedContinuous_integral_sub_le hδ
    let βTilde : C(X × Y × Z, ℝ) := ⟨fun w ↦ αTilde w.1 * f w.1 * h w.2.2, by fun_prop⟩
    have hβTilde_lim :=
      ((ProbabilityMeasure.continuous_integral_continuousMap βTilde).tendsto μ).comp hlim
    filter_upwards [Metric.tendsto_nhds.mp hβTilde_lim (ε / 2) (half_pos hε)] with k hk
    rw [dist_eq_norm] at hk ⊢
    have h_tilde_bdd (x : X) : ‖α x - αTilde x‖ ≤ ‖g‖ + ‖αTilde‖ :=
      (norm_sub_le _ _).trans (add_le_add (hα_bdd x) (αTilde.norm_coe_le_norm x))
    have h_tilde_sm : StronglyMeasurable (fun x : X ↦ αTilde x) :=
      αTilde.continuous.stronglyMeasurable
    let d₁ : ℝ := ∫ w, α w.1 * f w.1 * h w.2.2 ∂(μSeq k : Measure (X × Y × Z)) -
      ∫ w, βTilde w ∂(μSeq k : Measure (X × Y × Z))
    let d₂ : ℝ := ∫ w, βTilde w ∂(μ : Measure (X × Y × Z)) -
      ∫ w, α w.1 * f w.1 * h w.2.2 ∂(μ : Measure (X × Y × Z))
    let d₃ : ℝ := ∫ w, βTilde w ∂(μSeq k : Measure (X × Y × Z)) -
      ∫ w, βTilde w ∂(μ : Measure (X × Y × Z))
    have h_err_k : ‖d₁‖ ≤ (‖f‖ * ‖h‖ * (C : ℝ)) * δ :=
      (h_dom_sub k hα_sm h_tilde_sm h_tilde_bdd
        (h_prod_int α (norm_nonneg g) hα_sm hα_bdd _)
        (integrable_continuousMap_of_compact βTilde _)).trans
        (mul_le_mul_of_nonneg_left hαTilde_approx (by positivity))
    have h_err_μ : ‖d₂‖ ≤ (‖f‖ * ‖h‖) * δ := by
      dsimp only [d₂]
      rw [norm_sub_rev, ← integral_sub (h_prod_int α (norm_nonneg g) hα_sm hα_bdd _)
        (integrable_continuousMap_of_compact βTilde _)]
      exact (norm_integral_mul_fst_snd_sub_le _ hα_sm h_tilde_sm h_tilde_bdd f h).trans
        (mul_le_mul_of_nonneg_left hαTilde_approx (by positivity))
    have h_sum_lt : (‖f‖ * ‖h‖ * (C : ℝ)) * δ + (‖f‖ * ‖h‖) * δ < ε / 2 := by
      calc (‖f‖ * ‖h‖ * (C : ℝ)) * δ + (‖f‖ * ‖h‖) * δ
        _ = (‖f‖ * ‖h‖ * ((C : ℝ) + 1)) * δ := by ring
        _ < (‖f‖ * ‖h‖ * ((C : ℝ) + 1) + 1) * δ := mul_lt_mul_of_pos_right (lt_add_one _) hδ
        _ = ε / 2 := mul_div_cancel₀ (ε / 2) h_denom.ne'
    rw [show ∫ w, α w.1 * f w.1 * h w.2.2 ∂(μSeq k : Measure (X × Y × Z)) -
        ∫ w, α w.1 * f w.1 * h w.2.2 ∂(μ : Measure (X × Y × Z)) = d₁ + d₂ + d₃ by
      dsimp only [d₁, d₂, d₃]; ring]
    calc ‖d₁ + d₂ + d₃‖ ≤ ‖d₁‖ + ‖d₂‖ + ‖d₃‖ :=
          (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
      _ ≤ (‖f‖ * ‖h‖ * (C : ℝ)) * δ + (‖f‖ * ‖h‖) * δ + ‖d₃‖ :=
          add_le_add (add_le_add h_err_k h_err_μ) le_rfl
      _ < ε / 2 + ε / 2 := add_lt_add h_sum_lt hk
      _ = ε := add_halves ε
  simpa using h_term1.add h_term2

/-- Simultaneous almost-everywhere quantifier variant of
`MeasureTheory.ae_map_snd_eq_prod_of_tendsto_of_map_fst_le_smul`: if for
$((\mathrm{Prod.fst})_* \mu)$-almost every $x \in X$ and every $g \in C(Y, \mathbb{R})$ the
$Y$-marginal conditional integrals converge under bounded base-marginal domination, then
$(\kappa(x))_* \mathrm{Prod.snd}$ is a product measure for $((\mathrm{Prod.fst})_* \mu)$-almost
every $x \in X$. -/
theorem ae_map_snd_eq_prod_of_tendsto_of_ae_forall_tendsto
    {μSeq : ℕ → ProbabilityMeasure (X × Y × Z)} {μ : ProbabilityMeasure (X × Y × Z)}
    (hlim : Tendsto μSeq atTop (𝓝 μ))
    {NSeq : ℕ → Set X} {κSeq : ℕ → Kernel X (X × Y × Z)}
    (hκSeq : ∀ k : ℕ, IsFiberwiseDisintegration Prod.fst (μSeq k : Measure (X × Y × Z))
      (NSeq k) (κSeq k))
    {N : Set X} {κ : Kernel X (X × Y × Z)}
    (hκ : IsFiberwiseDisintegration Prod.fst (μ : Measure (X × Y × Z)) N κ)
    (hprod : ∀ k : ℕ, ∀ᵐ x ∂((μSeq k : Measure (X × Y × Z)).map Prod.fst),
      (κSeq k x).map Prod.snd =
        (((κSeq k x).map Prod.snd).map Prod.fst).prod (((κSeq k x).map Prod.snd).map Prod.snd))
    {C : ℝ≥0}
    (hdom : ∀ k : ℕ, (μSeq k : Measure (X × Y × Z)).map Prod.fst ≤
      (C : ℝ≥0∞) • (μ : Measure (X × Y × Z)).map Prod.fst)
    (hconv : ∀ᵐ x ∂((μ : Measure (X × Y × Z)).map Prod.fst), ∀ g : C(Y, ℝ),
      Tendsto (fun k : ℕ ↦ ∫ y, g y ∂(((κSeq k x).map Prod.snd).map Prod.fst)) atTop
        (𝓝 (∫ y, g y ∂(((κ x).map Prod.snd).map Prod.fst)))) :
    ∀ᵐ x ∂((μ : Measure (X × Y × Z)).map Prod.fst),
      (κ x).map Prod.snd =
        (((κ x).map Prod.snd).map Prod.fst).prod (((κ x).map Prod.snd).map Prod.snd) :=
  ae_map_snd_eq_prod_of_tendsto_of_map_fst_le_smul hlim hκSeq hκ hprod hdom
    fun g ↦ hconv.mono fun _ hx ↦ hx g

/-- `HasProductDisintegration` formulation of Condition 2 of weak-$*$ limits of product
disintegrations. -/
theorem hasProductDisintegration_of_tendsto_of_map_fst_le_smul
    {μSeq : ℕ → ProbabilityMeasure (X × Y × Z)} {μ : ProbabilityMeasure (X × Y × Z)}
    (hlim : Tendsto μSeq atTop (𝓝 μ))
    {NSeq : ℕ → Set X} {κSeq : ℕ → Kernel X (X × Y × Z)}
    (hκSeq : ∀ k : ℕ, IsFiberwiseDisintegration Prod.fst (μSeq k : Measure (X × Y × Z))
      (NSeq k) (κSeq k))
    {N : Set X} {κ : Kernel X (X × Y × Z)}
    (hκ : IsFiberwiseDisintegration Prod.fst (μ : Measure (X × Y × Z)) N κ)
    (hprod : ∀ k : ℕ, HasProductDisintegration (μSeq k : Measure (X × Y × Z)))
    {C : ℝ≥0}
    (hdom : ∀ k : ℕ, (μSeq k : Measure (X × Y × Z)).map Prod.fst ≤
      (C : ℝ≥0∞) • (μ : Measure (X × Y × Z)).map Prod.fst)
    (hconv : ∀ g : C(Y, ℝ), ∀ᵐ x ∂((μ : Measure (X × Y × Z)).map Prod.fst),
      Tendsto (fun k : ℕ ↦ ∫ y, g y ∂(((κSeq k x).map Prod.snd).map Prod.fst)) atTop
        (𝓝 (∫ y, g y ∂(((κ x).map Prod.snd).map Prod.fst)))) :
    HasProductDisintegration (μ : Measure (X × Y × Z)) :=
  hκ.hasProductDisintegration_iff.mpr
    (ae_map_snd_eq_prod_of_tendsto_of_map_fst_le_smul hlim hκSeq hκ
      (fun k ↦ (hκSeq k).hasProductDisintegration_iff.mp (hprod k)) hdom hconv)

end WeakLimits

end ProductDisintegration

section Witnesses

/-- Uniform Borel probability measure
$\frac{1}{2}(\delta_{\mathrm{false}} + \delta_{\mathrm{true}})$ on `Bool`. -/
noncomputable def boolUniform : Measure Bool :=
  (2⁻¹ : ℝ≥0∞) • (Measure.dirac false + Measure.dirac true)

/-- Definitional unfolding of `MeasureTheory.boolUniform`. -/
lemma boolUniform_def :
    boolUniform = (2⁻¹ : ℝ≥0∞) • (Measure.dirac false + Measure.dirac true) := rfl

/-- Singleton evaluation of `MeasureTheory.boolUniform`. -/
@[simp, grind =]
lemma boolUniform_singleton (b : Bool) : boolUniform {b} = 2⁻¹ := by
  rw [boolUniform_def]
  cases b <;> simp

/-- `MeasureTheory.boolUniform` is a probability measure on `Bool`. -/
instance isProbabilityMeasure_boolUniform : IsProbabilityMeasure boolUniform where
  measure_univ := by
    rw [boolUniform_def]
    simp only [smul_apply, add_apply, Measure.dirac_apply_of_mem (mem_univ _), smul_eq_mul]
    rw [show (1 : ℝ≥0∞) + 1 = 2 by norm_num]
    exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)

/-- Uniform product probability measure $\lambda_{\mathrm{Bool}} \otimes \lambda_{\mathrm{Bool}}$
on `Bool × Bool`. -/
noncomputable def boolUniformProd : Measure (Bool × Bool) :=
  boolUniform.prod boolUniform

/-- Definitional unfolding of `MeasureTheory.boolUniformProd`. -/
lemma boolUniformProd_def : boolUniformProd = boolUniform.prod boolUniform := rfl

/-- `MeasureTheory.boolUniformProd` is a probability measure on `Bool × Bool`. -/
instance isProbabilityMeasure_boolUniformProd : IsProbabilityMeasure boolUniformProd := by
  rw [boolUniformProd_def]
  infer_instance

/-- Positive witness on `Bool × Bool`: the uniform product measure equals the product of its
coordinate marginals. -/
theorem boolUniformProd_eq_map_fst_prod_map_snd :
    boolUniformProd = (boolUniformProd.map Prod.fst).prod (boolUniformProd.map Prod.snd) :=
  (measure_eq_map_fst_prod_map_snd_iff_exists_prod boolUniformProd).mpr
    ⟨boolUniform, boolUniform, inferInstance, inferInstance, boolUniformProd_def⟩

/-- Diagonal probability measure $\frac{1}{2}(\delta_{(\mathrm{false}, \mathrm{false})} +
\delta_{(\mathrm{true}, \mathrm{true})})$ on `Bool × Bool`. -/
noncomputable def boolDiagMeasure : Measure (Bool × Bool) :=
  (2⁻¹ : ℝ≥0∞) • (Measure.dirac (false, false) + Measure.dirac (true, true))

/-- Definitional unfolding of `MeasureTheory.boolDiagMeasure`. -/
lemma boolDiagMeasure_def :
    boolDiagMeasure =
      (2⁻¹ : ℝ≥0∞) • (Measure.dirac (false, false) + Measure.dirac (true, true)) := rfl

/-- `MeasureTheory.boolDiagMeasure` is a probability measure on `Bool × Bool`. -/
instance isProbabilityMeasure_boolDiagMeasure : IsProbabilityMeasure boolDiagMeasure where
  measure_univ := by
    rw [boolDiagMeasure_def]
    simp only [smul_apply, add_apply, Measure.dirac_apply_of_mem (mem_univ _), smul_eq_mul]
    rw [show (1 : ℝ≥0∞) + 1 = 2 by norm_num]
    exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)

/-- First marginal of `MeasureTheory.boolDiagMeasure` equals `MeasureTheory.boolUniform`. -/
@[simp, grind =]
lemma map_fst_boolDiagMeasure : boolDiagMeasure.map Prod.fst = boolUniform := by
  rw [boolDiagMeasure_def, boolUniform_def, Measure.map_smul _ measurable_fst.aemeasurable,
    Measure.map_add _ _ measurable_fst, Measure.map_dirac' measurable_fst,
    Measure.map_dirac' measurable_fst]

/-- Second marginal of `MeasureTheory.boolDiagMeasure` equals `MeasureTheory.boolUniform`. -/
@[simp, grind =]
lemma map_snd_boolDiagMeasure : boolDiagMeasure.map Prod.snd = boolUniform := by
  rw [boolDiagMeasure_def, boolUniform_def, Measure.map_smul _ measurable_snd.aemeasurable,
    Measure.map_add _ _ measurable_snd, Measure.map_dirac' measurable_snd,
    Measure.map_dirac' measurable_snd]

/-- Negative witness on `Bool × Bool`: `MeasureTheory.boolDiagMeasure` is not equal to the product
of its marginals. -/
theorem boolDiagMeasure_ne_map_fst_prod_map_snd :
    boolDiagMeasure ≠ (boolDiagMeasure.map Prod.fst).prod (boolDiagMeasure.map Prod.snd) := by
  intro h_eq
  have h_eval := congrArg (fun m : Measure (Bool × Bool) ↦ m {(true, true)}) h_eq
  have h_lhs : boolDiagMeasure {(true, true)} = 2⁻¹ := by
    rw [boolDiagMeasure_def]
    simp
  have h_rhs : ((boolDiagMeasure.map Prod.fst).prod (boolDiagMeasure.map Prod.snd))
      {(true, true)} = 2⁻¹ * 2⁻¹ := by
    rw [map_fst_boolDiagMeasure, map_snd_boolDiagMeasure,
      show ({(true, true)} : Set (Bool × Bool)) = {true} ×ˢ {true} by ext ⟨a, b⟩; simp,
      Measure.prod_prod, boolUniform_singleton]
  rw [h_lhs, h_rhs] at h_eval
  have h_real := congrArg ENNReal.toReal h_eval
  norm_num at h_real

/-- Uniform three-fold product probability measure on `Bool × Bool × Bool`. -/
noncomputable def boolUniformCube : Measure (Bool × Bool × Bool) :=
  boolUniform.prod boolUniformProd

/-- Definitional unfolding of `MeasureTheory.boolUniformCube`. -/
lemma boolUniformCube_def : boolUniformCube = boolUniform.prod boolUniformProd := rfl

/-- `MeasureTheory.boolUniformCube` is a probability measure on `Bool × Bool × Bool`. -/
instance isProbabilityMeasure_boolUniformCube : IsProbabilityMeasure boolUniformCube := by
  rw [boolUniformCube_def]
  infer_instance

/-- Positive witness on `Bool × Bool × Bool`: `MeasureTheory.boolUniformCube` satisfies
`MeasureTheory.HasProductDisintegration`. -/
theorem hasProductDisintegration_boolUniformCube : HasProductDisintegration boolUniformCube := by
  rw [boolUniformCube_def, boolUniformProd_def]
  exact hasProductDisintegration_prod boolUniform boolUniform boolUniform

/-- Probability measure $\lambda_{\mathrm{Bool}} \otimes \Delta_{\mathrm{Bool}}$ on
`Bool × Bool × Bool` whose conditional fibers are diagonal measures. -/
noncomputable def boolFiberDiagMeasure : Measure (Bool × Bool × Bool) :=
  boolUniform.prod boolDiagMeasure

/-- Definitional unfolding of `MeasureTheory.boolFiberDiagMeasure`. -/
lemma boolFiberDiagMeasure_def : boolFiberDiagMeasure = boolUniform.prod boolDiagMeasure := rfl

/-- `MeasureTheory.boolFiberDiagMeasure` is a probability measure on `Bool × Bool × Bool`. -/
instance isProbabilityMeasure_boolFiberDiagMeasure : IsProbabilityMeasure boolFiberDiagMeasure := by
  rw [boolFiberDiagMeasure_def]
  infer_instance

/-- Negative witness on `Bool × Bool × Bool`: `MeasureTheory.boolFiberDiagMeasure` does not satisfy
`MeasureTheory.HasProductDisintegration`. -/
theorem not_hasProductDisintegration_boolFiberDiagMeasure :
    ¬ HasProductDisintegration boolFiberDiagMeasure := by
  rw [boolFiberDiagMeasure_def,
    (isFiberwiseDisintegration_fst_prod boolUniform boolDiagMeasure).hasProductDisintegration_iff,
    Measure.map_fst_prod, measure_univ, one_smul]
  intro h_ae
  have h_false : ¬ ∀ᵐ _ : Bool ∂boolUniform, False := by
    simp [IsProbabilityMeasure.ne_zero]
  refine h_false (h_ae.mono fun x hx ↦ ?_)
  rw [Kernel.prod_apply, Kernel.id_apply, Kernel.const_apply,
    Measure.map_snd_prod, measure_univ, one_smul] at hx
  exact boolDiagMeasure_ne_map_fst_prod_map_snd hx

/-- Indicator point $x_{k, b} \in \mathbb{N} \to \mathrm{Bool}$ setting coordinate $2k + b$ to
`true` and all other coordinates to `false`. -/
def cantorSplitPt (k : ℕ) (b : Bool) : ℕ → Bool :=
  fun n ↦ decide (n = 2 * k + b.toNat)

/-- Definitional unfolding of `MeasureTheory.cantorSplitPt`. -/
lemma cantorSplitPt_def (k : ℕ) (b : Bool) :
    cantorSplitPt k b = fun n ↦ decide (n = 2 * k + b.toNat) := rfl

/-- Coordinate evaluation of `MeasureTheory.cantorSplitPt`. -/
@[simp, grind =]
lemma cantorSplitPt_apply (k : ℕ) (b : Bool) (n : ℕ) :
    cantorSplitPt k b n = decide (n = 2 * k + b.toNat) := rfl

/-- Sequence of probability measures $\frac{1}{2}\delta_{(x_{k, 0}, (0, 0))} +
\frac{1}{2}\delta_{(x_{k, 1}, (1, 1))}$ on $(\mathbb{N} \to \mathrm{Bool}) \times \mathrm{Bool}
\times \mathrm{Bool}$ witnessing failure of unconditional weak-$*$ closure for
`MeasureTheory.HasProductDisintegration`. -/
noncomputable def cantorSplitMeasure (k : ℕ) : Measure ((ℕ → Bool) × Bool × Bool) :=
  (2⁻¹ : ℝ≥0∞) • (Measure.dirac (cantorSplitPt k false, (false, false)) +
    Measure.dirac (cantorSplitPt k true, (true, true)))

/-- Definitional unfolding of `MeasureTheory.cantorSplitMeasure`. -/
lemma cantorSplitMeasure_def (k : ℕ) :
    cantorSplitMeasure k =
      (2⁻¹ : ℝ≥0∞) • (Measure.dirac (cantorSplitPt k false, (false, false)) +
        Measure.dirac (cantorSplitPt k true, (true, true))) := rfl

/-- Each `MeasureTheory.cantorSplitMeasure` $k$ is a Borel probability measure. -/
instance isProbabilityMeasure_cantorSplitMeasure (k : ℕ) :
    IsProbabilityMeasure (cantorSplitMeasure k) where
  measure_univ := by
    rw [cantorSplitMeasure_def]
    simp only [smul_apply, add_apply, Measure.dirac_apply_of_mem (mem_univ _), smul_eq_mul]
    rw [show (1 : ℝ≥0∞) + 1 = 2 by norm_num]
    exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)

/-- Every `MeasureTheory.cantorSplitMeasure` $k$ satisfies `MeasureTheory.HasProductDisintegration`
because its two base atoms $x_{k, \mathrm{false}} \ne x_{k, \mathrm{true}}$ carry pure Dirac product
fibers $\delta_{(\mathrm{false}, \mathrm{false})}$ and $\delta_{(\mathrm{true}, \mathrm{true})}$. -/
theorem hasProductDisintegration_cantorSplitMeasure (k : ℕ) :
    HasProductDisintegration (cantorSplitMeasure k) := by
  let x₀ : ℕ → Bool := cantorSplitPt k false
  let x₁ : ℕ → Bool := cantorSplitPt k true
  have hx_ne : x₀ ≠ x₁ := by
    intro h_eq
    have h_at := congrFun h_eq (2 * k)
    simp [x₀, x₁] at h_at
  have h_map_fst : (cantorSplitMeasure k).map Prod.fst =
      (2⁻¹ : ℝ≥0∞) • (Measure.dirac x₀ + Measure.dirac x₁) := by
    rw [cantorSplitMeasure_def, Measure.map_smul _ measurable_fst.aemeasurable,
      Measure.map_add _ _ measurable_fst, Measure.map_dirac' measurable_fst,
      Measure.map_dirac' measurable_fst]
  classical
  let κ' : Kernel (ℕ → Bool) ((ℕ → Bool) × Bool × Bool) :=
    Kernel.piecewise (measurableSet_singleton x₀)
      (Kernel.id ×ₖ Kernel.const (ℕ → Bool) (Measure.dirac (false, false)))
      (Kernel.id ×ₖ Kernel.const (ℕ → Bool) (Measure.dirac (true, true)))
  have hκ' : IsFiberwiseDisintegration Prod.fst (cantorSplitMeasure k) ∅ κ' := by
    rw [isFiberwiseDisintegration_iff]
    refine ⟨MeasurableSet.empty, measure_empty, fun _ hx ↦ absurd hx (notMem_empty _),
      fun x _ ↦ ?_, fun B hB ↦ ?_⟩
    · by_cases hx₀ : x = x₀
      · simp only [κ', Kernel.piecewise_apply, mem_singleton_iff, hx₀, ↓reduceIte,
          Kernel.prod_apply, Kernel.id_apply, Kernel.const_apply]
        refine ⟨inferInstance, inferInstance, inferInstance, ?_⟩
        have h_compl : ((Prod.fst : ((ℕ → Bool) × Bool × Bool) → (ℕ → Bool)) ⁻¹' {x₀})ᶜ =
            ({x₀} : Set (ℕ → Bool))ᶜ ×ˢ Set.univ := Set.ext fun _ ↦ by simp
        rw [h_compl, Measure.prod_prod, Measure.dirac_apply' x₀ (measurableSet_singleton x₀).compl]
        simp
      · simp only [κ', Kernel.piecewise_apply, mem_singleton_iff, hx₀, ↓reduceIte,
          Kernel.prod_apply, Kernel.id_apply, Kernel.const_apply]
        refine ⟨inferInstance, inferInstance, inferInstance, ?_⟩
        have h_compl : ((Prod.fst : ((ℕ → Bool) × Bool × Bool) → (ℕ → Bool)) ⁻¹' {x})ᶜ =
            ({x} : Set (ℕ → Bool))ᶜ ×ˢ Set.univ := Set.ext fun _ ↦ by simp
        rw [h_compl, Measure.prod_prod, Measure.dirac_apply' x (measurableSet_singleton x).compl]
        simp
    · rw [h_map_fst, lintegral_smul_measure, lintegral_add_measure,
        lintegral_dirac' _ (κ'.measurable_coe hB), lintegral_dirac' _ (κ'.measurable_coe hB)]
      have hκ'₀ : κ' x₀ = Measure.dirac (x₀, (false, false)) := by
        simp [κ', Kernel.piecewise_apply, Kernel.prod_apply, Kernel.id_apply,
          Measure.dirac_prod_dirac]
      have hκ'₁ : κ' x₁ = Measure.dirac (x₁, (true, true)) := by
        simp [κ', Kernel.piecewise_apply, hx_ne.symm, Kernel.prod_apply, Kernel.id_apply,
          Measure.dirac_prod_dirac]
      rw [hκ'₀, hκ'₁, cantorSplitMeasure_def, smul_apply, add_apply, smul_eq_mul]
  refine ⟨∅, κ', hκ', Eventually.of_forall fun x ↦ ?_⟩
  by_cases hx₀ : x = x₀
  · simp [κ', Kernel.piecewise_apply, hx₀, Kernel.prod_apply, Measure.map_snd_prod,
      Measure.map_dirac' measurable_fst, Measure.map_dirac' measurable_snd,
      Measure.dirac_prod_dirac]
  · simp [κ', Kernel.piecewise_apply, hx₀, Kernel.prod_apply, Measure.map_snd_prod,
      Measure.map_dirac' measurable_fst, Measure.map_dirac' measurable_snd,
      Measure.dirac_prod_dirac]

/-- Limit probability measure $\delta_{\mathbf{0}} \otimes \Delta_{\mathrm{Bool}}$ on
$(\mathbb{N} \to \mathrm{Bool}) \times \mathrm{Bool} \times \mathrm{Bool}$. -/
noncomputable def cantorLimitDiagMeasure : Measure ((ℕ → Bool) × Bool × Bool) :=
  (Measure.dirac (fun _ : ℕ ↦ false)).prod boolDiagMeasure

/-- Definitional unfolding of `MeasureTheory.cantorLimitDiagMeasure`. -/
lemma cantorLimitDiagMeasure_def :
    cantorLimitDiagMeasure = (Measure.dirac (fun _ : ℕ ↦ false)).prod boolDiagMeasure := rfl

/-- `MeasureTheory.cantorLimitDiagMeasure` is a Borel probability measure. -/
instance isProbabilityMeasure_cantorLimitDiagMeasure :
    IsProbabilityMeasure cantorLimitDiagMeasure := by
  rw [cantorLimitDiagMeasure_def]
  infer_instance

/-- `MeasureTheory.cantorLimitDiagMeasure` does not satisfy
`MeasureTheory.HasProductDisintegration`. -/
theorem not_hasProductDisintegration_cantorLimitDiagMeasure :
    ¬ HasProductDisintegration cantorLimitDiagMeasure := by
  let xInf : ℕ → Bool := fun _ ↦ false
  rw [cantorLimitDiagMeasure_def,
    (isFiberwiseDisintegration_fst_prod (Measure.dirac xInf)
       boolDiagMeasure).hasProductDisintegration_iff,
    Measure.map_fst_prod, measure_univ, one_smul]
  intro h_ae
  have h_false : ¬ ∀ᵐ _ : (ℕ → Bool) ∂Measure.dirac xInf, False := by
    simp
  refine h_false (h_ae.mono fun x hx ↦ ?_)
  rw [Kernel.prod_apply, Kernel.id_apply, Kernel.const_apply,
    Measure.map_snd_prod, measure_univ, one_smul] at hx
  exact boolDiagMeasure_ne_map_fst_prod_map_snd hx

/-- Hypothesis-sharpness witness for `MeasureTheory.HasProductDisintegration`: the sequence
`MeasureTheory.cantorSplitMeasure` converges weakly-$*$ in `MeasureTheory.ProbabilityMeasure` to
`MeasureTheory.cantorLimitDiagMeasure`, even though every term has product disintegrations and the
limit does not. -/
theorem tendsto_cantorSplitMeasure_cantorLimitDiagMeasure :
    Tendsto (fun k : ℕ ↦ (cantorSplitMeasure k).toProbabilityMeasure) atTop
      (𝓝 cantorLimitDiagMeasure.toProbabilityMeasure) := by
  have h_pt : ∀ b : Bool, Tendsto (fun k : ℕ ↦ cantorSplitPt k b) atTop
      (𝓝 (fun _ : ℕ ↦ false)) := fun b ↦ by
    rw [tendsto_pi_nhds]
    intro n
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Filter.eventually_gt_atTop n] with k hk
    have h_ne : n ≠ 2 * k + b.toNat := by omega
    simp [cantorSplitPt_apply, h_ne]
  rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]
  intro φ
  have h_int_k : ∀ k : ℕ, ∫ w, φ w ∂(cantorSplitMeasure k) =
      2⁻¹ * (φ (cantorSplitPt k false, (false, false)) +
        φ (cantorSplitPt k true, (true, true))) := fun k ↦ by
    rw [cantorSplitMeasure_def, integral_smul_measure,
      integral_add_measure (φ.integrable _) (φ.integrable _),
      integral_dirac, integral_dirac, ENNReal.toReal_inv, ENNReal.toReal_ofNat, smul_eq_mul]
  have h_int_lim : ∫ w, φ w ∂cantorLimitDiagMeasure =
      2⁻¹ * (φ ((fun _ : ℕ ↦ false), (false, false)) +
        φ ((fun _ : ℕ ↦ false), (true, true))) := by
    let xInf : ℕ → Bool := fun _ ↦ false
    have h_eq_meas : cantorLimitDiagMeasure =
        (2⁻¹ : ℝ≥0∞) • (Measure.dirac (xInf, (false, false)) +
          Measure.dirac (xInf, (true, true))) := by
      rw [cantorLimitDiagMeasure_def, Measure.dirac_prod, boolDiagMeasure_def,
        Measure.map_smul _ measurable_prodMk_left.aemeasurable,
        Measure.map_add _ _ measurable_prodMk_left,
        Measure.map_dirac' measurable_prodMk_left, Measure.map_dirac' measurable_prodMk_left]
    rw [h_eq_meas, integral_smul_measure,
      integral_add_measure (φ.integrable _) (φ.integrable _),
      integral_dirac, integral_dirac, ENNReal.toReal_inv, ENNReal.toReal_ofNat, smul_eq_mul]
  simp_rw [Measure.coe_toProbabilityMeasure, h_int_k, h_int_lim]
  have h0 : Tendsto (fun k : ℕ ↦ φ (cantorSplitPt k false, (false, false))) atTop
      (𝓝 (φ ((fun _ : ℕ ↦ false), (false, false)))) :=
    (φ.continuous.tendsto _).comp ((h_pt false).prodMk_nhds tendsto_const_nhds)
  have h1 : Tendsto (fun k : ℕ ↦ φ (cantorSplitPt k true, (true, true))) atTop
      (𝓝 (φ ((fun _ : ℕ ↦ false), (true, true)))) :=
    (φ.continuous.tendsto _).comp ((h_pt true).prodMk_nhds tendsto_const_nhds)
  exact (h0.add h1).const_mul 2⁻¹

end Witnesses

end MeasureTheory
