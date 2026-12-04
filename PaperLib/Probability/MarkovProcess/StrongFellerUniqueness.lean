module

public import PaperLib.Probability.Kernel.WeakFeller
public import PaperLib.Probability.MarkovProcess.WeightedErgodicity

import PaperLib.Probability.Coupling.MaximalCoupling
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import Mathlib.Probability.Kernel.MeasurableIntegral

/-!
# Strong Feller Continuity and Doob's Uniqueness Theorem

This module formalizes strong Feller continuity for finite transition kernels on topological
measurable spaces, its relationship with weak Feller continuity and kernel composition, and Doob's
theorem on the uniqueness of invariant probability measures for strong Feller, open-set irreducible
Markov kernels and continuous-time Markov semigroups:

1. **Strong Feller transition kernels** (`ProbabilityTheory.IsStrongFellerKernel`): finite
   transition kernels $Q : \mathrm{Kernel}\, X\, Y$ mapping every bounded measurable observable
   $f : Y \to \mathbb{R}$ to a continuous expectation function $x \mapsto \int_Y f(y)\,Q(x, dy)$,
   with `_def` and `_iff` characterizations, integrability, continuity of `measureReal`, weak
   Feller implication, constant-kernel and discrete-domain criteria, and composition /
   positive-power closure.
2. **Doob's uniqueness theorem (discrete and continuous time)**: every strong Feller, open-set
   irreducible Markov kernel `Q` on a topological measurable space with `[OpensMeasurableSpace S]`
   admits at most one invariant probability measure via
   `IsStrongFellerKernel.invariant_eq_of_isOpenSetIrreducible`, proved using lattice meet
   invariance, mutual singularity of residual parts, and contradiction on open sublevel sets;
   together with continuous-time semigroup corollaries
   (`IsMarkovSemigroup.invariant_eq_of_isStrongFellerKernel` and `_at`).
3. **Examples and counterexamples**: discrete- and continuous-time examples on `Bool`,
   separation of strong Feller from weak Feller via `Kernel.id : Kernel ℝ ℝ`, and a
   counterexample via `Kernel.id : Kernel Bool Bool` showing that open-set irreducibility cannot
   be dropped.

## Main declarations

* `ProbabilityTheory.IsStrongFellerKernel`, `ProbabilityTheory.isStrongFellerKernel_def`,
  `ProbabilityTheory.isStrongFellerKernel_iff`,
  `ProbabilityTheory.IsStrongFellerKernel.isFiniteKernel`,
  `ProbabilityTheory.IsStrongFellerKernel.integrable`,
  `ProbabilityTheory.IsStrongFellerKernel.continuous_integral`,
  `ProbabilityTheory.IsStrongFellerKernel.isWeakFellerKernel`,
  `ProbabilityTheory.IsStrongFellerKernel.continuous_measureReal_apply`,
  `ProbabilityTheory.isStrongFellerKernel_const`,
  `ProbabilityTheory.isStrongFellerKernel_of_discreteTopology`,
  `ProbabilityTheory.isStrongFellerKernel_comp_of_isFiniteKernel`,
  `ProbabilityTheory.isStrongFellerKernel_comp`,
  `ProbabilityTheory.isStrongFellerKernel_comp_of_isWeakFellerKernel`,
  `ProbabilityTheory.IsStrongFellerKernel.pow_succ`: strong Feller continuity predicate and API.
* `ProbabilityTheory.IsStrongFellerKernel.invariant_eq_of_isOpenSetIrreducible`: Doob's
  uniqueness theorem for strong Feller, open-set irreducible Markov kernels.
* `ProbabilityTheory.IsMarkovSemigroup.invariant_eq_of_isStrongFellerKernel`,
  `ProbabilityTheory.IsMarkovSemigroup.invariant_eq_of_isStrongFellerKernel_at`: continuous-time
  Markov semigroup corollaries.
* `ProbabilityTheory.exists_isStrongFellerKernel_isOpenSetIrreducible_bool`,
  `ProbabilityTheory.exists_isMarkovSemigroup_isStrongFellerKernel_bool`,
  `ProbabilityTheory.not_isStrongFellerKernel_id_real`,
  `ProbabilityTheory.exists_isWeakFellerKernel_not_isStrongFellerKernel`,
  `ProbabilityTheory.exists_isStrongFellerKernel_not_unique_invariant_bool`: examples,
  separation from weak Feller, and sharpness of open-set irreducibility.
-/

noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal

namespace ProbabilityTheory

/-! ### 1. Strong Feller Transition Kernels -/

section StrongFellerKernel

/-- A transition kernel `Q : Kernel X Y` from a topological measurable space to a measurable space
satisfies the **strong Feller property** if `Q` is a finite kernel and, for every bounded
measurable observable `f : Y → ℝ`, the expectation map `x ↦ ∫ y, f y ∂(Q x)` is continuous on
`X`. -/
@[expose] public def IsStrongFellerKernel {X Y : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [MeasurableSpace Y] (Q : Kernel X Y) : Prop :=
  IsFiniteKernel Q ∧
    ∀ f : Y → ℝ, Measurable f → (∃ M : ℝ, ∀ y, |f y| ≤ M) →
      Continuous (fun x ↦ ∫ y, f y ∂(Q x))

variable {X Y Z : Type*} [TopologicalSpace X] [MeasurableSpace X]
  [MeasurableSpace Y] [MeasurableSpace Z]

/-- Explicit equational unfolding of `ProbabilityTheory.IsStrongFellerKernel`. -/
public lemma isStrongFellerKernel_def (Q : Kernel X Y) :
    IsStrongFellerKernel Q =
      (IsFiniteKernel Q ∧
        ∀ f : Y → ℝ, Measurable f → (∃ M : ℝ, ∀ y, |f y| ≤ M) →
          Continuous (fun x ↦ ∫ y, f y ∂(Q x))) :=
  rfl

/-- Definitional characterization of `ProbabilityTheory.IsStrongFellerKernel`. -/
public lemma isStrongFellerKernel_iff {Q : Kernel X Y} :
    IsStrongFellerKernel Q ↔
      IsFiniteKernel Q ∧
        ∀ f : Y → ℝ, Measurable f → (∃ M : ℝ, ∀ y, |f y| ≤ M) →
          Continuous (fun x ↦ ∫ y, f y ∂(Q x)) :=
  Iff.rfl

/-- Every strong Feller transition kernel is a finite transition kernel. -/
public lemma IsStrongFellerKernel.isFiniteKernel {Q : Kernel X Y} (hQ : IsStrongFellerKernel Q) :
    IsFiniteKernel Q :=
  hQ.1

/-- For a strong Feller transition kernel `Q`, every bounded measurable function `f : Y → ℝ` is
Bochner integrable with respect to `Q x` at every `x : X`. -/
public lemma IsStrongFellerKernel.integrable {Q : Kernel X Y} (hQ : IsStrongFellerKernel Q)
    {f : Y → ℝ} (hf : Measurable f) {M : ℝ} (hb : ∀ y, |f y| ≤ M) (x : X) :
    Integrable f (Q x) := by
  have := hQ.isFiniteKernel
  exact Integrable.of_mem_Icc (-M) M hf.aemeasurable (ae_of_all _ fun y ↦ abs_le.mp (hb y))

/-- For a strong Feller transition kernel `Q`, the transition expectation map
`x ↦ ∫ y, f y ∂(Q x)` is continuous on `X` for every bounded measurable `f : Y → ℝ`. -/
public lemma IsStrongFellerKernel.continuous_integral {Q : Kernel X Y}
    (hQ : IsStrongFellerKernel Q) {f : Y → ℝ} (hf : Measurable f) {M : ℝ} (hb : ∀ y, |f y| ≤ M) :
    Continuous (fun x ↦ ∫ y, f y ∂(Q x)) :=
  hQ.2 f hf ⟨M, hb⟩

/-- When `Y` is a topological space whose open subsets are measurable, every strong Feller
transition kernel from `X` to `Y` satisfies the weak Feller property. -/
public theorem IsStrongFellerKernel.isWeakFellerKernel [TopologicalSpace Y]
    [OpensMeasurableSpace Y] {Q : Kernel X Y} (hQ : IsStrongFellerKernel Q) :
    IsWeakFellerKernel Q := by
  have := hQ.isFiniteKernel
  rw [isWeakFellerKernel_iff_forall_continuous]
  intro f
  exact hQ.continuous_integral f.continuous.measurable fun y ↦ by
    simpa [Real.norm_eq_abs] using f.norm_coe_le_norm y

/-- For a strong Feller transition kernel `Q` and every measurable set `A ⊆ Y`, the real-valued
transition probability `x ↦ (Q x).real A` is continuous on `X`. -/
public theorem IsStrongFellerKernel.continuous_measureReal_apply {Q : Kernel X Y}
    (hQ : IsStrongFellerKernel Q) {A : Set Y} (hA : MeasurableSet A) :
    Continuous (fun x ↦ (Q x).real A) := by
  have := hQ.isFiniteKernel
  have heq : (fun x ↦ (Q x).real A) =
      fun x ↦ ∫ y, A.indicator (fun _ ↦ (1 : ℝ)) y ∂(Q x) := by
    ext x
    exact (integral_indicator_one hA).symm
  rw [heq]
  exact hQ.continuous_integral (M := 1) (measurable_const.indicator hA) fun y ↦ by
    by_cases hy : y ∈ A <;> simp [hy]

/-- Every constant transition kernel associated with a finite measure `μ` on `Y` satisfies the
strong Feller property. -/
public lemma isStrongFellerKernel_const (μ : Measure Y) [IsFiniteMeasure μ] :
    IsStrongFellerKernel (Kernel.const X μ) := by
  refine ⟨inferInstance, fun f _ _ ↦ ?_⟩
  simpa [Kernel.const_apply] using continuous_const

/-- On a discrete topological domain `X`, every finite transition kernel is strong Feller. -/
public lemma isStrongFellerKernel_of_discreteTopology [DiscreteTopology X]
    {Q : Kernel X Y} [hQ : IsFiniteKernel Q] : IsStrongFellerKernel Q :=
  ⟨hQ, fun _ _ _ ↦ continuous_of_discreteTopology⟩

private lemma integrable_bounded_measurable_of_isFiniteKernel {E F : Type*}
    [MeasurableSpace E] [MeasurableSpace F] {Q : Kernel E F} [IsFiniteKernel Q]
    {f : F → ℝ} (hf : Measurable f) {M : ℝ} (hb : ∀ z, |f z| ≤ M) (y : E) :
    Integrable f (Q y) :=
  Integrable.of_mem_Icc (-M) M hf.aemeasurable (ae_of_all _ fun z ↦ abs_le.mp (hb z))

private lemma abs_integral_bounded_le_bound {E F : Type*}
    [MeasurableSpace E] [MeasurableSpace F] {Q : Kernel E F} [IsFiniteKernel Q]
    {f : F → ℝ} (hf : Measurable f) {M : ℝ} (hb : ∀ z, |f z| ≤ M) (y : E) :
    |∫ z, f z ∂(Q y)| ≤ Q.bound.toReal * max M 0 := by
  have hint : Integrable f (Q y) := integrable_bounded_measurable_of_isFiniteKernel hf hb y
  have hle : ∀ z, ‖f z‖ ≤ max M 0 := fun z ↦ by
    rw [Real.norm_eq_abs]
    exact (hb z).trans (le_max_left M 0)
  calc |∫ z, f z ∂(Q y)|
      = ‖∫ z, f z ∂(Q y)‖ := (Real.norm_eq_abs _).symm
    _ ≤ ∫ z, ‖f z‖ ∂(Q y) := norm_integral_le_integral_norm _
    _ ≤ ∫ _, max M 0 ∂(Q y) := integral_mono hint.norm (integrable_const _) hle
    _ = (Q y).real univ * max M 0 := by rw [integral_const, smul_eq_mul]
    _ ≤ Q.bound.toReal * max M 0 := by
      refine mul_le_mul_of_nonneg_right ?_ (le_max_right M 0)
      rw [measureReal_def]
      exact ENNReal.toReal_mono Q.bound_ne_top (Q.measure_le_bound y univ)

/-- Kernel composition `Q ∘ₖ P` is strong Feller whenever `P` is strong Feller and `Q` is a
finite transition kernel. -/
theorem isStrongFellerKernel_comp_of_isFiniteKernel {P : Kernel X Y} {Q : Kernel Y Z}
    [IsFiniteKernel Q] (hP : IsStrongFellerKernel P) :
    IsStrongFellerKernel (Q ∘ₖ P) := by
  have := hP.isFiniteKernel
  refine ⟨inferInstance, fun f hf ⟨M, hb⟩ ↦ ?_⟩
  let g : Y → ℝ := fun y ↦ ∫ z, f z ∂(Q y)
  have hg_meas : Measurable g := hf.stronglyMeasurable.integral_kernel.measurable
  have hg_bdd : ∀ y, |g y| ≤ Q.bound.toReal * max M 0 :=
    fun y ↦ abs_integral_bounded_le_bound hf hb y
  have heq : (fun x ↦ ∫ z, f z ∂((Q ∘ₖ P) x)) = fun x ↦ ∫ y, g y ∂(P x) := by
    ext x
    exact Kernel.integral_comp (integrable_bounded_measurable_of_isFiniteKernel hf hb x)
  rw [heq]
  exact hP.continuous_integral hg_meas hg_bdd

/-- Composition of two strong Feller transition kernels is strong Feller. -/
theorem isStrongFellerKernel_comp [TopologicalSpace Y] {P : Kernel X Y} {Q : Kernel Y Z}
    (hQ : IsStrongFellerKernel Q) (hP : IsStrongFellerKernel P) :
    IsStrongFellerKernel (Q ∘ₖ P) := by
  have := hQ.isFiniteKernel
  exact isStrongFellerKernel_comp_of_isFiniteKernel hP

/-- When `Y` is a topological space, composing a strong Feller kernel `Q : Kernel Y Z` after a weak
Feller kernel `P : Kernel X Y` yields a strong Feller kernel `Q ∘ₖ P`. -/
theorem isStrongFellerKernel_comp_of_isWeakFellerKernel [TopologicalSpace Y]
    {P : Kernel X Y} {Q : Kernel Y Z}
    (hQ : IsStrongFellerKernel Q) (hP : IsWeakFellerKernel P) :
    IsStrongFellerKernel (Q ∘ₖ P) := by
  have := hQ.isFiniteKernel
  have := hP.isFiniteKernel
  refine ⟨inferInstance, fun f hf ⟨M, hb⟩ ↦ ?_⟩
  let g : Y → ℝ := fun y ↦ ∫ z, f z ∂(Q y)
  have hg_cont : Continuous g := hQ.continuous_integral hf hb
  let C : ℝ := Q.bound.toReal * max M 0
  let gb : BoundedContinuousFunction Y ℝ :=
    BoundedContinuousFunction.ofNormedAddCommGroup g hg_cont C fun y ↦ by
      rw [Real.norm_eq_abs]
      exact abs_integral_bounded_le_bound hf hb y
  have heq : (fun x ↦ ∫ z, f z ∂((Q ∘ₖ P) x)) = fun x ↦ ∫ y, gb y ∂(P x) := by
    ext x
    exact Kernel.integral_comp (integrable_bounded_measurable_of_isFiniteKernel hf hb x)
  rw [heq]
  exact hP.continuous_integral gb

/-- Every positive power `Q ^ (n + 1)` of a strong Feller transition kernel `Q` on `X` is strong
Feller. -/
theorem IsStrongFellerKernel.pow_succ {Q : Kernel X X} (hQ : IsStrongFellerKernel Q) (n : ℕ) :
    IsStrongFellerKernel (Q ^ (n + 1)) := by
  have := hQ.isFiniteKernel
  rw [_root_.pow_succ]
  exact isStrongFellerKernel_comp_of_isFiniteKernel hQ

end StrongFellerKernel

/-! ### 2. Doob's Uniqueness Theorem -/

section DoobUniqueness

private lemma comp_mono_of_le {S : Type*} [MeasurableSpace S] (Q : Kernel S S)
    {μ ν : Measure S} (hμν : μ ≤ ν) : Q ∘ₘ μ ≤ Q ∘ₘ ν := by
  refine Measure.le_iff.mpr fun s hs ↦ ?_
  rw [Measure.bind_apply hs Q.aemeasurable, Measure.bind_apply hs Q.aemeasurable]
  exact lintegral_mono' hμν le_rfl

private lemma invariant_inf_of_invariant {S : Type*} [MeasurableSpace S]
    {Q : Kernel S S} [IsMarkovKernel Q] {μ₁ μ₂ : Measure S}
    [IsFiniteMeasure μ₁]
    (h₁ : Q.Invariant μ₁) (h₂ : Q.Invariant μ₂) :
    Q.Invariant (μ₁ ⊓ μ₂) := by
  set μ : Measure S := μ₁ ⊓ μ₂
  have : IsFiniteMeasure μ := isFiniteMeasure_of_le μ₁ inf_le_left
  have hle : Q ∘ₘ μ ≤ μ := le_inf
    ((comp_mono_of_le Q inf_le_left).trans_eq h₁.def)
    ((comp_mono_of_le Q inf_le_right).trans_eq h₂.def)
  have huniv : (Q ∘ₘ μ) univ = μ univ := by
    rw [Measure.bind_apply MeasurableSet.univ Q.aemeasurable]
    simp only [measure_univ, lintegral_one]
  exact Measure.eq_of_le_of_measure_univ_eq hle huniv

private lemma invariant_sub_of_le {S : Type*} [MeasurableSpace S]
    {Q : Kernel S S} {μ ν : Measure S} [IsFiniteMeasure ν]
    (hle : ν ≤ μ) (hμ : Q.Invariant μ) (hν : Q.Invariant ν) :
    Q.Invariant (μ - ν) := by
  have hsum : Q ∘ₘ (μ - ν) + ν = (μ - ν) + ν := by
    calc Q ∘ₘ (μ - ν) + ν
        = Q ∘ₘ (μ - ν) + Q ∘ₘ ν := by rw [hν.def]
      _ = Q ∘ₘ ((μ - ν) + ν) := (Measure.comp_add).symm
      _ = Q ∘ₘ μ := by rw [Measure.sub_add_cancel_of_le hle]
      _ = μ := hμ.def
      _ = (μ - ν) + ν := (Measure.sub_add_cancel_of_le hle).symm
  exact (ν.add_left_inj (Q ∘ₘ (μ - ν)) (μ - ν)).mp hsum

private lemma invariant_normalized_of_ne_zero {S : Type*} [MeasurableSpace S]
    {Q : Kernel S S} {σ : Measure S} [IsFiniteMeasure σ]
    (hσ_inv : Q.Invariant σ) (hσ_ne : σ ≠ 0) :
    IsProbabilityMeasure ((σ univ)⁻¹ • σ) ∧ Q.Invariant ((σ univ)⁻¹ • σ) := by
  have hpos : σ univ ≠ 0 := mt Measure.measure_univ_eq_zero.mp hσ_ne
  have htop : σ univ ≠ ⊤ := measure_ne_top σ univ
  refine ⟨⟨by rw [smul_apply, smul_eq_mul, ENNReal.inv_mul_cancel hpos htop]⟩, ?_⟩
  rw [Kernel.Invariant, Measure.comp_smul, hσ_inv.def]

/-- **Doob's Uniqueness Theorem**: a strong Feller, open-set irreducible Markov kernel `Q` on a
topological measurable space whose open sets are measurable admits at most one invariant
probability measure. -/
theorem IsStrongFellerKernel.invariant_eq_of_isOpenSetIrreducible
    {S : Type*} [TopologicalSpace S] [MeasurableSpace S] [OpensMeasurableSpace S]
    {Q : Kernel S S} [IsMarkovKernel Q]
    (hQ : IsStrongFellerKernel Q) (hirr : IsOpenSetIrreducible Q)
    {μ₁ μ₂ : Measure S} [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    (h₁ : Q.Invariant μ₁) (h₂ : Q.Invariant μ₂) :
    μ₁ = μ₂ := by
  by_contra hne
  set μ : Measure S := μ₁ ⊓ μ₂
  have hμ_fin : IsFiniteMeasure μ := isFiniteMeasure_of_le μ₁ inf_le_left
  have hμ_inv : Q.Invariant μ := invariant_inf_of_invariant h₁ h₂
  set σ₁ : Measure S := μ₁ - μ
  set σ₂ : Measure S := μ₂ - μ
  have hσ₁_ne : σ₁ ≠ 0 := by
    intro h0
    have hμ_eq : σ₁ + μ = μ₁ := Measure.sub_add_cancel_of_le inf_le_left
    rw [h0, zero_add] at hμ_eq
    exact hne (Measure.eq_of_le_of_measure_univ_eq (hμ_eq ▸ inf_le_right) (by simp))
  have hσ₂_ne : σ₂ ≠ 0 := by
    intro h0
    have hμ_eq : σ₂ + μ = μ₂ := Measure.sub_add_cancel_of_le inf_le_right
    rw [h0, zero_add] at hμ_eq
    exact hne (Measure.eq_of_le_of_measure_univ_eq (hμ_eq ▸ inf_le_left) (by simp)).symm
  have hσ₁_inv : Q.Invariant σ₁ := invariant_sub_of_le inf_le_left h₁ hμ_inv
  have hσ₂_inv : Q.Invariant σ₂ := invariant_sub_of_le inf_le_right h₂ hμ_inv
  have hσ_ms : σ₁ ⟂ₘ σ₂ := mutuallySingular_sub_inf
  obtain ⟨hν₁_prob, hν₁_inv⟩ := invariant_normalized_of_ne_zero hσ₁_inv hσ₁_ne
  obtain ⟨hν₂_prob, hν₂_inv⟩ := invariant_normalized_of_ne_zero hσ₂_inv hσ₂_ne
  set ν₁ : Measure S := (σ₁ univ)⁻¹ • σ₁
  set ν₂ : Measure S := (σ₂ univ)⁻¹ • σ₂
  have hν_ms : ν₁ ⟂ₘ ν₂ := (hσ_ms.smul (σ₁ univ)⁻¹).symm.smul (σ₂ univ)⁻¹ |>.symm
  obtain ⟨s, hs, hν₁s, hν₂sc⟩ := hν_ms
  let A : Set S := sᶜ
  have hA : MeasurableSet A := hs.compl
  have hν₁Ac : ν₁ Aᶜ = 0 := by simpa [A] using hν₁s
  have hν₁A : ν₁ A = 1 := by
    have h := measure_compl hA (measure_ne_top ν₁ A)
    rw [hν₁Ac, measure_univ, eq_comm, tsub_eq_zero_iff_le] at h
    exact le_antisymm prob_le_one h
  have hν₂A : ν₂ A = 0 := hν₂sc
  have hae₁ : ∀ᵐ x ∂ν₁, ∀ n : ℕ, (Q ^ n) x A = 1 := by
    rw [ae_all_iff]
    intro n
    have hn_inv : (Q ^ n).Invariant ν₁ := hν₁_inv.pow n
    have hlint : ∫⁻ x, (Q ^ n) x A ∂ν₁ = 1 := by
      rw [← Measure.bind_apply hA (Kernel.aemeasurable _), hn_inv.def, hν₁A]
    have hsub : ∫⁻ x, (1 - (Q ^ n) x A) ∂ν₁ = 0 := by
      rw [lintegral_sub ((Q ^ n).measurable_coe hA) (hlint ▸ ENNReal.one_ne_top)
        (ae_of_all _ fun x ↦ (measure_mono (subset_univ A)).trans_eq measure_univ),
        lintegral_one, measure_univ, hlint, tsub_self]
    have hae_sub : ∀ᵐ x ∂ν₁, 1 - (Q ^ n) x A = 0 :=
      (lintegral_eq_zero_iff (measurable_const.sub ((Q ^ n).measurable_coe hA))).mp hsub
    filter_upwards [hae_sub] with x hx
    exact le_antisymm ((measure_mono (subset_univ A)).trans_eq measure_univ)
      (tsub_eq_zero_iff_le.mp hx)
  have hae₂ : ∀ᵐ x ∂ν₂, Q x A = 0 := by
    have hlint : ∫⁻ x, Q x A ∂ν₂ = 0 := by
      rw [← Measure.bind_apply hA Q.aemeasurable, hν₂_inv.def, hν₂A]
    exact (lintegral_eq_zero_iff (Q.measurable_coe hA)).mp hlint
  let U₂ : Set S := {x : S | (Q x).real A < 1 / 2}
  have hU₂_open : IsOpen U₂ := isOpen_Iio.preimage (hQ.continuous_measureReal_apply hA)
  obtain ⟨x₂, hx₂⟩ := hae₂.exists
  have hU₂_ne : U₂.Nonempty := ⟨x₂, by
    change (Q x₂).real A < 1 / 2
    rw [measureReal_def, hx₂, ENNReal.toReal_zero]
    norm_num⟩
  obtain ⟨x₁, hx₁⟩ := hae₁.exists
  obtain ⟨m, _, hm_pos⟩ := isOpenSetIrreducible_iff_forall_isOpen_nonempty.mp hirr x₁ U₂ hU₂_open
    hU₂_ne
  have hm_real_pos : 0 < ((Q ^ m) x₁).real U₂ := (measureReal_pow_pos_iff m x₁ U₂).mpr hm_pos
  have hg_cont : Continuous (fun y : S ↦ (Q y).real A) := hQ.continuous_measureReal_apply hA
  have hg_meas : Measurable (fun y : S ↦ (Q y).real A) := hg_cont.measurable
  have hg_int : Integrable (fun y : S ↦ (Q y).real A) ((Q ^ m) x₁) :=
    Integrable.of_mem_Icc 0 1 hg_meas.aemeasurable
      (ae_of_all _ fun y ↦ ⟨measureReal_nonneg, measureReal_le_one⟩)
  have hsplit : ∫ y, (Q y).real A ∂((Q ^ m) x₁) =
      (∫ y in U₂, (Q y).real A ∂((Q ^ m) x₁)) + (∫ y in U₂ᶜ, (Q y).real A ∂((Q ^ m) x₁)) :=
    (integral_add_compl hU₂_open.measurableSet hg_int).symm
  have hint_eq : ∫ y, (Q y).real A ∂((Q ^ m) x₁) = 1 := by
    have h_ind : ∀ y : S, (Q y).real A = ∫ z, A.indicator (1 : S → ℝ) z ∂(Q y) :=
      fun y ↦ (integral_indicator_one hA).symm
    simp_rw [h_ind]
    have hpow_succ : (Q ^ (m + 1)) = Q ∘ₖ (Q ^ m) := by
      rw [Nat.add_comm, Kernel.pow_add, pow_one]
    have hcomp_int : Integrable (A.indicator (1 : S → ℝ)) ((Q ∘ₖ (Q ^ m)) x₁) :=
      Integrable.of_mem_Icc 0 1 (measurable_const.indicator hA).aemeasurable
        (ae_of_all _ fun z ↦ by by_cases hz : z ∈ A <;> simp [hz])
    rw [← Kernel.integral_comp hcomp_int, ← hpow_succ, integral_indicator_one hA,
      measureReal_def, hx₁ (m + 1), ENNReal.toReal_one]
  have hU₂_lt : ∫ y in U₂, (Q y).real A ∂((Q ^ m) x₁) < (1 / 2) * ((Q ^ m) x₁).real U₂ := by
    have hdiff_int : Integrable (fun y : S ↦ (1 / 2 : ℝ) - (Q y).real A)
        (((Q ^ m) x₁).restrict U₂) :=
      (integrable_const _).sub hg_int.integrableOn
    have hdiff_nn : 0 ≤ᵐ[((Q ^ m) x₁).restrict U₂] fun y : S ↦ (1 / 2 : ℝ) - (Q y).real A := by
      filter_upwards [ae_restrict_mem hU₂_open.measurableSet] with y hy
      exact sub_nonneg.mpr (le_of_lt hy)
    have hpos : 0 < ∫ y in U₂, ((1 / 2 : ℝ) - (Q y).real A) ∂((Q ^ m) x₁) := by
      rw [integral_pos_iff_support_of_nonneg_ae hdiff_nn hdiff_int]
      have hU₂_sub : U₂ ⊆ Function.support (fun y : S ↦ (1 / 2 : ℝ) - (Q y).real A) :=
        fun y hy ↦ sub_ne_zero.mpr (ne_of_gt hy)
      refine lt_of_lt_of_le ?_ (measure_mono hU₂_sub)
      rwa [Measure.restrict_apply_self]
    rw [integral_sub (integrableOn_const (hs := measure_ne_top _ _)) hg_int.integrableOn,
      setIntegral_const, smul_eq_mul, mul_comm (((Q ^ m) x₁).real U₂) (1 / 2)] at hpos
    linarith
  have hU₂c_le : ∫ y in U₂ᶜ, (Q y).real A ∂((Q ^ m) x₁) ≤ 1 * ((Q ^ m) x₁).real U₂ᶜ := by
    calc ∫ y in U₂ᶜ, (Q y).real A ∂((Q ^ m) x₁)
        ≤ ∫ _ in U₂ᶜ, (1 : ℝ) ∂((Q ^ m) x₁) :=
          setIntegral_mono_on hg_int.integrableOn (integrableOn_const (hs := measure_ne_top _ _))
            hU₂_open.measurableSet.compl fun _ _ ↦ measureReal_le_one
      _ = 1 * ((Q ^ m) x₁).real U₂ᶜ := by
          rw [setIntegral_const, smul_eq_mul, mul_one, one_mul]
  have huniv_real : ((Q ^ m) x₁).real U₂ + ((Q ^ m) x₁).real U₂ᶜ = 1 := by
    have h1 := measureReal_add_measureReal_compl (μ := (Q ^ m) x₁) hU₂_open.measurableSet
    simpa [Measure.real, measure_univ] using h1
  linarith

/-- **Continuous-time Doob uniqueness (at a single skeleton time)**: if `P` is a continuous-time
Markov semigroup and at some `t₀ > 0` the transition kernel `P t₀` is strong Feller and open-set
irreducible, then any two `(P t₀)`-invariant probability measures coincide. -/
theorem IsMarkovSemigroup.invariant_eq_of_isStrongFellerKernel_at
    {S : Type*} [TopologicalSpace S] [MeasurableSpace S] [OpensMeasurableSpace S]
    {P : ℝ → Kernel S S} (hP : IsMarkovSemigroup P)
    {t₀ : ℝ} (ht₀ : 0 < t₀) (hsf : IsStrongFellerKernel (P t₀))
    (hirr : IsOpenSetIrreducible (P t₀))
    {μ₁ μ₂ : Measure S} [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    (h₁ : (P t₀).Invariant μ₁) (h₂ : (P t₀).Invariant μ₂) :
    μ₁ = μ₂ := by
  have : IsMarkovKernel (P t₀) := hP.isMarkovKernel ht₀.le
  exact hsf.invariant_eq_of_isOpenSetIrreducible hirr h₁ h₂

/-- **Continuous-time Doob uniqueness**: if `P` is a continuous-time Markov semigroup and at some
positive time `t₀ > 0` the transition kernel `P t₀` is strong Feller and open-set irreducible,
then `P` admits at most one semigroup-invariant probability measure. -/
theorem IsMarkovSemigroup.invariant_eq_of_isStrongFellerKernel
    {S : Type*} [TopologicalSpace S] [MeasurableSpace S] [OpensMeasurableSpace S]
    {P : ℝ → Kernel S S} (hP : IsMarkovSemigroup P)
    {t₀ : ℝ} (ht₀ : 0 < t₀) (hsf : IsStrongFellerKernel (P t₀))
    (hirr : IsOpenSetIrreducible (P t₀))
    {μ₁ μ₂ : Measure S} [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    (h₁ : ∀ t ≥ 0, (P t).Invariant μ₁) (h₂ : ∀ t ≥ 0, (P t).Invariant μ₂) :
    μ₁ = μ₂ :=
  hP.invariant_eq_of_isStrongFellerKernel_at ht₀ hsf hirr (h₁ t₀ ht₀.le) (h₂ t₀ ht₀.le)

end DoobUniqueness

/-! ### 3. Nontrivial Positive and Sharpness Witnesses -/

section Witnesses

/-- On `Bool`, the constant uniform Markov kernel is strong Feller. -/
theorem isStrongFellerKernel_const_uniformOn_bool :
    IsStrongFellerKernel (Kernel.const Bool (uniformOn (Set.univ : Set Bool))) :=
  isStrongFellerKernel_const _

/-- On `Bool`, the constant uniform Markov kernel is open-set irreducible. -/
theorem isOpenSetIrreducible_const_uniformOn_bool :
    IsOpenSetIrreducible (Kernel.const Bool (uniformOn (Set.univ : Set Bool))) := by
  rw [isOpenSetIrreducible_iff_forall_isOpen_nonempty]
  intro _ G _ ⟨y, hy⟩
  refine ⟨1, zero_lt_one, ?_⟩
  rw [pow_one, Kernel.const_apply]
  have hpos : (0 : ℝ≥0∞) < uniformOn (Set.univ : Set Bool) {y} := by
    rw [uniformOn_univ]
    simp
  exact hpos.trans_le (measure_mono (singleton_subset_iff.mpr hy))

/-- **Nontrivial active witness on `Bool`**: the constant uniform kernel on `Bool` is a strong
Feller, open-set irreducible Markov kernel admitting `uniformOn Set.univ` as its unique invariant
probability measure. -/
theorem exists_isStrongFellerKernel_isOpenSetIrreducible_bool :
    ∃ (Q : Kernel Bool Bool) (π : Measure Bool),
      IsMarkovKernel Q ∧ IsStrongFellerKernel Q ∧ IsOpenSetIrreducible Q ∧
      IsProbabilityMeasure π ∧ Q.Invariant π ∧
      (∀ μ : Measure Bool, IsProbabilityMeasure μ → Q.Invariant μ → μ = π) := by
  let π : Measure Bool := uniformOn (Set.univ : Set Bool)
  let Q : Kernel Bool Bool := Kernel.const Bool π
  have hπ_prob : IsProbabilityMeasure π := inferInstance
  have hQ_sf : IsStrongFellerKernel Q := isStrongFellerKernel_const_uniformOn_bool
  have hQ_irr : IsOpenSetIrreducible Q := isOpenSetIrreducible_const_uniformOn_bool
  have hQ_inv : Q.Invariant π := by
    rw [Kernel.Invariant]
    ext s hs
    simp only [Q, Measure.bind_apply hs (Kernel.aemeasurable _), Kernel.const_apply,
      lintegral_const, measure_univ, mul_one]
  refine ⟨Q, π, inferInstance, hQ_sf, hQ_irr, hπ_prob, hQ_inv, fun μ hμ hμ_inv ↦ ?_⟩
  exact hQ_sf.invariant_eq_of_isOpenSetIrreducible hQ_irr hμ_inv hQ_inv

/-- **Nontrivial continuous-time witness on `Bool`**: the rate-`1` continuous-time reset semigroup
toward `uniformOn Set.univ` is a Markov semigroup whose time-`1` kernel is strong Feller and
open-set irreducible, admitting `uniformOn Set.univ` as its unique semigroup-invariant probability
measure. -/
theorem exists_isMarkovSemigroup_isStrongFellerKernel_bool :
    ∃ (P : ℝ → Kernel Bool Bool) (π : Measure Bool),
      IsMarkovSemigroup P ∧ IsStrongFellerKernel (P 1) ∧ IsOpenSetIrreducible (P 1) ∧
      IsProbabilityMeasure π ∧ (∀ t ≥ 0, (P t).Invariant π) ∧
      (∀ μ : Measure Bool, IsProbabilityMeasure μ → (∀ t ≥ 0, (P t).Invariant μ) → μ = π) := by
  let π : Measure Bool := uniformOn (Set.univ : Set Bool)
  let P : ℝ → Kernel Bool Bool := resetSemigroup π
  have hP : IsMarkovSemigroup P := isMarkovSemigroup_resetSemigroup π
  have hP1 : IsMarkovKernel (P 1) := hP.isMarkovKernel zero_le_one
  have hP1_sf : IsStrongFellerKernel (P 1) := isStrongFellerKernel_of_discreteTopology
  have hP1_irr : IsOpenSetIrreducible (P 1) := by
    rw [isOpenSetIrreducible_iff_forall_isOpen_nonempty]
    intro x G _ ⟨y, hy⟩
    refine ⟨1, zero_lt_one, ?_⟩
    rw [pow_one, resetSemigroup_apply]
    have hc : 0 < 1 - Real.exp (-1) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by norm_num))
    have hπy : (0 : ℝ≥0∞) < π {y} := by
      dsimp only [π]
      rw [uniformOn_univ]
      simp
    have hterm : (0 : ℝ≥0∞) < ENNReal.ofReal (1 - Real.exp (-1)) * π G :=
      ENNReal.mul_pos (ENNReal.ofReal_pos.mpr hc).ne'
        (hπy.trans_le (measure_mono (singleton_subset_iff.mpr hy))).ne'
    exact hterm.trans_le (by
      simp only [_root_.add_apply, _root_.smul_apply, smul_eq_mul]
      exact le_add_self)
  refine ⟨P, π, hP, hP1_sf, hP1_irr, inferInstance, fun t ht ↦ invariant_resetSemigroup π ht,
    fun μ hμ hμ_inv ↦ hP.invariant_eq_of_isStrongFellerKernel zero_lt_one hP1_sf hP1_irr
      hμ_inv (fun t ht ↦ invariant_resetSemigroup π ht)⟩

/-- On `ℝ`, the identity kernel `Kernel.id` is weakly Feller yet fails the strong Feller property,
because `x ↦ (Kernel.id x).real {0}` is the indicator of `{0}` and is discontinuous at `0`. -/
theorem not_isStrongFellerKernel_id_real :
    ¬ IsStrongFellerKernel (Kernel.id : Kernel ℝ ℝ) := by
  intro h
  have hcont := h.continuous_measureReal_apply (measurableSet_singleton (0 : ℝ))
  have heq : (fun x : ℝ ↦ ((Kernel.id : Kernel ℝ ℝ) x).real {0}) =
      fun x : ℝ ↦ if x = 0 then (1 : ℝ) else 0 := by
    ext x
    rw [Kernel.id_apply, measureReal_def, Measure.dirac_apply' x (measurableSet_singleton 0)]
    by_cases hx : x = 0 <;> simp [hx]
  rw [heq] at hcont
  have hopen : IsOpen ((fun x : ℝ ↦ if x = 0 then (1 : ℝ) else 0) ⁻¹' Ioo (1 / 2 : ℝ) 2) :=
    isOpen_Ioo.preimage hcont
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hopen 0 (by simp; norm_num)
  have hmem : δ / 2 ∈ (fun x : ℝ ↦ if x = 0 then (1 : ℝ) else 0) ⁻¹' Ioo (1 / 2 : ℝ) 2 :=
    hball (by
      rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_of_pos (half_pos hδ)]
      exact half_lt_self hδ)
  have hne : δ / 2 ≠ 0 := ne_of_gt (half_pos hδ)
  simp only [mem_preimage, hne, ↓reduceIte, mem_Ioo] at hmem
  linarith [hmem.1]

/-- **Separating witness**: on `ℝ`, `Kernel.id` is a Markov kernel that is weakly Feller but fails
to be strong Feller. -/
theorem exists_isWeakFellerKernel_not_isStrongFellerKernel :
    ∃ (E : Type) (_ : Nontrivial E) (_ : TopologicalSpace E) (_ : MeasurableSpace E)
      (Q : Kernel E E), IsMarkovKernel Q ∧ IsWeakFellerKernel Q ∧ ¬ IsStrongFellerKernel Q :=
  ⟨ℝ, inferInstance, inferInstance, inferInstance, Kernel.id, inferInstance,
    isWeakFellerKernel_deterministic continuous_id, not_isStrongFellerKernel_id_real⟩

/-- **Sharpness witness on `Bool`**: `Kernel.id : Kernel Bool Bool` is a strong Feller Markov
kernel, yet fails open-set irreducibility and admits two distinct invariant probability measures
`Measure.dirac false ≠ Measure.dirac true`. -/
theorem exists_isStrongFellerKernel_not_unique_invariant_bool :
    ∃ (E : Type) (_ : Nontrivial E) (_ : TopologicalSpace E) (_ : MeasurableSpace E)
      (Q : Kernel E E) (μ₁ μ₂ : Measure E),
      IsMarkovKernel Q ∧ IsStrongFellerKernel Q ∧ ¬ IsOpenSetIrreducible Q ∧
      IsProbabilityMeasure μ₁ ∧ IsProbabilityMeasure μ₂ ∧
      Q.Invariant μ₁ ∧ Q.Invariant μ₂ ∧ μ₁ ≠ μ₂ := by
  refine ⟨Bool, inferInstance, inferInstance, inferInstance, Kernel.id,
    Measure.dirac false, Measure.dirac true, inferInstance,
    isStrongFellerKernel_of_discreteTopology, ?_, inferInstance, inferInstance,
    Measure.id_comp, Measure.id_comp, fun heq ↦ ?_⟩
  · intro hirr
    obtain ⟨n, _, hn⟩ := hirr false true {true} (isOpen_discrete _) (mem_singleton true)
    have hpow : (Kernel.id : Kernel Bool Bool) ^ n = Kernel.id := one_pow n
    rw [hpow, Kernel.id_apply] at hn
    simp at hn
  · have h := congrArg (fun m : Measure Bool ↦ m {false}) heq
    simp at h

end Witnesses

end ProbabilityTheory
