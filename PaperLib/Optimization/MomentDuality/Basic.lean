module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic

import PaperLib.Optimization.Conic.Duality
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Moment Ambiguity Sets, Slater Interiority, and Strong Moment Duality

This module develops finite-moment ambiguity sets, moment cones, Slater strict feasibility,
weak and strong moment duality with dual attainment, uniform dual multiplier bounds, and
non-vacuity / boundary-Slater sharpness witnesses over general measurable spaces:

1. **Moment ambiguity sets**: `Optimization.momentAmbiguitySet`, right-hand-side and support
   monotonicity, Dirac membership characterization, and bounded-on-support integrability.
2. **Moment Slater condition and moment cones**: `Optimization.IsMomentSlaterPoint`,
   `Optimization.momentCone`, cone closure under zero, addition, and nonnegative scaling,
   convexity, and the topological interiority theorem
   `Optimization.one_prod_mem_interior_momentCone_of_slater` requiring no interiority on the
   support `S`.
3. **Moment dual objective, weak duality, and strong moment duality**:
   `Optimization.momentDualObj`, pointwise and minimax weak duality, finite-dimensional convex
   separation via `Convex.exists_ne_zero_forall_inner_nonneg` yielding dual attainment and
   zero duality gap (`Optimization.exists_momentDualObj_eq_sSup_integral_of_slater` and
   `Optimization.sInf_momentDualObj_eq_sSup_integral_of_slater`), uniform dual multiplier
   bounds under Slater (`Optimization.dual_multiplier_le_of_slater`), and the support-only
   specialization for empty index types (`Optimization.sSup_integral_isEmpty_eq_sSup_on_support`).
4. **Non-vacuity and sharpness witnesses on `[0, 1]`**: explicit Slater strong duality witness
   and boundary-Slater failure witness showing `((1 : ℝ), c) ∉ interior (momentCone S g)` when
   `c = 0`.

## Main declarations

- `Optimization.momentAmbiguitySet`, `Optimization.momentAmbiguitySet_mono_rhs`,
  `Optimization.momentAmbiguitySet_mono_support`, `Optimization.dirac_mem_momentAmbiguitySet_iff`,
  `Optimization.integrable_of_boundedOn_support`.
- `Optimization.IsMomentSlaterPoint`, `Optimization.IsMomentSlaterPoint.mem_momentAmbiguitySet`,
  `Optimization.momentCone`, `Optimization.zero_mem_momentCone`,
  `Optimization.add_mem_momentCone`, `Optimization.smul_mem_momentCone`,
  `Optimization.convex_momentCone`, `Optimization.one_prod_mem_interior_momentCone_of_slater`.
- `Optimization.momentDualObj`, `Optimization.integral_le_momentDualObj`,
  `Optimization.sSup_integral_le_sInf_momentDualObj`,
  `Optimization.exists_momentDualObj_eq_sSup_integral_of_slater`,
  `Optimization.sInf_momentDualObj_eq_sSup_integral_of_slater`,
  `Optimization.dual_multiplier_le_of_slater`,
  `Optimization.sSup_integral_isEmpty_eq_sSup_on_support`.
- `Optimization.slater_strong_duality_witness_unitInterval`,
  `Optimization.boundary_slater_failure_witness_unitInterval`.
-/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal BigOperators

namespace Optimization

/-! ### 1. Moment Ambiguity Sets -/

section AmbiguitySet

variable {Ξ ι : Type*} [MeasurableSpace Ξ]

/-- The moment ambiguity set of probability measures supported on `S` (i.e. `μ Sᶜ = 0`) for
which every moment function `g i` is integrable and satisfies `∫ ξ, g i ξ ∂μ ≤ c i`. -/
def momentAmbiguitySet (S : Set Ξ) (g : ι → Ξ → ℝ) (c : ι → ℝ) : Set (Measure Ξ) :=
  {μ | IsProbabilityMeasure μ ∧ μ Sᶜ = 0 ∧ (∀ i, Integrable (g i) μ) ∧
    ∀ i, ∫ ξ, g i ξ ∂μ ≤ c i}

/-- Definitional set equality for `Optimization.momentAmbiguitySet`. -/
lemma momentAmbiguitySet_def (S : Set Ξ) (g : ι → Ξ → ℝ) (c : ι → ℝ) :
    momentAmbiguitySet S g c =
      {μ | IsProbabilityMeasure μ ∧ μ Sᶜ = 0 ∧ (∀ i, Integrable (g i) μ) ∧
        ∀ i, ∫ ξ, g i ξ ∂μ ≤ c i} := rfl

/-- Characterization of membership in `Optimization.momentAmbiguitySet`. -/
@[simp, grind =]
lemma mem_momentAmbiguitySet_iff {S : Set Ξ} {g : ι → Ξ → ℝ} {c : ι → ℝ} {μ : Measure Ξ} :
    μ ∈ momentAmbiguitySet S g c ↔
      IsProbabilityMeasure μ ∧ μ Sᶜ = 0 ∧ (∀ i, Integrable (g i) μ) ∧
        ∀ i, ∫ ξ, g i ξ ∂μ ≤ c i := .rfl

/-- Enlarging the right-hand-side moment upper bounds enlarges the moment ambiguity set. -/
theorem momentAmbiguitySet_mono_rhs {S : Set Ξ} {g : ι → Ξ → ℝ} {c₁ c₂ : ι → ℝ}
    (h : ∀ i, c₁ i ≤ c₂ i) :
    momentAmbiguitySet S g c₁ ⊆ momentAmbiguitySet S g c₂ :=
  fun _ ⟨hprob, hsupp, hint, hle⟩ ↦ ⟨hprob, hsupp, hint, fun i ↦ (hle i).trans (h i)⟩

/-- Enlarging the support set `S` enlarges the moment ambiguity set. -/
theorem momentAmbiguitySet_mono_support {S₁ S₂ : Set Ξ} {g : ι → Ξ → ℝ} {c : ι → ℝ}
    (h : S₁ ⊆ S₂) :
    momentAmbiguitySet S₁ g c ⊆ momentAmbiguitySet S₂ g c :=
  fun _ ⟨hprob, hsupp, hint, hle⟩ ↦
    ⟨hprob, measure_mono_null (Set.compl_subset_compl.mpr h) hsupp, hint, hle⟩

/-- Over a space with measurable singletons, a Dirac measure `Measure.dirac ξ` belongs to
`Optimization.momentAmbiguitySet S g c` if and only if `ξ ∈ S` and `g i ξ ≤ c i` for all `i`. -/
theorem dirac_mem_momentAmbiguitySet_iff [MeasurableSingletonClass Ξ] {S : Set Ξ}
    {g : ι → Ξ → ℝ} {c : ι → ℝ} {ξ : Ξ} :
    Measure.dirac ξ ∈ momentAmbiguitySet S g c ↔ ξ ∈ S ∧ ∀ i, g i ξ ≤ c i := by
  rw [mem_momentAmbiguitySet_iff]
  refine ⟨fun ⟨_, hsupp, _, hle⟩ ↦ ?_, fun ⟨hξ, hle⟩ ↦ ?_⟩
  · have hξ : ξ ∈ S := by
      by_contra hnot
      rw [Measure.dirac_apply, Set.indicator_of_mem hnot, Pi.one_apply] at hsupp
      exact one_ne_zero hsupp
    refine ⟨hξ, fun i ↦ ?_⟩
    simpa [integral_dirac] using hle i
  · refine ⟨inferInstance, ?_, fun i ↦ integrable_dirac (by simp), fun i ↦ ?_⟩
    · rw [Measure.dirac_apply, Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hξ)]
    · simpa [integral_dirac] using hle i

/-- Any `μ`-a.e. strongly measurable real-valued function bounded on `S` is integrable with
respect to every finite measure `μ` satisfying `μ Sᶜ = 0`. -/
theorem integrable_of_boundedOn_support {μ : Measure Ξ} [IsFiniteMeasure μ] {S : Set Ξ}
    (hμ : μ Sᶜ = 0) {f : Ξ → ℝ} (hf : AEStronglyMeasurable f μ) {C : ℝ}
    (hC : ∀ ξ ∈ S, |f ξ| ≤ C) :
    Integrable f μ :=
  ⟨hf, HasFiniteIntegral.of_bounded (C := C) ((ae_iff.mpr hμ).mono fun ξ hξ ↦ by
    simpa [Real.norm_eq_abs] using hC ξ hξ)⟩

end AmbiguitySet

/-! ### 2. Slater Condition and Moment Cone Interior -/

section SlaterAndMomentCone

variable {Ξ ι : Type*} [MeasurableSpace Ξ]

/-- A probability measure `μ₀` is a *moment Slater point* for `(S, g, c)` if it is supported on
`S`, integrates each `g i`, and satisfies every moment inequality strictly:
`∫ ξ, g i ξ ∂μ₀ < c i`. -/
def IsMomentSlaterPoint (S : Set Ξ) (g : ι → Ξ → ℝ) (c : ι → ℝ) (μ₀ : Measure Ξ) : Prop :=
  IsProbabilityMeasure μ₀ ∧ μ₀ Sᶜ = 0 ∧ (∀ i, Integrable (g i) μ₀) ∧
    ∀ i, ∫ ξ, g i ξ ∂μ₀ < c i

/-- Definitional equality for `Optimization.IsMomentSlaterPoint`. -/
lemma isMomentSlaterPoint_def (S : Set Ξ) (g : ι → Ξ → ℝ) (c : ι → ℝ) (μ₀ : Measure Ξ) :
    IsMomentSlaterPoint S g c μ₀ =
      (IsProbabilityMeasure μ₀ ∧ μ₀ Sᶜ = 0 ∧ (∀ i, Integrable (g i) μ₀) ∧
        ∀ i, ∫ ξ, g i ξ ∂μ₀ < c i) := rfl

/-- Characterization of `Optimization.IsMomentSlaterPoint`. -/
@[simp, grind =]
lemma isMomentSlaterPoint_iff {S : Set Ξ} {g : ι → Ξ → ℝ} {c : ι → ℝ} {μ₀ : Measure Ξ} :
    IsMomentSlaterPoint S g c μ₀ ↔
      IsProbabilityMeasure μ₀ ∧ μ₀ Sᶜ = 0 ∧ (∀ i, Integrable (g i) μ₀) ∧
        ∀ i, ∫ ξ, g i ξ ∂μ₀ < c i := .rfl

/-- Every moment Slater point belongs to the corresponding moment ambiguity set. -/
theorem IsMomentSlaterPoint.mem_momentAmbiguitySet {S : Set Ξ} {g : ι → Ξ → ℝ} {c : ι → ℝ}
    {μ₀ : Measure Ξ} (h : IsMomentSlaterPoint S g c μ₀) :
    μ₀ ∈ momentAmbiguitySet S g c :=
  ⟨h.1, h.2.1, h.2.2.1, fun i ↦ (h.2.2.2 i).le⟩

/-- The *moment cone* associated with `(S, g)` in `ℝ × (ι → ℝ)`: pairs `(p₁, p₂)` realized by a
finite measure `μ` supported on `S` with total mass `μ.real Set.univ = p₁` and
`∫ ξ, g i ξ ∂μ ≤ p₂ i` for all `i`. -/
def momentCone (S : Set Ξ) (g : ι → Ξ → ℝ) : Set (ℝ × (ι → ℝ)) :=
  {p | ∃ μ : Measure Ξ, IsFiniteMeasure μ ∧ μ Sᶜ = 0 ∧ (∀ i, Integrable (g i) μ) ∧
    μ.real Set.univ = p.1 ∧ ∀ i, ∫ ξ, g i ξ ∂μ ≤ p.2 i}

/-- Definitional set equality for `Optimization.momentCone`. -/
lemma momentCone_def (S : Set Ξ) (g : ι → Ξ → ℝ) :
    momentCone S g =
      {p | ∃ μ : Measure Ξ, IsFiniteMeasure μ ∧ μ Sᶜ = 0 ∧ (∀ i, Integrable (g i) μ) ∧
        μ.real Set.univ = p.1 ∧ ∀ i, ∫ ξ, g i ξ ∂μ ≤ p.2 i} := rfl

/-- Characterization of membership in `Optimization.momentCone`. -/
@[simp, grind =]
lemma mem_momentCone_iff {S : Set Ξ} {g : ι → Ξ → ℝ} {p : ℝ × (ι → ℝ)} :
    p ∈ momentCone S g ↔
      ∃ μ : Measure Ξ, IsFiniteMeasure μ ∧ μ Sᶜ = 0 ∧ (∀ i, Integrable (g i) μ) ∧
        μ.real Set.univ = p.1 ∧ ∀ i, ∫ ξ, g i ξ ∂μ ≤ p.2 i := .rfl

/-- Zero belongs to `Optimization.momentCone S g`, witnessed by the zero measure. -/
theorem zero_mem_momentCone (S : Set Ξ) (g : ι → Ξ → ℝ) :
    (0 : ℝ × (ι → ℝ)) ∈ momentCone S g :=
  ⟨0, inferInstance, by simp, fun _ ↦ integrable_zero_measure, by simp, fun _ ↦ by simp⟩

/-- `Optimization.momentCone S g` is closed under addition. -/
theorem add_mem_momentCone {S : Set Ξ} {g : ι → Ξ → ℝ} {p q : ℝ × (ι → ℝ)}
    (hp : p ∈ momentCone S g) (hq : q ∈ momentCone S g) :
    p + q ∈ momentCone S g := by
  obtain ⟨μ₁, hfin₁, hsupp₁, hint₁, hmass₁, hle₁⟩ := hp
  obtain ⟨μ₂, hfin₂, hsupp₂, hint₂, hmass₂, hle₂⟩ := hq
  refine ⟨μ₁ + μ₂, inferInstance, by simp [hsupp₁, hsupp₂],
    fun i ↦ (hint₁ i).add_measure (hint₂ i), ?_, fun i ↦ ?_⟩
  · rw [measureReal_add_apply, hmass₁, hmass₂, Prod.fst_add]
  · rw [integral_add_measure (hint₁ i) (hint₂ i), Prod.snd_add, Pi.add_apply]
    exact add_le_add (hle₁ i) (hle₂ i)

private lemma isFiniteMeasure_ofReal_smul (μ : Measure Ξ) [IsFiniteMeasure μ] (t : ℝ) :
    IsFiniteMeasure (ENNReal.ofReal t • μ) := by
  refine ⟨?_⟩
  rw [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top μ Set.univ)

/-- `Optimization.momentCone S g` is closed under nonnegative scalar multiplication. -/
theorem smul_mem_momentCone {S : Set Ξ} {g : ι → Ξ → ℝ} {t : ℝ} (ht : 0 ≤ t)
    {p : ℝ × (ι → ℝ)} (hp : p ∈ momentCone S g) :
    t • p ∈ momentCone S g := by
  obtain ⟨μ, hfin, hsupp, hint, hmass, hle⟩ := hp
  refine ⟨ENNReal.ofReal t • μ, isFiniteMeasure_ofReal_smul μ t, by simp [hsupp],
    fun i ↦ (hint i).smul_measure ENNReal.ofReal_ne_top, ?_, fun i ↦ ?_⟩
  · rw [measureReal_ennreal_smul_apply, ENNReal.toReal_ofReal ht, hmass, Prod.smul_fst,
      smul_eq_mul]
  · rw [integral_smul_measure, ENNReal.toReal_ofReal ht, smul_eq_mul, Prod.smul_snd, Pi.smul_apply,
      smul_eq_mul]
    exact mul_le_mul_of_nonneg_left (hle i) ht

/-- `Optimization.momentCone S g` is a convex subset of `ℝ × (ι → ℝ)`. -/
theorem convex_momentCone (S : Set Ξ) (g : ι → Ξ → ℝ) : Convex ℝ (momentCone S g) := by
  intro p hp q hq a b ha hb _
  exact add_mem_momentCone (smul_mem_momentCone ha hp) (smul_mem_momentCone hb hq)

/-- If `ι` is finite and `μ₀` is a moment Slater point for `(S, g, c)`, then `(1, c)` lies in
the topological interior of `Optimization.momentCone S g`, without any interiority or topological
assumptions on `S`. -/
theorem one_prod_mem_interior_momentCone_of_slater [Finite ι] {S : Set Ξ} {g : ι → Ξ → ℝ}
    {c : ι → ℝ} {μ₀ : Measure Ξ} (hμ₀ : IsMomentSlaterPoint S g c μ₀) :
    ((1 : ℝ), c) ∈ interior (momentCone S g) := by
  obtain ⟨hprob, hsupp, hint, hlt⟩ := hμ₀
  let m : ι → ℝ := fun i ↦ ∫ ξ, g i ξ ∂μ₀
  let U : Set (ℝ × (ι → ℝ)) :=
    {p | 0 < p.1} ∩ ⋂ i : ι, {p | 0 < p.2 i - p.1 * m i}
  have hU_open : IsOpen U := by
    refine (isOpen_lt continuous_const continuous_fst).inter (isOpen_iInter_of_finite fun i ↦ ?_)
    exact isOpen_lt continuous_const
      (((continuous_apply i).comp continuous_snd).sub (continuous_fst.mul continuous_const))
  have h1c_mem : ((1 : ℝ), c) ∈ U := by
    refine ⟨Set.mem_ofPred.mpr zero_lt_one, Set.mem_iInter.mpr fun i ↦ ?_⟩
    simpa [m] using sub_pos.mpr (hlt i)
  refine mem_interior_iff_mem_nhds.mpr (Filter.mem_of_superset (hU_open.mem_nhds h1c_mem) ?_)
  rintro ⟨a, b⟩ ⟨ha_pos, hb_lt⟩
  have ha_lt : 0 < a := ha_pos
  have hlt_i : ∀ i, a * m i < b i := fun i ↦ sub_pos.mp (Set.mem_iInter.mp hb_lt i)
  refine ⟨ENNReal.ofReal a • μ₀, isFiniteMeasure_ofReal_smul μ₀ a, by simp [hsupp],
    fun i ↦ (hint i).smul_measure ENNReal.ofReal_ne_top, ?_, fun i ↦ ?_⟩
  · rw [measureReal_ennreal_smul_apply, ENNReal.toReal_ofReal ha_lt.le, Measure.real,
      hprob.measure_univ, ENNReal.toReal_one, mul_one]
  · rw [integral_smul_measure, ENNReal.toReal_ofReal ha_lt.le, smul_eq_mul]
    exact (hlt_i i).le

end SlaterAndMomentCone

/-! ### 3. Dual Objective, Weak Duality, Strong Moment Duality, and Multiplier Bounds -/

section DualObjective

variable {Ξ ι : Type*}

/-- The Lagrangian dual objective of the moment optimization problem at dual multiplier
`ψ : ι → ℝ`: `∑ i, ψ i * c i + sSup ((fun ξ ↦ f ξ - ∑ i, ψ i * g i ξ) '' S)`. -/
noncomputable def momentDualObj [Fintype ι] (S : Set Ξ) (g : ι → Ξ → ℝ) (c : ι → ℝ)
    (f : Ξ → ℝ) (ψ : ι → ℝ) : ℝ :=
  ∑ i, ψ i * c i + sSup ((fun ξ ↦ f ξ - ∑ i, ψ i * g i ξ) '' S)

/-- Definitional formula for `Optimization.momentDualObj`. -/
lemma momentDualObj_def [Fintype ι] (S : Set Ξ) (g : ι → Ξ → ℝ) (c : ι → ℝ)
    (f : Ξ → ℝ) (ψ : ι → ℝ) :
    momentDualObj S g c f ψ =
      ∑ i, ψ i * c i + sSup ((fun ξ ↦ f ξ - ∑ i, ψ i * g i ξ) '' S) := rfl

/-- Evaluation formula for `Optimization.momentDualObj`. -/
@[simp, grind =]
lemma momentDualObj_apply [Fintype ι] (S : Set Ξ) (g : ι → Ξ → ℝ) (c : ι → ℝ)
    (f : Ξ → ℝ) (ψ : ι → ℝ) :
    momentDualObj S g c f ψ =
      ∑ i, ψ i * c i + sSup ((fun ξ ↦ f ξ - ∑ i, ψ i * g i ξ) '' S) := rfl

end DualObjective

section Duality

variable {Ξ ι : Type*} [MeasurableSpace Ξ]

/-- **Pointwise weak moment duality**: for any feasible measure `μ ∈ momentAmbiguitySet S g c`
integrating `f` and any nonnegative dual multiplier `ψ ≥ 0` with bounded Lagrangian slack on `S`,
`∫ ξ, f ξ ∂μ ≤ momentDualObj S g c f ψ`. -/
theorem integral_le_momentDualObj [Fintype ι] {S : Set Ξ} {g : ι → Ξ → ℝ} {c : ι → ℝ}
    {f : Ξ → ℝ} {μ : Measure Ξ} {ψ : ι → ℝ}
    (hμ : μ ∈ momentAmbiguitySet S g c) (hf : Integrable f μ)
    (hψ : ∀ i, 0 ≤ ψ i) (hbdd : BddAbove ((fun ξ ↦ f ξ - ∑ i, ψ i * g i ξ) '' S)) :
    ∫ ξ, f ξ ∂μ ≤ momentDualObj S g c f ψ := by
  obtain ⟨hprob, hsupp, hint, hle⟩ := hμ
  let M : ℝ := sSup ((fun ξ ↦ f ξ - ∑ i, ψ i * g i ξ) '' S)
  have hae : ∀ᵐ ξ ∂μ, f ξ - ∑ i, ψ i * g i ξ ≤ M :=
    (ae_iff.mpr hsupp).mono fun ξ hξ ↦ le_csSup hbdd ⟨ξ, hξ, rfl⟩
  have hint_sum : Integrable (fun ξ ↦ ∑ i, ψ i * g i ξ) μ :=
    integrable_finsetSum _ fun i _ ↦ (hint i).const_mul (ψ i)
  have hint_diff : Integrable (fun ξ ↦ f ξ - ∑ i, ψ i * g i ξ) μ := hf.sub hint_sum
  have hmono : ∫ ξ, (f ξ - ∑ i, ψ i * g i ξ) ∂μ ≤ M := by
    calc ∫ ξ, (f ξ - ∑ i, ψ i * g i ξ) ∂μ
        ≤ ∫ _, M ∂μ := integral_mono_ae hint_diff (integrable_const M) hae
      _ = M := by simp
  have hdiff_eq :
      ∫ ξ, (f ξ - ∑ i, ψ i * g i ξ) ∂μ =
        ∫ ξ, f ξ ∂μ - ∑ i, ψ i * ∫ ξ, g i ξ ∂μ := by
    rw [integral_sub hf hint_sum, integral_finsetSum _ fun i _ ↦ (hint i).const_mul (ψ i)]
    simp_rw [integral_const_mul]
  have hsum_le : ∑ i, ψ i * ∫ ξ, g i ξ ∂μ ≤ ∑ i, ψ i * c i :=
    Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hle i) (hψ i)
  rw [momentDualObj_apply]
  linarith [hdiff_eq]

/-- **Weak moment duality (sup–inf inequality)**: when both the primal ambiguity set and the set
of dual-feasible multipliers are nonempty, the primal supremum is at most the dual infimum. -/
theorem sSup_integral_le_sInf_momentDualObj [Fintype ι] {S : Set Ξ} {g : ι → Ξ → ℝ} {c : ι → ℝ}
    {f : Ξ → ℝ} (hneP : (momentAmbiguitySet S g c).Nonempty)
    (hneD : {ψ : ι → ℝ | (∀ i, 0 ≤ ψ i) ∧
      BddAbove ((fun ξ ↦ f ξ - ∑ i, ψ i * g i ξ) '' S)}.Nonempty)
    (hf : ∀ μ ∈ momentAmbiguitySet S g c, Integrable f μ) :
    sSup ((fun μ ↦ ∫ ξ, f ξ ∂μ) '' momentAmbiguitySet S g c) ≤
      sInf (momentDualObj S g c f ''
        {ψ : ι → ℝ | (∀ i, 0 ≤ ψ i) ∧ BddAbove ((fun ξ ↦ f ξ - ∑ i, ψ i * g i ξ) '' S)}) := by
  refine le_csInf (hneD.image _) ?_
  rintro _ ⟨ψ, ⟨hψ, hbdd⟩, rfl⟩
  refine csSup_le (hneP.image _) ?_
  rintro _ ⟨μ, hμ, rfl⟩
  exact integral_le_momentDualObj hμ (hf μ hμ) hψ hbdd

/-- **Strong moment duality and dual attainment under Slater**: over a space with measurable
singletons and finite constraint index `ι`, if `μ₀` is a moment Slater point, `f` is integrable
against every measure in `momentAmbiguitySet S g c`, and the primal objective is bounded above on
`momentAmbiguitySet S g c`, then there exists an optimal dual multiplier `ψ ≥ 0` attaining the
exact primal supremum. -/
theorem exists_momentDualObj_eq_sSup_integral_of_slater [MeasurableSingletonClass Ξ] [Fintype ι]
    {S : Set Ξ} {g : ι → Ξ → ℝ} {c : ι → ℝ} {f : Ξ → ℝ} {μ₀ : Measure Ξ}
    (hμ₀ : IsMomentSlaterPoint S g c μ₀)
    (hf : ∀ μ ∈ momentAmbiguitySet S g c, Integrable f μ)
    (hbdd : BddAbove ((fun μ ↦ ∫ ξ, f ξ ∂μ) '' momentAmbiguitySet S g c)) :
    ∃ ψ : ι → ℝ, (∀ i, 0 ≤ ψ i) ∧
      BddAbove ((fun ξ ↦ f ξ - ∑ i, ψ i * g i ξ) '' S) ∧
      momentDualObj S g c f ψ = sSup ((fun μ ↦ ∫ ξ, f ξ ∂μ) '' momentAmbiguitySet S g c) := by
  have : IsProbabilityMeasure μ₀ := hμ₀.1
  let pStar : ℝ := sSup ((fun μ ↦ ∫ ξ, f ξ ∂μ) '' momentAmbiguitySet S g c)
  have hS_ne : S.Nonempty := by
    by_contra hS
    rw [Set.not_nonempty_iff_eq_empty] at hS
    have h1 : μ₀ Sᶜ = 1 := by simp [hS, hμ₀.1.measure_univ]
    rw [hμ₀.2.1] at h1
    exact zero_ne_one h1
  let H := WithLp 2 (ℝ × WithLp 2 (EuclideanSpace ℝ ι × ℝ))
  let pack (a : ℝ) (b : ι → ℝ) (d : ℝ) : H :=
    WithLp.toLp 2 (a, WithLp.toLp 2 (WithLp.toLp 2 b, d))
  have hinner (α : ℝ) (y : EuclideanSpace ℝ ι) (γ a : ℝ) (b : ι → ℝ) (d : ℝ) :
      inner ℝ (pack α y γ) (pack a b d) = α * a + (∑ i, y i * b i) + γ * d := by
    have hsub : inner ℝ (WithLp.toLp 2 (y, γ)) (WithLp.toLp 2 (WithLp.toLp 2 b, d)) =
        (∑ i, y i * b i) + γ * d := by
      rw [WithLp.prod_inner_apply]
      simp [PiLp.inner_apply, mul_comm]
    rw [WithLp.prod_inner_apply, hsub]
    simp [pack, mul_comm]
    ring
  let Valid (μ : Measure Ξ) : Prop :=
    IsFiniteMeasure μ ∧ μ Sᶜ = 0 ∧ (∀ i, Integrable (g i) μ) ∧ Integrable f μ
  let W : Set H :=
    {z | ∃ (μ : Measure Ξ) (s : ι → ℝ) (ε : ℝ),
      Valid μ ∧ (∀ i, 0 ≤ s i) ∧ 0 < ε ∧
        z = pack (μ.real Set.univ - 1) (fun i ↦ ∫ ξ, g i ξ ∂μ + s i - c i)
          (pStar - ∫ ξ, f ξ ∂μ + ε)}
  have hW_ne : W.Nonempty :=
    ⟨pack (μ₀.real Set.univ - 1) (fun i ↦ ∫ ξ, g i ξ ∂μ₀ + 0 - c i)
        (pStar - ∫ ξ, f ξ ∂μ₀ + 1),
      μ₀, 0, 1,
      ⟨inferInstance, hμ₀.2.1, hμ₀.2.2.1, hf μ₀ hμ₀.mem_momentAmbiguitySet⟩,
      fun _ ↦ le_rfl, zero_lt_one, rfl⟩
  have hW_conv : Convex ℝ W := by
    rintro _ ⟨μ₁, s₁, ε₁, hV₁, hs₁, hε₁, rfl⟩ _ ⟨μ₂, s₂, ε₂, hV₂, hs₂, hε₂, rfl⟩
      u v hu hv huv
    rcases hV₁ with ⟨hfin₁, hsupp₁, hg₁, hf₁⟩
    rcases hV₂ with ⟨hfin₂, hsupp₂, hg₂, hf₂⟩
    let μ : Measure Ξ := ENNReal.ofReal u • μ₁ + ENNReal.ofReal v • μ₂
    have hfinU : IsFiniteMeasure (ENNReal.ofReal u • μ₁) := isFiniteMeasure_ofReal_smul μ₁ u
    have hfinV : IsFiniteMeasure (ENNReal.ofReal v • μ₂) := isFiniteMeasure_ofReal_smul μ₂ v
    have hV : Valid μ :=
      ⟨inferInstance, by simp [μ, hsupp₁, hsupp₂],
        fun i ↦ ((hg₁ i).smul_measure ENNReal.ofReal_ne_top).add_measure
          ((hg₂ i).smul_measure ENNReal.ofReal_ne_top),
        (hf₁.smul_measure ENNReal.ofReal_ne_top).add_measure
          (hf₂.smul_measure ENNReal.ofReal_ne_top)⟩
    have hε : 0 < u * ε₁ + v * ε₂ := by
      rcases eq_or_lt_of_le hu with rfl | hu'
      · rw [zero_add] at huv; subst huv; linarith
      · exact add_pos_of_pos_of_nonneg (mul_pos hu' hε₁) (mul_nonneg hv hε₂.le)
    refine ⟨μ, fun i ↦ u * s₁ i + v * s₂ i, u * ε₁ + v * ε₂, hV,
      fun i ↦ add_nonneg (mul_nonneg hu (hs₁ i)) (mul_nonneg hv (hs₂ i)), hε, ?_⟩
    apply (WithLp.equiv 2 _).injective
    refine Prod.ext ?_ ((WithLp.equiv 2 _).injective (Prod.ext
      ((WithLp.equiv 2 _).injective (funext fun i ↦ ?_)) ?_))
    · change u * (μ₁.real Set.univ - 1) + v * (μ₂.real Set.univ - 1) = μ.real Set.univ - 1
      dsimp [μ]
      rw [measureReal_add_apply (measure_ne_top _ _) (measure_ne_top _ _),
        measureReal_ennreal_smul_apply, measureReal_ennreal_smul_apply,
        ENNReal.toReal_ofReal hu, ENNReal.toReal_ofReal hv]
      linarith
    · change u * (∫ ξ, g i ξ ∂μ₁ + s₁ i - c i) + v * (∫ ξ, g i ξ ∂μ₂ + s₂ i - c i) =
        ∫ ξ, g i ξ ∂μ + (u * s₁ i + v * s₂ i) - c i
      dsimp [μ]
      rw [integral_add_measure ((hg₁ i).smul_measure ENNReal.ofReal_ne_top)
          ((hg₂ i).smul_measure ENNReal.ofReal_ne_top),
        integral_smul_measure, integral_smul_measure, ENNReal.toReal_ofReal hu,
        ENNReal.toReal_ofReal hv, smul_eq_mul, smul_eq_mul]
      calc u * (∫ ξ, g i ξ ∂μ₁ + s₁ i - c i) + v * (∫ ξ, g i ξ ∂μ₂ + s₂ i - c i)
          = (u * ∫ ξ, g i ξ ∂μ₁ + v * ∫ ξ, g i ξ ∂μ₂) +
              (u * s₁ i + v * s₂ i) - (u + v) * c i := by ring
        _ = (u * ∫ ξ, g i ξ ∂μ₁ + v * ∫ ξ, g i ξ ∂μ₂) +
              (u * s₁ i + v * s₂ i) - c i := by rw [huv, one_mul]
    · change u * (pStar - ∫ ξ, f ξ ∂μ₁ + ε₁) + v * (pStar - ∫ ξ, f ξ ∂μ₂ + ε₂) =
        pStar - ∫ ξ, f ξ ∂μ + (u * ε₁ + v * ε₂)
      dsimp [μ]
      rw [integral_add_measure (hf₁.smul_measure ENNReal.ofReal_ne_top)
          (hf₂.smul_measure ENNReal.ofReal_ne_top),
        integral_smul_measure, integral_smul_measure, ENNReal.toReal_ofReal hu,
        ENNReal.toReal_ofReal hv, smul_eq_mul, smul_eq_mul]
      calc u * (pStar - ∫ ξ, f ξ ∂μ₁ + ε₁) + v * (pStar - ∫ ξ, f ξ ∂μ₂ + ε₂)
          = (u + v) * pStar - (u * ∫ ξ, f ξ ∂μ₁ + v * ∫ ξ, f ξ ∂μ₂) +
              (u * ε₁ + v * ε₂) := by ring
        _ = pStar - (u * ∫ ξ, f ξ ∂μ₁ + v * ∫ ξ, f ξ ∂μ₂) + (u * ε₁ + v * ε₂) := by
          rw [huv, one_mul]
  have h0_not_mem : (0 : H) ∉ W := by
    rintro ⟨μ, s, ε, ⟨hfin, hsupp, hg, hfμ⟩, hs, hε, heq⟩
    have h1 : μ.real Set.univ - 1 = 0 := congrArg (fun z : H ↦ z.fst) heq.symm
    have h2 : ∀ i, ∫ ξ, g i ξ ∂μ + s i - c i = 0 := fun i ↦
      congrFun (congrArg (fun z : H ↦ (z.snd.fst : ι → ℝ)) heq.symm) i
    have h3 : pStar - ∫ ξ, f ξ ∂μ + ε = 0 := congrArg (fun z : H ↦ z.snd.snd) heq.symm
    have hprob : IsProbabilityMeasure μ := ⟨by
      rw [← ENNReal.ofReal_toReal (measure_ne_top μ Set.univ), ← measureReal_def,
        sub_eq_zero.mp h1, ENNReal.ofReal_one]⟩
    have hmem : μ ∈ momentAmbiguitySet S g c :=
      ⟨hprob, hsupp, hg, fun i ↦ by linarith [h2 i, hs i]⟩
    have hle : ∫ ξ, f ξ ∂μ ≤ pStar := le_csSup hbdd ⟨μ, hmem, rfl⟩
    linarith
  obtain ⟨v, hv0, hvW⟩ := hW_conv.exists_ne_zero_forall_inner_nonneg hW_ne h0_not_mem
  let α : ℝ := v.fst
  let ψ₀ : EuclideanSpace ℝ ι := v.snd.fst
  let γ : ℝ := v.snd.snd
  have hv_eq : v = pack α ψ₀ γ := (WithLp.equiv 2 _).injective
    (Prod.ext rfl ((WithLp.equiv 2 _).injective (Prod.ext rfl rfl)))
  have hsep {μ : Measure Ξ} (hV : Valid μ) {s : ι → ℝ} (hs : ∀ i, 0 ≤ s i)
      {ε : ℝ} (hε : 0 < ε) :
      0 ≤ α * (μ.real Set.univ - 1) + (∑ i, ψ₀ i * (∫ ξ, g i ξ ∂μ + s i - c i)) +
        γ * (pStar - ∫ ξ, f ξ ∂μ + ε) := by
    have hle := hvW _ ⟨μ, s, ε, hV, hs, hε, rfl⟩
    rw [hv_eq, hinner] at hle
    exact hle
  have hV₀ : Valid μ₀ :=
    ⟨inferInstance, hμ₀.2.1, hμ₀.2.2.1, hf μ₀ hμ₀.mem_momentAmbiguitySet⟩
  have hV_zero : Valid (0 : Measure Ξ) :=
    ⟨inferInstance, by simp, fun _ ↦ integrable_zero_measure, integrable_zero_measure⟩
  have hγ_nonneg : 0 ≤ γ := by
    by_contra hγ; push Not at hγ
    let A : ℝ := α * (μ₀.real Set.univ - 1) + (∑ i, ψ₀ i * (∫ ξ, g i ξ ∂μ₀ - c i)) +
      γ * (pStar - ∫ ξ, f ξ ∂μ₀)
    let ε : ℝ := (|A| + 1) / (-γ)
    have hε : 0 < ε := div_pos (by positivity) (neg_pos.mpr hγ)
    have hle := hsep hV₀ (s := 0) (fun _ ↦ le_rfl) hε
    simp only [Pi.zero_apply, add_zero] at hle
    have hcancel : γ * ε = -(|A| + 1) := by
      have hne : γ ≠ 0 := hγ.ne
      dsimp [ε]; field_simp
    have hsplit : α * (μ₀.real Set.univ - 1) + (∑ i, ψ₀ i * (∫ ξ, g i ξ ∂μ₀ - c i)) +
        γ * (pStar - ∫ ξ, f ξ ∂μ₀ + ε) = A + γ * ε := by dsimp [A]; ring
    linarith [le_abs_self A]
  have hψ₀_nonneg : ∀ j, 0 ≤ ψ₀ j := by
    intro j
    by_contra hj; push Not at hj
    classical
    let A : ℝ := α * (μ₀.real Set.univ - 1) + (∑ i, ψ₀ i * (∫ ξ, g i ξ ∂μ₀ - c i)) +
      γ * (pStar - ∫ ξ, f ξ ∂μ₀ + 1)
    let t : ℝ := (|A| + 1) / (-ψ₀ j)
    have ht : 0 < t := div_pos (by positivity) (neg_pos.mpr hj)
    let s : ι → ℝ := fun i ↦ if i = j then t else 0
    have hs : ∀ i, 0 ≤ s i := fun i ↦ by dsimp [s]; split_ifs <;> linarith
    have hle := hsep hV₀ hs zero_lt_one
    have hsum : ∑ i, ψ₀ i * (∫ ξ, g i ξ ∂μ₀ + s i - c i) =
        (∑ i, ψ₀ i * (∫ ξ, g i ξ ∂μ₀ - c i)) + ψ₀ j * t := by
      calc ∑ i, ψ₀ i * (∫ ξ, g i ξ ∂μ₀ + s i - c i)
          = ∑ i, (ψ₀ i * (∫ ξ, g i ξ ∂μ₀ - c i) + ψ₀ i * s i) := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_; ring
        _ = (∑ i, ψ₀ i * (∫ ξ, g i ξ ∂μ₀ - c i)) + ∑ i, ψ₀ i * s i := Finset.sum_add_distrib
        _ = (∑ i, ψ₀ i * (∫ ξ, g i ξ ∂μ₀ - c i)) + ψ₀ j * t := by
            congr 1; simp [s]
    have hcancel : ψ₀ j * t = -(|A| + 1) := by
      have hne : ψ₀ j ≠ 0 := hj.ne
      dsimp [t]; field_simp
    rw [hsum] at hle
    have hsplit : α * (μ₀.real Set.univ - 1) +
        ((∑ i, ψ₀ i * (∫ ξ, g i ξ ∂μ₀ - c i)) + ψ₀ j * t) +
        γ * (pStar - ∫ ξ, f ξ ∂μ₀ + 1) = A + ψ₀ j * t := by dsimp [A]; ring
    linarith [le_abs_self A]
  have hγ_pos : 0 < γ := by
    refine lt_of_le_of_ne hγ_nonneg fun h0 ↦ ?_
    have hγ0 : γ = 0 := h0.symm
    have hμ₀_real : μ₀.real Set.univ = 1 := by
      rw [Measure.real, hμ₀.1.measure_univ, ENNReal.toReal_one]
    have hμ₀_sum : 0 ≤ ∑ i, ψ₀ i * (∫ ξ, g i ξ ∂μ₀ - c i) := by
      have hle := hsep hV₀ (s := 0) (fun _ ↦ le_rfl) zero_lt_one
      simpa [hμ₀_real, hγ0] using hle
    have hterm_nonpos : ∀ i ∈ Finset.univ, ψ₀ i * (∫ ξ, g i ξ ∂μ₀ - c i) ≤ 0 := fun i _ ↦
      mul_nonpos_of_nonneg_of_nonpos (hψ₀_nonneg i) (sub_nonpos.mpr (hμ₀.2.2.2 i).le)
    have hterm_zero : ∀ i, ψ₀ i * (∫ ξ, g i ξ ∂μ₀ - c i) = 0 := fun i ↦
      (Finset.sum_eq_zero_iff_of_nonpos hterm_nonpos).mp
        (le_antisymm (Finset.sum_nonpos hterm_nonpos) hμ₀_sum) i (Finset.mem_univ i)
    have hψ₀_zero : ψ₀ = 0 := by
      ext i
      exact (mul_eq_zero.mp (hterm_zero i)).resolve_right (sub_ne_zero.mpr (hμ₀.2.2.2 i).ne)
    have hα_nonpos : α ≤ 0 := by
      have hle := hsep hV_zero (s := 0) (fun _ ↦ le_rfl) zero_lt_one
      simp only [measureReal_zero_apply, zero_sub, mul_neg, mul_one, Pi.zero_apply, add_zero,
        hψ₀_zero, WithLp.ofLp_zero, zero_mul, Finset.sum_const_zero, hγ0] at hle
      linarith
    have hfinTwo : IsFiniteMeasure (ENNReal.ofReal 2 • μ₀) :=
      isFiniteMeasure_ofReal_smul μ₀ 2
    have hV_two : Valid (ENNReal.ofReal 2 • μ₀) :=
      ⟨hfinTwo, by simp [hμ₀.2.1],
        fun i ↦ (hμ₀.2.2.1 i).smul_measure ENNReal.ofReal_ne_top,
        (hf μ₀ hμ₀.mem_momentAmbiguitySet).smul_measure ENNReal.ofReal_ne_top⟩
    have hα_nonneg : 0 ≤ α := by
      have hle := hsep hV_two (s := 0) (fun _ ↦ le_rfl) zero_lt_one
      rw [measureReal_ennreal_smul_apply, ENNReal.toReal_ofReal (by norm_num), hμ₀_real] at hle
      simp only [hψ₀_zero, WithLp.ofLp_zero, Pi.zero_apply, zero_mul, Finset.sum_const_zero,
        add_zero, hγ0] at hle
      linarith
    have hα_zero : α = 0 := le_antisymm hα_nonpos hα_nonneg
    apply hv0
    rw [hv_eq]
    apply (WithLp.equiv 2 _).injective
    refine Prod.ext hα_zero ((WithLp.equiv 2 _).injective (Prod.ext ?_ hγ0))
    exact hψ₀_zero
  let ψ : ι → ℝ := fun i ↦ γ⁻¹ * ψ₀ i
  have hψ_nonneg : ∀ i, 0 ≤ ψ i := fun i ↦ mul_nonneg (inv_nonneg.mpr hγ_pos.le) (hψ₀_nonneg i)
  have hbound : ∀ ξ ∈ S, f ξ - ∑ i, ψ i * g i ξ ≤ pStar - ∑ i, ψ i * c i := by
    intro ξ hξ
    have hVξ : Valid (Measure.dirac ξ) :=
      ⟨inferInstance,
        by rw [Measure.dirac_apply, Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hξ)],
        fun _ ↦ integrable_dirac (by simp), integrable_dirac (by simp)⟩
    have hineq : ∀ ε : ℝ, 0 < ε →
        0 ≤ (∑ i, ψ i * (g i ξ - c i)) + (pStar - f ξ) + ε := by
      intro ε hε
      have hle := mul_nonneg (inv_nonneg.mpr hγ_pos.le) (hsep hVξ (s := 0) (fun _ ↦ le_rfl) hε)
      have hdirac1 : (Measure.dirac ξ).real Set.univ = 1 := by simp [Measure.real]
      simp only [hdirac1, sub_self, mul_zero, zero_add, Pi.zero_apply, add_zero,
        integral_dirac] at hle
      have hrew : γ⁻¹ * ((∑ i, ψ₀ i * (g i ξ - c i)) + γ * (pStar - f ξ + ε)) =
          (∑ i, ψ i * (g i ξ - c i)) + (pStar - f ξ) + ε := by
        rw [mul_add, Finset.mul_sum]
        have h1 : ∀ i, γ⁻¹ * (ψ₀ i * (g i ξ - c i)) = ψ i * (g i ξ - c i) := fun i ↦ by
          dsimp [ψ]; ring
        simp_rw [h1]
        have hne : γ ≠ 0 := hγ_pos.ne'
        field_simp; ring
      rwa [hrew] at hle
    have hnonneg : 0 ≤ (∑ i, ψ i * (g i ξ - c i)) + (pStar - f ξ) := by
      have hle := le_of_forall_pos_le_add (a := -((∑ i, ψ i * (g i ξ - c i)) + (pStar - f ξ)))
        (b := 0) fun ε hε ↦ by linarith [hineq ε hε]
      linarith
    have hsum_eq : ∑ i, ψ i * (g i ξ - c i) = (∑ i, ψ i * g i ξ) - ∑ i, ψ i * c i := by
      simp_rw [mul_sub, Finset.sum_sub_distrib]
    linarith [hsum_eq]
  have hψ_bdd : BddAbove ((fun ξ ↦ f ξ - ∑ i, ψ i * g i ξ) '' S) :=
    ⟨pStar - ∑ i, ψ i * c i, Set.forall_mem_image.mpr hbound⟩
  have hdual_le : momentDualObj S g c f ψ ≤ pStar := by
    rw [momentDualObj_apply]
    have hsSup_le : sSup ((fun ξ ↦ f ξ - ∑ i, ψ i * g i ξ) '' S) ≤ pStar - ∑ i, ψ i * c i :=
      csSup_le (hS_ne.image _) (Set.forall_mem_image.mpr hbound)
    linarith
  have hpStar_le : pStar ≤ momentDualObj S g c f ψ :=
    csSup_le (Set.Nonempty.image _ ⟨μ₀, hμ₀.mem_momentAmbiguitySet⟩) fun _ ⟨μ, hμ, hμeq⟩ ↦
      hμeq ▸ integral_le_momentDualObj hμ (hf μ hμ) hψ_nonneg hψ_bdd
  exact ⟨ψ, hψ_nonneg, hψ_bdd, le_antisymm hdual_le hpStar_le⟩

/-- **Strong moment duality (inf = sup)** under the Slater condition: over a space with
measurable singletons and finite constraint index `ι`, if a moment Slater point exists and `f` is
integrable and bounded in expectation over `momentAmbiguitySet S g c`, then the dual infimum equals
the primal supremum. -/
theorem sInf_momentDualObj_eq_sSup_integral_of_slater [MeasurableSingletonClass Ξ] [Fintype ι]
    {S : Set Ξ} {g : ι → Ξ → ℝ} {c : ι → ℝ} {f : Ξ → ℝ} {μ₀ : Measure Ξ}
    (hμ₀ : IsMomentSlaterPoint S g c μ₀)
    (hf : ∀ μ ∈ momentAmbiguitySet S g c, Integrable f μ)
    (hbdd : BddAbove ((fun μ ↦ ∫ ξ, f ξ ∂μ) '' momentAmbiguitySet S g c)) :
    sInf (momentDualObj S g c f ''
      {ψ : ι → ℝ | (∀ i, 0 ≤ ψ i) ∧ BddAbove ((fun ξ ↦ f ξ - ∑ i, ψ i * g i ξ) '' S)}) =
      sSup ((fun μ ↦ ∫ ξ, f ξ ∂μ) '' momentAmbiguitySet S g c) := by
  obtain ⟨ψ, hψ0, hψbdd, hψeq⟩ := exists_momentDualObj_eq_sSup_integral_of_slater hμ₀ hf hbdd
  have hbddBelow : BddBelow (momentDualObj S g c f ''
      {ψ : ι → ℝ | (∀ i, 0 ≤ ψ i) ∧ BddAbove ((fun ξ ↦ f ξ - ∑ i, ψ i * g i ξ) '' S)}) :=
    ⟨∫ ξ, f ξ ∂μ₀, fun _ ⟨ψ', ⟨hψ'0, hψ'bdd⟩, hψ'eq⟩ ↦
      hψ'eq ▸ integral_le_momentDualObj hμ₀.mem_momentAmbiguitySet
        (hf μ₀ hμ₀.mem_momentAmbiguitySet) hψ'0 hψ'bdd⟩
  refine le_antisymm ?_ (sSup_integral_le_sInf_momentDualObj
    ⟨μ₀, hμ₀.mem_momentAmbiguitySet⟩ ⟨ψ, hψ0, hψbdd⟩ hf)
  exact (csInf_le hbddBelow ⟨ψ, ⟨hψ0, hψbdd⟩, rfl⟩).trans_eq hψeq

/-- **Uniform dual multiplier bound under Slater**: if `μ₀` is a moment Slater point
integrating `f`, then any dual-feasible multiplier `ψ ≥ 0` with `momentDualObj S g c f ψ ≤ U`
satisfies `ψ i ≤ (U - ∫ ξ, f ξ ∂μ₀) / (c i - ∫ ξ, g i ξ ∂μ₀)` for every coordinate `i`. -/
theorem dual_multiplier_le_of_slater [Fintype ι] {S : Set Ξ} {g : ι → Ξ → ℝ} {c : ι → ℝ}
    {f : Ξ → ℝ} {μ₀ : Measure Ξ} (hμ₀ : IsMomentSlaterPoint S g c μ₀) (hf₀ : Integrable f μ₀)
    {ψ : ι → ℝ} (hψ : ∀ i, 0 ≤ ψ i)
    (hbdd : BddAbove ((fun ξ ↦ f ξ - ∑ i, ψ i * g i ξ) '' S))
    {U : ℝ} (hU : momentDualObj S g c f ψ ≤ U) (i : ι) :
    ψ i ≤ (U - ∫ ξ, f ξ ∂μ₀) / (c i - ∫ ξ, g i ξ ∂μ₀) := by
  have : IsProbabilityMeasure μ₀ := hμ₀.1
  have hgap : 0 < c i - ∫ ξ, g i ξ ∂μ₀ := sub_pos.mpr (hμ₀.2.2.2 i)
  refine (le_div_iff₀ hgap).mpr ?_
  let M : ℝ := sSup ((fun ξ ↦ f ξ - ∑ j, ψ j * g j ξ) '' S)
  have hae : ∀ᵐ ξ ∂μ₀, f ξ - ∑ j, ψ j * g j ξ ≤ M :=
    (ae_iff.mpr hμ₀.2.1).mono fun ξ hξ ↦ le_csSup hbdd ⟨ξ, hξ, rfl⟩
  have hint_sum : Integrable (fun ξ ↦ ∑ j, ψ j * g j ξ) μ₀ :=
    integrable_finsetSum _ fun j _ ↦ (hμ₀.2.2.1 j).const_mul (ψ j)
  have hmono : ∫ ξ, (f ξ - ∑ j, ψ j * g j ξ) ∂μ₀ ≤ M := by
    calc ∫ ξ, (f ξ - ∑ j, ψ j * g j ξ) ∂μ₀
        ≤ ∫ _, M ∂μ₀ := integral_mono_ae (hf₀.sub hint_sum) (integrable_const M) hae
      _ = M := by simp
  have hdiff_eq :
      ∫ ξ, (f ξ - ∑ j, ψ j * g j ξ) ∂μ₀ =
        ∫ ξ, f ξ ∂μ₀ - ∑ j, ψ j * ∫ ξ, g j ξ ∂μ₀ := by
    rw [integral_sub hf₀ hint_sum, integral_finsetSum _ fun j _ ↦ (hμ₀.2.2.1 j).const_mul (ψ j)]
    simp_rw [integral_const_mul]
  have hsum_nonneg : ∀ j ∈ Finset.univ, 0 ≤ ψ j * (c j - ∫ ξ, g j ξ ∂μ₀) := fun j _ ↦
    mul_nonneg (hψ j) (sub_nonneg.mpr (hμ₀.2.2.2 j).le)
  have hsingle :
      ψ i * (c i - ∫ ξ, g i ξ ∂μ₀) ≤ ∑ j, ψ j * (c j - ∫ ξ, g j ξ ∂μ₀) :=
    Finset.single_le_sum hsum_nonneg (Finset.mem_univ i)
  have hsum_eq :
      ∑ j, ψ j * (c j - ∫ ξ, g j ξ ∂μ₀) =
        (∑ j, ψ j * c j) - ∑ j, ψ j * ∫ ξ, g j ξ ∂μ₀ := by
    simp_rw [mul_sub, Finset.sum_sub_distrib]
  rw [momentDualObj_apply] at hU
  linarith [hmono, hdiff_eq, hsingle, hsum_eq]

/-- **Support-only specialization (`IsEmpty ι`)**: when there are no moment constraints, the
worst-case expectation over `momentAmbiguitySet S g c` equals `sSup (f '' S)` whenever `S` is
nonempty, `f` is bounded above on `S`, and `f` is integrable against all measures in
`momentAmbiguitySet S g c`. -/
theorem sSup_integral_isEmpty_eq_sSup_on_support [MeasurableSingletonClass Ξ] [IsEmpty ι]
    {S : Set Ξ} {g : ι → Ξ → ℝ} {c : ι → ℝ} {f : Ξ → ℝ}
    (hS : S.Nonempty) (hbdd : BddAbove (f '' S))
    (hf : ∀ μ ∈ momentAmbiguitySet S g c, Integrable f μ) :
    sSup ((fun μ ↦ ∫ ξ, f ξ ∂μ) '' momentAmbiguitySet S g c) = sSup (f '' S) := by
  obtain ⟨ξ₀, hξ₀⟩ := hS
  have hneP : (momentAmbiguitySet S g c).Nonempty :=
    ⟨Measure.dirac ξ₀, dirac_mem_momentAmbiguitySet_iff.mpr ⟨hξ₀, fun i ↦ IsEmpty.elim ‹_› i⟩⟩
  have hle : ∀ μ ∈ momentAmbiguitySet S g c, ∫ ξ, f ξ ∂μ ≤ sSup (f '' S) := by
    intro μ hμ
    have : IsProbabilityMeasure μ := hμ.1
    have hae : ∀ᵐ ξ ∂μ, f ξ ≤ sSup (f '' S) :=
      (ae_iff.mpr hμ.2.1).mono fun ξ hξ ↦ le_csSup hbdd ⟨ξ, hξ, rfl⟩
    calc ∫ ξ, f ξ ∂μ
        ≤ ∫ _, sSup (f '' S) ∂μ := integral_mono_ae (hf μ hμ) (integrable_const _) hae
      _ = sSup (f '' S) := by simp
  have hbddP : BddAbove ((fun μ ↦ ∫ ξ, f ξ ∂μ) '' momentAmbiguitySet S g c) :=
    ⟨sSup (f '' S), Set.forall_mem_image.mpr hle⟩
  refine le_antisymm (csSup_le (hneP.image _) (Set.forall_mem_image.mpr hle))
    (csSup_le (Set.Nonempty.image f ⟨ξ₀, hξ₀⟩) ?_)
  rintro _ ⟨ξ, hξ, rfl⟩
  have hdirac : Measure.dirac ξ ∈ momentAmbiguitySet S g c :=
    dirac_mem_momentAmbiguitySet_iff.mpr ⟨hξ, fun i ↦ IsEmpty.elim ‹_› i⟩
  simpa [integral_dirac] using le_csSup hbddP ⟨Measure.dirac ξ, hdirac, rfl⟩

end Duality

/-! ### 4. Non-Vacuity and Sharpness Witnesses on `[0, 1]` -/

section Witnesses

/-- Positive Slater and strong duality witness on `[0, 1]`: for `S = Set.Icc 0 1`, `ι = Unit`,
`g _ ξ = ξ`, `c _ = 1 / 2`, and `f ξ = ξ`, the point mass `Measure.dirac 0` is a moment Slater
point, `(1, c)` lies in `interior (momentCone S g)`, and the primal supremum equals `1 / 2` and
is attained by the dual multiplier `ψ* _ = 1`. -/
theorem slater_strong_duality_witness_unitInterval :
    let S : Set ℝ := Set.Icc 0 1
    let g : Unit → ℝ → ℝ := fun _ ξ ↦ ξ
    let c : Unit → ℝ := fun _ ↦ 1 / 2
    let f : ℝ → ℝ := fun ξ ↦ ξ
    let ψStar : Unit → ℝ := fun _ ↦ 1
    IsMomentSlaterPoint S g c (Measure.dirac 0) ∧
      ((1 : ℝ), c) ∈ interior (momentCone S g) ∧
      sSup ((fun μ ↦ ∫ ξ, f ξ ∂μ) '' momentAmbiguitySet S g c) = 1 / 2 ∧
      momentDualObj S g c f ψStar = 1 / 2 := by
  intro S g c f ψStar
  have hSlater : IsMomentSlaterPoint S g c (Measure.dirac 0) :=
    ⟨inferInstance,
      by rw [Measure.dirac_apply, Set.indicator_of_notMem (by simp [S])],
      fun _ ↦ integrable_dirac (by simp),
      fun _ ↦ by simp [g, c, integral_dirac]⟩
  have hint : ((1 : ℝ), c) ∈ interior (momentCone S g) :=
    one_prod_mem_interior_momentCone_of_slater hSlater
  have hdiracHalf : Measure.dirac (1 / 2 : ℝ) ∈ momentAmbiguitySet S g c :=
    dirac_mem_momentAmbiguitySet_iff.mpr ⟨⟨by norm_num, by norm_num⟩, fun _ ↦ le_rfl⟩
  have hprimal : sSup ((fun μ ↦ ∫ ξ, f ξ ∂μ) '' momentAmbiguitySet S g c) = 1 / 2 := by
    refine le_antisymm ?_ ?_
    · refine csSup_le (Set.Nonempty.image _ ⟨Measure.dirac 0, hSlater.mem_momentAmbiguitySet⟩) ?_
      rintro _ ⟨μ, hμ, rfl⟩
      exact hμ.2.2.2 ()
    · have hbdd : BddAbove ((fun μ ↦ ∫ ξ, f ξ ∂μ) '' momentAmbiguitySet S g c) :=
        ⟨1 / 2, Set.forall_mem_image.mpr fun μ hμ ↦ hμ.2.2.2 ()⟩
      simpa [f, integral_dirac] using le_csSup hbdd ⟨Measure.dirac (1 / 2), hdiracHalf, rfl⟩
  have hdual : momentDualObj S g c f ψStar = 1 / 2 := by
    have himg : (fun ξ ↦ f ξ - ∑ i : Unit, ψStar i * g i ξ) '' S = {0} := by
      ext y
      simp [f, g, ψStar, S]
    rw [momentDualObj_apply, himg, csSup_singleton]
    simp [ψStar, c]
  exact ⟨hSlater, hint, hprimal, hdual⟩

/-- Boundary-Slater failure witness on `[0, 1]`: for `S = Set.Icc 0 1`, `ι = Unit`,
`g _ ξ = ξ`, and `c _ = 0`, `Measure.dirac 0` is feasible in `momentAmbiguitySet S g c`, yet it
is not a moment Slater point and `(1, c)` does not lie in `interior (momentCone S g)`. -/
theorem boundary_slater_failure_witness_unitInterval :
    let S : Set ℝ := Set.Icc 0 1
    let g : Unit → ℝ → ℝ := fun _ ξ ↦ ξ
    let c : Unit → ℝ := fun _ ↦ 0
    Measure.dirac 0 ∈ momentAmbiguitySet S g c ∧
      ¬ IsMomentSlaterPoint S g c (Measure.dirac 0) ∧
      ((1 : ℝ), c) ∉ interior (momentCone S g) := by
  intro S g c
  have hfeas : Measure.dirac 0 ∈ momentAmbiguitySet S g c :=
    dirac_mem_momentAmbiguitySet_iff.mpr ⟨⟨le_rfl, zero_le_one⟩, fun _ ↦ le_rfl⟩
  have hnotSlater : ¬ IsMomentSlaterPoint S g c (Measure.dirac 0) := by
    intro h
    have hlt := h.2.2.2 ()
    simp [g, c, integral_dirac] at hlt
  have hnotInt : ((1 : ℝ), c) ∉ interior (momentCone S g) := by
    intro hint
    let φ : ℝ → ℝ × (Unit → ℝ) := fun r ↦ ((1 : ℝ), fun _ ↦ r)
    have hcont : Continuous φ := continuous_const.prodMk (continuous_pi fun _ ↦ continuous_id)
    have hnhds : φ ⁻¹' momentCone S g ∈ nhds (0 : ℝ) :=
      hcont.continuousAt.preimage_mem_nhds (by simpa [φ, c] using mem_interior_iff_mem_nhds.mp hint)
    obtain ⟨r, hr_pos, hr_ball⟩ := Metric.mem_nhds_iff.mp hnhds
    have hneg_mem : (-r / 2) ∈ Metric.ball (0 : ℝ) r := by
      rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, neg_div, abs_neg, abs_div,
        abs_of_pos hr_pos, abs_of_pos two_pos]
      linarith
    obtain ⟨μ, hfin, hsupp, hint_g, _, hle⟩ := hr_ball hneg_mem
    have hnonneg : 0 ≤ ∫ ξ, g () ξ ∂μ :=
      integral_nonneg_of_ae ((ae_iff.mpr hsupp).mono fun ξ hξ ↦ hξ.1)
    have hlt : ∫ ξ, g () ξ ∂μ < 0 := by
      have := hle ()
      dsimp [φ] at this
      linarith
    exact not_lt_of_ge hnonneg hlt
  exact ⟨hfeas, hnotSlater, hnotInt⟩

end Witnesses

end Optimization
