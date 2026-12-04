module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.Independence.Basic

import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Discrete Uniform Random Variables and Hoeffding's Convex Comparison

Reusable probability infrastructure for finite-type uniform random variables and Hoeffding's convex
comparison inequality between sampling without replacement and sampling with replacement from a
finite population in an arbitrary real vector space:

1. **Discrete uniform random variables (`IsUniformFintype`)**:
   Characterizes random variables `X : Ω → α` into a finite type `α` whose singleton fibers are
   measurable and carry uniform mass `(Fintype.card α : ℝ≥0∞)⁻¹`, with measurability,
   probability-measure, real-valued fiber measure, Bochner integrability and expectation,
   equivalence-transfer, independent-product (`iIndepFun`), and existence/non-uniform witness APIs.
2. **Hoeffding finite-population convex comparison**:
   For any real vector space `E`, convex set `S : Set E`, convex function `φ : E → ℝ` on `S`,
   embedding `e : Fin m ↪ Fin n`, and population `X : Fin n → E` whose `ℕ`-weighted combinations of
   total weight `m` lie in `S`, the average of `φ (∑ i, X (π (e i)))` over permutations
   `π : Equiv.Perm (Fin n)` (sampling without replacement) is bounded above by the average of
   `φ (∑ i, X (σ i))` over all tuples `σ : Fin m → Fin n` (sampling with replacement). Both
   combinatorial finite-sum and measure-theoretic Bochner-integral formulations are proved, along
   with specializations to `Fin.castLEEmb`, submodules `S : Submodule ℝ E`, `S = Set.univ`, and the
   reversed inequality for concave functions.
3. **Sharpness and reversal witnesses**:
   Concrete witnesses for `n = 2`, `m = 2`, `X = ![1, -1]` showing strict inequality `0 < 2` for
   `x ↦ x ^ 2` and reversed inequality `0 > -2` for `x ↦ -(x ^ 2)`.

## Main declarations

* `ProbabilityTheory.IsUniformFintype`, `ProbabilityTheory.isUniformFintype_def`,
  `ProbabilityTheory.isUniformFintype_iff`
* `ProbabilityTheory.IsUniformFintype.measurable_preimage_singleton`,
  `ProbabilityTheory.IsUniformFintype.measure_preimage_singleton`,
  `ProbabilityTheory.IsUniformFintype.measurable_preimage`,
  `ProbabilityTheory.IsUniformFintype.measurable_of_discrete`,
  `ProbabilityTheory.IsUniformFintype.measure_preimage_finset`,
  `ProbabilityTheory.IsUniformFintype.isProbabilityMeasure`,
  `ProbabilityTheory.IsUniformFintype.isFiniteMeasure`,
  `ProbabilityTheory.IsUniformFintype.measureReal_preimage_singleton`,
  `ProbabilityTheory.IsUniformFintype.measureReal_preimage_finset`,
  `ProbabilityTheory.IsUniformFintype.measureReal_preimage`,
  `ProbabilityTheory.IsUniformFintype.integrable_comp`,
  `ProbabilityTheory.IsUniformFintype.integral_comp`,
  `ProbabilityTheory.IsUniformFintype.comp_equiv`,
  `ProbabilityTheory.isUniformFintype_comp_equiv_iff`,
  `ProbabilityTheory.IsUniformFintype.pi_of_iIndepFun`,
  `ProbabilityTheory.exists_isUniformFintype`,
  `ProbabilityTheory.exists_not_isUniformFintype`
* `ProbabilityTheory.hoeffding_withoutReplacement_le_fixed_sum`,
  `ProbabilityTheory.hoeffding_withoutReplacement_le_withReplacement_sum`,
  `ProbabilityTheory.hoeffding_withoutReplacement_le_withReplacement_sum_castLE`,
  `ProbabilityTheory.hoeffding_withoutReplacement_le_withReplacement_sum_submodule`,
  `ProbabilityTheory.hoeffding_withoutReplacement_le_withReplacement_sum_univ`,
  `ProbabilityTheory.hoeffding_withReplacement_le_withoutReplacement_sum_of_concaveOn`
* `ProbabilityTheory.hoeffding_withoutReplacement_le_withReplacement_integral`,
  `ProbabilityTheory.hoeffding_withoutReplacement_le_withReplacement_integral_castLE`,
  `ProbabilityTheory.hoeffding_withoutReplacement_le_withReplacement_integral_submodule`,
  `ProbabilityTheory.hoeffding_withoutReplacement_le_withReplacement_integral_univ`
* `ProbabilityTheory.hoeffding_witness_strict_convex`,
  `ProbabilityTheory.hoeffding_witness_strict_concave_reversed`
-/

public section

open Finset MeasureTheory Set
open scoped ENNReal

namespace ProbabilityTheory

/-! ### 1. Discrete Uniform Random Variables (`IsUniformFintype`) -/

section UniformFintype

/-- A random variable `X : Ω → α` into a finite type `α` is **uniform** under `μ` if every
singleton fiber `X ⁻¹' {a}` is measurable and has measure `(Fintype.card α : ℝ≥0∞)⁻¹`. -/
def IsUniformFintype {Ω α : Type*} [MeasurableSpace Ω] [Fintype α]
    (X : Ω → α) (μ : Measure Ω) : Prop :=
  (∀ a : α, MeasurableSet (X ⁻¹' {a})) ∧
    ∀ a : α, μ (X ⁻¹' {a}) = (Fintype.card α : ℝ≥0∞)⁻¹

variable {Ω α : Type*} [MeasurableSpace Ω] [Fintype α] {X : Ω → α} {μ : Measure Ω}

/-- Definitional unfolding of `IsUniformFintype`. -/
lemma isUniformFintype_def (X : Ω → α) (μ : Measure Ω) :
    IsUniformFintype X μ =
      ((∀ a : α, MeasurableSet (X ⁻¹' {a})) ∧
        ∀ a : α, μ (X ⁻¹' {a}) = (Fintype.card α : ℝ≥0∞)⁻¹) := by
  rfl

/-- Characterization of `IsUniformFintype`. -/
@[simp, grind =]
lemma isUniformFintype_iff :
    IsUniformFintype X μ ↔
      (∀ a : α, MeasurableSet (X ⁻¹' {a})) ∧
        ∀ a : α, μ (X ⁻¹' {a}) = (Fintype.card α : ℝ≥0∞)⁻¹ := by
  rfl

/-- Every singleton fiber of a discrete uniform random variable is measurable. -/
lemma IsUniformFintype.measurable_preimage_singleton
    (hX : IsUniformFintype X μ) (a : α) : MeasurableSet (X ⁻¹' {a}) :=
  hX.1 a

/-- Every singleton fiber of a discrete uniform random variable has measure
`(Fintype.card α : ℝ≥0∞)⁻¹`. -/
lemma IsUniformFintype.measure_preimage_singleton
    (hX : IsUniformFintype X μ) (a : α) : μ (X ⁻¹' {a}) = (Fintype.card α : ℝ≥0∞)⁻¹ :=
  hX.2 a

/-- The preimage of any subset of `α` under a discrete uniform random variable is measurable. -/
lemma IsUniformFintype.measurable_preimage
    (hX : IsUniformFintype X μ) (s : Set α) : MeasurableSet (X ⁻¹' s) := by
  have hs : X ⁻¹' s = ⋃ a : α, ⋃ (_ : a ∈ s), X ⁻¹' {a} := by ext ω; simp
  rw [hs]
  exact MeasurableSet.iUnion fun a ↦ MeasurableSet.iUnion fun _ ↦ hX.1 a

/-- A finite-type uniform random variable is measurable for any measurable-space instance on `α`
(in particular, the discrete measurable space). -/
lemma IsUniformFintype.measurable_of_discrete [MeasurableSpace α]
    (hX : IsUniformFintype X μ) : Measurable X :=
  fun s _ ↦ hX.measurable_preimage s

/-- Measure of the preimage of a `Finset` under a discrete uniform random variable. -/
lemma IsUniformFintype.measure_preimage_finset
    (hX : IsUniformFintype X μ) (s : Finset α) :
    μ (X ⁻¹' (s : Set α)) = (s.card : ℝ≥0∞) * (Fintype.card α : ℝ≥0∞)⁻¹ := by
  have hs : X ⁻¹' (s : Set α) = ⋃ a ∈ s, X ⁻¹' {a} := by ext ω; simp
  rw [hs, measure_biUnion_finset]
  · simp [hX.2]
  · intro a _ b _ hab
    exact Set.disjoint_left.mpr fun ω ha hb ↦ hab (ha.symm.trans hb)
  · intro a _; exact hX.1 a

/-- A uniform random variable into a nonempty finite type forces `μ` to be a probability measure. -/
lemma IsUniformFintype.isProbabilityMeasure [Nonempty α]
    (hX : IsUniformFintype X μ) : IsProbabilityMeasure μ := by
  constructor
  have h1 : (Set.univ : Set Ω) = X ⁻¹' ((Finset.univ : Finset α) : Set α) := by simp
  rw [h1, hX.measure_preimage_finset, Finset.card_univ]
  exact ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
    (ENNReal.natCast_ne_top _)

/-- Any measure admitting a uniform random variable into a finite type is finite. -/
lemma IsUniformFintype.isFiniteMeasure (hX : IsUniformFintype X μ) : IsFiniteMeasure μ := by
  by_cases hα : Nonempty α
  · have : IsProbabilityMeasure μ := hX.isProbabilityMeasure
    exact inferInstance
  · constructor
    have hempty : (Set.univ : Set Ω) = ∅ := by ext ω; exact False.elim (hα ⟨X ω⟩)
    simp [hempty]

/-- Real-valued measure of a singleton fiber under a discrete uniform random variable. -/
lemma IsUniformFintype.measureReal_preimage_singleton
    (hX : IsUniformFintype X μ) (a : α) :
    μ.real (X ⁻¹' {a}) = (Fintype.card α : ℝ)⁻¹ := by
  rw [Measure.real, hX.2 a, ENNReal.toReal_inv, ENNReal.toReal_natCast]

/-- Real-valued measure of the preimage of a `Finset` under a discrete uniform random variable. -/
lemma IsUniformFintype.measureReal_preimage_finset
    (hX : IsUniformFintype X μ) (s : Finset α) :
    μ.real (X ⁻¹' (s : Set α)) = (s.card : ℝ) / (Fintype.card α : ℝ) := by
  rw [Measure.real, hX.measure_preimage_finset, ENNReal.toReal_mul, ENNReal.toReal_natCast,
    ENNReal.toReal_inv, ENNReal.toReal_natCast, div_eq_mul_inv]

/-- Real-valued measure of the preimage of a set under a discrete uniform random variable. -/
lemma IsUniformFintype.measureReal_preimage
    (hX : IsUniformFintype X μ) (s : Set α) [Fintype s] :
    μ.real (X ⁻¹' s) = (s.toFinset.card : ℝ) / (Fintype.card α : ℝ) := by
  have hs : (s.toFinset : Set α) = s := Set.coe_toFinset s
  simpa only [hs] using hX.measureReal_preimage_finset s.toFinset

private lemma IsUniformFintype.integrable_indicator_singleton
    {E : Type*} [NormedAddCommGroup E] (hX : IsUniformFintype X μ) (a : α) (c : E) :
    Integrable ((X ⁻¹' {a}).indicator fun _ ↦ c) μ := by
  have hfin : μ (X ⁻¹' {a}) < ⊤ := by
    rw [hX.2 a, ENNReal.inv_lt_top]
    exact Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨a⟩)
  exact (integrable_indicator_iff (hX.1 a)).mpr (integrableOn_const hfin.ne)

/-- Any function of a discrete uniform random variable into a normed additive group is
Bochner integrable. -/
lemma IsUniformFintype.integrable_comp {E : Type*} [NormedAddCommGroup E]
    (hX : IsUniformFintype X μ) (g : α → E) :
    Integrable (g ∘ X) μ := by
  classical
  have hfg : g ∘ X = fun ω ↦ ∑ a : α, (X ⁻¹' {a}).indicator (fun _ ↦ g a) ω := by
    ext ω; simp [Set.indicator_apply]
  rw [hfg]
  exact integrable_finsetSum Finset.univ fun a _ ↦ hX.integrable_indicator_singleton a (g a)

/-- Bochner expectation of any function of a discrete uniform random variable equals its uniform
average over `α`. When `α` is empty, `Ω` is also empty and both sides vanish. -/
lemma IsUniformFintype.integral_comp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (hX : IsUniformFintype X μ) (g : α → E) :
    ∫ ω, g (X ω) ∂μ = (Fintype.card α : ℝ)⁻¹ • ∑ a : α, g a := by
  classical
  have hfg : (fun ω ↦ g (X ω)) = fun ω ↦ ∑ a : α, (X ⁻¹' {a}).indicator (fun _ ↦ g a) ω := by
    ext ω; simp [Set.indicator_apply]
  rw [hfg, integral_finsetSum Finset.univ fun a _ ↦ hX.integrable_indicator_singleton a (g a)]
  simp_rw [integral_indicator_const _ (hX.1 _), hX.measureReal_preimage_singleton,
    ← Finset.smul_sum]

/-- Post-composition with an equivalence preserves `IsUniformFintype`. -/
lemma IsUniformFintype.comp_equiv {β : Type*} [Fintype β]
    (hX : IsUniformFintype X μ) (e : α ≃ β) :
    IsUniformFintype (e ∘ X) μ := by
  have hpre : ∀ b : β, (e ∘ X) ⁻¹' {b} = X ⁻¹' {e.symm b} := by
    intro b; ext ω; simp [← Equiv.eq_symm_apply]
  refine ⟨fun b ↦ ?_, fun b ↦ ?_⟩
  · rw [hpre]; exact hX.1 (e.symm b)
  · rw [hpre, hX.2 (e.symm b), Fintype.card_congr e]

/-- Post-composition with an equivalence gives an `iff` characterization of `IsUniformFintype`. -/
lemma isUniformFintype_comp_equiv_iff {β : Type*} [Fintype β] (e : α ≃ β) :
    IsUniformFintype (e ∘ X) μ ↔ IsUniformFintype X μ := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.comp_equiv e⟩
  have h' := h.comp_equiv e.symm
  have hid : e.symm ∘ (e ∘ X) = X := by ext ω; simp
  rwa [hid] at h'

/-- Independent discrete uniform random variables form a uniform tuple on the finite product
type `ι → α`. -/
lemma IsUniformFintype.pi_of_iIndepFun {ι : Type*} [Fintype ι] [DecidableEq ι]
    [MeasurableSpace α] [MeasurableSingletonClass α]
    {σ : ι → Ω → α} (hind : iIndepFun σ μ) (hunif : ∀ i, IsUniformFintype (σ i) μ) :
    IsUniformFintype (fun ω i ↦ σ i ω) μ := by
  have hpre : ∀ f : ι → α, (fun ω i ↦ σ i ω) ⁻¹' {f} = ⋂ i : ι, σ i ⁻¹' {f i} := by
    intro f; ext ω; simp [funext_iff]
  refine ⟨fun f ↦ ?_, fun f ↦ ?_⟩
  · rw [hpre]
    exact MeasurableSet.iInter fun i ↦ (hunif i).1 (f i)
  · rw [hpre, hind.meas_iInter (fun i ↦ ⟨{f i}, measurableSet_singleton (f i), rfl⟩)]
    simp_rw [(hunif _).2, Finset.prod_const, Finset.card_univ, Fintype.card_fun,
      Nat.cast_pow, ENNReal.inv_pow]

end UniformFintype

section UniformWitnesses

/-- Non-vacuity witness: normalized counting measure on any nonempty finite measurable space makes
the identity map a uniform random variable and a probability measure. -/
theorem exists_isUniformFintype (α : Type*) [Fintype α] [Nonempty α]
    [MeasurableSpace α] [MeasurableSingletonClass α] :
    ∃ μ : Measure α, IsProbabilityMeasure μ ∧ IsUniformFintype (id : α → α) μ := by
  let μ : Measure α := (Fintype.card α : ℝ≥0∞)⁻¹ • Measure.count
  have hunif : IsUniformFintype (id : α → α) μ :=
    ⟨fun a ↦ measurableSet_singleton a, fun a ↦ by simp [μ]⟩
  exact ⟨μ, hunif.isProbabilityMeasure, hunif⟩

/-- Non-tautology witness: on any nontrivial finite measurable space, a Dirac probability measure
is not uniform. -/
theorem exists_not_isUniformFintype (α : Type*) [Fintype α] [Nontrivial α]
    [MeasurableSpace α] [MeasurableSingletonClass α] :
    ∃ μ : Measure α, IsProbabilityMeasure μ ∧ ¬ IsUniformFintype (id : α → α) μ := by
  obtain ⟨a₀, a₁, hne⟩ := exists_pair_ne α
  refine ⟨Measure.dirac a₀, inferInstance, fun h ↦ ?_⟩
  have h0 : Measure.dirac a₀ {a₁} = 0 := by
    simp [Measure.dirac_apply' _ (measurableSet_singleton a₁), hne]
  have h1 := h.2 a₁
  simp only [Set.preimage_id, h0] at h1
  exact (ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top _)) h1.symm

end UniformWitnesses

/-! ### 2. Hoeffding's Finite-Population Convex Comparison -/

section HoeffdingComparison

private lemma sum_weighted_mem_of_forall_nat_weight
    {E : Type*} [AddCommGroup E] [Module ℝ E]
    {S : Set E} {n m : ℕ} {X : Fin n → E}
    (hX : ∀ w : Fin n → ℕ, ∑ i, w i = m → (∑ i, (w i : ℝ) • X i) ∈ S)
    {r : Fin m → ℕ} (hr : ∑ i, r i = m) (f : Fin m → Fin n) :
    (∑ i : Fin m, (r i : ℝ) • X (f i)) ∈ S := by
  classical
  let w : Fin n → ℕ := fun k ↦ ∑ i ∈ Finset.univ.filter (fun i ↦ f i = k), r i
  have hw_sum : ∑ k : Fin n, w k = m := by
    rw [← hr]
    exact Finset.sum_fiberwise_of_maps_to (fun _ _ ↦ Finset.mem_univ _) r
  have hw_eq : (∑ k : Fin n, (w k : ℝ) • X k) = ∑ i : Fin m, (r i : ℝ) • X (f i) := by
    calc
      ∑ k : Fin n, (w k : ℝ) • X k
          = ∑ k : Fin n, ∑ i ∈ Finset.univ.filter (fun i ↦ f i = k), (r i : ℝ) • X k :=
            Finset.sum_congr rfl fun k _ ↦ by simp [w, Nat.cast_sum, Finset.sum_smul]
      _ = ∑ k : Fin n, ∑ i ∈ Finset.univ.filter (fun i ↦ f i = k), (r i : ℝ) • X (f i) :=
            Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun i hi ↦ by
              rw [(Finset.mem_filter.mp hi).2]
      _ = ∑ i : Fin m, (r i : ℝ) • X (f i) :=
            Finset.sum_fiberwise_of_maps_to (fun _ _ ↦ Finset.mem_univ _) _
  rw [← hw_eq]
  exact hX w hw_sum

private lemma exists_perm_image_subset_range
    {n m : ℕ} (e : Fin m ↪ Fin n) (I : Fin m → Fin n) :
    ∃ σ₀ : Equiv.Perm (Fin n), ∀ j : Fin m, σ₀ (I j) ∈ Set.range e := by
  classical
  let A : Finset (Fin n) := Finset.univ.image I
  let B : Finset (Fin n) := Finset.univ.image e
  have hcard : #A ≤ #B :=
    Finset.card_image_le.trans_eq (Finset.card_image_of_injective Finset.univ e.injective).symm
  obtain ⟨B', hB'sub, hB'card⟩ := Finset.exists_subset_card_eq hcard
  obtain ⟨σ₀, hσ₀⟩ := Equiv.Perm.exists_map_finset_eq A B' hB'card.symm
  refine ⟨σ₀, fun j ↦ ?_⟩
  have hmemA : I j ∈ A := Finset.mem_image_of_mem I (Finset.mem_univ j)
  have hmemB' : σ₀ (I j) ∈ B' := hσ₀ ▸ Finset.mem_map.mpr ⟨I j, hmemA, rfl⟩
  obtain ⟨r, _, hr⟩ := Finset.mem_image.mp (hB'sub hmemB')
  exact ⟨r, hr⟩

private lemma sum_perm_eval_const {E : Type*} [AddCommGroup E]
    {m : ℕ} (f : Fin m → E) (r r' : Fin m) :
    ∑ ρ : Equiv.Perm (Fin m), f (ρ r') = ∑ ρ : Equiv.Perm (Fin m), f (ρ r) := by
  let g : Equiv.Perm (Fin m) := Equiv.swap r r'
  calc
    ∑ ρ : Equiv.Perm (Fin m), f (ρ r')
        = ∑ ρ : Equiv.Perm (Fin m), f ((ρ * g) r) :=
          Finset.sum_congr rfl fun ρ _ ↦ by simp [g, Equiv.Perm.mul_apply]
    _ = ∑ ρ : Equiv.Perm (Fin m), f (ρ r) :=
          Equiv.sum_comp (Equiv.mulRight g) (fun ρ ↦ f (ρ r))

private lemma sum_perm_weighted_eq {E : Type*} [AddCommGroup E] [Module ℝ E]
    {m : ℕ} (hm : 0 < m) (w : Fin m → ℕ) (hw : ∑ r : Fin m, w r = m) (f : Fin m → E) :
    (Nat.factorial m : ℝ)⁻¹ •
        ∑ ρ : Equiv.Perm (Fin m), ∑ r : Fin m, (w r : ℝ) • f (ρ r) =
      ∑ s : Fin m, f s := by
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  have hfac_ne : (Nat.factorial m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  have hsingle : ∀ r : Fin m,
      (m : ℝ) • ∑ ρ : Equiv.Perm (Fin m), f (ρ r) =
        (Nat.factorial m : ℝ) • ∑ s : Fin m, f s := by
    intro r
    calc
      (m : ℝ) • ∑ ρ : Equiv.Perm (Fin m), f (ρ r)
          = ∑ _r' : Fin m, ∑ ρ : Equiv.Perm (Fin m), f (ρ r) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, Nat.cast_smul_eq_nsmul]
      _ = ∑ r' : Fin m, ∑ ρ : Equiv.Perm (Fin m), f (ρ r') :=
            Finset.sum_congr rfl fun r' _ ↦ (sum_perm_eval_const f r r').symm
      _ = ∑ ρ : Equiv.Perm (Fin m), ∑ r' : Fin m, f (ρ r') := Finset.sum_comm
      _ = ∑ _ρ : Equiv.Perm (Fin m), ∑ s : Fin m, f s :=
            Finset.sum_congr rfl fun ρ _ ↦ Equiv.sum_comp ρ f
      _ = (Nat.factorial m : ℝ) • ∑ s : Fin m, f s := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
              Nat.cast_smul_eq_nsmul]
  have hinv : ∀ r : Fin m,
      ∑ ρ : Equiv.Perm (Fin m), f (ρ r) =
        ((Nat.factorial m : ℝ) / (m : ℝ)) • ∑ s : Fin m, f s := by
    intro r
    apply smul_right_injective E hm_ne
    dsimp only
    rw [hsingle r, smul_smul, mul_div_cancel₀ _ hm_ne]
  have hsum :
      ∑ ρ : Equiv.Perm (Fin m), ∑ r : Fin m, (w r : ℝ) • f (ρ r) =
        (Nat.factorial m : ℝ) • ∑ s : Fin m, f s := by
    calc
      ∑ ρ : Equiv.Perm (Fin m), ∑ r : Fin m, (w r : ℝ) • f (ρ r)
          = ∑ r : Fin m, ∑ ρ : Equiv.Perm (Fin m), (w r : ℝ) • f (ρ r) := Finset.sum_comm
      _ = ∑ r : Fin m, (w r : ℝ) • ∑ ρ : Equiv.Perm (Fin m), f (ρ r) :=
            Finset.sum_congr rfl fun r _ ↦ (Finset.smul_sum).symm
      _ = ∑ r : Fin m, (w r : ℝ) • (((Nat.factorial m : ℝ) / (m : ℝ)) • ∑ s : Fin m, f s) :=
            Finset.sum_congr rfl fun r _ ↦ by rw [hinv r]
      _ = (∑ r : Fin m, (w r : ℝ)) • (((Nat.factorial m : ℝ) / (m : ℝ)) • ∑ s : Fin m, f s) :=
            (Finset.sum_smul ..).symm
      _ = (m : ℝ) • (((Nat.factorial m : ℝ) / (m : ℝ)) • ∑ s : Fin m, f s) := by
            rw [← Nat.cast_sum, hw]
      _ = (Nat.factorial m : ℝ) • ∑ s : Fin m, f s := by
            rw [smul_smul, mul_div_cancel₀ _ hm_ne]
  rw [hsum, smul_smul, inv_mul_cancel₀ hfac_ne, one_smul]

private lemma sum_perm_weighted_perm_eq {E : Type*} [AddCommGroup E] [Module ℝ E]
    {n m : ℕ} (e : Fin m ↪ Fin n) (φ : E → ℝ) (X : Fin n → E)
    (w : Fin m → ℕ) (ρ : Equiv.Perm (Fin m)) :
    ∑ τ : Equiv.Perm (Fin n), φ (∑ r : Fin m, (w r : ℝ) • X (τ (e (ρ r)))) =
      ∑ τ : Equiv.Perm (Fin n), φ (∑ r : Fin m, (w r : ℝ) • X (τ (e r))) := by
  obtain ⟨τ_ρ, hτ_ρ⟩ :=
    Equiv.Perm.exists_extending_pair e (e ∘ ρ) e.injective (e.injective.comp ρ.injective)
  calc
    ∑ τ : Equiv.Perm (Fin n), φ (∑ r : Fin m, (w r : ℝ) • X (τ (e (ρ r))))
        = ∑ τ : Equiv.Perm (Fin n), φ (∑ r : Fin m, (w r : ℝ) • X ((τ * τ_ρ) (e r))) :=
          Finset.sum_congr rfl fun τ _ ↦ by
            congr 1; exact Finset.sum_congr rfl fun r _ ↦ by rw [Equiv.Perm.mul_apply, hτ_ρ r]; rfl
    _ = ∑ τ : Equiv.Perm (Fin n), φ (∑ r : Fin m, (w r : ℝ) • X (τ (e r))) :=
          Equiv.sum_comp (Equiv.mulRight τ_ρ) (fun τ ↦ φ (∑ r : Fin m, (w r : ℝ) • X (τ (e r))))

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Fixed-tuple Hoeffding comparison: for any real vector space `E`, convex function `φ` on `S`,
embedding `e : Fin m ↪ Fin n`, and arbitrary index tuple `I : Fin m → Fin n`, the permutation sum
of `φ (∑ i, X (π (e i)))` (distinct indices) is at most the permutation sum of
`φ (∑ i, X (π (I i)))`. -/
theorem hoeffding_withoutReplacement_le_fixed_sum
    {S : Set E} {φ : E → ℝ} (hφ : ConvexOn ℝ S φ)
    {n m : ℕ} (e : Fin m ↪ Fin n) (X : Fin n → E)
    (hX : ∀ w : Fin n → ℕ, ∑ i, w i = m → (∑ i, (w i : ℝ) • X i) ∈ S)
    (I : Fin m → Fin n) :
    ∑ π : Equiv.Perm (Fin n), φ (∑ i : Fin m, X (π (e i))) ≤
      ∑ π : Equiv.Perm (Fin n), φ (∑ i : Fin m, X (π (I i))) := by
  classical
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  obtain ⟨σ₀, hσ₀⟩ := exists_perm_image_subset_range e I
  let ψ : Fin m → Fin m := fun j ↦ (hσ₀ j).choose
  have hψ : ∀ j : Fin m, e (ψ j) = σ₀ (I j) := fun j ↦ (hσ₀ j).choose_spec
  let w : Fin m → ℕ := fun r ↦ #(Finset.univ.filter (fun j : Fin m ↦ ψ j = r))
  have hw_sum : ∑ r : Fin m, w r = m := by
    have hcard := Finset.card_eq_sum_card_fiberwise (f := ψ)
      (s := (Finset.univ : Finset (Fin m))) (t := (Finset.univ : Finset (Fin m)))
      (fun _ _ ↦ Finset.mem_univ _)
    simpa [w] using hcard.symm
  have hfac_pos : (0 : ℝ) < (Nat.factorial m : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos m)
  have hfac_ne : (Nat.factorial m : ℝ) ≠ 0 := hfac_pos.ne'
  have hpoint : ∀ τ : Equiv.Perm (Fin n),
      φ (∑ s : Fin m, X (τ (e s))) ≤
        (Nat.factorial m : ℝ)⁻¹ *
          ∑ ρ : Equiv.Perm (Fin m), φ (∑ r : Fin m, (w r : ℝ) • X (τ (e (ρ r)))) := by
    intro τ
    have hjensen := hφ.map_sum_le
      (t := (Finset.univ : Finset (Equiv.Perm (Fin m))))
      (w := fun _ ↦ (Nat.factorial m : ℝ)⁻¹)
      (p := fun ρ ↦ ∑ r : Fin m, (w r : ℝ) • X (τ (e (ρ r))))
      (fun _ _ ↦ inv_nonneg.mpr hfac_pos.le)
      (by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
          nsmul_eq_mul, mul_inv_cancel₀ hfac_ne])
      (fun ρ _ ↦ sum_weighted_mem_of_forall_nat_weight hX hw_sum (fun r ↦ τ (e (ρ r))))
    have hlhs :
        (∑ ρ : Equiv.Perm (Fin m),
            (Nat.factorial m : ℝ)⁻¹ • ∑ r : Fin m, (w r : ℝ) • X (τ (e (ρ r)))) =
          ∑ s : Fin m, X (τ (e s)) := by
      rw [← Finset.smul_sum]
      exact sum_perm_weighted_eq hm w hw_sum (fun s ↦ X (τ (e s)))
    rw [hlhs] at hjensen
    simpa only [smul_eq_mul, ← Finset.mul_sum] using hjensen
  have hsum_w :
      ∑ τ : Equiv.Perm (Fin n), φ (∑ s : Fin m, X (τ (e s))) ≤
        ∑ τ : Equiv.Perm (Fin n), φ (∑ r : Fin m, (w r : ℝ) • X (τ (e r))) := by
    calc
      ∑ τ : Equiv.Perm (Fin n), φ (∑ s : Fin m, X (τ (e s)))
          ≤ ∑ τ : Equiv.Perm (Fin n),
              (Nat.factorial m : ℝ)⁻¹ *
                ∑ ρ : Equiv.Perm (Fin m), φ (∑ r : Fin m, (w r : ℝ) • X (τ (e (ρ r)))) :=
            Finset.sum_le_sum fun τ _ ↦ hpoint τ
      _ = (Nat.factorial m : ℝ)⁻¹ *
            ∑ τ : Equiv.Perm (Fin n),
              ∑ ρ : Equiv.Perm (Fin m), φ (∑ r : Fin m, (w r : ℝ) • X (τ (e (ρ r)))) :=
            (Finset.mul_sum ..).symm
      _ = (Nat.factorial m : ℝ)⁻¹ *
            ∑ ρ : Equiv.Perm (Fin m),
              ∑ τ : Equiv.Perm (Fin n), φ (∑ r : Fin m, (w r : ℝ) • X (τ (e (ρ r)))) := by
            rw [Finset.sum_comm]
      _ = (Nat.factorial m : ℝ)⁻¹ *
            ∑ _ρ : Equiv.Perm (Fin m),
              ∑ τ : Equiv.Perm (Fin n), φ (∑ r : Fin m, (w r : ℝ) • X (τ (e r))) := by
            congr 1
            exact Finset.sum_congr rfl fun ρ _ ↦ sum_perm_weighted_perm_eq e φ X w ρ
      _ = ∑ τ : Equiv.Perm (Fin n), φ (∑ r : Fin m, (w r : ℝ) • X (τ (e r))) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
              nsmul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hfac_ne, one_mul]
  have hreidx : ∀ τ : Equiv.Perm (Fin n),
      ∑ r : Fin m, (w r : ℝ) • X (τ (e r)) = ∑ j : Fin m, X ((τ * σ₀) (I j)) := by
    intro τ
    calc
      ∑ r : Fin m, (w r : ℝ) • X (τ (e r))
          = ∑ r : Fin m, ∑ _j ∈ Finset.univ.filter (fun j : Fin m ↦ ψ j = r), X (τ (e r)) :=
            Finset.sum_congr rfl fun r _ ↦ by rw [Finset.sum_const, Nat.cast_smul_eq_nsmul]
      _ = ∑ r : Fin m, ∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ ψ j = r), X (τ (e (ψ j))) :=
            Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun j hj ↦ by
              rw [(Finset.mem_filter.mp hj).2]
      _ = ∑ j : Fin m, X (τ (e (ψ j))) :=
            Finset.sum_fiberwise_of_maps_to (fun _ _ ↦ Finset.mem_univ _) _
      _ = ∑ j : Fin m, X ((τ * σ₀) (I j)) :=
            Finset.sum_congr rfl fun j _ ↦ by rw [hψ j, Equiv.Perm.mul_apply]
  refine hsum_w.trans_eq ?_
  calc
    ∑ τ : Equiv.Perm (Fin n), φ (∑ r : Fin m, (w r : ℝ) • X (τ (e r)))
        = ∑ τ : Equiv.Perm (Fin n), φ (∑ j : Fin m, X ((τ * σ₀) (I j))) :=
          Finset.sum_congr rfl fun τ _ ↦ by rw [hreidx τ]
    _ = ∑ π : Equiv.Perm (Fin n), φ (∑ j : Fin m, X (π (I j))) :=
          Equiv.sum_comp (Equiv.mulRight σ₀) (fun π ↦ φ (∑ j : Fin m, X (π (I j))))

/-- **Hoeffding's finite-population convex comparison (finite-sum form)**:
for any real vector space `E`, convex set `S : Set E`, convex function `φ : E → ℝ` on `S`,
embedding `e : Fin m ↪ Fin n`, and population `X : Fin n → E` whose `ℕ`-weighted combinations of
total weight `m` lie in `S`, sampling without replacement has smaller or equal expected convex
value than sampling with replacement. -/
theorem hoeffding_withoutReplacement_le_withReplacement_sum
    {S : Set E} {φ : E → ℝ} (hφ : ConvexOn ℝ S φ)
    {n m : ℕ} (e : Fin m ↪ Fin n) (X : Fin n → E)
    (hX : ∀ w : Fin n → ℕ, ∑ i, w i = m → (∑ i, (w i : ℝ) • X i) ∈ S) :
    (Nat.factorial n : ℝ)⁻¹ * ∑ π : Equiv.Perm (Fin n), φ (∑ i : Fin m, X (π (e i))) ≤
      ((n : ℝ) ^ m)⁻¹ * ∑ σ : Fin m → Fin n, φ (∑ i : Fin m, X (σ i)) := by
  have hm_le_n : m ≤ n := by simpa using Fintype.card_le_of_injective e e.injective
  have hfac_pos : (0 : ℝ) < (Nat.factorial n : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
  have hpow_pos : (0 : ℝ) < (n : ℝ) ^ m := by
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp
    · exact pow_pos (Nat.cast_pos.mpr (lt_of_lt_of_le hm hm_le_n)) m
  have hmaster :
      (n : ℝ) ^ m * ∑ π : Equiv.Perm (Fin n), φ (∑ i : Fin m, X (π (e i))) ≤
        (Nat.factorial n : ℝ) * ∑ σ : Fin m → Fin n, φ (∑ i : Fin m, X (σ i)) := by
    calc
      (n : ℝ) ^ m * ∑ π : Equiv.Perm (Fin n), φ (∑ i : Fin m, X (π (e i)))
          = ∑ _I : Fin m → Fin n,
              ∑ π : Equiv.Perm (Fin n), φ (∑ i : Fin m, X (π (e i))) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
              Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow]
      _ ≤ ∑ I : Fin m → Fin n,
            ∑ π : Equiv.Perm (Fin n), φ (∑ i : Fin m, X (π (I i))) :=
            Finset.sum_le_sum fun I _ ↦ hoeffding_withoutReplacement_le_fixed_sum hφ e X hX I
      _ = ∑ π : Equiv.Perm (Fin n),
            ∑ I : Fin m → Fin n, φ (∑ i : Fin m, X (π (I i))) := Finset.sum_comm
      _ = ∑ _π : Equiv.Perm (Fin n),
            ∑ σ : Fin m → Fin n, φ (∑ i : Fin m, X (σ i)) :=
            Finset.sum_congr rfl fun π _ ↦
              Equiv.sum_comp (Equiv.arrowCongr (Equiv.refl (Fin m)) π)
                (fun σ : Fin m → Fin n ↦ φ (∑ i : Fin m, X (σ i)))
      _ = (Nat.factorial n : ℝ) * ∑ σ : Fin m → Fin n, φ (∑ i : Fin m, X (σ i)) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
              nsmul_eq_mul]
  rw [inv_mul_eq_div, inv_mul_eq_div, div_le_div_iff₀ hfac_pos hpow_pos]
  simpa only [mul_comm _ ((n : ℝ) ^ m), mul_comm _ (Nat.factorial n : ℝ)] using hmaster

/-- Specialization of `hoeffding_withoutReplacement_le_withReplacement_sum` to the canonical
initial-prefix embedding `Fin.castLEEmb hm`. -/
theorem hoeffding_withoutReplacement_le_withReplacement_sum_castLE
    {S : Set E} {φ : E → ℝ} (hφ : ConvexOn ℝ S φ)
    {n m : ℕ} (hm : m ≤ n) (X : Fin n → E)
    (hX : ∀ w : Fin n → ℕ, ∑ i, w i = m → (∑ i, (w i : ℝ) • X i) ∈ S) :
    (Nat.factorial n : ℝ)⁻¹ *
        ∑ π : Equiv.Perm (Fin n), φ (∑ i : Fin m, X (π (Fin.castLEEmb hm i))) ≤
      ((n : ℝ) ^ m)⁻¹ * ∑ σ : Fin m → Fin n, φ (∑ i : Fin m, X (σ i)) :=
  hoeffding_withoutReplacement_le_withReplacement_sum hφ (Fin.castLEEmb hm) X hX

/-- Specialization of `hoeffding_withoutReplacement_le_withReplacement_sum` to a linear submodule
`S : Submodule ℝ E`, requiring only `∀ i, X i ∈ S`. -/
theorem hoeffding_withoutReplacement_le_withReplacement_sum_submodule
    {S : Submodule ℝ E} {φ : E → ℝ} (hφ : ConvexOn ℝ (S : Set E) φ)
    {n m : ℕ} (e : Fin m ↪ Fin n) (X : Fin n → E) (hX : ∀ i : Fin n, X i ∈ S) :
    (Nat.factorial n : ℝ)⁻¹ * ∑ π : Equiv.Perm (Fin n), φ (∑ i : Fin m, X (π (e i))) ≤
      ((n : ℝ) ^ m)⁻¹ * ∑ σ : Fin m → Fin n, φ (∑ i : Fin m, X (σ i)) :=
  hoeffding_withoutReplacement_le_withReplacement_sum hφ e X
    fun w _ ↦ S.sum_mem fun i _ ↦ S.smul_mem (w i : ℝ) (hX i)

/-- Specialization of `hoeffding_withoutReplacement_le_withReplacement_sum` to globally convex
functions (`S = Set.univ`). -/
theorem hoeffding_withoutReplacement_le_withReplacement_sum_univ
    {φ : E → ℝ} (hφ : ConvexOn ℝ Set.univ φ)
    {n m : ℕ} (e : Fin m ↪ Fin n) (X : Fin n → E) :
    (Nat.factorial n : ℝ)⁻¹ * ∑ π : Equiv.Perm (Fin n), φ (∑ i : Fin m, X (π (e i))) ≤
      ((n : ℝ) ^ m)⁻¹ * ∑ σ : Fin m → Fin n, φ (∑ i : Fin m, X (σ i)) :=
  hoeffding_withoutReplacement_le_withReplacement_sum hφ e X fun _ _ ↦ Set.mem_univ _

/-- Concave reversal of Hoeffding's finite-population comparison: for `ConcaveOn ℝ S φ`, sampling
with replacement yields a smaller or equal average than sampling without replacement. -/
theorem hoeffding_withReplacement_le_withoutReplacement_sum_of_concaveOn
    {S : Set E} {φ : E → ℝ} (hφ : ConcaveOn ℝ S φ)
    {n m : ℕ} (e : Fin m ↪ Fin n) (X : Fin n → E)
    (hX : ∀ w : Fin n → ℕ, ∑ i, w i = m → (∑ i, (w i : ℝ) • X i) ∈ S) :
    ((n : ℝ) ^ m)⁻¹ * ∑ σ : Fin m → Fin n, φ (∑ i : Fin m, X (σ i)) ≤
      (Nat.factorial n : ℝ)⁻¹ * ∑ π : Equiv.Perm (Fin n), φ (∑ i : Fin m, X (π (e i))) := by
  have hneg := hoeffding_withoutReplacement_le_withReplacement_sum hφ.neg e X hX
  simp only [Pi.neg_apply, Finset.sum_neg_distrib, mul_neg, neg_le_neg_iff] at hneg
  exact hneg

section IntegralForm

variable {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
  {μ : Measure Ω} {μ' : Measure Ω'}

/-- **Hoeffding's finite-population convex comparison (measure-theoretic form)**:
for a uniform random permutation `π : Ω → Equiv.Perm (Fin n)` and independent uniform random
indices `σ : Fin m → Ω' → Fin n`, the Bochner expectation of `φ (∑ i, X (π ω (e i)))` is bounded
above by the Bochner expectation of `φ (∑ i, X (σ i ω'))`. -/
theorem hoeffding_withoutReplacement_le_withReplacement_integral
    {n m : ℕ} (e : Fin m ↪ Fin n)
    {S : Set E} {φ : E → ℝ} (hφ : ConvexOn ℝ S φ)
    (X : Fin n → E)
    (hX : ∀ w : Fin n → ℕ, ∑ i, w i = m → (∑ i, (w i : ℝ) • X i) ∈ S)
    {π : Ω → Equiv.Perm (Fin n)} (hπ : IsUniformFintype π μ)
    {σ : Fin m → Ω' → Fin n}
    (hind : iIndepFun σ μ') (hσ : ∀ i, IsUniformFintype (σ i) μ') :
    ∫ ω, φ (∑ i : Fin m, X (π ω (e i))) ∂μ ≤
      ∫ ω', φ (∑ i : Fin m, X (σ i ω')) ∂μ' := by
  have hpi : IsUniformFintype (fun ω' i ↦ σ i ω') μ' :=
    IsUniformFintype.pi_of_iIndepFun hind hσ
  have hlhs :
      ∫ ω, φ (∑ i : Fin m, X (π ω (e i))) ∂μ =
        (Nat.factorial n : ℝ)⁻¹ * ∑ p : Equiv.Perm (Fin n), φ (∑ i : Fin m, X (p (e i))) := by
    simpa [Fintype.card_perm, Fintype.card_fin, smul_eq_mul] using
      hπ.integral_comp (fun p : Equiv.Perm (Fin n) ↦ φ (∑ i : Fin m, X (p (e i))))
  have hrhs :
      ∫ ω', φ (∑ i : Fin m, X (σ i ω')) ∂μ' =
        ((n : ℝ) ^ m)⁻¹ * ∑ f : Fin m → Fin n, φ (∑ i : Fin m, X (f i)) := by
    simpa [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, smul_eq_mul] using
      hpi.integral_comp (fun f : Fin m → Fin n ↦ φ (∑ i : Fin m, X (f i)))
  rw [hlhs, hrhs]
  exact hoeffding_withoutReplacement_le_withReplacement_sum hφ e X hX

/-- Measure-theoretic Hoeffding comparison specialized to `Fin.castLEEmb hm`. -/
theorem hoeffding_withoutReplacement_le_withReplacement_integral_castLE
    {n m : ℕ} (hm : m ≤ n)
    {S : Set E} {φ : E → ℝ} (hφ : ConvexOn ℝ S φ)
    (X : Fin n → E)
    (hX : ∀ w : Fin n → ℕ, ∑ i, w i = m → (∑ i, (w i : ℝ) • X i) ∈ S)
    {π : Ω → Equiv.Perm (Fin n)} (hπ : IsUniformFintype π μ)
    {σ : Fin m → Ω' → Fin n}
    (hind : iIndepFun σ μ') (hσ : ∀ i, IsUniformFintype (σ i) μ') :
    ∫ ω, φ (∑ i : Fin m, X (π ω (Fin.castLEEmb hm i))) ∂μ ≤
      ∫ ω', φ (∑ i : Fin m, X (σ i ω')) ∂μ' :=
  hoeffding_withoutReplacement_le_withReplacement_integral (Fin.castLEEmb hm) hφ X hX hπ hind hσ

/-- Measure-theoretic Hoeffding comparison specialized to a linear submodule `S : Submodule ℝ E`. -/
theorem hoeffding_withoutReplacement_le_withReplacement_integral_submodule
    {n m : ℕ} (e : Fin m ↪ Fin n)
    {S : Submodule ℝ E} {φ : E → ℝ} (hφ : ConvexOn ℝ (S : Set E) φ)
    (X : Fin n → E) (hX : ∀ i : Fin n, X i ∈ S)
    {π : Ω → Equiv.Perm (Fin n)} (hπ : IsUniformFintype π μ)
    {σ : Fin m → Ω' → Fin n}
    (hind : iIndepFun σ μ') (hσ : ∀ i, IsUniformFintype (σ i) μ') :
    ∫ ω, φ (∑ i : Fin m, X (π ω (e i))) ∂μ ≤
      ∫ ω', φ (∑ i : Fin m, X (σ i ω')) ∂μ' :=
  hoeffding_withoutReplacement_le_withReplacement_integral e hφ X
    (fun w _ ↦ S.sum_mem fun i _ ↦ S.smul_mem (w i : ℝ) (hX i)) hπ hind hσ

/-- Measure-theoretic Hoeffding comparison specialized to globally convex functions
(`S = Set.univ`). -/
theorem hoeffding_withoutReplacement_le_withReplacement_integral_univ
    {n m : ℕ} (e : Fin m ↪ Fin n)
    {φ : E → ℝ} (hφ : ConvexOn ℝ Set.univ φ)
    (X : Fin n → E)
    {π : Ω → Equiv.Perm (Fin n)} (hπ : IsUniformFintype π μ)
    {σ : Fin m → Ω' → Fin n}
    (hind : iIndepFun σ μ') (hσ : ∀ i, IsUniformFintype (σ i) μ') :
    ∫ ω, φ (∑ i : Fin m, X (π ω (e i))) ∂μ ≤
      ∫ ω', φ (∑ i : Fin m, X (σ i ω')) ∂μ' :=
  hoeffding_withoutReplacement_le_withReplacement_integral e hφ X
    (fun _ _ ↦ Set.mem_univ _) hπ hind hσ

end IntegralForm

end HoeffdingComparison

/-! ### 3. Concrete Positive and Negative Witnesses -/

section Witnesses

private lemma sum_perm_fin2_eq (π : Equiv.Perm (Fin 2)) :
    ∑ i : Fin 2, (![1, -1] : Fin 2 → ℝ) (π i) = 0 := by
  rw [Equiv.sum_comp π (![1, -1] : Fin 2 → ℝ), Fin.sum_univ_two]
  norm_num

private lemma sum_fun_fin2_sq :
    ∑ σ : Fin 2 → Fin 2, (∑ i : Fin 2, (![1, -1] : Fin 2 → ℝ) (σ i)) ^ 2 = 8 := by
  let e : (Fin 2 × Fin 2) ≃ (Fin 2 → Fin 2) :=
    { toFun := fun p ↦ ![p.1, p.2]
      invFun := fun f ↦ (f 0, f 1)
      left_inv := fun ⟨a, b⟩ ↦ rfl
      right_inv := fun f ↦ by ext i; fin_cases i <;> rfl }
  rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
  norm_num [e, Fin.sum_univ_two]

/-- Positive strict-inequality witness for Hoeffding's convex comparison: for `n = 2`, `m = 2`,
`X = ![1, -1]`, and the convex function `φ(x) = x ^ 2`, sampling without replacement yields `0`
while sampling with replacement yields `2`, giving `0 < 2`. -/
theorem hoeffding_witness_strict_convex :
    let X : Fin 2 → ℝ := ![1, -1]
    let φ : ℝ → ℝ := fun x ↦ x ^ 2
    ConvexOn ℝ Set.univ φ ∧
      (Nat.factorial 2 : ℝ)⁻¹ * ∑ π : Equiv.Perm (Fin 2), φ (∑ i : Fin 2, X (π i)) = 0 ∧
      ((2 : ℝ) ^ 2)⁻¹ * ∑ σ : Fin 2 → Fin 2, φ (∑ i : Fin 2, X (σ i)) = 2 ∧
      (Nat.factorial 2 : ℝ)⁻¹ * ∑ π : Equiv.Perm (Fin 2), φ (∑ i : Fin 2, X (π i)) <
        ((2 : ℝ) ^ 2)⁻¹ * ∑ σ : Fin 2 → Fin 2, φ (∑ i : Fin 2, X (σ i)) := by
  have hconv : ConvexOn ℝ Set.univ (fun x : ℝ ↦ x ^ 2) := Even.convexOn_pow (by decide)
  have hlhs :
      (Nat.factorial 2 : ℝ)⁻¹ *
          ∑ π : Equiv.Perm (Fin 2), (∑ i : Fin 2, (![1, -1] : Fin 2 → ℝ) (π i)) ^ 2 = 0 := by
    simp_rw [sum_perm_fin2_eq]
    norm_num
  have hrhs :
      ((2 : ℝ) ^ 2)⁻¹ *
          ∑ σ : Fin 2 → Fin 2, (∑ i : Fin 2, (![1, -1] : Fin 2 → ℝ) (σ i)) ^ 2 = 2 := by
    rw [sum_fun_fin2_sq]
    norm_num
  refine ⟨hconv, hlhs, hrhs, ?_⟩
  rw [hlhs, hrhs]
  norm_num

/-- Negative sharpness witness: replacing convexity by concavity (`φ(x) = -(x ^ 2)`) reverses
Hoeffding's inequality strictly on `n = 2`, `m = 2`, `X = ![1, -1]` (`0 > -2`). -/
theorem hoeffding_witness_strict_concave_reversed :
    let X : Fin 2 → ℝ := ![1, -1]
    let φ : ℝ → ℝ := fun x ↦ -(x ^ 2)
    ConcaveOn ℝ Set.univ φ ∧
      (Nat.factorial 2 : ℝ)⁻¹ * ∑ π : Equiv.Perm (Fin 2), φ (∑ i : Fin 2, X (π i)) = 0 ∧
      ((2 : ℝ) ^ 2)⁻¹ * ∑ σ : Fin 2 → Fin 2, φ (∑ i : Fin 2, X (σ i)) = -2 ∧
      ¬ ((Nat.factorial 2 : ℝ)⁻¹ * ∑ π : Equiv.Perm (Fin 2), φ (∑ i : Fin 2, X (π i)) ≤
        ((2 : ℝ) ^ 2)⁻¹ * ∑ σ : Fin 2 → Fin 2, φ (∑ i : Fin 2, X (σ i))) := by
  have hconc : ConcaveOn ℝ Set.univ (fun x : ℝ ↦ -(x ^ 2)) :=
    (Even.convexOn_pow (n := 2) (by decide)).neg
  have hlhs :
      (Nat.factorial 2 : ℝ)⁻¹ *
          ∑ π : Equiv.Perm (Fin 2), -((∑ i : Fin 2, (![1, -1] : Fin 2 → ℝ) (π i)) ^ 2) = 0 := by
    simp_rw [sum_perm_fin2_eq]
    norm_num
  have hrhs :
      ((2 : ℝ) ^ 2)⁻¹ *
          ∑ σ : Fin 2 → Fin 2, -((∑ i : Fin 2, (![1, -1] : Fin 2 → ℝ) (σ i)) ^ 2) = -2 := by
    rw [Finset.sum_neg_distrib, sum_fun_fin2_sq]
    norm_num
  refine ⟨hconc, hlhs, hrhs, ?_⟩
  rw [hlhs, hrhs]
  norm_num

end Witnesses

end ProbabilityTheory
