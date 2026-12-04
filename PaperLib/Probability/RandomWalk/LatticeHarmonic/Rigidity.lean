module

public import PaperLib.Probability.RandomWalk.LatticeHarmonic.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Analysis.Convex.Measure
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Rigidity, Closedness, and Null Residual Boundaries for Exponential Harmonic Loci

This module establishes the geometric and topological structure of `intExpHarmonicSet μ` (`d = 1`)
and `latticeExpHarmonicSet μ` (`d ≥ 0`).

## Main declarations

- `ProbabilityTheory.exists_subset_pair_intExpHarmonicSet`,
  `ProbabilityTheory.finite_intExpHarmonicSet`,
  `ProbabilityTheory.encard_intExpHarmonicSet_le_two`,
  `ProbabilityTheory.isClosed_intExpHarmonicSet` (and `Fin 1 → ℤ` counterparts
  `exists_subset_pair_latticeExpHarmonicSet_one`, `finite_latticeExpHarmonicSet_one`,
  `encard_latticeExpHarmonicSet_one_le_two`, `isClosed_latticeExpHarmonicSet_one`): 1D rigidity
  showing that `intExpHarmonicSet μ` has cardinality at most `2` whenever `μ ≠ Measure.dirac 0`,
  and is closed for every probability measure on `ℤ` or `Fin 1 → ℤ`.
- `ProbabilityTheory.HasSuperExpMoment`, `ProbabilityTheory.hasSuperExpMoment_def`,
  `ProbabilityTheory.HasSuperExpMoment.isFiniteMeasure`,
  `ProbabilityTheory.exists_pos_mul_norm_le_seminorm_of_finiteDimensional`,
  `ProbabilityTheory.exists_pos_mul_norm_le_seminorm`,
  `ProbabilityTheory.isClosed_latticeExpHarmonicSet_of_hasSuperExpMoment`: norm dominance for
  definite seminorms on finite-dimensional real spaces and closedness of `latticeExpHarmonicSet μ`
  under a finite super-exponential moment.
- `ProbabilityTheory.convex_latticeExpMomentSet`,
  `ProbabilityTheory.closure_latticeExpHarmonicSet_inter_interior_subset`,
  `ProbabilityTheory.closure_latticeExpHarmonicSet_sdiff_subset_frontier`,
  `ProbabilityTheory.volume_frontier_eq_zero_of_convex`,
  `ProbabilityTheory.volume_closure_latticeExpHarmonicSet_sdiff_eq_zero`: convexity of
  `latticeExpMomentSet μ`, stability of `latticeExpHarmonicSet μ` on `interior E_μ`, and
  Lebesgue-nullity of `closure E_μ^1 \ E_μ^1`.
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace ProbabilityTheory

/-! ### 1. One-dimensional rigidity (`encard ≤ 2` and unconditional closedness) -/

section OneDimRigidity

private lemma eq_dirac_zero_of_measure_compl_eq_zero {μ : Measure ℤ} [IsProbabilityMeasure μ]
    (hcompl : μ ({0}ᶜ) = 0) : μ = Measure.dirac 0 := by
  have h0 : μ {0} = 1 := by
    have hadd := measure_add_measure_compl (s := ({0} : Set ℤ)) (measurableSet_singleton 0) (μ := μ)
    rw [hcompl, add_zero, measure_univ] at hadd
    exact hadd
  ext s hs
  by_cases hmem : (0 : ℤ) ∈ s
  · have hs_eq : s = {0} ∪ (s \ {0}) := by ext x; by_cases hx : x = 0 <;> simp [hx, hmem]
    have hnull : μ (s \ {0}) = 0 := measure_mono_null (fun _ hx ↦ hx.2) hcompl
    have hle : μ {0} ≤ μ s := measure_mono (Set.singleton_subset_iff.mpr hmem)
    have hge : μ s ≤ μ {0} := by
      calc μ s = μ ({0} ∪ (s \ {0})) := by rw [← hs_eq]
        _ ≤ μ {0} + μ (s \ {0}) := measure_union_le _ _
        _ = μ {0} := by rw [hnull, add_zero]
    rw [le_antisymm hge hle, h0, Measure.dirac_apply_of_mem hmem]
  · have hnull : μ s = 0 :=
      measure_mono_null (fun x (hx : x ∈ s) ↦
        show x ∈ ({0} : Set ℤ)ᶜ from fun hx0 ↦ hmem ((Set.mem_singleton_iff.mp hx0) ▸ hx)) hcompl
    rw [hnull, Measure.dirac_apply' _ hs, Set.indicator_of_notMem hmem]

private lemma not_three_mem_intExpHarmonicSet {μ : Measure ℤ} [IsProbabilityMeasure μ]
    (hμ : μ ≠ Measure.dirac 0) {s₁ s₂ s₃ : ℝ}
    (hs₁ : s₁ ∈ intExpHarmonicSet μ) (hs₂ : s₂ ∈ intExpHarmonicSet μ)
    (hs₃ : s₃ ∈ intExpHarmonicSet μ) (h12 : s₁ < s₂) (h23 : s₂ < s₃) : False := by
  obtain ⟨h1_int, h1_eq⟩ := (mem_intExpHarmonicSet_iff μ s₁).mp hs₁
  obtain ⟨h2_int, h2_eq⟩ := (mem_intExpHarmonicSet_iff μ s₂).mp hs₂
  obtain ⟨h3_int, h3_eq⟩ := (mem_intExpHarmonicSet_iff μ s₃).mp hs₃
  let t : ℝ := (s₂ - s₁) / (s₃ - s₁)
  have h13 : 0 < s₃ - s₁ := by linarith
  have ht0 : 0 < t := div_pos (by linarith) h13
  have ht1 : t < 1 := (div_lt_one h13).mpr (by linarith)
  have h1mt : 0 < 1 - t := sub_pos.mpr ht1
  have hcomb : (1 - t) * s₁ + t * s₃ = s₂ := by simp only [t]; field_simp [h13.ne']; ring
  let g : ℤ → ℝ := fun x ↦
    (1 - t) * intPositiveChar s₁ x + t * intPositiveChar s₃ x - intPositiveChar s₂ x
  have hgnn : ∀ x : ℤ, 0 ≤ g x := fun x ↦ by
    have hx : (x : ℝ) * s₂ = (1 - t) * ((x : ℝ) * s₁) + t * ((x : ℝ) * s₃) := by
      calc (x : ℝ) * s₂ = (x : ℝ) * ((1 - t) * s₁ + t * s₃) := by rw [hcomb]
        _ = (1 - t) * ((x : ℝ) * s₁) + t * ((x : ℝ) * s₃) := by ring
    have hconv := strictConvexOn_exp.convexOn.2 (Set.mem_univ ((x : ℝ) * s₁))
      (Set.mem_univ ((x : ℝ) * s₃)) h1mt.le ht0.le (sub_add_cancel 1 t)
    simp only [smul_eq_mul] at hconv
    rw [← hx] at hconv
    dsimp only [g]
    simp only [intPositiveChar_def]
    linarith
  have hgpos : ∀ x : ℤ, x ≠ 0 → 0 < g x := fun x hx0 ↦ by
    have hxne : (x : ℝ) * s₁ ≠ (x : ℝ) * s₃ := fun heq ↦
      h13.ne' (sub_eq_zero.mpr (mul_left_cancel₀ (Int.cast_ne_zero.mpr hx0) heq).symm)
    have hx : (x : ℝ) * s₂ = (1 - t) * ((x : ℝ) * s₁) + t * ((x : ℝ) * s₃) := by
      calc (x : ℝ) * s₂ = (x : ℝ) * ((1 - t) * s₁ + t * s₃) := by rw [hcomb]
        _ = (1 - t) * ((x : ℝ) * s₁) + t * ((x : ℝ) * s₃) := by ring
    have hstrict := strictConvexOn_exp.2 (Set.mem_univ ((x : ℝ) * s₁))
      (Set.mem_univ ((x : ℝ) * s₃)) hxne h1mt ht0 (sub_add_cancel 1 t)
    simp only [smul_eq_mul] at hstrict
    rw [← hx] at hstrict
    dsimp only [g]
    simp only [intPositiveChar_def]
    linarith
  have hgint : Integrable g μ := ((h1_int.const_mul (1 - t)).add (h3_int.const_mul t)).sub h2_int
  have hg_int_zero : ∫ x, g x ∂μ = 0 := by
    have hsub : ∫ x, ((1 - t) * intPositiveChar s₁ x + t * intPositiveChar s₃ x) -
          intPositiveChar s₂ x ∂μ =
        ∫ x, ((1 - t) * intPositiveChar s₁ x + t * intPositiveChar s₃ x) ∂μ -
          ∫ x, intPositiveChar s₂ x ∂μ :=
      integral_sub ((h1_int.const_mul (1 - t)).add (h3_int.const_mul t)) h2_int
    have hadd : ∫ x, (1 - t) * intPositiveChar s₁ x + t * intPositiveChar s₃ x ∂μ =
        ∫ x, (1 - t) * intPositiveChar s₁ x ∂μ + ∫ x, t * intPositiveChar s₃ x ∂μ :=
      integral_add (h1_int.const_mul (1 - t)) (h3_int.const_mul t)
    calc ∫ x, g x ∂μ = ∫ x, ((1 - t) * intPositiveChar s₁ x + t * intPositiveChar s₃ x) ∂μ -
          ∫ x, intPositiveChar s₂ x ∂μ := hsub
      _ = (1 - t) * ∫ x, intPositiveChar s₁ x ∂μ + t * ∫ x, intPositiveChar s₃ x ∂μ -
            ∫ x, intPositiveChar s₂ x ∂μ := by
          rw [hadd, integral_const_mul, integral_const_mul]
      _ = 0 := by rw [h1_eq, h2_eq, h3_eq]; ring
  have hcompl : μ ({0}ᶜ) = 0 := by
    refine measure_mono_null (fun x hx ↦ ?_)
      (ae_iff.mp ((integral_eq_zero_iff_of_nonneg hgnn hgint).mp hg_int_zero))
    simp only [Set.mem_compl_iff, Set.mem_singleton_iff] at hx
    simp only [Set.mem_ofPred_eq, Pi.zero_apply]
    exact (hgpos x hx).ne'
  exact hμ (eq_dirac_zero_of_measure_compl_eq_zero hcompl)

/-- If `μ` is a probability measure on `ℤ` with `μ ≠ Measure.dirac 0`, then `intExpHarmonicSet μ`
is contained in a pair `{a, b}`. -/
theorem exists_subset_pair_intExpHarmonicSet {μ : Measure ℤ} [IsProbabilityMeasure μ]
    (hμ : μ ≠ Measure.dirac 0) :
    ∃ a b : ℝ, intExpHarmonicSet μ ⊆ {a, b} := by
  by_contra! hno
  have hne : (intExpHarmonicSet μ).Nonempty := by
    by_contra hempty; rw [Set.not_nonempty_iff_eq_empty] at hempty; exact hno 0 0 (by simp [hempty])
  obtain ⟨a, ha⟩ := hne
  have hex_b : ∃ b ∈ intExpHarmonicSet μ, b ≠ a := by
    by_contra! hsub; exact hno a a fun x hx ↦ by simp [hsub x hx]
  obtain ⟨b, hb, hba⟩ := hex_b
  have hex_c : ∃ c ∈ intExpHarmonicSet μ, c ≠ a ∧ c ≠ b := by
    by_contra! hsub
    exact hno a b fun x hx ↦ by
      by_cases hxa : x = a
      · simp [hxa]
      · simp [hsub x hx hxa]
  obtain ⟨c, hc, hca, hcb⟩ := hex_c
  have htri : ∀ x y z : ℝ, x ∈ intExpHarmonicSet μ → y ∈ intExpHarmonicSet μ →
      z ∈ intExpHarmonicSet μ → x < y → y < z → False :=
    fun _ _ _ hx hy hz hxy hyz ↦ not_three_mem_intExpHarmonicSet hμ hx hy hz hxy hyz
  rcases lt_or_gt_of_ne hba.symm with hab | hba'
  · rcases lt_or_gt_of_ne hcb.symm with hbc | hcb'
    · exact htri a b c ha hb hc hab hbc
    · rcases lt_or_gt_of_ne hca.symm with hac | hca'
      · exact htri a c b ha hc hb hac hcb'
      · exact htri c a b hc ha hb hca' hab
  · rcases lt_or_gt_of_ne hca.symm with hac | hca'
    · exact htri b a c hb ha hc hba' hac
    · rcases lt_or_gt_of_ne hcb.symm with hbc | hcb'
      · exact htri b c a hb hc ha hbc hca'
      · exact htri c b a hc hb ha hcb' hba'

/-- For any probability measure `μ ≠ Measure.dirac 0` on `ℤ`, `intExpHarmonicSet μ` is finite. -/
theorem finite_intExpHarmonicSet {μ : Measure ℤ} [IsProbabilityMeasure μ]
    (hμ : μ ≠ Measure.dirac 0) :
    (intExpHarmonicSet μ).Finite := by
  obtain ⟨a, b, hsub⟩ := exists_subset_pair_intExpHarmonicSet hμ
  exact ((Set.finite_singleton b).insert a).subset hsub

/-- **1D At-Most-Two-Points Rigidity**: for any probability measure `μ ≠ Measure.dirac 0` on `ℤ`,
`intExpHarmonicSet μ` has cardinality at most `2`. -/
theorem encard_intExpHarmonicSet_le_two {μ : Measure ℤ} [IsProbabilityMeasure μ]
    (hμ : μ ≠ Measure.dirac 0) :
    (intExpHarmonicSet μ).encard ≤ 2 := by
  obtain ⟨a, b, hsub⟩ := exists_subset_pair_intExpHarmonicSet hμ
  calc (intExpHarmonicSet μ).encard ≤ ({a, b} : Set ℝ).encard := Set.encard_le_encard hsub
    _ ≤ ({b} : Set ℝ).encard + 1 := Set.encard_insert_le {b} a
    _ = 2 := by rw [Set.encard_singleton]; norm_num

/-- For EVERY probability measure `μ` on `ℤ` (including `Measure.dirac 0`), `intExpHarmonicSet μ`
is closed in `ℝ`. -/
theorem isClosed_intExpHarmonicSet {μ : Measure ℤ} [IsProbabilityMeasure μ] :
    IsClosed (intExpHarmonicSet μ) := by
  by_cases hμ : μ = Measure.dirac 0
  · subst hμ; rw [intExpHarmonicSet_dirac_zero]; exact isClosed_univ
  · exact (finite_intExpHarmonicSet hμ).isClosed

/-- `Fin 1 → ℤ` counterpart of `exists_subset_pair_intExpHarmonicSet`. -/
theorem exists_subset_pair_latticeExpHarmonicSet_one {μ : Measure (Fin 1 → ℤ)}
    [IsProbabilityMeasure μ] (hμ : μ ≠ Measure.dirac 0) :
    ∃ a b : Fin 1 → ℝ, latticeExpHarmonicSet μ ⊆ {a, b} := by
  let eℤ := MeasurableEquiv.funUnique (Fin 1) ℤ
  let eℝ := Equiv.funUnique (Fin 1) ℝ
  have hmap : μ.map eℤ ≠ Measure.dirac 0 := by
    intro heq
    apply hμ
    have h1 : (μ.map eℤ).map eℤ.symm = (Measure.dirac (0 : ℤ)).map eℤ.symm :=
      congrArg (Measure.map eℤ.symm) heq
    have hid : (⇑eℤ.symm ∘ ⇑eℤ) = id := funext eℤ.symm_apply_apply
    rw [Measure.map_map eℤ.symm.measurable eℤ.measurable, hid, Measure.map_id,
      Measure.map_dirac' eℤ.symm.measurable] at h1
    have hz : eℤ.symm 0 = 0 := rfl
    rwa [hz] at h1
  obtain ⟨a, b, hsub⟩ := exists_subset_pair_intExpHarmonicSet hmap
  refine ⟨eℝ.symm a, eℝ.symm b, fun s hs ↦ ?_⟩
  rw [latticeExpHarmonicSet_one_eq_preimage_intExpHarmonicSet] at hs
  rcases hsub hs with h | h
  · left; exact eℝ.injective (by simpa [eℝ] using h)
  · right; exact eℝ.injective (by simpa [eℝ] using h)

/-- `Fin 1 → ℤ` counterpart of `finite_intExpHarmonicSet`. -/
theorem finite_latticeExpHarmonicSet_one {μ : Measure (Fin 1 → ℤ)}
    [IsProbabilityMeasure μ] (hμ : μ ≠ Measure.dirac 0) :
    (latticeExpHarmonicSet μ).Finite := by
  obtain ⟨a, b, hsub⟩ := exists_subset_pair_latticeExpHarmonicSet_one hμ
  exact ((Set.finite_singleton b).insert a).subset hsub

/-- `Fin 1 → ℤ` counterpart of `encard_intExpHarmonicSet_le_two`. -/
theorem encard_latticeExpHarmonicSet_one_le_two {μ : Measure (Fin 1 → ℤ)}
    [IsProbabilityMeasure μ] (hμ : μ ≠ Measure.dirac 0) :
    (latticeExpHarmonicSet μ).encard ≤ 2 := by
  obtain ⟨a, b, hsub⟩ := exists_subset_pair_latticeExpHarmonicSet_one hμ
  calc (latticeExpHarmonicSet μ).encard ≤ ({a, b} : Set (Fin 1 → ℝ)).encard :=
      Set.encard_le_encard hsub
    _ ≤ ({b} : Set (Fin 1 → ℝ)).encard + 1 := Set.encard_insert_le {b} a
    _ = 2 := by rw [Set.encard_singleton]; norm_num

/-- `Fin 1 → ℤ` counterpart of `isClosed_intExpHarmonicSet`. -/
theorem isClosed_latticeExpHarmonicSet_one {μ : Measure (Fin 1 → ℤ)}
    [IsProbabilityMeasure μ] :
    IsClosed (latticeExpHarmonicSet μ) := by
  rw [latticeExpHarmonicSet_one_eq_preimage_intExpHarmonicSet]
  exact isClosed_intExpHarmonicSet.preimage (continuous_apply 0)

end OneDimRigidity

/-! ### 2. Finite-dimensional norm equivalence and super-exponential closedness -/

section SuperExpMoment

/-- A measure `μ` on `Fin d → ℤ` has a finite super-exponential moment if there exist `ε > 0`
and a definite seminorm `N` on `Fin d → ℝ` such that `x ↦ Real.exp ((N (Int.cast ∘ x)) ^ (1 + ε))`
is `μ`-integrable. -/
def HasSuperExpMoment {d : ℕ} (μ : Measure (Fin d → ℤ)) : Prop :=
  ∃ (ε : ℝ) (N : Seminorm ℝ (Fin d → ℝ)),
    0 < ε ∧ (∀ v, N v = 0 → v = 0) ∧
      Integrable (fun x : Fin d → ℤ ↦ Real.exp ((N (Int.cast ∘ x)) ^ (1 + ε))) μ

/-- Definitional expansion of `HasSuperExpMoment`. -/
theorem hasSuperExpMoment_def {d : ℕ} (μ : Measure (Fin d → ℤ)) :
    HasSuperExpMoment μ ↔
      ∃ (ε : ℝ) (N : Seminorm ℝ (Fin d → ℝ)),
        0 < ε ∧ (∀ v, N v = 0 → v = 0) ∧
          Integrable (fun x : Fin d → ℤ ↦ Real.exp ((N (Int.cast ∘ x)) ^ (1 + ε))) μ :=
  Iff.rfl

/-- Any measure with a finite super-exponential moment is a finite measure. -/
theorem HasSuperExpMoment.isFiniteMeasure {d : ℕ} {μ : Measure (Fin d → ℤ)}
    (hμ : HasSuperExpMoment μ) : IsFiniteMeasure μ := by
  obtain ⟨ε, N, -, -, hint⟩ := hμ
  refine ⟨?_⟩
  have h1 : Integrable (fun _ : Fin d → ℤ ↦ (1 : ℝ)) μ := by
    refine hint.mono Measurable.of_discrete.aestronglyMeasurable (Eventually.of_forall fun x ↦ ?_)
    have hnn : 0 ≤ (N (Int.cast ∘ x)) ^ (1 + ε) := Real.rpow_nonneg (apply_nonneg N _) _
    rw [Real.norm_of_nonneg zero_le_one, Real.norm_of_nonneg (Real.exp_pos _).le]
    exact Real.one_le_exp hnn
  simpa [HasFiniteIntegral] using h1.hasFiniteIntegral

private lemma continuous_seminorm_of_basis {ι E : Type*} [Finite ι]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (B : Module.Basis ι ℝ E) (N : Seminorm ℝ E) : Continuous N := by
  cases nonempty_fintype ι
  let coordL : ι → E →L[ℝ] ℝ := fun i ↦ ⟨B.coord i, (B.coord i).continuous_of_finiteDimensional⟩
  let M : ℝ := ∑ i : ι, ‖coordL i‖ * N (B i)
  have hM : 0 ≤ M := Finset.sum_nonneg fun i _ ↦ mul_nonneg (norm_nonneg _) (apply_nonneg N _)
  have hsum_le : ∀ (s : Finset ι) (f : ι → E), N (∑ i ∈ s, f i) ≤ ∑ i ∈ s, N (f i) := by
    intro s f
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih =>
      rw [Finset.sum_insert hi, Finset.sum_insert hi]
      exact (map_add_le_add N _ _).trans (add_le_add le_rfl ih)
  have hlip : ∀ u v : E, |N u - N v| ≤ M * ‖u - v‖ := fun u v ↦ by
    have hsub : N (u - v) ≤ M * ‖u - v‖ := by
      have hexp : u - v = ∑ i : ι, (B.coord i (u - v)) • B i := by
        simp_rw [Module.Basis.coord_apply, B.sum_repr]
      calc N (u - v) = N (∑ i : ι, (B.coord i (u - v)) • B i) := by conv_lhs => rw [hexp]
        _ ≤ ∑ i : ι, N ((B.coord i (u - v)) • B i) := hsum_le Finset.univ _
        _ = ∑ i : ι, |B.coord i (u - v)| * N (B i) :=
          Finset.sum_congr rfl fun i _ ↦ by rw [map_smul_eq_mul, Real.norm_eq_abs]
        _ ≤ ∑ i : ι, (‖coordL i‖ * ‖u - v‖) * N (B i) :=
          Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right
            ((coordL i).le_opNorm (u - v)) (apply_nonneg N _)
        _ = M * ‖u - v‖ := by
          simp only [M, Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    have htri1 : N u - N v ≤ N (u - v) := by
      have hu := map_add_le_add N (u - v) v
      rw [sub_add_cancel] at hu
      linarith
    have htri2 : N v - N u ≤ N (u - v) := by
      have hv := map_add_le_add N (-(u - v)) u
      rw [map_neg_eq_map, neg_sub, sub_add_cancel] at hv
      linarith
    exact (abs_sub_le_iff.mpr ⟨htri1, htri2⟩).trans hsub
  refine continuous_iff_continuousAt.mpr fun u ↦ Metric.continuousAt_iff.mpr fun ε hε ↦ ?_
  refine ⟨ε / (M + 1), div_pos hε (by linarith), fun {v} hv ↦ ?_⟩
  rw [Real.dist_eq]
  calc |N v - N u| ≤ M * ‖v - u‖ := hlip v u
    _ = M * dist v u := by rw [dist_eq_norm]
    _ < (M + 1) * (ε / (M + 1)) := by
      by_cases hM0 : M = 0
      · rw [hM0]; simpa using hε
      · exact lt_of_lt_of_le (mul_lt_mul_of_pos_left hv (lt_of_le_of_ne hM (Ne.symm hM0)))
          (mul_le_mul_of_nonneg_right (by linarith) (div_pos hε (by linarith)).le)
    _ = ε := by field_simp [show M + 1 ≠ 0 by linarith]

/-- Every definite seminorm on a finite-dimensional real normed space dominates a positive multiple
of the norm. -/
theorem exists_pos_mul_norm_le_seminorm_of_finiteDimensional {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (N : Seminorm ℝ E) (hN : ∀ v, N v = 0 → v = 0) :
    ∃ c > 0, ∀ v : E, c * ‖v‖ ≤ N v := by
  rcases subsingleton_or_nontrivial E with _ | _
  · exact ⟨1, zero_lt_one, fun v ↦ by
      rw [Subsingleton.elim v 0, norm_zero, mul_zero]; exact apply_nonneg N 0⟩
  · obtain ⟨v₀, hv₀⟩ := exists_ne (0 : E)
    have hne : (Metric.sphere (0 : E) 1).Nonempty :=
      ⟨‖v₀‖⁻¹ • v₀, by simp [norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv₀)]⟩
    obtain ⟨u₀, hu₀, hmin⟩ := (isCompact_sphere (0 : E) 1).exists_isMinOn hne
      (continuous_seminorm_of_basis (Module.finBasis ℝ E) N).continuousOn
    have hu₀_norm : ‖u₀‖ = 1 := by simpa using hu₀
    have hu₀_ne : u₀ ≠ 0 := fun h ↦ by simp [h] at hu₀_norm
    refine ⟨N u₀, lt_of_le_of_ne (apply_nonneg N u₀) (fun h ↦ hu₀_ne (hN u₀ h.symm)), fun v ↦ ?_⟩
    by_cases hv : v = 0
    · subst hv; simp
    · have hvn : 0 < ‖v‖ := norm_pos_iff.mpr hv
      have hu_mem : ‖v‖⁻¹ • v ∈ Metric.sphere (0 : E) 1 := by
        simp [norm_smul, inv_mul_cancel₀ hvn.ne']
      have hle : N u₀ ≤ N (‖v‖⁻¹ • v) := hmin hu_mem
      rw [map_smul_eq_mul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hvn.le)] at hle
      exact (mul_comm (N u₀) ‖v‖).symm ▸ (le_inv_mul_iff₀ hvn).mp hle

/-- Every definite seminorm on `Fin d → ℝ` dominates a positive multiple of the standard `ℓ^∞`
norm. -/
theorem exists_pos_mul_norm_le_seminorm {d : ℕ} (N : Seminorm ℝ (Fin d → ℝ))
    (hN : ∀ v, N v = 0 → v = 0) :
    ∃ c > 0, ∀ v : Fin d → ℝ, c * ‖v‖ ≤ N v :=
  exists_pos_mul_norm_le_seminorm_of_finiteDimensional N hN

/-- If a measure `μ` on `Fin d → ℤ` has a finite super-exponential moment, then
`latticeExpHarmonicSet μ` is closed in `Fin d → ℝ`. -/
theorem isClosed_latticeExpHarmonicSet_of_hasSuperExpMoment {d : ℕ}
    {μ : Measure (Fin d → ℤ)} (hsuper : HasSuperExpMoment μ) :
    IsClosed (latticeExpHarmonicSet μ) := by
  rw [← isSeqClosed_iff_isClosed]
  intro s t hs ht
  rw [hasSuperExpMoment_def] at hsuper
  obtain ⟨ε, N, hε, hN, hNint⟩ := hsuper
  obtain ⟨c, hc_pos, hc_le⟩ := exists_pos_mul_norm_le_seminorm N hN
  have hsn_bdd : ∃ R : ℝ, 0 < R ∧ ∀ n : ℕ, ‖s n‖ ≤ R := by
    obtain ⟨N₀, hN₀⟩ := (Metric.tendsto_atTop.mp ht.norm) 1 zero_lt_one
    let M₀ : ℝ :=
      (Finset.range (N₀ + 1)).sup' ⟨0, Finset.mem_range.mpr (Nat.succ_pos N₀)⟩ (fun k ↦ ‖s k‖)
    refine ⟨max (‖t‖ + 1) M₀, lt_of_lt_of_le (by linarith [norm_nonneg t]) (le_max_left _ _),
      fun n ↦ ?_⟩
    by_cases hn : N₀ ≤ n
    · have hdist := hN₀ n hn; rw [Real.dist_eq] at hdist
      linarith [(abs_sub_lt_iff.mp hdist).1, le_max_left (‖t‖ + 1) M₀]
    · exact le_trans (Finset.le_sup' (fun k ↦ ‖s k‖) (Finset.mem_range.mpr (by omega)))
        (le_max_right _ _)
  obtain ⟨R, hR_pos, hR⟩ := hsn_bdd
  let A : ℝ := (d : ℝ) * R * c⁻¹
  have hA : 0 ≤ A :=
    mul_nonneg (mul_nonneg (Nat.cast_nonneg d) hR_pos.le) (inv_nonneg.mpr hc_pos.le)
  have hpow := (tendsto_rpow_atTop hε).eventually (Filter.eventually_ge_atTop A)
  rw [Filter.eventually_atTop] at hpow
  obtain ⟨M₁, hM₁⟩ := hpow
  let M₂ : ℝ := max M₁ 0
  have hM₂_nn : 0 ≤ M₂ := le_max_right M₁ 0
  have h_lin_pow : ∀ y : ℝ, 0 ≤ y → A * y ≤ y ^ (1 + ε) + A * M₂ := fun y hy ↦ by
    by_cases hyM : y ≤ M₂
    · exact le_add_of_nonneg_of_le (Real.rpow_nonneg hy _) (mul_le_mul_of_nonneg_left hyM hA)
    · have hy_gt : M₂ < y := lt_of_not_ge hyM
      have hy_pos : 0 < y := lt_of_le_of_lt hM₂_nn hy_gt
      have hmul : A * y ≤ y ^ ε * y :=
        mul_le_mul_of_nonneg_right (hM₁ y ((le_max_left M₁ 0).trans hy_gt.le)) hy
      have hrpow : y ^ ε * y = y ^ (1 + ε) := by
        rw [Real.rpow_add hy_pos, Real.rpow_one, mul_comm]
      linarith [mul_nonneg hA hM₂_nn]
  let bound : (Fin d → ℤ) → ℝ :=
    fun x ↦ Real.exp (A * M₂) * Real.exp ((N (Int.cast ∘ x)) ^ (1 + ε))
  have hbound_int : Integrable bound μ := hNint.const_mul (Real.exp (A * M₂))
  have hbound : ∀ n : ℕ, ∀ x : Fin d → ℤ, ‖latticePositiveChar (s n) x‖ ≤ bound x := fun n x ↦ by
    rw [Real.norm_of_nonneg (latticePositiveChar_nonneg (s n) x), latticePositiveChar_def]
    have hsum : ∑ i : Fin d, (x i : ℝ) * s n i ≤ A * N (Int.cast ∘ x) := by
      have h1 : ∑ i : Fin d, (x i : ℝ) * s n i ≤
          ∑ _ : Fin d, ‖(Int.cast ∘ x : Fin d → ℝ)‖ * R := by
        refine Finset.sum_le_sum fun i _ ↦ (le_abs_self _).trans ?_
        rw [abs_mul]
        exact mul_le_mul (norm_le_pi_norm (Int.cast ∘ x : Fin d → ℝ) i)
          ((norm_le_pi_norm (s n) i).trans (hR n)) (abs_nonneg _) (norm_nonneg _)
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h1
      have h2 : ‖(Int.cast ∘ x : Fin d → ℝ)‖ ≤ c⁻¹ * N (Int.cast ∘ x) := by
        rw [← div_eq_inv_mul, le_div_iff₀ hc_pos, mul_comm]; exact hc_le (Int.cast ∘ x)
      calc ∑ i : Fin d, (x i : ℝ) * s n i
          ≤ (d : ℝ) * R * ‖(Int.cast ∘ x : Fin d → ℝ)‖ := by linarith
        _ ≤ (d : ℝ) * R * (c⁻¹ * N (Int.cast ∘ x)) :=
          mul_le_mul_of_nonneg_left h2 (mul_nonneg (Nat.cast_nonneg d) hR_pos.le)
        _ = A * N (Int.cast ∘ x) := by simp only [A, mul_assoc]
    calc Real.exp (∑ i : Fin d, (x i : ℝ) * s n i)
        ≤ Real.exp (A * N (Int.cast ∘ x)) := Real.exp_le_exp.mpr hsum
      _ ≤ Real.exp ((N (Int.cast ∘ x)) ^ (1 + ε) + A * M₂) :=
          Real.exp_le_exp.mpr (h_lin_pow (N (Int.cast ∘ x)) (apply_nonneg N _))
      _ = bound x := by rw [Real.exp_add, mul_comm]
  have hlim_pt := tendsto_latticePositiveChar_iff.mpr ht
  have ht_bound : ∀ x : Fin d → ℤ, ‖latticePositiveChar t x‖ ≤ ‖bound x‖ := fun x ↦
    (le_of_tendsto (hlim_pt x).norm (Eventually.of_forall fun n ↦ hbound n x)).trans
      (le_abs_self _)
  have ht_int : Integrable (latticePositiveChar t) μ :=
    hbound_int.mono Measurable.of_discrete.aestronglyMeasurable (Eventually.of_forall ht_bound)
  have ht_lim := tendsto_integral_of_dominated_convergence bound
    (fun _ ↦ Measurable.of_discrete.aestronglyMeasurable) hbound_int
    (fun n ↦ Eventually.of_forall (hbound n)) (Eventually.of_forall hlim_pt)
  have hconst : Tendsto (fun n ↦ ∫ x, latticePositiveChar (s n) x ∂μ) atTop (𝓝 (1 : ℝ)) := by
    have hfun : (fun n ↦ ∫ x, latticePositiveChar (s n) x ∂μ) = fun _ ↦ 1 := by
      ext n; exact ((mem_latticeExpHarmonicSet_iff μ (s n)).mp (hs n)).2
    rw [hfun]; exact tendsto_const_nhds
  exact (mem_latticeExpHarmonicSet_iff μ t).mpr ⟨ht_int, tendsto_nhds_unique ht_lim hconst⟩

end SuperExpMoment

/-! ### 3. Convexity of `E_μ` and Lebesgue-nullity of `closure E_μ^1 \ E_μ^1` -/

section NullResidual

/-- For every measure `μ : Measure (Fin d → ℤ)`, the exponential moment set `latticeExpMomentSet μ`
is convex in `Fin d → ℝ`. -/
theorem convex_latticeExpMomentSet {d : ℕ} (μ : Measure (Fin d → ℤ)) :
    Convex ℝ (latticeExpMomentSet μ) := by
  intro s₁ hs₁ s₂ hs₂ a b ha hb hab
  rw [mem_latticeExpMomentSet_iff] at hs₁ hs₂ ⊢
  refine (hs₁.const_mul a |>.add (hs₂.const_mul b)).mono Measurable.of_discrete.aestronglyMeasurable
    (Eventually.of_forall fun x ↦ ?_)
  have hcomb : ∑ i : Fin d, (x i : ℝ) * (a • s₁ + b • s₂) i =
      a * (∑ i : Fin d, (x i : ℝ) * s₁ i) + b * (∑ i : Fin d, (x i : ℝ) * s₂ i) := by
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add, Finset.sum_add_distrib,
      Finset.mul_sum]
    exact congr_arg₂ (· + ·) (Finset.sum_congr rfl fun _ _ ↦ by ring)
      (Finset.sum_congr rfl fun _ _ ↦ by ring)
  have hconv := convexOn_exp.2 (Set.mem_univ (∑ i : Fin d, (x i : ℝ) * s₁ i))
    (Set.mem_univ (∑ i : Fin d, (x i : ℝ) * s₂ i)) ha hb hab
  simp only [smul_eq_mul] at hconv
  have hrhs_nn : 0 ≤ a * latticePositiveChar s₁ x + b * latticePositiveChar s₂ x :=
    add_nonneg (mul_nonneg ha (latticePositiveChar_nonneg _ _))
      (mul_nonneg hb (latticePositiveChar_nonneg _ _))
  rw [Real.norm_of_nonneg (latticePositiveChar_nonneg _ _),
    show ‖((fun y ↦ a * latticePositiveChar s₁ y) + fun y ↦ b * latticePositiveChar s₂ y) x‖ =
      a * latticePositiveChar s₁ x + b * latticePositiveChar s₂ x from
      Real.norm_of_nonneg hrhs_nn, latticePositiveChar_def, latticePositiveChar_def,
      latticePositiveChar_def, hcomb]
  exact hconv

/-- Any limit point of `latticeExpHarmonicSet μ` that lies in the interior of
`latticeExpMomentSet μ` already belongs to `latticeExpHarmonicSet μ`. -/
theorem closure_latticeExpHarmonicSet_inter_interior_subset {d : ℕ}
    (μ : Measure (Fin d → ℤ)) :
    closure (latticeExpHarmonicSet μ) ∩ interior (latticeExpMomentSet μ) ⊆
      latticeExpHarmonicSet μ := by
  intro t ⟨ht_cl, ht_int⟩
  obtain ⟨δ, hδ, hball⟩ :=
    Metric.nhds_basis_closedBall.mem_iff.mp (mem_interior_iff_mem_nhds.mp ht_int)
  let corner : (Fin d → Bool) → Fin d → ℝ := fun σ i ↦ t i + if σ i then δ else -δ
  have hcorner_mem : ∀ σ : Fin d → Bool, Integrable (latticePositiveChar (corner σ)) μ :=
    fun σ ↦ (mem_latticeExpMomentSet_iff μ (corner σ)).mp <| by
      refine hball ?_
      rw [Metric.mem_closedBall, dist_eq_norm, pi_norm_le_iff_of_nonneg hδ.le]
      intro i
      simp only [corner, Pi.sub_apply, add_sub_cancel_left]
      cases σ i <;> simp [abs_of_pos hδ]
  let bound : (Fin d → ℤ) → ℝ := fun x ↦ ∑ σ : Fin d → Bool, latticePositiveChar (corner σ) x
  have hbound_int : Integrable bound μ :=
    integrable_finsetSum Finset.univ fun σ _ ↦ hcorner_mem σ
  have hdom : ∀ u ∈ Metric.closedBall t δ, ∀ x : Fin d → ℤ,
      ‖latticePositiveChar u x‖ ≤ bound x := fun u hu x ↦ by
    rw [Real.norm_of_nonneg (latticePositiveChar_nonneg u x)]
    let σ₀ : Fin d → Bool := fun i ↦ decide (0 ≤ x i)
    have hsum : ∑ i : Fin d, (x i : ℝ) * u i ≤ ∑ i : Fin d, (x i : ℝ) * corner σ₀ i := by
      refine Finset.sum_le_sum fun i _ ↦ ?_
      have hdist_i : |u i - t i| ≤ δ :=
        (norm_le_pi_norm (u - t) i).trans (by simpa [Metric.mem_closedBall, dist_eq_norm] using hu)
      obtain ⟨hlo, hhi⟩ := abs_le.mp hdist_i
      by_cases hxi : 0 ≤ x i
      · simp only [corner, σ₀, decide_eq_true hxi, ↓reduceIte]
        exact mul_le_mul_of_nonneg_left (by linarith) (Int.cast_nonneg hxi)
      · simp only [corner, σ₀, decide_eq_false hxi, Bool.false_eq_true, ↓reduceIte]
        exact mul_le_mul_of_nonpos_left (by linarith) (Int.cast_nonpos.mpr (le_of_not_ge hxi))
    have hexp : latticePositiveChar u x ≤ latticePositiveChar (corner σ₀) x := by
      simp only [latticePositiveChar_def]
      exact Real.exp_le_exp.mpr hsum
    exact hexp.trans (Finset.single_le_sum (fun _ _ ↦ latticePositiveChar_nonneg _ _)
      (Finset.mem_univ σ₀))
  obtain ⟨s, hs_mem, hs_lim⟩ := mem_closure_iff_seq_limit.mp ht_cl
  have hev := hs_lim.eventually (Metric.closedBall_mem_nhds t hδ)
  rw [Filter.eventually_atTop] at hev
  obtain ⟨N₀, hN₀⟩ := hev
  let s' : ℕ → Fin d → ℝ := fun n ↦ s (n + N₀)
  have hlim_pt := tendsto_latticePositiveChar_iff.mpr (hs_lim.comp (tendsto_add_atTop_nat N₀))
  have ht_bound : ∀ x : Fin d → ℤ, ‖latticePositiveChar t x‖ ≤ ‖bound x‖ := fun x ↦
    (le_of_tendsto (hlim_pt x).norm
      (Eventually.of_forall fun n ↦ hdom (s' n) (hN₀ (n + N₀) (Nat.le_add_left N₀ n)) x)).trans
      (le_abs_self _)
  have ht_integrable : Integrable (latticePositiveChar t) μ :=
    hbound_int.mono Measurable.of_discrete.aestronglyMeasurable (Eventually.of_forall ht_bound)
  have ht_integral_lim := tendsto_integral_of_dominated_convergence bound
    (fun _ ↦ Measurable.of_discrete.aestronglyMeasurable) hbound_int
    (fun n ↦ Eventually.of_forall fun x ↦ hdom (s' n) (hN₀ (n + N₀) (Nat.le_add_left N₀ n)) x)
    (Eventually.of_forall hlim_pt)
  have hconst : Tendsto (fun n ↦ ∫ x, latticePositiveChar (s' n) x ∂μ) atTop (𝓝 (1 : ℝ)) := by
    have hfun : (fun n ↦ ∫ x, latticePositiveChar (s' n) x ∂μ) = fun _ ↦ 1 := by
      ext n; exact ((mem_latticeExpHarmonicSet_iff μ (s (n + N₀))).mp (hs_mem (n + N₀))).2
    rw [hfun]; exact tendsto_const_nhds
  exact (mem_latticeExpHarmonicSet_iff μ t).mpr
    ⟨ht_integrable, tendsto_nhds_unique ht_integral_lim hconst⟩

/-- The non-closed residual set `closure E_μ^1 \ E_μ^1` is contained in the topological boundary
`frontier E_μ`. -/
theorem closure_latticeExpHarmonicSet_sdiff_subset_frontier {d : ℕ} (μ : Measure (Fin d → ℤ)) :
    closure (latticeExpHarmonicSet μ) \ latticeExpHarmonicSet μ ⊆
      frontier (latticeExpMomentSet μ) :=
  fun _ ⟨ht_cl, ht_nmem⟩ ↦
    ⟨closure_mono (latticeExpHarmonicSet_subset_latticeExpMomentSet μ) ht_cl,
      fun ht_int ↦ ht_nmem (closure_latticeExpHarmonicSet_inter_interior_subset μ ⟨ht_cl, ht_int⟩)⟩

/-- The topological frontier of any convex set in `Fin d → ℝ` has Lebesgue measure zero. -/
theorem volume_frontier_eq_zero_of_convex {d : ℕ} {C : Set (Fin d → ℝ)} (hC : Convex ℝ C) :
    MeasureTheory.volume (frontier C) = 0 :=
  hC.addHaar_frontier MeasureTheory.volume

/-- For every measure `μ : Measure (Fin d → ℤ)`, the residual set `closure E_μ^1 \ E_μ^1` has
Lebesgue measure zero in `Fin d → ℝ`. -/
theorem volume_closure_latticeExpHarmonicSet_sdiff_eq_zero {d : ℕ} (μ : Measure (Fin d → ℤ)) :
    MeasureTheory.volume (closure (latticeExpHarmonicSet μ) \ latticeExpHarmonicSet μ) = 0 :=
  measure_mono_null (closure_latticeExpHarmonicSet_sdiff_subset_frontier μ)
    (volume_frontier_eq_zero_of_convex (convex_latticeExpMomentSet μ))

end NullResidual

end ProbabilityTheory
