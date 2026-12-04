module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Support
public import Mathlib.Topology.ContinuousMap.Bounded.Normed
public import Mathlib.Topology.Instances.ZMod

import Mathlib.Dynamics.Ergodic.EmpiricalMeasure
import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
import Mathlib.MeasureTheory.Measure.Prokhorov

/-!
# Invariant Measures for Commuting Maps, Minimal Full Support, and $\Delta$-Set Recurrence

This module establishes three general results in topological and measurable ergodic theory on
canonical Mathlib carriers, together with concrete `[Nontrivial]` separation witnesses on `ZMod 2`:

1. **Jointly invariant Borel probability measures for commuting continuous maps
   (multidimensional Krylov–Bogolyubov / Markov–Kakutani)**:
   Multi-index iteration `Function.iterComm` and box empirical averages
   `MeasureTheory.multiEmpiricalMeasure` over `Fin k → Fin (N + 1)` satisfy a coordinatewise
   telescoping estimate bounded by $2 \|g\| / (N + 1)$, yielding a regular Borel probability
   measure simultaneously preserved by any finite family of commuting continuous self-maps on a
   nonempty compact Hausdorff Borel space
   (`MeasureTheory.exists_forall_measurePreserving_probabilityMeasure`) and hence by any
   continuous `(Fin k → ℤ)`-action
   (`MeasureTheory.exists_vaddInvariant_probabilityMeasure_fin_int`).
2. **Full support of invariant measures on minimal systems**:
   On a compact space with a continuous minimal additive group action `AddAction.IsMinimal G X`,
   every nonzero $G$-invariant Borel measure assigns strictly positive measure to every nonempty
   open set (`MeasureTheory.measure_pos_of_isOpen_of_isMinimal`,
   `MeasureTheory.isOpenPosMeasure_of_isMinimal`) and therefore has full topological support
   (`MeasureTheory.support_eq_univ_of_isMinimal`,
   `MeasureTheory.support_eq_univ_iff_of_isMinimal`).
3. **Poincaré recurrence along $\Delta$-sets and finite-product permanence**:
   For the difference set `Set.deltaSet` of any sequence `a : ℕ → G` with infinite range, any
   measure-preserving $G$-action on a finite measure space and measurable positive-measure set $A$
   admits indices $i < j$ with $a_j \neq a_i$ and $\mu(A \cap (a_j - a_i)^{-1} A) > 0$
   (`MeasureTheory.exists_mem_deltaSet_measure_inter_pos`,
   `MeasureTheory.exists_ne_zero_mem_deltaSet_measure_inter_pos`). Combining this with finite
   product measure preservation (`MeasureTheory.measurePreserving_pi`) yields simultaneous open-set
   recurrence along $\Delta$-sets (`MeasureTheory.exists_mem_deltaSet_forall_inter_nonempty`,
   `MeasureTheory.exists_mem_deltaSet_forall_vadd_inter_nonempty`,
   `MeasureTheory.exists_mem_deltaSet_forall_preimage_inter_nonempty`).
4. **Concrete `[Nontrivial]` positive and negative separation witnesses**:
   Authentic witnesses on `ZMod 2` verifying non-vacuity of joint invariance, minimal open
   positivity, and $\Delta$-set recurrence, as well as failure of open positivity and full support
   when minimality is dropped (`MeasureTheory.exists_commuting_invariant_measure_zmod2`,
   `MeasureTheory.exists_isMinimal_open_pos_and_deltaSet_zmod2`,
   `MeasureTheory.exists_not_isMinimal_measure_open_eq_zero_zmod2`).

## Main declarations

- `Function.iterComm`, `Function.iterComm_def`, `Function.iterComm_zero`, `Function.iterComm_succ`,
  `Function.iterComm_zero_exp`, `Function.apply_iterComm_eq_update_succ`.
- `MeasureTheory.multiEmpiricalMeasure`, `MeasureTheory.multiEmpiricalMeasure_def`,
  `MeasureTheory.multiEmpiricalMeasure_apply`,
  `MeasureTheory.instIsProbabilityMeasureMultiEmpiricalMeasure`,
  `MeasureTheory.integral_multiEmpiricalMeasure`,
  `MeasureTheory.abs_integral_comp_sub_integral_multiEmpiricalMeasure_le`,
  `MeasureTheory.tendsto_integral_comp_sub_integral_multiEmpiricalMeasure`.
- `MeasureTheory.exists_forall_measurePreserving_probabilityMeasure`,
  `MeasureTheory.exists_vaddInvariant_probabilityMeasure_fin_int`.
- `MeasureTheory.measure_pos_of_isOpen_of_isMinimal`,
  `MeasureTheory.isOpenPosMeasure_of_isMinimal`,
  `MeasureTheory.support_eq_univ_of_isMinimal`,
  `MeasureTheory.support_eq_univ_iff_of_isMinimal`.
- `Set.deltaSet`, `Set.deltaSet_def`, `Set.mem_deltaSet_iff`, `Set.sub_mem_deltaSet_of_lt`,
  `Set.deltaSet_comp_strictMono`.
- `MeasureTheory.exists_mem_deltaSet_measure_inter_pos`,
  `MeasureTheory.exists_ne_zero_mem_deltaSet_measure_inter_pos`,
  `MeasureTheory.exists_mem_deltaSet_forall_inter_nonempty`,
  `MeasureTheory.exists_mem_deltaSet_forall_vadd_inter_nonempty`,
  `MeasureTheory.exists_mem_deltaSet_forall_preimage_inter_nonempty`.
- `MeasureTheory.exists_commuting_invariant_measure_zmod2`,
  `MeasureTheory.exists_isMinimal_open_pos_and_deltaSet_zmod2`,
  `MeasureTheory.exists_not_isMinimal_measure_open_eq_zero_zmod2`,
  `Set.mem_and_notMem_deltaSet_natCast`.
-/

@[expose] public section

open Filter Function Set
open scoped BoundedContinuousFunction ENNReal Pointwise Topology

/-! ### 1. Multi-Index Iteration and Multidimensional Empirical Measures -/

namespace Function

section IterComm

variable {X : Type*}

/-- Multi-index iteration of a finite family of self-maps `S : Fin k → X → X` along exponents
`a : Fin k → ℕ`, composing `(S 0)^[a 0] ∘ ⋯ ∘ (S (k - 1))^[a (k - 1)]` recursively. -/
def iterComm : {k : ℕ} → (Fin k → X → X) → (Fin k → ℕ) → X → X
  | 0, _, _, x => x
  | _ + 1, S, a, x => (S 0)^[a 0] (iterComm (Fin.tail S) (Fin.tail a) x)

@[simp, grind =]
lemma iterComm_zero (S : Fin 0 → X → X) (a : Fin 0 → ℕ) (x : X) :
    iterComm S a x = x :=
  rfl

@[simp, grind =]
lemma iterComm_succ {k : ℕ} (S : Fin (k + 1) → X → X) (a : Fin (k + 1) → ℕ) (x : X) :
    iterComm S a x = (S 0)^[a 0] (iterComm (Fin.tail S) (Fin.tail a) x) :=
  rfl

/-- Characterization of `Function.iterComm` as a right fold over `List.finRange k`. -/
lemma iterComm_def {k : ℕ} (S : Fin k → X → X) (a : Fin k → ℕ) (x : X) :
    iterComm S a x = (List.finRange k).foldr (fun i acc ↦ (S i)^[a i] acc) x := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [iterComm_succ, ih, List.finRange_succ, List.foldr_cons, List.foldr_map]
    rfl

@[simp, grind =]
lemma iterComm_zero_exp {k : ℕ} (S : Fin k → X → X) (x : X) :
    iterComm S 0 x = x := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have htail : Fin.tail (0 : Fin (k + 1) → ℕ) = 0 := rfl
    simp [htail, ih]

/-- Applying `S j` to `iterComm S a x` for pairwise commuting maps increments coordinate `j`. -/
lemma apply_iterComm_eq_update_succ {k : ℕ} {S : Fin k → X → X}
    (hcomm : ∀ i j, Function.Commute (S i) (S j)) (j : Fin k) (a : Fin k → ℕ) (x : X) :
    S j (iterComm S a x) = iterComm S (Function.update a j (a j + 1)) x := by
  induction k with
  | zero => exact j.elim0
  | succ k ih =>
    refine j.cases ?_ (fun i ↦ ?_)
    · simp only [iterComm_succ, Function.update_self]
      have htail : Fin.tail (Function.update a 0 (a 0 + 1)) = Fin.tail a := by
        ext m
        simp [Fin.tail, Fin.succ_ne_zero]
      rw [htail, ← Function.iterate_succ_apply' (S 0) (a 0) _]
    · simp only [iterComm_succ]
      have h0 : Function.update a i.succ (a i.succ + 1) 0 = a 0 :=
        Function.update_of_ne (Fin.succ_ne_zero i).symm _ _
      have htail : Fin.tail (Function.update a i.succ (a i.succ + 1)) =
          Function.update (Fin.tail a) i (Fin.tail a i + 1) := by
        ext m
        by_cases hm : m = i
        · subst hm
          simp [Fin.tail]
        · simp [Fin.tail, hm, Fin.succ_inj.not.mpr hm]
      rw [h0, htail, ((hcomm i.succ 0).iterate_right (a 0)) _]
      exact congrArg ((S 0)^[a 0])
        (ih (S := Fin.tail S) (fun p q ↦ hcomm p.succ q.succ) i (Fin.tail a))

private lemma iterComm_update_eq_iterate {k : ℕ} {S : Fin k → X → X}
    (hcomm : ∀ i j, Function.Commute (S i) (S j)) (j : Fin k) (a : Fin k → ℕ)
    (ha : a j = 0) (n : ℕ) (x : X) :
    iterComm S (Function.update a j n) x = (S j)^[n] (iterComm S a x) := by
  induction n with
  | zero =>
    have hupd : Function.update a j 0 = a := by
      ext i
      by_cases hij : i = j
      · subst hij; simp [ha]
      · simp [hij]
    simp [hupd]
  | succ n ih =>
    rw [Function.iterate_succ_apply', ← ih, apply_iterComm_eq_update_succ hcomm j]
    simp

end IterComm

end Function

namespace MeasureTheory

section MultiEmpiricalMeasure

variable {X : Type*} [MeasurableSpace X]

/-- The `k`-dimensional empirical measure of a finite family of self-maps `S : Fin k → X → X`
starting at `x₀ : X` over the discrete cube `Fin k → Fin (N + 1)`. -/
noncomputable def multiEmpiricalMeasure {k : ℕ} (S : Fin k → X → X) (x₀ : X) (N : ℕ) :
    Measure X :=
  (((N + 1) ^ k : ℕ) : ℝ≥0∞)⁻¹ •
    ∑ a : Fin k → Fin (N + 1), Measure.dirac (Function.iterComm S (fun i ↦ (a i : ℕ)) x₀)

lemma multiEmpiricalMeasure_def {k : ℕ} (S : Fin k → X → X) (x₀ : X) (N : ℕ) :
    multiEmpiricalMeasure S x₀ N =
      (((N + 1) ^ k : ℕ) : ℝ≥0∞)⁻¹ •
        ∑ a : Fin k → Fin (N + 1), Measure.dirac (Function.iterComm S (fun i ↦ (a i : ℕ)) x₀) :=
  rfl

@[simp]
lemma multiEmpiricalMeasure_apply {k : ℕ} (S : Fin k → X → X) (x₀ : X) (N : ℕ) (s : Set X) :
    multiEmpiricalMeasure S x₀ N s =
      (((N + 1) ^ k : ℕ) : ℝ≥0∞)⁻¹ *
        ∑ a : Fin k → Fin (N + 1),
          (Measure.dirac (Function.iterComm S (fun i ↦ (a i : ℕ)) x₀)) s := by
  simp [multiEmpiricalMeasure_def]

/-- Every multidimensional empirical measure is a probability measure. -/
instance instIsProbabilityMeasureMultiEmpiricalMeasure {k : ℕ} (S : Fin k → X → X) (x₀ : X)
    (N : ℕ) : IsProbabilityMeasure (multiEmpiricalMeasure S x₀ N) where
  measure_univ := by
    rw [multiEmpiricalMeasure_apply S x₀ N Set.univ]
    have hcard : Fintype.card (Fin k → Fin (N + 1)) = (N + 1) ^ k := by simp
    have hne0 : (((N + 1) ^ k : ℕ) : ℝ≥0∞) ≠ 0 := by positivity
    have hnetop : (((N + 1) ^ k : ℕ) : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
    simp only [Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply,
      Finset.sum_const, Finset.card_univ, hcard, nsmul_eq_mul, mul_one]
    exact ENNReal.inv_mul_cancel hne0 hnetop

/-- Bochner integral against `multiEmpiricalMeasure` equals the normalized finite box sum. -/
lemma integral_multiEmpiricalMeasure [MeasurableSingletonClass X] {k : ℕ}
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (S : Fin k → X → X) (x₀ : X) (N : ℕ) (g : X → E) :
    ∫ x, g x ∂(multiEmpiricalMeasure S x₀ N) =
      (((N + 1) ^ k : ℕ) : ℝ)⁻¹ •
        ∑ a : Fin k → Fin (N + 1), g (Function.iterComm S (fun i ↦ (a i : ℕ)) x₀) := by
  rw [multiEmpiricalMeasure_def, integral_smul_measure,
    integral_finsetSum_measure (fun _ _ ↦ integrable_dirac (by simp)),
    ENNReal.toReal_inv, ENNReal.toReal_natCast]
  simp_rw [integral_dirac]

/-- Coordinatewise telescoping bound for `multiEmpiricalMeasure`: shifting by `S j` changes the
integral of any bounded continuous observable `g` by at most `2 * ‖g‖ / (N + 1)`. -/
theorem abs_integral_comp_sub_integral_multiEmpiricalMeasure_le
    [TopologicalSpace X] [MeasurableSingletonClass X] {k : ℕ} {S : Fin k → X → X}
    (hcomm : ∀ i j, Function.Commute (S i) (S j)) (x₀ : X) (N : ℕ) (j : Fin k) (g : X →ᵇ ℝ) :
    |(∫ x, (g ∘ S j) x ∂(multiEmpiricalMeasure S x₀ N)) -
        ∫ x, g x ∂(multiEmpiricalMeasure S x₀ N)| ≤
      2 * ‖g‖ / (N + 1 : ℝ) := by
  rw [integral_multiEmpiricalMeasure, integral_multiEmpiricalMeasure]
  simp only [smul_eq_mul, ← mul_sub, ← Finset.sum_sub_distrib, Function.comp_apply]
  let B := { i : Fin k // i ≠ j } → Fin (N + 1)
  let e : Fin (N + 1) × B ≃ (Fin k → Fin (N + 1)) :=
    { toFun := fun p i ↦ if h : i = j then p.1 else p.2 ⟨i, h⟩
      invFun := fun f ↦ (f j, fun i ↦ f i.1)
      left_inv := by
        rintro ⟨m, b⟩
        refine Prod.ext (by simp) ?_
        ext i
        simp [i.2]
      right_inv := fun f ↦ by
        ext i
        by_cases hij : i = j
        · subst hij; simp
        · simp [hij] }
  let base (b : B) : Fin k → ℕ := fun i ↦ if h : i = j then 0 else (b ⟨i, h⟩ : ℕ)
  have hbase_j (b : B) : base b j = 0 := by simp [base]
  have he_nat (m : Fin (N + 1)) (b : B) :
      (fun i ↦ (e (m, b) i : ℕ)) = Function.update (base b) j (m : ℕ) := by
    ext i
    by_cases hij : i = j
    · subst hij
      simp [e, base]
    · simp [e, base, hij]
  have hsum_eq :
      (∑ a : Fin k → Fin (N + 1),
          (g (S j (Function.iterComm S (fun i ↦ (a i : ℕ)) x₀)) -
            g (Function.iterComm S (fun i ↦ (a i : ℕ)) x₀))) =
        ∑ b : B,
          (g ((S j)^[N + 1] (Function.iterComm S (base b) x₀)) -
            g (Function.iterComm S (base b) x₀)) := by
    rw [← e.sum_comp, Fintype.sum_prod_type_right]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    have hterm (m : Fin (N + 1)) :
        g (S j (Function.iterComm S (fun i ↦ (e (m, b) i : ℕ)) x₀)) -
            g (Function.iterComm S (fun i ↦ (e (m, b) i : ℕ)) x₀) =
          g ((S j)^[(m : ℕ) + 1] (Function.iterComm S (base b) x₀)) -
            g ((S j)^[(m : ℕ)] (Function.iterComm S (base b) x₀)) := by
      rw [he_nat, Function.iterComm_update_eq_iterate hcomm j (base b) (hbase_j b),
        Function.iterate_succ_apply']
    simp_rw [hterm]
    rw [Fin.sum_univ_eq_sum_range
      (fun n ↦ g ((S j)^[n + 1] (Function.iterComm S (base b) x₀)) -
        g ((S j)^[n] (Function.iterComm S (base b) x₀))) (N + 1),
      Finset.sum_range_sub (fun n ↦ g ((S j)^[n] (Function.iterComm S (base b) x₀))) (N + 1)]
    simp
  rw [hsum_eq, abs_mul, abs_of_nonneg (by positivity)]
  have hsum_le :
      |∑ b : B,
          (g ((S j)^[N + 1] (Function.iterComm S (base b) x₀)) -
            g (Function.iterComm S (base b) x₀))| ≤
        (Fintype.card B : ℝ) * (2 * ‖g‖) := by
    have hbd : ∀ b : B,
        |g ((S j)^[N + 1] (Function.iterComm S (base b) x₀)) -
            g (Function.iterComm S (base b) x₀)| ≤ 2 * ‖g‖ := fun b ↦ by
      have h1 : |g ((S j)^[N + 1] (Function.iterComm S (base b) x₀))| ≤ ‖g‖ := by
        simpa [Real.norm_eq_abs] using
          g.norm_coe_le_norm ((S j)^[N + 1] (Function.iterComm S (base b) x₀))
      have h2 : |g (Function.iterComm S (base b) x₀)| ≤ ‖g‖ := by
        simpa [Real.norm_eq_abs] using g.norm_coe_le_norm (Function.iterComm S (base b) x₀)
      linarith [abs_sub (g ((S j)^[N + 1] (Function.iterComm S (base b) x₀)))
        (g (Function.iterComm S (base b) x₀))]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun b _ ↦ hbd b).trans_eq ?_)
    simp
  have hcard_eq : ((N + 1) ^ k : ℕ) = (N + 1) * Fintype.card B := by
    have hc := Fintype.card_congr e.symm
    simpa [Fintype.card_prod] using hc
  have hB_ne : (Fintype.card B : ℝ) ≠ 0 := by
    have : Nonempty B := ⟨fun _ ↦ 0⟩
    exact Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hN_pos : (0 : ℝ) < (N + 1 : ℝ) := by positivity
  calc
    (((N + 1) ^ k : ℕ) : ℝ)⁻¹ *
        |∑ b : B,
            (g ((S j)^[N + 1] (Function.iterComm S (base b) x₀)) -
              g (Function.iterComm S (base b) x₀))|
      ≤ (((N + 1) ^ k : ℕ) : ℝ)⁻¹ * ((Fintype.card B : ℝ) * (2 * ‖g‖)) := by
          gcongr
    _ = (((N + 1 : ℕ) : ℝ) * (Fintype.card B : ℝ))⁻¹ * ((Fintype.card B : ℝ) * (2 * ‖g‖)) := by
          rw [hcard_eq, Nat.cast_mul]
    _ = 2 * ‖g‖ / (N + 1 : ℝ) := by
          push_cast
          field_simp [hB_ne, hN_pos.ne']

/-- Along `N → ∞`, the integral difference of `g ∘ S j` and `g` against `multiEmpiricalMeasure`
tends to `0` for every bounded continuous function `g`. -/
theorem tendsto_integral_comp_sub_integral_multiEmpiricalMeasure
    [TopologicalSpace X] [MeasurableSingletonClass X] {k : ℕ} {S : Fin k → X → X}
    (hcomm : ∀ i j, Function.Commute (S i) (S j)) (x₀ : X) (j : Fin k) (g : X →ᵇ ℝ) :
    Tendsto
      (fun N ↦ (∫ x, (g ∘ S j) x ∂(multiEmpiricalMeasure S x₀ N)) -
        ∫ x, g x ∂(multiEmpiricalMeasure S x₀ N))
      atTop (𝓝 0) := by
  refine squeeze_zero_norm
    (fun N ↦ by
      simpa [Real.norm_eq_abs] using
        abs_integral_comp_sub_integral_multiEmpiricalMeasure_le hcomm x₀ N j g) ?_
  exact tendsto_const_nhds.div_atTop
    (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)

/-- **Multidimensional Krylov–Bogolyubov / Markov–Kakutani theorem**: any finite family of
pairwise commuting continuous self-maps on a nonempty compact Hausdorff Borel space admits a
jointly invariant regular Borel probability measure. -/
theorem exists_forall_measurePreserving_probabilityMeasure
    [TopologicalSpace X] [BorelSpace X] [T2Space X] [CompactSpace X] [Nonempty X]
    {k : ℕ} {S : Fin k → X → X} (hcont : ∀ i, Continuous (S i))
    (hcomm : ∀ i j, Function.Commute (S i) (S j)) :
    ∃ μ : Measure X, IsProbabilityMeasure μ ∧ Measure.Regular μ ∧
      ∀ i : Fin k, MeasurePreserving (S i) μ μ := by
  obtain ⟨x₀⟩ := ‹Nonempty X›
  obtain ⟨μ, _, hμ⟩ := isCompact_univ.exists_mapClusterPt
    (u := fun N ↦ (multiEmpiricalMeasure S x₀ N).toProbabilityMeasure) (f := atTop) (by simp)
  obtain ⟨ν, hνreg, hνfin, hμν⟩ := (μ : Measure X).exists_regular_eq_of_compactSpace
  have hprob : IsProbabilityMeasure ν := by
    refine ⟨?_⟩
    rw [← ENNReal.toReal_eq_one_iff]
    change ν.real Set.univ = 1
    simpa using (hμν (BoundedContinuousFunction.const X 1)).symm
  refine ⟨ν, hprob, hνreg, fun j ↦ ⟨(hcont j).measurable, ?_⟩⟩
  have hmap_reg : (ν.map (S j)).Regular := by
    have := Measure.InnerRegularCompactLTTop.map_of_continuous (hcont j) (μ := ν)
    infer_instance
  apply Measure.ext_of_integral_eq_on_compactlySupported
  intro g
  rw [integral_map (hcont j).aemeasurable]
  · simp_rw [← g.toBoundedContinuousFunction_apply]
    rw [← ContinuousMap.coe_mk (S j) (hcont j)]
    simp_rw [← g.toBoundedContinuousFunction.compContinuous_apply ⟨S j, hcont j⟩, ← hμν]
    exact ProbabilityMeasure.integral_comp_eq_integral_of_mapClusterPt (hcont j) hμ
      (tendsto_integral_comp_sub_integral_multiEmpiricalMeasure hcomm x₀ j
        g.toBoundedContinuousFunction)
  · exact g.continuous.aestronglyMeasurable

/-- Every continuous `(Fin k → ℤ)`-action on a nonempty compact Hausdorff Borel space admits an
invariant regular Borel probability measure. -/
theorem exists_vaddInvariant_probabilityMeasure_fin_int
    {k : ℕ} [TopologicalSpace X] [BorelSpace X] [T2Space X] [CompactSpace X] [Nonempty X]
    [AddAction (Fin k → ℤ) X] [ContinuousConstVAdd (Fin k → ℤ) X] :
    ∃ μ : Measure X, IsProbabilityMeasure μ ∧ Measure.Regular μ ∧
      ∀ m : Fin k → ℤ, MeasurePreserving (m +ᵥ ·) μ μ := by
  classical
  let S : Fin k → X → X := fun i x ↦ (Pi.single i (1 : ℤ) : Fin k → ℤ) +ᵥ x
  have hcont : ∀ i : Fin k, Continuous (S i) := fun _ ↦ continuous_const_vadd _
  have hcomm : ∀ i j : Fin k, Function.Commute (S i) (S j) := fun i j x ↦ by
    simp only [S, vadd_vadd, add_comm]
  obtain ⟨μ, hprob, hreg, hS⟩ := exists_forall_measurePreserving_probabilityMeasure hcont hcomm
  have hzero : MeasurePreserving ((0 : Fin k → ℤ) +ᵥ ·) μ μ := by
    have hid : ((0 : Fin k → ℤ) +ᵥ · : X → X) = id := funext (zero_vadd _)
    rw [hid]
    exact MeasurePreserving.id μ
  have hadd : ∀ {a b : Fin k → ℤ},
      MeasurePreserving (a +ᵥ ·) μ μ → MeasurePreserving (b +ᵥ ·) μ μ →
        MeasurePreserving ((a + b) +ᵥ ·) μ μ := fun {a b} ha hb ↦ by
    have hcomp : (((a + b) +ᵥ ·) : X → X) = (a +ᵥ ·) ∘ (b +ᵥ ·) :=
      funext fun x ↦ add_vadd a b x
    rw [hcomp]
    exact ha.comp hb
  have hneg : ∀ {a : Fin k → ℤ},
      MeasurePreserving (a +ᵥ ·) μ μ → MeasurePreserving ((-a) +ᵥ ·) μ μ := fun {a} ha ↦ by
    let e : X ≃ᵐ X := (Homeomorph.vadd a).toMeasurableEquiv
    have he : (e : X → X) = (a +ᵥ ·) := rfl
    have hesymm : (e.symm : X → X) = ((-a) +ᵥ ·) := rfl
    rw [← he] at ha
    have hsymm := ha.symm e
    rwa [hesymm] at hsymm
  have hsingle : ∀ (i : Fin k) (n : ℤ),
      MeasurePreserving ((Pi.single i n : Fin k → ℤ) +ᵥ ·) μ μ := by
    intro i n
    induction n using Int.induction_on with
    | zero =>
      simpa [Pi.single_zero] using hzero
    | succ m ih =>
      simpa [Pi.single_add] using hadd ih (hS i)
    | pred m ih =>
      have hsub : (Pi.single i (-(m : ℤ) - 1) : Fin k → ℤ) =
          Pi.single i (-(m : ℤ)) + (-Pi.single i 1) := by
        rw [← Pi.single_neg, ← Pi.single_add, sub_eq_add_neg]
      simpa [hsub] using hadd ih (hneg (hS i))
  have hsum : ∀ (s : Finset (Fin k)) (m : Fin k → ℤ),
      MeasurePreserving ((∑ i ∈ s, (Pi.single i (m i) : Fin k → ℤ)) +ᵥ ·) μ μ := by
    intro s m
    induction s using Finset.induction_on with
    | empty =>
      simpa using hzero
    | insert i s hi ih =>
      rw [Finset.sum_insert hi]
      exact hadd (hsingle i (m i)) ih
  refine ⟨μ, hprob, hreg, fun m ↦ ?_⟩
  simpa [Finset.univ_sum_single] using hsum Finset.univ m

end MultiEmpiricalMeasure

/-! ### 2. Full Support of Invariant Measures on Minimal Systems -/

section MinimalSupport

variable {G X : Type*} [AddGroup G] [TopologicalSpace X] [CompactSpace X]
  [MeasurableSpace X] [OpensMeasurableSpace X] [AddAction G X] [ContinuousConstVAdd G X]
  [AddAction.IsMinimal G X]

/-- On a compact space carrying a minimal continuous additive group action, every nonzero
invariant Borel measure assigns strictly positive measure to every nonempty open set. -/
theorem measure_pos_of_isOpen_of_isMinimal {μ : Measure X} (hμ_ne : μ ≠ 0)
    (hinv : ∀ g : G, MeasurePreserving (g +ᵥ ·) μ μ)
    {U : Set X} (hUo : IsOpen U) (hne : U.Nonempty) :
    0 < μ U := by
  by_contra hnotpos
  have hU0 : μ U = 0 := nonpos_iff_eq_zero.mp (le_of_not_gt hnotpos)
  obtain ⟨I, hcov⟩ := isCompact_univ.exists_finite_cover_vadd G hUo hne
  have hvadd_zero : ∀ g : G, μ (g +ᵥ U) = 0 := fun g ↦ by
    have hpre : g +ᵥ U = ((-g) +ᵥ ·) ⁻¹' U := by
      ext x
      simp [mem_vadd_set_iff_neg_vadd_mem]
    rw [hpre, (hinv (-g)).measure_preimage hUo.measurableSet.nullMeasurableSet, hU0]
  have huniv : μ Set.univ ≤ ∑ g ∈ I, μ (g +ᵥ U) :=
    (measure_mono hcov).trans (measure_biUnion_finset_le I fun g ↦ g +ᵥ U)
  simp only [hvadd_zero, Finset.sum_const_zero, nonpos_iff_eq_zero,
    Measure.measure_univ_eq_zero] at huniv
  exact hμ_ne huniv

/-- Every nonzero invariant Borel measure for a minimal continuous additive group action on a
compact space is an `IsOpenPosMeasure`. -/
theorem isOpenPosMeasure_of_isMinimal {μ : Measure X} (hμ_ne : μ ≠ 0)
    (hinv : ∀ g : G, MeasurePreserving (g +ᵥ ·) μ μ) :
    μ.IsOpenPosMeasure :=
  ⟨fun _ hUo hne ↦ (measure_pos_of_isOpen_of_isMinimal hμ_ne hinv hUo hne).ne'⟩

/-- Every nonzero invariant Borel measure for a minimal continuous additive group action on a
compact space has full topological support `μ.support = Set.univ`. -/
theorem support_eq_univ_of_isMinimal {μ : Measure X} (hμ_ne : μ ≠ 0)
    (hinv : ∀ g : G, MeasurePreserving (g +ᵥ ·) μ μ) :
    μ.support = Set.univ := by
  have : μ.IsOpenPosMeasure := isOpenPosMeasure_of_isMinimal hμ_ne hinv
  exact Measure.support_eq_univ

/-- On a nonempty compact space with a minimal continuous additive group action, an invariant Borel
measure has full topological support if and only if it is nonzero. -/
theorem support_eq_univ_iff_of_isMinimal [Nonempty X] {μ : Measure X}
    (hinv : ∀ g : G, MeasurePreserving (g +ᵥ ·) μ μ) :
    μ.support = Set.univ ↔ μ ≠ 0 := by
  refine ⟨fun hsupp h0 ↦ ?_, fun hne ↦ support_eq_univ_of_isMinimal hne hinv⟩
  rw [h0, Measure.support_zero] at hsupp
  exact Set.empty_ne_univ hsupp

end MinimalSupport

end MeasureTheory

/-! ### 3. Difference Sets (`Set.deltaSet`) and Poincaré Recurrence -/

namespace Set

section DeltaSet

variable {G : Type*} [Sub G]

/-- The difference set ($\Delta$-set) `{a j - a i | i < j}` associated with a sequence `a : ℕ → G`
(specializing to `a : ℕ → ℤ` when `G = ℤ`). -/
def deltaSet (a : ℕ → G) : Set G :=
  {n : G | ∃ i j : ℕ, i < j ∧ n = a j - a i}

lemma deltaSet_def (a : ℕ → G) :
    deltaSet a = {n : G | ∃ i j : ℕ, i < j ∧ n = a j - a i} :=
  rfl

@[simp, grind =]
lemma mem_deltaSet_iff {a : ℕ → G} {n : G} :
    n ∈ deltaSet a ↔ ∃ i j : ℕ, i < j ∧ n = a j - a i :=
  Iff.rfl

/-- Every difference `a j - a i` with `i < j` belongs to `Set.deltaSet a`. -/
lemma sub_mem_deltaSet_of_lt {a : ℕ → G} {i j : ℕ} (hij : i < j) :
    a j - a i ∈ deltaSet a :=
  ⟨i, j, hij, rfl⟩

/-- Passing to a strictly increasing subsequence shrinks `Set.deltaSet`. -/
lemma deltaSet_comp_strictMono {a : ℕ → G} {φ : ℕ → ℕ} (hφ : StrictMono φ) :
    deltaSet (a ∘ φ) ⊆ deltaSet a := by
  rintro n ⟨i, j, hij, rfl⟩
  exact ⟨φ i, φ j, hφ hij, rfl⟩

/-- Non-vacuity and non-tautology witness for `Set.deltaSet` on `ℤ`: for `Nat.cast : ℕ → ℤ`,
`1` belongs to the $\Delta$-set whereas `-1` does not. -/
theorem mem_and_notMem_deltaSet_natCast :
    (1 : ℤ) ∈ deltaSet (Nat.cast : ℕ → ℤ) ∧ (-1 : ℤ) ∉ deltaSet (Nat.cast : ℕ → ℤ) := by
  refine ⟨⟨0, 1, Nat.zero_lt_one, by norm_num⟩, ?_⟩
  rintro ⟨i, j, hij, hEq⟩
  omega

end DeltaSet

end Set

namespace MeasureTheory

section DeltaSetRecurrence

private lemma exists_strictMono_injective_comp {α : Type*} {a : ℕ → α}
    (hinf : (Set.range a).Infinite) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ Function.Injective (a ∘ φ) := by
  classical
  have hstep : ∀ n : ℕ, ∃ m : ℕ, n < m ∧ ∀ j ≤ n, a m ≠ a j := fun n ↦ by
    let S : Finset α := (Finset.range (n + 1)).image a
    obtain ⟨y, ⟨m, rfl⟩, hyS⟩ := (hinf.sdiff S.finite_toSet).nonempty
    have hne : ∀ j ≤ n, a m ≠ a j := fun j hj hEq ↦
      hyS (Finset.mem_coe.mpr (Finset.mem_image.mpr
        ⟨j, Finset.mem_range.mpr (Nat.lt_succ_of_le hj), hEq.symm⟩))
    refine ⟨m, lt_of_not_ge fun hmn ↦ hne m hmn rfl, hne⟩
  let φ : ℕ → ℕ := Nat.rec 0 (fun _ prev ↦ Classical.choose (hstep prev))
  have hφ_lt : ∀ k : ℕ, φ k < φ (k + 1) := fun k ↦ (Classical.choose_spec (hstep (φ k))).1
  have hφ_mono : StrictMono φ := strictMono_nat_of_lt_succ hφ_lt
  have hφ_ne : ∀ {k₁ k₂ : ℕ}, k₁ < k₂ → a (φ k₂) ≠ a (φ k₁) := by
    intro k₁ k₂ hk
    obtain ⟨k, hk₂⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_zero_of_lt hk)
    subst hk₂
    have hk_le : k₁ ≤ k := Nat.lt_succ_iff.mp hk
    exact (Classical.choose_spec (hstep (φ k))).2 (φ k₁) (hφ_mono.monotone hk_le)
  refine ⟨φ, hφ_mono, fun k₁ k₂ heq ↦ ?_⟩
  rcases lt_trichotomy k₁ k₂ with hlt | rfl | hgt
  · exact absurd heq.symm (hφ_ne hlt)
  · rfl
  · exact absurd heq (hφ_ne hgt)

/-- **Poincaré recurrence along $\Delta$-sets**: for any measure-preserving action of an additive
group `G` (in particular `G = ℤ`) on a finite measure space, any measurable positive-measure set
`A`, and any sequence `a : ℕ → G` with infinite range, there exist `i < j` with `a j ≠ a i` and
`0 < μ (A ∩ ((a j - a i) +ᵥ ·) ⁻¹' A)`. -/
theorem exists_mem_deltaSet_measure_inter_pos {G Ω : Type*} [AddGroup G]
    [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ] [AddAction G Ω]
    (hmp : ∀ n : G, MeasurePreserving (n +ᵥ ·) μ μ)
    {A : Set Ω} (hAm : MeasurableSet A) (hApos : 0 < μ A)
    {a : ℕ → G} (hinf : (Set.range a).Infinite) :
    ∃ i j : ℕ, i < j ∧ a j ≠ a i ∧ 0 < μ (A ∩ ((a j - a i) +ᵥ ·) ⁻¹' A) := by
  obtain ⟨φ, hφ_mono, hφ_inj⟩ := exists_strictMono_injective_comp hinf
  let B : ℕ → Set Ω := fun k ↦ (a (φ k) +ᵥ ·) ⁻¹' A
  have hBm : ∀ k : ℕ, MeasurableSet (B k) := fun k ↦ (hmp (a (φ k))).measurable hAm
  have hBμ : ∀ k : ℕ, μ (B k) = μ A :=
    fun k ↦ (hmp (a (φ k))).measure_preimage hAm.nullMeasurableSet
  have hex : ∃ k₁ k₂ : ℕ, k₁ < k₂ ∧ 0 < μ (B k₁ ∩ B k₂) := by
    by_contra hno
    push Not at hno
    have hdisj : Pairwise (AEDisjoint μ on B) := by
      intro k₁ k₂ hne
      rcases hne.lt_or_gt with hlt | hgt
      · exact nonpos_iff_eq_zero.mp (hno k₁ k₂ hlt)
      · exact AEDisjoint.symm (nonpos_iff_eq_zero.mp (hno k₂ k₁ hgt))
    have hunion : μ (⋃ k : ℕ, B k) = ∑' k : ℕ, μ (B k) :=
      measure_iUnion₀ hdisj fun k ↦ (hBm k).nullMeasurableSet
    have htop : (∑' k : ℕ, μ (B k)) = ⊤ := by
      simp_rw [hBμ]
      exact ENNReal.tsum_const_eq_top_of_ne_zero hApos.ne'
    have hlt_top : μ (⋃ k : ℕ, B k) < ⊤ :=
      (measure_mono (Set.subset_univ _)).trans_lt (measure_lt_top μ Set.univ)
    rw [hunion, htop] at hlt_top
    exact lt_irrefl ⊤ hlt_top
  obtain ⟨k₁, k₂, hk, hposB⟩ := hex
  refine ⟨φ k₁, φ k₂, hφ_mono hk, fun heq ↦ hk.ne' (hφ_inj heq), ?_⟩
  have hCm : MeasurableSet (A ∩ ((a (φ k₂) - a (φ k₁)) +ᵥ ·) ⁻¹' A) :=
    hAm.inter ((hmp (a (φ k₂) - a (φ k₁))).measurable hAm)
  have hpre : (a (φ k₁) +ᵥ ·) ⁻¹' (A ∩ ((a (φ k₂) - a (φ k₁)) +ᵥ ·) ⁻¹' A) = B k₁ ∩ B k₂ := by
    ext x
    simp [B, vadd_vadd, sub_add_cancel]
  rw [← (hmp (a (φ k₁))).measure_preimage hCm.nullMeasurableSet, hpre]
  exact hposB

/-- Reformulation of `exists_mem_deltaSet_measure_inter_pos` explicitly producing a nonzero return
time `n ∈ Set.deltaSet a`. -/
theorem exists_ne_zero_mem_deltaSet_measure_inter_pos {G Ω : Type*} [AddGroup G]
    [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ] [AddAction G Ω]
    (hmp : ∀ n : G, MeasurePreserving (n +ᵥ ·) μ μ)
    {A : Set Ω} (hAm : MeasurableSet A) (hApos : 0 < μ A)
    {a : ℕ → G} (hinf : (Set.range a).Infinite) :
    ∃ n ∈ Set.deltaSet a, n ≠ 0 ∧ 0 < μ (A ∩ (n +ᵥ ·) ⁻¹' A) := by
  obtain ⟨i, j, hij, hne, hpos⟩ := exists_mem_deltaSet_measure_inter_pos hmp hAm hApos hinf
  exact ⟨a j - a i, Set.sub_mem_deltaSet_of_lt hij, sub_ne_zero.mpr hne, hpos⟩

/-- **Product-space simultaneous open-set recurrence along $\Delta$-sets** (preimage form): if `μ`
is a $G$-invariant probability measure assigning positive measure to every nonempty open set, then
for any tuple `g : Fin d → G`, nonempty open sets `U : Fin d → Set X`, and infinite-range sequence
`a : ℕ → ℤ`, there exist `i < j` with `a j ≠ a i` such that each intersection
`U l ∩ (((a j - a i) • g l) +ᵥ ·) ⁻¹' U l` is nonempty for every `l : Fin d`. -/
theorem exists_mem_deltaSet_forall_preimage_inter_nonempty
    {X G : Type*} [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ]
    (hpos : ∀ V : Set X, IsOpen V → V.Nonempty → 0 < μ V)
    [AddGroup G] [AddAction G X] (hinv : ∀ g : G, MeasurePreserving (g +ᵥ ·) μ μ)
    {d : ℕ} (g : Fin d → G) {U : Fin d → Set X}
    (hUopen : ∀ i, IsOpen (U i)) (hUne : ∀ i, (U i).Nonempty)
    {a : ℕ → ℤ} (hinf : (Set.range a).Infinite) :
    ∃ i j : ℕ, i < j ∧ a j ≠ a i ∧
      ∀ l : Fin d, (U l ∩ (((a j - a i) • g l) +ᵥ ·) ⁻¹' U l).Nonempty := by
  let ν : Measure (Fin d → X) := Measure.pi fun _ : Fin d ↦ μ
  let act : AddAction ℤ (Fin d → X) :=
    { vadd := fun n x l ↦ (n • g l) +ᵥ x l
      zero_vadd := fun x ↦ funext fun l ↦ by
        change ((0 : ℤ) • g l) +ᵥ x l = x l
        rw [zero_zsmul, zero_vadd]
      add_vadd := fun m n x ↦ funext fun l ↦ by
        change ((m + n) • g l) +ᵥ x l = (m • g l) +ᵥ ((n • g l) +ᵥ x l)
        rw [add_zsmul, add_vadd] }
  have hmp : ∀ n : ℤ, MeasurePreserving (fun x : Fin d → X ↦ act.vadd n x) ν ν := fun n ↦
    measurePreserving_pi (fun _ : Fin d ↦ μ) (fun _ : Fin d ↦ μ) fun l ↦ hinv (n • g l)
  let A : Set (Fin d → X) := Set.univ.pi U
  have hAm : MeasurableSet A := MeasurableSet.univ_pi fun l ↦ (hUopen l).measurableSet
  have hApos : 0 < ν A := by
    rw [Measure.pi_pi, pos_iff_ne_zero, Finset.prod_ne_zero_iff]
    exact fun l _ ↦ (hpos (U l) (hUopen l) (hUne l)).ne'
  obtain ⟨i, j, hij, hne, hνpos⟩ :=
    @exists_mem_deltaSet_measure_inter_pos ℤ (Fin d → X) _ _ ν inferInstance act
      hmp A hAm hApos a hinf
  obtain ⟨x, hxA, hxshift⟩ := nonempty_of_measure_ne_zero hνpos.ne'
  refine ⟨i, j, hij, hne, fun l ↦ ⟨x l, hxA l (Set.mem_univ l), hxshift l (Set.mem_univ l)⟩⟩

/-- **Product-space simultaneous open-set recurrence along $\Delta$-sets** (image form): for any
tuple `g : Fin d → G`, nonempty open sets `U : Fin d → Set X`, and infinite-range sequence
`a : ℕ → ℤ`, there exist `i < j` with `a j ≠ a i` such that
`((((a j - a i) • g l) +ᵥ ·) '' U l ∩ U l).Nonempty` for every `l : Fin d`. -/
theorem exists_mem_deltaSet_forall_inter_nonempty
    {X G : Type*} [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ]
    (hpos : ∀ V : Set X, IsOpen V → V.Nonempty → 0 < μ V)
    [AddGroup G] [AddAction G X] (hinv : ∀ g : G, MeasurePreserving (g +ᵥ ·) μ μ)
    {d : ℕ} (g : Fin d → G) {U : Fin d → Set X}
    (hUopen : ∀ i, IsOpen (U i)) (hUne : ∀ i, (U i).Nonempty)
    {a : ℕ → ℤ} (hinf : (Set.range a).Infinite) :
    ∃ i j : ℕ, i < j ∧ a j ≠ a i ∧
      ∀ l : Fin d, ((((a j - a i) • g l) +ᵥ ·) '' U l ∩ U l).Nonempty := by
  obtain ⟨i, j, hij, hne, hpre⟩ :=
    exists_mem_deltaSet_forall_preimage_inter_nonempty hpos hinv g hUopen hUne hinf
  refine ⟨i, j, hij, hne, fun l ↦ ?_⟩
  obtain ⟨x, hxU, hxvU⟩ := hpre l
  exact ⟨((a j - a i) • g l) +ᵥ x, ⟨x, hxU, rfl⟩, hxvU⟩

/-- **Product-space simultaneous open-set recurrence along $\Delta$-sets** (pointwise `vadd` form):
there exist `i < j` with `a j ≠ a i` such that `(((a j - a i) • g l +ᵥ U l) ∩ U l).Nonempty` for
every `l : Fin d`. -/
theorem exists_mem_deltaSet_forall_vadd_inter_nonempty
    {X G : Type*} [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ]
    (hpos : ∀ V : Set X, IsOpen V → V.Nonempty → 0 < μ V)
    [AddGroup G] [AddAction G X] (hinv : ∀ g : G, MeasurePreserving (g +ᵥ ·) μ μ)
    {d : ℕ} (g : Fin d → G) {U : Fin d → Set X}
    (hUopen : ∀ i, IsOpen (U i)) (hUne : ∀ i, (U i).Nonempty)
    {a : ℕ → ℤ} (hinf : (Set.range a).Infinite) :
    ∃ i j : ℕ, i < j ∧ a j ≠ a i ∧
      ∀ l : Fin d, (((a j - a i) • g l +ᵥ U l) ∩ U l).Nonempty :=
  exists_mem_deltaSet_forall_inter_nonempty hpos hinv g hUopen hUne hinf

end DeltaSetRecurrence

/-! ### 4. Concrete `[Nontrivial]` Positive and Negative Separation Witnesses on `ZMod 2` -/

section Witnesses

/-- Positive `[Nontrivial]` witness on `ZMod 2` for
`exists_forall_measurePreserving_probabilityMeasure`: the fixed-point-free involution `x ↦ x + 1`
and the identity map commute and admit a jointly invariant regular Borel probability measure (even
though no Dirac mass preserves `x ↦ x + 1`). -/
theorem exists_commuting_invariant_measure_zmod2 :
    Nontrivial (ZMod 2) ∧
      ∃ S : Fin 2 → ZMod 2 → ZMod 2,
        (∀ x : ZMod 2, S 0 x ≠ x) ∧
        (∀ i : Fin 2, Continuous (S i)) ∧
        (∀ i j : Fin 2, Function.Commute (S i) (S j)) ∧
        ∃ μ : Measure (ZMod 2), IsProbabilityMeasure μ ∧ Measure.Regular μ ∧
          ∀ i : Fin 2, MeasurePreserving (S i) μ μ := by
  let S : Fin 2 → ZMod 2 → ZMod 2 := ![fun x ↦ x + 1, id]
  have hfp : ∀ x : ZMod 2, S 0 x ≠ x := by decide
  have hcont : ∀ i : Fin 2, Continuous (S i) := fun _ ↦ continuous_of_discreteTopology
  have hcomm : ∀ i j : Fin 2, Function.Commute (S i) (S j) := by
    intro i j x
    fin_cases i <;> fin_cases j <;> simp [S]
  exact ⟨inferInstance, S, hfp, hcont, hcomm,
    exists_forall_measurePreserving_probabilityMeasure hcont hcomm⟩

/-- Positive `[Nontrivial]` witness on `ZMod 2` simultaneously activating
`measure_pos_of_isOpen_of_isMinimal`, `support_eq_univ_of_isMinimal`, and
`exists_mem_deltaSet_measure_inter_pos` on the proper singleton `{(0 : ZMod 2)}`. -/
theorem exists_isMinimal_open_pos_and_deltaSet_zmod2 :
    Nontrivial (ZMod 2) ∧
      AddAction.IsMinimal (ZMod 2) (ZMod 2) ∧
      ∃ μ : Measure (ZMod 2), IsProbabilityMeasure μ ∧
        (∀ g : ZMod 2, MeasurePreserving (g +ᵥ ·) μ μ) ∧
        (∀ U : Set (ZMod 2), IsOpen U → U.Nonempty → 0 < μ U) ∧
        μ.support = Set.univ ∧
        ∃ (A : Set (ZMod 2)) (a : ℕ → ℤ),
          MeasurableSet A ∧ A ≠ Set.univ ∧ 0 < μ A ∧ (Set.range a).Infinite ∧
          ∃ i j : ℕ, i < j ∧ a j ≠ a i ∧
            0 < μ (A ∩ (((a j - a i : ℤ) : ZMod 2) +ᵥ ·) ⁻¹' A) := by
  let S : Fin 2 → ZMod 2 → ZMod 2 := fun i x ↦ (![0, 1] i : ZMod 2) +ᵥ x
  have hcont : ∀ i : Fin 2, Continuous (S i) := fun _ ↦ continuous_of_discreteTopology
  have hcomm : ∀ i j : Fin 2, Function.Commute (S i) (S j) := by
    intro i j x
    change (![0, 1] i : ZMod 2) + ((![0, 1] j : ZMod 2) + x) =
      (![0, 1] j : ZMod 2) + ((![0, 1] i : ZMod 2) + x)
    ring
  obtain ⟨μ, hprob, _, hS⟩ := exists_forall_measurePreserving_probabilityMeasure hcont hcomm
  have hinv : ∀ g : ZMod 2, MeasurePreserving (g +ᵥ ·) μ μ := by
    intro g
    fin_cases g
    · exact hS 0
    · exact hS 1
  have hμ_ne : μ ≠ 0 := IsProbabilityMeasure.ne_zero μ
  have hopen_pos : ∀ U : Set (ZMod 2), IsOpen U → U.Nonempty → 0 < μ U :=
    fun U hUo hUne ↦ measure_pos_of_isOpen_of_isMinimal hμ_ne hinv hUo hUne
  have hsupp : μ.support = Set.univ := support_eq_univ_of_isMinimal hμ_ne hinv
  let actZ : AddAction ℤ (ZMod 2) :=
    { vadd := fun n x ↦ (n : ZMod 2) +ᵥ x
      zero_vadd := fun x ↦ by
        change ((0 : ℤ) : ZMod 2) + x = x
        simp
      add_vadd := fun m n x ↦ by
        change ((m + n : ℤ) : ZMod 2) + x = (m : ZMod 2) + ((n : ZMod 2) + x)
        push_cast
        ring }
  have hmpZ : ∀ n : ℤ, MeasurePreserving (fun x : ZMod 2 ↦ actZ.vadd n x) μ μ :=
    fun n ↦ hinv (n : ZMod 2)
  let A : Set (ZMod 2) := {(0 : ZMod 2)}
  have hAm : MeasurableSet A := trivial
  have hAne : A ≠ Set.univ := by
    intro hEq
    have h1 : (1 : ZMod 2) ∈ A := hEq ▸ Set.mem_univ (1 : ZMod 2)
    have h10 : (1 : ZMod 2) = 0 := Set.mem_singleton_iff.mp h1
    exact one_ne_zero h10
  have hApos : 0 < μ A := hopen_pos A (isOpen_discrete A) (Set.singleton_nonempty 0)
  let a : ℕ → ℤ := Nat.cast
  have hainf : (Set.range a).Infinite :=
    Set.infinite_range_of_injective Nat.cast_injective
  obtain ⟨i, j, hij, hne, hrec⟩ :=
    @exists_mem_deltaSet_measure_inter_pos ℤ (ZMod 2) _ _ μ inferInstance actZ
      hmpZ A hAm hApos a hainf
  exact ⟨inferInstance, inferInstance, μ, hprob, hinv, hopen_pos, hsupp,
    A, a, hAm, hAne, hApos, hainf, i, j, hij, hne, hrec⟩

/-- Negative `[Nontrivial]` sharpness witness on `ZMod 2`: for the trivial (identity) `ℤ`-action on
`ZMod 2`, `Measure.dirac (0 : ZMod 2)` is an invariant probability measure on a compact Hausdorff
Borel space, yet `{(1 : ZMod 2)}` is a nonempty open set of measure `0` and the topological support
is strictly smaller than `Set.univ`, showing that `AddAction.IsMinimal` cannot be omitted in
`measure_pos_of_isOpen_of_isMinimal` or `support_eq_univ_of_isMinimal`. -/
theorem exists_not_isMinimal_measure_open_eq_zero_zmod2 :
    Nontrivial (ZMod 2) ∧
      ∃ (act : AddAction ℤ (ZMod 2)),
        @ContinuousConstVAdd ℤ (ZMod 2) _ act.toVAdd ∧
        ¬ @AddAction.IsMinimal ℤ (ZMod 2) _ _ act ∧
        let μ : Measure (ZMod 2) := Measure.dirac (0 : ZMod 2)
        IsProbabilityMeasure μ ∧
        (∀ n : ℤ, MeasurePreserving (fun x : ZMod 2 ↦ @VAdd.vadd ℤ (ZMod 2) act.toVAdd n x) μ μ) ∧
        (∃ U : Set (ZMod 2), IsOpen U ∧ U.Nonempty ∧ μ U = 0) ∧
        μ.support ≠ Set.univ := by
  let act : AddAction ℤ (ZMod 2) :=
    { vadd := fun _ x ↦ x
      zero_vadd := fun _ ↦ rfl
      add_vadd := fun _ _ _ ↦ rfl }
  have hcont : @ContinuousConstVAdd ℤ (ZMod 2) _ act.toVAdd :=
    { continuous_const_vadd := fun _ ↦ continuous_id }
  have hnotmin : ¬ @AddAction.IsMinimal ℤ (ZMod 2) _ _ act := by
    intro hmin
    have hdense : Dense (@AddAction.orbit ℤ (ZMod 2) act.toVAdd 0) :=
      @AddAction.IsMinimal.dense_orbit ℤ (ZMod 2) _ _ act hmin 0
    obtain ⟨y, ⟨_, rfl⟩, hyU⟩ := hdense.exists_mem_open (U := {(1 : ZMod 2)})
      (isOpen_discrete _) (Set.singleton_nonempty 1)
    have h01 : (0 : ZMod 2) = 1 := Set.mem_singleton_iff.mp hyU
    exact zero_ne_one h01
  let μ : Measure (ZMod 2) := Measure.dirac (0 : ZMod 2)
  have hmp : ∀ n : ℤ,
      MeasurePreserving (fun x : ZMod 2 ↦ @VAdd.vadd ℤ (ZMod 2) act.toVAdd n x) μ μ :=
    fun _ ↦ MeasurePreserving.id μ
  have hU0 : μ {(1 : ZMod 2)} = 0 := by
    have h01 : (0 : ZMod 2) ∉ ({(1 : ZMod 2)} : Set (ZMod 2)) := by decide
    simp [μ, h01]
  have hsupp_ne : μ.support ≠ Set.univ := by
    intro hEq
    have h1 : (1 : ZMod 2) ∈ μ.support := hEq ▸ Set.mem_univ (1 : ZMod 2)
    have hpos : 0 < μ {(1 : ZMod 2)} :=
      (Measure.mem_support_iff_forall 1).mp h1 {(1 : ZMod 2)}
        ((isOpen_discrete _).mem_nhds rfl)
    simp [hU0] at hpos
  exact ⟨inferInstance, act, hcont, hnotmin, inferInstance, hmp,
    ⟨{(1 : ZMod 2)}, isOpen_discrete _, Set.singleton_nonempty 1, hU0⟩, hsupp_ne⟩

end Witnesses

end MeasureTheory
