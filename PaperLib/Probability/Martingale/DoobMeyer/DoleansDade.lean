module

public import PaperLib.Probability.Martingale.DoobMeyer.CadlagModification
public import PaperLib.Probability.Martingale.DoobMeyer.NaturalCompensator
public import PaperLib.Probability.Martingale.DoobMeyer.RaoUniformIntegrability
public import Mathlib.Topology.EMetricSpace.BoundedVariation

import PaperLib.Probability.Martingale.DoobMeyer.L1Mazur
import PaperLib.Probability.Martingale.Semimartingale.PredictableVanishing
import PaperLib.Probability.StochasticProcess.Modification
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Constructions.Polish.StronglyMeasurable
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Probability.Process.Predictable.Basic

/-!
# Doléans-Dade Theorem and Predictable Doob–Meyer Decomposition on `[0, 1]`

Doléans-Dade theorem, BV martingale vanishing, and Doob–Meyer under standard Lean axioms.

## Main definitions

- `PaperLib.ProbabilityTheory.dyadicPoint`, `PaperLib.ProbabilityTheory.dyadicFinset`,
  `PaperLib.ProbabilityTheory.dyadicShiftedCompensator`: dyadic nodes and shifted compensators.

## Main results

- `PaperLib.ProbabilityTheory.isStronglyPredictable_dyadicShiftedCompensator`,
  `PaperLib.ProbabilityTheory.dyadicShiftedCompensator_one_eq_partitionCompensator`,
  `PaperLib.ProbabilityTheory.integral_dyadicShiftedCompensator_one`,
  `PaperLib.ProbabilityTheory.tendsto_integral_mul_dyadicShiftedCompensator_stopped`.
- `PaperLib.ProbabilityTheory.isStronglyPredictable_of_isNaturalProcess`,
  `PaperLib.ProbabilityTheory.eVariationOn_univ_eq_iSup_dyadic`,
  `PaperLib.ProbabilityTheory.ae_eq_zero_of_martingale_isStronglyPredictable_bv_Icc`.
- `PaperLib.ProbabilityTheory.isNaturalProcess_of_isStronglyPredictable`,
  `PaperLib.ProbabilityTheory.isStronglyPredictable_iff_isNaturalProcess`,
  `PaperLib.ProbabilityTheory.exists_predictable_doobMeyer`,
  `PaperLib.ProbabilityTheory.predictable_doobMeyer_unique`.

## References

- P.-A. Meyer (1963), *Decomposition of supermartingales*, doi:10.1215/ijm/1255637477.
- C. Doléans (1968), *Existence du processus croissant naturel*, doi:10.1007/bf00531754.
- K. M. Rao (1969), *On Decomposition Theorems of Meyer*, doi:10.7146/math.scand.a-10920.
- C. Dellacherie and P.-A. Meyer (1982), *Probabilities and Potential B*, North-Holland.
- D. Revuz and M. Yor (1999), *Continuous Martingales and Brownian Motion*, Springer.
- P. E. Protter (2005), *Stochastic Integration and Differential Equations*, Springer.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set TopologicalSpace
open PaperLib.MeasureTheory PaperLib.MeasureTheory.Filtration
open scoped ENNReal NNReal Topology unitInterval

namespace PaperLib.ProbabilityTheory

/-! ### Section 1: Dyadic Partitions and Shifted Discrete Compensators -/

section DyadicCompensator

/-- The `k`-th dyadic grid node `k / 2 ^ n` in `Set.Icc (0 : ℝ) 1`. -/
noncomputable def dyadicPoint (n : ℕ) (k : Fin (2 ^ n + 1)) : Set.Icc (0 : ℝ) 1 :=
  ⟨(k : ℝ) / (2 : ℝ) ^ n,
    ⟨by positivity, (div_le_one (by positivity)).mpr (by exact_mod_cast Nat.le_of_lt_succ k.2)⟩⟩

/-- Real-valued coercion of `dyadicPoint n k` is `(k : ℝ) / (2 : ℝ) ^ n`. -/
@[simp, grind =] lemma dyadicPoint_coe (n : ℕ) (k : Fin (2 ^ n + 1)) :
    (dyadicPoint n k : ℝ) = (k : ℝ) / (2 : ℝ) ^ n := by rfl

/-- The `0`-th dyadic grid point is `0`. -/
@[simp] lemma dyadicPoint_zero (n : ℕ) : dyadicPoint n 0 = 0 :=
  Subtype.ext (by simp [dyadicPoint_coe])

/-- The terminal dyadic grid point `Fin.last (2 ^ n)` is `1`. -/
@[simp] lemma dyadicPoint_last (n : ℕ) : dyadicPoint n (Fin.last (2 ^ n)) = 1 :=
  Subtype.ext (by simp [dyadicPoint_coe])

/-- The dyadic grid points `k ↦ k / 2 ^ n` are strictly increasing. -/
theorem dyadicPoint_strictMono (n : ℕ) : StrictMono (dyadicPoint n) := fun _ _ hlt ↦
  Subtype.mk_lt_mk.mpr (div_lt_div_of_pos_right (Nat.cast_lt.mpr hlt) (by positivity))

/-- The `n`-th dyadic partition `{k / 2 ^ n : 0 ≤ k ≤ 2 ^ n}` as a `Finset (Set.Icc (0 : ℝ) 1)`. -/
noncomputable def dyadicFinset (n : ℕ) : Finset (Set.Icc (0 : ℝ) 1) :=
  Finset.univ.image (dyadicPoint n)

/-- `0` belongs to every dyadic partition `PaperLib.ProbabilityTheory.dyadicFinset n`. -/
theorem zero_mem_dyadicFinset (n : ℕ) : (0 : Set.Icc (0 : ℝ) 1) ∈ dyadicFinset n :=
  Finset.mem_image.mpr ⟨0, Finset.mem_univ _, dyadicPoint_zero n⟩

/-- `1` belongs to every dyadic partition `PaperLib.ProbabilityTheory.dyadicFinset n`. -/
theorem one_mem_dyadicFinset (n : ℕ) : (1 : Set.Icc (0 : ℝ) 1) ∈ dyadicFinset n :=
  Finset.mem_image.mpr ⟨Fin.last (2 ^ n), Finset.mem_univ _, dyadicPoint_last n⟩

/-- The `n`-th dyadic partition has cardinality `2 ^ n + 1`. -/
@[simp, grind =] theorem card_dyadicFinset (n : ℕ) : (dyadicFinset n).card = 2 ^ n + 1 := by
  rw [dyadicFinset, Finset.card_image_of_injective _ (dyadicPoint_strictMono n).injective,
    Finset.card_univ, Fintype.card_fin]

/-- The order-preserving enumeration of `PaperLib.ProbabilityTheory.dyadicFinset n` is
`PaperLib.ProbabilityTheory.dyadicPoint n`. -/
theorem orderEmbOfFin_dyadicFinset (n : ℕ) (k : Fin (2 ^ n + 1)) :
    (dyadicFinset n).orderEmbOfFin (card_dyadicFinset n) k = dyadicPoint n k :=
  (congrFun (Finset.orderEmbOfFin_unique (card_dyadicFinset n)
    (fun j ↦ Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩) (dyadicPoint_strictMono n)) k).symm

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}
variable (ℱ : Filtration (Set.Icc (0 : ℝ) 1) mΩ) (P : Measure Ω) (A : Set.Icc (0 : ℝ) 1 → Ω → ℝ)

/-- The `n`-th dyadic shifted discrete compensator
`B^{(n)}_t(ω) = ∑_{k / 2^n < t} max(0, P[A_{(k+1)/2^n} - A_{k/2^n} | ℱ_{k/2^n}](ω))`. -/
noncomputable def dyadicShiftedCompensator (n : ℕ) (t : Set.Icc (0 : ℝ) 1) (ω : Ω) : ℝ :=
  ∑ k : Fin (2 ^ n), if dyadicPoint n k.castSucc < t then
    max 0 (P[A (dyadicPoint n k.succ) - A (dyadicPoint n k.castSucc) |
      ℱ (dyadicPoint n k.castSucc)] ω) else 0

/-- Pointwise evaluation formula for `dyadicShiftedCompensator`. -/
@[grind =] lemma dyadicShiftedCompensator_apply (n : ℕ) (t : Set.Icc (0 : ℝ) 1) (ω : Ω) :
    dyadicShiftedCompensator ℱ P A n t ω = ∑ k : Fin (2 ^ n),
      if dyadicPoint n k.castSucc < t then
        max 0 (P[A (dyadicPoint n k.succ) - A (dyadicPoint n k.castSucc) |
          ℱ (dyadicPoint n k.castSucc)] ω) else 0 := by rfl

/-- Every dyadic shifted discrete compensator vanishes at `t = 0`. -/
@[grind =] theorem dyadicShiftedCompensator_zero (n : ℕ) (ω : Ω) :
    dyadicShiftedCompensator ℱ P A n 0 ω = 0 :=
  Finset.sum_eq_zero fun k _ ↦ ite_eq_right_iff.mpr fun hlt ↦
    absurd hlt (not_lt_of_ge (unitInterval.nonneg' (t := dyadicPoint n k.castSucc)))

/-- Every dyadic shifted discrete compensator is pointwise nonnegative. -/
theorem dyadicShiftedCompensator_nonneg (n : ℕ) (t : Set.Icc (0 : ℝ) 1) (ω : Ω) :
    0 ≤ dyadicShiftedCompensator ℱ P A n t ω :=
  Finset.sum_nonneg fun _ _ ↦ by split_ifs; exacts [le_max_left _ _, le_rfl]

/-- Every dyadic shifted discrete compensator is pointwise nondecreasing in time. -/
theorem dyadicShiftedCompensator_mono (n : ℕ) {s t : Set.Icc (0 : ℝ) 1} (hst : s ≤ t) (ω : Ω) :
    dyadicShiftedCompensator ℱ P A n s ω ≤ dyadicShiftedCompensator ℱ P A n t ω :=
  Finset.sum_le_sum fun _ _ ↦ by
    split_ifs with h1 h2
    · exact le_rfl
    · exact absurd (h1.trans_le hst) h2
    · exact le_max_left _ _
    · exact le_rfl

/-- Every dyadic shifted discrete compensator is bounded pointwise by its terminal value at `1`. -/
theorem dyadicShiftedCompensator_le_one (n : ℕ) (t : Set.Icc (0 : ℝ) 1) (ω : Ω) :
    dyadicShiftedCompensator ℱ P A n t ω ≤ dyadicShiftedCompensator ℱ P A n 1 ω :=
  dyadicShiftedCompensator_mono ℱ P A n (unitInterval.le_one t) ω

/-- At `t = 1`, `dyadicShiftedCompensator` agrees pointwise with `partitionCompensator` on
`dyadicFinset n`. -/
theorem dyadicShiftedCompensator_one_eq_partitionCompensator (n : ℕ) (ω : Ω) :
    dyadicShiftedCompensator ℱ P A n 1 ω = partitionCompensator ℱ P A (dyadicFinset n) 1 ω := by
  have hcard : (dyadicFinset n).card - 1 = 2 ^ n := by rw [card_dyadicFinset, Nat.add_sub_cancel]
  rw [dyadicShiftedCompensator_apply, partitionCompensator_apply]
  refine Finset.sum_equiv (finCongr hcard.symm) (fun _ ↦ by simp) fun k _ ↦ ?_
  have hle1 : partitionNodeRight (dyadicFinset n) (finCongr hcard.symm k) ≤ 1 :=
    Subtype.mk_le_mk.mpr (partitionNodeRight _ _).2.2
  rw [ite_eq_left (dyadicPoint_last n ▸ dyadicPoint_strictMono n (Fin.castSucc_lt_last k)),
    ite_eq_left hle1, partitionCompensatorStep_apply]
  have hL : partitionNodeLeft (dyadicFinset n) (finCongr hcard.symm k) = dyadicPoint n k.castSucc :=
    by simp only [partitionNodeLeft_apply, ← orderEmbOfFin_dyadicFinset, Finset.orderEmbOfFin_apply,
      Fin.getElem_fin, Fin.val_castSucc, finCongr_apply, Fin.val_cast]
  have hR : partitionNodeRight (dyadicFinset n) (finCongr hcard.symm k) = dyadicPoint n k.succ := by
    simp only [partitionNodeRight_apply, ← orderEmbOfFin_dyadicFinset, Finset.orderEmbOfFin_apply,
      Fin.getElem_fin, Fin.val_succ, finCongr_apply, Fin.val_cast]
  rw [hL, hR]

/-- Every dyadic shifted discrete compensator is strongly predictable with respect to `ℱ`. -/
theorem isStronglyPredictable_dyadicShiftedCompensator (n : ℕ) :
    IsStronglyPredictable ℱ (dyadicShiftedCompensator ℱ P A n) := by
  change StronglyMeasurable[ℱ.predictable] (fun p : I × Ω ↦ ∑ k : Fin (2 ^ n),
    if dyadicPoint n k.castSucc < p.1 then max 0 (P[A (dyadicPoint n k.succ) -
      A (dyadicPoint n k.castSucc) | ℱ (dyadicPoint n k.castSucc)] p.2) else 0)
  refine Finset.stronglyMeasurable_fun_sum (M := ℝ) (m := ℱ.predictable) _ fun k _ ↦
    Measurable.stronglyMeasurable (mα := ℱ.predictable) fun B hB ↦ ?_
  let s := dyadicPoint n k.castSucc
  have h1 : MeasurableSet[ℱ.predictable] (Set.Ioi s ×ˢ
      ((fun ω ↦ max 0 (P[A (dyadicPoint n k.succ) - A s | ℱ s] ω)) ⁻¹' B)) :=
    measurableSet_predictable_Ioi_prod
      (((continuous_const.max continuous_id).comp_stronglyMeasurable
        stronglyMeasurable_condExp).measurable hB)
  by_cases h0B : (0 : ℝ) ∈ B
  · convert h1.union (measurableSet_predictable_Ioi_prod (i := s)
      (@MeasurableSet.univ _ (ℱ s))).compl using 1
    ext ⟨t, ω⟩; by_cases ht : s < t <;> simp [ht, h0B, s]
  · convert h1 using 1
    ext ⟨t, ω⟩; by_cases ht : s < t <;> simp [ht, h0B, s]

private lemma integrable_max_zero_condExp {m : MeasurableSpace Ω} {f : Ω → ℝ} :
    Integrable (fun ω ↦ max 0 (P[f | m] ω)) P := (integrable_zero Ω ℝ P).sup integrable_condExp

/-- Every dyadic shifted discrete compensator is `P`-integrable at each time `t ∈ [0, 1]`. -/
theorem integrable_dyadicShiftedCompensator (n : ℕ) (t : Set.Icc (0 : ℝ) 1) :
    Integrable (dyadicShiftedCompensator ℱ P A n t) P :=
  integrable_finsetSum _ fun k _ ↦ by
    by_cases hlt : dyadicPoint n k.castSucc < t
    · simpa only [hlt, ite_true] using integrable_max_zero_condExp (P := P)
    · simp only [hlt, ite_false]; exact integrable_zero Ω ℝ P

end DyadicCompensator

section SharedHelpers

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

private lemma integrable_of_abs_le {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsFiniteMeasure μ] {f : α → ℝ} {C : ℝ} (hf : Measurable f) (hbdd : ∀ x, |f x| ≤ C) :
    Integrable f μ :=
  Integrable.of_bound hf.aestronglyMeasurable C
    (.of_forall fun x ↦ by simpa [Real.norm_eq_abs] using hbdd x)

private lemma integrable_bdd_mul_abs {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f g : α → ℝ} {C : ℝ} (hf : Integrable f μ) (hg : AEStronglyMeasurable g μ)
    (hbdd : ∀ x, |g x| ≤ C) : Integrable (fun x ↦ g x * f x) μ :=
  hf.bdd_mul hg (.of_forall fun x ↦ by simpa [Real.norm_eq_abs] using hbdd x)

private lemma integrable_of_mono_zero {ℱ : Filtration I mΩ} {P : Measure Ω} {A : I → Ω → ℝ}
    (hA_adapt : StronglyAdapted ℱ A) (hA_mono : ∀ ω, Monotone (fun t ↦ A t ω))
    (hA_zero : ∀ ω, A 0 ω = 0) (hA_int : Integrable (A 1) P) (t : I) : Integrable (A t) P :=
  hA_int.mono' ((hA_adapt t).mono (ℱ.le t)).aestronglyMeasurable (.of_forall fun ω ↦ by
    rw [Real.norm_eq_abs, abs_of_nonneg (hA_zero ω ▸ hA_mono ω unitInterval.nonneg')]
    exact hA_mono ω (unitInterval.le_one t))

private lemma submartingale_of_mono_zero {ℱ : Filtration I mΩ} {P : Measure Ω} [IsFiniteMeasure P]
    {A : I → Ω → ℝ} (hA_adapt : StronglyAdapted ℱ A) (hA_mono : ∀ ω, Monotone (fun t ↦ A t ω))
    (hA_zero : ∀ ω, A 0 ω = 0) (hA_int : Integrable (A 1) P) : Submartingale A ℱ P :=
  have hint := integrable_of_mono_zero hA_adapt hA_mono hA_zero hA_int
  ⟨hA_adapt, fun s t hst ↦ (condExp_of_stronglyMeasurable (ℱ.le s) (hA_adapt s) (hint s)) ▸
    condExp_mono (hint s) (hint t) (.of_forall fun ω ↦ hA_mono ω hst), hint⟩

/-- For any strongly adapted nondecreasing process `A` with `A 0 = 0` and `Integrable (A 1) P`,
the terminal expectation of `PaperLib.ProbabilityTheory.dyadicShiftedCompensator` equals
`∫ ω, A 1 ω ∂P`. -/
theorem integral_dyadicShiftedCompensator_one {ℱ : Filtration (Set.Icc (0 : ℝ) 1) mΩ}
    {P : Measure Ω} [IsFiniteMeasure P] {A : Set.Icc (0 : ℝ) 1 → Ω → ℝ}
    (hA_adapt : StronglyAdapted ℱ A) (hA_mono : ∀ ω, Monotone (fun t ↦ A t ω))
    (hA_zero : ∀ ω, A 0 ω = 0) (hA_int : Integrable (A 1) P) (n : ℕ) :
    ∫ ω, dyadicShiftedCompensator ℱ P A n 1 ω ∂P = ∫ ω, A 1 ω ∂P := by
  simp_rw [dyadicShiftedCompensator_one_eq_partitionCompensator,
    integral_partitionCompensator_one (submartingale_of_mono_zero hA_adapt hA_mono hA_zero hA_int)
      (zero_mem_dyadicFinset n) (one_mem_dyadicFinset n), hA_zero, sub_zero]

end SharedHelpers

/-! ### Section 2: Stopping-Time Weak-$L^1$ Convergence for Natural Processes -/

section StoppingWeakConvergence

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

private lemma ceil_mul_two_pow_le (n : ℕ) (u : I) : ⌈(u : ℝ) * (2 : ℝ) ^ n⌉₊ ≤ 2 ^ n :=
  Nat.ceil_le.mpr (by push_cast; nlinarith [u.2.2, pow_pos (two_pos : (0 : ℝ) < 2) n])

private noncomputable def dyadicIdx (n k : ℕ) : I :=
  dyadicPoint n ⟨min k (2 ^ n), Nat.lt_succ_of_le (min_le_right _ _)⟩

private noncomputable def dyadicCeil (n : ℕ) (u : I) : I :=
  ⟨(⌈(u : ℝ) * (2 : ℝ) ^ n⌉₊ : ℝ) / (2 : ℝ) ^ n,
    ⟨by positivity, (div_le_one (by positivity)).mpr (by exact_mod_cast ceil_mul_two_pow_le n u)⟩⟩

private lemma dyadicCeil_eq_dyadicIdx (n : ℕ) (u : I) :
    dyadicCeil n u = dyadicIdx n ⌈(u : ℝ) * (2 : ℝ) ^ n⌉₊ :=
  Subtype.ext (by simp [dyadicCeil, dyadicIdx, min_eq_left (ceil_mul_two_pow_le n u)])

private lemma le_dyadicCeil (n : ℕ) (u : I) : u ≤ dyadicCeil n u :=
  Subtype.mk_le_mk.mpr ((le_div_iff₀ (by positivity)).mpr (Nat.le_ceil _))

private lemma tendsto_dyadicCeil (u : I) : Tendsto (fun n ↦ dyadicCeil n u) atTop (𝓝[≥] u) := by
  refine tendsto_nhdsWithin_iff.mpr
    ⟨tendsto_subtype_rng.mpr ?_, .of_forall fun n ↦ le_dyadicCeil n u⟩
  have hhi : Tendsto (fun n : ℕ ↦ (u : ℝ) + ((2 : ℝ) ^ n)⁻¹) atTop (𝓝 (u : ℝ)) := by
    simpa [inv_pow] using tendsto_const_nhds.add
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 2⁻¹) (by norm_num))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hhi
    (fun n ↦ le_dyadicCeil n u) fun n ↦ ?_
  change (⌈(u : ℝ) * (2 : ℝ) ^ n⌉₊ : ℝ) / (2 : ℝ) ^ n ≤ (u : ℝ) + ((2 : ℝ) ^ n)⁻¹
  rw [div_le_iff₀ (by positivity), add_mul, inv_mul_cancel₀ (by positivity)]
  exact (Nat.ceil_lt_add_one (mul_nonneg u.2.1 (by positivity))).le

private lemma comp_dyadicCeil_eq_sum (m : ℕ) (τ : Ω → I) (Y : I → Ω → ℝ) :
    (fun ω ↦ Y (dyadicCeil m (τ ω)) ω) = fun ω ↦ ∑ k : Fin (2 ^ m + 1),
      ({ω' | dyadicCeil m (τ ω') = dyadicPoint m k}).indicator (Y (dyadicPoint m k)) ω := by
  ext ω
  let k₀ : Fin (2 ^ m + 1) :=
    ⟨⌈(τ ω : ℝ) * (2 : ℝ) ^ m⌉₊, Nat.lt_succ_of_le (ceil_mul_two_pow_le m _)⟩
  have hk₀ : dyadicCeil m (τ ω) = dyadicPoint m k₀ := Subtype.ext rfl
  rw [Finset.sum_eq_single k₀]
  · simp [hk₀]
  · intro k _ hne; rw [Set.indicator_of_notMem]
    exact fun h ↦ hne ((dyadicPoint_strictMono m).injective (h.symm.trans hk₀))
  · exact fun h ↦ absurd (Finset.mem_univ k₀) h

private lemma measurableSet_dyadicCeil_eq {ℱ : Filtration I mΩ} {τ : Ω → I}
    (hτ : IsStoppingTime ℱ (fun ω ↦ (τ ω : WithTop I))) (n : ℕ) (k : Fin (2 ^ n + 1)) :
    MeasurableSet[ℱ (dyadicPoint n k)] {ω | dyadicCeil n (τ ω) = dyadicPoint n k} := by
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  have hset : {ω | dyadicCeil n (τ ω) = dyadicPoint n k} =
      if _ : k.1 = 0 then {ω | (τ ω : WithTop I) ≤ ((0 : I) : WithTop I)}
      else {ω | (τ ω : WithTop I) ≤ (dyadicPoint n k : WithTop I)} \
        {ω | (τ ω : WithTop I) ≤ (dyadicPoint n ⟨k.1 - 1, by omega⟩ : WithTop I)} := by
    ext ω
    have hval : dyadicCeil n (τ ω) = dyadicPoint n k ↔ ⌈(τ ω : ℝ) * (2 : ℝ) ^ n⌉₊ = k.1 := by
      rw [Subtype.ext_iff, dyadicPoint_coe]
      change (⌈(τ ω : ℝ) * (2 : ℝ) ^ n⌉₊ : ℝ) / (2 : ℝ) ^ n = (k.1 : ℝ) / (2 : ℝ) ^ n ↔ _
      rw [div_left_inj₀ h2pos.ne', Nat.cast_inj]
    simp only [mem_ofPred_eq, hval]; split_ifs with hk
    · simp only [hk, Nat.ceil_eq_zero, mul_nonpos_iff, mem_ofPred_eq, WithTop.coe_le_coe]
      exact ⟨fun h ↦ h.elim (fun ⟨_, _⟩ ↦ by linarith) (fun ⟨hu, _⟩ ↦ Subtype.mk_le_mk.mpr hu),
        fun hu ↦ Or.inr ⟨hu, h2pos.le⟩⟩
    · rw [Nat.ceil_eq_iff hk, Set.mem_sdiff]
      simp only [mem_ofPred_eq, WithTop.coe_le_coe, not_le]
      have hsub : ((k.1 - 1 : ℕ) : ℝ) = (k.1 : ℝ) - 1 := by
        rw [Nat.cast_sub (Nat.one_le_iff_ne_zero.mpr hk), Nat.cast_one]
      change _ ↔ (τ ω : ℝ) ≤ (dyadicPoint n k : ℝ) ∧
        (dyadicPoint n ⟨k.1 - 1, by omega⟩ : ℝ) < (τ ω : ℝ)
      simp only [dyadicPoint_coe, hsub, div_lt_iff₀ h2pos, le_div_iff₀ h2pos, and_comm]
  rw [hset]; split_ifs with hk
  · exact ℱ.mono unitInterval.nonneg' _ (hτ 0)
  · exact (hτ _).diff (ℱ.mono (dyadicPoint_strictMono n (Fin.mk_lt_mk.mpr (by omega))).le _ (hτ _))

private lemma stronglyMeasurable_comp_stoppingTime {ℱ : Filtration I mΩ} {Y : I → Ω → ℝ}
    (hY_adapt : StronglyAdapted ℱ Y) (hY_rc : ∀ ω, _root_.IsRightContinuous (fun t ↦ Y t ω))
    {τ : Ω → I} (hτ : IsStoppingTime ℱ (fun ω ↦ (τ ω : WithTop I))) :
    StronglyMeasurable[ℱ 1] (fun ω ↦ Y (τ ω) ω) :=
  stronglyMeasurable_of_tendsto (f := fun m ω ↦ Y (dyadicCeil m (τ ω)) ω) atTop (fun m ↦ by
    rw [comp_dyadicCeil_eq_sum]
    exact Finset.stronglyMeasurable_fun_sum (M := ℝ) (m := ℱ 1) _ fun k _ ↦
      ((hY_adapt _).mono (ℱ.mono (unitInterval.le_one _))).indicator
        (ℱ.mono (unitInterval.le_one _) _ (measurableSet_dyadicCeil_eq hτ m k)))
    (tendsto_pi_nhds.mpr fun ω ↦ (continuousWithinAt_Ioi_iff_Ici.mp
      (hY_rc ω (τ ω))).tendsto.comp (tendsto_dyadicCeil (τ ω)))

private lemma measurableSet_lt_stoppingTime {ℱ : Filtration I mΩ} {τ : Ω → I}
    (hτ : IsStoppingTime ℱ (fun ω ↦ (τ ω : WithTop I))) (s : I) :
    MeasurableSet[ℱ s] {ω' | s < τ ω'} :=
  (show {ω' | s < τ ω'} = {ω' | (τ ω' : WithTop I) ≤ (s : WithTop I)}ᶜ from by
    ext ω; simp [WithTop.coe_le_coe]) ▸ (hτ s).compl

private lemma integral_mul_stopped_eq_of_condExp {ℱ : Filtration I mΩ} {P : Measure Ω}
    [IsFiniteMeasure P] {A N : I → Ω → ℝ} {Z : Ω → ℝ} {C : ℝ}
    (hA_adapt : StronglyAdapted ℱ A) (hA_mono : ∀ ω, Monotone (fun t ↦ A t ω))
    (hA_rc : ∀ ω, _root_.IsRightContinuous (fun t ↦ A t ω)) (hA_zero : ∀ ω, A 0 ω = 0)
    (hA_int : Integrable (A 1) P) (hN_adapt : StronglyAdapted ℱ N)
    (hN_rc : ∀ ω, _root_.IsRightContinuous (fun t ↦ N t ω))
    (hN_ae : ∀ t, N t =ᵐ[P] P[Z | ℱ t]) (hN_bdd : ∀ t ω, |N t ω| ≤ C)
    (hZ_meas : Measurable Z) (hZ_bdd : ∀ ω, |Z ω| ≤ C)
    {τ : Ω → I} (hτ : IsStoppingTime ℱ (fun ω ↦ (τ ω : WithTop I))) :
    ∫ ω, N (τ ω) ω * A (τ ω) ω ∂P = ∫ ω, Z ω * A (τ ω) ω ∂P := by
  have hZ_int : Integrable Z P := integrable_of_abs_le hZ_meas hZ_bdd
  have hA_nn (t : I) (ω : Ω) : 0 ≤ A t ω := hA_zero ω ▸ hA_mono ω unitInterval.nonneg'
  have hA_int_all := integrable_of_mono_zero hA_adapt hA_mono hA_zero hA_int
  have hstep (m : ℕ) : ∫ ω, N (dyadicCeil m (τ ω)) ω * A (dyadicCeil m (τ ω)) ω ∂P =
      ∫ ω, Z ω * A (dyadicCeil m (τ ω)) ω ∂P := by
    rw [comp_dyadicCeil_eq_sum m τ (fun t ω ↦ N t ω * A t ω),
      comp_dyadicCeil_eq_sum m τ (fun t ω ↦ Z ω * A t ω),
      integral_finsetSum _ fun k _ ↦ (integrable_bdd_mul_abs (hA_int_all _)
        ((hN_adapt _).mono (ℱ.le _)).aestronglyMeasurable (hN_bdd _)).indicator
        (ℱ.le _ _ (measurableSet_dyadicCeil_eq hτ m k)),
      integral_finsetSum _ fun k _ ↦ (integrable_bdd_mul_abs (hA_int_all _)
        hZ_meas.aestronglyMeasurable hZ_bdd).indicator
        (ℱ.le _ _ (measurableSet_dyadicCeil_eq hτ m k))]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    let s := dyadicPoint m k; let S := {ω' | dyadicCeil m (τ ω') = s}
    have hS : MeasurableSet[ℱ s] S := measurableSet_dyadicCeil_eq hτ m k
    rw [show S.indicator (fun ω ↦ N s ω * A s ω) = fun ω ↦ N s ω * S.indicator (A s) ω from
        funext fun ω ↦ by by_cases hω : ω ∈ S <;> simp [hω],
      show S.indicator (fun ω ↦ Z ω * A s ω) = Z * S.indicator (A s) from
        funext fun ω ↦ by by_cases hω : ω ∈ S <;> simp [hω]]
    symm
    rw [← integral_condExp (ℱ.le s), integral_congr_ae (condExp_mul_of_stronglyMeasurable_right
      ((hA_adapt s).indicator hS)
      (integrable_bdd_mul_abs ((hA_int_all s).indicator (ℱ.le s _ hS)) hZ_meas.aestronglyMeasurable
        hZ_bdd) hZ_int)]
    exact integral_congr_ae ((hN_ae s).symm.mono fun _ h ↦ by dsimp only [Pi.mul_apply]; rw [h])
  have hasm (Y : I → Ω → ℝ) (hY : StronglyAdapted ℱ Y) (m : ℕ) :
      AEStronglyMeasurable (fun ω ↦ Y (dyadicCeil m (τ ω)) ω) P := by
    rw [comp_dyadicCeil_eq_sum]
    exact Finset.aestronglyMeasurable_fun_sum _ fun k _ ↦
      ((hY _).mono (ℱ.le _)).aestronglyMeasurable.indicator
        (ℱ.le _ _ (measurableSet_dyadicCeil_eq hτ m k))
  have hdom {f : ℕ → Ω → ℝ} (hf : ∀ m ω, |f m ω| ≤ C) (m : ℕ) :
      ∀ᵐ ω ∂P, ‖f m ω * A (dyadicCeil m (τ ω)) ω‖ ≤ max C 0 * A 1 ω := .of_forall fun ω ↦ by
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hA_nn _ ω)]
    exact mul_le_mul ((hf m ω).trans (le_max_left C 0)) (hA_mono ω (unitInterval.le_one _))
      (hA_nn _ ω) (le_max_right C 0)
  have hlimL := tendsto_integral_of_dominated_convergence
    (F := fun m ω ↦ N (dyadicCeil m (τ ω)) ω * A (dyadicCeil m (τ ω)) ω)
    (fun ω ↦ max C 0 * A 1 ω) (fun m ↦ (hasm N hN_adapt m).mul (hasm A hA_adapt m))
    (hA_int.const_mul (max C 0)) (hdom fun m ω ↦ hN_bdd _ ω) (.of_forall fun ω ↦
      ((continuousWithinAt_Ioi_iff_Ici.mp (hN_rc ω (τ ω))).tendsto.comp
        (tendsto_dyadicCeil (τ ω))).mul ((continuousWithinAt_Ioi_iff_Ici.mp
          (hA_rc ω (τ ω))).tendsto.comp (tendsto_dyadicCeil (τ ω))))
  have hlimR := tendsto_integral_of_dominated_convergence
    (F := fun m ω ↦ Z ω * A (dyadicCeil m (τ ω)) ω) (fun ω ↦ max C 0 * A 1 ω)
    (fun m ↦ hZ_meas.aestronglyMeasurable.mul (hasm A hA_adapt m)) (hA_int.const_mul (max C 0))
    (hdom fun _ ω ↦ hZ_bdd ω) (.of_forall fun ω ↦ tendsto_const_nhds.mul
      ((continuousWithinAt_Ioi_iff_Ici.mp (hA_rc ω (τ ω))).tendsto.comp (tendsto_dyadicCeil (τ ω))))
  exact tendsto_nhds_unique hlimL (by simpa only [hstep] using hlimR)

private lemma stieltjes_Ioc_dyadic {f : I → ℝ} (hf_mono : Monotone f)
    (hf_rc : ∀ t, ContinuousWithinAt f (Set.Ici t) t) (n : ℕ) (k : Fin (2 ^ n)) :
    (stieltjesOfUnit f hf_mono hf_rc).measure.real
      (Set.Ioc (dyadicPoint n k.castSucc : ℝ) (dyadicPoint n k.succ : ℝ)) =
      f (dyadicPoint n k.succ) - f (dyadicPoint n k.castSucc) := by
  rw [measureReal_def, StieltjesFunction.measure_Ioc,
    stieltjesOfUnit_apply_of_mem_Icc f hf_mono hf_rc (dyadicPoint n k.succ).2,
    stieltjesOfUnit_apply_of_mem_Icc f hf_mono hf_rc (dyadicPoint n k.castSucc).2,
    ENNReal.toReal_ofReal (sub_nonneg.mpr
      (hf_mono (dyadicPoint_strictMono n k.castSucc_lt_succ).le))]

private lemma dyadic_unique_cell {t : ℝ} (ht : t ∈ Set.Ioc (0 : ℝ) 1) (n : ℕ) :
    ∃ k : Fin (2 ^ n), (dyadicPoint n k.castSucc : ℝ) < t ∧ t ≤ (dyadicPoint n k.succ : ℝ) ∧
      ∀ j : Fin (2 ^ n), (dyadicPoint n j.castSucc : ℝ) < t ∧ t ≤ (dyadicPoint n j.succ : ℝ) →
        j = k := by
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  have hc_pos : 1 ≤ ⌈t * (2 : ℝ) ^ n⌉₊ := Nat.one_le_ceil_iff.mpr (mul_pos ht.1 h2pos)
  have hc_le : ⌈t * (2 : ℝ) ^ n⌉₊ ≤ 2 ^ n := Nat.ceil_le.mpr (by push_cast; nlinarith [ht.2, h2pos])
  let k : Fin (2 ^ n) := ⟨⌈t * (2 : ℝ) ^ n⌉₊ - 1, by omega⟩
  have hceil := (Nat.ceil_eq_iff (by omega : ⌈t * (2 : ℝ) ^ n⌉₊ ≠ 0)).mp rfl
  have hk_lo : (dyadicPoint n k.castSucc : ℝ) < t := by
    simp only [dyadicPoint_coe, Fin.val_castSucc, k]; exact (div_lt_iff₀ h2pos).mpr hceil.1
  have hk_hi : t ≤ (dyadicPoint n k.succ : ℝ) := by
    simp only [dyadicPoint_coe, Fin.val_succ, k]
    rw [le_div_iff₀ h2pos, show ((⌈t * (2 : ℝ) ^ n⌉₊ - 1 + 1 : ℕ) : ℝ) =
      (⌈t * (2 : ℝ) ^ n⌉₊ : ℝ) by exact_mod_cast Nat.sub_add_cancel hc_pos]
    exact hceil.2
  refine ⟨k, hk_lo, hk_hi, fun j ⟨_, _⟩ ↦ ?_⟩
  by_contra hne
  have hstep (a b : Fin (2 ^ n)) (hab : a < b) :
      (dyadicPoint n a.succ : ℝ) ≤ (dyadicPoint n b.castSucc : ℝ) :=
    div_le_div_of_nonneg_right (Nat.cast_le.mpr (by dsimp [Fin.succ, Fin.castSucc]; omega)) h2pos.le
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · linarith [hstep j k hlt]
  · linarith [hstep k j hgt]

private lemma integral_mul_dyadicShiftedCompensator_stopped_eq {ℱ : Filtration I mΩ}
    {P : Measure Ω} [IsFiniteMeasure P] {A N : I → Ω → ℝ} {Z : Ω → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hA_adapt : StronglyAdapted ℱ A) (hA_mono : ∀ ω, Monotone (fun t ↦ A t ω))
    (hA_zero : ∀ ω, A 0 ω = 0) (hA_int : Integrable (A 1) P)
    (hN_adapt : StronglyAdapted ℱ N) (hN_ae : ∀ t, N t =ᵐ[P] P[Z | ℱ t])
    (hN_bdd : ∀ t ω, |N t ω| ≤ C) (hZ_meas : Measurable Z) (hZ_bdd : ∀ ω, |Z ω| ≤ C)
    {τ : Ω → I} (hτ : IsStoppingTime ℱ (fun ω ↦ (τ ω : WithTop I))) (n : ℕ) :
    ∫ ω, Z ω * dyadicShiftedCompensator ℱ P A n (τ ω) ω ∂P =
      ∫ ω, ∑ k : Fin (2 ^ n),
        (if dyadicPoint n k.castSucc < τ ω then N (dyadicPoint n k.castSucc) ω else 0) *
          (A (dyadicPoint n k.succ) ω - A (dyadicPoint n k.castSucc) ω) ∂P := by
  have hZ_int : Integrable Z P := integrable_of_abs_le hZ_meas hZ_bdd
  have hA_int_all := integrable_of_mono_zero hA_adapt hA_mono hA_zero hA_int
  have hL : (fun ω ↦ Z ω * dyadicShiftedCompensator ℱ P A n (τ ω) ω) =
      fun ω ↦ ∑ k : Fin (2 ^ n), Z ω * ({ω' | dyadicPoint n k.castSucc < τ ω'}.indicator
        (fun ω' ↦ max 0 (P[A (dyadicPoint n k.succ) - A (dyadicPoint n k.castSucc) |
          ℱ (dyadicPoint n k.castSucc)] ω')) ω) := funext fun ω ↦ by
    rw [dyadicShiftedCompensator_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by simp only [Set.indicator_apply, mem_ofPred_eq]
  have hR : (fun ω ↦ ∑ k : Fin (2 ^ n),
      (if dyadicPoint n k.castSucc < τ ω then N (dyadicPoint n k.castSucc) ω else 0) *
        (A (dyadicPoint n k.succ) ω - A (dyadicPoint n k.castSucc) ω)) =
      fun ω ↦ ∑ k : Fin (2 ^ n), ({ω' | dyadicPoint n k.castSucc < τ ω'}.indicator
        (N (dyadicPoint n k.castSucc)) ω) *
        (A (dyadicPoint n k.succ) ω - A (dyadicPoint n k.castSucc) ω) := funext fun ω ↦
    Finset.sum_congr rfl fun _ _ ↦ by simp only [Set.indicator_apply, mem_ofPred_eq]
  have hR_int (k : Fin (2 ^ n)) : Integrable (fun ω ↦
      ({ω' | dyadicPoint n k.castSucc < τ ω'}.indicator (N (dyadicPoint n k.castSucc)) ω) *
        (A (dyadicPoint n k.succ) ω - A (dyadicPoint n k.castSucc) ω)) P :=
    integrable_bdd_mul_abs ((hA_int_all _).sub (hA_int_all _))
      (((hN_adapt _).mono (ℱ.le _)).aestronglyMeasurable.indicator
        (ℱ.le _ _ (measurableSet_lt_stoppingTime hτ _)))
      fun ω ↦ by rw [Set.indicator_apply]; split_ifs; exacts [hN_bdd _ ω, by simpa using hC]
  rw [hL, hR, integral_finsetSum _ fun k _ ↦ integrable_bdd_mul_abs
      ((integrable_max_zero_condExp (P := P)).indicator
        (ℱ.le _ _ (measurableSet_lt_stoppingTime hτ _)))
      hZ_meas.aestronglyMeasurable hZ_bdd,
    integral_finsetSum _ fun k _ ↦ hR_int k]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  let s := dyadicPoint n k.castSucc; let u := dyadicPoint n k.succ; let E := {ω' | s < τ ω'}
  have hEk : MeasurableSet[ℱ s] E := measurableSet_lt_stoppingTime hτ s
  let Δ : Ω → ℝ := fun ω ↦ max 0 (P[A u - A s | ℱ s] ω)
  have hΔ_sm : StronglyMeasurable[ℱ s] Δ :=
    (continuous_const.max continuous_id).comp_stronglyMeasurable stronglyMeasurable_condExp
  have h1 : ∫ ω, Z ω * E.indicator Δ ω ∂P = ∫ ω, N s ω * E.indicator Δ ω ∂P := by
    change ∫ ω, (Z * E.indicator Δ) ω ∂P = _
    rw [← integral_condExp (ℱ.le s), integral_congr_ae (condExp_mul_of_stronglyMeasurable_right
      (hΔ_sm.indicator hEk)
      (integrable_bdd_mul_abs ((integrable_max_zero_condExp (P := P)).indicator (ℱ.le s _ hEk))
        hZ_meas.aestronglyMeasurable hZ_bdd) hZ_int)]
    exact integral_congr_ae ((hN_ae s).symm.mono fun _ h ↦ by dsimp only [Pi.mul_apply]; rw [h])
  have hΔ_ae : Δ =ᵐ[P] P[A u - A s | ℱ s] :=
    ((condExp_zero (μ := P) (m := ℱ s) (E := ℝ)) ▸ condExp_mono (integrable_zero Ω ℝ P)
      ((hA_int_all u).sub (hA_int_all s)) (.of_forall fun ω ↦
        sub_nonneg.mpr (hA_mono ω (dyadicPoint_strictMono n k.castSucc_lt_succ).le))).mono
      fun _ hω ↦ max_eq_right hω
  rw [h1, integral_congr_ae (hΔ_ae.mono fun ω hω ↦
    show N s ω * E.indicator Δ ω = E.indicator (N s) ω * P[A u - A s | ℱ s] ω by
      by_cases hmem : ω ∈ E <;> simp [hmem, hω])]
  symm; change ∫ ω, (E.indicator (N s) * (A u - A s)) ω ∂P = _
  have hR_int' : Integrable (E.indicator (N s) * (A u - A s)) P := hR_int k
  rw [← integral_condExp (ℱ.le s), integral_congr_ae (condExp_mul_of_stronglyMeasurable_left
    ((hN_adapt s).indicator hEk) hR_int' ((hA_int_all u).sub (hA_int_all s)))]
  rfl

private lemma integral_stieltjes_indicator_Iic_leftLim {f g : I → ℝ} {C : ℝ} {τ : I}
    (hf_mono : Monotone f) (hf_cad : IsCadlag f) (hg_cad : IsCadlag g)
    (hstop_cad : IsCadlag (fun s ↦ g (min s τ))) (hg_bdd : ∀ s, |g s| ≤ C) :
    let μ := (stieltjesOfUnit f hf_mono
      (fun t ↦ continuousWithinAt_Ioi_iff_Ici.mp (hf_cad.isRightContinuous t))).measure
    ∫ t in Set.Ioc (0 : ℝ) 1, (if t ≤ (τ : ℝ) then leftLimUnit g t else 0) ∂μ =
      (∫ t in Set.Ioc (0 : ℝ) 1, leftLimUnit (fun s ↦ g (min s τ)) t ∂μ) -
        g τ * (f 1 - f τ) := by
  intro μ
  have : IsFiniteMeasure μ := isFiniteMeasure_stieltjesOfUnit _ _ _
  have hfun : ∀ t ∈ Set.Ioc (0 : ℝ) 1, leftLimUnit (fun s ↦ g (min s τ)) t =
      (if t ≤ (τ : ℝ) then leftLimUnit g t else 0) +
        (Set.Ioc (τ : ℝ) 1).indicator (fun _ ↦ g τ) t := fun t ht ↦ by
    rw [leftLimUnit_eq_leftLim hstop_cad ht,
      Martingale.leftLim_stoppedProcess_eq hg_cad τ (t := ⟨t, ht.1.le, ht.2⟩)
        (Subtype.mk_lt_mk.mpr ht.1)]
    by_cases hle : t ≤ (τ : ℝ)
    · have hle' : (⟨t, ht.1.le, ht.2⟩ : I) ≤ τ := Subtype.mk_le_mk.mpr hle
      rw [ite_eq_left hle', ite_eq_left hle, leftLimUnit_eq_leftLim hg_cad ht,
        Set.indicator_of_notMem (fun (h : t ∈ Set.Ioc (τ : ℝ) 1) ↦ not_lt_of_ge hle h.1), add_zero]
    · rw [ite_eq_right (show ¬ (⟨t, ht.1.le, ht.2⟩ : I) ≤ τ from fun h ↦ hle h),
        ite_eq_right hle, Set.indicator_of_mem (show t ∈ Set.Ioc (τ : ℝ) 1 from
          ⟨lt_of_not_ge hle, ht.2⟩), zero_add]
  have hint1 : IntegrableOn (fun t ↦ if t ≤ (τ : ℝ) then leftLimUnit g t else 0)
      (Set.Ioc (0 : ℝ) 1) μ := by
    rw [show (fun t ↦ if t ≤ (τ : ℝ) then leftLimUnit g t else 0) =
        (Set.Iic (τ : ℝ)).indicator (leftLimUnit g) from
      funext fun t ↦ by simp [Set.indicator_apply]]
    exact (Integrable.of_bound (measurable_leftLimUnit_of_isCadlag hg_cad).aestronglyMeasurable C
      (.of_forall fun t ↦ by simpa [Real.norm_eq_abs] using abs_leftLimUnit_le hg_cad hg_bdd t)
      |>.integrableOn).indicator measurableSet_Iic
  have hsec : ∫ t in Set.Ioc (0 : ℝ) 1, (Set.Ioc (τ : ℝ) 1).indicator (fun _ ↦ g τ) t ∂μ =
      g τ * (f 1 - f τ) := by
    rw [setIntegral_indicator measurableSet_Ioc, Set.inter_eq_right.mpr
        (fun x (hx : x ∈ Set.Ioc (τ : ℝ) 1) ↦
          (⟨lt_of_le_of_lt τ.2.1 hx.1, hx.2⟩ : x ∈ Set.Ioc (0 : ℝ) 1)),
      setIntegral_const, smul_eq_mul, mul_comm, measureReal_def, StieltjesFunction.measure_Ioc,
      stieltjesOfUnit_apply_of_one_le _ _ _ le_rfl, stieltjesOfUnit_apply_of_mem_Icc _ _ _ τ.2,
      ENNReal.toReal_ofReal (sub_nonneg.mpr (hf_mono (unitInterval.le_one _)))]
  rw [setIntegral_congr_fun measurableSet_Ioc hfun,
    integral_add hint1 ((integrableOn_const (hs := measure_ne_top _ _)).indicator
      measurableSet_Ioc), hsec]; ring

private lemma tendsto_integral_dyadicStep_leftLim_indicator
    {ℱ : Filtration (Set.Icc (0 : ℝ) 1) mΩ} {P : Measure Ω}
    {A N : Set.Icc (0 : ℝ) 1 → Ω → ℝ} {τ : Ω → Set.Icc (0 : ℝ) 1} {C' : ℝ}
    (hC'_nn : 0 ≤ C') (hA : IsNaturalProcess ℱ P A)
    (hN_adapt : StronglyAdapted ℱ N) (hN_cad : ∀ ω, IsCadlag (fun t ↦ N t ω))
    (hN_bdd : ∀ t ω, |N t ω| ≤ C')
    (hτ : IsStoppingTime ℱ (fun ω ↦ (τ ω : WithTop (Set.Icc (0 : ℝ) 1)))) :
    Tendsto (fun n ↦ ∫ ω, ∑ k : Fin (2 ^ n),
        (if dyadicPoint n k.castSucc < τ ω then N (dyadicPoint n k.castSucc) ω else 0) *
          (A (dyadicPoint n k.succ) ω - A (dyadicPoint n k.castSucc) ω) ∂P) atTop
      (𝓝 (∫ ω, (∫ t in Set.Ioc (0 : ℝ) 1,
        (if t ≤ (τ ω : ℝ) then leftLimUnit (fun s ↦ N s ω) t else 0)
          ∂(stieltjesOfUnit (fun s ↦ A s ω) (hA.mono ω)
            (fun t ↦ continuousWithinAt_Ioi_iff_Ici.mp
              ((hA.isCadlag ω).isRightContinuous t))).measure) ∂P)) := by
  let μA : Ω → Measure ℝ := fun ω ↦ (stieltjesOfUnit (fun s ↦ A s ω) (hA.mono ω)
    (fun t ↦ continuousWithinAt_Ioi_iff_Ici.mp ((hA.isCadlag ω).isRightContinuous t))).measure
  have hμA_fin (ω : Ω) : IsFiniteMeasure (μA ω) := isFiniteMeasure_stieltjesOfUnit _ _ _
  let g : ℕ → ℝ → Ω → ℝ := fun n t ω ↦ ∑ k : Fin (2 ^ n),
    (Set.Ioc (dyadicPoint n k.castSucc : ℝ) (dyadicPoint n k.succ : ℝ)).indicator
      (fun _ ↦ if dyadicPoint n k.castSucc < τ ω then N (dyadicPoint n k.castSucc) ω else 0) t
  have hg_intOn (n : ℕ) (ω : Ω) : IntegrableOn (fun t ↦ g n t ω) (Set.Ioc (0 : ℝ) 1) (μA ω) :=
    integrable_finsetSum _ fun _ _ ↦
      (integrableOn_const (hs := measure_ne_top _ _)).indicator measurableSet_Ioc
  have hRS (n : ℕ) (ω : Ω) : ∫ t in Set.Ioc (0 : ℝ) 1, g n t ω ∂(μA ω) =
      ∑ k : Fin (2 ^ n),
        (if dyadicPoint n k.castSucc < τ ω then N (dyadicPoint n k.castSucc) ω else 0) *
          (A (dyadicPoint n k.succ) ω - A (dyadicPoint n k.castSucc) ω) := by
    rw [integral_finsetSum _ fun _ _ ↦
      (integrableOn_const (hs := measure_ne_top _ _)).indicator measurableSet_Ioc]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hsub : Set.Ioc (dyadicPoint n k.castSucc : ℝ) (dyadicPoint n k.succ : ℝ) ⊆
        Set.Ioc (0 : ℝ) 1 := fun x hx ↦
      ⟨lt_of_le_of_lt (dyadicPoint n k.castSucc).2.1 hx.1, hx.2.trans (dyadicPoint n k.succ).2.2⟩
    rw [setIntegral_indicator measurableSet_Ioc, Set.inter_eq_right.mpr hsub,
      setIntegral_const, smul_eq_mul, mul_comm, stieltjes_Ioc_dyadic]
  have hg_cell (n : ℕ) {t : ℝ} {k : Fin (2 ^ n)} (hlo : (dyadicPoint n k.castSucc : ℝ) < t)
      (hhi : t ≤ (dyadicPoint n k.succ : ℝ))
      (huniq : ∀ j, (dyadicPoint n j.castSucc : ℝ) < t ∧ t ≤ (dyadicPoint n j.succ : ℝ) → j = k)
      (ω : Ω) :
      g n t ω = if dyadicPoint n k.castSucc < τ ω then N (dyadicPoint n k.castSucc) ω else 0 := by
    dsimp only [g]; rw [Finset.sum_eq_single k]
    · exact Set.indicator_of_mem (show t ∈ Set.Ioc _ _ from ⟨hlo, hhi⟩) _
    · intro j _ hne; exact Set.indicator_of_notMem (fun hj ↦ hne (huniq j hj)) _
    · exact fun h ↦ absurd (Finset.mem_univ k) h
  have hg_bdd (n : ℕ) (t : ℝ) (ht : t ∈ Set.Ioc (0 : ℝ) 1) (ω : Ω) : |g n t ω| ≤ C' := by
    obtain ⟨k₀, hlo, hhi, huniq⟩ := dyadic_unique_cell ht n
    rw [hg_cell n hlo hhi huniq ω]; split_ifs; exacts [hN_bdd _ ω, by simpa using hC'_nn]
  have hg_lim (ω : Ω) (t : ℝ) (ht : t ∈ Set.Ioc (0 : ℝ) 1) : Tendsto (fun n ↦ g n t ω) atTop
      (𝓝 (if t ≤ (τ ω : ℝ) then leftLimUnit (fun s ↦ N s ω) t else 0)) := by
    choose k hk_lo hk_hi hk_uniq using fun n ↦ dyadic_unique_cell ht n
    have hk_tend : Tendsto (fun n ↦ (dyadicPoint n (k n).castSucc : ℝ)) atTop (𝓝[<] t) := by
      have hlo_t : Tendsto (fun n : ℕ ↦ t - ((2 : ℝ) ^ n)⁻¹) atTop (𝓝 t) := by
        simpa [inv_pow] using (tendsto_const_nhds (x := t)).sub
          (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 2⁻¹) (by norm_num))
      refine tendsto_nhdsWithin_iff.mpr ⟨tendsto_of_tendsto_of_tendsto_of_le_of_le hlo_t
        tendsto_const_nhds (fun n ↦ ?_) (fun n ↦ (hk_lo n).le), .of_forall hk_lo⟩
      have hdiff : (dyadicPoint n (k n).succ : ℝ) - (dyadicPoint n (k n).castSucc : ℝ) =
          ((2 : ℝ) ^ n)⁻¹ := by
        simp only [dyadicPoint_coe, Fin.val_succ, Fin.val_castSucc, Nat.cast_add, Nat.cast_one,
          add_div, add_sub_cancel_left, one_div]
      linarith [hk_hi n]
    simp_rw [fun n ↦ hg_cell n (hk_lo n) (hk_hi n) (hk_uniq n) ω]
    by_cases htτ : t ≤ (τ ω : ℝ)
    · rw [ite_eq_left htτ]
      have hlt (n : ℕ) : dyadicPoint n (k n).castSucc < τ ω :=
        Subtype.coe_lt_coe.mp ((hk_lo n).trans_le htτ)
      simp_rw [hlt, ite_true]
      exact ((tendsto_leftLimUnit_of_isCadlag (hN_cad ω) t).comp hk_tend).congr fun n ↦ by
        dsimp only [Function.comp_def]; congr 1; exact Subtype.ext (by
          change min 1 (max 0 (dyadicPoint n (k n).castSucc : ℝ)) = _
          rw [max_eq_right (dyadicPoint n (k n).castSucc).2.1,
            min_eq_right (dyadicPoint n (k n).castSucc).2.2])
    · rw [ite_eq_right htτ]
      exact tendsto_const_nhds.congr' ((hk_tend.mono_right nhdsWithin_le_nhds).eventually
        (Ioi_mem_nhds (lt_of_not_ge htτ)) |>.mono fun n hn ↦
          (ite_eq_right (not_lt_of_ge (Subtype.coe_le_coe.mp (le_of_lt hn)))).symm)
  simp_rw [← hRS]
  refine tendsto_integral_of_dominated_convergence (fun ω ↦ C' * A 1 ω) (fun n ↦ by
      simp_rw [hRS n]
      refine Finset.aestronglyMeasurable_fun_sum _ fun k _ ↦ ?_
      have hNind : AEStronglyMeasurable
          (fun ω ↦ if dyadicPoint n k.castSucc < τ ω then N (dyadicPoint n k.castSucc) ω else 0)
          P := by
        rw [show (fun ω ↦ if dyadicPoint n k.castSucc < τ ω then N (dyadicPoint n k.castSucc) ω
            else 0) = {ω' | dyadicPoint n k.castSucc < τ ω'}.indicator
              (N (dyadicPoint n k.castSucc)) from funext fun ω ↦ by simp [Set.indicator_apply]]
        exact ((hN_adapt _).mono (ℱ.le _)).aestronglyMeasurable.indicator
          (ℱ.le _ _ (measurableSet_lt_stoppingTime hτ _))
      exact hNind.mul (((hA.stronglyAdapted _).mono (ℱ.le _)).aestronglyMeasurable.sub
        ((hA.stronglyAdapted _).mono (ℱ.le _)).aestronglyMeasurable))
    (hA.integrable_one.const_mul C') (fun n ↦ .of_forall fun ω ↦ by
      rw [Real.norm_eq_abs]
      calc |∫ t in Set.Ioc (0 : ℝ) 1, g n t ω ∂(μA ω)|
          ≤ ∫ t in Set.Ioc (0 : ℝ) 1, |g n t ω| ∂(μA ω) := by
            simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm
              (μ := (μA ω).restrict (Set.Ioc (0 : ℝ) 1)) (fun t ↦ g n t ω)
        _ ≤ ∫ _ in Set.Ioc (0 : ℝ) 1, C' ∂(μA ω) :=
            setIntegral_mono_on (hg_intOn n ω).abs (integrableOn_const (hs := measure_ne_top _ _))
              measurableSet_Ioc fun t ht ↦ hg_bdd n t ht ω
        _ = C' * A 1 ω := by
            have hA1_nn : 0 ≤ A 1 ω := by
              simpa [hA.zero ω] using hA.mono ω (unitInterval.nonneg' (t := 1))
            rw [setIntegral_const, smul_eq_mul, mul_comm, measureReal_def,
              stieltjesOfUnit_measure_Ioc, hA.zero ω, sub_zero, ENNReal.toReal_ofReal hA1_nn])
    (.of_forall fun ω ↦ tendsto_integral_of_dominated_convergence (fun _ ↦ C')
      (fun n ↦ (hg_intOn n ω).aestronglyMeasurable)
      (integrableOn_const (hs := measure_ne_top _ _))
      (fun n ↦ (ae_restrict_iff' measurableSet_Ioc).mpr (.of_forall fun t ht ↦ by
        simpa [Real.norm_eq_abs] using hg_bdd n t ht ω))
      ((ae_restrict_iff' measurableSet_Ioc).mpr (.of_forall fun t ht ↦ hg_lim ω t ht)))

/-- **Stopping-time weak-$L^1$ convergence for natural processes**: under the usual conditions, for
every natural process `A`, every stopping time `τ : Ω → Set.Icc (0 : ℝ) 1`, and every bounded
measurable test function `Z : Ω → ℝ`,
`∫ ω, Z ω * B^{(n)}_{τ ω} ω ∂P → ∫ ω, Z ω * A_{τ ω} ω ∂P`. -/
theorem tendsto_integral_mul_dyadicShiftedCompensator_stopped
    {ℱ : Filtration (Set.Icc (0 : ℝ) 1) mΩ} {P : Measure Ω} [IsFiniteMeasure P]
    (hℱ : SatisfiesUsualConditions ℱ P) {A : Set.Icc (0 : ℝ) 1 → Ω → ℝ}
    (hA : IsNaturalProcess ℱ P A) {τ : Ω → Set.Icc (0 : ℝ) 1}
    (hτ : IsStoppingTime ℱ (fun ω ↦ (τ ω : WithTop (Set.Icc (0 : ℝ) 1))))
    {Z : Ω → ℝ} (hZ_meas : Measurable Z) {C : ℝ} (hZ_bdd : ∀ ω, |Z ω| ≤ C) :
    Tendsto (fun n ↦ ∫ ω, Z ω * dyadicShiftedCompensator ℱ P A n (τ ω) ω ∂P) atTop
      (𝓝 (∫ ω, Z ω * A (τ ω) ω ∂P)) := by
  have hA_adapt : StronglyAdapted ℱ A := hA.stronglyAdapted
  let C' : ℝ := max C 0
  have hC'_nn : 0 ≤ C' := le_max_right C 0
  have hZ_bdd' (ω : Ω) : |Z ω| ≤ C' := (hZ_bdd ω).trans (le_max_left C 0)
  have hZ_int : Integrable Z P := integrable_of_abs_le hZ_meas hZ_bdd'
  obtain ⟨N, hN_mart, hN_cad, hN_ae, hN_bdd⟩ :=
    exists_cadlag_bounded_martingale_condExp hℱ hZ_int hC'_nn (.of_forall hZ_bdd')
  have houter_lim :
      Tendsto (fun n ↦ ∫ ω, Z ω * dyadicShiftedCompensator ℱ P A n (τ ω) ω ∂P) atTop
        (𝓝 (∫ ω, (∫ t in Set.Ioc (0 : ℝ) 1,
          (if t ≤ (τ ω : ℝ) then leftLimUnit (fun s ↦ N s ω) t else 0)
            ∂(stieltjesOfUnit (fun s ↦ A s ω) (hA.mono ω)
              (fun t ↦ continuousWithinAt_Ioi_iff_Ici.mp
                ((hA.isCadlag ω).isRightContinuous t))).measure) ∂P)) := by
    simp_rw [integral_mul_dyadicShiftedCompensator_stopped_eq hC'_nn hA_adapt hA.mono hA.zero
      hA.integrable_one hN_mart.stronglyAdapted hN_ae hN_bdd hZ_meas hZ_bdd' hτ]
    exact tendsto_integral_dyadicStep_leftLim_indicator hC'_nn hA hN_mart.stronglyAdapted
      hN_cad hN_bdd hτ
  obtain ⟨hNτ_mart, hNτ_cad, hNτ_bdd, -, -⟩ :=
    Martingale.stoppedProcess_cadlag_bounded hN_mart hN_cad hN_bdd hτ
  have hAτ_int : Integrable (fun ω ↦ A (τ ω) ω) P :=
    hA.integrable_one.mono' ((stronglyMeasurable_comp_stoppingTime hA_adapt
      (fun ω ↦ (hA.isCadlag ω).isRightContinuous) hτ).mono (ℱ.le 1)).aestronglyMeasurable
      (.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (hA.zero ω ▸ hA.mono ω unitInterval.nonneg')]
        exact hA.mono ω (unitInterval.le_one _))
  have hNA_int (f : Ω → ℝ) (hf : Integrable f P) : Integrable (fun ω ↦ N (τ ω) ω * f ω) P :=
    integrable_bdd_mul_abs hf ((stronglyMeasurable_comp_stoppingTime hN_mart.stronglyAdapted
      (fun ω ↦ (hN_cad ω).isRightContinuous) hτ).mono (ℱ.le 1)).aestronglyMeasurable
      (fun ω ↦ hN_bdd _ ω)
  have hnat_val : (∫ ω, (∫ t in Set.Ioc (0 : ℝ) 1,
      (if t ≤ (τ ω : ℝ) then leftLimUnit (fun s ↦ N s ω) t else 0)
        ∂(stieltjesOfUnit (fun s ↦ A s ω) (hA.mono ω)
          (fun t ↦ continuousWithinAt_Ioi_iff_Ici.mp
            ((hA.isCadlag ω).isRightContinuous t))).measure) ∂P) =
      ∫ ω, Z ω * A (τ ω) ω ∂P := by
    rw [show (∫ ω, (∫ t in Set.Ioc (0 : ℝ) 1,
          (if t ≤ (τ ω : ℝ) then leftLimUnit (fun s ↦ N s ω) t else 0)
            ∂(stieltjesOfUnit (fun s ↦ A s ω) (hA.mono ω)
              (fun t ↦ continuousWithinAt_Ioi_iff_Ici.mp
                ((hA.isCadlag ω).isRightContinuous t))).measure) ∂P) =
        ∫ ω, ((∫ t in Set.Ioc (0 : ℝ) 1, leftLimUnit (fun s ↦ N (min s (τ ω)) ω) t
            ∂(stieltjesOfUnit (fun s ↦ A s ω) (hA.mono ω)
              (fun t ↦ continuousWithinAt_Ioi_iff_Ici.mp
                ((hA.isCadlag ω).isRightContinuous t))).measure) -
          N (τ ω) ω * (A 1 ω - A (τ ω) ω)) ∂P from congrArg (fun f ↦ ∫ ω, f ω ∂P) (funext fun ω ↦
        integral_stieltjes_indicator_Iic_leftLim (hA.mono ω) (hA.isCadlag ω)
          (hN_cad ω) (hNτ_cad ω) (fun s ↦ hN_bdd s ω))]
    rw [integral_sub
        (integrable_stieltjes_leftLimUnit
          (fun t ↦ ((hNτ_mart.stronglyAdapted t).mono (ℱ.le t)).aestronglyMeasurable)
          hNτ_cad hNτ_bdd (fun t ↦ ((hA_adapt t).mono (ℱ.le t)).aestronglyMeasurable)
          hA.mono hA.isCadlag hA.zero hA.integrable_one)
        (hNA_int (fun ω ↦ A 1 ω - A (τ ω) ω) (hA.integrable_one.sub hAτ_int)),
      hA.integral_stieltjes_eq hNτ_mart hNτ_cad hNτ_bdd]
    have hmin1 (ω : Ω) : min (1 : I) (τ ω) = τ ω := min_eq_right (τ ω).2.2
    simp_rw [hmin1, mul_sub]
    rw [integral_sub (hNA_int _ hA.integrable_one) (hNA_int _ hAτ_int), sub_sub_cancel]
    exact integral_mul_stopped_eq_of_condExp hA_adapt hA.mono
      (fun ω ↦ (hA.isCadlag ω).isRightContinuous) hA.zero hA.integrable_one
      hN_mart.stronglyAdapted (fun ω ↦ (hN_cad ω).isRightContinuous) hN_ae hN_bdd hZ_meas
      hZ_bdd' hτ
  rwa [hnat_val] at houter_lim

end StoppingWeakConvergence

/-! ### Section 3: Natural Processes Are Strongly Predictable -/

section NaturalImpliesPredictable

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

private noncomputable def expIoiMeasure : Measure ℝ :=
  (volume.restrict (Set.Ioi (0 : ℝ))).withDensity (fun u ↦ ENNReal.ofReal (Real.exp (-u)))

private lemma isFiniteMeasure_expIoiMeasure : IsFiniteMeasure expIoiMeasure := ⟨by
  rw [expIoiMeasure, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal (integrableOn_exp_neg_Ioi 0)
      (.of_forall fun _ ↦ (Real.exp_pos _).le)]
  exact ENNReal.ofReal_lt_top⟩

private lemma volume_inter_Ioi_eq_zero_of_expIoiMeasure_eq_zero {S : Set ℝ}
    (hS : MeasurableSet S) (h0 : expIoiMeasure S = 0) : volume (S ∩ Set.Ioi (0 : ℝ)) = 0 := by
  rw [expIoiMeasure, withDensity_apply _ hS] at h0
  have h0' : ∀ᵐ u ∂((volume.restrict (Set.Ioi (0 : ℝ))).restrict S),
      ENNReal.ofReal (Real.exp (-u)) = 0 :=
    (lintegral_eq_zero_iff (f := fun u : ℝ ↦ ENNReal.ofReal (Real.exp (-u)))
      measurable_neg.exp.ennreal_ofReal).mp h0
  have hall : {u : ℝ | ¬ ENNReal.ofReal (Real.exp (-u)) = 0} = Set.univ :=
    Set.eq_univ_iff_forall.mpr fun u ↦ (ENNReal.ofReal_pos.mpr (Real.exp_pos (-u))).ne'
  rw [ae_iff, hall, Measure.restrict_apply MeasurableSet.univ, Set.univ_inter,
    Measure.restrict_apply hS] at h0'
  exact h0'

private lemma measurable_uncurry_of_rightCont {A : I → Ω → ℝ}
    (hA_meas : ∀ t, Measurable (A t)) (hA_rc : ∀ ω, _root_.IsRightContinuous (fun t ↦ A t ω)) :
    Measurable (Function.uncurry A) := by
  refine measurable_of_tendsto_metrizable (f := fun n (p : I × Ω) ↦ A (dyadicCeil n p.1) p.2)
    (fun n ↦ ?_) (tendsto_pi_nhds.mpr fun ⟨t, ω⟩ ↦
      (continuousWithinAt_Ioi_iff_Ici.mp (hA_rc ω t)).tendsto.comp (tendsto_dyadicCeil t))
  have hs : Measurable (fun q : ℕ × Ω ↦ A (dyadicIdx n q.1) q.2) :=
    measurable_from_prod_countable_right (f := fun q : ℕ × Ω ↦ A (dyadicIdx n q.1) q.2)
      fun k ↦ hA_meas (dyadicIdx n k)
  rw [show (fun p : I × Ω ↦ A (dyadicCeil n p.1) p.2) =
      (fun q : ℕ × Ω ↦ A (dyadicIdx n q.1) q.2) ∘
        (fun p : I × Ω ↦ (⌈(p.1 : ℝ) * (2 : ℝ) ^ n⌉₊, p.2)) from
    funext fun ⟨t, ω⟩ ↦ by simp only [Function.comp_apply, dyadicCeil_eq_dyadicIdx]]
  exact hs.comp (((measurable_subtype_coe.comp measurable_fst).mul_const _).nat_ceil.prodMk
    measurable_snd)

private noncomputable def hittingTime (A : I → Ω → ℝ) (hmono : ∀ ω, Monotone (fun t ↦ A t ω))
    (hcad : ∀ ω, IsCadlag (fun t ↦ A t ω)) (u : ℝ) (ω : Ω) : I :=
  if u ≤ A 1 ω then
    ⟨stieltjesLeftInv (stieltjesOfUnit (fun s ↦ A s ω) (hmono ω)
      (fun t ↦ continuousWithinAt_Ioi_iff_Ici.mp ((hcad ω).isRightContinuous t))) u,
      stieltjesLeftInv_mem_Icc _ _⟩
  else 1

private lemma hittingTime_le_iff {A : I → Ω → ℝ} (hmono : ∀ ω, Monotone (fun t ↦ A t ω))
    (hcad : ∀ ω, IsCadlag (fun t ↦ A t ω)) (u : ℝ) (ω : Ω) {t : I} (ht : t < 1) :
    hittingTime A hmono hcad u ω ≤ t ↔ u ≤ A t ω := by
  dsimp only [hittingTime]; split_ifs with hu
  · have hu1 : u ≤ stieltjesOfUnit (fun s ↦ A s ω) (hmono ω)
        (fun s ↦ continuousWithinAt_Ioi_iff_Ici.mp ((hcad ω).isRightContinuous s)) 1 := by
      rwa [stieltjesOfUnit_apply_of_one_le _ _ _ le_rfl]
    change stieltjesLeftInv _ u ≤ (t : ℝ) ↔ u ≤ A t ω
    rw [stieltjesLeftInv_le_iff _ hu1 t.2, stieltjesOfUnit_apply_of_mem_Icc _ _ _ t.2]
  · exact ⟨fun hle ↦ absurd (hle.trans_lt ht) (lt_irrefl 1),
      fun hle ↦ absurd (hle.trans (hmono ω (unitInterval.le_one t))) hu⟩

private lemma isStoppingTime_hittingTime {ℱ : Filtration I mΩ} {A : I → Ω → ℝ}
    (hA_adapt : StronglyAdapted ℱ A) (hmono : ∀ ω, Monotone (fun t ↦ A t ω))
    (hcad : ∀ ω, IsCadlag (fun t ↦ A t ω)) (u : ℝ) :
    IsStoppingTime ℱ (fun ω ↦ (hittingTime A hmono hcad u ω : WithTop I)) := fun t ↦ by
  by_cases ht1 : t = 1
  · subst ht1
    rw [show {ω | (hittingTime A hmono hcad u ω : WithTop I) ≤ ((1 : I) : WithTop I)} = Set.univ
      from Set.eq_univ_iff_forall.mpr fun _ ↦ WithTop.coe_le_coe.mpr (unitInterval.le_one _)]
    exact @MeasurableSet.univ _ (ℱ 1)
  · rw [show {ω | (hittingTime A hmono hcad u ω : WithTop I) ≤ (t : WithTop I)} = {ω | u ≤ A t ω}
      from by ext ω; simp only [mem_ofPred_eq, WithTop.coe_le_coe,
        hittingTime_le_iff hmono hcad u ω (lt_of_le_of_ne (unitInterval.le_one t) ht1)]]
    exact measurableSet_le measurable_const (hA_adapt t).measurable

private lemma measurable_hittingTime {ℱ : Filtration I mΩ} {A : I → Ω → ℝ}
    (hA_adapt : StronglyAdapted ℱ A) (hmono : ∀ ω, Monotone (fun t ↦ A t ω))
    (hcad : ∀ ω, IsCadlag (fun t ↦ A t ω)) :
    Measurable (fun p : ℝ × Ω ↦ hittingTime A hmono hcad p.1 p.2) := by
  refine Measurable.subtype_mk ?_
  change Measurable (fun p : ℝ × Ω ↦ (hittingTime A hmono hcad p.1 p.2 : ℝ))
  refine measurable_of_Iic fun a ↦ ?_
  by_cases ha0 : a < 0
  · rw [show (fun p : ℝ × Ω ↦ (hittingTime A hmono hcad p.1 p.2 : ℝ)) ⁻¹' Set.Iic a = ∅ from
      Set.eq_empty_iff_forall_notMem.mpr fun p hp ↦
        not_le_of_gt (ha0.trans_le (hittingTime A hmono hcad p.1 p.2).2.1) hp]
    exact MeasurableSet.empty
  · push Not at ha0; by_cases ha1 : a < 1
    · let t : I := ⟨a, ha0, ha1.le⟩
      rw [show (fun p : ℝ × Ω ↦ (hittingTime A hmono hcad p.1 p.2 : ℝ)) ⁻¹' Set.Iic a =
          {p : ℝ × Ω | p.1 ≤ A t p.2} from by
        ext ⟨u, ω⟩; simp only [mem_preimage, mem_Iic, mem_ofPred_eq]
        exact hittingTime_le_iff hmono hcad u ω (Subtype.mk_lt_mk.mpr ha1)]
      exact measurableSet_le measurable_fst (((hA_adapt t).mono (ℱ.le t)).measurable.comp
        measurable_snd)
    · push Not at ha1
      rw [show (fun p : ℝ × Ω ↦ (hittingTime A hmono hcad p.1 p.2 : ℝ)) ⁻¹' Set.Iic a = Set.univ
        from Set.eq_univ_iff_forall.mpr fun p ↦ (hittingTime A hmono hcad p.1 p.2).2.2.trans ha1]
      exact MeasurableSet.univ

private lemma jump_mem_of_expIoi_zero {A : I → Ω → ℝ} (hmono : ∀ ω, Monotone (fun t ↦ A t ω))
    (hcad : ∀ ω, IsCadlag (fun t ↦ A t ω)) (hzero : ∀ ω, A 0 ω = 0)
    {Conv : Set (I × Ω)} (hConv_m : MeasurableSet Conv) {ω : Ω}
    (hΨ_m : Measurable (fun p : ℝ × Ω ↦ (hittingTime A hmono hcad p.1 p.2, p.2)))
    (hSle_m : MeasurableSet {p : ℝ × Ω | p.1 ≤ A 1 p.2})
    (hjumps : expIoiMeasure {u : ℝ | (hittingTime A hmono hcad u ω, ω) ∉ Conv ∧ u ≤ A 1 ω} = 0)
    {t : I} (ht0 : t ≠ 0) (hnc : ¬ ContinuousAt (fun s ↦ A s ω) t) : (t, ω) ∈ Conv := by
  let F := stieltjesOfUnit (fun s ↦ A s ω) (hmono ω)
    (fun s ↦ continuousWithinAt_Ioi_iff_Ici.mp ((hcad ω).isRightContinuous s))
  have ht_pos : (0 : ℝ) < (t : ℝ) := lt_of_le_of_ne t.2.1 (fun h ↦ ht0 (Subtype.ext h.symm))
  have hF_nc : ¬ ContinuousAt F (t : ℝ) := fun hc ↦ hnc <|
    (show (fun s : I ↦ A s ω) = F ∘ Subtype.val from funext fun s ↦
      (stieltjesOfUnit_apply_of_mem_Icc (fun r ↦ A r ω) _ _ s.2).symm) ▸
    hc.comp continuous_subtype_val.continuousAt
  have hpos_m : 0 < F.measure {(t : ℝ)} :=
    stieltjes_measure_singleton_pos_of_not_continuousAt F hF_nc
  rw [F.measure_singleton (t : ℝ), ENNReal.ofReal_pos, sub_pos,
    stieltjesOfUnit_apply_of_mem_Icc _ _ _ t.2] at hpos_m
  let a : ℝ := Function.leftLim F (t : ℝ); let b : ℝ := A t ω
  have ha_nn : 0 ≤ a :=
    (by rw [stieltjesOfUnit_apply_of_le_zero _ _ _ le_rfl, hzero ω] : F 0 = 0) ▸
      F.mono.le_leftLim ht_pos
  have hvol0 := volume_inter_Ioi_eq_zero_of_expIoiMeasure_eq_zero
    (((hΨ_m hConv_m.compl).inter hSle_m).preimage (measurable_id.prodMk measurable_const)) hjumps
  have hex : ∃ u ∈ Set.Ioo a b, (hittingTime A hmono hcad u ω, ω) ∈ Conv := by
    by_contra hall; push Not at hall
    have hsub : Set.Ioo a b ⊆
        {u : ℝ | (hittingTime A hmono hcad u ω, ω) ∉ Conv ∧ u ≤ A 1 ω} ∩ Set.Ioi (0 : ℝ) :=
      fun u hu ↦ ⟨⟨hall u hu, hu.2.le.trans (hmono ω (unitInterval.le_one t))⟩,
        lt_of_le_of_lt ha_nn hu.1⟩
    exact absurd (measure_mono_null hsub hvol0)
      (by rw [Real.volume_Ioo]; exact (ENNReal.ofReal_pos.mpr (sub_pos.mpr hpos_m)).ne')
  obtain ⟨u, hu, hu_conv⟩ := hex
  have hu1 : u ≤ A 1 ω := hu.2.le.trans (hmono ω (unitInterval.le_one t))
  have huF1 : u ≤ F 1 := by rwa [stieltjesOfUnit_apply_of_one_le _ _ _ le_rfl]
  have hle_t : stieltjesLeftInv F u ≤ (t : ℝ) := (stieltjesLeftInv_le_iff F huF1 t.2).mpr
    (by rw [stieltjesOfUnit_apply_of_mem_Icc _ _ _ t.2]; exact hu.2.le)
  have hge_t : (t : ℝ) ≤ stieltjesLeftInv F u := by
    by_contra hlt; push Not at hlt
    have := (stieltjesLeftInv_le_iff F huF1 (stieltjesLeftInv_mem_Icc F u)).mp le_rfl
    linarith [hu.1, F.mono.le_leftLim hlt]
  rwa [show hittingTime A hmono hcad u ω = t from Subtype.ext
    (by simp only [hittingTime, ite_eq_left hu1]; exact le_antisymm hle_t hge_t)] at hu_conv

private lemma weak_tendsto_dyadicShiftedCompensator_weightedMeasure
    {ℱ : Filtration (Set.Icc (0 : ℝ) 1) mΩ} {P : Measure Ω} [IsFiniteMeasure P]
    (hℱ : SatisfiesUsualConditions ℱ P) {A : Set.Icc (0 : ℝ) 1 → Ω → ℝ}
    (hA : IsNaturalProcess ℱ P A) {μq : Measure I} [IsFiniteMeasure μq]
    (hA_meas : Measurable (Function.uncurry A))
    {H : I × Ω → ℝ} (hH_meas : Measurable H) {C : ℝ} (hH_bdd : ∀ p, |H p| ≤ C) :
    let τA : ℝ → Ω → I := hittingTime A hA.mono hA.isCadlag
    let Ψ : ℝ × Ω → I × Ω := fun p ↦ (τA p.1 p.2, p.2)
    let S_le : Set (ℝ × Ω) := {p : ℝ × Ω | p.1 ≤ A 1 p.2}
    let ν : Measure (I × Ω) := ((expIoiMeasure.prod P).restrict S_le).map Ψ + μq.prod P
    Tendsto (fun n ↦ ∫ p, H p * Function.uncurry (dyadicShiftedCompensator ℱ P A n) p ∂ν) atTop
      (𝓝 (∫ p, H p * Function.uncurry A p ∂ν)) := by
  have : IsFiniteMeasure expIoiMeasure := isFiniteMeasure_expIoiMeasure
  have hA_adapt : StronglyAdapted ℱ A := hA.stronglyAdapted
  let τA : ℝ → Ω → I := hittingTime A hA.mono hA.isCadlag
  let Ψ : ℝ × Ω → I × Ω := fun p ↦ (τA p.1 p.2, p.2)
  have hΨ_meas : Measurable Ψ := (measurable_hittingTime hA_adapt hA.mono hA.isCadlag).prodMk
    measurable_snd
  have hA1_meas : Measurable (A 1) := ((hA_adapt 1).mono (ℱ.le 1)).measurable
  let S_le : Set (ℝ × Ω) := {p : ℝ × Ω | p.1 ≤ A 1 p.2}
  have hSle_meas : MeasurableSet S_le :=
    measurableSet_le measurable_fst (hA1_meas.comp measurable_snd)
  let μA : Measure (I × Ω) := ((expIoiMeasure.prod P).restrict S_le).map Ψ
  let μD : Measure (I × Ω) := μq.prod P
  let B : ℕ → I → Ω → ℝ := fun n ↦ dyadicShiftedCompensator ℱ P A n
  have hB_meas (n : ℕ) : Measurable (Function.uncurry (B n)) :=
    (isStronglyPredictable_dyadicShiftedCompensator ℱ P A n).measurable.mono
      ℱ.predictable_le_prod le_rfl
  let C' : ℝ := max C 0
  have hC'_nn : 0 ≤ C' := le_max_right C 0
  have hH_bdd' (p : I × Ω) : |H p| ≤ C' := (hH_bdd p).trans (le_max_left C 0)
  have hmul_int : ∀ {f : I × Ω → ℝ} {μ : Measure (I × Ω)}, Integrable f μ →
      Integrable (fun p ↦ H p * f p) μ := fun hf ↦
    integrable_bdd_mul_abs hf hH_meas.aestronglyMeasurable hH_bdd'
  have hint_parts : ∀ (Y : I → Ω → ℝ), Measurable (Function.uncurry Y) →
      (∀ t ω, 0 ≤ Y t ω) → (∀ t ω, Y t ω ≤ Y 1 ω) → Integrable (Y 1) P →
      Integrable (Function.uncurry Y) μA ∧ Integrable (Function.uncurry Y) μD :=
    fun Y hY_m hY_nn hY_le hY1 ↦
      ⟨(integrable_map_measure hY_m.aestronglyMeasurable hΨ_meas.aemeasurable).mpr <|
          ((hY1.comp_snd expIoiMeasure).restrict).mono' (hY_m.comp hΨ_meas).aestronglyMeasurable
            (.of_forall fun ⟨u, ω⟩ ↦ by
              simp only [Function.comp_apply, Function.uncurry_apply_pair, Ψ, Real.norm_eq_abs,
                abs_of_nonneg (hY_nn _ ω)]
              exact hY_le _ ω),
        (hY1.comp_snd μq).mono' hY_m.aestronglyMeasurable (.of_forall fun ⟨t, ω⟩ ↦ by
          simp only [Function.uncurry_apply_pair, Real.norm_eq_abs, abs_of_nonneg (hY_nn t ω)]
          exact hY_le t ω)⟩
  have hB_int (n : ℕ) := hint_parts (B n) (hB_meas n) (dyadicShiftedCompensator_nonneg ℱ P A n)
    (dyadicShiftedCompensator_le_one ℱ P A n) (integrable_dyadicShiftedCompensator ℱ P A n 1)
  have hA_int := hint_parts A hA_meas (fun t ω ↦ hA.zero ω ▸ hA.mono ω unitInterval.nonneg')
    (fun t ω ↦ hA.mono ω (unitInterval.le_one t)) hA.integrable_one
  have hdom_B (n : ℕ) {τ : Ω → I} {Z : Ω → ℝ} (hZ_m : Measurable Z) (hZ_b : ∀ ω, |Z ω| ≤ C')
      (hBτ_m : Measurable (fun ω ↦ B n (τ ω) ω)) :
      ‖∫ ω, Z ω * B n (τ ω) ω ∂P‖ ≤ C' * ∫ ω, A 1 ω ∂P := by
    have hBτ_i : Integrable (fun ω ↦ B n (τ ω) ω) P :=
      (integrable_dyadicShiftedCompensator ℱ P A n 1).mono' hBτ_m.aestronglyMeasurable
        (.of_forall fun ω ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (dyadicShiftedCompensator_nonneg ℱ P A n _ ω)]
          exact dyadicShiftedCompensator_le_one ℱ P A n _ ω)
    rw [← integral_dyadicShiftedCompensator_one hA_adapt hA.mono hA.zero hA.integrable_one n,
      ← integral_const_mul]
    exact (norm_integral_le_integral_norm _).trans (integral_mono
      (integrable_bdd_mul_abs hBτ_i hZ_m.aestronglyMeasurable hZ_b).norm
      ((integrable_dyadicShiftedCompensator ℱ P A n 1).const_mul C') fun ω ↦ by
        rw [Real.norm_eq_abs, abs_mul,
          abs_of_nonneg (dyadicShiftedCompensator_nonneg ℱ P A n _ ω)]
        exact mul_le_mul (hZ_b ω) (dyadicShiftedCompensator_le_one ℱ P A n _ ω)
          (dyadicShiftedCompensator_nonneg ℱ P A n _ ω) hC'_nn)
  have hlim_D : Tendsto (fun n ↦ ∫ p, H p * Function.uncurry (B n) p ∂μD) atTop
      (𝓝 (∫ p, H p * Function.uncurry A p ∂μD)) := by
    dsimp only [μD]
    simp_rw [fun n ↦ integral_prod _ (hmul_int (hB_int n).2),
      integral_prod _ (hmul_int hA_int.2)]
    exact tendsto_integral_of_dominated_convergence (fun _ ↦ C' * ∫ ω, A 1 ω ∂P)
      (fun n ↦ (hmul_int (hB_int n).2).aestronglyMeasurable.integral_prod_right')
      (integrable_const _)
      (fun n ↦ .of_forall fun t ↦ hdom_B n (hH_meas.comp (measurable_const.prodMk measurable_id))
        (fun ω ↦ hH_bdd' (t, ω)) ((hB_meas n).comp (measurable_const.prodMk measurable_id)))
      (.of_forall fun t ↦ tendsto_integral_mul_dyadicShiftedCompensator_stopped hℱ hA
        (isStoppingTime_const ℱ t) (hH_meas.comp (measurable_const.prodMk measurable_id))
        (fun ω ↦ hH_bdd' (t, ω)))
  have hlim_μA : Tendsto (fun n ↦ ∫ p, H p * Function.uncurry (B n) p ∂μA) atTop
      (𝓝 (∫ p, H p * Function.uncurry A p ∂μA)) := by
    have hind_i {Y : I → Ω → ℝ} (hY_m : Measurable (Function.uncurry Y))
        (hY_i : Integrable (Function.uncurry Y) μA) : Integrable
        (S_le.indicator (fun q : ℝ × Ω ↦ H (Ψ q) * Function.uncurry Y (Ψ q)))
        (expIoiMeasure.prod P) := (integrable_indicator_iff hSle_meas).mpr
      ((integrable_map_measure (hH_meas.mul hY_m).aestronglyMeasurable hΨ_meas.aemeasurable).mp
        (hmul_int hY_i))
    have hpt (Y : I → Ω → ℝ) (u : ℝ) (ω : Ω) :
        S_le.indicator (fun q : ℝ × Ω ↦ H (Ψ q) * Function.uncurry Y (Ψ q)) (u, ω) =
          (if u ≤ A 1 ω then H (τA u ω, ω) else 0) * Y (τA u ω) ω := by
      by_cases hle : u ≤ A 1 ω
      · rw [Set.indicator_of_mem (show (u, ω) ∈ S_le from hle), ite_eq_left hle]; rfl
      · rw [Set.indicator_of_notMem (show (u, ω) ∉ S_le from hle), ite_eq_right hle, zero_mul]
    have hrew {Y : I → Ω → ℝ} (hY_m : Measurable (Function.uncurry Y))
        (hY_i : Integrable (Function.uncurry Y) μA) :
        ∫ p, H p * Function.uncurry Y p ∂μA =
          ∫ u, (∫ ω, (if u ≤ A 1 ω then H (τA u ω, ω) else 0) * Y (τA u ω) ω ∂P)
            ∂expIoiMeasure := by
      have hHY_m : Measurable (fun p ↦ H p * Function.uncurry Y p) := hH_meas.mul hY_m
      dsimp only [μA]
      rw [integral_map hΨ_meas.aemeasurable hHY_m.aestronglyMeasurable,
        ← integral_indicator hSle_meas, integral_prod _ (hind_i hY_m hY_i)]
      exact integral_congr_ae (.of_forall fun u ↦ integral_congr_ae (.of_forall (hpt Y u)))
    have hZu_m (u : ℝ) : Measurable (fun ω ↦ if u ≤ A 1 ω then H (τA u ω, ω) else 0) :=
      Measurable.ite (measurableSet_le measurable_const hA1_meas)
        (hH_meas.comp (hΨ_meas.comp (measurable_const.prodMk measurable_id))) measurable_const
    have hZu_b (u : ℝ) (ω : Ω) : |if u ≤ A 1 ω then H (τA u ω, ω) else 0| ≤ C' := by
      split_ifs; exacts [hH_bdd' _, by simpa using hC'_nn]
    rw [hrew hA_meas hA_int.1]
    simp_rw [fun n ↦ hrew (hB_meas n) (hB_int n).1]
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ C' * ∫ ω, A 1 ω ∂P) (fun n ↦ by
        rw [show (fun u ↦ ∫ ω, (if u ≤ A 1 ω then H (τA u ω, ω) else 0) * B n (τA u ω) ω ∂P) =
            fun u ↦ ∫ ω, S_le.indicator
              (fun q : ℝ × Ω ↦ H (Ψ q) * Function.uncurry (B n) (Ψ q)) (u, ω) ∂P from
          funext fun u ↦ integral_congr_ae (.of_forall fun ω ↦ (hpt (B n) u ω).symm)]
        exact (hind_i (hB_meas n) (hB_int n).1).aestronglyMeasurable.integral_prod_right')
      (integrable_const _) (fun n ↦ .of_forall fun u ↦ hdom_B n (hZu_m u) (hZu_b u)
        ((hB_meas n).comp (hΨ_meas.comp (measurable_const.prodMk measurable_id))))
      (.of_forall fun u ↦ tendsto_integral_mul_dyadicShiftedCompensator_stopped hℱ hA
        (isStoppingTime_hittingTime hA_adapt hA.mono hA.isCadlag u) (hZu_m u) (hZu_b u))
  change Tendsto (fun n ↦ ∫ p, H p * Function.uncurry (B n) p ∂(μA + μD)) atTop
    (𝓝 (∫ p, H p * Function.uncurry A p ∂(μA + μD)))
  rw [integral_add_measure (hmul_int hA_int.1) (hmul_int hA_int.2)]
  simp_rw [fun n ↦ integral_add_measure (hmul_int (hB_int n).1) (hmul_int (hB_int n).2)]
  exact hlim_μA.add hlim_D

/-- **Natural processes are strongly predictable**: under the usual conditions on a finite measure
space, every natural increasing process on `Set.Icc (0 : ℝ) 1` is strongly predictable. -/
theorem isStronglyPredictable_of_isNaturalProcess {ℱ : Filtration (Set.Icc (0 : ℝ) 1) mΩ}
    {P : Measure Ω} [IsFiniteMeasure P] (hℱ : SatisfiesUsualConditions ℱ P)
    {A : Set.Icc (0 : ℝ) 1 → Ω → ℝ} (hA : IsNaturalProcess ℱ P A) :
    IsStronglyPredictable ℱ A := by
  have hA_adapt : StronglyAdapted ℱ A := hA.stronglyAdapted
  have : IsFiniteMeasure expIoiMeasure := isFiniteMeasure_expIoiMeasure
  obtain ⟨q₀, hq₀⟩ := TopologicalSpace.exists_dense_seq I
  let q : ℕ → I := fun k ↦ match k with | 0 => 1 | k + 1 => q₀ k
  have hq_dense : DenseRange q := hq₀.mono fun _ hx ↦ by
    obtain ⟨k, rfl⟩ := hx; exact ⟨k + 1, rfl⟩
  let μq : Measure I := Measure.sum fun k : ℕ ↦ ((2 : ℝ≥0∞)⁻¹ ^ k) • Measure.dirac (q k)
  have : IsFiniteMeasure μq := ⟨by
    rw [Measure.sum_apply _ MeasurableSet.univ]
    simp only [smul_apply, smul_eq_mul, Measure.dirac_apply' _ MeasurableSet.univ,
      Set.indicator_univ, Pi.one_apply, mul_one, ENNReal.tsum_geometric]
    exact ENNReal.inv_lt_top.mpr (by norm_num)⟩
  let τA : ℝ → Ω → I := hittingTime A hA.mono hA.isCadlag
  let Ψ : ℝ × Ω → I × Ω := fun p ↦ (τA p.1 p.2, p.2)
  have hΨ_meas : Measurable Ψ := (measurable_hittingTime hA_adapt hA.mono hA.isCadlag).prodMk
    measurable_snd
  have hA1_meas : Measurable (A 1) := ((hA_adapt 1).mono (ℱ.le 1)).measurable
  let S_le : Set (ℝ × Ω) := {p : ℝ × Ω | p.1 ≤ A 1 p.2}
  have hSle_meas : MeasurableSet S_le :=
    measurableSet_le measurable_fst (hA1_meas.comp measurable_snd)
  let μA : Measure (I × Ω) := ((expIoiMeasure.prod P).restrict S_le).map Ψ
  let μD : Measure (I × Ω) := μq.prod P
  let ν : Measure (I × Ω) := μA + μD
  have : IsFiniteMeasure μA := Measure.isFiniteMeasure_map _ _
  let B : ℕ → I → Ω → ℝ := fun n ↦ dyadicShiftedCompensator ℱ P A n
  have hB_meas (n : ℕ) : Measurable (Function.uncurry (B n)) :=
    (isStronglyPredictable_dyadicShiftedCompensator ℱ P A n).measurable.mono
      ℱ.predictable_le_prod le_rfl
  have hA_meas : Measurable (Function.uncurry A) :=
    measurable_uncurry_of_rightCont (fun t ↦ ((hA_adapt t).mono (ℱ.le t)).measurable)
      (fun ω ↦ (hA.isCadlag ω).isRightContinuous)
  have hint_nu : ∀ (Y : I → Ω → ℝ), Measurable (Function.uncurry Y) →
      (∀ t ω, 0 ≤ Y t ω) → (∀ t ω, Y t ω ≤ Y 1 ω) → Integrable (Y 1) P →
      Integrable (Function.uncurry Y) ν := fun Y hY_m hY_nn hY_le hY1 ↦ by
    have hD : Integrable (Function.uncurry Y) μD := (hY1.comp_snd μq).mono'
      hY_m.aestronglyMeasurable (.of_forall fun ⟨t, ω⟩ ↦ by
        simp only [Function.uncurry_apply_pair, Real.norm_eq_abs, abs_of_nonneg (hY_nn t ω)]
        exact hY_le t ω)
    have hμA : Integrable (Function.uncurry Y) μA :=
      (integrable_map_measure hY_m.aestronglyMeasurable hΨ_meas.aemeasurable).mpr <|
        ((hY1.comp_snd expIoiMeasure).restrict).mono' (hY_m.comp hΨ_meas).aestronglyMeasurable
          (.of_forall fun ⟨u, ω⟩ ↦ by
            simp only [Function.comp_apply, Function.uncurry_apply_pair, Ψ, Real.norm_eq_abs,
              abs_of_nonneg (hY_nn _ ω)]
            exact hY_le _ ω)
    exact hμA.add_measure hD
  have hB_int (n : ℕ) : Integrable (Function.uncurry (B n)) ν :=
    hint_nu (B n) (hB_meas n) (dyadicShiftedCompensator_nonneg ℱ P A n)
      (dyadicShiftedCompensator_le_one ℱ P A n) (integrable_dyadicShiftedCompensator ℱ P A n 1)
  have hA_int_nu : Integrable (Function.uncurry A) ν :=
    hint_nu A hA_meas (fun t ω ↦ hA.zero ω ▸ hA.mono ω unitInterval.nonneg')
      (fun t ω ↦ hA.mono ω (unitInterval.le_one t)) hA.integrable_one
  have hweak : ∀ H : I × Ω → ℝ, Measurable H → (∃ C : ℝ, ∀ p, |H p| ≤ C) →
      Tendsto (fun n ↦ ∫ p, H p * Function.uncurry (B n) p ∂ν) atTop
        (𝓝 (∫ p, H p * Function.uncurry A p ∂ν)) := fun H hH_m ⟨_, hH_b⟩ ↦
    weak_tendsto_dyadicShiftedCompensator_weightedMeasure hℱ hA hA_meas hH_m hH_b
  obtain ⟨s, w, hsw, _, hae_nu⟩ :=
    exists_convexComb_ae_tendsto_of_weak_tendsto hB_int hA_int_nu hweak
  let Btilde : ℕ → I → Ω → ℝ := fun m t ω ↦ ∑ n ∈ s m, w m n * B n t ω
  have hBt_pred (m : ℕ) : IsStronglyPredictable ℱ (Btilde m) :=
    Finset.stronglyMeasurable_fun_sum (M := ℝ) (m := ℱ.predictable) _ fun n _ ↦
      (isStronglyPredictable_dyadicShiftedCompensator ℱ P A n).const_mul (w m n)
  have hBt_mono (m : ℕ) (ω : Ω) : Monotone (fun t ↦ Btilde m t ω) := fun _ _ hle ↦
    Finset.sum_le_sum fun n hn ↦ mul_le_mul_of_nonneg_left
      (dyadicShiftedCompensator_mono ℱ P A n hle ω) ((hsw m).2.1 n hn)
  have hBt_zero (m : ℕ) (ω : Ω) : Btilde m 0 ω = 0 :=
    Finset.sum_eq_zero fun n _ ↦ by dsimp only [B]; rw [dyadicShiftedCompensator_zero, mul_zero]
  let Conv : Set (I × Ω) := {p | Tendsto (fun m ↦ Btilde m p.1 p.2) atTop (𝓝 (A p.1 p.2))}
  have hConv_meas : MeasurableSet Conv := by
    rw [show Conv = ⋂ k : ℕ, ⋃ N : ℕ, ⋂ m : ℕ, ⋂ (_ : N ≤ m),
        {p : I × Ω | |Btilde m p.1 p.2 - A p.1 p.2| < 1 / ((k : ℝ) + 1)} from by
      ext ⟨t, ω⟩
      simp only [Conv, mem_ofPred_eq, mem_iInter, mem_iUnion, Metric.tendsto_atTop, Real.dist_eq]
      refine ⟨fun h k ↦ h (1 / ((k : ℝ) + 1)) (by positivity), fun h ε hε ↦ ?_⟩
      obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε; obtain ⟨N, hN⟩ := h k
      exact ⟨N, fun m hm ↦ (hN m hm).trans hk⟩]
    exact MeasurableSet.iInter fun _ ↦ MeasurableSet.iUnion fun _ ↦ MeasurableSet.iInter fun m ↦
      MeasurableSet.iInter fun _ ↦ measurableSet_lt (continuous_abs.measurable.comp
        (((hBt_pred m).measurable.mono ℱ.predictable_le_prod le_rfl).sub hA_meas)) measurable_const
  have hnu_compl : ν Convᶜ = 0 := ae_iff.mp hae_nu
  simp only [ν, FunLike.coe_add, Pi.add_apply, add_eq_zero] at hnu_compl
  obtain ⟨hμA_compl, hμD_compl⟩ := hnu_compl
  have hae_q : ∀ᵐ ω ∂P, ∀ k : ℕ, (q k, ω) ∈ Conv := by
    rw [Measure.prod_apply_symm hConv_meas.compl] at hμD_compl
    filter_upwards [(lintegral_eq_zero_iff (measurable_measure_prodMk_right hConv_meas.compl)).mp
      hμD_compl] with ω hω k
    simp only [Pi.zero_apply] at hω
    have hm_sec : MeasurableSet ((fun x : I ↦ (x, ω)) ⁻¹' Convᶜ) :=
      hConv_meas.compl.preimage (measurable_id.prodMk measurable_const)
    dsimp only [μq] at hω
    rw [Measure.sum_apply _ hm_sec, tsum_eq_zero_iff] at hω
    have hk := hω k
    simp only [smul_apply, smul_eq_mul, mul_eq_zero] at hk
    by_contra hnot
    rcases hk with hpow | hdir
    · exact pow_ne_zero k (ENNReal.inv_ne_zero.mpr (by norm_num)) hpow
    · exact one_ne_zero ((Measure.dirac_apply_of_mem (s := (fun t : I ↦ (t, ω)) ⁻¹' Convᶜ)
        hnot).symm.trans hdir)
  have hae_jumps : ∀ᵐ ω ∂P, expIoiMeasure {u : ℝ | (τA u ω, ω) ∉ Conv ∧ u ≤ A 1 ω} = 0 := by
    rw [Measure.map_apply hΨ_meas hConv_meas.compl, Measure.restrict_apply
      (hΨ_meas hConv_meas.compl), Measure.prod_apply_symm
      ((hΨ_meas hConv_meas.compl).inter hSle_meas)] at hμA_compl
    exact (lintegral_eq_zero_iff (measurable_measure_prodMk_right
      ((hΨ_meas hConv_meas.compl).inter hSle_meas))).mp hμA_compl
  have hind : ∀ᵐ ω ∂P, ∀ t : I, Tendsto (fun m ↦ Btilde m t ω) atTop (𝓝 (A t ω)) := by
    filter_upwards [hae_q, hae_jumps] with ω hq hjumps
    refine tendsto_of_monotone_of_dense_of_jumps (fun m ↦ hBt_mono m ω)
      (by simp only [hBt_zero, hA.zero]; exact tendsto_const_nhds) (hq 0)
      ⟨{t : I | (t, ω) ∈ Conv}, hq_dense.mono fun _ hx ↦ by
        obtain ⟨k, rfl⟩ := hx; exact hq k, fun _ ht ↦ ht⟩
      fun t hnc ↦ ?_
    by_cases ht0 : t = 0
    · subst ht0; simp only [hBt_zero, hA.zero]; exact tendsto_const_nhds
    · exact jump_mem_of_expIoi_zero hA.mono hA.isCadlag hA.zero hConv_meas hΨ_meas hSle_meas
        hjumps ht0 hnc
  have hAlim_pred : IsStronglyPredictable ℱ (fun t ω ↦ limUnder atTop (fun m ↦ Btilde m t ω)) :=
    @StronglyMeasurable.limUnder _ _ _ ℱ.predictable _ _ _ _ _ _
      (f := fun m (p : I × Ω) ↦ Btilde m p.1 p.2) hBt_pred
  exact hℱ.isStronglyPredictable_of_indist_rightCont hAlim_pred
    (fun ω ↦ (hA.isCadlag ω).isRightContinuous) (hind.mono fun ω hω t ↦ (hω t).limUnder_eq.symm)

end NaturalImpliesPredictable

/-! ### Section 4: Unit-Interval Predictable BV Martingale Vanishing -/

section UnitPredictableVanishing

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

private lemma edist_le_sum_Ico {g : ℕ → ℝ} {a b : ℕ} (hab : a ≤ b) :
    edist (g b) (g a) ≤ ∑ k ∈ Finset.Ico a b, edist (g (k + 1)) (g k) := by
  induction b with
  | zero => obtain rfl : a = 0 := Nat.le_zero.mp hab; simp
  | succ b ih =>
    rcases hab.eq_or_lt with rfl | hlt
    · simp
    · rw [Finset.sum_Ico_succ_top (Nat.le_of_lt_succ hlt)]
      exact (edist_triangle _ (g b) _).trans
        (by rw [add_comm]; exact add_le_add (ih (Nat.le_of_lt_succ hlt)) le_rfl)

private lemma sum_edist_monotone_le {g : ℕ → ℝ} (M n : ℕ) (a : ℕ → ℕ)
    (ha_mono : Monotone a) (ha_le : ∀ i, a i ≤ M) :
    (∑ i ∈ Finset.range n, edist (g (a (i + 1))) (g (a i))) ≤
      ∑ k ∈ Finset.range M, edist (g (k + 1)) (g k) := by
  have hind : ∀ N : ℕ, (∑ i ∈ Finset.range N, edist (g (a (i + 1))) (g (a i))) ≤
      ∑ k ∈ Finset.Ico (a 0) (a N), edist (g (k + 1)) (g k) := fun N ↦ by
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_range_succ, ← Finset.sum_Ico_consecutive _ (ha_mono (Nat.zero_le N))
        (ha_mono (Nat.le_succ N))]
      exact add_le_add ih (edist_le_sum_Ico (ha_mono (Nat.le_succ N)))
  exact (hind n).trans (Finset.sum_le_sum_of_subset fun k hk ↦
    Finset.mem_range.mpr ((Finset.mem_Ico.mp hk).2.trans_le (ha_le n)))

/-- **Dyadic total variation representation**: for every right-continuous function
`f : Set.Icc (0 : ℝ) 1 → ℝ`, its extended total variation `eVariationOn f Set.univ` equals the
supremum of its dyadic-grid variation sums. -/
theorem eVariationOn_univ_eq_iSup_dyadic {f : Set.Icc (0 : ℝ) 1 → ℝ}
    (hf : _root_.IsRightContinuous f) :
    eVariationOn f Set.univ = ⨆ m : ℕ, ∑ k : Fin (2 ^ m),
      edist (f (dyadicPoint m k.succ)) (f (dyadicPoint m k.castSucc)) := by
  apply le_antisymm
  · refine iSup_le fun ⟨n, u, hu_mono, _⟩ ↦ ?_
    have hlim : Tendsto (fun m ↦ ∑ i ∈ Finset.range n,
        edist (f (dyadicCeil m (u (i + 1)))) (f (dyadicCeil m (u i)))) atTop
        (𝓝 (∑ i ∈ Finset.range n, edist (f (u (i + 1))) (f (u i)))) := by
      induction n with
      | zero => simp
      | succ n ih =>
        simpa only [Finset.sum_range_succ, Function.comp_def] using ih.add <|
          (Continuous.tendsto continuous_edist (f (u (n + 1)), f (u n))).comp
            (((continuousWithinAt_Ioi_iff_Ici.mp (hf (u (n + 1)))).tendsto.comp
              (tendsto_dyadicCeil (u (n + 1)))).prodMk_nhds
              ((continuousWithinAt_Ioi_iff_Ici.mp (hf (u n))).tendsto.comp
                (tendsto_dyadicCeil (u n))))
    refine le_of_tendsto hlim (.of_forall fun m ↦ ?_)
    let g : ℕ → ℝ := fun k ↦ f (dyadicIdx m k)
    let a : ℕ → ℕ := fun i ↦ ⌈(u i : ℝ) * (2 : ℝ) ^ m⌉₊
    have ha_le (i : ℕ) : a i ≤ 2 ^ m := ceil_mul_two_pow_le m (u i)
    have heqL : (∑ i ∈ Finset.range n, edist (f (dyadicCeil m (u (i + 1))))
        (f (dyadicCeil m (u i)))) = ∑ i ∈ Finset.range n, edist (g (a (i + 1))) (g (a i)) :=
      Finset.sum_congr rfl fun i _ ↦ by simp only [g, a, dyadicCeil_eq_dyadicIdx]
    have heqR : (∑ k ∈ Finset.range (2 ^ m), edist (g (k + 1)) (g k)) =
        ∑ k : Fin (2 ^ m), edist (f (dyadicPoint m k.succ)) (f (dyadicPoint m k.castSucc)) := by
      rw [← Fin.sum_univ_eq_sum_range]
      exact Finset.sum_congr rfl fun k _ ↦ by
        dsimp only [g, dyadicIdx]; congr 2 <;> apply Subtype.ext <;> simp
    rw [heqL]
    exact (sum_edist_monotone_le (2 ^ m) n a (fun _ _ hij ↦
      Nat.ceil_mono (mul_le_mul_of_nonneg_right (hu_mono hij) (by positivity))) ha_le).trans
      (heqR ▸ le_iSup (fun m ↦ ∑ k : Fin (2 ^ m),
        edist (f (dyadicPoint m k.succ)) (f (dyadicPoint m k.castSucc))) m)
  · refine iSup_le fun m ↦ ?_
    calc (∑ k : Fin (2 ^ m), edist (f (dyadicPoint m k.succ)) (f (dyadicPoint m k.castSucc)))
        = ∑ k ∈ Finset.range (2 ^ m), edist (f (dyadicIdx m (k + 1))) (f (dyadicIdx m k)) := by
          rw [← Fin.sum_univ_eq_sum_range]
          exact Finset.sum_congr rfl fun k _ ↦ by congr 2 <;> apply Subtype.ext <;> simp [dyadicIdx]
      _ ≤ eVariationOn f Set.univ := eVariationOn.sum_le (fun _ _ hij ↦
          (dyadicPoint_strictMono m).monotone (Fin.mk_le_mk.mpr (min_le_min_right _ hij)))
          fun _ ↦ Set.mem_univ _

private def clampNN (t : ℝ≥0) : I :=
  ⟨min 1 (t : ℝ), ⟨le_min zero_le_one t.2, min_le_left 1 _⟩⟩

private def embedNN (t : I) : ℝ≥0 := ⟨t.1, t.2.1⟩

private lemma clampNN_embedNN (t : I) : clampNN (embedNN t) = t := Subtype.ext (min_eq_right t.2.2)

private lemma monotone_clampNN : Monotone clampNN := fun _ _ hst ↦
  Subtype.mk_le_mk.mpr (min_le_min_left 1 hst)

private lemma isCadlag_comp_clampNN {f : I → ℝ} (hf : IsCadlag f) :
    IsCadlag (fun t : ℝ≥0 ↦ f (clampNN t)) := by
  have hcont : Continuous clampNN := (continuous_const.min NNReal.continuous_coe).subtype_mk _
  refine ⟨fun t ↦ ((continuousWithinAt_Ioi_iff_Ici.mp (hf.isRightContinuous (clampNN t))).comp
      hcont.continuousWithinAt fun _ hy ↦ monotone_clampNN hy).mono Ioi_subset_Ici_self, fun t ↦ ?_⟩
  by_cases ht1 : (t : ℝ) ≤ 1
  · refine ⟨Function.leftLim f (clampNN t), (hf.tendsto_nhdsLT_leftLim (clampNN t)).comp
      (tendsto_nhdsWithin_iff.mpr ⟨hcont.continuousWithinAt, ?_⟩)⟩
    filter_upwards [self_mem_nhdsWithin] with s (hs : s < t)
    change min 1 (s : ℝ) < min 1 (t : ℝ)
    rw [min_eq_right ht1, min_eq_right ((NNReal.coe_lt_coe.mpr hs).le.trans ht1)]
    exact NNReal.coe_lt_coe.mpr hs
  · refine ⟨f 1, tendsto_const_nhds.congr' ?_⟩
    filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds (show (1 : ℝ≥0) < t from not_le.mp ht1))]
      with s (hs : (1 : ℝ≥0) < s)
    exact congrArg f (Subtype.ext (min_eq_left (show (1 : ℝ) ≤ (s : ℝ) from hs.le)).symm)

private lemma eVariationOn_comp_clampNN {f : I → ℝ} :
    eVariationOn (fun t : ℝ≥0 ↦ f (clampNN t)) (Set.Icc 0 1) = eVariationOn f Set.univ := by
  refine le_antisymm (eVariationOn.comp_le_of_monotoneOn f clampNN
    (fun _ _ _ _ h ↦ monotone_clampNN h) fun _ _ ↦ Set.mem_univ _) ?_
  have hcomp : f = (fun t : ℝ≥0 ↦ f (clampNN t)) ∘ embedNN :=
    funext fun t ↦ by simp only [Function.comp_apply, clampNN_embedNN]
  nth_rw 1 [hcomp]
  exact eVariationOn.comp_le_of_monotoneOn (fun t : ℝ≥0 ↦ f (clampNN t)) embedNN
    (fun _ _ _ _ h ↦ h) fun (t : I) _ ↦ show embedNN t ∈ Set.Icc (0 : ℝ≥0) 1 from ⟨zero_le, t.2.2⟩

/-- **Unit-interval predictable BV martingale vanishing (arbitrary raw filtration)**: without
assuming the usual conditions, every strongly predictable càdlàg bounded-variation martingale `M`
on `Set.Icc (0 : ℝ) 1` with `M 0 =ᵐ[P] 0` and integrable total variation is indistinguishable
from `0`. -/
theorem ae_eq_zero_of_martingale_isStronglyPredictable_bv_Icc
    {ℱ : Filtration (Set.Icc (0 : ℝ) 1) mΩ} {P : Measure Ω} [IsFiniteMeasure P]
    {M : Set.Icc (0 : ℝ) 1 → Ω → ℝ} (hM : Martingale M ℱ P)
    (hM_pred : IsStronglyPredictable ℱ M) (hM0 : M 0 =ᵐ[P] 0)
    (hM_cad : ∀ ω, IsCadlag (fun t ↦ M t ω))
    (hM_bv : ∀ ω, BoundedVariationOn (fun t ↦ M t ω) Set.univ)
    (hM_int : Integrable (fun ω ↦ (eVariationOn (fun t ↦ M t ω) Set.univ).toReal) P) :
    ∀ᵐ ω ∂P, ∀ t : Set.Icc (0 : ℝ) 1, M t ω = 0 := by
  let ℱ' : Filtration ℝ≥0 mΩ :=
    ⟨fun t ↦ ℱ (clampNN t), fun _ _ hst ↦ ℱ.mono (monotone_clampNN hst), fun t ↦ ℱ.le (clampNN t)⟩
  let M' : ℝ≥0 → Ω → ℝ := fun t ω ↦ M (clampNN t) ω
  have hM'_clamp : (fun t ω ↦ M' (min t (1 : ℝ≥0)) ω) = M' := funext fun t ↦ funext fun ω ↦ by
    dsimp only [M']; congr 1; exact Subtype.ext (by
      change min 1 (min (t : ℝ) 1) = min 1 (t : ℝ); rw [min_comm (t : ℝ) 1, ← min_assoc, min_self])
  have hM'_mart : Martingale (fun t ω ↦ M' (min t (1 : ℝ≥0)) ω) ℱ' P := by
    rw [hM'_clamp]
    exact ⟨fun t ↦ hM.stronglyAdapted (clampNN t),
      fun _ _ hst ↦ hM.condExp_ae_eq (monotone_clampNN hst)⟩
  let π : ℝ≥0 × Ω → I × Ω := fun p ↦ (clampNN p.1, p.2)
  have hπ_meas : Measurable[ℱ'.predictable, ℱ.predictable] π := by
    rw [measurable_iff_comap_le, MeasurableSpace.comap_le_iff_le_map]
    refine MeasurableSpace.generateFrom_le ?_
    rintro - (⟨A, hA, rfl⟩ | ⟨i, A, hA, rfl⟩)
    · rw [MeasurableSpace.map_def, show π ⁻¹' ({(⊥ : I)} ×ˢ A) = {(⊥ : ℝ≥0)} ×ˢ A from by
        ext ⟨t, ω⟩
        simp only [mem_preimage, mem_prod, mem_singleton_iff, π, clampNN, Subtype.ext_iff]
        refine and_congr_left fun _ ↦ ?_
        change min 1 (t : ℝ) = 0 ↔ t = 0
        constructor
        · intro h
          rcases min_cases (1 : ℝ) (t : ℝ) with ⟨_, _⟩ | ⟨_, _⟩
          · linarith
          · exact NNReal.coe_eq_zero.mp (by linarith)
        · rintro rfl; simp]
      exact measurableSet_predictable_singleton_bot_prod
        ((congrArg ℱ (Subtype.ext (by simp [clampNN])) : ℱ' ⊥ = ℱ ⊥).symm ▸ hA)
    · rw [MeasurableSpace.map_def]
      by_cases hi1 : i = 1
      · subst hi1
        rw [show π ⁻¹' (Set.Ioi (1 : I) ×ˢ A) = ∅ from Set.eq_empty_iff_forall_notMem.mpr fun p hp ↦
          not_lt_of_ge (unitInterval.le_one (clampNN p.1)) hp.1]
        exact @MeasurableSet.empty _ ℱ'.predictable
      · have hilt : (i : ℝ) < 1 := lt_of_le_of_ne i.2.2 (fun h ↦ hi1 (Subtype.ext h))
        rw [show π ⁻¹' (Set.Ioi i ×ˢ A) = Set.Ioi (embedNN i) ×ˢ A from by
          ext ⟨t, ω⟩; simp only [mem_preimage, mem_prod, mem_Ioi, π]
          refine and_congr_left fun _ ↦ ?_
          change (i : ℝ) < min 1 (t : ℝ) ↔ (i : ℝ) < (t : ℝ)
          rw [lt_min_iff]; exact ⟨And.right, fun h ↦ ⟨hilt, h⟩⟩]
        exact measurableSet_predictable_Ioi_prod (i := embedNN i)
          ((congrArg ℱ (clampNN_embedNN i) : ℱ' (embedNN i) = ℱ i).symm ▸ hA)
  have hM'_int :
      Integrable (fun ω ↦ PaperLib.MeasureTheory.totalVariationProcess M' 0 1 ω) P := by
    rwa [show (fun ω ↦ PaperLib.MeasureTheory.totalVariationProcess M' 0 1 ω) =
        fun ω ↦ (eVariationOn (fun t ↦ M t ω) Set.univ).toReal from funext fun ω ↦ by
      rw [PaperLib.MeasureTheory.totalVariationProcess_eq_toReal_eVariationOn M' zero_le ω]
      exact congrArg ENNReal.toReal (eVariationOn_comp_clampNN (f := fun t ↦ M t ω))]
  have hmod : IsModification P M (fun _ _ ↦ 0) := fun t ↦ by
    have h0 := ae_eq_zero_of_martingale_of_isStronglyPredictable_bv_Icc (T := 1) hM'_mart
      (hM_pred.comp_measurable hπ_meas)
      (by simpa only [M', show clampNN 0 = 0 from Subtype.ext (by simp [clampNN])] using hM0)
      (fun ω ↦ isCadlag_comp_clampNN (hM_cad ω))
      (fun ω ↦ by
        change eVariationOn (fun t ↦ M (clampNN t) ω) (Set.Icc 0 1) ≠ ⊤
        rw [eVariationOn_comp_clampNN (f := fun t ↦ M t ω)]; exact hM_bv ω)
      hM'_int (t := embedNN t) ⟨zero_le, t.2.2⟩
    change M t =ᵐ[P] 0
    simpa only [M', clampNN_embedNN] using h0
  exact hmod.indistinguishable_of_isCadlag (.of_forall hM_cad)
    (.of_forall fun _ ↦ continuous_const.isCadlag)

end UnitPredictableVanishing

/-! ### Section 5: Doléans-Dade Theorem and Predictable Doob–Meyer Decomposition -/

section DoleansDadeAndDoobMeyer

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

private lemma eVariationOn_monotone_le {f : I → ℝ} (hf : Monotone f) :
    eVariationOn f Set.univ ≤ ENNReal.ofReal (f 1 - f 0) := by
  have h := (MonotoneOn.eVariationOn_eq (hf.monotoneOn Set.univ) (a := (0 : I)) (b := (1 : I))
    (Set.mem_univ 0) (Set.mem_univ 1)).le
  rwa [show Set.univ ∩ Set.Icc (0 : I) 1 = Set.univ from Set.eq_univ_iff_forall.mpr fun t ↦
    ⟨Set.mem_univ t, unitInterval.nonneg', unitInterval.le_one t⟩] at h

private lemma integrable_eVariationOn_sub_monotone {P : Measure Ω} {A₁ A₂ : I → Ω → ℝ}
    (hA₁_meas : ∀ t, Measurable (A₁ t)) (hA₂_meas : ∀ t, Measurable (A₂ t))
    (hA₁_mono : ∀ ω, Monotone (fun t ↦ A₁ t ω)) (hA₂_mono : ∀ ω, Monotone (fun t ↦ A₂ t ω))
    (hA₁_rc : ∀ ω, _root_.IsRightContinuous (fun t ↦ A₁ t ω))
    (hA₂_rc : ∀ ω, _root_.IsRightContinuous (fun t ↦ A₂ t ω))
    (hA₁0 : A₁ 0 =ᵐ[P] 0) (hA₂0 : A₂ 0 =ᵐ[P] 0)
    (hA₁_int : Integrable (A₁ 1) P) (hA₂_int : Integrable (A₂ 1) P) :
    (∀ ω, BoundedVariationOn (fun t ↦ A₁ t ω - A₂ t ω) Set.univ) ∧
      Integrable (fun ω ↦ (eVariationOn (fun t ↦ A₁ t ω - A₂ t ω) Set.univ).toReal) P := by
  have hsub_le (ω : Ω) : eVariationOn (fun t ↦ A₁ t ω - A₂ t ω) Set.univ ≤
      ENNReal.ofReal (A₁ 1 ω - A₁ 0 ω) + ENNReal.ofReal (A₂ 1 ω - A₂ 0 ω) := by
    refine (iSup_le fun ⟨n, u, hu_mono, _⟩ ↦ ?_).trans
      (add_le_add (eVariationOn_monotone_le (hA₁_mono ω)) (eVariationOn_monotone_le (hA₂_mono ω)))
    calc (∑ i ∈ Finset.range n,
          edist (A₁ (u (i + 1)) ω - A₂ (u (i + 1)) ω) (A₁ (u i) ω - A₂ (u i) ω))
        ≤ ∑ i ∈ Finset.range n,
            (edist (A₁ (u (i + 1)) ω) (A₁ (u i) ω) + edist (A₂ (u (i + 1)) ω) (A₂ (u i) ω)) :=
          Finset.sum_le_sum fun i _ ↦ by
            simp only [edist_dist, Real.dist_eq, ← ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)]
            exact ENNReal.ofReal_le_ofReal (by
              simpa [sub_sub_sub_comm] using
                abs_sub (A₁ (u (i + 1)) ω - A₁ (u i) ω) (A₂ (u (i + 1)) ω - A₂ (u i) ω))
      _ = (∑ i ∈ Finset.range n, edist (A₁ (u (i + 1)) ω) (A₁ (u i) ω)) +
            (∑ i ∈ Finset.range n, edist (A₂ (u (i + 1)) ω) (A₂ (u i) ω)) := Finset.sum_add_distrib
      _ ≤ eVariationOn (fun t ↦ A₁ t ω) Set.univ + eVariationOn (fun t ↦ A₂ t ω) Set.univ :=
          add_le_add (eVariationOn.sum_le (f := fun t ↦ A₁ t ω) hu_mono fun _ ↦ Set.mem_univ _)
            (eVariationOn.sum_le (f := fun t ↦ A₂ t ω) hu_mono fun _ ↦ Set.mem_univ _)
  have hmeas : Measurable (fun ω ↦ (eVariationOn (fun t ↦ A₁ t ω - A₂ t ω) Set.univ).toReal) := by
    rw [show (fun ω ↦ (eVariationOn (fun t ↦ A₁ t ω - A₂ t ω) Set.univ).toReal) =
        fun ω ↦ (⨆ m : ℕ, ∑ k : Fin (2 ^ m),
          edist (A₁ (dyadicPoint m k.succ) ω - A₂ (dyadicPoint m k.succ) ω)
            (A₁ (dyadicPoint m k.castSucc) ω - A₂ (dyadicPoint m k.castSucc) ω)).toReal from
      funext fun ω ↦ congrArg ENNReal.toReal
        (eVariationOn_univ_eq_iSup_dyadic fun t ↦ (hA₁_rc ω t).sub (hA₂_rc ω t))]
    exact (Measurable.iSup fun m ↦ Finset.measurable_sum _ fun k _ ↦
      ((hA₁_meas _).sub (hA₂_meas _)).edist ((hA₁_meas _).sub (hA₂_meas _))).ennreal_toReal
  refine ⟨fun ω ↦ ne_top_of_le_ne_top
      (ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top, ENNReal.ofReal_ne_top⟩) (hsub_le ω),
    (hA₁_int.add hA₂_int).mono' hmeas.aestronglyMeasurable ?_⟩
  filter_upwards [hA₁0, hA₂0] with ω h10 h20
  simp only [Pi.zero_apply] at h10 h20
  rw [Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg]
  have hle := ENNReal.toReal_mono
    (ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top, ENNReal.ofReal_ne_top⟩) (hsub_le ω)
  rw [ENNReal.toReal_add ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal (sub_nonneg.mpr (hA₁_mono ω unitInterval.nonneg')),
    ENNReal.toReal_ofReal (sub_nonneg.mpr (hA₂_mono ω unitInterval.nonneg'))] at hle
  dsimp only at hle; rwa [h10, h20, sub_zero, sub_zero] at hle

/-- **Strongly predictable implies natural**: under the usual conditions on a finite measure space,
every strongly predictable càdlàg nondecreasing integrable process on `Set.Icc (0 : ℝ) 1` vanishing
at `0` is a natural increasing process. -/
theorem isNaturalProcess_of_isStronglyPredictable {ℱ : Filtration (Set.Icc (0 : ℝ) 1) mΩ}
    {P : Measure Ω} [IsFiniteMeasure P] (hℱ : SatisfiesUsualConditions ℱ P)
    {A : Set.Icc (0 : ℝ) 1 → Ω → ℝ} (hA_pred : IsStronglyPredictable ℱ A)
    (hA_mono : ∀ ω, Monotone (fun t ↦ A t ω)) (hA_cad : ∀ ω, IsCadlag (fun t ↦ A t ω))
    (hA_zero : ∀ ω, A 0 ω = 0) (hA_int : Integrable (A 1) P) : IsNaturalProcess ℱ P A := by
  have hA_adapt : StronglyAdapted ℱ A := hA_pred.stronglyAdapted
  obtain ⟨A', M, hEq, hM_mart, hM_cad, hA'_adapt, hA'_nat⟩ := exists_natural_doobMeyer hℱ
    (submartingale_of_mono_zero hA_adapt hA_mono hA_zero hA_int) hA_cad
    (isClassD_of_monotone_nonneg_integrable hA_adapt hA_mono
      (fun _ ω ↦ hA_zero ω ▸ hA_mono ω unitInterval.nonneg') hA_int)
  have hM_eq : M = fun t ω ↦ A t ω - A' t ω := funext fun t ↦ funext fun ω ↦ by linarith [hEq t ω]
  have hM_pred : IsStronglyPredictable ℱ M :=
    (show M = fun t ω ↦ A t ω + (-1 : ℝ) * A' t ω from
      funext fun t ↦ funext fun ω ↦ by linarith [hEq t ω]) ▸
    hA_pred.add ((isStronglyPredictable_of_isNaturalProcess hℱ hA'_nat).const_mul (-1))
  obtain ⟨hM_bv, hM_var_int⟩ := integrable_eVariationOn_sub_monotone
    (fun t ↦ ((hA_adapt t).mono (ℱ.le t)).measurable)
    (fun t ↦ ((hA'_adapt t).mono (ℱ.le t)).measurable)
    hA_mono hA'_nat.mono (fun ω ↦ (hA_cad ω).isRightContinuous)
    (fun ω ↦ (hA'_nat.isCadlag ω).isRightContinuous)
    (.of_forall hA_zero) (.of_forall hA'_nat.zero) hA_int hA'_nat.integrable_one
  have hM_zero := ae_eq_zero_of_martingale_isStronglyPredictable_bv_Icc hM_mart hM_pred
    (.of_forall fun ω ↦ by simp only [hM_eq, hA_zero, hA'_nat.zero, sub_self, Pi.zero_apply])
    hM_cad (hM_eq ▸ hM_bv) (hM_eq ▸ hM_var_int)
  exact hA'_nat.congr_indistinguishable hA_adapt hA_mono hA_cad hA_zero
    (hM_zero.mono fun ω hω t ↦ by linarith [hEq t ω, hω t])

/-- **Doléans-Dade theorem**: under the usual conditions on a finite measure space, a càdlàg
nondecreasing integrable process on `Set.Icc (0 : ℝ) 1` vanishing at `0` is strongly predictable
if and only if it is natural. -/
theorem isStronglyPredictable_iff_isNaturalProcess {ℱ : Filtration (Set.Icc (0 : ℝ) 1) mΩ}
    {P : Measure Ω} [IsFiniteMeasure P] (hℱ : SatisfiesUsualConditions ℱ P)
    {A : Set.Icc (0 : ℝ) 1 → Ω → ℝ}
    (hA_mono : ∀ ω, Monotone (fun t ↦ A t ω)) (hA_cad : ∀ ω, IsCadlag (fun t ↦ A t ω))
    (hA_zero : ∀ ω, A 0 ω = 0) (hA_int : Integrable (A 1) P) :
    IsStronglyPredictable ℱ A ↔ IsNaturalProcess ℱ P A :=
  ⟨fun hpred ↦ isNaturalProcess_of_isStronglyPredictable hℱ hpred hA_mono hA_cad hA_zero hA_int,
    fun hnat ↦ isStronglyPredictable_of_isNaturalProcess hℱ hnat⟩

/-- **Predictable Doob–Meyer decomposition (existence)**: under the usual conditions on a finite
measure space, every càdlàg Class D submartingale `X` on `Set.Icc (0 : ℝ) 1` decomposes as
`X = A + M` with `M` a càdlàg martingale and `A` a strongly predictable natural increasing
process. -/
theorem exists_predictable_doobMeyer {ℱ : Filtration (Set.Icc (0 : ℝ) 1) mΩ} {P : Measure Ω}
    [IsFiniteMeasure P] (hℱ : SatisfiesUsualConditions ℱ P) {X : Set.Icc (0 : ℝ) 1 → Ω → ℝ}
    (hX : Submartingale X ℱ P) (hX_cad : ∀ ω, IsCadlag (fun t ↦ X t ω)) (hD : IsClassD ℱ P X) :
    ∃ A M : Set.Icc (0 : ℝ) 1 → Ω → ℝ,
      (∀ t ω, X t ω = A t ω + M t ω) ∧ Martingale M ℱ P ∧ (∀ ω, IsCadlag (fun t ↦ M t ω)) ∧
      StronglyAdapted ℱ A ∧ IsStronglyPredictable ℱ A ∧ (∀ ω, Monotone (fun t ↦ A t ω)) ∧
      (∀ ω, IsCadlag (fun t ↦ A t ω)) ∧ (∀ ω, A 0 ω = 0) ∧ Integrable (A 1) P ∧
      IsNaturalProcess ℱ P A := by
  obtain ⟨A, M, hEq, hM_mart, hM_cad, hA_adapt, hA_nat⟩ :=
    exists_natural_doobMeyer hℱ hX hX_cad hD
  exact ⟨A, M, hEq, hM_mart, hM_cad, hA_adapt,
    isStronglyPredictable_of_isNaturalProcess hℱ hA_nat,
    hA_nat.mono, hA_nat.isCadlag, hA_nat.zero, hA_nat.integrable_one, hA_nat⟩

/-- **Predictable Doob–Meyer decomposition (raw-filtration uniqueness)**: without assuming the
usual conditions, any two decompositions `X = A + M = A' + M'` with martingales `M, M'` and
càdlàg strongly predictable nondecreasing integrable compensators `A, A'` starting a.s. at `0` have
indistinguishable compensators `∀ᵐ ω ∂P, ∀ t, A t ω = A' t ω`. -/
theorem predictable_doobMeyer_unique {ℱ : Filtration (Set.Icc (0 : ℝ) 1) mΩ} {P : Measure Ω}
    [IsFiniteMeasure P] {X A M A' M' : Set.Icc (0 : ℝ) 1 → Ω → ℝ}
    (hX : ∀ t ω, X t ω = A t ω + M t ω) (hX' : ∀ t ω, X t ω = A' t ω + M' t ω)
    (hM : Martingale M ℱ P) (hM' : Martingale M' ℱ P)
    (hA_pred : IsStronglyPredictable ℱ A) (hA'_pred : IsStronglyPredictable ℱ A')
    (hA_cad : ∀ ω, IsCadlag (fun t ↦ A t ω)) (hA'_cad : ∀ ω, IsCadlag (fun t ↦ A' t ω))
    (hA_mono : ∀ ω, Monotone (fun t ↦ A t ω)) (hA'_mono : ∀ ω, Monotone (fun t ↦ A' t ω))
    (hA0 : A 0 =ᵐ[P] 0) (hA'0 : A' 0 =ᵐ[P] 0)
    (hA_int : Integrable (A 1) P) (hA'_int : Integrable (A' 1) P) :
    ∀ᵐ ω ∂P, ∀ t : Set.Icc (0 : ℝ) 1, A t ω = A' t ω := by
  let D : I → Ω → ℝ := fun t ω ↦ A t ω - A' t ω
  have hD_mart : Martingale D ℱ P :=
    (show D = M' - M from funext fun t ↦ funext fun ω ↦ by
      simp only [D, Pi.sub_apply]; linarith [hX t ω, hX' t ω]) ▸ hM'.sub hM
  have hD_pred : IsStronglyPredictable ℱ D :=
    (show D = fun t ω ↦ A t ω + (-1 : ℝ) * A' t ω from
      funext fun t ↦ funext fun ω ↦ by simp only [D]; ring) ▸
    hA_pred.add (hA'_pred.const_mul (-1))
  have hD0 : D 0 =ᵐ[P] 0 := by
    filter_upwards [hA0, hA'0] with ω h1 h2
    simp only [D, Pi.zero_apply] at h1 h2 ⊢; rw [h1, h2, sub_self]
  obtain ⟨hD_bv, hD_var_int⟩ := integrable_eVariationOn_sub_monotone
    (fun t ↦ ((hA_pred.stronglyAdapted t).mono (ℱ.le t)).measurable)
    (fun t ↦ ((hA'_pred.stronglyAdapted t).mono (ℱ.le t)).measurable)
    hA_mono hA'_mono (fun ω ↦ (hA_cad ω).isRightContinuous)
    (fun ω ↦ (hA'_cad ω).isRightContinuous) hA0 hA'0 hA_int hA'_int
  exact (ae_eq_zero_of_martingale_isStronglyPredictable_bv_Icc hD_mart hD_pred hD0
    (fun ω ↦ (hA_cad ω).fun_sub (hA'_cad ω)) hD_bv hD_var_int).mono
    fun ω hω t ↦ sub_eq_zero.mp (hω t)

end DoleansDadeAndDoobMeyer
end PaperLib.ProbabilityTheory
