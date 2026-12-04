/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Computability.CommunicationComplexity.InteractiveProtocol
public import PaperLib.InformationTheory.Entropy.Shannon
public import Mathlib.Analysis.SpecialFunctions.Log.Base

import PaperLib.InformationTheory.Entropy.GibbsFanoBounds

/-!
# Deterministic and Randomized One-Way Communication Lower Bounds for INDEX

This module develops probabilistic error for deterministic and randomized one-way communication
protocols, the averaging direction of Yao's minimax principle over finite-coin mixtures, the
Kremer–Nisan–Ron $\Omega(N)$ lower bound for deterministic and randomized one-way protocols and
streaming algorithms solving $\mathrm{INDEX}_N$, and matching $N$-bit and $0$-bit tightness
witnesses. All results are proved unconditionally under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main definitions

- `CommunicationComplexity.OneWayProtocol.probError`: distributional error probability of a
  deterministic one-way protocol under a measure `P` on `X × Y`.
- `CommunicationComplexity.RandomizedOneWayProtocol`: finite- or arbitrary-coin randomized
  one-way protocol modeled as a `PMF R` over deterministic one-way protocols, with pointwise error
  `CommunicationComplexity.RandomizedOneWayProtocol.pointwiseError` and worst-case error predicate
  `CommunicationComplexity.RandomizedOneWayProtocol.ComputesWithError`.
- `CommunicationComplexity.uniformIndexMeasure`: canonical uniform input measure on
  `(Fin N → Bool) × Fin N` for the $N$-bit `INDEX` problem.
- `CommunicationComplexity.StreamingAlgorithm.probError`: distributional error probability of a
  two-stage streaming algorithm.
- `CommunicationComplexity.TokenStreamingAlgorithm.toStreamingAlgorithmMap`: induced two-stage
  streaming algorithm obtained by encoding inputs and queries as token lists.

## Main results

- `CommunicationComplexity.RandomizedOneWayProtocol.exists_det_error_le`: Yao's minimax principle
  (averaging direction) extracting a deterministic protocol with $P$-error at most $\varepsilon$.
- `CommunicationComplexity.OneWayProtocol.index_card_lower_bound`,
  `CommunicationComplexity.RandomizedOneWayProtocol.index_card_lower_bound`: Kremer–Nisan–Ron
  lower bound $N (1 - h_2(\varepsilon) / \log 2) \le \log_2 |M|$ for deterministic and randomized
  one-way protocols solving `indexFun N Bool`, with $\varepsilon = 1/3$ specializations
  `CommunicationComplexity.OneWayProtocol.index_card_lower_bound_one_third`,
  `CommunicationComplexity.RandomizedOneWayProtocol.index_card_lower_bound_one_third`, and
  `CommunicationComplexity.one_sub_binEntropy_one_third_div_log_two_pos`.
- `CommunicationComplexity.StreamingAlgorithm.index_state_lower_bound`,
  `CommunicationComplexity.TokenStreamingAlgorithm.index_state_lower_bound`: matching $\Omega(N)$
  state-space lower bounds for two-stage and single-pass token streaming algorithms.
- `CommunicationComplexity.exists_exact_oneWayProtocol_index`,
  `CommunicationComplexity.unit_oneWayProtocol_index_probError_eq_half`,
  `CommunicationComplexity.exists_unit_oneWayProtocol_index_probError_half`,
  `CommunicationComplexity.exists_randomized_unit_oneWayProtocol_half_error`: exact $N$-bit and
  $0$-bit sharpness and non-vacuity witnesses.

## References

- I. Kremer, N. Nisan, and D. Ron, *On randomized one-round communication complexity*,
  Computational Complexity **8** (1999), no. 1, 21–49, doi:10.1007/s000370050018.
- E. Kushilevitz and N. Nisan, *Communication Complexity*, Cambridge University Press, 1997,
  ISBN 0-521-56067-5.
- N. Alon, Y. Matias, and M. Szegedy, *The space complexity of approximating the frequency
  moments*, Journal of Computer and System Sciences **58** (1999), no. 1, 137–147,
  doi:10.1006/jcss.1997.1545.
- T. M. Cover and J. A. Thomas, *Elements of Information Theory*, 2nd ed., Wiley-Interscience,
  2006, ISBN 978-0-471-24195-9.
- A. C.-C. Yao, *Probabilistic computations: Toward a unified measure of complexity*, Proc. 18th
  IEEE Symposium on Foundations of Computer Science (FOCS 1977), 222–227,
  doi:10.1109/SFCS.1977.24.

## Tags

communication complexity, one-way protocol, randomized protocol, Yao minimax principle,
index problem, streaming algorithm
-/

public section

noncomputable section

open scoped BigOperators ENNReal
open MeasureTheory ProbabilityTheory InformationTheory

namespace CommunicationComplexity

private lemma measureReal_eq_sum_singleton_fin {α : Type*} [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (μ : Measure α) [IsFiniteMeasure μ] (S : Set α) :
    μ.real S = ∑ a : α, S.indicator (fun x ↦ μ.real {x}) a := by
  classical
  rw [show S = ((Finset.univ.filter (· ∈ S) : Finset α) : Set α) by ext x; simp,
    ← sum_measureReal_singleton, Finset.sum_filter]
  exact Finset.sum_congr rfl fun a _ ↦ by by_cases ha : a ∈ S <;> simp [ha]

private lemma sum_measureReal_singleton_eq_one_fin {α : Type*} [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (μ : Measure α) [IsProbabilityMeasure μ] :
    ∑ a : α, μ.real {a} = 1 := by
  rw [sum_measureReal_singleton, Finset.coe_univ, probReal_univ]

/-! ### 1. Deterministic and randomized one-way protocol error and Yao averaging -/

section ProtocolError

variable {X Y Z M R : Type*}

/-- Error probability `P {p | proto.run p.1 p.2 ≠ f p}` of deterministic one-way protocol
`proto` on target `f` under measure `P`. -/
def OneWayProtocol.probError [MeasurableSpace X] [MeasurableSpace Y]
    (proto : OneWayProtocol X Y Z M) (P : Measure (X × Y)) (f : X × Y → Z) : ℝ :=
  P.real {p : X × Y | proto.run p.1 p.2 ≠ f p}

/-- Definitional unfolding of `OneWayProtocol.probError`. -/
theorem OneWayProtocol.probError_def [MeasurableSpace X] [MeasurableSpace Y]
    (proto : OneWayProtocol X Y Z M) (P : Measure (X × Y)) (f : X × Y → Z) :
    proto.probError P f = P.real {p : X × Y | proto.run p.1 p.2 ≠ f p} := by rfl

/-- Deterministic protocol error probability is always nonnegative. -/
theorem OneWayProtocol.probError_nonneg [MeasurableSpace X] [MeasurableSpace Y]
    (proto : OneWayProtocol X Y Z M) (P : Measure (X × Y)) (f : X × Y → Z) :
    0 ≤ proto.probError P f := measureReal_nonneg

/-- Under a probability measure, deterministic protocol error probability is at most `1`. -/
theorem OneWayProtocol.probError_le_one [MeasurableSpace X] [MeasurableSpace Y]
    (proto : OneWayProtocol X Y Z M) (P : Measure (X × Y)) [IsProbabilityMeasure P]
    (f : X × Y → Z) : proto.probError P f ≤ 1 := measureReal_le_one

/-- An exact deterministic one-way protocol computing `f` has zero error probability. -/
theorem OneWayProtocol.probError_eq_zero_of_computes [MeasurableSpace X] [MeasurableSpace Y]
    {proto : OneWayProtocol X Y Z M} {f : X × Y → Z} (h : proto.Computes f)
    (P : Measure (X × Y)) : proto.probError P f = 0 := by
  rw [probError_def, show {p : X × Y | proto.run p.1 p.2 ≠ f p} = ∅ by
    ext p
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_not]
    exact h p.1 p.2, measureReal_empty]

/-- Finite-domain sum expansion of `OneWayProtocol.probError`. -/
theorem OneWayProtocol.probError_eq_sum_singleton [Fintype X] [Fintype Y] [DecidableEq Z]
    [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSingletonClass X]
    [MeasurableSingletonClass Y] (proto : OneWayProtocol X Y Z M) (P : Measure (X × Y))
    [IsFiniteMeasure P] (f : X × Y → Z) :
    proto.probError P f =
      ∑ p : X × Y, P.real {p} * if proto.run p.1 p.2 ≠ f p then (1 : ℝ) else 0 := by
  rw [probError_def, measureReal_eq_sum_singleton_fin]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  by_cases hp : proto.run p.1 p.2 ≠ f p
  · rw [Set.indicator_of_mem hp, ite_eq_left hp, mul_one]
  · rw [Set.indicator_of_notMem hp, ite_eq_right hp, mul_zero]

/-- `PMF`-weighted expansion of `OneWayProtocol.probError` under `μ.toMeasure`. -/
theorem OneWayProtocol.probError_pmf [Fintype X] [Fintype Y] [DecidableEq Z]
    [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSingletonClass X]
    [MeasurableSingletonClass Y] (proto : OneWayProtocol X Y Z M) (μ : PMF (X × Y))
    (f : X × Y → Z) :
    proto.probError μ.toMeasure f =
      ∑ p : X × Y, (μ p).toReal * if proto.run p.1 p.2 ≠ f p then (1 : ℝ) else 0 := by
  rw [proto.probError_eq_sum_singleton]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [Measure.real, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton p)]

/-- Randomized one-way protocol with message space `M`, output space `Z`, and coin space `R`,
modeled as a probability distribution `dist : PMF R` over deterministic one-way protocols. -/
@[ext] structure RandomizedOneWayProtocol (X Y Z M R : Type*) where
  /-- Probability mass function over random coin outcomes `r : R`. -/
  dist : PMF R
  /-- Deterministic one-way protocol executed on coin outcome `r : R`. -/
  proto : R → OneWayProtocol X Y Z M

/-- Pointwise error probability of a randomized one-way protocol `rp` on input `(x, y)` for
target `f : X × Y → Z`. -/
def RandomizedOneWayProtocol.pointwiseError [Fintype R] [DecidableEq Z]
    (rp : RandomizedOneWayProtocol X Y Z M R) (f : X × Y → Z) (x : X) (y : Y) : ℝ :=
  ∑ r : R, (rp.dist r).toReal * if (rp.proto r).run x y ≠ f (x, y) then (1 : ℝ) else 0

/-- Definitional unfolding of `RandomizedOneWayProtocol.pointwiseError`. -/
theorem RandomizedOneWayProtocol.pointwiseError_def [Fintype R] [DecidableEq Z]
    (rp : RandomizedOneWayProtocol X Y Z M R) (f : X × Y → Z) (x : X) (y : Y) :
    rp.pointwiseError f x y =
      ∑ r : R, (rp.dist r).toReal * if (rp.proto r).run x y ≠ f (x, y) then (1 : ℝ) else 0 := by
  rfl

private lemma pmf_toReal_sum_eq_one [Fintype R] (μ : PMF R) : ∑ r : R, (μ r).toReal = 1 := by
  rw [← ENNReal.toReal_sum fun r _ ↦ μ.apply_ne_top r]
  have h1 : ∑ r : R, μ r = 1 := by simpa [tsum_fintype] using μ.tsum_coe
  rw [h1, ENNReal.toReal_one]

/-- Pointwise randomized error probability is always nonnegative. -/
theorem RandomizedOneWayProtocol.pointwiseError_nonneg [Fintype R] [DecidableEq Z]
    (rp : RandomizedOneWayProtocol X Y Z M R) (f : X × Y → Z) (x : X) (y : Y) :
    0 ≤ rp.pointwiseError f x y := by
  rw [pointwiseError_def]
  refine Finset.sum_nonneg fun r _ ↦ mul_nonneg ENNReal.toReal_nonneg ?_
  split_ifs <;> norm_num

/-- Pointwise randomized error probability is at most `1`. -/
theorem RandomizedOneWayProtocol.pointwiseError_le_one [Fintype R] [DecidableEq Z]
    (rp : RandomizedOneWayProtocol X Y Z M R) (f : X × Y → Z) (x : X) (y : Y) :
    rp.pointwiseError f x y ≤ 1 := by
  rw [pointwiseError_def]
  calc ∑ r : R, (rp.dist r).toReal * (if (rp.proto r).run x y ≠ f (x, y) then (1 : ℝ) else 0)
      ≤ ∑ r : R, (rp.dist r).toReal * 1 := Finset.sum_le_sum fun r _ ↦
        mul_le_mul_of_nonneg_left (by split_ifs <;> norm_num) ENNReal.toReal_nonneg
    _ = 1 := by simp [pmf_toReal_sum_eq_one]

/-- Worst-case error bound: `rp` computes `f` with error at most `ε` if every input pair `(x, y)`
has pointwise error probability at most `ε`. -/
def RandomizedOneWayProtocol.ComputesWithError [Fintype R] [DecidableEq Z]
    (rp : RandomizedOneWayProtocol X Y Z M R) (f : X × Y → Z) (ε : ℝ) : Prop :=
  ∀ x : X, ∀ y : Y, rp.pointwiseError f x y ≤ ε

/-- Definitional unfolding of `RandomizedOneWayProtocol.ComputesWithError`. -/
theorem RandomizedOneWayProtocol.computesWithError_def [Fintype R] [DecidableEq Z]
    (rp : RandomizedOneWayProtocol X Y Z M R) (f : X × Y → Z) (ε : ℝ) :
    rp.ComputesWithError f ε = ∀ x : X, ∀ y : Y, rp.pointwiseError f x y ≤ ε := by rfl

/-- Pointwise characterization of `RandomizedOneWayProtocol.ComputesWithError`. -/
theorem RandomizedOneWayProtocol.computesWithError_iff [Fintype R] [DecidableEq Z]
    {rp : RandomizedOneWayProtocol X Y Z M R} {f : X × Y → Z} {ε : ℝ} :
    rp.ComputesWithError f ε ↔ ∀ x : X, ∀ y : Y, rp.pointwiseError f x y ≤ ε := Iff.rfl

/-- **Yao's minimax principle (averaging direction)**: if a finite-coin randomized one-way
protocol computes `f` with worst-case error at most `ε`, then for every probability measure `P` on
`X × Y`, some deterministic coin outcome `r : R` achieves `P`-error probability at most `ε`. -/
theorem RandomizedOneWayProtocol.exists_det_error_le [Finite X] [Finite Y] [Fintype R]
    [DecidableEq Z] [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSingletonClass X]
    [MeasurableSingletonClass Y] {rp : RandomizedOneWayProtocol X Y Z M R} {f : X × Y → Z} {ε : ℝ}
    (hrp : rp.ComputesWithError f ε) (P : Measure (X × Y)) [IsProbabilityMeasure P] :
    ∃ r : R, (rp.proto r).probError P f ≤ ε := by
  let _ := Fintype.ofFinite X
  let _ := Fintype.ofFinite Y
  have hsum_w : ∑ r : R, (rp.dist r).toReal = 1 := pmf_toReal_sum_eq_one rp.dist
  -- Step 1: Bound the `rp.dist`-expected distributional error by `ε` via Fubini sum swap.
  have havg : ∑ r : R, (rp.dist r).toReal * (rp.proto r).probError P f ≤ ε := by
    calc ∑ r : R, (rp.dist r).toReal * (rp.proto r).probError P f
        = ∑ r : R, (rp.dist r).toReal *
            ∑ p : X × Y, P.real {p} * if (rp.proto r).run p.1 p.2 ≠ f p then (1 : ℝ) else 0 :=
          Finset.sum_congr rfl fun r _ ↦ by rw [(rp.proto r).probError_eq_sum_singleton P f]
      _ = ∑ p : X × Y, P.real {p} * rp.pointwiseError f p.1 p.2 := by
          simp_rw [Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun p _ ↦ ?_
          rw [RandomizedOneWayProtocol.pointwiseError_def, Finset.mul_sum]
          refine Finset.sum_congr rfl fun r _ ↦ by ring
      _ ≤ ∑ p : X × Y, P.real {p} * ε := Finset.sum_le_sum fun p _ ↦
          mul_le_mul_of_nonneg_left (hrp p.1 p.2) measureReal_nonneg
      _ = ε := by rw [← Finset.sum_mul, sum_measureReal_singleton_eq_one_fin P, one_mul]
  -- Step 2: Extract a coin outcome `r` achieving error at most `ε` by averaging.
  by_contra! hgt
  have ⟨r₀, hr₀, hwr₀⟩ : ∃ r₀ ∈ (Finset.univ : Finset R), (rp.dist r₀).toReal ≠ 0 := by
    by_contra! h0
    have hzero : ∑ r : R, (rp.dist r).toReal = 0 := Finset.sum_eq_zero h0
    linarith
  have hlt : ∑ r : R, (rp.dist r).toReal * ε <
      ∑ r : R, (rp.dist r).toReal * (rp.proto r).probError P f :=
    Finset.sum_lt_sum
      (fun r _ ↦ mul_le_mul_of_nonneg_left (hgt r).le ENNReal.toReal_nonneg)
      ⟨r₀, hr₀, mul_lt_mul_of_pos_left (hgt r₀) (ENNReal.toReal_nonneg.lt_of_ne' hwr₀)⟩
  rw [← Finset.sum_mul, hsum_w, one_mul] at hlt
  linarith

end ProtocolError

/-! ### 2. Uniform INDEX input distribution and one-way Ω(N) lower bounds -/

section IndexLowerBounds

/-- Canonical uniform input measure on `(Fin N → Bool) × Fin N` for the `N`-bit `INDEX`
problem. For `N ≥ 1`, this equals the product of uniform `PMF` measures on `Fin N → Bool` and
`Fin N`; for `N = 0`, it equals `0`. -/
def uniformIndexMeasure (N : ℕ) : Measure ((Fin N → Bool) × Fin N) :=
  ((PMF.uniformFintype (Fin N → Bool)).toMeasure).prod
    ((N : ℝ≥0∞)⁻¹ • (Measure.count : Measure (Fin N)))

/-- Definitional unfolding of `uniformIndexMeasure`. -/
theorem uniformIndexMeasure_def (N : ℕ) :
    uniformIndexMeasure N =
      ((PMF.uniformFintype (Fin N → Bool)).toMeasure).prod
        ((N : ℝ≥0∞)⁻¹ • (Measure.count : Measure (Fin N))) := by rfl

private lemma smul_count_eq_uniformFintype (N : ℕ) [NeZero N] :
    ((N : ℝ≥0∞)⁻¹ • (Measure.count : Measure (Fin N))) =
      (PMF.uniformFintype (Fin N)).toMeasure := by
  refine Measure.ext_of_singleton fun i ↦ ?_
  rw [smul_apply, smul_eq_mul, Measure.count_singleton, mul_one,
    PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton i), PMF.uniformFintype_apply,
    Fintype.card_fin]

/-- For `N ≥ 1` (`[NeZero N]`), `uniformIndexMeasure N` coincides with the product of uniform
`PMF` measures on `Fin N → Bool` and `Fin N`. -/
@[simp] theorem uniformIndexMeasure_eq_prod_uniformFintype (N : ℕ) [NeZero N] :
    uniformIndexMeasure N =
      ((PMF.uniformFintype (Fin N → Bool)).toMeasure).prod
        ((PMF.uniformFintype (Fin N)).toMeasure) := by
  rw [uniformIndexMeasure_def, smul_count_eq_uniformFintype N]

/-- For `N ≥ 1` (`[NeZero N]`), `uniformIndexMeasure N` is a probability measure. -/
instance isProbabilityMeasure_uniformIndexMeasure (N : ℕ) [NeZero N] :
    IsProbabilityMeasure (uniformIndexMeasure N) := by
  rw [uniformIndexMeasure_eq_prod_uniformFintype N]
  infer_instance

private lemma uniformFintype_fin_bool_eq_pi (N : ℕ) :
    (PMF.uniformFintype (Fin N → Bool)).toMeasure =
      Measure.pi fun _ : Fin N ↦ (PMF.uniformFintype Bool).toMeasure := by
  refine Measure.ext_of_singleton fun f ↦ ?_
  rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton f), PMF.uniformFintype_apply,
    Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat,
    show ({f} : Set (Fin N → Bool)) = Set.univ.pi fun i ↦ {f i} by
      ext g; simp [funext_iff],
    Measure.pi_pi]
  simp_rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
    PMF.uniformFintype_apply, Fintype.card_bool, Nat.cast_ofNat, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin, ENNReal.inv_pow]

private lemma uniformFintype_fin_bool_map_eval (N : ℕ) (i : Fin N) :
    (PMF.uniformFintype (Fin N → Bool)).toMeasure.map (Function.eval i) =
      (PMF.uniformFintype Bool).toMeasure := by
  rw [uniformFintype_fin_bool_eq_pi N, (measurePreserving_eval _ i).map_eq]

/-- **Kremer--Nisan--Ron Deterministic One-Way `INDEX` Lower Bound**: any deterministic
one-way protocol for `indexFun N Bool` whose error probability under `uniformIndexMeasure N` is at
most `ε ∈ [0, 1/2]` requires message space cardinality satisfying
`N * (1 - Real.binEntropy ε / Real.log 2) ≤ Real.logb 2 (Fintype.card M)`. -/
theorem OneWayProtocol.index_card_lower_bound {N : ℕ} {M : Type*} [Fintype M] [Nonempty M]
    (proto : OneWayProtocol (Fin N → Bool) (Fin N) Bool M) {ε : ℝ}
    (hε0 : 0 ≤ ε) (hε1 : ε ≤ 2⁻¹)
    (herr : proto.probError (uniformIndexMeasure N) (indexFun N Bool) ≤ ε) :
    (N : ℝ) * (1 - Real.binEntropy ε / Real.log 2) ≤ Real.logb 2 (Fintype.card M) := by
  rcases eq_or_ne N 0 with rfl | hN0
  · rw [Nat.cast_zero, zero_mul]
    exact Real.logb_nonneg (by norm_num) (by exact_mod_cast Fintype.card_pos)
  · have _ : NeZero N := ⟨hN0⟩
    let _ : MeasurableSpace M := ⊤
    have _ : MeasurableSingletonClass M := ⟨fun _ ↦ trivial⟩
    -- Step 1: Set up the product probability space, uniform coordinates, and independence.
    let P := uniformIndexMeasure N
    let μ₁ := (PMF.uniformFintype (Fin N → Bool)).toMeasure
    let μ₂ := (PMF.uniformFintype (Fin N)).toMeasure
    let μ₀ := (PMF.uniformFintype Bool).toMeasure
    let V : Fin N → ((Fin N → Bool) × Fin N) → Bool := fun i ω ↦ ω.1 i
    let I : ((Fin N → Bool) × Fin N) → Fin N := Prod.snd
    let S : ((Fin N → Bool) × Fin N) → M := fun ω ↦ proto.enc ω.1
    have hP_eq : P = μ₁.prod μ₂ := uniformIndexMeasure_eq_prod_uniformFintype N
    have hfst : P.map Prod.fst = μ₁ := by rw [hP_eq, Measure.map_fst_prod, measure_univ, one_smul]
    have hsnd : P.map I = μ₂ := by rw [hP_eq, Measure.map_snd_prod, measure_univ, one_smul]
    have hV : ∀ i, AEMeasurable (V i) P := fun _ ↦ Measurable.of_discrete.aemeasurable
    have hS : AEMeasurable S P := Measurable.of_discrete.aemeasurable
    have hI : AEMeasurable I P := measurable_snd.aemeasurable
    have hV_law : ∀ i, P.map (V i) = μ₀ := fun i ↦ by
      rw [show V i = Function.eval i ∘ Prod.fst from rfl,
        ← Measure.map_map (measurable_pi_apply i) measurable_fst, hfst]
      exact uniformFintype_fin_bool_map_eval N i
    have hind_V : iIndepFun V P := by
      rw [iIndepFun_iff_map_fun_eq_pi_map hV]
      change P.map Prod.fst = Measure.pi fun i ↦ P.map (V i)
      rw [hfst]
      dsimp only [μ₁]
      rw [uniformFintype_fin_bool_eq_pi N]
      exact congrArg Measure.pi (funext fun i ↦ (hV_law i).symm)
    have hI_unif : ∀ i : Fin N, (P.map I) {i} = (N : ℝ≥0∞)⁻¹ := fun i ↦ by
      rw [hsnd, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton i),
        PMF.uniformFintype_apply, Fintype.card_fin]
    have hind_I : IndepFun I (fun ω ↦ (fun i ↦ V i ω, S ω)) P :=
      (by rw [hP_eq]; exact (indepFun_prod measurable_id measurable_id).symm :
        IndepFun I Prod.fst P).comp measurable_id
        (Measurable.of_discrete : Measurable fun x : Fin N → Bool ↦ (x, proto.enc x))
    -- Step 2: Combine the lookup conditional entropy lower bound with binary Fano's inequality.
    have hge := condEntropyRVReal_eval_index_ge hV hS hI hind_V hV_law hI_unif hind_I
    have hμ₀ : shannonEntropyReal μ₀ = Real.log 2 := by
      rw [shannonEntropyReal_toMeasure, (pmfShannonEntropyReal_eq_log_card_iff
        (PMF.uniformFintype Bool)).mpr rfl, Fintype.card_bool, Nat.cast_ofNat]
    have hS_le : shannonEntropyRVReal S P ≤ Real.log (Fintype.card M) := by
      rw [shannonEntropyRVReal_def]
      have _ := (Measure.isProbabilityMeasure_map_iff hS).2 inferInstance
      exact shannonEntropyReal_le_log_card (P.map S)
    have hfano := condEntropyRVReal_le_binEntropy_of_card_two (Fintype.card_bool)
      (aemeasurable_eval_index hV hI) (hS.prodMk hI) (gHat := proto.dec) Measurable.of_discrete
    have herr_eq : P.real {ω | proto.dec (S ω, I ω) ≠ V (I ω) ω} =
        proto.probError (uniformIndexMeasure N) (indexFun N Bool) := by
      rw [OneWayProtocol.probError_def]
      refine congrArg (uniformIndexMeasure N).real (Set.ext fun ⟨x, i⟩ ↦ ?_)
      simp only [Set.mem_ofPred_eq, OneWayProtocol.run_eq, indexFun_apply, S, I, V]
    rw [herr_eq] at hfano
    have hbin_le : Real.binEntropy (proto.probError (uniformIndexMeasure N) (indexFun N Bool)) ≤
        Real.binEntropy ε :=
      Real.binEntropy_strictMonoOn.monotoneOn
        ⟨proto.probError_nonneg _ _, herr.trans hε1⟩ ⟨hε0, hε1⟩ herr
    -- Step 3: Rearrange to isolate `Real.logb 2 (Fintype.card M)`.
    have hcomb : Real.log 2 - Real.log (Fintype.card M) / (N : ℝ) ≤ Real.binEntropy ε := by
      have hdiv := div_le_div_of_nonneg_right hS_le (Nat.cast_nonneg N)
      linarith [hge, hμ₀, hfano, hbin_le, hdiv]
    have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN0)
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hmul : (N : ℝ) * (Real.log 2 - Real.binEntropy ε) ≤ Real.log (Fintype.card M) := by
      have h := mul_le_mul_of_nonneg_left hcomb hN_pos.le
      rw [mul_sub, mul_div_cancel₀ _ hN_pos.ne'] at h
      linarith
    rw [← Real.log_div_log]
    refine le_trans ?_ (div_le_div_of_nonneg_right hmul hlog2.le)
    rw [mul_div_assoc, sub_div, div_self hlog2.ne']

/-- **Kremer--Nisan--Ron Randomized One-Way `INDEX` Lower Bound**: any finite-coin randomized
one-way protocol computing `indexFun N Bool` with worst-case error at most `ε ∈ [0, 1/2]`
satisfies `N * (1 - Real.binEntropy ε / Real.log 2) ≤ Real.logb 2 (Fintype.card M)`. -/
theorem RandomizedOneWayProtocol.index_card_lower_bound {N : ℕ} {M R : Type*}
    [Fintype M] [Nonempty M] [Fintype R]
    (rp : RandomizedOneWayProtocol (Fin N → Bool) (Fin N) Bool M R) {ε : ℝ}
    (hε0 : 0 ≤ ε) (hε1 : ε ≤ 2⁻¹) (hrp : rp.ComputesWithError (indexFun N Bool) ε) :
    (N : ℝ) * (1 - Real.binEntropy ε / Real.log 2) ≤ Real.logb 2 (Fintype.card M) := by
  rcases eq_or_ne N 0 with rfl | hN0
  · rw [Nat.cast_zero, zero_mul]
    exact Real.logb_nonneg (by norm_num) (by exact_mod_cast Fintype.card_pos)
  · have _ : NeZero N := ⟨hN0⟩
    rcases rp.exists_det_error_le hrp (uniformIndexMeasure N) with ⟨r, hr⟩
    exact (rp.proto r).index_card_lower_bound hε0 hε1 hr

/-- The `Ω(N)` capacity constant `1 - H₂(1/3) / log 2` is strictly positive. -/
theorem one_sub_binEntropy_one_third_div_log_two_pos :
    0 < 1 - Real.binEntropy (1 / 3 : ℝ) / Real.log 2 :=
  sub_pos.mpr ((div_lt_one (Real.log_pos (by norm_num))).mpr
    (Real.binEntropy_lt_log_two.mpr (by norm_num)))

/-- Deterministic one-way `INDEX` lower bound specialized to error threshold `ε = 1/3`. -/
theorem OneWayProtocol.index_card_lower_bound_one_third {N : ℕ} {M : Type*}
    [Fintype M] [Nonempty M]
    (proto : OneWayProtocol (Fin N → Bool) (Fin N) Bool M)
    (herr : proto.probError (uniformIndexMeasure N) (indexFun N Bool) ≤ 1 / 3) :
    (N : ℝ) * (1 - Real.binEntropy (1 / 3 : ℝ) / Real.log 2) ≤
      Real.logb 2 (Fintype.card M) :=
  proto.index_card_lower_bound (by norm_num) (by norm_num) herr

/-- Randomized one-way `INDEX` lower bound specialized to worst-case error `ε = 1/3`. -/
theorem RandomizedOneWayProtocol.index_card_lower_bound_one_third {N : ℕ} {M R : Type*}
    [Fintype M] [Nonempty M] [Fintype R]
    (rp : RandomizedOneWayProtocol (Fin N → Bool) (Fin N) Bool M R)
    (hrp : rp.ComputesWithError (indexFun N Bool) (1 / 3)) :
    (N : ℝ) * (1 - Real.binEntropy (1 / 3 : ℝ) / Real.log 2) ≤
      Real.logb 2 (Fintype.card M) :=
  rp.index_card_lower_bound (by norm_num) (by norm_num) hrp

end IndexLowerBounds

/-! ### 3. Streaming and token streaming INDEX state-space lower bounds -/

section StreamingLowerBounds

variable {X Y Z S Token : Type*}

/-- Error probability `P {p | alg.run p.1 p.2 ≠ f p}` of a two-stage streaming algorithm `alg`
under measure `P`. -/
def StreamingAlgorithm.probError [MeasurableSpace X] [MeasurableSpace Y]
    (alg : StreamingAlgorithm X Y Z S) (P : Measure (X × Y)) (f : X × Y → Z) : ℝ :=
  P.real {p : X × Y | alg.run p.1 p.2 ≠ f p}

/-- Definitional unfolding of `StreamingAlgorithm.probError`. -/
theorem StreamingAlgorithm.probError_def [MeasurableSpace X] [MeasurableSpace Y]
    (alg : StreamingAlgorithm X Y Z S) (P : Measure (X × Y)) (f : X × Y → Z) :
    alg.probError P f = P.real {p : X × Y | alg.run p.1 p.2 ≠ f p} := by rfl

/-- Error probability is preserved under `StreamingAlgorithm.toOneWayProtocol`. -/
@[simp] theorem StreamingAlgorithm.probError_toOneWayProtocol [MeasurableSpace X]
    [MeasurableSpace Y] (alg : StreamingAlgorithm X Y Z S) (P : Measure (X × Y))
    (f : X × Y → Z) : alg.toOneWayProtocol.probError P f = alg.probError P f := by rfl

/-- **Streaming `INDEX` State-Space Lower Bound**: any two-stage streaming algorithm solving
`indexFun N Bool` with uniform-input error at most `ε ∈ [0, 1/2]` requires state space
cardinality satisfying
`N * (1 - Real.binEntropy ε / Real.log 2) ≤ Real.logb 2 (Fintype.card S)`. -/
theorem StreamingAlgorithm.index_state_lower_bound {N : ℕ} [Fintype S] [Nonempty S]
    (alg : StreamingAlgorithm (Fin N → Bool) (Fin N) Bool S) {ε : ℝ}
    (hε0 : 0 ≤ ε) (hε1 : ε ≤ 2⁻¹)
    (herr : alg.probError (uniformIndexMeasure N) (indexFun N Bool) ≤ ε) :
    (N : ℝ) * (1 - Real.binEntropy ε / Real.log 2) ≤ Real.logb 2 (Fintype.card S) :=
  alg.toOneWayProtocol.index_card_lower_bound hε0 hε1 herr

/-- Canonical two-stage streaming algorithm induced by a token streaming algorithm `alg` via
prefix token encoding `encX : X → List Token` and query token encoding `encY : Y → List Token`. -/
def TokenStreamingAlgorithm.toStreamingAlgorithmMap (alg : TokenStreamingAlgorithm Token Z S)
    (encX : X → List Token) (encY : Y → List Token) : StreamingAlgorithm X Y Z S where
  initState := alg.initState
  processFirst s x := (encX x).foldl alg.step s
  processSecond s y := (encY y).foldl alg.step s
  output := alg.output

/-- Definitional unfolding of `TokenStreamingAlgorithm.toStreamingAlgorithmMap`. -/
theorem TokenStreamingAlgorithm.toStreamingAlgorithmMap_def
    (alg : TokenStreamingAlgorithm Token Z S) (encX : X → List Token) (encY : Y → List Token) :
    alg.toStreamingAlgorithmMap encX encY =
      ⟨alg.initState, fun s x ↦ (encX x).foldl alg.step s,
        fun s y ↦ (encY y).foldl alg.step s, alg.output⟩ := by rfl

/-- Initial state of `TokenStreamingAlgorithm.toStreamingAlgorithmMap`. -/
@[simp, grind =] theorem TokenStreamingAlgorithm.toStreamingAlgorithmMap_initState
    (alg : TokenStreamingAlgorithm Token Z S) (encX : X → List Token) (encY : Y → List Token) :
    (alg.toStreamingAlgorithmMap encX encY).initState = alg.initState := by rfl

/-- First-stage transition of `TokenStreamingAlgorithm.toStreamingAlgorithmMap`. -/
@[simp, grind =] theorem TokenStreamingAlgorithm.toStreamingAlgorithmMap_processFirst
    (alg : TokenStreamingAlgorithm Token Z S) (encX : X → List Token) (encY : Y → List Token)
    (s : S) (x : X) :
    (alg.toStreamingAlgorithmMap encX encY).processFirst s x = (encX x).foldl alg.step s := by
  rfl

/-- Second-stage transition of `TokenStreamingAlgorithm.toStreamingAlgorithmMap`. -/
@[simp, grind =] theorem TokenStreamingAlgorithm.toStreamingAlgorithmMap_processSecond
    (alg : TokenStreamingAlgorithm Token Z S) (encX : X → List Token) (encY : Y → List Token)
    (s : S) (y : Y) :
    (alg.toStreamingAlgorithmMap encX encY).processSecond s y = (encY y).foldl alg.step s := by
  rfl

/-- Output map of `TokenStreamingAlgorithm.toStreamingAlgorithmMap`. -/
@[simp, grind =] theorem TokenStreamingAlgorithm.toStreamingAlgorithmMap_output
    (alg : TokenStreamingAlgorithm Token Z S) (encX : X → List Token) (encY : Y → List Token) :
    (alg.toStreamingAlgorithmMap encX encY).output = alg.output := by rfl

/-- Evaluating `alg.toStreamingAlgorithmMap encX encY` on `(x, y)` agrees with running `alg` on
the concatenated token stream `encX x ++ encY y`. -/
@[grind =] theorem TokenStreamingAlgorithm.toStreamingAlgorithmMap_run
    (alg : TokenStreamingAlgorithm Token Z S) (encX : X → List Token) (encY : Y → List Token)
    (x : X) (y : Y) :
    (alg.toStreamingAlgorithmMap encX encY).run x y = alg.runStream (encX x ++ encY y) := by
  simp [StreamingAlgorithm.run_eq, toStreamingAlgorithmMap_def,
    TokenStreamingAlgorithm.runStream_eq, List.foldl_append]

/-- **Single-Pass Token Streaming `INDEX` State-Space Lower Bound**: any token streaming
algorithm processing a `Fin N → Bool` prefix encoded via `encX` followed by a `Fin N` query
encoded via `encY`, with uniform-input error at most `ε ∈ [0, 1/2]`, satisfies
`N * (1 - Real.binEntropy ε / Real.log 2) ≤ Real.logb 2 (Fintype.card S)`. -/
theorem TokenStreamingAlgorithm.index_state_lower_bound {N : ℕ} [Fintype S] [Nonempty S]
    (alg : TokenStreamingAlgorithm Token Bool S)
    (encX : (Fin N → Bool) → List Token) (encY : Fin N → List Token) {ε : ℝ}
    (hε0 : 0 ≤ ε) (hε1 : ε ≤ 2⁻¹)
    (herr : (uniformIndexMeasure N).real
      {p : (Fin N → Bool) × Fin N | alg.runStream (encX p.1 ++ encY p.2) ≠ indexFun N Bool p} ≤
      ε) :
    (N : ℝ) * (1 - Real.binEntropy ε / Real.log 2) ≤ Real.logb 2 (Fintype.card S) := by
  refine (alg.toStreamingAlgorithmMap encX encY).index_state_lower_bound hε0 hε1 ?_
  rwa [StreamingAlgorithm.probError_def, show
      {p : (Fin N → Bool) × Fin N |
        (alg.toStreamingAlgorithmMap encX encY).run p.1 p.2 ≠ indexFun N Bool p} =
      {p | alg.runStream (encX p.1 ++ encY p.2) ≠ indexFun N Bool p} by
    ext p
    simp only [Set.mem_ofPred_eq, TokenStreamingAlgorithm.toStreamingAlgorithmMap_run]]

end StreamingLowerBounds

/-! ### 4. Sharpness and non-vacuity witnesses -/

section Witnesses

/-- Exact `N`-bit deterministic one-way protocol computing `indexFun N Bool` with zero error and
message space bit-length `logb 2 |M| = N`. -/
theorem exists_exact_oneWayProtocol_index (N : ℕ) :
    ∃ proto : OneWayProtocol (Fin N → Bool) (Fin N) Bool (Fin N → Bool),
      proto.Computes (indexFun N Bool) ∧
        proto.probError (uniformIndexMeasure N) (indexFun N Bool) = 0 ∧
        Real.logb 2 (Fintype.card (Fin N → Bool)) = N := by
  let proto : OneWayProtocol (Fin N → Bool) (Fin N) Bool (Fin N → Bool) := ⟨id, fun p ↦ p.1 p.2⟩
  refine ⟨proto, fun _ _ ↦ rfl, proto.probError_eq_zero_of_computes (fun _ _ ↦ rfl) _, ?_⟩
  rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat,
    Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one]

/-- Every `0`-bit (`Unit`-message) deterministic one-way protocol errs on `indexFun N Bool` with
exact probability `1/2` under `uniformIndexMeasure N` (`N ≥ 1`). -/
theorem unit_oneWayProtocol_index_probError_eq_half (N : ℕ) [NeZero N]
    (proto : OneWayProtocol (Fin N → Bool) (Fin N) Bool Unit) :
    proto.probError (uniformIndexMeasure N) (indexFun N Bool) = 2⁻¹ := by
  let μ₁ := (PMF.uniformFintype (Fin N → Bool)).toMeasure
  let μ₂ := (PMF.uniformFintype (Fin N)).toMeasure
  rw [proto.probError_eq_sum_singleton, uniformIndexMeasure_eq_prod_uniformFintype N,
    Fintype.sum_prod_type, Finset.sum_comm]
  -- Step 1: For each query index `i`, the protocol errs on exactly half of all bitstrings `x`.
  have hrow : ∀ i : Fin N,
      (∑ x : Fin N → Bool, (μ₁.prod μ₂).real {(x, i)} *
        if proto.run x i ≠ indexFun N Bool (x, i) then (1 : ℝ) else 0) = (N : ℝ)⁻¹ * 2⁻¹ := by
    intro i
    have hset : μ₁.real {x : Fin N → Bool | x i = !(proto.dec ((), i))} = 2⁻¹ := by
      rw [Measure.real, show {x : Fin N → Bool | x i = !(proto.dec ((), i))} =
          Function.eval i ⁻¹' ({!(proto.dec ((), i))} : Set Bool) from rfl,
        ← Measure.map_apply (measurable_pi_apply i) (measurableSet_singleton _),
        uniformFintype_fin_bool_map_eval N i,
        PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _), PMF.uniformFintype_apply,
        Fintype.card_bool]
      norm_num
    have hbit : ∑ x : Fin N → Bool, μ₁.real {x} *
        (if proto.run x i ≠ indexFun N Bool (x, i) then (1 : ℝ) else 0) = 2⁻¹ := by
      rw [← hset, measureReal_eq_sum_singleton_fin μ₁]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      cases hx : x i <;> cases hd : proto.dec ((), i) <;>
        simp only [Set.indicator_apply, Set.mem_ofPred_eq, OneWayProtocol.run_eq, indexFun_apply,
          hx, hd, ne_eq, Bool.false_eq_true, Bool.true_eq_false, not_false_eq_true,
          not_true_eq_false, Bool.not_true, Bool.not_false, ↓reduceIte, mul_one, mul_zero]
    rw [← hbit, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [Measure.real, ← Set.singleton_prod_singleton, Measure.prod_prod, ENNReal.toReal_mul,
      PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton i), PMF.uniformFintype_apply,
      Fintype.card_fin, ENNReal.toReal_inv, ENNReal.toReal_natCast, ← Measure.real]
    ring
  -- Step 2: Average the per-index error `(N : ℝ)⁻¹ * 2⁻¹` over all `N` indices.
  change ∑ i : Fin N, ∑ x : Fin N → Bool, (μ₁.prod μ₂).real {(x, i)} *
      (if proto.run x i ≠ indexFun N Bool (x, i) then (1 : ℝ) else 0) = 2⁻¹
  simp_rw [hrow, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [← mul_assoc, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (NeZero.ne N)), one_mul]

/-- Sharpness witness: there exists a `0`-bit (`Unit`-message) one-way protocol attaining
`logb 2 |Unit| = 0` and uniform-input error probability `1/2` on `indexFun N Bool` (`N ≥ 1`). -/
theorem exists_unit_oneWayProtocol_index_probError_half (N : ℕ) [NeZero N] :
    ∃ proto : OneWayProtocol (Fin N → Bool) (Fin N) Bool Unit,
      proto.probError (uniformIndexMeasure N) (indexFun N Bool) = 2⁻¹ ∧
        Real.logb 2 (Fintype.card Unit) = 0 :=
  ⟨⟨fun _ ↦ (), fun _ ↦ false⟩,
    unit_oneWayProtocol_index_probError_eq_half N _,
    by rw [Fintype.card_unit, Nat.cast_one, Real.logb_one]⟩

/-- Non-vacuity witness for randomized one-way protocols: a `0`-bit (`Unit`-message) randomized
coin-flip protocol achieves worst-case error probability `1/2` on `indexFun N Bool`. -/
theorem exists_randomized_unit_oneWayProtocol_half_error (N : ℕ) :
    ∃ rp : RandomizedOneWayProtocol (Fin N → Bool) (Fin N) Bool Unit Bool,
      rp.ComputesWithError (indexFun N Bool) 2⁻¹ := by
  let rp : RandomizedOneWayProtocol (Fin N → Bool) (Fin N) Bool Unit Bool :=
    ⟨PMF.uniformFintype Bool, fun b ↦ ⟨fun _ ↦ (), fun _ ↦ b⟩⟩
  refine ⟨rp, fun x i ↦ ?_⟩
  rw [RandomizedOneWayProtocol.pointwiseError_def, Fintype.sum_bool]
  simp only [rp, PMF.uniformFintype_apply, Fintype.card_bool, Nat.cast_ofNat, ENNReal.toReal_inv,
    ENNReal.toReal_ofNat]
  cases hx : x i <;> simp only [OneWayProtocol.run_eq, indexFun_apply, hx, ne_eq,
    Bool.false_eq_true, Bool.true_eq_false, not_false_eq_true, not_true_eq_false, ↓reduceIte] <;>
    norm_num

end Witnesses

end CommunicationComplexity

end
