module

public import Mathlib.Probability.IdentDistrib
public import Mathlib.Probability.Independence.Integration
public import Mathlib.Probability.Moments.Variance

import Mathlib.Analysis.PSeries
import Mathlib.Probability.Distributions.Bernoulli
import Mathlib.Probability.Independence.InfinitePi

/-!
# Hájek–Rényi Maximal Inequality for Independent Random Variables

This module proves the Hájek–Rényi maximal inequality (Hájek–Rényi 1955; Petrov 1995, Theorem 2.5)
for weighted partial sums of independent square-integrable real random variables on a probability
space, together with its infinite-horizon limit, its sample-mean specialization for i.i.d.
sequences, and a Rademacher sharpness and nontriviality witness.

## Main declarations

- `ProbabilityTheory.measureReal_exists_Icc_mul_abs_sum_ge_le_hajekRenyi`: finite-horizon
  Hájek–Rényi maximal inequality in `P.real` form.
- `ProbabilityTheory.measure_exists_Icc_mul_abs_sum_ge_le_hajekRenyi`: finite-horizon Hájek–Rényi
  maximal inequality in `ℝ≥0∞` form.
- `ProbabilityTheory.measureReal_exists_ge_mul_abs_sum_ge_le_hajekRenyi`: infinite-horizon
  Hájek–Rényi maximal inequality.
- `ProbabilityTheory.measureReal_exists_ge_abs_mean_sub_ge_le_hajekRenyi`: infinite-horizon
  sample-mean tail bound for i.i.d. `L²` sequences.
- `ProbabilityTheory.one_sub_le_measureReal_forall_ge_abs_mean_sub_lt_hajekRenyi`: complementary
  simultaneous sample-mean concentration bound for i.i.d. `L²` sequences.
- `ProbabilityTheory.exists_nontrivial_hajekRenyi_sharp`: Rademacher witness demonstrating equality
  in the `m = n = 1` case and a strictly nontrivial (`< 1`) multi-step maximal tail bound.

## References

- J. Hájek and A. Rényi, *Generalization of an inequality of Kolmogorov*, Acta Mathematica
  Academiae Scientiarum Hungaricae **6** (1955), 281–283.
- V. V. Petrov, *Limit Theorems of Probability Theory: Sequences of Independent Random Variables*,
  Oxford Studies in Probability 4, Oxford University Press, 1995, Theorem 2.5.
-/

public section

open Filter Finset MeasureTheory Set
open scoped Topology ENNReal

namespace ProbabilityTheory

section Helpers

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}

private noncomputable def invPosWeight (k : ℕ) : ℝ := if k = 0 then 1 else (k : ℝ)⁻¹

private lemma invPosWeight_pos (k : ℕ) : 0 < invPosWeight k := by
  dsimp only [invPosWeight]; split_ifs with hk
  · norm_num
  · exact inv_pos.2 (Nat.cast_pos.2 (Nat.pos_of_ne_zero hk))

private lemma invPosWeight_anti : Antitone invPosWeight := fun a b hab ↦ by
  dsimp only [invPosWeight]; by_cases ha : a = 0 <;> by_cases hb : b = 0
  · simp [ha, hb]
  · simp only [ha, hb, ↓reduceIte]
    exact inv_le_one_of_one_le₀ (by exact_mod_cast Nat.pos_of_ne_zero hb)
  · omega
  · simp only [ha, hb, ↓reduceIte]
    exact inv_anti₀ (Nat.cast_pos.2 (Nat.pos_of_ne_zero ha)) (Nat.cast_le.2 hab)

private lemma invPosWeight_of_ne_zero {k : ℕ} (hk : k ≠ 0) : invPosWeight k = (k : ℝ)⁻¹ :=
  ite_eq_right_iff.2 fun h ↦ absurd h hk

/-- Discrete Abel summation for partial sums of real weights `v` paired with `c k ^ 2`. -/
private lemma abel_sum_sq_range (c v : ℕ → ℝ) {m n : ℕ} (hmn : m ≤ n) :
    (∑ k ∈ Finset.Ico m n, (c k ^ 2 - c (k + 1) ^ 2) * ∑ j ∈ Finset.range k, v j) +
        c n ^ 2 * ∑ j ∈ Finset.range n, v j =
      c m ^ 2 * ∑ j ∈ Finset.range m, v j +
        ∑ k ∈ Finset.Ico m n, c (k + 1) ^ 2 * v k := by
  induction n, hmn using Nat.le_induction with
  | base => simp
  | succ n hmn ih =>
    rw [Finset.sum_Ico_succ_top hmn, Finset.sum_Ico_succ_top hmn, Finset.sum_range_succ]; linarith

/-- Telescoping identity `∑ k ∈ Ico r n, (c k ^ 2 - c (k + 1) ^ 2) + c n ^ 2 = c r ^ 2`. -/
private lemma sum_Ico_sq_sub_succ_add (c : ℕ → ℝ) {r n : ℕ} (hrn : r ≤ n) :
    (∑ k ∈ Finset.Ico r n, (c k ^ 2 - c (k + 1) ^ 2)) + c n ^ 2 = c r ^ 2 := by
  induction n, hrn using Nat.le_induction with
  | base => simp
  | succ n hrn ih => rw [Finset.sum_Ico_succ_top hrn]; linarith

/-- For independent mean-zero `L²(P)` random variables `X`, the second moment of `∑ j < k, X j`
equals `∑ j < k, Var[X j; P]`. -/
private lemma integral_sq_sum_range_eq_sum_variance [IsProbabilityMeasure P]
    {X : ℕ → Ω → ℝ} (hIndep : iIndepFun X P)
    (hL2 : ∀ k, MemLp (X k) 2 P) (hMean : ∀ k, ∫ ω, X k ω ∂P = 0) (k : ℕ) :
    ∫ ω, (∑ j ∈ Finset.range k, X j ω) ^ 2 ∂P = ∑ j ∈ Finset.range k, variance (X j) P := by
  have hS_memLp : MemLp (∑ j ∈ Finset.range k, X j) 2 P := memLp_finsetSum' _ fun j _ ↦ hL2 j
  have hS_int : ∫ ω, (∑ j ∈ Finset.range k, X j) ω ∂P = 0 := by
    simp only [Finset.sum_apply]
    rw [integral_finsetSum _ fun j _ ↦ (hL2 j).integrable one_le_two]
    exact Finset.sum_eq_zero fun j _ ↦ hMean j
  rw [← IndepFun.variance_sum (fun j _ ↦ hL2 j) (fun i _ j _ hij ↦ hIndep.indepFun hij),
    variance_of_integral_eq_zero hS_memLp.aemeasurable hS_int]
  simp only [Finset.sum_apply]

/-- Orthogonality of a past measurable event `A` (depending only on `X 0, …, X (r - 1)`) to future
increments gives `∫ ω in A, S_r ω ^ 2 ∂P ≤ ∫ ω in A, S_k ω ^ 2 ∂P` for `r ≤ k`. -/
private lemma setIntegral_sq_sum_range_le_of_measurable [IsProbabilityMeasure P]
    {X : ℕ → Ω → ℝ} (hMeas : ∀ k, Measurable (X k)) (hIndep : iIndepFun X P)
    (hL2 : ∀ k, MemLp (X k) 2 P) (hMean : ∀ k, ∫ ω, X k ω ∂P = 0)
    {r k : ℕ} (hrk : r ≤ k)
    {A : Set Ω} {B : Set (Finset.range r → ℝ)} (hB : MeasurableSet B)
    (hA_eq : A = (fun ω (j : Finset.range r) ↦ X j.1 ω) ⁻¹' B) :
    ∫ ω in A, (∑ j ∈ Finset.range r, X j ω) ^ 2 ∂P ≤
      ∫ ω in A, (∑ j ∈ Finset.range k, X j ω) ^ 2 ∂P := by
  set S_r : Ω → ℝ := fun ω ↦ ∑ j ∈ Finset.range r, X j ω
  set D : Ω → ℝ := fun ω ↦ ∑ j ∈ Finset.Ico r k, X j ω
  have hA_meas : MeasurableSet A :=
    hA_eq ▸ hB.preimage (Measurable.of_eval fun j : Finset.range r ↦ hMeas j.1)
  have hSr_L2 : MemLp S_r 2 P := memLp_finsetSum _ fun j _ ↦ hL2 j
  have hD_L2 : MemLp D 2 P := memLp_finsetSum _ fun j _ ↦ hL2 j
  have hCross_int : Integrable (fun ω ↦ 2 * (S_r ω * D ω)) P :=
    (hSr_L2.integrable_mul hD_L2).const_mul 2
  have hCross_zero : ∫ ω in A, S_r ω * D ω ∂P = 0 := by
    rw [← integral_indicator hA_meas,
      show A.indicator (fun ω ↦ S_r ω * D ω) = fun ω ↦ (A.indicator S_r ω) * D ω by
        ext ω; by_cases hω : ω ∈ A <;> simp [hω]]
    have hdisj : Disjoint (Finset.range r) (Finset.Ico r k) :=
      Finset.disjoint_left.2 fun j hj1 hj2 ↦ by
        rw [Finset.mem_range] at hj1; rw [Finset.mem_Ico] at hj2; omega
    let φ : (Finset.range r → ℝ) → ℝ := B.indicator fun v ↦ ∑ j : Finset.range r, v j
    let ψ : (Finset.Ico r k → ℝ) → ℝ := fun v ↦ ∑ j : Finset.Ico r k, v j
    have hIndep_prod : IndepFun (A.indicator S_r) D P := by
      have h1 : A.indicator S_r = φ ∘ fun ω (j : Finset.range r) ↦ X j.1 ω := by
        ext ω; simp only [Function.comp_apply, φ, S_r, hA_eq]
        by_cases hω : (fun j : Finset.range r ↦ X j.1 ω) ∈ B
        · have hω' : ω ∈ (fun ω (j : Finset.range r) ↦ X j.1 ω) ⁻¹' B := hω
          rw [Set.indicator_of_mem hω', Set.indicator_of_mem hω, Finset.univ_eq_attach,
            Finset.sum_attach (Finset.range r) (fun j ↦ X j ω)]
        · have hω' : ω ∉ (fun ω (j : Finset.range r) ↦ X j.1 ω) ⁻¹' B := hω
          rw [Set.indicator_of_notMem hω', Set.indicator_of_notMem hω]
      have h2 : D = ψ ∘ fun ω (j : Finset.Ico r k) ↦ X j.1 ω := by
        ext ω; simp only [Function.comp_apply, ψ, D]
        rw [Finset.univ_eq_attach, Finset.sum_attach (Finset.Ico r k) (fun j ↦ X j ω)]
      rw [h1, h2]
      exact (hIndep.indepFun_finset (Finset.range r) (Finset.Ico r k) hdisj hMeas).comp
        ((Finset.measurable_sum _ fun j _ ↦ measurable_pi_apply j).indicator hB)
        (Finset.measurable_sum _ fun j _ ↦ measurable_pi_apply j)
    have hD_mean : ∫ ω, D ω ∂P = 0 := by
      rw [integral_finsetSum _ fun j _ ↦ (hL2 j).integrable one_le_two]
      exact Finset.sum_eq_zero fun j _ ↦ hMean j
    simpa [Pi.mul_apply, hD_mean] using hIndep_prod.integral_mul_eq_mul_integral
      (hSr_L2.aestronglyMeasurable.indicator hA_meas) hD_L2.aestronglyMeasurable
  have hInt1 : IntegrableOn (fun ω ↦ S_r ω ^ 2 + 2 * (S_r ω * D ω)) A P :=
    hSr_L2.integrable_sq.integrableOn.add hCross_int.integrableOn
  rw [show (fun ω ↦ (∑ j ∈ Finset.range k, X j ω) ^ 2) =
      fun ω ↦ (S_r ω ^ 2 + 2 * (S_r ω * D ω)) + D ω ^ 2 by
        ext ω; rw [← Finset.sum_range_add_sum_Ico (fun j ↦ X j ω) hrk]; ring,
    integral_add hInt1 hD_L2.integrable_sq.integrableOn,
    integral_add hSr_L2.integrable_sq.integrableOn hCross_int.integrableOn,
    integral_const_mul, hCross_zero, mul_zero, add_zero]
  linarith [integral_nonneg (μ := P.restrict A) fun ω ↦ sq_nonneg (D ω)]

/-- Pointwise first-crossing decomposition: the first-crossing events `A r` on `Icc m n` are
measurable, pairwise disjoint, and partition `{ω | ∃ k ∈ Icc m n, ε ≤ c k * |S k ω|}`. -/
private lemma first_crossing_partition {X : ℕ → Ω → ℝ} (hMeas : ∀ k, Measurable (X k))
    (c : ℕ → ℝ) (m n : ℕ) (ε : ℝ) :
    let S : ℕ → Ω → ℝ := fun k ω ↦ ∑ j ∈ Finset.range k, X j ω
    let A : ℕ → Set Ω := fun r ↦
      {ω | ε ≤ c r * |S r ω|} ∩ ⋂ i ∈ Finset.Ico m r, {ω | c i * |S i ω| < ε}
    (∀ r, MeasurableSet (A r)) ∧
      Set.PairwiseDisjoint (Finset.Icc m n : Set ℕ) A ∧
      {ω | ∃ k ∈ Finset.Icc m n, ε ≤ c k * |S k ω|} = ⋃ r ∈ Finset.Icc m n, A r := by
  intro S A
  have hS_meas : ∀ k, Measurable (S k) := fun k ↦ Finset.measurable_sum _ fun j _ ↦ hMeas j
  refine ⟨fun r ↦ MeasurableSet.inter
      (measurableSet_le measurable_const
        (measurable_const.mul (continuous_abs.measurable.comp (hS_meas r))))
      (Finset.measurableSet_biInter _ fun i _ ↦ measurableSet_lt
        (measurable_const.mul (continuous_abs.measurable.comp (hS_meas i))) measurable_const),
    fun r₁ hr₁ r₂ hr₂ hne ↦ Set.disjoint_left.2 fun ω hω1 hω2 ↦ ?_, ?_⟩
  · rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hlt' : c r₁ * |S r₁ ω| < ε := by
        simpa using Set.mem_iInter₂.1 hω2.2 r₁
          (Finset.mem_Ico.2 ⟨(Finset.mem_Icc.1 (Finset.mem_coe.1 hr₁)).1, hlt⟩)
      exact not_lt_of_ge hω1.1 hlt'
    · have hlt' : c r₂ * |S r₂ ω| < ε := by
        simpa using Set.mem_iInter₂.1 hω1.2 r₂
          (Finset.mem_Ico.2 ⟨(Finset.mem_Icc.1 (Finset.mem_coe.1 hr₂)).1, hgt⟩)
      exact not_lt_of_ge hω2.1 hlt'
  · classical
    ext ω
    simp only [A, Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_iInter, exists_prop]
    refine ⟨fun ⟨k, hk, hge⟩ ↦ ?_, fun ⟨r, hr, hge, _⟩ ↦ ⟨r, hr, hge⟩⟩
    let T : Finset ℕ := (Finset.Icc m n).filter fun i ↦ ε ≤ c i * |S i ω|
    have hTne : T.Nonempty := ⟨k, Finset.mem_filter.2 ⟨hk, hge⟩⟩
    have hr_mem : T.min' hTne ∈ T := Finset.min'_mem T hTne
    refine ⟨T.min' hTne, (Finset.mem_filter.1 hr_mem).1, (Finset.mem_filter.1 hr_mem).2,
      fun i hi ↦ ?_⟩
    by_contra hnot; push Not at hnot
    have hr_Icc := Finset.mem_Icc.1 (Finset.mem_filter.1 hr_mem).1
    rw [Finset.mem_Ico] at hi
    have hle := Finset.min'_le T i (Finset.mem_filter.2 ⟨Finset.mem_Icc.2 ⟨hi.1, by omega⟩, hnot⟩)
    omega

/-- Each first-crossing event `A r` is the preimage of a measurable cylinder in
`Finset.range r → ℝ`. -/
private lemma first_crossing_preimage_measurable {X : ℕ → Ω → ℝ} (c : ℕ → ℝ) (m r : ℕ) (ε : ℝ) :
    ∃ B : Set (Finset.range r → ℝ), MeasurableSet B ∧
      ({ω | ε ≤ c r * |∑ j ∈ Finset.range r, X j ω|} ∩
        ⋂ i ∈ Finset.Ico m r, {ω | c i * |∑ j ∈ Finset.range i, X j ω| < ε}) =
        (fun ω (j : Finset.range r) ↦ X j.1 ω) ⁻¹' B := by
  let B : Set (Finset.range r → ℝ) :=
    {v | ε ≤ c r * |∑ j : Finset.range r, v j|} ∩
      ⋂ i ∈ Finset.Ico m r, {v | c i * |∑ j : Finset.range r, if j.1 < i then v j else 0| < ε}
  refine ⟨B, ?_, ?_⟩
  · refine MeasurableSet.inter
      (measurableSet_le measurable_const (measurable_const.mul
        (continuous_abs.measurable.comp (Finset.measurable_sum _ fun j _ ↦ measurable_pi_apply j))))
      (Finset.measurableSet_biInter _ fun i _ ↦ measurableSet_lt
        (measurable_const.mul (continuous_abs.measurable.comp
          (Finset.measurable_sum _ fun j _ ↦ ?_))) measurable_const)
    by_cases hji : j.1 < i
    · simp only [hji, ↓reduceIte]; exact measurable_pi_apply j
    · simp only [hji, ↓reduceIte]; exact measurable_const
  · ext ω
    simp only [B, Set.mem_preimage, Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq]
    have hsum_r : (∑ j : Finset.range r, X j.1 ω) = ∑ j ∈ Finset.range r, X j ω := by
      rw [Finset.univ_eq_attach, Finset.sum_attach (Finset.range r) (fun j ↦ X j ω)]
    have hsum_i : ∀ i ∈ Finset.Ico m r,
        (∑ j : Finset.range r, if j.1 < i then X j.1 ω else 0) = ∑ j ∈ Finset.range i, X j ω := by
      intro i hi; rw [Finset.mem_Ico] at hi
      rw [Finset.univ_eq_attach,
        Finset.sum_attach (Finset.range r) (fun j ↦ if j < i then X j ω else 0),
        ← Finset.sum_filter]
      congr 1; ext j; simp only [Finset.mem_filter, Finset.mem_range]; omega
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by rwa [hsum_r], fun i hi ↦ by rw [hsum_i i hi]; exact h2 i hi⟩,
      fun ⟨h1, h2⟩ ↦ ⟨by rwa [← hsum_r], fun i hi ↦ by rw [← hsum_i i hi]; exact h2 i hi⟩⟩

/-- Core finite-horizon Hájek–Rényi inequality assuming pointwise measurability of each `X k`. -/
private lemma measureReal_exists_Icc_mul_abs_sum_ge_le_hajekRenyi_of_measurable
    [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ}
    (hMeas : ∀ k, Measurable (X k)) (hIndep : iIndepFun X P)
    (hL2 : ∀ k, MemLp (X k) 2 P) (hMean : ∀ k, ∫ ω, X k ω ∂P = 0)
    {c : ℕ → ℝ} (hc_pos : ∀ k, 0 < c k) (hc_anti : Antitone c)
    {m n : ℕ} (hmn : m ≤ n) {ε : ℝ} (hε : 0 < ε) :
    P.real {ω | ∃ k ∈ Finset.Icc m n, ε ≤ c k * |∑ j ∈ Finset.range k, X j ω|} ≤
      (c m ^ 2 * ∑ j ∈ Finset.range m, variance (X j) P +
        ∑ k ∈ Finset.Ico m n, c (k + 1) ^ 2 * variance (X k) P) / ε ^ 2 := by
  let S : ℕ → Ω → ℝ := fun k ω ↦ ∑ j ∈ Finset.range k, X j ω
  let A : ℕ → Set Ω := fun r ↦
    {ω | ε ≤ c r * |S r ω|} ∩ ⋂ i ∈ Finset.Ico m r, {ω | c i * |S i ω| < ε}
  let Y : Ω → ℝ := fun ω ↦
    (∑ k ∈ Finset.Ico m n, (c k ^ 2 - c (k + 1) ^ 2) * S k ω ^ 2) + c n ^ 2 * S n ω ^ 2
  obtain ⟨hA_meas, hA_disj, hUnion_eq⟩ := first_crossing_partition hMeas c m n ε
  have hS_sq_int : ∀ k, Integrable (fun ω ↦ S k ω ^ 2) P := fun k ↦
    (memLp_finsetSum _ fun j _ ↦ hL2 j).integrable_sq
  have hDiff_nonneg : ∀ k, 0 ≤ c k ^ 2 - c (k + 1) ^ 2 := fun k ↦ by
    have hle : c (k + 1) ≤ c k := hc_anti (Nat.le_succ k)
    nlinarith [hc_pos k, hc_pos (k + 1)]
  have hY_int : Integrable Y P :=
    (integrable_finsetSum _ fun k _ ↦ (hS_sq_int k).const_mul _).add ((hS_sq_int n).const_mul _)
  have hY_nonneg : ∀ ω, 0 ≤ Y ω := fun ω ↦
    add_nonneg (Finset.sum_nonneg fun k _ ↦ mul_nonneg (hDiff_nonneg k) (sq_nonneg _))
      (mul_nonneg (sq_nonneg _) (sq_nonneg _))
  have hA_bound : ∀ r ∈ Finset.Icc m n, ε ^ 2 * P.real (A r) ≤ ∫ ω in A r, Y ω ∂P := by
    intro r hr; rw [Finset.mem_Icc] at hr
    obtain ⟨B, hB_meas, hA_pre⟩ := first_crossing_preimage_measurable (X := X) c m r ε
    have hSq_le : ∀ k, r ≤ k → ∫ ω in A r, S r ω ^ 2 ∂P ≤ ∫ ω in A r, S k ω ^ 2 ∂P := fun k hrk ↦
      setIntegral_sq_sum_range_le_of_measurable hMeas hIndep hL2 hMean hrk hB_meas hA_pre
    have hTail_int : IntegrableOn
        (fun ω ↦ ∑ k ∈ Finset.Ico r n, (c k ^ 2 - c (k + 1) ^ 2) * S k ω ^ 2) (A r) P :=
      integrable_finsetSum _ fun k _ ↦ ((hS_sq_int k).const_mul _).integrableOn
    have hsum_le : (∑ k ∈ Finset.Ico r n, (c k ^ 2 - c (k + 1) ^ 2)) *
          ∫ ω in A r, S r ω ^ 2 ∂P ≤
        ∑ k ∈ Finset.Ico r n, ∫ ω in A r, (c k ^ 2 - c (k + 1) ^ 2) * S k ω ^ 2 ∂P := by
      rw [Finset.sum_mul]
      exact Finset.sum_le_sum fun k hk ↦ by
        rw [integral_const_mul]
        exact mul_le_mul_of_nonneg_left (hSq_le k (Finset.mem_Ico.1 hk).1) (hDiff_nonneg k)
    calc ε ^ 2 * P.real (A r)
        = ∫ _ in A r, ε ^ 2 ∂P := by rw [setIntegral_const, smul_eq_mul, mul_comm]
      _ ≤ ∫ ω in A r, c r ^ 2 * S r ω ^ 2 ∂P :=
          setIntegral_mono_on (integrableOn_const (by simp))
            ((hS_sq_int r).const_mul _).integrableOn (hA_meas r) fun ω hω ↦ by
              have h1 : ε ≤ c r * |S r ω| := hω.1
              simpa [mul_pow, sq_abs] using (show ε ^ 2 ≤ (c r * |S r ω|) ^ 2 by nlinarith [hε])
      _ = ((∑ k ∈ Finset.Ico r n, (c k ^ 2 - c (k + 1) ^ 2)) + c n ^ 2) *
            ∫ ω in A r, S r ω ^ 2 ∂P := by
          rw [integral_const_mul, sum_Ico_sq_sub_succ_add c hr.2]
      _ = (∑ k ∈ Finset.Ico r n, (c k ^ 2 - c (k + 1) ^ 2)) * ∫ ω in A r, S r ω ^ 2 ∂P +
            c n ^ 2 * ∫ ω in A r, S r ω ^ 2 ∂P := add_mul _ _ _
      _ ≤ (∑ k ∈ Finset.Ico r n, ∫ ω in A r, (c k ^ 2 - c (k + 1) ^ 2) * S k ω ^ 2 ∂P) +
            c n ^ 2 * ∫ ω in A r, S n ω ^ 2 ∂P :=
          add_le_add hsum_le (mul_le_mul_of_nonneg_left (hSq_le n hr.2) (sq_nonneg _))
      _ = ∫ ω in A r, ((∑ k ∈ Finset.Ico r n, (c k ^ 2 - c (k + 1) ^ 2) * S k ω ^ 2) +
            c n ^ 2 * S n ω ^ 2) ∂P := by
          rw [integral_add hTail_int ((hS_sq_int n).const_mul _).integrableOn,
            integral_finsetSum _ fun k _ ↦ ((hS_sq_int k).const_mul _).integrableOn,
            integral_const_mul]
      _ ≤ ∫ ω in A r, Y ω ∂P :=
          setIntegral_mono_on (hTail_int.add ((hS_sq_int n).const_mul _).integrableOn)
            hY_int.integrableOn (hA_meas r) fun ω _ ↦ by
              change _ + c n ^ 2 * S n ω ^ 2 ≤
                (∑ k ∈ Finset.Ico m n, (c k ^ 2 - c (k + 1) ^ 2) * S k ω ^ 2) + c n ^ 2 * S n ω ^ 2
              rw [← Finset.sum_Ico_consecutive _ hr.1 hr.2]
              linarith [Finset.sum_nonneg (s := Finset.Ico m r) fun k _ ↦
                mul_nonneg (hDiff_nonneg k) (sq_nonneg (S k ω))]
  refine (le_div_iff₀ (sq_pos_of_pos hε)).2 ?_
  rw [mul_comm, hUnion_eq, measureReal_biUnion_finset hA_disj (fun r _ ↦ hA_meas r), Finset.mul_sum]
  calc ∑ r ∈ Finset.Icc m n, ε ^ 2 * P.real (A r)
      ≤ ∑ r ∈ Finset.Icc m n, ∫ ω in A r, Y ω ∂P := Finset.sum_le_sum hA_bound
    _ = ∫ ω in ⋃ r ∈ Finset.Icc m n, A r, Y ω ∂P :=
        (integral_biUnion_finset (Finset.Icc m n) (fun r _ ↦ hA_meas r) hA_disj
          (fun r _ ↦ hY_int.integrableOn)).symm
    _ ≤ ∫ ω, Y ω ∂P := setIntegral_le_integral hY_int (Eventually.of_forall hY_nonneg)
    _ = c m ^ 2 * ∑ j ∈ Finset.range m, variance (X j) P +
          ∑ k ∈ Finset.Ico m n, c (k + 1) ^ 2 * variance (X k) P := by
        change ∫ ω, ((∑ k ∈ Finset.Ico m n, (c k ^ 2 - c (k + 1) ^ 2) * S k ω ^ 2) +
            c n ^ 2 * S n ω ^ 2) ∂P = _
        rw [integral_add (integrable_finsetSum _ fun k _ ↦ (hS_sq_int k).const_mul _)
              ((hS_sq_int n).const_mul _),
            integral_finsetSum _ fun k _ ↦ (hS_sq_int k).const_mul _,
            integral_const_mul, integral_sq_sum_range_eq_sum_variance hIndep hL2 hMean n,
            Finset.sum_congr rfl fun k _ ↦ by
              rw [integral_const_mul, integral_sq_sum_range_eq_sum_variance hIndep hL2 hMean k]]
        exact abel_sum_sq_range c (fun j ↦ variance (X j) P) hmn

end Helpers

section HajekRenyi

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}

/-- **Finite-horizon Hájek–Rényi maximal inequality** (`P.real` form):
for independent mean-zero `L²(P)` random variables `X : ℕ → Ω → ℝ`, positive nonincreasing weights
`c : ℕ → ℝ`, indices `m ≤ n`, and threshold `ε > 0`, the probability that
`c k * |∑ j ∈ range k, X j ω| ≥ ε` for some `k ∈ Icc m n` is bounded above by
`(c m ^ 2 * ∑ j ∈ range m, Var[X j; P] + ∑ k ∈ Ico m n, c (k + 1) ^ 2 * Var[X k; P]) / ε ^ 2`. -/
theorem measureReal_exists_Icc_mul_abs_sum_ge_le_hajekRenyi [IsProbabilityMeasure P]
    {X : ℕ → Ω → ℝ} (hIndep : iIndepFun X P)
    (hL2 : ∀ k, MemLp (X k) 2 P) (hMean : ∀ k, ∫ ω, X k ω ∂P = 0)
    {c : ℕ → ℝ} (hc_pos : ∀ k, 0 < c k) (hc_anti : Antitone c)
    {m n : ℕ} (hmn : m ≤ n) {ε : ℝ} (hε : 0 < ε) :
    P.real {ω | ∃ k ∈ Finset.Icc m n, ε ≤ c k * |∑ j ∈ Finset.range k, X j ω|} ≤
      (c m ^ 2 * ∑ j ∈ Finset.range m, variance (X j) P +
        ∑ k ∈ Finset.Ico m n, c (k + 1) ^ 2 * variance (X k) P) / ε ^ 2 := by
  let Y : ℕ → Ω → ℝ := fun k ↦ (hL2 k).aemeasurable.mk (X k)
  have hY_meas : ∀ k, Measurable (Y k) := fun k ↦ (hL2 k).aemeasurable.measurable_mk
  have hXY_ae : ∀ k, X k =ᵐ[P] Y k := fun k ↦ (hL2 k).aemeasurable.ae_eq_mk
  have hY_var : ∀ k, variance (Y k) P = variance (X k) P := fun k ↦
    variance_congr (hXY_ae k).symm
  have hSet_ae :
      ({ω | ∃ k ∈ Finset.Icc m n, ε ≤ c k * |∑ j ∈ Finset.range k, X j ω|} : Set Ω) =ᵐ[P]
        {ω | ∃ k ∈ Finset.Icc m n, ε ≤ c k * |∑ j ∈ Finset.range k, Y j ω|} := by
    filter_upwards [(ae_ball_iff (Finset.countable_toSet (Finset.range n))).2 fun j _ ↦
      hXY_ae j] with ω hω
    refine exists_congr fun k ↦ and_congr_right fun hk ↦ ?_
    rw [Finset.sum_congr rfl fun j hj ↦
      hω j (Finset.mem_range.2 (lt_of_lt_of_le (Finset.mem_range.1 hj) (Finset.mem_Icc.1 hk).2))]
  rw [measureReal_congr hSet_ae]
  simpa [hY_var] using measureReal_exists_Icc_mul_abs_sum_ge_le_hajekRenyi_of_measurable
    hY_meas ((iIndepFun_congr hXY_ae).1 hIndep) (fun k ↦ (hL2 k).ae_eq (hXY_ae k))
    (fun k ↦ by rw [← integral_congr_ae (hXY_ae k), hMean k]) hc_pos hc_anti hmn hε

/-- **Finite-horizon Hájek–Rényi maximal inequality** (`ℝ≥0∞` measure form):
for independent mean-zero `L²(P)` random variables `X : ℕ → Ω → ℝ`, positive nonincreasing weights
`c : ℕ → ℝ`, indices `m ≤ n`, and threshold `ε > 0`, the `P`-measure that
`c k * |∑ j ∈ range k, X j ω| ≥ ε` for some `k ∈ Icc m n` is bounded above by `ENNReal.ofReal` of
`(c m ^ 2 * ∑ j ∈ range m, Var[X j; P] + ∑ k ∈ Ico m n, c (k + 1) ^ 2 * Var[X k; P]) / ε ^ 2`. -/
theorem measure_exists_Icc_mul_abs_sum_ge_le_hajekRenyi [IsProbabilityMeasure P]
    {X : ℕ → Ω → ℝ} (hIndep : iIndepFun X P)
    (hL2 : ∀ k, MemLp (X k) 2 P) (hMean : ∀ k, ∫ ω, X k ω ∂P = 0)
    {c : ℕ → ℝ} (hc_pos : ∀ k, 0 < c k) (hc_anti : Antitone c)
    {m n : ℕ} (hmn : m ≤ n) {ε : ℝ} (hε : 0 < ε) :
    P {ω | ∃ k ∈ Finset.Icc m n, ε ≤ c k * |∑ j ∈ Finset.range k, X j ω|} ≤
      ENNReal.ofReal
        ((c m ^ 2 * ∑ j ∈ Finset.range m, variance (X j) P +
          ∑ k ∈ Finset.Ico m n, c (k + 1) ^ 2 * variance (X k) P) / ε ^ 2) := by
  rw [← ENNReal.ofReal_toReal (measure_ne_top P _)]
  exact ENNReal.ofReal_le_ofReal
    (measureReal_exists_Icc_mul_abs_sum_ge_le_hajekRenyi hIndep hL2 hMean hc_pos hc_anti hmn hε)

/-- **Infinite-horizon Hájek–Rényi maximal inequality**:
for independent mean-zero `L²(P)` random variables `X : ℕ → Ω → ℝ`, positive nonincreasing weights
`c : ℕ → ℝ` satisfying `Summable (fun k ↦ c (k + 1) ^ 2 * Var[X k; P])`, index `m : ℕ`, and
threshold `ε > 0`, the probability that `c k * |∑ j ∈ range k, X j ω| ≥ ε` for some `k ≥ m` is at
most `(c m ^ 2 * ∑ j ∈ range m, Var[X j; P] + ∑' k, c (m + k + 1) ^ 2 * Var[X (m + k); P])`
divided by `ε ^ 2`. -/
theorem measureReal_exists_ge_mul_abs_sum_ge_le_hajekRenyi [IsProbabilityMeasure P]
    {X : ℕ → Ω → ℝ} (hIndep : iIndepFun X P)
    (hL2 : ∀ k, MemLp (X k) 2 P) (hMean : ∀ k, ∫ ω, X k ω ∂P = 0)
    {c : ℕ → ℝ} (hc_pos : ∀ k, 0 < c k) (hc_anti : Antitone c)
    (hSum : Summable fun k ↦ c (k + 1) ^ 2 * variance (X k) P)
    (m : ℕ) {ε : ℝ} (hε : 0 < ε) :
    P.real {ω | ∃ k ≥ m, ε ≤ c k * |∑ j ∈ Finset.range k, X j ω|} ≤
      (c m ^ 2 * ∑ j ∈ Finset.range m, variance (X j) P +
        ∑' k : ℕ, c (m + k + 1) ^ 2 * variance (X (m + k)) P) / ε ^ 2 := by
  let E : ℕ → Set Ω := fun d ↦
    {ω | ∃ k ∈ Finset.Icc m (m + d), ε ≤ c k * |∑ j ∈ Finset.range k, X j ω|}
  have hE_mono : Monotone E := fun d₁ d₂ hd ω ⟨k, hk, hge⟩ ↦
    ⟨k, Finset.mem_Icc.2 ⟨(Finset.mem_Icc.1 hk).1,
      le_trans (Finset.mem_Icc.1 hk).2 (Nat.add_le_add_left hd m)⟩, hge⟩
  have hShift_sum : Summable fun k : ℕ ↦ c (m + k + 1) ^ 2 * variance (X (m + k)) P :=
    ((summable_nat_add_iff (f := fun k ↦ c (k + 1) ^ 2 * variance (X k) P) m).2 hSum).congr
      fun k ↦ by ring_nf
  have hTendsto_real : Tendsto (fun d ↦ P.real (E d)) atTop (𝓝 (P.real (⋃ d, E d))) :=
    (ENNReal.continuousAt_toReal (measure_ne_top P (⋃ d, E d))).tendsto.comp
      (tendsto_measure_iUnion_atTop hE_mono)
  rw [show {ω | ∃ k ≥ m, ε ≤ c k * |∑ j ∈ Finset.range k, X j ω|} = ⋃ d : ℕ, E d by
    ext ω; simp only [E, Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_Icc]
    exact ⟨fun ⟨k, hmk, hge⟩ ↦ ⟨k - m, k, ⟨hmk, by omega⟩, hge⟩,
      fun ⟨_, k, ⟨hmk, _⟩, hge⟩ ↦ ⟨k, hmk, hge⟩⟩]
  refine le_of_tendsto hTendsto_real (Eventually.of_forall fun d ↦ ?_)
  refine le_trans (measureReal_exists_Icc_mul_abs_sum_ge_le_hajekRenyi
    hIndep hL2 hMean hc_pos hc_anti (Nat.le_add_right m d) hε) ?_
  gcongr; rw [Finset.sum_Ico_eq_sum_range]
  simpa only [Nat.add_sub_cancel_left] using
    hShift_sum.sum_le_tsum (Finset.range d) fun k _ ↦ mul_nonneg (sq_nonneg _) (variance_nonneg _ _)

/-- **Infinite-horizon Hájek–Rényi sample-mean tail inequality for i.i.d. `L²(P)` sequences**:
for i.i.d. real random variables `X : ℕ → Ω → ℝ` with `MemLp (X 0) 2 P`, mean `μ = ∫ ω, X 0 ω ∂P`,
and variance `Var[X 0; P]`, for every `1 ≤ m` and `ε > 0`, the probability that
`|(∑ j ∈ range k, X j ω) / (k : ℝ) - μ| ≥ ε` for some `k ≥ m` is at most
`(Var[X 0; P] / ε ^ 2) * ((m : ℝ)⁻¹ + ∑' k : ℕ, ((m + 1 + k : ℕ) : ℝ)⁻¹ ^ 2)`. -/
theorem measureReal_exists_ge_abs_mean_sub_ge_le_hajekRenyi [IsProbabilityMeasure P]
    {X : ℕ → Ω → ℝ} (hIndep : iIndepFun X P)
    (hIdent : ∀ k, IdentDistrib (X k) (X 0) P P) (hL2 : MemLp (X 0) 2 P)
    {m : ℕ} (hm : 1 ≤ m) {ε : ℝ} (hε : 0 < ε) :
    P.real {ω | ∃ k ≥ m,
        ε ≤ |(∑ j ∈ Finset.range k, X j ω) / (k : ℝ) - ∫ ω', X 0 ω' ∂P|} ≤
      (variance (X 0) P / ε ^ 2) *
        ((m : ℝ)⁻¹ + ∑' k : ℕ, ((m + 1 + k : ℕ) : ℝ)⁻¹ ^ 2) := by
  set μ : ℝ := ∫ ω', X 0 ω' ∂P
  set Z : ℕ → Ω → ℝ := fun k ω ↦ X k ω - μ
  have hZ_indep : iIndepFun Z P :=
    hIndep.comp (fun _ x ↦ x - μ) fun _ ↦ measurable_id.sub measurable_const
  have hX_L2 : ∀ k, MemLp (X k) 2 P := fun k ↦ (hIdent k).symm.memLp_snd hL2
  have hZ_mean : ∀ k, ∫ ω, Z k ω ∂P = 0 := fun k ↦ by
    change ∫ ω, (X k ω - μ) ∂P = 0
    rw [integral_sub ((hX_L2 k).integrable one_le_two) (integrable_const μ),
      integral_const, probReal_univ, one_smul, (hIdent k).integral_eq, sub_self]
  have hZ_var : ∀ k, variance (Z k) P = variance (X 0) P := fun k ↦ by
    change variance (fun ω ↦ X k ω - μ) P = variance (X 0) P
    rw [variance_sub_const (hX_L2 k).aestronglyMeasurable μ, (hIdent k).variance_eq]
  have hSum_c : Summable fun k ↦ invPosWeight (k + 1) ^ 2 * variance (Z k) P := by
    have h1 : Summable fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ)⁻¹ ^ 2 :=
      ((summable_nat_add_iff (f := fun k : ℕ ↦ ((k : ℝ) ^ 2)⁻¹) 1).2
        (Real.summable_nat_pow_inv.2 one_lt_two)).congr fun k ↦ by simp [inv_pow]
    exact (h1.mul_right (variance (X 0) P)).congr fun k ↦ by
      rw [invPosWeight_of_ne_zero (Nat.succ_ne_zero k), hZ_var k]
  have hSet_eq :
      {ω | ∃ k ≥ m, ε ≤ |(∑ j ∈ Finset.range k, X j ω) / (k : ℝ) - μ|} =
        {ω | ∃ k ≥ m, ε ≤ invPosWeight k * |∑ j ∈ Finset.range k, Z j ω|} := by
    ext ω; simp only [Set.mem_ofPred_eq]
    refine exists_congr fun k ↦ and_congr_right fun hmk ↦ ?_
    have hk_pos : 0 < k := lt_of_lt_of_le (Nat.pos_of_ne_zero (by omega)) hmk
    have hinv_pos : (0 : ℝ) < (k : ℝ)⁻¹ := inv_pos.2 (Nat.cast_pos.2 hk_pos)
    rw [show |(∑ j ∈ Finset.range k, X j ω) / (k : ℝ) - μ| =
        invPosWeight k * |∑ j ∈ Finset.range k, Z j ω| by
      rw [invPosWeight_of_ne_zero hk_pos.ne',
        show ∑ j ∈ Finset.range k, Z j ω = (∑ j ∈ Finset.range k, X j ω) - (k : ℝ) * μ by
          simp only [Z, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul],
        ← abs_of_pos hinv_pos, ← abs_mul]
      congr 1; field_simp [Nat.cast_ne_zero.2 hk_pos.ne']]
  rw [hSet_eq]
  refine le_trans (measureReal_exists_ge_mul_abs_sum_ge_le_hajekRenyi
    hZ_indep (fun k ↦ (hX_L2 k).sub (memLp_const μ)) hZ_mean
    invPosWeight_pos invPosWeight_anti hSum_c m hε) (le_of_eq ?_)
  have hm_ne : m ≠ 0 := by omega
  have hfirst : invPosWeight m ^ 2 * ∑ j ∈ Finset.range m, variance (Z j) P =
      variance (X 0) P * (m : ℝ)⁻¹ := by
    simp only [hZ_var, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      invPosWeight_of_ne_zero hm_ne]
    field_simp [Nat.cast_ne_zero.2 hm_ne]
  have htsum : (∑' k : ℕ, invPosWeight (m + k + 1) ^ 2 * variance (Z (m + k)) P) =
      variance (X 0) P * ∑' k : ℕ, ((m + 1 + k : ℕ) : ℝ)⁻¹ ^ 2 := by
    rw [← tsum_mul_left]
    refine tsum_congr fun k ↦ ?_
    rw [invPosWeight_of_ne_zero (Nat.add_one_ne_zero _), show m + k + 1 = m + 1 + k by omega,
      hZ_var, mul_comm]
  rw [hfirst, htsum]; ring

/-- **Complementary high-probability simultaneous sample-mean bound for i.i.d. `L²(P)` sequences**:
for i.i.d. real random variables `X : ℕ → Ω → ℝ` with `MemLp (X 0) 2 P`, mean `μ = ∫ ω, X 0 ω ∂P`,
and variance `Var[X 0; P]`, for every `1 ≤ m` and `ε > 0`, the probability that
`|(∑ j ∈ range k, X j ω) / (k : ℝ) - μ| < ε` for all `k ≥ m` is at least
`1 - (Var[X 0; P] / ε ^ 2) * ((m : ℝ)⁻¹ + ∑' k : ℕ, ((m + 1 + k : ℕ) : ℝ)⁻¹ ^ 2)`. -/
theorem one_sub_le_measureReal_forall_ge_abs_mean_sub_lt_hajekRenyi [IsProbabilityMeasure P]
    {X : ℕ → Ω → ℝ} (hIndep : iIndepFun X P)
    (hIdent : ∀ k, IdentDistrib (X k) (X 0) P P) (hL2 : MemLp (X 0) 2 P)
    {m : ℕ} (hm : 1 ≤ m) {ε : ℝ} (hε : 0 < ε) :
    1 - (variance (X 0) P / ε ^ 2) *
        ((m : ℝ)⁻¹ + ∑' k : ℕ, ((m + 1 + k : ℕ) : ℝ)⁻¹ ^ 2) ≤
      P.real {ω | ∀ k ≥ m,
        |(∑ j ∈ Finset.range k, X j ω) / (k : ℝ) - ∫ ω', X 0 ω' ∂P| < ε} := by
  set μ : ℝ := ∫ ω', X 0 ω' ∂P
  set E : Set Ω := {ω | ∃ k ≥ m, ε ≤ |(∑ j ∈ Finset.range k, X j ω) / (k : ℝ) - μ|}
  have hE_null : NullMeasurableSet E P := by
    rw [show E = ⋃ k : ℕ, ⋃ (_ : m ≤ k),
        {ω | ε ≤ |(∑ j ∈ Finset.range k, X j ω) / (k : ℝ) - μ|} by ext ω; simp [E]]
    exact NullMeasurableSet.iUnion fun k ↦ NullMeasurableSet.iUnion fun _ ↦
      (continuous_abs.measurable.comp_aemeasurable
        (((Finset.aemeasurable_fun_sum _ fun j _ ↦
          ((hIdent j).symm.memLp_snd hL2).aemeasurable).div_const (k : ℝ)).sub_const μ)
        ).nullMeasurableSet_preimage measurableSet_Ici
  rw [show {ω | ∀ k ≥ m, |(∑ j ∈ Finset.range k, X j ω) / (k : ℝ) - μ| < ε} = Eᶜ by
    ext ω; simp [E], probReal_compl_eq_one_sub₀ hE_null]
  linarith [measureReal_exists_ge_abs_mean_sub_ge_le_hajekRenyi hIndep hIdent hL2 hm hε]

end HajekRenyi

section Sharpness

/-- **Sharpness and nontriviality witness for the Hájek–Rényi inequality**:
on the infinite Rademacher product space `(ℕ → ℝ, P)`, the coordinate projections `X k ω = ω k`
are independent, mean-zero, unit-variance `L²(P)` random variables attaining equality for
`m = n = 1`, `c _ = 1`, `ε = 1` (recovering Chebyshev equality on `±1`) and yielding a strictly
nontrivial (`< 1`) multi-step bound (`5 / 16 < 1` for `m = 1`, `n = 2`, `ε = 2`). -/
theorem exists_nontrivial_hajekRenyi_sharp :
    ∃ (P : Measure (ℕ → ℝ)) (X : ℕ → (ℕ → ℝ) → ℝ),
      IsProbabilityMeasure P ∧ iIndepFun X P ∧ (∀ k, MemLp (X k) 2 P) ∧
      (∀ k, ∫ ω, X k ω ∂P = 0) ∧ (∀ k, variance (X k) P = 1) ∧
      P.real {ω | ∃ k ∈ Finset.Icc 1 1, (1 : ℝ) ≤ 1 * |∑ j ∈ Finset.range k, X j ω|} =
        ((1 : ℝ) ^ 2 * ∑ j ∈ Finset.range 1, variance (X j) P +
          ∑ k ∈ Finset.Ico 1 1, (1 : ℝ) ^ 2 * variance (X k) P) / (1 : ℝ) ^ 2 ∧
      P.real {ω | ∃ k ∈ Finset.Icc (1 : ℕ) 2,
          (2 : ℝ) ≤ (k : ℝ)⁻¹ * |∑ j ∈ Finset.range k, X j ω|} ≤
        ((1 : ℝ) ^ 2 * ∑ j ∈ Finset.range 1, variance (X j) P +
          ∑ k ∈ Finset.Ico 1 2, (((k + 1 : ℕ) : ℝ)⁻¹) ^ 2 * variance (X k) P) / (2 : ℝ) ^ 2 ∧
      ((1 : ℝ) ^ 2 * ∑ j ∈ Finset.range 1, variance (X j) P +
        ∑ k ∈ Finset.Ico 1 2, (((k + 1 : ℕ) : ℝ)⁻¹) ^ 2 * variance (X k) P) / (2 : ℝ) ^ 2 < 1 := by
  let half : unitInterval := ⟨(1 / 2 : ℝ), by norm_num, by norm_num⟩
  let ν : Measure ℝ := bernoulliMeasure (1 : ℝ) (-1 : ℝ) half
  let P : Measure (ℕ → ℝ) := Measure.infinitePi fun _ : ℕ ↦ ν
  let X : ℕ → (ℕ → ℝ) → ℝ := fun k ω ↦ ω k
  have hX_mp : ∀ k, MeasurePreserving (X k) P ν := measurePreserving_eval_infinitePi _
  have hval : (half : ℝ) = 1 / 2 := rfl
  have hν_mean : ∫ x, x ∂ν = 0 := by
    rw [integral_bernoulliMeasure]; simp only [hval, smul_eq_mul]; norm_num
  have hν_var : variance id ν = 1 := by
    rw [variance_eq_integral measurable_id.aemeasurable]; simp only [id_eq, hν_mean, sub_zero]
    rw [integral_bernoulliMeasure]; simp only [hval, smul_eq_mul]; norm_num
  have hX_indep : iIndepFun X P :=
    iIndepFun_infinitePi (P := fun _ : ℕ ↦ ν) (X := fun _ x ↦ x) fun _ ↦ measurable_id
  have hX_L2 : ∀ k, MemLp (X k) 2 P := fun k ↦
    ((memLp_two_iff_integrable_sq aestronglyMeasurable_id).2
      (integrable_bernoulliMeasure (1 : ℝ) (-1 : ℝ) half fun x ↦ x ^ 2)).comp_measurePreserving
      (hX_mp k)
  have hX_mean : ∀ k, ∫ ω, X k ω ∂P = 0 := fun k ↦ by
    have hmap := integral_map (measurable_pi_apply k).aemeasurable aestronglyMeasurable_id (μ := P)
    rw [(hX_mp k).map_eq] at hmap; simpa [X, id_eq, hν_mean] using hmap.symm
  have hX_var : ∀ k, variance (X k) P = 1 := fun k ↦ by
    simpa [X, hν_var] using (hX_mp k).variance_fun_comp (f := id) measurable_id.aemeasurable
  refine ⟨P, X, inferInstance, hX_indep, hX_L2, hX_mean, hX_var, ?_, ?_, ?_⟩
  · have hS : MeasurableSet ({x : ℝ | (1 : ℝ) ≤ |x|} : Set ℝ) :=
      measurableSet_le measurable_const continuous_abs.measurable
    rw [show {ω | ∃ k ∈ Finset.Icc 1 1, (1 : ℝ) ≤ 1 * |∑ j ∈ Finset.range k, X j ω|} =
        X 0 ⁻¹' {x : ℝ | (1 : ℝ) ≤ |x|} by ext ω; simp,
      measureReal_def, (hX_mp 0).measure_preimage hS.nullMeasurableSet, ← measureReal_def,
      bernoulliMeasure_real_apply_of_mem_of_mem half hS (by simp) (by simp)]
    simp [hX_var]
  · have hbd := measureReal_exists_Icc_mul_abs_sum_ge_le_hajekRenyi hX_indep hX_L2 hX_mean
      invPosWeight_pos invPosWeight_anti (show (1 : ℕ) ≤ 2 by decide) (by norm_num : (0 : ℝ) < 2)
    rw [show {ω | ∃ k ∈ Finset.Icc (1 : ℕ) 2,
          (2 : ℝ) ≤ (k : ℝ)⁻¹ * |∑ j ∈ Finset.range k, X j ω|} =
        {ω | ∃ k ∈ Finset.Icc (1 : ℕ) 2,
          (2 : ℝ) ≤ invPosWeight k * |∑ j ∈ Finset.range k, X j ω|} by
      ext ω; simp only [Set.mem_ofPred_eq]
      refine exists_congr fun k ↦ and_congr_right fun hk ↦ ?_
      rw [invPosWeight_of_ne_zero (by have := (Finset.mem_Icc.1 hk).1; omega)]]
    simpa [invPosWeight_of_ne_zero] using hbd
  · simp [hX_var]; norm_num

end Sharpness

end ProbabilityTheory
