/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Meta.Megatheorem
public import PaperLib.Probability.GenericChaining.PartitionNorm

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Function.LpSeminorm.ChebyshevMarkov
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Function.LpSpace.Basic
import Mathlib.MeasureTheory.Measure.Real

/-!
# Latała's Gaussian Chaos Moment and Tail Inequalities

Canonical higher-order Gaussian chaos moment inequality (Latała 2006), its `L^2` and exponential
tail `@[megatheorem_corollary]` consequences, and base cases and sharpness (under standard Lean
axioms)
counterexamples.

## Main declarations

- **Canonical megatheorem**: `ProbabilityTheory.latala_gaussian_chaos_moments_le`: for `q ≥ 2`,
  there exists `L_q > 0` bounding `‖decoupledGaussianChaos a‖_{L^p}` for all `p ≥ 2` by
  `L_q * ∑ P, p ^ (|P| / 2) * tensorPartitionNorm a P`.
- **`@[megatheorem_corollary]` consequences**:
  - `ProbabilityTheory.latala_gaussian_chaos_l2_le`: `L^2` moment specialization (`p = 2`).
  - `ProbabilityTheory.latala_gaussian_chaos_abs_tail_le`: exponential tail bound for `u ≥ 0`
    via Markov's inequality at `p = max 2 u`.
- **Base cases and sharpness (under standard Lean axioms)**:
  - `ProbabilityTheory.latala_gaussian_chaos_moments_two_base`: `q = 2` base case (`L_2 = 16`).
  - `ProbabilityTheory.latala_gaussian_chaos_abs_tail_two_base`: `q = 2` exponential tail bound
    (`K_2 = 64 * exp 1`).
  - `ProbabilityTheory.latala_gaussian_chaos_moments_degenerate`: zero-tensor (`a = 0`) and
    empty-coordinate (`∃ r, n r = 0`) base cases.
  - `ProbabilityTheory.not_latala_gaussian_chaos_without_independence`: sharpness counterexample
    showing that coupled standard Gaussian vectors `g 0 = g 1 ~ N(0, I_m)` with `a = I_m` violate
    any universal constant `L` at `p = 2` as `m → ∞`.
-/

@[expose] public section

open Filter MeasureTheory Metric ProbabilityTheory Real Set
open scoped BigOperators ENNReal Matrix Matrix.Norms.L2Operator NNReal

namespace ProbabilityTheory

private lemma one_half_lt_log_two : (1 / 2 : ℝ) < Real.log 2 := by
  rw [Real.lt_log_iff_exp_lt zero_lt_two]
  have hsq : Real.exp (1 / 2) ^ 2 < 2 ^ 2 := by
    rw [← Real.exp_nat_mul]
    norm_num
    exact Real.exp_one_lt_d9.trans (by norm_num)
  nlinarith [Real.exp_pos (1 / 2 : ℝ)]

private lemma abs_tail_le_of_moments_le {q : ℕ} (hq : 2 ≤ q) {L_q : ℝ} (hL_pos : 0 < L_q)
    (hMom : ∀ (n : Fin q → ℕ) (a : TensorCoord n → ℝ) (p : ℝ), 2 ≤ p →
      MemLp (fun g ↦ decoupledGaussianChaos a g) (ENNReal.ofReal p)
          (Measure.pi fun r : Fin q ↦ Measure.pi fun _ : Fin (n r) ↦ gaussianReal 0 1) ∧
        (eLpNorm (fun g ↦ decoupledGaussianChaos a g) (ENNReal.ofReal p)
            (Measure.pi fun r : Fin q ↦
              Measure.pi fun _ : Fin (n r) ↦ gaussianReal 0 1)).toReal ≤
          L_q * ∑ P : Finpartition (Finset.univ : Finset (Fin q)),
            p ^ ((P.parts.card : ℝ) / 2) * tensorPartitionNorm a P)
    (n : Fin q → ℕ) (a : TensorCoord n → ℝ) {u : ℝ} (hu : 0 ≤ u) :
    (Measure.pi fun r : Fin q ↦ Measure.pi fun _ : Fin (n r) ↦ gaussianReal 0 1).real
        {g | ∑ P : Finpartition (Finset.univ : Finset (Fin q)),
            u ^ ((P.parts.card : ℝ) / 2) *
              ((Real.exp 1 * 2 ^ q * L_q) * tensorPartitionNorm a P) <
          |decoupledGaussianChaos a g|} ≤
      2 * Real.exp (-u) := by
  set μ : Measure (∀ r : Fin q, Fin (n r) → ℝ) :=
    Measure.pi fun r : Fin q ↦ Measure.pi fun _ : Fin (n r) ↦ gaussianReal 0 1
  set K_q : ℝ := Real.exp 1 * 2 ^ q * L_q
  set t : ℝ := ∑ P : Finpartition (Finset.univ : Finset (Fin q)),
    u ^ ((P.parts.card : ℝ) / 2) * (K_q * tensorPartitionNorm a P)
  have hK_pos : 0 < K_q := by positivity
  by_cases hu_log : u ≤ Real.log 2
  · have hexp_le : Real.exp u ≤ 2 :=
      (Real.exp_le_exp.mpr hu_log).trans_eq (Real.exp_log zero_lt_two)
    have h1_le : 1 ≤ 2 * Real.exp (-u) := by
      rw [Real.exp_neg]
      have hpos : 0 < Real.exp u := Real.exp_pos u
      rw [← div_eq_mul_inv, one_le_div hpos]
      exact hexp_le
    exact (measureReal_mono (Set.subset_univ _)).trans (by simpa [measureReal_def] using h1_le)
  · have hu_gt_log : Real.log 2 < u := lt_of_not_ge hu_log
    have hu_half : (1 / 2 : ℝ) < u := one_half_lt_log_two.trans hu_gt_log
    have hu_pos : 0 < u := by linarith
    have hq1 : 1 ≤ q := by omega
    have ht_nn : 0 ≤ t := Finset.sum_nonneg fun P _ ↦
      mul_nonneg (Real.rpow_nonneg hu _) (mul_nonneg hK_pos.le (tensorPartitionNorm_nonneg hq1 a P))
    rcases eq_or_lt_of_le ht_nn with ht0 | ht_pos
    · have ha0 : a = 0 := by
        have hterm0 := (Finset.sum_eq_zero_iff_of_nonneg fun P _ ↦
          mul_nonneg (Real.rpow_nonneg hu _)
            (mul_nonneg hK_pos.le (tensorPartitionNorm_nonneg hq1 a P))).mp ht0.symm
        let P₀ : Finpartition (Finset.univ : Finset (Fin q)) :=
          Finpartition.indiscrete (Finset.univ_nonempty_iff.mpr ⟨⟨0, hq1⟩⟩).ne_empty
        have hP₀ := hterm0 P₀ (Finset.mem_univ P₀)
        have hpow_pos : 0 < u ^ ((P₀.parts.card : ℝ) / 2) := Real.rpow_pos_of_pos hu_pos _
        rcases mul_eq_zero.mp hP₀ with h1 | h2
        · exact absurd h1 hpow_pos.ne'
        · rcases mul_eq_zero.mp h2 with hK0 | hnorm0
          · exact absurd hK0 hK_pos.ne'
          · exact tensorPartitionNorm_eq_zero_iff.mp hnorm0
      subst ha0
      simp only [decoupledGaussianChaos_zero, abs_zero]
      have hempty : {g : ∀ r : Fin q, Fin (n r) → ℝ | t < 0} = ∅ := by
        ext g
        simp [ht0.symm]
      rw [hempty, measureReal_empty]
      positivity
    · set p : ℝ := max 2 u
      have hp2 : 2 ≤ p := le_max_left 2 u
      have hup : u ≤ p := le_max_right 2 u
      have hp_pos : 0 < p := by linarith
      have hp_le_4u : p ≤ 4 * u := max_le (by linarith) (by linarith)
      obtain ⟨hmem, heLp⟩ := hMom n a p hp2
      have heLp_le : (eLpNorm (fun g ↦ decoupledGaussianChaos a g) (ENNReal.ofReal p) μ).toReal ≤
          t / Real.exp 1 := by
        have hsum_le : ∑ P : Finpartition (Finset.univ : Finset (Fin q)),
              p ^ ((P.parts.card : ℝ) / 2) * tensorPartitionNorm a P ≤
            ∑ P : Finpartition (Finset.univ : Finset (Fin q)),
              2 ^ q * u ^ ((P.parts.card : ℝ) / 2) * tensorPartitionNorm a P := by
          refine Finset.sum_le_sum fun P _ ↦ ?_
          refine mul_le_mul_of_nonneg_right ?_ (tensorPartitionNorm_nonneg hq1 a P)
          have hPcard : P.parts.card ≤ q := P.card_parts_le_card.trans_eq (Finset.card_fin q)
          have hpow1 : p ^ ((P.parts.card : ℝ) / 2) ≤
              (4 : ℝ) ^ ((P.parts.card : ℝ) / 2) * u ^ ((P.parts.card : ℝ) / 2) := by
            rw [← Real.mul_rpow (by norm_num) hu_pos.le]
            exact Real.rpow_le_rpow hp_pos.le hp_le_4u (by positivity)
          have hpow2 : (4 : ℝ) ^ ((P.parts.card : ℝ) / 2) ≤ (2 : ℝ) ^ q := by
            have h4 : (4 : ℝ) ^ ((P.parts.card : ℝ) / 2) = (2 : ℝ) ^ P.parts.card := by
              rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) by norm_num, ← Real.rpow_mul zero_le_two,
                mul_div_cancel₀ _ two_ne_zero, Real.rpow_natCast]
            rw [h4]
            exact pow_le_pow_right₀ one_le_two hPcard
          exact hpow1.trans (mul_le_mul_of_nonneg_right hpow2 (Real.rpow_nonneg hu_pos.le _))
        calc (eLpNorm (fun g ↦ decoupledGaussianChaos a g) (ENNReal.ofReal p) μ).toReal
            ≤ L_q * ∑ P : Finpartition (Finset.univ : Finset (Fin q)),
                p ^ ((P.parts.card : ℝ) / 2) * tensorPartitionNorm a P := heLp
          _ ≤ L_q * ∑ P : Finpartition (Finset.univ : Finset (Fin q)),
                2 ^ q * u ^ ((P.parts.card : ℝ) / 2) * tensorPartitionNorm a P :=
              mul_le_mul_of_nonneg_left hsum_le hL_pos.le
          _ = t / Real.exp 1 := by
              dsimp only [t, K_q]
              rw [Finset.sum_div, Finset.mul_sum]
              refine Finset.sum_congr rfl fun P _ ↦ ?_
              have hexp0 : Real.exp 1 ≠ 0 := (Real.exp_pos 1).ne'
              field_simp [hexp0]
      have hp_ne0 : ENNReal.ofReal p ≠ 0 := ENNReal.ofReal_ne_zero_iff.mpr hp_pos
      have hp_ne_top : ENNReal.ofReal p ≠ ⊤ := ENNReal.ofReal_ne_top
      have hsub : {g : ∀ r : Fin q, Fin (n r) → ℝ | t < |decoupledGaussianChaos a g|} ⊆
          {g : ∀ r : Fin q, Fin (n r) → ℝ |
            ENNReal.ofReal t ≤ ‖decoupledGaussianChaos a g‖ₑ} := by
        intro g hg
        rw [Set.mem_ofPred_eq] at hg ⊢
        rw [Real.eNorm_eq_ofReal_abs]
        exact ENNReal.ofReal_le_ofReal hg.le
      have hmarkov := mul_meas_ge_le_pow_eLpNorm' μ hp_ne0 hp_ne_top (ENNReal.ofReal t)
        (f := fun g ↦ decoupledGaussianChaos a g)
      rw [ENNReal.toReal_ofReal hp_pos.le] at hmarkov
      have hmeas_le : (ENNReal.ofReal t) ^ p *
            μ {g | t < |decoupledGaussianChaos a g|} ≤
          (ENNReal.ofReal (t / Real.exp 1)) ^ p := by
        refine (mul_le_mul_right (measure_mono hsub) _).trans (hmarkov.trans ?_)
        refine ENNReal.rpow_le_rpow ?_ hp_pos.le
        rw [← ENNReal.ofReal_toReal hmem.eLpNorm_lt_top.ne]
        exact ENNReal.ofReal_le_ofReal heLp_le
      have hdiv_nn : 0 ≤ (t / Real.exp 1) ^ p :=
        Real.rpow_nonneg (div_nonneg ht_pos.le (Real.exp_pos 1).le) p
      rw [ENNReal.ofReal_rpow_of_nonneg ht_pos.le hp_pos.le,
        ENNReal.ofReal_rpow_of_nonneg (div_nonneg ht_pos.le (Real.exp_pos 1).le) hp_pos.le,
        ← ENNReal.ofReal_toReal (measure_ne_top μ _),
        ← ENNReal.ofReal_mul (Real.rpow_nonneg ht_pos.le p),
        ENNReal.ofReal_le_ofReal_iff hdiv_nn] at hmeas_le
      have hdiv : (t / Real.exp 1) ^ p = t ^ p * Real.exp (-p) := by
        rw [div_eq_mul_inv, Real.mul_rpow ht_pos.le (inv_nonneg.mpr (Real.exp_pos 1).le),
          ← Real.exp_neg 1, Real.rpow_def_of_pos (Real.exp_pos (-1)), Real.log_exp]
        ring_nf
      rw [hdiv, ← measureReal_def] at hmeas_le
      have htp_pos : 0 < t ^ p := Real.rpow_pos_of_pos ht_pos p
      have hreal_le : μ.real {g | t < |decoupledGaussianChaos a g|} ≤ Real.exp (-p) :=
        le_of_mul_le_mul_left hmeas_le htp_pos
      exact hreal_le.trans <| (Real.exp_le_exp.mpr (neg_le_neg hup)).trans <| by
        linarith [Real.exp_pos (-u)]

/-! ### 1. Base Cases and Sharpness Counterexample (under standard Lean axioms) -/

section StandardAxiomBaseCasesAndSharpness

/-- Base case `q = 2` of Latała's Gaussian chaos moment bound under standard Lean axioms, with
explicit constant `L_2 = 16`. -/
theorem latala_gaussian_chaos_moments_two_base :
    ∃ L_2 : ℝ, 0 < L_2 ∧
      ∀ (n : Fin 2 → ℕ) (a : TensorCoord n → ℝ) (p : ℝ), 2 ≤ p →
        MemLp (fun g ↦ decoupledGaussianChaos a g) (ENNReal.ofReal p)
            (Measure.pi fun r : Fin 2 ↦ Measure.pi fun _ : Fin (n r) ↦ gaussianReal 0 1) ∧
          (eLpNorm (fun g ↦ decoupledGaussianChaos a g) (ENNReal.ofReal p)
              (Measure.pi fun r : Fin 2 ↦
                Measure.pi fun _ : Fin (n r) ↦ gaussianReal 0 1)).toReal ≤
            L_2 * ∑ P : Finpartition (Finset.univ : Finset (Fin 2)),
              p ^ ((P.parts.card : ℝ) / 2) * tensorPartitionNorm a P :=
  ⟨16, by norm_num, fun n a p hp ↦ latala_gaussian_chaos_moments_two_le n a (by linarith)⟩

/-- Explicit `q = 2` exponential tail bound for decoupled Gaussian chaos under standard Lean
axioms, with constant `K_2 = 64 * exp 1`. -/
theorem latala_gaussian_chaos_abs_tail_two_base (n : Fin 2 → ℕ) (a : TensorCoord n → ℝ)
    {u : ℝ} (hu : 0 ≤ u) :
    (Measure.pi fun r : Fin 2 ↦ Measure.pi fun _ : Fin (n r) ↦ gaussianReal 0 1).real
        {g | ∑ P : Finpartition (Finset.univ : Finset (Fin 2)),
            u ^ ((P.parts.card : ℝ) / 2) *
              ((64 * Real.exp 1) * tensorPartitionNorm a P) <
          |decoupledGaussianChaos a g|} ≤
      2 * Real.exp (-u) := by
  have h := abs_tail_le_of_moments_le (q := 2) le_rfl (by norm_num : (0 : ℝ) < 16)
    (fun n a p hp ↦ latala_gaussian_chaos_moments_two_le n a (by linarith)) n a hu
  simpa [show Real.exp 1 * 2 ^ 2 * 16 = 64 * Real.exp 1 by ring] using h

/-- Degenerate zero-tensor (`a = 0`) and empty-coordinate (`∃ r, n r = 0`) base cases of Latała's
moment bound under standard Lean axioms: for every `q : ℕ` and `p : ℝ`, both the `L^p` norm of
`decoupledGaussianChaos a` and the partition-norm bound vanish identically. -/
theorem latala_gaussian_chaos_moments_degenerate (q : ℕ) (n : Fin q → ℕ)
    (a : TensorCoord n → ℝ) (ha : a = 0 ∨ ∃ r : Fin q, n r = 0) (p : ℝ) :
    MemLp (fun g ↦ decoupledGaussianChaos a g) (ENNReal.ofReal p)
        (Measure.pi fun r : Fin q ↦ Measure.pi fun _ : Fin (n r) ↦ gaussianReal 0 1) ∧
      (eLpNorm (fun g ↦ decoupledGaussianChaos a g) (ENNReal.ofReal p)
          (Measure.pi fun r : Fin q ↦
            Measure.pi fun _ : Fin (n r) ↦ gaussianReal 0 1)).toReal = 0 ∧
      ∑ P : Finpartition (Finset.univ : Finset (Fin q)),
        p ^ ((P.parts.card : ℝ) / 2) * tensorPartitionNorm a P = 0 := by
  have ha0 : a = 0 := by
    rcases ha with rfl | ⟨r, hr⟩
    · rfl
    · funext i
      exact Fin.elim0 (hr ▸ i r)
  subst ha0
  have hzero :
      (fun g : ∀ r : Fin q, Fin (n r) → ℝ ↦
        decoupledGaussianChaos (0 : TensorCoord n → ℝ) g) = 0 := by
    ext g
    simp
  rw [hzero]
  refine ⟨MemLp.zero, ?_, ?_⟩
  · simp
  · simp

/-- **Independence-necessity sharpness counterexample (`q = 2`, standard Lean axioms)**: if the
Gaussian vectors `g 0, g 1` are marginally `N(0, I_m)` but coupled (`g 0 = g 1` a.s.), then
with `a = I_m` (diagonal ones), `C(a) = ∑ i, g_i^2` satisfies `E[C(a)] = m` and
`‖C(a)‖_{L^2} ≥ m`, while `∑ P, 2 ^ (|P| / 2) * ‖I_m‖_P = √2 * √m + 2`, violating any fixed
constant `L` for sufficiently large `m`. -/
theorem not_latala_gaussian_chaos_without_independence (L : ℝ) :
    ∃ (m : ℕ) (a : TensorCoord (fun _ : Fin 2 ↦ m) → ℝ)
      (μ : Measure (Fin 2 → Fin m → ℝ)),
      1 ≤ m ∧ IsProbabilityMeasure μ ∧
      (∀ r : Fin 2, μ.map (fun g ↦ g r) = Measure.pi fun _ : Fin m ↦ gaussianReal 0 1) ∧
      (∀ᵐ g ∂μ, g 0 = g 1) ∧
      MemLp (fun g ↦ decoupledGaussianChaos a g) 2 μ ∧
      ∫ g, decoupledGaussianChaos a g ∂μ = (m : ℝ) ∧
      (m : ℝ) ≤ (eLpNorm (fun g ↦ decoupledGaussianChaos a g) 2 μ).toReal ∧
      ∑ P : Finpartition (Finset.univ : Finset (Fin 2)),
          (2 : ℝ) ^ ((P.parts.card : ℝ) / 2) * tensorPartitionNorm a P =
        Real.sqrt 2 * Real.sqrt m + 2 ∧
      L * ∑ P : Finpartition (Finset.univ : Finset (Fin 2)),
          (2 : ℝ) ^ ((P.parts.card : ℝ) / 2) * tensorPartitionNorm a P <
        (eLpNorm (fun g ↦ decoupledGaussianChaos a g) 2 μ).toReal := by
  let k : ℕ := Nat.ceil (max L 0) + 1
  let m : ℕ := 16 * k ^ 2 + 1
  have hk_pos : 1 ≤ k := Nat.succ_le_succ (Nat.zero_le _)
  have hm_pos : 1 ≤ m := by omega
  have : Nonempty (Fin m) := Fin.pos_iff_nonempty.mp hm_pos
  let a : TensorCoord (fun _ : Fin 2 ↦ m) → ℝ := fun i ↦ if i 0 = i 1 then 1 else 0
  let ν : Measure (Fin m → ℝ) := Measure.pi fun _ : Fin m ↦ gaussianReal 0 1
  let φ : (Fin m → ℝ) → (∀ _ : Fin 2, Fin m → ℝ) := fun x _ ↦ x
  let μ : Measure (∀ r : Fin 2, Fin m → ℝ) := ν.map φ
  have hφ_cont : Continuous φ := continuous_pi fun _ ↦ continuous_id
  have hφ_meas : Measurable φ := hφ_cont.measurable
  have hprob : IsProbabilityMeasure μ := ⟨by
    rw [Measure.map_apply hφ_meas MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  have hmarg : ∀ r : Fin 2, μ.map (fun g ↦ g r) = ν := fun r ↦ by
    rw [show μ = ν.map φ from rfl, Measure.map_map (continuous_apply r).measurable hφ_meas]
    simp [Function.comp_def, φ]
  have hcouple : ∀ᵐ g ∂μ, g 0 = g 1 := by
    have hset : MeasurableSet {g : ∀ r : Fin 2, Fin m → ℝ | g 0 = g 1} :=
      (isClosed_eq (continuous_apply 0) (continuous_apply 1)).measurableSet
    rw [ae_iff, show {g : ∀ r : Fin 2, Fin m → ℝ | ¬g 0 = g 1} =
      {g : ∀ r : Fin 2, Fin m → ℝ | g 0 = g 1}ᶜ from rfl]
    rw [Measure.map_apply hφ_meas hset.compl]
    have hpre : φ ⁻¹' {g : ∀ r : Fin 2, Fin m → ℝ | g 0 = g 1}ᶜ = ∅ := by
      ext x
      simp [φ]
    rw [hpre, measure_empty]
  have hmat : matrixOfFinTwoTensor a = (1 : Matrix (Fin m) (Fin m) ℝ) := by
    ext i j
    simp [a, matrixOfFinTwoTensor_apply, Matrix.one_apply]
  have hchaos_diag : ∀ x : Fin m → ℝ,
      decoupledGaussianChaos a (φ x) =
        ‖WithLp.toLp 2 ((1 : Matrix (Fin m) (Fin m) ℝ).mulVec x)‖ ^ 2 := fun x ↦ by
    rw [decoupledGaussianChaos_def, Fintype.sum_equiv (piFinTwoEquiv fun _ : Fin 2 ↦ Fin m) _
      (fun p : Fin m × Fin m ↦ (if p.1 = p.2 then (1 : ℝ) else 0) * (x p.1 * x p.2))
      fun i ↦ by simp only [a, φ, Fin.prod_univ_two, piFinTwoEquiv_apply]]
    rw [Fintype.sum_prod_type, Matrix.one_mulVec, EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [Real.norm_eq_abs, sq]
  have hmem : MemLp (fun g ↦ decoupledGaussianChaos a g) 2 μ := by
    rw [memLp_map_measure_iff (continuous_decoupledGaussianChaos a).aestronglyMeasurable
      hφ_meas.aemeasurable]
    have hcomp_eq : (fun g ↦ decoupledGaussianChaos a g) ∘ φ =
        fun x : Fin m → ℝ ↦ ‖WithLp.toLp 2 ((1 : Matrix (Fin m) (Fin m) ℝ).mulVec x)‖ ^ 2 :=
      funext hchaos_diag
    rw [hcomp_eq]
    have hint4 := integrable_norm_mulVec_rpow_pi_gaussianReal
      (1 : Matrix (Fin m) (Fin m) ℝ) (q := 4) (by norm_num)
    have hcont_f : Continuous (fun x : Fin m → ℝ ↦
        ‖WithLp.toLp 2 ((1 : Matrix (Fin m) (Fin m) ℝ).mulVec x)‖ ^ 2) := by
      simp_rw [Matrix.one_mulVec]
      exact (EuclideanSpace.equiv (Fin m) ℝ).symm.continuous.norm.pow 2
    rw [memLp_iff, eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top (by norm_num)
      ENNReal.ofNat_ne_top hcont_f.aestronglyMeasurable]
    simp only [ENNReal.toReal_ofNat]
    have hpow4 : (fun x : Fin m → ℝ ↦
          ‖‖WithLp.toLp 2 ((1 : Matrix (Fin m) (Fin m) ℝ).mulVec x)‖ ^ 2‖ₑ ^ (2 : ℝ)) =
        fun x : Fin m → ℝ ↦ ENNReal.ofReal
          (‖WithLp.toLp 2 ((1 : Matrix (Fin m) (Fin m) ℝ).mulVec x)‖ ^ (4 : ℝ)) := by
      ext x
      rw [Real.eNorm_eq_ofReal (sq_nonneg _),
        ENNReal.ofReal_rpow_of_nonneg (sq_nonneg _) (by norm_num : (0 : ℝ) ≤ 2)]
      congr 1
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (norm_nonneg _)]
      norm_num
    rw [hpow4, ← ofReal_integral_eq_lintegral_ofReal hint4
      (ae_of_all _ fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _)]
    exact ENNReal.ofReal_lt_top
  have hint_chaos : ∫ g, decoupledGaussianChaos a g ∂μ = (m : ℝ) := by
    rw [show μ = ν.map φ from rfl, integral_map hφ_meas.aemeasurable
      (continuous_decoupledGaussianChaos a).aestronglyMeasurable]
    simp_rw [hchaos_diag]
    rw [integral_norm_sq_mulVec_pi_gaussianReal (1 : Matrix (Fin m) (Fin m) ℝ),
      Matrix.matrixFrobNorm_sq]
    simp [Matrix.one_apply]
  have hm_le_eLp : (m : ℝ) ≤ (eLpNorm (fun g ↦ decoupledGaussianChaos a g) 2 μ).toReal := by
    have h1_le_2 : (1 : ℝ≥0∞) ≤ 2 := by norm_num
    have hnorm_le : (m : ℝ) ≤ ∫ g, ‖decoupledGaussianChaos a g‖ ∂μ := by
      have hm_nn : (0 : ℝ) ≤ m := Nat.cast_nonneg m
      rw [← abs_of_nonneg hm_nn, ← hint_chaos, ← Real.norm_eq_abs]
      exact norm_integral_le_integral_norm _
    have hint_eq_eLp1 : ∫ g, ‖decoupledGaussianChaos a g‖ ∂μ =
        (eLpNorm (fun g ↦ decoupledGaussianChaos a g) 1 μ).toReal := by
      rw [eLpNorm_one_eq_lintegral_eNorm
        (continuous_decoupledGaussianChaos a).aestronglyMeasurable,
        integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ ↦ norm_nonneg _)
          (continuous_decoupledGaussianChaos a).norm.aestronglyMeasurable]
      congr 1
      refine lintegral_congr fun g ↦ ?_
      rw [Real.eNorm_eq_ofReal_abs, Real.norm_eq_abs]
    have heLp1_le_2 : (eLpNorm (fun g ↦ decoupledGaussianChaos a g) 1 μ).toReal ≤
        (eLpNorm (fun g ↦ decoupledGaussianChaos a g) 2 μ).toReal :=
      ENNReal.toReal_mono hmem.eLpNorm_lt_top.ne (eLpNorm_le_eLpNorm_of_exponent_le h1_le_2)
    exact hnorm_le.trans (hint_eq_eLp1 ▸ heLp1_le_2)
  have hpart_sum : ∑ P : Finpartition (Finset.univ : Finset (Fin 2)),
        (2 : ℝ) ^ ((P.parts.card : ℝ) / 2) * tensorPartitionNorm a P =
      Real.sqrt 2 * Real.sqrt m + 2 := by
    rw [sum_finpartition_fin_two, tensorPartitionNorm_fin_two_indiscrete,
      tensorPartitionNorm_fin_two_discrete, hmat,
      show ((Finpartition.indiscrete
        (Finset.univ_nonempty (α := Fin 2)).ne_empty).parts.card : ℝ) / 2 = 1 / 2 by
        simp [Finpartition.indiscrete_parts],
      show ((⊥ : Finpartition (Finset.univ : Finset (Fin 2))).parts.card : ℝ) / 2 = 1 by simp,
      ← Real.sqrt_eq_rpow, Real.rpow_one]
    have hfrob : Matrix.matrixFrobNorm (1 : Matrix (Fin m) (Fin m) ℝ) = Real.sqrt m := by
      rw [Matrix.matrixFrobNorm_def]
      congr 1
      simp [Matrix.one_apply]
    have hop : ‖(1 : Matrix (Fin m) (Fin m) ℝ)‖ = 1 := by
      rw [← Matrix.diagonal_one, Matrix.l2_opNorm_diagonal]
      simp
    rw [hfrob, hop, mul_one]
  refine ⟨m, a, μ, hm_pos, hprob, hmarg, hcouple, hmem, hint_chaos, hm_le_eLp, hpart_sum, ?_⟩
  rw [hpart_sum]
  have hL_lt_k : L < (k : ℝ) := by
    have hceil : max L 0 ≤ (Nat.ceil (max L 0) : ℝ) := Nat.le_ceil _
    have : (k : ℝ) = (Nat.ceil (max L 0) : ℝ) + 1 := by push_cast [k]; rfl
    linarith [le_max_left L 0]
  have hsqrt_m_gt : 4 * (k : ℝ) < Real.sqrt m := by
    rw [Real.lt_sqrt (by positivity)]
    have hm_cast : (m : ℝ) = 16 * (k : ℝ) ^ 2 + 1 := by push_cast [m]; rfl
    linarith
  have hsqrt_m_ge1 : (1 : ℝ) ≤ Real.sqrt m := by
    rw [Real.le_sqrt zero_le_one (Nat.cast_nonneg m)]
    exact_mod_cast hm_pos
  have hsqrt2_lt2 : Real.sqrt 2 < 2 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  have hsum_pos : 0 < Real.sqrt 2 * Real.sqrt m + 2 := by positivity
  have hsum_lt : Real.sqrt 2 * Real.sqrt m + 2 < 4 * Real.sqrt m := by nlinarith
  have hm_sq : Real.sqrt m * Real.sqrt m = (m : ℝ) := Real.mul_self_sqrt (Nat.cast_nonneg m)
  rcases le_or_gt L 0 with hL0 | hL_pos
  · have h1 : L * (Real.sqrt 2 * Real.sqrt m + 2) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg hL0 hsum_pos.le
    have h2 : (0 : ℝ) < m := by exact_mod_cast hm_pos
    linarith
  · have h1 : L * (Real.sqrt 2 * Real.sqrt m + 2) < (k : ℝ) * (4 * Real.sqrt m) :=
      mul_lt_mul' hL_lt_k.le hsum_lt hsum_pos.le (by positivity)
    have h2 : (k : ℝ) * (4 * Real.sqrt m) = (4 * (k : ℝ)) * Real.sqrt m := by ring
    have h3 : (4 * (k : ℝ)) * Real.sqrt m < Real.sqrt m * Real.sqrt m :=
      mul_lt_mul_of_pos_right hsqrt_m_gt (by linarith)
    linarith

end StandardAxiomBaseCasesAndSharpness

/-! ### 2. Canonical Megatheorem: Latała's Gaussian Chaos Moment Inequality -/

section Megatheorem

/-- **Latała's Gaussian chaos moment inequality** (R. Latała, *Ann. Probab.* **34**(6), 2006,
2315–2331): for every order `q ≥ 2`, there exists a constant `L_q > 0` depending only on `q` such
that for every tensor shape `n : Fin q → ℕ`, real tensor `a : TensorCoord n → ℝ`, and `p ≥ 2`,
the decoupled Gaussian chaos `decoupledGaussianChaos a` belongs to `L^p` under independent
standard Gaussian vectors and satisfies
`‖decoupledGaussianChaos a‖_{L^p} ≤ L_q * ∑ P, p ^ (|P| / 2) * tensorPartitionNorm a P`. -/
megatheorem latala_gaussian_chaos_moments_le (q : ℕ) (hq : 2 ≤ q) :
    ∃ L_q : ℝ, 0 < L_q ∧
      ∀ (n : Fin q → ℕ) (a : TensorCoord n → ℝ) (p : ℝ), 2 ≤ p →
        MemLp (fun g ↦ decoupledGaussianChaos a g) (ENNReal.ofReal p)
            (Measure.pi fun r : Fin q ↦ Measure.pi fun _ : Fin (n r) ↦ gaussianReal 0 1) ∧
          (eLpNorm (fun g ↦ decoupledGaussianChaos a g) (ENNReal.ofReal p)
              (Measure.pi fun r : Fin q ↦
                Measure.pi fun _ : Fin (n r) ↦ gaussianReal 0 1)).toReal ≤
            L_q * ∑ P : Finpartition (Finset.univ : Finset (Fin q)),
              p ^ ((P.parts.card : ℝ) / 2) * tensorPartitionNorm a P

end Megatheorem

/-! ### 3. `@[megatheorem_corollary]` Consequences -/

section Corollaries

/-- `L^2` moment bound (`p = 2`) for order-`q` (`q ≥ 2`) decoupled Gaussian chaos, specialized
directly from `latala_gaussian_chaos_moments_le`. -/
@[megatheorem_corollary] theorem latala_gaussian_chaos_l2_le (q : ℕ) (hq : 2 ≤ q) :
    ∃ L_q : ℝ, 0 < L_q ∧
      ∀ (n : Fin q → ℕ) (a : TensorCoord n → ℝ),
        MemLp (fun g ↦ decoupledGaussianChaos a g) 2
            (Measure.pi fun r : Fin q ↦ Measure.pi fun _ : Fin (n r) ↦ gaussianReal 0 1) ∧
          (eLpNorm (fun g ↦ decoupledGaussianChaos a g) 2
              (Measure.pi fun r : Fin q ↦
                Measure.pi fun _ : Fin (n r) ↦ gaussianReal 0 1)).toReal ≤
            L_q * ∑ P : Finpartition (Finset.univ : Finset (Fin q)),
              (2 : ℝ) ^ ((P.parts.card : ℝ) / 2) * tensorPartitionNorm a P := by
  obtain ⟨L_q, hL_pos, hL⟩ := latala_gaussian_chaos_moments_le q hq
  refine ⟨L_q, hL_pos, fun n a ↦ ?_⟩
  simpa only [ENNReal.ofReal_ofNat] using hL n a 2 le_rfl

/-- Exponential tail inequality for order-`q` (`q ≥ 2`) decoupled Gaussian chaos: for every
`u ≥ 0`, with `K_q = exp 1 * 2 ^ q * L_q` derived via Markov's inequality at `p = max 2 u`,
the probability that `|decoupledGaussianChaos a g|` exceeds
`∑ P, u ^ (|P| / 2) * (K_q * tensorPartitionNorm a P)` is at most `2 * exp (-u)`. -/
@[megatheorem_corollary] theorem latala_gaussian_chaos_abs_tail_le (q : ℕ) (hq : 2 ≤ q) :
    ∃ K_q : ℝ, 0 < K_q ∧
      ∀ (n : Fin q → ℕ) (a : TensorCoord n → ℝ) (u : ℝ), 0 ≤ u →
        (Measure.pi fun r : Fin q ↦ Measure.pi fun _ : Fin (n r) ↦ gaussianReal 0 1).real
            {g | ∑ P : Finpartition (Finset.univ : Finset (Fin q)),
                u ^ ((P.parts.card : ℝ) / 2) * (K_q * tensorPartitionNorm a P) <
              |decoupledGaussianChaos a g|} ≤
          2 * Real.exp (-u) := by
  obtain ⟨L_q, hL_pos, hL⟩ := latala_gaussian_chaos_moments_le q hq
  exact ⟨Real.exp 1 * 2 ^ q * L_q, by positivity, fun n a u hu ↦
    abs_tail_le_of_moments_le hq hL_pos hL n a hu⟩

end Corollaries

end ProbabilityTheory
