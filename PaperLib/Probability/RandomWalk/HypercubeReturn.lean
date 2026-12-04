module

public import PaperLib.Analysis.BooleanFunction.SpectralCalculus
public import PaperLib.Probability.RandomWalk.HypercubeHitting

import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.Probability.Moments.SubGaussian

/-!
# Return Probabilities and Subgaussian Moment Bounds for the Hypercube Random Walk

This module diagonalizes the simple random walk kernel `ProbabilityTheory.hypercubeWalk m` on the
`m`-dimensional binary hypercube `Fin m → Bool` in the Walsh–Fourier character basis
`BooleanFunction.walshChar`, derives the exact `t`-step diagonal return probability formula and
odd-time parity vanishing, and establishes the universal subgaussian moment upper bound
`((hypercubeWalk m ^ t) x {x}).toReal ≤ 2 * ((t : ℝ) / m) ^ ((t : ℝ) / 2)` for all `1 ≤ m`,
`t : ℕ`, and `x : Fin m → Bool`.

## Main declarations

* `ProbabilityTheory.sum_hypercubeWalk_toReal_mul_walshChar`,
  `ProbabilityTheory.sum_hypercubeWalk_pow_toReal_mul_walshChar`: Walsh–Fourier eigenfunction
  diagonalization of `hypercubeWalk m` and its `t`-th iterate `hypercubeWalk m ^ t` with eigenvalue
  `(1 - 2 * (S.card : ℝ) / m) ^ t`.
* `ProbabilityTheory.hypercubeWalk_pow_apply_singleton_self_eq`,
  `ProbabilityTheory.hypercubeWalk_pow_apply_bot_singleton_eq`: exact `t`-step return probability
  formula `(2 : ℝ)⁻¹ ^ m * ∑ k ∈ Finset.range (m + 1), (m.choose k : ℝ) * (1 - 2 * k / m) ^ t`.
* `ProbabilityTheory.hypercubeWalk_pow_apply_singleton_self_of_odd`: odd-step diagonal return
  vanishing `((hypercubeWalk m ^ t) x {x}).toReal = 0` for `Odd t` and `1 ≤ m`.
* `ProbabilityTheory.hypercubeWalk_pow_apply_singleton_self_le`,
  `ProbabilityTheory.hypercubeWalk_pow_apply_bot_singleton_le`: universal subgaussian return
  probability bound `((hypercubeWalk m ^ t) x {x}).toReal ≤ 2 * ((t : ℝ) / m) ^ ((t : ℝ) / 2)`.
* `ProbabilityTheory.hypercubeWalk_two_pow_two_apply_bot`,
  `ProbabilityTheory.hypercubeWalk_zero_pow_one_apply_bot_gt`: concrete evaluations at
  `m = 2, t = 2` and at the degenerate case `m = 0, t = 1`.
-/

public section

open Filter Finset MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal BigOperators

namespace ProbabilityTheory

/-! ### 1. Walsh–Fourier diagonalization and exact return probability formula -/

section WalshDiagonalization

private lemma finset_sum_measure_apply {α ι : Type*} [MeasurableSpace α]
    (s : Finset ι) (μ : ι → Measure α) (A : Set α) :
    (∑ i ∈ s, μ i) A = ∑ i ∈ s, μ i A := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

private lemma hypercubeWalk_toReal_sum_eq {m : ℕ} (hm : 1 ≤ m) (x : Fin m → Bool)
    (f : (Fin m → Bool) → ℝ) :
    (∑ y : Fin m → Bool, (hypercubeWalk m x {y}).toReal * f y) =
      (m : ℝ)⁻¹ * ∑ i : Fin m, f (BooleanFunction.flipCoord i x) := by
  have hm_ne : m ≠ 0 := by omega
  have hfin : ∀ i : Fin m,
      ((m : ℝ≥0∞)⁻¹ • Measure.dirac (Function.update x i (!x i))) Set.univ ≠ ⊤ := fun i ↦ by
    rw [smul_apply, smul_eq_mul, Measure.dirac_apply_of_mem (Set.mem_univ _), mul_one]
    exact ENNReal.inv_ne_top.mpr (Nat.cast_ne_zero.mpr hm_ne)
  calc
    (∑ y : Fin m → Bool, (hypercubeWalk m x {y}).toReal * f y)
      = ∑ y : Fin m → Bool,
          (∑ i : Fin m,
              (((m : ℝ≥0∞)⁻¹ • Measure.dirac (Function.update x i (!x i))) {y}).toReal) *
            f y := by
          refine Finset.sum_congr rfl fun y _ ↦ ?_
          rw [hypercubeWalk_apply_of_pos hm x, finset_sum_measure_apply,
            ENNReal.toReal_sum fun i _ ↦
              ne_top_of_le_ne_top (hfin i) (measure_mono (Set.subset_univ _))]
    _ = ∑ i : Fin m, ∑ y : Fin m → Bool,
          (((m : ℝ≥0∞)⁻¹ • Measure.dirac (Function.update x i (!x i))) {y}).toReal * f y := by
          simp_rw [Finset.sum_mul]
          exact Finset.sum_comm
    _ = ∑ i : Fin m, (m : ℝ)⁻¹ * f (BooleanFunction.flipCoord i x) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.sum_eq_single (Function.update x i (!x i))]
          · rw [smul_apply, smul_eq_mul,
              Measure.dirac_apply_of_mem (Set.mem_singleton _), mul_one,
              ENNReal.toReal_inv, ENNReal.toReal_natCast, BooleanFunction.flipCoord_def]
          · intro y _ hy
            have hnot : Function.update x i (!x i) ∉ ({y} : Set (Fin m → Bool)) :=
              Set.mem_singleton_iff.not.mpr hy.symm
            rw [smul_apply, smul_eq_mul, Measure.dirac_apply' _ (measurableSet_singleton y),
              Set.indicator_of_notMem hnot, mul_zero, ENNReal.toReal_zero, zero_mul]
          · intro hmem
            exact absurd (Finset.mem_univ _) hmem
    _ = (m : ℝ)⁻¹ * ∑ i : Fin m, f (BooleanFunction.flipCoord i x) := by
          rw [← Finset.mul_sum]

/-- **One-step Walsh–Fourier eigenfunction equation for `hypercubeWalk m`.**
For `1 ≤ m` and `S : Finset (Fin m)`, `BooleanFunction.walshChar S` is an eigenfunction of
`hypercubeWalk m` with eigenvalue `1 - 2 * (S.card : ℝ) / m`. -/
theorem sum_hypercubeWalk_toReal_mul_walshChar {m : ℕ} (hm : 1 ≤ m)
    (S : Finset (Fin m)) (x : Fin m → Bool) :
    (∑ y : Fin m → Bool, (hypercubeWalk m x {y}).toReal * BooleanFunction.walshChar S y) =
      (1 - 2 * (S.card : ℝ) / (m : ℝ)) * BooleanFunction.walshChar S x := by
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hScard_le : S.card ≤ m := by simpa using S.card_le_univ
  rw [hypercubeWalk_toReal_sum_eq hm x (BooleanFunction.walshChar S)]
  have hsum_flip :
      (∑ i : Fin m, BooleanFunction.walshChar S (BooleanFunction.flipCoord i x)) =
        ((m : ℝ) - 2 * (S.card : ℝ)) * BooleanFunction.walshChar S x := by
    simp_rw [BooleanFunction.walshChar_flipCoord]
    rw [← Finset.sum_sdiff (Finset.subset_univ S)]
    have hS : (∑ i ∈ S, if i ∈ S then -BooleanFunction.walshChar S x
        else BooleanFunction.walshChar S x) =
        -(S.card : ℝ) * BooleanFunction.walshChar S x := by
      have hcongr : ∀ i ∈ S, (if i ∈ S then -BooleanFunction.walshChar S x
          else BooleanFunction.walshChar S x) = -BooleanFunction.walshChar S x :=
        fun i hi ↦ by simp [hi]
      rw [Finset.sum_congr rfl hcongr, Finset.sum_const, nsmul_eq_mul]
      ring
    have hSc : (∑ i ∈ Finset.univ \ S, if i ∈ S then -BooleanFunction.walshChar S x
        else BooleanFunction.walshChar S x) =
        ((m : ℝ) - (S.card : ℝ)) * BooleanFunction.walshChar S x := by
      have hcard : (Finset.univ \ S).card = m - S.card := by
        rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
      have hcongr : ∀ i ∈ Finset.univ \ S, (if i ∈ S then -BooleanFunction.walshChar S x
          else BooleanFunction.walshChar S x) = BooleanFunction.walshChar S x :=
        fun i hi ↦ by simp [(Finset.mem_sdiff.mp hi).2]
      rw [Finset.sum_congr rfl hcongr, Finset.sum_const, hcard, nsmul_eq_mul,
        Nat.cast_sub hScard_le]
    rw [hS, hSc]
    ring
  rw [hsum_flip]
  field_simp [hm_ne]

/-- **Multi-step Walsh–Fourier diagonalization for `hypercubeWalk m ^ t`.**
For `1 ≤ m`, `t : ℕ`, and `S : Finset (Fin m)`, the `t`-step transition kernel acts on
`BooleanFunction.walshChar S` by multiplication by `(1 - 2 * (S.card : ℝ) / m) ^ t`. -/
theorem sum_hypercubeWalk_pow_toReal_mul_walshChar {m : ℕ} (hm : 1 ≤ m)
    (t : ℕ) (S : Finset (Fin m)) (x : Fin m → Bool) :
    (∑ y : Fin m → Bool, ((hypercubeWalk m ^ t) x {y}).toReal * BooleanFunction.walshChar S y) =
      (1 - 2 * (S.card : ℝ) / (m : ℝ)) ^ t * BooleanFunction.walshChar S x := by
  induction t generalizing x with
  | zero =>
    rw [pow_zero, Kernel.one_def]
    rw [Finset.sum_eq_single x]
    · simp [Kernel.id_apply]
    · intro y _ hyx
      simp [Kernel.id_apply, Measure.dirac_apply' _ (measurableSet_singleton y),
        Set.mem_singleton_iff, hyx.symm]
    · intro hx
      exact absurd (Finset.mem_univ x) hx
  | succ t ih =>
    have hstep : ∀ y : Fin m → Bool,
        ((hypercubeWalk m ^ (t + 1)) x {y}).toReal =
          ∑ z : Fin m → Bool,
            ((hypercubeWalk m ^ t) x {z}).toReal * (hypercubeWalk m z {y}).toReal := fun y ↦ by
      rw [Kernel.pow_succ_apply_eq_lintegral _ t x (measurableSet_singleton y), lintegral_fintype]
      rw [ENNReal.toReal_sum fun z _ ↦ ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _)]
      refine Finset.sum_congr rfl fun z _ ↦ ?_
      rw [ENNReal.toReal_mul, mul_comm]
    calc
      (∑ y : Fin m → Bool,
          ((hypercubeWalk m ^ (t + 1)) x {y}).toReal * BooleanFunction.walshChar S y)
        = ∑ y : Fin m → Bool,
            (∑ z : Fin m → Bool,
              ((hypercubeWalk m ^ t) x {z}).toReal * (hypercubeWalk m z {y}).toReal) *
              BooleanFunction.walshChar S y := by
            refine Finset.sum_congr rfl fun y _ ↦ by rw [hstep y]
      _ = ∑ z : Fin m → Bool, ((hypercubeWalk m ^ t) x {z}).toReal *
            (∑ y : Fin m → Bool,
              (hypercubeWalk m z {y}).toReal * BooleanFunction.walshChar S y) := by
            simp_rw [Finset.sum_mul, mul_assoc]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun z _ ↦ by rw [← Finset.mul_sum]
      _ = ∑ z : Fin m → Bool, ((hypercubeWalk m ^ t) x {z}).toReal *
            ((1 - 2 * (S.card : ℝ) / (m : ℝ)) * BooleanFunction.walshChar S z) := by
            refine Finset.sum_congr rfl fun z _ ↦ by
              rw [sum_hypercubeWalk_toReal_mul_walshChar hm S z]
      _ = (1 - 2 * (S.card : ℝ) / (m : ℝ)) *
            ∑ z : Fin m → Bool, ((hypercubeWalk m ^ t) x {z}).toReal *
              BooleanFunction.walshChar S z := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun z _ ↦ by ring
      _ = (1 - 2 * (S.card : ℝ) / (m : ℝ)) ^ (t + 1) * BooleanFunction.walshChar S x := by
            rw [ih x, pow_succ']
            ring

/-- **Exact `t`-step return probability formula on the binary hypercube.**
For `1 ≤ m`, `t : ℕ`, and any vertex `x : Fin m → Bool`, the `t`-step diagonal transition
probability equals `(2 : ℝ)⁻¹ ^ m * ∑ k ∈ range (m + 1), (m.choose k : ℝ) * (1 - 2 * k / m) ^ t`. -/
theorem hypercubeWalk_pow_apply_singleton_self_eq {m : ℕ} (hm : 1 ≤ m)
    (t : ℕ) (x : Fin m → Bool) :
    ((hypercubeWalk m ^ t) x {x}).toReal =
      (2 : ℝ)⁻¹ ^ m *
        ∑ k ∈ Finset.range (m + 1), (m.choose k : ℝ) * (1 - 2 * (k : ℝ) / (m : ℝ)) ^ t := by
  let ind_x : (Fin m → Bool) → ℝ := fun y ↦ if y = x then 1 else 0
  have hcoeff : ∀ S : Finset (Fin m),
      BooleanFunction.fourierCoeff ind_x S =
        (2 : ℝ)⁻¹ ^ m * BooleanFunction.walshChar S x := fun S ↦ by
    rw [BooleanFunction.fourierCoeff_def, BooleanFunction.cubeInner_def,
      BooleanFunction.cubeExpect_def, Fintype.card_fin]
    have huniv : (@Finset.univ (Fin m → Bool) BooleanFunction.instFintypeBoolCube) =
        (@Finset.univ (Fin m → Bool) Pi.instFintype) := by
      ext y; simp [@Finset.mem_univ _ Pi.instFintype]
    rw [huniv, Finset.sum_eq_single x]
    · simp only [ind_x, ↓reduceIte, one_mul, div_eq_inv_mul, inv_pow]
    · intro y _ hyx
      simp [ind_x, hyx]
    · intro hx
      exact absurd (@Finset.mem_univ _ Pi.instFintype x) hx
  have hinv_ind : ∀ y : Fin m → Bool,
      ind_x y = (2 : ℝ)⁻¹ ^ m *
        ∑ S : Finset (Fin m), BooleanFunction.walshChar S x * BooleanFunction.walshChar S y :=
    fun y ↦ by
      rw [BooleanFunction.fourier_inversion ind_x y, Finset.mul_sum]
      refine Finset.sum_congr rfl fun S _ ↦ ?_
      rw [hcoeff S, mul_assoc]
  calc
    ((hypercubeWalk m ^ t) x {x}).toReal
      = ∑ y : Fin m → Bool, ((hypercubeWalk m ^ t) x {y}).toReal * ind_x y := by
          rw [Finset.sum_eq_single x]
          · simp [ind_x]
          · intro y _ hyx; simp [ind_x, hyx]
          · intro hx; exact absurd (Finset.mem_univ x) hx
    _ = ∑ y : Fin m → Bool, ((hypercubeWalk m ^ t) x {y}).toReal *
          ((2 : ℝ)⁻¹ ^ m *
            ∑ S : Finset (Fin m),
              BooleanFunction.walshChar S x * BooleanFunction.walshChar S y) := by
          refine Finset.sum_congr rfl fun y _ ↦ by rw [hinv_ind y]
    _ = ∑ y : Fin m → Bool, ∑ S : Finset (Fin m),
          (2 : ℝ)⁻¹ ^ m *
            (BooleanFunction.walshChar S x *
              (((hypercubeWalk m ^ t) x {y}).toReal * BooleanFunction.walshChar S y)) := by
          refine Finset.sum_congr rfl fun y _ ↦ ?_
          rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun S _ ↦ by ring
    _ = (2 : ℝ)⁻¹ ^ m * ∑ S : Finset (Fin m), BooleanFunction.walshChar S x *
          (∑ y : Fin m → Bool,
            ((hypercubeWalk m ^ t) x {y}).toReal * BooleanFunction.walshChar S y) := by
          rw [Finset.sum_comm, Finset.mul_sum]
          refine Finset.sum_congr rfl fun S _ ↦ ?_
          rw [← Finset.mul_sum, ← Finset.mul_sum]
    _ = (2 : ℝ)⁻¹ ^ m * ∑ S : Finset (Fin m),
          (1 - 2 * (S.card : ℝ) / (m : ℝ)) ^ t := by
          congr 1
          refine Finset.sum_congr rfl fun S _ ↦ ?_
          rw [sum_hypercubeWalk_pow_toReal_mul_walshChar hm t S x]
          calc
            BooleanFunction.walshChar S x *
                ((1 - 2 * (S.card : ℝ) / (m : ℝ)) ^ t * BooleanFunction.walshChar S x)
              = (1 - 2 * (S.card : ℝ) / (m : ℝ)) ^ t *
                  (BooleanFunction.walshChar S x * BooleanFunction.walshChar S x) := by ring
            _ = (1 - 2 * (S.card : ℝ) / (m : ℝ)) ^ t := by
                  rw [BooleanFunction.walshChar_mul_self, mul_one]
    _ = (2 : ℝ)⁻¹ ^ m *
          ∑ k ∈ Finset.range (m + 1), (m.choose k : ℝ) * (1 - 2 * (k : ℝ) / (m : ℝ)) ^ t := by
          congr 1
          rw [← Finset.sum_fiberwise_of_maps_to
            (g := Finset.card) (t := Finset.range (m + 1))
            (fun S _ ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le (by simpa using S.card_le_univ)))]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          have hpowerset :
              (Finset.univ.filter fun S : Finset (Fin m) ↦ S.card = k) =
                (Finset.univ : Finset (Fin m)).powersetCard k := by
            ext S
            simp [Finset.mem_powersetCard]
          rw [Finset.sum_congr rfl fun S hS ↦ by rw [(Finset.mem_filter.mp hS).2]]
          rw [hpowerset, Finset.sum_const, Finset.card_powersetCard, Finset.card_univ,
            Fintype.card_fin, nsmul_eq_mul]

/-- Specialization of `hypercubeWalk_pow_apply_singleton_self_eq` to the origin vertex `⊥`. -/
theorem hypercubeWalk_pow_apply_bot_singleton_eq {m : ℕ} (hm : 1 ≤ m) (t : ℕ) :
    ((hypercubeWalk m ^ t) ⊥ {⊥}).toReal =
      (2 : ℝ)⁻¹ ^ m *
        ∑ k ∈ Finset.range (m + 1), (m.choose k : ℝ) * (1 - 2 * (k : ℝ) / (m : ℝ)) ^ t :=
  hypercubeWalk_pow_apply_singleton_self_eq hm t ⊥

/-- **Odd-time return probability vanishing on the hypercube.**
Because the hypercube is bipartite, for `1 ≤ m`, any vertex `x : Fin m → Bool`, and `Odd t`,
the `t`-step return probability vanishes. -/
theorem hypercubeWalk_pow_apply_singleton_self_of_odd {m : ℕ} (hm : 1 ≤ m)
    {t : ℕ} (ht : Odd t) (x : Fin m → Bool) :
    ((hypercubeWalk m ^ t) x {x}).toReal = 0 := by
  rw [hypercubeWalk_pow_apply_singleton_self_eq hm t x]
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  set f : ℕ → ℝ := fun k ↦ (m.choose k : ℝ) * (1 - 2 * (k : ℝ) / (m : ℝ)) ^ t
  have hrev : ∑ k ∈ Finset.range (m + 1), f k = ∑ k ∈ Finset.range (m + 1), f (m - k) := by
    simpa using (Finset.sum_range_reflect f (m + 1)).symm
  have hneg : ∀ k ∈ Finset.range (m + 1), f (m - k) = -f k := fun k hk ↦ by
    have hkm : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    dsimp only [f]
    rw [Nat.choose_symm hkm, Nat.cast_sub hkm]
    have hbase : 1 - 2 * ((m : ℝ) - (k : ℝ)) / (m : ℝ) = -(1 - 2 * (k : ℝ) / (m : ℝ)) := by
      field_simp [hm_ne]
      ring
    rw [hbase, ht.neg_pow]
    ring
  have hsum_neg : ∑ k ∈ Finset.range (m + 1), f k = -(∑ k ∈ Finset.range (m + 1), f k) := by
    calc
      ∑ k ∈ Finset.range (m + 1), f k = ∑ k ∈ Finset.range (m + 1), f (m - k) := hrev
      _ = ∑ k ∈ Finset.range (m + 1), -f k := Finset.sum_congr rfl hneg
      _ = -(∑ k ∈ Finset.range (m + 1), f k) := Finset.sum_neg_distrib _
  have hsum_zero : ∑ k ∈ Finset.range (m + 1), f k = 0 := by linarith
  rw [hsum_zero, mul_zero]

end WalshDiagonalization

/-! ### 2. Subgaussian moment bound on the diagonal return probability -/

section SubgaussianReturnBound

/-- Uniform Bernoulli probability measure `(1 / 2) • dirac false + (1 / 2) • dirac true` on `Bool`.
-/
private noncomputable def unifBoolMeasure : Measure Bool :=
  (2 : ℝ≥0∞)⁻¹ • Measure.dirac false + (2 : ℝ≥0∞)⁻¹ • Measure.dirac true

private lemma unifBoolMeasure_singleton (b : Bool) :
    unifBoolMeasure {b} = (2 : ℝ≥0∞)⁻¹ := by
  unfold unifBoolMeasure
  cases b <;>
    simp [Measure.dirac_apply' _ (measurableSet_singleton _)]

private instance instIsProbabilityMeasureUnifBool : IsProbabilityMeasure unifBoolMeasure := by
  refine ⟨?_⟩
  unfold unifBoolMeasure
  rw [add_apply, smul_apply, smul_apply,
    Measure.dirac_apply_of_mem (Set.mem_univ false),
    Measure.dirac_apply_of_mem (Set.mem_univ true),
    smul_eq_mul, mul_one, ← two_mul]
  exact ENNReal.mul_inv_cancel (by norm_num) (by norm_num)

/-- Product uniform probability measure on `Fin m → Bool`. -/
private noncomputable def unifCubeMeasure (m : ℕ) : Measure (Fin m → Bool) :=
  Measure.pi fun _ : Fin m ↦ unifBoolMeasure

private instance instIsProbabilityMeasureUnifCube (m : ℕ) :
    IsProbabilityMeasure (unifCubeMeasure m) := by
  unfold unifCubeMeasure
  infer_instance

private lemma unifCubeMeasure_eq_smul_count (m : ℕ) :
    unifCubeMeasure m = ((2 : ℝ≥0∞)⁻¹ ^ m) • Measure.count := by
  refine Measure.ext_of_singleton fun x ↦ ?_
  rw [unifCubeMeasure, Measure.pi_singleton]
  simp only [unifBoolMeasure_singleton, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [smul_apply, Measure.count_apply (measurableSet_singleton x), Set.encard_singleton,
    ENat.toENNReal_one, smul_eq_mul, mul_one]

private lemma unifCubeMeasure_real_singleton (m : ℕ) (x : Fin m → Bool) :
    (unifCubeMeasure m).real {x} = (2 : ℝ)⁻¹ ^ m := by
  rw [measureReal_def, unifCubeMeasure_eq_smul_count, smul_apply,
    Measure.count_apply (measurableSet_singleton x), Set.encard_singleton,
    ENat.toENNReal_one, smul_eq_mul, mul_one, ENNReal.toReal_pow, ENNReal.toReal_inv,
    ENNReal.toReal_ofNat]

/-- Centered coordinate variable `(if x i then 1 else 0) - 1 / 2` on `Fin m → Bool`. -/
private noncomputable def centeredCoord {m : ℕ} (i : Fin m) (x : Fin m → Bool) : ℝ :=
  (if x i then (1 : ℝ) else 0) - 1 / 2

private lemma iIndepFun_centeredCoord (m : ℕ) :
    iIndepFun (centeredCoord (m := m)) (unifCubeMeasure m) := by
  let φ : Fin m → Bool → ℝ := fun _ b ↦ (if b then (1 : ℝ) else 0) - 1 / 2
  have hmeas : ∀ i : Fin m, AEMeasurable (φ i) unifBoolMeasure := fun _ ↦
    Measurable.of_discrete.aemeasurable
  exact iIndepFun_pi (μ := fun _ : Fin m ↦ unifBoolMeasure) hmeas

private lemma integral_centeredCoord_eq_zero {m : ℕ} (i : Fin m) :
    ∫ x, centeredCoord i x ∂(unifCubeMeasure m) = 0 := by
  let g : Bool → ℝ := fun b ↦ (if b then (1 : ℝ) else 0) - 1 / 2
  have hmap : (unifCubeMeasure m).map (Function.eval i) = unifBoolMeasure :=
    (MeasureTheory.measurePreserving_eval (fun _ : Fin m ↦ unifBoolMeasure) i).map_eq
  have heq : centeredCoord i = fun x : Fin m → Bool ↦ g (Function.eval i x) := rfl
  rw [heq, ← integral_map Measurable.of_discrete.aemeasurable
    Measurable.of_discrete.aestronglyMeasurable, hmap]
  rw [integral_fintype Integrable.of_finite]
  simp only [Fintype.univ_bool, Finset.sum_insert (by decide : true ∉ ({false} : Finset Bool)),
    Finset.sum_singleton, measureReal_def, unifBoolMeasure_singleton, ENNReal.toReal_inv,
    ENNReal.toReal_ofNat, smul_eq_mul, g]
  norm_num

private lemma hasSubgaussianMGF_centeredCoord {m : ℕ} (i : Fin m) :
    HasSubgaussianMGF (centeredCoord (m := m) i) ((1 : ℝ≥0) / 4) (unifCubeMeasure m) := by
  have hparam : ((‖(1 / 2 : ℝ) - (-1 / 2 : ℝ)‖₊ / 2) ^ 2 : ℝ≥0) = (1 : ℝ≥0) / 4 := by
    ext
    simp only [NNReal.coe_pow, NNReal.coe_div, NNReal.coe_ofNat, NNReal.coe_one, coe_nnNorm,
      Real.norm_eq_abs]
    norm_num
  rw [← hparam]
  refine hasSubgaussianMGF_of_mem_Icc_of_integral_eq_zero
    (a := -1 / 2) (b := 1 / 2)
    Measurable.of_discrete.aemeasurable
    (ae_of_all _ fun x ↦ ?_)
    (integral_centeredCoord_eq_zero i)
  unfold centeredCoord
  cases x i <;> simp only [↓reduceIte, Bool.false_eq_true, Set.mem_Icc] <;> norm_num

private lemma hasSubgaussianMGF_sum_centeredCoord (m : ℕ) :
    HasSubgaussianMGF (fun x : Fin m → Bool ↦ ∑ i : Fin m, centeredCoord i x)
      ((m : ℝ≥0) / 4) (unifCubeMeasure m) := by
  have hsum_c : (∑ _i : Fin m, ((1 : ℝ≥0) / 4)) = (m : ℝ≥0) / 4 := by
    ext
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      NNReal.coe_mul, NNReal.coe_natCast, NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat]
    ring
  rw [← hsum_c]
  exact HasSubgaussianMGF.sum_of_iIndepFun (iIndepFun_centeredCoord m)
    (s := Finset.univ) (fun i _ ↦ hasSubgaussianMGF_centeredCoord i)

private lemma measureReal_abs_sum_centeredCoord_ge_le {m : ℕ} (hm : 1 ≤ m) {u : ℝ} (hu : 0 ≤ u) :
    (unifCubeMeasure m).real {x : Fin m → Bool | u ≤ |∑ i : Fin m, centeredCoord i x|} ≤
      2 * Real.exp (-2 * u ^ 2 / (m : ℝ)) := by
  set S : (Fin m → Bool) → ℝ := fun x ↦ ∑ i : Fin m, centeredCoord i x
  have hS : HasSubgaussianMGF S ((m : ℝ≥0) / 4) (unifCubeMeasure m) :=
    hasSubgaussianMGF_sum_centeredCoord m
  have hsub : {x : Fin m → Bool | u ≤ |S x|} ⊆ {x | u ≤ S x} ∪ {x | u ≤ -S x} := fun x hx ↦ by
    have hxu : u ≤ |S x| := hx
    rcases le_abs.mp hxu with h1 | h2
    · exact Or.inl h1
    · exact Or.inr h2
  have h1 : (unifCubeMeasure m).real {x | u ≤ S x} ≤
      Real.exp (-u ^ 2 / (2 * (((m : ℝ≥0) / 4 : ℝ≥0) : ℝ))) :=
    hS.measure_ge_le hu
  have h2 : (unifCubeMeasure m).real {x | u ≤ -S x} ≤
      Real.exp (-u ^ 2 / (2 * (((m : ℝ≥0) / 4 : ℝ≥0) : ℝ))) :=
    hS.neg.measure_ge_le hu
  have hexp_eq : -u ^ 2 / (2 * (((m : ℝ≥0) / 4 : ℝ≥0) : ℝ)) = -2 * u ^ 2 / (m : ℝ) := by
    have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    push_cast
    field_simp [hm_ne]
    ring
  rw [hexp_eq] at h1 h2
  calc
    (unifCubeMeasure m).real {x | u ≤ |S x|}
      ≤ (unifCubeMeasure m).real ({x | u ≤ S x} ∪ {x | u ≤ -S x}) :=
          measureReal_mono hsub
    _ ≤ (unifCubeMeasure m).real {x | u ≤ S x} + (unifCubeMeasure m).real {x | u ≤ -S x} :=
          measureReal_union_le _ _
    _ ≤ Real.exp (-2 * u ^ 2 / (m : ℝ)) + Real.exp (-2 * u ^ 2 / (m : ℝ)) :=
          add_le_add h1 h2
    _ = 2 * Real.exp (-2 * u ^ 2 / (m : ℝ)) := by ring

private lemma sum_centeredCoord_eq_card {m : ℕ} (x : Fin m → Bool) :
    (∑ i : Fin m, centeredCoord i x) =
      ((Finset.univ.filter fun i : Fin m ↦ x i = true).card : ℝ) - (m : ℝ) / 2 := by
  unfold centeredCoord
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have h1 : (∑ i : Fin m, if x i = true then (1 : ℝ) else 0) =
      ((Finset.univ.filter fun i : Fin m ↦ x i = true).card : ℝ) := by
    rw [Finset.sum_boole]
  rw [h1]
  ring

private lemma return_prob_even_eq_moment {m : ℕ} (hm : 1 ≤ m) (k' : ℕ) (x : Fin m → Bool) :
    ((hypercubeWalk m ^ (2 * k')) x {x}).toReal =
      (2 / (m : ℝ)) ^ (2 * k') *
        ∫ y, |∑ i : Fin m, centeredCoord i y| ^ (2 * k') ∂(unifCubeMeasure m) := by
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [hypercubeWalk_pow_apply_singleton_self_eq hm (2 * k') x]
  rw [integral_fintype Integrable.of_finite]
  simp_rw [unifCubeMeasure_real_singleton, smul_eq_mul, ← Finset.mul_sum]
  rw [mul_left_comm ((2 / (m : ℝ)) ^ (2 * k')) ((2 : ℝ)⁻¹ ^ m)]
  congr 1
  rw [Finset.mul_sum]
  simp_rw [← mul_pow]
  set g : (Fin m → Bool) → ℕ := fun y ↦ (Finset.univ.filter fun i : Fin m ↦ y i = true).card
  have hpoint : ∀ y : Fin m → Bool,
      ((2 / (m : ℝ)) * |∑ i : Fin m, centeredCoord i y|) ^ (2 * k') =
        (1 - 2 * (g y : ℝ) / (m : ℝ)) ^ (2 * k') := fun y ↦ by
    have habs_pow : ∀ a : ℝ, |a| ^ (2 * k') = a ^ (2 * k') := fun a ↦ by
      rw [pow_mul, sq_abs, ← pow_mul]
    have h2pos : (0 : ℝ) ≤ 2 / (m : ℝ) := by positivity
    rw [← abs_of_nonneg h2pos, ← abs_mul, habs_pow, sum_centeredCoord_eq_card]
    have hbase : (2 / (m : ℝ)) * ((g y : ℝ) - (m : ℝ) / 2) =
        -(1 - 2 * (g y : ℝ) / (m : ℝ)) := by
      field_simp [hm_ne]
      ring
    rw [hbase, Even.neg_pow (even_two_mul k')]
  simp_rw [hpoint]
  rw [← Finset.sum_fiberwise_of_maps_to (g := g) (t := Finset.range (m + 1))
    (fun y _ ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le (by
      simpa [g] using Finset.card_le_univ (Finset.univ.filter fun i : Fin m ↦ y i = true))))]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Finset.sum_congr rfl fun y hy ↦ by rw [(Finset.mem_filter.mp hy).2]]
  rw [Finset.sum_const, nsmul_eq_mul]
  congr 1
  have hbij : (Finset.univ.filter fun y : Fin m → Bool ↦ g y = k).card =
      ((Finset.univ : Finset (Fin m)).powersetCard k).card := by
    refine Finset.card_bij (fun y _ ↦ Finset.univ.filter fun i : Fin m ↦ y i = true)
      (fun y hy ↦ Finset.mem_powersetCard.mpr
        ⟨Finset.subset_univ _, (Finset.mem_filter.mp hy).2⟩)
      (fun y₁ _ y₂ _ h ↦ funext fun i ↦ ?_)
      (fun S hS ↦ ⟨fun i ↦ decide (i ∈ S), ?_, ?_⟩)
    · have hmem := Finset.ext_iff.mp h i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hmem
      cases h1 : y₁ i <;> cases h2 : y₂ i <;> simp_all
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, g, decide_eq_true_eq,
        Finset.filter_mem_eq_inter, Finset.univ_inter]
      exact (Finset.mem_powersetCard.mp hS).2
    · ext i
      simp
  rw [hbij, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

private lemma integral_abs_sum_centeredCoord_even_pow_le {m k' : ℕ} (hm : 1 ≤ m) (hk' : 1 ≤ k') :
    ∫ y, |∑ i : Fin m, centeredCoord i y| ^ (2 * k') ∂(unifCubeMeasure m) ≤
      2 * ((m : ℝ) / 2) ^ k' * (Nat.factorial k' : ℝ) := by
  set f : (Fin m → Bool) → ℝ := fun y ↦ |∑ i : Fin m, centeredCoord i y|
  set p : ℝ := ((2 * k' : ℕ) : ℝ)
  have hp_pos : 0 < p := by
    dsimp only [p]
    exact_mod_cast (by omega : 0 < 2 * k')
  have hf_nn : 0 ≤ᵐ[unifCubeMeasure m] f := ae_of_all _ fun y ↦ abs_nonneg _
  have hf_int : Integrable (fun y ↦ f y ^ (2 * k')) (unifCubeMeasure m) := Integrable.of_finite
  have hofReal_int :
      ENNReal.ofReal (∫ y, f y ^ (2 * k') ∂(unifCubeMeasure m)) =
        ∫⁻ y, ENNReal.ofReal (f y ^ p) ∂(unifCubeMeasure m) := by
    rw [ofReal_integral_eq_lintegral_ofReal hf_int
      (ae_of_all _ fun y ↦ pow_nonneg (abs_nonneg _) _)]
    refine lintegral_congr fun y ↦ ?_
    dsimp only [p]
    rw [Real.rpow_natCast]
  have hlayer := lintegral_rpow_eq_lintegral_meas_le_mul (unifCubeMeasure m)
    hf_nn Measurable.of_discrete.aemeasurable hp_pos
  set b : ℝ := 2 / (m : ℝ)
  have hb_pos : 0 < b := by
    dsimp only [b]
    positivity
  let g : ℝ → ℝ := fun t ↦ 2 * (t ^ (p - 1) * Real.exp (-b * t ^ 2))
  have hg_int_raw :
      IntegrableOn (fun t : ℝ ↦ t ^ (p - 1) * Real.exp (-b * t ^ 2)) (Ioi 0) volume := by
    have hcongr : Set.EqOn (fun t : ℝ ↦ t ^ (p - 1) * Real.exp (-b * t ^ (2 : ℝ)))
        (fun t : ℝ ↦ t ^ (p - 1) * Real.exp (-b * t ^ 2)) (Ioi 0) := fun t _ ↦ by
      dsimp only
      rw [Real.rpow_two]
    have hval := integral_rpow_mul_exp_neg_mul_rpow (p := 2) (q := p - 1) (b := b)
      zero_lt_two (by linarith) hb_pos
    have hne : ∫ t in Ioi (0 : ℝ), t ^ (p - 1) * Real.exp (-b * t ^ (2 : ℝ)) ≠ 0 := by
      rw [hval]
      have hgam_pos : 0 < Real.Gamma ((p - 1 + 1) / 2) :=
        Real.Gamma_pos_of_pos (by linarith)
      exact mul_ne_zero (mul_ne_zero (Real.rpow_pos_of_pos hb_pos _).ne' (by norm_num)) hgam_pos.ne'
    have hint2 : IntegrableOn (fun t : ℝ ↦ t ^ (p - 1) * Real.exp (-b * t ^ (2 : ℝ)))
        (Ioi 0) volume := Integrable.of_integral_ne_zero hne
    exact hint2.congr_fun hcongr measurableSet_Ioi
  have hg_int : IntegrableOn g (Ioi 0) volume := hg_int_raw.const_mul 2
  have hg_nn : 0 ≤ᵐ[volume.restrict (Ioi 0)] g := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    dsimp only [g]
    exact mul_nonneg zero_le_two
      (mul_nonneg (Real.rpow_nonneg (mem_Ioi.mp ht).le _) (Real.exp_nonneg _))
  have hmeas_le : ∀ᵐ t ∂volume.restrict (Ioi (0 : ℝ)),
      unifCubeMeasure m {y | t ≤ f y} * ENNReal.ofReal (t ^ (p - 1)) ≤ ENNReal.ofReal (g t) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht_pos : 0 < t := mem_Ioi.mp ht
    have htail := measureReal_abs_sum_centeredCoord_ge_le hm ht_pos.le
    have hmu_eq : unifCubeMeasure m {y | t ≤ f y} =
        ENNReal.ofReal ((unifCubeMeasure m).real {y | t ≤ f y}) :=
      (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm
    rw [hmu_eq, ← ENNReal.ofReal_mul measureReal_nonneg]
    refine ENNReal.ofReal_le_ofReal ?_
    have h1 := mul_le_mul_of_nonneg_right htail (Real.rpow_nonneg ht_pos.le (p - 1))
    refine h1.trans_eq ?_
    dsimp only [g, b]
    have hexp : -2 * t ^ 2 / (m : ℝ) = -(2 / (m : ℝ)) * t ^ 2 := by ring
    rw [hexp]
    ring
  have hlint_le :
      ∫⁻ y, ENNReal.ofReal (f y ^ p) ∂(unifCubeMeasure m) ≤
        ENNReal.ofReal (p * ∫ t in Ioi (0 : ℝ), g t) := by
    rw [hlayer, ENNReal.ofReal_mul hp_pos.le,
      ofReal_integral_eq_lintegral_ofReal hg_int hg_nn]
    exact mul_le_mul_right (lintegral_mono_ae hmeas_le) _
  have hrhs_nonneg : 0 ≤ p * ∫ t in Ioi (0 : ℝ), g t :=
    mul_nonneg hp_pos.le (setIntegral_nonneg measurableSet_Ioi fun t ht ↦
      mul_nonneg zero_le_two
        (mul_nonneg (Real.rpow_nonneg (mem_Ioi.mp ht).le _) (Real.exp_nonneg _)))
  have hreal_le : ∫ y, f y ^ (2 * k') ∂(unifCubeMeasure m) ≤ p * ∫ t in Ioi (0 : ℝ), g t := by
    rw [← ENNReal.ofReal_le_ofReal_iff hrhs_nonneg, hofReal_int]
    exact hlint_le
  refine hreal_le.trans_eq ?_
  have hval : ∫ t in Ioi (0 : ℝ), g t =
      2 * (b ^ (-(p - 1 + 1) / 2) * (1 / 2) * Real.Gamma ((p - 1 + 1) / 2)) := by
    dsimp only [g]
    rw [integral_const_mul]
    congr 1
    have hcongr : Set.EqOn (fun t : ℝ ↦ t ^ (p - 1) * Real.exp (-b * t ^ 2))
        (fun t : ℝ ↦ t ^ (p - 1) * Real.exp (-b * t ^ (2 : ℝ))) (Ioi 0) := fun t _ ↦ by
      dsimp only
      rw [Real.rpow_two]
    rw [setIntegral_congr_fun measurableSet_Ioi hcongr,
      integral_rpow_mul_exp_neg_mul_rpow zero_lt_two (by linarith) hb_pos]
  rw [hval]
  have hp_div : (p - 1 + 1) / 2 = (k' : ℝ) := by
    dsimp only [p]
    push_cast
    ring
  have hp_neg_div : -(p - 1 + 1) / 2 = -(k' : ℝ) := by
    dsimp only [p]
    push_cast
    ring
  rw [hp_div, hp_neg_div]
  have hgam : (k' : ℝ) * Real.Gamma (k' : ℝ) = (Nat.factorial k' : ℝ) := by
    have hk_ne : (k' : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [← Real.Gamma_add_one hk_ne, Real.Gamma_nat_eq_factorial]
  have hb_pow : b ^ (-(k' : ℝ)) = ((m : ℝ) / 2) ^ k' := by
    rw [Real.rpow_neg hb_pos.le, Real.rpow_natCast, ← inv_pow]
    congr 1
    dsimp only [b]
    rw [inv_div]
  have hp_eq : p = 2 * (k' : ℝ) := by
    dsimp only [p]
    push_cast
    rfl
  rw [hb_pow, hp_eq]
  calc
    2 * (k' : ℝ) * (2 * (((m : ℝ) / 2) ^ k' * (1 / 2) * Real.Gamma (k' : ℝ)))
      = 2 * ((m : ℝ) / 2) ^ k' * ((k' : ℝ) * Real.Gamma (k' : ℝ)) := by ring
    _ = 2 * ((m : ℝ) / 2) ^ k' * (Nat.factorial k' : ℝ) := by rw [hgam]

/-- **Universal subgaussian upper bound on the `t`-step hypercube return probability.**
For every dimension `1 ≤ m`, step count `t : ℕ`, and vertex `x : Fin m → Bool`,
`((hypercubeWalk m ^ t) x {x}).toReal ≤ 2 * ((t : ℝ) / m) ^ ((t : ℝ) / 2)`. -/
theorem hypercubeWalk_pow_apply_singleton_self_le {m : ℕ} (hm : 1 ≤ m)
    (t : ℕ) (x : Fin m → Bool) :
    ((hypercubeWalk m ^ t) x {x}).toReal ≤ 2 * ((t : ℝ) / (m : ℝ)) ^ ((t : ℝ) / 2) := by
  rcases Nat.even_or_odd t with ⟨k', hk'⟩ | hodd
  · rw [← two_mul] at hk'
    subst hk'
    rcases eq_or_lt_of_le (Nat.zero_le k') with rfl | hk'_pos
    · simp only [mul_zero, pow_zero, Kernel.one_def, Kernel.id_apply,
        Measure.dirac_apply_of_mem (Set.mem_singleton x), ENNReal.toReal_one, Nat.cast_zero,
        zero_div, Real.rpow_zero, mul_one]
      norm_num
    · have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
      have hm_ne : (m : ℝ) ≠ 0 := hm_pos.ne'
      rw [return_prob_even_eq_moment hm k' x]
      have hmom := integral_abs_sum_centeredCoord_even_pow_le hm hk'_pos
      have hfac : (Nat.factorial k' : ℝ) ≤ (k' : ℝ) ^ k' := by
        exact_mod_cast Nat.factorial_le_pow k'
      calc
        (2 / (m : ℝ)) ^ (2 * k') *
            ∫ y, |∑ i : Fin m, centeredCoord i y| ^ (2 * k') ∂(unifCubeMeasure m)
          ≤ (2 / (m : ℝ)) ^ (2 * k') * (2 * ((m : ℝ) / 2) ^ k' * (Nat.factorial k' : ℝ)) :=
              mul_le_mul_of_nonneg_left hmom (by positivity)
        _ ≤ (2 / (m : ℝ)) ^ (2 * k') * (2 * ((m : ℝ) / 2) ^ k' * (k' : ℝ) ^ k') := by
              gcongr
        _ = 2 * ((2 * (k' : ℝ)) / (m : ℝ)) ^ k' := by
              have hbase : (2 / (m : ℝ)) ^ 2 * ((m : ℝ) / 2) * (k' : ℝ) =
                  (2 * (k' : ℝ)) / (m : ℝ) := by
                field_simp [hm_ne]
              calc
                (2 / (m : ℝ)) ^ (2 * k') * (2 * ((m : ℝ) / 2) ^ k' * (k' : ℝ) ^ k')
                  = 2 * (((2 / (m : ℝ)) ^ 2) ^ k' * ((m : ℝ) / 2) ^ k' * (k' : ℝ) ^ k') := by
                      rw [pow_mul]
                      ring
                _ = 2 * (((2 / (m : ℝ)) ^ 2 * ((m : ℝ) / 2) * (k' : ℝ)) ^ k') := by
                      rw [← mul_pow, ← mul_pow]
                _ = 2 * ((2 * (k' : ℝ)) / (m : ℝ)) ^ k' := by rw [hbase]
        _ = 2 * (((2 * k' : ℕ) : ℝ) / (m : ℝ)) ^ (((2 * k' : ℕ) : ℝ) / 2) := by
              have hexp : (((2 * k' : ℕ) : ℝ) / 2) = (k' : ℝ) := by
                push_cast; ring
              rw [hexp, Real.rpow_natCast]
              push_cast
              rfl
  · rw [hypercubeWalk_pow_apply_singleton_self_of_odd hm hodd x]
    exact mul_nonneg zero_le_two (Real.rpow_nonneg (by positivity) _)

/-- Specialization of `hypercubeWalk_pow_apply_singleton_self_le` to the origin vertex `⊥`. -/
theorem hypercubeWalk_pow_apply_bot_singleton_le {m : ℕ} (hm : 1 ≤ m) (t : ℕ) :
    ((hypercubeWalk m ^ t) ⊥ {⊥}).toReal ≤ 2 * ((t : ℝ) / (m : ℝ)) ^ ((t : ℝ) / 2) :=
  hypercubeWalk_pow_apply_singleton_self_le hm t ⊥

end SubgaussianReturnBound

/-! ### 3. Concrete evaluations -/

section Examples

/-- Concrete evaluation at `m = 2, t = 2`: on the `2`-cube, the `2`-step return probability to `⊥`
is `1 / 2`, which satisfies the subgaussian bound `1 / 2 ≤ 2 * (2 / 2) ^ (2 / 2) = 2`. -/
theorem hypercubeWalk_two_pow_two_apply_bot :
    ((hypercubeWalk 2 ^ 2) ⊥ {⊥}).toReal = 1 / 2 ∧
      ((hypercubeWalk 2 ^ 2) ⊥ {⊥}).toReal ≤ 2 * ((2 : ℝ) / 2) ^ ((2 : ℝ) / 2) := by
  have heq : ((hypercubeWalk 2 ^ 2) ⊥ {⊥}).toReal = 1 / 2 := by
    rw [hypercubeWalk_pow_apply_bot_singleton_eq (by omega) 2]
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
    norm_num [Nat.choose]
  exact ⟨heq, hypercubeWalk_pow_apply_bot_singleton_le (by omega) 2⟩

/-- Degenerate evaluation at `m = 0` and `t = 1`: `hypercubeWalk 0` is the identity Dirac kernel on
the singleton space `Fin 0 → Bool`, so `((hypercubeWalk 0 ^ 1) ⊥ {⊥}).toReal = 1`, whereas the
formal right-hand side `2 * ((1 : ℝ) / 0) ^ ((1 : ℝ) / 2)` evaluates to `0` by Lean's convention
`1 / 0 = 0`, showing why `1 ≤ m` is required in the Lean statement. -/
theorem hypercubeWalk_zero_pow_one_apply_bot_gt :
    ((hypercubeWalk 0 ^ 1) ⊥ {⊥}).toReal = 1 ∧
      2 * ((1 : ℝ) / (0 : ℝ)) ^ ((1 : ℝ) / 2) = 0 ∧
      2 * ((1 : ℝ) / (0 : ℝ)) ^ ((1 : ℝ) / 2) < ((hypercubeWalk 0 ^ 1) ⊥ {⊥}).toReal := by
  have h1 : ((hypercubeWalk 0 ^ 1) ⊥ {⊥}).toReal = 1 := by
    rw [pow_one, hypercubeWalk_zero, Measure.dirac_apply_of_mem (Set.mem_singleton _),
      ENNReal.toReal_one]
  have h2 : 2 * ((1 : ℝ) / (0 : ℝ)) ^ ((1 : ℝ) / 2) = 0 := by
    rw [div_zero, Real.zero_rpow (by norm_num), mul_zero]
  exact ⟨h1, h2, by linarith⟩

end Examples

end ProbabilityTheory
