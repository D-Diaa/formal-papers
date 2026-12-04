module

public import PaperLib.Probability.FunctionalLimit.BrownianGluing
public import PaperLib.Probability.ParabolicSPDE.ShigaBox

import Mathlib.Probability.Independence.Integration
import TauCeti.Probability.Independence.InfinitePi

/-!
# Glued Pre-Limit Walks, Past-Future Coin Splitting, and Block i.i.d. Laws

This module develops the pre-limit Brownian walks and coin-space independence infrastructure:

1. **Glued pre-limit walks (`shigaWalkBeta`, `shigaWalkW`)**: exact global broken-line formulas,
   grid-node evaluations, deterministic `√δ_n` shift bounds, and uniform `L^{2p}` BDG moments.
2. **Past-future coin splitting (`shigaPastSet`, `shigaFutureSet`, `FactorsThroughSet`)**:
   independence of past and future coin blocks, exact first- and second-order Rademacher
   orthogonality, past factorization of `shigaDiscU`, `shigaDiscZ`, `shigaInterpZ`, and walks,
   and future factorization of shifted walk increments.
3. **Block i.i.d. laws (`shigaBlockFamily`)**: joint independence and identical Donsker-walk
   distribution across all `(mode, unit-time block, channel)` coordinates.
-/

@[expose] public section

noncomputable section

open Filter Finset MeasureTheory ProbabilityTheory Real Set Topology TauCeti
open scoped ENNReal NNReal Topology

namespace ProbabilityTheory.Shiga

/-! ### Section 1: Glued Pre-Limit Walks `shigaWalkBeta` and `shigaWalkW` -/

section GluedWalks

/-- Integrability of the two-sided exponential decay weight `y ↦ exp (-a * |y|)` for `a > 0`. -/
lemma integrable_exp_neg_mul_abs {a : ℝ} (ha : 0 < a) :
    Integrable (fun y : ℝ ↦ exp (-a * |y|)) volume := by
  have h1 : IntegrableOn (fun y : ℝ ↦ exp (-a * |y|)) (Set.Iic 0) volume := by
    refine (integrableOn_exp_mul_Iic ha 0).congr_fun (fun y hy ↦ ?_) measurableSet_Iic
    rw [abs_of_nonpos hy]; ring_nf
  have h2 : IntegrableOn (fun y : ℝ ↦ exp (-a * |y|)) (Set.Ioi 0) volume := by
    refine (integrableOn_exp_mul_Ioi (neg_lt_zero.2 ha) 0).congr_fun
      (fun y hy ↦ ?_) measurableSet_Ioi
    rw [abs_of_pos hy]
  rw [← integrableOn_univ, ← Set.Iic_union_Ioi (a := (0 : ℝ))]
  exact h1.union h2

private lemma sum_range_block_eq {α : Type*} [AddCommMonoid α] (N : ℕ) (f : ℕ → α) :
    ∀ M : ℕ, ∑ m ∈ range M, ∑ i ∈ range N, f (m * N + i) = ∑ j ∈ range (M * N), f j
  | 0 => by simp
  | M + 1 => by
    rw [Finset.sum_range_succ, sum_range_block_eq N f M, Nat.succ_mul, Finset.sum_range_add]

private lemma gluedWienerProcess_donskerBlock_eq {N : ℕ} (hN : 1 ≤ N)
    (X : ℕ → ShigaCoin → ℝ) (t : ℝ≥0) (ω : ShigaCoin) :
    gluedWienerProcess t (fun m ↦ donskerWalk N (fun i ω' ↦ X (m * N + i) ω') ω) =
      (√(N : ℝ))⁻¹ *
        (∑ j ∈ range ⌊(N : ℝ) * (t : ℝ)⌋₊, X j ω +
          ((N : ℝ) * (t : ℝ) - (⌊(N : ℝ) * (t : ℝ)⌋₊ : ℝ)) *
            X ⌊(N : ℝ) * (t : ℝ)⌋₊ ω) := by
  set M : ℕ := ⌊(t : ℝ)⌋₊
  set u : ℝ := (t : ℝ) - (M : ℝ)
  have hu0 : 0 ≤ u := sub_nonneg.2 (Nat.floor_le t.2)
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.2 hN
  set r : ℕ := ⌊(N : ℝ) * u⌋₊
  have ht_eq : (N : ℝ) * (t : ℝ) = (M : ℝ) * (N : ℝ) + (N : ℝ) * u := by
    dsimp only [u]; ring
  have hfl : ⌊(N : ℝ) * (t : ℝ)⌋₊ = M * N + r := by
    refine (Nat.floor_eq_iff (mul_nonneg hNpos.le t.2)).2 ⟨?_, ?_⟩
    · have hrle : (r : ℝ) ≤ (N : ℝ) * u := Nat.floor_le (mul_nonneg hNpos.le hu0)
      calc ((M * N + r : ℕ) : ℝ) = (M : ℝ) * (N : ℝ) + (r : ℝ) := by push_cast; rfl
        _ ≤ (M : ℝ) * (N : ℝ) + (N : ℝ) * u := add_le_add le_rfl hrle
        _ = (N : ℝ) * (t : ℝ) := ht_eq.symm
    · have hrlt : (N : ℝ) * u < (r : ℝ) + 1 := Nat.lt_floor_add_one ((N : ℝ) * u)
      calc (N : ℝ) * (t : ℝ) = (M : ℝ) * (N : ℝ) + (N : ℝ) * u := ht_eq
        _ < (M : ℝ) * (N : ℝ) + ((r : ℝ) + 1) := add_lt_add_of_le_of_lt le_rfl hrlt
        _ = ((M * N + r : ℕ) : ℝ) + 1 := by push_cast; ring
  have hfrac : (N : ℝ) * (t : ℝ) - ((M * N + r : ℕ) : ℝ) = (N : ℝ) * u - (r : ℝ) := by
    push_cast; dsimp only [u]; ring
  rw [gluedWienerProcess_def]
  simp only [donskerWalk_apply_one, donskerWalk_apply_zero, sub_zero]
  simp only [donskerWalk_apply, brokenLine_apply, smul_eq_mul]
  rw [← Finset.mul_sum, sum_range_block_eq N (fun j ↦ X j ω) M, ← mul_add, ← add_assoc,
    ← Finset.sum_range_add (fun j ↦ X j ω) (M * N) r, hfl, hfrac]

/-- Glued continuous pre-limit walk for the `k`-th first-channel Brownian coordinate `β_k`. -/
def shigaWalkBeta (b : HilbertBasis ℕ ℝ (Lp ℝ 2 (volume : Measure ℝ)))
    (M_h : ℝ) (n k : ℕ) (t : ℝ≥0) (ω : ShigaCoin) : ℝ :=
  gluedWienerProcess t (fun m ↦ shigaBetaBlock b M_h n k m ω)

/-- Glued continuous pre-limit walk for the `k`-th second-channel Brownian coordinate `w_k`. -/
def shigaWalkW (b : HilbertBasis ℕ ℝ (Lp ℝ 2 (volume : Measure ℝ)))
    (M_h : ℝ) (n k : ℕ) (t : ℝ≥0) (ω : ShigaCoin) : ℝ :=
  gluedWienerProcess t (fun m ↦ shigaWBlock b M_h n k m ω)

@[simp] lemma shigaWalkBeta_zero (b : HilbertBasis ℕ ℝ (Lp ℝ 2 (volume : Measure ℝ)))
    (M_h : ℝ) (n k : ℕ) (ω : ShigaCoin) :
    shigaWalkBeta b M_h n k 0 ω = 0 :=
  gluedWienerProcess_zero _

@[simp] lemma shigaWalkW_zero (b : HilbertBasis ℕ ℝ (Lp ℝ 2 (volume : Measure ℝ)))
    (M_h : ℝ) (n k : ℕ) (ω : ShigaCoin) :
    shigaWalkW b M_h n k 0 ω = 0 :=
  gluedWienerProcess_zero _

lemma continuous_shigaWalkBeta (b : HilbertBasis ℕ ℝ (Lp ℝ 2 (volume : Measure ℝ)))
    (M_h : ℝ) (n k : ℕ) (ω : ShigaCoin) :
    Continuous (fun t : ℝ≥0 ↦ shigaWalkBeta b M_h n k t ω) :=
  continuous_gluedWienerProcess _

lemma continuous_shigaWalkW (b : HilbertBasis ℕ ℝ (Lp ℝ 2 (volume : Measure ℝ)))
    (M_h : ℝ) (n k : ℕ) (ω : ShigaCoin) :
    Continuous (fun t : ℝ≥0 ↦ shigaWalkW b M_h n k t ω) :=
  continuous_gluedWienerProcess _

lemma measurable_shigaWalkBeta (b : HilbertBasis ℕ ℝ (Lp ℝ 2 (volume : Measure ℝ)))
    (M_h : ℝ) (n k : ℕ) (t : ℝ≥0) :
    Measurable (shigaWalkBeta b M_h n k t) :=
  (measurable_gluedWienerProcess t).comp
    (Measurable.of_eval fun m ↦ measurable_shigaBetaBlock b M_h n k m)

lemma measurable_shigaWalkW (b : HilbertBasis ℕ ℝ (Lp ℝ 2 (volume : Measure ℝ)))
    (M_h : ℝ) (n k : ℕ) (t : ℝ≥0) :
    Measurable (shigaWalkW b M_h n k t) :=
  (measurable_gluedWienerProcess t).comp
    (Measurable.of_eval fun m ↦ measurable_shigaWBlock b M_h n k m)

lemma shigaStepSize_eq_inv (b : HilbertBasis ℕ ℝ (Lp ℝ 2 (volume : Measure ℝ)))
    (M_h : ℝ) (n : ℕ) :
    shigaStepSize b M_h n = ((shigaStepsPerUnit b M_h n : ℝ))⁻¹ := by
  have h : shigaStepSize b M_h n = 1 / (shigaStepsPerUnit b M_h n : ℝ) := rfl
  rw [h, one_div]

lemma sqrt_shigaStepSize_eq_inv_sqrt (b : HilbertBasis ℕ ℝ (Lp ℝ 2 (volume : Measure ℝ)))
    (M_h : ℝ) (n : ℕ) :
    √(shigaStepSize b M_h n) = (√(shigaStepsPerUnit b M_h n : ℝ))⁻¹ := by
  rw [shigaStepSize_eq_inv, Real.sqrt_inv]

/-- Exact global broken-line formula for `shigaWalkBeta`. -/
lemma shigaWalkBeta_eq (b : HilbertBasis ℕ ℝ (Lp ℝ 2 (volume : Measure ℝ)))
    (M_h : ℝ) (n k : ℕ) (t : ℝ≥0) (ω : ShigaCoin) :
    shigaWalkBeta b M_h n k t ω =
      √(shigaStepSize b M_h n) *
        (∑ j ∈ range ⌊(shigaStepsPerUnit b M_h n : ℝ) * (t : ℝ)⌋₊, shigaXi j k ω +
          ((shigaStepsPerUnit b M_h n : ℝ) * (t : ℝ) -
            (⌊(shigaStepsPerUnit b M_h n : ℝ) * (t : ℝ)⌋₊ : ℝ)) *
            shigaXi ⌊(shigaStepsPerUnit b M_h n : ℝ) * (t : ℝ)⌋₊ k ω) := by
  rw [sqrt_shigaStepSize_eq_inv_sqrt]
  exact gluedWienerProcess_donskerBlock_eq (shigaStepsPerUnit_pos b M_h n)
    (fun j ω' ↦ shigaXi j k ω') t ω

/-- Exact global broken-line formula for `shigaWalkW`. -/
lemma shigaWalkW_eq (b : HilbertBasis ℕ ℝ (Lp ℝ 2 (volume : Measure ℝ)))
    (M_h : ℝ) (n k : ℕ) (t : ℝ≥0) (ω : ShigaCoin) :
    shigaWalkW b M_h n k t ω =
      √(shigaStepSize b M_h n) *
        (∑ j ∈ range ⌊(shigaStepsPerUnit b M_h n : ℝ) * (t : ℝ)⌋₊, shigaEta j k ω +
          ((shigaStepsPerUnit b M_h n : ℝ) * (t : ℝ) -
            (⌊(shigaStepsPerUnit b M_h n : ℝ) * (t : ℝ)⌋₊ : ℝ)) *
            shigaEta ⌊(shigaStepsPerUnit b M_h n : ℝ) * (t : ℝ)⌋₊ k ω) := by
  rw [sqrt_shigaStepSize_eq_inv_sqrt]
  exact gluedWienerProcess_donskerBlock_eq (shigaStepsPerUnit_pos b M_h n)
    (fun j ω' ↦ shigaEta j k ω') t ω

/-- Nonnegative grid time `m * δ_n` associated with step index `m`. -/
def shigaGridTime (b : HilbertBasis ℕ ℝ (Lp ℝ 2 (volume : Measure ℝ)))
    (M_h : ℝ) (n m : ℕ) : ℝ≥0 :=
  ⟨(m : ℝ) * shigaStepSize b M_h n,
    mul_nonneg (Nat.cast_nonneg m) (shigaStepSize_pos b M_h n).le⟩

@[simp] lemma coe_shigaGridTime (b : HilbertBasis ℕ ℝ (Lp ℝ 2 (volume : Measure ℝ)))
    (M_h : ℝ) (n m : ℕ) :
    (shigaGridTime b M_h n m : ℝ) = (m : ℝ) * shigaStepSize b M_h n := rfl

@[simp] lemma shigaGridTime_zero (b : HilbertBasis ℕ ℝ (Lp ℝ 2 (volume : Measure ℝ)))
    (M_h : ℝ) (n : ℕ) :
    shigaGridTime b M_h n 0 = 0 := by
  ext; simp

lemma stepsPerUnit_mul_gridTime (b : HilbertBasis ℕ ℝ (Lp ℝ 2 (volume : Measure ℝ)))
    (M_h : ℝ) (n m : ℕ) :
    (shigaStepsPerUnit b M_h n : ℝ) * (shigaGridTime b M_h n m : ℝ) = (m : ℝ) := by
  have hNne : (shigaStepsPerUnit b M_h n : ℝ) ≠ 0 :=
    (Nat.cast_pos.2 (shigaStepsPerUnit_pos b M_h n)).ne'
  rw [coe_shigaGridTime, shigaStepSize_eq_inv, mul_left_comm, mul_inv_cancel₀ hNne, mul_one]

/-- Grid-node evaluation of `shigaWalkBeta`. -/
lemma shigaWalkBeta_grid (b : HilbertBasis ℕ ℝ (Lp ℝ 2 (volume : Measure ℝ)))
    (M_h : ℝ) (n k m : ℕ) (ω : ShigaCoin) :
    shigaWalkBeta b M_h n k (shigaGridTime b M_h n m) ω =
      √(shigaStepSize b M_h n) * ∑ j ∈ range m, shigaXi j k ω := by
  rw [shigaWalkBeta_eq, stepsPerUnit_mul_gridTime, Nat.floor_natCast, sub_self, zero_mul, add_zero]

/-- Grid-node evaluation of `shigaWalkW`. -/
lemma shigaWalkW_grid (b : HilbertBasis ℕ ℝ (Lp ℝ 2 (volume : Measure ℝ)))
    (M_h : ℝ) (n k m : ℕ) (ω : ShigaCoin) :
    shigaWalkW b M_h n k (shigaGridTime b M_h n m) ω =
      √(shigaStepSize b M_h n) * ∑ j ∈ range m, shigaEta j k ω := by
  rw [shigaWalkW_eq, stepsPerUnit_mul_gridTime, Nat.floor_natCast, sub_self, zero_mul, add_zero]

private lemma abs_walk_sub_grid_succ_le_aux {δ : ℝ} {N : ℕ}
    {X : ℕ → ℝ} (hX : ∀ j, |X j| = 1) (s : ℝ≥0) :
    |√δ * (∑ j ∈ range (⌊(N : ℝ) * (s : ℝ)⌋₊ + 1), X j) -
      √δ * (∑ j ∈ range ⌊(N : ℝ) * (s : ℝ)⌋₊, X j +
        ((N : ℝ) * (s : ℝ) - (⌊(N : ℝ) * (s : ℝ)⌋₊ : ℝ)) *
          X ⌊(N : ℝ) * (s : ℝ)⌋₊)| ≤ √δ := by
  set m : ℕ := ⌊(N : ℝ) * (s : ℝ)⌋₊
  set θ : ℝ := (N : ℝ) * (s : ℝ) - (m : ℝ)
  have hθ0 : 0 ≤ θ := sub_nonneg.2 (Nat.floor_le (mul_nonneg (Nat.cast_nonneg N) s.2))
  have hθ1 : θ ≤ 1 := (sub_lt_iff_lt_add'.2 (Nat.lt_floor_add_one _)).le
  rw [Finset.sum_range_succ]
  have hdiff : √δ * ((∑ j ∈ range m, X j) + X m) -
      √δ * ((∑ j ∈ range m, X j) + θ * X m) = √δ * ((1 - θ) * X m) := by ring
  rw [hdiff, abs_mul, abs_mul, abs_of_nonneg (sqrt_nonneg _),
    abs_of_nonneg (sub_nonneg.2 hθ1), hX m, mul_one]
  exact mul_le_of_le_one_right (sqrt_nonneg _) (by linarith)

/-- Deterministic shift bound from `s` to `(⌊N_n s⌋ + 1) * δ_n` for `β_k`. -/
lemma abs_shigaWalkBeta_sub_grid_succ_le
    (b : HilbertBasis ℕ ℝ (Lp ℝ 2 (volume : Measure ℝ)))
    (M_h : ℝ) (n k : ℕ) (s : ℝ≥0) (ω : ShigaCoin) :
    |shigaWalkBeta b M_h n k
        (shigaGridTime b M_h n (⌊(shigaStepsPerUnit b M_h n : ℝ) * (s : ℝ)⌋₊ + 1)) ω -
      shigaWalkBeta b M_h n k s ω| ≤ √(shigaStepSize b M_h n) := by
  rw [shigaWalkBeta_grid, shigaWalkBeta_eq]
  exact abs_walk_sub_grid_succ_le_aux (fun j ↦ abs_shigaXi j k ω) s

/-- Deterministic shift bound from `s` to `(⌊N_n s⌋ + 1) * δ_n` for `w_k`. -/
lemma abs_shigaWalkW_sub_grid_succ_le
    (b : HilbertBasis ℕ ℝ (Lp ℝ 2 (volume : Measure ℝ)))
    (M_h : ℝ) (n k : ℕ) (s : ℝ≥0) (ω : ShigaCoin) :
    |shigaWalkW b M_h n k
        (shigaGridTime b M_h n (⌊(shigaStepsPerUnit b M_h n : ℝ) * (s : ℝ)⌋₊ + 1)) ω -
      shigaWalkW b M_h n k s ω| ≤ √(shigaStepSize b M_h n) := by
  rw [shigaWalkW_grid, shigaWalkW_eq]
  exact abs_walk_sub_grid_succ_le_aux (fun j ↦ abs_shigaEta j k ω) s

private lemma abs_walk_le_aux {δ : ℝ} {N : ℕ} {X : ℕ → ℝ} (hX : ∀ j, |X j| = 1) (t : ℝ≥0) :
    |√δ * (∑ j ∈ range ⌊(N : ℝ) * (t : ℝ)⌋₊, X j +
      ((N : ℝ) * (t : ℝ) - (⌊(N : ℝ) * (t : ℝ)⌋₊ : ℝ)) * X ⌊(N : ℝ) * (t : ℝ)⌋₊)| ≤
      √δ * ((⌊(N : ℝ) * (t : ℝ)⌋₊ : ℝ) + 1) := by
  set m : ℕ := ⌊(N : ℝ) * (t : ℝ)⌋₊
  set θ : ℝ := (N : ℝ) * (t : ℝ) - (m : ℝ)
  have hθ0 : 0 ≤ θ := sub_nonneg.2 (Nat.floor_le (mul_nonneg (Nat.cast_nonneg N) t.2))
  have hθ1 : θ ≤ 1 := (sub_lt_iff_lt_add'.2 (Nat.lt_floor_add_one _)).le
  rw [abs_mul, abs_of_nonneg (sqrt_nonneg _)]
  refine mul_le_mul_of_nonneg_left ?_ (sqrt_nonneg _)
  calc |(∑ j ∈ range m, X j) + θ * X m|
      ≤ |∑ j ∈ range m, X j| + |θ * X m| := abs_add_le _ _
    _ ≤ (∑ j ∈ range m, |X j|) + θ * 1 := by
        refine add_le_add (Finset.abs_sum_le_sum_abs _ _) ?_
        rw [abs_mul, abs_of_nonneg hθ0, hX m]
    _ ≤ (m : ℝ) + 1 := by
        simp only [hX, sum_const, card_range, nsmul_eq_mul, mul_one]; linarith

/-- Deterministic bound on `|shigaWalkBeta ... t ω|` for fixed `n, t`. -/
lemma abs_shigaWalkBeta_le (b : HilbertBasis ℕ ℝ (Lp ℝ 2 (volume : Measure ℝ)))
    (M_h : ℝ) (n k : ℕ) (t : ℝ≥0) (ω : ShigaCoin) :
    |shigaWalkBeta b M_h n k t ω| ≤
      √(shigaStepSize b M_h n) * ((⌊(shigaStepsPerUnit b M_h n : ℝ) * (t : ℝ)⌋₊ : ℝ) + 1) := by
  rw [shigaWalkBeta_eq]
  exact abs_walk_le_aux (fun j ↦ abs_shigaXi j k ω) t

/-- Deterministic bound on `|shigaWalkW ... t ω|` for fixed `n, t`. -/
lemma abs_shigaWalkW_le (b : HilbertBasis ℕ ℝ (Lp ℝ 2 (volume : Measure ℝ)))
    (M_h : ℝ) (n k : ℕ) (t : ℝ≥0) (ω : ShigaCoin) :
    |shigaWalkW b M_h n k t ω| ≤
      √(shigaStepSize b M_h n) * ((⌊(shigaStepsPerUnit b M_h n : ℝ) * (t : ℝ)⌋₊ : ℝ) + 1) := by
  rw [shigaWalkW_eq]
  exact abs_walk_le_aux (fun j ↦ abs_shigaEta j k ω) t

private lemma shigaWalk_moment_bound_aux
    (b : HilbertBasis ℕ ℝ (Lp ℝ 2 (volume : Measure ℝ)))
    (M_h : ℝ) (n k : ℕ) (channel : Bool) (t : ℝ≥0) {p : ℕ} (hp : 1 ≤ p) :
    ∫ ω, (√(shigaStepSize b M_h n) *
      (∑ j ∈ range ⌊(shigaStepsPerUnit b M_h n : ℝ) * (t : ℝ)⌋₊,
          rademacherVal (ω (j, k, channel)) +
        ((shigaStepsPerUnit b M_h n : ℝ) * (t : ℝ) -
          (⌊(shigaStepsPerUnit b M_h n : ℝ) * (t : ℝ)⌋₊ : ℝ)) *
          rademacherVal (ω (⌊(shigaStepsPerUnit b M_h n : ℝ) * (t : ℝ)⌋₊, k, channel)))) ^
        (2 * p) ∂shigaCoinMeasure ≤
      rademacherBdgConst p * ((t : ℝ) + 1) ^ p := by
  set N : ℕ := shigaStepsPerUnit b M_h n
  set δ : ℝ := shigaStepSize b M_h n
  set m : ℕ := ⌊(N : ℝ) * (t : ℝ)⌋₊
  set θ : ℝ := (N : ℝ) * (t : ℝ) - (m : ℝ)
  have hθ0 : 0 ≤ θ := sub_nonneg.2 (Nat.floor_le (mul_nonneg (Nat.cast_nonneg N) t.2))
  have hθ1 : θ ≤ 1 := (sub_lt_iff_lt_add'.2 (Nat.lt_floor_add_one _)).le
  have hδpos : 0 < δ := shigaStepSize_pos b M_h n
  let c : ℕ → ℝ := fun j ↦ if j < m then √δ else θ * √δ
  let A : ℕ → ℕ → ShigaCoin → ℝ := fun j l _ ↦ if (!channel) && (l == k) then c j else 0
  let B : ℕ → ℕ → ShigaCoin → ℝ := fun j l _ ↦ if channel && (l == k) then c j else 0
  have hrew : ∀ ω, √δ * (∑ j ∈ range m, rademacherVal (ω (j, k, channel)) +
        θ * rademacherVal (ω (m, k, channel))) =
      ∑ j ∈ range (m + 1), (∑ l ∈ range (k + 1), A j l ω * shigaXi j l ω +
        ∑ l ∈ range (k + 1), B j l ω * shigaEta j l ω) := by
    intro ω
    have hinner : ∀ j, ∑ l ∈ range (k + 1), A j l ω * shigaXi j l ω +
        ∑ l ∈ range (k + 1), B j l ω * shigaEta j l ω =
        c j * rademacherVal (ω (j, k, channel)) := by
      intro j
      cases channel
      · simp only [A, B, Bool.not_false, Bool.true_and, Bool.false_and, Bool.false_eq_true,
          ↓reduceIte, zero_mul, sum_const_zero, add_zero]
        rw [Finset.sum_eq_single k]
        · simp [shigaXi_def]
        · intro l _ hlk; simp [hlk]
        · intro hk; exact absurd (Finset.mem_range.2 (Nat.lt_succ_self k)) hk
      · simp only [A, B, Bool.not_true, Bool.false_and, Bool.true_and, Bool.false_eq_true,
          ↓reduceIte, zero_mul, sum_const_zero, zero_add]
        rw [Finset.sum_eq_single k]
        · simp [shigaEta_def]
        · intro l _ hlk; simp [hlk]
        · intro hk; exact absurd (Finset.mem_range.2 (Nat.lt_succ_self k)) hk
    simp_rw [hinner, Finset.sum_range_succ]
    have hsum_c : ∑ j ∈ range m, c j * rademacherVal (ω (j, k, channel)) =
        √δ * ∑ j ∈ range m, rademacherVal (ω (j, k, channel)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      simp [c, Finset.mem_range.1 hj]
    rw [hsum_c]
    simp only [c, lt_self_iff_false, ↓reduceIte]
    ring
  simp_rw [hrew]
  have hbdg := rademacher_bdg_double_sum (K := k + 1) (Nat.succ_pos k) (m + 1) A B
    (fun _ _ _ _ ↦ stronglyMeasurable_const) (fun _ _ _ _ ↦ stronglyMeasurable_const)
    (fun j _ l _ ↦ ⟨|A j l (fun _ ↦ false)|, fun _ ↦ le_rfl⟩)
    (fun j _ l _ ↦ ⟨|B j l (fun _ ↦ false)|, fun _ ↦ le_rfl⟩) hp
  refine hbdg.trans (mul_le_mul_of_nonneg_left ?_ (rademacherBdgConst_pos p).le)
  have hterm : ∀ ω j, ∑ l ∈ range (k + 1), (A j l ω) ^ 2 +
      ∑ l ∈ range (k + 1), (B j l ω) ^ 2 = (c j) ^ 2 := by
    intro ω j
    cases channel
    · simp only [A, B, Bool.not_false, Bool.true_and, Bool.false_and, Bool.false_eq_true,
        ↓reduceIte, zero_pow two_ne_zero, sum_const_zero, add_zero]
      rw [Finset.sum_eq_single k]
      · simp
      · intro l _ hlk; simp [hlk]
      · intro hk; exact absurd (Finset.mem_range.2 (Nat.lt_succ_self k)) hk
    · simp only [A, B, Bool.not_true, Bool.false_and, Bool.true_and, Bool.false_eq_true,
        ↓reduceIte, zero_pow two_ne_zero, sum_const_zero, zero_add]
      rw [Finset.sum_eq_single k]
      · simp
      · intro l _ hlk; simp [hlk]
      · intro hk; exact absurd (Finset.mem_range.2 (Nat.lt_succ_self k)) hk
  have hqv : ∑ j ∈ range (m + 1), (c j) ^ 2 ≤ (t : ℝ) + 1 := by
    rw [Finset.sum_range_succ]
    have hsum1 : ∑ j ∈ range m, (c j) ^ 2 = (m : ℝ) * δ := by
      have : ∀ j ∈ range m, (c j) ^ 2 = δ := fun j hj ↦ by
        simp [c, Finset.mem_range.1 hj, sq_sqrt hδpos.le]
      rw [Finset.sum_congr rfl this, sum_const, card_range, nsmul_eq_mul]
    rw [hsum1]
    simp only [c, lt_self_iff_false, ↓reduceIte, mul_pow, sq_sqrt hδpos.le]
    have hmle : (m : ℝ) * δ ≤ (t : ℝ) := by
      have h1 : (m : ℝ) ≤ (N : ℝ) * (t : ℝ) := Nat.floor_le (mul_nonneg (Nat.cast_nonneg N) t.2)
      have hNne : (N : ℝ) ≠ 0 := (Nat.cast_pos.2 (shigaStepsPerUnit_pos b M_h n)).ne'
      have hNδ : (N : ℝ) * δ = 1 := by
        rw [show δ = (N : ℝ)⁻¹ from shigaStepSize_eq_inv b M_h n]
        exact mul_inv_cancel₀ hNne
      calc (m : ℝ) * δ ≤ ((N : ℝ) * (t : ℝ)) * δ := mul_le_mul_of_nonneg_right h1 hδpos.le
        _ = ((N : ℝ) * δ) * (t : ℝ) := by ring
        _ = (t : ℝ) := by rw [hNδ, one_mul]
    have hθsq : θ ^ 2 * δ ≤ 1 := by
      have h1 : θ ^ 2 ≤ 1 := by nlinarith
      have h2 : δ ≤ 1 := shigaStepSize_le_one b M_h n
      nlinarith
    linarith
  have hqv_eq : ∀ ω, ∑ j ∈ range (m + 1),
      (∑ l ∈ range (k + 1), (A j l ω) ^ 2 + ∑ l ∈ range (k + 1), (B j l ω) ^ 2) =
      ∑ j ∈ range (m + 1), (c j) ^ 2 :=
    fun ω ↦ Finset.sum_congr rfl fun j _ ↦ hterm ω j
  simp_rw [hqv_eq]
  rw [integral_const]
  simp only [Measure.real, measure_univ, ENNReal.toReal_one, one_smul]
  exact pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) hqv p

/-- Uniform `L^{2p}` BDG moment bound for `shigaWalkBeta`. -/
lemma shigaWalkBeta_moment_bound (b : HilbertBasis ℕ ℝ (Lp ℝ 2 (volume : Measure ℝ)))
    (M_h : ℝ) (n k : ℕ) (t : ℝ≥0) {p : ℕ} (hp : 1 ≤ p) :
    ∫ ω, (shigaWalkBeta b M_h n k t ω) ^ (2 * p) ∂shigaCoinMeasure ≤
      rademacherBdgConst p * ((t : ℝ) + 1) ^ p := by
  simp_rw [shigaWalkBeta_eq, shigaXi_def]
  exact shigaWalk_moment_bound_aux b M_h n k false t hp

/-- Uniform `L^{2p}` BDG moment bound for `shigaWalkW`. -/
lemma shigaWalkW_moment_bound (b : HilbertBasis ℕ ℝ (Lp ℝ 2 (volume : Measure ℝ)))
    (M_h : ℝ) (n k : ℕ) (t : ℝ≥0) {p : ℕ} (hp : 1 ≤ p) :
    ∫ ω, (shigaWalkW b M_h n k t ω) ^ (2 * p) ∂shigaCoinMeasure ≤
      rademacherBdgConst p * ((t : ℝ) + 1) ^ p := by
  simp_rw [shigaWalkW_eq, shigaEta_def]
  exact shigaWalk_moment_bound_aux b M_h n k true t hp

end GluedWalks

/-! ### Section 2: Past-Future Coin Splitting, Orthogonality, and Block i.i.d. Laws -/

section PastFutureAndBlocks

/-- Coin indices strictly before step `m`. -/
def shigaPastSet (m : ℕ) : Set (ℕ × ℕ × Bool) := {p | p.1 < m}

/-- Coin indices at step `m` or later. -/
def shigaFutureSet (m : ℕ) : Set (ℕ × ℕ × Bool) := {p | m ≤ p.1}

@[simp] lemma mem_shigaPastSet {m : ℕ} {p : ℕ × ℕ × Bool} :
    p ∈ shigaPastSet m ↔ p.1 < m := Iff.rfl

@[simp] lemma mem_shigaFutureSet {m : ℕ} {p : ℕ × ℕ × Bool} :
    p ∈ shigaFutureSet m ↔ m ≤ p.1 := Iff.rfl

@[simp] lemma shigaPastSet_zero : shigaPastSet 0 = ∅ := by
  ext p; simp

lemma shigaPastSet_mono {m₁ m₂ : ℕ} (h : m₁ ≤ m₂) : shigaPastSet m₁ ⊆ shigaPastSet m₂ :=
  fun _ hp ↦ lt_of_lt_of_le (mem_shigaPastSet.1 hp) h

lemma disjoint_shigaPastSet_shigaFutureSet (m : ℕ) :
    Disjoint (shigaPastSet m) (shigaFutureSet m) :=
  Set.disjoint_left.2 fun _ h1 h2 ↦ not_lt_of_ge (mem_shigaFutureSet.1 h2) (mem_shigaPastSet.1 h1)

/-- Independence of past coins (`step < m`) and future coins (`step ≥ m`). -/
lemma indepFun_shigaPast_shigaFuture (m : ℕ) :
    IndepFun (shigaPastSet m).domRestrict (shigaFutureSet m).domRestrict shigaCoinMeasure :=
  TauCeti.Probability.indepFun_domRestrict_infinitePi
    (fun _ : ℕ × ℕ × Bool ↦ uniformBoolMeasure) (disjoint_shigaPastSet_shigaFutureSet m)

/-- Measurable factorization of a random variable on `ShigaCoin` through coordinates in `S`. -/
def FactorsThroughSet (S : Set (ℕ × ℕ × Bool)) {α : Type*} [MeasurableSpace α]
    (f : ShigaCoin → α) : Prop :=
  ∃ G : (↥S → Bool) → α, Measurable G ∧ f = G ∘ S.domRestrict

@[simp] lemma factorsThroughSet_const (S : Set (ℕ × ℕ × Bool)) {α : Type*} [MeasurableSpace α]
    (c : α) : FactorsThroughSet S (fun _ : ShigaCoin ↦ c) :=
  ⟨fun _ ↦ c, measurable_const, rfl⟩

lemma FactorsThroughSet.measurable {S : Set (ℕ × ℕ × Bool)} {α : Type*} [MeasurableSpace α]
    {f : ShigaCoin → α} (hf : FactorsThroughSet S f) : Measurable f := by
  rcases hf with ⟨G, hG, rfl⟩
  exact hG.comp (Set.measurable_restrict S)

lemma FactorsThroughSet.mono {S T : Set (ℕ × ℕ × Bool)} (hST : S ⊆ T)
    {α : Type*} [MeasurableSpace α] {f : ShigaCoin → α} (hf : FactorsThroughSet S f) :
    FactorsThroughSet T f := by
  rcases hf with ⟨G, hG, rfl⟩
  refine ⟨fun v ↦ G (fun p ↦ v ⟨p.1, hST p.2⟩),
    hG.comp (Measurable.of_eval fun p ↦ measurable_pi_apply _), rfl⟩

lemma FactorsThroughSet.comp {S : Set (ℕ × ℕ × Bool)} {α β : Type*}
    [MeasurableSpace α] [MeasurableSpace β] {f : ShigaCoin → α} {g : α → β}
    (hf : FactorsThroughSet S f) (hg : Measurable g) :
    FactorsThroughSet S (fun ω ↦ g (f ω)) := by
  rcases hf with ⟨G, hG, rfl⟩
  exact ⟨g ∘ G, hg.comp hG, rfl⟩

lemma FactorsThroughSet.prodMk {S : Set (ℕ × ℕ × Bool)} {α β : Type*}
    [MeasurableSpace α] [MeasurableSpace β] {f : ShigaCoin → α} {g : ShigaCoin → β}
    (hf : FactorsThroughSet S f) (hg : FactorsThroughSet S g) :
    FactorsThroughSet S (fun ω ↦ (f ω, g ω)) := by
  rcases hf with ⟨G₁, hG₁, rfl⟩
  rcases hg with ⟨G₂, hG₂, rfl⟩
  exact ⟨fun v ↦ (G₁ v, G₂ v), hG₁.prodMk hG₂, rfl⟩

lemma FactorsThroughSet.add {S : Set (ℕ × ℕ × Bool)} {f g : ShigaCoin → ℝ}
    (hf : FactorsThroughSet S f) (hg : FactorsThroughSet S g) :
    FactorsThroughSet S (fun ω ↦ f ω + g ω) :=
  (hf.prodMk hg).comp (measurable_fst.add measurable_snd)

lemma FactorsThroughSet.sub {S : Set (ℕ × ℕ × Bool)} {f g : ShigaCoin → ℝ}
    (hf : FactorsThroughSet S f) (hg : FactorsThroughSet S g) :
    FactorsThroughSet S (fun ω ↦ f ω - g ω) :=
  (hf.prodMk hg).comp (measurable_fst.sub measurable_snd)

lemma FactorsThroughSet.mul {S : Set (ℕ × ℕ × Bool)} {f g : ShigaCoin → ℝ}
    (hf : FactorsThroughSet S f) (hg : FactorsThroughSet S g) :
    FactorsThroughSet S (fun ω ↦ f ω * g ω) :=
  (hf.prodMk hg).comp (measurable_fst.mul measurable_snd)

lemma FactorsThroughSet.const_mul {S : Set (ℕ × ℕ × Bool)} (c : ℝ) {f : ShigaCoin → ℝ}
    (hf : FactorsThroughSet S f) : FactorsThroughSet S (fun ω ↦ c * f ω) :=
  hf.comp (measurable_const_mul c)

lemma FactorsThroughSet.finset_sum {S : Set (ℕ × ℕ × Bool)} {ι : Type*} (s : Finset ι)
    {f : ι → ShigaCoin → ℝ} (hf : ∀ i ∈ s, FactorsThroughSet S (f i)) :
    FactorsThroughSet S (fun ω ↦ ∑ i ∈ s, f i ω) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a t ha ih =>
    have hrew : (fun ω ↦ ∑ i ∈ insert a t, f i ω) = fun ω ↦ f a ω + ∑ i ∈ t, f i ω := by
      ext ω; exact Finset.sum_insert ha
    rw [hrew]
    exact (hf a (Finset.mem_insert_self a t)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

lemma FactorsThroughSet.eval_rademacher {S : Set (ℕ × ℕ × Bool)} {p : ℕ × ℕ × Bool} (hp : p ∈ S) :
    FactorsThroughSet S (fun ω : ShigaCoin ↦ rademacherVal (ω p)) :=
  ⟨fun v ↦ rademacherVal (v ⟨p, hp⟩), measurable_rademacherVal.comp (measurable_pi_apply _), rfl⟩

lemma FactorsThroughSet.indepFun {S T : Set (ℕ × ℕ × Bool)} (hST : Disjoint S T)
    {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {f : ShigaCoin → α} {g : ShigaCoin → β}
    (hf : FactorsThroughSet S f) (hg : FactorsThroughSet T g) :
    IndepFun f g shigaCoinMeasure := by
  rcases hf with ⟨G₁, hG₁, rfl⟩
  rcases hg with ⟨G₂, hG₂, rfl⟩
  exact (TauCeti.Probability.indepFun_domRestrict_infinitePi
    (fun _ : ℕ × ℕ × Bool ↦ uniformBoolMeasure) hST).comp hG₁ hG₂

/-- Exact centering: a variable depending only on `S` is orthogonal to any coin `p ∉ S`. -/
lemma FactorsThroughSet.integral_mul_rademacher_eq_zero
    {S : Set (ℕ × ℕ × Bool)} {p : ℕ × ℕ × Bool} (hp : p ∉ S)
    {F : ShigaCoin → ℝ} (hF : FactorsThroughSet S F) :
    ∫ ω, F ω * rademacherVal (ω p) ∂shigaCoinMeasure = 0 := by
  have hdisj : Disjoint S {p} := Set.disjoint_singleton_right.2 hp
  have hrad : FactorsThroughSet {p} (fun ω : ShigaCoin ↦ rademacherVal (ω p)) :=
    FactorsThroughSet.eval_rademacher (Set.mem_singleton p)
  have hind : IndepFun F (fun ω : ShigaCoin ↦ rademacherVal (ω p)) shigaCoinMeasure :=
    hF.indepFun hdisj hrad
  rw [ProbabilityTheory.IndepFun.integral_fun_mul_eq_mul_integral hind
    hF.measurable.aestronglyMeasurable hrad.measurable.aestronglyMeasurable]
  have h0 : ∫ ω, rademacherVal (ω p) ∂shigaCoinMeasure = 0 := by
    rcases p with ⟨j, k, c⟩
    cases c
    · exact integral_shigaXi j k
    · exact integral_shigaEta j k
  rw [h0, mul_zero]

/-- Exact second-order orthogonality for two coins outside `S`. -/
lemma FactorsThroughSet.integral_mul_rademacher_mul
    {S : Set (ℕ × ℕ × Bool)} {p₁ p₂ : ℕ × ℕ × Bool} (hp₂ : p₂ ∉ S)
    {F : ShigaCoin → ℝ} (hF : FactorsThroughSet S F) :
    ∫ ω, F ω * (rademacherVal (ω p₁) * rademacherVal (ω p₂)) ∂shigaCoinMeasure =
      if p₁ = p₂ then ∫ ω, F ω ∂shigaCoinMeasure else 0 := by
  by_cases hpeq : p₁ = p₂
  · subst hpeq
    simp only [↓reduceIte, ← sq, rademacherVal_sq, mul_one]
  · simp only [hpeq, ↓reduceIte]
    have hF1 : FactorsThroughSet (S ∪ {p₁}) (fun ω ↦ F ω * rademacherVal (ω p₁)) :=
      (hF.mono Set.subset_union_left).mul
        (FactorsThroughSet.eval_rademacher (Set.mem_union_right S (Set.mem_singleton p₁)))
    have hp₂' : p₂ ∉ S ∪ {p₁} := by
      simp [hp₂, Ne.symm hpeq]
    have hrew : (fun ω ↦ F ω * (rademacherVal (ω p₁) * rademacherVal (ω p₂))) =
        fun ω ↦ (F ω * rademacherVal (ω p₁)) * rademacherVal (ω p₂) := by
      ext ω; ring
    rw [hrew]
    exact hF1.integral_mul_rademacher_eq_zero hp₂'

/-- Finite linearized coin prefixes up to step `m` factor through `shigaPastSet m`. -/
lemma factorsThroughSet_shigaCoinPrefix {K m r : ℕ} (hr : r ≤ m * (2 * K)) :
    FactorsThroughSet (shigaPastSet m) (shigaCoinPrefix K r) := by
  have hmem : ∀ i : Fin r, shigaCoinIdx K i.1 ∈ shigaPastSet m := fun i ↦ by
    rw [mem_shigaPastSet]
    change i.1 / (2 * K) < m
    exact Nat.div_lt_of_lt_mul (by
      have hi : i.1 < m * (2 * K) := lt_of_lt_of_le i.2 hr
      linarith)
  refine ⟨fun v i ↦ v ⟨shigaCoinIdx K i.1, hmem i⟩,
    Measurable.of_eval fun i ↦ measurable_pi_apply _, rfl⟩

/-- Any functional of `shigaDiscU ... j` (`j ≤ m`) factors through `shigaPastSet m`. -/
lemma factorsThroughSet_comp_shigaDiscU (γ : ℝ) (u₀ : ℝ → ℝ)
    (b : HilbertBasis ℕ ℝ (Lp ℝ 2 (volume : Measure ℝ)))
    (h : ℕ → ℝ → ℝ) (M_h : ℝ) (n : ℕ) {j m : ℕ} (hjm : j ≤ m)
    {α : Type*} [MeasurableSpace α] (G : (ℝ → ℝ) → α) :
    FactorsThroughSet (shigaPastSet m) (fun ω ↦ G (shigaDiscU γ u₀ b h M_h n j ω)) := by
  obtain ⟨Φ, hΦ⟩ := shigaDiscU_factors_prefix γ u₀ b h M_h n j
  have heq : (fun ω ↦ G (shigaDiscU γ u₀ b h M_h n j ω)) =
      fun ω ↦ G (Φ (shigaCoinPrefix (n + 1) (j * (2 * (n + 1))) ω)) := by
    ext ω; congr 1; ext x; exact hΦ ω x
  rw [heq]
  exact (factorsThroughSet_shigaCoinPrefix (Nat.mul_le_mul_right _ hjm)).comp
    (measurable_of_countable (α := Fin (j * (2 * (n + 1))) → Bool) (fun v ↦ G (Φ v)))

/-- Any functional of `shigaDiscZ ... j` (`j ≤ m`) factors through `shigaPastSet m`. -/
lemma factorsThroughSet_comp_shigaDiscZ (γ : ℝ) {u₀ : ℝ → ℝ}
    (hu₀_cont : Continuous u₀) (hu₀_nn : ∀ x, 0 ≤ u₀ x)
    (b : HilbertBasis ℕ ℝ (Lp ℝ 2 (volume : Measure ℝ)))
    {h : ℕ → ℝ → ℝ} {M_h : ℝ} (hh_meas : ∀ k, Measurable (h k))
    (hh_bdd : ∀ k y, |h k y| ≤ √(max M_h 0))
    (n : ℕ) {j m : ℕ} (hjm : j ≤ m)
    {α : Type*} [MeasurableSpace α] (G : (ℝ → ℝ) → α) :
    FactorsThroughSet (shigaPastSet m) (fun ω ↦ G (shigaDiscZ γ u₀ b h M_h n j ω)) := by
  let G' : (ℝ → ℝ) → α := fun f ↦ G (fun x ↦
    f x - shigaHeatFlow ((j : ℝ) * shigaStepSize b M_h n) (shigaInitCutoff u₀ n) x)
  have heq : (fun ω ↦ G (shigaDiscZ γ u₀ b h M_h n j ω)) =
      fun ω ↦ G' (shigaDiscU γ u₀ b h M_h n j ω) := by
    ext ω
    dsimp only [G']
    congr 1
    ext x
    have hd := shigaDiscU_eq_heatFlow_add_discZ (γ := γ)
      hu₀_cont hu₀_nn b hh_meas hh_bdd n j ω x
    linarith
  rw [heq]
  exact factorsThroughSet_comp_shigaDiscU γ u₀ b h M_h n hjm G'

/-- Past-factorization of `shigaInterpZ ... r · x` whenever `⌊N_n r⌋ + 1 ≤ m`. -/
lemma factorsThroughSet_shigaInterpZ (γ : ℝ) {u₀ : ℝ → ℝ}
    (hu₀_cont : Continuous u₀) (hu₀_nn : ∀ x, 0 ≤ u₀ x)
    (b : HilbertBasis ℕ ℝ (Lp ℝ 2 (volume : Measure ℝ)))
    {h : ℕ → ℝ → ℝ} {M_h : ℝ} (hh_meas : ∀ k, Measurable (h k))
    (hh_bdd : ∀ k y, |h k y| ≤ √(max M_h 0))
    (n : ℕ) {r : ℝ≥0} {m : ℕ}
    (hrm : ⌊(shigaStepsPerUnit b M_h n : ℝ) * (r : ℝ)⌋₊ + 1 ≤ m) (x : ℝ) :
    FactorsThroughSet (shigaPastSet m) (fun ω ↦ shigaInterpZ γ u₀ b h M_h n r ω x) := by
  set N : ℕ := shigaStepsPerUnit b M_h n
  set j : ℕ := ⌊(N : ℝ) * (r : ℝ)⌋₊
  set θ : ℝ := (N : ℝ) * (r : ℝ) - (j : ℝ)
  have heq : (fun ω ↦ shigaInterpZ γ u₀ b h M_h n r ω x) = fun ω ↦
      (1 - θ) * shigaDiscZ γ u₀ b h M_h n j ω x +
        θ * shigaDiscZ γ u₀ b h M_h n (j + 1) ω x := rfl
  rw [heq]
  exact ((factorsThroughSet_comp_shigaDiscZ γ hu₀_cont hu₀_nn b hh_meas hh_bdd n
      ((Nat.le_succ j).trans hrm) (fun f ↦ f x)).const_mul _).add
    ((factorsThroughSet_comp_shigaDiscZ γ hu₀_cont hu₀_nn b hh_meas hh_bdd n
      hrm (fun f ↦ f x)).const_mul _)

/-- Past-factorization of `shigaWalkBeta` at any time `r` with `⌊N_n r⌋ < m`. -/
lemma factorsThroughSet_shigaWalkBeta (b : HilbertBasis ℕ ℝ (Lp ℝ 2 (volume : Measure ℝ)))
    (M_h : ℝ) (n k : ℕ) {r : ℝ≥0} {m : ℕ}
    (hrm : ⌊(shigaStepsPerUnit b M_h n : ℝ) * (r : ℝ)⌋₊ < m) :
    FactorsThroughSet (shigaPastSet m) (shigaWalkBeta b M_h n k r) := by
  have heq : shigaWalkBeta b M_h n k r = fun ω ↦
      √(shigaStepSize b M_h n) *
        (∑ j ∈ range ⌊(shigaStepsPerUnit b M_h n : ℝ) * (r : ℝ)⌋₊, shigaXi j k ω +
          ((shigaStepsPerUnit b M_h n : ℝ) * (r : ℝ) -
            (⌊(shigaStepsPerUnit b M_h n : ℝ) * (r : ℝ)⌋₊ : ℝ)) *
            shigaXi ⌊(shigaStepsPerUnit b M_h n : ℝ) * (r : ℝ)⌋₊ k ω) :=
    funext (shigaWalkBeta_eq b M_h n k r)
  rw [heq]
  refine FactorsThroughSet.const_mul _ (FactorsThroughSet.add ?_ ?_)
  · refine FactorsThroughSet.finset_sum _ fun j hj ↦ ?_
    exact FactorsThroughSet.eval_rademacher
      (mem_shigaPastSet.2 ((Finset.mem_range.1 hj).trans hrm))
  · exact FactorsThroughSet.const_mul _
      (FactorsThroughSet.eval_rademacher (mem_shigaPastSet.2 hrm))

/-- Past-factorization of `shigaWalkW` at any time `r` with `⌊N_n r⌋ < m`. -/
lemma factorsThroughSet_shigaWalkW (b : HilbertBasis ℕ ℝ (Lp ℝ 2 (volume : Measure ℝ)))
    (M_h : ℝ) (n k : ℕ) {r : ℝ≥0} {m : ℕ}
    (hrm : ⌊(shigaStepsPerUnit b M_h n : ℝ) * (r : ℝ)⌋₊ < m) :
    FactorsThroughSet (shigaPastSet m) (shigaWalkW b M_h n k r) := by
  have heq : shigaWalkW b M_h n k r = fun ω ↦
      √(shigaStepSize b M_h n) *
        (∑ j ∈ range ⌊(shigaStepsPerUnit b M_h n : ℝ) * (r : ℝ)⌋₊, shigaEta j k ω +
          ((shigaStepsPerUnit b M_h n : ℝ) * (r : ℝ) -
            (⌊(shigaStepsPerUnit b M_h n : ℝ) * (r : ℝ)⌋₊ : ℝ)) *
            shigaEta ⌊(shigaStepsPerUnit b M_h n : ℝ) * (r : ℝ)⌋₊ k ω) :=
    funext (shigaWalkW_eq b M_h n k r)
  rw [heq]
  refine FactorsThroughSet.const_mul _ (FactorsThroughSet.add ?_ ?_)
  · refine FactorsThroughSet.finset_sum _ fun j hj ↦ ?_
    exact FactorsThroughSet.eval_rademacher
      (mem_shigaPastSet.2 ((Finset.mem_range.1 hj).trans hrm))
  · exact FactorsThroughSet.const_mul _
      (FactorsThroughSet.eval_rademacher (mem_shigaPastSet.2 hrm))

/-- Past-factorization of `shigaWalkBeta` at the grid node `m * δ_n`. -/
lemma factorsThroughSet_shigaWalkBeta_grid (b : HilbertBasis ℕ ℝ (Lp ℝ 2 (volume : Measure ℝ)))
    (M_h : ℝ) (n k m : ℕ) :
    FactorsThroughSet (shigaPastSet m) (shigaWalkBeta b M_h n k (shigaGridTime b M_h n m)) := by
  have heq : shigaWalkBeta b M_h n k (shigaGridTime b M_h n m) = fun ω ↦
      √(shigaStepSize b M_h n) * ∑ j ∈ range m, shigaXi j k ω :=
    funext (shigaWalkBeta_grid b M_h n k m)
  rw [heq]
  refine FactorsThroughSet.const_mul _ (FactorsThroughSet.finset_sum _ fun j hj ↦ ?_)
  exact FactorsThroughSet.eval_rademacher (mem_shigaPastSet.2 (Finset.mem_range.1 hj))

/-- Past-factorization of `shigaWalkW` at the grid node `m * δ_n`. -/
lemma factorsThroughSet_shigaWalkW_grid (b : HilbertBasis ℕ ℝ (Lp ℝ 2 (volume : Measure ℝ)))
    (M_h : ℝ) (n k m : ℕ) :
    FactorsThroughSet (shigaPastSet m) (shigaWalkW b M_h n k (shigaGridTime b M_h n m)) := by
  have heq : shigaWalkW b M_h n k (shigaGridTime b M_h n m) = fun ω ↦
      √(shigaStepSize b M_h n) * ∑ j ∈ range m, shigaEta j k ω :=
    funext (shigaWalkW_grid b M_h n k m)
  rw [heq]
  refine FactorsThroughSet.const_mul _ (FactorsThroughSet.finset_sum _ fun j hj ↦ ?_)
  exact FactorsThroughSet.eval_rademacher (mem_shigaPastSet.2 (Finset.mem_range.1 hj))

/-- Future-factorization of `shigaWalkBeta ... t - shigaWalkBeta ... (m * δ_n)`. -/
lemma factorsThroughSet_shigaWalkBeta_future_sub
    (b : HilbertBasis ℕ ℝ (Lp ℝ 2 (volume : Measure ℝ)))
    (M_h : ℝ) (n k m : ℕ) {t : ℝ≥0} (hmt : shigaGridTime b M_h n m ≤ t) :
    FactorsThroughSet (shigaFutureSet m)
      (fun ω ↦ shigaWalkBeta b M_h n k t ω -
        shigaWalkBeta b M_h n k (shigaGridTime b M_h n m) ω) := by
  set N : ℕ := shigaStepsPerUnit b M_h n
  set q : ℕ := ⌊(N : ℝ) * (t : ℝ)⌋₊
  have hmq : m ≤ q := by
    refine Nat.le_floor ?_
    have h1 := mul_le_mul_of_nonneg_left (NNReal.coe_le_coe.2 hmt) (Nat.cast_nonneg N)
    rwa [stepsPerUnit_mul_gridTime] at h1
  have heq : (fun ω ↦ shigaWalkBeta b M_h n k t ω -
        shigaWalkBeta b M_h n k (shigaGridTime b M_h n m) ω) =
      fun ω ↦ √(shigaStepSize b M_h n) *
        (∑ j ∈ Finset.Ico m q, shigaXi j k ω +
          ((N : ℝ) * (t : ℝ) - (q : ℝ)) * shigaXi q k ω) := by
    ext ω
    rw [shigaWalkBeta_eq, shigaWalkBeta_grid, ← Finset.sum_range_add_sum_Ico _ hmq]
    ring
  rw [heq]
  refine FactorsThroughSet.const_mul _ (FactorsThroughSet.add ?_ ?_)
  · refine FactorsThroughSet.finset_sum _ fun j hj ↦ ?_
    exact FactorsThroughSet.eval_rademacher (mem_shigaFutureSet.2 (Finset.mem_Ico.1 hj).1)
  · exact FactorsThroughSet.const_mul _
      (FactorsThroughSet.eval_rademacher (mem_shigaFutureSet.2 hmq))

/-- Future-factorization of `shigaWalkW ... t - shigaWalkW ... (m * δ_n)`. -/
lemma factorsThroughSet_shigaWalkW_future_sub
    (b : HilbertBasis ℕ ℝ (Lp ℝ 2 (volume : Measure ℝ)))
    (M_h : ℝ) (n k m : ℕ) {t : ℝ≥0} (hmt : shigaGridTime b M_h n m ≤ t) :
    FactorsThroughSet (shigaFutureSet m)
      (fun ω ↦ shigaWalkW b M_h n k t ω -
        shigaWalkW b M_h n k (shigaGridTime b M_h n m) ω) := by
  set N : ℕ := shigaStepsPerUnit b M_h n
  set q : ℕ := ⌊(N : ℝ) * (t : ℝ)⌋₊
  have hmq : m ≤ q := by
    refine Nat.le_floor ?_
    have h1 := mul_le_mul_of_nonneg_left (NNReal.coe_le_coe.2 hmt) (Nat.cast_nonneg N)
    rwa [stepsPerUnit_mul_gridTime] at h1
  have heq : (fun ω ↦ shigaWalkW b M_h n k t ω -
        shigaWalkW b M_h n k (shigaGridTime b M_h n m) ω) =
      fun ω ↦ √(shigaStepSize b M_h n) *
        (∑ j ∈ Finset.Ico m q, shigaEta j k ω +
          ((N : ℝ) * (t : ℝ) - (q : ℝ)) * shigaEta q k ω) := by
    ext ω
    rw [shigaWalkW_eq, shigaWalkW_grid, ← Finset.sum_range_add_sum_Ico _ hmq]
    ring
  rw [heq]
  refine FactorsThroughSet.const_mul _ (FactorsThroughSet.add ?_ ?_)
  · refine FactorsThroughSet.finset_sum _ fun j hj ↦ ?_
    exact FactorsThroughSet.eval_rademacher (mem_shigaFutureSet.2 (Finset.mem_Ico.1 hj).1)
  · exact FactorsThroughSet.const_mul _
      (FactorsThroughSet.eval_rademacher (mem_shigaFutureSet.2 hmq))

/-- Combined family of all unit-interval Donsker walk blocks across both noise channels. -/
def shigaBlockFamily (b : HilbertBasis ℕ ℝ (Lp ℝ 2 (volume : Measure ℝ)))
    (M_h : ℝ) (n : ℕ) (idx : ℕ × ℕ × Bool) (ω : ShigaCoin) : C(unitInterval, ℝ) :=
  if idx.2.2 then shigaWBlock b M_h n idx.1 idx.2.1 ω
  else shigaBetaBlock b M_h n idx.1 idx.2.1 ω

@[simp] lemma shigaBlockFamily_false (b : HilbertBasis ℕ ℝ (Lp ℝ 2 (volume : Measure ℝ)))
    (M_h : ℝ) (n k m : ℕ) (ω : ShigaCoin) :
    shigaBlockFamily b M_h n (k, m, false) ω = shigaBetaBlock b M_h n k m ω := rfl

@[simp] lemma shigaBlockFamily_true (b : HilbertBasis ℕ ℝ (Lp ℝ 2 (volume : Measure ℝ)))
    (M_h : ℝ) (n k m : ℕ) (ω : ShigaCoin) :
    shigaBlockFamily b M_h n (k, m, true) ω = shigaWBlock b M_h n k m ω := rfl

private lemma donskerWalk_congr_lt {Ω₁ Ω₂ : Type*} {N : ℕ}
    {X : ℕ → Ω₁ → ℝ} {Y : ℕ → Ω₂ → ℝ} {ω₁ : Ω₁} {ω₂ : Ω₂}
    (hXY : ∀ i < N, X i ω₁ = Y i ω₂) :
    donskerWalk N X ω₁ = donskerWalk N Y ω₂ := by
  ext t
  simp only [donskerWalk_apply, brokenLine_apply, smul_eq_mul]
  rcases eq_or_lt_of_le t.2.2 with ht1 | htlt
  · simp only [ht1, mul_one, Nat.floor_natCast, sub_self, zero_mul, add_zero]
    congr 1
    exact Finset.sum_congr rfl fun i hi ↦ hXY i (Finset.mem_range.1 hi)
  · by_cases hN0 : N = 0
    · subst hN0; simp
    · have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.2 (Nat.pos_of_ne_zero hN0)
      have hfl_lt : ⌊(N : ℝ) * (t : ℝ)⌋₊ < N := by
        refine (Nat.floor_lt (mul_nonneg hNpos.le t.2.1)).2 ?_
        calc (N : ℝ) * (t : ℝ) < (N : ℝ) * 1 := mul_lt_mul_of_pos_left htlt hNpos
          _ = (N : ℝ) := mul_one _
      congr 1
      refine congrArg₂ (· + ·) ?_ ?_
      · exact Finset.sum_congr rfl fun i hi ↦ hXY i ((Finset.mem_range.1 hi).trans hfl_lt)
      · rw [hXY _ hfl_lt]

private def finiteBlockWalk (N : ℕ) (v : Fin N → Bool) : C(unitInterval, ℝ) :=
  donskerWalk N (fun i (_ : Unit) ↦ if h : i < N then rademacherVal (v ⟨i, h⟩) else 0) ()

private lemma measurable_finiteBlockWalk (N : ℕ) : Measurable (finiteBlockWalk N) :=
  measurable_of_countable _

private lemma shigaBlockFamily_eq_finiteBlockWalk
    (b : HilbertBasis ℕ ℝ (Lp ℝ 2 (volume : Measure ℝ)))
    (M_h : ℝ) (n : ℕ) (idx : ℕ × ℕ × Bool) (ω : ShigaCoin) :
    shigaBlockFamily b M_h n idx ω =
      finiteBlockWalk (shigaStepsPerUnit b M_h n)
        (fun i : Fin (shigaStepsPerUnit b M_h n) ↦
          ω (idx.2.1 * shigaStepsPerUnit b M_h n + i.1, idx.1, idx.2.2)) := by
  set N : ℕ := shigaStepsPerUnit b M_h n
  rcases idx with ⟨k, m, c⟩
  cases c
  · refine donskerWalk_congr_lt fun i hi ↦ ?_
    have hi' : i < N := hi
    simp [hi', N, shigaXi_def]
  · refine donskerWalk_congr_lt fun i hi ↦ ?_
    have hi' : i < N := hi
    simp [hi', N, shigaEta_def]

/-- Joint independence of all unit-interval walk blocks `shigaBlockFamily b M_h n`. -/
lemma iIndepFun_shigaBlockFamily (b : HilbertBasis ℕ ℝ (Lp ℝ 2 (volume : Measure ℝ)))
    (M_h : ℝ) (n : ℕ) :
    iIndepFun (shigaBlockFamily b M_h n) shigaCoinMeasure := by
  set N : ℕ := shigaStepsPerUnit b M_h n
  have hNpos : 0 < N := shigaStepsPerUnit_pos b M_h n
  let e : (Σ _ : ℕ × ℕ × Bool, Fin N) → ℕ × ℕ × Bool :=
    fun q ↦ (q.1.2.1 * N + q.2.1, q.1.1, q.1.2.2)
  have he_inj : Function.Injective e := by
    intro ⟨⟨k₁, m₁, c₁⟩, i₁⟩ ⟨⟨k₂, m₂, c₂⟩, i₂⟩ h
    simp only [e, Prod.mk.injEq] at h
    rcases h with ⟨hstep, rfl, rfl⟩
    have hm : m₁ = m₂ := by
      have h1 : (m₁ * N + i₁.1) / N = m₁ := by
        rw [Nat.add_div hNpos, Nat.mul_div_cancel _ hNpos, Nat.div_eq_of_lt i₁.2,
          Nat.mul_mod_left, zero_add]
        simp [Nat.mod_eq_of_lt i₁.2, show ¬ N ≤ i₁.1 by omega]
      have h2 : (m₂ * N + i₂.1) / N = m₂ := by
        rw [Nat.add_div hNpos, Nat.mul_div_cancel _ hNpos, Nat.div_eq_of_lt i₂.2,
          Nat.mul_mod_left, zero_add]
        simp [Nat.mod_eq_of_lt i₂.2, show ¬ N ≤ i₂.1 by omega]
      rw [← h1, hstep, h2]
    subst hm
    have hi : i₁ = i₂ := Fin.ext (Nat.add_left_cancel hstep)
    subst hi; rfl
  let blocks : (ℕ × ℕ × Bool) → ShigaCoin → (Fin N → Bool) :=
    fun idx ω i ↦ ω (e ⟨idx, i⟩)
  have hblocks_meas : ∀ idx, Measurable (blocks idx) := fun idx ↦
    Measurable.of_eval fun i ↦ measurable_pi_apply (e ⟨idx, i⟩)
  have hcoin : shigaCoinMeasure = Measure.infinitePi (fun _ : ℕ × ℕ × Bool ↦ uniformBoolMeasure) :=
    rfl
  have hblocks_indep : iIndepFun blocks shigaCoinMeasure := by
    rw [iIndepFun_iff_map_fun_eq_infinitePi_map hblocks_meas]
    have hmap_uncurry :
        shigaCoinMeasure.map (fun ω (q : Σ _ : ℕ × ℕ × Bool, Fin N) ↦ ω (e q)) =
          Measure.infinitePi (fun _ : Σ _ : ℕ × ℕ × Bool, Fin N ↦ uniformBoolMeasure) := by
      rw [hcoin]
      exact Measure.map_infinitePi_infinitePi_of_inj
        (P := fun _ : ℕ × ℕ × Bool ↦ uniformBoolMeasure) he_inj
    have hmap_curry :
        shigaCoinMeasure.map (fun ω idx ↦ blocks idx ω) =
          Measure.infinitePi (fun _ : ℕ × ℕ × Bool ↦
            Measure.infinitePi (fun _ : Fin N ↦ uniformBoolMeasure)) := by
      let cur := MeasurableEquiv.piCurry (fun _ : ℕ × ℕ × Bool ↦ fun _ : Fin N ↦ Bool)
      have hcomp : (fun ω idx ↦ blocks idx ω) =
          cur ∘ (fun ω (q : Σ _ : ℕ × ℕ × Bool, Fin N) ↦ ω (e q)) := rfl
      rw [hcomp, ← Measure.map_map cur.measurable
        (Measurable.of_eval fun q ↦ measurable_pi_apply (e q)), hmap_uncurry]
      exact Measure.infinitePi_map_piCurry
        (μ := fun _ : ℕ × ℕ × Bool ↦ fun _ : Fin N ↦ uniformBoolMeasure)
    rw [hmap_curry]
    refine congrArg Measure.infinitePi (funext fun idx ↦ ?_)
    have he_idx : Function.Injective (fun i : Fin N ↦ e ⟨idx, i⟩) := fun i₁ i₂ h ↦ by
      have heq := he_inj h
      cases heq; rfl
    rw [hcoin]
    exact (Measure.map_infinitePi_infinitePi_of_inj
      (P := fun _ : ℕ × ℕ × Bool ↦ uniformBoolMeasure) he_idx).symm
  have heq : shigaBlockFamily b M_h n = fun idx ω ↦ finiteBlockWalk N (blocks idx ω) := by
    ext idx ω : 2
    exact shigaBlockFamily_eq_finiteBlockWalk b M_h n idx ω
  rw [heq]
  exact hblocks_indep.comp (fun _ ↦ finiteBlockWalk N) (fun _ ↦ measurable_finiteBlockWalk N)

/-- Every walk block has the exact same law as the canonical Rademacher Donsker walk. -/
lemma identDistrib_shigaBlockFamily (b : HilbertBasis ℕ ℝ (Lp ℝ 2 (volume : Measure ℝ)))
    (M_h : ℝ) (n : ℕ) (idx : ℕ × ℕ × Bool) :
    IdentDistrib (shigaBlockFamily b M_h n idx)
      (donskerWalk (shigaStepsPerUnit b M_h n) (fun i ω ↦ shigaXi i 0 ω))
      shigaCoinMeasure shigaCoinMeasure := by
  set N : ℕ := shigaStepsPerUnit b M_h n
  let π₁ : ShigaCoin → (Fin N → Bool) := fun ω i ↦ ω (idx.2.1 * N + i.1, idx.1, idx.2.2)
  let π₀ : ShigaCoin → (Fin N → Bool) := fun ω i ↦ ω (i.1, 0, false)
  have hπ₁_inj : Function.Injective (fun i : Fin N ↦ (idx.2.1 * N + i.1, idx.1, idx.2.2)) := by
    intro i₁ i₂ h
    simp only [Prod.mk.injEq] at h
    exact Fin.ext (Nat.add_left_cancel h.1)
  have hπ₀_inj : Function.Injective (fun i : Fin N ↦ (i.1, 0, false)) := by
    intro i₁ i₂ h
    simp only [Prod.mk.injEq] at h
    exact Fin.ext h.1
  have hcoin : shigaCoinMeasure = Measure.infinitePi (fun _ : ℕ × ℕ × Bool ↦ uniformBoolMeasure) :=
    rfl
  have hπ_id : IdentDistrib π₁ π₀ shigaCoinMeasure shigaCoinMeasure := by
    refine ⟨(Measurable.of_eval fun i ↦ measurable_pi_apply _).aemeasurable,
      (Measurable.of_eval fun i ↦ measurable_pi_apply _).aemeasurable, ?_⟩
    rw [hcoin,
      Measure.map_infinitePi_infinitePi_of_inj (P := fun _ ↦ uniformBoolMeasure) hπ₁_inj,
      Measure.map_infinitePi_infinitePi_of_inj (P := fun _ ↦ uniformBoolMeasure) hπ₀_inj]
  have h1 : shigaBlockFamily b M_h n idx = finiteBlockWalk N ∘ π₁ :=
    funext (shigaBlockFamily_eq_finiteBlockWalk b M_h n idx)
  have h0 : donskerWalk N (fun i ω ↦ shigaXi i 0 ω) = finiteBlockWalk N ∘ π₀ := by
    funext ω
    refine donskerWalk_congr_lt fun i hi ↦ ?_
    simp [hi, shigaXi_def, π₀]
  rw [h1, h0]
  exact hπ_id.comp (measurable_finiteBlockWalk N)

end PastFutureAndBlocks

end ProbabilityTheory.Shiga
