/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Denjoy–Carleman Weight Sequences, Associated Functions, and Scale-Growth Calculus

Weight-sequence calculus for factorial-free Denjoy–Carleman weights `M : ℕ → ℝ`, their associated
functions `h_M`, `ω_M`, and `Λ_M = log ∘ ω_M`, and the scale-growth hierarchy `(G_β)`.

## Main declarations

* `Ultradifferentiable.IsWeightSeq`, `Ultradifferentiable.weightQuot`: normalized (`M 0 = 1`),
  monotone,
  logarithmically convex weights; monotonicity of quotients `μ_k = M_k / M_{k-1}`, product formula,
  and supermultiplicativity `M j * M k ≤ M (j + k)`.
* `Ultradifferentiable.IsDiffStable`, `Ultradifferentiable.IsQuasianalyticWeight`,
  `Ultradifferentiable.IsProperWeight`, `Ultradifferentiable.HasModerateGrowth`,
  `Ultradifferentiable.ExpEquiv`:
  standing stability, quasianalyticity, properness, moderate growth, and exponential equivalence.
* `Ultradifferentiable.assocInf`, `Ultradifferentiable.assocWeight`,
  `Ultradifferentiable.logAssocWeight`,
  `Ultradifferentiable.quotCount`: associated functions `h_M`, `ω_M`, `Λ_M`, and quotient counting
  function `N_M(T) = #{k ≥ 1 : μ_k ≤ T}`, with attainment, below-minimum bound, little-o decay,
  weight duality, and `ω_M(T) = ∑_{1 ≤ k ≤ N_M(T)} log (T / μ_k)`.
* `Ultradifferentiable.HasScaleGrowth`: condition `(G_β)`, `h_M`-equivalence,
  `(G_0) ↔ HasModerateGrowth`, monotonicity in `β`, `ExpEquiv` invariance, fixed-loss absorption,
  and continuation-loss absorption.

## Source correspondence

* `def:QDC`, `eq:standing-diff`, `eq:standing-qa`, `eq:proper-weight`: `IsWeightSeq`,
  `IsDiffStable`, `IsQuasianalyticWeight`, `IsProperWeight`.
* `eq:associated`, `eq:associated2`, `eq:below-minimum`, `eq:fixed-shift`: `assocInf`,
  `assocWeight`, `logAssocWeight`, `IsWeightSeq.pow_mul_le_one_of_assocInf_eq`,
  `shift_le_of_diffStable`.
* `def:Gbeta`, `rem:Gbeta-basic`, `lem:weight-calculus`, `eq:weight-duality`, `eq:moderate-growth`:
  `HasScaleGrowth`, `IsWeightSeq.hasScaleGrowth_iff_assocInf`, `IsWeightSeq.mul_le_add`,
  `IsWeightSeq.weight_duality`, `IsWeightSeq.assocInf_isLittleO_pow`,
  `IsWeightSeq.hasScaleGrowth_zero_iff_hasModerateGrowth`, `HasScaleGrowth.mono`,
  `IsWeightSeq.hasScaleGrowth_congr_expEquiv`.
* `lem:weight-loss`, `pos:absorption`, `stair:omega-count`, `app:stair-counting`:
  `IsWeightSeq.exists_mul_assocInf_rpow_le`, `IsWeightSeq.exists_exp_mul_assocWeight_ge`,
  `quotCount`, `IsWeightSeq.assocWeight_eq_sum_quotCount`.
-/

open Filter Topology

namespace Ultradifferentiable

@[expose] public section

/-! ### Weight sequence predicates and quotients -/

/-- A normalized (`M 0 = 1`), monotone, logarithmically convex weight sequence `M : ℕ → ℝ`. -/
def IsWeightSeq (M : ℕ → ℝ) : Prop :=
  M 0 = 1 ∧ Monotone M ∧ ∀ k ≥ 1, (M k) ^ 2 ≤ M (k - 1) * M (k + 1)

theorem isWeightSeq_def (M : ℕ → ℝ) :
    IsWeightSeq M = (M 0 = 1 ∧ Monotone M ∧ ∀ k ≥ 1, (M k) ^ 2 ≤ M (k - 1) * M (k + 1)) := rfl

@[simp, grind =]
theorem isWeightSeq_iff (M : ℕ → ℝ) :
    IsWeightSeq M ↔ M 0 = 1 ∧ Monotone M ∧ ∀ k ≥ 1, (M k) ^ 2 ≤ M (k - 1) * M (k + 1) := Iff.rfl

/-- Successive quotient `μ_k = M_k / M_{k - 1}` of a weight sequence `M`. -/
noncomputable def weightQuot (M : ℕ → ℝ) (k : ℕ) : ℝ := M k / M (k - 1)

theorem weightQuot_def (M : ℕ → ℝ) (k : ℕ) : weightQuot M k = M k / M (k - 1) := rfl

@[simp, grind =]
theorem weightQuot_succ (M : ℕ → ℝ) (k : ℕ) : weightQuot M (k + 1) = M (k + 1) / M k := rfl

/-- Differentiation stability: `∃ D ≥ 1, ∀ k, M (k + 1) ≤ D ^ (k + 1) * M k`. -/
def IsDiffStable (M : ℕ → ℝ) : Prop :=
  ∃ D ≥ (1 : ℝ), ∀ k : ℕ, M (k + 1) ≤ D ^ (k + 1) * M k

theorem isDiffStable_def (M : ℕ → ℝ) :
    IsDiffStable M = (∃ D ≥ (1 : ℝ), ∀ k : ℕ, M (k + 1) ≤ D ^ (k + 1) * M k) := rfl

@[simp, grind =]
theorem isDiffStable_iff (M : ℕ → ℝ) :
    IsDiffStable M ↔ ∃ D ≥ (1 : ℝ), ∀ k : ℕ, M (k + 1) ≤ D ^ (k + 1) * M k := Iff.rfl

/-- Denjoy–Carleman quasianalyticity condition: `∑_k M_k / ((k + 1) M_{k + 1}) = ∞`. -/
def IsQuasianalyticWeight (M : ℕ → ℝ) : Prop :=
  ¬ Summable (fun k : ℕ ↦ M k / ((k + 1 : ℝ) * M (k + 1)))

theorem isQuasianalyticWeight_def (M : ℕ → ℝ) :
    IsQuasianalyticWeight M = ¬ Summable (fun k : ℕ ↦ M k / ((k + 1 : ℝ) * M (k + 1))) := rfl

@[simp, grind =]
theorem isQuasianalyticWeight_iff (M : ℕ → ℝ) :
    IsQuasianalyticWeight M ↔ ¬ Summable (fun k : ℕ ↦ M k / ((k + 1 : ℝ) * M (k + 1))) := Iff.rfl

/-- Properness (non-analyticity) of a weight sequence: `M_k ^ (1 / k) → ∞`. -/
def IsProperWeight (M : ℕ → ℝ) : Prop :=
  Tendsto (fun k : ℕ ↦ (M k) ^ ((k : ℝ)⁻¹)) atTop atTop

theorem isProperWeight_def (M : ℕ → ℝ) :
    IsProperWeight M = Tendsto (fun k : ℕ ↦ (M k) ^ ((k : ℝ)⁻¹)) atTop atTop := rfl

@[simp, grind =]
theorem isProperWeight_iff (M : ℕ → ℝ) :
    IsProperWeight M ↔ Tendsto (fun k : ℕ ↦ (M k) ^ ((k : ℝ)⁻¹)) atTop atTop := Iff.rfl

/-- Moderate growth: `∃ H ≥ 1, ∀ j k, M (j + k) ≤ H ^ (j + k) * M j * M k`. -/
def HasModerateGrowth (M : ℕ → ℝ) : Prop :=
  ∃ H ≥ (1 : ℝ), ∀ j k : ℕ, M (j + k) ≤ H ^ (j + k) * M j * M k

theorem hasModerateGrowth_def (M : ℕ → ℝ) :
    HasModerateGrowth M = (∃ H ≥ (1 : ℝ), ∀ j k : ℕ, M (j + k) ≤ H ^ (j + k) * M j * M k) := rfl

@[simp, grind =]
theorem hasModerateGrowth_iff (M : ℕ → ℝ) :
    HasModerateGrowth M ↔ ∃ H ≥ (1 : ℝ), ∀ j k : ℕ, M (j + k) ≤ H ^ (j + k) * M j * M k := Iff.rfl

/-- Exponential equivalence: `∃ C ≥ 1, ∀ k, C⁻¹ ^ k * M k ≤ N k ∧ N k ≤ C ^ k * M k`. -/
def ExpEquiv (M N : ℕ → ℝ) : Prop :=
  ∃ C ≥ (1 : ℝ), ∀ k : ℕ, C⁻¹ ^ k * M k ≤ N k ∧ N k ≤ C ^ k * M k

theorem expEquiv_def (M N : ℕ → ℝ) :
    ExpEquiv M N = (∃ C ≥ (1 : ℝ), ∀ k : ℕ, C⁻¹ ^ k * M k ≤ N k ∧ N k ≤ C ^ k * M k) := rfl

@[simp, grind =]
theorem expEquiv_iff (M N : ℕ → ℝ) :
    ExpEquiv M N ↔ ∃ C ≥ (1 : ℝ), ∀ k : ℕ, C⁻¹ ^ k * M k ≤ N k ∧ N k ≤ C ^ k * M k := Iff.rfl

section BasicWeightSeq

variable {M : ℕ → ℝ}

theorem IsWeightSeq.zero_eq (hM : IsWeightSeq M) : M 0 = 1 := hM.1

theorem IsWeightSeq.monotone (hM : IsWeightSeq M) : Monotone M := hM.2.1

theorem IsWeightSeq.logConvex (hM : IsWeightSeq M) {k : ℕ} (hk : 1 ≤ k) :
    (M k) ^ 2 ≤ M (k - 1) * M (k + 1) := hM.2.2 k hk

theorem IsWeightSeq.one_le (hM : IsWeightSeq M) (k : ℕ) : 1 ≤ M k := by
  rw [← hM.zero_eq]; exact hM.monotone (Nat.zero_le k)

theorem IsWeightSeq.pos (hM : IsWeightSeq M) (k : ℕ) : 0 < M k :=
  lt_of_lt_of_le zero_lt_one (hM.one_le k)

theorem IsWeightSeq.ne_zero (hM : IsWeightSeq M) (k : ℕ) : M k ≠ 0 := ne_of_gt (hM.pos k)

theorem IsWeightSeq.one_le_weightQuot (hM : IsWeightSeq M) (k : ℕ) : 1 ≤ weightQuot M k := by
  rw [weightQuot_def, one_le_div (hM.pos (k - 1))]; exact hM.monotone (Nat.sub_le k 1)

theorem IsWeightSeq.weightQuot_pos (hM : IsWeightSeq M) (k : ℕ) : 0 < weightQuot M k :=
  lt_of_lt_of_le zero_lt_one (hM.one_le_weightQuot k)

/-- Logarithmic convexity implies monotonicity of `μ_k = M_k / M_{k - 1}` for `1 ≤ i ≤ j`. -/
theorem IsWeightSeq.weightQuot_mono (hM : IsWeightSeq M) {i j : ℕ} (hi : 1 ≤ i) (hij : i ≤ j) :
    weightQuot M i ≤ weightQuot M j := by
  induction j, hij using Nat.le_induction with
  | base => exact le_rfl
  | succ m hm ih =>
    refine ih.trans ?_
    rw [weightQuot_def, weightQuot_succ, div_le_div_iff₀ (hM.pos (m - 1)) (hM.pos m)]
    simpa [sq, mul_comm] using hM.logConvex (hi.trans hm)

/-- Telescoping product representation `M k = ∏ i ∈ Finset.Icc 1 k, weightQuot M i`. -/
theorem IsWeightSeq.prod_weightQuot (hM : IsWeightSeq M) (k : ℕ) :
    ∏ i ∈ Finset.Icc 1 k, weightQuot M i = M k := by
  induction k with
  | zero => simp [hM.zero_eq]
  | succ n ih =>
    rw [show Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) by ext i; simp; omega,
      Finset.prod_insert (by simp), ih, weightQuot_succ, div_mul_cancel₀ _ (hM.ne_zero n)]

private lemma IsWeightSeq.div_eq_prod_weightQuot (hM : IsWeightSeq M) {a b : ℕ} (hab : a ≤ b) :
    M b / M a = ∏ i ∈ Finset.Icc (a + 1) b, weightQuot M i := by
  rw [← hM.prod_weightQuot b, ← hM.prod_weightQuot a,
    show Finset.Icc 1 b = Finset.Icc 1 a ∪ Finset.Icc (a + 1) b by ext i; simp; omega,
    Finset.prod_union (Finset.disjoint_left.mpr fun i h1 h2 ↦ by simp at h1 h2; omega),
    mul_div_cancel_left₀ _ (hM.prod_weightQuot a ▸ hM.ne_zero a)]

private lemma IsWeightSeq.div_le_pow_of_weightQuot_le (hM : IsWeightSeq M) {a b : ℕ} {C : ℝ}
    (hab : a ≤ b) (hle : ∀ i ∈ Finset.Icc (a + 1) b, weightQuot M i ≤ C) :
    M b / M a ≤ C ^ (b - a) := by
  rw [hM.div_eq_prod_weightQuot hab]
  calc
    ∏ i ∈ Finset.Icc (a + 1) b, weightQuot M i ≤ ∏ _i ∈ Finset.Icc (a + 1) b, C :=
      Finset.prod_le_prod₀ (fun i _ ↦ (hM.weightQuot_pos i).le) hle
    _ = C ^ (b - a) := by
      rw [Finset.prod_const, Nat.card_Icc, show b + 1 - (a + 1) = b - a by omega]

private lemma IsWeightSeq.pow_le_div_of_le_weightQuot (hM : IsWeightSeq M) {a b : ℕ} {C : ℝ}
    (hab : a ≤ b) (hC : 0 ≤ C) (hle : ∀ i ∈ Finset.Icc (a + 1) b, C ≤ weightQuot M i) :
    C ^ (b - a) ≤ M b / M a := by
  rw [hM.div_eq_prod_weightQuot hab]
  calc
    C ^ (b - a) = ∏ _i ∈ Finset.Icc (a + 1) b, C := by
      rw [Finset.prod_const, Nat.card_Icc, show b + 1 - (a + 1) = b - a by omega]
    _ ≤ ∏ i ∈ Finset.Icc (a + 1) b, weightQuot M i := Finset.prod_le_prod₀ (fun _ _ ↦ hC) hle

/-- Supermultiplicativity `M j * M k ≤ M (j + k)` of a weight sequence. -/
theorem IsWeightSeq.mul_le_add (hM : IsWeightSeq M) (j k : ℕ) : M j * M k ≤ M (j + k) := by
  induction k with
  | zero => simp [hM.zero_eq]
  | succ n ih =>
    have h1 := mul_le_mul_of_nonneg_right ih (hM.weightQuot_pos (n + 1)).le
    have h2 := mul_le_mul_of_nonneg_left
      (hM.weightQuot_mono (Nat.succ_pos n) (by omega : n + 1 ≤ j + n + 1)) (hM.pos (j + n)).le
    have hl : M j * M (n + 1) = (M j * M n) * weightQuot M (n + 1) := by
      rw [weightQuot_succ]; field_simp [hM.ne_zero n]
    have hr : M (j + n) * weightQuot M (j + n + 1) = M (j + (n + 1)) := by
      rw [weightQuot_succ, Nat.add_assoc]; field_simp [hM.ne_zero (j + n)]
    linarith

/-- Iterated differentiation-stability shift bound
`M (k + s) ≤ D ^ (s * k + s * (s + 1) / 2) * M k`. -/
theorem shift_le_of_diffStable {D : ℝ} (hD0 : 0 ≤ D)
    (hD : ∀ k : ℕ, M (k + 1) ≤ D ^ (k + 1) * M k) (k s : ℕ) :
    M (k + s) ≤ D ^ (s * k + s * (s + 1) / 2) * M k := by
  induction s with
  | zero => simp
  | succ s ih =>
    have hexp : (k + s + 1) + (s * k + s * (s + 1) / 2) =
        (s + 1) * k + (s + 1) * (s + 2) / 2 := by
      rw [show (s + 1) * (s + 2) / 2 = s * (s + 1) / 2 + (s + 1) by
        rw [show (s + 1) * (s + 2) = s * (s + 1) + 2 * (s + 1) by ring,
          Nat.add_mul_div_left _ _ (by decide)]]; ring
    exact (hD (k + s)).trans ((mul_le_mul_of_nonneg_left ih (pow_nonneg hD0 _)).trans_eq
      (by rw [← mul_assoc, ← pow_add, hexp]))

/-- Existential form of the iterated shift bound for a differentiation-stable weight sequence. -/
theorem IsDiffStable.exists_shift_le (hM : IsDiffStable M) :
    ∃ D ≥ (1 : ℝ), ∀ k s : ℕ, M (k + s) ≤ D ^ (s * k + s * (s + 1) / 2) * M k := by
  rcases hM with ⟨D, hD1, hD⟩; exact ⟨D, hD1, shift_le_of_diffStable (by linarith) hD⟩

/-- Quasianalyticity is equivalent to divergence of the partial sums of
`M k / ((k + 1) * M (k + 1))` to `+∞`. -/
theorem IsWeightSeq.isQuasianalyticWeight_iff_tendsto (hM : IsWeightSeq M) :
    IsQuasianalyticWeight M ↔
      Tendsto (fun n : ℕ ↦ ∑ k ∈ Finset.range n, M k / ((k + 1 : ℝ) * M (k + 1))) atTop atTop := by
  have hnn : ∀ k : ℕ, 0 ≤ M k / ((k + 1 : ℝ) * M (k + 1)) := fun k ↦
    div_nonneg (hM.pos k).le (mul_nonneg (by positivity) (hM.pos (k + 1)).le)
  rw [isQuasianalyticWeight_iff, summable_iff_not_tendsto_nat_atTop_of_nonneg hnn, not_not]

/-- Quasianalyticity expressed in terms of the successive quotients `weightQuot`. -/
theorem IsWeightSeq.isQuasianalyticWeight_iff_weightQuot (hM : IsWeightSeq M) :
    IsQuasianalyticWeight M ↔
      ¬ Summable (fun k : ℕ ↦ ((k + 1 : ℝ) * weightQuot M (k + 1))⁻¹) := by
  rw [isQuasianalyticWeight_iff, show (fun k : ℕ ↦ M k / ((k + 1 : ℝ) * M (k + 1))) =
    fun k : ℕ ↦ ((k + 1 : ℝ) * weightQuot M (k + 1))⁻¹ by
      ext k; rw [weightQuot_succ]
      have h1 : (k + 1 : ℝ) ≠ 0 := by positivity
      field_simp [hM.ne_zero k, hM.ne_zero (k + 1), h1]]

/-- For a weight sequence `M`, properness `(M k) ^ (1 / k) → ∞` is equivalent to
`M (k + 1) / M k → ∞`. -/
theorem IsWeightSeq.isProperWeight_iff_tendsto_weightQuot (hM : IsWeightSeq M) :
    IsProperWeight M ↔ Tendsto (fun k : ℕ ↦ M (k + 1) / M k) atTop atTop := by
  constructor
  · intro hp
    rw [isProperWeight_iff, tendsto_atTop_atTop] at hp; rw [tendsto_atTop_atTop]; intro b
    rcases hp b with ⟨N, hN⟩
    refine ⟨N, fun k hk ↦ (hN (k + 1) (by omega)).trans ?_⟩
    have hprod : M (k + 1) ≤ (M (k + 1) / M k) ^ (k + 1) := by
      simpa [hM.zero_eq, weightQuot_succ] using hM.div_le_pow_of_weightQuot_le (Nat.zero_le (k + 1))
        fun i hi ↦ by simp only [Finset.mem_Icc] at hi; exact hM.weightQuot_mono hi.1 hi.2
    exact (Real.rpow_le_rpow (hM.pos (k + 1)).le hprod (by positivity)).trans_eq (by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (div_nonneg (hM.pos _).le (hM.pos _).le),
        mul_inv_cancel₀ (by positivity : ((k + 1 : ℕ) : ℝ) ≠ 0), Real.rpow_one])
  · intro hq
    rw [isProperWeight_iff, tendsto_atTop_atTop]; rw [tendsto_atTop_atTop] at hq; intro b
    let B : ℝ := max b 1
    have hB1 : 1 ≤ B := le_max_right b 1
    rcases hq (B ^ 2) with ⟨K, hK⟩
    refine ⟨max (2 * (K + 1)) 1, fun k hk ↦ (le_max_left b 1).trans ?_⟩
    have hk2 : 2 * (K + 1) ≤ k := (le_max_left _ _).trans hk
    have hk1 : 1 ≤ k := (le_max_right _ _).trans hk
    have hprod_ge : (B ^ 2) ^ (k - K) ≤ M k := by
      have htail := hM.pow_le_div_of_le_weightQuot (a := K) (b := k) (C := B ^ 2) (by omega)
        (by positivity) fun i hi ↦ by
          simp only [Finset.mem_Icc] at hi
          rw [show i = (i - 1) + 1 by omega, weightQuot_succ]; exact hK (i - 1) (by omega)
      have hmul := mul_le_mul_of_nonneg_right htail (hM.pos K).le
      rw [div_mul_cancel₀ _ (hM.ne_zero K)] at hmul
      exact (le_mul_of_one_le_right (by positivity) (hM.one_le K)).trans hmul
    have hexp_ge : (1 / 2 : ℝ) ≤ ((k - K : ℕ) : ℝ) * (k : ℝ)⁻¹ := by
      rw [← div_eq_mul_inv, div_le_div_iff₀ (by norm_num) (Nat.cast_pos.mpr hk1)]
      exact_mod_cast (by omega : 1 * k ≤ (k - K) * 2)
    calc
      B = (B ^ 2) ^ (1 / 2 : ℝ) := by
          rw [← Real.rpow_natCast B 2, ← Real.rpow_mul (by linarith)]; norm_num
      _ ≤ ((B ^ 2) ^ (k - K)) ^ ((k : ℝ)⁻¹) := by
          rw [← Real.rpow_natCast (B ^ 2), ← Real.rpow_mul (by positivity)]
          exact Real.rpow_le_rpow_of_exponent_le (by nlinarith : (1 : ℝ) ≤ B ^ 2) hexp_ge
      _ ≤ (M k) ^ ((k : ℝ)⁻¹) := Real.rpow_le_rpow (by positivity) hprod_ge (by positivity)

/-- Properness implies `weightQuot M k → ∞`. -/
theorem IsWeightSeq.tendsto_weightQuot_of_isProperWeight (hM : IsWeightSeq M)
    (hp : IsProperWeight M) : Tendsto (weightQuot M) atTop atTop := by
  rw [tendsto_atTop_atTop]; intro b
  rcases tendsto_atTop_atTop.mp (hM.isProperWeight_iff_tendsto_weightQuot.mp hp) b with ⟨N, hN⟩
  exact ⟨N + 1, fun k hk ↦ by
    rw [show k = (k - 1) + 1 by omega, weightQuot_succ]; exact hN (k - 1) (by omega)⟩

/-- Moderate growth implies differentiation stability for any weight sequence. -/
theorem IsWeightSeq.isDiffStable_of_hasModerateGrowth (hM : IsWeightSeq M)
    (hmg : HasModerateGrowth M) : IsDiffStable M := by
  rcases hmg with ⟨H, hH1, hH⟩
  refine ⟨H * M 1, by nlinarith [hM.one_le 1], fun k ↦ ?_⟩
  have hM1_pow : M 1 ≤ (M 1) ^ (k + 1) := by
    simpa using pow_le_pow_right₀ (hM.one_le 1) (Nat.succ_pos k)
  exact (hH k 1).trans (by
    rw [mul_pow]; calc
      H ^ (k + 1) * M k * M 1 = H ^ (k + 1) * M 1 * M k := by ring
      _ ≤ H ^ (k + 1) * (M 1) ^ (k + 1) * M k := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hM1_pow (pow_nonneg (by linarith) _)) (hM.pos k).le)

/-- Exponential equivalence is reflexive. -/
theorem ExpEquiv.refl (M : ℕ → ℝ) : ExpEquiv M M := ⟨1, le_rfl, fun _ ↦ by simp⟩

/-- Exponential equivalence is symmetric. -/
theorem ExpEquiv.symm {M N : ℕ → ℝ} (h : ExpEquiv M N) : ExpEquiv N M := by
  rcases h with ⟨C, hC1, hC⟩
  have hC0 : 0 < C := lt_of_lt_of_le zero_lt_one hC1
  refine ⟨C, hC1, fun k ↦ ⟨?_, ?_⟩⟩
  · exact (mul_le_mul_of_nonneg_left (hC k).2 (by positivity)).trans_eq
      (by rw [← mul_assoc, ← mul_pow, inv_mul_cancel₀ hC0.ne', one_pow, one_mul])
  · exact (mul_le_mul_of_nonneg_left (hC k).1 (by positivity)).trans_eq'
      (by rw [← mul_assoc, ← mul_pow, mul_inv_cancel₀ hC0.ne', one_pow, one_mul])

/-- Exponential equivalence is transitive. -/
theorem ExpEquiv.trans {M N P : ℕ → ℝ} (h1 : ExpEquiv M N) (h2 : ExpEquiv N P) : ExpEquiv M P := by
  rcases h1 with ⟨C₁, hC₁, h1⟩; rcases h2 with ⟨C₂, hC₂, h2⟩
  refine ⟨C₁ * C₂, by nlinarith, fun k ↦ ⟨?_, ?_⟩⟩
  · exact ((mul_le_mul_of_nonneg_left (h1 k).1 (by positivity)).trans (h2 k).1).trans_eq'
      (by rw [mul_inv, mul_pow]; ring)
  · exact ((h2 k).2.trans (mul_le_mul_of_nonneg_left (h1 k).2 (by positivity))).trans_eq
      (by rw [mul_pow]; ring)

end BasicWeightSeq

/-! ### Associated functions `h_M`, `ω_M`, `Λ_M`, and quotient counting -/

/-- Infimal associated function `h_M(t) = inf_{k ≥ 0} t^k M_k`. -/
noncomputable def assocInf (M : ℕ → ℝ) (t : ℝ) : ℝ := ⨅ k : ℕ, t ^ k * M k

theorem assocInf_def (M : ℕ → ℝ) (t : ℝ) : assocInf M t = ⨅ k : ℕ, t ^ k * M k := rfl

/-- Logarithmic associated function `ω_M(T) = sup_{k ≥ 0} log (T^k / M_k)`. -/
noncomputable def assocWeight (M : ℕ → ℝ) (T : ℝ) : ℝ := ⨆ k : ℕ, Real.log (T ^ k / M k)

theorem assocWeight_def (M : ℕ → ℝ) (T : ℝ) :
    assocWeight M T = ⨆ k : ℕ, Real.log (T ^ k / M k) := rfl

/-- Quotient counting function `N_M(T) = #{k ≥ 1 : μ_k ≤ T}`. -/
noncomputable def quotCount (M : ℕ → ℝ) (T : ℝ) : ℕ :=
  Nat.card {k : ℕ | 1 ≤ k ∧ weightQuot M k ≤ T}

theorem quotCount_def (M : ℕ → ℝ) (T : ℝ) :
    quotCount M T = Nat.card {k : ℕ | 1 ≤ k ∧ weightQuot M k ≤ T} := rfl

/-- Double-logarithmic associated function `Λ_M(T) = log (ω_M(T))`. -/
noncomputable def logAssocWeight (M : ℕ → ℝ) (T : ℝ) : ℝ := Real.log (assocWeight M T)

theorem logAssocWeight_def (M : ℕ → ℝ) (T : ℝ) :
    logAssocWeight M T = Real.log (assocWeight M T) := rfl

@[simp, grind =]
theorem logAssocWeight_apply (M : ℕ → ℝ) (T : ℝ) :
    logAssocWeight M T = Real.log (assocWeight M T) := rfl

section AssociatedFunctions

variable {M : ℕ → ℝ}

theorem IsWeightSeq.assocInf_bddBelow (hM : IsWeightSeq M) {t : ℝ} (ht : 0 ≤ t) :
    BddBelow (Set.range fun k : ℕ ↦ t ^ k * M k) :=
  ⟨0, by rintro _ ⟨k, rfl⟩; exact mul_nonneg (pow_nonneg ht k) (hM.pos k).le⟩

theorem IsWeightSeq.assocInf_nonneg (hM : IsWeightSeq M) {t : ℝ} (ht : 0 ≤ t) : 0 ≤ assocInf M t :=
  le_ciInf fun k ↦ mul_nonneg (pow_nonneg ht k) (hM.pos k).le

theorem IsWeightSeq.assocInf_le (hM : IsWeightSeq M) {t : ℝ} (ht : 0 ≤ t) (k : ℕ) :
    assocInf M t ≤ t ^ k * M k := ciInf_le (hM.assocInf_bddBelow ht) k

theorem IsWeightSeq.assocInf_le_one (hM : IsWeightSeq M) {t : ℝ} (ht : 0 ≤ t) :
    assocInf M t ≤ 1 := by simpa [hM.zero_eq] using hM.assocInf_le ht 0

theorem IsWeightSeq.assocInf_mono (hM : IsWeightSeq M) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    assocInf M s ≤ assocInf M t :=
  le_ciInf fun k ↦ (hM.assocInf_le hs k).trans
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hs hst k) (hM.pos k).le)

theorem IsWeightSeq.monotoneOn_assocInf (hM : IsWeightSeq M) :
    MonotoneOn (assocInf M) (Set.Ioi 0) :=
  fun _ hs _ _ hst ↦ hM.assocInf_mono (le_of_lt hs) hst

/-- For a proper weight sequence `M` and `t > 0`, the infimum defining `h_M(t)` is attained. -/
theorem IsWeightSeq.exists_assocInf_eq (hM : IsWeightSeq M) (hp : IsProperWeight M)
    {t : ℝ} (ht : 0 < t) : ∃ N : ℕ, assocInf M t = t ^ N * M N := by
  rw [isProperWeight_iff, tendsto_atTop_atTop] at hp
  rcases hp t⁻¹ with ⟨K, hK⟩
  have hge1 : ∀ k ≥ max K 1, 1 ≤ t ^ k * M k := fun k hk ↦ by
    have hk0 : (k : ℝ) ≠ 0 := by have : 1 ≤ k := (le_max_right K 1).trans hk; positivity
    have hpow : (t⁻¹) ^ k ≤ M k := by
      calc
        (t⁻¹) ^ k = (t⁻¹) ^ (k : ℝ) := (Real.rpow_natCast _ _).symm
        _ ≤ ((M k) ^ ((k : ℝ)⁻¹)) ^ (k : ℝ) :=
          Real.rpow_le_rpow (by positivity) (hK k ((le_max_left K 1).trans hk)) (by positivity)
        _ = M k := by rw [← Real.rpow_mul (hM.pos k).le, inv_mul_cancel₀ hk0, Real.rpow_one]
    have hmul := mul_le_mul_of_nonneg_left hpow (pow_nonneg ht.le k)
    rwa [← mul_pow, mul_inv_cancel₀ ht.ne', one_pow] at hmul
  rcases (Finset.range (max K 1 + 1)).exists_min_image (fun k ↦ t ^ k * M k)
    ⟨0, Finset.mem_range.mpr (Nat.succ_pos _)⟩ with ⟨N, _, hNmin⟩
  refine ⟨N, le_antisymm (hM.assocInf_le ht.le N) (le_ciInf fun k ↦ ?_)⟩
  by_cases hk : k ≤ max K 1
  · exact hNmin k (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))
  · exact (by simpa [hM.zero_eq] using hNmin 0 (Finset.mem_range.mpr (Nat.succ_pos _)) :
      t ^ N * M N ≤ 1).trans (hge1 k (by omega))

theorem IsWeightSeq.assocInf_pos (hM : IsWeightSeq M) (hp : IsProperWeight M)
    {t : ℝ} (ht : 0 < t) : 0 < assocInf M t := by
  rcases hM.exists_assocInf_eq hp ht with ⟨N, hN⟩; rw [hN]; exact mul_pos (pow_pos ht N) (hM.pos N)

private lemma mul_sum_range_le_of_monotone {Δ : ℕ → ℝ} (hΔ : Monotone Δ) {k N : ℕ} (hkN : k ≤ N) :
    (N : ℝ) * ∑ j ∈ Finset.range k, Δ j ≤ (k : ℝ) * ∑ j ∈ Finset.range N, Δ j := by
  rw [← Finset.sum_range_add_sum_Ico Δ hkN]
  have hsub : ((N - k : ℕ) : ℝ) * ∑ j ∈ Finset.range k, Δ j ≤
      (k : ℝ) * ∑ i ∈ Finset.Ico k N, Δ i := by
    rw [show ((N - k : ℕ) : ℝ) * ∑ j ∈ Finset.range k, Δ j =
          ∑ _i ∈ Finset.Ico k N, ∑ j ∈ Finset.range k, Δ j by
        rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul],
      show (k : ℝ) * ∑ i ∈ Finset.Ico k N, Δ i =
          ∑ i ∈ Finset.Ico k N, ∑ _j ∈ Finset.range k, Δ i by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]]
    refine Finset.sum_le_sum fun i hi ↦ Finset.sum_le_sum fun j hj ↦ ?_
    simp only [Finset.mem_Ico] at hi; simp only [Finset.mem_range] at hj; exact hΔ (by omega)
  rw [Nat.cast_sub hkN] at hsub; linarith

/-- If `N` minimizes `t ^ k * M k`, then `t ^ k * M k ≤ 1` for every `0 ≤ k ≤ N`. -/
theorem IsWeightSeq.pow_mul_le_one_of_assocInf_eq (hM : IsWeightSeq M) {t : ℝ} (ht : 0 < t)
    {N : ℕ} (hN : assocInf M t = t ^ N * M N) {k : ℕ} (hk : k ≤ N) : t ^ k * M k ≤ 1 := by
  rcases Nat.eq_zero_or_pos N with rfl | hNpos
  · cases Nat.le_zero.mp hk; simp [hM.zero_eq]
  · let Δ : ℕ → ℝ := fun j ↦ Real.log (t * weightQuot M (j + 1))
    have hΔmono : Monotone Δ := fun i j hij ↦
      Real.log_le_log (mul_pos ht (hM.weightQuot_pos (i + 1)))
        (mul_le_mul_of_nonneg_left (hM.weightQuot_mono (Nat.succ_pos i) (by omega)) ht.le)
    have hlog_sum : ∀ n : ℕ, Real.log (t ^ n * M n) = ∑ j ∈ Finset.range n, Δ j := fun n ↦ by
      induction n with
      | zero => simp [hM.zero_eq]
      | succ n ih =>
        rw [Finset.sum_range_succ, ← ih,
          show t ^ (n + 1) * M (n + 1) = (t ^ n * M n) * (t * weightQuot M (n + 1)) by
            rw [pow_succ, weightQuot_succ]; field_simp [hM.ne_zero n],
          Real.log_mul (mul_pos (pow_pos ht n) (hM.pos n)).ne'
            (mul_pos ht (hM.weightQuot_pos (n + 1))).ne']
    have hNle : Real.log (t ^ N * M N) ≤ 0 :=
      Real.log_nonpos (mul_pos (pow_pos ht N) (hM.pos N)).le (hN ▸ hM.assocInf_le_one ht.le)
    have hineq := mul_sum_range_le_of_monotone hΔmono hk
    rw [← hlog_sum k, ← hlog_sum N] at hineq
    have hlogk : Real.log (t ^ k * M k) ≤ 0 := by
      have : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hNpos
      have : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
      nlinarith
    have hexp := Real.exp_le_exp.mpr hlogk
    rwa [Real.exp_log (mul_pos (pow_pos ht k) (hM.pos k)), Real.exp_zero] at hexp

/-- Superpolynomial decay `h_M(t) = o(t ^ N)` as `t → 0⁺` for every fixed `N : ℕ`. -/
theorem IsWeightSeq.assocInf_isLittleO_pow (hM : IsWeightSeq M) (N : ℕ) :
    assocInf M =o[𝓝[>] (0 : ℝ)] fun t : ℝ ↦ t ^ N := by
  rw [Asymptotics.isLittleO_iff]; intro c hc
  filter_upwards [Ioo_mem_nhdsGT (div_pos hc (hM.pos (N + 1)))] with t ht
  rw [Real.norm_of_nonneg (hM.assocInf_nonneg ht.1.le),
    Real.norm_of_nonneg (pow_nonneg ht.1.le N)]
  have htm : t * M (N + 1) ≤ c := le_of_lt ((lt_div_iff₀ (hM.pos (N + 1))).mp ht.2)
  calc
    assocInf M t ≤ t ^ (N + 1) * M (N + 1) := hM.assocInf_le ht.1.le (N + 1)
    _ = (t * M (N + 1)) * t ^ N := by rw [pow_succ]; ring
    _ ≤ c * t ^ N := mul_le_mul_of_nonneg_right htm (pow_nonneg ht.1.le N)

private lemma IsWeightSeq.log_div_eq_neg_log_inv_mul (hM : IsWeightSeq M) {T : ℝ} (hT : 0 < T)
    (k : ℕ) : Real.log (T ^ k / M k) = -Real.log ((T⁻¹) ^ k * M k) := by
  rw [← Real.log_inv]; congr 1; rw [inv_pow]; field_simp [hT.ne', hM.ne_zero k]

/-- Identity `ω_M(T) = - log (h_M(T⁻¹))` for a proper weight sequence and `T > 0`. -/
theorem IsWeightSeq.assocWeight_eq_neg_log_assocInf (hM : IsWeightSeq M) (hp : IsProperWeight M)
    {T : ℝ} (hT : 0 < T) : assocWeight M T = -Real.log (assocInf M T⁻¹) := by
  have hTinv : 0 < T⁻¹ := inv_pos.mpr hT
  rcases hM.exists_assocInf_eq hp hTinv with ⟨N, hN⟩
  have hbd : ∀ k : ℕ, Real.log (T ^ k / M k) ≤ -Real.log (assocInf M T⁻¹) := fun k ↦ by
    rw [hM.log_div_eq_neg_log_inv_mul hT k, neg_le_neg_iff]
    exact Real.log_le_log (hM.assocInf_pos hp hTinv) (hM.assocInf_le hTinv.le k)
  refine le_antisymm (ciSup_le hbd) ?_
  rw [show -Real.log (assocInf M T⁻¹) = Real.log (T ^ N / M N) by
    rw [hN, hM.log_div_eq_neg_log_inv_mul hT N]]
  exact le_ciSup ⟨-Real.log (assocInf M T⁻¹), by rintro _ ⟨k, rfl⟩; exact hbd k⟩ N

theorem IsWeightSeq.assocInf_inv_eq_exp_neg_assocWeight (hM : IsWeightSeq M)
    (hp : IsProperWeight M) {T : ℝ} (hT : 0 < T) :
    assocInf M T⁻¹ = Real.exp (-assocWeight M T) := by
  rw [hM.assocWeight_eq_neg_log_assocInf hp hT, neg_neg,
    Real.exp_log (hM.assocInf_pos hp (inv_pos.mpr hT))]

theorem IsWeightSeq.assocWeight_bddAbove (hM : IsWeightSeq M) (hp : IsProperWeight M)
    {T : ℝ} (hT : 0 < T) : BddAbove (Set.range fun k : ℕ ↦ Real.log (T ^ k / M k)) := by
  refine ⟨-Real.log (assocInf M T⁻¹), ?_⟩
  rintro _ ⟨k, rfl⟩; dsimp only; rw [hM.log_div_eq_neg_log_inv_mul hT k, neg_le_neg_iff]
  exact Real.log_le_log (hM.assocInf_pos hp (inv_pos.mpr hT)) (hM.assocInf_le (inv_pos.mpr hT).le k)

theorem IsWeightSeq.le_assocWeight (hM : IsWeightSeq M) (hp : IsProperWeight M)
    {T : ℝ} (hT : 0 < T) (k : ℕ) : Real.log (T ^ k / M k) ≤ assocWeight M T :=
  le_ciSup (hM.assocWeight_bddAbove hp hT) k

theorem IsWeightSeq.pow_mul_exp_neg_assocWeight_le (hM : IsWeightSeq M) (hp : IsProperWeight M)
    {T : ℝ} (hT : 0 < T) (k : ℕ) : T ^ k * Real.exp (-assocWeight M T) ≤ M k := by
  have hexp := Real.exp_le_exp.mpr (hM.le_assocWeight hp hT k)
  rw [Real.exp_log (div_pos (pow_pos hT k) (hM.pos k)), div_le_iff₀ (hM.pos k)] at hexp
  rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]; linarith

theorem IsWeightSeq.assocWeight_nonneg (hM : IsWeightSeq M) (hp : IsProperWeight M)
    {T : ℝ} (hT : 0 < T) : 0 ≤ assocWeight M T := by
  simpa [hM.zero_eq] using hM.le_assocWeight hp hT 0

theorem IsWeightSeq.monotoneOn_assocWeight (hM : IsWeightSeq M) (hp : IsProperWeight M) :
    MonotoneOn (assocWeight M) (Set.Ioi 0) := fun _ hS _ hT hST ↦ by
  rw [hM.assocWeight_eq_neg_log_assocInf hp hS, hM.assocWeight_eq_neg_log_assocInf hp hT,
    neg_le_neg_iff]
  exact Real.log_le_log (hM.assocInf_pos hp (inv_pos.mpr hT))
    (hM.assocInf_mono (inv_pos.mpr hT).le (inv_anti₀ hS hST))

/-- For a proper weight sequence `M`, `ω_M(T) → ∞` as `T → ∞`. -/
theorem IsWeightSeq.tendsto_assocWeight_atTop (hM : IsWeightSeq M) (hp : IsProperWeight M) :
    Tendsto (assocWeight M) atTop atTop :=
  tendsto_atTop_mono' atTop
    (by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
      simpa using hM.le_assocWeight hp hT 1)
    (Real.tendsto_log_atTop.comp (tendsto_id.atTop_div_const (hM.pos 1)))

/-- Weight duality: `M k = sSup {x | ∃ T > 0, x = T ^ k * exp (-ω_M(T))}` for every `k : ℕ`. -/
theorem IsWeightSeq.weight_duality (hM : IsWeightSeq M) (hp : IsProperWeight M) (k : ℕ) :
    M k = sSup {x : ℝ | ∃ T > (0 : ℝ), x = T ^ k * Real.exp (-assocWeight M T)} := by
  symm
  refine IsGreatest.csSup_eq ⟨?_, fun _ ⟨T, hT, hx⟩ ↦
    hx ▸ hM.pow_mul_exp_neg_assocWeight_le hp hT k⟩
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · refine ⟨1, zero_lt_one, ?_⟩
    have hw1 : assocWeight M 1 = 0 := le_antisymm
      (ciSup_le fun j ↦ by
        rw [one_pow]; exact Real.log_nonpos (div_nonneg zero_le_one (hM.pos j).le)
          ((div_le_one (hM.pos j)).mpr (hM.one_le j)))
      (hM.assocWeight_nonneg hp zero_lt_one)
    simp [hw1, hM.zero_eq]
  · let T : ℝ := weightQuot M k
    have hT : 0 < T := hM.weightQuot_pos k
    refine ⟨T, hT, ?_⟩
    have hwT : assocWeight M T = Real.log (T ^ k / M k) := by
      refine le_antisymm (ciSup_le fun j ↦ ?_) (hM.le_assocWeight hp hT k)
      refine Real.log_le_log (div_pos (pow_pos hT j) (hM.pos j)) ?_
      rw [div_le_div_iff₀ (hM.pos j) (hM.pos k)]
      by_cases hjk : j ≤ k
      · have hle := hM.div_le_pow_of_weightQuot_le (C := T) hjk fun i hi ↦ by
          simp only [Finset.mem_Icc] at hi; exact hM.weightQuot_mono (by omega) hi.2
        have hmul := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hle (pow_nonneg hT.le j)) (hM.pos j).le
        rwa [← pow_add, Nat.add_sub_of_le hjk, mul_assoc, div_mul_cancel₀ _ (hM.ne_zero j)] at hmul
      · have hkj : k ≤ j := by omega
        have hge := hM.pow_le_div_of_le_weightQuot (C := T) hkj hT.le fun i hi ↦ by
          simp only [Finset.mem_Icc] at hi; exact hM.weightQuot_mono hk (by omega)
        have hmul := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hge (pow_nonneg hT.le k)) (hM.pos k).le
        rw [← pow_add, Nat.add_sub_of_le hkj, mul_assoc, div_mul_cancel₀ _ (hM.ne_zero k)] at hmul
        linarith
    rw [hwT, Real.exp_neg, Real.exp_log (div_pos (pow_pos hT k) (hM.pos k)), inv_div]
    field_simp [hT.ne', hM.ne_zero k]

/-- Characterization of `quotCount M T`: for `k ≥ 1`, `k ≤ quotCount M T ↔ weightQuot M k ≤ T`. -/
theorem IsWeightSeq.le_quotCount_iff (hM : IsWeightSeq M) (hp : IsProperWeight M)
    (T : ℝ) {k : ℕ} (hk : 1 ≤ k) : k ≤ quotCount M T ↔ weightQuot M k ≤ T := by
  let S : Set ℕ := {i : ℕ | 1 ≤ i ∧ weightQuot M i ≤ T}
  have hSfin : S.Finite := by
    rcases tendsto_atTop_atTop.mp (hM.tendsto_weightQuot_of_isProperWeight hp) (T + 1) with ⟨K, hK⟩
    refine (Set.finite_Iio K).subset fun i hi ↦ ?_
    by_contra hge; simp only [Set.mem_Iio, not_lt] at hge; linarith [hK i hge, hi.2]
  have hS_eq : S = Set.Icc 1 (quotCount M T) := by
    by_cases hne : S.Nonempty
    · have hfn : hSfin.toFinset.Nonempty := hne.elim fun x hx ↦ ⟨x, hSfin.mem_toFinset.mpr hx⟩
      let m := hSfin.toFinset.max' hfn
      have hmS : m ∈ S := hSfin.mem_toFinset.mp (Finset.max'_mem _ hfn)
      have hSIcc : S = Set.Icc 1 m := Set.ext fun i ↦
        ⟨fun hi ↦ ⟨hi.1, Finset.le_max' _ i (hSfin.mem_toFinset.mpr hi)⟩,
          fun hi ↦ ⟨hi.1, (hM.weightQuot_mono hi.1 hi.2).trans hmS.2⟩⟩
      have hcard : quotCount M T = m := by
        rw [quotCount_def, show {k : ℕ | 1 ≤ k ∧ weightQuot M k ≤ T} = S from rfl, hSIcc,
          ← Finset.coe_Icc, Nat.card_coe_set_eq, Set.ncard_coe_finset, Nat.card_Icc]; omega
      rw [hcard, hSIcc]
    · rw [Set.not_nonempty_iff_eq_empty] at hne
      rw [hne, show quotCount M T = 0 by
        rw [quotCount_def, show {k : ℕ | 1 ≤ k ∧ weightQuot M k ≤ T} = S from rfl, hne]; simp]
      ext i; simp
  have hmem : k ∈ S ↔ k ∈ Set.Icc 1 (quotCount M T) := by rw [hS_eq]
  simpa [S, hk] using hmem.symm

/-- Quotient counting identity (`stair:omega-count`):
`ω_M(T) = ∑_{1 ≤ k ≤ N_M(T)} log (T / μ_k)` for a proper weight sequence `M` and `T > 0`. -/
theorem IsWeightSeq.assocWeight_eq_sum_quotCount (hM : IsWeightSeq M) (hp : IsProperWeight M)
    {T : ℝ} (hT : 0 < T) :
    assocWeight M T = ∑ k ∈ Finset.Icc 1 (quotCount M T), Real.log (T / weightQuot M k) := by
  have hlog_eq : ∀ n : ℕ,
      Real.log (T ^ n / M n) = ∑ i ∈ Finset.Icc 1 n, Real.log (T / weightQuot M i) := fun n ↦ by
    have hprod : T ^ n / M n = ∏ i ∈ Finset.Icc 1 n, (T / weightQuot M i) := by
      rw [Finset.prod_div_distrib, Finset.prod_const, Nat.card_Icc, hM.prod_weightQuot n]; simp
    rw [hprod, Real.log_prod fun i _ ↦ (div_pos hT (hM.weightQuot_pos i)).ne']
  let N := quotCount M T
  refine le_antisymm (ciSup_le fun n ↦ ?_) (by rw [← hlog_eq N]; exact hM.le_assocWeight hp hT N)
  rw [hlog_eq n]
  by_cases hnN : n ≤ N
  · refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right hnN) fun i hi _ ↦ ?_
    simp only [Finset.mem_Icc] at hi
    exact Real.log_nonneg ((one_le_div (hM.weightQuot_pos i)).mpr
      ((hM.le_quotCount_iff hp T hi.1).mp hi.2))
  · rw [show Finset.Icc 1 n = Finset.Icc 1 N ∪ Finset.Icc (N + 1) n by ext i; simp; omega,
      Finset.sum_union (Finset.disjoint_left.mpr fun i h1 h2 ↦ by simp at h1 h2; omega)]
    have htail : ∑ i ∈ Finset.Icc (N + 1) n, Real.log (T / weightQuot M i) ≤ 0 :=
      Finset.sum_nonpos fun i hi ↦ by
        simp only [Finset.mem_Icc] at hi
        have hlt : T < weightQuot M i := by
          by_contra hle; push Not at hle
          have := (hM.le_quotCount_iff hp T (by omega)).mpr hle; omega
        exact Real.log_nonpos (div_nonneg hT.le (hM.weightQuot_pos i).le)
          ((div_le_one (hM.weightQuot_pos i)).mpr hlt.le)
    linarith

end AssociatedFunctions

/-! ### Scale-growth condition `(G_β)` and absorption estimates -/

/-- Scale-growth condition `(G_β)`: there exist `R > 1` and `c > 0` such that
`Λ_M(T) - Λ_M(T / R) ≥ c * T ^ β` for all sufficiently large `T`. -/
def HasScaleGrowth (M : ℕ → ℝ) (β : ℝ) : Prop :=
  ∃ R > (1 : ℝ), ∃ c > (0 : ℝ),
    ∀ᶠ T in atTop, logAssocWeight M T - logAssocWeight M (T / R) ≥ c * T ^ β

theorem hasScaleGrowth_def (M : ℕ → ℝ) (β : ℝ) :
    HasScaleGrowth M β = (∃ R > (1 : ℝ), ∃ c > (0 : ℝ),
      ∀ᶠ T in atTop, logAssocWeight M T - logAssocWeight M (T / R) ≥ c * T ^ β) := rfl

@[simp, grind =]
theorem hasScaleGrowth_iff (M : ℕ → ℝ) (β : ℝ) :
    HasScaleGrowth M β ↔ ∃ R > (1 : ℝ), ∃ c > (0 : ℝ),
      ∀ᶠ T in atTop, logAssocWeight M T - logAssocWeight M (T / R) ≥ c * T ^ β := Iff.rfl

/-- Monotonicity of `(G_β)` in the exponent `β`. -/
theorem HasScaleGrowth.mono {M : ℕ → ℝ} {β β' : ℝ} (h : HasScaleGrowth M β) (hβ' : β' ≤ β) :
    HasScaleGrowth M β' := by
  rcases h with ⟨R, hR, c, hc, hev⟩
  refine ⟨R, hR, c, hc, ?_⟩
  filter_upwards [hev, eventually_ge_atTop (1 : ℝ)] with T hT hT1
  linarith [mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hT1 hβ') hc.le]

section ScaleGrowth

variable {M : ℕ → ℝ}

private lemma exp_neg_mul_ge_iff_log_sub_ge {x a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    b ≤ Real.exp (-x) * a ↔ x ≤ Real.log a - Real.log b := by
  rw [← Real.log_div ha.ne' hb.ne', Real.le_log_iff_exp_le (div_pos ha hb), le_div_iff₀ hb,
    Real.exp_neg, ← div_eq_inv_mul, le_div_iff₀ (Real.exp_pos x), mul_comm]

/-- Equivalence between `(G_β)` and the `h_M`-inequality
`h_M(t) ^ exp (-c * t ^ (-β)) ≤ h_M(R * t)` for small `t > 0`. -/
theorem IsWeightSeq.hasScaleGrowth_iff_assocInf (hM : IsWeightSeq M) (hp : IsProperWeight M)
    (β : ℝ) :
    HasScaleGrowth M β ↔
      ∃ R > (1 : ℝ), ∃ c > (0 : ℝ),
        ∀ᶠ t in 𝓝[>] (0 : ℝ), (assocInf M t) ^ (Real.exp (-c * t ^ (-β))) ≤ assocInf M (R * t) := by
  have hstep : ∀ {R c T : ℝ}, 1 < R → 0 < T → 0 < assocWeight M T → 0 < assocWeight M (T / R) →
      (logAssocWeight M T - logAssocWeight M (T / R) ≥ c * T ^ β ↔
        (assocInf M T⁻¹) ^ (Real.exp (-c * (T⁻¹) ^ (-β))) ≤ assocInf M (R * T⁻¹)) :=
    fun {R c T} hR hT hwT hwTR ↦ by
      have hR0 : 0 < R := by linarith
      have hTR : 0 < T / R := div_pos hT hR0
      rw [show R * T⁻¹ = (T / R)⁻¹ by field_simp [hT.ne', hR0.ne'],
        show (T⁻¹) ^ (-β) = T ^ β by rw [Real.inv_rpow hT.le, Real.rpow_neg hT.le, inv_inv]]
      have hpos1 := hM.assocInf_pos hp (inv_pos.mpr hT)
      rw [← Real.log_le_log_iff (Real.rpow_pos_of_pos hpos1 _)
          (hM.assocInf_pos hp (inv_pos.mpr hTR)),
        Real.log_rpow hpos1,
        show Real.log (assocInf M T⁻¹) = -assocWeight M T by
          rw [hM.assocWeight_eq_neg_log_assocInf hp hT, neg_neg],
        show Real.log (assocInf M (T / R)⁻¹) = -assocWeight M (T / R) by
          rw [hM.assocWeight_eq_neg_log_assocInf hp hTR, neg_neg],
        mul_neg, neg_le_neg_iff, neg_mul, exp_neg_mul_ge_iff_log_sub_ge hwT hwTR,
        logAssocWeight_apply, logAssocWeight_apply]
  have hw_ev : ∀ {R : ℝ}, 0 < R →
      ∀ᶠ T in atTop, 0 < assocWeight M T ∧ 0 < assocWeight M (T / R) := fun {R} hR0 ↦
    ((hM.tendsto_assocWeight_atTop hp).eventually (eventually_gt_atTop 0)).and
      (((hM.tendsto_assocWeight_atTop hp).comp (tendsto_id.atTop_div_const hR0)).eventually
        (eventually_gt_atTop 0))
  constructor
  · rintro ⟨R, hR, c, hc, hev⟩
    have hcomb : ∀ᶠ T in atTop,
        (assocInf M T⁻¹) ^ (Real.exp (-c * (T⁻¹) ^ (-β))) ≤ assocInf M (R * T⁻¹) := by
      filter_upwards [hev, eventually_gt_atTop (0 : ℝ),
        hw_ev (by linarith : 0 < R)] with T hT hT0 hw
      exact (hstep hR hT0 hw.1 hw.2).mp hT
    refine ⟨R, hR, c, hc, ?_⟩
    filter_upwards [tendsto_inv_nhdsGT_zero.eventually hcomb] with t ht; simpa using ht
  · rintro ⟨R, hR, c, hc, hev⟩
    refine ⟨R, hR, c, hc, ?_⟩
    filter_upwards [tendsto_inv_atTop_nhdsGT_zero.eventually hev, eventually_gt_atTop (0 : ℝ),
      hw_ev (by linarith : 0 < R)] with T hT hT0 hw
    exact (hstep hR hT0 hw.1 hw.2).mpr hT

private lemma logAssocWeight_sub_pow_ge {R c T₀ : ℝ} (hR : 1 < R) (hT₀ : 0 < T₀)
    (hstep : ∀ T ≥ T₀, logAssocWeight M T - logAssocWeight M (T / R) ≥ c) :
    ∀ m : ℕ, ∀ T ≥ T₀ * R ^ m,
      logAssocWeight M T - logAssocWeight M (T / R ^ m) ≥ (m : ℝ) * c := by
  intro m; induction m with
  | zero => intro T _; simp
  | succ m ih =>
    intro T hT
    have hTR : T / R ≥ T₀ * R ^ m := by
      rw [ge_iff_le, le_div_iff₀ (by linarith : 0 < R)]; simpa [pow_succ, mul_assoc] using hT
    have h1 := hstep T ((le_mul_of_one_le_right hT₀.le (one_le_pow₀ hR.le)).trans hT)
    have h2 := ih (T / R) hTR; rw [div_div, ← pow_succ'] at h2; push_cast; linarith

private lemma assocInf_le_sq_of_moderateGrowth (hM : IsWeightSeq M) (hp : IsProperWeight M)
    {H : ℝ} (hH1 : 1 ≤ H) (hH : ∀ j k : ℕ, M (j + k) ≤ H ^ (j + k) * M j * M k)
    {t : ℝ} (ht : 0 < t) : assocInf M t ≤ (assocInf M (H * t)) ^ 2 := by
  have hH0 : 0 < H := by linarith
  rcases hM.exists_assocInf_eq hp (mul_pos hH0 ht) with ⟨N, hN⟩
  rw [hN, sq]
  calc
    assocInf M t ≤ t ^ (N + N) * M (N + N) := hM.assocInf_le ht.le (N + N)
    _ ≤ t ^ (N + N) * (H ^ (N + N) * M N * M N) :=
      mul_le_mul_of_nonneg_left (hH N N) (pow_nonneg ht.le _)
    _ = ((H * t) ^ N * M N) * ((H * t) ^ N * M N) := by rw [pow_add, pow_add, mul_pow]; ring

/-- Condition `(G_0)` is equivalent to moderate growth for a proper weight sequence `M`. -/
theorem IsWeightSeq.hasScaleGrowth_zero_iff_hasModerateGrowth (hM : IsWeightSeq M)
    (hp : IsProperWeight M) : HasScaleGrowth M 0 ↔ HasModerateGrowth M := by
  constructor
  · rintro ⟨R, hR, c, hc, hev⟩
    rcases eventually_atTop.mp hev with ⟨T₀', hT₀'⟩
    let T₀ : ℝ := max T₀' 1
    have hT₀_pos : 0 < T₀ := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    rcases exists_nat_gt (Real.log 2 / c) with ⟨m₀, hm₀⟩
    let m : ℕ := max m₀ 1
    have hmc : Real.log 2 ≤ (m : ℝ) * c := by
      have : (m₀ : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr (le_max_left _ _)
      nlinarith [(div_lt_iff₀ hc).mp hm₀]
    let R₁ : ℝ := R ^ m
    have hR₁_gt : 1 < R₁ := one_lt_pow₀ hR (by omega)
    have hR₁_pos : 0 < R₁ := by linarith
    rcases eventually_atTop.mp
      ((hM.tendsto_assocWeight_atTop hp).eventually (eventually_gt_atTop (0 : ℝ))) with ⟨Tp, hTp⟩
    let T₁ : ℝ := max (T₀ * R₁) (Tp * R₁)
    have hT₁_pos : 0 < T₁ := lt_of_lt_of_le (mul_pos hT₀_pos hR₁_pos) (le_max_left _ _)
    let C₀ : ℝ := 2 * assocWeight M (T₁ / R₁)
    have hC₀_nn : 0 ≤ C₀ :=
      mul_nonneg (by norm_num) (hM.assocWeight_nonneg hp (div_pos hT₁_pos hR₁_pos))
    have hdouble : ∀ T > 0, assocWeight M T ≥ 2 * assocWeight M (T / R₁) - C₀ := fun T hT ↦ by
      by_cases hTT₁ : T₁ ≤ T
      · have hwTR := hTp (T / R₁) ((le_div_iff₀ hR₁_pos).mpr ((le_max_right _ _).trans hTT₁))
        have hwT := lt_of_lt_of_le hwTR
          (hM.monotoneOn_assocWeight hp (div_pos hT hR₁_pos) hT (div_le_self hT.le hR₁_gt.le))
        have hdiff := (logAssocWeight_sub_pow_ge hR hT₀_pos
          (fun U hU ↦ by simpa using hT₀' U ((le_max_left _ _).trans hU)) m T
          ((le_max_left _ _).trans hTT₁)).trans' hmc
        rw [logAssocWeight_apply, logAssocWeight_apply] at hdiff
        have h2 := (exp_neg_mul_ge_iff_log_sub_ge hwT hwTR).mpr hdiff
        rw [Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 2)] at h2; linarith
      · push Not at hTT₁
        have hle := hM.monotoneOn_assocWeight hp (div_pos hT hR₁_pos) (div_pos hT₁_pos hR₁_pos)
          (div_le_div_of_nonneg_right hTT₁.le hR₁_pos.le)
        dsimp only [C₀]; linarith [hM.assocWeight_nonneg hp hT]
    refine ⟨Real.exp C₀ * R₁, by nlinarith [Real.one_le_exp hC₀_nn], fun j k ↦ ?_⟩
    rcases Nat.eq_zero_or_pos (j + k) with hjk | hjk
    · obtain ⟨rfl, rfl⟩ : j = 0 ∧ k = 0 := ⟨by omega, by omega⟩; simp [hM.zero_eq]
    · have hM_bound : M (j + k) ≤ Real.exp C₀ * R₁ ^ (j + k) * M j * M k := by
        rw [hM.weight_duality hp (j + k)]
        refine csSup_le ⟨1 ^ (j + k) * Real.exp (-assocWeight M 1), 1, zero_lt_one, rfl⟩ ?_
        rintro _ ⟨T, hT, rfl⟩
        have hTR : 0 < T / R₁ := div_pos hT hR₁_pos
        calc
          T ^ (j + k) * Real.exp (-assocWeight M T)
              ≤ T ^ (j + k) * (Real.exp C₀ * Real.exp (-assocWeight M (T / R₁)) *
                  Real.exp (-assocWeight M (T / R₁))) :=
                mul_le_mul_of_nonneg_left (by
                  rw [← Real.exp_add, ← Real.exp_add]
                  exact Real.exp_le_exp.mpr (by linarith [hdouble T hT])) (pow_nonneg hT.le _)
          _ = (Real.exp C₀ * R₁ ^ (j + k)) * (((T / R₁) ^ j * Real.exp (-assocWeight M (T / R₁))) *
                ((T / R₁) ^ k * Real.exp (-assocWeight M (T / R₁)))) := by
                rw [pow_add, pow_add, div_pow, div_pow]; field_simp [hR₁_pos.ne']
          _ ≤ (Real.exp C₀ * R₁ ^ (j + k)) * (M j * M k) :=
                mul_le_mul_of_nonneg_left (mul_le_mul (hM.pow_mul_exp_neg_assocWeight_le hp hTR j)
                  (hM.pow_mul_exp_neg_assocWeight_le hp hTR k) (by positivity) (hM.pos j).le)
                  (by positivity)
          _ = Real.exp C₀ * R₁ ^ (j + k) * M j * M k := by ring
      have hexp_pow : Real.exp C₀ ≤ (Real.exp C₀) ^ (j + k) := by
        simpa using pow_le_pow_right₀ (Real.one_le_exp hC₀_nn) hjk
      have hnn : 0 ≤ R₁ ^ (j + k) * M j * M k :=
        mul_nonneg (mul_nonneg (pow_nonneg hR₁_pos.le _) (hM.pos j).le) (hM.pos k).le
      rw [mul_pow]; linarith [mul_le_mul_of_nonneg_right hexp_pow hnn]
  · rintro ⟨H, hH1, hH⟩
    rw [hM.hasScaleGrowth_iff_assocInf hp 0]
    let R : ℝ := max H 2
    refine ⟨R, lt_of_lt_of_le (by norm_num : (1 : ℝ) < 2) (le_max_right H 2),
      Real.log 2, Real.log_pos (by norm_num), ?_⟩
    filter_upwards [self_mem_nhdsWithin] with t ht
    have hsq : assocInf M t ≤ (assocInf M (R * t)) ^ 2 :=
      (assocInf_le_sq_of_moderateGrowth hM hp hH1 hH ht).trans
        (pow_le_pow_left₀ (hM.assocInf_nonneg (mul_nonneg (by linarith) ht.le))
          (hM.assocInf_mono (mul_nonneg (by linarith) ht.le)
            (mul_le_mul_of_nonneg_right (le_max_left H 2) ht.le)) 2)
    rw [show Real.exp (-Real.log 2 * t ^ (-(0 : ℝ))) = (2 : ℝ)⁻¹ by
      simp [Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 2)]]
    exact (Real.rpow_le_rpow (hM.assocInf_nonneg ht.le) hsq (by positivity)).trans_eq (by
      rw [← Real.rpow_natCast,
        ← Real.rpow_mul (hM.assocInf_nonneg (mul_nonneg (by positivity) ht.le))]; norm_num)

private lemma hasScaleGrowth_of_logAssocWeight_sandwich {M₁ M₂ : ℕ → ℝ} {C β : ℝ} (hC1 : 1 ≤ C)
    (hsand : ∀ᶠ T in atTop,
      logAssocWeight M₁ (T / C) ≤ logAssocWeight M₂ T ∧
        logAssocWeight M₂ T ≤ logAssocWeight M₁ (C * T))
    (h : HasScaleGrowth M₁ β) : HasScaleGrowth M₂ β := by
  have hC0 : 0 < C := lt_of_lt_of_le zero_lt_one hC1
  rcases h with ⟨R, hR, c, hc, hev⟩
  have hR0 : 0 < R := by linarith
  refine ⟨C ^ 2 * R, by nlinarith [one_le_pow₀ hC1 (n := 2)],
    c * C ^ (-β), mul_pos hc (Real.rpow_pos_of_pos hC0 _), ?_⟩
  have hev2 := ((tendsto_id.atTop_div_const (by positivity : 0 < C ^ 2 * R)).eventually hsand).mono
    fun _ h ↦ h.2
  filter_upwards [hsand, (tendsto_id.atTop_div_const hC0).eventually hev, hev2,
    eventually_gt_atTop (0 : ℝ)] with T hΛ h1 h2 hT
  dsimp only [id] at h1 h2
  rw [show C * (T / (C ^ 2 * R)) = (T / C) / R by field_simp [hC0.ne', hR0.ne']] at h2
  rw [show (T / C) ^ β = C ^ (-β) * T ^ β by
    rw [div_eq_mul_inv, Real.mul_rpow hT.le (inv_pos.mpr hC0).le,
      Real.inv_rpow hC0.le, ← Real.rpow_neg hC0.le, mul_comm]] at h1
  linarith [hΛ.1]

/-- Invariance of `(G_β)` under exponential equivalence of weight sequences. -/
theorem IsWeightSeq.hasScaleGrowth_congr_expEquiv (hM : IsWeightSeq M) (hp : IsProperWeight M)
    {N : ℕ → ℝ} (hMN : ExpEquiv M N) (β : ℝ) : HasScaleGrowth M β ↔ HasScaleGrowth N β := by
  rcases hMN with ⟨C, hC1, hC⟩
  have hC0 : 0 < C := lt_of_lt_of_le zero_lt_one hC1
  have hNpos : ∀ k : ℕ, 0 < N k := fun k ↦
    lt_of_lt_of_le (mul_pos (pow_pos (inv_pos.mpr hC0) k) (hM.pos k)) (hC k).1
  have hω_cmp : ∀ T > 0,
      assocWeight M (T / C) ≤ assocWeight N T ∧ assocWeight N T ≤ assocWeight M (C * T) :=
    fun T hT ↦ by
      have hCT : 0 < C * T := mul_pos hC0 hT
      have hTC : 0 < T / C := div_pos hT hC0
      have hupper : ∀ k : ℕ, Real.log (T ^ k / N k) ≤ assocWeight M (C * T) := fun k ↦
        (Real.log_le_log (div_pos (pow_pos hT k) (hNpos k)) (by
          rw [div_le_div_iff₀ (hNpos k) (hM.pos k)]
          have hmul := mul_le_mul_of_nonneg_left (hC k).1 (pow_nonneg hCT.le k)
          have : (C * T) ^ k * (C⁻¹ ^ k * M k) = T ^ k * M k := by
            rw [mul_pow, ← mul_assoc, show C ^ k * T ^ k * C⁻¹ ^ k = (C * C⁻¹) ^ k * T ^ k by
              rw [mul_pow]; ring, mul_inv_cancel₀ hC0.ne', one_pow, one_mul]
          linarith)).trans (hM.le_assocWeight hp hCT k)
      have hBddN : BddAbove (Set.range fun k : ℕ ↦ Real.log (T ^ k / N k)) :=
        ⟨assocWeight M (C * T), by rintro _ ⟨k, rfl⟩; exact hupper k⟩
      refine ⟨ciSup_le fun k ↦ (Real.log_le_log (div_pos (pow_pos hTC k) (hM.pos k)) (by
        rw [div_le_div_iff₀ (hM.pos k) (hNpos k)]
        have hmul := mul_le_mul_of_nonneg_left (hC k).2 (pow_nonneg hTC.le k)
        have : (T / C) ^ k * (C ^ k * M k) = T ^ k * M k := by rw [div_pow]; field_simp [hC0.ne']
        linarith)).trans (le_ciSup hBddN k), ciSup_le hupper⟩
  have hΛ_ev : ∀ᶠ T in atTop,
      logAssocWeight M (T / C) ≤ logAssocWeight N T ∧
        logAssocWeight N T ≤ logAssocWeight M (C * T) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ), ((hM.tendsto_assocWeight_atTop hp).comp
      (tendsto_id.atTop_div_const hC0)).eventually (eventually_gt_atTop (0 : ℝ))] with T hT hwTC
    exact ⟨Real.log_le_log hwTC (hω_cmp T hT).1,
      Real.log_le_log (lt_of_lt_of_le hwTC (hω_cmp T hT).1) (hω_cmp T hT).2⟩
  have hΛ_symm : ∀ᶠ T in atTop,
      logAssocWeight N (T / C) ≤ logAssocWeight M T ∧
        logAssocWeight M T ≤ logAssocWeight N (C * T) := by
    filter_upwards [(tendsto_id.atTop_div_const hC0).eventually hΛ_ev,
      (tendsto_id.const_mul_atTop hC0).eventually hΛ_ev] with T h1 h2
    exact ⟨by simpa [mul_div_cancel₀ T hC0.ne'] using h1.2,
      by simpa [mul_div_cancel_left₀ T hC0.ne'] using h2.1⟩
  exact ⟨hasScaleGrowth_of_logAssocWeight_sandwich hC1 hΛ_ev,
    hasScaleGrowth_of_logAssocWeight_sandwich hC1 hΛ_symm⟩

private lemma assocInf_rpow_inv_two_pow_le (hM : IsWeightSeq M) (hp : IsProperWeight M)
    {H : ℝ} (hH1 : 1 ≤ H) (hH : ∀ j k : ℕ, M (j + k) ≤ H ^ (j + k) * M j * M k) :
    ∀ ℓ : ℕ, ∀ s > 0, (assocInf M s) ^ ((2⁻¹ : ℝ) ^ ℓ) ≤ assocInf M (H ^ ℓ * s) := by
  intro ℓ; induction ℓ with
  | zero => intro s _; simp
  | succ ℓ ih =>
    intro s hs
    have hH0 : 0 < H := by linarith
    have hhalf : (assocInf M s) ^ (2⁻¹ : ℝ) ≤ assocInf M (H * s) :=
      (Real.rpow_le_rpow (hM.assocInf_nonneg hs.le)
        (assocInf_le_sq_of_moderateGrowth hM hp hH1 hH hs) (by positivity)).trans_eq (by
        rw [← Real.rpow_natCast,
          ← Real.rpow_mul (hM.assocInf_nonneg (mul_nonneg hH0.le hs.le))]; norm_num)
    have hstep := ih (H * s) (mul_pos hH0 hs)
    rw [show H ^ ℓ * (H * s) = H ^ (ℓ + 1) * s by rw [pow_succ']; ring] at hstep
    exact (by rw [← Real.rpow_mul (hM.assocInf_nonneg hs.le), pow_succ'] :
      (assocInf M s) ^ ((2⁻¹ : ℝ) ^ (ℓ + 1)) = ((assocInf M s) ^ (2⁻¹ : ℝ)) ^ ((2⁻¹ : ℝ) ^ ℓ)
      ).trans_le ((Real.rpow_le_rpow (Real.rpow_nonneg (hM.assocInf_nonneg hs.le) _) hhalf
        (by positivity)).trans hstep)

/-- Absorbing fixed polynomial and power losses (`lem:weight-loss`): under moderate growth,
for every `a : ℝ`, `θ > 0`, and `B > 0`, there exist `C > 0` and `B' > 0` such that
`t ^ (-a) * h_M(B * t) ^ θ ≤ C * h_M(B' * t)` for all sufficiently small `t > 0`. -/
theorem IsWeightSeq.exists_mul_assocInf_rpow_le (hM : IsWeightSeq M) (hp : IsProperWeight M)
    (hmg : HasModerateGrowth M) (a : ℝ) {θ B : ℝ} (hθ : 0 < θ) (hB : 0 < B) :
    ∃ C > (0 : ℝ), ∃ B' > (0 : ℝ),
      ∀ᶠ t in 𝓝[>] (0 : ℝ), t ^ (-a) * (assocInf M (B * t)) ^ θ ≤ C * assocInf M (B' * t) := by
  rcases hmg with ⟨H, hH1, hH⟩
  have hH0 : 0 < H := by linarith
  rcases eventually_atTop.mp ((tendsto_pow_atTop_nhds_zero_of_lt_one (r := (2⁻¹ : ℝ))
    (by norm_num) (by norm_num)).eventually (gt_mem_nhds hθ)) with ⟨ℓ, hℓ⟩
  let k : ℕ := Nat.ceil a
  refine ⟨(H ^ ℓ * B) ^ k * H ^ k * M k, by have := hM.pos k; positivity,
    H ^ (ℓ + 1) * B, by positivity, ?_⟩
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
  have hBt : 0 < B * t := mul_pos hB ht.1
  let s : ℝ := H ^ ℓ * B * t
  have hs0 : 0 < s := mul_pos (mul_pos (pow_pos hH0 ℓ) hB) ht.1
  have hθ_abs : (assocInf M (B * t)) ^ θ ≤ assocInf M s :=
    (Real.rpow_le_rpow_of_exponent_ge (hM.assocInf_pos hp hBt)
      (hM.assocInf_le_one hBt.le) (le_of_lt (hℓ ℓ le_rfl))).trans
      (by simpa [s, mul_assoc] using assocInf_rpow_inv_two_pow_le hM hp hH1 hH ℓ (B * t) hBt)
  have hpoly : assocInf M s ≤ H ^ k * M k * s ^ k * assocInf M (H * s) := by
    rcases hM.exists_assocInf_eq hp (mul_pos hH0 hs0) with ⟨n, hn⟩; rw [hn]
    exact (hM.assocInf_le hs0.le (n + k)).trans
      ((mul_le_mul_of_nonneg_left (hH n k) (pow_nonneg hs0.le _)).trans_eq
        (by rw [pow_add, pow_add, mul_pow]; ring))
  have hpoly_div : t ^ (-(k : ℝ)) * assocInf M s ≤
      (H ^ ℓ * B) ^ k * H ^ k * M k * assocInf M (H ^ (ℓ + 1) * B * t) := by
    rw [Real.rpow_neg ht.1.le, Real.rpow_natCast]
    rw [show H * s = H ^ (ℓ + 1) * B * t by dsimp only [s]; rw [pow_succ']; ring,
      show s ^ k = (H ^ ℓ * B) ^ k * t ^ k by dsimp only [s]; rw [mul_pow]] at hpoly
    exact (mul_le_mul_of_nonneg_left hpoly (inv_pos.mpr (pow_pos ht.1 k)).le).trans_eq
      (by field_simp [(pow_pos ht.1 k).ne'])
  exact (mul_le_mul (Real.rpow_le_rpow_of_exponent_ge ht.1 ht.2.le (by linarith [Nat.le_ceil a]))
    hθ_abs (Real.rpow_nonneg (hM.assocInf_nonneg hBt.le) _) (Real.rpow_nonneg ht.1.le _)).trans
    hpoly_div

/-- Absorbing continuation loss (`pos:absorption`): under `(G_γ)` with `0 ≤ γ < 1`, for every
`a > 0` and `D₁ > 0`, there exist `L ≥ 1` and `b > 0` such that
`exp (-D₁ * (1 + L⁻¹ * σ ^ (-γ))) * ω_M(a / (L * σ)) ≥ ω_M(b / σ)` for all small `σ > 0`. -/
theorem IsWeightSeq.exists_exp_mul_assocWeight_ge (hM : IsWeightSeq M) (hp : IsProperWeight M)
    {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (hg : HasScaleGrowth M γ)
    {a D₁ : ℝ} (ha : 0 < a) (hD₁ : 0 < D₁) :
    ∃ L ≥ (1 : ℝ), ∃ b > (0 : ℝ),
      ∀ᶠ σ in 𝓝[>] (0 : ℝ),
        Real.exp (-D₁ * (1 + L⁻¹ * σ ^ (-γ))) * assocWeight M (a / (L * σ)) ≥
          assocWeight M (b / σ) := by
  rcases hg with ⟨R, hR, c, hc, hev⟩
  have hR0 : 0 < R := by linarith
  rcases eventually_atTop.mp hev with ⟨T₀', hT₀'⟩
  rcases eventually_atTop.mp
    ((hM.tendsto_assocWeight_atTop hp).eventually (eventually_gt_atTop (0 : ℝ))) with ⟨Tp, hTp⟩
  let T₀ : ℝ := max (max T₀' 1) (Tp * R)
  have hT₀_pos : 0 < T₀ := lt_of_lt_of_le zero_lt_one ((le_max_right _ _).trans (le_max_left _ _))
  have hT₀_ge : ∀ T ≥ T₀, logAssocWeight M T - logAssocWeight M (T / R) ≥ c * T ^ γ := fun T hT ↦
    hT₀' T (((le_max_left _ _).trans (le_max_left _ _)).trans hT)
  have hω_pos : ∀ T ≥ T₀ / R, 0 < assocWeight M T := fun T hT ↦
    hTp T (((le_div_iff₀ hR0).mpr (le_max_right _ _)).trans hT)
  rcases eq_or_lt_of_le hγ0 with rfl | hγpos
  · rcases exists_nat_gt (2 * D₁ / c) with ⟨m₀, hm₀⟩
    let m : ℕ := max m₀ 1
    have hmc : 2 * D₁ ≤ (m : ℝ) * c := by
      have : (m₀ : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr (le_max_left _ _)
      nlinarith [(div_lt_iff₀ hc).mp hm₀]
    refine ⟨1, le_rfl, a / R ^ m, div_pos ha (pow_pos hR0 m), ?_⟩
    filter_upwards [Ioo_mem_nhdsGT (div_pos ha (mul_pos hT₀_pos (pow_pos hR0 m)))] with σ hσ
    have harg_ge : a / σ ≥ T₀ * R ^ m := by
      rw [ge_iff_le, le_div_iff₀ hσ.1]
      linarith [(lt_div_iff₀ (mul_pos hT₀_pos (pow_pos hR0 m))).mp hσ.2]
    have hdiff := logAssocWeight_sub_pow_ge hR hT₀_pos
      (fun T hT ↦ by simpa using hT₀_ge T hT) m (a / σ) harg_ge
    have harg_b : a / σ / R ^ m = a / R ^ m / σ := by ring
    rw [harg_b, logAssocWeight_apply, logAssocWeight_apply] at hdiff
    have hw_b := hω_pos (a / R ^ m / σ) ((div_le_self hT₀_pos.le hR.le).trans
      (by rw [← harg_b, le_div_iff₀ (pow_pos hR0 m)]; exact harg_ge))
    have hw_a := hω_pos (a / σ) ((div_le_self hT₀_pos.le hR.le).trans
      ((le_mul_of_one_le_right hT₀_pos.le (one_le_pow₀ hR.le)).trans harg_ge))
    rw [ge_iff_le, show -D₁ * (1 + (1 : ℝ)⁻¹ * σ ^ (-(0 : ℝ))) = -(2 * D₁) by simp; ring, one_mul]
    exact (exp_neg_mul_ge_iff_log_sub_ge (x := 2 * D₁) hw_a hw_b).mpr (by linarith)
  · have h1γ : 0 < 1 - γ := sub_pos.mpr hγ1
    have hca : 0 < c * a ^ γ := mul_pos hc (Real.rpow_pos_of_pos ha γ)
    let L : ℝ := max 1 ((2 * D₁ / (c * a ^ γ) + 1) ^ (1 - γ)⁻¹)
    have hL1 : 1 ≤ L := le_max_left _ _
    have hL0 : 0 < L := lt_of_lt_of_le zero_lt_one hL1
    have hL_big : 2 * D₁ < c * a ^ γ * L ^ (1 - γ) := by
      have hb : 0 < 2 * D₁ / (c * a ^ γ) + 1 := by positivity
      have hr := Real.rpow_le_rpow (Real.rpow_nonneg hb.le _) (le_max_right _ _ : _ ≤ L) h1γ.le
      rw [← Real.rpow_mul hb.le, inv_mul_cancel₀ h1γ.ne', Real.rpow_one] at hr
      linarith [(div_lt_iff₀ hca).mp (show 2 * D₁ / (c * a ^ γ) < L ^ (1 - γ) by linarith)]
    refine ⟨L, hL1, a / (R * L), div_pos ha (mul_pos hR0 hL0), ?_⟩
    filter_upwards [Ioo_mem_nhdsGT (div_pos ha (mul_pos hL0 hT₀_pos)),
      Ioo_mem_nhdsGT (Real.rpow_pos_of_pos hL0 (-γ⁻¹))] with σ hσ1 hσ2
    have harg_ge : a / (L * σ) ≥ T₀ := by
      rw [ge_iff_le, le_div_iff₀ (mul_pos hL0 hσ1.1)]
      linarith [(lt_div_iff₀ (mul_pos hL0 hT₀_pos)).mp hσ1.2]
    have hL_inv_σ : 1 ≤ L⁻¹ * σ ^ (-γ) := by
      have hpow := Real.rpow_le_rpow_of_nonpos hσ1.1 hσ2.2.le (neg_nonpos.mpr hγpos.le)
      rw [← Real.rpow_mul hL0.le, neg_mul_neg, inv_mul_cancel₀ hγpos.ne', Real.rpow_one] at hpow
      simpa [inv_mul_cancel₀ hL0.ne'] using mul_le_mul_of_nonneg_left hpow (inv_pos.mpr hL0).le
    have hG := hT₀_ge (a / (L * σ)) harg_ge
    have hdiv_arg : a / (L * σ) / R = a / (R * L) / σ := by
      field_simp [hR0.ne', hL0.ne', hσ1.1.ne']
    rw [hdiv_arg, logAssocWeight_apply, logAssocWeight_apply,
      show (a / (L * σ)) ^ γ = a ^ γ * L ^ (-γ) * σ ^ (-γ) by
        rw [Real.div_rpow ha.le (mul_pos hL0 hσ1.1).le, Real.mul_rpow hL0.le hσ1.1.le,
          Real.rpow_neg hL0.le, Real.rpow_neg hσ1.1.le]; ring] at hG
    have hcoeff_ge : 2 * D₁ * L⁻¹ ≤ c * a ^ γ * L ^ (-γ) := by
      rw [show L ^ (-γ) = L⁻¹ * L ^ (1 - γ) by
        rw [← Real.rpow_neg_one L, ← Real.rpow_add hL0]; congr 1; ring]
      linarith [mul_le_mul_of_nonneg_right hL_big.le (inv_pos.mpr hL0).le]
    have hlower : D₁ * (1 + L⁻¹ * σ ^ (-γ)) ≤ c * (a ^ γ * L ^ (-γ) * σ ^ (-γ)) := by
      have := mul_le_mul_of_nonneg_right hcoeff_ge (Real.rpow_pos_of_pos hσ1.1 (-γ)).le; nlinarith
    have hw_a := hω_pos (a / (L * σ)) ((div_le_self hT₀_pos.le hR.le).trans harg_ge)
    have hw_b := hω_pos (a / (R * L) / σ) (by
      rw [← hdiv_arg]; exact div_le_div_of_nonneg_right harg_ge hR0.le)
    simpa [neg_mul] using
      (exp_neg_mul_ge_iff_log_sub_ge (x := D₁ * (1 + L⁻¹ * σ ^ (-γ))) hw_a hw_b).mpr (by linarith)

end ScaleGrowth

end

end Ultradifferentiable
