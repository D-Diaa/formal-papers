module

public import PaperLib.Combinatorics.Additive.TensorRank.Basic
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.FieldTheory.Finite.Basic

/-!
# Low-Degree Monomial Counts, Exponent Reduction, and Degree-Splitting Slice Rank

This module develops low-degree polynomial-method bounds and generating-function estimates for
order-`r` tensor slice rank over finite fields and multiplicative tori under standard Lean axioms:

1. **Low-degree multi-index counts and Chernoff base (`Tensor.lowDegreeCount`, `Tensor.kappa`)**:
   Chernoff upper bound `(lowDegreeCount Q n D : ℝ) ≤ (kappa Q α) ^ n` whenever `(D : ℝ) ≤ α * n`,
   strict decay `kappa Q α < Q` for `0 ≤ α < (Q - 1) / 2`, and tangent-line lower brackets
   (`Tensor.le_kappa_of_deriv_brackets`).
2. **Exponent reduction (`MvPolynomial.reduceModField`, `MvPolynomial.reduceModTorus`)**: reduces
   exponents modulo `q - 1` while preserving evaluation on `F` (respectively `Fˣ`), bounding
   individual exponents by `< q` (respectively `< q - 1`), and non-increasing `totalDegree`.
3. **Degree-splitting slice-rank bounds (`Tensor.sliceRank_eval_restricted_le`,
   `Tensor.sliceRank_eval_field_le_of_reduceModField`, `Tensor.sliceRank_eval_field_le`,
   `Tensor.sliceRank_eval_torus_le_of_reduceModTorus`, `Tensor.sliceRank_eval_torus_le`)**:
   total-degree `≤ D` expansions in `r ≥ 1` blocks of `n` variables have slice rank at most
   `r * lowDegreeCount Q n (D / r)`.
4. **Concrete witnesses**: `lowDegreeCount 3 2 1 = 3` and `2 < kappa 3 (2 / 3) < 3`.

## Main declarations

* `Tensor.lowDegreeCount`, `Tensor.lowDegreeCount_mono`, `Tensor.lowDegreeCount_le_pow`,
  `Tensor.kappa`, `Tensor.one_le_kappa`, `Tensor.kappa_pos`, `Tensor.lowDegreeCount_le_kappa_pow`,
  `Tensor.lowDegreeCount_floor_le_kappa_pow`, `Tensor.kappa_lt_of_lt_half_pred`,
  `Tensor.le_kappa_of_deriv_brackets`: low-degree multi-index counts and Chernoff base API.
* `MvPolynomial.reduceExpField`, `MvPolynomial.reduceModField`, `MvPolynomial.eval_reduceModField`,
  `MvPolynomial.mem_support_reduceModField_lt_card`, `MvPolynomial.totalDegree_reduceModField_le`,
  `MvPolynomial.reduceExpTorus`, `MvPolynomial.reduceModTorus`, `MvPolynomial.eval_reduceModTorus`,
  `MvPolynomial.mem_support_reduceModTorus_lt_card`, `MvPolynomial.totalDegree_reduceModTorus_le`:
  finite-field and toric exponent reduction API.
* `Tensor.hasSliceRankLe_eval_restricted`, `Tensor.sliceRank_eval_restricted_le`,
  `Tensor.sliceRank_eval_field_le_of_reduceModField`, `Tensor.sliceRank_eval_field_le`,
  `Tensor.sliceRank_eval_torus_le_of_reduceModTorus`, `Tensor.sliceRank_eval_torus_le`:
  degree-splitting slice-rank bounds.
* `Tensor.lowDegreeCount_three_two_one`, `Tensor.kappa_three_twoThirds_lt_three`,
  `Tensor.two_lt_kappa_three_twoThirds`: concrete count and Chernoff-base witnesses.
-/

public section

open PaperLib

namespace Tensor

/-! ### 1. Low-Degree Multi-Index Counts and Generating-Function Base -/

section LowDegreeCount

/-- Number of `n`-tuples `a : Fin n → Fin Q` whose coordinate sum is at most `D`. -/
def lowDegreeCount (Q n D : ℕ) : ℕ :=
  (Finset.univ.filter fun a : Fin n → Fin Q ↦ (∑ i : Fin n, (a i : ℕ)) ≤ D).card

/-- Definitional unfolding of `lowDegreeCount` as a filtered finite-set cardinality. -/
theorem lowDegreeCount_def (Q n D : ℕ) :
    lowDegreeCount Q n D =
      (Finset.univ.filter fun a : Fin n → Fin Q ↦ (∑ i : Fin n, (a i : ℕ)) ≤ D).card := by rfl

/-- In dimension `0`, there is a unique empty tuple of coordinate sum `0 ≤ D`. -/
@[simp, grind =]
theorem lowDegreeCount_zero_dim (Q D : ℕ) : lowDegreeCount Q 0 D = 1 := by
  rw [lowDegreeCount_def, Finset.filter_true_of_mem (fun _ _ ↦ by simp)]; simp

/-- For `1 ≤ Q` and degree threshold `0`, only the all-zero tuple contributes. -/
@[simp, grind =]
theorem lowDegreeCount_zero_deg {Q : ℕ} (hQ : 1 ≤ Q) (n : ℕ) : lowDegreeCount Q n 0 = 1 := by
  rw [lowDegreeCount_def]
  have huniq : (Finset.univ.filter fun a : Fin n → Fin Q ↦ (∑ i : Fin n, (a i : ℕ)) ≤ 0) =
      {fun _ ↦ ⟨0, hQ⟩} := by
    ext a
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Nat.le_zero,
      Finset.sum_eq_zero_iff, Finset.mem_singleton]
    exact ⟨fun ha ↦ funext fun i ↦ Fin.ext (ha i trivial), fun ha i _ ↦ ha ▸ rfl⟩
  rw [huniq, Finset.card_singleton]

/-- Over a singleton alphabet `Fin 1`, the unique `n`-tuple has coordinate sum `0 ≤ D`. -/
@[simp, grind =]
theorem lowDegreeCount_one_base (n D : ℕ) : lowDegreeCount 1 n D = 1 := by
  rw [lowDegreeCount_def, Finset.filter_true_of_mem (fun a _ ↦ by simp [Fin.eq_zero (a _)])]; simp

/-- Monotonicity of `lowDegreeCount` in the degree threshold `D`. -/
theorem lowDegreeCount_mono {Q n D₁ D₂ : ℕ} (hD : D₁ ≤ D₂) :
    lowDegreeCount Q n D₁ ≤ lowDegreeCount Q n D₂ := by
  rw [lowDegreeCount_def, lowDegreeCount_def]
  exact Finset.card_le_card fun a ha ↦
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp ha).2.trans hD⟩

/-- Trivial upper bound `lowDegreeCount Q n D ≤ Q ^ n`. -/
theorem lowDegreeCount_le_pow (Q n D : ℕ) : lowDegreeCount Q n D ≤ Q ^ n := by
  rw [lowDegreeCount_def]; exact (Finset.card_filter_le _ _).trans_eq (by simp)

end LowDegreeCount

section Kappa

private noncomputable def kappaObj (Q : ℕ) (α ρ : ℝ) : ℝ :=
  (∑ j ∈ Finset.range Q, ρ ^ j) * ρ ^ (-α)

private lemma kappaObj_nonneg (Q : ℕ) (α : ℝ) {ρ : ℝ} (hρ : 0 ≤ ρ) : 0 ≤ kappaObj Q α ρ :=
  mul_nonneg (Finset.sum_nonneg fun _ _ ↦ pow_nonneg hρ _) (Real.rpow_nonneg hρ _)

private lemma kappa_bddBelow (Q : ℕ) (α : ℝ) : BddBelow ((kappaObj Q α) '' Set.Ioo (0 : ℝ) 1) :=
  ⟨0, by rintro y ⟨ρ, hρ, rfl⟩; exact kappaObj_nonneg Q α hρ.1.le⟩

private lemma kappa_image_nonempty (Q : ℕ) (α : ℝ) :
    ((kappaObj Q α) '' Set.Ioo (0 : ℝ) 1).Nonempty :=
  ⟨kappaObj Q α (1 / 2), 1 / 2, by norm_num, rfl⟩

/-- Generating-function infimum base
`sInf ((fun ρ : ℝ ↦ (∑ j ∈ Finset.range Q, ρ ^ j) * ρ ^ (-α)) '' Set.Ioo 0 1)` controlling
`lowDegreeCount Q n ⌊α * n⌋₊`. -/
noncomputable def kappa (Q : ℕ) (α : ℝ) : ℝ :=
  sInf ((fun ρ : ℝ ↦ (∑ j ∈ Finset.range Q, ρ ^ j) * ρ ^ (-α)) '' Set.Ioo (0 : ℝ) 1)

/-- Definitional unfolding of `kappa` as an infimum over `Set.Ioo (0 : ℝ) 1`. -/
theorem kappa_def (Q : ℕ) (α : ℝ) :
    kappa Q α =
      sInf ((fun ρ : ℝ ↦ (∑ j ∈ Finset.range Q, ρ ^ j) * ρ ^ (-α)) '' Set.Ioo (0 : ℝ) 1) := by
  rfl

/-- Evaluating at any `ρ ∈ Set.Ioo (0 : ℝ) 1` gives an upper bound on `kappa Q α`. -/
theorem kappa_le_of_mem_Ioo {Q : ℕ} {α ρ : ℝ} (hρ : ρ ∈ Set.Ioo (0 : ℝ) 1) :
    kappa Q α ≤ (∑ j ∈ Finset.range Q, ρ ^ j) * ρ ^ (-α) :=
  csInf_le (kappa_bddBelow Q α) ⟨ρ, hρ, rfl⟩

/-- A uniform lower bound over `Set.Ioo (0 : ℝ) 1` yields a lower bound on `kappa Q α`. -/
theorem le_kappa_of_forall_mem_Ioo {Q : ℕ} {α c : ℝ}
    (hc : ∀ ρ ∈ Set.Ioo (0 : ℝ) 1, c ≤ (∑ j ∈ Finset.range Q, ρ ^ j) * ρ ^ (-α)) :
    c ≤ kappa Q α := le_csInf (kappa_image_nonempty Q α) fun _ ⟨ρ, hρ, hy⟩ ↦ hy ▸ hc ρ hρ

/-- Whenever `1 ≤ Q` and `0 ≤ α`, `1 ≤ kappa Q α`. -/
theorem one_le_kappa {Q : ℕ} (hQ : 1 ≤ Q) {α : ℝ} (hα : 0 ≤ α) : 1 ≤ kappa Q α := by
  refine le_kappa_of_forall_mem_Ioo fun ρ hρ ↦ ?_
  have hsum : 1 ≤ ∑ j ∈ Finset.range Q, ρ ^ j := (pow_zero ρ).symm.trans_le
    (Finset.single_le_sum (fun j _ ↦ pow_nonneg hρ.1.le j) (Finset.mem_range.mpr hQ))
  have hrpow : 1 ≤ ρ ^ (-α) := (Real.rpow_zero ρ).symm.trans_le
    (Real.rpow_le_rpow_of_exponent_ge hρ.1 hρ.2.le (neg_nonpos.mpr hα))
  simpa only [one_mul] using mul_le_mul hsum hrpow zero_le_one (by positivity)

/-- Whenever `1 ≤ Q` and `0 ≤ α`, `0 < kappa Q α`. -/
theorem kappa_pos {Q : ℕ} (hQ : 1 ≤ Q) {α : ℝ} (hα : 0 ≤ α) : 0 < kappa Q α :=
  zero_lt_one.trans_le (one_le_kappa hQ hα)

/-- Chernoff exponential upper bound on `lowDegreeCount Q n D` in terms of `kappa Q α` whenever
`(D : ℝ) ≤ α * n`. -/
theorem lowDegreeCount_le_kappa_pow {Q : ℕ} (hQ : 1 ≤ Q) (n D : ℕ) {α : ℝ} (hα : 0 ≤ α)
    (hD : (D : ℝ) ≤ α * n) : (lowDegreeCount Q n D : ℝ) ≤ (kappa Q α) ^ n := by
  by_cases hn : n = 0
  · subst hn; simp
  have hκ_nonneg : 0 ≤ kappa Q α := (kappa_pos hQ hα).le
  let S := Finset.univ.filter fun a : Fin n → Fin Q ↦ (∑ i : Fin n, (a i : ℕ)) ≤ D
  have hbound : ∀ ρ ∈ Set.Ioo (0 : ℝ) 1,
      (lowDegreeCount Q n D : ℝ) ≤ ((∑ j ∈ Finset.range Q, ρ ^ j) * ρ ^ (-α)) ^ n := by
    intro ρ hρ
    have hsum_le : (lowDegreeCount Q n D : ℝ) * ρ ^ (α * (n : ℝ)) ≤
        (∑ j ∈ Finset.range Q, ρ ^ j) ^ n := by
      calc (lowDegreeCount Q n D : ℝ) * ρ ^ (α * (n : ℝ))
          = ∑ _a ∈ S, ρ ^ (α * (n : ℝ)) := by rw [lowDegreeCount_def]; simp [S]
        _ ≤ ∑ a ∈ S, ∏ i : Fin n, ρ ^ (a i : ℕ) := Finset.sum_le_sum fun a ha ↦ by
            have hdeg : ((∑ i : Fin n, (a i : ℕ) : ℕ) : ℝ) ≤ α * (n : ℝ) :=
              (Nat.cast_le.mpr (Finset.mem_filter.mp ha).2).trans hD
            exact (Real.rpow_le_rpow_of_exponent_ge hρ.1 hρ.2.le hdeg).trans_eq
              (by rw [Real.rpow_natCast, Finset.prod_pow_eq_pow_sum])
        _ ≤ ∑ a : Fin n → Fin Q, ∏ i : Fin n, ρ ^ (a i : ℕ) := Finset.sum_le_univ_sum_of_nonneg
            fun a ↦ Finset.prod_nonneg fun i _ ↦ pow_nonneg hρ.1.le _
        _ = (∑ j ∈ Finset.range Q, ρ ^ j) ^ n := by
            rw [← Fintype.prod_sum (fun (_ : Fin n) (j : Fin Q) ↦ ρ ^ (j : ℕ))]
            simp [Fin.sum_univ_eq_sum_range]
    have hmul := mul_le_mul_of_nonneg_right hsum_le (Real.rpow_nonneg hρ.1.le (-α * (n : ℝ)))
    have hcancel : ρ ^ (α * (n : ℝ)) * ρ ^ (-α * (n : ℝ)) = 1 := by
      rw [← Real.rpow_add hρ.1, show α * (n : ℝ) + -α * (n : ℝ) = 0 by ring, Real.rpow_zero]
    have hrhs : (∑ j ∈ Finset.range Q, ρ ^ j) ^ n * ρ ^ (-α * (n : ℝ)) =
        ((∑ j ∈ Finset.range Q, ρ ^ j) * ρ ^ (-α)) ^ n := by
      rw [mul_pow, ← Real.rpow_natCast (ρ ^ (-α)) n, ← Real.rpow_mul hρ.1.le]
    rwa [mul_assoc, hcancel, mul_one, hrhs] at hmul
  let c : ℝ := (lowDegreeCount Q n D : ℝ) ^ ((n : ℝ)⁻¹)
  have hc_pow : c ^ n = (lowDegreeCount Q n D : ℝ) := by
    dsimp only [c]; rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _),
      inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hn), Real.rpow_one]
  have hc_le : c ≤ kappa Q α := le_kappa_of_forall_mem_Ioo fun ρ hρ ↦
    le_of_pow_le_pow_left₀ hn (kappaObj_nonneg Q α hρ.1.le) (hc_pow.symm ▸ hbound ρ hρ)
  exact hc_pow ▸ pow_le_pow_left₀ (Real.rpow_nonneg (Nat.cast_nonneg _) _)
    (hc_le.trans ((le_max_left _ 0).trans_eq (max_eq_left hκ_nonneg))) n

/-- Specialization of `lowDegreeCount_le_kappa_pow` to `D = ⌊α * n⌋₊`. -/
theorem lowDegreeCount_floor_le_kappa_pow {Q : ℕ} (hQ : 1 ≤ Q) (n : ℕ) {α : ℝ} (hα : 0 ≤ α) :
    (lowDegreeCount Q n ⌊α * n⌋₊ : ℝ) ≤ (kappa Q α) ^ n :=
  lowDegreeCount_le_kappa_pow hQ n ⌊α * n⌋₊ hα (Nat.floor_le (mul_nonneg hα (Nat.cast_nonneg n)))

/-- Strict decay below the half-alphabet threshold: whenever `2 ≤ Q` and `0 ≤ α < (Q - 1) / 2`,
one has `kappa Q α < Q`. -/
theorem kappa_lt_of_lt_half_pred {Q : ℕ} (hQ : 2 ≤ Q) {α : ℝ} (hα : 0 ≤ α)
    (hα_lt : α < ((Q : ℝ) - 1) / 2) : kappa Q α < Q := by
  have hsum_id : ∑ j ∈ Finset.range Q, (j : ℝ) = (Q : ℝ) * ((Q : ℝ) - 1) / 2 := by
    have hcast : ((2 * ∑ j ∈ Finset.range Q, j : ℕ) : ℝ) = ((Q * (Q - 1) : ℕ) : ℝ) :=
      congrArg Nat.cast (by linarith [Finset.sum_range_id_mul_two Q])
    push_cast [Nat.cast_sub (by omega : 1 ≤ Q)] at hcast; linarith
  let δ : ℝ := ∑ j ∈ Finset.range Q, ((j : ℝ) - α)
  have hδ_pos : 0 < δ := by
    have hδ_eq : δ = (Q : ℝ) * (((Q : ℝ) - 1) / 2 - α) := by
      simp only [δ, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
        hsum_id]; ring
    rw [hδ_eq]; exact mul_pos (by exact_mod_cast (by omega : 0 < Q)) (sub_pos.mpr hα_lt)
  let M : ℝ := ∑ j ∈ Finset.range Q, (α - (j : ℝ)) ^ 2
  have hM_nonneg : 0 ≤ M := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  let t : ℝ := min (1 / (2 * (α + 1))) (δ / (4 * (M + 1)))
  have ht_pos : 0 < t := lt_min (by positivity) (by positivity)
  let ρ : ℝ := Real.exp (-t)
  have hρ_mem : ρ ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨Real.exp_pos (-t), by rw [Real.exp_lt_one_iff]; exact neg_lt_zero.mpr ht_pos⟩
  have hexp_bound : ∀ x : ℝ, x ≤ 1 / 2 → Real.exp x ≤ 1 + x + 2 * x ^ 2 := fun x hx ↦ by
    have h1mx : 0 < 1 - x := by linarith
    have hinv : Real.exp x ≤ (1 - x)⁻¹ := by
      rw [← inv_inv (Real.exp x), ← Real.exp_neg x]
      exact inv_anti₀ h1mx (by simpa [add_comm, sub_eq_add_neg] using Real.add_one_le_exp (-x))
    have hid : (1 - x)⁻¹ = 1 + x + x ^ 2 / (1 - x) := by field_simp [h1mx.ne']; ring
    have hrem : x ^ 2 / (1 - x) ≤ 2 * x ^ 2 := by rw [div_le_iff₀ h1mx]; nlinarith [sq_nonneg x]
    linarith
  have hobj_eq : (∑ j ∈ Finset.range Q, ρ ^ j) * ρ ^ (-α) =
      ∑ j ∈ Finset.range Q, Real.exp ((α - (j : ℝ)) * t) := by
    rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun j _ ↦ ?_; dsimp only [ρ]
    rw [← Real.exp_nat_mul, Real.rpow_def_of_pos (Real.exp_pos (-t)), Real.log_exp, ← Real.exp_add]
    congr 1; ring
  have hsum_exp : ∑ j ∈ Finset.range Q, Real.exp ((α - (j : ℝ)) * t) ≤
      (Q : ℝ) - δ * t + 2 * M * t ^ 2 := by
    have hterm : ∀ j ∈ Finset.range Q,
        Real.exp ((α - (j : ℝ)) * t) ≤ 1 + (α - (j : ℝ)) * t + 2 * ((α - (j : ℝ)) * t) ^ 2 :=
      fun j _ ↦ hexp_bound ((α - (j : ℝ)) * t) <| by
        have hαt : α * t ≤ 1 / 2 := (mul_le_mul_of_nonneg_left (min_le_left _ _) hα).trans <| by
          rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]; linarith
        exact (mul_le_mul_of_nonneg_right (sub_le_self α (Nat.cast_nonneg j)) ht_pos.le).trans hαt
    refine (Finset.sum_le_sum hterm).trans_eq ?_
    simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one,
      ← Finset.sum_mul, ← Finset.mul_sum, mul_pow]
    have hδ_neg : ∑ j ∈ Finset.range Q, (α - (j : ℝ)) = -δ := by
      simp only [δ, ← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hδ_neg]; simp only [M]; ring
  have hquad_neg : 2 * M * t < δ := by
    have hid : 2 * M * (δ / (4 * (M + 1))) = δ * (M / (2 * (M + 1))) := by field_simp; ring
    have hlt1 : M / (2 * (M + 1)) < 1 := by rw [div_lt_one (by positivity)]; linarith
    calc 2 * M * t ≤ 2 * M * (δ / (4 * (M + 1))) :=
          mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)
      _ = δ * (M / (2 * (M + 1))) := hid
      _ < δ * 1 := mul_lt_mul_of_pos_left hlt1 hδ_pos
      _ = δ := mul_one δ
  exact (kappa_le_of_mem_Ioo hρ_mem).trans_lt
    (hobj_eq ▸ hsum_exp.trans_lt (by nlinarith [mul_pos ht_pos (sub_pos.mpr hquad_neg)]))

private lemma kappaObj_tangent_le {Q : ℕ} {α ρ₀ ρ : ℝ} (hρ₀ : 0 < ρ₀) (hρ : 0 < ρ) :
    (∑ j ∈ Finset.range Q, ρ₀ ^ j) * ρ₀ ^ (-α) +
      (∑ j ∈ Finset.range Q, ((j : ℝ) - α) * ρ₀ ^ j * ρ₀ ^ (-α)) *
        (Real.log ρ - Real.log ρ₀) ≤
      (∑ j ∈ Finset.range Q, ρ ^ j) * ρ ^ (-α) := by
  rw [Finset.sum_mul, Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  have h1 : Real.exp (((j : ℝ) - α) * Real.log ρ₀) = ρ₀ ^ j * ρ₀ ^ (-α) := by
    rw [← Real.rpow_natCast ρ₀ j, ← Real.rpow_add hρ₀, Real.rpow_def_of_pos hρ₀]; ring_nf
  have h2 : Real.exp (((j : ℝ) - α) * Real.log ρ) = ρ ^ j * ρ ^ (-α) := by
    rw [← Real.rpow_natCast ρ j, ← Real.rpow_add hρ, Real.rpow_def_of_pos hρ]; ring_nf
  have hmul := mul_le_mul_of_nonneg_left
    (Real.add_one_le_exp (((j : ℝ) - α) * (Real.log ρ - Real.log ρ₀)))
    (Real.exp_pos (((j : ℝ) - α) * Real.log ρ₀)).le
  rw [← Real.exp_add, show ((j : ℝ) - α) * Real.log ρ₀ + ((j : ℝ) - α) *
    (Real.log ρ - Real.log ρ₀) = ((j : ℝ) - α) * Real.log ρ by ring, h2, h1] at hmul
  linarith

/-- Tangent-line lower bound on `kappa Q α` from derivative sign brackets `0 < ρ₁ ≤ ρ₂`. -/
theorem le_kappa_of_deriv_brackets {Q : ℕ} {α ρ₁ ρ₂ : ℝ} (hρ₁ : 0 < ρ₁) (hρ₁₂ : ρ₁ ≤ ρ₂)
    (h₁ : ∑ j ∈ Finset.range Q, ((j : ℝ) - α) * ρ₁ ^ j * ρ₁ ^ (-α) ≤ 0)
    (h₂ : 0 ≤ ∑ j ∈ Finset.range Q, ((j : ℝ) - α) * ρ₂ ^ j * ρ₂ ^ (-α)) :
    (∑ j ∈ Finset.range Q, ρ₁ ^ j) * ρ₁ ^ (-α) +
      (∑ j ∈ Finset.range Q, ((j : ℝ) - α) * ρ₁ ^ j * ρ₁ ^ (-α)) * Real.log (ρ₂ / ρ₁) ≤
      kappa Q α := by
  have hρ₂_pos : 0 < ρ₂ := hρ₁.trans_le hρ₁₂
  rw [Real.log_div hρ₂_pos.ne' hρ₁.ne']
  refine le_kappa_of_forall_mem_Ioo fun ρ hρ ↦ ?_
  by_cases hcmp : ρ ≤ ρ₂
  · have hmul := mul_le_mul_of_nonpos_left
      (sub_le_sub_right (Real.log_le_log hρ.1 hcmp) (Real.log ρ₁)) h₁
    linarith [kappaObj_tangent_le (Q := Q) (α := α) hρ₁ hρ.1]
  · have hlog2 : 0 ≤ Real.log ρ - Real.log ρ₂ :=
      sub_nonneg.mpr (Real.log_le_log hρ₂_pos (le_of_not_ge hcmp))
    have hstep1 := kappaObj_tangent_le (Q := Q) (α := α) hρ₁ hρ₂_pos
    have hmul : 0 ≤ (∑ j ∈ Finset.range Q, ((j : ℝ) - α) * ρ₂ ^ j * ρ₂ ^ (-α)) *
        (Real.log ρ - Real.log ρ₂) := mul_nonneg h₂ hlog2
    have hstep2 := kappaObj_tangent_le (Q := Q) (α := α) hρ₂_pos hρ.1
    linarith

end Kappa

end Tensor

/-! ### 2. Polynomial Exponent Reduction Modulo `q - 1` -/

namespace MvPolynomial

private lemma mem_support_mapRange_lt {σ F : Type*} [CommSemiring F] {g : ℕ → ℕ}
    (hg0 : g 0 = 0) {B : ℕ} (hgB : ∀ k, g k < B) {f : MvPolynomial σ F} {m : σ →₀ ℕ}
    (hm : m ∈ (∑ d ∈ f.support, monomial (d.mapRange g hg0) (f.coeff d)).support) (i : σ) :
    m i < B := by
  classical
  have hsub := support_sum hm
  rw [Finset.mem_biUnion] at hsub; rcases hsub with ⟨d, _, hd⟩
  have hmem := support_monomial_subset hd
  rw [Finset.mem_singleton] at hmem; subst hmem; rw [Finsupp.mapRange_apply]; exact hgB (d i)

private lemma totalDegree_mapRange_le_of_support {σ F : Type*} [CommSemiring F] {g : ℕ → ℕ}
    (hg0 : g 0 = 0) {f : MvPolynomial σ F} {D : ℕ}
    (hD : ∀ m ∈ f.support, (∑ i ∈ m.support, g (m i)) ≤ D) :
    (∑ d ∈ f.support, monomial (d.mapRange g hg0) (f.coeff d)).totalDegree ≤ D := by
  refine totalDegree_finsetSum_le fun m hm ↦ (totalDegree_monomial_le _ _).trans ?_
  calc (m.mapRange g hg0).sum (fun _ ↦ id)
      = ∑ i ∈ (m.mapRange g hg0).support, g (m i) := by simp [Finsupp.sum]
    _ ≤ ∑ i ∈ m.support, g (m i) := Finset.sum_le_sum_of_subset Finsupp.support_mapRange
    _ ≤ D := hD m hm

private lemma totalDegree_mapRange_le {σ F : Type*} [CommSemiring F] {g : ℕ → ℕ}
    (hg0 : g 0 = 0) (hg_le : ∀ k, g k ≤ k) (f : MvPolynomial σ F) :
    (∑ d ∈ f.support, monomial (d.mapRange g hg0) (f.coeff d)).totalDegree ≤ f.totalDegree :=
  totalDegree_mapRange_le_of_support hg0 fun m hm ↦
    (Finset.sum_le_sum fun i _ ↦ hg_le (m i)).trans (le_totalDegree hm)

private lemma eval_mapRange_eq {σ F : Type*} [CommSemiring F] {g : ℕ → ℕ}
    (hg0 : g 0 = 0) (f : MvPolynomial σ F) (x : σ → F) (hpow : ∀ i k, x i ^ g k = x i ^ k) :
    eval x (∑ m ∈ f.support, monomial (m.mapRange g hg0) (f.coeff m)) = eval x f := by
  rw [eval_sum]; conv_rhs => rw [f.as_sum, eval_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_; simp only [eval_monomial]; congr 1
  rw [Finsupp.prod_mapRange_index (fun i ↦ pow_zero (x i))]
  exact Finset.prod_congr rfl fun i _ ↦ hpow i (m i)

section ReduceField

/-- Exponent reduction over a finite field of order `q`: `0 ↦ 0` and positive
`k ↦ 1 + (k - 1) % (q - 1)`. -/
def reduceExpField (q k : ℕ) : ℕ := if k = 0 then 0 else 1 + (k - 1) % (q - 1)

/-- Definitional unfolding of `reduceExpField`. -/
theorem reduceExpField_def (q k : ℕ) :
    reduceExpField q k = if k = 0 then 0 else 1 + (k - 1) % (q - 1) := by rfl

/-- Zero exponent reduces to `0` under `reduceExpField`. -/
@[simp, grind =]
theorem reduceExpField_zero (q : ℕ) : reduceExpField q 0 = 0 := by simp [reduceExpField_def]

/-- `reduceExpField q k` never exceeds `k`. -/
theorem reduceExpField_le (q k : ℕ) : reduceExpField q k ≤ k := by
  rw [reduceExpField_def]; split_ifs with hk
  · simp
  · by_cases hq : q ≤ 1
    · rw [show q - 1 = 0 by omega, Nat.mod_zero]; omega
    · have := Nat.mod_le (k - 1) (q - 1); omega

/-- For `2 ≤ q`, `reduceExpField q k < q` for all `k`. -/
theorem reduceExpField_lt {q : ℕ} (hq : 2 ≤ q) (k : ℕ) : reduceExpField q k < q := by
  rw [reduceExpField_def]; split_ifs with hk
  · omega
  · have := Nat.mod_lt (k - 1) (by omega : 0 < q - 1); omega

/-- Reduce all exponents of `f : MvPolynomial σ F` via `reduceExpField q`. -/
noncomputable def reduceModField {σ F : Type*} [CommSemiring F] (q : ℕ)
    (f : MvPolynomial σ F) : MvPolynomial σ F :=
  ∑ m ∈ f.support, monomial (m.mapRange (reduceExpField q) (reduceExpField_zero q)) (f.coeff m)

/-- Definitional unfolding of `reduceModField` as a monomial sum over `f.support`. -/
theorem reduceModField_def {σ F : Type*} [CommSemiring F] (q : ℕ) (f : MvPolynomial σ F) :
    reduceModField q f =
      ∑ m ∈ f.support,
        monomial (m.mapRange (reduceExpField q) (reduceExpField_zero q)) (f.coeff m) := by rfl

/-- `reduceModField` maps the zero polynomial to `0`. -/
@[simp, grind =]
theorem reduceModField_zero {σ F : Type*} [CommSemiring F] (q : ℕ) :
    reduceModField q (0 : MvPolynomial σ F) = 0 := by simp [reduceModField_def]

/-- Every monomial `m ∈ (reduceModField q f).support` has coordinates `< q` when `2 ≤ q`. -/
theorem mem_support_reduceModField_lt {σ F : Type*} [CommSemiring F] {q : ℕ} (hq : 2 ≤ q)
    {f : MvPolynomial σ F} {m : σ →₀ ℕ} (hm : m ∈ (reduceModField q f).support) (i : σ) :
    m i < q := mem_support_mapRange_lt (reduceExpField_zero q) (reduceExpField_lt hq) hm i

/-- Over a finite field `F`, every `m ∈ (reduceModField (Fintype.card F) f).support` has
coordinates `< Fintype.card F`. -/
theorem mem_support_reduceModField_lt_card {σ F : Type*} [Field F] [Fintype F]
    {f : MvPolynomial σ F} {m : σ →₀ ℕ}
    (hm : m ∈ (reduceModField (Fintype.card F) f).support) (i : σ) : m i < Fintype.card F :=
  mem_support_reduceModField_lt Fintype.one_lt_card hm i

/-- Bounding the reduced exponent sum on `f.support` bounds `(reduceModField q f).totalDegree`. -/
theorem totalDegree_reduceModField_le_of_support {σ F : Type*} [CommSemiring F] {q D : ℕ}
    {f : MvPolynomial σ F}
    (hD : ∀ m ∈ f.support, (∑ i ∈ m.support, reduceExpField q (m i)) ≤ D) :
    (reduceModField q f).totalDegree ≤ D :=
  totalDegree_mapRange_le_of_support (reduceExpField_zero q) hD

/-- Exponent reduction via `reduceModField` does not increase `totalDegree`. -/
theorem totalDegree_reduceModField_le {σ F : Type*} [CommSemiring F] (q : ℕ)
    (f : MvPolynomial σ F) : (reduceModField q f).totalDegree ≤ f.totalDegree :=
  totalDegree_mapRange_le (reduceExpField_zero q) (reduceExpField_le q) f

private lemma pow_reduceExpField_eq {F : Type*} [Field F] [Fintype F] (a : F) (k : ℕ) :
    a ^ reduceExpField (Fintype.card F) k = a ^ k := by
  rw [reduceExpField_def]; split_ifs with hk
  · subst hk; simp
  · by_cases ha : a = 0
    · subst ha; rw [zero_pow (by omega), zero_pow hk]
    · have hfermat : a ^ (Fintype.card F - 1) = 1 := FiniteField.pow_card_sub_one_eq_one a ha
      calc a ^ (1 + (k - 1) % (Fintype.card F - 1))
          = a * a ^ ((k - 1) % (Fintype.card F - 1)) := by rw [add_comm 1, pow_succ']
        _ = a * (a ^ (Fintype.card F - 1)) ^ ((k - 1) / (Fintype.card F - 1)) *
              a ^ ((k - 1) % (Fintype.card F - 1)) := by rw [hfermat, one_pow, mul_one]
        _ = a ^ k := by
              rw [mul_assoc, ← pow_mul, ← pow_add, Nat.div_add_mod, ← pow_succ']; congr 1; omega

/-- Evaluating `reduceModField (Fintype.card F) f` agrees with `f.eval` everywhere on `σ → F`. -/
theorem eval_reduceModField {σ F : Type*} [Field F] [Fintype F]
    (f : MvPolynomial σ F) (x : σ → F) :
    eval x (reduceModField (Fintype.card F) f) = eval x f :=
  eval_mapRange_eq (reduceExpField_zero _) f x fun i k ↦ pow_reduceExpField_eq (x i) k

end ReduceField

section ReduceTorus

/-- Exponent reduction on the multiplicative torus `Fˣ`: reduces `k` to `k % (q - 1)`. -/
def reduceExpTorus (q k : ℕ) : ℕ := k % (q - 1)

/-- Definitional unfolding of `reduceExpTorus`. -/
theorem reduceExpTorus_def (q k : ℕ) : reduceExpTorus q k = k % (q - 1) := by rfl

/-- Zero exponent reduces to `0` under `reduceExpTorus`. -/
@[simp, grind =]
theorem reduceExpTorus_zero (q : ℕ) : reduceExpTorus q 0 = 0 := by simp [reduceExpTorus_def]

/-- `reduceExpTorus q k` never exceeds `k`. -/
theorem reduceExpTorus_le (q k : ℕ) : reduceExpTorus q k ≤ k := Nat.mod_le k (q - 1)

/-- For `2 ≤ q`, `reduceExpTorus q k < q - 1` for all `k`. -/
theorem reduceExpTorus_lt {q : ℕ} (hq : 2 ≤ q) (k : ℕ) : reduceExpTorus q k < q - 1 :=
  Nat.mod_lt k (by omega)

/-- Reduce all exponents of `f : MvPolynomial σ F` modulo `q - 1` via `reduceExpTorus q`. -/
noncomputable def reduceModTorus {σ F : Type*} [CommSemiring F] (q : ℕ)
    (f : MvPolynomial σ F) : MvPolynomial σ F :=
  ∑ m ∈ f.support, monomial (m.mapRange (reduceExpTorus q) (reduceExpTorus_zero q)) (f.coeff m)

/-- Definitional unfolding of `reduceModTorus` as a monomial sum over `f.support`. -/
theorem reduceModTorus_def {σ F : Type*} [CommSemiring F] (q : ℕ) (f : MvPolynomial σ F) :
    reduceModTorus q f =
      ∑ m ∈ f.support,
        monomial (m.mapRange (reduceExpTorus q) (reduceExpTorus_zero q)) (f.coeff m) := by rfl

/-- `reduceModTorus` maps the zero polynomial to `0`. -/
@[simp, grind =]
theorem reduceModTorus_zero {σ F : Type*} [CommSemiring F] (q : ℕ) :
    reduceModTorus q (0 : MvPolynomial σ F) = 0 := by simp [reduceModTorus_def]

/-- Every monomial `m ∈ (reduceModTorus q f).support` has coordinates `< q - 1` when `2 ≤ q`. -/
theorem mem_support_reduceModTorus_lt {σ F : Type*} [CommSemiring F] {q : ℕ} (hq : 2 ≤ q)
    {f : MvPolynomial σ F} {m : σ →₀ ℕ} (hm : m ∈ (reduceModTorus q f).support) (i : σ) :
    m i < q - 1 := mem_support_mapRange_lt (reduceExpTorus_zero q) (reduceExpTorus_lt hq) hm i

/-- Over a finite field `F`, every `m ∈ (reduceModTorus (Fintype.card F) f).support` has
coordinates `< Fintype.card F - 1`. -/
theorem mem_support_reduceModTorus_lt_card {σ F : Type*} [Field F] [Fintype F]
    {f : MvPolynomial σ F} {m : σ →₀ ℕ}
    (hm : m ∈ (reduceModTorus (Fintype.card F) f).support) (i : σ) :
    m i < Fintype.card F - 1 := mem_support_reduceModTorus_lt Fintype.one_lt_card hm i

/-- Bounding the reduced exponent sum on `f.support` bounds `(reduceModTorus q f).totalDegree`. -/
theorem totalDegree_reduceModTorus_le_of_support {σ F : Type*} [CommSemiring F] {q D : ℕ}
    {f : MvPolynomial σ F}
    (hD : ∀ m ∈ f.support, (∑ i ∈ m.support, reduceExpTorus q (m i)) ≤ D) :
    (reduceModTorus q f).totalDegree ≤ D :=
  totalDegree_mapRange_le_of_support (reduceExpTorus_zero q) hD

/-- Torus exponent reduction does not increase `totalDegree`. -/
theorem totalDegree_reduceModTorus_le {σ F : Type*} [CommSemiring F] (q : ℕ)
    (f : MvPolynomial σ F) : (reduceModTorus q f).totalDegree ≤ f.totalDegree :=
  totalDegree_mapRange_le (reduceExpTorus_zero q) (reduceExpTorus_le q) f

private lemma pow_reduceExpTorus_eq {F : Type*} [Field F] [Fintype F]
    {a : F} (ha : a ≠ 0) (k : ℕ) : a ^ reduceExpTorus (Fintype.card F) k = a ^ k := by
  rw [reduceExpTorus_def]
  have hfermat : a ^ (Fintype.card F - 1) = 1 := FiniteField.pow_card_sub_one_eq_one a ha
  conv_rhs =>
    rw [← Nat.div_add_mod k (Fintype.card F - 1), pow_add, pow_mul, hfermat, one_pow, one_mul]

/-- Evaluating `reduceModTorus (Fintype.card F) f` agrees with `f.eval` on every point `x` with
all coordinates nonzero. -/
theorem eval_reduceModTorus {σ F : Type*} [Field F] [Fintype F]
    (f : MvPolynomial σ F) {x : σ → F} (hx : ∀ i, x i ≠ 0) :
    eval x (reduceModTorus (Fintype.card F) f) = eval x f :=
  eval_mapRange_eq (reduceExpTorus_zero _) f x fun i k ↦ pow_reduceExpTorus_eq (hx i) k

end ReduceTorus

end MvPolynomial

/-! ### 3. Degree-Splitting Slice-Rank Bounds -/

namespace Tensor

section DegreeSplitting

/-- A finite linear combination of restricted-degree monomials `∏ i, ∏ j, g (m i j) (x i j)` of
total degree at most `D` in `r ≥ 1` blocks of `n` variables has slice rank at most
`r * lowDegreeCount Q n (D / r)`. -/
theorem hasSliceRankLe_eval_restricted {F X : Type*} [CommSemiring F]
    {r n Q D : ℕ} (hr : 1 ≤ r) (g : Fin Q → X → F)
    (S : Finset (Fin r → Fin n → Fin Q)) (c : (Fin r → Fin n → Fin Q) → F)
    (hdeg : ∀ m ∈ S, (∑ i : Fin r, ∑ j : Fin n, (m i j : ℕ)) ≤ D)
    {T : (Fin r → (Fin n → X)) → F}
    (hT : ∀ x, T x = ∑ m ∈ S, c m * ∏ i : Fin r, ∏ j : Fin n, g (m i j) (x i j)) :
    Function.HasSliceRankLe T (r * lowDegreeCount Q n (D / r)) := by
  classical
  let degSlice : Fin r → (Fin r → Fin n → Fin Q) → ℕ := fun i m ↦ ∑ j : Fin n, (m i j : ℕ)
  have hex_slice : ∀ m ∈ S, ∃ i : Fin r, degSlice i m ≤ D / r := fun m hm ↦ by
    by_contra hall; push Not at hall
    have hlow : r * (D / r) + r ≤ ∑ i : Fin r, degSlice i m := by
      have h1 : r * (D / r + 1) ≤ ∑ i : Fin r, degSlice i m :=
        (by simp : r * (D / r + 1) = ∑ _i : Fin r, (D / r + 1)).trans_le
          (Finset.sum_le_sum fun i _ ↦ hall i)
      linarith
    have hdiv : D < r * (D / r) + r := by linarith [Nat.mod_lt D hr, Nat.div_add_mod D r]
    exact absurd (hlow.trans (hdeg m hm)) (not_le_of_gt hdiv)
  let chooseIdx : (Fin r → Fin n → Fin Q) → Fin r := fun m ↦
    if h : ∃ i : Fin r, degSlice i m ≤ D / r then
      Finset.min' (Finset.univ.filter fun i : Fin r ↦ degSlice i m ≤ D / r)
        (let ⟨i, hi⟩ := h; ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩)
    else ⟨0, hr⟩
  have hchoose_deg : ∀ m ∈ S, degSlice (chooseIdx m) m ≤ D / r := fun m hm ↦ by
    simp only [chooseIdx]; split_ifs with h
    · exact (Finset.mem_filter.mp (Finset.min'_mem
        (Finset.univ.filter fun i : Fin r ↦ degSlice i m ≤ D / r) _)).2
    · exact absurd (hex_slice m hm) h
  let Mlow : Finset (Fin n → Fin Q) :=
    Finset.univ.filter fun a : Fin n → Fin Q ↦ (∑ j : Fin n, (a j : ℕ)) ≤ D / r
  let sliceTerm : Fin r → (Fin n → Fin Q) → (Fin r → (Fin n → X)) → F := fun i a x ↦
    (∏ j : Fin n, g (a j) (x i j)) *
      ∑ m ∈ (S.filter fun m ↦ chooseIdx m = i).filter (fun m ↦ m i = a),
        c m * ∏ k : {k : Fin r // k ≠ i}, ∏ j : Fin n, g (m k.1 j) (x k.1 j)
  have hT_eq : T = ∑ i : Fin r, ∑ a ∈ Mlow, sliceTerm i a := by
    ext x; rw [hT x]; simp only [Finset.sum_apply]; rw [← Finset.sum_fiberwise S chooseIdx]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hmaps : ∀ m ∈ S.filter fun m ↦ chooseIdx m = i, m i ∈ Mlow := fun m hm ↦
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (Finset.mem_filter.mp hm).2 ▸ hchoose_deg m (Finset.mem_filter.mp hm).1⟩
    rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    simp only [sliceTerm, Finset.mul_sum]; refine Finset.sum_congr rfl fun m hm ↦ ?_
    have hprod_split : (∏ k : Fin r, ∏ j : Fin n, g (m k j) (x k j)) =
        (∏ j : Fin n, g (a j) (x i j)) *
          ∏ k : {k : Fin r // k ≠ i}, ∏ j : Fin n, g (m k.1 j) (x k.1 j) := by
      rw [← Finset.mul_prod_erase Finset.univ (fun k : Fin r ↦ ∏ j : Fin n, g (m k j) (x k j))
        (Finset.mem_univ i), (Finset.mem_filter.mp hm).2]
      congr 1; rw [← Finset.prod_coe_sort (Finset.univ.erase i)]
      exact Finset.prod_equiv ⟨fun k ↦ ⟨k.1, (Finset.mem_erase.mp k.2).1⟩,
        fun k ↦ ⟨k.1, Finset.mem_erase.mpr ⟨k.2, Finset.mem_univ _⟩⟩,
        fun _ ↦ rfl, fun _ ↦ rfl⟩ (fun _ ↦ by simp) (fun _ _ ↦ rfl)
    rw [hprod_split]; ring
  have hslice :
      ∀ i : Fin r, ∀ a : Fin n → Fin Q, Function.HasSliceRankLe (sliceTerm i a) 1 := fun i a ↦
    Function.IsSlice.hasSliceRankLe_one <| Function.IsModeSlice.isSlice <|
      (Function.isModeSlice_iff (i := i) (T := sliceTerm i a)).mpr
        ⟨fun u ↦ ∏ j : Fin n, g (a j) (u j),
         fun v ↦ ∑ m ∈ (S.filter fun m ↦ chooseIdx m = i).filter (fun m ↦ m i = a),
           c m * ∏ k : {k : Fin r // k ≠ i}, ∏ j : Fin n, g (m k.1 j) (v k j), fun _ ↦ rfl⟩
  rw [hT_eq]
  simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one,
    lowDegreeCount_def, Mlow] using Function.hasSliceRankLe_sum Finset.univ
      fun i _ ↦ Function.hasSliceRankLe_sum Mlow fun a _ ↦ hslice i a

/-- Degree-splitting slice-rank upper bound for restricted-degree tensor expansions in `r ≥ 1`
blocks of `n` variables. -/
theorem sliceRank_eval_restricted_le {F X : Type*} [CommSemiring F]
    {r n Q D : ℕ} (hr : 1 ≤ r) (g : Fin Q → X → F)
    (S : Finset (Fin r → Fin n → Fin Q)) (c : (Fin r → Fin n → Fin Q) → F)
    (hdeg : ∀ m ∈ S, (∑ i : Fin r, ∑ j : Fin n, (m i j : ℕ)) ≤ D)
    {T : (Fin r → (Fin n → X)) → F}
    (hT : ∀ x, T x = ∑ m ∈ S, c m * ∏ i : Fin r, ∏ j : Fin n, g (m i j) (x i j)) :
    Function.sliceRank T ≤ r * lowDegreeCount Q n (D / r) :=
  (hasSliceRankLe_eval_restricted hr g S c hdeg hT).sliceRank_le

private lemma sliceRank_eval_of_degree_lt_bound {F X : Type*} [CommSemiring F]
    {r n Q D : ℕ} (hr : 1 ≤ r) (hQ : 1 ≤ Q) (val : X → F)
    (f : MvPolynomial (Fin r × Fin n) F) (hf_deg : f.totalDegree ≤ D)
    (hf_lt : ∀ d ∈ f.support, ∀ p : Fin r × Fin n, d p < Q)
    {T : (Fin r → (Fin n → X)) → F}
    (hT : ∀ x, T x = f.eval (fun p ↦ val (x p.1 p.2))) :
    Function.sliceRank T ≤ r * lowDegreeCount Q n (D / r) := by
  classical
  let toMulti : ((Fin r × Fin n) →₀ ℕ) → (Fin r → Fin n → Fin Q) := fun d i j ↦
    if h : d (i, j) < Q then ⟨d (i, j), h⟩ else ⟨0, hQ⟩
  let fromMulti : (Fin r → Fin n → Fin Q) → ((Fin r × Fin n) →₀ ℕ) := fun m ↦
    Finsupp.equivFunOnFinite.symm fun p ↦ (m p.1 p.2 : ℕ)
  have hinv : ∀ d ∈ f.support, fromMulti (toMulti d) = d := fun d hd ↦ by
    ext p; change (toMulti d p.1 p.2 : ℕ) = d p; dsimp only [toMulti]; split_ifs with h
    · rfl
    · exact absurd (hf_lt d hd p) h
  have hinj : Set.InjOn toMulti (f.support : Set ((Fin r × Fin n) →₀ ℕ)) :=
    fun d₁ hd₁ d₂ hd₂ heq ↦ by rw [← hinv d₁ hd₁, ← hinv d₂ hd₂, heq]
  refine sliceRank_eval_restricted_le hr (fun a x ↦ val x ^ (a : ℕ)) (f.support.image toMulti)
    (fun m ↦ f.coeff (fromMulti m)) ?_ ?_
  · intro m hm; rcases Finset.mem_image.mp hm with ⟨d, hd, rfl⟩
    calc ∑ i : Fin r, ∑ j : Fin n, (toMulti d i j : ℕ)
        = ∑ p : Fin r × Fin n, d p := by
          rw [← Fintype.sum_prod_type']
          exact Finset.sum_congr rfl fun p _ ↦ by simp [toMulti, hf_lt d hd p]
      _ = d.sum (fun _ e ↦ e) := by rw [Finsupp.sum_fintype]; intro; rfl
      _ ≤ f.totalDegree := MvPolynomial.le_totalDegree hd
      _ ≤ D := hf_deg
  · intro x; rw [hT x, MvPolynomial.eval_eq', Finset.sum_image hinj]
    refine Finset.sum_congr rfl fun d hd ↦ ?_; rw [hinv d hd, Fintype.prod_prod_type]; congr 1
    exact Finset.prod_congr rfl fun i _ ↦ Finset.prod_congr rfl fun j _ ↦ by
      simp [toMulti, hf_lt d hd (i, j)]

/-- Degree-splitting slice-rank bound over `Fin r → Fin n → F` from a degree bound on
`MvPolynomial.reduceModField (Fintype.card F) f`. -/
theorem sliceRank_eval_field_le_of_reduceModField {F : Type*} [Field F] [Fintype F]
    {r n D : ℕ} (hr : 1 ≤ r) (f : MvPolynomial (Fin r × Fin n) F)
    (hf : (MvPolynomial.reduceModField (Fintype.card F) f).totalDegree ≤ D) :
    Function.sliceRank (fun x : Fin r → (Fin n → F) ↦ f.eval (Function.uncurry x)) ≤
      r * lowDegreeCount (Fintype.card F) n (D / r) :=
  sliceRank_eval_of_degree_lt_bound hr Fintype.card_pos id
    (MvPolynomial.reduceModField (Fintype.card F) f) hf
    (fun _ hd p ↦ MvPolynomial.mem_support_reduceModField_lt_card hd p)
    fun x ↦ (MvPolynomial.eval_reduceModField f (Function.uncurry x)).symm

/-- Degree-splitting slice-rank bound for multivariate polynomial evaluation over
`Fin r → Fin n → F` over any finite field `F`. -/
theorem sliceRank_eval_field_le {F : Type*} [Field F] [Fintype F]
    {r n D : ℕ} (hr : 1 ≤ r) (f : MvPolynomial (Fin r × Fin n) F)
    (hf : f.totalDegree ≤ D) :
    Function.sliceRank (fun x : Fin r → (Fin n → F) ↦ f.eval (Function.uncurry x)) ≤
      r * lowDegreeCount (Fintype.card F) n (D / r) :=
  sliceRank_eval_field_le_of_reduceModField hr f
    ((MvPolynomial.totalDegree_reduceModField_le (Fintype.card F) f).trans hf)

/-- Degree-splitting slice-rank bound on the multiplicative torus `Fin r → Fin n → Fˣ` from a
degree bound on `MvPolynomial.reduceModTorus (Fintype.card F) f`. -/
theorem sliceRank_eval_torus_le_of_reduceModTorus {F : Type*} [Field F] [Fintype F]
    {r n D : ℕ} (hr : 1 ≤ r) (f : MvPolynomial (Fin r × Fin n) F)
    (hf : (MvPolynomial.reduceModTorus (Fintype.card F) f).totalDegree ≤ D) :
    Function.sliceRank (fun x : Fin r → (Fin n → Fˣ) ↦ f.eval (fun p ↦ (x p.1 p.2 : F))) ≤
      r * lowDegreeCount (Fintype.card F - 1) n (D / r) :=
  sliceRank_eval_of_degree_lt_bound hr (Nat.le_sub_of_add_le' Fintype.one_lt_card) Units.val
    (MvPolynomial.reduceModTorus (Fintype.card F) f) hf
    (fun _ hd p ↦ MvPolynomial.mem_support_reduceModTorus_lt_card hd p)
    fun x ↦ (MvPolynomial.eval_reduceModTorus f fun p ↦ (x p.1 p.2).ne_zero).symm

/-- Degree-splitting slice-rank bound for multivariate polynomial evaluation on the multiplicative
torus `Fin r → Fin n → Fˣ` over any finite field `F`. -/
theorem sliceRank_eval_torus_le {F : Type*} [Field F] [Fintype F]
    {r n D : ℕ} (hr : 1 ≤ r) (f : MvPolynomial (Fin r × Fin n) F)
    (hf : f.totalDegree ≤ D) :
    Function.sliceRank (fun x : Fin r → (Fin n → Fˣ) ↦ f.eval (fun p ↦ (x p.1 p.2 : F))) ≤
      r * lowDegreeCount (Fintype.card F - 1) n (D / r) :=
  sliceRank_eval_torus_le_of_reduceModTorus hr f
    ((MvPolynomial.totalDegree_reduceModTorus_le (Fintype.card F) f).trans hf)

end DegreeSplitting

/-! ### 4. Concrete Witnesses -/

section Witnesses

/-- Concrete count witness: there are `3` tuples in `Fin 2 → Fin 3` with coordinate sum `≤ 1`. -/
theorem lowDegreeCount_three_two_one : lowDegreeCount 3 2 1 = 3 := by
  rw [lowDegreeCount_def]; decide

/-- Concrete strict-decay witness: `kappa 3 (2 / 3) < 3` (verified at `ρ = 27 / 64`). -/
theorem kappa_three_twoThirds_lt_three : kappa 3 (2 / 3 : ℝ) < 3 := by
  let ρ : ℝ := 27 / 64
  have hrpow : ρ ^ (-(2 / 3 : ℝ)) = 16 / 9 := by
    rw [show ρ = (3 / 4 : ℝ) ^ (3 : ℕ) by norm_num [ρ], ← Real.rpow_natCast (3 / 4 : ℝ) 3,
      ← Real.rpow_mul (by norm_num)]; norm_num
  have hval : (∑ j ∈ Finset.range 3, ρ ^ j) * ρ ^ (-(2 / 3 : ℝ)) = 6553 / 2304 := by
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one, hrpow]; norm_num [ρ]
  exact (kappa_le_of_mem_Ioo (ρ := ρ) ⟨by norm_num [ρ], by norm_num [ρ]⟩).trans_lt
    (by rw [hval]; norm_num)

/-- Concrete lower-bracket witness via `le_kappa_of_deriv_brackets`: `2 < kappa 3 (2 / 3)`. -/
theorem two_lt_kappa_three_twoThirds : (2 : ℝ) < kappa 3 (2 / 3 : ℝ) := by
  let ρ₁ : ℝ := 64 / 125; let ρ₂ : ℝ := 27 / 40
  have hrpow₁ : ρ₁ ^ (-(2 / 3 : ℝ)) = 25 / 16 := by
    rw [show ρ₁ = (4 / 5 : ℝ) ^ (3 : ℕ) by norm_num [ρ₁], ← Real.rpow_natCast (4 / 5 : ℝ) 3,
      ← Real.rpow_mul (by norm_num)]; norm_num
  have h₁ : ∑ j ∈ Finset.range 3, ((j : ℝ) - 2 / 3) * ρ₁ ^ j * ρ₁ ^ (-(2 / 3 : ℝ)) ≤ 0 := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, hrpow₁]
    norm_num [ρ₁]
  have h₂ : 0 ≤ ∑ j ∈ Finset.range 3, ((j : ℝ) - 2 / 3) * ρ₂ ^ j * ρ₂ ^ (-(2 / 3 : ℝ)) := by
    have hpoly : 0 ≤ ∑ j ∈ Finset.range 3, ((j : ℝ) - 2 / 3) * ρ₂ ^ j := by
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]; norm_num [ρ₂]
    rw [← Finset.sum_mul]
    exact mul_nonneg hpoly (Real.rpow_nonneg (by norm_num [ρ₂]) _)
  have hlow := le_kappa_of_deriv_brackets (by norm_num [ρ₁]) (by norm_num [ρ₁, ρ₂]) h₁ h₂
  have hlog : Real.log (ρ₂ / ρ₁) ≤ 1 :=
    (Real.log_le_sub_one_of_pos (by norm_num [ρ₁, ρ₂])).trans (by norm_num [ρ₁, ρ₂])
  have hm := mul_le_mul_of_nonpos_left hlog h₁
  have hnum : (2 : ℝ) < (∑ j ∈ Finset.range 3, ρ₁ ^ j) * ρ₁ ^ (-(2 / 3 : ℝ)) +
      (∑ j ∈ Finset.range 3, ((j : ℝ) - 2 / 3) * ρ₁ ^ j * ρ₁ ^ (-(2 / 3 : ℝ))) * 1 := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, hrpow₁]; norm_num [ρ₁]
  linarith

end Witnesses

end Tensor
