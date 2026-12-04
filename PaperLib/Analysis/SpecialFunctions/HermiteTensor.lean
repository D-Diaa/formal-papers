module

public import PaperLib.LinearAlgebra.StructuredTensor.Basic
public import PaperLib.NumericalAnalysis.Quadrature.GaussHermite
public import TauCeti.RingTheory.Polynomial.Hermite.Real

import Mathlib.MeasureTheory.Integral.Pi
import TauCeti.Analysis.SpecialFunctions.Hermite.Orthogonality
import TauCeti.RingTheory.Polynomial.Hermite.Derivative

/-!
# Multivariate Probabilists' Hermite Tensors

This module develops multivariate probabilists' Hermite tensors `CubicTensor.hermiteTensor m d ξ`
as order-`m`, dimension-`d` symmetric cubic tensors over an arbitrary commutative ring `R`,
defined via products of univariate probabilists' Hermite polynomials indexed by mode
multiplicities. All results hold under standard Lean axioms.

## Main declarations

* Definition & basic evaluation: `CubicTensor.hermiteTensor`, `CubicTensor.hermiteTensor_def`,
  `CubicTensor.hermiteTensor_apply`.
* Symmetry, sign parity & three-term recurrence: `CubicTensor.isSymmetric_hermiteTensor`,
  `CubicTensor.hermiteTensor_neg`, `CubicTensor.hermiteTensor_recur`.
* Low-order explicit evaluations: `CubicTensor.hermiteTensor_zero`,
  `CubicTensor.hermiteTensor_one`, `CubicTensor.hermiteTensor_two`,
  `CubicTensor.hermiteTensor_three`.
* Multivariate translation identity: `CubicTensor.hermiteTensor_add`.
* Standard Gaussian orthogonality: `CubicTensor.integral_hermiteTensor_mul_pi_gaussianReal`,
  `CubicTensor.integral_hermiteTensor_same_rank`,
  `CubicTensor.integral_hermiteTensor_eq_zero_of_pos`.
* Tensor-product Gauss–Hermite quadrature exactness:
  `CubicTensor.tensorGaussHermiteEval_hermiteTensor_mul_of_mode_lt`,
  `CubicTensor.tensorGaussHermiteEval_hermiteTensor_mul`.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory
open scoped Polynomial

namespace CubicTensor

/-! ### 1. Definition and basic evaluation API -/

/-- The order-`m`, dimension-`d` multivariate probabilists' Hermite tensor evaluated at
`ξ : Fin d → R`, defined entrywise on `idx : Fin m → Fin d` as the product over coordinates
`i : Fin d` of `Polynomial.hermite (countModeIdx idx i)` evaluated at `ξ i`. -/
def hermiteTensor (m d : ℕ) {R : Type*} [CommRing R] (ξ : Fin d → R) : CubicTensor m d R :=
  fun idx ↦ ∏ i : Fin d, Polynomial.aeval (ξ i) (Polynomial.hermite (countModeIdx idx i))

theorem hermiteTensor_def (m d : ℕ) {R : Type*} [CommRing R] (ξ : Fin d → R) :
    hermiteTensor m d ξ =
      fun idx ↦ ∏ i : Fin d, Polynomial.aeval (ξ i) (Polynomial.hermite (countModeIdx idx i)) :=
  rfl

@[simp, grind =] theorem hermiteTensor_apply (m d : ℕ) {R : Type*} [CommRing R]
    (ξ : Fin d → R) (idx : Fin m → Fin d) :
    hermiteTensor m d ξ idx =
      ∏ i : Fin d, Polynomial.aeval (ξ i) (Polynomial.hermite (countModeIdx idx i)) :=
  rfl

/-! ### 2. Private combinatorial helpers on `countModeIdx` -/

private lemma sum_countModeIdx {m d : ℕ} (idx : Fin m → Fin d) :
    ∑ i : Fin d, countModeIdx idx i = m := by
  simp only [countModeIdx_def]
  rw [Finset.sum_comm]
  simp

private lemma countModeIdx_le_order {m d : ℕ} (idx : Fin m → Fin d) (i : Fin d) :
    countModeIdx idx i ≤ m :=
  calc countModeIdx idx i
      ≤ ∑ j : Fin d, countModeIdx idx j :=
        Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
    _ = m := sum_countModeIdx idx

private lemma countModeIdx_cons {m d : ℕ} (i₀ : Fin d) (idx : Fin m → Fin d) (i : Fin d) :
    countModeIdx (Fin.cons i₀ idx) i = (if i₀ = i then 1 else 0) + countModeIdx idx i := by
  simp only [countModeIdx_def, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]

private lemma countModeIdx_insertNth {m d : ℕ} (r : Fin (m + 1)) (a : Fin d)
    (idx : Fin m → Fin d) (i : Fin d) :
    countModeIdx (r.insertNth a idx) i = (if a = i then 1 else 0) + countModeIdx idx i := by
  simp only [countModeIdx_def, Fin.sum_univ_succAbove _ r, Fin.insertNth_apply_same,
    Fin.insertNth_apply_succAbove]

private lemma countModeIdx_eq_succ_removeNth {m d : ℕ} (r : Fin (m + 1))
    (idx : Fin (m + 1) → Fin d) (i : Fin d) :
    countModeIdx idx i = (if idx r = i then 1 else 0) + countModeIdx (r.removeNth idx) i := by
  have hrep : r.insertNth (idx r) (r.removeNth idx) = idx := by
    funext j
    refine Fin.succAboveCases r ?_ (fun k ↦ ?_) j
    · exact Fin.insertNth_apply_same r (idx r) (r.removeNth idx)
    · rw [Fin.insertNth_apply_succAbove]
      rfl
  conv_lhs => rw [← hrep]
  exact countModeIdx_insertNth r (idx r) (r.removeNth idx) i

private lemma countModeIdx_eq_card_filter {m d : ℕ} (idx : Fin m → Fin d) (i : Fin d) :
    countModeIdx idx i = (Finset.univ.filter fun r : Fin m ↦ idx r = i).card := by
  rw [countModeIdx_def, Finset.card_filter]

private lemma countModeIdx_comp_orderEmbOfFin {m d : ℕ} (idx : Fin m → Fin d)
    (S : Finset (Fin m)) (i : Fin d) :
    countModeIdx (idx ∘ S.orderEmbOfFin rfl) i =
      (S ∩ Finset.univ.filter fun r : Fin m ↦ idx r = i).card := by
  rw [countModeIdx_def]
  simp only [Function.comp_apply]
  have hsum : (∑ j : Fin S.card, if idx (S.orderEmbOfFin rfl j) = i then 1 else 0) =
      ∑ r ∈ S, if idx r = i then 1 else 0 := by
    refine Finset.sum_bij (fun (j : Fin S.card) _ ↦ S.orderEmbOfFin rfl j)
      (fun j _ ↦ Finset.orderEmbOfFin_mem S rfl j)
      (fun a _ b _ h ↦ (S.orderEmbOfFin rfl).injective h)
      (fun r hr ↦ ?_) (fun _ _ ↦ rfl)
    refine ⟨(S.orderIsoOfFin rfl).symm ⟨r, hr⟩, Finset.mem_univ _, ?_⟩
    exact congrArg Subtype.val ((S.orderIsoOfFin rfl).apply_symm_apply ⟨r, hr⟩)
  rw [hsum, ← Finset.sum_filter, Finset.card_eq_sum_ones]
  congr 1
  ext r
  simp

/-! ### 3. Index symmetry, sign parity, and three-term tensor recurrence -/

/-- The multivariate Hermite tensor `hermiteTensor m d ξ` is invariant under every permutation of
its `m` tensor modes. -/
theorem isSymmetric_hermiteTensor (m d : ℕ) {R : Type*} [CommRing R] (ξ : Fin d → R) :
    (hermiteTensor m d ξ).IsSymmetric := by
  intro π idx
  simp only [hermiteTensor_apply, countModeIdx_comp_perm]

/-- Parity under sign reflection:
`hermiteTensor m d (-ξ) idx = (-1)^m * hermiteTensor m d ξ idx`. -/
theorem hermiteTensor_neg (m d : ℕ) {R : Type*} [CommRing R] (ξ : Fin d → R)
    (idx : Fin m → Fin d) :
    hermiteTensor m d (-ξ) idx = (-1 : R) ^ m * hermiteTensor m d ξ idx := by
  simp only [hermiteTensor_apply, Pi.neg_apply, Polynomial.hermite_aeval_neg]
  rw [Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum Finset.univ (fun i ↦ countModeIdx idx i) (-1 : R),
    sum_countModeIdx]

/-- **Three-term tensor recurrence** (Grad's recurrence): expanding `ξ i₀ * hermiteTensor (m + 1)`
into `hermiteTensor (m + 2) d ξ (Fin.cons i₀ idx)` plus lower-order contractions. -/
theorem hermiteTensor_recur (m d : ℕ) {R : Type*} [CommRing R] (ξ : Fin d → R)
    (i₀ : Fin d) (idx : Fin (m + 1) → Fin d) :
    ξ i₀ * hermiteTensor (m + 1) d ξ idx =
      hermiteTensor (m + 2) d ξ (Fin.cons i₀ idx) +
        ∑ r : Fin (m + 1), (if i₀ = idx r then 1 else 0) *
          hermiteTensor m d ξ (r.removeNth idx) := by
  set k : ℕ := countModeIdx idx i₀
  set rest : R := ∏ i ∈ Finset.univ.erase i₀,
    Polynomial.aeval (ξ i) (Polynomial.hermite (countModeIdx idx i))
  have hlhs : hermiteTensor (m + 1) d ξ idx =
      Polynomial.aeval (ξ i₀) (Polynomial.hermite k) * rest := by
    rw [hermiteTensor_apply,
      ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀)]
  have hcons : hermiteTensor (m + 2) d ξ (Fin.cons i₀ idx) =
      Polynomial.aeval (ξ i₀) (Polynomial.hermite (k + 1)) * rest := by
    rw [hermiteTensor_apply,
      ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀)]
    have h0 : countModeIdx (Fin.cons i₀ idx) i₀ = k + 1 := by
      simp only [countModeIdx_cons, ↓reduceIte]
      omega
    have hrest : (∏ i ∈ Finset.univ.erase i₀,
          Polynomial.aeval (ξ i) (Polynomial.hermite (countModeIdx (Fin.cons i₀ idx) i))) =
        rest := by
      refine Finset.prod_congr rfl fun i hi ↦ ?_
      have hne : i₀ ≠ i := (Finset.ne_of_mem_erase hi).symm
      rw [countModeIdx_cons, ite_eq_right_iff.mpr (fun h ↦ absurd h hne), zero_add]
    rw [h0, hrest]
  have hrem (r : Fin (m + 1)) :
      (if i₀ = idx r then (1 : R) else 0) * hermiteTensor m d ξ (r.removeNth idx) =
        ((if i₀ = idx r then (1 : R) else 0) *
          Polynomial.aeval (ξ i₀) (Polynomial.hermite (k - 1))) * rest := by
    by_cases hr : i₀ = idx r
    · simp only [hr, ↓reduceIte, one_mul]
      rw [hermiteTensor_apply,
        ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ (idx r))]
      have h0 : countModeIdx (r.removeNth idx) (idx r) = k - 1 := by
        have hsucc := countModeIdx_eq_succ_removeNth r idx (idx r)
        simp only [↓reduceIte, ← hr] at hsucc
        change k = 1 + countModeIdx (r.removeNth idx) i₀ at hsucc
        rw [← hr]
        omega
      have hrest : (∏ i ∈ Finset.univ.erase (idx r),
            Polynomial.aeval (ξ i) (Polynomial.hermite (countModeIdx (r.removeNth idx) i))) =
          rest := by
        rw [← hr]
        refine Finset.prod_congr rfl fun i hi ↦ ?_
        have hne : idx r ≠ i := by
          rw [← hr]
          exact (Finset.ne_of_mem_erase hi).symm
        have hsucc := countModeIdx_eq_succ_removeNth r idx i
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hne), zero_add] at hsucc
        rw [← hsucc]
      rw [h0, hrest, ← hr]
    · simp [hr]
  have hsum : (∑ r : Fin (m + 1),
        (if i₀ = idx r then (1 : R) else 0) * hermiteTensor m d ξ (r.removeNth idx)) =
      ((k : R) * Polynomial.aeval (ξ i₀) (Polynomial.hermite (k - 1))) * rest := by
    simp_rw [hrem, ← Finset.sum_mul]
    congr 1
    have hk_eq : (∑ r : Fin (m + 1), if i₀ = idx r then (1 : R) else 0) = (k : R) := by
      have hnat : k = ∑ r : Fin (m + 1), if i₀ = idx r then 1 else 0 := by
        simp only [k, countModeIdx_def, eq_comm]
      rw [hnat, Nat.cast_sum]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      split_ifs <;> simp
    rw [hk_eq]
  rw [hlhs, hcons, hsum, ← mul_assoc, ← add_mul]
  congr 1
  cases k with
  | zero =>
    simp [Polynomial.hermite_zero]
  | succ k' =>
    have h2 := congrArg (Polynomial.aeval (ξ i₀)) (Polynomial.hermite_add_two k')
    simp only [map_sub, map_mul, Polynomial.aeval_X, nsmul_eq_mul, map_natCast] at h2
    rw [Nat.add_sub_cancel]
    linear_combination -h2

/-! ### 4. Low-order explicit evaluations (`m = 0, 1, 2, 3`) -/

/-- Order-`0` multivariate Hermite tensor is identically `1`. -/
theorem hermiteTensor_zero (d : ℕ) {R : Type*} [CommRing R] (ξ : Fin d → R)
    (idx : Fin 0 → Fin d) :
    hermiteTensor 0 d ξ idx = 1 := by
  have h0 (i : Fin d) : countModeIdx idx i = 0 := by simp [countModeIdx_def]
  simp [hermiteTensor_apply, h0, Polynomial.hermite_zero]

/-- Order-`1` multivariate Hermite tensor evaluates to the coordinate `ξ (idx 0)`. -/
theorem hermiteTensor_one (d : ℕ) {R : Type*} [CommRing R] (ξ : Fin d → R)
    (idx : Fin 1 → Fin d) :
    hermiteTensor 1 d ξ idx = ξ (idx 0) := by
  rw [hermiteTensor_apply, Finset.prod_eq_single (idx 0)]
  · have h0 : countModeIdx idx (idx 0) = 1 := by
      rw [countModeIdx_def, Fin.sum_univ_one]
      simp
    simp [h0]
  · intro i _ hne
    have h0 : countModeIdx idx i = 0 := by
      rw [countModeIdx_def, Fin.sum_univ_one]
      simp [hne.symm]
    simp [h0, Polynomial.hermite_zero]
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- Order-`2` multivariate Hermite tensor evaluates to
`ξ (idx 0) * ξ (idx 1) - δ_{idx 0, idx 1}`. -/
theorem hermiteTensor_two (d : ℕ) {R : Type*} [CommRing R] (ξ : Fin d → R)
    (idx : Fin 2 → Fin d) :
    hermiteTensor 2 d ξ idx =
      ξ (idx 0) * ξ (idx 1) - (if idx 0 = idx 1 then 1 else 0) := by
  have hh2 (x : R) : Polynomial.aeval x (Polynomial.hermite 2) = x * x - 1 := by
    simp [Polynomial.hermite_zero]
  by_cases h01 : idx 0 = idx 1
  · simp only [h01, ↓reduceIte]
    rw [hermiteTensor_apply, Finset.prod_eq_single (idx 1)]
    · have hc : countModeIdx idx (idx 1) = 2 := by
        rw [countModeIdx_def, Fin.sum_univ_two]
        simp [h01]
      rw [hc, hh2]
    · intro i _ hne
      have hc : countModeIdx idx i = 0 := by
        rw [countModeIdx_def, Fin.sum_univ_two]
        simp [h01, hne.symm]
      simp [hc, Polynomial.hermite_zero]
    · intro h
      exact absurd (Finset.mem_univ _) h
  · simp only [h01, ↓reduceIte, sub_zero]
    rw [hermiteTensor_apply,
      ← Finset.prod_subset (Finset.subset_univ ({idx 0, idx 1} : Finset (Fin d)))
        (fun i _ hi ↦ by
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
          have hc : countModeIdx idx i = 0 := by
            rw [countModeIdx_def, Fin.sum_univ_two,
              ite_eq_right_iff.mpr (fun e ↦ absurd e.symm hi.1),
              ite_eq_right_iff.mpr (fun e ↦ absurd e.symm hi.2)]
          simp [hc, Polynomial.hermite_zero]),
      Finset.prod_pair h01]
    have hc0 : countModeIdx idx (idx 0) = 1 := by
      rw [countModeIdx_def, Fin.sum_univ_two]
      simp [Ne.symm h01]
    have hc1 : countModeIdx idx (idx 1) = 1 := by
      rw [countModeIdx_def, Fin.sum_univ_two]
      simp [h01]
    simp [hc0, hc1]

/-- Order-`3` multivariate Hermite tensor explicit formula. -/
theorem hermiteTensor_three (d : ℕ) {R : Type*} [CommRing R] (ξ : Fin d → R)
    (idx : Fin 3 → Fin d) :
    hermiteTensor 3 d ξ idx =
      ξ (idx 0) * ξ (idx 1) * ξ (idx 2) -
        (ξ (idx 0) * (if idx 1 = idx 2 then 1 else 0) +
          ξ (idx 1) * (if idx 0 = idx 2 then 1 else 0) +
          ξ (idx 2) * (if idx 0 = idx 1 then 1 else 0)) := by
  have hrec := hermiteTensor_recur 1 d ξ (idx 0) (Fin.tail idx)
  have hcons : Fin.cons (idx 0) (Fin.tail idx) = idx := Fin.cons_self_tail idx
  rw [hcons, Fin.sum_univ_two] at hrec
  have ht0 : (Fin.tail idx) 0 = idx 1 := rfl
  have ht1 : (Fin.tail idx) 1 = idx 2 := rfl
  have hrem0 : hermiteTensor 1 d ξ ((0 : Fin 2).removeNth (Fin.tail idx)) = ξ (idx 2) := by
    rw [hermiteTensor_one]
    rfl
  have hrem1 : hermiteTensor 1 d ξ ((1 : Fin 2).removeNth (Fin.tail idx)) = ξ (idx 1) := by
    rw [hermiteTensor_one]
    rfl
  rw [hermiteTensor_two, ht0, ht1, hrem0, hrem1] at hrec
  linear_combination -hrec

/-! ### 5. Multivariate translation / binomial addition identity -/

private lemma hermite_comp_X_add_C {R : Type*} [CommRing R] (n : ℕ) (y : R) :
    ((Polynomial.hermite n).map (Int.castRingHom R)).comp (Polynomial.X + Polynomial.C y) =
      ∑ k ∈ Finset.range (n + 1),
        Polynomial.C ((n.choose k : R) * y ^ (n - k)) *
          (Polynomial.hermite k).map (Int.castRingHom R) := by
  induction n with
  | zero =>
    simp [Polynomial.hermite_zero]
  | succ n ih =>
    have hshift :
        ((Polynomial.hermite (n + 1)).map (Int.castRingHom R)).comp
          (Polynomial.X + Polynomial.C y) =
        (Polynomial.X + Polynomial.C y) *
          (((Polynomial.hermite n).map (Int.castRingHom R)).comp
            (Polynomial.X + Polynomial.C y)) -
          (((Polynomial.hermite n).map (Int.castRingHom R)).comp
            (Polynomial.X + Polynomial.C y)).derivative := by
      rw [Polynomial.hermite_succ, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_X,
        Polynomial.sub_comp, Polynomial.mul_comp, Polynomial.X_comp, Polynomial.derivative_comp,
        Polynomial.derivative_add, Polynomial.derivative_X, Polynomial.derivative_C, add_zero,
        Polynomial.derivative_map, one_mul]
    rw [hshift, ih, Finset.mul_sum, Polynomial.derivative_sum, ← Finset.sum_sub_distrib]
    have hterm (k : ℕ) :
        (Polynomial.X + Polynomial.C y) *
            (Polynomial.C ((n.choose k : R) * y ^ (n - k)) *
              (Polynomial.hermite k).map (Int.castRingHom R)) -
          (Polynomial.C ((n.choose k : R) * y ^ (n - k)) *
            (Polynomial.hermite k).map (Int.castRingHom R)).derivative =
        Polynomial.C ((n.choose k : R) * y ^ (n - k)) *
            (Polynomial.hermite (k + 1)).map (Int.castRingHom R) +
          Polynomial.C ((n.choose k : R) * y ^ (n + 1 - k)) *
            (Polynomial.hermite k).map (Int.castRingHom R) := by
      rw [Polynomial.derivative_C_mul, Polynomial.hermite_succ, Polynomial.map_sub,
        Polynomial.map_mul, Polynomial.map_X, Polynomial.derivative_map]
      by_cases hkn : k ≤ n
      · have hpow : y ^ (n + 1 - k) = y ^ (n - k) * y := by
          rw [show n + 1 - k = (n - k) + 1 by omega, pow_succ]
        rw [hpow]
        simp only [Polynomial.C_mul]
        ring
      · have hch : n.choose k = 0 := Nat.choose_eq_zero_of_lt (by omega)
        simp [hch]
    simp_rw [hterm, Finset.sum_add_distrib]
    rw [Finset.sum_range_succ, Nat.choose_self, Nat.cast_one, one_mul, Nat.sub_self, pow_zero,
      map_one, one_mul, add_right_comm]
    have hrhs : (∑ k ∈ Finset.range (n + 1 + 1),
          Polynomial.C (((n + 1).choose k : R) * y ^ (n + 1 - k)) *
            (Polynomial.hermite k).map (Int.castRingHom R)) =
        (Polynomial.hermite (n + 1)).map (Int.castRingHom R) +
          (Polynomial.C (y ^ (n + 1)) * (Polynomial.hermite 0).map (Int.castRingHom R) +
            ∑ k ∈ Finset.range n,
              Polynomial.C (((n + 1).choose (k + 1) : R) * y ^ (n - k)) *
                (Polynomial.hermite (k + 1)).map (Int.castRingHom R)) := by
      rw [Finset.sum_range_succ, Nat.choose_self, Nat.cast_one, one_mul, Nat.sub_self, pow_zero,
        map_one, one_mul, add_comm, Finset.sum_range_succ', Nat.choose_zero_right, Nat.cast_one,
        one_mul, Nat.sub_zero, add_comm (∑ k ∈ Finset.range n, _)]
      simp only [Nat.add_sub_add_right]
    rw [hrhs, Finset.sum_range_succ', Nat.choose_zero_right, Nat.cast_one, one_mul, Nat.sub_zero,
      ← add_assoc (∑ k ∈ Finset.range n, _), ← Finset.sum_add_distrib,
      add_comm (∑ k ∈ Finset.range n, _), add_comm]
    refine congrArg ((Polynomial.hermite (n + 1)).map (Int.castRingHom R) + ·) ?_
    congr 1
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [Nat.choose_succ_succ, Nat.cast_add, add_mul, map_add, Nat.add_sub_add_right]

private lemma aeval_hermite_add {R : Type*} [CommRing R] (n : ℕ) (x y : R) :
    Polynomial.aeval (x + y) (Polynomial.hermite n) =
      ∑ k ∈ Finset.range (n + 1),
        (n.choose k : R) * Polynomial.aeval x (Polynomial.hermite k) * y ^ (n - k) := by
  have hev := congrArg (Polynomial.eval x) (hermite_comp_X_add_C n y)
  simp only [Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C,
    Polynomial.eval_finsetSum, Polynomial.eval_mul] at hev
  have haeval (m : ℕ) (z : R) :
      ((Polynomial.hermite m).map (Int.castRingHom R)).eval z =
        Polynomial.aeval z (Polynomial.hermite m) := by
    rw [Polynomial.aeval_def, Polynomial.eval_map]
    rfl
  rw [haeval] at hev
  rw [hev]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [haeval]
  ring

private lemma sum_powerset_hermite {m : ℕ} {R : Type*} [CommRing R]
    (F : Finset (Fin m)) (x y : R) :
    ∑ T ∈ F.powerset, Polynomial.aeval x (Polynomial.hermite T.card) * y ^ (F.card - T.card) =
      ∑ k ∈ Finset.range (F.card + 1),
        (F.card.choose k : R) * Polynomial.aeval x (Polynomial.hermite k) * y ^ (F.card - k) := by
  rw [← Finset.sum_fiberwise_of_maps_to
    (g := fun T : Finset (Fin m) ↦ T.card)
    (t := Finset.range (F.card + 1))
    (fun T hT ↦ Finset.mem_range.mpr
      (Nat.lt_succ_of_le (Finset.card_le_card (Finset.mem_powerset.mp hT))))]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← Finset.powersetCard_eq_filter]
  have hconst : ∀ T ∈ F.powersetCard k,
      Polynomial.aeval x (Polynomial.hermite T.card) * y ^ (F.card - T.card) =
        Polynomial.aeval x (Polynomial.hermite k) * y ^ (F.card - k) := fun T hT ↦ by
    rw [(Finset.mem_powersetCard.mp hT).2]
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, Finset.card_powersetCard, nsmul_eq_mul]
  ring

private def finsetPartitionEquiv {m d : ℕ} (idx : Fin m → Fin d) :
    Finset (Fin m) ≃
      ((i : Fin d) → (Finset.univ.filter fun r : Fin m ↦ idx r = i).powerset) where
  toFun S i := ⟨S ∩ Finset.univ.filter (fun r : Fin m ↦ idx r = i),
    Finset.mem_powerset.mpr Finset.inter_subset_right⟩
  invFun T := Finset.univ.biUnion fun i ↦ (T i).1
  left_inv S := by
    ext r
    simp
  right_inv T := by
    ext i r
    simp only [Finset.mem_inter, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter]
    refine ⟨fun ⟨⟨j, hrj⟩, hri⟩ ↦ ?_, fun hri ↦ ⟨⟨i, hri⟩, ?_⟩⟩
    · have hrj' := (Finset.mem_filter.mp (Finset.mem_powerset.mp (T j).2 hrj)).2
      have hij : j = i := hrj'.symm.trans hri
      subst hij
      exact hrj
    · exact (Finset.mem_filter.mp (Finset.mem_powerset.mp (T i).2 hri)).2

/-- **Multivariate binomial translation identity**: expanding `hermiteTensor m d (ξ + u) idx`
over all subsets `S : Finset (Fin m)` of modes. -/
theorem hermiteTensor_add (m d : ℕ) {R : Type*} [CommRing R] (ξ u : Fin d → R)
    (idx : Fin m → Fin d) :
    hermiteTensor m d (ξ + u) idx =
      ∑ S : Finset (Fin m),
        hermiteTensor S.card d ξ (idx ∘ S.orderEmbOfFin rfl) * ∏ r ∈ Sᶜ, u (idx r) := by
  let F : Fin d → Finset (Fin m) := fun i ↦ Finset.univ.filter fun r : Fin m ↦ idx r = i
  have hprod : hermiteTensor m d (ξ + u) idx =
      ∏ i : Fin d, ∑ T : (F i).powerset,
        Polynomial.aeval (ξ i) (Polynomial.hermite T.1.card) * u i ^ ((F i).card - T.1.card) := by
    rw [hermiteTensor_apply]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [Pi.add_apply, aeval_hermite_add, countModeIdx_eq_card_filter, ← sum_powerset_hermite]
    exact (Finset.sum_coe_sort (F i).powerset
      (fun T ↦ Polynomial.aeval (ξ i) (Polynomial.hermite T.card) *
        u i ^ ((F i).card - T.card))).symm
  rw [hprod,
    Fintype.prod_sum (fun (i : Fin d) (T : (F i).powerset) ↦
      Polynomial.aeval (ξ i) (Polynomial.hermite T.1.card) * u i ^ ((F i).card - T.1.card)),
    ← (finsetPartitionEquiv idx).sum_comp]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  rw [Finset.prod_mul_distrib, hermiteTensor_apply]
  congr 1
  · refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [countModeIdx_comp_orderEmbOfFin]
    rfl
  · have hcompl : Sᶜ = Finset.univ.biUnion (fun i : Fin d ↦ Sᶜ ∩ F i) := by
      ext r
      simp [F]
    have hdisj : ((Finset.univ : Finset (Fin d)) : Set (Fin d)).PairwiseDisjoint
        (fun i ↦ Sᶜ ∩ F i) := by
      intro i _ j _ hij
      rw [Function.onFun, Finset.disjoint_left]
      intro r hri hrj
      have hi : idx r = i := (Finset.mem_filter.mp (Finset.mem_inter.mp hri).2).2
      have hj : idx r = j := (Finset.mem_filter.mp (Finset.mem_inter.mp hrj).2).2
      exact hij (hi.symm.trans hj)
    rw [hcompl, Finset.prod_biUnion hdisj]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    have hterm : ∀ r ∈ Sᶜ ∩ F i, u (idx r) = u i := fun r hr ↦ by
      rw [(Finset.mem_filter.mp (Finset.mem_inter.mp hr).2).2]
    rw [Finset.prod_congr rfl hterm, Finset.prod_const]
    congr 1
    have hcard_inter : (S ∩ F i).card + (Sᶜ ∩ F i).card = (F i).card := by
      rw [← Finset.card_union_of_disjoint]
      · congr 1
        ext r
        simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_compl]
        tauto
      · rw [Finset.disjoint_left]
        intro r hr1 hr2
        exact (Finset.mem_compl.mp (Finset.mem_inter.mp hr2).1) (Finset.mem_inter.mp hr1).1
    have hle : (S ∩ F i).card ≤ (F i).card := Finset.card_le_card Finset.inter_subset_right
    change (F i).card - (S ∩ F i).card = (Sᶜ ∩ F i).card
    omega

/-! ### 6. Multivariate standard Gaussian orthogonality -/

private lemma sum_perm_prod_ite_eq {n d : ℕ} (idx jdx : Fin n → Fin d) :
    (∑ σ : Equiv.Perm (Fin n), ∏ r : Fin n, if idx r = jdx (σ r) then (1 : ℝ) else 0) =
      if ∀ i : Fin d, countModeIdx idx i = countModeIdx jdx i then
        ∏ i : Fin d, ((countModeIdx jdx i).factorial : ℝ)
      else 0 := by
  have hterm (σ : Equiv.Perm (Fin n)) :
      (∏ r : Fin n, if idx r = jdx (σ r) then (1 : ℝ) else 0) =
        if jdx ∘ σ = idx then (1 : ℝ) else 0 := by
    by_cases h : jdx ∘ σ = idx
    · rw [ite_eq_left_iff.mpr fun h' ↦ absurd h h']
      refine Finset.prod_eq_one fun r _ ↦ ?_
      have hr : idx r = jdx (σ r) := (congrFun h r).symm
      rw [ite_eq_left_iff.mpr fun h' ↦ absurd hr h']
    · rw [ite_eq_right_iff.mpr fun h' ↦ absurd h' h]
      have hex : ∃ r : Fin n, idx r ≠ jdx (σ r) := by
        by_contra hall
        push Not at hall
        exact h (funext fun r ↦ (hall r).symm)
      obtain ⟨r, hr⟩ := hex
      exact Finset.prod_eq_zero (Finset.mem_univ r) (by simp only [hr, ↓reduceIte])
  have hsymm (g : Fin n → Fin d) (r : Fin n) :
      (Equiv.sigmaFiberEquiv g).symm r = ⟨g r, ⟨r, rfl⟩⟩ :=
    (Equiv.sigmaFiberEquiv g).symm_apply_apply ⟨g r, ⟨r, rfl⟩⟩
  simp_rw [hterm, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  by_cases hcount : ∀ i : Fin d, countModeIdx idx i = countModeIdx jdx i
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hcount h]
    have hfiber_card (i : Fin d) :
        Fintype.card { r : Fin n // idx r = i } = Fintype.card { r : Fin n // jdx r = i } := by
      simp only [Fintype.card_subtype, ← countModeIdx_eq_card_filter]
      exact hcount i
    have he_ex (i : Fin d) :
        Nonempty ({ r : Fin n // idx r = i } ≃ { r : Fin n // jdx r = i }) :=
      ⟨Fintype.equivOfCardEq (hfiber_card i)⟩
    let e : ∀ i : Fin d, { r : Fin n // idx r = i } ≃ { r : Fin n // jdx r = i } :=
      fun i ↦ Classical.choice (he_ex i)
    let σ₀ : Equiv.Perm (Fin n) :=
      (Equiv.sigmaFiberEquiv idx).symm.trans
        ((Equiv.sigmaCongrRight e).trans (Equiv.sigmaFiberEquiv jdx))
    have hσ₀ : jdx ∘ σ₀ = idx := by
      funext r
      simp only [Function.comp_apply, σ₀, Equiv.trans_apply, hsymm,
        Equiv.sigmaCongrRight_apply, Equiv.sigmaFiberEquiv_apply]
      exact (e (idx r) ⟨r, rfl⟩).2
    let eShift : { σ : Equiv.Perm (Fin n) // jdx ∘ σ = idx } ≃
        { τ : Equiv.Perm (Fin n) // jdx ∘ τ = jdx } :=
      { toFun := fun σ ↦ ⟨σ.1 * σ₀⁻¹, by
          funext r
          have h1 : jdx (σ.1 (σ₀⁻¹ r)) = idx (σ₀⁻¹ r) := congrFun σ.2 (σ₀⁻¹ r)
          have h2 : jdx (σ₀ (σ₀.symm r)) = idx (σ₀⁻¹ r) := congrFun hσ₀ (σ₀⁻¹ r)
          rw [σ₀.apply_symm_apply] at h2
          exact h1.trans h2.symm⟩
        invFun := fun τ ↦ ⟨τ.1 * σ₀, by
          funext r
          have h1 : jdx (τ.1 (σ₀ r)) = jdx (σ₀ r) := congrFun τ.2 (σ₀ r)
          have h2 : jdx (σ₀ r) = idx r := congrFun hσ₀ r
          exact h1.trans h2⟩
        left_inv := fun σ ↦ by
          dsimp
          exact Subtype.ext (inv_mul_cancel_right σ.1 σ₀)
        right_inv := fun τ ↦ by
          dsimp
          exact Subtype.ext (mul_inv_cancel_right τ.1 σ₀) }
    let eFiber : { τ : Equiv.Perm (Fin n) // jdx ∘ τ = jdx } ≃
        ((i : Fin d) → Equiv.Perm { r : Fin n // jdx r = i }) :=
      { toFun := fun τ i ↦
          { toFun := fun x ↦ ⟨τ.1 x.1, by
              have h1 : jdx (τ.1 x.1) = jdx x.1 := congrFun τ.2 x.1
              exact h1.trans x.2⟩
            invFun := fun x ↦ ⟨τ.1.symm x.1, by
              have h1 : jdx (τ.1 (τ.1.symm x.1)) = jdx (τ.1.symm x.1) :=
                congrFun τ.2 (τ.1.symm x.1)
              rw [τ.1.apply_symm_apply] at h1
              exact h1.symm.trans x.2⟩
            left_inv := fun x ↦ Subtype.ext (τ.1.symm_apply_apply x.1)
            right_inv := fun x ↦ Subtype.ext (τ.1.apply_symm_apply x.1) }
        invFun := fun f ↦
          ⟨(Equiv.sigmaFiberEquiv jdx).symm.trans
              ((Equiv.sigmaCongrRight f).trans (Equiv.sigmaFiberEquiv jdx)), by
            funext r
            simp only [Function.comp_apply, Equiv.trans_apply, hsymm,
              Equiv.sigmaCongrRight_apply, Equiv.sigmaFiberEquiv_apply]
            exact (f (jdx r) ⟨r, rfl⟩).2⟩
        left_inv := fun τ ↦ by
          ext r
          simp [hsymm]
        right_inv := fun f ↦ by
          ext i x
          rcases x with ⟨r, rfl⟩
          simp [hsymm] }
    have hcard : (Finset.univ.filter fun σ : Equiv.Perm (Fin n) ↦ jdx ∘ σ = idx).card =
        ∏ i : Fin d, (countModeIdx jdx i).factorial := by
      rw [← Fintype.card_subtype, Fintype.card_congr (eShift.trans eFiber), Fintype.card_pi]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      rw [Fintype.card_perm, Fintype.card_subtype, ← countModeIdx_eq_card_filter]
    rw [hcard, Nat.cast_prod]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hcount]
    have hemp : (Finset.univ.filter fun σ : Equiv.Perm (Fin n) ↦ jdx ∘ σ = idx) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro σ _ hσ
      apply hcount
      intro i
      rw [← hσ, countModeIdx_comp_perm]
    simp [hemp]

/-- **Multivariate standard Gaussian orthogonality of Hermite tensors**:
under `Measure.pi (fun _ : Fin d ↦ gaussianReal 0 1)`, the inner product of
`hermiteTensor m d ξ idx` and `hermiteTensor n d ξ jdx` vanishes for `m ≠ n` and equals the
Wick contraction sum over permutations `σ : Equiv.Perm (Fin n)` for `m = n`. -/
theorem integral_hermiteTensor_mul_pi_gaussianReal (m n d : ℕ)
    (idx : Fin m → Fin d) (jdx : Fin n → Fin d) :
    (∫ ξ : Fin d → ℝ, hermiteTensor m d ξ idx * hermiteTensor n d ξ jdx
      ∂(MeasureTheory.Measure.pi fun _ : Fin d ↦ ProbabilityTheory.gaussianReal 0 1)) =
      if h : m = n then
        ∑ σ : Equiv.Perm (Fin n), ∏ r : Fin n, if idx (h ▸ r) = jdx (σ r) then (1 : ℝ) else 0
      else 0 := by
  have hfun : (fun ξ : Fin d → ℝ ↦ hermiteTensor m d ξ idx * hermiteTensor n d ξ jdx) =
      fun ξ ↦ ∏ i : Fin d,
        (Polynomial.aeval (ξ i) (Polynomial.hermite (countModeIdx idx i)) *
          Polynomial.aeval (ξ i) (Polynomial.hermite (countModeIdx jdx i))) := by
    ext ξ
    rw [hermiteTensor_apply, hermiteTensor_apply, Finset.prod_mul_distrib]
  rw [hfun,
    integral_fintype_prod_eq_prod
      (f := fun i (x : ℝ) ↦
        Polynomial.aeval x (Polynomial.hermite (countModeIdx idx i)) *
          Polynomial.aeval x (Polynomial.hermite (countModeIdx jdx i)))]
  have h1d (i : Fin d) :
      (∫ x : ℝ,
          Polynomial.aeval x (Polynomial.hermite (countModeIdx idx i)) *
            Polynomial.aeval x (Polynomial.hermite (countModeIdx jdx i))
          ∂(gaussianReal 0 1)) =
        if countModeIdx idx i = countModeIdx jdx i then
          ((countModeIdx jdx i).factorial : ℝ)
        else 0 :=
    TauCeti.integral_hermite_mul_hermite_gaussianReal (countModeIdx idx i) (countModeIdx jdx i)
  simp_rw [h1d]
  have hprod : (∏ i : Fin d,
        if countModeIdx idx i = countModeIdx jdx i then
          ((countModeIdx jdx i).factorial : ℝ)
        else 0) =
      if ∀ i : Fin d, countModeIdx idx i = countModeIdx jdx i then
        ∏ i : Fin d, ((countModeIdx jdx i).factorial : ℝ)
      else 0 := by
    by_cases h : ∀ i : Fin d, countModeIdx idx i = countModeIdx jdx i
    · rw [ite_eq_left_iff.mpr fun h' ↦ absurd h h']
      exact Finset.prod_congr rfl fun i _ ↦ by simp only [h i, ↓reduceIte]
    · rw [ite_eq_right_iff.mpr fun h' ↦ absurd h' h]
      push Not at h
      obtain ⟨i, hi⟩ := h
      exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp only [hi, ↓reduceIte])
  rw [hprod]
  by_cases hmn : m = n
  · subst hmn
    simp only [↓reduceDIte, sum_perm_prod_ite_eq]
  · simp only [hmn, ↓reduceDIte, ite_eq_right_iff]
    intro hall
    exfalso
    apply hmn
    calc m = ∑ i : Fin d, countModeIdx idx i := (sum_countModeIdx idx).symm
      _ = ∑ i : Fin d, countModeIdx jdx i := Finset.sum_congr rfl fun i _ ↦ hall i
      _ = n := sum_countModeIdx jdx

/-- Same-rank specialization of multivariate standard Gaussian orthogonality. -/
theorem integral_hermiteTensor_same_rank (n d : ℕ) (idx jdx : Fin n → Fin d) :
    (∫ ξ : Fin d → ℝ, hermiteTensor n d ξ idx * hermiteTensor n d ξ jdx
      ∂(MeasureTheory.Measure.pi fun _ : Fin d ↦ ProbabilityTheory.gaussianReal 0 1)) =
      ∑ σ : Equiv.Perm (Fin n), ∏ r : Fin n, if idx r = jdx (σ r) then (1 : ℝ) else 0 := by
  simp only [integral_hermiteTensor_mul_pi_gaussianReal, ↓reduceDIte]

/-- Every positive-order Hermite tensor has zero mean under the standard Gaussian measure. -/
theorem integral_hermiteTensor_eq_zero_of_pos {m : ℕ} (hm : 0 < m) (d : ℕ)
    (idx : Fin m → Fin d) :
    (∫ ξ : Fin d → ℝ, hermiteTensor m d ξ idx
      ∂(MeasureTheory.Measure.pi fun _ : Fin d ↦ ProbabilityTheory.gaussianReal 0 1)) = 0 := by
  have h := integral_hermiteTensor_mul_pi_gaussianReal m 0 d idx Fin.elim0
  simp only [hermiteTensor_zero, mul_one, hm.ne', ↓reduceDIte] at h
  exact h

/-! ### 7. Exact tensor-product Gauss–Hermite quadrature evaluation -/

private lemma aeval_X_eq_sum_monomial {d : ℕ} (i : Fin d) (u : ℝ[X]) :
    Polynomial.aeval (MvPolynomial.X i : MvPolynomial (Fin d) ℝ) u =
      ∑ c ∈ u.support, MvPolynomial.monomial (Finsupp.single i c) (u.coeff c) := by
  conv_lhs => rw [u.as_sum_support_C_mul_X_pow]
  rw [map_sum]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  rw [map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X, MvPolynomial.algebraMap_eq,
    MvPolynomial.C_mul_X_pow_eq_monomial]

private lemma degreeOf_aeval_X_of_ne {d : ℕ} {i k : Fin d} (hik : i ≠ k) (u : ℝ[X]) :
    (Polynomial.aeval (MvPolynomial.X i : MvPolynomial (Fin d) ℝ) u).degreeOf k = 0 := by
  rw [aeval_X_eq_sum_monomial]
  let f : ℕ → MvPolynomial (Fin d) ℝ :=
    fun c ↦ MvPolynomial.monomial (Finsupp.single i c) (u.coeff c)
  have hle : (∑ c ∈ u.support, f c).degreeOf k ≤ u.support.sup fun c ↦ (f c).degreeOf k :=
    MvPolynomial.degreeOf_sum_le k u.support f
  have hsup : (u.support.sup fun c ↦ (f c).degreeOf k) ≤ 0 :=
    Finset.sup_le fun c hc ↦ by
      rw [MvPolynomial.degreeOf_monomial_eq (Finsupp.single i c) k
        (Polynomial.mem_support_iff.mp hc), Finsupp.single_apply,
        ite_eq_right_iff.mpr fun h ↦ absurd h hik]
  exact Nat.eq_zero_of_le_zero (hle.trans hsup)

private lemma degreeOf_aeval_X_self_le {d : ℕ} (k : Fin d) (u : ℝ[X]) :
    (Polynomial.aeval (MvPolynomial.X k : MvPolynomial (Fin d) ℝ) u).degreeOf k ≤ u.natDegree := by
  rw [aeval_X_eq_sum_monomial]
  let f : ℕ → MvPolynomial (Fin d) ℝ :=
    fun c ↦ MvPolynomial.monomial (Finsupp.single k c) (u.coeff c)
  have hle : (∑ c ∈ u.support, f c).degreeOf k ≤ u.support.sup fun c ↦ (f c).degreeOf k :=
    MvPolynomial.degreeOf_sum_le k u.support f
  refine hle.trans (Finset.sup_le fun c hc ↦ ?_)
  rw [MvPolynomial.degreeOf_monomial_eq (Finsupp.single k c) k (Polynomial.mem_support_iff.mp hc),
    Finsupp.single_eq_same]
  exact Polynomial.le_natDegree_of_mem_supp c hc

/-- **Exact tensor Gauss–Hermite quadrature for products of Hermite tensors** (mode-degree form):
if `countModeIdx idx k + countModeIdx jdx k < 2 * N k` for every coordinate `k : Fin d`,
`Quadrature.tensorGaussHermiteEval N` integrates `hermiteTensor m d ξ idx * hermiteTensor n d ξ jdx`
exactly against `Measure.pi (fun _ : Fin d ↦ gaussianReal 0 1)`. -/
theorem tensorGaussHermiteEval_hermiteTensor_mul_of_mode_lt (m n d : ℕ)
    (idx : Fin m → Fin d) (jdx : Fin n → Fin d) {N : Fin d → ℕ}
    (hN : ∀ k : Fin d, countModeIdx idx k + countModeIdx jdx k < 2 * N k) :
    Quadrature.tensorGaussHermiteEval N
        (fun ξ : Fin d → ℝ ↦ hermiteTensor m d ξ idx * hermiteTensor n d ξ jdx) =
      ∫ ξ : Fin d → ℝ, hermiteTensor m d ξ idx * hermiteTensor n d ξ jdx
        ∂(MeasureTheory.Measure.pi fun _ : Fin d ↦ ProbabilityTheory.gaussianReal 0 1) := by
  let q : Fin d → ℝ[X] := fun i ↦
    ((Polynomial.hermite (countModeIdx idx i) *
      Polynomial.hermite (countModeIdx jdx i)).map (algebraMap ℤ ℝ))
  let p : MvPolynomial (Fin d) ℝ :=
    ∏ i : Fin d, Polynomial.aeval (MvPolynomial.X i) (q i)
  have heval : ∀ ξ : Fin d → ℝ,
      MvPolynomial.eval ξ p = hermiteTensor m d ξ idx * hermiteTensor n d ξ jdx := by
    intro ξ
    rw [hermiteTensor_apply, hermiteTensor_apply, ← Finset.prod_mul_distrib]
    change MvPolynomial.eval ξ (∏ i : Fin d, Polynomial.aeval (MvPolynomial.X i) (q i)) = _
    rw [map_prod]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    have h1 : (MvPolynomial.eval ξ) (Polynomial.aeval (MvPolynomial.X i) (q i)) =
        (q i).eval (ξ i) := by
      rw [Polynomial.aeval_def, Polynomial.hom_eval₂, MvPolynomial.eval_X]
      congr 1
      ext c
      simp [MvPolynomial.algebraMap_eq]
    rw [h1]
    change ((Polynomial.hermite (countModeIdx idx i) *
        Polynomial.hermite (countModeIdx jdx i)).map (algebraMap ℤ ℝ)).eval (ξ i) = _
    rw [Polynomial.eval_map, ← Polynomial.aeval_def, map_mul]
  have hp_deg : ∀ k : Fin d, p.degreeOf k < 2 * N k := by
    intro k
    have hprod_le : p.degreeOf k ≤
        ∑ i : Fin d,
          (Polynomial.aeval (MvPolynomial.X i : MvPolynomial (Fin d) ℝ) (q i)).degreeOf k :=
      MvPolynomial.degreeOf_prod_le k Finset.univ _
    have hsum_eq :
        (∑ i : Fin d,
          (Polynomial.aeval (MvPolynomial.X i : MvPolynomial (Fin d) ℝ) (q i)).degreeOf k) =
        (Polynomial.aeval (MvPolynomial.X k : MvPolynomial (Fin d) ℝ) (q k)).degreeOf k := by
      refine Finset.sum_eq_single k (fun i _ hik ↦ degreeOf_aeval_X_of_ne hik (q i)) ?_
      intro hk
      exact absurd (Finset.mem_univ k) hk
    have hq_deg : (q k).natDegree ≤ countModeIdx idx k + countModeIdx jdx k := by
      refine Polynomial.natDegree_map_le.trans (Polynomial.natDegree_mul_le.trans ?_)
      rw [Polynomial.natDegree_hermite, Polynomial.natDegree_hermite]
    have hlt := (hprod_le.trans (le_of_eq hsum_eq)).trans
      ((degreeOf_aeval_X_self_le k (q k)).trans hq_deg)
    exact hlt.trans_lt (hN k)
  have hN_pos : ∀ k : Fin d, 1 ≤ N k := fun k ↦ by
    have hk := hN k
    omega
  simp_rw [← heval]
  exact Quadrature.tensorGaussHermiteEval_mvPolynomial_eq_integral hN_pos hp_deg

/-- **Exact tensor Gauss–Hermite quadrature for products of Hermite tensors**:
if `m + n < 2 * N k` for every coordinate `k : Fin d`, `Quadrature.tensorGaussHermiteEval N`
integrates `hermiteTensor m d ξ idx * hermiteTensor n d ξ jdx` exactly against the standard
product Gaussian measure on `Fin d → ℝ`. -/
theorem tensorGaussHermiteEval_hermiteTensor_mul (m n d : ℕ)
    (idx : Fin m → Fin d) (jdx : Fin n → Fin d) {N : Fin d → ℕ}
    (hN : ∀ k : Fin d, m + n < 2 * N k) :
    Quadrature.tensorGaussHermiteEval N
        (fun ξ : Fin d → ℝ ↦ hermiteTensor m d ξ idx * hermiteTensor n d ξ jdx) =
      ∫ ξ : Fin d → ℝ, hermiteTensor m d ξ idx * hermiteTensor n d ξ jdx
        ∂(MeasureTheory.Measure.pi fun _ : Fin d ↦ ProbabilityTheory.gaussianReal 0 1) :=
  tensorGaussHermiteEval_hermiteTensor_mul_of_mode_lt m n d idx jdx fun k ↦
    (Nat.add_le_add (countModeIdx_le_order idx k) (countModeIdx_le_order jdx k)).trans_lt (hN k)

end CubicTensor
