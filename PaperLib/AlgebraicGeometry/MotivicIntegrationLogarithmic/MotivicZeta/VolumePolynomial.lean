module

public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Algebra.Polynomial.Eval.Defs

import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Ring.GeomSum

/-!
# Denef–Loeser Polynomials, Cyclotomic Pole Cancellation, and Batyrev Stringy Euler Formula

This module develops the polynomial and motivic-volume layer of logarithmic motivic integration
over any commutative ring `R` equipped with a unit Lefschetz motive `L : Rˣ` and a finite index
set `I` of simple normal crossings boundary components with divisor multiplicities `N : I → ℕ`
and logarithmic discrepancies `ν : I → ℕ`:

We define the universal Denef–Loeser denominator `Δ_{N, ν}(T)` and cleared numerator
`P_log(c, N, ν; T)` with unconditional degree bound `≤ ∑ i, N i`, introduce the cyclotomic
projective-tower sum `Φ_n(L)` and reduced logarithmic volume numerator `V_log(c, ν; L)`, prove
universal `(L - 1)`-pole cancellation identically over any commutative ring `R`, and deduce the
pure logarithmic smooth (`ν ≡ 1`), topological Euler (`L = 1`), and Batyrev stringy Euler
specializations.

## Main declarations

- `Polynomial.denefLoeserDenominator`, `Polynomial.denefLoeserDenominator_def`,
  `Polynomial.eval_zero_denefLoeserDenominator`, `Polynomial.denefLoeserNumerator`,
  `Polynomial.denefLoeserNumerator_def`, `Polynomial.denefLoeserNumerator_eq_sum`,
  `Polynomial.degree_denefLoeserNumerator_le`, `Polynomial.natDegree_denefLoeserNumerator_le`:
  universal denominator `Δ_{N, ν}(T)` and cleared numerator `P_log(c, N, ν; T)` with degree bound
  `≤ ∑ i, N i`.
- `Polynomial.cyclotomicTower`, `Polynomial.cyclotomicTower_def`,
  `Polynomial.cyclotomicTower_zero`, `Polynomial.cyclotomicTower_one`,
  `Polynomial.cyclotomicTower_succ`, `Polynomial.cyclotomicTower_eval_one`,
  `Polynomial.sub_one_mul_cyclotomicTower`: cyclotomic projective-tower sum `Φ_n(L)` and its
  `(L - 1)`-factorization.
- `Polynomial.reducedLogVolumeNumerator`, `Polynomial.reducedLogVolumeNumerator_def`,
  `Polynomial.reducedLogVolumeNumerator_eq_sum`, `Polynomial.prod_pow_sub_one_eq`,
  `Polynomial.rawLogVolumeNumerator_eq_pow_sub_one_mul_reduced`,
  `Polynomial.prod_cyclotomicTower_eq_one`, `Polynomial.reducedLogVolumeNumerator_of_eq_one`,
  `Polynomial.reducedLogVolumeNumerator_one`, `Polynomial.prod_cast_pos_ne_zero`,
  `Polynomial.batyrev_stringy_euler_eq`, `Polynomial.exists_reducedLogVolumeNumerator_ne_zero`:
  universal cyclotomic `(L - 1)`-pole cancellation, pure smooth specialization, Batyrev's stringy
  Euler formula, and concrete non-vacuity witness.
-/

@[expose] public section

namespace Polynomial

section DenefLoeserPolynomials

variable {R I : Type*} [CommRing R] [Fintype I]

/-- The **universal Denef–Loeser denominator polynomial**
`Δ_{N, ν}(T) = ∏ i : I, (1 - (L⁻¹)^{ν_i} T^{N_i})` in `R[X]`. -/
noncomputable def denefLoeserDenominator (L : Rˣ) (N ν : I → ℕ) : Polynomial R :=
  ∏ i : I, (1 - Polynomial.C ((↑L⁻¹ : R) ^ (ν i)) * Polynomial.X ^ (N i))

/-- Explicit product formula for `Polynomial.denefLoeserDenominator`. -/
theorem denefLoeserDenominator_def (L : Rˣ) (N ν : I → ℕ) :
    denefLoeserDenominator L N ν =
      ∏ i : I, (1 - Polynomial.C ((↑L⁻¹ : R) ^ (ν i)) * Polynomial.X ^ (N i)) :=
  rfl

/-- When all multiplicities `N i` are strictly positive, `Δ_{N, ν}(0) = 1`. -/
@[simp, grind =]
theorem eval_zero_denefLoeserDenominator (L : Rˣ) {N : I → ℕ} (hN : ∀ i : I, 0 < N i)
    (ν : I → ℕ) :
    (denefLoeserDenominator L N ν).eval 0 = 1 := by
  rw [denefLoeserDenominator_def, Polynomial.eval_prod]
  refine Finset.prod_eq_one fun i _ ↦ ?_
  simp [(hN i).ne']

/-- The **explicit Denef–Loeser numerator polynomial**
`P_log(c, N, ν; T) = ∑_{J ⊆ I} c(J) (L - 1)^{|J|} (∏_{i ∈ J} (L⁻¹)^{ν_i} T^{N_i})
  (∏_{i ∈ I \ J} (1 - (L⁻¹)^{ν_i} T^{N_i}))` in `R[X]`. -/
noncomputable def denefLoeserNumerator (L : Rˣ) (c : Finset I → R) (N ν : I → ℕ) :
    Polynomial R := by
  classical
  exact ∑ J : Finset I,
    Polynomial.C (c J * ((L : R) - 1) ^ J.card) *
      (∏ i ∈ J, Polynomial.C ((↑L⁻¹ : R) ^ (ν i)) * Polynomial.X ^ (N i)) *
      (∏ i ∈ Finset.univ \ J,
        (1 - Polynomial.C ((↑L⁻¹ : R) ^ (ν i)) * Polynomial.X ^ (N i)))

/-- Explicit stratum-sum formula for `Polynomial.denefLoeserNumerator`. -/
theorem denefLoeserNumerator_def (L : Rˣ) (c : Finset I → R) (N ν : I → ℕ) :
    denefLoeserNumerator L c N ν =
      by
        classical
        exact ∑ J : Finset I,
          Polynomial.C (c J * ((L : R) - 1) ^ J.card) *
            (∏ i ∈ J, Polynomial.C ((↑L⁻¹ : R) ^ (ν i)) * Polynomial.X ^ (N i)) *
            (∏ i ∈ Finset.univ \ J,
              (1 - Polynomial.C ((↑L⁻¹ : R) ^ (ν i)) * Polynomial.X ^ (N i))) :=
  rfl

/-- With `[DecidableEq I]` in scope, `Polynomial.denefLoeserNumerator` expands directly over
`Finset.univ \ J`. -/
theorem denefLoeserNumerator_eq_sum [DecidableEq I] (L : Rˣ) (c : Finset I → R)
    (N ν : I → ℕ) :
    denefLoeserNumerator L c N ν =
      ∑ J : Finset I,
        Polynomial.C (c J * ((L : R) - 1) ^ J.card) *
          (∏ i ∈ J, Polynomial.C ((↑L⁻¹ : R) ^ (ν i)) * Polynomial.X ^ (N i)) *
          (∏ i ∈ Finset.univ \ J,
            (1 - Polynomial.C ((↑L⁻¹ : R) ^ (ν i)) * Polynomial.X ^ (N i))) := by
  rw [denefLoeserNumerator_def]
  congr!

omit [Fintype I] in
private lemma degree_one_sub_C_mul_X_pow_le (a : R) (n : ℕ) :
    (1 - Polynomial.C a * Polynomial.X ^ n).degree ≤ (n : WithBot ℕ) := by
  refine (Polynomial.degree_sub_le _ _).trans (max_le ?_ (Polynomial.degree_C_mul_X_pow_le n a))
  exact Polynomial.degree_one_le.trans (WithBot.coe_nonneg.mpr (Nat.zero_le n))

omit [Fintype I] in
private lemma degree_denefLoeserSummand_le (L : Rˣ) (a : R) (J K : Finset I) (N ν : I → ℕ) :
    (Polynomial.C a * (∏ i ∈ J, Polynomial.C ((↑L⁻¹ : R) ^ ν i) * Polynomial.X ^ N i) *
      (∏ i ∈ K, (1 - Polynomial.C ((↑L⁻¹ : R) ^ ν i) * Polynomial.X ^ N i))).degree ≤
      ↑(∑ i ∈ J, N i + ∑ i ∈ K, N i) := by
  have h1 : (Polynomial.C a).degree ≤ 0 := Polynomial.degree_C_le
  have h2 : (∏ i ∈ J, Polynomial.C ((↑L⁻¹ : R) ^ ν i) * Polynomial.X ^ N i).degree ≤
      ∑ i ∈ J, (N i : WithBot ℕ) :=
    (Polynomial.degree_prod_le J _).trans
      (Finset.sum_le_sum fun i _ ↦
        Polynomial.degree_C_mul_X_pow_le (N i) ((↑L⁻¹ : R) ^ ν i))
  have h3 :
      (∏ i ∈ K, (1 - Polynomial.C ((↑L⁻¹ : R) ^ ν i) * Polynomial.X ^ N i)).degree ≤
        ∑ i ∈ K, (N i : WithBot ℕ) :=
    (Polynomial.degree_prod_le K _).trans
      (Finset.sum_le_sum fun i _ ↦ degree_one_sub_C_mul_X_pow_le ((↑L⁻¹ : R) ^ ν i) (N i))
  have h12 : (Polynomial.C a *
      (∏ i ∈ J, Polynomial.C ((↑L⁻¹ : R) ^ ν i) * Polynomial.X ^ N i)).degree ≤
      ∑ i ∈ J, (N i : WithBot ℕ) := by
    simpa only [zero_add] using (Polynomial.degree_mul_le _ _).trans (add_le_add h1 h2)
  refine ((Polynomial.degree_mul_le _ _).trans (add_le_add h12 h3)).trans_eq ?_
  rw [← Nat.cast_sum, ← Nat.cast_sum, ← Nat.cast_add]

/-- **Denef–Loeser numerator degree bound** in `WithBot ℕ`:
`deg P_log(c, N, ν; T) ≤ ∑ i : I, N i` (valid unconditionally, including when `P_log = 0`). -/
theorem degree_denefLoeserNumerator_le (L : Rˣ) (c : Finset I → R) (N ν : I → ℕ) :
    (denefLoeserNumerator L c N ν).degree ≤ ↑(∑ i : I, N i) := by
  classical
  rw [denefLoeserNumerator_eq_sum]
  refine (Polynomial.degree_sum_le _ _).trans (Finset.sup_le fun J _ ↦ ?_)
  refine (degree_denefLoeserSummand_le L _ J (Finset.univ \ J) N ν).trans_eq ?_
  rw [add_comm, Finset.sum_sdiff (Finset.subset_univ J)]

/-- **Denef–Loeser numerator `natDegree` bound**:
`(denefLoeserNumerator L c N ν).natDegree ≤ ∑ i : I, N i`. -/
theorem natDegree_denefLoeserNumerator_le (L : Rˣ) (c : Finset I → R) (N ν : I → ℕ) :
    (denefLoeserNumerator L c N ν).natDegree ≤ ∑ i : I, N i :=
  Polynomial.natDegree_le_of_degree_le (degree_denefLoeserNumerator_le L c N ν)

end DenefLoeserPolynomials

section CyclotomicVolume

variable {R : Type*} [CommRing R]

/-- The **cyclotomic projective-tower sum** `Φ_n(L) = ∑_{d = 0}^{n - 1} L^d` in a commutative
ring `R`, representing the Grothendieck class `[ℙ^{n - 1}]` when `L = [𝔸¹]`. -/
def cyclotomicTower (L : R) (n : ℕ) : R :=
  ∑ d ∈ Finset.range n, L ^ d

/-- Explicit finite geometric sum formula for `Polynomial.cyclotomicTower`. -/
theorem cyclotomicTower_def (L : R) (n : ℕ) :
    cyclotomicTower L n = ∑ d ∈ Finset.range n, L ^ d :=
  rfl

/-- The empty cyclotomic tower sum `Φ_0(L)` vanishes. -/
@[simp, grind =]
theorem cyclotomicTower_zero (L : R) : cyclotomicTower L 0 = 0 := by
  simp [cyclotomicTower]

/-- The length-one cyclotomic tower sum `Φ_1(L)` equals `1`. -/
@[simp, grind =]
theorem cyclotomicTower_one (L : R) : cyclotomicTower L 1 = 1 := by
  simp [cyclotomicTower]

/-- Recurrence `Φ_{n + 1}(L) = Φ_n(L) + L^n` for `Polynomial.cyclotomicTower`. -/
theorem cyclotomicTower_succ (L : R) (n : ℕ) :
    cyclotomicTower L (n + 1) = cyclotomicTower L n + L ^ n :=
  Finset.sum_range_succ _ n

/-- Evaluating the cyclotomic tower sum at `L = 1` recovers the Euler characteristic `n` in `R`. -/
@[simp, grind =]
theorem cyclotomicTower_eval_one (n : ℕ) : cyclotomicTower (1 : R) n = (n : R) := by
  simp [cyclotomicTower]

/-- **Cyclotomic `(L - 1)`-factorization**: `(L - 1) Φ_n(L) = L^n - 1` for every `L : R` and
`n : ℕ`. -/
theorem sub_one_mul_cyclotomicTower (L : R) (n : ℕ) :
    (L - 1) * cyclotomicTower L n = L ^ n - 1 :=
  mul_geom_sum L n

end CyclotomicVolume

section ReducedLogVolume

variable {R I : Type*} [CommRing R] [Fintype I]

/-- The **reduced logarithmic volume numerator**
`V_log(c, ν; L) = ∑_{J ⊆ I} c(J) ∏_{i ∈ I \ J} Φ_{ν_i}(L)` obtained after cancelling the
apparent torus pole `(L - 1)^{|I|}` identically in `R`. -/
noncomputable def reducedLogVolumeNumerator (c : Finset I → R) (ν : I → ℕ) (L : R) : R := by
  classical
  exact ∑ J : Finset I, c J * ∏ i ∈ Finset.univ \ J, cyclotomicTower L (ν i)

/-- Explicit sum formula for `Polynomial.reducedLogVolumeNumerator`. -/
theorem reducedLogVolumeNumerator_def (c : Finset I → R) (ν : I → ℕ) (L : R) :
    reducedLogVolumeNumerator c ν L =
      by
        classical
        exact ∑ J : Finset I, c J * ∏ i ∈ Finset.univ \ J, cyclotomicTower L (ν i) :=
  rfl

/-- With `[DecidableEq I]` in scope, `Polynomial.reducedLogVolumeNumerator` expands directly over
`Finset.univ \ J`. -/
theorem reducedLogVolumeNumerator_eq_sum [DecidableEq I] (c : Finset I → R) (ν : I → ℕ)
    (L : R) :
    reducedLogVolumeNumerator c ν L =
      ∑ J : Finset I, c J * ∏ i ∈ Finset.univ \ J, cyclotomicTower L (ν i) := by
  rw [reducedLogVolumeNumerator_def]
  congr!

/-- Factorization of the raw motivic volume denominator:
`∏ i : I, (L^{ν_i} - 1) = (L - 1)^{|I|} ∏ i : I, Φ_{ν_i}(L)`. -/
theorem prod_pow_sub_one_eq (L : R) (ν : I → ℕ) :
    ∏ i : I, (L ^ (ν i) - 1) =
      (L - 1) ^ Fintype.card I * ∏ i : I, cyclotomicTower L (ν i) := by
  simp_rw [← sub_one_mul_cyclotomicTower, Finset.prod_mul_distrib, Finset.prod_const,
    Finset.card_univ]

/-- **Universal cyclotomic `(L - 1)`-pole cancellation**: in any commutative ring `R`, without
assuming `L - 1` is invertible or a non-zero-divisor, the raw motivic volume numerator factors
identically as `(L - 1)^{|I|} · V_log(c, ν; L)`. -/
theorem rawLogVolumeNumerator_eq_pow_sub_one_mul_reduced [DecidableEq I] (c : Finset I → R)
    (ν : I → ℕ) (L : R) :
    (∑ J : Finset I, c J * (L - 1) ^ J.card * ∏ i ∈ Finset.univ \ J, (L ^ (ν i) - 1)) =
      (L - 1) ^ Fintype.card I * reducedLogVolumeNumerator c ν L := by
  rw [reducedLogVolumeNumerator_eq_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun J _ ↦ ?_
  simp_rw [← sub_one_mul_cyclotomicTower, Finset.prod_mul_distrib, Finset.prod_const]
  have hcard : J.card + (Finset.univ \ J).card = Fintype.card I := by
    rw [add_comm, Finset.card_sdiff_add_card_eq_card (Finset.subset_univ J), Finset.card_univ]
  calc c J * (L - 1) ^ J.card * ((L - 1) ^ (Finset.univ \ J).card *
        ∏ i ∈ Finset.univ \ J, cyclotomicTower L (ν i))
      = c J * ((L - 1) ^ J.card * (L - 1) ^ (Finset.univ \ J).card) *
          ∏ i ∈ Finset.univ \ J, cyclotomicTower L (ν i) := by ring
    _ = (L - 1) ^ Fintype.card I * (c J * ∏ i ∈ Finset.univ \ J, cyclotomicTower L (ν i)) := by
        rw [← pow_add, hcard]
        ring

/-- **Pure logarithmic smooth specialization (denominator)**: when `ν i = 1` for every `i : I`,
the reduced cyclotomic denominator `∏ i : I, Φ_{ν_i}(L)` equals `1`. -/
theorem prod_cyclotomicTower_eq_one (L : R) {ν : I → ℕ} (hν : ∀ i : I, ν i = 1) :
    ∏ i : I, cyclotomicTower L (ν i) = 1 :=
  Finset.prod_eq_one fun i _ ↦ by rw [hν i, cyclotomicTower_one]

/-- **Pure logarithmic smooth specialization (volume)**: when `ν i = 1` for every `i : I`, the
reduced logarithmic volume numerator sums the open stratum classes `∑ J, c J` (reconstructing the
ambient class `[Y]` by stratification additivity). -/
theorem reducedLogVolumeNumerator_of_eq_one (c : Finset I → R) {ν : I → ℕ}
    (hν : ∀ i : I, ν i = 1) (L : R) :
    reducedLogVolumeNumerator c ν L = ∑ J : Finset I, c J := by
  classical
  rw [reducedLogVolumeNumerator_eq_sum]
  refine Finset.sum_congr rfl fun J _ ↦ ?_
  have hone : ∏ i ∈ Finset.univ \ J, cyclotomicTower L (ν i) = 1 :=
    Finset.prod_eq_one fun i _ ↦ by rw [hν i, cyclotomicTower_one]
  rw [hone, mul_one]

/-- **Topological Euler specialization (`L = 1`)**: evaluating `reducedLogVolumeNumerator` at
`L = 1` produces `∑_{J ⊆ I} c(J) ∏_{i ∈ I \ J} ν_i`. -/
theorem reducedLogVolumeNumerator_one [DecidableEq I] (c : Finset I → R) (ν : I → ℕ) :
    reducedLogVolumeNumerator c ν (1 : R) =
      ∑ J : Finset I, c J * ∏ i ∈ Finset.univ \ J, (ν i : R) := by
  rw [reducedLogVolumeNumerator_eq_sum]
  refine Finset.sum_congr rfl fun J _ ↦ ?_
  simp_rw [cyclotomicTower_eval_one]

end ReducedLogVolume

section BatyrevStringyEuler

variable {K I : Type*} [Field K] [CharZero K] [Fintype I]

/-- Over a field `K` of characteristic zero, strictly positive logarithmic discrepancies `ν i > 0`
have nonzero product `∏ i : I, (ν i : K) ≠ 0`. -/
theorem prod_cast_pos_ne_zero {ν : I → ℕ} (hν : ∀ i : I, 0 < ν i) :
    (∏ i : I, (ν i : K)) ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun i _ ↦ Nat.cast_ne_zero.mpr (hν i).ne'

/-- **Batyrev's stringy Euler number specialization**: over any field `K` of characteristic zero,
when `∀ i : I, 0 < ν i`, dividing the `L = 1` specialization of `reducedLogVolumeNumerator` by
`∏ i : I, (ν i : K)` recovers Batyrev's stringy Euler formula
`∑_{J ⊆ I} c(J) ∏_{i ∈ J} ν_i⁻¹`. -/
theorem batyrev_stringy_euler_eq (c : Finset I → K) {ν : I → ℕ} (hν : ∀ i : I, 0 < ν i) :
    reducedLogVolumeNumerator c ν (1 : K) / (∏ i : I, (ν i : K)) =
      ∑ J : Finset I, c J * ∏ i ∈ J, (ν i : K)⁻¹ := by
  classical
  rw [reducedLogVolumeNumerator_one, div_eq_mul_inv, Finset.sum_mul]
  refine Finset.sum_congr rfl fun J _ ↦ ?_
  have hsplit : (∏ i : I, (ν i : K)) =
      (∏ i ∈ Finset.univ \ J, (ν i : K)) * ∏ i ∈ J, (ν i : K) :=
    (Finset.prod_sdiff (Finset.subset_univ J)).symm
  have hne : (∏ i ∈ Finset.univ \ J, (ν i : K)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ ↦ Nat.cast_ne_zero.mpr (hν i).ne'
  rw [hsplit, mul_inv, mul_assoc, ← mul_assoc (∏ i ∈ Finset.univ \ J, (ν i : K)),
    mul_inv_cancel₀ hne, one_mul, Finset.prod_inv_distrib]

end BatyrevStringyEuler

section NonVacuityWitnesses

/-- Concrete `[Nontrivial]` non-vacuity witness over `ℚ` on the two-component boundary index
set `Fin 2`: with positive non-unit logarithmic discrepancies `ν = (2, 3)` and unit class on
`{0}`, `reducedLogVolumeNumerator` is nonzero at `L = 2` (`7 ≠ 0`), and its Batyrev stringy
Euler specialization at `L = 1` is nonzero (`1 / 2 ≠ 0`). -/
theorem exists_reducedLogVolumeNumerator_ne_zero :
    ∃ (c : Finset (Fin 2) → ℚ) (ν : Fin 2 → ℕ) (L : ℚ),
      (∀ i : Fin 2, 0 < ν i) ∧
        reducedLogVolumeNumerator c ν L ≠ 0 ∧
        reducedLogVolumeNumerator c ν (1 : ℚ) / (∏ i : Fin 2, (ν i : ℚ)) ≠ 0 := by
  let c : Finset (Fin 2) → ℚ := fun J ↦ if J = {0} then 1 else 0
  let ν : Fin 2 → ℕ := fun i ↦ i.val + 2
  have hν : ∀ i : Fin 2, 0 < ν i := fun i ↦ Nat.succ_pos _
  refine ⟨c, ν, 2, hν, ?_, ?_⟩
  · rw [reducedLogVolumeNumerator_eq_sum, Finset.sum_eq_single {0}]
    · have hsdiff : (Finset.univ \ ({0} : Finset (Fin 2))) = {1} := by decide
      rw [hsdiff, Finset.prod_singleton]
      simp only [c, ν, ↓reduceIte, one_mul, Fin.val_one, cyclotomicTower_def,
        Finset.sum_range_succ, Finset.sum_range_zero]
      norm_num
    · intro J _ hJ
      simp [c, hJ]
    · intro h
      exact absurd (Finset.mem_univ _) h
  · rw [batyrev_stringy_euler_eq c hν, Finset.sum_eq_single {0}]
    · simp only [c, ν, ↓reduceIte, one_mul, Finset.prod_singleton, Fin.val_zero]
      norm_num
    · intro J _ hJ
      simp [c, hJ]
    · intro h
      exact absurd (Finset.mem_univ _) h

end NonVacuityWitnesses

end Polynomial
