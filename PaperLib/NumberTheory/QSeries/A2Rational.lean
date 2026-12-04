module

public import PaperLib.NumberTheory.QSeries.A2RationalBoundary

/-!
# Warnaar's Rational $\mathrm{A}_2^{(1)}$ Rogers--Ramanujan Multisum Identity

This module establishes the boundary $\mathrm{A}_2^{(1)}$ Bailey-tree steps for the cofactor-split
sums `QSeries.A2Rational.p1Sum` and `QSeries.A2Rational.p2Sum`, defines the rational correction
factor `QSeries.A2Rational.omegaFactor` and multisum expressions
`QSeries.A2Rational.sAuxMultisum`, `QSeries.A2Rational.p1Multisum`, and
`QSeries.A2Rational.p2Multisum`, and proves Warnaar's rational $\mathrm{A}_2^{(1)}$
Rogers--Ramanujan multisum identity `QSeries.A2Rational.sAux_eq_sAuxMultisum` over an arbitrary
field `K` with `q ≠ 0` and `1 - q ^ (n + 1) ≠ 0` for all `n : ℕ`.

## Main declarations

* `QSeries.A2Rational.p2Sum_three_eq_p1Sum_two`, `QSeries.A2Rational.p1Sum_step`,
  `QSeries.A2Rational.p2Sum_step`, `QSeries.A2Rational.p1Sum_step_two`: boundary
  $\mathrm{A}_2^{(1)}$ Bailey-tree recurrence steps along `c₂ = 0`.
* `QSeries.A2Rational.omegaFactor`, `QSeries.A2Rational.qBinomChain`,
  `QSeries.A2Rational.entryOrBound`, `QSeries.A2Rational.a2QuadExp`,
  `QSeries.A2Rational.a2CoreTerm`, `QSeries.A2Rational.p1Multisum`,
  `QSeries.A2Rational.p2Multisum`, `QSeries.A2Rational.sAuxMultisum`: rational correction factor,
  $q$-binomial chain, boundary entry selector, quadratic exponent, and multisum expressions with
  complete `_def` and `@[simp, grind =]` APIs.
* `QSeries.A2Rational.p1Sum_eq_p1Multisum`, `QSeries.A2Rational.p2Sum_eq_p2Multisum`,
  `QSeries.A2Rational.sDetSum_eq_sAuxMultisum`, `QSeries.A2Rational.sAux_eq_sAuxMultisum`:
  Warnaar's rational $\mathrm{A}_2^{(1)}$ multisum identity for all `k : ℕ`, `ε ∈ {-1, 0, 1}`,
  and `0 ≤ c₁, c₂ ≤ k + 1`.
* `QSeries.A2Rational.omegaFactor_rat_half_zero_ne_one`,
  `QSeries.A2Rational.sAux_eq_sAuxMultisum_rat_witness_zero`,
  `QSeries.A2Rational.sAux_eq_sAuxMultisum_rat_witness_one`,
  `QSeries.A2Rational.sAux_eq_sAuxMultisum_rat_witness_neg_one`: concrete non-vacuity witnesses
  over `ℚ` at `q = 1 / 2`.
-/

@[expose] public section

namespace QSeries.A2Rational

open QSeries.A2Bailey

section BoundarySteps

variable {K : Type*} [Field K]

/-- Boundary shift identity `p2Sum q d 3 M N = p1Sum q d 2 M N`, arising from termwise cancellation
between the `prefExp` difference `-3 * l₀`, the `pCoeff` shift `x₀ - xᵢ`, and the `p2Term`
factor `xᵢ + 1`. -/
theorem p2Sum_three_eq_p1Sum_two {q : K} (hq0 : q ≠ 0) (d : ℤ) (M N : ℕ) :
    p2Sum q d 3 M N = p1Sum q d 2 M N := by
  rw [p2Sum_def, p1Sum_def]
  refine Finset.sum_congr rfl fun l₀ _ ↦ Finset.sum_congr rfl fun l₁ _ ↦ ?_
  set l := lVec l₀ l₁
  rw [p2Term_def, p1Term_def, ← mul_assoc, mul_comm (q ^ prefExp d ![3, 1, 0] l), mul_assoc,
    ← mul_assoc (q ^ prefExp d ![2, 1, 0] l), mul_comm (q ^ prefExp d ![2, 1, 0] l), mul_assoc]
  congr 1
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [pCoeff_def, pCoeff_def]
  have hpref : prefExp d ![3, 1, 0] l - prefExp d ![2, 1, 0] l = -(3 * l 0) := by
    simp only [prefExp_def, Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  have hx0 : xVec l 0 = 3 * l 0 - 1 := by
    simp only [xVec_def, Fin.val_zero, Nat.cast_zero, zero_add]
  have hpow :
      q ^ prefExp d ![3, 1, 0] l * q ^ (3 * xVec l 0 + xVec l 1) * q ^ (-(3 * xVec l i)) *
          q ^ (xVec l i + 1) =
        q ^ prefExp d ![2, 1, 0] l * q ^ (2 * xVec l 0 + xVec l 1) * q ^ (-(2 * xVec l i)) := by
    rw [← zpow_add₀ hq0, ← zpow_add₀ hq0, ← zpow_add₀ hq0, ← zpow_add₀ hq0, ← zpow_add₀ hq0]
    congr 1
    linarith
  linear_combination
    (cofSign i * (q ^ (-xVec l (otherPair i).1) - q ^ (-xVec l (otherPair i).2)) *
      pDen q M N l i) * hpow

private lemma pDen_eq_prod_a {q : K} (M N : ℕ) (l : Fin 3 → ℤ) (i : Fin 3) :
    pDen q M N l i =
      ∏ k : Fin 3,
        invQPoch q ((M : ℤ) + (xVec l k + if k = i then 2 else 3)) *
          invQPoch q ((N : ℤ) + (1 - (xVec l k + if k = i then 2 else 3))) := by
  have h1 : ∀ a : ℤ, (M : ℤ) + (a + 2) = (M : ℤ) + a + 2 := fun _ ↦ by ring
  have h2 : ∀ a : ℤ, (M : ℤ) + (a + 3) = (M : ℤ) + a + 3 := fun _ ↦ by ring
  have h3 : ∀ a : ℤ, (N : ℤ) + (1 - (a + 2)) = (N : ℤ) - a - 1 := fun _ ↦ by ring
  have h4 : ∀ a : ℤ, (N : ℤ) + (1 - (a + 3)) = (N : ℤ) - a - 2 := fun _ ↦ by ring
  rw [pDen_def, Fin.prod_univ_three]
  rcases i with ⟨_ | _ | _ | _, hi⟩
  · rw [show (⟨0, hi⟩ : Fin 3) = 0 from rfl]
    simp only [otherPair_zero, ↓reduceIte, show (1 : Fin 3) ≠ 0 by decide,
      show (2 : Fin 3) ≠ 0 by decide, h1, h2, h3, h4]; ring
  · rw [show (⟨1, hi⟩ : Fin 3) = 1 from rfl]
    simp only [otherPair_one, ↓reduceIte, show (0 : Fin 3) ≠ 1 by decide,
      show (2 : Fin 3) ≠ 1 by decide, h1, h2, h3, h4]; ring
  · rw [show (⟨2, hi⟩ : Fin 3) = 2 from rfl]
    simp only [otherPair_two, ↓reduceIte, show (0 : Fin 3) ≠ 2 by decide,
      show (1 : Fin 3) ≠ 2 by decide, h1, h2, h3, h4]; ring
  · omega

private lemma pSum_step_exp (d r₁ l₀ l₁ : ℤ) (i : Fin 3) :
    let l := lVec l₀ l₁
    let a : Fin 3 → ℤ := fun k ↦ xVec l k + if k = i then 2 else 3
    prefExp d ![r₁, 1, 0] l + (r₁ * xVec l 0 + xVec l 1) + -(r₁ * xVec l i) +
        (-(a 0 * a 1 + a 1 * a 2 + a 2 * a 0) + 1 * (a 0 + a 1 + a 2) - 1 ^ 2) =
      prefExp (d + 3) ![r₁ + 1, 1, 0] l + ((r₁ + 1) * xVec l 0 + xVec l 1) +
        -((r₁ + 1) * xVec l i) := by
  dsimp only
  have ht₀ : 2 * (l₀ * (l₀ - 1) / 2) = l₀ * (l₀ - 1) :=
    Int.mul_ediv_cancel' (even_iff_two_dvd.mp (Int.even_mul_pred_self _))
  have ht₁ : 2 * (l₁ * (l₁ - 1) / 2) = l₁ * (l₁ - 1) :=
    Int.mul_ediv_cancel' (even_iff_two_dvd.mp (Int.even_mul_pred_self _))
  have ht₂ : 2 * (-(l₀ + l₁) * (-(l₀ + l₁) - 1) / 2) = -(l₀ + l₁) * (-(l₀ + l₁) - 1) :=
    Int.mul_ediv_cancel' (even_iff_two_dvd.mp (Int.even_mul_pred_self _))
  rcases i with ⟨_ | _ | _ | _, hi⟩ <;> [
    rw [show (⟨0, hi⟩ : Fin 3) = 0 from rfl];
    rw [show (⟨1, hi⟩ : Fin 3) = 1 from rfl];
    rw [show (⟨2, hi⟩ : Fin 3) = 2 from rfl]; omega] <;>
    (simp only [prefExp_def, Fin.sum_univ_three, xVec_def, lVec_zero, lVec_one, lVec_two,
      Matrix.cons_val_zero, Matrix.cons_val_one, Fin.val_zero, Fin.val_one, Fin.val_two,
      Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, ↓reduceIte,
      show (0 : Fin 3) ≠ 1 by decide, show (0 : Fin 3) ≠ 2 by decide,
      show (1 : Fin 3) ≠ 0 by decide, show (1 : Fin 3) ≠ 2 by decide,
      show (2 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 1 by decide]
     nlinarith)

private lemma pSum_step_aux {q : K} (hq0 : q ≠ 0) (hq : ∀ n : ℕ, 1 - q ^ (n + 1) ≠ 0)
    (b : Bool) (d r₁ : ℤ) (M N : ℕ) :
    ∑ m ∈ Finset.range (M + 1), ∑ n ∈ Finset.range (N + 1),
      q ^ ((m : ℤ) ^ 2 - (m : ℤ) * (n : ℤ) + (n : ℤ) ^ 2 + (m : ℤ))
        * invQPoch q ((M : ℤ) - m) * invQPoch q ((N : ℤ) - n)
        * (if b then p2Sum q d r₁ m n else p1Sum q d r₁ m n) =
      if b then p2Sum q (d + 3) (r₁ + 1) M N else p1Sum q (d + 3) (r₁ + 1) M N := by
  let B : ℤ := (N : ℤ) + 2
  let w : (Fin 3 → ℤ) → Fin 3 → K := fun l i ↦ if b then q ^ (xVec l i + 1) else 1
  have hbox : ∀ (d' r₁' : ℤ) (m n : ℕ), (n : ℤ) + 2 ≤ B →
      (if b then p2Sum q d' r₁' m n else p1Sum q d' r₁' m n) =
        ∑ l₀ ∈ Finset.Icc (-B) B, ∑ l₁ ∈ Finset.Icc (-B) B,
          q ^ prefExp d' ![r₁', 1, 0] (lVec l₀ l₁) *
            (TauCeti.qPochhammer q q (m + n + 1) *
              ∑ i : Fin 3,
                pCoeff q r₁' (lVec l₀ l₁) i * w (lVec l₀ l₁) i * pDen q m n (lVec l₀ l₁) i) := by
    intro d' r₁' m n hn
    cases b
    · simp only [Bool.false_eq_true, ↓reduceIte, w, mul_one]
      rw [p1Sum_eq_sum_Icc q d' r₁' m n hn]; simp only [p1Term_def]
    · simp only [↓reduceIte, w]
      rw [p2Sum_eq_sum_Icc q d' r₁' m n hn]; simp only [p2Term_def]
  let C : ℤ → ℤ → Fin 3 → K := fun l₀ l₁ i ↦
    q ^ prefExp d ![r₁, 1, 0] (lVec l₀ l₁) * pCoeff q r₁ (lVec l₀ l₁) i * w (lVec l₀ l₁) i
  let G : ℤ → ℤ → ℤ → ℤ → Fin 3 → K := fun m n l₀ l₁ i ↦
    q ^ (m ^ 2 - m * n + n ^ 2 + m) * TauCeti.qPochhammer q q (m + n + (1 : ℕ)).toNat
      * invQPoch q ((M : ℤ) - m) * invQPoch q ((N : ℤ) - n)
      * ∏ k : Fin 3,
          invQPoch q (m + (xVec (lVec l₀ l₁) k + if k = i then 2 else 3)) *
            invQPoch q (n + ((1 : ℕ) - (xVec (lVec l₀ l₁) k + if k = i then 2 else 3)))
  rw [hbox (d + 3) (r₁ + 1) M N le_rfl]
  trans ∑ m ∈ Finset.range (M + 1), ∑ n ∈ Finset.range (N + 1),
      ∑ l₀ ∈ Finset.Icc (-B) B, ∑ l₁ ∈ Finset.Icc (-B) B, ∑ i : Fin 3,
        C l₀ l₁ i * G (m : ℤ) (n : ℤ) l₀ l₁ i
  · refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun n hn ↦ ?_
    rw [hbox d r₁ m n (by rw [Finset.mem_range] at hn; omega)]
    simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl fun l₀ _ ↦ Finset.sum_congr rfl fun l₁ _ ↦
      Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [C, G, pDen_eq_prod_a m n (lVec l₀ l₁) i, Nat.cast_one,
      show ((m : ℤ) + (n : ℤ) + 1).toNat = m + n + 1 by omega]
    ring
  rw [swap_range_Icc_three M N B Finset.univ C G]
  refine Finset.sum_congr rfl fun l₀ _ ↦ Finset.sum_congr rfl fun l₁ _ ↦ ?_
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  set l := lVec l₀ l₁
  let a : Fin 3 → ℤ := fun k ↦ xVec l k + if k = i then 2 else 3
  have hasum : a 0 + a 1 + a 2 = 2 := by
    have hite :
        ((if (0 : Fin 3) = i then (2 : ℤ) else 3) + (if (1 : Fin 3) = i then 2 else 3) +
          (if (2 : Fin 3) = i then 2 else 3)) = 8 := by fin_cases i <;> decide
    simp only [a, l, xVec_def, lVec_zero, lVec_one, lVec_two, Fin.val_zero, Fin.val_one,
      Fin.val_two, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat]
    linarith
  have ha : ∃ k : Fin 3, a k ≤ 0 := by
    by_contra hall; push Not at hall; have := hall 0; have := hall 1; have := hall 2; omega
  have hb : ∃ k : Fin 3, ((1 : ℕ) : ℤ) - a k ≤ 0 := by
    by_contra hall; push Not at hall; have := hall 0; have := hall 1; have := hall 2; omega
  have hinner :
      ∑ m ∈ Finset.Icc (0 : ℤ) M, ∑ n ∈ Finset.Icc (0 : ℤ) N, G m n l₀ l₁ i =
      q ^ (-(a 0 * a 1 + a 1 * a 2 + a 2 * a 0) + 1 * (a 0 + a 1 + a 2) - 1 ^ 2)
        * TauCeti.qPochhammer q q (M + N + 1)
        * (∏ k : Fin 3, invQPoch q ((M : ℤ) + a k) * invQPoch q ((N : ℤ) + ((1 : ℕ) - a k))) := by
    simpa only [G, a, l, hasum, Nat.cast_one, show (2 : ℤ) - 1 = 1 by ring, one_mul,
      show 2 * (1 : ℤ) - 2 = 0 by ring, zero_mul, add_zero] using
      master_a2_bailey hq0 hq M N 1 a ha hb
  rw [hinner]
  have hpDen :
      ∏ k : Fin 3, invQPoch q ((M : ℤ) + a k) * invQPoch q ((N : ℤ) + ((1 : ℕ) - a k)) =
        pDen q M N l i := by
    simp only [a, Nat.cast_one]; exact (pDen_eq_prod_a M N l i).symm
  simp only [C, hpDen, pCoeff_def]
  have hpow :
      q ^ prefExp d ![r₁, 1, 0] l * q ^ (r₁ * xVec l 0 + xVec l 1) * q ^ (-(r₁ * xVec l i)) *
          q ^ (-(a 0 * a 1 + a 1 * a 2 + a 2 * a 0) + 1 * (a 0 + a 1 + a 2) - 1 ^ 2) =
        q ^ prefExp (d + 3) ![r₁ + 1, 1, 0] l * q ^ ((r₁ + 1) * xVec l 0 + xVec l 1) *
          q ^ (-((r₁ + 1) * xVec l i)) := by
    rw [← zpow_add₀ hq0, ← zpow_add₀ hq0, ← zpow_add₀ hq0, ← zpow_add₀ hq0, ← zpow_add₀ hq0]
    congr 1
    exact pSum_step_exp d r₁ l₀ l₁ i
  linear_combination
    (cofSign i * (q ^ (-xVec l (otherPair i).1) - q ^ (-xVec l (otherPair i).2)) * w l i *
      TauCeti.qPochhammer q q (M + N + 1) * pDen q M N l i) * hpow

/-- Boundary $\mathrm{A}_2^{(1)}$ Bailey-tree step for `p1Sum`, shifting
`(d, r₁) ↦ (d + 3, r₁ + 1)`. -/
theorem p1Sum_step {q : K} (hq0 : q ≠ 0) (hq : ∀ n : ℕ, 1 - q ^ (n + 1) ≠ 0)
    (d r₁ : ℤ) (M N : ℕ) :
    ∑ m ∈ Finset.range (M + 1), ∑ n ∈ Finset.range (N + 1),
      q ^ ((m : ℤ) ^ 2 - (m : ℤ) * (n : ℤ) + (n : ℤ) ^ 2 + (m : ℤ))
        * invQPoch q ((M : ℤ) - m) * invQPoch q ((N : ℤ) - n)
        * p1Sum q d r₁ m n =
      p1Sum q (d + 3) (r₁ + 1) M N := by
  simpa using pSum_step_aux hq0 hq false d r₁ M N

/-- Boundary $\mathrm{A}_2^{(1)}$ Bailey-tree step for `p2Sum`, shifting
`(d, r₁) ↦ (d + 3, r₁ + 1)`. -/
theorem p2Sum_step {q : K} (hq0 : q ≠ 0) (hq : ∀ n : ℕ, 1 - q ^ (n + 1) ≠ 0)
    (d r₁ : ℤ) (M N : ℕ) :
    ∑ m ∈ Finset.range (M + 1), ∑ n ∈ Finset.range (N + 1),
      q ^ ((m : ℤ) ^ 2 - (m : ℤ) * (n : ℤ) + (n : ℤ) ^ 2 + (m : ℤ))
        * invQPoch q ((M : ℤ) - m) * invQPoch q ((N : ℤ) - n)
        * p2Sum q d r₁ m n =
      p2Sum q (d + 3) (r₁ + 1) M N := by
  simpa using pSum_step_aux hq0 hq true d r₁ M N

/-- Corner $\mathrm{A}_2^{(1)}$ Bailey-tree step for `p1Sum` at `r₁ = 2`, shifting
`(d, 2) ↦ (d + 3, 2)`. -/
theorem p1Sum_step_two {q : K} (hq0 : q ≠ 0) (hq : ∀ n : ℕ, 1 - q ^ (n + 1) ≠ 0)
    (d : ℤ) (M N : ℕ) :
    ∑ m ∈ Finset.range (M + 1), ∑ n ∈ Finset.range (N + 1),
      q ^ ((m : ℤ) ^ 2 - (m : ℤ) * (n : ℤ) + (n : ℤ) ^ 2 + (m : ℤ) + (n : ℤ))
        * invQPoch q ((M : ℤ) - m) * invQPoch q ((N : ℤ) - n)
        * p1Sum q d 2 m n =
      p1Sum q (d + 3) 2 M N := by
  rw [← p2Sum_three_eq_p1Sum_two hq0 (d + 3) M N,
    show p2Sum q (d + 3) 3 M N = p2Sum q (d + 3) (2 + 1) M N by norm_num,
    ← p2Sum_step hq0 hq d 2 M N]
  refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun n _ ↦ ?_
  rw [p2Sum_two_eq_zpow_mul_p1Sum hq0 hq d m n, zpow_add₀ hq0]
  ring

end BoundarySteps

section MultisumAPI

/-- Rational correction factor $\Omega^{(\varepsilon)}(m, n; q)$, equal to
$\binom{m + n}{m}_{q^3} \binom{m + n}{m}_q^{-1}$ when `ε = 0` and `1` otherwise. -/
def omegaFactor {K : Type*} [Field K] (q : K) (ε : ℤ) (m n : ℕ) : K :=
  if ε = 0 then QAnalogue.qBinom (q ^ 3) (m + n) m * (QAnalogue.qBinom q (m + n) m)⁻¹ else 1

/-- Explicit piecewise unfolding of `QSeries.A2Rational.omegaFactor`. -/
theorem omegaFactor_def {K : Type*} [Field K] (q : K) (ε : ℤ) (m n : ℕ) :
    omegaFactor q ε m n =
      if ε = 0 then QAnalogue.qBinom (q ^ 3) (m + n) m * (QAnalogue.qBinom q (m + n) m)⁻¹
      else 1 := rfl

@[simp, grind =] theorem omegaFactor_zero {K : Type*} [Field K] (q : K) (m n : ℕ) :
    omegaFactor q 0 m n =
      QAnalogue.qBinom (q ^ 3) (m + n) m * (QAnalogue.qBinom q (m + n) m)⁻¹ := by
  simp [omegaFactor_def]

@[simp, grind =] theorem omegaFactor_one {K : Type*} [Field K] (q : K) (m n : ℕ) :
    omegaFactor q 1 m n = 1 := by simp [omegaFactor_def]

@[simp, grind =] theorem omegaFactor_neg_one {K : Type*} [Field K] (q : K) (m n : ℕ) :
    omegaFactor q (-1) m n = 1 := by simp [omegaFactor_def]

/-- For every nonzero `ε : ℤ`, `omegaFactor q ε m n = 1`. -/
theorem omegaFactor_of_ne_zero {K : Type*} [Field K] (q : K) {ε : ℤ} (hε : ε ≠ 0) (m n : ℕ) :
    omegaFactor q ε m n = 1 := by rw [omegaFactor_def, ite_eq_right hε]

/-- Symmetry `omegaFactor q ε m n = omegaFactor q ε n m`. -/
theorem omegaFactor_comm {K : Type*} [Field K] (q : K) (ε : ℤ) (m n : ℕ) :
    omegaFactor q ε m n = omegaFactor q ε n m := by
  by_cases hε : ε = 0
  · subst hε
    simp only [omegaFactor_zero, add_comm m n]
    rw [← QAnalogue.qBinom_sub_self (q ^ 3) (Nat.le_add_left m n),
      ← QAnalogue.qBinom_sub_self q (Nat.le_add_left m n), Nat.add_sub_cancel]
  · rw [omegaFactor_of_ne_zero q hε, omegaFactor_of_ne_zero q hε]

/-- Product of adjacent Gaussian $q$-binomial coefficients
$\prod_{i = 0}^{k - 1} \binom{v_i}{v_{i + 1}}_q$ along a tuple `v : Fin (k + 1) → ℕ`. -/
def qBinomChain {R : Type*} [CommSemiring R] (q : R) {k : ℕ} (v : Fin (k + 1) → ℕ) : R :=
  ∏ i : Fin k, QAnalogue.qBinom q (v i.castSucc) (v i.succ)

/-- Explicit unfolding of `QSeries.A2Rational.qBinomChain`. -/
theorem qBinomChain_def {R : Type*} [CommSemiring R] (q : R) {k : ℕ} (v : Fin (k + 1) → ℕ) :
    qBinomChain q v = ∏ i : Fin k, QAnalogue.qBinom q (v i.castSucc) (v i.succ) := rfl

@[simp, grind =] theorem qBinomChain_zero {R : Type*} [CommSemiring R] (q : R) (v : Fin 1 → ℕ) :
    qBinomChain q v = 1 := by simp [qBinomChain_def]

@[simp, grind =] theorem qBinomChain_cons {R : Type*} [CommSemiring R] (q : R) {k : ℕ}
    (v₀ : ℕ) (v : Fin (k + 1) → ℕ) :
    qBinomChain q (Fin.cons v₀ v) = QAnalogue.qBinom q v₀ (v 0) * qBinomChain q v := by
  rw [qBinomChain_def, qBinomChain_def, Fin.prod_univ_succ]; rfl

/-- If `v : Fin (k + 1) → ℕ` is not antitone, then `qBinomChain q v = 0`. -/
theorem qBinomChain_eq_zero_of_not_antitone {R : Type*} [CommSemiring R] (q : R) {k : ℕ}
    {v : Fin (k + 1) → ℕ} (hv : ¬ Antitone v) : qBinomChain q v = 0 := by
  have ⟨i, hi⟩ : ∃ i : Fin k, v i.castSucc < v i.succ := by
    by_contra hall; push Not at hall; apply hv; intro a b hab
    have hstep : ∀ d : ℕ, ∀ x y : Fin (k + 1), y.val = x.val + d → v y ≤ v x := by
      intro d; induction d with
      | zero => intro x y hxy; have : x = y := Fin.ext (by omega); subst this; exact le_rfl
      | succ d ih =>
        intro x y hxy
        let y' : Fin k := ⟨x.val + d, by omega⟩
        have hy : y = y'.succ := Fin.ext (by simp [y']; omega)
        exact (by rw [hy]; exact hall y' : v y ≤ v y'.castSucc).trans
          (ih x y'.castSucc (by simp [y']))
    exact hstep (b.val - a.val) a b (by omega)
  rw [qBinomChain_def]
  exact Finset.prod_eq_zero (Finset.mem_univ i) (QAnalogue.qBinom_eq_zero_of_lt q hi)

/-- Boundary entry selector returning `m ⟨c - 1, _⟩` when `1 ≤ c ≤ k + 1` and the outer bound `M`
otherwise (in particular when `c = 0`). -/
def entryOrBound {k : ℕ} (M c : ℕ) (m : Fin (k + 1) → ℕ) : ℕ :=
  if h : 0 < c ∧ c ≤ k + 1 then m ⟨c - 1, by omega⟩ else M

/-- Explicit unfolding of `QSeries.A2Rational.entryOrBound`. -/
theorem entryOrBound_def {k : ℕ} (M c : ℕ) (m : Fin (k + 1) → ℕ) :
    entryOrBound M c m = if h : 0 < c ∧ c ≤ k + 1 then m ⟨c - 1, by omega⟩ else M := rfl

@[simp, grind =] theorem entryOrBound_zero {k : ℕ} (M : ℕ) (m : Fin (k + 1) → ℕ) :
    entryOrBound M 0 m = M := by simp [entryOrBound_def]

/-- Evaluation of `entryOrBound M c m` for `1 ≤ c ≤ k + 1`. -/
theorem entryOrBound_of_pos {k : ℕ} {c : ℕ} (hc0 : 0 < c) (hck : c ≤ k + 1)
    (M : ℕ) (m : Fin (k + 1) → ℕ) :
    entryOrBound M c m = m ⟨c - 1, by omega⟩ := by rw [entryOrBound_def, dite_eq_left ⟨hc0, hck⟩]

/-- Shifting a boundary index across `Fin.cons`: `entryOrBound M (c + 1) (Fin.cons m₀ m) =
entryOrBound m₀ c m` whenever `c ≤ k + 1`. -/
@[simp, grind =] theorem entryOrBound_cons_succ {k : ℕ} {c : ℕ} (hc : c ≤ k + 1)
    (M m₀ : ℕ) (m : Fin (k + 1) → ℕ) :
    entryOrBound M (c + 1) (Fin.cons m₀ m) = entryOrBound m₀ c m := by
  rw [entryOrBound_of_pos (Nat.succ_pos c) (by omega)]
  cases c with
  | zero => rw [entryOrBound_zero]; rfl
  | succ c' => rw [entryOrBound_of_pos (Nat.succ_pos c') hc]; rfl

/-- Nonnegative quadratic-plus-linear exponent in Warnaar's rational $\mathrm{A}_2^{(1)}$
multisum. -/
def a2QuadExp {k : ℕ} (ε : ℤ) (c₁ c₂ : ℕ) (m n : Fin (k + 1) → ℕ) : ℕ :=
  (ε * (ε - 1)).toNat * m (Fin.last k) * n (Fin.last k)
    + (∑ i : Fin (k + 1), ((m i) ^ 2 + (n i) ^ 2 - m i * n i))
    + (∑ i : Fin (k + 1), if c₂ ≤ i.val then m i else 0)
    + (∑ i : Fin (k + 1), if c₁ ≤ i.val then n i else 0)

/-- Explicit unfolding of `QSeries.A2Rational.a2QuadExp`. -/
theorem a2QuadExp_def {k : ℕ} (ε : ℤ) (c₁ c₂ : ℕ) (m n : Fin (k + 1) → ℕ) :
    a2QuadExp ε c₁ c₂ m n =
      (ε * (ε - 1)).toNat * m (Fin.last k) * n (Fin.last k)
        + (∑ i : Fin (k + 1), ((m i) ^ 2 + (n i) ^ 2 - m i * n i))
        + (∑ i : Fin (k + 1), if c₂ ≤ i.val then m i else 0)
        + (∑ i : Fin (k + 1), if c₁ ≤ i.val then n i else 0) := rfl

private lemma nat_mul_le_sq_add_sq (a b : ℕ) : a * b ≤ a ^ 2 + b ^ 2 := by
  rcases le_total a b with h | h <;> nlinarith

/-- Integer cast of `a2QuadExp` for `ε ∈ {-1, 0, 1}`, showing zero clamping in both `Int.toNat`
and the natural-number subtraction `m i ^ 2 + n i ^ 2 - m i * n i`. -/
theorem a2QuadExp_cast_int {k : ℕ} {ε : ℤ} (hε : ε = -1 ∨ ε = 0 ∨ ε = 1)
    (c₁ c₂ : ℕ) (m n : Fin (k + 1) → ℕ) :
    (a2QuadExp ε c₁ c₂ m n : ℤ) =
      ε * (ε - 1) * (m (Fin.last k) : ℤ) * (n (Fin.last k) : ℤ)
        + (∑ i : Fin (k + 1), ((m i : ℤ) ^ 2 - (m i : ℤ) * (n i : ℤ) + (n i : ℤ) ^ 2))
        + (∑ i : Fin (k + 1), if c₂ ≤ i.val then (m i : ℤ) else 0)
        + (∑ i : Fin (k + 1), if c₁ ≤ i.val then (n i : ℤ) else 0) := by
  have hε0 : 0 ≤ ε * (ε - 1) := by rcases hε with rfl | rfl | rfl <;> norm_num
  rw [a2QuadExp_def]; push_cast; rw [Int.toNat_of_nonneg hε0]
  have hquad : ∀ i : Fin (k + 1),
      (((m i) ^ 2 + (n i) ^ 2 - m i * n i : ℕ) : ℤ) =
        (m i : ℤ) ^ 2 - (m i : ℤ) * (n i : ℤ) + (n i : ℤ) ^ 2 := fun i ↦ by
    rw [Nat.cast_sub (nat_mul_le_sq_add_sq (m i) (n i))]; push_cast; ring
  simp_rw [hquad]

/-- Symmetry `a2QuadExp ε c₁ c₂ m n = a2QuadExp ε c₂ c₁ n m`. -/
theorem a2QuadExp_swap {k : ℕ} (ε : ℤ) (c₁ c₂ : ℕ) (m n : Fin (k + 1) → ℕ) :
    a2QuadExp ε c₁ c₂ m n = a2QuadExp ε c₂ c₁ n m := by
  simp only [a2QuadExp_def]
  have hq :
      ∑ i : Fin (k + 1), ((m i) ^ 2 + (n i) ^ 2 - m i * n i) =
        ∑ i : Fin (k + 1), ((n i) ^ 2 + (m i) ^ 2 - n i * m i) :=
    Finset.sum_congr rfl fun i _ ↦ by rw [add_comm ((m i) ^ 2), mul_comm (m i)]
  rw [hq]; ring

/-- Evaluation of `a2QuadExp` at `k = 0` (`Fin 1`). -/
@[simp, grind =] theorem a2QuadExp_zero (ε : ℤ) (c₁ c₂ : ℕ) (m n : Fin 1 → ℕ) :
    a2QuadExp ε c₁ c₂ m n =
      (ε * (ε - 1)).toNat * m 0 * n 0 + ((m 0) ^ 2 + (n 0) ^ 2 - m 0 * n 0)
        + (if c₂ = 0 then m 0 else 0) + (if c₁ = 0 then n 0 else 0) := by
  rw [a2QuadExp_def, Fin.sum_univ_one, Fin.sum_univ_one, Fin.sum_univ_one]
  simp only [Fin.last_zero, Fin.val_zero, Nat.le_zero]

/-- Decomposition of `a2QuadExp` across `Fin.cons`. -/
theorem a2QuadExp_cons {k : ℕ} (ε : ℤ) (c₁ c₂ m₀ n₀ : ℕ) (m n : Fin (k + 1) → ℕ) :
    a2QuadExp ε c₁ c₂ (Fin.cons m₀ m) (Fin.cons n₀ n) =
      (m₀ ^ 2 + n₀ ^ 2 - m₀ * n₀) + (if c₂ = 0 then m₀ else 0) + (if c₁ = 0 then n₀ else 0) +
        a2QuadExp ε (c₁ - 1) (c₂ - 1) m n := by
  rw [a2QuadExp_def, a2QuadExp_def]
  have h1 :
      ∑ i : Fin (k + 2),
          ((Fin.cons m₀ m i) ^ 2 + (Fin.cons n₀ n i) ^ 2 - Fin.cons m₀ m i * Fin.cons n₀ n i) =
        (m₀ ^ 2 + n₀ ^ 2 - m₀ * n₀) +
          ∑ i : Fin (k + 1), ((m i) ^ 2 + (n i) ^ 2 - m i * n i) := by
    rw [Fin.sum_univ_succ]; simp only [Fin.cons_zero, Fin.cons_succ]
  have hlin : ∀ (c v₀ : ℕ) (v : Fin (k + 1) → ℕ),
      (∑ i : Fin (k + 2), if c ≤ i.val then Fin.cons v₀ v i else 0) =
        (if c = 0 then v₀ else 0) + ∑ i : Fin (k + 1), if c - 1 ≤ i.val then v i else 0 :=
    fun c v₀ v ↦ by
      rw [Fin.sum_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ, Fin.val_zero, Fin.val_succ, Nat.le_zero]
      congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
      by_cases h : c ≤ i.val + 1
      · rw [ite_eq_left h, ite_eq_left (by omega)]
      · rw [ite_eq_right h, ite_eq_right (by omega)]
  have hlast : (Fin.cons m₀ m : Fin (k + 2) → ℕ) (Fin.last (k + 1)) = m (Fin.last k) := by
    rw [← Fin.succ_last, Fin.cons_succ]
  have hlast' : (Fin.cons n₀ n : Fin (k + 2) → ℕ) (Fin.last (k + 1)) = n (Fin.last k) := by
    rw [← Fin.succ_last, Fin.cons_succ]
  rw [h1, hlin c₂ m₀ m, hlin c₁ n₀ n, hlast, hlast']; ring

/-- Core summand of Warnaar's rational $\mathrm{A}_2^{(1)}$ multisum without the outer
`(M - m₀, N - n₀)` factors and `(1 - q^(...))` boundary factor. -/
def a2CoreTerm {K : Type*} [Field K] (q : K) {k : ℕ} (ε : ℤ) (c₁ c₂ : ℕ)
    (m n : Fin (k + 1) → ℕ) : K :=
  q ^ (a2QuadExp ε c₁ c₂ m n)
    * invQPoch q (m 0 : ℤ) * invQPoch q (n 0 : ℤ)
    * invQPoch q ((m (Fin.last k) + n (Fin.last k) + 1 : ℕ) : ℤ)
    * omegaFactor q ε (m (Fin.last k)) (n (Fin.last k))
    * qBinomChain q m * qBinomChain q n

/-- Explicit unfolding of `QSeries.A2Rational.a2CoreTerm`. -/
theorem a2CoreTerm_def {K : Type*} [Field K] (q : K) {k : ℕ} (ε : ℤ) (c₁ c₂ : ℕ)
    (m n : Fin (k + 1) → ℕ) :
    a2CoreTerm q ε c₁ c₂ m n =
      q ^ (a2QuadExp ε c₁ c₂ m n)
        * invQPoch q (m 0 : ℤ) * invQPoch q (n 0 : ℤ)
        * invQPoch q ((m (Fin.last k) + n (Fin.last k) + 1 : ℕ) : ℤ)
        * omegaFactor q ε (m (Fin.last k)) (n (Fin.last k))
        * qBinomChain q m * qBinomChain q n := rfl

/-- Symmetry `a2CoreTerm q ε c₁ c₂ m n = a2CoreTerm q ε c₂ c₁ n m`. -/
theorem a2CoreTerm_swap {K : Type*} [Field K] (q : K) {k : ℕ} (ε : ℤ) (c₁ c₂ : ℕ)
    (m n : Fin (k + 1) → ℕ) :
    a2CoreTerm q ε c₁ c₂ m n = a2CoreTerm q ε c₂ c₁ n m := by
  rw [a2CoreTerm_def, a2CoreTerm_def, a2QuadExp_swap, omegaFactor_comm,
    add_comm (m (Fin.last k)) (n (Fin.last k))]; ring

/-- First cofactor-split multisum matching `p1Sum q (3 * (k + 1) + ε) (c₁ + 2) M N`. -/
def p1Multisum {K : Type*} [Field K] (q : K) {k : ℕ} (ε : ℤ) (c₁ M N : ℕ) : K :=
  ∑ m ∈ Fintype.piFinset (fun _ : Fin (k + 1) ↦ Finset.range (M + 1)),
    ∑ n ∈ Fintype.piFinset (fun _ : Fin (k + 1) ↦ Finset.range (N + 1)),
      invQPoch q ((M : ℤ) - m 0) * invQPoch q ((N : ℤ) - n 0) * a2CoreTerm q ε c₁ 0 m n

/-- Explicit unfolding of `QSeries.A2Rational.p1Multisum`. -/
theorem p1Multisum_def {K : Type*} [Field K] (q : K) {k : ℕ} (ε : ℤ) (c₁ M N : ℕ) :
    p1Multisum q (k := k) ε c₁ M N =
      ∑ m ∈ Fintype.piFinset (fun _ : Fin (k + 1) ↦ Finset.range (M + 1)),
        ∑ n ∈ Fintype.piFinset (fun _ : Fin (k + 1) ↦ Finset.range (N + 1)),
          invQPoch q ((M : ℤ) - m 0) * invQPoch q ((N : ℤ) - n 0) * a2CoreTerm q ε c₁ 0 m n := rfl

/-- Second cofactor-split multisum matching `p2Sum q (3 * (k + 1) + ε) (c₁ + 2) M N`. -/
def p2Multisum {K : Type*} [Field K] (q : K) {k : ℕ} (ε : ℤ) (c₁ M N : ℕ) : K :=
  ∑ m ∈ Fintype.piFinset (fun _ : Fin (k + 1) ↦ Finset.range (M + 1)),
    ∑ n ∈ Fintype.piFinset (fun _ : Fin (k + 1) ↦ Finset.range (N + 1)),
      invQPoch q ((M : ℤ) - m 0) * invQPoch q ((N : ℤ) - n 0)
        * q ^ (entryOrBound N c₁ n) * a2CoreTerm q ε c₁ 0 m n

/-- Explicit unfolding of `QSeries.A2Rational.p2Multisum`. -/
theorem p2Multisum_def {K : Type*} [Field K] (q : K) {k : ℕ} (ε : ℤ) (c₁ M N : ℕ) :
    p2Multisum q (k := k) ε c₁ M N =
      ∑ m ∈ Fintype.piFinset (fun _ : Fin (k + 1) ↦ Finset.range (M + 1)),
        ∑ n ∈ Fintype.piFinset (fun _ : Fin (k + 1) ↦ Finset.range (N + 1)),
          invQPoch q ((M : ℤ) - m 0) * invQPoch q ((N : ℤ) - n 0)
            * q ^ (entryOrBound N c₁ n) * a2CoreTerm q ε c₁ 0 m n := rfl

/-- Warnaar's rational $\mathrm{A}_2^{(1)}$ Rogers--Ramanujan multisum matching
`sAux q c₀ c₁ c₂ M N` for `c₀ + c₁ + c₂ = 3 * (k + 1) + ε` and `0 ≤ c₁, c₂ ≤ k + 1`. -/
def sAuxMultisum {K : Type*} [Field K] (q : K) {k : ℕ} (ε : ℤ) (c₁ c₂ M N : ℕ) : K :=
  invQPoch q ((M + N : ℕ) : ℤ) *
    ∑ m ∈ Fintype.piFinset (fun _ : Fin (k + 1) ↦ Finset.range (M + 1)),
      ∑ n ∈ Fintype.piFinset (fun _ : Fin (k + 1) ↦ Finset.range (N + 1)),
        invQPoch q ((M : ℤ) - m 0) * invQPoch q ((N : ℤ) - n 0)
          * (1 - q ^ (entryOrBound M c₂ m + entryOrBound N c₁ n + 1))
          * a2CoreTerm q ε c₁ c₂ m n

/-- Explicit unfolding of `QSeries.A2Rational.sAuxMultisum`. -/
theorem sAuxMultisum_def {K : Type*} [Field K] (q : K) {k : ℕ} (ε : ℤ) (c₁ c₂ M N : ℕ) :
    sAuxMultisum q (k := k) ε c₁ c₂ M N =
      invQPoch q ((M + N : ℕ) : ℤ) *
        ∑ m ∈ Fintype.piFinset (fun _ : Fin (k + 1) ↦ Finset.range (M + 1)),
          ∑ n ∈ Fintype.piFinset (fun _ : Fin (k + 1) ↦ Finset.range (N + 1)),
            invQPoch q ((M : ℤ) - m 0) * invQPoch q ((N : ℤ) - n 0)
              * (1 - q ^ (entryOrBound M c₂ m + entryOrBound N c₁ n + 1))
              * a2CoreTerm q ε c₁ c₂ m n := rfl

/-- Symmetry `sAuxMultisum q ε c₁ c₂ M N = sAuxMultisum q ε c₂ c₁ N M`. -/
theorem sAuxMultisum_swap {K : Type*} [Field K] (q : K) {k : ℕ} (ε : ℤ) (c₁ c₂ M N : ℕ) :
    sAuxMultisum q (k := k) ε c₁ c₂ M N = sAuxMultisum q (k := k) ε c₂ c₁ N M := by
  rw [sAuxMultisum_def, sAuxMultisum_def, add_comm M N, Finset.sum_comm]; congr 1
  refine Finset.sum_congr rfl fun n _ ↦ Finset.sum_congr rfl fun m _ ↦ ?_
  rw [a2CoreTerm_swap q ε c₁ c₂ m n, add_comm (entryOrBound M c₂ m) (entryOrBound N c₁ n)]; ring

end MultisumAPI

section MainTheorem

variable {K : Type*} [Field K]

private lemma sum_piFinset_range_one {R : Type*} [AddCommMonoid R] (M : ℕ)
    (f : (Fin 1 → ℕ) → R) :
    ∑ v ∈ Fintype.piFinset (fun _ : Fin 1 ↦ Finset.range (M + 1)), f v =
      ∑ v₀ ∈ Finset.range (M + 1), f (fun _ ↦ v₀) := by
  refine Finset.sum_nbij' (fun v ↦ v 0) (fun v₀ _ ↦ v₀)
    (fun v hv ↦ (Fintype.mem_piFinset.mp hv) 0)
    (fun v₀ hv₀ ↦ Fintype.mem_piFinset.mpr fun _ ↦ hv₀)
    (fun v _ ↦ funext fun i ↦ congrArg v (Subsingleton.elim 0 i))
    (fun _ _ ↦ rfl) (fun v _ ↦ congrArg f (funext fun i ↦ congrArg v (Subsingleton.elim i 0)))

private lemma sum_piFinset_range_succ {R : Type*} [AddCommMonoid R] {k : ℕ} (M : ℕ)
    (f : (Fin (k + 2) → ℕ) → R) :
    ∑ v ∈ Fintype.piFinset (fun _ : Fin (k + 2) ↦ Finset.range (M + 1)), f v =
      ∑ v₀ ∈ Finset.range (M + 1),
        ∑ v' ∈ Fintype.piFinset (fun _ : Fin (k + 1) ↦ Finset.range (M + 1)),
          f (Fin.cons v₀ v') := by
  rw [← Finset.sum_product']
  refine Finset.sum_nbij' (fun v ↦ (v 0, Fin.tail v)) (fun p ↦ Fin.cons p.1 p.2)
    (fun v hv ↦ by
      rw [Fintype.mem_piFinset] at hv; rw [Finset.mem_product, Fintype.mem_piFinset]
      exact ⟨hv 0, fun i ↦ hv i.succ⟩)
    (fun p hp ↦ by
      rw [Finset.mem_product, Fintype.mem_piFinset] at hp; rw [Fintype.mem_piFinset]
      exact fun i ↦ Fin.cases hp.1 (fun j ↦ hp.2 j) i)
    (fun v _ ↦ Fin.cons_self_tail v) (by rintro ⟨v₀, v'⟩ _; simp)
    (fun v _ ↦ congrArg f (Fin.cons_self_tail v).symm)

private lemma sum_piFinset_range_eq_of_antitone_support {R : Type*} [AddCommMonoid R] {k : ℕ}
    {m₀ M : ℕ} (hm₀ : m₀ ≤ M) (f : (Fin (k + 1) → ℕ) → R)
    (hsupp : ∀ v : Fin (k + 1) → ℕ, (¬ Antitone v ∨ m₀ < v 0) → f v = 0) :
    ∑ v ∈ Fintype.piFinset (fun _ : Fin (k + 1) ↦ Finset.range (m₀ + 1)), f v =
      ∑ v ∈ Fintype.piFinset (fun _ : Fin (k + 1) ↦ Finset.range (M + 1)), f v := by
  refine Finset.sum_subset ?_ fun v _ hv ↦ hsupp v ?_
  · intro v hv; rw [Fintype.mem_piFinset] at hv ⊢
    exact fun i ↦ Finset.mem_range.mpr (by have := Finset.mem_range.mp (hv i); omega)
  · rw [Fintype.mem_piFinset] at hv; push Not at hv; obtain ⟨i, hi⟩ := hv
    have hlt : m₀ < v i := by rw [Finset.mem_range] at hi; omega
    by_cases hant : Antitone v
    · exact Or.inr (lt_of_lt_of_le hlt (hant (Fin.zero_le i)))
    · exact Or.inl hant

private lemma invQPoch_sub_mul_invQPoch {q : K} (hq : ∀ n : ℕ, 1 - q ^ (n + 1) ≠ 0)
    (m₀ m₁ : ℕ) :
    invQPoch q ((m₀ : ℤ) - m₁) * invQPoch q (m₁ : ℤ) =
      invQPoch q (m₀ : ℤ) * QAnalogue.qBinom q m₀ m₁ := by
  rw [qBinom_eq_qPochhammer_mul_invQPoch hq m₀ m₁, invQPoch_natCast q m₀, ← mul_assoc, ← mul_assoc,
    inv_mul_cancel₀ (qPochhammer_self_ne_zero hq m₀), one_mul, mul_comm]

private lemma a2CoreTerm_cons_step {q : K} (hq : ∀ n : ℕ, 1 - q ^ (n + 1) ≠ 0)
    {k : ℕ} (ε : ℤ) (c₁ c₂ m₀ n₀ : ℕ) (m' n' : Fin (k + 1) → ℕ) :
    q ^ ((m₀ : ℤ) ^ 2 - (m₀ : ℤ) * (n₀ : ℤ) + (n₀ : ℤ) ^ 2 +
          (if c₂ = 0 then (m₀ : ℤ) else 0) + (if c₁ = 0 then (n₀ : ℤ) else 0))
        * invQPoch q ((m₀ : ℤ) - m' 0) * invQPoch q ((n₀ : ℤ) - n' 0)
        * a2CoreTerm q ε (c₁ - 1) (c₂ - 1) m' n' =
      a2CoreTerm q ε c₁ c₂ (Fin.cons m₀ m') (Fin.cons n₀ n') := by
  have hexp_nat :
      (m₀ : ℤ) ^ 2 - (m₀ : ℤ) * (n₀ : ℤ) + (n₀ : ℤ) ^ 2 +
          (if c₂ = 0 then (m₀ : ℤ) else 0) + (if c₁ = 0 then (n₀ : ℤ) else 0) =
        (((m₀ ^ 2 + n₀ ^ 2 - m₀ * n₀) + (if c₂ = 0 then m₀ else 0) +
          (if c₁ = 0 then n₀ else 0) : ℕ) : ℤ) := by
    push_cast
    rw [Nat.cast_sub (nat_mul_le_sq_add_sq m₀ n₀)]
    push_cast
    split_ifs <;> ring
  rw [hexp_nat, zpow_natCast, a2CoreTerm_def, a2CoreTerm_def, a2QuadExp_cons, pow_add,
    qBinomChain_cons, qBinomChain_cons, Fin.cons_zero, Fin.cons_zero,
    show (Fin.cons m₀ m' : Fin (k + 2) → ℕ) (Fin.last (k + 1)) = m' (Fin.last k) by
      rw [← Fin.succ_last, Fin.cons_succ],
    show (Fin.cons n₀ n' : Fin (k + 2) → ℕ) (Fin.last (k + 1)) = n' (Fin.last k) by
      rw [← Fin.succ_last, Fin.cons_succ]]
  have hm := invQPoch_sub_mul_invQPoch hq m₀ (m' 0)
  have hn := invQPoch_sub_mul_invQPoch hq n₀ (n' 0)
  linear_combination
    (q ^ ((m₀ ^ 2 + n₀ ^ 2 - m₀ * n₀) + (if c₂ = 0 then m₀ else 0) + (if c₁ = 0 then n₀ else 0))
      * q ^ a2QuadExp ε (c₁ - 1) (c₂ - 1) m' n'
      * invQPoch q ((m' (Fin.last k) + n' (Fin.last k) + 1 : ℕ) : ℤ)
      * omegaFactor q ε (m' (Fin.last k)) (n' (Fin.last k))
      * qBinomChain q m' * qBinomChain q n'
      * invQPoch q ((n₀ : ℤ) - n' 0) * invQPoch q (n' 0 : ℤ)) * hm
    + (q ^ ((m₀ ^ 2 + n₀ ^ 2 - m₀ * n₀) + (if c₂ = 0 then m₀ else 0) + (if c₁ = 0 then n₀ else 0))
      * q ^ a2QuadExp ε (c₁ - 1) (c₂ - 1) m' n'
      * invQPoch q ((m' (Fin.last k) + n' (Fin.last k) + 1 : ℕ) : ℤ)
      * omegaFactor q ε (m' (Fin.last k)) (n' (Fin.last k))
      * qBinomChain q m' * qBinomChain q n'
      * invQPoch q (m₀ : ℤ) * QAnalogue.qBinom q m₀ (m' 0)) * hn

private lemma p1Sum_seed_unified {q : K} (hq0 : q ≠ 0) (hq : ∀ n : ℕ, 1 - q ^ (n + 1) ≠ 0)
    {ε : ℤ} (hε : ε = -1 ∨ ε = 0 ∨ ε = 1) (m n : ℕ) :
    p1Sum q ε 2 m n =
      q ^ ((ε * (ε - 1)).toNat * m * n) * invQPoch q (m : ℤ) * invQPoch q (n : ℤ) *
        invQPoch q ((m + n + 1 : ℕ) : ℤ) * omegaFactor q ε m n := by
  rcases hε with rfl | rfl | rfl
  · rw [p1Sum_seed_neg_one hq0 hq m n, omegaFactor_neg_one, mul_one,
      show ((-1 : ℤ) * (-1 - 1)).toNat = 2 by decide, ← zpow_natCast,
      show ((2 * m * n : ℕ) : ℤ) = 2 * (m : ℤ) * (n : ℤ) by push_cast; ring]
  · rw [p1Sum_seed_zero hq0 hq m n, omegaFactor_zero,
      show ((0 : ℤ) * (0 - 1)).toNat = 0 by decide, zero_mul, zero_mul, pow_zero, one_mul]
    have hqb := qBinom_eq_qPochhammer_mul_invQPoch hq (m + n) m
    rw [show ((m + n : ℕ) : ℤ) - (m : ℤ) = (n : ℤ) by omega] at hqb
    have hp := qPochhammer_self_ne_zero hq (m + n)
    have hm := invQPoch_ne_zero_of_nonneg hq (Nat.cast_nonneg m)
    have hn := invQPoch_ne_zero_of_nonneg hq (Nat.cast_nonneg n)
    rw [hqb, invQPoch_natCast]
    field_simp [hp, hm, hn]
  · rw [p1Sum_seed_one hq0 hq m n, omegaFactor_one, mul_one,
      show ((1 : ℤ) * (1 - 1)).toNat = 0 by decide, zero_mul, zero_mul, pow_zero, one_mul]

private lemma a2CoreTerm_zero_step {q : K} (hq0 : q ≠ 0) (hq : ∀ n : ℕ, 1 - q ^ (n + 1) ≠ 0)
    {ε : ℤ} (hε : ε = -1 ∨ ε = 0 ∨ ε = 1) (c₁ c₂ m₀ n₀ : ℕ) :
    q ^ ((m₀ : ℤ) ^ 2 - (m₀ : ℤ) * (n₀ : ℤ) + (n₀ : ℤ) ^ 2 +
          (if c₂ = 0 then (m₀ : ℤ) else 0) + (if c₁ = 0 then (n₀ : ℤ) else 0)) *
        p1Sum q ε 2 m₀ n₀ =
      a2CoreTerm q ε c₁ c₂ (fun _ : Fin 1 ↦ m₀) (fun _ : Fin 1 ↦ n₀) := by
  rw [p1Sum_seed_unified hq0 hq hε m₀ n₀, a2CoreTerm_def, a2QuadExp_zero, qBinomChain_zero,
    qBinomChain_zero, mul_one, mul_one]
  have hexp :
      (m₀ : ℤ) ^ 2 - (m₀ : ℤ) * (n₀ : ℤ) + (n₀ : ℤ) ^ 2 +
          (if c₂ = 0 then (m₀ : ℤ) else 0) + (if c₁ = 0 then (n₀ : ℤ) else 0) =
        (((m₀ ^ 2 + n₀ ^ 2 - m₀ * n₀) + (if c₂ = 0 then m₀ else 0) +
          (if c₁ = 0 then n₀ else 0) : ℕ) : ℤ) := by
    push_cast; rw [Nat.cast_sub (nat_mul_le_sq_add_sq m₀ n₀)]; push_cast; split_ifs <;> ring
  rw [hexp, zpow_natCast]
  have hpow :
      q ^ ((m₀ ^ 2 + n₀ ^ 2 - m₀ * n₀) + (if c₂ = 0 then m₀ else 0) + (if c₁ = 0 then n₀ else 0)) *
          q ^ ((ε * (ε - 1)).toNat * m₀ * n₀) =
        q ^ ((ε * (ε - 1)).toNat * m₀ * n₀ + (m₀ ^ 2 + n₀ ^ 2 - m₀ * n₀) +
          (if c₂ = 0 then m₀ else 0) + (if c₁ = 0 then n₀ else 0)) := by
    rw [← pow_add]; congr 1; ring
  linear_combination
    (invQPoch q (m₀ : ℤ) * invQPoch q (n₀ : ℤ) * invQPoch q ((m₀ + n₀ + 1 : ℕ) : ℤ) *
      omegaFactor q ε m₀ n₀) * hpow

private lemma a2Step_to_multisum {q : K} (hq : ∀ n : ℕ, 1 - q ^ (n + 1) ≠ 0)
    {k : ℕ} (ε : ℤ) (c₁ c₂ M N : ℕ)
    (f : ℕ → ℕ → (Fin (k + 1) → ℕ) → (Fin (k + 1) → ℕ) → K)
    (g : (Fin (k + 2) → ℕ) → (Fin (k + 2) → ℕ) → K)
    (hfg : ∀ m₀ n₀ m' n', f m₀ n₀ m' n' = g (Fin.cons m₀ m') (Fin.cons n₀ n')) :
    ∑ m₀ ∈ Finset.range (M + 1), ∑ n₀ ∈ Finset.range (N + 1),
      q ^ ((m₀ : ℤ) ^ 2 - (m₀ : ℤ) * (n₀ : ℤ) + (n₀ : ℤ) ^ 2 +
            (if c₂ = 0 then (m₀ : ℤ) else 0) + (if c₁ = 0 then (n₀ : ℤ) else 0))
        * invQPoch q ((M : ℤ) - m₀) * invQPoch q ((N : ℤ) - n₀)
        * (∑ m' ∈ Fintype.piFinset (fun _ : Fin (k + 1) ↦ Finset.range (m₀ + 1)),
            ∑ n' ∈ Fintype.piFinset (fun _ : Fin (k + 1) ↦ Finset.range (n₀ + 1)),
              invQPoch q ((m₀ : ℤ) - m' 0) * invQPoch q ((n₀ : ℤ) - n' 0)
                * f m₀ n₀ m' n' * a2CoreTerm q ε (c₁ - 1) (c₂ - 1) m' n') =
    ∑ m ∈ Fintype.piFinset (fun _ : Fin (k + 2) ↦ Finset.range (M + 1)),
      ∑ n ∈ Fintype.piFinset (fun _ : Fin (k + 2) ↦ Finset.range (N + 1)),
        invQPoch q ((M : ℤ) - m 0) * invQPoch q ((N : ℤ) - n 0)
          * g m n * a2CoreTerm q ε c₁ c₂ m n := by
  rw [sum_piFinset_range_succ M]
  refine Finset.sum_congr rfl fun m₀ hm₀ ↦ ?_
  rw [Finset.sum_congr rfl fun _ _ ↦ sum_piFinset_range_succ N _, Finset.sum_comm]
  refine Finset.sum_congr rfl fun n₀ hn₀ ↦ ?_
  have hm₀le : m₀ ≤ M := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm₀)
  have hn₀le : n₀ ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hn₀)
  rw [Finset.mul_sum]
  rw [sum_piFinset_range_eq_of_antitone_support hm₀le _ (fun m' hm' ↦ ?_)]
  · refine Finset.sum_congr rfl fun m' _ ↦ ?_
    rw [Finset.mul_sum]
    rw [sum_piFinset_range_eq_of_antitone_support hn₀le _ (fun n' hn' ↦ ?_)]
    · refine Finset.sum_congr rfl fun n' _ ↦ ?_
      have hcore := a2CoreTerm_cons_step hq ε c₁ c₂ m₀ n₀ m' n'
      rw [← hfg m₀ n₀ m' n', Fin.cons_zero, Fin.cons_zero]
      linear_combination
        (invQPoch q ((M : ℤ) - m₀) * invQPoch q ((N : ℤ) - n₀) * f m₀ n₀ m' n') * hcore
    · rcases hn' with hna | hlt
      · rw [a2CoreTerm_def, qBinomChain_eq_zero_of_not_antitone q hna]; ring
      · rw [invQPoch_of_neg q (n := (n₀ : ℤ) - n' 0) (by omega)]; ring
  · rw [Finset.mul_sum]
    refine Finset.sum_eq_zero fun n' _ ↦ ?_
    rcases hm' with hna | hlt
    · rw [a2CoreTerm_def, qBinomChain_eq_zero_of_not_antitone q hna]; ring
    · rw [invQPoch_of_neg q (n := (m₀ : ℤ) - m' 0) (by omega)]; ring

/-- Multisum expansion of `p1Sum` along the `c₂ = 0` boundary for all `k : ℕ`, `ε ∈ {-1, 0, 1}`,
and `0 ≤ c₁ ≤ k + 1`. -/
theorem p1Sum_eq_p1Multisum {q : K} (hq0 : q ≠ 0) (hq : ∀ n : ℕ, 1 - q ^ (n + 1) ≠ 0)
    (k : ℕ) {ε : ℤ} (hε : ε = -1 ∨ ε = 0 ∨ ε = 1) {c₁ : ℕ} (hc₁ : c₁ ≤ k + 1) (M N : ℕ) :
    p1Sum q (3 * ((k + 1 : ℕ) : ℤ) + ε) ((c₁ : ℤ) + 2) M N =
      p1Multisum q (k := k) ε c₁ M N := by
  induction k generalizing c₁ M N with
  | zero =>
    rw [p1Multisum_def, sum_piFinset_range_one M]
    simp_rw [sum_piFinset_range_one N]
    rw [show (3 * ((0 + 1 : ℕ) : ℤ) + ε) = ε + 3 by ring]
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hc₁ with rfl | rfl
    · simp only [Nat.cast_zero, zero_add]
      rw [← p1Sum_step_two hq0 hq ε M N]
      refine Finset.sum_congr rfl fun m₀ _ ↦ Finset.sum_congr rfl fun n₀ _ ↦ ?_
      have h0 := a2CoreTerm_zero_step hq0 hq hε 0 0 m₀ n₀
      simp only [↓reduceIte] at h0
      linear_combination (invQPoch q ((M : ℤ) - m₀) * invQPoch q ((N : ℤ) - n₀)) * h0
    · simp only [Nat.cast_one, show (1 : ℤ) + 2 = 2 + 1 by norm_num]
      rw [← p1Sum_step hq0 hq ε 2 M N]
      refine Finset.sum_congr rfl fun m₀ _ ↦ Finset.sum_congr rfl fun n₀ _ ↦ ?_
      have h0 := a2CoreTerm_zero_step hq0 hq hε 1 0 m₀ n₀
      simp only [↓reduceIte, one_ne_zero, add_zero] at h0
      linear_combination (invQPoch q ((M : ℤ) - m₀) * invQPoch q ((N : ℤ) - n₀)) * h0
  | succ k ih =>
    have hd : 3 * ((k + 1 + 1 : ℕ) : ℤ) + ε = (3 * ((k + 1 : ℕ) : ℤ) + ε) + 3 := by push_cast; ring
    rw [hd]
    cases c₁ with
    | zero =>
      simp only [Nat.cast_zero, zero_add]
      rw [← p1Sum_step_two hq0 hq (3 * ((k + 1 : ℕ) : ℤ) + ε) M N]
      have hstep := a2Step_to_multisum hq (k := k) ε 0 0 M N
        (fun _ _ _ _ ↦ 1) (fun _ _ ↦ 1) (fun _ _ _ _ ↦ rfl)
      simp only [↓reduceIte, Nat.zero_sub, mul_one] at hstep
      rw [p1Multisum_def, ← hstep]
      refine Finset.sum_congr rfl fun m₀ _ ↦ Finset.sum_congr rfl fun n₀ _ ↦ ?_
      rw [show (2 : ℤ) = ((0 : ℕ) : ℤ) + 2 by simp, ih (Nat.zero_le _) m₀ n₀, p1Multisum_def]
    | succ c₁' =>
      rw [show (((c₁' + 1 : ℕ) : ℤ) + 2) = (((c₁' : ℕ) : ℤ) + 2) + 1 by push_cast; ring,
        ← p1Sum_step hq0 hq (3 * ((k + 1 : ℕ) : ℤ) + ε) ((c₁' : ℤ) + 2) M N]
      have hstep := a2Step_to_multisum hq (k := k) ε (c₁' + 1) 0 M N
        (fun _ _ _ _ ↦ 1) (fun _ _ ↦ 1) (fun _ _ _ _ ↦ rfl)
      simp only [Nat.succ_ne_zero, ↓reduceIte, add_zero, Nat.zero_sub, Nat.add_sub_cancel,
        mul_one] at hstep
      rw [p1Multisum_def, ← hstep]
      refine Finset.sum_congr rfl fun m₀ _ ↦ Finset.sum_congr rfl fun n₀ _ ↦ ?_
      rw [ih (by omega) m₀ n₀, p1Multisum_def]

/-- Multisum expansion of `p2Sum` along the `c₂ = 0` boundary for all `k : ℕ`, `ε ∈ {-1, 0, 1}`,
and `0 ≤ c₁ ≤ k + 1`. -/
theorem p2Sum_eq_p2Multisum {q : K} (hq0 : q ≠ 0) (hq : ∀ n : ℕ, 1 - q ^ (n + 1) ≠ 0)
    (k : ℕ) {ε : ℤ} (hε : ε = -1 ∨ ε = 0 ∨ ε = 1) {c₁ : ℕ} (hc₁ : c₁ ≤ k + 1) (M N : ℕ) :
    p2Sum q (3 * ((k + 1 : ℕ) : ℤ) + ε) ((c₁ : ℤ) + 2) M N =
      p2Multisum q (k := k) ε c₁ M N := by
  have hc0 : ∀ k' M' N' : ℕ,
      p2Sum q (3 * ((k' + 1 : ℕ) : ℤ) + ε) (((0 : ℕ) : ℤ) + 2) M' N' =
        p2Multisum q (k := k') ε 0 M' N' := fun k' M' N' ↦ by
    simp only [Nat.cast_zero, zero_add]
    rw [p2Sum_two_eq_zpow_mul_p1Sum hq0 hq _ M' N', show (2 : ℤ) = ((0 : ℕ) : ℤ) + 2 by simp,
      p1Sum_eq_p1Multisum hq0 hq k' hε (Nat.zero_le _) M' N', p1Multisum_def, p2Multisum_def,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [entryOrBound_zero, zpow_natCast]; ring
  induction k generalizing c₁ M N with
  | zero =>
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hc₁ with rfl | rfl
    · exact hc0 0 M N
    · rw [p2Multisum_def, sum_piFinset_range_one M]
      simp_rw [sum_piFinset_range_one N]
      rw [show (3 * ((0 + 1 : ℕ) : ℤ) + ε) = ε + 3 by ring,
        show ((1 : ℕ) : ℤ) + 2 = 2 + 1 by norm_num, ← p2Sum_step hq0 hq ε 2 M N]
      refine Finset.sum_congr rfl fun m₀ _ ↦ Finset.sum_congr rfl fun n₀ _ ↦ ?_
      rw [p2Sum_two_eq_zpow_mul_p1Sum hq0 hq ε m₀ n₀,
        entryOrBound_of_pos Nat.zero_lt_one le_rfl, zpow_natCast]
      have h0 := a2CoreTerm_zero_step hq0 hq hε 1 0 m₀ n₀
      simp only [↓reduceIte, one_ne_zero, add_zero] at h0
      linear_combination
        (invQPoch q ((M : ℤ) - m₀) * invQPoch q ((N : ℤ) - n₀) * q ^ n₀) * h0
  | succ k ih =>
    cases c₁ with
    | zero => exact hc0 (k + 1) M N
    | succ c₁' =>
      have hd : 3 * ((k + 1 + 1 : ℕ) : ℤ) + ε = (3 * ((k + 1 : ℕ) : ℤ) + ε) + 3 := by
        push_cast; ring
      rw [hd, show (((c₁' + 1 : ℕ) : ℤ) + 2) = (((c₁' : ℕ) : ℤ) + 2) + 1 by push_cast; ring,
        ← p2Sum_step hq0 hq (3 * ((k + 1 : ℕ) : ℤ) + ε) ((c₁' : ℤ) + 2) M N]
      have hstep := a2Step_to_multisum hq (k := k) ε (c₁' + 1) 0 M N
        (fun _ n₀ _ n' ↦ q ^ entryOrBound n₀ c₁' n')
        (fun _ n ↦ q ^ entryOrBound N (c₁' + 1) n)
        (fun _ n₀ _ n' ↦ by rw [entryOrBound_cons_succ (by omega)])
      simp only [Nat.succ_ne_zero, ↓reduceIte, add_zero, Nat.zero_sub, Nat.add_sub_cancel] at hstep
      rw [p2Multisum_def, ← hstep]
      refine Finset.sum_congr rfl fun m₀ _ ↦ Finset.sum_congr rfl fun n₀ _ ↦ ?_
      rw [ih (by omega) m₀ n₀, p2Multisum_def]

private lemma sDetSum_c2_zero_eq_sAuxMultisum {q : K} (hq0 : q ≠ 0)
    (hq : ∀ n : ℕ, 1 - q ^ (n + 1) ≠ 0) (k : ℕ) {ε : ℤ} (hε : ε = -1 ∨ ε = 0 ∨ ε = 1)
    {c₁ : ℕ} (hc₁ : c₁ ≤ k + 1) (M N : ℕ) :
    sDetSum q (3 * ((k + 1 : ℕ) : ℤ) + ε) (profileRho c₁ 0) M N =
      sAuxMultisum q (k := k) ε c₁ 0 M N := by
  have hρ : profileRho c₁ 0 = ![((c₁ : ℤ) + 2), 1, 0] := by
    ext i; fin_cases i <;> simp
  have hsub := p1Sum_sub_p2Sum_eq_sDetSum hq0 hq (3 * ((k + 1 : ℕ) : ℤ) + ε) ((c₁ : ℤ) + 2) M N
  have hcancel :
      invQPoch q ((M + N : ℕ) : ℤ) * TauCeti.qPochhammer q q (M + N) = 1 := by
    rw [invQPoch_natCast, inv_mul_cancel₀ (qPochhammer_self_ne_zero hq (M + N))]
  rw [hρ, ← one_mul (sDetSum _ _ _ _ _), ← hcancel, mul_assoc, ← hsub,
    p1Sum_eq_p1Multisum hq0 hq k hε hc₁ M N, p2Sum_eq_p2Multisum hq0 hq k hε hc₁ M N,
    p1Multisum_def, p2Multisum_def, sAuxMultisum_def]
  congr 1
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [entryOrBound_zero, zpow_natCast]
  have hpow : q ^ (M + 1) * q ^ entryOrBound N c₁ n = q ^ (M + entryOrBound N c₁ n + 1) := by
    rw [← pow_add]; congr 1; omega
  linear_combination
    -(invQPoch q ((M : ℤ) - m 0) * invQPoch q ((N : ℤ) - n 0) * a2CoreTerm q ε c₁ 0 m n) * hpow

/-- Warnaar's rational $\mathrm{A}_2^{(1)}$ Rogers--Ramanujan multisum identity in `sDetSum`
form for all `k : ℕ`, `ε ∈ {-1, 0, 1}`, and `0 ≤ c₁, c₂ ≤ k + 1`. -/
theorem sDetSum_eq_sAuxMultisum {q : K} (hq0 : q ≠ 0) (hq : ∀ n : ℕ, 1 - q ^ (n + 1) ≠ 0)
    (k : ℕ) {ε : ℤ} (hε : ε = -1 ∨ ε = 0 ∨ ε = 1) {c₁ c₂ : ℕ}
    (hc₁ : c₁ ≤ k + 1) (hc₂ : c₂ ≤ k + 1) (M N : ℕ) :
    sDetSum q (3 * ((k + 1 : ℕ) : ℤ) + ε) (profileRho c₁ c₂) M N =
      sAuxMultisum q (k := k) ε c₁ c₂ M N := by
  induction k generalizing c₁ c₂ M N with
  | zero =>
    cases c₂ with
    | zero => exact sDetSum_c2_zero_eq_sAuxMultisum hq0 hq 0 hε hc₁ M N
    | succ c₂' =>
      obtain rfl : c₂' = 0 := by omega
      cases c₁ with
      | zero =>
        rw [sDetSum_swap hq0 _ 0 1 M N, sAuxMultisum_swap q ε 0 1 M N]
        exact sDetSum_c2_zero_eq_sAuxMultisum hq0 hq 0 hε le_rfl N M
      | succ c₁' =>
        obtain rfl : c₁' = 0 := by omega
        have hρ : profileRho 1 1 = fun i ↦ (![2, 1, 0] : Fin 3 → ℤ) i + ![2, 1, 0] i := by
          ext i; fin_cases i <;> simp
        rw [hρ, show 3 * ((0 + 1 : ℕ) : ℤ) + ε = ε + 3 by ring,
          ← sDetSum_step_all_pos hq0 hq ε ![2, 1, 0] M N, sAuxMultisum_def,
          sum_piFinset_range_one M]
        simp_rw [sum_piFinset_range_one N]
        congr 1
        refine Finset.sum_congr rfl fun m₀ _ ↦ Finset.sum_congr rfl fun n₀ _ ↦ ?_
        rw [mul_assoc _ (TauCeti.qPochhammer q q (m₀ + n₀)),
          qPochhammer_mul_sDetSum_two_eq_p1Sum hq0 hq ε m₀ n₀,
          entryOrBound_of_pos Nat.zero_lt_one le_rfl, entryOrBound_of_pos Nat.zero_lt_one le_rfl,
          zpow_natCast]
        have h0 := a2CoreTerm_zero_step hq0 hq hε 1 1 m₀ n₀
        simp only [one_ne_zero, ↓reduceIte, add_zero] at h0
        linear_combination
          (invQPoch q ((M : ℤ) - m₀) * invQPoch q ((N : ℤ) - n₀) * (1 - q ^ (m₀ + n₀ + 1))) * h0
  | succ k ih =>
    cases c₂ with
    | zero => exact sDetSum_c2_zero_eq_sAuxMultisum hq0 hq (k + 1) hε hc₁ M N
    | succ c₂' =>
      cases c₁ with
      | zero =>
        rw [sDetSum_swap hq0 _ 0 (c₂' + 1) M N, sAuxMultisum_swap q ε 0 (c₂' + 1) M N]
        exact sDetSum_c2_zero_eq_sAuxMultisum hq0 hq (k + 1) hε hc₂ N M
      | succ c₁' =>
        have hρ :
            profileRho (c₁' + 1) (c₂' + 1) =
              fun i ↦ profileRho c₁' c₂' i + ![2, 1, 0] i := by
          ext i
          fin_cases i
          · simp; ring
          · simp
          · simp
        have hd : 3 * ((k + 1 + 1 : ℕ) : ℤ) + ε = (3 * ((k + 1 : ℕ) : ℤ) + ε) + 3 := by
          push_cast; ring
        rw [hρ, hd, ← sDetSum_step_all_pos hq0 hq (3 * ((k + 1 : ℕ) : ℤ) + ε)
            (profileRho c₁' c₂') M N, sAuxMultisum_def]
        congr 1
        have hstep := a2Step_to_multisum hq (k := k) ε (c₁' + 1) (c₂' + 1) M N
          (fun m₀ n₀ m' n' ↦ 1 - q ^ (entryOrBound m₀ c₂' m' + entryOrBound n₀ c₁' n' + 1))
          (fun m n ↦ 1 - q ^ (entryOrBound M (c₂' + 1) m + entryOrBound N (c₁' + 1) n + 1))
          (fun m₀ n₀ m' n' ↦ by
            rw [entryOrBound_cons_succ (by omega), entryOrBound_cons_succ (by omega)])
        simp only [Nat.succ_ne_zero, ↓reduceIte, add_zero, Nat.add_sub_cancel] at hstep
        rw [← hstep]
        refine Finset.sum_congr rfl fun m₀ _ ↦ Finset.sum_congr rfl fun n₀ _ ↦ ?_
        rw [ih (by omega) (by omega) m₀ n₀, sAuxMultisum_def]
        have hcancel :
            TauCeti.qPochhammer q q (m₀ + n₀) * invQPoch q ((m₀ + n₀ : ℕ) : ℤ) = 1 := by
          rw [invQPoch_natCast, mul_inv_cancel₀ (qPochhammer_self_ne_zero hq (m₀ + n₀))]
        set S : K :=
          ∑ m' ∈ Fintype.piFinset (fun _ : Fin (k + 1) ↦ Finset.range (m₀ + 1)),
            ∑ n' ∈ Fintype.piFinset (fun _ : Fin (k + 1) ↦ Finset.range (n₀ + 1)),
              invQPoch q ((m₀ : ℤ) - m' 0) * invQPoch q ((n₀ : ℤ) - n' 0)
                * (1 - q ^ (entryOrBound m₀ c₂' m' + entryOrBound n₀ c₁' n' + 1))
                * a2CoreTerm q ε c₁' c₂' m' n'
        linear_combination
          (q ^ ((m₀ : ℤ) ^ 2 - (m₀ : ℤ) * (n₀ : ℤ) + (n₀ : ℤ) ^ 2) *
            invQPoch q ((M : ℤ) - m₀) * invQPoch q ((N : ℤ) - n₀) * S) * hcancel

/-- Warnaar's rational $\mathrm{A}_2^{(1)}$ Rogers--Ramanujan multisum identity: for any field
`K`, nonzero `q : K` with `1 - q ^ (n + 1) ≠ 0` for all `n : ℕ`, depth `k : ℕ`, residue
`ε ∈ {-1, 0, 1}`, and rank-$3$ cylindric partition profile `(c₀, c₁, c₂)` satisfying
`c₀ + c₁ + c₂ = 3 * (k + 1) + ε` and `0 ≤ c₁, c₂ ≤ k + 1`,
`sAux q c₀ c₁ c₂ M N = sAuxMultisum q (k := k) ε c₁ c₂ M N`. -/
theorem sAux_eq_sAuxMultisum {q : K} (hq0 : q ≠ 0) (hq : ∀ n : ℕ, 1 - q ^ (n + 1) ≠ 0)
    (k : ℕ) {ε : ℤ} (hε : ε = -1 ∨ ε = 0 ∨ ε = 1) {c₀ c₁ c₂ : ℕ}
    (hd : ((c₀ + c₁ + c₂ : ℕ) : ℤ) = 3 * ((k + 1 : ℕ) : ℤ) + ε)
    (hc₁ : c₁ ≤ k + 1) (hc₂ : c₂ ≤ k + 1) (M N : ℕ) :
    sAux q c₀ c₁ c₂ M N = sAuxMultisum q (k := k) ε c₁ c₂ M N := by
  rw [sAux_def, hd]
  exact sDetSum_eq_sAuxMultisum hq0 hq k hε hc₁ hc₂ M N

end MainTheorem

section Witnesses

private lemma sAuxMultisum_rat_half_zero_one_one_eq (ε : ℤ) (c₁ c₂ : ℕ) :
    sAuxMultisum (1 / 2 : ℚ) (k := 0) ε c₁ c₂ 1 1 =
      invQPoch (1 / 2 : ℚ) 2 *
        ∑ m₀ ∈ Finset.range 2, ∑ n₀ ∈ Finset.range 2,
          invQPoch (1 / 2 : ℚ) (1 - m₀) * invQPoch (1 / 2 : ℚ) (1 - n₀) *
            (1 - (1 / 2 : ℚ) ^ (entryOrBound 1 c₂ (fun _ : Fin 1 ↦ m₀) +
              entryOrBound 1 c₁ (fun _ : Fin 1 ↦ n₀) + 1)) *
            a2CoreTerm (1 / 2 : ℚ) ε c₁ c₂ (fun _ : Fin 1 ↦ m₀) (fun _ : Fin 1 ↦ n₀) := by
  rw [sAuxMultisum_def, sum_piFinset_range_one 1]
  simp_rw [sum_piFinset_range_one 1]
  rfl

/-- Concrete non-triviality witness for `omegaFactor` over `ℚ` at `q = 1 / 2`, `ε = 0`,
`m = 1`, `n = 1`: `omegaFactor (1 / 2 : ℚ) 0 1 1 = 3 / 4 ≠ 1`. -/
theorem omegaFactor_rat_half_zero_ne_one :
    omegaFactor (1 / 2 : ℚ) 0 1 1 = 3 / 4 ∧ omegaFactor (1 / 2 : ℚ) 0 1 1 ≠ 1 := by
  have hval : omegaFactor (1 / 2 : ℚ) 0 1 1 = 3 / 4 := by
    rw [omegaFactor_zero]
    norm_num [QAnalogue.qBinom_succ_succ, QAnalogue.qBinom_zero_right, QAnalogue.qBinom_self]
  exact ⟨hval, by rw [hval]; norm_num⟩

/-- Concrete non-vacuity witness for `sAux_eq_sAuxMultisum` over `ℚ` at `q = 1 / 2`,
`k = 0`, `ε = 0`, interior profile `(1, 1, 1)`, `M = 1`, `N = 1`. -/
theorem sAux_eq_sAuxMultisum_rat_witness_zero :
    sAux (1 / 2 : ℚ) 1 1 1 1 1 = sAuxMultisum (1 / 2 : ℚ) (k := 0) 0 1 1 1 1 ∧
      sAux (1 / 2 : ℚ) 1 1 1 1 1 ≠ 0 := by
  have heq := sAux_eq_sAuxMultisum (q := (1 / 2 : ℚ)) (by norm_num) rat_one_sub_half_pow_ne_zero
    0 (Or.inr (Or.inl rfl)) (c₀ := 1) (c₁ := 1) (c₂ := 1) (by norm_num) le_rfl le_rfl 1 1
  refine ⟨heq, ?_⟩
  rw [heq, sAuxMultisum_rat_half_zero_one_one_eq]
  norm_num [Finset.sum_range_succ, entryOrBound_def, a2CoreTerm_def, a2QuadExp_zero,
    omegaFactor_zero, qBinomChain_zero, invQPoch_def, TauCeti.qPochhammer_def,
    Finset.prod_range_succ, QAnalogue.qBinom_succ_succ, QAnalogue.qBinom_zero_right,
    QAnalogue.qBinom_self]

/-- Concrete non-vacuity witness for `sAux_eq_sAuxMultisum` over `ℚ` at `q = 1 / 2`,
`k = 0`, `ε = 1`, boundary profile `(3, 1, 0)`, `M = 1`, `N = 1`. -/
theorem sAux_eq_sAuxMultisum_rat_witness_one :
    sAux (1 / 2 : ℚ) 3 1 0 1 1 = sAuxMultisum (1 / 2 : ℚ) (k := 0) 1 1 0 1 1 ∧
      sAux (1 / 2 : ℚ) 3 1 0 1 1 ≠ 0 := by
  have heq := sAux_eq_sAuxMultisum (q := (1 / 2 : ℚ)) (by norm_num) rat_one_sub_half_pow_ne_zero
    0 (Or.inr (Or.inr rfl)) (c₀ := 3) (c₁ := 1) (c₂ := 0) (by norm_num) le_rfl (Nat.zero_le _) 1 1
  refine ⟨heq, ?_⟩
  rw [heq, sAuxMultisum_rat_half_zero_one_one_eq]
  norm_num [Finset.sum_range_succ, entryOrBound_def, a2CoreTerm_def, a2QuadExp_zero,
    omegaFactor_one, qBinomChain_zero, invQPoch_def, TauCeti.qPochhammer_def,
    Finset.prod_range_succ]

/-- Concrete non-vacuity witness for `sAux_eq_sAuxMultisum` over `ℚ` at `q = 1 / 2`,
`k = 0`, `ε = -1`, swapped boundary profile `(1, 0, 1)`, `M = 1`, `N = 1`. -/
theorem sAux_eq_sAuxMultisum_rat_witness_neg_one :
    sAux (1 / 2 : ℚ) 1 0 1 1 1 = sAuxMultisum (1 / 2 : ℚ) (k := 0) (-1) 0 1 1 1 ∧
      sAux (1 / 2 : ℚ) 1 0 1 1 1 ≠ 0 := by
  have heq := sAux_eq_sAuxMultisum (q := (1 / 2 : ℚ)) (by norm_num) rat_one_sub_half_pow_ne_zero
    0 (Or.inl rfl) (c₀ := 1) (c₁ := 0) (c₂ := 1) (by norm_num) (Nat.zero_le _) le_rfl 1 1
  refine ⟨heq, ?_⟩
  rw [heq, sAuxMultisum_rat_half_zero_one_one_eq]
  norm_num [Finset.sum_range_succ, entryOrBound_def, a2CoreTerm_def, a2QuadExp_zero,
    omegaFactor_neg_one, qBinomChain_zero, invQPoch_def, TauCeti.qPochhammer_def,
    Finset.prod_range_succ]

end Witnesses

end QSeries.A2Rational
