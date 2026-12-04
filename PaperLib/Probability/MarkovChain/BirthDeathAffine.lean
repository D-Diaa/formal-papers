module

public import PaperLib.Probability.MarkovChain.FiniteMixing
public import Mathlib.Algebra.Polynomial.Roots

import Mathlib.Data.Nat.Choose.Sum

/-!
# Birth-Death Markov Chains with Affine Transition Rates

Finite-state birth-death transition matrices (`Matrix.birthDeathMatrix`) on `Fin (d + 1)`,
sufficient stochasticity conditions (`Matrix.isStochasticMatrix_birthDeath`), automatic
detailed balance from stationarity when `q 0 = 0`
(`Matrix.isReversibleMeasure_of_isStationaryMeasure_birthDeath`), and the affine-rate orthogonal
polynomial eigenfunction theorem (`Matrix.eigenvec_of_birthDeath_affine_orth`).

## Main declarations

- `Matrix.birthDeathMatrix`, `Matrix.birthDeathMatrix_def`, `Matrix.birthDeathMatrix_apply`:
  tridiagonal birth-death transition matrix on `Fin (d + 1)` with upward rates `p` and downward
  rates `q`.
- `Matrix.isStochasticMatrix_birthDeath`: sufficient rate and boundary conditions for
  row-stochasticity.
- `Matrix.isReversibleMeasure_of_isStationaryMeasure_birthDeath`: every stationary measure for a
  birth-death matrix with `q 0 = 0` satisfies detailed balance.
- `Matrix.eigenvec_of_birthDeath_affine_orth`: for birth-death chains with affine rates
  $p(x) = \alpha + \beta x$, $q(x) = \xi + \eta x$ satisfying $q(0) = 0, p(d) = 0$ and strictly
  positive stationary measure $\pi$, any sequence of nonzero polynomials $(K_m)_{m=0}^d$ with
  $\deg(K_m) = m$ pairwise orthogonal in $\ell^2(\pi)$ restricts to eigenvectors of
  `Matrix.birthDeathMatrix`.
-/

open scoped BigOperators Matrix
open Finset ProbabilityTheory

namespace Matrix

/-! ### 1. Birth-death transition matrices, stochasticity, and detailed balance -/

section BirthDeathMatrix

/-- Birth-death transition matrix on `Fin (d + 1)` with upward transition rates `p : ℕ → ℝ`
and downward transition rates `q : ℕ → ℝ`:
$$P(x, y) = \begin{cases}
  p(x), & y = x + 1, \\
  q(x), & x = y + 1, \\
  1 - p(x) - q(x), & x = y, \\
  0, & \text{otherwise.}
\end{cases}$$ -/
@[expose] public def birthDeathMatrix (d : ℕ) (p q : ℕ → ℝ) :
    Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ :=
  Matrix.of fun x y : Fin (d + 1) ↦
    if (y : ℕ) = (x : ℕ) + 1 then p (x : ℕ)
    else if (x : ℕ) = (y : ℕ) + 1 then q (x : ℕ)
    else if x = y then 1 - p (x : ℕ) - q (x : ℕ)
    else 0

/-- Definitional unfolding of `Matrix.birthDeathMatrix`. -/
public theorem birthDeathMatrix_def (d : ℕ) (p q : ℕ → ℝ) :
    birthDeathMatrix d p q =
      Matrix.of fun x y : Fin (d + 1) ↦
        if (y : ℕ) = (x : ℕ) + 1 then p (x : ℕ)
        else if (x : ℕ) = (y : ℕ) + 1 then q (x : ℕ)
        else if x = y then 1 - p (x : ℕ) - q (x : ℕ)
        else 0 :=
  rfl

/-- Entry evaluation for `Matrix.birthDeathMatrix`. -/
@[simp, grind =]
public theorem birthDeathMatrix_apply (d : ℕ) (p q : ℕ → ℝ) (x y : Fin (d + 1)) :
    birthDeathMatrix d p q x y =
      if (y : ℕ) = (x : ℕ) + 1 then p (x : ℕ)
      else if (x : ℕ) = (y : ℕ) + 1 then q (x : ℕ)
      else if x = y then 1 - p (x : ℕ) - q (x : ℕ)
      else 0 :=
  rfl

private lemma birthDeathMatrix_mulVec_apply (d : ℕ) (p q : ℕ → ℝ)
    (hq0 : q 0 = 0) (hpd : p d = 0) (f : ℕ → ℝ) (x : Fin (d + 1)) :
    (birthDeathMatrix d p q *ᵥ fun y : Fin (d + 1) ↦ f (y : ℕ)) x =
      p (x : ℕ) * f ((x : ℕ) + 1) + q (x : ℕ) * f ((x : ℕ) - 1) +
        (1 - p (x : ℕ) - q (x : ℕ)) * f (x : ℕ) := by
  rw [mulVec, dotProduct]
  have hup :
      (∑ y : Fin (d + 1),
        (if (y : ℕ) = (x : ℕ) + 1 then p (x : ℕ) * f (y : ℕ) else 0)) =
      p (x : ℕ) * f ((x : ℕ) + 1) := by
    by_cases hxd : (x : ℕ) < d
    · let xplus : Fin (d + 1) := ⟨(x : ℕ) + 1, by omega⟩
      rw [sum_eq_single xplus]
      · simp [xplus]
      · intro y _ hy
        have hne : (y : ℕ) ≠ (x : ℕ) + 1 := fun h ↦ hy (Fin.ext h)
        simp [hne]
      · intro hmem
        exact absurd (mem_univ xplus) hmem
    · have hxd_eq : (x : ℕ) = d := by omega
      rw [sum_eq_zero]
      · rw [hxd_eq, hpd, zero_mul]
      · intro y _
        have hne : (y : ℕ) ≠ (x : ℕ) + 1 := by omega
        simp [hne]
  have hdown :
      (∑ y : Fin (d + 1),
        (if (x : ℕ) = (y : ℕ) + 1 then q (x : ℕ) * f (y : ℕ) else 0)) =
      q (x : ℕ) * f ((x : ℕ) - 1) := by
    by_cases hx0 : 0 < (x : ℕ)
    · let xminus : Fin (d + 1) := ⟨(x : ℕ) - 1, by omega⟩
      have hval : (xminus : ℕ) = (x : ℕ) - 1 := rfl
      rw [sum_eq_single xminus]
      · split_ifs
        · rw [hval]
        · omega
      · intro y _ hy
        have hne : (x : ℕ) ≠ (y : ℕ) + 1 := fun h ↦ hy (Fin.ext (by omega))
        simp [hne]
      · intro hmem
        exact absurd (mem_univ xminus) hmem
    · have hx0_eq : (x : ℕ) = 0 := by omega
      rw [sum_eq_zero]
      · rw [hx0_eq, hq0, zero_mul]
      · intro y _
        have hne : (x : ℕ) ≠ (y : ℕ) + 1 := by omega
        simp [hne]
  have hdiag :
      (∑ y : Fin (d + 1),
        (if x = y then (1 - p (x : ℕ) - q (x : ℕ)) * f (y : ℕ) else 0)) =
      (1 - p (x : ℕ) - q (x : ℕ)) * f (x : ℕ) := by
    simp
  have hterm :
      (∑ y : Fin (d + 1), birthDeathMatrix d p q x y * f (y : ℕ)) =
        (∑ y : Fin (d + 1),
          (if (y : ℕ) = (x : ℕ) + 1 then p (x : ℕ) * f (y : ℕ) else 0)) +
        (∑ y : Fin (d + 1),
          (if (x : ℕ) = (y : ℕ) + 1 then q (x : ℕ) * f (y : ℕ) else 0)) +
        (∑ y : Fin (d + 1),
          (if x = y then (1 - p (x : ℕ) - q (x : ℕ)) * f (y : ℕ) else 0)) := by
    rw [← sum_add_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun y _ ↦ ?_
    rw [birthDeathMatrix_apply]
    split_ifs <;> first | (subst_vars; omega) | omega | ring
  rw [hterm, hup, hdown, hdiag]

/-- Sufficient boundary and rate conditions for `Matrix.birthDeathMatrix d p q` to be
row-stochastic. -/
public theorem isStochasticMatrix_birthDeath (d : ℕ) (p q : ℕ → ℝ)
    (hp_nn : ∀ x : ℕ, x ≤ d → 0 ≤ p x) (hq_nn : ∀ x : ℕ, x ≤ d → 0 ≤ q x)
    (hpq_le : ∀ x : ℕ, x ≤ d → p x + q x ≤ 1)
    (hq0 : q 0 = 0) (hpd : p d = 0) :
    IsStochasticMatrix (birthDeathMatrix d p q) := by
  refine ⟨fun x y ↦ ?_, fun x ↦ ?_⟩
  · have hx_le : (x : ℕ) ≤ d := Nat.lt_succ_iff.mp x.isLt
    rw [birthDeathMatrix_apply]
    split_ifs
    · exact hp_nn (x : ℕ) hx_le
    · exact hq_nn (x : ℕ) hx_le
    · linarith [hpq_le (x : ℕ) hx_le]
    · exact le_rfl
  · have hmul := birthDeathMatrix_mulVec_apply d p q hq0 hpd (fun _ ↦ 1) x
    have hsum :
        (∑ y : Fin (d + 1), birthDeathMatrix d p q x y) =
          (birthDeathMatrix d p q *ᵥ fun _ : Fin (d + 1) ↦ (1 : ℝ)) x := by
      simp [mulVec, dotProduct]
    rw [hsum, hmul]
    ring

private lemma birthDeath_vecMul_apply (d : ℕ) (p q : ℕ → ℝ) (π : Fin (d + 1) → ℝ)
    (y : Fin (d + 1)) :
    (∑ x : Fin (d + 1), π x * birthDeathMatrix d p q x y) =
      (if h : 0 < (y : ℕ) then π ⟨(y : ℕ) - 1, by omega⟩ * p ((y : ℕ) - 1) else 0) +
      (if h : (y : ℕ) < d then π ⟨(y : ℕ) + 1, by omega⟩ * q ((y : ℕ) + 1) else 0) +
      π y * (1 - p (y : ℕ) - q (y : ℕ)) := by
  have h1 :
      (∑ x : Fin (d + 1), if (y : ℕ) = (x : ℕ) + 1 then π x * p (x : ℕ) else 0) =
        if h : 0 < (y : ℕ) then π ⟨(y : ℕ) - 1, by omega⟩ * p ((y : ℕ) - 1) else 0 := by
    by_cases hy0 : 0 < (y : ℕ) <;> split_ifs
    · let xm : Fin (d + 1) := ⟨(y : ℕ) - 1, by omega⟩
      have hxm : (xm : ℕ) = (y : ℕ) - 1 := rfl
      rw [sum_eq_single xm]
      · split_ifs
        · rw [hxm]
        · omega
      · intro x _ hx
        have hne : (y : ℕ) ≠ (x : ℕ) + 1 := fun h ↦ hx (Fin.ext (by omega))
        simp [hne]
      · exact fun h ↦ absurd (mem_univ xm) h
    · refine sum_eq_zero fun x _ ↦ ?_
      have hne : (y : ℕ) ≠ (x : ℕ) + 1 := by omega
      simp [hne]
  have h2 :
      (∑ x : Fin (d + 1), if (x : ℕ) = (y : ℕ) + 1 then π x * q (x : ℕ) else 0) =
        if h : (y : ℕ) < d then π ⟨(y : ℕ) + 1, by omega⟩ * q ((y : ℕ) + 1) else 0 := by
    by_cases hyd : (y : ℕ) < d <;> split_ifs
    · let xp : Fin (d + 1) := ⟨(y : ℕ) + 1, by omega⟩
      rw [sum_eq_single xp]
      · simp [xp]
      · intro x _ hx
        have hne : (x : ℕ) ≠ (y : ℕ) + 1 := fun h ↦ hx (Fin.ext h)
        simp [hne]
      · exact fun h ↦ absurd (mem_univ xp) h
    · refine sum_eq_zero fun x _ ↦ ?_
      have hne : (x : ℕ) ≠ (y : ℕ) + 1 := by omega
      simp [hne]
  have h3 :
      (∑ x : Fin (d + 1), if x = y then π x * (1 - p (x : ℕ) - q (x : ℕ)) else 0) =
        π y * (1 - p (y : ℕ) - q (y : ℕ)) := by simp
  rw [← h1, ← h2, ← h3, ← sum_add_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun x _ ↦ ?_
  rw [birthDeathMatrix_apply]
  split_ifs <;> first | (subst_vars; omega) | omega | ring

private lemma birthDeath_detailed_balance_step (d : ℕ) (p q : ℕ → ℝ) (π : Fin (d + 1) → ℝ)
    (hstat : IsStationaryMeasure (birthDeathMatrix d p q) π) (hq0 : q 0 = 0) :
    ∀ k : ℕ, ∀ hk : k < d,
      π ⟨k, Nat.lt_succ_of_lt hk⟩ * p k = π ⟨k + 1, Nat.succ_lt_succ hk⟩ * q (k + 1) := by
  intro k
  induction k with
  | zero =>
    intro hk
    let z0 : Fin (d + 1) := ⟨0, Nat.zero_lt_succ d⟩
    have h0 : (∑ x : Fin (d + 1), π x * birthDeathMatrix d p q x z0) = π z0 := by
      simpa [vecMul, dotProduct] using congrFun hstat z0
    rw [birthDeath_vecMul_apply] at h0
    have h0' :
        0 + π ⟨1, Nat.succ_lt_succ hk⟩ * q 1 + π z0 * (1 - p 0 - q 0) = π z0 := by
      simpa [z0, hk] using h0
    rw [hq0] at h0'
    linarith
  | succ k ih =>
    intro hk
    have hk_lt : k < d := Nat.lt_of_succ_lt hk
    have ihk := ih hk_lt
    let y : Fin (d + 1) := ⟨k + 1, Nat.succ_lt_succ hk_lt⟩
    have hy : (∑ x : Fin (d + 1), π x * birthDeathMatrix d p q x y) = π y := by
      simpa [vecMul, dotProduct] using congrFun hstat y
    rw [birthDeath_vecMul_apply] at hy
    have hy' :
        π ⟨k, Nat.lt_succ_of_lt hk_lt⟩ * p k + π ⟨k + 2, Nat.succ_lt_succ hk⟩ * q (k + 2) +
          π y * (1 - p (k + 1) - q (k + 1)) = π y := by
      simpa [y, hk] using hy
    linarith

/-- Automatic reversibility of stationary birth-death chains with `q 0 = 0`. -/
public theorem isReversibleMeasure_of_isStationaryMeasure_birthDeath (d : ℕ) (p q : ℕ → ℝ)
    (π : Fin (d + 1) → ℝ) (hstat : IsStationaryMeasure (birthDeathMatrix d p q) π)
    (hq0 : q 0 = 0) :
    IsReversibleMeasure (birthDeathMatrix d p q) π := by
  intro x y
  rw [birthDeathMatrix_apply, birthDeathMatrix_apply]
  by_cases hxy : x = y
  · subst hxy; rfl
  · by_cases hsucc1 : (y : ℕ) = (x : ℕ) + 1
    · have hlt : (x : ℕ) < d := by omega
      have hne1 : ¬((x : ℕ) = (y : ℕ) + 1) := by omega
      split_ifs
      have hstep := birthDeath_detailed_balance_step d p q π hstat hq0 (x : ℕ) hlt
      have hx_fin : (⟨(x : ℕ), Nat.lt_succ_of_lt hlt⟩ : Fin (d + 1)) = x := Fin.ext rfl
      have hy_fin :
          (⟨(x : ℕ) + 1, Nat.succ_lt_succ hlt⟩ : Fin (d + 1)) = y := Fin.ext hsucc1.symm
      rw [hx_fin, hy_fin] at hstep; rw [hsucc1]; exact hstep
    · by_cases hsucc2 : (x : ℕ) = (y : ℕ) + 1
      · have hlt : (y : ℕ) < d := by omega
        split_ifs
        have hstep := (birthDeath_detailed_balance_step d p q π hstat hq0 (y : ℕ) hlt).symm
        have hy_fin : (⟨(y : ℕ), Nat.lt_succ_of_lt hlt⟩ : Fin (d + 1)) = y := Fin.ext rfl
        have hx_fin :
            (⟨(y : ℕ) + 1, Nat.succ_lt_succ hlt⟩ : Fin (d + 1)) = x := Fin.ext hsucc2.symm
        rw [hx_fin, hy_fin] at hstep; rw [hsucc2]; exact hstep
      · simp [hsucc1, hsucc2, hxy, Ne.symm hxy]

end BirthDeathMatrix

/-! ### 2. Affine-rate polynomial operator and orthogonal eigenvectors -/

section PolyOp

open Polynomial

private noncomputable def bdPolyOp (α β ξ η : ℝ) (Q : Polynomial ℝ) : Polynomial ℝ :=
  (C α + C β * X) * (Q.comp (X + 1) - Q) +
    (C ξ + C η * X) * (Q.comp (X - 1) - Q) + Q

private lemma eval_bdPolyOp (α β ξ η : ℝ) (Q : Polynomial ℝ) (x : ℝ) :
    (bdPolyOp α β ξ η Q).eval x =
      (α + β * x) * Q.eval (x + 1) + (ξ + η * x) * Q.eval (x - 1) +
        (1 - (α + β * x) - (ξ + η * x)) * Q.eval x := by
  simp only [bdPolyOp, eval_add, eval_mul, eval_sub, eval_comp, eval_X, eval_C, eval_one]
  ring

private lemma natDegree_comp_X_add_C_sub_le (c : ℝ) :
    ∀ n : ℕ, ∀ Q : Polynomial ℝ, Q.natDegree ≤ n →
      (Q.comp (X + C c) - Q).natDegree ≤ n - 1 := by
  intro n
  induction n with
  | zero =>
    intro Q hQ
    rw [eq_C_of_natDegree_le_zero hQ]
    simp
  | succ n ih =>
    intro Q hQ
    let a : ℝ := Q.coeff (n + 1)
    let R : Polynomial ℝ := Q - C a * X ^ (n + 1)
    have hR_deg : R.natDegree ≤ n := by
      rw [natDegree_le_iff_coeff_eq_zero]
      intro k hk
      have hk1 : n + 1 ≤ k := by omega
      rcases eq_or_lt_of_le hk1 with rfl | hgt
      · simp [R, a]
      · have hQ0 : Q.coeff k = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
        simp [R, hQ0, hgt.ne']
    have hQ_eq : Q = R + C a * X ^ (n + 1) := by
      dsimp [R]
      ring
    have hcomp_eq :
        Q.comp (X + C c) - Q =
          (R.comp (X + C c) - R) + C a * ((X + C c) ^ (n + 1) - X ^ (n + 1)) := by
      conv_lhs => rw [hQ_eq]
      simp only [add_comp, mul_comp, C_comp, pow_comp, X_comp]
      ring
    have hdeg1 : (R.comp (X + C c) - R).natDegree ≤ n :=
      (ih R hR_deg).trans (Nat.sub_le n 1)
    have hpow_sub :
        (X + C c) ^ (n + 1) - X ^ (n + 1) =
          ∑ i ∈ range (n + 1), X ^ i * C c ^ (n + 1 - i) * C ((n + 1).choose i : ℝ) := by
      rw [add_pow, sum_range_succ]
      simp only [Nat.choose_self, Nat.sub_self, pow_zero, mul_one, Nat.cast_one,
        add_sub_cancel_right]
      refine sum_congr rfl fun i _ ↦ ?_
      rw [C_eq_natCast]
    have hdeg2 : (C a * ((X + C c) ^ (n + 1) - X ^ (n + 1))).natDegree ≤ n := by
      refine natDegree_mul_le.trans ?_
      rw [natDegree_C, zero_add, hpow_sub]
      refine natDegree_sum_le_of_forall_le _ _ fun i hi ↦ ?_
      have hi_le : i ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hi)
      have hterm :
          X ^ i * C c ^ (n + 1 - i) * C ((n + 1).choose i : ℝ) =
            C (c ^ (n + 1 - i) * ((n + 1).choose i : ℝ)) * X ^ i := by
        simp only [C_pow, C_mul]
        ring
      rw [hterm]
      exact (natDegree_C_mul_X_pow_le _ i).trans hi_le
    rw [hcomp_eq, Nat.succ_sub_one]
    exact (natDegree_add_le_of_le hdeg1 hdeg2).trans (max_le le_rfl le_rfl)

private lemma natDegree_bdPolyOp_le (α β ξ η : ℝ) (Q : Polynomial ℝ) :
    (bdPolyOp α β ξ η Q).natDegree ≤ Q.natDegree := by
  by_cases hQ0 : Q.natDegree = 0
  · rw [eq_C_of_natDegree_le_zero hQ0.le]
    simp [bdPolyOp]
  · have hQ_pos : 1 ≤ Q.natDegree := Nat.pos_of_ne_zero hQ0
    have h1 : (Q.comp (X + 1) - Q).natDegree ≤ Q.natDegree - 1 := by
      simpa using natDegree_comp_X_add_C_sub_le (1 : ℝ) Q.natDegree Q le_rfl
    have h2 : (Q.comp (X - 1) - Q).natDegree ≤ Q.natDegree - 1 := by
      simpa [sub_eq_add_neg, C_neg] using
        natDegree_comp_X_add_C_sub_le (-1 : ℝ) Q.natDegree Q le_rfl
    have hlin1 : (C α + C β * X).natDegree ≤ 1 :=
      (natDegree_add_le_of_le (natDegree_C α).le
        (natDegree_mul_le.trans (by rw [natDegree_C, natDegree_X, zero_add]))).trans (by simp)
    have hlin2 : (C ξ + C η * X).natDegree ≤ 1 :=
      (natDegree_add_le_of_le (natDegree_C ξ).le
        (natDegree_mul_le.trans (by rw [natDegree_C, natDegree_X, zero_add]))).trans (by simp)
    have hm1 : ((C α + C β * X) * (Q.comp (X + 1) - Q)).natDegree ≤ Q.natDegree :=
      natDegree_mul_le.trans (by omega)
    have hm2 : ((C ξ + C η * X) * (Q.comp (X - 1) - Q)).natDegree ≤ Q.natDegree :=
      natDegree_mul_le.trans (by omega)
    rw [bdPolyOp]
    exact (natDegree_add_le_of_le (natDegree_add_le_of_le hm1 hm2) le_rfl).trans (by simp)

private lemma exists_span_poly_basis (d : ℕ) (K : Fin (d + 1) → Polynomial ℝ)
    (hdeg : ∀ m : Fin (d + 1), (K m).natDegree = (m : ℕ))
    (hne : ∀ m : Fin (d + 1), K m ≠ 0) :
    ∀ k : ℕ, k ≤ d → ∀ R : Polynomial ℝ, R.natDegree ≤ k →
      ∃ c : Fin (d + 1) → ℝ,
        (∀ j : Fin (d + 1), k < (j : ℕ) → c j = 0) ∧
        R = ∑ j : Fin (d + 1), c j • K j := by
  intro k
  induction k with
  | zero =>
    intro hk R hR
    let k0 : Fin (d + 1) := ⟨0, Nat.succ_pos d⟩
    have hlc0 : (K k0).coeff 0 ≠ 0 := by
      have hk0_deg : (K k0).natDegree = 0 := hdeg k0
      rw [← hk0_deg, coeff_natDegree]
      exact leadingCoeff_ne_zero.mpr (hne k0)
    let a : ℝ := R.coeff 0 / (K k0).coeff 0
    have hR_eq : R = a • K k0 := by
      rw [eq_C_of_natDegree_le_zero hR, eq_C_of_natDegree_le_zero (hdeg k0).le, smul_eq_C_mul,
        ← C_mul]
      congr 1
      dsimp [k0, a]
      exact (div_mul_cancel₀ _ hlc0).symm
    refine ⟨fun j ↦ if j = k0 then a else 0, fun j hj ↦ ?_, ?_⟩
    · have hj0 : j ≠ k0 := fun h ↦ by subst h; simp [k0] at hj
      simp [hj0]
    · simp [hR_eq]
  | succ k ih =>
    intro hk R hR
    let ks : Fin (d + 1) := ⟨k + 1, Nat.succ_lt_succ (Nat.lt_of_succ_le hk)⟩
    have hlcs : (K ks).coeff (k + 1) ≠ 0 := by
      have hks_deg : (K ks).natDegree = k + 1 := hdeg ks
      rw [← hks_deg, coeff_natDegree]
      exact leadingCoeff_ne_zero.mpr (hne ks)
    let a : ℝ := R.coeff (k + 1) / (K ks).coeff (k + 1)
    let R' : Polynomial ℝ := R - a • K ks
    have hR'_deg : R'.natDegree ≤ k := by
      rw [natDegree_le_iff_coeff_eq_zero]
      intro i hi
      rcases eq_or_lt_of_le (Nat.succ_le_of_lt hi) with rfl | hgt
      · simp only [R', coeff_sub, smul_eq_C_mul, coeff_C_mul, a]
        rw [div_mul_cancel₀ _ hlcs, sub_self]
      · have hiR : R.coeff i = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
        have hiK : (K ks).coeff i = 0 :=
          coeff_eq_zero_of_natDegree_lt (by rw [hdeg ks]; exact hgt)
        simp [R', hiR, hiK]
    obtain ⟨c', hc'_supp, hc'_sum⟩ := ih (Nat.le_of_succ_le hk) R' hR'_deg
    refine ⟨fun j ↦ if j = ks then a else c' j, fun j hj ↦ ?_, ?_⟩
    · have hj_ne : j ≠ ks := fun h ↦ by subst h; simp [ks] at hj
      dsimp only
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hj_ne]
      exact hc'_supp j (by omega)
    · have hsum_split :
          (∑ j : Fin (d + 1), (if j = ks then a else c' j) • K j) =
            a • K ks + ∑ j : Fin (d + 1), c' j • K j := by
        have hks0 : c' ks = 0 := hc'_supp ks (by simp [ks])
        have hterm :
            (∑ j : Fin (d + 1), (if j = ks then a else c' j) • K j) =
              (∑ j : Fin (d + 1), if j = ks then a • K j else 0) +
                ∑ j : Fin (d + 1), c' j • K j := by
          rw [← sum_add_distrib]
          refine sum_congr rfl fun j _ ↦ ?_
          by_cases hj : j = ks
          · subst hj; simp [hks0]
          · simp [hj]
        simpa using hterm
      rw [hsum_split, ← hc'_sum]
      dsimp [R']
      abel

private lemma l2Inner_eval_self_ne_zero (d : ℕ) (π : Fin (d + 1) → ℝ)
    (hπ_pos : ∀ x : Fin (d + 1), 0 < π x) (Q : Polynomial ℝ)
    (hQ_deg : Q.natDegree ≤ d) (hQ_ne : Q ≠ 0) :
    l2Inner π (fun x : Fin (d + 1) ↦ Q.eval (x : ℝ))
      (fun x : Fin (d + 1) ↦ Q.eval (x : ℝ)) ≠ 0 := by
  intro h0
  rw [l2Inner_def] at h0
  have hterm0 :
      ∀ x ∈ (univ : Finset (Fin (d + 1))), π x * (Q.eval (x : ℝ) * Q.eval (x : ℝ)) = 0 :=
    (sum_eq_zero_iff_of_nonneg fun x _ ↦
      mul_nonneg (hπ_pos x).le (mul_self_nonneg (Q.eval (x : ℝ)))).mp h0
  have hroot : ∀ x : Fin (d + 1), (x : ℝ) ∈ Q.roots := by
    intro x
    rw [mem_roots hQ_ne, IsRoot.def]
    have hx := hterm0 x (mem_univ x)
    have hmul : Q.eval (x : ℝ) * Q.eval (x : ℝ) = 0 :=
      (mul_eq_zero.mp hx).resolve_left (hπ_pos x).ne'
    exact mul_self_eq_zero.mp hmul
  let pts : Finset ℝ := univ.image (fun x : Fin (d + 1) ↦ (x : ℝ))
  have hinj : Function.Injective (fun x : Fin (d + 1) ↦ (x : ℝ)) :=
    Nat.cast_injective.comp Fin.val_injective
  have hcard_pts : pts.card = d + 1 := by
    rw [card_image_of_injective univ hinj, card_fin]
  have hsub : pts ⊆ Q.roots.toFinset := Finset.subset_iff.mpr fun r hr ↦ by
    rw [mem_image] at hr
    obtain ⟨x, _, rfl⟩ := hr
    exact Multiset.mem_toFinset.mpr (hroot x)
  have hcard_le : pts.card ≤ Q.natDegree :=
    (Finset.card_le_card hsub).trans ((Multiset.toFinset_card_le Q.roots).trans (card_roots' Q))
  omega

/-- Orthogonal polynomial eigenfunction theorem for birth-death chains with affine transition
rates: if $P$ is a birth-death matrix on $\{0, \dots, d\}$ with $p(x) = \alpha + \beta x$,
$q(x) = \xi + \eta x$, $q(0) = 0$, $p(d) = 0$, strictly positive stationary measure $\pi$, and
$(K_m)_{m=0}^d$ is a sequence of nonzero polynomials of exact degree $\deg(K_m) = m$ pairwise
orthogonal under $\langle \cdot, \cdot \rangle_\pi$, then every $K_m$ restricts to an eigenvector
of $P$. -/
public theorem eigenvec_of_birthDeath_affine_orth (d : ℕ) (p q : ℕ → ℝ) (α β ξ η : ℝ)
    (hp_aff : ∀ x : ℕ, x ≤ d → p x = α + β * (x : ℝ))
    (hq_aff : ∀ x : ℕ, x ≤ d → q x = ξ + η * (x : ℝ))
    (hq0 : q 0 = 0) (hpd : p d = 0)
    (π : Fin (d + 1) → ℝ) (hstat : IsStationaryMeasure (birthDeathMatrix d p q) π)
    (hπ_pos : ∀ x : Fin (d + 1), 0 < π x)
    (K : Fin (d + 1) → Polynomial ℝ)
    (hdeg : ∀ m : Fin (d + 1), (K m).natDegree = (m : ℕ))
    (hne : ∀ m : Fin (d + 1), K m ≠ 0)
    (horth : ∀ m k : Fin (d + 1), m ≠ k →
      l2Inner π (fun x : Fin (d + 1) ↦ (K m).eval (x : ℝ))
        (fun x : Fin (d + 1) ↦ (K k).eval (x : ℝ)) = 0) :
    ∀ m : Fin (d + 1), ∃ lam : ℝ,
      birthDeathMatrix d p q *ᵥ (fun x : Fin (d + 1) ↦ (K m).eval (x : ℝ)) =
        lam • (fun x : Fin (d + 1) ↦ (K m).eval (x : ℝ)) := by
  let P := birthDeathMatrix d p q
  have hrev : IsReversibleMeasure P π :=
    isReversibleMeasure_of_isStationaryMeasure_birthDeath d p q π hstat hq0
  let φ : Fin (d + 1) → Fin (d + 1) → ℝ := fun m x ↦ (K m).eval (x : ℝ)
  have hP_op : ∀ Q : Polynomial ℝ,
      P *ᵥ (fun x : Fin (d + 1) ↦ Q.eval (x : ℝ)) =
        fun x : Fin (d + 1) ↦ (bdPolyOp α β ξ η Q).eval (x : ℝ) := by
    intro Q
    ext x
    have hx_le : (x : ℕ) ≤ d := Nat.lt_succ_iff.mp x.isLt
    rw [birthDeathMatrix_mulVec_apply d p q hq0 hpd (fun n ↦ Q.eval (n : ℝ)) x,
      eval_bdPolyOp α β ξ η Q (x : ℝ), hp_aff (x : ℕ) hx_le, hq_aff (x : ℕ) hx_le]
    have hq0' : ξ + η * (0 : ℝ) = 0 := by
      have h0 := hq_aff 0 (Nat.zero_le d)
      simpa [hq0] using h0.symm
    have hplus : ((x : ℕ) + 1 : ℕ) = ((x : ℝ) + 1) := by push_cast; rfl
    rw [hplus]
    by_cases hx0 : (x : ℕ) = 0
    · rw [hx0]
      simp only [Nat.cast_zero, tsub_zero, hq0', zero_mul, add_zero]
    · have hminus : (((x : ℕ) - 1 : ℕ) : ℝ) = (x : ℝ) - 1 := by
        rw [Nat.cast_sub (Nat.pos_of_ne_zero hx0), Nat.cast_one]
      rw [hminus]
  intro m
  have hm_le : (m : ℕ) ≤ d := Nat.lt_succ_iff.mp m.isLt
  have hdeg_op : (bdPolyOp α β ξ η (K m)).natDegree ≤ (m : ℕ) :=
    (natDegree_bdPolyOp_le α β ξ η (K m)).trans (by rw [hdeg m])
  obtain ⟨c, hc_supp, hc_sum⟩ := exists_span_poly_basis d K hdeg hne (m : ℕ) hm_le
    (bdPolyOp α β ξ η (K m)) hdeg_op
  have hPm_expand : P *ᵥ φ m = ∑ j : Fin (d + 1), c j • φ j := by
    rw [show φ m = fun x : Fin (d + 1) ↦ (K m).eval (x : ℝ) from rfl, hP_op (K m), hc_sum]
    ext x
    rw [← coe_evalRingHom, map_sum]
    simp [φ]
  have hc_zero : ∀ j : Fin (d + 1), j ≠ m → c j = 0 := by
    intro j hjm
    rcases lt_trichotomy (j : ℕ) (m : ℕ) with hj_lt | hj_eq | hj_gt
    · have hj_le : (j : ℕ) ≤ d := Nat.lt_succ_iff.mp j.isLt
      have hdeg_j : (bdPolyOp α β ξ η (K j)).natDegree ≤ (j : ℕ) :=
        (natDegree_bdPolyOp_le α β ξ η (K j)).trans (by rw [hdeg j])
      obtain ⟨b, hb_supp, hb_sum⟩ := exists_span_poly_basis d K hdeg hne (j : ℕ) hj_le
        (bdPolyOp α β ξ η (K j)) hdeg_j
      have hPj_expand : P *ᵥ φ j = ∑ i : Fin (d + 1), b i • φ i := by
        rw [show φ j = fun x : Fin (d + 1) ↦ (K j).eval (x : ℝ) from rfl, hP_op (K j), hb_sum]
        ext x
        rw [← coe_evalRingHom, map_sum]
        simp [φ]
      have hinner_zero : l2Inner π (P *ᵥ φ m) (φ j) = 0 := by
        rw [l2Inner_mulVec_eq hrev, hPj_expand]
        simp only [l2Inner_def, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_sum]
        rw [sum_comm]
        refine sum_eq_zero fun i _ ↦ ?_
        by_cases hi_le : (i : ℕ) ≤ (j : ℕ)
        · have him : i ≠ m := fun h ↦ by subst h; omega
          have horth_mi := horth m i him.symm
          rw [l2Inner_def] at horth_mi
          have hfac :
              (∑ x : Fin (d + 1), π x * (φ m x * (b i * φ i x))) =
                b i * ∑ x : Fin (d + 1), π x * (φ m x * φ i x) := by
            rw [mul_sum]
            exact sum_congr rfl fun x _ ↦ by ring
          rw [hfac, horth_mi, mul_zero]
        · have hbi0 : b i = 0 := hb_supp i (by omega)
          simp [hbi0]
      have hinner_cj : l2Inner π (P *ᵥ φ m) (φ j) = c j * l2Inner π (φ j) (φ j) := by
        rw [hPm_expand]
        simp only [l2Inner_def, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        simp_rw [sum_mul, mul_sum]
        rw [sum_comm, sum_eq_single j]
        · exact sum_congr rfl fun x _ ↦ by ring
        · intro i _ hij
          have horth_ij := horth i j hij
          rw [l2Inner_def] at horth_ij
          have hfac :
              (∑ x : Fin (d + 1), π x * (c i * φ i x * φ j x)) =
                c i * ∑ x : Fin (d + 1), π x * (φ i x * φ j x) := by
            rw [mul_sum]
            exact sum_congr rfl fun x _ ↦ by ring
          rw [hfac, horth_ij, mul_zero]
        · intro hmem
          exact absurd (mem_univ j) hmem
      have hnorm_ne : l2Inner π (φ j) (φ j) ≠ 0 :=
        l2Inner_eval_self_ne_zero d π hπ_pos (K j)
          (by rw [hdeg j]; exact Nat.lt_succ_iff.mp j.isLt) (hne j)
      rw [hinner_cj] at hinner_zero
      exact (mul_eq_zero.mp hinner_zero).resolve_right hnorm_ne
    · exact absurd (Fin.ext hj_eq) hjm
    · exact hc_supp j hj_gt
  refine ⟨c m, ?_⟩
  rw [hPm_expand, sum_eq_single m]
  · intro j _ hjm
    rw [hc_zero j hjm, zero_smul]
  · intro hmem
    exact absurd (mem_univ m) hmem

end PolyOp

end Matrix
