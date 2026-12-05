module

public import PaperLib.NumberTheory.QSeries.A2Bailey
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Auxiliary $\mathrm{A}_2^{(1)}$ Determinant Sums and Cofactor Splitting

This module defines the auxiliary $3 \times 3$ determinant sum `QSeries.A2Rational.sDetSum`
(and its specialization `QSeries.A2Rational.sAux` for rank-$3$ cylindric partition profiles
`(c₀, c₁, c₂)`), proves its $(c_1, c_2, M, N) \leftrightarrow (c_2, c_1, N, M)$ symmetry
`QSeries.A2Rational.sDetSum_swap` and positive-profile $\mathrm{A}_2^{(1)}$ Bailey-tree step
`QSeries.A2Rational.sDetSum_step_all_pos`, and establishes the cofactor-splitting identity
`QSeries.A2Rational.p1Sum_sub_p2Sum_eq_sDetSum` along the `c₂ = 0` (`ρ = ![r₁, 1, 0]`) boundary.

## Main declarations

* `QSeries.A2Rational.lVec`, `QSeries.A2Rational.prefExp`, `QSeries.A2Rational.detMat`,
  `QSeries.A2Rational.detTerm`, `QSeries.A2Rational.sDetSum`: the auxiliary $3 \times 3$
  determinant sum over zero-sum integer triples and its box-widening invariance
  `sDetSum_eq_sum_Icc`.
* `QSeries.A2Rational.profileRho`, `QSeries.A2Rational.sAux`: specialization to rank-$3$
  cylindric partition profiles `(c₀, c₁, c₂)`.
* `QSeries.A2Rational.sDetSum_swap`, `QSeries.A2Rational.sDetSum_step_all_pos`: transpose-reversal
  symmetry and the $(c_0, c_1, c_2) \to (c_0 + 1, c_1 + 1, c_2 + 1)$ Bailey-tree step.
* `QSeries.A2Rational.p1Term`, `QSeries.A2Rational.p2Term`, `QSeries.A2Rational.p1Sum`,
  `QSeries.A2Rational.p2Sum`, `QSeries.A2Rational.p1Term_sub_p2Term_eq_detTerm`,
  `QSeries.A2Rational.p1Sum_sub_p2Sum_eq_sDetSum`: cofactor-split sums for `c₂ = 0` and their
  box-widening lemmas `p1Sum_eq_sum_Icc`, `p2Sum_eq_sum_Icc`.
* `QSeries.A2Rational.sum_Icc_sq_eq_of_support`, `QSeries.A2Rational.sum_Icc_sq_reindex`,
  `QSeries.A2Rational.swap_range_Icc_three`: finite-support box widening, lattice reindexing,
  and `(m, n) ↔ (l₀, l₁, γ)` summation interchange helpers.
* `QSeries.A2Rational.sDetSum_rat_half_zero_witness`,
  `QSeries.A2Rational.p1Sum_sub_p2Sum_rat_half_witness`: concrete non-vacuity witnesses over `ℚ`.
-/

@[expose] public section

namespace QSeries.A2Rational

open QSeries.A2Bailey

section DetSum

variable {K : Type*} [Field K]

/-- Zero-sum integer triple `![l₀, l₁, -(l₀ + l₁)]` indexed by `Fin 3`. -/
def lVec (l₀ l₁ : ℤ) : Fin 3 → ℤ := ![l₀, l₁, -(l₀ + l₁)]

/-- Explicit unfolding of `QSeries.A2Rational.lVec`. -/
theorem lVec_def (l₀ l₁ : ℤ) : lVec l₀ l₁ = ![l₀, l₁, -(l₀ + l₁)] := rfl

@[simp, grind =] theorem lVec_zero (l₀ l₁ : ℤ) : lVec l₀ l₁ 0 = l₀ := rfl

@[simp, grind =] theorem lVec_one (l₀ l₁ : ℤ) : lVec l₀ l₁ 1 = l₁ := rfl

@[simp, grind =] theorem lVec_two (l₀ l₁ : ℤ) : lVec l₀ l₁ 2 = -(l₀ + l₁) := rfl

/-- The coordinates of `lVec l₀ l₁` sum to zero. -/
theorem lVec_sum (l₀ l₁ : ℤ) : lVec l₀ l₁ 0 + lVec l₀ l₁ 1 + lVec l₀ l₁ 2 = 0 := by
  simp only [lVec_zero, lVec_one, lVec_two]; ring

/-- Prefactor exponent `(d + 3) * ∑ i, (3 * (l i * (l i - 1) / 2) - (i + 1) * l i) -
3 * (ρ 0 * l 0 + ρ 1 * l 1)` for the auxiliary $3 \times 3$ determinant sum. -/
def prefExp (d : ℤ) (ρ : Fin 3 → ℤ) (l : Fin 3 → ℤ) : ℤ :=
  (d + 3) * (∑ i : Fin 3, (3 * (l i * (l i - 1) / 2) - ((i.val : ℤ) + 1) * l i))
    - 3 * (ρ 0 * l 0 + ρ 1 * l 1)

/-- Explicit unfolding of `QSeries.A2Rational.prefExp`. -/
theorem prefExp_def (d : ℤ) (ρ l : Fin 3 → ℤ) :
    prefExp d ρ l =
      (d + 3) * (∑ i : Fin 3, (3 * (l i * (l i - 1) / 2) - ((i.val : ℤ) + 1) * l i))
        - 3 * (ρ 0 * l 0 + ρ 1 * l 1) := rfl

private lemma two_mul_ediv_two (n : ℤ) : 2 * (n * (n - 1) / 2) = n * (n - 1) :=
  Int.mul_ediv_cancel' (even_iff_two_dvd.mp (Int.even_mul_pred_self n))

/-- The $3 \times 3$ matrix appearing inside the auxiliary determinant sum `sDetSum`. -/
def detMat (q : K) (ρ : Fin 3 → ℤ) (M N : ℕ) (l : Fin 3 → ℤ) : Matrix (Fin 3) (Fin 3) K :=
  Matrix.of fun i j ↦
    q ^ ((ρ i - ρ j) * (3 * l i - ((i.val : ℤ) + 1)))
      * invQPoch q ((M : ℤ) + 3 * l i + (j.val : ℤ) - (i.val : ℤ))
      * invQPoch q ((N : ℤ) - 3 * l i + (i.val : ℤ) - (j.val : ℤ))

/-- Explicit entry formula for `QSeries.A2Rational.detMat`. -/
@[simp, grind =]
theorem detMat_apply (q : K) (ρ : Fin 3 → ℤ) (M N : ℕ) (l : Fin 3 → ℤ) (i j : Fin 3) :
    detMat q ρ M N l i j =
      q ^ ((ρ i - ρ j) * (3 * l i - ((i.val : ℤ) + 1)))
        * invQPoch q ((M : ℤ) + 3 * l i + (j.val : ℤ) - (i.val : ℤ))
        * invQPoch q ((N : ℤ) - 3 * l i + (i.val : ℤ) - (j.val : ℤ)) := rfl

/-- The $3 \times 3$ determinant term `(detMat q ρ M N l).det`. -/
def detTerm (q : K) (ρ : Fin 3 → ℤ) (M N : ℕ) (l : Fin 3 → ℤ) : K := (detMat q ρ M N l).det

/-- Explicit unfolding of `QSeries.A2Rational.detTerm`. -/
theorem detTerm_def (q : K) (ρ : Fin 3 → ℤ) (M N : ℕ) (l : Fin 3 → ℤ) :
    detTerm q ρ M N l = (detMat q ρ M N l).det := rfl

/-- The auxiliary $3 \times 3$ determinant sum over zero-sum integer triples `(l₀, l₁, -l₀-l₁)`. -/
def sDetSum (q : K) (d : ℤ) (ρ : Fin 3 → ℤ) (M N : ℕ) : K :=
  ∑ l₀ ∈ Finset.Icc (-(N : ℤ) - 2) ((N : ℤ) + 2),
    ∑ l₁ ∈ Finset.Icc (-(N : ℤ) - 2) ((N : ℤ) + 2),
      q ^ prefExp d ρ (lVec l₀ l₁) * detTerm q ρ M N (lVec l₀ l₁)

/-- Explicit unfolding of `QSeries.A2Rational.sDetSum`. -/
theorem sDetSum_def (q : K) (d : ℤ) (ρ : Fin 3 → ℤ) (M N : ℕ) :
    sDetSum q d ρ M N =
      ∑ l₀ ∈ Finset.Icc (-(N : ℤ) - 2) ((N : ℤ) + 2),
        ∑ l₁ ∈ Finset.Icc (-(N : ℤ) - 2) ((N : ℤ) + 2),
          q ^ prefExp d ρ (lVec l₀ l₁) * detTerm q ρ M N (lVec l₀ l₁) := rfl

/-- Weight vector `![c₁ + c₂ + 2, c₂ + 1, 0]` associated with profile parameters `(c₁, c₂)`. -/
def profileRho (c₁ c₂ : ℕ) : Fin 3 → ℤ := ![(c₁ + c₂ + 2 : ℤ), (c₂ + 1 : ℤ), 0]

/-- Explicit unfolding of `QSeries.A2Rational.profileRho`. -/
theorem profileRho_def (c₁ c₂ : ℕ) :
    profileRho c₁ c₂ = ![(c₁ + c₂ + 2 : ℤ), (c₂ + 1 : ℤ), 0] := rfl

@[simp, grind =] theorem profileRho_zero (c₁ c₂ : ℕ) : profileRho c₁ c₂ 0 = c₁ + c₂ + 2 := rfl

@[simp, grind =] theorem profileRho_one (c₁ c₂ : ℕ) : profileRho c₁ c₂ 1 = c₂ + 1 := rfl

@[simp, grind =] theorem profileRho_two (c₁ c₂ : ℕ) : profileRho c₁ c₂ 2 = 0 := rfl

/-- Auxiliary determinant sum $S_{M, N}$ for a rank-$3$ cylindric partition profile
`(c₀, c₁, c₂)`. -/
def sAux (q : K) (c₀ c₁ c₂ M N : ℕ) : K :=
  sDetSum q ((c₀ + c₁ + c₂ : ℕ) : ℤ) (profileRho c₁ c₂) M N

/-- Explicit unfolding of `QSeries.A2Rational.sAux`. -/
theorem sAux_def (q : K) (c₀ c₁ c₂ M N : ℕ) :
    sAux q c₀ c₁ c₂ M N = sDetSum q ((c₀ + c₁ + c₂ : ℕ) : ℤ) (profileRho c₁ c₂) M N := rfl

private lemma det_eq_sum_row (A : Matrix (Fin 3) (Fin 3) K) :
    A.det = ∑ σ : Equiv.Perm (Fin 3), ((Equiv.Perm.sign σ : ℤ) : K) * ∏ i : Fin 3, A i (σ i) := by
  rw [← Matrix.det_transpose, Matrix.det_apply']; rfl

private lemma prod_zpow_fin3 {q : K} (hq0 : q ≠ 0) (f : Fin 3 → ℤ) :
    ∏ i : Fin 3, q ^ f i = q ^ (∑ i : Fin 3, f i) := by
  simp only [Fin.prod_univ_three, Fin.sum_univ_three, zpow_add₀ hq0]

private lemma detTerm_eq_zero_of_outside (q : K) (ρ : Fin 3 → ℤ) (M N : ℕ) {l : Fin 3 → ℤ}
    (hsum : l 0 + l 1 + l 2 = 0)
    (hout : ¬ ((-(N : ℤ) - 2 ≤ l 0 ∧ l 0 ≤ (N : ℤ) + 2) ∧
               (-(N : ℤ) - 2 ≤ l 1 ∧ l 1 ≤ (N : ℤ) + 2))) :
    detTerm q ρ M N l = 0 := by
  rw [detTerm_def, det_eq_sum_row]
  refine Finset.sum_eq_zero fun σ _ ↦ ?_
  have ⟨i, hi⟩ : ∃ i : Fin 3, (N : ℤ) - 3 * l i + (i.val : ℤ) - ((σ i).val : ℤ) < 0 := by
    by_contra hall; push Not at hall
    have := hall 0; have := hall 1; have := hall 2
    have := (σ 0).isLt; have := (σ 1).isLt; have := (σ 2).isLt
    exact hout ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩
  rw [Finset.prod_eq_zero (Finset.mem_univ i)
    (by simp only [detMat_apply, invQPoch_of_neg q hi, mul_zero]), mul_zero]

/-- Widening a double `Finset.Icc` sum whenever the summand vanishes outside `[-B₀, B₀]²`. -/
theorem sum_Icc_sq_eq_of_support {f : ℤ → ℤ → K} {B₀ B : ℤ} (hB : B₀ ≤ B)
    (hsupp : ∀ l₀ l₁ : ℤ,
      ¬ ((-B₀ ≤ l₀ ∧ l₀ ≤ B₀) ∧ (-B₀ ≤ l₁ ∧ l₁ ≤ B₀)) → f l₀ l₁ = 0) :
    ∑ l₀ ∈ Finset.Icc (-B₀) B₀, ∑ l₁ ∈ Finset.Icc (-B₀) B₀, f l₀ l₁ =
      ∑ l₀ ∈ Finset.Icc (-B) B, ∑ l₁ ∈ Finset.Icc (-B) B, f l₀ l₁ := by
  have hsub : Finset.Icc (-B₀) B₀ ⊆ Finset.Icc (-B) B := Finset.Icc_subset_Icc (by omega) hB
  trans ∑ l₀ ∈ Finset.Icc (-B) B, ∑ l₁ ∈ Finset.Icc (-B₀) B₀, f l₀ l₁
  · refine Finset.sum_subset hsub fun l₀ _ hl₀ ↦ Finset.sum_eq_zero fun l₁ _ ↦ hsupp l₀ l₁ ?_
    rw [Finset.mem_Icc] at hl₀; exact fun h ↦ hl₀ h.1
  · refine Finset.sum_congr rfl fun l₀ _ ↦ Finset.sum_subset hsub fun l₁ _ hl₁ ↦ hsupp l₀ l₁ ?_
    rw [Finset.mem_Icc] at hl₁; exact fun h ↦ hl₁ h.2

/-- Widening the summation box of `QSeries.A2Rational.sDetSum` to any `B ≥ N + 2`. -/
theorem sDetSum_eq_sum_Icc (q : K) (d : ℤ) (ρ : Fin 3 → ℤ) (M N : ℕ) {B : ℤ}
    (hB : (N : ℤ) + 2 ≤ B) :
    sDetSum q d ρ M N =
      ∑ l₀ ∈ Finset.Icc (-B) B, ∑ l₁ ∈ Finset.Icc (-B) B,
        q ^ prefExp d ρ (lVec l₀ l₁) * detTerm q ρ M N (lVec l₀ l₁) := by
  rw [sDetSum_def]
  have hneg : -((N : ℤ) + 2) = -(N : ℤ) - 2 := by ring
  rw [← hneg]
  refine sum_Icc_sq_eq_of_support hB fun l₀ l₁ hout ↦ ?_
  rw [detTerm_eq_zero_of_outside q ρ M N (lVec_sum l₀ l₁)
    (by simpa [lVec_zero, lVec_one, hneg] using hout), mul_zero]

private lemma prefExp_swap (d : ℤ) (c₁ c₂ : ℕ) (l₀ l₁ : ℤ) :
    prefExp d (profileRho c₁ c₂) (lVec l₀ l₁) =
      prefExp d (profileRho c₂ c₁) (lVec (l₀ + l₁) (-l₁)) := by
  simp only [prefExp_def, Fin.sum_univ_three, lVec_zero, lVec_one, lVec_two,
    profileRho_zero, profileRho_one, Fin.val_zero, Fin.val_one, Fin.val_two,
    Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat]
  have := two_mul_ediv_two l₀; have := two_mul_ediv_two l₁
  have := two_mul_ediv_two (-(l₀ + l₁)); have := two_mul_ediv_two (l₀ + l₁)
  have := two_mul_ediv_two (-l₁); have := two_mul_ediv_two (-l₀)
  rw [show -(l₀ + l₁ + -l₁) = -l₀ by ring]
  have hsum_tri :
      3 * (l₀ * (l₀ - 1) / 2) - (0 + 1) * l₀
        + (3 * (l₁ * (l₁ - 1) / 2) - (1 + 1) * l₁)
        + (3 * (-(l₀ + l₁) * (-(l₀ + l₁) - 1) / 2) - (2 + 1) * -(l₀ + l₁))
      = 3 * ((l₀ + l₁) * (l₀ + l₁ - 1) / 2) - (0 + 1) * (l₀ + l₁)
        + (3 * (-l₁ * (-l₁ - 1) / 2) - (1 + 1) * -l₁)
        + (3 * (-l₀ * (-l₀ - 1) / 2) - (2 + 1) * -l₀) := by linarith
  rw [hsum_tri]; ring

private lemma detTerm_swap {q : K} (hq0 : q ≠ 0) (c₁ c₂ M N : ℕ) (l₀ l₁ : ℤ) :
    detTerm q (profileRho c₁ c₂) M N (lVec l₀ l₁) =
      detTerm q (profileRho c₂ c₁) N M (lVec (l₀ + l₁) (-l₁)) := by
  let rev : Equiv.Perm (Fin 3) := Fin.revPerm
  have hrev_inv : rev * rev = 1 := by ext i; fin_cases i <;> rfl
  have hrev_app : ∀ i : Fin 3, rev (rev i) = i := fun i ↦ by fin_cases i <;> rfl
  have hrev_val : ∀ i : Fin 3, ((rev i).val : ℤ) = 2 - (i.val : ℤ) := fun i ↦ by
    fin_cases i <;> rfl
  have hl_rev : ∀ i : Fin 3, lVec (l₀ + l₁) (-l₁) (rev i) = -lVec l₀ l₁ i := fun i ↦ by
    fin_cases i <;> simp [rev, lVec]
  have hρ_rev : ∀ i : Fin 3,
      profileRho c₂ c₁ (rev i) = (c₁ + c₂ + 2 : ℤ) - profileRho c₁ c₂ i := fun i ↦ by
    fin_cases i <;> simp [rev, profileRho] <;> ring
  rw [detTerm_def, detTerm_def, det_eq_sum_row, det_eq_sum_row]
  refine Finset.sum_nbij' (fun σ ↦ rev * σ * rev) (fun τ ↦ rev * τ * rev)
    (fun _ _ ↦ Finset.mem_univ _) (fun _ _ ↦ Finset.mem_univ _)
    (fun σ _ ↦ by ext i; simp [Equiv.Perm.mul_apply, hrev_app])
    (fun τ _ ↦ by ext i; simp [Equiv.Perm.mul_apply, hrev_app]) fun σ _ ↦ ?_
  have hsign : Equiv.Perm.sign (rev * σ * rev) = Equiv.Perm.sign σ := by
    rw [map_mul, map_mul, mul_comm (Equiv.Perm.sign rev), mul_assoc, ← map_mul,
      hrev_inv, map_one, mul_one]
  rw [hsign]
  congr 1
  have hreindex :
      ∏ i : Fin 3, detMat q (profileRho c₂ c₁) N M (lVec (l₀ + l₁) (-l₁)) i
        ((rev * σ * rev) i) =
      ∏ i : Fin 3, detMat q (profileRho c₂ c₁) N M (lVec (l₀ + l₁) (-l₁)) (rev i)
        (rev (σ i)) :=
    Fintype.prod_equiv rev _ _ fun i ↦ by simp only [Equiv.Perm.mul_apply, hrev_app]
  rw [hreindex]
  simp only [detMat_apply, Finset.prod_mul_distrib]
  have hpow :
      ∏ i : Fin 3, q ^ ((profileRho c₁ c₂ i - profileRho c₁ c₂ (σ i)) *
          (3 * lVec l₀ l₁ i - ((i.val : ℤ) + 1))) =
      ∏ i : Fin 3, q ^ ((profileRho c₂ c₁ (rev i) - profileRho c₂ c₁ (rev (σ i))) *
          (3 * lVec (l₀ + l₁) (-l₁) (rev i) - (((rev i).val : ℤ) + 1))) := by
    rw [prod_zpow_fin3 hq0, prod_zpow_fin3 hq0]
    congr 1
    have hsum_diff : ∑ i : Fin 3, (profileRho c₁ c₂ i - profileRho c₁ c₂ (σ i)) = 0 := by
      rw [Finset.sum_sub_distrib,
        Fintype.sum_equiv σ (fun i ↦ profileRho c₁ c₂ (σ i)) (fun i ↦ profileRho c₁ c₂ i)
          (fun _ ↦ rfl), sub_self]
    have hterm : ∀ i : Fin 3,
        (profileRho c₂ c₁ (rev i) - profileRho c₂ c₁ (rev (σ i))) *
            (3 * lVec (l₀ + l₁) (-l₁) (rev i) - (((rev i).val : ℤ) + 1)) =
        (profileRho c₁ c₂ i - profileRho c₁ c₂ (σ i)) *
            (3 * lVec l₀ l₁ i - ((i.val : ℤ) + 1)) +
          4 * (profileRho c₁ c₂ i - profileRho c₁ c₂ (σ i)) := fun i ↦ by
      rw [hρ_rev i, hρ_rev (σ i), hl_rev i, hrev_val i]; ring
    simp_rw [hterm]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, hsum_diff, mul_zero, add_zero]
  have hinv1 :
      ∏ i : Fin 3, invQPoch q ((M : ℤ) + 3 * lVec l₀ l₁ i + ((σ i).val : ℤ) - (i.val : ℤ)) =
      ∏ i : Fin 3, invQPoch q ((M : ℤ) - 3 * lVec (l₀ + l₁) (-l₁) (rev i) +
          ((rev i).val : ℤ) - ((rev (σ i)).val : ℤ)) :=
    Finset.prod_congr rfl fun i _ ↦ by rw [hl_rev i, hrev_val i, hrev_val (σ i)]; congr 1; ring
  have hinv2 :
      ∏ i : Fin 3, invQPoch q ((N : ℤ) - 3 * lVec l₀ l₁ i + (i.val : ℤ) - ((σ i).val : ℤ)) =
      ∏ i : Fin 3, invQPoch q ((N : ℤ) + 3 * lVec (l₀ + l₁) (-l₁) (rev i) +
          ((rev (σ i)).val : ℤ) - ((rev i).val : ℤ)) :=
    Finset.prod_congr rfl fun i _ ↦ by rw [hl_rev i, hrev_val i, hrev_val (σ i)]; congr 1; ring
  rw [hpow, hinv1, hinv2]; ring

/-- Reindexing a double `Finset.Icc` sum under an invertible map on `ℤ × ℤ` whose image of the
inner support box sits inside the outer box. -/
theorem sum_Icc_sq_reindex {f g : ℤ → ℤ → K} {B₀ B₁ B₂ : ℤ}
    (T Tinv : ℤ × ℤ → ℤ × ℤ)
    (hleft : ∀ p, Tinv (T p) = p) (hright : ∀ p, T (Tinv p) = p)
    (hmap : ∀ p : ℤ × ℤ, (-B₁ ≤ p.1 ∧ p.1 ≤ B₁) ∧ (-B₁ ≤ p.2 ∧ p.2 ≤ B₁) →
      (-B₂ ≤ (T p).1 ∧ (T p).1 ≤ B₂) ∧ (-B₂ ≤ (T p).2 ∧ (T p).2 ≤ B₂))
    (hmap0 : ∀ q : ℤ × ℤ, (-B₀ ≤ q.1 ∧ q.1 ≤ B₀) ∧ (-B₀ ≤ q.2 ∧ q.2 ≤ B₀) →
      (-B₁ ≤ (Tinv q).1 ∧ (Tinv q).1 ≤ B₁) ∧ (-B₁ ≤ (Tinv q).2 ∧ (Tinv q).2 ≤ B₁))
    (hsupp : ∀ l₀ l₁ : ℤ, ¬ ((-B₀ ≤ l₀ ∧ l₀ ≤ B₀) ∧ (-B₀ ≤ l₁ ∧ l₁ ≤ B₀)) → g l₀ l₁ = 0)
    (heq : ∀ l₀ l₁ : ℤ, f l₀ l₁ = g (T (l₀, l₁)).1 (T (l₀, l₁)).2) :
    ∑ l₀ ∈ Finset.Icc (-B₁) B₁, ∑ l₁ ∈ Finset.Icc (-B₁) B₁, f l₀ l₁ =
      ∑ l₀ ∈ Finset.Icc (-B₂) B₂, ∑ l₁ ∈ Finset.Icc (-B₂) B₂, g l₀ l₁ := by
  classical
  rw [← Finset.sum_product', ← Finset.sum_product']
  have hsub : (Finset.Icc (-B₁) B₁ ×ˢ Finset.Icc (-B₁) B₁).image T ⊆
      Finset.Icc (-B₂) B₂ ×ˢ Finset.Icc (-B₂) B₂ := fun q hq ↦ by
    rcases Finset.mem_image.mp hq with ⟨p, hp, rfl⟩
    simp only [Finset.mem_product, Finset.mem_Icc] at hp ⊢; exact hmap p hp
  have hinj : Set.InjOn T ↑(Finset.Icc (-B₁) B₁ ×ˢ Finset.Icc (-B₁) B₁) := fun p₁ _ p₂ _ h ↦ by
    simpa [hleft] using congrArg Tinv h
  trans ∑ p ∈ (Finset.Icc (-B₁) B₁ ×ˢ Finset.Icc (-B₁) B₁).image T, g p.1 p.2
  · rw [Finset.sum_image hinj]; exact Finset.sum_congr rfl fun p _ ↦ heq p.1 p.2
  · refine Finset.sum_subset hsub fun q _ hq ↦ hsupp q.1 q.2 fun h0 ↦ hq ?_
    refine Finset.mem_image.mpr ⟨Tinv q, ?_, hright q⟩
    simp only [Finset.mem_product, Finset.mem_Icc]; exact hmap0 q h0

/-- Symmetry of `QSeries.A2Rational.sDetSum` under `(c₁, c₂, M, N) ↔ (c₂, c₁, N, M)`. -/
theorem sDetSum_swap {q : K} (hq0 : q ≠ 0) (d : ℤ) (c₁ c₂ M N : ℕ) :
    sDetSum q d (profileRho c₁ c₂) M N = sDetSum q d (profileRho c₂ c₁) N M := by
  rw [sDetSum_eq_sum_Icc q d (profileRho c₁ c₂) M N
      (B := 2 * ((M : ℤ) + (N : ℤ) + 2)) (by omega),
    sDetSum_eq_sum_Icc q d (profileRho c₂ c₁) N M
      (B := 4 * ((M : ℤ) + (N : ℤ) + 2)) (by omega)]
  refine sum_Icc_sq_reindex (B₀ := (M : ℤ) + 2) (B₁ := 2 * ((M : ℤ) + (N : ℤ) + 2))
    (B₂ := 4 * ((M : ℤ) + (N : ℤ) + 2))
    (fun p ↦ (p.1 + p.2, -p.2)) (fun p ↦ (p.1 + p.2, -p.2))
    (fun p ↦ by ext <;> dsimp <;> ring) (fun p ↦ by ext <;> dsimp <;> ring)
    (fun p hp ↦ by dsimp; omega) (fun p hp ↦ by dsimp; omega)
    (fun l₀ l₁ hout ↦ by
      rw [detTerm_eq_zero_of_outside q (profileRho c₂ c₁) N M (lVec_sum l₀ l₁), mul_zero]
      simpa [lVec_zero, lVec_one, show -((M : ℤ) + 2) = -(M : ℤ) - 2 by ring] using hout)
    fun l₀ l₁ ↦ by
      dsimp only; rw [prefExp_swap d c₁ c₂ l₀ l₁, detTerm_swap hq0 c₁ c₂ M N l₀ l₁]

/-- Reindexing `Finset.range (M + 1) × Finset.range (N + 1)` to `Finset.Icc 0 M × Finset.Icc 0 N`
over `ℤ`. -/
theorem sum_range_sq_to_Icc (M N : ℕ) (f : ℤ → ℤ → K) :
    ∑ m ∈ Finset.range (M + 1), ∑ n ∈ Finset.range (N + 1), f (m : ℤ) (n : ℤ) =
      ∑ m ∈ Finset.Icc (0 : ℤ) M, ∑ n ∈ Finset.Icc (0 : ℤ) N, f m n := by
  refine Finset.sum_nbij' (fun m : ℕ ↦ (m : ℤ)) (fun m : ℤ ↦ m.toNat)
    (fun m hm ↦ by rw [Finset.mem_range] at hm; rw [Finset.mem_Icc]; omega)
    (fun m hm ↦ by rw [Finset.mem_Icc] at hm; rw [Finset.mem_range]; omega)
    (fun m _ ↦ Int.toNat_natCast m)
    (fun m hm ↦ by rw [Finset.mem_Icc] at hm; exact Int.toNat_of_nonneg hm.1) fun m _ ↦ ?_
  exact Finset.sum_nbij' (fun n : ℕ ↦ (n : ℤ)) (fun n : ℤ ↦ n.toNat)
    (fun n hn ↦ by rw [Finset.mem_range] at hn; rw [Finset.mem_Icc]; omega)
    (fun n hn ↦ by rw [Finset.mem_Icc] at hn; rw [Finset.mem_range]; omega)
    (fun n _ ↦ Int.toNat_natCast n)
    (fun n hn ↦ by rw [Finset.mem_Icc] at hn; exact Int.toNat_of_nonneg hn.1) fun _ _ ↦ rfl

private lemma sum_swap_2_3 {α β γ δ ε : Type*} (s₁ : Finset α) (s₂ : Finset β)
    (t₁ : Finset γ) (t₂ : Finset δ) (t₃ : Finset ε) (f : α → β → γ → δ → ε → K) :
    ∑ a ∈ s₁, ∑ b ∈ s₂, ∑ c ∈ t₁, ∑ d ∈ t₂, ∑ e ∈ t₃, f a b c d e =
      ∑ c ∈ t₁, ∑ d ∈ t₂, ∑ e ∈ t₃, ∑ a ∈ s₁, ∑ b ∈ s₂, f a b c d e := by
  rw [Finset.sum_comm]
  trans ∑ a ∈ s₁, ∑ c ∈ t₁, ∑ b ∈ s₂, ∑ d ∈ t₂, ∑ e ∈ t₃, f a b c d e
  · rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  trans ∑ a ∈ s₁, ∑ d ∈ t₂, ∑ b ∈ s₂, ∑ e ∈ t₃, f a b c d e
  · exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  trans ∑ a ∈ s₁, ∑ e ∈ t₃, ∑ b ∈ s₂, f a b c d e
  · exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
  exact Finset.sum_comm

/-- Factored interchange of a `(m, n)` range sum with a `(l₀, l₁, γ)` product sum. -/
theorem swap_range_Icc_three {γ : Type*} (M N : ℕ) (B : ℤ) (t : Finset γ)
    (C : ℤ → ℤ → γ → K) (G : ℤ → ℤ → ℤ → ℤ → γ → K) :
    ∑ m ∈ Finset.range (M + 1), ∑ n ∈ Finset.range (N + 1),
      ∑ l₀ ∈ Finset.Icc (-B) B, ∑ l₁ ∈ Finset.Icc (-B) B, ∑ c ∈ t,
        C l₀ l₁ c * G (m : ℤ) (n : ℤ) l₀ l₁ c =
    ∑ l₀ ∈ Finset.Icc (-B) B, ∑ l₁ ∈ Finset.Icc (-B) B, ∑ c ∈ t,
      C l₀ l₁ c * ∑ m ∈ Finset.Icc (0 : ℤ) M, ∑ n ∈ Finset.Icc (0 : ℤ) N, G m n l₀ l₁ c := by
  rw [sum_swap_2_3]
  refine Finset.sum_congr rfl fun l₀ _ ↦ Finset.sum_congr rfl fun l₁ _ ↦
    Finset.sum_congr rfl fun c _ ↦ ?_
  simp only [← Finset.mul_sum]
  exact congrArg (C l₀ l₁ c * ·) (sum_range_sq_to_Icc M N fun m n ↦ G m n l₀ l₁ c)

/-- Exponent identity used in `sDetSum_step_all_pos`. -/
private lemma a2_step_all_pos_exp (d : ℤ) (ρ : Fin 3 → ℤ) (l₀ l₁ : ℤ) (σ : Equiv.Perm (Fin 3)) :
    let a : Fin 3 → ℤ := fun i ↦ 3 * lVec l₀ l₁ i + ((σ i).val : ℤ) - (i.val : ℤ)
    prefExp d ρ (lVec l₀ l₁)
      + (∑ i : Fin 3, (ρ i - ρ (σ i)) * (3 * lVec l₀ l₁ i - ((i.val : ℤ) + 1)))
      + -(a 0 * a 1 + a 1 * a 2 + a 2 * a 0) =
    prefExp (d + 3) (fun i ↦ ρ i + ![2, 1, 0] i) (lVec l₀ l₁)
      + ∑ i : Fin 3, ((ρ i + ![2, 1, 0] i) - (ρ (σ i) + ![2, 1, 0] (σ i))) *
          (3 * lVec l₀ l₁ i - ((i.val : ℤ) + 1)) := by
  intro a
  have := two_mul_ediv_two l₀; have := two_mul_ediv_two l₁
  have := two_mul_ediv_two (-(l₀ + l₁))
  have hσsum1 : ((σ 0).val : ℤ) + ((σ 1).val : ℤ) + ((σ 2).val : ℤ) = 0 + 1 + 2 := by
    have h := Fintype.sum_equiv σ (fun i : Fin 3 ↦ ((σ i).val : ℤ))
      (fun i : Fin 3 ↦ (i.val : ℤ)) (fun _ ↦ rfl)
    simpa [Fin.sum_univ_three] using h
  have hσsum2 : ((σ 0).val : ℤ) ^ 2 + ((σ 1).val : ℤ) ^ 2 + ((σ 2).val : ℤ) ^ 2 = 0 + 1 + 4 := by
    have h := Fintype.sum_equiv σ (fun i : Fin 3 ↦ ((σ i).val : ℤ) ^ 2)
      (fun i : Fin 3 ↦ (i.val : ℤ) ^ 2) (fun _ ↦ rfl)
    simpa [Fin.sum_univ_three] using h
  have hw : ∀ i : Fin 3, (![2, 1, 0] : Fin 3 → ℤ) i = 2 - (i.val : ℤ) := fun i ↦ by
    fin_cases i <;> rfl
  simp only [prefExp_def, Fin.sum_univ_three, hw, a, lVec_zero, lVec_one, lVec_two,
    Fin.val_zero, Fin.val_one, Fin.val_two, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat]
  nlinarith

/-- Bailey-tree step shifting `(d, ρ) ↦ (d + 3, ρ + ![2, 1, 0])`, corresponding to
`(c₀, c₁, c₂) ↦ (c₀ + 1, c₁ + 1, c₂ + 1)`. -/
theorem sDetSum_step_all_pos {q : K} (hq0 : q ≠ 0) (hq : ∀ n : ℕ, 1 - q ^ (n + 1) ≠ 0)
    (d : ℤ) (ρ : Fin 3 → ℤ) (M N : ℕ) :
    invQPoch q ((M + N : ℕ) : ℤ) *
      ∑ m ∈ Finset.range (M + 1), ∑ n ∈ Finset.range (N + 1),
        q ^ ((m : ℤ) ^ 2 - (m : ℤ) * (n : ℤ) + (n : ℤ) ^ 2)
          * invQPoch q ((M : ℤ) - m) * invQPoch q ((N : ℤ) - n)
          * TauCeti.qPochhammer q q (m + n) * sDetSum q d ρ m n
    = sDetSum q (d + 3) (fun i ↦ ρ i + ![2, 1, 0] i) M N := by
  let B : ℤ := (N : ℤ) + 2
  rw [sDetSum_eq_sum_Icc q (d + 3) (fun i ↦ ρ i + ![2, 1, 0] i) M N (B := B) le_rfl]
  have hprep :
      ∑ m ∈ Finset.range (M + 1), ∑ n ∈ Finset.range (N + 1),
        q ^ ((m : ℤ) ^ 2 - (m : ℤ) * (n : ℤ) + (n : ℤ) ^ 2)
          * invQPoch q ((M : ℤ) - m) * invQPoch q ((N : ℤ) - n)
          * TauCeti.qPochhammer q q (m + n) * sDetSum q d ρ m n =
      ∑ m ∈ Finset.range (M + 1), ∑ n ∈ Finset.range (N + 1),
        ∑ l₀ ∈ Finset.Icc (-B) B, ∑ l₁ ∈ Finset.Icc (-B) B, ∑ σ : Equiv.Perm (Fin 3),
          (q ^ prefExp d ρ (lVec l₀ l₁) * ((Equiv.Perm.sign σ : ℤ) : K) *
            (∏ i : Fin 3, q ^ ((ρ i - ρ (σ i)) * (3 * lVec l₀ l₁ i - ((i.val : ℤ) + 1))))) *
          (q ^ ((m : ℤ) ^ 2 - (m : ℤ) * (n : ℤ) + (n : ℤ) ^ 2)
            * TauCeti.qPochhammer q q ((m : ℤ) + (n : ℤ)).toNat
            * invQPoch q ((M : ℤ) - m) * invQPoch q ((N : ℤ) - n)
            * (∏ i : Fin 3,
                invQPoch q ((m : ℤ) + (3 * lVec l₀ l₁ i + ((σ i).val : ℤ) - (i.val : ℤ))) *
                invQPoch q ((n : ℤ) - (3 * lVec l₀ l₁ i + ((σ i).val : ℤ) - (i.val : ℤ))))) := by
    refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun n hn ↦ ?_
    rw [sDetSum_eq_sum_Icc q d ρ m n (B := B) (by rw [Finset.mem_range] at hn; omega)]
    simp only [detTerm_def, det_eq_sum_row, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l₀ _ ↦ Finset.sum_congr rfl fun l₁ _ ↦
      Finset.sum_congr rfl fun σ _ ↦ ?_
    simp only [detMat_apply, Finset.prod_mul_distrib,
      show ((m : ℤ) + (n : ℤ)).toNat = m + n by omega]
    have harg : ∀ i : Fin 3,
        (m : ℤ) + 3 * lVec l₀ l₁ i + ((σ i).val : ℤ) - (i.val : ℤ) =
          (m : ℤ) + (3 * lVec l₀ l₁ i + ((σ i).val : ℤ) - (i.val : ℤ)) ∧
        (n : ℤ) - 3 * lVec l₀ l₁ i + (i.val : ℤ) - ((σ i).val : ℤ) =
          (n : ℤ) - (3 * lVec l₀ l₁ i + ((σ i).val : ℤ) - (i.val : ℤ)) := fun _ ↦ by omega
    simp_rw [(harg _).1, (harg _).2]; ring
  rw [hprep, swap_range_Icc_three M N B Finset.univ
    (fun l₀ l₁ (σ : Equiv.Perm (Fin 3)) ↦
      q ^ prefExp d ρ (lVec l₀ l₁) * ((Equiv.Perm.sign σ : ℤ) : K) *
        ∏ i : Fin 3, q ^ ((ρ i - ρ (σ i)) * (3 * lVec l₀ l₁ i - ((i.val : ℤ) + 1))))
    (fun m n l₀ l₁ (σ : Equiv.Perm (Fin 3)) ↦
      q ^ (m ^ 2 - m * n + n ^ 2) * TauCeti.qPochhammer q q (m + n).toNat
        * invQPoch q ((M : ℤ) - m) * invQPoch q ((N : ℤ) - n)
        * ∏ i : Fin 3,
            invQPoch q (m + (3 * lVec l₀ l₁ i + ((σ i).val : ℤ) - (i.val : ℤ))) *
            invQPoch q (n - (3 * lVec l₀ l₁ i + ((σ i).val : ℤ) - (i.val : ℤ)))),
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun l₀ _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun l₁ _ ↦ ?_
  rw [detTerm_def, det_eq_sum_row, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  let a : Fin 3 → ℤ := fun i ↦ 3 * lVec l₀ l₁ i + ((σ i).val : ℤ) - (i.val : ℤ)
  have hasum : a 0 + a 1 + a 2 = 0 := by
    have hσsum1 : ((σ 0).val : ℤ) + ((σ 1).val : ℤ) + ((σ 2).val : ℤ) = 0 + 1 + 2 := by
      have h := Fintype.sum_equiv σ (fun i : Fin 3 ↦ ((σ i).val : ℤ))
        (fun i : Fin 3 ↦ (i.val : ℤ)) (fun _ ↦ rfl)
      simpa [Fin.sum_univ_three] using h
    simp only [a, lVec_zero, lVec_one, lVec_two, Fin.val_zero, Fin.val_one, Fin.val_two,
      Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat]; linarith
  have ha : ∃ i : Fin 3, a i ≤ 0 := by
    by_contra hall; push Not at hall; have := hall 0; have := hall 1; have := hall 2; omega
  have hb : ∃ j : Fin 3, (0 : ℤ) - a j ≤ 0 := by
    by_contra hall; push Not at hall; have := hall 0; have := hall 1; have := hall 2; omega
  have hmaster := master_a2_bailey hq0 hq M N 0 a ha hb
  simp only [Nat.cast_zero, add_zero, sub_zero, zero_mul, hasum, zero_sub,
    sq, mul_zero, sub_self] at hmaster
  have hinner :
      ∑ m ∈ Finset.Icc (0 : ℤ) M, ∑ n ∈ Finset.Icc (0 : ℤ) N,
        q ^ (m ^ 2 - m * n + n ^ 2) * TauCeti.qPochhammer q q (m + n).toNat
          * invQPoch q ((M : ℤ) - m) * invQPoch q ((N : ℤ) - n)
          * (∏ i : Fin 3, invQPoch q (m + a i) * invQPoch q (n - a i)) =
      q ^ (-(a 0 * a 1 + a 1 * a 2 + a 2 * a 0)) * TauCeti.qPochhammer q q (M + N)
        * (∏ i : Fin 3, invQPoch q ((M : ℤ) + a i) * invQPoch q ((N : ℤ) - a i)) := by
    simpa only [sub_eq_add_neg, sq] using hmaster
  change invQPoch q ((M + N : ℕ) : ℤ) *
      ((q ^ prefExp d ρ (lVec l₀ l₁) * ((Equiv.Perm.sign σ : ℤ) : K) *
        (∏ i : Fin 3, q ^ ((ρ i - ρ (σ i)) * (3 * lVec l₀ l₁ i - ((i.val : ℤ) + 1))))) *
        ∑ m ∈ Finset.Icc (0 : ℤ) M, ∑ n ∈ Finset.Icc (0 : ℤ) N,
          q ^ (m ^ 2 - m * n + n ^ 2) * TauCeti.qPochhammer q q (m + n).toNat
            * invQPoch q ((M : ℤ) - m) * invQPoch q ((N : ℤ) - n)
            * (∏ i : Fin 3, invQPoch q (m + a i) * invQPoch q (n - a i))) = _
  rw [hinner]
  have hcancel : invQPoch q ((M + N : ℕ) : ℤ) * TauCeti.qPochhammer q q (M + N) = 1 := by
    rw [invQPoch_natCast, inv_mul_cancel₀ (qPochhammer_self_ne_zero hq (M + N))]
  have hmul :
      invQPoch q ((M + N : ℕ) : ℤ) * TauCeti.qPochhammer q q (M + N) *
      (q ^ prefExp d ρ (lVec l₀ l₁)
        * (∏ i : Fin 3, q ^ ((ρ i - ρ (σ i)) * (3 * lVec l₀ l₁ i - ((i.val : ℤ) + 1))))
        * q ^ (-(a 0 * a 1 + a 1 * a 2 + a 2 * a 0))) =
      q ^ prefExp (d + 3) (fun i ↦ ρ i + ![2, 1, 0] i) (lVec l₀ l₁)
        * ∏ i : Fin 3, q ^ (((ρ i + ![2, 1, 0] i) - (ρ (σ i) + ![2, 1, 0] (σ i))) *
            (3 * lVec l₀ l₁ i - ((i.val : ℤ) + 1))) := by
    rw [hcancel, one_mul, prod_zpow_fin3 hq0, prod_zpow_fin3 hq0, ← zpow_add₀ hq0,
      ← zpow_add₀ hq0, ← zpow_add₀ hq0, a2_step_all_pos_exp d ρ l₀ l₁ σ]
  simp only [detMat_apply, Finset.prod_mul_distrib]
  have hinv_eq1 : ∏ i : Fin 3, invQPoch q ((M : ℤ) + a i) =
      ∏ i : Fin 3, invQPoch q ((M : ℤ) + 3 * lVec l₀ l₁ i + ((σ i).val : ℤ) - (i.val : ℤ)) :=
    Finset.prod_congr rfl fun i _ ↦ by simp only [a]; congr 1; omega
  have hinv_eq2 : ∏ i : Fin 3, invQPoch q ((N : ℤ) - a i) =
      ∏ i : Fin 3, invQPoch q ((N : ℤ) - 3 * lVec l₀ l₁ i + (i.val : ℤ) - ((σ i).val : ℤ)) :=
    Finset.prod_congr rfl fun i _ ↦ by simp only [a]; congr 1; omega
  rw [hinv_eq1, hinv_eq2]
  linear_combination
    (((Equiv.Perm.sign σ : ℤ) : K) *
      (∏ i : Fin 3, invQPoch q ((M : ℤ) + 3 * lVec l₀ l₁ i + ((σ i).val : ℤ) - (i.val : ℤ))) *
      (∏ i : Fin 3, invQPoch q ((N : ℤ) - 3 * lVec l₀ l₁ i + (i.val : ℤ) - ((σ i).val : ℤ)))) *
    hmul

end DetSum

section CofactorSplit

variable {K : Type*} [Field K]

/-- Shifted index `3 * l i - (i + 1)` used in the `c₂ = 0` cofactor splitting. -/
def xVec (l : Fin 3 → ℤ) (i : Fin 3) : ℤ := 3 * l i - ((i.val : ℤ) + 1)

/-- Explicit unfolding of `QSeries.A2Rational.xVec`. -/
theorem xVec_def (l : Fin 3 → ℤ) (i : Fin 3) : xVec l i = 3 * l i - ((i.val : ℤ) + 1) := rfl

/-- Centered index `xVec l i + 2 = 3 * l i - i + 1` (summing to `0` when `l 0 + l 1 + l 2 = 0`). -/
def yVec (l : Fin 3 → ℤ) (i : Fin 3) : ℤ := xVec l i + 2

/-- Explicit unfolding of `QSeries.A2Rational.yVec`. -/
theorem yVec_def (l : Fin 3 → ℤ) (i : Fin 3) : yVec l i = xVec l i + 2 := rfl

@[simp, grind =] theorem yVec_zero (l₀ l₁ : ℤ) : yVec (lVec l₀ l₁) 0 = 3 * l₀ + 1 := by
  simp only [yVec, xVec, lVec_zero, Fin.val_zero, Nat.cast_zero]; ring

@[simp, grind =] theorem yVec_one (l₀ l₁ : ℤ) : yVec (lVec l₀ l₁) 1 = 3 * l₁ := by
  simp only [yVec, xVec, lVec_one, Fin.val_one, Nat.cast_one]; ring

@[simp, grind =] theorem yVec_two (l₀ l₁ : ℤ) : yVec (lVec l₀ l₁) 2 = -3 * (l₀ + l₁) - 1 := by
  simp only [yVec, xVec, lVec_two, Fin.val_two, Nat.cast_ofNat]; ring

/-- Complement pair `(j₁, j₂)` with `j₁ < j₂` in `Fin 3 \ {i}` for cofactor expansion. -/
def otherPair : Fin 3 → Fin 3 × Fin 3
  | 0 => (1, 2)
  | 1 => (0, 2)
  | 2 => (0, 1)

@[simp, grind =] theorem otherPair_zero : otherPair 0 = (1, 2) := rfl

@[simp, grind =] theorem otherPair_one : otherPair 1 = (0, 2) := rfl

@[simp, grind =] theorem otherPair_two : otherPair 2 = (0, 1) := rfl

/-- Alternating cofactor sign `(-1) ^ i.val` on `Fin 3`. -/
def cofSign : Fin 3 → K
  | 0 => 1
  | 1 => -1
  | 2 => 1

@[simp, grind =] theorem cofSign_zero : (cofSign (0 : Fin 3) : K) = 1 := rfl

@[simp, grind =] theorem cofSign_one : (cofSign (1 : Fin 3) : K) = -1 := rfl

@[simp, grind =] theorem cofSign_two : (cofSign (2 : Fin 3) : K) = 1 := rfl

/-- Numerator coefficient in the `c₂ = 0` (`ρ = ![r₁, 1, 0]`) cofactor splitting. -/
def pCoeff (q : K) (r₁ : ℤ) (l : Fin 3 → ℤ) (i : Fin 3) : K :=
  let p := otherPair i
  q ^ (r₁ * xVec l 0 + xVec l 1) * cofSign i * q ^ (-(r₁ * xVec l i)) *
    (q ^ (-xVec l p.1) - q ^ (-xVec l p.2))

/-- Explicit unfolding of `QSeries.A2Rational.pCoeff`. -/
theorem pCoeff_def (q : K) (r₁ : ℤ) (l : Fin 3 → ℤ) (i : Fin 3) :
    pCoeff q r₁ l i =
      q ^ (r₁ * xVec l 0 + xVec l 1) * cofSign i * q ^ (-(r₁ * xVec l i)) *
        (q ^ (-xVec l (otherPair i).1) - q ^ (-xVec l (otherPair i).2)) := rfl

/-- Reciprocal $q$-Pochhammer product in the `c₂ = 0` cofactor splitting. -/
def pDen (q : K) (M N : ℕ) (l : Fin 3 → ℤ) (i : Fin 3) : K :=
  let p := otherPair i
  invQPoch q ((M : ℤ) + xVec l i + 2) * invQPoch q ((N : ℤ) - xVec l i - 1)
    * invQPoch q ((M : ℤ) + xVec l p.1 + 3) * invQPoch q ((N : ℤ) - xVec l p.1 - 2)
    * invQPoch q ((M : ℤ) + xVec l p.2 + 3) * invQPoch q ((N : ℤ) - xVec l p.2 - 2)

/-- Explicit unfolding of `QSeries.A2Rational.pDen`. -/
theorem pDen_def (q : K) (M N : ℕ) (l : Fin 3 → ℤ) (i : Fin 3) :
    pDen q M N l i =
      invQPoch q ((M : ℤ) + xVec l i + 2) * invQPoch q ((N : ℤ) - xVec l i - 1)
        * invQPoch q ((M : ℤ) + xVec l (otherPair i).1 + 3)
        * invQPoch q ((N : ℤ) - xVec l (otherPair i).1 - 2)
        * invQPoch q ((M : ℤ) + xVec l (otherPair i).2 + 3)
        * invQPoch q ((N : ℤ) - xVec l (otherPair i).2 - 2) := rfl

/-- First cofactor-split summand `P₁` for the `c₂ = 0` (`ρ = ![r₁, 1, 0]`) branch. -/
def p1Term (q : K) (r₁ : ℤ) (M N : ℕ) (l : Fin 3 → ℤ) : K :=
  TauCeti.qPochhammer q q (M + N + 1) * ∑ i : Fin 3, pCoeff q r₁ l i * pDen q M N l i

/-- Second cofactor-split summand `P₂` for the `c₂ = 0` (`ρ = ![r₁, 1, 0]`) branch. -/
def p2Term (q : K) (r₁ : ℤ) (M N : ℕ) (l : Fin 3 → ℤ) : K :=
  TauCeti.qPochhammer q q (M + N + 1) *
    ∑ i : Fin 3, pCoeff q r₁ l i * q ^ (xVec l i + 1) * pDen q M N l i

/-- First cofactor-split finite sum `P₁(d, r₁; M, N)` for the `c₂ = 0` branch. -/
def p1Sum (q : K) (d r₁ : ℤ) (M N : ℕ) : K :=
  ∑ l₀ ∈ Finset.Icc (-(N : ℤ) - 2) ((N : ℤ) + 2),
    ∑ l₁ ∈ Finset.Icc (-(N : ℤ) - 2) ((N : ℤ) + 2),
      q ^ prefExp d ![r₁, 1, 0] (lVec l₀ l₁) * p1Term q r₁ M N (lVec l₀ l₁)

/-- Second cofactor-split finite sum `P₂(d, r₁; M, N)` for the `c₂ = 0` branch. -/
def p2Sum (q : K) (d r₁ : ℤ) (M N : ℕ) : K :=
  ∑ l₀ ∈ Finset.Icc (-(N : ℤ) - 2) ((N : ℤ) + 2),
    ∑ l₁ ∈ Finset.Icc (-(N : ℤ) - 2) ((N : ℤ) + 2),
      q ^ prefExp d ![r₁, 1, 0] (lVec l₀ l₁) * p2Term q r₁ M N (lVec l₀ l₁)

/-- Explicit unfolding of `QSeries.A2Rational.p1Term`. -/
theorem p1Term_def (q : K) (r₁ : ℤ) (M N : ℕ) (l : Fin 3 → ℤ) :
    p1Term q r₁ M N l =
      TauCeti.qPochhammer q q (M + N + 1) * ∑ i : Fin 3, pCoeff q r₁ l i * pDen q M N l i := rfl

/-- Explicit unfolding of `QSeries.A2Rational.p2Term`. -/
theorem p2Term_def (q : K) (r₁ : ℤ) (M N : ℕ) (l : Fin 3 → ℤ) :
    p2Term q r₁ M N l =
      TauCeti.qPochhammer q q (M + N + 1) *
        ∑ i : Fin 3, pCoeff q r₁ l i * q ^ (xVec l i + 1) * pDen q M N l i := rfl

/-- Explicit unfolding of `QSeries.A2Rational.p1Sum`. -/
theorem p1Sum_def (q : K) (d r₁ : ℤ) (M N : ℕ) :
    p1Sum q d r₁ M N =
      ∑ l₀ ∈ Finset.Icc (-(N : ℤ) - 2) ((N : ℤ) + 2),
        ∑ l₁ ∈ Finset.Icc (-(N : ℤ) - 2) ((N : ℤ) + 2),
          q ^ prefExp d ![r₁, 1, 0] (lVec l₀ l₁) * p1Term q r₁ M N (lVec l₀ l₁) := rfl

/-- Explicit unfolding of `QSeries.A2Rational.p2Sum`. -/
theorem p2Sum_def (q : K) (d r₁ : ℤ) (M N : ℕ) :
    p2Sum q d r₁ M N =
      ∑ l₀ ∈ Finset.Icc (-(N : ℤ) - 2) ((N : ℤ) + 2),
        ∑ l₁ ∈ Finset.Icc (-(N : ℤ) - 2) ((N : ℤ) + 2),
          q ^ prefExp d ![r₁, 1, 0] (lVec l₀ l₁) * p2Term q r₁ M N (lVec l₀ l₁) := rfl

private lemma pDen_eq_zero_of_outside (q : K) (M N : ℕ) {l : Fin 3 → ℤ}
    (hsum : l 0 + l 1 + l 2 = 0)
    (hout : ¬ ((-(N : ℤ) - 2 ≤ l 0 ∧ l 0 ≤ (N : ℤ) + 2) ∧
               (-(N : ℤ) - 2 ≤ l 1 ∧ l 1 ≤ (N : ℤ) + 2))) (i : Fin 3) :
    pDen q M N l i = 0 := by
  by_cases h0 : (N : ℤ) - xVec l 0 - 1 < 0
  · have h0' : (N : ℤ) - xVec l 0 - 2 < 0 := by omega
    rcases i with ⟨_ | _ | _ | _, _⟩
    · simp only [pDen, otherPair, Fin.zero_eta, invQPoch_of_neg q h0]; ring
    · change pDen q M N l 1 = 0; simp only [pDen, otherPair, invQPoch_of_neg q h0']; ring
    · change pDen q M N l 2 = 0; simp only [pDen, otherPair, invQPoch_of_neg q h0']; ring
    · omega
  by_cases h1 : (N : ℤ) - xVec l 1 - 1 < 0
  · have h1' : (N : ℤ) - xVec l 1 - 2 < 0 := by omega
    rcases i with ⟨_ | _ | _ | _, _⟩
    · simp only [pDen, otherPair, Fin.zero_eta, invQPoch_of_neg q h1']; ring
    · change pDen q M N l 1 = 0; simp only [pDen, otherPair, invQPoch_of_neg q h1]; ring
    · change pDen q M N l 2 = 0; simp only [pDen, otherPair, invQPoch_of_neg q h1']; ring
    · omega
  by_cases h2 : (N : ℤ) - xVec l 2 - 1 < 0
  · have h2' : (N : ℤ) - xVec l 2 - 2 < 0 := by omega
    rcases i with ⟨_ | _ | _ | _, _⟩
    · simp only [pDen, otherPair, Fin.zero_eta, invQPoch_of_neg q h2']; ring
    · change pDen q M N l 1 = 0; simp only [pDen, otherPair, invQPoch_of_neg q h2']; ring
    · change pDen q M N l 2 = 0; simp only [pDen, otherPair, invQPoch_of_neg q h2]; ring
    · omega
  exfalso
  simp only [xVec, Fin.val_zero, Fin.val_one, Fin.val_two,
    Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat] at h0 h1 h2
  exact hout ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩

/-- Widening the summation box of `QSeries.A2Rational.p1Sum` to any `B ≥ N + 2`. -/
theorem p1Sum_eq_sum_Icc (q : K) (d r₁ : ℤ) (M N : ℕ) {B : ℤ} (hB : (N : ℤ) + 2 ≤ B) :
    p1Sum q d r₁ M N =
      ∑ l₀ ∈ Finset.Icc (-B) B, ∑ l₁ ∈ Finset.Icc (-B) B,
        q ^ prefExp d ![r₁, 1, 0] (lVec l₀ l₁) * p1Term q r₁ M N (lVec l₀ l₁) := by
  rw [p1Sum_def]
  have hneg : -((N : ℤ) + 2) = -(N : ℤ) - 2 := by ring
  rw [← hneg]
  refine sum_Icc_sq_eq_of_support hB fun l₀ l₁ hout ↦ ?_
  have hd := pDen_eq_zero_of_outside q M N (lVec_sum l₀ l₁)
    (by simpa [lVec_zero, lVec_one, hneg] using hout)
  simp only [p1Term_def, hd, mul_zero, Finset.sum_const_zero]

/-- Widening the summation box of `QSeries.A2Rational.p2Sum` to any `B ≥ N + 2`. -/
theorem p2Sum_eq_sum_Icc (q : K) (d r₁ : ℤ) (M N : ℕ) {B : ℤ} (hB : (N : ℤ) + 2 ≤ B) :
    p2Sum q d r₁ M N =
      ∑ l₀ ∈ Finset.Icc (-B) B, ∑ l₁ ∈ Finset.Icc (-B) B,
        q ^ prefExp d ![r₁, 1, 0] (lVec l₀ l₁) * p2Term q r₁ M N (lVec l₀ l₁) := by
  rw [p2Sum_def]
  have hneg : -((N : ℤ) + 2) = -(N : ℤ) - 2 := by ring
  rw [← hneg]
  refine sum_Icc_sq_eq_of_support hB fun l₀ l₁ hout ↦ ?_
  have hd := pDen_eq_zero_of_outside q M N (lVec_sum l₀ l₁)
    (by simpa [lVec_zero, lVec_one, hneg] using hout)
  simp only [p2Term_def, hd, mul_zero, Finset.sum_const_zero]

/-- $2 \times 2$ cofactor minor algebraic identity used in `p1Term_sub_p2Term_eq_detTerm`. -/
private lemma cofactor_minor_identity {q : K} (hq0 : q ≠ 0) (r₁ : ℤ) (M N : ℕ)
    (l : Fin 3 → ℤ) (j₁ j₂ : Fin 3) :
    q ^ ((![r₁, 1, 0] j₁ - 1) * xVec l j₁) * (1 - q ^ ((M : ℤ) + xVec l j₁ + 3)) *
      (q ^ ((![r₁, 1, 0] j₂) * xVec l j₂) * (1 - q ^ ((N : ℤ) - xVec l j₂ - 2))) -
    q ^ ((![r₁, 1, 0] j₁) * xVec l j₁) * (1 - q ^ ((N : ℤ) - xVec l j₁ - 2)) *
      (q ^ ((![r₁, 1, 0] j₂ - 1) * xVec l j₂) * (1 - q ^ ((M : ℤ) + xVec l j₂ + 3))) =
    q ^ ((![r₁, 1, 0] j₁) * xVec l j₁ + (![r₁, 1, 0] j₂) * xVec l j₂) *
      (1 - q ^ ((M + N + 1 : ℕ) : ℤ)) * (q ^ (-xVec l j₁) - q ^ (-xVec l j₂)) := by
  have h1 : q ^ ((![r₁, 1, 0] j₁ - 1) * xVec l j₁) * q ^ ((![r₁, 1, 0] j₂) * xVec l j₂) =
      q ^ ((![r₁, 1, 0] j₁) * xVec l j₁ + (![r₁, 1, 0] j₂) * xVec l j₂) * q ^ (-xVec l j₁) := by
    rw [← zpow_add₀ hq0, ← zpow_add₀ hq0]; congr 1; ring
  have h2 : q ^ ((![r₁, 1, 0] j₁) * xVec l j₁) * q ^ ((![r₁, 1, 0] j₂ - 1) * xVec l j₂) =
      q ^ ((![r₁, 1, 0] j₁) * xVec l j₁ + (![r₁, 1, 0] j₂) * xVec l j₂) * q ^ (-xVec l j₂) := by
    rw [← zpow_add₀ hq0, ← zpow_add₀ hq0]; congr 1; ring
  have h3 : q ^ (-xVec l j₁) * q ^ ((M : ℤ) + xVec l j₁ + 3) = q ^ ((M : ℤ) + 3) := by
    rw [← zpow_add₀ hq0]; congr 1; ring
  have h4 : q ^ (-xVec l j₂) * q ^ ((M : ℤ) + xVec l j₂ + 3) = q ^ ((M : ℤ) + 3) := by
    rw [← zpow_add₀ hq0]; congr 1; ring
  have h5 : q ^ ((M : ℤ) + 3) * q ^ ((N : ℤ) - xVec l j₂ - 2) =
      q ^ ((M + N + 1 : ℕ) : ℤ) * q ^ (-xVec l j₂) := by
    rw [← zpow_add₀ hq0, ← zpow_add₀ hq0]; congr 1; omega
  have h6 : q ^ ((M : ℤ) + 3) * q ^ ((N : ℤ) - xVec l j₁ - 2) =
      q ^ ((M + N + 1 : ℕ) : ℤ) * q ^ (-xVec l j₁) := by
    rw [← zpow_add₀ hq0, ← zpow_add₀ hq0]; congr 1; omega
  have h65 : q ^ (-xVec l j₁) * q ^ ((N : ℤ) - xVec l j₂ - 2) =
      q ^ (-xVec l j₂) * q ^ ((N : ℤ) - xVec l j₁ - 2) := by
    rw [← zpow_add₀ hq0, ← zpow_add₀ hq0]; congr 1; ring
  have h7 : q ^ (-xVec l j₁) * (1 - q ^ ((M : ℤ) + xVec l j₁ + 3)) *
        (1 - q ^ ((N : ℤ) - xVec l j₂ - 2)) -
      q ^ (-xVec l j₂) * (1 - q ^ ((N : ℤ) - xVec l j₁ - 2)) *
        (1 - q ^ ((M : ℤ) + xVec l j₂ + 3)) =
      (1 - q ^ ((M + N + 1 : ℕ) : ℤ)) * (q ^ (-xVec l j₁) - q ^ (-xVec l j₂)) := by
    linear_combination -(1 - q ^ ((N : ℤ) - xVec l j₂ - 2)) * h3 +
      (1 - q ^ ((N : ℤ) - xVec l j₁ - 2)) * h4 + h5 - h6 - h65
  linear_combination
    (1 - q ^ ((M : ℤ) + xVec l j₁ + 3)) * (1 - q ^ ((N : ℤ) - xVec l j₂ - 2)) * h1 -
    (1 - q ^ ((N : ℤ) - xVec l j₁ - 2)) * (1 - q ^ ((M : ℤ) + xVec l j₂ + 3)) * h2 +
    q ^ ((![r₁, 1, 0] j₁) * xVec l j₁ + (![r₁, 1, 0] j₂) * xVec l j₂) * h7

/-- Cofactor-splitting identity: `P₁ - q^(M + 1) * P₂ = (q)_{M + N} * detTerm` at
`ρ = ![r₁, 1, 0]`. -/
theorem p1Term_sub_p2Term_eq_detTerm {q : K} (hq0 : q ≠ 0) (hq : ∀ n : ℕ, 1 - q ^ (n + 1) ≠ 0)
    (r₁ : ℤ) (M N : ℕ) (l : Fin 3 → ℤ) :
    p1Term q r₁ M N l - q ^ ((M + 1 : ℕ) : ℤ) * p2Term q r₁ M N l =
      TauCeti.qPochhammer q q (M + N) * detTerm q ![r₁, 1, 0] M N l := by
  have hM1 : TauCeti.qPochhammer q q (M + N + 1) =
      TauCeti.qPochhammer q q (M + N) * (1 - q ^ ((M + N + 1 : ℕ) : ℤ)) := by
    rw [TauCeti.qPochhammer_succ, zpow_natCast, pow_succ']
  rw [p1Term_def, p2Term_def, hM1, ← mul_assoc,
    mul_comm (q ^ ((M + 1 : ℕ) : ℤ)) (TauCeti.qPochhammer q q (M + N) * _),
    mul_assoc (TauCeti.qPochhammer q q (M + N) * _), ← mul_sub,
    mul_assoc (TauCeti.qPochhammer q q (M + N))]
  congr 1
  have hdet_exp : detTerm q ![r₁, 1, 0] M N l =
      ∑ i : Fin 3, cofSign i * detMat q ![r₁, 1, 0] M N l i 0 *
        (detMat q ![r₁, 1, 0] M N l (otherPair i).1 1 *
            detMat q ![r₁, 1, 0] M N l (otherPair i).2 2 -
          detMat q ![r₁, 1, 0] M N l (otherPair i).1 2 *
            detMat q ![r₁, 1, 0] M N l (otherPair i).2 1) := by
    rw [detTerm_def, Matrix.det_fin_three]; simp only [Fin.sum_univ_three, cofSign, otherPair]; ring
  rw [hdet_exp, Finset.mul_sum (s := Finset.univ) (a := q ^ ((M + 1 : ℕ) : ℤ)),
    ← Finset.sum_sub_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hcol0 : ∀ k : Fin 3, detMat q ![r₁, 1, 0] M N l k 0 =
      q ^ ((![r₁, 1, 0] k - r₁) * xVec l k) * (1 - q ^ ((M : ℤ) + xVec l k + 2)) *
        invQPoch q ((M : ℤ) + xVec l k + 2) * invQPoch q ((N : ℤ) - xVec l k - 1) := fun k ↦ by
    simp only [detMat_apply, xVec, Matrix.cons_val_zero, Fin.val_zero, Nat.cast_zero, add_zero,
      sub_zero]
    rw [show (M : ℤ) + 3 * l k - (k.val : ℤ) =
          ((M : ℤ) + (3 * l k - ((k.val : ℤ) + 1)) + 2) - 1 by ring, invQPoch_sub_one hq,
      show (N : ℤ) - 3 * l k + (k.val : ℤ) = (N : ℤ) - (3 * l k - ((k.val : ℤ) + 1)) - 1 by ring]
    ring
  have hcol1 : ∀ k : Fin 3, detMat q ![r₁, 1, 0] M N l k 1 =
      q ^ ((![r₁, 1, 0] k - 1) * xVec l k) * (1 - q ^ ((M : ℤ) + xVec l k + 3)) *
        invQPoch q ((M : ℤ) + xVec l k + 3) * invQPoch q ((N : ℤ) - xVec l k - 2) := fun k ↦ by
    simp only [detMat_apply, xVec, Matrix.cons_val_one, Matrix.cons_val_zero, Fin.val_one,
      Nat.cast_one]
    rw [show (M : ℤ) + 3 * l k + 1 - (k.val : ℤ) =
          ((M : ℤ) + (3 * l k - ((k.val : ℤ) + 1)) + 3) - 1 by ring, invQPoch_sub_one hq,
      show (N : ℤ) - 3 * l k + (k.val : ℤ) - 1 =
          (N : ℤ) - (3 * l k - ((k.val : ℤ) + 1)) - 2 by ring]
    ring
  have hcol2 : ∀ k : Fin 3, detMat q ![r₁, 1, 0] M N l k 2 =
      q ^ ((![r₁, 1, 0] k) * xVec l k) * (1 - q ^ ((N : ℤ) - xVec l k - 2)) *
        invQPoch q ((M : ℤ) + xVec l k + 3) * invQPoch q ((N : ℤ) - xVec l k - 2) := fun k ↦ by
    have hr2 : (![r₁, 1, 0] : Fin 3 → ℤ) 2 = 0 := rfl
    simp only [detMat_apply, xVec, hr2, Fin.val_two, Nat.cast_ofNat, sub_zero]
    rw [show (M : ℤ) + 3 * l k + 2 - (k.val : ℤ) =
          (M : ℤ) + (3 * l k - ((k.val : ℤ) + 1)) + 3 by ring,
      show (N : ℤ) - 3 * l k + (k.val : ℤ) - 2 =
          ((N : ℤ) - (3 * l k - ((k.val : ℤ) + 1)) - 2) - 1 by ring, invQPoch_sub_one hq]
    ring
  rw [hcol0 i, hcol1 (otherPair i).1, hcol2 (otherPair i).2, hcol2 (otherPair i).1,
    hcol1 (otherPair i).2]
  set j₁ := (otherPair i).1; set j₂ := (otherPair i).2
  have hsum_ρx : (![r₁, 1, 0] i - r₁) * xVec l i + (![r₁, 1, 0] j₁) * xVec l j₁ +
      (![r₁, 1, 0] j₂) * xVec l j₂ = r₁ * xVec l 0 + xVec l 1 - r₁ * xVec l i := by
    fin_cases i <;> simp [j₁, j₂, otherPair] <;> ring
  have hqA : q ^ ((M + 1 : ℕ) : ℤ) * q ^ (xVec l i + 1) = q ^ ((M : ℤ) + xVec l i + 2) := by
    rw [← zpow_add₀ hq0]; congr 1; push_cast; omega
  have hqpref :
      q ^ ((![r₁, 1, 0] i - r₁) * xVec l i) *
        q ^ ((![r₁, 1, 0] j₁) * xVec l j₁ + (![r₁, 1, 0] j₂) * xVec l j₂) =
      q ^ (r₁ * xVec l 0 + xVec l 1) * q ^ (-(r₁ * xVec l i)) := by
    rw [← zpow_add₀ hq0, ← zpow_add₀ hq0, ← add_assoc, hsum_ρx]; congr 1
  simp only [pCoeff, pDen]
  set D := invQPoch q ((M : ℤ) + xVec l i + 2) * invQPoch q ((N : ℤ) - xVec l i - 1)
    * invQPoch q ((M : ℤ) + xVec l j₁ + 3) * invQPoch q ((N : ℤ) - xVec l j₁ - 2)
    * invQPoch q ((M : ℤ) + xVec l j₂ + 3) * invQPoch q ((N : ℤ) - xVec l j₂ - 2)
  have hlhs :
      (1 - q ^ ((M + N + 1 : ℕ) : ℤ)) *
        (q ^ (r₁ * xVec l 0 + xVec l 1) * cofSign i * q ^ (-(r₁ * xVec l i)) *
            (q ^ (-xVec l j₁) - q ^ (-xVec l j₂)) * D -
          q ^ ((M + 1 : ℕ) : ℤ) *
            (q ^ (r₁ * xVec l 0 + xVec l 1) * cofSign i * q ^ (-(r₁ * xVec l i)) *
              (q ^ (-xVec l j₁) - q ^ (-xVec l j₂)) * q ^ (xVec l i + 1) * D)) =
      cofSign i * (1 - q ^ ((M : ℤ) + xVec l i + 2)) * D *
        (1 - q ^ ((M + N + 1 : ℕ) : ℤ)) * (q ^ (-xVec l j₁) - q ^ (-xVec l j₂)) *
        (q ^ (r₁ * xVec l 0 + xVec l 1) * q ^ (-(r₁ * xVec l i))) := by
    linear_combination
      -((1 - q ^ ((M + N + 1 : ℕ) : ℤ)) * q ^ (r₁ * xVec l 0 + xVec l 1) * cofSign i *
        q ^ (-(r₁ * xVec l i)) * (q ^ (-xVec l j₁) - q ^ (-xVec l j₂)) * D) * hqA
  have hrhs :
      cofSign i *
          (q ^ ((![r₁, 1, 0] i - r₁) * xVec l i) * (1 - q ^ ((M : ℤ) + xVec l i + 2)) *
            invQPoch q ((M : ℤ) + xVec l i + 2) * invQPoch q ((N : ℤ) - xVec l i - 1)) *
          (q ^ ((![r₁, 1, 0] j₁ - 1) * xVec l j₁) * (1 - q ^ ((M : ℤ) + xVec l j₁ + 3)) *
              invQPoch q ((M : ℤ) + xVec l j₁ + 3) * invQPoch q ((N : ℤ) - xVec l j₁ - 2) *
              (q ^ ((![r₁, 1, 0] j₂) * xVec l j₂) * (1 - q ^ ((N : ℤ) - xVec l j₂ - 2)) *
                invQPoch q ((M : ℤ) + xVec l j₂ + 3) * invQPoch q ((N : ℤ) - xVec l j₂ - 2)) -
            q ^ ((![r₁, 1, 0] j₁) * xVec l j₁) * (1 - q ^ ((N : ℤ) - xVec l j₁ - 2)) *
              invQPoch q ((M : ℤ) + xVec l j₁ + 3) * invQPoch q ((N : ℤ) - xVec l j₁ - 2) *
              (q ^ ((![r₁, 1, 0] j₂ - 1) * xVec l j₂) * (1 - q ^ ((M : ℤ) + xVec l j₂ + 3)) *
                invQPoch q ((M : ℤ) + xVec l j₂ + 3) * invQPoch q ((N : ℤ) - xVec l j₂ - 2))) =
      cofSign i * (1 - q ^ ((M : ℤ) + xVec l i + 2)) * D *
        (q ^ ((![r₁, 1, 0] i - r₁) * xVec l i) *
          (q ^ ((![r₁, 1, 0] j₁ - 1) * xVec l j₁) * (1 - q ^ ((M : ℤ) + xVec l j₁ + 3)) *
              (q ^ ((![r₁, 1, 0] j₂) * xVec l j₂) * (1 - q ^ ((N : ℤ) - xVec l j₂ - 2))) -
            q ^ ((![r₁, 1, 0] j₁) * xVec l j₁) * (1 - q ^ ((N : ℤ) - xVec l j₁ - 2)) *
              (q ^ ((![r₁, 1, 0] j₂ - 1) * xVec l j₂) * (1 - q ^ ((M : ℤ) + xVec l j₂ + 3))))) := by
    simp only [D]; ring
  change (1 - q ^ ((M + N + 1 : ℕ) : ℤ)) *
      (q ^ (r₁ * xVec l 0 + xVec l 1) * cofSign i * q ^ (-(r₁ * xVec l i)) *
          (q ^ (-xVec l j₁) - q ^ (-xVec l j₂)) * D -
        q ^ ((M + 1 : ℕ) : ℤ) *
          (q ^ (r₁ * xVec l 0 + xVec l 1) * cofSign i * q ^ (-(r₁ * xVec l i)) *
            (q ^ (-xVec l j₁) - q ^ (-xVec l j₂)) * q ^ (xVec l i + 1) * D)) = _
  rw [hlhs, hrhs, cofactor_minor_identity hq0 r₁ M N l j₁ j₂]
  linear_combination
    -(cofSign i * (1 - q ^ ((M : ℤ) + xVec l i + 2)) * D * (1 - q ^ ((M + N + 1 : ℕ) : ℤ)) *
      (q ^ (-xVec l j₁) - q ^ (-xVec l j₂))) * hqpref

/-- Summed cofactor-splitting identity:
`p1Sum q d r₁ M N - q^(M + 1) * p2Sum q d r₁ M N = (q)_{M+N} * sDetSum q d ![r₁, 1, 0] M N`. -/
theorem p1Sum_sub_p2Sum_eq_sDetSum {q : K} (hq0 : q ≠ 0) (hq : ∀ n : ℕ, 1 - q ^ (n + 1) ≠ 0)
    (d r₁ : ℤ) (M N : ℕ) :
    p1Sum q d r₁ M N - q ^ ((M + 1 : ℕ) : ℤ) * p2Sum q d r₁ M N =
      TauCeti.qPochhammer q q (M + N) * sDetSum q d ![r₁, 1, 0] M N := by
  simp only [p1Sum_def, p2Sum_def, sDetSum_def, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun l₀ _ ↦ Finset.sum_congr rfl fun l₁ _ ↦ ?_
  linear_combination
    q ^ prefExp d ![r₁, 1, 0] (lVec l₀ l₁) *
      p1Term_sub_p2Term_eq_detTerm hq0 hq r₁ M N (lVec l₀ l₁)

end CofactorSplit

section Witnesses

private lemma detTerm_zero_zero_eq_zero_of_ne {K : Type*} [Field K] (q : K) (ρ : Fin 3 → ℤ)
    {l₀ l₁ : ℤ} (h : l₀ ≠ 0 ∨ l₁ ≠ 0) :
    detTerm q ρ 0 0 (lVec l₀ l₁) = 0 := by
  rw [detTerm_def, det_eq_sum_row]
  refine Finset.sum_eq_zero fun σ _ ↦ ?_
  have ⟨i, hi⟩ : ∃ i : Fin 3, (0 : ℤ) - 3 * lVec l₀ l₁ i + (i.val : ℤ) - ((σ i).val : ℤ) < 0 := by
    by_contra hall; push Not at hall
    have h0 := hall 0; have h1 := hall 1; have h2 := hall 2
    have := (σ 0).isLt; have := (σ 1).isLt; have := (σ 2).isLt
    simp only [lVec_zero, lVec_one, lVec_two, Fin.val_zero, Fin.val_one, Fin.val_two,
      Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat] at h0 h1 h2
    rcases h with hl₀ | hl₁ <;> omega
  rw [Finset.prod_eq_zero (Finset.mem_univ i)
    (by simp only [detMat_apply, Nat.cast_zero, invQPoch_of_neg q hi, mul_zero]), mul_zero]

/-- Concrete non-vacuity witness evaluating `sDetSum (1 / 2 : ℚ) 0 ![2, 1, 0] 0 0 = 1`. -/
theorem sDetSum_rat_half_zero_witness : sDetSum (1 / 2 : ℚ) 0 ![2, 1, 0] 0 0 = 1 := by
  rw [sDetSum_def]
  rw [Finset.sum_eq_single (0 : ℤ)]
  · rw [Finset.sum_eq_single (0 : ℤ)]
    · rw [prefExp_def, detTerm_def, Matrix.det_fin_three]
      norm_num [Fin.sum_univ_three, detMat_apply, lVec_zero, lVec_one, lVec_two, invQPoch_def]
    · intro l₁ _ hl₁
      rw [detTerm_zero_zero_eq_zero_of_ne _ _ (Or.inr hl₁), mul_zero]
    · intro h0; exfalso; rw [Finset.mem_Icc] at h0; omega
  · intro l₀ _ hl₀
    refine Finset.sum_eq_zero fun l₁ _ ↦ ?_
    rw [detTerm_zero_zero_eq_zero_of_ne _ _ (Or.inl hl₀), mul_zero]
  · intro h0; exfalso; rw [Finset.mem_Icc] at h0; omega

/-- Concrete non-vacuity witness for `p1Sum_sub_p2Sum_eq_sDetSum` over `ℚ` at `q = 1 / 2`,
`d = 0`, `r₁ = 2`, `M = 0`, `N = 0`, with explicit nonzero common value `1`. -/
theorem p1Sum_sub_p2Sum_rat_half_witness :
    p1Sum (1 / 2 : ℚ) 0 2 0 0 -
      (1 / 2 : ℚ) ^ ((0 + 1 : ℕ) : ℤ) * p2Sum (1 / 2 : ℚ) 0 2 0 0 = 1 := by
  rw [p1Sum_sub_p2Sum_eq_sDetSum (by norm_num) rat_one_sub_half_pow_ne_zero 0 2 0 0,
    sDetSum_rat_half_zero_witness]
  simp

end Witnesses

end QSeries.A2Rational
