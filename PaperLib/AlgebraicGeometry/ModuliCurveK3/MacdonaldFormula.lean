module

public import PaperLib.AlgebraicGeometry.ModuliCurveK3.DiagonalRecursion
public import Mathlib.Algebra.Polynomial.Derivative

import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Macdonald Formula for Filtration Chern Roots on `C^n`

This module establishes the algebraic core of the Brill–Noether intersection calculation on the
product `C^n` of a smooth projective curve of genus `g`:

1. **Chern roots and power sums**: For the filtration Chern roots
   `c_a = α · pt_a - ∑_{b < a} Δ_{b, a}` in `EvenCohom g n`, we prove by telescoping that for
   every `k ≥ 1`,
   `∑_a c_a^k = (-1)^(k - 1) ((α - g + 1 - n) X^k + k θ X^(k - 1))`.
2. **Macdonald formula for complete symmetric polynomials**: Using exact polynomial inverses
   `invOneSubPoly` (valid because elements of `HasMinDeg 2` are nilpotent of order `n + 1`) and
   uniqueness of solutions to the polynomial ODE `F' = F * L`, we prove
   `hSym (chernRootGen g n α) k = ∑_{j ≤ k} descBinom (β - j) (k - j) / j! · θ^j X^(k - j)`
   with `β = α - g + 1 - n`.

## Main declarations

* `AlgebraicGeometry.BrillNoetherFormula.EvenCohom.chernRootGen`: general Chern root `c_a`.
* `AlgebraicGeometry.BrillNoetherFormula.EvenCohom.chernRoot`: Brill–Noether Chern root.
* `AlgebraicGeometry.BrillNoetherFormula.EvenCohom.powerSum_chernRootGen`: formula for `∑ c_a^k`.
* `AlgebraicGeometry.BrillNoetherFormula.EvenCohom.hSym`: complete homogeneous symmetric poly.
* `AlgebraicGeometry.BrillNoetherFormula.EvenCohom.hSym_chernRootGen`: Macdonald formula.
-/

@[expose] public section

namespace AlgebraicGeometry.BrillNoetherFormula

namespace EvenCohom

variable {g n : ℕ}

/-! ### 1. Filtration Chern Roots and Power Sums -/

/-- General filtration Chern root `c_a = α · pt_a - ∑_{b < a} Δ_{b, a}` in `EvenCohom g n`. -/
def chernRootGen (g n : ℕ) (α : ℚ) (a : Fin n) : EvenCohom g n :=
  α • ePt a - ∑ b ∈ Finset.univ.filter (· < a), eDelta b a

lemma chernRootGen_eq (g n : ℕ) (α : ℚ) (a : Fin n) :
    chernRootGen g n α a = α • ePt a - ∑ b ∈ Finset.univ.filter (· < a), eDelta b a := rfl

/-- Brill–Noether filtration Chern root for `K - E` with `deg E = m` (`α = 2g - 2 - m`). -/
def chernRoot (g n m : ℕ) (a : Fin n) : EvenCohom g n :=
  chernRootGen g n (2 * (g : ℚ) - 2 - (m : ℚ)) a

lemma chernRoot_eq (g n m : ℕ) (a : Fin n) :
    chernRoot g n m a = chernRootGen g n (2 * (g : ℚ) - 2 - (m : ℚ)) a := rfl

lemma hasMinDeg_chernRootGen (g n : ℕ) (α : ℚ) (a : Fin n) :
    (chernRootGen g n α a).HasMinDeg 2 :=
  ((hasMinDeg_ePt a).smul α).sub (HasMinDeg.sum fun b _ => hasMinDeg_eDelta b a)

lemma hasMinDeg_chernRoot (g n m : ℕ) (a : Fin n) :
    (chernRoot g n m a).HasMinDeg 2 :=
  hasMinDeg_chernRootGen g n (2 * (g : ℚ) - 2 - (m : ℚ)) a

/-- Power sum `p_k(f) = ∑_a (f a)^k` in `EvenCohom g n`. -/
def powerSum {m : ℕ} (f : Fin m → EvenCohom g n) (k : ℕ) : EvenCohom g n :=
  ∑ a : Fin m, f a ^ k

lemma powerSum_eq {m : ℕ} (f : Fin m → EvenCohom g n) (k : ℕ) :
    powerSum f k = ∑ a : Fin m, f a ^ k := rfl

/-- Partial point sum `S_j = ∑_{b.1 < j} pt_b` in `EvenCohom g n`. -/
private def partialPt (g n j : ℕ) : EvenCohom g n :=
  ∑ b ∈ Finset.univ.filter (fun b : Fin n => b.1 < j), ePt b

private lemma partialPt_zero (g n : ℕ) : partialPt g n 0 = 0 := by
  unfold partialPt
  have h : Finset.univ.filter (fun b : Fin n => b.1 < 0) = ∅ := by
    ext b; simp
  rw [h, Finset.sum_empty]

private lemma partialPt_self (g n : ℕ) : partialPt g n n = eSumPt g n := by
  unfold partialPt
  rw [eSumPt_eq]
  have h : Finset.univ.filter (fun b : Fin n => b.1 < n) = Finset.univ := by
    ext b; simp
  rw [h]

private lemma partialPt_succ (a : Fin n) :
    partialPt g n (a.1 + 1) = partialPt g n a.1 + ePt a := by
  unfold partialPt
  have hset : Finset.univ.filter (fun b : Fin n => b.1 < a.1 + 1) =
      insert a (Finset.univ.filter (fun b : Fin n => b.1 < a.1)) := by
    ext b
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
    constructor
    · intro h
      by_cases hba : b = a
      · exact Or.inl hba
      · right
        have hne : b.1 ≠ a.1 := fun heq => hba (Fin.ext heq)
        omega
    · rintro (rfl | h) <;> omega
  have hnot : a ∉ Finset.univ.filter (fun b : Fin n => b.1 < a.1) := by
    simp
  rw [hset, Finset.sum_insert hnot, add_comm]

private lemma partialPt_eq_lt (a : Fin n) :
    partialPt g n a.1 = ∑ b ∈ Finset.univ.filter (· < a), ePt b := by
  unfold partialPt
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext b; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; rfl

private lemma neg_partialPt_succ_pow (a : Fin n) (k : ℕ) (hk : 1 ≤ k) :
    (-partialPt g n (a.1 + 1)) ^ k =
      (-partialPt g n a.1) ^ k - (k : ℚ) • ((-partialPt g n a.1) ^ (k - 1) * ePt a) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
  clear hk
  rw [add_comm 1 m, Nat.add_sub_cancel]
  induction m with
  | zero =>
    rw [partialPt_succ]; simp; ring
  | succ m ih =>
    rw [pow_succ, ih, partialPt_succ]
    have hmul :
        ((-partialPt g n a.1) ^ (m + 1) -
          ((m + 1 : ℕ) : ℚ) • ((-partialPt g n a.1) ^ m * ePt a)) *
          -(partialPt g n a.1 + ePt a) =
        (-partialPt g n a.1) ^ (m + 2) -
          ((m + 2 : ℕ) : ℚ) • ((-partialPt g n a.1) ^ (m + 1) * ePt a) +
          ((m + 1 : ℕ) : ℚ) • ((-partialPt g n a.1) ^ m * (ePt a * ePt a)) := by
      have hcast : ((m + 2 : ℕ) : ℚ) = ((m + 1 : ℕ) : ℚ) + 1 := by push_cast; ring
      have hstep1 : (-partialPt g n a.1) ^ (m + 1) * (-partialPt g n a.1) =
          (-partialPt g n a.1) ^ (m + 2) := (pow_succ (-partialPt g n a.1) (m + 1)).symm
      have hstep2 : ((-partialPt g n a.1) ^ m * ePt a) * (-partialPt g n a.1) =
          (-partialPt g n a.1) ^ (m + 1) * ePt a := by
        rw [pow_succ]; ring
      rw [neg_add, sub_mul, mul_add, mul_add, smul_mul_assoc, smul_mul_assoc,
        hstep1, hstep2, hcast, add_smul, one_smul]
      have hstep3 : ((-partialPt g n a.1) ^ m * ePt a) * (-ePt a) =
          -((-partialPt g n a.1) ^ m * (ePt a * ePt a)) := by ring
      rw [hstep3, smul_neg]
      ring
    rw [hmul, ePt_sq, mul_zero, smul_zero, add_zero]

private lemma sum_sub_partial (f : ℕ → EvenCohom g n) :
    ∑ a : Fin n, (f (a.1 + 1) - f a.1) = f n - f 0 := by
  rw [Fin.sum_univ_eq_sum_range (fun i => f (i + 1) - f i) n, Finset.sum_range_sub f n]

private lemma sum_sub_partial_gt (f : ℕ → EvenCohom g n) (c : Fin n) :
    ∑ a ∈ Finset.univ.filter (fun a : Fin n => c < a), (f a.1 - f (a.1 + 1)) =
      f (c.1 + 1) - f n := by
  have hbij : ∑ a ∈ Finset.univ.filter (fun a : Fin n => c < a), (f a.1 - f (a.1 + 1)) =
      ∑ i ∈ Finset.Ico (c.1 + 1) n, (f i - f (i + 1)) := by
    refine Finset.sum_bij (fun a _ => a.1) ?_ ?_ ?_ ?_
    · intro a ha
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def] at ha
      simp only [Finset.mem_Ico]; exact ⟨ha, a.isLt⟩
    · intro a₁ _ a₂ _ h; exact Fin.ext h
    · intro i hi
      simp only [Finset.mem_Ico] at hi
      exact ⟨⟨i, hi.2⟩,
        (by simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def]; exact hi.1), rfl⟩
    · intro _ _; rfl
  rw [hbij]
  have hneg : ∑ i ∈ Finset.Ico (c.1 + 1) n, (f i - f (i + 1)) =
      -(∑ i ∈ Finset.Ico (c.1 + 1) n, (f (i + 1) - f i)) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun _ _ => by ring
  have heq : ∑ i ∈ Finset.Ico (c.1 + 1) n, (f (i + 1) - f i) = f n - f (c.1 + 1) := by
    have h := Finset.sum_range_sub f n
    have h2 := Finset.sum_range_sub f (c.1 + 1)
    have hsplit : Finset.range n = Finset.range (c.1 + 1) ∪ Finset.Ico (c.1 + 1) n := by
      ext i; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
    have hdisj : Disjoint (Finset.range (c.1 + 1)) (Finset.Ico (c.1 + 1) n) := by
      rw [Finset.disjoint_left]; intro i h1 h2
      simp only [Finset.mem_range] at h1
      simp only [Finset.mem_Ico] at h2
      omega
    rw [hsplit, Finset.sum_union hdisj, h2] at h
    calc
      _ = (f (c.1 + 1) - f 0 + ∑ i ∈ Finset.Ico (c.1 + 1) n, (f (i + 1) - f i)) -
            (f (c.1 + 1) - f 0) := by ring
      _ = (f n - f 0) - (f (c.1 + 1) - f 0) := by rw [h]
      _ = f n - f (c.1 + 1) := by ring
  rw [hneg, heq]
  ring

private lemma two_mul_choose_two (k : ℕ) : 2 * k.choose 2 = k * (k - 1) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Nat.choose_succ_succ, Nat.choose_one_right, mul_add, ih, Nat.add_sub_cancel]
    cases k with
    | zero => simp
    | succ m =>
      have : (m + 1) - 1 = m := by omega
      rw [this]; ring

private lemma add_pow_of_cube_eq_zero {x y : EvenCohom g n} (hy : y ^ 3 = 0)
    (k : ℕ) (hk : 2 ≤ k) :
    (x + y) ^ k = x ^ k + (k : ℚ) • (x ^ (k - 1) * y) +
      ((k.choose 2 : ℕ) : ℚ) • (x ^ (k - 2) * y ^ 2) := by
  have hyge : ∀ j, 3 ≤ j → y ^ j = 0 := by
    intro j hj
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hj
    rw [pow_add, hy, zero_mul]
  rw [add_comm x y, add_pow]
  have hsplit : Finset.range (k + 1) = {0, 1, 2} ∪ (Finset.range (k + 1)).filter (3 ≤ ·) := by
    ext j
    simp only [Finset.mem_range, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
      Finset.mem_filter]
    omega
  have hdisj : Disjoint ({0, 1, 2} : Finset ℕ) ((Finset.range (k + 1)).filter (3 ≤ ·)) := by
    rw [Finset.disjoint_left]
    intro j hj1 hj2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hj1
    have := (Finset.mem_filter.mp hj2).2
    omega
  rw [hsplit, Finset.sum_union hdisj]
  have htail : ∑ j ∈ (Finset.range (k + 1)).filter (3 ≤ ·),
      y ^ j * x ^ (k - j) * (k.choose j : EvenCohom g n) = 0 := by
    refine Finset.sum_eq_zero fun j hj => ?_
    rw [hyge j (Finset.mem_filter.mp hj).2, zero_mul, zero_mul]
  rw [htail, add_zero, Finset.sum_insert (by decide), Finset.sum_pair (by decide)]
  simp only [pow_zero, Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, one_mul, mul_one,
    pow_one, Nat.choose_one_right, ← add_assoc]
  have hcast : ∀ (m : ℕ) (z : EvenCohom g n), z * (m : EvenCohom g n) = (m : ℚ) • z := by
    intro m z
    rw [mul_comm, ← nsmul_eq_mul, ← Nat.cast_smul_eq_nsmul ℚ]
  rw [hcast k, hcast (k.choose 2), mul_comm y (x ^ (k - 1)), mul_comm (y ^ 2) (x ^ (k - 2))]

/-- Closed formula for the `k`-th power sum of `chernRootGen g n α` (`k ≥ 1`). -/
theorem powerSum_chernRootGen (g n : ℕ) (α : ℚ) {k : ℕ} (hk : 1 ≤ k) :
    powerSum (chernRootGen g n α) k =
      (-1 : ℚ) ^ (k - 1) •
        ((α - (g : ℚ) + 1 - (n : ℚ)) • eSumPt g n ^ k +
          (k : ℚ) • (eTheta g n * eSumPt g n ^ (k - 1))) := by
  let G : Fin n → EvenCohom g n := fun a => ∑ b ∈ Finset.univ.filter (· < a), eGamma b a
  let U : Fin n → EvenCohom g n := fun a => (α - (a.1 : ℚ)) • ePt a - G a
  have hcard_lt : ∀ a : Fin n, (Finset.univ.filter (· < a)).card = a.1 := by
    intro a
    have hbij : (Finset.univ.filter (· < a)).card = (Finset.range a.1).card := by
      refine Finset.card_bij (fun b _ => b.1) ?_ ?_ ?_
      · intro b hb; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def] at hb
        exact Finset.mem_range.mpr hb
      · intro b₁ _ b₂ _ h; exact Fin.ext h
      · intro i hi; rw [Finset.mem_range] at hi
        exact ⟨⟨i, lt_trans hi a.isLt⟩, by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def]; exact hi, rfl⟩
    rw [hbij, Finset.card_range]
  have hdecomp : ∀ a : Fin n, chernRootGen g n α a = -partialPt g n a.1 + U a := by
    intro a
    rw [chernRootGen_eq, partialPt_eq_lt]
    have hsum_delta : ∑ b ∈ Finset.univ.filter (· < a), eDelta (g := g) b a =
        ∑ b ∈ Finset.univ.filter (· < a), ePt b + (a.1 : ℚ) • ePt a + G a := by
      simp_rw [eDelta_eq, Finset.sum_add_distrib]
      rw [Finset.sum_const, hcard_lt a, ← Nat.cast_smul_eq_nsmul ℚ]
    rw [hsum_delta]
    change α • ePt a - (∑ b ∈ Finset.univ.filter (· < a), ePt b + (a.1 : ℚ) • ePt a + G a) =
      -(∑ b ∈ Finset.univ.filter (· < a), ePt b) + ((α - (a.1 : ℚ)) • ePt a - G a)
    rw [sub_smul]
    ring
  have hG_pt : ∀ a : Fin n, G a * ePt a = 0 := by
    intro a
    change (∑ b ∈ Finset.univ.filter (· < a), eGamma b a) * ePt a = 0
    rw [Finset.sum_mul]
    refine Finset.sum_eq_zero fun b hb => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb
    exact eGamma_mul_ePt_right (ne_of_lt hb)
  have hU_pt : ∀ a : Fin n, U a * ePt a = 0 := by
    intro a
    change ((α - (a.1 : ℚ)) • ePt a - G a) * ePt a = 0
    rw [sub_mul, smul_mul_assoc, ePt_sq, smul_zero, hG_pt a, sub_zero]
  have hU_sq : ∀ a : Fin n, U a ^ 2 =
      (-2 * (g : ℚ)) • (partialPt g n a.1 * ePt a) +
        (2 : ℚ) • (∑ p ∈ Finset.univ.filter (fun p : Fin n × Fin n => p.1 < p.2 ∧ p.2 < a),
          eGamma p.1 p.2 * ePt a) := by
    intro a
    have hsq : U a ^ 2 = G a * G a := by
      rw [pow_two]
      change ((α - (a.1 : ℚ)) • ePt a - G a) * ((α - (a.1 : ℚ)) • ePt a - G a) = G a * G a
      rw [sub_mul, mul_sub, mul_sub, smul_mul_smul_comm, ePt_sq, smul_zero,
        smul_mul_assoc, mul_comm (ePt a) (G a), hG_pt a, smul_zero,
        mul_smul_comm, hG_pt a, smul_zero]
      ring
    rw [hsq]
    change (∑ b ∈ Finset.univ.filter (· < a), eGamma b a) *
        (∑ c ∈ Finset.univ.filter (· < a), eGamma c a) = _
    rw [Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    rw [← Finset.sum_product']
    let S := Finset.univ.filter (· < a)
    let D0 := (S ×ˢ S).filter (fun p => p.1 = p.2)
    let D1 := (S ×ˢ S).filter (fun p => p.1 < p.2)
    let D2 := (S ×ˢ S).filter (fun p => p.2 < p.1)
    have hsplit : S ×ˢ S = D0 ∪ D1 ∪ D2 := by
      ext ⟨b, c⟩
      simp only [D0, D1, D2, Finset.mem_union, Finset.mem_filter]
      constructor
      · intro h
        rcases lt_trichotomy b c with hlt | heq | hgt
        · exact Or.inl (Or.inr ⟨h, hlt⟩)
        · exact Or.inl (Or.inl ⟨h, heq⟩)
        · exact Or.inr ⟨h, hgt⟩
      · rintro ((⟨h, _⟩ | ⟨h, _⟩) | ⟨h, _⟩) <;> exact h
    have hd1 : Disjoint D0 D1 := by
      rw [Finset.disjoint_filter]; intro p _ h1 h2; exact ne_of_lt h2 h1
    have hd2 : Disjoint (D0 ∪ D1) D2 := by
      rw [Finset.disjoint_left]; intro p h1 h2
      simp only [D0, D1, D2, Finset.mem_union, Finset.mem_filter] at h1 h2
      rcases h1 with ⟨_, heq⟩ | ⟨_, hlt⟩
      · exact ne_of_lt h2.2 heq.symm
      · exact lt_asymm hlt h2.2
    change ∑ p ∈ S ×ˢ S, eGamma p.1 a * eGamma p.2 a = _
    rw [hsplit, Finset.sum_union hd2, Finset.sum_union hd1]
    have hD0 : ∑ p ∈ D0, eGamma (g := g) p.1 a * eGamma p.2 a =
        (-2 * (g : ℚ)) • (partialPt g n a.1 * ePt a) := by
      rw [partialPt_eq_lt, Finset.sum_mul, Finset.smul_sum]
      refine Finset.sum_bij (fun p _ => p.1) ?_ ?_ ?_ ?_
      · intro p hp; exact (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1
      · intro p₁ hp₁ p₂ hp₂ h
        have h1 := (Finset.mem_filter.mp hp₁).2
        have h2 := (Finset.mem_filter.mp hp₂).2
        exact Prod.ext h (by rw [← h1, ← h2, h])
      · intro b hb
        exact ⟨(b, b), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hb, hb⟩, rfl⟩, rfl⟩
      · intro p hp
        have hba : p.1 < a := (Finset.mem_filter.mp
          (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1).2
        have heq : p.1 = p.2 := (Finset.mem_filter.mp hp).2
        rw [← heq, eGamma_sq (ne_of_lt hba)]
    have hD1_set : D1 = Finset.univ.filter (fun p : Fin n × Fin n => p.1 < p.2 ∧ p.2 < a) := by
      ext ⟨b, c⟩
      simp only [D1, S, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and]
      exact ⟨fun ⟨⟨_, hca⟩, hbc⟩ => ⟨hbc, hca⟩, fun ⟨hbc, hca⟩ => ⟨⟨lt_trans hbc hca, hca⟩, hbc⟩⟩
    have hD1 : ∑ p ∈ D1, eGamma (g := g) p.1 a * eGamma p.2 a =
        ∑ p ∈ Finset.univ.filter (fun p : Fin n × Fin n => p.1 < p.2 ∧ p.2 < a),
          eGamma p.1 p.2 * ePt a := by
      rw [hD1_set]
      refine Finset.sum_congr rfl fun p hp => ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
      rw [eGamma_symm (ne_of_lt hp.2), eGamma_mul_eGamma_chain, mul_comm]
    have hD2 : ∑ p ∈ D2, eGamma (g := g) p.1 a * eGamma p.2 a =
        ∑ p ∈ Finset.univ.filter (fun p : Fin n × Fin n => p.1 < p.2 ∧ p.2 < a),
          eGamma p.1 p.2 * ePt a := by
      rw [← hD1]
      refine Finset.sum_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_ ?_
      · intro p hp
        simp only [D1, D2, Finset.mem_filter, Finset.mem_product] at hp ⊢
        exact ⟨⟨hp.1.2, hp.1.1⟩, hp.2⟩
      · intro p₁ _ p₂ _ h
        exact Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)
      · intro p hp
        simp only [D1, D2, Finset.mem_filter, Finset.mem_product] at hp ⊢
        exact ⟨(p.2, p.1), ⟨⟨hp.1.2, hp.1.1⟩, hp.2⟩, by ext <;> rfl⟩
      · intro p _; exact mul_comm _ _
    rw [hD0, hD1, hD2, add_assoc]
    have htwo : ∀ x : EvenCohom g n, x + x = (2 : ℚ) • x := by
      intro x; rw [show (2 : ℚ) = 1 + 1 by norm_num, add_smul, one_smul]
    rw [htwo]
  have hU_cube : ∀ a : Fin n, U a ^ 3 = 0 := by
    intro a
    rw [pow_succ, hU_sq a, add_mul, smul_mul_assoc, mul_assoc, mul_comm (ePt a) (U a), hU_pt a,
      mul_zero, smul_zero, zero_add, smul_mul_assoc, Finset.sum_mul]
    have h0 : ∑ p ∈ Finset.univ.filter (fun p : Fin n × Fin n => p.1 < p.2 ∧ p.2 < a),
        eGamma p.1 p.2 * ePt a * U a = 0 := by
      refine Finset.sum_eq_zero fun p _ => ?_
      rw [mul_assoc, mul_comm (ePt a) (U a), hU_pt a, mul_zero]
    rw [h0, smul_zero]
  -- Split `k = 1` vs `k ≥ 2`.
  rcases eq_or_lt_of_le hk with rfl | hgt1
  · simp only [powerSum_eq, pow_one, Nat.sub_self, pow_zero, one_smul, Nat.cast_one, mul_one]
    simp_rw [hdecomp]
    rw [Finset.sum_add_distrib]
    have h1 : ∑ a : Fin n, -partialPt g n a.1 +
        ∑ a : Fin n, (α - (a.1 : ℚ)) • ePt a = (α + 1 - (n : ℚ)) • eSumPt g n := by
      have hsum_neg : ∑ a : Fin n, -partialPt g n a.1 =
          -∑ b : Fin n, ((n - 1 - b.1 : ℕ) : ℚ) • ePt b := by
        rw [Finset.sum_neg_distrib]
        congr 1
        simp_rw [partialPt_eq_lt]
        have hswap : ∑ a : Fin n, ∑ b ∈ Finset.univ.filter (· < a), ePt (g := g) b =
            ∑ b : Fin n, ∑ _ ∈ Finset.univ.filter (fun a : Fin n => b < a), ePt b := by
          simp_rw [Finset.sum_filter]
          exact Finset.sum_comm
        rw [hswap]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℚ]
        congr 2
        have hbij : (Finset.univ.filter (fun a : Fin n => b < a)).card =
            (Finset.Ico (b.1 + 1) n).card := by
          refine Finset.card_bij (fun a _ => a.1) ?_ ?_ ?_
          · intro a ha
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def] at ha
            exact Finset.mem_Ico.mpr ⟨ha, a.isLt⟩
          · intro a₁ _ a₂ _ h; exact Fin.ext h
          · intro i hi
            rw [Finset.mem_Ico] at hi
            exact ⟨⟨i, hi.2⟩, by
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def]; exact hi.1, rfl⟩
        rw [hbij, Nat.card_Ico]; omega
      rw [hsum_neg, eSumPt_eq, Finset.smul_sum, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [← neg_smul, ← add_smul]
      congr 1
      have hb : b.1 ≤ n - 1 := by omega
      rw [Nat.cast_sub hb, Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
      ring
    have h2 : ∑ a : Fin n, U a =
        ∑ a : Fin n, (α - (a.1 : ℚ)) • ePt a -
          ∑ p ∈ Finset.univ.filter (fun p : Fin n × Fin n => p.1 < p.2), eGamma p.1 p.2 := by
      change ∑ a : Fin n, ((α - (a.1 : ℚ)) • ePt a - G a) = _
      rw [Finset.sum_sub_distrib]
      congr 1
      change ∑ a : Fin n, ∑ b ∈ Finset.univ.filter (· < a), eGamma b a = _
      simp_rw [Finset.sum_filter]
      rw [Finset.sum_comm, ← Fintype.sum_prod_type']
    rw [h2, ← add_sub_assoc, h1, eTheta_eq_eSumPt_sub_eGamma]
    have hsub : (α - (g : ℚ) + 1 - (n : ℚ)) • eSumPt g n + (g : ℚ) • eSumPt g n =
        (α + 1 - (n : ℚ)) • eSumPt g n := by
      rw [← add_smul]; congr 1; ring
    rw [← hsub]; ring
  · have hk2 : 2 ≤ k := hgt1
    have hch2 : ((k.choose 2 : ℕ) : ℚ) * 2 = (k : ℚ) * ((k - 1 : ℕ) : ℚ) := by
      have hnat := two_mul_choose_two k
      have hq : (2 : ℚ) * ((k.choose 2 : ℕ) : ℚ) = (k : ℚ) * ((k - 1 : ℕ) : ℚ) := by
        exact_mod_cast hnat
      linarith
    have hneg_pow : ∀ (m : ℕ) (x : EvenCohom g n), (-x) ^ m = (-1 : ℚ) ^ m • x ^ m := by
      intro m x
      rw [neg_eq_neg_one_mul, mul_pow, ← neg_one_smul ℚ (1 : EvenCohom g n)]
      have h1 : ((-1 : ℚ) • (1 : EvenCohom g n)) ^ m = (-1 : ℚ) ^ m • (1 : EvenCohom g n) := by
        induction m with
        | zero => simp
        | succ m ih => rw [pow_succ, pow_succ, ih, smul_mul_smul_comm, mul_one]
      rw [h1, smul_mul_assoc, one_mul]
    have hneg_sign : -((-1 : ℚ) ^ k) = (-1 : ℚ) ^ (k - 1) := by
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
      rw [add_comm 1 m, Nat.add_sub_cancel, pow_succ]; ring
    let P : Fin n → EvenCohom g n := fun a => (-partialPt g n a.1) ^ (k - 1) * ePt a
    have hP_step : ∀ a : Fin n,
        (k : ℚ) • P a = (-partialPt g n a.1) ^ k - (-partialPt g n (a.1 + 1)) ^ k := by
      intro a
      have h := neg_partialPt_succ_pow (g := g) a k hk
      change (k : ℚ) • ((-partialPt g n a.1) ^ (k - 1) * ePt a) = _
      rw [h]; ring
    have hsum_P : ∑ a : Fin n, (k : ℚ) • P a = (-1 : ℚ) ^ (k - 1) • eSumPt g n ^ k := by
      have htel : ∑ a : Fin n, (k : ℚ) • P a =
          -(∑ a : Fin n, ((-partialPt g n (a.1 + 1)) ^ k - (-partialPt g n a.1) ^ k)) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [hP_step a]; ring
      rw [htel, sum_sub_partial (fun j => (-partialPt g n j) ^ k), partialPt_self, partialPt_zero,
        neg_zero, zero_pow (by omega), sub_zero, hneg_pow k (eSumPt g n), ← neg_smul, hneg_sign]
    have hsum_main : ∑ a : Fin n,
        ((-partialPt g n a.1) ^ k - ((k : ℚ) * (a.1 : ℚ)) • P a) =
        (-1 : ℚ) ^ (k - 1) • ((1 - (n : ℚ)) • eSumPt g n ^ k) := by
      have hterm : ∀ a : Fin n,
          (-partialPt g n a.1) ^ k - ((k : ℚ) * (a.1 : ℚ)) • P a =
          (((a.1 + 1 : ℕ) : ℚ) • (-partialPt g n (a.1 + 1)) ^ k -
            (a.1 : ℚ) • (-partialPt g n a.1) ^ k) + (k : ℚ) • P a := by
        intro a
        have h := neg_partialPt_succ_pow (g := g) a k hk
        change _ = (((a.1 + 1 : ℕ) : ℚ) • (-partialPt g n (a.1 + 1)) ^ k -
            (a.1 : ℚ) • (-partialPt g n a.1) ^ k) +
            (k : ℚ) • ((-partialPt g n a.1) ^ (k - 1) * ePt a)
        rw [h, smul_sub, Nat.cast_add, Nat.cast_one, add_smul, one_smul, add_smul, one_smul,
          smul_smul, mul_comm (a.1 : ℚ) (k : ℚ)]
        ring
      simp_rw [hterm]
      rw [Finset.sum_add_distrib,
        sum_sub_partial (fun j => (j : ℚ) • (-partialPt g n j) ^ k),
        partialPt_self, partialPt_zero, Nat.cast_zero, zero_smul, sub_zero,
        hneg_pow k (eSumPt g n), smul_smul, hsum_P]
      rw [smul_smul, ← add_smul]
      congr 1
      have : (n : ℚ) * (-1 : ℚ) ^ k = -((n : ℚ) * (-1 : ℚ) ^ (k - 1)) := by
        rw [← hneg_sign]; ring
      linarith
    have hterm_expand : ∀ a : Fin n, chernRootGen g n α a ^ k =
        ((-partialPt g n a.1) ^ k - ((k : ℚ) * (a.1 : ℚ)) • P a) +
        (α + (g : ℚ) * ((k - 1 : ℕ) : ℚ)) • ((k : ℚ) • P a) -
        (k : ℚ) • ((-partialPt g n a.1) ^ (k - 1) * G a) +
        ((k : ℚ) * ((k - 1 : ℕ) : ℚ)) •
          ((-partialPt g n a.1) ^ (k - 2) *
            ∑ p ∈ Finset.univ.filter (fun p : Fin n × Fin n => p.1 < p.2 ∧ p.2 < a),
              eGamma p.1 p.2 * ePt a) := by
      intro a
      rw [hdecomp a, add_pow_of_cube_eq_zero (hU_cube a) k hk2, hU_sq a]
      have hU_term : (k : ℚ) • ((-partialPt g n a.1) ^ (k - 1) * U a) =
          α • ((k : ℚ) • P a) - ((k : ℚ) * (a.1 : ℚ)) • P a -
            (k : ℚ) • ((-partialPt g n a.1) ^ (k - 1) * G a) := by
        change (k : ℚ) • ((-partialPt g n a.1) ^ (k - 1) * ((α - (a.1 : ℚ)) • ePt a - G a)) = _
        rw [mul_sub, mul_smul_comm, sub_smul, smul_sub, smul_sub, smul_smul, smul_smul, smul_smul]
        change _ = (α * (k : ℚ)) • P a - ((k : ℚ) * (a.1 : ℚ)) • P a - _
        rw [mul_comm (k : ℚ) α]
      have hU2_term : ((k.choose 2 : ℕ) : ℚ) • ((-partialPt g n a.1) ^ (k - 2) *
          ((-2 * (g : ℚ)) • (partialPt g n a.1 * ePt a) +
            (2 : ℚ) • ∑ p ∈ Finset.univ.filter (fun p : Fin n × Fin n => p.1 < p.2 ∧ p.2 < a),
              eGamma p.1 p.2 * ePt a)) =
          ((g : ℚ) * ((k - 1 : ℕ) : ℚ)) • ((k : ℚ) • P a) +
          ((k : ℚ) * ((k - 1 : ℕ) : ℚ)) •
            ((-partialPt g n a.1) ^ (k - 2) *
              ∑ p ∈ Finset.univ.filter (fun p : Fin n × Fin n => p.1 < p.2 ∧ p.2 < a),
                eGamma p.1 p.2 * ePt a) := by
        rw [mul_add, mul_smul_comm, mul_smul_comm, smul_add, smul_smul, smul_smul]
        have hpow_m1 : (-partialPt g n a.1) ^ (k - 2) * (partialPt g n a.1 * ePt a) = -P a := by
          have hk_eq : k - 1 = (k - 2) + 1 := by omega
          change _ = -((-partialPt g n a.1) ^ (k - 1) * ePt a)
          rw [hk_eq, pow_succ]
          ring
        rw [hpow_m1, smul_neg, ← neg_smul, smul_smul]
        congr 1
        · congr 1
          calc
            -(((k.choose 2 : ℕ) : ℚ) * (-2 * (g : ℚ)))
                = (g : ℚ) * (((k.choose 2 : ℕ) : ℚ) * 2) := by ring
            _ = (g : ℚ) * ((k : ℚ) * ((k - 1 : ℕ) : ℚ)) := by rw [hch2]
            _ = (g : ℚ) * ((k - 1 : ℕ) : ℚ) * (k : ℚ) := by ring
        · congr 1
      rw [hU_term, hU2_term, add_smul]
      ring
    -- Evaluate the combined `eGamma` terms.
    have hgamma_sum :
        -(∑ a : Fin n, (k : ℚ) • ((-partialPt g n a.1) ^ (k - 1) * G a)) +
          ∑ a : Fin n, ((k : ℚ) * ((k - 1 : ℕ) : ℚ)) •
            ((-partialPt g n a.1) ^ (k - 2) *
              ∑ p ∈ Finset.univ.filter (fun p : Fin n × Fin n => p.1 < p.2 ∧ p.2 < a),
                eGamma p.1 p.2 * ePt a) =
        (-1 : ℚ) ^ (k - 1) • ((k : ℚ) • (eSumPt g n ^ (k - 1) *
          (-(∑ p ∈ Finset.univ.filter (fun p : Fin n × Fin n => p.1 < p.2), eGamma p.1 p.2)))) := by
      have hA : ∑ a : Fin n, (k : ℚ) • ((-partialPt g n a.1) ^ (k - 1) * G a) =
          (k : ℚ) • ∑ p ∈ Finset.univ.filter (fun p : Fin n × Fin n => p.1 < p.2),
            (-partialPt g n p.2.1) ^ (k - 1) * eGamma p.1 p.2 := by
        rw [← Finset.smul_sum]
        congr 1
        have hstep : ∀ a : Fin n,
            (-partialPt g n a.1) ^ (k - 1) * G a =
            ∑ b ∈ Finset.univ.filter (· < a), (-partialPt g n a.1) ^ (k - 1) * eGamma b a := by
          intro a; change _ * ∑ b ∈ _, _ = _; rw [Finset.mul_sum]
        simp_rw [hstep, Finset.sum_filter]
        rw [Finset.sum_comm, ← Fintype.sum_prod_type']
      have hB : ∑ a : Fin n, ((k : ℚ) * ((k - 1 : ℕ) : ℚ)) •
            ((-partialPt g n a.1) ^ (k - 2) *
              ∑ p ∈ Finset.univ.filter (fun p : Fin n × Fin n => p.1 < p.2 ∧ p.2 < a),
                eGamma p.1 p.2 * ePt a) =
          (k : ℚ) • ∑ p ∈ Finset.univ.filter (fun p : Fin n × Fin n => p.1 < p.2),
            ((-partialPt g n (p.2.1 + 1)) ^ (k - 1) - (-partialPt g n n) ^ (k - 1)) *
              eGamma p.1 p.2 := by
        simp_rw [← smul_smul (k : ℚ) ((k - 1 : ℕ) : ℚ)]
        rw [← Finset.smul_sum]
        congr 1
        have hswap :
            ∑ a : Fin n, ((k - 1 : ℕ) : ℚ) • ((-partialPt g n a.1) ^ (k - 2) *
              ∑ p ∈ Finset.univ.filter (fun p : Fin n × Fin n => p.1 < p.2 ∧ p.2 < a),
                eGamma p.1 p.2 * ePt a) =
            ∑ p ∈ Finset.univ.filter (fun p : Fin n × Fin n => p.1 < p.2),
              (∑ a ∈ Finset.univ.filter (fun a : Fin n => p.2 < a),
                ((k - 1 : ℕ) : ℚ) • ((-partialPt g n a.1) ^ (k - 2) * ePt a)) *
                eGamma p.1 p.2 := by
          have hlhs : ∀ a : Fin n,
              ((k - 1 : ℕ) : ℚ) • ((-partialPt g n a.1) ^ (k - 2) *
                ∑ p ∈ Finset.univ.filter (fun p : Fin n × Fin n => p.1 < p.2 ∧ p.2 < a),
                  eGamma p.1 p.2 * ePt a) =
              ∑ p : Fin n × Fin n,
                if p.1 < p.2 ∧ p.2 < a then
                  ((k - 1 : ℕ) : ℚ) • ((-partialPt g n a.1) ^ (k - 2) * ePt a) *
                    eGamma p.1 p.2
                else 0 := by
            intro a
            rw [Finset.mul_sum, Finset.smul_sum, Finset.sum_filter]
            refine Finset.sum_congr rfl fun p _ => ?_
            split_ifs
            · rw [smul_mul_assoc]; congr 1; ring
            · rfl
          simp_rw [hlhs]
          rw [Finset.sum_comm, Finset.sum_filter]
          refine Finset.sum_congr rfl fun p _ => ?_
          by_cases hp : p.1 < p.2
          · simp only [hp, true_and, ↓reduceIte, Finset.sum_mul, Finset.sum_filter, ite_mul,
              zero_mul]
          · simp only [hp, false_and, ↓reduceIte, Finset.sum_const_zero]
        rw [hswap]
        refine Finset.sum_congr rfl fun p _ => ?_
        congr 1
        have hstep : ∀ a : Fin n,
            ((k - 1 : ℕ) : ℚ) • ((-partialPt g n a.1) ^ (k - 2) * ePt a) =
            (-partialPt g n a.1) ^ (k - 1) - (-partialPt g n (a.1 + 1)) ^ (k - 1) := by
          intro a
          have h := neg_partialPt_succ_pow (g := g) a (k - 1) (by omega)
          have hsub : k - 1 - 1 = k - 2 := by omega
          rw [hsub] at h
          rw [h]; ring
        simp_rw [hstep]
        exact sum_sub_partial_gt (fun j => (-partialPt g n j) ^ (k - 1)) p.2
      rw [hA, hB, ← smul_neg, ← smul_add, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
      have hcomb : ∑ p ∈ Finset.univ.filter (fun p : Fin n × Fin n => p.1 < p.2),
            (-((-partialPt g n p.2.1) ^ (k - 1) * eGamma p.1 p.2) +
              ((-partialPt g n (p.2.1 + 1)) ^ (k - 1) - (-partialPt g n n) ^ (k - 1)) *
                eGamma p.1 p.2) =
          (-1 : ℚ) ^ (k - 1) • (eSumPt g n ^ (k - 1) *
            (-(∑ p ∈ Finset.univ.filter (fun p : Fin n × Fin n => p.1 < p.2),
              eGamma p.1 p.2))) := by
        have hpt_kill : ∀ p ∈ Finset.univ.filter (fun p : Fin n × Fin n => p.1 < p.2),
            -((-partialPt g n p.2.1) ^ (k - 1) * eGamma p.1 p.2) +
              ((-partialPt g n (p.2.1 + 1)) ^ (k - 1) - (-partialPt g n n) ^ (k - 1)) *
                eGamma p.1 p.2 =
            -((-partialPt g n n) ^ (k - 1) * eGamma p.1 p.2) := by
          intro p hp
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
          have hstep := neg_partialPt_succ_pow (g := g) p.2 (k - 1) (by omega)
          have hzero : ((-partialPt g n (p.2.1 + 1)) ^ (k - 1) -
              (-partialPt g n p.2.1) ^ (k - 1)) * eGamma p.1 p.2 = 0 := by
            rw [hstep, sub_sub_cancel_left, neg_mul, smul_mul_assoc, mul_assoc,
              mul_comm (ePt p.2) (eGamma p.1 p.2), eGamma_mul_ePt_right (ne_of_lt hp),
              mul_zero, smul_zero, neg_zero]
          calc
            _ = ((-partialPt g n (p.2.1 + 1)) ^ (k - 1) - (-partialPt g n p.2.1) ^ (k - 1)) *
                  eGamma p.1 p.2 -
                  (-partialPt g n n) ^ (k - 1) * eGamma p.1 p.2 := by ring
            _ = _ := by rw [hzero, zero_sub]
        rw [Finset.sum_congr rfl hpt_kill, partialPt_self, hneg_pow (k - 1) (eSumPt g n)]
        simp_rw [smul_mul_assoc, ← smul_neg]
        rw [← Finset.smul_sum, Finset.sum_neg_distrib, ← Finset.mul_sum, mul_neg]
      rw [hcomb, smul_comm]
    rw [powerSum_eq]
    simp_rw [hterm_expand]
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_add_distrib,
      hsum_main, ← Finset.smul_sum, hsum_P]
    have hrearr :
        (-1 : ℚ) ^ (k - 1) • ((1 - (n : ℚ)) • eSumPt g n ^ k) +
          (α + (g : ℚ) * ((k - 1 : ℕ) : ℚ)) • ((-1 : ℚ) ^ (k - 1) • eSumPt g n ^ k) -
          ∑ a : Fin n, (k : ℚ) • ((-partialPt g n a.1) ^ (k - 1) * G a) +
          ∑ a : Fin n, ((k : ℚ) * ((k - 1 : ℕ) : ℚ)) •
            ((-partialPt g n a.1) ^ (k - 2) *
              ∑ p ∈ Finset.univ.filter (fun p : Fin n × Fin n => p.1 < p.2 ∧ p.2 < a),
                eGamma p.1 p.2 * ePt a) =
        (-1 : ℚ) ^ (k - 1) • ((1 - (n : ℚ)) • eSumPt g n ^ k) +
          (α + (g : ℚ) * ((k - 1 : ℕ) : ℚ)) • ((-1 : ℚ) ^ (k - 1) • eSumPt g n ^ k) +
          (-(∑ a : Fin n, (k : ℚ) • ((-partialPt g n a.1) ^ (k - 1) * G a)) +
            ∑ a : Fin n, ((k : ℚ) * ((k - 1 : ℕ) : ℚ)) •
              ((-partialPt g n a.1) ^ (k - 2) *
                ∑ p ∈ Finset.univ.filter (fun p : Fin n × Fin n => p.1 < p.2 ∧ p.2 < a),
                  eGamma p.1 p.2 * ePt a)) := by ring
    rw [hrearr, hgamma_sum, smul_comm (α + (g : ℚ) * ((k - 1 : ℕ) : ℚ)),
      ← smul_add, ← smul_add]
    congr 1
    rw [eTheta_eq_eSumPt_sub_eGamma, sub_mul, smul_mul_assoc,
      mul_comm (eSumPt g n) (eSumPt g n ^ (k - 1)), ← pow_succ,
      Nat.sub_add_cancel hk, smul_sub, ← add_smul]
    have hcoeff : 1 - (n : ℚ) + (α + (g : ℚ) * ((k - 1 : ℕ) : ℚ)) =
        (α - (g : ℚ) + 1 - (n : ℚ)) + (k : ℚ) * (g : ℚ) := by
      rw [Nat.cast_sub hk, Nat.cast_one]; ring
    rw [hcoeff, add_smul, mul_smul, mul_comm (eSumPt g n ^ (k - 1)), neg_mul, smul_neg]
    ring

/-- Power sums of the Brill–Noether filtration Chern roots `chernRoot g n m`. -/
lemma powerSum_chernRoot (g n m : ℕ) {k : ℕ} (hk : 1 ≤ k) :
    powerSum (chernRoot g n m) k =
      (-1 : ℚ) ^ (k - 1) •
        (((g : ℚ) - 1 - (m : ℚ) - (n : ℚ)) • eSumPt g n ^ k +
          (k : ℚ) • (eTheta g n * eSumPt g n ^ (k - 1))) := by
  have hf : chernRoot g n m = chernRootGen g n (2 * (g : ℚ) - 2 - (m : ℚ)) :=
    funext (chernRoot_eq g n m)
  have h := powerSum_chernRootGen g n (2 * (g : ℚ) - 2 - (m : ℚ)) hk
  have hc : 2 * (g : ℚ) - 2 - (m : ℚ) - (g : ℚ) + 1 - (n : ℚ) =
      (g : ℚ) - 1 - (m : ℚ) - (n : ℚ) := by ring
  rw [hf, h, hc]

/-! ### 2. Complete Symmetric Polynomials and the Macdonald Formula -/

private lemma poly_coeff_finset_sum {ι : Type*} (s : Finset ι)
    (f : ι → Polynomial (EvenCohom g n)) (k : ℕ) :
    (∑ i ∈ s, f i).coeff k = ∑ i ∈ s, (f i).coeff k := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, Polynomial.coeff_add, ih]

/-- Exact polynomial inverse `(1 - x T)⁻¹ = ∑_{j=0}^n x^j T^j` for nilpotent `x`. -/
noncomputable def invOneSubPoly (x : EvenCohom g n) : Polynomial (EvenCohom g n) :=
  ∑ j ∈ Finset.range (n + 1), Polynomial.monomial j (x ^ j)

@[simp]
lemma invOneSubPoly_coeff (x : EvenCohom g n) (k : ℕ) :
    (invOneSubPoly x).coeff k = if k ≤ n then x ^ k else 0 := by
  unfold invOneSubPoly
  rw [poly_coeff_finset_sum]
  simp_rw [Polynomial.coeff_monomial]
  by_cases hk : k ≤ n
  · rw [Finset.sum_eq_single k]
    · simp [hk]
    · intro j _ hjk; simp [hjk]
    · intro h; exact (h (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))).elim
  · rw [ite_eq_right_iff.mpr fun h => (hk h).elim]
    refine Finset.sum_eq_zero fun j hj => ?_
    have hjn : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hne : j ≠ k := by omega
    simp [hne]

lemma one_sub_mul_invOneSubPoly {x : EvenCohom g n} (hx : x.HasMinDeg 2) :
    (1 - Polynomial.C x * Polynomial.X) * invOneSubPoly x = 1 := by
  refine AddMonoidAlgebra.ext (DFunLike.ext _ _ fun k ↦ ?_)
  rw [sub_mul, one_mul, Polynomial.coeff_sub, mul_assoc, Polynomial.coeff_C_mul]
  cases k with
  | zero =>
    simp
  | succ k =>
    rw [Polynomial.coeff_one, ite_eq_right_iff.mpr fun h => (Nat.succ_ne_zero k h).elim,
      Polynomial.coeff_X_mul, invOneSubPoly_coeff, invOneSubPoly_coeff]
    by_cases hk1 : k + 1 ≤ n
    · have hk : k ≤ n := by omega
      simp only [hk1, hk, ↓reduceIte, pow_succ']
      ring
    · by_cases hk : k ≤ n
      · have hkn : k = n := by omega
        subst hkn
        simp only [hk1, le_refl, ↓reduceIte, zero_sub, ← pow_succ']
        rw [pow_eq_zero_of_hasMinDeg_two hx (Nat.lt_succ_self k), neg_zero]
      · simp [hk1, hk]

lemma derivative_invOneSubPoly {x : EvenCohom g n} (hx : x.HasMinDeg 2) :
    Polynomial.derivative (invOneSubPoly x) =
      invOneSubPoly x * (Polynomial.C x * invOneSubPoly x) := by
  have h1 := congrArg Polynomial.derivative (one_sub_mul_invOneSubPoly hx)
  rw [Polynomial.derivative_mul, Polynomial.derivative_sub, Polynomial.derivative_one,
    Polynomial.derivative_mul, Polynomial.derivative_C, Polynomial.derivative_X,
    zero_mul, zero_add, mul_one, zero_sub] at h1
  have h2 : (1 - Polynomial.C x * Polynomial.X) * Polynomial.derivative (invOneSubPoly x) =
      Polynomial.C x * invOneSubPoly x := by
    calc
      _ = (-(Polynomial.C x) * invOneSubPoly x +
            (1 - Polynomial.C x * Polynomial.X) * Polynomial.derivative (invOneSubPoly x)) +
            Polynomial.C x * invOneSubPoly x := by ring
      _ = 0 + Polynomial.C x * invOneSubPoly x := by rw [h1]
      _ = _ := zero_add _
  calc
    Polynomial.derivative (invOneSubPoly x)
        = 1 * Polynomial.derivative (invOneSubPoly x) := (one_mul _).symm
    _ = ((1 - Polynomial.C x * Polynomial.X) * invOneSubPoly x) *
          Polynomial.derivative (invOneSubPoly x) := by rw [one_sub_mul_invOneSubPoly hx]
    _ = invOneSubPoly x *
          ((1 - Polynomial.C x * Polynomial.X) * Polynomial.derivative (invOneSubPoly x)) := by
        ring
    _ = invOneSubPoly x * (Polynomial.C x * invOneSubPoly x) := by rw [h2]

/-- Generating polynomial `∏_a (1 - f_a T)⁻¹` for complete symmetric polynomials. -/
noncomputable def hSymPoly {m : ℕ} (f : Fin m → EvenCohom g n) : Polynomial (EvenCohom g n) :=
  ∏ a : Fin m, invOneSubPoly (f a)

/-- `k`-th complete homogeneous symmetric polynomial `h_k(f)` in `EvenCohom g n`. -/
noncomputable def hSym {m : ℕ} (f : Fin m → EvenCohom g n) (k : ℕ) : EvenCohom g n :=
  (hSymPoly f).coeff k

lemma hSym_eq {m : ℕ} (f : Fin m → EvenCohom g n) (k : ℕ) :
    hSym f k = (hSymPoly f).coeff k := rfl

lemma hSymPoly_eq {m : ℕ} (f : Fin m → EvenCohom g n) :
    hSymPoly f = ∏ a : Fin m, invOneSubPoly (f a) := rfl

@[simp]
lemma hSym_zero {m : ℕ} (f : Fin m → EvenCohom g n) : hSym f 0 = 1 := by
  unfold hSym hSymPoly
  have h : ∀ (s : Finset (Fin m)), (∏ a ∈ s, invOneSubPoly (f a)).coeff 0 = 1 := by
    intro s
    classical
    induction s using Finset.induction with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.prod_insert ha, Polynomial.mul_coeff_zero, invOneSubPoly_coeff,
        ite_eq_left_iff.mpr (fun h => (h (Nat.zero_le n)).elim), pow_zero, ih, one_mul]
  exact h Finset.univ

lemma hSym_hasMinDeg {m : ℕ} {f : Fin m → EvenCohom g n}
    (hf : ∀ a, (f a).HasMinDeg 2) (k : ℕ) : (hSym f k).HasMinDeg (2 * k) := by
  unfold hSym hSymPoly
  have h : ∀ (s : Finset (Fin m)) (j : ℕ),
      ((∏ a ∈ s, invOneSubPoly (f a)).coeff j).HasMinDeg (2 * j) := by
    intro s
    classical
    induction s using Finset.induction with
    | empty =>
      intro j
      rw [Finset.prod_empty, Polynomial.coeff_one]
      split_ifs with hj
      · subst hj; intro u _; exact Nat.zero_le _
      · exact HasMinDeg.zero _
    | insert a s ha ih =>
      intro j
      rw [Finset.prod_insert ha, Polynomial.coeff_mul]
      refine HasMinDeg.sum fun p hp => ?_
      have hpj : p.1 + p.2 = j := Finset.mem_antidiagonal.mp hp
      rw [invOneSubPoly_coeff]
      split_ifs
      · have hdeg : ((f a) ^ p.1 * (∏ b ∈ s, invOneSubPoly (f b)).coeff p.2).HasMinDeg
            (p.1 * 2 + 2 * p.2) :=
          ((hf a).pow p.1).mul (ih p.2)
        have heq : p.1 * 2 + 2 * p.2 = 2 * j := by omega
        rwa [heq] at hdeg
      · rw [zero_mul]; exact HasMinDeg.zero _
  exact h Finset.univ k

private lemma derivative_prod_eq_mul_sum {ι : Type*} {R : Type*} [CommRing R]
    (s : Finset ι) (P Q : ι → Polynomial R)
    (hP : ∀ i ∈ s, Polynomial.derivative (P i) = P i * Q i) :
    Polynomial.derivative (∏ i ∈ s, P i) = (∏ i ∈ s, P i) * ∑ i ∈ s, Q i := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, Polynomial.derivative_mul,
      hP a (Finset.mem_insert_self a s),
      ih fun i hi => hP i (Finset.mem_insert_of_mem hi)]
    ring

lemma derivative_hSymPoly {m : ℕ} {f : Fin m → EvenCohom g n}
    (hf : ∀ a, (f a).HasMinDeg 2) :
    Polynomial.derivative (hSymPoly f) =
      hSymPoly f * ∑ j ∈ Finset.range n, Polynomial.monomial j (powerSum f (j + 1)) := by
  unfold hSymPoly
  rw [derivative_prod_eq_mul_sum Finset.univ (fun a => invOneSubPoly (f a))
    (fun a => Polynomial.C (f a) * invOneSubPoly (f a))
    (fun a _ => derivative_invOneSubPoly (hf a))]
  congr 1
  refine AddMonoidAlgebra.ext (DFunLike.ext _ _ fun k ↦ ?_)
  rw [poly_coeff_finset_sum, poly_coeff_finset_sum]
  simp_rw [Polynomial.coeff_C_mul, invOneSubPoly_coeff, Polynomial.coeff_monomial,
    Finsupp.single_apply]
  by_cases hk : k < n
  · rw [Finset.sum_eq_single k]
    · simp only [powerSum_eq]
      refine Finset.sum_congr rfl fun a _ => ?_
      have hkn : k ≤ n := le_of_lt hk
      rw [ite_eq_left_iff.mpr fun h => (h hkn).elim, ← pow_succ']
    · intro j _ hjk; simp [hjk]
    · intro h; exact (h (Finset.mem_range.mpr hk)).elim
  · have hrhs : ∑ j ∈ Finset.range n, (if j = k then powerSum f (j + 1) else 0) = 0 := by
      refine Finset.sum_eq_zero fun j hj => ?_
      have hne : j ≠ k := by have := Finset.mem_range.mp hj; omega
      simp [hne]
    rw [hrhs]
    refine Finset.sum_eq_zero fun a _ => ?_
    split_ifs with hkn
    · have hkeq : k = n := by omega
      subst hkeq
      rw [← pow_succ', pow_eq_zero_of_hasMinDeg_two (hf a) (Nat.lt_succ_self k)]
    · rw [mul_zero]

/-- Rational descending binomial coefficient `q (q - 1) ⋯ (q - r + 1) / r!`. -/
def descBinom (q : ℚ) : ℕ → ℚ
  | 0 => 1
  | r + 1 => descBinom q r * (q - (r : ℚ)) / ((r + 1 : ℕ) : ℚ)

@[simp]
lemma descBinom_zero (q : ℚ) : descBinom q 0 = 1 := rfl

lemma descBinom_succ (q : ℚ) (r : ℕ) :
    descBinom q (r + 1) = descBinom q r * (q - (r : ℚ)) / ((r + 1 : ℕ) : ℚ) := rfl

lemma mul_descBinom_succ (q : ℚ) (r : ℕ) :
    ((r + 1 : ℕ) : ℚ) * descBinom q (r + 1) = descBinom q r * (q - (r : ℚ)) := by
  rw [descBinom_succ]
  have hne : ((r + 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero r)
  field_simp

lemma descBinom_add_one (q : ℚ) (r : ℕ) :
    descBinom (q + 1) (r + 1) = descBinom q (r + 1) + descBinom q r := by
  induction r with
  | zero =>
    simp only [descBinom_succ, descBinom_zero, Nat.cast_zero, sub_zero, one_mul, zero_add,
      Nat.cast_one, div_one]
  | succ r ih =>
    rw [descBinom_succ, ih, descBinom_succ q (r + 1)]
    have h1 := mul_descBinom_succ q r
    have hne : ((r + 2 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero (r + 1))
    field_simp
    push_cast at h1 ⊢
    nlinarith [h1]

lemma descBinom_natCast (m k : ℕ) : descBinom (m : ℚ) k = (m.choose k : ℚ) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [descBinom_succ, ih]
    have hne : ((k + 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
    field_simp
    by_cases hkm : k < m
    · have hnat := Nat.choose_succ_right_eq m k
      have hq : (m.choose (k + 1) : ℚ) * ((k + 1 : ℕ) : ℚ) =
          (m.choose k : ℚ) * ((m - k : ℕ) : ℚ) := by
        exact_mod_cast (by linarith : m.choose (k + 1) * (k + 1) = m.choose k * (m - k))
      rw [Nat.cast_sub (le_of_lt hkm)] at hq
      linarith
    · have hmk : m ≤ k := not_lt.mp hkm
      rw [Nat.choose_eq_zero_of_lt (by omega : m < k + 1), Nat.cast_zero, mul_zero]
      rcases eq_or_lt_of_le hmk with rfl | hlt
      · ring
      · rw [Nat.choose_eq_zero_of_lt hlt, Nat.cast_zero, zero_mul]

/-- Truncated binomial polynomial `P(q, T) = ∑_{r=0}^n descBinom q r · X^r T^r`. -/
private noncomputable def binomPoly (g n : ℕ) (q : ℚ) : Polynomial (EvenCohom g n) :=
  ∑ r ∈ Finset.range (n + 1), Polynomial.monomial r (descBinom q r • eSumPt g n ^ r)

private lemma binomPoly_coeff (q : ℚ) (k : ℕ) :
    (binomPoly g n q).coeff k = if k ≤ n then descBinom q k • eSumPt g n ^ k else 0 := by
  unfold binomPoly
  rw [poly_coeff_finset_sum]
  simp_rw [Polynomial.coeff_monomial]
  by_cases hk : k ≤ n
  · rw [Finset.sum_eq_single k]
    · simp [hk]
    · intro r _ hrk; simp [hrk]
    · intro h; exact (h (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))).elim
  · rw [ite_eq_right_iff.mpr fun h => (hk h).elim]
    refine Finset.sum_eq_zero fun r hr => ?_
    have hrn : r ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
    have hne : r ≠ k := by omega
    simp [hne]

private lemma one_add_X_mul_invNegSumPt :
    (1 + Polynomial.C (eSumPt g n) * Polynomial.X) * invOneSubPoly (-eSumPt g n) = 1 := by
  have h := one_sub_mul_invOneSubPoly (hasMinDeg_eSumPt (g := g) (n := n)).neg
  simpa only [map_neg, neg_mul, sub_neg_eq_add] using h

private lemma one_add_X_mul_binomPoly (q : ℚ) :
    (1 + Polynomial.C (eSumPt g n) * Polynomial.X) * binomPoly g n q =
      binomPoly g n (q + 1) := by
  refine AddMonoidAlgebra.ext (DFunLike.ext _ _ fun k ↦ ?_)
  rw [add_mul, one_mul, Polynomial.coeff_add, mul_assoc, Polynomial.coeff_C_mul]
  cases k with
  | zero =>
    simp [binomPoly_coeff]
  | succ k =>
    rw [Polynomial.coeff_X_mul, binomPoly_coeff, binomPoly_coeff, binomPoly_coeff]
    by_cases hk1 : k + 1 ≤ n
    · have hk : k ≤ n := by omega
      simp only [hk1, hk, ↓reduceIte, mul_smul_comm, ← pow_succ', ← add_smul, descBinom_add_one]
    · by_cases hk : k ≤ n
      · have hkn : k = n := by omega
        subst hkn
        simp only [hk1, le_refl, ↓reduceIte, zero_add, mul_smul_comm, ← pow_succ']
        rw [pow_eq_zero_of_hasMinDeg_two hasMinDeg_eSumPt (Nat.lt_succ_self k), smul_zero]
      · simp [hk1, hk]

private lemma binomPoly_mul_invNeg_pow (q : ℚ) (j : ℕ) :
    binomPoly g n q * invOneSubPoly (-eSumPt g n) ^ j = binomPoly g n (q - (j : ℚ)) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ, ← mul_assoc, ih]
    have h1 := one_add_X_mul_binomPoly (g := g) (n := n) (q - ((j + 1 : ℕ) : ℚ))
    have hq : q - ((j + 1 : ℕ) : ℚ) + 1 = q - (j : ℚ) := by push_cast; ring
    rw [hq] at h1
    calc
      binomPoly g n (q - (j : ℚ)) * invOneSubPoly (-eSumPt g n)
          = ((1 + Polynomial.C (eSumPt g n) * Polynomial.X) *
              binomPoly g n (q - ((j + 1 : ℕ) : ℚ))) * invOneSubPoly (-eSumPt g n) := by
            rw [h1]
      _ = ((1 + Polynomial.C (eSumPt g n) * Polynomial.X) * invOneSubPoly (-eSumPt g n)) *
            binomPoly g n (q - ((j + 1 : ℕ) : ℚ)) := by ring
      _ = binomPoly g n (q - ((j + 1 : ℕ) : ℚ)) := by
            rw [one_add_X_mul_invNegSumPt, one_mul]

private lemma derivative_binomPoly (q : ℚ) :
    Polynomial.derivative (binomPoly g n q) =
      binomPoly g n q * (Polynomial.C (q • eSumPt g n) * invOneSubPoly (-eSumPt g n)) := by
  have h1 : (1 + Polynomial.C (eSumPt g n) * Polynomial.X) *
      Polynomial.derivative (binomPoly g n q) =
      Polynomial.C (q • eSumPt g n) * binomPoly g n q := by
    refine AddMonoidAlgebra.ext (DFunLike.ext _ _ fun k ↦ ?_)
    rw [add_mul, one_mul, Polynomial.coeff_add, mul_assoc, Polynomial.coeff_C_mul,
      Polynomial.coeff_C_mul, Polynomial.coeff_derivative, binomPoly_coeff, binomPoly_coeff]
    have hcast_succ : ∀ (m : ℕ) (z : EvenCohom g n),
        z * ((m : EvenCohom g n) + 1) = ((m + 1 : ℕ) : ℚ) • z := by
      intro m z
      rw [← Nat.cast_succ, mul_comm, ← nsmul_eq_mul, ← Nat.cast_smul_eq_nsmul ℚ]
    cases k with
    | zero =>
      simp only [Polynomial.coeff_X_mul_zero, mul_zero, add_zero, zero_add, Nat.zero_le, ↓reduceIte,
        descBinom_zero, pow_zero, one_smul, mul_one, hcast_succ]
      split_ifs with h1n
      · rw [Nat.cast_one, one_smul, descBinom_succ, descBinom_zero, Nat.cast_zero, sub_zero,
          one_mul, Nat.cast_one, div_one, pow_one]
      · have hn0 : n = 0 := by omega
        subst hn0
        have he0 : eSumPt g 0 = 0 := by rw [eSumPt_eq]; simp
        rw [he0, smul_zero, smul_zero]
    | succ k =>
      rw [Polynomial.coeff_X_mul, Polynomial.coeff_derivative, binomPoly_coeff]
      by_cases hk2 : k + 2 ≤ n
      · have hk1 : k + 1 ≤ n := by omega
        simp only [hk2, hk1, ↓reduceIte, hcast_succ, smul_smul, mul_smul_comm, smul_mul_assoc,
          ← pow_succ', ← add_smul]
        congr 1
        rw [mul_descBinom_succ]
        push_cast
        ring
      · by_cases hk1 : k + 1 ≤ n
        · have hkn : k + 1 = n := by omega
          simp only [hk2, hk1, ↓reduceIte, hcast_succ, smul_smul,
            mul_smul_comm, smul_mul_assoc, ← pow_succ']
          have hzero : eSumPt g n ^ (k + 2) = 0 :=
            pow_eq_zero_of_hasMinDeg_two hasMinDeg_eSumPt (by omega)
          rw [hzero, smul_zero, smul_zero, smul_zero, add_zero]
        · simp [hk2, hk1]
  calc
    Polynomial.derivative (binomPoly g n q)
        = ((1 + Polynomial.C (eSumPt g n) * Polynomial.X) * invOneSubPoly (-eSumPt g n)) *
            Polynomial.derivative (binomPoly g n q) := by
          rw [one_add_X_mul_invNegSumPt, one_mul]
    _ = invOneSubPoly (-eSumPt g n) *
          ((1 + Polynomial.C (eSumPt g n) * Polynomial.X) *
            Polynomial.derivative (binomPoly g n q)) := by ring
    _ = binomPoly g n q * (Polynomial.C (q • eSumPt g n) * invOneSubPoly (-eSumPt g n)) := by
          rw [h1]; ring

/-- Exponential theta polynomial `∑_{j=0}^n (θ T / (1 + X T))^j / j!`. -/
private noncomputable def expThetaPoly (g n : ℕ) : Polynomial (EvenCohom g n) :=
  ∑ j ∈ Finset.range (n + 1),
    Polynomial.C (((j.factorial : ℚ)⁻¹) • (1 : EvenCohom g n)) *
      (Polynomial.C (eTheta g n) * Polynomial.X * invOneSubPoly (-eSumPt g n)) ^ j

private lemma derivative_expThetaPoly (g n : ℕ) :
    Polynomial.derivative (expThetaPoly g n) =
      expThetaPoly g n * (Polynomial.C (eTheta g n) * invOneSubPoly (-eSumPt g n) ^ 2) := by
  let A := invOneSubPoly (-eSumPt g n)
  let U := Polynomial.C (eTheta g n) * Polynomial.X * A
  have hA_deriv : Polynomial.derivative A = -Polynomial.C (eSumPt g n) * A ^ 2 := by
    change Polynomial.derivative (invOneSubPoly (-eSumPt g n)) = _
    rw [derivative_invOneSubPoly hasMinDeg_eSumPt.neg, map_neg]
    ring
  have hU_deriv : Polynomial.derivative U = Polynomial.C (eTheta g n) * A ^ 2 := by
    change Polynomial.derivative (Polynomial.C (eTheta g n) * Polynomial.X * A) = _
    rw [Polynomial.derivative_mul, Polynomial.derivative_mul, Polynomial.derivative_C,
      Polynomial.derivative_X, zero_mul, zero_add, mul_one, hA_deriv]
    calc
      Polynomial.C (eTheta g n) * A +
          Polynomial.C (eTheta g n) * Polynomial.X * (-Polynomial.C (eSumPt g n) * A ^ 2)
          = Polynomial.C (eTheta g n) * A *
              (1 - Polynomial.C (eSumPt g n) * Polynomial.X * A) := by ring
      _ = Polynomial.C (eTheta g n) * A *
            ((1 + Polynomial.C (eSumPt g n) * Polynomial.X) * A -
              Polynomial.C (eSumPt g n) * Polynomial.X * A) := by
          rw [one_add_X_mul_invNegSumPt]
      _ = Polynomial.C (eTheta g n) * A ^ 2 := by ring
  have hU_top : U ^ n * (Polynomial.C (eTheta g n) * A ^ 2) = 0 := by
    have hpow : U ^ n * (Polynomial.C (eTheta g n) * A ^ 2) =
        Polynomial.C (eTheta g n ^ (n + 1)) * (Polynomial.X ^ n * A ^ (n + 2)) := by
      change (Polynomial.C (eTheta g n) * Polynomial.X * A) ^ n *
          (Polynomial.C (eTheta g n) * A ^ 2) = _
      rw [mul_pow, mul_pow, ← map_pow]
      have h1 : Polynomial.C (eTheta g n ^ (n + 1)) =
          Polynomial.C (eTheta g n ^ n) * Polynomial.C (eTheta g n) := by
        rw [pow_succ, map_mul]
      rw [h1]; ring
    rw [hpow, pow_eq_zero_of_hasMinDeg_two hasMinDeg_eTheta (Nat.lt_succ_self n), map_zero,
      zero_mul]
  unfold expThetaPoly
  change Polynomial.derivative (∑ j ∈ Finset.range (n + 1),
      Polynomial.C (((j.factorial : ℚ)⁻¹) • (1 : EvenCohom g n)) * U ^ j) =
    (∑ j ∈ Finset.range (n + 1),
      Polynomial.C (((j.factorial : ℚ)⁻¹) • (1 : EvenCohom g n)) * U ^ j) *
      (Polynomial.C (eTheta g n) * A ^ 2)
  rw [map_sum, Finset.sum_range_succ', Finset.sum_mul, Finset.sum_range_succ, mul_assoc, hU_top,
    mul_zero, add_zero]
  simp only [pow_zero, mul_one, Polynomial.derivative_C, add_zero]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Polynomial.derivative_mul, Polynomial.derivative_C, zero_mul, zero_add,
    Polynomial.derivative_pow, hU_deriv]
  have hnat : ((j + 1 : ℕ) : EvenCohom g n) = ((j + 1 : ℕ) : ℚ) • (1 : EvenCohom g n) := by
    rw [Nat.cast_smul_eq_nsmul, nsmul_one]
  rw [Nat.add_sub_cancel, hnat]
  have hcoef :
      Polynomial.C ((((j + 1).factorial : ℚ)⁻¹) • (1 : EvenCohom g n)) *
        Polynomial.C (((j + 1 : ℕ) : ℚ) • (1 : EvenCohom g n)) =
      Polynomial.C (((j.factorial : ℚ)⁻¹) • (1 : EvenCohom g n)) := by
    rw [← map_mul, smul_mul_smul_comm, mul_one]
    congr 2
    rw [Nat.factorial_succ, Nat.cast_mul]
    have h1 : ((j + 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero j)
    have h2 : (j.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
    field_simp
  calc
    Polynomial.C ((((j + 1).factorial : ℚ)⁻¹) • (1 : EvenCohom g n)) *
        (Polynomial.C (((j + 1 : ℕ) : ℚ) • (1 : EvenCohom g n)) * U ^ j *
          (Polynomial.C (eTheta g n) * A ^ 2))
        = (Polynomial.C ((((j + 1).factorial : ℚ)⁻¹) • (1 : EvenCohom g n)) *
            Polynomial.C (((j + 1 : ℕ) : ℚ) • (1 : EvenCohom g n))) *
            (U ^ j * (Polynomial.C (eTheta g n) * A ^ 2)) := by ring
    _ = Polynomial.C (((j.factorial : ℚ)⁻¹) • (1 : EvenCohom g n)) * U ^ j *
          (Polynomial.C (eTheta g n) * A ^ 2) := by rw [hcoef]; ring

private lemma poly_ode_unique {F G L : Polynomial (EvenCohom g n)}
    (hF0 : F.coeff 0 = 1) (hG0 : G.coeff 0 = 1)
    (hF : Polynomial.derivative F = F * L) (hG : Polynomial.derivative G = G * L) :
    F = G := by
  refine AddMonoidAlgebra.ext (DFunLike.ext _ _ fun k ↦ ?_)
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    cases k with
    | zero => rw [hF0, hG0]
    | succ k =>
      have hFc := congrArg (fun P => P.coeff k) hF
      have hGc := congrArg (fun P => P.coeff k) hG
      rw [Polynomial.coeff_derivative, Polynomial.coeff_mul] at hFc hGc
      have hsum : ∑ p ∈ Finset.antidiagonal k, F.coeff p.1 * L.coeff p.2 =
          ∑ p ∈ Finset.antidiagonal k, G.coeff p.1 * L.coeff p.2 := by
        refine Finset.sum_congr rfl fun p hp => ?_
        have hlt : p.1 < k + 1 := by
          have := (Finset.mem_antidiagonal.mp hp)
          omega
        rw [ih p.1 hlt]
      have heq : F.coeff (k + 1) * ((k : EvenCohom g n) + 1) =
          G.coeff (k + 1) * ((k : EvenCohom g n) + 1) := by
        rw [hFc, hGc, hsum]
      have hsmul : ∀ z : EvenCohom g n,
          z * ((k : EvenCohom g n) + 1) = ((k + 1 : ℕ) : ℚ) • z := by
        intro z; rw [← Nat.cast_succ, mul_comm, ← nsmul_eq_mul, ← Nat.cast_smul_eq_nsmul ℚ]
      rw [hsmul, hsmul] at heq
      have hne : ((k + 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
      have hinv := congrArg (fun z : EvenCohom g n => (((k + 1 : ℕ) : ℚ)⁻¹) • z) heq
      simpa only [smul_smul, inv_mul_cancel₀ hne, one_smul] using hinv

private lemma hSymPoly_chernRootGen (g n : ℕ) (α : ℚ) :
    hSymPoly (chernRootGen g n α) =
      binomPoly g n (α - (g : ℚ) + 1 - (n : ℚ)) * expThetaPoly g n := by
  set β : ℚ := α - (g : ℚ) + 1 - (n : ℚ)
  set L : Polynomial (EvenCohom g n) :=
    ∑ j ∈ Finset.range n, Polynomial.monomial j (powerSum (chernRootGen g n α) (j + 1))
  have hF0 : (hSymPoly (chernRootGen g n α)).coeff 0 = 1 := hSym_zero _
  have hG0 : (binomPoly g n β * expThetaPoly g n).coeff 0 = 1 := by
    rw [Polynomial.mul_coeff_zero, binomPoly_coeff,
      ite_eq_left_iff.mpr fun h => (h (Nat.zero_le n)).elim, descBinom_zero, pow_zero, one_smul,
      one_mul]
    unfold expThetaPoly
    rw [poly_coeff_finset_sum, Finset.sum_eq_single 0]
    · simp
    · intro j _ hj
      rw [Polynomial.mul_coeff_zero]
      have h0 : ((Polynomial.C (eTheta g n) * Polynomial.X * invOneSubPoly (-eSumPt g n)) ^ j).coeff
          0 = 0 := by
        obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj
        rw [pow_succ, Polynomial.mul_coeff_zero, Polynomial.mul_coeff_zero,
          Polynomial.mul_coeff_zero, Polynomial.coeff_X_zero, mul_zero, zero_mul, mul_zero]
      rw [h0, mul_zero]
    · intro h; exact (h (Finset.mem_range.mpr (Nat.zero_lt_succ n))).elim
  have hL_eq :
      Polynomial.C (β • eSumPt g n) * invOneSubPoly (-eSumPt g n) +
        Polynomial.C (eTheta g n) * invOneSubPoly (-eSumPt g n) ^ 2 = L := by
    refine AddMonoidAlgebra.ext (DFunLike.ext _ _ fun k ↦ ?_)
    rw [Polynomial.coeff_add, Polynomial.coeff_C_mul, invOneSubPoly_coeff,
      Polynomial.coeff_C_mul, pow_two, Polynomial.coeff_mul]
    have hL_coeff : L.coeff k =
        if k < n then powerSum (chernRootGen g n α) (k + 1) else 0 := by
      change (∑ j ∈ Finset.range n,
        Polynomial.monomial j (powerSum (chernRootGen g n α) (j + 1))).coeff k = _
      rw [poly_coeff_finset_sum]
      simp_rw [Polynomial.coeff_monomial, Finsupp.single_apply]
      by_cases hk : k < n
      · rw [Finset.sum_eq_single k]
        · simp [hk]
        · intro j _ hjk; simp [hjk]
        · intro h; exact (h (Finset.mem_range.mpr hk)).elim
      · rw [ite_eq_right_iff.mpr fun h => (hk h).elim]
        refine Finset.sum_eq_zero fun j hj => ?_
        have hne : j ≠ k := by have := Finset.mem_range.mp hj; omega
        simp [hne]
    rw [hL_coeff]
    have hneg_pow : ∀ (m : ℕ) (x : EvenCohom g n), (-x) ^ m = (-1 : ℚ) ^ m • x ^ m := by
      intro m x
      rw [neg_eq_neg_one_mul, mul_pow, ← neg_one_smul ℚ (1 : EvenCohom g n)]
      have h1 : ((-1 : ℚ) • (1 : EvenCohom g n)) ^ m = (-1 : ℚ) ^ m • (1 : EvenCohom g n) := by
        induction m with
        | zero => simp
        | succ m ih => rw [pow_succ, pow_succ, ih, smul_mul_smul_comm, mul_one]
      rw [h1, smul_mul_assoc, one_mul]
    by_cases hk : k < n
    · have hkn : k ≤ n := le_of_lt hk
      rw [ite_eq_left_iff.mpr fun h => (h hkn).elim, ite_eq_left_iff.mpr fun h => (h hk).elim,
        powerSum_chernRootGen g n α (Nat.succ_pos k), Nat.succ_sub_one]
      have hsum : ∑ p ∈ Finset.antidiagonal k,
            (invOneSubPoly (-eSumPt g n)).coeff p.1 * (invOneSubPoly (-eSumPt g n)).coeff p.2 =
          ((k + 1 : ℕ) : ℚ) • ((-1 : ℚ) ^ k • eSumPt g n ^ k) := by
        have hterm : ∀ p ∈ Finset.antidiagonal k,
            (invOneSubPoly (-eSumPt g n)).coeff p.1 * (invOneSubPoly (-eSumPt g n)).coeff p.2 =
            (-1 : ℚ) ^ k • eSumPt g n ^ k := by
          intro p hp
          have hpk : p.1 + p.2 = k := Finset.mem_antidiagonal.mp hp
          have hp1 : p.1 ≤ n := by omega
          have hp2 : p.2 ≤ n := by omega
          rw [invOneSubPoly_coeff, invOneSubPoly_coeff,
            ite_eq_left_iff.mpr fun h => (h hp1).elim,
            ite_eq_left_iff.mpr fun h => (h hp2).elim, ← pow_add, hpk, hneg_pow]
        rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.Nat.card_antidiagonal,
          ← Nat.cast_smul_eq_nsmul ℚ]
      rw [hsum, hneg_pow, smul_mul_smul_comm, ← pow_succ', mul_smul_comm, mul_smul_comm,
        smul_comm ((k + 1 : ℕ) : ℚ), mul_comm β ((-1 : ℚ) ^ k), ← smul_smul, ← smul_add]
    · rw [ite_eq_right_iff.mpr fun h => (hk h).elim]
      have h1 : (β • eSumPt g n) * (if k ≤ n then (-eSumPt g n) ^ k else 0) = 0 := by
        split_ifs with hkn
        · have hkeq : k = n := by omega
          subst hkeq
          rw [hneg_pow, smul_mul_smul_comm, ← pow_succ',
            pow_eq_zero_of_hasMinDeg_two hasMinDeg_eSumPt (Nat.lt_succ_self k), smul_zero]
        · rw [mul_zero]
      have h2 : eTheta g n * ∑ p ∈ Finset.antidiagonal k,
            (invOneSubPoly (-eSumPt g n)).coeff p.1 *
              (invOneSubPoly (-eSumPt g n)).coeff p.2 = 0 := by
        rw [Finset.mul_sum]
        refine Finset.sum_eq_zero fun p hp => ?_
        have hpk : p.1 + p.2 = k := Finset.mem_antidiagonal.mp hp
        rw [invOneSubPoly_coeff, invOneSubPoly_coeff]
        split_ifs
        · rw [← pow_add, hpk, hneg_pow, mul_smul_comm]
          have hdeg : (eTheta g n * eSumPt g n ^ k).HasMinDeg (2 + k * 2) :=
            hasMinDeg_eTheta.mul (hasMinDeg_eSumPt.pow k)
          rw [eq_zero_of_hasMinDeg_gt (by omega) hdeg, smul_zero]
        · simp
        · simp
        · simp
      rw [h1, h2, add_zero]
  refine poly_ode_unique hF0 hG0 (derivative_hSymPoly (hasMinDeg_chernRootGen g n α)) ?_
  change Polynomial.derivative (binomPoly g n β * expThetaPoly g n) =
    binomPoly g n β * expThetaPoly g n * L
  rw [Polynomial.derivative_mul, derivative_binomPoly, derivative_expThetaPoly, ← hL_eq]
  ring

/-- Macdonald formula for the `k`-th complete symmetric polynomial of `chernRootGen g n α`. -/
theorem hSym_chernRootGen (g n : ℕ) (α : ℚ) (k : ℕ) :
    hSym (chernRootGen g n α) k =
      ∑ j ∈ Finset.range (k + 1),
        (descBinom (α - (g : ℚ) + 1 - (n : ℚ) - (j : ℚ)) (k - j) * ((j.factorial : ℚ)⁻¹)) •
          (eTheta g n ^ j * eSumPt g n ^ (k - j)) := by
  by_cases hkn : k ≤ n
  · set β : ℚ := α - (g : ℚ) + 1 - (n : ℚ)
    rw [hSym_eq, hSymPoly_chernRootGen]
    have hexpand : binomPoly g n β * expThetaPoly g n =
        ∑ j ∈ Finset.range (n + 1),
          Polynomial.C (((j.factorial : ℚ)⁻¹) • eTheta g n ^ j) * Polynomial.X ^ j *
            binomPoly g n (β - (j : ℚ)) := by
      unfold expThetaPoly
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [mul_pow, mul_pow, ← map_pow]
      have hC : Polynomial.C (((j.factorial : ℚ)⁻¹) • (1 : EvenCohom g n)) *
          Polynomial.C (eTheta g n ^ j) =
          Polynomial.C (((j.factorial : ℚ)⁻¹) • eTheta g n ^ j) := by
        rw [← map_mul, smul_mul_assoc, one_mul]
      calc
        binomPoly g n β *
            (Polynomial.C (((j.factorial : ℚ)⁻¹) • (1 : EvenCohom g n)) *
              (Polynomial.C (eTheta g n ^ j) * Polynomial.X ^ j *
                invOneSubPoly (-eSumPt g n) ^ j))
            = (Polynomial.C (((j.factorial : ℚ)⁻¹) • (1 : EvenCohom g n)) *
                Polynomial.C (eTheta g n ^ j)) * Polynomial.X ^ j *
                (binomPoly g n β * invOneSubPoly (-eSumPt g n) ^ j) := by ring
        _ = Polynomial.C (((j.factorial : ℚ)⁻¹) • eTheta g n ^ j) * Polynomial.X ^ j *
              binomPoly g n (β - (j : ℚ)) := by rw [hC, binomPoly_mul_invNeg_pow]
    rw [hexpand, poly_coeff_finset_sum]
    have hsplit : Finset.range (n + 1) =
        Finset.range (k + 1) ∪ Finset.Ico (k + 1) (n + 1) := by
      ext j; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
    have hdisj : Disjoint (Finset.range (k + 1)) (Finset.Ico (k + 1) (n + 1)) := by
      rw [Finset.disjoint_left]; intro j h1 h2
      simp only [Finset.mem_range] at h1; simp only [Finset.mem_Ico] at h2; omega
    rw [hsplit, Finset.sum_union hdisj]
    have htail : ∑ j ∈ Finset.Ico (k + 1) (n + 1),
        (Polynomial.C (((j.factorial : ℚ)⁻¹) • eTheta g n ^ j) * Polynomial.X ^ j *
          binomPoly g n (β - (j : ℚ))).coeff k = 0 := by
      refine Finset.sum_eq_zero fun j hj => ?_
      have hkj : k < j := (Finset.mem_Ico.mp hj).1
      rw [mul_assoc, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow_mul',
        ite_eq_right_iff.mpr fun h => (not_le_of_gt hkj h).elim, mul_zero]
    rw [htail, add_zero]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hkjn : k - j ≤ n := by omega
    rw [mul_assoc, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow_mul',
      ite_eq_left_iff.mpr fun h => (h hjk).elim, binomPoly_coeff,
      ite_eq_left_iff.mpr fun h => (h hkjn).elim, smul_mul_smul_comm,
      mul_comm ((j.factorial : ℚ)⁻¹)]
  · have hlt : n < k := not_le.mp hkn
    rw [eq_zero_of_hasMinDeg_gt (by omega) (hSym_hasMinDeg (hasMinDeg_chernRootGen g n α) k)]
    symm
    refine Finset.sum_eq_zero fun j hj => ?_
    have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hdeg : (eTheta g n ^ j * eSumPt g n ^ (k - j)).HasMinDeg (j * 2 + (k - j) * 2) :=
      (hasMinDeg_eTheta.pow j).mul (hasMinDeg_eSumPt.pow (k - j))
    rw [eq_zero_of_hasMinDeg_gt (by omega) hdeg, smul_zero]

/-- Macdonald formula specialized to the Brill–Noether Chern roots `chernRoot g n m`. -/
lemma hSym_chernRoot (g n m k : ℕ) :
    hSym (chernRoot g n m) k =
      ∑ j ∈ Finset.range (k + 1),
        (descBinom ((g : ℚ) - 1 - (m : ℚ) - (n : ℚ) - (j : ℚ)) (k - j) * ((j.factorial : ℚ)⁻¹)) •
          (eTheta g n ^ j * eSumPt g n ^ (k - j)) := by
  have hf : chernRoot g n m = chernRootGen g n (2 * (g : ℚ) - 2 - (m : ℚ)) :=
    funext (chernRoot_eq g n m)
  rw [hf, hSym_chernRootGen]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hc : 2 * (g : ℚ) - 2 - (m : ℚ) - (g : ℚ) + 1 - (n : ℚ) - (j : ℚ) =
      (g : ℚ) - 1 - (m : ℚ) - (n : ℚ) - (j : ℚ) := by ring
  rw [hc]

end EvenCohom

end AlgebraicGeometry.BrillNoetherFormula

end
