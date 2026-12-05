module

public import PaperLib.RepresentationTheory.NicholsAlgebraClassification.RankTwoPatterns
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith

/-!
# Rank-2 Cube-Root Classification Table and Infinite-Root Criteria

This file completes the (under standard Lean axioms) rank-2 uniform cube-root classification:
- `not_forall_y_pos`: if the alternating reflection root sequence `(x_n, y_n)` has `y_n > 0` for
  all `n ≥ 1`, then the Nichols algebra is infinite-dimensional.
- `not_finite_of_cartan_prod_ge_four`: every rank-2 Cartan-Cartan chamber with `m * n ≥ 4` has
  infinite-dimensional Nichols algebra (reused in the rank-3 triangle eliminations).
- `rankTwo_uniform_cubeRoot_classification`: every finite-dimensional rank-2 diagonal Nichols
  algebra with uniform primitive cube-root diagonal `(ζ, ζ, r₀)` (`r₀ ≠ 1`) satisfies
  `r₀ = ζ ^ 2 ∨ r₀ ^ 2 = -ζ`.
-/

@[expose] public section

namespace NicholsAlgebra

section AlternatingRoots

variable {K : Type*} [Field K]

/-- The other index in `Fin 2`. -/
def otherFin2 (i : Fin 2) : Fin 2 :=
  if i = 0 then 1 else 0

@[simp] theorem otherFin2_zero : otherFin2 0 = 1 := rfl

@[simp] theorem otherFin2_one : otherFin2 1 = 0 := rfl

@[simp] theorem otherFin2_otherFin2 (i : Fin 2) : otherFin2 (otherFin2 i) = i := by
  fin_cases i <;> rfl

theorem otherFin2_ne (i : Fin 2) : i ≠ otherFin2 i := by
  fin_cases i <;> decide

/-- Alternating index `0, 1, 0, 1, ...` in `Fin 2`. -/
def altIdx (n : ℕ) : Fin 2 :=
  if n % 2 = 0 then 0 else 1

@[simp] theorem altIdx_zero : altIdx 0 = 0 := rfl

@[simp] theorem altIdx_one : altIdx 1 = 1 := rfl

theorem altIdx_succ (n : ℕ) : altIdx (n + 1) = otherFin2 (altIdx n) := by
  unfold altIdx otherFin2
  by_cases h : n % 2 = 0
  · have h1 : (n + 1) % 2 ≠ 0 := by omega
    simp [h, h1]
  · have h1 : (n + 1) % 2 = 0 := by omega
    simp [h, h1]

theorem altIdx_add_two (n : ℕ) : altIdx (n + 2) = altIdx n := by
  rw [altIdx_succ, altIdx_succ, otherFin2_otherFin2]

/-- Alternating reflection word `[0, 1, 0, ...]` of length `n`. -/
def altWord : ℕ → List (Fin 2)
  | 0 => []
  | n + 1 => altWord n ++ [altIdx n]

@[simp] theorem altWord_zero : altWord 0 = [] := rfl

@[simp] theorem altWord_succ (n : ℕ) : altWord (n + 1) = altWord n ++ [altIdx n] := rfl

/-- The `n`-th chamber along the alternating reflection walk from `q`. -/
noncomputable def altQ (q : Matrix (Fin 2) (Fin 2) Kˣ) (n : ℕ) : Matrix (Fin 2) (Fin 2) Kˣ :=
  reflMatrixWord q (altWord n)

@[simp] theorem altQ_zero (q : Matrix (Fin 2) (Fin 2) Kˣ) : altQ q 0 = q := rfl

theorem altQ_succ (q : Matrix (Fin 2) (Fin 2) Kˣ) (n : ℕ) :
    altQ q (n + 1) = reflMatrix (altQ q n) (altIdx n) := by
  simp only [altQ, altWord_succ, reflMatrixWord_append, reflMatrixWord_cons, reflMatrixWord_nil]

/-- The `n`-th off-diagonal Cartan parameter along the alternating walk from `q`. -/
noncomputable def altM (q : Matrix (Fin 2) (Fin 2) Kˣ) (n : ℕ) : ℕ :=
  rootStringLen (valMatrix (altQ q n)) (altIdx n) (otherFin2 (altIdx n))

/-- The `n`-th real root pulled back to the initial chamber `q`. -/
noncomputable def altVec (q : Matrix (Fin 2) (Fin 2) Kˣ) (n : ℕ) : Fin 2 →₀ ℤ :=
  reflectVecWord q (altWord n) (Finsupp.single (altIdx n) 1)

theorem altVec_zero (q : Matrix (Fin 2) (Fin 2) Kˣ) :
    altVec q 0 = Finsupp.single 0 1 := rfl

theorem altVec_one (q : Matrix (Fin 2) (Fin 2) Kˣ) :
    altVec q 1 = Finsupp.single 1 1 + (altM q 0 : ℤ) • Finsupp.single 0 1 := by
  simp only [altVec, altWord_succ, altWord_zero, List.nil_append, altIdx_zero, altIdx_one,
    reflectVecWord_cons, reflectVecWord_nil, reflectVec_single_of_ne]
  have hc : braidedCartanMatrix (valMatrix q) 0 1 = -(altM q 0 : ℤ) := by
    change braidedCartanInt (valMatrix q) 0 1 = _
    rw [braidedCartanInt_of_ne _ (by decide : (0 : Fin 2) ≠ 1)]
    rfl
  rw [hc, neg_smul, sub_neg_eq_add]

theorem altVec_rec (q : Matrix (Fin 2) (Fin 2) Kˣ) (n : ℕ) :
    altVec q (n + 2) = (altM q (n + 1) : ℤ) • altVec q (n + 1) - altVec q n := by
  set i := altIdx n
  set j := otherFin2 i
  have hj : altIdx (n + 1) = j := altIdx_succ n
  have hi2 : altIdx (n + 2) = i := altIdx_add_two n
  have hji : j ≠ i := (otherFin2_ne i).symm
  have hstep1 : reflectVec j (braidedCartanMatrix (valMatrix (altQ q (n + 1))) j)
      (Finsupp.single i 1) =
      Finsupp.single i 1 + (altM q (n + 1) : ℤ) • Finsupp.single j 1 := by
    rw [reflectVec_single_of_ne]
    have hc : braidedCartanMatrix (valMatrix (altQ q (n + 1))) j i = -(altM q (n + 1) : ℤ) := by
      change braidedCartanInt (valMatrix (altQ q (n + 1))) j i = _
      rw [braidedCartanInt_of_ne _ hji]
      simp only [altM, hj, show otherFin2 j = i from otherFin2_otherFin2 i]
    rw [hc, neg_smul, sub_neg_eq_add]
  have hstep0 : reflectVec i (braidedCartanMatrix (valMatrix (altQ q n)) i)
      (Finsupp.single i 1) = -Finsupp.single i 1 := by
    refine reflectVec_single_self i ?_
    change braidedCartanInt (valMatrix (altQ q n)) i i = 2
    exact braidedCartanInt_self _ i
  have hback : reflectVecWord q (altWord (n + 1)) (Finsupp.single i 1) = -altVec q n := by
    rw [altWord_succ, reflectVecWord_append]
    change reflectVecWord q (altWord n)
      (reflectVec i (braidedCartanMatrix (valMatrix (altQ q n)) i) (Finsupp.single i 1)) = _
    rw [hstep0, ← neg_one_smul ℤ, reflectVecWord_smul, neg_one_smul]
    rfl
  calc altVec q (n + 2)
      = reflectVecWord q (altWord (n + 1) ++ [j]) (Finsupp.single i 1) := by
          simp only [altVec, altWord_succ, hj, hi2]
    _ = reflectVecWord q (altWord (n + 1))
          (Finsupp.single i 1 + (altM q (n + 1) : ℤ) • Finsupp.single j 1) := by
          rw [reflectVecWord_append]
          change reflectVecWord q (altWord (n + 1))
            (reflectVec j (braidedCartanMatrix (valMatrix (altQ q (n + 1))) j)
              (Finsupp.single i 1)) = _
          rw [hstep1]
    _ = -altVec q n + (altM q (n + 1) : ℤ) • altVec q (n + 1) := by
          rw [reflectVecWord_add, reflectVecWord_smul, hback]
          simp only [altVec, hj]
    _ = (altM q (n + 1) : ℤ) • altVec q (n + 1) - altVec q n := by abel

theorem altVec_det (q : Matrix (Fin 2) (Fin 2) Kˣ) (n : ℕ) :
    altVec q n 0 * altVec q (n + 1) 1 - altVec q (n + 1) 0 * altVec q n 1 = 1 := by
  induction n with
  | zero =>
    simp [altVec_zero, altVec_one]
  | succ n ih =>
    have hrec := altVec_rec q n
    have hx : altVec q (n + 2) 0 = (altM q (n + 1) : ℤ) * altVec q (n + 1) 0 - altVec q n 0 := by
      have h := congrArg (fun f : Fin 2 →₀ ℤ ↦ f 0) hrec
      simpa using h
    have hy : altVec q (n + 2) 1 = (altM q (n + 1) : ℤ) * altVec q (n + 1) 1 - altVec q n 1 := by
      have h := congrArg (fun f : Fin 2 →₀ ℤ ↦ f 1) hrec
      simpa using h
    rw [hx, hy]
    linear_combination ih

/-- If `altVec q n 1 > 0` for every `n ≥ 1`, then `NicholsAlgebra (valMatrix q)` is
infinite-dimensional, since the Farey slopes `x_n / y_n` are strictly decreasing. -/
theorem not_forall_y_pos (q : Matrix (Fin 2) (Fin 2) Kˣ)
    (hy : ∀ n ≥ 1, 0 < altVec q n 1) :
    ¬ Module.Finite K (NicholsAlgebra (valMatrix q)) := by
  intro hfin
  have hlt : ∀ k i, 1 ≤ i →
      altVec q (i + k + 1) 0 * altVec q i 1 < altVec q i 0 * altVec q (i + k + 1) 1 := by
    intro k
    induction k with
    | zero =>
      intro i _
      have hdet := altVec_det q i
      linarith
    | succ k ih =>
      intro i hi
      have h1 := ih i hi
      have h2 := altVec_det q (i + k + 1)
      have hy_i : 0 < altVec q i 1 := hy i hi
      have hy_mid : 0 < altVec q (i + k + 1) 1 := hy (i + k + 1) (by omega)
      have hy_top : 0 < altVec q (i + k + 2) 1 := hy (i + k + 2) (by omega)
      have hprod : altVec q (i + k + 2) 0 * altVec q i 1 * altVec q (i + k + 1) 1 <
          altVec q i 0 * altVec q (i + k + 2) 1 * altVec q (i + k + 1) 1 := by
        nlinarith
      have heq : i + (k + 1) + 1 = i + k + 2 := by omega
      rw [heq]
      nlinarith
  have hinj : Function.Injective (fun n : ℕ ↦ altVec q (n + 1)) := by
    intro a b hab
    dsimp only at hab
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt_ab | hlt_ba
    · obtain ⟨k, rfl⟩ : ∃ k, b = a + k + 1 := ⟨b - a - 1, by omega⟩
      have hstrict := hlt k (a + 1) (by omega)
      have hsame : a + 1 + k + 1 = a + k + 1 + 1 := by omega
      rw [hsame, ← hab] at hstrict
      linarith
    · obtain ⟨k, rfl⟩ : ∃ k, a = b + k + 1 := ⟨a - b - 1, by omega⟩
      have hstrict := hlt k (b + 1) (by omega)
      have hsame : b + 1 + k + 1 = b + k + 1 + 1 := by omega
      rw [hsame, hab] at hstrict
      linarith
  have hsub : Set.range (fun n : ℕ ↦ altVec q (n + 1)) ⊆ nicholsDiffSet (valMatrix q) := by
    rintro _ ⟨n, rfl⟩
    exact reflectVecWord_single_mem_nicholsDiffSet q (altWord (n + 1)) (altIdx (n + 1)) hfin
  exact (Set.infinite_range_of_injective hinj).mono hsub (nicholsDiffSet_finite (valMatrix q) hfin)

/-- Every rank-2 Cartan-Cartan chamber with `m * n ≥ 4` (`1 ≤ m, n`) has infinite-dimensional
Nichols algebra. -/
theorem not_finite_of_cartan_prod_ge_four [CharZero K] {q : Matrix (Fin 2) (Fin 2) Kˣ}
    {a b r : K} {m n : ℕ}
    (hp : rankTwoTriple q = (a, b, r))
    (hm1 : 1 ≤ m) (hn1 : 1 ≤ n) (hmn : 4 ≤ m * n)
    (hcart0 : a ^ m * r = 1) (hpow0 : ∀ j, 1 ≤ j → j ≤ m → a ^ j ≠ 1)
    (hcart1 : b ^ n * r = 1) (hpow1 : ∀ j, 1 ≤ j → j ≤ n → b ^ j ≠ 1) :
    ¬ Module.Finite K (NicholsAlgebra (valMatrix q)) := by
  intro hfin
  have hfin_k : ∀ k, Module.Finite K (NicholsAlgebra (valMatrix (altQ q k))) :=
    fun k ↦ finite_nicholsAlgebra_reflMatrixWord q (altWord k) hfin
  have hpt_k : ∀ k, rankTwoTriple (altQ q k) = (a, b, r) := by
    intro k
    induction k with
    | zero => exact hp
    | succ k ih =>
      rw [altQ_succ]
      unfold altIdx
      split_ifs
      · exact step0_cartan ih (hfin_k k) hcart0 hpow0
      · exact step1_cartan ih (hfin_k k) hcart1 hpow1
  have hm_even : ∀ k, altM q (2 * k) = m := by
    intro k
    have hidx : altIdx (2 * k) = 0 := by simp [altIdx]
    simp only [altM, hidx, otherFin2_zero]
    have hq := hpt_k (2 * k)
    rcases Prod.mk.inj hq with ⟨ha, hrest⟩
    rcases Prod.mk.inj hrest with ⟨_, hr⟩
    refine rootStringLen_eq_of_lt_ne (by decide) (diag_ne_one_of_finite _ 0 (hfin_k (2 * k)))
      (fun j hj ↦ ?_) (Or.inr (by rw [ha, hr]; exact hcart0))
    rw [ha, hr]
    refine ⟨hpow0 (j + 1) (by omega) (by omega), fun hjr ↦ ?_⟩
    have hsplit : a ^ (m - j) * (a ^ j * r) = a ^ m * r := by
      rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel (by omega)]
    rw [hjr, mul_one, hcart0] at hsplit
    exact hpow0 (m - j) (by omega) (by omega) hsplit
  have hm_odd : ∀ k, altM q (2 * k + 1) = n := by
    intro k
    have hidx : altIdx (2 * k + 1) = 1 := by simp [altIdx]
    simp only [altM, hidx, otherFin2_one]
    have hq := hpt_k (2 * k + 1)
    rcases Prod.mk.inj hq with ⟨_, hrest⟩
    rcases Prod.mk.inj hrest with ⟨hb, hr⟩
    refine rootStringLen_eq_of_lt_ne (by decide) (diag_ne_one_of_finite _ 1 (hfin_k (2 * k + 1)))
      (fun j hj ↦ ?_)
      (Or.inr (by rw [hb, mul_comm (altQ q (2 * k + 1) 1 0 : K), hr]; exact hcart1))
    rw [hb, mul_comm (altQ q (2 * k + 1) 1 0 : K), hr]
    refine ⟨hpow1 (j + 1) (by omega) (by omega), fun hjr ↦ ?_⟩
    have hsplit : b ^ (n - j) * (b ^ j * r) = b ^ n * r := by
      rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel (by omega)]
    rw [hjr, mul_one, hcart1] at hsplit
    exact hpow1 (n - j) (by omega) (by omega) hsplit
  have hrec_y : ∀ t, altVec q (t + 2) 1 =
      (altM q (t + 1) : ℤ) * altVec q (t + 1) 1 - altVec q t 1 := fun t ↦ by
    have h := congrArg (fun f : Fin 2 →₀ ℤ ↦ f 1) (altVec_rec q t)
    simpa using h
  have hmnZ : (4 : ℤ) ≤ (m : ℤ) * (n : ℤ) := by exact_mod_cast hmn
  have hm1Z : (1 : ℤ) ≤ (m : ℤ) := by exact_mod_cast hm1
  have hn1Z : (1 : ℤ) ≤ (n : ℤ) := by exact_mod_cast hn1
  have hinv : ∀ k, 0 ≤ altVec q (2 * k) 1 ∧ 0 < altVec q (2 * k + 1) 1 ∧
      2 * altVec q (2 * k) 1 < (n : ℤ) * altVec q (2 * k + 1) 1 := by
    intro k
    induction k with
    | zero =>
      simp only [Nat.mul_zero, zero_add]
      have hy0 : altVec q 0 1 = 0 := by simp [altVec_zero]
      have hy1 : altVec q 1 1 = 1 := by simp [altVec_one]
      rw [hy0, hy1]
      exact ⟨le_rfl, by omega, by nlinarith⟩
    | succ k ih =>
      rcases ih with ⟨hu_nn, hv_pos, huv⟩
      have hw : altVec q (2 * k + 2) 1 =
          (n : ℤ) * altVec q (2 * k + 1) 1 - altVec q (2 * k) 1 := by
        have h := hrec_y (2 * k)
        rw [hm_odd k] at h
        exact h
      have hz : altVec q (2 * k + 3) 1 =
          (m : ℤ) * altVec q (2 * k + 2) 1 - altVec q (2 * k + 1) 1 := by
        have h := hrec_y (2 * k + 1)
        have h2 : 2 * k + 1 + 1 = 2 * (k + 1) := by omega
        rw [h2, hm_even (k + 1)] at h
        exact h
      have hw_pos : 0 < altVec q (2 * k + 2) 1 := by linarith
      have hvw : 2 * altVec q (2 * k + 1) 1 < (m : ℤ) * altVec q (2 * k + 2) 1 := by
        have h1 : (n : ℤ) * altVec q (2 * k + 1) 1 < 2 * altVec q (2 * k + 2) 1 := by linarith
        nlinarith
      have hz_pos : 0 < altVec q (2 * k + 3) 1 := by linarith
      have hwz : 2 * altVec q (2 * k + 2) 1 < (n : ℤ) * altVec q (2 * k + 3) 1 := by
        have h1 : (m : ℤ) * altVec q (2 * k + 2) 1 < 2 * altVec q (2 * k + 3) 1 := by linarith
        nlinarith
      have he1 : 2 * (k + 1) = 2 * k + 2 := by omega
      rw [he1]
      exact ⟨le_of_lt hw_pos, hz_pos, hwz⟩
  refine not_forall_y_pos q (fun t ht ↦ ?_) hfin
  rcases Nat.even_or_odd t with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · have hk : 1 ≤ k := by omega
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    have h := hinv k'
    have hrec := hrec_y (2 * k')
    rw [hm_odd k'] at hrec
    have heq : k' + 1 + (k' + 1) = 2 * k' + 2 := by omega
    rw [heq, hrec]
    linarith
  · exact (hinv k).2.1

end AlternatingRoots

section BlowdownRecurrence

/-- Rational upper bound `(p, q)` representing `y_{n-1} / y_n < p / q` for the recurrence
`y_{n+1} = x_n y_n - y_{n-1}` when small patterns are avoided. -/
def blowdownBound (x1 x2 x3 : ℕ) : ℕ × ℕ :=
  match x3 with
  | 1 =>
    if x2 = 2 then (3, 1)
    else if x2 = 3 then (if x1 = 1 then (3, 1) else (2, 1))
    else if x2 = 4 then (2, 1)
    else (3, 2)
  | 2 =>
    if x2 = 1 then (2, 1)
    else if x2 ≤ 3 then (1, 1)
    else (2, 3)
  | 3 =>
    if x2 = 1 then (if 5 ≤ x1 then (2, 3) else (1, 1))
    else (1, 2)
  | 4 =>
    if x2 ≤ 2 then (1, 2)
    else (1, 3)
  | _ => (1, 3)

/-- Local pattern-avoidance predicate on a 4-tuple `(x1, x2, x3, x4)` of positive integers. -/
abbrev ValidWindow (x1 x2 x3 x4 : ℕ) : Prop :=
  1 ≤ x1 ∧ 1 ≤ x2 ∧ 1 ≤ x3 ∧ 1 ≤ x4 ∧
  ¬ (x1 = 1 ∧ x2 = 1) ∧ ¬ (x2 = 1 ∧ x3 = 1) ∧ ¬ (x3 = 1 ∧ x4 = 1) ∧
  (x1 = 1 → x2 = 2 → 4 ≤ x3) ∧
  (x2 = 1 → x3 = 2 → 6 ≤ x1 ∧ 4 ≤ x4) ∧
  (x3 = 1 → x4 = 2 → 6 ≤ x2) ∧
  (x1 = 2 → x2 = 1 → 6 ≤ x3) ∧
  (x2 = 2 → x3 = 1 → 4 ≤ x1 ∧ 6 ≤ x4) ∧
  (x3 = 2 → x4 = 1 → 4 ≤ x2) ∧
  (x1 = 1 → x2 = 3 → x3 = 1 → 6 ≤ x4) ∧
  (x2 = 1 → x3 = 3 → x4 = 1 → 6 ≤ x1)

/-- Boolean counterpart of `ValidWindow` for kernel reduction on `[1..6]^4`. -/
def validWindowBool (x1 x2 x3 x4 : ℕ) : Bool :=
  decide (1 ≤ x1) && decide (1 ≤ x2) && decide (1 ≤ x3) && decide (1 ≤ x4) &&
  !(decide (x1 = 1) && decide (x2 = 1)) &&
  !(decide (x2 = 1) && decide (x3 = 1)) &&
  !(decide (x3 = 1) && decide (x4 = 1)) &&
  (!(decide (x1 = 1) && decide (x2 = 2)) || decide (4 ≤ x3)) &&
  (!(decide (x2 = 1) && decide (x3 = 2)) || (decide (6 ≤ x1) && decide (4 ≤ x4))) &&
  (!(decide (x3 = 1) && decide (x4 = 2)) || decide (6 ≤ x2)) &&
  (!(decide (x1 = 2) && decide (x2 = 1)) || decide (6 ≤ x3)) &&
  (!(decide (x2 = 2) && decide (x3 = 1)) || (decide (4 ≤ x1) && decide (6 ≤ x4))) &&
  (!(decide (x3 = 2) && decide (x4 = 1)) || decide (4 ≤ x2)) &&
  (!(decide (x1 = 1) && decide (x2 = 3) && decide (x3 = 1)) || decide (6 ≤ x4)) &&
  (!(decide (x2 = 1) && decide (x3 = 3) && decide (x4 = 1)) || decide (6 ≤ x1))

/-- Boolean step check for `blowdownBound` on `(x1, x2, x3, x4)`. -/
def blowdownStepBool (x1 x2 x3 x4 : ℕ) : Bool :=
  !validWindowBool x1 x2 x3 x4 ||
    let pq := blowdownBound x1 x2 x3
    let pq' := blowdownBound x2 x3 x4
    decide (1 ≤ pq.1) && decide (1 ≤ pq.2) && decide (1 ≤ pq'.1) && decide (1 ≤ pq'.2) &&
    decide (pq.1 < pq.2 * x4) &&
    decide (pq.1 * pq'.1 + pq.2 * pq'.2 ≤ pq'.1 * pq.2 * x4)

private theorem blowdownStepBool_range6 :
    (List.range 6).all (fun a ↦ (List.range 6).all (fun b ↦
      (List.range 6).all (fun c ↦ (List.range 6).all (fun d ↦
        blowdownStepBool (a + 1) (b + 1) (c + 1) (d + 1))))) = true := by
  rfl

private theorem blowdownBound_step_fin6 (a b c d : ℕ)
    (ha : a < 6) (hb : b < 6) (hc : c < 6) (hd : d < 6)
    (hv : ValidWindow (a + 1) (b + 1) (c + 1) (d + 1)) :
    let pq := blowdownBound (a + 1) (b + 1) (c + 1)
    let pq' := blowdownBound (b + 1) (c + 1) (d + 1)
    1 ≤ pq.1 ∧ 1 ≤ pq.2 ∧ 1 ≤ pq'.1 ∧ 1 ≤ pq'.2 ∧
    pq.1 < pq.2 * (d + 1) ∧
    pq.1 * pq'.1 + pq.2 * pq'.2 ≤ pq'.1 * pq.2 * (d + 1) := by
  have hall := blowdownStepBool_range6
  have ha' : a ∈ List.range 6 := List.mem_range.mpr ha
  have hb' : b ∈ List.range 6 := List.mem_range.mpr hb
  have hc' : c ∈ List.range 6 := List.mem_range.mpr hc
  have hd' : d ∈ List.range 6 := List.mem_range.mpr hd
  have hstep := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp
    (List.all_eq_true.mp hall a ha') b hb') c hc') d hd'
  have hvb : validWindowBool (a + 1) (b + 1) (c + 1) (d + 1) = true := by
    rcases hv with ⟨h1, h2, h3, h4, h11a, h11b, h11c, h12a, h12b, h12c, h21a, h21b, h21c, h3a, h3b⟩
    simp only [validWindowBool, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
      Bool.and_eq_false_iff, decide_eq_true_eq, decide_eq_false_iff_not]
    refine ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩
    · by_cases u : a + 1 = 1 <;> [exact Or.inr fun v ↦ h11a ⟨u, v⟩; exact Or.inl u]
    · by_cases u : b + 1 = 1 <;> [exact Or.inr fun v ↦ h11b ⟨u, v⟩; exact Or.inl u]
    · by_cases u : c + 1 = 1 <;> [exact Or.inr fun v ↦ h11c ⟨u, v⟩; exact Or.inl u]
    · by_cases u : a + 1 = 1
      · by_cases v : b + 1 = 2
        · exact Or.inr (h12a u v)
        · exact Or.inl (Or.inr v)
      · exact Or.inl (Or.inl u)
    · by_cases u : b + 1 = 1
      · by_cases v : c + 1 = 2
        · exact Or.inr (h12b u v)
        · exact Or.inl (Or.inr v)
      · exact Or.inl (Or.inl u)
    · by_cases u : c + 1 = 1
      · by_cases v : d + 1 = 2
        · exact Or.inr (h12c u v)
        · exact Or.inl (Or.inr v)
      · exact Or.inl (Or.inl u)
    · by_cases u : a + 1 = 2
      · by_cases v : b + 1 = 1
        · exact Or.inr (h21a u v)
        · exact Or.inl (Or.inr v)
      · exact Or.inl (Or.inl u)
    · by_cases u : b + 1 = 2
      · by_cases v : c + 1 = 1
        · exact Or.inr (h21b u v)
        · exact Or.inl (Or.inr v)
      · exact Or.inl (Or.inl u)
    · by_cases u : c + 1 = 2
      · by_cases v : d + 1 = 1
        · exact Or.inr (h21c u v)
        · exact Or.inl (Or.inr v)
      · exact Or.inl (Or.inl u)
    · by_cases u : a + 1 = 1
      · by_cases v : b + 1 = 3
        · by_cases w : c + 1 = 1
          · exact Or.inr (h3a u v w)
          · exact Or.inl (Or.inr w)
        · exact Or.inl (Or.inl (Or.inr v))
      · exact Or.inl (Or.inl (Or.inl u))
    · by_cases u : b + 1 = 1
      · by_cases v : c + 1 = 3
        · by_cases w : d + 1 = 1
          · exact Or.inr (h3b u v w)
          · exact Or.inl (Or.inr w)
        · exact Or.inl (Or.inl (Or.inr v))
      · exact Or.inl (Or.inl (Or.inl u))
  simp only [blowdownStepBool, hvb, Bool.not_true, Bool.false_or, Bool.and_eq_true,
    decide_eq_true_eq] at hstep
  exact ⟨hstep.1.1.1.1.1, hstep.1.1.1.1.2, hstep.1.1.1.2, hstep.1.1.2, hstep.1.2, hstep.2⟩

private theorem blowdownBound_min6 (x1 x2 x3 : ℕ) :
    blowdownBound (min x1 6) (min x2 6) (min x3 6) = blowdownBound x1 x2 x3 := by
  have h1 : (min x1 6 = 1 ↔ x1 = 1) ∧ (5 ≤ min x1 6 ↔ 5 ≤ x1) := by omega
  have h2 : (min x2 6 = 1 ↔ x2 = 1) ∧ (min x2 6 = 2 ↔ x2 = 2) ∧ (min x2 6 = 3 ↔ x2 = 3) ∧
      (min x2 6 = 4 ↔ x2 = 4) ∧ (min x2 6 ≤ 2 ↔ x2 ≤ 2) ∧ (min x2 6 ≤ 3 ↔ x2 ≤ 3) := by omega
  rcases eq_or_ne x3 0 with rfl | h0
  · simp [blowdownBound]
  rcases eq_or_ne x3 1 with rfl | h1'
  · simp [blowdownBound, h1, h2]
  rcases eq_or_ne x3 2 with rfl | h2'
  · simp [blowdownBound, h2]
  rcases eq_or_ne x3 3 with rfl | h3'
  · simp [blowdownBound, h1, h2]
  rcases eq_or_ne x3 4 with rfl | h4'
  · simp [blowdownBound, h2]
  have h5 : 5 ≤ x3 := by omega
  have h5' : 5 ≤ min x3 6 := by omega
  obtain ⟨k, hk⟩ : ∃ k, x3 = k + 5 := ⟨x3 - 5, by omega⟩
  obtain ⟨k', hk'⟩ : ∃ k', min x3 6 = k' + 5 := ⟨min x3 6 - 5, by omega⟩
  rw [hk', hk]
  rfl

private theorem blowdownBound_step {x1 x2 x3 x4 : ℕ} (hv : ValidWindow x1 x2 x3 x4) :
    let pq := blowdownBound x1 x2 x3
    let pq' := blowdownBound x2 x3 x4
    1 ≤ pq.1 ∧ 1 ≤ pq.2 ∧ 1 ≤ pq'.1 ∧ 1 ≤ pq'.2 ∧
    pq.1 < pq.2 * x4 ∧
    pq.1 * pq'.1 + pq.2 * pq'.2 ≤ pq'.1 * pq.2 * x4 := by
  have heq : ∀ n k, k < 6 → min n 6 = k → n = k := fun n k hk h ↦ by omega
  have hge : ∀ n k, k ≤ 6 → k ≤ n → k ≤ min n 6 := fun n k hk hn ↦ le_min hn hk
  let a := min x1 6 - 1
  let b := min x2 6 - 1
  let c := min x3 6 - 1
  let d := min x4 6 - 1
  have ha : a + 1 = min x1 6 := Nat.sub_add_cancel (hge x1 1 (by decide) hv.1)
  have hb : b + 1 = min x2 6 := Nat.sub_add_cancel (hge x2 1 (by decide) hv.2.1)
  have hc : c + 1 = min x3 6 := Nat.sub_add_cancel (hge x3 1 (by decide) hv.2.2.1)
  have hd : d + 1 = min x4 6 := Nat.sub_add_cancel (hge x4 1 (by decide) hv.2.2.2.1)
  have hv' : ValidWindow (a + 1) (b + 1) (c + 1) (d + 1) := by
    rw [ha, hb, hc, hd]
    rcases hv with ⟨h1, h2, h3, h4, h11a, h11b, h11c, h12a, h12b, h12c, h21a, h21b, h21c, h3a, h3b⟩
    refine ⟨hge _ 1 (by decide) h1, hge _ 1 (by decide) h2, hge _ 1 (by decide) h3,
      hge _ 1 (by decide) h4,
      fun ⟨u, v⟩ ↦ h11a ⟨heq _ 1 (by decide) u, heq _ 1 (by decide) v⟩,
      fun ⟨u, v⟩ ↦ h11b ⟨heq _ 1 (by decide) u, heq _ 1 (by decide) v⟩,
      fun ⟨u, v⟩ ↦ h11c ⟨heq _ 1 (by decide) u, heq _ 1 (by decide) v⟩,
      fun u v ↦ hge _ 4 (by decide) (h12a (heq _ 1 (by decide) u) (heq _ 2 (by decide) v)),
      fun u v ↦ let h := h12b (heq _ 1 (by decide) u) (heq _ 2 (by decide) v)
        ⟨hge _ 6 le_rfl h.1, hge _ 4 (by decide) h.2⟩,
      fun u v ↦ hge _ 6 le_rfl (h12c (heq _ 1 (by decide) u) (heq _ 2 (by decide) v)),
      fun u v ↦ hge _ 6 le_rfl (h21a (heq _ 2 (by decide) u) (heq _ 1 (by decide) v)),
      fun u v ↦ let h := h21b (heq _ 2 (by decide) u) (heq _ 1 (by decide) v)
        ⟨hge _ 4 (by decide) h.1, hge _ 6 le_rfl h.2⟩,
      fun u v ↦ hge _ 4 (by decide) (h21c (heq _ 2 (by decide) u) (heq _ 1 (by decide) v)),
      fun u v w ↦ hge _ 6 le_rfl
        (h3a (heq _ 1 (by decide) u) (heq _ 3 (by decide) v) (heq _ 1 (by decide) w)),
      fun u v w ↦ hge _ 6 le_rfl
        (h3b (heq _ 1 (by decide) u) (heq _ 3 (by decide) v) (heq _ 1 (by decide) w))⟩
  have hlt6 : ∀ n, min n 6 - 1 < 6 := fun n ↦ by
    have : min n 6 ≤ 6 := min_le_right n 6; omega
  have hstep := blowdownBound_step_fin6 a b c d (hlt6 x1) (hlt6 x2) (hlt6 x3) (hlt6 x4) hv'
  dsimp only at hstep ⊢
  rw [ha, hb, hc, hd, blowdownBound_min6, blowdownBound_min6] at hstep
  have hd_le : min x4 6 ≤ x4 := min_le_left _ _
  refine ⟨hstep.1, hstep.2.1, hstep.2.2.1, hstep.2.2.2.1, ?_, ?_⟩
  · exact lt_of_lt_of_le hstep.2.2.2.2.1 (Nat.mul_le_mul_left _ hd_le)
  · exact le_trans hstep.2.2.2.2.2 (Nat.mul_le_mul_left _ hd_le)

/-- If a positive sequence `m` starts with `m 0 = 2, m 1 = 2` and avoids all four small patterns
for `n ≥ 1`, then the recurrence `y 0 = 0, y 1 = 1, y (n + 2) = m (n + 1) * y (n + 1) - y n` stays
strictly positive for all `n ≥ 1`. -/
theorem y_pos_of_avoid_patterns (m : ℕ → ℕ) (y : ℕ → ℤ)
    (hpos : ∀ n, 1 ≤ m n) (hm0 : m 0 = 2) (hm1 : m 1 = 2)
    (hy0 : y 0 = 0) (hy1 : y 1 = 1)
    (hrec : ∀ n, y (n + 2) = (m (n + 1) : ℤ) * y (n + 1) - y n)
    (h11 : ∀ n ≥ 1, ¬ (m n = 1 ∧ m (n + 1) = 1))
    (h12 : ∀ n ≥ 1, m n = 1 → m (n + 1) = 2 → 6 ≤ m (n - 1) ∧ 4 ≤ m (n + 2))
    (h21 : ∀ n ≥ 1, m n = 2 → m (n + 1) = 1 → 4 ≤ m (n - 1) ∧ 6 ≤ m (n + 2))
    (h131 : ∀ n ≥ 1, m n = 1 → m (n + 1) = 3 → m (n + 2) = 1 → 6 ≤ m (n - 1) ∧ 6 ≤ m (n + 3)) :
    ∀ n ≥ 1, 0 < y n := by
  have hm2 : 2 ≤ m 2 := by
    by_contra hlt
    have hm2_1 : m 2 = 1 := by have := hpos 2; omega
    have h4 := (h21 1 le_rfl hm1 hm2_1).1
    simp only [Nat.sub_self, hm0] at h4
    omega
  let pad : ℕ → ℕ := fun k ↦ if k = 0 then 2 else m (k - 1)
  have hvalid : ∀ n ≥ 2, ValidWindow (pad (n - 2)) (pad (n - 1)) (pad n) (pad (n + 1)) := by
    intro n hn
    rcases eq_or_lt_of_le hn with rfl | hn3
    · -- n = 2: (2, 2, 2, m 2)
      have hp0 : pad (2 - 2) = 2 := rfl
      have hp1 : pad (2 - 1) = 2 := by simp [pad, hm0]
      have hp2 : pad 2 = 2 := by simp [pad, hm1]
      have hp3 : pad (2 + 1) = m 2 := by simp [pad]
      rw [hp0, hp1, hp2, hp3]
      refine ⟨by omega, by omega, by omega, hpos 2, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      all_goals omega
    rcases eq_or_lt_of_le (Nat.succ_le_of_lt hn3) with rfl | hn4
    · -- n = 3: (2, 2, m 2, m 3)
      have hp0 : pad (3 - 2) = 2 := by simp [pad, hm0]
      have hp1 : pad (3 - 1) = 2 := by simp [pad, hm1]
      have hp2 : pad 3 = m 2 := by simp [pad]
      have hp3 : pad (3 + 1) = m 3 := by simp [pad]
      rw [hp0, hp1, hp2, hp3]
      refine ⟨by omega, by omega, hpos 2, hpos 3, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · omega
      · omega
      · omega
      · omega
      · omega
      · omega
      · omega
      · omega
      · intro h2 h3
        have h4 := (h21 2 (by omega) h2 h3).1
        rw [show 2 - 1 = 1 by rfl, hm1] at h4
        omega
      · omega
      · omega
    rcases eq_or_lt_of_le (Nat.succ_le_of_lt hn4) with rfl | hn5
    · -- n = 4: (2, m 2, m 3, m 4)
      have hp0 : pad (4 - 2) = 2 := by simp [pad, hm1]
      have hp1 : pad (4 - 1) = m 2 := by simp [pad]
      have hp2 : pad 4 = m 3 := by simp [pad]
      have hp3 : pad (4 + 1) = m 4 := by simp [pad]
      rw [hp0, hp1, hp2, hp3]
      refine ⟨by omega, hpos 2, hpos 3, hpos 4, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · omega
      · exact h11 2 (by omega)
      · exact h11 3 (by omega)
      · omega
      · omega
      · intro u v; exact (h12 3 (by omega) u v).1
      · omega
      · intro u v
        have h4 := (h21 2 (by omega) u v).1
        rw [show 2 - 1 = 1 by rfl, hm1] at h4
        omega
      · intro u v; exact (h21 3 (by omega) u v).1
      · omega
      · omega
    · -- n ≥ 5: (m (n - 3), m (n - 2), m (n - 1), m n)
      have ha : pad (n - 2) = m (n - 3) := by
        simp only [pad, show n - 2 ≠ 0 by omega, ↓reduceIte, show n - 2 - 1 = n - 3 by omega]
      have hb : pad (n - 1) = m (n - 2) := by
        simp only [pad, show n - 1 ≠ 0 by omega, ↓reduceIte, show n - 1 - 1 = n - 2 by omega]
      have hc : pad n = m (n - 1) := by simp [pad, show n ≠ 0 by omega]
      have hd : pad (n + 1) = m n := by simp [pad]
      rw [ha, hb, hc, hd]
      have hs1 : n - 3 + 1 = n - 2 := by omega
      have hs2 : n - 3 + 2 = n - 1 := by omega
      have hs3 : n - 3 + 3 = n := by omega
      have hs4 : n - 2 + 1 = n - 1 := by omega
      have hs5 : n - 2 + 2 = n := by omega
      have hs6 : n - 1 + 1 = n := by omega
      have hp1 : n - 2 - 1 = n - 3 := by omega
      have hp2 : n - 1 - 1 = n - 2 := by omega
      refine ⟨hpos _, hpos _, hpos _, hpos _,
        by rw [← hs1]; exact h11 (n - 3) (by omega),
        by rw [← hs4]; exact h11 (n - 2) (by omega),
        by rw [← hs6]; exact h11 (n - 1) (by omega),
        fun u v ↦ by rw [← hs2]; exact (h12 (n - 3) (by omega) u (by rwa [hs1])).2,
        fun u v ↦ ⟨by rw [← hp1]; exact (h12 (n - 2) (by omega) u (by rwa [hs4])).1,
                   by rw [← hs5]; exact (h12 (n - 2) (by omega) u (by rwa [hs4])).2⟩,
        fun u v ↦ by rw [← hp2]; exact (h12 (n - 1) (by omega) u (by rwa [hs6])).1,
        fun u v ↦ by rw [← hs2]; exact (h21 (n - 3) (by omega) u (by rwa [hs1])).2,
        fun u v ↦ ⟨by rw [← hp1]; exact (h21 (n - 2) (by omega) u (by rwa [hs4])).1,
                   by rw [← hs5]; exact (h21 (n - 2) (by omega) u (by rwa [hs4])).2⟩,
        fun u v ↦ by rw [← hp2]; exact (h21 (n - 1) (by omega) u (by rwa [hs6])).1,
        fun u v w ↦ by rw [← hs3]; exact (h131 (n - 3) (by omega) u (by rwa [hs1])
          (by rwa [hs2])).2,
        fun u v w ↦ by rw [← hp1]; exact (h131 (n - 2) (by omega) u (by rwa [hs4])
          (by rwa [hs5])).1⟩
  have hmain : ∀ n ≥ 2, 0 < y n ∧
      (blowdownBound (pad (n - 2)) (pad (n - 1)) (pad n)).2 * y (n - 1) <
      (blowdownBound (pad (n - 2)) (pad (n - 1)) (pad n)).1 * y n := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base =>
      have hy2 : y 2 = 2 := by rw [hrec 0, hm1, hy1, hy0]; norm_num
      simp only [pad, Nat.sub_self, ↓reduceIte, hm0, hm1, hy2, hy1, blowdownBound]
      norm_num
    | succ n hn ih =>
      rcases ih with ⟨hy_pos, hrat⟩
      have hst := blowdownBound_step (hvalid n hn)
      dsimp only at hst
      set p := (blowdownBound (pad (n - 2)) (pad (n - 1)) (pad n)).1
      set q := (blowdownBound (pad (n - 2)) (pad (n - 1)) (pad n)).2
      set p' := (blowdownBound (pad (n - 1)) (pad n) (pad (n + 1))).1
      set q' := (blowdownBound (pad (n - 1)) (pad n) (pad (n + 1))).2
      have hyn1 : y (n + 1) = (pad (n + 1) : ℤ) * y n - y (n - 1) := by
        have h := hrec (n - 1)
        have h1 : n - 1 + 2 = n + 1 := by omega
        have h2 : n - 1 + 1 = n := by omega
        rw [h1, h2] at h
        simpa [pad] using h
      have hp_pos : (1 : ℤ) ≤ p := by exact_mod_cast hst.1
      have hq_pos : (1 : ℤ) ≤ q := by exact_mod_cast hst.2.1
      have hp'_pos : (1 : ℤ) ≤ p' := by exact_mod_cast hst.2.2.1
      have hq'_pos : (1 : ℤ) ≤ q' := by exact_mod_cast hst.2.2.2.1
      have hlt_x : (p : ℤ) < (q : ℤ) * (pad (n + 1) : ℤ) := by exact_mod_cast hst.2.2.2.2.1
      have hineq : (p : ℤ) * (p' : ℤ) + (q : ℤ) * (q' : ℤ) ≤
          (p' : ℤ) * (q : ℤ) * (pad (n + 1) : ℤ) := by exact_mod_cast hst.2.2.2.2.2
      have hyn1_pos : 0 < y (n + 1) := by
        rw [hyn1]
        have h1 : (q : ℤ) * y (n - 1) < (q : ℤ) * (pad (n + 1) : ℤ) * y n := by nlinarith
        nlinarith
      have hnext : (q' : ℤ) * y n < (p' : ℤ) * y (n + 1) := by
        rw [hyn1]
        have h1 : (q : ℤ) * (q' : ℤ) * y n + (p' : ℤ) * (q : ℤ) * y (n - 1) <
            (p' : ℤ) * (q : ℤ) * (pad (n + 1) : ℤ) * y n := by nlinarith
        nlinarith
      have hs1 : n + 1 - 2 = n - 1 := by omega
      have hs2 : n + 1 - 1 = n := by omega
      rw [hs1, hs2]
      exact ⟨hyn1_pos, hnext⟩
  intro n hn
  rcases eq_or_lt_of_le hn with rfl | hn2
  · rw [hy1]; norm_num
  · exact (hmain n hn2).1

end BlowdownRecurrence

section UniformCubeRootClassification

variable {K : Type*} [Field K] [CharZero K]

omit [CharZero K] in
private theorem swapMatrix_uniform_triple {q₀ : Matrix (Fin 2) (Fin 2) Kˣ} {ζ r₀ : K}
    (hpt₀ : rankTwoTriple q₀ = (ζ, ζ, r₀)) :
    rankTwoTriple (swapMatrix q₀) = (ζ, ζ, r₀) := by
  rw [rankTwoTriple_swapMatrix]
  rcases Prod.mk.inj hpt₀ with ⟨h1, hrest⟩
  rcases Prod.mk.inj hrest with ⟨h2, h3⟩
  exact Prod.ext h2 (Prod.ext h1 h3)

omit [CharZero K] in
private theorem reflMatrixWord_swapMatrix_map (q₀ : Matrix (Fin 2) (Fin 2) Kˣ)
    (w : List (Fin 2)) :
    reflMatrixWord (swapMatrix q₀) (w.map (Equiv.swap (0 : Fin 2) 1)) =
      swapMatrix (reflMatrixWord q₀ w) := by
  rw [reflMatrixWord_swapMatrix, List.map_map]
  have hid : (Equiv.swap (0 : Fin 2) 1 ∘ Equiv.swap (0 : Fin 2) 1) = id :=
    funext fun x ↦ Equiv.swap_apply_self _ _ x
  rw [hid, List.map_id]

private theorem pattern11_imp_idx {q₀ : Matrix (Fin 2) (Fin 2) Kˣ} {ζ r₀ : K}
    (hζ : ζ ^ 3 = 1) (hpt₀ : rankTwoTriple q₀ = (ζ, ζ, r₀))
    (hfin₀ : Module.Finite K (NicholsAlgebra (valMatrix q₀)))
    (hr₀ : r₀ ≠ 1) {w : List (Fin 2)} (i : Fin 2)
    (hm0 : rootStringLen (valMatrix (reflMatrixWord q₀ w)) i (otherFin2 i) = 1)
    (hm1 : rootStringLen (valMatrix (reflMatrix (reflMatrixWord q₀ w) i))
      (otherFin2 i) i = 1) :
    r₀ = ζ ^ 2 := by
  fin_cases i
  · exact pattern11_imp hζ hpt₀ hfin₀ hr₀ hm0 hm1
  · have hsw := reflMatrixWord_swapMatrix_map q₀ w
    refine pattern11_imp hζ (swapMatrix_uniform_triple hpt₀)
      (finite_nicholsAlgebra_swapMatrix q₀ hfin₀) hr₀ (w := w.map (Equiv.swap (0 : Fin 2) 1))
      ?_ ?_
    · rw [hsw, rootStringLen_swapMatrix]; exact hm0
    · rw [hsw, reflMatrix_swapMatrix, rootStringLen_swapMatrix]; exact hm1

private theorem pattern12_imp_idx {q₀ : Matrix (Fin 2) (Fin 2) Kˣ} {ζ r₀ : K}
    (hζ : ζ ^ 3 = 1) (hζ_ne : ζ ≠ 1) (hpt₀ : rankTwoTriple q₀ = (ζ, ζ, r₀))
    (hfin₀ : Module.Finite K (NicholsAlgebra (valMatrix q₀)))
    (hr₀ : r₀ ≠ 1) {w : List (Fin 2)} (i : Fin 2)
    (hm0 : rootStringLen (valMatrix (reflMatrixWord q₀ w)) i (otherFin2 i) = 1)
    (hm1 : rootStringLen (valMatrix (reflMatrix (reflMatrixWord q₀ w) i))
      (otherFin2 i) i = 2)
    (hbnd : rootStringLen (valMatrix (reflMatrixWord q₀ w)) (otherFin2 i) i ≤ 5 ∨
      rootStringLen (valMatrix (reflMatrix (reflMatrix (reflMatrixWord q₀ w) i) (otherFin2 i)))
        i (otherFin2 i) ≤ 3) :
    r₀ = ζ ^ 2 ∨ r₀ ^ 2 = -ζ := by
  fin_cases i
  · exact pattern12_imp hζ hζ_ne hpt₀ hfin₀ hr₀ hm0 hm1 hbnd
  · have hsw := reflMatrixWord_swapMatrix_map q₀ w
    refine pattern12_imp hζ hζ_ne (swapMatrix_uniform_triple hpt₀)
      (finite_nicholsAlgebra_swapMatrix q₀ hfin₀) hr₀ (w := w.map (Equiv.swap (0 : Fin 2) 1))
      ?_ ?_ ?_
    · rw [hsw, rootStringLen_swapMatrix]; exact hm0
    · rw [hsw, reflMatrix_swapMatrix, rootStringLen_swapMatrix]; exact hm1
    · rw [hsw, rootStringLen_swapMatrix, reflMatrix_swapMatrix, reflMatrix_swapMatrix,
        rootStringLen_swapMatrix]
      exact hbnd

private theorem pattern131_imp_idx {q₀ : Matrix (Fin 2) (Fin 2) Kˣ} {ζ r₀ : K}
    (hζ : ζ ^ 3 = 1) (hζ_ne : ζ ≠ 1) (hpt₀ : rankTwoTriple q₀ = (ζ, ζ, r₀))
    (hfin₀ : Module.Finite K (NicholsAlgebra (valMatrix q₀)))
    (hr₀ : r₀ ≠ 1) {w : List (Fin 2)} (i : Fin 2)
    (hm0 : rootStringLen (valMatrix (reflMatrixWord q₀ w)) i (otherFin2 i) = 1)
    (hm1 : rootStringLen (valMatrix (reflMatrix (reflMatrixWord q₀ w) i))
      (otherFin2 i) i = 3)
    (hm2 : rootStringLen (valMatrix (reflMatrix (reflMatrix (reflMatrixWord q₀ w) i) (otherFin2 i)))
      i (otherFin2 i) = 1)
    (hbnd : rootStringLen (valMatrix (reflMatrixWord q₀ w)) (otherFin2 i) i ≤ 5) :
    r₀ = ζ ^ 2 ∨ r₀ ^ 2 = -ζ := by
  fin_cases i
  · exact pattern131_imp hζ hζ_ne hpt₀ hfin₀ hr₀ hm0 hm1 hm2 hbnd
  · have hsw := reflMatrixWord_swapMatrix_map q₀ w
    refine pattern131_imp hζ hζ_ne (swapMatrix_uniform_triple hpt₀)
      (finite_nicholsAlgebra_swapMatrix q₀ hfin₀) hr₀ (w := w.map (Equiv.swap (0 : Fin 2) 1))
      ?_ ?_ ?_ ?_
    · rw [hsw, rootStringLen_swapMatrix]; exact hm0
    · rw [hsw, reflMatrix_swapMatrix, rootStringLen_swapMatrix]; exact hm1
    · rw [hsw, reflMatrix_swapMatrix, reflMatrix_swapMatrix, rootStringLen_swapMatrix]; exact hm2
    · rw [hsw, rootStringLen_swapMatrix]; exact hbnd

/-- **Heckenberger's rank-2 uniform cube-root classification**: if `q₀` is a `2 × 2` unit
braiding matrix with uniform primitive cube-root diagonal `(ζ, ζ, r₀)`, connected diagram
(`r₀ ≠ 1`), and finite-dimensional Nichols algebra, then either `r₀ = ζ ^ 2` (Cartan $A_2$) or
`r₀ ^ 2 = -ζ` (Heckenberger Row 11). -/
theorem rankTwo_uniform_cubeRoot_classification {q₀ : Matrix (Fin 2) (Fin 2) Kˣ} {ζ r₀ : K}
    (hζ : ζ ^ 3 = 1) (hζ_ne : ζ ≠ 1) (hpt₀ : rankTwoTriple q₀ = (ζ, ζ, r₀))
    (hr₀ : r₀ ≠ 1) (hfin₀ : Module.Finite K (NicholsAlgebra (valMatrix q₀))) :
    r₀ = ζ ^ 2 ∨ r₀ ^ 2 = -ζ := by
  by_cases hA2 : r₀ = ζ ^ 2
  · exact Or.inl hA2
  have hζr : ζ * r₀ ≠ 1 := fun h ↦ hA2 (by linear_combination ζ ^ 2 * h - r₀ * hζ)
  rcases Prod.mk.inj hpt₀ with ⟨hq00, hrest⟩
  rcases Prod.mk.inj hrest with ⟨hq11, hq01⟩
  have hm0_q₀ : rootStringLen (valMatrix q₀) 0 1 = 2 :=
    rootStringLen_eq_of_lt_ne (by decide) (by rw [hq00]; exact hζ_ne) (fun k hk ↦ by
      rw [hq00, hq01]
      interval_cases k
      · exact ⟨by simpa using hζ_ne, by simpa using hr₀⟩
      · exact ⟨cubeRoot_sq_ne_one hζ hζ_ne, by simpa using hζr⟩)
      (Or.inl (by rw [hq00]; exact hζ))
  have hm1_q₀ : rootStringLen (valMatrix q₀) 1 0 = 2 :=
    rootStringLen_eq_of_lt_ne (by decide) (by rw [hq11]; exact hζ_ne) (fun k hk ↦ by
      rw [hq11, mul_comm (q₀ 1 0 : K), hq01]
      interval_cases k
      · exact ⟨by simpa using hζ_ne, by simpa using hr₀⟩
      · exact ⟨cubeRoot_sq_ne_one hζ hζ_ne, by simpa using hζr⟩)
      (Or.inl (by rw [hq11]; exact hζ))
  let q_base := reflMatrix q₀ 0
  have hfin_base : Module.Finite K (NicholsAlgebra (valMatrix q_base)) :=
    finite_nicholsAlgebra_reflMatrix q₀ 0 hfin₀
  have haltQ_eq : ∀ k, altQ q_base k = reflMatrixWord q₀ (0 :: altWord k) := fun _ ↦ rfl
  have hfin_k : ∀ k, Module.Finite K (NicholsAlgebra (valMatrix (altQ q_base k))) :=
    fun k ↦ finite_nicholsAlgebra_reflMatrixWord q_base (altWord k) hfin_base
  have hm_pos : ∀ k, 1 ≤ altM q_base k := by
    intro k
    have hne : (altQ q_base k 0 1 : K) * (altQ q_base k 1 0 : K) ≠ 1 := by
      have hr0' : (q₀ 0 1 : K) * (q₀ 1 0 : K) ≠ 1 := by rwa [hq01]
      induction k with
      | zero => exact mutualBraiding_reflMatrix_ne_one q₀ 0 hfin₀ hr0'
      | succ k ih =>
        rw [altQ_succ]
        exact mutualBraiding_reflMatrix_ne_one (altQ q_base k) (altIdx k) (hfin_k k) ih
    have hne' : (altQ q_base k (altIdx k) (otherFin2 (altIdx k)) : K) *
        (altQ q_base k (otherFin2 (altIdx k)) (altIdx k) : K) ≠ 1 := by
      by_cases hk : k % 2 = 0
      · simp only [altIdx, hk, ↓reduceIte, otherFin2_zero]; exact hne
      · simp only [altIdx, hk, ↓reduceIte, otherFin2_one]; rwa [mul_comm]
    exact rootStringLen_pos_of_ne_one (otherFin2_ne _)
      (isAdmissibleAt_of_finite _ _ _ (hfin_k k)) hne'
  have hm0_base : altM q_base 0 = 2 := by
    simp only [altM, altQ_zero, altIdx_zero, otherFin2_zero, q_base]
    rw [rootStringLen_reflMatrix q₀ 0 1 (isAdmissibleAt_of_finite _ 0 1 hfin₀), hm0_q₀]
  have hm1_base : altM q_base 1 = 2 := by
    simp only [altM, altIdx_one, otherFin2_one, altQ_succ, altQ_zero, altIdx_zero, q_base,
      reflMatrix_reflMatrix q₀ 0 hfin₀, hm1_q₀]
  have hprev : ∀ n ≥ 1, rootStringLen (valMatrix (altQ q_base n))
      (otherFin2 (altIdx n)) (altIdx n) = altM q_base (n - 1) := by
    intro n hn
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    rw [altQ_succ, altIdx_succ, otherFin2_otherFin2, Nat.add_sub_cancel]
    exact rootStringLen_reflMatrix (altQ q_base k) (altIdx k) (otherFin2 (altIdx k))
      (isAdmissibleAt_of_finite _ _ _ (hfin_k k))
  by_contra hnot
  have h11 : ∀ n ≥ 1, ¬ (altM q_base n = 1 ∧ altM q_base (n + 1) = 1) := by
    intro n _ ⟨hn0, hn1⟩
    apply hnot
    refine Or.inl (pattern11_imp_idx hζ hpt₀ hfin₀ hr₀ (w := 0 :: altWord n) (altIdx n) hn0 ?_)
    have hq1 : reflMatrix (reflMatrixWord q₀ (0 :: altWord n)) (altIdx n) =
        altQ q_base (n + 1) := (altQ_succ q_base n).symm
    rw [hq1]
    simpa [altM, altIdx_succ] using hn1
  have h12 : ∀ n ≥ 1, altM q_base n = 1 → altM q_base (n + 1) = 2 →
      6 ≤ altM q_base (n - 1) ∧ 4 ≤ altM q_base (n + 2) := by
    intro n hn hn0 hn1
    by_contra hfail
    apply hnot
    have hbnd : altM q_base (n - 1) ≤ 5 ∨ altM q_base (n + 2) ≤ 3 := by omega
    refine pattern12_imp_idx hζ hζ_ne hpt₀ hfin₀ hr₀ (w := 0 :: altWord n) (altIdx n) hn0 ?_ ?_
    · have hq1 : reflMatrix (reflMatrixWord q₀ (0 :: altWord n)) (altIdx n) =
          altQ q_base (n + 1) := (altQ_succ q_base n).symm
      rw [hq1]; simpa [altM, altIdx_succ] using hn1
    · rcases hbnd with hL | hR
      · left; change rootStringLen (valMatrix (altQ q_base n)) _ _ ≤ 5
        rwa [hprev n hn]
      · right
        have hq2 : reflMatrix (reflMatrix (reflMatrixWord q₀ (0 :: altWord n)) (altIdx n))
            (otherFin2 (altIdx n)) = altQ q_base (n + 2) := by
          rw [← haltQ_eq n, ← altQ_succ, ← altIdx_succ, ← altQ_succ]
        rw [hq2]
        simpa [altM, altIdx_add_two] using hR
  have h21 : ∀ n ≥ 1, altM q_base n = 2 → altM q_base (n + 1) = 1 →
      4 ≤ altM q_base (n - 1) ∧ 6 ≤ altM q_base (n + 2) := by
    intro n hn hn0 hn1
    by_contra hfail
    apply hnot
    have hbnd : altM q_base (n - 1) ≤ 3 ∨ altM q_base (n + 2) ≤ 5 := by omega
    set i := altIdx n
    set j := otherFin2 i
    have hj_eq : altIdx (n + 1) = j := altIdx_succ n
    have hi2 : altIdx (n + 2) = i := altIdx_add_two n
    have hstep_back1 : reflMatrix (altQ q_base (n + 2)) j = altQ q_base (n + 1) := by
      rw [altQ_succ q_base (n + 1), hj_eq]
      exact reflMatrix_reflMatrix (altQ q_base (n + 1)) j (hfin_k (n + 1))
    have hstep_back2 : reflMatrix (reflMatrix (altQ q_base (n + 2)) j) i = altQ q_base n := by
      rw [hstep_back1, altQ_succ q_base n]
      exact reflMatrix_reflMatrix (altQ q_base n) i (hfin_k n)
    refine pattern12_imp_idx hζ hζ_ne hpt₀ hfin₀ hr₀ (w := 0 :: altWord (n + 2)) j ?_ ?_ ?_
    · change rootStringLen (valMatrix (altQ q_base (n + 2))) j (otherFin2 j) = 1
      rw [show otherFin2 j = i from otherFin2_otherFin2 i, ← hi2, ← hj_eq]
      have h := hprev (n + 2) (by omega)
      rw [hi2, show otherFin2 i = j from rfl, show n + 2 - 1 = n + 1 by omega] at h
      rw [show altIdx (n + 1) = j from hj_eq, show altIdx (n + 2) = i from hi2]
      exact h.trans hn1
    · change rootStringLen (valMatrix (reflMatrix (altQ q_base (n + 2)) j)) (otherFin2 j) j = 2
      rw [hstep_back1, show otherFin2 j = i from otherFin2_otherFin2 i]
      have h := hprev (n + 1) (by omega)
      rw [hj_eq, show otherFin2 j = i from otherFin2_otherFin2 i, Nat.add_sub_cancel] at h
      exact h.trans hn0
    · rcases hbnd with hL | hR
      · right
        change rootStringLen (valMatrix (reflMatrix (reflMatrix (altQ q_base (n + 2)) j)
          (otherFin2 j))) j (otherFin2 j) ≤ 3
        rw [show otherFin2 j = i from otherFin2_otherFin2 i, hstep_back2]
        have h := hprev n hn
        simpa [i, j, h] using hL
      · left
        change rootStringLen (valMatrix (altQ q_base (n + 2))) (otherFin2 j) j ≤ 5
        rw [show otherFin2 j = i from otherFin2_otherFin2 i]
        simpa [altM, hi2, j] using hR
  have h131 : ∀ n ≥ 1, altM q_base n = 1 → altM q_base (n + 1) = 3 → altM q_base (n + 2) = 1 →
      6 ≤ altM q_base (n - 1) ∧ 6 ≤ altM q_base (n + 3) := by
    intro n hn hn0 hn1 hn2
    by_contra hfail
    apply hnot
    have hbnd : altM q_base (n - 1) ≤ 5 ∨ altM q_base (n + 3) ≤ 5 := by omega
    rcases hbnd with hL | hR
    · refine pattern131_imp_idx hζ hζ_ne hpt₀ hfin₀ hr₀ (w := 0 :: altWord n) (altIdx n)
        hn0 ?_ ?_ ?_
      · have hq1 : reflMatrix (reflMatrixWord q₀ (0 :: altWord n)) (altIdx n) =
            altQ q_base (n + 1) := (altQ_succ q_base n).symm
        rw [hq1]; simpa [altM, altIdx_succ] using hn1
      · have hq2 : reflMatrix (reflMatrix (reflMatrixWord q₀ (0 :: altWord n)) (altIdx n))
            (otherFin2 (altIdx n)) = altQ q_base (n + 2) := by
          rw [← haltQ_eq n, ← altQ_succ, ← altIdx_succ, ← altQ_succ]
        rw [hq2]; simpa [altM, altIdx_add_two] using hn2
      · change rootStringLen (valMatrix (altQ q_base n)) _ _ ≤ 5
        rwa [hprev n hn]
    · set i := altIdx n
      set j := otherFin2 i
      have hj_eq : altIdx (n + 1) = j := altIdx_succ n
      have hi2 : altIdx (n + 2) = i := altIdx_add_two n
      have hj3 : altIdx (n + 3) = j := by rw [altIdx_succ, hi2]
      have hback1 : reflMatrix (altQ q_base (n + 3)) i = altQ q_base (n + 2) := by
        rw [altQ_succ q_base (n + 2), hi2]
        exact reflMatrix_reflMatrix (altQ q_base (n + 2)) i (hfin_k (n + 2))
      have hback2 : reflMatrix (reflMatrix (altQ q_base (n + 3)) i) j = altQ q_base (n + 1) := by
        rw [hback1, altQ_succ q_base (n + 1), hj_eq]
        exact reflMatrix_reflMatrix (altQ q_base (n + 1)) j (hfin_k (n + 1))
      refine pattern131_imp_idx hζ hζ_ne hpt₀ hfin₀ hr₀ (w := 0 :: altWord (n + 3)) i ?_ ?_ ?_ ?_
      · change rootStringLen (valMatrix (altQ q_base (n + 3))) i j = 1
        have h := hprev (n + 3) (by omega)
        rw [hj3, show otherFin2 j = i from otherFin2_otherFin2 i,
          show n + 3 - 1 = n + 2 by omega] at h
        exact h.trans hn2
      · change rootStringLen (valMatrix (reflMatrix (altQ q_base (n + 3)) i)) j i = 3
        rw [hback1]
        have h := hprev (n + 2) (by omega)
        rw [hi2, show otherFin2 i = j from rfl, show n + 2 - 1 = n + 1 by omega] at h
        exact h.trans hn1
      · change rootStringLen (valMatrix (reflMatrix (reflMatrix (altQ q_base (n + 3)) i) j))
            i j = 1
        rw [hback2]
        have h := hprev (n + 1) (by omega)
        rw [hj_eq, show otherFin2 j = i from otherFin2_otherFin2 i, Nat.add_sub_cancel] at h
        exact h.trans hn0
      · change rootStringLen (valMatrix (altQ q_base (n + 3))) j i ≤ 5
        simpa [altM, hj3, show otherFin2 j = i from otherFin2_otherFin2 i] using hR
  have hy_pos : ∀ n ≥ 1, 0 < altVec q_base n 1 :=
    y_pos_of_avoid_patterns (altM q_base) (fun n ↦ altVec q_base n 1) hm_pos hm0_base hm1_base
      (by simp [altVec_zero]) (by simp [altVec_one])
      (fun n ↦ by
        have h := congrArg (fun f : Fin 2 →₀ ℤ ↦ f 1) (altVec_rec q_base n)
        simpa using h)
      h11 h12 h21 h131
  exact not_forall_y_pos q_base hy_pos hfin_base

end UniformCubeRootClassification

end NicholsAlgebra
