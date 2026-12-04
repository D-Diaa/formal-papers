module

public import PaperLib.RepresentationTheory.NicholsAlgebraClassification.BraidedSpace.DiagonalBridge
public import PaperLib.RepresentationTheory.NicholsAlgebraClassification.RackModule

import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable

/-!
# Generalized Affine Diagonal Obstructions and Induced YD Collapse Helpers

Under standard Lean axioms, characteristic-`0` diagonal Nichols algebra collapse criteria used in
the proof of
`NicholsAlgebra.alternating_simple_yd_nichols_collapse`:

* `not_finite_diagonal_fin_of_prod_eq_one` and
  `not_finite_braidedNicholsAlgebra_of_diagonal_prod_eq_one`: arbitrary-rank affine cycle
  obstruction when `∏ i, ∏ j, q i j = 1` and `∀ j ≠ i₀, q i₀ j * q j i₀ ≠ 1`.
* `exists_common_eigenvector_of_commute`: simultaneous eigenvector for a finite commuting family
  of endomorphisms over an algebraically closed field.
* `not_finite_inducedYD_of_eigenvalue_ne_neg_one_of_real`: real finite-order elements force
  eigenvalue `-1` in any finite-dimensional induced YD Nichols algebra.
* `not_finite_inducedYD_of_conj_family`: general commuting-conjugate diagonal family collapse.
* `not_finite_inducedYD_of_klein4_triple`: even-order `4 ∤ ord(σ)` Klein-4 triple collapse.
* `not_finite_inducedYD_of_odd_pow4_conj`: odd-order `3 ∤ d` or `9 ∣ d` power-`4` collapse.
-/

@[expose] public section

open scoped Matrix TensorProduct

namespace NicholsAlgebra

/-! ### 1. Generalized Affine Cycle Diagonal Obstruction -/

section AffineCycleDiagonal

variable {K : Type*} [Field K]

private def affineCycleElem {m : ℕ} (q : Matrix (Fin (m + 1)) (Fin (m + 1)) K) :
    (k : ℕ) → k ≤ m → FreeAlgebra K (Fin (m + 1))
  | 0, _ => FreeAlgebra.ι K 0
  | k + 1, hk =>
    let prev := affineCycleElem q k (Nat.le_of_succ_le hk)
    let xk : FreeAlgebra K (Fin (m + 1)) := FreeAlgebra.ι K ⟨k + 1, Nat.lt_succ_of_le hk⟩
    let c : K := ∏ i : Fin (k + 1), q ⟨i.1, Nat.lt_succ_of_le (Nat.le_trans (Nat.le_of_lt_succ i.2)
      (Nat.le_of_succ_le hk))⟩ ⟨k + 1, Nat.lt_succ_of_le hk⟩
    prev * xk - c • (xk * prev)

private theorem colTwist_affineCycleElem {m : ℕ} (q : Matrix (Fin (m + 1)) (Fin (m + 1)) K)
    (a : Fin (m + 1)) : ∀ (k : ℕ) (hk : k ≤ m),
    colTwist q a (affineCycleElem q k hk) =
      (∏ i : Fin (k + 1), q ⟨i.1, by omega⟩ a) • affineCycleElem q k hk := by
  intro k; induction k with
  | zero =>
    intro hk
    simp [affineCycleElem]
  | succ k ih =>
    intro hk
    have hk' : k ≤ m := Nat.le_of_succ_le hk
    have hprod : (∏ i : Fin (k + 1 + 1), q ⟨i.1, by omega⟩ a) =
        (∏ i : Fin (k + 1), q ⟨i.1, by omega⟩ a) * q ⟨k + 1, Nat.lt_succ_of_le hk⟩ a := by
      rw [Fin.prod_univ_castSucc]; rfl
    simp only [affineCycleElem, map_sub, map_smul, map_mul, colTwist_ι, ih hk',
      Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul, hprod, smul_sub]
    refine congrArg₂ (· - ·) (congrArg (· • _) (by ring)) (congrArg (· • _) (by ring))

private theorem skewDeriv_affineCycleElem_of_gt {m : ℕ} (q : Matrix (Fin (m + 1)) (Fin (m + 1)) K)
    {j : Fin (m + 1)} : ∀ (k : ℕ) (hk : k ≤ m), k < j.1 →
    skewDeriv q j (affineCycleElem q k hk) = 0 := by
  intro k; induction k with
  | zero =>
    intro hk hlt
    have hne : (0 : Fin (m + 1)) ≠ j := fun h ↦ by simp [← h] at hlt
    simp [affineCycleElem, skewDeriv_ι_of_ne q hne]
  | succ k ih =>
    intro hk hlt
    have hk' : k ≤ m := Nat.le_of_succ_le hk
    have hne : (⟨k + 1, Nat.lt_succ_of_le hk⟩ : Fin (m + 1)) ≠ j := fun h ↦ by
      have : k + 1 = j.1 := congrArg Fin.val h; omega
    simp [affineCycleElem, skewDeriv_mul, ih hk' (by omega), skewDeriv_ι_of_ne q hne]

private theorem skewDeriv_affineCycleElem_of_pos {m : ℕ} (q : Matrix (Fin (m + 1)) (Fin (m + 1)) K)
    {j : Fin (m + 1)} (hj : 0 < j.1) : ∀ (k : ℕ) (hk : k ≤ m),
    skewDeriv q j (affineCycleElem q k hk) = 0 := by
  intro k; induction k with
  | zero =>
    intro hk
    exact skewDeriv_affineCycleElem_of_gt q 0 hk hj
  | succ k ih =>
    intro hk
    have hk' : k ≤ m := Nat.le_of_succ_le hk
    by_cases hjeq : j.1 = k + 1
    · have hj_eq : j = ⟨k + 1, Nat.lt_succ_of_le hk⟩ := Fin.ext hjeq
      have hgt : k < j.1 := by omega
      have hprev : skewDeriv q j (affineCycleElem q k hk') = 0 :=
        skewDeriv_affineCycleElem_of_gt q k hk' hgt
      simp only [affineCycleElem, map_sub, map_smul, skewDeriv_mul, hprev, zero_mul, zero_add,
        ← hj_eq, skewDeriv_ι_self, mul_one, one_mul, mul_zero, add_zero,
        colTwist_affineCycleElem q j k hk', sub_self]
    · have hne : (⟨k + 1, Nat.lt_succ_of_le hk⟩ : Fin (m + 1)) ≠ j := fun h ↦
        hjeq (congrArg Fin.val h).symm
      simp [affineCycleElem, skewDeriv_mul, ih hk', skewDeriv_ι_of_ne q hne]

private theorem skewDeriv_zero_affineCycleElem_succ {m : ℕ}
    (q : Matrix (Fin (m + 1)) (Fin (m + 1)) K) (k : ℕ) (hk : k + 1 ≤ m) :
    let hk' := Nat.le_of_succ_le hk
    let xk : FreeAlgebra K (Fin (m + 1)) := FreeAlgebra.ι K ⟨k + 1, Nat.lt_succ_of_le hk⟩
    let c : K := ∏ i : Fin (k + 1), q ⟨i.1, by omega⟩ ⟨k + 1, Nat.lt_succ_of_le hk⟩
    skewDeriv q 0 (affineCycleElem q (k + 1) hk) =
      skewDeriv q 0 (affineCycleElem q k hk') * xk -
        (c * q ⟨k + 1, Nat.lt_succ_of_le hk⟩ 0) •
          (xk * skewDeriv q 0 (affineCycleElem q k hk')) := by
  have hne : (⟨k + 1, Nat.lt_succ_of_le hk⟩ : Fin (m + 1)) ≠ 0 := fun h ↦ by
    have := congrArg Fin.val h; simp at this
  simp only [affineCycleElem, map_sub, map_smul, skewDeriv_mul, skewDeriv_ι_of_ne q hne,
    mul_zero, add_zero, zero_mul, zero_add, colTwist_ι, Algebra.smul_mul_assoc, smul_smul]

private theorem colTwist_skewDeriv_zero_affineCycleElem {m : ℕ}
    (q : Matrix (Fin (m + 1)) (Fin (m + 1)) K) (a : Fin (m + 1)) :
    ∀ (k : ℕ) (hk : k ≤ m),
    colTwist q a (skewDeriv q 0 (affineCycleElem q k hk)) =
      (∏ i : Fin k, q ⟨i.1 + 1, by omega⟩ a) • skewDeriv q 0 (affineCycleElem q k hk) := by
  intro k; induction k with
  | zero =>
    intro hk
    simp [affineCycleElem]
  | succ k ih =>
    intro hk
    have hk' : k ≤ m := Nat.le_of_succ_le hk
    have hprod : (∏ i : Fin (k + 1), q ⟨i.1 + 1, by omega⟩ a) =
        (∏ i : Fin k, q ⟨i.1 + 1, by omega⟩ a) * q ⟨k + 1, Nat.lt_succ_of_le hk⟩ a := by
      rw [Fin.prod_univ_castSucc]; rfl
    rw [skewDeriv_zero_affineCycleElem_succ q k hk]
    simp only [map_sub, map_smul, map_mul, colTwist_ι, ih hk', Algebra.smul_mul_assoc,
      Algebra.mul_smul_comm, smul_smul, hprod, smul_sub]
    refine congrArg₂ (· - ·) (congrArg (· • _) (by ring)) (congrArg (· • _) (by ring))

private theorem skewDeriv_skewDeriv_zero_affineCycleElem_of_gt {m : ℕ}
    (q : Matrix (Fin (m + 1)) (Fin (m + 1)) K) {j : Fin (m + 1)} :
    ∀ (k : ℕ) (hk : k ≤ m), k < j.1 →
    skewDeriv q j (skewDeriv q 0 (affineCycleElem q k hk)) = 0 := by
  intro k; induction k with
  | zero =>
    intro hk _
    simp [affineCycleElem]
  | succ k ih =>
    intro hk hlt
    have hk' : k ≤ m := Nat.le_of_succ_le hk
    have hne : (⟨k + 1, Nat.lt_succ_of_le hk⟩ : Fin (m + 1)) ≠ j := fun h ↦ by
      have : k + 1 = j.1 := congrArg Fin.val h; omega
    rw [skewDeriv_zero_affineCycleElem_succ q k hk]
    simp [skewDeriv_mul, ih hk' (by omega), skewDeriv_ι_of_ne q hne]

private def stepCoeff {m : ℕ} (q : Matrix (Fin (m + 1)) (Fin (m + 1)) K)
    (k : ℕ) (hk : k + 1 ≤ m) : K :=
  (∏ i : Fin k, q ⟨i.1 + 1, by omega⟩ ⟨k + 1, Nat.lt_succ_of_le hk⟩) *
    (1 - q 0 ⟨k + 1, Nat.lt_succ_of_le hk⟩ * q ⟨k + 1, Nat.lt_succ_of_le hk⟩ 0)

private theorem skewDeriv_succ_skewDeriv_zero_affineCycleElem {m : ℕ}
    (q : Matrix (Fin (m + 1)) (Fin (m + 1)) K) (k : ℕ) (hk : k + 1 ≤ m) :
    skewDeriv q ⟨k + 1, Nat.lt_succ_of_le hk⟩ (skewDeriv q 0 (affineCycleElem q (k + 1) hk)) =
      stepCoeff q k hk • skewDeriv q 0 (affineCycleElem q k (Nat.le_of_succ_le hk)) := by
  have hk' : k ≤ m := Nat.le_of_succ_le hk
  have hgt : skewDeriv q ⟨k + 1, Nat.lt_succ_of_le hk⟩ (skewDeriv q 0 (affineCycleElem q k hk')) =
      0 :=
    skewDeriv_skewDeriv_zero_affineCycleElem_of_gt q k hk' (by simp)
  have hsplit : (∏ i : Fin (k + 1), q ⟨i.1, by omega⟩ ⟨k + 1, Nat.lt_succ_of_le hk⟩) =
      q 0 ⟨k + 1, Nat.lt_succ_of_le hk⟩ *
        (∏ i : Fin k, q ⟨i.1 + 1, by omega⟩ ⟨k + 1, Nat.lt_succ_of_le hk⟩) := by
    rw [Fin.prod_univ_succ]; rfl
  rw [skewDeriv_zero_affineCycleElem_succ q k hk]
  simp only [map_sub, map_smul, skewDeriv_mul, hgt, zero_mul, zero_add, skewDeriv_ι_self,
    mul_one, one_mul, mul_zero, add_zero, colTwist_skewDeriv_zero_affineCycleElem q _ k hk',
    hsplit, stepCoeff, ← sub_smul]
  congr 1; ring

private def descWord {m : ℕ} : (k : ℕ) → k ≤ m → List (Fin (m + 1))
  | 0, _ => []
  | k + 1, hk => descWord k (Nat.le_of_succ_le hk) ++ [⟨k + 1, Nat.lt_succ_of_le hk⟩]

private def totalCoeff {m : ℕ} (q : Matrix (Fin (m + 1)) (Fin (m + 1)) K) :
    (k : ℕ) → k ≤ m → K
  | 0, _ => 1
  | k + 1, hk => totalCoeff q k (Nat.le_of_succ_le hk) * stepCoeff q k hk

private theorem totalCoeff_ne_zero {m : ℕ} {q : Matrix (Fin (m + 1)) (Fin (m + 1)) K}
    (hq : ∀ i j, q i j ≠ 0) (hpair : ∀ j : Fin (m + 1), j ≠ 0 → q 0 j * q j 0 ≠ 1) :
    ∀ (k : ℕ) (hk : k ≤ m), totalCoeff q k hk ≠ 0 := by
  intro k; induction k with
  | zero => intro _; exact one_ne_zero
  | succ k ih =>
    intro hk
    refine mul_ne_zero (ih (Nat.le_of_succ_le hk)) ?_
    refine mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun i _ ↦ hq _ _) ?_
    have hne : (⟨k + 1, Nat.lt_succ_of_le hk⟩ : Fin (m + 1)) ≠ 0 := fun h ↦ by
      have := congrArg Fin.val h; simp at this
    exact sub_ne_zero.mpr (hpair _ hne).symm

private theorem mem_descWord_pos {m : ℕ} : ∀ (k : ℕ) (hk : k ≤ m) {j : Fin (m + 1)},
    j ∈ descWord k hk → 0 < j.1 := by
  intro k; induction k with
  | zero => intro _ _ hj; simp [descWord] at hj
  | succ k ih =>
    intro hk j hj
    simp only [descWord, List.mem_append, List.mem_singleton] at hj
    rcases hj with hj | rfl
    · exact ih (Nat.le_of_succ_le hk) hj
    · simp

private theorem iteratedSkewDeriv_descWord_affineCycleElem {m : ℕ}
    (q : Matrix (Fin (m + 1)) (Fin (m + 1)) K) :
    ∀ (k : ℕ) (hk : k ≤ m),
    iteratedSkewDeriv q (descWord k hk) (skewDeriv q 0 (affineCycleElem q k hk)) =
      totalCoeff q k hk • (1 : FreeAlgebra K (Fin (m + 1))) := by
  intro k; induction k with
  | zero =>
    intro hk
    simp [descWord, totalCoeff, affineCycleElem]
  | succ k ih =>
    intro hk
    have hk' : k ≤ m := Nat.le_of_succ_le hk
    rw [descWord, iteratedSkewDeriv_append, LinearMap.comp_apply, iteratedSkewDeriv_cons_apply,
      iteratedSkewDeriv_nil, LinearMap.id_apply, skewDeriv_succ_skewDeriv_zero_affineCycleElem,
      map_smul, ih hk', smul_smul, totalCoeff, mul_comm]

private theorem iteratedSkewDeriv_mul_of_right_zero {I : Type*} (q : Matrix I I K)
    (l : List I) {a y : FreeAlgebra K I} (hy : ∀ j ∈ l, skewDeriv q j y = 0) :
    iteratedSkewDeriv q l (a * y) = iteratedSkewDeriv q l a * y := by
  induction l with
  | nil => simp
  | cons j l ih =>
    have hl : ∀ i ∈ l, skewDeriv q i y = 0 := fun i hi ↦ hy i (List.mem_cons_of_mem j hi)
    have hj : skewDeriv q j y = 0 := hy j (List.mem_cons_self ..)
    simp only [iteratedSkewDeriv_cons_apply, ih hl, skewDeriv_mul, hj, mul_zero, add_zero]

private theorem iteratedSkewDeriv_mul_of_left_zero {I : Type*} (q : Matrix I I K)
    (l : List I) {a b : FreeAlgebra K I} (α : I → K)
    (ha : ∀ j ∈ l, skewDeriv q j a = 0 ∧ colTwist q j a = α j • a) :
    iteratedSkewDeriv q l (a * b) = (l.map α).prod • (a * iteratedSkewDeriv q l b) := by
  induction l with
  | nil => simp
  | cons j l ih =>
    have hl : ∀ i ∈ l, skewDeriv q i a = 0 ∧ colTwist q i a = α i • a :=
      fun i hi ↦ ha i (List.mem_cons_of_mem j hi)
    have hj := ha j (List.mem_cons_self ..)
    simp only [iteratedSkewDeriv_cons_apply, ih hl, map_smul, skewDeriv_mul, hj.1, hj.2,
      zero_mul, zero_add, Algebra.smul_mul_assoc, smul_smul, List.map_cons, List.prod_cons,
      mul_comm]

private theorem list_prod_descWord_eq {m : ℕ} (f : Fin (m + 1) → K) :
    ∀ (k : ℕ) (hk : k ≤ m),
    ((descWord k hk).map f).prod = ∏ j : Fin k, f ⟨j.1 + 1, by omega⟩ := by
  intro k; induction k with
  | zero => intro _; simp [descWord]
  | succ k ih =>
    intro hk
    rw [descWord, List.map_append, List.prod_append, ih (Nat.le_of_succ_le hk), List.map_singleton,
      List.prod_singleton, Fin.prod_univ_castSucc]
    rfl

private theorem affineCycleElem_mem_homogeneous {m : ℕ}
    (q : Matrix (Fin (m + 1)) (Fin (m + 1)) K) :
    ∀ (k : ℕ) (hk : k ≤ m),
    affineCycleElem q k hk ∈ FreeAlgebra.homogeneousSubmodule K (Fin (m + 1)) (k + 1) := by
  intro k; induction k with
  | zero =>
    intro _
    exact FreeAlgebra.ι_mem_homogeneousSubmodule_one K (Fin (m + 1)) 0
  | succ k ih =>
    intro hk
    refine Submodule.sub_mem _ ?_ (Submodule.smul_mem _ _ ?_)
    · exact SetLike.mul_mem_graded (ih (Nat.le_of_succ_le hk))
        (FreeAlgebra.ι_mem_homogeneousSubmodule_one K (Fin (m + 1)) _)
    · simpa [add_comm] using SetLike.mul_mem_graded
        (FreeAlgebra.ι_mem_homogeneousSubmodule_one K (Fin (m + 1)) ⟨k + 1, Nat.lt_succ_of_le hk⟩)
        (ih (Nat.le_of_succ_le hk))

/-- Generalized affine cycle diagonal obstruction on `Fin (m + 1)`: over a char-`0` field `K`,
if all entries of `q` are nonzero, the total product `∏ i, ∏ j, q i j = 1`, and
`q 0 j * q j 0 ≠ 1` for all `j ≠ 0`, then `NicholsAlgebra q` is infinite-dimensional over `K`. -/
theorem not_finite_diagonal_fin_of_prod_eq_one [CharZero K] {m : ℕ}
    {q : Matrix (Fin (m + 1)) (Fin (m + 1)) K}
    (hq : ∀ i j, q i j ≠ 0)
    (hprod : ∏ i : Fin (m + 1), ∏ j : Fin (m + 1), q i j = 1)
    (hpair : ∀ j : Fin (m + 1), j ≠ 0 → q 0 j * q j 0 ≠ 1) :
    ¬ Module.Finite K (NicholsAlgebra q) := by
  let z : FreeAlgebra K (Fin (m + 1)) := affineCycleElem q m le_rfl
  let w₁ : List (Fin (m + 1)) := descWord m le_rfl ++ [0]
  let c : K := totalCoeff q m le_rfl
  have hc_ne : c ≠ 0 := totalCoeff_ne_zero hq hpair m le_rfl
  have hcol : ∀ a : Fin (m + 1), colTwist q a z = (∏ i : Fin (m + 1), q i a) • z := fun a ↦ by
    simpa [z] using colTwist_affineCycleElem q a m le_rfl
  have hdj : ∀ j : Fin (m + 1), 0 < j.1 → skewDeriv q j z = 0 := fun j hj ↦
    skewDeriv_affineCycleElem_of_pos q hj m le_rfl
  have hdj_pow : ∀ (j : Fin (m + 1)), 0 < j.1 → ∀ n : ℕ, skewDeriv q j (z ^ n) = 0 := by
    intro j hj n; induction n with
    | zero => simp
    | succ n ih => rw [pow_succ, skewDeriv_mul, ih, hdj j hj, zero_mul, mul_zero, add_zero]
  have htot : (∏ j : Fin m, ∏ i : Fin (m + 1), q i ⟨j.1 + 1, by omega⟩) *
      (∏ i : Fin (m + 1), q i 0) = 1 := by
    have hswap : (∏ j : Fin (m + 1), ∏ i : Fin (m + 1), q i j) = 1 := by
      rw [Finset.prod_comm]; exact hprod
    rw [Fin.prod_univ_succ, mul_comm] at hswap
    exact hswap
  have hDstep : ∀ n : ℕ,
      iteratedSkewDeriv q w₁ (z ^ (n + 1)) = (((n + 1 : ℕ) : K) * c) • (z ^ n) := by
    intro n; induction n with
    | zero =>
      simp only [zero_add, pow_one, pow_zero, Nat.cast_one, one_mul, w₁, iteratedSkewDeriv_append,
        LinearMap.comp_apply, iteratedSkewDeriv_cons_apply, iteratedSkewDeriv_nil,
        LinearMap.id_apply]
      exact iteratedSkewDeriv_descWord_affineCycleElem q m le_rfl
    | succ n ih =>
      rw [pow_succ' z (n + 1)]
      simp only [w₁, iteratedSkewDeriv_append, LinearMap.comp_apply, iteratedSkewDeriv_cons_apply,
        iteratedSkewDeriv_nil, LinearMap.id_apply, skewDeriv_mul, map_add]
      rw [iteratedSkewDeriv_mul_of_right_zero q (descWord m le_rfl) (fun j hj ↦
            hdj_pow j (mem_descWord_pos m le_rfl hj) (n + 1)),
          iteratedSkewDeriv_descWord_affineCycleElem q m le_rfl, Algebra.smul_mul_assoc, one_mul,
          hcol 0, Algebra.smul_mul_assoc, map_smul,
          iteratedSkewDeriv_mul_of_left_zero q (descWord m le_rfl)
            (fun j ↦ ∏ i : Fin (m + 1), q i j)
            (fun j hj ↦ ⟨hdj j (mem_descWord_pos m le_rfl hj), hcol j⟩),
          smul_smul, list_prod_descWord_eq, mul_comm (∏ i : Fin (m + 1), q i 0), htot, one_smul]
      have hih : iteratedSkewDeriv q (descWord m le_rfl) (skewDeriv q 0 (z ^ (n + 1))) =
          (((n + 1 : ℕ) : K) * c) • (z ^ n) := by
        simpa [w₁, iteratedSkewDeriv_append, iteratedSkewDeriv_cons_apply,
          iteratedSkewDeriv_nil] using ih
      rw [hih, Algebra.mul_smul_comm, ← pow_succ' z n, ← add_smul]
      congr 1; push_cast; ring
  let word : ℕ → List (Fin (m + 1)) := Nat.rec [] fun _ prev ↦ prev ++ w₁
  have hiter : ∀ n : ℕ, iteratedSkewDeriv q (word n) (z ^ n) =
      ((n.factorial : K) * c ^ n) • (1 : FreeAlgebra K (Fin (m + 1))) := fun n ↦ by
    induction n with
    | zero => simp [word]
    | succ n ih =>
      change iteratedSkewDeriv q (word n ++ w₁) (z ^ (n + 1)) = _
      rw [iteratedSkewDeriv_append, LinearMap.comp_apply, hDstep n, map_smul, ih, smul_smul]
      congr 1; rw [Nat.factorial_succ, Nat.cast_mul, pow_succ]; ring
  have hpow_ne : ∀ n : ℕ, NicholsAlgebra.mk q z ^ n ≠ 0 := fun n h0 ↦ by
    rw [← map_pow, NicholsAlgebra.mk_eq_zero_iff] at h0
    have hw0 := h0 (word n)
    rw [hiter n, map_smul, map_one, smul_eq_mul, mul_one] at hw0
    exact mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)) (pow_ne_zero n hc_ne) hw0
  have hz_hom : NicholsAlgebra.mk q z ∈ nicholsHomogeneousSubmodule q (m + 1) :=
    mk_mem_nicholsHomogeneousSubmodule q (affineCycleElem_mem_homogeneous q m le_rfl)
  have hpow_hom : ∀ n : ℕ, NicholsAlgebra.mk q z ^ n ∈
      nicholsHomogeneousSubmodule q ((m + 1) * n) := fun n ↦ by
    simpa [smul_eq_mul, mul_comm] using SetLike.pow_mem_graded n hz_hom
  have hli : LinearIndependent K (fun n : ℕ ↦ NicholsAlgebra.mk q z ^ n) := by
    rw [linearIndependent_iff_injective_finsuppLinearCombination, injective_iff_map_eq_zero]
    intro l hl; ext k; classical
    have hp := congrArg (nicholsHomogeneousProj q ((m + 1) * k)) hl
    simp only [Finsupp.linearCombination_apply, Finsupp.sum, map_sum, map_smul, map_zero] at hp
    by_cases hk : k ∈ l.support
    · rw [Finset.sum_eq_single k (fun n _ hnk ↦ by
          have hne_deg : (m + 1) * n ≠ (m + 1) * k := fun h ↦
            hnk (Nat.eq_of_mul_eq_mul_left (Nat.succ_pos m) h)
          rw [nicholsHomogeneousProj_def, GradedAlgebra.proj_apply,
            DirectSum.decompose_of_mem_ne _ (hpow_hom n) hne_deg, smul_zero])
        (fun h ↦ False.elim (h hk)), nicholsHomogeneousProj_def, GradedAlgebra.proj_apply,
        DirectSum.decompose_of_mem_same _ (hpow_hom k)] at hp
      exact (smul_eq_zero.mp hp).resolve_right (hpow_ne k)
    · exact Finsupp.notMem_support_iff.mp hk
  exact fun _ ↦ Module.Finite.not_linearIndependent_of_infinite _ hli

/-- Arbitrary-rank affine cycle diagonal obstruction inside a general braided vector space `V`. -/
theorem not_finite_braidedNicholsAlgebra_of_diagonal_prod_eq_one [CharZero K]
    {V I : Type*} [AddCommGroup V] [Module K V] [BraidedVectorSpace K V]
    [Fintype I] (i₀ : I) {v : I → V} (hli : LinearIndependent K v)
    (q : Matrix I I K) (hq : ∀ i j, q i j ≠ 0)
    (hbraid : ∀ i j, BraidedVectorSpace.braid (v i ⊗ₜ[K] v j) = q i j • (v j ⊗ₜ[K] v i))
    (hprod : ∏ i : I, ∏ j : I, q i j = 1)
    (hpair : ∀ j : I, j ≠ i₀ → q i₀ j * q j i₀ ≠ 1) :
    ¬ Module.Finite K (BraidedNicholsAlgebra K V) := by
  classical
  have hpos : 0 < Fintype.card I := Fintype.card_pos_iff.mpr ⟨i₀⟩
  obtain ⟨m, hm⟩ : ∃ m : ℕ, Fintype.card I = m + 1 := ⟨Fintype.card I - 1, by omega⟩
  let e₀ : Fin (m + 1) ≃ I := (Fintype.equivFinOfCardEq hm).symm
  let e : Fin (m + 1) ≃ I := (Equiv.swap (0 : Fin (m + 1)) (e₀.symm i₀)).trans e₀
  have he0 : e 0 = i₀ := by simp [e]
  let v' : Fin (m + 1) → V := v ∘ e
  let q' : Matrix (Fin (m + 1)) (Fin (m + 1)) K := Matrix.of fun i j ↦ q (e i) (e j)
  have hli' : LinearIndependent K v' := hli.comp e e.injective
  let S := Submodule.span K (Set.range v')
  let b : Module.Basis (Fin (m + 1)) K S := Module.Basis.span hli'
  have hq' : ∀ i j, q' i j ≠ 0 := fun i j ↦ hq (e i) (e j)
  let _ := BraidedVectorSpace.ofDiagonalSubmodule (V := V) S b q' hq'
  refine not_finite_of_injective_braided
    (isBraidedLinearMap_subtype_ofDiagonalSubmodule (V := V) S b q' hq' fun i j ↦ by
      rw [Module.Basis.coe_span_apply hli' i, Module.Basis.coe_span_apply hli' j]
      exact hbraid (e i) (e j))
    S.subtype_injective ?_
  rw [finite_braidedNicholsAlgebra_iff_finite_diagonal b q'
    (isDiagonalBraiding_ofDiagonalSubmodule (V := V) S b q' hq')]
  refine not_finite_diagonal_fin_of_prod_eq_one hq' ?_ ?_
  · calc
      ∏ i : Fin (m + 1), ∏ j : Fin (m + 1), q' i j
          = ∏ i : Fin (m + 1), ∏ j : I, q (e i) j := by
            refine Finset.prod_congr rfl fun i _ ↦ ?_
            exact Fintype.prod_equiv e _ (fun j ↦ q (e i) j) fun _ ↦ rfl
      _ = ∏ i : I, ∏ j : I, q i j :=
            Fintype.prod_equiv e _ (fun i ↦ ∏ j : I, q i j) fun _ ↦ rfl
      _ = 1 := hprod
  · intro j hj
    have hej : e j ≠ i₀ := by rw [← he0]; exact e.injective.ne hj
    simpa [q', he0] using hpair (e j) hej

end AffineCycleDiagonal

/-! ### 2. Common Eigenvectors and Induced YD Collapse Criteria -/

section InducedYDDiagonal

variable {K G W : Type*} [Field K] [Group G] [AddCommGroup W] [Module K W]

/-- Any finite list of pairwise commuting endomorphisms on a finite-dimensional nontrivial vector
space over an algebraically closed field admits a common nonzero eigenvector. -/
theorem exists_common_eigenvector_of_commute [IsAlgClosed K] [Module.Finite K W] [Nontrivial W]
    (l : List (Module.End K W)) (hcomm : ∀ f ∈ l, ∀ g ∈ l, f * g = g * f) :
    ∃ w : W, w ≠ 0 ∧ ∀ f ∈ l, ∃ lam : K, f w = lam • w := by
  suffices h : ∀ (n : ℕ) (U : Type _) [AddCommGroup U] [Module K U] [Module.Finite K U]
      [Nontrivial U] (l : List (Module.End K U)), l.length = n →
      (∀ f ∈ l, ∀ g ∈ l, f * g = g * f) →
      ∃ w : U, w ≠ 0 ∧ ∀ f ∈ l, ∃ lam : K, f w = lam • w from
    h l.length W l rfl hcomm
  intro n
  induction n with
  | zero =>
    intro U _ _ _ _ l hlen _
    rcases List.eq_nil_of_length_eq_zero hlen with rfl
    obtain ⟨w, hw⟩ := exists_ne (0 : U)
    exact ⟨w, hw, fun _ hf ↦ False.elim (List.not_mem_nil hf)⟩
  | succ n ih =>
    intro U _ _ _ _ l hlen hcomm
    rcases l with _ | ⟨f, fs⟩
    · simp at hlen
    · obtain ⟨μ, hμ⟩ := Module.End.exists_eigenvalue f
      let E : Submodule K U := Module.End.eigenspace f μ
      have _ : Nontrivial E := Submodule.nontrivial_iff_ne_bot.mpr hμ
      have hE_stab : ∀ g ∈ fs, ∀ x ∈ E, g x ∈ E := fun g hg x hx ↦ by
        rw [Module.End.mem_eigenspace_iff] at hx ⊢
        have hfg := hcomm f (List.mem_cons_self ..) g (List.mem_cons_of_mem f hg)
        have h1 : f (g x) = g (f x) := LinearMap.congr_fun hfg x
        rw [h1, hx, map_smul]
      let fsE : List (Module.End K E) := fs.attach.map fun ⟨g, hg⟩ ↦ g.restrict (hE_stab g hg)
      have hlenE : fsE.length = n := by
        simp only [fsE, List.length_map, List.length_attach]
        exact Nat.succ.inj hlen
      have hcommE : ∀ a ∈ fsE, ∀ b ∈ fsE, a * b = b * a := by
        intro a ha b hb
        rcases List.mem_map.mp ha with ⟨⟨g₁, hg₁⟩, _, rfl⟩
        rcases List.mem_map.mp hb with ⟨⟨g₂, hg₂⟩, _, rfl⟩
        ext x
        exact LinearMap.congr_fun
          (hcomm g₁ (List.mem_cons_of_mem f hg₁) g₂ (List.mem_cons_of_mem f hg₂)) x.1
      obtain ⟨w, hw0, hw_eig⟩ := ih E fsE hlenE hcommE
      refine ⟨w.1, fun h0 ↦ hw0 (Subtype.ext h0), fun g hg ↦ ?_⟩
      rcases List.mem_cons.mp hg with rfl | hg'
      · exact ⟨μ, Module.End.mem_eigenspace_iff.mp w.2⟩
      · obtain ⟨lam, hlam⟩ := hw_eig (g.restrict (hE_stab g hg'))
          (List.mem_map.mpr ⟨⟨g, hg'⟩, List.mem_attach _ _, rfl⟩)
        exact ⟨lam, congrArg Subtype.val hlam⟩

/-- Nonzero vectors in pairwise distinct weight spaces of an induced YD module are linearly
independent over `K`. -/
theorem linearIndependent_of_distinct_weights {g : G}
    {ρ : Subgroup.centralizer ({g} : Set G) →* (W ≃ₗ[K] W)} {I : Type*}
    {v : I → InducedYDModule K G g ρ} {wt : I → G}
    (hwt : ∀ i, v i ∈ TauCeti.Comodule.weightSpace K G _ (wt i))
    (hne : ∀ i, v i ≠ 0) (hinj : Function.Injective wt) :
    LinearIndependent K v := by
  classical
  rw [linearIndependent_iff']
  intro s c hsum i hi
  have hp := congrArg (TauCeti.Comodule.weightProj K G _ (wt i)) hsum
  simp only [map_sum, map_smul, map_zero] at hp
  rw [Finset.sum_eq_single i (fun j _ hji ↦ by
        rw [TauCeti.Comodule.weightProj_of_mem_of_ne (hinj.ne hji.symm) (hwt j), smul_zero])
      (fun habs ↦ absurd hi habs),
    TauCeti.Comodule.weightProj_of_mem (hwt i)] at hp
  exact (smul_eq_zero.mp hp).resolve_right (hne i)

/-- Convenience lemma: scalar action on `InducedYDModule.single ρ ⟨g, _⟩ w` by a centralizer
element `c ∈ C_G(g)`. -/
lemma single_one_smul_single_self {g : G}
    {ρ : Subgroup.centralizer ({g} : Set G) →* (W ≃ₗ[K] W)}
    (c : Subgroup.centralizer ({g} : Set G)) (w : W) :
    MonoidAlgebra.single (c : G) (1 : K) •
        InducedYDModule.single ρ ⟨g, self_mem_conjClass g⟩ w =
      InducedYDModule.single ρ ⟨g, self_mem_conjClass g⟩ (ρ c w) := by
  have hcomm : conjAct (c : G) g = g :=
    (conjAct_eq_self_iff_commute c.1 g).mpr (Subgroup.mem_centralizer_iff.mp c.2 g rfl).symm
  rw [InducedYDModule.single_one_smul_single,
    show (⟨conjAct c.1 g, conjAct_mem_conjClass c.1 (self_mem_conjClass g)⟩ : conjClass G g) =
      ⟨g, self_mem_conjClass g⟩ from Subtype.ext hcomm,
    show conjActionCocycle g c.1 ⟨g, self_mem_conjClass g⟩ = c from Subtype.ext (by
      simp [hcomm])]

/-- If `g ≠ 1` has finite order and is real in `G`, and `ρ(g)` has an eigenvalue `lam ≠ -1`,
then `BraidedNicholsAlgebra K (InducedYDModule K G g ρ)` is infinite-dimensional over `K`. -/
theorem not_finite_inducedYD_of_eigenvalue_ne_neg_one_of_real [CharZero K]
    {g : G} (_hg1 : g ≠ 1) (hfinG : IsOfFinOrder g) (hreal : ∃ t : G, conjAct t g = g⁻¹)
    (ρ : Subgroup.centralizer ({g} : Set G) →* (W ≃ₗ[K] W))
    {w : W} (hw0 : w ≠ 0) {lam : K}
    (hw : ρ ⟨g, Subgroup.mem_centralizer_iff.mpr fun _ hm ↦ by rw [Set.mem_singleton_iff.mp hm]⟩ w =
      lam • w)
    (hlam_neg : lam ≠ -1) :
    ¬ Module.Finite K (BraidedNicholsAlgebra K (InducedYDModule K G g ρ)) := by
  let x₀ : conjClass G g := ⟨g, self_mem_conjClass g⟩
  let gC : Subgroup.centralizer ({g} : Set G) :=
    ⟨g, Subgroup.mem_centralizer_iff.mpr fun _ hm ↦ by rw [Set.mem_singleton_iff.mp hm]⟩
  have hpow : ∀ n : ℕ, ρ (gC ^ n) w = lam ^ n • w := fun n ↦ by
    induction n with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', map_mul, mul_apply_eq_comp, ih, map_smul, hw, smul_smul, ← pow_succ]
  have hord_pos : 0 < orderOf g := hfinG.orderOf_pos
  have hlam_ord : lam ^ orderOf g = 1 := sub_eq_zero.mp ((smul_eq_zero.mp (by
    rw [sub_smul, ← hpow, show gC ^ orderOf g = 1 from Subtype.ext (by simp [gC,
      pow_orderOf_eq_one]), map_one, one_smul]; exact sub_self w)).resolve_right hw0)
  have hlam0 : lam ≠ 0 := fun h0 ↦ zero_ne_one (by
    rwa [h0, zero_pow (Nat.ne_of_gt hord_pos)] at hlam_ord)
  let v₀ : InducedYDModule K G g ρ := InducedYDModule.single ρ x₀ w
  have hv₀_wt : v₀ ∈ TauCeti.Comodule.weightSpace K G _ g :=
    InducedYDModule.single_mem_weightSpace x₀ w
  have hv₀_ne : v₀ ≠ 0 := fun h0 ↦
    hw0 (RackModuleBraidedSpace.lsingle_injective x₀ (h0.trans (map_zero _).symm))
  have hgv₀ : MonoidAlgebra.single g (1 : K) • v₀ = lam • v₀ := by
    have h1 := single_one_smul_single_self (ρ := ρ) gC w
    rw [hw] at h1
    exact h1.trans ((InducedYDModule.lsingle ρ x₀).map_smul lam w)
  by_cases hlam1 : lam = 1
  · exact not_finite_braidedNicholsAlgebra_of_braid_self_eq_self hv₀_ne (by
      rw [InducedYDModule.braid_eq_ydBraid, ydBraid_tmul_of_mem_weightSpace hv₀_wt, hgv₀,
        hlam1, one_smul])
  · have hsq_ne : lam ^ 2 ≠ 1 := fun hsq ↦ by
      rcases sq_eq_one_iff.mp hsq with h1 | h2
      · exact hlam1 h1
      · exact hlam_neg h2
    have hginv_ne : g ≠ g⁻¹ := fun heq ↦ by
      have hg2 : g ^ 2 = 1 := by rw [sq]; exact mul_eq_one_iff_eq_inv.mpr heq
      have hlam2 : lam ^ 2 = 1 := sub_eq_zero.mp ((smul_eq_zero.mp (by
        rw [sub_smul, ← hpow 2, show gC ^ 2 = 1 from Subtype.ext (by simpa [gC] using hg2),
          map_one, one_smul]; exact sub_self w)).resolve_right hw0)
      exact hsq_ne hlam2
    obtain ⟨t, ht⟩ := hreal
    let v₁ : InducedYDModule K G g ρ := MonoidAlgebra.single t (1 : K) • v₀
    have hv₁_wt : v₁ ∈ TauCeti.Comodule.weightSpace K G _ g⁻¹ := by
      have h := ydAct_mem_weightSpace t g hv₀_wt; rwa [ht] at h
    have hv₁_ne : v₁ ≠ 0 := fun h0 ↦ hv₀_ne ((ydActEquiv K G _ t).injective (by simpa using h0))
    have hli : LinearIndependent K ![v₀, v₁] :=
      linearIndependent_of_distinct_weights (wt := ![g, g⁻¹])
        (fun i ↦ by fin_cases i <;> assumption)
        (fun i ↦ by fin_cases i <;> assumption)
        (fun i j hij ↦ by
          fin_cases i <;> fin_cases j <;> simp_all [hginv_ne.symm])
    have hmul_smul : ∀ (a b : G) (v : InducedYDModule K G g ρ),
        MonoidAlgebra.single a (1 : K) • (MonoidAlgebra.single b (1 : K) • v) =
          MonoidAlgebra.single (a * b) (1 : K) • v := fun a b v ↦ by
      rw [← mul_smul, MonoidAlgebra.single_mul_single, one_mul]
    have hginv_v₀ : MonoidAlgebra.single g⁻¹ (1 : K) • v₀ = lam⁻¹ • v₀ :=
      (ydActEquiv K G _ g).injective (by
        rw [ydActEquiv_apply, ydActEquiv_apply, hmul_smul, mul_inv_cancel,
          single_one_one_smul, single_one_smul_smul, hgv₀, smul_smul, inv_mul_cancel₀ hlam0,
          one_smul])
    have hginv_t : g⁻¹ * t = t * g := by rw [← ht, conjAct_apply, inv_mul_cancel_right]
    have hg_t : g * t = t * g⁻¹ := by
      have h1 : t * (g⁻¹ * t⁻¹) = g := by
        simpa [conjAct_apply, mul_assoc] using congrArg Inv.inv ht
      calc g * t = (t * (g⁻¹ * t⁻¹)) * t := by rw [h1]
        _ = t * g⁻¹ := by group
    have hbr : ∀ {a : G} {u w' : InducedYDModule K G g ρ} {r : K},
        u ∈ TauCeti.Comodule.weightSpace K G _ a → MonoidAlgebra.single a (1 : K) • w' = r • w' →
        BraidedVectorSpace.braid (u ⊗ₜ[K] w') = r • (w' ⊗ₜ[K] u) := fun hu hw' ↦ by
      rw [InducedYDModule.braid_eq_ydBraid, ydBraid_tmul_of_mem_weightSpace hu, hw',
        TensorProduct.smul_tmul']
    exact not_finite_braidedNicholsAlgebra_of_cartanA11_ne_sq_one
      (q₀₀ := lam) (q₀₁ := lam⁻¹) (q₁₀ := lam⁻¹) hli hsq_ne (by field_simp [hlam0])
      (hbr hv₀_wt hgv₀)
      (hbr hv₁_wt (by rw [hmul_smul, hginv_t, ← hmul_smul, hgv₀, single_one_smul_smul]))
      (hbr hv₀_wt (by rw [hmul_smul, hg_t, ← hmul_smul, hginv_v₀, single_one_smul_smul]))
      (hbr hv₁_wt hginv_v₀)

/-- General conjugate-family diagonal collapse for `InducedYDModule K G g ρ`: given a finite
family `t : I → G` with pairwise distinct conjugates `conjAct (t i) g`, if `v₀ = single g w` is a
simultaneous eigenvector of all `conjAct ((t j)⁻¹ * t i) g` with matrix `q` satisfying the affine
cycle criterion, then `BraidedNicholsAlgebra K (InducedYDModule K G g ρ)` is infinite-dimensional.
-/
theorem not_finite_inducedYD_of_conj_family [CharZero K]
    {g : G} (ρ : Subgroup.centralizer ({g} : Set G) →* (W ≃ₗ[K] W))
    {I : Type*} [Fintype I] (i₀ : I) (t : I → G)
    (hinj : Function.Injective (fun i ↦ conjAct (t i) g))
    {w : W} (hw0 : w ≠ 0) (q : Matrix I I K) (hq : ∀ i j, q i j ≠ 0)
    (hact : ∀ i j, MonoidAlgebra.single (conjAct ((t j)⁻¹ * t i) g) (1 : K) •
        InducedYDModule.single ρ ⟨g, self_mem_conjClass g⟩ w =
      q i j • InducedYDModule.single ρ ⟨g, self_mem_conjClass g⟩ w)
    (hprod : ∏ i : I, ∏ j : I, q i j = 1)
    (hpair : ∀ j : I, j ≠ i₀ → q i₀ j * q j i₀ ≠ 1) :
    ¬ Module.Finite K (BraidedNicholsAlgebra K (InducedYDModule K G g ρ)) := by
  let x₀ : conjClass G g := ⟨g, self_mem_conjClass g⟩
  let v₀ : InducedYDModule K G g ρ := InducedYDModule.single ρ x₀ w
  have hv₀_wt : v₀ ∈ TauCeti.Comodule.weightSpace K G _ g :=
    InducedYDModule.single_mem_weightSpace x₀ w
  have hv₀_ne : v₀ ≠ 0 := fun h0 ↦
    hw0 (RackModuleBraidedSpace.lsingle_injective x₀ (h0.trans (map_zero _).symm))
  let v : I → InducedYDModule K G g ρ := fun i ↦ MonoidAlgebra.single (t i) (1 : K) • v₀
  have hv_wt : ∀ i, v i ∈ TauCeti.Comodule.weightSpace K G _ (conjAct (t i) g) := fun i ↦
    ydAct_mem_weightSpace (t i) g hv₀_wt
  have hv_ne : ∀ i, v i ≠ 0 := fun i h0 ↦
    hv₀_ne ((ydActEquiv K G _ (t i)).injective (by simpa [v] using h0))
  have hli : LinearIndependent K v := linearIndependent_of_distinct_weights hv_wt hv_ne hinj
  have hmul_smul : ∀ (a b : G) (u : InducedYDModule K G g ρ),
      MonoidAlgebra.single a (1 : K) • (MonoidAlgebra.single b (1 : K) • u) =
        MonoidAlgebra.single (a * b) (1 : K) • u := fun a b u ↦ by
    rw [← mul_smul, MonoidAlgebra.single_mul_single, one_mul]
  have hbraid : ∀ i j, BraidedVectorSpace.braid (v i ⊗ₜ[K] v j) = q i j • (v j ⊗ₜ[K] v i) := by
    intro i j
    rw [InducedYDModule.braid_eq_ydBraid, ydBraid_tmul_of_mem_weightSpace (hv_wt i)]
    have hconj_mul : conjAct (t i) g * t j = t j * conjAct ((t j)⁻¹ * t i) g := by
      simp only [conjAct_apply]; group
    have hsmul : MonoidAlgebra.single (conjAct (t i) g) (1 : K) • v j = q i j • v j := by
      dsimp only [v]
      rw [hmul_smul, hconj_mul, ← hmul_smul, hact i j, single_one_smul_smul]
    rw [hsmul, TensorProduct.smul_tmul']
  exact not_finite_braidedNicholsAlgebra_of_diagonal_prod_eq_one i₀ hli q hq hbraid hprod hpair

/-- Klein-4 triple collapse (handles all even-order elements with `4 ∤ ord(σ)`): if `σ = σ₂ * τ`
is real of finite order with `σ₂ ^ 2 = 1`, `Odd (orderOf τ)`, and `g` cycles a commuting Klein-4
triple `σ₂ → σ₂' → σ₂'' → σ₂` while commuting with `τ`, then `M_G(σ, ρ)` has infinite-dimensional
Nichols algebra. -/
theorem not_finite_inducedYD_of_klein4_triple [CharZero K] [IsAlgClosed K]
    [Module.Finite K W] [Nontrivial W]
    {σ σ₂ σ₂' σ₂'' τ g : G} (hσ1 : σ ≠ 1) (hfinσ : IsOfFinOrder σ)
    (hreal : ∃ t : G, conjAct t σ = σ⁻¹)
    (hfac : σ = σ₂ * τ) (hinv₂ : σ₂ ^ 2 = 1) (hoddτ : Odd (orderOf τ))
    (hprod₂ : σ₂ * σ₂' = σ₂'')
    (hne01 : σ₂ ≠ σ₂') (hne02 : σ₂ ≠ σ₂'') (hne12 : σ₂' ≠ σ₂'')
    (hc01 : Commute σ₂ σ₂') (hc0τ : Commute σ₂ τ) (hc1τ : Commute σ₂' τ)
    (hg0 : conjAct g σ₂ = σ₂') (hg1 : conjAct g σ₂' = σ₂'') (hg2 : conjAct g σ₂'' = σ₂)
    (hgτ : Commute g τ)
    (ρ : Subgroup.centralizer ({σ} : Set G) →* (W ≃ₗ[K] W)) :
    ¬ Module.Finite K (BraidedNicholsAlgebra K (InducedYDModule K G σ ρ)) := by
  have hc02 : Commute σ₂ σ₂'' := by rw [← hprod₂]; exact (Commute.refl σ₂).mul_right hc01
  have hc12 : Commute σ₂' σ₂'' := by rw [← hprod₂]; exact hc01.symm.mul_right (Commute.refl σ₂')
  have hc2τ : Commute σ₂'' τ := by rw [← hprod₂]; exact hc0τ.mul_left hc1τ
  have hmem : ∀ a : G, Commute a σ₂ → Commute a τ → a ∈ Subgroup.centralizer ({σ} : Set G) :=
    fun a h1 h2 ↦ Subgroup.mem_centralizer_iff.mpr fun _ hm ↦ by
      rw [Set.mem_singleton_iff.mp hm, hfac]; exact (h1.mul_right h2).symm
  let c₀ : Subgroup.centralizer ({σ} : Set G) := ⟨σ₂, hmem σ₂ (Commute.refl _) hc0τ⟩
  let c₁ : Subgroup.centralizer ({σ} : Set G) := ⟨σ₂', hmem σ₂' hc01.symm hc1τ⟩
  let c₂ : Subgroup.centralizer ({σ} : Set G) := ⟨σ₂'', hmem σ₂'' hc02.symm hc2τ⟩
  let cτ : Subgroup.centralizer ({σ} : Set G) := ⟨τ, hmem τ hc0τ.symm (Commute.refl _)⟩
  let ops : List (Module.End K W) :=
    [(ρ c₀).toLinearMap, (ρ c₁).toLinearMap, (ρ c₂).toLinearMap, (ρ cτ).toLinearMap]
  have hcomm_sub : ∀ a b : Subgroup.centralizer ({σ} : Set G),
      Commute (a : G) (b : G) → (ρ a).toLinearMap * (ρ b).toLinearMap =
        (ρ b).toLinearMap * (ρ a).toLinearMap := fun a b hab ↦ by
    ext x
    change ρ a (ρ b x) = ρ b (ρ a x)
    have hmul : a * b = b * a := Subtype.ext hab
    simpa [map_mul] using congrArg (fun u ↦ ρ u x) hmul
  have hops_comm : ∀ f ∈ ops, ∀ h ∈ ops, f * h = h * f := by
    intro f hf h hh
    simp only [ops, List.mem_cons, List.not_mem_nil, or_false] at hf hh
    rcases hf with rfl | rfl | rfl | rfl <;> rcases hh with rfl | rfl | rfl | rfl <;>
      first
      | rfl
      | exact hcomm_sub _ _ hc01
      | exact hcomm_sub _ _ hc01.symm
      | exact hcomm_sub _ _ hc02
      | exact hcomm_sub _ _ hc02.symm
      | exact hcomm_sub _ _ hc12
      | exact hcomm_sub _ _ hc12.symm
      | exact hcomm_sub _ _ hc0τ
      | exact hcomm_sub _ _ hc0τ.symm
      | exact hcomm_sub _ _ hc1τ
      | exact hcomm_sub _ _ hc1τ.symm
      | exact hcomm_sub _ _ hc2τ
      | exact hcomm_sub _ _ hc2τ.symm
  obtain ⟨w, hw0, hweig⟩ := exists_common_eigenvector_of_commute ops hops_comm
  obtain ⟨ε₀, hε₀⟩ := hweig (ρ c₀).toLinearMap (by simp [ops])
  obtain ⟨ε₁, hε₁⟩ := hweig (ρ c₁).toLinearMap (by simp [ops])
  obtain ⟨ε₂, hε₂⟩ := hweig (ρ c₂).toLinearMap (by simp [ops])
  obtain ⟨μ, hμ⟩ := hweig (ρ cτ).toLinearMap (by simp [ops])
  change ρ c₀ w = ε₀ • w at hε₀
  change ρ c₁ w = ε₁ • w at hε₁
  change ρ c₂ w = ε₂ • w at hε₂
  change ρ cτ w = μ • w at hμ
  have hσC : (⟨σ, Subgroup.mem_centralizer_iff.mpr fun _ hm ↦ by
      rw [Set.mem_singleton_iff.mp hm]⟩ : Subgroup.centralizer ({σ} : Set G)) = c₀ * cτ :=
    Subtype.ext hfac
  have hσw : ρ ⟨σ, Subgroup.mem_centralizer_iff.mpr fun _ hm ↦ by
      rw [Set.mem_singleton_iff.mp hm]⟩ w = (ε₀ * μ) • w := by
    rw [hσC, map_mul, mul_apply_eq_comp, hμ, map_smul, hε₀, smul_smul, mul_comm]
  by_cases hneg : ε₀ * μ = -1
  · have hε₀_sq : ε₀ ^ 2 = 1 := by
      have h1 : ρ (c₀ ^ 2) w = w := by
        rw [show c₀ ^ 2 = 1 from Subtype.ext (by simpa [c₀] using hinv₂), map_one]; rfl
      rw [sq, map_mul, mul_apply_eq_comp, hε₀, map_smul, hε₀, smul_smul, ← sq] at h1
      exact sub_eq_zero.mp
        ((smul_eq_zero.mp (by rw [sub_smul, h1, one_smul, sub_self])).resolve_right hw0)
    have hμ_pow : ∀ k : ℕ, ρ (cτ ^ k) w = μ ^ k • w := fun k ↦ by
      induction k with
      | zero => simp
      | succ k ih =>
        rw [pow_succ', map_mul, mul_apply_eq_comp, ih, map_smul, hμ, smul_smul, ← pow_succ]
    have hμ_ord : μ ^ orderOf τ = 1 := by
      have h1 := hμ_pow (orderOf τ)
      rw [show cτ ^ orderOf τ = 1 from Subtype.ext (by simp [cτ, pow_orderOf_eq_one]),
        map_one] at h1
      change w = μ ^ orderOf τ • w at h1
      exact sub_eq_zero.mp ((smul_eq_zero.mp (by
        rw [sub_smul, ← h1, one_smul, sub_self])).resolve_right hw0)
    have hε₀_eq : ε₀ = -1 := by
      rcases hoddτ with ⟨k, hk⟩
      have h1 := congrArg (· ^ (2 * k + 1)) hneg
      rw [mul_pow, ← hk, hμ_ord, mul_one, hk, pow_succ, pow_mul, hε₀_sq, one_pow, one_mul] at h1
      have hneg_odd : (-1 : K) ^ (2 * k + 1) = -1 := by
        rw [pow_succ, pow_mul]; norm_num
      exact h1.trans hneg_odd
    have hμ_eq : μ = 1 := by
      rw [hε₀_eq] at hneg; linear_combination -hneg
    have hε_prod : ε₀ * ε₁ = ε₂ := by
      have hc01 : c₀ * c₁ = c₂ := Subtype.ext hprod₂
      have h1 : ρ c₂ w = (ε₀ * ε₁) • w := by
        rw [← hc01, map_mul, mul_apply_eq_comp, hε₁, map_smul, hε₀, smul_smul, mul_comm]
      rw [hε₂] at h1
      exact sub_eq_zero.mp ((smul_eq_zero.mp (by
        rw [sub_smul, ← h1, sub_self])).resolve_right hw0)
    have hε₁_sq : ε₁ ^ 2 = 1 := by
      have hinv₁ : σ₂' ^ 2 = 1 := by
        rw [← hg0, sq, ← conjAct_mul_right, ← sq, hinv₂, conjAct_one_right]
      have h1 : ρ (c₁ ^ 2) w = w := by
        rw [show c₁ ^ 2 = 1 from Subtype.ext (by simpa [c₁] using hinv₁), map_one]; rfl
      rw [sq, map_mul, mul_apply_eq_comp, hε₁, map_smul, hε₁, smul_smul, ← sq] at h1
      exact sub_eq_zero.mp
        ((smul_eq_zero.mp (by rw [sub_smul, h1, one_smul, sub_self])).resolve_right hw0)
    have hε₁₂ : ε₁ * ε₂ = -1 := by
      rw [← hε_prod, hε₀_eq]
      calc ε₁ * (-1 * ε₁) = -(ε₁ ^ 2) := by ring
        _ = -1 := by rw [hε₁_sq]
    have hε₁_ne : ε₁ ≠ 0 := fun h0 ↦ by simp [h0] at hε₁₂
    have hε₂_ne : ε₂ ≠ 0 := fun h0 ↦ by simp [h0] at hε₁₂
    have hgt : conjAct g τ = τ := (conjAct_eq_self_iff_commute g τ).mpr hgτ
    have hginv_τ : conjAct g⁻¹ τ = τ := (conjAct_eq_self_iff_commute g⁻¹ τ).mpr hgτ.inv_left
    have hginv0 : conjAct g⁻¹ σ₂ = σ₂'' := by
      rw [← hg2, conjAct_inv_cancel]
    have hginv2 : conjAct g⁻¹ σ₂'' = σ₂' := by
      rw [← hg1, conjAct_inv_cancel]
    have hginv1 : conjAct g⁻¹ σ₂' = σ₂ := by
      rw [← hg0, conjAct_inv_cancel]
    let t : Fin 3 → G := ![1, g, g ^ 2]
    have hconj_t : ∀ i : Fin 3, conjAct (t i) σ =
        match i with
        | 0 => σ₂ * τ
        | 1 => σ₂' * τ
        | 2 => σ₂'' * τ := by
      intro i; fin_cases i
      · simp [t, hfac]
      · simp [t, hfac, conjAct_mul_right, hg0, hgt]
      · simp [t, hfac, sq, conjAct_mul_left, conjAct_mul_right, hg0, hg1, hgt]
    have hinj : Function.Injective (fun i : Fin 3 ↦ conjAct (t i) σ) := by
      intro i j hij
      fin_cases i <;> fin_cases j <;> simp only [hconj_t] at hij ⊢
      · exact absurd (mul_right_cancel hij) hne01
      · exact absurd (mul_right_cancel hij) hne02
      · exact absurd (mul_right_cancel hij).symm hne01
      · exact absurd (mul_right_cancel hij) hne12
      · exact absurd (mul_right_cancel hij).symm hne02
      · exact absurd (mul_right_cancel hij).symm hne12
    let q : Matrix (Fin 3) (Fin 3) K := Matrix.of fun i j ↦
      if i = j then (-1 : K) else if (i.1 + 3 - j.1) % 3 = 1 then ε₁ else ε₂
    have hq_ne : ∀ i j : Fin 3, q i j ≠ 0 := by
      intro i j
      fin_cases i <;> fin_cases j <;> simp [q, hε₁_ne, hε₂_ne]
    have hact_c : ∀ (c : Subgroup.centralizer ({σ} : Set G)) (r : K),
        ρ c w = r • w →
        MonoidAlgebra.single (c : G) (1 : K) •
            InducedYDModule.single ρ ⟨σ, self_mem_conjClass σ⟩ w =
          r • InducedYDModule.single ρ ⟨σ, self_mem_conjClass σ⟩ w := fun c r hr ↦ by
      rw [single_one_smul_single_self, hr]; exact (InducedYDModule.lsingle ρ _).map_smul r w
    have hact0 : MonoidAlgebra.single (σ₂ * τ) (1 : K) •
        InducedYDModule.single ρ ⟨σ, self_mem_conjClass σ⟩ w =
        (-1 : K) • InducedYDModule.single ρ ⟨σ, self_mem_conjClass σ⟩ w := by
      simpa [c₀, cτ] using hact_c (c₀ * cτ) (-1) (by
        rw [map_mul, mul_apply_eq_comp, hμ, hμ_eq, one_smul, hε₀, hε₀_eq])
    have hact1 : MonoidAlgebra.single (σ₂' * τ) (1 : K) •
        InducedYDModule.single ρ ⟨σ, self_mem_conjClass σ⟩ w =
        ε₁ • InducedYDModule.single ρ ⟨σ, self_mem_conjClass σ⟩ w := by
      simpa [c₁, cτ] using hact_c (c₁ * cτ) ε₁ (by
        rw [map_mul, mul_apply_eq_comp, hμ, hμ_eq, one_smul, hε₁])
    have hact2 : MonoidAlgebra.single (σ₂'' * τ) (1 : K) •
        InducedYDModule.single ρ ⟨σ, self_mem_conjClass σ⟩ w =
        ε₂ • InducedYDModule.single ρ ⟨σ, self_mem_conjClass σ⟩ w := by
      simpa [c₂, cτ] using hact_c (c₂ * cτ) ε₂ (by
        rw [map_mul, mul_apply_eq_comp, hμ, hμ_eq, one_smul, hε₂])
    have hconj_diff : ∀ i j : Fin 3, conjAct ((t j)⁻¹ * t i) σ =
        if i = j then σ₂ * τ else if (i.1 + 3 - j.1) % 3 = 1 then σ₂' * τ else σ₂'' * τ := by
      intro i j
      fin_cases i <;> fin_cases j <;>
        simp [t, hfac, sq, conjAct_mul_left, conjAct_mul_right, hg0, hg1, hgt,
          hginv0, hginv2, hginv_τ]
    have hact : ∀ i j : Fin 3,
        MonoidAlgebra.single (conjAct ((t j)⁻¹ * t i) σ) (1 : K) •
            InducedYDModule.single ρ ⟨σ, self_mem_conjClass σ⟩ w =
          q i j • InducedYDModule.single ρ ⟨σ, self_mem_conjClass σ⟩ w := by
      intro i j
      rw [hconj_diff i j]
      fin_cases i <;> fin_cases j <;> simp [q, hact0, hact1, hact2]
    refine not_finite_inducedYD_of_conj_family ρ (0 : Fin 3) t hinj hw0 q hq_ne hact ?_ ?_
    · rw [Fin.prod_univ_three]
      simp only [Fin.prod_univ_three, q, Matrix.of_apply]
      norm_num
      calc -(ε₂ * ε₁ * (ε₁ * ε₂) * (ε₂ * ε₁))
          = -(ε₁ * ε₂) ^ 3 := by ring
        _ = -((-1 : K) ^ 3) := by rw [hε₁₂]
        _ = 1 := by norm_num
    · intro j hj
      fin_cases j
      · exact absurd rfl hj
      · simp only [q, Matrix.of_apply]; norm_num; rw [mul_comm, hε₁₂]; norm_num
      · simp only [q, Matrix.of_apply]; norm_num; rw [hε₁₂]; norm_num
  · exact not_finite_inducedYD_of_eigenvalue_ne_neg_one_of_real hσ1 hfinσ hreal ρ hw0 hσw hneg

/-- Odd-order power-`4` conjugate collapse: if `σ` has odd finite order, `conjAct t σ = σ ^ 4`,
and `ρ(σ)` has an eigenvalue `lam` of order `d = orderOf lam` with `¬ (3 ∣ d ∧ ¬ 9 ∣ d)`, then
`BraidedNicholsAlgebra K (InducedYDModule K G σ ρ)` is infinite-dimensional over `K`. -/
theorem not_finite_inducedYD_of_odd_pow4_conj [CharZero K]
    {σ t : G} (hodd : Odd (orderOf σ)) (ht : conjAct t σ = σ ^ 4)
    (ρ : Subgroup.centralizer ({σ} : Set G) →* (W ≃ₗ[K] W))
    {w : W} (hw0 : w ≠ 0) {lam : K}
    (hw : ρ ⟨σ, Subgroup.mem_centralizer_iff.mpr fun _ hm ↦ by rw [Set.mem_singleton_iff.mp hm]⟩ w =
      lam • w)
    (hd_case : ¬ (3 ∣ orderOf lam ∧ ¬ 9 ∣ orderOf lam)) :
    ¬ Module.Finite K (BraidedNicholsAlgebra K (InducedYDModule K G σ ρ)) := by
  let x₀ : conjClass G σ := ⟨σ, self_mem_conjClass σ⟩
  let σC : Subgroup.centralizer ({σ} : Set G) :=
    ⟨σ, Subgroup.mem_centralizer_iff.mpr fun _ hm ↦ by rw [Set.mem_singleton_iff.mp hm]⟩
  have hpow : ∀ n : ℕ, ρ (σC ^ n) w = lam ^ n • w := fun n ↦ by
    induction n with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', map_mul, mul_apply_eq_comp, ih, map_smul, hw, smul_smul, ← pow_succ]
  have hN_pos : 0 < orderOf σ := by
    rcases hodd with ⟨k, hk⟩; omega
  have hlam_N : lam ^ orderOf σ = 1 := sub_eq_zero.mp ((smul_eq_zero.mp (by
    rw [sub_smul, ← hpow, show σC ^ orderOf σ = 1 from Subtype.ext (by simp [σC,
      pow_orderOf_eq_one]), map_one, one_smul]; exact sub_self w)).resolve_right hw0)
  have hlam0 : lam ≠ 0 := fun h0 ↦ zero_ne_one (by
    rwa [h0, zero_pow (Nat.ne_of_gt hN_pos)] at hlam_N)
  let v₀ : InducedYDModule K G σ ρ := InducedYDModule.single ρ x₀ w
  have hv₀_wt : v₀ ∈ TauCeti.Comodule.weightSpace K G _ σ :=
    InducedYDModule.single_mem_weightSpace x₀ w
  have hv₀_ne : v₀ ≠ 0 := fun h0 ↦
    hw0 (RackModuleBraidedSpace.lsingle_injective x₀ (h0.trans (map_zero _).symm))
  have hσ_pow_v₀ : ∀ n : ℕ, MonoidAlgebra.single (σ ^ n) (1 : K) • v₀ = lam ^ n • v₀ := fun n ↦ by
    have h1 := single_one_smul_single_self (ρ := ρ) (σC ^ n) w
    simp only [Subgroup.coe_pow, σC, hpow n] at h1
    simpa [v₀, x₀] using h1.trans ((InducedYDModule.lsingle ρ x₀).map_smul (lam ^ n) w)
  by_cases hlam1 : lam = 1
  · exact not_finite_braidedNicholsAlgebra_of_braid_self_eq_self hv₀_ne (by
      rw [InducedYDModule.braid_eq_ydBraid, ydBraid_tmul_of_mem_weightSpace hv₀_wt]
      have h1 : MonoidAlgebra.single σ (1 : K) • v₀ = v₀ := by
        simpa [hlam1] using hσ_pow_v₀ 1
      rw [h1])
  · set d := orderOf lam
    have hd_dvd_N : d ∣ orderOf σ := orderOf_dvd_of_pow_eq_one hlam_N
    have hd_odd : Odd d := hodd.of_dvd_nat hd_dvd_N
    have hd_ne1 : d ≠ 1 := fun h1 ↦ hlam1 (orderOf_eq_one_iff.mp h1)
    have hd_ne3 : d ≠ 3 := fun h3 ↦ hd_case ⟨by omega, by omega⟩
    have hd_ge5 : 5 ≤ d := by rcases hd_odd with ⟨k, hk⟩; omega
    have _ : NeZero d := ⟨by omega⟩
    have _ : NeZero (orderOf σ) := ⟨Nat.ne_of_gt hN_pos⟩
    have hcop4 : Nat.Coprime 4 d := by
      have h2 : Nat.Coprime 2 d := Nat.prime_two.coprime_iff_not_dvd.mpr (by
        rcases hd_odd with ⟨k, hk⟩; omega)
      simpa using h2.pow_left 2
    have hcop4N : Nat.Coprime 4 (orderOf σ) := by
      have h2 : Nat.Coprime 2 (orderOf σ) := Nat.prime_two.coprime_iff_not_dvd.mpr (by
        rcases hodd with ⟨k, hk⟩; omega)
      simpa using h2.pow_left 2
    have hconj_pow : ∀ k : ℕ, conjAct (t ^ k) σ = σ ^ (4 ^ k) := fun k ↦ by
      induction k with
      | zero => simp
      | succ k ih =>
        rw [pow_succ', conjAct_mul_left, ih]
        have hhom : conjAct t (σ ^ (4 ^ k)) = (conjAct t σ) ^ (4 ^ k) := by
          simp [conjAct_apply, conj_pow]
        rw [hhom, ht, ← pow_mul, mul_comm, ← pow_succ]
    let u4 : (ZMod d)ˣ := ZMod.unitOfCoprime 4 hcop4
    set m := orderOf u4
    have hm_pos : 0 < m := orderOf_pos u4
    have h4m_mod : 4 ^ m ≡ 1 [MOD d] := by
      rw [← ZMod.natCast_eq_natCast_iff]
      have h1 : (u4 ^ m : (ZMod d)ˣ) = 1 := pow_orderOf_eq_one u4
      simpa [u4] using congrArg (fun x : (ZMod d)ˣ ↦ (x : ZMod d)) h1
    have h4m_dvd : d ∣ 4 ^ m - 1 := by
      have h1 : 1 ≤ 4 ^ m := Nat.one_le_pow m 4 (by omega)
      exact (Nat.modEq_iff_dvd' h1).mp h4m_mod.symm
    have hgeom : 3 * ∑ r ∈ Finset.range m, 4 ^ r = 4 ^ m - 1 := by
      induction m with
      | zero => simp
      | succ k ih =>
        rw [Finset.sum_range_succ, mul_add, ih, pow_succ]
        have h1 : 1 ≤ 4 ^ k := Nat.one_le_pow k 4 (by omega)
        omega
    have hd_dvd_mS : d ∣ m * ∑ r ∈ Finset.range m, 4 ^ r := by
      have h3S : d ∣ 3 * ∑ r ∈ Finset.range m, 4 ^ r := hgeom ▸ h4m_dvd
      by_cases h3d : 3 ∣ d
      · have h9d : 9 ∣ d := by
          by_contra h9; exact hd_case ⟨h3d, h9⟩
        have h9_4m : 9 ∣ 4 ^ m - 1 := dvd_trans h9d h4m_dvd
        have h3m : 3 ∣ m := by
          have hmod9 : 4 ^ m % 9 = 1 := by
            have h1 : 1 ≤ 4 ^ m := Nat.one_le_pow m 4 (by omega)
            have h2 := Nat.mod_eq_zero_of_dvd h9_4m
            omega
          have hpow9 : ∀ k : ℕ, 4 ^ k % 9 = (4 ^ (k % 3)) % 9 := fun k ↦ by
            have hdiv := Nat.div_add_mod k 3
            conv_lhs => rw [← hdiv, pow_add, pow_mul, Nat.mul_mod, Nat.pow_mod]
            norm_num
          rw [hpow9 m] at hmod9
          have hrem : m % 3 < 3 := Nat.mod_lt m (by omega)
          interval_cases h : m % 3
          · exact Nat.dvd_of_mod_eq_zero h
          · simp at hmod9
          · simp at hmod9
        rcases h3m with ⟨q, hq⟩
        have hmul : m * ∑ r ∈ Finset.range m, 4 ^ r =
            q * (3 * ∑ r ∈ Finset.range m, 4 ^ r) := by
          generalize ∑ r ∈ Finset.range m, 4 ^ r = S
          rw [hq]; ring
        rw [hmul]
        exact dvd_mul_of_dvd_right h3S q
      · have hcop3 : Nat.Coprime d 3 :=
          (Nat.prime_three.coprime_iff_not_dvd.mpr h3d).symm
        exact dvd_mul_of_dvd_right (hcop3.dvd_of_dvd_mul_left h3S) m
    -- Helper: inv power of 4 mod N
    have hconj_neg : ∀ (k : ℕ), ∃ a : ℕ, a * 4 ^ k ≡ 1 [MOD orderOf σ] ∧
        conjAct ((t ^ k)⁻¹) σ = σ ^ a := fun k ↦ by
      have hcopk : Nat.Coprime (4 ^ k) (orderOf σ) := hcop4N.pow_left k
      let uk : (ZMod (orderOf σ))ˣ := ZMod.unitOfCoprime (4 ^ k) hcopk
      let a := (uk⁻¹ : (ZMod (orderOf σ))ˣ).val.val
      have ha_mod : a * 4 ^ k ≡ 1 [MOD orderOf σ] := by
        rw [← ZMod.natCast_eq_natCast_iff]
        have h1 : (uk⁻¹ : (ZMod (orderOf σ))ˣ).val * uk.val = 1 := by
          rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
        have ha_cast : (a : ZMod (orderOf σ)) = (uk⁻¹ : (ZMod (orderOf σ))ˣ).val :=
          ZMod.natCast_zmod_val _
        have huk_cast : ((4 ^ k : ℕ) : ZMod (orderOf σ)) = uk.val := by
          simp [uk]
        rw [Nat.cast_mul, ha_cast, huk_cast, h1, Nat.cast_one]
      refine ⟨a, ha_mod, ?_⟩
      apply conjAct_right_injective (t ^ k)
      rw [conjAct_cancel_inv]
      have hhom : conjAct (t ^ k) (σ ^ a) = (conjAct (t ^ k) σ) ^ a := by
        simp [conjAct_apply, conj_pow]
      rw [hhom, hconj_pow k, ← pow_mul, mul_comm (4 ^ k) a, pow_eq_pow_iff_modEq.mpr ha_mod,
        pow_one]
    have hlam_pow_mod : ∀ {a b : ℕ}, a ≡ b [MOD d] → lam ^ a = lam ^ b := by
      have hrem : ∀ n : ℕ, lam ^ n = lam ^ (n % d) := fun n ↦ by
        conv_lhs => rw [← Nat.div_add_mod n d, pow_add, pow_mul, pow_orderOf_eq_one lam,
          one_pow, one_mul]
      intro a b hab
      rw [hrem a, hrem b, hab]
    -- Check whether some j ∈ {1, ..., m-1} has 4^(2j) ≡ -1 mod d
    let expMod : Fin m → Fin m → ℕ := fun i j ↦
      4 ^ ((i.1 + m - j.1) % m)
    have hact_mat : ∀ i j : Fin m,
        MonoidAlgebra.single (conjAct ((t ^ j.1)⁻¹ * t ^ i.1) σ) (1 : K) • v₀ =
          lam ^ (expMod i j) • v₀ := by
      intro i j
      obtain ⟨a, ha_mod, hconj_a⟩ := hconj_neg j.1
      have hconj_ij : conjAct ((t ^ j.1)⁻¹ * t ^ i.1) σ = σ ^ (a * 4 ^ i.1) := by
        rw [conjAct_mul_left, hconj_pow i.1]
        have hhom : conjAct ((t ^ j.1)⁻¹) (σ ^ (4 ^ i.1)) =
            (conjAct ((t ^ j.1)⁻¹) σ) ^ (4 ^ i.1) := by
          simp only [conjAct_apply]; exact (conj_pow ..).symm
        rw [hhom, hconj_a, ← pow_mul]
      rw [hconj_ij, hσ_pow_v₀]
      congr 1
      apply hlam_pow_mod
      have ha_d : a * 4 ^ j.1 ≡ 1 [MOD d] := ha_mod.of_dvd hd_dvd_N
      have h4j_unit : Nat.Coprime (4 ^ j.1) d := hcop4.pow_left j.1
      apply Nat.ModEq.cancel_right_of_coprime h4j_unit.symm
      have hlhs : a * 4 ^ i.1 * 4 ^ j.1 ≡ 4 ^ i.1 [MOD d] := by
        calc a * 4 ^ i.1 * 4 ^ j.1 = (a * 4 ^ j.1) * 4 ^ i.1 := by ring
          _ ≡ 1 * 4 ^ i.1 [MOD d] := ha_d.mul_right _
          _ = 4 ^ i.1 := one_mul _
      have hrhs : expMod i j * 4 ^ j.1 ≡ 4 ^ i.1 [MOD d] := by
        dsimp only [expMod]
        rw [← pow_add]
        have hmod_sum : (i.1 + m - j.1) % m + j.1 ≡ i.1 [MOD m] := by
          have h1 : (i.1 + m - j.1) % m ≡ i.1 + m - j.1 [MOD m] := Nat.mod_modEq _ _
          have h2 : i.1 + m - j.1 + j.1 = i.1 + m := by omega
          calc (i.1 + m - j.1) % m + j.1 ≡ i.1 + m - j.1 + j.1 [MOD m] := h1.add_right _
            _ = i.1 + m := h2
            _ ≡ i.1 [MOD m] := by rw [Nat.ModEq, Nat.add_mod_right]
        have hdiv_diff : ∀ {x y : ℕ}, x ≡ y [MOD m] → 4 ^ x ≡ 4 ^ y [MOD d] := by
          intro x y hxy
          rw [← ZMod.natCast_eq_natCast_iff]
          have hpow_u : (u4 : (ZMod d)ˣ) ^ x = u4 ^ y :=
            pow_eq_pow_iff_modEq.mpr hxy
          simpa [u4] using congrArg (fun u : (ZMod d)ˣ ↦ (u : ZMod d)) hpow_u
        exact hdiv_diff hmod_sum
      exact hlhs.trans hrhs.symm
    let i₀ : Fin m := ⟨0, hm_pos⟩
    let q : Matrix (Fin m) (Fin m) K := Matrix.of fun i j ↦ lam ^ (expMod i j)
    by_cases hpair : ∀ j : Fin m, j ≠ i₀ → q i₀ j * q j i₀ ≠ 1
    · have hinj : Function.Injective (fun i : Fin m ↦ conjAct (t ^ i.1) σ) := by
        intro i j hij
        dsimp only at hij
        rw [hconj_pow i.1, hconj_pow j.1, pow_eq_pow_iff_modEq] at hij
        have hij_d : 4 ^ i.1 ≡ 4 ^ j.1 [MOD d] := hij.of_dvd hd_dvd_N
        have hu_eq : u4 ^ i.1 = u4 ^ j.1 := by
          ext; simpa [u4] using (ZMod.natCast_eq_natCast_iff _ _ d).mpr hij_d
        have hmod_m : i.1 ≡ j.1 [MOD m] := pow_eq_pow_iff_modEq.mp hu_eq
        exact Fin.ext (by
          rw [Nat.ModEq, Nat.mod_eq_of_lt i.2, Nat.mod_eq_of_lt j.2] at hmod_m; exact hmod_m)
      have hprod : ∏ i : Fin m, ∏ j : Fin m, q i j = 1 := by
        have hrow : ∀ i : Fin m, (∏ j : Fin m, q i j) = lam ^ (∑ r ∈ Finset.range m, 4 ^ r) := by
          intro i
          simp only [q, Matrix.of_apply]
          rw [Finset.prod_pow_eq_pow_sum, ← Fin.sum_univ_eq_sum_range]
          have hbij : Function.Bijective (fun j : Fin m ↦
              (⟨(i.1 + m - j.1) % m, Nat.mod_lt _ hm_pos⟩ : Fin m)) := by
            refine (Finite.injective_iff_bijective).mp fun j₁ j₂ hj ↦ Fin.ext ?_
            have h1 : (i.1 + m - j₁.1) % m = (i.1 + m - j₂.1) % m := congrArg Fin.val hj
            have h2 : i.1 + m - j₁.1 ≡ i.1 + m - j₂.1 [MOD m] := h1
            have h3 : i.1 + m - j₁.1 + (j₁.1 + j₂.1) ≡ i.1 + m - j₂.1 + (j₁.1 + j₂.1) [MOD m] :=
              h2.add_right _
            have hl : i.1 + m - j₁.1 + (j₁.1 + j₂.1) = i.1 + m + j₂.1 := by omega
            have hr : i.1 + m - j₂.1 + (j₁.1 + j₂.1) = i.1 + m + j₁.1 := by omega
            rw [hl, hr] at h3
            have h4 : j₂.1 ≡ j₁.1 [MOD m] := Nat.ModEq.add_left_cancel' (i.1 + m) h3
            rw [Nat.ModEq, Nat.mod_eq_of_lt j₂.2, Nat.mod_eq_of_lt j₁.2] at h4
            exact h4.symm
          have hsum_eq : (∑ j : Fin m, expMod i j) = ∑ r : Fin m, 4 ^ r.1 :=
            Fintype.sum_equiv (Equiv.ofBijective _ hbij) (fun j ↦ expMod i j)
              (fun r ↦ 4 ^ r.1) fun _ ↦ rfl
          rw [hsum_eq]
        simp_rw [hrow, Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul,
          mul_comm _ m]
        exact orderOf_dvd_iff_pow_eq_one.mp hd_dvd_mS
      exact not_finite_inducedYD_of_conj_family ρ i₀ (fun i : Fin m ↦ t ^ i.1) hinj hw0 q
        (fun i j ↦ pow_ne_zero _ hlam0) hact_mat hprod hpair
    · push Not at hpair
      obtain ⟨j, hj0, hq1⟩ := hpair
      have hlam_sum : lam ^ (expMod i₀ j + expMod j i₀) = 1 := by
        simpa [q, pow_add] using hq1
      have hd_sum : d ∣ expMod i₀ j + expMod j i₀ :=
        orderOf_dvd_iff_pow_eq_one.mpr hlam_sum
      have hexp_j0 : expMod j i₀ = 4 ^ j.1 := by
        dsimp only [expMod, i₀]
        have : (j.1 + m - 0) % m = j.1 := by simp [Nat.mod_eq_of_lt j.2]
        rw [this]
      have h4_2j_add_1 : d ∣ 4 ^ (2 * j.1) + 1 := by
        have h1 : expMod i₀ j * 4 ^ j.1 ≡ 1 [MOD d] := by
          dsimp only [expMod, i₀]
          have hpos_j : 0 < j.1 := Nat.pos_of_ne_zero fun h0 ↦ hj0 (Fin.ext h0)
          have hsub : (0 + m - j.1) % m = m - j.1 := by
            rw [zero_add]; exact Nat.mod_eq_of_lt (by omega)
          rw [hsub, ← pow_add, Nat.sub_add_cancel (Nat.le_of_lt j.2)]
          exact h4m_mod
        have h2 : (expMod i₀ j + 4 ^ j.1) * 4 ^ j.1 ≡ 1 + 4 ^ (2 * j.1) [MOD d] := by
          calc (expMod i₀ j + 4 ^ j.1) * 4 ^ j.1
              = expMod i₀ j * 4 ^ j.1 + 4 ^ j.1 * 4 ^ j.1 := add_mul ..
            _ = expMod i₀ j * 4 ^ j.1 + 4 ^ (2 * j.1) := by rw [two_mul, pow_add]
            _ ≡ 1 + 4 ^ (2 * j.1) [MOD d] := h1.add_right _
        rw [hexp_j0] at hd_sum
        have h3 : (expMod i₀ j + 4 ^ j.1) * 4 ^ j.1 ≡ 0 [MOD d] :=
          Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_left hd_sum _)
        have h4 : 1 + 4 ^ (2 * j.1) ≡ 0 [MOD d] := h2.symm.trans h3
        rw [add_comm] at h4
        exact Nat.modEq_zero_iff_dvd.mp h4
      -- Use v₀ and v₁ = t^(2j) • v₀ with cartanA11_ne_sq_one!
      let t₁ : G := t ^ (2 * j.1)
      let v₁ : InducedYDModule K G σ ρ := MonoidAlgebra.single t₁ (1 : K) • v₀
      have hv₁_wt : v₁ ∈ TauCeti.Comodule.weightSpace K G _ (σ ^ (4 ^ (2 * j.1))) := by
        have h := ydAct_mem_weightSpace t₁ σ hv₀_wt
        rwa [hconj_pow (2 * j.1)] at h
      have hv₁_ne : v₁ ≠ 0 := fun h0 ↦
        hv₀_ne ((ydActEquiv K G _ t₁).injective (by simpa [v₁] using h0))
      have hlam_4_2j : lam ^ (4 ^ (2 * j.1)) = lam⁻¹ := by
        apply mul_right_cancel₀ hlam0
        rw [← pow_succ, inv_mul_cancel₀ hlam0]
        exact orderOf_dvd_iff_pow_eq_one.mp h4_2j_add_1
      have hsq_ne : lam ^ 2 ≠ 1 := fun hsq ↦ by
        rcases hd_odd with ⟨k, hk⟩
        have h1 : lam ^ d = 1 := pow_orderOf_eq_one lam
        rw [hk, pow_succ, pow_mul, hsq, one_pow, one_mul] at h1
        exact hlam1 h1
      have hwt_ne : σ ≠ σ ^ (4 ^ (2 * j.1)) := fun heq ↦ by
        have h1 : lam ^ 1 = lam ^ (4 ^ (2 * j.1)) := by
          have := pow_eq_pow_iff_modEq.mp (by simpa using heq : σ ^ 1 = σ ^ (4 ^ (2 * j.1)))
          exact hlam_pow_mod (this.of_dvd hd_dvd_N)
        rw [pow_one, hlam_4_2j] at h1
        have h2 : lam ^ 2 = 1 := by
          rw [sq]; conv_rhs => rw [← mul_inv_cancel₀ hlam0]
          rw [← h1]
        exact hsq_ne h2
      have hli : LinearIndependent K ![v₀, v₁] :=
        linearIndependent_of_distinct_weights (wt := ![σ, σ ^ (4 ^ (2 * j.1))])
          (fun i ↦ by fin_cases i <;> assumption)
          (fun i ↦ by fin_cases i <;> assumption)
          (fun i k hik ↦ by fin_cases i <;> fin_cases k <;> simp_all [hwt_ne.symm])
      have hmul_smul : ∀ (a b : G) (v : InducedYDModule K G σ ρ),
          MonoidAlgebra.single a (1 : K) • (MonoidAlgebra.single b (1 : K) • v) =
            MonoidAlgebra.single (a * b) (1 : K) • v := fun a b v ↦ by
        rw [← mul_smul, MonoidAlgebra.single_mul_single, one_mul]
      have hbr : ∀ {a : G} {u w' : InducedYDModule K G σ ρ} {r : K},
          u ∈ TauCeti.Comodule.weightSpace K G _ a → MonoidAlgebra.single a (1 : K) • w' = r • w' →
          BraidedVectorSpace.braid (u ⊗ₜ[K] w') = r • (w' ⊗ₜ[K] u) := fun hu hw' ↦ by
        rw [InducedYDModule.braid_eq_ydBraid, ydBraid_tmul_of_mem_weightSpace hu, hw',
          TensorProduct.smul_tmul']
      obtain ⟨a₂, ha₂_mod, hconj_a₂⟩ := hconj_neg (2 * j.1)
      have ha₂_lam : lam ^ a₂ = lam⁻¹ := by
        have h1 : a₂ * 4 ^ (2 * j.1) ≡ 1 [MOD d] := ha₂_mod.of_dvd hd_dvd_N
        have h2 : lam ^ (a₂ * 4 ^ (2 * j.1)) = lam := by
          simpa using hlam_pow_mod h1
        rw [mul_comm a₂, pow_mul, hlam_4_2j, inv_pow] at h2
        have h3 : (lam ^ a₂)⁻¹ = lam := h2
        simpa using congrArg Inv.inv h3
      have hconj_t1_mul : σ * t₁ = t₁ * conjAct t₁⁻¹ σ := by
        simp only [conjAct_apply]; group
      have hconj_t1_mul' : σ ^ (4 ^ (2 * j.1)) * t₁ = t₁ * σ := by
        rw [← hconj_pow (2 * j.1)]; dsimp only [t₁]; simp only [conjAct_apply]; group
      exact not_finite_braidedNicholsAlgebra_of_cartanA11_ne_sq_one
        (q₀₀ := lam) (q₀₁ := lam⁻¹) (q₁₀ := lam⁻¹) hli hsq_ne (by field_simp [hlam0])
        (hbr hv₀_wt (by simpa using hσ_pow_v₀ 1))
        (hbr hv₁_wt (by
          dsimp only [v₁]
          rw [hmul_smul, hconj_t1_mul', ← hmul_smul, show MonoidAlgebra.single σ (1 : K) • v₀ =
            lam • v₀ by simpa using hσ_pow_v₀ 1, single_one_smul_smul]))
        (hbr hv₀_wt (by
          dsimp only [v₁]
          rw [hmul_smul, hconj_t1_mul, hconj_a₂, ← hmul_smul, hσ_pow_v₀ a₂, ha₂_lam,
            single_one_smul_smul]))
        (hbr hv₁_wt (by rw [hσ_pow_v₀, hlam_4_2j]))

end InducedYDDiagonal

end NicholsAlgebra
