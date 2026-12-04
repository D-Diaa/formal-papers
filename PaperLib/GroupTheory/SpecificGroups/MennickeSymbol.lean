module

public import PaperLib.GroupTheory.SpecificGroups.SteinbergThree
public import PaperLib.RingTheory.UnimodularRow.TransvectionOrbit

import Mathlib.Data.Nat.ChineseRemainder
import Mathlib.NumberTheory.LSeries.PrimesInAP

/-!
# The Mennicke Symbol on $\mathrm{SL}_3(\mathbb{Z})$ and Carter–Keller Bounded Generation

This module establishes **Carter–Keller bounded elementary generation of
$\mathrm{SL}_3(\mathbb{Z})$**: every matrix $A \in \mathrm{SL}_3(\mathbb{Z})$ is a product of at
most $99$ elementary transvections `Matrix.SpecialLinearGroup.transvection hij c`
($i \neq j$, $c \in \mathbb{Z}$).

The proof is completely self-contained and (under standard Lean axioms), organized in five stages:

1. **Bounded elementary words (`IsElemWordSL3`)**: length-bounded products of elementary
   transvections in `SL(3, ℤ)`, closed under multiplication, inversion, matrix transposition, and
   conjugation by the Weyl elements `weylSL3 h01` and `weylSL3 h12`.
2. **Mennicke block operations and multiplicativity**: for `mennickeBlock01SL h` attached to
   `a * x + b * y = 1`, changing `(x, y)` costs $1$ transvection; row-entry shifts `(a, b + k a)`
   and `(a + k b, b)` cost $1$ transvection; base cases `a ≡ ±1 (mod b)` and `b ≡ ±1 (mod a)` cost
   at most $6$ transvections; multiplicativity in the second argument `(a, b₁ b₂)` follows from a
   block-product identity in `SL(3, ℤ)` in at most $N_1 + N_2 + 13$ transvections; and whenever
   `b ∣ a^2 - 1`, factoring `b = r₁ r₂` with `r₁ ∣ a - 1` and `r₂ ∣ a + 1` yields word length
   at most $25$.
3. **Carter–Keller power lemma**: for any `M = mennickeBlock01SL h` and any `k : ℕ`, the Chebyshev
   expansion `M^k = B₁(a_k, b * P_k, d_k, y * P_k)` satisfies `a_k ≡ a^k (mod b)` and
   `P_k ∣ a_k^2 - 1`, yielding `IsElemWordSL3 44 (M^k)` uniformly in `k` whenever
   `a^k ≡ ±1 (mod b)` (and by transposition, also whenever `a^k ≡ ±1 (mod y)`).
4. **Dirichlet reduction**: using Dirichlet's theorem on primes in arithmetic progressions
   (`Nat.forall_exists_prime_gt_and_modEq`), the Chinese Remainder Theorem, and Fermat's Little
   Theorem, any coprime pair `(a, b)` reduces in $4$ elementary moves to `(r, p)` with primes
   `p > 3` (`p ≡ 2 (mod 3)`), `r > 2 p`, and complementary prime entry `q > 3`
   (`q ≡ 3 (mod 2(p-1))`), producing consecutive exponents `k₂ = k₁ + 1` with `r^{k₁} ≡ 1 (mod p)`
   and `r^{k₂} ≡ ±1 (mod q)`, hence `IsElemWordSL3 92 (mennickeBlock01SL h)`.
5. **Reduction of `SL(3, ℤ)`**: every `A : SL(3, ℤ)` reduces via at most $7$ elementary
   transvections (using a prime-factor product coprimality lift on row $2$) to a block
   `mennickeBlock01SL h`, giving `IsElemWordSL3 99 A`.

## Main declarations

- `Matrix.SpecialLinearGroup.IsElemWordSL3`, `Matrix.SpecialLinearGroup.isElemWordSL3_def`,
  `Matrix.SpecialLinearGroup.isElemWordSL3_iff`: bounded elementary word predicate on `SL(3, ℤ)`.
- `Matrix.SpecialLinearGroup.weylSL3`: Weyl reflection elements in `SL(3, ℤ)`.
- `Matrix.SpecialLinearGroup.isElemWordSL3_mennickeBlock01SL_mul_right`: bounded multiplicativity
  of Mennicke blocks in the second argument.
- `Matrix.SpecialLinearGroup.isElemWordSL3_mennickeBlock01SL_pow_of_modEq_pm_one`: uniform
  Carter–Keller power bound `IsElemWordSL3 44 (M^k)`.
- `Matrix.SpecialLinearGroup.isElemWordSL3_mennickeBlock01SL`: universal bound
  `IsElemWordSL3 92 (mennickeBlock01SL h)` for all Mennicke blocks in `SL(3, ℤ)`.
- `Matrix.SpecialLinearGroup.isElemWordSL3_universal`,
  `Matrix.SpecialLinearGroup.exists_isElemWordSL3_universal`,
  `Matrix.SpecialLinearGroup.exists_list_elementary_sl3_int`: Carter–Keller bounded elementary
  generation of `SL(3, ℤ)` with explicit universal bound `99`.
- `Matrix.SpecialLinearGroup.not_isElemWordSL3_zero_transvection`,
  `Matrix.SpecialLinearGroup.weylSL3_zero_one_ne_one_and_isElemWordSL3`,
  `Matrix.SpecialLinearGroup.nontrivial_elementarySubgroup_three_zero_one`:
  non-tautology and `[Nontrivial]` witnesses.
-/

public section

open Matrix

namespace Matrix.SpecialLinearGroup

/-! ### 1. Bounded Elementary Words in `SL(3, ℤ)` -/

section ElemWords

/-- Predicate asserting that `A : SL(3, ℤ)` is a product of at most `N` elementary transvections
`transvection hij c` (`i ≠ j`, `c : ℤ`). -/
def IsElemWordSL3 (N : ℕ) (A : SpecialLinearGroup (Fin 3) ℤ) : Prop :=
  ∃ L : List ({p : Fin 3 × Fin 3 // p.1 ≠ p.2} × ℤ),
    L.length ≤ N ∧ A = (L.map fun x ↦ transvection x.1.2 x.2).prod

/-- Definitional unfolding of `Matrix.SpecialLinearGroup.IsElemWordSL3`. -/
theorem isElemWordSL3_def (N : ℕ) (A : SpecialLinearGroup (Fin 3) ℤ) :
    IsElemWordSL3 N A =
      ∃ L : List ({p : Fin 3 × Fin 3 // p.1 ≠ p.2} × ℤ),
        L.length ≤ N ∧ A = (L.map fun x ↦ transvection x.1.2 x.2).prod := by
  rfl

/-- Existential characterization of `Matrix.SpecialLinearGroup.IsElemWordSL3`. -/
@[simp]
theorem isElemWordSL3_iff (N : ℕ) (A : SpecialLinearGroup (Fin 3) ℤ) :
    IsElemWordSL3 N A ↔
      ∃ L : List ({p : Fin 3 × Fin 3 // p.1 ≠ p.2} × ℤ),
        L.length ≤ N ∧ A = (L.map fun x ↦ transvection x.1.2 x.2).prod :=
  Iff.rfl

/-- The identity matrix in `SL(3, ℤ)` is an elementary word of length `0`. -/
theorem isElemWordSL3_one : IsElemWordSL3 0 1 :=
  ⟨[], le_rfl, rfl⟩

/-- Every elementary transvection in `SL(3, ℤ)` is an elementary word of length `1`. -/
theorem isElemWordSL3_transvection {i j : Fin 3} (hij : i ≠ j) (c : ℤ) :
    IsElemWordSL3 1 (transvection hij c) :=
  ⟨[(⟨(i, j), hij⟩, c)], le_rfl, by simp⟩

/-- Monotonicity of `IsElemWordSL3` in the length bound. -/
theorem isElemWordSL3_mono {M N : ℕ} (hMN : M ≤ N) {A : SpecialLinearGroup (Fin 3) ℤ}
    (hA : IsElemWordSL3 M A) : IsElemWordSL3 N A := by
  obtain ⟨L, hlen, hprod⟩ := hA
  exact ⟨L, hlen.trans hMN, hprod⟩

/-- The product of an `M`-word and an `N`-word is an `(M + N)`-word. -/
theorem isElemWordSL3_mul {M N : ℕ} {A B : SpecialLinearGroup (Fin 3) ℤ}
    (hA : IsElemWordSL3 M A) (hB : IsElemWordSL3 N B) :
    IsElemWordSL3 (M + N) (A * B) := by
  obtain ⟨L₁, hlen₁, rfl⟩ := hA
  obtain ⟨L₂, hlen₂, rfl⟩ := hB
  exact ⟨L₁ ++ L₂, by simp; omega, by simp⟩

/-- Inversion preserves elementary word length in `SL(3, ℤ)`. -/
theorem isElemWordSL3_inv {N : ℕ} {A : SpecialLinearGroup (Fin 3) ℤ}
    (hA : IsElemWordSL3 N A) : IsElemWordSL3 N A⁻¹ := by
  obtain ⟨L, hlen, rfl⟩ := hA
  refine ⟨L.reverse.map (fun x ↦ (x.1, -x.2)), by simp [hlen], ?_⟩
  rw [List.prod_inv_reverse, List.map_reverse, List.map_map, List.map_reverse, List.map_map]
  congr 1; congr 1
  refine List.map_congr_left fun x _ ↦ ?_
  dsimp only [Function.comp_apply]
  refine inv_eq_of_mul_eq_one_right ?_
  rw [← transvection_add, add_neg_cancel, transvection_coeff_zero]

/-- Non-tautology witness: the nontrivial transvection `e_{0,1}(1)` is not a word of length `0`. -/
theorem not_isElemWordSL3_zero_transvection :
    ¬ IsElemWordSL3 0 (transvection (by decide : (0 : Fin 3) ≠ 1) 1) := by
  rintro ⟨L, hlen, hprod⟩
  have hnil : L = [] := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hlen)
  subst hnil
  have h01 := congrFun (congrFun (congrArg Subtype.val hprod) 0) 1
  simp [transvection_coe] at h01

/-- Matrix transposition on `SL(3, ℤ)`. -/
def transposeSL3 (A : SpecialLinearGroup (Fin 3) ℤ) : SpecialLinearGroup (Fin 3) ℤ :=
  ⟨A.1.transpose, by rw [Matrix.det_transpose, A.2]⟩

/-- Underlying matrix of `transposeSL3`. -/
@[simp]
theorem coe_transposeSL3 (A : SpecialLinearGroup (Fin 3) ℤ) :
    (transposeSL3 A : Matrix (Fin 3) (Fin 3) ℤ) = A.1.transpose := by
  rfl

/-- `transposeSL3` is an involution. -/
@[simp]
theorem transposeSL3_transposeSL3 (A : SpecialLinearGroup (Fin 3) ℤ) :
    transposeSL3 (transposeSL3 A) = A := by
  ext i j; rfl

/-- `transposeSL3` reverses multiplication. -/
theorem transposeSL3_mul (A B : SpecialLinearGroup (Fin 3) ℤ) :
    transposeSL3 (A * B) = transposeSL3 B * transposeSL3 A := by
  apply Subtype.ext
  exact Matrix.transpose_mul A.1 B.1

/-- `transposeSL3` fixes `1`. -/
@[simp]
theorem transposeSL3_one : transposeSL3 1 = 1 := by
  ext i j; simp [Matrix.one_apply, eq_comm]

/-- `transposeSL3` swaps the indices of a transvection. -/
@[simp]
theorem transposeSL3_transvection {i j : Fin 3} (hij : i ≠ j) (c : ℤ) :
    transposeSL3 (transvection hij c) = transvection hij.symm c := by
  apply Subtype.ext
  exact transpose_coe_transvection hij c

/-- `transposeSL3` commutes with natural-number powers. -/
theorem transposeSL3_pow (A : SpecialLinearGroup (Fin 3) ℤ) (k : ℕ) :
    transposeSL3 (A ^ k) = (transposeSL3 A) ^ k := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, transposeSL3_mul, ih, pow_succ']

/-- Matrix transposition preserves elementary word length in `SL(3, ℤ)`. -/
theorem isElemWordSL3_transposeSL3 {N : ℕ} {A : SpecialLinearGroup (Fin 3) ℤ}
    (hA : IsElemWordSL3 N A) : IsElemWordSL3 N (transposeSL3 A) := by
  obtain ⟨L, hlen, rfl⟩ := hA
  refine ⟨L.reverse.map (fun x ↦ (⟨(x.1.1.2, x.1.1.1), x.1.2.symm⟩, x.2)), by simp [hlen], ?_⟩
  clear hlen
  induction L with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.prod_cons, transposeSL3_mul, List.reverse_cons,
      List.map_append, List.prod_append, List.map_nil, List.prod_nil, mul_one,
      transposeSL3_transvection]
    rw [ih]

/-- Equivalence of `IsElemWordSL3` under matrix transposition. -/
theorem isElemWordSL3_transposeSL3_iff {N : ℕ} {A : SpecialLinearGroup (Fin 3) ℤ} :
    IsElemWordSL3 N (transposeSL3 A) ↔ IsElemWordSL3 N A :=
  ⟨fun h ↦ by simpa using isElemWordSL3_transposeSL3 h, isElemWordSL3_transposeSL3⟩

/-- Standard Weyl element `w_{i, j} = e_{i, j}(1) e_{j, i}(-1) e_{i, j}(1)` in `SL(3, ℤ)`. -/
def weylSL3 {i j : Fin 3} (hij : i ≠ j) : SpecialLinearGroup (Fin 3) ℤ :=
  transvection hij 1 * transvection hij.symm (-1) * transvection hij 1

/-- Definitional unfolding of `weylSL3`. -/
theorem weylSL3_def {i j : Fin 3} (hij : i ≠ j) :
    weylSL3 hij = transvection hij 1 * transvection hij.symm (-1) * transvection hij 1 := by
  rfl

/-- Every Weyl element `weylSL3 hij` is an elementary word of length `3`. -/
theorem isElemWordSL3_weylSL3 {i j : Fin 3} (hij : i ≠ j) :
    IsElemWordSL3 3 (weylSL3 hij) :=
  isElemWordSL3_mul
    (isElemWordSL3_mul (isElemWordSL3_transvection hij 1)
      (isElemWordSL3_transvection hij.symm (-1)))
    (isElemWordSL3_transvection hij 1)

private lemma coe_weylSL3_zero_one (h : (0 : Fin 3) ≠ 1) :
    (weylSL3 h : Matrix (Fin 3) (Fin 3) ℤ) =
      Matrix.of ![![0, 1, 0], ![-1, 0, 0], ![0, 0, 1]] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [weylSL3_def, transvection_coe, Matrix.mul_apply, Fin.sum_univ_three]

private lemma coe_weylSL3_zero_one_inv (h : (0 : Fin 3) ≠ 1) :
    (((weylSL3 h)⁻¹ : SpecialLinearGroup (Fin 3) ℤ) : Matrix (Fin 3) (Fin 3) ℤ) =
      Matrix.of ![![0, -1, 0], ![1, 0, 0], ![0, 0, 1]] := by
  have hmul :
      (weylSL3 h : Matrix (Fin 3) (Fin 3) ℤ) *
        Matrix.of ![![0, -1, 0], ![1, 0, 0], ![0, 0, 1]] = 1 := by
    rw [coe_weylSL3_zero_one]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_three]
  have h1 :
      (weylSL3 h)⁻¹ =
        ⟨Matrix.of ![![0, -1, 0], ![1, 0, 0], ![0, 0, 1]], by decide⟩ :=
    inv_eq_of_mul_eq_one_right (Subtype.ext hmul)
  exact congrArg Subtype.val h1

private lemma coe_weylSL3_one_two (h : (1 : Fin 3) ≠ 2) :
    (weylSL3 h : Matrix (Fin 3) (Fin 3) ℤ) =
      Matrix.of ![![1, 0, 0], ![0, 0, 1], ![0, -1, 0]] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [weylSL3_def, transvection_coe, Matrix.mul_apply, Fin.sum_univ_three]

private lemma coe_weylSL3_one_two_inv (h : (1 : Fin 3) ≠ 2) :
    (((weylSL3 h)⁻¹ : SpecialLinearGroup (Fin 3) ℤ) : Matrix (Fin 3) (Fin 3) ℤ) =
      Matrix.of ![![1, 0, 0], ![0, 0, -1], ![0, 1, 0]] := by
  have hmul :
      (weylSL3 h : Matrix (Fin 3) (Fin 3) ℤ) *
        Matrix.of ![![1, 0, 0], ![0, 0, -1], ![0, 1, 0]] = 1 := by
    rw [coe_weylSL3_one_two]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_three]
  have h1 :
      (weylSL3 h)⁻¹ =
        ⟨Matrix.of ![![1, 0, 0], ![0, 0, -1], ![0, 1, 0]], by decide⟩ :=
    inv_eq_of_mul_eq_one_right (Subtype.ext hmul)
  exact congrArg Subtype.val h1

private lemma isElemWordSL3_conj_of_transvection {W : SpecialLinearGroup (Fin 3) ℤ}
    (hW : ∀ {i j : Fin 3} (hij : i ≠ j) (c : ℤ),
      IsElemWordSL3 1 (W * transvection hij c * W⁻¹))
    {N : ℕ} {A : SpecialLinearGroup (Fin 3) ℤ} (hA : IsElemWordSL3 N A) :
    IsElemWordSL3 N (W * A * W⁻¹) := by
  obtain ⟨L, hlen, rfl⟩ := hA
  induction L generalizing N with
  | nil =>
    simp only [List.map_nil, List.prod_nil, mul_one, mul_inv_cancel]
    exact isElemWordSL3_mono (Nat.zero_le N) isElemWordSL3_one
  | cons x xs ih =>
    simp only [List.length_cons] at hlen
    cases N with
    | zero => omega
    | succ M =>
      have h1 : IsElemWordSL3 1 (W * transvection x.1.2 x.2 * W⁻¹) := hW x.1.2 x.2
      have h2 : IsElemWordSL3 M (W * (xs.map fun y ↦ transvection y.1.2 y.2).prod * W⁻¹) :=
        ih (Nat.le_of_succ_le_succ hlen)
      have heq :
          W * ((x :: xs).map fun y ↦ transvection y.1.2 y.2).prod * W⁻¹ =
            (W * transvection x.1.2 x.2 * W⁻¹) *
              (W * (xs.map fun y ↦ transvection y.1.2 y.2).prod * W⁻¹) := by
        simp [mul_assoc]
      rw [heq, Nat.add_comm M 1]
      exact isElemWordSL3_mul h1 h2

/-- Conjugation by `weylSL3 (1 ≠ 2)` preserves elementary word length in `SL(3, ℤ)`. -/
theorem isElemWordSL3_conj_weylSL3_one_two {N : ℕ} {A : SpecialLinearGroup (Fin 3) ℤ}
    (hA : IsElemWordSL3 N A) :
    IsElemWordSL3 N
      (weylSL3 (by decide : (1 : Fin 3) ≠ 2) * A *
        (weylSL3 (by decide : (1 : Fin 3) ≠ 2))⁻¹) := by
  refine isElemWordSL3_conj_of_transvection (fun {i j} hij c ↦ ?_) hA
  fin_cases i <;> fin_cases j
  · exact absurd rfl hij
  · convert isElemWordSL3_transvection (by decide : (0 : Fin 3) ≠ 2) (-c) using 1
    apply Subtype.ext; ext a b
    rw [coe_mul, coe_mul, coe_weylSL3_one_two, coe_weylSL3_one_two_inv,
      transvection_coe, transvection_coe]
    fin_cases a <;> fin_cases b <;> simp [Matrix.mul_apply, Fin.sum_univ_three]
  · convert isElemWordSL3_transvection (by decide : (0 : Fin 3) ≠ 1) c using 1
    apply Subtype.ext; ext a b
    rw [coe_mul, coe_mul, coe_weylSL3_one_two, coe_weylSL3_one_two_inv,
      transvection_coe, transvection_coe]
    fin_cases a <;> fin_cases b <;> simp [Matrix.mul_apply, Fin.sum_univ_three]
  · convert isElemWordSL3_transvection (by decide : (2 : Fin 3) ≠ 0) (-c) using 1
    apply Subtype.ext; ext a b
    rw [coe_mul, coe_mul, coe_weylSL3_one_two, coe_weylSL3_one_two_inv,
      transvection_coe, transvection_coe]
    fin_cases a <;> fin_cases b <;> simp [Matrix.mul_apply, Fin.sum_univ_three]
  · exact absurd rfl hij
  · convert isElemWordSL3_transvection (by decide : (2 : Fin 3) ≠ 1) (-c) using 1
    apply Subtype.ext; ext a b
    rw [coe_mul, coe_mul, coe_weylSL3_one_two, coe_weylSL3_one_two_inv,
      transvection_coe, transvection_coe]
    fin_cases a <;> fin_cases b <;> simp [Matrix.mul_apply, Fin.sum_univ_three]
  · convert isElemWordSL3_transvection (by decide : (1 : Fin 3) ≠ 0) c using 1
    apply Subtype.ext; ext a b
    rw [coe_mul, coe_mul, coe_weylSL3_one_two, coe_weylSL3_one_two_inv,
      transvection_coe, transvection_coe]
    fin_cases a <;> fin_cases b <;> simp [Matrix.mul_apply, Fin.sum_univ_three]
  · convert isElemWordSL3_transvection (by decide : (1 : Fin 3) ≠ 2) (-c) using 1
    apply Subtype.ext; ext a b
    rw [coe_mul, coe_mul, coe_weylSL3_one_two, coe_weylSL3_one_two_inv,
      transvection_coe, transvection_coe]
    fin_cases a <;> fin_cases b <;> simp [Matrix.mul_apply, Fin.sum_univ_three]
  · exact absurd rfl hij

/-- Conjugation by `weylSL3 (0 ≠ 1)` preserves elementary word length in `SL(3, ℤ)`. -/
theorem isElemWordSL3_conj_weylSL3_zero_one {N : ℕ} {A : SpecialLinearGroup (Fin 3) ℤ}
    (hA : IsElemWordSL3 N A) :
    IsElemWordSL3 N
      (weylSL3 (by decide : (0 : Fin 3) ≠ 1) * A *
        (weylSL3 (by decide : (0 : Fin 3) ≠ 1))⁻¹) := by
  refine isElemWordSL3_conj_of_transvection (fun {i j} hij c ↦ ?_) hA
  fin_cases i <;> fin_cases j
  · exact absurd rfl hij
  · convert isElemWordSL3_transvection (by decide : (1 : Fin 3) ≠ 0) (-c) using 1
    apply Subtype.ext; ext a b
    rw [coe_mul, coe_mul, coe_weylSL3_zero_one, coe_weylSL3_zero_one_inv,
      transvection_coe, transvection_coe]
    fin_cases a <;> fin_cases b <;> simp [Matrix.mul_apply, Fin.sum_univ_three]
  · convert isElemWordSL3_transvection (by decide : (1 : Fin 3) ≠ 2) (-c) using 1
    apply Subtype.ext; ext a b
    rw [coe_mul, coe_mul, coe_weylSL3_zero_one, coe_weylSL3_zero_one_inv,
      transvection_coe, transvection_coe]
    fin_cases a <;> fin_cases b <;> simp [Matrix.mul_apply, Fin.sum_univ_three]
  · convert isElemWordSL3_transvection (by decide : (0 : Fin 3) ≠ 1) (-c) using 1
    apply Subtype.ext; ext a b
    rw [coe_mul, coe_mul, coe_weylSL3_zero_one, coe_weylSL3_zero_one_inv,
      transvection_coe, transvection_coe]
    fin_cases a <;> fin_cases b <;> simp [Matrix.mul_apply, Fin.sum_univ_three]
  · exact absurd rfl hij
  · convert isElemWordSL3_transvection (by decide : (0 : Fin 3) ≠ 2) c using 1
    apply Subtype.ext; ext a b
    rw [coe_mul, coe_mul, coe_weylSL3_zero_one, coe_weylSL3_zero_one_inv,
      transvection_coe, transvection_coe]
    fin_cases a <;> fin_cases b <;> simp [Matrix.mul_apply, Fin.sum_univ_three]
  · convert isElemWordSL3_transvection (by decide : (2 : Fin 3) ≠ 1) (-c) using 1
    apply Subtype.ext; ext a b
    rw [coe_mul, coe_mul, coe_weylSL3_zero_one, coe_weylSL3_zero_one_inv,
      transvection_coe, transvection_coe]
    fin_cases a <;> fin_cases b <;> simp [Matrix.mul_apply, Fin.sum_univ_three]
  · convert isElemWordSL3_transvection (by decide : (2 : Fin 3) ≠ 0) c using 1
    apply Subtype.ext; ext a b
    rw [coe_mul, coe_mul, coe_weylSL3_zero_one, coe_weylSL3_zero_one_inv,
      transvection_coe, transvection_coe]
    fin_cases a <;> fin_cases b <;> simp [Matrix.mul_apply, Fin.sum_univ_three]
  · exact absurd rfl hij

/-- Conjugation by `(weylSL3 (1 ≠ 2))⁻¹` preserves elementary word length in `SL(3, ℤ)`. -/
theorem isElemWordSL3_conj_weylSL3_one_two_inv {N : ℕ} {A : SpecialLinearGroup (Fin 3) ℤ}
    (hA : IsElemWordSL3 N A) :
    IsElemWordSL3 N
      ((weylSL3 (by decide : (1 : Fin 3) ≠ 2))⁻¹ * A *
        weylSL3 (by decide : (1 : Fin 3) ≠ 2)) := by
  have h1 := isElemWordSL3_conj_weylSL3_one_two (isElemWordSL3_conj_weylSL3_one_two
    (isElemWordSL3_conj_weylSL3_one_two hA))
  set W := weylSL3 (by decide : (1 : Fin 3) ≠ 2)
  have hpow : W ^ 4 = 1 := by
    apply Subtype.ext; ext i j
    simp only [pow_succ, pow_zero, one_mul, coe_mul, coe_weylSL3_one_two, coe_one, W]
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_three]
  have hinv : W⁻¹ = W * W * W := by
    refine inv_eq_of_mul_eq_one_right ?_
    simpa [pow_succ, pow_zero, one_mul, mul_assoc] using hpow
  have hconj : W * (W * (W * A * W⁻¹) * W⁻¹) * W⁻¹ = W⁻¹ * A * W := by
    have hW_eq : W⁻¹ * W⁻¹ * W⁻¹ = W := by
      calc W⁻¹ * W⁻¹ * W⁻¹ = W⁻¹ * W⁻¹ * W⁻¹ * 1 := by rw [mul_one]
        _ = W⁻¹ * W⁻¹ * W⁻¹ * (W * W * W * W) := by
          rw [show W * W * W * W = 1 by simpa [pow_succ, pow_zero, one_mul, mul_assoc] using hpow]
        _ = W := by group
    calc W * (W * (W * A * W⁻¹) * W⁻¹) * W⁻¹
        = (W * W * W) * A * (W⁻¹ * W⁻¹ * W⁻¹) := by group
      _ = W⁻¹ * A * W := by rw [← hinv, hW_eq]
  rwa [hconj] at h1

/-- Conjugation by `(weylSL3 (0 ≠ 1))⁻¹` preserves elementary word length in `SL(3, ℤ)`. -/
theorem isElemWordSL3_conj_weylSL3_zero_one_inv {N : ℕ} {A : SpecialLinearGroup (Fin 3) ℤ}
    (hA : IsElemWordSL3 N A) :
    IsElemWordSL3 N
      ((weylSL3 (by decide : (0 : Fin 3) ≠ 1))⁻¹ * A *
        weylSL3 (by decide : (0 : Fin 3) ≠ 1)) := by
  have h1 := isElemWordSL3_conj_weylSL3_zero_one (isElemWordSL3_conj_weylSL3_zero_one
    (isElemWordSL3_conj_weylSL3_zero_one hA))
  set W := weylSL3 (by decide : (0 : Fin 3) ≠ 1)
  have hpow : W ^ 4 = 1 := by
    apply Subtype.ext; ext i j
    simp only [pow_succ, pow_zero, one_mul, coe_mul, coe_weylSL3_zero_one, coe_one, W]
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_three]
  have hinv : W⁻¹ = W * W * W := by
    refine inv_eq_of_mul_eq_one_right ?_
    simpa [pow_succ, pow_zero, one_mul, mul_assoc] using hpow
  have hconj : W * (W * (W * A * W⁻¹) * W⁻¹) * W⁻¹ = W⁻¹ * A * W := by
    have hW_eq : W⁻¹ * W⁻¹ * W⁻¹ = W := by
      calc W⁻¹ * W⁻¹ * W⁻¹ = W⁻¹ * W⁻¹ * W⁻¹ * 1 := by rw [mul_one]
        _ = W⁻¹ * W⁻¹ * W⁻¹ * (W * W * W * W) := by
          rw [show W * W * W * W = 1 by simpa [pow_succ, pow_zero, one_mul, mul_assoc] using hpow]
        _ = W := by group
    calc W * (W * (W * A * W⁻¹) * W⁻¹) * W⁻¹
        = (W * W * W) * A * (W⁻¹ * W⁻¹ * W⁻¹) := by group
      _ = W⁻¹ * A * W := by rw [← hinv, hW_eq]
  rwa [hconj] at h1

end ElemWords

/-! ### 2. Mennicke Block Elementary Operations and Multiplicativity -/

section MennickeOps

private lemma mennickeBlock01SL_eq_transvection_mul {a b x y x' y' : ℤ}
    (h : a * x + b * y = 1) (h' : a * x' + b * y' = 1) :
    mennickeBlock01SL h' =
      transvection (by decide : (1 : Fin 3) ≠ 0) (y * x' - x * y') * mennickeBlock01SL h := by
  apply Subtype.ext; ext i j
  fin_cases i <;> fin_cases j <;>
    simp [coe_mul, coe_mennickeBlock01SL, mennickeBlock01_def, transvection_coe,
      Matrix.mul_apply, Fin.sum_univ_three]
  · linear_combination -y * h' + y' * h
  · linear_combination -x' * h + x * h'

/-- Changing the second-row completion `(x, y)` of a `mennickeBlock01SL` with the same first row
`(a, b)` changes the word length by at most `1`. -/
theorem isElemWordSL3_mennickeBlock01SL_change_row {N : ℕ} {a b x y x' y' : ℤ}
    {h : a * x + b * y = 1} (h' : a * x' + b * y' = 1)
    (hN : IsElemWordSL3 N (mennickeBlock01SL h)) :
    IsElemWordSL3 (N + 1) (mennickeBlock01SL h') := by
  rw [mennickeBlock01SL_eq_transvection_mul h h', Nat.add_comm N 1]
  exact isElemWordSL3_mul (isElemWordSL3_transvection _ _) hN

/-- Right-multiplying `mennickeBlock01SL` by `e_{0,1}(k)` adds `k * a` to `b`. -/
theorem mennickeBlock01SL_mul_transvection_zero_one {a b x y : ℤ} (h : a * x + b * y = 1)
    (k : ℤ) :
    mennickeBlock01SL h * transvection (by decide : (0 : Fin 3) ≠ 1) k =
      mennickeBlock01SL (show a * (x - k * y) + (b + k * a) * y = 1 by linear_combination h) := by
  apply Subtype.ext; ext i j
  fin_cases i <;> fin_cases j <;>
    simp [coe_mul, coe_mennickeBlock01SL, mennickeBlock01_def, transvection_coe,
      Matrix.mul_apply, Fin.sum_univ_three] <;> ring

/-- Right-multiplying `mennickeBlock01SL` by `e_{1,0}(k)` adds `k * b` to `a`. -/
theorem mennickeBlock01SL_mul_transvection_one_zero {a b x y : ℤ} (h : a * x + b * y = 1)
    (k : ℤ) :
    mennickeBlock01SL h * transvection (by decide : (1 : Fin 3) ≠ 0) k =
      mennickeBlock01SL (show (a + k * b) * x + b * (y - k * x) = 1 by linear_combination h) := by
  apply Subtype.ext; ext i j
  fin_cases i <;> fin_cases j <;>
    simp [coe_mul, coe_mennickeBlock01SL, mennickeBlock01_def, transvection_coe,
      Matrix.mul_apply, Fin.sum_univ_three] <;> ring

/-- Shifting `b` by a multiple of `a` preserves bounded elementary generation (`+ 2` length). -/
theorem isElemWordSL3_mennickeBlock01SL_of_shift_right {N : ℕ} {a b x y x' y' : ℤ} (k : ℤ)
    (h : a * x + b * y = 1) (h' : a * x' + (b + k * a) * y' = 1)
    (hN : IsElemWordSL3 N (mennickeBlock01SL h)) :
    IsElemWordSL3 (N + 2) (mennickeBlock01SL h') := by
  have h1 : IsElemWordSL3 (N + 1)
      (mennickeBlock01SL
        (show a * (x - k * y) + (b + k * a) * y = 1 by linear_combination h)) := by
    rw [← mennickeBlock01SL_mul_transvection_zero_one h k]
    exact isElemWordSL3_mul hN (isElemWordSL3_transvection _ _)
  exact isElemWordSL3_mennickeBlock01SL_change_row h' h1

/-- Shifting `a` by a multiple of `b` preserves bounded elementary generation (`+ 2` length). -/
theorem isElemWordSL3_mennickeBlock01SL_of_shift_left {N : ℕ} {a b x y x' y' : ℤ} (k : ℤ)
    (h : a * x + b * y = 1) (h' : (a + k * b) * x' + b * y' = 1)
    (hN : IsElemWordSL3 N (mennickeBlock01SL h)) :
    IsElemWordSL3 (N + 2) (mennickeBlock01SL h') := by
  have h1 : IsElemWordSL3 (N + 1)
      (mennickeBlock01SL
        (show (a + k * b) * x + b * (y - k * x) = 1 by linear_combination h)) := by
    rw [← mennickeBlock01SL_mul_transvection_one_zero h k]
    exact isElemWordSL3_mul hN (isElemWordSL3_transvection _ _)
  exact isElemWordSL3_mennickeBlock01SL_change_row h' h1

/-- Transposing `mennickeBlock01SL (a * x + b * y = 1)` gives `mennickeBlock01SL` with first row
`(a, -y)`. -/
theorem transposeSL3_mennickeBlock01SL {a b x y : ℤ} (h : a * x + b * y = 1) :
    transposeSL3 (mennickeBlock01SL h) =
      mennickeBlock01SL (show a * x + (-y) * (-b) = 1 by linear_combination h) := by
  apply Subtype.ext; ext i j
  fin_cases i <;> fin_cases j <;>
    simp [coe_transposeSL3, coe_mennickeBlock01SL, mennickeBlock01_def]

/-- Base case `a = 1`: `mennickeBlock01SL` is a product of at most `2` transvections. -/
theorem isElemWordSL3_mennickeBlock01SL_one_left {b x y : ℤ} (h : 1 * x + b * y = 1) :
    IsElemWordSL3 2 (mennickeBlock01SL h) := by
  have h1 : IsElemWordSL3 1
      (mennickeBlock01SL (show (1 : ℤ) * 1 + b * 0 = 1 by ring)) := by
    convert isElemWordSL3_transvection (by decide : (0 : Fin 3) ≠ 1) b using 1
    apply Subtype.ext; ext i j
    fin_cases i <;> fin_cases j <;>
      simp [coe_mennickeBlock01SL, transvection_coe]
  exact isElemWordSL3_mennickeBlock01SL_change_row h h1

/-- Base case `a = -1`: `mennickeBlock01SL` is a product of at most `4` transvections. -/
theorem isElemWordSL3_mennickeBlock01SL_neg_one_left {b x y : ℤ} (h : (-1) * x + b * y = 1) :
    IsElemWordSL3 4 (mennickeBlock01SL h) := by
  have h3 : IsElemWordSL3 3
      (mennickeBlock01SL (show (-1 : ℤ) * (1 - 2 * (1 - b)) + b * 2 = 1 by ring)) := by
    have heq :
        mennickeBlock01SL (show (-1 : ℤ) * (1 - 2 * (1 - b)) + b * 2 = 1 by ring) =
          transvection (by decide : (0 : Fin 3) ≠ 1) 1 *
            transvection (by decide : (1 : Fin 3) ≠ 0) (-2) *
            transvection (by decide : (0 : Fin 3) ≠ 1) (1 - b) := by
      apply Subtype.ext; ext i j
      fin_cases i <;> fin_cases j <;>
        simp [coe_mul, coe_mennickeBlock01SL, transvection_coe,
          Matrix.mul_apply, Fin.sum_univ_three]
      ring
    rw [heq]
    exact isElemWordSL3_mul
      (isElemWordSL3_mul (isElemWordSL3_transvection _ _) (isElemWordSL3_transvection _ _))
      (isElemWordSL3_transvection _ _)
  exact isElemWordSL3_mennickeBlock01SL_change_row h h3

/-- Base case `b = 0`: `mennickeBlock01SL` is a product of at most `4` transvections. -/
theorem isElemWordSL3_mennickeBlock01SL_zero_right {a x y : ℤ} (h : a * x + 0 * y = 1) :
    IsElemWordSL3 4 (mennickeBlock01SL h) := by
  have ha : a = 1 ∨ a = -1 := by
    have hmul : a * x = 1 := by simpa using h
    exact Int.eq_one_or_neg_one_of_mul_eq_one hmul
  rcases ha with rfl | rfl
  · exact isElemWordSL3_mono (by decide) (isElemWordSL3_mennickeBlock01SL_one_left h)
  · exact isElemWordSL3_mennickeBlock01SL_neg_one_left h

/-- Base case `a = 0`: `mennickeBlock01SL` is a product of at most `7` transvections. -/
theorem isElemWordSL3_mennickeBlock01SL_zero_left {b x y : ℤ} (h : 0 * x + b * y = 1) :
    IsElemWordSL3 7 (mennickeBlock01SL h) := by
  have h1 : mennickeBlock01SL h =
      mennickeBlock01SL (show b * y + 0 * (-x) = 1 by linear_combination h) *
        weylSL3 (by decide : (0 : Fin 3) ≠ 1) := by
    apply Subtype.ext; ext i j
    rw [coe_mul, coe_weylSL3_zero_one]
    fin_cases i <;> fin_cases j <;>
      simp [coe_mennickeBlock01SL, mennickeBlock01_def, Matrix.mul_apply, Fin.sum_univ_three]
  rw [h1]
  exact isElemWordSL3_mul (isElemWordSL3_mennickeBlock01SL_zero_right _) (isElemWordSL3_weylSL3 _)

/-- Base case `b = 1` or `b = -1`: `mennickeBlock01SL` has word length at most `4`. -/
theorem isElemWordSL3_mennickeBlock01SL_pm_one_right {a b x y : ℤ} (hb : b = 1 ∨ b = -1)
    (h : a * x + b * y = 1) : IsElemWordSL3 4 (mennickeBlock01SL h) := by
  rcases hb with rfl | rfl
  · have h0 : IsElemWordSL3 3
        (mennickeBlock01SL (show a * 0 + (1 : ℤ) * 1 = 1 by ring)) := by
      have heq :
          mennickeBlock01SL (show a * 0 + (1 : ℤ) * 1 = 1 by ring) =
            transvection (by decide : (1 : Fin 3) ≠ 0) (-1) *
              transvection (by decide : (0 : Fin 3) ≠ 1) 1 *
              transvection (by decide : (1 : Fin 3) ≠ 0) (a - 1) := by
        apply Subtype.ext; ext i j
        fin_cases i <;> fin_cases j <;>
          simp [coe_mul, coe_mennickeBlock01SL, transvection_coe,
            Matrix.mul_apply, Fin.sum_univ_three]
      rw [heq]
      exact isElemWordSL3_mul
        (isElemWordSL3_mul (isElemWordSL3_transvection _ _) (isElemWordSL3_transvection _ _))
        (isElemWordSL3_transvection _ _)
    exact isElemWordSL3_mennickeBlock01SL_change_row h h0
  · have h0 : IsElemWordSL3 3
        (mennickeBlock01SL (show a * 0 + (-1 : ℤ) * (-1) = 1 by ring)) := by
      have heq :
          mennickeBlock01SL (show a * 0 + (-1 : ℤ) * (-1) = 1 by ring) =
            transvection (by decide : (1 : Fin 3) ≠ 0) 1 *
              transvection (by decide : (0 : Fin 3) ≠ 1) (-1) *
              transvection (by decide : (1 : Fin 3) ≠ 0) (1 - a) := by
        apply Subtype.ext; ext i j
        fin_cases i <;> fin_cases j <;>
          simp [coe_mul, coe_mennickeBlock01SL, transvection_coe,
            Matrix.mul_apply, Fin.sum_univ_three]
      rw [heq]
      exact isElemWordSL3_mul
        (isElemWordSL3_mul (isElemWordSL3_transvection _ _) (isElemWordSL3_transvection _ _))
        (isElemWordSL3_transvection _ _)
    exact isElemWordSL3_mennickeBlock01SL_change_row h h0

/-- If `a ≡ 1 [ZMOD b]` or `a ≡ -1 [ZMOD b]`, then `mennickeBlock01SL` has word length at
most `6`. -/
theorem isElemWordSL3_mennickeBlock01SL_of_dvd_pm_one {a b x y : ℤ}
    (hdvd : b ∣ a - 1 ∨ b ∣ a + 1) (h : a * x + b * y = 1) :
    IsElemWordSL3 6 (mennickeBlock01SL h) := by
  rcases hdvd with ⟨k, hk⟩ | ⟨k, hk⟩
  · have ha : a = 1 + k * b := by linarith
    have h1 : IsElemWordSL3 2
        (mennickeBlock01SL (show (1 : ℤ) * 1 + b * 0 = 1 by ring)) :=
      isElemWordSL3_mennickeBlock01SL_one_left _
    have h2 : IsElemWordSL3 4
        (mennickeBlock01SL (show (1 + k * b) * x + b * y = 1 by rw [← ha]; exact h)) :=
      isElemWordSL3_mennickeBlock01SL_of_shift_left k _ _ h1
    refine isElemWordSL3_mono (by decide : 4 ≤ 6) ?_
    have heq :
        mennickeBlock01SL h =
          mennickeBlock01SL (show (1 + k * b) * x + b * y = 1 by rw [← ha]; exact h) := by
      apply Subtype.ext; ext i j; fin_cases i <;> fin_cases j <;> simp [ha]
    rwa [heq]
  · have ha : a = -1 + k * b := by linarith
    have h1 : IsElemWordSL3 4
        (mennickeBlock01SL (show (-1 : ℤ) * (-1) + b * 0 = 1 by ring)) :=
      isElemWordSL3_mennickeBlock01SL_neg_one_left _
    have h2 : IsElemWordSL3 6
        (mennickeBlock01SL (show (-1 + k * b) * x + b * y = 1 by rw [← ha]; exact h)) :=
      isElemWordSL3_mennickeBlock01SL_of_shift_left k _ _ h1
    have heq :
        mennickeBlock01SL h =
          mennickeBlock01SL (show (-1 + k * b) * x + b * y = 1 by rw [← ha]; exact h) := by
      apply Subtype.ext; ext i j; fin_cases i <;> fin_cases j <;> simp [ha]
    rwa [heq]

/-- If `b ≡ 1 [ZMOD a]` or `b ≡ -1 [ZMOD a]`, then `mennickeBlock01SL` has word length
at most `6`. -/
theorem isElemWordSL3_mennickeBlock01SL_of_dvd_pm_one_right {a b x y : ℤ}
    (hdvd : a ∣ b - 1 ∨ a ∣ b + 1) (h : a * x + b * y = 1) :
    IsElemWordSL3 6 (mennickeBlock01SL h) := by
  rcases hdvd with ⟨k, hk⟩ | ⟨k, hk⟩
  · have hb : b = 1 + k * a := by linarith
    have h1 : IsElemWordSL3 4
        (mennickeBlock01SL (show a * 0 + (1 : ℤ) * 1 = 1 by ring)) :=
      isElemWordSL3_mennickeBlock01SL_pm_one_right (Or.inl rfl) _
    have h2 : IsElemWordSL3 6
        (mennickeBlock01SL (show a * x + (1 + k * a) * y = 1 by rw [← hb]; exact h)) :=
      isElemWordSL3_mennickeBlock01SL_of_shift_right k _ _ h1
    have heq :
        mennickeBlock01SL h =
          mennickeBlock01SL (show a * x + (1 + k * a) * y = 1 by rw [← hb]; exact h) := by
      apply Subtype.ext; ext i j; fin_cases i <;> fin_cases j <;> simp [hb]
    rwa [heq]
  · have hb : b = -1 + k * a := by linarith
    have h1 : IsElemWordSL3 4
        (mennickeBlock01SL (show a * 0 + (-1 : ℤ) * (-1) = 1 by ring)) :=
      isElemWordSL3_mennickeBlock01SL_pm_one_right (Or.inr rfl) _
    have h2 : IsElemWordSL3 6
        (mennickeBlock01SL (show a * x + (-1 + k * a) * y = 1 by rw [← hb]; exact h)) :=
      isElemWordSL3_mennickeBlock01SL_of_shift_right k _ _ h1
    have heq :
        mennickeBlock01SL h =
          mennickeBlock01SL (show a * x + (-1 + k * a) * y = 1 by rw [← hb]; exact h) := by
      apply Subtype.ext; ext i j; fin_cases i <;> fin_cases j <;> simp [hb]
    rwa [heq]

private lemma coe_permCycleSL3 (h01 : (0 : Fin 3) ≠ 1) (h12 : (1 : Fin 3) ≠ 2) :
    ((weylSL3 h12 * weylSL3 h01 : SpecialLinearGroup (Fin 3) ℤ) :
      Matrix (Fin 3) (Fin 3) ℤ) =
      Matrix.of ![![0, 1, 0], ![0, 0, 1], ![1, 0, 0]] := by
  rw [coe_mul, coe_weylSL3_one_two, coe_weylSL3_zero_one]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_three]

private lemma coe_permCycleSL3_inv (h01 : (0 : Fin 3) ≠ 1) (h12 : (1 : Fin 3) ≠ 2) :
    (((weylSL3 h12 * weylSL3 h01 : SpecialLinearGroup (Fin 3) ℤ)⁻¹ :
      SpecialLinearGroup (Fin 3) ℤ) : Matrix (Fin 3) (Fin 3) ℤ) =
      Matrix.of ![![0, 0, 1], ![1, 0, 0], ![0, 1, 0]] := by
  have hmul :
      ((weylSL3 h12 * weylSL3 h01 : SpecialLinearGroup (Fin 3) ℤ) : Matrix (Fin 3) (Fin 3) ℤ) *
        Matrix.of ![![0, 0, 1], ![1, 0, 0], ![0, 1, 0]] = 1 := by
    rw [coe_permCycleSL3]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three]
  have h1 :
      (weylSL3 h12 * weylSL3 h01)⁻¹ =
        ⟨Matrix.of ![![0, 0, 1], ![1, 0, 0], ![0, 1, 0]], by decide⟩ :=
    inv_eq_of_mul_eq_one_right (Subtype.ext hmul)
  exact congrArg Subtype.val h1

private lemma mennickeBlock01SL_mul_right_identity {a b₁ b₂ x y : ℤ}
    (h : a * x + (b₁ * b₂) * y = 1) :
    let P := weylSL3 (by decide : (1 : Fin 3) ≠ 2) * weylSL3 (by decide : (0 : Fin 3) ≠ 1)
    let M₁ := mennickeBlock01SL (show a * x + b₁ * (b₂ * y) = 1 by linear_combination h)
    let M₂ := mennickeBlock01SL (show a * x + b₂ * (b₁ * y) = 1 by linear_combination h)
    let B' := mennickeBlock01SL
      (show a * (x * (1 + b₁ * b₂ * y)) + (b₁ * b₂) * (b₁ * b₂ * y ^ 2) = 1 by
        linear_combination (1 + b₁ * b₂ * y) * h)
    weylSL3 (by decide : (1 : Fin 3) ≠ 2) *
      (transvection (by decide : (2 : Fin 3) ≠ 1) (b₁ * y) *
        (M₁ * (P⁻¹ * (M₂ * (weylSL3 (by decide : (0 : Fin 3) ≠ 1))⁻¹) * P)) *
        transvection (by decide : (0 : Fin 3) ≠ 2) b₁ *
        transvection (by decide : (2 : Fin 3) ≠ 1) (b₂ * x) *
        transvection (by decide : (2 : Fin 3) ≠ 0) (-(b₂ * y))) = B' := by
  dsimp only
  apply Subtype.ext; ext i j
  have hc1 : (((weylSL3 (by decide : (1 : Fin 3) ≠ 2) *
      weylSL3 (by decide : (0 : Fin 3) ≠ 1) : SpecialLinearGroup (Fin 3) ℤ) :
      Matrix (Fin 3) (Fin 3) ℤ)) =
      Matrix.of ![![0, 1, 0], ![0, 0, 1], ![1, 0, 0]] :=
    coe_permCycleSL3 _ _
  have hc2 : ((((weylSL3 (by decide : (1 : Fin 3) ≠ 2) *
      weylSL3 (by decide : (0 : Fin 3) ≠ 1) : SpecialLinearGroup (Fin 3) ℤ)⁻¹ :
      SpecialLinearGroup (Fin 3) ℤ) : Matrix (Fin 3) (Fin 3) ℤ)) =
      Matrix.of ![![0, 0, 1], ![1, 0, 0], ![0, 1, 0]] :=
    coe_permCycleSL3_inv _ _
  rw [coe_mul, coe_mul, coe_mul, coe_mul, coe_mul, coe_mul, coe_mul, coe_mul, coe_mul,
    coe_weylSL3_one_two, hc1, hc2, coe_weylSL3_zero_one_inv]
  fin_cases i <;> fin_cases j <;>
    simp only [coe_mennickeBlock01SL, mennickeBlock01_def, transvection_coe,
      Matrix.mul_apply, Fin.sum_univ_three, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
      Fin.isValue, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_fin_one,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.add_apply,
      Matrix.one_apply, Matrix.single_apply, zero_mul, mul_zero, add_zero, zero_add,
      mul_one, one_mul, neg_mul, mul_neg, neg_neg, Fin.reduceEq, ↓reduceIte,
      and_self, and_false, false_and]
  · ring
  · ring
  · ring
  · linear_combination b₁ * b₂ * y ^ 2 * h
  · linear_combination -b₁ * b₂ * x * y * h
  · linear_combination -b₁ * y * h
  · linear_combination -b₂ * y * h
  · linear_combination x * b₂ * h
  · linear_combination h

/-- **Mennicke symbol multiplicativity (bounded word-length version)**: if `B₁(a, b₁, x₁, y₁)` and
`B₁(a, b₂, x₂, y₂)` have word lengths `N₁` and `N₂`, then `B₁(a, b₁ * b₂, x', y')` has word length
at most `N₁ + N₂ + 13`. -/
theorem isElemWordSL3_mennickeBlock01SL_mul_right {N₁ N₂ : ℕ}
    {a b₁ b₂ x₁ y₁ x₂ y₂ x' y' : ℤ}
    {h₁ : a * x₁ + b₁ * y₁ = 1} {h₂ : a * x₂ + b₂ * y₂ = 1}
    (h' : a * x' + (b₁ * b₂) * y' = 1)
    (hN₁ : IsElemWordSL3 N₁ (mennickeBlock01SL h₁))
    (hN₂ : IsElemWordSL3 N₂ (mennickeBlock01SL h₂)) :
    IsElemWordSL3 (N₁ + N₂ + 13) (mennickeBlock01SL h') := by
  have h1' : IsElemWordSL3 (N₁ + 1)
      (mennickeBlock01SL (show a * x' + b₁ * (b₂ * y') = 1 by linear_combination h')) :=
    isElemWordSL3_mennickeBlock01SL_change_row _ hN₁
  have h2' : IsElemWordSL3 (N₂ + 1)
      (mennickeBlock01SL (show a * x' + b₂ * (b₁ * y') = 1 by linear_combination h')) :=
    isElemWordSL3_mennickeBlock01SL_change_row _ hN₂
  have hw01_inv : IsElemWordSL3 3 (weylSL3 (by decide : (0 : Fin 3) ≠ 1))⁻¹ :=
    isElemWordSL3_inv (isElemWordSL3_weylSL3 _)
  have h2_mul : IsElemWordSL3 (N₂ + 1 + 3)
      (mennickeBlock01SL (show a * x' + b₂ * (b₁ * y') = 1 by linear_combination h') *
        (weylSL3 (by decide : (0 : Fin 3) ≠ 1))⁻¹) :=
    isElemWordSL3_mul h2' hw01_inv
  have hconjP : IsElemWordSL3 (N₂ + 1 + 3)
      ((weylSL3 (by decide : (1 : Fin 3) ≠ 2) * weylSL3 (by decide : (0 : Fin 3) ≠ 1))⁻¹ *
        (mennickeBlock01SL (show a * x' + b₂ * (b₁ * y') = 1 by linear_combination h') *
          (weylSL3 (by decide : (0 : Fin 3) ≠ 1))⁻¹) *
        (weylSL3 (by decide : (1 : Fin 3) ≠ 2) * weylSL3 (by decide : (0 : Fin 3) ≠ 1))) := by
    have hstep := isElemWordSL3_conj_weylSL3_zero_one_inv
      (isElemWordSL3_conj_weylSL3_one_two_inv h2_mul)
    convert hstep using 1
    simp [mul_assoc]
  have hid := mennickeBlock01SL_mul_right_identity h'
  have hB' : IsElemWordSL3 (N₁ + N₂ + 12)
      (mennickeBlock01SL
        (show a * (x' * (1 + b₁ * b₂ * y')) + (b₁ * b₂) * (b₁ * b₂ * y' ^ 2) = 1 by
          linear_combination (1 + b₁ * b₂ * y') * h')) := by
    rw [← hid]
    have hword :
        IsElemWordSL3
          (3 + (1 + ((N₁ + 1) + (N₂ + 1 + 3)) + 1 + 1 + 1))
          (weylSL3 (by decide : (1 : Fin 3) ≠ 2) *
            (transvection (by decide : (2 : Fin 3) ≠ 1) (b₁ * y') *
              (mennickeBlock01SL (show a * x' + b₁ * (b₂ * y') = 1 by linear_combination h') *
                ((weylSL3 (by decide : (1 : Fin 3) ≠ 2) *
                  weylSL3 (by decide : (0 : Fin 3) ≠ 1))⁻¹ *
                  (mennickeBlock01SL
                    (show a * x' + b₂ * (b₁ * y') = 1 by linear_combination h') *
                    (weylSL3 (by decide : (0 : Fin 3) ≠ 1))⁻¹) *
                  (weylSL3 (by decide : (1 : Fin 3) ≠ 2) *
                    weylSL3 (by decide : (0 : Fin 3) ≠ 1)))) *
              transvection (by decide : (0 : Fin 3) ≠ 2) b₁ *
              transvection (by decide : (2 : Fin 3) ≠ 1) (b₂ * x') *
              transvection (by decide : (2 : Fin 3) ≠ 0) (-(b₂ * y')))) :=
      isElemWordSL3_mul (isElemWordSL3_weylSL3 _)
        (isElemWordSL3_mul
          (isElemWordSL3_mul
            (isElemWordSL3_mul
              (isElemWordSL3_mul (isElemWordSL3_transvection _ _)
                (isElemWordSL3_mul h1' hconjP))
              (isElemWordSL3_transvection _ _))
            (isElemWordSL3_transvection _ _))
          (isElemWordSL3_transvection _ _))
    exact isElemWordSL3_mono (by omega) hword
  exact isElemWordSL3_mennickeBlock01SL_change_row h' hB'

/-- If `b ∣ a ^ 2 - 1`, then `mennickeBlock01SL` is a product of at most `25` transvections. -/
theorem isElemWordSL3_mennickeBlock01SL_of_dvd_sq_sub_one {a b x y : ℤ}
    (hdvd : b ∣ a ^ 2 - 1) (h : a * x + b * y = 1) :
    IsElemWordSL3 25 (mennickeBlock01SL h) := by
  by_cases hb0 : b = 0
  · subst hb0
    exact isElemWordSL3_mono (by decide) (isElemWordSL3_mennickeBlock01SL_zero_right h)
  · set d : ℤ := (Int.gcd b (a - 1) : ℤ)
    have hd_pos : 0 < d := Int.natCast_pos.mpr (Int.gcd_pos_of_ne_zero_left (a - 1) hb0)
    have hd_dvd_b : d ∣ b := Int.gcd_dvd_left b (a - 1)
    have hd_dvd_a : d ∣ a - 1 := Int.gcd_dvd_right b (a - 1)
    obtain ⟨r₂, hr₂⟩ := hd_dvd_b
    obtain ⟨u, hu⟩ := hd_dvd_a
    have hcop_nat : Nat.Coprime r₂.natAbs u.natAbs := by
      have hgcd_mul : Int.gcd (d * r₂) (d * u) = d.natAbs * Int.gcd r₂ u := by
        rw [Int.gcd_mul_left, Int.natAbs_natCast]
      have hgcd1 : Int.gcd (d * r₂) (d * u) = d.natAbs := by
        rw [← hr₂, ← hu]; simp [d]
      have hd_ne : d.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hd_pos.ne'
      have h1 : Int.gcd r₂ u = 1 :=
        Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hd_ne) (by linarith)
      simpa [Int.gcd] using h1
    have hcop_int : IsCoprime r₂ u := Int.isCoprime_iff_nat_coprime.mpr hcop_nat
    have hdvd_prod : d * r₂ ∣ (d * u) * (a + 1) := by
      rw [← hr₂, ← hu]
      simpa [show a ^ 2 - 1 = (a - 1) * (a + 1) by ring] using hdvd
    have hr₂_dvd_mul : r₂ ∣ u * (a + 1) := by
      obtain ⟨t, ht⟩ := hdvd_prod
      refine ⟨t, ?_⟩
      have hmul : d * (u * (a + 1)) = d * (r₂ * t) := by linear_combination ht
      exact mul_left_cancel₀ hd_pos.ne' hmul
    have hr₂_dvd : r₂ ∣ a + 1 := hcop_int.dvd_of_dvd_mul_left hr₂_dvd_mul
    have hmul_eq : a * x + (d * r₂) * y = 1 := by
      linear_combination h - y * hr₂
    have hr₁_block : IsElemWordSL3 6
        (mennickeBlock01SL (show a * x + d * (r₂ * y) = 1 by linear_combination hmul_eq)) :=
      isElemWordSL3_mennickeBlock01SL_of_dvd_pm_one (Or.inl ⟨u, hu⟩) _
    have hr₂_block : IsElemWordSL3 6
        (mennickeBlock01SL (show a * x + r₂ * (d * y) = 1 by linear_combination hmul_eq)) :=
      isElemWordSL3_mennickeBlock01SL_of_dvd_pm_one (Or.inr hr₂_dvd) _
    have hmul : IsElemWordSL3 (6 + 6 + 13) (mennickeBlock01SL hmul_eq) :=
      isElemWordSL3_mennickeBlock01SL_mul_right hmul_eq hr₁_block hr₂_block
    have heq : mennickeBlock01SL h = mennickeBlock01SL hmul_eq := by
      apply Subtype.ext; ext i j; fin_cases i <;> fin_cases j <;> simp [hr₂]
    rwa [heq]

end MennickeOps

/-! ### 3. Carter–Keller Power Lemma -/

section CarterKellerPower

private def chebyshevP (t : ℤ) : ℕ → ℤ
  | 0 => 0
  | 1 => 1
  | n + 2 => t * chebyshevP t (n + 1) - chebyshevP t n

private lemma coe_mennickeBlock01SL_pow_succ {a b x y : ℤ} (h : a * x + b * y = 1) (n : ℕ) :
    (((mennickeBlock01SL h) ^ (n + 1) : SpecialLinearGroup (Fin 3) ℤ) :
      Matrix (Fin 3) (Fin 3) ℤ) =
      mennickeBlock01
        (a * chebyshevP (a + x) (n + 1) - chebyshevP (a + x) n)
        (b * chebyshevP (a + x) (n + 1))
        (x * chebyshevP (a + x) (n + 1) - chebyshevP (a + x) n)
        (y * chebyshevP (a + x) (n + 1)) := by
  induction n with
  | zero =>
    simp [chebyshevP, coe_mennickeBlock01SL]
  | succ n ih =>
    rw [pow_succ, coe_mul, ih, coe_mennickeBlock01SL]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [mennickeBlock01_def, chebyshevP, Matrix.mul_apply, Fin.sum_univ_three,
        Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Matrix.of_apply,
        Matrix.cons_val', Matrix.cons_val_fin_one, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val, zero_mul, mul_zero, add_zero, zero_add, mul_one, neg_mul,
        mul_neg, neg_zero]
    · linear_combination -chebyshevP (a + x) (n + 1) * h
    · ring
    · ring
    · linear_combination -chebyshevP (a + x) (n + 1) * h

private lemma chebyshev_a_sub_pow_dvd {a b x y : ℤ} (h : a * x + b * y = 1) (n : ℕ) :
    b ∣ (a * chebyshevP (a + x) (n + 1) - chebyshevP (a + x) n) - a ^ (n + 1) := by
  induction n with
  | zero =>
    simp [chebyshevP]
  | succ n ih =>
    have hrec :
        a * chebyshevP (a + x) (n + 2) - chebyshevP (a + x) (n + 1) =
          (a * chebyshevP (a + x) (n + 1) - chebyshevP (a + x) n) * a -
            b * (chebyshevP (a + x) (n + 1) * y) := by
      simp only [chebyshevP]
      linear_combination chebyshevP (a + x) (n + 1) * h
    rw [hrec, pow_succ]
    have hdiff :
        (a * chebyshevP (a + x) (n + 1) - chebyshevP (a + x) n) * a -
            b * (chebyshevP (a + x) (n + 1) * y) - a ^ (n + 1) * a =
          ((a * chebyshevP (a + x) (n + 1) - chebyshevP (a + x) n) - a ^ (n + 1)) * a -
            b * (chebyshevP (a + x) (n + 1) * y) := by
      ring
    rw [hdiff]
    exact dvd_sub (dvd_mul_of_dvd_left ih a) (dvd_mul_right b _)

/-- **Carter–Keller power lemma**: for any `M = mennickeBlock01SL h` attached to `a * x + b * y = 1`
and any exponent `k : ℕ` with `a ^ k ≡ ±1 [ZMOD b]`, `M ^ k` is a product of at most `44`
elementary transvections, uniformly in `k`. -/
theorem isElemWordSL3_mennickeBlock01SL_pow_of_modEq_pm_one {a b x y : ℤ}
    (h : a * x + b * y = 1) {k : ℕ}
    (hk : a ^ k ≡ 1 [ZMOD b] ∨ a ^ k ≡ -1 [ZMOD b]) :
    IsElemWordSL3 44 ((mennickeBlock01SL h) ^ k) := by
  cases k with
  | zero =>
    rw [pow_zero]
    exact isElemWordSL3_mono (Nat.zero_le 44) isElemWordSL3_one
  | succ n =>
    set P : ℤ := chebyshevP (a + x) (n + 1)
    set Q : ℤ := chebyshevP (a + x) n
    set a' : ℤ := a * P - Q
    set x' : ℤ := x * P - Q
    have hpow := coe_mennickeBlock01SL_pow_succ h n
    have hdet : a' * x' + (b * P) * (y * P) = 1 := by
      have h1 : (mennickeBlock01 a' (b * P) x' (y * P)).det = 1 := by
        rw [← hpow]
        exact ((mennickeBlock01SL h) ^ (n + 1)).2
      simpa [det_mennickeBlock01] using h1
    have hMpow : (mennickeBlock01SL h) ^ (n + 1) = mennickeBlock01SL hdet := by
      apply Subtype.ext
      rw [coe_mennickeBlock01SL, hpow]
    have hb_dvd : b ∣ a' - 1 ∨ b ∣ a' + 1 := by
      have hsub := chebyshev_a_sub_pow_dvd h n
      rcases hk with hk1 | hk1
      · left
        have hd : b ∣ a ^ (n + 1) - 1 := by
          simpa [neg_sub] using (Int.modEq_iff_dvd.mp hk1.symm)
        have hsum : a' - 1 = (a' - a ^ (n + 1)) + (a ^ (n + 1) - 1) := by ring
        rw [hsum]
        exact dvd_add hsub hd
      · right
        have hd : b ∣ a ^ (n + 1) + 1 := by
          simpa [sub_neg_eq_add] using (Int.modEq_iff_dvd.mp hk1.symm)
        have hsum : a' + 1 = (a' - a ^ (n + 1)) + (a ^ (n + 1) + 1) := by ring
        rw [hsum]
        exact dvd_add hsub hd
    have hP_dvd : P ∣ a' ^ 2 - 1 := by
      refine ⟨a' * (a - x) - b * y * P, ?_⟩
      have hax : a' - x' = (a - x) * P := by simp [a', x']; ring
      linear_combination hdet + a' * hax
    have hb_word : IsElemWordSL3 6
        (mennickeBlock01SL (show a' * x' + b * (P * (y * P)) = 1 by linear_combination hdet)) :=
      isElemWordSL3_mennickeBlock01SL_of_dvd_pm_one hb_dvd _
    have hP_word : IsElemWordSL3 25
        (mennickeBlock01SL (show a' * x' + P * (b * (y * P)) = 1 by linear_combination hdet)) :=
      isElemWordSL3_mennickeBlock01SL_of_dvd_sq_sub_one hP_dvd _
    have hmul : IsElemWordSL3 (6 + 25 + 13) (mennickeBlock01SL hdet) :=
      isElemWordSL3_mennickeBlock01SL_mul_right hdet hb_word hP_word
    rwa [hMpow]

/-- Transposed Carter–Keller power lemma: for `M = mennickeBlock01SL h` (`a * x + b * y = 1`),
if `a ^ k ≡ ±1 [ZMOD y]`, then `M ^ k` is a product of at most `44` elementary transvections. -/
theorem isElemWordSL3_mennickeBlock01SL_pow_of_modEq_pm_one_right {a b x y : ℤ}
    (h : a * x + b * y = 1) {k : ℕ}
    (hk : a ^ k ≡ 1 [ZMOD y] ∨ a ^ k ≡ -1 [ZMOD y]) :
    IsElemWordSL3 44 ((mennickeBlock01SL h) ^ k) := by
  rw [← isElemWordSL3_transposeSL3_iff, transposeSL3_pow, transposeSL3_mennickeBlock01SL]
  have hk' : a ^ k ≡ 1 [ZMOD (-y)] ∨ a ^ k ≡ -1 [ZMOD (-y)] := by
    simpa [Int.modEq_neg] using hk
  exact isElemWordSL3_mennickeBlock01SL_pow_of_modEq_pm_one _ hk'

end CarterKellerPower

/-! ### 4. Dirichlet Reduction for Mennicke Blocks -/

section DirichletReduction

private lemma exists_prime_gt_three_modEq_two_and_zmodEq {a₁ b : ℤ} (ha₁ : a₁ ≠ 0)
    (h3 : ¬ ((3 : ℤ) ∣ a₁)) (hcop : IsCoprime a₁ b) :
    ∃ p : ℕ, Nat.Prime p ∧ 3 < p ∧ p ≡ 2 [MOD 3] ∧ (p : ℤ) ≡ b [ZMOD a₁] := by
  set m₁ : ℕ := a₁.natAbs
  have hm₁ : 0 < m₁ := Int.natAbs_pos.mpr ha₁
  have hcop_m1_3 : Nat.Coprime m₁ 3 := by
    refine ((Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 3)).mpr fun hd ↦ h3 ?_).symm
    exact Int.natCast_dvd.mpr hd
  have hm₁_pos_int : (0 : ℤ) < (m₁ : ℤ) := Int.natCast_pos.mpr hm₁
  set b₀ : ℕ := (b.emod m₁).toNat
  have hb₀_cast : (b₀ : ℤ) = b.emod m₁ :=
    Int.toNat_of_nonneg (Int.emod_nonneg b hm₁_pos_int.ne')
  have hb₀_mod : (b₀ : ℤ) ≡ b [ZMOD (m₁ : ℤ)] := by
    rw [hb₀_cast]
    exact Int.mod_modEq b m₁
  have hcop_b₀ : Nat.Coprime b₀ m₁ := by
    obtain ⟨u, v, huv⟩ := hcop
    obtain ⟨t, ht⟩ := Int.modEq_iff_dvd.mp hb₀_mod
    have his : IsCoprime (b₀ : ℤ) (m₁ : ℤ) := by
      rcases Int.natAbs_eq a₁ with ha_pos | ha_neg
      · refine ⟨v, u + v * t, ?_⟩
        linear_combination huv - v * ht - u * ha_pos
      · refine ⟨v, -u + v * t, ?_⟩
        linear_combination huv - v * ht - u * ha_neg
    have hgcd := Int.isCoprime_iff_nat_coprime.mp his
    simpa [Int.natAbs_natCast] using hgcd
  obtain ⟨c, hc₁, hc₂⟩ := Nat.chineseRemainder hcop_m1_3 b₀ 2
  have hcop_c : Nat.Coprime c (m₁ * 3) := by
    refine Nat.Coprime.mul_right ?_ ?_
    · rw [Nat.Coprime, hc₁.gcd_eq]
      exact hcop_b₀
    · rw [Nat.Coprime, hc₂.gcd_eq]
      decide
  obtain ⟨p, hp3, hp, hp_mod⟩ :=
    Nat.forall_exists_prime_gt_and_modEq 3 (Nat.mul_ne_zero hm₁.ne' (by decide)) hcop_c
  refine ⟨p, hp, hp3, (Nat.ModEq.of_mul_left m₁ hp_mod).trans hc₂, ?_⟩
  have hp_mod_m1 : p ≡ b₀ [MOD m₁] := (Nat.ModEq.of_mul_right 3 hp_mod).trans hc₁
  have hp_zmod : (p : ℤ) ≡ b [ZMOD (m₁ : ℤ)] :=
    (Int.natCast_modEq_iff.mpr hp_mod_m1).trans hb₀_mod
  exact Int.modEq_natAbs.mp hp_zmod

private lemma exists_prime_gt_three_modEq_three_and_mul_modEq_one {p r : ℕ}
    (hp3 : 3 < p) (hp_mod : p ≡ 2 [MOD 3]) (hr : Nat.Prime r) (hr_gt : 2 * p < r)
    {x₃ y₃ : ℤ} (h3 : (r : ℤ) * x₃ + (p : ℤ) * y₃ = 1) :
    ∃ q : ℕ, Nat.Prime q ∧ 3 < q ∧ q ≡ 3 [MOD 2 * (p - 1)] ∧
      ∃ u : ℤ, (r : ℤ) * u + (p : ℤ) * (q : ℤ) = 1 := by
  set M : ℕ := 2 * (p - 1)
  have hM_pos : 0 < M := by omega
  have hM_lt : M < r := by omega
  have hcop_Mr : Nat.Coprime M r :=
    (hr.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hM_pos hM_lt)).symm
  have hcop_3M : Nat.Coprime 3 M := by
    refine (by decide : Nat.Prime 3).coprime_iff_not_dvd.mpr fun hd ↦ ?_
    have hmod : p % 3 = 2 := hp_mod
    rcases (by decide : Nat.Prime 3).dvd_mul.mp hd with h2 | hp1
    · omega
    · omega
  have hr_pos_int : (0 : ℤ) < (r : ℤ) := Int.natCast_pos.mpr hr.pos
  set p_inv : ℕ := (y₃.emod r).toNat
  have hp_inv_cast : (p_inv : ℤ) = y₃.emod r :=
    Int.toNat_of_nonneg (Int.emod_nonneg y₃ hr_pos_int.ne')
  have hp_inv_mod : (p_inv : ℤ) ≡ y₃ [ZMOD (r : ℤ)] := by
    rw [hp_inv_cast]
    exact Int.mod_modEq y₃ r
  have hcop_pinv_r : Nat.Coprime p_inv r := by
    obtain ⟨t, ht⟩ := Int.modEq_iff_dvd.mp hp_inv_mod
    have his : IsCoprime (p_inv : ℤ) (r : ℤ) :=
      ⟨(p : ℤ), x₃ + (p : ℤ) * t, by linear_combination h3 - (p : ℤ) * ht⟩
    simpa [Int.natAbs_natCast] using Int.isCoprime_iff_nat_coprime.mp his
  obtain ⟨c', hc'₁, hc'₂⟩ := Nat.chineseRemainder hcop_Mr 3 p_inv
  have hcop_c' : Nat.Coprime c' (M * r) := by
    refine Nat.Coprime.mul_right ?_ ?_
    · simpa [Nat.Coprime, hc'₁.gcd_eq] using hcop_3M
    · simpa [Nat.Coprime, hc'₂.gcd_eq] using hcop_pinv_r
  obtain ⟨q, hq3, hq, hq_mod⟩ :=
    Nat.forall_exists_prime_gt_and_modEq 3 (Nat.mul_ne_zero hM_pos.ne' hr.ne_zero) hcop_c'
  have hqM : q ≡ 3 [MOD M] := (Nat.ModEq.of_mul_right r hq_mod).trans hc'₁
  have hqr : q ≡ p_inv [MOD r] := (Nat.ModEq.of_mul_left M hq_mod).trans hc'₂
  have hmod1 : (p : ℤ) * (q : ℤ) ≡ 1 [ZMOD (r : ℤ)] := by
    have hq_z : (q : ℤ) ≡ (p_inv : ℤ) [ZMOD (r : ℤ)] := Int.natCast_modEq_iff.mpr hqr
    have h1 : (p : ℤ) * y₃ ≡ 1 [ZMOD (r : ℤ)] :=
      Int.modEq_iff_dvd.mpr ⟨x₃, by linear_combination -h3⟩
    exact (Int.ModEq.mul_left (p : ℤ) (hq_z.trans hp_inv_mod)).trans h1
  obtain ⟨u, hu⟩ := Int.modEq_iff_dvd.mp hmod1
  refine ⟨q, hq, hq3, hqM, u, by linear_combination -hu⟩

private lemma isElemWordSL3_mennickeBlock01SL_of_primes {p r q : ℕ} {u : ℤ}
    (hp : Nat.Prime p) (hp3 : 3 < p) (hr : Nat.Prime r) (hrp : p < r)
    (hq : Nat.Prime q) (hq3 : 3 < q) (hq_mod : q ≡ 3 [MOD 2 * (p - 1)])
    (h4 : (r : ℤ) * u + (p : ℤ) * (q : ℤ) = 1) :
    IsElemWordSL3 88 (mennickeBlock01SL h4) := by
  have hm_eq : q % (2 * (p - 1)) = 3 % (2 * (p - 1)) := hq_mod
  have hM_gt3 : 3 < 2 * (p - 1) := by omega
  have hq_rem : q % (2 * (p - 1)) = 3 := by
    rw [hm_eq, Nat.mod_eq_of_lt hM_gt3]
  set m : ℕ := q / (2 * (p - 1))
  have hq_decomp : q = 3 + 2 * (p - 1) * m := by
    have hdiv := Nat.div_add_mod q (2 * (p - 1))
    rw [hq_rem] at hdiv
    simpa [m, Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc, Nat.add_comm] using hdiv.symm
  set k₁ : ℕ := m * (p - 1)
  set k₂ : ℕ := k₁ + 1
  have hq_sub1 : q - 1 = 2 * k₂ := by
    have hmul_comm : 2 * (p - 1) * m = 2 * (m * (p - 1)) := by ring
    rw [hq_decomp, hmul_comm]
    change (3 + 2 * k₁) - 1 = 2 * (k₁ + 1)
    omega
  have hk₁_mod : (r : ℤ) ^ k₁ ≡ 1 [ZMOD (p : ℤ)] := by
    have hcop_rp : IsCoprime (r : ℤ) (p : ℤ) := by
      have hne : p ≠ r := hrp.ne
      have hnat : Nat.Coprime r p := hr.coprime_iff_not_dvd.mpr fun hd ↦
        hne ((Nat.prime_dvd_prime_iff_eq hr hp).mp hd).symm
      exact Int.isCoprime_iff_nat_coprime.mpr (by simpa [Int.natAbs_natCast] using hnat)
    have hdvd : (p : ℤ) ∣ (r : ℤ) ^ (p - 1) - 1 := Int.prime_dvd_pow_sub_one hp hcop_rp
    have h1 : (r : ℤ) ^ (p - 1) ≡ 1 [ZMOD (p : ℤ)] := (Int.modEq_iff_dvd.mpr hdvd).symm
    simpa [k₁, mul_comm, pow_mul, one_pow] using h1.pow m
  have hk₂_mod : (r : ℤ) ^ k₂ ≡ 1 [ZMOD (q : ℤ)] ∨ (r : ℤ) ^ k₂ ≡ -1 [ZMOD (q : ℤ)] := by
    have hcop_rq : IsCoprime (r : ℤ) (q : ℤ) := ⟨u, (p : ℤ), by linear_combination h4⟩
    have hdvd : (q : ℤ) ∣ (r : ℤ) ^ (q - 1) - 1 := Int.prime_dvd_pow_sub_one hq hcop_rq
    have hfac : (r : ℤ) ^ (q - 1) - 1 = ((r : ℤ) ^ k₂ - 1) * ((r : ℤ) ^ k₂ + 1) := by
      rw [hq_sub1, mul_comm 2 k₂, pow_mul]
      ring
    rw [hfac] at hdvd
    have hq_int : Prime (q : ℤ) := Nat.prime_iff_prime_int.mp hq
    rcases hq_int.dvd_or_dvd hdvd with hminus | hplus
    · left
      exact (Int.modEq_iff_dvd.mpr hminus).symm
    · right
      exact (Int.modEq_iff_dvd.mpr (by simpa [sub_neg_eq_add] using hplus)).symm
  have hM1 : IsElemWordSL3 44 ((mennickeBlock01SL h4) ^ k₁) :=
    isElemWordSL3_mennickeBlock01SL_pow_of_modEq_pm_one h4 (Or.inl hk₁_mod)
  have hM2 : IsElemWordSL3 44 ((mennickeBlock01SL h4) ^ k₂) :=
    isElemWordSL3_mennickeBlock01SL_pow_of_modEq_pm_one_right h4 hk₂_mod
  have hM : mennickeBlock01SL h4 =
      (mennickeBlock01SL h4) ^ k₂ * ((mennickeBlock01SL h4) ^ k₁)⁻¹ := by
    rw [show k₂ = k₁ + 1 from rfl, pow_succ', mul_inv_cancel_right]
  rw [hM]
  exact isElemWordSL3_mul hM2 (isElemWordSL3_inv hM1)

/-- **Universal Mennicke block word-length bound**: for every `a b x y : ℤ` with
`a * x + b * y = 1`, `mennickeBlock01SL h` is a product of at most `92` elementary transvections. -/
theorem isElemWordSL3_mennickeBlock01SL {a b x y : ℤ} (h : a * x + b * y = 1) :
    IsElemWordSL3 92 (mennickeBlock01SL h) := by
  by_cases hb0 : b = 0
  · subst hb0
    exact isElemWordSL3_mono (by decide) (isElemWordSL3_mennickeBlock01SL_zero_right h)
  · by_cases ha0 : a = 0
    · subst ha0
      exact isElemWordSL3_mono (by decide) (isElemWordSL3_mennickeBlock01SL_zero_left h)
    · have hk₁ : ∃ k₁ : ℤ, a + k₁ * b ≠ 0 ∧ ¬ ((3 : ℤ) ∣ a + k₁ * b) := by
        by_cases h3a : (3 : ℤ) ∣ a
        · refine ⟨1, ?_, ?_⟩
          · intro h0
            have hb_eq : b = -a := by linarith
            have h3b : (3 : ℤ) ∣ b := by rw [hb_eq]; exact dvd_neg.mpr h3a
            have h31 : (3 : ℤ) ∣ (1 : ℤ) := by
              rw [← h]
              exact dvd_add (dvd_mul_of_dvd_left h3a x) (dvd_mul_of_dvd_left h3b y)
            norm_num at h31
          · intro h3ab
            have h3b : (3 : ℤ) ∣ b := by simpa using dvd_sub h3ab h3a
            have h31 : (3 : ℤ) ∣ (1 : ℤ) := by
              rw [← h]
              exact dvd_add (dvd_mul_of_dvd_left h3a x) (dvd_mul_of_dvd_left h3b y)
            norm_num at h31
        · exact ⟨0, by simpa using ha0, by simpa using h3a⟩
      obtain ⟨k₁, ha₁, h3a₁⟩ := hk₁
      set a₁ : ℤ := a + k₁ * b
      set y₁ : ℤ := y - k₁ * x
      have h1 : a₁ * x + b * y₁ = 1 := by simp only [a₁, y₁]; linear_combination h
      have hM1 : mennickeBlock01SL h * transvection (by decide : (1 : Fin 3) ≠ 0) k₁ =
          mennickeBlock01SL h1 :=
        mennickeBlock01SL_mul_transvection_one_zero h k₁
      have hcop1 : IsCoprime a₁ b := ⟨x, y₁, by rw [mul_comm x a₁, mul_comm y₁ b]; exact h1⟩
      obtain ⟨p, hp, hp3, hp_mod, hp_zmod⟩ :=
        exists_prime_gt_three_modEq_two_and_zmodEq ha₁ h3a₁ hcop1
      obtain ⟨k₂, hk₂⟩ := Int.modEq_iff_dvd.mp hp_zmod.symm
      have hp_eq : (p : ℤ) = b + k₂ * a₁ := by linear_combination hk₂
      set x₂ : ℤ := x - k₂ * y₁
      have h2 : a₁ * x₂ + (p : ℤ) * y₁ = 1 := by
        dsimp only [x₂]
        linear_combination h1 + y₁ * hp_eq
      have hM2 : mennickeBlock01SL h1 * transvection (by decide : (0 : Fin 3) ≠ 1) k₂ =
          mennickeBlock01SL h2 := by
        rw [mennickeBlock01SL_mul_transvection_zero_one h1 k₂]
        apply Subtype.ext; ext i j
        fin_cases i <;> fin_cases j <;> simp [x₂, hp_eq]
      have hcop2 : IsCoprime a₁ (p : ℤ) :=
        ⟨x₂, y₁, by rw [mul_comm x₂ a₁, mul_comm y₁ (p : ℤ)]; exact h2⟩
      obtain ⟨r, hr_gt, hr, hr_zmod⟩ :=
        Nat.forall_exists_prime_gt_and_zmodEq (2 * p) hp.ne_zero hcop2
      obtain ⟨k₃, hk₃⟩ := Int.modEq_iff_dvd.mp hr_zmod.symm
      have hr_eq : (r : ℤ) = a₁ + k₃ * (p : ℤ) := by linear_combination hk₃
      set y₃ : ℤ := y₁ - k₃ * x₂
      have h3 : (r : ℤ) * x₂ + (p : ℤ) * y₃ = 1 := by
        dsimp only [y₃]
        linear_combination h2 + x₂ * hr_eq
      have hM3 : mennickeBlock01SL h2 * transvection (by decide : (1 : Fin 3) ≠ 0) k₃ =
          mennickeBlock01SL h3 := by
        rw [mennickeBlock01SL_mul_transvection_one_zero h2 k₃]
        apply Subtype.ext; ext i j
        fin_cases i <;> fin_cases j <;> simp [y₃, hr_eq]
      obtain ⟨q, hq, hq3, hq_mod, u, h4⟩ :=
        exists_prime_gt_three_modEq_three_and_mul_modEq_one hp3 hp_mod hr hr_gt h3
      have hM4_word : IsElemWordSL3 88 (mennickeBlock01SL h4) :=
        isElemWordSL3_mennickeBlock01SL_of_primes hp hp3 hr (by omega) hq hq3 hq_mod h4
      have h34 := mennickeBlock01SL_eq_transvection_mul h3 h4
      have hM3_eq : mennickeBlock01SL h3 =
          (transvection (by decide : (1 : Fin 3) ≠ 0) (y₃ * u - x₂ * (q : ℤ)))⁻¹ *
            mennickeBlock01SL h4 := by
        rw [h34, inv_mul_cancel_left]
      have hM3_word : IsElemWordSL3 89 (mennickeBlock01SL h3) := by
        rw [hM3_eq]
        exact isElemWordSL3_mul (isElemWordSL3_inv (isElemWordSL3_transvection _ _)) hM4_word
      have hM0_eq : mennickeBlock01SL h =
          mennickeBlock01SL h3 *
            (transvection (by decide : (1 : Fin 3) ≠ 0) k₃)⁻¹ *
            (transvection (by decide : (0 : Fin 3) ≠ 1) k₂)⁻¹ *
            (transvection (by decide : (1 : Fin 3) ≠ 0) k₁)⁻¹ := by
        rw [← hM3, ← hM2, ← hM1]
        group
      rw [hM0_eq]
      exact isElemWordSL3_mul
        (isElemWordSL3_mul
          (isElemWordSL3_mul hM3_word (isElemWordSL3_inv (isElemWordSL3_transvection _ _)))
          (isElemWordSL3_inv (isElemWordSL3_transvection _ _)))
        (isElemWordSL3_inv (isElemWordSL3_transvection _ _))

end DirichletReduction

/-! ### 5. Reduction of `SL(3, ℤ)` and Universal Carter–Keller Bound -/

section UniversalReduction

private lemma mul_transvection_apply {i j : Fin 3} (hij : i ≠ j) (c : ℤ)
    (A : SpecialLinearGroup (Fin 3) ℤ) (a b : Fin 3) :
    ((A * transvection hij c : SpecialLinearGroup (Fin 3) ℤ) : Matrix (Fin 3) (Fin 3) ℤ) a b =
      if b = j then A a j + c * A a i else A a b := by
  rw [coe_mul, transvection_coe, Matrix.mul_add, Matrix.mul_one, Matrix.add_apply,
    Matrix.mul_apply, Finset.sum_eq_single i]
  · by_cases hb : b = j
    · subst hb; simp [mul_comm]
    · simp [Ne.symm hb, hb]
  · intro k _ hki
    simp [Ne.symm hki]
  · intro hi
    exact absurd (Finset.mem_univ i) hi

private lemma transvection_mul_apply {i j : Fin 3} (hij : i ≠ j) (c : ℤ)
    (A : SpecialLinearGroup (Fin 3) ℤ) (a b : Fin 3) :
    ((transvection hij c * A : SpecialLinearGroup (Fin 3) ℤ) : Matrix (Fin 3) (Fin 3) ℤ) a b =
      if a = i then A i b + c * A j b else A a b := by
  rw [coe_mul, transvection_coe, Matrix.add_mul, Matrix.one_mul, Matrix.add_apply,
    Matrix.mul_apply]
  by_cases ha : a = i
  · subst ha
    rw [Finset.sum_eq_single j]
    · simp
    · intro k _ hkj
      simp [hkj.symm]
    · intro hj
      exact absurd (Finset.mem_univ j) hj
  · simp [ha, Ne.symm ha]

private lemma exists_coprime_shift_of_unimodular {c₀ c₁ c₂ u₀ u₁ u₂ : ℤ}
    (hc1 : c₁ ≠ 0) (hunim : c₀ * u₀ + c₁ * u₁ + c₂ * u₂ = 1) :
    ∃ k : ℤ, IsCoprime (c₀ + k * c₂) c₁ := by
  set S : Finset ℕ := c₁.natAbs.primeFactors.filter (fun p ↦ ¬ ((p : ℤ) ∣ c₀))
  set k : ℤ := ∏ p ∈ S, (p : ℤ)
  refine ⟨k, Int.isCoprime_iff_nat_coprime.mpr ?_⟩
  by_contra hnot
  obtain ⟨p, hp_prime, hp_dvd_left, hp_dvd_right⟩ :=
    Nat.Prime.not_coprime_iff_dvd.mp hnot
  have hp_dvd_c1_nat : p ∣ c₁.natAbs := hp_dvd_right
  have hp_dvd_c1 : (p : ℤ) ∣ c₁ := Int.natCast_dvd.mpr hp_dvd_c1_nat
  have hp_dvd_sum : (p : ℤ) ∣ c₀ + k * c₂ := Int.natCast_dvd.mpr hp_dvd_left
  have hp_mem_pf : p ∈ c₁.natAbs.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨hp_prime, hp_dvd_c1_nat, Int.natAbs_ne_zero.mpr hc1⟩
  by_cases hp_c0 : (p : ℤ) ∣ c₀
  · have hp_not_dvd_k : ¬ ((p : ℤ) ∣ k) := by
      intro hdvd_k
      have hp_int : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp_prime
      have hdvd_elem : ∀ T : Finset ℕ, (p : ℤ) ∣ ∏ q ∈ T, (q : ℤ) → ∃ q ∈ T, (p : ℤ) ∣ (q : ℤ) := by
        intro T hT
        induction T using Finset.induction_on with
        | empty =>
          simp only [Finset.prod_empty] at hT
          exact absurd (Int.natCast_dvd.mp hT |> Nat.dvd_one.mp) hp_prime.ne_one
        | @insert a T ha ih =>
          rw [Finset.prod_insert ha] at hT
          rcases hp_int.dvd_or_dvd hT with hpa | hpT
          · exact ⟨a, Finset.mem_insert_self a T, hpa⟩
          · obtain ⟨q, hqT, hq⟩ := ih hpT
            exact ⟨q, Finset.mem_insert_of_mem hqT, hq⟩
      obtain ⟨q, hq_mem, hp_dvd_q⟩ := hdvd_elem S hdvd_k
      have hq_mem' := Finset.mem_filter.mp hq_mem
      have hq_prime : Nat.Prime q := (Nat.mem_primeFactors.mp hq_mem'.1).1
      have hpq : p = q := (Nat.prime_dvd_prime_iff_eq hp_prime hq_prime).mp
        (Int.natCast_dvd.mp hp_dvd_q)
      exact hq_mem'.2 (hpq ▸ hp_c0)
    have hp_dvd_kc2 : (p : ℤ) ∣ k * c₂ := by simpa using dvd_sub hp_dvd_sum hp_c0
    have hp_dvd_c2 : (p : ℤ) ∣ c₂ :=
      (Nat.prime_iff_prime_int.mp hp_prime).dvd_or_dvd hp_dvd_kc2 |>.resolve_left hp_not_dvd_k
    have hp_dvd_one : (p : ℤ) ∣ (1 : ℤ) := by
      rw [← hunim]
      exact dvd_add (dvd_add (dvd_mul_of_dvd_left hp_c0 u₀) (dvd_mul_of_dvd_left hp_dvd_c1 u₁))
        (dvd_mul_of_dvd_left hp_dvd_c2 u₂)
    have : p = 1 := Int.natCast_dvd.mp (by simpa using hp_dvd_one) |> Nat.dvd_one.mp
    exact hp_prime.ne_one this
  · have hp_mem_S : p ∈ S := Finset.mem_filter.mpr ⟨hp_mem_pf, hp_c0⟩
    have hp_dvd_k : (p : ℤ) ∣ k := by
      change (p : ℤ) ∣ ∏ q ∈ S, (q : ℤ)
      rw [← Finset.mul_prod_erase S (fun q ↦ (q : ℤ)) hp_mem_S]
      exact dvd_mul_right _ _
    have hp_dvd_c0 : (p : ℤ) ∣ c₀ := by
      simpa using dvd_sub hp_dvd_sum (dvd_mul_of_dvd_left hp_dvd_k c₂)
    exact hp_c0 hp_dvd_c0

private lemma exists_right_word_entry_two_two_eq_one (A : SpecialLinearGroup (Fin 3) ℤ) :
    ∃ R : SpecialLinearGroup (Fin 3) ℤ,
      IsElemWordSL3 3 R ∧
      ((A * R : SpecialLinearGroup (Fin 3) ℤ) : Matrix (Fin 3) (Fin 3) ℤ) 2 2 = 1 := by
  have hunim : A 2 0 * (A⁻¹) 0 2 + A 2 1 * (A⁻¹) 1 2 + A 2 2 * (A⁻¹) 2 2 = 1 := by
    have hmul :
        ((A : Matrix (Fin 3) (Fin 3) ℤ) *
          ((A⁻¹ : SpecialLinearGroup (Fin 3) ℤ) : Matrix (Fin 3) (Fin 3) ℤ)) 2 2 = 1 := by
      rw [← coe_mul, mul_inv_cancel, coe_one, Matrix.one_apply_eq]
    rw [Matrix.mul_apply, Fin.sum_univ_three] at hmul
    linear_combination hmul
  by_cases hc1 : A 2 1 = 0
  · set u := (A⁻¹) 0 2
    set v := (A⁻¹) 2 2
    have h02 : A 2 0 * u + A 2 2 * v = 1 := by simpa [hc1, u, v] using hunim
    set B₁ := A * transvection (by decide : (0 : Fin 3) ≠ 1) u *
      transvection (by decide : (2 : Fin 3) ≠ 1) v
    have hB1_21 : (B₁ : Matrix (Fin 3) (Fin 3) ℤ) 2 1 = 1 := by
      simp only [B₁, mul_transvection_apply, ↓reduceIte, Fin.reduceEq, hc1, zero_add]
      linear_combination h02
    have hB1_22 : (B₁ : Matrix (Fin 3) (Fin 3) ℤ) 2 2 = A 2 2 := by
      simp [B₁, mul_transvection_apply]
    refine ⟨transvection (by decide : (0 : Fin 3) ≠ 1) u *
        transvection (by decide : (2 : Fin 3) ≠ 1) v *
        transvection (by decide : (1 : Fin 3) ≠ 2) (1 - A 2 2), ?_, ?_⟩
    · exact isElemWordSL3_mul
        (isElemWordSL3_mul (isElemWordSL3_transvection _ _) (isElemWordSL3_transvection _ _))
        (isElemWordSL3_transvection _ _)
    · rw [← mul_assoc, ← mul_assoc]
      change ((B₁ * transvection (by decide : (1 : Fin 3) ≠ 2) (1 - A 2 2) :
        SpecialLinearGroup (Fin 3) ℤ) : Matrix (Fin 3) (Fin 3) ℤ) 2 2 = 1
      rw [mul_transvection_apply]
      simp [hB1_21, hB1_22]
  · obtain ⟨k, hcop⟩ := exists_coprime_shift_of_unimodular hc1 hunim
    obtain ⟨u, v, huv⟩ := hcop
    set B₁ := A * transvection (by decide : (2 : Fin 3) ≠ 0) k
    have hB1_20 : (B₁ : Matrix (Fin 3) (Fin 3) ℤ) 2 0 = A 2 0 + k * A 2 2 := by
      simp [B₁, mul_transvection_apply]
    have hB1_21 : (B₁ : Matrix (Fin 3) (Fin 3) ℤ) 2 1 = A 2 1 := by
      simp [B₁, mul_transvection_apply]
    have hB1_22 : (B₁ : Matrix (Fin 3) (Fin 3) ℤ) 2 2 = A 2 2 := by
      simp [B₁, mul_transvection_apply]
    set c₀ := (1 - A 2 2) * u
    set c₁ := (1 - A 2 2) * v
    refine ⟨transvection (by decide : (2 : Fin 3) ≠ 0) k *
        transvection (by decide : (0 : Fin 3) ≠ 2) c₀ *
        transvection (by decide : (1 : Fin 3) ≠ 2) c₁, ?_, ?_⟩
    · exact isElemWordSL3_mul
        (isElemWordSL3_mul (isElemWordSL3_transvection _ _) (isElemWordSL3_transvection _ _))
        (isElemWordSL3_transvection _ _)
    · rw [← mul_assoc, ← mul_assoc]
      change (((B₁ * transvection (by decide : (0 : Fin 3) ≠ 2) c₀) *
        transvection (by decide : (1 : Fin 3) ≠ 2) c₁ : SpecialLinearGroup (Fin 3) ℤ) :
        Matrix (Fin 3) (Fin 3) ℤ) 2 2 = 1
      rw [mul_transvection_apply]
      simp only [↓reduceIte, mul_transvection_apply, Fin.reduceEq, hB1_20, hB1_21, hB1_22]
      calc A 2 2 + c₀ * (A 2 0 + k * A 2 2) + c₁ * A 2 1
          = A 2 2 + (1 - A 2 2) * (u * (A 2 0 + k * A 2 2) + v * A 2 1) := by
              simp only [c₀, c₁]; ring
        _ = 1 := by rw [huv]; ring

/-- **Carter–Keller bounded elementary generation of `SL(3, ℤ)`**: every matrix
`A : SpecialLinearGroup (Fin 3) ℤ` is a product of at most `99` elementary transvections. -/
theorem isElemWordSL3_universal (A : SpecialLinearGroup (Fin 3) ℤ) :
    IsElemWordSL3 99 A := by
  obtain ⟨R₀, hR₀_word, hB22⟩ := exists_right_word_entry_two_two_eq_one A
  set B := A * R₀
  set R₁ := transvection (by decide : (2 : Fin 3) ≠ 0) (-B 2 0) *
    transvection (by decide : (2 : Fin 3) ≠ 1) (-B 2 1)
  have hR₁_word : IsElemWordSL3 2 R₁ :=
    isElemWordSL3_mul (isElemWordSL3_transvection _ _) (isElemWordSL3_transvection _ _)
  set C := B * R₁
  have hC20 : (C : Matrix (Fin 3) (Fin 3) ℤ) 2 0 = 0 := by
    simp [C, R₁, ← mul_assoc, mul_transvection_apply, hB22]
  have hC21 : (C : Matrix (Fin 3) (Fin 3) ℤ) 2 1 = 0 := by
    simp [C, R₁, ← mul_assoc, mul_transvection_apply, hB22]
  have hC22 : (C : Matrix (Fin 3) (Fin 3) ℤ) 2 2 = 1 := by
    simp [C, R₁, ← mul_assoc, mul_transvection_apply, hB22]
  set L := transvection (by decide : (0 : Fin 3) ≠ 2) (-C 0 2) *
    transvection (by decide : (1 : Fin 3) ≠ 2) (-C 1 2)
  have hL_word : IsElemWordSL3 2 L :=
    isElemWordSL3_mul (isElemWordSL3_transvection _ _) (isElemWordSL3_transvection _ _)
  set D := L * C
  have hD20 : (D : Matrix (Fin 3) (Fin 3) ℤ) 2 0 = 0 := by
    simp [D, L, mul_assoc, transvection_mul_apply, hC20]
  have hD21 : (D : Matrix (Fin 3) (Fin 3) ℤ) 2 1 = 0 := by
    simp [D, L, mul_assoc, transvection_mul_apply, hC21]
  have hD22 : (D : Matrix (Fin 3) (Fin 3) ℤ) 2 2 = 1 := by
    simp [D, L, mul_assoc, transvection_mul_apply, hC22]
  have hD02 : (D : Matrix (Fin 3) (Fin 3) ℤ) 0 2 = 0 := by
    simp [D, L, mul_assoc, transvection_mul_apply, hC22]
  have hD12 : (D : Matrix (Fin 3) (Fin 3) ℤ) 1 2 = 0 := by
    simp [D, L, mul_assoc, transvection_mul_apply, hC22]
  have hdet : D 0 0 * D 1 1 + D 0 1 * (-D 1 0) = 1 := by
    have h1 := D.2
    rw [Matrix.det_fin_three] at h1
    simpa [hD02, hD12, hD20, hD21, hD22, sub_eq_add_neg, mul_comm] using h1
  have hD_eq : D = mennickeBlock01SL hdet := by
    apply Subtype.ext; ext i j
    fin_cases i <;> fin_cases j <;>
      simp [coe_mennickeBlock01SL, hD02, hD12, hD20, hD21, hD22]
  have hD_word : IsElemWordSL3 92 D := by
    rw [hD_eq]
    exact isElemWordSL3_mennickeBlock01SL hdet
  have hA_eq : A = L⁻¹ * D * (R₀ * R₁)⁻¹ := by
    simp only [D, C, B, mul_assoc]
    group
  rw [hA_eq]
  exact isElemWordSL3_mul
    (isElemWordSL3_mul (isElemWordSL3_inv hL_word) hD_word)
    (isElemWordSL3_inv (isElemWordSL3_mul hR₀_word hR₁_word))

/-- **Carter–Keller bounded elementary generation of `SL(3, ℤ)` (existential form)**: there
exists a uniform bound `N : ℕ` such that every `A : SL(3, ℤ)` is a product of at most `N`
elementary transvections. -/
theorem exists_isElemWordSL3_universal :
    ∃ N : ℕ, ∀ A : SpecialLinearGroup (Fin 3) ℤ, IsElemWordSL3 N A :=
  ⟨99, isElemWordSL3_universal⟩

/-- Positive nontrivial witness: the Weyl element `weylSL3 (0 ≠ 1)` is a non-identity element of
`SL(3, ℤ)` that is an elementary word of length `3`. -/
theorem weylSL3_zero_one_ne_one_and_isElemWordSL3 :
    weylSL3 (by decide : (0 : Fin 3) ≠ 1) ≠ 1 ∧
      IsElemWordSL3 3 (weylSL3 (by decide : (0 : Fin 3) ≠ 1)) := by
  refine ⟨fun h ↦ ?_, isElemWordSL3_weylSL3 _⟩
  have h00 := congrFun (congrFun (congrArg Subtype.val h) 0) 0
  rw [coe_weylSL3_zero_one] at h00
  simp at h00

/-- **Carter–Keller bounded elementary generation of `SL(3, ℤ)` (list form)**: there exists a
uniform constant `N : ℕ` (`N = 99`) such that every `A : SpecialLinearGroup (Fin 3) ℤ` is a
product of a list of at most `N` elementary transvections `transvection hij c`. -/
theorem exists_list_elementary_sl3_int :
    ∃ N : ℕ, ∀ A : SpecialLinearGroup (Fin 3) ℤ,
      ∃ L : List ({p : Fin 3 × Fin 3 // p.1 ≠ p.2} × ℤ),
        L.length ≤ N ∧ A = (L.map fun x ↦ transvection x.1.2 x.2).prod :=
  exists_isElemWordSL3_universal

/-- Non-degenerate `[Nontrivial]` witness: the elementary one-parameter subgroup
`elementarySubgroup 3 ⟨(0, 1), _⟩` of `SL(3, ℤ)` is nontrivial. -/
theorem nontrivial_elementarySubgroup_three_zero_one :
    Nontrivial (elementarySubgroup 3 ⟨((0 : Fin 3), (1 : Fin 3)), by decide⟩) := by
  refine ⟨⟨⟨transvection (by decide : (0 : Fin 3) ≠ 1) 1,
    mem_elementarySubgroup_iff.mpr ⟨1, rfl⟩⟩, 1, fun h ↦ ?_⟩⟩
  have hval := congrArg (fun g : elementarySubgroup 3 ⟨(0, 1), by decide⟩ ↦
    ((g : SpecialLinearGroup (Fin 3) ℤ) : Matrix (Fin 3) (Fin 3) ℤ) 0 1) h
  simp [transvection_coe] at hval

end UniversalReduction

end Matrix.SpecialLinearGroup
