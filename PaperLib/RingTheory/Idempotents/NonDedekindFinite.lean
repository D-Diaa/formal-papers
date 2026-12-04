module

public import PaperLib.RingTheory.Idempotents.Equivalence
public import PaperLib.RingTheory.Idempotents.Peirce

/-!
# Matrix Corners in Non-Dedekind-Finite Rings

Let `R` be an associative unital ring. If `R` is not Dedekind-finite—that is, there exist `a, b : R`
with `a * b = 1` and `b * a ≠ 1`—then for every positive integer `n`, the elements
$$e_{i, j} := b^i (1 - b a) a^j \qquad (0 \le i, j < n)$$
satisfy the matrix-unit relations $e_{i, j} e_{m, l} = \delta_{j, m} e_{i, l}$ with nonzero
diagonal idempotents summing to an idempotent $E_n := \sum_{i = 0}^{n - 1} e_{i, i} \neq 0$.
Applying Lam's matrix ring reconstruction theorem inside the corner $E_n R E_n$ exhibits an explicit
ring isomorphism
$$E_n R E_n \simeq M_n\bigl((1 - b a) R (1 - b a)\bigr)$$
over the nontrivial base ring $(1 - b a) R (1 - b a)$. Equivalently, any ring whose nonzero
idempotent corners fail to admit $2 \times 2$ (or $n \times n$) matrix corners over nontrivial rings
is automatically Dedekind-finite.

## Main declarations

* `PaperLib.Ring.nonDedekindMatrixUnit`, `PaperLib.Ring.nonDedekindMatrixUnit_def`,
  `PaperLib.Ring.nonDedekindMatrixUnit_zero_zero`, `PaperLib.Ring.nonDedekindMatrixUnit_mul_same`,
  `PaperLib.Ring.nonDedekindMatrixUnit_mul_of_ne`, `PaperLib.Ring.nonDedekindMatrixUnit_mul_eq`:
  explicit matrix units $b^i (1 - b a) a^j$ built from a one-sided inverse pair $a b = 1$.
* `PaperLib.Ring.nonDedekindSumIdempotent`, `PaperLib.Ring.nonDedekindSumIdempotent_def`,
  `PaperLib.Ring.isIdempotentElem_nonDedekindSumIdempotent`,
  `PaperLib.Ring.nonDedekindSumIdempotent_ne_zero`, `PaperLib.Ring.nonDedekindCornerMatrixUnit`,
  `PaperLib.Ring.val_nonDedekindCornerMatrixUnit`,
  `PaperLib.Ring.isMatrixUnits_nonDedekindCornerMatrixUnit`: diagonal sum idempotent $E_n$ and
  corner matrix-unit system inside `E_n R E_n`.
* `PaperLib.Ring.isIdempotentElem_one_sub_mul`, `PaperLib.Ring.nontrivial_one_sub_mul_corner`,
  `PaperLib.Ring.nonDedekindCornerRingEquiv`, `PaperLib.Ring.val_nonDedekindCornerRingEquiv_apply`,
  `PaperLib.Ring.val_nonDedekindCornerRingEquiv_symm_apply`: canonical ring isomorphism
  $E_n R E_n \simeq+* M_n((1 - b a) R (1 - b a))$ and nontriviality of the base corner when
  $b a \neq 1$.
* `PaperLib.Ring.exists_isIdempotentElem_corner_ringEquiv_matrix_of_mul_eq_one_ne`,
  `PaperLib.Ring.exists_isIdempotentElem_corner_ringEquiv_matrix_of_not_isDedekindFiniteMonoid`,
  `PaperLib.Ring.isDedekindFiniteMonoid_of_forall_isIdempotentElem_corner_not_matrix`: general
  matrix-corner obstruction theorems for non-Dedekind-finite rings.
* `PaperLib.Ring.not_isDedekindFiniteMonoid_end_finsupp_nat_rat`,
  `PaperLib.Ring.exists_corner_ringEquiv_matrix_end_finsupp_nat_rat`: concrete witnesses in
  `Module.End ℚ (ℕ →₀ ℚ)` via the unilateral shifts `Ring.natFinsuppLeftShift` and
  `Ring.natFinsuppRightShift`.
-/

public section

open Ring

namespace PaperLib.Ring

section MatrixUnitsConstruction

variable {R : Type*} [Ring R]

/-- Given `a, b : R` with `a * b = 1`, the `(i, j)`-th matrix-unit element
`b ^ i * (1 - b * a) * a ^ j` used to embed an `n × n` matrix ring inside a corner of `R`. -/
@[expose]
def nonDedekindMatrixUnit (a b : R) (i j : ℕ) : R :=
  b ^ i * (1 - b * a) * a ^ j

/-- Definitional unfolding of `PaperLib.Ring.nonDedekindMatrixUnit`. -/
theorem nonDedekindMatrixUnit_def (a b : R) (i j : ℕ) :
    nonDedekindMatrixUnit a b i j = b ^ i * (1 - b * a) * a ^ j :=
  rfl

/-- At `(0, 0)`, `PaperLib.Ring.nonDedekindMatrixUnit a b 0 0` simplifies to `1 - b * a`. -/
@[simp, grind =]
theorem nonDedekindMatrixUnit_zero_zero (a b : R) :
    nonDedekindMatrixUnit a b 0 0 = 1 - b * a := by
  simp [nonDedekindMatrixUnit_def]

private lemma mul_pow_eq_one_of_mul_eq_one {a b : R} (hab : a * b = 1) :
    ∀ k : ℕ, a ^ k * b ^ k = 1
  | 0 => by simp
  | k + 1 => by
    rw [pow_succ', pow_succ]
    calc
      a * a ^ k * (b ^ k * b) = a * ((a ^ k * b ^ k) * b) := by simp only [mul_assoc]
      _ = a * (1 * b) := by rw [mul_pow_eq_one_of_mul_eq_one hab k]
      _ = 1 := by rw [one_mul, hab]

private lemma one_sub_mul_mul_eq_zero {a b : R} (hab : a * b = 1) :
    (1 - b * a) * b = 0 := by
  rw [sub_mul, one_mul, mul_assoc, hab, mul_one, sub_self]

private lemma mul_one_sub_mul_eq_zero {a b : R} (hab : a * b = 1) :
    a * (1 - b * a) = 0 := by
  rw [mul_sub, mul_one, ← mul_assoc, hab, one_mul, sub_self]

/-- When `a * b = 1`, the element `1 - b * a` is idempotent. -/
theorem isIdempotentElem_one_sub_mul {a b : R} (hab : a * b = 1) :
    IsIdempotentElem (1 - b * a) := by
  refine IsIdempotentElem.one_sub ?_
  rw [IsIdempotentElem, mul_assoc, ← mul_assoc a b a, hab, one_mul]

/-- If `a * b = 1`, then `nonDedekindMatrixUnit a b i j * nonDedekindMatrixUnit a b j l` collapses
to `nonDedekindMatrixUnit a b i l`. -/
theorem nonDedekindMatrixUnit_mul_same {a b : R} (hab : a * b = 1) (i j l : ℕ) :
    nonDedekindMatrixUnit a b i j * nonDedekindMatrixUnit a b j l =
      nonDedekindMatrixUnit a b i l := by
  rw [nonDedekindMatrixUnit_def, nonDedekindMatrixUnit_def, nonDedekindMatrixUnit_def]
  calc
    b ^ i * (1 - b * a) * a ^ j * (b ^ j * (1 - b * a) * a ^ l)
      = b ^ i * ((1 - b * a) * (a ^ j * b ^ j) * (1 - b * a)) * a ^ l := by
          simp only [mul_assoc]
    _ = b ^ i * ((1 - b * a) * (1 - b * a)) * a ^ l := by
          rw [mul_pow_eq_one_of_mul_eq_one hab j, mul_one]
    _ = b ^ i * (1 - b * a) * a ^ l := by
          rw [(isIdempotentElem_one_sub_mul hab).eq]

/-- If `a * b = 1` and `j ≠ m`, then `nonDedekindMatrixUnit a b i j` and
`nonDedekindMatrixUnit a b m l` multiply to `0`. -/
theorem nonDedekindMatrixUnit_mul_of_ne {a b : R} (hab : a * b = 1) (i : ℕ) {j m : ℕ}
    (l : ℕ) (hjm : j ≠ m) :
    nonDedekindMatrixUnit a b i j * nonDedekindMatrixUnit a b m l = 0 := by
  rw [nonDedekindMatrixUnit_def, nonDedekindMatrixUnit_def]
  rcases lt_trichotomy j m with hlt | rfl | hgt
  · obtain ⟨d, _⟩ := Nat.exists_eq_add_of_lt hlt
    have hm : m = j + (d + 1) := by omega
    rw [hm, pow_add, pow_succ']
    have hmid : (1 - b * a) * (a ^ j * (b ^ j * (b * b ^ d))) = 0 := by
      calc
        (1 - b * a) * (a ^ j * (b ^ j * (b * b ^ d)))
          = ((1 - b * a) * ((a ^ j * b ^ j) * b)) * b ^ d := by simp only [mul_assoc]
        _ = ((1 - b * a) * b) * b ^ d := by
            rw [mul_pow_eq_one_of_mul_eq_one hab j, one_mul]
        _ = 0 := by rw [one_sub_mul_mul_eq_zero hab, zero_mul]
    calc
      b ^ i * (1 - b * a) * a ^ j * (b ^ j * (b * b ^ d) * (1 - b * a) * a ^ l)
        = b ^ i * ((1 - b * a) * (a ^ j * (b ^ j * (b * b ^ d)))) * ((1 - b * a) * a ^ l) := by
            simp only [mul_assoc]
      _ = 0 := by rw [hmid, mul_zero, zero_mul]
  · exact absurd rfl hjm
  · obtain ⟨d, _⟩ := Nat.exists_eq_add_of_lt hgt
    have hj : j = (d + 1) + m := by omega
    rw [hj, pow_add, pow_succ]
    have hmid : a ^ d * a * a ^ m * (b ^ m * (1 - b * a)) = 0 := by
      calc
        a ^ d * a * a ^ m * (b ^ m * (1 - b * a))
          = a ^ d * (a * ((a ^ m * b ^ m) * (1 - b * a))) := by simp only [mul_assoc]
        _ = a ^ d * (a * (1 - b * a)) := by
            rw [mul_pow_eq_one_of_mul_eq_one hab m, one_mul]
        _ = 0 := by rw [mul_one_sub_mul_eq_zero hab, mul_zero]
    calc
      b ^ i * (1 - b * a) * (a ^ d * a * a ^ m) * (b ^ m * (1 - b * a) * a ^ l)
        = b ^ i * (1 - b * a) * (a ^ d * a * a ^ m * (b ^ m * (1 - b * a))) * a ^ l := by
            simp only [mul_assoc]
      _ = 0 := by rw [hmid, mul_zero, zero_mul]

/-- Kronecker-delta multiplication formula for `PaperLib.Ring.nonDedekindMatrixUnit` when
`a * b = 1`. -/
theorem nonDedekindMatrixUnit_mul_eq {a b : R} (hab : a * b = 1) (i j m l : ℕ) :
    nonDedekindMatrixUnit a b i j * nonDedekindMatrixUnit a b m l =
      if j = m then nonDedekindMatrixUnit a b i l else 0 := by
  split_ifs with hjm
  · subst hjm
    exact nonDedekindMatrixUnit_mul_same hab i j l
  · exact nonDedekindMatrixUnit_mul_of_ne hab i l hjm

/-- The sum `∑ i : Fin n, nonDedekindMatrixUnit a b i.1 i.1` of the first `n` diagonal matrix
units constructed from `a, b : R`. -/
@[expose]
def nonDedekindSumIdempotent (a b : R) (n : ℕ) : R :=
  ∑ i : Fin n, nonDedekindMatrixUnit a b i.1 i.1

/-- Definitional unfolding of `PaperLib.Ring.nonDedekindSumIdempotent`. -/
theorem nonDedekindSumIdempotent_def (a b : R) (n : ℕ) :
    nonDedekindSumIdempotent a b n = ∑ i : Fin n, nonDedekindMatrixUnit a b i.1 i.1 :=
  rfl

/-- When `a * b = 1`, `PaperLib.Ring.nonDedekindSumIdempotent a b n` is an idempotent of `R`. -/
theorem isIdempotentElem_nonDedekindSumIdempotent {a b : R} (hab : a * b = 1) (n : ℕ) :
    IsIdempotentElem (nonDedekindSumIdempotent a b n) := by
  rw [IsIdempotentElem, nonDedekindSumIdempotent_def, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum, Finset.sum_eq_single i]
  · exact nonDedekindMatrixUnit_mul_same hab i.1 i.1 i.1
  · intro j _ hji
    exact nonDedekindMatrixUnit_mul_of_ne hab i.1 j.1 (Fin.val_injective.ne hji.symm)
  · intro hi
    exact absurd (Finset.mem_univ i) hi

/-- When `a * b = 1`, `b * a ≠ 1`, and `1 ≤ n`, the sum idempotent `nonDedekindSumIdempotent a b n`
is nonzero. -/
theorem nonDedekindSumIdempotent_ne_zero {a b : R} (hab : a * b = 1) (hba : b * a ≠ 1)
    {n : ℕ} (hn : 1 ≤ n) :
    nonDedekindSumIdempotent a b n ≠ 0 := by
  intro hzero
  have hprod : (1 - b * a) * nonDedekindSumIdempotent a b n = 1 - b * a := by
    rw [nonDedekindSumIdempotent_def, Finset.mul_sum, ← nonDedekindMatrixUnit_zero_zero a b,
      Finset.sum_eq_single (⟨0, hn⟩ : Fin n)]
    · exact nonDedekindMatrixUnit_mul_same hab 0 0 0
    · intro j _ hj
      exact nonDedekindMatrixUnit_mul_of_ne hab 0 j.1 fun h0j ↦ hj (Fin.ext h0j.symm)
    · intro h0mem
      exact absurd (Finset.mem_univ _) h0mem
  rw [hzero, mul_zero] at hprod
  exact hba (sub_eq_zero.mp hprod.symm).symm

/-- The `(i, j)`-th matrix unit `nonDedekindMatrixUnit a b i.1 j.1` viewed inside the corner
`E_n R E_n` cut out by `E_n := nonDedekindSumIdempotent a b n`. -/
@[expose]
def nonDedekindCornerMatrixUnit {a b : R} (hab : a * b = 1) (n : ℕ) (i j : Fin n) :
    (isIdempotentElem_nonDedekindSumIdempotent hab n).Corner :=
  ⟨nonDedekindMatrixUnit a b i.1 j.1,
    (Subsemigroup.mem_corner_iff (isIdempotentElem_nonDedekindSumIdempotent hab n)).mpr
      ⟨by
        rw [nonDedekindSumIdempotent_def, Finset.sum_mul, Finset.sum_eq_single i]
        · exact nonDedekindMatrixUnit_mul_same hab i.1 i.1 j.1
        · intro k _ hki
          exact nonDedekindMatrixUnit_mul_of_ne hab k.1 j.1 (Fin.val_injective.ne hki)
        · intro himem
          exact absurd (Finset.mem_univ i) himem,
      by
        rw [nonDedekindSumIdempotent_def, Finset.mul_sum, Finset.sum_eq_single j]
        · exact nonDedekindMatrixUnit_mul_same hab i.1 j.1 j.1
        · intro k _ hkj
          exact nonDedekindMatrixUnit_mul_of_ne hab i.1 k.1 (Fin.val_injective.ne hkj.symm)
        · intro hjmem
          exact absurd (Finset.mem_univ j) hjmem⟩⟩

/-- Underlying ring element of `PaperLib.Ring.nonDedekindCornerMatrixUnit`. -/
@[simp, grind =]
theorem val_nonDedekindCornerMatrixUnit {a b : R} (hab : a * b = 1) (n : ℕ) (i j : Fin n) :
    (nonDedekindCornerMatrixUnit hab n i j).1 = nonDedekindMatrixUnit a b i.1 j.1 :=
  rfl

private theorem val_corner_sum {B : Type*} [NonUnitalSemiring B] {e : B} (he : IsIdempotentElem e)
    {α : Type*} (s : Finset α) (f : α → he.Corner) :
    (∑ x ∈ s, f x).1 = ∑ x ∈ s, (f x).1 := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | insert x s hx ih =>
      rw [Finset.sum_insert hx, Finset.sum_insert hx, IsIdempotentElem.Corner.val_add, ih]

/-- For `a * b = 1`, the elements `nonDedekindCornerMatrixUnit hab n` form a system of `n × n`
matrix units in `(isIdempotentElem_nonDedekindSumIdempotent hab n).Corner`. -/
theorem isMatrixUnits_nonDedekindCornerMatrixUnit {a b : R} (hab : a * b = 1) (n : ℕ) :
    IsMatrixUnits (nonDedekindCornerMatrixUnit hab n) := by
  rw [isMatrixUnits_iff]
  refine ⟨fun i j l ↦ Subtype.ext ?_, fun i j m l hjm ↦ Subtype.ext ?_, Subtype.ext ?_⟩
  · simpa using nonDedekindMatrixUnit_mul_same hab i.1 j.1 l.1
  · simpa using nonDedekindMatrixUnit_mul_of_ne hab i.1 l.1 (Fin.val_injective.ne hjm)
  · rw [IsIdempotentElem.Corner.val_one,
      val_corner_sum (isIdempotentElem_nonDedekindSumIdempotent hab n) Finset.univ]
    simp only [val_nonDedekindCornerMatrixUnit]
    rfl

end MatrixUnitsConstruction

section CornerMatrixEquiv

variable {R : Type*} [Ring R]

/-- When `a * b = 1` and `b * a ≠ 1`, the base corner `(1 - b * a) R (1 - b * a)` is nontrivial. -/
theorem nontrivial_one_sub_mul_corner {a b : R} (hab : a * b = 1) (hba : b * a ≠ 1) :
    Nontrivial (isIdempotentElem_one_sub_mul hab).Corner :=
  ⟨⟨1, 0, fun h ↦ by
    have hval := congrArg Subtype.val h
    simp only [IsIdempotentElem.Corner.val_one, IsIdempotentElem.Corner.val_zero] at hval
    exact hba (sub_eq_zero.mp hval).symm⟩⟩

/-- Canonical ring isomorphism `E_n R E_n ≃+* Matrix (Fin n) (Fin n) ((1 - b * a) R (1 - b * a))`
for any `a, b : R` with `a * b = 1` and `1 ≤ n`. -/
@[expose]
def nonDedekindCornerRingEquiv {a b : R} (hab : a * b = 1) {n : ℕ} (hn : 1 ≤ n) :
    (isIdempotentElem_nonDedekindSumIdempotent hab n).Corner ≃+*
      Matrix (Fin n) (Fin n) (isIdempotentElem_one_sub_mul hab).Corner :=
  let hE := isMatrixUnits_nonDedekindCornerMatrixUnit hab n
  let diagEquiv :
      (hE.isIdempotentElem_diag ⟨0, hn⟩).Corner ≃+* (isIdempotentElem_one_sub_mul hab).Corner :=
    { toFun := fun x ↦ ⟨x.1.1, (Subsemigroup.mem_corner_iff (isIdempotentElem_one_sub_mul hab)).mpr
        ⟨by
          have hleft := congrArg Subtype.val ((hE.isIdempotentElem_diag ⟨0, hn⟩).mul_corner_val x)
          change (nonDedekindCornerMatrixUnit hab n ⟨0, hn⟩ ⟨0, hn⟩).1 * x.1.1 = x.1.1 at hleft
          simpa using hleft,
        by
          have hright := congrArg Subtype.val ((hE.isIdempotentElem_diag ⟨0, hn⟩).corner_val_mul x)
          change x.1.1 * (nonDedekindCornerMatrixUnit hab n ⟨0, hn⟩ ⟨0, hn⟩).1 = x.1.1 at hright
          simpa using hright⟩⟩
      invFun := fun y ↦
        let e00 := nonDedekindCornerMatrixUnit hab n ⟨0, hn⟩ ⟨0, hn⟩
        let hy0 : (1 - b * a) * y.1 = y.1 := (isIdempotentElem_one_sub_mul hab).mul_corner_val y
        let hy1 : y.1 * (1 - b * a) = y.1 := (isIdempotentElem_one_sub_mul hab).corner_val_mul y
        let hyC : y.1 ∈ Subsemigroup.corner (nonDedekindSumIdempotent a b n) :=
          (Subsemigroup.mem_corner_iff (isIdempotentElem_nonDedekindSumIdempotent hab n)).mpr
            ⟨by
              calc
                nonDedekindSumIdempotent a b n * y.1
                  = nonDedekindSumIdempotent a b n * ((1 - b * a) * y.1) := by rw [hy0]
                _ = (nonDedekindSumIdempotent a b n * e00.1) * y.1 := by
                    simp only [e00, val_nonDedekindCornerMatrixUnit,
                      nonDedekindMatrixUnit_zero_zero, mul_assoc]
                _ = e00.1 * y.1 := by
                    rw [(isIdempotentElem_nonDedekindSumIdempotent hab n).mul_corner_val e00]
                _ = y.1 := by
                    simpa only [e00, val_nonDedekindCornerMatrixUnit,
                      nonDedekindMatrixUnit_zero_zero] using hy0,
            by
              calc
                y.1 * nonDedekindSumIdempotent a b n
                  = (y.1 * (1 - b * a)) * nonDedekindSumIdempotent a b n := by rw [hy1]
                _ = y.1 * ((1 - b * a) * nonDedekindSumIdempotent a b n) := by rw [mul_assoc]
                _ = y.1 * (e00.1 * nonDedekindSumIdempotent a b n) := by
                    simp only [e00, val_nonDedekindCornerMatrixUnit,
                      nonDedekindMatrixUnit_zero_zero]
                _ = y.1 * e00.1 := by
                    rw [(isIdempotentElem_nonDedekindSumIdempotent hab n).corner_val_mul e00]
                _ = y.1 := by
                    simpa only [e00, val_nonDedekindCornerMatrixUnit,
                      nonDedekindMatrixUnit_zero_zero] using hy1⟩
        ⟨⟨y.1, hyC⟩, (Subsemigroup.mem_corner_iff (hE.isIdempotentElem_diag ⟨0, hn⟩)).mpr
          ⟨Subtype.ext (by
            change (nonDedekindCornerMatrixUnit hab n ⟨0, hn⟩ ⟨0, hn⟩).1 * y.1 = y.1
            simp),
          Subtype.ext (by
            change y.1 * (nonDedekindCornerMatrixUnit hab n ⟨0, hn⟩ ⟨0, hn⟩).1 = y.1
            simp)⟩⟩
      left_inv := fun x ↦ Subtype.ext (Subtype.ext rfl)
      right_inv := fun y ↦ Subtype.ext rfl
      map_mul' := fun _ _ ↦ Subtype.ext rfl
      map_add' := fun _ _ ↦ Subtype.ext rfl }
  (hE.ringEquivMatrixCorner ⟨0, hn⟩).trans (RingEquiv.mapMatrix diagEquiv)

/-- Underlying `R`-value of entry `(i, j)` under `PaperLib.Ring.nonDedekindCornerRingEquiv`. -/
@[simp, grind =]
theorem val_nonDedekindCornerRingEquiv_apply {a b : R} (hab : a * b = 1) {n : ℕ} (hn : 1 ≤ n)
    (c : (isIdempotentElem_nonDedekindSumIdempotent hab n).Corner) (i j : Fin n) :
    (nonDedekindCornerRingEquiv hab hn c i j).1 =
      nonDedekindMatrixUnit a b 0 i.1 * c.1 * nonDedekindMatrixUnit a b j.1 0 := by
  change (nonDedekindCornerMatrixUnit hab n ⟨0, hn⟩ i * c *
    nonDedekindCornerMatrixUnit hab n j ⟨0, hn⟩).1 = _
  simp [IsIdempotentElem.Corner.val_mul]

/-- Underlying `R`-value of `(nonDedekindCornerRingEquiv hab hn).symm M`. -/
@[simp, grind =]
theorem val_nonDedekindCornerRingEquiv_symm_apply {a b : R} (hab : a * b = 1) {n : ℕ}
    (hn : 1 ≤ n) (M : Matrix (Fin n) (Fin n) (isIdempotentElem_one_sub_mul hab).Corner) :
    ((nonDedekindCornerRingEquiv hab hn).symm M).1 =
      ∑ i : Fin n, ∑ j : Fin n,
        nonDedekindMatrixUnit a b i.1 0 * (M i j).1 * nonDedekindMatrixUnit a b 0 j.1 := by
  simp only [nonDedekindCornerRingEquiv, RingEquiv.symm_trans_apply, RingEquiv.mapMatrix_symm,
    RingEquiv.mapMatrix_apply, IsMatrixUnits.ringEquivMatrixCorner_symm_apply, Matrix.map_apply]
  rw [val_corner_sum (isIdempotentElem_nonDedekindSumIdempotent hab n) Finset.univ]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [val_corner_sum (isIdempotentElem_nonDedekindSumIdempotent hab n) Finset.univ]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [IsIdempotentElem.Corner.val_mul, IsIdempotentElem.Corner.val_mul,
    val_nonDedekindCornerMatrixUnit, val_nonDedekindCornerMatrixUnit]
  rfl

end CornerMatrixEquiv

section Obstructions

universe u

/-- If `a, b : R` satisfy `a * b = 1` and `b * a ≠ 1`, then for every `n ≥ 1` there exists a nonzero
idempotent `e : R` whose corner `e R e` is isomorphic to `Matrix (Fin n) (Fin n) S` for a
nontrivial ring `S`. -/
theorem exists_isIdempotentElem_corner_ringEquiv_matrix_of_mul_eq_one_ne {R : Type u} [Ring R]
    {a b : R} (hab : a * b = 1) (hba : b * a ≠ 1) {n : ℕ} (hn : 1 ≤ n) :
    ∃ (e : R) (he : IsIdempotentElem e) (S : Type u) (_ : Ring S) (_ : Nontrivial S),
      e ≠ 0 ∧ Nonempty (he.Corner ≃+* Matrix (Fin n) (Fin n) S) :=
  ⟨nonDedekindSumIdempotent a b n, isIdempotentElem_nonDedekindSumIdempotent hab n,
    (isIdempotentElem_one_sub_mul hab).Corner, inferInstance,
    nontrivial_one_sub_mul_corner hab hba, nonDedekindSumIdempotent_ne_zero hab hba hn,
    ⟨nonDedekindCornerRingEquiv hab hn⟩⟩

/-- Any non-Dedekind-finite ring `R` contains, for every `n ≥ 1`, a nonzero idempotent `e : R`
whose corner `e R e` is isomorphic to `Matrix (Fin n) (Fin n) S` over a nontrivial ring `S`. -/
theorem exists_isIdempotentElem_corner_ringEquiv_matrix_of_not_isDedekindFiniteMonoid
    {R : Type u} [Ring R] (hnot : ¬ IsDedekindFiniteMonoid R) {n : ℕ} (hn : 1 ≤ n) :
    ∃ (e : R) (he : IsIdempotentElem e) (S : Type u) (_ : Ring S) (_ : Nontrivial S),
      e ≠ 0 ∧ Nonempty (he.Corner ≃+* Matrix (Fin n) (Fin n) S) := by
  rw [isDedekindFiniteMonoid_iff] at hnot
  push Not at hnot
  obtain ⟨a, b, hab, hba⟩ := hnot
  exact exists_isIdempotentElem_corner_ringEquiv_matrix_of_mul_eq_one_ne hab hba hn

/-- If no nonzero idempotent corner of `R` is isomorphic to `Matrix (Fin n) (Fin n) S` over a
nontrivial ring `S` (for some fixed `n ≥ 1`), then `R` is Dedekind-finite. -/
theorem isDedekindFiniteMonoid_of_forall_isIdempotentElem_corner_not_matrix
    {R : Type u} [Ring R] {n : ℕ} (hn : 1 ≤ n)
    (h : ∀ (e : R) (he : IsIdempotentElem e) (S : Type u) [Ring S] [Nontrivial S],
      e ≠ 0 → IsEmpty (he.Corner ≃+* Matrix (Fin n) (Fin n) S)) :
    IsDedekindFiniteMonoid R := by
  by_contra hnot
  obtain ⟨e, he, S, _, _, he0, ⟨φ⟩⟩ :=
    exists_isIdempotentElem_corner_ringEquiv_matrix_of_not_isDedekindFiniteMonoid hnot hn
  exact (h e he S he0).false φ

end Obstructions

section ShiftWitnesses

/-- The endomorphism ring `Module.End ℚ (ℕ →₀ ℚ)` is not Dedekind-finite, witnessed by the
unilateral shift pair `natFinsuppLeftShift * natFinsuppRightShift = 1` and
`natFinsuppRightShift * natFinsuppLeftShift ≠ 1`. -/
theorem not_isDedekindFiniteMonoid_end_finsupp_nat_rat :
    ¬ IsDedekindFiniteMonoid (Module.End ℚ (ℕ →₀ ℚ)) := fun h ↦ by
  have hproj := natFinsuppShiftProj_ne_one
  rw [natFinsuppShiftProj_def] at hproj
  exact hproj (h.mul_eq_one_symm natFinsuppLeftShift_mul_natFinsuppRightShift)

/-- Concrete non-Dedekind-finite corner witness in `Module.End ℚ (ℕ →₀ ℚ)`: for every `n ≥ 1`,
there exists a nonzero idempotent whose corner is isomorphic to `Matrix (Fin n) (Fin n) S` over a
nontrivial ring `S`. -/
theorem exists_corner_ringEquiv_matrix_end_finsupp_nat_rat {n : ℕ} (hn : 1 ≤ n) :
    ∃ (e : Module.End ℚ (ℕ →₀ ℚ)) (he : IsIdempotentElem e) (S : Type)
      (_ : Ring S) (_ : Nontrivial S),
      e ≠ 0 ∧ Nonempty (he.Corner ≃+* Matrix (Fin n) (Fin n) S) :=
  exists_isIdempotentElem_corner_ringEquiv_matrix_of_mul_eq_one_ne
    natFinsuppLeftShift_mul_natFinsuppRightShift
    (by rw [← natFinsuppShiftProj_def]; exact natFinsuppShiftProj_ne_one) hn

end ShiftWitnesses

end PaperLib.Ring
