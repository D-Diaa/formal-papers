module

public import PaperLib.RingTheory.Noncommutative.TriangularRing.GeneralizedTriangular
public import Mathlib.RingTheory.Idempotents
public import TauCeti.RingTheory.Idempotents.Corner.Basic

/-!
# Peirce Decomposition of Generalized Triangular Matrix Rings

This module develops the canonical family of orthogonal diagonal idempotents $E_{ii}$, the
elementary diagonal and strictly upper-triangular matrix units, the Peirce projections
$A_{ij} = E_{ii} A E_{jj}$, and the Peirce corner submodules $T_{ij} = E_{ii} T E_{jj}$ in a
generalized upper-triangular matrix ring `PaperLib.GeneralizedTriangular R M`.

## Main definitions

- `PaperLib.GeneralizedTriangular.diagIdem`: the $i$-th diagonal idempotent $E_{ii}$ with
  $1 \in R_i$ at $(i, i)$ and $0$ elsewhere.
- `PaperLib.GeneralizedTriangular.diagSingle` and `PaperLib.GeneralizedTriangular.offSingle`:
  elementary diagonal and strictly upper-triangular matrix units supported at a single coordinate.
- `PaperLib.GeneralizedTriangular.proj`: the $(i, j)$ Peirce projection
  $A \mapsto E_{ii} A E_{jj}$.
- `PaperLib.GeneralizedTriangular.corner`: the $(i, j)$ Peirce corner submodule
  $T_{ij} = E_{ii} T E_{jj}$ via `TauCeti.cornerSubmodule`.

## Main results

- `PaperLib.GeneralizedTriangular.completeOrthogonalIdempotents_diagIdem`: proof that
  `PaperLib.GeneralizedTriangular.diagIdem R M` is a `CompleteOrthogonalIdempotents` family in
  `PaperLib.GeneralizedTriangular R M`.
- `PaperLib.GeneralizedTriangular.sum_proj_eq`: the global Peirce decomposition
  $\sum_i \sum_j E_{ii} A E_{jj} = A$.
- `PaperLib.GeneralizedTriangular.proj_mul_eq_sum`: upper-triangular Peirce multiplication
  formula $E_{tt} (A B) E_{kk} = \sum_{t \le j \le k} (E_{tt} A E_{jj})(E_{jj} B E_{kk})$.
- `PaperLib.GeneralizedTriangular.mem_iSup_corner_iff`: characterization of membership in a
  supremum of corner submodules by vanishing of external Peirce projections.

## References

- T. Y. Lam, *A First Course in Noncommutative Rings*, 2nd ed., Springer, New York, 2001.
  DOI: 10.1007/978-1-4419-8616-0.
- T. Y. Lam, *Lectures on Modules and Rings*, Springer, New York, 1999.
  DOI: 10.1007/978-1-4612-0525-8.
- J.-H. Zhang and W.-Y. Yu, *Jordan derivations of triangular algebras*, Linear Algebra and its
  Applications (2006). DOI: 10.1016/j.laa.2006.04.015.
- A. Jabeen, *Lie (Jordan) centralizers on generalized matrix algebras*, Communications in
  Algebra (2020). DOI: 10.1080/00927872.2020.1797759.
-/

public section

namespace PaperLib

open MulOpposite

universe u v w

namespace GeneralizedTriangular

/-! ### 1. Diagonal idempotents and elementary matrix units -/

section Defs

variable {n : ℕ} {R : Fin n → Type u} {M : Fin n → Fin n → Type v}
  [∀ i, Semiring (R i)] [∀ i j, AddCommMonoid (M i j)]

variable (R M) in
/-- Diagonal idempotent matrix $E_{ii}$ with $1 \in R_i$ at $(i, i)$ and $0$ elsewhere. -/
@[expose] def diagIdem (i : Fin n) : GeneralizedTriangular R M where
  diag j := if j = i then 1 else 0
  off _ := 0

/-- Definitional unfolding of `GeneralizedTriangular.diagIdem`. -/
theorem diagIdem_def (i : Fin n) :
    diagIdem R M i = ⟨fun j ↦ if j = i then 1 else 0, fun _ ↦ 0⟩ := rfl

/-- Diagonal entry of `diagIdem R M i`. -/
@[simp, grind =] theorem diagIdem_diag (i j : Fin n) :
    (diagIdem R M i).diag j = if j = i then 1 else 0 := rfl

/-- Off-diagonal entry of `diagIdem R M i`. -/
@[simp, grind =] theorem diagIdem_off (i : Fin n) {a b : Fin n} (h : a < b) :
    (diagIdem R M i).off h = 0 := rfl

variable (M) in
/-- Matrix supported solely at diagonal block `(i, i)` with value `r : R i`. -/
@[expose] def diagSingle (i : Fin n) (r : R i) : GeneralizedTriangular R M where
  diag j := if h : j = i then h ▸ r else 0
  off _ := 0

/-- Definitional unfolding of `GeneralizedTriangular.diagSingle`. -/
theorem diagSingle_def (i : Fin n) (r : R i) :
    diagSingle M i r = ⟨fun j ↦ if h : j = i then h ▸ r else 0, fun _ ↦ 0⟩ := rfl

/-- Diagonal entry of `diagSingle M i r` at `i`. -/
@[simp, grind =] theorem diagSingle_diag_self (i : Fin n) (r : R i) :
    (diagSingle M i r).diag i = r := by
  simp [diagSingle_def]

/-- Diagonal entry of `diagSingle M i r` at `j ≠ i`. -/
@[simp, grind =] theorem diagSingle_diag_of_ne {i j : Fin n} (h : j ≠ i) (r : R i) :
    (diagSingle M i r).diag j = 0 := by
  simp [diagSingle_def, h]

/-- Off-diagonal entry of `diagSingle M i r`. -/
@[simp, grind =] theorem diagSingle_off (i : Fin n) (r : R i) {a b : Fin n} (h : a < b) :
    (diagSingle M i r).off h = 0 := rfl

/-- `diagSingle M i 1` coincides with the diagonal idempotent `diagIdem R M i`. -/
@[simp] theorem diagSingle_one (i : Fin n) :
    diagSingle M i (1 : R i) = diagIdem R M i := by
  ext j
  · by_cases h : j = i
    · subst h; simp
    · simp [h]
  · simp

/-- `diagSingle M i` is additive in `r`. -/
@[simp] theorem diagSingle_add (i : Fin n) (r s : R i) :
    diagSingle M i (r + s) = diagSingle M i r + diagSingle M i s := by
  ext j
  · by_cases h : j = i
    · subst h; simp
    · simp [h]
  · simp

variable (R) in
/-- Matrix supported solely at strictly upper-triangular slot `(i, j)` (`_h : i < j`) with value
`m : M i j`. -/
@[expose] def offSingle {i j : Fin n} (_h : i < j) (m : M i j) : GeneralizedTriangular R M where
  diag _ := 0
  off {a b} _ := if ha : a = i then if hb : b = j then ha ▸ hb ▸ m else 0 else 0

/-- Definitional unfolding of `GeneralizedTriangular.offSingle`. -/
theorem offSingle_def {i j : Fin n} (h : i < j) (m : M i j) :
    offSingle R h m =
      ⟨fun _ ↦ 0, fun {a b} _ ↦ if ha : a = i then if hb : b = j then ha ▸ hb ▸ m else 0 else 0⟩ :=
  rfl

/-- Diagonal entries of `offSingle R h m` vanish. -/
@[simp, grind =] theorem offSingle_diag {i j : Fin n} (h : i < j) (m : M i j) (a : Fin n) :
    (offSingle R h m).diag a = 0 := rfl

/-- Off-diagonal entry of `offSingle R h m` at `(i, j)`. -/
@[simp, grind =] theorem offSingle_off_self {i j : Fin n} (h : i < j) (m : M i j) :
    (offSingle R h m).off h = m := by
  simp [offSingle_def]

/-- Off-diagonal entry of `offSingle R h m` away from `(i, j)`. -/
@[simp, grind =] theorem offSingle_off_of_ne {i j a b : Fin n} (h : i < j) (hab : a < b)
    (hne : a ≠ i ∨ b ≠ j) (m : M i j) :
    (offSingle R h m).off hab = 0 := by
  rcases hne with hne | hne <;> simp [offSingle_def, hne]

/-- `offSingle R h` is additive in `m`. -/
@[simp] theorem offSingle_add {i j : Fin n} (h : i < j) (m p : M i j) :
    offSingle R h (m + p) = offSingle R h m + offSingle R h p := by
  ext a
  · simp
  · rename_i b hab
    by_cases ha : a = i
    · subst ha
      by_cases hb : b = j
      · subst hb; simp [offSingle_def]
      · simp [offSingle_def, hb]
    · simp [offSingle_def, ha]

end Defs

/-! ### 2. Idempotent orthogonality and Peirce projections -/

section PeirceAlgebra

variable {n : ℕ} {R : Fin n → Type u} {M : Fin n → Fin n → Type v}
  [∀ i, Semiring (R i)] [∀ i j, AddCommMonoid (M i j)]
  [∀ i j, Module (R i) (M i j)] [∀ i j, Module (R j)ᵐᵒᵖ (M i j)]
  [∀ i j, SMulCommClass (R i) (R j)ᵐᵒᵖ (M i j)] [TriangularMul R M]

omit [∀ i j, SMulCommClass (R i) (R j)ᵐᵒᵖ (M i j)] in
/-- Left multiplication by `diagIdem R M i` keeps row `i` and zeroes all other rows. -/
@[grind =] theorem diagIdem_mul_diag (i j : Fin n) (A : GeneralizedTriangular R M) :
    (diagIdem R M i * A).diag j = if j = i then A.diag j else 0 := by
  by_cases h : j = i
  · subst h; simp
  · simp [h]

omit [∀ i j, SMulCommClass (R i) (R j)ᵐᵒᵖ (M i j)] in
/-- Off-diagonal entry of `diagIdem R M i * A`. -/
@[grind =] theorem diagIdem_mul_off (i : Fin n) (A : GeneralizedTriangular R M)
    {a b : Fin n} (hab : a < b) :
    (diagIdem R M i * A).off hab = if a = i then A.off hab else 0 := by
  by_cases ha : a = i
  · subst ha; simp
  · simp [ha]

omit [∀ i j, SMulCommClass (R i) (R j)ᵐᵒᵖ (M i j)] in
/-- Right multiplication by `diagIdem R M j` keeps column `j` and zeroes all other columns. -/
@[grind =] theorem mul_diagIdem_diag (j i : Fin n) (A : GeneralizedTriangular R M) :
    (A * diagIdem R M j).diag i = if i = j then A.diag i else 0 := by
  by_cases h : i = j
  · subst h; simp
  · simp [h]

omit [∀ i j, SMulCommClass (R i) (R j)ᵐᵒᵖ (M i j)] in
/-- Off-diagonal entry of `A * diagIdem R M j`. -/
@[grind =] theorem mul_diagIdem_off (j : Fin n) (A : GeneralizedTriangular R M)
    {a b : Fin n} (hab : a < b) :
    (A * diagIdem R M j).off hab = if b = j then A.off hab else 0 := by
  by_cases hb : b = j
  · subst hb; simp
  · simp [hb]

/-- The diagonal idempotents `diagIdem R M` form a complete orthogonal family of idempotents. -/
theorem completeOrthogonalIdempotents_diagIdem :
    CompleteOrthogonalIdempotents (diagIdem R M) := by
  refine CompleteOrthogonalIdempotents.iff_ortho_complete.mpr ⟨fun i j hij ↦ ?_, ?_⟩
  · ext a
    · by_cases ha : a = i <;> simp [ha, hij]
    · simp
  · ext a
    · simp
    · simp

omit [∀ i j, SMulCommClass (R i) (R j)ᵐᵒᵖ (M i j)] in
/-- `diagSingle` multiplies on the `(i, i)` corner via multiplication in `R i`. -/
@[simp] theorem diagSingle_mul_diagSingle (i : Fin n) (r s : R i) :
    diagSingle M i r * diagSingle M i s = diagSingle M i (r * s) := by
  ext j
  · by_cases h : j = i
    · subst h; simp
    · simp [h]
  · simp

omit [∀ i j, SMulCommClass (R i) (R j)ᵐᵒᵖ (M i j)] in
/-- Left multiplication of `offSingle` by `diagSingle` acts via the left `R i`-module structure. -/
@[simp] theorem diagSingle_mul_offSingle {i j : Fin n} (h : i < j) (r : R i) (m : M i j) :
    diagSingle M i r * offSingle R h m = offSingle R h (r • m) := by
  ext a
  · simp
  · rename_i b hab
    by_cases ha : a = i <;> by_cases hb : b = j
    · subst ha; subst hb; simp
    · simp [ha, hb]
    · simp [ha]
    · simp [ha]

omit [∀ i j, SMulCommClass (R i) (R j)ᵐᵒᵖ (M i j)] in
/-- Right multiplication of `offSingle` by `diagSingle` acts via the right `R j`-module
structure. -/
@[simp] theorem offSingle_mul_diagSingle {i j : Fin n} (h : i < j) (m : M i j) (r : R j) :
    offSingle R h m * diagSingle M j r = offSingle R h (op r • m) := by
  ext a
  · simp
  · rename_i b hab
    by_cases ha : a = i <;> by_cases hb : b = j
    · subst ha; subst hb; simp
    · simp [ha, hb]
    · simp [ha, hb]
    · simp [ha]

omit [∀ i j, SMulCommClass (R i) (R j)ᵐᵒᵖ (M i j)] in
/-- Multiplication of `offSingle` entries along `i < j < k` uses `TriangularMul.tmul`. -/
@[simp] theorem offSingle_mul_offSingle {i j k : Fin n} (hij : i < j) (hjk : j < k)
    (m : M i j) (p : M j k) :
    offSingle R hij m * offSingle R hjk p =
      offSingle R (hij.trans hjk) (TriangularMul.tmul (R := R) (M := M) hij hjk m p) := by
  ext a
  · simp
  · rename_i b hab
    by_cases ha : a = i <;> by_cases hb : b = k
    · subst ha; subst hb
      simp only [mul_off, offSingle_diag, zero_smul, op_zero, add_zero, zero_add,
        offSingle_off_self]
      rw [Finset.sum_eq_single j]
      · simp [hij, hjk]
      · intro t _ htj
        by_cases hat : a < t <;> by_cases htb : t < b
        · simp only [hat, htb, dite_true]
          rw [offSingle_off_of_ne hij hat (Or.inr htj), map_zero, AddMonoidHom.zero_apply]
        · simp [htb]
        · simp [hat]
        · simp [hat]
      · exact fun hj ↦ absurd (Finset.mem_univ j) hj
    · simp only [mul_off, offSingle_diag, zero_smul, op_zero, add_zero, zero_add,
        offSingle_off_of_ne (hij.trans hjk) hab (Or.inr hb)]
      refine Finset.sum_eq_zero fun t _ ↦ ?_
      split_ifs with hat htb
      · rw [offSingle_off_of_ne hjk htb (Or.inr hb), map_zero]
      · rfl
      · rfl
    · simp only [mul_off, offSingle_diag, zero_smul, op_zero, add_zero, zero_add,
        offSingle_off_of_ne (hij.trans hjk) hab (Or.inl ha)]
      refine Finset.sum_eq_zero fun t _ ↦ ?_
      split_ifs with hat htb
      · rw [offSingle_off_of_ne hij hat (Or.inl ha), map_zero, AddMonoidHom.zero_apply]
      · rfl
      · rfl
    · simp only [mul_off, offSingle_diag, zero_smul, op_zero, add_zero, zero_add,
        offSingle_off_of_ne (hij.trans hjk) hab (Or.inl ha)]
      refine Finset.sum_eq_zero fun t _ ↦ ?_
      split_ifs with hat htb
      · rw [offSingle_off_of_ne hij hat (Or.inl ha), map_zero, AddMonoidHom.zero_apply]
      · rfl
      · rfl

/-- The `(i, j)` Peirce projection $A_{ij} = E_{ii} A E_{jj}$ in `GeneralizedTriangular R M`. -/
@[expose] def proj (i j : Fin n) (A : GeneralizedTriangular R M) : GeneralizedTriangular R M :=
  diagIdem R M i * A * diagIdem R M j

omit [∀ i j, SMulCommClass (R i) (R j)ᵐᵒᵖ (M i j)] in
/-- Definitional unfolding of `GeneralizedTriangular.proj`. -/
theorem proj_def (i j : Fin n) (A : GeneralizedTriangular R M) :
    proj i j A = diagIdem R M i * A * diagIdem R M j := rfl

/-- `proj i j` is additive in `A`. -/
@[simp] theorem proj_add (i j : Fin n) (A B : GeneralizedTriangular R M) :
    proj i j (A + B) = proj i j A + proj i j B := by
  simp only [proj_def, mul_add, add_mul]

/-- `proj i j 0 = 0`. -/
@[simp] theorem proj_zero (i j : Fin n) :
    proj i j (0 : GeneralizedTriangular R M) = 0 := by
  simp only [proj_def, mul_zero, zero_mul]

omit [∀ i j, SMulCommClass (R i) (R j)ᵐᵒᵖ (M i j)] in
/-- `proj i j` vanishes whenever `j < i`. -/
@[simp] theorem proj_eq_zero_of_lt {i j : Fin n} (h : j < i) (A : GeneralizedTriangular R M) :
    proj i j A = 0 := by
  ext a
  · by_cases ha : a = j
    · subst ha
      simp [proj_def, h.ne]
    · simp [proj_def, ha]
  · rename_i b hab
    by_cases ha : a = i <;> by_cases hb : b = j
    · subst ha; subst hb; exact False.elim (h.asymm hab)
    · simp [proj_def, hb]
    · simp [proj_def, ha]
    · simp [proj_def, ha]

omit [∀ i j, SMulCommClass (R i) (R j)ᵐᵒᵖ (M i j)] in
/-- For `i = j`, `proj i i A = diagSingle M i (A.diag i)`. -/
theorem proj_diag_eq (i : Fin n) (A : GeneralizedTriangular R M) :
    proj i i A = diagSingle M i (A.diag i) := by
  ext a
  · by_cases ha : a = i
    · subst ha; simp [proj_def]
    · simp [proj_def, ha]
  · rename_i b hab
    by_cases ha : a = i <;> by_cases hb : b = i
    · subst ha; subst hb; exact False.elim (hab.ne rfl)
    · simp [proj_def, hb]
    · simp [proj_def, ha]
    · simp [proj_def, ha]

omit [∀ i j, SMulCommClass (R i) (R j)ᵐᵒᵖ (M i j)] in
/-- For `i < j`, `proj i j A = offSingle R h (A.off h)`. -/
theorem proj_off_eq {i j : Fin n} (h : i < j) (A : GeneralizedTriangular R M) :
    proj i j A = offSingle R h (A.off h) := by
  ext a
  · by_cases ha : a = j
    · subst ha; simp [proj_def, h.ne']
    · simp [proj_def, ha]
  · rename_i b hab
    by_cases ha : a = i <;> by_cases hb : b = j
    · subst ha; subst hb; simp [proj_def]
    · simp [proj_def, hb, offSingle_def]
    · simp [proj_def, ha, offSingle_def]
    · simp [proj_def, ha, offSingle_def]

/-- Left multiplication by `diagIdem R M i` absorbs `proj i j A`. -/
@[simp] theorem diagIdem_mul_proj (i j : Fin n) (A : GeneralizedTriangular R M) :
    diagIdem R M i * proj i j A = proj i j A := by
  rw [proj_def, ← mul_assoc, ← mul_assoc, (completeOrthogonalIdempotents_diagIdem.idem i).eq]

/-- Right multiplication by `diagIdem R M j` absorbs `proj i j A`. -/
@[simp] theorem proj_mul_diagIdem (i j : Fin n) (A : GeneralizedTriangular R M) :
    proj i j A * diagIdem R M j = proj i j A := by
  rw [proj_def, mul_assoc, (completeOrthogonalIdempotents_diagIdem.idem j).eq]

/-- Left multiplication by `diagIdem R M k` kills `proj i j A` when `k ≠ i`. -/
@[simp] theorem diagIdem_mul_proj_of_ne {k i j : Fin n} (h : k ≠ i)
    (A : GeneralizedTriangular R M) : diagIdem R M k * proj i j A = 0 := by
  rw [proj_def, ← mul_assoc, ← mul_assoc, completeOrthogonalIdempotents_diagIdem.ortho h,
    zero_mul, zero_mul]

/-- Right multiplication by `diagIdem R M k` kills `proj i j A` when `j ≠ k`. -/
@[simp] theorem proj_mul_diagIdem_of_ne {i j k : Fin n} (h : j ≠ k)
    (A : GeneralizedTriangular R M) : proj i j A * diagIdem R M k = 0 := by
  rw [proj_def, mul_assoc, completeOrthogonalIdempotents_diagIdem.ortho h, mul_zero]

/-- Peirce decomposition `∑ i, ∑ j, proj i j A = A`. -/
theorem sum_proj_eq (A : GeneralizedTriangular R M) :
    ∑ i : Fin n, ∑ j : Fin n, proj i j A = A := by
  calc
    (∑ i : Fin n, ∑ j : Fin n, proj i j A)
      = ∑ i : Fin n, (diagIdem R M i * A) * ∑ j : Fin n, diagIdem R M j :=
        Finset.sum_congr rfl fun i _ ↦ (Finset.mul_sum _ _ _).symm
    _ = (∑ i : Fin n, diagIdem R M i) * A := by
        rw [Finset.sum_mul]
        simp only [completeOrthogonalIdempotents_diagIdem.complete, mul_one]
    _ = A := by rw [completeOrthogonalIdempotents_diagIdem.complete, one_mul]

/-- Product of Peirce projections `proj i j A * proj j' l B` vanishes when `j ≠ j'`. -/
theorem proj_mul_proj_of_ne {i j j' l : Fin n} (h : j ≠ j')
    (A B : GeneralizedTriangular R M) : proj i j A * proj j' l B = 0 := by
  calc
    proj i j A * proj j' l B
      = (proj i j A * diagIdem R M j) * (diagIdem R M j' * proj j' l B) := by
        rw [proj_mul_diagIdem, diagIdem_mul_proj]
    _ = proj i j A * (diagIdem R M j * diagIdem R M j') * proj j' l B := by
        simp only [mul_assoc]
    _ = 0 := by
        rw [completeOrthogonalIdempotents_diagIdem.ortho h, mul_zero, zero_mul]

/-- Product of matched Peirce projections lies in the `(i, l)` corner. -/
theorem proj_mul_proj_eq_proj {i j l : Fin n} (A B : GeneralizedTriangular R M) :
    proj i j A * proj j l B = proj i l (proj i j A * proj j l B) := by
  calc
    proj i j A * proj j l B
      = (diagIdem R M i * proj i j A) * (proj j l B * diagIdem R M l) := by
        rw [diagIdem_mul_proj, proj_mul_diagIdem]
    _ = proj i l (proj i j A * proj j l B) := by
        simp only [proj_def, mul_assoc]

/-- Peirce expansion of `(A * B)_{tk}`:
`proj t k (A * B) = ∑ j ∈ Finset.Icc t k, proj t j A * proj j k B`. -/
theorem proj_mul_eq_sum (A B : GeneralizedTriangular R M) {t k : Fin n} :
    proj t k (A * B) = ∑ j ∈ Finset.Icc t k, proj t j A * proj j k B := by
  have hAB : proj t k (A * B) = ∑ j : Fin n, proj t j A * proj j k B := by
    calc
      proj t k (A * B)
        = diagIdem R M t * (A * (∑ j : Fin n, diagIdem R M j) * B) * diagIdem R M k := by
          rw [completeOrthogonalIdempotents_diagIdem.complete, mul_one, proj_def]
      _ = ∑ j : Fin n, (diagIdem R M t * A * diagIdem R M j) *
            (diagIdem R M j * B * diagIdem R M k) := by
          simp only [Finset.mul_sum, Finset.sum_mul, mul_assoc]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          have hid :
              diagIdem R M j * (diagIdem R M j * (B * diagIdem R M k)) =
                diagIdem R M j * (B * diagIdem R M k) := by
            rw [← mul_assoc (diagIdem R M j), (completeOrthogonalIdempotents_diagIdem.idem j).eq]
          rw [hid]
  rw [hAB, ← Finset.sum_subset (Finset.subset_univ (Finset.Icc t k))]
  intro j _ hj
  rw [Finset.mem_Icc, not_and_or, not_le, not_le] at hj
  rcases hj with hjt | hkj
  · rw [proj_eq_zero_of_lt hjt, zero_mul]
  · rw [proj_eq_zero_of_lt hkj, mul_zero]

end PeirceAlgebra

/-! ### 3. Peirce corner submodules -/

section CornerSubmodule

variable (k : Type w) {n : ℕ} {R : Fin n → Type u} {M : Fin n → Fin n → Type v}
  [CommRing k] [∀ i, Ring (R i)] [∀ i, Algebra k (R i)]
  [∀ i j, AddCommGroup (M i j)] [∀ i j, Module (R i) (M i j)]
  [∀ i j, Module (R j)ᵐᵒᵖ (M i j)] [∀ i j, SMulCommClass (R i) (R j)ᵐᵒᵖ (M i j)]
  [∀ i j, Module k (M i j)] [∀ i j, IsScalarTower k (R i) (M i j)]
  [∀ i j, IsScalarTower k (R j)ᵐᵒᵖ (M i j)] [TriangularMul R M]

/-- The `(i, j)` Peirce corner submodule $T_{ij} = E_{ii} T E_{jj}$ inside
`GeneralizedTriangular R M`, instantiated via `TauCeti.cornerSubmodule`. -/
@[expose] def corner (i j : Fin n) : Submodule k (GeneralizedTriangular R M) :=
  TauCeti.cornerSubmodule k (diagIdem R M i) (diagIdem R M j)

/-- Definitional unfolding of `GeneralizedTriangular.corner`. -/
theorem corner_def (i j : Fin n) :
    corner k (R := R) (M := M) i j =
      TauCeti.cornerSubmodule k (diagIdem R M i) (diagIdem R M j) := rfl

variable {k}

/-- An element `X` lies in `corner k i j` if and only if
`diagIdem R M i * X * diagIdem R M j = X`. -/
@[simp, grind =] theorem mem_corner_iff {i j : Fin n} {X : GeneralizedTriangular R M} :
    X ∈ corner k (R := R) (M := M) i j ↔
      diagIdem R M i * X * diagIdem R M j = X :=
  TauCeti.mem_cornerSubmodule_iff k
    (completeOrthogonalIdempotents_diagIdem.idem i)
    (completeOrthogonalIdempotents_diagIdem.idem j)

/-- Every Peirce projection `proj i j A` lies in `corner k i j`. -/
theorem proj_mem_corner (i j : Fin n) (A : GeneralizedTriangular R M) :
    proj i j A ∈ corner k (R := R) (M := M) i j :=
  TauCeti.mul_mul_mem_cornerSubmodule k (diagIdem R M i) (diagIdem R M j) A

/-- Every `diagSingle M i r` lies in `corner k i i`. -/
theorem diagSingle_mem_corner (i : Fin n) (r : R i) :
    diagSingle M i r ∈ corner k (R := R) (M := M) i i := by
  rw [← diagSingle_diag_self (M := M) i r, ← proj_diag_eq i (diagSingle M i r)]
  exact proj_mem_corner i i (diagSingle M i r)

/-- Every `offSingle R h m` lies in `corner k i j`. -/
theorem offSingle_mem_corner {i j : Fin n} (h : i < j) (m : M i j) :
    offSingle R h m ∈ corner k (R := R) (M := M) i j := by
  rw [← offSingle_off_self (R := R) h m, ← proj_off_eq h (offSingle R h m)]
  exact proj_mem_corner i j (offSingle R h m)

/-- An element of `corner k i j` is fixed on the left by `diagIdem R M i`. -/
theorem diagIdem_mul_eq_self_of_mem_corner {i j : Fin n} {X : GeneralizedTriangular R M}
    (hX : X ∈ corner k (R := R) (M := M) i j) :
    diagIdem R M i * X = X :=
  TauCeti.mul_eq_self_of_mem_cornerSubmodule
    (completeOrthogonalIdempotents_diagIdem.idem i) hX

/-- An element of `corner k i j` is fixed on the right by `diagIdem R M j`. -/
theorem mul_diagIdem_eq_self_of_mem_corner {i j : Fin n} {X : GeneralizedTriangular R M}
    (hX : X ∈ corner k (R := R) (M := M) i j) :
    X * diagIdem R M j = X :=
  TauCeti.mul_eq_self_of_mem_cornerSubmodule_right
    (completeOrthogonalIdempotents_diagIdem.idem j) hX

/-- An element of `corner k i j` equals `proj i j X`. -/
theorem proj_eq_self_of_mem_corner {i j : Fin n} {X : GeneralizedTriangular R M}
    (hX : X ∈ corner k (R := R) (M := M) i j) :
    proj i j X = X :=
  mem_corner_iff.mp hX

/-- If `X ∈ corner k i j` and `a ≠ i`, then `diagIdem R M a * X = 0`. -/
theorem diagIdem_mul_eq_zero_of_mem_corner {a i j : Fin n} {X : GeneralizedTriangular R M}
    (hai : a ≠ i) (hX : X ∈ corner k (R := R) (M := M) i j) :
    diagIdem R M a * X = 0 := by
  rw [← diagIdem_mul_eq_self_of_mem_corner hX, ← mul_assoc,
    completeOrthogonalIdempotents_diagIdem.ortho hai, zero_mul]

/-- If `X ∈ corner k i j` and `j ≠ b`, then `X * diagIdem R M b = 0`. -/
theorem mul_diagIdem_eq_zero_of_mem_corner {i j b : Fin n} {X : GeneralizedTriangular R M}
    (hjb : j ≠ b) (hX : X ∈ corner k (R := R) (M := M) i j) :
    X * diagIdem R M b = 0 := by
  rw [← mul_diagIdem_eq_self_of_mem_corner hX, mul_assoc,
    completeOrthogonalIdempotents_diagIdem.ortho hjb, mul_zero]

/-- If `X ∈ corner k i j` and `Y ∈ corner k j' l` with `j ≠ j'`, then `X * Y = 0`. -/
theorem mul_eq_zero_of_mem_corner {i j j' l : Fin n} {X Y : GeneralizedTriangular R M}
    (hjj' : j ≠ j') (hX : X ∈ corner k (R := R) (M := M) i j)
    (hY : Y ∈ corner k (R := R) (M := M) j' l) : X * Y = 0 := by
  rw [← mul_diagIdem_eq_self_of_mem_corner hX, ← diagIdem_mul_eq_self_of_mem_corner hY]
  calc
    (X * diagIdem R M j) * (diagIdem R M j' * Y)
      = X * (diagIdem R M j * diagIdem R M j') * Y := by simp only [mul_assoc]
    _ = 0 := by rw [completeOrthogonalIdempotents_diagIdem.ortho hjj', mul_zero, zero_mul]

/-- If `X ∈ corner k i j` and `Y ∈ corner k j l`, then `X * Y ∈ corner k i l`. -/
theorem mul_mem_corner {i j l : Fin n} {X Y : GeneralizedTriangular R M}
    (hX : X ∈ corner k (R := R) (M := M) i j)
    (hY : Y ∈ corner k (R := R) (M := M) j l) :
    X * Y ∈ corner k (R := R) (M := M) i l := by
  rw [mem_corner_iff, ← mul_assoc, diagIdem_mul_eq_self_of_mem_corner hX, mul_assoc,
    mul_diagIdem_eq_self_of_mem_corner hY]

/-- Below-diagonal corners `corner k i j` (`j < i`) are `⊥`. -/
@[simp] theorem corner_eq_bot_of_lt {i j : Fin n} (h : j < i) :
    corner k (R := R) (M := M) i j = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro X hX
  rw [← mem_corner_iff.mp hX]
  exact proj_eq_zero_of_lt h X

/-- Membership in a supremum of corner submodules `⨆ p ∈ S, corner k p.1 p.2` is equivalent to
vanishing of all Peirce projections outside `S`. -/
theorem mem_iSup_corner_iff
    (S : Finset (Fin n × Fin n)) (X : GeneralizedTriangular R M) :
    X ∈ (⨆ p ∈ S, corner k (R := R) (M := M) p.1 p.2) ↔
      ∀ a b : Fin n, (a, b) ∉ S → proj a b X = 0 := by
  classical
  constructor
  · intro hX
    have hle : (⨆ p ∈ S, corner k (R := R) (M := M) p.1 p.2) ≤
        { carrier := {Y | ∀ a b : Fin n, (a, b) ∉ S → proj a b Y = 0}
          zero_mem' := fun a b _ ↦ proj_zero a b
          add_mem' := fun {Y Z} hY hZ a b hab ↦ by rw [proj_add, hY a b hab, hZ a b hab, add_zero]
          smul_mem' := fun r {Y} hY a b hab ↦ by
            rw [proj_def, Algebra.mul_smul_comm, Algebra.smul_mul_assoc, ← proj_def,
              hY a b hab, smul_zero] } := by
      refine iSup₂_le fun p hp Y hY a b hab ↦ ?_
      by_cases hpa : a = p.1
      · by_cases hpb : p.2 = b
        · exfalso
          have hp_eq : p = (a, b) := Prod.ext hpa.symm hpb
          exact hab (hp_eq ▸ hp)
        · rw [proj_def, mul_assoc, mul_diagIdem_eq_zero_of_mem_corner hpb hY, mul_zero]
      · rw [proj_def, diagIdem_mul_eq_zero_of_mem_corner hpa hY, zero_mul]
    exact hle hX
  · intro hzero
    rw [← sum_proj_eq X]
    refine Submodule.sum_mem _ fun a _ ↦ Submodule.sum_mem _ fun b _ ↦ ?_
    by_cases hab : (a, b) ∈ S
    · exact Submodule.mem_iSup_of_mem (a, b)
        (Submodule.mem_iSup_of_mem hab (proj_mem_corner a b X))
    · rw [hzero a b hab]
      exact Submodule.zero_mem _

end CornerSubmodule

end GeneralizedTriangular

end PaperLib
