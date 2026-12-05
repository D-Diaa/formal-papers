module

public import PaperLib.AlgebraicGeometry.RiemannRoch.ToddPolynomial
public import PaperLib.AlgebraicTopology.CharacteristicClass.ChernPolynomial
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Dual Jacobi–Trudi Chern Schur Determinants and Rank-Two Identities

This module develops formal graded Chern class sequences `c : ℤ → R`, dual Jacobi–Trudi Chern Schur
determinants `s_μ(c) = det (c_{μ_i + j - i})`, line-bundle, Whitney-sum, and split rank-two Chern
sequences, two-variable complete homogeneous polynomials and the classical rank-two Schur identity,
codimension-tracked products of Schur classes (`IsSchurClassProduct`), and graded rational Chow
membership.

## Main declarations

- `AlgebraicGeometry.ofNatChern`, `AlgebraicGeometry.IsNormalizedChernSeq`: zero-extended
  `ℤ`-indexed Chern sequences and normalization (`c 0 = 1`, `c k = 0` for `k < 0`).
- `AlgebraicGeometry.schurChernMatrix`, `AlgebraicGeometry.chernSchurDet`: dual Jacobi–Trudi matrix
  and determinant `s_μ(c)`, with `chernSchurDet_nil`, `chernSchurDet_singleton`,
  `chernSchurDet_pair`, `chernSchurDet_pair_of_pos`, `chernSchurDet_one_one`,
  `chernSchurDet_sub_one_succ`, `map_chernSchurDet`, rank-bound vanishing, zero-tail invariance,
  and the rank-two tridiagonal recurrence `chernSchurDet_replicate_one_add_two`.
- `AlgebraicGeometry.lineChern`, `AlgebraicGeometry.whitneyChern`, `AlgebraicGeometry.rankTwoChern`:
  line-bundle, Whitney-sum, and split rank-two Chern sequences, with bridges to
  `AlgebraicTopology.chernClass`.
- `AlgebraicGeometry.completeHomogTwo`: complete homogeneous polynomial `h_r(A, B)`, the classical
  rank-two Schur identity `chernSchurDet_rankTwoChern_replicate_one`, the line-bundle Schur formula
  `chernSchurDet_lineChern_of_pairwise`, telescoping `sub_mul_completeHomogTwo`,
  `sub_sq_mul_completeHomogTwo`, and `sub_sq_mul_pow_mul_completeHomogTwo`.
- `AlgebraicGeometry.IsSchurClassProduct`, `AlgebraicGeometry.chernSchurDet_mem_of_isGradedRatChow`:
  codimension-tracked products of partition Schur classes and `IsGradedRatChow` membership.
-/

@[expose] public section

namespace AlgebraicGeometry

section ZeroChernDefs

variable {R : Type*} [Zero R]

/-- Extend a `ℕ`-indexed Chern sequence `c₀ : ℕ → R` to `ℤ → R` by zero on negative degrees. -/
def ofNatChern (c₀ : ℕ → R) : ℤ → R
  | Int.ofNat k => c₀ k
  | Int.negSucc _ => 0

lemma ofNatChern_def (c₀ : ℕ → R) (k : ℤ) :
    ofNatChern c₀ k = match k with | Int.ofNat n => c₀ n | Int.negSucc _ => 0 := rfl

@[simp, grind =] lemma ofNatChern_natCast (c₀ : ℕ → R) (k : ℕ) : ofNatChern c₀ (k : ℤ) = c₀ k := rfl

@[simp, grind =] lemma ofNatChern_negSucc (c₀ : ℕ → R) (k : ℕ) :
    ofNatChern c₀ (Int.negSucc k) = 0 := rfl

@[simp, grind =] lemma ofNatChern_zero (c₀ : ℕ → R) : ofNatChern c₀ 0 = c₀ 0 := rfl

@[simp, grind =] lemma ofNatChern_one (c₀ : ℕ → R) : ofNatChern c₀ 1 = c₀ 1 := rfl

@[simp, grind =] theorem ofNatChern_of_neg (c₀ : ℕ → R) {k : ℤ} (hk : k < 0) :
    ofNatChern c₀ k = 0 := by
  cases k with
  | ofNat n => exact absurd hk (not_lt.mpr (Int.natCast_nonneg n))
  | negSucc _ => rfl

end ZeroChernDefs

section NormalizedChernSeq

variable {R : Type*} [Zero R] [One R]

/-- Predicate asserting that `c : ℤ → R` satisfies `c 0 = 1` and `c k = 0` for all `k < 0`. -/
def IsNormalizedChernSeq (c : ℤ → R) : Prop := c 0 = 1 ∧ ∀ k < 0, c k = 0

lemma isNormalizedChernSeq_def (c : ℤ → R) :
    IsNormalizedChernSeq c = (c 0 = 1 ∧ ∀ k < 0, c k = 0) := rfl

@[grind =] theorem isNormalizedChernSeq_iff (c : ℤ → R) :
    IsNormalizedChernSeq c ↔ c 0 = 1 ∧ ∀ k < 0, c k = 0 := Iff.rfl

/-- The degree-`0` class of a normalized Chern sequence equals `1`. -/
theorem IsNormalizedChernSeq.zero {c : ℤ → R} (hc : IsNormalizedChernSeq c) : c 0 = 1 := hc.1

/-- Negative-degree classes of a normalized Chern sequence vanish. -/
theorem IsNormalizedChernSeq.of_neg {c : ℤ → R} (hc : IsNormalizedChernSeq c) {k : ℤ} (hk : k < 0) :
    c k = 0 := hc.2 k hk

/-- A normalized Chern sequence agrees with `ofNatChern` applied to its `ℕ`-restriction. -/
theorem IsNormalizedChernSeq.eq_ofNatChern {c : ℤ → R} (hc : IsNormalizedChernSeq c) :
    c = ofNatChern (fun k : ℕ ↦ c k) := by
  funext k; cases k with
  | ofNat _ => rfl
  | negSucc n => exact hc.of_neg (Int.negSucc_lt_zero n)

@[simp, grind =] theorem isNormalizedChernSeq_ofNatChern_iff (c₀ : ℕ → R) :
    IsNormalizedChernSeq (ofNatChern c₀) ↔ c₀ 0 = 1 :=
  ⟨fun h ↦ h.zero, fun h ↦ ⟨h, fun _ hk ↦ ofNatChern_of_neg c₀ hk⟩⟩

/-- Formal Chern sequence of a line bundle with first Chern class `A`. -/
def lineChern (A : R) : ℤ → R
  | 0 => 1
  | 1 => A
  | _ => 0

lemma lineChern_def (A : R) (k : ℤ) :
    lineChern A k = match k with | 0 => 1 | 1 => A | _ => 0 := rfl

@[simp, grind =] lemma lineChern_zero (A : R) : lineChern A 0 = 1 := rfl

@[simp, grind =] lemma lineChern_one (A : R) : lineChern A 1 = A := rfl

@[simp, grind =] lemma lineChern_two (A : R) : lineChern A 2 = 0 := rfl

/-- `lineChern A` vanishes on negative degrees. -/
theorem lineChern_of_neg (A : R) {k : ℤ} (hk : k < 0) : lineChern A k = 0 := by
  cases k with
  | ofNat n => exact absurd hk (not_lt.mpr (Int.natCast_nonneg n))
  | negSucc _ => rfl

/-- `lineChern A` vanishes for all `k > 1`. -/
theorem lineChern_of_one_lt (A : R) {k : ℤ} (hk : 1 < k) : lineChern A k = 0 := by
  match k with
  | Int.ofNat 0 | Int.ofNat 1 => norm_num at hk
  | Int.ofNat (_ + 2) => rfl
  | Int.negSucc n => exact absurd (lt_trans (Int.negSucc_lt_zero n) zero_lt_one) (not_lt_of_gt hk)

/-- `lineChern A` vanishes for all `k ≥ 2`. -/
theorem lineChern_of_two_le (A : R) {k : ℤ} (hk : 2 ≤ k) : lineChern A k = 0 :=
  lineChern_of_one_lt A (by omega)

@[simp] theorem isNormalizedChernSeq_lineChern (A : R) : IsNormalizedChernSeq (lineChern A) :=
  ⟨rfl, fun _ hk ↦ lineChern_of_neg A hk⟩

end NormalizedChernSeq

section RankTwoChernDefs

variable {R : Type*} [Zero R] [One R] [Add R] [Mul R]

/-- Formal Chern sequence of a split rank-two bundle `L_A ⊕ L_B` with Chern roots `A, B`. -/
def rankTwoChern (A B : R) : ℤ → R
  | 0 => 1
  | 1 => A + B
  | 2 => A * B
  | _ => 0

lemma rankTwoChern_def (A B : R) (k : ℤ) :
    rankTwoChern A B k = match k with | 0 => 1 | 1 => A + B | 2 => A * B | _ => 0 := rfl

@[simp, grind =] lemma rankTwoChern_zero (A B : R) : rankTwoChern A B 0 = 1 := rfl

@[simp, grind =] lemma rankTwoChern_one (A B : R) : rankTwoChern A B 1 = A + B := rfl

@[simp, grind =] lemma rankTwoChern_two (A B : R) : rankTwoChern A B 2 = A * B := rfl

@[simp, grind =] lemma rankTwoChern_three (A B : R) : rankTwoChern A B 3 = 0 := rfl

/-- `rankTwoChern A B` vanishes on negative degrees. -/
theorem rankTwoChern_of_neg (A B : R) {k : ℤ} (hk : k < 0) : rankTwoChern A B k = 0 := by
  cases k with
  | ofNat n => exact absurd hk (not_lt.mpr (Int.natCast_nonneg n))
  | negSucc _ => rfl

/-- `rankTwoChern A B` vanishes above degree `2`. -/
theorem rankTwoChern_of_two_lt (A B : R) {k : ℤ} (hk : 2 < k) : rankTwoChern A B k = 0 := by
  match k with
  | Int.ofNat 0 | Int.ofNat 1 | Int.ofNat 2 => norm_num at hk
  | Int.ofNat (_ + 3) => rfl
  | Int.negSucc n =>
    exact absurd (lt_trans (Int.negSucc_lt_zero n) (by decide : (0 : ℤ) < 2)) (not_lt_of_gt hk)

@[simp] theorem isNormalizedChernSeq_rankTwoChern (A B : R) :
    IsNormalizedChernSeq (rankTwoChern A B) := ⟨rfl, fun _ hk ↦ rankTwoChern_of_neg A B hk⟩

end RankTwoChernDefs

section SchurChernMatrix

/-- Dual Jacobi–Trudi Chern matrix `(c_{μ_i + j - i})_{0 ≤ i, j < μ.length}`. -/
def schurChernMatrix {R : Type*} (c : ℤ → R) (μ : List ℕ) :
    Matrix (Fin μ.length) (Fin μ.length) R :=
  Matrix.of fun i j ↦ c ((μ.get i : ℤ) + (j : ℤ) - (i : ℤ))

lemma schurChernMatrix_def {R : Type*} (c : ℤ → R) (μ : List ℕ) :
    schurChernMatrix c μ =
      Matrix.of fun i j : Fin μ.length ↦ c ((μ.get i : ℤ) + (j : ℤ) - (i : ℤ)) := rfl

@[simp, grind =] lemma schurChernMatrix_apply {R : Type*} (c : ℤ → R) (μ : List ℕ)
    (i j : Fin μ.length) :
    schurChernMatrix c μ i j = c ((μ.get i : ℤ) + (j : ℤ) - (i : ℤ)) := rfl

/-- Pointwise function application commutes with `schurChernMatrix`. -/
theorem map_schurChernMatrix {R S : Type*} (f : R → S) (c : ℤ → R) (μ : List ℕ) :
    (schurChernMatrix c μ).map f = schurChernMatrix (f ∘ c) μ := rfl

/-- For `p + 2 ≤ q`, the two-element list `[q - 1, p + 1]` is nonincreasing (a partition). -/
theorem pairwise_ge_sub_one_succ {p q : ℕ} (hpq : p + 2 ≤ q) :
    ([q - 1, p + 1] : List ℕ).Pairwise (· ≥ ·) :=
  List.pairwise_cons.mpr ⟨fun _ hx ↦ by rw [List.mem_singleton.mp hx]; omega,
    List.pairwise_singleton _ _⟩

/-- For `1 ≤ q`, the codimension (sum of parts) of `[q - 1, p + 1]` equals `p + q`. -/
theorem sum_sub_one_succ {p q : ℕ} (hq : 1 ≤ q) : ([q - 1, p + 1] : List ℕ).sum = p + q := by
  simp only [List.sum_cons, List.sum_nil, add_zero]; omega

end SchurChernMatrix

section CommRingSchurDet

variable {R S : Type*} [CommRing R] [CommRing S]

/-- Dual Jacobi–Trudi Chern Schur determinant `s_μ(c) = det (c_{μ_i + j - i})`. -/
def chernSchurDet (c : ℤ → R) (μ : List ℕ) : R := (schurChernMatrix c μ).det

lemma chernSchurDet_def (c : ℤ → R) (μ : List ℕ) :
    chernSchurDet c μ = (schurChernMatrix c μ).det := rfl

private lemma chernSchurDet_eq_det_of_length (c : ℤ → R) (μ : List ℕ) {n : ℕ}
    (hn : μ.length = n) (M : Matrix (Fin n) (Fin n) R)
    (hM : ∀ i j : Fin n, M i j = c ((μ[i.val]'(by omega) : ℤ) + (j : ℤ) - (i : ℤ))) :
    chernSchurDet c μ = M.det := by
  rw [chernSchurDet_def, ← Matrix.det_reindex_self (finCongr hn)]; congr 1; ext i j
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, finCongr_symm,
    schurChernMatrix_apply, List.get_eq_getElem, hM]; rfl

/-- Extensionality of `chernSchurDet` under pointwise equality of Chern sequences. -/
theorem chernSchurDet_congr {c₁ c₂ : ℤ → R} (h : ∀ k : ℤ, c₁ k = c₂ k) (μ : List ℕ) :
    chernSchurDet c₁ μ = chernSchurDet c₂ μ := by
  rw [chernSchurDet_def, chernSchurDet_def]; congr 1; ext i j; exact h _

/-- The empty partition has Schur determinant `1`. -/
@[simp, grind =] theorem chernSchurDet_nil (c : ℤ → R) : chernSchurDet c [] = 1 :=
  Matrix.det_fin_zero

/-- A singleton partition `[b]` has Schur determinant `c b`. -/
@[simp, grind =] theorem chernSchurDet_singleton (c : ℤ → R) (b : ℕ) :
    chernSchurDet c [b] = c b := by
  rw [chernSchurDet_def, Matrix.det_fin_one, schurChernMatrix_apply]; simp

/-- The singleton Schur class `s_{(1)}` of `lineChern A` recovers `A`. -/
@[grind =] theorem chernSchurDet_lineChern_singleton_one (A : R) :
    chernSchurDet (lineChern A) [1] = A := by rw [chernSchurDet_singleton]; exact lineChern_one A

/-- Two-part dual Jacobi–Trudi determinant `s_{(a, b)}(c) = c_a c_b - c_{a + 1} c_{b - 1}`. -/
theorem chernSchurDet_pair (c : ℤ → R) (a b : ℕ) :
    chernSchurDet c [a, b] = c a * c b - c (a + 1) * c ((b : ℤ) - 1) := by
  rw [chernSchurDet_def, Matrix.det_fin_two]; simp [schurChernMatrix_apply]

/-- Two-part Schur determinant with `ℕ`-cast subtraction when `1 ≤ b`. -/
theorem chernSchurDet_pair_of_pos (c : ℤ → R) (a : ℕ) {b : ℕ} (hb : 1 ≤ b) :
    chernSchurDet c [a, b] = c a * c b - c (a + 1) * c (b - 1 : ℕ) := by
  rw [chernSchurDet_pair, Nat.cast_sub hb, Nat.cast_one]

/-- Specialization `s_{(1, 1)}(c) = c_1^2 - c_2` whenever `c 0 = 1`. -/
@[simp, grind =] theorem chernSchurDet_one_one {c : ℤ → R} (hc0 : c 0 = 1) :
    chernSchurDet c [1, 1] = c 1 ^ 2 - c 2 := by rw [chernSchurDet_pair]; norm_num [hc0, sq]

/-- Lambda-balancing determinant: for `p + 2 ≤ q`,
`s_{(q - 1, p + 1)}(c) = c_{p + 1} c_{q - 1} - c_p c_q`. -/
theorem chernSchurDet_sub_one_succ (c : ℤ → R) {p q : ℕ} (hpq : p + 2 ≤ q) :
    chernSchurDet c [q - 1, p + 1] = c (p + 1) * c (q - 1 : ℕ) - c p * c q := by
  rw [chernSchurDet_pair, show ((q - 1 : ℕ) : ℤ) + 1 = (q : ℤ) by omega,
    show ((p + 1 : ℕ) : ℤ) - 1 = (p : ℤ) by omega,
    show ((p + 1 : ℕ) : ℤ) = (p : ℤ) + 1 by omega]; ring

/-- Ring-homomorphism functoriality of `chernSchurDet`. -/
theorem map_chernSchurDet (f : R →+* S) (c : ℤ → R) (μ : List ℕ) :
    f (chernSchurDet c μ) = chernSchurDet (f ∘ c) μ := by
  rw [chernSchurDet_def, chernSchurDet_def, f.map_det, ← map_schurChernMatrix]; rfl

/-- Rank-bound vanishing: if `c k = 0` for all `k > e` and `e < a`, then `s_{a :: μ}(c) = 0`. -/
theorem chernSchurDet_cons_eq_zero_of_lt {e a : ℕ} {c : ℤ → R}
    (hc : ∀ k : ℤ, (e : ℤ) < k → c k = 0) (ha : e < a) (μ : List ℕ) :
    chernSchurDet c (a :: μ) = 0 := by
  rw [chernSchurDet_def]
  refine Matrix.det_eq_zero_of_row_eq_zero (0 : Fin (a :: μ).length) fun j ↦ ?_
  rw [schurChernMatrix_apply, show (a :: μ).get (0 : Fin (a :: μ).length) = a from rfl]
  simp only [Fin.val_zero, CharP.cast_eq_zero, sub_zero]; exact hc _ (by omega)

/-- Partition rank-bound vanishing: if `c k = 0` for all `k > e`, `μ.Pairwise (· ≥ ·)`, and some
part `b ∈ μ` satisfies `e < b`, then `s_μ(c) = 0`. -/
theorem chernSchurDet_eq_zero_of_mem_of_pairwise {e : ℕ} {c : ℤ → R}
    (hc : ∀ k : ℤ, (e : ℤ) < k → c k = 0) {μ : List ℕ} (hμ : μ.Pairwise (· ≥ ·))
    {b : ℕ} (hb : b ∈ μ) (hbe : e < b) : chernSchurDet c μ = 0 := by
  cases μ with
  | nil => simp at hb
  | cons a t =>
    rw [List.pairwise_cons] at hμ; rw [List.mem_cons] at hb
    exact chernSchurDet_cons_eq_zero_of_lt hc
      (hb.elim (fun h ↦ h ▸ hbe) (fun hbt ↦ lt_of_lt_of_le hbe (hμ.1 b hbt))) t

/-- Zero-tail invariance: appending a trailing `0` part leaves `chernSchurDet` unchanged for any
normalized Chern sequence. -/
theorem chernSchurDet_append_zero {c : ℤ → R} (hc : IsNormalizedChernSeq c) (μ : List ℕ) :
    chernSchurDet c (μ ++ [0]) = chernSchurDet c μ := by
  let M : Matrix (Fin (μ.length + 1)) (Fin (μ.length + 1)) R :=
    Matrix.of fun i j ↦ c (((μ ++ [0])[i.val]'(by simp; omega) : ℤ) + (j : ℤ) - (i : ℤ))
  rw [chernSchurDet_eq_det_of_length c (μ ++ [0]) (by simp) M (fun _ _ ↦ rfl),
    Matrix.det_succ_row M (Fin.last μ.length)]
  have hidx : (μ ++ [0])[μ.length]'(by simp) = 0 := by simp
  rw [Finset.sum_eq_single (Fin.last μ.length)]
  · have hlast : M (Fin.last μ.length) (Fin.last μ.length) = 1 := by
      simp only [M, Matrix.of_apply, Fin.val_last, hidx, CharP.cast_eq_zero, zero_add, sub_self,
        hc.zero]
    have hpow : (-1 : R) ^ ((Fin.last μ.length : ℕ) + (Fin.last μ.length : ℕ)) = 1 := by
      simp only [Fin.val_last]; exact Even.neg_one_pow ⟨μ.length, rfl⟩
    rw [hpow, hlast, one_mul, one_mul, chernSchurDet_def]; congr 1; ext i j
    simp only [M, Matrix.submatrix_apply, Matrix.of_apply, Fin.succAbove_last, Fin.val_castSucc,
      schurChernMatrix_apply, List.get_eq_getElem, List.getElem_append_left i.isLt]
  · intro j _ hj
    have hne : j.val ≠ μ.length := fun h ↦ hj (Fin.ext h)
    have hzero : M (Fin.last μ.length) j = 0 := by
      simp only [M, Matrix.of_apply, Fin.val_last, hidx, CharP.cast_eq_zero, zero_add]
      exact hc.of_neg (by have := j.isLt; omega)
    rw [hzero, mul_zero, zero_mul]
  · intro hmem; exact (hmem (Finset.mem_univ _)).elim

/-- Appending any finite block of trailing zeros leaves `chernSchurDet` unchanged. -/
theorem chernSchurDet_append_replicate_zero {c : ℤ → R} (hc : IsNormalizedChernSeq c)
    (μ : List ℕ) (k : ℕ) : chernSchurDet c (μ ++ List.replicate k 0) = chernSchurDet c μ := by
  induction k with
  | zero => simp
  | succ k ih => rw [List.replicate_succ', ← List.append_assoc, chernSchurDet_append_zero hc, ih]

@[simp, grind =] theorem chernSchurDet_replicate_zero {c : ℤ → R} (hc : IsNormalizedChernSeq c)
    (k : ℕ) : chernSchurDet c (List.replicate k 0) = 1 := by
  simpa using chernSchurDet_append_replicate_zero hc [] k

private def tridiagMatrix (c : ℤ → R) (n : ℕ) : Matrix (Fin n) (Fin n) R :=
  Matrix.of fun i j ↦ c (1 + (j : ℤ) - (i : ℤ))

private lemma chernSchurDet_replicate_one_eq_det (c : ℤ → R) (n : ℕ) :
    chernSchurDet c (List.replicate n 1) = (tridiagMatrix c n).det :=
  chernSchurDet_eq_det_of_length c (List.replicate n 1) List.length_replicate
    (tridiagMatrix c n) fun _ _ ↦ by simp [tridiagMatrix]

/-- Tridiagonal recurrence for column Schur classes `s_{(1^r)}(c)` of a normalized Chern sequence
vanishing above degree `2`: `s_{(1^{r+2})}(c) = c_1 s_{(1^{r+1})}(c) - c_2 s_{(1^r)}(c)`. -/
theorem chernSchurDet_replicate_one_add_two {c : ℤ → R} (hc : IsNormalizedChernSeq c)
    (hc_rank : ∀ k : ℤ, 2 < k → c k = 0) (r : ℕ) :
    chernSchurDet c (List.replicate (r + 2) 1) =
      c 1 * chernSchurDet c (List.replicate (r + 1) 1) -
        c 2 * chernSchurDet c (List.replicate r 1) := by
  rw [chernSchurDet_replicate_one_eq_det, chernSchurDet_replicate_one_eq_det,
    chernSchurDet_replicate_one_eq_det, Matrix.det_succ_row_zero,
    Fin.sum_univ_succ, Fin.sum_univ_succ]
  have htail : ∀ j : Fin r,
      (-1 : R) ^ ((j.succ.succ : Fin (r + 2)) : ℕ) * tridiagMatrix c (r + 2) 0 j.succ.succ *
        ((tridiagMatrix c (r + 2)).submatrix Fin.succ j.succ.succ.succAbove).det = 0 := fun j ↦ by
    have hzero : tridiagMatrix c (r + 2) 0 j.succ.succ = 0 := by
      simp only [tridiagMatrix, Matrix.of_apply, Fin.val_zero, Fin.val_succ, CharP.cast_eq_zero,
        sub_zero]; exact hc_rank _ (by omega)
    rw [hzero, mul_zero, zero_mul]
  rw [Finset.sum_eq_zero (fun j _ ↦ htail j), add_zero]
  have hsub0 : (tridiagMatrix c (r + 2)).submatrix Fin.succ (0 : Fin (r + 2)).succAbove =
      tridiagMatrix c (r + 1) := by
    ext i j; simp only [Matrix.submatrix_apply, Fin.succAbove_zero, tridiagMatrix, Matrix.of_apply,
      Fin.val_succ]; congr 1; omega
  have hsub1 : ((tridiagMatrix c (r + 2)).submatrix Fin.succ
      (Fin.succ (0 : Fin (r + 1))).succAbove).det = (tridiagMatrix c r).det := by
    set N := (tridiagMatrix c (r + 2)).submatrix Fin.succ (Fin.succ (0 : Fin (r + 1))).succAbove
    have hsa0 : (Fin.succ (0 : Fin (r + 1))).succAbove (0 : Fin (r + 1)) = 0 := by
      simp [Fin.succAbove]
    rw [Matrix.det_succ_column_zero N, Fin.sum_univ_succ]
    have hcol : ∀ i : Fin r,
        (-1 : R) ^ (i.succ : ℕ) * N i.succ 0 * (N.submatrix i.succ.succAbove Fin.succ).det = 0 :=
      fun i ↦ by
        have hzero : N i.succ 0 = 0 := by
          simp only [N, Matrix.submatrix_apply, hsa0, tridiagMatrix, Matrix.of_apply, Fin.val_zero,
            Fin.val_succ]; exact hc.of_neg (by omega)
        rw [hzero, mul_zero, zero_mul]
    rw [Finset.sum_eq_zero (fun i _ ↦ hcol i), add_zero]
    have hN00 : N 0 0 = 1 := by
      simp only [N, Matrix.submatrix_apply, hsa0, tridiagMatrix, Matrix.of_apply, Fin.val_zero,
        Fin.val_succ, CharP.cast_eq_zero, add_zero]; norm_num [hc.zero]
    have hminor : N.submatrix Fin.succ Fin.succ = tridiagMatrix c r := by
      ext i j
      have hsa : (Fin.succ (0 : Fin (r + 1))).succAbove j.succ = j.succ.succ :=
        Fin.succAbove_of_le_castSucc _ _ (by simp [Fin.le_iff_val_le_val])
      simp only [N, Matrix.submatrix_apply, hsa, tridiagMatrix, Matrix.of_apply, Fin.val_succ]
      congr 1; omega
    simp [Fin.succAbove_zero, hN00, hminor]
  have hM00 : tridiagMatrix c (r + 2) 0 0 = c 1 := by simp [tridiagMatrix]
  have hM01 : tridiagMatrix c (r + 2) 0 (Fin.succ 0) = c 2 := by simp [tridiagMatrix]
  rw [hsub0, hsub1, hM00, hM01]
  simp only [Fin.val_zero, Fin.val_succ, zero_add, pow_zero, pow_one, one_mul]; ring

end CommRingSchurDet

section SemiringWhitneyAndCompleteHomog

variable {R S : Type*} [Semiring R] [Semiring S]

/-- Ring-homomorphism functoriality of `ofNatChern`. -/
theorem map_ofNatChern (f : R →+* S) (c₀ : ℕ → R) :
    f ∘ ofNatChern c₀ = ofNatChern (f ∘ c₀) := by funext k; cases k <;> simp

/-- Ring homomorphisms preserve normalized Chern sequences. -/
theorem IsNormalizedChernSeq.map {c : ℤ → R} (hc : IsNormalizedChernSeq c) (f : R →+* S) :
    IsNormalizedChernSeq (f ∘ c) :=
  ⟨by simp [hc.zero], fun k hk ↦ by simp [hc.of_neg hk]⟩

/-- Ring-homomorphism functoriality of `lineChern`. -/
theorem map_lineChern (f : R →+* S) (A : R) : f ∘ lineChern A = lineChern (f A) := by
  funext k; match k with
  | Int.ofNat 0 => exact map_one f
  | Int.ofNat 1 => rfl
  | Int.ofNat (_ + 2) | Int.negSucc _ => exact map_zero f

/-- Formal Whitney-sum convolution `(c ⋆ d)_k = ∑_{i=0}^k c_i d_{k-i}` (`0` for `k < 0`). -/
def whitneyChern (c d : ℤ → R) (k : ℤ) : R :=
  if k < 0 then 0 else ∑ i ∈ Finset.range (k.toNat + 1), c i * d (k - i)

lemma whitneyChern_def (c d : ℤ → R) (k : ℤ) :
    whitneyChern c d k =
      if k < 0 then 0 else ∑ i ∈ Finset.range (k.toNat + 1), c i * d (k - i) := rfl

@[simp, grind =] theorem whitneyChern_of_neg (c d : ℤ → R) {k : ℤ} (hk : k < 0) :
    whitneyChern c d k = 0 := by simp [whitneyChern_def, hk]

/-- Evaluation of `whitneyChern` on a nonnegative integer `k`. -/
theorem whitneyChern_of_nonneg (c d : ℤ → R) {k : ℤ} (hk : 0 ≤ k) :
    whitneyChern c d k = ∑ i ∈ Finset.range (k.toNat + 1), c i * d (k - i) := by
  simp [whitneyChern_def, not_lt.mpr hk]

/-- Evaluation of `whitneyChern` on a natural number `n : ℕ`. -/
theorem whitneyChern_natCast (c d : ℤ → R) (n : ℕ) :
    whitneyChern c d n = ∑ i ∈ Finset.range (n + 1), c i * d ((n - i : ℕ) : ℤ) := by
  rw [whitneyChern_of_nonneg c d (Int.natCast_nonneg n), Int.toNat_natCast]
  exact Finset.sum_congr rfl fun i hi ↦ by
    rw [Nat.cast_sub (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))]

@[simp, grind =] theorem whitneyChern_zero (c d : ℤ → R) : whitneyChern c d 0 = c 0 * d 0 := by
  simpa using whitneyChern_natCast c d 0

/-- Degree-`1` evaluation `whitneyChern c d 1 = c 0 * d 1 + c 1 * d 0`. -/
theorem whitneyChern_one (c d : ℤ → R) : whitneyChern c d 1 = c 0 * d 1 + c 1 * d 0 := by
  simpa [Finset.sum_range_succ] using whitneyChern_natCast c d 1

/-- Degree-`2` evaluation `whitneyChern c d 2 = c 0 * d 2 + c 1 * d 1 + c 2 * d 0`. -/
theorem whitneyChern_two (c d : ℤ → R) :
    whitneyChern c d 2 = c 0 * d 2 + c 1 * d 1 + c 2 * d 0 := by
  simpa [Finset.sum_range_succ] using whitneyChern_natCast c d 2

/-- Whitney convolution preserves normalized Chern sequences. -/
theorem isNormalizedChernSeq_whitneyChern {c d : ℤ → R} (hc : IsNormalizedChernSeq c)
    (hd : IsNormalizedChernSeq d) : IsNormalizedChernSeq (whitneyChern c d) :=
  ⟨by rw [whitneyChern_zero, hc.zero, hd.zero, one_mul], fun _ hk ↦ whitneyChern_of_neg c d hk⟩

/-- Ring-homomorphism functoriality of `whitneyChern`. -/
theorem map_whitneyChern (f : R →+* S) (c d : ℤ → R) :
    f ∘ whitneyChern c d = whitneyChern (f ∘ c) (f ∘ d) := by
  funext k; by_cases hk : k < 0
  · simp [whitneyChern_of_neg, hk]
  · simp only [Function.comp_apply, whitneyChern_def, hk, ↓reduceIte, map_sum, map_mul]

/-- Whitney sum of two line-bundle Chern sequences `L_A` and `L_B` equals `rankTwoChern A B`. -/
theorem whitneyChern_lineChern_eq_rankTwoChern (A B : R) :
    whitneyChern (lineChern A) (lineChern B) = rankTwoChern A B := by
  funext k; match k with
  | Int.negSucc _ => simp [whitneyChern_of_neg, rankTwoChern_of_neg]
  | Int.ofNat 0 => simp [whitneyChern_zero]
  | Int.ofNat 1 =>
    change whitneyChern (lineChern A) (lineChern B) 1 = A + B
    rw [whitneyChern_one]; simp [add_comm]
  | Int.ofNat 2 =>
    change whitneyChern (lineChern A) (lineChern B) 2 = A * B; rw [whitneyChern_two]; simp
  | Int.ofNat (n + 3) =>
    change whitneyChern (lineChern A) (lineChern B) (n + 3 : ℕ) = rankTwoChern A B (n + 3 : ℕ)
    rw [whitneyChern_natCast, rankTwoChern_of_two_lt A B (by omega)]
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    have hle : i ≤ n + 3 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    by_cases hi2 : 2 ≤ i
    · rw [lineChern_of_two_le A (by omega), zero_mul]
    · rw [lineChern_of_two_le B (by omega), mul_zero]

/-- Specializing the second root of `rankTwoChern` to `0` recovers `lineChern A`. -/
theorem rankTwoChern_zero_right (A : R) : rankTwoChern A 0 = lineChern A := by
  funext k; match k with
  | Int.ofNat 0 | Int.ofNat (_ + 3) | Int.negSucc _ => rfl
  | Int.ofNat 1 => exact add_zero A
  | Int.ofNat 2 => exact mul_zero A

/-- Specializing the first root of `rankTwoChern` to `0` recovers `lineChern B`. -/
theorem rankTwoChern_zero_left (B : R) : rankTwoChern 0 B = lineChern B := by
  funext k; match k with
  | Int.ofNat 0 | Int.ofNat (_ + 3) | Int.negSucc _ => rfl
  | Int.ofNat 1 => exact zero_add B
  | Int.ofNat 2 => exact zero_mul B

/-- Ring-homomorphism functoriality of `rankTwoChern`. -/
theorem map_rankTwoChern (f : R →+* S) (A B : R) :
    f ∘ rankTwoChern A B = rankTwoChern (f A) (f B) := by
  funext k; match k with
  | Int.ofNat 0 => exact map_one f
  | Int.ofNat 1 => exact map_add f A B
  | Int.ofNat 2 => exact map_mul f A B
  | Int.ofNat (_ + 3) | Int.negSucc _ => exact map_zero f

/-- Complete homogeneous polynomial `h_r(A, B) = ∑_{j=0}^r A^{r-j} B^j` in two variables. -/
def completeHomogTwo (A B : R) (r : ℕ) : R :=
  ∑ j ∈ Finset.range (r + 1), A ^ (r - j) * B ^ j

lemma completeHomogTwo_def (A B : R) (r : ℕ) :
    completeHomogTwo A B r = ∑ j ∈ Finset.range (r + 1), A ^ (r - j) * B ^ j := rfl

@[simp, grind =] theorem completeHomogTwo_zero (A B : R) : completeHomogTwo A B 0 = 1 := by
  simp [completeHomogTwo_def]

@[simp, grind =] theorem completeHomogTwo_one (A B : R) : completeHomogTwo A B 1 = A + B := by
  simp [completeHomogTwo_def, Finset.sum_range_succ]

/-- Degree-`2` expansion `h_2(A, B) = A^2 + A B + B^2`. -/
theorem completeHomogTwo_two (A B : R) : completeHomogTwo A B 2 = A ^ 2 + A * B + B ^ 2 := by
  simp [completeHomogTwo_def, Finset.sum_range_succ]

@[simp, grind =] theorem completeHomogTwo_zero_right (A : R) (r : ℕ) :
    completeHomogTwo A 0 r = A ^ r := by
  rw [completeHomogTwo_def, Finset.sum_eq_single 0]
  · simp
  · intro j _ hj; simp [zero_pow hj]
  · intro h0; exact (h0 (Finset.mem_range.mpr (Nat.succ_pos r))).elim

@[simp, grind =] theorem completeHomogTwo_zero_left (B : R) (r : ℕ) :
    completeHomogTwo 0 B r = B ^ r := by
  rw [completeHomogTwo_def, Finset.sum_eq_single r]
  · simp
  · intro j hj hne
    have hlt : j < r := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)) hne
    simp [zero_pow (Nat.sub_ne_zero_of_lt hlt)]
  · intro hr; exact (hr (Finset.mem_range.mpr (Nat.lt_succ_self r))).elim

/-- Ring-homomorphism functoriality of `completeHomogTwo`. -/
theorem map_completeHomogTwo (f : R →+* S) (A B : R) (r : ℕ) :
    f (completeHomogTwo A B r) = completeHomogTwo (f A) (f B) r := by simp [completeHomogTwo_def]

/-- First-order left recurrence `h_{r+1}(A, B) = A * h_r(A, B) + B^{r+1}`. -/
theorem completeHomogTwo_succ_left (A B : R) (r : ℕ) :
    completeHomogTwo A B (r + 1) = A * completeHomogTwo A B r + B ^ (r + 1) := by
  rw [completeHomogTwo_def, Finset.sum_range_succ, Nat.sub_self, pow_zero, one_mul,
    completeHomogTwo_def, Finset.mul_sum]; congr 1
  exact Finset.sum_congr rfl fun j hj ↦ by
    rw [Nat.succ_sub (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)), pow_succ', mul_assoc]

end SemiringWhitneyAndCompleteHomog

section CommSemiringChernBridges

variable {R : Type*} [CommSemiring R]

/-- Commutativity of Whitney-sum convolution over a commutative semiring. -/
theorem whitneyChern_comm (c d : ℤ → R) : whitneyChern c d = whitneyChern d c := by
  funext k; cases k with
  | negSucc _ => simp [whitneyChern_of_neg]
  | ofNat n =>
    change whitneyChern c d (n : ℤ) = whitneyChern d c (n : ℤ)
    rw [whitneyChern_natCast, whitneyChern_natCast, ← Finset.sum_range_reflect]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hle : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    rw [show n + 1 - 1 - i = n - i by omega, Nat.sub_sub_self hle, mul_comm]

/-- Symmetry of `rankTwoChern` in its two Chern roots over a commutative semiring. -/
theorem rankTwoChern_comm (A B : R) : rankTwoChern A B = rankTwoChern B A := by
  funext k; match k with
  | Int.ofNat 0 | Int.ofNat (_ + 3) | Int.negSucc _ => rfl
  | Int.ofNat 1 => exact add_comm A B
  | Int.ofNat 2 => exact mul_comm A B

/-- Bridge between `lineChern` and `AlgebraicTopology.chernClass` for a single formal root. -/
theorem lineChern_natCast_eq_chernClass (A : R) (k : ℕ) :
    lineChern A k = AlgebraicTopology.chernClass ![A] k := by
  match k with
  | 0 => simp
  | 1 => simp [AlgebraicTopology.firstChernClass_def]
  | k + 2 =>
    rw [lineChern_of_two_le A (by omega),
      AlgebraicTopology.chernClass_eq_zero_of_card_lt ![A] (by simp)]

/-- Bridge between `whitneyChern` and `AlgebraicTopology.chernClass` under `Sum.elim`. -/
theorem whitneyChern_ofNatChern_chernClass {ι κ : Type*} [Fintype ι] [Fintype κ]
    (x : ι → R) (y : κ → R) :
    whitneyChern (ofNatChern (AlgebraicTopology.chernClass x))
      (ofNatChern (AlgebraicTopology.chernClass y)) =
      ofNatChern (AlgebraicTopology.chernClass (Sum.elim x y)) := by
  funext k; cases k with
  | negSucc _ => simp
  | ofNat n =>
    change whitneyChern (ofNatChern (AlgebraicTopology.chernClass x))
      (ofNatChern (AlgebraicTopology.chernClass y)) (n : ℤ) =
      ofNatChern (AlgebraicTopology.chernClass (Sum.elim x y)) (n : ℤ)
    rw [whitneyChern_natCast, ofNatChern_natCast, AlgebraicTopology.chernClass_sumElim,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ
        (fun a b ↦ AlgebraicTopology.chernClass x a * AlgebraicTopology.chernClass y b)]; simp

/-- Bridge between `rankTwoChern` and `AlgebraicTopology.chernClass` for roots `![A, B]`. -/
theorem rankTwoChern_natCast_eq_chernClass (A B : R) (k : ℕ) :
    rankTwoChern A B k = AlgebraicTopology.chernClass ![A, B] k := by
  match k with
  | 0 => simp
  | 1 => simp [AlgebraicTopology.firstChernClass_def]
  | 2 =>
    have htop := AlgebraicTopology.chernClass_card ![A, B]
    rw [show Fintype.card (Fin 2) = 2 by simp] at htop
    simpa [AlgebraicTopology.topChernClass_def] using htop.symm
  | k + 3 =>
    rw [rankTwoChern_of_two_lt A B (by omega),
      AlgebraicTopology.chernClass_eq_zero_of_card_lt ![A, B] (by simp)]

/-- Symmetry `h_r(A, B) = h_r(B, A)` over a commutative semiring. -/
theorem completeHomogTwo_comm (A B : R) (r : ℕ) :
    completeHomogTwo A B r = completeHomogTwo B A r := by
  rw [completeHomogTwo_def, completeHomogTwo_def, ← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hle : j ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  rw [show r + 1 - 1 - j = r - j by omega, Nat.sub_sub_self hle, mul_comm]

/-- First-order right recurrence `h_{r+1}(A, B) = A^{r+1} + B * h_r(A, B)`. -/
theorem completeHomogTwo_succ_right (A B : R) (r : ℕ) :
    completeHomogTwo A B (r + 1) = A ^ (r + 1) + B * completeHomogTwo A B r := by
  rw [completeHomogTwo_comm, completeHomogTwo_succ_left, completeHomogTwo_comm, add_comm]

end CommSemiringChernBridges

section RankTwoSchurIdentities

variable {R : Type*} [CommRing R]

/-- Second-order linear recurrence `h_{r+2}(A, B) = (A + B) h_{r+1}(A, B) - A B h_r(A, B)`. -/
theorem completeHomogTwo_add_two (A B : R) (r : ℕ) :
    completeHomogTwo A B (r + 2) =
      (A + B) * completeHomogTwo A B (r + 1) - (A * B) * completeHomogTwo A B r := by
  rw [completeHomogTwo_succ_left A B (r + 1), pow_succ',
    eq_sub_of_add_eq' (completeHomogTwo_succ_left A B r).symm]; ring

/-- **Classical rank-two Schur identity**: `s_{(1^r)}(L_A ⊕ L_B) = h_r(A, B)`. -/
theorem chernSchurDet_rankTwoChern_replicate_one (A B : R) (r : ℕ) :
    chernSchurDet (rankTwoChern A B) (List.replicate r 1) = completeHomogTwo A B r := by
  induction r using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 => simp
    | k + 2 =>
      rw [chernSchurDet_replicate_one_add_two (isNormalizedChernSeq_rankTwoChern A B)
        (fun _ hk ↦ rankTwoChern_of_two_lt A B hk) k,
        rankTwoChern_one, rankTwoChern_two, ih (k + 1) (by omega), ih k (by omega),
        completeHomogTwo_add_two]

@[simp, grind =] theorem chernSchurDet_lineChern_replicate_one (A : R) (r : ℕ) :
    chernSchurDet (lineChern A) (List.replicate r 1) = A ^ r := by
  rw [← rankTwoChern_zero_right A, chernSchurDet_rankTwoChern_replicate_one,
    completeHomogTwo_zero_right]

private lemma eq_replicate_one_append_zero_of_pairwise {μ : List ℕ}
    (hμ : μ.Pairwise (· ≥ ·)) (hle : ∀ b ∈ μ, b ≤ 1) :
    ∃ r s : ℕ, μ = List.replicate r 1 ++ List.replicate s 0 := by
  induction μ with
  | nil => exact ⟨0, 0, rfl⟩
  | cons a t ih =>
    rw [List.pairwise_cons] at hμ
    have ha : a ≤ 1 := hle a List.mem_cons_self
    rcases ih hμ.2 (fun b hb ↦ hle b (List.mem_cons_of_mem a hb)) with ⟨r, s, rfl⟩
    by_cases ha0 : a = 0
    · subst ha0
      have hr : r = 0 := by
        by_contra hr0
        have := hμ.1 1 (List.mem_append_left _ (List.mem_replicate.mpr ⟨hr0, rfl⟩)); omega
      subst hr; exact ⟨0, s + 1, by simp [List.replicate_succ]⟩
    · obtain rfl : a = 1 := by omega
      exact ⟨r + 1, s, by simp [List.replicate_succ]⟩

/-- Line-bundle Schur determinant on any partition `μ`: `A ^ |μ|` if parts are `≤ 1`, else `0`. -/
theorem chernSchurDet_lineChern_of_pairwise (A : R) {μ : List ℕ} (hμ : μ.Pairwise (· ≥ ·)) :
    chernSchurDet (lineChern A) μ = if ∀ b ∈ μ, b ≤ 1 then A ^ μ.sum else 0 := by
  classical
  split_ifs with hle
  · rcases eq_replicate_one_append_zero_of_pairwise hμ hle with ⟨r, s, rfl⟩
    rw [chernSchurDet_append_replicate_zero (isNormalizedChernSeq_lineChern A),
      chernSchurDet_lineChern_replicate_one]; simp
  · push Not at hle; rcases hle with ⟨b, hb, h1b⟩
    exact chernSchurDet_eq_zero_of_mem_of_pairwise (fun _ hk ↦ lineChern_of_one_lt A hk) hμ hb h1b

/-- Telescoping identity `(A - B) * h_r(A, B) = A^{r+1} - B^{r+1}` in every commutative ring. -/
theorem sub_mul_completeHomogTwo (A B : R) (r : ℕ) :
    (A - B) * completeHomogTwo A B r = A ^ (r + 1) - B ^ (r + 1) := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [completeHomogTwo_succ_left]
    calc (A - B) * (A * completeHomogTwo A B r + B ^ (r + 1))
      _ = A * ((A - B) * completeHomogTwo A B r) + (A - B) * B ^ (r + 1) := by ring
      _ = A * (A ^ (r + 1) - B ^ (r + 1)) + (A - B) * B ^ (r + 1) := by rw [ih]
      _ = A ^ (r + 2) - B ^ (r + 2) := by ring

/-- Key polynomial identity `(A - B)^2 h_r(A, B) = A^{r+2} + B^{r+2} - A^{r+1} B - A B^{r+1}`. -/
theorem sub_sq_mul_completeHomogTwo (A B : R) (r : ℕ) :
    (A - B) ^ 2 * completeHomogTwo A B r =
      A ^ (r + 2) + B ^ (r + 2) - A ^ (r + 1) * B - A * B ^ (r + 1) := by
  calc (A - B) ^ 2 * completeHomogTwo A B r
    _ = (A - B) * ((A - B) * completeHomogTwo A B r) := by ring
    _ = (A - B) * (A ^ (r + 1) - B ^ (r + 1)) := by rw [sub_mul_completeHomogTwo]
    _ = A ^ (r + 2) + B ^ (r + 2) - A ^ (r + 1) * B - A * B ^ (r + 1) := by ring

/-- Twisted key polynomial identity multiplying `sub_sq_mul_completeHomogTwo` by `(A * B)^p`. -/
theorem sub_sq_mul_pow_mul_completeHomogTwo (A B : R) (p r : ℕ) :
    (A - B) ^ 2 * ((A * B) ^ p * completeHomogTwo A B r) =
      A ^ (p + r + 2) * B ^ p + A ^ p * B ^ (p + r + 2) -
        A ^ (p + r + 1) * B ^ (p + 1) - A ^ (p + 1) * B ^ (p + r + 1) := by
  calc (A - B) ^ 2 * ((A * B) ^ p * completeHomogTwo A B r)
    _ = (A * B) ^ p * ((A - B) ^ 2 * completeHomogTwo A B r) := by ring
    _ = A ^ p * B ^ p * (A ^ (r + 2) + B ^ (r + 2) - A ^ (r + 1) * B - A * B ^ (r + 1)) := by
        rw [sub_sq_mul_completeHomogTwo, mul_pow]
    _ = A ^ (p + r + 2) * B ^ p + A ^ p * B ^ (p + r + 2) -
          A ^ (p + r + 1) * B ^ (p + 1) - A ^ (p + 1) * B ^ (p + r + 1) := by
        simp only [pow_add, pow_one]; ring

end RankTwoSchurIdentities

section SchurClassProduct

private lemma finset_prod_mem_graded {A : Type*} [CommRing A] [Algebra ℚ A] {d : ℕ}
    {C : ℕ → Submodule ℚ A} {deg : A →ₗ[ℚ] ℚ} (h : IsGradedRatChow d C deg) {ι : Type*}
    (t : Finset ι) (k : ι → ℕ) (x : ι → A) (hx : ∀ i ∈ t, x i ∈ C (k i)) :
    ∏ i ∈ t, x i ∈ C (∑ i ∈ t, k i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using h.one_mem
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    exact h.mul_mem (hx a (Finset.mem_insert_self a s))
      (ih fun i hi ↦ hx i (Finset.mem_insert_of_mem hi))

/-- Every dual Jacobi–Trudi Schur determinant `chernSchurDet c μ` lies in `C μ.sum` when `c`
vanishes on negative degrees and maps each `n : ℕ` into `C n`. -/
theorem chernSchurDet_mem_of_isGradedRatChow {A : Type*} [CommRing A] [Algebra ℚ A] {d : ℕ}
    {C : ℕ → Submodule ℚ A} {deg : A →ₗ[ℚ] ℚ} (h : IsGradedRatChow d C deg) {c : ℤ → A}
    (hc_neg : ∀ k : ℤ, k < 0 → c k = 0) (hc_mem : ∀ n : ℕ, c n ∈ C n) (μ : List ℕ) :
    chernSchurDet c μ ∈ C μ.sum := by
  rw [chernSchurDet_def, Matrix.det_apply]
  refine Submodule.sum_mem (C μ.sum) fun σ _ ↦ ?_
  suffices hprod : ∏ i : Fin μ.length, schurChernMatrix c μ (σ i) i ∈ C μ.sum by
    simpa [Units.smul_def] using (C μ.sum).toAddSubgroup.zsmul_mem hprod (Equiv.Perm.sign σ : ℤ)
  by_cases hneg : ∃ i : Fin μ.length, (μ.get (σ i) : ℤ) + (i : ℤ) - (σ i : ℤ) < 0
  · rcases hneg with ⟨i₀, hi₀⟩
    rw [Finset.prod_eq_zero (Finset.mem_univ i₀)
      (by rw [schurChernMatrix_apply]; exact hc_neg _ hi₀)]
    exact (C μ.sum).zero_mem
  · push Not at hneg
    let degIdx : Fin μ.length → ℕ := fun i ↦ ((μ.get (σ i) : ℤ) + (i : ℤ) - (σ i : ℤ)).toNat
    have hcast (i : Fin μ.length) : (degIdx i : ℤ) = (μ.get (σ i) : ℤ) + (i : ℤ) - (σ i : ℤ) :=
      Int.toNat_of_nonneg (hneg i)
    have hsum_int : (∑ i : Fin μ.length, (degIdx i : ℤ)) = (μ.sum : ℤ) := by
      simp_rw [hcast]
      rw [Finset.sum_sub_distrib, Finset.sum_add_distrib,
        Equiv.sum_comp σ (fun i : Fin μ.length ↦ (i : ℤ)),
        Equiv.sum_comp σ (fun i : Fin μ.length ↦ (μ.get i : ℤ)), add_sub_cancel_right]
      exact_mod_cast Fin.sum_univ_getElem μ
    have hsum : ∑ i : Fin μ.length, degIdx i = μ.sum :=
      Int.ofNat.inj (by simpa [Nat.cast_sum] using hsum_int)
    rw [← hsum]
    exact finset_prod_mem_graded h Finset.univ degIdx (fun i ↦ schurChernMatrix c μ (σ i) i)
      fun i _ ↦ by rw [schurChernMatrix_apply, ← hcast i]; exact hc_mem (degIdx i)

/-- Inductive codimension-tracked predicate characterizing finite products of partition Schur
classes `s_μ(c)` drawn from a family `S` of formal Chern sequences in a commutative ring `A`. -/
inductive IsSchurClassProduct {A : Type*} [CommRing A] (S : Set (ℤ → A)) : ℕ → A → Prop
  | one : IsSchurClassProduct S 0 1
  | mul_schur {k : ℕ} {x : A} {c : ℤ → A} {μ : List ℕ} :
      IsSchurClassProduct S k x → c ∈ S → μ.Pairwise (· ≥ ·) →
      IsSchurClassProduct S (k + μ.sum) (x * chernSchurDet c μ)

namespace IsSchurClassProduct

variable {A B : Type*} [CommRing A] [CommRing B]

/-- Every single partition Schur class `s_μ(c)` (`c ∈ S`) has codimension `μ.sum`. -/
theorem of_schur {S : Set (ℤ → A)} {c : ℤ → A} (hc : c ∈ S) {μ : List ℕ}
    (hμ : μ.Pairwise (· ≥ ·)) : IsSchurClassProduct S μ.sum (chernSchurDet c μ) := by
  simpa using (one (S := S)).mul_schur hc hμ

/-- Every Chern class `c b` (`b : ℕ`, `c ∈ S`) is a Schur class product of codimension `b`. -/
theorem of_chern {S : Set (ℤ → A)} {c : ℤ → A} (hc : c ∈ S) (b : ℕ) :
    IsSchurClassProduct S b (c b) := by
  simpa [chernSchurDet_singleton] using of_schur hc (μ := [b]) (by simp)

/-- A line-bundle first Chern class `L` with `lineChern L ∈ S` has codimension `1`. -/
theorem of_lineChern {S : Set (ℤ → A)} {L : A} (hL : lineChern L ∈ S) :
    IsSchurClassProduct S 1 L := by simpa [lineChern_one] using of_chern hL 1

/-- Closure of `IsSchurClassProduct` under multiplication with additive codimensions. -/
theorem mul {S : Set (ℤ → A)} {k₁ k₂ : ℕ} {x₁ x₂ : A}
    (hx₁ : IsSchurClassProduct S k₁ x₁) (hx₂ : IsSchurClassProduct S k₂ x₂) :
    IsSchurClassProduct S (k₁ + k₂) (x₁ * x₂) := by
  induction hx₂ with
  | one => simpa using hx₁
  | mul_schur _ hc hμ ih => rw [← add_assoc, ← mul_assoc]; exact ih.mul_schur hc hμ

/-- Closure of `IsSchurClassProduct` under natural-number powers. -/
theorem pow {S : Set (ℤ → A)} {k : ℕ} {x : A} (hx : IsSchurClassProduct S k x) (n : ℕ) :
    IsSchurClassProduct S (n * k) (x ^ n) := by
  induction n with
  | zero => simpa using one
  | succ n ih => rw [Nat.succ_mul, pow_succ]; exact ih.mul hx

/-- Any power `L ^ n` of a line-bundle first Chern class (`lineChern L ∈ S`) has codimension `n`. -/
theorem of_lineChern_pow {S : Set (ℤ → A)} {L : A} (hL : lineChern L ∈ S) (n : ℕ) :
    IsSchurClassProduct S n (L ^ n) := by simpa using (of_lineChern hL).pow n

/-- Closure of `IsSchurClassProduct` under finite `Finset` products. -/
theorem finset_prod {ι : Type*} {S : Set (ℤ → A)} (t : Finset ι) (k : ι → ℕ) (x : ι → A)
    (hx : ∀ i ∈ t, IsSchurClassProduct S (k i) (x i)) :
    IsSchurClassProduct S (∑ i ∈ t, k i) (∏ i ∈ t, x i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using one
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha]
    exact (hx a (Finset.mem_insert_self a s)).mul
      (ih fun i hi ↦ hx i (Finset.mem_insert_of_mem hi))

/-- Monotonicity of `IsSchurClassProduct` as the allowed bundle family `S` grows. -/
theorem mono {S T : Set (ℤ → A)} {k : ℕ} {x : A}
    (hx : IsSchurClassProduct S k x) (hST : S ⊆ T) : IsSchurClassProduct T k x := by
  induction hx with
  | one => exact one
  | mul_schur _ hc hμ ih => exact ih.mul_schur (hST hc) hμ

/-- Functoriality of `IsSchurClassProduct` under ring homomorphisms `f : A →+* B`. -/
theorem map {S : Set (ℤ → A)} {T : Set (ℤ → B)} {k : ℕ} {x : A}
    (hx : IsSchurClassProduct S k x) (f : A →+* B) (hf : ∀ c ∈ S, f ∘ c ∈ T) :
    IsSchurClassProduct T k (f x) := by
  induction hx with
  | one => simpa using one
  | mul_schur _ hc hμ ih => rw [map_mul, map_chernSchurDet]; exact ih.mul_schur (hf _ hc) hμ

/-- `completeHomogTwo L₁ L₂ r` is a codimension-`r` Schur class product if
`rankTwoChern L₁ L₂ ∈ S`. -/
theorem completeHomogTwo {S : Set (ℤ → A)} {L₁ L₂ : A} (h : rankTwoChern L₁ L₂ ∈ S) (r : ℕ) :
    IsSchurClassProduct S r (AlgebraicGeometry.completeHomogTwo L₁ L₂ r) := by
  simpa [chernSchurDet_rankTwoChern_replicate_one] using
    of_schur h (μ := List.replicate r 1) (List.pairwise_replicate.mpr (by simp))

/-- Lambda-balancing difference `c (p + 1) * c (q - 1) - c p * c q` has codimension `p + q` when
`c ∈ S` and `p + 2 ≤ q`. -/
theorem sub_one_succ {S : Set (ℤ → A)} {c : ℤ → A} (hc : c ∈ S) {p q : ℕ} (hpq : p + 2 ≤ q) :
    IsSchurClassProduct S (p + q) (c (p + 1) * c (q - 1 : ℕ) - c p * c q) := by
  have hschur := of_schur hc (pairwise_ge_sub_one_succ hpq)
  rwa [sum_sub_one_succ (by omega), chernSchurDet_sub_one_succ c hpq] at hschur

/-- Every codimension-`k` Schur class product lies in `C k` for any graded rational Chow
structure. -/
theorem mem_graded [Algebra ℚ A] {d : ℕ} {C : ℕ → Submodule ℚ A} {deg : A →ₗ[ℚ] ℚ}
    {S : Set (ℤ → A)} {k : ℕ} {x : A} (hx : IsSchurClassProduct S k x)
    (h : IsGradedRatChow d C deg) (hS_neg : ∀ c ∈ S, ∀ m : ℤ, m < 0 → c m = 0)
    (hS_mem : ∀ c ∈ S, ∀ n : ℕ, c n ∈ C n) : x ∈ C k := by
  induction hx with
  | one => exact h.one_mem
  | mul_schur _ hc _ ih =>
    exact h.mul_mem ih (chernSchurDet_mem_of_isGradedRatChow h (hS_neg _ hc) (hS_mem _ hc) _)

/-- Off-top-codimension degree vanishing for Schur class products in `IsGradedRatChow`. -/
theorem deg_eq_zero_of_ne [Algebra ℚ A] {d : ℕ} {C : ℕ → Submodule ℚ A} {deg : A →ₗ[ℚ] ℚ}
    {S : Set (ℤ → A)} {k : ℕ} {x : A} (hx : IsSchurClassProduct S k x)
    (h : IsGradedRatChow d C deg) (hS_neg : ∀ c ∈ S, ∀ m : ℤ, m < 0 → c m = 0)
    (hS_mem : ∀ c ∈ S, ∀ n : ℕ, c n ∈ C n) (hk : k ≠ d) : deg x = 0 :=
  h.deg_eq_zero_of_ne hk (hx.mem_graded h hS_neg hS_mem)

/-- Every Schur class product generated by `{lineChern L}` equals either `L ^ k` or `0`. -/
theorem eq_pow_or_zero_of_singleton_lineChern {L : A} {k : ℕ} {x : A}
    (hx : IsSchurClassProduct {lineChern L} k x) : x = L ^ k ∨ x = 0 := by
  induction hx with
  | one => exact Or.inl (by simp)
  | mul_schur _ hc hμ ih =>
    rcases Set.mem_singleton_iff.mp hc with rfl
    rw [chernSchurDet_lineChern_of_pairwise L hμ]; split_ifs
    · rcases ih with rfl | rfl
      · exact Or.inl (by rw [pow_add])
      · exact Or.inr (zero_mul _)
    · exact Or.inr (mul_zero _)

end IsSchurClassProduct

@[simp, grind =] theorem isSchurClassProduct_empty_iff {A : Type*} [CommRing A] {k : ℕ} {x : A} :
    IsSchurClassProduct (∅ : Set (ℤ → A)) k x ↔ k = 0 ∧ x = 1 :=
  ⟨fun hx ↦ by cases hx with
    | one => exact ⟨rfl, rfl⟩
    | mul_schur _ hc _ => exact (Set.notMem_empty _ hc).elim,
   fun ⟨hk, hx⟩ ↦ hk ▸ hx ▸ IsSchurClassProduct.one⟩

end SchurClassProduct

section Witnesses

/-- Positive witness for `IsNormalizedChernSeq` on `ℤ`. -/
theorem exists_isNormalizedChernSeq_int : ∃ c : ℤ → ℤ, IsNormalizedChernSeq c :=
  ⟨rankTwoChern 2 3, isNormalizedChernSeq_rankTwoChern 2 3⟩

/-- Negative witness for `IsNormalizedChernSeq` on `ℤ` violating `c 0 = 1`. -/
theorem exists_not_isNormalizedChernSeq_zero_int :
    ∃ c : ℤ → ℤ, (∀ k < 0, c k = 0) ∧ ¬ IsNormalizedChernSeq c :=
  ⟨fun _ ↦ 0, fun _ _ ↦ rfl, fun h ↦ by have := h.zero; omega⟩

/-- Negative witness for `IsNormalizedChernSeq` on `ℤ` violating negative-degree vanishing. -/
theorem exists_not_isNormalizedChernSeq_neg_int :
    ∃ c : ℤ → ℤ, c 0 = 1 ∧ ¬ IsNormalizedChernSeq c :=
  ⟨fun _ ↦ 1, rfl, fun h ↦ by have := h.of_neg (show (-1 : ℤ) < 0 by omega); omega⟩

/-- Concrete evaluation witness over `ℤ`: `s_{(1, 1)}(L_2 ⊕ L_3) = 19`. -/
theorem chernSchurDet_rankTwoChern_two_three_one_one :
    chernSchurDet (rankTwoChern (2 : ℤ) 3) [1, 1] = 19 := by
  rw [chernSchurDet_one_one (rankTwoChern_zero 2 3), rankTwoChern_one, rankTwoChern_two]; norm_num

/-- Concrete degree-`3` evaluation witness over `ℤ`: `s_{(1, 1, 1)}(L_2 ⊕ L_3) = 65`. -/
theorem chernSchurDet_rankTwoChern_two_three_one_one_one :
    chernSchurDet (rankTwoChern (2 : ℤ) 3) [1, 1, 1] = 65 := by
  simpa [List.replicate, completeHomogTwo_def, Finset.sum_range_succ] using
    chernSchurDet_rankTwoChern_replicate_one (2 : ℤ) 3 3

/-- Rank-bound vanishing witness for any split rank-two bundle: `s_{(3)}(L_A ⊕ L_B) = 0`. -/
theorem chernSchurDet_rankTwoChern_three_eq_zero {R : Type*} [CommRing R] (A B : R) :
    chernSchurDet (rankTwoChern A B) [3] = 0 :=
  chernSchurDet_cons_eq_zero_of_lt (e := 2) (fun _ ↦ rankTwoChern_of_two_lt A B) (by decide) []

/-- Sharpness witness for rank-bound vanishing: dropping `μ.Pairwise (· ≥ ·)` yields
`s_{(0, 3)}(L_2 ⊕ L_3) = -30 ≠ 0`. -/
theorem chernSchurDet_rankTwoChern_two_three_zero_three :
    chernSchurDet (rankTwoChern (2 : ℤ) 3) [0, 3] = -30 := by
  rw [chernSchurDet_pair_of_pos _ 0 (by decide : 1 ≤ 3)]; norm_num [rankTwoChern]

/-- Positive `IsSchurClassProduct` witness over `ℤ` for `{rankTwoChern 2 3}`. -/
theorem isSchurClassProduct_rankTwoChern_two_three_19 :
    IsSchurClassProduct {rankTwoChern (2 : ℤ) 3} 2 19 := by
  rw [← chernSchurDet_rankTwoChern_two_three_one_one]
  exact IsSchurClassProduct.of_schur (Set.mem_singleton _) (μ := [1, 1]) (by decide)

/-- Positive `IsSchurClassProduct` witness over `ℤ` for `{lineChern 2}`. -/
theorem isSchurClassProduct_singleton_lineChern_two :
    IsSchurClassProduct {lineChern (2 : ℤ)} 1 2 :=
  IsSchurClassProduct.of_lineChern (Set.mem_singleton _)

/-- Non-universal separation witness for `IsSchurClassProduct` on `ℤ`: `3` is not a codimension-`1`
Schur class product of `{lineChern 2}`. -/
theorem not_isSchurClassProduct_singleton_lineChern_two_three :
    ¬ IsSchurClassProduct {lineChern (2 : ℤ)} 1 3 := fun h ↦ by
  rcases h.eq_pow_or_zero_of_singleton_lineChern with h1 | h0
  · norm_num at h1
  · norm_num at h0

/-- Negative witness for `IsSchurClassProduct` on `ℤ` over the empty family. -/
theorem not_isSchurClassProduct_empty_one_two :
    ¬ IsSchurClassProduct (∅ : Set (ℤ → ℤ)) 1 2 := by simp

/-- Active `IsGradedRatChow` witness on `Polynomial ℚ`: `s_{(1, 1)}(L_{2X} ⊕ L_{3X})` lies in
`polyHyperplaneCodim 2` and integrates to `19`. -/
theorem polyHyperplaneIntegral_chernSchurDet_rankTwoChern_two_three :
    chernSchurDet (rankTwoChern ((2 : ℚ) • Polynomial.X) ((3 : ℚ) • Polynomial.X)) [1, 1] ∈
      polyHyperplaneCodim 2 ∧
    polyHyperplaneIntegral 2
      (chernSchurDet (rankTwoChern ((2 : ℚ) • Polynomial.X) ((3 : ℚ) • Polynomial.X)) [1, 1]) =
      19 := by
  set c : ℤ → Polynomial ℚ := rankTwoChern ((2 : ℚ) • Polynomial.X) ((3 : ℚ) • Polynomial.X)
  have hmem (n : ℕ) : c n ∈ polyHyperplaneCodim n := match n with
    | 0 => mem_polyHyperplaneCodim_iff.mpr ⟨1, by simp [c]⟩
    | 1 => mem_polyHyperplaneCodim_iff.mpr ⟨5, by
        simpa [c, pow_one, ← add_smul] using (by norm_num : (5 : ℚ) = 2 + 3) ▸ rfl⟩
    | 2 => mem_polyHyperplaneCodim_iff.mpr ⟨6, by
        simpa [c, smul_mul_smul_comm, smul_smul, ← sq] using (by norm_num : (6 : ℚ) = 3 * 2) ▸ rfl⟩
    | n + 3 => by
        rw [show c (n + 3 : ℕ) = 0 from rankTwoChern_of_two_lt _ _ (by omega)]
        exact (polyHyperplaneCodim (n + 3)).zero_mem
  have hprod : IsSchurClassProduct {c} 2 (chernSchurDet c [1, 1]) :=
    IsSchurClassProduct.of_schur (Set.mem_singleton c) (μ := [1, 1]) (by decide)
  refine ⟨hprod.mem_graded (isGradedRatChow_polyHyperplane 2)
    (fun _ hc _ hk ↦ (Set.mem_singleton_iff.mp hc).symm ▸ rankTwoChern_of_neg _ _ hk)
    (fun _ hc n ↦ (Set.mem_singleton_iff.mp hc).symm ▸ hmem n), ?_⟩
  rw [chernSchurDet_one_one (rankTwoChern_zero _ _), rankTwoChern_one, rankTwoChern_two]
  have heval : ((2 : ℚ) • (Polynomial.X : Polynomial ℚ) + (3 : ℚ) • Polynomial.X) ^ 2 -
      ((2 : ℚ) • Polynomial.X) * ((3 : ℚ) • Polynomial.X) = (19 : ℚ) • Polynomial.X ^ 2 := by
    rw [← add_smul, smul_pow, smul_mul_smul_comm, ← sq, ← sub_smul]; norm_num
  rw [heval, polyHyperplaneIntegral_apply, AddMonoidAlgebra.coeff_smul_apply,
    Polynomial.coeff_X_pow_self, smul_eq_mul, mul_one]

end Witnesses

end AlgebraicGeometry
