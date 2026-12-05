module

public import PaperLib.Analysis.TotalPositivity.Basic
public import PaperLib.LinearAlgebra.LeonardPair.Defs
public import PaperLib.NumericalAnalysis.LinearAlgebra.Bidiagonal

import PaperLib.NumericalAnalysis.LinearAlgebra.BidiagonalDecomposition.Basic
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.Instances.Matrix

/-!
# Total Nonnegativity of Tridiagonal Matrices

Reusable total nonnegativity theory for tridiagonal matrices over ordered commutative rings,
fields, and `ℝ` (`Fin n × Fin n` and `ℕ × ℕ`), building on the bidiagonal total nonnegativity
theorems in `PaperLib.NumericalAnalysis.LinearAlgebra.BidiagonalDecomposition.Basic`:

- Infinite `ℕ × ℕ` tridiagonal bridges: `Matrix.IsTridiagonalSeq`, `Matrix.leadingBlock`, and
  `Matrix.isTotallyNonneg_nat_iff_forall_leadingBlock`.
- LDU factorization: three-term minor recurrence, explicit `L * diagonal d * U` factorization, and
  TN sufficiency criteria for finite and infinite nonnegative tridiagonal matrices.
- Principal-minor and contiguous-minor criteria: gap-splitting decomposition into contiguous
  principal minors and diagonal-perturbation (`A + ε • 1`, `ε → 0⁺`) TN criteria on `Fin n` and `ℕ`.
- Irreducible tridiagonal criterion: reusing canonical `Matrix.IsIrredTridiagonal`
  (`PaperLib.LinearAlgebra.LeonardPair.Defs`) and introducing
  `Matrix.IsIrreducibleTridiagonalSeq`, with exact ordered-field TN characterizations via
  Desnanot–Jacobi condensation.
- Non-vacuity and sharpness witnesses on `Fin 2` and `ℕ × ℕ`.

## Main declarations

- `Matrix.IsTridiagonalSeq`, `Matrix.leadingBlock`,
  `Matrix.isTotallyNonneg_nat_iff_forall_leadingBlock`
- `Matrix.IsTridiagonal.leadingPrincipalMinor_add_two`, `Matrix.IsTridiagonal.ldu_factorization`,
  `Matrix.IsTridiagonal.isTotallyNonneg_of_leadingPrincipalMinor_pos`,
  `Matrix.IsTridiagonalSeq.isTotallyNonneg_of_leadingBlock_det_pos`
- `Matrix.IsTridiagonal.principalMinor_nonneg_of_contiguous`,
  `Matrix.IsTridiagonal.isTotallyNonneg_iff_principalMinor_nonneg`,
  `Matrix.IsTridiagonal.isTotallyNonneg_iff_contiguous_principalMinor_nonneg`,
  `Matrix.IsTridiagonalSeq.isTotallyNonneg_iff_principalMinor_nonneg`,
  `Matrix.IsTridiagonalSeq.isTotallyNonneg_iff_contiguous_principalMinor_nonneg`
- `Matrix.IsIrreducibleTridiagonalSeq`,
  `Matrix.IsIrredTridiagonal.isTotallyNonneg_iff`,
  `Matrix.IsIrreducibleTridiagonalSeq.isTotallyNonneg_iff`
- `Matrix.exists_isIrredTridiagonal_isTotallyNonneg_det_zero_finTwo`,
  `Matrix.exists_isIrredTridiagonal_entry_pos_not_isTotallyNonneg_finTwo`,
  `Matrix.exists_isTridiagonal_isTotallyNonneg_not_isIrredTridiagonal_finTwo`,
  `Matrix.exists_isIrreducibleTridiagonalSeq_isTotallyNonneg`
-/

@[expose] public section

open scoped Matrix BigOperators Topology

namespace Matrix

/-! ### 1. Infinite `ℕ × ℕ` tridiagonal matrices and leading block bridges -/

section SeqTridiagonal

section Zero
variable {R : Type*} [Zero R]

/-- An infinite matrix `A : Matrix ℕ ℕ R` is **tridiagonal** when `A i j = 0` whenever
`i + 1 < j` or `j + 1 < i`. -/
def IsTridiagonalSeq (A : Matrix ℕ ℕ R) : Prop :=
  ∀ i j : ℕ, i + 1 < j ∨ j + 1 < i → A i j = 0

theorem isTridiagonalSeq_def (A : Matrix ℕ ℕ R) :
    A.IsTridiagonalSeq ↔ ∀ i j : ℕ, i + 1 < j ∨ j + 1 < i → A i j = 0 := Iff.rfl

@[grind =] theorem isTridiagonalSeq_iff {A : Matrix ℕ ℕ R} :
    A.IsTridiagonalSeq ↔ ∀ i j : ℕ, i + 1 < j ∨ j + 1 < i → A i j = 0 := Iff.rfl

@[simp] theorem isTridiagonalSeq_zero : (0 : Matrix ℕ ℕ R).IsTridiagonalSeq := fun _ _ _ ↦ rfl

@[simp] theorem isTridiagonalSeq_diagonal (d : ℕ → R) : (diagonal d).IsTridiagonalSeq := by
  intro i j hij; apply diagonal_apply_ne; rintro rfl; omega

@[simp] theorem isTridiagonalSeq_one [One R] : (1 : Matrix ℕ ℕ R).IsTridiagonalSeq := by
  simpa using isTridiagonalSeq_diagonal (fun _ : ℕ ↦ (1 : R))

@[simp, grind =] theorem isTridiagonalSeq_transpose_iff {A : Matrix ℕ ℕ R} :
    Aᵀ.IsTridiagonalSeq ↔ A.IsTridiagonalSeq :=
  ⟨fun h i j hij ↦ h j i hij.symm, fun h i j hij ↦ h j i hij.symm⟩

theorem IsTridiagonalSeq.transpose {A : Matrix ℕ ℕ R} (hA : A.IsTridiagonalSeq) :
    Aᵀ.IsTridiagonalSeq := isTridiagonalSeq_transpose_iff.mpr hA

theorem IsTridiagonalSeq.smul {S : Type*} [SMulZeroClass S R] (c : S) {A : Matrix ℕ ℕ R}
    (hA : A.IsTridiagonalSeq) : (c • A).IsTridiagonalSeq := fun i j hij ↦ by
  rw [Matrix.smul_apply, hA i j hij, smul_zero]

theorem IsTridiagonalSeq.add {R' : Type*} [AddZeroClass R'] {A B : Matrix ℕ ℕ R'}
    (hA : A.IsTridiagonalSeq) (hB : B.IsTridiagonalSeq) : (A + B).IsTridiagonalSeq :=
  fun i j hij ↦ by rw [Matrix.add_apply, hA i j hij, hB i j hij, add_zero]

theorem IsTridiagonal.smul {S : Type*} [SMulZeroClass S R] (c : S) {n : ℕ}
    {A : Matrix (Fin n) (Fin n) R} (hA : A.IsTridiagonal) : (c • A).IsTridiagonal :=
  fun i j hij ↦ by rw [Matrix.smul_apply, hA i j hij, smul_zero]

theorem IsTridiagonal.leadingPrincipalSubmatrix {n p : ℕ} {A : Matrix (Fin n) (Fin n) R}
    (hA : A.IsTridiagonal) (hp : p ≤ n) : (A.leadingPrincipalSubmatrix hp).IsTridiagonal :=
  fun i j hij ↦ hA (Fin.castLE hp i) (Fin.castLE hp j) hij
end Zero

section LeadingBlock
variable {R : Type*}

/-- The leading `n × n` principal block of an infinite matrix `A : Matrix ℕ ℕ R`. -/
def leadingBlock (A : Matrix ℕ ℕ R) (n : ℕ) : Matrix (Fin n) (Fin n) R :=
  A.submatrix Fin.val Fin.val

theorem leadingBlock_def (A : Matrix ℕ ℕ R) (n : ℕ) :
    A.leadingBlock n = A.submatrix Fin.val Fin.val := rfl

@[simp, grind =] theorem leadingBlock_apply (A : Matrix ℕ ℕ R) (n : ℕ) (i j : Fin n) :
    A.leadingBlock n i j = A i.1 j.1 := rfl

@[simp] theorem leadingBlock_zero [Zero R] (n : ℕ) : (0 : Matrix ℕ ℕ R).leadingBlock n = 0 := rfl

@[simp] theorem leadingBlock_one [Zero R] [One R] (n : ℕ) :
    (1 : Matrix ℕ ℕ R).leadingBlock n = 1 := by
  ext i j; simp [leadingBlock_apply, Matrix.one_apply, Fin.ext_iff]

@[simp] theorem leadingBlock_diagonal [Zero R] (d : ℕ → R) (n : ℕ) :
    (diagonal d).leadingBlock n = diagonal (d ∘ Fin.val) := by
  ext i j; simp [leadingBlock_apply, Matrix.diagonal_apply, Fin.ext_iff]

@[simp] theorem leadingBlock_transpose (A : Matrix ℕ ℕ R) (n : ℕ) :
    Aᵀ.leadingBlock n = (A.leadingBlock n)ᵀ := rfl

@[simp] theorem leadingBlock_add [Add R] (A B : Matrix ℕ ℕ R) (n : ℕ) :
    (A + B).leadingBlock n = A.leadingBlock n + B.leadingBlock n := rfl

@[simp] theorem leadingBlock_smul {S : Type*} [SMul S R] (c : S) (A : Matrix ℕ ℕ R) (n : ℕ) :
    (c • A).leadingBlock n = c • A.leadingBlock n := rfl

@[simp] theorem leadingBlock_leadingPrincipalSubmatrix (A : Matrix ℕ ℕ R) {p n : ℕ} (hp : p ≤ n) :
    (A.leadingBlock n).leadingPrincipalSubmatrix hp = A.leadingBlock p := rfl

@[simp] theorem leadingBlock_leadingPrincipalMinor [CommRing R] (A : Matrix ℕ ℕ R) {p n : ℕ}
    (hp : p ≤ n) : (A.leadingBlock n).leadingPrincipalMinor hp = (A.leadingBlock p).det := rfl

@[simp] theorem leadingBlock_principalMinor [CommRing R] (A : Matrix ℕ ℕ R) (n : ℕ)
    (S : Finset (Fin n)) :
    (A.leadingBlock n).principalMinor S =
      A.principalMinor (S.map ⟨Fin.val, Fin.val_injective⟩) :=
  principalMinor_submatrix A ⟨Fin.val, Fin.val_injective⟩ S

theorem IsTridiagonalSeq.leadingBlock [Zero R] {A : Matrix ℕ ℕ R} (hA : A.IsTridiagonalSeq)
    (n : ℕ) : (A.leadingBlock n).IsTridiagonal := fun i j hij ↦ hA i.1 j.1 hij

theorem isTridiagonalSeq_iff_forall_leadingBlock [Zero R] (A : Matrix ℕ ℕ R) :
    A.IsTridiagonalSeq ↔ ∀ n : ℕ, (A.leadingBlock n).IsTridiagonal :=
  ⟨fun h n ↦ h.leadingBlock n, fun h i j hij ↦ h (max i j + 1) ⟨i, by omega⟩ ⟨j, by omega⟩ hij⟩

/-- An infinite matrix `A : Matrix ℕ ℕ R` is totally nonnegative if and only if every finite
leading principal block `A.leadingBlock n` is totally nonnegative. -/
theorem isTotallyNonneg_nat_iff_forall_leadingBlock [CommRing R] [PartialOrder R]
    (A : Matrix ℕ ℕ R) :
    A.IsTotallyNonneg ↔ ∀ n : ℕ, (A.leadingBlock n).IsTotallyNonneg := by
  refine ⟨fun h n ↦ h.submatrix Fin.val_strictMono Fin.val_strictMono,
    fun h k rows cols hrows hcols ↦ ?_⟩
  let n : ℕ := 1 + Finset.sup Finset.univ fun i : Fin k ↦ max (rows i) (cols i)
  have hlt : ∀ i : Fin k, rows i < n ∧ cols i < n := fun i ↦ by
    have hle := Finset.le_sup (f := fun j : Fin k ↦ max (rows j) (cols j)) (Finset.mem_univ i)
    omega
  let rows' : Fin k → Fin n := fun i ↦ ⟨rows i, (hlt i).1⟩
  let cols' : Fin k → Fin n := fun j ↦ ⟨cols j, (hlt j).2⟩
  have hsub : (A.leadingBlock n).submatrix rows' cols' = A.submatrix rows cols := by ext i j; rfl
  rw [← hsub]
  exact h n (fun a b hab ↦ hrows hab) (fun a b hab ↦ hcols hab)

/-- Every principal minor of a totally nonnegative matrix is nonnegative. -/
theorem IsTotallyNonneg.principalMinor_nonneg {ι R : Type*} [LinearOrder ι] [DecidableEq ι]
    [CommRing R] [PartialOrder R] {A : Matrix ι ι R} (hA : A.IsTotallyNonneg) (S : Finset ι) :
    0 ≤ A.principalMinor S := by
  rw [principalMinor_def]
  let e : Fin S.card ≃ S := (S.orderIsoOfFin rfl).toEquiv
  rw [← det_submatrix_equiv_self e]
  have hmono : StrictMono (Subtype.val ∘ e) := (S.orderEmbOfFin rfl).strictMono
  simpa [submatrix_submatrix] using hA hmono hmono
end LeadingBlock

end SeqTridiagonal

/-! ### 3. Three-term minor recurrence, LDU factorization, and TN sufficiency -/

section LDU

private lemma leadingPrincipalMinor_one_of_pos {n : ℕ} {R : Type*} [CommRing R]
    (A : Matrix (Fin n) (Fin n) R) (h1 : 1 ≤ n) :
    A.leadingPrincipalMinor h1 = A ⟨0, h1⟩ ⟨0, h1⟩ := by
  rw [leadingPrincipalMinor_def, det_fin_one, leadingPrincipalSubmatrix_apply]; rfl

private lemma leadingPrincipalMinor_congr {n : ℕ} {R : Type*} [CommRing R]
    (A : Matrix (Fin n) (Fin n) R) {a b : ℕ} (ha : a ≤ n) (hb : b ≤ n) (hab : a = b) :
    A.leadingPrincipalMinor ha = A.leadingPrincipalMinor hb := by subst hab; rfl

/-- Unconditional three-term continuant recurrence for leading principal minors of a tridiagonal
matrix over any commutative ring. -/
theorem IsTridiagonal.leadingPrincipalMinor_add_two {n : ℕ} {R : Type*} [CommRing R]
    {A : Matrix (Fin n) (Fin n) R} (hA : A.IsTridiagonal) {k : ℕ} (hk : k + 2 ≤ n) :
    A.leadingPrincipalMinor hk =
      A ⟨k + 1, hk⟩ ⟨k + 1, hk⟩ * A.leadingPrincipalMinor (by omega : k + 1 ≤ n) -
        A ⟨k + 1, hk⟩ ⟨k, by omega⟩ * A ⟨k, by omega⟩ ⟨k + 1, hk⟩ *
          A.leadingPrincipalMinor (by omega : k ≤ n) := by
  let M : Matrix (Fin (k + 2)) (Fin (k + 2)) R := A.leadingPrincipalSubmatrix hk
  have hM : M.IsTridiagonal := hA.leadingPrincipalSubmatrix hk
  change M.det = _
  rw [det_succ_row M (Fin.last (k + 1)), Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
  have hhead : ∑ j : Fin k, (-1 : R) ^ ((Fin.last (k + 1) : ℕ) + (j.castSucc.castSucc : ℕ)) *
      M (Fin.last (k + 1)) j.castSucc.castSucc *
      (M.submatrix (Fin.last (k + 1)).succAbove j.castSucc.castSucc.succAbove).det = 0 :=
    Finset.sum_eq_zero fun j _ ↦ by
      rw [hM (Fin.last (k + 1)) j.castSucc.castSucc (Or.inr (by dsimp; omega)), mul_zero, zero_mul]
  have hlast_sub : M.submatrix (Fin.last (k + 1)).succAbove (Fin.last (k + 1)).succAbove =
      A.leadingPrincipalSubmatrix (by omega : k + 1 ≤ n) := by ext i j; simp [M, Fin.succAbove_last]
  let N : Matrix (Fin (k + 1)) (Fin (k + 1)) R :=
    M.submatrix (Fin.last (k + 1)).succAbove (Fin.last k).castSucc.succAbove
  have hN_det : N.det =
      A ⟨k, by omega⟩ ⟨k + 1, hk⟩ * A.leadingPrincipalMinor (by omega : k ≤ n) := by
    rw [det_succ_column N (Fin.last k), Fin.sum_univ_castSucc]
    have hNhead : ∑ i : Fin k, (-1 : R) ^ ((i.castSucc : ℕ) + (Fin.last k : ℕ)) *
        N i.castSucc (Fin.last k) *
        (N.submatrix i.castSucc.succAbove (Fin.last k).succAbove).det = 0 :=
      Finset.sum_eq_zero fun i _ ↦ by
        have hzero : N i.castSucc (Fin.last k) = 0 := by
          simp only [N, submatrix_apply, Fin.succAbove_last]
          rw [Fin.succAbove_of_le_castSucc _ _ le_rfl]
          exact hM i.castSucc.castSucc (Fin.last (k + 1)) (Or.inl (by dsimp; omega))
        rw [hzero, mul_zero, zero_mul]
    have hNentry : N (Fin.last k) (Fin.last k) = A ⟨k, by omega⟩ ⟨k + 1, hk⟩ := by
      simp only [N, submatrix_apply, Fin.succAbove_last]
      rw [Fin.succAbove_of_le_castSucc _ _ le_rfl]; rfl
    have hNsub : N.submatrix (Fin.last k).succAbove (Fin.last k).succAbove =
        A.leadingPrincipalSubmatrix (by omega : k ≤ n) := by
      ext i j
      simp only [N, submatrix_apply, Fin.succAbove_last, M, leadingPrincipalSubmatrix_apply]
      rw [Fin.succAbove_of_castSucc_lt _ _ (show j.castSucc.castSucc < (Fin.last k).castSucc by
        change j.1 < k; exact j.isLt)]; rfl
    rw [hNhead, zero_add, show (-1 : R) ^ ((Fin.last k : ℕ) + (Fin.last k : ℕ)) = 1 by
      rw [Fin.val_last, ← two_mul, pow_mul, neg_one_sq, one_pow], one_mul, hNentry, hNsub]; rfl
  rw [hhead, zero_add]
  change _ + (-1 : R) ^ ((Fin.last (k + 1) : ℕ) + (Fin.last (k + 1) : ℕ)) *
      M (Fin.last (k + 1)) (Fin.last (k + 1)) *
      (M.submatrix (Fin.last (k + 1)).succAbove (Fin.last (k + 1)).succAbove).det = _
  rw [show (-1 : R) ^ ((Fin.last (k + 1) : ℕ) + (Fin.last (k + 1) : ℕ)) = 1 by
      rw [Fin.val_last, ← two_mul, pow_mul, neg_one_sq, one_pow],
    one_mul, hlast_sub, show (-1 : R) ^ ((Fin.last (k + 1) : ℕ) + ((Fin.last k).castSucc : ℕ)) =
      -1 by
      simp only [Fin.val_last, Fin.val_castSucc]
      rw [show k + 1 + k = 2 * k + 1 by omega, pow_add, pow_mul, neg_one_sq, one_pow, one_mul,
        pow_one]]
  change -1 * M (Fin.last (k + 1)) (Fin.last k).castSucc * N.det +
      A ⟨k + 1, hk⟩ ⟨k + 1, hk⟩ * A.leadingPrincipalMinor (by omega : k + 1 ≤ n) = _
  rw [hN_det, show M (Fin.last (k + 1)) (Fin.last k).castSucc = A ⟨k + 1, hk⟩ ⟨k, by omega⟩ by rfl]
  ring

/-- Three-term continuant recurrence for leading block determinants of `A : Matrix ℕ ℕ R`. -/
theorem IsTridiagonalSeq.det_leadingBlock_add_two {R : Type*} [CommRing R] {A : Matrix ℕ ℕ R}
    (hA : A.IsTridiagonalSeq) (k : ℕ) :
    (A.leadingBlock (k + 2)).det =
      A (k + 1) (k + 1) * (A.leadingBlock (k + 1)).det -
        A (k + 1) k * A k (k + 1) * (A.leadingBlock k).det := by
  simpa [leadingBlock_leadingPrincipalMinor] using
    (hA.leadingBlock (k + 2)).leadingPrincipalMinor_add_two (k := k) le_rfl

/-- **LDU factorization of tridiagonal matrices**: over any field `F`, if every strict leading
principal minor `Δ_p` (`p < n`) of a tridiagonal matrix `A : Matrix (Fin n) (Fin n) F` is nonzero,
then `A = L * diagonal d * U` for unit lower bidiagonal `L`, diagonal `d` (`d 0 = A 0 0`,
`d (k + 1) = Δ_{k + 2} / Δ_{k + 1}`), and unit upper bidiagonal `U`
(`L (k + 1) k = A (k + 1) k / d k`, `U k (k + 1) = A k (k + 1) / d k`). -/
theorem IsTridiagonal.ldu_factorization {n : ℕ} {F : Type*} [Field F]
    {A : Matrix (Fin n) (Fin n) F} (hA : A.IsTridiagonal)
    (hmin : ∀ (p : ℕ) (hp : p < n), A.leadingPrincipalMinor (Nat.le_of_lt hp) ≠ 0) :
    ∃ (L U : Matrix (Fin n) (Fin n) F) (d : Fin n → F),
      L.IsLowerBidiagonal ∧ (∀ i, L i i = 1) ∧
      U.IsUpperBidiagonal ∧ (∀ i, U i i = 1) ∧
      (∀ (h0 : 0 < n), d ⟨0, h0⟩ = A ⟨0, h0⟩ ⟨0, h0⟩) ∧
      (∀ (k : Fin (n - 1)),
        d ⟨k.1 + 1, by omega⟩ =
          A.leadingPrincipalMinor (by omega : k.1 + 2 ≤ n) /
            A.leadingPrincipalMinor (by omega : k.1 + 1 ≤ n)) ∧
      (∀ (k : Fin (n - 1)),
        L ⟨k.1 + 1, by omega⟩ ⟨k.1, by omega⟩ =
          A ⟨k.1 + 1, by omega⟩ ⟨k.1, by omega⟩ / d ⟨k.1, by omega⟩ ∧
        U ⟨k.1, by omega⟩ ⟨k.1 + 1, by omega⟩ =
          A ⟨k.1, by omega⟩ ⟨k.1 + 1, by omega⟩ / d ⟨k.1, by omega⟩) ∧
      A = L * diagonal d * U := by
  let d : Fin n → F := fun k ↦
    A.leadingPrincipalMinor (Nat.succ_le_of_lt k.isLt) /
      A.leadingPrincipalMinor (Nat.le_of_lt k.isLt)
  let L : Matrix (Fin n) (Fin n) F := Matrix.of fun i j ↦
    if i = j then 1 else if (i : ℕ) = (j : ℕ) + 1 then A i j / d j else 0
  let U : Matrix (Fin n) (Fin n) F := Matrix.of fun i j ↦
    if i = j then 1 else if (j : ℕ) = (i : ℕ) + 1 then A i j / d i else 0
  have hd_ne : ∀ k : Fin n, k.1 + 1 < n → d k ≠ 0 := fun k hk ↦
    div_ne_zero (hmin (k.1 + 1) hk) (hmin k.1 k.isLt)
  have hd0 : ∀ (h0 : 0 < n), d ⟨0, h0⟩ = A ⟨0, h0⟩ ⟨0, h0⟩ := fun h0 ↦ by
    dsimp only [d]; rw [leadingPrincipalMinor_one_of_pos A h0, leadingPrincipalMinor_zero, div_one]
  have hL : L.IsLowerBidiagonal := fun i j hij ↦ by
    dsimp only [L, Matrix.of_apply]
    rw [ite_eq_right (fun h ↦ hij.1 (congrArg Fin.val h)), ite_eq_right hij.2]
  have hU : U.IsUpperBidiagonal := fun i j hij ↦ by
    dsimp only [U, Matrix.of_apply]
    rw [ite_eq_right (fun h ↦ hij.1 (congrArg Fin.val h).symm), ite_eq_right hij.2]
  refine ⟨L, U, d, hL, fun i ↦ by simp [L], hU, fun i ↦ by simp [U], hd0, fun _ ↦ rfl, fun k ↦ ?_,
    ?_⟩
  · refine ⟨?_, ?_⟩ <;> [dsimp only [L, Matrix.of_apply]; dsimp only [U, Matrix.of_apply]] <;>
      rw [ite_eq_right (by intro h; have := congrArg Fin.val h; dsimp at this; omega),
        ite_eq_left rfl]
  · ext i j; rw [Matrix.mul_assoc, Matrix.mul_apply]; simp_rw [diagonal_mul]
    have hterm_zero : ∀ k : Fin n,
        ¬((k.1 = i.1 ∨ k.1 + 1 = i.1) ∧ (k.1 = j.1 ∨ k.1 + 1 = j.1)) →
        L i k * (d k * U k j) = 0 := fun k hk ↦ by
      by_cases hLi : k.1 = i.1 ∨ k.1 + 1 = i.1
      · rw [hU k j ⟨by omega, by omega⟩, mul_zero, mul_zero]
      · rw [hL i k ⟨by omega, by omega⟩, zero_mul]
    rcases lt_trichotomy (i : ℕ) (j : ℕ) with hij | hij | hij
    · rcases eq_or_lt_of_le (Nat.succ_le_of_lt hij) with hij1 | hij1
      · rw [Finset.sum_eq_single i (fun k _ hki ↦ hterm_zero k fun ⟨h1, _⟩ ↦
            hki (Fin.ext (by omega))) (fun hi ↦ absurd (Finset.mem_univ i) hi),
          show L i i = 1 by simp [L], show U i j = A i j / d i by
            dsimp only [U, Matrix.of_apply]
            rw [ite_eq_right (Fin.ne_of_lt hij), ite_eq_left (by omega)],
          one_mul, mul_div_cancel₀ _ (hd_ne i (by omega))]
      · rw [hA i j (Or.inl hij1), Finset.sum_eq_zero]
        exact fun k _ ↦ hterm_zero k fun _ ↦ by omega
    · rcases Fin.ext hij with rfl
      rcases Nat.eq_zero_or_pos (i : ℕ) with hi0 | hipos
      · rw [Finset.sum_eq_single i (fun k _ hki ↦ hterm_zero k fun ⟨_h1, _⟩ ↦
            hki (Fin.ext (by omega))) (fun hi ↦ absurd (Finset.mem_univ i) hi),
          show L i i = 1 by simp [L], show U i i = 1 by simp [U], one_mul, mul_one,
          show i = ⟨0, hi0 ▸ i.isLt⟩ from Fin.ext hi0, hd0 (hi0 ▸ i.isLt)]
      · obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hipos.ne'
        let i' : Fin n := ⟨m, by omega⟩
        have hsum : ∑ k : Fin n, L i k * (d k * U k i) =
            L i i' * (d i' * U i' i) + L i i * (d i * U i i) := by
          rw [← Finset.sum_subset (Finset.subset_univ ({i', i} : Finset (Fin n)))
            fun k _ hk ↦ hterm_zero k fun ⟨h1, _⟩ ↦ by
              simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
              exact h1.elim (fun h ↦ hk.2 (Fin.ext h))
                (fun h ↦ hk.1 (Fin.ext (by dsimp [i']; omega)))]
          rw [Finset.sum_pair (by intro h; have := congrArg Fin.val h; dsimp [i'] at this; omega)]
        have hi'_ne : i ≠ i' := by intro h; have := congrArg Fin.val h; dsimp [i'] at this; omega
        have hLi' : L i i' = A i i' / d i' := by
          dsimp only [L, Matrix.of_apply]
          rw [ite_eq_right hi'_ne, ite_eq_left (by dsimp [i']; omega)]
        have hUi' : U i' i = A i' i / d i' := by
          dsimp only [U, Matrix.of_apply]
          rw [ite_eq_right hi'_ne.symm, ite_eq_left (by dsimp [i']; omega)]
        rw [hsum, hLi', hUi', show L i i = 1 by simp [L], show U i i = 1 by simp [U], one_mul,
          mul_one, mul_div_cancel₀ _ (hd_ne i' (by dsimp [i']; omega))]
        have hm2 : m + 2 ≤ n := by omega
        have hrec := hA.leadingPrincipalMinor_add_two hm2
        have hdi_eq : d i =
            A.leadingPrincipalMinor hm2 / A.leadingPrincipalMinor (by omega : m + 1 ≤ n) := by
          dsimp only [d]
          rw [leadingPrincipalMinor_congr A (Nat.succ_le_of_lt i.isLt) hm2 (by omega),
            leadingPrincipalMinor_congr A (Nat.le_of_lt i.isLt) (by omega : m + 1 ≤ n) (by omega)]
        rw [show (⟨m + 1, hm2⟩ : Fin n) = i from Fin.ext hm.symm,
          show (⟨m, by omega⟩ : Fin n) = i' from rfl] at hrec
        rw [show d i' = A.leadingPrincipalMinor (by omega : m + 1 ≤ n) /
            A.leadingPrincipalMinor (by omega : m ≤ n) from rfl, hdi_eq, hrec]
        have := hmin m (by omega); have := hmin (m + 1) (by omega); field_simp; ring
    · rcases eq_or_lt_of_le (Nat.succ_le_of_lt hij) with hij1 | hij1
      · rw [Finset.sum_eq_single j (fun k _ hkj ↦ hterm_zero k fun ⟨_, h2⟩ ↦
            hkj (Fin.ext (by omega))) (fun hj ↦ absurd (Finset.mem_univ j) hj),
          show L i j = A i j / d j by
            dsimp only [L, Matrix.of_apply]
            rw [ite_eq_right (Fin.ne_of_gt hij), ite_eq_left (by omega)],
          show U j j = 1 by simp [U], mul_one, div_mul_cancel₀ _ (hd_ne j (by omega))]
      · rw [hA i j (Or.inr hij1), Finset.sum_eq_zero]
        exact fun k _ ↦ hterm_zero k fun _ ↦ by omega

/-- Over an ordered field, an entrywise nonnegative tridiagonal matrix with strictly positive
strict leading principal minors `Δ_p` (`p < n`) and nonnegative determinant `0 ≤ A.det` is totally
nonnegative. -/
theorem IsTridiagonal.isTotallyNonneg_of_leadingPrincipalMinor_pos {n : ℕ} {F : Type*}
    [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    {A : Matrix (Fin n) (Fin n) F} (hA : A.IsTridiagonal) (hnn : ∀ i j, 0 ≤ A i j)
    (hmin : ∀ (p : ℕ) (hp : p < n), 0 < A.leadingPrincipalMinor (Nat.le_of_lt hp))
    (hdet : 0 ≤ A.det) : A.IsTotallyNonneg := by
  obtain ⟨L, U, d, hL, hLdiag, hU, hUdiag, hd0, hd_succ, hLU_adj, hfact⟩ :=
    hA.ldu_factorization fun p hp ↦ (hmin p hp).ne'
  have hd_pos_lt : ∀ k : Fin n, k.1 + 1 < n → 0 < d k := fun k hk ↦ by
    rcases Nat.eq_zero_or_pos k.1 with hk0 | hkpos
    · have h1 : 1 < n := by omega
      rw [show k = ⟨0, hk0 ▸ k.isLt⟩ from Fin.ext hk0, hd0 (hk0 ▸ k.isLt)]
      simpa [leadingPrincipalMinor_one_of_pos A h1.le] using hmin 1 h1
    · obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hkpos.ne'
      let k' : Fin (n - 1) := ⟨m, by omega⟩
      rw [show k = ⟨k'.1 + 1, by omega⟩ from Fin.ext hm, hd_succ k']
      exact div_pos (hmin (m + 2) (by omega)) (hmin (m + 1) (by omega))
  have hd_nn : ∀ k : Fin n, 0 ≤ d k := fun k ↦ by
    by_cases hk : k.1 + 1 < n
    · exact (hd_pos_lt k hk).le
    · rcases Nat.eq_zero_or_pos k.1 with hk0 | hkpos
      · have hn1 : n = 1 := by omega
        subst hn1; rw [show k = ⟨0, by omega⟩ from Fin.ext hk0, hd0 (by omega)]; exact hnn _ _
      · obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hkpos.ne'
        let k' : Fin (n - 1) := ⟨m, by omega⟩
        rw [show k = ⟨k'.1 + 1, by omega⟩ from Fin.ext hm, hd_succ k',
          leadingPrincipalMinor_congr A (by omega : k'.1 + 2 ≤ n) le_rfl (by dsimp [k']; omega),
          leadingPrincipalMinor_self]
        exact div_nonneg hdet (hmin (k'.1 + 1) (by dsimp [k']; omega)).le
  have hL_nn : ∀ i j, 0 ≤ L i j := fun i j ↦ by
    by_cases hij : i = j
    · subst hij; rw [hLdiag]; exact zero_le_one
    · by_cases hij1 : (i : ℕ) = (j : ℕ) + 1
      · have hstep := (hLU_adj ⟨j.1, by omega⟩).1
        rw [show (⟨j.1 + 1, by omega⟩ : Fin n) = i from Fin.ext hij1.symm] at hstep
        exact hstep ▸ div_nonneg (hnn _ _) (hd_pos_lt j (by omega)).le
      · rw [hL i j ⟨fun h ↦ hij (Fin.ext h), hij1⟩]
  have hU_nn : ∀ i j, 0 ≤ U i j := fun i j ↦ by
    by_cases hij : i = j
    · subst hij; rw [hUdiag]; exact zero_le_one
    · by_cases hij1 : (j : ℕ) = (i : ℕ) + 1
      · have hstep := (hLU_adj ⟨i.1, by omega⟩).2
        rw [show (⟨i.1 + 1, by omega⟩ : Fin n) = j from Fin.ext hij1.symm] at hstep
        exact hstep ▸ div_nonneg (hnn _ _) (hd_pos_lt i (by omega)).le
      · rw [hU i j ⟨fun h ↦ hij (Fin.ext h).symm, hij1⟩]
  rw [hfact]
  exact ((PaperLib.Matrix.IsLowerBidiagonal.isTotallyNonneg hL hL_nn).mul
    (IsTotallyNonneg.diagonal hd_nn)).mul
    (PaperLib.Matrix.IsUpperBidiagonal.isTotallyNonneg hU hU_nn)

/-- Over an ordered field, an entrywise nonnegative infinite tridiagonal matrix whose leading block
determinants `(A.leadingBlock n).det` are all strictly positive is totally nonnegative. -/
theorem IsTridiagonalSeq.isTotallyNonneg_of_leadingBlock_det_pos {F : Type*}
    [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    {A : Matrix ℕ ℕ F} (hA : A.IsTridiagonalSeq) (hnn : ∀ i j, 0 ≤ A i j)
    (hpos : ∀ n : ℕ, 0 < (A.leadingBlock n).det) : A.IsTotallyNonneg := by
  rw [isTotallyNonneg_nat_iff_forall_leadingBlock]; intro n
  exact (hA.leadingBlock n).isTotallyNonneg_of_leadingPrincipalMinor_pos
    (fun i j ↦ hnn i.1 j.1)
    (fun p hp ↦ by rw [leadingBlock_leadingPrincipalMinor]; exact hpos p)
    (hpos n).le

end LDU

/-! ### 4. Principal-minor and contiguous-principal-minor criteria -/

section PrincipalMinorCriteria

/-- If `S₁` and `S₂` are disjoint finite index sets with vanishing off-diagonal block `A[S₁, S₂]`,
then `A.principalMinor (S₁ ∪ S₂) = A.principalMinor S₁ * A.principalMinor S₂`. -/
theorem principalMinor_union_eq_mul_of_eq_zero {ι R : Type*} [DecidableEq ι] [CommRing R]
    (A : Matrix ι ι R) {S₁ S₂ : Finset ι} (hdisj : Disjoint S₁ S₂)
    (hzero : ∀ i ∈ S₁, ∀ j ∈ S₂, A i j = 0) :
    A.principalMinor (S₁ ∪ S₂) = A.principalMinor S₁ * A.principalMinor S₂ := by
  classical
  let e : ↥S₁ ⊕ ↥S₂ ≃ ↥(S₁ ∪ S₂) :=
    { toFun := fun x ↦ match x with
        | Sum.inl i => ⟨i.1, Finset.mem_union_left S₂ i.2⟩
        | Sum.inr j => ⟨j.1, Finset.mem_union_right S₁ j.2⟩
      invFun := fun x ↦ if hx : x.1 ∈ S₁ then Sum.inl ⟨x.1, hx⟩
        else Sum.inr ⟨x.1, (Finset.mem_union.mp x.2).resolve_left hx⟩
      left_inv := fun x ↦ by
        rcases x with i | j
        · simp [i.2]
        · simp [Finset.disjoint_right.mp hdisj j.2]
      right_inv := fun x ↦ by by_cases hx : x.1 ∈ S₁ <;> simp [hx] }
  rw [principalMinor_def, principalMinor_def, principalMinor_def, ← det_submatrix_equiv_self e]
  have hblk : (A.submatrix (Subtype.val : ↥(S₁ ∪ S₂) → ι) Subtype.val).submatrix e e =
      Matrix.fromBlocks (A.submatrix (Subtype.val : ↥S₁ → ι) Subtype.val) 0
        (Matrix.of fun (j : ↥S₂) (i : ↥S₁) ↦ A j.1 i.1)
        (A.submatrix (Subtype.val : ↥S₂ → ι) Subtype.val) := by
    ext (i | i) (j | j)
    · rfl
    · simpa [e] using hzero i.1 i.2 j.1 j.2
    · rfl
    · rfl
  rw [hblk, det_fromBlocks_zero₁₂]

/-- Splitting a non-contiguous nonempty index set `S : Finset (Fin n)` of a tridiagonal matrix at
its first gap from `S.min'` expresses `A.principalMinor S` as the product of a contiguous
principal minor starting at `S.min'` and a strictly smaller principal minor. -/
theorem IsTridiagonal.principalMinor_split_gap {n : ℕ} {R : Type*} [CommRing R]
    {A : Matrix (Fin n) (Fin n) R} (hA : A.IsTridiagonal) {S : Finset (Fin n)}
    (hS : S.Nonempty) (hgap : ¬ Finset.Icc (S.min' hS) (S.max' hS) ⊆ S) :
    ∃ (b : Fin n) (S₂ : Finset (Fin n)),
      S.min' hS ≤ b ∧ S₂.Nonempty ∧ S₂.card < S.card ∧
      A.principalMinor S = A.principalMinor (Finset.Icc (S.min' hS) b) * A.principalMinor S₂ := by
  let a := S.min' hS
  let M := S.max' hS
  let gaps := (Finset.Icc a M).filter (· ∉ S)
  have hg_ne : gaps.Nonempty := by
    obtain ⟨x, hxI, hxS⟩ := Finset.not_subset.mp hgap
    exact ⟨x, Finset.mem_filter.mpr ⟨hxI, hxS⟩⟩
  let g := gaps.min' hg_ne
  have hg_mem : g ∈ gaps := Finset.min'_mem gaps hg_ne
  have hg_Icc : g ∈ Finset.Icc a M := (Finset.mem_filter.mp hg_mem).1
  have hg_nS : g ∉ S := (Finset.mem_filter.mp hg_mem).2
  have ha_lt_g : a < g := lt_of_le_of_ne (Finset.mem_Icc.mp hg_Icc).1 fun h ↦
    hg_nS (h ▸ Finset.min'_mem S hS)
  have hg_lt_M : g < M := lt_of_le_of_ne (Finset.mem_Icc.mp hg_Icc).2 fun h ↦
    hg_nS (h.symm ▸ Finset.max'_mem S hS)
  let b : Fin n := ⟨g.1 - 1, by omega⟩
  let S₁ := S.filter (· < g)
  let S₂ := S.filter (g < ·)
  have hS_eq : S = S₁ ∪ S₂ := by
    ext x; simp only [S₁, S₂, Finset.mem_union, Finset.mem_filter]
    refine ⟨fun hx ↦ ?_, fun hx ↦ hx.elim And.left And.left⟩
    rcases lt_trichotomy x g with hlt | rfl | hgt
    · exact Or.inl ⟨hx, hlt⟩
    · exact absurd hx hg_nS
    · exact Or.inr ⟨hx, hgt⟩
  have hdisj : Disjoint S₁ S₂ := Finset.disjoint_left.mpr fun x hx1 hx2 ↦
    absurd ((Finset.mem_filter.mp hx1).2.trans (Finset.mem_filter.mp hx2).2) (lt_irrefl x)
  have hS₁_eq : S₁ = Finset.Icc a b := by
    ext x; simp only [S₁, Finset.mem_filter, Finset.mem_Icc]
    refine ⟨fun ⟨hxS, _⟩ ↦ ⟨Finset.min'_le S x hxS, Fin.le_def.mpr (by dsimp [b]; omega)⟩,
      fun ⟨hax, hxb⟩ ↦ ?_⟩
    have hx_lt_g : x < g := Fin.lt_def.mpr (by have : x.1 ≤ g.1 - 1 := hxb; omega)
    refine ⟨?_, hx_lt_g⟩; by_contra hxnS
    have hx_Icc : x ∈ Finset.Icc a M :=
      Finset.mem_Icc.mpr ⟨hax, le_trans hx_lt_g.le (Finset.mem_Icc.mp hg_Icc).2⟩
    exact not_le_of_gt hx_lt_g (Finset.min'_le gaps x (Finset.mem_filter.mpr ⟨hx_Icc, hxnS⟩))
  have hS₂_card : S₂.card < S.card := by
    rw [hS_eq, Finset.card_union_of_disjoint hdisj]
    have h1 : 0 < S₁.card := Finset.card_pos.mpr
      ⟨a, Finset.mem_filter.mpr ⟨Finset.min'_mem S hS, ha_lt_g⟩⟩
    omega
  have hzero : ∀ x ∈ S₁, ∀ y ∈ S₂, A x y = 0 := fun x hx y hy ↦ by
    have hx' : x < g := (Finset.mem_filter.mp hx).2
    have hy' : g < y := (Finset.mem_filter.mp hy).2
    exact hA x y (Or.inl (by omega))
  refine ⟨b, S₂, Fin.le_def.mpr (by dsimp [b]; omega),
    ⟨M, Finset.mem_filter.mpr ⟨Finset.max'_mem S hS, hg_lt_M⟩⟩, hS₂_card, ?_⟩
  have hsplit := principalMinor_union_eq_mul_of_eq_zero A hdisj hzero
  rwa [← hS_eq, hS₁_eq] at hsplit

/-- Over any commutative ring, every principal minor of a tridiagonal `Fin n × Fin n` matrix
decomposes as a product of contiguous principal minors `A.principalMinor (Finset.Icc a b)`. -/
theorem IsTridiagonal.exists_list_Icc_prod_eq_principalMinor {n : ℕ} {R : Type*} [CommRing R]
    {A : Matrix (Fin n) (Fin n) R} (hA : A.IsTridiagonal) (S : Finset (Fin n)) :
    ∃ L : List (Fin n × Fin n), (∀ ab ∈ L, ab.1 ≤ ab.2) ∧
      A.principalMinor S = (L.map fun ab ↦ A.principalMinor (Finset.Icc ab.1 ab.2)).prod := by
  have haux : ∀ (m : ℕ) (S : Finset (Fin n)), S.card = m →
      ∃ L : List (Fin n × Fin n), (∀ ab ∈ L, ab.1 ≤ ab.2) ∧
        A.principalMinor S = (L.map fun ab ↦ A.principalMinor (Finset.Icc ab.1 ab.2)).prod := by
    intro m; induction m using Nat.strong_induction_on with
    | ind m ih =>
      intro S hcard; rcases S.eq_empty_or_nonempty with rfl | hS
      · exact ⟨[], fun _ h ↦ by simp at h, by simp⟩
      · by_cases hsub : Finset.Icc (S.min' hS) (S.max' hS) ⊆ S
        · have hSeq : S = Finset.Icc (S.min' hS) (S.max' hS) := Finset.Subset.antisymm
            (fun x hx ↦ Finset.mem_Icc.mpr ⟨Finset.min'_le S x hx, Finset.le_max' S x hx⟩) hsub
          refine ⟨[(S.min' hS, S.max' hS)], fun ab hab ↦ ?_, by simp [← hSeq]⟩
          simp only [List.mem_singleton] at hab; subst hab
          exact Finset.min'_le S (S.max' hS) (Finset.max'_mem S hS)
        · obtain ⟨b, S₂, hab, -, hS₂_card, hsplit⟩ := hA.principalMinor_split_gap hS hsub
          obtain ⟨L₂, hL₂_le, hL₂_prod⟩ := ih S₂.card (hcard ▸ hS₂_card) S₂ rfl
          refine ⟨(S.min' hS, b) :: L₂, fun ab hab_mem ↦
            (List.mem_cons.mp hab_mem).elim (fun h ↦ h ▸ hab) (hL₂_le ab), ?_⟩
          simp [hsplit, hL₂_prod]
  exact haux S.card S rfl

/-- Over an ordered commutative ring, nonnegativity of all contiguous principal minors of a
tridiagonal `Fin n × Fin n` matrix implies nonnegativity of all principal minors. -/
theorem IsTridiagonal.principalMinor_nonneg_of_contiguous {n : ℕ} {R : Type*}
    [CommRing R] [PartialOrder R] [IsOrderedRing R]
    {A : Matrix (Fin n) (Fin n) R} (hA : A.IsTridiagonal)
    (hcontig : ∀ a b : Fin n, a ≤ b → 0 ≤ A.principalMinor (Finset.Icc a b))
    (S : Finset (Fin n)) : 0 ≤ A.principalMinor S := by
  obtain ⟨L, hL_le, hprod⟩ := hA.exists_list_Icc_prod_eq_principalMinor S; rw [hprod]
  exact List.prod_nonneg fun x hx ↦ by
    obtain ⟨ab, hab, rfl⟩ := List.mem_map.mp hx; exact hcontig ab.1 ab.2 (hL_le ab hab)

private lemma principalMinor_Icc_eq_det_contiguousSubmatrix {n : ℕ} {R : Type*} [CommRing R]
    (A : Matrix (Fin n) (Fin n) R) {a b : Fin n} (hab : a ≤ b) :
    A.principalMinor (Finset.Icc a b) =
      (A.contiguousSubmatrix (b.1 - a.1 + 1) (i₀ := a.1) (j₀ := a.1)
        (by have : a.1 ≤ b.1 := hab; have : b.1 < n := b.isLt; omega)
        (by have : a.1 ≤ b.1 := hab; have : b.1 < n := b.isLt; omega)).det := by
  have _hab' : a.1 ≤ b.1 := hab
  rw [principalMinor_def, contiguousSubmatrix_def]
  let e : Fin (b.1 - a.1 + 1) ≃ ↥(Finset.Icc a b) :=
    { toFun := fun i ↦ ⟨⟨a.1 + i.1, by omega⟩, Finset.mem_Icc.mpr
        ⟨Fin.le_def.mpr (by dsimp; omega), Fin.le_def.mpr (by dsimp; omega)⟩⟩
      invFun := fun x ↦ ⟨x.1.1 - a.1, by
        have hx := Finset.mem_Icc.mp x.2
        have _hax : a.1 ≤ x.1.1 := hx.1; have _hxb : x.1.1 ≤ b.1 := hx.2; omega⟩
      left_inv := fun i ↦ Fin.ext (by dsimp; omega)
      right_inv := fun x ↦ Subtype.ext (Fin.ext (by
        have hax : a.1 ≤ x.1.1 := (Finset.mem_Icc.mp x.2).1; dsimp; omega)) }
  rw [← det_submatrix_equiv_self e]; rfl

private lemma det_contiguousSubmatrix_eq_principalMinor_Icc {n : ℕ} {R : Type*} [CommRing R]
    (A : Matrix (Fin n) (Fin n) R) {k i₀ : ℕ} (hi : i₀ + k ≤ n) (hk : 1 ≤ k) :
    (A.contiguousSubmatrix k hi hi).det =
      A.principalMinor (Finset.Icc ⟨i₀, by omega⟩ ⟨i₀ + (k - 1), by omega⟩) := by
  rw [principalMinor_Icc_eq_det_contiguousSubmatrix A (Fin.le_def.mpr (by dsimp; omega)),
    ← det_submatrix_equiv_self (finCongr (show (i₀ + (k - 1)) - i₀ + 1 = k by omega))]
  congr 1

/-- Over `ℝ`, an entrywise nonnegative tridiagonal `Fin n × Fin n` matrix is totally nonnegative if
and only if all of its principal minors are nonnegative. -/
theorem IsTridiagonal.isTotallyNonneg_iff_principalMinor_nonneg {n : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsTridiagonal) (hnn : ∀ i j, 0 ≤ A i j) :
    A.IsTotallyNonneg ↔ ∀ S : Finset (Fin n), 0 ≤ A.principalMinor S := by
  refine ⟨fun hTN S ↦ hTN.principalMinor_nonneg S, fun hpm ↦ ?_⟩
  have hpert : ∀ ε : ℝ, 0 < ε → (A + ε • (1 : Matrix (Fin n) (Fin n) ℝ)).IsTotallyNonneg := by
    intro ε hε
    have hAε_nn : ∀ i j, 0 ≤ (A + ε • (1 : Matrix (Fin n) (Fin n) ℝ)) i j := fun i j ↦ by
      simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply]
      split_ifs <;> linarith [hnn i j]
    have hminor_pos : ∀ (p : ℕ) (hp : p ≤ n),
        0 < (A + ε • (1 : Matrix (Fin n) (Fin n) ℝ)).leadingPrincipalMinor hp := fun p hp ↦ by
      let e : Fin p ↪ Fin n := ⟨Fin.castLE hp, Fin.castLE_injective hp⟩
      have hsub : (A + ε • (1 : Matrix (Fin n) (Fin n) ℝ)).leadingPrincipalSubmatrix hp =
          A.leadingPrincipalSubmatrix hp + diagonal (fun _ : Fin p ↦ ε) := by
        ext i j; simp only [leadingPrincipalSubmatrix_apply, Matrix.add_apply, Matrix.smul_apply,
          Matrix.one_apply, Matrix.diagonal_apply, smul_eq_mul, (Fin.castLE_injective hp).eq_iff]
        split_ifs <;> ring
      rw [leadingPrincipalMinor_def, hsub, det_add_diagonal_eq_sum_principalMinor]
      have h0 : 0 < (∏ _ ∈ (∅ : Finset (Fin p))ᶜ, ε) *
          (A.leadingPrincipalSubmatrix hp).principalMinor ∅ := by
        rw [principalMinor_empty, mul_one, Finset.compl_empty]; exact Finset.prod_pos fun _ _ ↦ hε
      refine lt_of_lt_of_le h0 (Finset.single_le_sum (fun s _ ↦
        mul_nonneg (Finset.prod_nonneg fun _ _ ↦ hε.le) (by
          rw [leadingPrincipalSubmatrix_def]; change 0 ≤ (A.submatrix e e).principalMinor s
          rw [principalMinor_submatrix A e s]; exact hpm (s.map e))) (Finset.mem_univ ∅))
    exact (hA.add (isTridiagonal_one.smul ε)).isTotallyNonneg_of_leadingPrincipalMinor_pos hAε_nn
      (fun p hp ↦ hminor_pos p (Nat.le_of_lt hp))
      (by simpa [leadingPrincipalMinor_self] using (hminor_pos n le_rfl).le)
  intro k rows cols hrows hcols
  let f : ℝ → ℝ := fun ε ↦ ((A + ε • (1 : Matrix (Fin n) (Fin n) ℝ)).submatrix rows cols).det
  have hcont : Continuous f := (continuous_pi fun i ↦ continuous_pi fun j ↦
    continuous_const.add (continuous_id.mul continuous_const)).matrix_det
  have htend : Filter.Tendsto f (𝓝[>] (0 : ℝ)) (𝓝 (f 0)) :=
    (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
  simpa [f] using ge_of_tendsto htend
    (Filter.eventually_of_mem self_mem_nhdsWithin fun ε hε ↦ hpert ε hε hrows hcols)

/-- Over `ℝ`, an entrywise nonnegative tridiagonal `Fin n × Fin n` matrix is totally nonnegative if
and only if all of its contiguous principal minors `A.principalMinor (Finset.Icc a b)` (`a ≤ b`)
are nonnegative. -/
theorem IsTridiagonal.isTotallyNonneg_iff_contiguous_principalMinor_nonneg {n : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsTridiagonal) (hnn : ∀ i j, 0 ≤ A i j) :
    A.IsTotallyNonneg ↔ ∀ a b : Fin n, a ≤ b → 0 ≤ A.principalMinor (Finset.Icc a b) := by
  rw [hA.isTotallyNonneg_iff_principalMinor_nonneg hnn]
  exact ⟨fun h a b _ ↦ h (Finset.Icc a b), fun h S ↦ hA.principalMinor_nonneg_of_contiguous h S⟩

/-- Contiguous-submatrix variant of
`Matrix.IsTridiagonal.isTotallyNonneg_iff_contiguous_principalMinor_nonneg`. -/
theorem IsTridiagonal.isTotallyNonneg_iff_contiguousSubmatrix_nonneg {n : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsTridiagonal) (hnn : ∀ i j, 0 ≤ A i j) :
    A.IsTotallyNonneg ↔
      ∀ (k i₀ : ℕ) (hi : i₀ + k ≤ n), 0 ≤ (A.contiguousSubmatrix k hi hi).det := by
  rw [hA.isTotallyNonneg_iff_contiguous_principalMinor_nonneg hnn]
  refine ⟨fun h k i₀ hi ↦ ?_, fun h a b hab ↦ ?_⟩
  · rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp [contiguousSubmatrix_def, det_isEmpty]
    · rw [det_contiguousSubmatrix_eq_principalMinor_Icc A hi hk]
      exact h _ _ (Fin.le_def.mpr (by dsimp; omega))
  · rw [principalMinor_Icc_eq_det_contiguousSubmatrix A hab]; exact h _ _ _

/-- Over `ℝ`, an entrywise nonnegative infinite tridiagonal matrix `A : Matrix ℕ ℕ ℝ` is totally
nonnegative if and only if all of its finite principal minors `A.principalMinor S` are
nonnegative. -/
theorem IsTridiagonalSeq.isTotallyNonneg_iff_principalMinor_nonneg
    {A : Matrix ℕ ℕ ℝ} (hA : A.IsTridiagonalSeq) (hnn : ∀ i j, 0 ≤ A i j) :
    A.IsTotallyNonneg ↔ ∀ S : Finset ℕ, 0 ≤ A.principalMinor S := by
  refine ⟨fun hTN S ↦ hTN.principalMinor_nonneg S, fun hpm ↦ ?_⟩
  rw [isTotallyNonneg_nat_iff_forall_leadingBlock]; intro n
  rw [(hA.leadingBlock n).isTotallyNonneg_iff_principalMinor_nonneg fun i j ↦ hnn i.1 j.1]
  intro S; rw [leadingBlock_principalMinor]; exact hpm _

/-- Over `ℝ`, an entrywise nonnegative infinite tridiagonal matrix `A : Matrix ℕ ℕ ℝ` is totally
nonnegative if and only if all of its contiguous principal minors
`A.principalMinor (Finset.Icc a b)` (`a ≤ b`) are nonnegative. -/
theorem IsTridiagonalSeq.isTotallyNonneg_iff_contiguous_principalMinor_nonneg
    {A : Matrix ℕ ℕ ℝ} (hA : A.IsTridiagonalSeq) (hnn : ∀ i j, 0 ≤ A i j) :
    A.IsTotallyNonneg ↔ ∀ a b : ℕ, a ≤ b → 0 ≤ A.principalMinor (Finset.Icc a b) := by
  refine ⟨fun hTN a b _ ↦ hTN.principalMinor_nonneg (Finset.Icc a b), fun hcontig ↦ ?_⟩
  rw [isTotallyNonneg_nat_iff_forall_leadingBlock]; intro n
  rw [(hA.leadingBlock n).isTotallyNonneg_iff_contiguous_principalMinor_nonneg
    fun i j ↦ hnn i.1 j.1]
  intro a b hab; rw [leadingBlock_principalMinor]
  have hmap : (Finset.Icc a b).map ⟨Fin.val, Fin.val_injective⟩ = Finset.Icc a.1 b.1 := by
    ext x; simp only [Finset.mem_map, Finset.mem_Icc, Function.Embedding.coeFn_mk]
    exact ⟨fun ⟨y, ⟨hay, hyb⟩, heq⟩ ↦ heq ▸ ⟨hay, hyb⟩,
      fun ⟨hax, hxb⟩ ↦ ⟨⟨x, by omega⟩, ⟨hax, hxb⟩, rfl⟩⟩
  rw [hmap]; exact hcontig a.1 b.1 hab

end PrincipalMinorCriteria

/-! ### 5. Irreducible nonnegative tridiagonal criterion -/

section IrreducibleTridiagonal

section Defs
variable {R : Type*} [Zero R]

/-- An infinite matrix `A : Matrix ℕ ℕ R` is **irreducible tridiagonal** if it is tridiagonal
and every immediate superdiagonal entry `A i (i + 1)` and subdiagonal entry `A (i + 1) i` is
nonzero. -/
def IsIrreducibleTridiagonalSeq (A : Matrix ℕ ℕ R) : Prop :=
  A.IsTridiagonalSeq ∧ ∀ i : ℕ, A i (i + 1) ≠ 0 ∧ A (i + 1) i ≠ 0

theorem isIrreducibleTridiagonalSeq_def (A : Matrix ℕ ℕ R) :
    A.IsIrreducibleTridiagonalSeq ↔
      A.IsTridiagonalSeq ∧ ∀ i : ℕ, A i (i + 1) ≠ 0 ∧ A (i + 1) i ≠ 0 := Iff.rfl

@[grind =] theorem isIrreducibleTridiagonalSeq_iff {A : Matrix ℕ ℕ R} :
    A.IsIrreducibleTridiagonalSeq ↔
      A.IsTridiagonalSeq ∧ ∀ i : ℕ, A i (i + 1) ≠ 0 ∧ A (i + 1) i ≠ 0 := Iff.rfl

theorem IsIrreducibleTridiagonalSeq.isTridiagonalSeq {A : Matrix ℕ ℕ R}
    (hA : A.IsIrreducibleTridiagonalSeq) : A.IsTridiagonalSeq := hA.1

@[simp, grind =] theorem isIrreducibleTridiagonalSeq_transpose_iff {A : Matrix ℕ ℕ R} :
    Aᵀ.IsIrreducibleTridiagonalSeq ↔ A.IsIrreducibleTridiagonalSeq := by
  simp only [isIrreducibleTridiagonalSeq_iff, isTridiagonalSeq_transpose_iff, transpose_apply]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, fun i ↦ (h2 i).symm⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, fun i ↦ (h2 i).symm⟩⟩

theorem IsIrreducibleTridiagonalSeq.transpose {A : Matrix ℕ ℕ R}
    (hA : A.IsIrreducibleTridiagonalSeq) : Aᵀ.IsIrreducibleTridiagonalSeq :=
  isIrreducibleTridiagonalSeq_transpose_iff.mpr hA

theorem IsIrreducibleTridiagonalSeq.leadingBlock {A : Matrix ℕ ℕ R}
    (hA : A.IsIrreducibleTridiagonalSeq) (n : ℕ) : (A.leadingBlock n).IsIrredTridiagonal :=
  isIrredTridiagonal_iff.mpr
    ⟨hA.1.leadingBlock n,
      fun i j hij ↦ by simpa [leadingBlock_apply, ← hij] using (hA.2 i.1).1,
      fun i j hij ↦ by simpa [leadingBlock_apply, ← hij] using (hA.2 j.1).2⟩

theorem isIrreducibleTridiagonalSeq_iff_forall_leadingBlock (A : Matrix ℕ ℕ R) :
    A.IsIrreducibleTridiagonalSeq ↔ ∀ n : ℕ, (A.leadingBlock n).IsIrredTridiagonal :=
  ⟨fun h n ↦ h.leadingBlock n, fun h ↦
    ⟨(isTridiagonalSeq_iff_forall_leadingBlock A).mpr fun n ↦ (h n).isTridiagonal,
      fun i ↦ ⟨(h (i + 2)).superdiag_ne_zero (i := ⟨i, by omega⟩) (j := ⟨i + 1, by omega⟩) rfl,
        (h (i + 2)).subdiag_ne_zero (i := ⟨i + 1, by omega⟩) (j := ⟨i, by omega⟩) rfl⟩⟩⟩
end Defs

section Criteria

/-- **Irreducible nonnegative tridiagonal criterion (finite `Fin n × Fin n` case)**: over an
ordered field `F`, an entrywise nonnegative irreducible tridiagonal matrix `A` is totally
nonnegative if and only if all of its strict leading principal minors `Δ_p` (`p < n`) are strictly
positive and `0 ≤ A.det`. -/
theorem IsIrredTridiagonal.isTotallyNonneg_iff {n : ℕ} {F : Type*}
    [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    {A : Matrix (Fin n) (Fin n) F} (hA : A.IsIrredTridiagonal) (hnn : ∀ i j, 0 ≤ A i j) :
    A.IsTotallyNonneg ↔
      (∀ (p : ℕ) (hp : p < n), 0 < A.leadingPrincipalMinor (Nat.le_of_lt hp)) ∧ 0 ≤ A.det := by
  refine ⟨fun hTN ↦ ⟨fun p hp ↦ ?_, ?_⟩,
    fun ⟨hmin, hdet⟩ ↦ hA.isTridiagonal.isTotallyNonneg_of_leadingPrincipalMinor_pos hnn hmin hdet⟩
  · cases p with
    | zero => rw [leadingPrincipalMinor_zero]; exact zero_lt_one
    | succ m =>
      have hminor_nn : 0 ≤ A.leadingPrincipalMinor (Nat.le_of_lt hp) := by
        rw [leadingPrincipalMinor_def, leadingPrincipalSubmatrix_def]
        exact hTN (Fin.strictMono_castLE (Nat.le_of_lt hp))
          (Fin.strictMono_castLE (Nat.le_of_lt hp))
      refine lt_of_le_of_ne hminor_nn fun hzero ↦ ?_
      have hm2 : m + 2 ≤ n := by omega
      let B : Matrix (Fin (m + 2)) (Fin (m + 2)) F := A.leadingPrincipalSubmatrix hm2
      have hDJ := (hA.isTridiagonal.leadingPrincipalSubmatrix hm2).det_interiorCore_mul_det
      have hTL_sub : B.submatrix (Fin.last (m + 1)).succAbove (Fin.last (m + 1)).succAbove =
          A.leadingPrincipalSubmatrix (Nat.le_of_lt hp) := by ext i j; simp [B, Fin.succAbove_last]
      have hcore_nn : 0 ≤ (interiorCore B).det := by
        let f : Fin m → Fin n := fun i ↦ ⟨i.1 + 1, by omega⟩
        have hsub : interiorCore B = A.submatrix f f := by ext i j; rfl
        exact hsub ▸ hTN (fun _ _ hab ↦ Nat.succ_lt_succ hab) (fun _ _ hab ↦ Nat.succ_lt_succ hab)
      have hLHS_nn : 0 ≤ (interiorCore B).det * B.det :=
        mul_nonneg hcore_nn (hTN (Fin.strictMono_castLE hm2) (Fin.strictMono_castLE hm2))
      have hprod_pos :
          0 < (∏ k : Fin (m + 1), B k.castSucc k.succ) *
            (∏ k : Fin (m + 1), B k.succ k.castSucc) :=
        mul_pos
          (Finset.prod_pos fun k _ ↦
            lt_of_le_of_ne (hnn _ _)
              (hA.superdiag_ne_zero (i := ⟨k.1, by omega⟩) (j := ⟨k.1 + 1, by omega⟩) rfl).symm)
          (Finset.prod_pos fun k _ ↦
            lt_of_le_of_ne (hnn _ _)
              (hA.subdiag_ne_zero (i := ⟨k.1 + 1, by omega⟩) (j := ⟨k.1, by omega⟩) rfl).symm)
      rw [show (B.submatrix (Fin.last (m + 1)).succAbove (Fin.last (m + 1)).succAbove).det = 0 by
        rw [hTL_sub, ← leadingPrincipalMinor_def]; exact hzero.symm, zero_mul, zero_sub] at hDJ
      linarith
  · simpa [submatrix_id_id] using hTN strictMono_id strictMono_id

/-- **Irreducible nonnegative tridiagonal criterion (infinite `ℕ × ℕ` case)**: over an ordered
field `F`, an entrywise nonnegative infinite irreducible tridiagonal matrix `A : Matrix ℕ ℕ F` is
totally nonnegative if and only if every leading principal minor `(A.leadingBlock p).det` (`p : ℕ`)
is strictly positive. -/
theorem IsIrreducibleTridiagonalSeq.isTotallyNonneg_iff {F : Type*}
    [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    {A : Matrix ℕ ℕ F} (hA : A.IsIrreducibleTridiagonalSeq) (hnn : ∀ i j, 0 ≤ A i j) :
    A.IsTotallyNonneg ↔ ∀ p : ℕ, 0 < (A.leadingBlock p).det := by
  refine ⟨fun hTN p ↦ ?_,
    fun hpos ↦ hA.isTridiagonalSeq.isTotallyNonneg_of_leadingBlock_det_pos hnn hpos⟩
  have hblock_tn : (A.leadingBlock (p + 1)).IsTotallyNonneg :=
    (isTotallyNonneg_nat_iff_forall_leadingBlock A).mp hTN (p + 1)
  have hiff := ((hA.leadingBlock (p + 1)).isTotallyNonneg_iff fun i j ↦ hnn i.1 j.1).mp hblock_tn
  simpa [leadingBlock_leadingPrincipalMinor] using hiff.1 p (Nat.lt_succ_self p)

end Criteria

end IrreducibleTridiagonal

/-! ### 6. Non-vacuity and sharpness witnesses -/

section Witnesses

private lemma isTridiagonal_finTwo {R : Type*} [Zero R] (A : Matrix (Fin 2) (Fin 2) R) :
    A.IsTridiagonal := fun i j hij ↦ by omega

/-- Sharpness and positive witness on `Fin 2`: the all-ones `2 × 2` matrix is entrywise
nonnegative, irreducible tridiagonal, and totally nonnegative with `det = 0`, showing that
`0 ≤ A.det` in `Matrix.IsIrredTridiagonal.isTotallyNonneg_iff` cannot be strengthened to
`0 < A.det`. -/
theorem exists_isIrredTridiagonal_isTotallyNonneg_det_zero_finTwo :
    ∃ A : Matrix (Fin 2) (Fin 2) ℝ,
      A.IsIrredTridiagonal ∧ (∀ i j, 0 ≤ A i j) ∧ A.IsTotallyNonneg ∧ A.det = 0 := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun _ _ ↦ 1
  have hIrr : A.IsIrredTridiagonal := isIrredTridiagonal_iff.mpr
    ⟨isTridiagonal_finTwo A, fun i j _ ↦ by simp [A], fun i j _ ↦ by simp [A]⟩
  have hnn : ∀ i j, 0 ≤ A i j := fun _ _ ↦ zero_le_one
  have hdet : A.det = 0 := by rw [det_fin_two]; simp [A]
  refine ⟨A, hIrr, hnn, (hIrr.isTotallyNonneg_iff hnn).mpr ⟨fun p hp ↦ ?_, hdet.symm.le⟩, hdet⟩
  interval_cases p
  · simp [leadingPrincipalMinor_zero]
  · rw [leadingPrincipalMinor_one_of_pos A (by omega)]; simp [A]

/-- Negative witness on `Fin 2`: an entrywise strictly positive irreducible tridiagonal `2 × 2`
matrix that is not totally nonnegative (`det = -3 < 0`). -/
theorem exists_isIrredTridiagonal_entry_pos_not_isTotallyNonneg_finTwo :
    ∃ A : Matrix (Fin 2) (Fin 2) ℝ,
      A.IsIrredTridiagonal ∧ (∀ i j, 0 < A i j) ∧ ¬ A.IsTotallyNonneg := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = j then 1 else 2
  have hIrr : A.IsIrredTridiagonal := isIrredTridiagonal_iff.mpr
    ⟨isTridiagonal_finTwo A,
      fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all [A],
      fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all [A]⟩
  refine ⟨A, hIrr, fun i j ↦ by fin_cases i <;> fin_cases j <;> norm_num [A], fun hTN ↦ ?_⟩
  have hdet : 0 ≤ A.det := by simpa [submatrix_id_id] using hTN strictMono_id strictMono_id
  rw [det_fin_two] at hdet; simp only [A, Matrix.of_apply] at hdet; norm_num at hdet

/-- Sharpness witness on `Fin 2` for irreducibility: `[[0, 1], [0, 1]]` is nonnegative,
tridiagonal, and totally nonnegative (upper bidiagonal), yet reducible with `Δ_1 = 0`. -/
theorem exists_isTridiagonal_isTotallyNonneg_not_isIrredTridiagonal_finTwo :
    ∃ A : Matrix (Fin 2) (Fin 2) ℝ,
      A.IsTridiagonal ∧ (∀ i j, 0 ≤ A i j) ∧ A.IsTotallyNonneg ∧
        ¬ A.IsIrredTridiagonal ∧ A.leadingPrincipalMinor (show 1 ≤ 2 by decide) = 0 := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun _ j ↦ if j = 1 then 1 else 0
  have hU : A.IsUpperBidiagonal := fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all [A]
  have hnn : ∀ i j, 0 ≤ A i j := fun i j ↦ by fin_cases i <;> fin_cases j <;> norm_num [A]
  exact ⟨A, hU.isTridiagonal, hnn, PaperLib.Matrix.IsUpperBidiagonal.isTotallyNonneg hU hnn,
    fun h ↦ by have h10 := h.subdiag_ne_zero (i := 1) (j := 0) rfl; simp [A] at h10,
    by rw [leadingPrincipalMinor_one_of_pos A (by omega)]; simp [A]⟩

/-- Non-vacuity witness on `ℕ × ℕ`: the infinite tridiagonal Toeplitz matrix with `2` on the main
diagonal and `1` on the first sub- and superdiagonals is irreducible tridiagonal, entrywise
nonnegative, has `(T.leadingBlock n).det = n + 1 > 0` for all `n`, and is totally nonnegative. -/
theorem exists_isIrreducibleTridiagonalSeq_isTotallyNonneg :
    ∃ T : Matrix ℕ ℕ ℝ,
      T.IsIrreducibleTridiagonalSeq ∧ (∀ i j, 0 ≤ T i j) ∧
        (∀ n : ℕ, (T.leadingBlock n).det = (n : ℝ) + 1) ∧ T.IsTotallyNonneg := by
  let T : Matrix ℕ ℕ ℝ := Matrix.of fun i j ↦
    if i = j then 2 else if i + 1 = j ∨ j + 1 = i then 1 else 0
  have hTri : T.IsTridiagonalSeq := fun i j hij ↦ by
    dsimp only [T, Matrix.of_apply]; rw [ite_eq_right (by omega), ite_eq_right (by omega)]
  have hnn : ∀ i j, 0 ≤ T i j := fun i j ↦ by
    dsimp only [T, Matrix.of_apply]; split_ifs <;> norm_num
  have hdet : ∀ n : ℕ, (T.leadingBlock n).det = (n : ℝ) + 1 := fun n ↦ by
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      match n with
      | 0 => simp [det_isEmpty]
      | 1 => simp [T]; norm_num
      | k + 2 =>
        rw [hTri.det_leadingBlock_add_two k, ih (k + 1) (by omega), ih k (by omega),
          show T (k + 1) (k + 1) = 2 by simp [T], show T (k + 1) k = 1 by simp [T],
          show T k (k + 1) = 1 by simp [T]]
        push_cast; ring
  exact ⟨T, ⟨hTri, fun i ↦ by simp [T]⟩, hnn, hdet,
    hTri.isTotallyNonneg_of_leadingBlock_det_pos hnn fun n ↦ by
      rw [hdet n]; exact Nat.cast_add_one_pos n⟩

end Witnesses

end Matrix
