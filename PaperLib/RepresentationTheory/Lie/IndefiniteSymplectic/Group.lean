module

public import Mathlib.Analysis.Complex.Basic
public import TauCeti.Algebra.Lie.Symplectic.Basic
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Symplectic.Basic
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Symplectic.MaximalCompact
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Symplectic.Sum
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Unitary

/-!
# Signature Matrix and Indefinite Unitary Symplectic Group $Sp(p, q)$

This module defines the signature matrix $\Sigma_{p,q} = \mathrm{diag}(I_p, -I_q, I_p, -I_q)$,
the indefinite unitary symplectic group $\mathrm{Sp}(p, q) \le \mathrm{Sp}(2(p + q), \mathbb{C})$,
and its maximal compact subgroup $K_{p,q} = \mathrm{Sp}(p, q) \cap U(2(p + q))$, proving that
$K_{p,q}$ is compact and canonically isomorphic to $\mathrm{Sp}(p) \times \mathrm{Sp}(q)$.

## Main declarations

- `PaperLib.LieAlgebra.IndefiniteSymplectic.blockSign`: $\pm 1$ signature vector on `Fin p ⊕ Fin q`.
- `PaperLib.LieAlgebra.IndefiniteSymplectic.signatureMatrix`: diagonal involution $\Sigma_{p,q}$
  commuting with `Matrix.J (Fin p ⊕ Fin q) ℂ`.
- `PaperLib.LieAlgebra.IndefiniteSymplectic.indefiniteSymplecticGroup`: $\mathrm{Sp}(p, q)$ as a
  closed subgroup of `TauCeti.GLSymplectic (Fin p ⊕ Fin q) ℂ`.
- `PaperLib.LieAlgebra.IndefiniteSymplectic.compactSpGroup`,
  `PaperLib.LieAlgebra.IndefiniteSymplectic.compactSubgroup`: compact symplectic group
  $\mathrm{Sp}(m)$ and maximal compact subgroup $K_{p,q} \le \mathrm{Sp}(p, q)$, with
  `isCompact_compactSubgroup` and `compactSubgroupEquivProd`.
-/

public section

namespace PaperLib.LieAlgebra.IndefiniteSymplectic

open Matrix LieAlgebra.Symplectic

/-! ### 1. Signature matrix -/

section Signature

/-- The block sign vector on `Fin p ⊕ Fin q`, taking value `1` on `Fin p` and `-1` on `Fin q`. -/
def blockSign (p q : ℕ) : Fin p ⊕ Fin q → ℂ :=
  Sum.elim (fun _ ↦ 1) (fun _ ↦ -1)

/-- Definitional expansion of `blockSign`. -/
theorem blockSign_def (p q : ℕ) :
    blockSign p q = Sum.elim (fun _ ↦ 1) (fun _ ↦ -1) := by
  rfl

@[simp, grind =]
theorem blockSign_inl (p q : ℕ) (i : Fin p) : blockSign p q (.inl i) = 1 := by
  rfl

@[simp, grind =]
theorem blockSign_inr (p q : ℕ) (j : Fin q) : blockSign p q (.inr j) = -1 := by
  rfl

@[simp]
theorem blockSign_mul_self (p q : ℕ) (i : Fin p ⊕ Fin q) :
    blockSign p q i * blockSign p q i = 1 := by
  cases i <;> simp

@[simp]
theorem star_blockSign (p q : ℕ) (i : Fin p ⊕ Fin q) :
    star (blockSign p q i) = blockSign p q i := by
  cases i <;> simp

@[simp]
theorem blockSign_ne_zero (p q : ℕ) (i : Fin p ⊕ Fin q) :
    blockSign p q i ≠ 0 := by
  cases i <;> simp

/-- The indefinite signature matrix `diag(I_p, -I_q, I_p, -I_q)` on
`(Fin p ⊕ Fin q) ⊕ (Fin p ⊕ Fin q)`. -/
def signatureMatrix (p q : ℕ) :
    Matrix ((Fin p ⊕ Fin q) ⊕ (Fin p ⊕ Fin q))
      ((Fin p ⊕ Fin q) ⊕ (Fin p ⊕ Fin q)) ℂ :=
  Matrix.diagonal (Sum.elim (blockSign p q) (blockSign p q))

/-- Definitional expansion of `signatureMatrix`. -/
theorem signatureMatrix_def (p q : ℕ) :
    signatureMatrix p q =
      Matrix.diagonal (Sum.elim (blockSign p q) (blockSign p q)) := by
  rfl

@[simp, grind =]
theorem signatureMatrix_apply (p q : ℕ)
    (a b : (Fin p ⊕ Fin q) ⊕ (Fin p ⊕ Fin q)) :
    signatureMatrix p q a b =
      if a = b then Sum.elim (blockSign p q) (blockSign p q) a else 0 := by
  rw [signatureMatrix_def, Matrix.diagonal_apply]

@[simp]
theorem signatureMatrix_mul_self (p q : ℕ) :
    signatureMatrix p q * signatureMatrix p q = 1 := by
  rw [signatureMatrix_def, Matrix.diagonal_mul_diagonal]
  ext a b
  rcases a with i | i <;> rcases b with j | j <;>
    simp [Matrix.diagonal_apply, Matrix.one_apply]

@[simp]
theorem signatureMatrix_conjTranspose (p q : ℕ) :
    (signatureMatrix p q)ᴴ = signatureMatrix p q := by
  rw [signatureMatrix_def, Matrix.diagonal_conjTranspose]
  ext a b
  by_cases h : a = b
  · subst h
    rcases a with i | i <;> simp
  · simp [h]

@[simp]
theorem signatureMatrix_transpose (p q : ℕ) :
    (signatureMatrix p q)ᵀ = signatureMatrix p q := by
  rw [signatureMatrix_def, Matrix.diagonal_transpose]

@[simp]
theorem signatureMatrix_commute_J (p q : ℕ) :
    Commute (signatureMatrix p q) (Matrix.J (Fin p ⊕ Fin q) ℂ) := by
  rw [commute_iff_eq]
  ext a b
  rcases a with i | i <;> rcases b with j | j <;>
    simp only [Matrix.J, Matrix.mul_apply, Matrix.fromBlocks_apply₁₁,
      Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
      signatureMatrix_apply, Sum.elim_inl, Sum.elim_inr, Matrix.zero_apply, mul_zero, zero_mul,
      ite_mul, mul_ite, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
      Matrix.neg_apply, Matrix.one_apply] <;>
    by_cases h : i = j <;> simp [h]

/-- Commutativity equation `Σ_{p,q} J = J Σ_{p,q}`. -/
theorem signatureMatrix_mul_J (p q : ℕ) :
    signatureMatrix p q * Matrix.J (Fin p ⊕ Fin q) ℂ =
      Matrix.J (Fin p ⊕ Fin q) ℂ * signatureMatrix p q :=
  (signatureMatrix_commute_J p q).eq

private lemma sumSumSumComm_inl_inl {α β γ δ : Type*} (x : α) :
    Equiv.sumSumSumComm α β γ δ (.inl (.inl x)) = .inl (.inl x) :=
  rfl

private lemma sumSumSumComm_inl_inr {α β γ δ : Type*} (x : β) :
    Equiv.sumSumSumComm α β γ δ (.inl (.inr x)) = .inr (.inl x) :=
  rfl

private lemma sumSumSumComm_inr_inl {α β γ δ : Type*} (x : γ) :
    Equiv.sumSumSumComm α β γ δ (.inr (.inl x)) = .inl (.inr x) :=
  rfl

private lemma sumSumSumComm_inr_inr {α β γ δ : Type*} (x : δ) :
    Equiv.sumSumSumComm α β γ δ (.inr (.inr x)) = .inr (.inr x) :=
  rfl

/-- `signatureMatrix p q` is the symplectic direct sum of `1` on `Fin p ⊕ Fin p` and
`-1` on `Fin q ⊕ Fin q`. -/
theorem signatureMatrix_eq_symplecticSum (p q : ℕ) :
    signatureMatrix p q =
      Matrix.symplecticSum (1 : Matrix (Fin p ⊕ Fin p) (Fin p ⊕ Fin p) ℂ)
        (-1 : Matrix (Fin q ⊕ Fin q) (Fin q ⊕ Fin q) ℂ) := by
  rw [Matrix.symplecticSum_def]
  ext a b
  rcases a with (i | i) | (i | i) <;> rcases b with (j | j) | (j | j) <;>
    simp only [signatureMatrix_apply, Matrix.submatrix_apply, sumSumSumComm_inl_inl,
      sumSumSumComm_inl_inr, sumSumSumComm_inr_inl, sumSumSumComm_inr_inr,
      Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁,
      Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, Matrix.neg_apply, Matrix.one_apply,
      Sum.inl.injEq, Sum.inr.injEq, Sum.elim_inl, Sum.elim_inr, blockSign_inl, blockSign_inr,
      reduceCtorEq, ↓reduceIte, eq_comm] <;>
    try (split_ifs <;> ring)
  all_goals simp

/-- When `q = 0`, `signatureMatrix p 0` collapses to the identity matrix `1`. -/
theorem signatureMatrix_zero_right (p : ℕ) : signatureMatrix p 0 = 1 := by
  ext a b
  rcases a with (i | j) | (i | j)
  · rcases b with (k | l) | (k | l)
    · simp [Matrix.one_apply]
    · exact Fin.elim0 l
    · simp
    · exact Fin.elim0 l
  · exact Fin.elim0 j
  · rcases b with (k | l) | (k | l)
    · simp
    · exact Fin.elim0 l
    · simp [Matrix.one_apply]
    · exact Fin.elim0 l
  · exact Fin.elim0 j

/-- When `p = 0`, `signatureMatrix 0 q` collapses to `-1`. -/
theorem signatureMatrix_zero_left (q : ℕ) : signatureMatrix 0 q = -1 := by
  ext a b
  rcases a with (i | j) | (i | j)
  · exact Fin.elim0 i
  · rcases b with (k | l) | (k | l)
    · exact Fin.elim0 k
    · simp only [signatureMatrix_apply, Sum.inl.injEq, Sum.inr.injEq, Sum.elim_inl,
        blockSign_inr, Matrix.neg_apply, Matrix.one_apply]
      split_ifs <;> ring
    · exact Fin.elim0 k
    · simp
  · exact Fin.elim0 i
  · rcases b with (k | l) | (k | l)
    · exact Fin.elim0 k
    · simp
    · exact Fin.elim0 k
    · simp only [signatureMatrix_apply, Sum.inr.injEq, Sum.elim_inr, blockSign_inr,
        Matrix.neg_apply, Matrix.one_apply]
      split_ifs <;> ring

end Signature

/-! ### 2. Symplectic direct sum helpers -/

section SymplecticSumHelpers

/-- Reindexing `Matrix.symplecticSum A B` by `(Equiv.sumSumSumComm n m n m).symm` recovers
`fromBlocks A 0 0 B`. -/
theorem submatrix_symplecticSum_symm {n m R : Type*} [Zero R]
    (A : Matrix (n ⊕ n) (n ⊕ n) R) (B : Matrix (m ⊕ m) (m ⊕ m) R) :
    (Matrix.symplecticSum A B).submatrix (Equiv.sumSumSumComm n m n m).symm
      (Equiv.sumSumSumComm n m n m).symm = fromBlocks A 0 0 B := by
  rw [Matrix.symplecticSum_def, Matrix.submatrix_submatrix]
  have hid : (Equiv.sumSumSumComm n m n m ∘ (Equiv.sumSumSumComm n m n m).symm) = id :=
    funext (Equiv.sumSumSumComm n m n m).apply_symm_apply
  rw [hid, Matrix.submatrix_id_id]

/-- Symplectic direct sum commutes with negation. -/
theorem symplecticSum_neg {n m R : Type*} [AddGroup R]
    (A : Matrix (n ⊕ n) (n ⊕ n) R) (B : Matrix (m ⊕ m) (m ⊕ m) R) :
    Matrix.symplecticSum (-A) (-B) = -Matrix.symplecticSum A B := by
  simp only [Matrix.symplecticSum_def]
  ext a b
  rcases a with (i | i) | (i | i) <;> rcases b with (j | j) | (j | j) <;> simp

/-- Symplectic direct sum distributes over matrix subtraction. -/
theorem symplecticSum_sub {n m R : Type*} [AddGroup R]
    (A₁ A₂ : Matrix (n ⊕ n) (n ⊕ n) R) (B₁ B₂ : Matrix (m ⊕ m) (m ⊕ m) R) :
    Matrix.symplecticSum (A₁ - A₂) (B₁ - B₂) =
      Matrix.symplecticSum A₁ B₁ - Matrix.symplecticSum A₂ B₂ := by
  simp only [Matrix.symplecticSum_def]
  ext a b
  rcases a with (i | i) | (i | i) <;> rcases b with (j | j) | (j | j) <;> simp

/-- Symplectic direct sum is injective in both diagonal blocks. -/
theorem symplecticSum_inj {n m R : Type*} [Zero R]
    {A₁ A₂ : Matrix (n ⊕ n) (n ⊕ n) R} {B₁ B₂ : Matrix (m ⊕ m) (m ⊕ m) R}
    (h : Matrix.symplecticSum A₁ B₁ = Matrix.symplecticSum A₂ B₂) :
    A₁ = A₂ ∧ B₁ = B₂ := by
  have h' : fromBlocks A₁ 0 0 B₁ = fromBlocks A₂ 0 0 B₂ := by
    have hs := congrArg (fun M ↦
      M.submatrix (Equiv.sumSumSumComm n m n m).symm (Equiv.sumSumSumComm n m n m).symm) h
    simpa only [submatrix_symplecticSum_symm] using hs
  have h1 := congrArg Matrix.toBlocks₁₁ h'
  have h2 := congrArg Matrix.toBlocks₂₂ h'
  simp only [Matrix.toBlocks_fromBlocks₁₁, Matrix.toBlocks_fromBlocks₂₂] at h1 h2
  exact ⟨h1, h2⟩

/-- Every symplectic direct sum commutes with `signatureMatrix p q`. -/
theorem symplecticSum_commute_signatureMatrix (p q : ℕ)
    (A : Matrix (Fin p ⊕ Fin p) (Fin p ⊕ Fin p) ℂ)
    (B : Matrix (Fin q ⊕ Fin q) (Fin q ⊕ Fin q) ℂ) :
    Commute (Matrix.symplecticSum A B) (signatureMatrix p q) := by
  rw [commute_iff_eq, signatureMatrix_eq_symplecticSum, ← Matrix.symplecticSum_mul,
    ← Matrix.symplecticSum_mul]
  simp

/-- Any matrix commuting with `signatureMatrix p q` splits as a `Matrix.symplecticSum`. -/
theorem exists_symplecticSum_of_commute_signatureMatrix {p q : ℕ}
    {M : Matrix ((Fin p ⊕ Fin q) ⊕ (Fin p ⊕ Fin q))
      ((Fin p ⊕ Fin q) ⊕ (Fin p ⊕ Fin q)) ℂ}
    (hM : Commute M (signatureMatrix p q)) :
    ∃ (A : Matrix (Fin p ⊕ Fin p) (Fin p ⊕ Fin p) ℂ)
      (B : Matrix (Fin q ⊕ Fin q) (Fin q ⊕ Fin q) ℂ),
      M = Matrix.symplecticSum A B := by
  let e := Equiv.sumSumSumComm (Fin p) (Fin q) (Fin p) (Fin q)
  let M' := M.submatrix e.symm e.symm
  refine ⟨M'.toBlocks₁₁, M'.toBlocks₂₂, ?_⟩
  have h12 : M'.toBlocks₁₂ = 0 := by
    ext x y
    have hc := congrFun (congrFun hM.eq (e.symm (.inl x))) (e.symm (.inr y))
    have hs₁ : signatureMatrix p q (e.symm (.inl x)) (e.symm (.inl x)) = 1 := by
      rcases x with i | i <;> simp [e]
    have hs₂ : signatureMatrix p q (e.symm (.inr y)) (e.symm (.inr y)) = -1 := by
      rcases y with j | j <;> simp [e]
    have hmul₁ : (M * signatureMatrix p q) (e.symm (.inl x)) (e.symm (.inr y)) =
        M (e.symm (.inl x)) (e.symm (.inr y)) * (-1) := by
      rw [Matrix.mul_apply, Finset.sum_eq_single (e.symm (.inr y))]
      · rw [hs₂]
      · intro b _ hb; simp [signatureMatrix_apply, hb]
      · intro hmem; exact (hmem (Finset.mem_univ _)).elim
    have hmul₂ : (signatureMatrix p q * M) (e.symm (.inl x)) (e.symm (.inr y)) =
        1 * M (e.symm (.inl x)) (e.symm (.inr y)) := by
      rw [Matrix.mul_apply, Finset.sum_eq_single (e.symm (.inl x))]
      · rw [hs₁]
      · intro b _ hb; simp [signatureMatrix_apply, hb.symm]
      · intro hmem; exact (hmem (Finset.mem_univ _)).elim
    rw [hmul₁, hmul₂] at hc
    have hneg : -M (e.symm (.inl x)) (e.symm (.inr y)) =
        M (e.symm (.inl x)) (e.symm (.inr y)) := by simpa using hc
    have hz : (2 : ℂ) * M (e.symm (.inl x)) (e.symm (.inr y)) = 0 := by linear_combination -hneg
    have hzero : M (e.symm (.inl x)) (e.symm (.inr y)) = 0 :=
      (mul_eq_zero.mp hz).resolve_left (by norm_num)
    simpa [M', Matrix.toBlocks₁₂] using hzero
  have h21 : M'.toBlocks₂₁ = 0 := by
    ext x y
    have hc := congrFun (congrFun hM.eq (e.symm (.inr x))) (e.symm (.inl y))
    have hs₁ : signatureMatrix p q (e.symm (.inr x)) (e.symm (.inr x)) = -1 := by
      rcases x with i | i <;> simp [e]
    have hs₂ : signatureMatrix p q (e.symm (.inl y)) (e.symm (.inl y)) = 1 := by
      rcases y with j | j <;> simp [e]
    have hmul₁ : (M * signatureMatrix p q) (e.symm (.inr x)) (e.symm (.inl y)) =
        M (e.symm (.inr x)) (e.symm (.inl y)) * 1 := by
      rw [Matrix.mul_apply, Finset.sum_eq_single (e.symm (.inl y))]
      · rw [hs₂]
      · intro b _ hb; simp [signatureMatrix_apply, hb]
      · intro hmem; exact (hmem (Finset.mem_univ _)).elim
    have hmul₂ : (signatureMatrix p q * M) (e.symm (.inr x)) (e.symm (.inl y)) =
        (-1) * M (e.symm (.inr x)) (e.symm (.inl y)) := by
      rw [Matrix.mul_apply, Finset.sum_eq_single (e.symm (.inr x))]
      · rw [hs₁]
      · intro b _ hb; simp [signatureMatrix_apply, hb.symm]
      · intro hmem; exact (hmem (Finset.mem_univ _)).elim
    rw [hmul₁, hmul₂] at hc
    have hneg : M (e.symm (.inr x)) (e.symm (.inl y)) =
        -M (e.symm (.inr x)) (e.symm (.inl y)) := by simpa using hc
    have hz : (2 : ℂ) * M (e.symm (.inr x)) (e.symm (.inl y)) = 0 := by linear_combination hneg
    have hzero : M (e.symm (.inr x)) (e.symm (.inl y)) = 0 :=
      (mul_eq_zero.mp hz).resolve_left (by norm_num)
    simpa [M', Matrix.toBlocks₂₁] using hzero
  have hblocks : M' = fromBlocks M'.toBlocks₁₁ 0 0 M'.toBlocks₂₂ := by
    conv_lhs => rw [← M'.fromBlocks_toBlocks, h12, h21]
  have hid : (⇑e.symm ∘ ⇑e) = id := funext e.symm_apply_apply
  rw [Matrix.symplecticSum_def, ← hblocks, Matrix.submatrix_submatrix, hid, Matrix.submatrix_id_id]

/-- Membership of `Matrix.symplecticSum A B` in `symplecticGroup` reduces to blockwise
membership. -/
theorem symplecticSum_mem_symplecticGroup_iff {n m R : Type*} [Fintype n] [Fintype m]
    [DecidableEq n] [DecidableEq m] [CommRing R]
    {A : Matrix (n ⊕ n) (n ⊕ n) R} {B : Matrix (m ⊕ m) (m ⊕ m) R} :
    Matrix.symplecticSum A B ∈ Matrix.symplecticGroup (n ⊕ m) R ↔
      A ∈ Matrix.symplecticGroup n R ∧ B ∈ Matrix.symplecticGroup m R := by
  refine ⟨fun h ↦ ?_, fun ⟨hA, hB⟩ ↦ Matrix.symplecticSum_mem_symplecticGroup hA hB⟩
  rw [SymplecticGroup.mem_iff] at h
  rw [← Matrix.symplecticSum_J, Matrix.symplecticSum_transpose, ← Matrix.symplecticSum_mul,
    ← Matrix.symplecticSum_mul] at h
  rw [SymplecticGroup.mem_iff, SymplecticGroup.mem_iff]
  exact symplecticSum_inj h

/-- Membership of `Matrix.symplecticSum A B` in `unitaryGroup` reduces to blockwise membership. -/
theorem symplecticSum_mem_unitaryGroup_iff {n m R : Type*} [Fintype n] [Fintype m]
    [DecidableEq n] [DecidableEq m] [CommRing R] [StarRing R]
    {A : Matrix (n ⊕ n) (n ⊕ n) R} {B : Matrix (m ⊕ m) (m ⊕ m) R} :
    Matrix.symplecticSum A B ∈ Matrix.unitaryGroup ((n ⊕ m) ⊕ (n ⊕ m)) R ↔
      A ∈ Matrix.unitaryGroup (n ⊕ n) R ∧ B ∈ Matrix.unitaryGroup (m ⊕ m) R := by
  refine ⟨fun h ↦ ?_, fun ⟨hA, hB⟩ ↦ Matrix.symplecticSum_mem_unitaryGroup hA hB⟩
  rw [Matrix.mem_unitaryGroup_iff] at h
  rw [Matrix.star_eq_conjTranspose, Matrix.symplecticSum_conjTranspose,
    ← Matrix.symplecticSum_mul, ← Matrix.symplecticSum_one] at h
  rw [Matrix.mem_unitaryGroup_iff, Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose,
    Matrix.star_eq_conjTranspose]
  exact symplecticSum_inj h

/-- Membership of `Matrix.symplecticSum A B` in `sp` reduces to blockwise membership. -/
theorem symplecticSum_mem_sp_iff {n m R : Type*} [Fintype n] [Fintype m]
    [DecidableEq n] [DecidableEq m] [CommRing R]
    {A : Matrix (n ⊕ n) (n ⊕ n) R} {B : Matrix (m ⊕ m) (m ⊕ m) R} :
    Matrix.symplecticSum A B ∈ sp (n ⊕ m) R ↔ A ∈ sp n R ∧ B ∈ sp m R := by
  rw [mem_sp, mem_sp, mem_sp, ← Matrix.symplecticSum_J, Matrix.symplecticSum_transpose,
    ← Matrix.symplecticSum_mul, ← Matrix.symplecticSum_mul, ← symplecticSum_neg]
  exact ⟨symplecticSum_inj, fun ⟨hA, hB⟩ ↦ by rw [hA, hB]⟩

end SymplecticSumHelpers

/-! ### 3. Indefinite unitary symplectic group and maximal compact subgroup -/

section IndefiniteGroup

private abbrev glMatrix {p q : ℕ} (g : TauCeti.GLSymplectic (Fin p ⊕ Fin q) ℂ) :
    Matrix ((Fin p ⊕ Fin q) ⊕ (Fin p ⊕ Fin q))
      ((Fin p ⊕ Fin q) ⊕ (Fin p ⊕ Fin q)) ℂ :=
  ((g : GL ((Fin p ⊕ Fin q) ⊕ (Fin p ⊕ Fin q)) ℂ) :
    Matrix ((Fin p ⊕ Fin q) ⊕ (Fin p ⊕ Fin q))
      ((Fin p ⊕ Fin q) ⊕ (Fin p ⊕ Fin q)) ℂ)

/-- The indefinite unitary symplectic group $\mathrm{Sp}(p, q)$ as a subgroup of
`TauCeti.GLSymplectic (Fin p ⊕ Fin q) ℂ`, consisting of complex symplectic matrices preserving the
indefinite Hermitian form `signatureMatrix p q`. -/
def indefiniteSymplecticGroup (p q : ℕ) :
    Subgroup (TauCeti.GLSymplectic (Fin p ⊕ Fin q) ℂ) where
  carrier := {g : TauCeti.GLSymplectic (Fin p ⊕ Fin q) ℂ |
    (glMatrix g)ᴴ * signatureMatrix p q * glMatrix g = signatureMatrix p q}
  one_mem' := by simp [glMatrix]
  mul_mem' {g h} hg hh := by
    have hg' : (glMatrix g)ᴴ * signatureMatrix p q * glMatrix g = signatureMatrix p q := hg
    have hh' : (glMatrix h)ᴴ * signatureMatrix p q * glMatrix h = signatureMatrix p q := hh
    change (glMatrix (g * h))ᴴ * signatureMatrix p q * glMatrix (g * h) = signatureMatrix p q
    have hmul : glMatrix (g * h) = glMatrix g * glMatrix h := rfl
    rw [hmul, Matrix.conjTranspose_mul]
    calc
      (glMatrix h)ᴴ * (glMatrix g)ᴴ * signatureMatrix p q * (glMatrix g * glMatrix h)
        = (glMatrix h)ᴴ * ((glMatrix g)ᴴ * signatureMatrix p q * glMatrix g) * glMatrix h := by
          simp only [Matrix.mul_assoc]
      _ = (glMatrix h)ᴴ * signatureMatrix p q * glMatrix h := by rw [hg']
      _ = signatureMatrix p q := hh'
  inv_mem' {g} hg := by
    have hg' : (glMatrix g)ᴴ * signatureMatrix p q * glMatrix g = signatureMatrix p q := hg
    change (glMatrix g⁻¹)ᴴ * signatureMatrix p q * glMatrix g⁻¹ = signatureMatrix p q
    have hmul : glMatrix g * glMatrix g⁻¹ = 1 :=
      congrArg Units.val (mul_inv_cancel (g.1 : GL ((Fin p ⊕ Fin q) ⊕ (Fin p ⊕ Fin q)) ℂ))
    have hhmul : (glMatrix g⁻¹)ᴴ * (glMatrix g)ᴴ = 1 := by
      rw [← Matrix.conjTranspose_mul, hmul, Matrix.conjTranspose_one]
    calc
      (glMatrix g⁻¹)ᴴ * signatureMatrix p q * glMatrix g⁻¹
        = (glMatrix g⁻¹)ᴴ * ((glMatrix g)ᴴ * signatureMatrix p q * glMatrix g) *
            glMatrix g⁻¹ := by rw [hg']
      _ = ((glMatrix g⁻¹)ᴴ * (glMatrix g)ᴴ) * signatureMatrix p q *
            (glMatrix g * glMatrix g⁻¹) := by simp only [Matrix.mul_assoc]
      _ = signatureMatrix p q := by rw [hhmul, hmul, Matrix.one_mul, Matrix.mul_one]

/-- Definitional carrier characterization of `indefiniteSymplecticGroup`. -/
theorem indefiniteSymplecticGroup_def (p q : ℕ) :
    (indefiniteSymplecticGroup p q : Set (TauCeti.GLSymplectic (Fin p ⊕ Fin q) ℂ)) =
      {g : TauCeti.GLSymplectic (Fin p ⊕ Fin q) ℂ |
        ((g : GL ((Fin p ⊕ Fin q) ⊕ (Fin p ⊕ Fin q)) ℂ) :
          Matrix ((Fin p ⊕ Fin q) ⊕ (Fin p ⊕ Fin q)) _ ℂ)ᴴ *
          signatureMatrix p q *
          ((g : GL ((Fin p ⊕ Fin q) ⊕ (Fin p ⊕ Fin q)) ℂ) :
            Matrix ((Fin p ⊕ Fin q) ⊕ (Fin p ⊕ Fin q)) _ ℂ) =
          signatureMatrix p q} := by
  rfl

@[simp, grind =]
theorem mem_indefiniteSymplecticGroup_iff (p q : ℕ)
    (g : TauCeti.GLSymplectic (Fin p ⊕ Fin q) ℂ) :
    g ∈ indefiniteSymplecticGroup p q ↔
      ((g : GL ((Fin p ⊕ Fin q) ⊕ (Fin p ⊕ Fin q)) ℂ) :
        Matrix ((Fin p ⊕ Fin q) ⊕ (Fin p ⊕ Fin q)) _ ℂ)ᴴ *
        signatureMatrix p q *
        ((g : GL ((Fin p ⊕ Fin q) ⊕ (Fin p ⊕ Fin q)) ℂ) :
          Matrix ((Fin p ⊕ Fin q) ⊕ (Fin p ⊕ Fin q)) _ ℂ) =
        signatureMatrix p q := by
  rfl

/-- `indefiniteSymplecticGroup p q` is a closed subgroup of
`TauCeti.GLSymplectic (Fin p ⊕ Fin q) ℂ`. -/
theorem isClosed_indefiniteSymplecticGroup (p q : ℕ) :
    IsClosed ((indefiniteSymplecticGroup p q :
      Subgroup (TauCeti.GLSymplectic (Fin p ⊕ Fin q) ℂ)) :
      Set (TauCeti.GLSymplectic (Fin p ⊕ Fin q) ℂ)) := by
  have hf : Continuous (glMatrix (p := p) (q := q)) :=
    Units.continuous_val.comp continuous_subtype_val
  have hcont : Continuous fun g : TauCeti.GLSymplectic (Fin p ⊕ Fin q) ℂ ↦
      (glMatrix g)ᴴ * signatureMatrix p q * glMatrix g :=
    ((hf.matrix_conjTranspose).matrix_mul continuous_const).matrix_mul hf
  rw [indefiniteSymplecticGroup_def]
  exact isClosed_eq hcont continuous_const

/-- The compact unitary symplectic group $\mathrm{Sp}(m) = \mathrm{Sp}(2m, \mathbb{C}) \cap
U(2m)$ as a subgroup of `TauCeti.GLSymplectic (Fin m) ℂ`. -/
def compactSpGroup (m : ℕ) : Subgroup (TauCeti.GLSymplectic (Fin m) ℂ) :=
  (unitarySubgroup (GL (Fin m ⊕ Fin m) ℂ)).subgroupOf (TauCeti.GLSymplectic (Fin m) ℂ)

/-- Definitional expansion of `compactSpGroup`. -/
theorem compactSpGroup_def (m : ℕ) :
    compactSpGroup m =
      (unitarySubgroup (GL (Fin m ⊕ Fin m) ℂ)).subgroupOf (TauCeti.GLSymplectic (Fin m) ℂ) := by
  rfl

@[simp, grind =]
theorem mem_compactSpGroup_iff (m : ℕ) (g : TauCeti.GLSymplectic (Fin m) ℂ) :
    g ∈ compactSpGroup m ↔
      (g : GL (Fin m ⊕ Fin m) ℂ) ∈ unitarySubgroup (GL (Fin m ⊕ Fin m) ℂ) := by
  rfl

/-- `compactSpGroup m` is compact in the subspace topology. -/
theorem isCompact_compactSpGroup (m : ℕ) :
    IsCompact ((compactSpGroup m : Subgroup (TauCeti.GLSymplectic (Fin m) ℂ)) :
      Set (TauCeti.GLSymplectic (Fin m) ℂ)) :=
  (TauCeti.GLSymplectic.maximal_isCompact_unitarySubgroup (n := Fin m) (𝕜 := ℂ)).1

/-- The maximal compact subgroup $K = \mathrm{Sp}(p, q) \cap U(2(p + q))$ of
`indefiniteSymplecticGroup p q`. -/
def compactSubgroup (p q : ℕ) : Subgroup (indefiniteSymplecticGroup p q) :=
  (unitarySubgroup (GL ((Fin p ⊕ Fin q) ⊕ (Fin p ⊕ Fin q)) ℂ)).comap
    ((TauCeti.GLSymplectic (Fin p ⊕ Fin q) ℂ).subtype.comp
      (indefiniteSymplecticGroup p q).subtype)

/-- Definitional expansion of `compactSubgroup`. -/
theorem compactSubgroup_def (p q : ℕ) :
    compactSubgroup p q =
      (unitarySubgroup (GL ((Fin p ⊕ Fin q) ⊕ (Fin p ⊕ Fin q)) ℂ)).comap
        ((TauCeti.GLSymplectic (Fin p ⊕ Fin q) ℂ).subtype.comp
          (indefiniteSymplecticGroup p q).subtype) := by
  rfl

@[simp, grind =]
theorem mem_compactSubgroup_iff (p q : ℕ) (g : indefiniteSymplecticGroup p q) :
    g ∈ compactSubgroup p q ↔
      ((g : TauCeti.GLSymplectic (Fin p ⊕ Fin q) ℂ) :
        GL ((Fin p ⊕ Fin q) ⊕ (Fin p ⊕ Fin q)) ℂ) ∈
        unitarySubgroup (GL ((Fin p ⊕ Fin q) ⊕ (Fin p ⊕ Fin q)) ℂ) := by
  rfl

/-- The compact subgroup `compactSubgroup p q` is compact in `indefiniteSymplecticGroup p q`,
being a closed subgroup of the compact unitary group. -/
theorem isCompact_compactSubgroup (p q : ℕ) :
    IsCompact ((compactSubgroup p q : Subgroup (indefiniteSymplecticGroup p q)) :
      Set (indefiniteSymplecticGroup p q)) := by
  let ι : indefiniteSymplecticGroup p q → TauCeti.GLSymplectic (Fin p ⊕ Fin q) ℂ :=
    Subtype.val
  let j : TauCeti.GLSymplectic (Fin p ⊕ Fin q) ℂ →
      GL ((Fin p ⊕ Fin q) ⊕ (Fin p ⊕ Fin q)) ℂ := Subtype.val
  have himg_sp :
      IsCompact ((ι '' (compactSubgroup p q : Set (indefiniteSymplecticGroup p q))) :
        Set (TauCeti.GLSymplectic (Fin p ⊕ Fin q) ℂ)) := by
    have himg_gl :
        IsCompact ((j '' (ι '' (compactSubgroup p q :
          Set (indefiniteSymplecticGroup p q)))) :
          Set (GL ((Fin p ⊕ Fin q) ⊕ (Fin p ⊕ Fin q)) ℂ)) := by
      have heq :
          (j '' (ι '' (compactSubgroup p q : Set (indefiniteSymplecticGroup p q)))) =
            (unitarySubgroup (GL ((Fin p ⊕ Fin q) ⊕ (Fin p ⊕ Fin q)) ℂ) : Set _) ∩
              (j '' (indefiniteSymplecticGroup p q :
                Set (TauCeti.GLSymplectic (Fin p ⊕ Fin q) ℂ))) := by
        ext x
        constructor
        · rintro ⟨_, ⟨g, hg, rfl⟩, rfl⟩
          exact ⟨hg, ⟨g, g.2, rfl⟩⟩
        · rintro ⟨hxU, ⟨g, hgI, rfl⟩⟩
          exact ⟨g, ⟨⟨g, hgI⟩, hxU, rfl⟩, rfl⟩
      rw [heq]
      have hjclosed : IsClosed
          (j '' (indefiniteSymplecticGroup p q :
            Set (TauCeti.GLSymplectic (Fin p ⊕ Fin q) ℂ))) := by
        have hEmb : Topology.IsClosedEmbedding j :=
          (TauCeti.isClosed_GLSymplectic (Fin p ⊕ Fin q) ℂ).isClosedEmbedding_subtypeVal
        exact hEmb.isClosedMap _ (isClosed_indefiniteSymplecticGroup p q)
      exact Matrix.GeneralLinearGroup.isCompact_unitarySubgroup.inter_right hjclosed
    exact Subtype.isCompact_iff.mpr himg_gl
  exact Subtype.isCompact_iff.mpr himg_sp

private theorem commute_signatureMatrix_of_mem_compact {p q : ℕ}
    (g : compactSubgroup p q) :
    Commute (glMatrix (g : indefiniteSymplecticGroup p q).1) (signatureMatrix p q) := by
  let M := glMatrix (g : indefiniteSymplecticGroup p q).1
  have hgU : M ∈ Matrix.unitaryGroup _ ℂ :=
    TauCeti.mem_unitarySubgroup_GL_iff_mem_unitaryGroup.mp g.2
  have hgI : Mᴴ * signatureMatrix p q * M = signatureMatrix p q :=
    (mem_indefiniteSymplecticGroup_iff p q _).mp g.1.2
  rw [commute_iff_eq]
  calc
    M * signatureMatrix p q
      = M * (Mᴴ * signatureMatrix p q * M) := by rw [hgI]
    _ = (M * Mᴴ) * signatureMatrix p q * M := by simp only [Matrix.mul_assoc]
    _ = signatureMatrix p q * M := by
        rw [← Matrix.star_eq_conjTranspose, Matrix.mem_unitaryGroup_iff.mp hgU, Matrix.one_mul]

/-- Every element of `compactSubgroup p q` is a symplectic direct sum of elements of
`compactSpGroup p` and `compactSpGroup q`, yielding a canonical group isomorphism
$\mathrm{Sp}(p, q) \cap U(2(p + q)) \simeq \mathrm{Sp}(p) \times \mathrm{Sp}(q)$. -/
noncomputable def compactSubgroupEquivProd (p q : ℕ) :
    compactSubgroup p q ≃* compactSpGroup p × compactSpGroup q where
  toFun g :=
    let M := glMatrix (g : indefiniteSymplecticGroup p q).1
    let e := Equiv.sumSumSumComm (Fin p) (Fin q) (Fin p) (Fin q)
    let A := (M.submatrix e.symm e.symm).toBlocks₁₁
    let B := (M.submatrix e.symm e.symm).toBlocks₂₂
    have hcomm : Commute M (signatureMatrix p q) := commute_signatureMatrix_of_mem_compact g
    have hMsum : M = Matrix.symplecticSum A B := by
      obtain ⟨A₀, B₀, hAB₀⟩ := exists_symplecticSum_of_commute_signatureMatrix hcomm
      have hblocks : M.submatrix e.symm e.symm = fromBlocks A₀ 0 0 B₀ := by
        rw [hAB₀, submatrix_symplecticSum_symm]
      have hA : A = A₀ := by dsimp [A]; rw [hblocks, Matrix.toBlocks_fromBlocks₁₁]
      have hB : B = B₀ := by dsimp [B]; rw [hblocks, Matrix.toBlocks_fromBlocks₂₂]
      rw [hA, hB]; exact hAB₀
    have hgSp : M ∈ Matrix.symplecticGroup (Fin p ⊕ Fin q) ℂ :=
      TauCeti.GLSymplectic.mem_iff_mem_symplecticGroup.mp g.1.1.2
    have hSp : A ∈ Matrix.symplecticGroup (Fin p) ℂ ∧
        B ∈ Matrix.symplecticGroup (Fin q) ℂ := by
      rw [hMsum] at hgSp
      exact symplecticSum_mem_symplecticGroup_iff.mp hgSp
    have hgU : M ∈ Matrix.unitaryGroup ((Fin p ⊕ Fin q) ⊕ (Fin p ⊕ Fin q)) ℂ :=
      TauCeti.mem_unitarySubgroup_GL_iff_mem_unitaryGroup.mp g.2
    have hU : A ∈ Matrix.unitaryGroup (Fin p ⊕ Fin p) ℂ ∧
        B ∈ Matrix.unitaryGroup (Fin q ⊕ Fin q) ℂ := by
      rw [hMsum] at hgU
      exact symplecticSum_mem_unitaryGroup_iff.mp hgU
    let uA : GL (Fin p ⊕ Fin p) ℂ :=
      Unitary.toUnits (⟨A, hU.1⟩ : unitary (Matrix (Fin p ⊕ Fin p) _ ℂ))
    let uB : GL (Fin q ⊕ Fin q) ℂ :=
      Unitary.toUnits (⟨B, hU.2⟩ : unitary (Matrix (Fin q ⊕ Fin q) _ ℂ))
    (⟨⟨uA, TauCeti.GLSymplectic.mem_iff_mem_symplecticGroup.mpr hSp.1⟩,
        TauCeti.mem_unitarySubgroup_GL_iff_mem_unitaryGroup.mpr hU.1⟩,
     ⟨⟨uB, TauCeti.GLSymplectic.mem_iff_mem_symplecticGroup.mpr hSp.2⟩,
        TauCeti.mem_unitarySubgroup_GL_iff_mem_unitaryGroup.mpr hU.2⟩)
  invFun ab :=
    let gSp : TauCeti.GLSymplectic (Fin p ⊕ Fin q) ℂ :=
      TauCeti.GLSymplectic.sum (ab.1.1, ab.2.1)
    let MA : Matrix (Fin p ⊕ Fin p) (Fin p ⊕ Fin p) ℂ :=
      ((ab.1.1 : GL (Fin p ⊕ Fin p) ℂ) : Matrix (Fin p ⊕ Fin p) (Fin p ⊕ Fin p) ℂ)
    let MB : Matrix (Fin q ⊕ Fin q) (Fin q ⊕ Fin q) ℂ :=
      ((ab.2.1 : GL (Fin q ⊕ Fin q) ℂ) : Matrix (Fin q ⊕ Fin q) (Fin q ⊕ Fin q) ℂ)
    have hA_U : MA ∈ Matrix.unitaryGroup (Fin p ⊕ Fin p) ℂ :=
      TauCeti.mem_unitarySubgroup_GL_iff_mem_unitaryGroup.mp ab.1.2
    have hB_U : MB ∈ Matrix.unitaryGroup (Fin q ⊕ Fin q) ℂ :=
      TauCeti.mem_unitarySubgroup_GL_iff_mem_unitaryGroup.mp ab.2.2
    have hcoe : glMatrix gSp = Matrix.symplecticSum MA MB :=
      TauCeti.GLSymplectic.coe_sum ab.1.1 ab.2.1
    have hgU_mat : glMatrix gSp ∈
        Matrix.unitaryGroup ((Fin p ⊕ Fin q) ⊕ (Fin p ⊕ Fin q)) ℂ := by
      rw [hcoe]
      exact Matrix.symplecticSum_mem_unitaryGroup hA_U hB_U
    have hgU : (gSp : GL _ ℂ) ∈
        unitarySubgroup (GL ((Fin p ⊕ Fin q) ⊕ (Fin p ⊕ Fin q)) ℂ) :=
      TauCeti.mem_unitarySubgroup_GL_iff_mem_unitaryGroup.mpr hgU_mat
    have hgI : gSp ∈ indefiniteSymplecticGroup p q := by
      rw [mem_indefiniteSymplecticGroup_iff]
      have hcomm : Commute (glMatrix gSp) (signatureMatrix p q) := by
        rw [hcoe]
        exact symplecticSum_commute_signatureMatrix p q MA MB
      calc
        (glMatrix gSp)ᴴ * signatureMatrix p q * glMatrix gSp
          = (glMatrix gSp)ᴴ * (glMatrix gSp * signatureMatrix p q) := by
            rw [Matrix.mul_assoc, hcomm.eq]
        _ = (star (glMatrix gSp) * glMatrix gSp) * signatureMatrix p q := by
            rw [← Matrix.mul_assoc, Matrix.star_eq_conjTranspose]
        _ = signatureMatrix p q := by
            rw [Matrix.mem_unitaryGroup_iff'.mp hgU_mat, Matrix.one_mul]
    ⟨⟨gSp, hgI⟩, hgU⟩
  map_mul' g₁ g₂ := by
    let e := Equiv.sumSumSumComm (Fin p) (Fin q) (Fin p) (Fin q)
    let M₁ := glMatrix (g₁ : indefiniteSymplecticGroup p q).1
    let M₂ := glMatrix (g₂ : indefiniteSymplecticGroup p q).1
    obtain ⟨A₁, B₁, hM₁⟩ :=
      exists_symplecticSum_of_commute_signatureMatrix (commute_signatureMatrix_of_mem_compact g₁)
    obtain ⟨A₂, B₂, hM₂⟩ :=
      exists_symplecticSum_of_commute_signatureMatrix (commute_signatureMatrix_of_mem_compact g₂)
    have hM₁' : M₁ = Matrix.symplecticSum A₁ B₁ := hM₁
    have hM₂' : M₂ = Matrix.symplecticSum A₂ B₂ := hM₂
    have hM₁₂ : M₁ * M₂ = Matrix.symplecticSum (A₁ * A₂) (B₁ * B₂) := by
      rw [hM₁', hM₂', ← Matrix.symplecticSum_mul]
    have hblocks₁ : M₁.submatrix e.symm e.symm = fromBlocks A₁ 0 0 B₁ := by
      rw [hM₁', submatrix_symplecticSum_symm]
    have hblocks₂ : M₂.submatrix e.symm e.symm = fromBlocks A₂ 0 0 B₂ := by
      rw [hM₂', submatrix_symplecticSum_symm]
    have hblocks₁₂ : (M₁ * M₂).submatrix e.symm e.symm =
        fromBlocks (A₁ * A₂) 0 0 (B₁ * B₂) := by
      rw [hM₁₂, submatrix_symplecticSum_symm]
    have hmul : glMatrix ((g₁ * g₂ : compactSubgroup p q) : indefiniteSymplecticGroup p q).1 =
        M₁ * M₂ := rfl
    ext a b
    · change ((glMatrix ((g₁ * g₂ : compactSubgroup p q) :
          indefiniteSymplecticGroup p q).1).submatrix e.symm e.symm).toBlocks₁₁ a b =
        ((M₁.submatrix e.symm e.symm).toBlocks₁₁ *
          (M₂.submatrix e.symm e.symm).toBlocks₁₁) a b
      rw [hmul, hblocks₁, hblocks₂, hblocks₁₂]; simp
    · change ((glMatrix ((g₁ * g₂ : compactSubgroup p q) :
          indefiniteSymplecticGroup p q).1).submatrix e.symm e.symm).toBlocks₂₂ a b =
        ((M₁.submatrix e.symm e.symm).toBlocks₂₂ *
          (M₂.submatrix e.symm e.symm).toBlocks₂₂) a b
      rw [hmul, hblocks₁, hblocks₂, hblocks₁₂]; simp
  left_inv g := by
    let e := Equiv.sumSumSumComm (Fin p) (Fin q) (Fin p) (Fin q)
    let M := glMatrix (g : indefiniteSymplecticGroup p q).1
    obtain ⟨A, B, hM⟩ :=
      exists_symplecticSum_of_commute_signatureMatrix (commute_signatureMatrix_of_mem_compact g)
    have hM' : M = Matrix.symplecticSum A B := hM
    have hblocks : M.submatrix e.symm e.symm = fromBlocks A 0 0 B := by
      rw [hM', submatrix_symplecticSum_symm]
    apply Subtype.ext; apply Subtype.ext; apply Subtype.ext; apply Units.ext
    dsimp only
    rw [TauCeti.GLSymplectic.coe_sum]
    change Matrix.symplecticSum ((M.submatrix e.symm e.symm).toBlocks₁₁)
      ((M.submatrix e.symm e.symm).toBlocks₂₂) = M
    rw [hblocks, Matrix.toBlocks_fromBlocks₁₁, Matrix.toBlocks_fromBlocks₂₂, ← hM']
  right_inv ab := by
    let e := Equiv.sumSumSumComm (Fin p) (Fin q) (Fin p) (Fin q)
    let MA : Matrix (Fin p ⊕ Fin p) (Fin p ⊕ Fin p) ℂ :=
      ((ab.1.1 : GL (Fin p ⊕ Fin p) ℂ) : Matrix (Fin p ⊕ Fin p) (Fin p ⊕ Fin p) ℂ)
    let MB : Matrix (Fin q ⊕ Fin q) (Fin q ⊕ Fin q) ℂ :=
      ((ab.2.1 : GL (Fin q ⊕ Fin q) ℂ) : Matrix (Fin q ⊕ Fin q) (Fin q ⊕ Fin q) ℂ)
    have hblocks : (Matrix.symplecticSum MA MB).submatrix e.symm e.symm =
        fromBlocks MA 0 0 MB :=
      submatrix_symplecticSum_symm MA MB
    have hcoe : glMatrix (TauCeti.GLSymplectic.sum (ab.1.1, ab.2.1)) =
        Matrix.symplecticSum MA MB :=
      TauCeti.GLSymplectic.coe_sum ab.1.1 ab.2.1
    ext a b
    · change ((glMatrix (TauCeti.GLSymplectic.sum (ab.1.1, ab.2.1))).submatrix
        e.symm e.symm).toBlocks₁₁ a b = MA a b
      rw [hcoe, hblocks]; simp
    · change ((glMatrix (TauCeti.GLSymplectic.sum (ab.1.1, ab.2.1))).submatrix
        e.symm e.symm).toBlocks₂₂ a b = MB a b
      rw [hcoe, hblocks]; simp

end IndefiniteGroup

end PaperLib.LieAlgebra.IndefiniteSymplectic
