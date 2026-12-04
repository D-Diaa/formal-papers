module

public import PaperLib.InformationTheory.Coding.DyadicCode.DyadicMatrix
public import Mathlib.Data.Matrix.Block

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Dyadic Permutation Matrices, Recursive Block Structure, and Quasi-Dyadic Matrices

This module develops dyadic permutation matrices, binary indexing equivalences, recursive block
decompositions, and block-dyadic (quasi-dyadic) matrices on top of
`PaperLib.InformationTheory.Coding.DyadicCode.DyadicMatrix`:

1. **Dyadic permutation matrices**: $P_x = \mathrm{dyadicMatrix}(\mathbf{1}_{\{x\}})$
   (`InformationTheory.dyadicPerm`), group law $P_x P_y = P_{x + y}$
   (`InformationTheory.dyadicPerm_mul_dyadicPerm`), involution $P_x^2 = I$, support translation
   under multiplication by $P_x$ (`InformationTheory.support_sig_mul_dyadicPerm`), basis expansion
   $D = \sum_x D.\mathrm{sig}(x)\, P_x$ (`InformationTheory.dyadicMatrix_eq_sum_dyadicPerm`), and
   characterization of weight-`1` signatures
   (`InformationTheory.hammingNorm_sig_eq_one_iff_exists_dyadicPerm`).
2. **Binary index equivalence and MSB block recursion**: canonical binary-expansion equivalence
   `InformationTheory.bitVecFinEquiv`, standard `Fin (2 ^ ℓ)` matrix view
   `InformationTheory.DyadicMatrix.toFinMatrix`, most-significant-bit splitting
   `InformationTheory.bitVecSumEquiv`, and recursive block decomposition
   $\begin{pmatrix} A & B \\ B & A \end{pmatrix}$
   (`InformationTheory.dyadicMatrix_succ_reindex_eq_fromBlocks`).
3. **Quasi-dyadic block matrices**: flattening `InformationTheory.quasiDyadicMatrix` of a block
   matrix $M \in \mathcal{D}_\ell^{m \times n}$ to a binary matrix over `ZMod 2`, together with
   transpose (`InformationTheory.quasiDyadicMatrix_transpose`) and matrix-multiplication
   (`InformationTheory.quasiDyadicMatrix_mul`) compatibility.

## Main declarations

* `InformationTheory.dyadicPerm`, `InformationTheory.dyadicPerm_zero`,
  `InformationTheory.dyadicPerm_mul_dyadicPerm`, `InformationTheory.dyadicPerm_mul_self`,
  `InformationTheory.dyadicPerm_injective`, `InformationTheory.sig_mul_dyadicPerm_apply`,
  `InformationTheory.support_sig_mul_dyadicPerm`,
  `InformationTheory.dyadicMatrix_eq_sum_dyadicPerm`,
  `InformationTheory.hammingNorm_sig_eq_one_iff_exists_dyadicPerm`.
* `InformationTheory.sum_val_mul_two_pow_lt`, `InformationTheory.bitVecFinEquiv`,
  `InformationTheory.DyadicMatrix.toFinMatrix`, `InformationTheory.bitVecSumEquiv`,
  `InformationTheory.dyadicMatrix_succ_reindex_eq_fromBlocks`.
* `InformationTheory.quasiDyadicMatrix`, `InformationTheory.quasiDyadicMatrix_apply`,
  `InformationTheory.quasiDyadicMatrix_injective`, `InformationTheory.quasiDyadicMatrix_zero`,
  `InformationTheory.quasiDyadicMatrix_one`, `InformationTheory.quasiDyadicMatrix_add`,
  `InformationTheory.quasiDyadicMatrix_transpose`, `InformationTheory.quasiDyadicMatrix_mul`.

## Formalization notes

None.
-/

@[expose] public section

namespace InformationTheory

open Matrix Finset
open TauCeti (sum_val_eq_hammingNorm)

section BitVecHelpers

private lemma zmod2_cases (a : ZMod 2) : a = 0 ∨ a = 1 := by
  fin_cases a <;> [left; right] <;> rfl

private lemma zmod2_eq_one_iff_ne_zero (a : ZMod 2) : a = 1 ↔ a ≠ 0 := by
  rcases zmod2_cases a with rfl | rfl <;> decide

private lemma vec_add_self {ℓ : ℕ} (x : Fin ℓ → ZMod 2) : x + x = 0 := by
  ext i
  exact CharTwo.add_self_eq_zero (x i)

private lemma vec_add_cancel_left {ℓ : ℕ} (x y : Fin ℓ → ZMod 2) : x + (x + y) = y := by
  ext i
  exact CharTwo.add_cancel_left (x i) (y i)

private lemma vec_add_cancel_right {ℓ : ℕ} (x y : Fin ℓ → ZMod 2) : x + y + y = x := by
  ext i
  exact CharTwo.add_cancel_right (x i) (y i)

private lemma vec_add_eq_iff_add_eq {ℓ : ℕ} (a x y : Fin ℓ → ZMod 2) :
    a + x = y ↔ a = x + y := by
  constructor
  · rintro rfl
    ext i
    rw [Pi.add_apply, Pi.add_apply, add_comm (a i) (x i), ← add_assoc,
      CharTwo.add_self_eq_zero, zero_add]
  · rintro rfl
    ext i
    rw [Pi.add_apply, Pi.add_apply, add_comm (x i + y i) (x i), CharTwo.add_cancel_left]

end BitVecHelpers

/-! ### 1. Dyadic Permutation Matrices -/

section DyadicPerm

variable {ℓ : ℕ}

/-- The dyadic permutation matrix `P_x = dyadicMatrix (Pi.single x 1)` associated with
`x : Fin ℓ → ZMod 2`. -/
def dyadicPerm (x : Fin ℓ → ZMod 2) : DyadicMatrix ℓ :=
  dyadicMatrix (Pi.single x 1 : (Fin ℓ → ZMod 2) → ZMod 2)

/-- Entry `(x, y)` of `dyadicPerm z` is `1` if `x + y = z` and `0` otherwise. -/
theorem dyadicPerm_apply (z x y : Fin ℓ → ZMod 2) :
    dyadicPerm z x y = if x + y = z then 1 else 0 := by
  simp [dyadicPerm, Pi.single_apply]

/-- The signature of `dyadicPerm x` is `Pi.single x 1`. -/
@[simp]
theorem sig_dyadicPerm (x : Fin ℓ → ZMod 2) :
    (dyadicPerm x).sig = (Pi.single x 1 : (Fin ℓ → ZMod 2) → ZMod 2) :=
  sig_dyadicMatrix (Pi.single x 1 : (Fin ℓ → ZMod 2) → ZMod 2)

/-- The Hamming weight of `Pi.single x (1 : ZMod 2)` is `1`. -/
theorem hammingNorm_pi_single (x : Fin ℓ → ZMod 2) :
    hammingNorm (Pi.single x 1 : (Fin ℓ → ZMod 2) → ZMod 2) = 1 := by
  rw [← sum_val_eq_hammingNorm]
  have hval : ∀ i : Fin ℓ → ZMod 2,
      ((Pi.single x 1 : (Fin ℓ → ZMod 2) → ZMod 2) i).val = if i = x then 1 else 0 := by
    intro i
    rw [Pi.single_apply]
    split_ifs <;> rfl
  simp [hval]

/-- The signature of `dyadicPerm x` has Hamming weight `1`. -/
theorem hammingNorm_sig_dyadicPerm (x : Fin ℓ → ZMod 2) :
    hammingNorm (dyadicPerm x).sig = 1 := by
  simp [hammingNorm_pi_single]

/-- A dyadic matrix has signature Hamming weight `1` if and only if it is a dyadic permutation
matrix `dyadicPerm x`. -/
theorem hammingNorm_sig_eq_one_iff_exists_dyadicPerm (D : DyadicMatrix ℓ) :
    hammingNorm D.sig = 1 ↔ ∃ x : Fin ℓ → ZMod 2, D = dyadicPerm x := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · have hcard : (Finset.univ.filter fun x : Fin ℓ → ZMod 2 ↦ D.sig x ≠ 0).card = 1 := by
      simpa [hammingNorm] using h
    obtain ⟨x₀, hx₀⟩ := Finset.card_eq_one.mp hcard
    refine ⟨x₀, DyadicMatrix.sig_injective ?_⟩
    ext y
    rw [sig_dyadicPerm, Pi.single_apply]
    by_cases hy : y = x₀
    · subst hy
      have hm : y ∈ Finset.univ.filter fun z : Fin ℓ → ZMod 2 ↦ D.sig z ≠ 0 :=
        hx₀ ▸ Finset.mem_singleton_self _
      simpa using (zmod2_eq_one_iff_ne_zero _).mpr (Finset.mem_filter.mp hm).2
    · have hm : y ∉ Finset.univ.filter fun z : Fin ℓ → ZMod 2 ↦ D.sig z ≠ 0 := by
        rw [hx₀, Finset.mem_singleton]
        exact hy
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hm
      simpa [hy] using hm
  · rintro ⟨x, rfl⟩
    exact hammingNorm_sig_dyadicPerm x

/-- The dyadic permutation matrix at `0` is the identity matrix `1`. -/
@[simp]
theorem dyadicPerm_zero : dyadicPerm (0 : Fin ℓ → ZMod 2) = 1 := by
  apply DyadicMatrix.sig_injective
  simp

/-- Multiplying two dyadic permutation matrices adds their indexing vectors:
`dyadicPerm x * dyadicPerm y = dyadicPerm (x + y)`. -/
@[simp]
theorem dyadicPerm_mul_dyadicPerm (x y : Fin ℓ → ZMod 2) :
    dyadicPerm x * dyadicPerm y = dyadicPerm (x + y) := by
  ext a b
  simp only [DyadicMatrix.mul_apply, dyadicPerm_apply]
  have haz : ∀ z : Fin ℓ → ZMod 2, (a + z = x) ↔ (z = a + x) := fun z ↦ by
    rw [add_comm a z]
    exact vec_add_eq_iff_add_eq z a x
  simp only [haz, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  have hab : ((a + x) + b = y) ↔ (a + b = x + y) := by
    have h1 : (a + x) + b = (a + b) + x := by
      ext i
      exact add_right_comm (a i) (x i) (b i)
    rw [h1]
    exact vec_add_eq_iff_add_eq (a + b) x y
  simp only [hab]

/-- Every dyadic permutation matrix is an involution: `dyadicPerm x * dyadicPerm x = 1`. -/
theorem dyadicPerm_mul_self (x : Fin ℓ → ZMod 2) :
    dyadicPerm x * dyadicPerm x = 1 := by
  rw [dyadicPerm_mul_dyadicPerm, vec_add_self, dyadicPerm_zero]

/-- The map `dyadicPerm : (Fin ℓ → ZMod 2) → DyadicMatrix ℓ` is injective. -/
theorem dyadicPerm_injective : Function.Injective (dyadicPerm (ℓ := ℓ)) := by
  intro x y h
  have hsig : (dyadicPerm x).sig = (dyadicPerm y).sig := congrArg DyadicMatrix.sig h
  simp only [sig_dyadicPerm] at hsig
  exact (Pi.single_left_inj (by decide : (1 : ZMod 2) ≠ 0)).mp hsig

/-- Multiplying `D` on the right by `dyadicPerm x` shifts its signature by `x`. -/
@[simp]
theorem sig_mul_dyadicPerm_apply (D : DyadicMatrix ℓ) (x y : Fin ℓ → ZMod 2) :
    (D * dyadicPerm x).sig y = D.sig (x + y) := by
  rw [DyadicMatrix.sig_apply, DyadicMatrix.mul_apply]
  have hzy : ∀ z : Fin ℓ → ZMod 2, (z + y = x) ↔ (z = x + y) := fun z ↦ by
    rw [vec_add_eq_iff_add_eq z y x, add_comm y x]
  have hterm : ∀ z : Fin ℓ → ZMod 2,
      D 0 z * dyadicPerm x z y = if z = x + y then D.sig z else 0 := by
    intro z
    rw [dyadicPerm_apply]
    simp only [hzy]
    rw [DyadicMatrix.apply_eq_sig, zero_add]
    split_ifs <;> simp
  simp_rw [hterm]
  simp

/-- Multiplying a dyadic matrix by `dyadicPerm x` translates the support of its signature by `x`. -/
theorem support_sig_mul_dyadicPerm (D : DyadicMatrix ℓ) (x : Fin ℓ → ZMod 2) :
    Function.support (D * dyadicPerm x).sig = (fun z ↦ x + z) '' Function.support D.sig := by
  ext y
  simp only [Function.mem_support, sig_mul_dyadicPerm_apply, Set.mem_image]
  refine ⟨fun h ↦ ⟨x + y, h, vec_add_cancel_left x y⟩, ?_⟩
  rintro ⟨z, hz, rfl⟩
  simpa [vec_add_cancel_left] using hz

private lemma sum_dyadic_apply {ι : Type*} (s : Finset ι)
    (f : ι → DyadicMatrix ℓ) (x y : Fin ℓ → ZMod 2) :
    (∑ i ∈ s, f i) x y = ∑ i ∈ s, f i x y := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s has ih =>
    simp only [Finset.sum_insert has, DyadicMatrix.add_apply, ih]

/-- Every dyadic matrix expands as the `ZMod 2`-linear combination of dyadic permutation matrices
weighted by its signature. -/
theorem dyadicMatrix_eq_sum_dyadicPerm (D : DyadicMatrix ℓ) :
    D = ∑ x : Fin ℓ → ZMod 2, D.sig x • dyadicPerm x := by
  apply DyadicMatrix.sig_injective
  ext y
  rw [DyadicMatrix.sig_apply, DyadicMatrix.sig_apply, sum_dyadic_apply]
  simp [Pi.single_apply]

end DyadicPerm

/-! ### 2. Binary Index Equivalence and MSB Block Structure -/

section BlockStructure

/-- Little-endian binary expansion of a vector in `Fin ℓ → ZMod 2` is strictly bounded by `2 ^ ℓ`.
-/
theorem sum_val_mul_two_pow_lt (ℓ : ℕ) (x : Fin ℓ → ZMod 2) :
    ∑ i : Fin ℓ, (x i).val * 2 ^ i.val < 2 ^ ℓ := by
  induction ℓ with
  | zero =>
    simp
  | succ ℓ ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    have h1 : ∑ i : Fin ℓ, (x i.castSucc).val * 2 ^ i.val < 2 ^ ℓ := ih (x ∘ Fin.castSucc)
    have h2 : (x (Fin.last ℓ)).val ≤ 1 := by
      have hlt : (x (Fin.last ℓ)).val < 2 := ZMod.val_lt _
      omega
    have h3 : (x (Fin.last ℓ)).val * 2 ^ ℓ ≤ 1 * 2 ^ ℓ :=
      Nat.mul_le_mul_right _ h2
    rw [pow_succ']
    omega

private lemma div_two_pow_mod_two_sum (ℓ : ℕ) (x : Fin ℓ → ZMod 2) (j : Fin ℓ) :
    (((∑ i : Fin ℓ, (x i).val * 2 ^ i.val) / 2 ^ j.val % 2 : ℕ) : ZMod 2) = x j := by
  induction ℓ with
  | zero =>
    exact j.elim0
  | succ ℓ ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    set S : ℕ := ∑ i : Fin ℓ, (x i.castSucc).val * 2 ^ i.val
    have hS : S < 2 ^ ℓ := sum_val_mul_two_pow_lt ℓ (x ∘ Fin.castSucc)
    set b : ℕ := (x (Fin.last ℓ)).val
    have hb : b < 2 := ZMod.val_lt _
    induction j using Fin.lastCases with
    | last =>
      simp only [Fin.val_last]
      rw [Nat.add_mul_div_right S b (pow_pos (by decide : 0 < 2) ℓ), Nat.div_eq_of_lt hS, zero_add,
        Nat.mod_eq_of_lt hb]
      exact ZMod.natCast_zmod_val _
    | cast j =>
      simp only [Fin.val_castSucc]
      have hj : j.val < ℓ := j.isLt
      have hpow : 2 ^ ℓ = 2 ^ j.val * 2 ^ (ℓ - j.val) := by
        rw [← pow_add, Nat.add_sub_of_le (le_of_lt hj)]
      rw [hpow, mul_left_comm b (2 ^ j.val) (2 ^ (ℓ - j.val)),
        Nat.add_mul_div_left S (b * 2 ^ (ℓ - j.val)) (pow_pos (by decide : 0 < 2) j.val)]
      have hdvd : 2 ∣ b * 2 ^ (ℓ - j.val) := by
        obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.sub_ne_zero_of_lt hj)
        rw [hk, pow_succ]
        exact dvd_mul_of_dvd_right (dvd_mul_left 2 _) b
      rw [Nat.add_mod, Nat.dvd_iff_mod_eq_zero.mp hdvd, add_zero, Nat.mod_mod]
      exact ih (x ∘ Fin.castSucc) j

private lemma sum_div_two_pow_mod_two_mul_two_pow (ℓ n : ℕ) :
    ∑ i : Fin ℓ, ((n / 2 ^ i.val) % 2) * 2 ^ i.val = n % 2 ^ ℓ := by
  induction ℓ with
  | zero =>
    simp [Nat.mod_one]
  | succ ℓ ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [ih, pow_succ, Nat.mod_mul]
    ring

/-- Canonical equivalence between `Fin ℓ → ZMod 2` and `Fin (2 ^ ℓ)` via little-endian binary
expansion `x ↦ ∑ i, (x i).val * 2 ^ i.val`. -/
def bitVecFinEquiv (ℓ : ℕ) : (Fin ℓ → ZMod 2) ≃ Fin (2 ^ ℓ) where
  toFun x := ⟨∑ i : Fin ℓ, (x i).val * 2 ^ i.val, sum_val_mul_two_pow_lt ℓ x⟩
  invFun k i := (((k.val / 2 ^ i.val) % 2 : ℕ) : ZMod 2)
  left_inv x := by
    ext j
    dsimp only
    exact div_two_pow_mod_two_sum ℓ x j
  right_inv k := by
    ext
    dsimp only
    have hval : ∀ i : Fin ℓ, ((((k.val / 2 ^ i.val) % 2 : ℕ) : ZMod 2)).val =
        (k.val / 2 ^ i.val) % 2 := by
      intro i
      rw [ZMod.val_natCast, Nat.mod_eq_of_lt (Nat.mod_lt _ (by decide))]
    simp_rw [hval]
    rw [sum_div_two_pow_mod_two_mul_two_pow, Nat.mod_eq_of_lt k.isLt]

/-- Evaluation of `bitVecFinEquiv ℓ x` as a natural number. -/
@[simp]
theorem bitVecFinEquiv_apply (ℓ : ℕ) (x : Fin ℓ → ZMod 2) :
    (bitVecFinEquiv ℓ x).val = ∑ i : Fin ℓ, (x i).val * 2 ^ i.val :=
  rfl

/-- Evaluation of `(bitVecFinEquiv ℓ).symm k` at coordinate `i`. -/
@[simp]
theorem bitVecFinEquiv_symm_apply (ℓ : ℕ) (k : Fin (2 ^ ℓ)) (i : Fin ℓ) :
    (bitVecFinEquiv ℓ).symm k i = (((k.val / 2 ^ i.val) % 2 : ℕ) : ZMod 2) :=
  rfl

/-- `bitVecFinEquiv ℓ` maps `0` to `0`. -/
@[simp]
theorem bitVecFinEquiv_zero (ℓ : ℕ) : bitVecFinEquiv ℓ 0 = 0 := by
  ext
  simp

/-- `(bitVecFinEquiv ℓ).symm` maps `0` to `0`. -/
@[simp]
theorem bitVecFinEquiv_symm_zero (ℓ : ℕ) : (bitVecFinEquiv ℓ).symm 0 = 0 := by
  ext i
  simp

/-- Reindex a dyadic matrix of order `2 ^ ℓ` to a standard `Fin (2 ^ ℓ) × Fin (2 ^ ℓ)` matrix
along `bitVecFinEquiv ℓ`. -/
def DyadicMatrix.toFinMatrix {ℓ : ℕ} (D : DyadicMatrix ℓ) :
    Matrix (Fin (2 ^ ℓ)) (Fin (2 ^ ℓ)) (ZMod 2) :=
  D.toMatrix.reindex (bitVecFinEquiv ℓ) (bitVecFinEquiv ℓ)

/-- Entry `(i, j)` of `D.toFinMatrix` equals
`D ((bitVecFinEquiv ℓ).symm i) ((bitVecFinEquiv ℓ).symm j)`. -/
@[simp]
theorem DyadicMatrix.toFinMatrix_apply {ℓ : ℕ} (D : DyadicMatrix ℓ) (i j : Fin (2 ^ ℓ)) :
    D.toFinMatrix i j = D ((bitVecFinEquiv ℓ).symm i) ((bitVecFinEquiv ℓ).symm j) :=
  rfl

/-- Equivalence splitting `Fin (ℓ + 1) → ZMod 2` by its most significant bit `x (Fin.last ℓ)`
into `(Fin ℓ → ZMod 2) ⊕ (Fin ℓ → ZMod 2)`. -/
def bitVecSumEquiv (ℓ : ℕ) :
    (Fin (ℓ + 1) → ZMod 2) ≃ (Fin ℓ → ZMod 2) ⊕ (Fin ℓ → ZMod 2) where
  toFun x :=
    if x (Fin.last ℓ) = 0 then Sum.inl (x ∘ Fin.castSucc) else Sum.inr (x ∘ Fin.castSucc)
  invFun
    | Sum.inl x => Fin.snoc x 0
    | Sum.inr x => Fin.snoc x 1
  left_inv x := by
    by_cases h : x (Fin.last ℓ) = 0
    · simp only [h, ↓reduceIte]
      ext i
      induction i using Fin.lastCases with
      | last => simp [h]
      | cast i => simp
    · have h1 : x (Fin.last ℓ) = 1 := by
        generalize x (Fin.last ℓ) = b at h ⊢
        fin_cases b
        · exact absurd rfl h
        · rfl
      simp only [h, ↓reduceIte]
      ext i
      induction i using Fin.lastCases with
      | last => simp [h1]
      | cast i => simp
  right_inv
    | Sum.inl x => by
      simp only [Fin.snoc_last, ↓reduceIte]
      congr 1
      ext i
      simp
    | Sum.inr x => by
      simp only [Fin.snoc_last, one_ne_zero, ↓reduceIte]
      congr 1
      ext i
      simp

/-- `(bitVecSumEquiv ℓ).symm (Sum.inl x)` appends `0` as the most significant bit of `x`. -/
@[simp]
theorem bitVecSumEquiv_symm_inl (ℓ : ℕ) (x : Fin ℓ → ZMod 2) :
    (bitVecSumEquiv ℓ).symm (Sum.inl x) = Fin.snoc x 0 :=
  rfl

/-- `(bitVecSumEquiv ℓ).symm (Sum.inr x)` appends `1` as the most significant bit of `x`. -/
@[simp]
theorem bitVecSumEquiv_symm_inr (ℓ : ℕ) (x : Fin ℓ → ZMod 2) :
    (bitVecSumEquiv ℓ).symm (Sum.inr x) = Fin.snoc x 1 :=
  rfl

private lemma snoc_add_snoc (ℓ : ℕ) (x y : Fin ℓ → ZMod 2) (a b : ZMod 2) :
    (Fin.snoc x a : Fin (ℓ + 1) → ZMod 2) + Fin.snoc y b = Fin.snoc (x + y) (a + b) := by
  ext i
  induction i using Fin.lastCases with
  | last =>
    change (Fin.snoc x a : Fin (ℓ + 1) → ZMod 2) (Fin.last ℓ) +
      (Fin.snoc y b : Fin (ℓ + 1) → ZMod 2) (Fin.last ℓ) =
      (Fin.snoc (x + y) (a + b) : Fin (ℓ + 1) → ZMod 2) (Fin.last ℓ)
    rw [Fin.snoc_last, Fin.snoc_last, Fin.snoc_last]
  | cast i =>
    change (Fin.snoc x a : Fin (ℓ + 1) → ZMod 2) i.castSucc +
      (Fin.snoc y b : Fin (ℓ + 1) → ZMod 2) i.castSucc =
      (Fin.snoc (x + y) (a + b) : Fin (ℓ + 1) → ZMod 2) i.castSucc
    rw [Fin.snoc_castSucc, Fin.snoc_castSucc, Fin.snoc_castSucc, Pi.add_apply]

/-- Recursive block characterization of dyadic matrices: under the MSB splitting
`bitVecSumEquiv ℓ`, a dyadic matrix `D` of order `2 ^ (ℓ + 1)` decomposes into the `2 × 2` block
matrix `fromBlocks A B B A`, where `A` and `B` are the dyadic matrices of order `2 ^ ℓ` whose
signatures are the `0`-MSB and `1`-MSB halves of `D.sig`. -/
theorem dyadicMatrix_succ_reindex_eq_fromBlocks {ℓ : ℕ} (D : DyadicMatrix (ℓ + 1)) :
    D.toMatrix.reindex (bitVecSumEquiv ℓ) (bitVecSumEquiv ℓ) =
      Matrix.fromBlocks
        (dyadicMatrix fun x ↦ D.sig ((bitVecSumEquiv ℓ).symm (Sum.inl x))).toMatrix
        (dyadicMatrix fun x ↦ D.sig ((bitVecSumEquiv ℓ).symm (Sum.inr x))).toMatrix
        (dyadicMatrix fun x ↦ D.sig ((bitVecSumEquiv ℓ).symm (Sum.inr x))).toMatrix
        (dyadicMatrix fun x ↦ D.sig ((bitVecSumEquiv ℓ).symm (Sum.inl x))).toMatrix := by
  ext (x | x) (y | y) <;>
    simp [Matrix.reindex_apply, snoc_add_snoc, (by decide : (1 : ZMod 2) + 1 = 0)]

end BlockStructure

/-! ### 3. Quasi-Dyadic Block Matrices -/

section QuasiDyadic

/-- Flatten a block matrix `M : Matrix m n (DyadicMatrix ℓ)` over `DyadicMatrix ℓ` into a binary
quasi-dyadic matrix indexed by `(m × (Fin ℓ → ZMod 2)) × (n × (Fin ℓ → ZMod 2))`. -/
def quasiDyadicMatrix {m n : Type*} {ℓ : ℕ} (M : Matrix m n (DyadicMatrix ℓ)) :
    Matrix (m × (Fin ℓ → ZMod 2)) (n × (Fin ℓ → ZMod 2)) (ZMod 2) :=
  Matrix.of fun p q ↦ M p.1 q.1 p.2 q.2

/-- Definitional expansion of `quasiDyadicMatrix`. -/
theorem quasiDyadicMatrix_def {m n : Type*} {ℓ : ℕ} (M : Matrix m n (DyadicMatrix ℓ)) :
    quasiDyadicMatrix M = Matrix.of fun p q ↦ M p.1 q.1 p.2 q.2 :=
  rfl

/-- Entry `((i, x), (j, y))` of `quasiDyadicMatrix M` equals `M i j x y`. -/
@[simp, grind =]
theorem quasiDyadicMatrix_apply {m n : Type*} {ℓ : ℕ} (M : Matrix m n (DyadicMatrix ℓ))
    (i : m) (x : Fin ℓ → ZMod 2) (j : n) (y : Fin ℓ → ZMod 2) :
    quasiDyadicMatrix M (i, x) (j, y) = M i j x y :=
  rfl

/-- `quasiDyadicMatrix` is injective on block dyadic matrices. -/
theorem quasiDyadicMatrix_injective {m n : Type*} {ℓ : ℕ} :
    Function.Injective (quasiDyadicMatrix (m := m) (n := n) (ℓ := ℓ)) := by
  intro A B h
  ext i j x y
  exact congrFun (congrFun h (i, x)) (j, y)

/-- `quasiDyadicMatrix` sends `0` to `0`. -/
@[simp]
theorem quasiDyadicMatrix_zero (m n : Type*) (ℓ : ℕ) :
    quasiDyadicMatrix (0 : Matrix m n (DyadicMatrix ℓ)) = 0 :=
  rfl

/-- `quasiDyadicMatrix` sends `1` to `1`. -/
@[simp]
theorem quasiDyadicMatrix_one (m : Type*) [DecidableEq m] (ℓ : ℕ) :
    quasiDyadicMatrix (1 : Matrix m m (DyadicMatrix ℓ)) = 1 := by
  ext ⟨i, x⟩ ⟨j, y⟩
  simp only [quasiDyadicMatrix_apply, Matrix.one_apply]
  split_ifs with h1 h2 h2
  · obtain ⟨_, rfl⟩ := h2
    simp [vec_add_self]
  · have hxy : x ≠ y := fun h ↦ h2 (Prod.ext h1 h)
    rw [DyadicMatrix.one_apply]
    simp [hxy]
  · exact absurd (Prod.ext_iff.mp h2).1 h1
  · rfl

/-- `quasiDyadicMatrix` preserves matrix addition. -/
@[simp]
theorem quasiDyadicMatrix_add {m n : Type*} {ℓ : ℕ}
    (A B : Matrix m n (DyadicMatrix ℓ)) :
    quasiDyadicMatrix (A + B) = quasiDyadicMatrix A + quasiDyadicMatrix B :=
  rfl

/-- Because every dyadic matrix is symmetric, `(quasiDyadicMatrix M)ᵀ = quasiDyadicMatrix Mᵀ`. -/
@[simp]
theorem quasiDyadicMatrix_transpose {m n : Type*} {ℓ : ℕ}
    (M : Matrix m n (DyadicMatrix ℓ)) :
    (quasiDyadicMatrix M)ᵀ = quasiDyadicMatrix Mᵀ := by
  ext ⟨j, y⟩ ⟨i, x⟩
  rw [Matrix.transpose_apply, quasiDyadicMatrix_apply, quasiDyadicMatrix_apply,
    Matrix.transpose_apply]
  exact (M i j).apply_comm x y

/-- `quasiDyadicMatrix` preserves matrix multiplication. -/
@[simp]
theorem quasiDyadicMatrix_mul {m n p : Type*} [Fintype n] {ℓ : ℕ}
    (A : Matrix m n (DyadicMatrix ℓ)) (B : Matrix n p (DyadicMatrix ℓ)) :
    quasiDyadicMatrix A * quasiDyadicMatrix B = quasiDyadicMatrix (A * B) := by
  ext ⟨i, x⟩ ⟨k, z⟩
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  simp only [quasiDyadicMatrix_apply, Matrix.mul_apply]
  change (∑ j : n, ∑ y : Fin ℓ → ZMod 2, A i j x y * B j k y z) =
    (DyadicMatrix.toMatrixRingHom ℓ (∑ j : n, A i j * B j k)) x z
  rw [map_sum, Matrix.sum_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [map_mul]
  rfl

end QuasiDyadic

end InformationTheory
