/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Order.Partition.TwoRowCategory
public import Mathlib.LinearAlgebra.UnitaryGroup
public import TauCeti.Topology.Algebra.UnitaryGroup

import Mathlib.Topology.ContinuousMap.StoneWeierstrass
import Mathlib.Topology.UrysohnsLemma
import PaperLib.RepresentationTheory.Compact.TannakaReconstruction
import TauCeti.RepresentationTheory.Compact.Averaging

/-!
# Concrete Symmetric Tensor Star-Categories and Woronowicz--Malacarne Tannakian Duality

Concrete matrix-level foundations of Tannaka--Krein--Woronowicz duality for closed subgroups of the
unitary group `Matrix.unitaryGroup (Fin N) ℂ`:

1. **Signed matrix tensor powers and rectangular tensor products**:
   - `Matrix.polarityApply` acts on `ℂ` as the identity on `false` (fundamental factor) and `star`
     on `true` (conjugate factor).
   - `Matrix.signedTensorPower` builds the mixed tensor power `U^{⊗ w}` indexed by `w : List Bool`
     on multi-indices `Fin w.length → Fin N`, preserving `1`, matrix multiplication, conjugate
     transpose, and membership in `Matrix.unitaryGroup`.
   - `Matrix.signedTensorHom` forms the horizontal Kronecker product of rectangular matrices along
     list concatenation `w₁ ++ w₂`, compatible with matrix multiplication, conjugate transpose,
     `signedTensorPower`, and two-row partition matrices
     `PaperLib.Finpartition.TwoRow.partitionMatrix`.
2. **Concrete symmetric tensor `⋆`-categories and the Tannakian Galois connection**:
   - `Matrix.dualityCapMatrix` (`R : 1 → ∑_a e_a ⊗ e_a`) and `Matrix.braidFlipMatrix`
     (`Σ : a ⊗ b ↦ b ⊗ a`), together with `Matrix.IsConcreteSymmetricTensorStarCategory`.
   - `Matrix.tannakaCategory` (`G ↦ C_G`) and `Matrix.tannakaGroup` (`C ↦ G_C`), their
     antitonicity, closedness of `tannakaGroup C` in `U_N`, concrete tensor-category axioms for
     `tannakaCategory G`, and topological join formula
     `tannakaCategory ((G ⊔ H).topologicalClosure) = tannakaCategory G ⊓ tannakaCategory H`.
3. **Compact group reconstruction under standard Lean axioms (`G_{C_G} = G`)**:
   - `Matrix.tannakaGroup_tannakaCategory_eq_of_isClosed`: proved unconditionally from Urysohn's
     lemma, the complex Stone--Weierstrass theorem on `U_N`, and normalized Haar averaging
     `TauCeti.haarAverage` on compact subgroups `G ≤ U_N`.
   - `Matrix.tannakaCategory_tannakaGroup_top`: unconditional category reconstruction for the
     maximal category `⊤`.
4. **Woronowicz--Malacarne category reconstruction theorem (`C_{G_C} = C`)**:
   - `Matrix.woronowicz_malacarne_concrete_tannaka_duality`: for any concrete symmetric tensor
     `⋆`-category `C` over `ℂ^N`, `tannakaCategory (tannakaGroup C) k l = C k l`
     (Woronowicz 1988, *Invent. Math.* 93, Thm. 1.3; Malacarne 2018, *Math. Scand.* 122, Thm. 4.2),
     proved unconditionally under standard Lean axioms via
     `PaperLib.RepresentationTheory.Compact.concreteTannakaReconstruction`, together with
     consequences for concrete tensor-category generation and subgroup intersections.

## Main declarations

* `Matrix.polarityApply`, `Matrix.signedTensorPower`, `Matrix.signedTensorHom`,
  `Matrix.dualityCapMatrix`, `Matrix.braidFlipMatrix`: mixed tensor powers, horizontal tensor
  products of intertwiners, and duality/symmetry generators.
* `Matrix.ConcreteTensorCategory`, `Matrix.IsConcreteSymmetricTensorStarCategory`,
  `Matrix.concreteTensorCategoryClosure`, `Matrix.tannakaCategory`, `Matrix.tannakaGroup`:
  concrete symmetric tensor `⋆`-categories and Tannakian correspondences.
* `Matrix.isConcreteSymmetricTensorStarCategory_tannakaCategory`, `Matrix.isClosed_tannakaGroup`,
  `Matrix.tannakaCategory_topologicalClosure_sup`,
  `Matrix.tannakaGroup_tannakaCategory_eq_of_isClosed`,
  `Matrix.tannakaCategory_tannakaGroup_top`: Tannakian adjunction and compact group reconstruction
  under standard Lean axioms.
* `Matrix.woronowicz_malacarne_concrete_tannaka_duality`,
  `Matrix.tannakaCategory_tannakaGroup_eq`,
  `Matrix.tannakaCategory_inf_eq_closure`: Woronowicz--Malacarne category reconstruction and
  intersection duality.
-/

public section

open Finset

namespace Matrix

section SignedTensorPower

private def emptySignedIdx {α : Type*} : Fin ([] : List Bool).length → α :=
  Fin.elim0

private lemma emptySignedIdx_eq {α : Type*} (u : Fin ([] : List Bool).length → α) :
    u = emptySignedIdx :=
  funext fun r ↦ Fin.elim0 r

/-- Polarity action of `Bool` on `ℂ`: identity at `false` (fundamental factor) and complex
conjugation `star` at `true` (conjugate factor). -/
def polarityApply (b : Bool) (z : ℂ) : ℂ :=
  if b then star z else z

/-- Evaluation of `Matrix.polarityApply` at `false`. -/
@[simp, grind =]
theorem polarityApply_false (z : ℂ) : polarityApply false z = z := by
  rfl

/-- Evaluation of `Matrix.polarityApply` at `true`. -/
@[simp, grind =]
theorem polarityApply_true (z : ℂ) : polarityApply true z = star z := by
  rfl

/-- `Matrix.polarityApply` preserves `1`. -/
@[simp]
theorem polarityApply_one (b : Bool) : polarityApply b 1 = 1 := by
  cases b <;> simp

/-- `Matrix.polarityApply` preserves `0`. -/
@[simp]
theorem polarityApply_zero (b : Bool) : polarityApply b 0 = 0 := by
  cases b <;> simp

/-- `Matrix.polarityApply` is multiplicative on `ℂ`. -/
theorem polarityApply_mul (b : Bool) (z w : ℂ) :
    polarityApply b (z * w) = polarityApply b z * polarityApply b w := by
  cases b
  · rfl
  · simp [star_mul']

/-- `Matrix.polarityApply` is additive on `ℂ`. -/
theorem polarityApply_add (b : Bool) (z w : ℂ) :
    polarityApply b (z + w) = polarityApply b z + polarityApply b w := by
  cases b <;> simp

/-- Conjugating `polarityApply b z` negates the boolean polarity `b`. -/
@[simp]
theorem star_polarityApply (b : Bool) (z : ℂ) :
    star (polarityApply b z) = polarityApply (!b) z := by
  cases b <;> simp

/-- Mixed matrix tensor power `U^{⊗ w}` indexed by `w : List Bool` on multi-indices
`Fin w.length → Fin N`. -/
def signedTensorPower {N : ℕ} (U : Matrix (Fin N) (Fin N) ℂ) (w : List Bool) :
    Matrix (Fin w.length → Fin N) (Fin w.length → Fin N) ℂ :=
  Matrix.of fun i j ↦ ∏ r : Fin w.length, polarityApply (w.get r) (U (i r) (j r))

/-- Entry formula for `Matrix.signedTensorPower`. -/
@[simp, grind =]
theorem signedTensorPower_apply {N : ℕ} (U : Matrix (Fin N) (Fin N) ℂ) (w : List Bool)
    (i j : Fin w.length → Fin N) :
    signedTensorPower U w i j = ∏ r : Fin w.length, polarityApply (w.get r) (U (i r) (j r)) := by
  rfl

/-- At the empty word `[]`, `signedTensorPower U []` is the `1 × 1` identity matrix. -/
@[simp]
theorem signedTensorPower_nil {N : ℕ} (U : Matrix (Fin N) (Fin N) ℂ) :
    signedTensorPower U [] = 1 := by
  ext i j
  rw [emptySignedIdx_eq i, emptySignedIdx_eq j]
  simp

/-- The mixed tensor power of the identity matrix is the identity matrix. -/
@[simp]
theorem signedTensorPower_one {N : ℕ} (w : List Bool) :
    signedTensorPower (1 : Matrix (Fin N) (Fin N) ℂ) w = 1 := by
  ext i j
  simp only [signedTensorPower_apply, Matrix.one_apply]
  by_cases hij : i = j
  · subst hij
    simp
  · simp only [hij, ↓reduceIte]
    have hex : ∃ r : Fin w.length, i r ≠ j r := by
      by_contra hall
      push Not at hall
      exact hij (funext hall)
    obtain ⟨r, hr⟩ := hex
    exact prod_eq_zero (mem_univ r) (by simp [hr])

/-- Multiplicativity `(U * V)^{⊗ w} = U^{⊗ w} * V^{⊗ w}` of `Matrix.signedTensorPower`. -/
theorem signedTensorPower_mul {N : ℕ} (U V : Matrix (Fin N) (Fin N) ℂ) (w : List Bool) :
    signedTensorPower (U * V) w = signedTensorPower U w * signedTensorPower V w := by
  ext i k
  simp only [signedTensorPower_apply, Matrix.mul_apply]
  have hfac : ∀ r : Fin w.length,
      polarityApply (w.get r) (∑ a : Fin N, U (i r) a * V a (k r)) =
        ∑ a : Fin N, polarityApply (w.get r) (U (i r) a) * polarityApply (w.get r) (V a (k r)) := by
    intro r
    cases w.get r
    · simp
    · simp only [polarityApply_true, star_sum, star_mul']
  simp_rw [hfac]
  rw [Finset.prod_univ_sum]
  simp only [Fintype.piFinset_univ]
  refine sum_congr rfl fun m _ ↦ ?_
  rw [prod_mul_distrib]

/-- Conjugate-transpose compatibility `(U^{⊗ w})ᴴ = (Uᴴ)^{⊗ w}`. -/
@[simp]
theorem signedTensorPower_conjTranspose {N : ℕ} (U : Matrix (Fin N) (Fin N) ℂ) (w : List Bool) :
    (signedTensorPower U w)ᴴ = signedTensorPower Uᴴ w := by
  ext i j
  simp only [Matrix.conjTranspose_apply, signedTensorPower_apply, star_prod]
  refine prod_congr rfl fun r _ ↦ ?_
  cases w.get r <;> simp

/-- If `U ∈ Matrix.unitaryGroup (Fin N) ℂ`, then `signedTensorPower U w` is unitary. -/
theorem signedTensorPower_mem_unitaryGroup {N : ℕ} {U : Matrix (Fin N) (Fin N) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (Fin N) ℂ) (w : List Bool) :
    signedTensorPower U w ∈ Matrix.unitaryGroup (Fin w.length → Fin N) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff] at hU ⊢
  rw [Matrix.star_eq_conjTranspose, signedTensorPower_conjTranspose, ← signedTensorPower_mul,
    ← Matrix.star_eq_conjTranspose, hU, signedTensorPower_one]

/-- Left prefix projection of a multi-index on `(w₁ ++ w₂).length`. -/
@[expose]
def splitIndexLeft {α : Type*} {w₁ w₂ : List Bool}
    (i : Fin (w₁ ++ w₂).length → α) : Fin w₁.length → α :=
  fun r ↦ i ⟨r.1, by rw [List.length_append]; omega⟩

/-- Right suffix projection of a multi-index on `(w₁ ++ w₂).length`. -/
@[expose]
def splitIndexRight {α : Type*} {w₁ w₂ : List Bool}
    (i : Fin (w₁ ++ w₂).length → α) : Fin w₂.length → α :=
  fun r ↦ i ⟨w₁.length + r.1, by rw [List.length_append]; omega⟩

/-- Evaluation of `Matrix.splitIndexLeft`. -/
theorem splitIndexLeft_apply {α : Type*} {w₁ w₂ : List Bool}
    (i : Fin (w₁ ++ w₂).length → α) (r : Fin w₁.length) :
    splitIndexLeft i r = i ⟨r.1, by rw [List.length_append]; omega⟩ :=
  rfl

/-- Evaluation of `Matrix.splitIndexRight`. -/
theorem splitIndexRight_apply {α : Type*} {w₁ w₂ : List Bool}
    (i : Fin (w₁ ++ w₂).length → α) (r : Fin w₂.length) :
    splitIndexRight i r = i ⟨w₁.length + r.1, by rw [List.length_append]; omega⟩ :=
  rfl

private def appendIndexEquiv (α : Type*) (w₁ w₂ : List Bool) :
    (Fin (w₁ ++ w₂).length → α) ≃ (Fin w₁.length → α) × (Fin w₂.length → α) where
  toFun i := (splitIndexLeft i, splitIndexRight i)
  invFun p r :=
    if hr : r.1 < w₁.length then p.1 ⟨r.1, hr⟩
    else p.2 ⟨r.1 - w₁.length, by
      have h : r.1 < w₁.length + w₂.length := List.length_append ▸ r.2
      omega⟩
  left_inv i := funext fun r ↦ by
    dsimp only [splitIndexLeft, splitIndexRight]
    by_cases hr : r.1 < w₁.length
    · simp [hr]
    · simp only [hr, ↓reduceDIte]
      congr 1
      apply Fin.ext
      change w₁.length + (r.1 - w₁.length) = r.1
      omega
  right_inv := fun ⟨i₁, i₂⟩ ↦ Prod.ext
    (funext fun r ↦ by simp [splitIndexLeft, r.2])
    (funext fun r ↦ by
      dsimp only [splitIndexRight]
      have hnot : ¬ (w₁.length + r.1 < w₁.length) := by omega
      simp [hnot])

/-- Horizontal Kronecker tensor product `S ⊗ T` of rectangular matrices indexed by concatenated
signed words `k₁ ++ k₂` and `l₁ ++ l₂`. -/
def signedTensorHom {N : ℕ} {k₁ l₁ k₂ l₂ : List Bool}
    (S : Matrix (Fin l₁.length → Fin N) (Fin k₁.length → Fin N) ℂ)
    (T : Matrix (Fin l₂.length → Fin N) (Fin k₂.length → Fin N) ℂ) :
    Matrix (Fin (l₁ ++ l₂).length → Fin N) (Fin (k₁ ++ k₂).length → Fin N) ℂ :=
  Matrix.of fun j i ↦ S (splitIndexLeft j) (splitIndexLeft i) *
    T (splitIndexRight j) (splitIndexRight i)

/-- Entry formula for `Matrix.signedTensorHom`. -/
@[simp, grind =]
theorem signedTensorHom_apply {N : ℕ} {k₁ l₁ k₂ l₂ : List Bool}
    (S : Matrix (Fin l₁.length → Fin N) (Fin k₁.length → Fin N) ℂ)
    (T : Matrix (Fin l₂.length → Fin N) (Fin k₂.length → Fin N) ℂ)
    (j : Fin (l₁ ++ l₂).length → Fin N) (i : Fin (k₁ ++ k₂).length → Fin N) :
    signedTensorHom S T j i = S (splitIndexLeft j) (splitIndexLeft i) *
      T (splitIndexRight j) (splitIndexRight i) := by
  rfl

/-- `signedTensorPower U (w₁ ++ w₂)` decomposes as `signedTensorHom` of the two factors. -/
theorem signedTensorPower_append {N : ℕ} (U : Matrix (Fin N) (Fin N) ℂ) (w₁ w₂ : List Bool) :
    signedTensorPower U (w₁ ++ w₂) =
      signedTensorHom (signedTensorPower U w₁) (signedTensorPower U w₂) := by
  ext i j
  simp only [signedTensorPower_apply, signedTensorHom_apply]
  let e : Fin w₁.length ⊕ Fin w₂.length ≃ Fin (w₁ ++ w₂).length :=
    finSumFinEquiv.trans (finCongr List.length_append.symm)
  rw [← Equiv.prod_comp e, Fintype.prod_sum_type]
  congr 1
  · refine prod_congr rfl fun r _ ↦ ?_
    have hget : (w₁ ++ w₂).get (e (Sum.inl r)) = w₁.get r := by
      simp [e]
    have hi : i (e (Sum.inl r)) = splitIndexLeft i r := rfl
    have hj : j (e (Sum.inl r)) = splitIndexLeft j r := rfl
    rw [hget, hi, hj]
  · refine prod_congr rfl fun r _ ↦ ?_
    have hget : (w₁ ++ w₂).get (e (Sum.inr r)) = w₂.get r := by
      simp [e]
    have hi : i (e (Sum.inr r)) = splitIndexRight i r := rfl
    have hj : j (e (Sum.inr r)) = splitIndexRight j r := rfl
    rw [hget, hi, hj]

/-- Interchange law `(S₁ * S₂) ⊗ (T₁ * T₂) = (S₁ ⊗ T₁) * (S₂ ⊗ T₂)` for `signedTensorHom`. -/
theorem signedTensorHom_mul {N : ℕ} {k₁ m₁ l₁ k₂ m₂ l₂ : List Bool}
    (S₁ : Matrix (Fin l₁.length → Fin N) (Fin m₁.length → Fin N) ℂ)
    (T₁ : Matrix (Fin l₂.length → Fin N) (Fin m₂.length → Fin N) ℂ)
    (S₂ : Matrix (Fin m₁.length → Fin N) (Fin k₁.length → Fin N) ℂ)
    (T₂ : Matrix (Fin m₂.length → Fin N) (Fin k₂.length → Fin N) ℂ) :
    signedTensorHom (S₁ * S₂) (T₁ * T₂) =
      signedTensorHom S₁ T₁ * signedTensorHom S₂ T₂ := by
  ext j i
  simp only [signedTensorHom_apply, Matrix.mul_apply]
  rw [sum_mul_sum, ← Fintype.sum_prod_type']
  rw [← Equiv.sum_comp (appendIndexEquiv (Fin N) m₁ m₂)]
  refine sum_congr rfl fun a _ ↦ ?_
  dsimp only [appendIndexEquiv, Equiv.coe_fn_mk]
  ring

/-- Conjugate-transpose law `(S ⊗ T)ᴴ = Sᴴ ⊗ Tᴴ` for `signedTensorHom`. -/
@[simp]
theorem signedTensorHom_conjTranspose {N : ℕ} {k₁ l₁ k₂ l₂ : List Bool}
    (S : Matrix (Fin l₁.length → Fin N) (Fin k₁.length → Fin N) ℂ)
    (T : Matrix (Fin l₂.length → Fin N) (Fin k₂.length → Fin N) ℂ) :
    (signedTensorHom S T)ᴴ = signedTensorHom Sᴴ Tᴴ := by
  ext i j
  simp [Matrix.conjTranspose_apply, signedTensorHom_apply, star_mul']

/-- Left boundary embedding `(Fin k₁.length ⊕ Fin l₁.length) ↪
(Fin (k₁ ++ k₂).length ⊕ Fin (l₁ ++ l₂).length)` for word-indexed horizontal concatenation. -/
@[expose]
def wordHConcatEmbL {α : Type*} (k₁ l₁ k₂ l₂ : List α) :
    (Fin k₁.length ⊕ Fin l₁.length) ↪
      (Fin (k₁ ++ k₂).length ⊕ Fin (l₁ ++ l₂).length) where
  toFun
    | Sum.inl r => Sum.inl ⟨r.1, by rw [List.length_append]; omega⟩
    | Sum.inr r => Sum.inr ⟨r.1, by rw [List.length_append]; omega⟩
  inj' := by
    rintro (a | a) (b | b) h <;> dsimp only at h
    · have hv := congrArg Fin.val (Sum.inl.inj h)
      exact congrArg Sum.inl (Fin.ext hv)
    · nomatch h
    · nomatch h
    · have hv := congrArg Fin.val (Sum.inr.inj h)
      exact congrArg Sum.inr (Fin.ext hv)

/-- Right boundary embedding `(Fin k₂.length ⊕ Fin l₂.length) ↪
(Fin (k₁ ++ k₂).length ⊕ Fin (l₁ ++ l₂).length)` for word-indexed horizontal concatenation. -/
@[expose]
def wordHConcatEmbR {α : Type*} (k₁ l₁ k₂ l₂ : List α) :
    (Fin k₂.length ⊕ Fin l₂.length) ↪
      (Fin (k₁ ++ k₂).length ⊕ Fin (l₁ ++ l₂).length) where
  toFun
    | Sum.inl r => Sum.inl ⟨k₁.length + r.1, by rw [List.length_append]; omega⟩
    | Sum.inr r => Sum.inr ⟨l₁.length + r.1, by rw [List.length_append]; omega⟩
  inj' := by
    rintro (a | a) (b | b) h <;> dsimp only at h
    · have hv := congrArg Fin.val (Sum.inl.inj h)
      exact congrArg Sum.inl (Fin.ext (by dsimp only at hv; omega))
    · nomatch h
    · nomatch h
    · have hv := congrArg Fin.val (Sum.inr.inj h)
      exact congrArg Sum.inr (Fin.ext (by dsimp only at hv; omega))

/-- Upper-row evaluation of `Matrix.wordHConcatEmbL`. -/
theorem wordHConcatEmbL_inl {α : Type*} (k₁ l₁ k₂ l₂ : List α) (r : Fin k₁.length) :
    wordHConcatEmbL k₁ l₁ k₂ l₂ (Sum.inl r) =
      Sum.inl ⟨r.1, by rw [List.length_append]; omega⟩ :=
  rfl

/-- Lower-row evaluation of `Matrix.wordHConcatEmbL`. -/
theorem wordHConcatEmbL_inr {α : Type*} (k₁ l₁ k₂ l₂ : List α) (r : Fin l₁.length) :
    wordHConcatEmbL k₁ l₁ k₂ l₂ (Sum.inr r) =
      Sum.inr ⟨r.1, by rw [List.length_append]; omega⟩ :=
  rfl

/-- Upper-row evaluation of `Matrix.wordHConcatEmbR`. -/
theorem wordHConcatEmbR_inl {α : Type*} (k₁ l₁ k₂ l₂ : List α) (r : Fin k₂.length) :
    wordHConcatEmbR k₁ l₁ k₂ l₂ (Sum.inl r) =
      Sum.inl ⟨k₁.length + r.1, by rw [List.length_append]; omega⟩ :=
  rfl

/-- Lower-row evaluation of `Matrix.wordHConcatEmbR`. -/
theorem wordHConcatEmbR_inr {α : Type*} (k₁ l₁ k₂ l₂ : List α) (r : Fin l₂.length) :
    wordHConcatEmbR k₁ l₁ k₂ l₂ (Sum.inr r) =
      Sum.inr ⟨l₁.length + r.1, by rw [List.length_append]; omega⟩ :=
  rfl

private lemma wordHConcatEmbL_ne_wordHConcatEmbR {α : Type*} {k₁ l₁ k₂ l₂ : List α}
    (a : Fin k₁.length ⊕ Fin l₁.length) (b : Fin k₂.length ⊕ Fin l₂.length) :
    wordHConcatEmbL k₁ l₁ k₂ l₂ a ≠ wordHConcatEmbR k₁ l₁ k₂ l₂ b := by
  intro hab
  rcases a with a | a <;> rcases b with b | b
  · have hv := congrArg Fin.val (Sum.inl.inj hab)
    dsimp only [wordHConcatEmbL, wordHConcatEmbR, Function.Embedding.coeFn_mk] at hv
    have := a.2
    omega
  · nomatch hab
  · nomatch hab
  · have hv := congrArg Fin.val (Sum.inr.inj hab)
    dsimp only [wordHConcatEmbL, wordHConcatEmbR, Function.Embedding.coeFn_mk] at hv
    have := a.2
    omega

/-- Word-indexed horizontal concatenation `[π σ]` placing `π : TwoRow k₁.length l₁.length` to the
left of `σ : TwoRow k₂.length l₂.length` inside `TwoRow (k₁ ++ k₂).length (l₁ ++ l₂).length`. -/
def wordHConcat {α : Type*} {k₁ l₁ k₂ l₂ : List α}
    (π : PaperLib.Finpartition.TwoRow k₁.length l₁.length)
    (σ : PaperLib.Finpartition.TwoRow k₂.length l₂.length) :
    PaperLib.Finpartition.TwoRow (k₁ ++ k₂).length (l₁ ++ l₂).length where
  parts := π.parts.image (Finset.map (wordHConcatEmbL k₁ l₁ k₂ l₂)) ∪
    σ.parts.image (Finset.map (wordHConcatEmbR k₁ l₁ k₂ l₂))
  supIndep := by
    rw [Finset.supIndep_iff_pairwiseDisjoint]
    intro A hA B hB hAB
    change Disjoint A B
    simp only [Finset.mem_coe, mem_union, mem_image] at hA hB
    rcases hA with ⟨A₀, hA₀, rfl⟩ | ⟨A₀, hA₀, rfl⟩ <;>
      rcases hB with ⟨B₀, hB₀, rfl⟩ | ⟨B₀, hB₀, rfl⟩
    · have hne : A₀ ≠ B₀ := fun h ↦ hAB (congrArg _ h)
      exact (Finset.disjoint_map _).2 (π.disjoint hA₀ hB₀ hne)
    · rw [Finset.disjoint_left]
      intro z hzA hzB
      obtain ⟨a, _, rfl⟩ := mem_map.1 hzA
      obtain ⟨b, _, hab⟩ := mem_map.1 hzB
      exact wordHConcatEmbL_ne_wordHConcatEmbR a b hab.symm
    · rw [Finset.disjoint_left]
      intro z hzA hzB
      obtain ⟨a, _, rfl⟩ := mem_map.1 hzA
      obtain ⟨b, _, hab⟩ := mem_map.1 hzB
      exact wordHConcatEmbL_ne_wordHConcatEmbR b a hab
    · have hne : A₀ ≠ B₀ := fun h ↦ hAB (congrArg _ h)
      exact (Finset.disjoint_map _).2 (σ.disjoint hA₀ hB₀ hne)
  sup_parts := by
    ext z
    simp only [mem_sup, id_eq, mem_union, mem_image, mem_univ, iff_true]
    rcases z with i | j
    · by_cases hi : i.1 < k₁.length
      · let iL : Fin k₁.length := ⟨i.1, hi⟩
        obtain ⟨B, hB, hiB⟩ := π.exists_mem (mem_univ (Sum.inl iL))
        exact ⟨B.map (wordHConcatEmbL k₁ l₁ k₂ l₂), Or.inl ⟨B, hB, rfl⟩,
          mem_map.2 ⟨Sum.inl iL, hiB, rfl⟩⟩
      · have hi₂ : i.1 - k₁.length < k₂.length := by
          have h : i.1 < k₁.length + k₂.length := List.length_append ▸ i.2
          omega
        let iR : Fin k₂.length := ⟨i.1 - k₁.length, hi₂⟩
        obtain ⟨B, hB, hiB⟩ := σ.exists_mem (mem_univ (Sum.inl iR))
        refine ⟨B.map (wordHConcatEmbR k₁ l₁ k₂ l₂), Or.inr ⟨B, hB, rfl⟩,
          mem_map.2 ⟨Sum.inl iR, hiB, congrArg Sum.inl (Fin.ext ?_)⟩⟩
        change k₁.length + (i.1 - k₁.length) = i.1
        omega
    · by_cases hj : j.1 < l₁.length
      · let jL : Fin l₁.length := ⟨j.1, hj⟩
        obtain ⟨B, hB, hjB⟩ := π.exists_mem (mem_univ (Sum.inr jL))
        exact ⟨B.map (wordHConcatEmbL k₁ l₁ k₂ l₂), Or.inl ⟨B, hB, rfl⟩,
          mem_map.2 ⟨Sum.inr jL, hjB, rfl⟩⟩
      · have hj₂ : j.1 - l₁.length < l₂.length := by
          have h : j.1 < l₁.length + l₂.length := List.length_append ▸ j.2
          omega
        let jR : Fin l₂.length := ⟨j.1 - l₁.length, hj₂⟩
        obtain ⟨B, hB, hjB⟩ := σ.exists_mem (mem_univ (Sum.inr jR))
        refine ⟨B.map (wordHConcatEmbR k₁ l₁ k₂ l₂), Or.inr ⟨B, hB, rfl⟩,
          mem_map.2 ⟨Sum.inr jR, hjB, congrArg Sum.inr (Fin.ext ?_)⟩⟩
        change l₁.length + (j.1 - l₁.length) = j.1
        omega
  bot_notMem := by
    simp only [bot_eq_empty, mem_union, mem_image, not_or]
    refine ⟨?_, ?_⟩
    · rintro ⟨B, hB, hempty⟩
      exact π.ne_bot hB (Finset.map_eq_empty.1 hempty)
    · rintro ⟨B, hB, hempty⟩
      exact σ.ne_bot hB (Finset.map_eq_empty.1 hempty)

/-- Characterization of blocks in `(wordHConcat π σ).parts`. -/
theorem mem_parts_wordHConcat_iff {α : Type*} {k₁ l₁ k₂ l₂ : List α}
    (π : PaperLib.Finpartition.TwoRow k₁.length l₁.length)
    (σ : PaperLib.Finpartition.TwoRow k₂.length l₂.length)
    (B : Finset (Fin (k₁ ++ k₂).length ⊕ Fin (l₁ ++ l₂).length)) :
    B ∈ (wordHConcat π σ).parts ↔
      (∃ A ∈ π.parts, A.map (wordHConcatEmbL k₁ l₁ k₂ l₂) = B) ∨
        (∃ A ∈ σ.parts, A.map (wordHConcatEmbR k₁ l₁ k₂ l₂) = B) := by
  simp [wordHConcat]

/-- Block count of `wordHConcat π σ` equals `#π.parts + #σ.parts`. -/
@[simp, grind =]
theorem card_parts_wordHConcat {α : Type*} {k₁ l₁ k₂ l₂ : List α}
    (π : PaperLib.Finpartition.TwoRow k₁.length l₁.length)
    (σ : PaperLib.Finpartition.TwoRow k₂.length l₂.length) :
    #(wordHConcat π σ).parts = #π.parts + #σ.parts := by
  have hdisj :
      Disjoint (π.parts.image (Finset.map (wordHConcatEmbL k₁ l₁ k₂ l₂)))
        (σ.parts.image (Finset.map (wordHConcatEmbR k₁ l₁ k₂ l₂))) := by
    rw [Finset.disjoint_left]
    intro A hA hB
    obtain ⟨A₀, hA₀, rfl⟩ := mem_image.1 hA
    obtain ⟨B₀, _, hEq⟩ := mem_image.1 hB
    obtain ⟨x, hx⟩ := π.nonempty_of_mem_parts hA₀
    have hx' : wordHConcatEmbL k₁ l₁ k₂ l₂ x ∈ B₀.map (wordHConcatEmbR k₁ l₁ k₂ l₂) :=
      hEq ▸ mem_map_of_mem _ hx
    obtain ⟨y, _, hy⟩ := mem_map.1 hx'
    exact wordHConcatEmbL_ne_wordHConcatEmbR x y hy.symm
  change #(π.parts.image (Finset.map (wordHConcatEmbL k₁ l₁ k₂ l₂)) ∪
    σ.parts.image (Finset.map (wordHConcatEmbR k₁ l₁ k₂ l₂))) = #π.parts + #σ.parts
  rw [card_union_of_disjoint hdisj, card_image_of_injective, card_image_of_injective]
  · intro B₁ B₂ h
    ext x
    exact ⟨fun hx ↦ (mem_map' _).1 (h ▸ (mem_map' _).2 hx),
      fun hx ↦ (mem_map' _).1 (h.symm ▸ (mem_map' _).2 hx)⟩
  · intro A₁ A₂ h
    ext x
    exact ⟨fun hx ↦ (mem_map' _).1 (h ▸ (mem_map' _).2 hx),
      fun hx ↦ (mem_map' _).1 (h.symm ▸ (mem_map' _).2 hx)⟩

/-- Word-indexed horizontal concatenation of two-row partitions corresponds under
`partitionMatrix ℂ N` to `Matrix.signedTensorHom`. -/
theorem signedTensorHom_partitionMatrix (N : ℕ) {k₁ l₁ k₂ l₂ : List Bool}
    (π : PaperLib.Finpartition.TwoRow k₁.length l₁.length)
    (σ : PaperLib.Finpartition.TwoRow k₂.length l₂.length) :
    signedTensorHom (PaperLib.Finpartition.TwoRow.partitionMatrix ℂ N π)
        (PaperLib.Finpartition.TwoRow.partitionMatrix ℂ N σ) =
      PaperLib.Finpartition.TwoRow.partitionMatrix ℂ N (wordHConcat π σ) := by
  ext j i
  simp only [signedTensorHom_apply, PaperLib.Finpartition.TwoRow.partitionMatrix_apply,
    PaperLib.Finpartition.TwoRow.kroneckerDelta_def, PaperLib.Finpartition.kroneckerInd_def]
  have hL : ∀ a : Fin k₁.length ⊕ Fin l₁.length,
      Sum.elim i j (wordHConcatEmbL k₁ l₁ k₂ l₂ a) =
        Sum.elim (splitIndexLeft i) (splitIndexLeft j) a := by
    rintro (r | r) <;> rfl
  have hR : ∀ a : Fin k₂.length ⊕ Fin l₂.length,
      Sum.elim i j (wordHConcatEmbR k₁ l₁ k₂ l₂ a) =
        Sum.elim (splitIndexRight i) (splitIndexRight j) a := by
    rintro (r | r) <;> rfl
  have hiff :
      (π ≤ Finpartition.ker (Sum.elim (splitIndexLeft i) (splitIndexLeft j)) ∧
        σ ≤ Finpartition.ker (Sum.elim (splitIndexRight i) (splitIndexRight j))) ↔
        wordHConcat π σ ≤ Finpartition.ker (Sum.elim i j) := by
    simp only [Finpartition.le_ker_iff, mem_parts_wordHConcat_iff]
    refine ⟨?_, fun h ↦ ⟨fun A hA a ha b hb ↦ ?_, fun B hB a ha b hb ↦ ?_⟩⟩
    · rintro ⟨hπ, hσ⟩ _ (⟨A, hA, rfl⟩ | ⟨B, hB, rfl⟩) u hu v hv
      · obtain ⟨a, ha, rfl⟩ := mem_map.1 hu
        obtain ⟨b, hb, rfl⟩ := mem_map.1 hv
        rw [hL a, hL b]
        exact hπ A hA a ha b hb
      · obtain ⟨a, ha, rfl⟩ := mem_map.1 hu
        obtain ⟨b, hb, rfl⟩ := mem_map.1 hv
        rw [hR a, hR b]
        exact hσ B hB a ha b hb
    · rw [← hL a, ← hL b]
      exact h _ (Or.inl ⟨A, hA, rfl⟩) _ (mem_map_of_mem _ ha) _ (mem_map_of_mem _ hb)
    · rw [← hR a, ← hR b]
      exact h _ (Or.inr ⟨B, hB, rfl⟩) _ (mem_map_of_mem _ ha) _ (mem_map_of_mem _ hb)
  by_cases hπ : π ≤ Finpartition.ker (Sum.elim (splitIndexLeft i) (splitIndexLeft j)) <;>
    by_cases hσ : σ ≤ Finpartition.ker (Sum.elim (splitIndexRight i) (splitIndexRight j))
  · simp [hπ, hσ, hiff.mp ⟨hπ, hσ⟩]
  · have hcomb : ¬ wordHConcat π σ ≤ Finpartition.ker (Sum.elim i j) :=
      fun h ↦ hσ (hiff.mpr h).2
    simp only [hπ, hσ, hcomb, ↓reduceIte, mul_zero]
  · have hcomb : ¬ wordHConcat π σ ≤ Finpartition.ker (Sum.elim i j) :=
      fun h ↦ hπ (hiff.mpr h).1
    simp only [hπ, hσ, hcomb, ↓reduceIte, zero_mul]
  · have hcomb : ¬ wordHConcat π σ ≤ Finpartition.ker (Sum.elim i j) :=
      fun h ↦ hπ (hiff.mpr h).1
    simp only [hπ, hσ, hcomb, ↓reduceIte, zero_mul]

/-- Canonical duality cap matrix `R : ℂ → (ℂ^N)^{⊗ [b₁, b₂]}` sending `1 ↦ ∑_a e_a ⊗ e_a`. -/
def dualityCapMatrix (N : ℕ) (b₁ b₂ : Bool) :
    Matrix (Fin [b₁, b₂].length → Fin N) (Fin ([] : List Bool).length → Fin N) ℂ :=
  Matrix.of fun j _ ↦ if j 0 = j 1 then 1 else 0

/-- Entry formula for `Matrix.dualityCapMatrix`. -/
@[simp, grind =]
theorem dualityCapMatrix_apply (N : ℕ) (b₁ b₂ : Bool)
    (j : Fin [b₁, b₂].length → Fin N) (i : Fin ([] : List Bool).length → Fin N) :
    dualityCapMatrix N b₁ b₂ j i = if j 0 = j 1 then 1 else 0 := by
  rfl

/-- Canonical symmetric tensor flip matrix `Σ : (ℂ^N)^{⊗ [b₁, b₂]} → (ℂ^N)^{⊗ [b₂, b₁]}` sending
`e_a ⊗ e_b ↦ e_b ⊗ e_a`. -/
def braidFlipMatrix (N : ℕ) (b₁ b₂ : Bool) :
    Matrix (Fin [b₂, b₁].length → Fin N) (Fin [b₁, b₂].length → Fin N) ℂ :=
  Matrix.of fun j i ↦ if j 0 = i 1 ∧ j 1 = i 0 then 1 else 0

/-- Entry formula for `Matrix.braidFlipMatrix`. -/
@[simp, grind =]
theorem braidFlipMatrix_apply (N : ℕ) (b₁ b₂ : Bool)
    (j : Fin [b₂, b₁].length → Fin N) (i : Fin [b₁, b₂].length → Fin N) :
    braidFlipMatrix N b₁ b₂ j i = if j 0 = i 1 ∧ j 1 = i 0 then 1 else 0 := by
  rfl

end SignedTensorPower

section ConcreteTannakaGalois

/-- A bigraded family of complex matrix subspaces `C k l ⊆ M_{N^|l| × N^|k|}(ℂ)` indexed by
signed words `k, l : List Bool`. -/
abbrev ConcreteTensorCategory (N : ℕ) : Type :=
  ∀ k l : List Bool, Submodule ℂ (Matrix (Fin l.length → Fin N) (Fin k.length → Fin N) ℂ)

/-- Concrete symmetric tensor `⋆`-category axioms over `ℂ^N` (Woronowicz 1988; Malacarne 2018):
closure under horizontal tensor product, composable matrix multiplication, conjugate transpose,
identity matrices, conjugate duality caps `R`, and symmetric tensor flips `Σ`. -/
structure IsConcreteSymmetricTensorStarCategory {N : ℕ}
    (C : ConcreteTensorCategory N) : Prop where
  /-- Closure under horizontal Kronecker tensor product `signedTensorHom`. -/
  tensor_mem : ∀ {k₁ l₁ k₂ l₂ : List Bool}
    {S : Matrix (Fin l₁.length → Fin N) (Fin k₁.length → Fin N) ℂ}
    {T : Matrix (Fin l₂.length → Fin N) (Fin k₂.length → Fin N) ℂ},
    S ∈ C k₁ l₁ → T ∈ C k₂ l₂ → signedTensorHom S T ∈ C (k₁ ++ k₂) (l₁ ++ l₂)
  /-- Closure under composable matrix multiplication. -/
  mul_mem : ∀ {k m l : List Bool}
    {S : Matrix (Fin l.length → Fin N) (Fin m.length → Fin N) ℂ}
    {T : Matrix (Fin m.length → Fin N) (Fin k.length → Fin N) ℂ},
    S ∈ C m l → T ∈ C k m → S * T ∈ C k l
  /-- Closure under matrix conjugate transpose `conjTranspose`. -/
  conjTranspose_mem : ∀ {k l : List Bool}
    {T : Matrix (Fin l.length → Fin N) (Fin k.length → Fin N) ℂ},
    T ∈ C k l → Tᴴ ∈ C l k
  /-- Every diagonal hom-space `C k k` contains the identity matrix `1`. -/
  one_mem : ∀ k : List Bool,
    (1 : Matrix (Fin k.length → Fin N) (Fin k.length → Fin N) ℂ) ∈ C k k
  /-- `C [] [false, true]` contains `dualityCapMatrix N false true`. -/
  dualityCap_false_true_mem : dualityCapMatrix N false true ∈ C [] [false, true]
  /-- `C [] [true, false]` contains `dualityCapMatrix N true false`. -/
  dualityCap_true_false_mem : dualityCapMatrix N true false ∈ C [] [true, false]
  /-- `C [b₁, b₂] [b₂, b₁]` contains the flip operator `braidFlipMatrix N b₁ b₂`. -/
  braidFlip_mem : ∀ b₁ b₂ : Bool, braidFlipMatrix N b₁ b₂ ∈ C [b₁, b₂] [b₂, b₁]

private lemma mem_sInf_concreteTensorCategory_iff {N : ℕ}
    (S : Set (ConcreteTensorCategory N)) (k l : List Bool)
    (T : Matrix (Fin l.length → Fin N) (Fin k.length → Fin N) ℂ) :
    T ∈ sInf S k l ↔ ∀ C ∈ S, T ∈ C k l := by
  simp only [sInf_apply, iInf_apply, Submodule.mem_iInf, Subtype.forall]

/-- Arbitrary intersections of concrete symmetric tensor `⋆`-categories remain concrete symmetric
tensor `⋆`-categories. -/
theorem isConcreteSymmetricTensorStarCategory_sInf {N : ℕ}
    (S : Set (ConcreteTensorCategory N))
    (hS : ∀ C ∈ S, IsConcreteSymmetricTensorStarCategory C) :
    IsConcreteSymmetricTensorStarCategory (sInf S) where
  tensor_mem hA hB := (mem_sInf_concreteTensorCategory_iff _ _ _ _).2 fun C hC ↦
    (hS C hC).tensor_mem ((mem_sInf_concreteTensorCategory_iff _ _ _ _).1 hA C hC)
      ((mem_sInf_concreteTensorCategory_iff _ _ _ _).1 hB C hC)
  mul_mem hA hB := (mem_sInf_concreteTensorCategory_iff _ _ _ _).2 fun C hC ↦
    (hS C hC).mul_mem ((mem_sInf_concreteTensorCategory_iff _ _ _ _).1 hA C hC)
      ((mem_sInf_concreteTensorCategory_iff _ _ _ _).1 hB C hC)
  conjTranspose_mem hT := (mem_sInf_concreteTensorCategory_iff _ _ _ _).2 fun C hC ↦
    (hS C hC).conjTranspose_mem ((mem_sInf_concreteTensorCategory_iff _ _ _ _).1 hT C hC)
  one_mem k := (mem_sInf_concreteTensorCategory_iff _ _ _ _).2 fun C hC ↦ (hS C hC).one_mem k
  dualityCap_false_true_mem := (mem_sInf_concreteTensorCategory_iff _ _ _ _).2 fun C hC ↦
    (hS C hC).dualityCap_false_true_mem
  dualityCap_true_false_mem := (mem_sInf_concreteTensorCategory_iff _ _ _ _).2 fun C hC ↦
    (hS C hC).dualityCap_true_false_mem
  braidFlip_mem b₁ b₂ := (mem_sInf_concreteTensorCategory_iff _ _ _ _).2 fun C hC ↦
    (hS C hC).braidFlip_mem b₁ b₂

/-- Smallest concrete symmetric tensor `⋆`-category over `ℂ^N` containing a given family `E`. -/
def concreteTensorCategoryClosure {N : ℕ} (E : ConcreteTensorCategory N) :
    ConcreteTensorCategory N :=
  sInf {C | E ≤ C ∧ IsConcreteSymmetricTensorStarCategory C}

/-- `concreteTensorCategoryClosure E` is a concrete symmetric tensor `⋆`-category. -/
theorem isConcreteSymmetricTensorStarCategory_closure {N : ℕ} (E : ConcreteTensorCategory N) :
    IsConcreteSymmetricTensorStarCategory (concreteTensorCategoryClosure E) :=
  isConcreteSymmetricTensorStarCategory_sInf _ fun _ hC ↦ hC.2

/-- `E` is contained in `concreteTensorCategoryClosure E`. -/
theorem le_concreteTensorCategoryClosure {N : ℕ} (E : ConcreteTensorCategory N) :
    E ≤ concreteTensorCategoryClosure E :=
  le_sInf fun _ hC ↦ hC.1

/-- Minimality of `concreteTensorCategoryClosure E`. -/
theorem concreteTensorCategoryClosure_le {N : ℕ} {E C : ConcreteTensorCategory N}
    (hEC : E ≤ C) (hC : IsConcreteSymmetricTensorStarCategory C) :
    concreteTensorCategoryClosure E ≤ C :=
  sInf_le ⟨hEC, hC⟩

/-- Concrete Tannakian category `C_G` of a subgroup `G ≤ U_N`, with hom-spaces
`C_G k l = {T | ∀ g ∈ G, T * g^{⊗ k} = g^{⊗ l} * T}`. -/
def tannakaCategory {N : ℕ} (G : Subgroup (Matrix.unitaryGroup (Fin N) ℂ)) :
    ConcreteTensorCategory N :=
  fun k l ↦
    { carrier := {T | ∀ g ∈ G,
        T * signedTensorPower (g : Matrix (Fin N) (Fin N) ℂ) k =
          signedTensorPower (g : Matrix (Fin N) (Fin N) ℂ) l * T}
      zero_mem' := fun _ _ ↦ by simp
      add_mem' := fun hS hT g hg ↦ by rw [Matrix.add_mul, Matrix.mul_add, hS g hg, hT g hg]
      smul_mem' := fun c _ hT g hg ↦ by rw [Matrix.smul_mul, Matrix.mul_smul, hT g hg] }

/-- Membership characterization for `Matrix.tannakaCategory`. -/
@[simp, grind =]
theorem mem_tannakaCategory_iff {N : ℕ} (G : Subgroup (Matrix.unitaryGroup (Fin N) ℂ))
    (k l : List Bool) (T : Matrix (Fin l.length → Fin N) (Fin k.length → Fin N) ℂ) :
    T ∈ tannakaCategory G k l ↔
      ∀ g ∈ G,
        T * signedTensorPower (g : Matrix (Fin N) (Fin N) ℂ) k =
          signedTensorPower (g : Matrix (Fin N) (Fin N) ℂ) l * T := by
  rfl

/-- Concrete Tannakian subgroup `G_C ≤ U_N` cut out by a bigraded family `C`, consisting of all
`g ∈ U_N` satisfying `T * g^{⊗ k} = g^{⊗ l} * T` for all `k, l` and `T ∈ C k l`. -/
def tannakaGroup {N : ℕ} (C : ConcreteTensorCategory N) :
    Subgroup (Matrix.unitaryGroup (Fin N) ℂ) where
  carrier := {g | ∀ (k l : List Bool)
    (T : Matrix (Fin l.length → Fin N) (Fin k.length → Fin N) ℂ),
    T ∈ C k l →
      T * signedTensorPower (g : Matrix (Fin N) (Fin N) ℂ) k =
        signedTensorPower (g : Matrix (Fin N) (Fin N) ℂ) l * T}
  one_mem' _ _ _ _ := by simp
  mul_mem' {g h} hg hh k l T hT := by
    simp only [Submonoid.coe_mul, signedTensorPower_mul]
    rw [← Matrix.mul_assoc, hg k l T hT, Matrix.mul_assoc, hh k l T hT, ← Matrix.mul_assoc]
  inv_mem' {g} hg k l T hT := by
    have hmul_one : (g⁻¹ * g : Matrix.unitaryGroup (Fin N) ℂ) = 1 := inv_mul_cancel g
    have hmul_one' : (g * g⁻¹ : Matrix.unitaryGroup (Fin N) ℂ) = 1 := mul_inv_cancel g
    have hinvL : signedTensorPower ((g⁻¹ : Matrix.unitaryGroup (Fin N) ℂ) :
          Matrix (Fin N) (Fin N) ℂ) l *
        signedTensorPower (g : Matrix (Fin N) (Fin N) ℂ) l = 1 := by
      rw [← signedTensorPower_mul, ← Submonoid.coe_mul, hmul_one, Submonoid.coe_one,
        signedTensorPower_one]
    have hinvR : signedTensorPower (g : Matrix (Fin N) (Fin N) ℂ) k *
        signedTensorPower ((g⁻¹ : Matrix.unitaryGroup (Fin N) ℂ) :
          Matrix (Fin N) (Fin N) ℂ) k = 1 := by
      rw [← signedTensorPower_mul, ← Submonoid.coe_mul, hmul_one', Submonoid.coe_one,
        signedTensorPower_one]
    let gInvL := signedTensorPower ((g⁻¹ : Matrix.unitaryGroup (Fin N) ℂ) :
      Matrix (Fin N) (Fin N) ℂ) l
    let gL := signedTensorPower (g : Matrix (Fin N) (Fin N) ℂ) l
    let gInvK := signedTensorPower ((g⁻¹ : Matrix.unitaryGroup (Fin N) ℂ) :
      Matrix (Fin N) (Fin N) ℂ) k
    let gK := signedTensorPower (g : Matrix (Fin N) (Fin N) ℂ) k
    calc
      T * gInvK = (gInvL * gL) * (T * gInvK) := by rw [hinvL, Matrix.one_mul]
      _ = gInvL * ((gL * T) * gInvK) := by simp only [Matrix.mul_assoc]
      _ = gInvL * ((T * gK) * gInvK) := by rw [hg k l T hT]
      _ = gInvL * (T * (gK * gInvK)) := by simp only [Matrix.mul_assoc]
      _ = gInvL * T := by rw [hinvR, Matrix.mul_one]

/-- Membership characterization for `Matrix.tannakaGroup`. -/
@[simp, grind =]
theorem mem_tannakaGroup_iff {N : ℕ} (C : ConcreteTensorCategory N)
    (g : Matrix.unitaryGroup (Fin N) ℂ) :
    g ∈ tannakaGroup C ↔
      ∀ (k l : List Bool) (T : Matrix (Fin l.length → Fin N) (Fin k.length → Fin N) ℂ),
        T ∈ C k l →
          T * signedTensorPower (g : Matrix (Fin N) (Fin N) ℂ) k =
            signedTensorPower (g : Matrix (Fin N) (Fin N) ℂ) l * T := by
  rfl

private lemma coe_inv_unitaryGroup_eq_conjTranspose {N : ℕ}
    (g : Matrix.unitaryGroup (Fin N) ℂ) :
    ((g⁻¹ : Matrix.unitaryGroup (Fin N) ℂ) : Matrix (Fin N) (Fin N) ℂ) =
      ((g : Matrix.unitaryGroup (Fin N) ℂ) : Matrix (Fin N) (Fin N) ℂ)ᴴ := by
  have h1 : (g : Matrix (Fin N) (Fin N) ℂ)ᴴ * (g : Matrix (Fin N) (Fin N) ℂ) = 1 := by
    rw [← Matrix.star_eq_conjTranspose]
    exact Matrix.mem_unitaryGroup_iff'.mp g.2
  have h2 : (g : Matrix (Fin N) (Fin N) ℂ) *
      ((g⁻¹ : Matrix.unitaryGroup (Fin N) ℂ) : Matrix (Fin N) (Fin N) ℂ) = 1 := by
    rw [← Submonoid.coe_mul, mul_inv_cancel, Submonoid.coe_one]
  calc
    ((g⁻¹ : Matrix.unitaryGroup (Fin N) ℂ) : Matrix (Fin N) (Fin N) ℂ)
        = 1 * ((g⁻¹ : Matrix.unitaryGroup (Fin N) ℂ) : Matrix (Fin N) (Fin N) ℂ) :=
          (Matrix.one_mul _).symm
    _ = ((g : Matrix (Fin N) (Fin N) ℂ)ᴴ * (g : Matrix (Fin N) (Fin N) ℂ)) *
          ((g⁻¹ : Matrix.unitaryGroup (Fin N) ℂ) : Matrix (Fin N) (Fin N) ℂ) := by rw [h1]
    _ = (g : Matrix (Fin N) (Fin N) ℂ)ᴴ *
          ((g : Matrix (Fin N) (Fin N) ℂ) *
            ((g⁻¹ : Matrix.unitaryGroup (Fin N) ℂ) : Matrix (Fin N) (Fin N) ℂ)) :=
          Matrix.mul_assoc _ _ _
    _ = (g : Matrix (Fin N) (Fin N) ℂ)ᴴ := by rw [h2, Matrix.mul_one]

private lemma signedTensorPower_pair_apply {N : ℕ} (U : Matrix (Fin N) (Fin N) ℂ)
    (b₁ b₂ : Bool) (i j : Fin [b₁, b₂].length → Fin N) :
    signedTensorPower U [b₁, b₂] i j =
      polarityApply b₁ (U (i 0) (j 0)) * polarityApply b₂ (U (i 1) (j 1)) := by
  rw [signedTensorPower_apply]
  change (∏ r : Fin 2, polarityApply ([b₁, b₂].get r) (U (i r) (j r))) = _
  rw [Fin.prod_univ_two]
  rfl

/-- For every subgroup `G ≤ U_N`, `tannakaCategory G` satisfies all six axioms of a concrete
symmetric tensor `⋆`-category over `ℂ^N`. -/
theorem isConcreteSymmetricTensorStarCategory_tannakaCategory {N : ℕ}
    (G : Subgroup (Matrix.unitaryGroup (Fin N) ℂ)) :
    IsConcreteSymmetricTensorStarCategory (tannakaCategory G) where
  tensor_mem {k₁ l₁ k₂ l₂ S T} hS hT g hg := by
    rw [signedTensorPower_append, signedTensorPower_append, ← signedTensorHom_mul,
      hS g hg, hT g hg, signedTensorHom_mul]
  mul_mem {k m l S T} hS hT g hg := by
    rw [Matrix.mul_assoc, hT g hg, ← Matrix.mul_assoc, hS g hg, Matrix.mul_assoc]
  conjTranspose_mem {k l T} hT g hg := by
    have hginv : g⁻¹ ∈ G := G.inv_mem hg
    have h := congrArg Matrix.conjTranspose (hT g⁻¹ hginv)
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, signedTensorPower_conjTranspose,
      signedTensorPower_conjTranspose, coe_inv_unitaryGroup_eq_conjTranspose,
      Matrix.conjTranspose_conjTranspose] at h
    exact h.symm
  one_mem _ _ _ := by simp
  dualityCap_false_true_mem g _ := by
    ext j i
    have hunit : (g : Matrix (Fin N) (Fin N) ℂ) * (g : Matrix (Fin N) (Fin N) ℂ)ᴴ = 1 := by
      rw [← Matrix.star_eq_conjTranspose]
      exact Matrix.mem_unitaryGroup_iff.mp g.2
    rw [signedTensorPower_nil, Matrix.mul_one, emptySignedIdx_eq i, Matrix.mul_apply]
    have hprod : ∀ a : Fin [false, true].length → Fin N,
        signedTensorPower (g : Matrix (Fin N) (Fin N) ℂ) [false, true] j a *
          dualityCapMatrix N false true a emptySignedIdx =
          if a 0 = a 1 then (g : Matrix (Fin N) (Fin N) ℂ) (j 0) (a 0) *
            star ((g : Matrix (Fin N) (Fin N) ℂ) (j 1) (a 1)) else 0 := by
      intro a
      rw [signedTensorPower_pair_apply, dualityCapMatrix_apply]
      by_cases ha : a 0 = a 1 <;> simp [ha]
    simp_rw [hprod]
    let e2 : (Fin [false, true].length → Fin N) ≃ Fin N × Fin N :=
      { toFun := fun a ↦ (a 0, a 1)
        invFun := fun p r ↦ if r.1 = 0 then p.1 else p.2
        left_inv := fun a ↦ funext fun r ↦ by fin_cases r <;> rfl
        right_inv := fun _ ↦ rfl }
    rw [← Equiv.sum_comp e2.symm, Fintype.sum_prod_type]
    have hsum : (∑ x : Fin N, ∑ y : Fin N,
          if e2.symm (x, y) 0 = e2.symm (x, y) 1 then
            (g : Matrix (Fin N) (Fin N) ℂ) (j 0) (e2.symm (x, y) 0) *
              star ((g : Matrix (Fin N) (Fin N) ℂ) (j 1) (e2.symm (x, y) 1))
          else 0) =
        ∑ x : Fin N, (g : Matrix (Fin N) (Fin N) ℂ) (j 0) x *
          ((g : Matrix (Fin N) (Fin N) ℂ)ᴴ x (j 1)) := by
      refine sum_congr rfl fun x _ ↦ ?_
      rw [sum_eq_single x]
      · simp [e2]
      · intro y _ hy
        have hxy : x ≠ y := hy.symm
        simp [e2, hxy]
      · intro hx
        exact False.elim (hx (mem_univ x))
    rw [hsum, ← Matrix.mul_apply, hunit, Matrix.one_apply, dualityCapMatrix_apply]
  dualityCap_true_false_mem g _ := by
    ext j i
    have hunit : (g : Matrix (Fin N) (Fin N) ℂ) * (g : Matrix (Fin N) (Fin N) ℂ)ᴴ = 1 := by
      rw [← Matrix.star_eq_conjTranspose]
      exact Matrix.mem_unitaryGroup_iff.mp g.2
    rw [signedTensorPower_nil, Matrix.mul_one, emptySignedIdx_eq i, Matrix.mul_apply]
    have hprod : ∀ a : Fin [true, false].length → Fin N,
        signedTensorPower (g : Matrix (Fin N) (Fin N) ℂ) [true, false] j a *
          dualityCapMatrix N true false a emptySignedIdx =
          if a 0 = a 1 then star ((g : Matrix (Fin N) (Fin N) ℂ) (j 0) (a 0)) *
            (g : Matrix (Fin N) (Fin N) ℂ) (j 1) (a 1) else 0 := by
      intro a
      rw [signedTensorPower_pair_apply, dualityCapMatrix_apply]
      by_cases ha : a 0 = a 1 <;> simp [ha]
    simp_rw [hprod]
    let e2 : (Fin [true, false].length → Fin N) ≃ Fin N × Fin N :=
      { toFun := fun a ↦ (a 0, a 1)
        invFun := fun p r ↦ if r.1 = 0 then p.1 else p.2
        left_inv := fun a ↦ funext fun r ↦ by fin_cases r <;> rfl
        right_inv := fun _ ↦ rfl }
    rw [← Equiv.sum_comp e2.symm, Fintype.sum_prod_type]
    have hsum : (∑ x : Fin N, ∑ y : Fin N,
          if e2.symm (x, y) 0 = e2.symm (x, y) 1 then
            star ((g : Matrix (Fin N) (Fin N) ℂ) (j 0) (e2.symm (x, y) 0)) *
              (g : Matrix (Fin N) (Fin N) ℂ) (j 1) (e2.symm (x, y) 1)
          else 0) =
        star (∑ x : Fin N, (g : Matrix (Fin N) (Fin N) ℂ) (j 0) x *
          ((g : Matrix (Fin N) (Fin N) ℂ)ᴴ x (j 1))) := by
      rw [star_sum]
      refine sum_congr rfl fun x _ ↦ ?_
      rw [sum_eq_single x]
      · simp [e2, mul_comm]
      · intro y _ hy
        have hxy : x ≠ y := hy.symm
        simp [e2, hxy]
      · intro hx
        exact False.elim (hx (mem_univ x))
    rw [hsum, ← Matrix.mul_apply, hunit, Matrix.one_apply, dualityCapMatrix_apply]
    by_cases hj : j 0 = j 1 <;> simp [hj]
  braidFlip_mem b₁ b₂ g _ := by
    ext j i
    simp only [Matrix.mul_apply, braidFlipMatrix_apply]
    let swapL : (Fin [b₂, b₁].length → Fin N) → (Fin [b₁, b₂].length → Fin N) :=
      fun a r ↦ if r.1 = 0 then a 1 else a 0
    let swapR : (Fin [b₁, b₂].length → Fin N) → (Fin [b₂, b₁].length → Fin N) :=
      fun a r ↦ if r.1 = 0 then a 1 else a 0
    have lhs_eq :
        (∑ a : Fin [b₁, b₂].length → Fin N,
            (if j 0 = a 1 ∧ j 1 = a 0 then (1 : ℂ) else 0) *
              signedTensorPower (g : Matrix (Fin N) (Fin N) ℂ) [b₁, b₂] a i) =
          signedTensorPower (g : Matrix (Fin N) (Fin N) ℂ) [b₁, b₂] (swapL j) i := by
      rw [sum_eq_single (swapL j)]
      · simp [swapL]
      · intro a _ ha
        have hnot : ¬ (j 0 = a 1 ∧ j 1 = a 0) := by
          rintro ⟨h0, h1⟩
          apply ha
          funext r
          fin_cases r
          · exact h1.symm
          · exact h0.symm
        simp [hnot]
      · intro hmem
        exact False.elim (hmem (mem_univ _))
    have rhs_eq :
        (∑ a : Fin [b₂, b₁].length → Fin N,
            signedTensorPower (g : Matrix (Fin N) (Fin N) ℂ) [b₂, b₁] j a *
              (if a 0 = i 1 ∧ a 1 = i 0 then (1 : ℂ) else 0)) =
          signedTensorPower (g : Matrix (Fin N) (Fin N) ℂ) [b₂, b₁] j (swapR i) := by
      rw [sum_eq_single (swapR i)]
      · simp [swapR]
      · intro a _ ha
        have hnot : ¬ (a 0 = i 1 ∧ a 1 = i 0) := by
          rintro ⟨h0, h1⟩
          apply ha
          funext r
          fin_cases r
          · exact h0
          · exact h1
        simp [hnot]
      · intro hmem
        exact False.elim (hmem (mem_univ _))
    rw [lhs_eq, rhs_eq, signedTensorPower_pair_apply, signedTensorPower_pair_apply]
    simp [swapL, swapR, mul_comm]

private lemma continuous_polarityApply (b : Bool) : Continuous (polarityApply b) := by
  cases b
  · exact continuous_id
  · exact continuous_star

private lemma continuous_finset_prod_complex {X ι : Type*} [TopologicalSpace X]
    (s : Finset ι) (f : ι → X → ℂ) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x ↦ ∏ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
    simp_rw [Finset.prod_insert ha]
    exact (hf a (mem_insert_self a s)).mul
      (ih fun i hi ↦ hf i (mem_insert_of_mem hi))

private lemma continuous_finset_sum_complex {X ι : Type*} [TopologicalSpace X]
    (s : Finset ι) (f : ι → X → ℂ) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (mem_insert_of_mem hi))

private lemma continuous_signedTensorPower_entry {N : ℕ} (w : List Bool)
    (i j : Fin w.length → Fin N) :
    Continuous (fun g : Matrix.unitaryGroup (Fin N) ℂ ↦
      signedTensorPower (g : Matrix (Fin N) (Fin N) ℂ) w i j) := by
  simp only [signedTensorPower_apply]
  refine continuous_finset_prod_complex univ _ fun r _ ↦ ?_
  refine (continuous_polarityApply (w.get r)).comp ?_
  exact (continuous_apply (j r)).comp ((continuous_apply (i r)).comp continuous_subtype_val)

/-- For every `C : ConcreteTensorCategory N`, `(tannakaGroup C : Set U_N)` is closed in `U_N`. -/
theorem isClosed_tannakaGroup {N : ℕ} (C : ConcreteTensorCategory N) :
    IsClosed (tannakaGroup C : Set (Matrix.unitaryGroup (Fin N) ℂ)) := by
  have hEq : (tannakaGroup C : Set (Matrix.unitaryGroup (Fin N) ℂ)) =
      ⋂ (k : List Bool) (l : List Bool) (T : C k l)
        (j : Fin l.length → Fin N) (i : Fin k.length → Fin N),
        {g : Matrix.unitaryGroup (Fin N) ℂ |
          (T.1 * signedTensorPower (g : Matrix (Fin N) (Fin N) ℂ) k) j i =
            (signedTensorPower (g : Matrix (Fin N) (Fin N) ℂ) l * T.1) j i} := by
    ext g
    simp only [SetLike.mem_coe, mem_tannakaGroup_iff, Set.mem_iInter, Set.mem_ofPred,
      Subtype.forall]
    refine ⟨fun h k l T hT j i ↦ by rw [h k l T hT], fun h k l T hT ↦ ?_⟩
    ext j i
    exact h k l T hT j i
  rw [hEq]
  refine isClosed_iInter fun k ↦ isClosed_iInter fun l ↦ isClosed_iInter fun T ↦
    isClosed_iInter fun j ↦ isClosed_iInter fun i ↦ isClosed_eq ?_ ?_
  · simp only [Matrix.mul_apply]
    exact continuous_finset_sum_complex univ _ fun a _ ↦
      continuous_const.mul (continuous_signedTensorPower_entry k a i)
  · simp only [Matrix.mul_apply]
    exact continuous_finset_sum_complex univ _ fun b _ ↦
      (continuous_signedTensorPower_entry l j b).mul continuous_const

/-- Antitonicity of `Matrix.tannakaCategory`. -/
theorem tannakaCategory_antitone {N : ℕ} :
    Antitone (tannakaCategory (N := N)) :=
  fun _ _ hGH _ _ _ hT g hg ↦ hT g (hGH hg)

/-- Antitonicity of `Matrix.tannakaGroup`. -/
theorem tannakaGroup_antitone {N : ℕ} :
    Antitone (tannakaGroup (N := N)) :=
  fun _ _ hCD _ hg k l T hT ↦ hg k l T (hCD k l hT)

/-- Unit `G ≤ G_{C_G}` of the Tannakian Galois connection. -/
theorem le_tannakaGroup_tannakaCategory {N : ℕ}
    (G : Subgroup (Matrix.unitaryGroup (Fin N) ℂ)) :
    G ≤ tannakaGroup (tannakaCategory G) :=
  fun g hg _ _ _ hT ↦ hT g hg

/-- Unit `C ≤ C_{G_C}` of the Tannakian Galois connection. -/
theorem le_tannakaCategory_tannakaGroup {N : ℕ} (C : ConcreteTensorCategory N) :
    C ≤ tannakaCategory (tannakaGroup C) :=
  fun k l T hT _g hg ↦ hg k l T hT

/-- The Tannakian category of the topological closure of `G ⊔ H` equals `C_G ⊓ C_H`. -/
theorem tannakaCategory_topologicalClosure_sup {N : ℕ}
    (G H : Subgroup (Matrix.unitaryGroup (Fin N) ℂ)) :
    tannakaCategory ((G ⊔ H).topologicalClosure) = tannakaCategory G ⊓ tannakaCategory H := by
  ext k l T
  simp only [Pi.inf_apply, Submodule.mem_inf]
  refine ⟨fun h ↦ ⟨tannakaCategory_antitone
      (le_sup_left.trans (Subgroup.le_topologicalClosure (G ⊔ H))) k l h,
    tannakaCategory_antitone
      (le_sup_right.trans (Subgroup.le_topologicalClosure (G ⊔ H))) k l h⟩, ?_⟩
  rintro ⟨hG, hH⟩
  let C₀ : ConcreteTensorCategory N := fun k' l' ↦
    if h : k' = k ∧ l' = l then h.1 ▸ h.2 ▸ Submodule.span ℂ {T} else ⊥
  have hsub : ((G ⊔ H : Subgroup (Matrix.unitaryGroup (Fin N) ℂ)) :
      Set (Matrix.unitaryGroup (Fin N) ℂ)) ⊆ tannakaGroup C₀ := by
    have hle : G ⊔ H ≤ tannakaGroup C₀ := by
      refine sup_le_iff.mpr ⟨fun g hg k' l' S hS ↦ ?_, fun g hg k' l' S hS ↦ ?_⟩
      · dsimp only [C₀] at hS
        split_ifs at hS with hk
        · rcases hk with ⟨rfl, rfl⟩
          obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hS
          rw [Matrix.smul_mul, Matrix.mul_smul, hG g hg]
        · rw [(Submodule.mem_bot ℂ).mp hS, Matrix.zero_mul, Matrix.mul_zero]
      · dsimp only [C₀] at hS
        split_ifs at hS with hk
        · rcases hk with ⟨rfl, rfl⟩
          obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hS
          rw [Matrix.smul_mul, Matrix.mul_smul, hH g hg]
        · rw [(Submodule.mem_bot ℂ).mp hS, Matrix.zero_mul, Matrix.mul_zero]
    exact hle
  have hcl : (((G ⊔ H).topologicalClosure : Subgroup (Matrix.unitaryGroup (Fin N) ℂ)) :
      Set (Matrix.unitaryGroup (Fin N) ℂ)) ⊆ tannakaGroup C₀ := by
    rw [Subgroup.topologicalClosure_coe]
    exact closure_minimal hsub (isClosed_tannakaGroup C₀)
  intro g hg
  have hmem : T ∈ C₀ k l := by
    simp [C₀, Submodule.mem_span_singleton_self]
  exact hcl hg k l T hmem

/-- **Compact Tannakian group reconstruction (`G_{C_G} = G`)** under standard Lean axioms: every
closed subgroup `G ≤ U_N` equals the Tannakian subgroup cut out by its concrete Tannakian category
`tannakaCategory G`. -/
theorem tannakaGroup_tannakaCategory_eq_of_isClosed {N : ℕ}
    (G : Subgroup (Matrix.unitaryGroup (Fin N) ℂ))
    (hG : IsClosed (G : Set (Matrix.unitaryGroup (Fin N) ℂ))) :
    tannakaGroup (tannakaCategory G) = G := by
  apply le_antisymm _ (le_tannakaGroup_tannakaCategory G)
  intro g₀ hg₀
  by_contra hnot
  have _ : CompactSpace G := isCompact_iff_compactSpace.mp hG.isCompact
  let _ : MeasurableSpace G := borel G
  have _ : BorelSpace G := ⟨rfl⟩
  let coset : Set (Matrix.unitaryGroup (Fin N) ℂ) :=
    (fun h : G ↦ g₀ * h.1) '' Set.univ
  have hcoset_compact : IsCompact coset :=
    isCompact_univ.image (continuous_const.mul continuous_subtype_val)
  have hcoset_closed : IsClosed coset := hcoset_compact.isClosed
  have hdisj : Disjoint (G : Set (Matrix.unitaryGroup (Fin N) ℂ)) coset := by
    rw [Set.disjoint_left]
    rintro x hxG ⟨h, _, rfl⟩
    exact hnot (by simpa using G.mul_mem hxG (G.inv_mem h.2))
  obtain ⟨φ, hφ0, hφ1, _⟩ := exists_continuous_zero_one_of_isClosed hG hcoset_closed hdisj
  let φC : C(Matrix.unitaryGroup (Fin N) ℂ, ℂ) :=
    ⟨fun U ↦ (φ U : ℂ), Complex.continuous_ofReal.comp φ.continuous⟩
  let monomMap : ∀ (w : List Bool), (Fin w.length → Fin N) → (Fin w.length → Fin N) →
      C(Matrix.unitaryGroup (Fin N) ℂ, ℂ) :=
    fun w i j ↦ ⟨fun U ↦ signedTensorPower (U : Matrix (Fin N) (Fin N) ℂ) w i j,
      continuous_signedTensorPower_entry w i j⟩
  let genSet : Set C(Matrix.unitaryGroup (Fin N) ℂ, ℂ) :=
    {f | ∃ (w : List Bool) (i j : Fin w.length → Fin N), f = monomMap w i j}
  let S : StarSubalgebra ℂ C(Matrix.unitaryGroup (Fin N) ℂ, ℂ) :=
    { carrier := Submodule.span ℂ genSet
      one_mem' := by
        have h1 : (1 : C(Matrix.unitaryGroup (Fin N) ℂ, ℂ)) =
            monomMap [] emptySignedIdx emptySignedIdx := by
          ext U
          simp [monomMap]
        rw [h1]
        exact Submodule.subset_span ⟨[], emptySignedIdx, emptySignedIdx, rfl⟩
      mul_mem' := by
        intro f₁ f₂ hf₁ hf₂
        refine Submodule.span_induction ?_ ?_ ?_ ?_ hf₁
        · rintro _ ⟨w₁, i₁, j₁, rfl⟩
          refine Submodule.span_induction ?_ ?_ ?_ ?_ hf₂
          · rintro _ ⟨w₂, i₂, j₂, rfl⟩
            let i := (appendIndexEquiv (Fin N) w₁ w₂).symm (i₁, i₂)
            let j := (appendIndexEquiv (Fin N) w₁ w₂).symm (j₁, j₂)
            have hmul : monomMap w₁ i₁ j₁ * monomMap w₂ i₂ j₂ = monomMap (w₁ ++ w₂) i j := by
              ext U
              change signedTensorPower (U : Matrix (Fin N) (Fin N) ℂ) w₁ i₁ j₁ *
                  signedTensorPower (U : Matrix (Fin N) (Fin N) ℂ) w₂ i₂ j₂ =
                signedTensorPower (U : Matrix (Fin N) (Fin N) ℂ) (w₁ ++ w₂) i j
              rw [signedTensorPower_append, signedTensorHom_apply]
              have hiL : splitIndexLeft i = i₁ :=
                congrArg Prod.fst ((appendIndexEquiv (Fin N) w₁ w₂).apply_symm_apply (i₁, i₂))
              have hiR : splitIndexRight i = i₂ :=
                congrArg Prod.snd ((appendIndexEquiv (Fin N) w₁ w₂).apply_symm_apply (i₁, i₂))
              have hjL : splitIndexLeft j = j₁ :=
                congrArg Prod.fst ((appendIndexEquiv (Fin N) w₁ w₂).apply_symm_apply (j₁, j₂))
              have hjR : splitIndexRight j = j₂ :=
                congrArg Prod.snd ((appendIndexEquiv (Fin N) w₁ w₂).apply_symm_apply (j₁, j₂))
              rw [hiL, hiR, hjL, hjR]
            rw [hmul]
            exact Submodule.subset_span ⟨w₁ ++ w₂, i, j, rfl⟩
          · rw [mul_zero]
            exact Submodule.zero_mem _
          · intro a b _ _ ha hb
            rw [mul_add]
            exact Submodule.add_mem _ ha hb
          · intro c a _ ha
            rw [mul_smul_comm]
            exact Submodule.smul_mem _ c ha
        · rw [zero_mul]
          exact Submodule.zero_mem _
        · intro a b _ _ ha hb
          rw [add_mul]
          exact Submodule.add_mem _ ha hb
        · intro c a _ ha
          rw [smul_mul_assoc]
          exact Submodule.smul_mem _ c ha
      zero_mem' := Submodule.zero_mem _
      add_mem' := Submodule.add_mem _
      algebraMap_mem' := fun c ↦ by
        rw [Algebra.algebraMap_eq_smul_one]
        refine Submodule.smul_mem _ c ?_
        have h1 : (1 : C(Matrix.unitaryGroup (Fin N) ℂ, ℂ)) =
            monomMap [] emptySignedIdx emptySignedIdx := by
          ext U
          simp [monomMap]
        rw [h1]
        exact Submodule.subset_span ⟨[], emptySignedIdx, emptySignedIdx, rfl⟩
      star_mem' := by
        intro f hf
        have hlin : star f ∈ Submodule.span ℂ genSet := by
          induction hf using Submodule.span_induction with
          | mem x hx =>
            obtain ⟨w, i, j, rfl⟩ := hx
            let w' := w.map (!·)
            have hlen : w'.length = w.length := List.length_map _
            let eLen : Fin w'.length ≃ Fin w.length := finCongr hlen
            let i' : Fin w'.length → Fin N := i ∘ eLen
            let j' : Fin w'.length → Fin N := j ∘ eLen
            have hstar : star (monomMap w i j) = monomMap w' i' j' := by
              ext U
              change star (signedTensorPower (U : Matrix (Fin N) (Fin N) ℂ) w i j) =
                signedTensorPower (U : Matrix (Fin N) (Fin N) ℂ) w' i' j'
              simp only [signedTensorPower_apply, star_prod, star_polarityApply]
              rw [← Equiv.prod_comp eLen]
              refine prod_congr rfl fun r _ ↦ ?_
              have hr : r.1 < w.length := hlen ▸ r.2
              have hget : w'.get r = !(w.get (eLen r)) := by
                change (w.map (!·))[r.1]'r.2 = !(w[r.1]'hr)
                exact List.getElem_map _
              rw [hget]
              rfl
            rw [hstar]
            exact Submodule.subset_span ⟨w', i', j', rfl⟩
          | zero =>
            rw [star_zero]
            exact Submodule.zero_mem _
          | add a b _ _ ha hb =>
            rw [star_add]
            exact Submodule.add_mem _ ha hb
          | smul c a _ ha =>
            rw [star_smul]
            exact Submodule.smul_mem _ (star c) ha
        exact hlin }
  have hsep : S.SeparatesPoints := by
    intro U₁ U₂ hne
    have hmat_ne : (U₁ : Matrix (Fin N) (Fin N) ℂ) ≠ (U₂ : Matrix (Fin N) (Fin N) ℂ) :=
      fun h ↦ hne (Subtype.ext h)
    have hex : ∃ a b : Fin N, (U₁ : Matrix (Fin N) (Fin N) ℂ) a b ≠
        (U₂ : Matrix (Fin N) (Fin N) ℂ) a b := by
      by_contra hall
      push Not at hall
      exact hmat_ne (Matrix.ext hall)
    obtain ⟨a, b, hab⟩ := hex
    refine ⟨monomMap [false] (fun _ ↦ a) (fun _ ↦ b),
      ⟨monomMap [false] (fun _ ↦ a) (fun _ ↦ b),
        Submodule.subset_span ⟨[false], fun _ ↦ a, fun _ ↦ b, rfl⟩, rfl⟩, ?_⟩
    simpa [monomMap, signedTensorPower_apply] using hab
  have hdense : S.topologicalClosure = ⊤ :=
    ContinuousMap.starSubalgebra_topologicalClosure_eq_top_of_separatesPoints S hsep
  have hmem_cl : φC ∈ closure (S : Set C(Matrix.unitaryGroup (Fin N) ℂ, ℂ)) := by
    rw [← StarSubalgebra.topologicalClosure_coe, hdense]
    trivial
  rw [Metric.mem_closure_iff] at hmem_cl
  obtain ⟨p, hpS, hp_dist⟩ := hmem_cl (1 / 3 : ℝ) (by norm_num)
  rw [dist_eq_norm, norm_sub_rev] at hp_dist
  let avgAt : C(Matrix.unitaryGroup (Fin N) ℂ, ℂ) → Matrix.unitaryGroup (Fin N) ℂ → ℂ :=
    fun q U ↦ TauCeti.haarAverage G (𝕜 := ℂ)
      ⟨fun h : G ↦ q (U * h.1), q.continuous.comp (continuous_const.mul continuous_subtype_val)⟩
  have havg_monom : ∀ (w : List Bool) (i j : Fin w.length → Fin N),
      avgAt (monomMap w i j) g₀ = avgAt (monomMap w i j) 1 := by
    intro w i j
    let P : Matrix (Fin w.length → Fin N) (Fin ([] : List Bool).length → Fin N) ℂ :=
      Matrix.of fun x _ ↦ avgAt (monomMap w x j) 1
    have hP_inter : P ∈ tannakaCategory G [] w := by
      rw [mem_tannakaCategory_iff]
      intro g hg
      ext x u
      rw [signedTensorPower_nil, Matrix.mul_one, emptySignedIdx_eq u, Matrix.mul_apply]
      dsimp only [P]
      rw [Matrix.of_apply]
      let gSub : G := ⟨g, hg⟩
      let fBase : C(G, ℂ) :=
        ⟨fun h : G ↦ monomMap w x j h.1, (monomMap w x j).continuous.comp continuous_subtype_val⟩
      have hleft := TauCeti.haarAverage_comp_mulLeft G (𝕜 := ℂ) fBase gSub
      have hf1 : avgAt (monomMap w x j) 1 = TauCeti.haarAverage G (𝕜 := ℂ) fBase := by
        dsimp only [avgAt]
        congr 1
        ext h
        simp [fBase]
      have hfg : fBase.comp (ContinuousMap.mulLeft gSub) =
          ⟨fun h : G ↦ monomMap w x j (g * h.1),
            (monomMap w x j).continuous.comp
              (continuous_const.mul continuous_subtype_val)⟩ := by
        ext h
        rfl
      have h1 : avgAt (monomMap w x j) 1 =
          TauCeti.haarAverage G (𝕜 := ℂ)
            (⟨fun h : G ↦ monomMap w x j (g * h.1),
              (monomMap w x j).continuous.comp
                (continuous_const.mul continuous_subtype_val)⟩) := by
        rw [hf1, ← hleft, hfg]
      rw [h1]
      have hfun : (⟨fun h : G ↦ monomMap w x j (g * h.1),
            (monomMap w x j).continuous.comp
              (continuous_const.mul continuous_subtype_val)⟩ : C(G, ℂ)) =
          ∑ a : Fin w.length → Fin N,
            signedTensorPower (g : Matrix (Fin N) (Fin N) ℂ) w x a •
              (⟨fun h : G ↦ monomMap w a j h.1,
                (monomMap w a j).continuous.comp continuous_subtype_val⟩ : C(G, ℂ)) := by
        ext h
        simp only [ContinuousMap.coe_mk, ContinuousMap.sum_apply, ContinuousMap.smul_apply,
          smul_eq_mul, monomMap]
        rw [Submonoid.coe_mul, signedTensorPower_mul, Matrix.mul_apply]
      rw [hfun, map_sum]
      refine (sum_congr rfl fun a _ ↦ ?_).symm
      rw [map_smul, smul_eq_mul]
      simp [avgAt]
    have hg₀P := hg₀ [] w P hP_inter
    rw [signedTensorPower_nil, Matrix.mul_one] at hg₀P
    have hentry := congrArg (fun M ↦ M i emptySignedIdx) hg₀P
    simp only [Matrix.mul_apply, P, Matrix.of_apply] at hentry
    have hexpand : avgAt (monomMap w i j) g₀ =
        ∑ a : Fin w.length → Fin N,
          signedTensorPower (g₀ : Matrix (Fin N) (Fin N) ℂ) w i a * avgAt (monomMap w a j) 1 := by
      have hfun : (⟨fun h : G ↦ (monomMap w i j) (g₀ * h.1),
            (monomMap w i j).continuous.comp
              (continuous_const.mul continuous_subtype_val)⟩ : C(G, ℂ)) =
          ∑ a : Fin w.length → Fin N,
            signedTensorPower (g₀ : Matrix (Fin N) (Fin N) ℂ) w i a •
              (⟨fun h : G ↦ monomMap w a j h.1,
                (monomMap w a j).continuous.comp continuous_subtype_val⟩ : C(G, ℂ)) := by
        ext h
        simp only [ContinuousMap.coe_mk, ContinuousMap.sum_apply, ContinuousMap.smul_apply,
          smul_eq_mul, monomMap]
        rw [Submonoid.coe_mul, signedTensorPower_mul, Matrix.mul_apply]
      change TauCeti.haarAverage G (𝕜 := ℂ) _ = _
      rw [hfun, map_sum]
      refine sum_congr rfl fun a _ ↦ ?_
      rw [map_smul, smul_eq_mul]
      simp [avgAt]
    rw [hexpand, ← hentry]
  have havg_span : ∀ q ∈ Submodule.span ℂ genSet, avgAt q g₀ = avgAt q 1 := by
    intro q hq
    induction hq using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨w, i, j, rfl⟩ := hx
      exact havg_monom w i j
    | zero =>
      simp [avgAt, show (⟨fun _ : G ↦ (0 : ℂ), continuous_const⟩ : C(G, ℂ)) = 0 from rfl]
    | add a b _ _ ha hb =>
      have hadd : ∀ U, avgAt (a + b) U = avgAt a U + avgAt b U := fun U ↦ by
        let qa : C(G, ℂ) :=
          ⟨fun h : G ↦ a (U * h.1), a.continuous.comp (continuous_const.mul continuous_subtype_val)⟩
        let qb : C(G, ℂ) :=
          ⟨fun h : G ↦ b (U * h.1), b.continuous.comp (continuous_const.mul continuous_subtype_val)⟩
        change TauCeti.haarAverage G (𝕜 := ℂ) (qa + qb) = _
        exact map_add _ qa qb
      rw [hadd g₀, hadd 1, ha, hb]
    | smul c a _ ha =>
      have hsmul : ∀ U, avgAt (c • a) U = c * avgAt a U := fun U ↦ by
        let qa : C(G, ℂ) :=
          ⟨fun h : G ↦ a (U * h.1), a.continuous.comp (continuous_const.mul continuous_subtype_val)⟩
        change TauCeti.haarAverage G (𝕜 := ℂ) (c • qa) = _
        rw [map_smul, smul_eq_mul]
      rw [hsmul g₀, hsmul 1, ha]
  have havg_eq : avgAt p g₀ = avgAt p 1 := havg_span p hpS
  have hnorm1 : ‖avgAt p 1‖ ≤ 1 / 3 := by
    refine (TauCeti.norm_haarAverage_apply_le G _).trans ?_
    refine (ContinuousMap.norm_le _ (by norm_num)).2 fun h ↦ ?_
    have h0 : φC (1 * h.1) = 0 := by
      simp only [one_mul, φC, ContinuousMap.coe_mk]
      rw [hφ0 h.2]
      simp
    have hdiff : ‖p (1 * h.1) - φC (1 * h.1)‖ ≤ ‖p - φC‖ := (p - φC).norm_coe_le_norm (1 * h.1)
    rw [h0, sub_zero] at hdiff
    exact hdiff.trans hp_dist.le
  have hnorm_g₀ : ‖avgAt p g₀ - 1‖ ≤ 1 / 3 := by
    have h1const : TauCeti.haarAverage G (𝕜 := ℂ) (ContinuousMap.const G (1 : ℂ)) = 1 :=
      TauCeti.haarAverage_const G (1 : ℂ)
    rw [← h1const, show avgAt p g₀ - TauCeti.haarAverage G (𝕜 := ℂ) (ContinuousMap.const G 1) =
      TauCeti.haarAverage G (𝕜 := ℂ)
        (⟨fun h : G ↦ p (g₀ * h.1),
          p.continuous.comp (continuous_const.mul continuous_subtype_val)⟩ -
          ContinuousMap.const G 1) from (map_sub _ _ _).symm]
    refine (TauCeti.norm_haarAverage_apply_le G _).trans ?_
    refine (ContinuousMap.norm_le _ (by norm_num)).2 fun h ↦ ?_
    have h1val : φC (g₀ * h.1) = 1 := by
      simp only [φC, ContinuousMap.coe_mk]
      rw [hφ1 ⟨h, Set.mem_univ h, rfl⟩]
      simp
    have hdiff : ‖p (g₀ * h.1) - φC (g₀ * h.1)‖ ≤ ‖p - φC‖ :=
      (p - φC).norm_coe_le_norm (g₀ * h.1)
    rw [h1val] at hdiff
    exact hdiff.trans hp_dist.le
  have h1 : (1 : ℝ) = ‖(1 : ℂ)‖ := by simp
  have htri : (1 : ℝ) ≤ ‖avgAt p g₀ - 1‖ + ‖avgAt p 1‖ := by
    rw [← havg_eq, h1]
    have heq : (1 : ℂ) = (1 - avgAt p g₀) + avgAt p g₀ := by ring
    calc
      ‖(1 : ℂ)‖ = ‖(1 - avgAt p g₀) + avgAt p g₀‖ := congrArg norm heq
      _ ≤ ‖1 - avgAt p g₀‖ + ‖avgAt p g₀‖ := norm_add_le _ _
      _ = ‖avgAt p g₀ - 1‖ + ‖avgAt p g₀‖ := by rw [norm_sub_rev]
  linarith

/-- Unconditional category reconstruction (`0` megatheorems) for the maximal concrete tensor
category `⊤`. -/
@[simp]
theorem tannakaCategory_tannakaGroup_top (N : ℕ) (k l : List Bool) :
    tannakaCategory (tannakaGroup (⊤ : ConcreteTensorCategory N)) k l = ⊤ := by
  rw [eq_top_iff]
  intro T _
  rw [mem_tannakaCategory_iff]
  intro g hg
  exact hg k l T trivial

end ConcreteTannakaGalois

section WoronowiczMalacarneDuality

/-- **Woronowicz--Malacarne Concrete Tannakian Category Reconstruction Theorem**
(S. L. Woronowicz 1988, *Invent. Math.* 93(1), 35--76, Theorem 1.3; S. Malacarne 2018,
*Math. Scand.* 122(1), 151--160, Theorem 4.2): every concrete symmetric tensor `⋆`-category `C`
over `ℂ^N` is equal to the Tannakian intertwiner category of its concrete unitary matrix group
`tannakaGroup C ≤ U_N`. -/
theorem woronowicz_malacarne_concrete_tannaka_duality
    {N : ℕ} (C : ConcreteTensorCategory N)
    (hC : IsConcreteSymmetricTensorStarCategory C) (k l : List Bool) :
    tannakaCategory (tannakaGroup C) k l = C k l := by
  refine le_antisymm ?_ (le_tannakaCategory_tannakaGroup C k l)
  intro T hT
  exact PaperLib.RepresentationTheory.Compact.concreteTannakaReconstruction C
    (fun hS hT' ↦ hC.tensor_mem hS hT')
    (fun hS hT' ↦ hC.mul_mem hS hT')
    (fun hT' ↦ hC.conjTranspose_mem hT')
    hC.one_mem
    hC.dualityCap_false_true_mem
    hC.dualityCap_true_false_mem
    hC.braidFlip_mem
    k l T
    (fun g hg ↦ hT g hg)

/-- Extensional equality `tannakaCategory (tannakaGroup C) = C` for any concrete symmetric tensor
`⋆`-category `C` over `ℂ^N`. -/
theorem tannakaCategory_tannakaGroup_eq {N : ℕ} (C : ConcreteTensorCategory N)
    (hC : IsConcreteSymmetricTensorStarCategory C) :
    tannakaCategory (tannakaGroup C) = C :=
  funext fun k ↦ funext fun l ↦ woronowicz_malacarne_concrete_tannaka_duality C hC k l

/-- **Tannakian intersection formula**: for any closed subgroups `G, H ≤ U_N`, the Tannakian
category of `G ⊓ H` equals the concrete symmetric tensor `⋆`-category generated by
`tannakaCategory G ⊔ tannakaCategory H`. -/
theorem tannakaCategory_inf_eq_closure {N : ℕ}
    (G H : Subgroup (Matrix.unitaryGroup (Fin N) ℂ))
    (hG : IsClosed (G : Set (Matrix.unitaryGroup (Fin N) ℂ)))
    (hH : IsClosed (H : Set (Matrix.unitaryGroup (Fin N) ℂ))) :
    tannakaCategory (G ⊓ H) =
      concreteTensorCategoryClosure (tannakaCategory G ⊔ tannakaCategory H) := by
  let C := concreteTensorCategoryClosure (tannakaCategory G ⊔ tannakaCategory H)
  have hC : IsConcreteSymmetricTensorStarCategory C :=
    isConcreteSymmetricTensorStarCategory_closure _
  have hgrp : tannakaGroup C = G ⊓ H := by
    apply le_antisymm
    · have hleG : tannakaCategory G ≤ C :=
        le_sup_left.trans (le_concreteTensorCategoryClosure _)
      have hleH : tannakaCategory H ≤ C :=
        le_sup_right.trans (le_concreteTensorCategoryClosure _)
      exact le_inf
        ((tannakaGroup_antitone hleG).trans (tannakaGroup_tannakaCategory_eq_of_isClosed G hG).le)
        ((tannakaGroup_antitone hleH).trans (tannakaGroup_tannakaCategory_eq_of_isClosed H hH).le)
    · have hleC : C ≤ tannakaCategory (G ⊓ H) :=
        concreteTensorCategoryClosure_le
          (sup_le (tannakaCategory_antitone inf_le_left) (tannakaCategory_antitone inf_le_right))
          (isConcreteSymmetricTensorStarCategory_tannakaCategory (G ⊓ H))
      exact (le_tannakaGroup_tannakaCategory (G ⊓ H)).trans (tannakaGroup_antitone hleC)
  rw [← hgrp]
  exact tannakaCategory_tannakaGroup_eq C hC

end WoronowiczMalacarneDuality

end Matrix
