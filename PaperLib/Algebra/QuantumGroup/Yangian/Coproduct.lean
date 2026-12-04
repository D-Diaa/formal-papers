/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Algebra.QuantumGroup.Yangian.WeightSpan
import PaperLib.Meta.Megatheorem

/-!
# Drinfeld's Yangian Coproduct, Bialgebra Structure, and Tensor-Product Primitivity

This file states Drinfeld's bialgebra coproduct theorem (`PaperLib.Yangian.drinfeld_yangian_comul`)
for `Yangian A d` over any finite-type Cartan matrix `A` (`hA : A.IsFiniteCartan`) with nonzero
symmetrizing scalars `d` (`hd : ∀ i, d i ≠ 0`, `hsym : ∀ i j, d i * A i j = d j * A j i`), and
derives its canonical bialgebra and representation-theoretic corollaries:
* Drinfeld's `ℂ`-algebra comultiplication `PaperLib.Yangian.comul` satisfying Drinfeld's
  degree-`(0, 1)` formulas, together with its all-mode raising expansion
  `PaperLib.Yangian.comul_xPos_sub_mem` modulo `Yangian.nonSimpleRightPosSpan`,
* the canonical `Bialgebra ℂ (Yangian A d)` structure `PaperLib.Yangian.bialgebra` (and global
  instance `PaperLib.Yangian.instBialgebraYangianSl2` on `YangianSl2`),
* tensor-product primitivity `PaperLib.Yangian.isPrimitiveVector_tmul` of pure tensors `v ⊗ w` in
  `TauCeti.BialgebraModule.Tensor ℂ (Yangian A d) V W` with highest-weight convolution
  `fun i ↦ weightMul (μV i) (μW i)`, and Drinfeld-polynomial multiplicativity
  `PaperLib.Yangian.hasDrinfeldPoly_tmul`.

Base cases (`Yangian.bialgebraOfIsEmpty`, `Yangian.instBialgebraYangianGl2`), the all-mode
raising induction (`Yangian.comul_xPos_sub_mem_nonSimpleRightPosSpan`), and the sharpness
counterexample (`Yangian.not_exists_drinfeld_comul_zero_cartan`) under standard Lean axioms live in
`PaperLib.Algebra.QuantumGroup.Yangian.{Bialgebra,WeightSpan}`.

## Main definitions

* `PaperLib.Yangian.comul`, `PaperLib.Yangian.bialgebra`,
  `PaperLib.Yangian.instBialgebraYangianSl2`: Drinfeld's coproduct and canonical `Bialgebra ℂ`
  structure on `Yangian A d` and `YangianSl2`.

## Main results

* `PaperLib.Yangian.drinfeld_yangian_comul`: existence of Drinfeld's coassociative, counital
  coproduct for symmetrizable finite-type Cartan data `(A, d)`.
* `PaperLib.Yangian.comul_coassoc`, `PaperLib.Yangian.counit_map_comul`,
  `PaperLib.Yangian.map_counit_comul`, `PaperLib.Yangian.comul_xPos_zero`,
  `PaperLib.Yangian.comul_xNeg_zero`, `PaperLib.Yangian.comul_hGen_zero`,
  `PaperLib.Yangian.comul_hGen_one_sub_mem`, `PaperLib.Yangian.comul_xPos_sub_mem`: bialgebra laws
  and generator coproduct formulas in degrees `0`, `1`, and arbitrary raising mode `r : ℕ`.
* `PaperLib.Yangian.isFiniteCartan_sl2Cartan`, `PaperLib.Yangian.drinfeld_yangian_comul_hyps_b2`,
  `PaperLib.Yangian.map_counit_mem_nonSimpleRightPosSpan`: base Cartan and counit theorems (under
  standard Lean axioms).
* `PaperLib.Yangian.isPrimitiveVector_tmul`, `PaperLib.Yangian.hasDrinfeldPoly_tmul`:
  tensor-product primitivity and multiplicativity of Drinfeld polynomials over
  `TauCeti.BialgebraModule.Tensor`.

## References

* V. G. Drinfeld, *Hopf algebras and the quantum Yang–Baxter equation*, Soviet Math. Dokl. **32**
  (1985), 254–258, Theorem 2.
* V. G. Drinfeld, *A new realization of Yangians and quantized affine algebras*, Soviet Math. Dokl.
  **36** (1988), 212–216, Theorem 1.
* N. Guay, H. Nakajima, and C. Wendlandt, *Coproduct for Yangians of affine Kac–Moody algebras*,
  Adv. Math. **338** (2018), 865–911, Theorem 4.9.
-/

public section

namespace PaperLib.Yangian

open Matrix _root_.Yangian
open scoped TensorProduct

/-! ### Drinfeld's Yangian Coproduct and Bialgebra Structure -/

/-- Drinfeld's Yangian comultiplication theorem (Drinfeld, 1985, Thm. 2; Drinfeld, 1988, Thm. 1;
Guay–Nakajima–Wendlandt, 2018, Adv. Math. 338, 865–911, Thm. 4.9): for any finite-type Cartan
matrix `A` with nonzero symmetrizing scalars `d` (`∀ i j, d i * A i j = d j * A j i`),
`Yangian A d` admits a coassociative, counital `ℂ`-algebra homomorphism `Δ` (with counit
`counit A d`) acting primitively on the degree-`0` generators `X⁺_{i, 0}`, `X⁻_{i, 0}`, `H_{i, 0}`
and sending `H_{i, 1}` to
`H_{i, 1} ⊗ 1 + 1 ⊗ H_{i, 1} + H_{i, 0} ⊗ H_{i, 0} - 2 d_i (X⁻_{i, 0} ⊗ X⁺_{i, 0})` modulo
`nonSimpleRightPosSpan A d i`. -/
megatheorem drinfeld_yangian_comul {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℤ} {d : ι → ℂ}
    (hA : A.IsFiniteCartan) (hd : ∀ i, d i ≠ 0)
    (hsym : ∀ i j, d i * (A i j : ℂ) = d j * (A j i : ℂ)) :
    ∃ Δ : Yangian A d →ₐ[ℂ] Yangian A d ⊗[ℂ] Yangian A d,
      ((Algebra.TensorProduct.assoc ℂ ℂ ℂ (Yangian A d) (Yangian A d) (Yangian A d)).toAlgHom.comp
        ((Algebra.TensorProduct.map Δ (.id ℂ (Yangian A d))).comp Δ) =
        (Algebra.TensorProduct.map (.id ℂ (Yangian A d)) Δ).comp Δ) ∧
      ((Algebra.TensorProduct.map (counit A d) (.id ℂ (Yangian A d))).comp Δ =
        (Algebra.TensorProduct.lid ℂ (Yangian A d)).symm) ∧
      ((Algebra.TensorProduct.map (.id ℂ (Yangian A d)) (counit A d)).comp Δ =
        (Algebra.TensorProduct.rid ℂ ℂ (Yangian A d)).symm) ∧
      (∀ i, Δ (xPos A d i 0) = xPos A d i 0 ⊗ₜ[ℂ] 1 + 1 ⊗ₜ[ℂ] xPos A d i 0) ∧
      (∀ i, Δ (xNeg A d i 0) = xNeg A d i 0 ⊗ₜ[ℂ] 1 + 1 ⊗ₜ[ℂ] xNeg A d i 0) ∧
      (∀ i, Δ (hGen A d i 0) = hGen A d i 0 ⊗ₜ[ℂ] 1 + 1 ⊗ₜ[ℂ] hGen A d i 0) ∧
      (∀ i, Δ (hGen A d i 1) -
        (hGen A d i 1 ⊗ₜ[ℂ] 1 + 1 ⊗ₜ[ℂ] hGen A d i 1 + hGen A d i 0 ⊗ₜ[ℂ] hGen A d i 0 -
          (2 * d i) • (xNeg A d i 0 ⊗ₜ[ℂ] xPos A d i 0)) ∈ nonSimpleRightPosSpan A d i)

section BialgebraInterface

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℤ} {d : ι → ℂ}

/-- Drinfeld's `ℂ`-algebra comultiplication on `Yangian A d` for finite-type symmetrizable
`(A, d)`. -/
@[megatheorem_corollary]
noncomputable def comul (hA : A.IsFiniteCartan) (hd : ∀ i, d i ≠ 0)
    (hsym : ∀ i j, d i * (A i j : ℂ) = d j * (A j i : ℂ)) :
    Yangian A d →ₐ[ℂ] Yangian A d ⊗[ℂ] Yangian A d :=
  Classical.choose (drinfeld_yangian_comul hA hd hsym)

/-- Coassociativity of `PaperLib.Yangian.comul`. -/
@[megatheorem_corollary]
theorem comul_coassoc (hA : A.IsFiniteCartan) (hd : ∀ i, d i ≠ 0)
    (hsym : ∀ i j, d i * (A i j : ℂ) = d j * (A j i : ℂ)) :
    (Algebra.TensorProduct.assoc ℂ ℂ ℂ (Yangian A d) (Yangian A d) (Yangian A d)).toAlgHom.comp
      ((Algebra.TensorProduct.map (comul hA hd hsym) (.id ℂ (Yangian A d))).comp
        (comul hA hd hsym)) =
      (Algebra.TensorProduct.map (.id ℂ (Yangian A d)) (comul hA hd hsym)).comp
        (comul hA hd hsym) :=
  (Classical.choose_spec (drinfeld_yangian_comul hA hd hsym)).1

/-- Left counit law `(ε ⊗ id) ∘ Δ = lid⁻¹` for `PaperLib.Yangian.comul` and `Yangian.counit`. -/
@[megatheorem_corollary]
theorem counit_map_comul (hA : A.IsFiniteCartan) (hd : ∀ i, d i ≠ 0)
    (hsym : ∀ i j, d i * (A i j : ℂ) = d j * (A j i : ℂ)) :
    (Algebra.TensorProduct.map (counit A d) (.id ℂ (Yangian A d))).comp (comul hA hd hsym) =
      (Algebra.TensorProduct.lid ℂ (Yangian A d)).symm :=
  (Classical.choose_spec (drinfeld_yangian_comul hA hd hsym)).2.1

/-- Right counit law `(id ⊗ ε) ∘ Δ = rid⁻¹` for `PaperLib.Yangian.comul` and `Yangian.counit`. -/
@[megatheorem_corollary]
theorem map_counit_comul (hA : A.IsFiniteCartan) (hd : ∀ i, d i ≠ 0)
    (hsym : ∀ i j, d i * (A i j : ℂ) = d j * (A j i : ℂ)) :
    (Algebra.TensorProduct.map (.id ℂ (Yangian A d)) (counit A d)).comp (comul hA hd hsym) =
      (Algebra.TensorProduct.rid ℂ ℂ (Yangian A d)).symm :=
  (Classical.choose_spec (drinfeld_yangian_comul hA hd hsym)).2.2.1

@[simp, megatheorem_corollary]
theorem comul_xPos_zero (hA : A.IsFiniteCartan) (hd : ∀ i, d i ≠ 0)
    (hsym : ∀ i j, d i * (A i j : ℂ) = d j * (A j i : ℂ)) (i : ι) :
    comul hA hd hsym (xPos A d i 0) = xPos A d i 0 ⊗ₜ[ℂ] 1 + 1 ⊗ₜ[ℂ] xPos A d i 0 :=
  (Classical.choose_spec (drinfeld_yangian_comul hA hd hsym)).2.2.2.1 i

@[simp, megatheorem_corollary]
theorem comul_xNeg_zero (hA : A.IsFiniteCartan) (hd : ∀ i, d i ≠ 0)
    (hsym : ∀ i j, d i * (A i j : ℂ) = d j * (A j i : ℂ)) (i : ι) :
    comul hA hd hsym (xNeg A d i 0) = xNeg A d i 0 ⊗ₜ[ℂ] 1 + 1 ⊗ₜ[ℂ] xNeg A d i 0 :=
  (Classical.choose_spec (drinfeld_yangian_comul hA hd hsym)).2.2.2.2.1 i

@[simp, megatheorem_corollary]
theorem comul_hGen_zero (hA : A.IsFiniteCartan) (hd : ∀ i, d i ≠ 0)
    (hsym : ∀ i j, d i * (A i j : ℂ) = d j * (A j i : ℂ)) (i : ι) :
    comul hA hd hsym (hGen A d i 0) = hGen A d i 0 ⊗ₜ[ℂ] 1 + 1 ⊗ₜ[ℂ] hGen A d i 0 :=
  (Classical.choose_spec (drinfeld_yangian_comul hA hd hsym)).2.2.2.2.2.1 i

/-- Coproduct congruence for `hGen A d i 1` modulo `nonSimpleRightPosSpan A d i`. -/
@[megatheorem_corollary]
theorem comul_hGen_one_sub_mem (hA : A.IsFiniteCartan) (hd : ∀ i, d i ≠ 0)
    (hsym : ∀ i j, d i * (A i j : ℂ) = d j * (A j i : ℂ)) (i : ι) :
    comul hA hd hsym (hGen A d i 1) -
      (hGen A d i 1 ⊗ₜ[ℂ] 1 + 1 ⊗ₜ[ℂ] hGen A d i 1 + hGen A d i 0 ⊗ₜ[ℂ] hGen A d i 0 -
        (2 * d i) • (xNeg A d i 0 ⊗ₜ[ℂ] xPos A d i 0)) ∈ nonSimpleRightPosSpan A d i :=
  (Classical.choose_spec (drinfeld_yangian_comul hA hd hsym)).2.2.2.2.2.2 i

/-- All-mode raising coproduct congruence for `xPos A d i r` modulo
`nonSimpleRightPosSpan A d i`. -/
@[megatheorem_corollary]
theorem comul_xPos_sub_mem (hA : A.IsFiniteCartan) (hd : ∀ i, d i ≠ 0)
    (hsym : ∀ i j, d i * (A i j : ℂ) = d j * (A j i : ℂ)) (i : ι) (r : ℕ) :
    comul hA hd hsym (xPos A d i r) -
      (xPos A d i r ⊗ₜ[ℂ] 1 + 1 ⊗ₜ[ℂ] xPos A d i r +
        ∑ k ∈ Finset.range r, hGen A d i k ⊗ₜ[ℂ] xPos A d i (r - 1 - k)) ∈
      nonSimpleRightPosSpan A d i :=
  comul_xPos_sub_mem_nonSimpleRightPosSpan (hA.diag i) (hd i) (comul hA hd hsym)
    (comul_xPos_zero hA hd hsym i) (comul_hGen_zero hA hd hsym i)
    (comul_hGen_one_sub_mem hA hd hsym i) r

/-- Canonical `Bialgebra ℂ (Yangian A d)` structure on `Yangian A d` for any finite-type Cartan
matrix `A` with nonzero symmetrizing scalars `d`, constructed via `Bialgebra.ofAlgHom` so its
underlying `Algebra ℂ (Yangian A d)` is definitionally `instAlgebraComplexYangian A d`. -/
@[expose, megatheorem_corollary, instance_reducible]
noncomputable def bialgebra (hA : A.IsFiniteCartan) (hd : ∀ i, d i ≠ 0)
    (hsym : ∀ i j, d i * (A i j : ℂ) = d j * (A j i : ℂ)) :
    Bialgebra ℂ (Yangian A d) :=
  Bialgebra.ofAlgHom (comul hA hd hsym) (counit A d)
    (comul_coassoc hA hd hsym) (counit_map_comul hA hd hsym) (map_counit_comul hA hd hsym)

end BialgebraInterface

/-- Witness (under standard Lean axioms) that the $1 \times 1$ Cartan matrix `sl2Cartan = (2)` is of
  finite type. -/
theorem isFiniteCartan_sl2Cartan : sl2Cartan.IsFiniteCartan where
  diag _ := rfl
  offDiag_nonpos i j hij := (hij (Subsingleton.elim i j)).elim
  zero_comm i j := by rw [Subsingleton.elim i j]
  exists_posDef := by
    refine ⟨fun _ ↦ 1, fun _ ↦ zero_lt_one, ?_⟩
    rw [Matrix.diagonal_one, one_mul, Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨Matrix.IsSymm.ext fun _ _ ↦ rfl, fun v hv ↦ ?_⟩
    have hv0 : v () ≠ 0 := fun h ↦ hv (funext fun u ↦ by rw [Subsingleton.elim u ()]; exact h)
    simp only [star_trivial, dotProduct, mulVec, Fintype.univ_punit, Finset.sum_singleton]
    change 0 < v () * (2 * v ())
    have hsq : 0 < v () ^ 2 := sq_pos_of_ne_zero hv0
    linarith

/-- Joint hypothesis non-vacuity witness (under standard Lean axioms) for `drinfeld_yangian_comul`
on the nonsymmetric rank-two Cartan matrix `B₂ = [[2, -1], [-2, 2]]` with scalars `d = (2, 1)`. -/
theorem drinfeld_yangian_comul_hyps_b2 :
    let A : Matrix (Fin 2) (Fin 2) ℤ :=
      Matrix.of fun i j ↦ if i = j then 2 else if i = 0 then -1 else -2
    let d : Fin 2 → ℂ := fun i ↦ if i = 0 then 2 else 1
    A.IsFiniteCartan ∧ (∀ i, d i ≠ 0) ∧
      (∀ i j, d i * (A i j : ℂ) = d j * (A j i : ℂ)) := by
  intro A d
  refine ⟨?_, fun i ↦ by fin_cases i <;> norm_num [d], fun i j ↦ ?_⟩
  · refine
      { diag := fun i ↦ by fin_cases i <;> rfl
        offDiag_nonpos := fun i j hij ↦ by
          fin_cases i <;> fin_cases j <;> simp [A] at hij ⊢
        zero_comm := fun i j ↦ by
          fin_cases i <;> fin_cases j <;> simp [A]
        exists_posDef := ?_ }
    refine ⟨fun i ↦ if i = 0 then 2 else 1, fun i ↦ by fin_cases i <;> decide, ?_⟩
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨Matrix.IsSymm.ext fun i j ↦ by
        fin_cases i <;> fin_cases j <;> simp [A, Matrix.diagonal_mul],
      fun v hv ↦ ?_⟩
    have hv_ne : v 0 ≠ 0 ∨ v 1 ≠ 0 := by
      by_contra h
      push Not at h
      apply hv
      ext i
      fin_cases i <;> simp [h]
    have hexp : star v ⬝ᵥ (Matrix.diagonal (fun i : Fin 2 ↦ if i = 0 then (2 : ℤ) else 1) *
        A) *ᵥ v = (2 * v 0 - v 1) ^ 2 + v 1 ^ 2 := by
      simp [star_trivial, dotProduct, mulVec, Matrix.diagonal_mul, Fin.sum_univ_two, A]
      ring
    rw [hexp]
    rcases hv_ne with h0 | h1
    · by_cases h10 : v 1 = 0
      · have : 0 < v 0 ^ 2 := sq_pos_of_ne_zero h0
        rw [h10]
        nlinarith
      · have : 0 < v 1 ^ 2 := sq_pos_of_ne_zero h10
        have : 0 ≤ (2 * v 0 - v 1) ^ 2 := sq_nonneg _
        linarith
    · have : 0 < v 1 ^ 2 := sq_pos_of_ne_zero h1
      have : 0 ≤ (2 * v 0 - v 1) ^ 2 := sq_nonneg _
      linarith
  · fin_cases i <;> fin_cases j <;> norm_num [A, d]

/-- Every element of `nonSimpleRightPosSpan A d i` is annihilated by `id ⊗ ε` (under standard
Lean axioms), matching the right counit law on `H_{i, 1}` in `drinfeld_yangian_comul`. -/
theorem map_counit_mem_nonSimpleRightPosSpan {ι : Type*} [DecidableEq ι]
    (A : Matrix ι ι ℤ) (d : ι → ℂ) (i : ι)
    {t : Yangian A d ⊗[ℂ] Yangian A d} (ht : t ∈ nonSimpleRightPosSpan A d i) :
    Algebra.TensorProduct.map (.id ℂ (Yangian A d)) (counit A d) t = 0 := by
  rw [nonSimpleRightPosSpan_def] at ht
  refine Submodule.span_induction
    (p := fun x _ ↦ Algebra.TensorProduct.map (.id ℂ (Yangian A d)) (counit A d) x = 0)
    ?_ (by simp)
    (fun _ _ _ _ hx hy ↦ by rw [map_add, hx, hy, add_zero])
    (fun c _ _ hx ↦ by rw [map_smul, hx, smul_zero]) ht
  rintro _ ⟨y, z, ξ, h0, _, hz, rfl⟩
  have hcounit : counit A d z = 0 := by
    rw [posWeightSpan_def] at hz
    refine Submodule.span_induction (p := fun u _ ↦ counit A d u = 0)
      ?_ (by simp)
      (fun _ _ _ _ hx hy ↦ by rw [map_add, hx, hy, add_zero])
      (fun c _ _ hx ↦ by rw [map_smul, hx, smul_zero]) hz
    rintro _ ⟨b, _, w, hw, rfl⟩
    have hw_ne : w ≠ [] := by
      rintro rfl
      exact h0 (by simpa using hw.symm)
    match w, hw_ne with
    | (k, r) :: rest, _ =>
      simp [posWord_cons]
  simp [hcounit]

/-- Global `Bialgebra ℂ YangianSl2` instance on $Y(\mathfrak{sl}_2)$. -/
@[megatheorem_corollary]
noncomputable instance instBialgebraYangianSl2 : Bialgebra ℂ YangianSl2 :=
  bialgebra isFiniteCartan_sl2Cartan (fun _ ↦ one_ne_zero) (fun _ _ ↦ rfl)

/-! ### Tensor-Product Primitivity and Drinfeld Polynomial Multiplicativity -/

section TensorRepresentations

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℤ} {d : ι → ℂ}

/-- In the tensor-product representation `TauCeti.BialgebraModule.Tensor ℂ (Yangian A d) V W`
equipped with `bialgebra hA hd hsym`, the pure tensor `tmul ℂ (Yangian A d) v w` of two primitive
vectors of weights `μV` and `μW` is primitive of weight `fun i ↦ weightMul (μV i) (μW i)`. -/
@[megatheorem_corollary]
theorem isPrimitiveVector_tmul
    (hA : A.IsFiniteCartan) (hd : ∀ i, d i ≠ 0)
    (hsym : ∀ i j, d i * (A i j : ℂ) = d j * (A j i : ℂ))
    {V W : Type*} [AddCommGroup V] [Module ℂ V] [Module (Yangian A d) V]
    [IsScalarTower ℂ (Yangian A d) V]
    [AddCommGroup W] [Module ℂ W] [Module (Yangian A d) W]
    [IsScalarTower ℂ (Yangian A d) W]
    {μV μW : ι → ℕ → ℂ} {v : V} {w : W}
    (hv : IsPrimitiveVector A d μV v) (hw : IsPrimitiveVector A d μW w) :
    let _ : Bialgebra ℂ (Yangian A d) := bialgebra hA hd hsym
    IsPrimitiveVector A d (fun i ↦ weightMul (μV i) (μW i))
      (TauCeti.BialgebraModule.tmul ℂ (Yangian A d) v w) :=
  isPrimitiveVector_tmul_of_bialgebra hA.diag hd (comul hA hd hsym)
    (comul_coassoc hA hd hsym) (counit_map_comul hA hd hsym) (map_counit_comul hA hd hsym)
    (comul_xPos_zero hA hd hsym) (comul_xNeg_zero hA hd hsym) (comul_hGen_zero hA hd hsym)
    (comul_hGen_one_sub_mem hA hd hsym) hv hw

/-- Multiplicativity of Drinfeld polynomials on tensor products of `Yangian A d`-modules: if
primitive vectors `v : V` and `w : W` have Drinfeld polynomials `PV i` and `PW i`, then the
primitive pure tensor `tmul ℂ (Yangian A d) v w` has Drinfeld polynomials `PV i * PW i`. -/
@[megatheorem_corollary]
theorem hasDrinfeldPoly_tmul
    (hA : A.IsFiniteCartan) (hd : ∀ i, d i ≠ 0)
    (hsym : ∀ i j, d i * (A i j : ℂ) = d j * (A j i : ℂ))
    {V W : Type*} [AddCommGroup V] [Module ℂ V] [Module (Yangian A d) V]
    [IsScalarTower ℂ (Yangian A d) V]
    [AddCommGroup W] [Module ℂ W] [Module (Yangian A d) W]
    [IsScalarTower ℂ (Yangian A d) W]
    {μV μW : ι → ℕ → ℂ} {PV PW : ι → Polynomial ℂ} {v : V} {w : W}
    (hv : IsPrimitiveVector A d μV v) (hw : IsPrimitiveVector A d μW w)
    (hPV : ∀ i, HasDrinfeldPoly (d i) (μV i) (PV i))
    (hPW : ∀ i, HasDrinfeldPoly (d i) (μW i) (PW i)) :
    let _ : Bialgebra ℂ (Yangian A d) := bialgebra hA hd hsym
    IsPrimitiveVector A d (fun i ↦ weightMul (μV i) (μW i))
      (TauCeti.BialgebraModule.tmul ℂ (Yangian A d) v w) ∧
    ∀ i, HasDrinfeldPoly (d i) (weightMul (μV i) (μW i)) (PV i * PW i) :=
  ⟨isPrimitiveVector_tmul hA hd hsym hv hw, fun i ↦ hasDrinfeldPoly_mul (hPV i) (hPW i)⟩

end TensorRepresentations

end PaperLib.Yangian
