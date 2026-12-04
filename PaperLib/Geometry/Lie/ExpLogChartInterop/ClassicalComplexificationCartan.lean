/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Algebra.Lie.UnitarySimple
public import TauCeti.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Polar
public import TauCeti.Geometry.Lie.Subgroup.Complexification
public import TauCeti.LinearAlgebra.Complex.Conjugation

import PaperLib.Algebra.Lie.OrthogonalDecomposition.ClassicalKilling
import TauCeti.Analysis.Matrix.Polar.Deformation
import TauCeti.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Cartan

/-!
# Complexifications, Cartan Involutions, Killing Forms, and Polar Decomposition of Matrix Groups

This module connects the complexification isomorphisms of
`TauCeti.Geometry.Lie.Subgroup.Complexification` (`unitaryComplexificationLieEquiv`,
`specialUnitaryComplexificationLieEquiv`, `specialOrthogonalBaseChangeLieEquiv`), the conjugation
framework of `TauCeti.LinearAlgebra.Complex.Conjugation`, the unitary Lie algebra and trace/Killing
forms of `PaperLib.Algebra.Lie.Unitary` and `PaperLib.Algebra.Lie.UnitarySimple`, the classical
Killing formulas of `PaperLib.Algebra.Lie.OrthogonalDecomposition.ClassicalKilling`, and the
matrix polar decomposition of `TauCeti.Analysis.Matrix.Polar.Deformation` under standard Lean
axioms.

## Main definitions

* `PaperLib.Geometry.LieExpInterop.cartanInvolutionGL`,
  `PaperLib.Geometry.LieExpInterop.cartanInvolutionSL`: the Cartan conjugations `A ↦ -Aᴴ` on
  `Matrix n n ℂ` and `LieAlgebra.SpecialLinear.sl n ℂ`.
* `PaperLib.Geometry.LieExpInterop.polarDecompHomeomorphMatrixGL`: global matrix polar
  decomposition homeomorphism `U(n) × Herm⁺(n) ≃ₜ GL_n(ℂ)` for `Matrix.unitaryGroup n ℂ` and
  `{P : Matrix n n ℂ // P.PosDef}`.

## Main results

* `PaperLib.Geometry.LieExpInterop.cartanInvolutionGL_tmulConj`,
  `PaperLib.Geometry.LieExpInterop.cartanInvolutionSL_tmulConj`: intertwining of the Cartan
  conjugations `A ↦ -Aᴴ` with `TauCeti.tmulConj` across `unitaryComplexificationLieEquiv` and
  `specialUnitaryComplexificationLieEquiv`.
* `PaperLib.Geometry.LieExpInterop.unitaryComplexification_realFormFixedPoints`,
  `PaperLib.Geometry.LieExpInterop.unitaryComplexification_eigenspace_decomp`,
  `PaperLib.Geometry.LieExpInterop.cartanInvolutionGL_eq_neg_iff_mem_smul_u`: fixed-point locus
  (`u n`) and `-1`-eigenspace (`i • u n`, Hermitian matrices) of the Cartan involution on
  `gl_n(ℂ)`, and the direct-sum decomposition `gl_n(ℂ) = u(n) ⊕ i • u(n)`.
* `PaperLib.Geometry.LieExpInterop.specialUnitaryComplexification_cartanDecomp`,
  `PaperLib.Geometry.LieExpInterop.specialUnitaryComplexification_eigenspace_decomp`,
  `PaperLib.Geometry.LieExpInterop.cartanInvolutionSL_eq_neg_iff_mem_smul_su`: fixed-point
  locus (`su n`) and `-1`-eigenspace (`i • su n`, traceless Hermitian matrices) on `sl_n(ℂ)`, and
  the Cartan decomposition `sl_n(ℂ) = su(n) ⊕ i • su(n)`.
* `PaperLib.Geometry.LieExpInterop.specialOrthogonalBaseChange_killingForm`,
  `PaperLib.Geometry.LieExpInterop.killingForm_nonpos_of_le_u`,
  `PaperLib.Geometry.LieExpInterop.killingForm_neg_of_mem_su`,
  `PaperLib.Geometry.LieExpInterop.killingForm_neg_of_mem_so`,
  `PaperLib.Geometry.LieExpInterop.traceBilinForm_nonneg_neg_cartan`,
  `PaperLib.Geometry.LieExpInterop.traceBilinForm_cartan_signs`: base-change invariance of the
  Killing form under `specialOrthogonalBaseChangeLieEquiv`, nonpositivity on any subalgebra of
  `u(n)`, strict negative definiteness on `su(n)` (`2 ≤ card n`) and `so(n)` (`3 ≤ card n`), and
  opposite Cartan signs on the compact/noncompact eigenspaces.
* `PaperLib.Geometry.LieExpInterop.polarDecompHomeomorphMatrixGL_apply`,
  `PaperLib.Geometry.LieExpInterop.polarDecompHomeomorphMatrixGL_symm_apply_fst`,
  `PaperLib.Geometry.LieExpInterop.coe_polarDecompHomeomorphMatrixGL_symm_apply_snd`,
  `PaperLib.Geometry.LieExpInterop.polarDecompHomeomorphMatrixGL_symm_apply`: coordinate formulas
  for the global polar decomposition homeomorphism.

## References

* A. W. Knapp, *Lie Groups Beyond an Introduction*, 2nd ed., Progress in Mathematics 140,
  Birkhäuser, Boston, 2002, Chapters I and VI (§1, complexifications, Cartan involutions, and
  compact real forms), MR1920389.
* B. C. Hall, *Lie Groups, Lie Algebras, and Representations*, 2nd ed., Graduate Texts in
  Mathematics 222, Springer, 2015, Sections 2.5 and 3.6.
* [J. E. Humphreys, *Introduction to Lie Algebras and Representation Theory*][humphreys1972],
  Graduate Texts in Mathematics 9, Springer-Verlag, New York–Berlin, 1972, §5.1, MR323842.
* [N. Bourbaki, *Lie Groups and Lie Algebras. Chapters 7–9*][bourbaki1975b], Elements of
  Mathematics, Springer-Verlag, Berlin, 2005, ISBN 3-540-43405-4, MR2109105.

## Tags

Lie algebra, complexification, Cartan involution, Killing form, polar decomposition
-/

public section

noncomputable section

namespace PaperLib.Geometry.LieExpInterop

open Complex TensorProduct
open scoped ContDiff Manifold Matrix MatrixOrder ComplexOrder

attribute [local instance 100] LieRing.ofAssociativeRing

/-! ### 1. Cartan Involution and Compact Real Form Fixed Points for `gl_n(ℂ)` and `u(n)` -/

section CartanGL

variable (n : Type*)

/-- **Cartan conjugation on `gl_n(ℂ)`**: the conjugate-linear involution `A ↦ -Aᴴ` on
`Matrix n n ℂ`, whose fixed points are the skew-Hermitian matrices `u(n)` and whose
`(-1)`-eigenspace consists of the Hermitian matrices `i • u(n)`. -/
def cartanInvolutionGL : Matrix n n ℂ →ₛₗ[starRingEnd ℂ] Matrix n n ℂ where
  toFun A := -Aᴴ
  map_add' A B := by rw [Matrix.conjTranspose_add, neg_add]
  map_smul' c A := by
    ext i j
    simp [Matrix.conjTranspose_apply]

/-- Evaluation of `PaperLib.Geometry.LieExpInterop.cartanInvolutionGL` as `A ↦ -Aᴴ`. -/
@[simp]
theorem cartanInvolutionGL_apply (A : Matrix n n ℂ) :
    cartanInvolutionGL n A = -Aᴴ :=
  (rfl)

/-- `PaperLib.Geometry.LieExpInterop.cartanInvolutionGL` is an involution. -/
theorem cartanInvolutionGL_involutive : Function.Involutive (cartanInvolutionGL n) := by
  intro A
  simp only [cartanInvolutionGL_apply, Matrix.conjTranspose_neg,
    Matrix.conjTranspose_conjTranspose, neg_neg]

end CartanGL

section CartanGLProps

variable (n : Type*) [Fintype n] [DecidableEq n]

section TmulConj

open scoped Matrix.Norms.Operator
attribute [local instance] NormedAddCommGroup.toSeminormedAddCommGroup
attribute [local instance] Matrix.linftyOpTopologicalSpace Matrix.linftyOpContinuousStar

/-- **Intertwining of Cartan involution with tensor conjugation on `u(n)`**: across
`TauCeti.Lie.unitaryComplexificationLieEquiv`, `TauCeti.tmulConj` corresponds to `A ↦ -Aᴴ`. -/
theorem cartanInvolutionGL_tmulConj
    (u : ℂ ⊗[ℝ] TauCeti.Lie.lieSubalgebraOfSubgroup
      (I := 𝓘(ℝ, Matrix n n ℂ)) (unitarySubgroup (Matrix n n ℂ)ˣ)) :
    TauCeti.Lie.unitaryComplexificationLieEquiv n (TauCeti.tmulConj _ u) =
      cartanInvolutionGL n (TauCeti.Lie.unitaryComplexificationLieEquiv n u) := by
  induction u using TensorProduct.inductionOn with
  | tmul c X =>
    rw [TauCeti.tmulConj_tmul, TauCeti.Lie.unitaryComplexificationLieEquiv_tmul,
      TauCeti.Lie.unitaryComplexificationLieEquiv_tmul, cartanInvolutionGL_apply,
      Matrix.conjTranspose_smul, Complex.star_def]
    have hX := X.2
    rw [← (TauCeti.Lie.unitsLieAlgebraLieEquiv (R := Matrix n n ℂ)).symm_apply_apply X.1,
      TauCeti.Lie.unitsLieAlgebraLieEquiv_symm_mem_lieSubalgebraOfSubgroup_iff_conjTranspose_eq_neg]
      at hX
    rw [hX, smul_neg, neg_neg]
  | add x y hx hy =>
    simp only [map_add] at hx hy ⊢
    rw [hx, hy]

end TmulConj

/-- **Compact real form fixed points and `(+1)/(-1)` Cartan decomposition of `gl_n(ℂ)`**:
(1) `realPoints (cartanInvolutionGL n) = (LieAlgebra.Unitary.u n).toSubmodule`;
(2) `cartanInvolutionGL n A = A ↔ A ∈ u n` and `cartanInvolutionGL n A = -A ↔ A.IsHermitian`;
(3) every `A : Matrix n n ℂ` splits uniquely as `A = X + I • Y` with `X, Y ∈ u n`. -/
theorem unitaryComplexification_realFormFixedPoints :
    (TauCeti.realPoints (cartanInvolutionGL n) =
        (LieAlgebra.Unitary.u n).toSubmodule) ∧
      (∀ A : Matrix n n ℂ, cartanInvolutionGL n A = A ↔ A ∈ LieAlgebra.Unitary.u n) ∧
      (∀ A : Matrix n n ℂ, cartanInvolutionGL n A = -A ↔ A.IsHermitian) ∧
      (∀ A : Matrix n n ℂ, ∃! p : LieAlgebra.Unitary.u n × LieAlgebra.Unitary.u n,
        (p.1 : Matrix n n ℂ) + Complex.I • (p.2 : Matrix n n ℂ) = A) := by
  have hreal : TauCeti.realPoints (cartanInvolutionGL n) =
      (LieAlgebra.Unitary.u n).toSubmodule := by
    ext A
    rw [TauCeti.mem_realPoints, cartanInvolutionGL_apply, LieSubalgebra.mem_toSubmodule,
      LieAlgebra.Unitary.mem_u]
    exact neg_eq_iff_eq_neg
  refine ⟨hreal, ?_, ?_, ?_⟩
  · intro A
    rw [cartanInvolutionGL_apply, LieAlgebra.Unitary.mem_u]
    exact neg_eq_iff_eq_neg
  · intro A
    rw [cartanInvolutionGL_apply, neg_inj]
    exact Iff.rfl
  · intro A
    have hinv := cartanInvolutionGL_involutive n
    let X : LieAlgebra.Unitary.u n :=
      ⟨TauCeti.conjRealPart (cartanInvolutionGL n) A,
        (LieSubalgebra.mem_toSubmodule _).mp (hreal ▸ TauCeti.conjRealPart_mem hinv A)⟩
    let Y : LieAlgebra.Unitary.u n :=
      ⟨TauCeti.conjImaginaryPart (cartanInvolutionGL n) A,
        (LieSubalgebra.mem_toSubmodule _).mp (hreal ▸ TauCeti.conjImaginaryPart_mem hinv A)⟩
    refine ⟨(X, Y),
      TauCeti.conjRealPart_add_I_smul_conjImaginaryPart (K := cartanInvolutionGL n) A, ?_⟩
    rintro ⟨p₁, p₂⟩ hp
    let q₁ : TauCeti.realPoints (cartanInvolutionGL n) :=
      ⟨p₁, hreal.symm ▸ (LieSubalgebra.mem_toSubmodule _).mpr p₁.2⟩
    let q₂ : TauCeti.realPoints (cartanInvolutionGL n) :=
      ⟨p₂, hreal.symm ▸ (LieSubalgebra.mem_toSubmodule _).mpr p₂.2⟩
    let r₁ : TauCeti.realPoints (cartanInvolutionGL n) :=
      ⟨X, hreal.symm ▸ (LieSubalgebra.mem_toSubmodule _).mpr X.2⟩
    let r₂ : TauCeti.realPoints (cartanInvolutionGL n) :=
      ⟨Y, hreal.symm ▸ (LieSubalgebra.mem_toSubmodule _).mpr Y.2⟩
    have hlift :
        TauCeti.realPointsLift (cartanInvolutionGL n) (1 ⊗ₜ[ℝ] q₁ + Complex.I ⊗ₜ[ℝ] q₂) =
          TauCeti.realPointsLift (cartanInvolutionGL n) (1 ⊗ₜ[ℝ] r₁ + Complex.I ⊗ₜ[ℝ] r₂) := by
      simp only [map_add, TauCeti.realPointsLift_tmul, one_smul]
      exact hp.trans
        (TauCeti.conjRealPart_add_I_smul_conjImaginaryPart (K := cartanInvolutionGL n) A).symm
    have htmul :=
      (TauCeti.one_tmul_add_I_tmul_inj _).mp (TauCeti.realPointsLift_injective hlift)
    let valFn : TauCeti.realPoints (cartanInvolutionGL n) → Matrix n n ℂ := Subtype.val
    exact Prod.ext (Subtype.ext (congrArg valFn htmul.1)) (Subtype.ext (congrArg valFn htmul.2))

/-- **Cartan direct-sum eigenspace decomposition of `gl_n(ℂ)`**: `gl_n(ℂ)` decomposes as
`u(n) ⊕ i • u(n)`. -/
theorem unitaryComplexification_eigenspace_decomp :
    IsCompl ((LieAlgebra.Unitary.u n).toSubmodule)
      ((LieAlgebra.Unitary.u n).toSubmodule.map
        ((LinearMap.lsmul ℂ (Matrix n n ℂ) Complex.I).restrictScalars ℝ)) ∧
      (∀ X : LieAlgebra.Unitary.u n,
        cartanInvolutionGL n (X : Matrix n n ℂ) = (X : Matrix n n ℂ)) ∧
      (∀ Y : LieAlgebra.Unitary.u n,
        cartanInvolutionGL n (Complex.I • (Y : Matrix n n ℂ)) =
          -(Complex.I • (Y : Matrix n n ℂ))) := by
  have hfix : ∀ X : LieAlgebra.Unitary.u n,
      cartanInvolutionGL n (X : Matrix n n ℂ) = (X : Matrix n n ℂ) := fun X ↦
    (unitaryComplexification_realFormFixedPoints n).2.1 X |>.2 X.2
  have hneg : ∀ Y : LieAlgebra.Unitary.u n,
      cartanInvolutionGL n (Complex.I • (Y : Matrix n n ℂ)) =
        -(Complex.I • (Y : Matrix n n ℂ)) := fun Y ↦ by
    rw [map_smulₛₗ, hfix Y, Complex.conj_I, neg_smul]
  refine ⟨?_, hfix, hneg⟩
  rw [isCompl_iff, disjoint_iff, codisjoint_iff]
  refine ⟨?_, ?_⟩
  · rw [Submodule.eq_bot_iff]
    intro A hA
    rw [Submodule.mem_inf, LieSubalgebra.mem_toSubmodule, Submodule.mem_map] at hA
    rcases hA with ⟨hAu, ⟨Y, hYu, hYA⟩⟩
    rw [LieSubalgebra.mem_toSubmodule] at hYu
    change Complex.I • Y = A at hYA
    have hpos : cartanInvolutionGL n A = A :=
      (unitaryComplexification_realFormFixedPoints n).2.1 A |>.2 hAu
    have hanti : cartanInvolutionGL n A = -A := by
      rw [← hYA]
      exact hneg ⟨Y, hYu⟩
    have h2 : (2 : ℂ) • A = 0 := by
      rw [two_smul, add_eq_zero_iff_eq_neg]
      exact hpos.symm.trans hanti
    exact (smul_eq_zero.mp h2).resolve_left two_ne_zero
  · rw [Submodule.eq_top_iff']
    intro A
    obtain ⟨⟨X, Y⟩, hXY, -⟩ := (unitaryComplexification_realFormFixedPoints n).2.2.2 A
    rw [Submodule.mem_sup]
    exact ⟨X, X.2, Complex.I • (Y : Matrix n n ℂ), ⟨Y, Y.2, rfl⟩, hXY⟩

/-- The `(-1)`-eigenspace of `PaperLib.Geometry.LieExpInterop.cartanInvolutionGL` equals
`I • u(n)`. -/
theorem cartanInvolutionGL_eq_neg_iff_mem_smul_u (A : Matrix n n ℂ) :
    cartanInvolutionGL n A = -A ↔
      A ∈ (LieAlgebra.Unitary.u n).toSubmodule.map
        ((LinearMap.lsmul ℂ (Matrix n n ℂ) Complex.I).restrictScalars ℝ) := by
  constructor
  · intro hA
    have hYfix : cartanInvolutionGL n (-(Complex.I • A)) = -(Complex.I • A) := by
      rw [map_neg, map_smulₛₗ, Complex.conj_I, hA, neg_smul, smul_neg, neg_neg]
    have hYu : -(Complex.I • A) ∈ LieAlgebra.Unitary.u n :=
      (unitaryComplexification_realFormFixedPoints n).2.1 _ |>.mp hYfix
    refine ⟨-(Complex.I • A), hYu, ?_⟩
    change Complex.I • (-(Complex.I • A)) = A
    rw [smul_neg, smul_smul, Complex.I_mul_I, neg_one_smul, neg_neg]
  · rintro ⟨Y, hYu, rfl⟩
    exact (unitaryComplexification_eigenspace_decomp n).2.2 ⟨Y, hYu⟩

end CartanGLProps

/-! ### 2. Cartan Involution and Compact Real Form Decomposition for `sl_n(ℂ)` and `su(n)` -/

section CartanSL

variable (n : Type*) [Fintype n] [DecidableEq n]

/-- **Cartan conjugation on `sl_n(ℂ)`**: the conjugate-linear involution `A ↦ -Aᴴ` restricted to
the complex special linear Lie algebra `LieAlgebra.SpecialLinear.sl n ℂ`. -/
def cartanInvolutionSL :
    LieAlgebra.SpecialLinear.sl n ℂ →ₛₗ[starRingEnd ℂ] LieAlgebra.SpecialLinear.sl n ℂ where
  toFun A := ⟨-A.valᴴ, by
    rw [LieAlgebra.SpecialLinear.mem_sl_iff, Matrix.trace_neg, Matrix.trace_conjTranspose,
      LieAlgebra.SpecialLinear.mem_sl_iff.mp A.2, star_zero, neg_zero]⟩
  map_add' A B := Subtype.ext (by
    change -(A.val + B.val)ᴴ = -A.valᴴ + -B.valᴴ
    rw [Matrix.conjTranspose_add, neg_add])
  map_smul' c A := Subtype.ext (by
    ext i j
    simp [Matrix.conjTranspose_apply])

/-- Coercion to `Matrix n n ℂ` of `PaperLib.Geometry.LieExpInterop.cartanInvolutionSL`. -/
@[simp]
theorem val_cartanInvolutionSL (A : LieAlgebra.SpecialLinear.sl n ℂ) :
    ((cartanInvolutionSL n A : LieAlgebra.SpecialLinear.sl n ℂ) : Matrix n n ℂ) = -A.valᴴ :=
  (rfl)

/-- `PaperLib.Geometry.LieExpInterop.cartanInvolutionSL` is an involution. -/
theorem cartanInvolutionSL_involutive : Function.Involutive (cartanInvolutionSL n) := by
  intro A
  exact Subtype.ext (by
    rw [val_cartanInvolutionSL, val_cartanInvolutionSL, Matrix.conjTranspose_neg,
      Matrix.conjTranspose_conjTranspose, neg_neg])

section TmulConj

open scoped Matrix.Norms.Operator
attribute [local instance] NormedAddCommGroup.toSeminormedAddCommGroup
attribute [local instance] Matrix.linftyOpTopologicalSpace Matrix.linftyOpContinuousStar

/-- **Intertwining of Cartan involution with tensor conjugation on `su(n)`**: across
`TauCeti.Lie.specialUnitaryComplexificationLieEquiv`, `TauCeti.tmulConj` corresponds to
`cartanInvolutionSL n`. -/
theorem cartanInvolutionSL_tmulConj
    (u : ℂ ⊗[ℝ] TauCeti.Lie.lieSubalgebraOfSubgroup
      (I := 𝓘(ℝ, Matrix n n ℂ)) (TauCeti.GLSpecialUnitary n ℂ : Subgroup (Matrix n n ℂ)ˣ)) :
    TauCeti.Lie.specialUnitaryComplexificationLieEquiv n (TauCeti.tmulConj _ u) =
      cartanInvolutionSL n (TauCeti.Lie.specialUnitaryComplexificationLieEquiv n u) := by
  induction u using TensorProduct.inductionOn with
  | tmul c X =>
    apply Subtype.ext
    rw [TauCeti.tmulConj_tmul, TauCeti.Lie.coe_specialUnitaryComplexificationLieEquiv_tmul,
      val_cartanInvolutionSL, TauCeti.Lie.coe_specialUnitaryComplexificationLieEquiv_tmul,
      Matrix.conjTranspose_smul, Complex.star_def]
    have hX := X.2
    rw [← (TauCeti.Lie.unitsLieAlgebraLieEquiv (R := Matrix n n ℂ)).symm_apply_apply X.1,
      TauCeti.Lie.unitsLieAlgebraLieEquiv_symm_mem_GLSpecialUnitary_lieSubalgebra_iff] at hX
    rw [hX.1, smul_neg, neg_neg]
  | add x y hx hy =>
    simp only [map_add] at hx hy ⊢
    rw [hx, hy]

end TmulConj

/-- **Cartan decomposition `sl_n(ℂ) = su(n) ⊕ i su(n)` via `cartanInvolutionSL`**:
(1) the fixed-point space of `cartanInvolutionSL n` is the range of `suToSl n`;
(2) `cartanInvolutionSL n A = -A ↔ A.val.IsHermitian`;
(3) `slSplitReal` and `slSplitImag` recover the `+1` and `-1` eigenspace components. -/
theorem specialUnitaryComplexification_cartanDecomp :
    (∀ A : LieAlgebra.SpecialLinear.sl n ℂ,
      cartanInvolutionSL n A = A ↔
        ∃ X : LieAlgebra.Unitary.su n, LieAlgebra.Unitary.suToSl n X = A) ∧
      (∀ A : LieAlgebra.SpecialLinear.sl n ℂ,
        cartanInvolutionSL n A = -A ↔ A.val.IsHermitian) ∧
      (∀ A : LieAlgebra.SpecialLinear.sl n ℂ,
        LieAlgebra.Unitary.suToSl n (LieAlgebra.Unitary.slSplitReal A) +
          Complex.I • LieAlgebra.Unitary.suToSl n (LieAlgebra.Unitary.slSplitImag A) = A) ∧
      (∀ X : LieAlgebra.Unitary.su n,
        cartanInvolutionSL n (LieAlgebra.Unitary.suToSl n X) = LieAlgebra.Unitary.suToSl n X) ∧
      (∀ Y : LieAlgebra.Unitary.su n,
        cartanInvolutionSL n (Complex.I • LieAlgebra.Unitary.suToSl n Y) =
          -(Complex.I • LieAlgebra.Unitary.suToSl n Y)) := by
  have hfix : ∀ X : LieAlgebra.Unitary.su n,
      cartanInvolutionSL n (LieAlgebra.Unitary.suToSl n X) = LieAlgebra.Unitary.suToSl n X := by
    intro X
    apply Subtype.ext
    rw [val_cartanInvolutionSL, LieAlgebra.Unitary.val_suToSl,
      LieAlgebra.Unitary.conjTranspose_eq_neg_of_mem_su X.2, neg_neg]
  refine ⟨?_, ?_, LieAlgebra.Unitary.suToSl_slSplitReal_add_I_smul_slSplitImag, hfix, ?_⟩
  · intro A
    constructor
    · intro hA
      have hH : A.valᴴ = -A.val := by
        have hv := congrArg Subtype.val hA
        rw [val_cartanInvolutionSL] at hv
        exact neg_eq_iff_eq_neg.mp hv
      refine ⟨⟨A.val, LieAlgebra.Unitary.mem_su.mpr
        ⟨hH, LieAlgebra.SpecialLinear.mem_sl_iff.mp A.2⟩⟩, Subtype.ext rfl⟩
    · rintro ⟨X, rfl⟩
      exact hfix X
  · intro A
    constructor
    · intro hA
      have hv := congrArg Subtype.val hA
      rw [val_cartanInvolutionSL] at hv
      exact neg_inj.mp hv
    · intro hH
      apply Subtype.ext
      rw [val_cartanInvolutionSL]
      exact congrArg Neg.neg hH
  · intro Y
    rw [map_smulₛₗ, hfix Y, Complex.conj_I, neg_smul]

/-- **Real-points isomorphism and Cartan eigenspace direct sum for `sl_n(ℂ)`**: `sl_n(ℂ)` splits as
the direct sum of `suToSl` (`+1`-eigenspace) and `i • suToSl` (`-1`-eigenspace), matching
`TauCeti.realPoints` of `cartanInvolutionSL n`. -/
theorem specialUnitaryComplexification_eigenspace_decomp :
    IsCompl (LieSubalgebra.map (LieAlgebra.Unitary.suToSl n) ⊤).toSubmodule
      ((LieSubalgebra.map (LieAlgebra.Unitary.suToSl n) ⊤).toSubmodule.map
        ((LinearMap.lsmul ℂ (LieAlgebra.SpecialLinear.sl n ℂ) Complex.I).restrictScalars ℝ)) ∧
      (TauCeti.realPoints (cartanInvolutionSL n) =
        (LieSubalgebra.map (LieAlgebra.Unitary.suToSl n) ⊤).toSubmodule) := by
  refine ⟨?_, ?_⟩
  · rw [isCompl_iff, disjoint_iff, codisjoint_iff]
    refine ⟨?_, ?_⟩
    · rw [Submodule.eq_bot_iff]
      intro A hA
      rw [Submodule.mem_inf, LieSubalgebra.mem_toSubmodule, LieSubalgebra.mem_map,
        Submodule.mem_map] at hA
      rcases hA with ⟨⟨X, -, rfl⟩, ⟨B, ⟨Y, -, rfl⟩, hBA⟩⟩
      change Complex.I • LieAlgebra.Unitary.suToSl n Y = LieAlgebra.Unitary.suToSl n X at hBA
      have h0 :
          LieAlgebra.Unitary.suToSl n X + Complex.I • LieAlgebra.Unitary.suToSl n (-Y) = 0 := by
        rw [← hBA]
        simp [map_neg, smul_neg]
      rw [LieAlgebra.Unitary.suToSl_add_I_smul_eq_zero_iff] at h0
      rw [h0.1, map_zero]
    · rw [Submodule.eq_top_iff']
      intro A
      rw [Submodule.mem_sup]
      refine ⟨LieAlgebra.Unitary.suToSl n (LieAlgebra.Unitary.slSplitReal A),
        ⟨LieAlgebra.Unitary.slSplitReal A, trivial, rfl⟩,
        Complex.I • LieAlgebra.Unitary.suToSl n (LieAlgebra.Unitary.slSplitImag A),
        ⟨LieAlgebra.Unitary.suToSl n (LieAlgebra.Unitary.slSplitImag A),
          ⟨LieAlgebra.Unitary.slSplitImag A, trivial, rfl⟩, rfl⟩,
        LieAlgebra.Unitary.suToSl_slSplitReal_add_I_smul_slSplitImag A⟩
  · ext A
    rw [TauCeti.mem_realPoints, LieSubalgebra.mem_toSubmodule, LieSubalgebra.mem_map]
    simp only [LieSubalgebra.mem_top, true_and]
    exact (specialUnitaryComplexification_cartanDecomp n).1 A

/-- The `(-1)`-eigenspace of `PaperLib.Geometry.LieExpInterop.cartanInvolutionSL` equals
`I • su(n)` inside `sl_n(ℂ)`. -/
theorem cartanInvolutionSL_eq_neg_iff_mem_smul_su (A : LieAlgebra.SpecialLinear.sl n ℂ) :
    cartanInvolutionSL n A = -A ↔
      A ∈ (LieSubalgebra.map (LieAlgebra.Unitary.suToSl n) ⊤).toSubmodule.map
        ((LinearMap.lsmul ℂ (LieAlgebra.SpecialLinear.sl n ℂ) Complex.I).restrictScalars ℝ) := by
  constructor
  · intro hA
    have hYfix : cartanInvolutionSL n (-(Complex.I • A)) = -(Complex.I • A) := by
      rw [map_neg, map_smulₛₗ, Complex.conj_I, hA, neg_smul, smul_neg, neg_neg]
    obtain ⟨Y, hY⟩ := (specialUnitaryComplexification_cartanDecomp n).1 _ |>.mp hYfix
    refine ⟨LieAlgebra.Unitary.suToSl n Y, ⟨Y, trivial, rfl⟩, ?_⟩
    change Complex.I • LieAlgebra.Unitary.suToSl n Y = A
    rw [hY, smul_neg, smul_smul, Complex.I_mul_I, neg_one_smul, neg_neg]
  · rintro ⟨B, ⟨Y, -, rfl⟩, rfl⟩
    exact (specialUnitaryComplexification_cartanDecomp n).2.2.2.2 Y

end CartanSL

/-! ### 3. Base-Change Killing Form and Negative Definiteness on Compact Real Forms -/

section KillingCompact

variable {n : Type*} [Fintype n] [DecidableEq n]

section BaseChange

open scoped Matrix.Norms.Operator
attribute [local instance] NormedAddCommGroup.toSeminormedAddCommGroup
attribute [local instance] Matrix.linftyOpTopologicalSpace Matrix.linftyOpContinuousStar

/-- **Base-change Killing form identity for `SO(n)`**: extending scalars along an arbitrary
commutative `ℝ`-algebra `S` via `TauCeti.Lie.specialOrthogonalBaseChangeLieEquiv S n` transports
the Killing form of `so n S` to the base-changed Killing form of the Lie algebra of `SO(n)` over
`ℝ`. -/
theorem specialOrthogonalBaseChange_killingForm
    (S : Type*) [CommRing S] [Algebra ℝ S]
    (X Y : TauCeti.Lie.lieSubalgebraOfSubgroup
      (I := 𝓘(ℝ, Matrix n n ℝ)) (TauCeti.GLSpecialUnitary n ℝ : Subgroup (Matrix n n ℝ)ˣ))
    (s t : S) :
    killingForm S (LieAlgebra.Orthogonal.so n S)
        (TauCeti.Lie.specialOrthogonalBaseChangeLieEquiv S n (s ⊗ₜ[ℝ] X))
        (TauCeti.Lie.specialOrthogonalBaseChangeLieEquiv S n (t ⊗ₜ[ℝ] Y)) =
      (s * t) * algebraMap ℝ S
        (killingForm ℝ (TauCeti.Lie.lieSubalgebraOfSubgroup
          (I := 𝓘(ℝ, Matrix n n ℝ)) (TauCeti.GLSpecialUnitary n ℝ : Subgroup (Matrix n n ℝ)ˣ))
          X Y) := by
  let g := TauCeti.Lie.lieSubalgebraOfSubgroup
    (I := 𝓘(ℝ, Matrix n n ℝ)) (TauCeti.GLSpecialUnitary n ℝ : Subgroup (Matrix n n ℝ)ˣ)
  have instFinite : Module.Finite ℝ g := TauCeti.Lie.finiteDimensional_lieSubalgebraOfSubgroup _
  have instFree : Module.Free ℝ g := Module.Free.of_divisionRing ℝ g
  rw [LieAlgebra.killingForm_of_equiv_apply (TauCeti.Lie.specialOrthogonalBaseChangeLieEquiv S n)]
  change LieModule.traceForm S (S ⊗[ℝ] g) (S ⊗[ℝ] g) (s ⊗ₜ[ℝ] X) (t ⊗ₜ[ℝ] Y) = _
  rw [LieModule.traceForm_baseChange ℝ g g S]
  change (killingForm ℝ g).baseChange S (s ⊗ₜ[ℝ] X) (t ⊗ₜ[ℝ] Y) = _
  rw [LinearMap.BilinForm.baseChange_tmul, Algebra.smul_def, mul_comm]

end BaseChange

/-- **Nonpositivity of the Killing form on any real subalgebra of `u(n)`** and vanishing locus
at the center: `killingForm ℝ g X X ≤ 0` and vanishes iff `X ∈ center ℝ g`. -/
theorem killingForm_nonpos_of_le_u {g : LieSubalgebra ℝ (Matrix n n ℂ)}
    (hg : g ≤ LieAlgebra.Unitary.u n) (X : g) :
    killingForm ℝ g X X ≤ 0 ∧
      (killingForm ℝ g X X = 0 ↔ X ∈ LieAlgebra.center ℝ g) :=
  ⟨LieAlgebra.Unitary.killingForm_self_nonpos_of_le_u hg X,
   LieAlgebra.Unitary.killingForm_self_eq_zero_iff_of_le_u hg X⟩

/-- **Strict negative definiteness of the Killing form on `su(n)` (`2 ≤ card n`)**: for every
nonzero `X : su n`, `killingForm ℝ (su n) X X < 0`. -/
theorem killingForm_neg_of_mem_su (hn : 2 ≤ Fintype.card n)
    {X : LieAlgebra.Unitary.su n} (hX : X ≠ 0) :
    killingForm ℝ (LieAlgebra.Unitary.su n) X X < 0 := by
  have hnonpos := LieAlgebra.Unitary.killingForm_self_nonpos_of_le_u
    (LieAlgebra.Unitary.su_le_u n) X
  have hzero := LieAlgebra.Unitary.killingForm_self_eq_zero_iff_of_le_u
    (LieAlgebra.Unitary.su_le_u n) X
  have instSimple : LieAlgebra.IsSimple ℝ (LieAlgebra.Unitary.su n) :=
    LieAlgebra.Unitary.isSimple_su hn
  have hnot_center : X ∉ LieAlgebra.center ℝ (LieAlgebra.Unitary.su n) := by
    rw [LieAlgebra.center_eq_bot, LieSubmodule.mem_bot]
    exact hX
  exact lt_of_le_of_ne hnonpos ((hzero.not).mpr hnot_center)

private lemma trace_mul_self_of_mem_so (X : LieAlgebra.Orthogonal.so n ℝ) :
    ((X : Matrix n n ℝ) * (X : Matrix n n ℝ)).trace =
      -(∑ i : n, ∑ j : n, ((X : Matrix n n ℝ) i j) ^ 2) := by
  have hskew : (X : Matrix n n ℝ)ᵀ = -(X : Matrix n n ℝ) :=
    (LieAlgebra.Orthogonal.mem_so n ℝ (X : Matrix n n ℝ)).mp X.2
  calc
    ((X : Matrix n n ℝ) * (X : Matrix n n ℝ)).trace
        = (-((X : Matrix n n ℝ)ᵀ * (X : Matrix n n ℝ))).trace := by
          congr 1
          rw [hskew, neg_mul, neg_neg]
    _ = -((X : Matrix n n ℝ)ᵀ * (X : Matrix n n ℝ)).trace := Matrix.trace_neg _
    _ = -(∑ i : n, ∑ j : n, ((X : Matrix n n ℝ) j i) * ((X : Matrix n n ℝ) j i)) := by
          simp [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply]
    _ = -(∑ i : n, ∑ j : n, ((X : Matrix n n ℝ) i j) ^ 2) := by
          rw [Finset.sum_comm]
          simp only [sq]

/-- **Strict negative definiteness of the Killing form on `so(n)` (`3 ≤ card n`)**:
`killingForm ℝ (so n ℝ) X X = (card n - 2) * trace (X * X)` with
`trace (X * X) = - ∑ i j, (X i j)^2 < 0`, so `killingForm ℝ (so n ℝ) X X < 0` for all `X ≠ 0`. -/
theorem killingForm_neg_of_mem_so (hn : 3 ≤ Fintype.card n)
    {X : LieAlgebra.Orthogonal.so n ℝ} (hX : X ≠ 0) :
    killingForm ℝ (LieAlgebra.Orthogonal.so n ℝ) X X < 0 := by
  have h2 : IsUnit (2 : ℝ) := isUnit_iff_ne_zero.mpr two_ne_zero
  rw [PaperLib.LieAlgebra.Orthogonal.killingForm_apply_of_isUnit_two h2 X X,
    trace_mul_self_of_mem_so]
  have hcard : (0 : ℝ) < (Fintype.card n : ℝ) - 2 := by
    have : (3 : ℝ) ≤ (Fintype.card n : ℝ) := by exact_mod_cast hn
    linarith
  have hsum_pos : 0 < ∑ i : n, ∑ j : n, ((X : Matrix n n ℝ) i j) ^ 2 := by
    have hXval : (X : Matrix n n ℝ) ≠ 0 := fun h0 ↦ hX (Subtype.ext h0)
    have hex : ∃ i j : n, (X : Matrix n n ℝ) i j ≠ 0 := by
      by_contra h
      push Not at h
      exact hXval (Matrix.ext h)
    rcases hex with ⟨i₀, j₀, hij⟩
    have hsingle : 0 < ((X : Matrix n n ℝ) i₀ j₀) ^ 2 := sq_pos_of_ne_zero hij
    have hle_inner : ((X : Matrix n n ℝ) i₀ j₀) ^ 2 ≤
        ∑ j : n, ((X : Matrix n n ℝ) i₀ j) ^ 2 :=
      Finset.single_le_sum (fun j _ ↦ sq_nonneg _) (Finset.mem_univ j₀)
    have hle_outer : ∑ j : n, ((X : Matrix n n ℝ) i₀ j) ^ 2 ≤
        ∑ i : n, ∑ j : n, ((X : Matrix n n ℝ) i j) ^ 2 :=
      Finset.single_le_sum (fun i _ ↦ Finset.sum_nonneg fun j _ ↦ sq_nonneg _)
        (Finset.mem_univ i₀)
    linarith
  exact mul_neg_of_pos_of_neg hcard (neg_neg_of_pos hsum_pos)

/-- **Explicit real-part trace and Killing identities on `u(n) ⊕ i u(n)` and `su(n) ⊕ i su(n)`**:
(1) for `X ∈ u(n)` and `Y ∈ u(n)`, `(Matrix.trace (X * X)).re = -traceBilinForm n X X` and
`(Matrix.trace ((I • Y) * (I • Y))).re = traceBilinForm n Y Y`;
(2) on `sl_n(ℂ)` for `X ∈ su(n)`,
`(killingForm ℂ (sl n ℂ) (suToSl n X) (suToSl n X)).re = -2 * |n| * traceBilinForm n X X` and
`(killingForm ℂ (sl n ℂ) (I • suToSl n X) (I • suToSl n X)).re = 2 * |n| * traceBilinForm n X X`.
See `PaperLib.Geometry.LieExpInterop.traceBilinForm_cartan_signs` for the resulting `≤ 0` and
`0 ≤` sign inequalities via `LieAlgebra.Unitary.traceBilinForm_self_nonneg`. -/
theorem traceBilinForm_nonneg_neg_cartan :
    (∀ X : LieAlgebra.Unitary.u n,
      (Matrix.trace ((X : Matrix n n ℂ) * (X : Matrix n n ℂ))).re =
        -LieAlgebra.Unitary.traceBilinForm n (X : Matrix n n ℂ) (X : Matrix n n ℂ)) ∧
      (∀ Y : LieAlgebra.Unitary.u n,
        (Matrix.trace ((Complex.I • (Y : Matrix n n ℂ)) *
          (Complex.I • (Y : Matrix n n ℂ)))).re =
          LieAlgebra.Unitary.traceBilinForm n (Y : Matrix n n ℂ) (Y : Matrix n n ℂ)) ∧
      (∀ X : LieAlgebra.Unitary.su n,
        (killingForm ℂ (LieAlgebra.SpecialLinear.sl n ℂ)
          (LieAlgebra.Unitary.suToSl n X) (LieAlgebra.Unitary.suToSl n X)).re =
          -(2 * Fintype.card n *
            LieAlgebra.Unitary.traceBilinForm n (X : Matrix n n ℂ) (X : Matrix n n ℂ))) ∧
      (∀ X : LieAlgebra.Unitary.su n,
        (killingForm ℂ (LieAlgebra.SpecialLinear.sl n ℂ)
          (Complex.I • LieAlgebra.Unitary.suToSl n X)
          (Complex.I • LieAlgebra.Unitary.suToSl n X)).re =
          2 * Fintype.card n *
            LieAlgebra.Unitary.traceBilinForm n (X : Matrix n n ℂ) (X : Matrix n n ℂ)) := by
  have hre_u : ∀ X : LieAlgebra.Unitary.u n,
      (Matrix.trace ((X : Matrix n n ℂ) * (X : Matrix n n ℂ))).re =
        -LieAlgebra.Unitary.traceBilinForm n (X : Matrix n n ℂ) (X : Matrix n n ℂ) := fun X ↦ by
    rw [LieAlgebra.Unitary.traceBilinForm_apply,
      LieAlgebra.Unitary.conjTranspose_eq_neg_of_mem_u X.2, Matrix.neg_mul, Matrix.trace_neg,
      Complex.neg_re, neg_neg]
  have hre_Iu : ∀ Y : LieAlgebra.Unitary.u n,
      (Matrix.trace ((Complex.I • (Y : Matrix n n ℂ)) *
        (Complex.I • (Y : Matrix n n ℂ)))).re =
        LieAlgebra.Unitary.traceBilinForm n (Y : Matrix n n ℂ) (Y : Matrix n n ℂ) := fun Y ↦ by
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Complex.I_mul_I, neg_one_smul,
      Matrix.trace_neg, Complex.neg_re, hre_u Y, neg_neg]
  have hcard : (2 : ℂ) * (Fintype.card n : ℂ) = ((2 * (Fintype.card n : ℝ) : ℝ) : ℂ) := by
    push_cast
    ring
  refine ⟨hre_u, hre_Iu, ?_, ?_⟩
  · intro X
    rw [PaperLib.LieAlgebra.SpecialLinear.killingForm_apply, LieAlgebra.Unitary.val_suToSl, hcard,
      mul_assoc, Complex.re_ofReal_mul, hre_u ⟨X, LieAlgebra.Unitary.su_le_u n X.2⟩]
    ring
  · intro X
    rw [PaperLib.LieAlgebra.SpecialLinear.killingForm_apply]
    change (2 * (Fintype.card n : ℂ) *
      ((Complex.I • (X : Matrix n n ℂ)) * (Complex.I • (X : Matrix n n ℂ))).trace).re = _
    rw [hcard, mul_assoc, Complex.re_ofReal_mul, hre_Iu ⟨X, LieAlgebra.Unitary.su_le_u n X.2⟩]
    ring

/-- **Opposite Cartan sign inequalities for the trace and Killing forms on `su(n) ⊕ i su(n)`**:
(1) `(Matrix.trace (X * X)).re ≤ 0` on `X ∈ u(n)` and
`0 ≤ (Matrix.trace ((I • Y) * (I • Y))).re` on `Y ∈ u(n)`;
(2) on `sl_n(ℂ)`, `(killingForm ℂ (sl n ℂ) (suToSl n X) (suToSl n X)).re ≤ 0` on `X ∈ su(n)`
while `0 ≤ (killingForm ℂ (sl n ℂ) (I • suToSl n X) (I • suToSl n X)).re`. -/
theorem traceBilinForm_cartan_signs :
    (∀ X : LieAlgebra.Unitary.u n,
      (Matrix.trace ((X : Matrix n n ℂ) * (X : Matrix n n ℂ))).re ≤ 0) ∧
      (∀ Y : LieAlgebra.Unitary.u n,
        0 ≤ (Matrix.trace ((Complex.I • (Y : Matrix n n ℂ)) *
          (Complex.I • (Y : Matrix n n ℂ)))).re) ∧
      (∀ X : LieAlgebra.Unitary.su n,
        (killingForm ℂ (LieAlgebra.SpecialLinear.sl n ℂ)
          (LieAlgebra.Unitary.suToSl n X) (LieAlgebra.Unitary.suToSl n X)).re ≤ 0) ∧
      (∀ X : LieAlgebra.Unitary.su n,
        0 ≤ (killingForm ℂ (LieAlgebra.SpecialLinear.sl n ℂ)
          (Complex.I • LieAlgebra.Unitary.suToSl n X)
          (Complex.I • LieAlgebra.Unitary.suToSl n X)).re) := by
  obtain ⟨h1, h2, h3, h4⟩ := traceBilinForm_nonneg_neg_cartan (n := n)
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro X
    rw [h1 X, neg_nonpos]
    exact LieAlgebra.Unitary.traceBilinForm_self_nonneg _
  · intro Y
    rw [h2 Y]
    exact LieAlgebra.Unitary.traceBilinForm_self_nonneg _
  · intro X
    rw [h3 X, neg_nonpos]
    exact mul_nonneg (by positivity) (LieAlgebra.Unitary.traceBilinForm_self_nonneg _)
  · intro X
    rw [h4 X]
    exact mul_nonneg (by positivity) (LieAlgebra.Unitary.traceBilinForm_self_nonneg _)

end KillingCompact

/-! ### 4. Global Matrix Polar Decomposition Homeomorphism `GL_n(ℂ) ≃ₜ U(n) × Herm⁺(n)` -/

section MatrixPolar

variable (n : Type*) [Fintype n] [DecidableEq n]

open scoped Matrix.Norms.L2Operator
attribute [local instance] Matrix.l2OpNormedAlgebraReal

/-- **Global matrix polar decomposition homeomorphism**: `U(n) × Herm⁺(n) ≃ₜ GL_n(ℂ)`, sending
`(U, P)` to `U * P` and sending `A : GL_n(ℂ)` to `(Units.polarUnitary A, √(Aᴴ A))`. -/
def polarDecompHomeomorphMatrixGL :
    Matrix.unitaryGroup n ℂ × {P : Matrix n n ℂ // P.PosDef} ≃ₜ GL n ℂ where
  toFun p :=
    Unitary.toUnits p.1 * p.2.2.isUnit.unit
  invFun A :=
    (Units.polarUnitary A,
      ⟨CFC.sqrt (star (A : Matrix n n ℂ) * (A : Matrix n n ℂ)),
        Matrix.isStrictlyPositive_iff_posDef.1 (Units.isStrictlyPositive_sqrt_star_mul A)⟩)
  left_inv p := by
    have hq : 0 ≤ (p.2 : Matrix n n ℂ) := p.2.2.posSemidef.nonneg
    have hmul : (p.1 : Matrix n n ℂ) * (p.2 : Matrix n n ℂ) =
        ((Unitary.toUnits p.1 * p.2.2.isUnit.unit : GL n ℂ) : Matrix n n ℂ) := rfl
    exact Prod.ext
      (Units.polarUnitary_eq_of_mul_eq' (Unitary.toUnits p.1 * p.2.2.isUnit.unit) hq hmul)
      (Subtype.ext (Units.sqrt_star_mul_eq_of_mul_eq (Unitary.toUnits p.1 * p.2.2.isUnit.unit)
        hq hmul))
  right_inv A := by
    apply Units.ext
    exact Units.polarUnitary_mul_sqrt_star_mul A
  continuous_toFun := by
    refine (Units.isOpenEmbedding_val (R := Matrix n n ℂ)).isEmbedding.continuous_iff.2 ?_
    change Continuous (fun p : Matrix.unitaryGroup n ℂ × {P : Matrix n n ℂ // P.PosDef} ↦
      (p.1 : Matrix n n ℂ) * (p.2 : Matrix n n ℂ))
    exact (continuous_subtype_val.comp continuous_fst).mul
      (continuous_subtype_val.comp continuous_snd)
  continuous_invFun := by
    refine Continuous.prodMk ?_ (Continuous.subtype_mk ?_ _)
    · exact Units.continuous_polarUnitary (A := Matrix n n ℂ)
    · have hsq : Continuous (fun A : GL n ℂ ↦ star (A : Matrix n n ℂ) * (A : Matrix n n ℂ)) :=
        ((starL' ℝ : Matrix n n ℂ ≃L[ℝ] Matrix n n ℂ).continuous.comp
          Units.continuous_val).mul Units.continuous_val
      refine (Matrix.contDiffOn_sqrt (n := n) (𝕜 := ℂ) (k := 0)).continuousOn.comp_continuous
        hsq fun A ↦ ?_
      exact Matrix.isStrictlyPositive_iff_posDef.1 (Units.isStrictlyPositive_star_mul A)

/-- Evaluation of `PaperLib.Geometry.LieExpInterop.polarDecompHomeomorphMatrixGL` as
`(U, P) ↦ U * P`. -/
@[simp]
theorem polarDecompHomeomorphMatrixGL_apply
    (p : Matrix.unitaryGroup n ℂ × {P : Matrix n n ℂ // P.PosDef}) :
    (polarDecompHomeomorphMatrixGL n p : Matrix n n ℂ) =
      (p.1 : Matrix n n ℂ) * (p.2 : Matrix n n ℂ) :=
  (rfl)

/-- The unitary coordinate of `(polarDecompHomeomorphMatrixGL n).symm A` is
`Units.polarUnitary A`. -/
@[simp]
theorem polarDecompHomeomorphMatrixGL_symm_apply_fst (A : GL n ℂ) :
    ((polarDecompHomeomorphMatrixGL n).symm A).1 = Units.polarUnitary A :=
  (rfl)

/-- The positive-definite matrix coordinate of `(polarDecompHomeomorphMatrixGL n).symm A` is
`CFC.sqrt (star (A : Matrix n n ℂ) * (A : Matrix n n ℂ))`. -/
@[simp]
theorem coe_polarDecompHomeomorphMatrixGL_symm_apply_snd (A : GL n ℂ) :
    (((polarDecompHomeomorphMatrixGL n).symm A).2 : Matrix n n ℂ) =
      CFC.sqrt (star (A : Matrix n n ℂ) * (A : Matrix n n ℂ)) :=
  (rfl)

/-- Coordinate characterization of `(polarDecompHomeomorphMatrixGL n).symm A`. -/
theorem polarDecompHomeomorphMatrixGL_symm_apply (A : GL n ℂ) :
    ((polarDecompHomeomorphMatrixGL n).symm A).1 = Units.polarUnitary A ∧
      (((polarDecompHomeomorphMatrixGL n).symm A).2 : Matrix n n ℂ) =
        CFC.sqrt (star (A : Matrix n n ℂ) * (A : Matrix n n ℂ)) :=
  ⟨rfl, rfl⟩

end MatrixPolar

/-! ### 5. Concrete Non-Degenerate Sanity Example on `su(2)`, `so(3)`, and `GL_2(ℂ)` -/

section Witness

-- Non-degenerate classical Cartan, Killing, and Polar sanity check on `Fin 2` and `Fin 3`.
example :
    ∃ (Xsu : LieAlgebra.Unitary.su (Fin 2)) (Xso : LieAlgebra.Orthogonal.so (Fin 3) ℝ)
      (P : Matrix (Fin 2) (Fin 2) ℂ),
      Xsu ≠ 0 ∧ Xso ≠ 0 ∧ P ≠ 1 ∧
      killingForm ℝ (LieAlgebra.Unitary.su (Fin 2)) Xsu Xsu < 0 ∧
      0 < (killingForm ℂ (LieAlgebra.SpecialLinear.sl (Fin 2) ℂ)
        (Complex.I • LieAlgebra.Unitary.suToSl (Fin 2) Xsu)
        (Complex.I • LieAlgebra.Unitary.suToSl (Fin 2) Xsu)).re ∧
      killingForm ℝ (LieAlgebra.Orthogonal.so (Fin 3) ℝ) Xso Xso < 0 ∧
      P.PosDef := by
  let Xsu : LieAlgebra.Unitary.su (Fin 2) :=
    ⟨LieAlgebra.Unitary.diagI, LieAlgebra.Unitary.diagI_mem_su⟩
  let Xso : LieAlgebra.Orthogonal.so (Fin 3) ℝ :=
    PaperLib.LieAlgebra.Orthogonal.skewSingle (0 : Fin 3) 1
  let P : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![2, 1]
  have hsu_ne : Xsu ≠ 0 := fun h ↦
    LieAlgebra.Unitary.diagI_ne_zero (congrArg Subtype.val h)
  have hso_ne : Xso ≠ 0 := by
    intro h
    have h01 := congrFun (congrFun (congrArg Subtype.val h) 0) 1
    simp [Xso, PaperLib.LieAlgebra.Orthogonal.skewSingle_apply] at h01
  have hP_ne : P ≠ 1 := by
    intro h
    have h00 := congrFun (congrFun h 0) 0
    simp [P] at h00
  refine ⟨Xsu, Xso, P, hsu_ne, hso_ne, hP_ne,
    killingForm_neg_of_mem_su (n := Fin 2) (by decide) hsu_ne, ?_,
    killingForm_neg_of_mem_so (n := Fin 3) (by decide) hso_ne, ?_⟩
  · rw [(traceBilinForm_nonneg_neg_cartan (n := Fin 2)).2.2.2 Xsu]
    have hpos : 0 < LieAlgebra.Unitary.traceBilinForm (Fin 2)
        (Xsu : Matrix (Fin 2) (Fin 2) ℂ) (Xsu : Matrix (Fin 2) (Fin 2) ℂ) := by
      rw [LieAlgebra.Unitary.traceBilinForm_self_eq_sum_normSq]
      simp [Xsu, LieAlgebra.Unitary.diagI_apply, Fin.sum_univ_two]
    have hcard : (0 : ℝ) < 2 * (Fintype.card (Fin 2) : ℝ) := by norm_num
    exact mul_pos hcard hpos
  · exact Matrix.PosDef.diagonal (fun i ↦ by fin_cases i <;> norm_num)

end Witness

end PaperLib.Geometry.LieExpInterop
