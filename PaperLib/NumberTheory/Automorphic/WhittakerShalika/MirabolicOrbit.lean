/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Data.Fin.VecNotation
public import Mathlib.GroupTheory.GroupAction.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.LinearAlgebra.Matrix.Notation

/-!
# Dual Row-Vector Action, Mirabolic Stabilizers, and Two-Orbit Decomposition

Establishes the linear-algebraic and group-theoretic orbit-stabilizer foundations of the
Shalika–Piatetski-Shapiro Whittaker expansion over general commutative rings and arbitrary fields:

1. **Dual Row-Vector Action & Bilinear Duality**: Right row-vector multiplication
   `charVecAction ξ γ = Matrix.vecMul ξ γ.val` of $\mathrm{GL}_n(R)$ on $R^n$, $R$-linear
   automorphism bundling `charVecActionLinearEquiv`, exact dot-product duality
   `dotProduct ξ (γ.val.mulVec v) = dotProduct (charVecAction ξ γ) v`, and the contragredient left
   $\mathrm{GL}_n(R)$-space `CharSpace n R` (`γ • x = x γ⁻¹`) connecting left orbit-stabilizer
   theory with right cosets.
2. **Mirabolic Bottom-Row Stabilizer $P_{m+1}(R)$**: The standard generic vector
   `stdGenericVec m R = (0, …, 0, 1)`, bottom-row extraction
   `charVecAction_stdGenericVec_eq_lastRow`, the mirabolic subgroup `stdGenericStabilizer m R` and
   its bottom-row characterization `mem_stdGenericStabilizer_iff`, upper-right unipotent shears
   `mirabolicUpperShear`, and the injective Levi block homomorphism
   `glSubblockToMirabolic : GL_m(R) →* stdGenericStabilizer m R`.
3. **Shalika–Piatetski-Shapiro Two-Orbit Theorem & Mirabolic Right Cosets**: Explicit lower-bordered
   matrices `bottomRowGL` and permutation matrices `permGL`, constructive transitivity
   `exists_gl_charVecAction_stdGenericVec_eq` on all nonzero vectors $\xi \in F^{m+1} \setminus
   \{0\}$ over any field $F$, the disjoint two-orbit partition of $F^{m+1}$ into $\{0\}$ and
   `charVecOrbit (stdGenericVec m F)`, and the right-$\mathrm{GL}_{m+1}(F)$-equivariant bijection
   `mirabolicRightCosetEquivNonzeroVec` between $P_{m+1}(F) \backslash \mathrm{GL}_{m+1}(F)$ and
   $\{\xi \in F^{m+1} \mid \xi \neq 0\}$.

## Main declarations

* Dual row-vector action and contragredient space: `charVecAction`, `charVecAction_one`,
  `charVecAction_mul`, `charVecAction_zero`, `charVecAction_eq_zero_iff`,
  `dotProduct_mulVec_eq_charVecAction`, `charVecActionLinearEquiv`, `CharSpace`,
  `mem_stabilizer_charSpace_iff`, `mem_orbit_charSpace_iff`.
* Mirabolic subgroup and generators: `stdGenericVec`, `charVecAction_stdGenericVec_eq_lastRow`,
  `stdGenericStabilizer`, `mem_stdGenericStabilizer_iff`, `mirabolicUpperShear`,
  `mirabolicUpperShear_mem_stdGenericStabilizer`, `glSubblockToMirabolic`,
  `glSubblockToMirabolic_injective`.
* Constructive transitivity, two-orbit partition, and right-coset equivalence: `bottomRowGL`,
  `permGL`, `glOfCoordUnit`, `exists_gl_charVecAction_stdGenericVec_eq`, `glOfNonzeroVec`,
  `charVecOrbit`, `charVecOrbit_stdGenericVec_eq_compl_zero`, `charVecOrbit_dichotomy`,
  `univ_eq_zero_union_charVecOrbit_stdGenericVec`, `MirabolicRightCoset`,
  `mirabolicRightCosetEquivNonzeroVec`, `mirabolicRightCosetEquivNonzeroVec_mul`.

## References

* J. A. Shalika, *The multiplicity one theorem for $\mathrm{GL}_n$*, Ann. of Math. (2) **100**
  (1974), 171–193.
* I. I. Piatetski-Shapiro, *Multiplicity one theorems*, in *Automorphic Forms, Representations and
  $L$-Functions*, Proc. Sympos. Pure Math. **33**, Part 1, Amer. Math. Soc., 1979, pp. 209–212.
-/

public section

open scoped BigOperators

namespace PaperLib.Automorphic.CharacterOrbit

/-! ### Section 1: Dual Row-Vector Action of $\mathrm{GL}_n(R)$ and Bilinear Duality -/

section DualRowAction

variable {n : ℕ} {R : Type*} [CommRing R]

/-- Right row-vector multiplication $(\xi, \gamma) \mapsto \xi \gamma$ of $\mathrm{GL}_n(R)$ on
$R^n$. -/
@[expose] def charVecAction (ξ : Fin n → R) (γ : Matrix.GeneralLinearGroup (Fin n) R) : Fin n → R :=
  Matrix.vecMul ξ γ.val

/-- Definitional unfolding of `charVecAction`. -/
theorem charVecAction_def (ξ : Fin n → R) (γ : Matrix.GeneralLinearGroup (Fin n) R) :
    charVecAction ξ γ = Matrix.vecMul ξ γ.val := rfl

/-- Coordinatewise expansion of `charVecAction`. -/
theorem charVecAction_apply (ξ : Fin n → R) (γ : Matrix.GeneralLinearGroup (Fin n) R)
    (j : Fin n) : charVecAction ξ γ j = ∑ i : Fin n, ξ i * γ.val i j := rfl

/-- Right identity law for `charVecAction`. -/
@[simp, grind =]
theorem charVecAction_one (ξ : Fin n → R) :
    charVecAction ξ (1 : Matrix.GeneralLinearGroup (Fin n) R) = ξ := by
  rw [charVecAction_def]
  exact Matrix.vecMul_one ξ

/-- Right associativity law $\xi (\gamma_1 \gamma_2) = (\xi \gamma_1) \gamma_2$ for
`charVecAction`. -/
@[simp, grind =]
theorem charVecAction_mul (ξ : Fin n → R) (γ₁ γ₂ : Matrix.GeneralLinearGroup (Fin n) R) :
    charVecAction ξ (γ₁ * γ₂) = charVecAction (charVecAction ξ γ₁) γ₂ := by
  rw [charVecAction_def, charVecAction_def, charVecAction_def]
  exact (Matrix.vecMul_vecMul ξ γ₁.val γ₂.val).symm

/-- `charVecAction` preserves the zero row vector. -/
@[simp, grind =]
theorem charVecAction_zero (γ : Matrix.GeneralLinearGroup (Fin n) R) :
    charVecAction (0 : Fin n → R) γ = 0 := by
  rw [charVecAction_def]
  exact Matrix.zero_vecMul γ.val

/-- Right cancellation of `γ` against `γ⁻¹` in `charVecAction`. -/
@[simp, grind =]
theorem charVecAction_mul_inv (ξ : Fin n → R) (γ : Matrix.GeneralLinearGroup (Fin n) R) :
    charVecAction (charVecAction ξ γ) γ⁻¹ = ξ := by
  rw [← charVecAction_mul, mul_inv_cancel, charVecAction_one]

/-- Left cancellation of `γ⁻¹` against `γ` in `charVecAction`. -/
@[simp, grind =]
theorem charVecAction_inv_mul (ξ : Fin n → R) (γ : Matrix.GeneralLinearGroup (Fin n) R) :
    charVecAction (charVecAction ξ γ⁻¹) γ = ξ := by
  rw [← charVecAction_mul, inv_mul_cancel, charVecAction_one]

/-- Additivity of `charVecAction` in the row-vector argument. -/
theorem charVecAction_add (ξ₁ ξ₂ : Fin n → R) (γ : Matrix.GeneralLinearGroup (Fin n) R) :
    charVecAction (ξ₁ + ξ₂) γ = charVecAction ξ₁ γ + charVecAction ξ₂ γ := by
  rw [charVecAction_def, charVecAction_def, charVecAction_def]
  exact Matrix.add_vecMul γ.val ξ₁ ξ₂

/-- Negation equivariance of `charVecAction` in the row-vector argument. -/
theorem charVecAction_neg (ξ : Fin n → R) (γ : Matrix.GeneralLinearGroup (Fin n) R) :
    charVecAction (-ξ) γ = -charVecAction ξ γ := by
  rw [charVecAction_def, charVecAction_def]
  exact Matrix.neg_vecMul ξ γ.val

/-- Subtraction equivariance of `charVecAction` in the row-vector argument. -/
theorem charVecAction_sub (ξ₁ ξ₂ : Fin n → R) (γ : Matrix.GeneralLinearGroup (Fin n) R) :
    charVecAction (ξ₁ - ξ₂) γ = charVecAction ξ₁ γ - charVecAction ξ₂ γ := by
  rw [sub_eq_add_neg, charVecAction_add, charVecAction_neg, sub_eq_add_neg]

/-- Scalar-multiplication equivariance of `charVecAction` in the row-vector argument. -/
theorem charVecAction_smul (c : R) (ξ : Fin n → R) (γ : Matrix.GeneralLinearGroup (Fin n) R) :
    charVecAction (c • ξ) γ = c • charVecAction ξ γ := by
  rw [charVecAction_def, charVecAction_def]
  exact Matrix.smul_vecMul c ξ γ.val

/-- Inversion adjunction for `charVecAction`: $\xi \gamma = \eta \iff \xi = \eta \gamma^{-1}$. -/
theorem charVecAction_eq_iff_eq_inv (ξ η : Fin n → R) (γ : Matrix.GeneralLinearGroup (Fin n) R) :
    charVecAction ξ γ = η ↔ ξ = charVecAction η γ⁻¹ := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rw [← h, charVecAction_mul_inv]
  · rw [h, charVecAction_inv_mul]

/-- Exact zero-vector characterization for `charVecAction` using invertibility of `γ`. -/
@[simp, grind =]
theorem charVecAction_eq_zero_iff (ξ : Fin n → R) (γ : Matrix.GeneralLinearGroup (Fin n) R) :
    charVecAction ξ γ = 0 ↔ ξ = 0 := by
  rw [charVecAction_eq_iff_eq_inv, charVecAction_zero]

/-- Nonvanishing invariance under `charVecAction`. -/
theorem charVecAction_ne_zero_iff (ξ : Fin n → R) (γ : Matrix.GeneralLinearGroup (Fin n) R) :
    charVecAction ξ γ ≠ 0 ↔ ξ ≠ 0 :=
  not_congr (charVecAction_eq_zero_iff ξ γ)

/-- For every $\gamma \in \mathrm{GL}_n(R)$, `ξ ↦ charVecAction ξ γ` is injective. -/
theorem charVecAction_injective (γ : Matrix.GeneralLinearGroup (Fin n) R) :
    Function.Injective fun ξ : Fin n → R ↦ charVecAction ξ γ := fun ξ₁ ξ₂ h ↦ by
  simpa only [charVecAction_mul_inv] using congrArg (fun η ↦ charVecAction η γ⁻¹) h

/-- For every $\gamma \in \mathrm{GL}_n(R)$, `ξ ↦ charVecAction ξ γ` is surjective. -/
theorem charVecAction_surjective (γ : Matrix.GeneralLinearGroup (Fin n) R) :
    Function.Surjective fun ξ : Fin n → R ↦ charVecAction ξ γ :=
  fun η ↦ ⟨charVecAction η γ⁻¹, charVecAction_inv_mul η γ⟩

/-- For every $\gamma \in \mathrm{GL}_n(R)$, `ξ ↦ charVecAction ξ γ` is bijective. -/
theorem charVecAction_bijective (γ : Matrix.GeneralLinearGroup (Fin n) R) :
    Function.Bijective fun ξ : Fin n → R ↦ charVecAction ξ γ :=
  ⟨charVecAction_injective γ, charVecAction_surjective γ⟩

/-- Exact dot-product duality pairing row multiplication `charVecAction` against column
multiplication `Matrix.mulVec`: $\langle \xi, \gamma v \rangle = \langle \xi \gamma, v \rangle$. -/
theorem dotProduct_mulVec_eq_charVecAction (ξ v : Fin n → R)
    (γ : Matrix.GeneralLinearGroup (Fin n) R) :
    dotProduct ξ (γ.val.mulVec v) = dotProduct (charVecAction ξ γ) v := by
  rw [charVecAction_def]
  exact Matrix.dotProduct_mulVec ξ γ.val v

/-- Contragredient invariance of the standard bilinear dot product:
$\langle \xi \gamma^{-1}, \gamma v \rangle = \langle \xi, v \rangle$. -/
theorem dotProduct_charVecAction_inv_mulVec (ξ v : Fin n → R)
    (γ : Matrix.GeneralLinearGroup (Fin n) R) :
    dotProduct (charVecAction ξ γ⁻¹) (γ.val.mulVec v) = dotProduct ξ v := by
  rw [dotProduct_mulVec_eq_charVecAction, charVecAction_inv_mul]

/-- The $R$-linear automorphism of $R^n$ induced by right multiplication by
$\gamma \in \mathrm{GL}_n(R)$. -/
@[expose] def charVecActionLinearEquiv (γ : Matrix.GeneralLinearGroup (Fin n) R) :
    (Fin n → R) ≃ₗ[R] (Fin n → R) where
  toFun ξ := charVecAction ξ γ
  map_add' ξ₁ ξ₂ := charVecAction_add ξ₁ ξ₂ γ
  map_smul' c ξ := charVecAction_smul c ξ γ
  invFun ξ := charVecAction ξ γ⁻¹
  left_inv ξ := charVecAction_mul_inv ξ γ
  right_inv ξ := charVecAction_inv_mul ξ γ

/-- Definitional unfolding of `charVecActionLinearEquiv`. -/
theorem charVecActionLinearEquiv_def (γ : Matrix.GeneralLinearGroup (Fin n) R) :
    charVecActionLinearEquiv γ =
      { toFun := fun ξ ↦ charVecAction ξ γ
        map_add' := fun ξ₁ ξ₂ ↦ charVecAction_add ξ₁ ξ₂ γ
        map_smul' := fun c ξ ↦ charVecAction_smul c ξ γ
        invFun := fun ξ ↦ charVecAction ξ γ⁻¹
        left_inv := fun ξ ↦ charVecAction_mul_inv ξ γ
        right_inv := fun ξ ↦ charVecAction_inv_mul ξ γ } := rfl

@[simp, grind =]
theorem charVecActionLinearEquiv_apply (γ : Matrix.GeneralLinearGroup (Fin n) R)
    (ξ : Fin n → R) : charVecActionLinearEquiv γ ξ = charVecAction ξ γ := rfl

@[simp, grind =]
theorem charVecActionLinearEquiv_symm_apply (γ : Matrix.GeneralLinearGroup (Fin n) R)
    (ξ : Fin n → R) : (charVecActionLinearEquiv γ).symm ξ = charVecAction ξ γ⁻¹ := rfl

/-- `charVecActionLinearEquiv` sends the identity matrix to `LinearEquiv.refl`. -/
theorem charVecActionLinearEquiv_one :
    charVecActionLinearEquiv (1 : Matrix.GeneralLinearGroup (Fin n) R) =
      LinearEquiv.refl R (Fin n → R) := by
  ext ξ j
  simp only [charVecActionLinearEquiv_apply, charVecAction_one, LinearEquiv.refl_apply]

/-- `charVecActionLinearEquiv` sends products in $\mathrm{GL}_n(R)$ to `LinearEquiv.trans`. -/
theorem charVecActionLinearEquiv_mul (γ₁ γ₂ : Matrix.GeneralLinearGroup (Fin n) R) :
    charVecActionLinearEquiv (γ₁ * γ₂) =
      (charVecActionLinearEquiv γ₁).trans (charVecActionLinearEquiv γ₂) := by
  ext ξ j
  simp only [charVecActionLinearEquiv_apply, charVecAction_mul, LinearEquiv.trans_apply]

end DualRowAction

/-! ### Contragredient Left $\mathrm{GL}_n(R)$-Action Space `CharSpace` -/

/-- Type wrapper equipping row vectors `Fin n → R` with the left contragredient action
$\gamma \cdot x := x \gamma^{-1}$ of $\mathrm{GL}_n(R)$ without colliding with column-vector
instances on `Fin n → R`. -/
@[ext]
structure CharSpace (n : ℕ) (R : Type*) where
  /-- Underlying row vector in `Fin n → R`. -/
  toVec : Fin n → R

section CharSpaceInstances

variable {n : ℕ} {R : Type*} [CommRing R]

/-- Zero element of `CharSpace n R`. -/
instance instZeroCharSpace : Zero (CharSpace n R) where
  zero := ⟨0⟩

/-- Left contragredient scalar action $\gamma \cdot x := \langle \mathrm{charVecAction}\ x\
\gamma^{-1} \rangle$ of $\mathrm{GL}_n(R)$ on `CharSpace n R`. -/
instance instSMulCharSpace : SMul (Matrix.GeneralLinearGroup (Fin n) R) (CharSpace n R) where
  smul γ x := ⟨charVecAction x.toVec γ⁻¹⟩

@[simp, grind =]
theorem CharSpace.zero_toVec : (0 : CharSpace n R).toVec = 0 := rfl

@[simp, grind =]
theorem CharSpace.smul_toVec (γ : Matrix.GeneralLinearGroup (Fin n) R) (x : CharSpace n R) :
    (γ • x).toVec = charVecAction x.toVec γ⁻¹ := rfl

/-- Left `MulAction` of $\mathrm{GL}_n(R)$ on `CharSpace n R` via contragredient row
multiplication. -/
instance instMulActionCharSpace :
    MulAction (Matrix.GeneralLinearGroup (Fin n) R) (CharSpace n R) where
  one_smul x := CharSpace.ext (by rw [CharSpace.smul_toVec, inv_one, charVecAction_one])
  mul_smul γ₁ γ₂ x := CharSpace.ext (by
    rw [CharSpace.smul_toVec, CharSpace.smul_toVec, CharSpace.smul_toVec, mul_inv_rev,
      charVecAction_mul])

/-- Canonical bijection between `CharSpace n R` and `Fin n → R`. -/
@[expose] def CharSpace.equivVec (n : ℕ) (R : Type*) : CharSpace n R ≃ (Fin n → R) where
  toFun := CharSpace.toVec
  invFun := CharSpace.mk
  left_inv _ := rfl
  right_inv _ := rfl

/-- Definitional unfolding of `CharSpace.equivVec`. -/
theorem CharSpace.equivVec_def (n : ℕ) (R : Type*) :
    CharSpace.equivVec n R =
      { toFun := CharSpace.toVec
        invFun := CharSpace.mk
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl } := rfl

/-- `CharSpace.equivVec` intertwines $\gamma \cdot x$ with `charVecAction · γ⁻¹`. -/
theorem CharSpace.equivVec_smul (γ : Matrix.GeneralLinearGroup (Fin n) R) (x : CharSpace n R) :
    CharSpace.equivVec n R (γ • x) = charVecAction (CharSpace.equivVec n R x) γ⁻¹ := rfl

/-- Inverse intertwining formula for `CharSpace.equivVec`. -/
theorem CharSpace.equivVec_symm_charVecAction (γ : Matrix.GeneralLinearGroup (Fin n) R)
    (ξ : Fin n → R) :
    (CharSpace.equivVec n R).symm (charVecAction ξ γ) =
      γ⁻¹ • (CharSpace.equivVec n R).symm ξ := by
  refine CharSpace.ext ?_
  rw [CharSpace.smul_toVec, inv_inv]
  rfl

/-- Left-action stabilizer membership in `CharSpace n R` agrees identically with right-action
invariance `charVecAction x.toVec γ = x.toVec`. -/
theorem mem_stabilizer_charSpace_iff (γ : Matrix.GeneralLinearGroup (Fin n) R)
    (x : CharSpace n R) :
    γ ∈ MulAction.stabilizer (Matrix.GeneralLinearGroup (Fin n) R) x ↔
      charVecAction x.toVec γ = x.toVec := by
  rw [MulAction.mem_stabilizer_iff, CharSpace.ext_iff, CharSpace.smul_toVec]
  exact ⟨fun h ↦ (charVecAction_eq_iff_eq_inv x.toVec x.toVec γ).mpr h.symm,
    fun h ↦ ((charVecAction_eq_iff_eq_inv x.toVec x.toVec γ).mp h).symm⟩

/-- Left-action orbit membership in `CharSpace n R` agrees with right-action reachability via
inversion $\gamma \mapsto \gamma^{-1}$. -/
theorem mem_orbit_charSpace_iff (x y : CharSpace n R) :
    y ∈ MulAction.orbit (Matrix.GeneralLinearGroup (Fin n) R) x ↔
      ∃ γ : Matrix.GeneralLinearGroup (Fin n) R, charVecAction x.toVec γ = y.toVec := by
  rw [MulAction.mem_orbit_iff]
  refine ⟨fun ⟨γ, hγ⟩ ↦ ⟨γ⁻¹, ?_⟩, fun ⟨γ, hγ⟩ ↦ ⟨γ⁻¹, ?_⟩⟩
  · simpa only [CharSpace.smul_toVec] using congrArg CharSpace.toVec hγ
  · refine CharSpace.ext ?_
    simpa only [CharSpace.smul_toVec, inv_inv] using hγ

end CharSpaceInstances

/-! ### Section 2: Mirabolic Stabilizer and Shalika–Piatetski-Shapiro Two-Orbit Decomposition -/

section MirabolicSemiring

/-- The standard generic row vector $e_{m+1} = (0, \dots, 0, 1) \in R^{m+1}$. -/
@[expose] def stdGenericVec (m : ℕ) (R : Type*) [Semiring R] : Fin (m + 1) → R :=
  Pi.single (Fin.last m) 1

/-- Definitional unfolding of `stdGenericVec`. -/
theorem stdGenericVec_def (m : ℕ) (R : Type*) [Semiring R] :
    stdGenericVec m R = Pi.single (Fin.last m) 1 := rfl

@[simp, grind =]
theorem stdGenericVec_last (m : ℕ) (R : Type*) [Semiring R] :
    stdGenericVec m R (Fin.last m) = 1 := by
  rw [stdGenericVec_def, Pi.single_eq_same]

@[simp, grind =]
theorem stdGenericVec_castSucc (m : ℕ) (R : Type*) [Semiring R] (i : Fin m) :
    stdGenericVec m R i.castSucc = 0 := by
  rw [stdGenericVec_def]
  exact Pi.single_eq_of_ne (Fin.castSucc_ne_last i) 1

/-- Explicit coordinate formula for `stdGenericVec m R`. -/
theorem stdGenericVec_apply (m : ℕ) (R : Type*) [Semiring R] (j : Fin (m + 1)) :
    stdGenericVec m R j = if j = Fin.last m then 1 else 0 := by
  rw [stdGenericVec_def, Pi.single_apply]

/-- Over any nontrivial semiring $R$, `stdGenericVec m R` is nonzero. -/
theorem stdGenericVec_ne_zero (m : ℕ) (R : Type*) [Semiring R] [Nontrivial R] :
    stdGenericVec m R ≠ 0 := by
  intro h
  have h1 : stdGenericVec m R (Fin.last m) = 0 := congrFun h (Fin.last m)
  rw [stdGenericVec_last] at h1
  exact one_ne_zero h1

end MirabolicSemiring

section MirabolicCommRing

variable {m : ℕ} {R : Type*} [CommRing R]

/-- Right multiplication of `stdGenericVec m R` by $\gamma \in \mathrm{GL}_{m+1}(R)$ extracts the
bottom row `γ.val (Fin.last m)`. -/
@[simp, grind =]
theorem charVecAction_stdGenericVec_eq_lastRow
    (γ : Matrix.GeneralLinearGroup (Fin (m + 1)) R) :
    charVecAction (stdGenericVec m R) γ = γ.val (Fin.last m) := by
  ext j
  rw [charVecAction_apply, Finset.sum_eq_single (Fin.last m)]
  · rw [stdGenericVec_last, one_mul]
  · intro i _ hi
    rw [stdGenericVec_apply]
    simp only [hi, ↓reduceIte, zero_mul]
  · intro hnot
    exact absurd (Finset.mem_univ (Fin.last m)) hnot

end MirabolicCommRing

/-- The mirabolic stabilizer subgroup $P_{m+1}(R) \le \mathrm{GL}_{m+1}(R)$ fixing
`stdGenericVec m R` under `charVecAction`. -/
@[expose] def stdGenericStabilizer (m : ℕ) (R : Type*) [CommRing R] :
    Subgroup (Matrix.GeneralLinearGroup (Fin (m + 1)) R) where
  carrier := {γ | charVecAction (stdGenericVec m R) γ = stdGenericVec m R}
  one_mem' := charVecAction_one (stdGenericVec m R)
  mul_mem' {γ₁ γ₂} h₁ h₂ := by
    change charVecAction (stdGenericVec m R) (γ₁ * γ₂) = stdGenericVec m R
    rw [charVecAction_mul, h₁, h₂]
  inv_mem' {γ} h := by
    change charVecAction (stdGenericVec m R) γ⁻¹ = stdGenericVec m R
    exact ((charVecAction_eq_iff_eq_inv (stdGenericVec m R) (stdGenericVec m R) γ).mp h).symm

/-- Definitional unfolding of `stdGenericStabilizer`. -/
theorem stdGenericStabilizer_def (m : ℕ) (R : Type*) [CommRing R] :
    (stdGenericStabilizer m R : Set (Matrix.GeneralLinearGroup (Fin (m + 1)) R)) =
      {γ | charVecAction (stdGenericVec m R) γ = stdGenericVec m R} := rfl

/-- Agreement between `stdGenericStabilizer m R` and the left contragredient `MulAction.stabilizer`
of `⟨stdGenericVec m R⟩` in `CharSpace (m + 1) R`. -/
theorem stdGenericStabilizer_eq_mulActionStabilizer (m : ℕ) (R : Type*) [CommRing R] :
    stdGenericStabilizer m R =
      MulAction.stabilizer (Matrix.GeneralLinearGroup (Fin (m + 1)) R)
        (⟨stdGenericVec m R⟩ : CharSpace (m + 1) R) :=
  SetLike.ext fun γ ↦ (mem_stabilizer_charSpace_iff γ ⟨stdGenericVec m R⟩).symm

section MirabolicStabilizerLemmas

variable {m : ℕ} {R : Type*} [CommRing R]

/-- Stabilizer characterization via `charVecAction`. -/
theorem mem_stdGenericStabilizer_iff_charVecAction
    (γ : Matrix.GeneralLinearGroup (Fin (m + 1)) R) :
    γ ∈ stdGenericStabilizer m R ↔
      charVecAction (stdGenericVec m R) γ = stdGenericVec m R := Iff.rfl

/-- Exact mirabolic bottom-row characterization of `stdGenericStabilizer m R`:
$\gamma \in P_{m+1}(R)$ if and only if the last row of $\gamma$ equals $(0, \dots, 0, 1)$. -/
theorem mem_stdGenericStabilizer_iff
    (γ : Matrix.GeneralLinearGroup (Fin (m + 1)) R) :
    γ ∈ stdGenericStabilizer m R ↔
      ∀ j : Fin (m + 1), γ.val (Fin.last m) j = if j = Fin.last m then 1 else 0 := by
  rw [mem_stdGenericStabilizer_iff_charVecAction, charVecAction_stdGenericVec_eq_lastRow,
    funext_iff]
  exact forall_congr' fun j ↦ by rw [stdGenericVec_apply]

/-- Upper-right unipotent matrix $I_{m+1} + x E_{i, m+1}$ in the unipotent radical of
$P_{m+1}(R)$. -/
@[expose] def mirabolicUpperShearMatrix (m : ℕ) (i : Fin m) (x : R) :
    Matrix (Fin (m + 1)) (Fin (m + 1)) R :=
  1 + Matrix.of fun r c ↦ if r = i.castSucc ∧ c = Fin.last m then x else 0

/-- Definitional unfolding of `mirabolicUpperShearMatrix`. -/
theorem mirabolicUpperShearMatrix_def (m : ℕ) (i : Fin m) (x : R) :
    mirabolicUpperShearMatrix m i x =
      1 + Matrix.of fun r c ↦ if r = i.castSucc ∧ c = Fin.last m then x else 0 := rfl

/-- Additivity of upper-right unipotent matrices:
$(I + x E_{i, m+1})(I + y E_{i, m+1}) = I + (x + y) E_{i, m+1}$. -/
theorem mirabolicUpperShearMatrix_mul (m : ℕ) (i : Fin m) (x y : R) :
    mirabolicUpperShearMatrix m i x * mirabolicUpperShearMatrix m i y =
      mirabolicUpperShearMatrix m i (x + y) := by
  rw [mirabolicUpperShearMatrix_def, mirabolicUpperShearMatrix_def, mirabolicUpperShearMatrix_def]
  have hnil : (Matrix.of fun r c : Fin (m + 1) ↦
        if r = i.castSucc ∧ c = Fin.last m then x else 0) *
      (Matrix.of fun r c : Fin (m + 1) ↦
        if r = i.castSucc ∧ c = Fin.last m then y else 0) = 0 := by
    ext r c
    rw [Matrix.mul_apply, Matrix.zero_apply]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    simp only [Matrix.of_apply]
    by_cases hk : k = Fin.last m
    · subst hk
      have hne : Fin.last m ≠ i.castSucc := (Fin.castSucc_ne_last i).symm
      simp only [hne, false_and, ↓reduceIte, mul_zero]
    · simp only [hk, and_false, ↓reduceIte, zero_mul]
  rw [add_mul, mul_add, mul_add, Matrix.one_mul, Matrix.mul_one, Matrix.one_mul, hnil, add_zero,
    add_assoc]
  congr 1
  ext r c
  simp only [Matrix.add_apply, Matrix.of_apply]
  split_ifs
  · exact add_comm y x
  · exact add_zero 0

@[simp, grind =]
theorem mirabolicUpperShearMatrix_zero (m : ℕ) (i : Fin m) :
    mirabolicUpperShearMatrix m i (0 : R) = 1 := by
  ext r c
  simp only [mirabolicUpperShearMatrix_def, Matrix.add_apply, Matrix.of_apply, ite_self, add_zero]

/-- Explicit upper-right unipotent shear element in $\mathrm{GL}_{m+1}(R)$ belonging to the
mirabolic unipotent radical. -/
@[expose] def mirabolicUpperShear (m : ℕ) (i : Fin m) (x : R) :
    Matrix.GeneralLinearGroup (Fin (m + 1)) R where
  val := mirabolicUpperShearMatrix m i x
  inv := mirabolicUpperShearMatrix m i (-x)
  val_inv := by rw [mirabolicUpperShearMatrix_mul, add_neg_cancel, mirabolicUpperShearMatrix_zero]
  inv_val := by rw [mirabolicUpperShearMatrix_mul, neg_add_cancel, mirabolicUpperShearMatrix_zero]

/-- Definitional unfolding of `mirabolicUpperShear`. -/
theorem mirabolicUpperShear_def (m : ℕ) (i : Fin m) (x : R) :
    (mirabolicUpperShear m i x).val = mirabolicUpperShearMatrix m i x := rfl

@[simp, grind =]
theorem mirabolicUpperShear_zero (m : ℕ) (i : Fin m) :
    mirabolicUpperShear m i (0 : R) = 1 :=
  Units.ext (mirabolicUpperShearMatrix_zero m i)

/-- Homomorphism law for `mirabolicUpperShear` in the additive parameter $x \in R$. -/
theorem mirabolicUpperShear_add (m : ℕ) (i : Fin m) (x y : R) :
    mirabolicUpperShear m i (x + y) = mirabolicUpperShear m i x * mirabolicUpperShear m i y :=
  Units.ext (mirabolicUpperShearMatrix_mul m i x y).symm

/-- Every upper-right unipotent shear `mirabolicUpperShear m i x` lies in `stdGenericStabilizer`. -/
theorem mirabolicUpperShear_mem_stdGenericStabilizer (m : ℕ) (i : Fin m) (x : R) :
    mirabolicUpperShear m i x ∈ stdGenericStabilizer m R := by
  rw [mem_stdGenericStabilizer_iff]
  intro j
  rw [mirabolicUpperShear_def, mirabolicUpperShearMatrix_def, Matrix.add_apply, Matrix.one_apply,
    Matrix.of_apply]
  have hne : Fin.last m ≠ i.castSucc := (Fin.castSucc_ne_last i).symm
  simp only [hne, false_and, ↓reduceIte, add_zero, eq_comm]

/-- Block-diagonal matrix embedding $M \in \mathrm{Mat}_{m \times m}(R)$ as
$\mathrm{diag}(M, 1) \in \mathrm{Mat}_{(m+1) \times (m+1)}(R)$. -/
@[expose] def subblockDiagOneMatrix (M : Matrix (Fin m) (Fin m) R) :
    Matrix (Fin (m + 1)) (Fin (m + 1)) R :=
  Matrix.of (Fin.lastCases (Fin.lastCases 1 fun _ ↦ 0)
    (fun i ↦ Fin.lastCases 0 fun j ↦ M i j))

/-- Definitional unfolding of `subblockDiagOneMatrix`. -/
theorem subblockDiagOneMatrix_def (M : Matrix (Fin m) (Fin m) R) :
    subblockDiagOneMatrix M =
      Matrix.of (Fin.lastCases (Fin.lastCases 1 fun _ ↦ 0)
        (fun i ↦ Fin.lastCases 0 fun j ↦ M i j)) := rfl

@[simp, grind =]
theorem subblockDiagOneMatrix_castSucc_castSucc (M : Matrix (Fin m) (Fin m) R) (i j : Fin m) :
    subblockDiagOneMatrix M i.castSucc j.castSucc = M i j := by
  simp only [subblockDiagOneMatrix_def, Matrix.of_apply, Fin.lastCases_castSucc]

@[simp, grind =]
theorem subblockDiagOneMatrix_castSucc_last (M : Matrix (Fin m) (Fin m) R) (i : Fin m) :
    subblockDiagOneMatrix M i.castSucc (Fin.last m) = 0 := by
  simp only [subblockDiagOneMatrix_def, Matrix.of_apply, Fin.lastCases_castSucc, Fin.lastCases_last]

@[simp, grind =]
theorem subblockDiagOneMatrix_last_castSucc (M : Matrix (Fin m) (Fin m) R) (j : Fin m) :
    subblockDiagOneMatrix M (Fin.last m) j.castSucc = 0 := by
  simp only [subblockDiagOneMatrix_def, Matrix.of_apply, Fin.lastCases_last, Fin.lastCases_castSucc]

@[simp, grind =]
theorem subblockDiagOneMatrix_last_last (M : Matrix (Fin m) (Fin m) R) :
    subblockDiagOneMatrix M (Fin.last m) (Fin.last m) = 1 := by
  simp only [subblockDiagOneMatrix_def, Matrix.of_apply, Fin.lastCases_last]

/-- `subblockDiagOneMatrix` maps `1` to `1`. -/
theorem subblockDiagOneMatrix_one : subblockDiagOneMatrix (1 : Matrix (Fin m) (Fin m) R) = 1 := by
  ext i j
  refine Fin.lastCases ?_ (fun i₀ ↦ ?_) i
  · refine Fin.lastCases ?_ (fun j₀ ↦ ?_) j
    · simp only [subblockDiagOneMatrix_last_last, Matrix.one_apply_eq]
    · rw [subblockDiagOneMatrix_last_castSucc, Matrix.one_apply_ne (Fin.castSucc_ne_last j₀).symm]
  · refine Fin.lastCases ?_ (fun j₀ ↦ ?_) j
    · rw [subblockDiagOneMatrix_castSucc_last, Matrix.one_apply_ne (Fin.castSucc_ne_last i₀)]
    · rw [subblockDiagOneMatrix_castSucc_castSucc, Matrix.one_apply, Matrix.one_apply]
      by_cases h : i₀ = j₀
      · subst h
        simp only [↓reduceIte]
      · have hne : i₀.castSucc ≠ j₀.castSucc := fun hc ↦ h (Fin.castSucc_inj.mp hc)
        simp only [h, hne, ↓reduceIte]

/-- `subblockDiagOneMatrix` respects matrix multiplication. -/
theorem subblockDiagOneMatrix_mul (A B : Matrix (Fin m) (Fin m) R) :
    subblockDiagOneMatrix A * subblockDiagOneMatrix B = subblockDiagOneMatrix (A * B) := by
  ext i j
  rw [Matrix.mul_apply, Fin.sum_univ_castSucc]
  refine Fin.lastCases ?_ (fun i₀ ↦ ?_) i
  · refine Fin.lastCases ?_ (fun j₀ ↦ ?_) j
    · simp only [subblockDiagOneMatrix_last_castSucc, zero_mul, Finset.sum_const_zero,
        subblockDiagOneMatrix_last_last, mul_one, zero_add]
    · simp only [subblockDiagOneMatrix_last_castSucc, zero_mul, Finset.sum_const_zero,
        subblockDiagOneMatrix_last_last, one_mul, add_zero]
  · refine Fin.lastCases ?_ (fun j₀ ↦ ?_) j
    · simp only [subblockDiagOneMatrix_castSucc_castSucc, subblockDiagOneMatrix_castSucc_last,
        mul_zero, zero_mul, Finset.sum_const_zero, subblockDiagOneMatrix_last_last, zero_add]
    · simp only [subblockDiagOneMatrix_castSucc_castSucc, subblockDiagOneMatrix_castSucc_last,
        subblockDiagOneMatrix_last_castSucc, mul_zero, add_zero, Matrix.mul_apply]

end MirabolicStabilizerLemmas

/-- Canonical Levi group homomorphism $\mathrm{GL}_m(R) \to P_{m+1}(R)$ sending $g$ to
$\mathrm{diag}(g, 1) \in \mathrm{stdGenericStabilizer}\ m\ R$. -/
@[expose] def glSubblockToMirabolic (m : ℕ) (R : Type*) [CommRing R] :
    Matrix.GeneralLinearGroup (Fin m) R →* stdGenericStabilizer m R where
  toFun g :=
    ⟨{ val := subblockDiagOneMatrix g.val
       inv := subblockDiagOneMatrix g.inv
       val_inv := by rw [subblockDiagOneMatrix_mul, g.val_inv, subblockDiagOneMatrix_one]
       inv_val := by rw [subblockDiagOneMatrix_mul, g.inv_val, subblockDiagOneMatrix_one] },
     (mem_stdGenericStabilizer_iff _).mpr fun j ↦
       Fin.lastCases (by simp only [subblockDiagOneMatrix_last_last, ↓reduceIte])
         (fun j₀ ↦ by
           simp only [subblockDiagOneMatrix_last_castSucc, Fin.castSucc_ne_last, ↓reduceIte]) j⟩
  map_one' := Subtype.ext (Units.ext subblockDiagOneMatrix_one)
  map_mul' g₁ g₂ := Subtype.ext (Units.ext (subblockDiagOneMatrix_mul g₁.val g₂.val).symm)

/-- Definitional unfolding of the matrix underlying `glSubblockToMirabolic m R g`. -/
theorem glSubblockToMirabolic_def {m : ℕ} {R : Type*} [CommRing R]
    (g : Matrix.GeneralLinearGroup (Fin m) R) :
    ((glSubblockToMirabolic m R g : Matrix.GeneralLinearGroup (Fin (m + 1)) R)).val =
      subblockDiagOneMatrix g.val := rfl

/-- Injectivity of the Levi block embedding `glSubblockToMirabolic m R`. -/
theorem glSubblockToMirabolic_injective (m : ℕ) (R : Type*) [CommRing R] :
    Function.Injective (glSubblockToMirabolic m R) := by
  intro g₁ g₂ h
  refine Units.ext ?_
  ext i j
  have hij := congrArg
    (fun u : Matrix.GeneralLinearGroup (Fin (m + 1)) R ↦ u.val i.castSucc j.castSucc)
    (Subtype.ext_iff.mp h)
  simpa only [glSubblockToMirabolic_def, subblockDiagOneMatrix_castSucc_castSucc] using hij

section MirabolicCommRing

variable {m : ℕ} {R : Type*} [CommRing R]

/-! ### Explicit Lower-Bordered and Permutation Matrices for Constructive Transitivity -/

/-- Lower-bordered $(m+1) \times (m+1)$ matrix $\begin{pmatrix} I_m & 0 \\ \mathrm{row} & d
\end{pmatrix}$ with top-left $I_m$, top-right $0$, bottom-left `row`, and bottom-right $d$. -/
@[expose] def bottomRowMatrix (row : Fin m → R) (d : R) : Matrix (Fin (m + 1)) (Fin (m + 1)) R :=
  Matrix.of (Fin.lastCases (Fin.lastCases d row)
    (fun i ↦ Fin.lastCases 0 fun j ↦ if j = i then 1 else 0))

/-- Definitional unfolding of `bottomRowMatrix`. -/
theorem bottomRowMatrix_def (row : Fin m → R) (d : R) :
    bottomRowMatrix row d =
      Matrix.of (Fin.lastCases (Fin.lastCases d row)
        (fun i ↦ Fin.lastCases 0 fun j ↦ if j = i then 1 else 0)) := rfl

@[simp, grind =]
theorem bottomRowMatrix_castSucc_castSucc (row : Fin m → R) (d : R) (i j : Fin m) :
    bottomRowMatrix row d i.castSucc j.castSucc = if j = i then 1 else 0 := by
  simp only [bottomRowMatrix_def, Matrix.of_apply, Fin.lastCases_castSucc]

@[simp, grind =]
theorem bottomRowMatrix_castSucc_last (row : Fin m → R) (d : R) (i : Fin m) :
    bottomRowMatrix row d i.castSucc (Fin.last m) = 0 := by
  simp only [bottomRowMatrix_def, Matrix.of_apply, Fin.lastCases_castSucc, Fin.lastCases_last]

@[simp, grind =]
theorem bottomRowMatrix_last_castSucc (row : Fin m → R) (d : R) (j : Fin m) :
    bottomRowMatrix row d (Fin.last m) j.castSucc = row j := by
  simp only [bottomRowMatrix_def, Matrix.of_apply, Fin.lastCases_last, Fin.lastCases_castSucc]

@[simp, grind =]
theorem bottomRowMatrix_last_last (row : Fin m → R) (d : R) :
    bottomRowMatrix row d (Fin.last m) (Fin.last m) = d := by
  simp only [bottomRowMatrix_def, Matrix.of_apply, Fin.lastCases_last]

/-- `bottomRowMatrix 0 1` is the $(m+1) \times (m+1)$ identity matrix. -/
theorem bottomRowMatrix_zero_one : bottomRowMatrix (0 : Fin m → R) (1 : R) = 1 := by
  ext i j
  refine Fin.lastCases ?_ (fun i₀ ↦ ?_) i
  · refine Fin.lastCases ?_ (fun j₀ ↦ ?_) j
    · simp only [bottomRowMatrix_last_last, Matrix.one_apply_eq]
    · rw [bottomRowMatrix_last_castSucc, Pi.zero_apply,
        Matrix.one_apply_ne (Fin.castSucc_ne_last j₀).symm]
  · refine Fin.lastCases ?_ (fun j₀ ↦ ?_) j
    · rw [bottomRowMatrix_castSucc_last, Matrix.one_apply_ne (Fin.castSucc_ne_last i₀)]
    · rw [bottomRowMatrix_castSucc_castSucc, Matrix.one_apply]
      by_cases h : i₀ = j₀
      · subst h
        simp only [↓reduceIte]
      · have hne : i₀.castSucc ≠ j₀.castSucc := fun hc ↦ h (Fin.castSucc_inj.mp hc)
        have hne' : j₀ ≠ i₀ := Ne.symm h
        simp only [hne, hne', ↓reduceIte]

/-- Affine semidirect multiplication law for `bottomRowMatrix`. -/
theorem bottomRowMatrix_mul (r₁ r₂ : Fin m → R) (d₁ d₂ : R) :
    bottomRowMatrix r₁ d₁ * bottomRowMatrix r₂ d₂ =
      bottomRowMatrix (fun k ↦ r₁ k + d₁ * r₂ k) (d₁ * d₂) := by
  ext i j
  rw [Matrix.mul_apply, Fin.sum_univ_castSucc]
  refine Fin.lastCases ?_ (fun i₀ ↦ ?_) i
  · refine Fin.lastCases ?_ (fun j₀ ↦ ?_) j
    · simp only [bottomRowMatrix_last_castSucc, bottomRowMatrix_castSucc_last, mul_zero,
        Finset.sum_const_zero, bottomRowMatrix_last_last, zero_add]
    · simp only [bottomRowMatrix_last_castSucc, bottomRowMatrix_castSucc_castSucc,
        bottomRowMatrix_last_last]
      rw [Finset.sum_eq_single j₀]
      · simp only [↓reduceIte, mul_one]
      · intro k _ hk
        have hne : j₀ ≠ k := hk.symm
        simp only [hne, ↓reduceIte, mul_zero]
      · intro hnot
        exact absurd (Finset.mem_univ j₀) hnot
  · refine Fin.lastCases ?_ (fun j₀ ↦ ?_) j
    · simp only [bottomRowMatrix_castSucc_castSucc, bottomRowMatrix_castSucc_last, mul_zero,
        Finset.sum_const_zero, zero_mul, add_zero]
    · simp only [bottomRowMatrix_castSucc_castSucc, bottomRowMatrix_castSucc_last, zero_mul,
        add_zero]
      rw [Finset.sum_eq_single i₀]
      · simp only [↓reduceIte, one_mul]
      · intro k _ hk
        simp only [hk, ↓reduceIte, zero_mul]
      · intro hnot
        exact absurd (Finset.mem_univ i₀) hnot

/-- Explicit element of $\mathrm{GL}_{m+1}(R)$ with bottom row `(row 0, …, row (m-1), u)` for any
`row : Fin m → R` and unit `u : Rˣ`. -/
@[expose]
def bottomRowGL (row : Fin m → R) (u : Rˣ) : Matrix.GeneralLinearGroup (Fin (m + 1)) R where
  val := bottomRowMatrix row (u : R)
  inv := bottomRowMatrix (fun k ↦ -(↑u⁻¹ : R) * row k) (↑u⁻¹ : R)
  val_inv := by
    rw [bottomRowMatrix_mul]
    have hrow : (fun k ↦ row k + (u : R) * (-(↑u⁻¹ : R) * row k)) = 0 := by
      ext k
      rw [Pi.zero_apply]
      calc
        row k + (u : R) * (-(↑u⁻¹ : R) * row k) =
            row k - ((u : R) * (↑u⁻¹ : R)) * row k := by ring
        _ = row k - 1 * row k := by rw [Units.mul_inv]
        _ = 0 := by ring
    rw [hrow, Units.mul_inv, bottomRowMatrix_zero_one]
  inv_val := by
    rw [bottomRowMatrix_mul]
    have hrow : (fun k ↦ -(↑u⁻¹ : R) * row k + (↑u⁻¹ : R) * row k) = 0 := by
      ext k
      rw [Pi.zero_apply]
      ring
    rw [hrow, Units.inv_mul, bottomRowMatrix_zero_one]

/-- Definitional unfolding of `bottomRowGL`. -/
theorem bottomRowGL_def (row : Fin m → R) (u : Rˣ) :
    (bottomRowGL row u).val = bottomRowMatrix row (u : R) := rfl

@[simp, grind =]
theorem bottomRowGL_last_castSucc (row : Fin m → R) (u : Rˣ) (j : Fin m) :
    (bottomRowGL row u).val (Fin.last m) j.castSucc = row j := by
  rw [bottomRowGL_def, bottomRowMatrix_last_castSucc]

@[simp, grind =]
theorem bottomRowGL_last_last (row : Fin m → R) (u : Rˣ) :
    (bottomRowGL row u).val (Fin.last m) (Fin.last m) = (u : R) := by
  rw [bottomRowGL_def, bottomRowMatrix_last_last]

/-- `bottomRowGL 0 1` is `1` in $\mathrm{GL}_{m+1}(R)$. -/
theorem bottomRowGL_zero_one : bottomRowGL (0 : Fin m → R) (1 : Rˣ) = 1 :=
  Units.ext bottomRowMatrix_zero_one

/-- Right action of `bottomRowGL row u` on `stdGenericVec m R` produces `Fin.lastCases ↑u row`. -/
theorem charVecAction_stdGenericVec_bottomRowGL (row : Fin m → R) (u : Rˣ) :
    charVecAction (stdGenericVec m R) (bottomRowGL row u) = Fin.lastCases (u : R) row := by
  ext j
  rw [charVecAction_stdGenericVec_eq_lastRow]
  exact Fin.lastCases
    (by simp only [bottomRowGL_last_last, Fin.lastCases_last])
    (fun j₀ ↦ by simp only [bottomRowGL_last_castSucc, Fin.lastCases_castSucc]) j

end MirabolicCommRing

section PermMatrices

/-- Permutation matrix $P(\sigma)_{i, j} = \delta_{\sigma(i), j}$ for $\sigma \in S_n$. -/
@[expose] def permMatrix {n : ℕ} (R : Type*) [Semiring R] (σ : Equiv.Perm (Fin n)) :
    Matrix (Fin n) (Fin n) R :=
  Matrix.of fun i j ↦ if σ i = j then 1 else 0

/-- Definitional unfolding of `permMatrix`. -/
theorem permMatrix_def {n : ℕ} (R : Type*) [Semiring R] (σ : Equiv.Perm (Fin n)) :
    permMatrix R σ = Matrix.of fun i j ↦ if σ i = j then 1 else 0 := rfl

@[simp, grind =]
theorem permMatrix_apply {n : ℕ} (R : Type*) [Semiring R] (σ : Equiv.Perm (Fin n))
    (i j : Fin n) : permMatrix R σ i j = if σ i = j then 1 else 0 := rfl

/-- `permMatrix` sends `Equiv.refl` to the identity matrix. -/
theorem permMatrix_refl {n : ℕ} (R : Type*) [Semiring R] :
    permMatrix R (Equiv.refl (Fin n)) = 1 := by
  ext i j
  rw [permMatrix_apply, Equiv.refl_apply, Matrix.one_apply]

/-- Multiplication law $P(\sigma) P(\tau) = P(\sigma.\mathrm{trans}\ \tau)$ for `permMatrix`. -/
theorem permMatrix_mul {n : ℕ} (R : Type*) [Semiring R] (σ τ : Equiv.Perm (Fin n)) :
    permMatrix R σ * permMatrix R τ = permMatrix R (σ.trans τ) := by
  ext i j
  rw [Matrix.mul_apply, Finset.sum_eq_single (σ i)]
  · rw [permMatrix_apply, permMatrix_apply, permMatrix_apply, Equiv.trans_apply]
    simp only [↓reduceIte, one_mul]
  · intro k _ hk
    have hne : σ i ≠ k := hk.symm
    simp only [permMatrix_apply, hne, ↓reduceIte, zero_mul]
  · intro hnot
    exact absurd (Finset.mem_univ (σ i)) hnot

/-- Invertible permutation matrix in $\mathrm{GL}_n(R)$ associated to $\sigma \in S_n$. -/
@[expose] def permGL {n : ℕ} {R : Type*} [CommRing R] (σ : Equiv.Perm (Fin n)) :
    Matrix.GeneralLinearGroup (Fin n) R where
  val := permMatrix R σ
  inv := permMatrix R σ.symm
  val_inv := by rw [permMatrix_mul, Equiv.self_trans_symm, permMatrix_refl]
  inv_val := by rw [permMatrix_mul, Equiv.symm_trans_self, permMatrix_refl]

/-- Definitional unfolding of `permGL`. -/
theorem permGL_def {n : ℕ} {R : Type*} [CommRing R] (σ : Equiv.Perm (Fin n)) :
    (permGL (R := R) σ).val = permMatrix R σ := rfl

/-- `permGL` sends the identity permutation to `1`. -/
theorem permGL_one {n : ℕ} {R : Type*} [CommRing R] :
    permGL (R := R) (1 : Equiv.Perm (Fin n)) = 1 :=
  Units.ext (permMatrix_refl R)

/-- `permGL` respects composition of permutations. -/
theorem permGL_trans {n : ℕ} {R : Type*} [CommRing R] (σ τ : Equiv.Perm (Fin n)) :
    permGL (R := R) (σ.trans τ) = permGL σ * permGL τ :=
  Units.ext (permMatrix_mul R σ τ).symm

/-- Right row-vector action of `permGL σ` permutes coordinates by `σ.symm`:
$(\xi P(\sigma))_j = \xi(\sigma^{-1}(j))$. -/
@[simp, grind =]
theorem charVecAction_permGL {n : ℕ} {R : Type*} [CommRing R] (ξ : Fin n → R)
    (σ : Equiv.Perm (Fin n)) (j : Fin n) :
    charVecAction ξ (permGL σ) j = ξ (σ.symm j) := by
  rw [charVecAction_apply, Finset.sum_eq_single (σ.symm j)]
  · simp only [permGL_def, permMatrix_apply, Equiv.apply_symm_apply, ↓reduceIte, mul_one]
  · intro i _ hi
    have hne : σ i ≠ j := fun h ↦ hi ((Equiv.symm_apply_eq σ).mpr h.symm).symm
    simp only [permGL_def, permMatrix_apply, hne, ↓reduceIte, mul_zero]
  · intro hnot
    exact absurd (Finset.mem_univ (σ.symm j)) hnot

end PermMatrices

section OrbitsAndRightCosets

variable {m : ℕ} {R : Type*} [CommRing R]

/-- Unimodularity (Bézout) necessary condition over any commutative ring $R$: if
`charVecAction (stdGenericVec m R) γ = ξ`, then $\sum_j \xi_j (\gamma^{-1})_{j, m+1} = 1$. -/
theorem sum_mul_inv_last_eq_one_of_charVecAction_stdGenericVec_eq
    {γ : Matrix.GeneralLinearGroup (Fin (m + 1)) R} {ξ : Fin (m + 1) → R}
    (hγ : charVecAction (stdGenericVec m R) γ = ξ) :
    ∑ j : Fin (m + 1), ξ j * (γ⁻¹).val j (Fin.last m) = 1 := by
  have hinv : charVecAction ξ γ⁻¹ (Fin.last m) = stdGenericVec m R (Fin.last m) := by
    rw [← hγ, charVecAction_mul_inv]
  rwa [charVecAction_apply, stdGenericVec_last] at hinv

/-- Explicit $\mathrm{GL}_{m+1}(R)$ witness sending `stdGenericVec m R` to any row vector
`ξ : Fin (m + 1) → R` possessing a unit coordinate `u : Rˣ` at index `j₀` (`(u : R) = ξ j₀`). -/
@[expose] def glOfCoordUnit (ξ : Fin (m + 1) → R) (j₀ : Fin (m + 1)) (u : Rˣ) :
    Matrix.GeneralLinearGroup (Fin (m + 1)) R :=
  bottomRowGL (fun k : Fin m ↦ ξ (Equiv.swap j₀ (Fin.last m) k.castSucc)) u *
    permGL (Equiv.swap j₀ (Fin.last m))

/-- Definitional unfolding of `glOfCoordUnit`. -/
theorem glOfCoordUnit_def (ξ : Fin (m + 1) → R) (j₀ : Fin (m + 1)) (u : Rˣ) :
    glOfCoordUnit ξ j₀ u =
      bottomRowGL (fun k : Fin m ↦ ξ (Equiv.swap j₀ (Fin.last m) k.castSucc)) u *
        permGL (Equiv.swap j₀ (Fin.last m)) := rfl

/-- At `stdGenericVec m R`, `j₀ = Fin.last m`, and `u = 1`, `glOfCoordUnit` equals `1`. -/
theorem glOfCoordUnit_stdGenericVec_last :
    glOfCoordUnit (stdGenericVec m R) (Fin.last m) (1 : Rˣ) = 1 := by
  rw [glOfCoordUnit_def, Equiv.swap_self]
  have hrow : (fun k : Fin m ↦ stdGenericVec m R (Equiv.refl (Fin (m + 1)) k.castSucc)) = 0 := by
    ext k
    simp only [Equiv.refl_apply, stdGenericVec_castSucc, Pi.zero_apply]
  rw [hrow, bottomRowGL_zero_one, one_mul]
  exact permGL_one

/-- When `(u : R) = ξ j₀`, right action of `glOfCoordUnit ξ j₀ u` sends `stdGenericVec m R` to
`ξ`. -/
theorem charVecAction_stdGenericVec_glOfCoordUnit (ξ : Fin (m + 1) → R) (j₀ : Fin (m + 1))
    (u : Rˣ) (hu : (u : R) = ξ j₀) :
    charVecAction (stdGenericVec m R) (glOfCoordUnit ξ j₀ u) = ξ := by
  let σ : Equiv.Perm (Fin (m + 1)) := Equiv.swap j₀ (Fin.last m)
  rw [glOfCoordUnit_def, charVecAction_mul, charVecAction_stdGenericVec_bottomRowGL]
  ext j
  rw [charVecAction_permGL, Equiv.symm_swap]
  have hcas : ∀ t : Fin (m + 1), σ j = t →
      Fin.lastCases (u : R) (fun k : Fin m ↦ ξ (σ k.castSucc)) t = ξ j := by
    intro t
    refine Fin.lastCases ?_ (fun k ↦ ?_) t
    · intro hlast
      rw [Fin.lastCases_last, hu]
      have hj : j = j₀ := by
        have h1 := congrArg σ hlast
        rwa [Equiv.swap_apply_self, Equiv.swap_apply_right] at h1
      rw [hj]
    · intro hk
      rw [Fin.lastCases_castSucc, ← hk, Equiv.swap_apply_self]
  exact hcas (σ j) rfl

end OrbitsAndRightCosets

/-- The right $\mathrm{GL}_n(R)$-orbit of a row vector $\xi_0 \in R^n$ under `charVecAction`. -/
@[expose] def charVecOrbit {n : ℕ} {R : Type*} [CommRing R] (ξ₀ : Fin n → R) : Set (Fin n → R) :=
  {ξ | ∃ γ : Matrix.GeneralLinearGroup (Fin n) R, charVecAction ξ₀ γ = ξ}

/-- Definitional unfolding of `charVecOrbit`. -/
theorem charVecOrbit_def {n : ℕ} {R : Type*} [CommRing R] (ξ₀ : Fin n → R) :
    charVecOrbit ξ₀ =
      {ξ | ∃ γ : Matrix.GeneralLinearGroup (Fin n) R, charVecAction ξ₀ γ = ξ} := rfl

@[grind =]
theorem mem_charVecOrbit_iff {n : ℕ} {R : Type*} [CommRing R] (ξ₀ ξ : Fin n → R) :
    ξ ∈ charVecOrbit ξ₀ ↔
      ∃ γ : Matrix.GeneralLinearGroup (Fin n) R, charVecAction ξ₀ γ = ξ := Iff.rfl

/-- Reflexivity of orbit membership: $\xi_0 \in \mathrm{charVecOrbit}\ \xi_0$. -/
theorem self_mem_charVecOrbit {n : ℕ} {R : Type*} [CommRing R] (ξ₀ : Fin n → R) :
    ξ₀ ∈ charVecOrbit ξ₀ :=
  ⟨1, charVecAction_one ξ₀⟩

/-- The $\mathrm{GL}_n(R)$-orbit of the zero vector is the singleton $\{0\}$. -/
@[simp, grind =]
theorem charVecOrbit_zero (n : ℕ) (R : Type*) [CommRing R] :
    charVecOrbit (0 : Fin n → R) = {0} := by
  ext ξ
  simp only [mem_charVecOrbit_iff, charVecAction_zero, Set.mem_singleton_iff, exists_const,
    eq_comm]

/-- Right-coset equivalence relation on $\mathrm{GL}_{m+1}(R)$ modulo `stdGenericStabilizer m R`:
$\gamma_1 \approx \gamma_2 \iff \gamma_1 \gamma_2^{-1} \in P_{m+1}(R)$. -/
@[expose] def mirabolicRightCosetSetoid (m : ℕ) (R : Type*) [CommRing R] :
    Setoid (Matrix.GeneralLinearGroup (Fin (m + 1)) R) where
  r γ₁ γ₂ := γ₁ * γ₂⁻¹ ∈ stdGenericStabilizer m R
  iseqv :=
    { refl := fun γ ↦ by
        rw [mul_inv_cancel]
        exact (stdGenericStabilizer m R).one_mem
      symm := fun {γ₁ γ₂} h ↦ by
        have hinv : (γ₁ * γ₂⁻¹)⁻¹ ∈ stdGenericStabilizer m R :=
          (stdGenericStabilizer m R).inv_mem h
        rwa [mul_inv_rev, inv_inv] at hinv
      trans := fun {γ₁ γ₂ γ₃} h₁₂ h₂₃ ↦ by
        have hmul : (γ₁ * γ₂⁻¹) * (γ₂ * γ₃⁻¹) ∈ stdGenericStabilizer m R :=
          (stdGenericStabilizer m R).mul_mem h₁₂ h₂₃
        rwa [mul_assoc, inv_mul_cancel_left] at hmul }

/-- Definitional unfolding of the relation of `mirabolicRightCosetSetoid`. -/
theorem mirabolicRightCosetSetoid_def (m : ℕ) (R : Type*) [CommRing R]
    (γ₁ γ₂ : Matrix.GeneralLinearGroup (Fin (m + 1)) R) :
    (mirabolicRightCosetSetoid m R).r γ₁ γ₂ =
      (γ₁ * γ₂⁻¹ ∈ stdGenericStabilizer m R) := rfl

/-- The mirabolic right-coset space $P_{m+1}(R) \backslash \mathrm{GL}_{m+1}(R)$, constructed as
the quotient of $\mathrm{GL}_{m+1}(R)$ by `mirabolicRightCosetSetoid m R`. -/
@[expose] def MirabolicRightCoset (m : ℕ) (R : Type*) [CommRing R] : Type _ :=
  Quotient (mirabolicRightCosetSetoid m R)

/-- Definitional unfolding of `MirabolicRightCoset`. -/
theorem mirabolicRightCoset_def (m : ℕ) (R : Type*) [CommRing R] :
    MirabolicRightCoset m R = Quotient (mirabolicRightCosetSetoid m R) := rfl

section RightCosetLemmas

variable {m : ℕ} {R : Type*} [CommRing R]

@[simp, grind =]
theorem mirabolicRightCosetSetoid_rel_iff
    (γ₁ γ₂ : Matrix.GeneralLinearGroup (Fin (m + 1)) R) :
    (mirabolicRightCosetSetoid m R).r γ₁ γ₂ ↔ γ₁ * γ₂⁻¹ ∈ stdGenericStabilizer m R := Iff.rfl

/-- Equivalence under `mirabolicRightCosetSetoid m R` holds iff `γ₁` and `γ₂` have equal action
on `stdGenericVec m R`. -/
theorem mirabolicRightCosetSetoid_iff_charVecAction
    (γ₁ γ₂ : Matrix.GeneralLinearGroup (Fin (m + 1)) R) :
    (mirabolicRightCosetSetoid m R).r γ₁ γ₂ ↔
      charVecAction (stdGenericVec m R) γ₁ = charVecAction (stdGenericVec m R) γ₂ := by
  rw [mirabolicRightCosetSetoid_rel_iff, mem_stdGenericStabilizer_iff_charVecAction,
    charVecAction_mul, charVecAction_eq_iff_eq_inv, inv_inv]

/-- Equivalence under `mirabolicRightCosetSetoid m R` holds iff the bottom rows of `γ₁` and `γ₂`
coincide: $\gamma_1 \approx \gamma_2 \iff \gamma_1(m) = \gamma_2(m)$. -/
theorem mirabolicRightCosetSetoid_iff_lastRow
    (γ₁ γ₂ : Matrix.GeneralLinearGroup (Fin (m + 1)) R) :
    (mirabolicRightCosetSetoid m R).r γ₁ γ₂ ↔
      γ₁.val (Fin.last m) = γ₂.val (Fin.last m) := by
  rw [mirabolicRightCosetSetoid_iff_charVecAction, charVecAction_stdGenericVec_eq_lastRow,
    charVecAction_stdGenericVec_eq_lastRow]

/-- Canonical quotient projection $\mathrm{GL}_{m+1}(R) \to P_{m+1}(R) \backslash
\mathrm{GL}_{m+1}(R)$. -/
@[expose] def mirabolicRightCosetMk (γ : Matrix.GeneralLinearGroup (Fin (m + 1)) R) :
    MirabolicRightCoset m R :=
  Quotient.mk (mirabolicRightCosetSetoid m R) γ

/-- Definitional unfolding of `mirabolicRightCosetMk`. -/
theorem mirabolicRightCosetMk_def (γ : Matrix.GeneralLinearGroup (Fin (m + 1)) R) :
    mirabolicRightCosetMk γ = Quotient.mk (mirabolicRightCosetSetoid m R) γ := rfl

/-- Exact equality criterion in `MirabolicRightCoset m R` via equality of bottom rows. -/
@[simp, grind =]
theorem mirabolicRightCosetMk_eq_iff (γ₁ γ₂ : Matrix.GeneralLinearGroup (Fin (m + 1)) R) :
    mirabolicRightCosetMk γ₁ = mirabolicRightCosetMk γ₂ ↔
      γ₁.val (Fin.last m) = γ₂.val (Fin.last m) :=
  ⟨fun h ↦ (mirabolicRightCosetSetoid_iff_lastRow γ₁ γ₂).mp (Quotient.exact h),
    fun h ↦ Quotient.sound ((mirabolicRightCosetSetoid_iff_lastRow γ₁ γ₂).mpr h)⟩

/-- Right translation action of $\mathrm{GL}_{m+1}(R)$ on `MirabolicRightCoset m R`:
$(P_{m+1}(R)\gamma, g) \mapsto P_{m+1}(R)(\gamma g)$. -/
@[expose] def mirabolicRightCosetMul (c : MirabolicRightCoset m R)
    (g : Matrix.GeneralLinearGroup (Fin (m + 1)) R) : MirabolicRightCoset m R :=
  Quotient.liftOn c (fun γ ↦ mirabolicRightCosetMk (γ * g)) fun γ₁ γ₂ h ↦ by
    rw [mirabolicRightCosetMk_eq_iff, ← charVecAction_stdGenericVec_eq_lastRow,
      ← charVecAction_stdGenericVec_eq_lastRow, charVecAction_mul, charVecAction_mul,
      (mirabolicRightCosetSetoid_iff_charVecAction γ₁ γ₂).mp h]

/-- Definitional unfolding of `mirabolicRightCosetMul` on quotient representatives. -/
theorem mirabolicRightCosetMul_def (γ g : Matrix.GeneralLinearGroup (Fin (m + 1)) R) :
    mirabolicRightCosetMul (mirabolicRightCosetMk γ) g = mirabolicRightCosetMk (γ * g) := rfl

@[simp, grind =]
theorem mirabolicRightCosetMul_one (c : MirabolicRightCoset m R) :
    mirabolicRightCosetMul c 1 = c :=
  Quotient.inductionOn c fun γ ↦ by
    change mirabolicRightCosetMk (γ * 1) = mirabolicRightCosetMk γ
    rw [mul_one]

@[simp, grind =]
theorem mirabolicRightCosetMul_mul (c : MirabolicRightCoset m R)
    (g₁ g₂ : Matrix.GeneralLinearGroup (Fin (m + 1)) R) :
    mirabolicRightCosetMul (mirabolicRightCosetMul c g₁) g₂ =
      mirabolicRightCosetMul c (g₁ * g₂) :=
  Quotient.inductionOn c fun γ ↦ by
    change mirabolicRightCosetMk ((γ * g₁) * g₂) = mirabolicRightCosetMk (γ * (g₁ * g₂))
    rw [mul_assoc]

end RightCosetLemmas

/-! ### Section 3: Transitivity on Nonzero Vectors and Two-Orbit Theorem over Any Field $F$ -/

section FieldTwoOrbit

variable {m : ℕ} {F : Type*} [Field F]

/-- **Shalika–Piatetski-Shapiro Transitivity on Nonzero Characters**: over any field $F$, every
nonzero row vector $\xi \in F^{m+1} \setminus \{0\}$ is the bottom row
`charVecAction (stdGenericVec m F) γ` of an explicit invertible matrix
$\gamma \in \mathrm{GL}_{m+1}(F)$. -/
theorem exists_gl_charVecAction_stdGenericVec_eq {ξ : Fin (m + 1) → F} (hξ : ξ ≠ 0) :
    ∃ γ : Matrix.GeneralLinearGroup (Fin (m + 1)) F,
      charVecAction (stdGenericVec m F) γ = ξ := by
  obtain ⟨j₀, hj₀⟩ := Function.ne_iff.mp hξ
  exact ⟨glOfCoordUnit ξ j₀ (Units.mk0 (ξ j₀) hj₀),
    charVecAction_stdGenericVec_glOfCoordUnit ξ j₀ (Units.mk0 (ξ j₀) hj₀) rfl⟩

/-- Explicit $\mathrm{GL}_{m+1}(F)$ section lifting any nonzero vector
`ξ : {v : Fin (m + 1) → F // v ≠ 0}` to a matrix with bottom row `ξ.val`. -/
@[expose] noncomputable def glOfNonzeroVec (ξ : {v : Fin (m + 1) → F // v ≠ 0}) :
    Matrix.GeneralLinearGroup (Fin (m + 1)) F :=
  glOfCoordUnit ξ.val (Function.ne_iff.mp ξ.property).choose
    (Units.mk0 (ξ.val (Function.ne_iff.mp ξ.property).choose)
      (Function.ne_iff.mp ξ.property).choose_spec)

/-- Definitional unfolding of `glOfNonzeroVec`. -/
theorem glOfNonzeroVec_def (ξ : {v : Fin (m + 1) → F // v ≠ 0}) :
    glOfNonzeroVec ξ =
      glOfCoordUnit ξ.val (Function.ne_iff.mp ξ.property).choose
        (Units.mk0 (ξ.val (Function.ne_iff.mp ξ.property).choose)
          (Function.ne_iff.mp ξ.property).choose_spec) := rfl

/-- Applying `charVecAction` at `glOfNonzeroVec ξ` sends `stdGenericVec m F` to `ξ.val`. -/
@[grind =]
theorem charVecAction_stdGenericVec_glOfNonzeroVec (ξ : {v : Fin (m + 1) → F // v ≠ 0}) :
    charVecAction (stdGenericVec m F) (glOfNonzeroVec ξ) = ξ.val := by
  rw [glOfNonzeroVec_def]
  exact charVecAction_stdGenericVec_glOfCoordUnit ξ.val _ _ rfl

/-- The bottom row of `glOfNonzeroVec ξ` equals `ξ.val`. -/
@[simp, grind =]
theorem glOfNonzeroVec_lastRow (ξ : {v : Fin (m + 1) → F // v ≠ 0}) :
    (glOfNonzeroVec ξ).val (Fin.last m) = ξ.val := by
  rw [← charVecAction_stdGenericVec_eq_lastRow, charVecAction_stdGenericVec_glOfNonzeroVec]

/-- Every nonzero row vector $\xi \in F^{m+1}$ generates the same $\mathrm{GL}_{m+1}(F)$-orbit
$\{\eta \in F^{m+1} \mid \eta \neq 0\}$. -/
theorem charVecOrbit_eq_of_ne_zero {ξ : Fin (m + 1) → F} (hξ : ξ ≠ 0) :
    charVecOrbit ξ = {η : Fin (m + 1) → F | η ≠ 0} := by
  obtain ⟨γ₀, hγ₀⟩ := exists_gl_charVecAction_stdGenericVec_eq hξ
  ext η
  rw [mem_charVecOrbit_iff, Set.mem_ofPred_eq]
  refine ⟨fun ⟨γ, hγ⟩ ↦ ?_, fun hη ↦ ?_⟩
  · rw [← hγ, charVecAction_ne_zero_iff]
    exact hξ
  · obtain ⟨γ₁, hγ₁⟩ := exists_gl_charVecAction_stdGenericVec_eq hη
    refine ⟨γ₀⁻¹ * γ₁, ?_⟩
    rw [← hγ₀, ← charVecAction_mul, mul_inv_cancel_left, hγ₁]

end FieldTwoOrbit

/-- Over a field $F$, the $\mathrm{GL}_{m+1}(F)$-orbit of `stdGenericVec m F` is the entire set of
nonzero vectors $\{\xi \in F^{m+1} \mid \xi \neq 0\}$. -/
theorem charVecOrbit_stdGenericVec_eq_compl_zero (m : ℕ) (F : Type*) [Field F] :
    charVecOrbit (stdGenericVec m F) = {ξ : Fin (m + 1) → F | ξ ≠ 0} := by
  ext ξ
  rw [mem_charVecOrbit_iff, Set.mem_ofPred_eq]
  refine ⟨fun ⟨γ, hγ⟩ ↦ ?_, fun hξ ↦ exists_gl_charVecAction_stdGenericVec_eq hξ⟩
  rw [← hγ, charVecAction_ne_zero_iff]
  exact stdGenericVec_ne_zero m F

/-- **Exact Two-Orbit Dichotomy**: every $\xi \in F^{m+1}$ either equals $0$ with singleton orbit
$\{0\}$, or is nonzero with orbit equal to `charVecOrbit (stdGenericVec m F)`. -/
theorem charVecOrbit_dichotomy {m : ℕ} {F : Type*} [Field F] (ξ : Fin (m + 1) → F) :
    (ξ = 0 ∧ charVecOrbit ξ = {0}) ∨
      (ξ ≠ 0 ∧ charVecOrbit ξ = charVecOrbit (stdGenericVec m F)) := by
  by_cases hξ : ξ = 0
  · refine Or.inl ⟨hξ, ?_⟩
    rw [hξ, charVecOrbit_zero]
  · refine Or.inr ⟨hξ, ?_⟩
    rw [charVecOrbit_eq_of_ne_zero hξ, charVecOrbit_stdGenericVec_eq_compl_zero]

/-- **Exact Two-Orbit Set Partition** of $F^{m+1}$ into $\{0\}$ and
`charVecOrbit (stdGenericVec m F)`. -/
theorem univ_eq_zero_union_charVecOrbit_stdGenericVec (m : ℕ) (F : Type*) [Field F] :
    (Set.univ : Set (Fin (m + 1) → F)) =
        ({0} : Set (Fin (m + 1) → F)) ∪ charVecOrbit (stdGenericVec m F) ∧
      Disjoint ({0} : Set (Fin (m + 1) → F)) (charVecOrbit (stdGenericVec m F)) := by
  rw [charVecOrbit_stdGenericVec_eq_compl_zero]
  refine ⟨?_, ?_⟩
  · ext ξ
    simp only [Set.mem_univ, Set.mem_union, Set.mem_singleton_iff, Set.mem_ofPred_eq, true_iff]
    exact em (ξ = 0)
  · rw [Set.disjoint_singleton_left, Set.mem_ofPred_eq, not_not]

/-- Left contragredient `MulAction.orbit` version of transitivity on `CharSpace (m + 1) F`. -/
theorem orbit_stdGenericCharSpace_eq_nonzero (m : ℕ) (F : Type*) [Field F] :
    MulAction.orbit (Matrix.GeneralLinearGroup (Fin (m + 1)) F)
        (⟨stdGenericVec m F⟩ : CharSpace (m + 1) F) =
      {x : CharSpace (m + 1) F | x.toVec ≠ 0} := by
  ext x
  rw [mem_orbit_charSpace_iff, Set.mem_ofPred_eq, ← mem_charVecOrbit_iff,
    charVecOrbit_stdGenericVec_eq_compl_zero, Set.mem_ofPred_eq]

/-- Forward map from `MirabolicRightCoset m F` to `{ξ : Fin (m + 1) → F // ξ ≠ 0}` sending
`mirabolicRightCosetMk γ` to `charVecAction (stdGenericVec m F) γ`. -/
@[expose] def mirabolicRightCosetToNonzeroVec (m : ℕ) (F : Type*) [Field F]
    (c : MirabolicRightCoset m F) : {ξ : Fin (m + 1) → F // ξ ≠ 0} :=
  Quotient.liftOn c
    (fun γ ↦ ⟨charVecAction (stdGenericVec m F) γ,
      (charVecAction_ne_zero_iff (stdGenericVec m F) γ).mpr (stdGenericVec_ne_zero m F)⟩)
    fun γ₁ γ₂ h ↦ Subtype.ext ((mirabolicRightCosetSetoid_iff_charVecAction γ₁ γ₂).mp h)

/-- Definitional unfolding of `mirabolicRightCosetToNonzeroVec` on `mirabolicRightCosetMk`. -/
theorem mirabolicRightCosetToNonzeroVec_def {m : ℕ} {F : Type*} [Field F]
    (γ : Matrix.GeneralLinearGroup (Fin (m + 1)) F) :
    mirabolicRightCosetToNonzeroVec m F (mirabolicRightCosetMk γ) =
      ⟨charVecAction (stdGenericVec m F) γ,
        (charVecAction_ne_zero_iff (stdGenericVec m F) γ).mpr (stdGenericVec_ne_zero m F)⟩ := rfl

/-- At the identity coset, `mirabolicRightCosetToNonzeroVec` evaluates to `stdGenericVec m F`. -/
@[simp, grind =]
theorem mirabolicRightCosetToNonzeroVec_one (m : ℕ) (F : Type*) [Field F] :
    (mirabolicRightCosetToNonzeroVec m F (mirabolicRightCosetMk 1)).val =
      stdGenericVec m F := by
  rw [mirabolicRightCosetToNonzeroVec_def]
  exact charVecAction_one (stdGenericVec m F)

/-- Right $\mathrm{GL}_{m+1}(F)$-equivariance of `mirabolicRightCosetToNonzeroVec`. -/
theorem mirabolicRightCosetToNonzeroVec_mul {m : ℕ} {F : Type*} [Field F]
    (c : MirabolicRightCoset m F) (g : Matrix.GeneralLinearGroup (Fin (m + 1)) F) :
    (mirabolicRightCosetToNonzeroVec m F (mirabolicRightCosetMul c g)).val =
      charVecAction (mirabolicRightCosetToNonzeroVec m F c).val g :=
  Quotient.inductionOn c fun γ ↦ by
    rw [← mirabolicRightCosetMk_def, mirabolicRightCosetMul_def,
      mirabolicRightCosetToNonzeroVec_def, mirabolicRightCosetToNonzeroVec_def]
    exact charVecAction_mul (stdGenericVec m F) γ g

/-- **Explicit Mirabolic Right-Coset Bijection**:
$P_{m+1}(F) \backslash \mathrm{GL}_{m+1}(F) \simeq \{\xi \in F^{m+1} \mid \xi \neq 0\}$ sending
$\llbracket \gamma \rrbracket \mapsto \langle e_{m+1} \gamma, \dots \rangle$. -/
@[expose] noncomputable def mirabolicRightCosetEquivNonzeroVec (m : ℕ) (F : Type*) [Field F] :
    MirabolicRightCoset m F ≃ {ξ : Fin (m + 1) → F // ξ ≠ 0} where
  toFun := mirabolicRightCosetToNonzeroVec m F
  invFun ξ := mirabolicRightCosetMk (glOfNonzeroVec ξ)
  left_inv c := Quotient.inductionOn c fun γ ↦ by
    rw [← mirabolicRightCosetMk_def]
    refine (mirabolicRightCosetMk_eq_iff _ _).mpr ?_
    rw [mirabolicRightCosetToNonzeroVec_def, glOfNonzeroVec_lastRow]
    exact charVecAction_stdGenericVec_eq_lastRow γ
  right_inv ξ := Subtype.ext (charVecAction_stdGenericVec_glOfNonzeroVec ξ)

section FieldRightCosetLemmas

variable {m : ℕ} {F : Type*} [Field F]

/-- Definitional unfolding of `mirabolicRightCosetEquivNonzeroVec` on `mirabolicRightCosetMk`. -/
theorem mirabolicRightCosetEquivNonzeroVec_def
    (γ : Matrix.GeneralLinearGroup (Fin (m + 1)) F) :
    mirabolicRightCosetEquivNonzeroVec m F (mirabolicRightCosetMk γ) =
      ⟨charVecAction (stdGenericVec m F) γ,
        (charVecAction_ne_zero_iff (stdGenericVec m F) γ).mpr (stdGenericVec_ne_zero m F)⟩ := rfl

@[simp, grind =]
theorem mirabolicRightCosetEquivNonzeroVec_mk_val
    (γ : Matrix.GeneralLinearGroup (Fin (m + 1)) F) :
    (mirabolicRightCosetEquivNonzeroVec m F (mirabolicRightCosetMk γ)).val =
      charVecAction (stdGenericVec m F) γ := rfl

/-- Explicit inverse formula for `mirabolicRightCosetEquivNonzeroVec`. -/
theorem mirabolicRightCosetEquivNonzeroVec_symm_apply
    (ξ : {v : Fin (m + 1) → F // v ≠ 0}) :
    (mirabolicRightCosetEquivNonzeroVec m F).symm ξ =
      mirabolicRightCosetMk (glOfNonzeroVec ξ) := rfl

/-- Right $\mathrm{GL}_{m+1}(F)$-equivariance of `mirabolicRightCosetEquivNonzeroVec`. -/
theorem mirabolicRightCosetEquivNonzeroVec_mul (c : MirabolicRightCoset m F)
    (g : Matrix.GeneralLinearGroup (Fin (m + 1)) F) :
    (mirabolicRightCosetEquivNonzeroVec m F (mirabolicRightCosetMul c g)).val =
      charVecAction (mirabolicRightCosetEquivNonzeroVec m F c).val g :=
  Quotient.inductionOn c fun γ ↦ by
    change (mirabolicRightCosetEquivNonzeroVec m F (mirabolicRightCosetMk (γ * g))).val =
      charVecAction (mirabolicRightCosetEquivNonzeroVec m F (mirabolicRightCosetMk γ)).val g
    rw [mirabolicRightCosetEquivNonzeroVec_mk_val, mirabolicRightCosetEquivNonzeroVec_mk_val,
      charVecAction_mul]

end FieldRightCosetLemmas

end PaperLib.Automorphic.CharacterOrbit

end
