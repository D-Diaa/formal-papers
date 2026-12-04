module

public import PaperLib.LinearAlgebra.CliffordAlgebra.SymplecticClifford.Basic
public import PaperLib.LinearAlgebra.BilinearForm.SymplecticModule
public import PaperLib.RingTheory.WeylAlgebra.Presentation

import PaperLib.LinearAlgebra.BilinearForm.WittExtension
import PaperLib.LinearAlgebra.CliffordAlgebra.CharFreeBasis
import PaperLib.RingTheory.WeylAlgebra.Simplicity
import Mathlib.Algebra.Polynomial.Basis
import Mathlib.LinearAlgebra.QuadraticForm.Basis

/-!
# Standard Symplectic Forms, Weyl Algebra Isomorphism, and Characteristic-Zero Obstructions

Over a commutative ring `R`, this module identifies the symplectic Clifford algebra of the standard
symplectic space `(σ →₀ R) × (σ →₀ R)` (and its finite specializations `(σ → R) × (σ → R)` and
`SymplecticModule.hyperbolicSpace R n`) with the universal Weyl algebra `WeylAlgebra R σ`, and
derives Darboux reduction, the Wintner–Wielandt trace obstruction, and characteristic-zero
infinite-dimensionality in contrast with finite-dimensional orthogonal Clifford algebras:

1. **Standard symplectic forms and hyperbolic models**:
   `PaperLib.SymplecticClifford.stdSymplecticForm` on `(σ →₀ R) × (σ →₀ R)`, standard basis
   vectors `PaperLib.SymplecticClifford.stdBasisE` and `PaperLib.SymplecticClifford.stdBasisF`
   with exact pairing formulas, the finite model `PaperLib.SymplecticClifford.stdSymplecticPiForm`
   on `(σ → R) × (σ → R)`, and isometric `LinearEquiv` bridges
   `PaperLib.SymplecticClifford.stdSymplecticPiEquivFinsupp` and
   `PaperLib.SymplecticClifford.stdSymplecticFinEquivHyperbolicSpace` onto
   `SymplecticModule.hyperbolicSpace R n`.
2. **Weyl algebra isomorphism**: `PaperLib.SymplecticClifford.weylAlgEquiv` identifying
   `PaperLib.SymplecticClifford (stdSymplecticForm σ R)` with `WeylAlgebra R σ`
   (`ι _ (stdBasisE i) ↦ X R i`, `ι _ (stdBasisF i) ↦ D R i`), together with the finite
   specializations `PaperLib.SymplecticClifford.weylAlgEquivPi` and
   `PaperLib.SymplecticClifford.weylAlgEquivHyperbolicSpace`.
3. **Darboux reduction, Wintner–Wielandt obstruction, and characteristic-zero infinite
   dimensionality**: `PaperLib.SymplecticClifford.exists_algEquiv_weylAlgebra_of_nondegenerate`,
   `PaperLib.SymplecticClifford.isEmpty_algHom_end_charZero`,
   `PaperLib.SymplecticClifford.not_finiteDimensional_charZero` (covering arbitrary alternating
   forms without nondegeneracy), and the orthogonal Clifford contrast
   `PaperLib.SymplecticClifford.finiteDimensional_cliffordAlgebra` /
   `PaperLib.SymplecticClifford.finrank_cliffordAlgebra_eq_two_pow` via
   `CliffordAlgebra.charFreeBasis`.

## Main declarations

- `PaperLib.SymplecticClifford.stdSymplecticForm`,
  `PaperLib.SymplecticClifford.isAlt_stdSymplecticForm`,
  `PaperLib.SymplecticClifford.isSkewSymm_stdSymplecticForm`,
  `PaperLib.SymplecticClifford.stdBasisE`, `PaperLib.SymplecticClifford.stdBasisF`,
  `PaperLib.SymplecticClifford.stdSymplecticPiForm`,
  `PaperLib.SymplecticClifford.stdSymplecticPiEquivFinsupp`,
  `PaperLib.SymplecticClifford.stdSymplecticFinEquivHyperbolicSpace`.
- `PaperLib.SymplecticClifford.weylAlgEquiv`, `PaperLib.SymplecticClifford.weylAlgEquivPi`,
  `PaperLib.SymplecticClifford.weylAlgEquivHyperbolicSpace`.
- `PaperLib.SymplecticClifford.exists_algEquiv_weylAlgebra_of_nondegenerate`,
  `PaperLib.SymplecticClifford.exists_algEquiv_weylAlgebra_of_nondegenerate_of_nontrivial`,
  `PaperLib.SymplecticClifford.isEmpty_algHom_end_charZero`,
  `PaperLib.SymplecticClifford.nontrivial_of_isAlt_nondegenerate`,
  `PaperLib.SymplecticClifford.not_finiteDimensional_charZero`,
  `PaperLib.SymplecticClifford.finiteDimensional_cliffordAlgebra`,
  `PaperLib.SymplecticClifford.finrank_cliffordAlgebra_eq_two_pow`,
  `PaperLib.SymplecticClifford.nonempty_algHom_end_zmod_two`.

## References

- Nicolas Bourbaki, *Algèbre. Chapitre IX*, Springer, 2007, ISBN `978-3-540-35338-6`.
- Albert Crumeyrolle, *Orthogonal and Symplectic Clifford Algebras*, Kluwer Academic Publishers,
  Dordrecht, 1990, <https://doi.org/10.1007/978-94-015-7877-6>.
-/

public section

namespace PaperLib.SymplecticClifford

section StdSymplecticForm

/-- The standard symplectic bilinear form on `(σ →₀ R) × (σ →₀ R)` over a commutative ring `R`,
defined by `ω₀ (x₁, y₁) (x₂, y₂) = ∑ i, (x₁ i * y₂ i - y₁ i * x₂ i)`. -/
noncomputable def stdSymplecticForm (σ R : Type*) [CommRing R] :
    LinearMap.BilinForm R ((σ →₀ R) × (σ →₀ R)) :=
  LinearMap.mk₂ R
    (fun u v ↦ u.1.sum (fun i a ↦ a * v.2 i) - u.2.sum (fun i b ↦ b * v.1 i))
    (fun u₁ u₂ v ↦ by
      have h1 := Finsupp.sum_add_index' (f := u₁.1) (g := u₂.1) (h := fun i a ↦ a * v.2 i)
        (fun _ ↦ zero_mul _) (fun _ _ _ ↦ add_mul _ _ _)
      have h2 := Finsupp.sum_add_index' (f := u₁.2) (g := u₂.2) (h := fun i b ↦ b * v.1 i)
        (fun _ ↦ zero_mul _) (fun _ _ _ ↦ add_mul _ _ _)
      change _ = _; rw [Prod.fst_add, Prod.snd_add, h1, h2]; ring)
    (fun r u v ↦ by
      have h1 : (r • u.1).sum (fun i a ↦ a * v.2 i) = r * u.1.sum (fun i a ↦ a * v.2 i) := by
        rw [Finsupp.sum_smul_index' (fun _ ↦ zero_mul _)]
        simp only [smul_eq_mul, mul_assoc, ← Finsupp.mul_sum]
      have h2 : (r • u.2).sum (fun i b ↦ b * v.1 i) = r * u.2.sum (fun i b ↦ b * v.1 i) := by
        rw [Finsupp.sum_smul_index' (fun _ ↦ zero_mul _)]
        simp only [smul_eq_mul, mul_assoc, ← Finsupp.mul_sum]
      change _ = r • _; rw [Prod.smul_fst, Prod.smul_snd, h1, h2, smul_eq_mul]; ring)
    (fun u v₁ v₂ ↦ by
      simp only [Prod.fst_add, Prod.snd_add, Finsupp.coe_add, Pi.add_apply, mul_add,
        Finsupp.sum_add]
      ring)
    (fun r u v ↦ by
      simp only [Prod.smul_fst, Prod.smul_snd, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul,
        mul_left_comm, ← Finsupp.mul_sum]
      ring)

/-- Definitional formula for `SymplecticClifford.stdSymplecticForm`. -/
theorem stdSymplecticForm_def (σ R : Type*) [CommRing R] (u v : (σ →₀ R) × (σ →₀ R)) :
    stdSymplecticForm σ R u v =
      u.1.sum (fun i a ↦ a * v.2 i) - u.2.sum (fun i b ↦ b * v.1 i) := by
  unfold stdSymplecticForm; rfl

/-- Pointwise evaluation formula for `SymplecticClifford.stdSymplecticForm`. -/
@[simp, grind =]
theorem stdSymplecticForm_apply {σ R : Type*} [CommRing R] (u v : (σ →₀ R) × (σ →₀ R)) :
    stdSymplecticForm σ R u v =
      u.1.sum (fun i a ↦ a * v.2 i) - u.2.sum (fun i b ↦ b * v.1 i) := by
  unfold stdSymplecticForm; rfl

/-- The standard symplectic form on `(σ →₀ R) × (σ →₀ R)` is alternating. -/
theorem isAlt_stdSymplecticForm (σ R : Type*) [CommRing R] :
    (stdSymplecticForm σ R).IsAlt := by
  classical
  intro u
  rw [stdSymplecticForm_apply, sub_eq_zero]
  let s := u.1.support ∪ u.2.support
  have h1 : u.1.sum (fun i a ↦ a * u.2 i) = ∑ i ∈ s, u.1 i * u.2 i :=
    Finsupp.sum_of_support_subset u.1 Finset.subset_union_left _ fun _ _ ↦ zero_mul _
  have h2 : u.2.sum (fun i b ↦ b * u.1 i) = ∑ i ∈ s, u.2 i * u.1 i :=
    Finsupp.sum_of_support_subset u.2 Finset.subset_union_right _ fun _ _ ↦ zero_mul _
  rw [h1, h2]
  exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _

/-- The standard symplectic form on `(σ →₀ R) × (σ →₀ R)` is skew-symmetric. -/
theorem isSkewSymm_stdSymplecticForm (σ R : Type*) [CommRing R] :
    (stdSymplecticForm σ R).IsSkewSymm :=
  LinearMap.IsAlt.isSkewSymm (isAlt_stdSymplecticForm σ R)

/-- First family of standard symplectic basis vectors `eᵢ = (single i 1, 0)` in
`(σ →₀ R) × (σ →₀ R)`. -/
noncomputable def stdBasisE (σ R : Type*) [CommRing R] (i : σ) : (σ →₀ R) × (σ →₀ R) :=
  (Finsupp.single i 1, 0)

/-- Second family of standard symplectic basis vectors `fᵢ = (0, single i 1)` in
`(σ →₀ R) × (σ →₀ R)`. -/
noncomputable def stdBasisF (σ R : Type*) [CommRing R] (i : σ) : (σ →₀ R) × (σ →₀ R) :=
  (0, Finsupp.single i 1)

/-- Definitional formula for `SymplecticClifford.stdBasisE`. -/
theorem stdBasisE_def (σ R : Type*) [CommRing R] (i : σ) :
    stdBasisE σ R i = (Finsupp.single i 1, 0) := by
  unfold stdBasisE; rfl

/-- Definitional formula for `SymplecticClifford.stdBasisF`. -/
theorem stdBasisF_def (σ R : Type*) [CommRing R] (i : σ) :
    stdBasisF σ R i = (0, Finsupp.single i 1) := by
  unfold stdBasisF; rfl

/-- First coordinate of `stdBasisE σ R i`. -/
@[simp, grind =]
theorem stdBasisE_fst (σ R : Type*) [CommRing R] (i : σ) :
    (stdBasisE σ R i).1 = Finsupp.single i 1 := by
  unfold stdBasisE; rfl

/-- Second coordinate of `stdBasisE σ R i`. -/
@[simp, grind =]
theorem stdBasisE_snd (σ R : Type*) [CommRing R] (i : σ) :
    (stdBasisE σ R i).2 = 0 := by
  unfold stdBasisE; rfl

/-- First coordinate of `stdBasisF σ R i`. -/
@[simp, grind =]
theorem stdBasisF_fst (σ R : Type*) [CommRing R] (i : σ) :
    (stdBasisF σ R i).1 = 0 := by
  unfold stdBasisF; rfl

/-- Second coordinate of `stdBasisF σ R i`. -/
@[simp, grind =]
theorem stdBasisF_snd (σ R : Type*) [CommRing R] (i : σ) :
    (stdBasisF σ R i).2 = Finsupp.single i 1 := by
  unfold stdBasisF; rfl

/-- Standard symplectic pairing of two `e`-basis vectors vanishes: `ω₀(eᵢ, eⱼ) = 0`. -/
@[grind =]
theorem stdSymplecticForm_stdBasisE_stdBasisE (σ R : Type*) [CommRing R] (i j : σ) :
    stdSymplecticForm σ R (stdBasisE σ R i) (stdBasisE σ R j) = 0 := by
  simp [stdBasisE]

/-- Standard symplectic pairing of two `f`-basis vectors vanishes: `ω₀(fᵢ, fⱼ) = 0`. -/
@[grind =]
theorem stdSymplecticForm_stdBasisF_stdBasisF (σ R : Type*) [CommRing R] (i j : σ) :
    stdSymplecticForm σ R (stdBasisF σ R i) (stdBasisF σ R j) = 0 := by
  simp [stdBasisF]

/-- Diagonal pairing `ω₀(eᵢ, fᵢ) = 1` without requiring `[DecidableEq σ]`. -/
theorem stdSymplecticForm_stdBasisE_stdBasisF_self (σ R : Type*) [CommRing R] (i : σ) :
    stdSymplecticForm σ R (stdBasisE σ R i) (stdBasisF σ R i) = 1 := by
  simp [stdBasisE, stdBasisF]

/-- Off-diagonal pairing `ω₀(eᵢ, fⱼ) = 0` for `i ≠ j` without requiring `[DecidableEq σ]`. -/
theorem stdSymplecticForm_stdBasisE_stdBasisF_of_ne (σ R : Type*) [CommRing R] {i j : σ}
    (hij : i ≠ j) :
    stdSymplecticForm σ R (stdBasisE σ R i) (stdBasisF σ R j) = 0 := by
  simp [stdBasisE, stdBasisF, Finsupp.single_eq_of_ne hij]

/-- Diagonal pairing `ω₀(fᵢ, eᵢ) = -1` without requiring `[DecidableEq σ]`. -/
theorem stdSymplecticForm_stdBasisF_stdBasisE_self (σ R : Type*) [CommRing R] (i : σ) :
    stdSymplecticForm σ R (stdBasisF σ R i) (stdBasisE σ R i) = -1 := by
  simp [stdBasisE, stdBasisF]

/-- Off-diagonal pairing `ω₀(fᵢ, eⱼ) = 0` for `i ≠ j` without requiring `[DecidableEq σ]`. -/
theorem stdSymplecticForm_stdBasisF_stdBasisE_of_ne (σ R : Type*) [CommRing R] {i j : σ}
    (hij : i ≠ j) :
    stdSymplecticForm σ R (stdBasisF σ R i) (stdBasisE σ R j) = 0 := by
  simp [stdBasisE, stdBasisF, Finsupp.single_eq_of_ne hij]

/-- Kronecker-delta pairing `ω₀(eᵢ, fⱼ) = if i = j then 1 else 0`. -/
@[grind =]
theorem stdSymplecticForm_stdBasisE_stdBasisF (σ R : Type*) [DecidableEq σ] [CommRing R]
    (i j : σ) :
    stdSymplecticForm σ R (stdBasisE σ R i) (stdBasisF σ R j) = if i = j then 1 else 0 := by
  by_cases hij : i = j
  · subst hij; simp
  · simp [hij, stdSymplecticForm_stdBasisE_stdBasisF_of_ne σ R hij]

/-- Kronecker-delta pairing `ω₀(fᵢ, eⱼ) = if i = j then -1 else 0`. -/
@[grind =]
theorem stdSymplecticForm_stdBasisF_stdBasisE (σ R : Type*) [DecidableEq σ] [CommRing R]
    (i j : σ) :
    stdSymplecticForm σ R (stdBasisF σ R i) (stdBasisE σ R j) = if i = j then -1 else 0 := by
  by_cases hij : i = j
  · subst hij; simp
  · simp [hij, stdSymplecticForm_stdBasisF_stdBasisE_of_ne σ R hij]

/-- Finite-index standard symplectic form on `(σ → R) × (σ → R)` over a commutative ring `R`,
defined by `ω₀ (x₁, y₁) (x₂, y₂) = ∑ i, (x₁ i * y₂ i - y₁ i * x₂ i)`. -/
def stdSymplecticPiForm (σ R : Type*) [Fintype σ] [CommRing R] :
    LinearMap.BilinForm R ((σ → R) × (σ → R)) :=
  LinearMap.mk₂ R
    (fun u v ↦ ∑ i : σ, (u.1 i * v.2 i - u.2 i * v.1 i))
    (fun u₁ u₂ v ↦ by
      simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by ring)
    (fun r u v ↦ by
      simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by ring)
    (fun u v₁ v₂ ↦ by
      simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by ring)
    (fun r u v ↦ by
      simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by ring)

/-- Pointwise evaluation formula for `SymplecticClifford.stdSymplecticPiForm`. -/
@[simp, grind =]
theorem stdSymplecticPiForm_apply {σ R : Type*} [Fintype σ] [CommRing R]
    (u v : (σ → R) × (σ → R)) :
    stdSymplecticPiForm σ R u v = ∑ i : σ, (u.1 i * v.2 i - u.2 i * v.1 i) := by
  unfold stdSymplecticPiForm; rfl

/-- The finite-index standard symplectic form on `(σ → R) × (σ → R)` is alternating. -/
theorem isAlt_stdSymplecticPiForm (σ R : Type*) [Fintype σ] [CommRing R] :
    (stdSymplecticPiForm σ R).IsAlt := fun u ↦ by
  simp only [stdSymplecticPiForm_apply]
  exact Finset.sum_eq_zero fun i _ ↦ by ring

/-- The finite-index standard symplectic form on `(σ → R) × (σ → R)` is skew-symmetric. -/
theorem isSkewSymm_stdSymplecticPiForm (σ R : Type*) [Fintype σ] [CommRing R] :
    (stdSymplecticPiForm σ R).IsSkewSymm :=
  LinearMap.IsAlt.isSkewSymm (isAlt_stdSymplecticPiForm σ R)

/-- Canonical `R`-linear equivalence from `(σ → R) × (σ → R)` to `(σ →₀ R) × (σ →₀ R)` for a
finite index type `σ`. -/
noncomputable def stdSymplecticPiEquivFinsupp (σ R : Type*) [Fintype σ] [CommRing R] :
    ((σ → R) × (σ → R)) ≃ₗ[R] (σ →₀ R) × (σ →₀ R) :=
  (Finsupp.linearEquivFunOnFinite R R σ).symm.prodCongr
    (Finsupp.linearEquivFunOnFinite R R σ).symm

/-- Definitional formula for `SymplecticClifford.stdSymplecticPiEquivFinsupp`. -/
theorem stdSymplecticPiEquivFinsupp_def (σ R : Type*) [Fintype σ] [CommRing R] :
    stdSymplecticPiEquivFinsupp σ R =
      (Finsupp.linearEquivFunOnFinite R R σ).symm.prodCongr
        (Finsupp.linearEquivFunOnFinite R R σ).symm := by
  unfold stdSymplecticPiEquivFinsupp; rfl

/-- First coordinate of `stdSymplecticPiEquivFinsupp σ R u` evaluated at `i : σ`. -/
@[simp, grind =]
theorem stdSymplecticPiEquivFinsupp_fst_apply {σ R : Type*} [Fintype σ] [CommRing R]
    (u : (σ → R) × (σ → R)) (i : σ) :
    (stdSymplecticPiEquivFinsupp σ R u).1 i = u.1 i := by
  unfold stdSymplecticPiEquivFinsupp; rfl

/-- Second coordinate of `stdSymplecticPiEquivFinsupp σ R u` evaluated at `i : σ`. -/
@[simp, grind =]
theorem stdSymplecticPiEquivFinsupp_snd_apply {σ R : Type*} [Fintype σ] [CommRing R]
    (u : (σ → R) × (σ → R)) (i : σ) :
    (stdSymplecticPiEquivFinsupp σ R u).2 i = u.2 i := by
  unfold stdSymplecticPiEquivFinsupp; rfl

/-- First coordinate of `(stdSymplecticPiEquivFinsupp σ R).symm v`. -/
@[simp, grind =]
theorem stdSymplecticPiEquivFinsupp_symm_fst {σ R : Type*} [Fintype σ] [CommRing R]
    (v : (σ →₀ R) × (σ →₀ R)) :
    ((stdSymplecticPiEquivFinsupp σ R).symm v).1 = v.1 := by
  unfold stdSymplecticPiEquivFinsupp; rfl

/-- Second coordinate of `(stdSymplecticPiEquivFinsupp σ R).symm v`. -/
@[simp, grind =]
theorem stdSymplecticPiEquivFinsupp_symm_snd {σ R : Type*} [Fintype σ] [CommRing R]
    (v : (σ →₀ R) × (σ →₀ R)) :
    ((stdSymplecticPiEquivFinsupp σ R).symm v).2 = v.2 := by
  unfold stdSymplecticPiEquivFinsupp; rfl

/-- `stdSymplecticPiEquivFinsupp σ R` is an isometry from `stdSymplecticPiForm σ R` onto
`stdSymplecticForm σ R`. -/
@[grind =]
theorem stdSymplecticForm_stdSymplecticPiEquivFinsupp {σ R : Type*} [Fintype σ] [CommRing R]
    (u v : (σ → R) × (σ → R)) :
    stdSymplecticForm σ R (stdSymplecticPiEquivFinsupp σ R u)
        (stdSymplecticPiEquivFinsupp σ R v) =
      stdSymplecticPiForm σ R u v := by
  classical
  rw [stdSymplecticForm_apply, stdSymplecticPiForm_apply,
    Finsupp.sum_fintype _ _ (fun _ ↦ zero_mul _), Finsupp.sum_fintype _ _ (fun _ ↦ zero_mul _),
    Finset.sum_sub_distrib]
  rfl

/-- Canonical `R`-linear equivalence `(x, y) ↦ Sum.elim y x` identifying
`((Fin n → R) × (Fin n → R))` with `SymplecticModule.hyperbolicSpace R n`. -/
def stdSymplecticFinEquivHyperbolicSpace (R : Type*) [CommRing R] (n : ℕ) :
    ((Fin n → R) × (Fin n → R)) ≃ₗ[R] SymplecticModule.hyperbolicSpace R n where
  toFun u := Sum.elim u.2 u.1
  invFun w := (w ∘ Sum.inr, w ∘ Sum.inl)
  map_add' u v := funext fun x ↦ by rcases x with i | i <;> rfl
  map_smul' r u := funext fun x ↦ by rcases x with i | i <;> rfl
  left_inv _ := rfl
  right_inv w := funext fun x ↦ by rcases x with i | i <;> rfl

/-- Left-summand evaluation of `stdSymplecticFinEquivHyperbolicSpace R n`. -/
@[simp, grind =]
theorem stdSymplecticFinEquivHyperbolicSpace_inl {R : Type*} [CommRing R] {n : ℕ}
    (u : (Fin n → R) × (Fin n → R)) (i : Fin n) :
    stdSymplecticFinEquivHyperbolicSpace R n u (Sum.inl i) = u.2 i := by
  unfold stdSymplecticFinEquivHyperbolicSpace; rfl

/-- Right-summand evaluation of `stdSymplecticFinEquivHyperbolicSpace R n`. -/
@[simp, grind =]
theorem stdSymplecticFinEquivHyperbolicSpace_inr {R : Type*} [CommRing R] {n : ℕ}
    (u : (Fin n → R) × (Fin n → R)) (i : Fin n) :
    stdSymplecticFinEquivHyperbolicSpace R n u (Sum.inr i) = u.1 i := by
  unfold stdSymplecticFinEquivHyperbolicSpace; rfl

/-- First component of `(stdSymplecticFinEquivHyperbolicSpace R n).symm w`. -/
@[simp, grind =]
theorem stdSymplecticFinEquivHyperbolicSpace_symm_fst {R : Type*} [CommRing R] {n : ℕ}
    (w : SymplecticModule.hyperbolicSpace R n) :
    ((stdSymplecticFinEquivHyperbolicSpace R n).symm w).1 = w ∘ Sum.inr := by
  unfold stdSymplecticFinEquivHyperbolicSpace; rfl

/-- Second component of `(stdSymplecticFinEquivHyperbolicSpace R n).symm w`. -/
@[simp, grind =]
theorem stdSymplecticFinEquivHyperbolicSpace_symm_snd {R : Type*} [CommRing R] {n : ℕ}
    (w : SymplecticModule.hyperbolicSpace R n) :
    ((stdSymplecticFinEquivHyperbolicSpace R n).symm w).2 = w ∘ Sum.inl := by
  unfold stdSymplecticFinEquivHyperbolicSpace; rfl

/-- Pointwise evaluation formula for `stdSymplecticFinEquivHyperbolicSpace R n`. -/
theorem stdSymplecticFinEquivHyperbolicSpace_apply {R : Type*} [CommRing R] {n : ℕ}
    (u : (Fin n → R) × (Fin n → R)) :
    (stdSymplecticFinEquivHyperbolicSpace R n u : Fin n ⊕ Fin n → R) = Sum.elim u.2 u.1 := by
  unfold stdSymplecticFinEquivHyperbolicSpace; rfl

/-- `stdSymplecticFinEquivHyperbolicSpace R n` is an isometry from `stdSymplecticPiForm (Fin n) R`
onto `(SymplecticModule.hyperbolicSpace R n).form`. -/
@[simp, grind =]
theorem hyperbolicSpace_form_stdSymplecticFinEquivHyperbolicSpace {R : Type*} [CommRing R]
    {n : ℕ} (u v : (Fin n → R) × (Fin n → R)) :
    (SymplecticModule.hyperbolicSpace R n).form
        (stdSymplecticFinEquivHyperbolicSpace R n u)
        (stdSymplecticFinEquivHyperbolicSpace R n v) =
      stdSymplecticPiForm (Fin n) R u v := by
  rw [show (SymplecticModule.hyperbolicSpace R n).form
        (stdSymplecticFinEquivHyperbolicSpace R n u)
        (stdSymplecticFinEquivHyperbolicSpace R n v) =
      dotProduct (stdSymplecticFinEquivHyperbolicSpace R n u : Fin n ⊕ Fin n → R)
        ((Matrix.J (Fin n) R).mulVec (stdSymplecticFinEquivHyperbolicSpace R n v)) from
      SymplecticModule.hyperbolicSpace_form_apply (R := R) n _ _,
    stdSymplecticPiForm_apply]
  simp only [dotProduct, Matrix.mulVec, Matrix.J, Fintype.sum_sum_type,
    Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁,
    Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, Matrix.neg_apply, Matrix.one_apply, zero_mul,
    Finset.sum_const_zero, zero_add, add_zero, neg_mul, ite_mul, one_mul, Finset.sum_ite_eq,
    Finset.mem_univ, ↓reduceIte, Finset.sum_neg_distrib, mul_neg,
    stdSymplecticFinEquivHyperbolicSpace_inl, stdSymplecticFinEquivHyperbolicSpace_inr]
  simp only [sub_eq_add_neg, Finset.sum_add_distrib, Finset.sum_neg_distrib, add_comm]

end StdSymplecticForm

section WeylIsomorphism

private theorem prod_finsupp_linearMap_ext {σ R M : Type*} [CommRing R] [AddCommGroup M]
    [Module R M] {f g : ((σ →₀ R) × (σ →₀ R)) →ₗ[R] M}
    (he : ∀ i : σ, f (stdBasisE σ R i) = g (stdBasisE σ R i))
    (hf : ∀ i : σ, f (stdBasisF σ R i) = g (stdBasisF σ R i)) : f = g := by
  apply LinearMap.ext; rintro ⟨x, y⟩
  have hx : f (x, 0) = g (x, 0) := by
    change (f.comp (LinearMap.inl R (σ →₀ R) (σ →₀ R))) x =
      (g.comp (LinearMap.inl R (σ →₀ R) (σ →₀ R))) x
    congr 1; apply Finsupp.lhom_ext'; intro i; ext; exact he i
  have hy : f (0, y) = g (0, y) := by
    change (f.comp (LinearMap.inr R (σ →₀ R) (σ →₀ R))) y =
      (g.comp (LinearMap.inr R (σ →₀ R) (σ →₀ R))) y
    congr 1; apply Finsupp.lhom_ext'; intro i; ext; exact hf i
  have hxy : (x, y) = (x, (0 : σ →₀ R)) + ((0 : σ →₀ R), y) := by ext <;> simp
  rw [hxy, map_add, map_add, hx, hy]

private noncomputable def toWeylLinearMap (σ R : Type*) [CommRing R] :
    ((σ →₀ R) × (σ →₀ R)) →ₗ[R] WeylAlgebra R σ :=
  (Finsupp.lsum R fun i : σ ↦
      LinearMap.toSpanSingleton R (WeylAlgebra R σ) (WeylAlgebra.X R i)).comp
      (LinearMap.fst R (σ →₀ R) (σ →₀ R)) +
    (Finsupp.lsum R fun i : σ ↦
      LinearMap.toSpanSingleton R (WeylAlgebra R σ) (WeylAlgebra.D R i)).comp
      (LinearMap.snd R (σ →₀ R) (σ →₀ R))

private theorem toWeylLinearMap_stdBasisE {σ R : Type*} [CommRing R] (i : σ) :
    toWeylLinearMap σ R (stdBasisE σ R i) = WeylAlgebra.X R i := by
  simp [toWeylLinearMap, stdBasisE]

private theorem toWeylLinearMap_stdBasisF {σ R : Type*} [CommRing R] (i : σ) :
    toWeylLinearMap σ R (stdBasisF σ R i) = WeylAlgebra.D R i := by
  simp [toWeylLinearMap, stdBasisF]

private theorem toWeylLinearMap_comm {σ R : Type*} [CommRing R]
    (u v : (σ →₀ R) × (σ →₀ R)) :
    toWeylLinearMap σ R v * toWeylLinearMap σ R u -
        toWeylLinearMap σ R u * toWeylLinearMap σ R v =
      -(algebraMap R (WeylAlgebra R σ) (stdSymplecticForm σ R v u)) := by
  classical
  have hbasis : ∀ v₀ ∈ Set.range (stdBasisE σ R) ∪ Set.range (stdBasisF σ R),
      ∀ u₀ : (σ →₀ R) × (σ →₀ R),
        toWeylLinearMap σ R v₀ * toWeylLinearMap σ R u₀ -
          toWeylLinearMap σ R u₀ * toWeylLinearMap σ R v₀ =
        -(algebraMap R (WeylAlgebra R σ) (stdSymplecticForm σ R v₀ u₀)) := by
    intro v₀ hv₀ u₀
    have hlin :
        (LinearMap.mulLeft R (toWeylLinearMap σ R v₀) -
            LinearMap.mulRight R (toWeylLinearMap σ R v₀)).comp (toWeylLinearMap σ R) =
          -((Algebra.linearMap R (WeylAlgebra R σ)).comp (stdSymplecticForm σ R v₀)) := by
      apply prod_finsupp_linearMap_ext <;> intro k
      · rcases hv₀ with ⟨j, rfl⟩ | ⟨j, rfl⟩
        · simp only [LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.mulLeft_apply,
            LinearMap.mulRight_apply, toWeylLinearMap_stdBasisE, LinearMap.neg_apply,
            stdSymplecticForm_stdBasisE_stdBasisE, map_zero, neg_zero]
          rw [WeylAlgebra.X_mul_X j k, sub_self]
        · simp only [LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.mulLeft_apply,
            LinearMap.mulRight_apply, toWeylLinearMap_stdBasisF, toWeylLinearMap_stdBasisE,
            LinearMap.neg_apply, Algebra.linearMap_apply]
          by_cases hjk : j = k
          · subst hjk; rw [stdSymplecticForm_stdBasisF_stdBasisE_self, map_neg, map_one, neg_neg,
              WeylAlgebra.D_mul_X_sub_X_mul_D_self]
          · rw [stdSymplecticForm_stdBasisF_stdBasisE_of_ne σ R hjk, map_zero, neg_zero,
              WeylAlgebra.D_mul_X_of_ne hjk, sub_self]
      · rcases hv₀ with ⟨j, rfl⟩ | ⟨j, rfl⟩
        · simp only [LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.mulLeft_apply,
            LinearMap.mulRight_apply, toWeylLinearMap_stdBasisE, toWeylLinearMap_stdBasisF,
            LinearMap.neg_apply, Algebra.linearMap_apply]
          by_cases hjk : j = k
          · subst hjk; rw [stdSymplecticForm_stdBasisE_stdBasisF_self, map_one, ← neg_sub,
              WeylAlgebra.D_mul_X_sub_X_mul_D_self]
          · rw [stdSymplecticForm_stdBasisE_stdBasisF_of_ne σ R hjk, map_zero, neg_zero,
              WeylAlgebra.D_mul_X_of_ne (Ne.symm hjk), sub_self]
        · simp only [LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.mulLeft_apply,
            LinearMap.mulRight_apply, toWeylLinearMap_stdBasisF, LinearMap.neg_apply,
            stdSymplecticForm_stdBasisF_stdBasisF, map_zero, neg_zero]
          rw [WeylAlgebra.D_mul_D j k, sub_self]
    have hpt := LinearMap.congr_fun hlin u₀
    simpa only [LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.mulLeft_apply,
      LinearMap.mulRight_apply, LinearMap.neg_apply, Algebra.linearMap_apply] using hpt
  have hfull :
      (LinearMap.mulRight R (toWeylLinearMap σ R u) -
          LinearMap.mulLeft R (toWeylLinearMap σ R u)).comp (toWeylLinearMap σ R) =
        -((Algebra.linearMap R (WeylAlgebra R σ)).comp ((stdSymplecticForm σ R).flip u)) := by
    apply prod_finsupp_linearMap_ext
    · intro j
      simpa only [LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.mulRight_apply,
        LinearMap.mulLeft_apply, LinearMap.neg_apply, Algebra.linearMap_apply,
        LinearMap.BilinForm.flip_apply] using hbasis (stdBasisE σ R j) (Or.inl ⟨j, rfl⟩) u
    · intro j
      simpa only [LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.mulRight_apply,
        LinearMap.mulLeft_apply, LinearMap.neg_apply, Algebra.linearMap_apply,
        LinearMap.BilinForm.flip_apply] using hbasis (stdBasisF σ R j) (Or.inr ⟨j, rfl⟩) u
  have hpt := LinearMap.congr_fun hfull v
  simpa only [LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.mulRight_apply,
    LinearMap.mulLeft_apply, LinearMap.neg_apply, Algebra.linearMap_apply,
    LinearMap.BilinForm.flip_apply] using hpt

/-- Standard basis generators `ι _ (stdBasisE σ R i)` and `ι _ (stdBasisF σ R i)` form a Weyl
pair in `SymplecticClifford (stdSymplecticForm σ R)`. -/
theorem isWeylPair_stdBasis (σ R : Type*) [CommRing R] :
    IsWeylPair
      (fun i : σ ↦ ι (stdSymplecticForm σ R) (stdBasisE σ R i))
      (fun i : σ ↦ ι (stdSymplecticForm σ R) (stdBasisF σ R i)) := by
  refine ⟨fun i j ↦ ?_, fun i j ↦ ?_, fun i j hij ↦ ?_, fun i ↦ ?_⟩
  · have h := ι_mul_ι_sub_ι_mul_ι (ω := stdSymplecticForm σ R) (stdBasisE σ R i) (stdBasisE σ R j)
    simpa [stdSymplecticForm_stdBasisE_stdBasisE, sub_eq_zero] using h
  · have h := ι_mul_ι_sub_ι_mul_ι (ω := stdSymplecticForm σ R) (stdBasisF σ R i) (stdBasisF σ R j)
    simpa [stdSymplecticForm_stdBasisF_stdBasisF, sub_eq_zero] using h
  · have h := ι_mul_ι_sub_ι_mul_ι (ω := stdSymplecticForm σ R) (stdBasisF σ R i) (stdBasisE σ R j)
    simpa [stdSymplecticForm_stdBasisF_stdBasisE_of_ne σ R hij, sub_eq_zero] using h
  · have h := ι_mul_ι_sub_ι_mul_ι (ω := stdSymplecticForm σ R) (stdBasisF σ R i) (stdBasisE σ R i)
    rw [stdSymplecticForm_stdBasisF_stdBasisE_self, map_neg, map_one, neg_neg] at h
    exact eq_add_of_sub_eq' h

/-- Canonical `R`-algebra isomorphism identifying the symplectic Clifford algebra of the standard
symplectic space `(σ →₀ R) × (σ →₀ R)` with the Weyl algebra `WeylAlgebra R σ`, sending
`ι _ (stdBasisE σ R i)` to `WeylAlgebra.X R i` and `ι _ (stdBasisF σ R i)` to
`WeylAlgebra.D R i`. -/
noncomputable def weylAlgEquiv (σ R : Type*) [CommRing R] :
    SymplecticClifford (stdSymplecticForm σ R) ≃ₐ[R] WeylAlgebra R σ :=
  AlgEquiv.ofAlgHom
    (lift (stdSymplecticForm σ R) ⟨toWeylLinearMap σ R, toWeylLinearMap_comm⟩)
    (WeylAlgebra.lift R
      ⟨(fun i ↦ ι (stdSymplecticForm σ R) (stdBasisE σ R i),
        fun i ↦ ι (stdSymplecticForm σ R) (stdBasisF σ R i)), isWeylPair_stdBasis σ R⟩)
    (WeylAlgebra.algHom_ext
      (fun i ↦ by rw [AlgHom.comp_apply, WeylAlgebra.lift_X, lift_ι, toWeylLinearMap_stdBasisE,
        AlgHom.id_apply])
      (fun i ↦ by rw [AlgHom.comp_apply, WeylAlgebra.lift_D, lift_ι, toWeylLinearMap_stdBasisF,
        AlgHom.id_apply]))
    (algHom_ext <| prod_finsupp_linearMap_ext
      (fun i ↦ by simp only [AlgHom.comp_toLinearMap, LinearMap.comp_apply,
        AlgHom.toLinearMap_apply, lift_ι, toWeylLinearMap_stdBasisE, WeylAlgebra.lift_X,
        AlgHom.id_apply])
      (fun i ↦ by simp only [AlgHom.comp_toLinearMap, LinearMap.comp_apply,
        AlgHom.toLinearMap_apply, lift_ι, toWeylLinearMap_stdBasisF, WeylAlgebra.lift_D,
        AlgHom.id_apply]))

/-- `weylAlgEquiv σ R` sends `ι _ (stdBasisE σ R i)` to `WeylAlgebra.X R i`. -/
@[simp, grind =]
theorem weylAlgEquiv_ι_stdBasisE {σ R : Type*} [CommRing R] (i : σ) :
    weylAlgEquiv σ R (ι (stdSymplecticForm σ R) (stdBasisE σ R i)) = WeylAlgebra.X R i := by
  change lift (stdSymplecticForm σ R) ⟨toWeylLinearMap σ R, toWeylLinearMap_comm⟩ _ = _
  rw [lift_ι, toWeylLinearMap_stdBasisE]

/-- `weylAlgEquiv σ R` sends `ι _ (stdBasisF σ R i)` to `WeylAlgebra.D R i`. -/
@[simp, grind =]
theorem weylAlgEquiv_ι_stdBasisF {σ R : Type*} [CommRing R] (i : σ) :
    weylAlgEquiv σ R (ι (stdSymplecticForm σ R) (stdBasisF σ R i)) = WeylAlgebra.D R i := by
  change lift (stdSymplecticForm σ R) ⟨toWeylLinearMap σ R, toWeylLinearMap_comm⟩ _ = _
  rw [lift_ι, toWeylLinearMap_stdBasisF]

/-- `(weylAlgEquiv σ R).symm` sends `WeylAlgebra.X R i` to `ι _ (stdBasisE σ R i)`. -/
@[simp, grind =]
theorem weylAlgEquiv_symm_X {σ R : Type*} [CommRing R] (i : σ) :
    (weylAlgEquiv σ R).symm (WeylAlgebra.X R i) =
      ι (stdSymplecticForm σ R) (stdBasisE σ R i) :=
  (weylAlgEquiv σ R).injective (by simp)

/-- `(weylAlgEquiv σ R).symm` sends `WeylAlgebra.D R i` to `ι _ (stdBasisF σ R i)`. -/
@[simp, grind =]
theorem weylAlgEquiv_symm_D {σ R : Type*} [CommRing R] (i : σ) :
    (weylAlgEquiv σ R).symm (WeylAlgebra.D R i) =
      ι (stdSymplecticForm σ R) (stdBasisF σ R i) :=
  (weylAlgEquiv σ R).injective (by simp)

/-- Definitional formula characterizing `(SymplecticClifford.weylAlgEquiv σ R).symm` via
`WeylAlgebra.lift`. -/
theorem weylAlgEquiv_def (σ R : Type*) [CommRing R] :
    (weylAlgEquiv σ R).symm.toAlgHom =
      WeylAlgebra.lift R
        ⟨(fun i ↦ ι (stdSymplecticForm σ R) (stdBasisE σ R i),
          fun i ↦ ι (stdSymplecticForm σ R) (stdBasisF σ R i)), isWeylPair_stdBasis σ R⟩ := by
  ext i <;> simp

/-- Finite-index specialization of `SymplecticClifford.weylAlgEquiv` identifying
`SymplecticClifford (stdSymplecticPiForm σ R)` with `WeylAlgebra R σ`. -/
noncomputable def weylAlgEquivPi (σ R : Type*) [Fintype σ] [CommRing R] :
    SymplecticClifford (stdSymplecticPiForm σ R) ≃ₐ[R] WeylAlgebra R σ :=
  (equiv (stdSymplecticPiEquivFinsupp σ R)
      (fun u v ↦ stdSymplecticForm_stdSymplecticPiEquivFinsupp v u)).trans
    (weylAlgEquiv σ R)

/-- Definitional formula for `SymplecticClifford.weylAlgEquivPi`. -/
theorem weylAlgEquivPi_def (σ R : Type*) [Fintype σ] [CommRing R] :
    weylAlgEquivPi σ R =
      (equiv (stdSymplecticPiEquivFinsupp σ R)
          (fun u v ↦ stdSymplecticForm_stdSymplecticPiEquivFinsupp v u)).trans
        (weylAlgEquiv σ R) := by
  unfold weylAlgEquivPi; rfl

/-- `weylAlgEquivPi σ R` sends `ι _ (Pi.single i 1, 0)` to `WeylAlgebra.X R i`. -/
@[simp, grind =]
theorem weylAlgEquivPi_ι_single_left {σ R : Type*} [Fintype σ] [DecidableEq σ] [CommRing R]
    (i : σ) :
    weylAlgEquivPi σ R (ι (stdSymplecticPiForm σ R) (Pi.single i 1, 0)) =
      WeylAlgebra.X R i := by
  rw [weylAlgEquivPi_def, AlgEquiv.trans_apply, equiv_ι]
  have h : stdSymplecticPiEquivFinsupp σ R (Pi.single i 1, 0) = stdBasisE σ R i := by
    ext j <;> simp [Pi.single_apply, Finsupp.single_apply, eq_comm]
  rw [h, weylAlgEquiv_ι_stdBasisE]

/-- `weylAlgEquivPi σ R` sends `ι _ (0, Pi.single i 1)` to `WeylAlgebra.D R i`. -/
@[simp, grind =]
theorem weylAlgEquivPi_ι_single_right {σ R : Type*} [Fintype σ] [DecidableEq σ] [CommRing R]
    (i : σ) :
    weylAlgEquivPi σ R (ι (stdSymplecticPiForm σ R) (0, Pi.single i 1)) =
      WeylAlgebra.D R i := by
  rw [weylAlgEquivPi_def, AlgEquiv.trans_apply, equiv_ι]
  have h : stdSymplecticPiEquivFinsupp σ R (0, Pi.single i 1) = stdBasisF σ R i := by
    ext j <;> simp [Pi.single_apply, Finsupp.single_apply, eq_comm]
  rw [h, weylAlgEquiv_ι_stdBasisF]

/-- `(weylAlgEquivPi σ R).symm` sends `WeylAlgebra.X R i` to `ι _ (Pi.single i 1, 0)`. -/
@[simp, grind =]
theorem weylAlgEquivPi_symm_X {σ R : Type*} [Fintype σ] [DecidableEq σ] [CommRing R] (i : σ) :
    (weylAlgEquivPi σ R).symm (WeylAlgebra.X R i) =
      ι (stdSymplecticPiForm σ R) (Pi.single i 1, 0) :=
  (weylAlgEquivPi σ R).injective (by simp)

/-- `(weylAlgEquivPi σ R).symm` sends `WeylAlgebra.D R i` to `ι _ (0, Pi.single i 1)`. -/
@[simp, grind =]
theorem weylAlgEquivPi_symm_D {σ R : Type*} [Fintype σ] [DecidableEq σ] [CommRing R] (i : σ) :
    (weylAlgEquivPi σ R).symm (WeylAlgebra.D R i) =
      ι (stdSymplecticPiForm σ R) (0, Pi.single i 1) :=
  (weylAlgEquivPi σ R).injective (by simp)

/-- Canonical `R`-algebra isomorphism identifying
`SymplecticClifford (SymplecticModule.hyperbolicSpace R n).form` with `WeylAlgebra R (Fin n)`. -/
noncomputable def weylAlgEquivHyperbolicSpace (R : Type*) [CommRing R] (n : ℕ) :
    SymplecticClifford (SymplecticModule.hyperbolicSpace R n).form ≃ₐ[R]
      WeylAlgebra R (Fin n) :=
  (equiv (ω₁ := (SymplecticModule.hyperbolicSpace R n).form)
      (ω₂ := stdSymplecticPiForm (Fin n) R)
      (stdSymplecticFinEquivHyperbolicSpace R n).symm (fun u v ↦ by
        rw [← hyperbolicSpace_form_stdSymplecticFinEquivHyperbolicSpace
          ((stdSymplecticFinEquivHyperbolicSpace R n).symm v)
          ((stdSymplecticFinEquivHyperbolicSpace R n).symm u),
          LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply])).trans
    (weylAlgEquivPi (Fin n) R)

/-- Definitional formula for `SymplecticClifford.weylAlgEquivHyperbolicSpace`. -/
theorem weylAlgEquivHyperbolicSpace_def (R : Type*) [CommRing R] (n : ℕ) :
    weylAlgEquivHyperbolicSpace R n =
      (equiv (ω₁ := (SymplecticModule.hyperbolicSpace R n).form)
          (ω₂ := stdSymplecticPiForm (Fin n) R)
          (stdSymplecticFinEquivHyperbolicSpace R n).symm (fun u v ↦ by
            rw [← hyperbolicSpace_form_stdSymplecticFinEquivHyperbolicSpace
              ((stdSymplecticFinEquivHyperbolicSpace R n).symm v)
              ((stdSymplecticFinEquivHyperbolicSpace R n).symm u),
              LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply])).trans
        (weylAlgEquivPi (Fin n) R) := by
  unfold weylAlgEquivHyperbolicSpace; rfl

/-- `weylAlgEquivHyperbolicSpace R n` sends `ι _ (Pi.single (Sum.inr i) 1)` to
`WeylAlgebra.X R i`. -/
@[simp, grind =]
theorem weylAlgEquivHyperbolicSpace_ι_inr {R : Type*} [CommRing R] {n : ℕ} (i : Fin n) :
    weylAlgEquivHyperbolicSpace R n
        (ι (SymplecticModule.hyperbolicSpace R n).form
          (Pi.single (Sum.inr i) 1 : Fin n ⊕ Fin n → R)) =
      WeylAlgebra.X R i := by
  have hv : ι (SymplecticModule.hyperbolicSpace R n).form
      (Pi.single (Sum.inr i) 1 : Fin n ⊕ Fin n → R) =
      ι (SymplecticModule.hyperbolicSpace R n).form
        (stdSymplecticFinEquivHyperbolicSpace R n (Pi.single i 1, 0)) :=
    congrArg (ι (SymplecticModule.hyperbolicSpace R n).form)
      (funext fun j ↦ by rcases j with j | j <;> simp [Pi.single_apply])
  rw [hv, weylAlgEquivHyperbolicSpace_def, AlgEquiv.trans_apply, equiv_ι,
    LinearEquiv.symm_apply_apply, weylAlgEquivPi_ι_single_left]

/-- `weylAlgEquivHyperbolicSpace R n` sends `ι _ (Pi.single (Sum.inl i) 1)` to
`WeylAlgebra.D R i`. -/
@[simp, grind =]
theorem weylAlgEquivHyperbolicSpace_ι_inl {R : Type*} [CommRing R] {n : ℕ} (i : Fin n) :
    weylAlgEquivHyperbolicSpace R n
        (ι (SymplecticModule.hyperbolicSpace R n).form
          (Pi.single (Sum.inl i) 1 : Fin n ⊕ Fin n → R)) =
      WeylAlgebra.D R i := by
  have hv : ι (SymplecticModule.hyperbolicSpace R n).form
      (Pi.single (Sum.inl i) 1 : Fin n ⊕ Fin n → R) =
      ι (SymplecticModule.hyperbolicSpace R n).form
        (stdSymplecticFinEquivHyperbolicSpace R n (0, Pi.single i 1)) :=
    congrArg (ι (SymplecticModule.hyperbolicSpace R n).form)
      (funext fun j ↦ by rcases j with j | j <;> simp [Pi.single_apply])
  rw [hv, weylAlgEquivHyperbolicSpace_def, AlgEquiv.trans_apply, equiv_ι,
    LinearEquiv.symm_apply_apply, weylAlgEquivPi_ι_single_right]

/-- `(weylAlgEquivHyperbolicSpace R n).symm` sends `WeylAlgebra.X R i` to
`ι _ (Pi.single (Sum.inr i) 1)`. -/
@[simp, grind =]
theorem weylAlgEquivHyperbolicSpace_symm_X {R : Type*} [CommRing R] {n : ℕ} (i : Fin n) :
    (weylAlgEquivHyperbolicSpace R n).symm (WeylAlgebra.X R i) =
      ι (SymplecticModule.hyperbolicSpace R n).form
        (Pi.single (Sum.inr i) 1 : Fin n ⊕ Fin n → R) :=
  (weylAlgEquivHyperbolicSpace R n).injective (by simp)

/-- `(weylAlgEquivHyperbolicSpace R n).symm` sends `WeylAlgebra.D R i` to
`ι _ (Pi.single (Sum.inl i) 1)`. -/
@[simp, grind =]
theorem weylAlgEquivHyperbolicSpace_symm_D {R : Type*} [CommRing R] {n : ℕ} (i : Fin n) :
    (weylAlgEquivHyperbolicSpace R n).symm (WeylAlgebra.D R i) =
      ι (SymplecticModule.hyperbolicSpace R n).form
        (Pi.single (Sum.inl i) 1 : Fin n ⊕ Fin n → R) :=
  (weylAlgEquivHyperbolicSpace R n).injective (by simp)

end WeylIsomorphism

section DarbouxAndInfiniteDim

section Field

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- **Darboux reduction**: for any nondegenerate alternating bilinear form `ω` on a
finite-dimensional `K`-vector space `V`, `Module.finrank K V = 2 * n` and
`SymplecticClifford ω` is isomorphic as a `K`-algebra to `WeylAlgebra K (Fin n)`. -/
theorem exists_algEquiv_weylAlgebra_of_nondegenerate [FiniteDimensional K V]
    {ω : LinearMap.BilinForm K V} (hAlt : ω.IsAlt) (hnd : ω.Nondegenerate) :
    ∃ n : ℕ, Module.finrank K V = 2 * n ∧
      Nonempty (SymplecticClifford ω ≃ₐ[K] WeylAlgebra K (Fin n)) := by
  obtain ⟨n, b, hb⟩ := LinearMap.BilinForm.IsAlt.exists_basis_toMatrix_eq_J hAlt hnd
  refine ⟨n, ?_, ⟨?_⟩⟩
  · rw [Module.finrank_eq_card_basis b, Fintype.card_sum, Fintype.card_fin, two_mul]
  · let eLin : V ≃ₗ[K] SymplecticModule.hyperbolicSpace K n := b.equivFun
    have hiso : ∀ u v : V,
        (SymplecticModule.hyperbolicSpace K n).form (eLin v) (eLin u) = ω v u := by
      intro u v
      change (SymplecticModule.hyperbolicSpace K n).form (b.equivFun v) (b.equivFun u) = ω v u
      rw [SymplecticModule.hyperbolicSpace_form_apply, ← hb,
        LinearMap.BilinForm.dotProduct_toMatrix_mulVec b ω,
        LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply]
    exact (equiv eLin hiso).trans (weylAlgEquivHyperbolicSpace K n)

/-- Positive-rank Darboux reduction when `V` is nontrivial. -/
theorem exists_algEquiv_weylAlgebra_of_nondegenerate_of_nontrivial [FiniteDimensional K V]
    [Nontrivial V] {ω : LinearMap.BilinForm K V} (hAlt : ω.IsAlt) (hnd : ω.Nondegenerate) :
    ∃ n : ℕ, 1 ≤ n ∧ Module.finrank K V = 2 * n ∧
      Nonempty (SymplecticClifford ω ≃ₐ[K] WeylAlgebra K (Fin n)) := by
  obtain ⟨n, hdim, hne⟩ := exists_algEquiv_weylAlgebra_of_nondegenerate hAlt hnd
  have hpos : 0 < Module.finrank K V := Module.finrank_pos
  exact ⟨n, by omega, hdim, hne⟩

/-- The symplectic Clifford algebra of a nondegenerate alternating form on a finite-dimensional
vector space over a field `K` is nontrivial. -/
theorem nontrivial_of_isAlt_nondegenerate [FiniteDimensional K V]
    {ω : LinearMap.BilinForm K V} (hAlt : ω.IsAlt) (hnd : ω.Nondegenerate) :
    Nontrivial (SymplecticClifford ω) := by
  obtain ⟨n, -, ⟨e⟩⟩ := exists_algEquiv_weylAlgebra_of_nondegenerate hAlt hnd
  exact e.symm.injective.nontrivial

/-- **Wintner–Wielandt trace obstruction**: over a characteristic-zero field `K`, for a
nondegenerate alternating form `ω` on a nontrivial finite-dimensional `K`-space `V`, there is no
`K`-algebra homomorphism from `SymplecticClifford ω` into `Module.End K M` for any nontrivial
finite-dimensional `K`-space `M`. -/
theorem isEmpty_algHom_end_charZero [CharZero K] [FiniteDimensional K V] [Nontrivial V]
    {ω : LinearMap.BilinForm K V} (hAlt : ω.IsAlt) (hnd : ω.Nondegenerate)
    (M : Type*) [AddCommGroup M] [Module K M] [FiniteDimensional K M] [Nontrivial M] :
    IsEmpty (SymplecticClifford ω →ₐ[K] Module.End K M) := by
  obtain ⟨n, hn, -, ⟨e⟩⟩ :=
    exists_algEquiv_weylAlgebra_of_nondegenerate_of_nontrivial hAlt hnd
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  exact ⟨fun F ↦ (WeylAlgebra.isEmpty_algHom_end_of_charZero K M (Fin (m + 1))).false
    (F.comp e.symm.toAlgHom)⟩

/-- **Characteristic-zero infinite dimensionality**: for every alternating bilinear form `ω`
(possibly degenerate or zero) on a nontrivial finite-dimensional vector space `V` over a
characteristic-zero field `K`, `SymplecticClifford ω` is infinite-dimensional over `K`. -/
theorem not_finiteDimensional_charZero [CharZero K] [FiniteDimensional K V] [Nontrivial V]
    {ω : LinearMap.BilinForm K V} (hAlt : ω.IsAlt) :
    ¬ FiniteDimensional K (SymplecticClifford ω) := by
  intro hfin
  by_cases hω : ω = 0
  · subst hω
    let b := Module.finBasis K V
    let i₀ : Fin (Module.finrank K V) := ⟨0, Module.finrank_pos⟩
    let φ : V →ₗ[K] K := b.coord i₀
    let ψ : SymplecticClifford (0 : LinearMap.BilinForm K V) →ₐ[K] Polynomial K :=
      (SymmetricAlgebra.lift (φ.smulRight Polynomial.X)).comp
        (zeroEquivSymmetricAlgebra K V).toAlgHom
    have hψ_ι : ψ (ι (0 : LinearMap.BilinForm K V) (b i₀)) = Polynomial.X := by
      simp [ψ, φ]
    have hcomp : ψ.comp (Polynomial.aeval (ι (0 : LinearMap.BilinForm K V) (b i₀))) =
        AlgHom.id K (Polynomial K) :=
      Polynomial.algHom_ext (by simp [hψ_ι])
    have hsurj : Function.Surjective ψ := fun p ↦
      ⟨Polynomial.aeval (ι (0 : LinearMap.BilinForm K V) (b i₀)) p, AlgHom.congr_fun hcomp p⟩
    have hpoly : FiniteDimensional K (Polynomial K) :=
      Module.Finite.of_surjective ψ.toLinearMap hsurj
    have hfinNat : Finite ℕ := Module.Finite.finite_basis (Polynomial.basisMonomials K)
    exact not_finite (α := ℕ)
  · have hker_ne_top : LinearMap.ker ω ≠ ⊤ := fun htop ↦ hω <| by
      ext x y; exact LinearMap.congr_fun (LinearMap.mem_ker.mp (htop.symm ▸ Submodule.mem_top)) y
    have hq_nt : Nontrivial (V ⧸ LinearMap.ker ω) :=
      Submodule.Quotient.nontrivial_iff.mpr hker_ne_top
    let ωbar : LinearMap.BilinForm K (V ⧸ LinearMap.ker ω) := hAlt.isRefl.quotientKer
    have hbar_alt : ωbar.IsAlt := hAlt.isRefl.isAlt_quotientKer_iff.mpr hAlt
    have hbar_nd : ωbar.Nondegenerate := hAlt.isRefl.nondegenerate_quotientKer
    let π : SymplecticClifford ω →ₐ[K] SymplecticClifford ωbar :=
      map (LinearMap.ker ω).mkQ (fun _ _ ↦ rfl)
    have hq_fin : FiniteDimensional K (SymplecticClifford ωbar) :=
      Module.Finite.of_surjective π.toLinearMap
        (map_surjective (LinearMap.ker ω).mkQ (fun _ _ ↦ rfl) (Submodule.mkQ_surjective _))
    have hq_nt_alg : Nontrivial (SymplecticClifford ωbar) :=
      nontrivial_of_isAlt_nondegenerate hbar_alt hbar_nd
    exact (isEmpty_algHom_end_charZero hbar_alt hbar_nd (SymplecticClifford ωbar)).false
      (Algebra.lmul K (SymplecticClifford ωbar))

/-- **Orthogonal Clifford finite-dimensionality contrast**: for every quadratic form `Q` on a
finite-dimensional `K`-vector space `V`, `CliffordAlgebra Q` is finite-dimensional over `K`. -/
theorem finiteDimensional_cliffordAlgebra [FiniteDimensional K V] (Q : QuadraticForm K V) :
    FiniteDimensional K (CliffordAlgebra Q) := by
  let b := Module.finBasis K V
  obtain ⟨B, hB⟩ := LinearMap.BilinMap.toQuadraticMap_surjective (-Q)
  exact Module.Finite.of_basis (CliffordAlgebra.charFreeBasis Q b (hB.trans (zero_sub Q).symm))

/-- **Orthogonal Clifford dimension formula**: for every quadratic form `Q` on a
finite-dimensional `K`-vector space `V`, `Module.finrank K (CliffordAlgebra Q) =
2 ^ Module.finrank K V`. -/
theorem finrank_cliffordAlgebra_eq_two_pow [FiniteDimensional K V] (Q : QuadraticForm K V) :
    Module.finrank K (CliffordAlgebra Q) = 2 ^ Module.finrank K V := by
  let b := Module.finBasis K V
  obtain ⟨B, hB⟩ := LinearMap.BilinMap.toQuadraticMap_surjective (-Q)
  rw [Module.finrank_eq_card_basis
    (CliffordAlgebra.charFreeBasis Q b (hB.trans (zero_sub Q).symm))]
  exact CliffordAlgebra.card_charFreeBasis_index (Module.finrank K V)

end Field

/-- Characteristic-`2` sharpness witness for `isEmpty_algHom_end_charZero`: over `ZMod 2`,
`SymplecticClifford (stdSymplecticPiForm Unit (ZMod 2))` admits a `ZMod 2`-algebra homomorphism into
`Module.End (ZMod 2) (Fin 2 → ZMod 2)`. -/
theorem nonempty_algHom_end_zmod_two :
    Nonempty
      (SymplecticClifford (stdSymplecticPiForm Unit (ZMod 2)) →ₐ[ZMod 2]
        Module.End (ZMod 2) (Fin 2 → ZMod 2)) := by
  let e : Matrix (Fin 2) (Fin 2) (ZMod 2) ≃ₐ[ZMod 2] Module.End (ZMod 2) (Fin 2 → ZMod 2) :=
    (LinearMap.toMatrixAlgEquiv' (R := ZMod 2) (n := Fin 2)).symm
  let w : WeylAlgebra (ZMod 2) Unit →ₐ[ZMod 2] Matrix (Fin 2) (Fin 2) (ZMod 2) :=
    WeylAlgebra.lift (ZMod 2) ⟨(charTwoMatrixX, charTwoMatrixD), isWeylPair_charTwoMatrix⟩
  exact ⟨(e.toAlgHom.comp w).comp (weylAlgEquivPi Unit (ZMod 2)).toAlgHom⟩

end DarbouxAndInfiniteDim

end PaperLib.SymplecticClifford
