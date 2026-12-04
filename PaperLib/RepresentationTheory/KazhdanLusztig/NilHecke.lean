module

public import TauCeti.LinearAlgebra.SymmetricAlgebra.DividedDifference

/-!
# Nil-Hecke Demazure Operators, Frobenius Rank-Two Splittings, and KLR Parameter Matrices

This module develops nil-Hecke Demazure divided-difference operators on commutative rings, bridges
them directly to `SymmetricAlgebra.dividedDifference` in `TauCeti`, proves the characteristic-free
Soergel / Elias–Williamson rank-two Frobenius decomposition over the invariant subring when an
element of Demazure value `1` exists, and establishes skew-symmetry of Khovanov–Lauda–Rouquier (KLR)
braid divided-difference matrices:

1. **Nil-Hecke Demazure operators (`NilHecke.IsDemazureOperator`, `NilHecke.DemazureOperator`)**:
   characteristic mixin class and bundled structure for pairs `(s, ∂)` consisting of a ring
   involution `s : R →+* R` and an additive operator `∂ : R →+ R` with `s`-invariant image,
   vanishing on the invariant subring `R^s = {a ∈ R | s a = a}`, and twisted Leibniz rule
   `∂ (f * g) = ∂ f * g + s f * ∂ g`, together with nilpotency `∂ ∘ ∂ = 0`, `R^s`-linearity,
   difference-product symmetry `(f - s f) * ∂ g = (g - s g) * ∂ f`, skew-symmetry `∂ (s f) = -∂ f`,
   and the coordinate-swap realization `NilHecke.DemazureOperator.prodSwap` on `A × A`.
2. **Direct `TauCeti` symmetric-algebra bridge (`NilHecke.DemazureOperator.ofSymmetricAlgebra`)**:
   for an involutive `R`-linear endomorphism `σ : M →ₗ[R] M` with `σ ℓ = -ℓ`, `m - σ m ∈ R ∙ ℓ`,
   and `IsLeftRegular (SymmetricAlgebra.ι R M ℓ)`, packages `SymmetricAlgebra.map R σ` and
   `SymmetricAlgebra.dividedDifference σ ℓ hσ hℓ` as a bundled `NilHecke.DemazureOperator`.
3. **Characteristic-free Frobenius rank-two decomposition (`NilHecke.DemazureOperator.rankTwoEquiv`,
   `NilHecke.DemazureOperator.rankTwoBasis`)**: when `Λ ∈ R` satisfies `∂ Λ = 1`, proves that
   `∂ g = 0 ↔ s g = g` in arbitrary characteristic and constructs the explicit `R^s`-linear
   isomorphism `(R^s × R^s) ≃ₗ[R^s] R` sending `(g₀, g₁) ↦ g₀ + g₁ * Λ` and the `Fin 2`-indexed
   `R^s`-basis `{1, Λ}`, yielding `Module.finrank D.invariantSubring R = 2` for `[Nontrivial R]`.
4. **Symmetric KLR parameter matrices and skew-symmetric braid matrices
   (`NilHecke.IsParameterMatrix`, `NilHecke.DemazureOperator.braidMatrix`)**: mixin class asserting
   diagonal vanishing `Q i i = 0` and twisted transpose symmetry `Q j i = σ (Q i j)`, closure under
   addition, negation, subtraction, principal submatrices, equivariant scalar multiplication, and
   equivariant base change, skew-symmetry `(D.braidMatrix Q)ᵀ = -D.braidMatrix Q`, and `2 × 2`
   coordinate-swap witnesses.

## Main declarations

* `NilHecke.IsDemazureOperator`, `NilHecke.DemazureOperator`,
  `NilHecke.DemazureOperator.ofIsDemazureOperator`: characteristic mixin and bundled nil-Hecke
  Demazure operators.
* `NilHecke.DemazureOperator.sRingEquiv`, `NilHecke.DemazureOperator.invariantSubring`,
  `NilHecke.DemazureOperator.demazureLinearMap`: induced ring automorphism, invariant subring `R^s`,
  and `R^s`-linear Demazure operator.
* `NilHecke.DemazureOperator.demazure_one`, `NilHecke.DemazureOperator.demazure_demazure`,
  `NilHecke.DemazureOperator.demazure_mul_symm`,
  `NilHecke.DemazureOperator.sub_s_mul_demazure_comm`, `NilHecke.DemazureOperator.demazure_s`:
  nilpotency, symmetric Leibniz, and skew-symmetry identities.
* `NilHecke.DemazureOperator.prodSwap`, `NilHecke.DemazureOperator.ofSymmetricAlgebra`:
  coordinate-swap Demazure operator on `A × A` and direct bridge from
  `SymmetricAlgebra.dividedDifference`.
* `NilHecke.DemazureOperator.s_eq_of_demazure_eq_zero`,
  `NilHecke.DemazureOperator.rankTwoEquiv`, `NilHecke.DemazureOperator.rankTwoBasis`,
  `NilHecke.DemazureOperator.finrank_eq_two`: characteristic-free kernel invariance and Frobenius
  rank-two decomposition `R ≃ₗ[R^s] R^s × R^s` when `D.demazure Λ = 1`.
* `NilHecke.IsParameterMatrix`, `NilHecke.IsParameterMatrix.apply_self`,
  `NilHecke.IsParameterMatrix.transpose_eq_map`, `NilHecke.IsParameterMatrix.map`,
  `NilHecke.IsParameterMatrix.smul`, `NilHecke.DemazureOperator.braidMatrix`,
  `NilHecke.DemazureOperator.transpose_braidMatrix`, `NilHecke.prodSwapParamMatrix`: KLR parameter
  matrices, closure and base-change API, and skew-symmetry of braid divided-difference matrices.
-/

@[expose] public section

section DemazureClass

namespace NilHecke

variable {R : Type*} [CommRing R]

/-- Let `R` be a commutative ring. A ring endomorphism `s : R →+* R` and an additive group
endomorphism `demazure : R →+ R` form a nil-Hecke Demazure divided-difference operator pair on `R`
if `s` is an involution, the image of `demazure` is fixed by `s`, `demazure` vanishes on
`s`-invariant elements, and `demazure (f * g) = demazure f * g + s f * demazure g` for all
`f, g ∈ R`. -/
class IsDemazureOperator (s : R →+* R) (demazure : R →+ R) : Prop where
  /-- Involutivity of `s`: `s (s f) = f` for all `f ∈ R`. -/
  s_apply_s : ∀ f : R, s (s f) = f
  /-- `s`-invariance of the image of `demazure`: `s (demazure f) = demazure f` for all `f ∈ R`. -/
  s_demazure : ∀ f : R, s (demazure f) = demazure f
  /-- Vanishing of `demazure` on `s`-invariant elements: if `s f = f`, then `demazure f = 0`. -/
  demazure_of_s_eq : ∀ {f : R}, s f = f → demazure f = 0
  /-- Twisted Leibniz rule `demazure (f * g) = demazure f * g + s f * demazure g`. -/
  demazure_mul : ∀ f g : R, demazure (f * g) = demazure f * g + s f * demazure g

/-- Field-by-field characterization of `NilHecke.IsDemazureOperator s demazure`. -/
@[simp, grind =]
lemma isDemazureOperator_iff (s : R →+* R) (demazure : R →+ R) :
    IsDemazureOperator s demazure ↔
      (∀ f : R, s (s f) = f) ∧ (∀ f : R, s (demazure f) = demazure f) ∧
        (∀ {f : R}, s f = f → demazure f = 0) ∧
        (∀ f g : R, demazure (f * g) = demazure f * g + s f * demazure g) :=
  ⟨fun h ↦ ⟨h.s_apply_s, h.s_demazure, h.demazure_of_s_eq, h.demazure_mul⟩,
    fun ⟨h1, h2, h3, h4⟩ ↦ ⟨h1, h2, h3, h4⟩⟩

end NilHecke

end DemazureClass

section DemazureOperatorConstructors

namespace NilHecke

/-- A bundled nil-Hecke Demazure divided-difference operator `(s, demazure)` on a commutative ring
`R`, consisting of a ring involution `s : R →+* R` and an additive operator `demazure : R →+ R`
with `s`-invariant image, vanishing on `R^s`, and twisted Leibniz rule. -/
@[ext]
structure DemazureOperator (R : Type*) [CommRing R] where
  /-- The underlying ring involution `s : R →+* R`. -/
  s : R →+* R
  /-- Involutivity of `s`: `s (s f) = f` for all `f ∈ R`. -/
  s_apply_s : ∀ f : R, s (s f) = f
  /-- The additive Demazure divided-difference operator `demazure : R →+ R`. -/
  demazure : R →+ R
  /-- `s`-invariance of the image of `demazure`: `s (demazure f) = demazure f` for all `f ∈ R`. -/
  s_demazure : ∀ f : R, s (demazure f) = demazure f
  /-- Vanishing of `demazure` on `s`-invariant elements: if `s f = f`, then `demazure f = 0`. -/
  demazure_of_s_eq : ∀ {f : R}, s f = f → demazure f = 0
  /-- Twisted Leibniz rule `demazure (f * g) = demazure f * g + s f * demazure g`. -/
  demazure_mul : ∀ f g : R, demazure (f * g) = demazure f * g + s f * demazure g

namespace DemazureOperator

variable {R : Type*} [CommRing R]

attribute [simp, grind =] DemazureOperator.s_apply_s DemazureOperator.s_demazure

/-- Packages a pair `(s, demazure)` satisfying `NilHecke.IsDemazureOperator` into a bundled
`NilHecke.DemazureOperator`. -/
def ofIsDemazureOperator (s : R →+* R) (demazure : R →+ R) [IsDemazureOperator s demazure] :
    DemazureOperator R where
  s := s
  s_apply_s := IsDemazureOperator.s_apply_s (demazure := demazure)
  demazure := demazure
  s_demazure := IsDemazureOperator.s_demazure
  demazure_of_s_eq := IsDemazureOperator.demazure_of_s_eq
  demazure_mul := IsDemazureOperator.demazure_mul

/-- The involution field `s` of `ofIsDemazureOperator s demazure` is `s`. -/
@[simp, grind =]
lemma ofIsDemazureOperator_s (s : R →+* R) (demazure : R →+ R) [IsDemazureOperator s demazure] :
    (ofIsDemazureOperator s demazure).s = s := rfl

/-- The divided-difference field `demazure` of `ofIsDemazureOperator s demazure` is `demazure`. -/
@[simp, grind =]
lemma ofIsDemazureOperator_demazure (s : R →+* R) (demazure : R →+ R)
    [IsDemazureOperator s demazure] :
    (ofIsDemazureOperator s demazure).demazure = demazure := rfl

end DemazureOperator

end NilHecke

end DemazureOperatorConstructors

section DemazureOperatorTheory

namespace NilHecke.DemazureOperator

variable {R : Type*} [CommRing R] (D : DemazureOperator R)

/-- Every bundled `NilHecke.DemazureOperator` satisfies `NilHecke.IsDemazureOperator`. -/
instance instIsDemazureOperator : IsDemazureOperator D.s D.demazure where
  s_apply_s := D.s_apply_s
  s_demazure := D.s_demazure
  demazure_of_s_eq := D.demazure_of_s_eq
  demazure_mul := D.demazure_mul

/-- The ring automorphism `R ≃+* R` induced by `NilHecke.DemazureOperator.s`. -/
def sRingEquiv : R ≃+* R :=
  { D.s with
    invFun := D.s
    left_inv := D.s_apply_s
    right_inv := D.s_apply_s }

/-- Applying `D.sRingEquiv` to `f ∈ R` agrees with `D.s f`. -/
@[simp, grind =]
lemma sRingEquiv_apply (f : R) : D.sRingEquiv f = D.s f := rfl

/-- Applying `D.sRingEquiv.symm` to `f ∈ R` agrees with `D.s f`. -/
@[simp, grind =]
lemma sRingEquiv_symm_apply (f : R) : D.sRingEquiv.symm f = D.s f := rfl

/-- The `s`-invariant subring `R^s = {a ∈ R | s a = a}` of `R`. -/
def invariantSubring : Subring R := RingHom.eqLocus D.s (RingHom.id R)

/-- Definitional characterization of `D.invariantSubring` as
`RingHom.eqLocus D.s (RingHom.id R)`. -/
lemma invariantSubring_def : D.invariantSubring = RingHom.eqLocus D.s (RingHom.id R) := rfl

/-- Membership characterization for `D.invariantSubring`: `a ∈ D.invariantSubring ↔ D.s a = a`. -/
@[simp, grind =]
lemma mem_invariantSubring_iff (a : R) : a ∈ D.invariantSubring ↔ D.s a = a := Iff.rfl

/-- Symmetrization by addition: `f + D.s f` lies in `D.invariantSubring` for all `f ∈ R`. -/
lemma add_s_mem_invariantSubring (f : R) : f + D.s f ∈ D.invariantSubring := by
  simp only [mem_invariantSubring_iff, map_add, s_apply_s, add_comm]

/-- Symmetrization by multiplication: `f * D.s f` lies in `D.invariantSubring` for all `f ∈ R`. -/
lemma mul_s_mem_invariantSubring (f : R) : f * D.s f ∈ D.invariantSubring := by
  simp only [mem_invariantSubring_iff, map_mul, s_apply_s, mul_comm]

/-- A nil-Hecke Demazure divided-difference operator vanishes at `1`. -/
@[simp, grind =]
theorem demazure_one : D.demazure 1 = 0 := D.demazure_of_s_eq (map_one D.s)

/-- Nil-Hecke quadratic relation: `D.demazure (D.demazure f) = 0` for all `f ∈ R`. -/
@[simp, grind =]
theorem demazure_demazure (f : R) : D.demazure (D.demazure f) = 0 :=
  D.demazure_of_s_eq (D.s_demazure f)

/-- Nilpotency `D.demazure.comp D.demazure = 0` as an additive group endomorphism of `R`. -/
@[simp, grind =]
theorem demazure_comp_demazure : D.demazure.comp D.demazure = 0 := by
  ext f
  exact D.demazure_demazure f

/-- Left `R^s`-linearity: if `D.s a = a`, then `D.demazure (a * f) = a * D.demazure f`. -/
theorem demazure_mul_of_s_eq_left {a : R} (ha : D.s a = a) (f : R) :
    D.demazure (a * f) = a * D.demazure f := by
  rw [D.demazure_mul, D.demazure_of_s_eq ha, zero_mul, zero_add, ha]

/-- Right `R^s`-linearity: if `D.s a = a`, then `D.demazure (f * a) = D.demazure f * a`. -/
theorem demazure_mul_of_s_eq_right {a : R} (ha : D.s a = a) (f : R) :
    D.demazure (f * a) = D.demazure f * a := by
  rw [mul_comm f a, D.demazure_mul_of_s_eq_left ha, mul_comm]

/-- The Demazure operator bundled as an `R^s`-linear map over
`NilHecke.DemazureOperator.invariantSubring`. -/
def demazureLinearMap : R →ₗ[D.invariantSubring] R where
  toFun := D.demazure
  map_add' := map_add D.demazure
  map_smul' a f := D.demazure_mul_of_s_eq_left a.prop f

/-- Applying `D.demazureLinearMap` to `f ∈ R` agrees with `D.demazure f`. -/
@[simp, grind =]
lemma demazureLinearMap_apply (f : R) : D.demazureLinearMap f = D.demazure f := rfl

/-- Symmetric Leibniz identity
`D.demazure f * g + D.s f * D.demazure g = D.demazure g * f + D.s g * D.demazure f`. -/
theorem demazure_mul_symm (f g : R) :
    D.demazure f * g + D.s f * D.demazure g = D.demazure g * f + D.s g * D.demazure f := by
  rw [← D.demazure_mul, mul_comm f g, D.demazure_mul]

/-- Difference-product Leibniz identity `(f - D.s f) * D.demazure g = (g - D.s g) * D.demazure f`
for all `f, g ∈ R`. -/
theorem sub_s_mul_demazure_comm (f g : R) :
    (f - D.s f) * D.demazure g = (g - D.s g) * D.demazure f := by
  calc
    (f - D.s f) * D.demazure g =
        f * D.demazure g + D.demazure f * g - (D.demazure f * g + D.s f * D.demazure g) := by ring
    _ = f * D.demazure g + D.demazure f * g - (D.demazure g * f + D.s g * D.demazure f) := by
      rw [D.demazure_mul_symm f g]
    _ = (g - D.s g) * D.demazure f := by ring

/-- The Demazure operator annihilates every symmetrized element `f + D.s f`. -/
@[simp, grind =]
lemma demazure_add_s (f : R) : D.demazure (f + D.s f) = 0 :=
  D.demazure_of_s_eq (D.add_s_mem_invariantSubring f)

/-- Skew-symmetry `D.demazure (D.s f) = -D.demazure f` of `demazure` with respect to `s`. -/
@[simp, grind =]
theorem demazure_s (f : R) : D.demazure (D.s f) = -D.demazure f := by
  apply eq_neg_of_add_eq_zero_left
  rw [← map_add, add_comm]
  exact D.demazure_add_s f

end NilHecke.DemazureOperator

end DemazureOperatorTheory

section SymmetricAlgebraBridge

namespace NilHecke

open SymmetricAlgebra

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

/-- Direct bridge to `TauCeti`: given an involutive `R`-linear endomorphism `σ : M →ₗ[R] M` and
`ℓ ∈ M` with `σ ℓ = -ℓ`, `∀ m, m - σ m ∈ R ∙ ℓ`, and `IsLeftRegular (ι R M ℓ)`, the algebra
involution `SymmetricAlgebra.map R σ` and `SymmetricAlgebra.dividedDifference σ ℓ hσ hℓ` form a
nil-Hecke Demazure operator on `SymmetricAlgebra R M`. -/
theorem isDemazureOperator_symmetricAlgebra (σ : M →ₗ[R] M) (hσ2 : ∀ m : M, σ (σ m) = m)
    (ℓ : M) (hσℓ : σ ℓ = -ℓ) (hσ : ∀ m : M, m - σ m ∈ R ∙ ℓ)
    (hℓ : IsLeftRegular (ι R M ℓ)) :
    IsDemazureOperator (SymmetricAlgebra.map R σ).toRingHom
      (dividedDifference σ ℓ hσ hℓ).toAddMonoidHom where
  s_apply_s p := SymmetricAlgebra.map_leftInverse R hσ2 p
  s_demazure p := by
    apply hℓ
    have hmul := congrArg (SymmetricAlgebra.map R σ)
      (ι_mul_dividedDifference (σ := σ) (ℓ := ℓ) (hσ := hσ) (hℓ := hℓ) p)
    rw [map_mul, map_apply_ι, hσℓ, map_neg, neg_mul, map_sub,
      SymmetricAlgebra.map_leftInverse R hσ2 p, ← neg_sub p,
      ← ι_mul_dividedDifference (σ := σ) (ℓ := ℓ) (hσ := hσ) (hℓ := hℓ) p] at hmul
    exact neg_inj.mp hmul
  demazure_of_s_eq hp :=
    (dividedDifference_eq_zero_iff (σ := σ) (ℓ := ℓ) (hσ := hσ) (hℓ := hℓ)).2 hp
  demazure_mul p q := dividedDifference_mul (σ := σ) (ℓ := ℓ) (hσ := hσ) (hℓ := hℓ) p q

/-- Bundled `NilHecke.DemazureOperator` on `SymmetricAlgebra R M` constructed directly from
`TauCeti`'s `SymmetricAlgebra.map` and `SymmetricAlgebra.dividedDifference`. -/
noncomputable def DemazureOperator.ofSymmetricAlgebra (σ : M →ₗ[R] M)
    (hσ2 : ∀ m : M, σ (σ m) = m) (ℓ : M) (hσℓ : σ ℓ = -ℓ) (hσ : ∀ m : M, m - σ m ∈ R ∙ ℓ)
    (hℓ : IsLeftRegular (ι R M ℓ)) :
    DemazureOperator (SymmetricAlgebra R M) :=
  let _ : IsDemazureOperator (SymmetricAlgebra.map R σ).toRingHom
      (dividedDifference σ ℓ hσ hℓ).toAddMonoidHom :=
    isDemazureOperator_symmetricAlgebra σ hσ2 ℓ hσℓ hσ hℓ
  DemazureOperator.ofIsDemazureOperator (SymmetricAlgebra.map R σ).toRingHom
    (dividedDifference σ ℓ hσ hℓ).toAddMonoidHom

/-- The involution `s` of `DemazureOperator.ofSymmetricAlgebra` acts by `SymmetricAlgebra.map R σ`.
-/
@[simp, grind =]
lemma DemazureOperator.ofSymmetricAlgebra_s_apply (σ : M →ₗ[R] M) (hσ2 : ∀ m : M, σ (σ m) = m)
    (ℓ : M) (hσℓ : σ ℓ = -ℓ) (hσ : ∀ m : M, m - σ m ∈ R ∙ ℓ)
    (hℓ : IsLeftRegular (ι R M ℓ)) (p : SymmetricAlgebra R M) :
    (DemazureOperator.ofSymmetricAlgebra σ hσ2 ℓ hσℓ hσ hℓ).s p = SymmetricAlgebra.map R σ p :=
  rfl

/-- The divided difference `demazure` of `DemazureOperator.ofSymmetricAlgebra` acts by
`SymmetricAlgebra.dividedDifference`. -/
@[simp, grind =]
lemma DemazureOperator.ofSymmetricAlgebra_demazure_apply (σ : M →ₗ[R] M)
    (hσ2 : ∀ m : M, σ (σ m) = m) (ℓ : M) (hσℓ : σ ℓ = -ℓ) (hσ : ∀ m : M, m - σ m ∈ R ∙ ℓ)
    (hℓ : IsLeftRegular (ι R M ℓ)) (p : SymmetricAlgebra R M) :
    (DemazureOperator.ofSymmetricAlgebra σ hσ2 ℓ hσℓ hσ hℓ).demazure p =
      dividedDifference σ ℓ hσ hℓ p :=
  rfl

end NilHecke

end SymmetricAlgebraBridge

section FrobeniusRankTwo

namespace NilHecke

/-- Linear equivalence `(Fin 2 → S) ≃ₗ[S] S × S` sending `v ↦ (v 0, v 1)`. -/
def finTwoEquivProd (S : Type*) [Semiring S] : (Fin 2 → S) ≃ₗ[S] S × S :=
  LinearEquiv.finTwoArrow S S

/-- Applying `finTwoEquivProd S` to `v : Fin 2 → S` returns `(v 0, v 1)`. -/
@[simp, grind =]
lemma finTwoEquivProd_apply {S : Type*} [Semiring S] (v : Fin 2 → S) :
    finTwoEquivProd S v = (v 0, v 1) := rfl

/-- Applying `(finTwoEquivProd S).symm` to `p : S × S` yields `p.1` at `0` and `p.2` at `1`. -/
@[simp, grind =]
lemma finTwoEquivProd_symm_apply {S : Type*} [Semiring S] (p : S × S) (i : Fin 2) :
    (finTwoEquivProd S).symm p i = if i = 0 then p.1 else p.2 := by
  fin_cases i <;> rfl

namespace DemazureOperator

variable {R : Type*} [CommRing R] (D : DemazureOperator R)

/-- Characteristic-free kernel invariance: if `D.demazure Λ = 1` for some `Λ ∈ R`, then every
`g ∈ R` with `D.demazure g = 0` is fixed by `D.s`. -/
theorem s_eq_of_demazure_eq_zero {Λ g : R} (hΛ : D.demazure Λ = 1) (hg : D.demazure g = 0) :
    D.s g = g := by
  have hcomm := D.sub_s_mul_demazure_comm g Λ
  rw [hΛ, hg, mul_one, mul_zero] at hcomm
  exact (sub_eq_zero.mp hcomm).symm

/-- When `D.demazure Λ = 1`, `D.demazure g = 0` holds if and only if `D.s g = g`. -/
theorem demazure_eq_zero_iff {Λ : R} (hΛ : D.demazure Λ = 1) (g : R) :
    D.demazure g = 0 ↔ D.s g = g :=
  ⟨D.s_eq_of_demazure_eq_zero hΛ, D.demazure_of_s_eq⟩

/-- When `D.demazure Λ = 1`, `f - D.demazure f * Λ` lies in `D.invariantSubring` for every
`f ∈ R`. -/
theorem sub_demazure_mul_mem_invariantSubring {Λ : R} (hΛ : D.demazure Λ = 1) (f : R) :
    f - D.demazure f * Λ ∈ D.invariantSubring := by
  rw [mem_invariantSubring_iff]
  refine D.s_eq_of_demazure_eq_zero hΛ ?_
  rw [map_sub, D.demazure_mul_of_s_eq_left (D.s_demazure f), hΛ, mul_one, sub_self]

/-- Characteristic-free Frobenius rank-two decomposition `(R^s × R^s) ≃ₗ[R^s] R` sending
`(g₀, g₁) ↦ g₀ + g₁ * Λ` when `D.demazure Λ = 1`. -/
def rankTwoEquiv {Λ : R} (hΛ : D.demazure Λ = 1) :
    (D.invariantSubring × D.invariantSubring) ≃ₗ[D.invariantSubring] R where
  toFun p := (p.1 : R) + (p.2 : R) * Λ
  invFun f :=
    (⟨f - D.demazure f * Λ, D.sub_demazure_mul_mem_invariantSubring hΛ f⟩,
      ⟨D.demazure f, D.s_demazure f⟩)
  map_add' p q := by
    change ((p.1 : R) + (q.1 : R)) + ((p.2 : R) + (q.2 : R)) * Λ =
      ((p.1 : R) + (p.2 : R) * Λ) + ((q.1 : R) + (q.2 : R) * Λ)
    ring
  map_smul' a p := by
    change (a : R) * (p.1 : R) + ((a : R) * (p.2 : R)) * Λ =
      (a : R) * ((p.1 : R) + (p.2 : R) * Λ)
    ring
  left_inv p := by
    have hdem : D.demazure ((p.1 : R) + (p.2 : R) * Λ) = (p.2 : R) := by
      rw [map_add, D.demazure_of_s_eq p.1.prop, zero_add,
        D.demazure_mul_of_s_eq_left p.2.prop, hΛ, mul_one]
    ext
    · dsimp
      rw [hdem, add_sub_cancel_right]
    · dsimp
      exact hdem
  right_inv f := by
    dsimp
    ring

/-- Forward evaluation of `D.rankTwoEquiv hΛ` on `(p.1, p.2)`. -/
@[simp, grind =]
lemma rankTwoEquiv_apply {Λ : R} (hΛ : D.demazure Λ = 1)
    (p : D.invariantSubring × D.invariantSubring) :
    D.rankTwoEquiv hΛ p = (p.1 : R) + (p.2 : R) * Λ := rfl

/-- Inverse evaluation of `D.rankTwoEquiv hΛ` on `f ∈ R`. -/
@[simp, grind =]
lemma rankTwoEquiv_symm_apply {Λ : R} (hΛ : D.demazure Λ = 1) (f : R) :
    (D.rankTwoEquiv hΛ).symm f =
      (⟨f - D.demazure f * Λ, D.sub_demazure_mul_mem_invariantSubring hΛ f⟩,
        ⟨D.demazure f, D.s_demazure f⟩) := rfl

/-- Explicit `Fin 2`-indexed `D.invariantSubring`-basis `{1, Λ}` of `R` when `D.demazure Λ = 1`. -/
noncomputable def rankTwoBasis {Λ : R} (hΛ : D.demazure Λ = 1) :
    Module.Basis (Fin 2) D.invariantSubring R :=
  Module.Basis.ofEquivFun
    ((D.rankTwoEquiv hΛ).symm.trans (finTwoEquivProd D.invariantSubring).symm)

/-- Definitional expansion of `D.rankTwoBasis hΛ` via `Module.Basis.ofEquivFun`. -/
lemma rankTwoBasis_def {Λ : R} (hΛ : D.demazure Λ = 1) :
    D.rankTwoBasis hΛ =
      Module.Basis.ofEquivFun
        ((D.rankTwoEquiv hΛ).symm.trans (finTwoEquivProd D.invariantSubring).symm) := rfl

/-- The `0`-th basis element of `D.rankTwoBasis hΛ` is `1`. -/
@[simp, grind =]
lemma rankTwoBasis_zero {Λ : R} (hΛ : D.demazure Λ = 1) :
    D.rankTwoBasis hΛ 0 = 1 := by
  rw [rankTwoBasis_def, Module.Basis.coe_ofEquivFun]
  change D.rankTwoEquiv hΛ (finTwoEquivProd D.invariantSubring (Pi.single 0 1)) = 1
  have h0 : finTwoEquivProd D.invariantSubring (Pi.single 0 1) = (1, 0) := rfl
  rw [h0, rankTwoEquiv_apply]
  simp

/-- The `1`-st basis element of `D.rankTwoBasis hΛ` is `Λ`. -/
@[simp, grind =]
lemma rankTwoBasis_one {Λ : R} (hΛ : D.demazure Λ = 1) :
    D.rankTwoBasis hΛ 1 = Λ := by
  rw [rankTwoBasis_def, Module.Basis.coe_ofEquivFun]
  change D.rankTwoEquiv hΛ (finTwoEquivProd D.invariantSubring (Pi.single 1 1)) = Λ
  have h1 : finTwoEquivProd D.invariantSubring (Pi.single 1 1) = (0, 1) := rfl
  rw [h1, rankTwoEquiv_apply]
  simp

/-- When `[Nontrivial R]` and `D.demazure Λ = 1`, `R` is free of rank `2` over
`D.invariantSubring`. -/
theorem finrank_eq_two [Nontrivial R] {Λ : R} (hΛ : D.demazure Λ = 1) :
    Module.finrank D.invariantSubring R = 2 := by
  rw [Module.finrank_eq_card_basis (D.rankTwoBasis hΛ), Fintype.card_fin]

end DemazureOperator

end NilHecke

end FrobeniusRankTwo

section DemazureProdSwap

namespace NilHecke.DemazureOperator

/-- Concrete Demazure divided-difference operator on the product ring `A × A` over a commutative
ring `A`, with coordinate swap `s (a, b) = (b, a)` (`RingEquiv.prodComm`) and divided difference
`demazure (a, b) = (a - b, a - b)`. -/
def prodSwap (A : Type*) [CommRing A] : DemazureOperator (A × A) where
  s := (RingEquiv.prodComm : A × A ≃+* A × A).toRingHom
  s_apply_s _ := rfl
  demazure :=
    { toFun := fun p ↦ (p.1 - p.2, p.1 - p.2)
      map_zero' := by ext <;> exact sub_zero 0
      map_add' := fun _ _ ↦ by ext <;> dsimp <;> ring }
  s_demazure _ := rfl
  demazure_of_s_eq {p} hp := by
    have h12 : p.2 = p.1 := congrArg Prod.fst hp
    ext <;> exact sub_eq_zero.mpr h12.symm
  demazure_mul _ _ := by
    ext <;> dsimp <;> ring

/-- Coordinatewise action of the involution `(prodSwap A).s` on `(a, b)`. -/
@[simp, grind =]
lemma prodSwap_s_apply {A : Type*} [CommRing A] (a b : A) :
    (prodSwap A).s (a, b) = (b, a) := rfl

/-- Coordinatewise action of `(prodSwap A).demazure` on `(a, b)`. -/
@[simp, grind =]
lemma prodSwap_demazure_apply {A : Type*} [CommRing A] (a b : A) :
    (prodSwap A).demazure (a, b) = (a - b, a - b) := rfl

/-- Over any commutative ring `A`, `(1, 0) ∈ A × A` satisfies `(prodSwap A).demazure (1, 0) = 1`. -/
theorem prodSwap_demazure_one_zero (A : Type*) [CommRing A] :
    (prodSwap A).demazure (1, 0) = 1 := by
  ext <;> simp

/-- Over `ℤ × ℤ`, coordinate swap and coordinate difference satisfy
`NilHecke.IsDemazureOperator`. -/
theorem isDemazureOperator_prodSwap_int :
    IsDemazureOperator (prodSwap ℤ).s (prodSwap ℤ).demazure :=
  (prodSwap ℤ).instIsDemazureOperator

/-- Over `ℤ`, `(prodSwap ℤ).demazure (1, 0) = 1` is nonzero. -/
theorem prodSwap_int_demazure_ne_zero : (prodSwap ℤ).demazure (1, 0) ≠ 0 := by
  rw [prodSwap_demazure_one_zero]
  intro h
  exact one_ne_zero (congrArg Prod.fst h)

/-- Over `ℤ`, `ℤ × ℤ` has rank `2` over `(prodSwap ℤ).invariantSubring`. -/
theorem finrank_prodSwap_int :
    Module.finrank (prodSwap ℤ).invariantSubring (ℤ × ℤ) = 2 :=
  (prodSwap ℤ).finrank_eq_two (prodSwap_demazure_one_zero ℤ)

/-- The identity additive endomorphism on `ℤ × ℤ` does not satisfy `NilHecke.IsDemazureOperator`
with respect to coordinate swap because it fails to vanish at `(1, 1)`. -/
theorem not_isDemazureOperator_prodSwap_int_id :
    ¬IsDemazureOperator (prodSwap ℤ).s (AddMonoidHom.id (ℤ × ℤ)) := by
  intro h
  have h1 : ((1 : ℤ), (1 : ℤ)) = (0, 0) := h.demazure_of_s_eq (f := (1, 1)) rfl
  exact one_ne_zero (congrArg Prod.fst h1)

end NilHecke.DemazureOperator

end DemazureProdSwap

section ParameterMatrixSemiring

open scoped Matrix

namespace NilHecke

variable {I R : Type*} [Semiring R]

/-- Let `R` be a semiring equipped with a ring endomorphism `σ : R →+* R`. An `I × I` matrix
`Q : Matrix I I R` is a `σ`-symmetric zero-diagonal KLR parameter matrix if `Q i i = 0` for all
`i ∈ I` and `Q j i = σ (Q i j)` for all `i, j ∈ I`. -/
class IsParameterMatrix (σ : R →+* R) (Q : Matrix I I R) : Prop where
  /-- Diagonal vanishing `Q i i = 0` for every `i ∈ I`. -/
  diag_eq_zero : ∀ i : I, Q i i = 0
  /-- Twisted transpose symmetry `Q j i = σ (Q i j)` for all `i, j ∈ I`. -/
  apply_swap : ∀ i j : I, Q j i = σ (Q i j)

/-- Field-by-field characterization of `NilHecke.IsParameterMatrix σ Q`. -/
@[simp, grind =]
lemma isParameterMatrix_iff (σ : R →+* R) (Q : Matrix I I R) :
    IsParameterMatrix σ Q ↔ (∀ i : I, Q i i = 0) ∧ (∀ i j : I, Q j i = σ (Q i j)) :=
  ⟨fun h ↦ ⟨h.diag_eq_zero, h.apply_swap⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, h2⟩⟩

/-- Explicit-matrix diagonal vanishing `Q i i = 0` for a KLR parameter matrix `Q`. -/
theorem IsParameterMatrix.apply_self (σ : R →+* R) (Q : Matrix I I R)
    [IsParameterMatrix σ Q] (i : I) : Q i i = 0 := diag_eq_zero σ i

/-- Matrix transpose characterization `Qᵀ = Q.map σ` of a KLR parameter matrix `Q`. -/
theorem IsParameterMatrix.transpose_eq_map (σ : R →+* R) (Q : Matrix I I R)
    [IsParameterMatrix σ Q] : Qᵀ = Q.map σ := by
  ext i j
  exact IsParameterMatrix.apply_swap i j

/-- The zero matrix `0 : Matrix I I R` is a KLR parameter matrix for any ring endomorphism `σ`. -/
instance instIsParameterMatrixZero (σ : R →+* R) : IsParameterMatrix σ (0 : Matrix I I R) where
  diag_eq_zero _ := rfl
  apply_swap _ _ := (map_zero σ).symm

/-- Sum closure of KLR parameter matrices over `(R, σ)`. -/
instance instIsParameterMatrixAdd (σ : R →+* R) (Q₁ Q₂ : Matrix I I R)
    [IsParameterMatrix σ Q₁] [IsParameterMatrix σ Q₂] : IsParameterMatrix σ (Q₁ + Q₂) where
  diag_eq_zero i := by
    simp only [Matrix.add_apply, IsParameterMatrix.apply_self σ Q₁ i,
      IsParameterMatrix.apply_self σ Q₂ i, add_zero]
  apply_swap i j := by
    simp only [Matrix.add_apply, map_add, IsParameterMatrix.apply_swap (σ := σ) (Q := Q₁) i j,
      IsParameterMatrix.apply_swap (σ := σ) (Q := Q₂) i j]

/-- Principal submatrix (reindexing) closure of KLR parameter matrices along any map `g : J → I`. -/
instance instIsParameterMatrixSubmatrix {J : Type*} (g : J → I) (σ : R →+* R) (Q : Matrix I I R)
    [IsParameterMatrix σ Q] : IsParameterMatrix σ (Q.submatrix g g) where
  diag_eq_zero i := IsParameterMatrix.apply_self σ Q (g i)
  apply_swap i j := IsParameterMatrix.apply_swap (σ := σ) (Q := Q) (g i) (g j)

/-- Functoriality of KLR parameter matrices under an equivariant ring homomorphism `f : R →+* S`
intertwining `σ₁` and `σ₂`. -/
theorem IsParameterMatrix.map {S : Type*} [Semiring S] (f : R →+* S) (σ₁ : R →+* R) (σ₂ : S →+* S)
    (hcomm : ∀ x : R, f (σ₁ x) = σ₂ (f x)) (Q : Matrix I I R) [IsParameterMatrix σ₁ Q] :
    IsParameterMatrix σ₂ (Q.map f) where
  diag_eq_zero i := by
    simp only [Matrix.map_apply, IsParameterMatrix.apply_self σ₁ Q i, map_zero]
  apply_swap i j := by
    simp only [Matrix.map_apply, IsParameterMatrix.apply_swap (σ := σ₁) (Q := Q) i j, hcomm]

/-- Closure of KLR parameter matrices under scalar multiplication by a scalar `s` whose action
commutes with `σ`. -/
theorem IsParameterMatrix.smul {S : Type*} [Monoid S] [DistribMulAction S R] (σ : R →+* R) (s : S)
    (hσ : ∀ x : R, σ (s • x) = s • σ x) (Q : Matrix I I R) [IsParameterMatrix σ Q] :
    IsParameterMatrix σ (s • Q) where
  diag_eq_zero i := by
    simp only [Matrix.smul_apply, IsParameterMatrix.apply_self σ Q i, smul_zero]
  apply_swap i j := by
    simp only [Matrix.smul_apply, IsParameterMatrix.apply_swap (σ := σ) (Q := Q) i j, hσ]

/-- Scalar-multiplication closure of KLR parameter matrices with respect to an `S`-algebra
automorphism `σ : R ≃ₐ[S] R`. -/
instance instIsParameterMatrixAlgEquivSMul {S : Type*} [CommSemiring S] [Algebra S R]
    (σ : R ≃ₐ[S] R) (s : S) (Q : Matrix I I R) [IsParameterMatrix σ.toRingHom Q] :
    IsParameterMatrix σ.toRingHom (s • Q) :=
  IsParameterMatrix.smul σ.toRingHom s (map_smul σ s) Q

end NilHecke

end ParameterMatrixSemiring

section ParameterMatrixRing

open scoped Matrix

namespace NilHecke

variable {I R : Type*} [Ring R]

/-- Negation closure of KLR parameter matrices over `(R, σ)`. -/
instance instIsParameterMatrixNeg (σ : R →+* R) (Q : Matrix I I R) [IsParameterMatrix σ Q] :
    IsParameterMatrix σ (-Q) where
  diag_eq_zero i := by
    simp only [Matrix.neg_apply, IsParameterMatrix.apply_self σ Q i, neg_zero]
  apply_swap i j := by
    simp only [Matrix.neg_apply, map_neg, IsParameterMatrix.apply_swap (σ := σ) (Q := Q) i j]

/-- Subtraction closure of KLR parameter matrices over `(R, σ)`. -/
instance instIsParameterMatrixSub (σ : R →+* R) (Q₁ Q₂ : Matrix I I R)
    [IsParameterMatrix σ Q₁] [IsParameterMatrix σ Q₂] : IsParameterMatrix σ (Q₁ - Q₂) where
  diag_eq_zero i := by
    simp only [Matrix.sub_apply, IsParameterMatrix.apply_self σ Q₁ i,
      IsParameterMatrix.apply_self σ Q₂ i, sub_zero]
  apply_swap i j := by
    simp only [Matrix.sub_apply, map_sub, IsParameterMatrix.apply_swap (σ := σ) (Q := Q₁) i j,
      IsParameterMatrix.apply_swap (σ := σ) (Q := Q₂) i j]

end NilHecke

end ParameterMatrixRing

section ParameterMatrixBraid

open scoped Matrix

namespace NilHecke

variable {I R : Type*} [CommRing R]

/-- Given a nil-Hecke Demazure operator `D` on `R` and an `I × I` matrix `Q : Matrix I I R`, the
KLR braid divided-difference matrix `D.braidMatrix Q` has `(i, j)`-entry `D.demazure (Q i j)`. -/
def DemazureOperator.braidMatrix (D : DemazureOperator R) (Q : Matrix I I R) : Matrix I I R :=
  Q.map D.demazure

/-- Entrywise formula `(D.braidMatrix Q) i j = D.demazure (Q i j)`. -/
@[simp, grind =]
lemma DemazureOperator.braidMatrix_apply (D : DemazureOperator R) (Q : Matrix I I R) (i j : I) :
    D.braidMatrix Q i j = D.demazure (Q i j) := rfl

/-- Diagonal vanishing `D.braidMatrix Q i i = 0` for any `D.s`-symmetric KLR parameter
matrix `Q`. -/
theorem DemazureOperator.braidMatrix_diag (D : DemazureOperator R) (Q : Matrix I I R)
    [IsParameterMatrix D.s Q] (i : I) : D.braidMatrix Q i i = 0 := by
  rw [braidMatrix_apply, IsParameterMatrix.diag_eq_zero (σ := D.s) (Q := Q) i, map_zero]

/-- Entrywise skew-symmetry `D.braidMatrix Q j i = -D.braidMatrix Q i j` for any `D.s`-symmetric
KLR parameter matrix `Q`. -/
theorem DemazureOperator.braidMatrix_swap (D : DemazureOperator R) (Q : Matrix I I R)
    [IsParameterMatrix D.s Q] (i j : I) : D.braidMatrix Q j i = -D.braidMatrix Q i j := by
  calc
    D.braidMatrix Q j i = D.demazure (D.s (Q i j)) :=
      congrArg D.demazure (IsParameterMatrix.apply_swap i j)
    _ = -D.braidMatrix Q i j := D.demazure_s (Q i j)

/-- Matrix skew-symmetry `(D.braidMatrix Q)ᵀ = -D.braidMatrix Q` for any `D.s`-symmetric KLR
parameter matrix `Q`. -/
theorem DemazureOperator.transpose_braidMatrix (D : DemazureOperator R) (Q : Matrix I I R)
    [IsParameterMatrix D.s Q] : (D.braidMatrix Q)ᵀ = -D.braidMatrix Q := by
  ext i j
  exact D.braidMatrix_swap Q i j

end NilHecke

end ParameterMatrixBraid

section ProdSwapParameterMatrix

namespace NilHecke

variable {A : Type*} [CommRing A]

variable (A) in
/-- Concrete `2 × 2` KLR parameter matrix over `A × A` with respect to coordinate swap, assigning
`Q 0 1 = (1, 0)`, `Q 1 0 = (0, 1)`, and `Q 0 0 = Q 1 1 = (0, 0)`. -/
def prodSwapParamMatrix : Matrix (Fin 2) (Fin 2) (A × A) :=
  Matrix.of fun i j ↦
    if i = 0 ∧ j = 1 then (1, 0)
    else if i = 1 ∧ j = 0 then (0, 1)
    else (0, 0)

/-- Entrywise evaluation of `NilHecke.prodSwapParamMatrix A` at `(i, j)`. -/
@[simp, grind =]
lemma prodSwapParamMatrix_apply (i j : Fin 2) :
    prodSwapParamMatrix A i j =
      if i = 0 ∧ j = 1 then (1, 0)
      else if i = 1 ∧ j = 0 then (0, 1)
      else (0, 0) := rfl

/-- `NilHecke.prodSwapParamMatrix` satisfies `NilHecke.IsParameterMatrix` with respect to
coordinate swap on `A × A`. -/
instance instIsParameterMatrixProdSwap :
    IsParameterMatrix (DemazureOperator.prodSwap A).s (prodSwapParamMatrix A) where
  diag_eq_zero i := by fin_cases i <;> rfl
  apply_swap i j := by fin_cases i <;> fin_cases j <;> rfl

/-- For `NilHecke.prodSwapParamMatrix`, the `(0, 1)`-entry of the KLR braid divided-difference
matrix equals `(1, 1)`. -/
theorem prodSwap_braidMatrix_zero_one :
    (DemazureOperator.prodSwap A).braidMatrix (prodSwapParamMatrix A) 0 1 = (1, 1) := by
  simp

/-- Over `ℤ × ℤ`, the `(0, 1)`-entry of the KLR braid divided-difference matrix of
`NilHecke.prodSwapParamMatrix` is nonzero. -/
theorem prodSwap_int_braidMatrix_zero_one_ne_zero :
    (DemazureOperator.prodSwap ℤ).braidMatrix (prodSwapParamMatrix ℤ) 0 1 ≠ 0 := by
  rw [prodSwap_braidMatrix_zero_one]
  intro h
  exact one_ne_zero (congrArg Prod.fst h)

/-- Over any nontrivial commutative ring `A`, the `2 × 2` identity matrix over `A × A` is not a KLR
parameter matrix because its `(0, 0)` diagonal entry equals `(1, 1) ≠ (0, 0)`. -/
theorem not_isParameterMatrix_one [Nontrivial A] :
    ¬IsParameterMatrix (DemazureOperator.prodSwap A).s (1 : Matrix (Fin 2) (Fin 2) (A × A)) := by
  intro h
  have h00 : (1 : Matrix (Fin 2) (Fin 2) (A × A)) 0 0 = 0 := h.diag_eq_zero 0
  exact one_ne_zero (congrArg Prod.fst h00)

end NilHecke

end ProdSwapParameterMatrix
