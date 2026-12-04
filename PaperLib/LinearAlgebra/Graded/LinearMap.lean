module

public import Mathlib.Algebra.Exact.Basic
public import TauCeti.Algebra.DirectSum.HomogeneousExtend
public import TauCeti.Algebra.DirectSum.Internal
public import TauCeti.LinearAlgebra.Graded.LinearMap

import TauCeti.LinearAlgebra.Submodule.Independent

/-!
# Piecewise Restrictions, Universal Hom Equivalences, and Exactness of Graded Linear Maps

This module develops the degreewise restriction and assembly calculus for homogeneous linear maps
(`TauCeti.LinearMap.IsHomogeneous`), upgrades piecewise restriction and assembly to universal
additive and linear Hom-equivalences on `TauCeti.LinearMap.homogeneousSubmodule`, and establishes
sharp degreewise injectivity, surjectivity, arbitrary-degree `LinearEquiv` invertibility, and
exactness criteria, together with concrete `[Nontrivial]` witnesses over `ℤ`.

## Main declarations

- `LinearMap.IsHomogeneous.restrictPiece`: computable degree-`p` piece restriction
  `𝒜 p →ₗ[R] ℬ (p + q)` of a degree-`q` homogeneous linear map, with `restrictPiece_def`,
  `coe_restrictPiece_apply`, `subtype_comp_restrictPiece`, `restrictPiece_zero`,
  `restrictPiece_add`, `restrictPiece_smul`, `coe_restrictPiece_id_apply`, and
  `coe_restrictPiece_comp_apply`.
- `LinearMap.homogeneousFromPieces`: assembly of a family of piece homomorphisms
  `∀ p : ι, ℳ p →ₗ[R] ℬ (p + q)` into `M →ₗ[R] N` along an internal direct-sum decomposition `ℳ`,
  with `homogeneousFromPieces_def`, `homogeneousFromPieces_apply_coe`,
  `homogeneousFromPieces_of_mem`, `isHomogeneous_homogeneousFromPieces`,
  `restrictPiece_homogeneousFromPieces`, and `homogeneousFromPieces_restrictPiece`.
- `LinearMap.homogeneousSubmoduleAddEquiv`,
  `LinearMap.homogeneousSubmoduleLinearEquiv`: universal additive equivalence (over an
  arbitrary semiring `R`) and `R`-linear equivalence (over a commutative semiring `R`) identifying
  `TauCeti.LinearMap.homogeneousSubmodule ℳ ℬ q` with `∀ p : ι, ℳ p →ₗ[R] ℬ (p + q)`.
- `LinearMap.IsHomogeneous.injective_restrictPiece`,
  `LinearMap.IsHomogeneous.injective_of_restrictPiece`,
  `LinearMap.IsHomogeneous.injective_iff`,
  `LinearMap.IsHomogeneous.injective_iff_of_decomposition`,
  `LinearMap.IsHomogeneous.surjective_iff`,
  `LinearMap.IsHomogeneous.surjective_iff_of_addGroup`: degreewise injectivity and
  surjectivity characterizations.
- `LinearMap.IsHomogeneous.linearEquiv_symm_neg`,
  `LinearMap.isHomogeneous_linearEquiv_symm_iff`,
  `LinearMap.IsHomogeneous.pieceLinearEquiv`: degree-`(-q)` homogeneity of the inverse of a
  degree-`q` homogeneous linear equivalence over an additive group `ι` and induced piece
  isomorphisms `ℳ p ≃ₗ[R] 𝓝 (p + q)`.
- `LinearMap.IsHomogeneous.exact_iff`,
  `LinearMap.IsHomogeneous.exact_iff_of_addGroup`: degreewise exactness criteria for
  composable homogeneous linear maps.
- `LinearMap.natRightShift`, `LinearMap.natMixedMap`: concrete positive, negative,
  and boundary-sharpness witnesses on `⨁ _ : ℕ, ℤ`.
-/

@[expose] public section

open scoped DirectSum

namespace LinearMap

open TauCeti.LinearMap
  (IsHomogeneous isHomogeneous_def isHomogeneous_id homogeneousSubmodule mem_homogeneousSubmodule)

universe uR uS uι uM uN uP

section RestrictPiece

variable {R : Type uR} {ι : Type uι} {M : Type uM} {N : Type uN}
  [Semiring R] [AddMonoid ι] [AddCommMonoid M] [AddCommMonoid N] [Module R M] [Module R N]

/-- Restrict a homogeneous `R`-linear map `f : M →ₗ[R] N` of degree `q` to the degree-`p` piece
`𝒜 p →ₗ[R] ℬ (p + q)`. -/
def IsHomogeneous.restrictPiece {f : M →ₗ[R] N} {𝒜 : ι → Submodule R M}
    {ℬ : ι → Submodule R N} {q : ι} (hf : IsHomogeneous f 𝒜 ℬ q) (p : ι) :
    𝒜 p →ₗ[R] ℬ (p + q) :=
  (f.comp (𝒜 p).subtype).codRestrict (ℬ (p + q)) fun x ↦ hf.map_mem x.2

/-- Definitional unfolding of `IsHomogeneous.restrictPiece` via `Submodule.subtype` and
`LinearMap.codRestrict`. -/
theorem restrictPiece_def {f : M →ₗ[R] N} {𝒜 : ι → Submodule R M}
    {ℬ : ι → Submodule R N} {q : ι} (hf : IsHomogeneous f 𝒜 ℬ q) (p : ι) :
    IsHomogeneous.restrictPiece hf p =
      (f.comp (𝒜 p).subtype).codRestrict (ℬ (p + q)) fun x ↦ hf.map_mem x.2 :=
  rfl

/-- Evaluating `hf.restrictPiece p` on `x : 𝒜 p` coerces in `N` to `f x`. -/
@[simp, grind =]
theorem coe_restrictPiece_apply {f : M →ₗ[R] N} {𝒜 : ι → Submodule R M}
    {ℬ : ι → Submodule R N} {q : ι} (hf : IsHomogeneous f 𝒜 ℬ q) (p : ι) (x : 𝒜 p) :
    (IsHomogeneous.restrictPiece hf p x : N) = f x :=
  rfl

/-- Postcomposing `hf.restrictPiece p` with the target piece inclusion equals `f` precomposed with
the source piece inclusion. -/
theorem subtype_comp_restrictPiece {f : M →ₗ[R] N} {𝒜 : ι → Submodule R M}
    {ℬ : ι → Submodule R N} {q : ι} (hf : IsHomogeneous f 𝒜 ℬ q) (p : ι) :
    (ℬ (p + q)).subtype ∘ₗ IsHomogeneous.restrictPiece hf p = f ∘ₗ (𝒜 p).subtype := by
  ext x
  rfl

/-- Restricting the zero homogeneous linear map to any piece yields the zero linear map. -/
@[simp]
theorem restrictPiece_zero {𝒜 : ι → Submodule R M} {ℬ : ι → Submodule R N} {q : ι}
    (hf : IsHomogeneous (0 : M →ₗ[R] N) 𝒜 ℬ q) (p : ι) :
    IsHomogeneous.restrictPiece hf p = 0 := by
  ext x
  simp

/-- Piecewise restriction distributes over addition of homogeneous linear maps of the same
degree. -/
theorem restrictPiece_add {f g : M →ₗ[R] N} {𝒜 : ι → Submodule R M}
    {ℬ : ι → Submodule R N} {q : ι} (hf : IsHomogeneous f 𝒜 ℬ q)
    (hg : IsHomogeneous g 𝒜 ℬ q) (p : ι) :
    IsHomogeneous.restrictPiece (hf.add hg) p =
      IsHomogeneous.restrictPiece hf p + IsHomogeneous.restrictPiece hg p := by
  ext x
  rfl

/-- Piecewise restriction commutes with scalar multiplication by `r : R` whenever
`R`-multiplication commutes on `N` (in particular over any commutative semiring `R`). -/
theorem restrictPiece_smul [SMulCommClass R R N] {f : M →ₗ[R] N} {𝒜 : ι → Submodule R M}
    {ℬ : ι → Submodule R N} {q : ι} (hf : IsHomogeneous f 𝒜 ℬ q) (r : R) (p : ι) :
    IsHomogeneous.restrictPiece (hf.smul r) p = r • IsHomogeneous.restrictPiece hf p := by
  ext x
  rfl

/-- Evaluating the degree-zero piece restriction of `LinearMap.id` on `x : 𝒜 p` coerces in `M` to
`x`. -/
theorem coe_restrictPiece_id_apply (𝒜 : ι → Submodule R M) (p : ι) (x : 𝒜 p) :
    (IsHomogeneous.restrictPiece (isHomogeneous_id 𝒜) p x : M) = x :=
  rfl

/-- Evaluating the piece restriction of a composite homogeneous map coerces to the composite of the
piece restrictions. -/
theorem coe_restrictPiece_comp_apply {P : Type uP} [AddCommMonoid P] [Module R P]
    {f : M →ₗ[R] N} {g : N →ₗ[R] P} {𝒜 : ι → Submodule R M} {ℬ : ι → Submodule R N}
    {𝒞 : ι → Submodule R P} {q r : ι} (hg : IsHomogeneous g ℬ 𝒞 r)
    (hf : IsHomogeneous f 𝒜 ℬ q) (p : ι) (x : 𝒜 p) :
    (IsHomogeneous.restrictPiece (hg.comp hf) p x : P) =
      IsHomogeneous.restrictPiece hg (p + q) (IsHomogeneous.restrictPiece hf p x) :=
  rfl

/-- Membership in the `ℕ`-submodule of degree-`q` homogeneous `R`-linear maps over an arbitrary
semiring `R`. -/
@[grind =]
theorem mem_homogeneousSubmodule_nat {f : M →ₗ[R] N} {𝒜 : ι → Submodule R M}
    {ℬ : ι → Submodule R N} {q : ι} :
    f ∈ @homogeneousSubmodule R ℕ ι M N _ _ _ _ _ _ _ _ _ _ _ _ _ _
      AddSubmonoidClass.nsmulMemClass 𝒜 ℬ q ↔ IsHomogeneous f 𝒜 ℬ q :=
  @mem_homogeneousSubmodule R ℕ ι M N _ _ _ _ _ _ _ _ _ _ _ _ _ _
    AddSubmonoidClass.nsmulMemClass f 𝒜 ℬ q

end RestrictPiece

section HomogeneousFromPiecesAdd

variable {R : Type uR} {ι : Type uι} {M : Type uM} {N : Type uN}
  [Semiring R] [DecidableEq ι] [Add ι]
  [AddCommMonoid M] [AddCommMonoid N] [Module R M] [Module R N]

/-- Assemble a family of piece `R`-linear maps `φ : ∀ p : ι, ℳ p →ₗ[R] ℬ (p + q)` out of an
internally decomposed module `M` into a single `R`-linear map `M →ₗ[R] N` via
`DirectSum.homogeneousExtend`. -/
noncomputable def homogeneousFromPieces (ℳ : ι → Submodule R M) [DirectSum.Decomposition ℳ]
    (ℬ : ι → Submodule R N) (q : ι) (φ : ∀ p : ι, ℳ p →ₗ[R] ℬ (p + q)) : M →ₗ[R] N :=
  DirectSum.homogeneousExtend ℳ fun p ↦ (ℬ (p + q)).subtype ∘ₗ φ p

/-- Definitional unfolding of `homogeneousFromPieces` in terms of `DirectSum.homogeneousExtend`. -/
theorem homogeneousFromPieces_def (ℳ : ι → Submodule R M) [DirectSum.Decomposition ℳ]
    (ℬ : ι → Submodule R N) (q : ι) (φ : ∀ p : ι, ℳ p →ₗ[R] ℬ (p + q)) :
    homogeneousFromPieces ℳ ℬ q φ =
      DirectSum.homogeneousExtend ℳ fun p ↦ (ℬ (p + q)).subtype ∘ₗ φ p :=
  rfl

/-- Evaluating `homogeneousFromPieces` on a homogeneous subtype element `x : ℳ p` yields `φ p x`
in `N`. -/
@[simp, grind =]
theorem homogeneousFromPieces_apply_coe (ℳ : ι → Submodule R M) [DirectSum.Decomposition ℳ]
    (ℬ : ι → Submodule R N) (q : ι) (φ : ∀ p : ι, ℳ p →ₗ[R] ℬ (p + q)) {p : ι} (x : ℳ p) :
    homogeneousFromPieces ℳ ℬ q φ x = φ p x := by
  rw [homogeneousFromPieces_def, DirectSum.homogeneousExtend_coe]
  rfl

/-- Evaluating `homogeneousFromPieces` on an element `x ∈ ℳ p` yields `φ p ⟨x, hx⟩` in `N`. -/
theorem homogeneousFromPieces_of_mem (ℳ : ι → Submodule R M) [DirectSum.Decomposition ℳ]
    (ℬ : ι → Submodule R N) (q : ι) (φ : ∀ p : ι, ℳ p →ₗ[R] ℬ (p + q)) {p : ι} {x : M}
    (hx : x ∈ ℳ p) :
    homogeneousFromPieces ℳ ℬ q φ x = φ p ⟨x, hx⟩ :=
  homogeneousFromPieces_apply_coe ℳ ℬ q φ ⟨x, hx⟩

end HomogeneousFromPiecesAdd

section HomogeneousFromPiecesMonoid

variable {R : Type uR} {ι : Type uι} {M : Type uM} {N : Type uN}
  [Semiring R] [DecidableEq ι] [AddMonoid ι]
  [AddCommMonoid M] [AddCommMonoid N] [Module R M] [Module R N]

/-- Any `R`-linear map assembled by `homogeneousFromPieces ℳ ℬ q φ` is homogeneous of degree
`q`. -/
@[simp]
theorem isHomogeneous_homogeneousFromPieces (ℳ : ι → Submodule R M)
    [DirectSum.Decomposition ℳ] (ℬ : ι → Submodule R N) (q : ι)
    (φ : ∀ p : ι, ℳ p →ₗ[R] ℬ (p + q)) :
    IsHomogeneous (homogeneousFromPieces ℳ ℬ q φ) ℳ ℬ q := by
  rw [isHomogeneous_def]
  intro p x hx
  rw [homogeneousFromPieces_of_mem ℳ ℬ q φ hx]
  exact (φ p ⟨x, hx⟩).2

/-- Restricting `homogeneousFromPieces ℳ ℬ q φ` back to piece `p` recovers `φ p`. -/
@[simp]
theorem restrictPiece_homogeneousFromPieces (ℳ : ι → Submodule R M)
    [DirectSum.Decomposition ℳ] (ℬ : ι → Submodule R N) (q : ι)
    (φ : ∀ p : ι, ℳ p →ₗ[R] ℬ (p + q)) (p : ι) :
    IsHomogeneous.restrictPiece (isHomogeneous_homogeneousFromPieces ℳ ℬ q φ) p = φ p := by
  ext x
  simp

/-- Assembling the piece restrictions of a degree-`q` homogeneous map `f` recovers `f`. -/
@[simp]
theorem homogeneousFromPieces_restrictPiece {ℳ : ι → Submodule R M}
    [DirectSum.Decomposition ℳ] {ℬ : ι → Submodule R N} {f : M →ₗ[R] N} {q : ι}
    (hf : IsHomogeneous f ℳ ℬ q) :
    homogeneousFromPieces ℳ ℬ q (IsHomogeneous.restrictPiece hf) = f := by
  rw [homogeneousFromPieces_def]
  exact (DirectSum.homogeneousExtend_unique ℳ _ f
    fun p ↦ (subtype_comp_restrictPiece hf p).symm).symm

end HomogeneousFromPiecesMonoid

section HomEquivAdd

variable {R : Type uR} {ι : Type uι} {M : Type uM} {N : Type uN}
  [Semiring R] [DecidableEq ι] [AddMonoid ι]
  [AddCommMonoid M] [AddCommMonoid N] [Module R M] [Module R N]

/-- Over an arbitrary (possibly noncommutative) semiring `R`, piecewise restriction and
`homogeneousFromPieces` form an additive equivalence between the `ℕ`-submodule of degree-`q`
homogeneous `R`-linear maps and `∀ p : ι, ℳ p →ₗ[R] ℬ (p + q)`. -/
noncomputable def homogeneousSubmoduleAddEquiv (ℳ : ι → Submodule R M)
    [DirectSum.Decomposition ℳ] (ℬ : ι → Submodule R N) (q : ι) :
    @homogeneousSubmodule R ℕ ι M N _ _ _ _ _ _ _ _ _ _ _ _ _ _
      AddSubmonoidClass.nsmulMemClass ℳ ℬ q ≃+
      (∀ p : ι, ℳ p →ₗ[R] ℬ (p + q)) where
  toFun f := IsHomogeneous.restrictPiece (mem_homogeneousSubmodule_nat.mp f.2)
  invFun φ := ⟨homogeneousFromPieces ℳ ℬ q φ,
    mem_homogeneousSubmodule_nat.mpr (isHomogeneous_homogeneousFromPieces ℳ ℬ q φ)⟩
  left_inv f := Subtype.ext (homogeneousFromPieces_restrictPiece
    (mem_homogeneousSubmodule_nat.mp f.2))
  right_inv φ := funext (restrictPiece_homogeneousFromPieces ℳ ℬ q φ)
  map_add' f g := funext (restrictPiece_add
    (mem_homogeneousSubmodule_nat.mp f.2) (mem_homogeneousSubmodule_nat.mp g.2))

/-- Definitional specification of `homogeneousSubmoduleAddEquiv` in terms of
`IsHomogeneous.restrictPiece` and `homogeneousFromPieces`. -/
theorem homogeneousSubmoduleAddEquiv_def (ℳ : ι → Submodule R M)
    [DirectSum.Decomposition ℳ] (ℬ : ι → Submodule R N) (q : ι) :
    homogeneousSubmoduleAddEquiv ℳ ℬ q =
      { toFun := fun f ↦ IsHomogeneous.restrictPiece (mem_homogeneousSubmodule_nat.mp f.2)
        invFun := fun φ ↦ ⟨homogeneousFromPieces ℳ ℬ q φ,
          mem_homogeneousSubmodule_nat.mpr (isHomogeneous_homogeneousFromPieces ℳ ℬ q φ)⟩
        left_inv := fun f ↦ Subtype.ext (homogeneousFromPieces_restrictPiece
          (mem_homogeneousSubmodule_nat.mp f.2))
        right_inv := fun φ ↦ funext (restrictPiece_homogeneousFromPieces ℳ ℬ q φ)
        map_add' := fun f g ↦ funext (restrictPiece_add
          (mem_homogeneousSubmodule_nat.mp f.2)
          (mem_homogeneousSubmodule_nat.mp g.2)) } :=
  rfl

/-- Evaluating `homogeneousSubmoduleAddEquiv ℳ ℬ q` on `f` at degree `p` yields the piece
restriction of `f` to `ℳ p`. -/
@[simp, grind =]
theorem homogeneousSubmoduleAddEquiv_apply (ℳ : ι → Submodule R M)
    [DirectSum.Decomposition ℳ] (ℬ : ι → Submodule R N) (q : ι)
    (f : @homogeneousSubmodule R ℕ ι M N _ _ _ _ _ _ _ _ _ _ _ _ _ _
      AddSubmonoidClass.nsmulMemClass ℳ ℬ q)
    (p : ι) :
    homogeneousSubmoduleAddEquiv ℳ ℬ q f p =
      IsHomogeneous.restrictPiece (mem_homogeneousSubmodule_nat.mp f.2) p :=
  rfl

/-- Evaluating `(homogeneousSubmoduleAddEquiv ℳ ℬ q).symm` on a piece family `φ` assembles `φ` via
`homogeneousFromPieces`. -/
@[simp, grind =]
theorem homogeneousSubmoduleAddEquiv_symm_apply (ℳ : ι → Submodule R M)
    [DirectSum.Decomposition ℳ] (ℬ : ι → Submodule R N) (q : ι)
    (φ : ∀ p : ι, ℳ p →ₗ[R] ℬ (p + q)) :
    (homogeneousSubmoduleAddEquiv ℳ ℬ q).symm φ =
      ⟨homogeneousFromPieces ℳ ℬ q φ,
        mem_homogeneousSubmodule_nat.mpr (isHomogeneous_homogeneousFromPieces ℳ ℬ q φ)⟩ :=
  rfl

/-- Coercing `(homogeneousSubmoduleAddEquiv ℳ ℬ q).symm φ` to `M →ₗ[R] N` yields
`homogeneousFromPieces ℳ ℬ q φ`. -/
theorem coe_homogeneousSubmoduleAddEquiv_symm_apply (ℳ : ι → Submodule R M)
    [DirectSum.Decomposition ℳ] (ℬ : ι → Submodule R N) (q : ι)
    (φ : ∀ p : ι, ℳ p →ₗ[R] ℬ (p + q)) :
    ((homogeneousSubmoduleAddEquiv ℳ ℬ q).symm φ : M →ₗ[R] N) =
      homogeneousFromPieces ℳ ℬ q φ :=
  rfl

end HomEquivAdd

section HomEquivLinear

variable {R : Type uR} {ι : Type uι} {M : Type uM} {N : Type uN}
  [CommSemiring R] [DecidableEq ι] [AddMonoid ι]
  [AddCommMonoid M] [AddCommMonoid N] [Module R M] [Module R N]

/-- Over a commutative semiring `R`, piecewise restriction and `homogeneousFromPieces` form an
`R`-linear equivalence between `homogeneousSubmodule (R := R) (S := R) ℳ ℬ q` and
`∀ p : ι, ℳ p →ₗ[R] ℬ (p + q)`. -/
noncomputable def homogeneousSubmoduleLinearEquiv (ℳ : ι → Submodule R M)
    [DirectSum.Decomposition ℳ] (ℬ : ι → Submodule R N) (q : ι) :
    homogeneousSubmodule (R := R) (S := R) ℳ ℬ q ≃ₗ[R]
      (∀ p : ι, ℳ p →ₗ[R] ℬ (p + q)) where
  toFun f := IsHomogeneous.restrictPiece (mem_homogeneousSubmodule.mp f.2)
  invFun φ := ⟨homogeneousFromPieces ℳ ℬ q φ,
    mem_homogeneousSubmodule.mpr (isHomogeneous_homogeneousFromPieces ℳ ℬ q φ)⟩
  map_add' f g := funext (restrictPiece_add
    (mem_homogeneousSubmodule.mp f.2) (mem_homogeneousSubmodule.mp g.2))
  map_smul' r f := funext (restrictPiece_smul (mem_homogeneousSubmodule.mp f.2) r)
  left_inv f := Subtype.ext (homogeneousFromPieces_restrictPiece
    (mem_homogeneousSubmodule.mp f.2))
  right_inv φ := funext (restrictPiece_homogeneousFromPieces ℳ ℬ q φ)

/-- Definitional specification of `homogeneousSubmoduleLinearEquiv` in terms of
`IsHomogeneous.restrictPiece` and `homogeneousFromPieces`. -/
theorem homogeneousSubmoduleLinearEquiv_def (ℳ : ι → Submodule R M)
    [DirectSum.Decomposition ℳ] (ℬ : ι → Submodule R N) (q : ι) :
    homogeneousSubmoduleLinearEquiv ℳ ℬ q =
      { toFun := fun f ↦ IsHomogeneous.restrictPiece (mem_homogeneousSubmodule.mp f.2)
        invFun := fun φ ↦ ⟨homogeneousFromPieces ℳ ℬ q φ,
          mem_homogeneousSubmodule.mpr (isHomogeneous_homogeneousFromPieces ℳ ℬ q φ)⟩
        map_add' := fun f g ↦ funext (restrictPiece_add
          (mem_homogeneousSubmodule.mp f.2) (mem_homogeneousSubmodule.mp g.2))
        map_smul' := fun r f ↦ funext (restrictPiece_smul (mem_homogeneousSubmodule.mp f.2) r)
        left_inv := fun f ↦ Subtype.ext (homogeneousFromPieces_restrictPiece
          (mem_homogeneousSubmodule.mp f.2))
        right_inv := fun φ ↦ funext (restrictPiece_homogeneousFromPieces ℳ ℬ q φ) } :=
  rfl

/-- Evaluating `homogeneousSubmoduleLinearEquiv ℳ ℬ q` on `f` at degree `p` yields the piece
restriction of `f` to `ℳ p`. -/
@[simp, grind =]
theorem homogeneousSubmoduleLinearEquiv_apply (ℳ : ι → Submodule R M)
    [DirectSum.Decomposition ℳ] (ℬ : ι → Submodule R N) (q : ι)
    (f : homogeneousSubmodule (R := R) (S := R) ℳ ℬ q) (p : ι) :
    homogeneousSubmoduleLinearEquiv ℳ ℬ q f p =
      IsHomogeneous.restrictPiece (mem_homogeneousSubmodule.mp f.2) p :=
  rfl

/-- Evaluating `(homogeneousSubmoduleLinearEquiv ℳ ℬ q).symm` on a piece family `φ` assembles `φ`
via `homogeneousFromPieces`. -/
@[simp, grind =]
theorem homogeneousSubmoduleLinearEquiv_symm_apply (ℳ : ι → Submodule R M)
    [DirectSum.Decomposition ℳ] (ℬ : ι → Submodule R N) (q : ι)
    (φ : ∀ p : ι, ℳ p →ₗ[R] ℬ (p + q)) :
    (homogeneousSubmoduleLinearEquiv ℳ ℬ q).symm φ =
      ⟨homogeneousFromPieces ℳ ℬ q φ,
        mem_homogeneousSubmodule.mpr (isHomogeneous_homogeneousFromPieces ℳ ℬ q φ)⟩ :=
  rfl

/-- Coercing `(homogeneousSubmoduleLinearEquiv ℳ ℬ q).symm φ` to `M →ₗ[R] N` yields
`homogeneousFromPieces ℳ ℬ q φ`. -/
theorem coe_homogeneousSubmoduleLinearEquiv_symm_apply (ℳ : ι → Submodule R M)
    [DirectSum.Decomposition ℳ] (ℬ : ι → Submodule R N) (q : ι)
    (φ : ∀ p : ι, ℳ p →ₗ[R] ℬ (p + q)) :
    ((homogeneousSubmoduleLinearEquiv ℳ ℬ q).symm φ : M →ₗ[R] N) =
      homogeneousFromPieces ℳ ℬ q φ :=
  rfl

end HomEquivLinear

section InjectiveRestrictPiece

variable {R : Type uR} {ι : Type uι} {M : Type uM} {N : Type uN}
  [Semiring R] [AddMonoid ι] [AddCommMonoid M] [AddCommMonoid N] [Module R M] [Module R N]

/-- If a homogeneous linear map `f` is injective, then every piece restriction `hf.restrictPiece p`
is injective, with no direct-sum hypothesis on either grading. -/
theorem IsHomogeneous.injective_restrictPiece {f : M →ₗ[R] N} {𝒜 : ι → Submodule R M}
    {ℬ : ι → Submodule R N} {q : ι} (hf : IsHomogeneous f 𝒜 ℬ q)
    (hfinj : Function.Injective f) (p : ι) :
    Function.Injective (IsHomogeneous.restrictPiece hf p) := by
  intro x y hxy
  apply Subtype.ext
  apply hfinj
  simpa only [coe_restrictPiece_apply] using congrArg Subtype.val hxy

end InjectiveRestrictPiece

section InjectiveIndep

variable {R : Type uR} {ι : Type uι} {M : Type uM} {N : Type uN}
  [Ring R] [DecidableEq ι] [AddCommGroup M] [AddCommGroup N] [Module R M] [Module R N]

/-- Over a ring `R`, if `ℳ` is an internal direct-sum decomposition of `M`, the target family `𝓝`
is lattice-independent (`iSupIndep 𝓝`), and right translation `(· + q)` is injective on `ι`, then
piecewise injectivity of a degree-`q` homogeneous map `f` implies global injectivity of `f`. -/
theorem IsHomogeneous.injective_of_restrictPiece [AddMonoid ι] {ℳ : ι → Submodule R M}
    [DirectSum.Decomposition ℳ] {𝓝 : ι → Submodule R N} {f : M →ₗ[R] N} {q : ι}
    (hf : IsHomogeneous f ℳ 𝓝 q) (hN : iSupIndep 𝓝) (hq : Function.Injective (· + q))
    (hpieces : ∀ p : ι, Function.Injective (IsHomogeneous.restrictPiece hf p)) :
    Function.Injective f := by
  rw [← _root_.LinearMap.ker_eq_bot]
  rw [_root_.LinearMap.ker_eq_iSup_inf_of_map_le f
    (DirectSum.Decomposition.isInternal ℳ).submodule_iSup_eq_top (hN.comp hq)
    fun p ↦ Submodule.map_le_iff_le_comap.mpr fun x hx ↦ hf.map_mem hx]
  refine iSup_eq_bot.mpr fun p ↦ eq_bot_iff.mpr fun x hx ↦ ?_
  have hzero :
      IsHomogeneous.restrictPiece hf p ⟨x, hx.2⟩ = IsHomogeneous.restrictPiece hf p 0 := by
    rw [map_zero]
    exact Subtype.ext (by simpa only [coe_restrictPiece_apply, Submodule.coe_zero] using
      _root_.LinearMap.mem_ker.mp hx.1)
  exact congrArg Subtype.val (hpieces p hzero)

/-- Over a ring `R` and a right-cancellative additive monoid `ι`, a degree-`q` homogeneous map out
of an internally decomposed module `M` into a module with lattice-independent pieces `𝓝` is
injective if and only if every piece restriction is injective. -/
theorem IsHomogeneous.injective_iff [AddRightCancelMonoid ι] {ℳ : ι → Submodule R M}
    [DirectSum.Decomposition ℳ] {𝓝 : ι → Submodule R N} {f : M →ₗ[R] N} {q : ι}
    (hf : IsHomogeneous f ℳ 𝓝 q) (hN : iSupIndep 𝓝) :
    Function.Injective f ↔ ∀ p : ι, Function.Injective (IsHomogeneous.restrictPiece hf p) :=
  ⟨IsHomogeneous.injective_restrictPiece hf,
    IsHomogeneous.injective_of_restrictPiece hf hN (add_left_injective q)⟩

end InjectiveIndep

section InjectiveSurjectiveDecomposition

variable {R : Type uR} {ι : Type uι} {M : Type uM} {N : Type uN}
  [Semiring R] [DecidableEq ι] [AddCommMonoid M] [AddCommMonoid N] [Module R M] [Module R N]
  {ℳ : ι → Submodule R M} [DirectSum.Decomposition ℳ]
  {𝓝 : ι → Submodule R N} [DirectSum.Decomposition 𝓝]

/-- Over an arbitrary semiring `R` and right-cancellative additive monoid `ι`, a degree-`q`
homogeneous linear map between internally decomposed `R`-modules is injective if and only if every
piece restriction is injective. -/
theorem IsHomogeneous.injective_iff_of_decomposition [AddRightCancelMonoid ι]
    {f : M →ₗ[R] N} {q : ι} (hf : IsHomogeneous f ℳ 𝓝 q) :
    Function.Injective f ↔ ∀ p : ι, Function.Injective (IsHomogeneous.restrictPiece hf p) := by
  refine ⟨IsHomogeneous.injective_restrictPiece hf, fun hpieces x y hxy ↦ ?_⟩
  apply (DirectSum.decompose ℳ).injective
  ext p
  refine congrArg Subtype.val (hpieces p (Subtype.ext ?_))
  have hx := DirectSum.map_decompose_shift ℳ 𝓝 f.toAddMonoidHom (· + q)
    (add_left_injective q) (fun _ _ hz ↦ hf.map_mem hz) p x
  have hy := DirectSum.map_decompose_shift ℳ 𝓝 f.toAddMonoidHom (· + q)
    (add_left_injective q) (fun _ _ hz ↦ hf.map_mem hz) p y
  simp only [_root_.LinearMap.toAddMonoidHom_coe] at hx hy
  rw [coe_restrictPiece_apply, coe_restrictPiece_apply, hx, hy, hxy]

/-- Over an arbitrary semiring `R` and right-cancellative additive monoid `ι`, a degree-`q`
homogeneous linear map between internally decomposed `R`-modules is surjective if and only if every
piece restriction is surjective and every target piece at a degree `r` missed by `(· + q)` is `⊥`.
-/
theorem IsHomogeneous.surjective_iff [AddRightCancelMonoid ι]
    {f : M →ₗ[R] N} {q : ι} (hf : IsHomogeneous f ℳ 𝓝 q) :
    Function.Surjective f ↔
      (∀ p : ι, Function.Surjective (IsHomogeneous.restrictPiece hf p)) ∧
        (∀ r : ι, (∀ p : ι, p + q ≠ r) → 𝓝 r = ⊥) := by
  constructor
  · intro hsurj
    refine ⟨fun p y ↦ ?_, fun r hr ↦ eq_bot_iff.mpr fun y hy ↦ ?_⟩
    · obtain ⟨x, hx⟩ := hsurj y
      refine ⟨DirectSum.decompose ℳ x p, Subtype.ext ?_⟩
      have hmap := DirectSum.map_decompose_shift ℳ 𝓝 f.toAddMonoidHom (· + q)
        (add_left_injective q) (fun _ _ hz ↦ hf.map_mem hz) p x
      simpa only [coe_restrictPiece_apply, _root_.LinearMap.toAddMonoidHom_coe, hx,
        DirectSum.decompose_of_mem_same 𝓝 y.2] using hmap
    · obtain ⟨x, rfl⟩ := hsurj y
      have hsum := DirectSum.decompose_map_eq_sum ℳ 𝓝 f.toAddMonoidHom (· + q)
        (fun _ _ hz ↦ hf.map_mem hz) x r
      simp only [_root_.LinearMap.toAddMonoidHom_coe] at hsum
      rw [DirectSum.decompose_of_mem_same 𝓝 hy] at hsum
      rw [Submodule.mem_bot, hsum]
      exact Finset.sum_eq_zero fun p hp ↦ absurd (Finset.mem_filter.mp hp).2 (hr p)
  · rintro ⟨hpieces, hmiss⟩ y
    rw [← _root_.LinearMap.mem_range]
    induction y using DirectSum.Decomposition.inductionOn 𝓝 with
    | zero => exact Submodule.zero_mem _
    | @homogeneous r y =>
      classical
      by_cases hex : ∃ p : ι, p + q = r
      · obtain ⟨p, rfl⟩ := hex
        obtain ⟨x, hx⟩ := hpieces p y
        exact ⟨x, by simpa only [coe_restrictPiece_apply] using congrArg Subtype.val hx⟩
      · push Not at hex
        have hy0 : (y : N) = 0 := (Submodule.mem_bot R).mp (hmiss r hex ▸ y.2)
        rw [hy0]
        exact Submodule.zero_mem _
    | add y₁ y₂ hy₁ hy₂ => exact Submodule.add_mem _ hy₁ hy₂

/-- Over an arbitrary semiring `R` and an additive group `ι` of degrees, a degree-`q` homogeneous
linear map between internally decomposed `R`-modules is surjective if and only if every piece
restriction is surjective. -/
theorem IsHomogeneous.surjective_iff_of_addGroup [AddGroup ι]
    {f : M →ₗ[R] N} {q : ι} (hf : IsHomogeneous f ℳ 𝓝 q) :
    Function.Surjective f ↔ ∀ p : ι, Function.Surjective (IsHomogeneous.restrictPiece hf p) := by
  rw [IsHomogeneous.surjective_iff hf]
  exact and_iff_left fun r hr ↦ absurd (by rw [add_assoc, neg_add_cancel, add_zero]) (hr (r + -q))

end InjectiveSurjectiveDecomposition

section LinearEquiv

variable {R : Type uR} {S : Type uS} {ι : Type uι} {M : Type uM} {N : Type uN}
  [Semiring R] [DecidableEq ι] [AddGroup ι]
  [AddCommMonoid M] [Module R M] [AddCommMonoid N] [Module R N]
  {ℳ : ι → Submodule R M} [DirectSum.Decomposition ℳ]
  {𝓝 : ι → Submodule R N} [DirectSum.Decomposition 𝓝]

/-- Over an additive group `ι` of degrees, the inverse of an `S`-linear equivalence `e : M ≃ₗ[S] N`
that is homogeneous of degree `q` with respect to `R`-submodule decompositions `ℳ` and `𝓝` is
homogeneous of degree `-q`. -/
theorem IsHomogeneous.linearEquiv_symm_neg [Semiring S] [Module S M] [Module S N]
    {e : M ≃ₗ[S] N} {q : ι} (he : IsHomogeneous e.toLinearMap ℳ 𝓝 q) :
    IsHomogeneous e.symm.toLinearMap 𝓝 ℳ (-q) := by
  rw [isHomogeneous_def]
  intro r y hy
  have hrq : (r + -q) + q = r := by rw [add_assoc, neg_add_cancel, add_zero]
  have hy' : y ∈ 𝓝 ((r + -q) + q) := hrq.symm ▸ hy
  have hmap := DirectSum.map_decompose_shift ℳ 𝓝 e.toLinearMap.toAddMonoidHom (· + q)
    (add_left_injective q) (fun _ _ hx ↦ he.map_mem hx) (r + -q) (e.symm y)
  simp only [_root_.LinearMap.toAddMonoidHom_coe, LinearEquiv.coe_toLinearMap,
    LinearEquiv.apply_symm_apply, DirectSum.decompose_of_mem_same 𝓝 hy'] at hmap
  have heq : (DirectSum.decompose ℳ (e.symm y) (r + -q) : M) = e.symm y :=
    e.injective (hmap.trans (e.apply_symm_apply y).symm)
  change e.symm y ∈ ℳ (r + -q)
  rw [← heq]
  exact (DirectSum.decompose ℳ (e.symm y) (r + -q)).2

/-- Over an additive group `ι`, `e.symm` is homogeneous of degree `-q` if and only if `e` is
homogeneous of degree `q`. -/
@[simp]
theorem isHomogeneous_linearEquiv_symm_iff [Semiring S] [Module S M] [Module S N]
    {e : M ≃ₗ[S] N} {q : ι} :
    IsHomogeneous e.symm.toLinearMap 𝓝 ℳ (-q) ↔ IsHomogeneous e.toLinearMap ℳ 𝓝 q :=
  ⟨fun h ↦ by
    simpa only [neg_neg, LinearEquiv.symm_symm] using IsHomogeneous.linearEquiv_symm_neg h,
    IsHomogeneous.linearEquiv_symm_neg⟩

/-- Explicit degree-`p` piece `R`-linear equivalence `ℳ p ≃ₗ[R] 𝓝 (p + q)` induced by a degree-`q`
homogeneous `R`-linear equivalence `e : M ≃ₗ[R] N` over an additive group `ι`. -/
def IsHomogeneous.pieceLinearEquiv {e : M ≃ₗ[R] N} {q : ι}
    (he : IsHomogeneous e.toLinearMap ℳ 𝓝 q) (p : ι) :
    ℳ p ≃ₗ[R] 𝓝 (p + q) :=
  LinearEquiv.ofLinearMap (IsHomogeneous.restrictPiece he p)
    ((e.symm.toLinearMap.comp (𝓝 (p + q)).subtype).codRestrict (ℳ p) fun y ↦ by
      have hy := (IsHomogeneous.linearEquiv_symm_neg he).map_mem y.2
      rwa [add_neg_cancel_right] at hy)
    (_root_.LinearMap.ext fun y ↦ Subtype.ext (e.apply_symm_apply y))
    (_root_.LinearMap.ext fun x ↦ Subtype.ext (e.symm_apply_apply x))

/-- Definitional specification of `IsHomogeneous.pieceLinearEquiv` via `LinearEquiv.ofLinearMap`. -/
theorem pieceLinearEquiv_def {e : M ≃ₗ[R] N} {q : ι}
    (he : IsHomogeneous e.toLinearMap ℳ 𝓝 q) (p : ι) :
    IsHomogeneous.pieceLinearEquiv he p =
      LinearEquiv.ofLinearMap (IsHomogeneous.restrictPiece he p)
        ((e.symm.toLinearMap.comp (𝓝 (p + q)).subtype).codRestrict (ℳ p) fun y ↦ by
          have hy := (IsHomogeneous.linearEquiv_symm_neg he).map_mem y.2
          rwa [add_neg_cancel_right] at hy)
        (_root_.LinearMap.ext fun y ↦ Subtype.ext (e.apply_symm_apply y))
        (_root_.LinearMap.ext fun x ↦ Subtype.ext (e.symm_apply_apply x)) :=
  rfl

/-- Evaluating `he.pieceLinearEquiv p` on `x : ℳ p` coerces in `N` to `e x`. -/
@[simp, grind =]
theorem coe_pieceLinearEquiv_apply {e : M ≃ₗ[R] N} {q : ι}
    (he : IsHomogeneous e.toLinearMap ℳ 𝓝 q) (p : ι) (x : ℳ p) :
    (IsHomogeneous.pieceLinearEquiv he p x : N) = e x :=
  rfl

/-- Evaluating `(he.pieceLinearEquiv p).symm` on `y : 𝓝 (p + q)` coerces in `M` to `e.symm y`. -/
@[simp, grind =]
theorem coe_pieceLinearEquiv_symm_apply {e : M ≃ₗ[R] N} {q : ι}
    (he : IsHomogeneous e.toLinearMap ℳ 𝓝 q) (p : ι) (y : 𝓝 (p + q)) :
    ((IsHomogeneous.pieceLinearEquiv he p).symm y : M) = e.symm y :=
  rfl

end LinearEquiv

section Exact

variable {R : Type uR} {ι : Type uι} {M : Type uM} {N : Type uN} {P : Type uP}
  [Semiring R] [DecidableEq ι]
  [AddCommMonoid M] [AddCommMonoid N] [AddCommMonoid P]
  [Module R M] [Module R N] [Module R P]
  {ℳ : ι → Submodule R M} [DirectSum.Decomposition ℳ]
  {𝓝 : ι → Submodule R N} [DirectSum.Decomposition 𝓝]
  {𝒞 : ι → Submodule R P} [DirectSum.Decomposition 𝒞]

/-- Over an arbitrary semiring `R` and right-cancellative additive monoid `ι`, composable
homogeneous `R`-linear maps `f : M →ₗ[R] N` (of degree `q`) and `g : N →ₗ[R] P` (of degree `r`)
between internally decomposed `R`-modules are exact at `N` if and only if every piece pair
`(hf.restrictPiece p, hg.restrictPiece (p + q))` is exact and `ker (hg.restrictPiece n) = ⊥` at
every degree `n` missed by `(· + q)`. -/
theorem IsHomogeneous.exact_iff [AddRightCancelMonoid ι]
    {f : M →ₗ[R] N} {g : N →ₗ[R] P} {q r : ι}
    (hf : IsHomogeneous f ℳ 𝓝 q) (hg : IsHomogeneous g 𝓝 𝒞 r) :
    Function.Exact f g ↔
      (∀ p : ι, Function.Exact (IsHomogeneous.restrictPiece hf p)
        (IsHomogeneous.restrictPiece hg (p + q))) ∧
        (∀ n : ι, (∀ p : ι, p + q ≠ n) →
          _root_.LinearMap.ker (IsHomogeneous.restrictPiece hg n) = ⊥) := by
  rw [_root_.LinearMap.exact_iff]
  constructor
  · intro hker
    refine ⟨fun p ↦ _root_.LinearMap.exact_iff.mpr (le_antisymm (fun y hy ↦ ?_) (fun y hy ↦ ?_)),
      fun n hn ↦ eq_bot_iff.mpr fun y hy ↦ ?_⟩
    · have hgy : y.1 ∈ _root_.LinearMap.ker g := by
        simpa only [_root_.LinearMap.mem_ker, ← coe_restrictPiece_apply hg (p + q) y,
          Submodule.coe_eq_zero] using hy
      rw [hker] at hgy
      obtain ⟨x, hx⟩ := hgy
      refine ⟨DirectSum.decompose ℳ x p, Subtype.ext ?_⟩
      have hmap := DirectSum.map_decompose_shift ℳ 𝓝 f.toAddMonoidHom (· + q)
        (add_left_injective q) (fun _ _ hz ↦ hf.map_mem hz) p x
      simpa only [coe_restrictPiece_apply, _root_.LinearMap.toAddMonoidHom_coe, hx,
        DirectSum.decompose_of_mem_same 𝓝 y.2] using hmap
    · obtain ⟨x, rfl⟩ := hy
      have hfx : f x ∈ _root_.LinearMap.ker g := hker ▸ _root_.LinearMap.mem_range_self f x
      rw [_root_.LinearMap.mem_ker]
      exact Subtype.ext (by simpa only [coe_restrictPiece_apply, Submodule.coe_zero] using
        _root_.LinearMap.mem_ker.mp hfx)
    · have hgy : y.1 ∈ _root_.LinearMap.ker g := by
        simpa only [_root_.LinearMap.mem_ker, ← coe_restrictPiece_apply hg n y,
          Submodule.coe_eq_zero] using hy
      rw [hker] at hgy
      obtain ⟨x, hx⟩ := hgy
      have hsum := DirectSum.decompose_map_eq_sum ℳ 𝓝 f.toAddMonoidHom (· + q)
        (fun _ _ hz ↦ hf.map_mem hz) x n
      simp only [_root_.LinearMap.toAddMonoidHom_coe] at hsum
      rw [hx, DirectSum.decompose_of_mem_same 𝓝 y.2] at hsum
      apply Subtype.ext
      rw [Submodule.coe_zero, hsum]
      exact Finset.sum_eq_zero fun p hp ↦ absurd (Finset.mem_filter.mp hp).2 (hn p)
  · rintro ⟨hpieces, hmiss⟩
    refine le_antisymm (fun y hy ↦ ?_) ?_
    · rw [_root_.LinearMap.mem_ker] at hy
      classical
      rw [← DirectSum.sum_support_decompose 𝓝 y]
      refine Submodule.sum_mem _ fun n _ ↦ ?_
      let yn : 𝓝 n := DirectSum.decompose 𝓝 y n
      have hyn_ker : yn ∈ _root_.LinearMap.ker (IsHomogeneous.restrictPiece hg n) := by
        rw [_root_.LinearMap.mem_ker]
        apply Subtype.ext
        have hmap := DirectSum.map_decompose_shift 𝓝 𝒞 g.toAddMonoidHom (· + r)
          (add_left_injective r) (fun _ _ hz ↦ hg.map_mem hz) n y
        simpa only [coe_restrictPiece_apply, _root_.LinearMap.toAddMonoidHom_coe, hy,
          DirectSum.decompose_zero, DirectSum.zero_apply, Submodule.coe_zero] using hmap
      by_cases hex : ∃ p : ι, p + q = n
      · obtain ⟨p, rfl⟩ := hex
        rw [_root_.LinearMap.exact_iff.mp (hpieces p)] at hyn_ker
        obtain ⟨x, hx⟩ := hyn_ker
        exact ⟨x, by simpa only [coe_restrictPiece_apply] using congrArg Subtype.val hx⟩
      · push Not at hex
        have hyn0 : yn = 0 := (Submodule.mem_bot R).mp (hmiss n hex ▸ hyn_ker)
        change (yn : N) ∈ _root_.LinearMap.range f
        rw [hyn0, Submodule.coe_zero]
        exact Submodule.zero_mem _
    · rintro _ ⟨x, rfl⟩
      induction x using DirectSum.Decomposition.inductionOn ℳ with
      | zero => simp
      | @homogeneous p x =>
        rw [_root_.LinearMap.mem_ker]
        have h0 := (hpieces p).apply_apply_eq_zero x
        simpa only [coe_restrictPiece_apply, Submodule.coe_zero] using congrArg Subtype.val h0
      | add x₁ x₂ hx₁ hx₂ =>
        rw [map_add]
        exact Submodule.add_mem _ hx₁ hx₂

/-- Over an arbitrary semiring `R` and an additive group `ι` of degrees, composable homogeneous
`R`-linear maps between internally decomposed `R`-modules are exact if and only if every piece pair
`(hf.restrictPiece p, hg.restrictPiece (p + q))` is exact. -/
theorem IsHomogeneous.exact_iff_of_addGroup [AddGroup ι]
    {f : M →ₗ[R] N} {g : N →ₗ[R] P} {q r : ι}
    (hf : IsHomogeneous f ℳ 𝓝 q) (hg : IsHomogeneous g 𝓝 𝒞 r) :
    Function.Exact f g ↔
      ∀ p : ι, Function.Exact (IsHomogeneous.restrictPiece hf p)
        (IsHomogeneous.restrictPiece hg (p + q)) := by
  rw [IsHomogeneous.exact_iff hf hg]
  exact and_iff_left fun n hn ↦ absurd (by rw [add_assoc, neg_add_cancel, add_zero]) (hn (n + -q))

end Exact

section Witnesses

/-- The right-shift `ℤ`-linear endomorphism on `⨁ _ : ℕ, ℤ` sending the `n`-th generator `e_n` to
`e_{n+1}`. -/
def natRightShift : (⨁ _ : ℕ, ℤ) →ₗ[ℤ] (⨁ _ : ℕ, ℤ) :=
  DirectSum.toModule ℤ ℕ (⨁ _ : ℕ, ℤ) fun n ↦ DirectSum.lof ℤ ℕ (fun _ ↦ ℤ) (n + 1)

/-- Definitional unfolding of `natRightShift` via `DirectSum.toModule`. -/
theorem natRightShift_def :
    natRightShift =
      DirectSum.toModule ℤ ℕ (⨁ _ : ℕ, ℤ) fun n ↦ DirectSum.lof ℤ ℕ (fun _ ↦ ℤ) (n + 1) :=
  rfl

/-- Evaluating `natRightShift` on a degree-`n` generator shifts it to degree `n + 1`. -/
@[simp, grind =]
theorem natRightShift_lof (n : ℕ) (m : ℤ) :
    natRightShift (DirectSum.lof ℤ ℕ (fun _ ↦ ℤ) n m) =
      DirectSum.lof ℤ ℕ (fun _ ↦ ℤ) (n + 1) m := by
  simp [natRightShift_def]

/-- `natRightShift` is a nonzero `ℤ`-linear map on `⨁ _ : ℕ, ℤ`. -/
theorem natRightShift_ne_zero : natRightShift ≠ 0 := by
  intro h
  have h1 : natRightShift (DirectSum.lof ℤ ℕ (fun _ ↦ ℤ) 0 1) 1 = 0 := by
    rw [h]
    rfl
  rw [natRightShift_lof, DirectSum.lof_eq_of, DirectSum.of_eq_same] at h1
  omega

/-- `natRightShift` is homogeneous of degree `1` with respect to `DirectSum.summand`. -/
theorem isHomogeneous_natRightShift :
    IsHomogeneous natRightShift (DirectSum.summand ℤ (fun _ : ℕ ↦ ℤ))
      (DirectSum.summand ℤ (fun _ : ℕ ↦ ℤ)) 1 := by
  rw [isHomogeneous_def]
  intro n x hx
  obtain ⟨m, rfl⟩ := DirectSum.mem_summand.mp hx
  rw [← DirectSum.lof_eq_of ℤ, natRightShift_lof]
  exact DirectSum.lof_mem_summand (R := ℤ) (M := fun _ : ℕ ↦ ℤ) (n + 1) m

/-- Every piece restriction of `natRightShift` is surjective, even though `natRightShift` itself
misses degree `0`. -/
theorem surjective_restrictPiece_natRightShift (p : ℕ) :
    Function.Surjective (IsHomogeneous.restrictPiece isHomogeneous_natRightShift p) := by
  intro y
  obtain ⟨m, hm⟩ := DirectSum.mem_summand.mp y.2
  refine ⟨⟨DirectSum.lof ℤ ℕ (fun _ ↦ ℤ) p m,
    DirectSum.lof_mem_summand (R := ℤ) (M := fun _ : ℕ ↦ ℤ) p m⟩, Subtype.ext ?_⟩
  rw [coe_restrictPiece_apply, natRightShift_lof, DirectSum.lof_eq_of, hm]

/-- `natRightShift` is globally injective on `⨁ _ : ℕ, ℤ`. -/
theorem injective_natRightShift : Function.Injective natRightShift := by
  rw [IsHomogeneous.injective_iff_of_decomposition isHomogeneous_natRightShift]
  intro p x y hxy
  obtain ⟨mx, hmx⟩ := DirectSum.mem_summand.mp x.2
  obtain ⟨my, hmy⟩ := DirectSum.mem_summand.mp y.2
  apply Subtype.ext
  rw [← hmx, ← hmy]
  congr 1
  have hval : natRightShift x = natRightShift y := by
    simpa only [coe_restrictPiece_apply] using congrArg Subtype.val hxy
  rw [← hmx, ← hmy, ← DirectSum.lof_eq_of ℤ, ← DirectSum.lof_eq_of ℤ,
    natRightShift_lof, natRightShift_lof] at hval
  simpa only [DirectSum.lof_eq_of, DirectSum.of_eq_same] using
    congrArg (fun z : ⨁ _ : ℕ, ℤ ↦ z (p + 1)) hval

/-- Every piece restriction of `natRightShift` is bijective from degree `p` to degree `p + 1`. -/
theorem bijective_restrictPiece_natRightShift (p : ℕ) :
    Function.Bijective (IsHomogeneous.restrictPiece isHomogeneous_natRightShift p) :=
  ⟨IsHomogeneous.injective_restrictPiece isHomogeneous_natRightShift injective_natRightShift p,
    surjective_restrictPiece_natRightShift p⟩

/-- The degree-`0` generator `DirectSum.lof ℤ ℕ (fun _ ↦ ℤ) 0 1` does not belong to the range of
`natRightShift`. -/
theorem lof_zero_notMem_range_natRightShift :
    DirectSum.lof ℤ ℕ (fun _ ↦ ℤ) 0 1 ∉ _root_.LinearMap.range natRightShift := by
  have hcoord0 : ∀ x : ⨁ _ : ℕ, ℤ, natRightShift x 0 = 0 := by
    intro x
    induction x using DirectSum.induction_on with
    | zero => rfl
    | of n m =>
      rw [← DirectSum.lof_eq_of ℤ, natRightShift_lof, DirectSum.lof_eq_of,
        DirectSum.of_eq_of_ne _ _ _ (Nat.succ_ne_zero n).symm]
    | add x y hx hy => simp [hx, hy]
  rintro ⟨x, hx⟩
  have h0 := congrArg (fun z : ⨁ _ : ℕ, ℤ ↦ z 0) hx
  rw [hcoord0 x, DirectSum.lof_eq_of, DirectSum.of_eq_same] at h0
  omega

/-- `natRightShift` is not surjective on `⨁ _ : ℕ, ℤ` because its output misses the degree-`0`
generator, demonstrating sharpness of the unhit-degree vanishing clause in
`IsHomogeneous.surjective_iff`. -/
theorem not_surjective_natRightShift : ¬ Function.Surjective natRightShift :=
  fun hsurj ↦ lof_zero_notMem_range_natRightShift (hsurj _)

/-- The inhomogeneous `ℤ`-linear endomorphism on `⨁ _ : ℕ, ℤ` sending every generator `e_n` to
`e_0 + e_1`. -/
def natMixedMap : (⨁ _ : ℕ, ℤ) →ₗ[ℤ] (⨁ _ : ℕ, ℤ) :=
  DirectSum.toModule ℤ ℕ (⨁ _ : ℕ, ℤ) fun _ ↦
    DirectSum.lof ℤ ℕ (fun _ ↦ ℤ) 0 + DirectSum.lof ℤ ℕ (fun _ ↦ ℤ) 1

/-- Definitional unfolding of `natMixedMap` via `DirectSum.toModule`. -/
theorem natMixedMap_def :
    natMixedMap =
      DirectSum.toModule ℤ ℕ (⨁ _ : ℕ, ℤ) fun _ ↦
        DirectSum.lof ℤ ℕ (fun _ ↦ ℤ) 0 + DirectSum.lof ℤ ℕ (fun _ ↦ ℤ) 1 :=
  rfl

/-- Evaluating `natMixedMap` on any degree-`n` generator distributes its value across degrees `0`
and `1`. -/
@[simp, grind =]
theorem natMixedMap_lof (n : ℕ) (m : ℤ) :
    natMixedMap (DirectSum.lof ℤ ℕ (fun _ ↦ ℤ) n m) =
      DirectSum.lof ℤ ℕ (fun _ ↦ ℤ) 0 m + DirectSum.lof ℤ ℕ (fun _ ↦ ℤ) 1 m := by
  simp [natMixedMap_def]

/-- `natMixedMap` is not homogeneous of any degree `q : ℕ` on `⨁ _ : ℕ, ℤ`. -/
theorem not_isHomogeneous_natMixedMap (q : ℕ) :
    ¬ IsHomogeneous natMixedMap (DirectSum.summand ℤ (fun _ : ℕ ↦ ℤ))
      (DirectSum.summand ℤ (fun _ : ℕ ↦ ℤ)) q := by
  intro hq
  have hmem := hq.map_mem (DirectSum.lof_mem_summand (R := ℤ) (M := fun _ : ℕ ↦ ℤ) 0 1)
  rw [zero_add, natMixedMap_lof] at hmem
  obtain ⟨m, hm⟩ := DirectSum.mem_summand.mp hmem
  by_cases hq0 : q = 0
  · subst hq0
    have h1 := congrArg (fun z : ⨁ _ : ℕ, ℤ ↦ z 1) hm
    simp [DirectSum.lof_eq_of, DirectSum.of_eq_of_ne] at h1
  · have h0 := congrArg (fun z : ⨁ _ : ℕ, ℤ ↦ z 0) hm
    have hne : (0 : ℕ) ≠ q := Ne.symm hq0
    simp [DirectSum.lof_eq_of, DirectSum.of_eq_of_ne, hne] at h0

/-- Non-vacuity witness: there exists a nonzero degree-`1` homogeneous `ℤ`-linear endomorphism on
the `[Nontrivial]` internally graded module `⨁ _ : ℕ, ℤ`. -/
theorem exists_ne_zero_isHomogeneous_summand_nat_int :
    ∃ f : (⨁ _ : ℕ, ℤ) →ₗ[ℤ] (⨁ _ : ℕ, ℤ),
      f ≠ 0 ∧ IsHomogeneous f (DirectSum.summand ℤ (fun _ : ℕ ↦ ℤ))
        (DirectSum.summand ℤ (fun _ : ℕ ↦ ℤ)) 1 :=
  ⟨natRightShift, natRightShift_ne_zero, isHomogeneous_natRightShift⟩

/-- Non-tautology witness: there exists a `ℤ`-linear endomorphism on `⨁ _ : ℕ, ℤ` that is not
homogeneous of any degree `q : ℕ`. -/
theorem exists_not_isHomogeneous_summand_nat_int :
    ∃ g : (⨁ _ : ℕ, ℤ) →ₗ[ℤ] (⨁ _ : ℕ, ℤ),
      ∀ q : ℕ, ¬ IsHomogeneous g (DirectSum.summand ℤ (fun _ : ℕ ↦ ℤ))
        (DirectSum.summand ℤ (fun _ : ℕ ↦ ℤ)) q :=
  ⟨natMixedMap, not_isHomogeneous_natMixedMap⟩

end Witnesses

end LinearMap
