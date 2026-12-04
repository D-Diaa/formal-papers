module

public import PaperLib.Algebra.LieSuperalgebra.Basic

/-!
# Hom-Lie Superalgebras: Foundations, Structural Mixins, Morphisms, and Equivalences

Foundational theory of Hom-Lie superalgebras over commutative rings, built on the superspace and
Lie superalgebra infrastructure in `PaperLib.Algebra.Superalgebra` and
`PaperLib.Algebra.LieSuperalgebra`.

A Hom-Lie superalgebra over a commutative ring `R` is an internally `ZMod 2`-graded `R`-module
`(L, ℒ)` equipped with an even `R`-bilinear superbracket `[·, ·] : L →ₗ[R] L →ₗ[R] L` and an even
`R`-linear twist endomorphism `α : L →ₗ[R] L` satisfying graded skew-symmetry and the graded
Hom-Jacobi identity.

## Main definitions

- `PaperLib.Superalgebra.HomLieSuperalgebra`: typeclass for a Hom-Lie superalgebra
  `(L, ℒ, [·, ·], α)` over a commutative ring `R`.
- Structural `Prop` mixins: `PaperLib.Superalgebra.HomLieSuperalgebra.IsMultiplicative`,
  `PaperLib.Superalgebra.HomLieSuperalgebra.IsRegular`,
  `PaperLib.Superalgebra.HomLieSuperalgebra.IsAbelian`, and the twist automorphism
  `PaperLib.Superalgebra.HomLieSuperalgebra.twistEquiv`.
- Canonical constructions: `PaperLib.Superalgebra.HomLieSuperalgebra.ofLieSuperalgebra`,
  `PaperLib.Superalgebra.HomLieSuperalgebra.toLieSuperalgebra`,
  `PaperLib.Superalgebra.HomLieSuperalgebra.abelian`, and the witness
  `PaperLib.Superalgebra.HomLieSuperalgebra.affineSuperHomLie`.
- Morphisms and equivalences: `PaperLib.Superalgebra.HomLieSuperalgebra.Hom`,
  `PaperLib.Superalgebra.HomLieSuperalgebra.Equiv`,
  `PaperLib.Superalgebra.HomLieSuperalgebra.Equiv.ofBijective`.

## Main results

- Core identities: `PaperLib.Superalgebra.HomLieSuperalgebra.isHomogeneous_twist`,
  `PaperLib.Superalgebra.HomLieSuperalgebra.proj_twist`,
  `PaperLib.Superalgebra.HomLieSuperalgebra.bracket_swap`,
  `PaperLib.Superalgebra.HomLieSuperalgebra.bracket_skew_of_mem_zero_left`,
  `PaperLib.Superalgebra.HomLieSuperalgebra.bracket_skew_of_mem_zero_right`,
  `PaperLib.Superalgebra.HomLieSuperalgebra.bracket_self_eq_zero_of_mem_zero`,
  `PaperLib.Superalgebra.HomLieSuperalgebra.bracket_bracket_twist`,
  `PaperLib.Superalgebra.HomLieSuperalgebra.bracket_twist_bracket`,
  `PaperLib.Superalgebra.HomLieSuperalgebra.bracket_eq_zero_comm_of_mem`,
  `PaperLib.Superalgebra.HomLieSuperalgebra.isHomogeneousBilinearMap_zero_bracket`.
- Equivalence transfer lemmas:
  `PaperLib.Superalgebra.HomLieSuperalgebra.isMultiplicative_of_equiv`,
  `PaperLib.Superalgebra.HomLieSuperalgebra.isRegular_of_equiv`,
  `PaperLib.Superalgebra.HomLieSuperalgebra.isAbelian_of_equiv`,
  `PaperLib.Superalgebra.HomLieSuperalgebra.isRegular_iff_of_equiv`.
- Non-vacuity witness: `PaperLib.Superalgebra.HomLieSuperalgebra.isRegular_affineSuperHomLie`
  and `PaperLib.Superalgebra.HomLieSuperalgebra.affineSuperHomLie_int_neg_one_nontrivial` on
  `R × R` for any unit `u : Rˣ`.

## References

- F. Ammar, A. Makhlouf, and N. Saadaoui, *Cohomology of Hom-Lie superalgebras and q-deformed Witt
  superalgebra*, Czechoslovak Math. J. **63** (2013), 721–761, doi:10.1007/s10587-013-0049-6.
- V. G. Kac, *Lie superalgebras*, Adv. Math. **26** (1977), 8–96,
  doi:10.1016/0001-8708(77)90017-2.
- Y. Liu, L. Chen, and Y. Ma, *Hom-Nijienhuis operators and T*-extensions of hom-Lie superalgebras*,
  Linear Algebra Appl. **439** (2013), 2131–2144, doi:10.1016/j.laa.2013.06.006.
- M. Scheunert, *The Theory of Lie Superalgebras*, Lecture Notes in Math. 716, Springer, Berlin,
  1979, doi:10.1007/bfb0070929.
-/

public section

universe u v w w₁

open _root_.Superalgebra

namespace PaperLib.Superalgebra

/-- A Hom-Lie superalgebra structure over a commutative ring `R` on an internally `ZMod 2`-graded
`R`-module `(L, ℒ)` consists of an even `R`-bilinear superbracket `[·, ·]` and an even `R`-linear
twist endomorphism `α` satisfying graded skew-symmetry and the graded Hom-Jacobi identity. -/
class HomLieSuperalgebra (R : Type*) {L : Type*} [CommRing R] [AddCommGroup L] [Module R L]
    (ℒ : ZMod 2 → Submodule R L) [DirectSum.Decomposition ℒ] where
  /-- The `R`-bilinear superbracket `[·, ·] : L →ₗ[R] L →ₗ[R] L`. -/
  bracket : L →ₗ[R] L →ₗ[R] L
  /-- The even `R`-linear twist endomorphism `α : L →ₗ[R] L`. -/
  twist : L →ₗ[R] L
  /-- The superbracket preserves the `ZMod 2`-grading: `[ℒ i, ℒ j] ⊆ ℒ (i + j)`. -/
  bracket_mem_grading : ∀ ⦃i j : ZMod 2⦄ ⦃x y : L⦄, x ∈ ℒ i → y ∈ ℒ j → bracket x y ∈ ℒ (i + j)
  /-- The twist endomorphism is even: `α (ℒ i) ⊆ ℒ i`. -/
  twist_mem_grading : ∀ ⦃i : ZMod 2⦄ ⦃x : L⦄, x ∈ ℒ i → twist x ∈ ℒ i
  /-- Graded skew-symmetry: `[x, y] = -((-1) ^ (i * j) • [y, x])` for `x ∈ ℒ i`, `y ∈ ℒ j`. -/
  bracket_skew :
    ∀ ⦃i j : ZMod 2⦄ ⦃x y : L⦄, x ∈ ℒ i → y ∈ ℒ j →
      bracket x y = -(_root_.Superalgebra.koszulSign i j • bracket y x)
  /-- Graded Hom-Jacobi identity on homogeneous triples `x ∈ ℒ i`, `y ∈ ℒ j`, `z ∈ ℒ k`. -/
  bracket_homJacobi :
    ∀ ⦃i j k : ZMod 2⦄ ⦃x y z : L⦄, x ∈ ℒ i → y ∈ ℒ j → z ∈ ℒ k →
      _root_.Superalgebra.koszulSign i k • bracket (twist x) (bracket y z) +
        _root_.Superalgebra.koszulSign k j • bracket (twist z) (bracket x y) +
        _root_.Superalgebra.koszulSign j i • bracket (twist y) (bracket z x) = 0

namespace HomLieSuperalgebra

private lemma map_units_smul {R M N : Type*} [Semiring R] [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] (f : M →ₗ[R] N) (u : ℤˣ) (x : M) : f (u • x) = u • f x := by
  rcases Int.units_eq_one_or u with rfl | rfl <;> simp

private lemma proj_even_linearMap {R M N : Type*} [Semiring R] [AddCommMonoid M] [Module R M]
    [AddCommMonoid N] [Module R N] (ℳ : ZMod 2 → Submodule R M) [DirectSum.Decomposition ℳ]
    (𝒩 : ZMod 2 → Submodule R N) [DirectSum.Decomposition 𝒩] {f : M →ₗ[R] N}
    (hf : ∀ ⦃i : ZMod 2⦄ ⦃x : M⦄, x ∈ ℳ i → f x ∈ 𝒩 i) (i : ZMod 2) (x : M) :
    proj 𝒩 i (f x) = f (proj ℳ i x) := by
  have h0 : f (proj ℳ 0 x) ∈ 𝒩 0 := hf (proj_mem ℳ 0 x)
  have h1 : f (proj ℳ 1 x) ∈ 𝒩 1 := hf (proj_mem ℳ 1 x)
  conv_lhs => rw [← proj_zero_add_proj_one ℳ x, map_add, map_add]
  rcases eq_zero_or_eq_one i with rfl | rfl
  · rw [proj_of_mem_same 𝒩 h0, proj_of_mem_ne 𝒩 h1 (by decide), add_zero]
  · rw [proj_of_mem_ne 𝒩 h0 (by decide), proj_of_mem_same 𝒩 h1, zero_add]

private lemma linearEquiv_symm_mem_of_even {R M N : Type*} [Semiring R] [AddCommGroup M]
    [Module R M] [AddCommGroup N] [Module R N] (ℳ : ZMod 2 → Submodule R M)
    [DirectSum.Decomposition ℳ] (𝒩 : ZMod 2 → Submodule R N) [DirectSum.Decomposition 𝒩]
    (e : M ≃ₗ[R] N) (he : ∀ ⦃i : ZMod 2⦄ ⦃x : M⦄, x ∈ ℳ i → e x ∈ 𝒩 i)
    {i : ZMod 2} {y : N} (hy : y ∈ 𝒩 i) : e.symm y ∈ ℳ i := by
  have hproj : proj 𝒩 i (e (e.symm y)) = e (proj ℳ i (e.symm y)) :=
    proj_even_linearMap ℳ 𝒩 (f := e.toLinearMap) he i (e.symm y)
  rw [e.apply_symm_apply, proj_of_mem_same 𝒩 hy] at hproj
  have heq : e.symm y = proj ℳ i (e.symm y) :=
    e.injective ((e.apply_symm_apply y).trans hproj)
  exact heq ▸ proj_mem ℳ i (e.symm y)

/-! ### Core identities -/

section CoreIdentities
variable {R L : Type*} [CommRing R] [AddCommGroup L] [Module R L]
variable (ℒ : ZMod 2 → Submodule R L) [DirectSum.Decomposition ℒ] [HomLieSuperalgebra R ℒ]

/-- The twist endomorphism of a Hom-Lie superalgebra is homogeneous of even parity `0`. -/
theorem isHomogeneous_twist : TauCeti.LinearMap.IsHomogeneous (twist ℒ) ℒ ℒ 0 :=
  TauCeti.LinearMap.isHomogeneous_def.mpr fun _ _ hx ↦ by
    rw [add_zero]
    exact twist_mem_grading hx

/-- Homogeneous projections commute with the twist endomorphism `twist ℒ`. -/
@[simp, grind =]
theorem proj_twist (i : ZMod 2) (x : L) : proj ℒ i (twist ℒ x) = twist ℒ (proj ℒ i x) :=
  proj_even_linearMap ℒ ℒ (fun _ _ hx ↦ twist_mem_grading hx) i x

/-- Swapping arguments in the superbracket and scaling by `koszulSign i j` negates the bracket. -/
theorem bracket_swap {i j : ZMod 2} {x y : L} (hx : x ∈ ℒ i) (hy : y ∈ ℒ j) :
    koszulSign i j • bracket ℒ y x = -bracket ℒ x y := by
  rw [bracket_skew hx hy, neg_neg]

/-- An even element `x ∈ ℒ 0` skew-commutes with every element `y : L`. -/
theorem bracket_skew_of_mem_zero_left {x : L} (hx : x ∈ ℒ 0) (y : L) :
    bracket ℒ x y = -bracket ℒ y x := by
  have hhom : ∀ {j : ZMod 2} {z : L}, z ∈ ℒ j → bracket ℒ x z = -bracket ℒ z x := fun hz ↦ by
    rw [bracket_skew hx hz, koszulSign_zero_left, one_smul]
  rw [← proj_zero_add_proj_one ℒ y, map_add, map_add, LinearMap.add_apply,
    hhom (proj_mem ℒ 0 y), hhom (proj_mem ℒ 1 y), neg_add]

/-- Every element `x : L` skew-commutes with an even element `y ∈ ℒ 0`. -/
theorem bracket_skew_of_mem_zero_right (x : L) {y : L} (hy : y ∈ ℒ 0) :
    bracket ℒ x y = -bracket ℒ y x := by
  rw [bracket_skew_of_mem_zero_left ℒ hy x, neg_neg]

/-- When `2` is invertible in `R`, every even element `x ∈ ℒ 0` satisfies `[x, x] = 0`. -/
theorem bracket_self_eq_zero_of_mem_zero [Invertible (2 : R)] {x : L} (hx : x ∈ ℒ 0) :
    bracket ℒ x x = 0 := by
  have h2 : (2 : R) • bracket ℒ x x = 0 := by
    rw [two_smul]
    conv_rhs => rw [← add_neg_cancel (bracket ℒ x x)]
    conv_lhs => rhs; rw [bracket_skew_of_mem_zero_left ℒ hx x]
  rw [← one_smul R (bracket ℒ x x), ← invOf_mul_self (2 : R), mul_smul, h2, smul_zero]

/-- Left-nested form of the graded Hom-Jacobi identity for homogeneous `x ∈ ℒ i`, `y ∈ ℒ j` and
arbitrary `z : L`:
`[[x, y], α z] = [α x, [y, z]] - (-1) ^ (i * j) • [α y, [x, z]]`. -/
theorem bracket_bracket_twist {i j : ZMod 2} {x y : L} (z : L)
    (hx : x ∈ ℒ i) (hy : y ∈ ℒ j) :
    bracket ℒ (bracket ℒ x y) (twist ℒ z) =
      bracket ℒ (twist ℒ x) (bracket ℒ y z) -
        koszulSign i j • bracket ℒ (twist ℒ y) (bracket ℒ x z) := by
  have hhom : ∀ {k : ZMod 2} {w : L}, w ∈ ℒ k →
      bracket ℒ (bracket ℒ x y) (twist ℒ w) =
        bracket ℒ (twist ℒ x) (bracket ℒ y w) -
          koszulSign i j • bracket ℒ (twist ℒ y) (bracket ℒ x w) := fun {k w} hw ↦ by
    have hcyc := congrArg (fun a ↦ koszulSign i k • a) (bracket_homJacobi hx hy hw)
    simp only [smul_add, smul_zero, smul_smul, koszulSign_mul_self, one_smul] at hcyc
    have h1 : (koszulSign i k * koszulSign k j) • bracket ℒ (twist ℒ w) (bracket ℒ x y) =
        -bracket ℒ (bracket ℒ x y) (twist ℒ w) := by
      rw [bracket_skew (twist_mem_grading hw) (bracket_mem_grading hx hy), smul_neg, smul_smul,
        koszulSign_add_right, koszulSign_comm k i, ← mul_assoc, mul_right_comm (koszulSign i k),
        koszulSign_mul_self, one_mul, koszulSign_mul_self, one_smul]
    have h2 : (koszulSign i k * koszulSign j i) • bracket ℒ (twist ℒ y) (bracket ℒ w x) =
        -(koszulSign i j • bracket ℒ (twist ℒ y) (bracket ℒ x w)) := by
      rw [bracket_skew hw hx, map_neg, map_units_smul, smul_neg, smul_smul,
        koszulSign_comm k i, koszulSign_comm j i, mul_right_comm, koszulSign_mul_self, one_mul]
    rw [h1, h2] at hcyc
    exact eq_of_sub_eq_zero
      (by simpa only [sub_eq_add_neg, neg_add, neg_neg, neg_zero, add_assoc, add_comm,
        add_left_comm] using congrArg Neg.neg hcyc)
  rw [← proj_zero_add_proj_one ℒ z]
  simp only [map_add, smul_add]
  rw [hhom (proj_mem ℒ 0 z), hhom (proj_mem ℒ 1 z)]
  abel

/-- Right-nested rearrangement of the graded Hom-Jacobi identity for homogeneous `x ∈ ℒ i`,
`y ∈ ℒ j` and arbitrary `z : L`:
`[α x, [y, z]] = [[x, y], α z] + (-1) ^ (i * j) • [α y, [x, z]]`. -/
theorem bracket_twist_bracket {i j : ZMod 2} {x y : L} (z : L)
    (hx : x ∈ ℒ i) (hy : y ∈ ℒ j) :
    bracket ℒ (twist ℒ x) (bracket ℒ y z) =
      bracket ℒ (bracket ℒ x y) (twist ℒ z) +
        koszulSign i j • bracket ℒ (twist ℒ y) (bracket ℒ x z) :=
  eq_add_of_sub_eq (bracket_bracket_twist ℒ z hx hy).symm

/-- On homogeneous elements, vanishing of the superbracket is symmetric in its two arguments. -/
theorem bracket_eq_zero_comm_of_mem {i j : ZMod 2} {x y : L} (hx : x ∈ ℒ i) (hy : y ∈ ℒ j) :
    bracket ℒ x y = 0 ↔ bracket ℒ y x = 0 :=
  ⟨fun h ↦ by rw [bracket_skew hy hx, h, smul_zero, neg_zero],
   fun h ↦ by rw [bracket_skew hx hy, h, smul_zero, neg_zero]⟩

/-- The superbracket of a Hom-Lie superalgebra is a homogeneous bilinear map of even parity `0`. -/
theorem isHomogeneousBilinearMap_zero_bracket : IsHomogeneousBilinearMap ℒ 0 (bracket ℒ) :=
  fun _ _ _ _ hx hy ↦ by
    rw [add_zero]
    exact bracket_mem_grading hx hy

end CoreIdentities

/-! ### Structural mixins: multiplicative, regular, and abelian Hom-Lie superalgebras -/

/-- A Hom-Lie superalgebra `(L, ℒ, [·, ·], α)` is multiplicative if its twist endomorphism `α`
preserves the superbracket: `α [x, y] = [α x, α y]`. -/
class IsMultiplicative (R : Type*) {L : Type*} [CommRing R] [AddCommGroup L] [Module R L]
    (ℒ : ZMod 2 → Submodule R L) [DirectSum.Decomposition ℒ] [HomLieSuperalgebra R ℒ] :
    Prop where
  /-- The twist endomorphism preserves the superbracket. -/
  map_bracket : ∀ x y : L, twist ℒ (bracket ℒ x y) = bracket ℒ (twist ℒ x) (twist ℒ y)

/-- A Hom-Lie superalgebra `(L, ℒ, [·, ·], α)` is regular if it is multiplicative and its twist
endomorphism `α` is bijective. -/
class IsRegular (R : Type*) {L : Type*} [CommRing R] [AddCommGroup L] [Module R L]
    (ℒ : ZMod 2 → Submodule R L) [DirectSum.Decomposition ℒ] [HomLieSuperalgebra R ℒ] :
    Prop extends IsMultiplicative R ℒ where
  /-- The twist endomorphism is bijective. -/
  bijective_twist : Function.Bijective (twist ℒ)

/-- A Hom-Lie superalgebra `(L, ℒ, [·, ·], α)` is abelian if its superbracket vanishes
identically. -/
class IsAbelian (R : Type*) {L : Type*} [CommRing R] [AddCommGroup L] [Module R L]
    (ℒ : ZMod 2 → Submodule R L) [DirectSum.Decomposition ℒ] [HomLieSuperalgebra R ℒ] :
    Prop where
  /-- The superbracket vanishes identically. -/
  bracket_eq_zero : ∀ x y : L, bracket ℒ x y = 0

section MixinAPI
variable {R L : Type*} [CommRing R] [AddCommGroup L] [Module R L]
variable (ℒ : ZMod 2 → Submodule R L) [DirectSum.Decomposition ℒ] [HomLieSuperalgebra R ℒ]

/-- Characterization of `IsMultiplicative R ℒ`. -/
theorem isMultiplicative_iff :
    IsMultiplicative R ℒ ↔
      ∀ x y : L, twist ℒ (bracket ℒ x y) = bracket ℒ (twist ℒ x) (twist ℒ y) :=
  ⟨fun h ↦ h.map_bracket, fun h ↦ ⟨h⟩⟩

/-- Characterization of `IsRegular R ℒ`. -/
theorem isRegular_iff :
    IsRegular R ℒ ↔ IsMultiplicative R ℒ ∧ Function.Bijective (twist ℒ) :=
  ⟨fun h ↦ ⟨h.toIsMultiplicative, h.bijective_twist⟩,
   fun ⟨h₁, h₂⟩ ↦ { toIsMultiplicative := h₁, bijective_twist := h₂ }⟩

/-- Characterization of `IsAbelian R ℒ`. -/
theorem isAbelian_iff : IsAbelian R ℒ ↔ ∀ x y : L, bracket ℒ x y = 0 :=
  ⟨fun h ↦ h.bracket_eq_zero, fun h ↦ ⟨h⟩⟩

/-- The twist endomorphism of a regular Hom-Lie superalgebra is injective. -/
theorem twist_injective [IsRegular R ℒ] : Function.Injective (twist ℒ) :=
  (IsRegular.bijective_twist (R := R) (ℒ := ℒ)).injective

/-- The twist endomorphism of a regular Hom-Lie superalgebra is surjective. -/
theorem twist_surjective [IsRegular R ℒ] : Function.Surjective (twist ℒ) :=
  (IsRegular.bijective_twist (R := R) (ℒ := ℒ)).surjective

/-- The twist endomorphism of a regular Hom-Lie superalgebra bundled as an `R`-linear
automorphism `L ≃ₗ[R] L`. -/
@[expose]
noncomputable def twistEquiv [IsRegular R ℒ] : L ≃ₗ[R] L :=
  LinearEquiv.ofBijective (twist ℒ) (IsRegular.bijective_twist (R := R) (ℒ := ℒ))

/-- Definitional unfolding of `twistEquiv ℒ`. -/
theorem twistEquiv_def [IsRegular R ℒ] :
    twistEquiv ℒ =
      LinearEquiv.ofBijective (twist ℒ) (IsRegular.bijective_twist (R := R) (ℒ := ℒ)) := rfl

/-- Pointwise evaluation of `twistEquiv ℒ` coincides with `twist ℒ`. -/
@[simp, grind =]
theorem twistEquiv_apply [IsRegular R ℒ] (x : L) : twistEquiv ℒ x = twist ℒ x := rfl

/-- The inverse of `twistEquiv ℒ` preserves every homogeneous component `ℒ i`. -/
theorem twistEquiv_symm_mem_grading [IsRegular R ℒ] {i : ZMod 2} {x : L} (hx : x ∈ ℒ i) :
    (twistEquiv ℒ).symm x ∈ ℒ i :=
  linearEquiv_symm_mem_of_even ℒ ℒ (twistEquiv ℒ) (fun _ _ hz ↦ twist_mem_grading hz) hx

/-- The inverse of `twistEquiv ℒ` preserves the superbracket. -/
theorem twistEquiv_symm_bracket [IsRegular R ℒ] (x y : L) :
    (twistEquiv ℒ).symm (bracket ℒ x y) =
      bracket ℒ ((twistEquiv ℒ).symm x) ((twistEquiv ℒ).symm y) := by
  apply twist_injective ℒ
  change twistEquiv ℒ ((twistEquiv ℒ).symm (bracket ℒ x y)) =
    twist ℒ (bracket ℒ ((twistEquiv ℒ).symm x) ((twistEquiv ℒ).symm y))
  rw [(twistEquiv ℒ).apply_symm_apply, IsMultiplicative.map_bracket, ← twistEquiv_apply,
    ← twistEquiv_apply, (twistEquiv ℒ).apply_symm_apply, (twistEquiv ℒ).apply_symm_apply]

end MixinAPI

/-! ### Canonical constructions -/

section Constructions
variable {R L : Type*} [CommRing R] [AddCommGroup L] [Module R L]
variable (ℒ : ZMod 2 → Submodule R L) [DirectSum.Decomposition ℒ]

/-- Every Lie superalgebra `(L, ℒ)` is a Hom-Lie superalgebra with twist `LinearMap.id`. -/
@[expose, instance_reducible]
def ofLieSuperalgebra [LieSuperalgebra R ℒ] : HomLieSuperalgebra R ℒ where
  bracket := LieSuperalgebra.bracket ℒ
  twist := LinearMap.id
  bracket_mem_grading := LieSuperalgebra.bracket_mem_grading
  twist_mem_grading := fun _ _ hx ↦ hx
  bracket_skew := LieSuperalgebra.bracket_skew
  bracket_homJacobi := fun {_ _ _ _ _ _} hx hy hz ↦ by
    simpa only [LinearMap.id_apply, add_assoc, add_comm, add_left_comm] using
      LieSuperalgebra.bracket_jacobi_cyclic ℒ hx hy hz

/-- The superbracket of `ofLieSuperalgebra ℒ` is `LieSuperalgebra.bracket ℒ`. -/
@[simp, grind =]
theorem ofLieSuperalgebra_bracket [LieSuperalgebra R ℒ] :
    (ofLieSuperalgebra ℒ).bracket = LieSuperalgebra.bracket ℒ := rfl

/-- The twist endomorphism of `ofLieSuperalgebra ℒ` is `LinearMap.id`. -/
@[simp, grind =]
theorem ofLieSuperalgebra_twist [LieSuperalgebra R ℒ] :
    (ofLieSuperalgebra ℒ).twist = LinearMap.id := rfl

/-- Every Lie superalgebra viewed as a Hom-Lie superalgebra via `ofLieSuperalgebra` is regular. -/
theorem isRegular_ofLieSuperalgebra [LieSuperalgebra R ℒ] :
    let _ := ofLieSuperalgebra ℒ
    IsRegular R ℒ := by
  let _ := ofLieSuperalgebra ℒ
  exact { map_bracket := fun _ _ ↦ rfl, bijective_twist := Function.bijective_id }

/-- A Hom-Lie superalgebra whose twist endomorphism is `LinearMap.id` is a Lie superalgebra. -/
@[expose, instance_reducible]
def toLieSuperalgebra [HomLieSuperalgebra R ℒ] (ht : twist ℒ = LinearMap.id) :
    LieSuperalgebra R ℒ where
  bracket := bracket ℒ
  bracket_mem_grading := bracket_mem_grading
  bracket_skew := bracket_skew
  bracket_jacobi := fun {_ _ _ _} z hx hy ↦ by
    have h := bracket_twist_bracket ℒ z hx hy
    simpa only [ht, LinearMap.id_apply] using h

/-- The superbracket of `toLieSuperalgebra ℒ ht` is `HomLieSuperalgebra.bracket ℒ`. -/
@[simp, grind =]
theorem toLieSuperalgebra_bracket [HomLieSuperalgebra R ℒ] (ht : twist ℒ = LinearMap.id) :
    (toLieSuperalgebra ℒ ht).bracket = bracket ℒ := rfl

/-- Any superspace `(M, ℳ)` equipped with an even `R`-linear endomorphism `θ` carries an abelian
Hom-Lie superalgebra structure with zero bracket and twist `θ`. -/
@[expose, instance_reducible]
def abelian {M : Type*} [AddCommGroup M] [Module R M] (ℳ : ZMod 2 → Submodule R M)
    [DirectSum.Decomposition ℳ] (θ : M →ₗ[R] M)
    (hθ : ∀ ⦃i : ZMod 2⦄ ⦃x : M⦄, x ∈ ℳ i → θ x ∈ ℳ i) : HomLieSuperalgebra R ℳ where
  bracket := 0
  twist := θ
  bracket_mem_grading := fun _ _ _ _ _ _ ↦ zero_mem _
  twist_mem_grading := hθ
  bracket_skew := fun _ _ _ _ _ _ ↦ by simp
  bracket_homJacobi := fun _ _ _ _ _ _ _ _ _ ↦ by simp

/-- The superbracket of `abelian ℳ θ hθ` is `0`. -/
@[simp]
theorem abelian_bracket {M : Type*} [AddCommGroup M] [Module R M] (ℳ : ZMod 2 → Submodule R M)
    [DirectSum.Decomposition ℳ] (θ : M →ₗ[R] M)
    (hθ : ∀ ⦃i : ZMod 2⦄ ⦃x : M⦄, x ∈ ℳ i → θ x ∈ ℳ i) :
    (abelian ℳ θ hθ).bracket = 0 := rfl

/-- The twist endomorphism of `abelian ℳ θ hθ` is `θ`. -/
@[simp]
theorem abelian_twist {M : Type*} [AddCommGroup M] [Module R M] (ℳ : ZMod 2 → Submodule R M)
    [DirectSum.Decomposition ℳ] (θ : M →ₗ[R] M)
    (hθ : ∀ ⦃i : ZMod 2⦄ ⦃x : M⦄, x ∈ ℳ i → θ x ∈ ℳ i) :
    (abelian ℳ θ hθ).twist = θ := rfl

/-- The construction `abelian ℳ θ hθ` is abelian. -/
theorem isAbelian_abelian {M : Type*} [AddCommGroup M] [Module R M] (ℳ : ZMod 2 → Submodule R M)
    [DirectSum.Decomposition ℳ] (θ : M →ₗ[R] M)
    (hθ : ∀ ⦃i : ZMod 2⦄ ⦃x : M⦄, x ∈ ℳ i → θ x ∈ ℳ i) :
    let _ := abelian ℳ θ hθ
    IsAbelian R ℳ := by
  let _ := abelian ℳ θ hθ
  exact ⟨fun _ _ ↦ rfl⟩

/-- The construction `abelian ℳ θ hθ` is multiplicative. -/
theorem isMultiplicative_abelian {M : Type*} [AddCommGroup M] [Module R M]
    (ℳ : ZMod 2 → Submodule R M) [DirectSum.Decomposition ℳ] (θ : M →ₗ[R] M)
    (hθ : ∀ ⦃i : ZMod 2⦄ ⦃x : M⦄, x ∈ ℳ i → θ x ∈ ℳ i) :
    let _ := abelian ℳ θ hθ
    IsMultiplicative R ℳ := by
  let _ := abelian ℳ θ hθ
  exact ⟨fun _ _ ↦ map_zero θ⟩

/-- The construction `abelian ℳ θ hθ` is regular whenever `θ` is bijective. -/
theorem isRegular_abelian {M : Type*} [AddCommGroup M] [Module R M] (ℳ : ZMod 2 → Submodule R M)
    [DirectSum.Decomposition ℳ] (θ : M →ₗ[R] M)
    (hθ : ∀ ⦃i : ZMod 2⦄ ⦃x : M⦄, x ∈ ℳ i → θ x ∈ ℳ i) (hbij : Function.Bijective θ) :
    let _ := abelian ℳ θ hθ
    IsRegular R ℳ := by
  let _ := abelian ℳ θ hθ
  exact { map_bracket := fun _ _ ↦ map_zero θ, bijective_twist := hbij }

end Constructions

/-! ### Morphisms and equivalences of Hom-Lie superalgebras -/

section Morphisms

/-- A morphism of Hom-Lie superalgebras over `R`: an even `R`-linear map preserving both the
superbracket and the twist endomorphism. -/
structure Hom {R : Type u} {L₁ : Type v} {L₂ : Type w} [CommRing R]
    [AddCommGroup L₁] [Module R L₁] [AddCommGroup L₂] [Module R L₂]
    (ℒ₁ : ZMod 2 → Submodule R L₁) (ℒ₂ : ZMod 2 → Submodule R L₂)
    [DirectSum.Decomposition ℒ₁] [DirectSum.Decomposition ℒ₂]
    [HomLieSuperalgebra R ℒ₁] [HomLieSuperalgebra R ℒ₂] extends L₁ →ₗ[R] L₂ where
  /-- The morphism preserves homogeneous components. -/
  map_mem_grading' : ∀ ⦃i : ZMod 2⦄ ⦃x : L₁⦄, x ∈ ℒ₁ i → toFun x ∈ ℒ₂ i
  /-- The morphism preserves the superbracket. -/
  map_bracket' : ∀ x y : L₁, toFun (bracket ℒ₁ x y) = bracket ℒ₂ (toFun x) (toFun y)
  /-- The morphism intertwines the twist endomorphisms. -/
  map_twist' : ∀ x : L₁, toFun (twist ℒ₁ x) = twist ℒ₂ (toFun x)

namespace Hom

variable {R : Type u} {L₁ : Type v} {L₂ : Type w} {L₃ : Type w₁} [CommRing R]
variable [AddCommGroup L₁] [Module R L₁] [AddCommGroup L₂] [Module R L₂]
variable [AddCommGroup L₃] [Module R L₃]
variable {ℒ₁ : ZMod 2 → Submodule R L₁} {ℒ₂ : ZMod 2 → Submodule R L₂}
  {ℒ₃ : ZMod 2 → Submodule R L₃}
variable [DirectSum.Decomposition ℒ₁] [DirectSum.Decomposition ℒ₂] [DirectSum.Decomposition ℒ₃]
variable [HomLieSuperalgebra R ℒ₁] [HomLieSuperalgebra R ℒ₂] [HomLieSuperalgebra R ℒ₃]

attribute [coe] Hom.toLinearMap

/-- Coercion from a Hom-Lie superalgebra morphism to its underlying `R`-linear map. -/
instance instCoeToLinearMap : CoeOut (Hom ℒ₁ ℒ₂) (L₁ →ₗ[R] L₂) := ⟨Hom.toLinearMap⟩

/-- `FunLike` instance on `HomLieSuperalgebra.Hom`. -/
instance instFunLike : FunLike (Hom ℒ₁ ℒ₂) L₁ L₂ where
  coe f := f.toFun
  coe_injective f g h := by
    cases f; cases g; congr; exact LinearMap.ext (congrFun h)

/-- `LinearMapClass` instance on `HomLieSuperalgebra.Hom`. -/
instance instLinearMapClass : LinearMapClass (Hom ℒ₁ ℒ₂) R L₁ L₂ where
  map_add f x y := f.toLinearMap.map_add x y
  map_smulₛₗ f r x := f.toLinearMap.map_smul r x

@[simp] theorem toFun_eq_coe (f : Hom ℒ₁ ℒ₂) : f.toFun = ⇑f := rfl

@[simp, norm_cast] theorem coe_toLinearMap (f : Hom ℒ₁ ℒ₂) : ⇑(f : L₁ →ₗ[R] L₂) = f := rfl

@[simp, grind =] theorem mk_apply (f : L₁ →ₗ[R] L₂) (hg hb ht) (x : L₁) :
    (⟨f, hg, hb, ht⟩ : Hom ℒ₁ ℒ₂) x = f x := rfl

@[simp] theorem toLinearMap_mk (f : L₁ →ₗ[R] L₂) (hg hb ht) :
    ((⟨f, hg, hb, ht⟩ : Hom ℒ₁ ℒ₂) : L₁ →ₗ[R] L₂) = f := rfl

/-- Two Hom-Lie superalgebra morphisms are equal if they agree pointwise. -/
@[ext] theorem ext {f g : Hom ℒ₁ ℒ₂} (h : ∀ x, f x = g x) : f = g := DFunLike.ext f g h

/-- The forgetful map `Hom.toLinearMap` is injective. -/
theorem toLinearMap_injective : Function.Injective (Hom.toLinearMap : Hom ℒ₁ ℒ₂ → L₁ →ₗ[R] L₂) :=
  fun _ _ h ↦ ext fun x ↦ LinearMap.congr_fun h x

/-- A Hom-Lie superalgebra morphism preserves homogeneous components `ℒ₁ i`. -/
theorem map_mem_grading (f : Hom ℒ₁ ℒ₂) {i : ZMod 2} {x : L₁} (hx : x ∈ ℒ₁ i) : f x ∈ ℒ₂ i :=
  f.map_mem_grading' hx

/-- A Hom-Lie superalgebra morphism preserves the superbracket. -/
@[simp, grind =]
theorem map_bracket (f : Hom ℒ₁ ℒ₂) (x y : L₁) :
    f (bracket ℒ₁ x y) = bracket ℒ₂ (f x) (f y) := f.map_bracket' x y

/-- A Hom-Lie superalgebra morphism intertwines the twist endomorphisms. -/
@[simp, grind =]
theorem map_twist (f : Hom ℒ₁ ℒ₂) (x : L₁) : f (twist ℒ₁ x) = twist ℒ₂ (f x) := f.map_twist' x

/-- A Hom-Lie superalgebra morphism commutes with homogeneous projections. -/
@[simp, grind =]
theorem map_proj (f : Hom ℒ₁ ℒ₂) (i : ZMod 2) (x : L₁) :
    proj ℒ₂ i (f x) = f (proj ℒ₁ i x) :=
  proj_even_linearMap ℒ₁ ℒ₂ (f := f.toLinearMap) (fun _ _ hx ↦ f.map_mem_grading hx) i x

/-- The underlying `R`-linear map of a Hom-Lie superalgebra morphism has even parity `0`. -/
theorem isHomogeneous (f : Hom ℒ₁ ℒ₂) :
    TauCeti.LinearMap.IsHomogeneous (f : L₁ →ₗ[R] L₂) ℒ₁ ℒ₂ 0 :=
  TauCeti.LinearMap.isHomogeneous_def.mpr fun _ _ hx ↦ by
    rw [add_zero]
    exact f.map_mem_grading hx

end Hom

section HomId
variable {R : Type u} {L₁ : Type v} [CommRing R] [AddCommGroup L₁] [Module R L₁]

/-- The identity morphism on a Hom-Lie superalgebra `(L₁, ℒ₁)`. -/
@[expose]
def Hom.id (ℒ₁ : ZMod 2 → Submodule R L₁) [DirectSum.Decomposition ℒ₁] [HomLieSuperalgebra R ℒ₁] :
    Hom ℒ₁ ℒ₁ where
  toLinearMap := LinearMap.id
  map_mem_grading' := fun _ _ hx ↦ hx
  map_bracket' := fun _ _ ↦ rfl
  map_twist' := fun _ ↦ rfl

end HomId

namespace Hom

variable {R : Type u} {L₁ : Type v} {L₂ : Type w} {L₃ : Type w₁} [CommRing R]
variable [AddCommGroup L₁] [Module R L₁] [AddCommGroup L₂] [Module R L₂]
variable [AddCommGroup L₃] [Module R L₃]
variable {ℒ₁ : ZMod 2 → Submodule R L₁} {ℒ₂ : ZMod 2 → Submodule R L₂}
  {ℒ₃ : ZMod 2 → Submodule R L₃}
variable [DirectSum.Decomposition ℒ₁] [DirectSum.Decomposition ℒ₂] [DirectSum.Decomposition ℒ₃]
variable [HomLieSuperalgebra R ℒ₁] [HomLieSuperalgebra R ℒ₂] [HomLieSuperalgebra R ℒ₃]

@[simp, grind =] theorem id_apply (x : L₁) : Hom.id ℒ₁ x = x := rfl

@[simp, grind =] theorem toLinearMap_id : (Hom.id ℒ₁ : L₁ →ₗ[R] L₁) = LinearMap.id := rfl

/-- The zero morphism between Hom-Lie superalgebras. -/
instance instZero : Zero (Hom ℒ₁ ℒ₂) :=
  ⟨{ toLinearMap := 0
     map_mem_grading' := fun _ _ _ ↦ zero_mem _
     map_bracket' := fun _ _ ↦ by simp
     map_twist' := fun _ ↦ by simp }⟩

@[simp, grind =] theorem zero_apply (x : L₁) : (0 : Hom ℒ₁ ℒ₂) x = 0 := rfl

/-- `Hom ℒ₁ ℒ₂` is inhabited by the zero morphism. -/
instance instInhabited : Inhabited (Hom ℒ₁ ℒ₂) := ⟨0⟩

/-- Composition of Hom-Lie superalgebra morphisms. -/
@[expose]
def comp (f : Hom ℒ₂ ℒ₃) (g : Hom ℒ₁ ℒ₂) : Hom ℒ₁ ℒ₃ where
  toLinearMap := f.toLinearMap.comp g.toLinearMap
  map_mem_grading' := fun _ _ hx ↦ f.map_mem_grading (g.map_mem_grading hx)
  map_bracket' := fun x y ↦ by simp
  map_twist' := fun x ↦ by simp

@[simp, grind =] theorem comp_apply (f : Hom ℒ₂ ℒ₃) (g : Hom ℒ₁ ℒ₂) (x : L₁) :
    (f.comp g) x = f (g x) := rfl

@[simp, grind =] theorem toLinearMap_comp (f : Hom ℒ₂ ℒ₃) (g : Hom ℒ₁ ℒ₂) :
    ((f.comp g : Hom ℒ₁ ℒ₃) : L₁ →ₗ[R] L₃) = (f : L₂ →ₗ[R] L₃).comp (g : L₁ →ₗ[R] L₂) := rfl

@[simp, grind =] theorem comp_id (f : Hom ℒ₁ ℒ₂) : f.comp (Hom.id ℒ₁) = f := rfl

@[simp, grind =] theorem id_comp (f : Hom ℒ₁ ℒ₂) : (Hom.id ℒ₂).comp f = f := rfl

/-- Composition of Hom-Lie superalgebra morphisms is associative. -/
theorem comp_assoc {L₄ : Type*} [AddCommGroup L₄] [Module R L₄] {ℒ₄ : ZMod 2 → Submodule R L₄}
    [DirectSum.Decomposition ℒ₄] [HomLieSuperalgebra R ℒ₄]
    (f : Hom ℒ₃ ℒ₄) (g : Hom ℒ₂ ℒ₃) (h : Hom ℒ₁ ℒ₂) :
    (f.comp g).comp h = f.comp (g.comp h) := rfl

end Hom

/-- An isomorphism (equivalence) of Hom-Lie superalgebras over `R`: an even `R`-linear
equivalence preserving both the superbracket and the twist endomorphism. -/
structure Equiv {R : Type u} {L₁ : Type v} {L₂ : Type w} [CommRing R]
    [AddCommGroup L₁] [Module R L₁] [AddCommGroup L₂] [Module R L₂]
    (ℒ₁ : ZMod 2 → Submodule R L₁) (ℒ₂ : ZMod 2 → Submodule R L₂)
    [DirectSum.Decomposition ℒ₁] [DirectSum.Decomposition ℒ₂]
    [HomLieSuperalgebra R ℒ₁] [HomLieSuperalgebra R ℒ₂] extends L₁ ≃ₗ[R] L₂ where
  /-- The equivalence preserves homogeneous components. -/
  map_mem_grading' : ∀ ⦃i : ZMod 2⦄ ⦃x : L₁⦄, x ∈ ℒ₁ i → toFun x ∈ ℒ₂ i
  /-- The equivalence preserves the superbracket. -/
  map_bracket' : ∀ x y : L₁, toFun (bracket ℒ₁ x y) = bracket ℒ₂ (toFun x) (toFun y)
  /-- The equivalence intertwines the twist endomorphisms. -/
  map_twist' : ∀ x : L₁, toFun (twist ℒ₁ x) = twist ℒ₂ (toFun x)

namespace Equiv

variable {R : Type u} {L₁ : Type v} {L₂ : Type w} {L₃ : Type w₁} [CommRing R]
variable [AddCommGroup L₁] [Module R L₁] [AddCommGroup L₂] [Module R L₂]
variable [AddCommGroup L₃] [Module R L₃]
variable {ℒ₁ : ZMod 2 → Submodule R L₁} {ℒ₂ : ZMod 2 → Submodule R L₂}
  {ℒ₃ : ZMod 2 → Submodule R L₃}
variable [DirectSum.Decomposition ℒ₁] [DirectSum.Decomposition ℒ₂] [DirectSum.Decomposition ℒ₃]
variable [HomLieSuperalgebra R ℒ₁] [HomLieSuperalgebra R ℒ₂] [HomLieSuperalgebra R ℒ₃]

attribute [coe] Equiv.toLinearEquiv

/-- Coercion from a Hom-Lie superalgebra equivalence to its underlying `R`-linear equivalence. -/
instance instCoeToLinearEquiv : CoeOut (Equiv ℒ₁ ℒ₂) (L₁ ≃ₗ[R] L₂) := ⟨Equiv.toLinearEquiv⟩

/-- `EquivLike` instance on `HomLieSuperalgebra.Equiv`. -/
instance instEquivLike : EquivLike (Equiv ℒ₁ ℒ₂) L₁ L₂ where
  coe e := e.toFun
  inv e := e.invFun
  left_inv e := e.left_inv
  right_inv e := e.right_inv
  coe_injective' e₁ e₂ h₁ _ := by
    cases e₁; cases e₂; congr; exact LinearEquiv.ext (congrFun h₁)

/-- `LinearEquivClass` instance on `HomLieSuperalgebra.Equiv`. -/
instance instLinearEquivClass : LinearEquivClass (Equiv ℒ₁ ℒ₂) R L₁ L₂ where
  map_add e x y := e.toLinearEquiv.map_add x y
  map_smulₛₗ e r x := e.toLinearEquiv.map_smul r x

@[simp] theorem toFun_eq_coe (e : Equiv ℒ₁ ℒ₂) : e.toFun = ⇑e := rfl

@[simp, norm_cast] theorem coe_toLinearEquiv (e : Equiv ℒ₁ ℒ₂) :
    ⇑(e : L₁ ≃ₗ[R] L₂) = e := rfl

@[simp, grind =] theorem mk_apply (e : L₁ ≃ₗ[R] L₂) (hg hb ht) (x : L₁) :
    (⟨e, hg, hb, ht⟩ : Equiv ℒ₁ ℒ₂) x = e x := rfl

@[simp] theorem toLinearEquiv_mk (e : L₁ ≃ₗ[R] L₂) (hg hb ht) :
    ((⟨e, hg, hb, ht⟩ : Equiv ℒ₁ ℒ₂) : L₁ ≃ₗ[R] L₂) = e := rfl

/-- Two Hom-Lie superalgebra equivalences are equal if they agree pointwise. -/
@[ext] theorem ext {e₁ e₂ : Equiv ℒ₁ ℒ₂} (h : ∀ x, e₁ x = e₂ x) : e₁ = e₂ :=
  DFunLike.ext e₁ e₂ h

/-- A Hom-Lie superalgebra equivalence preserves homogeneous components `ℒ₁ i`. -/
theorem map_mem_grading (e : Equiv ℒ₁ ℒ₂) {i : ZMod 2} {x : L₁} (hx : x ∈ ℒ₁ i) : e x ∈ ℒ₂ i :=
  e.map_mem_grading' hx

/-- A Hom-Lie superalgebra equivalence preserves the superbracket. -/
@[simp, grind =]
theorem map_bracket (e : Equiv ℒ₁ ℒ₂) (x y : L₁) :
    e (bracket ℒ₁ x y) = bracket ℒ₂ (e x) (e y) := e.map_bracket' x y

/-- A Hom-Lie superalgebra equivalence intertwines the twist endomorphisms. -/
@[simp, grind =]
theorem map_twist (e : Equiv ℒ₁ ℒ₂) (x : L₁) : e (twist ℒ₁ x) = twist ℒ₂ (e x) := e.map_twist' x

/-- Reinterpret a Hom-Lie superalgebra equivalence as a morphism `Hom ℒ₁ ℒ₂`. -/
@[expose]
def toHom (e : Equiv ℒ₁ ℒ₂) : Hom ℒ₁ ℒ₂ where
  toLinearMap := e.toLinearEquiv.toLinearMap
  map_mem_grading' := e.map_mem_grading'
  map_bracket' := e.map_bracket'
  map_twist' := e.map_twist'

@[simp, grind =] theorem toHom_apply (e : Equiv ℒ₁ ℒ₂) (x : L₁) : e.toHom x = e x := rfl

@[simp, grind =] theorem toLinearMap_toHom (e : Equiv ℒ₁ ℒ₂) :
    (e.toHom : L₁ →ₗ[R] L₂) = (e : L₁ ≃ₗ[R] L₂).toLinearMap := rfl

/-- A Hom-Lie superalgebra equivalence commutes with homogeneous projections. -/
@[simp, grind =]
theorem map_proj (e : Equiv ℒ₁ ℒ₂) (i : ZMod 2) (x : L₁) :
    proj ℒ₂ i (e x) = e (proj ℒ₁ i x) := e.toHom.map_proj i x

end Equiv

section EquivRefl
variable {R : Type u} {L₁ : Type v} [CommRing R] [AddCommGroup L₁] [Module R L₁]

/-- The identity equivalence on a Hom-Lie superalgebra `(L₁, ℒ₁)`. -/
@[expose]
def Equiv.refl (ℒ₁ : ZMod 2 → Submodule R L₁) [DirectSum.Decomposition ℒ₁]
    [HomLieSuperalgebra R ℒ₁] : Equiv ℒ₁ ℒ₁ where
  toLinearEquiv := LinearEquiv.refl R L₁
  map_mem_grading' := fun _ _ hx ↦ hx
  map_bracket' := fun _ _ ↦ rfl
  map_twist' := fun _ ↦ rfl

end EquivRefl

namespace Equiv

variable {R : Type u} {L₁ : Type v} {L₂ : Type w} {L₃ : Type w₁} [CommRing R]
variable [AddCommGroup L₁] [Module R L₁] [AddCommGroup L₂] [Module R L₂]
variable [AddCommGroup L₃] [Module R L₃]
variable {ℒ₁ : ZMod 2 → Submodule R L₁} {ℒ₂ : ZMod 2 → Submodule R L₂}
  {ℒ₃ : ZMod 2 → Submodule R L₃}
variable [DirectSum.Decomposition ℒ₁] [DirectSum.Decomposition ℒ₂] [DirectSum.Decomposition ℒ₃]
variable [HomLieSuperalgebra R ℒ₁] [HomLieSuperalgebra R ℒ₂] [HomLieSuperalgebra R ℒ₃]

@[simp, grind =] theorem refl_apply (x : L₁) : Equiv.refl ℒ₁ x = x := rfl

@[simp, grind =] theorem toHom_refl : (Equiv.refl ℒ₁).toHom = Hom.id ℒ₁ := rfl

@[simp, grind =] theorem toLinearEquiv_refl :
    (Equiv.refl ℒ₁ : L₁ ≃ₗ[R] L₁) = LinearEquiv.refl R L₁ := rfl

/-- `Equiv ℒ₁ ℒ₁` is inhabited by `Equiv.refl ℒ₁`. -/
instance instInhabited : Inhabited (Equiv ℒ₁ ℒ₁) := ⟨Equiv.refl ℒ₁⟩

/-- Inverse of a Hom-Lie superalgebra equivalence. -/
@[expose, symm]
def symm (e : Equiv ℒ₁ ℒ₂) : Equiv ℒ₂ ℒ₁ where
  toLinearEquiv := e.toLinearEquiv.symm
  map_mem_grading' := fun {i y} hy ↦ by
    have hproj : proj ℒ₂ i (e (e.toLinearEquiv.symm y)) = e (proj ℒ₁ i (e.toLinearEquiv.symm y)) :=
      e.map_proj i (e.toLinearEquiv.symm y)
    have happ : e (e.toLinearEquiv.symm y) = y := e.toLinearEquiv.apply_symm_apply y
    rw [happ, proj_of_mem_same ℒ₂ hy] at hproj
    have heq : e.toLinearEquiv.symm y = proj ℒ₁ i (e.toLinearEquiv.symm y) :=
      e.toLinearEquiv.injective (happ.trans hproj)
    change e.toLinearEquiv.symm y ∈ ℒ₁ i
    rw [heq]
    exact proj_mem ℒ₁ i (e.toLinearEquiv.symm y)
  map_bracket' := fun x y ↦ e.toLinearEquiv.injective <| by
    have hx : e (e.toLinearEquiv.symm x) = x := e.toLinearEquiv.apply_symm_apply x
    have hy : e (e.toLinearEquiv.symm y) = y := e.toLinearEquiv.apply_symm_apply y
    have hxy : e (e.toLinearEquiv.symm (bracket ℒ₂ x y)) = bracket ℒ₂ x y :=
      e.toLinearEquiv.apply_symm_apply (bracket ℒ₂ x y)
    change e (e.toLinearEquiv.symm (bracket ℒ₂ x y)) =
      e (bracket ℒ₁ (e.toLinearEquiv.symm x) (e.toLinearEquiv.symm y))
    rw [hxy, e.map_bracket, hx, hy]
  map_twist' := fun x ↦ e.toLinearEquiv.injective <| by
    have hx : e (e.toLinearEquiv.symm x) = x := e.toLinearEquiv.apply_symm_apply x
    have htx : e (e.toLinearEquiv.symm (twist ℒ₂ x)) = twist ℒ₂ x :=
      e.toLinearEquiv.apply_symm_apply (twist ℒ₂ x)
    change e (e.toLinearEquiv.symm (twist ℒ₂ x)) = e (twist ℒ₁ (e.toLinearEquiv.symm x))
    rw [htx, e.map_twist, hx]

@[simp, grind =] theorem symm_apply_apply (e : Equiv ℒ₁ ℒ₂) (x : L₁) : e.symm (e x) = x :=
  e.toLinearEquiv.symm_apply_apply x

@[simp, grind =] theorem apply_symm_apply (e : Equiv ℒ₁ ℒ₂) (x : L₂) : e (e.symm x) = x :=
  e.toLinearEquiv.apply_symm_apply x

@[simp, grind =] theorem toLinearEquiv_symm (e : Equiv ℒ₁ ℒ₂) :
    (e.symm : L₂ ≃ₗ[R] L₁) = (e : L₁ ≃ₗ[R] L₂).symm := rfl

@[simp, grind =] theorem symm_symm (e : Equiv ℒ₁ ℒ₂) : e.symm.symm = e := rfl

@[simp, grind =] theorem symm_refl : (Equiv.refl ℒ₁).symm = Equiv.refl ℒ₁ := rfl

/-- Membership in `ℒ₂ i` is preserved and reflected by a Hom-Lie superalgebra equivalence. -/
theorem map_mem_grading_iff (e : Equiv ℒ₁ ℒ₂) {i : ZMod 2} {x : L₁} : e x ∈ ℒ₂ i ↔ x ∈ ℒ₁ i :=
  ⟨fun hx ↦ by simpa only [e.symm_apply_apply] using e.symm.map_mem_grading hx,
   e.map_mem_grading⟩

/-- Composition of Hom-Lie superalgebra equivalences. -/
@[expose, trans]
def trans (e₁ : Equiv ℒ₁ ℒ₂) (e₂ : Equiv ℒ₂ ℒ₃) : Equiv ℒ₁ ℒ₃ where
  toLinearEquiv := e₁.toLinearEquiv.trans e₂.toLinearEquiv
  map_mem_grading' := fun _ _ hx ↦ e₂.map_mem_grading (e₁.map_mem_grading hx)
  map_bracket' := fun _ _ ↦ by simp
  map_twist' := fun _ ↦ by simp

@[simp, grind =] theorem trans_apply (e₁ : Equiv ℒ₁ ℒ₂) (e₂ : Equiv ℒ₂ ℒ₃) (x : L₁) :
    (e₁.trans e₂) x = e₂ (e₁ x) := rfl

@[simp, grind =] theorem toHom_trans (e₁ : Equiv ℒ₁ ℒ₂) (e₂ : Equiv ℒ₂ ℒ₃) :
    (e₁.trans e₂).toHom = e₂.toHom.comp e₁.toHom := rfl

@[simp, grind =] theorem toLinearEquiv_trans (e₁ : Equiv ℒ₁ ℒ₂) (e₂ : Equiv ℒ₂ ℒ₃) :
    ((e₁.trans e₂ : Equiv ℒ₁ ℒ₃) : L₁ ≃ₗ[R] L₃) = (e₁ : L₁ ≃ₗ[R] L₂).trans (e₂ : L₂ ≃ₗ[R] L₃) :=
  rfl

@[simp, grind =] theorem refl_trans (e : Equiv ℒ₁ ℒ₂) : (Equiv.refl ℒ₁).trans e = e := rfl

@[simp, grind =] theorem trans_refl (e : Equiv ℒ₁ ℒ₂) : e.trans (Equiv.refl ℒ₂) = e := rfl

@[simp, grind =] theorem symm_trans_self (e : Equiv ℒ₁ ℒ₂) : e.symm.trans e = Equiv.refl ℒ₂ :=
  ext fun x ↦ e.apply_symm_apply x

@[simp, grind =] theorem self_trans_symm (e : Equiv ℒ₁ ℒ₂) : e.trans e.symm = Equiv.refl ℒ₁ :=
  ext fun x ↦ e.symm_apply_apply x

@[simp, grind =] theorem symm_trans (e₁ : Equiv ℒ₁ ℒ₂) (e₂ : Equiv ℒ₂ ℒ₃) :
    (e₁.trans e₂).symm = e₂.symm.trans e₁.symm := rfl

/-- Promote a bijective Hom-Lie superalgebra morphism `f : Hom ℒ₁ ℒ₂` to an equivalence
`Equiv ℒ₁ ℒ₂`. -/
@[expose]
noncomputable def ofBijective (f : Hom ℒ₁ ℒ₂) (hf : Function.Bijective f) : Equiv ℒ₁ ℒ₂ where
  toLinearEquiv := LinearEquiv.ofBijective f.toLinearMap hf
  map_mem_grading' := f.map_mem_grading'
  map_bracket' := f.map_bracket'
  map_twist' := f.map_twist'

/-- Definitional unfolding of `Equiv.ofBijective f hf`. -/
theorem ofBijective_def (f : Hom ℒ₁ ℒ₂) (hf : Function.Bijective f) :
    ofBijective f hf =
      ⟨LinearEquiv.ofBijective f.toLinearMap hf,
        f.map_mem_grading', f.map_bracket', f.map_twist'⟩ := rfl

@[simp, grind =] theorem ofBijective_apply (f : Hom ℒ₁ ℒ₂) (hf : Function.Bijective f) (x : L₁) :
    ofBijective f hf x = f x := rfl

@[simp, grind =] theorem toHom_ofBijective (f : Hom ℒ₁ ℒ₂) (hf : Function.Bijective f) :
    (ofBijective f hf).toHom = f := rfl

end Equiv

/-! ### Equivalence transfer of structural properties -/

section EquivTransfer
variable {R : Type u} {L₁ : Type v} {L₂ : Type w} [CommRing R]
variable [AddCommGroup L₁] [Module R L₁] [AddCommGroup L₂] [Module R L₂]
variable {ℒ₁ : ZMod 2 → Submodule R L₁} {ℒ₂ : ZMod 2 → Submodule R L₂}
variable [DirectSum.Decomposition ℒ₁] [DirectSum.Decomposition ℒ₂]
variable [HomLieSuperalgebra R ℒ₁] [HomLieSuperalgebra R ℒ₂]

/-- Multiplicativity transfers along a Hom-Lie superalgebra equivalence. -/
theorem isMultiplicative_of_equiv (e : Equiv ℒ₁ ℒ₂) [IsMultiplicative R ℒ₁] :
    IsMultiplicative R ℒ₂ where
  map_bracket x y := by
    rw [← e.apply_symm_apply x, ← e.apply_symm_apply y, ← e.map_bracket, ← e.map_twist,
      IsMultiplicative.map_bracket, e.map_bracket, e.map_twist, e.map_twist]

/-- Regularity transfers along a Hom-Lie superalgebra equivalence. -/
theorem isRegular_of_equiv (e : Equiv ℒ₁ ℒ₂) [IsRegular R ℒ₁] : IsRegular R ℒ₂ where
  toIsMultiplicative := isMultiplicative_of_equiv e
  bijective_twist := by
    have hcomp : (twist ℒ₂ : L₂ → L₂) = (e : L₁ → L₂) ∘ (twist ℒ₁) ∘ (e.symm : L₂ → L₁) := by
      funext y
      simp only [Function.comp_apply, e.map_twist, e.apply_symm_apply]
    rw [hcomp]
    exact e.bijective.comp
      ((IsRegular.bijective_twist (R := R) (ℒ := ℒ₁)).comp e.symm.bijective)

/-- Abelianness transfers along a Hom-Lie superalgebra equivalence. -/
theorem isAbelian_of_equiv (e : Equiv ℒ₁ ℒ₂) [IsAbelian R ℒ₁] : IsAbelian R ℒ₂ where
  bracket_eq_zero x y := by
    rw [← e.apply_symm_apply x, ← e.apply_symm_apply y, ← e.map_bracket,
      IsAbelian.bracket_eq_zero, map_zero]

/-- Multiplicativity is invariant under Hom-Lie superalgebra equivalence. -/
theorem isMultiplicative_iff_of_equiv (e : Equiv ℒ₁ ℒ₂) :
    IsMultiplicative R ℒ₁ ↔ IsMultiplicative R ℒ₂ :=
  ⟨fun _ ↦ isMultiplicative_of_equiv e, fun _ ↦ isMultiplicative_of_equiv e.symm⟩

/-- Regularity is invariant under Hom-Lie superalgebra equivalence. -/
theorem isRegular_iff_of_equiv (e : Equiv ℒ₁ ℒ₂) : IsRegular R ℒ₁ ↔ IsRegular R ℒ₂ :=
  ⟨fun _ ↦ isRegular_of_equiv e, fun _ ↦ isRegular_of_equiv e.symm⟩

/-- Abelianness is invariant under Hom-Lie superalgebra equivalence. -/
theorem isAbelian_iff_of_equiv (e : Equiv ℒ₁ ℒ₂) :
    IsAbelian R ℒ₁ ↔ IsAbelian R ℒ₂ :=
  ⟨fun _ ↦ isAbelian_of_equiv e, fun _ ↦ isAbelian_of_equiv e.symm⟩

end EquivTransfer

end Morphisms

/-! ### Non-vacuity witness: the twisted affine Hom-Lie superalgebra on `R × R` -/

section Witness

/-- The `2`-dimensional twisted affine Hom-Lie superalgebra on `(R × R, prodGrading R R R)`
parametrized by a unit `u : Rˣ`, with superbracket `[(a, b), (c, d)] = (0, a * d - c * b)` and
twist `α (a, b) = (a, u * b)`. -/
@[expose, instance_reducible]
def affineSuperHomLie (R : Type*) [CommRing R] (u : Rˣ) :
    HomLieSuperalgebra R (prodGrading R R R) where
  bracket := LinearMap.mk₂ R (fun x y ↦ ((0 : R), x.1 * y.2 - y.1 * x.2))
    (fun _ _ _ ↦ Prod.ext (by simp) (by simp only [Prod.fst_add, Prod.snd_add]; ring))
    (fun _ _ _ ↦ Prod.ext (by simp)
      (by simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring))
    (fun _ _ _ ↦ Prod.ext (by simp) (by simp only [Prod.fst_add, Prod.snd_add]; ring))
    (fun _ _ _ ↦ Prod.ext (by simp)
      (by simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring))
  twist :=
    { toFun := fun x ↦ (x.1, (u : R) * x.2)
      map_add' := fun _ _ ↦ Prod.ext rfl (mul_add _ _ _)
      map_smul' := fun r x ↦ Prod.ext rfl (by
        simp only [Prod.smul_snd, smul_eq_mul, RingHom.id_apply]; ring) }
  bracket_mem_grading := fun {i j x y} hx hy ↦ by
    rcases eq_zero_or_eq_one i with rfl | rfl <;> rcases eq_zero_or_eq_one j with rfl | rfl
    · rw [zero_add, mem_prodGrading_zero_iff]
      rw [mem_prodGrading_zero_iff] at hx hy
      simp only [LinearMap.mk₂_apply, hx, hy, mul_zero, sub_self]
    · rw [zero_add, mem_prodGrading_one_iff]; rfl
    · rw [add_zero, mem_prodGrading_one_iff]; rfl
    · rw [show (1 : ZMod 2) + 1 = 0 by decide, mem_prodGrading_zero_iff]
      rw [mem_prodGrading_one_iff] at hx hy
      simp only [LinearMap.mk₂_apply, hx, hy, zero_mul, sub_self]
  twist_mem_grading := fun {i x} hx ↦ by
    rcases eq_zero_or_eq_one i with rfl | rfl
    · rw [mem_prodGrading_zero_iff] at hx ⊢
      simp only [LinearMap.coe_mk, AddHom.coe_mk, hx, mul_zero]
    · rw [mem_prodGrading_one_iff] at hx ⊢
      exact hx
  bracket_skew := fun {i j x y} hx hy ↦ by
    rcases eq_zero_or_eq_one i with rfl | rfl <;> rcases eq_zero_or_eq_one j with rfl | rfl
    · rw [koszulSign_zero_left, one_smul]
      exact Prod.ext (by simp) (by simp only [LinearMap.mk₂_apply, Prod.snd_neg]; ring)
    · rw [koszulSign_zero_left, one_smul]
      exact Prod.ext (by simp) (by simp only [LinearMap.mk₂_apply, Prod.snd_neg]; ring)
    · rw [koszulSign_zero_right, one_smul]
      exact Prod.ext (by simp) (by simp only [LinearMap.mk₂_apply, Prod.snd_neg]; ring)
    · rw [mem_prodGrading_one_iff] at hx hy
      rw [koszulSign_one_one, Units.neg_smul, one_smul, neg_neg]
      exact Prod.ext rfl (by simp only [LinearMap.mk₂_apply, hx, hy, zero_mul, sub_self])
  bracket_homJacobi := fun {i j k x y z} hx hy hz ↦ by
    rcases eq_zero_or_eq_one i with rfl | rfl <;>
      rcases eq_zero_or_eq_one j with rfl | rfl <;>
      rcases eq_zero_or_eq_one k with rfl | rfl <;>
      simp only [mem_prodGrading_zero_iff, mem_prodGrading_one_iff] at hx hy hz <;>
      simp only [koszulSign_zero_left, koszulSign_zero_right, koszulSign_one_one,
        Units.neg_smul, one_smul, LinearMap.mk₂_apply, LinearMap.coe_mk, AddHom.coe_mk] <;>
      exact Prod.ext (by simp)
        (by simp only [Prod.snd_add, Prod.snd_neg, Prod.snd_zero, hx, hy, hz]; ring)

@[simp]
theorem affineSuperHomLie_bracket_apply (R : Type*) [CommRing R] (u : Rˣ) (x y : R × R) :
    (affineSuperHomLie R u).bracket x y = (0, x.1 * y.2 - y.1 * x.2) := rfl

@[simp]
theorem affineSuperHomLie_twist_apply (R : Type*) [CommRing R] (u : Rˣ) (x : R × R) :
    (affineSuperHomLie R u).twist x = (x.1, (u : R) * x.2) := rfl

/-- For every commutative ring `R` and unit `u : Rˣ`, `affineSuperHomLie R u` is a regular
Hom-Lie superalgebra. -/
theorem isRegular_affineSuperHomLie (R : Type*) [CommRing R] (u : Rˣ) :
    let _ := affineSuperHomLie R u
    IsRegular R (prodGrading R R R) := by
  let _ := affineSuperHomLie R u
  refine { map_bracket := fun x y ↦ Prod.ext rfl ?_, bijective_twist := ⟨?_, ?_⟩ }
  · change (u : R) * (x.1 * y.2 - y.1 * x.2) = x.1 * ((u : R) * y.2) - y.1 * ((u : R) * x.2)
    ring
  · intro x y hxy
    change (x.1, (u : R) * x.2) = (y.1, (u : R) * y.2) at hxy
    rcases Prod.mk.inj hxy with ⟨h1, h2⟩
    refine Prod.ext h1 ?_
    have hmul := congrArg (fun t ↦ (↑u⁻¹ : R) * t) h2
    simpa only [← mul_assoc, Units.inv_mul, one_mul] using hmul
  · intro y
    refine ⟨(y.1, (↑u⁻¹ : R) * y.2), Prod.ext rfl ?_⟩
    change (u : R) * ((↑u⁻¹ : R) * y.2) = y.2
    rw [← mul_assoc, Units.mul_inv, one_mul]

/-- Over `ℤ` with `u = -1`, `affineSuperHomLie ℤ (-1)` is a regular Hom-Lie superalgebra whose
superbracket is nonzero, whose twist is not the identity, and whose even and odd components are
both nontrivial. -/
theorem affineSuperHomLie_int_neg_one_nontrivial :
    let _ := affineSuperHomLie ℤ (-1 : ℤˣ)
    IsRegular ℤ (prodGrading ℤ ℤ ℤ) ∧
      bracket (prodGrading ℤ ℤ ℤ) ≠ 0 ∧
      twist (prodGrading ℤ ℤ ℤ) ≠ LinearMap.id ∧
      Nontrivial ↥(prodGrading ℤ ℤ ℤ 0) ∧
      Nontrivial ↥(prodGrading ℤ ℤ ℤ 1) := by
  let _ := affineSuperHomLie ℤ (-1 : ℤˣ)
  refine ⟨isRegular_affineSuperHomLie ℤ (-1 : ℤˣ), ?_, ?_, ?_, ?_⟩
  · intro h
    have hval := congrArg Prod.snd
      (LinearMap.congr_fun (LinearMap.congr_fun h ((1 : ℤ), (0 : ℤ))) ((0 : ℤ), (1 : ℤ)))
    simp at hval
  · intro h
    have hval := congrArg Prod.snd (LinearMap.congr_fun h ((0 : ℤ), (1 : ℤ)))
    change ((-1 : ℤˣ) : ℤ) * (1 : ℤ) = (1 : ℤ) at hval
    norm_num at hval
  · exact ⟨⟨⟨(1, 0), by simp⟩, 0, by intro h; exact one_ne_zero (congrArg (fun t ↦ t.1.1) h)⟩⟩
  · exact ⟨⟨⟨(0, 1), by simp⟩, 0, by intro h; exact one_ne_zero (congrArg (fun t ↦ t.1.2) h)⟩⟩

end Witness

end HomLieSuperalgebra

end PaperLib.Superalgebra
