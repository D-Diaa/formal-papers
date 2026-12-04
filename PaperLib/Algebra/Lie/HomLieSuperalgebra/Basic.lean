module

public import PaperLib.Algebra.Lie.HomLieSuperalgebra.Defs

/-!
# Hom-Lie Superalgebras: Equivalent Jacobi Forms, Yau Twisting, Untwisting, and Surjective Transfer

This module develops core structural constructions and morphism properties for Hom-Lie
superalgebras over a commutative ring `R`, extending `PaperLib.Algebra.Lie.HomLieSuperalgebra.Defs`.

## Main definitions

- `PaperLib.Superalgebra.HomLieSuperalgebra.ofLeibniz`: constructs a `HomLieSuperalgebra` from
  the graded Leibniz form of the Hom-Jacobi identity.
- `PaperLib.Superalgebra.HomLieSuperalgebra.yauTwist`: Yau twisting of a Lie superalgebra
  `(L, ℒ, [·, ·]₀)` by a bracket-preserving even endomorphism `α`.
- `PaperLib.Superalgebra.HomLieSuperalgebra.untwistLieSuperalgebra`: untwisting of a regular
  Hom-Lie superalgebra `(L, ℒ, [·, ·], θ)` to an ordinary Lie superalgebra with bracket
  `θ⁻¹ [·, ·]`.
- `PaperLib.Superalgebra.HomLieSuperalgebra.Equiv.twist`: for a regular Hom-Lie superalgebra, the
  twisting map `twist ℒ` is itself an automorphism in `Equiv ℒ ℒ`.

## Main results

- `PaperLib.Superalgebra.HomLieSuperalgebra.bracket_homJacobi_right`: right-bracketed cyclic form
  of the graded Hom-Jacobi identity.
- `PaperLib.Superalgebra.HomLieSuperalgebra.yauTwist_bracket_apply`,
  `PaperLib.Superalgebra.HomLieSuperalgebra.yauTwist_twist`,
  `PaperLib.Superalgebra.HomLieSuperalgebra.isMultiplicative_yauTwist`,
  `PaperLib.Superalgebra.HomLieSuperalgebra.isRegular_yauTwist`: properties of Yau twisting.
- `PaperLib.Superalgebra.HomLieSuperalgebra.untwistLieSuperalgebra_bracket_apply`,
  `PaperLib.Superalgebra.HomLieSuperalgebra.twist_untwistLieSuperalgebra_bracket`,
  `PaperLib.Superalgebra.HomLieSuperalgebra.untwistLieSuperalgebra_twist_preserves`: untwisting
  identities.
- `PaperLib.Superalgebra.HomLieSuperalgebra.isMultiplicative_of_surjective`: multiplicativity
  transfers forward along any surjective Hom-Lie superalgebra homomorphism.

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

open _root_.Superalgebra

namespace PaperLib.Superalgebra.HomLieSuperalgebra

private lemma map_units_smul {R M N : Type*} [Semiring R] [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] (f : M →ₗ[R] N) (u : ℤˣ) (x : M) : f (u • x) = u • f x := by
  rcases Int.units_eq_one_or u with rfl | rfl <;> simp

private lemma equiv_map_units_smul {R M N : Type*} [Semiring R] [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] (e : M ≃ₗ[R] N) (u : ℤˣ) (x : M) : e (u • x) = u • e x := by
  rcases Int.units_eq_one_or u with rfl | rfl <;> simp

section JacobiVariants

variable {R L : Type*} [CommRing R] [AddCommGroup L] [Module R L]
variable (ℒ : ZMod 2 → Submodule R L) [DirectSum.Decomposition ℒ]

/-- Right-bracketed cyclic form of the graded Hom-Jacobi identity on homogeneous triples
`x ∈ ℒ i`, `y ∈ ℒ j`, `z ∈ ℒ k`:
`(-1)^(ik) [[x, y], θ z] + (-1)^(ji) [[y, z], θ x] + (-1)^(kj) [[z, x], θ y] = 0`. -/
theorem bracket_homJacobi_right [HomLieSuperalgebra R ℒ] {i j k : ZMod 2} {x y z : L}
    (hx : x ∈ ℒ i) (hy : y ∈ ℒ j) (hz : z ∈ ℒ k) :
    koszulSign i k • bracket ℒ (bracket ℒ x y) (twist ℒ z) +
      koszulSign j i • bracket ℒ (bracket ℒ y z) (twist ℒ x) +
      koszulSign k j • bracket ℒ (bracket ℒ z x) (twist ℒ y) = 0 := by
  have step : ∀ ⦃a b c : ZMod 2⦄ ⦃u v w : L⦄, u ∈ ℒ a → v ∈ ℒ b → w ∈ ℒ c →
      koszulSign a c • bracket ℒ (twist ℒ u) (bracket ℒ v w) =
        -(koszulSign b a • bracket ℒ (bracket ℒ v w) (twist ℒ u)) := by
    intro a b c u v w hu hv hw
    rw [bracket_skew (twist_mem_grading hu) (bracket_mem_grading hv hw), smul_neg, smul_smul,
      koszulSign_add_right, koszulSign_comm a c, mul_left_comm, koszulSign_mul_self, mul_one,
      koszulSign_comm a b]
  have hcyc := bracket_homJacobi hx hy hz
  rw [step hx hy hz, step hy hz hx, step hz hx hy] at hcyc
  have hneg := congrArg Neg.neg hcyc
  simpa only [neg_add, neg_neg, neg_zero, add_assoc, add_comm, add_left_comm] using hneg

/-- Constructs a `HomLieSuperalgebra R ℒ` from a parity-preserving, graded skew-symmetric
`R`-bilinear bracket and an even `R`-linear twist endomorphism satisfying the Leibniz form of the
graded Hom-Jacobi identity on homogeneous triples. -/
@[expose, instance_reducible]
def ofLeibniz (br : L →ₗ[R] L →ₗ[R] L) (θ : L →ₗ[R] L)
    (hbr_mem : ∀ ⦃i j : ZMod 2⦄ ⦃x y : L⦄, x ∈ ℒ i → y ∈ ℒ j → br x y ∈ ℒ (i + j))
    (hθ_mem : ∀ ⦃i : ZMod 2⦄ ⦃x : L⦄, x ∈ ℒ i → θ x ∈ ℒ i)
    (hskew : ∀ ⦃i j : ZMod 2⦄ ⦃x y : L⦄, x ∈ ℒ i → y ∈ ℒ j →
      br x y = -(koszulSign i j • br y x))
    (hleibniz : ∀ ⦃i j k : ZMod 2⦄ ⦃x y z : L⦄, x ∈ ℒ i → y ∈ ℒ j → z ∈ ℒ k →
      br (θ x) (br y z) = br (br x y) (θ z) + koszulSign i j • br (θ y) (br x z)) :
    HomLieSuperalgebra R ℒ where
  bracket := br
  twist := θ
  bracket_mem_grading := hbr_mem
  twist_mem_grading := hθ_mem
  bracket_skew := hskew
  bracket_homJacobi := fun {i j k x y z} hx hy hz ↦ by
    have h1 : koszulSign i k • br (θ x) (br y z) =
        koszulSign i k • br (br x y) (θ z) +
          (koszulSign i k * koszulSign i j) • br (θ y) (br x z) := by
      rw [hleibniz hx hy hz, smul_add, smul_smul]
    have h2 : koszulSign i k • br (br x y) (θ z) =
        -(koszulSign k j • br (θ z) (br x y)) := by
      rw [hskew (hbr_mem hx hy) (hθ_mem hz), smul_neg, smul_smul, koszulSign_add_left,
        ← mul_assoc, koszulSign_mul_self, one_mul, koszulSign_comm j k]
    have h3 : (koszulSign i k * koszulSign i j) • br (θ y) (br x z) =
        -(koszulSign j i • br (θ y) (br z x)) := by
      rw [hskew hx hz, map_neg, map_units_smul, smul_neg, smul_smul, mul_right_comm,
        koszulSign_mul_self, one_mul, koszulSign_comm i j]
    rw [h1, h2, h3]
    abel

end JacobiVariants

/-! ### Yau twisting of Lie superalgebras and untwisting of regular Hom-Lie superalgebras -/

section YauTwist

variable {R L : Type*} [CommRing R] [AddCommGroup L] [Module R L]
variable (ℒ : ZMod 2 → Submodule R L) [DirectSum.Decomposition ℒ] [LieSuperalgebra R ℒ]

/-- Yau's twisting construction: given a Lie superalgebra `(L, ℒ, [·, ·]₀)` and an even
`R`-linear endomorphism `α` preserving `[·, ·]₀`, the bracket `[x, y]_α := α ([x, y]₀)` and twist
`α` form a Hom-Lie superalgebra on `(L, ℒ)`. -/
@[expose, instance_reducible]
def yauTwist (α : L →ₗ[R] L)
    (hα_mem : ∀ ⦃i : ZMod 2⦄ ⦃x : L⦄, x ∈ ℒ i → α x ∈ ℒ i)
    (hα_br : ∀ x y : L, α (LieSuperalgebra.bracket ℒ x y) =
      LieSuperalgebra.bracket ℒ (α x) (α y)) :
    HomLieSuperalgebra R ℒ where
  bracket := LinearMap.llcomp R L L L α ∘ₗ LieSuperalgebra.bracket ℒ
  twist := α
  bracket_mem_grading := fun {_ _ _ _} hx hy ↦
    hα_mem (LieSuperalgebra.bracket_mem_grading hx hy)
  twist_mem_grading := hα_mem
  bracket_skew := fun {i j x y} hx hy ↦ by
    change α (LieSuperalgebra.bracket ℒ x y) =
      -(koszulSign i j • α (LieSuperalgebra.bracket ℒ y x))
    rw [LieSuperalgebra.bracket_skew hx hy, map_neg, map_units_smul]
  bracket_homJacobi := fun {i j k x y z} hx hy hz ↦ by
    have term (u v w : L) :
        (LinearMap.llcomp R L L L α ∘ₗ LieSuperalgebra.bracket ℒ) (α u)
            ((LinearMap.llcomp R L L L α ∘ₗ LieSuperalgebra.bracket ℒ) v w) =
          α (α (LieSuperalgebra.bracket ℒ u (LieSuperalgebra.bracket ℒ v w))) := by
      simp only [LinearMap.comp_apply, LinearMap.llcomp_apply]
      rw [← hα_br]
    have hsmul (u : ℤˣ) (w : L) : u • α (α w) = α (α (u • w)) := by
      rw [← map_units_smul α, ← map_units_smul α]
    rw [term x y z, term z x y, term y z x, hsmul, hsmul, hsmul, ← map_add, ← map_add,
      ← map_add, ← map_add, add_right_comm, LieSuperalgebra.bracket_jacobi_cyclic ℒ hx hy hz,
      map_zero, map_zero]

@[simp]
theorem yauTwist_bracket_apply (α : L →ₗ[R] L)
    (hα_mem : ∀ ⦃i : ZMod 2⦄ ⦃x : L⦄, x ∈ ℒ i → α x ∈ ℒ i)
    (hα_br : ∀ x y : L, α (LieSuperalgebra.bracket ℒ x y) =
      LieSuperalgebra.bracket ℒ (α x) (α y))
    (x y : L) :
    (yauTwist ℒ α hα_mem hα_br).bracket x y = α (LieSuperalgebra.bracket ℒ x y) := rfl

@[simp]
theorem yauTwist_twist (α : L →ₗ[R] L)
    (hα_mem : ∀ ⦃i : ZMod 2⦄ ⦃x : L⦄, x ∈ ℒ i → α x ∈ ℒ i)
    (hα_br : ∀ x y : L, α (LieSuperalgebra.bracket ℒ x y) =
      LieSuperalgebra.bracket ℒ (α x) (α y)) :
    (yauTwist ℒ α hα_mem hα_br).twist = α := rfl

/-- The Yau twist `yauTwist ℒ α hα_mem hα_br` is always multiplicative. -/
theorem isMultiplicative_yauTwist (α : L →ₗ[R] L)
    (hα_mem : ∀ ⦃i : ZMod 2⦄ ⦃x : L⦄, x ∈ ℒ i → α x ∈ ℒ i)
    (hα_br : ∀ x y : L, α (LieSuperalgebra.bracket ℒ x y) =
      LieSuperalgebra.bracket ℒ (α x) (α y)) :
    let _ := yauTwist ℒ α hα_mem hα_br
    IsMultiplicative R ℒ := by
  let _ := yauTwist ℒ α hα_mem hα_br
  refine ⟨fun x y ↦ ?_⟩
  change α (α (LieSuperalgebra.bracket ℒ x y)) =
    α (LieSuperalgebra.bracket ℒ (α x) (α y))
  rw [hα_br]

/-- The Yau twist `yauTwist ℒ α hα_mem hα_br` is regular whenever `α` is bijective. -/
theorem isRegular_yauTwist (α : L →ₗ[R] L)
    (hα_mem : ∀ ⦃i : ZMod 2⦄ ⦃x : L⦄, x ∈ ℒ i → α x ∈ ℒ i)
    (hα_br : ∀ x y : L, α (LieSuperalgebra.bracket ℒ x y) =
      LieSuperalgebra.bracket ℒ (α x) (α y))
    (hbij : Function.Bijective α) :
    let _ := yauTwist ℒ α hα_mem hα_br
    IsRegular R ℒ := by
  let _ := yauTwist ℒ α hα_mem hα_br
  exact
    { toIsMultiplicative := isMultiplicative_yauTwist ℒ α hα_mem hα_br
      bijective_twist := hbij }

end YauTwist

section Untwist

variable {R L : Type*} [CommRing R] [AddCommGroup L] [Module R L]
variable (ℒ : ZMod 2 → Submodule R L) [DirectSum.Decomposition ℒ] [HomLieSuperalgebra R ℒ]
variable [IsRegular R ℒ]

/-- Every regular Hom-Lie superalgebra `(L, ℒ, [·, ·], θ)` arises from an underlying Lie
superalgebra with untwisted superbracket `[x, y]₀ := θ⁻¹ [x, y]`. -/
@[expose, instance_reducible]
noncomputable def untwistLieSuperalgebra : LieSuperalgebra R ℒ where
  bracket := LinearMap.llcomp R L L L (twistEquiv ℒ).symm.toLinearMap ∘ₗ bracket ℒ
  bracket_mem_grading := fun {_ _ _ _} hx hy ↦
    twistEquiv_symm_mem_grading ℒ (bracket_mem_grading hx hy)
  bracket_skew := fun {i j x y} hx hy ↦ by
    change (twistEquiv ℒ).symm (bracket ℒ x y) =
      -(koszulSign i j • (twistEquiv ℒ).symm (bracket ℒ y x))
    rw [bracket_skew hx hy, map_neg, equiv_map_units_smul]
  bracket_jacobi := fun {i j x y} z hx hy ↦ by
    change (twistEquiv ℒ).symm (bracket ℒ x ((twistEquiv ℒ).symm (bracket ℒ y z))) =
      (twistEquiv ℒ).symm (bracket ℒ ((twistEquiv ℒ).symm (bracket ℒ x y)) z) +
        koszulSign i j •
          (twistEquiv ℒ).symm (bracket ℒ y ((twistEquiv ℒ).symm (bracket ℒ x z)))
    apply (twistEquiv ℒ).injective
    apply (twistEquiv ℒ).injective
    simp only [map_add, twistEquiv_apply]
    have hbr : ∀ a b : L,
        twist ℒ (twist ℒ ((twistEquiv ℒ).symm (bracket ℒ a b))) =
          twist ℒ (bracket ℒ a b) := fun a b ↦ by
      simp only [← twistEquiv_apply ℒ, (twistEquiv ℒ).apply_symm_apply]
    have hinner : ∀ a b c : L,
        twist ℒ (twist ℒ ((twistEquiv ℒ).symm
            (bracket ℒ a ((twistEquiv ℒ).symm (bracket ℒ b c))))) =
          bracket ℒ (twist ℒ a) (bracket ℒ b c) := fun a b c ↦ by
      rw [hbr, IsMultiplicative.map_bracket]
      simp only [← twistEquiv_apply ℒ, (twistEquiv ℒ).apply_symm_apply]
    have hleft : ∀ a b c : L,
        twist ℒ (twist ℒ ((twistEquiv ℒ).symm
            (bracket ℒ ((twistEquiv ℒ).symm (bracket ℒ a b)) c))) =
          bracket ℒ (bracket ℒ a b) (twist ℒ c) := fun a b c ↦ by
      rw [hbr, IsMultiplicative.map_bracket]
      simp only [← twistEquiv_apply ℒ, (twistEquiv ℒ).apply_symm_apply]
    rw [hinner x y z, hleft x y z, ← twistEquiv_apply ℒ,
      map_units_smul (twist ℒ), map_units_smul (twist ℒ),
      twistEquiv_apply, hinner y x z]
    exact bracket_twist_bracket ℒ z hx hy

@[simp, grind =]
theorem untwistLieSuperalgebra_bracket_apply (x y : L) :
    (untwistLieSuperalgebra ℒ).bracket x y = (twistEquiv ℒ).symm (bracket ℒ x y) := rfl

/-- Applying `twist ℒ` to the untwisted bracket recovers the original superbracket `bracket ℒ`. -/
@[grind =]
theorem twist_untwistLieSuperalgebra_bracket (x y : L) :
    twist ℒ ((untwistLieSuperalgebra ℒ).bracket x y) = bracket ℒ x y := by
  rw [untwistLieSuperalgebra_bracket_apply, ← twistEquiv_apply, (twistEquiv ℒ).apply_symm_apply]

/-- The twist `twist ℒ` preserves the untwisted Lie superbracket. -/
theorem untwistLieSuperalgebra_twist_preserves (x y : L) :
    twist ℒ ((untwistLieSuperalgebra ℒ).bracket x y) =
      (untwistLieSuperalgebra ℒ).bracket (twist ℒ x) (twist ℒ y) := by
  rw [twist_untwistLieSuperalgebra_bracket, untwistLieSuperalgebra_bracket_apply,
    ← IsMultiplicative.map_bracket, ← twistEquiv_apply, (twistEquiv ℒ).symm_apply_apply]

end Untwist

/-! ### Surjective transfer of multiplicativity and the twist automorphism -/

section MorphismProps

variable {R : Type*} {L₁ L₂ : Type*} [CommRing R]
variable [AddCommGroup L₁] [Module R L₁] [AddCommGroup L₂] [Module R L₂]
variable {ℒ₁ : ZMod 2 → Submodule R L₁} {ℒ₂ : ZMod 2 → Submodule R L₂}
variable [DirectSum.Decomposition ℒ₁] [DirectSum.Decomposition ℒ₂]
variable [HomLieSuperalgebra R ℒ₁] [HomLieSuperalgebra R ℒ₂]

/-- Multiplicativity passes forward along any surjective Hom-Lie superalgebra homomorphism. -/
theorem isMultiplicative_of_surjective (f : Hom ℒ₁ ℒ₂) (hf : Function.Surjective f)
    [IsMultiplicative R ℒ₁] : IsMultiplicative R ℒ₂ where
  map_bracket y₁ y₂ := by
    obtain ⟨x₁, rfl⟩ := hf y₁
    obtain ⟨x₂, rfl⟩ := hf y₂
    rw [← f.map_bracket, ← f.map_twist, IsMultiplicative.map_bracket, f.map_bracket,
      f.map_twist, f.map_twist]

end MorphismProps

namespace Equiv

variable {R L : Type*} [CommRing R] [AddCommGroup L] [Module R L]
variable (ℒ : ZMod 2 → Submodule R L) [DirectSum.Decomposition ℒ] [HomLieSuperalgebra R ℒ]
variable [IsRegular R ℒ]

/-- For a regular Hom-Lie superalgebra `(L, ℒ)`, the twisting map `twist ℒ` is itself an
automorphism in `Equiv ℒ ℒ`. -/
@[expose]
noncomputable def twist : Equiv ℒ ℒ where
  toLinearEquiv := twistEquiv ℒ
  map_mem_grading' := fun _ _ hx ↦ twist_mem_grading hx
  map_bracket' := fun x y ↦ IsMultiplicative.map_bracket x y
  map_twist' := fun _ ↦ rfl

@[simp, grind =]
theorem twist_apply (x : L) : Equiv.twist ℒ x = HomLieSuperalgebra.twist ℒ x := rfl

@[simp, grind =]
theorem twist_symm_apply (x : L) : (Equiv.twist ℒ).symm x = (twistEquiv ℒ).symm x := rfl

end Equiv

end PaperLib.Superalgebra.HomLieSuperalgebra
