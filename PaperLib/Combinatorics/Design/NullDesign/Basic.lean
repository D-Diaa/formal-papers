module

public import Mathlib.Algebra.MvPolynomial.Variables
public import Mathlib.GroupTheory.Perm.ViaEmbedding
public import Mathlib.GroupTheory.SpecificGroups.Alternating
public import Mathlib.RepresentationTheory.Basic
public import Mathlib.RingTheory.MvPolynomial.Symmetric.Defs
public import TauCeti.Algebra.MonoidAlgebra.Augmentation

/-!
# Permutation Group-Algebra Action on Polynomials, Parity Projections, and Point Support

Foundational group-algebra infrastructure for symmetric-group actions on `MvPolynomial σ R` and for
null designs in `MonoidAlgebra R (Equiv.Perm σ)`:

1. **Variable-permutation representation (`PaperLib.MvPolynomial.permRepresentation`,
   `PaperLib.MvPolynomial.permAlgebraHom`)**: action of `Equiv.Perm σ` and
   `MonoidAlgebra R (Equiv.Perm σ)` via `MvPolynomial.rename`, action on constants and symmetric
   polynomials via `MonoidAlgebra.augmentation`, equivariance under variable equivalences,
   conjugation, and `Equiv.Perm.viaEmbeddingHom`, and the full symmetrizer
   `PaperLib.MonoidAlgebra.permSymmetrizer`.
2. **Parity projections (`PaperLib.MonoidAlgebra.evenPart`, `PaperLib.MonoidAlgebra.oddPart`)**:
   projection onto even and odd permutations, characterization of `MonoidAlgebra.supported` on
   `alternatingGroup σ`, product parity, `evenPart ν * evenPart α - oddPart ν * oddPart α`,
   transposition doubling for `ν * (1 - single (Equiv.swap a b) 1)`, and pushforward along
   `Equiv.Perm.viaEmbeddingHom`.
3. **Point support (`PaperLib.MonoidAlgebra.permPointSupport`)**: moved-point support,
   disjoint-support commutation, and polynomial factorization outside `permPointSupport`.

## Main definitions

- `PaperLib.MonoidAlgebra.permSymmetrizer`: the full symmetrizer in
  `MonoidAlgebra R (Equiv.Perm σ)`.
- `PaperLib.MvPolynomial.permRepresentation`, `PaperLib.MvPolynomial.permAlgebraHom`: the
  variable-permutation representation of `Equiv.Perm σ` and induced group-algebra action on
  `MvPolynomial σ R`.
- `PaperLib.MonoidAlgebra.evenPart`, `PaperLib.MonoidAlgebra.oddPart`: coordinate-wise even and
  odd parity projections on `MonoidAlgebra R (Equiv.Perm σ)`.
- `PaperLib.MonoidAlgebra.permPointSupport`: moved-point support of an element of
  `MonoidAlgebra R (Equiv.Perm σ)`.

## Main results

- `PaperLib.MvPolynomial.permAlgebraHom_apply_of_isSymmetric`,
  `PaperLib.MvPolynomial.rename_permAlgebraHom`,
  `PaperLib.MvPolynomial.permAlgebraHom_conj_apply`,
  `PaperLib.MvPolynomial.permAlgebraHom_mapDomain_viaEmbeddingHom_rename`,
  `PaperLib.MonoidAlgebra.augmentation_permSymmetrizer`,
  `PaperLib.MvPolynomial.isSymmetric_permAlgebraHom_permSymmetrizer`: action formulas,
  equivariance, and full symmetrization on `MvPolynomial σ R`.
- `PaperLib.MonoidAlgebra.evenPart_mem_supported_alternatingGroup`,
  `PaperLib.MonoidAlgebra.mem_supported_alternatingGroup_iff_evenPart_eq_self`,
  `PaperLib.MonoidAlgebra.mem_supported_alternatingGroup_iff_oddPart_eq_zero`,
  `PaperLib.MonoidAlgebra.evenPart_mul_evenPart_mem_supported_alternatingGroup`,
  `PaperLib.MonoidAlgebra.oddPart_mul_oddPart_mem_supported_alternatingGroup`,
  `PaperLib.MonoidAlgebra.augmentation_evenPart_mul_sub_oddPart_mul_of_augmentation_eq_zero`,
  `PaperLib.MonoidAlgebra.evenPart_mul_one_sub_swap`,
  `PaperLib.MonoidAlgebra.augmentation_evenPart_mul_one_sub_swap_of_augmentation_eq_zero`,
  `PaperLib.MonoidAlgebra.evenPart_mapDomain_viaEmbeddingHom`,
  `PaperLib.MonoidAlgebra.oddPart_mapDomain_viaEmbeddingHom`: parity projections on
  `MonoidAlgebra R (Equiv.Perm σ)`.
- `PaperLib.MonoidAlgebra.commute_of_disjoint_permPointSupport`,
  `PaperLib.MonoidAlgebra.mul_comm_of_disjoint_permPointSupport`,
  `PaperLib.MvPolynomial.rename_eq_self_of_disjoint_vars`,
  `PaperLib.MvPolynomial.permAlgebraHom_mul_of_disjoint_vars`,
  `PaperLib.MvPolynomial.permAlgebraHom_eq_augmentation_smul_of_disjoint_vars`: point support,
  disjoint-support commutation, and polynomial factorization.

## References

- T. Beth, D. Jungnickel, and H. Lenz, *Design Theory*, Cambridge University Press, 1999,
  ISBN 978-0-521-44432-3, DOI `10.1017/cbo9780511549533`.
- B. E. Sagan, *The Symmetric Group*, Graduate Texts in Mathematics, Springer, 2001,
  ISBN 978-1-4419-2869-6, DOI `10.1007/978-1-4757-6804-6`.
- J. E. Graver and W. B. Jurkat, *The module structure of integral designs*, J. Combin. Theory
  Ser. A **15** (1973), no. 1, 75–90, DOI `10.1016/0097-3165(73)90037-x`.
- P. Frankl and J. Pach, *On the Number of Sets in a Null t-Design*, European J. Combin. **4**
  (1983), no. 1, 21–23, DOI `10.1016/s0195-6698(83)80004-3`.
- C. D. Godsil, *Polynomial spaces*, Discrete Math. **73** (1988), no. 1–2, 71–88,
  DOI `10.1016/0012-365x(88)90134-3`.
-/

public section

/-! ### Auxiliary Permutation Sign and Support Pushforward Lemmas -/

namespace PaperLib.Equiv.Perm
open _root_.Equiv.Perm

section Embedding
variable {σ τ : Type*} [Fintype σ] [DecidableEq σ] [Fintype τ] [DecidableEq τ]

/-- Extending a finite permutation along an embedding via `Equiv.Perm.viaEmbedding` preserves its
sign. -/
theorem sign_viaEmbedding (π : Equiv.Perm σ) (e : σ ↪ τ) :
    Equiv.Perm.sign (π.viaEmbedding e) = Equiv.Perm.sign π := by
  classical rw [viaEmbedding, sign_extendDomain]

/-- Extending a finite permutation along an embedding via `Equiv.Perm.viaEmbeddingHom` preserves
its sign. -/
theorem sign_viaEmbeddingHom (e : σ ↪ τ) (π : Equiv.Perm σ) :
    Equiv.Perm.sign (Equiv.Perm.viaEmbeddingHom e π) = Equiv.Perm.sign π :=
  sign_viaEmbedding π e

/-- The moved-point support of `π.viaEmbedding e` is the image of `π.support` under `e`. -/
theorem support_viaEmbedding (π : Equiv.Perm σ) (e : σ ↪ τ) :
    (π.viaEmbedding e).support = π.support.map e := by
  ext y
  simp only [mem_support, Finset.mem_map]
  constructor
  · intro hy
    by_cases hmem : y ∈ Set.range e
    · rcases hmem with ⟨x, rfl⟩
      rw [viaEmbedding_apply, e.injective.ne_iff] at hy
      exact ⟨x, hy, rfl⟩
    · exact absurd (viaEmbedding_apply_of_notMem π e y hmem) hy
  · rintro ⟨x, hx, rfl⟩
    rwa [viaEmbedding_apply, e.injective.ne_iff]

/-- The moved-point support of `Equiv.Perm.viaEmbeddingHom e π` is the image of `π.support` under
`e`. -/
theorem support_viaEmbeddingHom (e : σ ↪ τ) (π : Equiv.Perm σ) :
    (Equiv.Perm.viaEmbeddingHom e π).support = π.support.map e :=
  support_viaEmbedding π e

end Embedding
end PaperLib.Equiv.Perm

/-! ### Full Symmetrizer and Conjugation Identity in Permutation Group Algebras -/

namespace PaperLib.MonoidAlgebra
open _root_.MonoidAlgebra

section Conjugation
variable {R σ : Type*} [Semiring R]

/-- Conjugation of `α` by `γ` along `Equiv.permCongrHom` equals two-sided multiplication by
`single γ 1` and `single γ⁻¹ 1` in `MonoidAlgebra R (Equiv.Perm σ)`. -/
theorem mapDomainRingHom_permCongrHom_eq_conj (γ : Equiv.Perm σ)
    (α : MonoidAlgebra R (Equiv.Perm σ)) :
    mapDomainRingHom R (γ.permCongrHom : Equiv.Perm σ →* Equiv.Perm σ) α =
      single γ 1 * α * single γ⁻¹ 1 := by
  induction α using MonoidAlgebra.induction_linear with
  | zero => simp
  | add α β hα hβ => simp [map_add, add_mul, mul_add, hα, hβ]
  | single π c => simp [mapDomainRingHom_apply, single_mul_single, Equiv.permCongr_eq_mul]

/-- The coefficient-sum augmentation of a basis conjugate `single γ 1 * α * single γ⁻¹ 1` equals
the augmentation of `α`. -/
theorem augmentation_conj (γ : Equiv.Perm σ) (α : MonoidAlgebra R (Equiv.Perm σ)) :
    MonoidAlgebra.augmentation R (Equiv.Perm σ) (single γ 1 * α * single γ⁻¹ 1) =
      MonoidAlgebra.augmentation R (Equiv.Perm σ) α := by
  rw [← mapDomainRingHom_permCongrHom_eq_conj]
  exact RingHom.congr_fun
    (MonoidAlgebra.augmentation_comp_mapDomainRingHom R
      (γ.permCongrHom : Equiv.Perm σ →* Equiv.Perm σ)) α

end Conjugation

section Symmetrizer

/-- The full symmetrizer `∑ π : Equiv.Perm σ, single π 1` in the permutation group algebra
`MonoidAlgebra R (Equiv.Perm σ)`. -/
noncomputable def permSymmetrizer (R σ : Type*) [Semiring R] [Fintype σ] :
    MonoidAlgebra R (Equiv.Perm σ) := by
  classical exact ∑ π : Equiv.Perm σ, single π 1

/-- Explicit sum expansion of `PaperLib.MonoidAlgebra.permSymmetrizer` over `Equiv.Perm σ`. -/
theorem permSymmetrizer_def (R σ : Type*) [Semiring R] [Fintype σ] [DecidableEq σ] :
    permSymmetrizer R σ = ∑ π : Equiv.Perm σ, single π 1 := by
  unfold permSymmetrizer; congr!

/-- Every permutation has coefficient `1` in `PaperLib.MonoidAlgebra.permSymmetrizer`. -/
@[simp, grind =] theorem coeff_permSymmetrizer (R : Type*) {σ : Type*} [Semiring R] [Fintype σ]
    (π : Equiv.Perm σ) : (permSymmetrizer R σ).coeff π = 1 := by
  classical simp [permSymmetrizer_def, coeff_sum, coeff_single, Finsupp.single_apply]

/-- Left multiplication by any basis permutation fixes
`PaperLib.MonoidAlgebra.permSymmetrizer`. -/
@[simp] theorem single_one_mul_permSymmetrizer (R : Type*) {σ : Type*} [Semiring R] [Fintype σ]
    (τ : Equiv.Perm σ) : single τ 1 * permSymmetrizer R σ = permSymmetrizer R σ := by
  ext π; simp

/-- Right multiplication by any basis permutation fixes
`PaperLib.MonoidAlgebra.permSymmetrizer`. -/
@[simp] theorem permSymmetrizer_mul_single_one (R : Type*) {σ : Type*} [Semiring R] [Fintype σ]
    (τ : Equiv.Perm σ) : permSymmetrizer R σ * single τ 1 = permSymmetrizer R σ := by
  ext π; simp

/-- The augmentation of `PaperLib.MonoidAlgebra.permSymmetrizer R σ` is
`(Fintype.card σ).factorial`. -/
@[simp, grind =] theorem augmentation_permSymmetrizer (R σ : Type*) [Semiring R] [Fintype σ] :
    MonoidAlgebra.augmentation R (Equiv.Perm σ) (permSymmetrizer R σ) =
      (Fintype.card σ).factorial := by
  classical rw [permSymmetrizer_def, map_sum]; simp [Fintype.card_perm]

end Symmetrizer
end PaperLib.MonoidAlgebra

/-! ### Variable-Permutation Representation on `MvPolynomial σ R` -/

namespace PaperLib.MvPolynomial
open _root_.MvPolynomial

section RepresentationDefs

/-- The `R`-linear representation of `Equiv.Perm σ` on `MvPolynomial σ R` acting by permuting
variables via `MvPolynomial.rename`. -/
noncomputable def permRepresentation (σ R : Type*) [CommSemiring R] :
    Representation R (Equiv.Perm σ) (MvPolynomial σ R) where
  toFun π := (renameEquiv R π).toLinearMap
  map_one' := by ext p; simp
  map_mul' π₁ π₂ := by ext p; simp [Equiv.Perm.coe_mul]

/-- `PaperLib.MvPolynomial.permRepresentation` sends each permutation `π` to
`(renameEquiv R π).toLinearMap`. -/
theorem permRepresentation_def (σ R : Type*) [CommSemiring R] (π : Equiv.Perm σ) :
    permRepresentation σ R π = (renameEquiv R π).toLinearMap := by
  unfold permRepresentation; rfl

/-- The `R`-algebra homomorphism from `MonoidAlgebra R (Equiv.Perm σ)` to
`Module.End R (MvPolynomial σ R)` induced by `PaperLib.MvPolynomial.permRepresentation`. -/
noncomputable def permAlgebraHom (σ R : Type*) [CommSemiring R] :
    MonoidAlgebra R (Equiv.Perm σ) →ₐ[R] Module.End R (MvPolynomial σ R) :=
  (permRepresentation σ R).asAlgebraHom

/-- `PaperLib.MvPolynomial.permAlgebraHom` is `Representation.asAlgebraHom` of
`permRepresentation`. -/
theorem permAlgebraHom_def (σ R : Type*) [CommSemiring R] :
    permAlgebraHom σ R = (permRepresentation σ R).asAlgebraHom := by
  unfold permAlgebraHom; rfl

end RepresentationDefs

section Representation
variable {σ τ R : Type*} [CommSemiring R]

/-- Applying `PaperLib.MvPolynomial.permRepresentation` at `π` and `f` renames variables of `f` by
`π`. -/
@[simp, grind =] theorem permRepresentation_apply (π : Equiv.Perm σ) (f : MvPolynomial σ R) :
    permRepresentation σ R π f = rename π f := by
  rw [permRepresentation_def]; rfl

/-- A monomial `single π c` in `MonoidAlgebra R (Equiv.Perm σ)` acts on `f` as `c • rename π f`. -/
@[simp, grind =] theorem permAlgebraHom_single (π : Equiv.Perm σ) (c : R) (f : MvPolynomial σ R) :
    permAlgebraHom σ R (MonoidAlgebra.single π c) f = c • rename π f := by
  simp [permAlgebraHom_def]

/-- A group basis element `MonoidAlgebra.of R (Equiv.Perm σ) π` acts on `f` as `rename π f`. -/
@[grind =] theorem permAlgebraHom_of (π : Equiv.Perm σ) (f : MvPolynomial σ R) :
    permAlgebraHom σ R (MonoidAlgebra.of R (Equiv.Perm σ) π) f = rename π f := by simp

/-- Any `α : MonoidAlgebra R (Equiv.Perm σ)` scales constant polynomials `C r` by its coefficient
sum `MonoidAlgebra.augmentation R (Equiv.Perm σ) α`. -/
@[simp, grind =] theorem permAlgebraHom_apply_C (α : MonoidAlgebra R (Equiv.Perm σ)) (r : R) :
    permAlgebraHom σ R α (C r) =
      C (MonoidAlgebra.augmentation R (Equiv.Perm σ) α * r) := by
  induction α using MonoidAlgebra.induction_linear with
  | zero => simp
  | add α β hα hβ => simp [map_add, add_mul, hα, hβ]
  | single π c =>
    rw [permAlgebraHom_single, rename_C, MonoidAlgebra.augmentation_single, smul_eq_C_mul,
      map_mul]

/-- Any `α : MonoidAlgebra R (Equiv.Perm σ)` maps `1 : MvPolynomial σ R` to the constant polynomial
of its augmentation. -/
@[simp, grind =] theorem permAlgebraHom_apply_one (α : MonoidAlgebra R (Equiv.Perm σ)) :
    permAlgebraHom σ R α 1 = C (MonoidAlgebra.augmentation R (Equiv.Perm σ) α) := by
  simpa using permAlgebraHom_apply_C α (1 : R)

/-- Expansion of `permAlgebraHom σ R α f` as the finitely supported linear combination
`α.coeff.sum fun π c ↦ c • rename π f`. -/
theorem permAlgebraHom_eq_sum (α : MonoidAlgebra R (Equiv.Perm σ)) (f : MvPolynomial σ R) :
    permAlgebraHom σ R α f = α.coeff.sum fun π c ↦ c • rename π f := by
  rw [permAlgebraHom_def, Representation.asAlgebraHom_def, MonoidAlgebra.lift_apply]
  simp [Finsupp.sum, LinearMap.sum_apply]

/-- Every `α : MonoidAlgebra R (Equiv.Perm σ)` acts on a symmetric polynomial `f` by scalar
multiplication by `MonoidAlgebra.augmentation R (Equiv.Perm σ) α`. -/
theorem permAlgebraHom_apply_of_isSymmetric {f : MvPolynomial σ R} (hf : f.IsSymmetric)
    (α : MonoidAlgebra R (Equiv.Perm σ)) :
    permAlgebraHom σ R α f = MonoidAlgebra.augmentation R (Equiv.Perm σ) α • f := by
  induction α using MonoidAlgebra.induction_linear with
  | zero => simp
  | add α β hα hβ => simp [map_add, add_smul, hα, hβ]
  | single π c => simp [hf π]

private theorem permAlgebraHom_mapDomainRingHom_rename {e : σ → τ}
    {φ : Equiv.Perm σ →* Equiv.Perm τ} (hφ : ∀ π x, φ π (e x) = e (π x))
    (α : MonoidAlgebra R (Equiv.Perm σ)) (f : MvPolynomial σ R) :
    permAlgebraHom τ R (MonoidAlgebra.mapDomainRingHom R φ α) (rename e f) =
      rename e (permAlgebraHom σ R α f) := by
  induction α using MonoidAlgebra.induction_linear with
  | zero => simp
  | add α β hα hβ =>
    rw [map_add, map_add, LinearMap.add_apply, hα, hβ, map_add, LinearMap.add_apply, map_add]
  | single π c =>
    have hcomp : ⇑(φ π) ∘ e = e ∘ ⇑π := funext (hφ π)
    simp [MonoidAlgebra.mapDomainRingHom_apply, hcomp]

/-- Equivariance of `PaperLib.MvPolynomial.permAlgebraHom` under an equivalence of variable types
`e : σ ≃ τ`. -/
theorem rename_permAlgebraHom (e : σ ≃ τ) (α : MonoidAlgebra R (Equiv.Perm σ))
    (f : MvPolynomial σ R) :
    rename e (permAlgebraHom σ R α f) =
      permAlgebraHom τ R
        (MonoidAlgebra.mapDomainRingHom R (e.permCongrHom : Equiv.Perm σ →* Equiv.Perm τ) α)
        (rename e f) :=
  (permAlgebraHom_mapDomainRingHom_rename
    (fun π x ↦ by simp [Equiv.permCongr_apply]) α f).symm

/-- Conjugating `α` by `γ : Equiv.Perm σ` in the group algebra intertwines `rename γ` on
`MvPolynomial σ R`. -/
theorem permAlgebraHom_conj_apply (γ : Equiv.Perm σ) (α : MonoidAlgebra R (Equiv.Perm σ))
    (f : MvPolynomial σ R) :
    permAlgebraHom σ R
        (MonoidAlgebra.single γ 1 * α * MonoidAlgebra.single γ⁻¹ 1) (rename γ f) =
      rename γ (permAlgebraHom σ R α f) := by
  rw [← PaperLib.MonoidAlgebra.mapDomainRingHom_permCongrHom_eq_conj, ← rename_permAlgebraHom]

/-- Renaming the output of `permAlgebraHom σ R α f` by a variable permutation `γ` agrees with
acting by the conjugate `single γ 1 * α * single γ⁻¹ 1` on `rename γ f`. -/
theorem rename_permAlgebraHom_perm (γ : Equiv.Perm σ) (α : MonoidAlgebra R (Equiv.Perm σ))
    (f : MvPolynomial σ R) :
    rename γ (permAlgebraHom σ R α f) =
      permAlgebraHom σ R
        (MonoidAlgebra.single γ 1 * α * MonoidAlgebra.single γ⁻¹ 1) (rename γ f) :=
  (permAlgebraHom_conj_apply γ α f).symm

/-- Symmetry of `permAlgebraHom` is preserved when replacing `(α, f)` by
`(single γ 1 * α * single γ⁻¹ 1, rename γ f)`. -/
theorem isSymmetric_permAlgebraHom_conj_iff (γ : Equiv.Perm σ)
    (α : MonoidAlgebra R (Equiv.Perm σ)) (f : MvPolynomial σ R) :
    (permAlgebraHom σ R
        (MonoidAlgebra.single γ 1 * α * MonoidAlgebra.single γ⁻¹ 1) (rename γ f)).IsSymmetric ↔
      (permAlgebraHom σ R α f).IsSymmetric := by
  rw [permAlgebraHom_conj_apply, isSymmetric_rename]

/-- Equivariance of `PaperLib.MvPolynomial.permAlgebraHom` along an injective variable embedding
`e : σ ↪ τ` and `Equiv.Perm.viaEmbeddingHom e`. -/
theorem permAlgebraHom_mapDomain_viaEmbeddingHom_rename (e : σ ↪ τ)
    (α : MonoidAlgebra R (Equiv.Perm σ)) (f : MvPolynomial σ R) :
    permAlgebraHom τ R (MonoidAlgebra.mapDomainRingHom R (Equiv.Perm.viaEmbeddingHom e) α)
        (rename e f) =
      rename e (permAlgebraHom σ R α f) :=
  permAlgebraHom_mapDomainRingHom_rename (fun π x ↦ π.viaEmbedding_apply e x) α f

/-- Acting by `PaperLib.MonoidAlgebra.permSymmetrizer R σ` symmetrizes every polynomial
`f : MvPolynomial σ R`. -/
theorem isSymmetric_permAlgebraHom_permSymmetrizer [Fintype σ] (f : MvPolynomial σ R) :
    (permAlgebraHom σ R (PaperLib.MonoidAlgebra.permSymmetrizer R σ) f).IsSymmetric := by
  intro τ
  calc
    rename τ (permAlgebraHom σ R (PaperLib.MonoidAlgebra.permSymmetrizer R σ) f)
      = permAlgebraHom σ R (MonoidAlgebra.single τ 1)
          (permAlgebraHom σ R (PaperLib.MonoidAlgebra.permSymmetrizer R σ) f) := by simp
    _ = permAlgebraHom σ R
          (MonoidAlgebra.single τ 1 * PaperLib.MonoidAlgebra.permSymmetrizer R σ) f := by
          rw [map_mul, mul_apply_eq_comp]
    _ = permAlgebraHom σ R (PaperLib.MonoidAlgebra.permSymmetrizer R σ) f := by
          rw [PaperLib.MonoidAlgebra.single_one_mul_permSymmetrizer]

end Representation
end PaperLib.MvPolynomial

/-! ### Even and Odd Parity Projections on `MonoidAlgebra R (Equiv.Perm σ)` -/

namespace PaperLib.MonoidAlgebra
open _root_.MonoidAlgebra

section ParitySemiring
variable {R σ : Type*} [Fintype σ] [DecidableEq σ] [Semiring R]

/-- The even-parity projection of `ν : MonoidAlgebra R (Equiv.Perm σ)` onto permutations of sign
`1` (the group subring `MonoidAlgebra R (alternatingGroup σ)`). -/
noncomputable def evenPart (ν : MonoidAlgebra R (Equiv.Perm σ)) : MonoidAlgebra R (Equiv.Perm σ) :=
  ofCoeff (ν.coeff.filter fun π ↦ Equiv.Perm.sign π = 1)

/-- The odd-parity projection of `ν : MonoidAlgebra R (Equiv.Perm σ)` onto permutations of sign
`-1` (the odd coset of `alternatingGroup σ`). -/
noncomputable def oddPart (ν : MonoidAlgebra R (Equiv.Perm σ)) : MonoidAlgebra R (Equiv.Perm σ) :=
  ofCoeff (ν.coeff.filter fun π ↦ Equiv.Perm.sign π = -1)

/-- `PaperLib.MonoidAlgebra.evenPart` filters coefficients by `Equiv.Perm.sign π = 1`. -/
theorem evenPart_def (ν : MonoidAlgebra R (Equiv.Perm σ)) :
    evenPart ν = ofCoeff (ν.coeff.filter fun π ↦ Equiv.Perm.sign π = 1) := by
  unfold evenPart; rfl

/-- `PaperLib.MonoidAlgebra.oddPart` filters coefficients by `Equiv.Perm.sign π = -1`. -/
theorem oddPart_def (ν : MonoidAlgebra R (Equiv.Perm σ)) :
    oddPart ν = ofCoeff (ν.coeff.filter fun π ↦ Equiv.Perm.sign π = -1) := by
  unfold oddPart; rfl

/-- Coefficient of `π` in `evenPart ν` is `ν.coeff π` for even `π` and `0` otherwise. -/
@[simp, grind =] theorem coeff_evenPart (ν : MonoidAlgebra R (Equiv.Perm σ)) (π : Equiv.Perm σ) :
    (evenPart ν).coeff π = if Equiv.Perm.sign π = 1 then ν.coeff π else 0 := by
  rw [evenPart_def]; rfl

/-- Coefficient of `π` in `oddPart ν` is `ν.coeff π` for odd `π` and `0` otherwise. -/
@[simp, grind =] theorem coeff_oddPart (ν : MonoidAlgebra R (Equiv.Perm σ)) (π : Equiv.Perm σ) :
    (oddPart ν).coeff π = if Equiv.Perm.sign π = -1 then ν.coeff π else 0 := by
  rw [oddPart_def]; rfl

/-- Support of `evenPart ν` consists of even permutations in the support of `ν`. -/
@[simp] theorem support_coeff_evenPart (ν : MonoidAlgebra R (Equiv.Perm σ)) :
    (evenPart ν).coeff.support = {π ∈ ν.coeff.support | Equiv.Perm.sign π = 1} := by
  rw [evenPart_def]; rfl

/-- Support of `oddPart ν` consists of odd permutations in the support of `ν`. -/
@[simp] theorem support_coeff_oddPart (ν : MonoidAlgebra R (Equiv.Perm σ)) :
    (oddPart ν).coeff.support = {π ∈ ν.coeff.support | Equiv.Perm.sign π = -1} := by
  rw [oddPart_def]; rfl

/-- The even part of `0` is `0`. -/
@[simp] theorem evenPart_zero : evenPart (0 : MonoidAlgebra R (Equiv.Perm σ)) = 0 := by ext π; simp

/-- The odd part of `0` is `0`. -/
@[simp] theorem oddPart_zero : oddPart (0 : MonoidAlgebra R (Equiv.Perm σ)) = 0 := by ext π; simp

/-- The even part of `1` is `1`. -/
@[simp] theorem evenPart_one : evenPart (1 : MonoidAlgebra R (Equiv.Perm σ)) = 1 := by
  ext π; by_cases h : π = 1 <;> simp [h, one_def, eq_comm]

/-- The odd part of `1` is `0`. -/
@[simp] theorem oddPart_one : oddPart (1 : MonoidAlgebra R (Equiv.Perm σ)) = 0 := by
  ext π; by_cases h : π = 1 <;> simp [h, one_def, eq_comm]

/-- `PaperLib.MonoidAlgebra.evenPart` is additive. -/
theorem evenPart_add (μ ν : MonoidAlgebra R (Equiv.Perm σ)) :
    evenPart (μ + ν) = evenPart μ + evenPart ν := by
  ext π; by_cases h : Equiv.Perm.sign π = 1 <;> simp [h]

/-- `PaperLib.MonoidAlgebra.oddPart` is additive. -/
theorem oddPart_add (μ ν : MonoidAlgebra R (Equiv.Perm σ)) :
    oddPart (μ + ν) = oddPart μ + oddPart ν := by
  ext π; by_cases h : Equiv.Perm.sign π = -1 <;> simp [h]

/-- `PaperLib.MonoidAlgebra.evenPart` commutes with scalar multiplication. -/
theorem evenPart_smul {A : Type*} [SMulZeroClass A R] (a : A)
    (ν : MonoidAlgebra R (Equiv.Perm σ)) : evenPart (a • ν) = a • evenPart ν := by
  ext π; by_cases h : Equiv.Perm.sign π = 1 <;> simp [h]

/-- `PaperLib.MonoidAlgebra.oddPart` commutes with scalar multiplication. -/
theorem oddPart_smul {A : Type*} [SMulZeroClass A R] (a : A)
    (ν : MonoidAlgebra R (Equiv.Perm σ)) : oddPart (a • ν) = a • oddPart ν := by
  ext π; by_cases h : Equiv.Perm.sign π = -1 <;> simp [h]

/-- The even part of `single π r` is `single π r` when `π` is even and `0` otherwise. -/
theorem evenPart_single (π : Equiv.Perm σ) (r : R) :
    evenPart (single π r) = if Equiv.Perm.sign π = 1 then single π r else 0 := by
  ext τ; rcases eq_or_ne π τ with rfl | h <;> by_cases hπ : Equiv.Perm.sign π = 1 <;> simp [*]

/-- The odd part of `single π r` is `single π r` when `π` is odd and `0` otherwise. -/
theorem oddPart_single (π : Equiv.Perm σ) (r : R) :
    oddPart (single π r) = if Equiv.Perm.sign π = -1 then single π r else 0 := by
  ext τ; rcases eq_or_ne π τ with rfl | h <;> by_cases hπ : Equiv.Perm.sign π = -1 <;> simp [*]

/-- `PaperLib.MonoidAlgebra.evenPart` is idempotent. -/
@[simp] theorem evenPart_evenPart (ν : MonoidAlgebra R (Equiv.Perm σ)) :
    evenPart (evenPart ν) = evenPart ν := by
  ext π; by_cases h : Equiv.Perm.sign π = 1 <;> simp [h]

/-- The odd part of an even part is `0`. -/
@[simp] theorem oddPart_evenPart (ν : MonoidAlgebra R (Equiv.Perm σ)) :
    oddPart (evenPart ν) = 0 := by
  ext π; by_cases h : Equiv.Perm.sign π = -1 <;> simp [h]

/-- The even part of an odd part is `0`. -/
@[simp] theorem evenPart_oddPart (ν : MonoidAlgebra R (Equiv.Perm σ)) :
    evenPart (oddPart ν) = 0 := by
  ext π; by_cases h : Equiv.Perm.sign π = 1 <;> simp [h]

/-- `PaperLib.MonoidAlgebra.oddPart` is idempotent. -/
@[simp] theorem oddPart_oddPart (ν : MonoidAlgebra R (Equiv.Perm σ)) :
    oddPart (oddPart ν) = oddPart ν := by
  ext π; by_cases h : Equiv.Perm.sign π = -1 <;> simp [h]

/-- Every element of `MonoidAlgebra R (Equiv.Perm σ)` decomposes as the sum of its even and odd
parts. -/
@[simp] theorem evenPart_add_oddPart (ν : MonoidAlgebra R (Equiv.Perm σ)) :
    evenPart ν + oddPart ν = ν := by
  ext π; rcases Int.units_eq_one_or (Equiv.Perm.sign π) with h | h <;> simp [h]

/-- The augmentations of `evenPart ν` and `oddPart ν` sum to the augmentation of `ν`. -/
@[simp] theorem augmentation_evenPart_add_oddPart (ν : MonoidAlgebra R (Equiv.Perm σ)) :
    MonoidAlgebra.augmentation R (Equiv.Perm σ) (evenPart ν) +
        MonoidAlgebra.augmentation R (Equiv.Perm σ) (oddPart ν) =
      MonoidAlgebra.augmentation R (Equiv.Perm σ) ν := by
  rw [← map_add, evenPart_add_oddPart]

/-- The even part of any `ν : MonoidAlgebra R (Equiv.Perm σ)` is supported on
`alternatingGroup σ`. -/
theorem evenPart_mem_supported_alternatingGroup (ν : MonoidAlgebra R (Equiv.Perm σ)) :
    evenPart ν ∈ supported R R (alternatingGroup σ : Set (Equiv.Perm σ)) := by
  rw [mem_supported']
  intro π hπ
  rw [SetLike.mem_coe, Equiv.Perm.mem_alternatingGroup] at hπ
  simp [hπ]

/-- An element `ν` is supported on `alternatingGroup σ` if and only if `evenPart ν = ν`. -/
theorem mem_supported_alternatingGroup_iff_evenPart_eq_self
    {ν : MonoidAlgebra R (Equiv.Perm σ)} :
    ν ∈ supported R R (alternatingGroup σ : Set (Equiv.Perm σ)) ↔ evenPart ν = ν := by
  refine ⟨fun hν ↦ ?_, fun hν ↦ hν ▸ evenPart_mem_supported_alternatingGroup ν⟩
  rw [mem_supported'] at hν
  ext π
  by_cases h : Equiv.Perm.sign π = 1
  · simp [h]
  · have hnot : π ∉ (alternatingGroup σ : Set (Equiv.Perm σ)) := by
      rwa [SetLike.mem_coe, Equiv.Perm.mem_alternatingGroup]
    simp [h, hν π hnot]

/-- An element `ν` is supported on `alternatingGroup σ` if and only if `oddPart ν = 0`. -/
theorem mem_supported_alternatingGroup_iff_oddPart_eq_zero
    {ν : MonoidAlgebra R (Equiv.Perm σ)} :
    ν ∈ supported R R (alternatingGroup σ : Set (Equiv.Perm σ)) ↔ oddPart ν = 0 := by
  rw [mem_supported']
  constructor
  · intro hν
    ext π
    by_cases h : Equiv.Perm.sign π = -1
    · have hnot : π ∉ (alternatingGroup σ : Set (Equiv.Perm σ)) := by
        rw [SetLike.mem_coe, Equiv.Perm.mem_alternatingGroup, h]
        decide
      simp [h, hν π hnot]
    · simp [h]
  · intro hodd π hπ
    rw [SetLike.mem_coe, Equiv.Perm.mem_alternatingGroup] at hπ
    rcases Int.units_eq_one_or (Equiv.Perm.sign π) with h | h
    · exact absurd h hπ
    · have hcoeff := congrArg (fun x : MonoidAlgebra R (Equiv.Perm σ) ↦ x.coeff π) hodd
      simpa [h] using hcoeff

/-- Conjugating an element supported on `alternatingGroup σ` by any permutation `γ` preserves
support in `alternatingGroup σ`. -/
theorem conj_mem_supported_alternatingGroup (γ : Equiv.Perm σ)
    {α : MonoidAlgebra R (Equiv.Perm σ)}
    (hα : α ∈ supported R R (alternatingGroup σ : Set (Equiv.Perm σ))) :
    single γ 1 * α * single γ⁻¹ 1 ∈ supported R R (alternatingGroup σ : Set (Equiv.Perm σ)) := by
  rw [mem_supported'] at hα ⊢
  intro π hπ
  simp only [coeff_mul_single_apply, coeff_single_mul_apply, inv_inv, one_mul, mul_one]
  apply hα
  rwa [SetLike.mem_coe, Equiv.Perm.mem_alternatingGroup, map_mul, map_mul, map_inv,
    mul_comm (Equiv.Perm.sign γ)⁻¹, mul_assoc, mul_inv_cancel, mul_one,
    ← Equiv.Perm.mem_alternatingGroup]

private theorem sign_eq_of_mem_support_mul {μ ν : MonoidAlgebra R (Equiv.Perm σ)} {s₁ s₂ : ℤˣ}
    (hμ : ∀ π ∈ μ.coeff.support, Equiv.Perm.sign π = s₁)
    (hν : ∀ π ∈ ν.coeff.support, Equiv.Perm.sign π = s₂)
    {π : Equiv.Perm σ} (hπ : π ∈ (μ * ν).coeff.support) :
    Equiv.Perm.sign π = s₁ * s₂ := by
  classical
  rcases Finset.mem_mul.mp (support_coeff_mul_subset μ ν hπ) with ⟨π₁, hπ₁, π₂, hπ₂, rfl⟩
  rw [map_mul, hμ π₁ hπ₁, hν π₂ hπ₂]

private theorem evenPart_eq_zero_of_forall_sign_eq_neg_one {α : MonoidAlgebra R (Equiv.Perm σ)}
    (hα : ∀ π ∈ α.coeff.support, Equiv.Perm.sign π = -1) : evenPart α = 0 := by
  ext π
  rw [coeff_evenPart, coeff_zero, Finsupp.zero_apply]
  split_ifs with hπ
  · by_contra hne
    have hs := hα π (Finsupp.mem_support_iff.mpr hne)
    rw [hs] at hπ
    exact absurd hπ (by decide)
  · rfl

private theorem sign_of_mem_support_evenPart {ν : MonoidAlgebra R (Equiv.Perm σ)} {π : Equiv.Perm σ}
    (h : π ∈ (evenPart ν).coeff.support) : Equiv.Perm.sign π = 1 :=
  (Finset.mem_filter.mp h).2

private theorem sign_of_mem_support_oddPart {ν : MonoidAlgebra R (Equiv.Perm σ)} {π : Equiv.Perm σ}
    (h : π ∈ (oddPart ν).coeff.support) : Equiv.Perm.sign π = -1 :=
  (Finset.mem_filter.mp h).2

/-- The product of two even parts is supported on `alternatingGroup σ`. -/
theorem evenPart_mul_evenPart_mem_supported_alternatingGroup
    (μ ν : MonoidAlgebra R (Equiv.Perm σ)) :
    evenPart μ * evenPart ν ∈ supported R R (alternatingGroup σ : Set (Equiv.Perm σ)) := by
  rw [mem_supported]; intro π hπ
  rw [SetLike.mem_coe, Equiv.Perm.mem_alternatingGroup]
  simpa using sign_eq_of_mem_support_mul (fun _ ↦ sign_of_mem_support_evenPart)
    (fun _ ↦ sign_of_mem_support_evenPart) hπ

/-- The product of two odd parts has even permutations in every nonzero term, so it is supported on
`alternatingGroup σ`. -/
theorem oddPart_mul_oddPart_mem_supported_alternatingGroup
    (μ ν : MonoidAlgebra R (Equiv.Perm σ)) :
    oddPart μ * oddPart ν ∈ supported R R (alternatingGroup σ : Set (Equiv.Perm σ)) := by
  rw [mem_supported]; intro π hπ
  rw [SetLike.mem_coe, Equiv.Perm.mem_alternatingGroup]
  simpa using sign_eq_of_mem_support_mul (fun _ ↦ sign_of_mem_support_oddPart)
    (fun _ ↦ sign_of_mem_support_oddPart) hπ

private theorem evenPart_odd_mul_even_eq_zero (μ ν : MonoidAlgebra R (Equiv.Perm σ)) :
    evenPart (oddPart μ * evenPart ν) = 0 :=
  evenPart_eq_zero_of_forall_sign_eq_neg_one fun _ hπ ↦ by
    simpa using sign_eq_of_mem_support_mul (fun _ ↦ sign_of_mem_support_oddPart)
      (fun _ ↦ sign_of_mem_support_evenPart) hπ

private theorem evenPart_even_mul_odd_eq_zero (μ ν : MonoidAlgebra R (Equiv.Perm σ)) :
    evenPart (evenPart μ * oddPart ν) = 0 :=
  evenPart_eq_zero_of_forall_sign_eq_neg_one fun _ hπ ↦ by
    simpa using sign_eq_of_mem_support_mul (fun _ ↦ sign_of_mem_support_evenPart)
      (fun _ ↦ sign_of_mem_support_oddPart) hπ

/-- The even part of a product `μ * ν` is `evenPart μ * evenPart ν + oddPart μ * oddPart ν`. -/
theorem evenPart_mul (μ ν : MonoidAlgebra R (Equiv.Perm σ)) :
    evenPart (μ * ν) = evenPart μ * evenPart ν + oddPart μ * oddPart ν := by
  conv_lhs => rw [← evenPart_add_oddPart μ, ← evenPart_add_oddPart ν]
  simp only [add_mul, mul_add, evenPart_add]
  rw [mem_supported_alternatingGroup_iff_evenPart_eq_self.mp
        (evenPart_mul_evenPart_mem_supported_alternatingGroup μ ν),
    mem_supported_alternatingGroup_iff_evenPart_eq_self.mp
        (oddPart_mul_oddPart_mem_supported_alternatingGroup μ ν),
    evenPart_odd_mul_even_eq_zero, evenPart_even_mul_odd_eq_zero, add_zero, zero_add]

/-- The odd part of a product `μ * ν` is `evenPart μ * oddPart ν + oddPart μ * evenPart ν`. -/
theorem oddPart_mul (μ ν : MonoidAlgebra R (Equiv.Perm σ)) :
    oddPart (μ * ν) = evenPart μ * oddPart ν + oddPart μ * evenPart ν := by
  have heven : oddPart (evenPart μ * evenPart ν) = 0 :=
    mem_supported_alternatingGroup_iff_oddPart_eq_zero.mp
      (evenPart_mul_evenPart_mem_supported_alternatingGroup μ ν)
  have hodd : oddPart (oddPart μ * oddPart ν) = 0 :=
    mem_supported_alternatingGroup_iff_oddPart_eq_zero.mp
      (oddPart_mul_oddPart_mem_supported_alternatingGroup μ ν)
  have heo : oddPart (evenPart μ * oddPart ν) = evenPart μ * oddPart ν := by
    simpa [evenPart_even_mul_odd_eq_zero] using evenPart_add_oddPart (evenPart μ * oddPart ν)
  have hoe : oddPart (oddPart μ * evenPart ν) = oddPart μ * evenPart ν := by
    simpa [evenPart_odd_mul_even_eq_zero] using evenPart_add_oddPart (oddPart μ * evenPart ν)
  conv_lhs => rw [← evenPart_add_oddPart μ, ← evenPart_add_oddPart ν]
  simp only [add_mul, mul_add, oddPart_add]
  rw [heven, hodd, heo, hoe, zero_add, add_zero, add_comm]

end ParitySemiring

section ParityRing
variable {R σ : Type*} [Fintype σ] [DecidableEq σ] [Ring R]

/-- Negation commutes with `PaperLib.MonoidAlgebra.evenPart`. -/
@[simp] theorem evenPart_neg (ν : MonoidAlgebra R (Equiv.Perm σ)) :
    evenPart (-ν) = -evenPart ν := by ext π; by_cases h : Equiv.Perm.sign π = 1 <;> simp [h]

/-- Negation commutes with `PaperLib.MonoidAlgebra.oddPart`. -/
@[simp] theorem oddPart_neg (ν : MonoidAlgebra R (Equiv.Perm σ)) :
    oddPart (-ν) = -oddPart ν := by ext π; by_cases h : Equiv.Perm.sign π = -1 <;> simp [h]

/-- `PaperLib.MonoidAlgebra.evenPart` preserves subtraction. -/
theorem evenPart_sub (μ ν : MonoidAlgebra R (Equiv.Perm σ)) :
    evenPart (μ - ν) = evenPart μ - evenPart ν := by
  rw [sub_eq_add_neg, evenPart_add, evenPart_neg, ← sub_eq_add_neg]

/-- `PaperLib.MonoidAlgebra.oddPart` preserves subtraction. -/
theorem oddPart_sub (μ ν : MonoidAlgebra R (Equiv.Perm σ)) :
    oddPart (μ - ν) = oddPart μ - oddPart ν := by
  rw [sub_eq_add_neg, oddPart_add, oddPart_neg, ← sub_eq_add_neg]

/-- If `ν` has augmentation `0`, then the augmentation of `oddPart ν` is the negation of the
augmentation of `evenPart ν`. -/
theorem augmentation_oddPart_eq_neg {ν : MonoidAlgebra R (Equiv.Perm σ)}
    (hν : MonoidAlgebra.augmentation R (Equiv.Perm σ) ν = 0) :
    MonoidAlgebra.augmentation R (Equiv.Perm σ) (oddPart ν) =
      -MonoidAlgebra.augmentation R (Equiv.Perm σ) (evenPart ν) := by
  apply eq_neg_of_add_eq_zero_left
  rw [add_comm, augmentation_evenPart_add_oddPart, hν]

/-- The alternating parity combination `evenPart ν * evenPart α - oddPart ν * oddPart α` is
supported on `alternatingGroup σ`. -/
theorem evenPart_mul_evenPart_sub_oddPart_mul_oddPart_mem_supported_alternatingGroup
    (ν α : MonoidAlgebra R (Equiv.Perm σ)) :
    evenPart ν * evenPart α - oddPart ν * oddPart α ∈
      supported R R (alternatingGroup σ : Set (Equiv.Perm σ)) :=
  Submodule.sub_mem _ (evenPart_mul_evenPart_mem_supported_alternatingGroup ν α)
    (oddPart_mul_oddPart_mem_supported_alternatingGroup ν α)

/-- When `ν` has augmentation `0`, the augmentation of
`evenPart ν * evenPart α - oddPart ν * oddPart α` equals the product of the augmentations of
`evenPart ν` and `α`. -/
theorem augmentation_evenPart_mul_sub_oddPart_mul_of_augmentation_eq_zero
    {ν : MonoidAlgebra R (Equiv.Perm σ)}
    (hν : MonoidAlgebra.augmentation R (Equiv.Perm σ) ν = 0)
    (α : MonoidAlgebra R (Equiv.Perm σ)) :
    MonoidAlgebra.augmentation R (Equiv.Perm σ)
        (evenPart ν * evenPart α - oddPart ν * oddPart α) =
      MonoidAlgebra.augmentation R (Equiv.Perm σ) (evenPart ν) *
        MonoidAlgebra.augmentation R (Equiv.Perm σ) α := by
  rw [map_sub, map_mul, map_mul, augmentation_oddPart_eq_neg hν, neg_mul, sub_neg_eq_add,
    ← mul_add, augmentation_evenPart_add_oddPart]

/-- Right-multiplying `ν` by `1 - single (Equiv.swap a b) 1` for `a ≠ b` has even part
`evenPart ν - oddPart ν * single (Equiv.swap a b) 1`. -/
theorem evenPart_mul_one_sub_swap (ν : MonoidAlgebra R (Equiv.Perm σ)) {a b : σ} (hab : a ≠ b) :
    evenPart (ν * (1 - single (Equiv.swap a b) 1)) =
      evenPart ν - oddPart ν * single (Equiv.swap a b) 1 := by
  have hsign2 : Equiv.Perm.sign (Equiv.swap a b) = -1 := Equiv.Perm.sign_swap hab
  rw [evenPart_mul, evenPart_sub, oddPart_sub, evenPart_one, oddPart_one, evenPart_single,
    oddPart_single, hsign2]
  simp [sub_eq_add_neg]

/-- When `ν` has augmentation `0` and `a ≠ b`, right-multiplying by
`1 - single (Equiv.swap a b) 1` doubles the augmentation of the even part. -/
theorem augmentation_evenPart_mul_one_sub_swap_of_augmentation_eq_zero
    {ν : MonoidAlgebra R (Equiv.Perm σ)} {a b : σ}
    (hν : MonoidAlgebra.augmentation R (Equiv.Perm σ) ν = 0) (hab : a ≠ b) :
    MonoidAlgebra.augmentation R (Equiv.Perm σ)
        (evenPart (ν * (1 - single (Equiv.swap a b) 1))) =
      2 * MonoidAlgebra.augmentation R (Equiv.Perm σ) (evenPart ν) := by
  rw [evenPart_mul_one_sub_swap ν hab, map_sub, map_mul,
    MonoidAlgebra.augmentation_single, mul_one, augmentation_oddPart_eq_neg hν,
    sub_neg_eq_add, ← two_mul]

end ParityRing

section ParityPushforward
variable {R σ τ : Type*} [Fintype σ] [DecidableEq σ] [Fintype τ] [DecidableEq τ] [Semiring R]

private theorem evenPart_mapDomainRingHom {φ : Equiv.Perm σ →* Equiv.Perm τ}
    (hφ : ∀ π, Equiv.Perm.sign (φ π) = Equiv.Perm.sign π)
    (ν : MonoidAlgebra R (Equiv.Perm σ)) :
    evenPart (mapDomainRingHom R φ ν) = mapDomainRingHom R φ (evenPart ν) := by
  induction ν using MonoidAlgebra.induction_linear with
  | zero => simp
  | add μ ν hμ hν => rw [map_add, evenPart_add, evenPart_add, map_add, hμ, hν]
  | single π r =>
    rw [mapDomainRingHom_apply, mapDomain_single, evenPart_single, evenPart_single, hφ]
    split_ifs <;> simp

private theorem oddPart_mapDomainRingHom {φ : Equiv.Perm σ →* Equiv.Perm τ}
    (hφ : ∀ π, Equiv.Perm.sign (φ π) = Equiv.Perm.sign π)
    (ν : MonoidAlgebra R (Equiv.Perm σ)) :
    oddPart (mapDomainRingHom R φ ν) = mapDomainRingHom R φ (oddPart ν) := by
  induction ν using MonoidAlgebra.induction_linear with
  | zero => simp
  | add μ ν hμ hν => rw [map_add, oddPart_add, oddPart_add, map_add, hμ, hν]
  | single π r =>
    rw [mapDomainRingHom_apply, mapDomain_single, oddPart_single, oddPart_single, hφ]
    split_ifs <;> simp

/-- Pushing `ν` forward along `Equiv.Perm.viaEmbeddingHom e` commutes with `evenPart`. -/
theorem evenPart_mapDomain_viaEmbeddingHom (e : σ ↪ τ) (ν : MonoidAlgebra R (Equiv.Perm σ)) :
    evenPart (mapDomainRingHom R (Equiv.Perm.viaEmbeddingHom e) ν) =
      mapDomainRingHom R (Equiv.Perm.viaEmbeddingHom e) (evenPart ν) :=
  evenPart_mapDomainRingHom (PaperLib.Equiv.Perm.sign_viaEmbeddingHom e) ν

/-- Pushing `ν` forward along `Equiv.Perm.viaEmbeddingHom e` commutes with `oddPart`. -/
theorem oddPart_mapDomain_viaEmbeddingHom (e : σ ↪ τ) (ν : MonoidAlgebra R (Equiv.Perm σ)) :
    oddPart (mapDomainRingHom R (Equiv.Perm.viaEmbeddingHom e) ν) =
      mapDomainRingHom R (Equiv.Perm.viaEmbeddingHom e) (oddPart ν) :=
  oddPart_mapDomainRingHom (PaperLib.Equiv.Perm.sign_viaEmbeddingHom e) ν

/-- Pushing forward along `Equiv.Perm.viaEmbeddingHom e` preserves `evenPart` augmentation. -/
theorem augmentation_evenPart_mapDomain_viaEmbeddingHom (e : σ ↪ τ)
    (ν : MonoidAlgebra R (Equiv.Perm σ)) :
    MonoidAlgebra.augmentation R (Equiv.Perm τ)
        (evenPart (mapDomainRingHom R (Equiv.Perm.viaEmbeddingHom e) ν)) =
      MonoidAlgebra.augmentation R (Equiv.Perm σ) (evenPart ν) := by
  rw [evenPart_mapDomain_viaEmbeddingHom]
  exact RingHom.congr_fun
    (MonoidAlgebra.augmentation_comp_mapDomainRingHom R (Equiv.Perm.viaEmbeddingHom e))
    (evenPart ν)

/-- Pushing forward along `Equiv.Perm.viaEmbeddingHom e` preserves `oddPart` augmentation. -/
theorem augmentation_oddPart_mapDomain_viaEmbeddingHom (e : σ ↪ τ)
    (ν : MonoidAlgebra R (Equiv.Perm σ)) :
    MonoidAlgebra.augmentation R (Equiv.Perm τ)
        (oddPart (mapDomainRingHom R (Equiv.Perm.viaEmbeddingHom e) ν)) =
      MonoidAlgebra.augmentation R (Equiv.Perm σ) (oddPart ν) := by
  rw [oddPart_mapDomain_viaEmbeddingHom]
  exact RingHom.congr_fun
    (MonoidAlgebra.augmentation_comp_mapDomainRingHom R (Equiv.Perm.viaEmbeddingHom e))
    (oddPart ν)

/-- Pushing `ν` forward along `e.permCongrHom` for an equivalence `e : σ ≃ τ` commutes with
`evenPart`. -/
theorem evenPart_mapDomain_permCongrHom (e : σ ≃ τ) (ν : MonoidAlgebra R (Equiv.Perm σ)) :
    evenPart (mapDomainRingHom R (e.permCongrHom : Equiv.Perm σ →* Equiv.Perm τ) ν) =
      mapDomainRingHom R (e.permCongrHom : Equiv.Perm σ →* Equiv.Perm τ) (evenPart ν) :=
  evenPart_mapDomainRingHom (Equiv.Perm.sign_permCongr e) ν

/-- Pushing `ν` forward along `e.permCongrHom` for an equivalence `e : σ ≃ τ` commutes with
`oddPart`. -/
theorem oddPart_mapDomain_permCongrHom (e : σ ≃ τ) (ν : MonoidAlgebra R (Equiv.Perm σ)) :
    oddPart (mapDomainRingHom R (e.permCongrHom : Equiv.Perm σ →* Equiv.Perm τ) ν) =
      mapDomainRingHom R (e.permCongrHom : Equiv.Perm σ →* Equiv.Perm τ) (oddPart ν) :=
  oddPart_mapDomainRingHom (Equiv.Perm.sign_permCongr e) ν

end ParityPushforward

/-! ### Point Support and Disjoint-Support Commutation -/

section PointSupportSemiring
variable {R σ : Type*} [Fintype σ] [DecidableEq σ] [Semiring R]

/-- The moved-point support of `α : MonoidAlgebra R (Equiv.Perm σ)`, defined as the union of
`π.support` over all permutations `π` with nonzero coefficient in `α`. -/
def permPointSupport (α : MonoidAlgebra R (Equiv.Perm σ)) : Finset σ :=
  α.coeff.support.biUnion Equiv.Perm.support

/-- `PaperLib.MonoidAlgebra.permPointSupport` is `α.coeff.support.biUnion Equiv.Perm.support`. -/
theorem permPointSupport_def (α : MonoidAlgebra R (Equiv.Perm σ)) :
    permPointSupport α = α.coeff.support.biUnion Equiv.Perm.support := by
  unfold permPointSupport; rfl

/-- A point `x : σ` belongs to `permPointSupport α` if and only if some permutation in the
coefficient support of `α` moves `x`. -/
@[grind =] theorem mem_permPointSupport_iff {α : MonoidAlgebra R (Equiv.Perm σ)} {x : σ} :
    x ∈ permPointSupport α ↔ ∃ π ∈ α.coeff.support, π x ≠ x := by simp [permPointSupport]

/-- The point support of `0` is `∅`. -/
@[simp] theorem permPointSupport_zero :
    permPointSupport (0 : MonoidAlgebra R (Equiv.Perm σ)) = ∅ := by simp [permPointSupport]

/-- The point support of `1` is `∅`. -/
@[simp] theorem permPointSupport_one :
    permPointSupport (1 : MonoidAlgebra R (Equiv.Perm σ)) = ∅ := by
  ext x
  simp only [mem_permPointSupport_iff, one_def, coeff_single, Finsupp.mem_support_iff,
    Finsupp.single_apply, ne_eq, Finset.notMem_empty, iff_false, not_exists, not_and,
    Classical.not_not]
  intro π hπ
  split_ifs at hπ with h
  · subst h; rfl
  · exact absurd rfl hπ

private theorem permPointSupport_mono {α β : MonoidAlgebra R (Equiv.Perm σ)}
    (h : α.coeff.support ⊆ β.coeff.support) : permPointSupport α ⊆ permPointSupport β :=
  Finset.biUnion_subset.mpr fun _ hπ ↦ Finset.subset_biUnion_of_mem _ (h hπ)

/-- The point support of `single π r` is contained in `π.support`. -/
theorem permPointSupport_single_subset (π : Equiv.Perm σ) (r : R) :
    permPointSupport (single π r) ⊆ π.support :=
  Finset.biUnion_subset.mpr fun _ hτ ↦
    (Finset.mem_singleton.mp (Finsupp.support_single_subset hτ)) ▸ Finset.Subset.refl _

/-- Scalar multiplication shrinks or preserves `permPointSupport`. -/
theorem permPointSupport_smul_subset {A : Type*} [SMulZeroClass A R] (a : A)
    (α : MonoidAlgebra R (Equiv.Perm σ)) : permPointSupport (a • α) ⊆ permPointSupport α :=
  permPointSupport_mono Finsupp.support_smul

/-- Point support of a sum is contained in the union of the point supports. -/
theorem permPointSupport_add_subset (α β : MonoidAlgebra R (Equiv.Perm σ)) :
    permPointSupport (α + β) ⊆ permPointSupport α ∪ permPointSupport β := by
  classical
  rw [permPointSupport_def, permPointSupport_def, permPointSupport_def, ← Finset.union_biUnion]
  exact Finset.biUnion_subset.mpr fun _ hπ ↦
    Finset.subset_biUnion_of_mem _ (Finsupp.support_add hπ)

/-- Point support of a product is contained in the union of the point supports. -/
theorem permPointSupport_mul_subset (α β : MonoidAlgebra R (Equiv.Perm σ)) :
    permPointSupport (α * β) ⊆ permPointSupport α ∪ permPointSupport β := by
  classical
  intro x hx
  rcases mem_permPointSupport_iff.mp hx with ⟨π, hπ, hx⟩
  rcases Finset.mem_mul.mp (support_coeff_mul_subset α β hπ) with ⟨π₁, hπ₁, π₂, hπ₂, rfl⟩
  rcases Finset.mem_union.mp (Equiv.Perm.support_mul_le π₁ π₂ (Equiv.Perm.mem_support.mpr hx))
    with hx₁ | hx₂
  · exact Finset.mem_union_left _
      (mem_permPointSupport_iff.mpr ⟨π₁, hπ₁, Equiv.Perm.mem_support.mp hx₁⟩)
  · exact Finset.mem_union_right _
      (mem_permPointSupport_iff.mpr ⟨π₂, hπ₂, Equiv.Perm.mem_support.mp hx₂⟩)

/-- Taking `evenPart` shrinks or preserves `permPointSupport`. -/
theorem permPointSupport_evenPart_subset (ν : MonoidAlgebra R (Equiv.Perm σ)) :
    permPointSupport (evenPart ν) ⊆ permPointSupport ν :=
  permPointSupport_mono (Finset.filter_subset _ _)

/-- Taking `oddPart` shrinks or preserves `permPointSupport`. -/
theorem permPointSupport_oddPart_subset (ν : MonoidAlgebra R (Equiv.Perm σ)) :
    permPointSupport (oddPart ν) ⊆ permPointSupport ν :=
  permPointSupport_mono (Finset.filter_subset _ _)

/-- Pushing `α` forward along `Equiv.Perm.viaEmbeddingHom e` maps `permPointSupport` by `e`. -/
theorem permPointSupport_mapDomain_viaEmbeddingHom {τ : Type*} [Fintype τ] [DecidableEq τ]
    (e : σ ↪ τ) (α : MonoidAlgebra R (Equiv.Perm σ)) :
    permPointSupport (mapDomainRingHom R (Equiv.Perm.viaEmbeddingHom e) α) =
      (permPointSupport α).map e := by
  have hinj : Function.Injective (Equiv.Perm.viaEmbeddingHom e) :=
    Equiv.Perm.viaEmbeddingHom_injective e
  ext y
  rw [permPointSupport_def, mapDomainRingHom_apply, coeff_mapDomain,
    Finsupp.mapDomain_support_of_injective hinj, Finset.mem_biUnion, Finset.mem_map]
  constructor
  · rintro ⟨σ', hσ', hy⟩
    rcases Finset.mem_image.mp hσ' with ⟨π, hπ, rfl⟩
    change y ∈ (Equiv.Perm.viaEmbeddingHom e π).support at hy
    rw [PaperLib.Equiv.Perm.support_viaEmbeddingHom, Finset.mem_map] at hy
    rcases hy with ⟨x, hx, rfl⟩
    exact ⟨x, Finset.mem_biUnion.mpr ⟨π, hπ, hx⟩, rfl⟩
  · rintro ⟨x, hx, rfl⟩
    rcases Finset.mem_biUnion.mp hx with ⟨π, hπ, hx⟩
    refine ⟨Equiv.Perm.viaEmbeddingHom e π, Finset.mem_image.mpr ⟨π, hπ, rfl⟩, ?_⟩
    rw [PaperLib.Equiv.Perm.support_viaEmbeddingHom, Finset.mem_map]
    exact ⟨x, hx, rfl⟩

/-- The point support of `mapDomainRingHom R (Equiv.Perm.viaEmbeddingHom e) α` is contained in
`(permPointSupport α).map e`. -/
theorem permPointSupport_mapDomain_viaEmbeddingHom_subset {τ : Type*} [Fintype τ] [DecidableEq τ]
    (e : σ ↪ τ) (α : MonoidAlgebra R (Equiv.Perm σ)) :
    permPointSupport (mapDomainRingHom R (Equiv.Perm.viaEmbeddingHom e) α) ⊆
      (permPointSupport α).map e :=
  (permPointSupport_mapDomain_viaEmbeddingHom e α).subset

end PointSupportSemiring

section PointSupportRing
variable {R σ : Type*} [Fintype σ] [DecidableEq σ] [Ring R]

/-- Negation leaves `permPointSupport` invariant. -/
@[simp] theorem permPointSupport_neg (α : MonoidAlgebra R (Equiv.Perm σ)) :
    permPointSupport (-α) = permPointSupport α := by simp [permPointSupport]

/-- Point support of a difference is contained in the union of the point supports. -/
theorem permPointSupport_sub_subset (α β : MonoidAlgebra R (Equiv.Perm σ)) :
    permPointSupport (α - β) ⊆ permPointSupport α ∪ permPointSupport β := by
  rw [sub_eq_add_neg, ← permPointSupport_neg β]
  exact permPointSupport_add_subset α (-β)

end PointSupportRing

section PointSupportComm
variable {R σ : Type*} [Fintype σ] [DecidableEq σ] [CommSemiring R]

/-- Two elements of `MonoidAlgebra R (Equiv.Perm σ)` with disjoint point supports commute. -/
theorem commute_of_disjoint_permPointSupport {μ ν : MonoidAlgebra R (Equiv.Perm σ)}
    (h : Disjoint (permPointSupport μ) (permPointSupport ν)) : Commute μ ν := by
  rw [Commute, SemiconjBy, mul_def, mul_def, Finsupp.sum, Finsupp.sum]
  simp only [Finsupp.sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun π₂ hπ₂ ↦ Finset.sum_congr rfl fun π₁ hπ₁ ↦ ?_
  have hsub₁ : π₁.support ⊆ permPointSupport μ :=
    Finset.subset_biUnion_of_mem Equiv.Perm.support hπ₁
  have hsub₂ : π₂.support ⊆ permPointSupport ν :=
    Finset.subset_biUnion_of_mem Equiv.Perm.support hπ₂
  have hdisj : Equiv.Perm.Disjoint π₁ π₂ :=
    Equiv.Perm.disjoint_iff_disjoint_support.mpr (h.mono hsub₁ hsub₂)
  rw [hdisj.commute.eq, mul_comm (μ.coeff π₁)]

/-- Two elements of `MonoidAlgebra R (Equiv.Perm σ)` with disjoint point supports satisfy
`μ * ν = ν * μ`. -/
theorem mul_comm_of_disjoint_permPointSupport {μ ν : MonoidAlgebra R (Equiv.Perm σ)}
    (h : Disjoint (permPointSupport μ) (permPointSupport ν)) : μ * ν = ν * μ :=
  (commute_of_disjoint_permPointSupport h).eq

end PointSupportComm
end PaperLib.MonoidAlgebra

/-! ### Polynomial Factorization Outside Point Support -/

namespace PaperLib.MvPolynomial
open _root_.MvPolynomial PaperLib.MonoidAlgebra

section DisjointVars

variable {σ R : Type*} [Fintype σ] [DecidableEq σ] [CommSemiring R]

/-- A permutation `π` whose moved-point support is disjoint from `q.vars` fixes `q` under
`MvPolynomial.rename`. -/
theorem rename_eq_self_of_disjoint_vars {π : Equiv.Perm σ} {q : MvPolynomial σ R}
    (h : Disjoint q.vars π.support) :
    rename π q = q := by
  conv_rhs => rw [q.as_sum]
  conv_lhs => rw [q.as_sum, map_sum]
  refine Finset.sum_congr rfl fun d hd ↦ ?_
  rw [rename_monomial]
  suffices d.mapDomain π = d by rw [this]
  calc
    d.mapDomain π = d.sum fun x n ↦ Finsupp.single (π x) n := rfl
    _ = d.sum Finsupp.single := Finset.sum_congr rfl fun x hx ↦ by
          dsimp only
          have hxs : x ∉ π.support :=
            Finset.disjoint_left.mp h (support_subset_vars_of_mem_support hd hx)
          rw [Equiv.Perm.notMem_support.mp hxs]
    _ = d := Finsupp.sum_single d

/-- Any polynomial `q` whose variables are disjoint from `permPointSupport α` factors on the right
out of `permAlgebraHom σ R α (p * q)`. -/
theorem permAlgebraHom_mul_of_disjoint_vars {α : MonoidAlgebra R (Equiv.Perm σ)}
    {q : MvPolynomial σ R} (hq : Disjoint q.vars (permPointSupport α)) (p : MvPolynomial σ R) :
    permAlgebraHom σ R α (p * q) = permAlgebraHom σ R α p * q := by
  rw [permAlgebraHom_eq_sum, permAlgebraHom_eq_sum, Finsupp.sum, Finsupp.sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun π hπ ↦ ?_
  have hsub : π.support ⊆ permPointSupport α :=
    Finset.subset_biUnion_of_mem Equiv.Perm.support hπ
  rw [map_mul, rename_eq_self_of_disjoint_vars (hq.mono_right hsub), smul_mul_assoc]

/-- Any polynomial `q` whose variables are disjoint from `permPointSupport α` factors on the left
out of `permAlgebraHom σ R α (q * p)`. -/
theorem permAlgebraHom_mul_left_of_disjoint_vars {α : MonoidAlgebra R (Equiv.Perm σ)}
    {q : MvPolynomial σ R} (hq : Disjoint q.vars (permPointSupport α)) (p : MvPolynomial σ R) :
    permAlgebraHom σ R α (q * p) = q * permAlgebraHom σ R α p := by
  rw [mul_comm q p, permAlgebraHom_mul_of_disjoint_vars hq p, mul_comm]

/-- When `q.vars` is disjoint from `permPointSupport α`, `α` acts on `q` by scalar multiplication
by its augmentation `MonoidAlgebra.augmentation R (Equiv.Perm σ) α`. -/
theorem permAlgebraHom_eq_augmentation_smul_of_disjoint_vars
    {α : MonoidAlgebra R (Equiv.Perm σ)} {q : MvPolynomial σ R}
    (hq : Disjoint q.vars (permPointSupport α)) :
    permAlgebraHom σ R α q = MonoidAlgebra.augmentation R (Equiv.Perm σ) α • q := by
  have h1 := permAlgebraHom_mul_of_disjoint_vars hq (1 : MvPolynomial σ R)
  rwa [one_mul, permAlgebraHom_apply_one, ← smul_eq_C_mul] at h1

end DisjointVars
end PaperLib.MvPolynomial
