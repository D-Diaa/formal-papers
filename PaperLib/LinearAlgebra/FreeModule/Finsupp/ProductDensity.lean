module

public import Mathlib.LinearAlgebra.Trace
public import TauCeti.LinearAlgebra.Finsupp.ProductDensity

import TauCeti.LinearAlgebra.Finsupp.LMapDomain
import TauCeti.LinearAlgebra.Finsupp.LSum

/-!
# Permutation Endomorphisms, Matrix Coefficients, Diagonal Algebras, and Product Densities

This module develops the operator algebra of coordinate permutations, semilinear matrix
coefficients, diagonal endomorphisms, and tensor-power product densities on finitely supported
function spaces. All results are proved unconditionally under standard Lean axioms.

1. **Permutation endomorphisms and unit homomorphisms** (`PaperLib.Equiv.Perm.lmapDomainEndHom`,
   `PaperLib.Equiv.Perm.lmapDomainUnitsHom`): monoid and unit-group representations of
   `Equiv.Perm α` on `α →₀ M`, faithfulness for nontrivial `M`
   (`PaperLib.Equiv.Perm.lmapDomainEndHom_injective`), and integer-power compatibility
   (`PaperLib.Equiv.Perm.val_lmapDomainUnitsHom_zpow`).
2. **Semilinear matrix coefficients and matrix-coefficient composition**
   (`PaperLib.LinearMap.finsuppMatrixCoeff`): basis matrix entries `f (Finsupp.single i 1) j` of
   `f : (ι →₀ R) →ₛₗ[σ] (κ →₀ S)` with coordinate expansion
   (`PaperLib.LinearMap.apply_apply_eq_finsuppSum_finsuppMatrixCoeff`), extensionality
   (`PaperLib.LinearMap.ext_finsuppMatrixCoeff`), and matrix-coefficient composition
   (`PaperLib.LinearMap.finsuppMatrixCoeff_comp`,
   `PaperLib.LinearMap.finsuppMatrixCoeff_comp_fintype`).
3. **Diagonal endomorphism algebra and `TauCeti.productDensity` calculus**
   (`PaperLib.Finsupp.diagonalEnd`, `PaperLib.Finsupp.diagonalEndAlgHom`): coordinatewise scalar
   multiplication `R`-algebra homomorphism `(α → R) →ₐ[R] Module.End R (α →₀ M)`, identification
   `PaperLib.productDensity_eq_diagonalEnd`, bundled `PaperLib.productDensityMonoidHom` and
   `PaperLib.productDensityUnitsHom` (with unit constructor `PaperLib.productDensityUnits`),
   powers, commutativity, zero-length normalization, and sharp invertibility
   (`PaperLib.isUnit_productDensity_iff`) for `0 < n`.
4. **Equivariance, alphabet covariance, and trace formula**: commutation with position
   permutations (`PaperLib.commute_productDensity_lmapDomain_comp_perm`), conjugation covariance
   under alphabet bijections (`PaperLib.domLCongr_arrowCongr_symm_conj_productDensity`), and the
   exact trace formula
   `LinearMap.trace R ((Fin n → ι) →₀ R) (TauCeti.productDensity p) = (∑ i, p i) ^ n`
   (`PaperLib.trace_productDensity`).

## Main definitions

* `PaperLib.Equiv.Perm.lmapDomainEndHom`, `PaperLib.Equiv.Perm.lmapDomainUnitsHom`:
  permutation representations on `α →₀ M` into `Module.End R (α →₀ M)` and its unit group.
* `PaperLib.LinearMap.finsuppMatrixCoeff`: `(i, j)` matrix entry `f (Finsupp.single i 1) j` of a
  semilinear map between free finitely supported modules.
* `PaperLib.Finsupp.diagonalEnd`, `PaperLib.Finsupp.diagonalEndAlgHom`: diagonal endomorphisms of
  `α →₀ M` and the embedding `(α → R) →ₐ[R] Module.End R (α →₀ M)`.
* `PaperLib.productDensityMonoidHom`, `PaperLib.productDensityUnitsHom`,
  `PaperLib.productDensityUnits`: multiplicative monoid and unit-group homomorphisms (and unit
  constructor) into `Module.End R ((Fin n → ι) →₀ R)` via `TauCeti.productDensity`.

## Main results

* `PaperLib.Equiv.Perm.lmapDomainEndHom_injective`,
  `PaperLib.Equiv.Perm.val_lmapDomainUnitsHom_zpow`: faithfulness for nontrivial `M` and
  integer-power action of permutation representations.
* `PaperLib.LinearMap.finsuppMatrixCoeff_apply`,
  `PaperLib.LinearMap.apply_apply_eq_finsuppSum_finsuppMatrixCoeff`,
  `PaperLib.LinearMap.ext_finsuppMatrixCoeff_iff`, `PaperLib.LinearMap.finsuppMatrixCoeff_comp`,
  `PaperLib.LinearMap.finsuppMatrixCoeff_comp_fintype`: evaluation, coordinate expansion,
  extensionality, and semilinear matrix-coefficient composition.
* `PaperLib.Finsupp.isUnit_diagonalEnd_iff`, `PaperLib.Finsupp.trace_diagonalEnd`,
  `PaperLib.LinearMap.finsuppMatrixCoeff_diagonalEnd_same`: unit criterion, trace, and diagonal
  matrix coefficients.
* `PaperLib.productDensity_eq_diagonalEnd`, `PaperLib.productDensity_pow`,
  `PaperLib.commute_productDensity`, `PaperLib.productDensity_zero_length`,
  `PaperLib.isUnit_productDensity_iff`: multiplicative structure and sharp invertibility for
  `0 < n`.
* `PaperLib.commute_productDensity_lmapDomain_comp_perm`,
  `PaperLib.domLCongr_arrowCongr_symm_conj_productDensity`,
  `PaperLib.domLCongr_arrowCongr_conj_productDensity_comp`, `PaperLib.trace_productDensity`:
  position-permutation equivariance, alphabet covariance, and tensor-power trace factorization.

## References

* N. Bourbaki, *Algebra I. Chapters 1–3*, Springer-Verlag, Berlin, 1998 (ISBN 3-540-64243-9).

## Tags

finsupp, free module, permutation representation, matrix coefficient, diagonal endomorphism,
product density, trace
-/

public section

namespace PaperLib

namespace Equiv.Perm

section Semiring

variable (R M α : Type*) [Semiring R] [AddCommMonoid M] [Module R M]

/-- Monoid homomorphism sending `π : Equiv.Perm α` to `Finsupp.lmapDomain M R π` on `α →₀ M`. -/
noncomputable def lmapDomainEndHom : _root_.Equiv.Perm α →* Module.End R (α →₀ M) where
  toFun π := Finsupp.lmapDomain M R π
  map_one' := by rw [_root_.Equiv.Perm.coe_one, Finsupp.lmapDomain_id, Module.End.one_eq_id]
  map_mul' π σ := by
    rw [_root_.Equiv.Perm.coe_mul, Finsupp.lmapDomain_comp, Module.End.mul_eq_comp]

/-- Evaluating `PaperLib.Equiv.Perm.lmapDomainEndHom R M α` at `π` yields
`Finsupp.lmapDomain M R π`. -/
@[simp, grind =]
theorem lmapDomainEndHom_apply (π : _root_.Equiv.Perm α) :
    lmapDomainEndHom R M α π = Finsupp.lmapDomain M R π := by rfl

/-- Group homomorphism sending `π : Equiv.Perm α` to the unit `Finsupp.lmapDomain M R π` in
`(Module.End R (α →₀ M))ˣ` with explicit inverse `Finsupp.lmapDomain M R ⇑(π⁻¹)`. -/
noncomputable def lmapDomainUnitsHom : _root_.Equiv.Perm α →* (Module.End R (α →₀ M))ˣ where
  toFun π :=
    { val := Finsupp.lmapDomain M R π
      inv := Finsupp.lmapDomain M R ⇑(π⁻¹)
      val_inv := by
        rw [Module.End.mul_eq_comp, ← Finsupp.lmapDomain_comp, ← _root_.Equiv.Perm.coe_mul,
          mul_inv_cancel, _root_.Equiv.Perm.coe_one, Finsupp.lmapDomain_id, Module.End.one_eq_id]
      inv_val := by
        rw [Module.End.mul_eq_comp, ← Finsupp.lmapDomain_comp, ← _root_.Equiv.Perm.coe_mul,
          inv_mul_cancel, _root_.Equiv.Perm.coe_one, Finsupp.lmapDomain_id, Module.End.one_eq_id] }
  map_one' := by ext : 1; simp [Module.End.one_eq_id]
  map_mul' π σ := by
    ext : 1; simp [_root_.Equiv.Perm.coe_mul, Finsupp.lmapDomain_comp, Module.End.mul_eq_comp]

/-- The underlying endomorphism of `PaperLib.Equiv.Perm.lmapDomainUnitsHom R M α π` is
`Finsupp.lmapDomain M R π`. -/
@[simp, grind =]
theorem val_lmapDomainUnitsHom (π : _root_.Equiv.Perm α) :
    (lmapDomainUnitsHom R M α π : Module.End R (α →₀ M)) = Finsupp.lmapDomain M R π := by rfl

/-- The underlying endomorphism of `(PaperLib.Equiv.Perm.lmapDomainUnitsHom R M α π)⁻¹` is
`Finsupp.lmapDomain M R ⇑(π⁻¹)`. -/
@[simp, grind =]
theorem val_inv_lmapDomainUnitsHom (π : _root_.Equiv.Perm α) :
    (↑(lmapDomainUnitsHom R M α π)⁻¹ : Module.End R (α →₀ M)) = Finsupp.lmapDomain M R ⇑(π⁻¹) :=
  by rfl

/-- Composing `Units.coeHom` with `PaperLib.Equiv.Perm.lmapDomainUnitsHom` recovers
`PaperLib.Equiv.Perm.lmapDomainEndHom`. -/
@[simp]
theorem unitsCoeHom_comp_lmapDomainUnitsHom :
    (Units.coeHom (Module.End R (α →₀ M))).comp (lmapDomainUnitsHom R M α) =
      lmapDomainEndHom R M α := by rfl

variable {R M α}

/-- Every permutation induces a unit in `Module.End R (α →₀ M)`. -/
theorem isUnit_lmapDomain_perm (π : _root_.Equiv.Perm α) :
    IsUnit (Finsupp.lmapDomain M R π : Module.End R (α →₀ M)) :=
  ⟨lmapDomainUnitsHom R M α π, rfl⟩

/-- Integer powers of `PaperLib.Equiv.Perm.lmapDomainUnitsHom R M α π` act via
`Finsupp.lmapDomain M R ⇑(π ^ z)`. -/
theorem val_lmapDomainUnitsHom_zpow (π : _root_.Equiv.Perm α) (z : ℤ) :
    ((lmapDomainUnitsHom R M α π ^ z : (Module.End R (α →₀ M))ˣ) : Module.End R (α →₀ M)) =
      Finsupp.lmapDomain M R ⇑(π ^ z) := by rw [← map_zpow, val_lmapDomainUnitsHom]

/-- Over a nontrivial `R`-module `M`, `PaperLib.Equiv.Perm.lmapDomainEndHom R M α` is
injective. -/
theorem lmapDomainEndHom_injective [Nontrivial M] :
    Function.Injective (lmapDomainEndHom R M α) := by
  classical
  intro π₁ π₂ h
  obtain ⟨m, hm⟩ := exists_ne (0 : M)
  ext a
  have ha : (lmapDomainEndHom R M α π₁) (Finsupp.single a m) (π₁ a) =
      (lmapDomainEndHom R M α π₂) (Finsupp.single a m) (π₁ a) := by rw [h]
  simp only [lmapDomainEndHom_apply, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single,
    Finsupp.single_eq_same] at ha
  by_contra hne
  rw [Finsupp.single_eq_of_ne hne] at ha
  exact hm ha

/-- Over a nontrivial `R`-module `M`, `PaperLib.Equiv.Perm.lmapDomainUnitsHom R M α` is
injective. -/
theorem lmapDomainUnitsHom_injective [Nontrivial M] :
    Function.Injective (lmapDomainUnitsHom R M α) := fun _ _ h ↦
  lmapDomainEndHom_injective (R := R) (M := M) (congrArg Units.val h)

end Semiring

end Equiv.Perm

namespace LinearMap

section Semilinear

variable {R S ι κ : Type*} [Semiring R] [Semiring S] {σ : R →+* S}

/-- The `(i, j)` matrix coefficient `f (Finsupp.single i 1) j` of
`f : (ι →₀ R) →ₛₗ[σ] (κ →₀ S)`. -/
noncomputable def finsuppMatrixCoeff (f : (ι →₀ R) →ₛₗ[σ] (κ →₀ S)) (i : ι) (j : κ) : S :=
  f (Finsupp.single i 1) j

/-- Evaluation of `PaperLib.LinearMap.finsuppMatrixCoeff` at `(i, j)`. -/
theorem finsuppMatrixCoeff_apply (f : (ι →₀ R) →ₛₗ[σ] (κ →₀ S)) (i : ι) (j : κ) :
    finsuppMatrixCoeff f i j = f (Finsupp.single i 1) j := by rfl

/-- Every matrix coefficient of the zero semilinear map vanishes. -/
@[simp, grind =]
theorem finsuppMatrixCoeff_zero (i : ι) (j : κ) :
    finsuppMatrixCoeff (0 : (ι →₀ R) →ₛₗ[σ] (κ →₀ S)) i j = 0 := by simp [finsuppMatrixCoeff]

/-- Matrix coefficients are additive in the semilinear map. -/
@[simp, grind =]
theorem finsuppMatrixCoeff_add (f g : (ι →₀ R) →ₛₗ[σ] (κ →₀ S)) (i : ι) (j : κ) :
    finsuppMatrixCoeff (f + g) i j = finsuppMatrixCoeff f i j + finsuppMatrixCoeff g i j := by
  simp [finsuppMatrixCoeff]

/-- Coordinate expansion `(f z) j = z.sum fun i a ↦ σ a * finsuppMatrixCoeff f i j`. -/
theorem apply_apply_eq_finsuppSum_finsuppMatrixCoeff
    (f : (ι →₀ R) →ₛₗ[σ] (κ →₀ S)) (z : ι →₀ R) (j : κ) :
    f z j = z.sum fun i a ↦ σ a * finsuppMatrixCoeff f i j :=
  f.apply_apply_eq_finsuppSum_mul z j

/-- Two `σ`-semilinear maps `(ι →₀ R) →ₛₗ[σ] (κ →₀ S)` are equal when their matrix coefficients
agree for every `(i, j)`. -/
theorem ext_finsuppMatrixCoeff {f g : (ι →₀ R) →ₛₗ[σ] (κ →₀ S)}
    (h : ∀ i j, finsuppMatrixCoeff f i j = finsuppMatrixCoeff g i j) : f = g := by
  refine _root_.LinearMap.ext fun z ↦ Finsupp.ext fun j ↦ ?_
  rw [apply_apply_eq_finsuppSum_finsuppMatrixCoeff f,
    apply_apply_eq_finsuppSum_finsuppMatrixCoeff g]
  simp_rw [h]

/-- Equality of `σ`-semilinear maps between free `Finsupp` modules is equivalent to pointwise
equality of their matrix coefficients. -/
theorem ext_finsuppMatrixCoeff_iff {f g : (ι →₀ R) →ₛₗ[σ] (κ →₀ S)} :
    f = g ↔ ∀ i j, finsuppMatrixCoeff f i j = finsuppMatrixCoeff g i j :=
  ⟨by rintro rfl _ _; rfl, ext_finsuppMatrixCoeff⟩

end Semilinear

section RingAndSMul

/-- Negating a semilinear map negates its matrix coefficients. -/
@[simp, grind =]
theorem finsuppMatrixCoeff_neg {R S ι κ : Type*} [Ring R] [Ring S] {σ : R →+* S}
    (f : (ι →₀ R) →ₛₗ[σ] (κ →₀ S)) (i : ι) (j : κ) :
    finsuppMatrixCoeff (-f) i j = -finsuppMatrixCoeff f i j := by simp [finsuppMatrixCoeff]

/-- Matrix coefficients preserve subtraction of semilinear maps. -/
@[simp, grind =]
theorem finsuppMatrixCoeff_sub {R S ι κ : Type*} [Ring R] [Ring S] {σ : R →+* S}
    (f g : (ι →₀ R) →ₛₗ[σ] (κ →₀ S)) (i : ι) (j : κ) :
    finsuppMatrixCoeff (f - g) i j = finsuppMatrixCoeff f i j - finsuppMatrixCoeff g i j := by
  simp [finsuppMatrixCoeff]

/-- Scaling a semilinear map by `c : S` multiplies its matrix coefficients by `c`. -/
@[simp, grind =]
theorem finsuppMatrixCoeff_smul {R S ι κ : Type*} [Semiring R] [CommSemiring S]
    {σ : R →+* S} (c : S) (f : (ι →₀ R) →ₛₗ[σ] (κ →₀ S)) (i : ι) (j : κ) :
    finsuppMatrixCoeff (c • f) i j = c * finsuppMatrixCoeff f i j := by
  simp [finsuppMatrixCoeff]

end RingAndSMul

section Linear

variable {R ι κ : Type*} [Semiring R]

/-- Diagonal matrix coefficients of `LinearMap.id` on `ι →₀ R` equal `1`. -/
@[simp, grind =]
theorem finsuppMatrixCoeff_id_same (i : ι) :
    finsuppMatrixCoeff (_root_.LinearMap.id : (ι →₀ R) →ₗ[R] (ι →₀ R)) i i = 1 := by
  classical simp [finsuppMatrixCoeff]

/-- Off-diagonal matrix coefficients of `LinearMap.id` on `ι →₀ R` vanish. -/
theorem finsuppMatrixCoeff_id_of_ne {i j : ι} (h : i ≠ j) :
    finsuppMatrixCoeff (_root_.LinearMap.id : (ι →₀ R) →ₗ[R] (ι →₀ R)) i j = 0 :=
  Finsupp.single_eq_of_ne' h

/-- Matrix coefficient of `Finsupp.lmapDomain R R u` along `j = u i` equals `1`. -/
@[simp, grind =]
theorem finsuppMatrixCoeff_lmapDomain_same (u : ι → κ) (i : ι) :
    finsuppMatrixCoeff (Finsupp.lmapDomain R R u) i (u i) = 1 := by
  classical simp [finsuppMatrixCoeff]

/-- Matrix coefficient of `Finsupp.lmapDomain R R u` off the graph `u i ≠ j` vanishes. -/
theorem finsuppMatrixCoeff_lmapDomain_of_ne {u : ι → κ} {i : ι} {j : κ} (h : u i ≠ j) :
    finsuppMatrixCoeff (Finsupp.lmapDomain R R u) i j = 0 := by
  rw [finsuppMatrixCoeff_apply, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]
  exact Finsupp.single_eq_of_ne' h

end Linear

section Composition

variable {R₁ R₂ R₃ ι κ μ : Type*} [Semiring R₁] [Semiring R₂] [Semiring R₃]
  {σ₁₂ : R₁ →+* R₂} {σ₂₃ : R₂ →+* R₃} {σ₁₃ : R₁ →+* R₃} [RingHomCompTriple σ₁₂ σ₂₃ σ₁₃]

/-- **Matrix-coefficient composition** for semilinear maps between free `Finsupp` modules. -/
theorem finsuppMatrixCoeff_comp
    (g : (κ →₀ R₂) →ₛₗ[σ₂₃] (μ →₀ R₃)) (f : (ι →₀ R₁) →ₛₗ[σ₁₂] (κ →₀ R₂)) (i : ι) (m : μ) :
    finsuppMatrixCoeff (g.comp f) i m =
      (f (Finsupp.single i 1)).sum fun k r ↦ σ₂₃ r * finsuppMatrixCoeff g k m := by
  rw [finsuppMatrixCoeff_apply, _root_.LinearMap.comp_apply,
    apply_apply_eq_finsuppSum_finsuppMatrixCoeff g]

/-- Finite-index matrix-coefficient composition over a `Fintype` intermediate index `κ`. -/
theorem finsuppMatrixCoeff_comp_fintype [Fintype κ]
    (g : (κ →₀ R₂) →ₛₗ[σ₂₃] (μ →₀ R₃)) (f : (ι →₀ R₁) →ₛₗ[σ₁₂] (κ →₀ R₂)) (i : ι) (m : μ) :
    finsuppMatrixCoeff (g.comp f) i m =
      ∑ k : κ, σ₂₃ (finsuppMatrixCoeff f i k) * finsuppMatrixCoeff g k m := by
  rw [finsuppMatrixCoeff_comp, Finsupp.sum_fintype]
  · rfl
  · intro k; simp

end Composition

end LinearMap

namespace Finsupp

section Module

variable (R M : Type*) [CommSemiring R] [AddCommMonoid M] [Module R M]

/-- The diagonal `R`-linear endomorphism of `α →₀ M` multiplying coordinate `a` by `d a`. -/
noncomputable def diagonalEnd {α : Type*} (d : α → R) : Module.End R (α →₀ M) :=
  _root_.Finsupp.lsum R fun a : α ↦ d a • (_root_.Finsupp.lsingle a : M →ₗ[R] α →₀ M)

/-- `PaperLib.Finsupp.diagonalEnd R M d` scales `Finsupp.single a m` by `d a`. -/
@[simp, grind =]
theorem diagonalEnd_single {α : Type*} (d : α → R) (a : α) (m : M) :
    diagonalEnd R M d (_root_.Finsupp.single a m) = _root_.Finsupp.single a (d a • m) := by
  simp [diagonalEnd]

/-- Coordinate evaluation of `PaperLib.Finsupp.diagonalEnd R M d`:
`(diagonalEnd d f) a = d a • f a`. -/
@[simp, grind =]
theorem diagonalEnd_apply {α : Type*} (d : α → R) (f : α →₀ M) (a : α) :
    diagonalEnd R M d f a = d a • f a := by
  classical
  induction f using _root_.Finsupp.induction_linear with
  | zero => simp
  | add f₁ f₂ h₁ h₂ => simp [h₁, h₂, smul_add]
  | single b m =>
    rw [diagonalEnd_single]
    by_cases h : b = a
    · subst a; simp
    · rw [_root_.Finsupp.single_eq_of_ne' h, _root_.Finsupp.single_eq_of_ne' h, smul_zero]

/-- `PaperLib.Finsupp.diagonalEnd R M` maps the zero profile `0` to the zero endomorphism. -/
@[simp, grind =]
theorem diagonalEnd_zero {α : Type*} : diagonalEnd R M (0 : α → R) = 0 := by
  ext f a; simp

/-- `PaperLib.Finsupp.diagonalEnd R M` maps the constant `1` profile to the identity
endomorphism `1`. -/
@[simp, grind =]
theorem diagonalEnd_one {α : Type*} : diagonalEnd R M (1 : α → R) = 1 := by
  ext f a; simp

/-- `PaperLib.Finsupp.diagonalEnd` preserves pointwise addition of scalar profiles. -/
theorem diagonalEnd_add {α : Type*} (d₁ d₂ : α → R) :
    diagonalEnd R M (d₁ + d₂) = diagonalEnd R M d₁ + diagonalEnd R M d₂ := by
  ext f a; simp [add_smul]

/-- `PaperLib.Finsupp.diagonalEnd` sends pointwise products of profiles to operator products. -/
theorem diagonalEnd_mul {α : Type*} (d₁ d₂ : α → R) :
    diagonalEnd R M (d₁ * d₂) = diagonalEnd R M d₁ * diagonalEnd R M d₂ := by
  ext f a; simp [mul_smul]

/-- `PaperLib.Finsupp.diagonalEnd` is `R`-linear in the scalar profile `d`. -/
theorem diagonalEnd_smul {α : Type*} (r : R) (d : α → R) :
    diagonalEnd R M (r • d) = r • diagonalEnd R M d := by ext f a; simp [mul_smul]

/-- Bundled `R`-algebra homomorphism `(α → R) →ₐ[R] Module.End R (α →₀ M)` embedding scalar
profiles as diagonal endomorphisms of `α →₀ M`. -/
noncomputable def diagonalEndAlgHom (α : Type*) : (α → R) →ₐ[R] Module.End R (α →₀ M) where
  toFun := diagonalEnd R M
  map_one' := diagonalEnd_one R M
  map_mul' := diagonalEnd_mul R M
  map_zero' := diagonalEnd_zero R M
  map_add' := diagonalEnd_add R M
  commutes' r := by ext f a; simp [Algebra.algebraMap_eq_smul_one]

/-- Evaluating `PaperLib.Finsupp.diagonalEndAlgHom R M α` at `d` yields
`PaperLib.Finsupp.diagonalEnd R M d`. -/
@[simp, grind =]
theorem diagonalEndAlgHom_apply (α : Type*) (d : α → R) :
    diagonalEndAlgHom R M α d = diagonalEnd R M d := by rfl

/-- Powers of `PaperLib.Finsupp.diagonalEnd R M d` act by `d ^ m`. -/
theorem diagonalEnd_pow {α : Type*} (d : α → R) (m : ℕ) :
    diagonalEnd R M d ^ m = diagonalEnd R M (d ^ m) :=
  (map_pow (diagonalEndAlgHom R M α) d m).symm

/-- Any two diagonal endomorphisms of `α →₀ M` commute. -/
theorem commute_diagonalEnd {α : Type*} (d₁ d₂ : α → R) :
    Commute (diagonalEnd R M d₁) (diagonalEnd R M d₂) := by
  rw [Commute, SemiconjBy, ← diagonalEnd_mul, ← diagonalEnd_mul, mul_comm]

/-- Intertwining identity `diagonalEnd d ∘ₗ lmapDomain g = lmapDomain g ∘ₗ diagonalEnd (d ∘ g)`. -/
theorem diagonalEnd_comp_lmapDomain {α β : Type*} (d : β → R) (g : α → β) :
    (diagonalEnd R M d).comp (_root_.Finsupp.lmapDomain M R g) =
      (_root_.Finsupp.lmapDomain M R g).comp (diagonalEnd R M (d ∘ g)) := by
  refine _root_.Finsupp.lhom_ext' fun a ↦ _root_.LinearMap.ext fun m ↦ ?_; simp

/-- Conjugating `PaperLib.Finsupp.diagonalEnd R M d` along `Finsupp.domLCongr e` pulls `d` back
along `e : α ≃ β`. -/
theorem domLCongr_symm_conj_diagonalEnd {α β : Type*} (e : α ≃ β) (d : β → R) :
    (_root_.Finsupp.domLCongr e : (α →₀ M) ≃ₗ[R] (β →₀ M)).symm.conj (diagonalEnd R M d) =
      diagonalEnd R M (d ∘ e) := by
  refine _root_.Finsupp.lhom_ext' fun a ↦ _root_.LinearMap.ext fun m ↦ ?_; simp

/-- Pushing `PaperLib.Finsupp.diagonalEnd R M (d ∘ e)` forward along `Finsupp.domLCongr e` yields
`PaperLib.Finsupp.diagonalEnd R M d`. -/
theorem domLCongr_conj_diagonalEnd_comp {α β : Type*} (e : α ≃ β) (d : β → R) :
    (_root_.Finsupp.domLCongr e : (α →₀ M) ≃ₗ[R] (β →₀ M)).conj (diagonalEnd R M (d ∘ e)) =
      diagonalEnd R M d := by
  refine _root_.Finsupp.lhom_ext' fun b ↦ _root_.LinearMap.ext fun m ↦ ?_
  simp [LinearEquiv.conj_apply]

end Module

section ScalarRing

variable {R α : Type*} [CommSemiring R]

/-- `PaperLib.Finsupp.diagonalEnd R R d` is a unit in `Module.End R (α →₀ R)` if and only if
every `d a` is a unit in `R`. -/
theorem isUnit_diagonalEnd_iff (d : α → R) :
    IsUnit (diagonalEnd R R d) ↔ ∀ a : α, IsUnit (d a) := by
  constructor
  · rintro ⟨u, hu⟩ a
    have hmul : (diagonalEnd R R d * ↑u⁻¹) (_root_.Finsupp.single a 1) a = 1 := by
      classical rw [← hu, u.mul_inv]; simp
    simp only [mul_apply_eq_comp, diagonalEnd_apply, smul_eq_mul] at hmul
    exact IsUnit.of_mul_eq_one
      ((↑u⁻¹ : Module.End R (α →₀ R)) (_root_.Finsupp.single a 1) a) hmul
  · intro hd
    choose g hg using fun a ↦ (hd a).exists_right_inv
    rw [← diagonalEndAlgHom_apply]
    exact (IsUnit.of_mul_eq_one g (funext hg)).map (diagonalEndAlgHom R R α)

/-- Over a finite index type `α`,
`LinearMap.trace R (α →₀ R) (diagonalEnd R R d) = ∑ a, d a`. -/
theorem trace_diagonalEnd [Fintype α] (d : α → R) :
    _root_.LinearMap.trace R (α →₀ R) (diagonalEnd R R d) = ∑ a : α, d a := by
  classical
  rw [_root_.LinearMap.trace_eq_matrix_trace R
    (_root_.Finsupp.basisSingleOne (ι := α) (R := R)), Matrix.trace]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  simp [Matrix.diag_apply, _root_.LinearMap.toMatrix_apply]

end ScalarRing

end Finsupp

namespace LinearMap

section ScalarRingMatrixCoeff

variable {R α : Type*} [CommSemiring R]

/-- Diagonal matrix coefficient `(a, a)` of `PaperLib.Finsupp.diagonalEnd R R d` equals `d a`. -/
@[simp, grind =]
theorem finsuppMatrixCoeff_diagonalEnd_same (d : α → R) (a : α) :
    finsuppMatrixCoeff (Finsupp.diagonalEnd R R d) a a = d a := by
  classical simp [finsuppMatrixCoeff]

/-- Off-diagonal matrix coefficients of `PaperLib.Finsupp.diagonalEnd R R d` vanish. -/
theorem finsuppMatrixCoeff_diagonalEnd_of_ne (d : α → R) {a b : α} (h : a ≠ b) :
    finsuppMatrixCoeff (Finsupp.diagonalEnd R R d) a b = 0 := by
  rw [finsuppMatrixCoeff_apply, Finsupp.diagonalEnd_single, smul_eq_mul, mul_one]
  exact _root_.Finsupp.single_eq_of_ne' h

end ScalarRingMatrixCoeff

end LinearMap

section MonoidHom

variable (R ι : Type*) [CommSemiring R] (n : ℕ)

/-- Monoid homomorphism `(ι → R) →* Module.End R ((Fin n → ι) →₀ R)` sending `p` to
`TauCeti.productDensity (n := n) p`. -/
noncomputable def productDensityMonoidHom : (ι → R) →* Module.End R ((Fin n → ι) →₀ R) where
  toFun := TauCeti.productDensity
  map_one' := TauCeti.productDensity_one
  map_mul' p q := (TauCeti.productDensity_mul p q).symm

/-- Evaluating `PaperLib.productDensityMonoidHom R ι n` at `p` yields
`TauCeti.productDensity (n := n) p`. -/
@[simp, grind =]
theorem productDensityMonoidHom_apply (p : ι → R) :
    productDensityMonoidHom R ι n p = TauCeti.productDensity (n := n) p := by rfl

end MonoidHom

section CommSemiring

variable {R ι κ : Type*} [CommSemiring R] {n : ℕ}

/-- `TauCeti.productDensity p` equals `PaperLib.Finsupp.diagonalEnd R R (fun w ↦ ∏ i, p (w i))`. -/
theorem productDensity_eq_diagonalEnd (p : ι → R) :
    TauCeti.productDensity (n := n) p =
      Finsupp.diagonalEnd R R (fun w : Fin n → ι ↦ ∏ i, p (w i)) := by
  refine _root_.LinearMap.ext fun v ↦ _root_.Finsupp.ext fun w ↦ ?_; simp

/-- Iterating `TauCeti.productDensity p` raises the weights `p` to the `m`-th power. -/
theorem productDensity_pow (p : ι → R) (m : ℕ) :
    TauCeti.productDensity (n := n) p ^ m = TauCeti.productDensity (p ^ m) :=
  (map_pow (productDensityMonoidHom R ι n) p m).symm

/-- Any two product densities on `(Fin n → ι) →₀ R` commute. -/
theorem commute_productDensity (p q : ι → R) :
    Commute (TauCeti.productDensity (n := n) p) (TauCeti.productDensity q) := by
  rw [Commute, SemiconjBy, TauCeti.productDensity_mul, TauCeti.productDensity_mul, mul_comm]

/-- On the empty-word space `(Fin 0 → ι) →₀ R`, every product density equals `1`. -/
theorem productDensity_zero_length (p : ι → R) :
    TauCeti.productDensity (n := 0) p = 1 := by
  refine _root_.LinearMap.ext fun v ↦ _root_.Finsupp.ext fun w ↦ ?_; simp

/-- Explicit unit in `(Module.End R ((Fin n → ι) →₀ R))ˣ` induced by unit weights
`p : ι → Rˣ`. -/
noncomputable def productDensityUnits (p : ι → Rˣ) :
    (Module.End R ((Fin n → ι) →₀ R))ˣ where
  val := TauCeti.productDensity (fun i ↦ (p i : R))
  inv := TauCeti.productDensity (fun i ↦ (↑(p i)⁻¹ : R))
  val_inv := by
    rw [TauCeti.productDensity_mul]
    have hmul : (fun i ↦ (p i : R)) * (fun i ↦ (↑(p i)⁻¹ : R)) = 1 := by ext i; simp
    rw [hmul, TauCeti.productDensity_one]
  inv_val := by
    rw [TauCeti.productDensity_mul]
    have hmul : (fun i ↦ (↑(p i)⁻¹ : R)) * (fun i ↦ (p i : R)) = 1 := by ext i; simp
    rw [hmul, TauCeti.productDensity_one]

/-- The underlying endomorphism of `PaperLib.productDensityUnits p` is
`TauCeti.productDensity (fun i ↦ (p i : R))`. -/
@[simp, grind =]
theorem val_productDensityUnits (p : ι → Rˣ) :
    (productDensityUnits (n := n) p : Module.End R ((Fin n → ι) →₀ R)) =
      TauCeti.productDensity (fun i ↦ (p i : R)) := by rfl

/-- The underlying endomorphism of `(PaperLib.productDensityUnits p)⁻¹` is
`TauCeti.productDensity (fun i ↦ (↑(p i)⁻¹ : R))`. -/
@[simp, grind =]
theorem val_inv_productDensityUnits (p : ι → Rˣ) :
    (↑(productDensityUnits (n := n) p)⁻¹ : Module.End R ((Fin n → ι) →₀ R)) =
      TauCeti.productDensity (fun i ↦ (↑(p i)⁻¹ : R)) := by rfl

/-- Integer powers of `PaperLib.productDensityUnits p` act via `p i ^ z`. -/
theorem val_productDensityUnits_zpow (p : ι → Rˣ) (z : ℤ) :
    ((productDensityUnits (n := n) p ^ z : (Module.End R ((Fin n → ι) →₀ R))ˣ) :
        Module.End R ((Fin n → ι) →₀ R)) =
      TauCeti.productDensity (fun i ↦ ((p i ^ z : Rˣ) : R)) := by
  let φ : (ι → Rˣ) →* (Module.End R ((Fin n → ι) →₀ R))ˣ :=
    { toFun := productDensityUnits
      map_one' := by ext : 1; exact TauCeti.productDensity_one (R := R) (ι := ι) (n := n)
      map_mul' p₁ p₂ := by
        ext : 1
        exact (TauCeti.productDensity_mul (n := n)
          (fun i ↦ (p₁ i : R)) (fun i ↦ (p₂ i : R))).symm }
  change ((φ p ^ z : (Module.End R ((Fin n → ι) →₀ R))ˣ) :
    Module.End R ((Fin n → ι) →₀ R)) = _
  rw [← map_zpow]; rfl

/-- If every weight `p i` is a unit, then `TauCeti.productDensity (n := n) p` is a unit for
all `n`. -/
theorem isUnit_productDensity_of_forall_isUnit {p : ι → R} (hp : ∀ i : ι, IsUnit (p i)) :
    IsUnit (TauCeti.productDensity (n := n) p) := by
  rw [productDensity_eq_diagonalEnd, Finsupp.isUnit_diagonalEnd_iff]
  exact fun w ↦ IsUnit.prod_univ_iff.mpr fun k ↦ hp (w k)

/-- **Sharp invertibility criterion**: for `0 < n`, `TauCeti.productDensity (n := n) p` is a unit
if and only if every letter weight `p i` is a unit in `R`. -/
theorem isUnit_productDensity_iff {p : ι → R} (hn : 0 < n) :
    IsUnit (TauCeti.productDensity (n := n) p) ↔ ∀ i : ι, IsUnit (p i) := by
  refine ⟨fun hu i ↦ ?_, isUnit_productDensity_of_forall_isUnit⟩
  rw [productDensity_eq_diagonalEnd, Finsupp.isUnit_diagonalEnd_iff] at hu
  have hconst := hu (fun _ : Fin n ↦ i)
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at hconst
  exact (isUnit_pow_iff hn.ne').mp hconst

/-- **Position-permutation equivariance**: `TauCeti.productDensity p` commutes with permuting word
positions via any `τ : Equiv.Perm (Fin n)`. -/
theorem commute_productDensity_lmapDomain_comp_perm (p : ι → R) (τ : _root_.Equiv.Perm (Fin n)) :
    Commute (TauCeti.productDensity (n := n) p)
      (_root_.Finsupp.lmapDomain R R (fun w : Fin n → ι ↦ w ∘ τ)) := by
  rw [Commute, SemiconjBy, Module.End.mul_eq_comp, Module.End.mul_eq_comp,
    productDensity_eq_diagonalEnd, Finsupp.diagonalEnd_comp_lmapDomain]
  congr 2; ext w
  exact _root_.Equiv.prod_comp τ fun k ↦ p (w k)

/-- **Alphabet bijection covariance**: conjugating `TauCeti.productDensity (n := n) p` along the
word-space equivalence induced by `e : ι ≃ κ` yields `TauCeti.productDensity (n := n) (p ∘ e)`. -/
theorem domLCongr_arrowCongr_symm_conj_productDensity (e : ι ≃ κ) (p : κ → R) :
    (_root_.Finsupp.domLCongr (_root_.Equiv.arrowCongr (_root_.Equiv.refl (Fin n)) e) :
        ((Fin n → ι) →₀ R) ≃ₗ[R] ((Fin n → κ) →₀ R)).symm.conj
      (TauCeti.productDensity (n := n) p) = TauCeti.productDensity (n := n) (p ∘ e) := by
  rw [productDensity_eq_diagonalEnd p, productDensity_eq_diagonalEnd (p ∘ e),
    Finsupp.domLCongr_symm_conj_diagonalEnd]; rfl

/-- Pushing `TauCeti.productDensity (n := n) (p ∘ e)` forward along `e : ι ≃ κ` recovers
`TauCeti.productDensity (n := n) p`. -/
theorem domLCongr_arrowCongr_conj_productDensity_comp (e : ι ≃ κ) (p : κ → R) :
    (_root_.Finsupp.domLCongr (_root_.Equiv.arrowCongr (_root_.Equiv.refl (Fin n)) e) :
        ((Fin n → ι) →₀ R) ≃ₗ[R] ((Fin n → κ) →₀ R)).conj
      (TauCeti.productDensity (n := n) (p ∘ e)) = TauCeti.productDensity (n := n) p := by
  simpa [Function.comp_def] using
    domLCongr_arrowCongr_symm_conj_productDensity (R := R) (n := n) e.symm (p ∘ e)

/-- **Exact tensor-power trace formula**: over any commutative semiring `R` and finite alphabet
`ι`, `LinearMap.trace R ((Fin n → ι) →₀ R) (TauCeti.productDensity (n := n) p) = (∑ i, p i) ^ n`.
-/
theorem trace_productDensity [Fintype ι] (p : ι → R) (n : ℕ) :
    _root_.LinearMap.trace R ((Fin n → ι) →₀ R) (TauCeti.productDensity (n := n) p) =
      (∑ i : ι, p i) ^ n := by
  rw [productDensity_eq_diagonalEnd, Finsupp.trace_diagonalEnd, ← Fintype.sum_pow]

end CommSemiring

section Witnesses

/-- Concrete positive witness on `(Fin 2 → Bool) →₀ ℤ`: `b ↦ cond b 1 (-1)` defines a
non-identity, invertible, traceless product density. -/
private theorem exists_nontrivial_isUnit_productDensity_fin_two_bool_int :
    ∃ p : Bool → ℤ,
      TauCeti.productDensity (n := 2) p ≠ 1 ∧
        IsUnit (TauCeti.productDensity (n := 2) p) ∧
        _root_.LinearMap.trace ℤ ((Fin 2 → Bool) →₀ ℤ)
          (TauCeti.productDensity (n := 2) p) = 0 := by
  refine ⟨fun b ↦ cond b 1 (-1), ?_, ?_, ?_⟩
  · intro h
    let w : Fin 2 → Bool := fun i ↦ i == 0
    have hw :
        TauCeti.productDensity (n := 2) (fun b ↦ cond b (1 : ℤ) (-1))
            (_root_.Finsupp.single w 1) w =
          (1 : Module.End ℤ ((Fin 2 → Bool) →₀ ℤ)) (_root_.Finsupp.single w 1) w := by rw [h]
    simp only [TauCeti.productDensity_apply, one_apply_eq_self, _root_.Finsupp.single_eq_same,
      mul_one, Fin.prod_univ_two, w] at hw
    change (1 : ℤ) * (-1) = 1 at hw; omega
  · rw [isUnit_productDensity_iff (by omega)]
    intro b; cases b <;> simp
  · rw [trace_productDensity]; decide

/-- Concrete negative `IsUnit` witness on `(Fin 2 → Bool) →₀ ℤ`: `b ↦ cond b 2 3` yields a
nonzero product density that is not invertible over `ℤ`. -/
private theorem exists_nonzero_not_isUnit_productDensity_fin_two_bool_int :
    ∃ p : Bool → ℤ,
      TauCeti.productDensity (n := 2) p ≠ 0 ∧ ¬ IsUnit (TauCeti.productDensity (n := 2) p) := by
  refine ⟨fun b ↦ cond b 2 3, ?_, ?_⟩
  · intro h
    let w : Fin 2 → Bool := fun _ ↦ true
    have hw :
        TauCeti.productDensity (n := 2) (fun b ↦ cond b (2 : ℤ) 3)
            (_root_.Finsupp.single w 1) w =
          (0 : Module.End ℤ ((Fin 2 → Bool) →₀ ℤ)) (_root_.Finsupp.single w 1) w := by rw [h]
    simp only [TauCeti.productDensity_apply, _root_.LinearMap.zero_apply, _root_.Finsupp.coe_zero,
      Pi.zero_apply, _root_.Finsupp.single_eq_same, mul_one, Fin.prod_univ_two, w,
      Bool.cond_true] at hw
    omega
  · rw [isUnit_productDensity_iff (by omega)]
    intro hall
    have h2 : IsUnit (2 : ℤ) := hall true
    rw [Int.isUnit_iff] at h2; omega

/-- Concrete trace evaluation on `(Fin 2 → Bool) →₀ ℤ`: for weights `2` and `3`, the product
density on length-`2` words has trace `(2 + 3)^2 = 25`. -/
private theorem trace_productDensity_two_three_fin_two_bool :
    _root_.LinearMap.trace ℤ ((Fin 2 → Bool) →₀ ℤ)
      (TauCeti.productDensity (n := 2) (fun b : Bool ↦ cond b (2 : ℤ) 3)) = 25 := by
  rw [trace_productDensity]; decide

/-- Sharpness witness for `0 < n` in `PaperLib.isUnit_productDensity_iff`: at `n = 0`,
`TauCeti.productDensity (n := 0) p = 1` is a unit over `ℤ` even when no weight `p b` is a unit. -/
private theorem exists_isUnit_productDensity_zero_length_not_forall_isUnit :
    ∃ p : Bool → ℤ,
      IsUnit (TauCeti.productDensity (n := 0) p) ∧ ¬ ∀ b : Bool, IsUnit (p b) :=
  ⟨fun _ ↦ 0, by rw [productDensity_zero_length]; exact isUnit_one,
    fun hall ↦ not_isUnit_zero (hall true)⟩

/-- Concrete non-commutativity witness on `(Fin 2 → Bool) →₀ ℤ`: alphabet negation does not
commute with `TauCeti.productDensity (n := 2) (fun b ↦ cond b 2 3)`. -/
private theorem exists_not_commute_productDensity_lmapDomain_fin_two_bool_int :
    ∃ (p : Bool → ℤ) (π : _root_.Equiv.Perm (Fin 2 → Bool)),
      ¬ Commute (TauCeti.productDensity (n := 2) p) (_root_.Finsupp.lmapDomain ℤ ℤ π) := by
  let flip : _root_.Equiv.Perm Bool :=
    { toFun := Bool.not, invFun := Bool.not, left_inv := Bool.not_not, right_inv := Bool.not_not }
  let π : _root_.Equiv.Perm (Fin 2 → Bool) :=
    _root_.Equiv.arrowCongr (_root_.Equiv.refl (Fin 2)) flip
  refine ⟨fun b ↦ cond b 2 3, π, fun hcomm ↦ ?_⟩
  let w₀ : Fin 2 → Bool := fun _ ↦ true
  let w₁ : Fin 2 → Bool := fun _ ↦ false
  have heval :
      (TauCeti.productDensity (n := 2) (fun b ↦ cond b (2 : ℤ) 3) *
          _root_.Finsupp.lmapDomain ℤ ℤ π) (_root_.Finsupp.single w₀ 1) w₁ =
      (_root_.Finsupp.lmapDomain ℤ ℤ π *
          TauCeti.productDensity (n := 2) (fun b ↦ cond b (2 : ℤ) 3))
        (_root_.Finsupp.single w₀ 1) w₁ := by rw [hcomm.eq]
  have hw₀₁ : π w₀ = w₁ := by ext i; rfl
  simp only [mul_apply_eq_comp, _root_.Finsupp.lmapDomain_apply, _root_.Finsupp.mapDomain_single,
    TauCeti.productDensity_single_one, hw₀₁, _root_.Finsupp.smul_single, smul_eq_mul, mul_one,
    _root_.Finsupp.single_eq_same, Fin.prod_univ_two, w₀, w₁, Bool.cond_true,
    Bool.cond_false] at heval
  omega

end Witnesses

end PaperLib
