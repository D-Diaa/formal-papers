/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Trace

import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.LinearAlgebra.Lagrange

/-!
# Unitary Regular Representations, Equivariant Polar Unitarization, and Orthonormal Orbit Bases

For a finite group `G` and a finite-dimensional complex Hilbert space `V` carrying a unitary
representation `ρ : G →* (V ≃ₗᵢ[ℂ] V)`, this module develops the theory of orthonormal `G`-orbit
bases and equivariant polar unitarization, proved unconditionally under standard Lean axioms:

1. **Unitary left-regular representation (`Representation.regularUnitary`)**: the canonical unitary
   action `(regularUnitary G g f) x = f (g⁻¹ * x)` on `EuclideanSpace ℂ G`, its permutation action
   on the standard orthonormal basis `EuclideanSpace.single`, and its character formula
   `unitaryCharacter (regularUnitary G) g = if g = 1 then |G| else 0`.
2. **Equivariant polar unitarization (`Representation.LinearEquivRep.toUnitaryEquiv`)**: any
   `G`-equivariant `ℂ`-linear isomorphism `T : V₁ ≃ₗ[ℂ] V₂` between finite-dimensional unitary
   `G`-representations induces a `G`-equivariant unitary isomorphism `V₁ ≃ₗᵢ[ℂ] V₂` via the
   Lagrange-interpolated positive inverse square root `(T† T)^{-1/2}`.
3. **Orthonormal orbit basis characterization**: `V` admits a vector `v` whose `G`-orbit
   `g ↦ ρ g v` forms an `OrthonormalBasis G ℂ V` (`Representation.HasOrthonormalOrbitBasis ρ`) if
   and only if `ρ` is unitarily equivalent — equivalently, `G`-equivariantly `ℂ`-linearly
   isomorphic — to `Representation.regularUnitary G`.
4. **Sharpness on `Multiplicative (ZMod 2)`**: the two-dimensional unitary regular representation
   admits an orthonormal orbit basis, whereas the two-dimensional trivial representation has equal
   dimension `2` yet fails `HasOrthonormalOrbitBasis` by character nonvanishing at the generator.

## Main definitions

* `Representation.regularUnitary`: canonical unitary left-regular representation on
  `EuclideanSpace ℂ G`.
* `Representation.UnitaryEquiv`: `G`-equivariant `ℂ`-linear isometric isomorphism between unitary
  representations.
* `Representation.LinearEquivRep`: `G`-equivariant `ℂ`-linear isomorphism between unitary
  representations.
* `Representation.unitaryCharacter`: character trace `g ↦ tr(ρ g)` of a unitary representation.
* `Representation.LinearEquivRep.toUnitaryEquiv`: equivariant polar unitarization
  `U = T ∘ (T† T)^{-1/2}` upgrading a linear equivalence to a unitary equivalence.
* `Representation.HasOrthonormalOrbitBasis`: predicate asserting that `ρ` admits an orthonormal
  `G`-orbit basis `g ↦ ρ g v`.
* `Representation.trivialUnitary`: trivial unitary representation of a group on a complex Hilbert
  space.

## Main results

* `Representation.regularUnitary_single`: permutation action on `EuclideanSpace.single`.
* `Representation.unitaryCharacter_one`, `Representation.unitaryCharacter_conj`,
  `Representation.UnitaryEquiv.unitaryCharacter_eq`,
  `Representation.unitaryCharacter_regularUnitary`: basic character identities and the regular
  character formula.
* `Representation.hasOrthonormalOrbitBasis_regularUnitary`,
  `Representation.HasOrthonormalOrbitBasis.finrank_eq_card`,
  `Representation.HasOrthonormalOrbitBasis.unitaryCharacter_eq`,
  `Representation.hasOrthonormalOrbitBasis_iff_nonempty_unitaryEquiv`,
  `Representation.hasOrthonormalOrbitBasis_iff_nonempty_linearEquivRep`: characterization of
  orthonormal `G`-orbit bases via unitary and general-linear equivalence with the regular
  representation.
* `Representation.hasOrthonormalOrbitBasis_regularZModTwo`,
  `Representation.not_hasOrthonormalOrbitBasis_trivialZModTwo`: two-dimensional positive and
  sharpness witnesses on `Multiplicative (ZMod 2)`.

## References

* J.-P. Serre, *Linear Representations of Finite Groups* (1977), Graduate Texts in Mathematics 42,
  Springer-Verlag, New York, doi:10.1007/978-1-4684-9458-7, ISBN 978-0-387-90190-9.
* [W. Fulton and J. Harris, *Representation Theory: A First Course*][fulton2004] (2004), Graduate
  Texts in Mathematics 129, Springer, doi:10.1007/978-1-4612-0979-9, ISBN 0-387-97495-4,
  MR1153249.
* R. A. Horn and C. R. Johnson, *Matrix Analysis* (2nd ed., 2013), Cambridge University Press,
  doi:10.1017/cbo9781139020411, ISBN 978-0-521-54823-6.
* T. Ceccherini-Silberstein, F. Scarabotti, and F. Tolli, *Harmonic Analysis on Finite Groups*
  (2008), Cambridge University Press, doi:10.1017/cbo9780511619823.

## Tags

unitary representation, regular representation, polar decomposition, orthonormal orbit basis,
character
-/

public section

open scoped BigOperators ComplexInnerProductSpace Polynomial

namespace Representation

universe u v w

/-! ### 1. Unitary left-regular representation on `EuclideanSpace ℂ G` -/

section RegularUnitary

variable (G : Type u) [Group G] [Fintype G]

private noncomputable def regularUnitaryLinearIsometry (g : G) :
    EuclideanSpace ℂ G ≃ₗᵢ[ℂ] EuclideanSpace ℂ G where
  toFun f := WithLp.toLp 2 fun x : G ↦ f.ofLp (g⁻¹ * x)
  invFun f := WithLp.toLp 2 fun x : G ↦ f.ofLp (g * x)
  map_add' f₁ f₂ := by
    ext x
    rfl
  map_smul' c f := by
    ext x
    rfl
  left_inv f := by
    ext x
    simp
  right_inv f := by
    ext x
    simp
  norm_map' f := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq,
      EuclideanSpace.norm_sq_eq]
    exact Equiv.sum_comp (Equiv.mulLeft g⁻¹) fun x : G ↦ ‖f.ofLp x‖ ^ 2

/-- The canonical unitary left-regular representation of a finite group `G` on
`EuclideanSpace ℂ G`, acting via `(regularUnitary G g f) x = f (g⁻¹ * x)`. -/
noncomputable def regularUnitary : G →* (EuclideanSpace ℂ G ≃ₗᵢ[ℂ] EuclideanSpace ℂ G) where
  toFun := regularUnitaryLinearIsometry G
  map_one' := by
    ext f x
    simp [regularUnitaryLinearIsometry]
  map_mul' g₁ g₂ := by
    ext f x
    simp [regularUnitaryLinearIsometry, mul_assoc]

/-- Definitional expansion of `Representation.regularUnitary`. -/
theorem regularUnitary_def (g : G) (f : EuclideanSpace ℂ G) :
    regularUnitary G g f = WithLp.toLp 2 (fun x : G ↦ f.ofLp (g⁻¹ * x)) := by
  rfl

/-- Coordinatewise evaluation of `Representation.regularUnitary`. -/
@[simp, grind =]
theorem regularUnitary_apply (g : G) (f : EuclideanSpace ℂ G) (x : G) :
    (regularUnitary G g f).ofLp x = f.ofLp (g⁻¹ * x) := by
  rfl

/-- `regularUnitary G` permutes standard basis vectors by left multiplication. -/
@[simp, grind =]
theorem regularUnitary_single [DecidableEq G] (g x : G) (c : ℂ) :
    regularUnitary G g (EuclideanSpace.single x c) = EuclideanSpace.single (g * x) c := by
  ext y
  rw [regularUnitary_apply]
  change (Pi.single x c : G → ℂ) (g⁻¹ * y) = (Pi.single (g * x) c : G → ℂ) y
  by_cases hy : y = g * x
  · subst hy
    simp
  · have hgy : g⁻¹ * y ≠ x := fun h ↦ hy (by rw [← h, mul_inv_cancel_left])
    rw [Pi.single_eq_of_ne hgy, Pi.single_eq_of_ne hy]

end RegularUnitary

/-! ### 2. Equivariant linear and unitary equivalences and characters -/

section EquivarianceAndCharacters

variable {G : Type u} [Group G]
variable {V₁ : Type v} [NormedAddCommGroup V₁] [InnerProductSpace ℂ V₁]
variable {V₂ : Type w} [NormedAddCommGroup V₂] [InnerProductSpace ℂ V₂]

/-- A `G`-equivariant `ℂ`-linear isometric isomorphism between two unitary `G`-representations. -/
@[ext]
structure UnitaryEquiv (ρ₁ : G →* (V₁ ≃ₗᵢ[ℂ] V₁)) (ρ₂ : G →* (V₂ ≃ₗᵢ[ℂ] V₂)) where
  /-- The underlying linear isometric equivalence `V₁ ≃ₗᵢ[ℂ] V₂`. -/
  toLinearIsometryEquiv : V₁ ≃ₗᵢ[ℂ] V₂
  /-- Intertwining identity `e (ρ₁ g x) = ρ₂ g (e x)` for all `g : G` and `x : V₁`. -/
  map_act : ∀ (g : G) (x : V₁), toLinearIsometryEquiv (ρ₁ g x) = ρ₂ g (toLinearIsometryEquiv x)

/-- A `G`-equivariant `ℂ`-linear isomorphism between two unitary `G`-representations (not assumed
a priori to preserve the inner product). -/
@[ext]
structure LinearEquivRep (ρ₁ : G →* (V₁ ≃ₗᵢ[ℂ] V₁)) (ρ₂ : G →* (V₂ ≃ₗᵢ[ℂ] V₂)) where
  /-- The underlying `ℂ`-linear equivalence `V₁ ≃ₗ[ℂ] V₂`. -/
  toLinearEquiv : V₁ ≃ₗ[ℂ] V₂
  /-- Intertwining identity `T (ρ₁ g x) = ρ₂ g (T x)` for all `g : G` and `x : V₁`. -/
  map_act : ∀ (g : G) (x : V₁), toLinearEquiv (ρ₁ g x) = ρ₂ g (toLinearEquiv x)

/-- Forget the isometric property of a `UnitaryEquiv` to obtain a `LinearEquivRep`. -/
def UnitaryEquiv.toLinearEquivRep {ρ₁ : G →* (V₁ ≃ₗᵢ[ℂ] V₁)} {ρ₂ : G →* (V₂ ≃ₗᵢ[ℂ] V₂)}
    (e : UnitaryEquiv ρ₁ ρ₂) : LinearEquivRep ρ₁ ρ₂ where
  toLinearEquiv := e.toLinearIsometryEquiv.toLinearEquiv
  map_act := e.map_act

/-- Pointwise evaluation of `UnitaryEquiv.toLinearEquivRep`. -/
@[simp]
theorem UnitaryEquiv.toLinearEquivRep_apply {ρ₁ : G →* (V₁ ≃ₗᵢ[ℂ] V₁)}
    {ρ₂ : G →* (V₂ ≃ₗᵢ[ℂ] V₂)} (e : UnitaryEquiv ρ₁ ρ₂) (x : V₁) :
    e.toLinearEquivRep.toLinearEquiv x = e.toLinearIsometryEquiv x := by
  rfl

/-- Symmetry of `UnitaryEquiv`. -/
def UnitaryEquiv.symm {ρ₁ : G →* (V₁ ≃ₗᵢ[ℂ] V₁)} {ρ₂ : G →* (V₂ ≃ₗᵢ[ℂ] V₂)}
    (e : UnitaryEquiv ρ₁ ρ₂) : UnitaryEquiv ρ₂ ρ₁ where
  toLinearIsometryEquiv := e.toLinearIsometryEquiv.symm
  map_act g y := by
    apply e.toLinearIsometryEquiv.injective
    simp [e.map_act]

/-- Reflexivity of `UnitaryEquiv`. -/
def UnitaryEquiv.refl (ρ₁ : G →* (V₁ ≃ₗᵢ[ℂ] V₁)) : UnitaryEquiv ρ₁ ρ₁ where
  toLinearIsometryEquiv := LinearIsometryEquiv.refl ℂ V₁
  map_act _ _ := rfl

/-- Character `g ↦ tr(ρ g)` of a unitary representation `ρ`. -/
noncomputable def unitaryCharacter
    (ρ : G →* (V₁ ≃ₗᵢ[ℂ] V₁)) (g : G) : ℂ :=
  LinearMap.trace ℂ V₁ (ρ g).toLinearEquiv.toLinearMap

/-- Definitional expansion of `Representation.unitaryCharacter`. -/
theorem unitaryCharacter_def
    (ρ : G →* (V₁ ≃ₗᵢ[ℂ] V₁)) (g : G) :
    unitaryCharacter ρ g = LinearMap.trace ℂ V₁ (ρ g).toLinearEquiv.toLinearMap := by
  rfl

/-- Evaluating a unitary character at the identity yields the complex dimension of `V₁`. -/
@[simp, grind =]
theorem unitaryCharacter_one [FiniteDimensional ℂ V₁] (ρ : G →* (V₁ ≃ₗᵢ[ℂ] V₁)) :
    unitaryCharacter ρ 1 = (Module.finrank ℂ V₁ : ℂ) := by
  rw [unitaryCharacter_def, map_one]
  change LinearMap.trace ℂ V₁ LinearMap.id = (Module.finrank ℂ V₁ : ℂ)
  exact LinearMap.trace_id ℂ V₁

/-- The character of a unitary representation is conjugation-invariant. -/
theorem unitaryCharacter_conj
    (ρ : G →* (V₁ ≃ₗᵢ[ℂ] V₁)) (h g : G) :
    unitaryCharacter ρ (h * g * h⁻¹) = unitaryCharacter ρ g := by
  rw [unitaryCharacter_def, unitaryCharacter_def, map_mul, map_mul, map_inv]
  have hmul :
      (ρ h * ρ g * (ρ h)⁻¹).toLinearEquiv.toLinearMap =
        (ρ h).toLinearEquiv.conj (ρ g).toLinearEquiv.toLinearMap := by
    ext x
    simp [LinearEquiv.conj_apply]
  rw [hmul, LinearMap.trace_conj']

/-- Unitarily equivalent representations have identical characters. -/
theorem UnitaryEquiv.unitaryCharacter_eq
    {ρ₁ : G →* (V₁ ≃ₗᵢ[ℂ] V₁)} {ρ₂ : G →* (V₂ ≃ₗᵢ[ℂ] V₂)}
    (e : UnitaryEquiv ρ₁ ρ₂) (g : G) :
    unitaryCharacter ρ₁ g = unitaryCharacter ρ₂ g := by
  rw [unitaryCharacter_def, unitaryCharacter_def]
  have hconj :
      (ρ₂ g).toLinearEquiv.toLinearMap =
        e.toLinearIsometryEquiv.toLinearEquiv.conj (ρ₁ g).toLinearEquiv.toLinearMap := by
    ext y
    simp only [LinearEquiv.conj_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
      LinearIsometryEquiv.coe_toLinearEquiv]
    rw [e.map_act]
    simp
  rw [hconj, LinearMap.trace_conj']

/-- Character formula for `regularUnitary G`: `|G|` at `1` and `0` on nontrivial group elements. -/
theorem unitaryCharacter_regularUnitary [Fintype G] [DecidableEq G] (g : G) :
    unitaryCharacter (regularUnitary G) g = if g = 1 then (Fintype.card G : ℂ) else 0 := by
  rw [unitaryCharacter_def]
  let b : OrthonormalBasis G ℂ (EuclideanSpace ℂ G) := EuclideanSpace.basisFun G ℂ
  rw [LinearMap.trace_eq_matrix_trace ℂ b.toBasis, Matrix.trace]
  simp only [Matrix.diag_apply]
  have hdiag : ∀ x : G,
      LinearMap.toMatrix b.toBasis b.toBasis
          (regularUnitary G g).toLinearEquiv.toLinearMap x x =
        if g = 1 then 1 else 0 := by
    intro x
    have hb : b.toBasis x = EuclideanSpace.single x (1 : ℂ) := by
      simp [b, EuclideanSpace.basisFun_apply]
    rw [LinearMap.toMatrix_apply, hb]
    change (b.toBasis.repr (regularUnitary G g (EuclideanSpace.single x 1))) x = _
    rw [regularUnitary_single]
    have hrepr : b.toBasis.repr (EuclideanSpace.single (g * x) (1 : ℂ)) =
        Finsupp.single (g * x) (1 : ℂ) := by
      rw [← show b.toBasis (g * x) = EuclideanSpace.single (g * x) (1 : ℂ) by
        simp [b, EuclideanSpace.basisFun_apply]]
      exact b.toBasis.repr_self (g * x)
    rw [hrepr, Finsupp.single_apply]
    by_cases hg : g = 1
    · subst hg
      simp
    · have hne : g * x ≠ x := fun h ↦
        hg (mul_right_cancel (b := x) (by rw [h, one_mul]))
      simp [hg, hne]
  simp_rw [hdiag]
  split_ifs with hg <;> simp

end EquivarianceAndCharacters

/-! ### 3. Equivariant polar unitarization via Lagrange polynomial interpolation -/

section PolarUnitarization

variable {G : Type u} [Group G]
variable {V₁ : Type v} [NormedAddCommGroup V₁] [InnerProductSpace ℂ V₁] [FiniteDimensional ℂ V₁]
variable {V₂ : Type w} [NormedAddCommGroup V₂] [InnerProductSpace ℂ V₂] [FiniteDimensional ℂ V₂]

private lemma adjoint_unitary_eq_inv {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [FiniteDimensional ℂ V] (u : V ≃ₗᵢ[ℂ] V) :
    LinearMap.adjoint u.toLinearEquiv.toLinearMap = u.symm.toLinearEquiv.toLinearMap := by
  ext y
  apply ext_inner_left ℂ
  intro x
  rw [LinearMap.adjoint_inner_right]
  calc
    ⟪u.toLinearEquiv x, y⟫ = ⟪u x, u (u.symm y)⟫ := by simp
    _ = ⟪x, u.symm.toLinearEquiv y⟫ := u.inner_map_map x (u.symm y)

private lemma aeval_commute_of_commute {V : Type*} [AddCommGroup V] [Module ℂ V]
    (A U : Module.End ℂ V) (hcomm : A.comp U = U.comp A) (P : ℂ[X]) :
    (Polynomial.aeval A P).comp U = U.comp (Polynomial.aeval A P) := by
  have hAU : Commute A U := hcomm
  induction P using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [map_add, LinearMap.add_comp, LinearMap.comp_add, hp, hq]
  | monomial n c =>
    rw [Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul,
      LinearMap.smul_comp, LinearMap.comp_smul]
    exact congrArg (c • ·) (hAU.pow_left n)

private lemma aeval_apply_of_eq_smul {V : Type*} [AddCommGroup V] [Module ℂ V]
    (A : Module.End ℂ V) (c : ℂ) (v : V) (hv : A v = c • v) (Q : ℂ[X]) :
    Polynomial.aeval A Q v = Polynomial.aeval c Q • v := by
  induction Q using Polynomial.induction_on' with
  | add p q hp hq =>
    simp [map_add, hp, hq, add_smul]
  | monomial k a =>
    rw [Polynomial.aeval_monomial, Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one,
      smul_mul_assoc, one_mul, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul,
      smul_eq_mul, LinearMap.smul_apply, mul_smul]
    congr 1
    induction k with
    | zero => simp
    | succ m ih =>
      rw [pow_succ', Module.End.mul_eq_comp, LinearMap.comp_apply, ih, map_smul, hv, smul_smul,
        pow_succ', mul_comm c]

private lemma adjoint_comp_comm_of_intertwine
    {ρ₁ : G →* (V₁ ≃ₗᵢ[ℂ] V₁)} {ρ₂ : G →* (V₂ ≃ₗᵢ[ℂ] V₂)}
    (T : LinearEquivRep ρ₁ ρ₂) (g : G) :
    ((LinearMap.adjoint T.toLinearEquiv.toLinearMap).comp T.toLinearEquiv.toLinearMap).comp
        (ρ₁ g).toLinearEquiv.toLinearMap =
      (ρ₁ g).toLinearEquiv.toLinearMap.comp
        ((LinearMap.adjoint T.toLinearEquiv.toLinearMap).comp T.toLinearEquiv.toLinearMap) := by
  let L : V₁ →ₗ[ℂ] V₂ := T.toLinearEquiv.toLinearMap
  have hL : L.comp (ρ₁ g⁻¹).toLinearEquiv.toLinearMap =
      (ρ₂ g⁻¹).toLinearEquiv.toLinearMap.comp L := by
    ext x
    exact T.map_act g⁻¹ x
  have hadj := congrArg LinearMap.adjoint hL
  rw [LinearMap.adjoint_comp, LinearMap.adjoint_comp,
    adjoint_unitary_eq_inv (ρ₁ g⁻¹), adjoint_unitary_eq_inv (ρ₂ g⁻¹)] at hadj
  have hinv₁ : (ρ₁ g⁻¹).symm.toLinearEquiv.toLinearMap = (ρ₁ g).toLinearEquiv.toLinearMap := by
    ext x
    change (ρ₁ g⁻¹).symm x = ρ₁ g x
    rw [map_inv]
    rfl
  have hinv₂ : (ρ₂ g⁻¹).symm.toLinearEquiv.toLinearMap = (ρ₂ g).toLinearEquiv.toLinearMap := by
    ext y
    change (ρ₂ g⁻¹).symm y = ρ₂ g y
    rw [map_inv]
    rfl
  rw [hinv₁, hinv₂] at hadj
  ext x
  simp only [LinearMap.comp_apply]
  have hTx : L ((ρ₁ g).toLinearEquiv.toLinearMap x) = (ρ₂ g).toLinearEquiv.toLinearMap (L x) :=
    T.map_act g x
  rw [hTx]
  exact LinearMap.congr_fun hadj.symm (L x)

/-- **Equivariant polar unitarization.** Any `G`-equivariant `ℂ`-linear isomorphism
`T : V₁ ≃ₗ[ℂ] V₂` between finite-dimensional unitary `G`-representations canonically upgrades to a
`G`-equivariant unitary isomorphism `U = T ∘ (T† T)^{-1/2} : V₁ ≃ₗᵢ[ℂ] V₂`. -/
noncomputable def LinearEquivRep.toUnitaryEquiv
    {ρ₁ : G →* (V₁ ≃ₗᵢ[ℂ] V₁)} {ρ₂ : G →* (V₂ ≃ₗᵢ[ℂ] V₂)}
    (T : LinearEquivRep ρ₁ ρ₂) : UnitaryEquiv ρ₁ ρ₂ := by
  classical
  -- Step 1: Form the self-adjoint, `G`-commuting Gram operator `A = T† T`.
  let L : V₁ →ₗ[ℂ] V₂ := T.toLinearEquiv.toLinearMap
  let A : V₁ →ₗ[ℂ] V₁ := (LinearMap.adjoint L).comp L
  have hA_symm : A.IsSymmetric := fun x y ↦ by
    simp only [A, LinearMap.comp_apply, LinearMap.adjoint_inner_left,
      LinearMap.adjoint_inner_right]
  have hA_comm : ∀ g : G,
      A.comp (ρ₁ g).toLinearEquiv.toLinearMap =
        (ρ₁ g).toLinearEquiv.toLinearMap.comp A :=
    adjoint_comp_comm_of_intertwine T
  -- Step 2: Diagonalize `A` and verify strict positivity of every eigenvalue `μ i`.
  let n : ℕ := Module.finrank ℂ V₁
  have hn : Module.finrank ℂ V₁ = n := rfl
  let eBasis : OrthonormalBasis (Fin n) ℂ V₁ := hA_symm.eigenvectorBasis hn
  let μ : Fin n → ℝ := hA_symm.eigenvalues hn
  have hμ_pos : ∀ i : Fin n, 0 < μ i := by
    intro i
    have heig := hA_symm.apply_eigenvectorBasis hn i
    have he1 : ‖eBasis i‖ = 1 := eBasis.orthonormal.1 i
    have hne0 : eBasis i ≠ 0 := by
      intro h0
      rw [h0, norm_zero] at he1
      norm_num at he1
    have hLne : L (eBasis i) ≠ 0 := fun hL0 ↦
      hne0 (T.toLinearEquiv.injective (by simpa [L] using hL0))
    have hinner : ⟪A (eBasis i), eBasis i⟫ = ⟪L (eBasis i), L (eBasis i)⟫ := by
      simp [A, LinearMap.adjoint_inner_left]
    rw [heig, inner_smul_left, RCLike.conj_ofReal, inner_self_eq_norm_sq_to_K, he1,
      inner_self_eq_norm_sq_to_K] at hinner
    have hreal : hA_symm.eigenvalues hn i * 1 ^ 2 = ‖L (eBasis i)‖ ^ 2 := by
      exact_mod_cast hinner
    rw [one_pow, mul_one] at hreal
    change 0 < hA_symm.eigenvalues hn i
    rw [hreal]
    exact sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hLne)
  -- Step 3: Interpolate `S = (T† T)^{-1/2}` as a polynomial `P(A)` commuting with `ρ₁`.
  let specSet : Finset ℂ := Finset.univ.image fun i : Fin n ↦ (μ i : ℂ)
  let invSqrtFun : ℂ → ℂ := fun z ↦ (((Real.sqrt z.re)⁻¹ : ℝ) : ℂ)
  let invSqrtVal : Fin n → ℝ := fun i ↦ (Real.sqrt (μ i))⁻¹
  let P : ℂ[X] := Lagrange.interpolate specSet id invSqrtFun
  let S : Module.End ℂ V₁ := Polynomial.aeval A P
  have hS_comm : ∀ g : G,
      S.comp (ρ₁ g).toLinearEquiv.toLinearMap =
        (ρ₁ g).toLinearEquiv.toLinearMap.comp S :=
    fun g ↦ aeval_commute_of_commute A _ (hA_comm g) P
  have hP_eval : ∀ i : Fin n, Polynomial.aeval (μ i : ℂ) P = (invSqrtVal i : ℂ) := by
    intro i
    have hmem : (μ i : ℂ) ∈ specSet := Finset.mem_image_of_mem _ (Finset.mem_univ i)
    have hinj : Set.InjOn (id : ℂ → ℂ) specSet := fun _ _ _ _ h ↦ h
    have hev := Lagrange.eval_interpolate_at_node invSqrtFun hinj hmem
    rw [show Polynomial.aeval (μ i : ℂ) P = Polynomial.eval (μ i : ℂ) P from
      congrFun (Polynomial.coe_aeval_eq_eval (μ i : ℂ)) P]
    simpa [P, invSqrtFun, invSqrtVal] using hev
  have hS_eig : ∀ i : Fin n, S (eBasis i) = (invSqrtVal i : ℂ) • eBasis i := fun i ↦ by
    have hv : A (eBasis i) = (μ i : ℂ) • eBasis i := by
      rw [hA_symm.apply_eigenvectorBasis hn i, RCLike.ofReal_eq_complex_ofReal]
    simpa [S, hP_eval i] using aeval_apply_of_eq_smul A (μ i : ℂ) (eBasis i) hv P
  -- Step 4: Verify that `Ulin = L ∘ S` preserves inner products on the eigenbasis and all of `V₁`.
  let Ulin : V₁ →ₗ[ℂ] V₂ := L.comp S
  have hU_on_basis : ∀ i j : Fin n, ⟪Ulin (eBasis i), Ulin (eBasis j)⟫ = ⟪eBasis i, eBasis j⟫ := by
    intro i j
    simp only [Ulin, LinearMap.comp_apply, hS_eig, map_smul, inner_smul_left, inner_smul_right,
      Complex.conj_ofReal]
    have hLA : ⟪L (eBasis i), L (eBasis j)⟫ = ⟪A (eBasis i), eBasis j⟫ := by
      simp [A, LinearMap.adjoint_inner_left]
    rw [hLA, hA_symm.apply_eigenvectorBasis hn i, RCLike.ofReal_eq_complex_ofReal,
      inner_smul_left, Complex.conj_ofReal]
    by_cases hij : i = j
    · subst hij
      have hpos : 0 < μ i := hμ_pos i
      have hsq : invSqrtVal i * (invSqrtVal i * μ i) = 1 := by
        dsimp only [invSqrtVal]
        rw [← mul_assoc, ← mul_inv, Real.mul_self_sqrt hpos.le, inv_mul_cancel₀ hpos.ne']
      have hsqC : (invSqrtVal i : ℂ) * ((invSqrtVal i : ℂ) * (μ i : ℂ)) = 1 := by
        exact_mod_cast hsq
      calc
        (invSqrtVal i : ℂ) * ((invSqrtVal i : ℂ) * ((μ i : ℂ) * ⟪eBasis i, eBasis i⟫))
            = ((invSqrtVal i : ℂ) * ((invSqrtVal i : ℂ) * (μ i : ℂ))) *
                ⟪eBasis i, eBasis i⟫ := by ring
        _ = ⟪eBasis i, eBasis i⟫ := by rw [hsqC, one_mul]
    · rw [eBasis.orthonormal.2 hij]
      simp
  have hU_inner : ∀ x y : V₁, ⟪Ulin x, Ulin y⟫ = ⟪x, y⟫ := by
    intro x y
    rw [← eBasis.sum_repr x, ← eBasis.sum_repr y, map_sum, map_sum, sum_inner, sum_inner]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [inner_sum, inner_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [map_smul, map_smul, inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right,
      hU_on_basis i j]
  -- Step 5: Upgrade the isometric linear map `Ulin` to a `G`-equivariant `UnitaryEquiv`.
  let Uiso : V₁ →ₗᵢ[ℂ] V₂ := Ulin.isometryOfInner hU_inner
  have hfinrank : Module.finrank ℂ V₁ = Module.finrank ℂ V₂ :=
    T.toLinearEquiv.finrank_eq
  have hsurj : Function.Surjective Uiso.toLinearMap :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfinrank).mp Uiso.injective
  let Uequiv : V₁ ≃ₗ[ℂ] V₂ := LinearEquiv.ofBijective Uiso.toLinearMap ⟨Uiso.injective, hsurj⟩
  refine
    { toLinearIsometryEquiv :=
        { toLinearEquiv := Uequiv
          norm_map' := fun x ↦ Uiso.norm_map x }
      map_act := fun g x ↦ ?_ }
  change L (S (ρ₁ g x)) = ρ₂ g (L (S x))
  have hSgx : S (ρ₁ g x) = ρ₁ g (S x) := LinearMap.congr_fun (hS_comm g) x
  rw [hSgx]
  exact T.map_act g (S x)

end PolarUnitarization

/-! ### 4. Orthonormal `G`-orbit bases and equivalence with the regular representation -/

section OrbitBasis

variable {G : Type u} [Group G] [Fintype G]
variable {V : Type v} [NormedAddCommGroup V] [InnerProductSpace ℂ V]

/-- A unitary representation `ρ : G →* (V ≃ₗᵢ[ℂ] V)` admits an **orthonormal `G`-orbit basis** if
there exist `b : OrthonormalBasis G ℂ V` and `v : V` such that `b g = ρ g v` for all `g : G`. -/
def HasOrthonormalOrbitBasis (ρ : G →* (V ≃ₗᵢ[ℂ] V)) : Prop :=
  ∃ (b : OrthonormalBasis G ℂ V) (v : V), ∀ g : G, b g = ρ g v

/-- Definitional expansion of `Representation.HasOrthonormalOrbitBasis`. -/
theorem hasOrthonormalOrbitBasis_def (ρ : G →* (V ≃ₗᵢ[ℂ] V)) :
    HasOrthonormalOrbitBasis ρ =
      ∃ (b : OrthonormalBasis G ℂ V) (v : V), ∀ g : G, b g = ρ g v := by
  rfl

/-- Unfolding `Representation.HasOrthonormalOrbitBasis` as an equivalence. -/
theorem hasOrthonormalOrbitBasis_iff {ρ : G →* (V ≃ₗᵢ[ℂ] V)} :
    HasOrthonormalOrbitBasis ρ ↔
      ∃ (b : OrthonormalBasis G ℂ V) (v : V), ∀ g : G, b g = ρ g v := by
  rfl

/-- `regularUnitary G` admits an orthonormal `G`-orbit basis generated by `δ_1`. -/
theorem hasOrthonormalOrbitBasis_regularUnitary :
    HasOrthonormalOrbitBasis (regularUnitary G) := by
  classical
  refine ⟨EuclideanSpace.basisFun G ℂ, EuclideanSpace.single 1 1, fun g ↦ ?_⟩
  rw [EuclideanSpace.basisFun_apply, regularUnitary_single, mul_one]

/-- Any representation admitting an orthonormal `G`-orbit basis has complex dimension `|G|`. -/
theorem HasOrthonormalOrbitBasis.finrank_eq_card
    {ρ : G →* (V ≃ₗᵢ[ℂ] V)} (h : HasOrthonormalOrbitBasis ρ) :
    Module.finrank ℂ V = Fintype.card G := by
  obtain ⟨b, _, _⟩ := h
  exact Module.finrank_eq_card_basis b.toBasis

/-- **Orthonormal orbit basis theorem (unitary form).** A unitary `G`-representation `ρ` admits an
orthonormal `G`-orbit basis if and only if `ρ` is `G`-equivariantly unitarily isomorphic to
`regularUnitary G`. -/
theorem hasOrthonormalOrbitBasis_iff_nonempty_unitaryEquiv
    (ρ : G →* (V ≃ₗᵢ[ℂ] V)) :
    HasOrthonormalOrbitBasis ρ ↔ Nonempty (UnitaryEquiv (regularUnitary G) ρ) := by
  classical
  constructor
  · rintro ⟨b, v, hbv⟩
    refine ⟨{
      toLinearIsometryEquiv := b.repr.symm
      map_act := fun g f ↦ ?_ }⟩
    have hbasis : ∀ x : G,
        b.repr.symm (regularUnitary G g (EuclideanSpace.basisFun G ℂ x)) =
          ρ g (b.repr.symm (EuclideanSpace.basisFun G ℂ x)) := by
      intro x
      rw [EuclideanSpace.basisFun_apply, regularUnitary_single,
        b.repr_symm_single, b.repr_symm_single,
        hbv (g * x), hbv x, map_mul]
      rfl
    rw [← (EuclideanSpace.basisFun G ℂ).sum_repr f]
    simp only [map_sum, map_smul]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [hbasis x]
  · rintro ⟨e⟩
    let b₀ : OrthonormalBasis G ℂ (EuclideanSpace ℂ G) := EuclideanSpace.basisFun G ℂ
    refine ⟨b₀.map e.toLinearIsometryEquiv,
      e.toLinearIsometryEquiv (EuclideanSpace.single 1 1), fun g ↦ ?_⟩
    rw [OrthonormalBasis.map_apply, EuclideanSpace.basisFun_apply, ← e.map_act,
      regularUnitary_single, mul_one]

/-- Character formula for any unitary representation with an orthonormal `G`-orbit basis. -/
theorem HasOrthonormalOrbitBasis.unitaryCharacter_eq [DecidableEq G]
    {ρ : G →* (V ≃ₗᵢ[ℂ] V)} (h : HasOrthonormalOrbitBasis ρ) (g : G) :
    unitaryCharacter ρ g = if g = 1 then (Fintype.card G : ℂ) else 0 := by
  obtain ⟨e⟩ := (hasOrthonormalOrbitBasis_iff_nonempty_unitaryEquiv ρ).mp h
  rw [← e.unitaryCharacter_eq g, unitaryCharacter_regularUnitary]

/-- **Orthonormal orbit basis theorem (general linear form).** A finite-dimensional unitary
`G`-representation `ρ` admits an orthonormal `G`-orbit basis if and only if `ρ` is `G`-equivariantly
`ℂ`-linearly isomorphic to `regularUnitary G`. -/
theorem hasOrthonormalOrbitBasis_iff_nonempty_linearEquivRep [FiniteDimensional ℂ V]
    (ρ : G →* (V ≃ₗᵢ[ℂ] V)) :
    HasOrthonormalOrbitBasis ρ ↔ Nonempty (LinearEquivRep (regularUnitary G) ρ) := by
  rw [hasOrthonormalOrbitBasis_iff_nonempty_unitaryEquiv]
  exact ⟨fun ⟨e⟩ ↦ ⟨e.toLinearEquivRep⟩, fun ⟨T⟩ ↦ ⟨T.toUnitaryEquiv⟩⟩

end OrbitBasis

/-! ### 5. Positive and negative two-dimensional witnesses on `Multiplicative (ZMod 2)` -/

section Witnesses

/-- The trivial unitary representation of a group `G` on any complex Hilbert space `V`. -/
def trivialUnitary (G : Type u) [Group G] (V : Type v) [NormedAddCommGroup V]
    [InnerProductSpace ℂ V] : G →* (V ≃ₗᵢ[ℂ] V) where
  toFun _ := LinearIsometryEquiv.refl ℂ V
  map_one' := rfl
  map_mul' _ _ := rfl

/-- Pointwise evaluation of `Representation.trivialUnitary`. -/
@[simp, grind =]
theorem trivialUnitary_apply {G : Type u} [Group G] {V : Type v} [NormedAddCommGroup V]
    [InnerProductSpace ℂ V] (g : G) (v : V) :
    trivialUnitary G V g v = v := by
  rfl

/-- Concrete positive witness: the 2-dimensional regular unitary representation of
`Multiplicative (ZMod 2)` admits an orthonormal orbit basis. -/
theorem hasOrthonormalOrbitBasis_regularZModTwo :
    HasOrthonormalOrbitBasis (regularUnitary (Multiplicative (ZMod 2))) :=
  hasOrthonormalOrbitBasis_regularUnitary

/-- Concrete sharpness witness: the 2-dimensional trivial unitary representation of
`Multiplicative (ZMod 2)` on `EuclideanSpace ℂ (Fin 2)` has complex dimension `2 = |ZMod 2|`
yet does not admit an orthonormal orbit basis. -/
theorem not_hasOrthonormalOrbitBasis_trivialZModTwo :
    ¬ HasOrthonormalOrbitBasis
        (trivialUnitary (Multiplicative (ZMod 2)) (EuclideanSpace ℂ (Fin 2))) := by
  intro h
  let g : Multiplicative (ZMod 2) := Multiplicative.ofAdd (1 : ZMod 2)
  have hg_ne : g ≠ 1 := by decide
  have hchar := h.unitaryCharacter_eq g
  simp only [hg_ne, ↓reduceIte] at hchar
  have htriv :
      unitaryCharacter
          (trivialUnitary (Multiplicative (ZMod 2)) (EuclideanSpace ℂ (Fin 2))) g = 2 := by
    rw [unitaryCharacter_def]
    change LinearMap.trace ℂ (EuclideanSpace ℂ (Fin 2)) LinearMap.id = 2
    rw [LinearMap.trace_id, finrank_euclideanSpace, Fintype.card_fin]
    norm_num
  rw [htriv] at hchar
  norm_num at hchar

end Witnesses

end Representation
