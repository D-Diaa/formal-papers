module

public import PaperLib.LinearAlgebra.BilinearForm.Adjoint
public import PaperLib.LinearAlgebra.BilinearForm.AnisotropicCore
public import TauCeti.LinearAlgebra.QuadraticForm.BaseChange
public import TauCeti.LinearAlgebra.QuadraticForm.Transvection.Basic

import PaperLib.LinearAlgebra.BilinearForm.Metabolic
import Mathlib.Algebra.Algebra.Rat
import Mathlib.Basic.Real.Basic
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
import Mathlib.LinearAlgebra.QuadraticForm.TensorProduct
import TauCeti.LinearAlgebra.BilinearForm.BaseChange
import TauCeti.LinearAlgebra.BilinearForm.Isometry
import TauCeti.LinearAlgebra.BilinearForm.Isometry.Basic
import TauCeti.LinearAlgebra.QuadraticForm.CartanDieudonne.Basic
import TauCeti.LinearAlgebra.QuadraticForm.Isometry
import TauCeti.LinearAlgebra.QuadraticForm.OrthogonalGroup.Basic
import TauCeti.LinearAlgebra.QuadraticForm.OrthogonalGroup.Polar
import TauCeti.LinearAlgebra.QuadraticForm.Prod
import TauCeti.LinearAlgebra.QuadraticForm.Radical
import TauCeti.LinearAlgebra.QuadraticForm.RegularFormClass.BaseChange
import TauCeti.LinearAlgebra.QuadraticForm.RegularFormClass.Basic
import TauCeti.LinearAlgebra.QuadraticForm.Witt.Cancellation
import TauCeti.LinearAlgebra.QuadraticForm.Witt.Decomposition
import TauCeti.LinearAlgebra.Reflection
import Mathlib.LinearAlgebra.Transvection.Basic

/-!
# Orthogonal Groups, Base Change, Transvections, Anisotropic Splitting, and Witt Cancellation

This module bridges the bilinear adjoint calculus, Milnor–Husemoller anisotropic–metabolic
splitting, and `QuadraticForm` orthogonal-group / base-change / Eichler-transvection /
Cartan–Dieudonné / Witt-cancellation APIs across `Mathlib`, `TauCeti`, and `PaperLib`:

1. **Householder Reflections, Orthogonal Group, and Polar Adjoint Bridge**:
   - `householderReflectionLinear`, `householderReflection_mem_orthogonalGroup`,
     `householderReflectionOrthogonal`, `householderReflectionOrthogonal_det`: Householder
     reflections in vectors of invertible quadratic norm and their `O(Q)` API.
   - `orthogonalGroup_leftAdjoint_eq_inv`, `householderReflection_leftAdjoint_self`,
     `transvection_mem_specialOrthogonalGroup_and_leftAdjoint`: exact identification of the
     `Q.polarBilin`-left adjoint with inversion on `O(Q)`, self-adjointness of Householder
     reflections, and `SO(Q)` / left-adjoint inversion `E_{u,w}^{\dagger_L} = E_{u,-w}` for
     Eichler transvections when `Q.polarBilin.IsPerfPair`.
2. **Commutative Ring Base-Change Functoriality**:
   - `orthogonalGroup_baseChange_hom`: group homomorphism `O(Q) →* O(Q.baseChange A)` over
     commutative `R`-algebras `A`, together with its pure-tensor evaluation, determinant,
     Householder reflection, isometry-equivariance, flat/faithful injectivity, scalar-tower,
     and left-adjoint compatibility laws.
3. **Anisotropic–Metabolic Splitting, Witt Cancellation, and Cartan–Dieudonné Bridge**:
   - `quadratic_nondegenerate_iff_polarBilin_isPerfPair`: equivalence between `Q.Nondegenerate`
     and `Q.polarBilin.IsPerfPair` on finite-dimensional vector spaces when `2` is invertible.
   - `exists_anisotropic_metabolic_quadratic_decomposition`: quadratic-form lift of the
     Milnor–Husemoller anisotropic–metabolic orthogonal splitting.
   - `cartanDieudonne_reflection_transitivity`, `cartanDieudonne_orthogonalGroup_prod_reflections`:
     Artin's at-most-two-reflection Witt transitivity and Cartan–Dieudonné reflection generation.
   - `witt_cancellation_quadraticForm`, `witt_cancellation_baseChange`: Witt cancellation for
     regular finite-dimensional summands and after arbitrary field extensions.
4. **Non-Vacuity Witness**:
   - `rat_finTwo_sumSq_householder_witness`: explicit rational witness on `Fin 2 → ℚ` with
     `Q(x) = x₀² + x₁²`, swapping `![1, 0]` and `![0, 1]` via the Householder reflection in
     `![1, -1]`, computing `orthogonalDet = -1`, self-adjointness for `Q.polarBilin`, and
     scalar extension to `ℝ`.
-/

public section

namespace LinearAlgebra.DiscriminantWittInterop

open scoped TensorProduct
open QuadraticMap

section ReflectionsAndAdjoint

universe u v

variable {R : Type u} {M : Type v} [CommRing R] [AddCommGroup M] [Module R M]

/-- Householder reflection of a quadratic form `Q` in a vector `v : M` with invertible value
`Q v`, packaged as an `R`-linear automorphism `M ≃ₗ[R] M` matching
`TauCeti.QuadraticMap.reflection Q v`. -/
@[expose] noncomputable def householderReflectionLinear (Q : QuadraticForm R M) (v : M)
    [Invertible (Q v)] : M ≃ₗ[R] M :=
  TauCeti.QuadraticMap.reflection Q v

/-- Definitional equality linking `householderReflectionLinear` to
`TauCeti.QuadraticMap.reflection`. -/
theorem householderReflectionLinear_def (Q : QuadraticForm R M) (v : M) [Invertible (Q v)] :
    householderReflectionLinear Q v = TauCeti.QuadraticMap.reflection Q v :=
  rfl

/-- Evaluating the Householder reflection on `y : M` yields `y - (⅟(Q v) * polar Q v y) • v`. -/
theorem householderReflectionLinear_apply (Q : QuadraticForm R M) (v : M) [Invertible (Q v)]
    (y : M) :
    householderReflectionLinear Q v y = y - (⅟(Q v) * QuadraticMap.polar Q v y) • v :=
  TauCeti.QuadraticMap.reflection_apply Q v y

/-- The Householder reflection in `v` negates `v`. -/
@[simp]
theorem householderReflectionLinear_apply_self (Q : QuadraticForm R M) (v : M)
    [Invertible (Q v)] :
    householderReflectionLinear Q v v = -v :=
  TauCeti.QuadraticMap.reflection_apply_self Q v

/-- The Householder reflection in `v` fixes every vector in the kernel of `polar Q v`. -/
@[simp]
theorem householderReflectionLinear_apply_of_polar_eq_zero (Q : QuadraticForm R M) (v : M)
    [Invertible (Q v)] {y : M} (hy : QuadraticMap.polar Q v y = 0) :
    householderReflectionLinear Q v y = y :=
  TauCeti.QuadraticMap.reflection_apply_of_polar_eq_zero Q v hy

/-- Every Householder reflection squares to the identity in `M ≃ₗ[R] M`. -/
@[simp]
theorem householderReflectionLinear_mul_self (Q : QuadraticForm R M) (v : M)
    [Invertible (Q v)] :
    householderReflectionLinear Q v * householderReflectionLinear Q v = 1 :=
  TauCeti.QuadraticMap.reflection_mul_self Q v

/-- Every Householder reflection is its own inverse in `M ≃ₗ[R] M`. -/
@[simp]
theorem householderReflectionLinear_inv (Q : QuadraticForm R M) (v : M) [Invertible (Q v)] :
    (householderReflectionLinear Q v)⁻¹ = householderReflectionLinear Q v :=
  TauCeti.QuadraticMap.reflection_inv Q v

/-- Over a field `K` with `2 ≠ 0`, the Householder reflection in `v` has coefficient
`2 * polar Q v y / polar Q v v`. -/
theorem householderReflectionLinear_apply_field {K : Type u} {V : Type v} [Field K]
    [AddCommGroup V] [Module K V] [NeZero (2 : K)] (Q : QuadraticForm K V) (v : V)
    [Invertible (Q v)] (y : V) :
    householderReflectionLinear Q v y =
      y - (2 * QuadraticMap.polar Q v y / QuadraticMap.polar Q v v) • v :=
  TauCeti.QuadraticMap.reflection_apply_eq_sub_two_mul_div Q v y

/-- Every Householder reflection preserves `Q` and therefore belongs to
`TauCeti.QuadraticMap.orthogonalGroup Q`. -/
theorem householderReflection_mem_orthogonalGroup (Q : QuadraticForm R M) (v : M)
    [Invertible (Q v)] :
    householderReflectionLinear Q v ∈ TauCeti.QuadraticMap.orthogonalGroup Q :=
  TauCeti.QuadraticMap.reflection_mem_orthogonalGroup Q v

/-- The Householder reflection in `v` packaged as an element of
`TauCeti.QuadraticMap.orthogonalGroup Q`. -/
@[expose] noncomputable def householderReflectionOrthogonal (Q : QuadraticForm R M) (v : M)
    [Invertible (Q v)] : TauCeti.QuadraticMap.orthogonalGroup Q :=
  TauCeti.QuadraticMap.reflectionOrthogonal Q v

/-- Underlying linear equivalence of `householderReflectionOrthogonal Q v`. -/
@[simp]
theorem coe_householderReflectionOrthogonal (Q : QuadraticForm R M) (v : M)
    [Invertible (Q v)] :
    (householderReflectionOrthogonal Q v : M ≃ₗ[R] M) = householderReflectionLinear Q v :=
  TauCeti.QuadraticMap.coe_reflectionOrthogonal Q v

/-- Squaring `householderReflectionOrthogonal Q v` yields `1` in `O(Q)`. -/
@[simp]
theorem householderReflectionOrthogonal_mul_self (Q : QuadraticForm R M) (v : M)
    [Invertible (Q v)] :
    householderReflectionOrthogonal Q v * householderReflectionOrthogonal Q v = 1 :=
  TauCeti.QuadraticMap.reflectionOrthogonal_mul_self Q v

/-- On a finite free `R`-module `M`, the orthogonal determinant of a Householder reflection
is `-1`. -/
theorem householderReflectionOrthogonal_det [Module.Free R M] [Module.Finite R M]
    (Q : QuadraticForm R M) (v : M) [Invertible (Q v)] :
    QuadraticMap.orthogonalDet Q (householderReflectionOrthogonal Q v) = (-1 : Rˣ) :=
  QuadraticMap.orthogonalDet_reflectionOrthogonal Q v

private theorem orthogonalGroup_isIsometry_polarBilin (Q : QuadraticForm R M)
    (g : TauCeti.QuadraticMap.orthogonalGroup Q) (x y : M) :
    Q.polarBilin ((g : M ≃ₗ[R] M) x) ((g : M ≃ₗ[R] M) y) = Q.polarBilin x y :=
  TauCeti.QuadraticMap.polar_apply_of_mem_orthogonalGroup g.2 x y

/-- When `Q.polarBilin` is a perfect pairing, the left adjoint of any orthogonal automorphism
`g ∈ O(Q)` coincides with its inverse `g⁻¹`. -/
theorem orthogonalGroup_leftAdjoint_eq_inv (Q : QuadraticForm R M) [Q.polarBilin.IsPerfPair]
    (g : TauCeti.QuadraticMap.orthogonalGroup Q) :
    LinearMap.BilinForm.leftAdjoint Q.polarBilin (g : M ≃ₗ[R] M).toLinearMap =
      ((g⁻¹ : TauCeti.QuadraticMap.orthogonalGroup Q) : M ≃ₗ[R] M).toLinearMap := by
  refine ((LinearMap.BilinForm.eq_leftAdjoint_iff (B := Q.polarBilin)
    (g := ((g⁻¹ : TauCeti.QuadraticMap.orthogonalGroup Q) : M ≃ₗ[R] M).toLinearMap)
    (f := (g : M ≃ₗ[R] M).toLinearMap)).mpr fun x y ↦ ?_).symm
  change Q.polarBilin (((g⁻¹ : TauCeti.QuadraticMap.orthogonalGroup Q) : M ≃ₗ[R] M) x) y =
    Q.polarBilin x ((g : M ≃ₗ[R] M) y)
  have h1 := orthogonalGroup_isIsometry_polarBilin Q g
    (((g⁻¹ : TauCeti.QuadraticMap.orthogonalGroup Q) : M ≃ₗ[R] M) x) y
  have hgx : (g : M ≃ₗ[R] M) (((g⁻¹ : TauCeti.QuadraticMap.orthogonalGroup Q) : M ≃ₗ[R] M) x) =
      x := by
    change ((g * g⁻¹ : TauCeti.QuadraticMap.orthogonalGroup Q) : M ≃ₗ[R] M) x = x
    rw [mul_inv_cancel]
    rfl
  simpa only [hgx] using h1.symm

/-- When `Q.polarBilin` is a perfect pairing, every Householder reflection is self-adjoint for
`Q.polarBilin`. -/
theorem householderReflection_leftAdjoint_self (Q : QuadraticForm R M) (v : M)
    [Invertible (Q v)] [Q.polarBilin.IsPerfPair] :
    LinearMap.BilinForm.leftAdjoint Q.polarBilin (householderReflectionLinear Q v).toLinearMap =
      (householderReflectionLinear Q v).toLinearMap := by
  have h := orthogonalGroup_leftAdjoint_eq_inv Q (householderReflectionOrthogonal Q v)
  rw [coe_householderReflectionOrthogonal] at h
  have hinv : ((householderReflectionOrthogonal Q v)⁻¹ :
      TauCeti.QuadraticMap.orthogonalGroup Q) = householderReflectionOrthogonal Q v :=
    TauCeti.QuadraticMap.reflectionOrthogonal_inv Q v
  rw [hinv, coe_householderReflectionOrthogonal] at h
  exact h

/-- For an isotropic vector `u` and orthogonal vector `w`, the Eichler transvection
`QuadraticMap.transvection Q hu huw` has determinant `1`, belongs to `specialOrthogonalGroup Q`,
and when `Q.polarBilin` is a perfect pairing its `Q.polarBilin`-left adjoint equals the inverse
Eichler transvection `QuadraticMap.transvection Q hu (w := -w) _`. -/
theorem transvection_mem_specialOrthogonalGroup_and_leftAdjoint (Q : QuadraticForm R M)
    {u w : M} (hu : Q u = 0) (huw : QuadraticMap.polar Q u w = 0) :
    LinearEquiv.det (QuadraticMap.transvection Q hu huw) = 1 ∧
      QuadraticMap.transvection Q hu huw ∈ TauCeti.QuadraticMap.specialOrthogonalGroup Q ∧
      ∀ [Q.polarBilin.IsPerfPair],
        LinearMap.BilinForm.leftAdjoint Q.polarBilin
            (QuadraticMap.transvection Q hu huw).toLinearMap =
          (QuadraticMap.transvection Q (w := -w) hu (by simpa using huw)).toLinearMap := by
  refine ⟨QuadraticMap.det_transvection hu huw,
    QuadraticMap.transvection_mem_specialOrthogonalGroup hu huw, ?_⟩
  intro _
  let g : TauCeti.QuadraticMap.orthogonalGroup Q :=
    ⟨QuadraticMap.transvection Q hu huw, QuadraticMap.transvection_mem_orthogonalGroup hu huw⟩
  have hleft := orthogonalGroup_leftAdjoint_eq_inv Q g
  have hinv : ((g⁻¹ : TauCeti.QuadraticMap.orthogonalGroup Q) : M ≃ₗ[R] M) =
      (QuadraticMap.transvection Q hu huw)⁻¹ := rfl
  rw [hleft, hinv, ← QuadraticMap.transvection_neg hu huw]

end ReflectionsAndAdjoint

section BaseChangeFunctoriality

universe uR uA uB uM uN

variable {R : Type uR} [CommRing R] [Invertible (2 : R)]
variable {M : Type uM} [AddCommGroup M] [Module R M]

/-- Commutative-ring base-change homomorphism `O(Q) →* O(Q.baseChange A)` along an
`R`-algebra `A`, matching `TauCeti.QuadraticMap.orthogonalGroupBaseChange`. -/
@[expose, nolint defsWithUnderscore] noncomputable def orthogonalGroup_baseChange_hom
    (Q : QuadraticForm R M) (A : Type uA) [CommRing A] [Algebra R A] :
    TauCeti.QuadraticMap.orthogonalGroup Q →*
      TauCeti.QuadraticMap.orthogonalGroup (Q.baseChange A) :=
  TauCeti.QuadraticMap.orthogonalGroupBaseChange (A := A) Q

/-- Definitional equality relating `orthogonalGroup_baseChange_hom` to
`TauCeti.QuadraticMap.orthogonalGroupBaseChange`. -/
theorem orthogonalGroup_baseChange_hom_def (Q : QuadraticForm R M) (A : Type uA)
    [CommRing A] [Algebra R A] :
    orthogonalGroup_baseChange_hom Q A =
      TauCeti.QuadraticMap.orthogonalGroupBaseChange (A := A) Q :=
  rfl

/-- Pure-tensor action of `orthogonalGroup_baseChange_hom Q A g` on `a ⊗ₜ m`. -/
@[simp]
theorem orthogonalGroup_baseChange_hom_apply_tmul (Q : QuadraticForm R M) (A : Type uA)
    [CommRing A] [Algebra R A] (g : TauCeti.QuadraticMap.orthogonalGroup Q) (a : A) (m : M) :
    ((orthogonalGroup_baseChange_hom Q A g : A ⊗[R] M ≃ₗ[A] A ⊗[R] M) (a ⊗ₜ m)) =
      a ⊗ₜ (g : M ≃ₗ[R] M) m :=
  TauCeti.QuadraticMap.orthogonalGroupBaseChange_apply_tmul Q g a m

/-- Scalar extension carries the orthogonal determinant along `algebraMap R A`. -/
theorem orthogonalGroup_baseChange_hom_det [Module.Free R M] [Module.Finite R M]
    (Q : QuadraticForm R M) (A : Type uA) [CommRing A] [Algebra R A]
    (g : TauCeti.QuadraticMap.orthogonalGroup Q) :
    QuadraticMap.orthogonalDet (Q.baseChange A) (orthogonalGroup_baseChange_hom Q A g) =
      (QuadraticMap.orthogonalDet Q g).map (algebraMap R A) := by
  rw [QuadraticMap.orthogonalDet_apply, QuadraticMap.orthogonalDet_apply,
    orthogonalGroup_baseChange_hom_def, TauCeti.QuadraticMap.det_orthogonalGroupBaseChange]

/-- Scalar extension maps the Householder reflection in `v` to the Householder reflection in
`1 ⊗ₜ v`. -/
@[simp]
theorem orthogonalGroup_baseChange_hom_reflection (Q : QuadraticForm R M) (A : Type uA)
    [CommRing A] [Algebra R A] (v : M) [Invertible (Q v)] :
    orthogonalGroup_baseChange_hom Q A (householderReflectionOrthogonal Q v) =
      householderReflectionOrthogonal (Q.baseChange A) (1 ⊗ₜ v) :=
  TauCeti.QuadraticMap.orthogonalGroupBaseChange_reflectionOrthogonal Q v

/-- Scalar extension of orthogonal automorphisms commutes with transport along an isometric
equivalence `e : Q.IsometryEquiv Q'`. -/
@[simp]
theorem orthogonalGroup_baseChange_hom_congr {Q : QuadraticForm R M} {N : Type uN}
    [AddCommGroup N] [Module R N] {Q' : QuadraticForm R N} (e : Q.IsometryEquiv Q')
    (A : Type uA) [CommRing A] [Algebra R A] (g : TauCeti.QuadraticMap.orthogonalGroup Q) :
    orthogonalGroup_baseChange_hom Q' A (e.orthogonalGroupCongr g) =
      (e.baseChange A).orthogonalGroupCongr (orthogonalGroup_baseChange_hom Q A g) :=
  QuadraticMap.IsometryEquiv.orthogonalGroupBaseChange_congr e g

/-- Scalar extension of orthogonal automorphisms is injective when `A` is a faithful `R`-algebra
and `M` is flat over `R`. -/
theorem orthogonalGroup_baseChange_hom_injective {A : Type uA} [CommRing A] [Algebra R A]
    [FaithfulSMul R A] [Module.Flat R M] (Q : QuadraticForm R M) :
    Function.Injective (orthogonalGroup_baseChange_hom Q A) :=
  TauCeti.QuadraticMap.orthogonalGroupBaseChange_injective Q

/-- Compatibility of `orthogonalGroup_baseChange_hom` across a scalar tower `R → A → B` via
`QuadraticForm.baseChangeBaseChange`. -/
theorem orthogonalGroup_baseChange_tower {A : Type uA} {B : Type uB} [CommRing A] [CommRing B]
    [Algebra R A] [Algebra R B] [Algebra A B] [IsScalarTower R A B] (Q : QuadraticForm R M)
    (g : TauCeti.QuadraticMap.orthogonalGroup Q) :
    let _ : Invertible (2 : A) :=
      (Invertible.map (algebraMap R A) 2).copy 2 (map_ofNat _ _).symm
    (QuadraticForm.baseChangeBaseChange (A := A) (B := B) Q).orthogonalGroupCongr
        (orthogonalGroup_baseChange_hom Q B g) =
      orthogonalGroup_baseChange_hom (Q.baseChange A) B (orthogonalGroup_baseChange_hom Q A g) :=
  TauCeti.QuadraticMap.orthogonalGroupBaseChange_baseChange Q g

/-- `orthogonalGroup_baseChange_hom` commutes with taking left adjoints with respect to the polar
bilinear forms whenever both `Q.polarBilin` and `(Q.baseChange A).polarBilin` are perfect
pairings. -/
theorem orthogonalGroup_baseChange_hom_leftAdjoint (Q : QuadraticForm R M) (A : Type uA)
    [CommRing A] [Algebra R A] [Q.polarBilin.IsPerfPair]
    [(Q.baseChange A).polarBilin.IsPerfPair] (g : TauCeti.QuadraticMap.orthogonalGroup Q) :
    LinearMap.BilinForm.leftAdjoint (Q.baseChange A).polarBilin
        ((orthogonalGroup_baseChange_hom Q A g : A ⊗[R] M ≃ₗ[A] A ⊗[R] M).toLinearMap) =
      (LinearMap.BilinForm.leftAdjoint Q.polarBilin (g : M ≃ₗ[R] M).toLinearMap).baseChange A := by
  have hL := orthogonalGroup_leftAdjoint_eq_inv (Q.baseChange A)
    (orthogonalGroup_baseChange_hom Q A g)
  have hinv :
      ((orthogonalGroup_baseChange_hom Q A g)⁻¹ :
        TauCeti.QuadraticMap.orthogonalGroup (Q.baseChange A)) =
        orthogonalGroup_baseChange_hom Q A g⁻¹ :=
    (map_inv (orthogonalGroup_baseChange_hom Q A) g).symm
  rw [hL, hinv]
  have hR := orthogonalGroup_leftAdjoint_eq_inv Q g
  rw [hR]
  apply TensorProduct.AlgebraTensorModule.ext
  intro a m
  change ((orthogonalGroup_baseChange_hom Q A g⁻¹ : A ⊗[R] M ≃ₗ[A] A ⊗[R] M) (a ⊗ₜ m)) =
    ((g⁻¹ : TauCeti.QuadraticMap.orthogonalGroup Q) : M ≃ₗ[R] M).toLinearMap.baseChange A
      (a ⊗ₜ m)
  rw [orthogonalGroup_baseChange_hom_apply_tmul, LinearMap.baseChange_tmul]
  rfl

end BaseChangeFunctoriality

section SplittingCancellationAndCartanDieudonne

universe u v v₀ v₁ v₂ w

variable {K : Type u} [Field K]

/-- Over a field `K` with `Invertible (2 : K)` on a finite-dimensional vector space `V`,
a quadratic form `Q` is nondegenerate if and only if `Q.polarBilin` is a perfect pairing. -/
theorem quadratic_nondegenerate_iff_polarBilin_isPerfPair [Invertible (2 : K)]
    {V : Type v} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (Q : QuadraticForm K V) :
    Q.Nondegenerate ↔ Q.polarBilin.IsPerfPair :=
  (QuadraticMap.nondegenerate_polar_iff (Q := Q)).symm.trans
    (LinearMap.BilinForm.isPerfPair_iff_nondegenerate (B := Q.polarBilin)).symm

/-- **Anisotropic–metabolic quadratic decomposition**: every finite-dimensional nondegenerate
quadratic space `(V, Q)` over a field `K` with `Invertible (2 : K)` splits orthogonally into
complementary subspaces `A` and `M = LinearMap.BilinForm.orthogonal Q.polarBilin A` such that
`Q.restrict A` is anisotropic, `(LinearMap.BilinForm.restrict Q.polarBilin M)` is metabolic, and
`Q` is isometric to `(Q.restrict A).prod (Q.restrict M)`. -/
theorem exists_anisotropic_metabolic_quadratic_decomposition [Invertible (2 : K)]
    {V : Type v} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    {Q : QuadraticForm K V} (hQ : Q.Nondegenerate) :
    ∃ A M : Submodule K V,
      M = LinearMap.BilinForm.orthogonal Q.polarBilin A ∧
      IsCompl A M ∧
      (Q.restrict A).Anisotropic ∧
      (LinearMap.BilinForm.restrict Q.polarBilin M).IsMetabolic ∧
      Nonempty (Q.IsometryEquiv ((Q.restrict A).prod (Q.restrict M))) := by
  have hBnd : Q.polarBilin.Nondegenerate := QuadraticMap.nondegenerate_polar_iff.mpr hQ
  obtain ⟨A, M, hM_eq, hCompl, _, hAnisoB, hMetB, _⟩ :=
    LinearMap.BilinForm.exists_anisotropic_metabolic_decomposition
      (QuadraticMap.isSymm_polarBilin Q) hBnd
  have hAnisoQ : (Q.restrict A).Anisotropic := by
    intro a ha
    apply hAnisoB a
    change Q.polarBilin (a : V) (a : V) = 0
    have hdiag : Q.polarBilin (a : V) (a : V) = 2 * Q a := by
      rw [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar_self, nsmul_eq_mul,
        Nat.cast_ofNat]
    have ha0 : Q a = 0 := ha
    rw [hdiag, ha0, mul_zero]
  have hCompl' : IsCompl A (LinearMap.BilinForm.orthogonal Q.polarBilin A) := by
    rw [← hM_eq]
    exact hCompl
  have hIso : ((Q.restrict A).prod (Q.restrict M)).IsometryEquiv Q := by
    subst hM_eq
    exact QuadraticMap.IsometryEquiv.prodRestrictOrthogonal Q A hCompl'
  exact ⟨A, M, hM_eq, hCompl, hAnisoQ, hMetB, ⟨hIso.symm⟩⟩

/-- **Artin–Witt reflection transitivity**: over a field `K` with `NeZero (2 : K)`, any two
vectors `x, y : V` with `Q x = Q y` and `Q y ≠ 0` are connected by an element `g ∈ O(Q)` that is
either a single Householder reflection or a product of two Householder reflections. -/
theorem cartanDieudonne_reflection_transitivity [NeZero (2 : K)]
    {V : Type v} [AddCommGroup V] [Module K V]
    (Q : QuadraticForm K V) {x y : V} (hxy : Q x = Q y) (hy : Q y ≠ 0) :
    ∃ g : TauCeti.QuadraticMap.orthogonalGroup Q,
      (g : V ≃ₗ[K] V) x = y ∧
      ((∃ (v : V) (_ : Invertible (Q v)), g = householderReflectionOrthogonal Q v) ∨
        (∃ (v₁ v₂ : V) (_ : Invertible (Q v₁)) (_ : Invertible (Q v₂)),
          g = householderReflectionOrthogonal Q v₁ * householderReflectionOrthogonal Q v₂)) := by
  let g : TauCeti.QuadraticMap.orthogonalGroup Q := Q.reflectionTransport x y hxy hy
  refine ⟨g, QuadraticMap.reflectionTransport_apply Q x y hxy hy, ?_⟩
  by_cases hsub : Q (x - y) ≠ 0
  · let _ : Invertible (Q (x - y)) := invertibleOfNonzero hsub
    refine Or.inl ⟨x - y, inferInstance, ?_⟩
    exact QuadraticMap.reflectionTransport_eq_reflection Q x y hxy hy
  · have hsub0 : Q (x - y) = 0 := Classical.not_not.mp hsub
    have hadd : IsUnit (Q (x + y)) :=
      (TauCeti.QuadraticMap.isUnit_sub_or_add_of_map_eq Q x y hxy hy).resolve_left
        (by simpa only [isUnit_iff_ne_zero] using hsub)
    let _ : Invertible (Q y) := invertibleOfNonzero hy
    let _ : Invertible (Q (x + y)) := hadd.invertible
    refine Or.inr ⟨y, x + y, inferInstance, inferInstance, ?_⟩
    exact QuadraticMap.reflectionTransport_eq_reflection_mul_reflection Q x y hxy hy hsub0

/-- **Cartan–Dieudonné generation**: over a field `K` with `NeZero (2 : K)` and a
finite-dimensional nondegenerate quadratic space `(V, Q)`, every `g ∈ O(Q)` is a finite product
of Householder reflections. -/
theorem cartanDieudonne_orthogonalGroup_prod_reflections [NeZero (2 : K)]
    {V : Type v} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (Q : QuadraticForm K V) (hQ : Q.Nondegenerate)
    (g : TauCeti.QuadraticMap.orthogonalGroup Q) :
    ∃ l : List (TauCeti.QuadraticMap.orthogonalGroup Q),
      (∀ r ∈ l, ∃ (v : V) (_ : Invertible (Q v)), householderReflectionOrthogonal Q v = r) ∧
      l.length ≤ Module.finrank K V ∧ l.prod = g :=
  TauCeti.QuadraticMap.exists_reflectionOrthogonal_list_prod_eq Q hQ g

/-- **Witt cancellation for quadratic forms**: over a field `K` with `Invertible (2 : K)`, any
finite-dimensional nondegenerate summand `Q₀` cancels from orthogonal sums. -/
theorem witt_cancellation_quadraticForm [Invertible (2 : K)]
    {V₀ : Type v₀} [AddCommGroup V₀] [Module K V₀] [FiniteDimensional K V₀]
    {V₁ : Type v₁} [AddCommGroup V₁] [Module K V₁]
    {V₂ : Type v₂} [AddCommGroup V₂] [Module K V₂]
    {Q₀ : QuadraticForm K V₀} {Q₁ : QuadraticForm K V₁} {Q₂ : QuadraticForm K V₂}
    (hQ₀ : Q₀.Nondegenerate) (h : (Q₀.prod Q₁).Equivalent (Q₀.prod Q₂)) :
    Q₁.Equivalent Q₂ :=
  TauCeti.equivalent_of_equivalent_prod hQ₀ h

/-- **Witt cancellation after base change**: if `Q₀` is nondegenerate and finite-dimensional over
`K` (`Invertible (2 : K)`), then after scalar extension to any field `L` over `K`,
`((Q₀.prod Q₁).baseChange L).Equivalent ((Q₀.prod Q₂).baseChange L)` implies
`(Q₁.baseChange L).Equivalent (Q₂.baseChange L)`. -/
theorem witt_cancellation_baseChange [Invertible (2 : K)]
    {L : Type w} [Field L] [Algebra K L]
    {V₀ : Type v₀} [AddCommGroup V₀] [Module K V₀] [FiniteDimensional K V₀]
    {V₁ : Type v₁} [AddCommGroup V₁] [Module K V₁]
    {V₂ : Type v₂} [AddCommGroup V₂] [Module K V₂]
    {Q₀ : QuadraticForm K V₀} {Q₁ : QuadraticForm K V₁} {Q₂ : QuadraticForm K V₂}
    (hQ₀ : Q₀.Nondegenerate)
    (hL : (QuadraticForm.baseChange L (Q₀.prod Q₁)).Equivalent
      (QuadraticForm.baseChange L (Q₀.prod Q₂))) :
    (Q₁.baseChange L).Equivalent (Q₂.baseChange L) := by
  let _ : Invertible (2 : L) :=
    (Invertible.map (algebraMap K L) 2).copy 2 (map_ofNat _ _).symm
  have hQ₀L : (Q₀.baseChange L).Nondegenerate := QuadraticForm.Nondegenerate.baseChange hQ₀
  have hprod :
      ((Q₀.baseChange L).prod (Q₁.baseChange L)).Equivalent
        ((Q₀.baseChange L).prod (Q₂.baseChange L)) := by
    have e₁ : (QuadraticForm.baseChange L (Q₀.prod Q₁)).Equivalent
        ((Q₀.baseChange L).prod (Q₁.baseChange L)) :=
      ⟨QuadraticForm.baseChangeProd Q₀ Q₁⟩
    have e₂ : (QuadraticForm.baseChange L (Q₀.prod Q₂)).Equivalent
        ((Q₀.baseChange L).prod (Q₂.baseChange L)) :=
      ⟨QuadraticForm.baseChangeProd Q₀ Q₂⟩
    exact e₁.symm.trans (hL.trans e₂)
  exact TauCeti.equivalent_of_equivalent_prod hQ₀L hprod

end SplittingCancellationAndCartanDieudonne

section NonVacuityWitness

/-- Concrete non-vacuity witness over `ℚ` on `Fin 2 → ℚ`: for the sum-of-two-squares form
`Q(x) = x₀² + x₁²`, the Householder reflection `r` in `v = ![1, -1]` satisfies `Q(v) = 2`,
maps `![1, 0]` to `![0, 1]`, has `orthogonalDet Q r = -1`, is `Q.polarBilin`-self-adjoint, and
extends to `ℝ` via `orthogonalGroup_baseChange_hom` mapping `1 ⊗ₜ ![1, 0]` to `1 ⊗ₜ ![0, 1]`. -/
theorem rat_finTwo_sumSq_householder_witness :
    let Q : QuadraticForm ℚ (Fin 2 → ℚ) := QuadraticMap.weightedSumSquares ℚ ![1, 1]
    let v : Fin 2 → ℚ := ![1, -1]
    ∃ (_ : Invertible (Q v)) (_ : Q.polarBilin.IsPerfPair),
      Q v = 2 ∧
      (householderReflectionOrthogonal Q v : (Fin 2 → ℚ) ≃ₗ[ℚ] (Fin 2 → ℚ)) ![1, 0] = ![0, 1] ∧
      QuadraticMap.orthogonalDet Q (householderReflectionOrthogonal Q v) = (-1 : ℚˣ) ∧
      LinearMap.BilinForm.leftAdjoint Q.polarBilin (householderReflectionLinear Q v).toLinearMap =
        (householderReflectionLinear Q v).toLinearMap ∧
      ((orthogonalGroup_baseChange_hom Q ℝ (householderReflectionOrthogonal Q v) :
          ℝ ⊗[ℚ] (Fin 2 → ℚ) ≃ₗ[ℝ] ℝ ⊗[ℚ] (Fin 2 → ℚ))
        ((1 : ℝ) ⊗ₜ[ℚ] (![1, 0] : Fin 2 → ℚ))) =
        ((1 : ℝ) ⊗ₜ[ℚ] (![0, 1] : Fin 2 → ℚ)) := by
  let Q : QuadraticForm ℚ (Fin 2 → ℚ) := QuadraticMap.weightedSumSquares ℚ ![1, 1]
  let v : Fin 2 → ℚ := ![1, -1]
  have hQv : Q v = 2 := by
    simp [Q, v, QuadraticMap.weightedSumSquares_apply, Fin.sum_univ_two]
    norm_num
  have hQnd : Q.Nondegenerate := by
    have hker : Q.polarBilin.ker = ⊥ := by
      rw [LinearMap.ker_eq_bot']
      intro x hx
      have hx0 := LinearMap.congr_fun hx ![1, 0]
      have hx1 := LinearMap.congr_fun hx ![0, 1]
      simp only [Q, QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar,
        QuadraticMap.weightedSumSquares_apply, Fin.sum_univ_two, Matrix.cons_val_zero,
        Matrix.cons_val_one, one_smul, Pi.add_apply, LinearMap.zero_apply] at hx0 hx1
      have hx0' : x 0 = 0 := by linarith
      have hx1' : x 1 = 0 := by linarith
      ext i
      fin_cases i <;> simp [hx0', hx1']
    exact QuadraticMap.nondegenerate_of_ker_polarBilin_eq_bot hker
  let _ : Invertible (Q v) := invertibleOfNonzero (by rw [hQv]; norm_num)
  let _ : Q.polarBilin.IsPerfPair :=
    (quadratic_nondegenerate_iff_polarBilin_isPerfPair Q).mp hQnd
  refine ⟨inferInstance, inferInstance, hQv, ?_,
    householderReflectionOrthogonal_det Q v, householderReflection_leftAdjoint_self Q v, ?_⟩
  · have hswap : (householderReflectionOrthogonal Q v : (Fin 2 → ℚ) ≃ₗ[ℚ] (Fin 2 → ℚ)) ![1, 0] =
        ![0, 1] := by
      rw [coe_householderReflectionOrthogonal, householderReflectionLinear_apply]
      have hpol : QuadraticMap.polar Q v ![1, 0] = 2 := by
        simp [Q, v, QuadraticMap.polar, QuadraticMap.weightedSumSquares_apply, Fin.sum_univ_two]
        norm_num
      have hinv : ⅟(Q v) = (2 : ℚ)⁻¹ := by rw [invOf_eq_inv, hQv]
      rw [hpol, hinv]
      ext i
      fin_cases i <;> norm_num [v]
    exact hswap
  · rw [orthogonalGroup_baseChange_hom_apply_tmul]
    have hswap : (householderReflectionOrthogonal Q v : (Fin 2 → ℚ) ≃ₗ[ℚ] (Fin 2 → ℚ)) ![1, 0] =
        ![0, 1] := by
      rw [coe_householderReflectionOrthogonal, householderReflectionLinear_apply]
      have hpol : QuadraticMap.polar Q v ![1, 0] = 2 := by
        simp [Q, v, QuadraticMap.polar, QuadraticMap.weightedSumSquares_apply, Fin.sum_univ_two]
        norm_num
      have hinv : ⅟(Q v) = (2 : ℚ)⁻¹ := by rw [invOf_eq_inv, hQv]
      rw [hpol, hinv]
      ext i
      fin_cases i <;> norm_num [v]
    rw [hswap]

end NonVacuityWitness

end LinearAlgebra.DiscriminantWittInterop
