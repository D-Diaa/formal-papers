module

public import PaperLib.Algebra.Lie.Unitary
public import PaperLib.Analysis.OperatorAlgebras.NoncommutativeGeometry.DerivationConnection.BimoduleDeriv
public import PaperLib.Analysis.OperatorAlgebras.NoncommutativeGeometry.DerivationConnection.StarHermitian

import Mathlib.RingTheory.Finiteness.Defs

/-!
# Derivation-Based Affine Connections and Metric Compatibility

Develops derivation-based affine connections on right modules over associative `*`-rings,
identifies `su(N)` with the self-adjoint derivations of `Matrix N N ℂ`, constructs Grassmann
connections on finitely generated projective right modules, and proves the basis-free
symmetrization existence theorem for metric-compatible connections.

## Main declarations

- **Unitary equivalence (`LieAlgebra.Unitary`)**: `suEquivSelfAdjointDerivation`,
  `coe_suEquivSelfAdjointDerivation_apply`, `suEquivSelfAdjointDerivation_apply`,
  `innerDerivation_suEquivSelfAdjointDerivation_symm`, `suEquivSelfAdjointDerivation_symm_eq_iff`.
- **Single-derivation connections (`TauCeti.BimoduleDerivation`)**: `IsDerivationConnection`,
  `DerivationConnection`, `diffLinear`, `addRightLinear`, `DerivationConnection.ext_of_span_eq_top`,
  `DerivationConnection.IsMetricCompatible`.
- **Connection families (`TauCeti.BimoduleDerivation.ConnectionFamily`)**: `ConnectionFamily`,
  `toDerivationConnection`, `diffEnd`, `diffEndLinear`, `addEnd`, `ext_of_span_eq_top`,
  `regularConnection`, `piConnection`, `grassmannConnection`,
  `exists_connectionFamily_of_projective`.
- **Metric compatibility & symmetrization**: `ConnectionFamily.IsMetricCompatible`,
  `isMetricCompatible_iff_span`, `isMetricCompatible_iff_basis`, `isMetricCompatible_addEnd_iff`,
  `isMetricCompatible_regularConnection`, `isMetricCompatible_piConnection`, `metricDefect`,
  `metricDefectEnd`, `symmetrizeConnection`, `isMetricCompatible_symmetrizeConnection`,
  `symmetrizeConnection_eq_self_of_isMetricCompatible`, `symmetrizeConnection_idem`,
  `exists_metricCompatible_of_connectionFamily`, `exists_metricCompatible_of_split`,
  `exists_metricCompatible_of_projective`.
- **Concrete `[Nontrivial]` witnesses**: `suFinTwoDerivMap`, `diagImFunctional`,
  `shiftedRegularConnectionSuFinTwo`, `exists_nontrivial_isMetricCompatible`,
  `exists_nontrivial_not_isMetricCompatible`.
-/

public section
open MulOpposite

/-! ## Special unitary Lie algebra equivalence with self-adjoint derivations -/

namespace LieAlgebra.Unitary
open scoped Matrix
open TauCeti.BimoduleDerivation

section SuDerivationEquiv
attribute [local instance 100] LieRing.ofAssociativeRing
variable (N : Type*) [Fintype N] [DecidableEq N]

private def suInnerDerivationHom : su N →ₗ⁅ℝ⁆ selfAdjointSubalgebra (Matrix N N ℂ) where
  toFun X := ⟨innerDerivation ℂ (X : Matrix N N ℂ),
    (mem_selfAdjointSubalgebra (Matrix N N ℂ) _).mpr <|
      isSelfAdjoint_innerDerivation_of_star_eq_neg ℂ <| by
        simpa only [Matrix.star_eq_conjTranspose] using conjTranspose_eq_neg_of_mem_su X.2⟩
  map_add' X Y := Subtype.ext <| innerDerivation_add ℂ (X : Matrix N N ℂ) (Y : Matrix N N ℂ)
  map_smul' r X := Subtype.ext <| innerDerivation_smul ℂ r (X : Matrix N N ℂ)
  map_lie' {X Y} :=
    Subtype.ext <| (innerDerivation_lie ℂ (X : Matrix N N ℂ) (Y : Matrix N N ℂ)).symm

private theorem suInnerDerivationHom_bijective [Nonempty N] :
    Function.Bijective (suInnerDerivationHom N) :=
  ⟨fun X Y hXY ↦ Subtype.ext <| TauCeti.Matrix.trace_zero_innerDerivation_unique
      (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
      (trace_eq_zero_of_mem_su X.2) (trace_eq_zero_of_mem_su Y.2) (congrArg Subtype.val hXY),
   fun D ↦ by
    obtain ⟨X, ⟨hXtr, hXskew, hXD⟩, _⟩ :=
      TauCeti.Matrix.existsUnique_trace_zero_skewAdjoint_innerDerivation
        ((mem_selfAdjointSubalgebra (Matrix N N ℂ) D.1).mp D.2)
    exact ⟨⟨X, mem_su.mpr ⟨hXskew, hXtr⟩⟩, Subtype.ext hXD.symm⟩⟩

/-- Canonical real Lie algebra equivalence `su N ≃ₗ⁅ℝ⁆ selfAdjointSubalgebra (Matrix N N ℂ)`,
sending a traceless skew-Hermitian matrix `X` to `innerDerivation ℂ X`. -/
noncomputable def suEquivSelfAdjointDerivation [Nonempty N] :
    su N ≃ₗ⁅ℝ⁆ selfAdjointSubalgebra (Matrix N N ℂ) :=
  LieEquiv.ofBijective (suInnerDerivationHom N) (suInnerDerivationHom_bijective N)

/-- Definitional formula for `suEquivSelfAdjointDerivation` on the underlying derivation. -/
theorem suEquivSelfAdjointDerivation_def [Nonempty N] (X : su N) :
    (suEquivSelfAdjointDerivation N X :
        TauCeti.BimoduleDerivation ℂ (Matrix N N ℂ) (Matrix N N ℂ)) =
      innerDerivation ℂ (X : Matrix N N ℂ) := by rfl

/-- Coercion of `suEquivSelfAdjointDerivation N X` to `BimoduleDerivation`. -/
@[simp, grind =] theorem coe_suEquivSelfAdjointDerivation_apply [Nonempty N] (X : su N) :
    (suEquivSelfAdjointDerivation N X :
        TauCeti.BimoduleDerivation ℂ (Matrix N N ℂ) (Matrix N N ℂ)) =
      innerDerivation ℂ (X : Matrix N N ℂ) := by rfl

/-- Pointwise evaluation of `suEquivSelfAdjointDerivation N X` on a matrix `a`. -/
theorem suEquivSelfAdjointDerivation_apply [Nonempty N] (X : su N) (a : Matrix N N ℂ) :
    (suEquivSelfAdjointDerivation N X :
        TauCeti.BimoduleDerivation ℂ (Matrix N N ℂ) (Matrix N N ℂ)) a =
      (X : Matrix N N ℂ) * a - a * (X : Matrix N N ℂ) := by rfl

/-- Applying `innerDerivation ℂ` to the inverse image of `D` recovers `D`. -/
@[simp, grind =] theorem innerDerivation_suEquivSelfAdjointDerivation_symm [Nonempty N]
    (D : selfAdjointSubalgebra (Matrix N N ℂ)) :
    innerDerivation ℂ ((suEquivSelfAdjointDerivation N).symm D : Matrix N N ℂ) =
      (D : TauCeti.BimoduleDerivation ℂ (Matrix N N ℂ) (Matrix N N ℂ)) :=
  congrArg Subtype.val ((suEquivSelfAdjointDerivation N).apply_symm_apply D)

/-- Characterization of the inverse `(suEquivSelfAdjointDerivation N).symm D = X`. -/
theorem suEquivSelfAdjointDerivation_symm_eq_iff [Nonempty N]
    (D : selfAdjointSubalgebra (Matrix N N ℂ)) (X : su N) :
    (suEquivSelfAdjointDerivation N).symm D = X ↔
      innerDerivation ℂ (X : Matrix N N ℂ) =
        (D : TauCeti.BimoduleDerivation ℂ (Matrix N N ℂ) (Matrix N N ℂ)) :=
  ⟨fun h ↦ by rw [← h]; exact innerDerivation_suEquivSelfAdjointDerivation_symm N D, fun h ↦ by
    have hD : D = suEquivSelfAdjointDerivation N X := Subtype.ext h.symm
    rw [hD, (suEquivSelfAdjointDerivation N).symm_apply_apply]⟩
end SuDerivationEquiv
end LieAlgebra.Unitary

/-! ## Single-derivation affine connections -/

namespace TauCeti.BimoduleDerivation

section SingleConnectionPredicate
variable {R k A M : Type*} [CommSemiring R] [CommSemiring k] [Ring A] [Algebra k A]
  [AddCommGroup M] [Module R M] [Module Aᵐᵒᵖ M]
/-- Predicate asserting that `f : M →ₗ[R] M` satisfies the right Leibniz rule along `D`. -/
def IsDerivationConnection (D : BimoduleDerivation k A A) (f : M →ₗ[R] M) : Prop :=
  ∀ (m : M) (a : A), f (op a • m) = op a • f m + op (D a) • m

/-- Definitional characterization of `IsDerivationConnection`. -/
theorem isDerivationConnection_def (D : BimoduleDerivation k A A) (f : M →ₗ[R] M) :
    IsDerivationConnection D f ↔
      ∀ (m : M) (a : A), f (op a • m) = op a • f m + op (D a) • m := by rfl

/-- An `R`-linear map is a connection along `0` iff it is right `A`-linear. -/
theorem isDerivationConnection_zero_iff (f : M →ₗ[R] M) :
    IsDerivationConnection (0 : BimoduleDerivation k A A) f ↔
      ∀ (m : M) (a : A), f (op a • m) = op a • f m := by simp [isDerivationConnection_def]

/-- The difference of two connections along `D` is right `A`-linear. -/
theorem IsDerivationConnection.sub_op_smul {D : BimoduleDerivation k A A} {f g : M →ₗ[R] M}
    (hf : IsDerivationConnection D f) (hg : IsDerivationConnection D g) (m : M) (a : A) :
    (f - g) (op a • m) = op a • (f - g) m := by
  simp only [LinearMap.sub_apply, hf m a, hg m a, smul_sub]; abel

/-- Adding a right `A`-linear `R`-endomorphism preserves `IsDerivationConnection D`. -/
theorem IsDerivationConnection.add_of_op_smul {D : BimoduleDerivation k A A} {f φ : M →ₗ[R] M}
    (hf : IsDerivationConnection D f) (hφ : ∀ (m : M) (a : A), φ (op a • m) = op a • φ m) :
    IsDerivationConnection D (f + φ) := fun m a ↦ by
  simp only [LinearMap.add_apply, hf m a, hφ m a, smul_add]; abel
end SingleConnectionPredicate

/-- A bundled single-derivation affine connection on a right `A`-module `M` along
`D : BimoduleDerivation k A A`: an `R`-linear map `M →ₗ[R] M` obeying the right Leibniz rule. -/
structure DerivationConnection (R : Type*) {k A : Type*} [CommSemiring R] [CommSemiring k]
    [Ring A] [Algebra k A] (D : BimoduleDerivation k A A) (M : Type*)
    [AddCommGroup M] [Module R M] [Module Aᵐᵒᵖ M] where
  /-- The underlying `R`-linear endomorphism `M →ₗ[R] M`. -/
  toLinearMap : M →ₗ[R] M
  /-- The right Leibniz rule along `D`. -/
  protected leibniz' (m : M) (a : A) :
    toLinearMap (op a • m) = op a • toLinearMap m + op (D a) • m

namespace DerivationConnection
section Basic
variable {R k A M : Type*} [CommSemiring R] [CommSemiring k] [Ring A] [Algebra k A]
  {D : BimoduleDerivation k A A} [AddCommGroup M] [Module R M] [Module Aᵐᵒᵖ M]

/-- Coerce a `DerivationConnection` to its underlying function `M → M`. -/
instance instCoeFun : CoeFun (DerivationConnection R D M) (fun _ ↦ M → M) where
  coe conn := conn.toLinearMap

/-- Two single-derivation connections are equal if they agree pointwise on `M`. -/
@[ext] theorem ext {conn₁ conn₂ : DerivationConnection R D M} (h : ∀ m : M, conn₁ m = conn₂ m) :
    conn₁ = conn₂ := by cases conn₁; cases conn₂; congr; exact LinearMap.ext h

variable (conn : DerivationConnection R D M)
/-- The right Leibniz rule for a `DerivationConnection`. -/
@[simp, grind =] theorem leibniz (m : M) (a : A) :
    conn (op a • m) = op a • conn m + op (D a) • m := conn.leibniz' m a

/-- The right Leibniz rule in terms of `a : Aᵐᵒᵖ`. -/
theorem leibniz_op (m : M) (a : Aᵐᵒᵖ) : conn (a • m) = a • conn m + op (D a.unop) • m := by
  simpa only [op_unop] using conn.leibniz m a.unop

/-- Every bundled `DerivationConnection` satisfies `IsDerivationConnection`. -/
theorem isDerivationConnection : IsDerivationConnection D conn.toLinearMap := conn.leibniz'

/-- Additivity of `conn`. -/
@[simp] theorem map_add (m₁ m₂ : M) : conn (m₁ + m₂) = conn m₁ + conn m₂ :=
  conn.toLinearMap.map_add m₁ m₂

/-- `conn` maps `0` to `0`. -/
@[simp] theorem map_zero : conn 0 = 0 := conn.toLinearMap.map_zero

/-- `conn` preserves negation. -/
@[simp] theorem map_neg (m : M) : conn (-m) = -conn m := conn.toLinearMap.map_neg m

/-- `conn` preserves subtraction. -/
@[simp] theorem map_sub (m₁ m₂ : M) : conn (m₁ - m₂) = conn m₁ - conn m₂ :=
  conn.toLinearMap.map_sub m₁ m₂

/-- `conn` is `R`-homogeneous. -/
theorem map_smul (r : R) (m : M) : conn (r • m) = r • conn m :=
  conn.toLinearMap.map_smul r m

/-- `conn` preserves finite sums. -/
theorem map_sum {ι : Type*} (s : Finset ι) (f : ι → M) :
    conn (∑ i ∈ s, f i) = ∑ i ∈ s, conn (f i) := _root_.map_sum conn.toLinearMap f s

/-- Metric compatibility of a single-derivation connection `conn` with a `*`-Hermitian form `h`. -/
def IsMetricCompatible [StarRing A] (h : StarHermitianForm A M) : Prop :=
  ∀ u v : M, D (h u v) = h (conn u) v + h u (conn v)

/-- Definitional unfolding of `DerivationConnection.IsMetricCompatible`. -/
theorem isMetricCompatible_def [StarRing A] (h : StarHermitianForm A M) :
    conn.IsMetricCompatible h ↔ ∀ u v : M, D (h u v) = h (conn u) v + h u (conn v) := by rfl

/-- Difference form of `DerivationConnection.IsMetricCompatible`. -/
theorem isMetricCompatible_iff_sub [StarRing A] (h : StarHermitianForm A M) :
    conn.IsMetricCompatible h ↔ ∀ u v : M, D (h u v) - h (conn u) v - h u (conn v) = 0 :=
  forall₂_congr fun _ _ ↦ by rw [sub_eq_zero, sub_eq_iff_eq_add, add_comm]
end Basic

section Diff
variable {R k A M : Type*} [CommSemiring R] [CommSemiring k] [Ring A] [Algebra k A]
  {D : BimoduleDerivation k A A} [AddCommGroup M] [Module R M] [Module Aᵐᵒᵖ M]
  (conn₁ conn₂ : DerivationConnection R D M)
/-- The difference `m ↦ conn₁ m - conn₂ m` as a right `A`-linear endomorphism `M →ₗ[Aᵐᵒᵖ] M`. -/
def diffLinear : M →ₗ[Aᵐᵒᵖ] M where
  toFun m := conn₁ m - conn₂ m
  map_add' m₁ m₂ := by simp only [map_add]; abel
  map_smul' a m := by simp only [RingHom.id_apply, leibniz_op, smul_sub]; abel

/-- Definitional unfolding of `diffLinear`. -/
theorem diffLinear_def : (diffLinear conn₁ conn₂ : M → M) = fun m ↦ conn₁ m - conn₂ m := by rfl

/-- Pointwise evaluation of `diffLinear`. -/
@[simp, grind =] theorem diffLinear_apply (m : M) :
    diffLinear conn₁ conn₂ m = conn₁ m - conn₂ m := by rfl

/-- The difference of a connection with itself is zero. -/
@[simp] theorem diffLinear_self (conn : DerivationConnection R D M) : diffLinear conn conn = 0 := by
  ext m; simp

/-- Two connections are equal iff their difference `diffLinear` vanishes. -/
theorem diffLinear_eq_zero_iff : diffLinear conn₁ conn₂ = 0 ↔ conn₁ = conn₂ :=
  ⟨fun h ↦ by
    ext m; have hm := DFunLike.congr_fun h m
    simp only [diffLinear_apply, LinearMap.zero_apply] at hm; exact sub_eq_zero.mp hm,
    by rintro rfl; exact diffLinear_self conn₁⟩

/-- Two single-derivation connections agreeing on a right `A`-spanning set of `M` are equal. -/
theorem ext_of_span_eq_top {conn₁ conn₂ : DerivationConnection R D M} {S : Set M}
    (hspan : Submodule.span Aᵐᵒᵖ S = ⊤) (h : ∀ m ∈ S, conn₁ m = conn₂ m) : conn₁ = conn₂ := by
  rw [← diffLinear_eq_zero_iff]; exact LinearMap.ext_on hspan fun m hm ↦ by simp [h m hm]
end Diff

section AffineShift
variable {R k A M : Type*} [CommSemiring R] [CommSemiring k] [Ring A] [Algebra k A]
  {D : BimoduleDerivation k A A} [AddCommGroup M] [Module R M] [Module Aᵐᵒᵖ M]
  [Algebra R A] [IsScalarTower R Aᵐᵒᵖ M] (conn : DerivationConnection R D M) (φ : M →ₗ[Aᵐᵒᵖ] M)
/-- Shift a connection by a right `A`-linear endomorphism `φ : M →ₗ[Aᵐᵒᵖ] M`. -/
def addRightLinear : DerivationConnection R D M where
  toLinearMap := conn.toLinearMap + φ.restrictScalars R
  leibniz' m a := by
    simp only [LinearMap.add_apply, LinearMap.coe_restrictScalars, leibniz, _root_.map_smul,
      smul_add]; abel

/-- Definitional unfolding of `addRightLinear`. -/
theorem addRightLinear_def :
    (addRightLinear conn φ).toLinearMap = conn.toLinearMap + φ.restrictScalars R := by rfl

/-- Pointwise evaluation of `addRightLinear`. -/
@[simp, grind =] theorem addRightLinear_apply (m : M) :
    addRightLinear conn φ m = conn m + φ m := by rfl

/-- Shifting by `diffLinear conn₁ conn₂` translates `conn₂` to `conn₁`. -/
@[simp] theorem addRightLinear_diffLinear (conn₁ conn₂ : DerivationConnection R D M) :
    addRightLinear conn₂ (diffLinear conn₁ conn₂) = conn₁ := by ext m; simp

/-- Taking the difference after shifting by `φ` recovers `φ`. -/
@[simp] theorem diffLinear_addRightLinear : diffLinear (addRightLinear conn φ) conn = φ := by
  ext m; simp
end AffineShift
end DerivationConnection

/-! ## Parameterized families of affine connections -/

/-- A family of affine connections on a right `A`-module `M` parameterized `R`-linearly by
`π : g →ₗ[R] BimoduleDerivation k A A`. For each `x : g`, `conn x : M →ₗ[R] M` satisfies the
right Leibniz rule along `π x`. -/
structure ConnectionFamily {R k A g : Type*} [CommSemiring R] [CommSemiring k] [Ring A]
    [Algebra k A] [Module R A] [SMulCommClass k R A] [SMulCommClass R A A]
    [SMulCommClass R Aᵐᵒᵖ A] [AddCommGroup g] [Module R g]
    (π : g →ₗ[R] BimoduleDerivation k A A) (M : Type*)
    [AddCommGroup M] [Module R M] [Module Aᵐᵒᵖ M] where
  /-- The `R`-linear map assigning to each `x : g` an `R`-linear endomorphism of `M`. -/
  toLinearMap : g →ₗ[R] (M →ₗ[R] M)
  /-- The right Leibniz rule along `π x` for each `x : g`. -/
  protected leibniz' (x : g) (m : M) (a : A) :
    toLinearMap x (op a • m) = op a • toLinearMap x m + op (π x a) • m

namespace ConnectionFamily
section Basic
variable {R k A g M : Type*} [CommSemiring R] [CommSemiring k] [Ring A] [Algebra k A]
  [Module R A] [SMulCommClass k R A] [SMulCommClass R A A] [SMulCommClass R Aᵐᵒᵖ A]
  [AddCommGroup g] [Module R g] {π : g →ₗ[R] BimoduleDerivation k A A}
  [AddCommGroup M] [Module R M] [Module Aᵐᵒᵖ M]

/-- Coerce `ConnectionFamily π M` to `g → M →ₗ[R] M`, enabling both `conn x` and `conn x m`. -/
instance instCoeFun : CoeFun (ConnectionFamily π M) (fun _ ↦ g → M →ₗ[R] M) where
  coe conn := conn.toLinearMap

/-- Two `ConnectionFamily`s are equal if they agree for all `x : g` and `m : M`. -/
@[ext] theorem ext {conn₁ conn₂ : ConnectionFamily π M}
    (h : ∀ x m, conn₁ x m = conn₂ x m) : conn₁ = conn₂ := by
  cases conn₁; cases conn₂; congr; exact LinearMap.ext fun x ↦ LinearMap.ext (h x)

variable (conn : ConnectionFamily π M)
/-- Evaluation of `conn.toLinearMap` equals the coercion `conn`. -/
@[simp, grind =] theorem coe_toLinearMap (x : g) : conn.toLinearMap x = conn x := by rfl

/-- The right Leibniz rule for a `ConnectionFamily`. -/
@[simp, grind =] theorem leibniz (x : g) (m : M) (a : A) :
    conn x (op a • m) = op a • conn x m + op (π x a) • m := conn.leibniz' x m a

/-- The right Leibniz rule in terms of `a : Aᵐᵒᵖ`. -/
theorem leibniz_op (x : g) (m : M) (a : Aᵐᵒᵖ) :
    conn x (a • m) = a • conn x m + op (π x a.unop) • m := by
  simpa only [op_unop] using conn.leibniz x m a.unop

/-- Specialize a `ConnectionFamily π M` at a single direction `x : g`. -/
def toDerivationConnection (x : g) : DerivationConnection R (π x) M := ⟨conn x, conn.leibniz' x⟩

/-- Definitional unfolding of `toDerivationConnection`. -/
theorem toDerivationConnection_def (x : g) :
    (conn.toDerivationConnection x).toLinearMap = conn x := by rfl

/-- Pointwise evaluation of `toDerivationConnection`. -/
@[simp, grind =] theorem toDerivationConnection_apply (x : g) (m : M) :
    conn.toDerivationConnection x m = conn x m := by rfl

/-- Additivity of `conn` in `g`. -/
theorem map_add_left (x y : g) (m : M) : conn (x + y) m = conn x m + conn y m :=
  DFunLike.congr_fun (conn.toLinearMap.map_add x y) m

/-- Zero direction maps every vector to `0`. -/
theorem map_zero_left (m : M) : conn 0 m = 0 :=
  DFunLike.congr_fun conn.toLinearMap.map_zero m

/-- Negation in `g`. -/
theorem map_neg_left (x : g) (m : M) : conn (-x) m = -conn x m :=
  DFunLike.congr_fun (conn.toLinearMap.map_neg x) m

/-- Subtraction in `g`. -/
theorem map_sub_left (x y : g) (m : M) : conn (x - y) m = conn x m - conn y m :=
  DFunLike.congr_fun (conn.toLinearMap.map_sub x y) m

/-- Scalar homogeneity in `g`. -/
theorem map_smul_left (r : R) (x : g) (m : M) : conn (r • x) m = r • conn x m :=
  DFunLike.congr_fun (conn.toLinearMap.map_smul r x) m

/-- Finite sums in `g`. -/
theorem map_sum_left {ι : Type*} (s : Finset ι) (f : ι → g) (m : M) :
    conn (∑ i ∈ s, f i) m = ∑ i ∈ s, conn (f i) m := by
  simpa only [LinearMap.sum_apply] using DFunLike.congr_fun (_root_.map_sum conn.toLinearMap f s) m

/-- Additivity of `conn x` in `M`. -/
theorem map_add_right (x : g) (m₁ m₂ : M) : conn x (m₁ + m₂) = conn x m₁ + conn x m₂ :=
  (conn x).map_add m₁ m₂

/-- `conn x` sends `0` to `0`. -/
theorem map_zero_right (x : g) : conn x 0 = 0 := (conn x).map_zero

/-- `conn x` preserves negation. -/
theorem map_neg_right (x : g) (m : M) : conn x (-m) = -conn x m := (conn x).map_neg m

/-- `conn x` preserves subtraction. -/
theorem map_sub_right (x : g) (m₁ m₂ : M) : conn x (m₁ - m₂) = conn x m₁ - conn x m₂ :=
  (conn x).map_sub m₁ m₂

/-- `conn x` is `R`-homogeneous in `M`. -/
theorem map_smul_right (x : g) (r : R) (m : M) : conn x (r • m) = r • conn x m :=
  (conn x).map_smul r m

/-- `conn x` preserves finite sums in `M`. -/
theorem map_sum_right {ι : Type*} (x : g) (s : Finset ι) (f : ι → M) :
    conn x (∑ i ∈ s, f i) = ∑ i ∈ s, conn x (f i) := _root_.map_sum (conn x) f s
end Basic

section Diff
variable {R k A g M : Type*} [CommSemiring R] [CommSemiring k] [Ring A] [Algebra k A]
  [Module R A] [SMulCommClass k R A] [SMulCommClass R A A] [SMulCommClass R Aᵐᵒᵖ A]
  [AddCommGroup g] [Module R g] {π : g →ₗ[R] BimoduleDerivation k A A}
  [AddCommGroup M] [Module R M] [Module Aᵐᵒᵖ M] (conn₁ conn₂ : ConnectionFamily π M)
/-- Difference `m ↦ conn₁ x m - conn₂ x m` as a right `A`-linear endomorphism `M →ₗ[Aᵐᵒᵖ] M`. -/
def diffEnd (x : g) : M →ₗ[Aᵐᵒᵖ] M :=
  (conn₁.toDerivationConnection x).diffLinear (conn₂.toDerivationConnection x)

/-- Definitional unfolding of `diffEnd`. -/
theorem diffEnd_def (x : g) :
    (diffEnd conn₁ conn₂ x : M → M) = fun m ↦ conn₁ x m - conn₂ x m := by rfl

/-- Pointwise evaluation of `diffEnd`. -/
@[simp, grind =] theorem diffEnd_apply (x : g) (m : M) :
    diffEnd conn₁ conn₂ x m = conn₁ x m - conn₂ x m := by rfl

/-- The difference of a connection family with itself is zero. -/
@[simp] theorem diffEnd_self (conn : ConnectionFamily π M) (x : g) : diffEnd conn conn x = 0 := by
  ext m; simp

/-- Two connection families are equal iff `diffEnd conn₁ conn₂ x = 0` for all `x`. -/
theorem diffEnd_eq_zero_iff : (∀ x : g, diffEnd conn₁ conn₂ x = 0) ↔ conn₁ = conn₂ :=
  ⟨fun h ↦ by
    ext x m; have hm := DFunLike.congr_fun (h x) m
    simp only [diffEnd_apply, LinearMap.zero_apply] at hm; exact sub_eq_zero.mp hm,
    by rintro rfl x; exact diffEnd_self conn₁ x⟩

/-- Two connection families agreeing on `R`-spanning `Sg` and `Aᵐᵒᵖ`-spanning `SM` are equal. -/
theorem ext_of_span_eq_top {conn₁ conn₂ : ConnectionFamily π M} {Sg : Set g} {SM : Set M}
    (hg : Submodule.span R Sg = ⊤) (hM : Submodule.span Aᵐᵒᵖ SM = ⊤)
    (h : ∀ x ∈ Sg, ∀ m ∈ SM, conn₁ x m = conn₂ x m) : conn₁ = conn₂ := by
  have heq : conn₁.toLinearMap = conn₂.toLinearMap :=
    LinearMap.ext_on hg fun x hx ↦ congrArg DerivationConnection.toLinearMap <|
      DerivationConnection.ext_of_span_eq_top (conn₁ := conn₁.toDerivationConnection x)
        (conn₂ := conn₂.toDerivationConnection x) hM (h x hx)
  cases conn₁; cases conn₂; congr

/-- The `R`-linear family of right `A`-linear endomorphisms `x ↦ diffEnd conn₁ conn₂ x`. -/
def diffEndLinear [SMulCommClass Aᵐᵒᵖ R M] : g →ₗ[R] (M →ₗ[Aᵐᵒᵖ] M) where
  toFun := diffEnd conn₁ conn₂
  map_add' x y := by ext m; simp only [diffEnd_apply, map_add_left, LinearMap.add_apply]; abel
  map_smul' r x := by
    ext m; simp only [diffEnd_apply, map_smul_left, LinearMap.smul_apply, RingHom.id_apply,
      smul_sub]

/-- Definitional unfolding of `diffEndLinear`. -/
theorem diffEndLinear_def [SMulCommClass Aᵐᵒᵖ R M] (x : g) :
    diffEndLinear conn₁ conn₂ x = diffEnd conn₁ conn₂ x := by rfl

/-- Pointwise evaluation of `diffEndLinear`. -/
@[simp, grind =] theorem diffEndLinear_apply [SMulCommClass Aᵐᵒᵖ R M] (x : g) :
    diffEndLinear conn₁ conn₂ x = diffEnd conn₁ conn₂ x := by rfl
end Diff

section AffineShift
variable {R k A g M : Type*} [CommSemiring R] [CommSemiring k] [Ring A] [Algebra k A]
  [Algebra R A] [SMulCommClass k R A] [AddCommGroup g] [Module R g]
  {π : g →ₗ[R] BimoduleDerivation k A A} [AddCommGroup M] [Module R M] [Module Aᵐᵒᵖ M]
  [IsScalarTower R Aᵐᵒᵖ M] [SMulCommClass Aᵐᵒᵖ R M]
  (conn : ConnectionFamily π M) (Φ : g →ₗ[R] (M →ₗ[Aᵐᵒᵖ] M))
/-- Shift `conn` by an `R`-linear family of right `A`-linear endomorphisms `Φ`. -/
def addEnd : ConnectionFamily π M where
  toLinearMap :=
    { toFun := fun x ↦ conn x + (Φ x).restrictScalars R
      map_add' := fun x y ↦ by
        ext m; simp only [LinearMap.add_apply, _root_.map_add, LinearMap.coe_restrictScalars]; abel
      map_smul' := fun r x ↦ by
        ext m; simp only [LinearMap.add_apply, _root_.map_smul, LinearMap.smul_apply,
          LinearMap.coe_restrictScalars, RingHom.id_apply, smul_add] }
  leibniz' x m a := by
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, LinearMap.coe_restrictScalars,
      leibniz, _root_.map_smul, smul_add]; abel

/-- Definitional unfolding of `addEnd`. -/
theorem addEnd_def (x : g) (m : M) : addEnd conn Φ x m = conn x m + Φ x m := by rfl

/-- Pointwise evaluation of `addEnd`. -/
@[simp, grind =] theorem addEnd_apply (x : g) (m : M) :
    addEnd conn Φ x m = conn x m + Φ x m := by rfl

/-- Shifting by zero fixes `conn`. -/
@[simp] theorem addEnd_zero : addEnd conn 0 = conn := by ext x m; simp

/-- Shifting `conn₂` by `diffEndLinear conn₁ conn₂` yields `conn₁`. -/
@[simp] theorem addEnd_diffEndLinear (conn₁ conn₂ : ConnectionFamily π M) :
    addEnd conn₂ (diffEndLinear conn₁ conn₂) = conn₁ := by ext x m; simp

/-- Taking the difference after shifting `conn` by `Φ` recovers `Φ`. -/
@[simp] theorem diffEndLinear_addEnd : diffEndLinear (addEnd conn Φ) conn = Φ := by ext x m; simp
end AffineShift

/-! ### Canonical connections: regular, free (`ι → A`), and Grassmann -/

section Constructors
variable {R k A g : Type*} [CommSemiring R] [CommSemiring k] [Ring A] [Algebra k A]
  [Module R A] [SMul R k] [IsScalarTower R k A] [SMulCommClass k R A]
  [SMulCommClass R A A] [SMulCommClass R Aᵐᵒᵖ A] [AddCommGroup g] [Module R g]

/-- The canonical connection family on `A` as a right `A`-module, `(x, a) ↦ π x a`. -/
def regularConnection (π : g →ₗ[R] BimoduleDerivation k A A) : ConnectionFamily π A where
  toLinearMap :=
    { toFun := fun x ↦ ⟨⟨fun a ↦ π x a, fun a b ↦ _root_.map_add (π x) a b⟩,
        fun r a ↦ (π x).map_smul_of_tower r a⟩
      map_add' := fun x y ↦ by ext a; simp
      map_smul' := fun r x ↦ by ext a; simp }
  leibniz' x m a := by
    change π x (m * a) = (π x m) * a + m * π x a; rw [(π x).leibniz_mul m a, add_comm]

/-- Definitional unfolding of `regularConnection`. -/
theorem regularConnection_def (π : g →ₗ[R] BimoduleDerivation k A A) (x : g) (a : A) :
    regularConnection π x a = π x a := by rfl

/-- Evaluation of `regularConnection`. -/
@[simp, grind =] theorem regularConnection_apply (π : g →ₗ[R] BimoduleDerivation k A A)
    (x : g) (a : A) : regularConnection π x a = π x a := by rfl

/-- The canonical product connection family on `ι → A`, `(x, f) ↦ fun i ↦ π x (f i)`. -/
def piConnection (ι : Type*) (π : g →ₗ[R] BimoduleDerivation k A A) :
    ConnectionFamily π (ι → A) where
  toLinearMap :=
    { toFun := fun x ↦ ⟨⟨fun f i ↦ π x (f i),
        fun f₁ f₂ ↦ funext fun i ↦ _root_.map_add (π x) (f₁ i) (f₂ i)⟩,
        fun r f ↦ funext fun i ↦ (π x).map_smul_of_tower r (f i)⟩
      map_add' := fun x y ↦ by ext f i; simp
      map_smul' := fun r x ↦ by ext f i; simp }
  leibniz' x f a := by
    ext i; change π x (f i * a) = (π x (f i)) * a + f i * π x a
    rw [(π x).leibniz_mul (f i) a, add_comm]

/-- Definitional unfolding of `piConnection`. -/
theorem piConnection_def (ι : Type*) (π : g →ₗ[R] BimoduleDerivation k A A) (x : g)
    (f : ι → A) (i : ι) : piConnection ι π x f i = π x (f i) := by rfl

/-- Evaluation of `piConnection`. -/
@[simp, grind =] theorem piConnection_apply (ι : Type*) (π : g →ₗ[R] BimoduleDerivation k A A)
    (x : g) (f : ι → A) (i : ι) : piConnection ι π x f i = π x (f i) := by rfl
end Constructors

section GrassmannHelpers
variable {R A M : Type*} [CommSemiring R] [Ring A] [Algebra R A]
  [AddCommGroup M] [Module R M] [Module Aᵐᵒᵖ M] [IsScalarTower R Aᵐᵒᵖ M]

private theorem op_smul_eq_smul_op (r : R) (a : A) (m : M) :
    op (r • a) • m = r • (op a • m) := by
  rw [show r • a = a * algebraMap R A r by rw [Algebra.smul_def, Algebra.commutes],
    op_mul, mul_smul, ← MulOpposite.algebraMap_apply, algebraMap_smul]

private theorem coord_smul {ι : Type*} (ν : M →ₗ[Aᵐᵒᵖ] (ι → A)) (r : R) (m : M) (i : ι) :
    ν (r • m) i = r • ν m i := by
  have hm : r • m = op (algebraMap R A r) • m := by
    rw [← MulOpposite.algebraMap_apply (R := R) (A := A) r, algebraMap_smul]
  rw [hm, ν.map_smul, Pi.smul_apply, MulOpposite.smul_eq_mul_unop, unop_op, ← Algebra.commutes,
    ← Algebra.smul_def]

private theorem op_smul_comm_scalar (r : R) (a : Aᵐᵒᵖ) (m : M) :
    a • (r • m) = r • (a • m) := by
  have hr : ∀ w : M, r • w = op (algebraMap R A r) • w := fun w ↦ by
    rw [← MulOpposite.algebraMap_apply (R := R) (A := A) r, algebraMap_smul]
  rw [hr m, hr (a • m), smul_smul, smul_smul, ← op_unop a, ← op_mul, ← op_mul,
    Algebra.commutes r a.unop]
end GrassmannHelpers

section Grassmann
variable {R k A g M : Type*} [CommSemiring R] [CommSemiring k] [Ring A] [Algebra k A]
  [Algebra R A] [SMul R k] [IsScalarTower R k A] [SMulCommClass k R A]
  [AddCommGroup g] [Module R g] [AddCommGroup M] [Module R M] [Module Aᵐᵒᵖ M]
  [IsScalarTower R Aᵐᵒᵖ M] (π : g →ₗ[R] BimoduleDerivation k A A)

/-- The Grassmann connection family on a right `A`-module `M` induced by a finite splitting
`(e : ι → M, ν : M →ₗ[Aᵐᵒᵖ] (ι → A))` with `∀ m, ∑ i, op (ν m i) • e i = m`. -/
def grassmannConnection {ι : Type*} [Fintype ι] (e : ι → M) (ν : M →ₗ[Aᵐᵒᵖ] (ι → A))
    (hsplit : ∀ m : M, ∑ i : ι, op (ν m i) • e i = m) : ConnectionFamily π M where
  toLinearMap :=
    { toFun := fun x ↦
        ⟨⟨fun m ↦ ∑ i : ι, op (π x (ν m i)) • e i, fun m₁ m₂ ↦ by
          simp only [_root_.map_add, Pi.add_apply, op_add, add_smul, Finset.sum_add_distrib]⟩,
         fun r m ↦ by
          simp only [RingHom.id_apply, coord_smul, (π x).map_smul_of_tower, op_smul_eq_smul_op,
            Finset.smul_sum]⟩
      map_add' := fun x y ↦ by
        ext m; simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, π.map_add,
          add_apply, op_add, add_smul, Finset.sum_add_distrib]
      map_smul' := fun r x ↦ by
        ext m; simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, RingHom.id_apply,
          π.map_smul, smul_apply, op_smul_eq_smul_op, Finset.smul_sum] }
  leibniz' x m a := by
    have hcoord : ∀ i : ι, ν (op a • m) i = ν m i * a := fun i ↦ by rw [ν.map_smul]; rfl
    change ∑ i : ι, op (π x (ν (op a • m) i)) • e i =
      op a • (∑ i : ι, op (π x (ν m i)) • e i) + op (π x a) • m
    rw [Finset.sum_congr rfl fun i _ ↦ by
      rw [hcoord i, (π x).leibniz_mul, add_comm, op_add, add_smul, op_mul, op_mul, mul_smul,
        mul_smul], Finset.sum_add_distrib, ← Finset.smul_sum, ← Finset.smul_sum, hsplit m]

/-- Definitional unfolding of `grassmannConnection`. -/
theorem grassmannConnection_def {ι : Type*} [Fintype ι] (e : ι → M) (ν : M →ₗ[Aᵐᵒᵖ] (ι → A))
    (hsplit : ∀ m : M, ∑ i : ι, op (ν m i) • e i = m) (x : g) (m : M) :
    grassmannConnection π e ν hsplit x m = ∑ i : ι, op (π x (ν m i)) • e i := by rfl

/-- Evaluation of `grassmannConnection`. -/
@[simp, grind =] theorem grassmannConnection_apply {ι : Type*} [Fintype ι] (e : ι → M)
    (ν : M →ₗ[Aᵐᵒᵖ] (ι → A)) (hsplit : ∀ m : M, ∑ i : ι, op (ν m i) • e i = m) (x : g) (m : M) :
    grassmannConnection π e ν hsplit x m = ∑ i : ι, op (π x (ν m i)) • e i := by rfl

/-- Every finitely generated projective right `A`-module admits a `ConnectionFamily π M`. -/
theorem exists_connectionFamily_of_projective [Module.Finite Aᵐᵒᵖ M] [Module.Projective Aᵐᵒᵖ M] :
    Nonempty (ConnectionFamily π M) := by
  obtain ⟨s, hs⟩ := Module.Finite.fg_top (R := Aᵐᵒᵖ) (M := M)
  have hgen : Submodule.span Aᵐᵒᵖ (Set.range (Subtype.val : s → M)) = ⊤ := by
    simpa only [Subtype.range_coe_subtype, Finset.setOfPred_mem] using hs
  obtain ⟨ν, hsplit⟩ := StarHermitianForm.exists_rightSplit_of_projective (e := Subtype.val) hgen
  exact ⟨grassmannConnection π Subtype.val ν hsplit⟩
end Grassmann

/-! ### Metric compatibility and metric defect -/

section MetricCompatibility
variable {R k A g M : Type*} [CommSemiring R] [CommSemiring k] [Ring A] [StarRing A] [Algebra k A]
  [Module R A] [SMulCommClass k R A] [SMulCommClass R A A] [SMulCommClass R Aᵐᵒᵖ A]
  [AddCommGroup g] [Module R g] {π : g →ₗ[R] BimoduleDerivation k A A}
  [AddCommGroup M] [Module R M] [Module Aᵐᵒᵖ M]
  (h : StarHermitianForm A M) (conn : ConnectionFamily π M)

/-- Metric compatibility of a connection family `conn` with a `*`-Hermitian form `h`. -/
def IsMetricCompatible : Prop :=
  ∀ (x : g) (u v : M), π x (h u v) = h (conn x u) v + h u (conn x v)

/-- Definitional unfolding of `ConnectionFamily.IsMetricCompatible`. -/
theorem isMetricCompatible_def :
    conn.IsMetricCompatible h ↔
      ∀ (x : g) (u v : M), π x (h u v) = h (conn x u) v + h u (conn x v) := by rfl

/-- A connection family is metric-compatible iff each directional connection is. -/
theorem isMetricCompatible_iff_toDerivationConnection :
    conn.IsMetricCompatible h ↔ ∀ x : g, (conn.toDerivationConnection x).IsMetricCompatible h := by
  rfl

/-- The metric defect `v ↦ π x (h u v) - h (conn x u) v - h u (conn x v)` as a right `A`-linear
functional `M →ₗ[Aᵐᵒᵖ] A`. -/
def metricDefect (x : g) (u : M) : M →ₗ[Aᵐᵒᵖ] A where
  toFun v := π x (h u v) - h (conn x u) v - h u (conn x v)
  map_add' v₁ v₂ := by simp only [h.add_right, _root_.map_add]; abel
  map_smul' a v := by
    simp only [RingHom.id_apply, MulOpposite.smul_eq_mul_unop]
    rw [h.smul_right_op, (π x).leibniz_mul, h.smul_right_op, conn.leibniz_op, h.add_right,
      h.smul_right_op, h.op_smul_right, sub_mul, sub_mul]; abel

/-- Definitional unfolding of `metricDefect`. -/
theorem metricDefect_def (x : g) (u : M) :
    (metricDefect h conn x u : M → A) =
      fun v ↦ π x (h u v) - h (conn x u) v - h u (conn x v) := by rfl

/-- Pointwise evaluation of `metricDefect`. -/
@[simp, grind =] theorem metricDefect_apply (x : g) (u v : M) :
    metricDefect h conn x u v = π x (h u v) - h (conn x u) v - h u (conn x v) := by rfl

/-- Metric compatibility is equivalent to the vanishing of `metricDefect`. -/
theorem isMetricCompatible_iff_metricDefect_eq_zero :
    conn.IsMetricCompatible h ↔ ∀ (x : g) (u : M), metricDefect h conn x u = 0 :=
  ⟨fun hmc x u ↦ by ext v; simp only [metricDefect_apply, LinearMap.zero_apply, hmc x u v]; abel,
    fun h0 x u v ↦ by
      have hv := DFunLike.congr_fun (h0 x u) v
      simp only [metricDefect_apply, LinearMap.zero_apply] at hv
      rw [sub_eq_zero, sub_eq_iff_eq_add] at hv; rw [hv, add_comm]⟩

/-- `metricDefect` is additive in `u`. -/
@[simp] theorem metricDefect_add_mid (x : g) (u₁ u₂ : M) :
    metricDefect h conn x (u₁ + u₂) = metricDefect h conn x u₁ + metricDefect h conn x u₂ := by
  ext v; simp only [metricDefect_apply, LinearMap.add_apply, h.add_left, _root_.map_add]; abel

/-- `metricDefect` vanishes at `u = 0`. -/
@[simp] theorem metricDefect_zero_mid (x : g) : metricDefect h conn x 0 = 0 := by ext v; simp

/-- `metricDefect` is additive in `x`. -/
@[simp] theorem metricDefect_add_left (x y : g) (u : M) :
    metricDefect h conn (x + y) u = metricDefect h conn x u + metricDefect h conn y u := by
  ext v; simp only [metricDefect_apply, LinearMap.add_apply, π.map_add, add_apply, map_add_left,
    h.add_left, h.add_right]; abel

/-- `metricDefect` vanishes at `x = 0`. -/
@[simp] theorem metricDefect_zero_left (u : M) : metricDefect h conn 0 u = 0 := by ext v; simp

/-- When `π x` is self-adjoint, `metricDefect` is conjugate-symmetric in `(u, v)`. -/
theorem star_metricDefect [StarRing k] [StarModule k A] {x : g} (hx : IsSelfAdjoint (π x))
    (u v : M) : star (metricDefect h conn x u v) = metricDefect h conn x v u := by
  have hx' : ∀ a : A, star (π x a) = π x (star a) := fun a ↦
    ((isSelfAdjoint_iff_apply (π x)).mp hx a).symm
  simp only [metricDefect_apply, star_sub, hx', h.star_apply]; abel

/-- When `π x` is self-adjoint, `metricDefect` is conjugate right `A`-linear in `u`. -/
theorem metricDefect_op_smul_mid [StarRing k] [StarModule k A] {x : g} (hx : IsSelfAdjoint (π x))
    (u v : M) (a : A) :
    metricDefect h conn x (op a • u) v = star a * metricDefect h conn x u v := by
  have hx' : π x (star a) = star (π x a) := (isSelfAdjoint_iff_apply (π x)).mp hx a
  simp only [metricDefect_apply, h.op_smul_left, conn.leibniz, h.add_left, (π x).leibniz_mul, hx',
    mul_sub]; abel
end MetricCompatibility

section MetricCompatibilityAlgebra
variable {R k A g M : Type*} [CommSemiring R] [CommSemiring k] [Ring A] [StarRing A] [Algebra k A]
  [Algebra R A] [SMulCommClass k R A] [AddCommGroup g] [Module R g]
  {π : g →ₗ[R] BimoduleDerivation k A A} [AddCommGroup M] [Module R M] [Module Aᵐᵒᵖ M]
  [IsScalarTower R Aᵐᵒᵖ M]

/-- For trivial-star central scalars `R`, `metricDefect` is `R`-homogeneous in `x`. -/
theorem metricDefect_smul_left [Star R] [TrivialStar R] [StarModule R A]
    (h : StarHermitianForm A M) (conn : ConnectionFamily π M) (r : R) (x : g) (u v : M) :
    metricDefect h conn (r • x) u v = r • metricDefect h conn x u v := by
  simp only [metricDefect_apply, π.map_smul, smul_apply, map_smul_left, h.smul_left, h.smul_right,
    star_trivial, smul_sub]

/-- A shifted connection `addEnd conn Φ` from a metric-compatible `conn` is metric-compatible iff
`Φ x` is skew-adjoint with respect to `h`. -/
theorem isMetricCompatible_addEnd_iff [SMulCommClass Aᵐᵒᵖ R M] (h : StarHermitianForm A M)
    {conn : ConnectionFamily π M} (hconn : conn.IsMetricCompatible h)
    (Φ : g →ₗ[R] (M →ₗ[Aᵐᵒᵖ] M)) :
    (addEnd conn Φ).IsMetricCompatible h ↔
      ∀ (x : g) (u v : M), h (Φ x u) v + h u (Φ x v) = 0 := by
  refine forall₃_congr fun x u v ↦ ?_
  simp only [addEnd_apply, h.add_left, h.add_right, hconn x u v]
  constructor
  · intro heq
    exact add_left_cancel <| (by abel :
      (h (conn x u) v + h u (conn x v)) + (h (Φ x u) v + h u (Φ x v)) =
        (h (conn x u) v + h (Φ x u) v) + (h u (conn x v) + h u (Φ x v))).trans <|
      heq.symm.trans (add_zero _).symm
  · intro hskew
    calc h (conn x u) v + h u (conn x v)
        = (h (conn x u) v + h u (conn x v)) + (h (Φ x u) v + h u (Φ x v)) := by rw [hskew, add_zero]
      _ = _ := by abel

/-- Metric compatibility along self-adjoint derivations can be checked on spanning sets of `g`
and `M`. -/
theorem isMetricCompatible_iff_span [StarRing k] [StarModule k A] [Star R] [TrivialStar R]
    [StarModule R A] (h : StarHermitianForm A M) (conn : ConnectionFamily π M)
    (hsa : ∀ x : g, IsSelfAdjoint (π x)) {Sg : Set g} {SM : Set M}
    (hg : Submodule.span R Sg = ⊤) (hM : Submodule.span Aᵐᵒᵖ SM = ⊤) :
    conn.IsMetricCompatible h ↔
      ∀ x ∈ Sg, ∀ u ∈ SM, ∀ v ∈ SM, π x (h u v) = h (conn x u) v + h u (conn x v) := by
  refine ⟨fun hmc x _ u _ v _ ↦ hmc x u v, fun hgen ↦ ?_⟩
  rw [isMetricCompatible_iff_metricDefect_eq_zero]
  have hvan_u : ∀ x ∈ Sg, ∀ u : M, metricDefect h conn x u = 0 := fun x hx u ↦ by
    have hu : u ∈ Submodule.span Aᵐᵒᵖ SM := hM ▸ Submodule.mem_top
    induction hu using Submodule.span_induction with
    | mem u hu =>
      refine LinearMap.ext_on hM fun v hv ↦ ?_
      simp only [metricDefect_apply, LinearMap.zero_apply, hgen x hx u hu v hv]; abel
    | zero => exact metricDefect_zero_mid h conn x
    | add u₁ u₂ _ _ ih₁ ih₂ => rw [metricDefect_add_mid, ih₁, ih₂, add_zero]
    | smul a m _ ihm =>
      ext v; have h1 := metricDefect_op_smul_mid h conn (hsa x) m v a.unop
      simpa only [op_unop, DFunLike.congr_fun ihm v, LinearMap.zero_apply, mul_zero] using h1
  intro x
  have hx : x ∈ Submodule.span R Sg := hg ▸ Submodule.mem_top
  induction hx using Submodule.span_induction with
  | mem x hx => exact hvan_u x hx
  | zero => exact metricDefect_zero_left h conn
  | add x₁ x₂ _ _ ih₁ ih₂ => intro u; rw [metricDefect_add_left, ih₁ u, ih₂ u, add_zero]
  | smul r y _ ihy =>
    intro u; ext v
    rw [metricDefect_smul_left, DFunLike.congr_fun (ihy u) v, LinearMap.zero_apply, smul_zero]

/-- Metric compatibility along self-adjoint derivations can be checked on a basis of `g` and a
right `A`-spanning set of `M`. -/
theorem isMetricCompatible_iff_basis [StarRing k] [StarModule k A] [Star R] [TrivialStar R]
    [StarModule R A] (h : StarHermitianForm A M) (conn : ConnectionFamily π M)
    (hsa : ∀ x : g, IsSelfAdjoint (π x)) {ι : Type*} (b : Module.Basis ι R g) {SM : Set M}
    (hM : Submodule.span Aᵐᵒᵖ SM = ⊤) :
    conn.IsMetricCompatible h ↔
      ∀ (i : ι), ∀ u ∈ SM, ∀ v ∈ SM,
        π (b i) (h u v) = h (conn (b i) u) v + h u (conn (b i) v) := by
  rw [isMetricCompatible_iff_span h conn hsa b.span_eq hM]
  exact ⟨fun H i u hu v hv ↦ H (b i) ⟨i, rfl⟩ u hu v hv,
    by rintro H _ ⟨i, rfl⟩ u hu v hv; exact H i u hu v hv⟩
end MetricCompatibilityAlgebra

section CanonicalMetricCompatibility
variable {R k A g : Type*} [CommSemiring R] [CommSemiring k] [Ring A] [StarRing A] [StarRing k]
  [Algebra k A] [StarModule k A] [Module R A] [SMul R k] [IsScalarTower R k A]
  [SMulCommClass k R A] [SMulCommClass R A A] [SMulCommClass R Aᵐᵒᵖ A]
  [AddCommGroup g] [Module R g]
/-- `regularConnection π` is metric-compatible with `StarHermitianForm.self A` when `π` lands in
self-adjoint derivations. -/
theorem isMetricCompatible_regularConnection (π : g →ₗ[R] BimoduleDerivation k A A)
    (hsa : ∀ x : g, IsSelfAdjoint (π x)) :
    (regularConnection π).IsMetricCompatible (StarHermitianForm.self A) := fun x u v ↦ by
  simp only [StarHermitianForm.self_apply, regularConnection_apply, (π x).leibniz_mul,
    (isSelfAdjoint_iff_apply (π x)).mp (hsa x) u, add_comm]

/-- `piConnection ι π` is metric-compatible with `StarHermitianForm.pi A ι` when `π` lands in
self-adjoint derivations. -/
theorem isMetricCompatible_piConnection (ι : Type*) [Fintype ι]
    (π : g →ₗ[R] BimoduleDerivation k A A) (hsa : ∀ x : g, IsSelfAdjoint (π x)) :
    (piConnection ι π).IsMetricCompatible (StarHermitianForm.pi A ι) := fun x u v ↦ by
  simp only [StarHermitianForm.pi_apply, piConnection_apply, _root_.map_sum,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [(π x).leibniz_mul, (isSelfAdjoint_iff_apply (π x)).mp (hsa x) (u i), add_comm]
end CanonicalMetricCompatibility

/-! ### Basis-free symmetrization theorem (Arnlind–Wilson Corollary 3.7) -/

section MetricDefectEnd
variable {R k A g M : Type*} [CommSemiring R] [CommSemiring k] [StarRing k] [Ring A] [StarRing A]
  [Algebra k A] [StarModule k A] [Module R A] [SMulCommClass k R A] [SMulCommClass R A A]
  [SMulCommClass R Aᵐᵒᵖ A] [AddCommGroup g] [Module R g] {π : g →ₗ[R] BimoduleDerivation k A A}
  [AddCommGroup M] [Module R M] [Module Aᵐᵒᵖ M]
  (h : StarHermitianForm A M) (hh : h.IsInvertible) (conn₀ : ConnectionFamily π M)
  (hsa : ∀ x : g, IsSelfAdjoint (π x))

/-- The dual endomorphism `A_x u = hh.dualInv (metricDefect h conn₀ x u)` measuring the failure of
metric compatibility of `conn₀` with respect to an invertible `*`-Hermitian form `h`. -/
noncomputable def metricDefectEnd (x : g) : M →ₗ[Aᵐᵒᵖ] M where
  toFun u := hh.dualInv (metricDefect h conn₀ x u)
  map_add' u₁ u₂ := by rw [metricDefect_add_mid, hh.dualInv_add]
  map_smul' a u := by
    simp only [RingHom.id_apply]; apply hh.eq_of_forall_apply_eq; intro v
    rw [hh.apply_dualInv, ← op_unop a,
      metricDefect_op_smul_mid h conn₀ (hsa x) u v a.unop, h.op_smul_left, hh.apply_dualInv]

/-- Definitional unfolding of `metricDefectEnd`. -/
theorem metricDefectEnd_def (x : g) (u : M) :
    metricDefectEnd h hh conn₀ hsa x u = hh.dualInv (metricDefect h conn₀ x u) := by rfl

/-- Pairing `metricDefectEnd` on the left with `v` evaluates `metricDefect`. -/
@[simp, grind =] theorem apply_metricDefectEnd_left (x : g) (u v : M) :
    h (metricDefectEnd h hh conn₀ hsa x u) v =
      π x (h u v) - h (conn₀ x u) v - h u (conn₀ x v) :=
  hh.apply_dualInv (metricDefect h conn₀ x u) v

/-- `metricDefectEnd` is `h`-self-adjoint: `h (A_x u) v = h u (A_x v)`. -/
theorem metricDefectEnd_isSelfAdjoint (x : g) (u v : M) :
    h (metricDefectEnd h hh conn₀ hsa x u) v = h u (metricDefectEnd h hh conn₀ hsa x v) := by
  calc h (metricDefectEnd h hh conn₀ hsa x u) v
      = metricDefect h conn₀ x u v := hh.apply_dualInv (metricDefect h conn₀ x u) v
    _ = star (metricDefect h conn₀ x v u) := by rw [star_metricDefect h conn₀ (hsa x) v u]
    _ = star (h (metricDefectEnd h hh conn₀ hsa x v) u) := by
          rw [metricDefectEnd_def, hh.apply_dualInv]
    _ = h u (metricDefectEnd h hh conn₀ hsa x v) := h.star_apply _ _

/-- `metricDefectEnd` is additive in the direction argument `x`. -/
@[simp] theorem metricDefectEnd_add (x y : g) (u : M) :
    metricDefectEnd h hh conn₀ hsa (x + y) u =
      metricDefectEnd h hh conn₀ hsa x u + metricDefectEnd h hh conn₀ hsa y u := by
  apply hh.eq_of_forall_apply_eq; intro v
  simp only [apply_metricDefectEnd_left, h.add_left, π.map_add, add_apply, map_add_left,
    h.add_right]; abel
end MetricDefectEnd

section MetricDefectEndAlgebra
variable {R k A g M : Type*} [CommSemiring R] [CommSemiring k] [StarRing k] [Ring A] [StarRing A]
  [Algebra k A] [StarModule k A] [Algebra R A] [SMulCommClass k R A]
  [AddCommGroup g] [Module R g] {π : g →ₗ[R] BimoduleDerivation k A A}
  [AddCommGroup M] [Module R M] [Module Aᵐᵒᵖ M] [IsScalarTower R Aᵐᵒᵖ M]
  (h : StarHermitianForm A M) (hh : h.IsInvertible) (conn₀ : ConnectionFamily π M)
  (hsa : ∀ x : g, IsSelfAdjoint (π x))
/-- `metricDefectEnd` is `R`-homogeneous in the module argument `u`. -/
theorem metricDefectEnd_map_smul (x : g) (r : R) (u : M) :
    metricDefectEnd h hh conn₀ hsa x (r • u) = r • metricDefectEnd h hh conn₀ hsa x u :=
  ((metricDefectEnd h hh conn₀ hsa x).restrictScalars R).map_smul r u

/-- `metricDefectEnd` is `R`-homogeneous in the direction argument `x`. -/
@[simp] theorem metricDefectEnd_smul [Star R] [TrivialStar R] [StarModule R A]
    (r : R) (x : g) (u : M) :
    metricDefectEnd h hh conn₀ hsa (r • x) u = r • metricDefectEnd h hh conn₀ hsa x u := by
  apply hh.eq_of_forall_apply_eq; intro v
  rw [metricDefectEnd_def, hh.apply_dualInv, metricDefect_smul_left, h.smul_left, star_trivial,
    metricDefectEnd_def, hh.apply_dualInv]
end MetricDefectEndAlgebra

section SymmetrizationDef
variable {R k A g M : Type*} [Field R] [Star R] [TrivialStar R] [CommSemiring k] [StarRing k]
  [Ring A] [StarRing A] [Algebra k A] [StarModule k A] [Algebra R A] [StarModule R A]
  [SMulCommClass k R A] [AddCommGroup g] [Module R g] {π : g →ₗ[R] BimoduleDerivation k A A}
  [AddCommGroup M] [Module R M] [Module Aᵐᵒᵖ M] [IsScalarTower R Aᵐᵒᵖ M]
  (conn₀ : ConnectionFamily π M) (h : StarHermitianForm A M) (hh : h.IsInvertible)
  (hsa : ∀ x : g, IsSelfAdjoint (π x))

/-- Symmetrization of `conn₀` with respect to an invertible `*`-Hermitian form `h`:
`conn x u = conn₀ x u + (2 : R)⁻¹ • metricDefectEnd h hh conn₀ hsa x u`. Under `[NeZero (2 : R)]`
(`char R ≠ 2`) this produces a metric-compatible connection; in char `2`, `(2 : R)⁻¹ = 0`
totalizes to `conn₀`. -/
noncomputable def symmetrizeConnection : ConnectionFamily π M where
  toLinearMap :=
    { toFun := fun x ↦ conn₀ x + (2 : R)⁻¹ • (metricDefectEnd h hh conn₀ hsa x).restrictScalars R
      map_add' := fun x y ↦ by
        ext u; simp only [LinearMap.add_apply, map_add_left, LinearMap.smul_apply,
          LinearMap.coe_restrictScalars, metricDefectEnd_add, smul_add]; abel
      map_smul' := fun r x ↦ by
        ext u; simp only [LinearMap.add_apply, map_smul_left, LinearMap.smul_apply,
          LinearMap.coe_restrictScalars, RingHom.id_apply, metricDefectEnd_smul, smul_add,
          smul_comm r (2 : R)⁻¹] }
  leibniz' x m a := by
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, LinearMap.smul_apply,
      LinearMap.coe_restrictScalars, leibniz, _root_.map_smul, smul_add,
      op_smul_comm_scalar (2 : R)⁻¹ (op a)]; abel

/-- Definitional unfolding of `symmetrizeConnection`. -/
theorem symmetrizeConnection_def (x : g) (u : M) :
    symmetrizeConnection conn₀ h hh hsa x u =
      conn₀ x u + (2 : R)⁻¹ • metricDefectEnd h hh conn₀ hsa x u := by rfl

/-- Evaluation of `symmetrizeConnection`. -/
@[simp, grind =] theorem symmetrizeConnection_apply (x : g) (u : M) :
    symmetrizeConnection conn₀ h hh hsa x u =
      conn₀ x u + (2 : R)⁻¹ • metricDefectEnd h hh conn₀ hsa x u := by rfl

/-- `symmetrizeConnection` fixes any connection that is already metric-compatible. -/
theorem symmetrizeConnection_eq_self_of_isMetricCompatible {conn₀ : ConnectionFamily π M}
    {h : StarHermitianForm A M} (hh : h.IsInvertible) (hsa : ∀ x : g, IsSelfAdjoint (π x))
    (hconn : conn₀.IsMetricCompatible h) : symmetrizeConnection conn₀ h hh hsa = conn₀ := by
  ext x u
  simp [symmetrizeConnection_apply, metricDefectEnd_def,
    (isMetricCompatible_iff_metricDefect_eq_zero h conn₀).mp hconn x u]
end SymmetrizationDef

section Symmetrization
variable {R k A g M : Type*} [Field R] [NeZero (2 : R)] [Star R] [TrivialStar R]
  [CommSemiring k] [StarRing k] [Ring A] [StarRing A] [Algebra k A] [StarModule k A]
  [Algebra R A] [StarModule R A] [SMulCommClass k R A]
  [AddCommGroup g] [Module R g] {π : g →ₗ[R] BimoduleDerivation k A A}
  [AddCommGroup M] [Module R M] [Module Aᵐᵒᵖ M] [IsScalarTower R Aᵐᵒᵖ M]
  (h : StarHermitianForm A M) (hh : h.IsInvertible) (hsa : ∀ x : g, IsSelfAdjoint (π x))

/-- The symmetrized connection `symmetrizeConnection conn₀ h hh hsa` is metric-compatible. -/
theorem isMetricCompatible_symmetrizeConnection (conn₀ : ConnectionFamily π M) :
    (symmetrizeConnection conn₀ h hh hsa).IsMetricCompatible h := by
  intro x u v
  have hhalf : (2 : R)⁻¹ + (2 : R)⁻¹ = (1 : R) := by
    rw [← two_mul, mul_inv_cancel₀ (NeZero.ne (2 : R))]
  have hsymm := metricDefectEnd_isSelfAdjoint h hh conn₀ hsa x u v
  simp only [symmetrizeConnection_apply, h.add_left, h.add_right, h.smul_left, h.smul_right,
    star_trivial, ← hsymm]
  calc π x (h u v)
      = h (conn₀ x u) v + h u (conn₀ x v) +
          (π x (h u v) - h (conn₀ x u) v - h u (conn₀ x v)) := by abel
    _ = h (conn₀ x u) v + h u (conn₀ x v) +
          ((2 : R)⁻¹ + (2 : R)⁻¹) • h (metricDefectEnd h hh conn₀ hsa x u) v := by
          rw [hhalf, one_smul, apply_metricDefectEnd_left]
    _ = (h (conn₀ x u) v + (2 : R)⁻¹ • h (metricDefectEnd h hh conn₀ hsa x u) v) +
          (h u (conn₀ x v) + (2 : R)⁻¹ • h (metricDefectEnd h hh conn₀ hsa x u) v) := by
          rw [add_smul]; abel

/-- `symmetrizeConnection` is idempotent whenever `char R ≠ 2`. -/
theorem symmetrizeConnection_idem (conn₀ : ConnectionFamily π M) :
    symmetrizeConnection (symmetrizeConnection conn₀ h hh hsa) h hh hsa =
      symmetrizeConnection conn₀ h hh hsa :=
  symmetrizeConnection_eq_self_of_isMetricCompatible hh hsa
    (isMetricCompatible_symmetrizeConnection h hh hsa conn₀)

include hh hsa in
/-- Existence of a metric-compatible connection from any base connection family `conn₀`. -/
theorem exists_metricCompatible_of_connectionFamily (conn₀ : ConnectionFamily π M) :
    ∃ conn : ConnectionFamily π M, conn.IsMetricCompatible h :=
  ⟨symmetrizeConnection conn₀ h hh hsa, isMetricCompatible_symmetrizeConnection h hh hsa conn₀⟩

include hh hsa in
/-- Existence of a metric-compatible connection on any right `A`-module with a finite splitting. -/
theorem exists_metricCompatible_of_split [SMul R k] [IsScalarTower R k A]
    {ι : Type*} [Fintype ι] (e : ι → M) (ν : M →ₗ[Aᵐᵒᵖ] (ι → A))
    (hsplit : ∀ m : M, ∑ i : ι, op (ν m i) • e i = m) :
    ∃ conn : ConnectionFamily π M, conn.IsMetricCompatible h :=
  exists_metricCompatible_of_connectionFamily h hh hsa (grassmannConnection π e ν hsplit)

include hh hsa in
/-- Every finitely generated projective right `A`-module equipped with an invertible `*`-Hermitian
form `h` admits a metric-compatible connection along any `R`-linear family of self-adjoint
derivations `π`. -/
theorem exists_metricCompatible_of_projective [SMul R k] [IsScalarTower R k A]
    [Module.Finite Aᵐᵒᵖ M] [Module.Projective Aᵐᵒᵖ M] :
    ∃ conn : ConnectionFamily π M, conn.IsMetricCompatible h := by
  obtain ⟨conn₀⟩ := exists_connectionFamily_of_projective (M := M) π
  exact exists_metricCompatible_of_connectionFamily h hh hsa conn₀
end Symmetrization
end ConnectionFamily

/-! ## Concrete `[Nontrivial]` witnesses on `Matrix (Fin 2) (Fin 2) ℂ` -/

section Witnesses
open LieAlgebra.Unitary

/-- Real-linear map `su (Fin 2) →ₗ[ℝ] BimoduleDerivation ℂ (Matrix (Fin 2) (Fin 2) ℂ) _` sending
a traceless skew-Hermitian matrix to its inner derivation. -/
def suFinTwoDerivMap :
    su (Fin 2) →ₗ[ℝ]
      BimoduleDerivation ℂ (_root_.Matrix (Fin 2) (Fin 2) ℂ) (_root_.Matrix (Fin 2) (Fin 2) ℂ) where
  toFun X := innerDerivation ℂ (X : _root_.Matrix (Fin 2) (Fin 2) ℂ)
  map_add' X Y := innerDerivation_add ℂ (X : _root_.Matrix (Fin 2) (Fin 2) ℂ)
    (Y : _root_.Matrix (Fin 2) (Fin 2) ℂ)
  map_smul' r X := innerDerivation_smul ℂ r (X : _root_.Matrix (Fin 2) (Fin 2) ℂ)

/-- Definitional formula for `suFinTwoDerivMap`. -/
theorem suFinTwoDerivMap_def (X : su (Fin 2)) :
    suFinTwoDerivMap X = innerDerivation ℂ (X : _root_.Matrix (Fin 2) (Fin 2) ℂ) := by rfl

/-- Evaluation of `suFinTwoDerivMap`. -/
@[simp, grind =] theorem suFinTwoDerivMap_apply (X : su (Fin 2)) :
    suFinTwoDerivMap X = innerDerivation ℂ (X : _root_.Matrix (Fin 2) (Fin 2) ℂ) := by rfl

/-- Every derivation in the image of `suFinTwoDerivMap` is self-adjoint. -/
theorem isSelfAdjoint_suFinTwoDerivMap (X : su (Fin 2)) : IsSelfAdjoint (suFinTwoDerivMap X) :=
  isSelfAdjoint_innerDerivation_of_star_eq_neg ℂ <| by
    simpa only [_root_.Matrix.star_eq_conjTranspose] using conjTranspose_eq_neg_of_mem_su X.2

/-- Non-triviality witness for `suEquivSelfAdjointDerivation (Fin 2)`: `diagI` maps nonzero. -/
theorem suEquivSelfAdjointDerivation_diagI_ne_zero :
    suEquivSelfAdjointDerivation (Fin 2) ⟨diagI, diagI_mem_su⟩ ≠ 0 := fun h ↦ by
  have h0 := (suEquivSelfAdjointDerivation (Fin 2)).symm_apply_apply ⟨diagI, diagI_mem_su⟩
  rw [h, _root_.map_zero] at h0; exact diagI_ne_zero (congrArg Subtype.val h0.symm)

/-- `regularConnection suFinTwoDerivMap` is metric-compatible with `StarHermitianForm.self`. -/
theorem isMetricCompatible_regularConnection_suFinTwo :
    (ConnectionFamily.regularConnection suFinTwoDerivMap).IsMetricCompatible
      (StarHermitianForm.self (_root_.Matrix (Fin 2) (Fin 2) ℂ)) :=
  ConnectionFamily.isMetricCompatible_regularConnection suFinTwoDerivMap
    isSelfAdjoint_suFinTwoDerivMap

/-- Positive `[Nontrivial]` witness: a metric-compatible `ConnectionFamily` on 2x2 matrices. -/
theorem exists_nontrivial_isMetricCompatible :
    Nontrivial (su (Fin 2)) ∧ Nontrivial (_root_.Matrix (Fin 2) (Fin 2) ℂ) ∧
      ∃ conn : ConnectionFamily suFinTwoDerivMap (_root_.Matrix (Fin 2) (Fin 2) ℂ),
        conn.IsMetricCompatible (StarHermitianForm.self (_root_.Matrix (Fin 2) (Fin 2) ℂ)) :=
  ⟨inferInstance, inferInstance, ConnectionFamily.regularConnection suFinTwoDerivMap,
    isMetricCompatible_regularConnection_suFinTwo⟩

/-- Explicit nonzero real linear functional `X ↦ (X 0 0).im` on `su (Fin 2)`. -/
def diagImFunctional : su (Fin 2) →ₗ[ℝ] ℝ where
  toFun X := ((X : _root_.Matrix (Fin 2) (Fin 2) ℂ) 0 0).im
  map_add' X Y := by simp
  map_smul' r X := by
    simp only [SetLike.val_smul, _root_.Matrix.smul_apply, Complex.real_smul, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero, RingHom.id_apply, smul_eq_mul]

/-- Definitional formula for `diagImFunctional`. -/
theorem diagImFunctional_def (X : su (Fin 2)) :
    diagImFunctional X = ((X : _root_.Matrix (Fin 2) (Fin 2) ℂ) 0 0).im := by rfl

/-- Evaluation of `diagImFunctional`. -/
@[simp, grind =] theorem diagImFunctional_apply (X : su (Fin 2)) :
    diagImFunctional X = ((X : _root_.Matrix (Fin 2) (Fin 2) ℂ) 0 0).im := by rfl

/-- `diagImFunctional` evaluates to `1` on `diagI`. -/
theorem diagImFunctional_diagI : diagImFunctional ⟨diagI, diagI_mem_su⟩ = 1 := by
  simp [diagI_apply]

private noncomputable def diagImShiftEnd :
    su (Fin 2) →ₗ[ℝ]
      (_root_.Matrix (Fin 2) (Fin 2) ℂ →ₗ[(_root_.Matrix (Fin 2) (Fin 2) ℂ)ᵐᵒᵖ]
        _root_.Matrix (Fin 2) (Fin 2) ℂ) where
  toFun X := diagImFunctional X • LinearMap.id
  map_add' X Y := by rw [diagImFunctional.map_add, add_smul]
  map_smul' r X := by rw [diagImFunctional.map_smul, RingHom.id_apply, smul_eq_mul, mul_smul]

/-- The shifted connection family `conn X a = suFinTwoDerivMap X a + diagImFunctional X • a`. -/
noncomputable def shiftedRegularConnectionSuFinTwo :
    ConnectionFamily suFinTwoDerivMap (_root_.Matrix (Fin 2) (Fin 2) ℂ) :=
  (ConnectionFamily.regularConnection suFinTwoDerivMap).addEnd diagImShiftEnd

/-- Definitional formula for `shiftedRegularConnectionSuFinTwo`. -/
theorem shiftedRegularConnectionSuFinTwo_def (X : su (Fin 2))
    (a : _root_.Matrix (Fin 2) (Fin 2) ℂ) :
    shiftedRegularConnectionSuFinTwo X a = suFinTwoDerivMap X a + diagImFunctional X • a := by rfl

/-- Evaluation of `shiftedRegularConnectionSuFinTwo`. -/
@[simp, grind =] theorem shiftedRegularConnectionSuFinTwo_apply (X : su (Fin 2))
    (a : _root_.Matrix (Fin 2) (Fin 2) ℂ) :
    shiftedRegularConnectionSuFinTwo X a = suFinTwoDerivMap X a + diagImFunctional X • a := by rfl

/-- `shiftedRegularConnectionSuFinTwo` is NOT metric-compatible with `StarHermitianForm.self`. -/
theorem not_isMetricCompatible_shiftedRegularConnectionSuFinTwo :
    ¬ shiftedRegularConnectionSuFinTwo.IsMetricCompatible
        (StarHermitianForm.self (_root_.Matrix (Fin 2) (Fin 2) ℂ)) := by
  intro hmc; have h1 := hmc ⟨diagI, diagI_mem_su⟩ 1 1
  simp only [StarHermitianForm.self_apply, star_one, mul_one,
    shiftedRegularConnectionSuFinTwo_apply, suFinTwoDerivMap_apply, innerDerivation_apply,
    one_mul, sub_self, diagImFunctional_diagI, zero_add, one_smul] at h1
  have h00 := congrArg (fun M : _root_.Matrix (Fin 2) (Fin 2) ℂ ↦ M 0 0) h1
  simp only [_root_.Matrix.zero_apply, _root_.Matrix.add_apply, _root_.Matrix.one_apply_eq] at h00
  norm_num at h00

/-- Symmetrizing `shiftedRegularConnectionSuFinTwo` yields a metric-compatible connection,
confirming automatic typeclass synthesis over `ℝ`. -/
theorem isMetricCompatible_symmetrize_shiftedRegularConnectionSuFinTwo :
    (ConnectionFamily.symmetrizeConnection shiftedRegularConnectionSuFinTwo
      (StarHermitianForm.self (_root_.Matrix (Fin 2) (Fin 2) ℂ))
      (StarHermitianForm.isInvertible_self _) isSelfAdjoint_suFinTwoDerivMap).IsMetricCompatible
      (StarHermitianForm.self (_root_.Matrix (Fin 2) (Fin 2) ℂ)) :=
  ConnectionFamily.isMetricCompatible_symmetrizeConnection _ _ _ _

/-- Negative `[Nontrivial]` witness: a non-metric-compatible `ConnectionFamily` on 2x2 matrices. -/
theorem exists_nontrivial_not_isMetricCompatible :
    Nontrivial (su (Fin 2)) ∧ Nontrivial (_root_.Matrix (Fin 2) (Fin 2) ℂ) ∧
      ∃ conn : ConnectionFamily suFinTwoDerivMap (_root_.Matrix (Fin 2) (Fin 2) ℂ),
        ¬ conn.IsMetricCompatible (StarHermitianForm.self (_root_.Matrix (Fin 2) (Fin 2) ℂ)) :=
  ⟨inferInstance, inferInstance, shiftedRegularConnectionSuFinTwo,
    not_isMetricCompatible_shiftedRegularConnectionSuFinTwo⟩
end Witnesses

end TauCeti.BimoduleDerivation
