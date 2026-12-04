module

public import PaperLib.Algebra.LieRinehartAlgebra.EnvelopingAlgebra
public import PaperLib.RingTheory.FilteredAlgebra.Basic.Degree
public import PaperLib.RingTheory.FilteredAlgebra.Basic.Exhaustive
public import PaperLib.RingTheory.FilteredAlgebra.Basic.Lifting
public import PaperLib.RingTheory.Poisson.Module.Basic
public import PaperLib.RingTheory.Poisson.Module.Cotangent
public import PaperLib.RingTheory.Poisson.Module.Huebschmann
public import PaperLib.RingTheory.WeylAlgebra.Simplicity

/-!
# Flat Lie–Rinehart Connections, Filtered Enveloping Algebras, and Differential Operators

Building on `PaperLib.Algebra.LieRinehartAlgebra.Connection` and
`PaperLib.Algebra.LieRinehartAlgebra.EnvelopingAlgebra`, this module connects covariant
connections along a Lie–Rinehart `R`-algebra `(A, L)` and Rinehart's universal enveloping algebra
`EnvelopingAlgebra R A L` to Grothendieck differential operators (`TauCeti.differentialOperators`),
filtered-algebra theory (`PaperLib.RingTheory.FilteredAlgebra.Basic`), and the multivariate
polynomial Weyl algebra (`WeylAlgebra k σ`).

## Main declarations

- `LieRinehartAlgebra.Connection.smulCommutator_eq`,
  `LieRinehartAlgebra.Connection.mem_differentialOperators_one`,
  `LieRinehartAlgebra.Connection.IsHorizontalMap`,
  `LieRinehartAlgebra.Connection.horizontalSubmodule`,
  `LieRinehartAlgebra.flatConnectionEquivIsModule`,
  `LieRinehartAlgebra.invariantSubalgebra`.
- `LieRinehartAlgebra.EnvelopingAlgebra.moduleActionEquivFlatConnection`,
  `LieRinehartAlgebra.EnvelopingAlgebra.instGradedMonoidOrderFiltration`,
  `LieRinehartAlgebra.EnvelopingAlgebra.instIsRingFiltrationOrderFiltration`,
  `LieRinehartAlgebra.EnvelopingAlgebra.instIsExhaustiveOrderFiltration`,
  `LieRinehartAlgebra.EnvelopingAlgebra.hasCommutatorDegree_orderFiltration`,
  `LieRinehartAlgebra.EnvelopingAlgebra.instIsAlmostCommutativeOrderFiltration`,
  `LieRinehartAlgebra.EnvelopingAlgebra.toEndAlgHom`,
  `LieRinehartAlgebra.EnvelopingAlgebra.toEndAlgHom_mem_differentialOperators`.
- `LieRinehartAlgebra.pderivBasis`,
  `LieRinehartAlgebra.envelopingMvPolynomialEquivWeylAlgebra`,
  `LieRinehartAlgebra.nonFlatMvPolynomialConnection`,
  `LieRinehartAlgebra.exists_isFlat_and_not_isFlat_mvPolynomial`,
  `LieRinehartAlgebra.exists_isHorizontalMap_and_not_isHorizontalMap_mvPolynomial`,
  `LieRinehartAlgebra.hasseDeriv_two_notMem_range_toEndAlgHom_zmod_two`.
-/

public section

open scoped TensorProduct Polynomial

namespace LieRinehartAlgebra

/-! ### Differential operator order, horizontal maps, and horizontal sections -/

namespace Connection

section DifferentialOperators
variable {R A L M : Type*} [CommRing R] [CommRing A] [Algebra R A]
  [LieRing L] [Module R L] [Module A L] [LieRingModule L A]
  [AddCommGroup M] [Module R M] [Module A M] [IsScalarTower R A M]

/-- Scalar commutator `ad_f (conn x) = m ↦ ⁅x, f⁆ • m` for any `(A, L)`-connection `conn` on `M`. -/
theorem smulCommutator_eq (conn : Connection R A L M) (x : L) (f : A) :
    TauCeti.smulCommutator R f (conn x) = Algebra.lsmul R R M ⁅x, f⁆ := by
  have hleib : ∀ (a : A) (m : M), conn x (a • m) = a • conn x m + LinearMap.lsmul A M ⁅x, a⁆ m :=
    fun a m ↦ by rw [conn.leibniz, add_comm]; rfl
  ext m
  have h := congr($(DifferentialOperator.smulCommutator_eq_of_connection_leibniz hleib f) m)
  simpa only [LinearMap.restrictScalars_apply, LinearMap.lsmul_apply, Algebra.lsmul_coe] using h

/-- Every covariant derivative `conn x` of an `(A, L)`-connection belongs to Grothendieck's
submodule `TauCeti.differentialOperators R A M M 1` of differential operators of order at most
`1`. -/
theorem mem_differentialOperators_one (conn : Connection R A L M) (x : L) :
    (conn x : M →ₗ[R] M) ∈ TauCeti.differentialOperators R A M M 1 :=
  DifferentialOperator.mem_one_of_connection_leibniz (σ := fun a ↦ LinearMap.lsmul A M ⁅x, a⁆)
    fun a m ↦ by rw [conn.leibniz, add_comm]; rfl

end DifferentialOperators

section Horizontal
variable {R A L M : Type*} [CommRing R] [CommRing A]
  [LieRing L] [Module R L] [Module A L] [LieRingModule L A]
  [AddCommGroup M] [Module R M] [Module A M]

/-- Given `(A, L)`-connections `connM` on `M` and `connN` on `N`, an `A`-linear map `φ : M →ₗ[A] N`
is horizontal if it intertwines `connM` and `connN`. -/
def IsHorizontalMap {N : Type*} [AddCommGroup N] [Module R N] [Module A N]
    (connM : Connection R A L M) (connN : Connection R A L N)
    (φ : M →ₗ[A] N) : Prop :=
  ∀ (x : L) (m : M), φ (connM x m) = connN x (φ m)

/-- Definitional unfolding of `Connection.IsHorizontalMap`. -/
theorem isHorizontalMap_def {N : Type*} [AddCommGroup N] [Module R N] [Module A N]
    (connM : Connection R A L M) (connN : Connection R A L N)
    (φ : M →ₗ[A] N) :
    IsHorizontalMap connM connN φ = ∀ (x : L) (m : M), φ (connM x m) = connN x (φ m) := by rfl

/-- Characterization of `Connection.IsHorizontalMap` as pointwise commutation with `connM` and
`connN`. -/
@[grind =] theorem isHorizontalMap_iff {N : Type*} [AddCommGroup N] [Module R N] [Module A N]
    (connM : Connection R A L M) (connN : Connection R A L N)
    (φ : M →ₗ[A] N) :
    IsHorizontalMap connM connN φ ↔ ∀ (x : L) (m : M), φ (connM x m) = connN x (φ m) := Iff.rfl

/-- The identity `A`-linear map on `M` is horizontal for any `(A, L)`-connection `connM`. -/
theorem IsHorizontalMap.id (connM : Connection R A L M) :
    IsHorizontalMap connM connM (LinearMap.id : M →ₗ[A] M) := fun _ _ ↦ rfl

/-- The composition of two horizontal `A`-linear maps is horizontal. -/
theorem IsHorizontalMap.comp {N P : Type*} [AddCommGroup N] [Module R N] [Module A N]
    [AddCommGroup P] [Module R P] [Module A P]
    {connM : Connection R A L M} {connN : Connection R A L N} {connP : Connection R A L P}
    {ψ : N →ₗ[A] P} {φ : M →ₗ[A] N}
    (hψ : IsHorizontalMap connN connP ψ) (hφ : IsHorizontalMap connM connN φ) :
    IsHorizontalMap connM connP (ψ ∘ₗ φ) := fun x m ↦ by simp [hφ x m, hψ x (φ m)]

/-- The horizontal `R`-submodule `M^∇ = ⨅ x : L, ker (conn x)` of flat sections of `(M, conn)`. -/
def horizontalSubmodule (conn : Connection R A L M) : Submodule R M :=
  ⨅ x : L, LinearMap.ker (conn x)

/-- Definitional unfolding of `Connection.horizontalSubmodule`. -/
theorem horizontalSubmodule_def (conn : Connection R A L M) :
    conn.horizontalSubmodule = ⨅ x : L, LinearMap.ker (conn x) := by rfl

/-- An element `m : M` lies in `conn.horizontalSubmodule` iff `conn x m = 0` for all `x : L`. -/
@[grind =] theorem mem_horizontalSubmodule_iff (conn : Connection R A L M) {m : M} :
    m ∈ conn.horizontalSubmodule ↔ ∀ x : L, conn x m = 0 := by
  simp [horizontalSubmodule, Submodule.mem_iInf]

/-- Horizontal sections of `connM.hom connN` are the horizontal `A`-linear maps `M →ₗ[A] N`. -/
@[grind =]
theorem mem_horizontalSubmodule_hom_iff [Algebra R A] [IsScalarTower R A M]
    {N : Type*} [AddCommGroup N] [Module R N] [Module A N] [IsScalarTower R A N]
    (connM : Connection R A L M) (connN : Connection R A L N) {ψ : M →ₗ[A] N} :
    ψ ∈ (connM.hom connN).horizontalSubmodule ↔ IsHorizontalMap connM connN ψ := by
  rw [mem_horizontalSubmodule_iff, isHorizontalMap_iff]
  refine forall_congr' fun x ↦ ?_
  rw [LinearMap.ext_iff]
  exact forall_congr' fun m ↦ by rw [hom_apply, LinearMap.zero_apply, sub_eq_zero, eq_comm]

end Horizontal

section FlatIsModule
attribute [local instance 100] LieRing.ofAssociativeRing

/-- The Lie homomorphism attached to a flat connection satisfies `LieRinehartAlgebra.IsModule`. -/
theorem IsFlat.isModule {R A L M : Type*} [CommRing R] [CommRing A]
    [LieRing L] [LieAlgebra R L] [Module A L] [LieRingModule L A]
    [AddCommGroup M] [Module R M] [Module A M]
    {conn : Connection R A L M} (hconn : conn.IsFlat) :
    LieRinehartAlgebra.IsModule R A L hconn.toLieHom := by
  rw [LieRinehartAlgebra.isModule_iff]
  exact ⟨fun a x m ↦ by simp only [IsFlat.toLieHom_apply, conn.map_smul_left],
    fun x a m ↦ by simp only [IsFlat.toLieHom_apply, conn.leibniz]⟩

end FlatIsModule

end Connection

section FlatConnectionEquivIsModule
attribute [local instance 100] LieRing.ofAssociativeRing

variable (R A L M : Type*) [CommRing R] [CommRing A]
  [LieRing L] [LieAlgebra R L] [Module A L] [LieRingModule L A]
  [AddCommGroup M] [Module R M] [Module A M]

/-- Canonical equivalence between flat `(A, L)`-connections on `M` and left Lie–Rinehart
`(A, L)`-module structures on `M`. -/
def flatConnectionEquivIsModule :
    {conn : Connection R A L M // conn.IsFlat} ≃
      {ρ : L →ₗ⁅R⁆ Module.End R M // LieRinehartAlgebra.IsModule R A L ρ} where
  toFun conn := ⟨conn.2.toLieHom, conn.2.isModule⟩
  invFun ρ :=
    ⟨{ toFun := fun x ↦ ρ.1 x
       map_add' := ρ.1.map_add
       map_smul' := ρ.1.map_smul
       map_smul_left' := ρ.2.map_smul_apply
       leibniz' := ρ.2.leibniz_smul },
     (Connection.isFlat_iff_map_lie _).mpr fun x y m ↦ by
       change ρ.1 ⁅x, y⁆ m = ρ.1 x (ρ.1 y m) - ρ.1 y (ρ.1 x m)
       simpa only [Ring.lie_def, Module.End.mul_eq_comp, LinearMap.sub_apply,
         LinearMap.comp_apply] using congr($(ρ.1.map_lie (x := x) (y := y)) m)⟩
  left_inv _ := by ext x m; rfl
  right_inv _ := by ext x m; rfl

/-- Evaluating `flatConnectionEquivIsModule R A L M conn` at `x : L` recovers `conn.1 x`. -/
@[simp, grind =] theorem flatConnectionEquivIsModule_apply
    (conn : {conn : Connection R A L M // conn.IsFlat}) (x : L) :
    (flatConnectionEquivIsModule R A L M conn).1 x = conn.1 x := by rfl

/-- Evaluating `(flatConnectionEquivIsModule R A L M).symm ρ` at `x : L` recovers `ρ.1 x`. -/
@[simp, grind =] theorem flatConnectionEquivIsModule_symm_apply
    (ρ : {ρ : L →ₗ⁅R⁆ Module.End R M // LieRinehartAlgebra.IsModule R A L ρ}) (x : L) :
    ((flatConnectionEquivIsModule R A L M).symm ρ).1 x = ρ.1 x := by rfl

end FlatConnectionEquivIsModule

section InvariantSubalgebra
variable (R A L : Type*) [CommRing R] [CommRing A] [Algebra R A]
  [LieRing L] [LieAlgebra R L] [Module A L] [LieRingModule L A]
  [LieRinehartRing A L] [LieRinehartAlgebra R A L]

/-- Anchor-invariant `R`-subalgebra `A^L = {f : A | ∀ x : L, ⁅x, f⁆ = 0}`. -/
def invariantSubalgebra : Subalgebra R A where
  carrier := {f : A | ∀ x : L, ⁅x, f⁆ = 0}
  mul_mem' {f g} hf hg x := by simp [hf x, hg x]
  one_mem' x := by simpa only [anchor_apply] using (anchor R A L x).map_one_eq_zero
  add_mem' {f g} hf hg x := by simp [hf x, hg x]
  zero_mem' x := lie_zero x
  algebraMap_mem' r x := by simpa only [anchor_apply] using (anchor R A L x).map_algebraMap r

/-- Definitional unfolding of the carrier of `invariantSubalgebra R A L`. -/
theorem invariantSubalgebra_def :
    (invariantSubalgebra R A L : Set A) = {f : A | ∀ x : L, ⁅x, f⁆ = 0} := by rfl

/-- An element `f : A` lies in `invariantSubalgebra R A L` iff `⁅x, f⁆ = 0` for all `x : L`. -/
@[grind =] theorem mem_invariantSubalgebra_iff {f : A} :
    f ∈ invariantSubalgebra R A L ↔ ∀ x : L, ⁅x, f⁆ = 0 := Iff.rfl

variable {R A L} in
/-- Multiplication by an anchor-invariant scalar `f ∈ A^L` preserves `conn.horizontalSubmodule`. -/
theorem Connection.smul_mem_horizontalSubmodule {M : Type*} [AddCommGroup M] [Module R M]
    [Module A M] {conn : Connection R A L M} {f : A}
    (hf : f ∈ invariantSubalgebra R A L) {m : M} (hm : m ∈ conn.horizontalSubmodule) :
    f • m ∈ conn.horizontalSubmodule := by
  rw [Connection.mem_horizontalSubmodule_iff] at hm ⊢
  intro x
  rw [conn.leibniz, (mem_invariantSubalgebra_iff R A L).mp hf x, zero_smul, hm x, smul_zero,
    add_zero]

/-- `(Connection.self (R := R) (A := A) (L := L)).horizontalSubmodule` coincides with
`invariantSubalgebra R A L`. -/
@[simp] theorem Connection.horizontalSubmodule_self :
    (Connection.self (R := R) (A := A) (L := L)).horizontalSubmodule =
      (invariantSubalgebra R A L).toSubmodule := by
  ext f; simp [Connection.mem_horizontalSubmodule_iff, mem_invariantSubalgebra_iff]

end InvariantSubalgebra

/-! ### Enveloping module action equivalence, order filtration, and differential operators -/

namespace EnvelopingAlgebra

section ModuleActionEquiv
variable (R A L : Type*) [CommRing R] [CommRing A] [Algebra R A]
  [LieRing L] [LieAlgebra R L] [Module A L] [LieRingModule L A]

/-- **Flat-connection equivalence for `EnvelopingAlgebra R A L`**: `R`-algebra homomorphisms
`Φ : EnvelopingAlgebra R A L →ₐ[R] Module.End R M` extending the scalar action of `A` correspond
bijectively to flat `(A, L)`-connections on `M`. -/
def moduleActionEquivFlatConnection (M : Type*) [AddCommGroup M] [Module R M] [Module A M]
    [IsScalarTower R A M] :
    {Φ : EnvelopingAlgebra R A L →ₐ[R] Module.End R M //
        ∀ f : A, Φ (ιA R A L f) = Algebra.lsmul R R M f} ≃
      {conn : Connection R A L M // conn.IsFlat} where
  toFun Φ := flatConnectionEquivAlgHom.symm
    ⟨Φ.1, fun a m ↦ by rw [Φ.2 a, Algebra.lsmul_coe]⟩
  invFun conn := ⟨(flatConnectionEquivAlgHom conn).1,
    fun f ↦ LinearMap.ext fun m ↦ flatConnectionEquivAlgHom_apply_ιA conn f m⟩
  left_inv Φ := Subtype.ext <| hom_ext
    (AlgHom.ext fun f ↦ LinearMap.ext fun m ↦ by
      simp only [AlgHom.comp_apply, flatConnectionEquivAlgHom_apply_ιA, Φ.2 f, Algebra.lsmul_coe])
    (LinearMap.ext fun x ↦ LinearMap.ext fun m ↦ by
      simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply,
        flatConnectionEquivAlgHom_apply_ιL, flatConnectionEquivAlgHom_symm_apply])
  right_inv conn := Subtype.ext <| Connection.ext fun x m ↦ by
    simp only [flatConnectionEquivAlgHom_symm_apply, flatConnectionEquivAlgHom_apply_ιL]

variable {R A L}

/-- The flat connection corresponding to `Φ` acts on `x : L` via `Φ.1 (ιL R A L x)`. -/
@[simp, grind =]
theorem moduleActionEquivFlatConnection_apply_apply {M : Type*} [AddCommGroup M] [Module R M]
    [Module A M] [IsScalarTower R A M]
    (Φ : {Φ : EnvelopingAlgebra R A L →ₐ[R] Module.End R M //
      ∀ f : A, Φ (ιA R A L f) = Algebra.lsmul R R M f}) (x : L) :
    (moduleActionEquivFlatConnection R A L M Φ).1 x = Φ.1 (ιL R A L x) :=
  LinearMap.ext fun m ↦ flatConnectionEquivAlgHom_symm_apply _ x m

/-- The `EnvelopingAlgebra R A L`-action attached to a flat connection sends `ιA R A L f` to
left multiplication by `f`. -/
@[simp, grind =]
theorem moduleActionEquivFlatConnection_symm_ιA {M : Type*} [AddCommGroup M] [Module R M]
    [Module A M] [IsScalarTower R A M]
    (conn : {conn : Connection R A L M // conn.IsFlat}) (f : A) :
    ((moduleActionEquivFlatConnection R A L M).symm conn).1 (ιA R A L f) =
      Algebra.lsmul R R M f :=
  ((moduleActionEquivFlatConnection R A L M).symm conn).2 f

/-- The `EnvelopingAlgebra R A L`-action attached to a flat connection sends `ιL R A L x` to
`conn.1 x`. -/
@[simp, grind =]
theorem moduleActionEquivFlatConnection_symm_ιL {M : Type*} [AddCommGroup M] [Module R M]
    [Module A M] [IsScalarTower R A M]
    (conn : {conn : Connection R A L M // conn.IsFlat}) (x : L) :
    ((moduleActionEquivFlatConnection R A L M).symm conn).1 (ιL R A L x) = conn.1 x :=
  LinearMap.ext fun m ↦ flatConnectionEquivAlgHom_apply_ιL conn x m

end ModuleActionEquiv

section OrderFiltration
variable (R A L : Type*) [CommRing R] [CommRing A] [Algebra R A]
  [LieRing L] [LieAlgebra R L] [Module A L] [LieRingModule L A]

/-- Multiplicative grading compatibility `1 ∈ F_0` and `F_i * F_j ≤ F_{i + j}` on
`orderFiltration R A L`. -/
instance instGradedMonoidOrderFiltration : SetLike.GradedMonoid (orderFiltration R A L) where
  one_mem := one_mem_orderFiltration_zero
  mul_mem {_ _ _ _} hu hv := mul_mem_orderFiltration hu hv

/-- `orderFiltration R A L` is an increasing `R`-algebra filtration on `EnvelopingAlgebra R A L`. -/
instance instIsRingFiltrationOrderFiltration :
    IsRingFiltration (orderFiltration R A L) (Algebra.Filtration.prev (orderFiltration R A L)) :=
  Algebra.Filtration.isRingFiltration orderFiltration_mono

/-- `orderFiltration R A L` is exhaustive on `EnvelopingAlgebra R A L`. -/
instance instIsExhaustiveOrderFiltration :
    Algebra.Filtration.IsExhaustive (orderFiltration R A L) := by
  rw [Algebra.Filtration.isExhaustive_iff_forall_exists_mem orderFiltration_mono]
  exact exists_mem_orderFiltration

/-- `orderFiltration R A L` has commutator degree `1`. -/
theorem hasCommutatorDegree_orderFiltration :
    Algebra.Filtration.HasCommutatorDegree (orderFiltration R A L) 1 := by
  rw [Algebra.Filtration.hasCommutatorDegree_iff]
  refine ⟨le_rfl, fun {i j u v} hu hv ↦ ⟨fun hij ↦ ?_, fun hij ↦
    commutator_mem_orderFiltration hij hu hv⟩⟩
  obtain ⟨rfl, rfl⟩ : i = 0 ∧ j = 0 := ⟨by omega, by omega⟩
  obtain ⟨a, rfl⟩ := mem_orderFiltration_zero.mp hu
  obtain ⟨b, rfl⟩ := mem_orderFiltration_zero.mp hv
  rw [← map_mul, ← map_mul, mul_comm a b, sub_self]

/-- Associated graded commutativity instance for `orderFiltration R A L`. -/
instance instIsAlmostCommutativeOrderFiltration :
    Algebra.Filtration.IsAlmostCommutative (orderFiltration R A L) :=
  (hasCommutatorDegree_orderFiltration R A L).isAlmostCommutative

end OrderFiltration

section ToEndAlgHom
variable (R A L : Type*) [CommRing R] [CommRing A] [Algebra R A]
  [LieRing L] [LieAlgebra R L] [Module A L] [LieRingModule L A]
  [LieRinehartRing A L] [LieRinehartAlgebra R A L]

/-- Canonical representation `ϖ_{A, L} : EnvelopingAlgebra R A L →ₐ[R] Module.End R A` induced by
the flat anchor connection `Connection.self` on `A`. -/
def toEndAlgHom : EnvelopingAlgebra R A L →ₐ[R] Module.End R A :=
  actionAlgHom R A L

/-- Definitional unfolding of `toEndAlgHom R A L` as `actionAlgHom R A L`. -/
theorem toEndAlgHom_def : toEndAlgHom R A L = actionAlgHom R A L := by rfl

variable {R A L}

/-- On `ιA R A L f`, `toEndAlgHom R A L` acts as left multiplication `Algebra.lsmul R R A f`. -/
@[simp, grind =]
theorem toEndAlgHom_ιA (f : A) : toEndAlgHom R A L (ιA R A L f) = Algebra.lsmul R R A f :=
  LinearMap.ext fun g ↦ by rw [toEndAlgHom_def, actionAlgHom_ιA]; exact (smul_eq_mul f g).symm

/-- Pointwise evaluation of `toEndAlgHom R A L (ιA R A L f)` on `g : A` is `f * g`. -/
@[grind =]
theorem toEndAlgHom_ιA_apply (f g : A) : toEndAlgHom R A L (ιA R A L f) g = f * g := by
  rw [toEndAlgHom_def, actionAlgHom_ιA]

/-- On `ιL R A L x`, `toEndAlgHom R A L` evaluates to `(anchor R A L x).toLinearMap`. -/
@[simp, grind =]
theorem toEndAlgHom_ιL (x : L) :
    toEndAlgHom R A L (ιL R A L x) = (anchor R A L x).toLinearMap :=
  LinearMap.ext fun g ↦ by rw [toEndAlgHom_def, actionAlgHom_ιL]; rfl

/-- Pointwise evaluation of `toEndAlgHom R A L (ιL R A L x)` on `g : A` is `⁅x, g⁆`. -/
@[grind =]
theorem toEndAlgHom_ιL_apply (x : L) (g : A) : toEndAlgHom R A L (ιL R A L x) g = ⁅x, g⁆ := by
  rw [toEndAlgHom_def, actionAlgHom_ιL]

/-- The canonical representation `toEndAlgHom R A L` maps `orderFiltration R A L m` into
Grothendieck's differential operator submodule `TauCeti.differentialOperators R A A A m`. -/
theorem toEndAlgHom_mem_differentialOperators :
    ∀ {m : ℕ} {u : EnvelopingAlgebra R A L},
      u ∈ orderFiltration R A L m →
      toEndAlgHom R A L u ∈ TauCeti.differentialOperators R A A A m
  | 0, _, hu => by
    obtain ⟨f, rfl⟩ := mem_orderFiltration_zero.mp hu
    rw [toEndAlgHom_ιA]
    exact (LinearMap.lsmul A A f).restrictScalars_mem_differentialOperators_zero
  | m + 1, _, hu =>
    orderFiltration_succ_induction
      (fun _ hv ↦ TauCeti.differentialOperators_mono (Nat.le_succ m)
        (toEndAlgHom_mem_differentialOperators hv))
      (fun _ hv x ↦ by
        rw [map_mul, toEndAlgHom_ιL, Module.End.mul_eq_comp]
        exact TauCeti.comp_mem_differentialOperators
          (toEndAlgHom_mem_differentialOperators hv)
          ((Connection.self (R := R) (A := A) (L := L)).mem_differentialOperators_one x))
      (by rw [map_zero]; exact zero_mem _)
      (fun _ _ h₁ h₂ ↦ by rw [map_add]; exact add_mem h₁ h₂)
      (fun r _ hw ↦ by rw [map_smul]; exact Submodule.smul_mem _ r hw)
      hu

end ToEndAlgHom

end EnvelopingAlgebra

/-! ### Polynomial Weyl isomorphism and curvature / positive-characteristic witnesses -/

section WeylAndWitnesses

private theorem derivation_sum_apply {k A : Type*} [CommSemiring k] [CommSemiring A] [Algebra k A]
    {ι : Type*} (s : Finset ι) (d : ι → Derivation k A A) (f : A) :
    (∑ i ∈ s, d i) f = ∑ i ∈ s, d i f := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | insert i s hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, _root_.add_apply, ih]

/-- `MvPolynomial σ k`-linear equivalence identifying derivations on `MvPolynomial σ k` with their
values on the coordinate indeterminates `MvPolynomial.X i`. -/
noncomputable def mvPolynomialDerivationEquivFun (k σ : Type*) [CommSemiring k] :
    Derivation k (MvPolynomial σ k) (MvPolynomial σ k) ≃ₗ[MvPolynomial σ k]
      (σ → MvPolynomial σ k) where
  toFun δ i := δ (MvPolynomial.X i)
  invFun f := MvPolynomial.mkDerivation k f
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := MvPolynomial.derivation_ext <| MvPolynomial.mkDerivation_X _ _
  right_inv _ := funext <| MvPolynomial.mkDerivation_X _ _

/-- For finite `σ`, the coordinate partial derivations `MvPolynomial.pderiv i` form an
`MvPolynomial σ k`-basis of `Derivation k (MvPolynomial σ k) (MvPolynomial σ k)`. -/
noncomputable def pderivBasis (k σ : Type*) [CommSemiring k] [Finite σ] :
    Module.Basis σ (MvPolynomial σ k)
      (Derivation k (MvPolynomial σ k) (MvPolynomial σ k)) :=
  Module.Basis.ofEquivFun (mvPolynomialDerivationEquivFun k σ)

/-- The `i`-th coordinate of a derivation `δ` in `pderivBasis k σ` is `δ (MvPolynomial.X i)`. -/
@[simp, grind =] theorem pderivBasis_repr_apply {k σ : Type*} [CommSemiring k] [Finite σ]
    (δ : Derivation k (MvPolynomial σ k) (MvPolynomial σ k)) (i : σ) :
    (pderivBasis k σ).repr δ i = δ (MvPolynomial.X i) := by
  simp [pderivBasis, mvPolynomialDerivationEquivFun]

/-- The `i`-th basis element of `pderivBasis k σ` is `MvPolynomial.pderiv i`. -/
@[simp, grind =] theorem pderivBasis_apply {k σ : Type*} [CommSemiring k] [Finite σ] (i : σ) :
    pderivBasis k σ i = MvPolynomial.pderiv i := by
  classical
  ext j
  have h : (pderivBasis k σ i) (MvPolynomial.X j) = (pderivBasis k σ).repr (pderivBasis k σ i) j :=
    rfl
  rw [h, Module.Basis.repr_self, Finsupp.single_apply, MvPolynomial.pderiv_X, Pi.single_apply]
  by_cases hij : i = j <;> simp [hij, eq_comm]

/-- Over a finite variable set `σ`, every `k`-derivation `δ` of `MvPolynomial σ k` expands as
`∑ i, δ(X_i) • ∂_i`. -/
theorem derivation_mvPolynomial_eq_sum_pderiv {k σ : Type*} [CommSemiring k] [Fintype σ]
    (δ : Derivation k (MvPolynomial σ k) (MvPolynomial σ k)) :
    δ = ∑ i : σ, δ (MvPolynomial.X i) • MvPolynomial.pderiv i := by
  classical
  apply MvPolynomial.derivation_ext
  intro j
  rw [derivation_sum_apply, Finset.sum_eq_single j]
  · rw [_root_.smul_apply, MvPolynomial.pderiv_X_self, smul_eq_mul, mul_one]
  · intro i _ hij
    rw [_root_.smul_apply, MvPolynomial.pderiv_X_of_ne hij.symm, smul_eq_mul, mul_zero]
  · intro hj; exact absurd (Finset.mem_univ j) hj

private theorem lie_pderiv_eq_zero (k σ : Type*) [CommRing k] (i j : σ) :
    ⁅(MvPolynomial.pderiv (R := k) i :
      Derivation k (MvPolynomial σ k) (MvPolynomial σ k)),
      MvPolynomial.pderiv (R := k) j⁆ = 0 := by
  classical
  refine MvPolynomial.derivation_ext fun r ↦ ?_
  change (MvPolynomial.pderiv (R := k) i) ((MvPolynomial.pderiv (R := k) j) (MvPolynomial.X r)) -
    (MvPolynomial.pderiv (R := k) j) ((MvPolynomial.pderiv (R := k) i) (MvPolynomial.X r)) = 0
  by_cases hjr : j = r <;> by_cases hir : i = r <;>
    simp [hjr, hir, MvPolynomial.pderiv_X]

section WeylIso
attribute [local instance 100] LieRing.ofAssociativeRing

private noncomputable def weylToEnvelopingMvPolynomial (k σ : Type*) [CommRing k] :
    WeylAlgebra k σ →ₐ[k]
      EnvelopingAlgebra k (MvPolynomial σ k)
        (Derivation k (MvPolynomial σ k) (MvPolynomial σ k)) :=
  let L := Derivation k (MvPolynomial σ k) (MvPolynomial σ k)
  WeylAlgebra.lift k
    ⟨(fun i ↦ EnvelopingAlgebra.ιA k (MvPolynomial σ k) L (MvPolynomial.X i),
      fun i ↦ EnvelopingAlgebra.ιL k (MvPolynomial σ k) L (MvPolynomial.pderiv i)),
     by
       refine ⟨fun i j ↦ ?_, fun i j ↦ ?_, fun i j hij ↦ ?_, fun i ↦ ?_⟩
       · rw [← map_mul, ← map_mul, mul_comm]
       · have h := (EnvelopingAlgebra.ιL_lie (R := k) (A := MvPolynomial σ k)
           (MvPolynomial.pderiv i : L) (MvPolynomial.pderiv j : L)).symm
         rw [lie_pderiv_eq_zero k σ i j, map_zero, sub_eq_zero] at h
         exact h
       · dsimp only; rw [EnvelopingAlgebra.ιL_mul_ιA]
         have hp : ⁅(MvPolynomial.pderiv i : L), (MvPolynomial.X j : MvPolynomial σ k)⁆ = 0 :=
           MvPolynomial.pderiv_X_of_ne (R := k) hij.symm
         rw [hp, map_zero, add_zero]
       · dsimp only; rw [EnvelopingAlgebra.ιL_mul_ιA]
         have hp : ⁅(MvPolynomial.pderiv i : L), (MvPolynomial.X i : MvPolynomial σ k)⁆ = 1 :=
           MvPolynomial.pderiv_X_self (R := k) i
         rw [hp, map_one]⟩

private theorem weylToEnveloping_ofMvPolynomialX (k σ : Type*) [CommRing k]
    (p : MvPolynomial σ k) :
    weylToEnvelopingMvPolynomial k σ (WeylAlgebra.ofMvPolynomialX k σ p) =
      EnvelopingAlgebra.ιA k (MvPolynomial σ k)
        (Derivation k (MvPolynomial σ k) (MvPolynomial σ k)) p := by
  induction p using MvPolynomial.induction_on with
  | C r =>
    rw [WeylAlgebra.ofMvPolynomialX_C, (weylToEnvelopingMvPolynomial k σ).commutes r,
      MvPolynomial.C_eq_smul_one, Algebra.smul_def, map_mul, map_one, mul_one,
      (EnvelopingAlgebra.ιA k _ _).commutes r]
  | add p q hp hq => rw [map_add, map_add, map_add, hp, hq]
  | mul_X p i hp =>
    rw [map_mul, map_mul, map_mul, WeylAlgebra.ofMvPolynomialX_X, hp]
    simp [weylToEnvelopingMvPolynomial]

private noncomputable def derivationToWeylLieHom (k σ : Type*) [CommRing k] [Fintype σ] :
    Derivation k (MvPolynomial σ k) (MvPolynomial σ k) →ₗ⁅k⁆ WeylAlgebra k σ where
  toFun δ := ∑ i : σ, WeylAlgebra.ofMvPolynomialX k σ (δ (MvPolynomial.X i)) * WeylAlgebra.D k i
  map_add' _ _ := by simp [map_add, add_mul, Finset.sum_add_distrib]
  map_smul' _ _ := by simp [map_smul, Finset.smul_sum]
  map_lie' {δ₁ δ₂} := by
    let α := WeylAlgebra.ofMvPolynomialX k σ
    have hexpand : ∀ (d₁ d₂ : Derivation k (MvPolynomial σ k) (MvPolynomial σ k)),
        (∑ i : σ, α (d₁ (MvPolynomial.X i)) * WeylAlgebra.D k i) *
          (∑ j : σ, α (d₂ (MvPolynomial.X j)) * WeylAlgebra.D k j) =
        (∑ i : σ, ∑ j : σ, α (d₁ (MvPolynomial.X i) * d₂ (MvPolynomial.X j)) *
            (WeylAlgebra.D k i * WeylAlgebra.D k j)) +
          ∑ j : σ, α (d₁ (d₂ (MvPolynomial.X j))) * WeylAlgebra.D k j := fun d₁ d₂ ↦ by
      rw [Finset.sum_mul]; simp_rw [Finset.mul_sum]
      have hterm : ∀ i j : σ,
          (α (d₁ (MvPolynomial.X i)) * WeylAlgebra.D k i) *
              (α (d₂ (MvPolynomial.X j)) * WeylAlgebra.D k j) =
            α (d₁ (MvPolynomial.X i) * d₂ (MvPolynomial.X j)) *
                (WeylAlgebra.D k i * WeylAlgebra.D k j) +
              α (d₁ (MvPolynomial.X i) * MvPolynomial.pderiv i (d₂ (MvPolynomial.X j))) *
                WeylAlgebra.D k j := fun i j ↦ by
        have hD := WeylAlgebra.D_mul_ofMvPolynomialX k i (d₂ (MvPolynomial.X j))
        calc (α (d₁ (MvPolynomial.X i)) * WeylAlgebra.D k i) *
              (α (d₂ (MvPolynomial.X j)) * WeylAlgebra.D k j)
            = α (d₁ (MvPolynomial.X i)) * (WeylAlgebra.D k i * α (d₂ (MvPolynomial.X j))) *
                WeylAlgebra.D k j := by simp only [mul_assoc]
          _ = _ := by rw [hD]; simp only [α, mul_add, add_mul, ← mul_assoc, ← map_mul]
      simp_rw [hterm, Finset.sum_add_distrib]
      congr 1; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← Finset.sum_mul, ← map_sum]; congr 2
      conv_rhs => rw [derivation_mvPolynomial_eq_sum_pderiv d₁]
      rw [derivation_sum_apply]; simp [_root_.smul_apply]
    change ∑ j : σ, α (⁅δ₁, δ₂⁆ (MvPolynomial.X j)) * WeylAlgebra.D k j =
      (∑ i : σ, α (δ₁ (MvPolynomial.X i)) * WeylAlgebra.D k i) *
        (∑ j : σ, α (δ₂ (MvPolynomial.X j)) * WeylAlgebra.D k j) -
      (∑ i : σ, α (δ₂ (MvPolynomial.X i)) * WeylAlgebra.D k i) *
        (∑ j : σ, α (δ₁ (MvPolynomial.X j)) * WeylAlgebra.D k j)
    rw [hexpand δ₁ δ₂, hexpand δ₂ δ₁]
    have hsymm :
        (∑ i : σ, ∑ j : σ, α (δ₂ (MvPolynomial.X i) * δ₁ (MvPolynomial.X j)) *
            (WeylAlgebra.D k i * WeylAlgebra.D k j)) =
        ∑ i : σ, ∑ j : σ, α (δ₁ (MvPolynomial.X i) * δ₂ (MvPolynomial.X j)) *
            (WeylAlgebra.D k i * WeylAlgebra.D k j) := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
        rw [mul_comm (δ₂ (MvPolynomial.X j)), WeylAlgebra.D_mul_D j i]
    rw [hsymm, add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [← sub_mul, ← map_sub]; rfl

private noncomputable def mvPolynomialWeylPair (k σ : Type*) [CommRing k] [Fintype σ] :
    EnvelopingPair k (MvPolynomial σ k)
      (Derivation k (MvPolynomial σ k) (MvPolynomial σ k)) (WeylAlgebra k σ) :=
  EnvelopingPair.ofLieHom (WeylAlgebra.ofMvPolynomialX k σ) (derivationToWeylLieHom k σ)
    (fun f δ ↦ by
      change (∑ i : σ, WeylAlgebra.ofMvPolynomialX k σ (f * δ (MvPolynomial.X i)) *
          WeylAlgebra.D k i) =
        WeylAlgebra.ofMvPolynomialX k σ f *
          ∑ i : σ, WeylAlgebra.ofMvPolynomialX k σ (δ (MvPolynomial.X i)) * WeylAlgebra.D k i
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [map_mul, mul_assoc])
    (fun δ f ↦ by
      let α := WeylAlgebra.ofMvPolynomialX k σ
      change (∑ i : σ, α (δ (MvPolynomial.X i)) * WeylAlgebra.D k i) * α f -
          α f * (∑ i : σ, α (δ (MvPolynomial.X i)) * WeylAlgebra.D k i) = α (δ f)
      rw [Finset.sum_mul, Finset.mul_sum]
      have hterm : ∀ i : σ,
          (α (δ (MvPolynomial.X i)) * WeylAlgebra.D k i) * α f =
            α f * (α (δ (MvPolynomial.X i)) * WeylAlgebra.D k i) +
              α (δ (MvPolynomial.X i) * MvPolynomial.pderiv i f) := fun i ↦ by
        rw [mul_assoc, WeylAlgebra.D_mul_ofMvPolynomialX, mul_add, ← mul_assoc, ← map_mul,
          mul_comm (δ (MvPolynomial.X i)) f, map_mul, mul_assoc, ← map_mul]
      simp_rw [hterm, Finset.sum_add_distrib, add_sub_cancel_left, ← map_sum]
      congr 1
      conv_rhs => rw [derivation_mvPolynomial_eq_sum_pderiv δ]
      rw [derivation_sum_apply]; simp [_root_.smul_apply])

private noncomputable def envelopingMvPolynomialToWeyl (k σ : Type*) [CommRing k] [Fintype σ] :
    EnvelopingAlgebra k (MvPolynomial σ k)
      (Derivation k (MvPolynomial σ k) (MvPolynomial σ k)) →ₐ[k] WeylAlgebra k σ :=
  EnvelopingAlgebra.liftEquiv (mvPolynomialWeylPair k σ)

private theorem envelopingMvPolynomialToWeyl_ιL_pderiv (k σ : Type*) [CommRing k] [Fintype σ]
    (i : σ) :
    envelopingMvPolynomialToWeyl k σ (EnvelopingAlgebra.ιL k _ _ (MvPolynomial.pderiv i)) =
      WeylAlgebra.D k i := by
  classical
  rw [envelopingMvPolynomialToWeyl, EnvelopingAlgebra.liftEquiv_ιL]
  change ∑ j : σ, WeylAlgebra.ofMvPolynomialX k σ (MvPolynomial.pderiv i (MvPolynomial.X j)) *
    WeylAlgebra.D k j = WeylAlgebra.D k i
  rw [Finset.sum_eq_single i]
  · rw [MvPolynomial.pderiv_X_self, map_one, one_mul]
  · intro j _ hji; rw [MvPolynomial.pderiv_X_of_ne hji, map_zero, zero_mul]
  · intro hi; exact absurd (Finset.mem_univ i) hi

/-- **Polynomial Weyl isomorphism**: for any commutative ring `k` and finite variable type `σ`,
Rinehart's universal enveloping algebra of `MvPolynomial σ k` along its derivation Lie–Rinehart
algebra is canonically `k`-algebra isomorphic to `WeylAlgebra k σ`. -/
noncomputable def envelopingMvPolynomialEquivWeylAlgebra (k σ : Type*) [CommRing k] [Fintype σ] :
    EnvelopingAlgebra k (MvPolynomial σ k)
      (Derivation k (MvPolynomial σ k) (MvPolynomial σ k)) ≃ₐ[k] WeylAlgebra k σ :=
  AlgEquiv.ofAlgHom (envelopingMvPolynomialToWeyl k σ) (weylToEnvelopingMvPolynomial k σ)
    (WeylAlgebra.algHom_ext
      (fun i ↦ by
        simp [weylToEnvelopingMvPolynomial, envelopingMvPolynomialToWeyl, mvPolynomialWeylPair])
      (fun i ↦ by
        simp [weylToEnvelopingMvPolynomial, envelopingMvPolynomialToWeyl_ιL_pderiv]))
    (EnvelopingAlgebra.hom_ext
      (AlgHom.ext fun p ↦ by
        simp [envelopingMvPolynomialToWeyl, mvPolynomialWeylPair, weylToEnveloping_ofMvPolynomialX])
      (LinearMap.ext fun δ ↦ by
        simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, AlgHom.comp_apply,
          AlgHom.id_apply, envelopingMvPolynomialToWeyl, EnvelopingAlgebra.liftEquiv_ιL]
        change weylToEnvelopingMvPolynomial k σ
          (∑ i : σ, WeylAlgebra.ofMvPolynomialX k σ (δ (MvPolynomial.X i)) * WeylAlgebra.D k i) = _
        rw [map_sum]
        have hterm : ∀ i : σ, weylToEnvelopingMvPolynomial k σ
            (WeylAlgebra.ofMvPolynomialX k σ (δ (MvPolynomial.X i)) * WeylAlgebra.D k i) =
            EnvelopingAlgebra.ιL k _ _ (δ (MvPolynomial.X i) • MvPolynomial.pderiv i) := fun i ↦ by
          rw [map_mul, weylToEnveloping_ofMvPolynomialX, EnvelopingAlgebra.ιL_smul]
          simp [weylToEnvelopingMvPolynomial]
        simp_rw [hterm, ← map_sum, ← derivation_mvPolynomial_eq_sum_pderiv δ]))

/-- `envelopingMvPolynomialEquivWeylAlgebra k σ` sends `ιA k _ _ p` to
`WeylAlgebra.ofMvPolynomialX k σ p`. -/
@[simp, grind =]
theorem envelopingMvPolynomialEquivWeylAlgebra_ιA (k σ : Type*) [CommRing k] [Fintype σ]
    (p : MvPolynomial σ k) :
    envelopingMvPolynomialEquivWeylAlgebra k σ (EnvelopingAlgebra.ιA k _ _ p) =
      WeylAlgebra.ofMvPolynomialX k σ p :=
  EnvelopingAlgebra.liftEquiv_ιA (mvPolynomialWeylPair k σ) p

/-- `envelopingMvPolynomialEquivWeylAlgebra k σ` sends `ιL k _ _ (MvPolynomial.pderiv i)` to
`WeylAlgebra.D k i`. -/
@[simp, grind =]
theorem envelopingMvPolynomialEquivWeylAlgebra_ιL_pderiv (k σ : Type*) [CommRing k] [Fintype σ]
    (i : σ) :
    envelopingMvPolynomialEquivWeylAlgebra k σ
        (EnvelopingAlgebra.ιL k _ _ (MvPolynomial.pderiv i)) = WeylAlgebra.D k i :=
  envelopingMvPolynomialToWeyl_ιL_pderiv k σ i

/-- The inverse of `envelopingMvPolynomialEquivWeylAlgebra k σ` sends `WeylAlgebra.X k i` to
`ιA k _ _ (MvPolynomial.X i)`. -/
@[simp, grind =]
theorem envelopingMvPolynomialEquivWeylAlgebra_symm_X (k σ : Type*) [CommRing k] [Fintype σ]
    (i : σ) :
    (envelopingMvPolynomialEquivWeylAlgebra k σ).symm (WeylAlgebra.X k i) =
      EnvelopingAlgebra.ιA k _ _ (MvPolynomial.X i) :=
  WeylAlgebra.lift_X _ i

/-- The inverse of `envelopingMvPolynomialEquivWeylAlgebra k σ` sends `WeylAlgebra.D k i` to
`ιL k _ _ (MvPolynomial.pderiv i)`. -/
@[simp, grind =]
theorem envelopingMvPolynomialEquivWeylAlgebra_symm_D (k σ : Type*) [CommRing k] [Fintype σ]
    (i : σ) :
    (envelopingMvPolynomialEquivWeylAlgebra k σ).symm (WeylAlgebra.D k i) =
      EnvelopingAlgebra.ιL k _ _ (MvPolynomial.pderiv i) :=
  WeylAlgebra.lift_D _ i

end WeylIso

/-! ### Non-vacuity and positive-characteristic separation witnesses -/

/-- Explicit curved connection `∇_δ(f) = δ(f) + δ(X_0) X_1 f` on `MvPolynomial (Fin 2) k`. -/
noncomputable def nonFlatMvPolynomialConnection (k : Type*) [CommRing k] :
    Connection k (MvPolynomial (Fin 2) k)
      (Derivation k (MvPolynomial (Fin 2) k) (MvPolynomial (Fin 2) k))
      (MvPolynomial (Fin 2) k) where
  toFun δ :=
    { toFun := fun f ↦ δ f + δ (MvPolynomial.X 0) * MvPolynomial.X 1 * f
      map_add' := fun _ _ ↦ by simp only [map_add]; ring
      map_smul' := fun _ _ ↦ by
        simp only [Derivation.map_smul, RingHom.id_apply, smul_add, Algebra.mul_smul_comm] }
  map_add' δ₁ δ₂ := LinearMap.ext fun f ↦ by
    change (δ₁ + δ₂) f + (δ₁ + δ₂) (MvPolynomial.X 0) * MvPolynomial.X 1 * f =
      (δ₁ f + δ₁ (MvPolynomial.X 0) * MvPolynomial.X 1 * f) +
        (δ₂ f + δ₂ (MvPolynomial.X 0) * MvPolynomial.X 1 * f)
    simp only [_root_.add_apply]; ring
  map_smul' r δ := LinearMap.ext fun f ↦ by
    change (r • δ) f + (r • δ) (MvPolynomial.X 0) * MvPolynomial.X 1 * f =
      r • (δ f + δ (MvPolynomial.X 0) * MvPolynomial.X 1 * f)
    simp only [_root_.smul_apply, smul_add, Algebra.smul_mul_assoc]
  map_smul_left' a δ f := by
    change (a • δ) f + (a • δ) (MvPolynomial.X 0) * MvPolynomial.X 1 * f =
      a • (δ f + δ (MvPolynomial.X 0) * MvPolynomial.X 1 * f)
    simp only [_root_.smul_apply, smul_eq_mul]; ring
  leibniz' δ a f := by
    change δ (a * f) + δ (MvPolynomial.X 0) * MvPolynomial.X 1 * (a * f) =
      δ a * f + a * (δ f + δ (MvPolynomial.X 0) * MvPolynomial.X 1 * f)
    rw [δ.leibniz, smul_eq_mul, smul_eq_mul]; ring

/-- Evaluation formula for `nonFlatMvPolynomialConnection k` on a derivation `δ` and polynomial
`f`. -/
@[simp, grind =] theorem nonFlatMvPolynomialConnection_apply (k : Type*) [CommRing k]
    (δ : Derivation k (MvPolynomial (Fin 2) k) (MvPolynomial (Fin 2) k))
    (f : MvPolynomial (Fin 2) k) :
    nonFlatMvPolynomialConnection k δ f =
      δ f + δ (MvPolynomial.X 0) * MvPolynomial.X 1 * f := by rfl

/-- Curvature of `nonFlatMvPolynomialConnection k` on `![∂_1, ∂_0]` at `1` equals `1`. -/
theorem curvature_nonFlatMvPolynomialConnection_pderiv_one (k : Type*) [CommRing k] :
    (nonFlatMvPolynomialConnection k).curvature
        ![MvPolynomial.pderiv 1, MvPolynomial.pderiv 0] 1 = 1 := by
  have hcomm := lie_pderiv_eq_zero k (Fin 2) 1 0
  have h01 : ((0 : Fin 2) ≠ 1) := by decide
  rw [Connection.curvature_apply, Connection.curvatureEnd_apply, hcomm, Connection.apply_zero,
    sub_zero, nonFlatMvPolynomialConnection_apply, nonFlatMvPolynomialConnection_apply,
    nonFlatMvPolynomialConnection_apply, nonFlatMvPolynomialConnection_apply]
  simp [MvPolynomial.pderiv_X_of_ne h01]

/-- Over any nontrivial commutative ring `k`, `nonFlatMvPolynomialConnection k` is not flat. -/
theorem not_isFlat_nonFlatMvPolynomialConnection (k : Type*) [CommRing k] [Nontrivial k] :
    ¬ (nonFlatMvPolynomialConnection k).IsFlat := by
  intro hflat
  have h := LinearMap.congr_fun (hflat (MvPolynomial.pderiv 1) (MvPolynomial.pderiv 0)) 1
  rw [← Connection.curvature_apply, curvature_nonFlatMvPolynomialConnection_pderiv_one,
    LinearMap.zero_apply] at h
  exact one_ne_zero h

/-- Over `[CommRing k] [Nontrivial k]`, `MvPolynomial (Fin 2) k` admits both flat and curved
connections. -/
theorem exists_isFlat_and_not_isFlat_mvPolynomial (k : Type*) [CommRing k] [Nontrivial k] :
    (∃ conn : Connection k (MvPolynomial (Fin 2) k)
        (Derivation k (MvPolynomial (Fin 2) k) (MvPolynomial (Fin 2) k))
        (MvPolynomial (Fin 2) k), conn.IsFlat) ∧
      (∃ conn : Connection k (MvPolynomial (Fin 2) k)
        (Derivation k (MvPolynomial (Fin 2) k) (MvPolynomial (Fin 2) k))
        (MvPolynomial (Fin 2) k), ¬ conn.IsFlat) :=
  ⟨⟨Connection.self, Connection.isFlat_self⟩,
   ⟨nonFlatMvPolynomialConnection k, not_isFlat_nonFlatMvPolynomialConnection k⟩⟩

/-- Over `[CommRing k] [Nontrivial k]`, `MvPolynomial (Fin 1) k` equipped with `Connection.self`
admits both horizontal and non-horizontal `MvPolynomial (Fin 1) k`-linear endomorphisms. -/
theorem exists_isHorizontalMap_and_not_isHorizontalMap_mvPolynomial (k : Type*) [CommRing k]
    [Nontrivial k] :
    (∃ φ : MvPolynomial (Fin 1) k →ₗ[MvPolynomial (Fin 1) k] MvPolynomial (Fin 1) k,
        Connection.IsHorizontalMap
          (Connection.self (R := k) (A := MvPolynomial (Fin 1) k)
            (L := Derivation k (MvPolynomial (Fin 1) k) (MvPolynomial (Fin 1) k)))
          (Connection.self (R := k) (A := MvPolynomial (Fin 1) k)
            (L := Derivation k (MvPolynomial (Fin 1) k) (MvPolynomial (Fin 1) k))) φ) ∧
      (∃ φ : MvPolynomial (Fin 1) k →ₗ[MvPolynomial (Fin 1) k] MvPolynomial (Fin 1) k,
        ¬ Connection.IsHorizontalMap
            (Connection.self (R := k) (A := MvPolynomial (Fin 1) k)
              (L := Derivation k (MvPolynomial (Fin 1) k) (MvPolynomial (Fin 1) k)))
            (Connection.self (R := k) (A := MvPolynomial (Fin 1) k)
              (L := Derivation k (MvPolynomial (Fin 1) k) (MvPolynomial (Fin 1) k))) φ) := by
  refine ⟨⟨LinearMap.id, Connection.IsHorizontalMap.id _⟩,
    ⟨LinearMap.lsmul (MvPolynomial (Fin 1) k) (MvPolynomial (Fin 1) k) (MvPolynomial.X 0), ?_⟩⟩
  intro h
  have h0 := h (MvPolynomial.pderiv 0) 1
  simp only [LinearMap.lsmul_apply, smul_eq_mul, mul_one, Connection.self_apply] at h0
  change MvPolynomial.X 0 * MvPolynomial.pderiv (R := k) 0 (1 : MvPolynomial (Fin 1) k) =
    MvPolynomial.pderiv (R := k) 0 (MvPolynomial.X 0 : MvPolynomial (Fin 1) k) at h0
  rw [Derivation.map_one_eq_zero, mul_zero, MvPolynomial.pderiv_X_self] at h0
  exact zero_ne_one h0

/-- Every `m`-th Hasse derivative `Polynomial.hasseDeriv m` on `R[X]` belongs to
`TauCeti.differentialOperators R R[X] R[X] R[X] m`. -/
theorem hasseDeriv_mem_differentialOperators (R : Type*) [CommRing R] :
    ∀ m : ℕ, (Polynomial.hasseDeriv m : R[X] →ₗ[R] R[X]) ∈
      TauCeti.differentialOperators R R[X] R[X] R[X] m := by
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
    rcases m with _ | m
    · rw [Polynomial.hasseDeriv_zero]
      exact (LinearMap.id : R[X] →ₗ[R[X]] R[X]).restrictScalars_mem_differentialOperators_zero
    · rw [TauCeti.mem_differentialOperators_succ_iff]
      intro a
      have hcomm : TauCeti.smulCommutator R a (Polynomial.hasseDeriv (m + 1) : R[X] →ₗ[R] R[X]) =
          ∑ ij ∈ Finset.antidiagonal m,
            Polynomial.hasseDeriv (ij.1 + 1) a • Polynomial.hasseDeriv ij.2 :=
        LinearMap.ext fun f ↦ by
          rw [TauCeti.smulCommutator_apply_apply, smul_eq_mul, smul_eq_mul,
            Polynomial.hasseDeriv_mul, Finset.Nat.sum_antidiagonal_succ,
            Polynomial.hasseDeriv_zero', add_sub_cancel_left, LinearMap.sum_apply]
          simp [smul_eq_mul]
      rw [hcomm]
      refine sum_mem fun ij hij ↦ ?_
      have hij_eq := Finset.mem_antidiagonal.mp hij
      have hj : ij.2 ≤ m := by omega
      exact TauCeti.smul_mem_differentialOperators _
        (TauCeti.differentialOperators_mono hj (ih ij.2 (Nat.lt_succ_of_le hj)))

/-- Over `ZMod 2`, `Polynomial.hasseDeriv 2` has Grothendieck differential order at most `2`. -/
theorem hasseDeriv_two_mem_differentialOperators_zmod_two :
    (Polynomial.hasseDeriv 2 : (ZMod 2)[X] →ₗ[ZMod 2] (ZMod 2)[X]) ∈
      TauCeti.differentialOperators (ZMod 2) (ZMod 2)[X] (ZMod 2)[X] (ZMod 2)[X] 2 :=
  hasseDeriv_mem_differentialOperators (ZMod 2) 2

/-- **Positive-characteristic separation**: over `ZMod 2` on `A = (ZMod 2)[X]`, the second Hasse
derivative `Polynomial.hasseDeriv 2` lies outside `(EnvelopingAlgebra.toEndAlgHom ...).range`. -/
theorem hasseDeriv_two_notMem_range_toEndAlgHom_zmod_two :
    (Polynomial.hasseDeriv 2 : (ZMod 2)[X] →ₗ[ZMod 2] (ZMod 2)[X]) ∉
      (EnvelopingAlgebra.toEndAlgHom (ZMod 2) (ZMod 2)[X]
        (Derivation (ZMod 2) (ZMod 2)[X] (ZMod 2)[X])).range := by
  rintro ⟨u, hu⟩
  change EnvelopingAlgebra.toEndAlgHom (ZMod 2) (ZMod 2)[X]
    (Derivation (ZMod 2) (ZMod 2)[X] (ZMod 2)[X]) u = Polynomial.hasseDeriv 2 at hu
  let S : Subalgebra (ZMod 2) (Module.End (ZMod 2) (ZMod 2)[X]) :=
    { carrier := {P | ∀ f : (ZMod 2)[X],
        f.coeff 0 = 0 ∧ f.coeff 1 = 0 → (P f).coeff 0 = 0 ∧ (P f).coeff 1 = 0}
      mul_mem' := fun {P Q} hP hQ f hf ↦ hP (Q f) (hQ f hf)
      one_mem' := fun _ hf ↦ hf
      add_mem' := fun {P Q} hP hQ f hf ↦ by
        simp [(hP f hf).1, (hQ f hf).1, (hP f hf).2, (hQ f hf).2]
      zero_mem' := fun _ _ ↦ by simp
      algebraMap_mem' := fun r f hf ↦ by simp [Algebra.algebraMap_eq_smul_one, hf.1, hf.2] }
  have hmul_mem : ∀ (g f : (ZMod 2)[X]),
      f.coeff 0 = 0 ∧ f.coeff 1 = 0 → (g * f).coeff 0 = 0 ∧ (g * f).coeff 1 = 0 := fun g f hf ↦ by
    refine ⟨by rw [Polynomial.mul_coeff_zero, hf.1, mul_zero], ?_⟩
    rw [Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_succ,
      Finset.Nat.antidiagonal_zero, Finset.sum_singleton]
    simp [hf.1, hf.2]
  have huS : EnvelopingAlgebra.toEndAlgHom (ZMod 2) (ZMod 2)[X]
      (Derivation (ZMod 2) (ZMod 2)[X] (ZMod 2)[X]) u ∈ S := by
    refine EnvelopingAlgebra.induction (fun g f hf ↦ ?_) (fun δ f hf ↦ ?_)
      (fun a b ha hb ↦ by rw [map_add]; exact S.add_mem ha hb)
      (fun a b ha hb ↦ by rw [map_mul]; exact S.mul_mem ha hb) u
    · rw [EnvelopingAlgebra.toEndAlgHom_ιA_apply]; exact hmul_mem g f hf
    · rw [EnvelopingAlgebra.toEndAlgHom_ιL_apply]
      change (δ f).coeff 0 = 0 ∧ (δ f).coeff 1 = 0
      have hδ : δ = δ Polynomial.X • Polynomial.derivative' :=
        Polynomial.derivation_ext (by simp)
      rw [hδ, _root_.smul_apply, Polynomial.derivative'_apply, smul_eq_mul]
      refine hmul_mem (δ Polynomial.X) (Polynomial.derivative f) ⟨?_, ?_⟩
      · simp [Polynomial.coeff_derivative, hf.2]
      · rw [Polynomial.coeff_derivative]
        have h2 : ((1 : ZMod 2) + 1) = 0 := by decide
        simp [h2]
  rw [hu] at huS
  have hX2 : ((Polynomial.X ^ 2 : (ZMod 2)[X]).coeff 0 = 0) ∧
      ((Polynomial.X ^ 2 : (ZMod 2)[X]).coeff 1 = 0) := by simp [Polynomial.coeff_X_pow]
  have h0 := (huS (Polynomial.X ^ 2) hX2).1
  rw [Polynomial.hasseDeriv_coeff, zero_add, Nat.choose_self, Nat.cast_one, one_mul,
    Polynomial.coeff_X_pow_self] at h0
  exact one_ne_zero h0

end WeylAndWitnesses

end LieRinehartAlgebra
