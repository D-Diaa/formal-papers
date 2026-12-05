module

public import Mathlib.LinearAlgebra.Finsupp.VectorSpace
public import Mathlib.RingTheory.Coalgebra.Convolution
public import Mathlib.RingTheory.FormalGroup.Basic

/-!
# Formal Group Ring Carrier, Duality Pairing, and Divided-Power Coalgebra

Let `R` be an arbitrary commutative ring and `F` an arbitrary (not necessarily commutative)
one-dimensional formal group law over `R`. This module defines the carrier `F.GroupRing` (`R[F]`,
or hyperalgebra) as a free `R`-module on `{β_k}_{k ∈ ℕ}`, constructs the canonical duality pairing
`⟨-, -⟩ : R[F] →ₗ[R] PowerSeries R →ₗ[R] R` with two-sided nondegeneracy, equips `F.GroupRing` with
its unconditionally cocommutative divided-power `R`-coalgebra structure, and identifies
`PowerSeries R` with the convolution `R`-algebra `WithConv (F.GroupRing →ₗ[R] R)`.

## Main declarations

- `FormalGroup.GroupRing`: carrier of the formal group ring `R[F]`, equipped with `AddCommGroup`,
  `Module R`, `Module.Free R`, `Nontrivial` (over `[Nontrivial R]`), `Coalgebra R`, and
  `Coalgebra.IsCocomm R`.
- `FormalGroup.GroupRing.toFinsuppLinearEquiv`, `FormalGroup.GroupRing.coeff`,
  `FormalGroup.GroupRing.single`, `FormalGroup.GroupRing.basisElem`,
  `FormalGroup.GroupRing.basis`, `FormalGroup.GroupRing.linearMap_ext`: coordinate projections,
  single-coordinate constructors, and the canonical `ℕ`-indexed `R`-basis `{β_k}_{k ∈ ℕ}`.
- `FormalGroup.GroupRing.pairing`, `FormalGroup.GroupRing.pairing_eq_zero_iff_left`,
  `FormalGroup.GroupRing.ext_pairing`, `FormalGroup.GroupRing.pairing_eq_zero_iff_right`,
  `FormalGroup.GroupRing.dualLinearEquiv`: canonical duality pairing `⟨β_k, f⟩ = [X^k] f(X)`,
  two-sided separation, and the induced `R`-linear equivalence `PowerSeries R ≃ₗ[R] (R[F] →ₗ[R] R)`.
- `FormalGroup.GroupRing.instCoalgebraStruct`, `FormalGroup.GroupRing.instCoalgebra`,
  `FormalGroup.GroupRing.instIsCocomm`, `FormalGroup.GroupRing.pairing_comul`,
  `FormalGroup.GroupRing.dualConvAlgEquiv`: divided-power coalgebra structure, product-coproduct
  duality, and the convolution `R`-algebra equivalence
  `PowerSeries R ≃ₐ[R] WithConv (R[F] →ₗ[R] R)`.
-/

@[expose] public section

open scoped TensorProduct

namespace FormalGroup

noncomputable section

/-! ### 1. Carrier, Free Module Basis, and Coordinate API -/

section Carrier

variable {R : Type*} [CommRing R]

/-- The **formal group ring** (or hyperalgebra) `R[F]` of a one-dimensional formal group law `F`
over a commutative ring `R`, modeled on finitely supported sequences `ℕ →₀ R` representing finite
`R`-linear combinations `∑ k, x_k β_k` of canonical basis elements `{β_k}_{k ∈ ℕ}`. -/
@[ext]
structure GroupRing (F : FormalGroup R) where
  /-- Underlying finitely supported coordinate sequence. -/
  toFinsupp : ℕ →₀ R

namespace GroupRing

/-- Zero element of `F.GroupRing`. -/
instance instZero (F : FormalGroup R) : Zero F.GroupRing := ⟨⟨0⟩⟩

/-- Addition on `F.GroupRing`. -/
instance instAdd (F : FormalGroup R) : Add F.GroupRing := ⟨fun x y ↦ ⟨x.toFinsupp + y.toFinsupp⟩⟩

/-- Negation on `F.GroupRing`. -/
instance instNeg (F : FormalGroup R) : Neg F.GroupRing := ⟨fun x ↦ ⟨-x.toFinsupp⟩⟩

/-- Subtraction on `F.GroupRing`. -/
instance instSub (F : FormalGroup R) : Sub F.GroupRing := ⟨fun x y ↦ ⟨x.toFinsupp - y.toFinsupp⟩⟩

/-- Natural-number scalar multiplication on `F.GroupRing`. -/
instance instSMulNat (F : FormalGroup R) : SMul ℕ F.GroupRing := ⟨fun n x ↦ ⟨n • x.toFinsupp⟩⟩

/-- Integer scalar multiplication on `F.GroupRing`. -/
instance instSMulInt (F : FormalGroup R) : SMul ℤ F.GroupRing := ⟨fun n x ↦ ⟨n • x.toFinsupp⟩⟩

/-- Base-ring scalar multiplication on `F.GroupRing`. -/
instance instSMul (F : FormalGroup R) : SMul R F.GroupRing := ⟨fun r x ↦ ⟨r • x.toFinsupp⟩⟩

/-- The underlying `Finsupp` of `0 : F.GroupRing` is `0`. -/
@[simp, grind =] theorem toFinsupp_zero (F : FormalGroup R) : (0 : F.GroupRing).toFinsupp = 0 := rfl

/-- The underlying `Finsupp` of `x + y` in `F.GroupRing` is `x.toFinsupp + y.toFinsupp`. -/
@[simp, grind =] theorem toFinsupp_add (F : FormalGroup R) (x y : F.GroupRing) :
    (x + y).toFinsupp = x.toFinsupp + y.toFinsupp := rfl

/-- The underlying `Finsupp` of `-x` in `F.GroupRing` is `-x.toFinsupp`. -/
@[simp, grind =] theorem toFinsupp_neg (F : FormalGroup R) (x : F.GroupRing) :
    (-x).toFinsupp = -x.toFinsupp := rfl

/-- The underlying `Finsupp` of `x - y` in `F.GroupRing` is `x.toFinsupp - y.toFinsupp`. -/
@[simp, grind =] theorem toFinsupp_sub (F : FormalGroup R) (x y : F.GroupRing) :
    (x - y).toFinsupp = x.toFinsupp - y.toFinsupp := rfl

/-- The underlying `Finsupp` of `r • x` in `F.GroupRing` is `r • x.toFinsupp`. -/
@[simp, grind =] theorem toFinsupp_smul (F : FormalGroup R) (r : R) (x : F.GroupRing) :
    (r • x).toFinsupp = r • x.toFinsupp := rfl

/-- Injectivity of the underlying coordinate sequence map `toFinsupp`. -/
theorem toFinsupp_injective (F : FormalGroup R) :
    Function.Injective (GroupRing.toFinsupp (F := F)) :=
  fun _ _ ↦ GroupRing.ext

/-- Additive commutative group structure on `F.GroupRing`. -/
instance instAddCommGroup (F : FormalGroup R) : AddCommGroup F.GroupRing :=
  (toFinsupp_injective F).addCommGroup _ rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

/-- `R`-module structure on `F.GroupRing`. -/
instance instModule (F : FormalGroup R) : Module R F.GroupRing :=
  Function.Injective.module R ⟨⟨toFinsupp, rfl⟩, fun _ _ ↦ rfl⟩ (toFinsupp_injective F)
    fun _ _ ↦ rfl

/-- The canonical `R`-linear equivalence identifying `F.GroupRing` with `ℕ →₀ R`. -/
def toFinsuppLinearEquiv (F : FormalGroup R) : F.GroupRing ≃ₗ[R] (ℕ →₀ R) where
  toFun := toFinsupp
  invFun := mk
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Applying `toFinsuppLinearEquiv F` extracts the underlying `Finsupp`. -/
@[simp, grind =]
theorem toFinsuppLinearEquiv_apply (F : FormalGroup R) (x : F.GroupRing) :
    toFinsuppLinearEquiv F x = x.toFinsupp := rfl

/-- The inverse of `toFinsuppLinearEquiv F` wraps a `Finsupp` as an element of `F.GroupRing`. -/
@[simp, grind =]
theorem toFinsuppLinearEquiv_symm_apply (F : FormalGroup R) (f : ℕ →₀ R) :
    (toFinsuppLinearEquiv F).symm f = ⟨f⟩ := rfl

/-- The `k`-th coordinate projection `[k] : R[F] →ₗ[R] R` sending `∑ x_n β_n` to `x_k`. -/
def coeff (F : FormalGroup R) (k : ℕ) : F.GroupRing →ₗ[R] R :=
  (Finsupp.lapply k).comp (toFinsuppLinearEquiv F).toLinearMap

/-- Definitional formula for the `k`-th coordinate projection `coeff F k`. -/
theorem coeff_def (F : FormalGroup R) (k : ℕ) :
    coeff F k = (Finsupp.lapply k).comp (toFinsuppLinearEquiv F).toLinearMap := rfl

/-- The `k`-th coordinate of `⟨f⟩ : F.GroupRing` is `f k`. -/
@[simp, grind =]
theorem coeff_mk (F : FormalGroup R) (k : ℕ) (f : ℕ →₀ R) :
    coeff F k ⟨f⟩ = f k := rfl

/-- Two elements of `F.GroupRing` are equal if and only if all their coordinates agree. -/
@[ext]
theorem ext_coeff {F : FormalGroup R} {x y : F.GroupRing}
    (h : ∀ k, coeff F k x = coeff F k y) : x = y :=
  GroupRing.ext (Finsupp.ext h)

/-- Single-coordinate element `r β_k` in `F.GroupRing`. -/
def single (F : FormalGroup R) (k : ℕ) (r : R) : F.GroupRing := ⟨Finsupp.single k r⟩

/-- Definitional formula for `single F k r`. -/
theorem single_def (F : FormalGroup R) (k : ℕ) (r : R) :
    single F k r = ⟨Finsupp.single k r⟩ := rfl

/-- The `k`-th canonical basis element `β_k = single F k 1` of `F.GroupRing`. -/
def basisElem (F : FormalGroup R) (k : ℕ) : F.GroupRing := single F k 1

/-- Definitional formula for `basisElem F k` as `single F k 1`. -/
theorem basisElem_def (F : FormalGroup R) (k : ℕ) :
    basisElem F k = single F k 1 := rfl

/-- The underlying `Finsupp` of `single F k r` is `Finsupp.single k r`. -/
@[simp, grind =] theorem toFinsupp_single (F : FormalGroup R) (k : ℕ) (r : R) :
    (single F k r).toFinsupp = Finsupp.single k r := rfl

/-- The underlying `Finsupp` of `basisElem F k` is `Finsupp.single k 1`. -/
@[simp, grind =] theorem toFinsupp_basisElem (F : FormalGroup R) (k : ℕ) :
    (basisElem F k).toFinsupp = Finsupp.single k 1 := rfl

/-- The `k`-th coordinate of `single F n r` is `r` if `n = k` and `0` otherwise. -/
@[simp, grind =]
theorem coeff_single (F : FormalGroup R) (k n : ℕ) (r : R) :
    coeff F k (single F n r) = if n = k then r else 0 := by
  simp [coeff_def, single_def, Finsupp.single_apply]

/-- The `k`-th coordinate of `basisElem F n` is `1` if `n = k` and `0` otherwise. -/
@[simp, grind =]
theorem coeff_basisElem (F : FormalGroup R) (k n : ℕ) :
    coeff F k (basisElem F n) = if n = k then 1 else 0 := by
  simp [basisElem_def]

/-- `single F k 0` is `0`. -/
@[simp, grind =] theorem single_zero (F : FormalGroup R) (k : ℕ) : single F k 0 = 0 :=
  GroupRing.ext (Finsupp.single_zero k)

/-- `single F k` is additive in the scalar argument. -/
@[simp, grind =] theorem single_add (F : FormalGroup R) (k : ℕ) (r s : R) :
    single F k (r + s) = single F k r + single F k s :=
  GroupRing.ext (Finsupp.single_add k r s)

/-- Scalar multiplication on `single F k s` multiplies the scalar coordinate. -/
@[simp, grind =] theorem smul_single (F : FormalGroup R) (r : R) (k : ℕ) (s : R) :
    r • single F k s = single F k (r * s) :=
  GroupRing.ext (Finsupp.smul_single' r k s)

/-- Scaling the `k`-th basis element by `r` gives `single F k r`. -/
@[simp, grind =] theorem smul_basisElem (F : FormalGroup R) (r : R) (k : ℕ) :
    r • basisElem F k = single F k r := by
  rw [basisElem_def, smul_single, mul_one]

/-- The canonical `ℕ`-indexed `R`-basis `{β_k}_{k ∈ ℕ}` of `F.GroupRing`. -/
def basis (F : FormalGroup R) : Module.Basis ℕ R F.GroupRing :=
  Finsupp.basisSingleOne.map (toFinsuppLinearEquiv F).symm

/-- Definitional formula for the canonical basis `basis F`. -/
theorem basis_def (F : FormalGroup R) :
    basis F = Finsupp.basisSingleOne.map (toFinsuppLinearEquiv F).symm := rfl

/-- Evaluating `basis F` at `k` yields `basisElem F k`. -/
@[simp, grind =]
theorem basis_apply (F : FormalGroup R) (k : ℕ) : basis F k = basisElem F k := by
  simp [basis_def, basisElem_def, single_def]

/-- The `k`-th coordinate of `x` in `basis F` is `coeff F k x`. -/
@[simp, grind =]
theorem repr_basis_apply (F : FormalGroup R) (x : F.GroupRing) (k : ℕ) :
    (basis F).repr x k = coeff F k x := by
  simp [basis_def, coeff_def]

/-- `F.GroupRing` is a free `R`-module (of countable rank on `{β_k}_{k ∈ ℕ}`). -/
instance instModuleFree (F : FormalGroup R) : Module.Free R F.GroupRing :=
  Module.Free.of_basis (basis F)

/-- Over a nontrivial commutative ring `R`, the formal group ring `F.GroupRing` is nontrivial. -/
instance instNontrivial (F : FormalGroup R) [Nontrivial R] : Nontrivial F.GroupRing :=
  ⟨⟨0, basisElem F 0, fun h ↦ zero_ne_one (α := R) (by simpa using congrArg (coeff F 0) h)⟩⟩

/-- Two `R`-linear maps out of `F.GroupRing` agree if they agree on every basis element `β_k`. -/
theorem linearMap_ext {F : FormalGroup R} {M : Type*} [AddCommMonoid M] [Module R M]
    {φ ψ : F.GroupRing →ₗ[R] M} (h : ∀ k, φ (basisElem F k) = ψ (basisElem F k)) :
    φ = ψ :=
  (basis F).ext fun k ↦ by simpa only [basis_apply] using h k

/-! ### 2. Duality Pairing, Divided-Power Coalgebra, and Convolution Algebra -/

/-- The canonical `R`-bilinear duality pairing `⟨-, -⟩ : R[F] →ₗ[R] PowerSeries R →ₗ[R] R` sending
`⟨β_k, f⟩` to `[X^k] f(X)`. -/
def pairing (F : FormalGroup R) : F.GroupRing →ₗ[R] PowerSeries R →ₗ[R] R :=
  (basis F).constr R fun k ↦ PowerSeries.coeff k

/-- Definitional formula for the canonical duality pairing `pairing F`. -/
theorem pairing_def (F : FormalGroup R) :
    pairing F = (basis F).constr R fun k ↦ PowerSeries.coeff k := rfl

/-- Pairing `basisElem F k` against `f ∈ R⟦X⟧` extracts the `k`-th coefficient of `f`. -/
@[simp, grind =]
theorem pairing_basisElem (F : FormalGroup R) (k : ℕ) (f : PowerSeries R) :
    pairing F (basisElem F k) f = PowerSeries.coeff k f := by
  rw [pairing_def, ← basis_apply, Module.Basis.constr_basis]

/-- Pairing `single F k r` against `f ∈ R⟦X⟧` yields `r * PowerSeries.coeff k f`. -/
@[simp, grind =]
theorem pairing_single (F : FormalGroup R) (k : ℕ) (r : R) (f : PowerSeries R) :
    pairing F (single F k r) f = r * PowerSeries.coeff k f := by
  rw [← smul_basisElem, map_smul, LinearMap.smul_apply, pairing_basisElem, smul_eq_mul]

/-- Pairing any `x ∈ R[F]` against the monomial `X^k` extracts its `k`-th coordinate `[k](x)`. -/
@[simp, grind =]
theorem pairing_X_pow (F : FormalGroup R) (x : F.GroupRing) (k : ℕ) :
    pairing F x (PowerSeries.X ^ k) = coeff F k x := by
  refine LinearMap.congr_fun (linearMap_ext (F := F) (M := R)
    (φ := (pairing F).flip (PowerSeries.X ^ k)) (ψ := coeff F k) fun n ↦ ?_) x
  simp [PowerSeries.coeff_X_pow, eq_comm]

/-- Pairing any `x ∈ R[F]` against `X` extracts its degree-`1` coordinate `coeff F 1 x`. -/
@[simp, grind =]
theorem pairing_X (F : FormalGroup R) (x : F.GroupRing) :
    pairing F x PowerSeries.X = coeff F 1 x := by
  simpa using pairing_X_pow F x 1

/-- Left nondegeneracy of the duality pairing: `⟨x, f⟩ = 0` for all `f ∈ R⟦X⟧` if and only if
`x = 0`. -/
theorem pairing_eq_zero_iff_left {F : FormalGroup R} {x : F.GroupRing} :
    (∀ f : PowerSeries R, pairing F x f = 0) ↔ x = 0 := by
  refine ⟨fun h ↦ ext_coeff fun k ↦ ?_, fun hx f ↦ by simp [hx]⟩
  rw [map_zero, ← pairing_X_pow]
  exact h (PowerSeries.X ^ k)

/-- Extensionality of elements in `F.GroupRing` via the canonical duality pairing against all
univariate power series. -/
theorem ext_pairing {F : FormalGroup R} {x y : F.GroupRing}
    (h : ∀ f : PowerSeries R, pairing F x f = pairing F y f) : x = y := by
  rw [← sub_eq_zero, ← pairing_eq_zero_iff_left]
  intro f
  simp [h f]

/-- Right nondegeneracy of the duality pairing: `⟨x, f⟩ = 0` for all `x ∈ R[F]` if and only if
`f = 0`. -/
theorem pairing_eq_zero_iff_right {F : FormalGroup R} {f : PowerSeries R} :
    (∀ x : F.GroupRing, pairing F x f = 0) ↔ f = 0 := by
  refine ⟨fun h ↦ PowerSeries.ext fun k ↦ ?_, fun hf x ↦ by simp [hf]⟩
  simpa only [pairing_basisElem, map_zero] using h (basisElem F k)

/-- The canonical `R`-linear isomorphism `R⟦X⟧ ≃ₗ[R] (R[F] →ₗ[R] R)` induced by `f ↦ ⟨-, f⟩`,
with inverse `φ ↦ ∑_{k ≥ 0} φ(β_k) X^k`. -/
def dualLinearEquiv (F : FormalGroup R) : PowerSeries R ≃ₗ[R] (F.GroupRing →ₗ[R] R) :=
  LinearEquiv.ofLinearMap (pairing F).flip
    { toFun := fun φ ↦ PowerSeries.mk fun k ↦ φ (basisElem F k)
      map_add' := fun φ₁ φ₂ ↦ by ext k; simp
      map_smul' := fun r φ ↦ by ext k; simp }
    (LinearMap.ext fun φ ↦ linearMap_ext fun k ↦ by simp)
    (LinearMap.ext fun f ↦ PowerSeries.ext fun k ↦ by simp)

/-- Applying `dualLinearEquiv F` to `f` yields the linear functional `⟨-, f⟩`. -/
@[simp, grind =]
theorem dualLinearEquiv_apply (F : FormalGroup R) (f : PowerSeries R) :
    dualLinearEquiv F f = (pairing F).flip f := rfl

/-- The inverse of `dualLinearEquiv F` sends a functional `φ` to `∑_{k ≥ 0} φ(β_k) X^k`. -/
@[simp, grind =]
theorem dualLinearEquiv_symm_apply (F : FormalGroup R) (φ : F.GroupRing →ₗ[R] R) :
    (dualLinearEquiv F).symm φ = PowerSeries.mk fun k ↦ φ (basisElem F k) := rfl

/-- Divided-power coalgebra data on `F.GroupRing`: `ε(β_n) = δ_{n, 0}` and
`Δ(β_n) = ∑_{i + j = n} β_i ⊗ β_j`. -/
instance instCoalgebraStruct (F : FormalGroup R) : CoalgebraStruct R F.GroupRing where
  counit := coeff F 0
  comul := (basis F).constr R fun n ↦
    ∑ ij ∈ Finset.antidiagonal n, basisElem F ij.1 ⊗ₜ[R] basisElem F ij.2

/-- The counit evaluates to `1` on `basisElem F 0` and `0` on `basisElem F n` for `n ≠ 0`. -/
@[simp high, grind =]
theorem counit_basisElem (F : FormalGroup R) (n : ℕ) :
    Coalgebra.counit (R := R) (basisElem F n) = if n = 0 then 1 else 0 := by
  change coeff F 0 (basisElem F n) = _
  simp

/-- The counit of `F.GroupRing` is the zeroth coordinate projection `coeff F 0`. -/
@[simp low, grind =]
theorem counit_eq_coeff_zero (F : FormalGroup R) (x : F.GroupRing) :
    Coalgebra.counit (R := R) x = coeff F 0 x := rfl

/-- The counit evaluates to `r` on `single F 0 r` and `0` on `single F n r` for `n ≠ 0`. -/
@[simp, grind =]
theorem counit_single (F : FormalGroup R) (n : ℕ) (r : R) :
    Coalgebra.counit (R := R) (single F n r) = if n = 0 then r else 0 := by simp

/-- The divided-power coproduct sends `basisElem F n` to `∑_{i + j = n} β_i ⊗ β_j`. -/
@[simp, grind =]
theorem comul_basisElem (F : FormalGroup R) (n : ℕ) :
    Coalgebra.comul (R := R) (basisElem F n) =
      ∑ ij ∈ Finset.antidiagonal n, basisElem F ij.1 ⊗ₜ[R] basisElem F ij.2 := by
  change (basis F).constr R _ (basisElem F n) = _
  rw [← basis_apply, Module.Basis.constr_basis]

/-- Pairing any `x ∈ R[F]` against `1 ∈ R⟦X⟧` evaluates the counit `Coalgebra.counit x`. -/
@[simp, grind =]
theorem pairing_one (F : FormalGroup R) (x : F.GroupRing) :
    pairing F x 1 = Coalgebra.counit (R := R) x := by
  refine LinearMap.congr_fun (linearMap_ext (F := F) (M := R)
    (φ := (pairing F).flip 1) (ψ := Coalgebra.counit (R := R) (A := F.GroupRing)) fun n ↦ ?_) x
  simp [PowerSeries.coeff_one]

/-- Product-coproduct duality: applying `⟨-, f⟩ ⊗ ⟨-, g⟩` to `Δ(z)` equals `⟨z, f * g⟩`. -/
theorem pairing_comul (F : FormalGroup R) (z : F.GroupRing) (f g : PowerSeries R) :
    LinearMap.mul' R R (TensorProduct.map ((pairing F).flip f) ((pairing F).flip g)
      (Coalgebra.comul z)) = pairing F z (f * g) := by
  refine LinearMap.congr_fun (linearMap_ext (F := F) (M := R)
    (φ := LinearMap.mul' R R ∘ₗ TensorProduct.map ((pairing F).flip f) ((pairing F).flip g) ∘ₗ
      Coalgebra.comul)
    (ψ := (pairing F).flip (f * g)) fun n ↦ ?_) z
  simp [PowerSeries.coeff_mul]

/-- `F.GroupRing` is an `R`-coalgebra under its divided-power coproduct and degree-zero counit. -/
instance instCoalgebra (F : FormalGroup R) : Coalgebra R F.GroupRing where
  coassoc := by
    apply linearMap_ext; intro n
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, comul_basisElem, map_sum,
      LinearMap.rTensor_tmul, LinearMap.lTensor_tmul, TensorProduct.sum_tmul,
      TensorProduct.tmul_sum, TensorProduct.assoc_tmul]
    rw [Finset.sum_sigma', Finset.sum_sigma']
    exact Finset.sum_bij (fun x _ ↦ ⟨(x.2.1, x.2.2 + x.1.2), (x.2.2, x.1.2)⟩)
      (fun ⟨⟨ab, c⟩, ⟨a, b⟩⟩ hx ↦ by
        obtain ⟨h1, h2⟩ : ab + c = n ∧ a + b = ab := by
          simpa only [Finset.mem_sigma, Finset.mem_antidiagonal] using hx
        exact Finset.mem_sigma.mpr ⟨Finset.mem_antidiagonal.mpr (by dsimp; omega),
          Finset.mem_antidiagonal.mpr rfl⟩)
      (fun ⟨⟨ab₁, c₁⟩, ⟨a₁, b₁⟩⟩ hx₁ ⟨⟨ab₂, c₂⟩, ⟨a₂, b₂⟩⟩ hx₂ h ↦ by
        obtain ⟨_, hab₁⟩ : ab₁ + c₁ = n ∧ a₁ + b₁ = ab₁ := by
          simpa only [Finset.mem_sigma, Finset.mem_antidiagonal] using hx₁
        obtain ⟨_, hab₂⟩ : ab₂ + c₂ = n ∧ a₂ + b₂ = ab₂ := by
          simpa only [Finset.mem_sigma, Finset.mem_antidiagonal] using hx₂
        have h1 : a₁ = a₂ := congrArg (fun z : Σ _ : ℕ × ℕ, ℕ × ℕ ↦ z.1.1) h
        have h2 : b₁ = b₂ := congrArg (fun z : Σ _ : ℕ × ℕ, ℕ × ℕ ↦ z.2.1) h
        have h3 : c₁ = c₂ := congrArg (fun z : Σ _ : ℕ × ℕ, ℕ × ℕ ↦ z.2.2) h
        subst h1 h2 h3 hab₁ hab₂; rfl)
      (fun ⟨⟨a, bc⟩, ⟨b, c⟩⟩ hx ↦ by
        obtain ⟨h1, h2⟩ : a + bc = n ∧ b + c = bc := by
          simpa only [Finset.mem_sigma, Finset.mem_antidiagonal] using hx
        subst h2
        exact ⟨⟨(a + b, c), (a, b)⟩, Finset.mem_sigma.mpr
          ⟨Finset.mem_antidiagonal.mpr (by dsimp; omega), Finset.mem_antidiagonal.mpr rfl⟩, rfl⟩)
      (fun _ _ ↦ rfl)
  rTensor_counit_comp_comul := by
    apply linearMap_ext; intro n
    simp only [LinearMap.comp_apply, comul_basisElem, map_sum, LinearMap.rTensor_tmul,
      counit_basisElem, TensorProduct.mk_apply]
    rw [Finset.sum_eq_single (0, n)]
    · simp
    · intro ij hij hne
      rw [Finset.mem_antidiagonal] at hij
      simp [show ij.1 ≠ 0 from fun h0 ↦ hne (Prod.ext h0 (by omega))]
    · exact fun h ↦ (h (Finset.mem_antidiagonal.mpr (Nat.zero_add n))).elim
  lTensor_counit_comp_comul := by
    apply linearMap_ext; intro n
    simp only [LinearMap.comp_apply, comul_basisElem, map_sum, LinearMap.lTensor_tmul,
      counit_basisElem, LinearMap.flip_apply, TensorProduct.mk_apply]
    rw [Finset.sum_eq_single (n, 0)]
    · simp
    · intro ij hij hne
      rw [Finset.mem_antidiagonal] at hij
      simp [show ij.2 ≠ 0 from fun h0 ↦ hne (Prod.ext (by omega) h0)]
    · exact fun h ↦ (h (Finset.mem_antidiagonal.mpr (Nat.add_zero n))).elim

/-- The divided-power coalgebra `F.GroupRing` is unconditionally cocommutative, even when `F` is
not commutative. -/
instance instIsCocomm (F : FormalGroup R) : Coalgebra.IsCocomm R F.GroupRing where
  comm_comp_comul := by
    apply linearMap_ext; intro n
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, comul_basisElem, map_sum,
      TensorProduct.comm_tmul]
    exact Finset.sum_bij (fun ij _ ↦ ij.swap)
      (fun ij hij ↦
        Finset.mem_antidiagonal.mpr ((Nat.add_comm _ _).trans (Finset.mem_antidiagonal.mp hij)))
      (fun _ _ _ _ h ↦ Prod.swap_injective h)
      (fun ij hij ↦ ⟨ij.swap,
        Finset.mem_antidiagonal.mpr ((Nat.add_comm _ _).trans (Finset.mem_antidiagonal.mp hij)),
        Prod.swap_swap ij⟩)
      (fun _ _ ↦ rfl)

/-- The canonical `R`-algebra isomorphism from `PowerSeries R` onto the convolution algebra
`WithConv (F.GroupRing →ₗ[R] R)` of `R`-linear functionals on `F.GroupRing`. -/
def dualConvAlgEquiv (F : FormalGroup R) :
    PowerSeries R ≃ₐ[R] WithConv (F.GroupRing →ₗ[R] R) :=
  AlgEquiv.ofLinearEquiv
    ((dualLinearEquiv F).trans (WithConv.linearEquiv R (F.GroupRing →ₗ[R] R)).symm)
    (WithConv.ext <| linearMap_ext fun n ↦ by simp)
    (fun f g ↦ WithConv.ext <| LinearMap.ext fun z ↦ by
      change pairing F z (f * g) =
        (WithConv.toConv ((pairing F).flip f) * WithConv.toConv ((pairing F).flip g)) z
      rw [LinearMap.convMul_apply]
      exact (pairing_comul F z f g).symm)

/-- Applying `dualConvAlgEquiv F` to `f` yields the convolution functional `⟨-, f⟩`. -/
@[simp, grind =]
theorem dualConvAlgEquiv_apply (F : FormalGroup R) (f : PowerSeries R) :
    dualConvAlgEquiv F f = WithConv.toConv ((pairing F).flip f) := rfl

/-- The inverse of `dualConvAlgEquiv F` sends `φ` to `∑_{k ≥ 0} φ(β_k) X^k`. -/
@[simp, grind =]
theorem dualConvAlgEquiv_symm_apply (F : FormalGroup R) (φ : WithConv (F.GroupRing →ₗ[R] R)) :
    (dualConvAlgEquiv F).symm φ = PowerSeries.mk fun k ↦ φ.ofConv (basisElem F k) := rfl

end GroupRing

end Carrier

end

end FormalGroup
