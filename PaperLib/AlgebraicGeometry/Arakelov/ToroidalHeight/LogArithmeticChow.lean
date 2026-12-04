module

public import Mathlib.Algebra.Algebra.Hom
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Algebra.Polynomial.Coeff
public import Mathlib.LinearAlgebra.Quotient.Basic
public import Mathlib.RingTheory.Ideal.Maps
public import Mathlib.RingTheory.Ideal.Operations
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# The Burgos–Kramer–Kühn Logarithmic Arithmetic Chow Ring

This module develops the algebraic and cohomological intersection theory of the
Burgos Gil–Kramer–Kühn logarithmic arithmetic Chow ring governed by pre-log-log differential
forms on the open complex stratum `X(ℂ) \ D(ℂ)`, its functorial comparison with the smooth
Gillet–Soulé arithmetic Chow ring, constant-metric volume rescaling formulas, logarithmic
numerical equivalence, Petersson modular surface bundle self-intersections, and sharpness of
archimedean square-zero nilpotence when boundary Stokes residue products do not vanish.

## Main declarations

- Logarithmic arithmetic Chow ring axioms and archimedean ideal structure:
  `IsLogArithmeticChowRing`, `archimedeanIdeal`, `archimedeanIdeal_le_ker_chernLog`,
  `archimedeanIdeal_sq_eq_bot`, `arithDegLog_mul_aLog`,
  `aLog_injective_of_openInt_nondegenerate`.
- Twisted archimedean square-zero extension algebras and functorial comparison:
  `LogArithChowAlgebra`, `modelChernLog`, `modelALog`, `modelArithDeg`,
  `isLogArithmeticChowRing_model`, `ker_modelChernLog_eq_archimedeanIdeal`, `mapLogArithChow`.
- Constant-metric rescaling, logarithmic volumes, heights, and numerical equivalence:
  `constMetricLog`, `openComplexVol`, `logArithVol`, `logHeightCycle`,
  `multilinearLogIntersection`, `add_constMetricLog_pow`, `logArithVol_add_constMetricLog`,
  `existsUnique_constMetricLog_logArithVol_eq_zero`, `IsLogNumericallyEquiv`,
  `numericalKernelIdeal`.
- Gillet–Soulé smooth comparison and cuspidal pre-log-log enlargement:
  `SmoothFormAlg`, `PreLogLogFormAlg`, `poincareForm`, `SmoothChowRing`, `BkkLogChowRing`,
  `gsToBkkComparison`, `gsToBkkComparison_injective`, `not_surjective_gsToBkkComparison`,
  `peterssonBundleClass`, `exists_ne_and_isLogNumericallyEquiv_bkk`.
- Sharpness under un-damped boundary Stokes residues:
  `BoundaryResidueAlgebra`, `not_isLogArithmeticChowRing_boundaryResidue`,
  `boundaryResidue_vol_quadratic_anomaly`, `boundaryResidue_linear_shift_ne_of_ne_zero`.
-/

@[expose] public section

namespace AlgebraicGeometry.Arakelov.ToroidalHeight.LogArithmeticChow

universe u v u' v'

/-! ### 1. Logarithmic Arithmetic Chow Rings and Archimedean Exactness -/

/-- Mixin predicate asserting that commutative `ℝ`-algebras `R` (logarithmic arithmetic Chow
ring) and `Ω` (closed pre-log-log differential forms on the open complex stratum) form a
Burgos–Kramer–Kühn logarithmic arithmetic Chow ring under `chernLog`, `openInt`, `aLog`, and
`arithDegLog`. -/
class IsLogArithmeticChowRing {R : Type u} {Ω : Type v}
    [CommRing R] [Algebra ℝ R] [CommRing Ω] [Algebra ℝ Ω]
    (chernLog : R →ₐ[ℝ] Ω) (openInt : Ω →ₗ[ℝ] ℝ)
    (aLog : Ω →ₗ[ℝ] R) (arithDegLog : R →ₗ[ℝ] ℝ) : Prop where
  /-- Purely archimedean classes have vanishing closed Chern form. -/
  chernLog_aLog : ∀ α : Ω, chernLog (aLog α) = 0
  /-- The intersection product of any two purely archimedean classes vanishes. -/
  aLog_mul_aLog : ∀ α β : Ω, aLog α * aLog β = 0
  /-- Multiplying an arithmetic class `x` by `aLog α` projects `x` to its Chern form. -/
  mul_aLog : ∀ (x : R) (α : Ω), x * aLog α = aLog (chernLog x * α)
  /-- The arithmetic degree of a purely archimedean class equals its open-stratum integral. -/
  arithDegLog_aLog : ∀ α : Ω, arithDegLog (aLog α) = openInt α

variable {R : Type u} {Ω : Type v} [CommRing R] [Algebra ℝ R] [CommRing Ω] [Algebra ℝ Ω] in
@[scoped simp]
theorem chernLog_aLog_apply (chernLog : R →ₐ[ℝ] Ω) (openInt : Ω →ₗ[ℝ] ℝ)
    (aLog : Ω →ₗ[ℝ] R) (arithDegLog : R →ₗ[ℝ] ℝ)
    [IsLogArithmeticChowRing chernLog openInt aLog arithDegLog] (α : Ω) :
    chernLog (aLog α) = 0 :=
  IsLogArithmeticChowRing.chernLog_aLog (openInt := openInt) (arithDegLog := arithDegLog) α

variable {R : Type u} {Ω : Type v} [CommRing R] [Algebra ℝ R] [CommRing Ω] [Algebra ℝ Ω] in
@[scoped simp] theorem aLog_mul_aLog_apply (chernLog : R →ₐ[ℝ] Ω) (openInt : Ω →ₗ[ℝ] ℝ)
    (aLog : Ω →ₗ[ℝ] R) (arithDegLog : R →ₗ[ℝ] ℝ)
    [IsLogArithmeticChowRing chernLog openInt aLog arithDegLog] (α β : Ω) :
    aLog α * aLog β = 0 :=
  IsLogArithmeticChowRing.aLog_mul_aLog
    (chernLog := chernLog) (openInt := openInt) (arithDegLog := arithDegLog) α β

variable {R : Type u} {Ω : Type v} [CommRing R] [Algebra ℝ R] [CommRing Ω] [Algebra ℝ Ω] in
/-- Left-multiplication archimedean projection identity `x * aLog α = aLog (chernLog x * α)`. -/
theorem mul_aLog_eq (chernLog : R →ₐ[ℝ] Ω) (openInt : Ω →ₗ[ℝ] ℝ)
    (aLog : Ω →ₗ[ℝ] R) (arithDegLog : R →ₗ[ℝ] ℝ)
    [IsLogArithmeticChowRing chernLog openInt aLog arithDegLog] (x : R) (α : Ω) :
    x * aLog α = aLog (chernLog x * α) :=
  IsLogArithmeticChowRing.mul_aLog (openInt := openInt) (arithDegLog := arithDegLog) x α

variable {R : Type u} {Ω : Type v} [CommRing R] [Algebra ℝ R] [CommRing Ω] [Algebra ℝ Ω] in
@[scoped simp] theorem arithDegLog_aLog_apply (chernLog : R →ₐ[ℝ] Ω) (openInt : Ω →ₗ[ℝ] ℝ)
    (aLog : Ω →ₗ[ℝ] R) (arithDegLog : R →ₗ[ℝ] ℝ)
    [IsLogArithmeticChowRing chernLog openInt aLog arithDegLog] (α : Ω) :
    arithDegLog (aLog α) = openInt α :=
  IsLogArithmeticChowRing.arithDegLog_aLog (chernLog := chernLog) α

variable {R : Type u} {Ω : Type v} [CommRing R] [Algebra ℝ R] [CommRing Ω] [Algebra ℝ Ω] in
/-- Right-multiplication archimedean projection identity `aLog α * x = aLog (α * chernLog x)`. -/
theorem aLog_mul (chernLog : R →ₐ[ℝ] Ω) (openInt : Ω →ₗ[ℝ] ℝ)
    (aLog : Ω →ₗ[ℝ] R) (arithDegLog : R →ₗ[ℝ] ℝ)
    [IsLogArithmeticChowRing chernLog openInt aLog arithDegLog] (α : Ω) (x : R) :
    aLog α * x = aLog (α * chernLog x) := by
  rw [mul_comm, mul_aLog_eq chernLog openInt aLog arithDegLog, mul_comm]

variable {R : Type u} {Ω : Type v} [CommRing R] [Algebra ℝ R] [CommRing Ω] [Algebra ℝ Ω] in
@[scoped simp] theorem aLog_sq (chernLog : R →ₐ[ℝ] Ω) (openInt : Ω →ₗ[ℝ] ℝ)
    (aLog : Ω →ₗ[ℝ] R) (arithDegLog : R →ₗ[ℝ] ℝ)
    [IsLogArithmeticChowRing chernLog openInt aLog arithDegLog] (α : Ω) : aLog α ^ 2 = 0 := by
  rw [sq]
  exact aLog_mul_aLog_apply chernLog openInt aLog arithDegLog α α

variable {R : Type u} {Ω : Type v} [CommRing R] [Algebra ℝ R] [CommRing Ω] [Algebra ℝ Ω] in
/-- Every purely archimedean class vanishes upon raising to any exponent `k + 2`. -/
theorem aLog_pow_succ_succ (chernLog : R →ₐ[ℝ] Ω) (openInt : Ω →ₗ[ℝ] ℝ)
    (aLog : Ω →ₗ[ℝ] R) (arithDegLog : R →ₗ[ℝ] ℝ)
    [IsLogArithmeticChowRing chernLog openInt aLog arithDegLog] (α : Ω) (k : ℕ) :
    aLog α ^ (k + 2) = 0 := by
  rw [pow_add, aLog_sq chernLog openInt aLog arithDegLog, mul_zero]

variable {R : Type u} {Ω : Type v} [CommRing R] [Algebra ℝ R] [CommRing Ω] [Algebra ℝ Ω] in
/-- Multiplying `x ^ m` by `aLog α` projects `x ^ m` to `chernLog x ^ m`. -/
theorem mul_pow_aLog (chernLog : R →ₐ[ℝ] Ω) (openInt : Ω →ₗ[ℝ] ℝ)
    (aLog : Ω →ₗ[ℝ] R) (arithDegLog : R →ₗ[ℝ] ℝ)
    [IsLogArithmeticChowRing chernLog openInt aLog arithDegLog] (x : R) (α : Ω) (m : ℕ) :
    x ^ m * aLog α = aLog (chernLog x ^ m * α) := by
  rw [mul_aLog_eq chernLog openInt aLog arithDegLog, map_pow]

variable {R : Type u} {Ω : Type v} [CommRing R] [Algebra ℝ R] [CommRing Ω] [Algebra ℝ Ω] in
/-- Archimedean intersection projection formula: `arithDegLog (x * aLog α)` equals the
open-stratum integral `openInt (chernLog x * α)`. -/
theorem arithDegLog_mul_aLog (chernLog : R →ₐ[ℝ] Ω) (openInt : Ω →ₗ[ℝ] ℝ)
    (aLog : Ω →ₗ[ℝ] R) (arithDegLog : R →ₗ[ℝ] ℝ)
    [IsLogArithmeticChowRing chernLog openInt aLog arithDegLog] (x : R) (α : Ω) :
    arithDegLog (x * aLog α) = openInt (chernLog x * α) := by
  rw [mul_aLog_eq chernLog openInt aLog arithDegLog]
  exact arithDegLog_aLog_apply chernLog openInt aLog arithDegLog (chernLog x * α)

variable {R : Type u} {Ω : Type v} [CommRing R] [Algebra ℝ R] [CommRing Ω] [Algebra ℝ Ω] in
/-- The purely archimedean ideal `A_log ◁ R` whose carrier is the image `Set.range aLog`. -/
def archimedeanIdeal (chernLog : R →ₐ[ℝ] Ω) (openInt : Ω →ₗ[ℝ] ℝ)
    (aLog : Ω →ₗ[ℝ] R) (arithDegLog : R →ₗ[ℝ] ℝ)
    [IsLogArithmeticChowRing chernLog openInt aLog arithDegLog] : Ideal R where
  carrier := Set.range aLog
  add_mem' := by
    rintro _ _ ⟨α, rfl⟩ ⟨β, rfl⟩
    exact ⟨α + β, map_add aLog α β⟩
  zero_mem' := ⟨0, map_zero aLog⟩
  smul_mem' := by
    rintro x _ ⟨α, rfl⟩
    exact ⟨chernLog x * α, (mul_aLog_eq chernLog openInt aLog arithDegLog x α).symm⟩

variable {R : Type u} {Ω : Type v} [CommRing R] [Algebra ℝ R] [CommRing Ω] [Algebra ℝ Ω] in
@[scoped simp]
theorem mem_archimedeanIdeal_iff (chernLog : R →ₐ[ℝ] Ω) (openInt : Ω →ₗ[ℝ] ℝ)
    (aLog : Ω →ₗ[ℝ] R) (arithDegLog : R →ₗ[ℝ] ℝ)
    [IsLogArithmeticChowRing chernLog openInt aLog arithDegLog] (x : R) :
    x ∈ archimedeanIdeal chernLog openInt aLog arithDegLog ↔ ∃ α : Ω, aLog α = x :=
  Iff.rfl

variable {R : Type u} {Ω : Type v} [CommRing R] [Algebra ℝ R] [CommRing Ω] [Algebra ℝ Ω] in
/-- The purely archimedean ideal is contained in the kernel of `chernLog`. -/
theorem archimedeanIdeal_le_ker_chernLog (chernLog : R →ₐ[ℝ] Ω) (openInt : Ω →ₗ[ℝ] ℝ)
    (aLog : Ω →ₗ[ℝ] R) (arithDegLog : R →ₗ[ℝ] ℝ)
    [IsLogArithmeticChowRing chernLog openInt aLog arithDegLog] :
    archimedeanIdeal chernLog openInt aLog arithDegLog ≤ RingHom.ker chernLog.toRingHom := by
  rintro x ⟨α, rfl⟩
  exact chernLog_aLog_apply chernLog openInt aLog arithDegLog α

variable {R : Type u} {Ω : Type v} [CommRing R] [Algebra ℝ R] [CommRing Ω] [Algebra ℝ Ω] in
/-- The product of any two elements of `archimedeanIdeal` vanishes in `R`. -/
theorem mul_eq_zero_of_mem_archimedeanIdeal (chernLog : R →ₐ[ℝ] Ω) (openInt : Ω →ₗ[ℝ] ℝ)
    (aLog : Ω →ₗ[ℝ] R) (arithDegLog : R →ₗ[ℝ] ℝ)
    [IsLogArithmeticChowRing chernLog openInt aLog arithDegLog] {x y : R}
    (hx : x ∈ archimedeanIdeal chernLog openInt aLog arithDegLog)
    (hy : y ∈ archimedeanIdeal chernLog openInt aLog arithDegLog) :
    x * y = 0 := by
  rcases hx with ⟨α, rfl⟩
  rcases hy with ⟨β, rfl⟩
  exact aLog_mul_aLog_apply chernLog openInt aLog arithDegLog α β

variable {R : Type u} {Ω : Type v} [CommRing R] [Algebra ℝ R] [CommRing Ω] [Algebra ℝ Ω] in
/-- The purely archimedean ideal has vanishing ideal square: `archimedeanIdeal ^ 2 = ⊥`. -/
theorem archimedeanIdeal_sq_eq_bot (chernLog : R →ₐ[ℝ] Ω) (openInt : Ω →ₗ[ℝ] ℝ)
    (aLog : Ω →ₗ[ℝ] R) (arithDegLog : R →ₗ[ℝ] ℝ)
    [IsLogArithmeticChowRing chernLog openInt aLog arithDegLog] :
    archimedeanIdeal chernLog openInt aLog arithDegLog ^ 2 = ⊥ := by
  rw [sq, Submodule.eq_bot_iff]
  intro z hz
  refine Submodule.mul_induction_on hz ?_ ?_
  · intro x hx y hy
    exact mul_eq_zero_of_mem_archimedeanIdeal chernLog openInt aLog arithDegLog hx hy
  · intro u v hu hv
    rw [hu, hv, add_zero]

variable {R : Type u} {Ω : Type v} [CommRing R] [Algebra ℝ R] [CommRing Ω] [Algebra ℝ Ω] in
/-- If `chernLog` is surjective and `(β, α) ↦ openInt (β * α)` is right non-degenerate on `Ω`,
then `aLog : Ω →ₗ[ℝ] R` is injective. -/
theorem aLog_injective_of_openInt_nondegenerate (chernLog : R →ₐ[ℝ] Ω) (openInt : Ω →ₗ[ℝ] ℝ)
    (aLog : Ω →ₗ[ℝ] R) (arithDegLog : R →ₗ[ℝ] ℝ)
    [IsLogArithmeticChowRing chernLog openInt aLog arithDegLog]
    (hsurj : Function.Surjective chernLog)
    (hnondeg : ∀ α : Ω, (∀ β : Ω, openInt (β * α) = 0) → α = 0) :
    Function.Injective aLog := by
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
  intro α hα
  rw [LinearMap.mem_ker] at hα
  apply hnondeg α
  intro β
  rcases hsurj β with ⟨x, rfl⟩
  rw [← arithDegLog_mul_aLog chernLog openInt aLog arithDegLog x α, hα, mul_zero, map_zero]

/-! ### 2. Twisted Archimedean Extension Algebras and Functorial Comparison -/

/-- Twisted square-zero archimedean extension `A ⋉_{cl} Ω` along `cl : A →ₐ[ℝ] Ω`, with
multiplication `(z₁, α₁) * (z₂, α₂) = (z₁ * z₂, cl z₁ * α₂ + α₁ * cl z₂)`. -/
structure LogArithChowAlgebra {A : Type u} {Ω : Type v}
    [CommRing A] [Algebra ℝ A] [CommRing Ω] [Algebra ℝ Ω] (cl : A →ₐ[ℝ] Ω) where
  /-- Algebraic or canonical-Green cycle component in `A`. -/
  cyc : A
  /-- Purely archimedean closed-form component in `Ω`. -/
  arch : Ω

namespace LogArithChowAlgebra

variable {A : Type u} {Ω : Type v} [CommRing A] [Algebra ℝ A] [CommRing Ω] [Algebra ℝ Ω]
variable {cl : A →ₐ[ℝ] Ω}

/-- Two elements of `LogArithChowAlgebra cl` are equal when both components agree. -/
theorem ext {x y : LogArithChowAlgebra cl} (hcyc : x.cyc = y.cyc) (harch : x.arch = y.arch) :
    x = y := by
  cases x
  cases y
  congr

/-- Zero element `(0, 0)` of `LogArithChowAlgebra cl`. -/
instance instZero : Zero (LogArithChowAlgebra cl) := ⟨⟨0, 0⟩⟩
/-- Multiplicative identity `(1, 0)` of `LogArithChowAlgebra cl`. -/
instance instOne : One (LogArithChowAlgebra cl) := ⟨⟨1, 0⟩⟩
/-- Componentwise addition on `LogArithChowAlgebra cl`. -/
instance instAdd : Add (LogArithChowAlgebra cl) := ⟨fun x y ↦ ⟨x.cyc + y.cyc, x.arch + y.arch⟩⟩
/-- Componentwise negation on `LogArithChowAlgebra cl`. -/
instance instNeg : Neg (LogArithChowAlgebra cl) := ⟨fun x ↦ ⟨-x.cyc, -x.arch⟩⟩
/-- Componentwise subtraction on `LogArithChowAlgebra cl`. -/
instance instSub : Sub (LogArithChowAlgebra cl) := ⟨fun x y ↦ ⟨x.cyc - y.cyc, x.arch - y.arch⟩⟩
/-- Componentwise `ℕ`-scalar action on `LogArithChowAlgebra cl`. -/
instance instSMulNat : SMul ℕ (LogArithChowAlgebra cl) := ⟨fun n x ↦ ⟨n • x.cyc, n • x.arch⟩⟩
/-- Componentwise `ℤ`-scalar action on `LogArithChowAlgebra cl`. -/
instance instSMulInt : SMul ℤ (LogArithChowAlgebra cl) := ⟨fun n x ↦ ⟨n • x.cyc, n • x.arch⟩⟩
/-- Componentwise `ℝ`-scalar action on `LogArithChowAlgebra cl`. -/
instance instSMulReal : SMul ℝ (LogArithChowAlgebra cl) := ⟨fun r x ↦ ⟨r • x.cyc, r • x.arch⟩⟩
/-- Twisted archimedean multiplication on `LogArithChowAlgebra cl`. -/
instance instMul : Mul (LogArithChowAlgebra cl) :=
  ⟨fun x y ↦ ⟨x.cyc * y.cyc, cl x.cyc * y.arch + x.arch * cl y.cyc⟩⟩

/-- Commutative ring structure on `LogArithChowAlgebra cl`. -/
instance instCommRing : CommRing (LogArithChowAlgebra cl) where
  add := (· + ·)
  add_assoc _ _ _ := ext (add_assoc _ _ _) (add_assoc _ _ _)
  zero := 0
  zero_add _ := ext (zero_add _) (zero_add _)
  add_zero _ := ext (add_zero _) (add_zero _)
  nsmul n x := n • x
  nsmul_zero x := ext (zero_smul ℕ x.cyc) (zero_smul ℕ x.arch)
  nsmul_succ n x := ext (succ_nsmul x.cyc n) (succ_nsmul x.arch n)
  neg := Neg.neg
  sub := Sub.sub
  sub_eq_add_neg _ _ := ext (sub_eq_add_neg _ _) (sub_eq_add_neg _ _)
  zsmul n x := n • x
  zsmul_zero' x := ext (zero_smul ℤ x.cyc) (zero_smul ℤ x.arch)
  zsmul_succ' n x := ext (SubNegMonoid.zsmul_succ' n x.cyc) (SubNegMonoid.zsmul_succ' n x.arch)
  zsmul_neg' n x := ext (SubNegMonoid.zsmul_neg' n x.cyc) (SubNegMonoid.zsmul_neg' n x.arch)
  neg_add_cancel _ := ext (neg_add_cancel _) (neg_add_cancel _)
  add_comm _ _ := ext (add_comm _ _) (add_comm _ _)
  mul := (· * ·)
  left_distrib x y z := ext (mul_add _ _ _) (by
    change cl x.cyc * (y.arch + z.arch) + x.arch * cl (y.cyc + z.cyc) =
      (cl x.cyc * y.arch + x.arch * cl y.cyc) + (cl x.cyc * z.arch + x.arch * cl z.cyc)
    rw [map_add]
    ring)
  right_distrib x y z := ext (add_mul _ _ _) (by
    change cl (x.cyc + y.cyc) * z.arch + (x.arch + y.arch) * cl z.cyc =
      (cl x.cyc * z.arch + x.arch * cl z.cyc) + (cl y.cyc * z.arch + y.arch * cl z.cyc)
    rw [map_add]
    ring)
  zero_mul x := ext (zero_mul _) (by
    change cl 0 * x.arch + 0 * cl x.cyc = 0
    rw [map_zero]
    ring)
  mul_zero x := ext (mul_zero _) (by
    change cl x.cyc * 0 + x.arch * cl 0 = 0
    rw [map_zero]
    ring)
  mul_assoc x y z := ext (mul_assoc _ _ _) (by
    change cl (x.cyc * y.cyc) * z.arch + (cl x.cyc * y.arch + x.arch * cl y.cyc) * cl z.cyc =
      cl x.cyc * (cl y.cyc * z.arch + y.arch * cl z.cyc) + x.arch * cl (y.cyc * z.cyc)
    rw [map_mul, map_mul]
    ring)
  one := 1
  one_mul x := ext (one_mul _) (by
    change cl 1 * x.arch + 0 * cl x.cyc = x.arch
    rw [map_one]
    ring)
  mul_one x := ext (mul_one _) (by
    change cl x.cyc * 0 + x.arch * cl 1 = x.arch
    rw [map_one]
    ring)
  mul_comm x y := ext (mul_comm _ _) (by
    change cl x.cyc * y.arch + x.arch * cl y.cyc = cl y.cyc * x.arch + y.arch * cl x.cyc
    ring)

/-- Commutative `ℝ`-algebra structure on `LogArithChowAlgebra cl` via
`r ↦ (algebraMap ℝ A r, 0)`. -/
instance instAlgebraReal : Algebra ℝ (LogArithChowAlgebra cl) where
  smul := (· • ·)
  algebraMap := {
    toFun r := ⟨algebraMap ℝ A r, 0⟩
    map_one' := ext (map_one _) rfl
    map_mul' r s := ext (map_mul _ _ _) (by
      change 0 = cl (algebraMap ℝ A r) * 0 + 0 * cl (algebraMap ℝ A s)
      ring)
    map_zero' := ext (map_zero _) rfl
    map_add' r s := ext (map_add _ _ _) (add_zero 0).symm
  }
  commutes' _ _ := mul_comm _ _
  smul_def' r x := ext (Algebra.smul_def r x.cyc) (by
    change r • x.arch = cl (algebraMap ℝ A r) * x.arch + 0 * cl x.cyc
    rw [AlgHom.commutes, ← Algebra.smul_def, zero_mul, add_zero])

@[scoped simp] theorem zero_cyc : (0 : LogArithChowAlgebra cl).cyc = 0 := rfl
@[scoped simp] theorem zero_arch : (0 : LogArithChowAlgebra cl).arch = 0 := rfl
@[scoped simp] theorem one_cyc : (1 : LogArithChowAlgebra cl).cyc = 1 := rfl
@[scoped simp] theorem one_arch : (1 : LogArithChowAlgebra cl).arch = 0 := rfl
@[scoped simp] theorem add_cyc (x y : LogArithChowAlgebra cl) : (x + y).cyc = x.cyc + y.cyc := rfl
@[scoped simp] theorem add_arch (x y : LogArithChowAlgebra cl) :
    (x + y).arch = x.arch + y.arch := rfl
@[scoped simp] theorem mul_cyc (x y : LogArithChowAlgebra cl) : (x * y).cyc = x.cyc * y.cyc := rfl
@[scoped simp] theorem mul_arch (x y : LogArithChowAlgebra cl) :
    (x * y).arch = cl x.cyc * y.arch + x.arch * cl y.cyc := rfl

end LogArithChowAlgebra

variable {A : Type u} {Ω : Type v} [CommRing A] [Algebra ℝ A] [CommRing Ω] [Algebra ℝ Ω] in
/-- Canonical pure-cycle `ℝ`-algebra splitting `z ↦ (z, 0)` into `LogArithChowAlgebra cl`. -/
def pureCycHom (cl : A →ₐ[ℝ] Ω) : A →ₐ[ℝ] LogArithChowAlgebra cl where
  toFun z := ⟨z, 0⟩
  map_one' := rfl
  map_mul' z₁ z₂ := LogArithChowAlgebra.ext rfl (by
    change 0 = cl z₁ * 0 + 0 * cl z₂
    ring)
  map_zero' := rfl
  map_add' _ _ := LogArithChowAlgebra.ext rfl (add_zero 0).symm
  commutes' _ := rfl

variable {A : Type u} {Ω : Type v} [CommRing A] [Algebra ℝ A] [CommRing Ω] [Algebra ℝ Ω] in
/-- Closed Chern-form `ℝ`-algebra homomorphism `(z, α) ↦ cl z` on `LogArithChowAlgebra cl`. -/
def modelChernLog (cl : A →ₐ[ℝ] Ω) : LogArithChowAlgebra cl →ₐ[ℝ] Ω where
  toFun x := cl x.cyc
  map_one' := map_one cl
  map_mul' x y := map_mul cl x.cyc y.cyc
  map_zero' := map_zero cl
  map_add' x y := map_add cl x.cyc y.cyc
  commutes' r := AlgHom.commutes cl r

variable {A : Type u} {Ω : Type v} [CommRing A] [Algebra ℝ A] [CommRing Ω] [Algebra ℝ Ω] in
/-- Purely archimedean closed-form `ℝ`-linear embedding `α ↦ (0, α)` into
`LogArithChowAlgebra cl`. -/
def modelALog (cl : A →ₐ[ℝ] Ω) : Ω →ₗ[ℝ] LogArithChowAlgebra cl where
  toFun α := ⟨0, α⟩
  map_add' _ _ := LogArithChowAlgebra.ext (add_zero 0).symm rfl
  map_smul' r _ := LogArithChowAlgebra.ext (smul_zero r).symm rfl

variable {A : Type u} {Ω : Type v} [CommRing A] [Algebra ℝ A] [CommRing Ω] [Algebra ℝ Ω] in
/-- Arithmetic degree functional `(z, α) ↦ degCyc z + openInt α` on `LogArithChowAlgebra cl`. -/
def modelArithDeg (cl : A →ₐ[ℝ] Ω) (degCyc : A →ₗ[ℝ] ℝ) (openInt : Ω →ₗ[ℝ] ℝ) :
    LogArithChowAlgebra cl →ₗ[ℝ] ℝ where
  toFun x := degCyc x.cyc + openInt x.arch
  map_add' x y := by
    change degCyc (x.cyc + y.cyc) + openInt (x.arch + y.arch) =
      (degCyc x.cyc + openInt x.arch) + (degCyc y.cyc + openInt y.arch)
    rw [map_add, map_add]
    ring
  map_smul' r x := by
    change degCyc (r • x.cyc) + openInt (r • x.arch) = r • (degCyc x.cyc + openInt x.arch)
    rw [map_smul, map_smul, smul_eq_mul, smul_eq_mul, smul_eq_mul]
    ring

variable {A : Type u} {Ω : Type v} [CommRing A] [Algebra ℝ A] [CommRing Ω] [Algebra ℝ Ω] in
/-- Every twisted archimedean extension `LogArithChowAlgebra cl` satisfies the
Burgos–Kramer–Kühn logarithmic arithmetic Chow ring axioms unconditionally. -/
theorem isLogArithmeticChowRing_model (cl : A →ₐ[ℝ] Ω)
    (degCyc : A →ₗ[ℝ] ℝ) (openInt : Ω →ₗ[ℝ] ℝ) :
    IsLogArithmeticChowRing (modelChernLog cl) openInt (modelALog cl)
      (modelArithDeg cl degCyc openInt) where
  chernLog_aLog _ := map_zero cl
  aLog_mul_aLog α β := LogArithChowAlgebra.ext (mul_zero 0) (by
    change cl 0 * β + α * cl 0 = 0
    rw [map_zero]
    ring)
  mul_aLog x α := LogArithChowAlgebra.ext (mul_zero x.cyc) (by
    change cl x.cyc * α + x.arch * cl 0 = cl x.cyc * α
    rw [map_zero]
    ring)
  arithDegLog_aLog α := by
    change degCyc 0 + openInt α = openInt α
    rw [map_zero, zero_add]

variable {A : Type u} {Ω : Type v} [CommRing A] [Algebra ℝ A] [CommRing Ω] [Algebra ℝ Ω] in
/-- Scoped typeclass instance equipping `LogArithChowAlgebra cl` with its canonical
`IsLogArithmeticChowRing` structure. -/
scoped instance instLogArithmeticChowRingModel (cl : A →ₐ[ℝ] Ω)
    (degCyc : A →ₗ[ℝ] ℝ) (openInt : Ω →ₗ[ℝ] ℝ) :
    IsLogArithmeticChowRing (modelChernLog cl) openInt (modelALog cl)
      (modelArithDeg cl degCyc openInt) :=
  isLogArithmeticChowRing_model cl degCyc openInt

variable {A : Type u} {Ω : Type v} [CommRing A] [Algebra ℝ A] [CommRing Ω] [Algebra ℝ Ω] in
/-- The purely archimedean embedding `modelALog cl` is unconditionally injective. -/
theorem modelALog_injective (cl : A →ₐ[ℝ] Ω) :
    Function.Injective (modelALog cl) :=
  fun _ _ h ↦ congrArg LogArithChowAlgebra.arch h

variable {A : Type u} {Ω : Type v} [CommRing A] [Algebra ℝ A] [CommRing Ω] [Algebra ℝ Ω] in
/-- When `cl : A →ₐ[ℝ] Ω` is injective, `RingHom.ker (modelChernLog cl)` coincides with
`archimedeanIdeal`. -/
theorem ker_modelChernLog_eq_archimedeanIdeal (cl : A →ₐ[ℝ] Ω)
    (degCyc : A →ₗ[ℝ] ℝ) (openInt : Ω →ₗ[ℝ] ℝ) (hcl : Function.Injective cl) :
    RingHom.ker (modelChernLog cl).toRingHom =
      archimedeanIdeal (modelChernLog cl) openInt (modelALog cl)
        (modelArithDeg cl degCyc openInt) := by
  apply le_antisymm
  · intro x hx
    rw [RingHom.mem_ker] at hx
    have hzero : cl x.cyc = cl 0 := by
      rw [map_zero]
      exact hx
    exact ⟨x.arch, LogArithChowAlgebra.ext (hcl hzero).symm rfl⟩
  · exact archimedeanIdeal_le_ker_chernLog (modelChernLog cl) openInt (modelALog cl)
      (modelArithDeg cl degCyc openInt)

variable {A : Type u} {Ω : Type v} {A' : Type u'} {Ω' : Type v'}
  [CommRing A] [Algebra ℝ A] [CommRing Ω] [Algebra ℝ Ω]
  [CommRing A'] [Algebra ℝ A'] [CommRing Ω'] [Algebra ℝ Ω'] in
/-- Functorial `ℝ`-algebra comparison homomorphism `(z, α) ↦ (fA z, fΩ α)` between twisted
archimedean extensions associated to a commuting square `fΩ ∘ cl = cl' ∘ fA`. -/
def mapLogArithChow {cl : A →ₐ[ℝ] Ω} {cl' : A' →ₐ[ℝ] Ω'}
    (fA : A →ₐ[ℝ] A') (fΩ : Ω →ₐ[ℝ] Ω') (hcomm : ∀ z : A, fΩ (cl z) = cl' (fA z)) :
    LogArithChowAlgebra cl →ₐ[ℝ] LogArithChowAlgebra cl' where
  toFun x := ⟨fA x.cyc, fΩ x.arch⟩
  map_one' := LogArithChowAlgebra.ext (map_one fA) (map_zero fΩ)
  map_mul' x y := LogArithChowAlgebra.ext (map_mul fA x.cyc y.cyc) (by
    change fΩ (cl x.cyc * y.arch + x.arch * cl y.cyc) =
      cl' (fA x.cyc) * fΩ y.arch + fΩ x.arch * cl' (fA y.cyc)
    rw [map_add, map_mul, map_mul, hcomm x.cyc, hcomm y.cyc])
  map_zero' := LogArithChowAlgebra.ext (map_zero fA) (map_zero fΩ)
  map_add' x y := LogArithChowAlgebra.ext (map_add fA x.cyc y.cyc) (map_add fΩ x.arch y.arch)
  commutes' r := LogArithChowAlgebra.ext (AlgHom.commutes fA r) (map_zero fΩ)

variable {A : Type u} {Ω : Type v} {A' : Type u'} {Ω' : Type v'}
  [CommRing A] [Algebra ℝ A] [CommRing Ω] [Algebra ℝ Ω]
  [CommRing A'] [Algebra ℝ A'] [CommRing Ω'] [Algebra ℝ Ω'] in
/-- If both `fA` and `fΩ` are injective, then `mapLogArithChow fA fΩ hcomm` is injective. -/
theorem mapLogArithChow_injective {cl : A →ₐ[ℝ] Ω} {cl' : A' →ₐ[ℝ] Ω'}
    (fA : A →ₐ[ℝ] A') (fΩ : Ω →ₐ[ℝ] Ω') (hcomm : ∀ z : A, fΩ (cl z) = cl' (fA z))
    (hfA : Function.Injective fA) (hfΩ : Function.Injective fΩ) :
    Function.Injective (mapLogArithChow fA fΩ hcomm) :=
  fun _ _ hxy ↦ LogArithChowAlgebra.ext
    (hfA (congrArg LogArithChowAlgebra.cyc hxy))
    (hfΩ (congrArg LogArithChowAlgebra.arch hxy))

variable {A : Type u} {Ω : Type v} {A' : Type u'} {Ω' : Type v'}
  [CommRing A] [Algebra ℝ A] [CommRing Ω] [Algebra ℝ Ω]
  [CommRing A'] [Algebra ℝ A'] [CommRing Ω'] [Algebra ℝ Ω'] in
/-- `mapLogArithChow` intertwines purely archimedean embeddings `modelALog`. -/
theorem mapLogArithChow_modelALog {cl : A →ₐ[ℝ] Ω} {cl' : A' →ₐ[ℝ] Ω'}
    (fA : A →ₐ[ℝ] A') (fΩ : Ω →ₐ[ℝ] Ω') (hcomm : ∀ z : A, fΩ (cl z) = cl' (fA z)) (α : Ω) :
    mapLogArithChow fA fΩ hcomm (modelALog cl α) = modelALog cl' (fΩ α) :=
  LogArithChowAlgebra.ext (map_zero fA) rfl

/-! ### 3. Constant-Metric Rescaling, Logarithmic Volumes, and Numerical Equivalence -/

variable {R : Type u} {Ω : Type v} [CommRing R] [Algebra ℝ R] [CommRing Ω] [Algebra ℝ Ω] in
/-- Constant-metric rescaling class `aLog (c • 1)` in `R`, modeling multiplication of a
logarithmically singular Hermitian metric by `exp(-c / 2)`. -/
def constMetricLog (aLog : Ω →ₗ[ℝ] R) (c : ℝ) : R := aLog (c • 1)

variable {R : Type u} {Ω : Type v} [CommRing R] [Algebra ℝ R] [CommRing Ω] [Algebra ℝ Ω] in
/-- Geometric open-stratum volume `∫_{X(ℂ) \ D(ℂ)} chernLog(x)^{n-1}` in arithmetic
dimension `n`, defined as `0` for `n = 0` and `openInt (chernLog x ^ d)` for `n = d + 1`. -/
def openComplexVol (chernLog : R →ₐ[ℝ] Ω) (openInt : Ω →ₗ[ℝ] ℝ) : ℕ → R → ℝ
  | 0, _ => 0
  | d + 1, x => openInt (chernLog x ^ d)

variable {R : Type u} [CommRing R] [Algebra ℝ R] in
/-- Logarithmic arithmetic volume `arithDegLog (x ^ n)` in arithmetic dimension `n`. -/
def logArithVol (arithDegLog : R →ₗ[ℝ] ℝ) (n : ℕ) (x : R) : ℝ := arithDegLog (x ^ n)
variable {R : Type u} [CommRing R] [Algebra ℝ R] in
/-- Logarithmic cycle height `arithDegLog (L ^ d * z)` of `z` with respect to `L ^ d`. -/
def logHeightCycle (arithDegLog : R →ₗ[ℝ] ℝ) (d : ℕ) (L z : R) : ℝ := arithDegLog (L ^ d * z)
variable {R : Type u} [CommRing R] [Algebra ℝ R] in
/-- Multilinear logarithmic intersection pairing `arithDegLog (∏ i, v i)` of `k` classes. -/
def multilinearLogIntersection (arithDegLog : R →ₗ[ℝ] ℝ) {k : ℕ} (v : Fin k → R) : ℝ :=
  arithDegLog (∏ i, v i)
variable {R : Type u} [CommRing R] [Algebra ℝ R] in
/-- Logarithmic numerical equivalence `x ≡_num y`: agreement of `arithDegLog (· * z)` for all
test classes `z : R`. -/
def IsLogNumericallyEquiv (arithDegLog : R →ₗ[ℝ] ℝ) (x y : R) : Prop :=
  ∀ z : R, arithDegLog (x * z) = arithDegLog (y * z)

variable {R : Type u} [CommRing R] [Algebra ℝ R] in
/-- The numerical kernel ideal `{w : R | ∀ z : R, arithDegLog (w * z) = 0}` of classes
numerically equivalent to zero. -/
def numericalKernelIdeal (arithDegLog : R →ₗ[ℝ] ℝ) : Ideal R where
  carrier := {w : R | ∀ z : R, arithDegLog (w * z) = 0}
  add_mem' {u v} hu hv z := by
    change arithDegLog ((u + v) * z) = 0
    rw [add_mul, map_add, hu z, hv z, add_zero]
  zero_mem' z := by
    change arithDegLog (0 * z) = 0
    rw [zero_mul, map_zero]
  smul_mem' r {w} hw z := by
    change arithDegLog ((r • w) * z) = 0
    rw [smul_eq_mul, mul_comm r w, mul_assoc]
    exact hw (r * z)

variable {R : Type u} {Ω : Type v} [CommRing R] [Algebra ℝ R] [CommRing Ω] [Algebra ℝ Ω] in
@[scoped simp] theorem constMetricLog_zero (aLog : Ω →ₗ[ℝ] R) : constMetricLog aLog 0 = 0 := by
  rw [constMetricLog, zero_smul, map_zero]
variable {R : Type u} {Ω : Type v} [CommRing R] [Algebra ℝ R] [CommRing Ω] [Algebra ℝ Ω] in
/-- Additivity of constant-metric shift classes: `constMetricLog (c₁ + c₂)` splits as a sum. -/
theorem constMetricLog_add (aLog : Ω →ₗ[ℝ] R) (c₁ c₂ : ℝ) :
    constMetricLog aLog (c₁ + c₂) = constMetricLog aLog c₁ + constMetricLog aLog c₂ := by
  rw [constMetricLog, add_smul, map_add, constMetricLog, constMetricLog]
variable {R : Type u} {Ω : Type v} [CommRing R] [Algebra ℝ R] [CommRing Ω] [Algebra ℝ Ω] in
@[scoped simp] theorem openComplexVol_zero (chernLog : R →ₐ[ℝ] Ω) (openInt : Ω →ₗ[ℝ] ℝ) (x : R) :
    openComplexVol chernLog openInt 0 x = 0 := rfl
variable {R : Type u} {Ω : Type v} [CommRing R] [Algebra ℝ R] [CommRing Ω] [Algebra ℝ Ω] in
@[scoped simp] theorem openComplexVol_succ (chernLog : R →ₐ[ℝ] Ω) (openInt : Ω →ₗ[ℝ] ℝ)
    (d : ℕ) (x : R) : openComplexVol chernLog openInt (d + 1) x = openInt (chernLog x ^ d) := rfl
variable {R : Type u} {Ω : Type v} [CommRing R] [Algebra ℝ R] [CommRing Ω] [Algebra ℝ Ω] in
/-- When `1 ≤ n`, `openComplexVol` agrees with `openInt (chernLog x ^ (n - 1))`. -/
theorem openComplexVol_eq_of_one_le (chernLog : R →ₐ[ℝ] Ω) (openInt : Ω →ₗ[ℝ] ℝ)
    {n : ℕ} (hn : 1 ≤ n) (x : R) :
    openComplexVol chernLog openInt n x = openInt (chernLog x ^ (n - 1)) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rfl
variable {R : Type u} [CommRing R] [Algebra ℝ R] in
@[scoped simp] theorem logArithVol_zero (arithDegLog : R →ₗ[ℝ] ℝ) (x : R) :
    logArithVol arithDegLog 0 x = arithDegLog 1 := by
  rw [logArithVol, pow_zero]

variable {R : Type u} [CommRing R] in
/-- Orthogonal power-splitting identity in any commutative ring: if `x * y = 0` and `1 ≤ n`,
then `(x + y) ^ n = x ^ n + y ^ n`. -/
theorem add_pow_of_mul_eq_zero {x y : R} (hxy : x * y = 0) {n : ℕ} (hn : 1 ≤ n) :
    (x + y) ^ n = x ^ n + y ^ n := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' hn
  induction d with
  | zero => rw [zero_add, pow_one, pow_one, pow_one]
  | succ d ih =>
    rw [pow_succ, ih (Nat.succ_le_succ (Nat.zero_le d))]
    have hx_orth : x ^ (d + 1) * y = 0 := by rw [pow_succ, mul_assoc, hxy, mul_zero]
    have hy_orth : y ^ (d + 1) * x = 0 := by rw [pow_succ, mul_assoc, mul_comm y x, hxy, mul_zero]
    calc
      (x ^ (d + 1) + y ^ (d + 1)) * (x + y)
          = x ^ (d + 1) * x + x ^ (d + 1) * y + y ^ (d + 1) * x + y ^ (d + 1) * y := by ring
      _ = x ^ (d + 2) + y ^ (d + 2) := by
          rw [hx_orth, hy_orth, ← pow_succ, ← pow_succ]
          ring

variable {R : Type u} [CommRing R] [Algebra ℝ R] in
/-- Additivity of `logArithVol` on orthogonal classes satisfying `x * y = 0` for `1 ≤ n`. -/
theorem logArithVol_add_of_mul_eq_zero (arithDegLog : R →ₗ[ℝ] ℝ)
    {x y : R} (hxy : x * y = 0) {n : ℕ} (hn : 1 ≤ n) :
    logArithVol arithDegLog n (x + y) =
      logArithVol arithDegLog n x + logArithVol arithDegLog n y := by
  rw [logArithVol, add_pow_of_mul_eq_zero hxy hn, map_add, logArithVol, logArithVol]

variable {R : Type u} {Ω : Type v} [CommRing R] [Algebra ℝ R] [CommRing Ω] [Algebra ℝ Ω] in
/-- Archimedean first-order binomial perturbation identity: since `aLog α ^ 2 = 0`, all
higher binomial terms vanish and `(x + aLog α) ^ (d + 1)` expands linearly in `aLog α`. -/
theorem add_aLog_pow_succ (chernLog : R →ₐ[ℝ] Ω) (openInt : Ω →ₗ[ℝ] ℝ)
    (aLog : Ω →ₗ[ℝ] R) (arithDegLog : R →ₗ[ℝ] ℝ)
    [IsLogArithmeticChowRing chernLog openInt aLog arithDegLog] (x : R) (α : Ω) (d : ℕ) :
    (x + aLog α) ^ (d + 1) =
      x ^ (d + 1) + ((d + 1 : ℕ) : ℝ) • aLog (chernLog x ^ d * α) := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [pow_succ, ih]
    have h1 : x ^ (d + 1) * aLog α = aLog (chernLog x ^ (d + 1) * α) :=
      mul_pow_aLog chernLog openInt aLog arithDegLog x α (d + 1)
    have h2 : aLog (chernLog x ^ d * α) * x = aLog (chernLog x ^ (d + 1) * α) := by
      rw [aLog_mul chernLog openInt aLog arithDegLog]
      congr 1
      rw [pow_succ]
      ring
    have h3 : aLog (chernLog x ^ d * α) * aLog α = 0 :=
      aLog_mul_aLog_apply chernLog openInt aLog arithDegLog _ _
    set u : R := aLog (chernLog x ^ (d + 1) * α)
    calc
      (x ^ (d + 1) + ((d + 1 : ℕ) : ℝ) • aLog (chernLog x ^ d * α)) * (x + aLog α)
          = x ^ (d + 1) * x + x ^ (d + 1) * aLog α +
            ((d + 1 : ℕ) : ℝ) • (aLog (chernLog x ^ d * α) * x) +
            ((d + 1 : ℕ) : ℝ) • (aLog (chernLog x ^ d * α) * aLog α) := by
          rw [add_mul, mul_add, mul_add, smul_mul_assoc, smul_mul_assoc]
          abel
      _ = x ^ (d + 2) + u + ((d + 1 : ℕ) : ℝ) • u + ((d + 1 : ℕ) : ℝ) • (0 : R) := by
          rw [← pow_succ, h1, h2, h3]
      _ = x ^ (d + 2) + ((d + 1 + 1 : ℕ) : ℝ) • u := by
          rw [smul_zero, add_zero, add_assoc]
          congr 1
          push_cast
          rw [add_smul, add_smul, add_smul, one_smul]
          abel

variable {R : Type u} {Ω : Type v} [CommRing R] [Algebra ℝ R] [CommRing Ω] [Algebra ℝ Ω] in
/-- Constant-metric binomial shift formula in successor degree `d + 1`. -/
theorem add_constMetricLog_pow_succ (chernLog : R →ₐ[ℝ] Ω) (openInt : Ω →ₗ[ℝ] ℝ)
    (aLog : Ω →ₗ[ℝ] R) (arithDegLog : R →ₗ[ℝ] ℝ)
    [IsLogArithmeticChowRing chernLog openInt aLog arithDegLog] (x : R) (c : ℝ) (d : ℕ) :
    (x + constMetricLog aLog c) ^ (d + 1) =
      x ^ (d + 1) + ((d + 1 : ℕ) : ℝ) • aLog (c • chernLog x ^ d) := by
  rw [constMetricLog, add_aLog_pow_succ chernLog openInt aLog arithDegLog, mul_smul_comm, mul_one]

variable {R : Type u} {Ω : Type v} [CommRing R] [Algebra ℝ R] [CommRing Ω] [Algebra ℝ Ω] in
/-- Constant-metric binomial shift formula for every exponent `m ≥ 1`. -/
theorem add_constMetricLog_pow (chernLog : R →ₐ[ℝ] Ω) (openInt : Ω →ₗ[ℝ] ℝ)
    (aLog : Ω →ₗ[ℝ] R) (arithDegLog : R →ₗ[ℝ] ℝ)
    [IsLogArithmeticChowRing chernLog openInt aLog arithDegLog]
    (x : R) (c : ℝ) {m : ℕ} (hm : 1 ≤ m) :
    (x + constMetricLog aLog c) ^ m =
      x ^ m + (m : ℝ) • aLog (c • chernLog x ^ (m - 1)) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' hm
  exact add_constMetricLog_pow_succ chernLog openInt aLog arithDegLog x c d

variable {R : Type u} {Ω : Type v} [CommRing R] [Algebra ℝ R] [CommRing Ω] [Algebra ℝ Ω] in
/-- General archimedean perturbation formula for `logArithVol` in dimension `d + 1`. -/
theorem logArithVol_add_aLog_succ (chernLog : R →ₐ[ℝ] Ω) (openInt : Ω →ₗ[ℝ] ℝ)
    (aLog : Ω →ₗ[ℝ] R) (arithDegLog : R →ₗ[ℝ] ℝ)
    [IsLogArithmeticChowRing chernLog openInt aLog arithDegLog] (L : R) (α : Ω) (d : ℕ) :
    logArithVol arithDegLog (d + 1) (L + aLog α) =
      logArithVol arithDegLog (d + 1) L + ((d + 1 : ℕ) : ℝ) * openInt (chernLog L ^ d * α) := by
  rw [logArithVol, add_aLog_pow_succ chernLog openInt aLog arithDegLog,
    map_add, map_smul, arithDegLog_aLog_apply chernLog openInt aLog arithDegLog,
    smul_eq_mul, logArithVol]

variable {R : Type u} {Ω : Type v} [CommRing R] [Algebra ℝ R] [CommRing Ω] [Algebra ℝ Ω] in
/-- Burgos–Kramer–Kühn constant-metric volume shift formula: shifting `L` by
`constMetricLog aLog c` shifts `logArithVol` linearly by `n * c * openComplexVol n L`. -/
theorem logArithVol_add_constMetricLog (chernLog : R →ₐ[ℝ] Ω) (openInt : Ω →ₗ[ℝ] ℝ)
    (aLog : Ω →ₗ[ℝ] R) (arithDegLog : R →ₗ[ℝ] ℝ)
    [IsLogArithmeticChowRing chernLog openInt aLog arithDegLog] (n : ℕ) (L : R) (c : ℝ) :
    logArithVol arithDegLog n (L + constMetricLog aLog c) =
      logArithVol arithDegLog n L + (n : ℝ) * c * openComplexVol chernLog openInt n L := by
  cases n with
  | zero => simp [constMetricLog]
  | succ d =>
    rw [constMetricLog, logArithVol_add_aLog_succ chernLog openInt aLog arithDegLog,
      mul_smul_comm, mul_one, map_smul, smul_eq_mul, openComplexVol_succ]
    ring

variable {R : Type u} {Ω : Type v} [CommRing R] [Algebra ℝ R] [CommRing Ω] [Algebra ℝ Ω] in
/-- Constant-metric shift formula for the logarithmic cycle height `logHeightCycle`. -/
theorem logHeightCycle_add_constMetricLog_succ (chernLog : R →ₐ[ℝ] Ω) (openInt : Ω →ₗ[ℝ] ℝ)
    (aLog : Ω →ₗ[ℝ] R) (arithDegLog : R →ₗ[ℝ] ℝ)
    [IsLogArithmeticChowRing chernLog openInt aLog arithDegLog] (d : ℕ) (L z : R) (c : ℝ) :
    logHeightCycle arithDegLog (d + 1) (L + constMetricLog aLog c) z =
      logHeightCycle arithDegLog (d + 1) L z +
        ((d + 1 : ℕ) : ℝ) * c * openInt (chernLog L ^ d * chernLog z) := by
  rw [logHeightCycle, add_constMetricLog_pow_succ chernLog openInt aLog arithDegLog,
    add_mul, smul_mul_assoc, aLog_mul chernLog openInt aLog arithDegLog, smul_mul_assoc, map_add,
    map_smul, arithDegLog_aLog_apply chernLog openInt aLog arithDegLog, map_smul, smul_eq_mul,
    smul_eq_mul, logHeightCycle]
  ring

variable {R : Type u} {Ω : Type v} [CommRing R] [Algebra ℝ R] [CommRing Ω] [Algebra ℝ Ω] in
/-- When `1 ≤ n` and `openComplexVol chernLog openInt n L ≠ 0`, there exists a unique
constant metric shift `c : ℝ` normalizing `logArithVol` to zero. -/
theorem existsUnique_constMetricLog_logArithVol_eq_zero
    (chernLog : R →ₐ[ℝ] Ω) (openInt : Ω →ₗ[ℝ] ℝ)
    (aLog : Ω →ₗ[ℝ] R) (arithDegLog : R →ₗ[ℝ] ℝ)
    [IsLogArithmeticChowRing chernLog openInt aLog arithDegLog]
    {n : ℕ} (hn : 1 ≤ n) (L : R) (hvol : openComplexVol chernLog openInt n L ≠ 0) :
    ∃! c : ℝ, logArithVol arithDegLog n (L + constMetricLog aLog c) = 0 := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one hn
  set V : ℝ := openComplexVol chernLog openInt n L
  set A₀ : ℝ := logArithVol arithDegLog n L
  have hdenom : (n : ℝ) * V ≠ 0 := mul_ne_zero (ne_of_gt hn_pos) hvol
  refine ⟨-A₀ / ((n : ℝ) * V), ?_, ?_⟩
  · change logArithVol arithDegLog n (L + constMetricLog aLog (-A₀ / ((n : ℝ) * V))) = 0
    rw [logArithVol_add_constMetricLog chernLog openInt aLog arithDegLog]
    change A₀ + (n : ℝ) * (-A₀ / ((n : ℝ) * V)) * V = 0
    have hcalc : (n : ℝ) * (-A₀ / ((n : ℝ) * V)) * V =
        ((-A₀) / ((n : ℝ) * V)) * ((n : ℝ) * V) := by ring
    rw [hcalc, div_mul_cancel₀ (-A₀) hdenom]
    ring
  · intro c hc
    rw [logArithVol_add_constMetricLog chernLog openInt aLog arithDegLog] at hc
    exact (eq_div_iff hdenom).mpr (by linarith)

namespace IsLogNumericallyEquiv

variable {R : Type u} [CommRing R] [Algebra ℝ R]

/-- Reflexivity of logarithmic numerical equivalence. -/
protected theorem refl {arithDegLog : R →ₗ[ℝ] ℝ} (x : R) :
    IsLogNumericallyEquiv arithDegLog x x := fun _ ↦ rfl

/-- Symmetry of logarithmic numerical equivalence. -/
protected theorem symm {arithDegLog : R →ₗ[ℝ] ℝ} {x y : R}
    (h : IsLogNumericallyEquiv arithDegLog x y) :
    IsLogNumericallyEquiv arithDegLog y x := fun z ↦ (h z).symm
/-- Transitivity of logarithmic numerical equivalence. -/
protected theorem trans {arithDegLog : R →ₗ[ℝ] ℝ} {x y w : R}
    (hxy : IsLogNumericallyEquiv arithDegLog x y) (hyw : IsLogNumericallyEquiv arithDegLog y w) :
    IsLogNumericallyEquiv arithDegLog x w := fun z ↦ (hxy z).trans (hyw z)
/-- Addition congruence for logarithmic numerical equivalence. -/
theorem add {arithDegLog : R →ₗ[ℝ] ℝ} {x₁ y₁ x₂ y₂ : R}
    (h₁ : IsLogNumericallyEquiv arithDegLog x₁ y₁) (h₂ : IsLogNumericallyEquiv arithDegLog x₂ y₂) :
    IsLogNumericallyEquiv arithDegLog (x₁ + x₂) (y₁ + y₂) := by
  intro z
  rw [add_mul, add_mul, map_add, map_add, h₁ z, h₂ z]
/-- Multiplication congruence for logarithmic numerical equivalence. -/
theorem mul {arithDegLog : R →ₗ[ℝ] ℝ} {x₁ y₁ x₂ y₂ : R}
    (h₁ : IsLogNumericallyEquiv arithDegLog x₁ y₁) (h₂ : IsLogNumericallyEquiv arithDegLog x₂ y₂) :
    IsLogNumericallyEquiv arithDegLog (x₁ * x₂) (y₁ * y₂) := by
  intro z
  calc
    arithDegLog (x₁ * x₂ * z) = arithDegLog (x₁ * (x₂ * z)) := by rw [mul_assoc]
    _ = arithDegLog (y₁ * (x₂ * z)) := h₁ (x₂ * z)
    _ = arithDegLog (x₂ * (y₁ * z)) := by rw [← mul_assoc, mul_comm y₁ x₂, mul_assoc]
    _ = arithDegLog (y₂ * (y₁ * z)) := h₂ (y₁ * z)
    _ = arithDegLog (y₁ * y₂ * z) := by rw [← mul_assoc, mul_comm y₂ y₁]
/-- Power congruence for logarithmic numerical equivalence: `x ≡_num y → x ^ m ≡_num y ^ m`. -/
theorem pow {arithDegLog : R →ₗ[ℝ] ℝ} {x y : R}
    (h : IsLogNumericallyEquiv arithDegLog x y) (m : ℕ) :
    IsLogNumericallyEquiv arithDegLog (x ^ m) (y ^ m) := by
  induction m with
  | zero =>
    rw [pow_zero, pow_zero]
    exact IsLogNumericallyEquiv.refl 1
  | succ m ih =>
    rw [pow_succ, pow_succ]
    exact ih.mul h
/-- Numerically equivalent classes have equal logarithmic arithmetic degrees. -/
theorem arithDegLog_eq {arithDegLog : R →ₗ[ℝ] ℝ} {x y : R}
    (h : IsLogNumericallyEquiv arithDegLog x y) : arithDegLog x = arithDegLog y := by
  have h1 := h 1
  rw [mul_one, mul_one] at h1
  exact h1
/-- Invariance of `logArithVol` under logarithmic numerical equivalence. -/
theorem logArithVol_eq {arithDegLog : R →ₗ[ℝ] ℝ} {x y : R}
    (h : IsLogNumericallyEquiv arithDegLog x y) (n : ℕ) :
    logArithVol arithDegLog n x = logArithVol arithDegLog n y := (h.pow n).arithDegLog_eq
/-- Invariance of `logHeightCycle` under logarithmic numerical equivalence. -/
theorem logHeightCycle_eq {arithDegLog : R →ₗ[ℝ] ℝ} {L₁ L₂ z₁ z₂ : R}
    (hL : IsLogNumericallyEquiv arithDegLog L₁ L₂)
    (hz : IsLogNumericallyEquiv arithDegLog z₁ z₂) (d : ℕ) :
    logHeightCycle arithDegLog d L₁ z₁ = logHeightCycle arithDegLog d L₂ z₂ :=
  ((hL.pow d).mul hz).arithDegLog_eq

/-- Invariance of `openComplexVol` under logarithmic numerical equivalence, proved by pairing
`x ^ d` and `y ^ d` against the purely archimedean unit test class `aLog 1`. -/
theorem openComplexVol_eq {Ω : Type v} [CommRing Ω] [Algebra ℝ Ω]
    (chernLog : R →ₐ[ℝ] Ω) (openInt : Ω →ₗ[ℝ] ℝ)
    (aLog : Ω →ₗ[ℝ] R) (arithDegLog : R →ₗ[ℝ] ℝ)
    [IsLogArithmeticChowRing chernLog openInt aLog arithDegLog]
    {x y : R} (h : IsLogNumericallyEquiv arithDegLog x y) (n : ℕ) :
    openComplexVol chernLog openInt n x = openComplexVol chernLog openInt n y := by
  cases n with
  | zero => rfl
  | succ d =>
    have htest := (h.pow d) (aLog 1)
    rw [arithDegLog_mul_aLog chernLog openInt aLog arithDegLog (x ^ d) 1,
      arithDegLog_mul_aLog chernLog openInt aLog arithDegLog (y ^ d) 1,
      map_pow, map_pow, mul_one, mul_one] at htest
    exact htest

end IsLogNumericallyEquiv

variable {R : Type u} [CommRing R] [Algebra ℝ R] in
/-- `IsLogNumericallyEquiv arithDegLog` is an equivalence relation on `R`. -/
theorem isLogNumericallyEquiv_equivalence (arithDegLog : R →ₗ[ℝ] ℝ) :
    Equivalence (IsLogNumericallyEquiv arithDegLog) :=
  ⟨IsLogNumericallyEquiv.refl, IsLogNumericallyEquiv.symm, IsLogNumericallyEquiv.trans⟩

variable {R : Type u} [CommRing R] [Algebra ℝ R] in
/-- Ideal characterization of `IsLogNumericallyEquiv`: `x ≡_num y` iff `x - y` lies in
`numericalKernelIdeal`. -/
theorem isLogNumericallyEquiv_iff_sub_mem_ideal (arithDegLog : R →ₗ[ℝ] ℝ) (x y : R) :
    IsLogNumericallyEquiv arithDegLog x y ↔ x - y ∈ numericalKernelIdeal arithDegLog := by
  constructor
  · intro h z
    rw [sub_mul, map_sub, h z, sub_self]
  · intro h z
    have hz : arithDegLog ((x - y) * z) = 0 := h z
    rw [sub_mul, map_sub] at hz
    exact sub_eq_zero.mp hz

variable {R : Type u} [CommRing R] [Algebra ℝ R] in
/-- Finite-product congruence for logarithmic numerical equivalence over any `Finset`. -/
theorem finset_prod_isLogNumericallyEquiv {ι : Type*} (arithDegLog : R →ₗ[ℝ] ℝ)
    (s : Finset ι) {v w : ι → R}
    (h : ∀ i ∈ s, IsLogNumericallyEquiv arithDegLog (v i) (w i)) :
    IsLogNumericallyEquiv arithDegLog (∏ i ∈ s, v i) (∏ i ∈ s, w i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty, Finset.prod_empty]
    exact IsLogNumericallyEquiv.refl 1
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact (h a (Finset.mem_insert_self a s)).mul
      (ih (fun i hi ↦ h i (Finset.mem_insert_of_mem hi)))

variable {R : Type u} [CommRing R] [Algebra ℝ R] in
/-- Multilinear intersection numbers are invariant under componentwise numerical equivalence. -/
theorem multilinearLogIntersection_congr (arithDegLog : R →ₗ[ℝ] ℝ) {k : ℕ}
    {v w : Fin k → R} (h : ∀ i : Fin k, IsLogNumericallyEquiv arithDegLog (v i) (w i)) :
    multilinearLogIntersection arithDegLog v = multilinearLogIntersection arithDegLog w :=
  (finset_prod_isLogNumericallyEquiv arithDegLog Finset.univ (fun i _ ↦ h i)).arithDegLog_eq

/-! ### 4. Gillet–Soulé Smooth Comparison and Cuspidal Pre-Log-Log Enlargement -/

/-- Truncation ideal `(X ^ (d + 1)) ◁ ℝ[X]` cutting out forms above complex dimension `d`. -/
noncomputable def smoothIdeal (d : ℕ) : Ideal (Polynomial ℝ) :=
  Ideal.span ({Polynomial.X ^ (d + 1)} : Set (Polynomial ℝ))

/-- Truncated polynomial algebra `ℝ[X] / (X ^ (d + 1))` modeling smooth closed forms. -/
abbrev SmoothFormAlg (d : ℕ) : Type := Polynomial ℝ ⧸ smoothIdeal d

/-- Fundamental smooth Kähler hyperplane generator `X̄ ∈ SmoothFormAlg d`. -/
noncomputable def smoothGen (d : ℕ) : SmoothFormAlg d :=
  Ideal.Quotient.mk (smoothIdeal d) Polynomial.X

/-- In complex dimension `d`, the `(d + 1)`-st power of `smoothGen d` vanishes. -/
theorem smoothGen_pow_succ_eq_zero (d : ℕ) : smoothGen d ^ (d + 1) = 0 := by
  rw [smoothGen, ← map_pow, Ideal.Quotient.eq_zero_iff_mem, smoothIdeal]
  exact Ideal.mem_span_singleton_self (Polynomial.X ^ (d + 1))

/-- Degree-zero evaluation homomorphism `augForm d : SmoothFormAlg d →ₐ[ℝ] ℝ` (`P ↦ P(0)`). -/
noncomputable def augForm (d : ℕ) : SmoothFormAlg d →ₐ[ℝ] ℝ :=
  Ideal.Quotient.liftₐ (smoothIdeal d) (Polynomial.aeval (0 : ℝ)) (by
    intro p hp
    rw [smoothIdeal, Ideal.mem_span_singleton] at hp
    rcases hp with ⟨q, rfl⟩
    simp [zero_pow (Nat.succ_ne_zero d)])

@[scoped simp]
theorem augForm_mk (d : ℕ) (p : Polynomial ℝ) :
    augForm d (Ideal.Quotient.mk (smoothIdeal d) p) = Polynomial.aeval (0 : ℝ) p := rfl

@[scoped simp]
theorem augForm_smoothGen (d : ℕ) : augForm d (smoothGen d) = 0 := by
  rw [smoothGen, augForm_mk, Polynomial.aeval_X]

/-- Top-degree smooth integration functional `smoothInt d` extracting `[X ^ d] P`. -/
noncomputable def smoothInt (d : ℕ) : SmoothFormAlg d →ₗ[ℝ] ℝ where
  toFun := Quotient.lift (fun p : Polynomial ℝ ↦ p.coeff d) (by
    intro p q hpq
    have hmem : p - q ∈ smoothIdeal d :=
      (Submodule.Quotient.eq (smoothIdeal d)).mp (Quotient.sound hpq)
    rw [smoothIdeal, Ideal.mem_span_singleton] at hmem
    rcases hmem with ⟨r, hr⟩
    have hcoeff : (p - q).coeff d = 0 := by
      rw [hr, Polynomial.coeff_X_pow_mul']
      simp
    linarith [Polynomial.coeff_sub p q d])
  map_add' x y := by
    induction x using Quotient.inductionOn with
    | h p =>
      induction y using Quotient.inductionOn with
      | h q => exact Polynomial.coeff_add p q d
  map_smul' c x := by
    induction x using Quotient.inductionOn with
    | h p => exact AddMonoidAlgebra.coeff_smul_apply c p d

@[scoped simp]
theorem smoothInt_mk (d : ℕ) (p : Polynomial ℝ) :
    smoothInt d (Ideal.Quotient.mk (smoothIdeal d) p) = p.coeff d := rfl

@[scoped simp]
theorem smoothInt_smoothGen_pow (d : ℕ) : smoothInt d (smoothGen d ^ d) = 1 := by
  simp [smoothGen, ← map_pow]

/-- Pre-log-log closed differential form algebra `Ω_log(d) = Ω_sm(d) ⋉_{augForm d} ℝ`. -/
abbrev PreLogLogFormAlg (d : ℕ) : Type := LogArithChowAlgebra (augForm d)

/-- Canonical injective `ℝ`-algebra inclusion `p ↦ (p, 0)` of smooth into pre-log-log forms. -/
noncomputable def inclSmoothForm (d : ℕ) : SmoothFormAlg d →ₐ[ℝ] PreLogLogFormAlg d :=
  pureCycHom (augForm d)
/-- Injectivity of `inclSmoothForm d`. -/
theorem inclSmoothForm_injective (d : ℕ) : Function.Injective (inclSmoothForm d) :=
  fun _ _ hpq ↦ congrArg LogArithChowAlgebra.cyc hpq
/-- Canonical cuspidal Poincaré/Wolpert pre-log-log form `η_Poin = (0, 1)`. -/
noncomputable def poincareForm (d : ℕ) : PreLogLogFormAlg d := ⟨0, 1⟩
/-- Open-stratum integral `bkkOpenInt d κ` on `PreLogLogFormAlg d` assigning `κ` to `η_Poin`. -/
noncomputable def bkkOpenInt (d : ℕ) (κ : ℝ) : PreLogLogFormAlg d →ₗ[ℝ] ℝ :=
  modelArithDeg (augForm d) (smoothInt d) (LinearMap.smulRight LinearMap.id κ)

@[scoped simp] theorem bkkOpenInt_inclSmoothForm (d : ℕ) (κ : ℝ) (p : SmoothFormAlg d) :
    bkkOpenInt d κ (inclSmoothForm d p) = smoothInt d p := by
  change smoothInt d p + (0 : ℝ) * κ = smoothInt d p
  ring

/-- The open-stratum integral of `poincareForm d` equals `κ`. -/
@[scoped simp] theorem bkkOpenInt_poincareForm (d : ℕ) (κ : ℝ) :
    bkkOpenInt d κ (poincareForm d) = κ := by
  change smoothInt d 0 + (1 : ℝ) * κ = κ
  rw [map_zero]
  ring

/-- Gillet–Soulé smooth arithmetic Chow ring `R_sm(d) = Ω_sm(d) ⋉_{id} Ω_sm(d)`. -/
abbrev SmoothChowRing (d : ℕ) : Type := LogArithChowAlgebra (AlgHom.id ℝ (SmoothFormAlg d))
/-- Smooth closed Chern-form homomorphism on `SmoothChowRing d`. -/
noncomputable def gsChernSm (d : ℕ) : SmoothChowRing d →ₐ[ℝ] SmoothFormAlg d :=
  modelChernLog (AlgHom.id ℝ (SmoothFormAlg d))
/-- Purely archimedean smooth form embedding on `SmoothChowRing d`. -/
noncomputable def gsASm (d : ℕ) : SmoothFormAlg d →ₗ[ℝ] SmoothChowRing d :=
  modelALog (AlgHom.id ℝ (SmoothFormAlg d))
/-- Smooth Gillet–Soulé arithmetic degree functional on `SmoothChowRing d`. -/
noncomputable def gsArithDeg (d : ℕ) (degSm : SmoothFormAlg d →ₗ[ℝ] ℝ) : SmoothChowRing d →ₗ[ℝ] ℝ :=
  modelArithDeg (AlgHom.id ℝ (SmoothFormAlg d)) degSm (smoothInt d)
/-- `SmoothChowRing d` satisfies `IsLogArithmeticChowRing` in every dimension `d : ℕ`. -/
theorem isLogArithmeticChowRing_smooth (d : ℕ) (degSm : SmoothFormAlg d →ₗ[ℝ] ℝ) :
    IsLogArithmeticChowRing (gsChernSm d) (smoothInt d) (gsASm d) (gsArithDeg d degSm) :=
  isLogArithmeticChowRing_model (AlgHom.id ℝ (SmoothFormAlg d)) degSm (smoothInt d)

/-- Burgos–Kramer–Kühn logarithmic arithmetic Chow ring `R_log(d) = Ω_log(d) ⋉_{id} Ω_log(d)`. -/
abbrev BkkLogChowRing (d : ℕ) : Type := LogArithChowAlgebra (AlgHom.id ℝ (PreLogLogFormAlg d))
/-- Pre-log-log closed Chern-form homomorphism on `BkkLogChowRing d`. -/
noncomputable def bkkChernLog (d : ℕ) : BkkLogChowRing d →ₐ[ℝ] PreLogLogFormAlg d :=
  modelChernLog (AlgHom.id ℝ (PreLogLogFormAlg d))
/-- Purely archimedean pre-log-log form embedding on `BkkLogChowRing d`. -/
noncomputable def bkkALog (d : ℕ) : PreLogLogFormAlg d →ₗ[ℝ] BkkLogChowRing d :=
  modelALog (AlgHom.id ℝ (PreLogLogFormAlg d))
/-- Cycle-component degree functional on `PreLogLogFormAlg d` with cuspidal parameter `τ`. -/
noncomputable def bkkCycDeg (d : ℕ) (degSm : SmoothFormAlg d →ₗ[ℝ] ℝ) (τ : ℝ) :
    PreLogLogFormAlg d →ₗ[ℝ] ℝ :=
  modelArithDeg (augForm d) degSm (LinearMap.smulRight LinearMap.id τ)
/-- Burgos–Kramer–Kühn logarithmic arithmetic degree functional on `BkkLogChowRing d`. -/
noncomputable def bkkArithDeg (d : ℕ) (degSm : SmoothFormAlg d →ₗ[ℝ] ℝ) (κ τ : ℝ) :
    BkkLogChowRing d →ₗ[ℝ] ℝ :=
  modelArithDeg (AlgHom.id ℝ (PreLogLogFormAlg d)) (bkkCycDeg d degSm τ) (bkkOpenInt d κ)
/-- `BkkLogChowRing d` satisfies `IsLogArithmeticChowRing` for all `d : ℕ` and `κ, τ : ℝ`. -/
theorem isLogArithmeticChowRing_bkk (d : ℕ) (degSm : SmoothFormAlg d →ₗ[ℝ] ℝ) (κ τ : ℝ) :
    IsLogArithmeticChowRing (bkkChernLog d) (bkkOpenInt d κ) (bkkALog d)
      (bkkArithDeg d degSm κ τ) :=
  isLogArithmeticChowRing_model (AlgHom.id ℝ (PreLogLogFormAlg d))
    (bkkCycDeg d degSm τ) (bkkOpenInt d κ)

/-- Canonical Gillet–Soulé-to-Burgos–Kramer–Kühn comparison `ℝ`-algebra homomorphism. -/
noncomputable def gsToBkkComparison (d : ℕ) : SmoothChowRing d →ₐ[ℝ] BkkLogChowRing d :=
  mapLogArithChow (inclSmoothForm d) (inclSmoothForm d) (fun _ ↦ rfl)
/-- `gsToBkkComparison d` is injective in every relative dimension `d`. -/
theorem gsToBkkComparison_injective (d : ℕ) : Function.Injective (gsToBkkComparison d) :=
  mapLogArithChow_injective (inclSmoothForm d) (inclSmoothForm d) (fun _ ↦ rfl)
    (inclSmoothForm_injective d) (inclSmoothForm_injective d)
/-- `gsToBkkComparison d` intertwines smooth and logarithmic Chern forms. -/
theorem bkkChernLog_gsToBkkComparison (d : ℕ) (x : SmoothChowRing d) :
    bkkChernLog d (gsToBkkComparison d x) = inclSmoothForm d (gsChernSm d x) := rfl
/-- `gsToBkkComparison d` intertwines smooth and pre-log-log purely archimedean classes. -/
theorem gsToBkkComparison_gsASm (d : ℕ) (α : SmoothFormAlg d) :
    gsToBkkComparison d (gsASm d α) = bkkALog d (inclSmoothForm d α) :=
  mapLogArithChow_modelALog (inclSmoothForm d) (inclSmoothForm d) (fun _ ↦ rfl) α

/-- `gsToBkkComparison d` preserves arithmetic degrees. -/
theorem bkkArithDeg_gsToBkkComparison (d : ℕ) (degSm : SmoothFormAlg d →ₗ[ℝ] ℝ)
    (κ τ : ℝ) (x : SmoothChowRing d) :
    bkkArithDeg d degSm κ τ (gsToBkkComparison d x) = gsArithDeg d degSm x := by
  change (degSm x.cyc + (0 : ℝ) * τ) + (smoothInt d x.arch + (0 : ℝ) * κ) =
    degSm x.cyc + smoothInt d x.arch
  ring

/-- `gsToBkkComparison d` preserves geometric open-stratum volumes in all degrees `m`. -/
theorem openComplexVol_gsToBkkComparison (d m : ℕ) (κ : ℝ) (x : SmoothChowRing d) :
    openComplexVol (bkkChernLog d) (bkkOpenInt d κ) m (gsToBkkComparison d x) =
      openComplexVol (gsChernSm d) (smoothInt d) m x := by
  cases m with
  | zero => rfl
  | succ k =>
    simp only [openComplexVol_succ, bkkChernLog_gsToBkkComparison, ← map_pow,
      bkkOpenInt_inclSmoothForm]

/-- `gsToBkkComparison d` preserves arithmetic volumes in all degrees `m`. -/
theorem logArithVol_gsToBkkComparison (d m : ℕ) (degSm : SmoothFormAlg d →ₗ[ℝ] ℝ)
    (κ τ : ℝ) (x : SmoothChowRing d) :
    logArithVol (bkkArithDeg d degSm κ τ) m (gsToBkkComparison d x) =
      logArithVol (gsArithDeg d degSm) m x := by
  rw [logArithVol, logArithVol, ← map_pow, bkkArithDeg_gsToBkkComparison]

/-- Purely archimedean cuspidal Poincaré class `a_log(η_Poin) ∈ BkkLogChowRing d`. -/
noncomputable def poincareArchClass (d : ℕ) : BkkLogChowRing d := bkkALog d (poincareForm d)

/-- `poincareArchClass d` lies strictly outside the image of `gsToBkkComparison d`. -/
theorem poincareArchClass_not_mem_range_gsToBkkComparison (d : ℕ) :
    poincareArchClass d ∉ Set.range (gsToBkkComparison d) := by
  rintro ⟨x, hx⟩
  have hcusp : (gsToBkkComparison d x).arch.arch = (poincareArchClass d).arch.arch :=
    congrArg (fun z : BkkLogChowRing d ↦ z.arch.arch) hx
  change (0 : ℝ) = 1 at hcusp
  norm_num at hcusp

/-- Strict cuspidal enlargement: `gsToBkkComparison d` is never surjective. -/
theorem not_surjective_gsToBkkComparison (d : ℕ) : ¬ Function.Surjective (gsToBkkComparison d) :=
  fun hsurj ↦ poincareArchClass_not_mem_range_gsToBkkComparison d (hsurj (poincareArchClass d))

/-- Petersson-type logarithmic bundle class on the modular surface model (`d = 1`, `n = 2`)
combining smooth degree `dGeom`, unit cuspidal Poincaré curvature, and Green height `h₀`. -/
noncomputable def peterssonBundleClass (dGeom h₀ : ℝ) : BkkLogChowRing 1 :=
  ⟨⟨dGeom • smoothGen 1, 1⟩, ⟨h₀ • 1, 0⟩⟩

/-- Open-stratum volume of `peterssonBundleClass dGeom h₀` in arithmetic dimension `2`. -/
theorem openComplexVol_peterssonBundleClass (dGeom h₀ κ : ℝ) :
    openComplexVol (bkkChernLog 1) (bkkOpenInt 1 κ) 2 (peterssonBundleClass dGeom h₀) =
      dGeom + κ := by
  simp only [openComplexVol_succ, pow_one]
  change smoothInt 1 (dGeom • smoothGen 1) + (1 : ℝ) * κ = dGeom + κ
  have h1 : smoothInt 1 (smoothGen 1) = 1 := by simpa using smoothInt_smoothGen_pow 1
  rw [map_smul, smul_eq_mul, h1]
  ring

/-- Logarithmic self-intersection volume `logArithVol 2` of `peterssonBundleClass`. -/
theorem logArithVol_peterssonBundleClass
    (degSm : SmoothFormAlg 1 →ₗ[ℝ] ℝ) (dGeom h₀ κ τ : ℝ) :
    logArithVol (bkkArithDeg 1 degSm κ τ) 2 (peterssonBundleClass dGeom h₀) =
      2 * h₀ * (dGeom + κ) := by
  have hgen_sq : smoothGen 1 * smoothGen 1 = 0 := by
    rw [← sq]
    exact smoothGen_pow_succ_eq_zero 1
  have hcyc_sq : (⟨dGeom • smoothGen 1, 1⟩ : PreLogLogFormAlg 1) *
      ⟨dGeom • smoothGen 1, 1⟩ = 0 := LogArithChowAlgebra.ext
    (by
      change (dGeom • smoothGen 1) * (dGeom • smoothGen 1) = 0
      rw [smul_mul_smul_comm, hgen_sq, smul_zero])
    (by
      change augForm 1 (dGeom • smoothGen 1) * 1 + 1 * augForm 1 (dGeom • smoothGen 1) = 0
      rw [map_smul, augForm_smoothGen 1, smul_zero]
      ring)
  have hcross : (⟨dGeom • smoothGen 1, 1⟩ : PreLogLogFormAlg 1) *
      ⟨h₀ • (1 : SmoothFormAlg 1), 0⟩ = ⟨(dGeom * h₀) • smoothGen 1, h₀⟩ :=
    LogArithChowAlgebra.ext
      (by
        change (dGeom • smoothGen 1) * (h₀ • 1) = (dGeom * h₀) • smoothGen 1
        rw [smul_mul_smul_comm, mul_one, mul_comm dGeom h₀])
      (by
        change augForm 1 (dGeom • smoothGen 1) * 0 + 1 * augForm 1 (h₀ • 1) = h₀
        rw [mul_zero, zero_add, one_mul, map_smul, map_one, smul_eq_mul, mul_one])
  have hsq : peterssonBundleClass dGeom h₀ ^ 2 =
      ⟨0, ⟨(dGeom * h₀) • smoothGen 1, h₀⟩ + ⟨(dGeom * h₀) • smoothGen 1, h₀⟩⟩ := by
    rw [sq, peterssonBundleClass]
    refine LogArithChowAlgebra.ext hcyc_sq ?_
    change (⟨dGeom • smoothGen 1, 1⟩ : PreLogLogFormAlg 1) * ⟨h₀ • 1, 0⟩ +
        ⟨h₀ • 1, 0⟩ * ⟨dGeom • smoothGen 1, 1⟩ =
      ⟨(dGeom * h₀) • smoothGen 1, h₀⟩ + ⟨(dGeom * h₀) • smoothGen 1, h₀⟩
    rw [mul_comm (⟨h₀ • 1, 0⟩ : PreLogLogFormAlg 1), hcross]
  rw [logArithVol, hsq]
  change (degSm 0 + (0 : ℝ) * τ) +
      (smoothInt 1 ((dGeom * h₀) • smoothGen 1 + (dGeom * h₀) • smoothGen 1) +
        (h₀ + h₀) * κ) = 2 * h₀ * (dGeom + κ)
  have h1 : smoothInt 1 (smoothGen 1) = 1 := by simpa using smoothInt_smoothGen_pow 1
  rw [map_zero, map_add, map_smul, h1, smul_eq_mul]
  ring

/-- Non-trivial pre-log-log form `(κ • X̄, -1) ∈ PreLogLogFormAlg 1` trading smooth interior
curvature of volume `κ` against cuspidal Poincaré curvature of volume `κ`. -/
noncomputable def cuspTradeForm (κ : ℝ) : PreLogLogFormAlg 1 := ⟨κ • smoothGen 1, -1⟩

/-- Multiplying any form `ω ∈ PreLogLogFormAlg 1` by `cuspTradeForm κ` integrates to `0`. -/
theorem bkkOpenInt_mul_cuspTradeForm (κ : ℝ) (ω : PreLogLogFormAlg 1) :
    bkkOpenInt 1 κ (ω * cuspTradeForm κ) = 0 := by
  rcases ω with ⟨p, r⟩
  induction p using Quotient.inductionOn with
  | h P =>
    change smoothInt 1 (Ideal.Quotient.mk (smoothIdeal 1) P * (κ • smoothGen 1)) +
        (augForm 1 (Ideal.Quotient.mk (smoothIdeal 1) P) * (-1) +
          r * augForm 1 (κ • smoothGen 1)) * κ = 0
    have hmul : Ideal.Quotient.mk (smoothIdeal 1) P * (κ • smoothGen 1) =
        κ • Ideal.Quotient.mk (smoothIdeal 1) (Polynomial.X * P) := by
      rw [smoothGen, mul_smul_comm, ← map_mul, mul_comm]
    have hcoeff : (Polynomial.X * P).coeff 1 = P.coeff 0 := by simp
    have haugP : augForm 1 (Ideal.Quotient.mk (smoothIdeal 1) P) = P.coeff 0 := by
      rw [augForm_mk, Polynomial.aeval_def, Polynomial.eval₂_at_zero,
        Algebra.algebraMap_self, RingHom.id_apply]
    have haugG : augForm 1 (κ • smoothGen 1) = 0 := by
      rw [map_smul, augForm_smoothGen 1, smul_zero]
    rw [hmul, map_smul, smoothInt_mk, smul_eq_mul, hcoeff, haugP, haugG]
    ring

/-- Non-triviality witness for `IsLogNumericallyEquiv`: shifting `x ∈ BkkLogChowRing 1` by
`bkkALog 1 (cuspTradeForm κ)` produces `y ≠ x` with `y ≡_num x`. -/
theorem exists_ne_and_isLogNumericallyEquiv_bkk
    (degSm : SmoothFormAlg 1 →ₗ[ℝ] ℝ) (κ τ : ℝ) (x : BkkLogChowRing 1) :
    ∃ y : BkkLogChowRing 1,
      y ≠ x ∧ IsLogNumericallyEquiv (bkkArithDeg 1 degSm κ τ) y x := by
  refine ⟨x + bkkALog 1 (cuspTradeForm κ), ?_, ?_⟩
  · intro heq
    have hw : (x + bkkALog 1 (cuspTradeForm κ)) - x = x - x := congrArg (· - x) heq
    rw [add_sub_cancel_left, sub_self] at hw
    have hcusp : (bkkALog 1 (cuspTradeForm κ)).arch.arch = (0 : BkkLogChowRing 1).arch.arch :=
      congrArg (fun z : BkkLogChowRing 1 ↦ z.arch.arch) hw
    change (-1 : ℝ) = 0 at hcusp
    norm_num at hcusp
  · intro z
    have := isLogArithmeticChowRing_bkk 1 degSm κ τ
    rw [add_mul, map_add]
    have hzero : bkkArithDeg 1 degSm κ τ (bkkALog 1 (cuspTradeForm κ) * z) = 0 := by
      rw [mul_comm, arithDegLog_mul_aLog (bkkChernLog 1) (bkkOpenInt 1 κ) (bkkALog 1)
        (bkkArithDeg 1 degSm κ τ)]
      exact bkkOpenInt_mul_cuspTradeForm κ (bkkChernLog 1 z)
    rw [hzero, add_zero]

/-! ### 5. Sharpness of Archimedean Nilpotence: Boundary Residue Anomaly -/

/-- Un-damped boundary residue algebra `ℝ ⨯_res ℝ` (isomorphic to `ℝ[ε] / (ε² - ε)` via
`ε = (0, 1)`), modeling logarithmic Green objects with idempotent boundary Stokes residues. -/
structure BoundaryResidueAlgebra where
  /-- Cycle component in `ℝ`. -/
  cyc : ℝ
  /-- Un-damped archimedean boundary-residue component in `ℝ`. -/
  arch : ℝ

namespace BoundaryResidueAlgebra

/-- Extensionality for `BoundaryResidueAlgebra`. -/
theorem ext {x y : BoundaryResidueAlgebra} (hcyc : x.cyc = y.cyc) (harch : x.arch = y.arch) :
    x = y := by
  cases x
  cases y
  congr

/-- Zero element `(0, 0)` of `BoundaryResidueAlgebra`. -/
instance instZero : Zero BoundaryResidueAlgebra := ⟨⟨0, 0⟩⟩
/-- Multiplicative identity `(1, 0)` of `BoundaryResidueAlgebra`. -/
instance instOne : One BoundaryResidueAlgebra := ⟨⟨1, 0⟩⟩
/-- Componentwise addition on `BoundaryResidueAlgebra`. -/
instance instAdd : Add BoundaryResidueAlgebra := ⟨fun x y ↦ ⟨x.cyc + y.cyc, x.arch + y.arch⟩⟩
/-- Componentwise negation on `BoundaryResidueAlgebra`. -/
instance instNeg : Neg BoundaryResidueAlgebra := ⟨fun x ↦ ⟨-x.cyc, -x.arch⟩⟩
/-- Componentwise subtraction on `BoundaryResidueAlgebra`. -/
instance instSub : Sub BoundaryResidueAlgebra := ⟨fun x y ↦ ⟨x.cyc - y.cyc, x.arch - y.arch⟩⟩
/-- Componentwise `ℕ`-scalar multiplication on `BoundaryResidueAlgebra`. -/
instance instSMulNat : SMul ℕ BoundaryResidueAlgebra := ⟨fun n x ↦ ⟨n • x.cyc, n • x.arch⟩⟩
/-- Componentwise `ℤ`-scalar multiplication on `BoundaryResidueAlgebra`. -/
instance instSMulInt : SMul ℤ BoundaryResidueAlgebra := ⟨fun n x ↦ ⟨n • x.cyc, n • x.arch⟩⟩
/-- Componentwise `ℝ`-scalar multiplication on `BoundaryResidueAlgebra`. -/
instance instSMulReal : SMul ℝ BoundaryResidueAlgebra := ⟨fun r x ↦ ⟨r * x.cyc, r * x.arch⟩⟩
/-- Residue-bearing multiplication on `BoundaryResidueAlgebra`. -/
instance instMul : Mul BoundaryResidueAlgebra :=
  ⟨fun x y ↦ ⟨x.cyc * y.cyc, x.cyc * y.arch + x.arch * y.cyc + x.arch * y.arch⟩⟩

/-- Commutative ring structure on `BoundaryResidueAlgebra`. -/
instance instCommRing : CommRing BoundaryResidueAlgebra where
  add := (· + ·)
  add_assoc _ _ _ := ext (add_assoc _ _ _) (add_assoc _ _ _)
  zero := 0
  zero_add _ := ext (zero_add _) (zero_add _)
  add_zero _ := ext (add_zero _) (add_zero _)
  nsmul n x := n • x
  nsmul_zero x := ext (zero_smul ℕ x.cyc) (zero_smul ℕ x.arch)
  nsmul_succ n x := ext (succ_nsmul x.cyc n) (succ_nsmul x.arch n)
  neg := Neg.neg
  sub := Sub.sub
  sub_eq_add_neg _ _ := ext (sub_eq_add_neg _ _) (sub_eq_add_neg _ _)
  zsmul n x := n • x
  zsmul_zero' x := ext (zero_smul ℤ x.cyc) (zero_smul ℤ x.arch)
  zsmul_succ' n x := ext (SubNegMonoid.zsmul_succ' n x.cyc) (SubNegMonoid.zsmul_succ' n x.arch)
  zsmul_neg' n x := ext (SubNegMonoid.zsmul_neg' n x.cyc) (SubNegMonoid.zsmul_neg' n x.arch)
  neg_add_cancel _ := ext (neg_add_cancel _) (neg_add_cancel _)
  add_comm _ _ := ext (add_comm _ _) (add_comm _ _)
  mul := (· * ·)
  left_distrib x y z := ext (mul_add _ _ _) (by
    change x.cyc * (y.arch + z.arch) + x.arch * (y.cyc + z.cyc) + x.arch * (y.arch + z.arch) =
      (x.cyc * y.arch + x.arch * y.cyc + x.arch * y.arch) +
        (x.cyc * z.arch + x.arch * z.cyc + x.arch * z.arch)
    ring)
  right_distrib x y z := ext (add_mul _ _ _) (by
    change (x.cyc + y.cyc) * z.arch + (x.arch + y.arch) * z.cyc + (x.arch + y.arch) * z.arch =
      (x.cyc * z.arch + x.arch * z.cyc + x.arch * z.arch) +
        (y.cyc * z.arch + y.arch * z.cyc + y.arch * z.arch)
    ring)
  zero_mul x := ext (zero_mul _) (by
    change 0 * x.arch + 0 * x.cyc + 0 * x.arch = 0
    ring)
  mul_zero x := ext (mul_zero _) (by
    change x.cyc * 0 + x.arch * 0 + x.arch * 0 = 0
    ring)
  mul_assoc x y z := ext (mul_assoc _ _ _) (by
    change (x.cyc * y.cyc) * z.arch +
        (x.cyc * y.arch + x.arch * y.cyc + x.arch * y.arch) * z.cyc +
        (x.cyc * y.arch + x.arch * y.cyc + x.arch * y.arch) * z.arch =
      x.cyc * (y.cyc * z.arch + y.arch * z.cyc + y.arch * z.arch) + x.arch * (y.cyc * z.cyc) +
        x.arch * (y.cyc * z.arch + y.arch * z.cyc + y.arch * z.arch)
    ring)
  one := 1
  one_mul x := ext (one_mul _) (by
    change 1 * x.arch + 0 * x.cyc + 0 * x.arch = x.arch
    ring)
  mul_one x := ext (mul_one _) (by
    change x.cyc * 0 + x.arch * 1 + x.arch * 0 = x.arch
    ring)
  mul_comm x y := ext (mul_comm _ _) (by
    change x.cyc * y.arch + x.arch * y.cyc + x.arch * y.arch =
      y.cyc * x.arch + y.arch * x.cyc + y.arch * x.arch
    ring)

/-- Commutative `ℝ`-algebra structure on `BoundaryResidueAlgebra` via `r ↦ (r, 0)`. -/
instance instAlgebraReal : Algebra ℝ BoundaryResidueAlgebra where
  smul := (· • ·)
  algebraMap := {
    toFun r := ⟨r, 0⟩
    map_one' := rfl
    map_mul' r s := ext rfl (by
      change (0 : ℝ) = r * 0 + 0 * s + 0 * 0
      ring)
    map_zero' := rfl
    map_add' _ _ := ext rfl (add_zero 0).symm
  }
  commutes' _ _ := mul_comm _ _
  smul_def' r x := ext rfl (by
    change r * x.arch = r * x.arch + 0 * x.cyc + 0 * x.arch
    ring)

end BoundaryResidueAlgebra

/-- Closed Chern-form homomorphism `(z, α) ↦ z` on `BoundaryResidueAlgebra`. -/
def resChern : BoundaryResidueAlgebra →ₐ[ℝ] ℝ :=
  { toFun := BoundaryResidueAlgebra.cyc, map_one' := rfl, map_mul' := fun _ _ ↦ rfl,
    map_zero' := rfl, map_add' := fun _ _ ↦ rfl, commutes' := fun _ ↦ rfl }
/-- Open-stratum integral functional `α ↦ α` for the boundary residue model. -/
def resOpenInt : ℝ →ₗ[ℝ] ℝ := LinearMap.id
/-- Purely archimedean embedding `α ↦ (0, α)` into `BoundaryResidueAlgebra`. -/
def resArch : ℝ →ₗ[ℝ] BoundaryResidueAlgebra where
  toFun α := ⟨0, α⟩
  map_add' _ _ := BoundaryResidueAlgebra.ext (add_zero 0).symm rfl
  map_smul' r _ := BoundaryResidueAlgebra.ext (mul_zero r).symm rfl
/-- Arithmetic degree functional `(z, α) ↦ z + α` on `BoundaryResidueAlgebra`. -/
def resArithDeg : BoundaryResidueAlgebra →ₗ[ℝ] ℝ where
  toFun x := x.cyc + x.arch
  map_add' x y := by
    change (x.cyc + y.cyc) + (x.arch + y.arch) = (x.cyc + x.arch) + (y.cyc + y.arch)
    ring
  map_smul' r x := by
    change r * x.cyc + r * x.arch = r • (x.cyc + x.arch)
    rw [smul_eq_mul]
    ring
/-- Constant-metric shift class `(0, c)` in `BoundaryResidueAlgebra`. -/
def resConstMetric (c : ℝ) : BoundaryResidueAlgebra := constMetricLog resArch c

/-- Purely archimedean self-products in `BoundaryResidueAlgebra` satisfy
`resArch α * resArch β = resArch (α * β)` rather than vanishing. -/
@[scoped simp]
theorem resArch_mul_resArch (α β : ℝ) : resArch α * resArch β = resArch (α * β) :=
  BoundaryResidueAlgebra.ext (mul_zero 0) (by
    change 0 * β + α * 0 + α * β = α * β
    ring)

/-- The unit archimedean residue generator `ε = resArch 1` is a non-zero idempotent. -/
theorem resArch_one_idempotent : resArch 1 * resArch 1 = resArch 1 ∧ resArch 1 ≠ 0 := by
  refine ⟨by rw [resArch_mul_resArch, mul_one], fun h ↦ ?_⟩
  have h1 : (resArch 1).arch = (0 : BoundaryResidueAlgebra).arch :=
    congrArg BoundaryResidueAlgebra.arch h
  change (1 : ℝ) = 0 at h1
  norm_num at h1

/-- `BoundaryResidueAlgebra` does not satisfy `IsLogArithmeticChowRing`. -/
theorem not_isLogArithmeticChowRing_boundaryResidue :
    ¬ IsLogArithmeticChowRing resChern resOpenInt resArch resArithDeg := by
  intro h
  have hsq : resArch 1 * resArch 1 = 0 :=
    IsLogArithmeticChowRing.aLog_mul_aLog
      (chernLog := resChern) (openInt := resOpenInt) (arithDegLog := resArithDeg) 1 1
  exact resArch_one_idempotent.2 (resArch_one_idempotent.1.symm.trans hsq)

/-- Quadratic constant-metric shift anomaly: on `L = (z, 0) ∈ BoundaryResidueAlgebra`,
`logArithVol 2 (L + resConstMetric c)` exceeds the linear shift formula by `c ^ 2`. -/
theorem boundaryResidue_vol_quadratic_anomaly (z c : ℝ) :
    logArithVol resArithDeg 2 (⟨z, 0⟩ + resConstMetric c) =
      logArithVol resArithDeg 2 ⟨z, 0⟩ +
        2 * c * openComplexVol resChern resOpenInt 2 ⟨z, 0⟩ + c ^ 2 := by
  have hc : resConstMetric c = ⟨0, c⟩ := by
    rw [resConstMetric, constMetricLog, smul_eq_mul, mul_one]
    rfl
  have hsum : (⟨z, 0⟩ : BoundaryResidueAlgebra) + ⟨0, c⟩ = ⟨z, c⟩ :=
    BoundaryResidueAlgebra.ext (add_zero z) (zero_add c)
  have hsq_shift : (⟨z, c⟩ : BoundaryResidueAlgebra) ^ 2 = ⟨z ^ 2, 2 * c * z + c ^ 2⟩ := by
    rw [sq]
    exact BoundaryResidueAlgebra.ext (sq z).symm (by
      change z * c + c * z + c * c = 2 * c * z + c ^ 2
      ring)
  have hsq_pure : (⟨z, 0⟩ : BoundaryResidueAlgebra) ^ 2 = ⟨z ^ 2, 0⟩ := by
    rw [sq]
    exact BoundaryResidueAlgebra.ext (sq z).symm (by
      change z * 0 + 0 * z + 0 * 0 = 0
      ring)
  rw [hc, hsum, logArithVol, logArithVol, hsq_shift, hsq_pure, openComplexVol_succ, pow_one]
  change z ^ 2 + (2 * c * z + c ^ 2) = (z ^ 2 + 0) + 2 * c * z + c ^ 2
  ring

/-- Sharpness of archimedean square-zero nilpotence: for every `c ≠ 0` and `z : ℝ`, the
linear constant-metric volume shift formula fails in `BoundaryResidueAlgebra`. -/
theorem boundaryResidue_linear_shift_ne_of_ne_zero (z : ℝ) {c : ℝ} (hc : c ≠ 0) :
    logArithVol resArithDeg 2 (⟨z, 0⟩ + resConstMetric c) ≠
      logArithVol resArithDeg 2 ⟨z, 0⟩ +
        2 * c * openComplexVol resChern resOpenInt 2 ⟨z, 0⟩ := by
  rw [boundaryResidue_vol_quadratic_anomaly z c]
  have hpos : 0 < c ^ 2 := sq_pos_of_ne_zero hc
  linarith

/-- Ground Gillet–Soulé smooth surface `IsLogArithmeticChowRing` witness (`d = 1`). -/
theorem isLogArithmeticChowRing_smoothSurface :
    IsLogArithmeticChowRing (gsChernSm 1) (smoothInt 1) (gsASm 1) (gsArithDeg 1 (smoothInt 1)) :=
  isLogArithmeticChowRing_smooth 1 (smoothInt 1)
/-- Ground Burgos–Kramer–Kühn surface `IsLogArithmeticChowRing` witness (`d = 1, κ = 1`). -/
theorem isLogArithmeticChowRing_bkkSurface :
    IsLogArithmeticChowRing (bkkChernLog 1) (bkkOpenInt 1 1) (bkkALog 1)
      (bkkArithDeg 1 (smoothInt 1) 1 0) :=
  isLogArithmeticChowRing_bkk 1 (smoothInt 1) 1 0
/-- Ground cuspidal Poincaré element in `LogArithChowAlgebra`. -/
noncomputable def unitPoincareChowClass :
    LogArithChowAlgebra (AlgHom.id ℝ (PreLogLogFormAlg 1)) := poincareArchClass 1
/-- Ground Petersson modular surface element in `LogArithChowAlgebra`. -/
noncomputable def unitPeterssonChowClass :
    LogArithChowAlgebra (AlgHom.id ℝ (PreLogLogFormAlg 1)) := peterssonBundleClass 1 1
/-- Ground numerical equivalence witness on `BkkLogChowRing 1` (`κ = 1`). -/
theorem isLogNumericallyEquiv_bkkTradeOne :
    IsLogNumericallyEquiv (bkkArithDeg 1 (smoothInt 1) 1 0) (bkkALog 1 (cuspTradeForm 1)) 0 := by
  have := isLogArithmeticChowRing_bkk 1 (smoothInt 1) 1 0
  intro z
  rw [zero_mul, map_zero, mul_comm, arithDegLog_mul_aLog (bkkChernLog 1) (bkkOpenInt 1 1)
    (bkkALog 1) (bkkArithDeg 1 (smoothInt 1) 1 0)]
  exact bkkOpenInt_mul_cuspTradeForm 1 (bkkChernLog 1 z)
/-- Second ground numerical equivalence witness on `BkkLogChowRing 1` (`κ = 2`). -/
theorem isLogNumericallyEquiv_bkkTradeTwo :
    IsLogNumericallyEquiv (bkkArithDeg 1 (smoothInt 1) 2 0) (bkkALog 1 (cuspTradeForm 2)) 0 := by
  have := isLogArithmeticChowRing_bkk 1 (smoothInt 1) 2 0
  intro z
  rw [zero_mul, map_zero, mul_comm, arithDegLog_mul_aLog (bkkChernLog 1) (bkkOpenInt 1 2)
    (bkkALog 1) (bkkArithDeg 1 (smoothInt 1) 2 0)]
  exact bkkOpenInt_mul_cuspTradeForm 2 (bkkChernLog 1 z)
/-- Ground idempotent residue element in `BoundaryResidueAlgebra`. -/
def unitBoundaryResidueIdempotent : BoundaryResidueAlgebra := resArch 1
/-- Ground constant-metric shift element in `BoundaryResidueAlgebra`. -/
def twoBoundaryResidueShift : BoundaryResidueAlgebra := resConstMetric 2

end AlgebraicGeometry.Arakelov.ToroidalHeight.LogArithmeticChow

end
