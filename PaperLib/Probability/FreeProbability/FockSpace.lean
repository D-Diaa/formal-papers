module

public import TauCeti.Probability.FreeProbability.FreePoisson.Basic
public import TauCeti.Probability.FreeProbability.Semicircular.System

import Mathlib.Tactic.LinearCombination

/-!
# Full Fock Space Operators, Cuntz–Toeplitz Algebra, and Free Field Realizations

Voiculescu's operator model on the algebraic full Fock space `FreeAlgebra R ι` over a commutative
semiring or ring `R`, with word basis `FreeAlgebra.basisFreeMonoid R ι` and vacuum vector `1`.

## Main declarations

* `ProbabilityTheory.fockAugmentation`, `ProbabilityTheory.fockVacuumExpectation`:
  vacuum augmentation `FreeAlgebra R ι →ₐ[R] R` (`FreeAlgebra.lift R 0`) and normalized vacuum
  expectation `T ↦ fockAugmentation R ι (T 1)` on `Module.End R (FreeAlgebra R ι)`.
* `ProbabilityTheory.fockCreation`, `ProbabilityTheory.fockCoordCreation`,
  `ProbabilityTheory.fockAnnihilation`, `ProbabilityTheory.fockCoordAnnihilation`,
  `ProbabilityTheory.fockField`, `ProbabilityTheory.fockCoordField`,
  `ProbabilityTheory.fockFreePoisson`:
  left creation, annihilation, field, and gauge-Poisson operators on `FreeAlgebra R ι`.
* `ProbabilityTheory.fockAnnihilation_mul_fockCreation`, `ProbabilityTheory.fockVacuumProj`,
  `ProbabilityTheory.fockInner`:
  Cuntz–Toeplitz composition relations, idempotent vacuum projection `1 - ∑ i, ℓ_i * ℓ_i*`,
  symmetric diagonal word pairing, formal adjointness, and non-traciality witness.
* `ProbabilityTheory.fockPureOp`, `ProbabilityTheory.fockWickBlockWeight`,
  `ProbabilityTheory.fockVacuumExpectation_prod_fockPureOp`,
  `ProbabilityTheory.freeCumulant_fockPureOp`, `ProbabilityTheory.fockToeplitzSubalgebra`,
  `ProbabilityTheory.isFreelyIndependent_fockToeplitzSubalgebra`,
  `ProbabilityTheory.isSemicircularSystem_fockField`,
  `ProbabilityTheory.isFreePoisson_fockFreePoisson`,
  `ProbabilityTheory.isFreelyIndependentElements_fockFreePoisson`:
  Fock Wick pairing formula, free cumulants of pure operators, free independence of coordinate
  Toeplitz subalgebras `R⟨ℓ_i, ℓ_i*⟩`, semicircular systems, and free Poisson realizations.
-/

public section

open Finset Matrix PowerSeries TauCeti

namespace ProbabilityTheory

/-! ### Vacuum augmentation, creation, annihilation, field, and gauge-Poisson operators -/

section Semiring

variable {R ι : Type*} [CommSemiring R]

variable (R ι) in
/-- Vacuum augmentation `FreeAlgebra R ι →ₐ[R] R` sending each `FreeAlgebra.ι R i` to `0`. -/
def fockAugmentation : FreeAlgebra R ι →ₐ[R] R := FreeAlgebra.lift R 0

variable (R ι) in
/-- Definitional unfolding of `fockAugmentation`. -/
theorem fockAugmentation_def : fockAugmentation R ι = FreeAlgebra.lift R 0 := by
  rw [fockAugmentation]

/-- `fockAugmentation` sends the vacuum `1` to `1`. -/
@[simp, grind =] theorem fockAugmentation_one : fockAugmentation R ι 1 = 1 := map_one _

/-- `fockAugmentation` acts as the identity on scalar multiples of the vacuum. -/
@[grind =] theorem fockAugmentation_algebraMap (c : R) :
    fockAugmentation R ι (algebraMap R (FreeAlgebra R ι) c) = c := AlgHom.commutes _ c

/-- `fockAugmentation` annihilates every generator `FreeAlgebra.ι R i`. -/
@[simp, grind =] theorem fockAugmentation_ι (i : ι) :
    fockAugmentation R ι (FreeAlgebra.ι R i) = 0 := by
  rw [fockAugmentation]; exact FreeAlgebra.lift_ι_apply 0 i

/-- `fockAugmentation` evaluates to `1` on the empty word `1` and to `0` on every nonempty word. -/
theorem fockAugmentation_basisFreeMonoid [DecidableEq (FreeMonoid ι)] (w : FreeMonoid ι) :
    fockAugmentation R ι (FreeAlgebra.basisFreeMonoid R ι w) = if w = 1 then 1 else 0 := by
  rcases w with ⟨_ | ⟨i, l⟩⟩
  · simp [basisFreeMonoid_apply, FreeMonoid.ofList_nil]
  · rw [ite_eq_right (fun h ↦ by simpa using congrArg FreeMonoid.toList h),
      basisFreeMonoid_apply, FreeMonoid.toList_ofList, List.map_cons, List.prod_cons, map_mul,
      fockAugmentation_ι, zero_mul]

variable (R ι) in
/-- Normalized vacuum expectation `T ↦ ε(T(1))` on `Module.End R (FreeAlgebra R ι)`. -/
def fockVacuumExpectation : Module.End R (FreeAlgebra R ι) →ₗ[R] R where
  toFun T := fockAugmentation R ι (T 1)
  map_add' S T := by simp [map_add]
  map_smul' c T := by simp [map_smul]

/-- Evaluates `fockVacuumExpectation R ι T` as `fockAugmentation R ι (T 1)`. -/
@[simp, grind =] theorem fockVacuumExpectation_apply (T : Module.End R (FreeAlgebra R ι)) :
    fockVacuumExpectation R ι T = fockAugmentation R ι (T 1) := by
  rw [fockVacuumExpectation]; rfl

/-- The vacuum expectation of the identity endomorphism is `1`. -/
@[grind =] theorem fockVacuumExpectation_one :
    fockVacuumExpectation R ι (1 : Module.End R (FreeAlgebra R ι)) = 1 := by simp

/-- The vacuum expectation of a scalar endomorphism `algebraMap R _ c` is `c`. -/
@[grind =] theorem fockVacuumExpectation_algebraMap (c : R) :
    fockVacuumExpectation R ι (algebraMap R (Module.End R (FreeAlgebra R ι)) c) = c := by
  simp [Algebra.algebraMap_eq_smul_one]

/-- Left creation operator `ℓ(v)` (`v : ι →₀ R`) multiplying on the left by `∑ i, v i • ι i`. -/
noncomputable def fockCreation (v : ι →₀ R) : Module.End R (FreeAlgebra R ι) :=
  LinearMap.mulLeft R (v.sum fun i c ↦ c • FreeAlgebra.ι R i)

/-- Definitional unfolding of `fockCreation`. -/
theorem fockCreation_def (v : ι →₀ R) :
    fockCreation v = LinearMap.mulLeft R (v.sum fun i c ↦ c • FreeAlgebra.ι R i) := by
  rw [fockCreation]

/-- Evaluates `fockCreation v x` as `(v.sum fun i c ↦ c • FreeAlgebra.ι R i) * x`. -/
@[simp, grind =] theorem fockCreation_apply (v : ι →₀ R) (x : FreeAlgebra R ι) :
    fockCreation v x = (v.sum fun i c ↦ c • FreeAlgebra.ι R i) * x := by rw [fockCreation]; rfl

/-- Applying `fockCreation v` to the vacuum `1` produces `v.sum fun i c ↦ c • FreeAlgebra.ι R i`. -/
@[grind =] theorem fockCreation_apply_one (v : ι →₀ R) :
    fockCreation v 1 = v.sum fun i c ↦ c • FreeAlgebra.ι R i := by simp

/-- The creation operator for the zero vector `0 : ι →₀ R` is `0`. -/
@[simp, grind =] theorem fockCreation_zero : fockCreation (0 : ι →₀ R) = 0 := by ext; simp

/-- `fockAugmentation` annihilates every vector in the range of `fockCreation v`. -/
@[grind =] theorem fockAugmentation_fockCreation (v : ι →₀ R) (x : FreeAlgebra R ι) :
    fockAugmentation R ι (fockCreation v x) = 0 := by simp [Finsupp.sum, sum_mul, map_sum]

/-- Every left creation operator `fockCreation v` has zero vacuum expectation. -/
@[grind =] theorem fockVacuumExpectation_fockCreation (v : ι →₀ R) :
    fockVacuumExpectation R ι (fockCreation v) = 0 := by simp [Finsupp.sum, map_sum]

/-- Any product `fockCreation v * T` with a creation operator on the left has zero vacuum
expectation. -/
@[grind =] theorem fockVacuumExpectation_fockCreation_mul (v : ι →₀ R)
    (T : Module.End R (FreeAlgebra R ι)) : fockVacuumExpectation R ι (fockCreation v * T) = 0 := by
  rw [fockVacuumExpectation_apply, mul_apply_eq_comp, fockAugmentation_fockCreation]

variable (R) in
/-- Coordinate left creation operator `ℓ_i = ℓ(δ_i)` on `FreeAlgebra R ι`. -/
noncomputable def fockCoordCreation (i : ι) : Module.End R (FreeAlgebra R ι) :=
  fockCreation (Finsupp.single i 1)

/-- Definitional unfolding of `fockCoordCreation`. -/
theorem fockCoordCreation_def (i : ι) :
    fockCoordCreation R i = fockCreation (Finsupp.single i 1) := by rw [fockCoordCreation]

/-- Evaluates `fockCoordCreation R i x` as left multiplication by `FreeAlgebra.ι R i`. -/
@[simp, grind =] theorem fockCoordCreation_apply (i : ι) (x : FreeAlgebra R ι) :
    fockCoordCreation R i x = FreeAlgebra.ι R i * x := by simp [fockCoordCreation_def]

/-- Applying `fockCoordCreation R i` to the vacuum `1` yields `FreeAlgebra.ι R i`. -/
@[grind =] theorem fockCoordCreation_apply_one (i : ι) :
    fockCoordCreation R i 1 = FreeAlgebra.ι R i := by simp

/-- `fockCoordCreation R i` prepends letter `i` to a word basis vector `basisFreeMonoid R ι w`. -/
@[grind =] theorem fockCoordCreation_basisFreeMonoid (i : ι) (w : FreeMonoid ι) :
    fockCoordCreation R i (FreeAlgebra.basisFreeMonoid R ι w) =
      FreeAlgebra.basisFreeMonoid R ι (FreeMonoid.of i * w) := by simp [basisFreeMonoid_apply]

/-- Every coordinate creation operator `fockCoordCreation R i` has zero vacuum expectation. -/
@[grind =] theorem fockVacuumExpectation_fockCoordCreation (i : ι) :
    fockVacuumExpectation R ι (fockCoordCreation R i) = 0 := by simp [fockCoordCreation_def]

/-- Left annihilation operator `ℓ*(ξ)` sending `1 ↦ 0` and `e_{j w} ↦ ξ j • e_w`. -/
noncomputable def fockAnnihilation (ξ : ι → R) : Module.End R (FreeAlgebra R ι) :=
  (FreeAlgebra.basisFreeMonoid R ι).constr R fun w ↦
    match w.toList with
    | [] => 0
    | j :: l => ξ j • FreeAlgebra.basisFreeMonoid R ι (FreeMonoid.ofList l)

/-- Definitional unfolding of `fockAnnihilation`. -/
theorem fockAnnihilation_def (ξ : ι → R) :
    fockAnnihilation ξ = (FreeAlgebra.basisFreeMonoid R ι).constr R fun w ↦
      match w.toList with
      | [] => 0
      | j :: l => ξ j • FreeAlgebra.basisFreeMonoid R ι (FreeMonoid.ofList l) := by
  rw [fockAnnihilation]; rfl

/-- `fockAnnihilation ξ` annihilates the vacuum `1`. -/
@[simp, grind =] theorem fockAnnihilation_one (ξ : ι → R) : fockAnnihilation ξ 1 = 0 := by
  have h1 : (1 : FreeAlgebra R ι) = FreeAlgebra.basisFreeMonoid R ι 1 := by
    simp [basisFreeMonoid_apply]
  rw [h1, fockAnnihilation_def, Module.Basis.constr_basis]

/-- `fockAnnihilation ξ` strips the leading letter `j` from `basisFreeMonoid R ι (of j * w)` with
weight `ξ j`. -/
@[grind =] theorem fockAnnihilation_basisFreeMonoid_of_mul (ξ : ι → R) (j : ι)
    (w : FreeMonoid ι) :
    fockAnnihilation ξ (FreeAlgebra.basisFreeMonoid R ι (FreeMonoid.of j * w)) =
      ξ j • FreeAlgebra.basisFreeMonoid R ι w := by
  rw [fockAnnihilation_def, Module.Basis.constr_basis]; simp

/-- Action of `fockAnnihilation ξ` on a left-multiplied element `FreeAlgebra.ι R j * x`. -/
@[simp, grind =] theorem fockAnnihilation_ι_mul (ξ : ι → R) (j : ι) (x : FreeAlgebra R ι) :
    fockAnnihilation ξ (FreeAlgebra.ι R j * x) = ξ j • x := by
  suffices (fockAnnihilation ξ).comp (LinearMap.mulLeft R (FreeAlgebra.ι R j)) =
      ξ j • LinearMap.id from LinearMap.congr_fun this x
  refine (FreeAlgebra.basisFreeMonoid R ι).ext fun w ↦ ?_
  change fockAnnihilation ξ (FreeAlgebra.ι R j * FreeAlgebra.basisFreeMonoid R ι w) = _
  rw [show FreeAlgebra.ι R j * FreeAlgebra.basisFreeMonoid R ι w =
      FreeAlgebra.basisFreeMonoid R ι (FreeMonoid.of j * w) by simp [basisFreeMonoid_apply],
    fockAnnihilation_basisFreeMonoid_of_mul]
  rfl

/-- `fockAnnihilation ξ` maps `FreeAlgebra.ι R j` to the scalar `algebraMap R _ (ξ j)`. -/
@[simp, grind =] theorem fockAnnihilation_ι (ξ : ι → R) (j : ι) :
    fockAnnihilation ξ (FreeAlgebra.ι R j) = algebraMap R (FreeAlgebra R ι) (ξ j) := by
  simpa [Algebra.algebraMap_eq_smul_one] using fockAnnihilation_ι_mul ξ j 1

/-- `fockAnnihilation ξ` vanishes on scalar multiples of the vacuum. -/
@[simp, grind =] theorem fockAnnihilation_algebraMap (ξ : ι → R) (c : R) :
    fockAnnihilation ξ (algebraMap R (FreeAlgebra R ι) c) = 0 := by
  rw [Algebra.algebraMap_eq_smul_one, map_smul, fockAnnihilation_one, smul_zero]

/-- Every left annihilation operator `fockAnnihilation ξ` has zero vacuum expectation. -/
@[grind =] theorem fockVacuumExpectation_fockAnnihilation (ξ : ι → R) :
    fockVacuumExpectation R ι (fockAnnihilation ξ) = 0 := by simp

/-- Any product `T * fockAnnihilation ξ` with an annihilation operator on the right has zero vacuum
expectation. -/
@[grind =] theorem fockVacuumExpectation_mul_fockAnnihilation
    (T : Module.End R (FreeAlgebra R ι)) (ξ : ι → R) :
    fockVacuumExpectation R ι (T * fockAnnihilation ξ) = 0 := by simp [mul_apply_eq_comp]

variable (R) in
/-- Coordinate left annihilation operator `ℓ_i* = ℓ*(δ_i)` on `FreeAlgebra R ι`. -/
noncomputable def fockCoordAnnihilation [DecidableEq ι] (i : ι) : Module.End R (FreeAlgebra R ι) :=
  fockAnnihilation (Pi.single i 1)

/-- Definitional unfolding of `fockCoordAnnihilation`. -/
theorem fockCoordAnnihilation_def [DecidableEq ι] (i : ι) :
    fockCoordAnnihilation R i = fockAnnihilation (Pi.single i 1) := by rw [fockCoordAnnihilation]

/-- `fockCoordAnnihilation R i` annihilates the vacuum `1`. -/
@[simp, grind =] theorem fockCoordAnnihilation_one [DecidableEq ι] (i : ι) :
    fockCoordAnnihilation R (ι := ι) i 1 = 0 := by simp [fockCoordAnnihilation_def]

/-- `fockCoordAnnihilation R i` maps `FreeAlgebra.ι R j * x` to `x` if `j = i` and `0` otherwise. -/
@[simp, grind =] theorem fockCoordAnnihilation_ι_mul [DecidableEq ι] (i j : ι)
    (x : FreeAlgebra R ι) :
    fockCoordAnnihilation R i (FreeAlgebra.ι R j * x) = if j = i then x else 0 := by
  rw [fockCoordAnnihilation_def, fockAnnihilation_ι_mul]; by_cases hji : j = i <;> simp [hji]

/-- `fockCoordAnnihilation R i` maps `FreeAlgebra.ι R j` to `1` if `j = i` and `0` otherwise. -/
@[simp, grind =] theorem fockCoordAnnihilation_ι [DecidableEq ι] (i j : ι) :
    fockCoordAnnihilation R i (FreeAlgebra.ι R j) = if j = i then 1 else 0 := by
  simpa using fockCoordAnnihilation_ι_mul i j 1

/-- Fock field operator `s(ξ, v) = ℓ(v) + ℓ*(ξ)` on `FreeAlgebra R ι`. -/
noncomputable def fockField (ξ : ι → R) (v : ι →₀ R) : Module.End R (FreeAlgebra R ι) :=
  fockCreation v + fockAnnihilation ξ

/-- Definitional unfolding of `fockField`. -/
theorem fockField_def (ξ : ι → R) (v : ι →₀ R) :
    fockField ξ v = fockCreation v + fockAnnihilation ξ := by rw [fockField]

/-- Evaluates `fockField ξ v x` as `fockCreation v x + fockAnnihilation ξ x`. -/
@[simp, grind =] theorem fockField_apply (ξ : ι → R) (v : ι →₀ R) (x : FreeAlgebra R ι) :
    fockField ξ v x = fockCreation v x + fockAnnihilation ξ x := by
  rw [fockField_def, LinearMap.add_apply]

/-- Every Fock field operator `fockField ξ v` is centered (`fockVacuumExpectation = 0`). -/
@[grind =] theorem fockVacuumExpectation_fockField (ξ : ι → R) (v : ι →₀ R) :
    fockVacuumExpectation R ι (fockField ξ v) = 0 := by
  rw [fockField_def, map_add, fockVacuumExpectation_fockCreation,
    fockVacuumExpectation_fockAnnihilation, add_zero]

variable (R) in
/-- Coordinate Fock field operator `s_i = ℓ_i + ℓ_i*` on `FreeAlgebra R ι`. -/
noncomputable def fockCoordField [DecidableEq ι] (i : ι) : Module.End R (FreeAlgebra R ι) :=
  fockCoordCreation R i + fockCoordAnnihilation R i

/-- Definitional unfolding of `fockCoordField`. -/
theorem fockCoordField_def [DecidableEq ι] (i : ι) :
    fockCoordField R i = fockCoordCreation R i + fockCoordAnnihilation R i := by rw [fockCoordField]

/-- Evaluates `fockCoordField R i x` as `fockCoordCreation R i x + fockCoordAnnihilation R i x`. -/
@[simp, grind =] theorem fockCoordField_apply [DecidableEq ι] (i : ι) (x : FreeAlgebra R ι) :
    fockCoordField R i x = fockCoordCreation R i x + fockCoordAnnihilation R i x := by
  rw [fockCoordField_def, LinearMap.add_apply]

/-- Fock gauge-Poisson operator `P_i(r, c) = c • ((ℓ_i + 1) * (ℓ_i* + r • 1))` on mode `i`. -/
noncomputable def fockFreePoisson [DecidableEq ι] (r c : R) (i : ι) :
    Module.End R (FreeAlgebra R ι) :=
  c • ((fockCoordCreation R i + 1) * (fockCoordAnnihilation R i + r • 1))

/-- Definitional unfolding of `fockFreePoisson`. -/
theorem fockFreePoisson_def [DecidableEq ι] (r c : R) (i : ι) : fockFreePoisson r c i =
    c • ((fockCoordCreation R i + 1) * (fockCoordAnnihilation R i + r • 1)) := by
  rw [fockFreePoisson]

/-- Four-term expansion of `fockFreePoisson r c i`. -/
theorem fockFreePoisson_eq_smul_add [DecidableEq ι] (r c : R) (i : ι) :
    fockFreePoisson r c i =
      c • (fockCoordCreation R i * fockCoordAnnihilation R i + r • fockCoordCreation R i +
        fockCoordAnnihilation R i + r • 1) := by
  rw [fockFreePoisson_def]; congr 1
  rw [add_mul, one_mul, mul_add, mul_smul_comm, mul_one]; abel

/-! ### Cuntz–Toeplitz identities, vacuum projection, and diagonal word pairing -/

/-- Cuntz–Toeplitz composition law `ℓ*(ξ) ℓ(v) = (∑ i, ξ i * v i) • 1` on `FreeAlgebra R ι`. -/
@[simp, grind =] theorem fockAnnihilation_mul_fockCreation (ξ : ι → R) (v : ι →₀ R) :
    fockAnnihilation ξ * fockCreation v =
      (v.sum fun i c ↦ ξ i * c) • (1 : Module.End R (FreeAlgebra R ι)) := by
  ext x; rw [LinearMap.smul_apply, one_apply_eq_self, mul_apply_eq_comp, fockCreation_apply,
    Finsupp.sum, Finsupp.sum, sum_mul, map_sum, sum_smul]
  exact sum_congr rfl fun i _ ↦ by
    rw [smul_mul_assoc, map_smul, fockAnnihilation_ι_mul, smul_smul, mul_comm]

/-- Coordinate Cuntz–Toeplitz orthogonality `ℓ_i* ℓ_j = δ_{i, j} • 1`. -/
@[simp] theorem fockCoordAnnihilation_mul_fockCoordCreation [DecidableEq ι] (i j : ι) :
    fockCoordAnnihilation R i * fockCoordCreation R j =
      if i = j then (1 : Module.End R (FreeAlgebra R ι)) else 0 := by
  rw [fockCoordAnnihilation_def, fockCoordCreation_def, fockAnnihilation_mul_fockCreation]
  by_cases hij : i = j <;> simp [hij, eq_comm]

/-- Coordinate Cuntz–Toeplitz isometry relation `ℓ_i* ℓ_i = 1`. -/
theorem fockCoordAnnihilation_mul_fockCoordCreation_self [DecidableEq ι] (i : ι) :
    fockCoordAnnihilation R i * fockCoordCreation R i = 1 := by simp

variable (R ι) in
/-- Vacuum projection `P_vac(x) = ε(x) • 1` on `FreeAlgebra R ι`. -/
def fockVacuumProj : Module.End R (FreeAlgebra R ι) :=
  (Algebra.linearMap R (FreeAlgebra R ι)).comp (fockAugmentation R ι).toLinearMap

/-- Evaluates `fockVacuumProj R ι x` as the scalar embedding of `fockAugmentation R ι x`. -/
@[simp, grind =] theorem fockVacuumProj_apply (x : FreeAlgebra R ι) :
    fockVacuumProj R ι x = algebraMap R (FreeAlgebra R ι) (fockAugmentation R ι x) := by
  rw [fockVacuumProj]; rfl

/-- `fockVacuumProj` is idempotent. -/
theorem isIdempotentElem_fockVacuumProj : IsIdempotentElem (fockVacuumProj R ι) := by ext; simp

/-- `fockVacuumProj` annihilates the range of every left creation operator. -/
@[simp, grind =] theorem fockVacuumProj_mul_fockCreation (v : ι →₀ R) :
    fockVacuumProj R ι * fockCreation v = 0 := by
  ext x; rw [mul_apply_eq_comp, fockVacuumProj_apply, fockAugmentation_fockCreation, map_zero,
    LinearMap.zero_apply]

/-- Every left annihilation operator vanishes on the range of `fockVacuumProj`. -/
@[simp, grind =] theorem fockAnnihilation_mul_fockVacuumProj (ξ : ι → R) :
    fockAnnihilation ξ * fockVacuumProj R ι = 0 := by ext; simp

variable (R ι) in
/-- Symmetric `R`-bilinear diagonal word pairing `⟨∑ a_w e_w, ∑ b_w e_w⟩ = ∑_w a_w b_w`. -/
noncomputable def fockInner : FreeAlgebra R ι →ₗ[R] FreeAlgebra R ι →ₗ[R] R where
  toFun p :=
    { toFun := fun q ↦ ((FreeAlgebra.basisFreeMonoid R ι).repr p).sum fun w a ↦
        a * ((FreeAlgebra.basisFreeMonoid R ι).repr q) w
      map_add' := fun _ _ ↦ by
        simp only [map_add, Finsupp.coe_add, Pi.add_apply, mul_add]; exact Finsupp.sum_add
      map_smul' := fun _ _ ↦ by
        simp only [map_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
        rw [Finsupp.mul_sum]; exact Finsupp.sum_congr fun _ _ ↦ by ring }
  map_add' _ _ := LinearMap.ext fun _ ↦ by
    simp only [map_add, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply]
    exact Finsupp.sum_add_index' (fun _ ↦ zero_mul _) (fun _ _ _ ↦ add_mul _ _ _)
  map_smul' _ _ := LinearMap.ext fun _ ↦ by
    simp only [map_smul, LinearMap.coe_mk, AddHom.coe_mk, RingHom.id_apply,
      LinearMap.smul_apply, smul_eq_mul]
    rw [Finsupp.sum_smul_index' (fun _ ↦ zero_mul _), Finsupp.mul_sum]
    exact Finsupp.sum_congr fun _ _ ↦ by ring

/-- Definitional unfolding of `fockInner`. -/
theorem fockInner_def (x y : FreeAlgebra R ι) :
    fockInner R ι x y = ((FreeAlgebra.basisFreeMonoid R ι).repr x).sum fun w a ↦
      a * ((FreeAlgebra.basisFreeMonoid R ι).repr y) w := by rw [fockInner]; rfl

/-- Orthonormality of the word basis `FreeAlgebra.basisFreeMonoid R ι` under `fockInner`. -/
theorem fockInner_basisFreeMonoid [DecidableEq (FreeMonoid ι)] (u w : FreeMonoid ι) :
    fockInner R ι (FreeAlgebra.basisFreeMonoid R ι u) (FreeAlgebra.basisFreeMonoid R ι w) =
      if u = w then 1 else 0 := by
  rw [fockInner_def, Module.Basis.repr_self, Module.Basis.repr_self,
    Finsupp.sum_single_index (by simp), one_mul, Finsupp.single_apply]
  by_cases huw : u = w <;> simp [huw, eq_comm]

/-- Symmetry of the diagonal word pairing `fockInner`. -/
theorem fockInner_comm (x y : FreeAlgebra R ι) : fockInner R ι x y = fockInner R ι y x := by
  classical
  have h : fockInner R ι = (fockInner R ι).flip :=
    (FreeAlgebra.basisFreeMonoid R ι).ext fun u ↦ (FreeAlgebra.basisFreeMonoid R ι).ext fun w ↦ by
      rw [LinearMap.flip_apply, fockInner_basisFreeMonoid, fockInner_basisFreeMonoid]
      simp [eq_comm]
  exact LinearMap.congr_fun (LinearMap.congr_fun h x) y

/-- Formal adjointness of `fockCreation v` and `fockAnnihilation v` with respect to `fockInner`. -/
theorem fockInner_fockCreation_left (v : ι →₀ R) (x y : FreeAlgebra R ι) :
    fockInner R ι (fockCreation v x) y = fockInner R ι x (fockAnnihilation v y) := by
  classical
  suffices (fockInner R ι).comp (fockCreation v) = (fockInner R ι).compl₂ (fockAnnihilation v) from
    LinearMap.congr_fun (LinearMap.congr_fun this x) y
  refine (FreeAlgebra.basisFreeMonoid R ι).ext fun u ↦
    (FreeAlgebra.basisFreeMonoid R ι).ext fun w ↦ ?_
  change fockInner R ι (fockCreation v _) _ = fockInner R ι _ (fockAnnihilation v _)
  have hof (i : ι) : FreeAlgebra.ι R i * FreeAlgebra.basisFreeMonoid R ι u =
      FreeAlgebra.basisFreeMonoid R ι (FreeMonoid.of i * u) := by simp [basisFreeMonoid_apply]
  simp only [fockCreation_apply, Finsupp.sum, sum_mul, map_sum, smul_mul_assoc, map_smul,
    LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, hof, fockInner_basisFreeMonoid]
  rcases w with ⟨_ | ⟨j, l⟩⟩
  · rw [FreeMonoid.ofList_nil, show FreeAlgebra.basisFreeMonoid R ι 1 = 1 by
        simp [basisFreeMonoid_apply], fockAnnihilation_one, map_zero]
    simp [fun i : ι ↦ show FreeMonoid.of i * u ≠ 1 from fun h ↦ by
      simpa using congrArg FreeMonoid.toList h]
  · rw [FreeMonoid.ofList_cons, fockAnnihilation_basisFreeMonoid_of_mul, map_smul, smul_eq_mul,
      fockInner_basisFreeMonoid]
    simp_rw [show ∀ i : ι, FreeMonoid.of i * u = FreeMonoid.of j * FreeMonoid.ofList l ↔
      i = j ∧ u = FreeMonoid.ofList l by intro i; simp [FreeMonoid.ext_iff]]
    by_cases hj : j ∈ v.support
    · rw [sum_eq_single j (fun i _ hij ↦ by simp [hij]) (fun h ↦ absurd hj h)]; simp
    · rw [Finsupp.notMem_support_iff.1 hj, zero_mul, sum_eq_zero]
      exact fun i hi ↦ by simp [show i ≠ j from fun h ↦ hj (h ▸ hi)]

/-- `fockVacuumExpectation` recovers `fockInner` against the vacuum vector `1`. -/
theorem fockVacuumExpectation_eq_fockInner (T : Module.End R (FreeAlgebra R ι)) :
    fockVacuumExpectation R ι T = fockInner R ι 1 (T 1) := by
  classical
  suffices (fockAugmentation R ι).toLinearMap = fockInner R ι 1 from
    LinearMap.congr_fun this (T 1)
  refine (FreeAlgebra.basisFreeMonoid R ι).ext fun w ↦ ?_
  change fockAugmentation R ι _ = fockInner R ι 1 _
  rw [fockAugmentation_basisFreeMonoid,
    show (1 : FreeAlgebra R ι) = FreeAlgebra.basisFreeMonoid R ι 1 by simp [basisFreeMonoid_apply],
    fockInner_basisFreeMonoid]; simp [eq_comm]

/-- Non-traciality witness for `fockVacuumExpectation R ι` when `[Nonempty ι] [Nontrivial R]`. -/
theorem exists_fockVacuumExpectation_mul_ne_comm [Nonempty ι] [Nontrivial R] :
    ∃ S T : Module.End R (FreeAlgebra R ι),
      fockVacuumExpectation R ι (S * T) ≠ fockVacuumExpectation R ι (T * S) := by
  classical
  obtain ⟨i⟩ := ‹Nonempty ι›
  exact ⟨fockCoordAnnihilation R i, fockCoordCreation R i, by simp [fockCoordCreation_def]⟩

end Semiring

section VacuumProjRing

variable {R ι : Type*} [CommRing R] [Fintype ι] [DecidableEq ι]

/-- Over a finite mode set `ι`, `1 - ∑ i, ℓ_i ℓ_i*` equals `fockVacuumProj`. -/
theorem one_sub_sum_fockCoordCreation_mul_fockCoordAnnihilation :
    (1 : Module.End R (FreeAlgebra R ι)) -
        ∑ i : ι, fockCoordCreation R i * fockCoordAnnihilation R i = fockVacuumProj R ι := by
  classical
  refine (FreeAlgebra.basisFreeMonoid R ι).ext fun w ↦ ?_
  simp only [LinearMap.sub_apply, one_apply_eq_self, LinearMap.sum_apply,
    mul_apply_eq_comp, fockVacuumProj_apply, fockAugmentation_basisFreeMonoid]
  rcases w with ⟨_ | ⟨j, l⟩⟩
  · simp [FreeMonoid.ofList_nil]
  · rw [ite_eq_right (fun h ↦ by simpa using congrArg FreeMonoid.toList h), map_zero, sub_eq_zero,
      FreeMonoid.ofList_cons,
      show FreeAlgebra.basisFreeMonoid R ι (FreeMonoid.of j * FreeMonoid.ofList l) =
        FreeAlgebra.ι R j * FreeAlgebra.basisFreeMonoid R ι (FreeMonoid.ofList l) by
          simp [basisFreeMonoid_apply],
      sum_eq_single j (fun i _ hij ↦ by simp [hij.symm]) (fun hj ↦ absurd (mem_univ j) hj)]; simp

end VacuumProjRing

/-! ### Fock Wick theorem, coordinate Toeplitz freeness, and semicircular systems -/

section WickToeplitzSemicircular

variable {R ι κ : Type*} [CommRing R]

/-- Pure Fock creation (`ε a = false`) or annihilation (`ε a = true`) operator at position `a`. -/
noncomputable def fockPureOp {α : Type*} (ε : α → Bool) (ξ : α → ι → R) (v : α → ι →₀ R) (a : α) :
    Module.End R (FreeAlgebra R ι) :=
  if ε a then fockAnnihilation (ξ a) else fockCreation (v a)

/-- Definitional unfolding of `fockPureOp`. -/
theorem fockPureOp_def {α : Type*} (ε : α → Bool) (ξ : α → ι → R) (v : α → ι →₀ R) (a : α) :
    fockPureOp ε ξ v a = if ε a then fockAnnihilation (ξ a) else fockCreation (v a) := by
  rw [fockPureOp]

/-- When `ε a = true`, `fockPureOp ε ξ v a` reduces to `fockAnnihilation (ξ a)`. -/
@[simp, grind =] theorem fockPureOp_of_eq_true {α : Type*} {ε : α → Bool} (ξ : α → ι → R)
    (v : α → ι →₀ R) {a : α} (h : ε a = true) :
    fockPureOp ε ξ v a = fockAnnihilation (ξ a) := by rw [fockPureOp_def, ite_eq_left h]

/-- When `ε a = false`, `fockPureOp ε ξ v a` reduces to `fockCreation (v a)`. -/
@[simp, grind =] theorem fockPureOp_of_eq_false {α : Type*} {ε : α → Bool} (ξ : α → ι → R)
    (v : α → ι →₀ R) {a : α} (h : ε a = false) :
    fockPureOp ε ξ v a = fockCreation (v a) := by rw [fockPureOp_def, h]; rfl

/-- Directed two-element Wick block weight: `(v b).sum fun i c ↦ ξ a i * c` when `B = {a < b}` with
`ε a = true` and `ε b = false`, and `0` otherwise. -/
def fockWickBlockWeight {α : Type*} [LinearOrder α]
    (ε : α → Bool) (ξ : α → ι → R) (v : α → ι →₀ R) (B : Finset α) : R :=
  if h : #B = 2 then
    if ε (B.orderEmbOfFin h 0) = true ∧ ε (B.orderEmbOfFin h 1) = false then
      (v (B.orderEmbOfFin h 1)).sum fun i c ↦ ξ (B.orderEmbOfFin h 0) i * c else 0
  else 0

/-- Definitional unfolding of `fockWickBlockWeight`. -/
theorem fockWickBlockWeight_def {α : Type*} [LinearOrder α]
    (ε : α → Bool) (ξ : α → ι → R) (v : α → ι →₀ R) (B : Finset α) :
    fockWickBlockWeight ε ξ v B = if h : #B = 2 then
      if ε (B.orderEmbOfFin h 0) = true ∧ ε (B.orderEmbOfFin h 1) = false then
        (v (B.orderEmbOfFin h 1)).sum fun i c ↦ ξ (B.orderEmbOfFin h 0) i * c else 0
    else 0 := by rw [fockWickBlockWeight]

/-- `fockWickBlockWeight` vanishes on any block of cardinality different from `2`. -/
theorem fockWickBlockWeight_eq_zero_of_card_ne_two {α : Type*} [LinearOrder α]
    {B : Finset α} (hB : #B ≠ 2) (ε : α → Bool) (ξ : α → ι → R) (v : α → ι →₀ R) :
    fockWickBlockWeight ε ξ v B = 0 := by rw [fockWickBlockWeight_def, dite_eq_right hB]

/-- Evaluates `fockWickBlockWeight ε ξ v` on an ordered two-element block `{a, b}` with `a < b`. -/
@[simp] theorem fockWickBlockWeight_pair {α : Type*} [LinearOrder α] {a b : α} (hab : a < b)
    (ε : α → Bool) (ξ : α → ι → R) (v : α → ι →₀ R) :
    fockWickBlockWeight ε ξ v {a, b} =
      if ε a = true ∧ ε b = false then (v b).sum fun i c ↦ ξ a i * c else 0 := by
  have hcard : #({a, b} : Finset α) = 2 := card_pair hab.ne
  have h0 : ({a, b} : Finset α).orderEmbOfFin hcard 0 = a := by
    simpa [min_eq_left hab.le] using orderEmbOfFin_zero (s := ({a, b} : Finset α)) hcard (by omega)
  have h1 : ({a, b} : Finset α).orderEmbOfFin hcard 1 = b := by
    simpa [max_eq_right hab.le] using orderEmbOfFin_last (s := ({a, b} : Finset α)) hcard (by omega)
  rw [fockWickBlockWeight_def, dite_eq_left hcard, h0, h1]

private theorem exists_lt_pair_of_fockWickBlockWeight_ne_zero {α : Type*} [LinearOrder α]
    {B : Finset α} {ε : α → Bool} {ξ : α → ι → R} {v : α → ι →₀ R}
    (hw : fockWickBlockWeight ε ξ v B ≠ 0) :
    ∃ a b : α, a < b ∧ B = {a, b} ∧ ε a = true ∧ ε b = false := by
  by_cases hcard : #B = 2
  · obtain ⟨a, b, hab, rfl⟩ := card_eq_two.1 hcard
    rcases hab.lt_or_gt with hlt | hgt
    · rw [fockWickBlockWeight_pair hlt] at hw
      exact if hε : ε a = true ∧ ε b = false then ⟨a, b, hlt, rfl, hε.1, hε.2⟩
        else absurd (by simp [hε]) hw
    · rw [pair_comm, fockWickBlockWeight_pair hgt] at hw
      exact if hε : ε b = true ∧ ε a = false then ⟨b, a, hgt, pair_comm a b, hε.1, hε.2⟩
        else absurd (by simp [hε]) hw
  · exact absurd (fockWickBlockWeight_eq_zero_of_card_ne_two hcard ε ξ v) hw

private theorem parts_restrict_sdiff_of_mem_parts {α : Type*} [LinearOrder α]
    {s B : Finset α} {P : Finpartition s} (hB : B ∈ P.parts) :
    (P.restrict (sdiff_subset (t := B))).parts = P.parts.erase B := by
  have hCB {C : Finset α} (hC : C ∈ P.parts) (hCB : C ≠ B) : C ∩ (s \ B) = C :=
    inter_eq_left.2 fun x hx ↦ mem_sdiff.2
      ⟨P.le hC hx, fun hxB ↦ hCB (P.eq_of_mem_parts hC hB hx hxB)⟩
  ext C; simp only [Finpartition.parts_restrict, mem_erase, mem_image]
  refine ⟨fun ⟨hCne, D, hD, hDC⟩ ↦ ?_, fun ⟨hCB', hC⟩ ↦ ⟨P.ne_bot hC, C, hC, hCB hC hCB'⟩⟩
  obtain rfl | hDB := eq_or_ne D B
  · exact absurd (hDC ▸ by simp) hCne
  · rw [← hDC, hCB hD hDB]; exact ⟨hDB, hD⟩

private noncomputable def adjacentPairPartEquiv {α : Type*} [LinearOrder α]
    {s : Finset α} {i j : α} (hij : {i, j} ⊆ s)
    (hle : i < j) (hadj : ∀ z ∈ s, z ≤ i ∨ j ≤ z) :
    {π : NoncrossingPartition s // {i, j} ∈ π.1.parts} ≃ NoncrossingPartition (s \ {i, j}) where
  toFun π := ⟨π.1.1.restrict sdiff_subset, π.1.2.restrict sdiff_subset⟩
  invFun τ :=
    ⟨⟨τ.1.extend (insert_ne_empty i {j}) sdiff_disjoint (sdiff_union_of_subset hij),
        Finpartition.isNoncrossing_iff.2 fun B hB C hC a ha b hb c hc d hd hab hbc hcd ↦ by
          have hno : ∀ {x y z : α}, x ∈ ({i, j} : Finset α) → z ∈ ({i, j} : Finset α) →
              y ∈ s \ {i, j} → ¬ (x < y ∧ y < z) := by
            rintro x y z hx hz hy ⟨hxy, hyz⟩
            rcases by simpa using hx with rfl | rfl <;> rcases by simpa using hz with rfl | rfl
            exacts [lt_irrefl _ (hxy.trans hyz),
              (hadj y (sdiff_subset hy)).elim hxy.not_ge hyz.not_ge,
              lt_irrefl _ ((hle.trans hxy).trans hyz), lt_irrefl _ (hxy.trans hyz)]
          rw [Finpartition.extend_parts, mem_insert] at hB hC
          obtain rfl | hB := hB <;> obtain rfl | hC := hC
          exacts [rfl, (hno ha hc (τ.1.le hC hb) ⟨hab, hbc⟩).elim,
            (hno hb hd (τ.1.le hB hc) ⟨hbc, hcd⟩).elim,
            Finpartition.isNoncrossing_iff.1 τ.2 B hB C hC a ha b hb c hc d hd hab hbc hcd]⟩,
      mem_insert_self _ _⟩
  left_inv π := Subtype.ext <| Subtype.ext <| Finpartition.ext <| by
    rw [Finpartition.extend_parts, parts_restrict_sdiff_of_mem_parts π.2, insert_erase π.2]
  right_inv τ := Subtype.ext <| by simp

private theorem wick_pair_mem_parts_of_prod_ne_zero {α : Type*} [LinearOrder α]
    {s : Finset α} {r u : α}
    (hr : r ∈ s) (hu : u ∈ s) (hru : r < u) (hadj : ∀ z ∈ s, z ≤ r ∨ u ≤ z)
    {ε : α → Bool} {ξ : α → ι → R} {v : α → ι →₀ R}
    (hεr : ε r = true) (hεgt : ∀ z ∈ s, r < z → ε z = false)
    {π : NoncrossingPartition s}
    (hprod : ∏ B ∈ π.1.parts, fockWickBlockWeight ε ξ v B ≠ 0) :
    {r, u} ∈ π.1.parts := by
  have hBne (B : Finset α) (hB : B ∈ π.1.parts) : fockWickBlockWeight ε ξ v B ≠ 0 :=
    fun h0 ↦ hprod (prod_eq_zero hB h0)
  obtain ⟨a, b, hab, hpart_r, hεa, hεb⟩ :=
    exists_lt_pair_of_fockWickBlockWeight_ne_zero (hBne _ (π.1.part_mem.2 hr))
  obtain rfl : a = r := by
    rcases by simpa using (hpart_r ▸ π.1.mem_part_self.2 hr : r ∈ ({a, b} : Finset α)) with h | h
    exacts [h.symm, Bool.noConfusion (hεr.symm.trans (h ▸ hεb))]
  rcases ((hadj b (π.1.part_subset a (hpart_r ▸ by simp))).resolve_left hab.not_ge).eq_or_lt with
    rfl | hlt
  · exact hpart_r ▸ π.1.part_mem.2 hr
  · obtain ⟨c, d, hcd, hpart_u, hεc, _⟩ :=
      exists_lt_pair_of_fockWickBlockWeight_ne_zero (hBne _ (π.1.part_mem.2 hu))
    have hcs : c ∈ s := π.1.part_subset u (hpart_u ▸ by simp)
    have hcr : c ≤ a := le_of_not_gt fun hac ↦ Bool.noConfusion ((hεgt c hcs hac).symm.trans hεc)
    obtain rfl : d = u := by
      rcases by simpa using (hpart_u ▸ π.1.mem_part_self.2 hu : u ∈ ({c, d} : Finset α)) with h | h
      exacts [absurd (hru.trans_le (h ▸ hcr)) (lt_irrefl _), h.symm]
    have hpc : π.1.part c = π.1.part d := π.1.part_eq_of_mem (π.1.part_mem.2 hu) (hpart_u ▸ by simp)
    have hlt_cr : c < a := hcr.lt_of_ne fun hca ↦ by
      have hp_eq : ({a, b} : Finset α) = {c, d} := hpart_r.symm.trans ((hca ▸ hpc).trans hpart_u)
      rcases by simpa using (hca ▸ hp_eq ▸ by simp : b ∈ ({a, d} : Finset α)) with h | h
      exacts [hab.ne' h, hlt.ne' h]
    have hpa : π.1.part a = π.1.part b :=
      (π.1.part_eq_of_mem (π.1.part_mem.2 hr) (hpart_r ▸ by simp)).symm
    have ha_in_d : a ∈ ({c, d} : Finset α) := by
      rw [← hpart_u, ← hpc, π.2.part_eq_part hcs hr hpc hpa hlt_cr hru hlt]
      exact π.1.mem_part_self.2 hr
    rcases by simpa using ha_in_d with h | h
    exacts [(hlt_cr.ne' h).elim, (hru.ne h).elim]

/-- Fock Wick moment formula: the vacuum expectation of an ordered product of pure Fock operators
on `s` equals the sum over `NoncrossingPartition s` of the `fockWickBlockWeight` products. -/
theorem fockVacuumExpectation_prod_fockPureOp {α : Type*} [LinearOrder α] (s : Finset α)
    (ε : α → Bool) (ξ : α → ι → R) (v : α → ι →₀ R) :
    fockVacuumExpectation R ι ((s.sort.map (fockPureOp ε ξ v)).prod) =
      ∑ π : NoncrossingPartition s, ∏ B ∈ π.1.parts, fockWickBlockWeight ε ξ v B := by
  induction hn : #s using Nat.strong_induction_on generalizing s with | _ n ih =>
  obtain rfl | hs := s.eq_empty_or_nonempty
  · rw [sort_empty, List.map_nil, List.prod_nil, fockVacuumExpectation_one,
      Fintype.sum_unique, Finpartition.parts_eq_empty_iff.2 rfl, prod_empty]
  by_cases htrue : ({x ∈ s | ε x = true}).Nonempty
  · set r := ({x ∈ s | ε x = true}).max' htrue
    have hrs : r ∈ s := (mem_filter.1 (max'_mem _ htrue)).1
    have hεr : ε r = true := (mem_filter.1 (max'_mem _ htrue)).2
    have hεgt : ∀ z ∈ s, r < z → ε z = false := fun z hzs hrz ↦ by
      cases hεz : ε z; exacts [rfl, absurd (le_max' _ z (mem_filter.2 ⟨hzs, hεz⟩)) hrz.not_ge]
    by_cases hgt : ({z ∈ s | r < z}).Nonempty
    · set u := ({z ∈ s | r < z}).min' hgt
      have hus : u ∈ s := (mem_filter.1 (min'_mem _ hgt)).1
      have hru : r < u := (mem_filter.1 (min'_mem _ hgt)).2
      have hεu : ε u = false := hεgt u hus hru
      have hadj : ∀ z ∈ s, z ≤ r ∨ u ≤ z := fun z hzs ↦ (le_or_gt z r).imp id
        fun hrz ↦ min'_le _ z (mem_filter.2 ⟨hzs, hrz⟩)
      have hsub : {r, u} ⊆ s := insert_subset hrs (singleton_subset_iff.2 hus)
      set l := {z ∈ s | z < r}.sort; set m := {z ∈ s | u < z}.sort
      have hl : ∀ z ∈ l, z < r := fun z hz ↦ (mem_filter.1 ((mem_sort _).1 hz)).2
      have hm : ∀ z ∈ m, u < z := fun z hz ↦ (mem_filter.1 ((mem_sort _).1 hz)).2
      have hsort1 : s.sort = l ++ [r, u] ++ m := by
        refine (sortedLT_sort s).eq_of_mem_iff (List.sortedLT_append.2 ⟨List.sortedLT_append.2
          ⟨sortedLT_sort _, by simp [hru, List.sortedLT_nil], fun x hx y hy ↦ ?_⟩,
          sortedLT_sort _, fun x hx y hy ↦ ?_⟩) fun z ↦ ?_
        · rcases by simpa using hy with rfl | rfl; exacts [hl x hx, (hl x hx).trans hru]
        · rcases by simpa using hx with hx' | rfl | rfl
          exacts [((hl x hx').trans hru).trans (hm y hy), hru.trans (hm y hy), hm y hy]
        · simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, l, m, mem_sort,
            mem_filter]
          refine ⟨fun hz ↦ (hadj z hz).elim
            (fun hzr ↦ hzr.lt_or_eq.elim (fun h ↦ Or.inl (Or.inl ⟨hz, h⟩))
              (fun h ↦ Or.inl (Or.inr (Or.inl h))))
            (fun huz ↦ huz.eq_or_lt.elim (fun h ↦ Or.inl (Or.inr (Or.inr h.symm)))
              (fun h ↦ Or.inr ⟨hz, h⟩)), ?_⟩
          rintro ((⟨hz, -⟩ | rfl | rfl) | ⟨hz, -⟩); exacts [hz, hrs, hus, hz]
      have hsort2 : (s \ {r, u}).sort = l ++ m := by
        refine (sortedLT_sort _).eq_of_mem_iff (List.sortedLT_append.2 ⟨sortedLT_sort _,
          sortedLT_sort _, fun x hx y hy ↦ ((hl x hx).trans hru).trans (hm y hy)⟩) fun z ↦ ?_
        simp only [List.mem_append, l, m, mem_sort, mem_sdiff, mem_insert, mem_singleton,
          mem_filter]
        refine ⟨fun ⟨hz, hne⟩ ↦ ?_, ?_⟩
        · push Not at hne
          exact (hadj z hz).elim (fun h ↦ Or.inl ⟨hz, h.lt_of_ne hne.1⟩)
            (fun h ↦ Or.inr ⟨hz, h.lt_of_ne hne.2.symm⟩)
        · rintro (⟨hz, hlt⟩ | ⟨hz, hlt⟩)
          · exact ⟨hz, by rintro (rfl | rfl); exacts [lt_irrefl _ hlt, (hlt.trans hru).false]⟩
          · exact ⟨hz, by rintro (rfl | rfl); exacts [(hru.trans hlt).false, lt_irrefl _ hlt]⟩
      have hlhs : fockVacuumExpectation R ι ((s.sort.map (fockPureOp ε ξ v)).prod) =
          ((v u).sum fun i c ↦ ξ r i * c) *
            fockVacuumExpectation R ι (((s \ {r, u}).sort.map (fockPureOp ε ξ v)).prod) := by
        rw [hsort1, hsort2, List.map_append, List.map_append, List.map_append,
          List.prod_append, List.prod_append, List.prod_append]
        simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
          fockPureOp_of_eq_true _ _ hεr, fockPureOp_of_eq_false _ _ hεu,
          fockAnnihilation_mul_fockCreation, mul_smul_comm, smul_mul_assoc, map_smul, smul_eq_mul]
      rw [hlhs, ih _ (hn ▸ card_lt_card ⟨sdiff_subset, fun h ↦ by have := h hrs; simp at this⟩)
        _ rfl, ← sum_filter_add_sum_filter_not univ fun π : NoncrossingPartition s ↦
          {r, u} ∈ π.1.parts]
      have hzero : ∑ π ∈ univ.filter (fun π : NoncrossingPartition s ↦ {r, u} ∉ π.1.parts),
          ∏ B ∈ π.1.parts, fockWickBlockWeight ε ξ v B = 0 :=
        sum_eq_zero fun π hπ ↦ by_contra fun hne ↦
          (mem_filter.1 hπ).2 (wick_pair_mem_parts_of_prod_ne_zero hrs hus hru hadj hεr hεgt hne)
      have hsub_sum : ∑ π ∈ univ.filter (fun π : NoncrossingPartition s ↦ {r, u} ∈ π.1.parts),
          ∏ B ∈ π.1.parts, fockWickBlockWeight ε ξ v B =
          ∑ π : {π : NoncrossingPartition s // {r, u} ∈ π.1.parts},
            ∏ B ∈ π.1.1.parts, fockWickBlockWeight ε ξ v B :=
        sum_subtype _ (fun π ↦ by rw [mem_filter, and_iff_right (mem_univ π)]) _
      rw [hzero, add_zero, hsub_sum, mul_sum]
      refine Fintype.sum_equiv (adjacentPairPartEquiv hsub hru hadj).symm _ _ fun τ ↦ ?_
      set π := (adjacentPairPartEquiv hsub hru hadj).symm τ
      have hτ : τ = adjacentPairPartEquiv hsub hru hadj π := by simp [π]
      rw [hτ,
        show (adjacentPairPartEquiv hsub hru hadj π).1.parts = π.1.1.parts.erase {r, u}
        from parts_restrict_sdiff_of_mem_parts π.2, ← mul_prod_erase _ _ π.2,
        fockWickBlockWeight_pair hru]; simp [hεr, hεu]
    · have hrmax : ∀ z ∈ s, z ≤ r := fun z hzs ↦
        le_of_not_gt fun hrz ↦ hgt ⟨z, mem_filter.2 ⟨hzs, hrz⟩⟩
      have hsort_r : s.sort = (s.erase r).sort ++ [r] :=
        (sortedLT_sort s).eq_of_mem_iff
          (List.sortedLT_append.2 ⟨sortedLT_sort _, by simp [List.sortedLT_nil], fun x hx y hy ↦ by
            rw [List.mem_singleton.1 hy]; have hxe := (mem_sort _).1 hx
            exact (hrmax x (erase_subset _ _ hxe)).lt_of_ne (mem_erase.1 hxe).1⟩)
          fun z ↦ by by_cases hzr : z = r <;> simp [hzr, hrs]
      rw [hsort_r, List.map_append, List.prod_append, List.map_singleton, List.prod_singleton,
        fockPureOp_of_eq_true _ _ hεr, fockVacuumExpectation_mul_fockAnnihilation]
      refine (sum_eq_zero fun π _ ↦ by_contra fun hne ↦ ?_).symm
      obtain ⟨a, b, hab, hpart_r, _, hεb⟩ := exists_lt_pair_of_fockWickBlockWeight_ne_zero
        (fun h0 ↦ hne (prod_eq_zero (π.1.part_mem.2 hrs) h0))
      rcases by simpa using (hpart_r ▸ π.1.mem_part_self.2 hrs : r ∈ ({a, b} : Finset α)) with
        rfl | rfl
      exacts [hab.not_ge (hrmax b (π.1.part_subset r (hpart_r ▸ by simp))),
        Bool.noConfusion (hεr.symm.trans hεb)]
  · have hεfalse : ∀ x ∈ s, ε x = false := fun x hxs ↦ by
      cases hx : ε x; exacts [rfl, (htrue ⟨x, mem_filter.2 ⟨hxs, hx⟩⟩).elim]
    obtain ⟨m, hms⟩ := hs
    obtain ⟨a, l, hcons⟩ :=
      List.exists_cons_of_ne_nil (List.ne_nil_of_mem ((mem_sort (· ≤ ·)).2 hms))
    rw [hcons, List.map_cons, List.prod_cons,
      fockPureOp_of_eq_false _ _ (hεfalse a ((mem_sort (· ≤ ·)).1 (hcons ▸ List.mem_cons_self))),
      fockVacuumExpectation_fockCreation_mul]
    refine (sum_eq_zero fun π _ ↦ ?_).symm
    obtain ⟨B, hB⟩ := π.1.parts_nonempty (Finset.Nonempty.ne_empty ⟨m, hms⟩)
    refine prod_eq_zero hB (by_contra fun hne ↦ ?_)
    obtain ⟨x, _, _, hBx, hεx, -⟩ := exists_lt_pair_of_fockWickBlockWeight_ne_zero hne
    exact Bool.noConfusion ((hεfalse x (π.1.le hB (hBx ▸ by simp))).symm.trans hεx)

/-- Free cumulant of any nonempty tuple of pure Fock creation and annihilation operators: vanishes
for `#s ≠ 2` and equals `fockWickBlockWeight ε ξ v s` for `#s = 2`. -/
theorem freeCumulant_fockPureOp {α : Type*} [LinearOrder α] {s : Finset α} (hs : s.Nonempty)
    (ε : α → Bool) (ξ : α → ι → R) (v : α → ι →₀ R) :
    freeCumulant (fockVacuumExpectation R ι) (fockPureOp ε ξ v) s = fockWickBlockWeight ε ξ v s :=
  freeCumulant_eq_of_forall_apply_prod_eq_sum_prod (fockVacuumExpectation R ι) _ _
    (fun X _ _ ↦ fockVacuumExpectation_prod_fockPureOp X ε ξ v) hs

section Toeplitz

variable [DecidableEq ι]

variable (R) in
/-- Unital coordinate Toeplitz subalgebra `R⟨ℓ_i, ℓ_i*⟩ ⊆ Module.End R (FreeAlgebra R ι)`. -/
noncomputable def fockToeplitzSubalgebra (i : ι) : Subalgebra R (Module.End R (FreeAlgebra R ι)) :=
  Algebra.adjoin R {fockCoordCreation R i, fockCoordAnnihilation R i}

/-- Definitional unfolding of `fockToeplitzSubalgebra`. -/
theorem fockToeplitzSubalgebra_def (i : ι) : fockToeplitzSubalgebra R i =
    Algebra.adjoin R {fockCoordCreation R i, fockCoordAnnihilation R i} := by
  rw [fockToeplitzSubalgebra]

/-- Coordinate Toeplitz subalgebras `R⟨ℓ_i, ℓ_i*⟩` (`i : ι`) are freely independent. -/
theorem isFreelyIndependent_fockToeplitzSubalgebra :
    IsFreelyIndependent (fockVacuumExpectation R ι) (fockToeplitzSubalgebra R (ι := ι)) := by
  classical
  rw [funext fockToeplitzSubalgebra_def]
  refine isFreelyIndependent_adjoin_of_freeCumulant_eq_zero fockVacuumExpectation_one
    fun n a ℓ ha k k' hkk' ↦ ?_
  have : Nonempty (Fin n) := ⟨k⟩
  let ε : Fin n → Bool := fun j ↦ decide (a j ≠ fockCoordCreation R (ℓ j))
  have ha_eq : a = fockPureOp ε (fun j ↦ Pi.single (ℓ j) 1) (fun j ↦ Finsupp.single (ℓ j) 1) := by
    funext j
    rcases Set.mem_insert_iff.1 (ha j) with hj | hj
    · rw [fockPureOp_of_eq_false (ε := ε) _ _ (decide_eq_false (not_not.2 hj)),
        hj, fockCoordCreation_def]
    · have hj' : a j = fockCoordAnnihilation R (ℓ j) := Set.mem_singleton_iff.1 hj
      by_cases hne : a j = fockCoordCreation R (ℓ j)
      · rw [fockPureOp_of_eq_false (ε := ε) _ _ (decide_eq_false (not_not.2 hne)), hne,
          fockCoordCreation_def]
      · rw [fockPureOp_of_eq_true (ε := ε) _ _ (decide_eq_true hne), hj', fockCoordAnnihilation_def]
  rw [ha_eq, freeCumulant_fockPureOp univ_nonempty]
  rcases eq_or_ne n 2 with rfl | hn2
  · have h01 : ℓ 0 ≠ ℓ 1 := fun h01 ↦ hkk' (by fin_cases k <;> fin_cases k' <;> simp [h01])
    rw [show (univ : Finset (Fin 2)) = {0, 1} by decide,
      fockWickBlockWeight_pair (by decide : (0 : Fin 2) < 1)]
    split_ifs with hε
    · change (Finsupp.single (ℓ 1) (1 : R)).sum
        (fun m c ↦ Pi.single (M := fun _ ↦ R) (ℓ 0) 1 m * c) = 0; simp [h01.symm]
    · rfl
  · exact fockWickBlockWeight_eq_zero_of_card_ne_two (by simpa using hn2) _ _ _

end Toeplitz

/-- Any family of Fock field operators `s(ξ_k, v_k)` (`k : κ`) forms a semicircular system with
covariance matrix `C_{k, m} = ∑ i, ξ_k(i) * (v_m)_i`. -/
theorem isSemicircularSystem_fockField (ξ : κ → ι → R) (v : κ → ι →₀ R) :
    IsSemicircularSystem (fockVacuumExpectation R ι) (fun k ↦ fockField (ξ k) (v k))
      (Matrix.of fun k m ↦ (v m).sum fun i c ↦ ξ k i * c) := by
  have hexpand {n : ℕ} (w : Fin n → κ) :
      freeCumulant (fockVacuumExpectation R ι) ((fun k ↦ fockField (ξ k) (v k)) ∘ w) univ =
      ∑ ε : Fin n → Bool, freeCumulant (fockVacuumExpectation R ι)
        (fockPureOp ε (fun j ↦ ξ (w j)) (fun j ↦ v (w j))) univ := by
    have hfun : ((fun k ↦ fockField (ξ k) (v k)) ∘ w) = fun j : Fin n ↦ ∑ b : Bool,
        fockPureOp (fun _ ↦ b) (fun m ↦ ξ (w m)) (fun m ↦ v (w m)) j := by
      funext j; simp [Function.comp_apply, fockField_def, fockPureOp_def, add_comm]
    rw [hfun, ← freeCumulantMultilinear_apply, MultilinearMap.map_sum]
    exact sum_congr rfl fun ε _ ↦ freeCumulantMultilinear_apply _ _
  refine ⟨fockVacuumExpectation_one, fun w ↦ ?_, fun {n} hn₀ hn₂ w ↦ ?_⟩
  · have hterm (ε : Fin 2 → Bool) :
        freeCumulant (fockVacuumExpectation R ι)
          (fockPureOp ε (fun j ↦ ξ (w j)) (fun j ↦ v (w j))) univ =
        if ε 0 = true ∧ ε 1 = false then (v (w 1)).sum fun i c ↦ ξ (w 0) i * c else 0 := by
      rw [freeCumulant_fockPureOp univ_nonempty, show (univ : Finset (Fin 2)) = {0, 1} by decide,
        fockWickBlockWeight_pair (by decide : (0 : Fin 2) < 1)]
    change _ = (v (w 1)).sum fun i c ↦ ξ (w 0) i * c
    rw [hexpand w]; simp_rw [hterm]
    rw [sum_eq_single (fun j : Fin 2 ↦ j == 0) (fun ε _ hε ↦ ite_eq_right fun ⟨h0, h1⟩ ↦
        hε (by funext j; fin_cases j <;> simp [h0, h1])) (fun h ↦ absurd (mem_univ _) h),
      ite_eq_left (by decide : ((0 : Fin 2) == 0) = true ∧ ((1 : Fin 2) == 0) = false)]
  · have : Nonempty (Fin n) := ⟨⟨0, Nat.pos_of_ne_zero hn₀⟩⟩
    rw [hexpand w]; exact sum_eq_zero fun ε _ ↦ by
      rw [freeCumulant_fockPureOp univ_nonempty,
        fockWickBlockWeight_eq_zero_of_card_ne_two (by simpa using hn₂)]

/-- `fockField ξ v` is semicircular of variance `v.sum fun i c ↦ ξ i * c`. -/
theorem isSemicircular_fockField (ξ : ι → R) (v : ι →₀ R) :
    IsSemicircular (fockVacuumExpectation R ι) (fockField ξ v) (v.sum fun i c ↦ ξ i * c) :=
  (isSemicircularSystem_fockField (fun _ : Unit ↦ ξ) (fun _ : Unit ↦ v)).isSemicircular ()

/-- Every `n × n` matrix `C` over `R` is realized as the covariance of a Fock semicircular system
on `FreeAlgebra R (Fin n)`. -/
theorem exists_fock_isSemicircularSystem {n : ℕ} (C : Matrix (Fin n) (Fin n) R) :
    ∃ s : Fin n → Module.End R (FreeAlgebra R (Fin n)),
      IsSemicircularSystem (fockVacuumExpectation R (Fin n)) s C := by
  refine ⟨fun k ↦ fockField (fun i ↦ C k i) (Finsupp.single k 1), ?_⟩
  have h := isSemicircularSystem_fockField (R := R) (ι := Fin n) (κ := Fin n)
    (fun k i ↦ C k i) (fun m ↦ Finsupp.single m 1)
  rwa [show (Matrix.of fun k m : Fin n ↦
    (Finsupp.single m (1 : R)).sum fun i c ↦ C k i * c) = C by ext; simp] at h

/-- Each coordinate Fock field operator `fockCoordField R i` is semicircular of variance `1`. -/
theorem isSemicircular_fockCoordField [DecidableEq ι] (i : ι) :
    IsSemicircular (fockVacuumExpectation R ι) (fockCoordField R i) 1 := by
  rw [fockCoordField_def, fockCoordCreation_def, fockCoordAnnihilation_def, ← fockField_def]
  simpa using isSemicircular_fockField (R := R) (Pi.single i 1) (Finsupp.single i 1)

/-- Coordinate Fock field operators `(fockCoordField R i)_{i : ι}` are freely independent. -/
theorem isFreelyIndependentElements_fockCoordField [DecidableEq ι] :
    IsFreelyIndependentElements (fockVacuumExpectation R ι) (fockCoordField R (ι := ι)) := by
  rw [isFreelyIndependentElements_iff]; refine isFreelyIndependent_fockToeplitzSubalgebra.mono
    fun i ↦ Algebra.adjoin_le <| Set.singleton_subset_iff.2 ?_
  rw [fockCoordField_def, fockToeplitzSubalgebra_def]
  exact add_mem (Algebra.subset_adjoin (by simp)) (Algebra.subset_adjoin (by simp))

/-- For distinct modes `i ≠ j`, the two-mode circular pair `(ℓ_i + ℓ_j*, ℓ_i* + ℓ_j)` is a
semicircular system with covariance `Matrix.of fun a b : Fin 2 ↦ if a = b then 0 else 1`. -/
theorem isSemicircularSystem_twoModeCircularPair [DecidableEq ι] {i j : ι} (hij : i ≠ j) :
    IsSemicircularSystem (fockVacuumExpectation R ι)
      ![fockCoordCreation R i + fockCoordAnnihilation R j,
        fockCoordAnnihilation R i + fockCoordCreation R j]
      (Matrix.of fun a b : Fin 2 ↦ if a = b then 0 else 1) := by
  let ξ : Fin 2 → ι → R := ![Pi.single j 1, Pi.single i 1]
  let v : Fin 2 → ι →₀ R := ![Finsupp.single i 1, Finsupp.single j 1]
  have hpair : (![fockCoordCreation R i + fockCoordAnnihilation R j,
      fockCoordAnnihilation R i + fockCoordCreation R j] :
        Fin 2 → Module.End R (FreeAlgebra R ι)) = fun k ↦ fockField (ξ k) (v k) := by
    funext k; fin_cases k <;>
      simp [ξ, v, fockField_def, fockCoordCreation_def, fockCoordAnnihilation_def, add_comm]
  have hcov : (Matrix.of fun a b : Fin 2 ↦ (v b).sum fun m c ↦ ξ a m * c) =
      Matrix.of fun a b : Fin 2 ↦ if a = b then 0 else 1 := by
    ext a b; fin_cases a <;> fin_cases b <;> simp [ξ, v, hij, hij.symm]
  rw [hpair, ← hcov]; exact isSemicircularSystem_fockField ξ v

end WickToeplitzSemicircular

/-! ### Fock realization of free Poisson elements -/

section FreePoisson

variable {R ι : Type*} [CommRing R] [DecidableEq ι]

private noncomputable def fockNarayanaSeries (r : R) : R⟦X⟧ :=
  PowerSeries.mk fun n ↦ ∑ P : NoncrossingPartition (univ : Finset (Fin n)), r ^ #P.1.parts

private theorem fockShiftedSeries_eq (r : R) :
    fockNarayanaSeries r - 1 =
      X * (C r + (fockNarayanaSeries r - 1)) * (1 + (fockNarayanaSeries r - 1)) := by
  let K : R⟦X⟧ := PowerSeries.mk fun k ↦ if k = 0 then 1 else r
  have hKM : K.subst (X * fockNarayanaSeries r) = fockNarayanaSeries r := by
    refine NoncrossingPartition.subst_eq_of_forall_sum_prod_coeff_eq (α := ℕ) (by simp [K])
      fun s ↦ ?_
    rw [fockNarayanaSeries, coeff_mk]
    have hK (P : NoncrossingPartition s) : ∏ B ∈ P.1.parts, coeff #B K = r ^ #P.1.parts := by
      have hB_eq : ∀ B ∈ P.1.parts, coeff #B K = r := fun B hB ↦ by
        simp [K, (P.1.nonempty_of_mem_parts hB).card_pos.ne']
      rw [prod_congr rfl hB_eq, prod_const]
    simpa only [hK] using NoncrossingPartition.sum_comp_card_parts_eq_of_card_eq
      (t := (univ : Finset (Fin #s))) (by simp) (fun k ↦ r ^ k)
  have hK_id : (1 - X) * K = 1 + (r • 1 - 1) * X := by
    ext (_ | _ | n) <;> simp [K, sub_mul, coeff_one, coeff_X]
  have hsub : HasSubst (X * fockNarayanaSeries r) :=
    .of_constantCoeff_zero (by simp [← constantCoeff_eq])
  have hC1 : (1 : R⟦X⟧).subst (X * fockNarayanaSeries r) = 1 := by
    simpa using PowerSeries.subst_C (S := R) (a := X * fockNarayanaSeries r) (1 : R)
  have h1 := congrArg (fun f : R⟦X⟧ ↦ f.subst (X * fockNarayanaSeries r)) hK_id
  rw [subst_mul hsub, subst_sub hsub, subst_add hsub, subst_mul hsub, subst_sub hsub,
    subst_smul hsub, subst_X hsub, hC1, hKM, Algebra.smul_def, ← C_eq_algebraMap] at h1
  linear_combination h1

private theorem fockFreePoisson_one_pow_apply_vacuum (r : R) (i : ι) :
    ∀ n : ℕ, (fockFreePoisson r 1 i ^ n) 1 =
      ∑ m ∈ range (n + 1),
        coeff n ((fockNarayanaSeries r - 1) ^ m * fockNarayanaSeries r) • FreeAlgebra.ι R i ^ m
  | 0 => by
    rw [zero_add, sum_range_one, pow_zero, pow_zero, pow_zero, one_mul, one_apply_eq_self,
      fockNarayanaSeries, coeff_mk, Fintype.sum_unique,
      Finpartition.parts_eq_empty_iff.2 (by simp), card_empty, pow_zero, one_smul]
  | n + 1 => by
    let g (k m : ℕ) : R := coeff k ((fockNarayanaSeries r - 1) ^ m * fockNarayanaSeries r)
    have hg0 (m : ℕ) : g 0 (m + 1) = 0 := by
      have h0 : constantCoeff (fockNarayanaSeries r) = 1 := by
        rw [← coeff_zero_eq_constantCoeff_apply, fockNarayanaSeries, coeff_mk, Fintype.sum_unique,
          Finpartition.parts_eq_empty_iff.2 (by simp), card_empty, pow_zero]
      simp [g, pow_succ', mul_assoc, h0]
    have hg_rec (k m : ℕ) : g (k + 1) (m + 1) =
        (1 + r) * g k (m + 1) + r * g k m + g k (m + 2) := by
      have hA : (fockNarayanaSeries r - 1) ^ (m + 1) * fockNarayanaSeries r =
          X * ((1 + r) • ((fockNarayanaSeries r - 1) ^ (m + 1) * fockNarayanaSeries r) +
            r • ((fockNarayanaSeries r - 1) ^ m * fockNarayanaSeries r) +
            (fockNarayanaSeries r - 1) ^ (m + 2) * fockNarayanaSeries r) := by
        simp only [Algebra.smul_def, map_add, map_one, ← C_eq_algebraMap]
        linear_combination (fockNarayanaSeries r - 1) ^ m * fockNarayanaSeries r *
          fockShiftedSeries_eq r
      simpa [g, map_add, coeff_succ_X_mul, smul_eq_mul, add_assoc]
        using congrArg (coeff (k + 1)) hA
    have hgt (k : ℕ) : ∀ m : ℕ, k < m → g k m = 0 := by
      induction k with
      | zero => rintro (_ | m) hk; exacts [(lt_irrefl _ hk).elim, hg0 m]
      | succ k ih =>
        rintro (_ | m) hk
        · exact (Nat.not_lt_zero _ hk).elim
        · rw [hg_rec, ih (m + 1) (by omega), ih m (by omega), ih (m + 2) (by omega)]; ring
    have hg_zero : g (n + 1) 0 = r * g n 0 + g n 1 := by
      have hA : fockNarayanaSeries r =
          1 + X * (C r * fockNarayanaSeries r +
            (fockNarayanaSeries r - 1) ^ 1 * fockNarayanaSeries r) := by
        linear_combination fockShiftedSeries_eq r
      simpa [g, pow_zero, one_mul, pow_one, map_add, coeff_one, coeff_succ_X_mul, coeff_C_mul]
        using congrArg (coeff (n + 1)) hA
    have hop_zero : fockFreePoisson r 1 i 1 =
        r • (1 : FreeAlgebra R ι) + r • FreeAlgebra.ι R i := by
      simp [fockFreePoisson_def, mul_apply_eq_comp, add_comm]
    have hop_succ (k : ℕ) : fockFreePoisson r 1 i (FreeAlgebra.ι R i ^ (k + 1)) =
        FreeAlgebra.ι R i ^ k + (1 + r) • FreeAlgebra.ι R i ^ (k + 1) +
          r • FreeAlgebra.ι R i ^ (k + 2) := by
      rw [fockFreePoisson_def, one_smul, mul_apply_eq_comp]
      rw [show (fockCoordAnnihilation R i + r • 1) (FreeAlgebra.ι R i ^ (k + 1)) =
          FreeAlgebra.ι R i ^ k + r • FreeAlgebra.ι R i ^ (k + 1) by
            rw [LinearMap.add_apply, LinearMap.smul_apply, one_apply_eq_self, pow_succ',
              fockCoordAnnihilation_ι_mul, ite_eq_left rfl, ← pow_succ'],
        map_add, map_smul, LinearMap.add_apply, LinearMap.add_apply, one_apply_eq_self,
        one_apply_eq_self, fockCoordCreation_apply, fockCoordCreation_apply,
        ← pow_succ', ← pow_succ', smul_add, add_smul, one_smul]; abel
    change (fockFreePoisson r 1 i ^ (n + 1)) 1 =
      ∑ m ∈ range (n + 2), g (n + 1) m • FreeAlgebra.ι R i ^ m
    rw [pow_succ', mul_apply_eq_comp, fockFreePoisson_one_pow_apply_vacuum r i n]
    change fockFreePoisson r 1 i (∑ m ∈ range (n + 1), g n m • FreeAlgebra.ι R i ^ m) = _
    rw [show (∑ m ∈ range (n + 1), g n m • FreeAlgebra.ι R i ^ m) =
        ∑ m ∈ range (n + 2), g n m • FreeAlgebra.ι R i ^ m by
          rw [sum_range_succ _ (n + 1), hgt n (n + 1) (by omega), zero_smul, add_zero],
      map_sum, sum_range_succ' _ (n + 1), pow_zero, map_smul, hop_zero, smul_add, smul_smul,
      smul_smul]
    have hn1 := hgt n (n + 1) (by omega); have hn2 := hgt n (n + 2) (by omega)
    simp_rw [map_smul, hop_succ, smul_add, smul_smul, mul_comm (g n _), sum_add_distrib]
    conv_rhs => rw [sum_range_succ' _ (n + 1), pow_zero, hg_zero, add_smul]
    have hsplit1 : ∑ k ∈ range (n + 1), g n (k + 1) • FreeAlgebra.ι R i ^ k =
        g n 1 • 1 + ∑ k ∈ range (n + 1), g n (k + 2) • FreeAlgebra.ι R i ^ (k + 1) := by
      rw [sum_range_succ' _ n, pow_zero, sum_range_succ _ n, hn2, zero_smul, add_zero, add_comm]
    have hsplit3 : (g n 0 * r) • FreeAlgebra.ι R i +
        ∑ k ∈ range (n + 1), (r * g n (k + 1)) • FreeAlgebra.ι R i ^ (k + 2) =
        ∑ k ∈ range (n + 1), (r * g n k) • FreeAlgebra.ι R i ^ (k + 1) := by
      conv_rhs => rw [sum_range_succ' _ n, zero_add, pow_one]
      rw [sum_range_succ _ n, hn1, mul_zero, zero_smul, add_zero, mul_comm (g n 0) r, add_comm]
    simp_rw [hg_rec, add_smul, sum_add_distrib]
    rw [hsplit1, ← hsplit3, mul_comm (g n 0) r]; abel

/-- `fockFreePoisson r c i` is free Poisson of rate `r` and jump size `c`. -/
theorem isFreePoisson_fockFreePoisson (i : ι) (r c : R) :
    IsFreePoisson (fockVacuumExpectation R ι) (fockFreePoisson r c i) r c := by
  have hone : IsFreePoisson (fockVacuumExpectation R ι) (fockFreePoisson r 1 i) r 1 := ⟨fun n ↦ by
    rw [one_pow, one_mul, fockVacuumExpectation_apply, fockFreePoisson_one_pow_apply_vacuum,
      map_sum, sum_range_succ' _ n]
    have hzero : ∑ k ∈ range n, fockAugmentation R ι
        (coeff n ((fockNarayanaSeries r - 1) ^ (k + 1) * fockNarayanaSeries r) •
          FreeAlgebra.ι R i ^ (k + 1)) = 0 :=
      sum_eq_zero fun k _ ↦ by
        rw [AlgHom.map_smul_of_tower, pow_succ' (FreeAlgebra.ι R i),
          map_mul (fockAugmentation R ι), fockAugmentation_ι, zero_mul, smul_zero]
    rw [hzero, zero_add, pow_zero, pow_zero, one_mul, AlgHom.map_smul_of_tower,
      fockAugmentation_one, smul_eq_mul, mul_one, fockNarayanaSeries, coeff_mk]⟩
  simpa only [show c • fockFreePoisson r 1 i = fockFreePoisson r c i by simp [fockFreePoisson_def],
    mul_one] using hone.smul c

/-- Across modes `i : ι`, `fockFreePoisson (r i) (c i) i` are freely independent. -/
theorem isFreelyIndependentElements_fockFreePoisson (r c : ι → R) :
    IsFreelyIndependentElements (fockVacuumExpectation R ι)
      fun i ↦ fockFreePoisson (r i) (c i) i := by
  rw [isFreelyIndependentElements_iff]; refine isFreelyIndependent_fockToeplitzSubalgebra.mono
    fun i ↦ Algebra.adjoin_le <| Set.singleton_subset_iff.2 ?_
  rw [fockFreePoisson_def, fockToeplitzSubalgebra_def]
  exact Subalgebra.smul_mem _
    (mul_mem (add_mem (Algebra.subset_adjoin (by simp)) (one_mem _))
      (add_mem (Algebra.subset_adjoin (by simp)) (Subalgebra.smul_mem _ (one_mem _) (r i)))) (c i)

end FreePoisson

end ProbabilityTheory
