module

public import PaperLib.LinearAlgebra.LinearMap.CommutingSquare
public import PaperLib.LinearAlgebra.FreeModule.ModuleWithEndo.Graded
public import Mathlib.LinearAlgebra.Trace

import TauCeti.LinearAlgebra.Trace.Exact
import TauCeti.LinearAlgebra.Trace.Pi

/-!
# Alternating Lefschetz Traces and Graded Euler–Poincaré Characteristics

This module formalizes alternating Lefschetz traces and graded Euler–Poincaré characteristics on
bounded graded module families `H : Fin n → Type*` and on bounded-support $\mathbb{Z}$-graded
modules with endomorphism (`GradedModuleWithEndo R`), modeling bounded degreewise endomorphisms
directly as elements of the dependent product algebra `∀ i : Fin n, H i →ₗ[R] H i`:
1. The $R$-linear functional `LinearMap.lefschetzTrace` on `∀ i : Fin n, H i →ₗ[R] H i`,
   scalar-power homogeneity (`LinearMap.lefschetzTrace_smul_pow`), the finite-free graded
   Euler–Poincaré characteristic `LinearMap.gradedEulerChar`, specialization at `1`, `id`, and
   zeroth powers (`LinearMap.lefschetzTrace_one`, `LinearMap.lefschetzTrace_id`,
   `LinearMap.lefschetzTrace_pow_zero`), and invariance under degreewise linear equivalences
   (`LinearMap.lefschetzTrace_conj`, `LinearMap.gradedEulerChar_congr`).
2. Direct-sum additivity (`LinearMap.lefschetzTrace_prodMap`, `LinearMap.gradedEulerChar_prod`),
   intertwining graded short exact sequences (`LinearMap.IsGradedShortExact`), preservation under
   powers (`LinearMap.IsGradedShortExact.pow`), middle-term finite-freeness inheritance
   (`LinearMap.IsGradedShortExact.free_mid`, `LinearMap.IsGradedShortExact.finite_mid`), and
   short-exact additivity of traces, Lefschetz traces, iterated Lefschetz traces, and graded
   Euler–Poincaré characteristics via `LinearMap.trace_eq_add_of_exact`.
3. Künneth bidegree multiplicativity on bounded graded families
   (`LinearMap.lefschetzTrace_tensorProduct_sum`) and concrete upper-triangular short exact sequence
   witnesses over $\mathbb{Z}$ in degrees $\{0, 1\}$ (`LinearMap.lefschetzWitnessLeft`,
   `LinearMap.lefschetzWitnessMid`, `LinearMap.lefschetzWitnessRight`,
   `LinearMap.exists_isGradedShortExact`, `LinearMap.exists_not_isGradedShortExact`).
4. The $\mathbb{Z}$-graded Lefschetz trace `GradedModuleWithEndo.lefschetzTrace` defined via
   `finsum` with `Int.negOnePow` signs, finite support under
   `GradedModuleWithEndo.HasBoundedSupport`, evaluation on zero, single-degree concentrations,
   scalar twists, cohomological shifts, and binary direct sums, and Künneth multiplicativity on
   `GradedModuleWithEndo.kroneckerTensorObj`
   (`GradedModuleWithEndo.HasBoundedSupport.lefschetzTrace_kroneckerTensorObj`).

## Main declarations

- `LinearMap.lefschetzTrace`, `LinearMap.gradedEulerChar`: alternating Lefschetz trace functional
  on `∀ i : Fin n, H i →ₗ[R] H i` and graded Euler–Poincaré characteristic of finite free
  graded families.
- `LinearMap.lefschetzTrace_one`, `LinearMap.lefschetzTrace_id`,
  `LinearMap.lefschetzTrace_pow_zero`, `LinearMap.lefschetzTrace_conj`,
  `LinearMap.gradedEulerChar_congr`: Euler–Poincaré specialization and degreewise isomorphism
  invariance.
- `LinearMap.lefschetzTrace_prodMap`, `LinearMap.gradedEulerChar_prod`,
  `LinearMap.IsGradedShortExact`, `LinearMap.IsGradedShortExact.free_mid`,
  `LinearMap.IsGradedShortExact.finite_mid`, `LinearMap.IsGradedShortExact.trace_eq_add`,
  `LinearMap.IsGradedShortExact.lefschetzTrace_eq_add`,
  `LinearMap.IsGradedShortExact.lefschetzTrace_pow_eq_add`,
  `LinearMap.IsGradedShortExact.gradedEulerChar_eq_add`: direct-sum and short-exact-sequence
  additivity of Lefschetz traces and graded Euler–Poincaré characteristics.
- `LinearMap.lefschetzTrace_tensorProduct_sum`, `ModuleWithEndo.trace_directSumObj_of_bddSupport`,
  `GradedModuleWithEndo.lefschetzTrace`,
  `GradedModuleWithEndo.HasBoundedSupport.lefschetzTrace_shift`,
  `GradedModuleWithEndo.HasBoundedSupport.lefschetzTrace_kroneckerTensorObj`: bounded and
  $\mathbb{Z}$-graded Lefschetz traces, shift parity, and Künneth tensor multiplicativity.
-/

@[expose] public section

open scoped TensorProduct

namespace LinearMap

/-! ### Bounded graded Lefschetz trace and graded Euler–Poincaré characteristic -/

section BoundedLefschetzDef

variable (R : Type*) [CommRing R] {n : ℕ}
  (H : Fin n → Type*) [∀ i, AddCommMonoid (H i)] [∀ i, Module R (H i)]

/-- The alternating Lefschetz trace functional on bounded degreewise endomorphism families
`F : ∀ i : Fin n, H i →ₗ[R] H i` over a commutative ring `R`, sending `F` to
`∑ i : Fin n, (-1 : R) ^ (i : ℕ) * LinearMap.trace R (H i) (F i)`. -/
noncomputable def lefschetzTrace : (∀ i : Fin n, H i →ₗ[R] H i) →ₗ[R] R :=
  ∑ i : Fin n, ((-1 : R) ^ (i : ℕ)) • (LinearMap.trace R (H i) ∘ₗ LinearMap.proj i)

/-- Equational unfolding of `LinearMap.lefschetzTrace`. -/
theorem lefschetzTrace_def :
    lefschetzTrace R H =
      ∑ i : Fin n, ((-1 : R) ^ (i : ℕ)) • (LinearMap.trace R (H i) ∘ₗ LinearMap.proj i) :=
  rfl

variable {R H} in
/-- Evaluation of `LinearMap.lefschetzTrace` as an alternating sum of degreewise traces. -/
@[grind =]
theorem lefschetzTrace_apply (F : ∀ i : Fin n, H i →ₗ[R] H i) :
    lefschetzTrace R H F = ∑ i : Fin n, (-1 : R) ^ (i : ℕ) * LinearMap.trace R (H i) (F i) := by
  simp [lefschetzTrace]

variable {R H} in
/-- Scalar-power homogeneity of `LinearMap.lefschetzTrace`: for every `c : R`, bounded endomorphism
family `F : ∀ i : Fin n, Module.End R (H i)`, and `m : ℕ`,
`lefschetzTrace R H ((c • F) ^ m) = c ^ m * lefschetzTrace R H (F ^ m)`. -/
theorem lefschetzTrace_smul_pow (c : R) (F : ∀ i : Fin n, Module.End R (H i)) (m : ℕ) :
    lefschetzTrace R H ((c • F) ^ m) = c ^ m * lefschetzTrace R H (F ^ m) := by
  rw [smul_pow, map_smul, smul_eq_mul]

end BoundedLefschetzDef

/-- The graded Euler–Poincaré characteristic of a bounded family `H : Fin n → Type*` of
finitely generated free `R`-semimodules in `R`, given by
`∑ i : Fin n, (-1 : R) ^ (i : ℕ) * (Module.finrank R (H i) : R)`. -/
@[nolint unusedArguments]
noncomputable def gradedEulerChar (R : Type*) [Ring R] {n : ℕ} (H : Fin n → Type*)
    [∀ i, AddCommMonoid (H i)] [∀ i, Module R (H i)]
    [∀ i, Module.Free R (H i)] [∀ i, Module.Finite R (H i)] : R :=
  ∑ i : Fin n, (-1 : R) ^ (i : ℕ) * (Module.finrank R (H i) : R)

/-- Equational unfolding of `LinearMap.gradedEulerChar`. -/
theorem gradedEulerChar_def (R : Type*) [Ring R] {n : ℕ} (H : Fin n → Type*)
    [∀ i, AddCommMonoid (H i)] [∀ i, Module R (H i)]
    [∀ i, Module.Free R (H i)] [∀ i, Module.Finite R (H i)] :
    gradedEulerChar R H = ∑ i : Fin n, (-1 : R) ^ (i : ℕ) * (Module.finrank R (H i) : R) :=
  rfl

/-! ### Specialization to the Euler–Poincaré characteristic and isomorphism invariance -/

section BoundedInvariance

variable {R : Type*} [CommRing R] {n : ℕ} {H H' : Fin n → Type*}
  [∀ i, AddCommGroup (H i)] [∀ i, Module R (H i)]
  [∀ i, AddCommGroup (H' i)] [∀ i, Module R (H' i)]

/-- On a bounded family `H` of finite free `R`-modules, the alternating Lefschetz trace of `1`
equals `LinearMap.gradedEulerChar R H`. -/
@[simp, grind =]
theorem lefschetzTrace_one [∀ i, Module.Free R (H i)] [∀ i, Module.Finite R (H i)] :
    lefschetzTrace R H 1 = gradedEulerChar R H := by
  simp [lefschetzTrace_apply, gradedEulerChar_def]

/-- On a bounded family `H` of finite free `R`-modules, the alternating Lefschetz trace of the
degreewise identity endomorphism equals `LinearMap.gradedEulerChar R H`. -/
@[simp, grind =]
theorem lefschetzTrace_id [∀ i, Module.Free R (H i)] [∀ i, Module.Finite R (H i)] :
    lefschetzTrace R H (fun _ ↦ LinearMap.id) = gradedEulerChar R H := by
  simp [lefschetzTrace_apply, gradedEulerChar_def]

/-- On a bounded family `H` of finite free `R`-modules, the zeroth iterate `F ^ 0` of any bounded
endomorphism family `F` has alternating Lefschetz trace `LinearMap.gradedEulerChar R H`. -/
theorem lefschetzTrace_pow_zero [∀ i, Module.Free R (H i)] [∀ i, Module.Finite R (H i)]
    (F : ∀ i : Fin n, Module.End R (H i)) :
    lefschetzTrace R H (F ^ 0) = gradedEulerChar R H := by
  rw [pow_zero, lefschetzTrace_one]

/-- Degreewise conjugation by `R`-linear equivalences `e i : H i ≃ₗ[R] H' i` preserves
`LinearMap.lefschetzTrace`. -/
@[simp]
theorem lefschetzTrace_conj (e : ∀ i : Fin n, H i ≃ₗ[R] H' i)
    (F : ∀ i : Fin n, H i →ₗ[R] H i) :
    lefschetzTrace R H' (fun i ↦ (e i).conj (F i)) = lefschetzTrace R H F := by
  simp [lefschetzTrace_apply]

/-- Transport of degreewise freeness along a family of linear equivalences `M i ≃ₗ[S] M' i`. -/
theorem free_of_gradedEquiv {S : Type*} [Semiring S] {k : ℕ} {M M' : Fin k → Type*}
    [∀ i, AddCommMonoid (M i)] [∀ i, Module S (M i)]
    [∀ i, AddCommMonoid (M' i)] [∀ i, Module S (M' i)]
    [∀ i, Module.Free S (M i)] (e : ∀ i : Fin k, M i ≃ₗ[S] M' i) (i : Fin k) :
    Module.Free S (M' i) :=
  Module.Free.of_equiv (e i)

/-- Transport of degreewise finite generation along a family of linear equivalences
`M i ≃ₗ[S] M' i`. -/
theorem finite_of_gradedEquiv {S : Type*} [Semiring S] {k : ℕ} {M M' : Fin k → Type*}
    [∀ i, AddCommMonoid (M i)] [∀ i, Module S (M i)]
    [∀ i, AddCommMonoid (M' i)] [∀ i, Module S (M' i)]
    [∀ i, Module.Finite S (M i)] (e : ∀ i : Fin k, M i ≃ₗ[S] M' i) (i : Fin k) :
    Module.Finite S (M' i) :=
  Module.Finite.equiv (e i)

/-- Degreewise `R`-linearly equivalent families of finite free `R`-modules have equal graded
Euler–Poincaré characteristics. -/
theorem gradedEulerChar_congr
    [∀ i, Module.Free R (H i)] [∀ i, Module.Finite R (H i)]
    [∀ i, Module.Free R (H' i)] [∀ i, Module.Finite R (H' i)]
    (e : ∀ i : Fin n, H i ≃ₗ[R] H' i) :
    gradedEulerChar R H = gradedEulerChar R H' := by
  have hid : (fun i : Fin n ↦ (e i).conj (LinearMap.id : H i →ₗ[R] H i)) =
      fun _ ↦ LinearMap.id := by
    ext i x; simp
  rw [← lefschetzTrace_id (R := R) (H := H), ← lefschetzTrace_id (R := R) (H := H'),
    ← hid, lefschetzTrace_conj]

end BoundedInvariance

/-! ### Direct-sum additivity and intertwining graded short exact sequences -/

section BoundedDirectSum

variable {R : Type*} [CommRing R] {n : ℕ} {H₁ H₂ : Fin n → Type*}
  [∀ i, AddCommGroup (H₁ i)] [∀ i, Module R (H₁ i)]
  [∀ i, AddCommGroup (H₂ i)] [∀ i, Module R (H₂ i)]
  [∀ i, Module.Free R (H₁ i)] [∀ i, Module.Finite R (H₁ i)]
  [∀ i, Module.Free R (H₂ i)] [∀ i, Module.Finite R (H₂ i)]

/-- Additivity of `LinearMap.lefschetzTrace` across degreewise direct sums (`LinearMap.prodMap`) of
finite free `R`-modules. -/
@[simp]
theorem lefschetzTrace_prodMap
    (F₁ : ∀ i : Fin n, H₁ i →ₗ[R] H₁ i)
    (F₂ : ∀ i : Fin n, H₂ i →ₗ[R] H₂ i) :
    lefschetzTrace R (fun i ↦ H₁ i × H₂ i) (fun i ↦ (F₁ i).prodMap (F₂ i)) =
      lefschetzTrace R H₁ F₁ + lefschetzTrace R H₂ F₂ := by
  simp [lefschetzTrace_apply, LinearMap.trace_prodMap', mul_add, Finset.sum_add_distrib]

/-- Additivity of `LinearMap.gradedEulerChar` across degreewise binary products of finite free
`R`-modules. -/
@[simp]
theorem gradedEulerChar_prod :
    gradedEulerChar R (fun i ↦ H₁ i × H₂ i) =
      gradedEulerChar R H₁ + gradedEulerChar R H₂ := by
  have hid :
      (fun i : Fin n ↦
        (LinearMap.id : H₁ i →ₗ[R] H₁ i).prodMap
          (LinearMap.id : H₂ i →ₗ[R] H₂ i)) =
        fun _ ↦ LinearMap.id := by ext i x <;> rfl
  rw [← lefschetzTrace_id (R := R) (H := fun i ↦ H₁ i × H₂ i), ← hid,
    lefschetzTrace_prodMap, lefschetzTrace_id, lefschetzTrace_id]

end BoundedDirectSum

section GradedShortExactSemiring

variable {R : Type*} [Semiring R] {n : ℕ} {H₁ H₂ H₃ : Fin n → Type*}
  [∀ i, AddCommMonoid (H₁ i)] [∀ i, Module R (H₁ i)]
  [∀ i, AddCommMonoid (H₂ i)] [∀ i, Module R (H₂ i)]
  [∀ i, AddCommMonoid (H₃ i)] [∀ i, Module R (H₃ i)]

/-- Degreewise `R`-linear maps `f : ∀ i, H₁ i →ₗ[R] H₂ i` and
`g : ∀ i, H₂ i →ₗ[R] H₃ i` form an *intertwining graded short exact sequence* for endomorphism
families `F₁`, `F₂`, `F₃` if in every degree `i : Fin n`, `f i` is injective, `g i` is
surjective, `Function.Exact (f i) (g i)` holds, `f i` intertwines `F₁ i` with `F₂ i`, and
`g i` intertwines `F₂ i` with `F₃ i`. -/
def IsGradedShortExact
    (F₁ : ∀ i : Fin n, H₁ i →ₗ[R] H₁ i) (F₂ : ∀ i : Fin n, H₂ i →ₗ[R] H₂ i)
    (F₃ : ∀ i : Fin n, H₃ i →ₗ[R] H₃ i) (f : ∀ i : Fin n, H₁ i →ₗ[R] H₂ i)
    (g : ∀ i : Fin n, H₂ i →ₗ[R] H₃ i) : Prop :=
  ∀ i : Fin n, Function.Injective (f i) ∧ Function.Surjective (g i) ∧
    Function.Exact (f i) (g i) ∧
    IsIntertwining (F₁ i) (F₂ i) (f i) ∧ IsIntertwining (F₂ i) (F₃ i) (g i)

/-- Equational unfolding of `LinearMap.IsGradedShortExact`. -/
theorem isGradedShortExact_def
    (F₁ : ∀ i : Fin n, H₁ i →ₗ[R] H₁ i) (F₂ : ∀ i : Fin n, H₂ i →ₗ[R] H₂ i)
    (F₃ : ∀ i : Fin n, H₃ i →ₗ[R] H₃ i) (f : ∀ i : Fin n, H₁ i →ₗ[R] H₂ i)
    (g : ∀ i : Fin n, H₂ i →ₗ[R] H₃ i) :
    IsGradedShortExact F₁ F₂ F₃ f g =
      ∀ i : Fin n, Function.Injective (f i) ∧ Function.Surjective (g i) ∧
        Function.Exact (f i) (g i) ∧ IsIntertwining (F₁ i) (F₂ i) (f i) ∧
        IsIntertwining (F₂ i) (F₃ i) (g i) :=
  rfl

/-- Unfolding characterization of `LinearMap.IsGradedShortExact`. -/
@[grind =]
theorem isGradedShortExact_iff
    {F₁ : ∀ i : Fin n, H₁ i →ₗ[R] H₁ i} {F₂ : ∀ i : Fin n, H₂ i →ₗ[R] H₂ i}
    {F₃ : ∀ i : Fin n, H₃ i →ₗ[R] H₃ i} {f : ∀ i : Fin n, H₁ i →ₗ[R] H₂ i}
    {g : ∀ i : Fin n, H₂ i →ₗ[R] H₃ i} :
    IsGradedShortExact F₁ F₂ F₃ f g ↔
      ∀ i : Fin n, Function.Injective (f i) ∧ Function.Surjective (g i) ∧
        Function.Exact (f i) (g i) ∧ IsIntertwining (F₁ i) (F₂ i) (f i) ∧
        IsIntertwining (F₂ i) (F₃ i) (g i) :=
  Iff.rfl

/-- Degree-`i` injectivity of the left map in `LinearMap.IsGradedShortExact`. -/
theorem IsGradedShortExact.injective
    {F₁ : ∀ i : Fin n, H₁ i →ₗ[R] H₁ i} {F₂ : ∀ i : Fin n, H₂ i →ₗ[R] H₂ i}
    {F₃ : ∀ i : Fin n, H₃ i →ₗ[R] H₃ i} {f : ∀ i : Fin n, H₁ i →ₗ[R] H₂ i}
    {g : ∀ i : Fin n, H₂ i →ₗ[R] H₃ i} (h : IsGradedShortExact F₁ F₂ F₃ f g)
    (i : Fin n) :
    Function.Injective (f i) :=
  (h i).1

/-- Degree-`i` surjectivity of the right map in `LinearMap.IsGradedShortExact`. -/
theorem IsGradedShortExact.surjective
    {F₁ : ∀ i : Fin n, H₁ i →ₗ[R] H₁ i} {F₂ : ∀ i : Fin n, H₂ i →ₗ[R] H₂ i}
    {F₃ : ∀ i : Fin n, H₃ i →ₗ[R] H₃ i} {f : ∀ i : Fin n, H₁ i →ₗ[R] H₂ i}
    {g : ∀ i : Fin n, H₂ i →ₗ[R] H₃ i} (h : IsGradedShortExact F₁ F₂ F₃ f g)
    (i : Fin n) :
    Function.Surjective (g i) :=
  (h i).2.1

/-- Degree-`i` exactness in `LinearMap.IsGradedShortExact`. -/
theorem IsGradedShortExact.exact
    {F₁ : ∀ i : Fin n, H₁ i →ₗ[R] H₁ i} {F₂ : ∀ i : Fin n, H₂ i →ₗ[R] H₂ i}
    {F₃ : ∀ i : Fin n, H₃ i →ₗ[R] H₃ i} {f : ∀ i : Fin n, H₁ i →ₗ[R] H₂ i}
    {g : ∀ i : Fin n, H₂ i →ₗ[R] H₃ i} (h : IsGradedShortExact F₁ F₂ F₃ f g)
    (i : Fin n) :
    Function.Exact (f i) (g i) :=
  (h i).2.2.1

/-- Degree-`i` left intertwining condition in `LinearMap.IsGradedShortExact`. -/
theorem IsGradedShortExact.intertwining_left
    {F₁ : ∀ i : Fin n, H₁ i →ₗ[R] H₁ i} {F₂ : ∀ i : Fin n, H₂ i →ₗ[R] H₂ i}
    {F₃ : ∀ i : Fin n, H₃ i →ₗ[R] H₃ i} {f : ∀ i : Fin n, H₁ i →ₗ[R] H₂ i}
    {g : ∀ i : Fin n, H₂ i →ₗ[R] H₃ i} (h : IsGradedShortExact F₁ F₂ F₃ f g)
    (i : Fin n) :
    IsIntertwining (F₁ i) (F₂ i) (f i) :=
  (h i).2.2.2.1

/-- Degree-`i` right intertwining condition in `LinearMap.IsGradedShortExact`. -/
theorem IsGradedShortExact.intertwining_right
    {F₁ : ∀ i : Fin n, H₁ i →ₗ[R] H₁ i} {F₂ : ∀ i : Fin n, H₂ i →ₗ[R] H₂ i}
    {F₃ : ∀ i : Fin n, H₃ i →ₗ[R] H₃ i} {f : ∀ i : Fin n, H₁ i →ₗ[R] H₂ i}
    {g : ∀ i : Fin n, H₂ i →ₗ[R] H₃ i} (h : IsGradedShortExact F₁ F₂ F₃ f g)
    (i : Fin n) :
    IsIntertwining (F₂ i) (F₃ i) (g i) :=
  (h i).2.2.2.2

/-- An intertwining graded short exact sequence for `(F₁, F₂, F₃)` remains an intertwining
graded short exact sequence for `(F₁ ^ m, F₂ ^ m, F₃ ^ m)` for every `m : ℕ`. -/
theorem IsGradedShortExact.pow
    {F₁ : ∀ i : Fin n, Module.End R (H₁ i)} {F₂ : ∀ i : Fin n, Module.End R (H₂ i)}
    {F₃ : ∀ i : Fin n, Module.End R (H₃ i)} {f : ∀ i : Fin n, H₁ i →ₗ[R] H₂ i}
    {g : ∀ i : Fin n, H₂ i →ₗ[R] H₃ i} (h : IsGradedShortExact F₁ F₂ F₃ f g)
    (m : ℕ) :
    IsGradedShortExact (F₁ ^ m) (F₂ ^ m) (F₃ ^ m) f g :=
  fun i ↦ ⟨h.injective i, h.surjective i, h.exact i,
    (h.intertwining_left i).pow m, (h.intertwining_right i).pow m⟩

end GradedShortExactSemiring

section GradedShortExactRing

variable {R : Type*} [Ring R] {n : ℕ} {H₁ H₂ H₃ : Fin n → Type*}
  [∀ i, AddCommGroup (H₁ i)] [∀ i, Module R (H₁ i)]
  [∀ i, AddCommGroup (H₂ i)] [∀ i, Module R (H₂ i)]
  [∀ i, AddCommGroup (H₃ i)] [∀ i, Module R (H₃ i)]

/-- In an intertwining graded short exact sequence over a ring `R`, if the outer modules `H₁ i`
and `H₃ i` are free `R`-modules, then each middle module `H₂ i` is also a free `R`-module. -/
theorem IsGradedShortExact.free_mid [∀ i, Module.Free R (H₁ i)] [∀ i, Module.Free R (H₃ i)]
    {F₁ : ∀ i : Fin n, H₁ i →ₗ[R] H₁ i} {F₂ : ∀ i : Fin n, H₂ i →ₗ[R] H₂ i}
    {F₃ : ∀ i : Fin n, H₃ i →ₗ[R] H₃ i} {f : ∀ i : Fin n, H₁ i →ₗ[R] H₂ i}
    {g : ∀ i : Fin n, H₂ i →ₗ[R] H₃ i} (h : IsGradedShortExact F₁ F₂ F₃ f g)
    (i : Fin n) :
    Module.Free R (H₂ i) := by
  obtain ⟨s, hs⟩ := (g i).exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr (h.surjective i))
  obtain ⟨E, -, -⟩ := (h.exact i).splitSurjectiveEquiv (h.injective i) ⟨s, hs⟩
  exact .of_equiv E.symm

/-- In an intertwining graded short exact sequence over a ring `R`, if `H₁ i` and `H₃ i` are
finitely generated, then each middle module `H₂ i` is finitely generated. -/
theorem IsGradedShortExact.finite_mid
    [∀ i, Module.Finite R (H₁ i)] [∀ i, Module.Finite R (H₃ i)]
    {F₁ : ∀ i : Fin n, H₁ i →ₗ[R] H₁ i} {F₂ : ∀ i : Fin n, H₂ i →ₗ[R] H₂ i}
    {F₃ : ∀ i : Fin n, H₃ i →ₗ[R] H₃ i} {f : ∀ i : Fin n, H₁ i →ₗ[R] H₂ i}
    {g : ∀ i : Fin n, H₂ i →ₗ[R] H₃ i} (h : IsGradedShortExact F₁ F₂ F₃ f g)
    (i : Fin n) :
    Module.Finite R (H₂ i) :=
  Module.Finite.of_exact (h.exact i) (h.surjective i)

end GradedShortExactRing

section GradedShortExactCommRing

variable {R : Type*} [CommRing R] {n : ℕ} {H₁ H₂ H₃ : Fin n → Type*}
  [∀ i, AddCommGroup (H₁ i)] [∀ i, Module R (H₁ i)]
  [∀ i, AddCommGroup (H₂ i)] [∀ i, Module R (H₂ i)]
  [∀ i, AddCommGroup (H₃ i)] [∀ i, Module R (H₃ i)]

/-- Degreewise trace additivity along an intertwining graded short exact sequence over a commutative
ring `R` when the outer graded pieces `H₁ i` and `H₃ i` are finite free `R`-modules. -/
theorem IsGradedShortExact.trace_eq_add
    [∀ i, Module.Free R (H₁ i)] [∀ i, Module.Finite R (H₁ i)]
    [∀ i, Module.Free R (H₃ i)] [∀ i, Module.Finite R (H₃ i)]
    {F₁ : ∀ i : Fin n, H₁ i →ₗ[R] H₁ i} {F₂ : ∀ i : Fin n, H₂ i →ₗ[R] H₂ i}
    {F₃ : ∀ i : Fin n, H₃ i →ₗ[R] H₃ i} {f : ∀ i : Fin n, H₁ i →ₗ[R] H₂ i}
    {g : ∀ i : Fin n, H₂ i →ₗ[R] H₃ i} (h : IsGradedShortExact F₁ F₂ F₃ f g)
    (i : Fin n) :
    LinearMap.trace R (H₂ i) (F₂ i) =
      LinearMap.trace R (H₁ i) (F₁ i) + LinearMap.trace R (H₃ i) (F₃ i) := by
  have : Module.Finite R (H₂ i) := h.finite_mid i
  exact LinearMap.trace_eq_add_of_exact (h.injective i) (h.surjective i) (h.exact i)
    (isIntertwining_iff.mp (h.intertwining_left i))
    (isIntertwining_iff.mp (h.intertwining_right i)).symm

/-- Additivity of `LinearMap.lefschetzTrace` along an intertwining graded short exact sequence when
the outer graded pieces `H₁ i` and `H₃ i` are finite free `R`-modules. -/
theorem IsGradedShortExact.lefschetzTrace_eq_add
    [∀ i, Module.Free R (H₁ i)] [∀ i, Module.Finite R (H₁ i)]
    [∀ i, Module.Free R (H₃ i)] [∀ i, Module.Finite R (H₃ i)]
    {F₁ : ∀ i : Fin n, H₁ i →ₗ[R] H₁ i} {F₂ : ∀ i : Fin n, H₂ i →ₗ[R] H₂ i}
    {F₃ : ∀ i : Fin n, H₃ i →ₗ[R] H₃ i} {f : ∀ i : Fin n, H₁ i →ₗ[R] H₂ i}
    {g : ∀ i : Fin n, H₂ i →ₗ[R] H₃ i} (h : IsGradedShortExact F₁ F₂ F₃ f g) :
    lefschetzTrace R H₂ F₂ = lefschetzTrace R H₁ F₁ + lefschetzTrace R H₃ F₃ := by
  simp only [lefschetzTrace_apply, h.trace_eq_add, mul_add, Finset.sum_add_distrib]

/-- Additivity of iterated alternating Lefschetz traces `lefschetzTrace R H (F ^ m)` along an
intertwining graded short exact sequence for every `m : ℕ`. -/
theorem IsGradedShortExact.lefschetzTrace_pow_eq_add
    [∀ i, Module.Free R (H₁ i)] [∀ i, Module.Finite R (H₁ i)]
    [∀ i, Module.Free R (H₃ i)] [∀ i, Module.Finite R (H₃ i)]
    {F₁ : ∀ i : Fin n, Module.End R (H₁ i)} {F₂ : ∀ i : Fin n, Module.End R (H₂ i)}
    {F₃ : ∀ i : Fin n, Module.End R (H₃ i)} {f : ∀ i : Fin n, H₁ i →ₗ[R] H₂ i}
    {g : ∀ i : Fin n, H₂ i →ₗ[R] H₃ i} (h : IsGradedShortExact F₁ F₂ F₃ f g)
    (m : ℕ) :
    lefschetzTrace R H₂ (F₂ ^ m) =
      lefschetzTrace R H₁ (F₁ ^ m) + lefschetzTrace R H₃ (F₃ ^ m) :=
  (h.pow m).lefschetzTrace_eq_add

/-- Additivity of `LinearMap.gradedEulerChar` along an intertwining graded short exact sequence of
finite free `R`-modules. -/
theorem IsGradedShortExact.gradedEulerChar_eq_add
    [∀ i, Module.Free R (H₁ i)] [∀ i, Module.Finite R (H₁ i)]
    [∀ i, Module.Free R (H₂ i)] [∀ i, Module.Finite R (H₂ i)]
    [∀ i, Module.Free R (H₃ i)] [∀ i, Module.Finite R (H₃ i)]
    {F₁ : ∀ i : Fin n, Module.End R (H₁ i)} {F₂ : ∀ i : Fin n, Module.End R (H₂ i)}
    {F₃ : ∀ i : Fin n, Module.End R (H₃ i)} {f : ∀ i : Fin n, H₁ i →ₗ[R] H₂ i}
    {g : ∀ i : Fin n, H₂ i →ₗ[R] H₃ i} (h : IsGradedShortExact F₁ F₂ F₃ f g) :
    gradedEulerChar R H₂ = gradedEulerChar R H₁ + gradedEulerChar R H₃ := by
  rw [← lefschetzTrace_pow_zero F₁, ← lefschetzTrace_pow_zero F₂,
    ← lefschetzTrace_pow_zero F₃]
  exact h.lefschetzTrace_pow_eq_add 0

end GradedShortExactCommRing

/-! ### Künneth bidegree multiplicativity on bounded graded families -/

section BoundedKunneth

variable {R : Type*} [CommRing R] {n₁ n₂ : ℕ}
  {H₁ : Fin n₁ → Type*} {H₂ : Fin n₂ → Type*}
  [∀ i, AddCommGroup (H₁ i)] [∀ i, Module R (H₁ i)]
  [∀ j, AddCommGroup (H₂ j)] [∀ j, Module R (H₂ j)]
  [∀ i, Module.Free R (H₁ i)] [∀ i, Module.Finite R (H₁ i)]
  [∀ j, Module.Free R (H₂ j)] [∀ j, Module.Finite R (H₂ j)]

/-- **Bounded Künneth Lefschetz Multiplicativity**: for bounded families `H₁` and `H₂` of
finite free `R`-modules with degreewise endomorphisms `F₁` and `F₂`, the total alternating
Künneth sum of tensor-product traces equals
`lefschetzTrace R H₁ F₁ * lefschetzTrace R H₂ F₂`. -/
theorem lefschetzTrace_tensorProduct_sum
    (F₁ : ∀ i : Fin n₁, H₁ i →ₗ[R] H₁ i)
    (F₂ : ∀ j : Fin n₂, H₂ j →ₗ[R] H₂ j) :
    (∑ i : Fin n₁, ∑ j : Fin n₂,
      (-1 : R) ^ ((i : ℕ) + (j : ℕ)) *
        LinearMap.trace R (H₁ i ⊗[R] H₂ j) (TensorProduct.map (F₁ i) (F₂ j))) =
      lefschetzTrace R H₁ F₁ * lefschetzTrace R H₂ F₂ := by
  simp only [LinearMap.trace_tensorProduct', lefschetzTrace_apply, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [pow_add]
  ring

end BoundedKunneth

/-! ### Concrete upper-triangular graded short exact sequence witnesses over `ℤ` -/

section Witnesses

/-- Left witness bounded endomorphism family on `fun _ : Fin 2 ↦ ℤ`, acting as multiplication by
`2` in degree `0` and multiplication by `5` in degree `1`. -/
def lefschetzWitnessLeft : ∀ _ : Fin 2, ℤ →ₗ[ℤ] ℤ :=
  fun i ↦ if (i : ℕ) = 0 then (2 : ℤ) • LinearMap.id else (5 : ℤ) • LinearMap.id

/-- Equational unfolding of `LinearMap.lefschetzWitnessLeft`. -/
theorem lefschetzWitnessLeft_def :
    lefschetzWitnessLeft =
      fun i : Fin 2 ↦
        if (i : ℕ) = 0 then (2 : ℤ) • LinearMap.id else (5 : ℤ) • LinearMap.id :=
  rfl

/-- In degree `0`, `LinearMap.lefschetzWitnessLeft` acts on `x : ℤ` as multiplication by `2`. -/
@[simp, grind =]
theorem lefschetzWitnessLeft_zero_apply (x : ℤ) : lefschetzWitnessLeft 0 x = 2 * x := by
  simp [lefschetzWitnessLeft_def]

/-- In degree `1`, `LinearMap.lefschetzWitnessLeft` acts on `x : ℤ` as multiplication by `5`. -/
@[simp, grind =]
theorem lefschetzWitnessLeft_one_apply (x : ℤ) : lefschetzWitnessLeft 1 x = 5 * x := by
  simp [lefschetzWitnessLeft_def]

/-- Middle coupled upper-triangular witness bounded endomorphism family on
`fun _ : Fin 2 ↦ ℤ × ℤ`, sending `(x, y)` to `(2 * x + y, 3 * y)` in degree `0` and
`(5 * x - y, 7 * y)` in degree `1`. -/
def lefschetzWitnessMid : ∀ _ : Fin 2, (ℤ × ℤ) →ₗ[ℤ] (ℤ × ℤ) :=
  fun i ↦
    if (i : ℕ) = 0 then
      ((2 : ℤ) • LinearMap.id).prodMap ((3 : ℤ) • LinearMap.id) +
        LinearMap.inl ℤ ℤ ℤ ∘ₗ LinearMap.snd ℤ ℤ ℤ
    else
      ((5 : ℤ) • LinearMap.id).prodMap ((7 : ℤ) • LinearMap.id) -
        LinearMap.inl ℤ ℤ ℤ ∘ₗ LinearMap.snd ℤ ℤ ℤ

/-- Equational unfolding of `LinearMap.lefschetzWitnessMid`. -/
theorem lefschetzWitnessMid_def :
    lefschetzWitnessMid =
      fun i : Fin 2 ↦
        if (i : ℕ) = 0 then
          ((2 : ℤ) • LinearMap.id).prodMap ((3 : ℤ) • LinearMap.id) +
            LinearMap.inl ℤ ℤ ℤ ∘ₗ LinearMap.snd ℤ ℤ ℤ
        else
          ((5 : ℤ) • LinearMap.id).prodMap ((7 : ℤ) • LinearMap.id) -
            LinearMap.inl ℤ ℤ ℤ ∘ₗ LinearMap.snd ℤ ℤ ℤ :=
  rfl

/-- In degree `0`, `LinearMap.lefschetzWitnessMid` sends `(x, y) : ℤ × ℤ` to
`(2 * x + y, 3 * y)`. -/
@[simp, grind =]
theorem lefschetzWitnessMid_zero_apply (x y : ℤ) :
    lefschetzWitnessMid 0 (x, y) = (2 * x + y, 3 * y) := by
  simp [lefschetzWitnessMid_def]

/-- In degree `1`, `LinearMap.lefschetzWitnessMid` sends `(x, y) : ℤ × ℤ` to
`(5 * x - y, 7 * y)`. -/
@[simp, grind =]
theorem lefschetzWitnessMid_one_apply (x y : ℤ) :
    lefschetzWitnessMid 1 (x, y) = (5 * x - y, 7 * y) := by
  simp [lefschetzWitnessMid_def]

/-- Right witness bounded endomorphism family on `fun _ : Fin 2 ↦ ℤ`, acting as multiplication
by `3` in degree `0` and multiplication by `7` in degree `1`. -/
def lefschetzWitnessRight : ∀ _ : Fin 2, ℤ →ₗ[ℤ] ℤ :=
  fun i ↦ if (i : ℕ) = 0 then (3 : ℤ) • LinearMap.id else (7 : ℤ) • LinearMap.id

/-- Equational unfolding of `LinearMap.lefschetzWitnessRight`. -/
theorem lefschetzWitnessRight_def :
    lefschetzWitnessRight =
      fun i : Fin 2 ↦
        if (i : ℕ) = 0 then (3 : ℤ) • LinearMap.id else (7 : ℤ) • LinearMap.id :=
  rfl

/-- In degree `0`, `LinearMap.lefschetzWitnessRight` acts on `y : ℤ` as multiplication by `3`. -/
@[simp, grind =]
theorem lefschetzWitnessRight_zero_apply (y : ℤ) : lefschetzWitnessRight 0 y = 3 * y := by
  simp [lefschetzWitnessRight_def]

/-- In degree `1`, `LinearMap.lefschetzWitnessRight` acts on `y : ℤ` as multiplication by `7`. -/
@[simp, grind =]
theorem lefschetzWitnessRight_one_apply (y : ℤ) : lefschetzWitnessRight 1 y = 7 * y := by
  simp [lefschetzWitnessRight_def]

/-- The inclusions `LinearMap.inl ℤ ℤ ℤ` and projections `LinearMap.snd ℤ ℤ ℤ` form an
intertwining graded short exact sequence for
`(lefschetzWitnessLeft, lefschetzWitnessMid, lefschetzWitnessRight)` in degrees `Fin 2`. -/
theorem isGradedShortExact_lefschetzWitness :
    IsGradedShortExact lefschetzWitnessLeft lefschetzWitnessMid lefschetzWitnessRight
      (fun _ ↦ LinearMap.inl ℤ ℤ ℤ) (fun _ ↦ LinearMap.snd ℤ ℤ ℤ) := by
  intro i
  refine ⟨LinearMap.inl_injective, LinearMap.snd_surjective, Function.Exact.inl_snd, ?_, ?_⟩
  · rw [isIntertwining_iff_forall]; intro x; fin_cases i <;> simp
  · rw [isIntertwining_iff_forall]; rintro ⟨x, y⟩; fin_cases i <;> simp

/-- Over `ℤ` in degrees `Fin 2`, `lefschetzWitnessLeft` has alternating Lefschetz trace `-3`. -/
@[simp, grind =]
theorem lefschetzTrace_lefschetzWitnessLeft :
    lefschetzTrace ℤ (fun _ : Fin 2 ↦ ℤ) lefschetzWitnessLeft = -3 := by
  have h0 : lefschetzWitnessLeft 0 = (2 : ℤ) • LinearMap.id := rfl
  have h1 : lefschetzWitnessLeft 1 = (5 : ℤ) • LinearMap.id := rfl
  rw [lefschetzTrace_apply, Fin.sum_univ_two, h0, h1, map_smul, map_smul, LinearMap.trace_id]
  norm_num

/-- Over `ℤ` in degrees `Fin 2`, `lefschetzWitnessRight` has alternating Lefschetz trace `-4`. -/
@[simp, grind =]
theorem lefschetzTrace_lefschetzWitnessRight :
    lefschetzTrace ℤ (fun _ : Fin 2 ↦ ℤ) lefschetzWitnessRight = -4 := by
  have h0 : lefschetzWitnessRight 0 = (3 : ℤ) • LinearMap.id := rfl
  have h1 : lefschetzWitnessRight 1 = (7 : ℤ) • LinearMap.id := rfl
  rw [lefschetzTrace_apply, Fin.sum_univ_two, h0, h1, map_smul, map_smul, LinearMap.trace_id]
  norm_num

/-- Over `ℤ` in degrees `Fin 2`, `lefschetzWitnessMid` has alternating Lefschetz trace
`-3 + (-4) = -7`. -/
@[simp, grind =]
theorem lefschetzTrace_lefschetzWitnessMid :
    lefschetzTrace ℤ (fun _ : Fin 2 ↦ ℤ × ℤ) lefschetzWitnessMid = -7 := by
  rw [isGradedShortExact_lefschetzWitness.lefschetzTrace_eq_add,
    lefschetzTrace_lefschetzWitnessLeft, lefschetzTrace_lefschetzWitnessRight]
  norm_num

/-- Non-vacuity witness for `LinearMap.IsGradedShortExact` on nontrivial `ℤ`-modules in degrees
`Fin 2`. -/
theorem exists_isGradedShortExact :
    ∃ (F₁ : ∀ _ : Fin 2, ℤ →ₗ[ℤ] ℤ)
      (F₂ : ∀ _ : Fin 2, (ℤ × ℤ) →ₗ[ℤ] (ℤ × ℤ))
      (F₃ : ∀ _ : Fin 2, ℤ →ₗ[ℤ] ℤ) (f : ∀ _ : Fin 2, ℤ →ₗ[ℤ] ℤ × ℤ)
      (g : ∀ _ : Fin 2, (ℤ × ℤ) →ₗ[ℤ] ℤ), IsGradedShortExact F₁ F₂ F₃ f g :=
  ⟨lefschetzWitnessLeft, lefschetzWitnessMid, lefschetzWitnessRight,
    fun _ ↦ LinearMap.inl ℤ ℤ ℤ, fun _ ↦ LinearMap.snd ℤ ℤ ℤ,
    isGradedShortExact_lefschetzWitness⟩

/-- Replacing `LinearMap.snd` by `0` breaks `LinearMap.IsGradedShortExact` over `ℤ` because `0` is
not surjective onto `ℤ`. -/
theorem not_isGradedShortExact_lefschetzWitness_zero :
    ¬ IsGradedShortExact lefschetzWitnessLeft lefschetzWitnessMid lefschetzWitnessRight
      (fun _ ↦ LinearMap.inl ℤ ℤ ℤ) (fun _ ↦ 0) := by
  intro h
  obtain ⟨x, hx⟩ := h.surjective 0 (1 : ℤ)
  exact zero_ne_one hx

/-- Non-tautology witness for `LinearMap.IsGradedShortExact` on nontrivial `ℤ`-modules in degrees
`Fin 2`. -/
theorem exists_not_isGradedShortExact :
    ∃ (F₁ : ∀ _ : Fin 2, ℤ →ₗ[ℤ] ℤ)
      (F₂ : ∀ _ : Fin 2, (ℤ × ℤ) →ₗ[ℤ] (ℤ × ℤ))
      (F₃ : ∀ _ : Fin 2, ℤ →ₗ[ℤ] ℤ) (f : ∀ _ : Fin 2, ℤ →ₗ[ℤ] ℤ × ℤ)
      (g : ∀ _ : Fin 2, (ℤ × ℤ) →ₗ[ℤ] ℤ), ¬ IsGradedShortExact F₁ F₂ F₃ f g :=
  ⟨lefschetzWitnessLeft, lefschetzWitnessMid, lefschetzWitnessRight,
    fun _ ↦ LinearMap.inl ℤ ℤ ℤ, fun _ ↦ 0,
    not_isGradedShortExact_lefschetzWitness_zero⟩

end Witnesses

end LinearMap

/-! ### Bounded-support direct sums and `ℤ`-graded Lefschetz traces -/

section GradedModuleLefschetz

universe u

private lemma trace_eq_zero_of_subsingleton {R M : Type*} [CommSemiring R]
    [AddCommMonoid M] [Module R M] [Subsingleton M] (f : M →ₗ[R] M) :
    LinearMap.trace R M f = 0 := by
  rw [Subsingleton.elim f 0, map_zero]

namespace ModuleWithEndo

open PaperLib.ModuleWithEndo (directSumObj directSumLinearEquivFinitePi
  directSumLinearEquivFinitePi_apply directSumObj_endo_apply)

variable {R : Type u} [CommRing R]

/-- A direct sum of free `R`-modules with finitely many nontrivial summands is a free `R`-module. -/
theorem directSumObj_free_of_bddSupport {ι : Type u} [DecidableEq ι]
    (X : ι → PaperLib.ModuleWithEndo.{u} R)
    (hfin : Set.Finite {i : ι | Nontrivial (X i).M})
    [∀ i : ι, Module.Free R (X i).M] :
    Module.Free R (directSumObj X).M :=
  Module.Free.of_equiv (directSumLinearEquivFinitePi X hfin).symm

/-- For an indexed family `X : ι → PaperLib.ModuleWithEndo.{u} R` of finite free `R`-modules with
finitely many nontrivial summands, the operator trace of `(directSumObj X).endo` equals the
`finsum` of the summand traces. -/
theorem trace_directSumObj_of_bddSupport {ι : Type u} [DecidableEq ι]
    (X : ι → PaperLib.ModuleWithEndo.{u} R)
    (hfin : Set.Finite {i : ι | Nontrivial (X i).M})
    [∀ i : ι, Module.Free R (X i).M] [∀ i : ι, Module.Finite R (X i).M] :
    LinearMap.trace R (directSumObj X).M (directSumObj X).endo =
      ∑ᶠ i : ι, LinearMap.trace R (X i).M (X i).endo := by
  let e := directSumLinearEquivFinitePi X hfin
  have hconj : e.conj (directSumObj X).endo =
      LinearMap.piMap (fun s : hfin.toFinset ↦ (X s.1).endo) := by
    apply LinearMap.ext
    intro v
    funext s
    change e ((directSumObj X).endo (e.symm v)) s = (X s.1).endo (v s)
    rw [directSumLinearEquivFinitePi_apply, directSumObj_endo_apply]
    have hev : (e.symm v) s.1 = v s := by
      rw [← directSumLinearEquivFinitePi_apply X hfin (e.symm v) s, e.apply_symm_apply]
    rw [hev]
  have htr : LinearMap.trace R (directSumObj X).M (directSumObj X).endo =
      ∑ i ∈ hfin.toFinset, LinearMap.trace R (X i).M (X i).endo := by
    rw [← LinearMap.trace_conj' (directSumObj X).endo e, hconj, LinearMap.trace_piMap]
    exact Finset.sum_coe_sort hfin.toFinset (fun i ↦ LinearMap.trace R (X i).M (X i).endo)
  rw [htr, finsum_eq_sum_of_support_subset _ (s := hfin.toFinset)]
  intro i hi
  rw [Function.mem_support] at hi
  rw [Finset.mem_coe, Set.Finite.mem_toFinset]
  by_contra hnt
  have : Subsingleton (X i).M := not_nontrivial_iff_subsingleton.mp hnt
  exact hi (trace_eq_zero_of_subsingleton (X i).endo)

end ModuleWithEndo

namespace GradedModuleWithEndo

open PaperLib.GradedModuleWithEndo (hasBoundedSupport_iff zero zero_piece single
  single_piece_self single_piece_of_ne DegSplitIdx)

variable {R : Type u} [CommRing R]

/-- The alternating Lefschetz trace of a $\mathbb{Z}$-graded `R`-module with endomorphism
`X : PaperLib.GradedModuleWithEndo.{u} R`, given by the alternating `finsum`
`∑ᶠ i : ℤ, (i.negOnePow : R) * LinearMap.trace R (X.piece i).M (X.piece i).endo`. -/
noncomputable def lefschetzTrace (X : PaperLib.GradedModuleWithEndo.{u} R) : R :=
  ∑ᶠ i : ℤ, (i.negOnePow : R) * LinearMap.trace R (X.piece i).M (X.piece i).endo

/-- Equational unfolding of `GradedModuleWithEndo.lefschetzTrace`. -/
theorem lefschetzTrace_def (X : PaperLib.GradedModuleWithEndo.{u} R) :
    lefschetzTrace X =
      ∑ᶠ i : ℤ, (i.negOnePow : R) * LinearMap.trace R (X.piece i).M (X.piece i).endo :=
  rfl

/-- Whenever `X : PaperLib.GradedModuleWithEndo.{u} R` has bounded cohomological support, the
signed degreewise trace `i ↦ (i.negOnePow : R) * trace R (X.piece i).M (X.piece i).endo` has
finite support in `ℤ`. -/
theorem HasBoundedSupport.finite_support_trace {X : PaperLib.GradedModuleWithEndo.{u} R}
    (hX : X.HasBoundedSupport) :
    Set.Finite {i : ℤ |
      (i.negOnePow : R) * LinearMap.trace R (X.piece i).M (X.piece i).endo ≠ 0} :=
  (hasBoundedSupport_iff.mp hX).subset fun i hi ↦ by
    by_contra hnt
    have : Subsingleton (X.piece i).M := not_nontrivial_iff_subsingleton.mp hnt
    exact hi (by rw [trace_eq_zero_of_subsingleton, mul_zero])

/-- If every degree `i : ℤ` with nontrivial `(X.piece i).M` belongs to `S : Finset ℤ`, then
`lefschetzTrace X` equals the finite sum over `S`. -/
theorem lefschetzTrace_eq_sum_of_support_subset (X : PaperLib.GradedModuleWithEndo.{u} R)
    {S : Finset ℤ} (hS : {i : ℤ | Nontrivial (X.piece i).M} ⊆ (S : Set ℤ)) :
    lefschetzTrace X =
      ∑ i ∈ S, (i.negOnePow : R) * LinearMap.trace R (X.piece i).M (X.piece i).endo := by
  rw [lefschetzTrace_def]
  refine finsum_eq_sum_of_support_subset _ fun i hi ↦ hS ?_
  rw [Function.mem_support] at hi
  by_contra hnt
  have : Subsingleton (X.piece i).M := not_nontrivial_iff_subsingleton.mp hnt
  exact hi (by rw [trace_eq_zero_of_subsingleton, mul_zero])

/-- Evaluation of `lefschetzTrace X` as a finite sum over the nontrivial support of `X`. -/
theorem HasBoundedSupport.lefschetzTrace_eq_sum {X : PaperLib.GradedModuleWithEndo.{u} R}
    (hX : X.HasBoundedSupport) :
    lefschetzTrace X =
      ∑ i ∈ (hasBoundedSupport_iff.mp hX).toFinset,
        (i.negOnePow : R) * LinearMap.trace R (X.piece i).M (X.piece i).endo :=
  lefschetzTrace_eq_sum_of_support_subset X fun _ hi ↦
    (Set.Finite.mem_toFinset (hasBoundedSupport_iff.mp hX)).mpr hi

/-- The $\mathbb{Z}$-graded Lefschetz trace of `PaperLib.GradedModuleWithEndo.zero R` vanishes. -/
@[simp, grind =]
theorem lefschetzTrace_zero : lefschetzTrace (zero R) = 0 := by
  rw [lefschetzTrace_def]
  simp [zero_piece]

/-- For an ungraded object `V` concentrated in degree `d : ℤ`, `lefschetzTrace (single d V)`
equals `(d.negOnePow : R) * LinearMap.trace R V.M V.endo`. -/
@[simp, grind =]
theorem lefschetzTrace_single (d : ℤ) (V : PaperLib.ModuleWithEndo.{u} R) :
    lefschetzTrace (single d V) = (d.negOnePow : R) * LinearMap.trace R V.M V.endo := by
  rw [lefschetzTrace_eq_sum_of_support_subset (single d V) (S := {d})]
  · rw [Finset.sum_singleton, single_piece_self]
  · intro i hi
    rw [Finset.coe_singleton, Set.mem_singleton_iff]
    by_contra hid
    rw [Set.mem_ofPred_eq, single_piece_of_ne hid] at hi
    exact not_nontrivial PUnit hi

/-- Scalar twists multiply `GradedModuleWithEndo.lefschetzTrace` by `c : R` on bounded-support
graded objects. -/
theorem HasBoundedSupport.lefschetzTrace_twist {X : PaperLib.GradedModuleWithEndo.{u} R}
    (hX : X.HasBoundedSupport) (c : R) :
    lefschetzTrace (X.twist c) = c * lefschetzTrace X := by
  let S := (hasBoundedSupport_iff.mp hX).toFinset
  have hsub : {i : ℤ | Nontrivial (X.piece i).M} ⊆ (S : Set ℤ) := fun _ hi ↦
    (Set.Finite.mem_toFinset (hasBoundedSupport_iff.mp hX)).mpr hi
  rw [lefschetzTrace_eq_sum_of_support_subset X hsub,
    lefschetzTrace_eq_sum_of_support_subset (X.twist c) hsub, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  change (i.negOnePow : R) * LinearMap.trace R (X.piece i).M (c • (X.piece i).endo) =
    c * ((i.negOnePow : R) * LinearMap.trace R (X.piece i).M (X.piece i).endo)
  rw [map_smul, smul_eq_mul]
  ring

/-- Cohomological degree shift `X.shift m` multiplies `GradedModuleWithEndo.lefschetzTrace` by
`(m.negOnePow : R)` on bounded-support graded objects. -/
theorem HasBoundedSupport.lefschetzTrace_shift {X : PaperLib.GradedModuleWithEndo.{u} R}
    (hX : X.HasBoundedSupport) (m : ℤ) :
    lefschetzTrace (X.shift m) = (m.negOnePow : R) * lefschetzTrace X := by
  rw [HasBoundedSupport.lefschetzTrace_eq_sum (hX.shift m),
    HasBoundedSupport.lefschetzTrace_eq_sum hX, Finset.mul_sum]
  refine Finset.sum_bij (fun i _ ↦ i + m) ?_ ?_ ?_ ?_
  · intro i hi
    rw [Set.Finite.mem_toFinset] at hi ⊢
    exact hi
  · intro _ _ _ _ h; omega
  · intro j hj
    refine ⟨j - m, ?_, by omega⟩
    rw [Set.Finite.mem_toFinset] at hj ⊢
    change Nontrivial (X.piece (j - m + m)).M
    simpa [sub_add_cancel] using hj
  · intro i _
    have hsign : (i.negOnePow : R) = (m.negOnePow : R) * ((i + m).negOnePow : R) := by
      have heq : i.negOnePow = m.negOnePow * (i + m).negOnePow := by
        conv_lhs => rw [show i = (i + m) - m by omega]
        rw [Int.negOnePow_sub, mul_comm]
      rw [heq, Units.val_mul, Int.cast_mul]
    change (i.negOnePow : R) * LinearMap.trace R (X.piece (i + m)).M (X.piece (i + m)).endo =
      (m.negOnePow : R) *
        (((i + m).negOnePow : R) * LinearMap.trace R (X.piece (i + m)).M (X.piece (i + m)).endo)
    rw [hsign, mul_assoc]

/-- Additivity of `GradedModuleWithEndo.lefschetzTrace` across binary graded direct sums
`X.prodObj Y` of bounded-support graded finite free `R`-modules. -/
theorem HasBoundedSupport.lefschetzTrace_prodObj {X Y : PaperLib.GradedModuleWithEndo.{u} R}
    (hX : X.HasBoundedSupport) (hY : Y.HasBoundedSupport)
    [∀ i : ℤ, Module.Free R (X.piece i).M] [∀ i : ℤ, Module.Finite R (X.piece i).M]
    [∀ i : ℤ, Module.Free R (Y.piece i).M] [∀ i : ℤ, Module.Finite R (Y.piece i).M] :
    lefschetzTrace (X.prodObj Y) = lefschetzTrace X + lefschetzTrace Y := by
  have hXY_fin : Set.Finite ({i : ℤ | Nontrivial (X.piece i).M} ∪
      {i : ℤ | Nontrivial (Y.piece i).M}) :=
    (hasBoundedSupport_iff.mp hX).union (hasBoundedSupport_iff.mp hY)
  let S := hXY_fin.toFinset
  have hsubX : {i : ℤ | Nontrivial (X.piece i).M} ⊆ (S : Set ℤ) := fun _ hi ↦
    (Set.Finite.mem_toFinset hXY_fin).mpr (Or.inl hi)
  have hsubY : {i : ℤ | Nontrivial (Y.piece i).M} ⊆ (S : Set ℤ) := fun _ hi ↦
    (Set.Finite.mem_toFinset hXY_fin).mpr (Or.inr hi)
  have hsubXY :
      {i : ℤ | Nontrivial ((X.prodObj Y).piece i).M} ⊆ (S : Set ℤ) := fun i hi ↦ by
    rw [Finset.mem_coe, Set.Finite.mem_toFinset]
    by_contra hnot
    rw [Set.mem_union, not_or] at hnot
    have : Subsingleton (X.piece i).M := not_nontrivial_iff_subsingleton.mp hnot.1
    have : Subsingleton (Y.piece i).M := not_nontrivial_iff_subsingleton.mp hnot.2
    exact not_nontrivial ((X.piece i).M × (Y.piece i).M) hi
  rw [lefschetzTrace_eq_sum_of_support_subset (X.prodObj Y) hsubXY,
    lefschetzTrace_eq_sum_of_support_subset X hsubX,
    lefschetzTrace_eq_sum_of_support_subset Y hsubY, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  change (i.negOnePow : R) *
      LinearMap.trace R ((X.piece i).M × (Y.piece i).M)
        ((X.piece i).endo.prodMap (Y.piece i).endo) = _
  rw [LinearMap.trace_prodMap', mul_add]

/-- For bounded-support graded objects `X` and `Y` with degreewise free `R`-modules, every
degree-`k` component of `X.kroneckerTensorObj Y` is a free `R`-module. -/
theorem HasBoundedSupport.kroneckerTensorObj_piece_free
    {X Y : PaperLib.GradedModuleWithEndo.{u} R}
    (hX : X.HasBoundedSupport) (hY : Y.HasBoundedSupport)
    [∀ i : ℤ, Module.Free R (X.piece i).M] [∀ j : ℤ, Module.Free R (Y.piece j).M]
    (k : ℤ) :
    Module.Free R ((X.kroneckerTensorObj Y).piece k).M :=
  ModuleWithEndo.directSumObj_free_of_bddSupport _ (hX.kronecker_summands hY k)

/-- For bounded-support graded objects `X` and `Y` with degreewise finitely generated `R`-modules,
every degree-`k` component of `X.kroneckerTensorObj Y` is finitely generated over `R`. -/
theorem HasBoundedSupport.kroneckerTensorObj_piece_finite
    {X Y : PaperLib.GradedModuleWithEndo.{u} R}
    (hX : X.HasBoundedSupport) (hY : Y.HasBoundedSupport)
    [∀ i : ℤ, Module.Finite R (X.piece i).M] [∀ j : ℤ, Module.Finite R (Y.piece j).M]
    (k : ℤ) :
    Module.Finite R ((X.kroneckerTensorObj Y).piece k).M :=
  PaperLib.ModuleWithEndo.directSumObj_finite_of_bddSupport _ (hX.kronecker_summands hY k)

/-- Degree-`k` operator trace of `X.kroneckerTensorObj Y` expressed as the finite fiber sum of
products of component traces over `(i, j)` in the product of nontrivial supports with `i + j = k`.
-/
theorem HasBoundedSupport.trace_kroneckerTensorObj_piece
    {X Y : PaperLib.GradedModuleWithEndo.{u} R}
    (hX : X.HasBoundedSupport) (hY : Y.HasBoundedSupport)
    [∀ i : ℤ, Module.Free R (X.piece i).M] [∀ i : ℤ, Module.Finite R (X.piece i).M]
    [∀ j : ℤ, Module.Free R (Y.piece j).M] [∀ j : ℤ, Module.Finite R (Y.piece j).M]
    (k : ℤ) :
    LinearMap.trace R ((X.kroneckerTensorObj Y).piece k).M
        ((X.kroneckerTensorObj Y).piece k).endo =
      ∑ q ∈ ((hasBoundedSupport_iff.mp hX).toFinset ×ˢ
          (hasBoundedSupport_iff.mp hY).toFinset).filter (fun q ↦ q.1 + q.2 = k),
        LinearMap.trace R (X.piece q.1).M (X.piece q.1).endo *
          LinearMap.trace R (Y.piece q.2).M (Y.piece q.2).endo := by
  let fk : DegSplitIdx.{u} k → PaperLib.ModuleWithEndo.{u} R := fun p ↦
    (X.piece p.left.down).kroneckerTensorObj (Y.piece p.right.down)
  change LinearMap.trace R (PaperLib.ModuleWithEndo.directSumObj fk).M
      (PaperLib.ModuleWithEndo.directSumObj fk).endo = _
  rw [ModuleWithEndo.trace_directSumObj_of_bddSupport fk (hX.kronecker_summands hY k)]
  let g : {q : ℤ × ℤ // q.1 + q.2 = k} → R := fun q ↦
    LinearMap.trace R (X.piece q.1.1).M (X.piece q.1.1).endo *
      LinearMap.trace R (Y.piece q.1.2).M (Y.piece q.1.2).endo
  have hstep : (∑ᶠ p : DegSplitIdx.{u} k, LinearMap.trace R (fk p).M (fk p).endo) =
      ∑ᶠ q : {q : ℤ × ℤ // q.1 + q.2 = k}, g q := by
    let e : DegSplitIdx.{u} k ≃ {q : ℤ × ℤ // q.1 + q.2 = k} :=
      ⟨fun p ↦ ⟨(p.left.down, p.right.down), p.sum_eq⟩, fun q ↦ ⟨⟨q.1.1⟩, ⟨q.1.2⟩, q.2⟩,
        fun _ ↦ rfl, fun _ ↦ rfl⟩
    have hcongr : (∑ᶠ p : DegSplitIdx.{u} k, LinearMap.trace R (fk p).M (fk p).endo) =
        ∑ᶠ p : DegSplitIdx.{u} k, g (e p) := by
      refine finsum_congr fun p ↦ ?_
      change LinearMap.trace R ((X.piece p.left.down).M ⊗[R] (Y.piece p.right.down).M)
          (TensorProduct.map (X.piece p.left.down).endo (Y.piece p.right.down).endo) = _
      exact LinearMap.trace_tensorProduct'
        (X.piece p.left.down).endo (Y.piece p.right.down).endo
    rw [hcongr, finsum_comp_equiv e]
  rw [hstep]
  let ST := (hasBoundedSupport_iff.mp hX).toFinset ×ˢ (hasBoundedSupport_iff.mp hY).toFinset
  let Fk : Finset {q : ℤ × ℤ // q.1 + q.2 = k} := ST.subtype fun q ↦ q.1 + q.2 = k
  rw [finsum_eq_sum_of_support_subset _ (s := Fk)]
  · refine Finset.sum_bij (fun q _ ↦ q.1) ?_ ?_ ?_ ?_
    · intro q hq; exact Finset.mem_filter.mpr ⟨Finset.mem_subtype.mp hq, q.2⟩
    · intro _ _ _ _ h; exact Subtype.ext h
    · intro q hq
      rcases Finset.mem_filter.mp hq with ⟨hqST, hqk⟩
      exact ⟨⟨q, hqk⟩, Finset.mem_subtype.mpr hqST, rfl⟩
    · intro _ _; rfl
  · intro q hq
    rw [Function.mem_support] at hq
    rw [Finset.mem_coe, Finset.mem_subtype, Finset.mem_product,
      Set.Finite.mem_toFinset, Set.Finite.mem_toFinset]
    refine ⟨?_, ?_⟩
    · by_contra hnt1
      have : Subsingleton (X.piece q.1.1).M := not_nontrivial_iff_subsingleton.mp hnt1
      exact hq (by dsimp [g]; rw [trace_eq_zero_of_subsingleton (X.piece q.1.1).endo, zero_mul])
    · by_contra hnt2
      have : Subsingleton (Y.piece q.1.2).M := not_nontrivial_iff_subsingleton.mp hnt2
      exact hq (by dsimp [g]; rw [trace_eq_zero_of_subsingleton (Y.piece q.1.2).endo, mul_zero])

/-- **Graded Künneth Lefschetz Multiplicativity**: for bounded-support $\mathbb{Z}$-graded objects
`X` and `Y` whose degree components are finite free `R`-modules, the alternating Lefschetz trace of
their graded Kronecker tensor product equals the product of their alternating Lefschetz traces:
`lefschetzTrace (X.kroneckerTensorObj Y) = lefschetzTrace X * lefschetzTrace Y`. -/
theorem HasBoundedSupport.lefschetzTrace_kroneckerTensorObj
    {X Y : PaperLib.GradedModuleWithEndo.{u} R}
    (hX : X.HasBoundedSupport) (hY : Y.HasBoundedSupport)
    [∀ i : ℤ, Module.Free R (X.piece i).M] [∀ i : ℤ, Module.Finite R (X.piece i).M]
    [∀ j : ℤ, Module.Free R (Y.piece j).M] [∀ j : ℤ, Module.Finite R (Y.piece j).M] :
    lefschetzTrace (X.kroneckerTensorObj Y) = lefschetzTrace X * lefschetzTrace Y := by
  let S := (hasBoundedSupport_iff.mp hX).toFinset
  let T := (hasBoundedSupport_iff.mp hY).toFinset
  let ST := S ×ˢ T
  let K : Finset ℤ := ST.image fun q ↦ q.1 + q.2
  have hsubK : {k : ℤ | Nontrivial ((X.kroneckerTensorObj Y).piece k).M} ⊆ (K : Set ℤ) := by
    intro k hk
    obtain ⟨p, hp⟩ := (PaperLib.ModuleWithEndo.nontrivial_directSumObj_iff _).mp hk
    have hpX : Nontrivial (X.piece p.left.down).M := by
      by_contra h1
      have : Subsingleton (X.piece p.left.down).M := not_nontrivial_iff_subsingleton.mp h1
      exact not_nontrivial _ hp
    have hpY : Nontrivial (Y.piece p.right.down).M := by
      by_contra h2
      have : Subsingleton (Y.piece p.right.down).M := not_nontrivial_iff_subsingleton.mp h2
      exact not_nontrivial _ hp
    rw [Finset.mem_coe]
    refine Finset.mem_image.mpr
      ⟨(p.left.down, p.right.down), Finset.mem_product.mpr ⟨?_, ?_⟩, p.sum_eq⟩
    · exact (Set.Finite.mem_toFinset (hasBoundedSupport_iff.mp hX)).mpr hpX
    · exact (Set.Finite.mem_toFinset (hasBoundedSupport_iff.mp hY)).mpr hpY
  rw [lefschetzTrace_eq_sum_of_support_subset (X.kroneckerTensorObj Y) hsubK]
  have hfiber :
      (∑ k ∈ K, (k.negOnePow : R) *
          LinearMap.trace R ((X.kroneckerTensorObj Y).piece k).M
            ((X.kroneckerTensorObj Y).piece k).endo) =
        ∑ k ∈ K, ∑ q ∈ ST.filter (fun q ↦ q.1 + q.2 = k),
          ((q.1.negOnePow : R) * LinearMap.trace R (X.piece q.1).M (X.piece q.1).endo) *
            ((q.2.negOnePow : R) * LinearMap.trace R (Y.piece q.2).M (Y.piece q.2).endo) := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [HasBoundedSupport.trace_kroneckerTensorObj_piece hX hY k, Finset.mul_sum]
    refine Finset.sum_congr rfl fun q hq ↦ ?_
    have hqk : q.1 + q.2 = k := (Finset.mem_filter.mp hq).2
    have hsign : (k.negOnePow : R) = (q.1.negOnePow : R) * (q.2.negOnePow : R) := by
      rw [← hqk, Int.negOnePow_add, Units.val_mul, Int.cast_mul]
    rw [hsign]
    ring
  rw [hfiber, Finset.sum_fiberwise_of_maps_to (fun _ hq ↦ Finset.mem_image_of_mem _ hq),
    HasBoundedSupport.lefschetzTrace_eq_sum hX,
    HasBoundedSupport.lefschetzTrace_eq_sum hY, Finset.sum_mul_sum, ← Finset.sum_product']

end GradedModuleWithEndo

end GradedModuleLefschetz
