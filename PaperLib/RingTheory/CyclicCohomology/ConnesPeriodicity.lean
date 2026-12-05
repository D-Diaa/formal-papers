module

public import TauCeti.RingTheory.CyclicCohomology.EvenPairing.Basic
public import TauCeti.RingTheory.CyclicCohomology.GroundRing
public import TauCeti.RingTheory.CyclicCohomology.Periodicity.Comparison

import PaperLib.RingTheory.CyclicCohomology.MatrixMorita

/-!
# Connes' Explicit Periodicity Operator `S` and Bicomplex Comparison

Directly on cyclic cochains, Connes' periodicity operator `S : HCⁿ(A; M) → HCⁿ⁺²(A; M)` preserves
pairings with idempotents and sends a degree-zero trace `τ` to `(a₀, a₁, a₂) ↦ τ(a₀ a₁ a₂)`. This
module constructs `unnormalizedCyclicRowHomotopy`, `rawConnesPeriodicity`,
`integralConnesPeriodicity`, `integralCyclicPeriodicity`, and `connesPeriodicityCocycles`, proves
the denominator-free horizontal splitting, cyclic defect, scaled coboundary commutation, trace and
idempotent evaluations, the integral bicomplex comparison with
`TauCeti.cyclicTotalHomologyPeriodicity`, descent to `cyclicCohomology.periodicityOfIsUnit` when
`n = 0 ∨ IsUnit (n : R)`, SBI exactness at `HCⁿ` and `HCⁿ⁺²`, invariance of
`cyclicCohomology.evenPairing`, compatibility with `matrixCochainExtension` and
`cyclicCohomology.matrixExtension`, and a non-vacuity witness on `ℚ`.

## Main declarations

* `TauCeti.unnormalizedCyclicRowHomotopy`, `TauCeti.rawConnesPeriodicity`,
  `TauCeti.integralConnesPeriodicity`, `TauCeti.integralCyclicPeriodicity`,
  `TauCeti.connesPeriodicityCocycles`.
* `TauCeti.one_sub_cyclicOperator_mul_unnormalizedCyclicRowHomotopy`,
  `TauCeti.unnormalizedCyclicRowHomotopy_mul_one_sub_cyclicOperator`,
  `TauCeti.hochschildCoboundary_integralConnesPeriodicity`,
  `TauCeti.smul_hochschildCoboundary_integralConnesPeriodicity`,
  `TauCeti.smul_connesPeriodicityCocycles_coboundary`.
* `TauCeti.smul_cyclicTotalHomologyPeriodicity_homologyMap_mk`,
  `TauCeti.cyclicCohomology.periodicityOfIsUnit`, `TauCeti.cyclicCohomology.periodicityZero`,
  `TauCeti.cyclicCohomology.periodicityOne`, `TauCeti.cyclicCohomology.periodicityOfRat`.
* `TauCeti.cyclicCohomology.exact_connesB_periodicityOfIsUnit`,
  `TauCeti.cyclicCohomology.exact_periodicityOfIsUnit_toHochschild`,
  `TauCeti.cyclicCohomology.evenPairing_periodicity`,
  `TauCeti.cyclicCohomology.matrixExtension_periodicity`,
  `TauCeti.cyclicCohomology.periodicityZero_rat_ne_zero`.
-/

public section

noncomputable section

open CategoryTheory
open scoped BigOperators
namespace TauCeti

universe u
section UnnormalizedRowHomotopy
variable (R A M : Type*) [Semiring R] [AddCommMonoid A] [Module R A] [AddCommGroup M]
  [Module R M] [SMulCommClass R R M]

/-- The unnormalized cyclic row homotopy `H̃ₙ = ∑_{j=0}^n ∑_{k=0}^{j-1} λₙ^k` on `M`-valued
`n`-cochains of `A`. -/
def unnormalizedCyclicRowHomotopy (n : ℕ) :
    Module.End R (MultilinearMap (RingHom.id R) (fun _ : Fin (n + 1) ↦ A) M) :=
  ∑ j ∈ Finset.range (n + 1), ∑ k ∈ Finset.range j, cyclicOperator R A M n ^ k

/-- Explicit double-sum formula for `TauCeti.unnormalizedCyclicRowHomotopy`. -/
theorem unnormalizedCyclicRowHomotopy_def (n : ℕ) :
    unnormalizedCyclicRowHomotopy R A M n =
      ∑ j ∈ Finset.range (n + 1), ∑ k ∈ Finset.range j, cyclicOperator R A M n ^ k := (rfl)
variable {R A M} {n : ℕ}

/-- Pointwise evaluation of `TauCeti.unnormalizedCyclicRowHomotopy` on a cochain `φ` and `a`. -/
theorem unnormalizedCyclicRowHomotopy_apply
    (φ : MultilinearMap (RingHom.id R) (fun _ : Fin (n + 1) ↦ A) M) (a : Fin (n + 1) → A) :
    unnormalizedCyclicRowHomotopy R A M n φ a =
      ∑ j ∈ Finset.range (n + 1), ∑ k ∈ Finset.range j,
        (-1 : ℤ) ^ (n * k) • φ (a ∘ (finRotate (n + 1) ^ k).symm) := by
  simp [unnormalizedCyclicRowHomotopy_def, LinearMap.sum_apply, cyclicOperator_pow_apply]

/-- In degree `0`, `unnormalizedCyclicRowHomotopy` vanishes. -/
@[simp]
theorem unnormalizedCyclicRowHomotopy_zero : unnormalizedCyclicRowHomotopy R A M 0 = 0 := by
  simp [unnormalizedCyclicRowHomotopy_def]

/-- In degree `1`, `unnormalizedCyclicRowHomotopy` is the identity endomorphism. -/
@[simp]
theorem unnormalizedCyclicRowHomotopy_one : unnormalizedCyclicRowHomotopy R A M 1 = 1 := by
  simp [unnormalizedCyclicRowHomotopy_def, Finset.sum_range_succ]
end UnnormalizedRowHomotopy
section HorizontalSplitting
variable (R A M : Type*) [CommSemiring R] [AddCommMonoid A] [Module R A] [AddCommGroup M]
  [Module R M]

/-- When `n + 1` is invertible in `R`, `TauCeti.cyclicRowHomotopy` is `⅟(n + 1)` times
`TauCeti.unnormalizedCyclicRowHomotopy`. -/
theorem cyclicRowHomotopy_eq_invOf_smul_unnormalizedCyclicRowHomotopy
    (n : ℕ) [Invertible (n + 1 : R)] :
    cyclicRowHomotopy R A M n = ⅟(n + 1 : R) • unnormalizedCyclicRowHomotopy R A M n :=
  cyclicRowHomotopy_def R A M n

/-- Denominator-free left horizontal splitting `(1 - λₙ) H̃ₙ = (n + 1) • 1 - Nₙ`. -/
theorem one_sub_cyclicOperator_mul_unnormalizedCyclicRowHomotopy (n : ℕ) :
    (1 - cyclicOperator R A M n) * unnormalizedCyclicRowHomotopy R A M n =
      (n + 1 : R) • 1 - cyclicNorm R A M n := by
  rw [unnormalizedCyclicRowHomotopy_def, Finset.mul_sum]
  simp only [mul_neg_geom_sum, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_range, ← cyclicNorm_def]
  rw [← Nat.cast_smul_eq_nsmul R, Nat.cast_add, Nat.cast_one]

/-- Denominator-free right horizontal splitting `H̃ₙ (1 - λₙ) = (n + 1) • 1 - Nₙ`. -/
theorem unnormalizedCyclicRowHomotopy_mul_one_sub_cyclicOperator (n : ℕ) :
    unnormalizedCyclicRowHomotopy R A M n * (1 - cyclicOperator R A M n) =
      (n + 1 : R) • 1 - cyclicNorm R A M n := by
  rw [unnormalizedCyclicRowHomotopy_def, Finset.sum_mul]
  simp only [geom_sum_mul_neg, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_range, ← cyclicNorm_def]
  rw [← Nat.cast_smul_eq_nsmul R, Nat.cast_add, Nat.cast_one]
variable {R A M} {n : ℕ}

/-- Elementwise left horizontal splitting `(1 - λₙ) (H̃ₙ ψ) = (n + 1) • ψ - Nₙ ψ`. -/
theorem one_sub_cyclicOperator_apply_unnormalizedCyclicRowHomotopy
    (ψ : MultilinearMap (RingHom.id R) (fun _ : Fin (n + 1) ↦ A) M) :
    (1 - cyclicOperator R A M n) (unnormalizedCyclicRowHomotopy R A M n ψ) =
      (n + 1 : R) • ψ - cyclicNorm R A M n ψ := by
  simpa only [mul_apply_eq_comp, LinearMap.sub_apply, LinearMap.smul_apply, one_apply_eq_self] using
    LinearMap.congr_fun (one_sub_cyclicOperator_mul_unnormalizedCyclicRowHomotopy R A M n) ψ

/-- Elementwise right horizontal splitting `H̃ₙ ((1 - λₙ) ψ) = (n + 1) • ψ - Nₙ ψ`. -/
theorem unnormalizedCyclicRowHomotopy_apply_one_sub_cyclicOperator
    (ψ : MultilinearMap (RingHom.id R) (fun _ : Fin (n + 1) ↦ A) M) :
    unnormalizedCyclicRowHomotopy R A M n ((1 - cyclicOperator R A M n) ψ) =
      (n + 1 : R) • ψ - cyclicNorm R A M n ψ := by
  simpa only [mul_apply_eq_comp, LinearMap.sub_apply, LinearMap.smul_apply, one_apply_eq_self] using
    LinearMap.congr_fun (unnormalizedCyclicRowHomotopy_mul_one_sub_cyclicOperator R A M n) ψ
end HorizontalSplitting
section PeriodicityOperators
variable (R : Type*) (A : Type u) (M : Type*) [Semiring R] [NonUnitalNonAssocSemiring A]
  [Module R A] [IsScalarTower R A A] [SMulCommClass R A A] [AddCommGroup M] [Module R M]
  [SMulCommClass R R M]

/-- The raw periodicity operator `Sₙʳᵃʷ = bₙ₊₁ ∘ H̃ₙ₊₁ ∘ b'ₙ : Cⁿ(A; M) →ₗ[R] Cⁿ⁺²(A; M)`. -/
def rawConnesPeriodicity (n : ℕ) :
    MultilinearMap (RingHom.id R) (fun _ : Fin (n + 1) ↦ A) M →ₗ[R]
      MultilinearMap (RingHom.id R) (fun _ : Fin (n + 3) ↦ A) M :=
  hochschildCoboundary R A M (n + 1) ∘ₗ
    unnormalizedCyclicRowHomotopy R A M (n + 1) ∘ₗ barCoboundary R A M n

/-- Explicit composite formula for `TauCeti.rawConnesPeriodicity`. -/
theorem rawConnesPeriodicity_def (n : ℕ) :
    rawConnesPeriodicity R A M n =
      hochschildCoboundary R A M (n + 1) ∘ₗ
        unnormalizedCyclicRowHomotopy R A M (n + 1) ∘ₗ barCoboundary R A M n := (rfl)

variable {R A M} in
/-- Pointwise evaluation of `rawConnesPeriodicity` as `bₙ₊₁ ∘ H̃ₙ₊₁ ∘ b'ₙ`. -/
@[simp, grind =]
theorem rawConnesPeriodicity_apply {n : ℕ}
    (φ : MultilinearMap (RingHom.id R) (fun _ : Fin (n + 1) ↦ A) M) :
    rawConnesPeriodicity R A M n φ =
      hochschildCoboundary R A M (n + 1)
        (unnormalizedCyclicRowHomotopy R A M (n + 1) (barCoboundary R A M n φ)) := (rfl)

/-- The integral cyclic periodicity operator `S̃ₙ = Nₙ₊₂ ∘ Sₙʳᵃʷ : Cⁿ(A; M) →ₗ[R] Cⁿ⁺²(A; M)`. -/
def integralConnesPeriodicity (n : ℕ) :
    MultilinearMap (RingHom.id R) (fun _ : Fin (n + 1) ↦ A) M →ₗ[R]
      MultilinearMap (RingHom.id R) (fun _ : Fin (n + 3) ↦ A) M :=
  cyclicNorm R A M (n + 2) ∘ₗ rawConnesPeriodicity R A M n

/-- Explicit composite formula for `TauCeti.integralConnesPeriodicity`. -/
theorem integralConnesPeriodicity_def (n : ℕ) :
    integralConnesPeriodicity R A M n =
      cyclicNorm R A M (n + 2) ∘ₗ rawConnesPeriodicity R A M n := (rfl)

variable {R A M} in
/-- Evaluating `TauCeti.integralConnesPeriodicity` applies `Nₙ₊₂` to `rawConnesPeriodicity`. -/
theorem integralConnesPeriodicity_apply {n : ℕ}
    (φ : MultilinearMap (RingHom.id R) (fun _ : Fin (n + 1) ↦ A) M) :
    integralConnesPeriodicity R A M n φ =
      cyclicNorm R A M (n + 2) (rawConnesPeriodicity R A M n φ) := (rfl)

variable {R A M} in
/-- The integral periodicity operator `S̃ₙ` always lands in the cyclic `(n + 2)`-cochains. -/
theorem integralConnesPeriodicity_mem_cyclicCochains {n : ℕ}
    (φ : MultilinearMap (RingHom.id R) (fun _ : Fin (n + 1) ↦ A) M) :
    integralConnesPeriodicity R A M n φ ∈ cyclicCochains R A M (n + 2) :=
  cyclicNorm_mem_cyclicCochains _

/-- The integral cyclic periodicity operator restricted to cyclic cochains,
`C_λⁿ(A; M) →ₗ[R] C_λⁿ⁺²(A; M)`. -/
def integralCyclicPeriodicity (n : ℕ) :
    cyclicCochains R A M n →ₗ[R] cyclicCochains R A M (n + 2) :=
  LinearMap.codRestrict (cyclicCochains R A M (n + 2))
    (integralConnesPeriodicity R A M n ∘ₗ (cyclicCochains R A M n).subtype)
    fun φ ↦ integralConnesPeriodicity_mem_cyclicCochains φ.1

/-- Explicit `codRestrict` formula for `TauCeti.integralCyclicPeriodicity`. -/
theorem integralCyclicPeriodicity_def (n : ℕ) :
    integralCyclicPeriodicity R A M n =
      LinearMap.codRestrict (cyclicCochains R A M (n + 2))
        (integralConnesPeriodicity R A M n ∘ₗ (cyclicCochains R A M n).subtype)
        fun φ ↦ integralConnesPeriodicity_mem_cyclicCochains φ.1 := (rfl)

variable {R A M} in
/-- Coercing `integralCyclicPeriodicity R A M n φ` to a multilinear map yields
`integralConnesPeriodicity R A M n φ`. -/
@[simp, grind =]
theorem coe_integralCyclicPeriodicity_apply {n : ℕ} (φ : cyclicCochains R A M n) :
    (integralCyclicPeriodicity R A M n φ :
      MultilinearMap (RingHom.id R) (fun _ : Fin (n + 3) ↦ A) M) =
      integralConnesPeriodicity R A M n φ := (rfl)
end PeriodicityOperators
section CochainIdentities
variable {R : Type*} {A : Type u} {M : Type*} [CommRing R] [NonUnitalSemiring A] [Module R A]
  [IsScalarTower R A A] [SMulCommClass R A A] [AddCommGroup M] [Module R M] {n : ℕ}

/-- Cyclic defect of `Sₙʳᵃʷ`: on any cyclic `n`-cochain `φ`,
`(1 - λₙ₊₂) (Sₙʳᵃʷ φ) = -(n + 1) • b'ₙ₊₁ (bₙ φ)`. -/
theorem one_sub_cyclicOperator_rawConnesPeriodicity
    {φ : MultilinearMap (RingHom.id R) (fun _ : Fin (n +
      1) ↦ A) M} (hφ : φ ∈ cyclicCochains R A M n) :
    (1 - cyclicOperator R A M (n + 2)) (rawConnesPeriodicity R A M n φ) =
      -((n + 1 : R) • barCoboundary R A M (n + 1) (hochschildCoboundary R A M n φ)) := by
  have hcomm := LinearMap.congr_fun
    (one_sub_cyclicOperator_comp_hochschildCoboundary R A M (n + 1))
    (unnormalizedCyclicRowHomotopy R A M (n + 1) (barCoboundary R A M n φ))
  have hN := LinearMap.congr_fun (hochschildCoboundary_comp_cyclicNorm R A M n).symm φ
  simp only [LinearMap.comp_apply] at hcomm hN
  rw [rawConnesPeriodicity_apply, hcomm,
    one_sub_cyclicOperator_apply_unnormalizedCyclicRowHomotopy, map_sub, map_smul,
    barCoboundary_barCoboundary, smul_zero, zero_sub, hN,
    cyclicNorm_apply_of_mem_cyclicCochains hφ, map_smul, map_smul]

/-- When `φ` is a cyclic `n`-cochain with `bₙ φ = 0`, `rawConnesPeriodicity R A M n φ` is a cyclic
`(n + 2)`-cochain. -/
theorem rawConnesPeriodicity_mem_cyclicCochains
    {φ : MultilinearMap (RingHom.id R) (fun _ : Fin (n + 1) ↦ A) M}
    (hφ : φ ∈ cyclicCochains R A M n) (hbφ : hochschildCoboundary R A M n φ = 0) :
    rawConnesPeriodicity R A M n φ ∈ cyclicCochains R A M (n + 2) := by
  rw [← ker_one_sub_cyclicOperator, LinearMap.mem_ker,
    one_sub_cyclicOperator_rawConnesPeriodicity hφ, hbφ, map_zero, smul_zero, neg_zero]

/-- The raw periodicity operator always produces a Hochschild cocycle: `bₙ₊₂ (Sₙʳᵃʷ φ) = 0`. -/
theorem hochschildCoboundary_rawConnesPeriodicity
    (φ : MultilinearMap (RingHom.id R) (fun _ : Fin (n + 1) ↦ A) M) :
    hochschildCoboundary R A M (n + 2) (rawConnesPeriodicity R A M n φ) = 0 := by
  rw [rawConnesPeriodicity_apply, hochschildCoboundary_hochschildCoboundary]

/-- On a cyclic `n`-cocycle `φ`, `rawConnesPeriodicity` lands in `cyclicCocycles R A M (n + 2)`. -/
theorem rawConnesPeriodicity_mem_cyclicCocycles (φ : cyclicCocycles R A M n) :
    (⟨rawConnesPeriodicity R A M n φ.1.1,
      rawConnesPeriodicity_mem_cyclicCochains φ.1.2
        ((mem_cyclicCocycles_iff R A M).1 φ.2)⟩ : cyclicCochains R A M (n + 2)) ∈
      cyclicCocycles R A M (n + 2) :=
  (mem_cyclicCocycles_iff R A M).2 (hochschildCoboundary_rawConnesPeriodicity φ.1.1)

/-- On a cyclic `n`-cocycle `φ`, `S̃ₙ φ = (n + 3) • Sₙʳᵃʷ φ`. -/
theorem integralConnesPeriodicity_apply_of_mem_cyclicCocycles
    {φ : MultilinearMap (RingHom.id R) (fun _ : Fin (n + 1) ↦ A) M}
    (hφ : φ ∈ cyclicCochains R A M n) (hbφ : hochschildCoboundary R A M n φ = 0) :
    integralConnesPeriodicity R A M n φ = (n + 3 : R) • rawConnesPeriodicity R A M n φ := by
  have hcyc : rawConnesPeriodicity R A M n φ ∈ cyclicCochains R A M (n + 2) :=
    rawConnesPeriodicity_mem_cyclicCochains hφ hbφ
  rw [integralConnesPeriodicity_apply, cyclicNorm_apply_of_mem_cyclicCochains hcyc]
  congr 1; push_cast; ring

variable (R A M) in
/-- Connes' cocycle periodicity operator `Sₙᶜᵒᶜ : Z_λⁿ(A; M) →ₗ[R] Z_λⁿ⁺²(A; M)`, obtained by
restricting `rawConnesPeriodicity` to cyclic cocycles. -/
def connesPeriodicityCocycles (n : ℕ) :
    cyclicCocycles R A M n →ₗ[R] cyclicCocycles R A M (n + 2) where
  toFun φ :=
    ⟨⟨rawConnesPeriodicity R A M n φ.1.1,
        rawConnesPeriodicity_mem_cyclicCochains φ.1.2 ((mem_cyclicCocycles_iff R A M).1 φ.2)⟩,
      rawConnesPeriodicity_mem_cyclicCocycles φ⟩
  map_add' φ ψ := Subtype.ext <| Subtype.ext <| map_add (rawConnesPeriodicity R A M n) φ.1.1 ψ.1.1
  map_smul' c φ := Subtype.ext <| Subtype.ext <| map_smul (rawConnesPeriodicity R A M n) c φ.1.1

/-- Coercing `connesPeriodicityCocycles R A M n φ` to a multilinear map yields
`rawConnesPeriodicity R A M n φ.1.1`. -/
@[simp, grind =]
theorem coe_connesPeriodicityCocycles_apply (φ : cyclicCocycles R A M n) :
    ((connesPeriodicityCocycles R A M n φ : cyclicCochains R A M (n + 2)) :
      MultilinearMap (RingHom.id R) (fun _ : Fin (n + 3) ↦ A) M) =
      rawConnesPeriodicity R A M n φ.1.1 := (rfl)

/-- On bundled cyclic cocycles, `integralCyclicPeriodicity` equals `(n + 3)` times
`connesPeriodicityCocycles`. -/
theorem integralCyclicPeriodicity_apply_cocycle (φ : cyclicCocycles R A M n) :
    integralCyclicPeriodicity R A M n φ.1 =
      (n + 3 : R) • (connesPeriodicityCocycles R A M n φ : cyclicCochains R A M (n + 2)) := by
  apply Subtype.ext
  rw [coe_integralCyclicPeriodicity_apply, Submodule.coe_smul, coe_connesPeriodicityCocycles_apply]
  exact integralConnesPeriodicity_apply_of_mem_cyclicCocycles φ.1.2
    ((mem_cyclicCocycles_iff R A M).1 φ.2)

/-- Exact coboundary formula for the integral periodicity operator on a cyclic `n`-cochain `φ`:
`bₙ₊₂ (S̃ₙ φ) = (n + 1) • Sₙ₊₁ʳᵃʷ (bₙ φ)`. -/
theorem hochschildCoboundary_integralConnesPeriodicity
    {φ : MultilinearMap (RingHom.id R) (fun _ : Fin (n +
      1) ↦ A) M} (hφ : φ ∈ cyclicCochains R A M n) :
    hochschildCoboundary R A M (n + 2) (integralConnesPeriodicity R A M n φ) =
      (n + 1 : R) • rawConnesPeriodicity R A M (n + 1) (hochschildCoboundary R A M n φ) := by
  have hsplit := unnormalizedCyclicRowHomotopy_apply_one_sub_cyclicOperator
    (n := n + 2) (rawConnesPeriodicity R A M n φ)
  rw [one_sub_cyclicOperator_rawConnesPeriodicity hφ, map_neg, map_smul,
    ← integralConnesPeriodicity_apply] at hsplit
  have heq : integralConnesPeriodicity R A M n φ =
      ((n + 2 : ℕ) + 1 : R) • rawConnesPeriodicity R A M n φ +
        (n + 1 : R) • unnormalizedCyclicRowHomotopy R A M (n + 2)
          (barCoboundary R A M (n + 1) (hochschildCoboundary R A M n φ)) := by
    calc integralConnesPeriodicity R A M n φ
        = ((n + 2 : ℕ) + 1 : R) • rawConnesPeriodicity R A M n φ -
            (((n + 2 : ℕ) + 1 : R) • rawConnesPeriodicity R A M n φ -
              integralConnesPeriodicity R A M n φ) := by abel
      _ = _ := by rw [← hsplit, sub_neg_eq_add]
  rw [heq, map_add, map_smul, hochschildCoboundary_rawConnesPeriodicity, smul_zero, zero_add,
    map_smul, rawConnesPeriodicity_apply]

/-- Scaled coboundary commutation law on cyclic `n`-cochains:
`(n + 4) • bₙ₊₂ (S̃ₙ φ) = (n + 1) • S̃ₙ₊₁ (bₙ φ)`. -/
theorem smul_hochschildCoboundary_integralConnesPeriodicity
    {φ : MultilinearMap (RingHom.id R) (fun _ : Fin (n +
      1) ↦ A) M} (hφ : φ ∈ cyclicCochains R A M n) :
    (n + 4 : R) • hochschildCoboundary R A M (n + 2) (integralConnesPeriodicity R A M n φ) =
      (n + 1 : R) • integralConnesPeriodicity R A M (n + 1) (hochschildCoboundary R A M n φ) := by
  have hb_cyc : hochschildCoboundary R A M n φ ∈ cyclicCochains R A M (n + 1) :=
    hochschildCoboundary_mem_cyclicCochains R A M hφ
  rw [hochschildCoboundary_integralConnesPeriodicity hφ,
    integralConnesPeriodicity_apply_of_mem_cyclicCocycles hb_cyc
      (hochschildCoboundary_hochschildCoboundary R A M φ),
    smul_smul, smul_smul, mul_comm]
  congr 2; push_cast; ring

/-- For any cyclic `m`-cochain `η`, `(m + 1) • Sₘ₊₁ᶜᵒᶜ (bₘ η) = bₘ₊₂ (S̃ₘ η)`. -/
theorem smul_connesPeriodicityCocycles_coboundary {m : ℕ} (η : cyclicCochains R A M m) :
    (m + 1 : R) •
        (connesPeriodicityCocycles R A M (m + 1)
          ⟨cyclicHochschildCoboundary R A M m η,
            cyclicCoboundaries_le_cyclicCocycles R A M (m + 1)
              ((mem_cyclicCoboundaries_succ_iff R A M).2 ⟨η, rfl⟩)⟩ :
          cyclicCochains R A M (m + 3)) =
      cyclicHochschildCoboundary R A M (m + 2) (integralCyclicPeriodicity R A M m η) := by
  apply Subtype.ext
  rw [Submodule.coe_smul, coe_connesPeriodicityCocycles_apply,
    coe_cyclicHochschildCoboundary_apply, coe_cyclicHochschildCoboundary_apply,
    coe_integralCyclicPeriodicity_apply, hochschildCoboundary_integralConnesPeriodicity η.2]

/-- For any cyclic `m`-cochain `η`, `(m + 1) • Sₘ₊₁ᶜᵒᶜ (bₘ η)` lies in
`cyclicCoboundaries R A M (m + 3)`. -/
theorem smul_connesPeriodicityCocycles_coboundary_mem {m : ℕ} (η : cyclicCochains R A M m) :
    (m + 1 : R) •
        (connesPeriodicityCocycles R A M (m + 1)
          ⟨cyclicHochschildCoboundary R A M m η,
            cyclicCoboundaries_le_cyclicCocycles R A M (m + 1)
              ((mem_cyclicCoboundaries_succ_iff R A M).2 ⟨η, rfl⟩)⟩ :
          cyclicCochains R A M (m + 3)) ∈
      cyclicCoboundaries R A M (m + 3) := by
  rw [smul_connesPeriodicityCocycles_coboundary]
  exact (mem_cyclicCoboundaries_succ_iff R A M).2 ⟨integralCyclicPeriodicity R A M m η, rfl⟩

/-- Degree-zero trace evaluation: for any trace `φ ∈ Z_λ⁰(A; M)` and `a₀, a₁, a₂ ∈ A`,
`(S₀ᶜᵒᶜ φ)(a₀, a₁, a₂) = φ(a₀ a₁ a₂)`. -/
theorem connesPeriodicityCocycles_zero_apply
    (φ : cyclicCocycles R A M 0) (a : Fin 3 → A) :
    ((connesPeriodicityCocycles R A M 0 φ : cyclicCochains R A M 2) :
        MultilinearMap (RingHom.id R) (fun _ : Fin 3 ↦ A) M) a =
      (φ : MultilinearMap (RingHom.id R) (fun _ : Fin 1 ↦ A) M) (fun _ ↦ a 0 * a 1 * a 2) := by
  have htr := (mem_cyclicCocycles_zero_iff R A M).1 φ.2
  have hb0 (x : Fin 2 → A) :
      barCoboundary R A M 0 φ.1.1 x =
        (φ : MultilinearMap (RingHom.id R) (fun _ : Fin 1 ↦ A) M) (fun _ ↦ x 0 * x 1) := by
    have h0 : Fin.contractNth (0 : Fin 2) (· * ·) x = fun _ ↦ x 0 * x 1 := by
      funext k; fin_cases k; rfl
    rw [barCoboundary_apply, Fin.sum_univ_one]
    simp only [Fin.val_zero, pow_zero, one_smul, Fin.castSucc_zero, h0]
  rw [coe_connesPeriodicityCocycles_apply, rawConnesPeriodicity_apply,
    unnormalizedCyclicRowHomotopy_one, one_apply_eq_self, hochschildCoboundary_one_apply,
    hb0, hb0, hb0]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  rw [mul_assoc (a 2) (a 0) (a 1), htr (a 2) (a 0 * a 1), ← mul_assoc (a 0) (a 1) (a 2),
    sub_self, zero_add]

private lemma double_sum_neg_one_pow_even (m : ℕ) :
    ∑ j ∈ Finset.range (2 * m + 2), ∑ k ∈ Finset.range j, (-1 : ℤ) ^ k = ((m + 1 : ℕ) : ℤ) := by
  induction m with
  | zero => decide
  | succ d ih =>
    rw [show 2 * (d + 1) + 2 = (2 * d + 2) + 2 by omega, Finset.sum_range_succ,
      Finset.sum_range_succ, ih, neg_one_geom_sum, neg_one_geom_sum]
    have he1 : Even (2 * d + 2) := ⟨d + 1, by omega⟩
    have he2 : ¬Even (2 * d + 2 + 1) := by simp [Nat.even_add_one, he1]
    rw [ite_eq_left he1, ite_eq_right he2]
    omega

/-- Constant-idempotent evaluation in even degree: for any `(2m)`-cochain `φ` and idempotent
`e ∈ A`, `(S₂ₘʳᵃʷ φ)(e, …, e) = (m + 1) • φ(e, …, e)`. -/
theorem rawConnesPeriodicity_even_apply_const_of_isIdempotentElem
    (m : ℕ) (φ : MultilinearMap (RingHom.id R) (fun _ : Fin (2 * m + 1) ↦ A) M)
    {e : A} (he : IsIdempotentElem e) :
    rawConnesPeriodicity R A M (2 * m) φ (fun _ ↦ e) = (m + 1 : R) • φ (fun _ ↦ e) := by
  have hb' : barCoboundary R A M (2 * m) φ (fun _ ↦ e) = φ (fun _ ↦ e) := by
    simp only [barCoboundary_apply, ← hochschildFace_castSucc,
      hochschildFace_const_of_isIdempotentElem he, ← Finset.sum_smul]
    rw [Fin.sum_univ_eq_sum_range (fun i ↦ (-1 : ℤ) ^ i) (2 * m + 1), neg_one_geom_sum]
    simp
  have hodd : ¬Even (2 * m + 1) := by simp
  rw [rawConnesPeriodicity_apply, hochschildCoboundary_apply_const_of_isIdempotentElem _ he,
    ite_eq_right hodd, unnormalizedCyclicRowHomotopy_def]
  simp only [LinearMap.sum_apply, sum_apply, cyclicOperator_pow_apply]
  have hrot (k : ℕ) :
      ((fun _ : Fin (2 * m + 2) ↦ e) ∘ (finRotate (2 * m + 2) ^ k).symm) = fun _ ↦ e := rfl
  have hsign (k : ℕ) : (-1 : ℤ) ^ ((2 * m + 1) * k) = (-1 : ℤ) ^ k := by
    rw [show (2 * m + 1) * k = 2 * (m * k) + k by ring, pow_add, pow_mul, neg_one_sq, one_pow,
      one_mul]
  simp only [hrot, hb', hsign, ← Finset.sum_smul]
  rw [double_sum_neg_one_pow_even, natCast_zsmul, ← Nat.cast_smul_eq_nsmul R,
    Nat.cast_add, Nat.cast_one]

/-- Constant-idempotent evaluation on cyclic `(2m)`-cocycles: for `φ ∈ Z_λ²ᵐ(A; M)` and an
idempotent `e ∈ A`, `(S₂ₘᶜᵒᶜ φ)(e, …, e) = (m + 1) • φ(e, …, e)`. -/
theorem connesPeriodicityCocycles_even_apply_const_of_isIdempotentElem
    (m : ℕ) (φ : cyclicCocycles R A M (2 * m)) {e : A} (he : IsIdempotentElem e) :
    ((connesPeriodicityCocycles R A M (2 * m) φ : cyclicCochains R A M (2 * m + 2)) :
        MultilinearMap (RingHom.id R) (fun _ : Fin (2 * m + 3) ↦ A) M) (fun _ ↦ e) =
      (m + 1 : R) • (φ : MultilinearMap (RingHom.id R) (fun _ : Fin (2 * m +
        1) ↦ A) M) (fun _ ↦ e) := by
  rw [coe_connesPeriodicityCocycles_apply]
  exact rawConnesPeriodicity_even_apply_const_of_isIdempotentElem m φ.1.1 he
end CochainIdentities
section MatrixCochains
variable {R A M : Type*} [AddCommGroup M] (ι : Type*) [Fintype ι] (n : ℕ)
section AddCommMonoid
variable [Semiring R] [AddCommMonoid A] [Module R A] [Module R M] [SMulCommClass R R M]

/-- Generalized matrix trace `(- # Tr)` commutes with `unnormalizedCyclicRowHomotopy`. -/
theorem matrixCochainExtension_unnormalizedCyclicRowHomotopy
    (φ : MultilinearMap (RingHom.id R) (fun _ : Fin (n + 1) ↦ A) M) :
    matrixCochainExtension (R := R) ι n (unnormalizedCyclicRowHomotopy R A M n φ) =
      unnormalizedCyclicRowHomotopy R (Matrix ι ι A) M n
        (matrixCochainExtension (R := R) ι n φ) := by
  have hpow (k : ℕ) :
      matrixCochainExtension (R := R) ι n ((cyclicOperator R A M n ^ k) φ) =
        (cyclicOperator R (Matrix ι ι A) M n ^ k) (matrixCochainExtension (R := R) ι n φ) :=
    (LinearMap.congr_fun (Module.End.commute_pow_left_of_commute
      (LinearMap.ext fun ψ ↦ (matrixCochainExtension_cyclicOperator ι n ψ).symm) k) φ).symm
  simp only [unnormalizedCyclicRowHomotopy_def, LinearMap.sum_apply, map_sum, hpow]
end AddCommMonoid
section NonAssoc
variable [Semiring R] [NonUnitalNonAssocSemiring A] [Module R A] [IsScalarTower R A A]
  [SMulCommClass R A A] [Module R M] [SMulCommClass R R M]

/-- Generalized matrix trace `(- # Tr)` commutes with `rawConnesPeriodicity`. -/
theorem matrixCochainExtension_rawConnesPeriodicity
    (φ : MultilinearMap (RingHom.id R) (fun _ : Fin (n + 1) ↦ A) M) :
    matrixCochainExtension (R := R) ι (n + 2) (rawConnesPeriodicity R A M n φ) =
      rawConnesPeriodicity R (Matrix ι ι A) M n (matrixCochainExtension (R := R) ι n φ) := by
  rw [rawConnesPeriodicity_apply, rawConnesPeriodicity_apply,
    matrixCochainExtension_hochschildCoboundary,
    matrixCochainExtension_unnormalizedCyclicRowHomotopy, matrixCochainExtension_barCoboundary]

/-- Generalized matrix trace `(- # Tr)` commutes with `integralConnesPeriodicity`. -/
theorem matrixCochainExtension_integralConnesPeriodicity
    (φ : MultilinearMap (RingHom.id R) (fun _ : Fin (n + 1) ↦ A) M) :
    matrixCochainExtension (R := R) ι (n + 2) (integralConnesPeriodicity R A M n φ) =
      integralConnesPeriodicity R (Matrix ι ι A) M n (matrixCochainExtension (R := R) ι n φ) := by
  rw [integralConnesPeriodicity_apply, integralConnesPeriodicity_apply,
    matrixCochainExtension_cyclicNorm, matrixCochainExtension_rawConnesPeriodicity]
end NonAssoc
end MatrixCochains
section BicomplexBridge
variable {R : Type*} {A : Type u} {M : Type*} [CommRing R] [NonUnitalSemiring A] [Module R A]
  [IsScalarTower R A A] [SMulCommClass R A A] [AddCommGroup M] [Module R M]

private def connesPeriodicityBridgeCochain {n : ℕ} (φ : cyclicCocycles R A M n) :
    cyclicTotalCochains R A M (n + 1) :=
  ⟨Pi.single n ((n + 2 : R) • φ.1.1) +
      Pi.single (n + 1) (unnormalizedCyclicRowHomotopy R A M (n + 1) (barCoboundary R A M n φ.1.1)),
    add_mem (single_mem_cyclicTotalCochains (Nat.le_succ n) _)
      (single_mem_cyclicTotalCochains le_rfl _)⟩

private theorem cyclicTotalDifferential_connesPeriodicityBridgeCochain {n : ℕ}
    (φ : cyclicCocycles R A M n) :
    cyclicTotalDifferential R A M (n + 1) (connesPeriodicityBridgeCochain φ) =
      ((n + 1 : R) * (n + 2 : R)) •
        cyclicTotalPeriodicity R A M n (cyclicCochainsToTotal R A M n φ.1) +
        cyclicCochainsToTotal R A M (n + 2) (connesPeriodicityCocycles R A M n φ).1 := by
  apply Subtype.ext; funext q
  simp only [Submodule.coe_add, Submodule.coe_smul, coe_cyclicTotalPeriodicity_apply,
    coe_cyclicCochainsToTotal_apply, Pi.add_apply, Pi.smul_apply]
  obtain hq | rfl | rfl | rfl | hq :
      q < n ∨ q = n ∨ q = n + 1 ∨ q = n + 2 ∨ n + 2 < q := by omega
  · rw [Pi.single_eq_of_ne hq.ne, Pi.single_eq_of_ne (by omega), smul_zero, add_zero]
    cases q with
    | zero => simp [connesPeriodicityBridgeCochain, Pi.single_eq_of_ne hq.ne]
    | succ k =>
      simp [connesPeriodicityBridgeCochain, Pi.single_eq_of_ne (show k ≠ n by omega),
        Pi.single_eq_of_ne (show k ≠ n + 1 by omega),
        Pi.single_eq_of_ne hq.ne, Pi.single_eq_of_ne (show k + 1 ≠ n + 1 by omega)]
  · rw [Pi.single_eq_same, Pi.single_eq_of_ne (by omega), add_zero]
    cases q with
    | zero =>
      simp only [cyclicTotalDifferential_apply_zero, zero_add,
        cyclicBicomplexHorizontal_of_odd odd_one, connesPeriodicityBridgeCochain,
        Pi.add_apply, Pi.single_eq_same, Pi.single_eq_of_ne (show (0 : ℕ) ≠ 1 by decide),
        add_zero, map_smul, cyclicNorm_apply_of_mem_cyclicCochains φ.1.2, smul_smul]
      congr 1; push_cast; ring
    | succ k =>
      have hsub : k + 1 + 1 - (k + 1) = 1 := by omega
      simp only [cyclicTotalDifferential_apply_succ, connesPeriodicityBridgeCochain,
        Pi.add_apply, Pi.single_eq_of_ne (show k ≠ k + 1 by omega),
        Pi.single_eq_of_ne (show k ≠ k + 1 + 1 by omega), add_zero, map_zero, zero_add,
        hsub, cyclicBicomplexHorizontal_of_odd odd_one, Pi.single_eq_same,
        Pi.single_eq_of_ne (show k + 1 ≠ k + 1 + 1 by omega), map_smul,
        cyclicNorm_apply_of_mem_cyclicCochains φ.1.2, smul_smul]
      congr 1; push_cast; ring
  · rw [Pi.single_eq_of_ne (by omega), Pi.single_eq_of_ne (by omega), smul_zero, add_zero,
      cyclicTotalDifferential_apply_succ, show n + 1 - n = 1 by omega, Nat.sub_self,
      cyclicBicomplexVertical_of_odd odd_one, cyclicBicomplexHorizontal_of_even Even.zero]
    simp only [connesPeriodicityBridgeCochain, Pi.add_apply, Pi.single_eq_same,
      Pi.single_eq_of_ne (show n ≠ n + 1 by omega), Pi.single_eq_of_ne (show n + 1 ≠ n by omega),
      add_zero, zero_add, LinearMap.neg_apply, map_smul,
      one_sub_cyclicOperator_apply_unnormalizedCyclicRowHomotopy]
    have hN := LinearMap.congr_fun (hochschildCoboundary_comp_cyclicNorm R A M n).symm φ.1.1
    simp only [LinearMap.comp_apply, cyclicNorm_apply_of_mem_cyclicCochains φ.1.2, map_smul,
      (mem_cyclicCocycles_iff R A M).1 φ.2, smul_zero] at hN
    rw [hN, sub_zero, smul_neg, show ((n + 1 : ℕ) + 1 : R) = (n + 2 : R) by push_cast; ring]
    exact neg_add_cancel _
  · rw [Pi.single_eq_of_ne (by omega), Pi.single_eq_same, smul_zero, zero_add,
      cyclicTotalDifferential_apply_succ, Nat.sub_self, cyclicBicomplexVertical_of_even Even.zero]
    simp only [connesPeriodicityBridgeCochain, Pi.add_apply,
      Pi.single_eq_of_ne (show n + 1 ≠ n by omega), Pi.single_eq_same, zero_add,
      Pi.single_eq_of_ne (show n + 1 + 1 ≠ n by omega),
      Pi.single_eq_of_ne (show n + 1 + 1 ≠ n + 1 by omega), map_zero, add_zero,
      coe_connesPeriodicityCocycles_apply, rawConnesPeriodicity_apply]
  · rw [Pi.single_eq_of_ne (by omega), Pi.single_eq_of_ne hq.ne', smul_zero, add_zero]
    exact coe_cyclicTotalCochains_apply_of_lt _ hq
end BicomplexBridge
section Cohomology
variable (R : Type*) (A : Type u) (M : Type*) [CommRing R] [Ring A] [Algebra R A] [AddCommGroup M]
  [Module R M]

/-- Integral comparison in total bicomplex cohomology: over any commutative ring `R`, for every
`n : ℕ` and `φ : cyclicCocycles R A M n`,
`((n + 1) * (n + 2)) • S_Tot (ι_Tot [φ]) = -ι_Tot [Sₙᶜᵒᶜ φ]`. -/
theorem smul_cyclicTotalHomologyPeriodicity_homologyMap_mk (n : ℕ) (φ : cyclicCocycles R A M n) :
    ((n + 1 : R) * (n + 2 : R)) •
        cyclicTotalHomologyPeriodicity R A M n
          (HomologicalComplex.homologyMap (cyclicCochainComplexToTotal R A M) n
            (cyclicCohomology.mk R A M n φ)) =
      -HomologicalComplex.homologyMap (cyclicCochainComplexToTotal R A M) (n + 2)
        (cyclicCohomology.mk R A M (n + 2) (connesPeriodicityCocycles R A M n φ)) := by
  rw [homologyMap_cyclicCochainComplexToTotal_mk, homologyMap_cyclicCochainComplexToTotal_mk,
    cyclicTotalHomologyPeriodicity_cyclicTotalHomologyMk, eq_neg_iff_add_eq_zero, ← map_smul,
    ← map_add]
  exact (cyclicTotalHomologyMk_succ_eq_zero_iff (n := n + 1) _).2
    ⟨connesPeriodicityBridgeCochain φ, cyclicTotalDifferential_connesPeriodicityBridgeCochain φ⟩

/-- For every cyclic `n`-cocycle `φ`, the image of `[Sₙᶜᵒᶜ φ]` in Hochschild cohomology
`HHⁿ⁺²(A, Hom_R(A, M))` vanishes. -/
theorem toHochschild_mk_connesPeriodicityCocycles (n : ℕ) (φ : cyclicCocycles R A M n) :
    cyclicCohomology.toHochschild R A M (n + 2)
        (cyclicCohomology.mk R A M (n + 2) (connesPeriodicityCocycles R A M n φ)) = 0 := by
  rw [cyclicCohomology.toHochschild_mk, hochschildCohomology.mk_eq_zero_iff,
    mem_hochschildCoboundaries_succ_iff]
  exact ⟨unnormalizedCyclicRowHomotopy R A M (n + 1) (barCoboundary R A M n φ.1.1), rfl⟩

/-- When `n = 0` or `(n : R)` is a unit in `R`, `connesPeriodicityCocycles R A M n` maps cyclic
`n`-coboundaries into cyclic `(n + 2)`-coboundaries. -/
theorem connesPeriodicityCocycles_mem_cyclicCoboundaries (n : ℕ)
    (hn : n = 0 ∨ IsUnit (n : R)) (φ : cyclicCocycles R A M n)
    (hφ : (φ : cyclicCochains R A M n) ∈ cyclicCoboundaries R A M n) :
    (connesPeriodicityCocycles R A M n φ : cyclicCochains R A M (n + 2)) ∈
      cyclicCoboundaries R A M (n + 2) := by
  cases n with
  | zero =>
    rw [cyclicCoboundaries_zero, Submodule.mem_bot] at hφ
    have h0 : φ = 0 := Subtype.ext hφ
    rw [h0, map_zero, ZeroMemClass.coe_zero]
    exact Submodule.zero_mem _
  | succ m =>
    rcases hn with h0 | hu
    · exact absurd h0 (Nat.succ_ne_zero m)
    · obtain ⟨η, hη⟩ := (mem_cyclicCoboundaries_succ_iff R A M).1 hφ
      have := hu.invertible
      have hφ_eq : φ = ⟨cyclicHochschildCoboundary R A M m η,
          cyclicCoboundaries_le_cyclicCocycles R A M (m + 1)
            ((mem_cyclicCoboundaries_succ_iff R A M).2 ⟨η, rfl⟩)⟩ := Subtype.ext hη.symm
      rw [hφ_eq]
      have hsmul := smul_connesPeriodicityCocycles_coboundary_mem η
      rw [show ((m : R) + 1) = ((m + 1 : ℕ) : R) by push_cast; ring] at hsmul
      have hmem := (cyclicCoboundaries R A M (m + 3)).smul_mem (⅟((m + 1 : ℕ) : R)) hsmul
      rwa [invOf_smul_smul] at hmem
namespace cyclicCohomology

/-- Connes' cohomological periodicity operator `Sₙ : HCⁿ(A; M) ⟶ HCⁿ⁺²(A; M)`, defined whenever
`n = 0` or `(n : R)` is a unit in `R`. -/
def periodicityOfIsUnit (n : ℕ) (hn : n = 0 ∨ IsUnit (n : R)) :
    cyclicCohomology R A M n ⟶ cyclicCohomology R A M (n + 2) :=
  ModuleCat.ofHom (X := cyclicCohomology R A M n) (Y := cyclicCohomology R A M (n + 2)) <|
    desc n (mk R A M (n + 2) ∘ₗ connesPeriodicityCocycles R A M n) fun φ hφ ↦
      (mk_eq_zero_iff R A M (n + 2) _).2
        (connesPeriodicityCocycles_mem_cyclicCoboundaries R A M n hn φ hφ)

/-- Explicit `ModuleCat.ofHom ∘ desc` formula for `TauCeti.cyclicCohomology.periodicityOfIsUnit`. -/
theorem periodicity_def (n : ℕ) (hn : n = 0 ∨ IsUnit (n : R)) :
    periodicityOfIsUnit R A M n hn =
      ModuleCat.ofHom (X := cyclicCohomology R A M n) (Y := cyclicCohomology R A M (n + 2))
        (desc n (mk R A M (n + 2) ∘ₗ connesPeriodicityCocycles R A M n) fun φ hφ ↦
          (mk_eq_zero_iff R A M (n + 2) _).2
            (connesPeriodicityCocycles_mem_cyclicCoboundaries R A M n hn φ hφ)) := (rfl)

/-- Action of `cyclicCohomology.periodicityOfIsUnit` on the cohomology class of a cyclic cocycle. -/
@[simp, grind =]
theorem periodicityOfIsUnit_mk (n : ℕ) (hn : n = 0 ∨ IsUnit (n : R)) (φ : cyclicCocycles R A M n) :
    periodicityOfIsUnit R A M n hn (mk R A M n φ) =
      mk R A M (n + 2) (connesPeriodicityCocycles R A M n φ) :=
  desc_mk _ _ _ φ

/-- Unconditional degree-zero periodicity operator `S₀ : HC⁰(A; M) ⟶ HC²(A; M)`. -/
def periodicityZero : cyclicCohomology R A M 0 ⟶ cyclicCohomology R A M 2 :=
  periodicityOfIsUnit R A M 0 (Or.inl rfl)

/-- Explicit `periodicityOfIsUnit` formula for `TauCeti.cyclicCohomology.periodicityZero`. -/
theorem periodicityZero_def :
    periodicityZero R A M = periodicityOfIsUnit R A M 0 (Or.inl rfl) := (rfl)

/-- Action of `cyclicCohomology.periodicityZero` on the cohomology class of a cyclic
`0`-cocycle. -/
@[simp, grind =]
theorem periodicityZero_mk (φ : cyclicCocycles R A M 0) :
    periodicityZero R A M (mk R A M 0 φ) = mk R A M 2 (connesPeriodicityCocycles R A M 0 φ) :=
  periodicityOfIsUnit_mk R A M 0 (Or.inl rfl) φ

/-- Unconditional degree-one periodicity operator `S₁ : HC¹(A; M) ⟶ HC³(A; M)`. -/
def periodicityOne : cyclicCohomology R A M 1 ⟶ cyclicCohomology R A M 3 :=
  periodicityOfIsUnit R A M 1 (Or.inr (by simp))

/-- Explicit `periodicityOfIsUnit` formula for `TauCeti.cyclicCohomology.periodicityOne`. -/
theorem periodicityOne_def :
    periodicityOne R A M = periodicityOfIsUnit R A M 1 (Or.inr (by simp)) := (rfl)

/-- Action of `cyclicCohomology.periodicityOne` on the cohomology class of a cyclic
`1`-cocycle. -/
@[simp, grind =]
theorem periodicityOne_mk (φ : cyclicCocycles R A M 1) :
    periodicityOne R A M (mk R A M 1 φ) = mk R A M 3 (connesPeriodicityCocycles R A M 1 φ) :=
  periodicityOfIsUnit_mk R A M 1 _ φ

/-- Over a `ℚ`-algebra `R`, `n = 0 ∨ IsUnit (n : R)` holds in every degree `n`. -/
theorem eq_zero_or_isUnit_natCast [Algebra ℚ R] (n : ℕ) : n = 0 ∨ IsUnit (n : R) := by
  rcases eq_or_ne n 0 with rfl | hn
  · exact Or.inl rfl
  · exact Or.inr (by simpa using ((Nat.cast_ne_zero (R := ℚ)).2 hn).isUnit.map (algebraMap ℚ R))

/-- Connes' cohomological periodicity operator `Sₙ : HCⁿ(A; M) ⟶ HCⁿ⁺²(A; M)` over any ground
ring containing `ℚ`. -/
def periodicityOfRat [Algebra ℚ R] (n : ℕ) :
    cyclicCohomology R A M n ⟶ cyclicCohomology R A M (n + 2) :=
  periodicityOfIsUnit R A M n (eq_zero_or_isUnit_natCast R n)

/-- Explicit `periodicityOfIsUnit` formula for `TauCeti.cyclicCohomology.periodicityOfRat`. -/
theorem periodicityOfRat_def [Algebra ℚ R] (n : ℕ) :
    periodicityOfRat R A M n =
      periodicityOfIsUnit R A M n (eq_zero_or_isUnit_natCast R n) := (rfl)

/-- Action of `cyclicCohomology.periodicityOfRat` on the cohomology class of a cyclic cocycle. -/
@[simp, grind =]
theorem periodicityOfRat_mk [Algebra ℚ R] (n : ℕ) (φ : cyclicCocycles R A M n) :
    periodicityOfRat R A M n (mk R A M n φ) =
      mk R A M (n + 2) (connesPeriodicityCocycles R A M n φ) :=
  periodicityOfIsUnit_mk R A M n _ φ

/-- The composite `Iₙ₊₂ ∘ Sₙ : HCⁿ(A; M) ⟶ HHⁿ⁺²(A, Hom_R(A, M))` vanishes. -/
@[reassoc (attr := simp)]
theorem periodicityOfIsUnit_comp_toHochschild (n : ℕ) (hn : n = 0 ∨ IsUnit (n : R)) :
    periodicityOfIsUnit R A M n hn ≫ toHochschild R A M (n + 2) = 0 := by
  refine ModuleCat.hom_ext (LinearMap.ext fun c ↦ ?_)
  obtain ⟨φ, rfl⟩ := mk_surjective R A M n c
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_zero, LinearMap.zero_apply,
    periodicityOfIsUnit_mk, toHochschild_mk_connesPeriodicityCocycles]

/-- Class-level bicomplex comparison identity:
`((n + 1) * (n + 2)) • (S_Tot ∘ ι_Tot) = -(ι_Tot ∘ Sₙ)` on `HCⁿ(A; M)`. -/
theorem smul_cyclicTotalHomologyPeriodicity_homologyMap (n : ℕ)
    (hn : n = 0 ∨ IsUnit (n : R)) (c : cyclicCohomology R A M n) :
    ((n + 1 : R) * (n + 2 : R)) •
        cyclicTotalHomologyPeriodicity R A M n
          (HomologicalComplex.homologyMap (cyclicCochainComplexToTotal R A M) n c) =
      -HomologicalComplex.homologyMap (cyclicCochainComplexToTotal R A M) (n + 2)
        (periodicityOfIsUnit R A M n hn c) := by
  obtain ⟨φ, rfl⟩ := mk_surjective R A M n c
  rw [periodicityOfIsUnit_mk]
  exact smul_cyclicTotalHomologyPeriodicity_homologyMap_mk R A M n φ

/-- Morphism-level bicomplex comparison identity between `periodicityOfIsUnit` and
`cyclicTotalHomologyPeriodicity`. -/
theorem smul_homologyMap_comp_cyclicTotalHomologyPeriodicity (n : ℕ)
    (hn : n = 0 ∨ IsUnit (n : R)) :
    ((n + 1 : R) * (n + 2 : R)) •
        (HomologicalComplex.homologyMap (cyclicCochainComplexToTotal R A M) n ≫
          cyclicTotalHomologyPeriodicity R A M n) =
      -(periodicityOfIsUnit R A M n hn ≫
          HomologicalComplex.homologyMap (cyclicCochainComplexToTotal R A M) (n + 2)) := by
  refine ModuleCat.hom_ext (LinearMap.ext fun c ↦ ?_)
  exact smul_cyclicTotalHomologyPeriodicity_homologyMap R A M n hn c

/-- Whenever `(q : R) + 1` is a unit for all `q ≤ n + 1`, we have `n = 0 ∨ IsUnit (n : R)`. -/
theorem eq_zero_or_isUnit_of_forall_le_succ {n : ℕ}
    (hR : ∀ q ≤ n + 1, IsUnit ((q : R) + 1)) : n = 0 ∨ IsUnit (n : R) := by
  cases n with
  | zero => exact Or.inl rfl
  | succ m => exact Or.inr (by simpa [Nat.cast_add, Nat.cast_one] using hR m (by omega))

/-- Under `(hR : ∀ q ≤ n + 1, IsUnit ((q : R) + 1))`, the composite
`Sₙ ∘ Bₙ : HHⁿ⁺¹(A, Hom_R(A, M)) ⟶ HCⁿ⁺²(A; M)` vanishes. -/
@[reassoc]
theorem connesB_comp_periodicity (n : ℕ) (hR : ∀ q ≤ n + 1, IsUnit ((q : R) + 1))
    (hn : n = 0 ∨ IsUnit (n : R) := eq_zero_or_isUnit_of_forall_le_succ R hR) :
    hochschildCohomology.connesB R A M n ≫ periodicityOfIsUnit R A M n hn = 0 := by
  have hbij : Function.Bijective
      (HomologicalComplex.homologyMap (cyclicCochainComplexToTotal R A M) (n + 2)) :=
    (ConcreteCategory.isIso_iff_bijective _).1 ((quasiIsoAt_iff_isIso_homologyMap _ _).1
      (quasiIsoAt_cyclicCochainComplexToTotal R A M (n + 2) fun q hq ↦ hR q (by omega)))
  refine ModuleCat.hom_ext (LinearMap.ext fun x ↦ hbij.1 ?_)
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_zero, LinearMap.zero_apply,
    map_zero]
  rw [← neg_eq_zero]
  change -HomologicalComplex.homologyMap (cyclicCochainComplexToTotal R A M) (n + 2)
      (periodicityOfIsUnit R A M n hn (hochschildCohomology.connesB R A M n x)) = 0
  rw [← smul_cyclicTotalHomologyPeriodicity_homologyMap R A M n hn]
  have hSB : cyclicTotalHomologyPeriodicity R A M n
      (HomologicalComplex.homologyMap (cyclicCochainComplexToTotal R A M) n
        (hochschildCohomology.connesB R A M n x)) = 0 := by
    rw [← ModuleCat.comp_apply, ← ModuleCat.comp_apply, ← Category.assoc,
      ← cyclicTotalHomologyConnesB_def,
      cyclicTotalHomologyConnesB_comp_cyclicTotalHomologyPeriodicity]
    rfl
  rw [hSB, smul_zero]

/-- **Exactness of Connes' SBI sequence at `HCⁿ(A; M)`:** when `1, 2, …, n + 2` are units in `R`,
a class in `HCⁿ(A; M)` is killed by `Sₙ` if and only if it lies in the image of Connes' operator
`Bₙ : HHⁿ⁺¹(A, Hom_R(A, M)) ⟶ HCⁿ(A; M)`. -/
theorem exact_connesB_periodicityOfIsUnit (n : ℕ) (hR : ∀ q ≤ n + 1, IsUnit ((q : R) + 1))
    (hn : n = 0 ∨ IsUnit (n : R) := eq_zero_or_isUnit_of_forall_le_succ R hR) :
    Function.Exact (hochschildCohomology.connesB R A M n) (periodicityOfIsUnit R A M n hn) := by
  have hbij (k : ℕ) (hk : k ≤ n + 2) :
      Function.Bijective
        (HomologicalComplex.homologyMap (cyclicCochainComplexToTotal R A M) k) :=
    (ConcreteCategory.isIso_iff_bijective _).1 ((quasiIsoAt_iff_isIso_homologyMap _ _).1
      (quasiIsoAt_cyclicCochainComplexToTotal R A M k fun q hq ↦ hR q (by omega)))
  have hu1 : IsUnit (n + 1 : R) := by simpa using hR n (by omega)
  have hu2 : IsUnit (n + 2 : R) := by convert hR (n + 1) le_rfl using 1; push_cast; ring
  let s : R := -((n + 1 : R) * (n + 2 : R))
  let := (hu1.mul hu2).neg.invertible
  let τ₃ : cyclicCohomology R A M (n + 2) →ₗ[R] (cyclicTotalComplex R A M).homology (n + 2) :=
    ⅟s • (HomologicalComplex.homologyMap (cyclicCochainComplexToTotal R A M) (n + 2)).hom
  have hτ₃_inj : Function.Injective τ₃ := fun x y hxy ↦ (hbij (n + 2) le_rfl).1 <| by
    simpa only [τ₃, LinearMap.smul_apply, smul_invOf_smul] using congrArg (s • ·) hxy
  refine (LinearMap.exact_iff_of_surjective_of_bijective_of_injective
    (hochschildCohomology.connesB R A M n).hom (periodicityOfIsUnit R A M n hn).hom
    (cyclicTotalHomologyConnesB R A M n).hom (cyclicTotalHomologyPeriodicity R A M n).hom
    LinearMap.id (HomologicalComplex.homologyMap (cyclicCochainComplexToTotal R A M) n).hom τ₃
    ?_ ?_ Function.surjective_id (hbij n (by omega)) hτ₃_inj).2
    (exact_cyclicTotalHomologyConnesB_cyclicTotalHomologyPeriodicity n)
  · rw [LinearMap.comp_id, cyclicTotalHomologyConnesB_def]; exact ModuleCat.hom_comp _ _
  · refine LinearMap.ext fun c ↦ ?_
    simp only [LinearMap.comp_apply, τ₃, LinearMap.smul_apply]
    change cyclicTotalHomologyPeriodicity R A M n
        (HomologicalComplex.homologyMap (cyclicCochainComplexToTotal R A M) n c) =
      ⅟s • HomologicalComplex.homologyMap (cyclicCochainComplexToTotal R A M) (n + 2)
        (periodicityOfIsUnit R A M n hn c)
    have hcomp' : s • cyclicTotalHomologyPeriodicity R A M n
        (HomologicalComplex.homologyMap (cyclicCochainComplexToTotal R A M) n c) =
      HomologicalComplex.homologyMap (cyclicCochainComplexToTotal R A M) (n + 2)
        (periodicityOfIsUnit R A M n hn c) := by
      simp only [s, neg_smul, smul_cyclicTotalHomologyPeriodicity_homologyMap R A M n hn c, neg_neg]
    rw [← hcomp', invOf_smul_smul]

/-- **Exactness of Connes' SBI sequence at `HCⁿ⁺²(A; M)`:** when `1, 2, …, n + 2` are units in `R`,
a class in `HCⁿ⁺²(A; M)` is killed by `Iₙ₊₂ : HCⁿ⁺²(A; M) ⟶ HHⁿ⁺²(A, Hom_R(A, M))` if and only if
it lies in the image of `Sₙ`. -/
theorem exact_periodicityOfIsUnit_toHochschild (n : ℕ) (hR : ∀ q ≤ n + 1, IsUnit ((q : R) + 1))
    (hn : n = 0 ∨ IsUnit (n : R) := eq_zero_or_isUnit_of_forall_le_succ R hR) :
    Function.Exact (periodicityOfIsUnit R A M n hn) (toHochschild R A M (n + 2)) := by
  have hbij (k : ℕ) (hk : k ≤ n + 2) :
      Function.Bijective
        (HomologicalComplex.homologyMap (cyclicCochainComplexToTotal R A M) k) :=
    (ConcreteCategory.isIso_iff_bijective _).1 ((quasiIsoAt_iff_isIso_homologyMap _ _).1
      (quasiIsoAt_cyclicCochainComplexToTotal R A M k fun q hq ↦ hR q (by omega)))
  have hu1 : IsUnit (n + 1 : R) := by simpa using hR n (by omega)
  have hu2 : IsUnit (n + 2 : R) := by convert hR (n + 1) le_rfl using 1; push_cast; ring
  let s : R := -((n + 1 : R) * (n + 2 : R))
  let := (hu1.mul hu2).neg.invertible
  let τ₁ : cyclicCohomology R A M n →ₗ[R] (cyclicTotalComplex R A M).homology n :=
    s • (HomologicalComplex.homologyMap (cyclicCochainComplexToTotal R A M) n).hom
  have hτ₁_surj : Function.Surjective τ₁ := fun y ↦ by
    obtain ⟨x, hx⟩ := (hbij n (by omega)).2 (⅟s • y)
    refine ⟨x, ?_⟩
    simp only [τ₁, LinearMap.smul_apply]
    change s • HomologicalComplex.homologyMap (cyclicCochainComplexToTotal R A M) n x = y
    rw [hx, smul_invOf_smul]
  refine (LinearMap.exact_iff_of_surjective_of_bijective_of_injective
    (periodicityOfIsUnit R A M n hn).hom (toHochschild R A M (n + 2)).hom
    (cyclicTotalHomologyPeriodicity R A M n).hom
    (HomologicalComplex.homologyMap (cyclicTotalComplexToHochschild R A M) (n + 2)).hom
    τ₁ (HomologicalComplex.homologyMap (cyclicCochainComplexToTotal R A M) (n + 2)).hom LinearMap.id
    ?_ ?_ hτ₁_surj (hbij (n + 2) le_rfl) Function.injective_id).2
    (exact_cyclicTotalHomologyPeriodicity_homologyMap_cyclicTotalComplexToHochschild R A M n)
  · refine LinearMap.ext fun c ↦ ?_
    simp only [LinearMap.comp_apply, τ₁, LinearMap.smul_apply, map_smul]
    change s • cyclicTotalHomologyPeriodicity R A M n
        (HomologicalComplex.homologyMap (cyclicCochainComplexToTotal R A M) n c) =
      HomologicalComplex.homologyMap (cyclicCochainComplexToTotal R A M) (n + 2)
        (periodicityOfIsUnit R A M n hn c)
    simp only [s, neg_smul, smul_cyclicTotalHomologyPeriodicity_homologyMap R A M n hn c, neg_neg]
  · rw [LinearMap.id_comp,
      ← homologyMap_cyclicCochainComplexToTotal_comp_homologyMap_cyclicTotalComplexToHochschild]
    exact (ModuleCat.hom_comp _ _).symm

private theorem isUnit_natCast_add_one_of_rat [Algebra ℚ R] (q : ℕ) : IsUnit ((q : R) + 1) := by
  simpa using (Nat.cast_add_one_ne_zero (R := ℚ) q).isUnit.map (algebraMap ℚ R)

/-- Over a ring containing `ℚ`, `Sₙ ∘ Bₙ = 0`. -/
@[reassoc (attr := simp)]
theorem connesB_comp_periodicityOfRat [Algebra ℚ R] (n : ℕ) :
    hochschildCohomology.connesB R A M n ≫ periodicityOfRat R A M n = 0 :=
  connesB_comp_periodicity R A M n (fun q _ ↦ isUnit_natCast_add_one_of_rat R q) _

/-- Over a ring containing `ℚ`, `Iₙ₊₂ ∘ Sₙ = 0`. -/
@[reassoc (attr := simp)]
theorem periodicityOfRat_comp_toHochschild [Algebra ℚ R] (n : ℕ) :
    periodicityOfRat R A M n ≫ toHochschild R A M (n + 2) = 0 :=
  periodicityOfIsUnit_comp_toHochschild R A M n _

/-- Over a ring containing `ℚ`, Connes' SBI sequence is exact at `HCⁿ(A; M)`. -/
theorem exact_connesB_periodicityOfRat [Algebra ℚ R] (n : ℕ) :
    Function.Exact (hochschildCohomology.connesB R A M n) (periodicityOfRat R A M n) :=
  exact_connesB_periodicityOfIsUnit R A M n (fun q _ ↦ isUnit_natCast_add_one_of_rat R q) _

/-- Over a ring containing `ℚ`, Connes' SBI sequence is exact at `HCⁿ⁺²(A; M)`. -/
theorem exact_periodicityOfRat_toHochschild [Algebra ℚ R] (n : ℕ) :
    Function.Exact (periodicityOfRat R A M n) (toHochschild R A M (n + 2)) :=
  exact_periodicityOfIsUnit_toHochschild R A M n (fun q _ ↦ isUnit_natCast_add_one_of_rat R q) _

/-- Generalized matrix trace on cyclic cohomology (`cyclicCohomology.matrixExtension`) intertwines
Connes' periodicity operator `periodicityOfIsUnit`. -/
theorem matrixExtension_periodicity (ι : Type*) [Fintype ι] [DecidableEq ι] (n : ℕ)
    (hn : n = 0 ∨ IsUnit (n : R)) (c : cyclicCohomology R A M n) :
    matrixExtension M ι (n + 2) (periodicityOfIsUnit R A M n hn c) =
      periodicityOfIsUnit R (Matrix ι ι A) M n hn (matrixExtension M ι n c) := by
  obtain ⟨φ, rfl⟩ := mk_surjective R A M n c
  rw [periodicityOfIsUnit_mk, matrixExtension_mk, matrixExtension_mk, periodicityOfIsUnit_mk]
  congr 1
  apply Subtype.ext; apply Subtype.ext
  rw [coe_matrixCyclicCochainExtension_apply, coe_connesPeriodicityCocycles_apply,
    coe_connesPeriodicityCocycles_apply, coe_matrixCyclicCochainExtension_apply,
    matrixCochainExtension_rawConnesPeriodicity]
end cyclicCohomology
end Cohomology
section EvenPairing
variable {R : Type*} {A : Type u} {M : Type*} [Field R] [CharZero R] [Ring A] [Algebra R A]
  [AddCommGroup M] [Module R M]
namespace cyclicCohomology
variable (R) in
/-- Over a characteristic-zero field, `2 * m = 0 ∨ IsUnit ((2 * m : ℕ) : R)` holds for all `m`. -/
theorem even_eq_zero_or_isUnit (m : ℕ) : 2 * m = 0 ∨ IsUnit ((2 * m : ℕ) : R) := by
  rcases eq_or_ne m 0 with rfl | hm
  · exact Or.inl rfl
  · exact Or.inr (Nat.cast_ne_zero.2 (by omega)).isUnit

/-- **Invariance of Connes' even idempotent pairing under `S₂ₘ`:** for any idempotent `e ∈ A` and
any cyclic cohomology class `c ∈ HC²ᵐ(A; M)` over a characteristic-zero field `R`,
`⟨[e], S₂ₘ(c)⟩ₘ₊₁ = ⟨[e], c⟩ₘ`. -/
@[simp]
theorem evenPairing_periodicity (e : A) (he : IsIdempotentElem e) (m : ℕ)
    (hn : 2 * m = 0 ∨ IsUnit ((2 * m : ℕ) : R) := even_eq_zero_or_isUnit R m)
    (c : cyclicCohomology R A M (2 * m)) :
    evenPairing e he (m + 1) (periodicityOfIsUnit R A M (2 * m) hn c) = evenPairing e he m c := by
  obtain ⟨φ, rfl⟩ := mk_surjective R A M (2 * m) c
  rw [periodicityOfIsUnit_mk]
  change evenPairing e he (m + 1)
      (mk R A M (2 * (m + 1)) (connesPeriodicityCocycles R A M (2 * m) φ)) =
    evenPairing e he m (mk R A M (2 * m) φ)
  rw [evenPairing_mk, evenPairing_mk]
  have heval := connesPeriodicityCocycles_even_apply_const_of_isIdempotentElem m φ he
  have hscaled := congrArg (((Nat.factorial (m + 1) : R)⁻¹) • ·) heval
  rw [smul_smul] at hscaled
  refine hscaled.trans ?_
  congr 1
  have hm1 : (m + 1 : R) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero m
  rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, mul_inv_rev,
    inv_mul_cancel_right₀ hm1]
end cyclicCohomology
end EvenPairing
section Witness
namespace cyclicCohomology

/-- On `A = M = ℚ`, applying `periodicityZero` to the class of the identity trace
`mkPiRing ℚ ℚ 0 Even.zero 1` and pairing with the idempotent `1 : ℚ` gives `1`. -/
theorem evenPairing_one_periodicityZero_rat :
    evenPairing (R := ℚ) (A := ℚ) (M := ℚ) 1 IsIdempotentElem.one 1
        (periodicityZero ℚ ℚ ℚ (mkPiRing ℚ ℚ 0 Even.zero 1)) = 1 := by
  rw [periodicityZero_def, evenPairing_periodicity 1 IsIdempotentElem.one 0 (Or.inl rfl),
    mkPiRing_apply, evenPairing_mk]
  simp

/-- Non-vacuity witness: `periodicityZero ℚ ℚ ℚ` sends the identity trace class in `HC⁰(ℚ; ℚ)` to
a nonzero class in `HC²(ℚ; ℚ)`. -/
theorem periodicityZero_rat_ne_zero :
    periodicityZero ℚ ℚ ℚ (mkPiRing ℚ ℚ 0 Even.zero (1 : ℚ)) ≠ 0 := by
  intro h
  have hp := evenPairing_one_periodicityZero_rat
  rw [h, map_zero] at hp
  exact zero_ne_one hp
end cyclicCohomology
end Witness
end TauCeti
