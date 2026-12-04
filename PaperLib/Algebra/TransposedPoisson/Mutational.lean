module

public import PaperLib.Algebra.Lie.DeltaDerivation.Basic
public import PaperLib.Algebra.TransposedPoisson.LieStructure

import Mathlib.Tactic.FinCases

/-!
# Mutational and Poisson-Type Transposed Poisson Structures on a Fixed Lie Algebra

Reusable theory of Poisson-type and mutational transposed Poisson structures built on
`LieAlgebra.IsTransposedPoissonMul`, `LieAlgebra.TransposedCarrier`,
`LieAlgebra.TransposedPoissonEquiv`, `LieAlgebra.IsTransposedPoissonMul.isDeltaDerivation_mulLeft`,
and `LieAlgebra.IsTransposedPoissonMul.eq_zero_of_forall_isDeltaDerivation_eq_smul_id` from
`PaperLib.Algebra.TransposedPoisson.LieStructure`:

1. **$\delta$-derivation invariance and $\frac{1}{2}$-derivation equivalence**: every
   $\delta$-derivation preserves `derivedSeries R L 1` and, when `IsUnit δ`, preserves
   `LieAlgebra.center R L`; when `2` is invertible, `IsTransposedPoissonMul μ` is equivalent to
   commutativity, associativity, and every `μ z` being a $\frac{1}{2}$-derivation.
2. **Central-valued maps and structures of Poisson type**: `LieAlgebra.IsCentralValuedMap`,
   `LieAlgebra.IsPoissonTypeMul` (with ordinary Poisson Leibniz identity), and the complement
   construction `LieAlgebra.poissonTypeOfCompl`.
3. **Derived-center ideal, mutational structures, orthogonal sums, and pushforward**:
   `LieAlgebra.derivedCenterIdeal R L` (bridged to `LieAlgebra.center R (derivedSeries R L 1)`),
   inner $\delta$-derivations `ad R L c`, `LieAlgebra.mutationalMul c`,
   `LieAlgebra.IsOrthogonalMul`, mutational--Poisson-type orthogonal sums, and
   `LieEquiv.pushforwardMul`.
4. **Concrete nontrivial witnesses**: a ring-polymorphic Poisson-type structure on
   `TauCeti.heisenberg R` (identifying `heisenbergPoissonTypeMul ℚ = heisenbergWitnessMul`), and a
   nonzero mutational structure plus its nontrivial orthogonal sum with a Poisson-type structure on
   `TauCeti.upperTriangular R (Fin 2)`.

## Main declarations

- `LieAlgebra.IsDeltaDerivation.map_mem_derivedSeries_one`,
  `LieAlgebra.IsDeltaDerivation.map_mem_center`,
  `LieAlgebra.IsDeltaDerivation.map_mem_center_of_invOf_two`,
  `LieAlgebra.isTransposedPoissonMul_iff_isDeltaDerivation`,
  `LieAlgebra.IsDeltaDerivation.map_mem_center_of_inv_two`,
  `LieAlgebra.isTransposedPoissonMul_iff_isDeltaDerivation_inv_two`.
- `LieAlgebra.IsCentralValuedMap`, `LieAlgebra.IsCentralValuedMap.isDeltaDerivation`,
  `LieAlgebra.IsPoissonTypeMul`, `LieAlgebra.IsPoissonTypeMul.poissonLeibniz`,
  `LieAlgebra.poissonTypeOfCompl`, `LieAlgebra.isTransposedPoissonMul_poissonTypeOfCompl_iff`,
  `LieAlgebra.isPoissonTypeMul_poissonTypeOfCompl_of_center_le_derivedSeries`.
- `LieAlgebra.derivedCenterIdeal`, `LieAlgebra.mem_derivedCenterIdeal_iff`,
  `LieAlgebra.mem_derivedCenterIdeal_iff_mem_center_derivedSeries`,
  `LieAlgebra.IsDeltaDerivation.ad_of_mem_derivedCenterIdeal`, `LieAlgebra.mutationalMul`,
  `LieAlgebra.isTransposedPoissonMul_mutationalMul`.
- `LieAlgebra.IsOrthogonalMul`, `LieAlgebra.IsTransposedPoissonMul.add_of_isOrthogonalMul`,
  `LieAlgebra.isOrthogonalMul_mutationalMul_of_isPoissonTypeMul`,
  `LieAlgebra.IsTransposedPoissonMul.add_mutationalMul_of_isPoissonTypeMul`.
- `LieEquiv.pushforwardMul`, `LieEquiv.transposedPoissonEquivPushforward`,
  `LieAlgebra.IsTransposedPoissonMul.pushforward`, `LieEquiv.pushforwardMul_mutationalMul`.
- `LieAlgebra.heisenbergPoissonTypeMul`, `LieAlgebra.heisenbergPoissonTypeMul_rat_eq`,
  `LieAlgebra.upperTriangularFin2MutationalMul`, `LieAlgebra.upperTriangularFin2PoissonTypeMul`,
  `LieAlgebra.isTransposedPoissonMul_upperTriangularFin2_sum`,
  `LieAlgebra.upperTriangularFin2_sum_ne_summands`.
-/

public section

namespace LieAlgebra

/-! ### 1. $\delta$-derivation invariance and $\frac{1}{2}$-derivation characterization -/

section DeltaCharacterization
variable {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]

private lemma bracket_mem_derivedSeries_one (x y : L) : ⁅x, y⁆ ∈ derivedSeries R L 1 := by
  rw [← LieSubmodule.mem_toSubmodule, ← LieIdeal.toLieSubalgebra_toSubmodule,
    coe_derivedSeries_one_eq]
  exact Submodule.subset_span ⟨x, y, rfl⟩

private lemma lie_eq_zero_of_mem_center_left {z : L} (hz : z ∈ LieAlgebra.center R L) (y : L) :
    ⁅z, y⁆ = 0 := by
  rw [← lie_skew z y, (LieModule.mem_maxTrivSubmodule R L L z).mp hz y, neg_zero]

private lemma lie_eq_zero_of_mem_center_right {z : L} (hz : z ∈ LieAlgebra.center R L) (y : L) :
    ⁅y, z⁆ = 0 :=
  (LieModule.mem_maxTrivSubmodule R L L z).mp hz y

/-- Every `δ`-derivation of a Lie `R`-algebra preserves the derived ideal `derivedSeries R L 1`. -/
theorem IsDeltaDerivation.map_mem_derivedSeries_one {δ : R} {φ : L →ₗ[R] L}
    (hφ : IsDeltaDerivation δ φ) {x : L} (hx : x ∈ derivedSeries R L 1) :
    φ x ∈ derivedSeries R L 1 := by
  have hle : (derivedSeries R L 1).toSubmodule ≤ (derivedSeries R L 1).toSubmodule.comap φ := by
    have hgen : ∀ a b : L, φ ⁅a, b⁆ ∈ derivedSeries R L 1 := fun a b ↦ by
      rw [hφ a b]
      exact (derivedSeries R L 1).smul_mem δ
        (add_mem (bracket_mem_derivedSeries_one (φ a) b) (bracket_mem_derivedSeries_one a (φ b)))
    rw [← LieIdeal.toLieSubalgebra_toSubmodule, coe_derivedSeries_one_eq, Submodule.span_le]
    rintro _ ⟨a, b, rfl⟩
    rw [SetLike.mem_coe, Submodule.mem_comap, ← coe_derivedSeries_one_eq,
      LieIdeal.toLieSubalgebra_toSubmodule]
    exact hgen a b
  exact hle hx

/-- If `δ` is a unit in `R`, every `δ`-derivation of a Lie `R`-algebra preserves the center
`LieAlgebra.center R L`. -/
theorem IsDeltaDerivation.map_mem_center {δ : R} (hδ : IsUnit δ) {φ : L →ₗ[R] L}
    (hφ : IsDeltaDerivation δ φ) {z : L} (hz : z ∈ LieAlgebra.center R L) :
    φ z ∈ LieAlgebra.center R L := by
  rw [LieModule.mem_maxTrivSubmodule]
  intro y
  obtain ⟨u, rfl⟩ := hδ
  have h := hφ y z
  rw [lie_eq_zero_of_mem_center_right hz y, map_zero,
    lie_eq_zero_of_mem_center_right hz (φ y), zero_add] at h
  have h' : (u⁻¹ : Rˣ) • ((u : R) • ⁅y, φ z⁆) = (u⁻¹ : Rˣ) • (0 : L) := congrArg _ h.symm
  rw [smul_zero, Units.smul_def, smul_smul, Units.inv_mul, one_smul] at h'
  exact h'

/-- When `2` is invertible in `R`, every `⅟(2 : R)`-derivation preserves `LieAlgebra.center R L`. -/
theorem IsDeltaDerivation.map_mem_center_of_invOf_two [Invertible (2 : R)] {φ : L →ₗ[R] L}
    (hφ : IsDeltaDerivation (⅟(2 : R)) φ) {z : L} (hz : z ∈ LieAlgebra.center R L) :
    φ z ∈ LieAlgebra.center R L :=
  hφ.map_mem_center (isUnit_of_invertible (⅟(2 : R))) hz

/-- When `2` is invertible in `R`, `IsTransposedPoissonMul μ` is equivalent to commutativity,
associativity, and every left multiplication `μ z` being a `⅟(2 : R)`-derivation. -/
theorem isTransposedPoissonMul_iff_isDeltaDerivation [Invertible (2 : R)]
    {μ : L →ₗ[R] L →ₗ[R] L} :
    IsTransposedPoissonMul μ ↔
      (∀ x y : L, μ x y = μ y x) ∧ (∀ x y z : L, μ (μ x y) z = μ x (μ y z)) ∧
        (∀ z : L, IsDeltaDerivation (⅟(2 : R)) (μ z)) := by
  refine ⟨fun hμ ↦ ⟨hμ.mul_comm, hμ.mul_assoc,
      hμ.isDeltaDerivation_mulLeft (mul_invOf_self (2 : R))⟩, fun ⟨hc, ha, hd⟩ ↦ ?_⟩
  rw [isTransposedPoissonMul_iff]
  refine ⟨hc, ha, fun x y z ↦ ?_⟩
  have h2 : (2 : R) • μ z ⁅x, y⁆ = ⁅μ z x, y⁆ + ⁅x, μ z y⁆ := by rw [hd z x y, smul_invOf_smul]
  rwa [← Nat.cast_ofNat (n := 2) (R := R), Nat.cast_smul_eq_nsmul] at h2
end DeltaCharacterization

section FieldCharacterization
variable {K L : Type*} [Field K] [LieRing L] [LieAlgebra K L]

/-- Over a field `K` with `(2 : K) ≠ 0`, every `2⁻¹`-derivation preserves
`LieAlgebra.center K L`. -/
theorem IsDeltaDerivation.map_mem_center_of_inv_two (h2 : (2 : K) ≠ 0) {φ : L →ₗ[K] L}
    (hφ : IsDeltaDerivation (2⁻¹ : K) φ) {z : L} (hz : z ∈ LieAlgebra.center K L) :
    φ z ∈ LieAlgebra.center K L :=
  hφ.map_mem_center (inv_ne_zero h2).isUnit hz

/-- Over a field `K` with `(2 : K) ≠ 0`, `IsTransposedPoissonMul μ` is equivalent to
commutativity, associativity, and every `μ z` being a `2⁻¹`-derivation. -/
theorem isTransposedPoissonMul_iff_isDeltaDerivation_inv_two (h2 : (2 : K) ≠ 0)
    {μ : L →ₗ[K] L →ₗ[K] L} :
    IsTransposedPoissonMul μ ↔
      (∀ x y : L, μ x y = μ y x) ∧ (∀ x y z : L, μ (μ x y) z = μ x (μ y z)) ∧
        (∀ z : L, IsDeltaDerivation (2⁻¹ : K) (μ z)) := by
  let _ : Invertible (2 : K) := invertibleOfNonzero h2
  have hinv : ⅟(2 : K) = (2⁻¹ : K) := invOf_eq_inv (2 : K)
  simpa only [hinv] using isTransposedPoissonMul_iff_isDeltaDerivation (R := K) (μ := μ)
end FieldCharacterization

/-! ### 2. Central-valued maps and structures of Poisson type -/

section PoissonType
variable {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]

/-- An `R`-linear endomorphism `φ : L →ₗ[R] L` is *central-valued* (on the abelianization) if
`φ x ∈ LieAlgebra.center R L` for all `x` and `φ` vanishes on `derivedSeries R L 1`. -/
@[expose]
def IsCentralValuedMap (φ : L →ₗ[R] L) : Prop :=
  (∀ x : L, φ x ∈ LieAlgebra.center R L) ∧ (∀ x ∈ derivedSeries R L 1, φ x = 0)

/-- Definitional unfolding of `LieAlgebra.IsCentralValuedMap`. -/
theorem isCentralValuedMap_def (φ : L →ₗ[R] L) :
    IsCentralValuedMap φ =
      ((∀ x : L, φ x ∈ LieAlgebra.center R L) ∧ (∀ x ∈ derivedSeries R L 1, φ x = 0)) := rfl

theorem isCentralValuedMap_iff {φ : L →ₗ[R] L} :
    IsCentralValuedMap φ ↔
      (∀ x : L, φ x ∈ LieAlgebra.center R L) ∧ (∀ x ∈ derivedSeries R L 1, φ x = 0) := Iff.rfl

/-- Every central-valued map vanishing on the derived ideal is a `δ`-derivation for every `δ`. -/
theorem IsCentralValuedMap.isDeltaDerivation {φ : L →ₗ[R] L} (hφ : IsCentralValuedMap φ) (δ : R) :
    IsDeltaDerivation δ φ := fun x y ↦ by
  rw [hφ.2 ⁅x, y⁆ (bracket_mem_derivedSeries_one x y),
    lie_eq_zero_of_mem_center_left (hφ.1 x) y,
    lie_eq_zero_of_mem_center_right (hφ.1 y) x, add_zero, smul_zero]

/-- A transposed Poisson multiplication `μ` on `L` is of *Poisson type* if it takes values in
`LieAlgebra.center R L` and vanishes whenever its first argument lies in `derivedSeries R L 1`. -/
@[expose]
def IsPoissonTypeMul (μ : L →ₗ[R] L →ₗ[R] L) : Prop :=
  IsTransposedPoissonMul μ ∧ (∀ x y : L, μ x y ∈ LieAlgebra.center R L) ∧
    (∀ x ∈ derivedSeries R L 1, ∀ y : L, μ x y = 0)

/-- Definitional unfolding of `LieAlgebra.IsPoissonTypeMul`. -/
theorem isPoissonTypeMul_def (μ : L →ₗ[R] L →ₗ[R] L) :
    IsPoissonTypeMul μ = (IsTransposedPoissonMul μ ∧
      (∀ x y : L, μ x y ∈ LieAlgebra.center R L) ∧
      (∀ x ∈ derivedSeries R L 1, ∀ y : L, μ x y = 0)) := rfl

theorem isPoissonTypeMul_iff {μ : L →ₗ[R] L →ₗ[R] L} :
    IsPoissonTypeMul μ ↔ IsTransposedPoissonMul μ ∧
      (∀ x y : L, μ x y ∈ LieAlgebra.center R L) ∧
      (∀ x ∈ derivedSeries R L 1, ∀ y : L, μ x y = 0) := Iff.rfl

/-- Extract `IsTransposedPoissonMul` from `IsPoissonTypeMul`. -/
theorem IsPoissonTypeMul.isTransposedPoissonMul {μ : L →ₗ[R] L →ₗ[R] L}
    (hμ : IsPoissonTypeMul μ) : IsTransposedPoissonMul μ := hμ.1

/-- Values of a Poisson-type structure lie in `LieAlgebra.center R L`. -/
theorem IsPoissonTypeMul.mem_center {μ : L →ₗ[R] L →ₗ[R] L}
    (hμ : IsPoissonTypeMul μ) (x y : L) : μ x y ∈ LieAlgebra.center R L := hμ.2.1 x y

/-- A Poisson-type structure vanishes when its first argument lies in `derivedSeries R L 1`. -/
theorem IsPoissonTypeMul.eq_zero_of_mem_derived_left {μ : L →ₗ[R] L →ₗ[R] L}
    (hμ : IsPoissonTypeMul μ) {x : L} (hx : x ∈ derivedSeries R L 1) (y : L) : μ x y = 0 :=
  hμ.2.2 x hx y

/-- Every Poisson-type transposed Poisson structure satisfies the ordinary Poisson Leibniz rule. -/
theorem IsPoissonTypeMul.poissonLeibniz {μ : L →ₗ[R] L →ₗ[R] L}
    (hμ : IsPoissonTypeMul μ) (z x y : L) :
    ⁅z, μ x y⁆ = μ ⁅z, x⁆ y + μ x ⁅z, y⁆ := by
  rw [lie_eq_zero_of_mem_center_right (hμ.2.1 x y) z,
    hμ.2.2 ⁅z, x⁆ (bracket_mem_derivedSeries_one z x) y,
    hμ.1.mul_comm x ⁅z, y⁆, hμ.2.2 ⁅z, y⁆ (bracket_mem_derivedSeries_one z y) x, add_zero]

/-- Given a complement `V` of `(derivedSeries R L 1).toSubmodule` and `star : V →ₗ[R] V →ₗ[R]
LieAlgebra.center R L`, construct the multiplication projecting both slots onto `V`. -/
@[expose]
noncomputable def poissonTypeOfCompl {V : Submodule R L}
    (hV : IsCompl V (derivedSeries R L 1).toSubmodule)
    (star : V →ₗ[R] V →ₗ[R] LieAlgebra.center R L) : L →ₗ[R] L →ₗ[R] L :=
  let π := V.projectionOnto (derivedSeries R L 1).toSubmodule hV
  LinearMap.mk₂ R (fun x y ↦ (star (π x) (π y) : L))
    (fun _ _ _ ↦ by simp only [map_add, LinearMap.add_apply, LieSubmodule.coe_add])
    (fun _ _ _ ↦ by simp only [map_smul, LinearMap.smul_apply, LieSubmodule.coe_smul])
    (fun _ _ _ ↦ by simp only [map_add, LieSubmodule.coe_add])
    (fun _ _ _ ↦ by simp only [map_smul, LieSubmodule.coe_smul])

/-- Definitional unfolding of `LieAlgebra.poissonTypeOfCompl`. -/
theorem poissonTypeOfCompl_def {V : Submodule R L}
    (hV : IsCompl V (derivedSeries R L 1).toSubmodule)
    (star : V →ₗ[R] V →ₗ[R] LieAlgebra.center R L) :
    poissonTypeOfCompl hV star =
      let π := V.projectionOnto (derivedSeries R L 1).toSubmodule hV
      LinearMap.mk₂ R (fun x y ↦ (star (π x) (π y) : L))
        (fun _ _ _ ↦ by simp only [map_add, LinearMap.add_apply, LieSubmodule.coe_add])
        (fun _ _ _ ↦ by simp only [map_smul, LinearMap.smul_apply, LieSubmodule.coe_smul])
        (fun _ _ _ ↦ by simp only [map_add, LieSubmodule.coe_add])
        (fun _ _ _ ↦ by simp only [map_smul, LieSubmodule.coe_smul]) := rfl

@[simp, grind =] theorem poissonTypeOfCompl_apply {V : Submodule R L}
    (hV : IsCompl V (derivedSeries R L 1).toSubmodule)
    (star : V →ₗ[R] V →ₗ[R] LieAlgebra.center R L) (x y : L) :
    poissonTypeOfCompl hV star x y =
      (star (V.projectionOnto (derivedSeries R L 1).toSubmodule hV x)
        (V.projectionOnto (derivedSeries R L 1).toSubmodule hV y) : L) := rfl

/-- Evaluating `poissonTypeOfCompl hV star` on `v₁ + d₁` and `v₂ + d₂` recovers `star v₁ v₂`. -/
theorem poissonTypeOfCompl_add_derived {V : Submodule R L}
    (hV : IsCompl V (derivedSeries R L 1).toSubmodule)
    (star : V →ₗ[R] V →ₗ[R] LieAlgebra.center R L) (v₁ v₂ : V) {d₁ d₂ : L}
    (hd₁ : d₁ ∈ derivedSeries R L 1) (hd₂ : d₂ ∈ derivedSeries R L 1) :
    poissonTypeOfCompl hV star ((v₁ : L) + d₁) ((v₂ : L) + d₂) = (star v₁ v₂ : L) := by
  have h1 : V.projectionOnto (derivedSeries R L 1).toSubmodule hV ((v₁ : L) + d₁) = v₁ := by
    rw [map_add, Submodule.projectionOnto_apply_left hV v₁,
      Submodule.projectionOnto_apply_of_mem_right hV hd₁, add_zero]
  have h2 : V.projectionOnto (derivedSeries R L 1).toSubmodule hV ((v₂ : L) + d₂) = v₂ := by
    rw [map_add, Submodule.projectionOnto_apply_left hV v₂,
      Submodule.projectionOnto_apply_of_mem_right hV hd₂, add_zero]
  rw [poissonTypeOfCompl_apply, h1, h2]

/-- Every output of `poissonTypeOfCompl hV star` lies in `LieAlgebra.center R L`. -/
theorem poissonTypeOfCompl_mem_center {V : Submodule R L}
    (hV : IsCompl V (derivedSeries R L 1).toSubmodule)
    (star : V →ₗ[R] V →ₗ[R] LieAlgebra.center R L) (x y : L) :
    poissonTypeOfCompl hV star x y ∈ LieAlgebra.center R L := (star _ _).2

/-- `poissonTypeOfCompl hV star` vanishes when its first argument lies in `derivedSeries R L 1`. -/
theorem poissonTypeOfCompl_eq_zero_of_mem_derived_left {V : Submodule R L}
    (hV : IsCompl V (derivedSeries R L 1).toSubmodule)
    (star : V →ₗ[R] V →ₗ[R] LieAlgebra.center R L) {x : L}
    (hx : x ∈ derivedSeries R L 1) (y : L) : poissonTypeOfCompl hV star x y = 0 := by
  rw [poissonTypeOfCompl_apply, Submodule.projectionOnto_apply_of_mem_right hV hx, map_zero,
    LinearMap.zero_apply, LieSubmodule.coe_zero]

/-- `poissonTypeOfCompl hV star` vanishes when its second argument lies in
`derivedSeries R L 1`. -/
theorem poissonTypeOfCompl_eq_zero_of_mem_derived_right {V : Submodule R L}
    (hV : IsCompl V (derivedSeries R L 1).toSubmodule)
    (star : V →ₗ[R] V →ₗ[R] LieAlgebra.center R L) (x : L) {y : L}
    (hy : y ∈ derivedSeries R L 1) : poissonTypeOfCompl hV star x y = 0 := by
  rw [poissonTypeOfCompl_apply, Submodule.projectionOnto_apply_of_mem_right hV hy, map_zero,
    LieSubmodule.coe_zero]

/-- If `star` is symmetric, then `poissonTypeOfCompl hV star` is commutative. -/
theorem poissonTypeOfCompl_comm {V : Submodule R L}
    (hV : IsCompl V (derivedSeries R L 1).toSubmodule)
    {star : V →ₗ[R] V →ₗ[R] LieAlgebra.center R L}
    (hcomm : ∀ u v : V, star u v = star v u) (x y : L) :
    poissonTypeOfCompl hV star x y = poissonTypeOfCompl hV star y x := by
  simp only [poissonTypeOfCompl_apply, hcomm]

/-- `poissonTypeOfCompl hV star` unconditionally satisfies the transposed Leibniz rule. -/
theorem poissonTypeOfCompl_transposedLeibniz {V : Submodule R L}
    (hV : IsCompl V (derivedSeries R L 1).toSubmodule)
    (star : V →ₗ[R] V →ₗ[R] LieAlgebra.center R L) (x y z : L) :
    (2 : ℕ) • poissonTypeOfCompl hV star z ⁅x, y⁆ =
      ⁅poissonTypeOfCompl hV star z x, y⁆ + ⁅x, poissonTypeOfCompl hV star z y⁆ := by
  rw [poissonTypeOfCompl_eq_zero_of_mem_derived_right hV star z
      (bracket_mem_derivedSeries_one x y), smul_zero,
    lie_eq_zero_of_mem_center_left (poissonTypeOfCompl_mem_center hV star z x) y,
    lie_eq_zero_of_mem_center_right (poissonTypeOfCompl_mem_center hV star z y) x, add_zero]

/-- When `(LieAlgebra.center R L).toSubmodule ≤ V`, associativity of `poissonTypeOfCompl hV star`
is equivalent to associativity of `star` on `V`. -/
theorem poissonTypeOfCompl_assoc_iff {V : Submodule R L}
    (hV : IsCompl V (derivedSeries R L 1).toSubmodule)
    (hZV : (LieAlgebra.center R L).toSubmodule ≤ V)
    (star : V →ₗ[R] V →ₗ[R] LieAlgebra.center R L) :
    (∀ x y z : L,
        poissonTypeOfCompl hV star (poissonTypeOfCompl hV star x y) z =
          poissonTypeOfCompl hV star x (poissonTypeOfCompl hV star y z)) ↔
      (∀ u v w : V,
        star ⟨(star u v : L), hZV (star u v).2⟩ w =
          star u ⟨(star v w : L), hZV (star v w).2⟩) := by
  refine ⟨fun hassoc u v w ↦ ?_, fun hassoc x y z ↦ ?_⟩
  · have h := hassoc u v w
    simp only [poissonTypeOfCompl_apply, Submodule.projectionOnto_apply_left hV,
      Submodule.projectionOnto_apply_of_mem_left hV (hZV (star u v).2),
      Submodule.projectionOnto_apply_of_mem_left hV (hZV (star v w).2)] at h
    exact Subtype.ext h
  · simp only [poissonTypeOfCompl_apply,
      Submodule.projectionOnto_apply_of_mem_left hV (hZV (star _ _).2)]
    exact congrArg Subtype.val (hassoc _ _ _)

/-- Characterization of `IsTransposedPoissonMul (poissonTypeOfCompl hV star)` when
`(LieAlgebra.center R L).toSubmodule ≤ V` and `star` is symmetric. -/
theorem isTransposedPoissonMul_poissonTypeOfCompl_iff {V : Submodule R L}
    (hV : IsCompl V (derivedSeries R L 1).toSubmodule)
    (hZV : (LieAlgebra.center R L).toSubmodule ≤ V)
    {star : V →ₗ[R] V →ₗ[R] LieAlgebra.center R L} (hcomm : ∀ u v : V, star u v = star v u) :
    IsTransposedPoissonMul (poissonTypeOfCompl hV star) ↔
      ∀ u v w : V,
        star ⟨(star u v : L), hZV (star u v).2⟩ w =
          star u ⟨(star v w : L), hZV (star v w).2⟩ := by
  rw [isTransposedPoissonMul_iff, ← poissonTypeOfCompl_assoc_iff hV hZV star]
  exact ⟨fun h ↦ h.2.1, fun hassoc ↦
    ⟨poissonTypeOfCompl_comm hV hcomm, hassoc, poissonTypeOfCompl_transposedLeibniz hV star⟩⟩

/-- When `center R L ≤ derivedSeries R L 1`, every triple product of `poissonTypeOfCompl hV star`
vanishes unconditionally. -/
theorem poissonTypeOfCompl_mul_mul_eq_zero_of_center_le_derivedSeries {V : Submodule R L}
    (hV : IsCompl V (derivedSeries R L 1).toSubmodule)
    (hZD : (LieAlgebra.center R L).toSubmodule ≤ (derivedSeries R L 1).toSubmodule)
    (star : V →ₗ[R] V →ₗ[R] LieAlgebra.center R L) (x y z : L) :
    poissonTypeOfCompl hV star (poissonTypeOfCompl hV star x y) z = 0 :=
  poissonTypeOfCompl_eq_zero_of_mem_derived_left hV star
    (hZD (poissonTypeOfCompl_mem_center hV star x y)) z

/-- Unconditional Poisson-type transposed Poisson structure from any symmetric `star` when
`(LieAlgebra.center R L).toSubmodule ≤ (derivedSeries R L 1).toSubmodule`. -/
theorem isPoissonTypeMul_poissonTypeOfCompl_of_center_le_derivedSeries {V : Submodule R L}
    (hV : IsCompl V (derivedSeries R L 1).toSubmodule)
    (hZD : (LieAlgebra.center R L).toSubmodule ≤ (derivedSeries R L 1).toSubmodule)
    {star : V →ₗ[R] V →ₗ[R] LieAlgebra.center R L} (hcomm : ∀ u v : V, star u v = star v u) :
    IsPoissonTypeMul (poissonTypeOfCompl hV star) := by
  refine ⟨⟨poissonTypeOfCompl_comm hV hcomm, fun x y z ↦ ?_,
      poissonTypeOfCompl_transposedLeibniz hV star⟩, poissonTypeOfCompl_mem_center hV star,
    fun x hx y ↦ poissonTypeOfCompl_eq_zero_of_mem_derived_left hV star hx y⟩
  rw [poissonTypeOfCompl_mul_mul_eq_zero_of_center_le_derivedSeries hV hZD star x y z,
    poissonTypeOfCompl_eq_zero_of_mem_derived_right hV star x
      (hZD (poissonTypeOfCompl_mem_center hV star y z))]
end PoissonType

/-! ### 3. Derived-center ideal, inner $\delta$-derivations, and mutational structures -/

section Mutational
variable {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]

variable (R L) in
/-- The Lie ideal `C_L([L, L]) ∩ [L, L]` of elements of `derivedSeries R L 1` commuting with all
of `derivedSeries R L 1` (the center of `derivedSeries R L 1` as an ideal of `L`). -/
@[expose]
def derivedCenterIdeal : LieIdeal R L where
  carrier := {c : L | c ∈ derivedSeries R L 1 ∧ ∀ x ∈ derivedSeries R L 1, ⁅c, x⁆ = 0}
  add_mem' {a b} ha hb :=
    ⟨add_mem ha.1 hb.1, fun x hx ↦ by rw [add_lie, ha.2 x hx, hb.2 x hx, add_zero]⟩
  zero_mem' := ⟨zero_mem _, fun _ _ ↦ zero_lie _⟩
  smul_mem' r {a} ha :=
    ⟨(derivedSeries R L 1).smul_mem r ha.1, fun x hx ↦ by rw [smul_lie, ha.2 x hx, smul_zero]⟩
  lie_mem {a c} hc := by
    refine ⟨LieSubmodule.lie_mem _ hc.1, fun x hx ↦ ?_⟩
    have hxc : ⁅x, c⁆ = 0 := by rw [← lie_skew x c, hc.2 x hx, neg_zero]
    have h1 : ⁅⁅x, a⁆, c⁆ = 0 := by
      rw [← lie_skew ⁅x, a⁆ c, hc.2 ⁅x, a⁆ (bracket_mem_derivedSeries_one x a), neg_zero]
    rw [← lie_skew ⁅a, c⁆ x, leibniz_lie x a c, h1, hxc, lie_zero, add_zero, neg_zero]

theorem mem_derivedCenterIdeal_iff {c : L} :
    c ∈ derivedCenterIdeal R L ↔
      c ∈ derivedSeries R L 1 ∧ ∀ x ∈ derivedSeries R L 1, ⁅c, x⁆ = 0 := Iff.rfl

/-- Bridge between `LieAlgebra.derivedCenterIdeal R L` and
`LieAlgebra.center R (derivedSeries R L 1)`. -/
theorem mem_derivedCenterIdeal_iff_mem_center_derivedSeries {c : L} :
    c ∈ derivedCenterIdeal R L ↔
      ∃ hc : c ∈ derivedSeries R L 1,
        (⟨c, hc⟩ : derivedSeries R L 1) ∈ LieAlgebra.center R (derivedSeries R L 1) := by
  rw [mem_derivedCenterIdeal_iff]
  refine ⟨fun ⟨hc, hcomm⟩ ↦ ⟨hc, (LieModule.mem_maxTrivSubmodule _ _ _ _).mpr fun ⟨x, hx⟩ ↦
      Subtype.ext (by change ⁅x, c⁆ = 0; rw [← lie_skew x c, hcomm x hx, neg_zero])⟩,
    fun ⟨hc, hcent⟩ ↦ ⟨hc, fun x hx ↦ ?_⟩⟩
  have h := congrArg Subtype.val ((LieModule.mem_maxTrivSubmodule _ _ _ _).mp hcent ⟨x, hx⟩)
  change ⁅x, c⁆ = 0 at h
  rw [← lie_skew c x, h, neg_zero]

/-- If `c ∈ derivedCenterIdeal R L`, then `LieAlgebra.ad R L c` is a `δ`-derivation for any `δ`. -/
theorem IsDeltaDerivation.ad_of_mem_derivedCenterIdeal {c : L}
    (hc : c ∈ derivedCenterIdeal R L) (δ : R) :
    IsDeltaDerivation δ (LieAlgebra.ad R L c) := fun x y ↦ by
  simp only [LieAlgebra.ad_apply]
  have hjac : ⁅⁅c, x⁆, y⁆ + ⁅x, ⁅c, y⁆⁆ = ⁅c, ⁅x, y⁆⁆ := (leibniz_lie c x y).symm
  rw [hjac, hc.2 ⁅x, y⁆ (bracket_mem_derivedSeries_one x y), smul_zero]

/-- The *mutational multiplication* attached to `c : L`: `(a, b) ↦ ⁅⁅a, c⁆, b⁆`. -/
@[expose]
def mutationalMul (c : L) : L →ₗ[R] L →ₗ[R] L :=
  LinearMap.mk₂ R (fun a b ↦ ⁅⁅a, c⁆, b⁆)
    (fun _ _ _ ↦ by rw [add_lie, add_lie]) (fun _ _ _ ↦ by rw [smul_lie, smul_lie])
    (fun _ _ _ ↦ lie_add _ _ _) (fun _ _ _ ↦ lie_smul _ _ _)

/-- Definitional unfolding of `LieAlgebra.mutationalMul`. -/
theorem mutationalMul_def (c : L) :
    mutationalMul (R := R) c = LinearMap.mk₂ R (fun a b ↦ ⁅⁅a, c⁆, b⁆)
      (fun _ _ _ ↦ by rw [add_lie, add_lie]) (fun _ _ _ ↦ by rw [smul_lie, smul_lie])
      (fun _ _ _ ↦ lie_add _ _ _) (fun _ _ _ ↦ lie_smul _ _ _) := rfl

@[simp, grind =] theorem mutationalMul_apply (c a b : L) :
    mutationalMul (R := R) c a b = ⁅⁅a, c⁆, b⁆ := rfl

/-- Left multiplication `mutationalMul c a` equals `LieAlgebra.ad R L ⁅a, c⁆`. -/
theorem mutationalMul_apply_eq_ad (c a : L) :
    mutationalMul (R := R) c a = LieAlgebra.ad R L ⁅a, c⁆ := by
  ext b; simp only [mutationalMul_apply, LieAlgebra.ad_apply]

/-- For `c ∈ derivedCenterIdeal R L`, `mutationalMul c` is commutative. -/
theorem mutationalMul_comm {c : L} (hc : c ∈ derivedCenterIdeal R L) (a b : L) :
    mutationalMul (R := R) c a b = mutationalMul (R := R) c b a := by
  simp only [mutationalMul_apply]
  have hleib := leibniz_lie c a b
  rw [hc.2 ⁅a, b⁆ (bracket_mem_derivedSeries_one a b), ← lie_skew c a, neg_lie, ← lie_skew c b,
    lie_neg, ← lie_skew a ⁅b, c⁆, neg_neg] at hleib
  exact eq_of_sub_eq_zero (by rw [sub_eq_add_neg, ← neg_eq_zero, neg_add, neg_neg, ← hleib])

/-- For `c ∈ derivedCenterIdeal R L`, every triple product of `mutationalMul c` vanishes. -/
theorem mutationalMul_assoc_eq_zero {c : L} (hc : c ∈ derivedCenterIdeal R L) (a b d : L) :
    mutationalMul (R := R) c (mutationalMul (R := R) c a b) d = 0 ∧
      mutationalMul (R := R) c a (mutationalMul (R := R) c b d) = 0 := by
  have hac : ⁅a, c⁆ ∈ derivedCenterIdeal R L := LieSubmodule.lie_mem _ hc
  refine ⟨?_, hac.2 _ (bracket_mem_derivedSeries_one ⁅b, c⁆ d)⟩
  simp only [mutationalMul_apply]
  have h1 : ⁅⁅⁅a, c⁆, b⁆, c⁆ = 0 := by
    rw [← lie_skew ⁅⁅a, c⁆, b⁆ c, hc.2 _ (bracket_mem_derivedSeries_one ⁅a, c⁆ b), neg_zero]
  rw [h1, zero_lie]

/-- For `c ∈ derivedCenterIdeal R L`, `mutationalMul c` is a transposed Poisson structure on `L`.
-/
theorem isTransposedPoissonMul_mutationalMul {c : L} (hc : c ∈ derivedCenterIdeal R L) :
    IsTransposedPoissonMul (mutationalMul (R := R) c) := by
  refine ⟨mutationalMul_comm hc, fun a b d ↦ ?_, fun x y z ↦ ?_⟩
  · have h := mutationalMul_assoc_eq_zero hc a b d; rw [h.1, h.2]
  · have hzc : ⁅z, c⁆ ∈ derivedCenterIdeal R L := LieSubmodule.lie_mem _ hc
    have hleib : ⁅⁅⁅z, c⁆, x⁆, y⁆ + ⁅x, ⁅⁅z, c⁆, y⁆⁆ = ⁅⁅z, c⁆, ⁅x, y⁆⁆ :=
      (leibniz_lie ⁅z, c⁆ x y).symm
    simp only [mutationalMul_apply]
    rw [hleib, hzc.2 ⁅x, y⁆ (bracket_mem_derivedSeries_one x y), smul_zero]
end Mutational

/-! ### 4. Orthogonal sums of transposed Poisson structures -/

section Orthogonal
variable {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]

/-- Two `R`-bilinear multiplications `μ₁, μ₂` are *orthogonal* if all mixed triple products
vanish. -/
@[expose]
def IsOrthogonalMul (μ₁ μ₂ : L →ₗ[R] L →ₗ[R] L) : Prop :=
  (∀ x y z : L, μ₂ (μ₁ x y) z = 0 ∧ μ₂ z (μ₁ x y) = 0) ∧
    (∀ x y z : L, μ₁ (μ₂ x y) z = 0 ∧ μ₁ z (μ₂ x y) = 0)

/-- Definitional unfolding of `LieAlgebra.IsOrthogonalMul`. -/
theorem isOrthogonalMul_def (μ₁ μ₂ : L →ₗ[R] L →ₗ[R] L) :
    IsOrthogonalMul μ₁ μ₂ = ((∀ x y z : L, μ₂ (μ₁ x y) z = 0 ∧ μ₂ z (μ₁ x y) = 0) ∧
      (∀ x y z : L, μ₁ (μ₂ x y) z = 0 ∧ μ₁ z (μ₂ x y) = 0)) := rfl

theorem isOrthogonalMul_iff {μ₁ μ₂ : L →ₗ[R] L →ₗ[R] L} :
    IsOrthogonalMul μ₁ μ₂ ↔ (∀ x y z : L, μ₂ (μ₁ x y) z = 0 ∧ μ₂ z (μ₁ x y) = 0) ∧
      (∀ x y z : L, μ₁ (μ₂ x y) z = 0 ∧ μ₁ z (μ₂ x y) = 0) := Iff.rfl

/-- Symmetry of `LieAlgebra.IsOrthogonalMul`. -/
theorem IsOrthogonalMul.symm {μ₁ μ₂ : L →ₗ[R] L →ₗ[R] L} (h : IsOrthogonalMul μ₁ μ₂) :
    IsOrthogonalMul μ₂ μ₁ := ⟨h.2, h.1⟩

/-- The sum of two orthogonal transposed Poisson structures is a transposed Poisson structure. -/
theorem IsTransposedPoissonMul.add_of_isOrthogonalMul {μ₁ μ₂ : L →ₗ[R] L →ₗ[R] L}
    (h₁ : IsTransposedPoissonMul μ₁) (h₂ : IsTransposedPoissonMul μ₂)
    (horth : IsOrthogonalMul μ₁ μ₂) : IsTransposedPoissonMul (μ₁ + μ₂) := by
  refine ⟨fun x y ↦ ?_, fun x y z ↦ ?_, fun x y z ↦ ?_⟩
  · simp only [LinearMap.add_apply, h₁.mul_comm x y, h₂.mul_comm x y]
  · simp only [LinearMap.add_apply, map_add, (horth.1 x y z).1, (horth.2 x y z).1,
      (horth.1 y z x).2, (horth.2 y z x).2, add_zero, zero_add, h₁.mul_assoc x y z,
      h₂.mul_assoc x y z]
  · simp only [LinearMap.add_apply, smul_add, add_lie, lie_add, h₁.transposedLeibniz x y z,
      h₂.transposedLeibniz x y z]; abel

/-- Every mutational multiplication `mutationalMul c` is orthogonal to every Poisson-type
transposed Poisson structure `μ`. -/
theorem isOrthogonalMul_mutationalMul_of_isPoissonTypeMul (c : L)
    {μ : L →ₗ[R] L →ₗ[R] L} (hμ : IsPoissonTypeMul μ) :
    IsOrthogonalMul (mutationalMul (R := R) c) μ := by
  refine ⟨fun x y z ↦ ?_, fun x y z ↦ ?_⟩
  · have hxy : mutationalMul (R := R) c x y ∈ derivedSeries R L 1 :=
      bracket_mem_derivedSeries_one ⁅x, c⁆ y
    exact ⟨hμ.2.2 _ hxy z, by rw [hμ.1.mul_comm z _, hμ.2.2 _ hxy z]⟩
  · have hxy : μ x y ∈ LieAlgebra.center R L := hμ.2.1 x y
    exact ⟨by rw [mutationalMul_apply, lie_eq_zero_of_mem_center_left hxy c, zero_lie],
      by rw [mutationalMul_apply, lie_eq_zero_of_mem_center_right hxy ⁅z, c⁆]⟩

/-- The sum `mutationalMul c + μ` of a mutational structure (`c ∈ derivedCenterIdeal R L`) and a
Poisson-type transposed Poisson structure `μ` is a transposed Poisson structure. -/
theorem IsTransposedPoissonMul.add_mutationalMul_of_isPoissonTypeMul {c : L}
    (hc : c ∈ derivedCenterIdeal R L) {μ : L →ₗ[R] L →ₗ[R] L}
    (hμ : IsPoissonTypeMul μ) :
    IsTransposedPoissonMul (mutationalMul (R := R) c + μ) :=
  (isTransposedPoissonMul_mutationalMul hc).add_of_isOrthogonalMul hμ.1
    (isOrthogonalMul_mutationalMul_of_isPoissonTypeMul c hμ)
end Orthogonal

end LieAlgebra

/-! ### 5. Pushforward along Lie algebra equivalences -/

namespace LieEquiv
section Pushforward
variable {R L L' L'' : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]
  [LieRing L'] [LieAlgebra R L'] [LieRing L''] [LieAlgebra R L'']

/-- Pushforward of `μ : L →ₗ[R] L →ₗ[R] L` along `φ : L ≃ₗ⁅R⁆ L'`:
`(x, y) ↦ φ (μ (φ.symm x) (φ.symm y))`. -/
@[expose]
def pushforwardMul (φ : L ≃ₗ⁅R⁆ L') (μ : L →ₗ[R] L →ₗ[R] L) : L' →ₗ[R] L' →ₗ[R] L' :=
  LinearMap.mk₂ R (fun x y ↦ φ (μ (φ.symm x) (φ.symm y)))
    (fun _ _ _ ↦ by simp only [map_add, LinearMap.add_apply])
    (fun _ _ _ ↦ by simp only [map_smul, LinearMap.smul_apply])
    (fun _ _ _ ↦ by simp only [map_add]) (fun _ _ _ ↦ by simp only [map_smul])

/-- Definitional unfolding of `LieEquiv.pushforwardMul`. -/
theorem pushforwardMul_def (φ : L ≃ₗ⁅R⁆ L') (μ : L →ₗ[R] L →ₗ[R] L) :
    φ.pushforwardMul μ = LinearMap.mk₂ R (fun x y ↦ φ (μ (φ.symm x) (φ.symm y)))
      (fun _ _ _ ↦ by simp only [map_add, LinearMap.add_apply])
      (fun _ _ _ ↦ by simp only [map_smul, LinearMap.smul_apply])
      (fun _ _ _ ↦ by simp only [map_add]) (fun _ _ _ ↦ by simp only [map_smul]) := rfl

@[simp, grind =] theorem pushforwardMul_apply (φ : L ≃ₗ⁅R⁆ L') (μ : L →ₗ[R] L →ₗ[R] L) (x y : L') :
    φ.pushforwardMul μ x y = φ (μ (φ.symm x) (φ.symm y)) := rfl

@[simp, grind =] theorem pushforwardMul_refl (μ : L →ₗ[R] L →ₗ[R] L) :
    (LieEquiv.refl : L ≃ₗ⁅R⁆ L).pushforwardMul μ = μ := by ext x y; rfl

/-- Functoriality of `LieEquiv.pushforwardMul` under composition of Lie equivalences. -/
theorem pushforwardMul_trans (φ : L ≃ₗ⁅R⁆ L') (ψ : L' ≃ₗ⁅R⁆ L'') (μ : L →ₗ[R] L →ₗ[R] L) :
    (φ.trans ψ).pushforwardMul μ = ψ.pushforwardMul (φ.pushforwardMul μ) := by ext x y; rfl

/-- Pushforward of a mutational multiplication along `φ` equals `mutationalMul (φ c)`. -/
theorem pushforwardMul_mutationalMul (φ : L ≃ₗ⁅R⁆ L') (c : L) :
    φ.pushforwardMul (LieAlgebra.mutationalMul (R := R) c) =
      LieAlgebra.mutationalMul (R := R) (φ c) := by
  ext x y
  simp only [pushforwardMul_apply, LieAlgebra.mutationalMul_apply, φ.map_lie, φ.apply_symm_apply]

/-- Canonical `LieAlgebra.TransposedPoissonEquiv` witnessing pushforward along `φ`. -/
@[expose]
def transposedPoissonEquivPushforward (φ : L ≃ₗ⁅R⁆ L') (μ : L →ₗ[R] L →ₗ[R] L) :
    LieAlgebra.TransposedPoissonEquiv μ (φ.pushforwardMul μ) where
  toLieEquiv := φ
  map_mul' x y := by simp [pushforwardMul_apply]
end Pushforward
end LieEquiv

namespace LieAlgebra
section PushforwardTransfer
variable {R L L' : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]
  [LieRing L'] [LieAlgebra R L']

/-- Pushing forward a transposed Poisson structure along `φ : L ≃ₗ⁅R⁆ L'` preserves it. -/
theorem IsTransposedPoissonMul.pushforward (φ : L ≃ₗ⁅R⁆ L') {μ : L →ₗ[R] L →ₗ[R] L}
    (hμ : IsTransposedPoissonMul μ) : IsTransposedPoissonMul (φ.pushforwardMul μ) :=
  (φ.transposedPoissonEquivPushforward μ).isTransposedPoissonMul_iff.mp hμ
end PushforwardTransfer

/-! ### 6. Concrete nontrivial witnesses -/

section Witnesses
attribute [local instance 100] LieRing.ofAssociativeRing
variable (R : Type*) [CommRing R]

/-- A concrete Poisson-type multiplication on `TauCeti.heisenberg R`:
`(A, B) ↦ (A 0 1 * B 0 1) • heisenbergZ R`. -/
@[expose]
def heisenbergPoissonTypeMul :
    TauCeti.heisenberg R →ₗ[R] TauCeti.heisenberg R →ₗ[R] TauCeti.heisenberg R :=
  LinearMap.mk₂ R (fun (A B : TauCeti.heisenberg R) ↦
      ((A : Matrix (Fin 3) (Fin 3) R) 0 1 * (B : Matrix (Fin 3) (Fin 3) R) 0 1) •
        TauCeti.heisenbergZ R)
    (fun _ _ _ ↦ by simp [add_mul, add_smul]) (fun _ _ _ ↦ by simp [mul_assoc, mul_smul])
    (fun _ _ _ ↦ by simp [mul_add, add_smul]) (fun _ _ _ ↦ by simp [mul_left_comm, mul_smul])

@[simp, grind =] theorem heisenbergPoissonTypeMul_apply (A B : TauCeti.heisenberg R) :
    heisenbergPoissonTypeMul R A B =
      ((A : Matrix (Fin 3) (Fin 3) R) 0 1 * (B : Matrix (Fin 3) (Fin 3) R) 0 1) •
        TauCeti.heisenbergZ R := rfl

/-- Specialization of `heisenbergPoissonTypeMul` to `ℚ` agrees with `heisenbergWitnessMul`. -/
theorem heisenbergPoissonTypeMul_rat_eq :
    heisenbergPoissonTypeMul ℚ = heisenbergWitnessMul := rfl

/-- `heisenbergPoissonTypeMul R` is a Poisson-type transposed Poisson structure on
`TauCeti.heisenberg R`. -/
theorem isPoissonTypeMul_heisenbergPoissonTypeMul :
    IsPoissonTypeMul (heisenbergPoissonTypeMul R) := by
  have hmemD : ∀ A : TauCeti.heisenberg R, A ∈ derivedSeries R (TauCeti.heisenberg R) 1 →
      (A : Matrix (Fin 3) (Fin 3) R) 0 1 = 0 := by
    intro A hA
    have hle : (derivedSeries R (TauCeti.heisenberg R) 1).toSubmodule ≤
        Submodule.span R {TauCeti.heisenbergZ R} := by
      rw [← LieIdeal.toLieSubalgebra_toSubmodule, coe_derivedSeries_one_eq, Submodule.span_le]
      rintro _ ⟨X, Y, rfl⟩
      exact Submodule.mem_span_singleton.mpr ⟨_, (TauCeti.lie_eq_smul_heisenbergZ X Y).symm⟩
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp (hle hA); rw [← hc]; simp
  have hzC : ∀ r : R, r • TauCeti.heisenbergZ R ∈ LieAlgebra.center R (TauCeti.heisenberg R) :=
    fun r ↦ (LieModule.mem_maxTrivSubmodule _ _ _ _).mpr fun X ↦ by
      rw [lie_smul, TauCeti.lie_heisenbergZ, smul_zero]
  refine ⟨⟨fun A B ↦ by simp [mul_comm], fun A B C ↦ by simp [heisenbergPoissonTypeMul_apply],
      fun A B C ↦ ?_⟩, fun A B ↦ hzC _, fun A hA B ↦ ?_⟩
  · simp only [heisenbergPoissonTypeMul_apply, hmemD ⁅A, B⁆ (bracket_mem_derivedSeries_one A B),
      mul_zero, zero_smul, smul_zero, smul_lie, lie_smul, TauCeti.heisenbergZ_lie,
      TauCeti.lie_heisenbergZ, add_zero]
  · rw [heisenbergPoissonTypeMul_apply, hmemD A hA, zero_mul, zero_smul]

/-- Over any nontrivial commutative ring `R`, `heisenbergPoissonTypeMul R` is nonzero. -/
theorem heisenbergPoissonTypeMul_ne_zero [Nontrivial R] : heisenbergPoissonTypeMul R ≠ 0 := by
  intro h
  have h1 := congrArg (fun μ ↦ μ (TauCeti.heisenbergX R) (TauCeti.heisenbergX R)) h
  simp only [heisenbergPoissonTypeMul_apply, TauCeti.coe_heisenbergX, Matrix.single_apply,
    and_self, ↓reduceIte, mul_one, one_smul, LinearMap.zero_apply] at h1
  exact TauCeti.heisenbergZ_ne_zero (R := R) h1

/-- The strictly upper triangular generator `E₀₁` of `TauCeti.upperTriangular R (Fin 2)`. -/
@[expose]
def upperTriangularFin2E01 : TauCeti.upperTriangular R (Fin 2) :=
  ⟨Matrix.single 0 1 1, TauCeti.mem_upperTriangular_iff.mpr fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp at hij ⊢⟩

/-- The diagonal generator `E₀₀` of `TauCeti.upperTriangular R (Fin 2)`. -/
@[expose]
def upperTriangularFin2E00 : TauCeti.upperTriangular R (Fin 2) :=
  ⟨Matrix.single 0 0 1, TauCeti.mem_upperTriangular_iff.mpr fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp at hij ⊢⟩

/-- The identity matrix `I₂` inside `TauCeti.upperTriangular R (Fin 2)`. -/
@[expose]
def upperTriangularFin2Id : TauCeti.upperTriangular R (Fin 2) :=
  ⟨(1 : Matrix (Fin 2) (Fin 2) R), TauCeti.mem_upperTriangular_iff.mpr fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp at hij ⊢⟩

private lemma upperTriangularFin2_lie_eq (A B : TauCeti.upperTriangular R (Fin 2)) :
    ⁅A, B⁆ = (((A : Matrix (Fin 2) (Fin 2) R) 0 0 - (A : Matrix (Fin 2) (Fin 2) R) 1 1) *
          (B : Matrix (Fin 2) (Fin 2) R) 0 1 -
        ((B : Matrix (Fin 2) (Fin 2) R) 0 0 - (B : Matrix (Fin 2) (Fin 2) R) 1 1) *
          (A : Matrix (Fin 2) (Fin 2) R) 0 1) • upperTriangularFin2E01 R := by
  have hA := TauCeti.mem_upperTriangular_iff.mp A.2 (i := 1) (j := 0) (by decide)
  have hB := TauCeti.mem_upperTriangular_iff.mp B.2 (i := 1) (j := 0) (by decide)
  apply Subtype.ext; ext i j
  fin_cases i <;> fin_cases j <;>
    simp [upperTriangularFin2E01, LieRing.of_associative_ring_bracket, Matrix.mul_apply,
      Fin.sum_univ_two, hA, hB] <;> ring

private lemma upperTriangularFin2_derived_le :
    (derivedSeries R (TauCeti.upperTriangular R (Fin 2)) 1).toSubmodule ≤
      Submodule.span R {upperTriangularFin2E01 R} := by
  rw [← LieIdeal.toLieSubalgebra_toSubmodule, coe_derivedSeries_one_eq, Submodule.span_le]
  rintro _ ⟨A, B, rfl⟩
  exact Submodule.mem_span_singleton.mpr ⟨_, (upperTriangularFin2_lie_eq R A B).symm⟩

/-- `E₀₁` belongs to `derivedCenterIdeal R (TauCeti.upperTriangular R (Fin 2))`. -/
theorem upperTriangularFin2E01_mem_derivedCenterIdeal :
    upperTriangularFin2E01 R ∈ derivedCenterIdeal R (TauCeti.upperTriangular R (Fin 2)) := by
  have hbr : ⁅upperTriangularFin2E00 R, upperTriangularFin2E01 R⁆ = upperTriangularFin2E01 R := by
    rw [upperTriangularFin2_lie_eq]; simp [upperTriangularFin2E00, upperTriangularFin2E01]
  refine ⟨hbr ▸ bracket_mem_derivedSeries_one (upperTriangularFin2E00 R)
      (upperTriangularFin2E01 R), fun X hX ↦ ?_⟩
  obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.mp (upperTriangularFin2_derived_le R hX)
  rw [← hr, lie_smul, lie_self, smul_zero]

/-- The mutational multiplication attached to `E₀₁` on `TauCeti.upperTriangular R (Fin 2)`. -/
@[expose]
def upperTriangularFin2MutationalMul :
    TauCeti.upperTriangular R (Fin 2) →ₗ[R]
      TauCeti.upperTriangular R (Fin 2) →ₗ[R] TauCeti.upperTriangular R (Fin 2) :=
  mutationalMul (R := R) (upperTriangularFin2E01 R)

/-- Definitional unfolding of `LieAlgebra.upperTriangularFin2MutationalMul`. -/
theorem upperTriangularFin2MutationalMul_def :
    upperTriangularFin2MutationalMul R = mutationalMul (R := R) (upperTriangularFin2E01 R) := rfl

/-- `upperTriangularFin2MutationalMul R` is a transposed Poisson structure on
`TauCeti.upperTriangular R (Fin 2)`. -/
theorem isTransposedPoissonMul_upperTriangularFin2MutationalMul :
    IsTransposedPoissonMul (upperTriangularFin2MutationalMul R) :=
  isTransposedPoissonMul_mutationalMul (upperTriangularFin2E01_mem_derivedCenterIdeal R)

/-- Over any nontrivial commutative ring `R`, `upperTriangularFin2MutationalMul R` is nonzero. -/
theorem upperTriangularFin2MutationalMul_ne_zero [Nontrivial R] :
    upperTriangularFin2MutationalMul R ≠ 0 := by
  intro h
  have h1 := congrArg (fun μ ↦ μ (upperTriangularFin2E00 R) (upperTriangularFin2E00 R)) h
  rw [upperTriangularFin2MutationalMul_def, mutationalMul_apply, LinearMap.zero_apply,
    LinearMap.zero_apply] at h1
  have hcalc : ⁅⁅upperTriangularFin2E00 R, upperTriangularFin2E01 R⁆,
      upperTriangularFin2E00 R⁆ = -(upperTriangularFin2E01 R) := by
    rw [upperTriangularFin2_lie_eq, upperTriangularFin2_lie_eq]
    simp [upperTriangularFin2E00, upperTriangularFin2E01]
  rw [hcalc, neg_eq_zero] at h1
  have h01 := congrArg (fun M : TauCeti.upperTriangular R (Fin 2) ↦
    (M : Matrix (Fin 2) (Fin 2) R) 0 1) h1
  simp [upperTriangularFin2E01] at h01

/-- A concrete central-valued Poisson-type multiplication on `TauCeti.upperTriangular R (Fin 2)`,
sending `(A, B)` to `(A 0 0 * B 0 0) • I₂`. -/
@[expose]
def upperTriangularFin2PoissonTypeMul :
    TauCeti.upperTriangular R (Fin 2) →ₗ[R]
      TauCeti.upperTriangular R (Fin 2) →ₗ[R] TauCeti.upperTriangular R (Fin 2) :=
  LinearMap.mk₂ R (fun (A B : TauCeti.upperTriangular R (Fin 2)) ↦
      ((A : Matrix (Fin 2) (Fin 2) R) 0 0 * (B : Matrix (Fin 2) (Fin 2) R) 0 0) •
        upperTriangularFin2Id R)
    (fun _ _ _ ↦ by simp [add_mul, add_smul]) (fun _ _ _ ↦ by simp [mul_assoc, mul_smul])
    (fun _ _ _ ↦ by simp [mul_add, add_smul]) (fun _ _ _ ↦ by simp [mul_left_comm, mul_smul])

@[simp, grind =] theorem upperTriangularFin2PoissonTypeMul_apply
    (A B : TauCeti.upperTriangular R (Fin 2)) :
    upperTriangularFin2PoissonTypeMul R A B =
      ((A : Matrix (Fin 2) (Fin 2) R) 0 0 * (B : Matrix (Fin 2) (Fin 2) R) 0 0) •
        upperTriangularFin2Id R := rfl

/-- `upperTriangularFin2PoissonTypeMul R` is a Poisson-type transposed Poisson structure on
`TauCeti.upperTriangular R (Fin 2)`. -/
theorem isPoissonTypeMul_upperTriangularFin2PoissonTypeMul :
    IsPoissonTypeMul (upperTriangularFin2PoissonTypeMul R) := by
  have hidC : ∀ r : R, r • upperTriangularFin2Id R ∈
      LieAlgebra.center R (TauCeti.upperTriangular R (Fin 2)) := fun r ↦
    (LieModule.mem_maxTrivSubmodule _ _ _ _).mpr fun X ↦ by
      rw [lie_smul, upperTriangularFin2_lie_eq]; simp [upperTriangularFin2Id]
  have hmemD : ∀ A : TauCeti.upperTriangular R (Fin 2),
      A ∈ derivedSeries R (TauCeti.upperTriangular R (Fin 2)) 1 →
        (A : Matrix (Fin 2) (Fin 2) R) 0 0 = 0 := fun A hA ↦ by
    obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.mp (upperTriangularFin2_derived_le R hA)
    rw [← hr]; simp [upperTriangularFin2E01]
  refine ⟨⟨fun A B ↦ by simp [mul_comm],
      fun A B C ↦ by simp [upperTriangularFin2PoissonTypeMul_apply, upperTriangularFin2Id,
        mul_assoc], fun A B C ↦ ?_⟩, fun A B ↦ hidC _, fun A hA B ↦ ?_⟩
  · simp only [upperTriangularFin2PoissonTypeMul_apply,
      hmemD ⁅A, B⁆ (bracket_mem_derivedSeries_one A B), mul_zero, zero_smul, smul_zero,
      lie_eq_zero_of_mem_center_left (hidC _) B, lie_eq_zero_of_mem_center_right (hidC _) A,
      add_zero]
  · rw [upperTriangularFin2PoissonTypeMul_apply, hmemD A hA, zero_mul, zero_smul]

/-- The orthogonal sum `upperTriangularFin2MutationalMul R + upperTriangularFin2PoissonTypeMul R`
is a transposed Poisson structure on `TauCeti.upperTriangular R (Fin 2)`. -/
theorem isTransposedPoissonMul_upperTriangularFin2_sum :
    IsTransposedPoissonMul
      (upperTriangularFin2MutationalMul R + upperTriangularFin2PoissonTypeMul R) :=
  IsTransposedPoissonMul.add_mutationalMul_of_isPoissonTypeMul
    (upperTriangularFin2E01_mem_derivedCenterIdeal R)
    (isPoissonTypeMul_upperTriangularFin2PoissonTypeMul R)

/-- Over any nontrivial commutative ring `R`, the orthogonal sum on
`TauCeti.upperTriangular R (Fin 2)` is nonzero and distinct from both summands. -/
theorem upperTriangularFin2_sum_ne_summands [Nontrivial R] :
    (upperTriangularFin2MutationalMul R + upperTriangularFin2PoissonTypeMul R) ≠ 0 ∧
      (upperTriangularFin2MutationalMul R + upperTriangularFin2PoissonTypeMul R) ≠
        upperTriangularFin2MutationalMul R ∧
      (upperTriangularFin2MutationalMul R + upperTriangularFin2PoissonTypeMul R) ≠
        upperTriangularFin2PoissonTypeMul R := by
  have hPne : upperTriangularFin2PoissonTypeMul R ≠ 0 := fun h ↦ by
    have h1 := congrArg (fun μ ↦ (μ (upperTriangularFin2E00 R) (upperTriangularFin2E00 R) :
      Matrix (Fin 2) (Fin 2) R) 0 0) h
    simp [upperTriangularFin2PoissonTypeMul_apply, upperTriangularFin2E00,
      upperTriangularFin2Id] at h1
  refine ⟨fun h ↦ ?_, fun h ↦ hPne ?_, fun h ↦ upperTriangularFin2MutationalMul_ne_zero R ?_⟩
  · have h00 := congrArg (fun μ ↦ (μ (upperTriangularFin2E00 R) (upperTriangularFin2E00 R) :
      Matrix (Fin 2) (Fin 2) R) 0 0) h
    simp [upperTriangularFin2MutationalMul_def, upperTriangularFin2_lie_eq,
      upperTriangularFin2E00, upperTriangularFin2E01, upperTriangularFin2Id] at h00
  · refine LinearMap.ext fun A ↦ LinearMap.ext fun B ↦ ?_
    have hAB := congrArg (fun μ ↦ μ A B) h
    simpa only [LinearMap.add_apply, LinearMap.zero_apply, add_eq_left] using hAB
  · refine LinearMap.ext fun A ↦ LinearMap.ext fun B ↦ ?_
    have hAB := congrArg (fun μ ↦ μ A B) h
    simpa only [LinearMap.add_apply, LinearMap.zero_apply, add_eq_right] using hAB
end Witnesses

end LieAlgebra
