module

public import Mathlib.Algebra.Algebra.Operations
public import Mathlib.LinearAlgebra.BilinearMap
public import Mathlib.LinearAlgebra.Dual.Basis
public import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
public import Mathlib.LinearAlgebra.Quotient.Basic
public import Mathlib.LinearAlgebra.StdBasis
public import Mathlib.RingTheory.Ideal.Operations
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# Unimodular Hecke Pairings, Orthogonal Complements, and Modulo-`I` Saturation

This module develops the foundational bilinear-lattice and saturation framework for Hida–Ribet
congruence modules on parabolic and Shimura curve cohomology (K. A. Ribet, *Invent. Math.* **71**
(1983), 193–205; K. A. Ribet, *Invent. Math.* **100** (1990), 431–476, §§5–6; F. Diamond and R.
Taylor, *Invent. Math.* **115** (1994), 435–462, §2).

Over an arbitrary commutative ring `R`, we formalize:

1. **Unimodular Paired Lattices (`UnimodularPairedLattice`)**: `R`-modules `L` equipped with an
   `R`-bilinear pairing `L →ₗ[R] L →ₗ[R] R` whose left curry is a linear equivalence
   `L ≃ₗ[R] Module.Dual R L`, together with symmetry (`IsSymmetricPairing`), skew-symmetry
   (`IsSkewPairing`), reflexivity (`IsReflexivePairing`), left/right nondegeneracy, Riesz
   representation, and orthogonal direct sums (`orthSumLattice`).
2. **Canonical Unimodular Lattice Producers**: the rank-`n` Euclidean dot-product lattice
   `dotLattice n R`, the rank-`2` alternating Poincar\'e–Weil lattice `symplecticPlane R`, and the
   rank-`2` split hyperbolic plane `hyperbolicPlane R`.
3. **Unimodular Ideal Divisibility**: characterization of `I • ⊤` on finite-basis and finitely
   generated free unimodular lattices by `x ∈ I • ⊤ ↔ ∀ z : L, pairing x z ∈ I`.
4. **Right Orthogonal Complements and Ribet Congruence Quotients**: `orthComp P U`,
   `congruenceSubmodule P U = U ⊔ orthComp P U`, `congruenceQuotient P U = L ⧸ (U ⊔ orthComp P U)`,
   Galois closure laws, and double-orthogonal completeness `orthComp P (orthComp P U) = U` over
   integral domains.
5. **Modulo-`I` Saturation and Ihara Reduction Injectivity**: `IsModSaturated I U`, the canonical
   reduction map `modReductionMap I U : (U ⧸ I • ⊤) →ₗ[R] (L ⧸ I • ⊤)`, exact equivalence
   `IsModSaturated I U ↔ Function.Injective (modReductionMap I U)`, linear retraction saturation,
   and automatic modulo-`(ϖ)` saturation of right orthogonal complements over integral domains.

## Main declarations

- `UnimodularPairedLattice`, `IsSymmetricPairing`, `IsSkewPairing`, `IsReflexivePairing`,
  `orthSumLattice`.
- `dotLattice`, `symplecticPlane`, `hyperbolicPlane`, `isSymmetricPairing_dotLattice`,
  `isSkewPairing_symplecticPlane`, `isSymmetricPairing_hyperbolicPlane`.
- `eq_zero_of_forall_pairing_right_eq_zero`, `eq_zero_of_forall_pairing_left_eq_zero`,
  `existsUnique_pairing_right`, `existsUnique_pairing_left_of_isSymmetric`,
  `existsUnique_pairing_left_of_isSkew`.
- `mem_ideal_smul_top_of_pairing_basis_mem`, `mem_ideal_smul_top_iff_forall_pairing_mem`,
  `mem_span_singleton_smul_iff`.
- `orthComp`, `congruenceSubmodule`, `congruenceQuotient`, `orthComp_antitone`, `orthComp_sup`,
  `le_orthComp_orthComp`, `orthComp_orthComp_orthComp`, `orthComp_orthComp_eq_of_smul_mem`.
- `IsModSaturated`, `modReductionMap`, `isModSaturated_iff_injective_modReductionMap`,
  `isModSaturated_of_retraction`, `isModSaturated_orthComp_span_singleton`,
  `symplecticLagSubmodule`, `isModSaturated_symplecticLagSubmodule`, `not_isModSaturated_fiveSpan`.

## Source correspondence

- Subsection `\label{subsec:rll-unimodular-hecke-pairing}`:
  - Definition `\label{def:rll-uhp-unimodular-lattice}`: `UnimodularPairedLattice`,
    `IsSymmetricPairing`, `IsSkewPairing`, `IsReflexivePairing`, `orthSumPairing`,
    `orthSumLattice`.
  - Proposition `\label{prop:rll-uhp-canonical-producers}`: `dotPairing`, `dotLattice`,
    `symplecticPairing`, `symplecticPlane`, `hyperbolicPairing`, `hyperbolicPlane`,
    `isSymmetricPairing_dotLattice`, `isSkewPairing_symplecticPlane`,
    `isSymmetricPairing_hyperbolicPlane`, `isSymmetricPairing_dotLattice_two_int`,
    `isSymmetricPairing_hyperbolicPlane_int`, `isSkewPairing_symplecticPlane_int`,
    `isSkewPairing_genusTwoSymplectic_int`, `isReflexivePairing_dotLattice_two_int`,
    `isReflexivePairing_symplecticPlane_int`.
  - Proposition `\label{prop:rll-uhp-nondegeneracy-riesz}`:
    `eq_zero_of_forall_pairing_right_eq_zero`, `ext_pairing_left`, `existsUnique_pairing_right`,
    `eq_zero_of_forall_pairing_left_eq_zero`, `existsUnique_pairing_left_of_isSymmetric`,
    `existsUnique_pairing_left_of_isSkew`.
  - Theorem `\label{thm:rll-uhp-unimodular-divisibility}`:
    `pairing_mem_ideal_of_mem_smul_top`, `mem_ideal_smul_top_of_pairing_basis_mem`,
    `mem_ideal_smul_top_iff_forall_pairing_mem`, `mem_span_singleton_smul_iff`.
  - Definition `\label{def:rll-uhp-orthcomp-congruence}` and Proposition
    `\label{prop:rll-uhp-orthcomp-galois}`: `orthComp`, `congruenceSubmodule`,
    `congruenceQuotient`, `orthComp_bot`, `orthComp_top`, `orthComp_antitone`, `orthComp_sup`,
    `le_orthComp_orthComp`, `orthComp_orthComp_orthComp`, `orthComp_orthComp_eq_of_smul_mem`.
  - Definition `\label{def:rll-uhp-mod-saturation}` and Theorem
    `\label{thm:rll-uhp-ihara-saturation-iff}`: `IsModSaturated`, `smulTopSubmoduleInclusion`,
    `modReductionMap`, `isModSaturated_iff_injective_modReductionMap`, `isModSaturated_bot`,
    `isModSaturated_top`, `isModSaturated_of_retraction`,
    `isModSaturated_orthComp_span_singleton`.
  - Proposition `\label{prop:rll-uhp-saturation-witnesses}`: `symplecticLagSubmodule`,
    `orthComp_symplecticLagSubmodule`, `isModSaturated_symplecticLagSubmodule`,
    `firstCoordSubmodule`, `isModSaturated_firstCoordSubmodule`, `fiveSpanSubmodule`,
    `not_isModSaturated_fiveSpan`.
-/

@[expose] public section

namespace NumberTheory.GaloisRepresentations.UnimodularHeckePairing

/-! ### Part 1: Unimodular Paired Lattices, Symmetry, Skew-Symmetry, and Nondegeneracy -/

/-- A **unimodular paired lattice** over a commutative ring `R` equips an `R`-module `L` with an
`R`-bilinear pairing `L →ₗ[R] L →ₗ[R] R` whose left curry is a linear equivalence
`L ≃ₗ[R] Module.Dual R L`. -/
@[ext]
structure UnimodularPairedLattice (R : Type*) (L : Type*)
    [CommRing R] [AddCommGroup L] [Module R L] where
  /-- Underlying `R`-bilinear pairing on `L`. -/
  pairing : L →ₗ[R] L →ₗ[R] R
  /-- Witness that the left-curried pairing is an `R`-linear isomorphism with `Module.Dual R L`. -/
  toDualEquiv : L ≃ₗ[R] Module.Dual R L
  /-- Compatibility identifying evaluation of `toDualEquiv` with `pairing`. -/
  toDualEquiv_apply : ∀ x y : L, toDualEquiv x y = pairing x y

section BasicProperties

variable {R L : Type*} [CommRing R] [AddCommGroup L] [Module R L]

/-- Evaluation of `P.toDualEquiv x` at `y` equals `P.pairing x y`. -/
@[simp]
theorem apply_toDualEquiv (P : UnimodularPairedLattice R L) (x y : L) :
    P.toDualEquiv x y = P.pairing x y :=
  P.toDualEquiv_apply x y

/-- Evaluating `P.pairing` at `P.toDualEquiv.symm f` on the left recovers `f y`. -/
@[simp]
theorem pairing_toDualEquiv_symm_left (P : UnimodularPairedLattice R L)
    (f : Module.Dual R L) (y : L) :
    P.pairing (P.toDualEquiv.symm f) y = f y := by
  rw [← P.toDualEquiv_apply, LinearEquiv.apply_symm_apply]

/-- A unimodular pairing is **symmetric** if `P.pairing x y = P.pairing y x` for all `x, y : L`. -/
def IsSymmetricPairing (P : UnimodularPairedLattice R L) : Prop :=
  ∀ x y : L, P.pairing x y = P.pairing y x

/-- Definitional unfolding of `IsSymmetricPairing`. -/
theorem isSymmetricPairing_def (P : UnimodularPairedLattice R L) :
    IsSymmetricPairing P = (∀ x y : L, P.pairing x y = P.pairing y x) :=
  rfl

/-- Characterization of `IsSymmetricPairing`. -/
@[simp]
theorem isSymmetricPairing_iff (P : UnimodularPairedLattice R L) :
    IsSymmetricPairing P ↔ ∀ x y : L, P.pairing x y = P.pairing y x :=
  Iff.rfl

/-- A unimodular pairing is **skew-symmetric** if `P.pairing x y = -P.pairing y x` for all
`x, y : L`. -/
def IsSkewPairing (P : UnimodularPairedLattice R L) : Prop :=
  ∀ x y : L, P.pairing x y = -P.pairing y x

/-- Definitional unfolding of `IsSkewPairing`. -/
theorem isSkewPairing_def (P : UnimodularPairedLattice R L) :
    IsSkewPairing P = (∀ x y : L, P.pairing x y = -P.pairing y x) :=
  rfl

/-- Characterization of `IsSkewPairing`. -/
@[simp]
theorem isSkewPairing_iff (P : UnimodularPairedLattice R L) :
    IsSkewPairing P ↔ ∀ x y : L, P.pairing x y = -P.pairing y x :=
  Iff.rfl

/-- A unimodular pairing is **reflexive** if orthogonality is symmetric: `P.pairing x y = 0`
implies `P.pairing y x = 0` for all `x, y : L`. -/
def IsReflexivePairing (P : UnimodularPairedLattice R L) : Prop :=
  ∀ x y : L, P.pairing x y = 0 → P.pairing y x = 0

/-- Definitional unfolding of `IsReflexivePairing`. -/
theorem isReflexivePairing_def (P : UnimodularPairedLattice R L) :
    IsReflexivePairing P = (∀ x y : L, P.pairing x y = 0 → P.pairing y x = 0) :=
  rfl

/-- Characterization of `IsReflexivePairing`. -/
@[simp]
theorem isReflexivePairing_iff (P : UnimodularPairedLattice R L) :
    IsReflexivePairing P ↔ ∀ x y : L, P.pairing x y = 0 → P.pairing y x = 0 :=
  Iff.rfl

/-- Every symmetric unimodular pairing is reflexive. -/
theorem IsSymmetricPairing.isReflexivePairing {P : UnimodularPairedLattice R L}
    (hSymm : IsSymmetricPairing P) : IsReflexivePairing P := by
  intro x y hxy
  rw [hSymm y x]
  exact hxy

/-- Every skew-symmetric unimodular pairing is reflexive. -/
theorem IsSkewPairing.isReflexivePairing {P : UnimodularPairedLattice R L}
    (hSkew : IsSkewPairing P) : IsReflexivePairing P := by
  intro x y hxy
  rw [hSkew y x, hxy, neg_zero]

/-- **Left nondegeneracy**: if `P.pairing x y = 0` for every `y : L`, then `x = 0`. -/
theorem eq_zero_of_forall_pairing_right_eq_zero (P : UnimodularPairedLattice R L) {x : L}
    (h : ∀ y : L, P.pairing x y = 0) : x = 0 := by
  apply P.toDualEquiv.injective
  rw [map_zero]
  refine LinearMap.ext fun y ↦ ?_
  rw [P.toDualEquiv_apply, LinearMap.zero_apply]
  exact h y

/-- **Left extensionality** of a unimodular pairing: elements agreeing against all right arguments
are equal. -/
theorem ext_pairing_left (P : UnimodularPairedLattice R L) {x₁ x₂ : L}
    (h : ∀ y : L, P.pairing x₁ y = P.pairing x₂ y) : x₁ = x₂ := by
  rw [← sub_eq_zero]
  apply eq_zero_of_forall_pairing_right_eq_zero P
  intro y
  rw [map_sub, LinearMap.sub_apply, h y, sub_self]

/-- **Left Riesz representation**: every linear functional `f : Module.Dual R L` is uniquely
represented as `y ↦ P.pairing x y`. -/
theorem existsUnique_pairing_right (P : UnimodularPairedLattice R L) (f : Module.Dual R L) :
    ∃! x : L, ∀ y : L, P.pairing x y = f y := by
  refine ⟨P.toDualEquiv.symm f, fun y ↦ pairing_toDualEquiv_symm_left P f y, ?_⟩
  intro x hx
  apply P.toDualEquiv.injective
  refine LinearMap.ext fun y ↦ ?_
  rw [P.toDualEquiv_apply, hx y, LinearEquiv.apply_symm_apply]

/-- **Right nondegeneracy** for reflexive unimodular pairings: if `P.pairing x y = 0` for every
`x : L`, then `y = 0`. -/
theorem eq_zero_of_forall_pairing_left_eq_zero (P : UnimodularPairedLattice R L)
    (hRefl : IsReflexivePairing P) {y : L} (h : ∀ x : L, P.pairing x y = 0) : y = 0 :=
  eq_zero_of_forall_pairing_right_eq_zero P fun x ↦ hRefl x y (h x)

/-- **Right Riesz representation** for symmetric unimodular pairings. -/
theorem existsUnique_pairing_left_of_isSymmetric (P : UnimodularPairedLattice R L)
    (hSymm : IsSymmetricPairing P) (f : Module.Dual R L) :
    ∃! y : L, ∀ x : L, P.pairing x y = f x := by
  refine ⟨P.toDualEquiv.symm f, ?_, ?_⟩
  · intro x
    rw [hSymm x, pairing_toDualEquiv_symm_left]
  · intro y hy
    apply P.toDualEquiv.injective
    refine LinearMap.ext fun x ↦ ?_
    rw [P.toDualEquiv_apply, ← hSymm x y, hy x, LinearEquiv.apply_symm_apply]

/-- **Right Riesz representation** for skew-symmetric unimodular pairings. -/
theorem existsUnique_pairing_left_of_isSkew (P : UnimodularPairedLattice R L)
    (hSkew : IsSkewPairing P) (f : Module.Dual R L) :
    ∃! y : L, ∀ x : L, P.pairing x y = f x := by
  refine ⟨-P.toDualEquiv.symm f, ?_, ?_⟩
  · intro x
    rw [LinearMap.map_neg, hSkew x (P.toDualEquiv.symm f), neg_neg,
      pairing_toDualEquiv_symm_left]
  · intro y hy
    apply P.toDualEquiv.injective
    refine LinearMap.ext fun x ↦ ?_
    rw [P.toDualEquiv_apply, hSkew y x, hy x, map_neg, LinearEquiv.apply_symm_apply,
      LinearMap.neg_apply]

end BasicProperties

section OrthogonalDirectSum

variable {R L₁ L₂ : Type*} [CommRing R]
variable [AddCommGroup L₁] [Module R L₁] [AddCommGroup L₂] [Module R L₂]

/-- Underlying `R`-bilinear pairing `(x, y) ↦ P₁.pairing x.1 y.1 + P₂.pairing x.2 y.2` on
`L₁ × L₂`. -/
def orthSumPairing (P₁ : UnimodularPairedLattice R L₁)
    (P₂ : UnimodularPairedLattice R L₂) : (L₁ × L₂) →ₗ[R] (L₁ × L₂) →ₗ[R] R :=
  LinearMap.mk₂ R (fun x y ↦ P₁.pairing x.1 y.1 + P₂.pairing x.2 y.2)
    (fun x x' y ↦ by
      simp only [Prod.fst_add, Prod.snd_add, map_add, LinearMap.add_apply]
      ring)
    (fun r x y ↦ by
      simp only [Prod.smul_fst, Prod.smul_snd, map_smul, LinearMap.smul_apply, smul_eq_mul]
      ring)
    (fun x y y' ↦ by
      simp only [Prod.fst_add, Prod.snd_add, map_add]
      ring)
    (fun r x y ↦ by
      simp only [Prod.smul_fst, Prod.smul_snd, map_smul, smul_eq_mul]
      ring)

/-- Evaluation formula for `orthSumPairing P₁ P₂`. -/
@[simp]
theorem orthSumPairing_apply (P₁ : UnimodularPairedLattice R L₁)
    (P₂ : UnimodularPairedLattice R L₂) (x y : L₁ × L₂) :
    orthSumPairing P₁ P₂ x y = P₁.pairing x.1 y.1 + P₂.pairing x.2 y.2 :=
  rfl

/-- The **orthogonal direct sum** of two unimodular paired lattices `P₁` and `P₂` over `R` on the
product module `L₁ × L₂`, with pairing `(x, y) ↦ P₁.pairing x.1 y.1 + P₂.pairing x.2 y.2`. -/
def orthSumLattice (P₁ : UnimodularPairedLattice R L₁) (P₂ : UnimodularPairedLattice R L₂) :
    UnimodularPairedLattice R (L₁ × L₂) where
  pairing := orthSumPairing P₁ P₂
  toDualEquiv :=
    LinearEquiv.ofLinearMap (orthSumPairing P₁ P₂)
      { toFun := fun f ↦
          (P₁.toDualEquiv.symm (f.comp (LinearMap.inl R L₁ L₂)),
           P₂.toDualEquiv.symm (f.comp (LinearMap.inr R L₁ L₂)))
        map_add' := fun f g ↦ by
          ext1
          · simp [LinearMap.add_comp]
          · simp [LinearMap.add_comp]
        map_smul' := fun r f ↦ by
          ext1
          · simp [LinearMap.smul_comp]
          · simp [LinearMap.smul_comp] }
      (LinearMap.ext fun f ↦ LinearMap.ext fun y ↦ by
        simp only [LinearMap.comp_apply, LinearMap.coe_mk, AddHom.coe_mk, orthSumPairing_apply,
          pairing_toDualEquiv_symm_left, LinearMap.inl_apply, LinearMap.inr_apply,
          LinearMap.id_apply]
        rw [← map_add]
        congr 1
        ext
        · simp
        · simp)
      (LinearMap.ext fun x ↦ by
        ext1
        · apply P₁.toDualEquiv.injective
          refine LinearMap.ext fun y₁ ↦ ?_
          simp
        · apply P₂.toDualEquiv.injective
          refine LinearMap.ext fun y₂ ↦ ?_
          simp)
  toDualEquiv_apply := fun _ _ ↦ rfl

end OrthogonalDirectSum

/-! ### Part 2: Canonical Unimodular Lattice Producers (`dotLattice`, `symplecticPlane`,
`hyperbolicPlane`) -/

/-- Standard `R`-bilinear dot-product form `(x, y) ↦ ∑ i : Fin n, x i * y i` on `Fin n → R`. -/
def dotPairing (n : ℕ) (R : Type*) [CommRing R] :
    (Fin n → R) →ₗ[R] (Fin n → R) →ₗ[R] R :=
  LinearMap.mk₂ R (fun x y ↦ ∑ i : Fin n, x i * y i)
    (fun x x' y ↦ by simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib])
    (fun r x y ↦ by
      simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by ring)
    (fun x y y' ↦ by simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib])
    (fun r x y ↦ by
      simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by ring)

/-- Evaluation formula for `dotPairing n R`. -/
@[simp]
theorem dotPairing_apply (n : ℕ) {R : Type*} [CommRing R] (x y : Fin n → R) :
    dotPairing n R x y = ∑ i : Fin n, x i * y i :=
  rfl

/-- Standard unimodular **dot-product lattice** on `Fin n → R` over any commutative ring `R`,
with bilinear form `x, y ↦ ∑ i : Fin n, x i * y i`. -/
def dotLattice (n : ℕ) (R : Type*) [CommRing R] :
    UnimodularPairedLattice R (Fin n → R) where
  pairing := dotPairing n R
  toDualEquiv :=
    LinearEquiv.ofLinearMap (dotPairing n R)
      { toFun := fun f i ↦ f (Pi.single i 1)
        map_add' := fun f g ↦ by
          ext i
          simp
        map_smul' := fun r f ↦ by
          ext i
          simp }
      (LinearMap.ext fun f ↦ LinearMap.ext fun y ↦ by
        simp only [LinearMap.comp_apply, LinearMap.coe_mk, AddHom.coe_mk, dotPairing_apply,
          LinearMap.id_apply]
        have hy : y = ∑ i : Fin n, y i • Pi.single i (1 : R) := by
          ext j
          rw [Finset.sum_apply, Finset.sum_eq_single j]
          · simp
          · intro i _ hij
            simp [Pi.single_eq_of_ne hij.symm]
          · intro hj
            exact absurd (Finset.mem_univ j) hj
        conv_rhs => rw [hy, map_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [map_smul, smul_eq_mul, mul_comm])
      (LinearMap.ext fun x ↦ by
        ext i
        simp only [LinearMap.comp_apply, LinearMap.coe_mk, AddHom.coe_mk, dotPairing_apply,
          LinearMap.id_apply]
        rw [Finset.sum_eq_single i]
        · simp
        · intro j _ hji
          rw [Pi.single_eq_of_ne hji, mul_zero]
        · intro hi
          exact absurd (Finset.mem_univ i) hi)
  toDualEquiv_apply := fun _ _ ↦ rfl

/-- Evaluation formula for the pairing on `dotLattice n R`. -/
@[simp]
theorem dotLattice_pairing_apply (n : ℕ) {R : Type*} [CommRing R] (x y : Fin n → R) :
    (dotLattice n R).pairing x y = ∑ i : Fin n, x i * y i :=
  rfl

/-- Inverse duality formula on `dotLattice n R`. -/
@[scoped simp]
theorem dotLattice_toDualEquiv_symm_apply (n : ℕ) {R : Type*} [CommRing R]
    (f : Module.Dual R (Fin n → R)) (i : Fin n) :
    (dotLattice n R).toDualEquiv.symm f i = f (Pi.single i 1) :=
  rfl

/-- Standard alternating `R`-bilinear form `(x, y) ↦ x.1 * y.2 - x.2 * y.1` on `R × R`. -/
def symplecticPairing (R : Type*) [CommRing R] : (R × R) →ₗ[R] (R × R) →ₗ[R] R :=
  LinearMap.mk₂ R (fun x y ↦ x.1 * y.2 - x.2 * y.1)
    (fun x x' y ↦ by
      simp only [Prod.fst_add, Prod.snd_add]
      ring)
    (fun r x y ↦ by
      simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      ring)
    (fun x y y' ↦ by
      simp only [Prod.fst_add, Prod.snd_add]
      ring)
    (fun r x y ↦ by
      simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      ring)

/-- Evaluation formula for `symplecticPairing R`. -/
@[simp]
theorem symplecticPairing_apply {R : Type*} [CommRing R] (x y : R × R) :
    symplecticPairing R x y = x.1 * y.2 - x.2 * y.1 :=
  rfl

/-- Standard rank-`2` skew-symmetric **symplectic plane** over `R` on `R × R`, with alternating
pairing `(x₁, x₂), (y₁, y₂) ↦ x₁ * y₂ - x₂ * y₁` modeling the cup-product / Weil pairing on
`H¹(X₀(Np), R)`. -/
def symplecticPlane (R : Type*) [CommRing R] :
    UnimodularPairedLattice R (R × R) where
  pairing := symplecticPairing R
  toDualEquiv :=
    LinearEquiv.ofLinearMap (symplecticPairing R)
      { toFun := fun f ↦ (f (0, 1), -f (1, 0))
        map_add' := fun f g ↦ by
          ext
          · simp
          · simp
            ring
        map_smul' := fun r f ↦ by
          ext
          · simp
          · simp }
      (LinearMap.ext fun f ↦ LinearMap.ext fun y ↦ by
        simp only [LinearMap.comp_apply, LinearMap.coe_mk, AddHom.coe_mk, symplecticPairing_apply,
          LinearMap.id_apply]
        have hy : y = y.1 • ((1 : R), (0 : R)) + y.2 • ((0 : R), (1 : R)) := by
          ext
          · simp
          · simp
        conv_rhs => rw [hy, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
        ring)
      (LinearMap.ext fun x ↦ by
        ext
        · simp
        · simp)
  toDualEquiv_apply := fun _ _ ↦ rfl

/-- Evaluation formula for `symplecticPlane R`. -/
@[simp]
theorem symplecticPlane_pairing_apply {R : Type*} [CommRing R] (x y : R × R) :
    (symplecticPlane R).pairing x y = x.1 * y.2 - x.2 * y.1 :=
  rfl

/-- Standard split hyperbolic `R`-bilinear form `(x, y) ↦ x.1 * y.2 + x.2 * y.1` on `R × R`. -/
def hyperbolicPairing (R : Type*) [CommRing R] : (R × R) →ₗ[R] (R × R) →ₗ[R] R :=
  LinearMap.mk₂ R (fun x y ↦ x.1 * y.2 + x.2 * y.1)
    (fun x x' y ↦ by
      simp only [Prod.fst_add, Prod.snd_add]
      ring)
    (fun r x y ↦ by
      simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      ring)
    (fun x y y' ↦ by
      simp only [Prod.fst_add, Prod.snd_add]
      ring)
    (fun r x y ↦ by
      simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      ring)

/-- Evaluation formula for `hyperbolicPairing R`. -/
@[simp]
theorem hyperbolicPairing_apply {R : Type*} [CommRing R] (x y : R × R) :
    hyperbolicPairing R x y = x.1 * y.2 + x.2 * y.1 :=
  rfl

/-- Standard rank-`2` symmetric **split hyperbolic plane** over `R` on `R × R`, with pairing
`(x₁, x₂), (y₁, y₂) ↦ x₁ * y₂ + x₂ * y₁`. -/
def hyperbolicPlane (R : Type*) [CommRing R] :
    UnimodularPairedLattice R (R × R) where
  pairing := hyperbolicPairing R
  toDualEquiv :=
    LinearEquiv.ofLinearMap (hyperbolicPairing R)
      { toFun := fun f ↦ (f (0, 1), f (1, 0))
        map_add' := fun f g ↦ by
          ext
          · simp
          · simp
        map_smul' := fun r f ↦ by
          ext
          · simp
          · simp }
      (LinearMap.ext fun f ↦ LinearMap.ext fun y ↦ by
        simp only [LinearMap.comp_apply, LinearMap.coe_mk, AddHom.coe_mk, hyperbolicPairing_apply,
          LinearMap.id_apply]
        have hy : y = y.1 • ((1 : R), (0 : R)) + y.2 • ((0 : R), (1 : R)) := by
          ext
          · simp
          · simp
        conv_rhs => rw [hy, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
        ring)
      (LinearMap.ext fun x ↦ by
        ext
        · simp
        · simp)
  toDualEquiv_apply := fun _ _ ↦ rfl

/-- Evaluation formula for `hyperbolicPlane R`. -/
@[simp]
theorem hyperbolicPlane_pairing_apply {R : Type*} [CommRing R] (x y : R × R) :
    (hyperbolicPlane R).pairing x y = x.1 * y.2 + x.2 * y.1 :=
  rfl

/-- Evaluation formula for `orthSumLattice P₁ P₂`. -/
@[simp]
theorem orthSumLattice_pairing_apply {R L₁ L₂ : Type*} [CommRing R]
    [AddCommGroup L₁] [Module R L₁] [AddCommGroup L₂] [Module R L₂]
    (P₁ : UnimodularPairedLattice R L₁) (P₂ : UnimodularPairedLattice R L₂)
    (x y : L₁ × L₂) :
    (orthSumLattice P₁ P₂).pairing x y = P₁.pairing x.1 y.1 + P₂.pairing x.2 y.2 :=
  rfl

/-- Orthogonal direct sum preserves symmetry of unimodular pairings. -/
theorem IsSymmetricPairing.orthSum {R L₁ L₂ : Type*} [CommRing R]
    [AddCommGroup L₁] [Module R L₁] [AddCommGroup L₂] [Module R L₂]
    {P₁ : UnimodularPairedLattice R L₁} {P₂ : UnimodularPairedLattice R L₂}
    (h₁ : IsSymmetricPairing P₁) (h₂ : IsSymmetricPairing P₂) :
    IsSymmetricPairing (orthSumLattice P₁ P₂) := by
  intro x y
  simp only [orthSumLattice_pairing_apply, h₁ x.1 y.1, h₂ x.2 y.2]

/-- Orthogonal direct sum preserves skew-symmetry of unimodular pairings. -/
theorem IsSkewPairing.orthSum {R L₁ L₂ : Type*} [CommRing R]
    [AddCommGroup L₁] [Module R L₁] [AddCommGroup L₂] [Module R L₂]
    {P₁ : UnimodularPairedLattice R L₁} {P₂ : UnimodularPairedLattice R L₂}
    (h₁ : IsSkewPairing P₁) (h₂ : IsSkewPairing P₂) :
    IsSkewPairing (orthSumLattice P₁ P₂) := by
  intro x y
  simp only [orthSumLattice_pairing_apply, h₁ x.1 y.1, h₂ x.2 y.2]
  ring

/-- The standard dot-product lattice `dotLattice n R` is symmetric. -/
theorem isSymmetricPairing_dotLattice (n : ℕ) (R : Type*) [CommRing R] :
    IsSymmetricPairing (dotLattice n R) := by
  intro x y
  simp only [dotLattice_pairing_apply]
  exact Finset.sum_congr rfl fun i _ ↦ mul_comm (x i) (y i)

/-- The standard symplectic plane `symplecticPlane R` is skew-symmetric. -/
theorem isSkewPairing_symplecticPlane (R : Type*) [CommRing R] :
    IsSkewPairing (symplecticPlane R) := by
  intro x y
  simp only [symplecticPlane_pairing_apply]
  ring

/-- The split hyperbolic plane `hyperbolicPlane R` is symmetric. -/
theorem isSymmetricPairing_hyperbolicPlane (R : Type*) [CommRing R] :
    IsSymmetricPairing (hyperbolicPlane R) := by
  intro x y
  simp only [hyperbolicPlane_pairing_apply]
  ring

/-- Concrete producer 1 for `IsSymmetricPairing`: the integral rank-`2` dot lattice. -/
theorem isSymmetricPairing_dotLattice_two_int :
    IsSymmetricPairing (dotLattice 2 ℤ) :=
  isSymmetricPairing_dotLattice 2 ℤ

/-- Concrete producer 2 for `IsSymmetricPairing`: the integral split hyperbolic plane. -/
theorem isSymmetricPairing_hyperbolicPlane_int :
    IsSymmetricPairing (hyperbolicPlane ℤ) :=
  isSymmetricPairing_hyperbolicPlane ℤ

/-- Concrete producer 1 for `IsSkewPairing`: the integral symplectic plane. -/
theorem isSkewPairing_symplecticPlane_int :
    IsSkewPairing (symplecticPlane ℤ) :=
  isSkewPairing_symplecticPlane ℤ

/-- Concrete producer 2 for `IsSkewPairing`: the genus-`2` integral symplectic lattice. -/
theorem isSkewPairing_genusTwoSymplectic_int :
    IsSkewPairing (orthSumLattice (symplecticPlane ℤ) (symplecticPlane ℤ)) :=
  (isSkewPairing_symplecticPlane ℤ).orthSum (isSkewPairing_symplecticPlane ℤ)

/-- Concrete producer 1 for `IsReflexivePairing`: the integral rank-`2` dot lattice. -/
theorem isReflexivePairing_dotLattice_two_int :
    IsReflexivePairing (dotLattice 2 ℤ) :=
  isSymmetricPairing_dotLattice_two_int.isReflexivePairing

/-- Concrete producer 2 for `IsReflexivePairing`: the integral symplectic plane. -/
theorem isReflexivePairing_symplecticPlane_int :
    IsReflexivePairing (symplecticPlane ℤ) :=
  isSkewPairing_symplecticPlane_int.isReflexivePairing

/-! ### Part 3: Unimodular Ideal Divisibility and Principal Ideal Scaling -/

section UnimodularDivisibility

variable {R L : Type*} [CommRing R] [AddCommGroup L] [Module R L]

/-- Pairing any element of `I • ⊤` on the left with any `z : L` produces a value in `I`. -/
theorem pairing_mem_ideal_of_mem_smul_top (P : UnimodularPairedLattice R L) (I : Ideal R)
    {x : L} (hx : x ∈ I • (⊤ : Submodule R L)) (z : L) :
    P.pairing x z ∈ I := by
  refine Submodule.smul_induction_on hx ?_ ?_
  · intro r hr v _
    rw [map_smul, LinearMap.smul_apply, smul_eq_mul]
    exact Ideal.mul_mem_right (P.pairing v z) I hr
  · intro v₁ v₂ hv₁ hv₂
    rw [map_add, LinearMap.add_apply]
    exact Ideal.add_mem I hv₁ hv₂

/-- **Unimodular basis divisibility criterion**: if `b` is a finite `R`-basis of `L` and
`P.pairing x (b i) ∈ I` for every `i`, then `x ∈ I • (⊤ : Submodule R L)`. -/
theorem mem_ideal_smul_top_of_pairing_basis_mem (P : UnimodularPairedLattice R L) (I : Ideal R)
    {ι : Type*} [Finite ι] (b : Module.Basis ι R L) {x : L}
    (hb : ∀ i : ι, P.pairing x (b i) ∈ I) :
    x ∈ I • (⊤ : Submodule R L) := by
  cases nonempty_fintype ι
  have hf : P.toDualEquiv x = ∑ i : ι, P.pairing x (b i) • b.coord i := by
    conv_lhs => rw [← b.sum_dual_apply_smul_coord (P.toDualEquiv x)]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [P.toDualEquiv_apply]
  have hx : x = ∑ i : ι, P.pairing x (b i) • P.toDualEquiv.symm (b.coord i) := by
    calc
      x = P.toDualEquiv.symm (P.toDualEquiv x) := (P.toDualEquiv.symm_apply_apply x).symm
      _ = P.toDualEquiv.symm (∑ i : ι, P.pairing x (b i) • b.coord i) := by rw [hf]
      _ = ∑ i : ι, P.pairing x (b i) • P.toDualEquiv.symm (b.coord i) := by
        rw [map_sum]
        exact Finset.sum_congr rfl fun i _ ↦ map_smul P.toDualEquiv.symm _ _
  rw [hx]
  exact Submodule.sum_mem (I • (⊤ : Submodule R L)) fun i _ ↦
    Submodule.smul_mem_smul (hb i) Submodule.mem_top

/-- **Coordinate-free unimodular ideal divisibility equivalence**: on a finitely generated free
unimodular paired lattice `L`, `x ∈ I • ⊤` if and only if `P.pairing x z ∈ I` for all `z : L`. -/
theorem mem_ideal_smul_top_iff_forall_pairing_mem [Module.Free R L] [Module.Finite R L]
    (P : UnimodularPairedLattice R L) (I : Ideal R) (x : L) :
    x ∈ I • (⊤ : Submodule R L) ↔ ∀ z : L, P.pairing x z ∈ I := by
  refine ⟨fun hx z ↦ pairing_mem_ideal_of_mem_smul_top P I hx z, fun hz ↦ ?_⟩
  let b := Module.Free.chooseBasis R L
  exact mem_ideal_smul_top_of_pairing_basis_mem P I b fun i ↦ hz (b i)

/-- Explicit description of `(Ideal.span {ϖ}) • N`: an element belongs to `(Ideal.span {ϖ}) • N`
if and only if it is of the form `ϖ • n` for some `n ∈ N`. -/
theorem mem_span_singleton_smul_iff (ϖ : R) (N : Submodule R L) (x : L) :
    x ∈ Ideal.span ({ϖ} : Set R) • N ↔ ∃ n ∈ N, ϖ • n = x := by
  constructor
  · intro hx
    refine Submodule.smul_induction_on hx ?_ ?_
    · intro r hr n hn
      rw [Ideal.mem_span_singleton] at hr
      rcases hr with ⟨c, rfl⟩
      exact ⟨c • n, N.smul_mem c hn, by rw [smul_smul, mul_comm]⟩
    · rintro x₁ x₂ ⟨n₁, hn₁, rfl⟩ ⟨n₂, hn₂, rfl⟩
      exact ⟨n₁ + n₂, N.add_mem hn₁ hn₂, smul_add ϖ n₁ n₂⟩
  · rintro ⟨n, hn, rfl⟩
    exact Submodule.smul_mem_smul (Ideal.mem_span_singleton_self ϖ) hn

end UnimodularDivisibility

/-! ### Part 4: Orthogonal Complements, Ribet Congruence Modules, and Galois Closure -/

section OrthogonalComplementAndCongruence

variable {R L : Type*} [CommRing R] [AddCommGroup L] [Module R L]

/-- The **right orthogonal complement** `orthComp P U` of an `R`-submodule `U : Submodule R L`,
consisting of all `y : L` such that `P.pairing x y = 0` for every `x ∈ U`. -/
def orthComp (P : UnimodularPairedLattice R L) (U : Submodule R L) : Submodule R L where
  carrier := { y : L | ∀ x ∈ U, P.pairing x y = 0 }
  add_mem' := by
    intro y₁ y₂ hy₁ hy₂ x hx
    rw [map_add, hy₁ x hx, hy₂ x hx, add_zero]
  zero_mem' := by
    intro x _
    rw [map_zero]
  smul_mem' := by
    intro r y hy x hx
    rw [map_smul, smul_eq_mul, hy x hx, mul_zero]

/-- Membership in `orthComp P U` is equivalent to vanishing against all elements of `U`. -/
@[scoped simp]
theorem mem_orthComp_iff (P : UnimodularPairedLattice R L) (U : Submodule R L) (y : L) :
    y ∈ orthComp P U ↔ ∀ x ∈ U, P.pairing x y = 0 :=
  Iff.rfl

/-- The orthogonal complement of `⊥` is `⊤`. -/
@[simp]
theorem orthComp_bot (P : UnimodularPairedLattice R L) :
    orthComp P (⊥ : Submodule R L) = ⊤ := by
  ext y
  simp only [mem_orthComp_iff, Submodule.mem_bot, Submodule.mem_top, iff_true]
  intro x hx
  rw [hx, map_zero, LinearMap.zero_apply]

/-- For a reflexive unimodular pairing, the orthogonal complement of `⊤` is `⊥`. -/
theorem orthComp_top (P : UnimodularPairedLattice R L) (hRefl : IsReflexivePairing P) :
    orthComp P (⊤ : Submodule R L) = ⊥ := by
  ext y
  simp only [mem_orthComp_iff, Submodule.mem_top, forall_true_left, Submodule.mem_bot]
  exact ⟨eq_zero_of_forall_pairing_left_eq_zero P hRefl, fun hy x ↦ by rw [hy, map_zero]⟩

/-- `orthComp P` reverses submodule inclusions. -/
theorem orthComp_antitone (P : UnimodularPairedLattice R L) : Antitone (orthComp P) := by
  intro U V hUV y hy
  rw [mem_orthComp_iff] at hy ⊢
  intro x hx
  exact hy x (hUV hx)

/-- `orthComp P` sends suprema of submodules to infima of orthogonal complements. -/
theorem orthComp_sup (P : UnimodularPairedLattice R L) (U V : Submodule R L) :
    orthComp P (U ⊔ V) = orthComp P U ⊓ orthComp P V := by
  ext y
  simp only [mem_orthComp_iff, Submodule.mem_inf]
  refine ⟨fun h ↦ ⟨fun u hu ↦ h u (Submodule.mem_sup_left hu),
    fun v hv ↦ h v (Submodule.mem_sup_right hv)⟩, ?_⟩
  rintro ⟨hU, hV⟩ z hz
  rcases Submodule.mem_sup.mp hz with ⟨u, hu, v, hv, rfl⟩
  rw [map_add, LinearMap.add_apply, hU u hu, hV v hv, add_zero]

/-- For any reflexive unimodular pairing, `U` is contained in its double orthogonal complement. -/
theorem le_orthComp_orthComp (P : UnimodularPairedLattice R L) (hRefl : IsReflexivePairing P)
    (U : Submodule R L) : U ≤ orthComp P (orthComp P U) := by
  intro u hu
  rw [mem_orthComp_iff]
  intro w hw
  rw [mem_orthComp_iff] at hw
  exact hRefl u w (hw u hu)

/-- Triple orthogonal complement reduction `((U⊥)⊥)⊥ = U⊥` for reflexive pairings. -/
theorem orthComp_orthComp_orthComp (P : UnimodularPairedLattice R L)
    (hRefl : IsReflexivePairing P) (U : Submodule R L) :
    orthComp P (orthComp P (orthComp P U)) = orthComp P U :=
  le_antisymm (orthComp_antitone P (le_orthComp_orthComp P hRefl U))
    (le_orthComp_orthComp P hRefl (orthComp P U))

/-- **Double-orthogonal completeness** over an integral domain: if `P` is reflexive, `d ≠ 0`
scales `L` into `U ⊔ orthComp P U`, and `U` is `d`-torsion-saturated (`d • x ∈ U → x ∈ U`), then
`orthComp P (orthComp P U) = U`. -/
theorem orthComp_orthComp_eq_of_smul_mem [IsDomain R] (P : UnimodularPairedLattice R L)
    (hRefl : IsReflexivePairing P) (U : Submodule R L) {d : R} (hd : d ≠ 0)
    (hSpan : ∀ z : L, d • z ∈ U ⊔ orthComp P U)
    (hTors : ∀ x : L, d • x ∈ U → x ∈ U) :
    orthComp P (orthComp P U) = U := by
  refine le_antisymm ?_ (le_orthComp_orthComp P hRefl U)
  intro x hx
  rw [mem_orthComp_iff] at hx
  rcases Submodule.mem_sup.mp (hSpan x) with ⟨u, hu, w, hw, huw⟩
  rw [mem_orthComp_iff] at hw
  have hw_eq : w = d • x - u := eq_sub_of_add_eq' huw
  have hw_orth_W : ∀ w' ∈ orthComp P U, P.pairing w w' = 0 := by
    intro w' hw'
    have hxw' : P.pairing x w' = 0 := hRefl w' x (hx w' hw')
    rw [mem_orthComp_iff] at hw'
    rw [hw_eq, map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul,
      hxw', hw' u hu, mul_zero, sub_zero]
  have hw_zero : w = 0 := by
    apply eq_zero_of_forall_pairing_right_eq_zero P
    intro z
    rcases Submodule.mem_sup.mp (hSpan z) with ⟨u', hu', w', hw', hdz_eq⟩
    have hmul : d * P.pairing w z = 0 := by
      calc
        d * P.pairing w z = P.pairing w (d • z) := by rw [map_smul, smul_eq_mul]
        _ = P.pairing w (u' + w') := by rw [← hdz_eq]
        _ = P.pairing w u' + P.pairing w w' := LinearMap.map_add (P.pairing w) u' w'
        _ = 0 := by rw [hRefl u' w (hw u' hu'), hw_orth_W w' hw', add_zero]
    exact (mul_eq_zero.mp hmul).resolve_left hd
  rw [hw_zero, add_zero] at huw
  exact hTors x (huw ▸ hu)

/-- The **congruence submodule** `U ⊔ orthComp P U` inside `L`. -/
def congruenceSubmodule (P : UnimodularPairedLattice R L) (U : Submodule R L) : Submodule R L :=
  U ⊔ orthComp P U

/-- Definitional unfolding of `congruenceSubmodule P U`. -/
theorem congruenceSubmodule_def (P : UnimodularPairedLattice R L) (U : Submodule R L) :
    congruenceSubmodule P U = U ⊔ orthComp P U :=
  rfl

/-- Membership characterization for `congruenceSubmodule P U`. -/
@[scoped simp]
theorem mem_congruenceSubmodule_iff (P : UnimodularPairedLattice R L) (U : Submodule R L)
    (z : L) :
    z ∈ congruenceSubmodule P U ↔ ∃ u ∈ U, ∃ w ∈ orthComp P U, u + w = z :=
  Submodule.mem_sup

/-- The **Ribet congruence quotient module** `L ⧸ (U ⊔ orthComp P U)` measuring failure of
orthogonal direct-sum decomposition between `U` and `orthComp P U`. -/
abbrev congruenceQuotient (P : UnimodularPairedLattice R L) (U : Submodule R L) : Type _ :=
  L ⧸ congruenceSubmodule P U

end OrthogonalComplementAndCongruence

/-! ### Part 5: Modulo-`I` Saturation and Equivalence with Ihara Reduction Injectivity -/

section ModSaturation

variable {R L : Type*} [CommRing R] [AddCommGroup L] [Module R L]

/-- An `R`-submodule `U : Submodule R L` is **modulo-`I` saturated** if every `u ∈ U` that lies in
`I • (⊤ : Submodule R L)` already belongs to `I • U`. -/
def IsModSaturated (I : Ideal R) (U : Submodule R L) : Prop :=
  ∀ u ∈ U, u ∈ I • (⊤ : Submodule R L) → u ∈ I • U

/-- Definitional unfolding of `IsModSaturated I U`. -/
theorem isModSaturated_def (I : Ideal R) (U : Submodule R L) :
    IsModSaturated I U = (∀ u ∈ U, u ∈ I • (⊤ : Submodule R L) → u ∈ I • U) :=
  rfl

/-- Characterization of `IsModSaturated I U`. -/
@[simp]
theorem isModSaturated_iff (I : Ideal R) (U : Submodule R L) :
    IsModSaturated I U ↔ ∀ u ∈ U, u ∈ I • (⊤ : Submodule R L) → u ∈ I • U :=
  Iff.rfl

/-- Equivalence identifying `I • (⊤ : Submodule R U)` inside `U` with `I • U` inside `L`. -/
theorem coe_mem_ideal_smul_iff (I : Ideal R) (U : Submodule R L) (x : U) :
    x ∈ I • (⊤ : Submodule R U) ↔ (x : L) ∈ I • U := by
  constructor
  · intro hx
    refine Submodule.smul_induction_on hx (fun r hr y _ ↦ Submodule.smul_mem_smul hr y.2) ?_
    intro y₁ y₂ hy₁ hy₂
    rw [Submodule.coe_add]
    exact Submodule.add_mem (I • U) hy₁ hy₂
  · intro hx
    have hsub : ∀ v ∈ I • U, ∃ y : U, (y : L) = v ∧ y ∈ I • (⊤ : Submodule R U) := by
      intro v hv
      refine Submodule.smul_induction_on hv ?_ ?_
      · intro r hr u hu
        exact ⟨r • ⟨u, hu⟩, rfl, Submodule.smul_mem_smul hr Submodule.mem_top⟩
      · rintro v₁ v₂ ⟨y₁, rfl, hy₁⟩ ⟨y₂, rfl, hy₂⟩
        exact ⟨y₁ + y₂, rfl, Submodule.add_mem _ hy₁ hy₂⟩
    rcases hsub (x : L) hx with ⟨y, hy_eq, hy_mem⟩
    rwa [Subtype.ext hy_eq] at hy_mem

/-- Compatibility inclusion `I • (⊤ : Submodule R U) ≤ comap U.subtype (I • ⊤)`. -/
theorem smulTopSubmoduleInclusion (I : Ideal R) (U : Submodule R L) :
    I • (⊤ : Submodule R U) ≤ Submodule.comap U.subtype (I • (⊤ : Submodule R L)) := by
  rw [Submodule.smul_le]
  intro r hr x _
  rw [Submodule.mem_comap, Submodule.subtype_apply, Submodule.coe_smul_of_tower]
  exact Submodule.smul_mem_smul hr Submodule.mem_top

/-- The canonical **modulo-`I` reduction homomorphism** `(U ⧸ I • ⊤) →ₗ[R] (L ⧸ I • ⊤)` sending
`u + I • U` to `u + I • L`. -/
def modReductionMap (I : Ideal R) (U : Submodule R L) :
    (U ⧸ (I • (⊤ : Submodule R U))) →ₗ[R] (L ⧸ (I • (⊤ : Submodule R L))) :=
  Submodule.mapQ (I • (⊤ : Submodule R U)) (I • (⊤ : Submodule R L)) U.subtype
    (smulTopSubmoduleInclusion I U)

/-- Action of `modReductionMap I U` on a quotient class `Submodule.Quotient.mk x`. -/
@[simp]
theorem modReductionMap_mk (I : Ideal R) (U : Submodule R L) (x : U) :
    modReductionMap I U (Submodule.Quotient.mk x) = Submodule.Quotient.mk (x : L) :=
  rfl

/-- **Exact Ihara saturation equivalence**: `IsModSaturated I U` holds if and only if the natural
modulo-`I` reduction map `modReductionMap I U : (U ⧸ I • ⊤) →ₗ[R] (L ⧸ I • ⊤)` is injective. -/
theorem isModSaturated_iff_injective_modReductionMap (I : Ideal R) (U : Submodule R L) :
    IsModSaturated I U ↔ Function.Injective (modReductionMap I U) := by
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
  constructor
  · intro hSat q hq
    induction q using Quotient.inductionOn' with
    | h x =>
      change Submodule.Quotient.mk x = (0 : U ⧸ (I • (⊤ : Submodule R U)))
      rw [Submodule.Quotient.mk_eq_zero, coe_mem_ideal_smul_iff]
      rw [LinearMap.mem_ker] at hq
      change modReductionMap I U (Submodule.Quotient.mk x) = 0 at hq
      rw [modReductionMap_mk, Submodule.Quotient.mk_eq_zero] at hq
      exact hSat (x : L) x.2 hq
  · intro hKer u hu huI
    let x : U := ⟨u, hu⟩
    have hxKer : (Submodule.Quotient.mk x : U ⧸ (I • (⊤ : Submodule R U))) ∈
        LinearMap.ker (modReductionMap I U) := by
      rw [LinearMap.mem_ker, modReductionMap_mk, Submodule.Quotient.mk_eq_zero]
      exact huI
    have hxZero : (Submodule.Quotient.mk x : U ⧸ (I • (⊤ : Submodule R U))) = 0 := hKer _ hxKer
    rwa [Submodule.Quotient.mk_eq_zero, coe_mem_ideal_smul_iff] at hxZero

/-- The zero submodule `⊥` is modulo-`I` saturated for every ideal `I`. -/
theorem isModSaturated_bot (I : Ideal R) : IsModSaturated I (⊥ : Submodule R L) := by
  intro u hu _
  rw [Submodule.mem_bot] at hu
  rw [hu]
  exact Submodule.zero_mem _

/-- The full module `⊤` is modulo-`I` saturated for every ideal `I`. -/
theorem isModSaturated_top (I : Ideal R) : IsModSaturated I (⊤ : Submodule R L) :=
  fun _ _ huI ↦ huI

/-- **Retraction saturation criterion**: if `π : L →ₗ[R] L` maps `L` into `U` and restricts to the
identity on `U`, then `U` is modulo-`I` saturated for every ideal `I : Ideal R`. -/
theorem isModSaturated_of_retraction (I : Ideal R) (U : Submodule R L) (π : L →ₗ[R] L)
    (hRange : ∀ z : L, π z ∈ U) (hId : ∀ u ∈ U, π u = u) :
    IsModSaturated I U := by
  intro u hu huI
  rw [← hId u hu]
  refine Submodule.smul_induction_on huI ?_ ?_
  · intro r hr v _
    rw [map_smul]
    exact Submodule.smul_mem_smul hr (hRange v)
  · intro v₁ v₂ hv₁ hv₂
    rw [map_add]
    exact Submodule.add_mem (I • U) hv₁ hv₂

/-- **Automatic saturation of right orthogonal complements**: over an integral domain `R`, for any
nonzero `ϖ : R` and any submodule `U : Submodule R L`, `orthComp P U` is automatically modulo-`(ϖ)`
saturated in `L`. -/
theorem isModSaturated_orthComp_span_singleton [IsDomain R] (P : UnimodularPairedLattice R L)
    (U : Submodule R L) {ϖ : R} (hϖ : ϖ ≠ 0) :
    IsModSaturated (Ideal.span ({ϖ} : Set R)) (orthComp P U) := by
  intro w hw hwI
  rw [mem_span_singleton_smul_iff] at hwI ⊢
  rcases hwI with ⟨z, _, rfl⟩
  refine ⟨z, ?_, rfl⟩
  rw [mem_orthComp_iff] at hw ⊢
  intro u hu
  have hmul : ϖ * P.pairing u z = 0 := by
    rw [← smul_eq_mul, ← map_smul]
    exact hw u hu
  exact (mul_eq_zero.mp hmul).resolve_left hϖ

end ModSaturation

/-! ### Part 6: Concrete Saturation Producers and Unsaturated Sharpness Witness -/

/-- Lagrangian submodule `ℤ × {0}` inside `symplecticPlane ℤ`. -/
def symplecticLagSubmodule : Submodule ℤ (ℤ × ℤ) :=
  LinearMap.ker (LinearMap.snd ℤ ℤ ℤ)

/-- Membership characterization for `symplecticLagSubmodule`. -/
@[scoped simp]
theorem mem_symplecticLagSubmodule_iff (v : ℤ × ℤ) :
    v ∈ symplecticLagSubmodule ↔ v.2 = 0 :=
  Iff.rfl

/-- The Lagrangian submodule `ℤ × {0}` is equal to its own right orthogonal complement inside
`symplecticPlane ℤ`. -/
theorem orthComp_symplecticLagSubmodule :
    orthComp (symplecticPlane ℤ) symplecticLagSubmodule = symplecticLagSubmodule := by
  ext v
  rw [mem_orthComp_iff, mem_symplecticLagSubmodule_iff]
  constructor
  · intro hv
    have hv₁ := hv (1, 0) (by simp)
    simp only [symplecticPlane_pairing_apply, one_mul, zero_mul, sub_zero] at hv₁
    exact hv₁
  · intro hv₂ u hu
    rw [mem_symplecticLagSubmodule_iff] at hu
    simp [symplecticPlane_pairing_apply, hu, hv₂]

/-- Concrete producer 1 for `IsModSaturated`: `symplecticLagSubmodule` is modulo-`(5)` saturated in
`ℤ × ℤ`. -/
theorem isModSaturated_symplecticLagSubmodule :
    IsModSaturated (Ideal.span ({(5 : ℤ)} : Set ℤ)) symplecticLagSubmodule := by
  refine isModSaturated_of_retraction (Ideal.span ({(5 : ℤ)} : Set ℤ)) symplecticLagSubmodule
    ((LinearMap.inl ℤ ℤ ℤ).comp (LinearMap.fst ℤ ℤ ℤ)) (fun z ↦ by simp) ?_
  intro u hu
  rw [mem_symplecticLagSubmodule_iff] at hu
  ext
  · simp
  · simp [hu]

/-- First-coordinate line `ℤ × {0}` inside `hyperbolicPlane ℤ` viewed via `LinearMap.inl`. -/
def firstCoordSubmodule : Submodule ℤ (ℤ × ℤ) :=
  LinearMap.range (LinearMap.inl ℤ ℤ ℤ)

/-- Concrete producer 2 for `IsModSaturated`: `firstCoordSubmodule` is modulo-`(7)` saturated in
`ℤ × ℤ`. -/
theorem isModSaturated_firstCoordSubmodule :
    IsModSaturated (Ideal.span ({(7 : ℤ)} : Set ℤ)) firstCoordSubmodule := by
  refine isModSaturated_of_retraction (Ideal.span ({(7 : ℤ)} : Set ℤ)) firstCoordSubmodule
    ((LinearMap.inl ℤ ℤ ℤ).comp (LinearMap.fst ℤ ℤ ℤ))
    (fun z ↦ ⟨z.1, rfl⟩) ?_
  rintro u ⟨x, rfl⟩
  rfl

/-- Index-`5` submodule `5ℤ` inside `ℤ`. -/
def fiveSpanSubmodule : Submodule ℤ ℤ :=
  Ideal.span ({(5 : ℤ)} : Set ℤ)

/-- Concrete sharpness witness: `5ℤ ≤ ℤ` is NOT modulo-`(5)` saturated in `ℤ`, so its modulo-`(5)`
reduction homomorphism `5ℤ / 25ℤ → ℤ / 5ℤ` fails to be injective. -/
theorem not_isModSaturated_fiveSpan :
    ¬ IsModSaturated (Ideal.span ({(5 : ℤ)} : Set ℤ)) fiveSpanSubmodule := by
  intro hSat
  have h5_mem : (5 : ℤ) ∈ fiveSpanSubmodule := Ideal.mem_span_singleton_self 5
  have h5_top : (5 : ℤ) ∈ Ideal.span ({(5 : ℤ)} : Set ℤ) • (⊤ : Submodule ℤ ℤ) :=
    (mem_span_singleton_smul_iff 5 (⊤ : Submodule ℤ ℤ) 5).mpr ⟨1, Submodule.mem_top, by ring⟩
  rcases (mem_span_singleton_smul_iff 5 fiveSpanSubmodule 5).mp (hSat 5 h5_mem h5_top) with
    ⟨n, hn, hn_eq⟩
  rcases Ideal.mem_span_singleton.mp hn with ⟨k, rfl⟩
  change 5 * (5 * k) = 5 at hn_eq
  omega

end NumberTheory.GaloisRepresentations.UnimodularHeckePairing
