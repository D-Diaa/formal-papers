module

public import Mathlib.Algebra.MonoidAlgebra.NoZeroDivisors
public import Mathlib.LinearAlgebra.LinearIndependent.Basic
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.LinearAlgebra.Matrix.Hermitian
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.NumberTheory.Zsqrtd.GaussianInt
public import Mathlib.RingTheory.MvPowerSeries.NoZeroDivisors
public import Mathlib.RingTheory.MvPowerSeries.Rename

/-!
# Smooth Integral Toroidal Cusp Charts and Polyhedral Cone Decompositions on PEL Varieties

This module develops the algebraic and combinatorial theory of cusp bilinear lattices, discrete
arithmetic stabilizer actions, smooth unimodular rational polyhedral cone decompositions, twisted
monoid algebras, and formal toroidal cusp completions underlying smooth integral toroidal
compactifications of PEL-type Shimura varieties of type A and type C, following K.-W. Lan (2013),
Chapter 6, and G. Faltings and C.-L. Chai (1990), Chapter V, Sections 1--2. All results are proved
unconditionally under standard Lean axioms.

## Mathematical overview

1. **General-rank PEL cusp Hermitian and symmetric lattices (`PelCuspLattice`, `cuspPairing`)**:
   Over an arbitrary commutative ring `R` with involution (`[CommRing R] [StarRing R]`) and trace
   homomorphism `traceHom : R →+ ℤ`, a rank-`n` cusp lattice pairs conjugate-symmetric cocharacter
   forms `y : Matrix (Fin n) (Fin n) R` (`y.IsHermitian`) with dual character forms
   `h : Matrix (Fin n) (Fin n) R` via `cuspPairing L y h = L.traceHom (Matrix.trace (yᴴ * h))`.
   When `R = ℤ` with trivial involution (`n ≥ 2`), this recovers the Siegel symmetric matrix
   lattice `Sym_n(ℤ)` and its half-integral dual, whereas when `R = GaussianInt` (`ℤ[i]`, `n ≥ 2`),
   this recovers the unitary Hermitian cusp lattice `Herm_n(ℤ[i])`.
2. **Discrete arithmetic stabilizer action (`stabilizerAct`, `dualStabilizerAct`)**:
   The arithmetic Levi stabilizer `GL (Fin n) R` acts on cocharacter forms by
   `γ · y = γ y γᴴ` and on dual characters by the contragredient action
   `γ ·* h = (γ⁻¹)ᴴ h γ⁻¹`, preserving Hermitian symmetry, rank-one positive semidefinite rays
   `rankOneRay v = v vᴴ`, and the canonical trace pairing identically.
3. **Smooth unimodular rational polyhedral cone charts (`ToroidalConeChart`, `ToroidalConeFan`)**:
   A unimodular cone chart of rank `r` consists of Hermitian ray generators `ray : Fin r → ...`
   and Kronecker-dual characters `dualBase : Fin r → ...`, yielding `ℤ`-linear independence,
   sublattice saturation, orthogonal splitting `S_Φ^∨ = ℤ^r ⊕ σ^⊥`, face sub-charts
   `faceChart C emb`, and `GL (Fin n) R`-equivariant cone fans `ToroidalConeFan`.
4. **Twisted monoid algebras and formal toroidal completions (`coneFormalHom`,
   `faceSpecialization`, `boundaryDivisorMonomial`)**:
   The cone-dual polynomial/monoid algebra `MvPolynomial (Fin r) A` embeds faithfully as a subring
   into the formal toroidal cusp chart `MvPowerSeries (Fin r) A`, normal-crossings boundary
   parameters form non-zero-divisors over integral domains, and face embeddings induce surjective
   boundary-stratum specialization homomorphisms `MvPowerSeries.killCompl`.
5. **General-rank ground realizations and sharpness counterexamples**:
   Explicit closed rank-`2` and rank-`3` Siegel (`ℤ`) and unitary (`ℤ[i]`) lattices, Voronoi and
   Hermitian unimodular cones, `2`-cone equivariant fans, an index-`2` primitive positive
   semidefinite cone in genus `2` admitting no integral dual basis, and a boundary-positive
   indefinite character failing ambient cone-dual positivity.

## Main declarations

- `NumberTheory.ShimuraVarieties.PelCuspLattice`, `NumberTheory.ShimuraVarieties.cuspPairing`,
  `NumberTheory.ShimuraVarieties.rankOneRay`, `NumberTheory.ShimuraVarieties.stabilizerAct`,
  `NumberTheory.ShimuraVarieties.dualStabilizerAct`,
  `NumberTheory.ShimuraVarieties.cuspPairing_stabilizerAct_dualStabilizerAct`.
- `NumberTheory.ShimuraVarieties.ToroidalConeChart`,
  `NumberTheory.ShimuraVarieties.IsUnimodularChart`, `NumberTheory.ShimuraVarieties.coneCoord`,
  `NumberTheory.ShimuraVarieties.InDualCone`, `NumberTheory.ShimuraVarieties.InInteriorCone`,
  `NumberTheory.ShimuraVarieties.orthogComplProj`, `NumberTheory.ShimuraVarieties.faceChart`,
  `NumberTheory.ShimuraVarieties.ToroidalConeFan`,
  `NumberTheory.ShimuraVarieties.IsEquivariantFan`.
- `NumberTheory.ShimuraVarieties.coneExponent`, `NumberTheory.ShimuraVarieties.coneFormalHom`,
  `NumberTheory.ShimuraVarieties.boundaryDivisorMonomial`,
  `NumberTheory.ShimuraVarieties.faceSpecialization`.
- `NumberTheory.ShimuraVarieties.siegelTwoLattice`,
  `NumberTheory.ShimuraVarieties.siegelThreeLattice`,
  `NumberTheory.ShimuraVarieties.unitaryTwoLattice`,
  `NumberTheory.ShimuraVarieties.unitaryThreeLattice`,
  `NumberTheory.ShimuraVarieties.siegelTwoCone`, `NumberTheory.ShimuraVarieties.siegelFlipCone`,
  `NumberTheory.ShimuraVarieties.siegelThreeCone`, `NumberTheory.ShimuraVarieties.unitaryTwoCone`,
  `NumberTheory.ShimuraVarieties.siegelTwoFan`, `NumberTheory.ShimuraVarieties.siegelThreeFan`,
  `NumberTheory.ShimuraVarieties.unitaryTwoFan`.
- `NumberTheory.ShimuraVarieties.not_isUnimodular_singularTwoRays`,
  `NumberTheory.ShimuraVarieties.not_inDualCone_indefiniteBoundaryMatrix`.
-/

@[expose] public section

open scoped Matrix

namespace NumberTheory.ShimuraVarieties

universe u v

/-! ### 1. General-Rank PEL Cusp Bilinear Lattices and Rank-One Positive Rays -/

/-- A rank-`n` PEL cusp trace lattice over a ring `R`, consisting of an additive trace map
`traceHom : R →+ ℤ` and an ambient polarization Gram matrix `gram : Matrix (Fin n) (Fin n) R`. -/
structure PelCuspLattice (R : Type u) [AddCommMonoid R] (n : ℕ) where
  /-- Additive trace functional from the coefficient ring `R` to `ℤ`. -/
  traceHom : R →+ ℤ
  /-- Ambient rank-`n` polarization Gram weight matrix over `R`. -/
  gram : Matrix (Fin n) (Fin n) R

/-- Predicate asserting that `L.traceHom` is invariant under the ring involution `star` on `R`. -/
def IsStarTrace {R : Type u} [AddCommMonoid R] [StarAddMonoid R] {n : ℕ}
    (L : PelCuspLattice R n) : Prop :=
  ∀ r : R, L.traceHom (star r) = L.traceHom r

/-- Predicate asserting that `L.traceHom` is nonnegative on norm squares `r * star r` and strictly
positive at `1`. -/
def IsPositiveTrace {R : Type u} [Semiring R] [StarRing R] {n : ℕ}
    (L : PelCuspLattice R n) : Prop :=
  0 < L.traceHom 1 ∧ ∀ r : R, 0 ≤ L.traceHom (r * star r)

/-- Canonical `ℤ`-bilinear cusp pairing `⟨y, h⟩_Φ = tr_R (Tr (yᴴ * h))` between cocharacter
matrices `y` and dual character matrices `h` of rank `n` over `R`. -/
def cuspPairing {R : Type u} [Semiring R] [StarRing R] {n : ℕ}
    (L : PelCuspLattice R n) (y h : Matrix (Fin n) (Fin n) R) : ℤ :=
  L.traceHom (Matrix.trace (y.conjTranspose * h))

/-- Polarization-twisted cusp pairing `⟨y, gram * h⟩_Φ` incorporating `L.gram`. -/
def gramTwistedPairing {R : Type u} [Semiring R] [StarRing R] {n : ℕ}
    (L : PelCuspLattice R n) (y h : Matrix (Fin n) (Fin n) R) : ℤ :=
  cuspPairing L y (L.gram * h)

/-- Definitional unfolding of `cuspPairing`. -/
theorem cuspPairing_def {R : Type u} [Semiring R] [StarRing R] {n : ℕ}
    (L : PelCuspLattice R n) (y h : Matrix (Fin n) (Fin n) R) :
    cuspPairing L y h = L.traceHom (Matrix.trace (y.conjTranspose * h)) := rfl

/-- Definitional unfolding of `gramTwistedPairing`. -/
theorem gramTwistedPairing_def {R : Type u} [Semiring R] [StarRing R] {n : ℕ}
    (L : PelCuspLattice R n) (y h : Matrix (Fin n) (Fin n) R) :
    gramTwistedPairing L y h = cuspPairing L y (L.gram * h) := rfl

/-- When `L.gram = 1`, `gramTwistedPairing` agrees identically with `cuspPairing`. -/
theorem gramTwistedPairing_eq_cuspPairing {R : Type u} [Semiring R] [StarRing R] {n : ℕ}
    (L : PelCuspLattice R n) (hgram : L.gram = 1) (y h : Matrix (Fin n) (Fin n) R) :
    gramTwistedPairing L y h = cuspPairing L y h := by
  rw [gramTwistedPairing_def, hgram, one_mul]

/-- `cuspPairing` vanishes when the left argument is `0`. -/
@[scoped simp]
theorem cuspPairing_zero_left {R : Type u} [Semiring R] [StarRing R] {n : ℕ}
    (L : PelCuspLattice R n) (h : Matrix (Fin n) (Fin n) R) :
    cuspPairing L 0 h = 0 := by simp [cuspPairing]

/-- `cuspPairing` vanishes when the right argument is `0`. -/
@[scoped simp]
theorem cuspPairing_zero_right {R : Type u} [Semiring R] [StarRing R] {n : ℕ}
    (L : PelCuspLattice R n) (y : Matrix (Fin n) (Fin n) R) :
    cuspPairing L y 0 = 0 := by simp [cuspPairing]

/-- Additivity of `cuspPairing` in the left argument. -/
theorem cuspPairing_add_left {R : Type u} [Semiring R] [StarRing R] {n : ℕ}
    (L : PelCuspLattice R n) (y₁ y₂ h : Matrix (Fin n) (Fin n) R) :
    cuspPairing L (y₁ + y₂) h = cuspPairing L y₁ h + cuspPairing L y₂ h := by
  simp [cuspPairing_def, Matrix.conjTranspose_add, add_mul, Matrix.trace_add]

/-- Additivity of `cuspPairing` in the right argument. -/
theorem cuspPairing_add_right {R : Type u} [Semiring R] [StarRing R] {n : ℕ}
    (L : PelCuspLattice R n) (y h₁ h₂ : Matrix (Fin n) (Fin n) R) :
    cuspPairing L y (h₁ + h₂) = cuspPairing L y h₁ + cuspPairing L y h₂ := by
  simp [cuspPairing_def, mul_add, Matrix.trace_add]

/-- Negation in the left argument of `cuspPairing`. -/
@[scoped simp]
theorem cuspPairing_neg_left {R : Type u} [Ring R] [StarRing R] {n : ℕ}
    (L : PelCuspLattice R n) (y h : Matrix (Fin n) (Fin n) R) :
    cuspPairing L (-y) h = -cuspPairing L y h := by
  simp [cuspPairing_def, Matrix.conjTranspose_neg, neg_mul, Matrix.trace_neg]

/-- Negation in the right argument of `cuspPairing`. -/
@[scoped simp]
theorem cuspPairing_neg_right {R : Type u} [Ring R] [StarRing R] {n : ℕ}
    (L : PelCuspLattice R n) (y h : Matrix (Fin n) (Fin n) R) :
    cuspPairing L y (-h) = -cuspPairing L y h := by
  simp [cuspPairing_def, mul_neg, Matrix.trace_neg]

/-- Subtraction in the left argument of `cuspPairing`. -/
theorem cuspPairing_sub_left {R : Type u} [Ring R] [StarRing R] {n : ℕ}
    (L : PelCuspLattice R n) (y₁ y₂ h : Matrix (Fin n) (Fin n) R) :
    cuspPairing L (y₁ - y₂) h = cuspPairing L y₁ h - cuspPairing L y₂ h := by
  rw [sub_eq_add_neg, cuspPairing_add_left, cuspPairing_neg_left, sub_eq_add_neg]

/-- Subtraction in the right argument of `cuspPairing`. -/
theorem cuspPairing_sub_right {R : Type u} [Ring R] [StarRing R] {n : ℕ}
    (L : PelCuspLattice R n) (y h₁ h₂ : Matrix (Fin n) (Fin n) R) :
    cuspPairing L y (h₁ - h₂) = cuspPairing L y h₁ - cuspPairing L y h₂ := by
  rw [sub_eq_add_neg, cuspPairing_add_right, cuspPairing_neg_right, sub_eq_add_neg]

/-- `ℤ`-linearity of `cuspPairing` in the left argument. -/
theorem cuspPairing_zsmul_left {R : Type u} [Ring R] [StarRing R] {n : ℕ}
    (L : PelCuspLattice R n) (m : ℤ) (y h : Matrix (Fin n) (Fin n) R) :
    cuspPairing L (m • y) h = m * cuspPairing L y h := by
  have hct : (m • y).conjTranspose = m • y.conjTranspose := by
    apply Matrix.ext
    intro i j
    change star (m • y j i) = m • star (y j i)
    exact map_zsmul (starAddEquiv : R ≃+ R) m (y j i)
  rw [cuspPairing_def, hct, smul_mul_assoc, Matrix.trace_smul, map_zsmul, smul_eq_mul]
  rfl

/-- `ℤ`-linearity of `cuspPairing` in the right argument. -/
theorem cuspPairing_zsmul_right {R : Type u} [Ring R] [StarRing R] {n : ℕ}
    (L : PelCuspLattice R n) (m : ℤ) (y h : Matrix (Fin n) (Fin n) R) :
    cuspPairing L y (m • h) = m * cuspPairing L y h := by
  rw [cuspPairing_def, mul_smul_comm, Matrix.trace_smul, map_zsmul, smul_eq_mul]
  rfl

/-- Finite-sum linearity of `cuspPairing` in the left argument. -/
theorem cuspPairing_sum_left {R : Type u} [Semiring R] [StarRing R] {n : ℕ} {ι : Type*}
    (L : PelCuspLattice R n) (s : Finset ι) (f : ι → Matrix (Fin n) (Fin n) R)
    (h : Matrix (Fin n) (Fin n) R) :
    cuspPairing L (∑ i ∈ s, f i) h = ∑ i ∈ s, cuspPairing L (f i) h := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, cuspPairing_add_left, ih, Finset.sum_insert ha]

/-- Finite-sum linearity of `cuspPairing` in the right argument. -/
theorem cuspPairing_sum_right {R : Type u} [Semiring R] [StarRing R] {n : ℕ} {ι : Type*}
    (L : PelCuspLattice R n) (y : Matrix (Fin n) (Fin n) R) (s : Finset ι)
    (f : ι → Matrix (Fin n) (Fin n) R) :
    cuspPairing L y (∑ i ∈ s, f i) = ∑ i ∈ s, cuspPairing L y (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, cuspPairing_add_right, ih, Finset.sum_insert ha]

/-- Under `IsStarTrace`, pairing with `hᴴ` on a Hermitian left argument `y` agrees with
pairing with `h` (reflecting the Faltings--Chai quotient `Mat_n(R) / Skew_n(R)`). -/
theorem cuspPairing_conjTranspose_right {R : Type u} [CommSemiring R] [StarRing R] {n : ℕ}
    {L : PelCuspLattice R n} (htr : IsStarTrace L)
    {y : Matrix (Fin n) (Fin n) R} (hy : y.IsHermitian) (h : Matrix (Fin n) (Fin n) R) :
    cuspPairing L y h.conjTranspose = cuspPairing L y h := by
  rw [cuspPairing_def, cuspPairing_def, hy.eq]
  have hmat : y * h.conjTranspose = (h * y).conjTranspose := by
    rw [Matrix.conjTranspose_mul, hy.eq]
  rw [hmat, Matrix.trace_conjTranspose, htr, Matrix.trace_mul_comm]

/-- Symmetry `cuspPairing L y h = cuspPairing L h y` when `L.traceHom` is `star`-invariant and `h`
is Hermitian. -/
theorem cuspPairing_symm_of_isHermitian {R : Type u} [CommSemiring R] [StarRing R] {n : ℕ}
    {L : PelCuspLattice R n} (htr : IsStarTrace L)
    (y : Matrix (Fin n) (Fin n) R) {h : Matrix (Fin n) (Fin n) R} (hh : h.IsHermitian) :
    cuspPairing L y h = cuspPairing L h y := by
  calc
    cuspPairing L y h = L.traceHom (Matrix.trace (y.conjTranspose * h.conjTranspose)) := by
      rw [cuspPairing_def, hh.eq]
    _ = L.traceHom (Matrix.trace (h * y).conjTranspose) := by
      rw [Matrix.conjTranspose_mul]
    _ = L.traceHom (star (Matrix.trace (h * y))) := by
      rw [Matrix.trace_conjTranspose]
    _ = L.traceHom (Matrix.trace (h * y)) := htr _
    _ = cuspPairing L h y := by
      rw [cuspPairing_def, hh.eq]

/-- Rank-one Hermitian ray `v vᴴ` associated to a vector `v : Fin n → R`, generating extremal rays
of the positive semidefinite cone `P_Φ` in Faltings--Chai and Lan. -/
def rankOneRay {R : Type u} [Semiring R] [StarRing R] {n : ℕ}
    (v : Fin n → R) : Matrix (Fin n) (Fin n) R :=
  Matrix.of fun i j ↦ v i * star (v j)

/-- Entrywise formula for `rankOneRay`. -/
@[scoped simp]
theorem rankOneRay_apply {R : Type u} [Semiring R] [StarRing R] {n : ℕ}
    (v : Fin n → R) (i j : Fin n) :
    rankOneRay v i j = v i * star (v j) :=
  rfl

/-- Every `rankOneRay v` is a Hermitian matrix (`(v vᴴ)ᴴ = v vᴴ`). -/
theorem isHermitian_rankOneRay {R : Type u} [Semiring R] [StarRing R] {n : ℕ}
    (v : Fin n → R) : (rankOneRay v).IsHermitian := by
  apply Matrix.ext
  intro i j
  simp [Matrix.conjTranspose_apply, star_mul]

/-- Pairing a rank-one ray `v vᴴ` against `h` evaluates the Hermitian quadratic form
`∑ i, ∑ j, star (v i) * h i j * v j`. -/
theorem cuspPairing_rankOneRay {R : Type u} [CommSemiring R] [StarRing R] {n : ℕ}
    (L : PelCuspLattice R n) (v : Fin n → R) (h : Matrix (Fin n) (Fin n) R) :
    cuspPairing L (rankOneRay v) h =
      L.traceHom (∑ i : Fin n, ∑ j : Fin n, star (v i) * h i j * v j) := by
  rw [cuspPairing_def, (isHermitian_rankOneRay v).eq]
  congr 1
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, rankOneRay_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- Self-duality positivity on rank-one rays: under `IsPositiveTrace L`, the cusp pairing of any
two rank-one Hermitian rays `rankOneRay v` and `rankOneRay w` is nonnegative. -/
theorem cuspPairing_rankOneRay_nonneg {R : Type u} [CommSemiring R] [StarRing R] {n : ℕ}
    {L : PelCuspLattice R n} (hpos : IsPositiveTrace L) (v w : Fin n → R) :
    0 ≤ cuspPairing L (rankOneRay v) (rankOneRay w) := by
  rw [cuspPairing_rankOneRay]
  have hnorm :
      (∑ i : Fin n, ∑ j : Fin n, star (v i) * rankOneRay w i j * v j) =
        (∑ i : Fin n, star (v i) * w i) * star (∑ j : Fin n, star (v j) * w j) := by
    simp only [rankOneRay_apply, star_sum, star_mul, star_star, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  rw [hnorm]
  exact hpos.2 (∑ i : Fin n, star (v i) * w i)

/-! ### 2. Arithmetic Stabilizer `GL (Fin n) R` Action and Contragredient Pairing Invariance -/

/-- Primal arithmetic cusp stabilizer action `γ · y = γ * y * γᴴ` of `GL (Fin n) R` on the
cocharacter space `Matrix (Fin n) (Fin n) R` (Lan 2013, Proposition 6.2.4.7). -/
def stabilizerAct {R : Type u} [CommRing R] [StarRing R] {n : ℕ}
    (γ : Matrix.GeneralLinearGroup (Fin n) R)
    (y : Matrix (Fin n) (Fin n) R) : Matrix (Fin n) (Fin n) R :=
  γ.val * y * γ.val.conjTranspose

/-- Contragredient arithmetic stabilizer action `γ ·* h = (γ⁻¹)ᴴ * h * γ⁻¹` on the dual character
lattice `Matrix (Fin n) (Fin n) R`, corresponding to `q^h ↦ q^{γ^* h}`. -/
def dualStabilizerAct {R : Type u} [CommRing R] [StarRing R] {n : ℕ}
    (γ : Matrix.GeneralLinearGroup (Fin n) R)
    (h : Matrix (Fin n) (Fin n) R) : Matrix (Fin n) (Fin n) R :=
  (↑γ⁻¹ : Matrix (Fin n) (Fin n) R).conjTranspose * h * (↑γ⁻¹ : Matrix (Fin n) (Fin n) R)

/-- Identity law for `stabilizerAct`. -/
@[scoped simp]
theorem stabilizerAct_one {R : Type u} [CommRing R] [StarRing R] {n : ℕ}
    (y : Matrix (Fin n) (Fin n) R) :
    stabilizerAct 1 y = y := by simp [stabilizerAct]

/-- Composition law for the left action `stabilizerAct`. -/
theorem stabilizerAct_mul {R : Type u} [CommRing R] [StarRing R] {n : ℕ}
    (γ₁ γ₂ : Matrix.GeneralLinearGroup (Fin n) R) (y : Matrix (Fin n) (Fin n) R) :
    stabilizerAct (γ₁ * γ₂) y = stabilizerAct γ₁ (stabilizerAct γ₂ y) := by
  simp only [stabilizerAct, Units.val_mul, Matrix.conjTranspose_mul, Matrix.mul_assoc]

/-- Additivity of `stabilizerAct` in the matrix argument. -/
theorem stabilizerAct_add {R : Type u} [CommRing R] [StarRing R] {n : ℕ}
    (γ : Matrix.GeneralLinearGroup (Fin n) R) (y₁ y₂ : Matrix (Fin n) (Fin n) R) :
    stabilizerAct γ (y₁ + y₂) = stabilizerAct γ y₁ + stabilizerAct γ y₂ := by
  simp only [stabilizerAct, mul_add, add_mul]

/-- `stabilizerAct` preserves `0`. -/
@[scoped simp]
theorem stabilizerAct_zero {R : Type u} [CommRing R] [StarRing R] {n : ℕ}
    (γ : Matrix.GeneralLinearGroup (Fin n) R) :
    stabilizerAct γ 0 = 0 := by simp [stabilizerAct]

/-- `stabilizerAct` preserves Hermitian matrices. -/
theorem isHermitian_stabilizerAct {R : Type u} [CommRing R] [StarRing R] {n : ℕ}
    (γ : Matrix.GeneralLinearGroup (Fin n) R) {y : Matrix (Fin n) (Fin n) R}
    (hy : y.IsHermitian) : (stabilizerAct γ y).IsHermitian := by
  rw [Matrix.IsHermitian, stabilizerAct, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose, hy.eq, Matrix.mul_assoc]

/-- `stabilizerAct` acts on rank-one positive rays by `γ · (v vᴴ) = (γ v)(γ v)ᴴ`. -/
theorem stabilizerAct_rankOneRay {R : Type u} [CommRing R] [StarRing R] {n : ℕ}
    (γ : Matrix.GeneralLinearGroup (Fin n) R) (v : Fin n → R) :
    stabilizerAct γ (rankOneRay v) = rankOneRay (γ.val.mulVec v) := by
  apply Matrix.ext
  intro i j
  simp only [stabilizerAct, Matrix.mul_apply, rankOneRay_apply, Matrix.conjTranspose_apply,
    Matrix.mulVec, dotProduct, Finset.sum_mul, Finset.mul_sum, star_sum, star_mul]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  ring

/-- Identity law for `dualStabilizerAct`. -/
@[scoped simp]
theorem dualStabilizerAct_one {R : Type u} [CommRing R] [StarRing R] {n : ℕ}
    (h : Matrix (Fin n) (Fin n) R) :
    dualStabilizerAct 1 h = h := by simp [dualStabilizerAct]

/-- Composition law for the contragredient left action `dualStabilizerAct`. -/
theorem dualStabilizerAct_mul {R : Type u} [CommRing R] [StarRing R] {n : ℕ}
    (γ₁ γ₂ : Matrix.GeneralLinearGroup (Fin n) R) (h : Matrix (Fin n) (Fin n) R) :
    dualStabilizerAct (γ₁ * γ₂) h = dualStabilizerAct γ₁ (dualStabilizerAct γ₂ h) := by
  simp only [dualStabilizerAct, mul_inv_rev, Units.val_mul, Matrix.conjTranspose_mul,
    Matrix.mul_assoc]

/-- Additivity of `dualStabilizerAct` in the character argument. -/
theorem dualStabilizerAct_add {R : Type u} [CommRing R] [StarRing R] {n : ℕ}
    (γ : Matrix.GeneralLinearGroup (Fin n) R) (h₁ h₂ : Matrix (Fin n) (Fin n) R) :
    dualStabilizerAct γ (h₁ + h₂) = dualStabilizerAct γ h₁ + dualStabilizerAct γ h₂ := by
  simp only [dualStabilizerAct, mul_add, add_mul]

/-- `dualStabilizerAct` preserves `0`. -/
@[scoped simp]
theorem dualStabilizerAct_zero {R : Type u} [CommRing R] [StarRing R] {n : ℕ}
    (γ : Matrix.GeneralLinearGroup (Fin n) R) :
    dualStabilizerAct γ 0 = 0 := by simp [dualStabilizerAct]

/-- `ℤ`-linearity of `dualStabilizerAct`. -/
theorem dualStabilizerAct_zsmul {R : Type u} [CommRing R] [StarRing R] {n : ℕ}
    (γ : Matrix.GeneralLinearGroup (Fin n) R) (m : ℤ) (h : Matrix (Fin n) (Fin n) R) :
    dualStabilizerAct γ (m • h) = m • dualStabilizerAct γ h := by
  simp only [dualStabilizerAct, mul_smul_comm, smul_mul_assoc]

/-- `dualStabilizerAct` preserves Hermitian matrices. -/
theorem isHermitian_dualStabilizerAct {R : Type u} [CommRing R] [StarRing R] {n : ℕ}
    (γ : Matrix.GeneralLinearGroup (Fin n) R) {h : Matrix (Fin n) (Fin n) R}
    (hh : h.IsHermitian) : (dualStabilizerAct γ h).IsHermitian := by
  rw [Matrix.IsHermitian, dualStabilizerAct, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose, hh.eq, Matrix.mul_assoc]

/-- Invertibility of `stabilizerAct γ` with inverse `stabilizerAct γ⁻¹`. -/
@[scoped simp]
theorem stabilizerAct_inv_apply {R : Type u} [CommRing R] [StarRing R] {n : ℕ}
    (γ : Matrix.GeneralLinearGroup (Fin n) R) (y : Matrix (Fin n) (Fin n) R) :
    stabilizerAct γ⁻¹ (stabilizerAct γ y) = y := by
  rw [← stabilizerAct_mul, inv_mul_cancel, stabilizerAct_one]

/-- Invertibility of `dualStabilizerAct γ` with inverse `dualStabilizerAct γ⁻¹`. -/
@[scoped simp]
theorem dualStabilizerAct_inv_apply {R : Type u} [CommRing R] [StarRing R] {n : ℕ}
    (γ : Matrix.GeneralLinearGroup (Fin n) R) (h : Matrix (Fin n) (Fin n) R) :
    dualStabilizerAct γ⁻¹ (dualStabilizerAct γ h) = h := by
  rw [← dualStabilizerAct_mul, inv_mul_cancel, dualStabilizerAct_one]

/-- Exact contragredient invariance of the PEL cusp pairing under `GL (Fin n) R`:
`⟨γ · y, γ ·* h⟩_Φ = ⟨y, h⟩_Φ` for all `γ ∈ GL_n(R)` and all `y, h`. -/
theorem cuspPairing_stabilizerAct_dualStabilizerAct {R : Type u} [CommRing R] [StarRing R]
    {n : ℕ} (L : PelCuspLattice R n) (γ : Matrix.GeneralLinearGroup (Fin n) R)
    (y h : Matrix (Fin n) (Fin n) R) :
    cuspPairing L (stabilizerAct γ y) (dualStabilizerAct γ h) = cuspPairing L y h := by
  rw [cuspPairing_def, cuspPairing_def]
  congr 1
  have hconj_cancel :
      γ.val.conjTranspose * (↑γ⁻¹ : Matrix (Fin n) (Fin n) R).conjTranspose = 1 := by
    rw [← Matrix.conjTranspose_mul, Units.inv_mul, Matrix.conjTranspose_one]
  have hmid :
      γ.val.conjTranspose * ((↑γ⁻¹ : Matrix (Fin n) (Fin n) R).conjTranspose *
          (h * (↑γ⁻¹ : Matrix (Fin n) (Fin n) R))) =
        h * (↑γ⁻¹ : Matrix (Fin n) (Fin n) R) := by
    rw [← Matrix.mul_assoc, hconj_cancel, one_mul]
  have hprod :
      (stabilizerAct γ y).conjTranspose * dualStabilizerAct γ h =
        γ.val * (y.conjTranspose * h) * (↑γ⁻¹ : Matrix (Fin n) (Fin n) R) := by
    simp only [stabilizerAct, dualStabilizerAct, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
    rw [hmid]
  rw [hprod, Matrix.trace_mul_comm, ← Matrix.mul_assoc, Units.inv_mul, one_mul]

/-- Adjointness identity `⟨γ · y, h⟩_Φ = ⟨y, γ⁻¹ ·* h⟩_Φ`. -/
theorem cuspPairing_stabilizerAct_left {R : Type u} [CommRing R] [StarRing R] {n : ℕ}
    (L : PelCuspLattice R n) (γ : Matrix.GeneralLinearGroup (Fin n) R)
    (y h : Matrix (Fin n) (Fin n) R) :
    cuspPairing L (stabilizerAct γ y) h = cuspPairing L y (dualStabilizerAct γ⁻¹ h) := by
  have key := cuspPairing_stabilizerAct_dualStabilizerAct L γ y (dualStabilizerAct γ⁻¹ h)
  rw [← dualStabilizerAct_mul, mul_inv_cancel, dualStabilizerAct_one] at key
  exact key

/-! ### 3. Smooth Unimodular Toroidal Cone Charts, Dual Semigroups, and Splitting -/

/-- A toroidal cone chart of rank `r` inside a rank-`n` cusp matrix space over `R`, storing `r`
primal ray generators `ray` and `r` dual character basis elements `dualBase`. -/
structure ToroidalConeChart (R : Type u) (n r : ℕ) where
  /-- Primitive ray generators `y_0, ..., y_{r-1}` spanning the rational polyhedral cone `σ`. -/
  ray : Fin r → Matrix (Fin n) (Fin n) R
  /-- Dual lattice basis elements `u_0, ..., u_{r-1}` giving smooth coordinates `q^{u_a}`. -/
  dualBase : Fin r → Matrix (Fin n) (Fin n) R

/-- Smoothness / unimodularity predicate for `C : ToroidalConeChart R n r` relative to
`L : PelCuspLattice R n` (Faltings--Chai 1990, Ch. V, Def. 1.3 and Lan 2013, Def. 6.1.1.10):
every ray `C.ray a` is Hermitian and `⟨C.ray a, C.dualBase b⟩_Φ = δ_{a,b}`. -/
def IsUnimodularChart {R : Type u} [Semiring R] [StarRing R] {n r : ℕ}
    (L : PelCuspLattice R n) (C : ToroidalConeChart R n r) : Prop :=
  (∀ a : Fin r, (C.ray a).IsHermitian) ∧
    ∀ a b : Fin r, cuspPairing L (C.ray a) (C.dualBase b) = if a = b then 1 else 0

/-- Coordinate tuple `(⟨y_0, h⟩_Φ, ..., ⟨y_{r-1}, h⟩_Φ) ∈ ℤ^r` of a dual character `h` along the
rays of `C`. -/
def coneCoord {R : Type u} [Semiring R] [StarRing R] {n r : ℕ}
    (L : PelCuspLattice R n) (C : ToroidalConeChart R n r)
    (h : Matrix (Fin n) (Fin n) R) : Fin r → ℤ :=
  fun a ↦ cuspPairing L (C.ray a) h

/-- Dual cone membership `h ∈ S_Φ^∨ ∩ σ^∨`, defined by nonnegativity of `⟨y_a, h⟩_Φ` on every
generating ray `y_a` of `C`. -/
def InDualCone {R : Type u} [Semiring R] [StarRing R] {n r : ℕ}
    (L : PelCuspLattice R n) (C : ToroidalConeChart R n r)
    (h : Matrix (Fin n) (Fin n) R) : Prop :=
  ∀ a : Fin r, 0 ≤ coneCoord L C h a

/-- Interior dual cone positivity `h ∈ int(σ^∨) ∩ S_Φ^∨`, defined by strict positivity
`0 < ⟨y_a, h⟩_Φ` on every generating ray `y_a` of `C`. -/
def InInteriorCone {R : Type u} [Semiring R] [StarRing R] {n r : ℕ}
    (L : PelCuspLattice R n) (C : ToroidalConeChart R n r)
    (h : Matrix (Fin n) (Fin n) R) : Prop :=
  ∀ a : Fin r, 0 < coneCoord L C h a

/-- Projection of a dual character `h` onto the orthogonal complement `σ^⊥` along `C.dualBase`:
`orthogComplProj L C h = h - ∑ a, ⟨y_a, h⟩_Φ • u_a`. -/
def orthogComplProj {R : Type u} [Ring R] [StarRing R] {n r : ℕ}
    (L : PelCuspLattice R n) (C : ToroidalConeChart R n r)
    (h : Matrix (Fin n) (Fin n) R) : Matrix (Fin n) (Fin n) R :=
  h - ∑ a : Fin r, (coneCoord L C h a) • C.dualBase a

/-- Evaluation of `coneCoord` at `0`. -/
@[scoped simp]
theorem coneCoord_zero {R : Type u} [Semiring R] [StarRing R] {n r : ℕ}
    (L : PelCuspLattice R n) (C : ToroidalConeChart R n r) :
    coneCoord L C 0 = 0 := by
  ext a
  simp [coneCoord]

/-- Additivity of `coneCoord` in the character `h`. -/
theorem coneCoord_add {R : Type u} [Semiring R] [StarRing R] {n r : ℕ}
    (L : PelCuspLattice R n) (C : ToroidalConeChart R n r)
    (h₁ h₂ : Matrix (Fin n) (Fin n) R) :
    coneCoord L C (h₁ + h₂) = coneCoord L C h₁ + coneCoord L C h₂ := by
  ext a
  exact cuspPairing_add_right L (C.ray a) h₁ h₂

/-- `ℤ`-linearity of `coneCoord`. -/
theorem coneCoord_zsmul {R : Type u} [Ring R] [StarRing R] {n r : ℕ}
    (L : PelCuspLattice R n) (C : ToroidalConeChart R n r)
    (m : ℤ) (h : Matrix (Fin n) (Fin n) R) :
    coneCoord L C (m • h) = m • coneCoord L C h := by
  ext a
  exact cuspPairing_zsmul_right L m (C.ray a) h

/-- Kronecker coordinate evaluation `coneCoord L C (C.dualBase b) a = δ_{a,b}` on any unimodular
cone chart. -/
theorem coneCoord_dualBase {R : Type u} [Semiring R] [StarRing R] {n r : ℕ}
    {L : PelCuspLattice R n} {C : ToroidalConeChart R n r}
    (hC : IsUnimodularChart L C) (b a : Fin r) :
    coneCoord L C (C.dualBase b) a = if a = b then 1 else 0 :=
  hC.2 a b

/-- `0` always belongs to `InDualCone L C`. -/
theorem inDualCone_zero {R : Type u} [Semiring R] [StarRing R] {n r : ℕ}
    (L : PelCuspLattice R n) (C : ToroidalConeChart R n r) :
    InDualCone L C 0 := by
  intro a
  simp [coneCoord]

/-- Closure of `InDualCone L C` under addition (additive submonoid property of `S_Φ^∨ ∩ σ^∨`). -/
theorem InDualCone.add {R : Type u} [Semiring R] [StarRing R] {n r : ℕ}
    {L : PelCuspLattice R n} {C : ToroidalConeChart R n r}
    {h₁ h₂ : Matrix (Fin n) (Fin n) R}
    (hh₁ : InDualCone L C h₁) (hh₂ : InDualCone L C h₂) :
    InDualCone L C (h₁ + h₂) := by
  intro a
  rw [coneCoord, cuspPairing_add_right]
  exact add_nonneg (hh₁ a) (hh₂ a)

/-- Every interior character `h ∈ InInteriorCone L C` lies in `InDualCone L C`. -/
theorem InInteriorCone.inDualCone {R : Type u} [Semiring R] [StarRing R] {n r : ℕ}
    {L : PelCuspLattice R n} {C : ToroidalConeChart R n r}
    {h : Matrix (Fin n) (Fin n) R} (hh : InInteriorCone L C h) :
    InDualCone L C h :=
  fun a ↦ le_of_lt (hh a)

/-- Adding an element of `InDualCone` to an element of `InInteriorCone` stays in
`InInteriorCone` (ideal property of cuspidal characters inside holomorphic characters). -/
theorem InInteriorCone.add_inDualCone {R : Type u} [Semiring R] [StarRing R] {n r : ℕ}
    {L : PelCuspLattice R n} {C : ToroidalConeChart R n r}
    {h₁ h₂ : Matrix (Fin n) (Fin n) R}
    (hh₁ : InInteriorCone L C h₁) (hh₂ : InDualCone L C h₂) :
    InInteriorCone L C (h₁ + h₂) := by
  intro a
  rw [coneCoord, cuspPairing_add_right]
  exact add_pos_of_pos_of_nonneg (hh₁ a) (hh₂ a)

/-- Every dual basis generator `C.dualBase b` of a unimodular cone chart lies in `InDualCone`. -/
theorem inDualCone_dualBase {R : Type u} [Semiring R] [StarRing R] {n r : ℕ}
    {L : PelCuspLattice R n} {C : ToroidalConeChart R n r}
    (hC : IsUnimodularChart L C) (b : Fin r) :
    InDualCone L C (C.dualBase b) := by
  intro a
  rw [coneCoord_dualBase hC]
  split_ifs
  · exact zero_le_one
  · exact le_rfl

/-- Canonical interior character `∑ b, C.dualBase b` has coordinate `1` on every ray of `C`,
hence lies strictly inside `InInteriorCone L C`. -/
theorem inInteriorCone_sum_dualBase {R : Type u} [Semiring R] [StarRing R] {n r : ℕ}
    {L : PelCuspLattice R n} {C : ToroidalConeChart R n r}
    (hC : IsUnimodularChart L C) :
    InInteriorCone L C (∑ b : Fin r, C.dualBase b) := by
  intro a
  rw [coneCoord, cuspPairing_sum_right]
  have hsum : (∑ b : Fin r, cuspPairing L (C.ray a) (C.dualBase b)) = 1 := by
    simp [hC.2 a]
  rw [hsum]
  exact zero_lt_one

/-- Exact coordinate recovery on `ℤ`-linear combinations of `C.dualBase`. -/
theorem coneCoord_sum_zsmul_dualBase {R : Type u} [Ring R] [StarRing R] {n r : ℕ}
    {L : PelCuspLattice R n} {C : ToroidalConeChart R n r}
    (hC : IsUnimodularChart L C) (c : Fin r → ℤ) :
    coneCoord L C (∑ b : Fin r, c b • C.dualBase b) = c := by
  ext a
  rw [coneCoord, cuspPairing_sum_right]
  have hterm : ∀ b : Fin r,
      cuspPairing L (C.ray a) (c b • C.dualBase b) = if a = b then c b else 0 := by
    intro b
    rw [cuspPairing_zsmul_right, hC.2 a b]
    split_ifs
    · ring
    · ring
  simp_rw [hterm]
  simp

/-- `ℤ`-linear independence of the primal rays `C.ray` of any unimodular cone chart. -/
theorem linearIndependent_ray_of_unimodular {R : Type u} [Ring R] [StarRing R] {n r : ℕ}
    {L : PelCuspLattice R n} {C : ToroidalConeChart R n r}
    (hC : IsUnimodularChart L C) :
    LinearIndependent ℤ C.ray := by
  rw [Fintype.linearIndependent_iff]
  intro c hc b
  have hpair : cuspPairing L (∑ a : Fin r, c a • C.ray a) (C.dualBase b) = 0 := by
    rw [hc, cuspPairing_zero_left]
  rw [cuspPairing_sum_left] at hpair
  have hterm : ∀ a : Fin r,
      cuspPairing L (c a • C.ray a) (C.dualBase b) = if a = b then c a else 0 := by
    intro a
    rw [cuspPairing_zsmul_left, hC.2 a b]
    split_ifs
    · ring
    · ring
  simp_rw [hterm] at hpair
  simpa using hpair

/-- `ℤ`-linear independence of the dual basis generators `C.dualBase` of any unimodular cone
chart. -/
theorem linearIndependent_dualBase_of_unimodular {R : Type u} [Ring R] [StarRing R] {n r : ℕ}
    {L : PelCuspLattice R n} {C : ToroidalConeChart R n r}
    (hC : IsUnimodularChart L C) :
    LinearIndependent ℤ C.dualBase := by
  rw [Fintype.linearIndependent_iff]
  intro c hc b
  have hcoord := congr_fun (coneCoord_sum_zsmul_dualBase hC c) b
  rw [hc, coneCoord_zero] at hcoord
  exact hcoord.symm

/-- Saturation of the `ℤ`-span of `C.dualBase`: if `m • h = ∑ b, c b • C.dualBase b` in the dual
lattice, then `m` divides every coefficient `c b` (`m ∣ c b`), ruling out finite-index quotient
singularities on the affine toroidal chart. -/
theorem dvd_coeff_of_zsmul_eq_sum_dualBase {R : Type u} [Ring R] [StarRing R] {n r : ℕ}
    {L : PelCuspLattice R n} {C : ToroidalConeChart R n r}
    (hC : IsUnimodularChart L C) {m : ℤ} {h : Matrix (Fin n) (Fin n) R}
    {c : Fin r → ℤ} (heq : m • h = ∑ b : Fin r, c b • C.dualBase b) (b : Fin r) :
    m ∣ c b := by
  refine ⟨coneCoord L C h b, ?_⟩
  have hcoord := congr_fun (coneCoord_sum_zsmul_dualBase hC c) b
  rw [← heq, coneCoord_zsmul] at hcoord
  exact hcoord.symm

/-- Direct-sum splitting `S_Φ^∨ = σ^⊥ ⊕ ⨁_{a=0}^{r-1} ℤ u_a` of any unimodular cone chart:
`orthogComplProj L C h` lies in `σ^⊥` (`coneCoord = 0`) and reconstructs `h`. -/
theorem orthogComplProj_splitting {R : Type u} [Ring R] [StarRing R] {n r : ℕ}
    {L : PelCuspLattice R n} {C : ToroidalConeChart R n r}
    (hC : IsUnimodularChart L C) (h : Matrix (Fin n) (Fin n) R) :
    coneCoord L C (orthogComplProj L C h) = 0 ∧
      orthogComplProj L C h + ∑ a : Fin r, (coneCoord L C h a) • C.dualBase a = h := by
  refine ⟨?_, sub_add_cancel h _⟩
  ext b
  rw [Pi.zero_apply, coneCoord, orthogComplProj, cuspPairing_sub_right]
  have hproj := congr_fun (coneCoord_sum_zsmul_dualBase hC (coneCoord L C h)) b
  exact sub_eq_zero.mpr hproj.symm

/-- Image of a toroidal cone chart `C` under an arithmetic stabilizer element `γ ∈ GL_n(R)`. -/
def actConeChart {R : Type u} [CommRing R] [StarRing R] {n r : ℕ}
    (γ : Matrix.GeneralLinearGroup (Fin n) R)
    (C : ToroidalConeChart R n r) : ToroidalConeChart R n r where
  ray a := stabilizerAct γ (C.ray a)
  dualBase a := dualStabilizerAct γ (C.dualBase a)

/-- Identity action on `ToroidalConeChart`. -/
@[scoped simp]
theorem actConeChart_one {R : Type u} [CommRing R] [StarRing R] {n r : ℕ}
    (C : ToroidalConeChart R n r) :
    actConeChart 1 C = C := by
  cases C
  simp [actConeChart]

/-- Multiplicativity of `actConeChart` under `GL (Fin n) R`. -/
theorem actConeChart_mul {R : Type u} [CommRing R] [StarRing R] {n r : ℕ}
    (γ₁ γ₂ : Matrix.GeneralLinearGroup (Fin n) R) (C : ToroidalConeChart R n r) :
    actConeChart (γ₁ * γ₂) C = actConeChart γ₁ (actConeChart γ₂ C) := by
  cases C
  simp [actConeChart, stabilizerAct_mul, dualStabilizerAct_mul]

/-- `GL (Fin n) R` preserves smoothness/unimodularity of toroidal cone charts. -/
theorem IsUnimodularChart.actConeChart {R : Type u} [CommRing R] [StarRing R] {n r : ℕ}
    {L : PelCuspLattice R n} {C : ToroidalConeChart R n r}
    (hC : IsUnimodularChart L C) (γ : Matrix.GeneralLinearGroup (Fin n) R) :
    IsUnimodularChart L (actConeChart γ C) := by
  refine ⟨fun a ↦ isHermitian_stabilizerAct γ (hC.1 a), fun a b ↦ ?_⟩
  simp only [ShimuraVarieties.actConeChart, cuspPairing_stabilizerAct_dualStabilizerAct]
  exact hC.2 a b

/-- Equivariance of `coneCoord` under `actConeChart` and `dualStabilizerAct`. -/
@[scoped simp]
theorem coneCoord_actConeChart {R : Type u} [CommRing R] [StarRing R] {n r : ℕ}
    (L : PelCuspLattice R n) (γ : Matrix.GeneralLinearGroup (Fin n) R)
    (C : ToroidalConeChart R n r) (h : Matrix (Fin n) (Fin n) R) :
    coneCoord L (actConeChart γ C) (dualStabilizerAct γ h) = coneCoord L C h := by
  ext a
  exact cuspPairing_stabilizerAct_dualStabilizerAct L γ (C.ray a) h

/-- Equivariance of `InDualCone` under `GL (Fin n) R`. -/
theorem inDualCone_actConeChart_iff {R : Type u} [CommRing R] [StarRing R] {n r : ℕ}
    (L : PelCuspLattice R n) (γ : Matrix.GeneralLinearGroup (Fin n) R)
    (C : ToroidalConeChart R n r) (h : Matrix (Fin n) (Fin n) R) :
    InDualCone L (actConeChart γ C) (dualStabilizerAct γ h) ↔ InDualCone L C h := by
  simp only [InDualCone, coneCoord_actConeChart]

/-- Equivariance of `InInteriorCone` under `GL (Fin n) R`. -/
theorem inInteriorCone_actConeChart_iff {R : Type u} [CommRing R] [StarRing R] {n r : ℕ}
    (L : PelCuspLattice R n) (γ : Matrix.GeneralLinearGroup (Fin n) R)
    (C : ToroidalConeChart R n r) (h : Matrix (Fin n) (Fin n) R) :
    InInteriorCone L (actConeChart γ C) (dualStabilizerAct γ h) ↔
      InInteriorCone L C h := by
  simp only [InInteriorCone, coneCoord_actConeChart]

/-! ### 4. Face Sub-Charts `τ ≼ σ` and `GL (Fin n) R`-Equivariant Cone Fans -/

/-- Boundary face sub-chart `τ ≼ σ` extracted from `C : ToroidalConeChart R n r` along an injective
ray index embedding `emb : Fin s ↪ Fin r`. -/
def faceChart {R : Type u} {n r s : ℕ}
    (C : ToroidalConeChart R n r) (emb : Fin s ↪ Fin r) : ToroidalConeChart R n s where
  ray i := C.ray (emb i)
  dualBase i := C.dualBase (emb i)

/-- Identity face embedding recovers `C`. -/
@[scoped simp]
theorem faceChart_refl {R : Type u} {n r : ℕ} (C : ToroidalConeChart R n r) :
    faceChart C (Function.Embedding.refl (Fin r)) = C :=
  rfl

/-- Transitivity of `faceChart` under composition of face embeddings `τ₁ ≼ τ₂ ≼ σ`. -/
theorem faceChart_trans {R : Type u} {n r s t : ℕ}
    (C : ToroidalConeChart R n r) (emb₁ : Fin t ↪ Fin s) (emb₂ : Fin s ↪ Fin r) :
    faceChart (faceChart C emb₂) emb₁ = faceChart C (emb₁.trans emb₂) :=
  rfl

/-- Every face sub-chart `faceChart C emb` of a unimodular cone chart is again unimodular. -/
theorem IsUnimodularChart.faceChart {R : Type u} [Semiring R] [StarRing R] {n r s : ℕ}
    {L : PelCuspLattice R n} {C : ToroidalConeChart R n r}
    (hC : IsUnimodularChart L C) (emb : Fin s ↪ Fin r) :
    IsUnimodularChart L (ShimuraVarieties.faceChart C emb) := by
  refine ⟨fun i ↦ hC.1 (emb i), fun i j ↦ ?_⟩
  simp only [ShimuraVarieties.faceChart, hC.2 (emb i) (emb j), emb.injective.eq_iff]

/-- Contravariant inclusion of dual cones `σ^∨ ⊆ τ^∨` for a face `τ = faceChart C emb ≼ σ`:
monomials regular on `U_σ` remain regular on the open torus-invariant subchart `U_τ ⊆ U_σ`. -/
theorem InDualCone.to_faceChart {R : Type u} [Semiring R] [StarRing R] {n r s : ℕ}
    {L : PelCuspLattice R n} {C : ToroidalConeChart R n r}
    {h : Matrix (Fin n) (Fin n) R} (hh : InDualCone L C h) (emb : Fin s ↪ Fin r) :
    InDualCone L (faceChart C emb) h :=
  fun i ↦ hh (emb i)

/-- Commutation of `actConeChart` and `faceChart`. -/
theorem actConeChart_faceChart {R : Type u} [CommRing R] [StarRing R] {n r s : ℕ}
    (γ : Matrix.GeneralLinearGroup (Fin n) R) (C : ToroidalConeChart R n r)
    (emb : Fin s ↪ Fin r) :
    actConeChart γ (faceChart C emb) = faceChart (actConeChart γ C) emb :=
  rfl

/-- An indexed `k`-cone toroidal fan of rank-`r` charts in `Matrix (Fin n) (Fin n) R`, equipped
with an arithmetic stabilizer transition cocycle `transition : Fin k → Fin k → GL (Fin n) R`. -/
structure ToroidalConeFan (R : Type u) [CommRing R] (n k r : ℕ) where
  /-- Family of `k` rank-`r` toroidal cone charts. -/
  cone : Fin k → ToroidalConeChart R n r
  /-- Stabilizer group cocycle relating chart `α` to chart `β`. -/
  transition : Fin k → Fin k → Matrix.GeneralLinearGroup (Fin n) R

/-- Smoothness and `GL (Fin n) R`-cocycle equivariance predicate for `ToroidalConeFan`:
every chart `F.cone α` is unimodular, `F.transition` satisfies the groupoid cocycle law, and
`actConeChart (F.transition α β) (F.cone α) = F.cone β`. -/
def IsEquivariantFan {R : Type u} [CommRing R] [StarRing R] {n k r : ℕ}
    (L : PelCuspLattice R n) (F : ToroidalConeFan R n k r) : Prop :=
  (∀ α : Fin k, IsUnimodularChart L (F.cone α)) ∧
    (∀ α : Fin k, F.transition α α = 1) ∧
    (∀ α β γ : Fin k, F.transition β γ * F.transition α β = F.transition α γ) ∧
    ∀ α β : Fin k, actConeChart (F.transition α β) (F.cone α) = F.cone β

/-- In an equivariant cone fan, `F.transition α β` intertwines the dual cones of `F.cone α` and
`F.cone β`. -/
theorem IsEquivariantFan.inDualCone_transition_iff {R : Type u} [CommRing R] [StarRing R]
    {n k r : ℕ} {L : PelCuspLattice R n} {F : ToroidalConeFan R n k r}
    (hF : IsEquivariantFan L F) (α β : Fin k) (h : Matrix (Fin n) (Fin n) R) :
    InDualCone L (F.cone β) (dualStabilizerAct (F.transition α β) h) ↔
      InDualCone L (F.cone α) h := by
  rw [← hF.2.2.2 α β, inDualCone_actConeChart_iff]

/-! ### 5. Twisted Monoid Algebras and Formal Toroidal Cusp Completions -/

/-- Multi-index exponent `e : Fin r →₀ ℕ` attached to a character `h` via absolute cone coordinates
`(coneCoord L C h a).natAbs` (exact for `h ∈ InDualCone L C`). -/
noncomputable def coneExponent {R : Type u} [Semiring R] [StarRing R] {n r : ℕ}
    (L : PelCuspLattice R n) (C : ToroidalConeChart R n r)
    (h : Matrix (Fin n) (Fin n) R) : Fin r →₀ ℕ :=
  Finsupp.onFinset Finset.univ (fun a ↦ (coneCoord L C h a).natAbs) fun _ _ ↦ Finset.mem_univ _

/-- Coordinate evaluation of `coneExponent` on `h ∈ InDualCone L C`. -/
theorem coneExponent_coe_of_inDualCone {R : Type u} [Semiring R] [StarRing R] {n r : ℕ}
    {L : PelCuspLattice R n} {C : ToroidalConeChart R n r}
    {h : Matrix (Fin n) (Fin n) R} (hh : InDualCone L C h) (a : Fin r) :
    ((coneExponent L C h a : ℕ) : ℤ) = coneCoord L C h a := by
  simp only [coneExponent, Finsupp.onFinset_apply]
  exact Int.natAbs_of_nonneg (hh a)

/-- Semigroup-to-exponent additivity `coneExponent L C (h₁ + h₂) = coneExponent L C h₁ + ...` on
`S_Φ^∨ ∩ σ^∨`, turning character addition into monomial multiplication in the formal chart. -/
theorem coneExponent_add {R : Type u} [Semiring R] [StarRing R] {n r : ℕ}
    {L : PelCuspLattice R n} {C : ToroidalConeChart R n r}
    {h₁ h₂ : Matrix (Fin n) (Fin n) R}
    (hh₁ : InDualCone L C h₁) (hh₂ : InDualCone L C h₂) :
    coneExponent L C (h₁ + h₂) = coneExponent L C h₁ + coneExponent L C h₂ := by
  ext a
  rw [Finsupp.add_apply]
  zify
  rw [coneExponent_coe_of_inDualCone (hh₁.add hh₂), coneExponent_coe_of_inDualCone hh₁,
    coneExponent_coe_of_inDualCone hh₂, coneCoord, coneCoord, coneCoord, cuspPairing_add_right]

/-- `coneExponent` sends `0` to `0`. -/
@[scoped simp]
theorem coneExponent_zero {R : Type u} [Semiring R] [StarRing R] {n r : ℕ}
    (L : PelCuspLattice R n) (C : ToroidalConeChart R n r) :
    coneExponent L C 0 = 0 := by
  ext a
  simp [coneExponent]

/-- Canonical ring homomorphism embedding the affine cone-dual polynomial/monoid algebra
`MvPolynomial (Fin r) A` (`AddMonoidAlgebra A (Fin r →₀ ℕ)`) into its formal toroidal cusp
completion `MvPowerSeries (Fin r) A` (Mumford--Faltings--Chai formal boundary completion). -/
noncomputable def coneFormalHom (r : ℕ) (A : Type v) [CommSemiring A] :
    MvPolynomial (Fin r) A →+* MvPowerSeries (Fin r) A :=
  MvPolynomial.coeToMvPowerSeries.ringHom

/-- Coefficient preservation for `coneFormalHom`. -/
@[scoped simp]
theorem coeff_monoidToFormalChart {r : ℕ} {A : Type v} [CommSemiring A]
    (p : MvPolynomial (Fin r) A) (e : Fin r →₀ ℕ) :
    MvPowerSeries.coeff e (coneFormalHom r A p) = p.coeff e :=
  rfl

/-- Faithfulness of Mumford's formal boundary completion: `coneFormalHom r A` is injective
over every commutative semiring `A`. -/
theorem monoidToFormalChart_injective (r : ℕ) (A : Type v) [CommSemiring A] :
    Function.Injective (coneFormalHom r A) := by
  intro p q hpq
  ext e
  exact congr_arg (MvPowerSeries.coeff e) hpq

/-- Monomial multiplication identity `q^{h₁} * q^{h₂} = q^{h₁ + h₂}` inside the formal toroidal
cusp completion `MvPowerSeries (Fin r) A` for dual characters `h₁, h₂ ∈ S_Φ^∨ ∩ σ^∨`. -/
theorem formalMonomial_mul_of_inDualCone {R : Type u} [Semiring R] [StarRing R]
    {A : Type v} [CommSemiring A] {n r : ℕ}
    {L : PelCuspLattice R n} {C : ToroidalConeChart R n r}
    {h₁ h₂ : Matrix (Fin n) (Fin n) R}
    (hh₁ : InDualCone L C h₁) (hh₂ : InDualCone L C h₂) :
    MvPowerSeries.monomial (coneExponent L C h₁) (1 : A) *
        MvPowerSeries.monomial (coneExponent L C h₂) (1 : A) =
      MvPowerSeries.monomial (coneExponent L C (h₁ + h₂)) (1 : A) := by
  rw [MvPowerSeries.monomial_mul_monomial, mul_one, coneExponent_add hh₁ hh₂]

/-- Normal-crossings toroidal boundary Cartier divisor monomial `q_{∂σ} = ∏_{a=0}^{r-1} X_a` inside
`MvPowerSeries (Fin r) A`, cutting out the union of the `r` coordinate boundary divisors. -/
noncomputable def boundaryDivisorMonomial (r : ℕ) (A : Type v) [CommSemiring A] :
    MvPowerSeries (Fin r) A :=
  ∏ a : Fin r, MvPowerSeries.X a

/-- Over any nontrivial commutative ring `A`, every coordinate boundary parameter
`MvPowerSeries.X a` is nonzero. -/
theorem formalCoord_ne_zero (r : ℕ) (A : Type v) [CommRing A] [Nontrivial A] (a : Fin r) :
    (MvPowerSeries.X a : MvPowerSeries (Fin r) A) ≠ 0 := by
  intro hX
  have h1 := congr_arg (MvPowerSeries.coeff (Finsupp.single a 1)) hX
  simp [MvPowerSeries.coeff_X] at h1

/-- Over an integral domain `A`, the normal-crossings boundary divisor monomial
`boundaryDivisorMonomial r A` is nonzero in `MvPowerSeries (Fin r) A`. -/
theorem boundaryDivisorMonomial_ne_zero (r : ℕ) (A : Type v) [CommRing A] [IsDomain A] :
    boundaryDivisorMonomial r A ≠ 0 := by
  rw [boundaryDivisorMonomial]
  exact Finset.prod_ne_zero_iff.mpr fun a _ ↦ formalCoord_ne_zero r A a

/-- Regularity / non-zero-divisor property of the normal-crossings boundary Cartier divisor:
multiplication by `boundaryDivisorMonomial r A` on `MvPowerSeries (Fin r) A` is injective over any
integral domain `A` (guaranteeing torsion-freeness of toroidal boundary ideal sheaves). -/
theorem mul_boundaryDivisorMonomial_injective (r : ℕ) (A : Type v) [CommRing A] [IsDomain A] :
    Function.Injective fun f : MvPowerSeries (Fin r) A ↦ boundaryDivisorMonomial r A * f :=
  mul_right_injective₀ (boundaryDivisorMonomial_ne_zero r A)

/-- Surjective formal boundary specialization algebra homomorphism
`MvPowerSeries (Fin r) A →ₐ[A] MvPowerSeries (Fin s) A` attached to a face `emb : Fin s ↪ Fin r`,
evaluating complementary normal parameters `X_b` (`b ∉ range emb`) at `0`. -/
noncomputable def faceSpecialization {r s : ℕ} (emb : Fin s ↪ Fin r)
    (A : Type v) [CommSemiring A] :
    MvPowerSeries (Fin r) A →ₐ[A] MvPowerSeries (Fin s) A :=
  MvPowerSeries.killCompl emb

/-- Coefficient formula for `faceSpecialization`: extracts multi-indices supported on `emb`. -/
theorem coeff_faceSpecialization {r s : ℕ} (emb : Fin s ↪ Fin r)
    {A : Type v} [CommSemiring A] (f : MvPowerSeries (Fin r) A) (e : Fin s →₀ ℕ) :
    MvPowerSeries.coeff e (faceSpecialization emb A f) =
      MvPowerSeries.coeff (Finsupp.embDomain emb e) f :=
  MvPowerSeries.coeff_killCompl f e

/-- Face coordinate preservation `faceSpecialization emb A (X (emb i)) = X i`. -/
@[scoped simp]
theorem faceSpecialization_X_apply {r s : ℕ} (emb : Fin s ↪ Fin r)
    (A : Type v) [CommSemiring A] (i : Fin s) :
    faceSpecialization emb A (MvPowerSeries.X (emb i)) = MvPowerSeries.X i :=
  MvPowerSeries.killCompl_X i

/-- Complementary transverse boundary parameters `X b` (`b ∉ Set.range emb`) vanish identically
under `faceSpecialization emb A`. -/
theorem faceSpecialization_X_eq_zero {r s : ℕ} (emb : Fin s ↪ Fin r)
    (A : Type v) [CommSemiring A] {b : Fin r} (hb : b ∉ Set.range emb) :
    faceSpecialization emb A (MvPowerSeries.X b) = 0 :=
  MvPowerSeries.killCompl_X_eq_zero hb

/-- Right inverse `MvPowerSeries.rename emb` proving surjectivity of `faceSpecialization`. -/
theorem faceSpecialization_surjective {r s : ℕ} (emb : Fin s ↪ Fin r)
    (A : Type v) [CommSemiring A] :
    Function.Surjective (faceSpecialization emb A) := by
  intro g
  exact ⟨MvPowerSeries.rename emb g, MvPowerSeries.killCompl_rename_app g⟩

/-- Functoriality of `faceSpecialization` across nested cone faces `τ₁ ≼ τ₂ ≼ σ`. -/
theorem faceSpecialization_comp {r s t : ℕ} (emb₁ : Fin t ↪ Fin s) (emb₂ : Fin s ↪ Fin r)
    (A : Type v) [CommSemiring A] (f : MvPowerSeries (Fin r) A) :
    faceSpecialization emb₁ A (faceSpecialization emb₂ A f) =
      faceSpecialization (emb₁.trans emb₂) A f := by
  ext e
  rw [coeff_faceSpecialization, coeff_faceSpecialization, coeff_faceSpecialization,
    Finsupp.embDomain_trans_apply]

/-! ### 6. Closed General-Rank Siegel (`ℤ`) and Unitary (`ℤ[i]`) Ground Producers -/

/-- Closed rank-`2` (genus `g = 2`) Siegel symplectic cusp lattice over `ℤ` (`dim_ℤ Sym_2(ℤ) = 3`)
with identity trace and principal polarization Gram matrix `I_2`. -/
def siegelTwoLattice : PelCuspLattice ℤ 2 where
  traceHom := AddMonoidHom.id ℤ
  gram := 1

/-- Closed rank-`3` (genus `g = 3`) Siegel symplectic cusp lattice over `ℤ` (`dim_ℤ Sym_3(ℤ) = 6`)
with identity trace and principal polarization Gram matrix `I_3`. -/
def siegelThreeLattice : PelCuspLattice ℤ 3 where
  traceHom := AddMonoidHom.id ℤ
  gram := 1

/-- Real-part additive trace homomorphism `a + b i ↦ a` on `GaussianInt` (`ℤ[i]`), equal to
`(1/2) Tr_{ℚ(i)/ℚ}`. -/
def gaussianReHom : GaussianInt →+ ℤ where
  toFun z := z.re
  map_zero' := rfl
  map_add' _ _ := rfl

/-- Closed isotropic rank-`2` Type A unitary PEL cusp lattice over `GaussianInt` (`ℤ[i]`,
`dim_ℤ Herm_2(ℤ[i]) = 4`) with `gaussianReHom` and Gram matrix `I_2`. -/
def unitaryTwoLattice : PelCuspLattice GaussianInt 2 where
  traceHom := gaussianReHom
  gram := 1

/-- Closed isotropic rank-`3` Type A unitary PEL cusp lattice over `GaussianInt` (`ℤ[i]`,
`dim_ℤ Herm_3(ℤ[i]) = 9`) with `gaussianReHom` and Gram matrix `I_3`. -/
def unitaryThreeLattice : PelCuspLattice GaussianInt 3 where
  traceHom := gaussianReHom
  gram := 1

/-- Star-invariance of `siegelTwoLattice`. -/
theorem isStarTrace_siegelTwoLattice : IsStarTrace siegelTwoLattice := fun _ ↦ rfl

/-- Star-invariance of `siegelThreeLattice`. -/
theorem isStarTrace_siegelThreeLattice : IsStarTrace siegelThreeLattice := fun _ ↦ rfl

/-- Norm positivity of `siegelTwoLattice`. -/
theorem isPositiveTrace_siegelTwoLattice : IsPositiveTrace siegelTwoLattice :=
  ⟨zero_lt_one, mul_self_nonneg⟩

/-- Norm positivity of `siegelThreeLattice`. -/
theorem isPositiveTrace_siegelThreeLattice : IsPositiveTrace siegelThreeLattice :=
  ⟨zero_lt_one, mul_self_nonneg⟩

/-- Star-invariance of `unitaryTwoLattice` over `GaussianInt`. -/
theorem isStarTrace_unitaryTwoLattice : IsStarTrace unitaryTwoLattice := fun _ ↦ rfl

/-- Star-invariance of `unitaryThreeLattice` over `GaussianInt`. -/
theorem isStarTrace_unitaryThreeLattice : IsStarTrace unitaryThreeLattice := fun _ ↦ rfl

private lemma gaussianRe_mul_star_nonneg (z : GaussianInt) : 0 ≤ (z * star z).re := by
  have hre : (z * star z).re = z.re * z.re + z.im * z.im := by simp [Zsqrtd.re_mul]
  rw [hre]
  exact add_nonneg (mul_self_nonneg z.re) (mul_self_nonneg z.im)

/-- Norm positivity of `unitaryTwoLattice` over `GaussianInt` (`z * star z = a^2 + b^2 ≥ 0`). -/
theorem isPositiveTrace_unitaryTwoLattice : IsPositiveTrace unitaryTwoLattice :=
  ⟨zero_lt_one, gaussianRe_mul_star_nonneg⟩

/-- Norm positivity of `unitaryThreeLattice` over `GaussianInt` (`z * star z = a^2 + b^2 ≥ 0`). -/
theorem isPositiveTrace_unitaryThreeLattice : IsPositiveTrace unitaryThreeLattice :=
  ⟨zero_lt_one, gaussianRe_mul_star_nonneg⟩

/-- Principal `3`-dimensional Voronoi reduction cone `σ_+` in genus `n = 2` (`Sym_2(ℤ)`), spanned
by `e_0 e_0^T`, `e_1 e_1^T`, and `(e_0 + e_1)(e_0 + e_1)^T`. -/
def siegelTwoCone : ToroidalConeChart ℤ 2 3 where
  ray
    | 0 => rankOneRay ![1, 0]
    | 1 => rankOneRay ![0, 1]
    | 2 => rankOneRay ![1, 1]
  dualBase
    | 0 => Matrix.of ![![1, -1], ![0, 0]]
    | 1 => Matrix.of ![![0, -1], ![0, 1]]
    | 2 => Matrix.of ![![0, 1], ![0, 0]]

/-- Sign-flip matrix `diag(1, -1) ∈ GL(2, ℤ)` generating the Voronoi wall reflection in
genus `2`. -/
def siegelTwoFlip : Matrix.GeneralLinearGroup (Fin 2) ℤ where
  val := Matrix.of ![![1, 0], ![0, -1]]
  inv := Matrix.of ![![1, 0], ![0, -1]]
  val_inv := by
    apply Matrix.ext
    refine Fin.forall_fin_two.mpr ⟨Fin.forall_fin_two.mpr ⟨by decide, by decide⟩,
      Fin.forall_fin_two.mpr ⟨by decide, by decide⟩⟩
  inv_val := by
    apply Matrix.ext
    refine Fin.forall_fin_two.mpr ⟨Fin.forall_fin_two.mpr ⟨by decide, by decide⟩,
      Fin.forall_fin_two.mpr ⟨by decide, by decide⟩⟩

/-- Adjacent `3`-dimensional Voronoi reduction cone `σ_- = diag(1, -1) · σ_+` in genus `n = 2`. -/
def siegelFlipCone : ToroidalConeChart ℤ 2 3 :=
  actConeChart siegelTwoFlip siegelTwoCone

/-- Principal `6`-dimensional Voronoi reduction cone in genus `n = 3` (`Sym_3(ℤ)`), spanned by the
six rank-one rays `e_i e_i^T` (`0 ≤ i < 3`) and `(e_i + e_j)(e_i + e_j)^T` (`0 ≤ i < j < 3`). -/
def siegelThreeCone : ToroidalConeChart ℤ 3 6 where
  ray
    | 0 => rankOneRay ![1, 0, 0]
    | 1 => rankOneRay ![0, 1, 0]
    | 2 => rankOneRay ![0, 0, 1]
    | 3 => rankOneRay ![1, 1, 0]
    | 4 => rankOneRay ![1, 0, 1]
    | 5 => rankOneRay ![0, 1, 1]
  dualBase
    | 0 => Matrix.of ![![1, -1, -1], ![0, 0, 0], ![0, 0, 0]]
    | 1 => Matrix.of ![![0, -1, 0], ![0, 1, -1], ![0, 0, 0]]
    | 2 => Matrix.of ![![0, 0, -1], ![0, 0, -1], ![0, 0, 1]]
    | 3 => Matrix.of ![![0, 1, 0], ![0, 0, 0], ![0, 0, 0]]
    | 4 => Matrix.of ![![0, 0, 1], ![0, 0, 0], ![0, 0, 0]]
    | 5 => Matrix.of ![![0, 0, 0], ![0, 0, 1], ![0, 0, 0]]

/-- Unimodular `4`-dimensional Hermitian rank-one cone in `Herm_2(ℤ[i])` (Type A unitary rank `2`),
spanned by `e_0 e_0ᴴ`, `e_1 e_1ᴴ`, `(e_0 + e_1)(e_0 + e_1)ᴴ`, and `(e_0 + i e_1)(e_0 + i e_1)ᴴ`. -/
def unitaryTwoCone : ToroidalConeChart GaussianInt 2 4 where
  ray
    | 0 => rankOneRay (![⟨1, 0⟩, ⟨0, 0⟩] : Fin 2 → GaussianInt)
    | 1 => rankOneRay (![⟨0, 0⟩, ⟨1, 0⟩] : Fin 2 → GaussianInt)
    | 2 => rankOneRay (![⟨1, 0⟩, ⟨1, 0⟩] : Fin 2 → GaussianInt)
    | 3 => rankOneRay (![⟨1, 0⟩, ⟨0, 1⟩] : Fin 2 → GaussianInt)
  dualBase
    | 0 => Matrix.of ![![⟨1, 0⟩, ⟨-1, 1⟩], ![⟨0, 0⟩, ⟨0, 0⟩]]
    | 1 => Matrix.of ![![⟨0, 0⟩, ⟨-1, 1⟩], ![⟨0, 0⟩, ⟨1, 0⟩]]
    | 2 => Matrix.of ![![⟨0, 0⟩, ⟨1, 0⟩], ![⟨0, 0⟩, ⟨0, 0⟩]]
    | 3 => Matrix.of ![![⟨0, 0⟩, ⟨0, -1⟩], ![⟨0, 0⟩, ⟨0, 0⟩]]

/-- Smoothness / unimodularity of the `3`-dimensional genus-`2` Voronoi cones
`siegelTwoCone` and `siegelFlipCone`. -/
theorem isUnimodular_siegelTwoCones :
    IsUnimodularChart siegelTwoLattice siegelTwoCone ∧
      IsUnimodularChart siegelTwoLattice siegelFlipCone := by
  have hprinc : IsUnimodularChart siegelTwoLattice siegelTwoCone := by
    refine ⟨Fin.forall_fin_succ.mpr ⟨isHermitian_rankOneRay _,
      Fin.forall_fin_two.mpr ⟨isHermitian_rankOneRay _, isHermitian_rankOneRay _⟩⟩, fun a b ↦ ?_⟩
    fin_cases a
    all_goals fin_cases b
    all_goals decide
  exact ⟨hprinc, hprinc.actConeChart siegelTwoFlip⟩

/-- Smoothness / unimodularity of the `6`-dimensional genus-`3` Voronoi cone
`siegelThreeCone`. -/
theorem isUnimodular_siegelThreeCone :
    IsUnimodularChart siegelThreeLattice siegelThreeCone := by
  refine ⟨fun a ↦ ?_, fun a b ↦ ?_⟩
  · fin_cases a
    all_goals
      dsimp [siegelThreeCone]
      exact isHermitian_rankOneRay _
  · fin_cases a
    all_goals fin_cases b
    all_goals decide

private lemma unitaryRankTwoPairing_expand (y h : Matrix (Fin 2) (Fin 2) GaussianInt) :
    cuspPairing unitaryTwoLattice y h =
      (star (y 0 0) * h 0 0 + star (y 1 0) * h 1 0 +
        (star (y 0 1) * h 0 1 + star (y 1 1) * h 1 1)).re := by
  simp only [cuspPairing_def, unitaryTwoLattice, gaussianReHom,
    AddMonoidHom.coe_mk, Matrix.trace, Fin.sum_univ_two,
    Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply]
  rfl

/-- Smoothness / unimodularity of the `4`-dimensional Type A unitary Hermitian cone
`unitaryTwoCone` over `GaussianInt` (`ℤ[i]`). -/
theorem isUnimodular_unitaryTwoCone :
    IsUnimodularChart unitaryTwoLattice unitaryTwoCone := by
  refine ⟨fun a ↦ ?_, fun a b ↦ ?_⟩
  · fin_cases a
    all_goals
      dsimp [unitaryTwoCone]
      exact isHermitian_rankOneRay _
  · fin_cases a
    all_goals fin_cases b
    all_goals
      dsimp
      rw [unitaryRankTwoPairing_expand]
      simp [unitaryTwoCone, rankOneRay, Zsqrtd.re_mul]

/-- Closed interior dual character `∑_{a=0}^2 siegelTwoCone.dualBase a` in genus `n = 2`. -/
def siegelTwoInteriorChar : Matrix (Fin 2) (Fin 2) ℤ :=
  ∑ a : Fin 3, siegelTwoCone.dualBase a

/-- Closed interior dual character `∑_{a=0}^5 siegelThreeCone.dualBase a` in genus `n = 3`. -/
def siegelThreeInteriorChar : Matrix (Fin 3) (Fin 3) ℤ :=
  ∑ a : Fin 6, siegelThreeCone.dualBase a

/-- Closed interior dual character `∑_{a=0}^3 unitaryTwoCone.dualBase a` over `GaussianInt`. -/
def unitaryTwoInteriorChar : Matrix (Fin 2) (Fin 2) GaussianInt :=
  ∑ a : Fin 4, unitaryTwoCone.dualBase a

/-- Strict interior dual cone positivity of `siegelTwoInteriorChar` in genus `n = 2`. -/
theorem inInteriorCone_siegelTwoInteriorChar :
    InInteriorCone siegelTwoLattice siegelTwoCone siegelTwoInteriorChar :=
  inInteriorCone_sum_dualBase isUnimodular_siegelTwoCones.1

/-- Strict interior dual cone positivity of `siegelThreeInteriorChar` in genus `n = 3`. -/
theorem inInteriorCone_siegelThreeInteriorChar :
    InInteriorCone siegelThreeLattice siegelThreeCone siegelThreeInteriorChar :=
  inInteriorCone_sum_dualBase isUnimodular_siegelThreeCone

/-- Strict interior dual cone positivity of `unitaryTwoInteriorChar` over `GaussianInt`. -/
theorem inInteriorCone_unitaryTwoInteriorChar :
    InInteriorCone unitaryTwoLattice unitaryTwoCone unitaryTwoInteriorChar :=
  inInteriorCone_sum_dualBase isUnimodular_unitaryTwoCone

/-- Dual cone membership of `siegelTwoInteriorChar` in genus `n = 2`. -/
theorem inDualCone_siegelTwoInteriorChar :
    InDualCone siegelTwoLattice siegelTwoCone siegelTwoInteriorChar :=
  inInteriorCone_siegelTwoInteriorChar.inDualCone

/-- Dual cone membership of `siegelThreeInteriorChar` in genus `n = 3`. -/
theorem inDualCone_siegelThreeInteriorChar :
    InDualCone siegelThreeLattice siegelThreeCone siegelThreeInteriorChar :=
  inInteriorCone_siegelThreeInteriorChar.inDualCone

/-- Dual cone membership of `unitaryTwoInteriorChar` over `GaussianInt`. -/
theorem inDualCone_unitaryTwoInteriorChar :
    InDualCone unitaryTwoLattice unitaryTwoCone unitaryTwoInteriorChar :=
  inInteriorCone_unitaryTwoInteriorChar.inDualCone

/-- Complete `ℤ`-basis generation of `Sym_2(ℤ)` by `siegelTwoCone`. -/
theorem symTwo_eq_span_siegelGenusTwoPrincipalCone {y : Matrix (Fin 2) (Fin 2) ℤ}
    (hy : y.IsHermitian) :
    y = (y 0 0 - y 0 1) • siegelTwoCone.ray 0 +
      (y 1 1 - y 0 1) • siegelTwoCone.ray 1 +
      (y 0 1) • siegelTwoCone.ray 2 := by
  have h10 : y 1 0 = y 0 1 := by
    simpa [Matrix.conjTranspose_apply] using (congr_fun (congr_fun hy.eq 1) 0).symm
  apply Matrix.ext
  refine Fin.forall_fin_two.mpr ⟨Fin.forall_fin_two.mpr ⟨?_, ?_⟩, Fin.forall_fin_two.mpr ⟨?_, ?_⟩⟩
  · simp [siegelTwoCone, rankOneRay]
  · simp [siegelTwoCone, rankOneRay]
  · simp [siegelTwoCone, rankOneRay, h10]
  · simp [siegelTwoCone, rankOneRay]

/-- Complete `ℤ`-basis generation of `Herm_2(ℤ[i])` by `unitaryTwoCone`. -/
theorem hermTwo_eq_span_unitaryRankTwoPrincipalCone
    {y : Matrix (Fin 2) (Fin 2) GaussianInt} (hy : y.IsHermitian) :
    y = ((y 0 0).re - (y 0 1).re + (y 0 1).im) • unitaryTwoCone.ray 0 +
      ((y 1 1).re - (y 0 1).re + (y 0 1).im) • unitaryTwoCone.ray 1 +
      (y 0 1).re • unitaryTwoCone.ray 2 +
      (-(y 0 1).im) • unitaryTwoCone.ray 3 := by
  have hdiag0 : (y 0 0).im = 0 := by
    have h00 := congr_arg Zsqrtd.im (congr_fun (congr_fun hy.eq 0) 0)
    change -(y 0 0).im = (y 0 0).im at h00
    omega
  have hdiag1 : (y 1 1).im = 0 := by
    have h11 := congr_arg Zsqrtd.im (congr_fun (congr_fun hy.eq 1) 1)
    change -(y 1 1).im = (y 1 1).im at h11
    omega
  have h10 : y 1 0 = star (y 0 1) := by
    simpa [Matrix.conjTranspose_apply] using (congr_fun (congr_fun hy.eq 1) 0).symm
  apply Matrix.ext
  refine Fin.forall_fin_two.mpr ⟨Fin.forall_fin_two.mpr ⟨?_, ?_⟩, Fin.forall_fin_two.mpr ⟨?_, ?_⟩⟩
  · apply Zsqrtd.ext
    · simp [unitaryTwoCone, rankOneRay, Zsqrtd.re_mul]
      ring
    · simp [unitaryTwoCone, rankOneRay, Zsqrtd.im_mul, hdiag0]
  · apply Zsqrtd.ext
    · simp [unitaryTwoCone, rankOneRay, Zsqrtd.re_mul]
    · simp [unitaryTwoCone, rankOneRay, Zsqrtd.im_mul]
  · rw [h10]
    apply Zsqrtd.ext
    · simp [unitaryTwoCone, rankOneRay, Zsqrtd.re_mul]
    · simp [unitaryTwoCone, rankOneRay, Zsqrtd.im_mul]
  · apply Zsqrtd.ext
    · simp [unitaryTwoCone, rankOneRay, Zsqrtd.re_mul]
      ring
    · simp [unitaryTwoCone, rankOneRay, Zsqrtd.im_mul, hdiag1]

/-- Embedding `{0, 1} ↪ {0, 1, 2}` selecting the `2`-dimensional Levi diagonal boundary face
`τ_{01}` shared by `σ_+` and `σ_-` in genus `2`. -/
def leviFaceEmb : Fin 2 ↪ Fin 3 where
  toFun
    | 0 => 0
    | 1 => 1
  inj' a b hab := by
    fin_cases a
    all_goals fin_cases b
    all_goals first | rfl | cases hab

/-- The two genus-`2` Voronoi cones `σ_+` and `σ_-` are distinct yet share the exact same
`2`-dimensional Levi boundary face rays along `leviFaceEmb`. -/
theorem siegelGenusTwoCones_distinct_and_share_leviFace :
    siegelTwoCone.ray 2 ≠ siegelFlipCone.ray 2 ∧
      ∀ i : Fin 2,
        (faceChart siegelTwoCone leviFaceEmb).ray i =
          (faceChart siegelFlipCone leviFaceEmb).ray i := by
  refine ⟨?_, Fin.forall_fin_two.mpr ⟨?_, ?_⟩⟩
  · intro heq
    have h01 := congr_fun (congr_fun heq 0) 1
    revert h01
    decide
  · apply Matrix.ext
    refine Fin.forall_fin_two.mpr ⟨Fin.forall_fin_two.mpr ⟨by decide, by decide⟩,
      Fin.forall_fin_two.mpr ⟨by decide, by decide⟩⟩
  · apply Matrix.ext
    refine Fin.forall_fin_two.mpr ⟨Fin.forall_fin_two.mpr ⟨by decide, by decide⟩,
      Fin.forall_fin_two.mpr ⟨by decide, by decide⟩⟩

private lemma siegelThreeFlip_sq :
    Matrix.of ![![(-1 : ℤ), 0, 0], ![0, 1, 0], ![0, 0, 1]] *
      Matrix.of ![![(-1 : ℤ), 0, 0], ![0, 1, 0], ![0, 0, 1]] = 1 := by
  ext i j
  fin_cases i
  all_goals fin_cases j
  all_goals decide

/-- Sign-flip matrix `diag(-1, 1, 1) ∈ GL(3, ℤ)` generating a Voronoi wall reflection in
genus `3`. -/
def siegelThreeFlip : Matrix.GeneralLinearGroup (Fin 3) ℤ where
  val := Matrix.of ![![-1, 0, 0], ![0, 1, 0], ![0, 0, 1]]
  inv := Matrix.of ![![-1, 0, 0], ![0, 1, 0], ![0, 0, 1]]
  val_inv := by exact siegelThreeFlip_sq
  inv_val := by exact siegelThreeFlip_sq

/-- Order-`4` complex-unitary diagonal stabilizer `diag(1, i) ∈ GL(2, ℤ[i])` in Type A rank `2`. -/
def unitaryPhaseTurn : Matrix.GeneralLinearGroup (Fin 2) GaussianInt where
  val := Matrix.of ![![⟨1, 0⟩, ⟨0, 0⟩], ![⟨0, 0⟩, ⟨0, 1⟩]]
  inv := Matrix.of ![![⟨1, 0⟩, ⟨0, 0⟩], ![⟨0, 0⟩, ⟨0, -1⟩]]
  val_inv := by
    apply Matrix.ext
    intro i j
    fin_cases i
    all_goals fin_cases j
    all_goals
      dsimp
      apply Zsqrtd.ext
      all_goals simp [Matrix.mul_apply, Fin.sum_univ_two, Zsqrtd.re_mul, Zsqrtd.im_mul]
  inv_val := by
    apply Matrix.ext
    intro i j
    fin_cases i
    all_goals fin_cases j
    all_goals
      dsimp
      apply Zsqrtd.ext
      all_goals simp [Matrix.mul_apply, Fin.sum_univ_two, Zsqrtd.re_mul, Zsqrtd.im_mul]

/-- Closed `2`-cone Voronoi fan `{σ_+, σ_-}` in genus `n = 2` (`Sym_2(ℤ)`). -/
def siegelTwoFan : ToroidalConeFan ℤ 2 2 3 where
  cone
    | 0 => siegelTwoCone
    | 1 => siegelFlipCone
  transition
    | 0, 0 => 1
    | 0, 1 => siegelTwoFlip
    | 1, 0 => siegelTwoFlip
    | 1, 1 => 1

/-- Closed `2`-cone Voronoi fan in genus `n = 3` (`Sym_3(ℤ)`). -/
def siegelThreeFan : ToroidalConeFan ℤ 3 2 6 where
  cone
    | 0 => siegelThreeCone
    | 1 => actConeChart siegelThreeFlip siegelThreeCone
  transition
    | 0, 0 => 1
    | 0, 1 => siegelThreeFlip
    | 1, 0 => siegelThreeFlip
    | 1, 1 => 1

/-- Closed `2`-cone Type A unitary Hermitian fan over `GaussianInt` (`ℤ[i]`). -/
def unitaryTwoFan : ToroidalConeFan GaussianInt 2 2 4 where
  cone
    | 0 => unitaryTwoCone
    | 1 => actConeChart unitaryPhaseTurn unitaryTwoCone
  transition
    | 0, 0 => 1
    | 0, 1 => unitaryPhaseTurn
    | 1, 0 => unitaryPhaseTurn⁻¹
    | 1, 1 => 1

/-- Equivariance and unimodularity of `siegelTwoFan` in genus `n = 2`. -/
theorem isEquivariantFan_siegelTwoFan : IsEquivariantFan siegelTwoLattice siegelTwoFan := by
  have hflip2 : siegelTwoFlip * siegelTwoFlip = 1 := by
    ext i j
    fin_cases i
    all_goals fin_cases j
    all_goals decide
  refine ⟨Fin.forall_fin_two.mpr isUnimodular_siegelTwoCones,
    Fin.forall_fin_two.mpr ⟨rfl, rfl⟩, fun α β γ ↦ ?_, fun α β ↦ ?_⟩
  · fin_cases α
    all_goals fin_cases β
    all_goals fin_cases γ
    all_goals simp [siegelTwoFan, hflip2]
  · fin_cases α
    all_goals fin_cases β
    all_goals simp [siegelTwoFan, siegelFlipCone, ← actConeChart_mul, hflip2]

/-- Equivariance and unimodularity of `siegelThreeFan` in genus `n = 3`. -/
theorem isEquivariantFan_siegelThreeFan : IsEquivariantFan siegelThreeLattice siegelThreeFan := by
  have hflip3 : siegelThreeFlip * siegelThreeFlip = 1 := by
    ext i j
    fin_cases i
    all_goals fin_cases j
    all_goals decide
  refine ⟨Fin.forall_fin_two.mpr ⟨isUnimodular_siegelThreeCone,
      isUnimodular_siegelThreeCone.actConeChart siegelThreeFlip⟩,
    Fin.forall_fin_two.mpr ⟨rfl, rfl⟩, fun α β γ ↦ ?_, fun α β ↦ ?_⟩
  · fin_cases α
    all_goals fin_cases β
    all_goals fin_cases γ
    all_goals simp [siegelThreeFan, hflip3]
  · fin_cases α
    all_goals fin_cases β
    all_goals simp [siegelThreeFan, ← actConeChart_mul, hflip3]

/-- Equivariance and unimodularity of `unitaryTwoFan` over `GaussianInt`. -/
theorem isEquivariantFan_unitaryTwoFan : IsEquivariantFan unitaryTwoLattice unitaryTwoFan := by
  refine ⟨Fin.forall_fin_two.mpr ⟨isUnimodular_unitaryTwoCone,
      isUnimodular_unitaryTwoCone.actConeChart unitaryPhaseTurn⟩,
    Fin.forall_fin_two.mpr ⟨rfl, rfl⟩, fun α β γ ↦ ?_, fun α β ↦ ?_⟩
  · fin_cases α
    all_goals fin_cases β
    all_goals fin_cases γ
    all_goals simp [unitaryTwoFan]
  · fin_cases α
    all_goals fin_cases β
    all_goals simp [unitaryTwoFan, ← actConeChart_mul]

/-! ### 7. Genuine Sharpness Counterexamples: Non-Unimodular Cone and Boundary Indefiniteness -/

/-- Three primitive rank-one positive semidefinite rays `e_0 e_0^T`, `e_1 e_1^T`, and
`(e_0 + 2 e_1)(e_0 + 2 e_1)^T` in `Sym_2(ℤ)` spanning an index-`2` (`A_1`-singular) rational cone
requiring barycentric unimodular subdivision in Faltings--Chai (1990, Ch. V, Section 1). -/
def singularTwoRays : Fin 3 → Matrix (Fin 2) (Fin 2) ℤ
  | 0 => rankOneRay ![1, 0]
  | 1 => rankOneRay ![0, 1]
  | 2 => rankOneRay ![1, 2]

/-- Sharpness of the saturation / unimodularity requirement: every ray in `singularTwoRays` is
Hermitian and the three rays are `ℤ`-linearly independent, yet NO integral dual basis `dualBase`
makes `⟨singularTwoRays, dualBase⟩` unimodular in `siegelTwoLattice`. -/
theorem not_isUnimodular_singularTwoRays :
    (∀ a : Fin 3, (singularTwoRays a).IsHermitian) ∧
      LinearIndependent ℤ singularTwoRays ∧
      ∀ dualBase : Fin 3 → Matrix (Fin 2) (Fin 2) ℤ,
        ¬ IsUnimodularChart siegelTwoLattice ⟨singularTwoRays, dualBase⟩ := by
  refine ⟨Fin.forall_fin_succ.mpr ⟨isHermitian_rankOneRay _,
      Fin.forall_fin_two.mpr ⟨isHermitian_rankOneRay _, isHermitian_rankOneRay _⟩⟩,
    ?_, fun dualBase huni ↦ ?_⟩
  · rw [Fintype.linearIndependent_iff]
    intro c hc
    have h00 := congr_fun (congr_fun hc 0) 0
    simp only [Fin.sum_univ_three, Matrix.add_apply, Matrix.smul_apply, Matrix.zero_apply,
      smul_eq_mul, singularTwoRays, rankOneRay_apply] at h00
    have h01 := congr_fun (congr_fun hc 0) 1
    simp only [Fin.sum_univ_three, Matrix.add_apply, Matrix.smul_apply, Matrix.zero_apply,
      smul_eq_mul, singularTwoRays, rankOneRay_apply] at h01
    have h11 := congr_fun (congr_fun hc 1) 1
    simp only [Fin.sum_univ_three, Matrix.add_apply, Matrix.smul_apply, Matrix.zero_apply,
      smul_eq_mul, singularTwoRays, rankOneRay_apply] at h11
    change c 0 * (1 * 1) + c 1 * (0 * 0) + c 2 * (1 * 1) = 0 at h00
    change c 0 * (1 * 0) + c 1 * (0 * 1) + c 2 * (1 * 2) = 0 at h01
    change c 0 * (0 * 0) + c 1 * (1 * 1) + c 2 * (2 * 2) = 0 at h11
    have hc0 : c 0 = 0 := by omega
    have hc1 : c 1 = 0 := by omega
    have hc2 : c 2 = 0 := by omega
    exact Fin.forall_fin_succ.mpr ⟨hc0, Fin.forall_fin_two.mpr ⟨hc1, hc2⟩⟩
  · have e0 : dualBase 2 0 0 = 0 := by
      simpa [cuspPairing, siegelTwoLattice, singularTwoRays, rankOneRay,
        Matrix.trace, Fin.sum_univ_two, Matrix.mul_apply, Function.swap] using huni.2 0 2
    have e1 : dualBase 2 1 1 = 0 := by
      simpa [cuspPairing, siegelTwoLattice, singularTwoRays, rankOneRay,
        Matrix.trace, Fin.sum_univ_two, Matrix.mul_apply, Function.swap] using huni.2 1 2
    have e2 : dualBase 2 0 0 + 2 * dualBase 2 1 0 +
        (2 * dualBase 2 0 1 + 4 * dualBase 2 1 1) = 1 := by
      simpa [cuspPairing, siegelTwoLattice, singularTwoRays, rankOneRay,
        Matrix.trace, Fin.sum_univ_two, Matrix.mul_apply, Function.swap] using huni.2 2 2
    omega

/-- Indefinite character matrix `[[1, -3], [0, 1]]` strictly positive on the Levi face `τ_{01}` yet
negative (`-1 < 0`) on `(e_0 + e_1)(e_0 + e_1)^T`. -/
def indefiniteBoundaryMatrix : Matrix (Fin 2) (Fin 2) ℤ :=
  Matrix.of ![![1, -3], ![0, 1]]

/-- Sharpness of cone-dual positivity across faces `τ ≼ σ`: strict interior positivity on the
`2`-dimensional Levi boundary face `faceChart siegelTwoCone leviFaceEmb` does
NOT imply `InDualCone` on the ambient `3`-dimensional Voronoi cone `siegelTwoCone`. -/
theorem not_inDualCone_indefiniteBoundaryMatrix :
    InInteriorCone siegelTwoLattice
        (faceChart siegelTwoCone leviFaceEmb) indefiniteBoundaryMatrix ∧
      ¬ InDualCone siegelTwoLattice siegelTwoCone indefiniteBoundaryMatrix := by
  refine ⟨Fin.forall_fin_two.mpr ⟨by decide, by decide⟩, fun hall ↦ ?_⟩
  have h2 := hall 2
  revert h2
  decide

end NumberTheory.ShimuraVarieties

end
