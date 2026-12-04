module

public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Data.Rat.Defs
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.Topology.Instances.Rat
public import Mathlib.Topology.Order.Basic

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Ring.Pow
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Data.Fintype.Card
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Local Hermitian Representation Densities and Braun's Rationality Theorem

Modular congruence representation counts, elementary fiber-scaling stationarity for normalized
local densities, split swap-ring $\mathrm{GL}_n$ bijections with unconditional prime-power Hensel
fiber scaling, Braun's rational Euler factor at split and inert places, determinant-valuation
corrections, concrete modular realizations, and sharpness counterexamples for Hermitian forms over
commutative rings with involution.

## References

- H. Braun, *Zur Theorie der hermiteschen Formen*, Abh. Math. Sem. Univ. Hamburg 14 (1941), 61–150.
- G. Shimura, *Euler Products and Eisenstein Series*, CBMS Reg. Conf. Ser. Math. 93, AMS, 1997.
-/

@[expose] public section

namespace NumberTheory.Automorphic.HermitianLocalDensity

open Filter Finset Matrix Topology

/-! ### 1. Hermitian Gram Maps and Modular Congruence Representation Counts -/

section HermGram

/-- The $\sigma$-conjugate transpose $X^{\sigma\mathsf{T}}$ of a matrix $X$ over $R$. -/
def sigmaConjTranspose {m n R : Type*} [Semiring R] (σ : R →+* R) (X : Matrix m n R) :
    Matrix n m R := (X.map σ).transpose
/-- Entrywise evaluation of the $\sigma$-conjugate transpose. -/
@[scoped simp] theorem sigmaConjTranspose_apply {m n R : Type*} [Semiring R] (σ : R →+* R)
    (X : Matrix m n R) (i : n) (j : m) : sigmaConjTranspose σ X i j = σ (X j i) := rfl
/-- The $\sigma$-conjugate transpose of the zero matrix is zero. -/
@[scoped simp] theorem sigmaConjTranspose_zero {m n R : Type*} [Semiring R] (σ : R →+* R) :
    sigmaConjTranspose σ (0 : Matrix m n R) = 0 := Matrix.ext fun _ _ ↦ map_zero σ
/-- The $\sigma$-conjugate transpose of the identity matrix is the identity matrix. -/
@[scoped simp] theorem sigmaConjTranspose_one {n R : Type*} [Semiring R] [DecidableEq n]
    (σ : R →+* R) : sigmaConjTranspose σ (1 : Matrix n n R) = 1 := by
  ext i j
  by_cases h : j = i
  · subst h
    simp [sigmaConjTranspose]
  · have hij : i ≠ j := fun hij ↦ h hij.symm
    simp [sigmaConjTranspose, h, hij]
/-- Additivity of the $\sigma$-conjugate transpose. -/
theorem sigmaConjTranspose_add {m n R : Type*} [Semiring R] (σ : R →+* R) (X Y : Matrix m n R) :
    sigmaConjTranspose σ (X + Y) = sigmaConjTranspose σ X + sigmaConjTranspose σ Y :=
  Matrix.ext fun i j ↦ map_add σ (X j i) (Y j i)
/-- Contravariant multiplicativity $(X Y)^{\sigma\mathsf{T}} = Y^{\sigma\mathsf{T}}
X^{\sigma\mathsf{T}}$ over a commutative semiring. -/
theorem sigmaConjTranspose_mul {l m n R : Type*} [Fintype m] [CommSemiring R] (σ : R →+* R)
    (X : Matrix l m R) (Y : Matrix m n R) :
    sigmaConjTranspose σ (X * Y) = sigmaConjTranspose σ Y * sigmaConjTranspose σ X := by
  ext i k
  simp only [sigmaConjTranspose_apply, Matrix.mul_apply, map_sum, map_mul]
  exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
/-- Involutivity of the $\sigma$-conjugate transpose when $\sigma$ is involutive. -/
theorem sigmaConjTranspose_involutive {m n R : Type*} [Semiring R] {σ : R →+* R}
    (hσ : Function.Involutive σ) (X : Matrix m n R) :
    sigmaConjTranspose σ (sigmaConjTranspose σ X) = X := Matrix.ext fun i j ↦ hσ (X i j)
/-- Determinant of the $\sigma$-conjugate transpose of a square matrix. -/
theorem det_sigmaConjTranspose {n R : Type*} [Fintype n] [DecidableEq n] [CommRing R]
    (σ : R →+* R) (A : Matrix n n R) : (sigmaConjTranspose σ A).det = σ A.det := by
  rw [sigmaConjTranspose, Matrix.det_transpose]
  exact (RingHom.map_det σ A).symm
/-- Invertibility of the determinant is preserved by $\sigma$-conjugate transposition. -/
theorem isUnit_det_sigmaConjTranspose {n R : Type*} [Fintype n] [DecidableEq n] [CommRing R]
    (σ : R →+* R) {A : Matrix n n R} (hA : IsUnit A.det) :
    IsUnit (sigmaConjTranspose σ A).det := det_sigmaConjTranspose σ A ▸ hA.map σ

/-- Predicate that a square matrix $L$ is $\sigma$-Hermitian ($L^{\sigma\mathsf{T}} = L$). -/
def IsSigmaHermitian {n R : Type*} [Semiring R] (σ : R →+* R) (L : Matrix n n R) : Prop :=
  sigmaConjTranspose σ L = L
/-- The zero square matrix is $\sigma$-Hermitian. -/
theorem isSigmaHermitian_zero {n R : Type*} [Semiring R] (σ : R →+* R) :
    IsSigmaHermitian σ (0 : Matrix n n R) := sigmaConjTranspose_zero σ
/-- The identity square matrix is $\sigma$-Hermitian. -/
theorem isSigmaHermitian_one {n R : Type*} [Semiring R] [DecidableEq n] (σ : R →+* R) :
    IsSigmaHermitian σ (1 : Matrix n n R) := sigmaConjTranspose_one σ
/-- The sum of two $\sigma$-Hermitian matrices is $\sigma$-Hermitian. -/
theorem IsSigmaHermitian.add {n R : Type*} [Semiring R] {σ : R →+* R} {L₁ L₂ : Matrix n n R}
    (h₁ : IsSigmaHermitian σ L₁) (h₂ : IsSigmaHermitian σ L₂) : IsSigmaHermitian σ (L₁ + L₂) := by
  rw [IsSigmaHermitian, sigmaConjTranspose_add, h₁, h₂]
/-- Any diagonal matrix with $\sigma$-fixed diagonal entries is $\sigma$-Hermitian. -/
theorem isSigmaHermitian_diagonal {n R : Type*} [Semiring R] [DecidableEq n] (σ : R →+* R)
    {d : n → R} (hd : ∀ i, σ (d i) = d i) : IsSigmaHermitian σ (Matrix.diagonal d) := by
  ext i j
  by_cases h : j = i
  · subst h
    simp [sigmaConjTranspose, hd]
  · have hij : i ≠ j := fun hij ↦ h hij.symm
    simp [sigmaConjTranspose, h, hij]

/-- The $\sigma$-Hermitian Gram map $H_L(X) = X^{\sigma\mathsf{T}} L X$. -/
def hermGram {R : Type*} [CommRing R] (σ : R →+* R) {mV m : ℕ} (L : Matrix (Fin mV) (Fin mV) R)
    (X : Matrix (Fin mV) (Fin m) R) : Matrix (Fin m) (Fin m) R := (X.map σ).transpose * L * X
/-- Evaluating the $\sigma$-Hermitian Gram map on the zero matrix yields zero. -/
@[scoped simp] theorem hermGram_zero {R : Type*} [CommRing R] (σ : R →+* R) {mV m : ℕ}
    (L : Matrix (Fin mV) (Fin mV) R) : hermGram σ L (0 : Matrix (Fin mV) (Fin m) R) = 0 := by
  simp [hermGram]
/-- Evaluating the $\sigma$-Hermitian Gram map on the identity matrix recovers $L$. -/
@[scoped simp] theorem hermGram_one {R : Type*} [CommRing R] (σ : R →+* R) {mV : ℕ}
    (L : Matrix (Fin mV) (Fin mV) R) : hermGram σ L (1 : Matrix (Fin mV) (Fin mV) R) = L := by
  change sigmaConjTranspose σ 1 * L * 1 = L
  rw [sigmaConjTranspose_one, Matrix.one_mul, Matrix.mul_one]

/-- Functoriality of the $\sigma$-Hermitian Gram map: $H_L(X Y) = H_{H_L(X)}(Y)$. -/
theorem hermGram_mul {R : Type*} [CommRing R] (σ : R →+* R) {mV m k : ℕ}
    (L : Matrix (Fin mV) (Fin mV) R) (X : Matrix (Fin mV) (Fin m) R)
    (Y : Matrix (Fin m) (Fin k) R) : hermGram σ L (X * Y) = hermGram σ (hermGram σ L X) Y := by
  change sigmaConjTranspose σ (X * Y) * L * (X * Y) =
    sigmaConjTranspose σ Y * (sigmaConjTranspose σ X * L * X) * Y
  simp only [sigmaConjTranspose_mul, Matrix.mul_assoc]

/-- If $L$ is $\sigma$-Hermitian and $\sigma$ is involutive, then $H_L(X)$ is $\sigma$-Hermitian. -/
theorem IsSigmaHermitian.hermGram {R : Type*} [CommRing R] {σ : R →+* R}
    (hσ : Function.Involutive σ) {mV m : ℕ} {L : Matrix (Fin mV) (Fin mV) R}
    (hL : IsSigmaHermitian σ L) (X : Matrix (Fin mV) (Fin m) R) :
    IsSigmaHermitian σ (hermGram σ L X) := by
  have hEq : sigmaConjTranspose σ L = L := hL
  change sigmaConjTranspose σ (sigmaConjTranspose σ X * L * X) = sigmaConjTranspose σ X * L * X
  rw [sigmaConjTranspose_mul, sigmaConjTranspose_mul, sigmaConjTranspose_involutive hσ, hEq,
    ← Matrix.mul_assoc]

/-- Determinant norm-multiplicativity $\det H_L(X) = \sigma(\det X)\,\det L\,\det X$. -/
theorem det_hermGram_eq {R : Type*} [CommRing R] (σ : R →+* R) {n : ℕ}
    (L X : Matrix (Fin n) (Fin n) R) : (hermGram σ L X).det = σ X.det * L.det * X.det := by
  change (sigmaConjTranspose σ X * L * X).det = σ X.det * L.det * X.det
  rw [Matrix.det_mul, Matrix.det_mul, det_sigmaConjTranspose]
/-- Unimodular congruence preserves determinant invertibility. -/
theorem isUnit_det_hermGram {R : Type*} [CommRing R] (σ : R →+* R) {n : ℕ}
    {L U : Matrix (Fin n) (Fin n) R} (hL : IsUnit L.det) (hU : IsUnit U.det) :
    IsUnit (hermGram σ L U).det := det_hermGram_eq σ L U ▸ ((hU.map σ).mul hL).mul hU

/-- Modular congruence representation set $\{X \mid H_L(X) = M\}$. -/
def repSet {R : Type*} [CommRing R] (σ : R →+* R) {mV m : ℕ} (L : Matrix (Fin mV) (Fin mV) R)
    (M : Matrix (Fin m) (Fin m) R) : Set (Matrix (Fin mV) (Fin m) R) := {X | hermGram σ L X = M}
/-- Membership in the modular congruence representation set. -/
@[scoped simp] theorem mem_repSet {R : Type*} [CommRing R] (σ : R →+* R) {mV m : ℕ}
    (L : Matrix (Fin mV) (Fin mV) R) (M : Matrix (Fin m) (Fin m) R)
    (X : Matrix (Fin mV) (Fin m) R) : X ∈ repSet σ L M ↔ hermGram σ L X = M := Iff.rfl
/-- Finite congruence representation set of $M$ by $L$ over a finite commutative ring $R$. -/
def repFinset {R : Type*} [CommRing R] [Fintype R] [DecidableEq R] (σ : R →+* R) {mV m : ℕ}
    (L : Matrix (Fin mV) (Fin mV) R) (M : Matrix (Fin m) (Fin m) R) :
    Finset (Matrix (Fin mV) (Fin m) R) := Finset.univ.filter fun X ↦ hermGram σ L X = M
/-- Membership in the finite congruence representation `Finset`. -/
@[scoped simp] theorem mem_repFinset {R : Type*} [CommRing R] [Fintype R] [DecidableEq R]
    (σ : R →+* R) {mV m : ℕ} (L : Matrix (Fin mV) (Fin mV) R) (M : Matrix (Fin m) (Fin m) R)
    (X : Matrix (Fin mV) (Fin m) R) : X ∈ repFinset σ L M ↔ hermGram σ L X = M := by
  simp [repFinset]
/-- Coercion from `repFinset` to `Set` recovers `repSet`. -/
theorem coe_repFinset_eq_repSet {R : Type*} [CommRing R] [Fintype R] [DecidableEq R]
    (σ : R →+* R) {mV m : ℕ} (L : Matrix (Fin mV) (Fin mV) R) (M : Matrix (Fin m) (Fin m) R) :
    (repFinset σ L M : Set (Matrix (Fin mV) (Fin m) R)) = repSet σ L M :=
  Set.ext fun X ↦ by simp [mem_repFinset, mem_repSet]
/-- Cardinality of the modular congruence representation set $\{X \mid H_L(X) = M\}$. -/
def repCount {R : Type*} [CommRing R] [Fintype R] [DecidableEq R] (σ : R →+* R) {mV m : ℕ}
    (L : Matrix (Fin mV) (Fin mV) R) (M : Matrix (Fin m) (Fin m) R) : ℕ := (repFinset σ L M).card
/-- The zero matrix represents the zero target matrix for any $L$. -/
theorem zero_mem_repFinset_zero {R : Type*} [CommRing R] [Fintype R] [DecidableEq R]
    (σ : R →+* R) {mV m : ℕ} (L : Matrix (Fin mV) (Fin mV) R) :
    (0 : Matrix (Fin mV) (Fin m) R) ∈ repFinset σ L 0 := by rw [mem_repFinset, hermGram_zero]
/-- The zero target matrix always has strictly positive representation count. -/
theorem repCount_zero_pos {R : Type*} [CommRing R] [Fintype R] [DecidableEq R] (σ : R →+* R)
    {mV m : ℕ} (L : Matrix (Fin mV) (Fin mV) R) :
    0 < repCount σ L (0 : Matrix (Fin m) (Fin m) R) :=
  Finset.card_pos.mpr ⟨0, zero_mem_repFinset_zero σ L⟩

/-- Fiber partition law: summing `repCount σ L M` over all $M$ yields $|R|^{m_V m}$. -/
theorem sum_repCount_eq_card_pow {R : Type*} [CommRing R] [Fintype R] [DecidableEq R]
    (σ : R →+* R) {mV m : ℕ} (L : Matrix (Fin mV) (Fin mV) R) :
    (∑ M : Matrix (Fin m) (Fin m) R, repCount σ L M) = Fintype.card R ^ (mV * m) := by
  have hdisj : ((Finset.univ : Finset (Matrix (Fin m) (Fin m) R)) :
      Set (Matrix (Fin m) (Fin m) R)).PairwiseDisjoint (fun M ↦ repFinset σ L M) := by
    intro M₁ _ M₂ _ hne
    change Disjoint (repFinset σ L M₁) (repFinset σ L M₂)
    rw [Finset.disjoint_left]
    intro X h₁ h₂
    rw [mem_repFinset] at h₁ h₂
    exact hne (h₁.symm.trans h₂)
  have hunion :
      Finset.univ.biUnion (fun M : Matrix (Fin m) (Fin m) R ↦ repFinset σ L M) = Finset.univ := by
    ext X
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, iff_true]
    exact ⟨hermGram σ L X, (mem_repFinset σ L (hermGram σ L X) X).mpr rfl⟩
  have hcard := Finset.card_biUnion hdisj
  have hmat : Fintype.card (Matrix (Fin mV) (Fin m) R) = Fintype.card R ^ (mV * m) := by
    change Fintype.card (Fin mV → Fin m → R) = Fintype.card R ^ (mV * m)
    rw [Fintype.card_fun, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, ← pow_mul, mul_comm]
  rw [hunion, Finset.card_univ, hmat] at hcard
  exact hcard.symm

/-- Unimodular inversion identity for `hermGram` under a nonsingular matrix $U$ (`IsUnit U.det`). -/
theorem hermGram_nonsing_inv {R : Type*} [CommRing R] (σ : R →+* R) {n : ℕ}
    (L : Matrix (Fin n) (Fin n) R) {U : Matrix (Fin n) (Fin n) R} (hU : IsUnit U.det) :
    hermGram σ (hermGram σ L U) U⁻¹ = L := by
  rw [← hermGram_mul, Matrix.mul_nonsing_inv U hU, hermGram_one]

/-- Left unimodular congruence invariance of modular representation counts (`IsUnit U.det`). -/
theorem repCount_congr_source {R : Type*} [CommRing R] [Fintype R] [DecidableEq R]
    (σ : R →+* R) {mV m : ℕ} (L : Matrix (Fin mV) (Fin mV) R) (M : Matrix (Fin m) (Fin m) R)
    {U : Matrix (Fin mV) (Fin mV) R} (hU : IsUnit U.det) :
    repCount σ (hermGram σ L U) M = repCount σ L M := by
  simp only [repCount]
  refine Finset.card_bij (fun X _ ↦ U * X) ?_ ?_ ?_
  · intro X hX
    rw [mem_repFinset] at hX ⊢
    rwa [← hermGram_mul] at hX
  · intro X₁ _ X₂ _ hEq
    simpa [← Matrix.mul_assoc, Matrix.nonsing_inv_mul U hU] using congrArg (U⁻¹ * ·) hEq
  · intro Y hY
    refine ⟨U⁻¹ * Y, ?_, by rw [← Matrix.mul_assoc, Matrix.mul_nonsing_inv U hU, Matrix.one_mul]⟩
    rw [mem_repFinset] at hY ⊢
    rwa [← hermGram_mul, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv U hU, Matrix.one_mul]

/-- Right unimodular congruence invariance of modular representation counts (`IsUnit V.det`). -/
theorem repCount_congr_target {R : Type*} [CommRing R] [Fintype R] [DecidableEq R]
    (σ : R →+* R) {mV m : ℕ} (L : Matrix (Fin mV) (Fin mV) R) (M : Matrix (Fin m) (Fin m) R)
    {V : Matrix (Fin m) (Fin m) R} (hV : IsUnit V.det) :
    repCount σ L (hermGram σ M V) = repCount σ L M := by
  simp only [repCount]
  refine Finset.card_bij (fun X _ ↦ X * V⁻¹) ?_ ?_ ?_
  · intro X hX
    rw [mem_repFinset] at hX ⊢
    rw [hermGram_mul, hX, hermGram_nonsing_inv σ M hV]
  · intro X₁ _ X₂ _ hEq
    simpa [Matrix.mul_assoc, Matrix.nonsing_inv_mul V hV] using congrArg (· * V) hEq
  · intro Y hY
    refine ⟨Y * V, ?_, by rw [Matrix.mul_assoc, Matrix.mul_nonsing_inv V hV, Matrix.mul_one]⟩
    rw [mem_repFinset] at hY ⊢
    rw [hermGram_mul, hY]

/-- Two-sided unimodular congruence invariance under $(L, M) \mapsto (H_L(U), H_M(V))$. -/
theorem repCount_congr_both {R : Type*} [CommRing R] [Fintype R] [DecidableEq R]
    (σ : R →+* R) {mV m : ℕ} (L : Matrix (Fin mV) (Fin mV) R) (M : Matrix (Fin m) (Fin m) R)
    {U : Matrix (Fin mV) (Fin mV) R} {V : Matrix (Fin m) (Fin m) R} (hU : IsUnit U.det)
    (hV : IsUnit V.det) : repCount σ (hermGram σ L U) (hermGram σ M V) = repCount σ L M := by
  rw [repCount_congr_source σ L (hermGram σ M V) hU, repCount_congr_target σ L M hV]

end HermGram

/-! ### 2. Level-$d$ Densities, Determinant Valuation, and Fiber-Scaling Stationarity -/

section HenselStationarity

/-- Level-$d$ Hermitian representation density $(q : \mathbb{Q})^{-d m (2 m_V - m)} N_d$. -/
def levelDensity (q d mV m Nd : ℕ) : ℚ :=
  (q : ℚ) ^ (-((d : ℤ) * (m : ℤ) * (2 * (mV : ℤ) - (m : ℤ)))) * (Nd : ℚ)
/-- Evaluating `levelDensity` at count zero yields zero. -/
@[scoped simp] theorem levelDensity_zero_count (q d mV m : ℕ) : levelDensity q d mV m 0 = 0 := by
  simp [levelDensity]
/-- Natural-exponent inverse-power form of `levelDensity` when $m \le 2 m_V$. -/
theorem levelDensity_eq_inv_pow {q d mV m Nd : ℕ} (hm : m ≤ 2 * mV) :
    levelDensity q d mV m Nd = ((q : ℚ) ^ (d * m * (2 * mV - m)))⁻¹ * (Nd : ℚ) := by
  rw [levelDensity, zpow_neg, ← zpow_natCast]
  congr 3
  push_cast [Nat.cast_sub hm]
  ring
/-- Division form of `levelDensity` under the dimension guard $m \le 2 m_V$. -/
theorem levelDensity_eq_div_pow {q d mV m Nd : ℕ} (hm : m ≤ 2 * mV) :
    levelDensity q d mV m Nd = (Nd : ℚ) / (q : ℚ) ^ (d * m * (2 * mV - m)) := by
  rw [levelDensity_eq_inv_pow hm, inv_mul_eq_div]
/-- Nonnegativity of `levelDensity` for any residue cardinality $q$ and count $N_d$. -/
theorem levelDensity_nonneg (q d mV m Nd : ℕ) : 0 ≤ levelDensity q d mV m Nd :=
  mul_nonneg (zpow_nonneg (Nat.cast_nonneg q) _) (Nat.cast_nonneg Nd)
/-- Strict positivity of `levelDensity` when $2 \le q$ and $0 < N_d$. -/
theorem levelDensity_pos {q d mV m Nd : ℕ} (hq : 2 ≤ q) (hN : 0 < Nd) :
    0 < levelDensity q d mV m Nd :=
  mul_pos (zpow_pos (by exact_mod_cast Nat.lt_of_lt_of_le (by decide : 0 < 2) hq) _)
    (Nat.cast_pos.mpr hN)

/-- Two-sided unimodular congruence invariance of `levelDensity` applied to `repCount`. -/
theorem levelDensity_repCount_congr {R : Type*} [CommRing R] [Fintype R] [DecidableEq R]
    (σ : R →+* R) (q d : ℕ) {mV m : ℕ} (L : Matrix (Fin mV) (Fin mV) R)
    (M : Matrix (Fin m) (Fin m) R) {U : Matrix (Fin mV) (Fin mV) R} {V : Matrix (Fin m) (Fin m) R}
    (hU : IsUnit U.det) (hV : IsUnit V.det) :
    levelDensity q d mV m (repCount σ (hermGram σ L U) (hermGram σ M V)) =
      levelDensity q d mV m (repCount σ L M) := by rw [repCount_congr_both σ L M hU hV]

/-- The $p$-adic determinant valuation $\mathrm{ord}_p(\det M_v)$ of an integral matrix $M_v$. -/
def detOrd (p : ℕ) {m : ℕ} (Mv : Matrix (Fin m) (Fin m) ℤ) : ℕ := Mv.det.natAbs.factorization p
/-- Smooth Hensel threshold $2\,\mathrm{ord}_p(\det M_v) + 1$ of an integral target $M_v$. -/
def henselThreshold (p : ℕ) {m : ℕ} (Mv : Matrix (Fin m) (Fin m) ℤ) : ℕ := 2 * detOrd p Mv + 1
/-- The Hensel lifting threshold is always at least $1$. -/
theorem one_le_henselThreshold (p : ℕ) {m : ℕ} (Mv : Matrix (Fin m) (Fin m) ℤ) :
    1 ≤ henselThreshold p Mv := Nat.le_add_left 1 (2 * detOrd p Mv)

/-- Exact prime-power divisibility characterization of `detOrd p Mv` when $\det M_v \ne 0$. -/
theorem pow_detOrd_dvd_and_not_succ_dvd {p m : ℕ} (hp : p.Prime) {Mv : Matrix (Fin m) (Fin m) ℤ}
    (hdet : Mv.det ≠ 0) :
    ((p : ℤ) ^ detOrd p Mv) ∣ Mv.det ∧ ¬ (((p : ℤ) ^ (detOrd p Mv + 1)) ∣ Mv.det) := by
  have hdvd : p ^ detOrd p Mv ∣ Mv.det.natAbs := Nat.ordProj_dvd Mv.det.natAbs p
  refine ⟨Int.natCast_dvd.mpr (by simpa [Nat.cast_pow] using hdvd), fun hsucc ↦ ?_⟩
  exact Nat.pow_succ_factorization_not_dvd (Int.natAbs_ne_zero.mpr hdet) hp
    (by exact_mod_cast Int.natCast_dvd.mp hsucc)

/-- If $p \nmid \det M_v$ and $\det M_v \ne 0$, then `detOrd = 0` and `henselThreshold = 1`. -/
theorem detOrd_eq_zero_of_not_dvd {p m : ℕ} (hp : p.Prime) {Mv : Matrix (Fin m) (Fin m) ℤ}
    (hdet : Mv.det ≠ 0) (hndvd : ¬ ((p : ℤ) ∣ Mv.det)) :
    detOrd p Mv = 0 ∧ henselThreshold p Mv = 1 := by
  have h0 : detOrd p Mv = 0 := by
    by_contra hne
    exact hndvd (dvd_trans (dvd_pow_self (p : ℤ) hne)
      (pow_detOrd_dvd_and_not_succ_dvd hp hdet).1)
  exact ⟨h0, by simp [henselThreshold, h0]⟩

/-- Integral unimodular congruence preserves nonsingularity, `detOrd`, and `henselThreshold`. -/
theorem detOrd_hermGram_unimod {p m : ℕ} {Mv U : Matrix (Fin m) (Fin m) ℤ}
    (hdet : Mv.det ≠ 0) (hU : IsUnit U.det) :
    (hermGram (RingHom.id ℤ) Mv U).det ≠ 0 ∧
      detOrd p (hermGram (RingHom.id ℤ) Mv U) = detOrd p Mv ∧
      henselThreshold p (hermGram (RingHom.id ℤ) Mv U) = henselThreshold p Mv := by
  have hUabs : U.det.natAbs = 1 := Int.isUnit_iff_natAbs_eq.mp hU
  have hdet' : (hermGram (RingHom.id ℤ) Mv U).det.natAbs = Mv.det.natAbs := by
    rw [det_hermGram_eq, RingHom.id_apply, Int.natAbs_mul, Int.natAbs_mul, hUabs, one_mul, mul_one]
  have hOrd : detOrd p (hermGram (RingHom.id ℤ) Mv U) = detOrd p Mv := by simp [detOrd, hdet']
  exact ⟨Int.natAbs_ne_zero.mp (hdet' ▸ Int.natAbs_ne_zero.mpr hdet), hOrd,
    by simp [henselThreshold, hOrd]⟩

/-- Single-step Hensel stationarity when $N_{d+1} = q^{m(2 m_V - m)} N_d$ ($2 \le q$). -/
theorem levelDensity_succ_of_fiber_scale {q d mV m : ℕ} (hq : 2 ≤ q) (hm : m ≤ 2 * mV)
    {N : ℕ → ℕ} (hstep : N (d + 1) = q ^ (m * (2 * mV - m)) * N d) :
    levelDensity q (d + 1) mV m (N (d + 1)) = levelDensity q d mV m (N d) := by
  have hq0 : (q : ℚ) ≠ 0 := by
    exact_mod_cast Nat.ne_of_gt (Nat.lt_of_lt_of_le (by decide : 0 < 2) hq)
  rw [levelDensity_eq_div_pow hm, levelDensity_eq_div_pow hm, hstep]
  have hexp : (d + 1) * m * (2 * mV - m) = m * (2 * mV - m) + d * m * (2 * mV - m) := by ring
  rw [hexp, pow_add, Nat.cast_mul, Nat.cast_pow, mul_div_mul_left _ _ (pow_ne_zero _ hq0)]

private theorem count_and_density_add_hensel {q e r mV m : ℕ} (hq : 2 ≤ q) (hm : m ≤ 2 * mV)
    {N : ℕ → ℕ} (hstep : ∀ k, 2 * e + 1 ≤ k → N (k + 1) = q ^ (m * (2 * mV - m)) * N k) :
    N (2 * e + 1 + r) = (q ^ (m * (2 * mV - m))) ^ r * N (2 * e + 1) ∧
      levelDensity q (2 * e + 1 + r) mV m (N (2 * e + 1 + r)) =
        levelDensity q (2 * e + 1) mV m (N (2 * e + 1)) := by
  induction r with
  | zero => simp
  | succ r ih =>
    refine ⟨?_, ?_⟩
    · rw [← Nat.add_assoc, hstep (2 * e + 1 + r) (by omega), ih.1, pow_succ', mul_assoc]
    · rw [← Nat.add_assoc, levelDensity_succ_of_fiber_scale hq hm (hstep _ (by omega)), ih.2]

/-- Smooth Hensel lifting stationarity law above $2 e + 1$: count scaling and density constancy. -/
theorem count_and_density_of_hensel {q e : ℕ} (d : ℕ) {mV m : ℕ} (hq : 2 ≤ q) (hm : m ≤ 2 * mV)
    (hd : 2 * e + 1 ≤ d) {N : ℕ → ℕ}
    (hstep : ∀ k, 2 * e + 1 ≤ k → N (k + 1) = q ^ (m * (2 * mV - m)) * N k) :
    N d = (q ^ (m * (2 * mV - m))) ^ (d - (2 * e + 1)) * N (2 * e + 1) ∧
      levelDensity q d mV m (N d) = levelDensity q (2 * e + 1) mV m (N (2 * e + 1)) := by
  have hEq : d = 2 * e + 1 + (d - (2 * e + 1)) := by omega
  obtain ⟨hc, hd'⟩ := count_and_density_add_hensel (r := d - (2 * e + 1)) hq hm hstep
  exact ⟨by rwa [← hEq] at hc, by rwa [← hEq] at hd'⟩

/-- Stabilized `Filter.Tendsto` convergence along `Filter.atTop` above $2 e + 1$. -/
theorem tendsto_levelDensity_of_hensel {q e mV m : ℕ} (hq : 2 ≤ q) (hm : m ≤ 2 * mV)
    {N : ℕ → ℕ} (hstep : ∀ k, 2 * e + 1 ≤ k → N (k + 1) = q ^ (m * (2 * mV - m)) * N k) :
    Filter.Tendsto (fun d ↦ levelDensity q d mV m (N d)) Filter.atTop
      (nhds (levelDensity q (2 * e + 1) mV m (N (2 * e + 1)))) :=
  tendsto_atTop_of_eventually_const fun d hd ↦ (count_and_density_of_hensel d hq hm hd hstep).2

/-- Stabilized `Filter.Tendsto` convergence for nonsingular $M_v$ ($\det M_v \ne 0$) above
`henselThreshold p Mv`. -/
theorem tendsto_levelDensity_threshold {p mV m : ℕ} (hp : p.Prime) (hm : m ≤ 2 * mV)
    {Mv : Matrix (Fin m) (Fin m) ℤ} (hdet : Mv.det ≠ 0) {N : ℕ → ℕ}
    (hstep : ∀ k, henselThreshold p Mv ≤ k → N (k + 1) = p ^ (m * (2 * mV - m)) * N k) :
    Filter.Tendsto (fun d ↦ levelDensity p d mV m (N d)) Filter.atTop
      (nhds (levelDensity p (henselThreshold p Mv) mV m (N (henselThreshold p Mv)))) ∧
      ¬ (((p : ℤ) ^ (detOrd p Mv + 1)) ∣ Mv.det) :=
  ⟨tendsto_levelDensity_of_hensel hp.two_le hm hstep, (pow_detOrd_dvd_and_not_succ_dvd hp hdet).2⟩

/-- Hausdorff uniqueness of the stabilized local representation density limit in $\mathbb{Q}$. -/
theorem tendsto_levelDensity_unique {q mV m : ℕ} {N : ℕ → ℕ} {α₁ α₂ : ℚ}
    (h₁ : Filter.Tendsto (fun d ↦ levelDensity q d mV m (N d)) Filter.atTop (nhds α₁))
    (h₂ : Filter.Tendsto (fun d ↦ levelDensity q d mV m (N d)) Filter.atTop (nhds α₂)) :
    α₁ = α₂ := tendsto_nhds_unique h₁ h₂

end HenselStationarity

/-! ### 3. Split Swap-Ring Bijection with $\mathrm{GL}_n$ and Prime-Power Tower Convergence -/

section SplitSwapTower

/-- Coordinate-swap involution $(x, y) \mapsto (y, x)$ on a product ring $S \times S$. -/
def swapInvolution (S : Type*) [CommRing S] : (S × S) →+* (S × S) where
  toFun x := (x.2, x.1)
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

/-- Coordinate action of `swapInvolution`. -/
@[scoped simp] theorem swapInvolution_apply {S : Type*} [CommRing S] (x : S × S) :
    swapInvolution S x = (x.2, x.1) := rfl
/-- `swapInvolution` is an involutive ring endomorphism. -/
theorem swapInvolution_involutive (S : Type*) [CommRing S] :
    Function.Involutive (swapInvolution S) := fun _ ↦ Prod.ext rfl rfl
/-- Characterization of `swapInvolution`-Hermitian matrices over $S \times S$. -/
theorem isSigmaHermitian_swap_iff {S : Type*} [CommRing S] {n : ℕ}
    (L : Matrix (Fin n) (Fin n) (S × S)) :
    IsSigmaHermitian (swapInvolution S) L ↔ (L.map Prod.fst).transpose = L.map Prod.snd :=
  ⟨fun h ↦ Matrix.ext fun i j ↦ congrArg Prod.snd (congr_fun (congr_fun h i) j),
   fun h ↦ Matrix.ext fun i j ↦ Prod.ext ((congr_fun (congr_fun h j) i).symm)
     (congr_fun (congr_fun h i) j)⟩
/-- Split unitary characterization: $H_{I_n}(X) = I_n \iff X_2^{\mathsf{T}} X_1 = I_n$. -/
theorem hermGram_swap_one_eq_one_iff {S : Type*} [CommRing S] {n : ℕ}
    (X : Matrix (Fin n) (Fin n) (S × S)) :
    hermGram (swapInvolution S) (1 : Matrix (Fin n) (Fin n) (S × S)) X =
      (1 : Matrix (Fin n) (Fin n) (S × S)) ↔
      (X.map Prod.snd).transpose * X.map Prod.fst = 1 := by
  constructor
  · intro h
    ext i j
    have hij := congrArg Prod.fst (congr_fun (congr_fun h i) j)
    simp only [hermGram, Matrix.mul_one, Matrix.mul_apply, Matrix.transpose_apply,
      Matrix.map_apply, swapInvolution_apply, Prod.fst_sum, Prod.fst_mul] at hij ⊢
    rw [hij, Matrix.one_apply, Matrix.one_apply, apply_ite Prod.fst]
    rfl
  · intro h
    have hT : (X.map Prod.fst).transpose * X.map Prod.snd = 1 := by
      simpa [Matrix.transpose_mul, Matrix.transpose_transpose] using congrArg Matrix.transpose h
    ext i j
    · have hij1 := congr_fun (congr_fun h i) j
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.map_apply] at hij1
      simp only [hermGram, Matrix.mul_one, Matrix.mul_apply, Matrix.transpose_apply,
        Matrix.map_apply, swapInvolution_apply, Prod.fst_sum, Prod.fst_mul, hij1,
        Matrix.one_apply, apply_ite Prod.fst]
      rfl
    · have hij2 := congr_fun (congr_fun hT i) j
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.map_apply] at hij2
      simp only [hermGram, Matrix.mul_one, Matrix.mul_apply, Matrix.transpose_apply,
        Matrix.map_apply, swapInvolution_apply, Prod.snd_sum, Prod.snd_mul, hij2,
        Matrix.one_apply, apply_ite Prod.snd]
      rfl

/-- Canonical equivalence $\{X \in \mathrm{M}_n(S \times S) \mid H_{I_n}(X) = I_n\} \simeq
\mathrm{GL}_n(S)$ via $X \mapsto X_1$ and $g \mapsto (g, (g^{-1})^{\mathsf{T}})$. -/
def splitUnitaryEquivGL (S : Type*) [CommRing S] (n : ℕ) :
    {X : Matrix (Fin n) (Fin n) (S × S) //
      hermGram (swapInvolution S) (1 : Matrix (Fin n) (Fin n) (S × S)) X = 1} ≃ GL (Fin n) S where
  toFun X :=
    let hBA : (X.1.map Prod.snd).transpose * X.1.map Prod.fst = 1 :=
      (hermGram_swap_one_eq_one_iff X.1).mp X.2
    ⟨X.1.map Prod.fst, (X.1.map Prod.snd).transpose, mul_eq_one_comm.mp hBA, hBA⟩
  invFun g := ⟨Matrix.of fun i j ↦ (g.val i j, g.inv.transpose i j),
    (hermGram_swap_one_eq_one_iff _).mpr g.inv_val⟩
  left_inv _ := Subtype.ext (Matrix.ext fun _ _ ↦ Prod.ext rfl rfl)
  right_inv _ := Units.ext rfl
/-- First-component action of `splitUnitaryEquivGL` on a split unimodular representation. -/
@[scoped simp] theorem splitUnitaryEquivGL_val {S : Type*} [CommRing S] (n : ℕ)
    (X : {X : Matrix (Fin n) (Fin n) (S × S) //
      hermGram (swapInvolution S) (1 : Matrix (Fin n) (Fin n) (S × S)) X = 1}) :
    (splitUnitaryEquivGL S n X).val = X.1.map Prod.fst := rfl
/-- Exact representation count of the split unimodular lattice: $|\mathrm{GL}_n(S)|$. -/
theorem repCount_swap_one_eq_card_GL (S : Type*) [CommRing S] [Fintype S] [DecidableEq S] (n : ℕ) :
    repCount (swapInvolution S) (1 : Matrix (Fin n) (Fin n) (S × S))
      (1 : Matrix (Fin n) (Fin n) (S × S)) = Nat.card (GL (Fin n) S) := by
  rw [repCount, ← Fintype.card_coe, ← Nat.card_eq_fintype_card]
  have hSub :
      {X : Matrix (Fin n) (Fin n) (S × S) //
        X ∈ repFinset (swapInvolution S) (1 : Matrix (Fin n) (Fin n) (S × S)) 1} ≃
      {X : Matrix (Fin n) (Fin n) (S × S) //
        hermGram (swapInvolution S) (1 : Matrix (Fin n) (Fin n) (S × S)) X = 1} :=
    Equiv.subtypeEquivRight fun X ↦ mem_repFinset (swapInvolution S) 1 1 X
  exact Nat.card_congr (hSub.trans (splitUnitaryEquivGL S n))

private theorem zmod_pow_succ_isUnit_iff {q d : ℕ} [NeZero q] (hd : 1 ≤ d)
    (x : ZMod (q ^ (d + 1))) :
    IsUnit (ZMod.castHom (pow_dvd_pow q (Nat.le_succ d)) (ZMod (q ^ d)) x) ↔ IsUnit x := by
  let y : ZMod (q ^ d) := ZMod.castHom (pow_dvd_pow q (Nat.le_succ d)) (ZMod (q ^ d)) x
  have hyval : y.val = x.val % q ^ d := by
    have hcast : y = (x.val : ZMod (q ^ d)) := by simp [y]
    rw [hcast, ZMod.val_natCast]
  change IsUnit y ↔ IsUnit x
  rw [← ZMod.natCast_zmod_val y, ← ZMod.natCast_zmod_val x, ZMod.isUnit_iff_coprime,
    ZMod.isUnit_iff_coprime, hyval, Nat.coprime_pow_right_iff (by omega : 0 < d),
    Nat.coprime_pow_right_iff (by omega : 0 < d + 1)]
  have hg : Nat.gcd (x.val % q ^ d) q = Nat.gcd x.val q := by
    rw [Nat.gcd_comm, Nat.gcd_rec, Nat.mod_mod_of_dvd x.val (dvd_pow_self q (by omega)),
      ← Nat.gcd_rec, Nat.gcd_comm]
  simp only [Nat.Coprime, hg]

/-- Hensel fiber scaling $|\mathrm{GL}_n(\mathbb{Z}/q^{d+1}\mathbb{Z})| =
q^{n^2} |\mathrm{GL}_n(\mathbb{Z}/q^d\mathbb{Z})|$ for $2 \le q$ and $1 \le d$. -/
theorem card_GL_zmod_pow_succ {q d n : ℕ} [NeZero q] (hq : 2 ≤ q) (hd : 1 ≤ d) :
    Nat.card (GL (Fin n) (ZMod (q ^ (d + 1)))) =
      q ^ (n * n) * Nat.card (GL (Fin n) (ZMod (q ^ d))) := by
  have hqpos : 0 < q := Nat.lt_of_lt_of_le (by decide : 0 < 2) hq
  have hqdpos : 0 < q ^ d := pow_pos hqpos d
  let π : ZMod (q ^ (d + 1)) →+* ZMod (q ^ d) :=
    ZMod.castHom (pow_dvd_pow q (Nat.le_succ d)) (ZMod (q ^ d))
  let eEntry : ZMod (q ^ (d + 1)) ≃ ZMod (q ^ d) × Fin q :=
    { toFun := fun x ↦ (π x, ⟨x.val / q ^ d, by
        rw [Nat.div_lt_iff_lt_mul hqdpos, mul_comm, ← pow_succ]
        exact ZMod.val_lt x⟩)
      invFun := fun p ↦ ((p.1.val + p.2.val * q ^ d : ℕ) : ZMod (q ^ (d + 1)))
      left_inv := fun x ↦ by
        dsimp only
        have hxval : (π x).val = x.val % q ^ d := by
          have hcast : π x = (x.val : ZMod (q ^ d)) := by simp [π]
          rw [hcast, ZMod.val_natCast]
        rw [hxval, mul_comm (x.val / q ^ d), Nat.mod_add_div, ZMod.natCast_zmod_val]
      right_inv := fun ⟨a, k⟩ ↦ by
        dsimp only
        have hlt : a.val + k.val * q ^ d < q ^ (d + 1) := by
          calc
            a.val + k.val * q ^ d < q ^ d + k.val * q ^ d :=
              Nat.add_lt_add_right (ZMod.val_lt a) _
            _ = (k.val + 1) * q ^ d := by ring
            _ ≤ q * q ^ d := Nat.mul_le_mul_right _ (Nat.succ_le_of_lt k.isLt)
            _ = q ^ (d + 1) := by rw [pow_succ']
        ext
        · simp only [π, map_natCast]
          have hzero : ((q ^ d : ℕ) : ZMod (q ^ d)) = 0 := ZMod.natCast_self (q ^ d)
          rw [Nat.cast_add, Nat.cast_mul, hzero, mul_zero, add_zero, ZMod.natCast_zmod_val]
        · simp only
          rw [ZMod.val_natCast_of_lt hlt, Nat.add_mul_div_right _ _ hqdpos,
            Nat.div_eq_of_lt (ZMod.val_lt a), zero_add] }
  let eMat : Matrix (Fin n) (Fin n) (ZMod (q ^ (d + 1))) ≃
      Matrix (Fin n) (Fin n) (ZMod (q ^ d)) × Matrix (Fin n) (Fin n) (Fin q) :=
    { toFun := fun A ↦ (Matrix.of fun i j ↦ (eEntry (A i j)).1,
        Matrix.of fun i j ↦ (eEntry (A i j)).2)
      invFun := fun P ↦ Matrix.of fun i j ↦ eEntry.symm (P.1 i j, P.2 i j)
      left_inv := fun A ↦ Matrix.ext fun i j ↦ eEntry.symm_apply_apply (A i j)
      right_inv := fun P ↦ Prod.ext
        (Matrix.ext fun i j ↦ congrArg Prod.fst (eEntry.apply_symm_apply (P.1 i j, P.2 i j)))
        (Matrix.ext fun i j ↦ Fin.ext (congrArg Fin.val
          (congrArg Prod.snd (eEntry.apply_symm_apply (P.1 i j, P.2 i j))))) }
  have hDetUnit : ∀ A : Matrix (Fin n) (Fin n) (ZMod (q ^ (d + 1))),
      IsUnit A.det ↔ IsUnit (eMat A).1.det := fun A ↦ by
    have hMap : (eMat A).1 = A.map π := Matrix.ext fun _ _ ↦ rfl
    have hdetMap : (A.map π).det = π A.det := (RingHom.map_det π A).symm
    rw [hMap, hdetMap, zmod_pow_succ_isUnit_iff hd]
  let glSub (R : Type) [CommRing R] :
      GL (Fin n) R ≃ {A : Matrix (Fin n) (Fin n) R // IsUnit A.det} :=
    { toFun := fun g ↦ ⟨g.val, IsUnit.of_mul_eq_one g.inv.det
        (by rw [← Matrix.det_mul, g.val_inv, Matrix.det_one])⟩
      invFun := fun A ↦ ⟨A.1, A.1⁻¹, Matrix.mul_nonsing_inv A.1 A.2,
        Matrix.nonsing_inv_mul A.1 A.2⟩
      left_inv := fun _ ↦ Units.ext rfl
      right_inv := fun _ ↦ Subtype.ext rfl }
  let eSub : {A : Matrix (Fin n) (Fin n) (ZMod (q ^ (d + 1))) // IsUnit A.det} ≃
      {B : Matrix (Fin n) (Fin n) (ZMod (q ^ d)) // IsUnit B.det} ×
        Matrix (Fin n) (Fin n) (Fin q) :=
    { toFun := fun A ↦ (⟨(eMat A.1).1, (hDetUnit A.1).mp A.2⟩, (eMat A.1).2)
      invFun := fun P ↦ ⟨eMat.symm (P.1.1, P.2),
        (hDetUnit _).mpr (by
          rw [congrArg Prod.fst (eMat.apply_symm_apply (P.1.1, P.2))]
          exact P.1.2)⟩
      left_inv := fun A ↦ Subtype.ext (eMat.symm_apply_apply A.1)
      right_inv := fun P ↦ Prod.ext
        (by ext i j
            exact congr_fun (congr_fun
              (congrArg Prod.fst (eMat.apply_symm_apply (P.1.1, P.2))) i) j)
        (by ext i j
            exact congrArg Fin.val (congr_fun (congr_fun
              (congrArg Prod.snd (eMat.apply_symm_apply (P.1.1, P.2))) i) j)) }
  have hMatCard : Fintype.card (Matrix (Fin n) (Fin n) (Fin q)) = q ^ (n * n) := by
    change Fintype.card (Fin n → Fin n → Fin q) = q ^ (n * n)
    rw [Fintype.card_fun, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, ← pow_mul]
  rw [Nat.card_congr (glSub (ZMod (q ^ (d + 1)))), Nat.card_congr eSub, Nat.card_prod,
    ← Nat.card_congr (glSub (ZMod (q ^ d))),
    Nat.card_eq_fintype_card (α := Matrix (Fin n) (Fin n) (Fin q)), hMatCard, mul_comm]

/-- Unconditional Hensel fiber scaling for split unimodular representations over
$(\mathbb{Z}/q^d\mathbb{Z}) \times (\mathbb{Z}/q^d\mathbb{Z})$. -/
theorem repCount_swap_zmod_pow_succ {q d n : ℕ} [NeZero q] (hq : 2 ≤ q) (hd : 1 ≤ d) :
    repCount (swapInvolution (ZMod (q ^ (d + 1))))
        (1 : Matrix (Fin n) (Fin n) (ZMod (q ^ (d + 1)) × ZMod (q ^ (d + 1))))
        (1 : Matrix (Fin n) (Fin n) (ZMod (q ^ (d + 1)) × ZMod (q ^ (d + 1)))) =
      q ^ (n * (2 * n - n)) * repCount (swapInvolution (ZMod (q ^ d)))
        (1 : Matrix (Fin n) (Fin n) (ZMod (q ^ d) × ZMod (q ^ d)))
        (1 : Matrix (Fin n) (Fin n) (ZMod (q ^ d) × ZMod (q ^ d))) := by
  have hsub : 2 * n - n = n := by omega
  rw [hsub, repCount_swap_one_eq_card_GL, repCount_swap_one_eq_card_GL, card_GL_zmod_pow_succ hq hd]

/-- Unconditional `Filter.Tendsto` stabilization of the split unimodular congruence tower over
$(\mathbb{Z}/q^d\mathbb{Z}) \times (\mathbb{Z}/q^d\mathbb{Z})$. -/
theorem tendsto_levelDensity_swap_pow {q n : ℕ} [NeZero q] (hq : 2 ≤ q) :
    Filter.Tendsto
      (fun d ↦ levelDensity q d n n (repCount (swapInvolution (ZMod (q ^ d)))
        (1 : Matrix (Fin n) (Fin n) (ZMod (q ^ d) × ZMod (q ^ d)))
        (1 : Matrix (Fin n) (Fin n) (ZMod (q ^ d) × ZMod (q ^ d)))))
      Filter.atTop (nhds (levelDensity q 1 n n (Nat.card (GL (Fin n) (ZMod q))))) := by
  have h1 : repCount (swapInvolution (ZMod (q ^ 1)))
      (1 : Matrix (Fin n) (Fin n) (ZMod (q ^ 1) × ZMod (q ^ 1)))
      (1 : Matrix (Fin n) (Fin n) (ZMod (q ^ 1) × ZMod (q ^ 1))) =
      Nat.card (GL (Fin n) (ZMod q)) := by rw [repCount_swap_one_eq_card_GL, pow_one]
  rw [← h1]
  exact tendsto_levelDensity_of_hensel (e := 0) hq (by omega) fun _ hk ↦
    repCount_swap_zmod_pow_succ hq hk

end SplitSwapTower

/-! ### 4. Braun's Closed-Form Rational Euler Factor and Valuation Corrections -/

section BraunEulerFactor

/-- Braun's Euler factor product $\prod_{j=0}^{m-1} (1 - \omega^{m_V - j} t^{m_V - j})$ over $K$. -/
def braunPoly {K : Type*} [CommRing K] (mV m : ℕ) (ω t : K) : K :=
  ∏ j ∈ Finset.range m, (1 - ω ^ (mV - j) * t ^ (mV - j))
/-- Formal polynomial lift $P_{\mathrm{Braun}}(m_V, m, \omega, X) \in K[X]$ in $X = q_v^{-1}$. -/
noncomputable def braunPolynomial {K : Type*} [CommRing K] (mV m : ℕ) (ω : K) : Polynomial K :=
  ∏ j ∈ Finset.range m, (1 - Polynomial.C (ω ^ (mV - j)) * Polynomial.X ^ (mV - j))
/-- Base case $m = 0$ of `braunPoly`. -/
@[scoped simp] theorem braunPoly_zero_right {K : Type*} [CommRing K] (mV : ℕ) (ω t : K) :
    braunPoly mV 0 ω t = 1 := by simp [braunPoly]
/-- Evaluating the formal polynomial `braunPolynomial` at $t \in K$ recovers `braunPoly`. -/
@[scoped simp] theorem eval_braunPolynomial {K : Type*} [CommRing K] (mV m : ℕ) (ω t : K) :
    Polynomial.eval t (braunPolynomial mV m ω) = braunPoly mV m ω t := by
  simp [braunPolynomial, braunPoly, Polynomial.eval_prod]
/-- Inductive rank-step recurrence for `braunPoly` when $m + 1 \le m_V$, with $1 \le m_V - m$. -/
theorem braunPoly_succ {K : Type*} [CommRing K] {mV m : ℕ} (hmV : m + 1 ≤ mV) (ω t : K) :
    braunPoly mV (m + 1) ω t = braunPoly mV m ω t * (1 - ω ^ (mV - m) * t ^ (mV - m)) ∧
      1 ≤ mV - m := ⟨by rw [braunPoly, braunPoly, Finset.prod_range_succ], by omega⟩
/-- Constant-term normalization $P_{\mathrm{Braun}}(m_V, m, \omega, 0) = 1$ for $m \le m_V$. -/
theorem braunPoly_eval_zero {K : Type*} [CommRing K] {mV m : ℕ} (hmV : m ≤ mV) (ω : K) :
    braunPoly mV m ω 0 = 1 := by
  rw [braunPoly]
  refine Finset.prod_eq_one fun j hj ↦ ?_
  have hjlt : j < m := Finset.mem_range.mp hj
  rw [zero_pow (by omega : mV - j ≠ 0), mul_zero, sub_zero]

/-- Exact polynomial degree of `braunPolynomial` over a field $K$ ($\omega \ne 0, m \le m_V$). -/
theorem degree_braunPolynomial {K : Type*} [Field K] {mV m : ℕ} (hmV : m ≤ mV) {ω : K}
    (hω : ω ≠ 0) : Polynomial.degree (braunPolynomial mV m ω) =
      ((∑ j ∈ Finset.range m, (mV - j) : ℕ) : WithBot ℕ) := by
  induction m with
  | zero => simp [braunPolynomial]
  | succ m ih =>
    have hmle : m ≤ mV := by omega
    have hkpos : 0 < mV - m := by omega
    have hc : -(ω ^ (mV - m)) ≠ 0 := neg_ne_zero.mpr (pow_ne_zero _ hω)
    have hfacEq : (1 - Polynomial.C (ω ^ (mV - m)) * Polynomial.X ^ (mV - m) : Polynomial K) =
        Polynomial.C (-(ω ^ (mV - m))) * Polynomial.X ^ (mV - m) + Polynomial.C 1 := by
      rw [map_neg, neg_mul, sub_eq_neg_add, map_one]
    have hdegLead :
        Polynomial.degree (Polynomial.C (-(ω ^ (mV - m))) * Polynomial.X ^ (mV - m)) =
          ((mV - m : ℕ) : WithBot ℕ) := Polynomial.degree_C_mul_X_pow (mV - m) hc
    have hdegConst : Polynomial.degree (Polynomial.C (1 : K)) <
        Polynomial.degree (Polynomial.C (-(ω ^ (mV - m))) * Polynomial.X ^ (mV - m)) := by
      rw [hdegLead]
      exact lt_of_le_of_lt Polynomial.degree_C_le (WithBot.coe_lt_coe.mpr hkpos)
    have hdegFac :
        Polynomial.degree
            (1 - Polynomial.C (ω ^ (mV - m)) * Polynomial.X ^ (mV - m) : Polynomial K) =
          ((mV - m : ℕ) : WithBot ℕ) := by
      rw [hfacEq, Polynomial.degree_add_eq_left_of_degree_lt hdegConst, hdegLead]
    rw [braunPolynomial, Finset.prod_range_succ, ← braunPolynomial, Polynomial.degree_mul,
      ih hmle, hdegFac, Finset.sum_range_succ, Nat.cast_add]

/-- Characteristic-zero closed form $\sum_{j=0}^{m-1} (m_V - j) = m (2 m_V + 1 - m) / 2$. -/
theorem cast_sum_braunExponents_div_two {K : Type*} [Field K] [CharZero K] {mV m : ℕ}
    (hmV : m ≤ mV) :
    ((∑ j ∈ Finset.range m, (mV - j) : ℕ) : K) = (m : K) * (2 * (mV : K) + 1 - (m : K)) / 2 := by
  rw [eq_div_iff (two_ne_zero : (2 : K) ≠ 0)]
  induction m with
  | zero => simp
  | succ m ih =>
    have hmle : m ≤ mV := by omega
    rw [Finset.sum_range_succ, Nat.cast_add, add_mul, ih hmle, Nat.cast_sub hmle, Nat.cast_succ]
    ring

/-- Unimodular Hermitian local density $P_{\mathrm{Braun}}(m_V, m, \omega, q^{-1})$ over $K$. -/
def unimodDensityField {K : Type*} [Field K] (q mV m : ℕ) (ω : K) : K :=
  braunPoly mV m ω (q : K)⁻¹

/-- Characteristic-zero midpoint average of rank-$2$ split and inert unimodular densities. -/
theorem unimodDensityField_avg_two_two {K : Type*} [Field K] [CharZero K] {q : ℕ}
    (hq : (q : K) ≠ 0) :
    (unimodDensityField q 2 2 (1 : K) + unimodDensityField q 2 2 (-1 : K)) / 2 =
      1 - ((q : K)⁻¹) ^ 2 ∧
    (2 : K)⁻¹ * (unimodDensityField q 2 2 (1 : K) + unimodDensityField q 2 2 (-1 : K)) =
      1 - ((q : K)⁻¹) ^ 2 ∧
    (q : K) ^ 2 * ((unimodDensityField q 2 2 (1 : K) + unimodDensityField q 2 2 (-1 : K)) / 2) =
      (q : K) ^ 2 - 1 := by
  have h2 : (2 : K) ≠ 0 := two_ne_zero
  have hsum : unimodDensityField q 2 2 (1 : K) + unimodDensityField q 2 2 (-1 : K) =
      2 * (1 - ((q : K)⁻¹) ^ 2) := by
    simp only [unimodDensityField, braunPoly, Finset.prod_range_succ, Finset.range_zero,
      Finset.prod_empty, one_mul]
    norm_num
    ring
  have havg : (unimodDensityField q 2 2 (1 : K) + unimodDensityField q 2 2 (-1 : K)) / 2 =
      1 - ((q : K)⁻¹) ^ 2 := by rw [hsum, mul_div_cancel_left₀ _ h2]
  refine ⟨havg, by rw [hsum, inv_mul_cancel_left₀ h2],
    by rw [havg, mul_sub, mul_one, ← mul_pow, mul_inv_cancel₀ hq, one_pow]⟩
/-- Rational unimodular Hermitian local density $P_{\mathrm{Braun}}(m_V, m, \omega_v, q_v^{-1})$. -/
def unimodDensity (q mV m : ℕ) (ω : ℚ) : ℚ := braunPoly mV m ω (q : ℚ)⁻¹
/-- Split unimodular Hermitian local density $\alpha_{\mathrm{unimod}}(q_v, m_V, m, 1)$. -/
def splitDensity (q mV m : ℕ) : ℚ := unimodDensity q mV m 1
/-- Inert unimodular Hermitian local density $\alpha_{\mathrm{unimod}}(q_v, m_V, m, -1)$. -/
def inertDensity (q mV m : ℕ) : ℚ := unimodDensity q mV m (-1)
/-- Rank-step recurrence for `unimodDensity` when $m + 1 \le m_V$. -/
theorem unimodDensity_succ {q mV m : ℕ} (hmV : m + 1 ≤ mV) (ω : ℚ) :
    unimodDensity q mV (m + 1) ω =
      unimodDensity q mV m ω * (1 - ω ^ (mV - m) * ((q : ℚ)⁻¹) ^ (mV - m)) :=
  (braunPoly_succ hmV ω (q : ℚ)⁻¹).1
/-- Ramified background evaluation ($\omega_v = 0$) for $m \le m_V$: `unimodDensity = 1`. -/
theorem unimodDensity_ramified_zero {q mV m : ℕ} (hmV : m ≤ mV) : unimodDensity q mV m 0 = 1 := by
  rw [unimodDensity, braunPoly]
  refine Finset.prod_eq_one fun j hj ↦ ?_
  have hjlt : j < m := Finset.mem_range.mp hj
  rw [zero_pow (by omega : mV - j ≠ 0), zero_mul, sub_zero]

/-- Braun's unimodular split representation density theorem over any finite field $\mathbb{F}_q$. -/
theorem levelDensity_swap_field_eq_split (𝔽 : Type*) [Field 𝔽] [Fintype 𝔽] [DecidableEq 𝔽]
    (n : ℕ) :
    levelDensity (Fintype.card 𝔽) 1 n n
      (repCount (swapInvolution 𝔽) (1 : Matrix (Fin n) (Fin n) (𝔽 × 𝔽))
        (1 : Matrix (Fin n) (Fin n) (𝔽 × 𝔽))) = splitDensity (Fintype.card 𝔽) n n := by
  have hqpos : 0 < Fintype.card 𝔽 := Nat.lt_trans Nat.zero_lt_one Fintype.one_lt_card
  have hq0 : (Fintype.card 𝔽 : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hqpos)
  have hm : n ≤ 2 * n := by omega
  have hsub : 2 * n - n = n := by omega
  have hexp : 1 * n * (2 * n - n) = n * n := by rw [one_mul, hsub]
  rw [repCount_swap_one_eq_card_GL, Matrix.card_GL_field,
    Fin.prod_univ_eq_prod_range (fun j ↦ Fintype.card 𝔽 ^ n - Fintype.card 𝔽 ^ j),
    levelDensity_eq_div_pow hm, hexp, Nat.cast_prod]
  have hpow : (Fintype.card 𝔽 : ℚ) ^ (n * n) =
      ∏ _j ∈ Finset.range n, (Fintype.card 𝔽 : ℚ) ^ n := by
    rw [Finset.prod_const, Finset.card_range, ← pow_mul]
  rw [hpow, ← Finset.prod_div_distrib, splitDensity, unimodDensity, braunPoly]
  refine Finset.prod_congr rfl fun j hj ↦ ?_
  have hjle : j ≤ n := Nat.le_of_lt (Finset.mem_range.mp hj)
  rw [Nat.cast_sub (Nat.pow_le_pow_right hqpos hjle), Nat.cast_pow, Nat.cast_pow, sub_div,
    div_self (pow_ne_zero n hq0), one_pow, one_mul]
  congr 1
  have hnEq : n = j + (n - j) := (Nat.add_sub_of_le hjle).symm
  conv in (Fintype.card 𝔽 : ℚ) ^ n => rw [hnEq, pow_add]
  rw [div_mul_eq_div_div, div_self (pow_ne_zero j hq0), one_div, inv_pow]

/-- Unconditional prime-power `Filter.Tendsto` evaluation of the split tower to `splitDensity`. -/
theorem tendsto_levelDensity_swap_prime {p : ℕ} [NeZero p] (hp : p.Prime) (n : ℕ) :
    Filter.Tendsto
      (fun d ↦ levelDensity p d n n (repCount (swapInvolution (ZMod (p ^ d)))
        (1 : Matrix (Fin n) (Fin n) (ZMod (p ^ d) × ZMod (p ^ d)))
        (1 : Matrix (Fin n) (Fin n) (ZMod (p ^ d) × ZMod (p ^ d)))))
      Filter.atTop (nhds (splitDensity p n n)) := by
  let fInst : Field (ZMod p) := @ZMod.instField p ⟨hp⟩
  have heval := @levelDensity_swap_field_eq_split (ZMod p) fInst _ _ n
  rw [ZMod.card p, repCount_swap_one_eq_card_GL] at heval
  rw [← heval]
  exact tendsto_levelDensity_swap_pow hp.two_le

private theorem inv_pow_le_and_pos_of_two_le {q k : ℕ} (hq : 2 ≤ q) (hk : 1 ≤ k) :
    ((q : ℚ)⁻¹) ^ k ≤ 1 / 2 ∧ 0 < ((q : ℚ)⁻¹) ^ k := by
  have hq2 : (2 : ℚ) ≤ (q : ℚ) := by exact_mod_cast hq
  have hqpos : (0 : ℚ) < (q : ℚ) := by linarith
  have hinv_le : (q : ℚ)⁻¹ ≤ 1 / 2 := by
    rw [one_div]
    exact inv_anti₀ (by norm_num) hq2
  have hpow_le : ((q : ℚ)⁻¹) ^ k ≤ (q : ℚ)⁻¹ :=
    pow_le_of_le_one (inv_nonneg.mpr (le_of_lt hqpos)) (by linarith) (Nat.ne_of_gt hk)
  exact ⟨le_trans hpow_le hinv_le, pow_pos (inv_pos.mpr hqpos) k⟩

/-- Strict positivity and strict sub-unity bound $0 < \alpha_{\mathrm{split}}(q, m_V, m) < 1$. -/
theorem splitDensity_pos_and_lt_one {q mV m : ℕ} (hq : 2 ≤ q) (hm : 1 ≤ m) (hmV : m ≤ mV) :
    0 < splitDensity q mV m ∧ splitDensity q mV m < 1 := by
  induction m with
  | zero => omega
  | succ k ih =>
    have hstep := unimodDensity_succ (q := q) hmV 1
    obtain ⟨hle, hpos⟩ := inv_pow_le_and_pos_of_two_le hq (by omega : 1 ≤ mV - k)
    have hfac_pos : (0 : ℚ) < 1 - (1 : ℚ) ^ (mV - k) * ((q : ℚ)⁻¹) ^ (mV - k) := by
      rw [one_pow, one_mul]
      linarith
    have hfac_lt1 : 1 - (1 : ℚ) ^ (mV - k) * ((q : ℚ)⁻¹) ^ (mV - k) < 1 := by
      rw [one_pow, one_mul]
      linarith
    rcases Nat.eq_zero_or_pos k with rfl | hkpos
    · simp only [splitDensity] at hstep ⊢
      rw [hstep, unimodDensity, braunPoly_zero_right, one_mul]
      exact ⟨hfac_pos, hfac_lt1⟩
    · obtain ⟨hp0, hlt0⟩ := ih hkpos (by omega)
      simp only [splitDensity] at hstep hp0 hlt0 ⊢
      rw [hstep]
      exact ⟨mul_pos hp0 hfac_pos, by nlinarith⟩

/-- Lower bound $(1 - q^{-1})^m \le \alpha_{\mathrm{split}}(q, m_V, m)$ for $2 \le q, m \le m_V$. -/
theorem pow_one_sub_inv_le_splitDensity {q mV m : ℕ} (hq : 2 ≤ q) (hmV : m ≤ mV) :
    (1 - (q : ℚ)⁻¹) ^ m ≤ splitDensity q mV m := by
  induction m with
  | zero => simp [splitDensity, unimodDensity]
  | succ k ih =>
    have hstep := unimodDensity_succ (q := q) hmV 1
    have hq2 : (2 : ℚ) ≤ (q : ℚ) := by exact_mod_cast hq
    have hpow : ((q : ℚ)⁻¹) ^ (mV - k) ≤ (q : ℚ)⁻¹ :=
      pow_le_of_le_one (by positivity) (inv_le_one_of_one_le₀ (by linarith))
        (Nat.ne_of_gt (by omega : 1 ≤ mV - k))
    obtain ⟨hle12, _⟩ := inv_pow_le_and_pos_of_two_le hq (le_refl 1)
    rw [pow_one] at hle12
    have hle_prev := ih (by omega)
    have hprev_nn : (0 : ℚ) ≤ (1 - (q : ℚ)⁻¹) ^ k := pow_nonneg (by linarith) k
    simp only [splitDensity] at hstep hle_prev ⊢
    rw [pow_succ, hstep, one_pow, one_mul]
    exact mul_le_mul hle_prev (by linarith) (by linarith) (le_trans hprev_nn hle_prev)

/-- Alternating-sign evaluation of the $k$-th inert Euler factor $1 - (-1)^k q^{-k}$. -/
theorem inert_factor_even_and_odd (q : ℕ) {k : ℕ} :
    (Even k → 1 - (-1 : ℚ) ^ k * ((q : ℚ)⁻¹) ^ k = 1 - ((q : ℚ)⁻¹) ^ k) ∧
      (Odd k → 1 - (-1 : ℚ) ^ k * ((q : ℚ)⁻¹) ^ k = 1 + ((q : ℚ)⁻¹) ^ k) := by
  refine ⟨fun he ↦ by rw [he.neg_one_pow, one_mul], fun ho ↦ ?_⟩
  rw [ho.neg_one_pow]
  ring

/-- Strict positivity and two-sided rational bounds on `inertDensity` ($2 \le q, m \le m_V$). -/
theorem inertDensity_pos_and_bounds {q mV m : ℕ} (hq : 2 ≤ q) (hmV : m ≤ mV) :
    0 < inertDensity q mV m ∧ (1 - (q : ℚ)⁻¹) ^ m ≤ inertDensity q mV m ∧
      inertDensity q mV m ≤ (1 + (q : ℚ)⁻¹) ^ m := by
  have hq2 : (2 : ℚ) ≤ (q : ℚ) := by exact_mod_cast hq
  have hinv_nn : (0 : ℚ) ≤ (q : ℚ)⁻¹ := by positivity
  obtain ⟨hle12, _⟩ := inv_pow_le_and_pos_of_two_le hq (le_refl 1)
  rw [pow_one] at hle12
  induction m with
  | zero => simp [inertDensity, unimodDensity]
  | succ k ih =>
    obtain ⟨hpos, hlow, hhigh⟩ := ih (by omega)
    have hstep := unimodDensity_succ (q := q) hmV (-1)
    have hpow_le : ((q : ℚ)⁻¹) ^ (mV - k) ≤ (q : ℚ)⁻¹ :=
      pow_le_of_le_one hinv_nn (inv_le_one_of_one_le₀ (by linarith))
        (Nat.ne_of_gt (by omega : 1 ≤ mV - k))
    have hpow_nn : (0 : ℚ) ≤ ((q : ℚ)⁻¹) ^ (mV - k) := pow_nonneg hinv_nn _
    have hfac : 1 - (q : ℚ)⁻¹ ≤ 1 - (-1 : ℚ) ^ (mV - k) * ((q : ℚ)⁻¹) ^ (mV - k) ∧
        1 - (-1 : ℚ) ^ (mV - k) * ((q : ℚ)⁻¹) ^ (mV - k) ≤ 1 + (q : ℚ)⁻¹ := by
      rcases Nat.even_or_odd (mV - k) with he | ho
      · rw [he.neg_one_pow, one_mul]
        exact ⟨by linarith, by linarith⟩
      · rw [ho.neg_one_pow]
        exact ⟨by linarith, by linarith⟩
    have hfpos : (0 : ℚ) < 1 - (-1 : ℚ) ^ (mV - k) * ((q : ℚ)⁻¹) ^ (mV - k) := by
      linarith [hfac.1]
    simp only [inertDensity] at hpos hlow hhigh hstep ⊢
    rw [hstep, pow_succ, pow_succ]
    exact ⟨mul_pos hpos hfpos, mul_le_mul hlow hfac.1 (by linarith) (le_of_lt hpos),
      mul_le_mul hhigh hfac.2 (le_of_lt hfpos) (pow_nonneg (by linarith) k)⟩

/-- Nonvanishing of `unimodDensity` for $\omega \in \{1, -1\}$ when $2 \le q$ and $m \le m_V$. -/
theorem unimodDensity_ne_zero {q mV m : ℕ} (hq : 2 ≤ q) (hmV : m ≤ mV) {ω : ℚ}
    (hω : ω = 1 ∨ ω = -1) : unimodDensity q mV m ω ≠ 0 := by
  rcases hω with rfl | rfl
  · rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp [unimodDensity]
    · exact ne_of_gt (splitDensity_pos_and_lt_one hq hm hmV).1
  · exact ne_of_gt (inertDensity_pos_and_bounds hq hmV).1

/-- **Sharpness counterexample (iv)**: $\alpha_{\mathrm{split}}(q, 2, 2) < 1 <
\alpha_{\mathrm{inert}}(q, 2, 2)$ for all $q \ge 2$. -/
theorem split_lt_one_lt_inert_two_two {q : ℕ} (hq : 2 ≤ q) :
    splitDensity q 2 2 < 1 ∧ 1 < inertDensity q 2 2 ∧ splitDensity q 2 2 ≠ inertDensity q 2 2 := by
  have hsp : splitDensity q 2 2 < 1 := (splitDensity_pos_and_lt_one hq (by decide) (le_refl 2)).2
  have hq2 : (2 : ℚ) ≤ (q : ℚ) := by exact_mod_cast hq
  have hqpos : (0 : ℚ) < (q : ℚ) := by linarith
  have hq0 : (q : ℚ) ≠ 0 := ne_of_gt hqpos
  have hmul : (q : ℚ) ^ 3 * inertDensity q 2 2 = (q : ℚ) ^ 3 + ((q : ℚ) ^ 2 - (q : ℚ) - 1) := by
    simp only [inertDensity, unimodDensity, braunPoly, Finset.prod_range_succ, Finset.range_zero,
      Finset.prod_empty, one_mul]
    have hev : (1 - (-1 : ℚ) ^ (2 - 0) * ((q : ℚ)⁻¹) ^ (2 - 0)) *
        (1 - (-1 : ℚ) ^ (2 - 1) * ((q : ℚ)⁻¹) ^ (2 - 1)) =
        (1 - ((q : ℚ)⁻¹) ^ 2) * (1 + (q : ℚ)⁻¹) := by norm_num
    have h1 : (q : ℚ) ^ 2 * (1 - ((q : ℚ)⁻¹) ^ 2) = (q : ℚ) ^ 2 - 1 := by
      rw [mul_sub, mul_one, ← mul_pow, mul_inv_cancel₀ hq0, one_pow]
    have h2 : (q : ℚ) * (1 + (q : ℚ)⁻¹) = (q : ℚ) + 1 := by
      rw [mul_add, mul_one, mul_inv_cancel₀ hq0]
    calc
      (q : ℚ) ^ 3 * ((1 - (-1 : ℚ) ^ (2 - 0) * ((q : ℚ)⁻¹) ^ (2 - 0)) *
          (1 - (-1 : ℚ) ^ (2 - 1) * ((q : ℚ)⁻¹) ^ (2 - 1))) =
          ((q : ℚ) ^ 2 * (1 - ((q : ℚ)⁻¹) ^ 2)) * ((q : ℚ) * (1 + (q : ℚ)⁻¹)) := by
        rw [hev]
        ring
      _ = (q : ℚ) ^ 3 + ((q : ℚ) ^ 2 - (q : ℚ) - 1) := by
        rw [h1, h2]
        ring
  have hin : 1 < inertDensity q 2 2 :=
    lt_of_mul_lt_mul_left (by nlinarith [hmul] : (q : ℚ) ^ 3 * 1 < (q : ℚ) ^ 3 * inertDensity q 2 2)
      (le_of_lt (pow_pos hqpos 3))
  exact ⟨hsp, hin, ne_of_lt (lt_trans hsp hin)⟩

/-- Braun–Shimura determinant-valuation-$e$ correction factor $\sum_{k=0}^e (\omega^{m_V+1-m}
q^{-(m_V-m)})^k$. -/
def valCorrectionFactor (q mV m : ℕ) (ω : ℚ) (e : ℕ) : ℚ :=
  ∑ k ∈ Finset.range (e + 1), (ω ^ (mV + 1 - m) * ((q : ℚ)⁻¹) ^ (mV - m)) ^ k
/-- Determinant-valuation-$e$ corrected Hermitian local representation density. -/
def valCorrectedDensity (q mV m : ℕ) (ω : ℚ) (e : ℕ) : ℚ :=
  unimodDensity q mV m ω * valCorrectionFactor q mV m ω e
/-- At valuation $e = 0$, the correction factor equals $1$. -/
@[scoped simp] theorem valCorrectionFactor_zero (q mV m : ℕ) (ω : ℚ) :
    valCorrectionFactor q mV m ω 0 = 1 := by simp [valCorrectionFactor]
/-- At valuation $e = 0$, `valCorrectedDensity` coincides with `unimodDensity`. -/
@[scoped simp] theorem valCorrectedDensity_zero (q mV m : ℕ) (ω : ℚ) :
    valCorrectedDensity q mV m ω 0 = unimodDensity q mV m ω := by simp [valCorrectedDensity]

/-- Geometric-series closed form of `valCorrectionFactor` ($2 \le q, m + 1 \le m_V$). -/
theorem valCorrectionFactor_geom_sum {q mV m e : ℕ} (hq : 2 ≤ q) (hmV : m + 1 ≤ mV) {ω : ℚ}
    (hω : ω = 1 ∨ ω = -1) :
    valCorrectionFactor q mV m ω e =
      ((ω ^ (mV + 1 - m) * ((q : ℚ)⁻¹) ^ (mV - m)) ^ (e + 1) - 1) /
        (ω ^ (mV + 1 - m) * ((q : ℚ)⁻¹) ^ (mV - m) - 1) := by
  obtain ⟨hle, _⟩ := inv_pow_le_and_pos_of_two_le hq (by omega : 1 ≤ mV - m)
  set r : ℚ := ω ^ (mV + 1 - m) * ((q : ℚ)⁻¹) ^ (mV - m)
  have hr_ne : r - 1 ≠ 0 := by
    apply sub_ne_zero.mpr
    rcases hω with rfl | rfl
    · simp only [r, one_pow, one_mul]
      linarith
    · rcases Nat.even_or_odd (mV + 1 - m) with hev | hod
      · simp only [r, hev.neg_one_pow, one_mul]
        linarith
      · simp only [r, hod.neg_one_pow]
        linarith [show (0 : ℚ) ≤ ((q : ℚ)⁻¹) ^ (mV - m) by positivity]
  rw [valCorrectionFactor, eq_div_iff hr_ne, mul_comm]
  exact mul_geom_sum r (e + 1)

/-- Equidimensional split valuation-$e$ evaluation: `valCorrectionFactor q m m 1 e = e + 1`. -/
theorem valCorrectionFactor_split_equidim (q m e : ℕ) :
    valCorrectionFactor q m m 1 e = (e : ℚ) + 1 := by
  have hsub1 : m + 1 - m = 1 := by omega
  simp [valCorrectionFactor, hsub1]

/-- Equidimensional inert valuation-$e$ parity dichotomy (`0` for odd $e$, `1` for even $e$). -/
theorem valCorrectionFactor_inert_parity (q m : ℕ) {e : ℕ} :
    (Odd e → valCorrectionFactor q m m (-1) e = 0) ∧
      (Even e → valCorrectionFactor q m m (-1) e = 1) := by
  have hsub1 : m + 1 - m = 1 := by omega
  have hsub0 : m - m = 0 := by omega
  have hsum : ∀ n : ℕ, (Odd n → (∑ k ∈ Finset.range (n + 1), (-1 : ℚ) ^ k) = 0) ∧
      (Even n → (∑ k ∈ Finset.range (n + 1), (-1 : ℚ) ^ k) = 1) := by
    intro n
    induction n with
    | zero =>
      refine ⟨fun ho ↦ ?_, fun _ ↦ by simp⟩
      rcases ho with ⟨k, hk⟩
      omega
    | succ n ih =>
      refine ⟨fun ho ↦ ?_, fun hev ↦ ?_⟩
      · rcases ho with ⟨k, hk⟩
        have ho' : Odd (n + 1) := ⟨k, hk⟩
        rw [Finset.sum_range_succ, ih.2 ⟨k, by omega⟩, ho'.neg_one_pow]
        ring
      · rcases hev with ⟨k, hk⟩
        have hev' : Even (n + 1) := ⟨k, hk⟩
        rw [Finset.sum_range_succ, ih.1 ⟨k - 1, by omega⟩, hev'.neg_one_pow, zero_add]
  exact ⟨fun ho ↦ by simpa [valCorrectionFactor, hsub1, hsub0] using (hsum e).1 ho,
    fun hev ↦ by simpa [valCorrectionFactor, hsub1, hsub0] using (hsum e).2 hev⟩

end BraunEulerFactor

/-! ### 5. Concrete Ground Realizations and Sharpness Counterexamples -/

section ConcreteRealizationsAndSharpness

/-- Closed rank-$2$ split identity Gram matrix over $(\mathbb{Z}/3\mathbb{Z})^2$. -/
def splitId2Mod3 : Matrix (Fin 2) (Fin 2) (ZMod 3 × ZMod 3) := 1
/-- Explicit non-diagonal rank-$2$ split unitary shear matrix over $(\mathbb{Z}/3\mathbb{Z})^2$. -/
def splitShear2Mod3 : Matrix (Fin 2) (Fin 2) (ZMod 3 × ZMod 3) :=
  Matrix.of fun i j : Fin 2 ↦
    if i = 0 ∧ j = 0 then (1, 1) else if i = 0 ∧ j = 1 then (1, 0)
    else if i = 1 ∧ j = 0 then (0, 2) else (1, 1)
/-- Closed rank-$3$ split identity Gram matrix over $(\mathbb{Z}/3\mathbb{Z})^2$. -/
def rank3IdMod3 : Matrix (Fin 3) (Fin 3) (ZMod 3 × ZMod 3) := 1
/-- Rank-$2$ unimodular hyperbolic Gram matrix over $\mathbb{Z}/q\mathbb{Z}$. -/
def hyperbolic2Mod (q : ℕ) : Matrix (Fin 2) (Fin 2) (ZMod q) :=
  Matrix.of fun i j : Fin 2 ↦ if i = j then 0 else 1
/-- Closed rank-$2$ unimodular hyperbolic Gram matrix over $\mathbb{Z}/4\mathbb{Z}$. -/
def hyperbolic2Mod4 : Matrix (Fin 2) (Fin 2) (ZMod 4) := hyperbolic2Mod 4
/-- Closed rank-$2$ norm-form Gram matrix $\mathrm{diag}(1, 3)$ over $\mathbb{Z}/5\mathbb{Z}$. -/
def inertNorm2Mod5 : Matrix (Fin 2) (Fin 2) (ZMod 5) :=
  Matrix.diagonal fun i : Fin 2 ↦ if i = 0 then 1 else 3
/-- Explicit non-identity rank-$2$ isometry of `inertNorm2Mod5` over $\mathbb{Z}/5\mathbb{Z}$. -/
def inertIso2Mod5 : Matrix (Fin 2) (Fin 2) (ZMod 5) :=
  Matrix.of fun i j : Fin 2 ↦ if i = 0 ∧ j = 1 then 4 else 2
/-- Closed rank-$2$ integral target matrix $\mathrm{diag}(3, 1)$ of $3$-adic valuation $1$. -/
def ramifiedTarget2Int : Matrix (Fin 2) (Fin 2) ℤ :=
  Matrix.diagonal fun i : Fin 2 ↦ if i = 0 then 3 else 1

/-- Non-triviality and membership of `splitShear2Mod3` in `repSet` and `repFinset`. -/
theorem splitShear2Mod3_mem_and_ne_one :
    splitShear2Mod3 ∈ repSet (swapInvolution (ZMod 3)) splitId2Mod3 splitId2Mod3 ∧
      splitShear2Mod3 ∈ repFinset (swapInvolution (ZMod 3)) splitId2Mod3 splitId2Mod3 ∧
      splitShear2Mod3 ≠ splitId2Mod3 := by
  have hGram : hermGram (swapInvolution (ZMod 3)) splitId2Mod3 splitShear2Mod3 = splitId2Mod3 := by
    rw [splitId2Mod3, hermGram_swap_one_eq_one_iff]
    decide
  refine ⟨hGram, ?_, by decide⟩
  rw [mem_repFinset]
  exact hGram

/-- Unimodularity and symmetry of `hyperbolic2Mod4` over $\mathbb{Z}/4\mathbb{Z}$. -/
theorem isHermitian_isUnit_hyperbolic2Mod4 :
    IsSigmaHermitian (RingHom.id (ZMod 4)) hyperbolic2Mod4 ∧
      hyperbolic2Mod4.det = 3 ∧ IsUnit hyperbolic2Mod4.det := by
  have hHerm : IsSigmaHermitian (RingHom.id (ZMod 4)) hyperbolic2Mod4 := by
    ext i j
    fin_cases i
    · fin_cases j
      · decide
      · decide
    · fin_cases j
      · decide
      · decide
  have hdet : hyperbolic2Mod4.det = (3 : ZMod 4) := by
    rw [Matrix.det_fin_two]
    decide
  exact ⟨hHerm, hdet, hdet ▸ isUnit_iff_exists_inv.mpr ⟨3, by decide⟩⟩

/-- Non-triviality and isometry verification of `inertIso2Mod5` for `inertNorm2Mod5`. -/
theorem inertIso2Mod5_mem_and_ne_one :
    IsSigmaHermitian (RingHom.id (ZMod 5)) inertNorm2Mod5 ∧
      inertIso2Mod5 ∈ repFinset (RingHom.id (ZMod 5)) inertNorm2Mod5 inertNorm2Mod5 ∧
      inertIso2Mod5 ≠ 1 := by
  have hMem : inertIso2Mod5 ∈ repFinset (RingHom.id (ZMod 5)) inertNorm2Mod5 inertNorm2Mod5 := by
    rw [mem_repFinset]
    ext i j
    fin_cases i
    · fin_cases j
      · decide
      · decide
    · fin_cases j
      · decide
      · decide
  exact ⟨isSigmaHermitian_diagonal (RingHom.id (ZMod 5)) fun _ ↦ rfl, hMem, by decide⟩

/-- Exact congruence cardinality $48$ and level-$1$ density $16/27$ for `splitId2Mod3`. -/
theorem repCount_and_density_splitId2Mod3 :
    repCount (swapInvolution (ZMod 3)) splitId2Mod3 splitId2Mod3 = 48 ∧
      levelDensity 3 1 2 2 (repCount (swapInvolution (ZMod 3)) splitId2Mod3 splitId2Mod3) =
        16 / 27 ∧
      splitDensity 3 2 2 = 16 / 27 := by
  let f3 : Field (ZMod 3) := @ZMod.instField 3 ⟨by decide⟩
  have hgl : Nat.card (GL (Fin 2) (ZMod 3)) = 48 := by
    have hc := @Matrix.card_GL_field (ZMod 3) f3 _ 2
    rw [ZMod.card, Fin.prod_univ_two] at hc
    exact hc
  have hcnt : repCount (swapInvolution (ZMod 3)) splitId2Mod3 splitId2Mod3 = 48 := by
    rw [splitId2Mod3, repCount_swap_one_eq_card_GL, hgl]
  rw [hcnt, levelDensity_eq_div_pow (by decide : 2 ≤ 2 * 2)]
  refine ⟨rfl, ?_⟩
  simp only [splitDensity, unimodDensity, braunPoly, Finset.prod_range_succ, Finset.range_zero,
    Finset.prod_empty]
  norm_num

/-- Exact rank-$3$ congruence cardinality $11232$ and split density evaluations at $q = 3, 5$. -/
theorem repCount_rank3IdMod3_split_evals :
    repCount (swapInvolution (ZMod 3)) rank3IdMod3 rank3IdMod3 = 11232 ∧
      splitDensity 3 3 3 = 416 / 729 ∧ splitDensity 3 3 2 = 208 / 243 ∧
      splitDensity 5 2 2 = 96 / 125 := by
  let f3 : Field (ZMod 3) := @ZMod.instField 3 ⟨by decide⟩
  have hgl : Nat.card (GL (Fin 3) (ZMod 3)) = 11232 := by
    have hc := @Matrix.card_GL_field (ZMod 3) f3 _ 3
    rw [ZMod.card, Fin.prod_univ_three] at hc
    exact hc
  have hcnt : repCount (swapInvolution (ZMod 3)) rank3IdMod3 rank3IdMod3 = 11232 := by
    rw [rank3IdMod3, repCount_swap_one_eq_card_GL, hgl]
  refine ⟨hcnt, ?_⟩
  simp only [splitDensity, unimodDensity, braunPoly, Finset.prod_range_succ, Finset.range_zero,
    Finset.prod_empty]
  norm_num

/-- Exact rank-$2$ and rank-$3$ inert unimodular Hermitian density evaluations at $q = 3, 5$. -/
theorem inertDensity_mod3_mod5_evals :
    inertDensity 3 2 2 = 32 / 27 ∧ inertDensity 3 3 2 = 224 / 243 ∧
      inertDensity 3 3 3 = 896 / 729 ∧ inertDensity 5 2 2 = 144 / 125 := by
  simp only [inertDensity, unimodDensity, braunPoly, Finset.prod_range_succ, Finset.range_zero,
    Finset.prod_empty]
  norm_num

/-- Additional rank-$3$ inert unimodular Hermitian density evaluations at $q = 5$. -/
theorem inertDensity_rank3_mod5_evals :
    inertDensity 5 3 2 = 3024 / 3125 ∧ inertDensity 5 3 3 = 18144 / 15625 := by
  simp only [inertDensity, unimodDensity, braunPoly, Finset.prod_range_succ, Finset.range_zero,
    Finset.prod_empty]
  norm_num

/-- **Sharpness counterexample (i)**: `splitDensity 1 mV m = 0` at $q = 1$ ($1 \le m$). -/
theorem splitDensity_one_eq_zero {mV m : ℕ} (hm : 1 ≤ m) :
    splitDensity 1 mV m = 0 ∧ splitDensity 1 2 2 = 0 := by
  have hgen : ∀ a b : ℕ, 1 ≤ b → splitDensity 1 a b = 0 := by
    intro a b hb
    rw [splitDensity, unimodDensity, braunPoly]
    refine Finset.prod_eq_zero (Finset.mem_range.mpr hb) ?_
    norm_num
  exact ⟨hgen mV m hm, hgen 2 2 (by decide)⟩

/-- **Sharpness counterexample (ii)**: rank obstruction $H_L(X) \ne M$ when $m_V < m$ and
`IsUnit M.det` over a nontrivial commutative ring $R$. -/
theorem hermGram_ne_of_lt_rank {R : Type*} [CommRing R] [Nontrivial R] (σ : R →+* R)
    {mV m : ℕ} (hmV : mV < m) (L : Matrix (Fin mV) (Fin mV) R)
    {M : Matrix (Fin m) (Fin m) R} (hM : IsUnit M.det) (X : Matrix (Fin mV) (Fin m) R) :
    hermGram σ L X ≠ M := by
  intro hEq
  let A : Matrix (Fin m) (Fin mV) R := sigmaConjTranspose σ X * L
  let B : Matrix (Fin mV) (Fin m) R := X * M⁻¹
  have hAB : A * B = (1 : Matrix (Fin m) (Fin m) R) := by
    calc
      A * B = (sigmaConjTranspose σ X * L * X) * M⁻¹ := by simp only [A, B, Matrix.mul_assoc]
      _ = M * M⁻¹ := by
        change hermGram σ L X * M⁻¹ = M * M⁻¹
        rw [hEq]
      _ = 1 := Matrix.mul_nonsing_inv M hM
  let Apad : Matrix (Fin m) (Fin m) R :=
    Matrix.of fun i j ↦ if h : j.val < mV then A i ⟨j.val, h⟩ else 0
  let Bpad : Matrix (Fin m) (Fin m) R :=
    Matrix.of fun i j ↦ if h : i.val < mV then B ⟨i.val, h⟩ j else 0
  have hPadMul : Apad * Bpad = 1 := by
    rw [← hAB]
    ext i j
    simp only [Matrix.mul_apply, Apad, Bpad, Matrix.of_apply]
    have hfilt : (∑ k : Fin m, (if hk : k.val < mV then A i ⟨k.val, hk⟩ else 0) *
          (if hk : k.val < mV then B ⟨k.val, hk⟩ j else 0)) =
        ∑ k ∈ Finset.univ.filter (fun k : Fin m ↦ k.val < mV),
          (if hk : k.val < mV then A i ⟨k.val, hk⟩ else 0) *
            (if hk : k.val < mV then B ⟨k.val, hk⟩ j else 0) := by
      symm
      refine Finset.sum_subset (Finset.subset_univ _) fun k _ hkNot ↦ ?_
      rw [Finset.mem_filter] at hkNot
      have hkFalse : ¬ k.val < mV := fun hk ↦ hkNot ⟨Finset.mem_univ k, hk⟩
      simp [hkFalse]
    rw [hfilt]
    symm
    refine Finset.sum_bij (fun (r : Fin mV) _ ↦ (⟨r.val, Nat.lt_trans r.isLt hmV⟩ : Fin m))
      (fun r _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, r.isLt⟩)
      (fun _ _ _ _ h ↦ Fin.ext (congrArg (fun x : Fin m ↦ x.val) h))
      (fun k hk ↦ ⟨⟨k.val, (Finset.mem_filter.mp hk).2⟩, Finset.mem_univ _, Fin.ext rfl⟩)
      (fun r _ ↦ by simp [r.isLt])
  let lastIdx : Fin m := ⟨m - 1, by omega⟩
  have hRowZero : ∀ j : Fin m, Bpad lastIdx j = 0 := by
    intro j
    have hnot : ¬ (lastIdx.val < mV) := by
      change ¬ (m - 1 < mV)
      omega
    simp [Bpad, hnot]
  have hdetB0 : Bpad.det = 0 := Matrix.det_eq_zero_of_row_eq_zero lastIdx hRowZero
  have h10 : (1 : R) = 0 := by
    calc
      (1 : R) = (1 : Matrix (Fin m) (Fin m) R).det := Matrix.det_one.symm
      _ = (Apad * Bpad).det := by rw [hPadMul]
      _ = Apad.det * Bpad.det := Matrix.det_mul Apad Bpad
      _ = 0 := by rw [hdetB0, mul_zero]
  exact one_ne_zero h10

/-- Rank-obstruction vanishing of `repCount` when $m_V < m$ and `IsUnit M.det`. -/
theorem repCount_eq_zero_of_lt_rank {R : Type*} [CommRing R] [Fintype R] [DecidableEq R]
    [Nontrivial R] (σ : R →+* R) {mV m : ℕ} (hmV : mV < m) (L : Matrix (Fin mV) (Fin mV) R)
    {M : Matrix (Fin m) (Fin m) R} (hM : IsUnit M.det) : repCount σ L M = 0 := by
  rw [repCount, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro X hX
  exact hermGram_ne_of_lt_rank σ hmV L hM X ((mem_repFinset σ L M X).mp hX)

/-- Concrete rank-$2$ to rank-$3$ obstruction: `repCount ... splitId2Mod3 rank3IdMod3 = 0`. -/
theorem repCount_splitId2_to_rank3IdMod3 :
    repCount (swapInvolution (ZMod 3)) splitId2Mod3 rank3IdMod3 = 0 := by
  have hUnit : IsUnit rank3IdMod3.det := by
    rw [rank3IdMod3, Matrix.det_one]
    exact isUnit_one
  exact repCount_eq_zero_of_lt_rank (swapInvolution (ZMod 3)) (by decide : 2 < 3)
    splitId2Mod3 hUnit

/-- **Sharpness counterexample (iii)**: failure of Hensel stationarity for singular target $M = 0$
under `hyperbolic2Mod` for every prime $p \ge 5$. -/
theorem singular_hensel_nonstationary {p : ℕ} [NeZero p] (hp : p.Prime) (hp5 : 5 ≤ p) :
    repCount (RingHom.id (ZMod (p ^ 2))) (hyperbolic2Mod (p ^ 2))
        (0 : Matrix (Fin 2) (Fin 2) (ZMod (p ^ 2))) ≠
      p ^ (2 * (2 * 2 - 2)) * repCount (RingHom.id (ZMod p)) (hyperbolic2Mod p)
        (0 : Matrix (Fin 2) (Fin 2) (ZMod p)) ∧
    levelDensity p 2 2 2 (repCount (RingHom.id (ZMod (p ^ 2))) (hyperbolic2Mod (p ^ 2))
        (0 : Matrix (Fin 2) (Fin 2) (ZMod (p ^ 2)))) ≠
      levelDensity p 1 2 2 (repCount (RingHom.id (ZMod p)) (hyperbolic2Mod p)
        (0 : Matrix (Fin 2) (Fin 2) (ZMod p))) := by
  have hp2 : p ≠ 2 := by omega
  have hN1ge : p ^ 2 ≤ repCount (RingHom.id (ZMod p)) (hyperbolic2Mod p)
      (0 : Matrix (Fin 2) (Fin 2) (ZMod p)) := by
    rw [repCount]
    let row0Map : ZMod p × ZMod p → Matrix (Fin 2) (Fin 2) (ZMod p) :=
      fun u ↦ Matrix.of fun i j ↦ if i = 0 then 0 else if j = 0 then u.1 else u.2
    have hcard : (Finset.univ : Finset (ZMod p × ZMod p)).card = p ^ 2 := by
      rw [Finset.card_univ, Fintype.card_prod, ZMod.card, sq]
    rw [← hcard]
    refine Finset.card_le_card_of_injOn row0Map (fun u _ ↦ ?_)
      (fun _ _ _ _ huv ↦ Prod.ext (congr_fun (congr_fun huv 1) 0) (congr_fun (congr_fun huv 1) 1))
    rw [Finset.mem_coe, mem_repFinset]
    ext i j
    fin_cases i
    · fin_cases j
      · simp [row0Map, hermGram, Fin.sum_univ_two, Matrix.mul_apply, hyperbolic2Mod]
      · simp [row0Map, hermGram, Fin.sum_univ_two, Matrix.mul_apply, hyperbolic2Mod]
    · fin_cases j
      · simp [row0Map, hermGram, Fin.sum_univ_two, Matrix.mul_apply, hyperbolic2Mod]
      · simp [row0Map, hermGram, Fin.sum_univ_two, Matrix.mul_apply, hyperbolic2Mod]
  let U : Finset (ZMod (p ^ 2)) := Finset.univ
  let Z : Finset (ZMod (p ^ 2)) := {0}
  let multP : Finset (ZMod (p ^ 2)) :=
    (Finset.univ : Finset (Fin p)).image fun k ↦ ((p * k.val : ℕ) : ZMod (p ^ 2))
  let S0 : Finset (ZMod (p ^ 2) × ZMod (p ^ 2)) := (Z ×ˢ U) ∪ (U ×ˢ Z) ∪ (multP ×ˢ multP)
  have hS0le : S0.card ≤ 3 * p ^ 2 := by
    have hmle : multP.card ≤ p :=
      le_trans Finset.card_image_le (by rw [Finset.card_univ, Fintype.card_fin])
    have hA : (Z ×ˢ U).card = p ^ 2 := by
      rw [Finset.card_product, Finset.card_singleton, Finset.card_univ, ZMod.card, one_mul]
    have hB : (U ×ˢ Z).card = p ^ 2 := by
      rw [Finset.card_product, Finset.card_univ, ZMod.card, Finset.card_singleton, mul_one]
    have hC : (multP ×ˢ multP).card ≤ p ^ 2 := by
      rw [Finset.card_product]
      nlinarith
    have hu1 := Finset.card_union_le ((Z ×ˢ U) ∪ (U ×ˢ Z)) (multP ×ˢ multP)
    have hu2 := Finset.card_union_le (Z ×ˢ U) (U ×ˢ Z)
    dsimp only [S0]
    omega
  have hmemMultP : ∀ x : ZMod (p ^ 2), p ∣ x.val → x ∈ multP := fun x ⟨k, hk⟩ ↦ by
    have hlt : p * k < p * p := by
      rw [← hk, ← sq]
      exact ZMod.val_lt x
    refine Finset.mem_image.mpr ⟨⟨k, lt_of_mul_lt_mul_left hlt (Nat.zero_le p)⟩,
      Finset.mem_univ _, ?_⟩
    dsimp only
    rw [← hk, ZMod.natCast_zmod_val]
  have hmemS0 : ∀ a c : ZMod (p ^ 2), c * a + a * c = 0 → (a, c) ∈ S0 := fun a c hac ↦ by
    by_cases ha0 : a = 0
    · subst ha0
      exact Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_product.mpr ⟨by simp [Z], Finset.mem_univ _⟩))
    · by_cases hc0 : c = 0
      · subst hc0
        exact Finset.mem_union_left _ (Finset.mem_union_right _
          (Finset.mem_product.mpr ⟨Finset.mem_univ _, by simp [Z]⟩))
      · have h2ac : ((2 * (a.val * c.val) : ℕ) : ZMod (p ^ 2)) = 0 := by
          push_cast
          rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, two_mul]
          simpa [mul_comm] using hac
        have hcop2 : Nat.Coprime (p ^ 2) 2 :=
          Nat.Coprime.pow_left 2 (hp.coprime_iff_not_dvd.mpr fun hd ↦
            hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hd))
        have hdvd : p ^ 2 ∣ a.val * c.val :=
          hcop2.dvd_of_dvd_mul_left ((ZMod.natCast_eq_zero_iff _ _).mp h2ac)
        have hp_a : p ∣ a.val := by
          by_contra hna
          exact hc0 (ZMod.natCast_zmod_val c ▸ (ZMod.natCast_eq_zero_iff _ _).mpr
            ((Nat.Coprime.pow_left 2 (hp.coprime_iff_not_dvd.mpr hna)).dvd_of_dvd_mul_left hdvd))
        have hp_c : p ∣ c.val := by
          by_contra hnc
          exact ha0 (ZMod.natCast_zmod_val a ▸ (ZMod.natCast_eq_zero_iff _ _).mpr
            ((Nat.Coprime.pow_left 2 (hp.coprime_iff_not_dvd.mpr hnc)).dvd_of_dvd_mul_right hdvd))
        exact Finset.mem_union_right _
          (Finset.mem_product.mpr ⟨hmemMultP a hp_a, hmemMultP c hp_c⟩)
  have hN2le : repCount (RingHom.id (ZMod (p ^ 2))) (hyperbolic2Mod (p ^ 2))
      (0 : Matrix (Fin 2) (Fin 2) (ZMod (p ^ 2))) ≤ 9 * p ^ 4 := by
    rw [repCount]
    let colPair : Matrix (Fin 2) (Fin 2) (ZMod (p ^ 2)) →
        (ZMod (p ^ 2) × ZMod (p ^ 2)) × (ZMod (p ^ 2) × ZMod (p ^ 2)) :=
      fun X ↦ ((X 0 0, X 1 0), (X 0 1, X 1 1))
    have hleProd : (repFinset (RingHom.id (ZMod (p ^ 2))) (hyperbolic2Mod (p ^ 2))
        (0 : Matrix (Fin 2) (Fin 2) (ZMod (p ^ 2)))).card ≤ (S0 ×ˢ S0).card := by
      refine Finset.card_le_card_of_injOn colPair (fun X hX ↦ ?_) (fun _ _ _ _ hXY ↦ ?_)
      · rw [Finset.mem_coe, mem_repFinset] at hX
        have h00 : X 1 0 * X 0 0 + X 0 0 * X 1 0 = 0 := by
          simpa [hermGram, Fin.sum_univ_two, Matrix.mul_apply, hyperbolic2Mod] using
            congr_fun (congr_fun hX 0) 0
        have h11 : X 1 1 * X 0 1 + X 0 1 * X 1 1 = 0 := by
          simpa [hermGram, Fin.sum_univ_two, Matrix.mul_apply, hyperbolic2Mod] using
            congr_fun (congr_fun hX 1) 1
        exact Finset.mem_coe.mpr
          (Finset.mem_product.mpr ⟨hmemS0 (X 0 0) (X 1 0) h00, hmemS0 (X 0 1) (X 1 1) h11⟩)
      · ext i j
        fin_cases i
        · fin_cases j
          · exact congrArg Prod.fst (congrArg Prod.fst hXY)
          · exact congrArg Prod.fst (congrArg Prod.snd hXY)
        · fin_cases j
          · exact congrArg Prod.snd (congrArg Prod.fst hXY)
          · exact congrArg Prod.snd (congrArg Prod.snd hXY)
    calc
      (repFinset (RingHom.id (ZMod (p ^ 2))) (hyperbolic2Mod (p ^ 2))
          (0 : Matrix (Fin 2) (Fin 2) (ZMod (p ^ 2)))).card ≤ (S0 ×ˢ S0).card := hleProd
      _ = S0.card * S0.card := Finset.card_product S0 S0
      _ ≤ (3 * p ^ 2) * (3 * p ^ 2) := Nat.mul_le_mul hS0le hS0le
      _ = 9 * p ^ 4 := by ring
  generalize repCount (RingHom.id (ZMod p)) (hyperbolic2Mod p)
      (0 : Matrix (Fin 2) (Fin 2) (ZMod p)) = n1 at hN1ge ⊢
  generalize repCount (RingHom.id (ZMod (p ^ 2))) (hyperbolic2Mod (p ^ 2))
      (0 : Matrix (Fin 2) (Fin 2) (ZMod (p ^ 2))) = n2 at hN2le ⊢
  have hlt : n2 < p ^ (2 * (2 * 2 - 2)) * n1 := by
    have hexp : 2 * (2 * 2 - 2) = 4 := rfl
    have hp4 : 0 < p ^ 4 := pow_pos hp.pos 4
    have h25 : 25 ≤ p ^ 2 := by nlinarith
    rw [hexp]
    exact lt_of_le_of_lt hN2le (lt_of_lt_of_le (by nlinarith : 9 * p ^ 4 < p ^ 4 * p ^ 2)
      (Nat.mul_le_mul_left (p ^ 4) hN1ge))
  refine ⟨ne_of_lt hlt, ?_⟩
  rw [levelDensity_eq_div_pow (by decide : 2 ≤ 2 * 2),
    levelDensity_eq_div_pow (by decide : 2 ≤ 2 * 2)]
  change (n2 : ℚ) / (p : ℚ) ^ 8 ≠ (n1 : ℚ) / (p : ℚ) ^ 4
  intro hEq
  have hp0q : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  rw [div_eq_iff (pow_ne_zero 8 hp0q)] at hEq
  have h8 : (p : ℚ) ^ 8 = (p : ℚ) ^ 4 * (p : ℚ) ^ 4 := by ring
  rw [h8, ← mul_assoc, div_mul_cancel₀ _ (pow_ne_zero 4 hp0q), mul_comm] at hEq
  linarith [show (n2 : ℚ) < (p : ℚ) ^ 4 * (n1 : ℚ) by exact_mod_cast hlt]

/-- Closed ground instantiation of `singular_hensel_nonstationary` at $p = 5$. -/
theorem singular_hensel_nonstationary_mod5 :
    levelDensity 5 2 2 2 (repCount (RingHom.id (ZMod (5 ^ 2))) (hyperbolic2Mod (5 ^ 2))
      (0 : Matrix (Fin 2) (Fin 2) (ZMod (5 ^ 2)))) ≠
      levelDensity 5 1 2 2 (repCount (RingHom.id (ZMod 5)) (hyperbolic2Mod 5)
        (0 : Matrix (Fin 2) (Fin 2) (ZMod 5))) :=
  (singular_hensel_nonstationary (by decide : Nat.Prime 5) (le_refl 5)).2

/-- **Sharpness counterexample (v)**: failure of unimodular formula when $1 \le e$. -/
theorem valCorrected_ne_unimod_of_pos_ord {q mV m e : ℕ} (hq : 2 ≤ q) (hm : 1 ≤ m)
    (hmV : m ≤ mV) (he : 1 ≤ e) :
    unimodDensity q mV m 1 < valCorrectedDensity q mV m 1 e ∧
      valCorrectedDensity q mV m 1 e ≠ unimodDensity q mV m 1 ∧
      (Odd e → valCorrectedDensity q m m (-1) e = 0 ∧
        valCorrectedDensity q m m (-1) e ≠ unimodDensity q m m (-1)) := by
  have hsp_pos : 0 < unimodDensity q mV m 1 := (splitDensity_pos_and_lt_one hq hm hmV).1
  have hcf_gt1 : 1 < valCorrectionFactor q mV m 1 e := by
    rw [valCorrectionFactor]
    obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le he
    have hrange : 1 + r + 1 = 1 + (r + 1) := by omega
    rw [hrange, Finset.sum_range_add, Finset.range_one, Finset.sum_singleton, pow_zero]
    have hqpos : (0 : ℚ) < (q : ℚ) := by
      exact_mod_cast Nat.lt_of_lt_of_le (by decide : 0 < 2) hq
    have hrest_pos : 0 < ∑ x ∈ Finset.range (r + 1),
        ((1 : ℚ) ^ (mV + 1 - m) * ((q : ℚ)⁻¹) ^ (mV - m)) ^ (1 + x) := by
      refine Finset.sum_pos (fun x _ ↦ ?_) ⟨0, Finset.mem_range.mpr (Nat.succ_pos r)⟩
      rw [one_pow, one_mul]
      exact pow_pos (pow_pos (inv_pos.mpr hqpos) _) _
    linarith
  have hlt : unimodDensity q mV m 1 < valCorrectedDensity q mV m 1 e := by
    rw [valCorrectedDensity]
    nlinarith
  refine ⟨hlt, ne_of_gt hlt, fun ho ↦ ?_⟩
  have hzero : valCorrectedDensity q m m (-1) e = 0 := by
    rw [valCorrectedDensity, (valCorrectionFactor_inert_parity q m).1 ho, mul_zero]
  have hne0 : unimodDensity q m m (-1) ≠ 0 := unimodDensity_ne_zero hq (le_refl m) (Or.inr rfl)
  exact ⟨hzero, hzero ▸ hne0.symm⟩

/-- Concrete valuation-$1$ discrepancy on `ramifiedTarget2Int = diag(3, 1)` at $p = 3$. -/
theorem ramifiedTarget2Int_discrepancy :
    ramifiedTarget2Int.det ≠ 0 ∧ detOrd 3 ramifiedTarget2Int = 1 ∧
      henselThreshold 3 ramifiedTarget2Int = 3 ∧
      valCorrectedDensity 3 2 2 1 (detOrd 3 ramifiedTarget2Int) ≠ unimodDensity 3 2 2 1 := by
  have hdet : ramifiedTarget2Int.det = 3 := by
    rw [Matrix.det_fin_two]
    decide
  have hord : detOrd 3 ramifiedTarget2Int = 1 := by
    rw [detOrd, hdet]
    exact Nat.Prime.factorization_self (by decide : Nat.Prime 3)
  have hne : valCorrectedDensity 3 2 2 1 (detOrd 3 ramifiedTarget2Int) ≠ unimodDensity 3 2 2 1 := by
    rw [hord]
    exact (valCorrected_ne_unimod_of_pos_ord (by decide : 2 ≤ 3) (by decide : 1 ≤ 2)
      (le_refl 2) (le_refl 1)).2.1
  exact ⟨by omega, hord, by simp [henselThreshold, hord], hne⟩

end ConcreteRealizationsAndSharpness

end NumberTheory.Automorphic.HermitianLocalDensity

end
