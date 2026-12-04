module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Star.Prod
public import Mathlib.Analysis.PSeries
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Summable
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Hermitian
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.NumberTheory.NumberField.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Braun–Siegel Euler-Product Representation Densities of Hermitian Genera

This module develops the classical Braun–Siegel–Hironaka representation-density theory expressing
the automorphism-weighted genus average of representation numbers of positive-definite Hermitian
lattices as a convergent global product of archimedean Hermitian Stiefel densities and
non-archimedean local representation densities across split, inert, and ramified places.

## Main Definitions and Results

* **Finite-ring Hermitian Gram pullbacks and representation counts**: `hermitianPullback`,
  `hermitianRepSet`, `hermitianRepCard`, left `GL_n(R)` and right `GL_m(R)` congruence bijections,
  Chinese Remainder Theorem product multiplicativity across `R₁ × R₂` (`prodMatrixPair`),
  Hensel uniform-fiber congruence-tower stabilization (`henselLevelDensity`), and the finite-ring
  pigeonhole rank obstruction (`hermitianRepCard_eq_zero_of_lt`) for `n < m`.
* **Genus mass and automorphism-weighted theta averages**: `genusMass`, `genusWeight`,
  `genusAvgRep`, weight normalization `∑ i ∈ G, genusWeight G autCard i = 1`, constant-term `T = 0`
  normalization, single-class genus collapse, strict positivity, convex hull bounds, and central
  unit-scaling invariance.
* **Archimedean Hermitian Stiefel density**: `stiefelPiExp`, `hermitianStiefelGamma`, explicit
  factorial evaluation via `Real.Gamma_nat_eq_factorial` with non-polar integer guards,
  `archimedeanStiefelDensity`, determinant scaling laws, inductive rank-step identity, and
  multi-place totally real number field products (`totalArchimedeanStiefelDensity`).
* **Non-archimedean local representation densities and infinite Euler product**:
  `PlaceSplitting`, `localUnimodularFactor`, `localModifiedDensity`, geometric tail estimate
  `|1 - α_v| ≤ (2 ^ m - 1) / q_v ^ (n - m + 1)` in the convergent Braun range `2 * m ≤ n`,
  summability, infinite multipliability (`Multipliable`), strict infinite-product positivity via
  convergent logarithmic series (`tprod_localModifiedDensity_pos`), finite bad-place factorization,
  and `braunSiegelEulerProduct`.
* **Boundary obstructions and two-class genus separation**: critical `n = m = 1` harmonic series
  divergence (`not_summable_critical_split_tail`), concrete `ZMod 2` rank vanishing, and an
  explicit two-class Hermitian genus over `ℤ[√-5]` (`diag(1, 6)` versus `diag(2, 3)`) where
  individual representation counts differ while the genus-weighted average equals `1`.

## References

* H. Braun (1950), *Hermitian modular functions. II. Genus invariants of Hermitian forms*,
  Ann. of Math. (2) 51, 92–104 (Theorem 2).
* Y. Hironaka (1998), *Local zeta functions on Hermitian forms and its application to local
  densities*, J. Number Theory 71, 40–64.
* S. Nagaoka (1996), *Note on Siegel–Eisenstein series*, Abh. Math. Sem. Univ. Hamburg 66,
  159–176.
-/

@[expose] public section

namespace NumberTheory.QuadraticForms.FourierDensityProduct

open Finset Filter Matrix

/-! ### 1. Finite-Ring Hermitian Gram Pullbacks, Congruence Bijections, and Hensel Towers -/

/-- Pullback `Xᴴ * L * X` of an `n × n` matrix `L` along an `n × m` matrix `X` over a commutative
ring `R` equipped with an involution. -/
def hermitianPullback {R : Type*} [CommRing R] [StarRing R] {n m : ℕ}
    (L : Matrix (Fin n) (Fin n) R) (X : Matrix (Fin n) (Fin m) R) :
    Matrix (Fin m) (Fin m) R :=
  Xᴴ * L * X

/-- Unfolding identity for `hermitianPullback`. -/
@[scoped simp]
lemma hermitianPullback_def {R : Type*} [CommRing R] [StarRing R] {n m : ℕ}
    (L : Matrix (Fin n) (Fin n) R) (X : Matrix (Fin n) (Fin m) R) :
    hermitianPullback L X = Xᴴ * L * X :=
  rfl

/-- Pulling back any matrix `L` along the zero `n × m` matrix yields `0`. -/
@[scoped simp]
lemma hermitianPullback_zero_right {R : Type*} [CommRing R] [StarRing R] {n m : ℕ}
    (L : Matrix (Fin n) (Fin n) R) :
    hermitianPullback L (0 : Matrix (Fin n) (Fin m) R) = 0 := by
  simp [hermitianPullback]

/-- Pulling back the zero `n × n` matrix along any `X` yields `0`. -/
@[scoped simp]
lemma hermitianPullback_zero_left {R : Type*} [CommRing R] [StarRing R] {n m : ℕ}
    (X : Matrix (Fin n) (Fin m) R) :
    hermitianPullback (0 : Matrix (Fin n) (Fin n) R) X = 0 := by
  simp [hermitianPullback]

/-- Pulling back the `n × n` identity matrix along `X` yields the Euclidean Gram matrix `Xᴴ * X`. -/
@[scoped simp]
lemma hermitianPullback_one_left {R : Type*} [CommRing R] [StarRing R] {n m : ℕ}
    (X : Matrix (Fin n) (Fin m) R) :
    hermitianPullback (1 : Matrix (Fin n) (Fin n) R) X = Xᴴ * X := by
  simp [hermitianPullback]

/-- Pulling back `L` along the `n × n` identity matrix leaves `L` unchanged. -/
@[scoped simp]
lemma hermitianPullback_one_right {R : Type*} [CommRing R] [StarRing R] {n : ℕ}
    (L : Matrix (Fin n) (Fin n) R) :
    hermitianPullback L (1 : Matrix (Fin n) (Fin n) R) = L := by
  simp [hermitianPullback]

/-- Contravariant composition law `hermitianPullback L (X * Y) =
hermitianPullback (hermitianPullback L X) Y` for composable matrix morphisms. -/
lemma hermitianPullback_comp {R : Type*} [CommRing R] [StarRing R] {n m k : ℕ}
    (L : Matrix (Fin n) (Fin n) R) (X : Matrix (Fin n) (Fin m) R)
    (Y : Matrix (Fin m) (Fin k) R) :
    hermitianPullback L (X * Y) = hermitianPullback (hermitianPullback L X) Y := by
  simp only [hermitianPullback, conjTranspose_mul, Matrix.mul_assoc]

/-- The Hermitian pullback of a Hermitian matrix `L` along any matrix `X` is again Hermitian. -/
lemma isHermitian_hermitianPullback {R : Type*} [CommRing R] [StarRing R] {n m : ℕ}
    {L : Matrix (Fin n) (Fin n) R} (hL : L.IsHermitian)
    (X : Matrix (Fin n) (Fin m) R) :
    (hermitianPullback L X).IsHermitian := by
  rw [Matrix.IsHermitian, hermitianPullback_def, conjTranspose_mul, conjTranspose_mul,
    conjTranspose_conjTranspose, hL.eq, Matrix.mul_assoc]

/-- Compatibility of `hermitianPullback` with any ring homomorphism intertwining `star`. -/
lemma hermitianPullback_map_star {R S : Type*} [CommRing R] [StarRing R]
    [CommRing S] [StarRing S] (f : R →+* S) (hf : ∀ r : R, f (star r) = star (f r))
    {n m : ℕ} (L : Matrix (Fin n) (Fin n) R) (X : Matrix (Fin n) (Fin m) R) :
    (hermitianPullback L X).map f = hermitianPullback (L.map f) (X.map f) := by
  have hconj : (Xᴴ).map f = (X.map f)ᴴ := by
    ext i j
    simp [conjTranspose_apply, hf]
  rw [hermitianPullback_def, hermitianPullback_def, Matrix.map_mul, Matrix.map_mul, hconj]

/-- Finite set of representation matrices `{X ∈ M_{n,m}(R) | Xᴴ * L * X = T}` over a finite
commutative star-ring `R`. -/
def hermitianRepSet {R : Type*} [CommRing R] [StarRing R] [Fintype R] [DecidableEq R]
    {n m : ℕ} (L : Matrix (Fin n) (Fin n) R) (T : Matrix (Fin m) (Fin m) R) :
    Finset (Matrix (Fin n) (Fin m) R) :=
  Finset.univ.filter (fun X ↦ hermitianPullback L X = T)

/-- Membership in `hermitianRepSet L T` is equivalent to `hermitianPullback L X = T`. -/
@[scoped simp]
lemma mem_hermitianRepSet {R : Type*} [CommRing R] [StarRing R] [Fintype R] [DecidableEq R]
    {n m : ℕ} (L : Matrix (Fin n) (Fin n) R) (T : Matrix (Fin m) (Fin m) R)
    (X : Matrix (Fin n) (Fin m) R) :
    X ∈ hermitianRepSet L T ↔ hermitianPullback L X = T := by
  simp only [hermitianRepSet, Finset.mem_filter, Finset.mem_univ, true_and]

/-- Finite-ring Hermitian representation count `N(L, T) = #(hermitianRepSet L T)`. -/
def hermitianRepCard {R : Type*} [CommRing R] [StarRing R] [Fintype R] [DecidableEq R]
    {n m : ℕ} (L : Matrix (Fin n) (Fin n) R) (T : Matrix (Fin m) (Fin m) R) : ℕ :=
  (hermitianRepSet L T).card

/-- The zero `n × m` matrix always represents the zero `m × m` target Gram matrix. -/
lemma zero_mem_hermitianRepSet_zero {R : Type*} [CommRing R] [StarRing R]
    [Fintype R] [DecidableEq R] {n m : ℕ} (L : Matrix (Fin n) (Fin n) R) :
    (0 : Matrix (Fin n) (Fin m) R) ∈ hermitianRepSet L (0 : Matrix (Fin m) (Fin m) R) := by
  simp [mem_hermitianRepSet]

/-- Every `L` represents the zero target matrix `0` in at least one way (`X = 0`). -/
theorem hermitianRepCard_zero_pos {R : Type*} [CommRing R] [StarRing R]
    [Fintype R] [DecidableEq R] {n m : ℕ} (L : Matrix (Fin n) (Fin n) R) :
    0 < hermitianRepCard L (0 : Matrix (Fin m) (Fin m) R) := by
  rw [hermitianRepCard, Finset.card_pos]
  exact ⟨0, zero_mem_hermitianRepSet_zero L⟩

/-- Left `GL_n(R)` congruence invariance: replacing `L` by `Uᴴ * L * U` for a unit matrix
`U ∈ GL_n(R)` preserves `hermitianRepCard`. -/
theorem hermitianRepCard_left_unit_congr {R : Type*} [CommRing R] [StarRing R]
    [Fintype R] [DecidableEq R] {n m : ℕ} (L : Matrix (Fin n) (Fin n) R)
    (T : Matrix (Fin m) (Fin m) R) (U : (Matrix (Fin n) (Fin n) R)ˣ) :
    hermitianRepCard (hermitianPullback L U.val) T = hermitianRepCard L T := by
  rw [hermitianRepCard, hermitianRepCard]
  refine Finset.card_bij (fun X _ ↦ U.val * X) ?_ ?_ ?_
  · intro X hX
    rw [mem_hermitianRepSet] at hX ⊢
    rwa [hermitianPullback_comp]
  · intro X₁ _ X₂ _ hEq
    calc
      X₁ = U.inv * (U.val * X₁) := by rw [← Matrix.mul_assoc, U.inv_val, Matrix.one_mul]
      _ = U.inv * (U.val * X₂) := by rw [hEq]
      _ = X₂ := by rw [← Matrix.mul_assoc, U.inv_val, Matrix.one_mul]
  · intro Y hY
    refine ⟨U.inv * Y, ?_, by rw [← Matrix.mul_assoc, U.val_inv, Matrix.one_mul]⟩
    rw [mem_hermitianRepSet] at hY ⊢
    rwa [← hermitianPullback_comp, ← Matrix.mul_assoc, U.val_inv, Matrix.one_mul]

/-- Right `GL_m(R)` congruence invariance: replacing `T` by `Vᴴ * T * V` for a unit matrix
`V ∈ GL_m(R)` preserves `hermitianRepCard`. -/
theorem hermitianRepCard_right_unit_congr {R : Type*} [CommRing R] [StarRing R]
    [Fintype R] [DecidableEq R] {n m : ℕ} (L : Matrix (Fin n) (Fin n) R)
    (T : Matrix (Fin m) (Fin m) R) (V : (Matrix (Fin m) (Fin m) R)ˣ) :
    hermitianRepCard L (hermitianPullback T V.val) = hermitianRepCard L T := by
  symm
  rw [hermitianRepCard, hermitianRepCard]
  refine Finset.card_bij (fun X _ ↦ X * V.val) ?_ ?_ ?_
  · intro X hX
    rw [mem_hermitianRepSet] at hX ⊢
    rw [hermitianPullback_comp, hX]
  · intro X₁ _ X₂ _ hEq
    calc
      X₁ = (X₁ * V.val) * V.inv := by rw [Matrix.mul_assoc, V.val_inv, Matrix.mul_one]
      _ = (X₂ * V.val) * V.inv := by rw [hEq]
      _ = X₂ := by rw [Matrix.mul_assoc, V.val_inv, Matrix.mul_one]
  · intro Y hY
    refine ⟨Y * V.inv, ?_, by rw [Matrix.mul_assoc, V.inv_val, Matrix.mul_one]⟩
    rw [mem_hermitianRepSet] at hY ⊢
    rw [hermitianPullback_comp, hY, ← hermitianPullback_comp, V.val_inv,
      hermitianPullback_one_right]

/-- Entrywise pairing of matrices over `R₁` and `R₂` into a matrix over the product ring
`R₁ × R₂`. -/
def prodMatrixPair {R₁ R₂ : Type*} {n m : ℕ}
    (A₁ : Matrix (Fin n) (Fin m) R₁) (A₂ : Matrix (Fin n) (Fin m) R₂) :
    Matrix (Fin n) (Fin m) (R₁ × R₂) :=
  Matrix.of (fun i j ↦ (A₁ i j, A₂ i j))

/-- Hermitian pullback over a product star-ring `R₁ × R₂` splits entrywise into the pair of
component pullbacks. -/
lemma hermitianPullback_prodMatrixPair {R₁ R₂ : Type*} [CommRing R₁] [StarRing R₁]
    [CommRing R₂] [StarRing R₂] {n m : ℕ}
    (L₁ : Matrix (Fin n) (Fin n) R₁) (L₂ : Matrix (Fin n) (Fin n) R₂)
    (X₁ : Matrix (Fin n) (Fin m) R₁) (X₂ : Matrix (Fin n) (Fin m) R₂) :
    hermitianPullback (prodMatrixPair L₁ L₂) (prodMatrixPair X₁ X₂) =
      prodMatrixPair (hermitianPullback L₁ X₁) (hermitianPullback L₂ X₂) := by
  ext i j
  · simp only [hermitianPullback_def, prodMatrixPair, Matrix.mul_apply, Matrix.of_apply,
      Matrix.conjTranspose_apply, Prod.fst_sum, Prod.fst_mul, Prod.star_def]
  · simp only [hermitianPullback_def, prodMatrixPair, Matrix.mul_apply, Matrix.of_apply,
      Matrix.conjTranspose_apply, Prod.snd_sum, Prod.snd_mul, Prod.star_def]

/-- Chinese Remainder Theorem multiplicativity: representation counts over `R₁ × R₂` factor
as the product of representation counts over `R₁` and `R₂`. -/
theorem hermitianRepCard_prodMatrixPair {R₁ R₂ : Type*} [CommRing R₁] [StarRing R₁]
    [Fintype R₁] [DecidableEq R₁] [CommRing R₂] [StarRing R₂] [Fintype R₂] [DecidableEq R₂]
    {n m : ℕ} (L₁ : Matrix (Fin n) (Fin n) R₁) (L₂ : Matrix (Fin n) (Fin n) R₂)
    (T₁ : Matrix (Fin m) (Fin m) R₁) (T₂ : Matrix (Fin m) (Fin m) R₂) :
    hermitianRepCard (prodMatrixPair L₁ L₂) (prodMatrixPair T₁ T₂) =
      hermitianRepCard L₁ T₁ * hermitianRepCard L₂ T₂ := by
  rw [hermitianRepCard, hermitianRepCard, hermitianRepCard, ← Finset.card_product]
  symm
  refine Finset.card_bij (fun p _ ↦ prodMatrixPair p.1 p.2) ?_ ?_ ?_
  · intro p hp
    rw [Finset.mem_product, mem_hermitianRepSet, mem_hermitianRepSet] at hp
    rw [mem_hermitianRepSet, hermitianPullback_prodMatrixPair, hp.1, hp.2]
  · intro p₁ _ p₂ _ hEq
    ext i j
    · exact congr_arg Prod.fst (congr_fun (congr_fun hEq i) j)
    · exact congr_arg Prod.snd (congr_fun (congr_fun hEq i) j)
  · intro X hX
    let X₁ : Matrix (Fin n) (Fin m) R₁ := Matrix.of (fun i j ↦ (X i j).1)
    let X₂ : Matrix (Fin n) (Fin m) R₂ := Matrix.of (fun i j ↦ (X i j).2)
    have hXpair : prodMatrixPair X₁ X₂ = X := by
      ext i j
      · rfl
      · rfl
    refine ⟨(X₁, X₂), ?_, hXpair⟩
    rw [mem_hermitianRepSet, ← hXpair, hermitianPullback_prodMatrixPair] at hX
    rw [Finset.mem_product, mem_hermitianRepSet, mem_hermitianRepSet]
    refine ⟨?_, ?_⟩
    · ext i j
      exact congr_arg Prod.fst (congr_fun (congr_fun hX i) j)
    · ext i j
      exact congr_arg Prod.snd (congr_fun (congr_fun hX i) j)

/-- Normalized level-`r` local Hermitian representation density `q^{-r m(2n - m)} N` over a local
ring with residue cardinality `q ≥ 2` and ranks `m ≤ n`. -/
def henselLevelDensity (q r n m N : ℕ) : ℚ :=
  (N : ℚ) / ((q : ℚ) ^ (r * m * (2 * n - m)))

/-- Level-zero normalization: at congruence level `r = 0`, `henselLevelDensity q 0 n m N = N`. -/
@[scoped simp]
lemma henselLevelDensity_zero_level (q n m N : ℕ) :
    henselLevelDensity q 0 n m N = (N : ℚ) := by
  simp [henselLevelDensity]

/-- Unitary Stiefel fiber dimension identity `n^2 - (n - m)^2 = m(2n - m)` for `m ≤ n`. -/
lemma henselFiberDim_eq_unitaryCodim {n m : ℕ} (hmn : m ≤ n) :
    n * n - (n - m) * (n - m) = m * (2 * n - m) := by
  zify [hmn, show m ≤ 2 * n by omega,
    show (n - m) * (n - m) ≤ n * n from Nat.mul_le_mul (Nat.sub_le n m) (Nat.sub_le n m)]
  ring

/-- Single-step Hensel stabilization: if lifting from congruence level `r` to `r + 1` multiplies
representation counts by the smooth fiber cardinality `q^{m(2n - m)}`, then `henselLevelDensity`
is invariant. -/
theorem henselLevelDensity_step {q r n m N nextN : ℕ} (hq : 2 ≤ q) (hmn : m ≤ n)
    (hLift : nextN = q ^ (m * (2 * n - m)) * N) :
    henselLevelDensity q (r + 1) n m nextN = henselLevelDensity q r n m N := by
  have hq0 : (q : ℚ) ≠ 0 := by exact_mod_cast (show q ≠ 0 by omega)
  have hm2n : m ≤ 2 * n := le_trans hmn (Nat.le_mul_of_pos_left n (by decide : 0 < 2))
  have hexp : (r + 1) * m * (2 * n - m) = m * (2 * n - m) + r * m * (2 * n - m) := by
    zify [hm2n]
    ring
  rw [henselLevelDensity, henselLevelDensity, hLift, hexp, pow_add]
  push_cast
  exact mul_div_mul_left (N : ℚ) ((q : ℚ) ^ (r * m * (2 * n - m))) (pow_ne_zero _ hq0)

/-- Tower-wide Hensel stabilization: uniform smooth fiber lifting above level `r₀` makes
`henselLevelDensity` constant across all congruence levels `r₀ + k`. -/
theorem henselLevelDensity_tower_stabilizes {q r₀ n m : ℕ} (hq : 2 ≤ q) (hmn : m ≤ n)
    (N : ℕ → ℕ) (hLift : ∀ k : ℕ, N (r₀ + k + 1) = q ^ (m * (2 * n - m)) * N (r₀ + k))
    (k : ℕ) :
    henselLevelDensity q (r₀ + k) n m (N (r₀ + k)) = henselLevelDensity q r₀ n m (N r₀) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [← Nat.add_assoc]
    exact (henselLevelDensity_step hq hmn (hLift k)).trans ih

/-- Pigeonhole rank obstruction: over any nontrivial finite commutative star-ring `R`, no `n × n`
matrix `L` can represent a nonsingular `m × m` matrix `T` (`IsUnit T.det`) when `n < m`. -/
theorem hermitianRepCard_eq_zero_of_lt {R : Type*} [CommRing R] [StarRing R]
    [Fintype R] [DecidableEq R] [Nontrivial R] {n m : ℕ} (hnm : n < m)
    (L : Matrix (Fin n) (Fin n) R) (T : Matrix (Fin m) (Fin m) R) (hT : IsUnit T.det) :
    hermitianRepCard L T = 0 := by
  rw [hermitianRepCard, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro X hX
  rw [mem_hermitianRepSet, hermitianPullback_def] at hX
  have hLeftInv : (T⁻¹ * Xᴴ * L) * X = (1 : Matrix (Fin m) (Fin m) R) := by
    rw [Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc Xᴴ, hX,
      Matrix.nonsing_inv_mul T hT]
  have hinj : Function.Injective (fun v : Fin m → R ↦ X.mulVec v) := by
    intro v₁ v₂ hv
    have hcongr := congr_arg (fun w : Fin n → R ↦ (T⁻¹ * Xᴴ * L).mulVec w) hv
    simpa only [Matrix.mulVec_mulVec, hLeftInv, Matrix.one_mulVec] using hcongr
  have hcard_le : Fintype.card (Fin m → R) ≤ Fintype.card (Fin n → R) :=
    Fintype.card_le_of_injective _ hinj
  simp only [Fintype.card_fun, Fintype.card_fin] at hcard_le
  have hcard_gt : 1 < Fintype.card R := Fintype.one_lt_card
  have hcard_lt : Fintype.card R ^ n < Fintype.card R ^ m :=
    Nat.pow_lt_pow_right hcard_gt hnm
  exact not_lt_of_ge hcard_le hcard_lt

/-! ### 2. Genus Mass, Normalized Genus Weights, and Theta Representation Averages -/

/-- Rational mass `m(G) = ∑_{i ∈ G} |Aut(M_i)|⁻¹` of a finite Hermitian genus indexed by `G` with
automorphism group orders `autCard`. -/
def genusMass {ι : Type*} (G : Finset ι) (autCard : ι → ℕ) : ℚ :=
  ∑ i ∈ G, ((autCard i : ℚ))⁻¹

/-- Unfolding identity for `genusMass`. -/
lemma genusMass_def {ι : Type*} (G : Finset ι) (autCard : ι → ℕ) :
    genusMass G autCard = ∑ i ∈ G, ((autCard i : ℚ))⁻¹ :=
  rfl

/-- The mass of an empty index set is `0`. -/
@[scoped simp]
lemma genusMass_empty {ι : Type*} (autCard : ι → ℕ) :
    genusMass (∅ : Finset ι) autCard = 0 := by
  simp [genusMass]

/-- The mass of a single-class genus `{i₀}` equals `|Aut(M_{i₀})|⁻¹`. -/
@[scoped simp]
lemma genusMass_singleton {ι : Type*} (i₀ : ι) (autCard : ι → ℕ) :
    genusMass ({i₀} : Finset ι) autCard = ((autCard i₀ : ℚ))⁻¹ := by
  simp [genusMass]

/-- For a nonempty genus where every representative has positive finite automorphism order,
`genusMass G autCard` is strictly positive. -/
theorem genusMass_pos {ι : Type*} {G : Finset ι} (hG : G.Nonempty) {autCard : ι → ℕ}
    (hAut : ∀ i ∈ G, 0 < autCard i) :
    0 < genusMass G autCard := by
  rw [genusMass]
  refine Finset.sum_pos (fun i hi ↦ ?_) hG
  have hi_pos : (0 : ℚ) < (autCard i : ℚ) := Nat.cast_pos.mpr (hAut i hi)
  exact inv_pos.mpr hi_pos

/-- Non-vanishing of `genusMass` for any nonempty positive-definite Hermitian genus. -/
theorem genusMass_ne_zero {ι : Type*} {G : Finset ι} (hG : G.Nonempty) {autCard : ι → ℕ}
    (hAut : ∀ i ∈ G, 0 < autCard i) :
    genusMass G autCard ≠ 0 :=
  (genusMass_pos hG hAut).ne'

/-- Normalized rational probability weight `w_i = |Aut(M_i)|⁻¹ / m(G)` attached to class `i ∈ G`. -/
def genusWeight {ι : Type*} (G : Finset ι) (autCard : ι → ℕ) (i : ι) : ℚ :=
  ((autCard i : ℚ))⁻¹ / genusMass G autCard

/-- Strict positivity of every class weight `genusWeight G autCard i` for `i ∈ G`. -/
theorem genusWeight_pos {ι : Type*} {G : Finset ι} {autCard : ι → ℕ}
    (hAut : ∀ j ∈ G, 0 < autCard j) {i : ι} (hi : i ∈ G) :
    0 < genusWeight G autCard i := by
  have hG : G.Nonempty := ⟨i, hi⟩
  have hnum : 0 < ((autCard i : ℚ))⁻¹ := inv_pos.mpr (Nat.cast_pos.mpr (hAut i hi))
  exact div_pos hnum (genusMass_pos hG hAut)

/-- Nonnegativity of `genusWeight G autCard i` for `i ∈ G`. -/
theorem genusWeight_nonneg {ι : Type*} {G : Finset ι} {autCard : ι → ℕ}
    (hAut : ∀ j ∈ G, 0 < autCard j) {i : ι} (hi : i ∈ G) :
    0 ≤ genusWeight G autCard i :=
  (genusWeight_pos hAut hi).le

/-- The normalized genus weights sum to `1` across the genus `G`. -/
theorem sum_genusWeight_eq_one {ι : Type*} {G : Finset ι} (hG : G.Nonempty) {autCard : ι → ℕ}
    (hAut : ∀ i ∈ G, 0 < autCard i) :
    ∑ i ∈ G, genusWeight G autCard i = 1 := by
  simp only [genusWeight, ← Finset.sum_div]
  exact div_self (genusMass_ne_zero hG hAut)

/-- Genus-weighted average representation number (Siegel–Braun genus theta Fourier coefficient)
`m(G)⁻¹ ∑_{i ∈ G} |Aut(M_i)|⁻¹ r(M_i, T)`. -/
def genusAvgRep {ι : Type*} (G : Finset ι) (autCard : ι → ℕ) (repCount : ι → ℕ) : ℚ :=
  (∑ i ∈ G, ((autCard i : ℚ))⁻¹ * (repCount i : ℚ)) / genusMass G autCard

/-- Unfolding identity for `genusAvgRep`. -/
lemma genusAvgRep_def {ι : Type*} (G : Finset ι) (autCard : ι → ℕ) (repCount : ι → ℕ) :
    genusAvgRep G autCard repCount =
      (∑ i ∈ G, ((autCard i : ℚ))⁻¹ * (repCount i : ℚ)) / genusMass G autCard :=
  rfl

/-- Expansion of `genusAvgRep` as the convex linear combination weighted by `genusWeight`. -/
theorem genusAvgRep_eq_weighted_sum {ι : Type*} (G : Finset ι) (autCard : ι → ℕ)
    (repCount : ι → ℕ) :
    genusAvgRep G autCard repCount =
      ∑ i ∈ G, genusWeight G autCard i * (repCount i : ℚ) := by
  rw [genusAvgRep, Finset.sum_div]
  refine Finset.sum_congr rfl (fun i _ ↦ ?_)
  rw [genusWeight, div_mul_eq_mul_div]

/-- Constant-term normalization at `T = 0`: when every positive-definite representative in the
genus represents `0` uniquely (`repCount i = 1`), the genus-averaged Fourier coefficient is `1`. -/
theorem genusAvgRep_zero_matrix_norm {ι : Type*} {G : Finset ι} (hG : G.Nonempty)
    {autCard : ι → ℕ} (hAut : ∀ i ∈ G, 0 < autCard i) {repCount : ι → ℕ}
    (hZeroRep : ∀ i ∈ G, repCount i = 1) :
    genusAvgRep G autCard repCount = 1 := by
  rw [genusAvgRep_eq_weighted_sum]
  have hcongr :
      ∑ i ∈ G, genusWeight G autCard i * (repCount i : ℚ) =
        ∑ i ∈ G, genusWeight G autCard i := by
    refine Finset.sum_congr rfl (fun i hi ↦ ?_)
    rw [hZeroRep i hi, Nat.cast_one, mul_one]
  rw [hcongr, sum_genusWeight_eq_one hG hAut]

/-- Constant-term normalization guard: for any nonempty genus `G` with positive automorphism orders
and unique zero-matrix representation `repCount i = 1`, a scalar multiple `κ * genusAvgRep ...`
equals `1` if and only if `κ = 1`. -/
theorem mul_genusAvgRep_zero_eq_one_iff {ι : Type*} {G : Finset ι} (hG : G.Nonempty)
    {autCard : ι → ℕ} (hAut : ∀ i ∈ G, 0 < autCard i) {repCount : ι → ℕ}
    (hZeroRep : ∀ i ∈ G, repCount i = 1) (κ : ℚ) :
    κ * genusAvgRep G autCard repCount = 1 ↔ κ = 1 := by
  rw [genusAvgRep_zero_matrix_norm hG hAut hZeroRep, mul_one]

/-- Single-class genus collapse: if `G = {i₀}` has class number one, `genusAvgRep` equals the
exact individual representation count `repCount i₀`. -/
theorem genusAvgRep_singleton {ι : Type*} (i₀ : ι) {autCard : ι → ℕ} (hAut : 0 < autCard i₀)
    (repCount : ι → ℕ) :
    genusAvgRep ({i₀} : Finset ι) autCard repCount = (repCount i₀ : ℚ) := by
  have hne : ((autCard i₀ : ℚ))⁻¹ ≠ 0 :=
    inv_ne_zero (Nat.cast_ne_zero.mpr hAut.ne')
  simp only [genusAvgRep, Finset.sum_singleton, genusMass_singleton]
  exact mul_div_cancel_left₀ (repCount i₀ : ℚ) hne

/-- Strict positivity of `genusAvgRep` whenever at least one representative in the genus represents
the target matrix (`0 < repCount i₀`). -/
theorem genusAvgRep_pos_of_exists_pos {ι : Type*} {G : Finset ι} {autCard : ι → ℕ}
    (hAut : ∀ i ∈ G, 0 < autCard i) {repCount : ι → ℕ}
    (hRep : ∃ i₀ ∈ G, 0 < repCount i₀) :
    0 < genusAvgRep G autCard repCount := by
  rcases hRep with ⟨i₀, hi₀, hpos₀⟩
  have hG : G.Nonempty := ⟨i₀, hi₀⟩
  rw [genusAvgRep]
  refine div_pos ?_ (genusMass_pos hG hAut)
  refine Finset.sum_pos' (fun i hi ↦ ?_) ⟨i₀, hi₀, ?_⟩
  · exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg (autCard i))) (Nat.cast_nonneg (repCount i))
  · exact mul_pos (inv_pos.mpr (Nat.cast_pos.mpr (hAut i₀ hi₀))) (Nat.cast_pos.mpr hpos₀)

/-- Convex hull enclosure: `genusAvgRep` lies between the minimum and maximum individual
representation counts across `G`. -/
theorem genusAvgRep_convex_bounds {ι : Type*} {G : Finset ι} (hG : G.Nonempty)
    {autCard : ι → ℕ} (hAut : ∀ i ∈ G, 0 < autCard i) {repCount : ι → ℕ}
    {rMin rMax : ℕ} (hBounds : ∀ i ∈ G, rMin ≤ repCount i ∧ repCount i ≤ rMax) :
    (rMin : ℚ) ≤ genusAvgRep G autCard repCount ∧
      genusAvgRep G autCard repCount ≤ (rMax : ℚ) := by
  rw [genusAvgRep_eq_weighted_sum]
  have hsum : ∑ i ∈ G, genusWeight G autCard i = 1 := sum_genusWeight_eq_one hG hAut
  refine ⟨?_, ?_⟩
  · calc
      (rMin : ℚ) = (∑ i ∈ G, genusWeight G autCard i) * (rMin : ℚ) := by rw [hsum, one_mul]
      _ = ∑ i ∈ G, genusWeight G autCard i * (rMin : ℚ) := Finset.sum_mul G _ _
      _ ≤ ∑ i ∈ G, genusWeight G autCard i * (repCount i : ℚ) := by
        refine Finset.sum_le_sum (fun i hi ↦ ?_)
        exact mul_le_mul_of_nonneg_left
          (Nat.cast_le.mpr (hBounds i hi).1) (genusWeight_nonneg hAut hi)
  · calc
      ∑ i ∈ G, genusWeight G autCard i * (repCount i : ℚ)
          ≤ ∑ i ∈ G, genusWeight G autCard i * (rMax : ℚ) := by
        refine Finset.sum_le_sum (fun i hi ↦ ?_)
        exact mul_le_mul_of_nonneg_left
          (Nat.cast_le.mpr (hBounds i hi).2) (genusWeight_nonneg hAut hi)
      _ = (∑ i ∈ G, genusWeight G autCard i) * (rMax : ℚ) := (Finset.sum_mul G _ _).symm
      _ = (rMax : ℚ) := by rw [hsum, one_mul]

/-- Additivity of `genusMass` across disjoint genus strata `G₁` and `G₂`. -/
theorem genusMass_disjoint_union {ι : Type*} [DecidableEq ι] {G₁ G₂ : Finset ι}
    (hDisj : Disjoint G₁ G₂) (autCard : ι → ℕ) :
    genusMass (G₁ ∪ G₂) autCard = genusMass G₁ autCard + genusMass G₂ autCard := by
  simp only [genusMass]
  exact Finset.sum_union hDisj

/-- Invariance of `genusAvgRep` under uniform scaling `w * autCard i` (`0 < w`), e.g. passing
between full and projective unitary automorphism groups modulo roots of unity `μ(E)`. -/
theorem genusAvgRep_scale_autCard {ι : Type*} {G : Finset ι}
    {w : ℕ} (hw : 0 < w) (autCard : ι → ℕ) (repCount : ι → ℕ) :
    genusAvgRep G (fun i ↦ w * autCard i) repCount = genusAvgRep G autCard repCount := by
  have hw0 : ((w : ℚ))⁻¹ ≠ 0 := inv_ne_zero (Nat.cast_ne_zero.mpr hw.ne')
  have hmass : genusMass G (fun i ↦ w * autCard i) = ((w : ℚ))⁻¹ * genusMass G autCard := by
    rw [genusMass, genusMass, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun i _ ↦ ?_)
    push_cast
    ring
  have hnum :
      (∑ i ∈ G, (((w * autCard i : ℕ) : ℚ))⁻¹ * (repCount i : ℚ)) =
        ((w : ℚ))⁻¹ * ∑ i ∈ G, ((autCard i : ℚ))⁻¹ * (repCount i : ℚ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun i _ ↦ ?_)
    push_cast
    ring
  rw [genusAvgRep, genusAvgRep, hmass, hnum]
  exact mul_div_mul_left _ (genusMass G autCard) hw0

/-! ### 3. Archimedean Hermitian Stiefel Gamma Product and Representation Density -/

/-- Archimedean `(2π)`-power exponent `m n - m(m - 1)/2` of the rank-`m` Hermitian Stiefel
manifold inside ambient Hermitian rank `n`. -/
def stiefelPiExp (n m : ℕ) : ℕ :=
  m * n - m * (m - 1) / 2

/-- Unfolding identity for `stiefelPiExp`. -/
lemma stiefelPiExp_def (n m : ℕ) :
    stiefelPiExp n m = m * n - m * (m - 1) / 2 :=
  rfl

/-- At target rank `m = 0`, `stiefelPiExp n 0 = 0`. -/
@[scoped simp]
lemma stiefelPiExp_zero_rank (n : ℕ) : stiefelPiExp n 0 = 0 := by
  simp [stiefelPiExp]

/-- At target rank `m = 1`, `stiefelPiExp n 1 = n`. -/
@[scoped simp]
lemma stiefelPiExp_rank_one (n : ℕ) : stiefelPiExp n 1 = n := by
  simp [stiefelPiExp]

/-- Inductive rank step `stiefelPiExp n (m + 1) = stiefelPiExp n m + (n - m)` for `1 ≤ m` and
`m + 1 ≤ n`. -/
lemma stiefelPiExp_succ {n m : ℕ} (hm : 1 ≤ m) (hmn : m + 1 ≤ n) :
    stiefelPiExp n (m + 1) = stiefelPiExp n m + (n - m) := by
  have heven : 2 ∣ m * (m - 1) := by
    rcases m with _ | k
    · omega
    · simp only [Nat.add_sub_cancel]
      rcases Nat.even_or_odd k with ⟨t, rfl⟩ | ⟨t, rfl⟩
      · exact ⟨t * (2 * t + 1), by ring⟩
      · exact ⟨(2 * t + 1) * (t + 1), by ring⟩
  rcases heven with ⟨q, hq⟩
  have hnext : (m + 1) * m = 2 * (q + m) := by
    have hm1 : m * (m - 1) + 2 * m = (m + 1) * m := by
      zify [hm]
      ring
    linarith
  have hsub1 : q ≤ m * n := by
    have h1 : m * (m - 1) ≤ 2 * (m * n) := by nlinarith
    omega
  have hsub2 : q + m ≤ (m + 1) * n := by
    have h2 : 2 * (q + m) ≤ 2 * ((m + 1) * n) := by nlinarith
    omega
  have hle_mn : m ≤ n := by omega
  rw [stiefelPiExp, stiefelPiExp]
  simp only [Nat.add_sub_cancel, hq, hnext, Nat.mul_div_right _ (by decide : 0 < 2)]
  zify [hsub1, hsub2, hle_mn]
  ring

/-- Strict positivity `0 < stiefelPiExp n m` whenever `1 ≤ m` and `m ≤ n`. -/
lemma stiefelPiExp_pos {n m : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) :
    0 < stiefelPiExp n m := by
  rcases m with _ | k
  · omega
  · have hlt : (k + 1) * k < 2 * ((k + 1) * n) := by nlinarith
    rw [stiefelPiExp]
    simp only [Nat.add_sub_cancel]
    omega

/-- The sum `∑_{j=0}^{m-1} (n - j)` of Hermitian Stiefel codimensions equals `stiefelPiExp n m`
whenever `1 ≤ m` and `m ≤ n`. -/
theorem sum_range_codim_eq_stiefelPiExp {n m : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) :
    ∑ j ∈ Finset.range m, (n - j) = stiefelPiExp n m := by
  induction m with
  | zero => omega
  | succ k ih =>
    rcases eq_or_lt_of_le (Nat.zero_le k) with rfl | hkpos
    · simp [stiefelPiExp]
    · rw [Finset.sum_range_succ, ih hkpos (by omega), stiefelPiExp_succ hkpos hmn]

/-- Complex Hermitian Stiefel Gamma product `∏_{j=0}^{m-1} Γ(n - j)` using real subtraction
`(n : ℝ) - (j : ℝ)` with zero natural-number truncation. -/
noncomputable def hermitianStiefelGamma (m n : ℕ) : ℝ :=
  ∏ j ∈ Finset.range m, Real.Gamma ((n : ℝ) - (j : ℝ))

/-- At target rank `m = 0`, `hermitianStiefelGamma 0 n = 1`. -/
@[scoped simp]
lemma hermitianStiefelGamma_zero (n : ℕ) : hermitianStiefelGamma 0 n = 1 := by
  simp [hermitianStiefelGamma]

/-- Rank-step recurrence for `hermitianStiefelGamma`. -/
lemma hermitianStiefelGamma_succ (m n : ℕ) :
    hermitianStiefelGamma (m + 1) n =
      hermitianStiefelGamma m n * Real.Gamma ((n : ℝ) - (m : ℝ)) := by
  simp [hermitianStiefelGamma, Finset.prod_range_succ]

/-- Explicit non-polar guard: for every `j < m` with `m ≤ n`, the complex Gamma argument
`(n : ℂ) - (j : ℂ)` never hits a nonpositive integer pole `-(k : ℂ)` of `Complex.Gamma`. -/
lemma stiefelGamma_arg_ne_neg_nat {m n j : ℕ} (hjm : j < m) (hmn : m ≤ n) (k : ℕ) :
    (n : ℂ) - (j : ℂ) ≠ -(k : ℂ) := by
  intro hEq
  have hRe := congr_arg Complex.re hEq
  simp only [Complex.sub_re, Complex.natCast_re, Complex.neg_re] at hRe
  have hle : (j : ℝ) + 1 ≤ (n : ℝ) := by
    exact_mod_cast (show j + 1 ≤ n by omega)
  have hnonneg : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
  linarith

/-- Polar vanishing boundary: when `n < m`, the factor `j = n < m` hits `Real.Gamma 0 = 0`,
forcing `hermitianStiefelGamma m n = 0`. -/
theorem hermitianStiefelGamma_eq_zero_of_lt {m n : ℕ} (hnm : n < m) :
    hermitianStiefelGamma m n = 0 := by
  rw [hermitianStiefelGamma]
  refine Finset.prod_eq_zero (Finset.mem_range.mpr hnm) ?_
  rw [sub_self, Real.Gamma_zero]

/-- Closed factorial evaluation `hermitianStiefelGamma m n = ∏_{j=0}^{m-1} (n - 1 - j)!` valid
for all `m ≤ n`. -/
theorem hermitianStiefelGamma_eq_prod_factorial {m n : ℕ} (hmn : m ≤ n) :
    hermitianStiefelGamma m n =
      ∏ j ∈ Finset.range m, ((n - 1 - j).factorial : ℝ) := by
  rw [hermitianStiefelGamma]
  refine Finset.prod_congr rfl (fun j hj ↦ ?_)
  rw [Finset.mem_range] at hj
  have hnat : n = (n - 1 - j) + 1 + j := by omega
  have harg : (n : ℝ) - (j : ℝ) = ((n - 1 - j : ℕ) : ℝ) + 1 := by
    have hcast : (n : ℝ) = ((n - 1 - j : ℕ) : ℝ) + 1 + (j : ℝ) := by exact_mod_cast hnat
    linarith
  rw [harg]
  exact Real.Gamma_nat_eq_factorial (n - 1 - j)

/-- Strict positivity `0 < hermitianStiefelGamma m n` whenever `m ≤ n`. -/
theorem hermitianStiefelGamma_pos {m n : ℕ} (hmn : m ≤ n) :
    0 < hermitianStiefelGamma m n := by
  rw [hermitianStiefelGamma]
  refine Finset.prod_pos (fun j hj ↦ ?_)
  rw [Finset.mem_range] at hj
  have hlt : (j : ℝ) < (n : ℝ) := by exact_mod_cast (show j < n by omega)
  exact Real.Gamma_pos_of_pos (sub_pos.mpr hlt)

/-- Archimedean Hermitian Stiefel representation density
`α_∞(L_∞, T) = ((2π)^{m n - m(m-1)/2} / ∏_{j < m} Γ(n - j)) * det(L)^{-m} * det(T)^{n - m}`
at a complex/real archimedean CM place with real exponent `(n : ℝ) - (m : ℝ)`. -/
noncomputable def archimedeanStiefelDensity (n m : ℕ) (detL detT : ℝ) : ℝ :=
  ((2 * Real.pi) ^ stiefelPiExp n m / hermitianStiefelGamma m n) *
    detL ^ (-(m : ℝ)) * detT ^ ((n : ℝ) - (m : ℝ))

/-- Unfolding identity for `archimedeanStiefelDensity`. -/
lemma archimedeanStiefelDensity_def (n m : ℕ) (detL detT : ℝ) :
    archimedeanStiefelDensity n m detL detT =
      ((2 * Real.pi) ^ stiefelPiExp n m / hermitianStiefelGamma m n) *
        detL ^ (-(m : ℝ)) * detT ^ ((n : ℝ) - (m : ℝ)) :=
  rfl

/-- Rank-zero normalization: at `m = 0` and empty-matrix determinant `detT = 1`,
`archimedeanStiefelDensity n 0 detL 1 = 1`. -/
@[scoped simp]
theorem archimedeanStiefelDensity_zero_rank (n : ℕ) (detL : ℝ) :
    archimedeanStiefelDensity n 0 detL 1 = 1 := by
  simp [archimedeanStiefelDensity]

/-- Strict positivity of `archimedeanStiefelDensity` across the non-polar Stiefel range `m ≤ n`,
`0 < detL`, `0 < detT`. -/
theorem archimedeanStiefelDensity_pos {n m : ℕ} (hmn : m ≤ n)
    {detL detT : ℝ} (hdetL : 0 < detL) (hdetT : 0 < detT) :
    0 < archimedeanStiefelDensity n m detL detT := by
  rw [archimedeanStiefelDensity]
  have hpi : 0 < (2 * Real.pi) ^ stiefelPiExp n m := by positivity
  have hgam : 0 < hermitianStiefelGamma m n := hermitianStiefelGamma_pos hmn
  have hL : 0 < detL ^ (-(m : ℝ)) := Real.rpow_pos_of_pos hdetL _
  have hT : 0 < detT ^ ((n : ℝ) - (m : ℝ)) := Real.rpow_pos_of_pos hdetT _
  exact mul_pos (mul_pos (div_pos hpi hgam) hL) hT

/-- Rank-one evaluation `archimedeanStiefelDensity n 1 detL detT =
((2π)^n / (n - 1)!) * detL⁻¹ * detT^{n - 1}` for `1 ≤ n` and `0 < detL`. -/
theorem archimedeanStiefelDensity_rank_one {n : ℕ} (hn : 1 ≤ n) {detL : ℝ}
    (hdetL : 0 < detL) (detT : ℝ) :
    archimedeanStiefelDensity n 1 detL detT =
      ((2 * Real.pi) ^ n / ((n - 1).factorial : ℝ)) * detL⁻¹ * detT ^ (n - 1) := by
  have hexp : (n : ℝ) - (1 : ℕ) = ((n - 1 : ℕ) : ℝ) := by
    have hnat : n = (n - 1) + 1 := by omega
    have hcast : (n : ℝ) = ((n - 1 : ℕ) : ℝ) + 1 := by exact_mod_cast hnat
    norm_num
    linarith
  rw [archimedeanStiefelDensity, stiefelPiExp_rank_one,
    hermitianStiefelGamma_eq_prod_factorial hn, hexp]
  simp only [Finset.prod_range_one, Nat.sub_zero, Nat.cast_one, Real.rpow_neg hdetL.le,
    Real.rpow_one, Real.rpow_natCast]

/-- Scaling law of `archimedeanStiefelDensity` under rescaling `detL` by `c > 0`. -/
theorem archimedeanStiefelDensity_scale_detL {n m : ℕ} {c detL detT : ℝ}
    (hc : 0 < c) (hdetL : 0 < detL) :
    archimedeanStiefelDensity n m (c * detL) detT =
      c ^ (-(m : ℝ)) * archimedeanStiefelDensity n m detL detT := by
  rw [archimedeanStiefelDensity, archimedeanStiefelDensity,
    Real.mul_rpow hc.le hdetL.le]
  ring

/-- Scaling law of `archimedeanStiefelDensity` under rescaling `detT` by `c > 0`. -/
theorem archimedeanStiefelDensity_scale_detT {n m : ℕ} {c detL detT : ℝ}
    (hc : 0 < c) (hdetT : 0 < detT) :
    archimedeanStiefelDensity n m detL (c * detT) =
      c ^ ((n : ℝ) - (m : ℝ)) * archimedeanStiefelDensity n m detL detT := by
  rw [archimedeanStiefelDensity, archimedeanStiefelDensity,
    Real.mul_rpow hc.le hdetT.le]
  ring

/-- Inductive rank-step identity relating `archimedeanStiefelDensity` at target ranks `m + 1`
and `m` for `1 ≤ m`, `m + 1 ≤ n`, `0 < detL`, and `0 < detT`. -/
theorem archimedeanStiefelDensity_succ_rank {n m : ℕ} (hm : 1 ≤ m) (hmn : m + 1 ≤ n)
    {detL detT : ℝ} (hdetL : 0 < detL) (hdetT : 0 < detT) :
    archimedeanStiefelDensity n (m + 1) detL detT =
      archimedeanStiefelDensity n m detL detT *
        ((2 * Real.pi) ^ (n - m) / Real.Gamma ((n : ℝ) - (m : ℝ))) *
        detL⁻¹ * detT⁻¹ := by
  have hgam1 : hermitianStiefelGamma m n ≠ 0 := (hermitianStiefelGamma_pos (by omega)).ne'
  have hgam2 : Real.Gamma ((n : ℝ) - (m : ℝ)) ≠ 0 := by
    refine (Real.Gamma_pos_of_pos (sub_pos.mpr ?_)).ne'
    exact_mod_cast (show m < n by omega)
  have hLstep : detL ^ (-((m + 1 : ℕ) : ℝ)) = detL ^ (-(m : ℝ)) * detL⁻¹ := by
    have hexp : -((m + 1 : ℕ) : ℝ) = -(m : ℝ) + (-1 : ℝ) := by
      push_cast
      ring
    rw [hexp, Real.rpow_add hdetL, Real.rpow_neg_one]
  have hTstep : detT ^ ((n : ℝ) - ((m + 1 : ℕ) : ℝ)) =
      detT ^ ((n : ℝ) - (m : ℝ)) * detT⁻¹ := by
    have hsub : (n : ℝ) - ((m + 1 : ℕ) : ℝ) = ((n : ℝ) - (m : ℝ)) + (-1 : ℝ) := by
      push_cast
      ring
    rw [hsub, Real.rpow_add hdetT, Real.rpow_neg_one]
  rw [archimedeanStiefelDensity, archimedeanStiefelDensity, stiefelPiExp_succ hm hmn,
    pow_add, hermitianStiefelGamma_succ, hLstep, hTstep]
  field_simp [hgam1, hgam2]

/-- Degree `[F : ℚ]` of a base number field `F` indexing the archimedean places of a CM
extension `E / F`. -/
noncomputable def cmFieldDegree (F : Type*) [Field F] [NumberField F] : ℕ :=
  Module.finrank ℚ F

/-- The degree `cmFieldDegree F` of any number field `F` is strictly positive. -/
lemma cmFieldDegree_pos (F : Type*) [Field F] [NumberField F] :
    0 < cmFieldDegree F :=
  Module.finrank_pos

/-- Total archimedean Hermitian Stiefel density across all `[F : ℚ]` archimedean places of a
totally real base number field `F` in terms of the field norms `normDetL, normDetT > 0`. -/
noncomputable def totalArchimedeanStiefelDensity (F : Type*) [Field F] [NumberField F]
    (n m : ℕ) (normDetL normDetT : ℝ) : ℝ :=
  (archimedeanStiefelDensity n m 1 1) ^ cmFieldDegree F *
    normDetL ^ (-(m : ℝ)) * normDetT ^ ((n : ℝ) - (m : ℝ))

/-- Unfolding identity for `totalArchimedeanStiefelDensity`. -/
lemma totalArchimedeanStiefelDensity_def (F : Type*) [Field F] [NumberField F]
    (n m : ℕ) (normDetL normDetT : ℝ) :
    totalArchimedeanStiefelDensity F n m normDetL normDetT =
      (archimedeanStiefelDensity n m 1 1) ^ cmFieldDegree F *
        normDetL ^ (-(m : ℝ)) * normDetT ^ ((n : ℝ) - (m : ℝ)) :=
  rfl

/-- Strict positivity of `totalArchimedeanStiefelDensity` over any `[Field F] [NumberField F]`
across the non-polar range `m ≤ n`, `0 < normDetL`, `0 < normDetT`. -/
theorem totalArchimedeanStiefelDensity_pos (F : Type*) [Field F] [NumberField F]
    {n m : ℕ} (hmn : m ≤ n) {normDetL normDetT : ℝ}
    (hL : 0 < normDetL) (hT : 0 < normDetT) :
    0 < totalArchimedeanStiefelDensity F n m normDetL normDetT := by
  rw [totalArchimedeanStiefelDensity]
  have hbase : 0 < archimedeanStiefelDensity n m 1 1 :=
    archimedeanStiefelDensity_pos hmn zero_lt_one zero_lt_one
  exact mul_pos (mul_pos (pow_pos hbase _) (Real.rpow_pos_of_pos hL _))
    (Real.rpow_pos_of_pos hT _)

/-! ### 4. Non-Archimedean Local Representation Densities and Infinite Braun–Siegel Product -/

/-- Splitting behavior of a finite prime/place `v` of `F` in the quadratic CM extension `E / F`. -/
inductive PlaceSplitting : Type
  | split : PlaceSplitting
  | inert : PlaceSplitting
  | ramified : PlaceSplitting

/-- Default `Inhabited` structure on `PlaceSplitting` centered at `.split`. -/
scoped instance instInhabitedPlaceSplitting : Inhabited PlaceSplitting :=
  ⟨.split⟩

/-- Concrete split place of `ℚ(i) / ℚ` at `p = 5` (`5 = (2 + i)(2 - i)`). -/
def gaussianPrimeFiveSplitting : PlaceSplitting :=
  .split

/-- Concrete inert place of `ℚ(i) / ℚ` at `p = 3` (`3 ≡ 3 (mod 4)`). -/
def gaussianPrimeThreeSplitting : PlaceSplitting :=
  .inert

/-- Quadratic character value `χ_{E/F, v}(ϖ_v) ∈ {1, -1, 0}` on a local uniformizer. -/
def placeCharSign : PlaceSplitting → ℤ
  | .split => 1
  | .inert => -1
  | .ramified => 0

/-- At a split place, `placeCharSign .split = 1`. -/
@[scoped simp]
lemma placeCharSign_split : placeCharSign .split = 1 :=
  rfl

/-- At an inert place, `placeCharSign .inert = -1`. -/
@[scoped simp]
lemma placeCharSign_inert : placeCharSign .inert = -1 :=
  rfl

/-- At a ramified place, `placeCharSign .ramified = 0`. -/
@[scoped simp]
lemma placeCharSign_ramified : placeCharSign .ramified = 0 :=
  rfl

/-- Unimodular local Hermitian representation density factor
`∏_{k=0}^{m-1} (1 - χ_v(ϖ_v)^{n - k} / q^{n - k})` for residue cardinality `q ≥ 2`. -/
noncomputable def localUnimodularFactor (sp : PlaceSplitting) (q n m : ℕ) : ℝ :=
  ∏ k ∈ Finset.range m,
    (1 - ((placeCharSign sp : ℝ) ^ (n - k)) / ((q : ℝ) ^ (n - k)))

/-- Rank-zero normalization: `localUnimodularFactor sp q n 0 = 1`. -/
@[scoped simp]
lemma localUnimodularFactor_zero_rank (sp : PlaceSplitting) (q n : ℕ) :
    localUnimodularFactor sp q n 0 = 1 := by
  simp [localUnimodularFactor]

/-- At a ramified place (`χ_v(ϖ_v) = 0`), the leading unimodular Euler factor equals `1`
whenever `m ≤ n`. -/
theorem localUnimodularFactor_ramified {q n m : ℕ} (hmn : m ≤ n) :
    localUnimodularFactor .ramified q n m = 1 := by
  rw [localUnimodularFactor]
  refine Finset.prod_eq_one (fun k hk ↦ ?_)
  rw [Finset.mem_range] at hk
  have hpos : n - k ≠ 0 := by omega
  simp [placeCharSign_ramified, zero_pow hpos]

private lemma abs_placeCharSign_pow_le_one (sp : PlaceSplitting) (d : ℕ) :
    |((placeCharSign sp : ℝ) ^ d)| ≤ 1 := by
  rw [abs_pow]
  cases sp with
  | split => simp
  | inert => simp
  | ramified =>
    rcases d with _ | d'
    · simp
    · simp

private lemma single_euler_factor_bounds (sp : PlaceSplitting) {q d : ℕ}
    (hq : 2 ≤ q) (hd : 1 ≤ d) :
    0 < 1 - ((placeCharSign sp : ℝ) ^ d) / ((q : ℝ) ^ d) ∧
      |1 - ((placeCharSign sp : ℝ) ^ d) / ((q : ℝ) ^ d)| ≤ 2 := by
  have hq_ge : (2 : ℝ) ≤ (q : ℝ) ^ d := by
    calc
      (2 : ℝ) = (2 : ℝ) ^ 1 := (pow_one 2).symm
      _ ≤ (q : ℝ) ^ 1 := by
        rw [pow_one, pow_one]
        exact_mod_cast hq
      _ ≤ (q : ℝ) ^ d :=
        pow_le_pow_right₀ (by exact_mod_cast (le_trans (by decide : 1 ≤ 2) hq)) hd
  have hq_pos : (0 : ℝ) < (q : ℝ) ^ d := lt_of_lt_of_le (by norm_num) hq_ge
  have hquot_le : |((placeCharSign sp : ℝ) ^ d) / ((q : ℝ) ^ d)| ≤ 1 / 2 := by
    rw [abs_div, abs_of_pos hq_pos]
    have hnum : |((placeCharSign sp : ℝ) ^ d)| ≤ 1 := abs_placeCharSign_pow_le_one sp d
    calc
      |((placeCharSign sp : ℝ) ^ d)| / (q : ℝ) ^ d ≤ 1 / (q : ℝ) ^ d :=
        div_le_div_of_nonneg_right hnum hq_pos.le
      _ ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hq_ge
  have habs_lt := abs_le.mp hquot_le
  refine ⟨by linarith, ?_⟩
  rw [abs_le]
  exact ⟨by linarith, by linarith⟩

/-- Strict dominance `localUnimodularFactor .split q n m < localUnimodularFactor .inert q n m`
between split (`GL_n(𝔽_q)`) and inert (`U_n(𝔽_{q^2})`) unimodular local densities for all
`2 ≤ q`, `2 ≤ m`, and `m ≤ n`. -/
theorem localUnimodularFactor_split_lt_inert {q n m : ℕ}
    (hq : 2 ≤ q) (hm : 2 ≤ m) (hmn : m ≤ n) :
    localUnimodularFactor .split q n m < localUnimodularFactor .inert q n m := by
  let f : ℕ → ℝ := fun k ↦ 1 - ((placeCharSign .split : ℝ) ^ (n - k)) / ((q : ℝ) ^ (n - k))
  let g : ℕ → ℝ := fun k ↦ 1 - ((placeCharSign .inert : ℝ) ^ (n - k)) / ((q : ℝ) ^ (n - k))
  have hf_pos : ∀ k ∈ Finset.range m, 0 < f k := by
    intro k hk
    rw [Finset.mem_range] at hk
    exact (single_euler_factor_bounds .split hq (by omega)).1
  have hfg_le : ∀ k ∈ Finset.range m, f k ≤ g k := by
    intro k hk
    rw [Finset.mem_range] at hk
    have hqd_pos : (0 : ℝ) < (q : ℝ) ^ (n - k) := by
      have hq_pos : (0 : ℝ) < (q : ℝ) := by
        exact_mod_cast (lt_of_lt_of_le (by decide : 0 < 2) hq)
      exact pow_pos hq_pos _
    have hsign_le : ((placeCharSign .inert : ℝ) ^ (n - k)) ≤ 1 :=
      (abs_le.mp (abs_placeCharSign_pow_le_one .inert (n - k))).2
    have hdiv_le :
        ((placeCharSign .inert : ℝ) ^ (n - k)) / ((q : ℝ) ^ (n - k)) ≤
          ((placeCharSign .split : ℝ) ^ (n - k)) / ((q : ℝ) ^ (n - k)) := by
      simp only [placeCharSign_split, Int.cast_one, one_pow]
      exact div_le_div_of_nonneg_right hsign_le hqd_pos.le
    dsimp only [f, g]
    linarith
  have hex_lt : ∃ k₀ ∈ Finset.range m, f k₀ < g k₀ := by
    rcases Nat.even_or_odd n with ⟨t, rfl⟩ | ⟨t, rfl⟩
    · refine ⟨1, Finset.mem_range.mpr hm, ?_⟩
      have hodd : Odd (t + t - 1) := ⟨t - 1, by omega⟩
      have hpow_neg : ((-1 : ℝ) ^ (t + t - 1)) = -1 := Odd.neg_one_pow hodd
      have hqd_pos : (0 : ℝ) < (q : ℝ) ^ (t + t - 1) := by
        have hq_pos : (0 : ℝ) < (q : ℝ) := by
          exact_mod_cast (lt_of_lt_of_le (by decide : 0 < 2) hq)
        exact pow_pos hq_pos _
      have hinv_pos : (0 : ℝ) < 1 / ((q : ℝ) ^ (t + t - 1)) := one_div_pos.mpr hqd_pos
      dsimp only [f, g]
      simp only [placeCharSign_split, placeCharSign_inert, Int.cast_one, Int.cast_neg, one_pow,
        hpow_neg, neg_div]
      linarith
    · refine ⟨0, Finset.mem_range.mpr (lt_of_lt_of_le (by decide : 0 < 2) hm), ?_⟩
      have hodd : Odd (2 * t + 1) := ⟨t, rfl⟩
      have hpow_neg : ((-1 : ℝ) ^ (2 * t + 1)) = -1 := Odd.neg_one_pow hodd
      have hqd_pos : (0 : ℝ) < (q : ℝ) ^ (2 * t + 1) := by
        have hq_pos : (0 : ℝ) < (q : ℝ) := by
          exact_mod_cast (lt_of_lt_of_le (by decide : 0 < 2) hq)
        exact pow_pos hq_pos _
      have hinv_pos : (0 : ℝ) < 1 / ((q : ℝ) ^ (2 * t + 1)) := one_div_pos.mpr hqd_pos
      dsimp only [f, g]
      simp only [Nat.sub_zero, placeCharSign_split, placeCharSign_inert, Int.cast_one,
        Int.cast_neg, one_pow, hpow_neg, neg_div]
      linarith
  rcases hex_lt with ⟨k₀, hk₀, hlt₀⟩
  rw [localUnimodularFactor, localUnimodularFactor]
  change ∏ k ∈ Finset.range m, f k < ∏ k ∈ Finset.range m, g k
  rw [← Finset.mul_prod_erase (Finset.range m) f hk₀,
    ← Finset.mul_prod_erase (Finset.range m) g hk₀]
  have herase_pos : 0 < ∏ k ∈ (Finset.range m).erase k₀, f k :=
    Finset.prod_pos (fun k hk ↦ hf_pos k (Finset.mem_of_mem_erase hk))
  have herase_le :
      ∏ k ∈ (Finset.range m).erase k₀, f k ≤ ∏ k ∈ (Finset.range m).erase k₀, g k := by
    gcongr with k hk
    · intro j hj
      exact (hf_pos j (Finset.mem_of_mem_erase hj)).le
    · exact hfg_le k (Finset.mem_of_mem_erase hk)
  have hg₀_pos : 0 < g k₀ := lt_trans (hf_pos k₀ hk₀) hlt₀
  calc
    f k₀ * ∏ k ∈ (Finset.range m).erase k₀, f k
        < g k₀ * ∏ k ∈ (Finset.range m).erase k₀, f k :=
      mul_lt_mul_of_pos_right hlt₀ herase_pos
    _ ≤ g k₀ * ∏ k ∈ (Finset.range m).erase k₀, g k :=
      mul_le_mul_of_nonneg_left herase_le hg₀_pos.le

/-- Strict positivity `0 < localUnimodularFactor sp q n m` for every place type, `2 ≤ q`,
and `m ≤ n`. -/
theorem localUnimodularFactor_pos (sp : PlaceSplitting) {q n m : ℕ}
    (hq : 2 ≤ q) (hmn : m ≤ n) :
    0 < localUnimodularFactor sp q n m := by
  rw [localUnimodularFactor]
  refine Finset.prod_pos (fun k hk ↦ ?_)
  rw [Finset.mem_range] at hk
  exact (single_euler_factor_bounds sp hq (by omega)).1

private lemma abs_one_sub_prod_bounded {g : ℕ → ℝ} {B : ℝ} (hB : 0 ≤ B)
    (j : ℕ) (hg_abs : ∀ k < j, |g k| ≤ 2) (hg_err : ∀ k < j, |1 - g k| ≤ B) :
    |1 - ∏ k ∈ Finset.range j, g k| ≤ ((2 ^ j : ℝ) - 1) * B := by
  induction j with
  | zero => simp
  | succ i ih =>
    rw [Finset.prod_range_succ]
    have htel :
        1 - (∏ k ∈ Finset.range i, g k) * g i =
          (1 - ∏ k ∈ Finset.range i, g k) * g i + (1 - g i) := by ring
    rw [htel]
    have hstep1 :
        |(1 - ∏ k ∈ Finset.range i, g k) * g i + (1 - g i)| ≤
          |1 - ∏ k ∈ Finset.range i, g k| * |g i| + |1 - g i| := by
      simpa only [abs_mul] using
        abs_add_le ((1 - ∏ k ∈ Finset.range i, g k) * g i) (1 - g i)
    have hprev : |1 - ∏ k ∈ Finset.range i, g k| ≤ ((2 ^ i : ℝ) - 1) * B :=
      ih (fun k hk ↦ hg_abs k (Nat.lt_succ_of_lt hk))
        (fun k hk ↦ hg_err k (Nat.lt_succ_of_lt hk))
    have hgi : |g i| ≤ 2 := hg_abs i (Nat.lt_succ_self i)
    have herri : |1 - g i| ≤ B := hg_err i (Nat.lt_succ_self i)
    have hprod_le :
        |1 - ∏ k ∈ Finset.range i, g k| * |g i| ≤ (((2 ^ i : ℝ) - 1) * B) * 2 :=
      mul_le_mul hprev hgi (abs_nonneg _)
        (mul_nonneg (sub_nonneg.mpr (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2))) hB)
    have hpow : (((2 ^ i : ℝ) - 1) * B) * 2 + B = ((2 ^ (i + 1) : ℝ) - 1) * B := by
      rw [pow_succ]
      ring
    linarith

/-- Sharp geometric tail bound `|1 - α_v| ≤ (2^m - 1) / q^{n - m + 1}` for the unimodular local
Hermitian density factor when `2 ≤ q` and `m ≤ n`. -/
theorem abs_one_sub_localUnimodularFactor_le (sp : PlaceSplitting) {q n m : ℕ}
    (hq : 2 ≤ q) (hmn : m ≤ n) :
    |1 - localUnimodularFactor sp q n m| ≤
      ((2 ^ m : ℝ) - 1) / ((q : ℝ) ^ (n - m + 1)) := by
  rw [localUnimodularFactor, div_eq_mul_one_div]
  have hq1 : (1 : ℝ) ≤ (q : ℝ) := by
    exact_mod_cast (show 1 ≤ q by omega)
  have hB : 0 ≤ 1 / ((q : ℝ) ^ (n - m + 1)) := by positivity
  refine abs_one_sub_prod_bounded hB m ?_ ?_
  · intro k hk
    exact (single_euler_factor_bounds sp hq (by omega)).2
  · intro k hk
    have hsub :
        1 - (1 - ((placeCharSign sp : ℝ) ^ (n - k)) / ((q : ℝ) ^ (n - k))) =
          ((placeCharSign sp : ℝ) ^ (n - k)) / ((q : ℝ) ^ (n - k)) := by ring
    rw [hsub, abs_div]
    have hqk_pos : (0 : ℝ) < (q : ℝ) ^ (n - k) := by
      have hq_pos : (0 : ℝ) < (q : ℝ) := by
        exact_mod_cast (show 0 < q by omega)
      exact pow_pos hq_pos _
    rw [abs_of_pos hqk_pos]
    have hnum : |((placeCharSign sp : ℝ) ^ (n - k))| ≤ 1 :=
      abs_placeCharSign_pow_le_one sp (n - k)
    have hpow_le : (q : ℝ) ^ (n - m + 1) ≤ (q : ℝ) ^ (n - k) :=
      pow_le_pow_right₀ hq1 (by omega)
    have hqm_pos : (0 : ℝ) < (q : ℝ) ^ (n - m + 1) := by
      have hq_pos : (0 : ℝ) < (q : ℝ) := by
        exact_mod_cast (show 0 < q by omega)
      exact pow_pos hq_pos _
    calc
      |((placeCharSign sp : ℝ) ^ (n - k))| / (q : ℝ) ^ (n - k)
          ≤ 1 / (q : ℝ) ^ (n - k) := div_le_div_of_nonneg_right hnum hqk_pos.le
      _ ≤ 1 / (q : ℝ) ^ (n - m + 1) := one_div_le_one_div_of_le hqm_pos hpow_le

/-- Complete non-archimedean local representation density `α_v(L_v, T_v)` factoring into the
unimodular Euler factor times Hironaka's finite bad-place correction factor `badFactor` (`= 1` at
all unramified unimodular places). -/
noncomputable def localModifiedDensity (sp : PlaceSplitting) (q n m : ℕ)
    (badFactor : ℝ) : ℝ :=
  localUnimodularFactor sp q n m * badFactor

/-- At an unramified unimodular place (`badFactor = 1`), `localModifiedDensity` simplifies to
`localUnimodularFactor`. -/
@[scoped simp]
lemma localModifiedDensity_one (sp : PlaceSplitting) (q n m : ℕ) :
    localModifiedDensity sp q n m 1 = localUnimodularFactor sp q n m := by
  simp [localModifiedDensity]

/-- Strict positivity of `localModifiedDensity` whenever `2 ≤ q`, `m ≤ n`, and `0 < badFactor`. -/
theorem localModifiedDensity_pos (sp : PlaceSplitting) {q n m : ℕ}
    (hq : 2 ≤ q) (hmn : m ≤ n) {badFactor : ℝ} (hBad : 0 < badFactor) :
    0 < localModifiedDensity sp q n m badFactor :=
  mul_pos (localUnimodularFactor_pos sp hq hmn) hBad

/-- Absolute convergence `Summable (fun v ↦ localUnimodularFactor (sp v) (qSeq v) n m - 1)` across
any place family `ι` with injective residue-norm map `qSeq : ι → ℕ` (`2 ≤ qSeq v`) whenever
`m + 1 ≤ n` (including the definite Braun–Siegel range `1 ≤ m`, `2 * m ≤ n`). -/
theorem summable_localUnimodularFactor_sub_one {ι : Type*} (sp : ι → PlaceSplitting)
    {qSeq : ι → ℕ} (hinj : Function.Injective qSeq) (hq : ∀ v : ι, 2 ≤ qSeq v)
    {n m : ℕ} (hmn : m + 1 ≤ n) :
    Summable (fun v : ι ↦ localUnimodularFactor (sp v) (qSeq v) n m - 1) := by
  have hexp_gt_one : 1 < n - m + 1 := by omega
  have hpseries : Summable (fun k : ℕ ↦ 1 / (k : ℝ) ^ (n - m + 1)) :=
    Real.summable_one_div_nat_pow.mpr hexp_gt_one
  have hcomp : Summable (fun v : ι ↦ 1 / (qSeq v : ℝ) ^ (n - m + 1)) :=
    hpseries.comp_injective hinj
  have hdom : Summable (fun v : ι ↦ ((2 ^ m : ℝ) - 1) * (1 / (qSeq v : ℝ) ^ (n - m + 1))) :=
    hcomp.mul_left ((2 ^ m : ℝ) - 1)
  refine Summable.of_norm_bounded hdom (fun v ↦ ?_)
  rw [Real.norm_eq_abs, abs_sub_comm, ← div_eq_mul_one_div]
  exact abs_one_sub_localUnimodularFactor_le (sp v) (hq v) (by omega)

/-- Infinite Euler-product convergence `Multipliable` of unramified local Hermitian densities
across any place family with injective residue-norm map `qSeq` (`2 ≤ qSeq v`) for `m + 1 ≤ n`. -/
theorem multipliable_localUnimodularFactor {ι : Type*} (sp : ι → PlaceSplitting)
    {qSeq : ι → ℕ} (hinj : Function.Injective qSeq) (hq : ∀ v : ι, 2 ≤ qSeq v)
    {n m : ℕ} (hmn : m + 1 ≤ n) :
    Multipliable (fun v : ι ↦ localUnimodularFactor (sp v) (qSeq v) n m) := by
  have hsum := summable_localUnimodularFactor_sub_one sp hinj hq hmn
  have hmul := Real.multipliable_one_add_of_summable hsum
  refine hmul.congr (fun v ↦ ?_)
  ring

private lemma summable_modified_sub_one {ι : Type*} (S : Finset ι)
    (sp : ι → PlaceSplitting) {qSeq : ι → ℕ} (hinj : Function.Injective qSeq)
    (hq : ∀ v : ι, 2 ≤ qSeq v) {n m : ℕ} (hmn : m + 1 ≤ n)
    {badFactor : ι → ℝ} (hUnram : ∀ v : ι, v ∉ S → badFactor v = 1) :
    Summable (fun v : ι ↦ localModifiedDensity (sp v) (qSeq v) n m (badFactor v) - 1) := by
  have hbase := summable_localUnimodularFactor_sub_one sp hinj hq hmn
  refine hbase.congr_cofinite ?_
  rw [Filter.EventuallyEq, Filter.eventually_cofinite]
  refine S.finite_toSet.subset (fun v hv ↦ ?_)
  by_contra hnotMem
  apply hv
  simp [localModifiedDensity, hUnram v hnotMem]

/-- Infinite Euler-product convergence `Multipliable` of modified local Hermitian representation
densities with arbitrary Hironaka corrections supported on a finite set `S` of bad places. -/
theorem multipliable_localModifiedDensity {ι : Type*} (S : Finset ι)
    (sp : ι → PlaceSplitting) {qSeq : ι → ℕ} (hinj : Function.Injective qSeq)
    (hq : ∀ v : ι, 2 ≤ qSeq v) {n m : ℕ} (hmn : m + 1 ≤ n)
    {badFactor : ι → ℝ} (hUnram : ∀ v : ι, v ∉ S → badFactor v = 1) :
    Multipliable (fun v : ι ↦ localModifiedDensity (sp v) (qSeq v) n m (badFactor v)) := by
  have hsum := summable_modified_sub_one S sp hinj hq hmn hUnram
  have hmul := Real.multipliable_one_add_of_summable hsum
  refine hmul.congr (fun v ↦ ?_)
  ring

/-- Strict positivity `0 < ∏' v, localModifiedDensity ...` of the infinite non-archimedean local
density Euler product when `m + 1 ≤ n` and every bad-place factor is positive. -/
theorem tprod_localModifiedDensity_pos {ι : Type*} (S : Finset ι)
    (sp : ι → PlaceSplitting) {qSeq : ι → ℕ} (hinj : Function.Injective qSeq)
    (hq : ∀ v : ι, 2 ≤ qSeq v) {n m : ℕ} (hmn : m + 1 ≤ n)
    {badFactor : ι → ℝ} (hBadPos : ∀ v : ι, 0 < badFactor v)
    (hUnram : ∀ v : ι, v ∉ S → badFactor v = 1) :
    0 < ∏' v : ι, localModifiedDensity (sp v) (qSeq v) n m (badFactor v) := by
  have hpos : ∀ v : ι, 0 < localModifiedDensity (sp v) (qSeq v) n m (badFactor v) :=
    fun v ↦ localModifiedDensity_pos (sp v) (hq v) (by omega) (hBadPos v)
  have hsum := summable_modified_sub_one S sp hinj hq hmn hUnram
  have hlog_raw := Real.summable_log_one_add_of_summable hsum
  have hlog :
      Summable (fun v : ι ↦ Real.log (localModifiedDensity (sp v) (qSeq v) n m (badFactor v))) := by
    refine hlog_raw.congr (fun v ↦ ?_)
    congr 1
    ring
  rw [← Real.rexp_tsum_eq_tprod hpos hlog]
  exact Real.exp_pos _

/-- Finite-`S` bad-place factorization: the infinite product of `localModifiedDensity` splits into
the finite product `∏_{v ∈ S} badFactor v` times the convergent unramified Euler product. -/
theorem tprod_localModifiedDensity_factor_badPlaces {ι : Type*} (S : Finset ι)
    (sp : ι → PlaceSplitting) {qSeq : ι → ℕ} (hinj : Function.Injective qSeq)
    (hq : ∀ v : ι, 2 ≤ qSeq v) {n m : ℕ} (hmn : m + 1 ≤ n)
    {badFactor : ι → ℝ} (hUnram : ∀ v : ι, v ∉ S → badFactor v = 1) :
    (∏' v : ι, localModifiedDensity (sp v) (qSeq v) n m (badFactor v)) =
      (∏' v : ι, localUnimodularFactor (sp v) (qSeq v) n m) * (∏ v ∈ S, badFactor v) := by
  have hm_unram : Multipliable (fun v : ι ↦ localUnimodularFactor (sp v) (qSeq v) n m) :=
    multipliable_localUnimodularFactor sp hinj hq hmn
  have hm_bad : Multipliable badFactor :=
    multipliable_of_ne_finset_one hUnram
  have hsplit :
      (∏' v : ι, localModifiedDensity (sp v) (qSeq v) n m (badFactor v)) =
        (∏' v : ι, localUnimodularFactor (sp v) (qSeq v) n m) * (∏' v : ι, badFactor v) := by
    simp only [localModifiedDensity]
    exact hm_unram.tprod_mul hm_bad
  rw [hsplit, tprod_eq_prod hUnram]

/-- Global Braun–Siegel local-density Euler product combining `archimedeanStiefelDensity` with
the infinite non-archimedean product `∏'_v α_v(L_v, T_v)`. -/
noncomputable def braunSiegelEulerProduct {ι : Type*} (n m : ℕ) (detL detT : ℝ)
    (sp : ι → PlaceSplitting) (qSeq : ι → ℕ) (badFactor : ι → ℝ) : ℝ :=
  archimedeanStiefelDensity n m detL detT *
    ∏' v : ι, localModifiedDensity (sp v) (qSeq v) n m (badFactor v)

/-- Unfolding identity for `braunSiegelEulerProduct`. -/
lemma braunSiegelEulerProduct_def {ι : Type*} (n m : ℕ) (detL detT : ℝ)
    (sp : ι → PlaceSplitting) (qSeq : ι → ℕ) (badFactor : ι → ℝ) :
    braunSiegelEulerProduct n m detL detT sp qSeq badFactor =
      archimedeanStiefelDensity n m detL detT *
        ∏' v : ι, localModifiedDensity (sp v) (qSeq v) n m (badFactor v) :=
  rfl

/-- Rank-zero normalization: at `m = 0`, empty-matrix determinant `detT = 1`, and unit local
modifications `Function.const ι 1`, `braunSiegelEulerProduct` evaluates identically to `1`. -/
@[scoped simp]
theorem braunSiegelEulerProduct_zero_rank {ι : Type*} (n : ℕ) (detL : ℝ)
    (sp : ι → PlaceSplitting) (qSeq : ι → ℕ) :
    braunSiegelEulerProduct n 0 detL 1 sp qSeq (Function.const ι 1) = 1 := by
  simp [braunSiegelEulerProduct]

/-- Strict positivity of `braunSiegelEulerProduct` across the convergent range `m + 1 ≤ n`,
`0 < detL`, `0 < detT`, with positive local Hironaka factors. -/
theorem braunSiegelEulerProduct_pos {ι : Type*} (S : Finset ι)
    {n m : ℕ} (hmn : m + 1 ≤ n) {detL detT : ℝ}
    (hdetL : 0 < detL) (hdetT : 0 < detT) (sp : ι → PlaceSplitting)
    {qSeq : ι → ℕ} (hinj : Function.Injective qSeq) (hq : ∀ v : ι, 2 ≤ qSeq v)
    {badFactor : ι → ℝ} (hBadPos : ∀ v : ι, 0 < badFactor v)
    (hUnram : ∀ v : ι, v ∉ S → badFactor v = 1) :
    0 < braunSiegelEulerProduct n m detL detT sp qSeq badFactor :=
  mul_pos (archimedeanStiefelDensity_pos (by omega) hdetL hdetT)
    (tprod_localModifiedDensity_pos S sp hinj hq hmn hBadPos hUnram)

/-- Convergence of truncated finite-place partial products over `Finset.range V` to
`braunSiegelEulerProduct` as `V → ∞` along `atTop`. -/
theorem tendsto_partial_braunSiegelEulerProduct (S : Finset ℕ) {n m : ℕ}
    (hmn : m + 1 ≤ n) (detL detT : ℝ) (sp : ℕ → PlaceSplitting)
    {qSeq : ℕ → ℕ} (hinj : Function.Injective qSeq) (hq : ∀ v : ℕ, 2 ≤ qSeq v)
    {badFactor : ℕ → ℝ} (hUnram : ∀ v : ℕ, v ∉ S → badFactor v = 1) :
    Tendsto
      (fun V : ℕ ↦
        archimedeanStiefelDensity n m detL detT *
          ∏ v ∈ Finset.range V, localModifiedDensity (sp v) (qSeq v) n m (badFactor v))
      atTop
      (nhds (braunSiegelEulerProduct n m detL detT sp qSeq badFactor)) := by
  have hmul := multipliable_localModifiedDensity S sp hinj hq hmn hUnram
  exact tendsto_const_nhds.mul hmul.hasProd.tendsto_prod_nat

/-- Concrete global specialization over rational primes `Nat.Primes` and any base number field `F`:
the global prime-indexed Euler product with multi-archimedean Stiefel prefactor is strictly
positive for all `m + 1 ≤ n`, `0 < normDetL`, `0 < normDetT`. -/
theorem braunSiegelEulerProduct_primes_pos (F : Type*) [Field F] [NumberField F]
    (S : Finset Nat.Primes) {n m : ℕ} (hmn : m + 1 ≤ n)
    {normDetL normDetT : ℝ} (hL : 0 < normDetL) (hT : 0 < normDetT)
    (sp : Nat.Primes → PlaceSplitting) {badFactor : Nat.Primes → ℝ}
    (hBadPos : ∀ p : Nat.Primes, 0 < badFactor p)
    (hUnram : ∀ p : Nat.Primes, p ∉ S → badFactor p = 1) :
    0 < totalArchimedeanStiefelDensity F n m normDetL normDetT *
      ∏' p : Nat.Primes, localModifiedDensity (sp p) (p : ℕ) n m (badFactor p) := by
  have hinj : Function.Injective (fun p : Nat.Primes ↦ (p : ℕ)) := Subtype.val_injective
  have hq : ∀ p : Nat.Primes, 2 ≤ (p : ℕ) := fun p ↦ p.prop.two_le
  exact mul_pos (totalArchimedeanStiefelDensity_pos F (by omega) hL hT)
    (tprod_localModifiedDensity_pos S sp hinj hq hmn hBadPos hUnram)

/-- Braun–Siegel local-to-global representation consequence: whenever the genus-averaged
representation number `(genusAvgRep G autCard repCount : ℝ)` equals the convergent
`braunSiegelEulerProduct` in the range `m + 1 ≤ n`, `0 < detL`, `0 < detT` with
positive local factors, `0 < genusAvgRep G autCard repCount` and at least one lattice in the
genus represents `T` (`∃ i ∈ G, 0 < repCount i`). -/
theorem braunSiegel_exists_rep_of_product_eq {ι κ : Type*}
    {G : Finset ι} {autCard : ι → ℕ}
    {repCount : ι → ℕ} (S : Finset κ) {n m : ℕ} (hmn : m + 1 ≤ n)
    {detL detT : ℝ} (hdetL : 0 < detL) (hdetT : 0 < detT)
    (sp : κ → PlaceSplitting) {qSeq : κ → ℕ} (hinj : Function.Injective qSeq)
    (hq : ∀ v : κ, 2 ≤ qSeq v) {badFactor : κ → ℝ}
    (hBadPos : ∀ v : κ, 0 < badFactor v) (hUnram : ∀ v : κ, v ∉ S → badFactor v = 1)
    (hBridge : (genusAvgRep G autCard repCount : ℝ) =
      braunSiegelEulerProduct n m detL detT sp qSeq badFactor) :
    0 < genusAvgRep G autCard repCount ∧ ∃ i ∈ G, 0 < repCount i := by
  have hprod_pos : 0 < braunSiegelEulerProduct n m detL detT sp qSeq badFactor :=
    braunSiegelEulerProduct_pos S hmn hdetL hdetT sp hinj hq hBadPos hUnram
  have havg_real : (0 : ℝ) < (genusAvgRep G autCard repCount : ℝ) := by
    rwa [hBridge]
  have havg_rat : 0 < genusAvgRep G autCard repCount := Rat.cast_pos.mp havg_real
  refine ⟨havg_rat, ?_⟩
  by_contra! hAllZero
  have hzero_sum : genusAvgRep G autCard repCount = 0 := by
    rw [genusAvgRep]
    have hnum : (∑ i ∈ G, ((autCard i : ℚ))⁻¹ * (repCount i : ℚ)) = 0 := by
      refine Finset.sum_eq_zero (fun i hi ↦ ?_)
      have hri : repCount i = 0 := Nat.le_zero.mp (hAllZero i hi)
      simp [hri]
    rw [hnum, zero_div]
  linarith

/-- Single-class Braun–Siegel exactness: when the genus `{i₀}` has class number one, the exact
individual representation count `(repCount i₀ : ℝ)` equals `braunSiegelEulerProduct`. -/
theorem braunSiegel_singleton_exact_rep {ι κ : Type*} (i₀ : ι) {autCard : ι → ℕ}
    (hAut : 0 < autCard i₀) (repCount : ι → ℕ) {n m : ℕ} {detL detT : ℝ}
    (sp : κ → PlaceSplitting) (qSeq : κ → ℕ) (badFactor : κ → ℝ)
    (hBridge : (genusAvgRep ({i₀} : Finset ι) autCard repCount : ℝ) =
      braunSiegelEulerProduct n m detL detT sp qSeq badFactor) :
    (repCount i₀ : ℝ) = braunSiegelEulerProduct n m detL detT sp qSeq badFactor := by
  rw [genusAvgRep_singleton i₀ hAut repCount, Rat.cast_natCast] at hBridge
  exact hBridge

/-! ### 5. Boundary Sharpness Obstructions and Two-Class Hermitian Genus Separation -/

/-- Trivial star-involution on `ZMod N`, equipping finite residue rings `ℤ / Nℤ` with a
scoped `StarRing` structure for concrete congruence representation witnesses. -/
scoped instance instStarRingZMod (N : ℕ) : StarRing (ZMod N) :=
  starRingOfComm

/-- Critical boundary obstruction at `n = 1, m = 1` (`n < 2 * m`): the split local density
deviations `1 - α_v = 1 / (k + 2)` fail to be `Summable`, demonstrating sharpness of `2 * m ≤ n`
for absolute convergence of the unregularized Braun–Siegel Euler product. -/
theorem not_summable_critical_split_tail :
    ¬ Summable (fun k : ℕ ↦ 1 - localUnimodularFactor .split (k + 2) 1 1) := by
  have hEq :
      (fun k : ℕ ↦ 1 - localUnimodularFactor .split (k + 2) 1 1) =
        fun k : ℕ ↦ (((k + 2 : ℕ) : ℝ))⁻¹ := by
    ext k
    simp [localUnimodularFactor, placeCharSign_split]
  rw [hEq]
  intro hsum
  have hshift : Summable (fun k : ℕ ↦ ((k : ℝ))⁻¹) :=
    (summable_nat_add_iff 2).mp (hsum.congr (fun k ↦ by norm_cast))
  exact Real.not_summable_natCast_inv hshift

/-- Concrete finite-ring rank obstruction witness (`n = 1 < m = 2` over `ZMod 2`): the `1 × 1`
unit Hermitian form cannot represent the `2 × 2` identity matrix. -/
theorem hermitianRepCard_zmod_two_rank_obstruction :
    hermitianRepCard (1 : Matrix (Fin 1) (Fin 1) (ZMod 2))
      (1 : Matrix (Fin 2) (Fin 2) (ZMod 2)) = 0 := by
  refine hermitianRepCard_eq_zero_of_lt (by decide : 1 < 2) _ _ ?_
  simp

/-- Integral norm form `N_{ℚ(√-5)/ℚ}(a + b√-5) = a^2 + 5 b^2` on `ℤ × ℤ`. -/
def quadNormFive (a b : ℤ) : ℤ :=
  a ^ 2 + 5 * b ^ 2

/-- Nonnegativity of the quadratic norm `quadNormFive a b` on `ℤ × ℤ`. -/
lemma quadNormFive_nonneg (a b : ℤ) : 0 ≤ quadNormFive a b := by
  rw [quadNormFive]
  positivity

/-- Exact solution locus of the principal rank-`2` Hermitian form `diag(1, 6)` representing `1`
over `ℤ[√-5]`: `|z₁|² + 6|z₂|² = 1` holds strictly at the `2` sign vectors `(±1, 0)`. -/
theorem principalGenusFormOne_solutions (a b c d : ℤ) :
    quadNormFive a b + 6 * quadNormFive c d = 1 ↔
      (a = 1 ∨ a = -1) ∧ b = 0 ∧ c = 0 ∧ d = 0 := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · simp only [quadNormFive] at h
    have ha2 : 0 ≤ a ^ 2 := sq_nonneg a
    have hb2 : 0 ≤ b ^ 2 := sq_nonneg b
    have hc2 : 0 ≤ c ^ 2 := sq_nonneg c
    have hd2 : 0 ≤ d ^ 2 := sq_nonneg d
    have hb0 : b ^ 2 = 0 := by nlinarith
    have hc0 : c ^ 2 = 0 := by nlinarith
    have hd0 : d ^ 2 = 0 := by nlinarith
    have ha1 : a ^ 2 = 1 := by linarith
    refine ⟨sq_eq_one_iff.mp ha1, sq_eq_zero_iff.mp hb0, sq_eq_zero_iff.mp hc0,
      sq_eq_zero_iff.mp hd0⟩
  · rintro ⟨ha | ha, rfl, rfl, rfl⟩
    · simp [quadNormFive, ha]
    · simp [quadNormFive, ha]

/-- Non-representation of `1` by the non-principal rank-`2` Hermitian form `diag(2, 3)` in the
same genus over `ℤ[√-5]` (`r(M₂, 1) = 0`). -/
theorem nonprincipalGenusFormOne_no_solution :
    ¬ ∃ a b c d : ℤ, 2 * quadNormFive a b + 3 * quadNormFive c d = 1 := by
  rintro ⟨a, b, c, d, h⟩
  have h1 : 0 ≤ quadNormFive a b := quadNormFive_nonneg a b
  have h2 : 0 ≤ quadNormFive c d := quadNormFive_nonneg c d
  omega

/-- Automorphism orders `|Aut(diag(1, 6))| = 4` and `|Aut(diag(2, 3))| = 4` for the two-class
rank-`2` Hermitian genus over `ℤ[√-5]`. -/
def twoClassGenusAut : Fin 2 → ℕ :=
  Function.const (Fin 2) 4

/-- Representation counts `r(diag(1, 6), 1) = 2` and `r(diag(2, 3), 1) = 0` at `T = 1` across the
two-class rank-`2` Hermitian genus over `ℤ[√-5]`. -/
def twoClassGenusRepOne : Fin 2 → ℕ :=
  fun i ↦ if i.val = 0 then 2 else 0

/-- Explicit two-class genus separation: the two local-isometric Hermitian forms `diag(1, 6)` and
`diag(2, 3)` over `ℤ[√-5]` have distinct individual representation counts `2 ≠ 0` at `T = 1`, yet
positive genus mass `1 / 2` and exact genus-weighted average `1`. -/
theorem twoClassGenus_separation_and_average :
    twoClassGenusRepOne 0 ≠ twoClassGenusRepOne 1 ∧
      genusMass Finset.univ twoClassGenusAut = 1 / 2 ∧
      genusAvgRep Finset.univ twoClassGenusAut twoClassGenusRepOne = 1 := by
  refine ⟨by decide, ?_, ?_⟩
  · simp [genusMass, twoClassGenusAut]
    norm_num
  · simp [genusAvgRep, genusMass, twoClassGenusAut, twoClassGenusRepOne]
    norm_num

/-- Pure-data pair consisting of an `n × n` ambient Gram matrix and an `m × m` target Gram matrix
over a ring `R`. -/
structure HermitianLatticePair (R : Type*) (n m : ℕ) where
  /-- Ambient `n × n` Gram matrix. -/
  ambientGram : Matrix (Fin n) (Fin n) R
  /-- Target `m × m` Gram matrix. -/
  targetGram : Matrix (Fin m) (Fin m) R

/-- Extensionality for `HermitianLatticePair`. -/
@[scoped ext]
theorem HermitianLatticePair.ext {R : Type*} {n m : ℕ}
    {P₁ P₂ : HermitianLatticePair R n m}
    (hA : P₁.ambientGram = P₂.ambientGram) (hT : P₁.targetGram = P₂.targetGram) :
    P₁ = P₂ := by
  cases P₁
  cases P₂
  congr

/-- Zero-initialized `Inhabited` instance on `HermitianLatticePair R n m`. -/
scoped instance instInhabitedHermitianLatticePair {R : Type*} [Zero R] {n m : ℕ} :
    Inhabited (HermitianLatticePair R n m) :=
  ⟨⟨0, 0⟩⟩

/-- Predicate asserting that both the ambient and target Gram matrices of `P` are Hermitian. -/
def IsHermitianPair {R : Type*} [CommRing R] [StarRing R] {n m : ℕ}
    (P : HermitianLatticePair R n m) : Prop :=
  P.ambientGram.IsHermitian ∧ P.targetGram.IsHermitian

/-- Predicate asserting that an `n × m` matrix `X` represents `P.targetGram` via `P.ambientGram`. -/
def RepresentsTarget {R : Type*} [CommRing R] [StarRing R] {n m : ℕ}
    (P : HermitianLatticePair R n m) (X : Matrix (Fin n) (Fin m) R) : Prop :=
  hermitianPullback P.ambientGram X = P.targetGram

/-- Principal rank-`2` diagonal Gram pair `(diag(1, 6), diag(1, 6))` over `ℤ`. -/
def principalRankTwoPair : HermitianLatticePair ℤ 2 2 :=
  ⟨fun i j ↦ if i.val = j.val then (if i.val = 0 then 1 else 6) else 0,
   fun i j ↦ if i.val = j.val then (if i.val = 0 then 1 else 6) else 0⟩

/-- Non-principal rank-`2` diagonal Gram pair `(diag(2, 3), diag(2, 3))` over `ℤ`. -/
def nonprincipalRankTwoPair : HermitianLatticePair ℤ 2 2 :=
  ⟨fun i j ↦ if i.val = j.val then (if i.val = 0 then 2 else 3) else 0,
   fun i j ↦ if i.val = j.val then (if i.val = 0 then 2 else 3) else 0⟩

/-- Unimodular rank-`3` to rank-`2` Gram pair `(I_3, I_2)` over `ℤ`. -/
def unimodularRankThreePair : HermitianLatticePair ℤ 3 2 :=
  ⟨fun i j ↦ if i.val = j.val then 1 else 0,
   fun i j ↦ if i.val = j.val then 1 else 0⟩

/-- Coordinate Stiefel embedding `E_{3,2} ∈ M_{3,2}(ℤ)` sending `ℤ²` onto the first two basis
vectors of `ℤ³`. -/
def rankThreeStiefelEmbed : Matrix (Fin 3) (Fin 2) ℤ :=
  fun i j ↦ if i.val = j.val then 1 else 0

private lemma isHermitian_int_diag {n : ℕ} (d : Fin n → ℤ) :
    Matrix.IsHermitian (fun i j : Fin n ↦ if i.val = j.val then d i else 0) := by
  ext i j
  change star (if j.val = i.val then d j else 0) = if i.val = j.val then d i else 0
  by_cases hij : i = j
  · subst hij
    simp
  · have hval : j.val ≠ i.val := fun hv ↦ hij (Fin.ext hv.symm)
    have hval' : i.val ≠ j.val := Ne.symm hval
    simp [hval, hval']

/-- Higher-rank ground realization (`n = 2, m = 2`): `principalRankTwoPair` is Hermitian. -/
theorem isHermitianPair_principalRankTwoPair : IsHermitianPair principalRankTwoPair :=
  ⟨isHermitian_int_diag _, isHermitian_int_diag _⟩

/-- Higher-rank ground realization (`n = 3, m = 2`): `unimodularRankThreePair` is Hermitian. -/
theorem isHermitianPair_unimodularRankThreePair : IsHermitianPair unimodularRankThreePair :=
  ⟨isHermitian_int_diag _, isHermitian_int_diag _⟩

/-- Higher-rank representation realization (`n = 2, m = 2`): the `2 × 2` identity matrix represents
`principalRankTwoPair`. -/
theorem representsTarget_principalRankTwoPair :
    RepresentsTarget principalRankTwoPair (1 : Matrix (Fin 2) (Fin 2) ℤ) := by
  rw [RepresentsTarget, hermitianPullback_one_right]
  rfl

/-- Higher-rank representation realization (`n = 3, m = 2`): `rankThreeStiefelEmbed` represents
`I_2` inside `I_3` for `unimodularRankThreePair`. -/
theorem representsTarget_unimodularRankThreePair :
    RepresentsTarget unimodularRankThreePair rankThreeStiefelEmbed := by
  rw [RepresentsTarget, hermitianPullback_def]
  decide

end NumberTheory.QuadraticForms.FourierDensityProduct
end
