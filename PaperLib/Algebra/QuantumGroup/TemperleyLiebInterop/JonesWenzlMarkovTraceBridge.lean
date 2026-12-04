module

public import Mathlib.LinearAlgebra.Quotient.Basic
public import Mathlib.RingTheory.TwoSidedIdeal.Basic
public import TauCeti.Algebra.TemperleyLieb.Basic
public import TauCeti.Algebra.TemperleyLieb.JonesWenzl
public import TauCeti.Algebra.TemperleyLieb.MarkovTrace
public import TauCeti.Algebra.TemperleyLieb.Positivity
public import TauCeti.Algebra.TemperleyLieb.QuantumDimension
public import TauCeti.Algebra.TemperleyLieb.SpinPositivity

import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Jones–Wenzl Projectors, Markov Traces, Chebyshev Quantum Dimensions, and GNS Positivity

This module unifies the Temperley–Lieb tower, Jones–Wenzl projections, Markov traces, Chebyshev
quantum dimensions, and GNS radical-quotient positivity in
`namespace QuantumAlgebra.TemperleyLiebInterop`.

## Main definitions

- `QuantumAlgebra.TemperleyLiebInterop.strandInclIter`: iterated strand inclusion
  `TemperleyLieb R δ (n + 1) →ₐ[R] TemperleyLieb R δ (n + 1 + k)` adding `k` straight strands.
- `QuantumAlgebra.TemperleyLiebInterop.normalizedMarkovTrace`: the Markov trace normalized by
  `δ⁻ⁿ` so that `1` has trace `1` and adding a straight strand preserves the trace.
- `QuantumAlgebra.TemperleyLiebInterop.gnsForm`: the Hermitian sesquilinear form
  `(x, y) ↦ tr n (x⋆ * y)` associated to a Markov trace on a commutative star ring.
- `QuantumAlgebra.TemperleyLiebInterop.gnsRadicalSubmodule`,
  `QuantumAlgebra.TemperleyLiebInterop.gnsRadicalIdeal`: the null radical
  `{x | tr n (x⋆ * x) = 0}` as a `ℂ`-submodule and a `⋆`-closed two-sided ideal.
- `QuantumAlgebra.TemperleyLiebInterop.GNSQuotient`,
  `QuantumAlgebra.TemperleyLiebInterop.gnsQuotientForm`: the GNS quotient space and its induced
  positive-definite Hermitian inner product.

## Main results

- `QuantumAlgebra.TemperleyLiebInterop.jonesWenzl_idempotent_cupKill_iff`: bidirectional
  characterization of `jonesWenzl δ n` as the unique normalized idempotent annihilated on both
  sides by all cup-cap generators.
- `QuantumAlgebra.TemperleyLiebInterop.jonesWenzl_mem_center`: `jonesWenzl δ n` is central.
- `QuantumAlgebra.TemperleyLiebInterop.markovTrace_jonesWenzl_eq_quantumDim`: evaluation of the
  spin-model Markov trace on `jonesWenzl δ n` as the Chebyshev quantum integer `[n + 1]`.
- `QuantumAlgebra.TemperleyLiebInterop.isMarkovTrace_jonesWenzl_recurrence`: Wenzl partial-trace
  recurrence telescoping to `[m + 3] = δ [m + 2] - [m + 1]`.
- `QuantumAlgebra.TemperleyLiebInterop.chebyshev_recursion_quantumDim_pos`: three-term Chebyshev
  recursion, strict positivity, and strict monotonicity of `[n + 1]` for `δ ≥ 2`.
- `QuantumAlgebra.TemperleyLiebInterop.isMarkovTrace_map_star`: every Markov trace over a
  commutative star ring with self-adjoint `δ` is automatically `⋆`-preserving.
- `QuantumAlgebra.TemperleyLiebInterop.gnsForm_cauchy_schwarz`: Cauchy–Schwarz inequality for
  positive semidefinite Markov trace forms over `ℂ`.
- `QuantumAlgebra.TemperleyLiebInterop.gnsInnerProduct_posSemidef_of_positivity`: GNS form
  positive semidefiniteness, radical characterization, and positive-definiteness on the GNS
  quotient in the unitary regime `δ ≥ 2`, paired with Jones's admissibility necessity theorem.
- Concrete positive witness at `δ = 2` and negative sharpness witness at inadmissible `δ = 1 / 2`.
-/

public section

namespace QuantumAlgebra.TemperleyLiebInterop

open TauCeti TauCeti.TemperleyLieb
open scoped ComplexOrder

/-! ### Section 1: Uniqueness, Centrality, and Tower Absorption of Jones–Wenzl Projectors -/

section JonesWenzlCharacterization

variable {R : Type*} [CommRing R] {δ : R} {n : ℕ}

/-- **Bidirectional uniqueness characterization of the Jones–Wenzl projector.**
When `[1], …, [n]` are units, an element `f : TemperleyLieb R δ n` equals `jonesWenzl δ n` if and
only if it is idempotent, has augmentation `1`, and is annihilated on both sides by every cup-cap
generator `e δ i`. -/
theorem jonesWenzl_idempotent_cupKill_iff (h : ∀ k ∈ Finset.Icc 1 n, IsUnit (qInt R δ k))
    (f : TemperleyLieb R δ n) :
    f = jonesWenzl δ n ↔
      IsIdempotentElem f ∧ aug f = 1 ∧
        ∀ i : Fin (n - 1), e δ i * f = 0 ∧ f * e δ i = 0 := by
  constructor
  · rintro rfl
    exact ⟨isIdempotentElem_jonesWenzl h, aug_jonesWenzl n,
      fun i ↦ ⟨e_mul_jonesWenzl h i, jonesWenzl_mul_e h i⟩⟩
  · rintro ⟨_, haug, hkill⟩
    exact eq_jonesWenzl_of_e_mul_eq_zero h haug fun i ↦ (hkill i).1

/-- Left-annihilation characterization of the Jones–Wenzl projector: augmentation `1` and left
annihilation by all generators already force equality with `jonesWenzl δ n`. -/
theorem eq_jonesWenzl_iff_aug_and_e_mul (h : ∀ k ∈ Finset.Icc 1 n, IsUnit (qInt R δ k))
    (f : TemperleyLieb R δ n) :
    f = jonesWenzl δ n ↔ aug f = 1 ∧ ∀ i : Fin (n - 1), e δ i * f = 0 :=
  ⟨by rintro rfl; exact ⟨aug_jonesWenzl n, e_mul_jonesWenzl h⟩,
    fun ⟨haug, hkill⟩ ↦ eq_jonesWenzl_of_e_mul_eq_zero h haug hkill⟩

/-- Right-annihilation characterization of the Jones–Wenzl projector. -/
theorem eq_jonesWenzl_iff_aug_and_mul_e (h : ∀ k ∈ Finset.Icc 1 n, IsUnit (qInt R δ k))
    (f : TemperleyLieb R δ n) :
    f = jonesWenzl δ n ↔ aug f = 1 ∧ ∀ i : Fin (n - 1), f * e δ i = 0 :=
  ⟨by rintro rfl; exact ⟨aug_jonesWenzl n, jonesWenzl_mul_e h⟩,
    fun ⟨haug, hkill⟩ ↦ eq_jonesWenzl_of_mul_e_eq_zero h haug hkill⟩

/-- Squaring `jonesWenzl δ n` returns `jonesWenzl δ n` whenever `[1], …, [n]` are units. -/
theorem jonesWenzl_mul_self (h : ∀ k ∈ Finset.Icc 1 n, IsUnit (qInt R δ k)) :
    jonesWenzl δ n * jonesWenzl δ n = jonesWenzl δ n :=
  (isIdempotentElem_jonesWenzl h).eq

/-- The Jones–Wenzl projector commutes with every element of `TemperleyLieb R δ n` when
`[1], …, [n]` are units, since both left and right multiplication reduce to `aug x • f_n`. -/
theorem jonesWenzl_commute_all (h : ∀ k ∈ Finset.Icc 1 n, IsUnit (qInt R δ k))
    (x : TemperleyLieb R δ n) :
    Commute (jonesWenzl δ n) x := by
  rw [commute_iff_eq, jonesWenzl_mul h x, mul_jonesWenzl h x]

/-- When `[1], …, [n]` are units, `jonesWenzl δ n` is a central idempotent in
`TemperleyLieb R δ n`. -/
theorem jonesWenzl_mem_center (h : ∀ k ∈ Finset.Icc 1 n, IsUnit (qInt R δ k)) :
    jonesWenzl δ n ∈ Subring.center (TemperleyLieb R δ n) :=
  Subring.mem_center_iff.mpr fun x ↦ (jonesWenzl_commute_all h x).symm.eq

/-- Over any nontrivial commutative ring, `jonesWenzl δ n` is nonzero because its augmentation
is `1`. -/
theorem jonesWenzl_ne_zero [Nontrivial R] : jonesWenzl δ n ≠ 0 := by
  intro h0
  have h1 : (1 : R) = 0 := by
    calc
      (1 : R) = aug (jonesWenzl δ n) := (aug_jonesWenzl n).symm
      _ = aug (0 : TemperleyLieb R δ n) := by rw [h0]
      _ = 0 := map_zero _
  exact one_ne_zero h1

/-- Over a commutative star ring with self-adjoint loop parameter `δ`, `jonesWenzl δ n` is a
self-adjoint idempotent (projection) whenever `[1], …, [n]` are units. -/
theorem jonesWenzl_selfAdjoint_idempotent [StarRing R] [Fact (IsSelfAdjoint δ)]
    (h : ∀ k ∈ Finset.Icc 1 n, IsUnit (qInt R δ k)) :
    IsSelfAdjoint (jonesWenzl δ n) ∧ IsIdempotentElem (jonesWenzl δ n) :=
  ⟨isSelfAdjoint_jonesWenzl n, isIdempotentElem_jonesWenzl h⟩

end JonesWenzlCharacterization

/-! ### Section 2: Iterated Strand Inclusion and Tower Absorption -/

section StrandInclusionTower

variable {R : Type*} [CommSemiring R]

/-- Iterated strand inclusion adding `k` straight strands on the right:
`TemperleyLieb R δ (n + 1) →ₐ[R] TemperleyLieb R δ (n + k + 1)`. -/
def strandInclIter (δ : R) (n : ℕ) :
    (k : ℕ) → TemperleyLieb R δ (n + 1) →ₐ[R] TemperleyLieb R δ (n + k + 1)
  | 0 => AlgHom.id R _
  | k + 1 => (strandIncl (R := R) (δ := δ) (n := n + k)).comp (strandInclIter δ n k)

/-- Adding zero strands is the identity homomorphism. -/
@[simp]
theorem strandInclIter_zero (δ : R) (n : ℕ) (x : TemperleyLieb R δ (n + 1)) :
    strandInclIter δ n 0 x = x := by
  rfl

/-- Adding `k + 1` strands applies `strandIncl` after adding `k` strands. -/
@[simp]
theorem strandInclIter_succ (δ : R) (n k : ℕ) (x : TemperleyLieb R δ (n + 1)) :
    strandInclIter δ n (k + 1) x = strandIncl (strandInclIter δ n k x) := by
  rfl

/-- Adding one straight strand coincides with `TauCeti.TemperleyLieb.strandIncl`. -/
theorem strandInclIter_one (δ : R) (n : ℕ) (x : TemperleyLieb R δ (n + 1)) :
    strandInclIter δ n 1 x = strandIncl x := by
  rfl

/-- Adding `k` straight strands preserves the augmentation. -/
@[simp]
theorem aug_strandInclIter (δ : R) (n k : ℕ) (x : TemperleyLieb R δ (n + 1)) :
    aug (strandInclIter δ n k x) = aug x := by
  induction k with
  | zero => simp
  | succ k ih => simp [ih]

/-- Adding `k` straight strands commutes with the analytic adjoint. -/
@[simp]
theorem strandInclIter_star [StarRing R] (δ : R) [Fact (IsSelfAdjoint δ)] (n k : ℕ)
    (x : TemperleyLieb R δ (n + 1)) :
    strandInclIter δ n k (star x) = star (strandInclIter δ n k x) := by
  induction k with
  | zero => simp
  | succ k ih => simp [ih]

/-- Adding `k` straight strands multiplies any Markov trace by `δ ^ k`. -/
@[simp]
theorem isMarkovTrace_strandInclIter {δ : R}
    {tr : ∀ m : ℕ, TemperleyLieb R δ m →ₗ[R] R} (htr : IsMarkovTrace R δ tr) (n k : ℕ)
    (x : TemperleyLieb R δ (n + 1)) :
    tr (n + k + 1) (strandInclIter δ n k x) = δ ^ k * tr (n + 1) x := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [strandInclIter_succ]
    exact (htr.map_strandIncl (n + k) (strandInclIter δ n k x)).trans
      (by rw [ih, pow_succ', mul_assoc])

end StrandInclusionTower

section StrandInclusionTowerRing

variable {R : Type*} [CommRing R]

/-- Right tower absorption: `jonesWenzl δ (n + k + 1)` absorbs `jonesWenzl δ (n + 1)` embedded
along `k` straight strands whenever `[1], …, [n + k + 1]` are units. -/
theorem jonesWenzl_mul_strandInclIter {δ : R} {n k : ℕ}
    (h : ∀ j ∈ Finset.Icc 1 (n + k + 1), IsUnit (qInt R δ j)) :
    jonesWenzl δ (n + k + 1) * strandInclIter δ n k (jonesWenzl δ (n + 1)) =
      jonesWenzl δ (n + k + 1) := by
  rw [jonesWenzl_mul h, aug_strandInclIter, aug_jonesWenzl, one_smul]

/-- Left tower absorption: `jonesWenzl δ (n + 1)` embedded along `k` straight strands is absorbed
on the left by `jonesWenzl δ (n + k + 1)`. -/
theorem strandInclIter_mul_jonesWenzl {δ : R} {n k : ℕ}
    (h : ∀ j ∈ Finset.Icc 1 (n + k + 1), IsUnit (qInt R δ j)) :
    strandInclIter δ n k (jonesWenzl δ (n + 1)) * jonesWenzl δ (n + k + 1) =
      jonesWenzl δ (n + k + 1) := by
  rw [mul_jonesWenzl h, aug_strandInclIter, aug_jonesWenzl, one_smul]

end StrandInclusionTowerRing

/-! ### Section 3: Wenzl Partial-Trace Recurrence, Markov Trace, and Normalized Trace -/

section MarkovTraceBridge

variable {R : Type*} [CommRing R]

/-- Abstract Markov trace evaluation on the Jones–Wenzl projector: every unnormalized Markov trace
evaluates `jonesWenzl δ n` to the Chebyshev quantum integer `[n + 1]`. -/
theorem isMarkovTrace_jonesWenzl_eq_quantumDim {δ : R}
    {tr : ∀ m : ℕ, TemperleyLieb R δ m →ₗ[R] R} (htr : IsMarkovTrace R δ tr) {n : ℕ}
    (h : ∀ k ∈ Finset.Icc 1 n, IsUnit (qInt R δ k)) :
    tr n (jonesWenzl δ n) = qInt R δ (n + 1) :=
  htr.map_jonesWenzl n h

/-- **Spin-model Markov trace of the Jones–Wenzl projector.**
At loop parameter `δ = -(q + q⁻¹)`, the spin-model Markov trace evaluates `jonesWenzl δ n` to the
Chebyshev quantum dimension `[n + 1]`. -/
theorem markovTrace_jonesWenzl_eq_quantumDim (q : Rˣ) {δ : R}
    (hδ : δ = -((q : R) + ((q⁻¹ : Rˣ) : R))) {n : ℕ}
    (h : ∀ k ∈ Finset.Icc 1 n, IsUnit (qInt R δ k)) :
    markovTrace q hδ (jonesWenzl δ n) = qInt R δ (n + 1) :=
  markovTrace_jonesWenzl q hδ h

/-- **Wenzl partial-trace recurrence for Markov traces.**
Applying any Markov trace to Wenzl's recursion for `f_{m + 2}` expresses `tr (m + 2) f_{m + 2}`
directly in terms of `tr (m + 1) f_{m + 1}` and telescopes via the Chebyshev recurrence to
`δ * [m + 2] - [m + 1] = [m + 3]`. -/
theorem isMarkovTrace_jonesWenzl_recurrence {δ : R}
    {tr : ∀ k : ℕ, TemperleyLieb R δ k →ₗ[R] R} (htr : IsMarkovTrace R δ tr) (m : ℕ)
    (h : ∀ k ∈ Finset.Icc 1 (m + 2), IsUnit (qInt R δ k)) :
    tr (m + 2) (jonesWenzl δ (m + 2)) =
      (δ - qInt R δ (m + 1) * Ring.inverse (qInt R δ (m + 2))) *
        tr (m + 1) (jonesWenzl δ (m + 1)) ∧
    tr (m + 2) (jonesWenzl δ (m + 2)) =
      δ * qInt R δ (m + 2) - qInt R δ (m + 1) := by
  have hprev : ∀ k ∈ Finset.Icc 1 (m + 1), IsUnit (qInt R δ k) :=
    fun k hk ↦ h k (Finset.Icc_subset_Icc le_rfl (by omega) hk)
  have hid := (isIdempotentElem_jonesWenzl hprev).eq
  have hstep : tr (m + 2) (jonesWenzl δ (m + 2)) =
      (δ - qInt R δ (m + 1) * Ring.inverse (qInt R δ (m + 2))) *
        tr (m + 1) (jonesWenzl δ (m + 1)) := by
    rw [jonesWenzl_add_two, map_sub, map_smul, htr.map_strandIncl,
      htr.map_strandIncl_mul_e_last_mul, hid, smul_eq_mul]
    ring
  refine ⟨hstep, ?_⟩
  rw [hstep, htr.map_jonesWenzl (m + 1) hprev]
  have hinv := Ring.inverse_mul_cancel (qInt R δ (m + 2)) (h (m + 2) (by simp))
  linear_combination -(qInt R δ (m + 1)) * hinv

/-- **Normalized Markov trace** `tr_norm n x = δ⁻ⁿ • tr n x` on `TemperleyLieb R δ n`, using
`Ring.inverse δ`. When `δ` is a unit, `tr_norm n 1 = 1` and `tr_norm` is strictly invariant under
`strandIncl`. -/
noncomputable def normalizedMarkovTrace {δ : R}
    (tr : ∀ n : ℕ, TemperleyLieb R δ n →ₗ[R] R) (n : ℕ) : TemperleyLieb R δ n →ₗ[R] R :=
  (Ring.inverse δ ^ n) • tr n

/-- Definitional formula for `normalizedMarkovTrace`. -/
theorem normalizedMarkovTrace_apply {δ : R}
    (tr : ∀ n : ℕ, TemperleyLieb R δ n →ₗ[R] R) (n : ℕ) (x : TemperleyLieb R δ n) :
    normalizedMarkovTrace tr n x = Ring.inverse δ ^ n * tr n x := by
  rfl

/-- The normalized Markov trace is tracial. -/
theorem normalizedMarkovTrace_mul_comm {δ : R}
    {tr : ∀ n : ℕ, TemperleyLieb R δ n →ₗ[R] R} (htr : IsMarkovTrace R δ tr) (n : ℕ)
    (x y : TemperleyLieb R δ n) :
    normalizedMarkovTrace tr n (x * y) = normalizedMarkovTrace tr n (y * x) := by
  simp only [normalizedMarkovTrace_apply, htr.map_mul_comm]

/-- When `δ` is a unit, the normalized Markov trace takes the value `1` on the identity tangle. -/
@[simp]
theorem normalizedMarkovTrace_one {δ : R} (hδ : IsUnit δ)
    {tr : ∀ n : ℕ, TemperleyLieb R δ n →ₗ[R] R} (htr : IsMarkovTrace R δ tr) (n : ℕ) :
    normalizedMarkovTrace tr n 1 = 1 := by
  rw [normalizedMarkovTrace_apply, htr.map_one, ← mul_pow, Ring.inverse_mul_cancel _ hδ, one_pow]

/-- When `δ` is a unit, adding a straight strand leaves the normalized Markov trace unchanged. -/
@[simp]
theorem normalizedMarkovTrace_strandIncl {δ : R} (hδ : IsUnit δ)
    {tr : ∀ n : ℕ, TemperleyLieb R δ n →ₗ[R] R} (htr : IsMarkovTrace R δ tr) {n : ℕ}
    (x : TemperleyLieb R δ (n + 1)) :
    normalizedMarkovTrace tr (n + 2) (strandIncl x) = normalizedMarkovTrace tr (n + 1) x := by
  rw [normalizedMarkovTrace_apply, normalizedMarkovTrace_apply, htr.map_strandIncl, pow_succ,
    mul_assoc, ← mul_assoc (Ring.inverse δ), Ring.inverse_mul_cancel _ hδ, one_mul]

/-- When `δ` is a unit, capping the added strand multiplies the normalized Markov trace by `δ⁻¹`. -/
@[simp]
theorem normalizedMarkovTrace_strandIncl_mul_e_last {δ : R}
    {tr : ∀ n : ℕ, TemperleyLieb R δ n →ₗ[R] R} (htr : IsMarkovTrace R δ tr) {n : ℕ}
    (x : TemperleyLieb R δ (n + 1)) :
    normalizedMarkovTrace tr (n + 2) (strandIncl x * e δ (Fin.last n)) =
      Ring.inverse δ * normalizedMarkovTrace tr (n + 1) x := by
  rw [normalizedMarkovTrace_apply, normalizedMarkovTrace_apply, htr.map_strandIncl_mul_e_last,
    pow_succ', mul_assoc]

/-- The normalized Markov trace of the Jones–Wenzl projector on `n` strands is `δ⁻ⁿ * [n + 1]`. -/
theorem normalizedMarkovTrace_jonesWenzl {δ : R}
    {tr : ∀ n : ℕ, TemperleyLieb R δ n →ₗ[R] R} (htr : IsMarkovTrace R δ tr) {n : ℕ}
    (h : ∀ k ∈ Finset.Icc 1 n, IsUnit (qInt R δ k)) :
    normalizedMarkovTrace tr n (jonesWenzl δ n) = Ring.inverse δ ^ n * qInt R δ (n + 1) := by
  rw [normalizedMarkovTrace_apply, htr.map_jonesWenzl n h]

end MarkovTraceBridge

/-! ### Section 4: Chebyshev Quantum-Dimension Recursion, Parity, and Positivity -/

section ChebyshevQuantumDimensions

/-- **Chebyshev recursion, positivity, and strict monotonicity for `δ ≥ 2`.**
In any strictly ordered commutative ring `R` and at any loop parameter `δ ≥ 2`, the quantum
dimensions satisfy the three-term Chebyshev recursion `[n + 2] = δ [n + 1] - [n]`, are strictly
positive (`0 < [n + 1]`), and are strictly increasing (`[n] < [n + 1]`). -/
theorem chebyshev_recursion_quantumDim_pos {R : Type*} [CommRing R] [LinearOrder R]
    [IsStrictOrderedRing R] {δ : R} (hδ : 2 ≤ δ) (n : ℕ) :
    qInt R δ (n + 2) = δ * qInt R δ (n + 1) - qInt R δ n ∧
      0 < qInt R δ (n + 1) ∧
      qInt R δ n < qInt R δ (n + 1) := by
  have hmono : ∀ m : ℕ, 0 ≤ qInt R δ m ∧ qInt R δ m < qInt R δ (m + 1) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      have hpos : 0 < qInt R δ (m + 1) := lt_of_le_of_lt ih.1 ih.2
      refine ⟨hpos.le, ?_⟩
      rw [Nat.add_assoc, one_add_one_eq_two, qInt_add_two]
      nlinarith
  exact ⟨qInt_add_two δ n, qInt_pos_of_two_le hδ (Nat.succ_pos n), (hmono n).2⟩

/-- Sign-reversal parity of Chebyshev quantum integers:
`[n]_{-δ} = (-1)^{n + 1} [n]_δ` for every `n : ℕ` (in particular `[n + 1]_{-δ} = (-1)^n [n + 1]_δ`).
This bridges the negative loop convention `δ = -(q + q⁻¹)` with the positive convention
`q + q⁻¹`. -/
theorem qInt_neg {R : Type*} [CommRing R] (δ : R) :
    ∀ n : ℕ, qInt R (-δ) n = (-1 : R) ^ (n + 1) * qInt R δ n
  | 0 => by simp
  | 1 => by simp
  | m + 2 => by
    rw [qInt_add_two, qInt_add_two, qInt_neg δ (m + 1), qInt_neg δ m]
    ring

/-- Explicit shifted parity identity: `[n + 1]_{-δ} = (-1)^n [n + 1]_δ`. -/
theorem qInt_neg_succ {R : Type*} [CommRing R] (δ : R) (n : ℕ) :
    qInt R (-δ) (n + 1) = (-1 : R) ^ n * qInt R δ (n + 1) := by
  rw [qInt_neg δ (n + 1)]
  ring

/-- Symmetric `q`-integer expansion: when `δ = q + q⁻¹` for a unit `q : Rˣ`, the Chebyshev quantum
integer `[n + 1]` equals `∑_{k=0}^n q^k (q⁻¹)^{n - k}`. -/
theorem qInt_eq_symmetric_sum {R : Type*} [CommRing R] (q : Rˣ) :
    ∀ n : ℕ, qInt R ((q : R) + ((q⁻¹ : Rˣ) : R)) (n + 1) =
      ∑ k ∈ Finset.range (n + 1), (q : R) ^ k * ((q⁻¹ : Rˣ) : R) ^ (n - k)
  | 0 => by simp
  | 1 => by simp [Finset.sum_range_succ, add_comm]
  | m + 2 => by
    rw [qInt_add_two, qInt_eq_symmetric_sum q (m + 1), qInt_eq_symmetric_sum q m]
    have hqinv : (q : R) * ((q⁻¹ : Rˣ) : R) = 1 := q.mul_inv
    have hq_mul : (q : R) * ∑ k ∈ Finset.range (m + 2),
        (q : R) ^ k * ((q⁻¹ : Rˣ) : R) ^ (m + 1 - k) =
        ∑ k ∈ Finset.range (m + 2), (q : R) ^ (k + 1) * ((q⁻¹ : Rˣ) : R) ^ (m + 1 - k) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [pow_succ', mul_assoc]
    have hqinv_mul : ((q⁻¹ : Rˣ) : R) * ∑ k ∈ Finset.range (m + 2),
        (q : R) ^ k * ((q⁻¹ : Rˣ) : R) ^ (m + 1 - k) =
        ((q⁻¹ : Rˣ) : R) ^ (m + 2) +
          ∑ k ∈ Finset.range (m + 1), (q : R) ^ k * ((q⁻¹ : Rˣ) : R) ^ (m - k) := by
      rw [Finset.sum_range_succ', mul_add, add_comm]
      congr 1
      · simp [pow_succ']
      · rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hkm : k < m + 1 := Finset.mem_range.mp hk
        have hsub : m + 1 - (k + 1) = m - k := by omega
        rw [hsub, pow_succ', ← mul_assoc, ← mul_assoc, mul_comm ((q⁻¹ : Rˣ) : R) (q : R), hqinv,
          one_mul]
    rw [add_mul, hq_mul, hqinv_mul]
    have htarget : ∑ k ∈ Finset.range (m + 3), (q : R) ^ k * ((q⁻¹ : Rˣ) : R) ^ (m + 2 - k) =
        ((q⁻¹ : Rˣ) : R) ^ (m + 2) +
          ∑ k ∈ Finset.range (m + 2), (q : R) ^ (k + 1) * ((q⁻¹ : Rˣ) : R) ^ (m + 1 - k) := by
      rw [Finset.sum_range_succ']
      simp only [pow_zero, one_mul, Nat.sub_zero, add_comm]
      congr 1
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hsub : m + 2 - (k + 1) = m + 1 - k := by omega
      rw [hsub]
    rw [htarget]
    ring

/-- **Discrete-series quantum dimensions and negligible projector.**
At the Jones discrete parameter `δ = 2 cos (π / m)` (`m ≥ 3`), every quantum integer
`[1], …, [m - 1]` is strictly positive, while `[m] = 0`. Consequently, over `ℂ` the Jones–Wenzl
projector `f_{m - 1}` is well-defined and has vanishing Markov trace. -/
theorem chebyshev_discrete_quantumDim_pos_and_vanishing {m : ℕ} (hm : 3 ≤ m)
    {tr : ∀ n : ℕ, TemperleyLieb ℂ ((2 * Real.cos (Real.pi / m) : ℝ) : ℂ) n →ₗ[ℂ] ℂ}
    (htr : IsMarkovTrace ℂ ((2 * Real.cos (Real.pi / m) : ℝ) : ℂ) tr) :
    (∀ k ∈ Finset.Icc 1 (m - 1), 0 < qInt ℝ (2 * Real.cos (Real.pi / m)) k) ∧
      qInt ℝ (2 * Real.cos (Real.pi / m)) m = 0 ∧
      tr (m - 1) (jonesWenzl ((2 * Real.cos (Real.pi / m) : ℝ) : ℂ) (m - 1)) = 0 := by
  have hpos : ∀ k ∈ Finset.Icc 1 (m - 1), 0 < qInt ℝ (2 * Real.cos (Real.pi / m)) k := by
    intro k hk
    obtain ⟨hk1, hkm⟩ := Finset.mem_Icc.mp hk
    exact qInt_two_mul_cos_pi_div_pos (by omega) (by omega)
  have hzero : qInt ℝ (2 * Real.cos (Real.pi / m)) m = 0 :=
    qInt_two_mul_cos_pi_div_eq_zero (by omega)
  have hq (j : ℕ) : qInt ℂ ((2 * Real.cos (Real.pi / m) : ℝ) : ℂ) j =
      (qInt ℝ (2 * Real.cos (Real.pi / m)) j : ℂ) :=
    (Complex.ofRealHom.map_qInt (2 * Real.cos (Real.pi / m)) j).symm
  have hunit : ∀ k ∈ Finset.Icc 1 (m - 1),
      IsUnit (qInt ℂ ((2 * Real.cos (Real.pi / m) : ℝ) : ℂ) k) := by
    intro k hk
    rw [hq]
    exact (Complex.ofReal_ne_zero.mpr (hpos k hk).ne').isUnit
  have htr0 : tr (m - 1) (jonesWenzl ((2 * Real.cos (Real.pi / m) : ℝ) : ℂ) (m - 1)) = 0 := by
    rw [htr.map_jonesWenzl (m - 1) hunit, show m - 1 + 1 = m by omega, hq]
    simp [hzero]
  exact ⟨hpos, hzero, htr0⟩

end ChebyshevQuantumDimensions

/-! ### Section 5: GNS Sesquilinear Form, Null Radical, Quotient Inner Product, and Positivity -/

section GNSFormBasic

variable {R : Type*} [CommSemiring R] [StarRing R] {δ : R} [Fact (IsSelfAdjoint δ)]

/-- Conjugate-adjoint twist of a linear functional on `TemperleyLieb R δ n`:
`x ↦ star (tr n (star x))`. -/
private def starTwistTrace (tr : ∀ n : ℕ, TemperleyLieb R δ n →ₗ[R] R) (n : ℕ) :
    TemperleyLieb R δ n →ₗ[R] R where
  toFun x := star (tr n (star x))
  map_add' x y := by simp
  map_smul' r x := by simp

/-- **Automatic `⋆`-invariance of Markov traces.**
Over any commutative star ring `R` with self-adjoint loop value `δ`, every unnormalized Markov
trace automatically satisfies `tr n (star x) = star (tr n x)` by uniqueness of the Markov trace. -/
theorem isMarkovTrace_map_star {tr : ∀ n : ℕ, TemperleyLieb R δ n →ₗ[R] R}
    (htr : IsMarkovTrace R δ tr) (n : ℕ) (x : TemperleyLieb R δ n) :
    tr n (star x) = star (tr n x) := by
  have hδsa : star δ = δ := (Fact.out : IsSelfAdjoint δ).star_eq
  have htr' : IsMarkovTrace R δ (starTwistTrace tr) :=
    { map_one := fun k ↦ by
        change star (tr k (star (1 : TemperleyLieb R δ k))) = δ ^ k
        rw [star_one, htr.map_one, star_pow, hδsa]
      map_mul_comm := fun k a b ↦ by
        change star (tr k (star (a * b))) = star (tr k (star (b * a)))
        rw [star_mul, star_mul, htr.map_mul_comm]
      map_strandIncl := fun k a ↦ by
        change star (tr (k + 2) (star (strandIncl a))) = δ * star (tr (k + 1) (star a))
        rw [← strandIncl_star, htr.map_strandIncl, star_mul, hδsa, mul_comm]
      map_strandIncl_mul_e_last := fun k a ↦ by
        change star (tr (k + 2) (star (strandIncl a * e δ (Fin.last k)))) =
          star (tr (k + 1) (star a))
        rw [star_mul, star_e, ← strandIncl_star, htr.map_mul_comm,
          htr.map_strandIncl_mul_e_last] }
  have heq : starTwistTrace tr = tr := htr'.unique htr
  have hx := congrArg (fun f ↦ f n x) heq
  change star (tr n (star x)) = tr n x at hx
  calc
    tr n (star x) = star (star (tr n (star x))) := (star_star _).symm
    _ = star (tr n x) := by rw [hx]

/-- The GNS sesquilinear form `(x, y) ↦ tr n (star x * y)` induced by a Markov trace `tr`. -/
def gnsForm (tr : ∀ n : ℕ, TemperleyLieb R δ n →ₗ[R] R) (n : ℕ)
    (x y : TemperleyLieb R δ n) : R :=
  tr n (star x * y)

/-- Unfolding formula for `gnsForm`. -/
theorem gnsForm_def (tr : ∀ n : ℕ, TemperleyLieb R δ n →ₗ[R] R) (n : ℕ)
    (x y : TemperleyLieb R δ n) :
    gnsForm tr n x y = tr n (star x * y) := by
  rfl

/-- Left zero absorption of `gnsForm`. -/
@[simp]
theorem gnsForm_zero_left (tr : ∀ n : ℕ, TemperleyLieb R δ n →ₗ[R] R) (n : ℕ)
    (y : TemperleyLieb R δ n) : gnsForm tr n 0 y = 0 := by
  simp [gnsForm]

/-- Right zero absorption of `gnsForm`. -/
@[simp]
theorem gnsForm_zero_right (tr : ∀ n : ℕ, TemperleyLieb R δ n →ₗ[R] R) (n : ℕ)
    (x : TemperleyLieb R δ n) : gnsForm tr n x 0 = 0 := by
  simp [gnsForm]

/-- Left additivity of `gnsForm`. -/
theorem gnsForm_add_left (tr : ∀ n : ℕ, TemperleyLieb R δ n →ₗ[R] R) (n : ℕ)
    (x₁ x₂ y : TemperleyLieb R δ n) :
    gnsForm tr n (x₁ + x₂) y = gnsForm tr n x₁ y + gnsForm tr n x₂ y := by
  simp [gnsForm, add_mul]

/-- Right additivity of `gnsForm`. -/
theorem gnsForm_add_right (tr : ∀ n : ℕ, TemperleyLieb R δ n →ₗ[R] R) (n : ℕ)
    (x y₁ y₂ : TemperleyLieb R δ n) :
    gnsForm tr n x (y₁ + y₂) = gnsForm tr n x y₁ + gnsForm tr n x y₂ := by
  simp [gnsForm, mul_add]

/-- Conjugate-linearity of `gnsForm` in the first argument. -/
theorem gnsForm_smul_left (tr : ∀ n : ℕ, TemperleyLieb R δ n →ₗ[R] R) (n : ℕ)
    (c : R) (x y : TemperleyLieb R δ n) :
    gnsForm tr n (c • x) y = star c * gnsForm tr n x y := by
  simp [gnsForm, star_smul]

/-- Linearity of `gnsForm` in the second argument. -/
theorem gnsForm_smul_right (tr : ∀ n : ℕ, TemperleyLieb R δ n →ₗ[R] R) (n : ℕ)
    (c : R) (x y : TemperleyLieb R δ n) :
    gnsForm tr n x (c • y) = c * gnsForm tr n x y := by
  simp [gnsForm]

/-- Left multiplication acts as a `⋆`-representation for `gnsForm`. -/
theorem gnsForm_mul_left_adj (tr : ∀ n : ℕ, TemperleyLieb R δ n →ₗ[R] R) (n : ℕ)
    (a x y : TemperleyLieb R δ n) :
    gnsForm tr n (a * x) y = gnsForm tr n x (star a * y) := by
  simp [gnsForm, star_mul, mul_assoc]

/-- For a Markov trace, right multiplication is also `⋆`-adjoint with respect to `gnsForm`. -/
theorem gnsForm_mul_right_adj {tr : ∀ n : ℕ, TemperleyLieb R δ n →ₗ[R] R}
    (htr : IsMarkovTrace R δ tr) (n : ℕ) (a x y : TemperleyLieb R δ n) :
    gnsForm tr n (x * a) y = gnsForm tr n x (y * star a) := by
  simp only [gnsForm, star_mul, mul_assoc]
  rw [htr.map_mul_comm, mul_assoc]

/-- Hermitian symmetry of `gnsForm` for any Markov trace. -/
theorem gnsForm_star_symm {tr : ∀ n : ℕ, TemperleyLieb R δ n →ₗ[R] R}
    (htr : IsMarkovTrace R δ tr) (n : ℕ) (x y : TemperleyLieb R δ n) :
    gnsForm tr n y x = star (gnsForm tr n x y) := by
  rw [gnsForm, gnsForm, ← isMarkovTrace_map_star htr, star_mul, star_star]

/-- The GNS norm squared of the identity tangle on `n` strands is `δ ^ n`. -/
@[simp]
theorem gnsForm_one_one {tr : ∀ n : ℕ, TemperleyLieb R δ n →ₗ[R] R}
    (htr : IsMarkovTrace R δ tr) (n : ℕ) :
    gnsForm tr n 1 1 = δ ^ n := by
  simp [gnsForm, htr.map_one]

/-- Right multiplication on `x` inside `gnsForm` satisfies `gnsForm (star x) (star x) = gnsForm x x`
for any Markov trace. -/
theorem gnsForm_star_self {tr : ∀ n : ℕ, TemperleyLieb R δ n →ₗ[R] R}
    (htr : IsMarkovTrace R δ tr) (n : ℕ) (x : TemperleyLieb R δ n) :
    gnsForm tr n (star x) (star x) = gnsForm tr n x x := by
  rw [gnsForm, gnsForm, star_star, htr.map_mul_comm]

end GNSFormBasic

section GNSFormRing

/-- The GNS norm squared of `jonesWenzl δ n` is the Chebyshev quantum dimension `[n + 1]`. -/
theorem gnsForm_jonesWenzl {R : Type*} [CommRing R] [StarRing R] {δ : R}
    [Fact (IsSelfAdjoint δ)] {tr : ∀ n : ℕ, TemperleyLieb R δ n →ₗ[R] R}
    (htr : IsMarkovTrace R δ tr) {n : ℕ} (h : ∀ k ∈ Finset.Icc 1 n, IsUnit (qInt R δ k)) :
    gnsForm tr n (jonesWenzl δ n) (jonesWenzl δ n) = qInt R δ (n + 1) :=
  htr.map_star_jonesWenzl_mul_jonesWenzl h

end GNSFormRing

section GNSComplexQuotient

variable {δ : ℝ} [Fact (IsSelfAdjoint (δ : ℂ))]
variable {tr : ∀ n : ℕ, TemperleyLieb ℂ (δ : ℂ) n →ₗ[ℂ] ℂ}

/-- Over `ℂ`, a nonnegative complex GNS diagonal entry `0 ≤ gnsForm tr n x x` has zero imaginary
part and nonnegative real part. -/
private theorem gnsForm_self_re_im_of_nonneg {n : ℕ} (hpos : ∀ x : TemperleyLieb ℂ (δ : ℂ) n,
    0 ≤ gnsForm tr n x x) (x : TemperleyLieb ℂ (δ : ℂ) n) :
    0 ≤ (gnsForm tr n x x).re ∧ (gnsForm tr n x x).im = 0 := by
  have h := Complex.le_def.mp (hpos x)
  exact ⟨h.1, h.2.symm⟩

/-- **Cauchy–Schwarz inequality** for a positive semidefinite Markov trace form over `ℂ`:
`‖gnsForm tr n x y‖ ^ 2 ≤ (gnsForm tr n x x).re * (gnsForm tr n y y).re`. -/
theorem gnsForm_cauchy_schwarz (htr : IsMarkovTrace ℂ (δ : ℂ) tr) {n : ℕ}
    (hpos : ∀ x : TemperleyLieb ℂ (δ : ℂ) n, 0 ≤ gnsForm tr n x x)
    (x y : TemperleyLieb ℂ (δ : ℂ) n) :
    ‖gnsForm tr n x y‖ ^ 2 ≤ (gnsForm tr n x x).re * (gnsForm tr n y y).re := by
  set a : ℝ := (gnsForm tr n x x).re
  set b : ℝ := (gnsForm tr n y y).re
  set c : ℂ := gnsForm tr n x y
  have ha : 0 ≤ a := (gnsForm_self_re_im_of_nonneg hpos x).1
  have hb : 0 ≤ b := (gnsForm_self_re_im_of_nonneg hpos y).1
  by_cases hc : c = 0
  · simp [hc, mul_nonneg ha hb]
  -- Choose phase `u` with `‖u‖ = 1` and `u * c = ‖c‖`.
  set u : ℂ := star c / (‖c‖ : ℂ)
  have hnorm_pos : 0 < ‖c‖ := norm_pos_iff.mpr hc
  have hnorm_ne : (‖c‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hnorm_pos.ne'
  have hu_mul : star u * u = 1 := by
    have hsu : star u = c / (‖c‖ : ℂ) := by
      simp [u]
    rw [hsu, div_mul_div_comm, Complex.star_def, Complex.mul_conj', ← sq, ← Complex.ofReal_pow,
      div_self (Complex.ofReal_ne_zero.mpr (pow_ne_zero 2 hnorm_pos.ne'))]
  have huc : u * c = (‖c‖ : ℂ) := by
    simp only [u, div_mul_eq_mul_div, Complex.star_def, Complex.conj_mul', sq]
    rw [mul_div_cancel_right₀ _ hnorm_ne]
  have hcu : star u * star c = (‖c‖ : ℂ) := by
    rw [mul_comm, ← star_mul, huc, Complex.star_def, Complex.conj_ofReal]
  -- For every real `t`, `0 ≤ (gnsForm (t • x + u • y) (t • x + u • y)).re`.
  have hquad : ∀ t : ℝ, 0 ≤ a * t ^ 2 + 2 * ‖c‖ * t + b := by
    intro t
    have ht0 := (gnsForm_self_re_im_of_nonneg hpos (((t : ℂ) • x) + (u • y))).1
    have hexp : gnsForm tr n ((t : ℂ) • x + u • y) ((t : ℂ) • x + u • y) =
        ((t : ℂ) ^ 2) * gnsForm tr n x x + (t : ℂ) * (u * c + star u * star c) +
          (star u * u) * gnsForm tr n y y := by
      rw [gnsForm_add_left, gnsForm_add_right, gnsForm_add_right,
        gnsForm_smul_left, gnsForm_smul_right, gnsForm_smul_left, gnsForm_smul_right,
        gnsForm_smul_left, gnsForm_smul_right, gnsForm_smul_left, gnsForm_smul_right,
        gnsForm_star_symm htr n x y]
      simp only [Complex.star_def, Complex.conj_ofReal, c]
      ring
    rw [hexp, huc, hcu, hu_mul, one_mul] at ht0
    have hre : (((t : ℂ) ^ 2) * gnsForm tr n x x +
        (t : ℂ) * ((‖c‖ : ℂ) + (‖c‖ : ℂ)) + gnsForm tr n y y).re =
        a * t ^ 2 + 2 * ‖c‖ * t + b := by
      rw [← Complex.ofReal_pow]
      simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, sub_zero, a, b]
      ring
    linarith
  by_cases ha0 : a = 0
  · exfalso
    have hlin : ∀ t : ℝ, 0 ≤ 2 * ‖c‖ * t + b := fun t ↦ by simpa [ha0] using hquad t
    have hbad := hlin (-(b + 1) / (2 * ‖c‖))
    have h2c : 2 * ‖c‖ ≠ 0 := by positivity
    rw [mul_div_cancel₀ _ h2c] at hbad
    linarith
  · have ha_pos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
    have hmin := hquad (-(‖c‖ / a))
    have hcalc : a * (-(‖c‖ / a)) ^ 2 + 2 * ‖c‖ * (-(‖c‖ / a)) + b =
        (a * b - ‖c‖ ^ 2) / a := by
      field_simp [ha_pos.ne']
      ring
    rw [hcalc] at hmin
    have hnum : 0 ≤ a * b - ‖c‖ ^ 2 := by
      have := mul_nonneg hmin ha_pos.le
      rwa [div_mul_cancel₀ _ ha_pos.ne'] at this
    linarith

/-- **Null-radical characterization**: under positive semidefiniteness of `gnsForm`,
`gnsForm tr n x x = 0` holds if and only if `x` is orthogonal to every element of
`TemperleyLieb ℂ (δ : ℂ) n`. -/
theorem gnsForm_self_eq_zero_iff_forall (htr : IsMarkovTrace ℂ (δ : ℂ) tr) {n : ℕ}
    (hpos : ∀ x : TemperleyLieb ℂ (δ : ℂ) n, 0 ≤ gnsForm tr n x x)
    (x : TemperleyLieb ℂ (δ : ℂ) n) :
    gnsForm tr n x x = 0 ↔ ∀ y : TemperleyLieb ℂ (δ : ℂ) n, gnsForm tr n x y = 0 := by
  constructor
  · intro hx y
    have hcs := gnsForm_cauchy_schwarz htr hpos x y
    rw [hx, Complex.zero_re, zero_mul] at hcs
    have hsq : ‖gnsForm tr n x y‖ ^ 2 = 0 := le_antisymm hcs (sq_nonneg _)
    exact norm_eq_zero.mp (pow_eq_zero_iff (by norm_num : 2 ≠ 0) |>.mp hsq)
  · intro h
    exact h x

/-- The GNS null radical `{x | tr n (x⋆ * x) = 0}` as a `ℂ`-submodule of
`TemperleyLieb ℂ (δ : ℂ) n`. -/
def gnsRadicalSubmodule (htr : IsMarkovTrace ℂ (δ : ℂ) tr) {n : ℕ}
    (hpos : ∀ x : TemperleyLieb ℂ (δ : ℂ) n, 0 ≤ gnsForm tr n x x) :
    Submodule ℂ (TemperleyLieb ℂ (δ : ℂ) n) where
  carrier := {x | gnsForm tr n x x = 0}
  zero_mem' := by simp
  add_mem' {x y} hx hy := by
    change gnsForm tr n x x = 0 at hx
    change gnsForm tr n y y = 0 at hy
    change gnsForm tr n (x + y) (x + y) = 0
    rw [gnsForm_self_eq_zero_iff_forall htr hpos] at hx hy ⊢
    intro z
    rw [gnsForm_add_left, hx z, hy z, add_zero]
  smul_mem' c x hx := by
    change gnsForm tr n x x = 0 at hx
    change gnsForm tr n (c • x) (c • x) = 0
    rw [gnsForm_smul_left, gnsForm_smul_right, hx, mul_zero, mul_zero]

/-- Membership in `gnsRadicalSubmodule` is equivalent to vanishing GNS norm squared. -/
@[simp]
theorem mem_gnsRadicalSubmodule_iff (htr : IsMarkovTrace ℂ (δ : ℂ) tr) {n : ℕ}
    (hpos : ∀ x : TemperleyLieb ℂ (δ : ℂ) n, 0 ≤ gnsForm tr n x x)
    (x : TemperleyLieb ℂ (δ : ℂ) n) :
    x ∈ gnsRadicalSubmodule htr hpos ↔ gnsForm tr n x x = 0 := by
  rfl

/-- The GNS null radical is closed under left multiplication. -/
theorem gnsRadicalSubmodule_mul_left (htr : IsMarkovTrace ℂ (δ : ℂ) tr) {n : ℕ}
    (hpos : ∀ x : TemperleyLieb ℂ (δ : ℂ) n, 0 ≤ gnsForm tr n x x)
    (a : TemperleyLieb ℂ (δ : ℂ) n) {x : TemperleyLieb ℂ (δ : ℂ) n}
    (hx : x ∈ gnsRadicalSubmodule htr hpos) :
    a * x ∈ gnsRadicalSubmodule htr hpos := by
  rw [mem_gnsRadicalSubmodule_iff, gnsForm_self_eq_zero_iff_forall htr hpos] at hx ⊢
  intro y
  rw [gnsForm_mul_left_adj]
  exact hx (star a * y)

/-- The GNS null radical is closed under right multiplication (by traciality). -/
theorem gnsRadicalSubmodule_mul_right (htr : IsMarkovTrace ℂ (δ : ℂ) tr) {n : ℕ}
    (hpos : ∀ x : TemperleyLieb ℂ (δ : ℂ) n, 0 ≤ gnsForm tr n x x)
    (a : TemperleyLieb ℂ (δ : ℂ) n) {x : TemperleyLieb ℂ (δ : ℂ) n}
    (hx : x ∈ gnsRadicalSubmodule htr hpos) :
    x * a ∈ gnsRadicalSubmodule htr hpos := by
  rw [mem_gnsRadicalSubmodule_iff, gnsForm_self_eq_zero_iff_forall htr hpos] at hx ⊢
  intro y
  rw [gnsForm_mul_right_adj htr]
  exact hx (y * star a)

/-- The GNS null radical is closed under the analytic adjoint `star`. -/
theorem gnsRadicalSubmodule_star (htr : IsMarkovTrace ℂ (δ : ℂ) tr) {n : ℕ}
    (hpos : ∀ x : TemperleyLieb ℂ (δ : ℂ) n, 0 ≤ gnsForm tr n x x)
    {x : TemperleyLieb ℂ (δ : ℂ) n} (hx : x ∈ gnsRadicalSubmodule htr hpos) :
    star x ∈ gnsRadicalSubmodule htr hpos := by
  rw [mem_gnsRadicalSubmodule_iff, gnsForm_star_self htr]
  exact hx

/-- The GNS null radical as a two-sided ideal of `TemperleyLieb ℂ (δ : ℂ) n`. -/
def gnsRadicalIdeal (htr : IsMarkovTrace ℂ (δ : ℂ) tr) {n : ℕ}
    (hpos : ∀ x : TemperleyLieb ℂ (δ : ℂ) n, 0 ≤ gnsForm tr n x x) :
    TwoSidedIdeal (TemperleyLieb ℂ (δ : ℂ) n) :=
  TwoSidedIdeal.mk' {x | gnsForm tr n x x = 0}
    (by simp)
    (fun {x y} hx hy ↦ (mem_gnsRadicalSubmodule_iff htr hpos _).mp
      ((gnsRadicalSubmodule htr hpos).add_mem hx hy))
    (fun {x} hx ↦ by
      change gnsForm tr n x x = 0 at hx
      change gnsForm tr n (-x) (-x) = 0
      rw [show -x = (-1 : ℂ) • x by simp, gnsForm_smul_left, gnsForm_smul_right, hx,
        mul_zero, mul_zero])
    (fun {a x} hx ↦ (mem_gnsRadicalSubmodule_iff htr hpos _).mp
      (gnsRadicalSubmodule_mul_left htr hpos a hx))
    (fun {x a} hx ↦ (mem_gnsRadicalSubmodule_iff htr hpos _).mp
      (gnsRadicalSubmodule_mul_right htr hpos a hx))

/-- Membership in `gnsRadicalIdeal` coincides with vanishing of `gnsForm tr n x x`. -/
@[simp]
theorem mem_gnsRadicalIdeal_iff (htr : IsMarkovTrace ℂ (δ : ℂ) tr) {n : ℕ}
    (hpos : ∀ x : TemperleyLieb ℂ (δ : ℂ) n, 0 ≤ gnsForm tr n x x)
    (x : TemperleyLieb ℂ (δ : ℂ) n) :
    x ∈ gnsRadicalIdeal htr hpos ↔ gnsForm tr n x x = 0 := by
  rw [gnsRadicalIdeal, TwoSidedIdeal.mem_mk']
  rfl

/-- The GNS quotient `ℂ`-vector space `TemperleyLieb ℂ (δ : ℂ) n ⧸ gnsRadicalSubmodule`. -/
abbrev GNSQuotient (htr : IsMarkovTrace ℂ (δ : ℂ) tr) {n : ℕ}
    (hpos : ∀ x : TemperleyLieb ℂ (δ : ℂ) n, 0 ≤ gnsForm tr n x x) : Type :=
  TemperleyLieb ℂ (δ : ℂ) n ⧸ gnsRadicalSubmodule htr hpos

/-- Helper: `gnsForm tr n` is invariant under shifting either argument by the GNS null radical. -/
private theorem gnsForm_eq_of_sub_mem_radical (htr : IsMarkovTrace ℂ (δ : ℂ) tr) {n : ℕ}
    (hpos : ∀ x : TemperleyLieb ℂ (δ : ℂ) n, 0 ≤ gnsForm tr n x x)
    {x₁ x₂ y₁ y₂ : TemperleyLieb ℂ (δ : ℂ) n}
    (hx : x₁ - x₂ ∈ gnsRadicalSubmodule htr hpos)
    (hy : y₁ - y₂ ∈ gnsRadicalSubmodule htr hpos) :
    gnsForm tr n x₁ y₁ = gnsForm tr n x₂ y₂ := by
  have hx0 : ∀ z, gnsForm tr n (x₁ - x₂) z = 0 :=
    (gnsForm_self_eq_zero_iff_forall htr hpos _).mp hx
  have hy0 : ∀ z, gnsForm tr n (y₁ - y₂) z = 0 :=
    (gnsForm_self_eq_zero_iff_forall htr hpos _).mp hy
  have h1 : gnsForm tr n x₁ y₁ = gnsForm tr n x₂ y₁ := by
    have := hx0 y₁
    rw [sub_eq_add_neg, gnsForm_add_left, show -x₂ = (-1 : ℂ) • x₂ by simp,
      gnsForm_smul_left] at this
    simp only [star_neg, star_one, neg_mul, one_mul] at this
    exact eq_of_sub_eq_zero (by rw [sub_eq_add_neg]; exact this)
  have h2 : gnsForm tr n x₂ y₁ = gnsForm tr n x₂ y₂ := by
    have hsym := congrArg star (hy0 x₂)
    rw [← gnsForm_star_symm htr, star_zero, sub_eq_add_neg, gnsForm_add_right,
      show -y₂ = (-1 : ℂ) • y₂ by simp, gnsForm_smul_right] at hsym
    simp only [neg_mul, one_mul] at hsym
    exact eq_of_sub_eq_zero (by rw [sub_eq_add_neg]; exact hsym)
  exact h1.trans h2

/-- The induced positive-definite Hermitian inner product on `GNSQuotient htr hpos`. -/
def gnsQuotientForm (htr : IsMarkovTrace ℂ (δ : ℂ) tr) {n : ℕ}
    (hpos : ∀ x : TemperleyLieb ℂ (δ : ℂ) n, 0 ≤ gnsForm tr n x x) :
    GNSQuotient htr hpos → GNSQuotient htr hpos → ℂ :=
  Quotient.lift₂ (gnsForm tr n) fun x₁ y₁ x₂ y₂ hx hy ↦ by
    have hx' : x₁ - x₂ ∈ gnsRadicalSubmodule htr hpos :=
      (Submodule.Quotient.eq (gnsRadicalSubmodule htr hpos)).mp (Quotient.sound hx)
    have hy' : y₁ - y₂ ∈ gnsRadicalSubmodule htr hpos :=
      (Submodule.Quotient.eq (gnsRadicalSubmodule htr hpos)).mp (Quotient.sound hy)
    exact gnsForm_eq_of_sub_mem_radical htr hpos hx' hy'

/-- Evaluation of `gnsQuotientForm` on quotient classes. -/
@[simp]
theorem gnsQuotientForm_mk (htr : IsMarkovTrace ℂ (δ : ℂ) tr) {n : ℕ}
    (hpos : ∀ x : TemperleyLieb ℂ (δ : ℂ) n, 0 ≤ gnsForm tr n x x)
    (x y : TemperleyLieb ℂ (δ : ℂ) n) :
    gnsQuotientForm htr hpos (Submodule.Quotient.mk x) (Submodule.Quotient.mk y) =
      gnsForm tr n x y := by
  rfl

/-- Hermitian symmetry of `gnsQuotientForm`. -/
theorem gnsQuotientForm_star_symm (htr : IsMarkovTrace ℂ (δ : ℂ) tr) {n : ℕ}
    (hpos : ∀ x : TemperleyLieb ℂ (δ : ℂ) n, 0 ≤ gnsForm tr n x x)
    (u v : GNSQuotient htr hpos) :
    gnsQuotientForm htr hpos v u = star (gnsQuotientForm htr hpos u v) := by
  refine Quotient.inductionOn₂' u v fun x y ↦ gnsForm_star_symm htr n x y

/-- **Positive-definiteness of the GNS quotient inner product**:
`0 ≤ gnsQuotientForm u u` for all `u`, and `gnsQuotientForm u u = 0 ↔ u = 0`. -/
theorem gnsQuotientForm_pos_def (htr : IsMarkovTrace ℂ (δ : ℂ) tr) {n : ℕ}
    (hpos : ∀ x : TemperleyLieb ℂ (δ : ℂ) n, 0 ≤ gnsForm tr n x x)
    (u : GNSQuotient htr hpos) :
    0 ≤ gnsQuotientForm htr hpos u u ∧ (gnsQuotientForm htr hpos u u = 0 ↔ u = 0) := by
  refine Quotient.inductionOn' u fun x ↦ ?_
  refine ⟨hpos x, ?_⟩
  change gnsForm tr n x x = 0 ↔ Submodule.Quotient.mk (p := gnsRadicalSubmodule htr hpos) x = 0
  rw [Submodule.Quotient.mk_eq_zero, mem_gnsRadicalSubmodule_iff]

/-- **GNS positive semidefiniteness and radical-quotient positivity in the unitary regime `δ ≥ 2`.**
For any real loop parameter `δ ≥ 2` and any complex Markov trace `tr`, the GNS Hermitian form
`gnsForm tr n` is positive semidefinite on every level `n : ℕ`, its null radical is characterized
by orthogonality to all elements, and the induced inner product on `GNSQuotient` is strictly
positive definite. -/
theorem gnsInnerProduct_posSemidef_of_positivity (htr : IsMarkovTrace ℂ (δ : ℂ) tr)
    (hδ : 2 ≤ δ) (n : ℕ) :
    (∀ x : TemperleyLieb ℂ (δ : ℂ) n, 0 ≤ gnsForm tr n x x) ∧
      (∀ x : TemperleyLieb ℂ (δ : ℂ) n,
        gnsForm tr n x x = 0 ↔ ∀ y : TemperleyLieb ℂ (δ : ℂ) n, gnsForm tr n x y = 0) := by
  have hpos : ∀ x : TemperleyLieb ℂ (δ : ℂ) n, 0 ≤ gnsForm tr n x x :=
    fun x ↦ htr.map_star_mul_self_nonneg_of_two_le hδ x
  exact ⟨hpos, fun x ↦ gnsForm_self_eq_zero_iff_forall htr hpos x⟩

/-- **Jones's restriction via the GNS form**: if `δ > 0` and `gnsForm tr n` is positive
semidefinite on every number of strands `n`, then `δ ∈ jonesLoopParameters`. -/
theorem gnsInnerProduct_posSemidef_imp_mem_jonesLoopParameters
    (htr : IsMarkovTrace ℂ (δ : ℂ) tr) (hδ : 0 < δ)
    (hpos : ∀ (n : ℕ) (x : TemperleyLieb ℂ (δ : ℂ) n), 0 ≤ gnsForm tr n x x) :
    δ ∈ jonesLoopParameters :=
  htr.mem_jonesLoopParameters_of_forall_nonneg hδ hpos

end GNSComplexQuotient

/-! ### Section 6: Concrete Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- Positive unitary witness at `δ = 2` (with spin parameter `q = -1` in `ℂˣ`):
the Markov trace is positive semidefinite on every level, the two-strand Jones–Wenzl projector has
strictly positive GNS norm squared `3`, and its class in `GNSQuotient` is nonzero. -/
theorem exists_nontrivial_gns_unitary_witness :
    let _ : Fact (IsSelfAdjoint ((2 : ℝ) : ℂ)) := ⟨by simp [IsSelfAdjoint]⟩
    ∃ (tr : ∀ n : ℕ, TemperleyLieb ℂ ((2 : ℝ) : ℂ) n →ₗ[ℂ] ℂ)
      (htr : IsMarkovTrace ℂ ((2 : ℝ) : ℂ) tr),
      (∀ (n : ℕ) (x : TemperleyLieb ℂ ((2 : ℝ) : ℂ) n), 0 ≤ gnsForm tr n x x) ∧
      gnsForm tr 2 (jonesWenzl ((2 : ℝ) : ℂ) 2) (jonesWenzl ((2 : ℝ) : ℂ) 2) = 3 ∧
      Submodule.Quotient.mk
        (p := gnsRadicalSubmodule htr
          (fun x ↦ (gnsInnerProduct_posSemidef_of_positivity htr le_rfl 2).1 x))
        (jonesWenzl ((2 : ℝ) : ℂ) 2) ≠ 0 := by
  let _ : Fact (IsSelfAdjoint ((2 : ℝ) : ℂ)) := ⟨by simp [IsSelfAdjoint]⟩
  let q : ℂˣ := -1
  have hδ : ((2 : ℝ) : ℂ) = -((q : ℂ) + ((q⁻¹ : ℂˣ) : ℂ)) := by
    simp [q]; norm_num
  let tr : ∀ n : ℕ, TemperleyLieb ℂ ((2 : ℝ) : ℂ) n →ₗ[ℂ] ℂ :=
    fun _ ↦ markovTrace q hδ
  have htr : IsMarkovTrace ℂ ((2 : ℝ) : ℂ) tr := isMarkovTrace_markovTrace q hδ
  have hpos : ∀ (n : ℕ) (x : TemperleyLieb ℂ ((2 : ℝ) : ℂ) n), 0 ≤ gnsForm tr n x x :=
    fun n x ↦ (gnsInnerProduct_posSemidef_of_positivity htr le_rfl n).1 x
  have hunit : ∀ k ∈ Finset.Icc 1 2, IsUnit (qInt ℂ ((2 : ℝ) : ℂ) k) := by
    intro k hk
    have hk' : k = 1 ∨ k = 2 := by
      have := Finset.mem_Icc.mp hk
      omega
    rcases hk' with rfl | rfl <;> norm_num
  have hjw : gnsForm tr 2 (jonesWenzl ((2 : ℝ) : ℂ) 2) (jonesWenzl ((2 : ℝ) : ℂ) 2) = 3 := by
    rw [gnsForm_jonesWenzl htr hunit]
    have h2 : ((2 : ℝ) : ℂ) = 2 := by norm_num
    rw [h2, qInt_two_left]
    norm_num
  refine ⟨tr, htr, hpos, hjw, ?_⟩
  intro hzero
  rw [Submodule.Quotient.mk_eq_zero, mem_gnsRadicalSubmodule_iff, hjw] at hzero
  norm_num at hzero

/-- Negative sharpness witness at the inadmissible loop parameter `δ = 1 / 2`:
`[1] = 1` and `[2] = 1 / 2` are units, yet `[3] = (1 / 2)^2 - 1 = -3 / 4 < 0`, so the GNS form
takes the strictly negative value `-3 / 4` on `jonesWenzl (1 / 2) 2`. -/
theorem exists_inadmissible_negative_gns_witness :
    let _ : Fact (IsSelfAdjoint ((1 / 2 : ℝ) : ℂ)) := ⟨by simp [IsSelfAdjoint]⟩
    ∃ (tr : ∀ n : ℕ, TemperleyLieb ℂ ((1 / 2 : ℝ) : ℂ) n →ₗ[ℂ] ℂ),
      IsMarkovTrace ℂ ((1 / 2 : ℝ) : ℂ) tr ∧
      gnsForm tr 2 (jonesWenzl ((1 / 2 : ℝ) : ℂ) 2) (jonesWenzl ((1 / 2 : ℝ) : ℂ) 2) =
        (-(3 / 4 : ℝ) : ℂ) ∧
      ¬ (0 ≤ gnsForm tr 2 (jonesWenzl ((1 / 2 : ℝ) : ℂ) 2)
        (jonesWenzl ((1 / 2 : ℝ) : ℂ) 2)) := by
  let _ : Fact (IsSelfAdjoint ((1 / 2 : ℝ) : ℂ)) := ⟨by simp [IsSelfAdjoint]⟩
  -- Choose `q = -1/4 + i * √15 / 4` on the unit circle, so `-(q + q⁻¹) = 1/2`.
  let z : ℂ := (-1 / 4 : ℂ) + ((Real.sqrt 15 / 4 : ℝ) : ℂ) * Complex.I
  have hz_mul : z * star z = 1 := by
    have hsq : Real.sqrt 15 ^ 2 = 15 := Real.sq_sqrt (by norm_num)
    apply Complex.ext
    · simp only [z, Complex.star_def, Complex.mul_re, Complex.add_re, Complex.add_im,
        Complex.mul_im, Complex.I_re, Complex.I_im, Complex.conj_re, Complex.conj_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.one_re, Complex.div_ofNat_re,
        Complex.neg_re, Complex.one_im, Complex.neg_im, Complex.div_ofNat_im]
      nlinarith
    · simp only [z, Complex.star_def, Complex.mul_im, Complex.add_re, Complex.add_im,
        Complex.mul_re, Complex.I_re, Complex.I_im, Complex.conj_re, Complex.conj_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.one_im, Complex.div_ofNat_re,
        Complex.neg_re, Complex.one_re, Complex.neg_im, Complex.div_ofNat_im]
      ring
  have hz_ne : z ≠ 0 := fun h0 ↦ by
    rw [h0, zero_mul] at hz_mul
    exact zero_ne_one hz_mul
  let q : ℂˣ := Units.mk0 z hz_ne
  have hqinv : ((q⁻¹ : ℂˣ) : ℂ) = star z := by
    have h1 : (q : ℂ) * star z = 1 := hz_mul
    calc
      ((q⁻¹ : ℂˣ) : ℂ) = ((q⁻¹ : ℂˣ) : ℂ) * ((q : ℂ) * star z) := by rw [h1, mul_one]
      _ = (((q⁻¹ : ℂˣ) : ℂ) * (q : ℂ)) * star z := (mul_assoc _ _ _).symm
      _ = star z := by rw [q.inv_mul, one_mul]
  have hδ : ((1 / 2 : ℝ) : ℂ) = -((q : ℂ) + ((q⁻¹ : ℂˣ) : ℂ)) := by
    rw [hqinv]
    change ((1 / 2 : ℝ) : ℂ) = -(z + star z)
    apply Complex.ext
    · simp [z]
      norm_num
    · simp [z]
  let tr : ∀ n : ℕ, TemperleyLieb ℂ ((1 / 2 : ℝ) : ℂ) n →ₗ[ℂ] ℂ :=
    fun _ ↦ markovTrace q hδ
  have htr : IsMarkovTrace ℂ ((1 / 2 : ℝ) : ℂ) tr := isMarkovTrace_markovTrace q hδ
  have hunit : ∀ k ∈ Finset.Icc 1 2, IsUnit (qInt ℂ ((1 / 2 : ℝ) : ℂ) k) := by
    intro k hk
    have hk' : k = 1 ∨ k = 2 := by
      have := Finset.mem_Icc.mp hk
      omega
    rcases hk' with rfl | rfl <;> norm_num
  have hval : gnsForm tr 2 (jonesWenzl ((1 / 2 : ℝ) : ℂ) 2)
      (jonesWenzl ((1 / 2 : ℝ) : ℂ) 2) = (-(3 / 4 : ℝ) : ℂ) := by
    rw [gnsForm_jonesWenzl htr hunit, qInt_add_two]
    norm_num
  refine ⟨tr, htr, hval, ?_⟩
  rw [hval]
  intro hle
  have hre := (Complex.le_def.mp hle).1
  norm_num at hre

end Witnesses

end QuantumAlgebra.TemperleyLiebInterop
