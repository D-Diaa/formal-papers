module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Polynomial.BigOperators
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Data.Fin.VecNotation

/-!
# Polarized Unramified Parameters, Quadratic Base Change, and Weil Purity

This module develops the local algebraic and archimedean Satake theory underlying polarized
conjugate-self-dual base change and cohomological Frobenius cutouts on unitary Shimura varieties,
following R. E. Kottwitz (1992), *Points on some Shimura varieties over finite fields*,
J. Amer. Math. Soc. 5, 373–444, Section 7, and S. W. Shin (2011), *Galois representations arising
from some compact Shimura varieties*, Ann. of Math. (2) 173, 1645–1741, Sections 2.1–2.3 and 6.1:

1. **Split-place polarized Satake pairs (`PolarizedSatakePair`)**: Over any commutative ring `R`,
   `PolarizedSatakePair R n` records invertible split-place Satake parameters `alpha : Fin n → Rˣ`,
   conjugate-place parameters `alphaConj : Fin n → Rˣ`, similitude multiplier `similitude : Rˣ`,
   and Weyl permutation `perm : Equiv.Perm (Fin n)` satisfying
   `∀ i, alphaConj (perm i) * alpha i = similitude`. We establish conjugate-place involution
   (`swap`, `swapEquiv`), Weyl reindexing (`reindex`), ring-homomorphism functoriality (`map`),
   unramified cyclic base change (`baseChange`, `zpow`, `contragredient`) with tower compatibility,
   central character twists (`twist`, `twistUnit`), the Taylor–Shin determinant multiplier law
   `(∏ i, alpha i) * (∏ i, alphaConj i) = similitude ^ n`, power-sum Frobenius–Hecke trace duality,
   and reversed local Euler polynomial functional equations.
2. **Inert-place quadratic unramified base change**: Over any commutative ring `R`, we prove the
   quadratic linear-pair factorization `(1 - C a * X) * (1 + C a * X) = 1 - C (a ^ 2) * X ^ 2`,
   the rank-`n` product Euler factor identity and `X ^ 2` composition law, invariance under
   involutive base-change signs `IsInvolutiveSign` (`ε i ^ 2 = 1`), parity dichotomy for signed
   quadratic power sums (vanishing for odd `j` and doubling `2 * ∑ i, (α i ^ 2) ^ k` for
   `j = 2 * k`), and lifting to squared self-dual `PolarizedSatakePair`s.
3. **Archimedean Weil purity and Ramanujan–Hasse trace bounds**: On `ℂ`, for unit-circle Satake
   vectors `IsTempered` (`∀ i, ‖alpha i‖ = 1`) shifted by real half-weight `qHalf`, we prove the
   exact characterization of Weil purity (`‖z‖ = qHalf` on all roots of the Frobenius polynomial
   iff `IsTempered alpha` when `0 < qHalf`), the Ramanujan–Hasse trace bound
   `‖∑ i, ((qHalf : ℂ) * alpha i) ^ j‖ ≤ n * qHalf ^ j` with constant-vector equality at `j = 1`
   and all `j`, complex-conjugation self-duality
   `((qHalf : ℂ) * alpha i) * star ((qHalf : ℂ) * alpha i) = (qHalf : ℂ) ^ 2`, and the induced
   complex polarized Satake pair `weilPurePolarizedPair` with multiplier `qHalf ^ 2`.
4. **Concrete ground producers and Arthur / Saito–Kurokawa sharpness counterexample**: Explicit
   `0`-axiom instances over `ℚ` and `ℂ` (rank-`2` split `GL_2`/`U(2)` pair, rank-`3` split `U(3)`
   pair requiring nontrivial Weyl transposition `Equiv.swap 0 2`, rank-`3` Weil-pure unitary vector
   `![1, I, -I]`, and the non-tempered self-dual pair `![2, 1/2]` at `qHalf = 3` violating both
   Weil purity and the Ramanujan–Hasse trace bound).

## Main declarations

* `PolarizedBaseChange.PolarizedSatakePair`, `PolarizedBaseChange.PolarizedSatakePair.swap`,
  `PolarizedBaseChange.PolarizedSatakePair.swapEquiv`,
  `PolarizedBaseChange.PolarizedSatakePair.reindex`, `PolarizedBaseChange.PolarizedSatakePair.map`
* `PolarizedBaseChange.PolarizedSatakePair.baseChange`,
  `PolarizedBaseChange.PolarizedSatakePair.zpow`,
  `PolarizedBaseChange.PolarizedSatakePair.contragredient`,
  `PolarizedBaseChange.PolarizedSatakePair.twist`,
  `PolarizedBaseChange.PolarizedSatakePair.twistUnit`
* `PolarizedBaseChange.PolarizedSatakePair.prod_alpha_mul_prod_alphaConj`,
  `PolarizedBaseChange.PolarizedSatakePair.sum_alphaConj_pow_eq`,
  `PolarizedBaseChange.PolarizedSatakePair.prod_euler_alphaConj_eq`,
  `PolarizedBaseChange.PolarizedSatakePair.C_det_mul_eulerFactorConj`
* `PolarizedBaseChange.IsInvolutiveSign`, `PolarizedBaseChange.inertQuadraticEulerFactor`,
  `PolarizedBaseChange.prod_inert_euler_factorization`,
  `PolarizedBaseChange.prod_inert_euler_of_involutive_sign`,
  `PolarizedBaseChange.sum_inert_pair_pow_of_odd`,
  `PolarizedBaseChange.sum_inert_pair_pow_even_sq`
* `PolarizedBaseChange.IsTempered`, `PolarizedBaseChange.frobeniusCharPoly`,
  `PolarizedBaseChange.weil_purity_norm_eq`, `PolarizedBaseChange.weil_purity_norm_sq_eq`,
  `PolarizedBaseChange.weil_purity_iff_isTempered`,
  `PolarizedBaseChange.ramanujan_hasse_trace_bound`,
  `PolarizedBaseChange.mul_star_frobenius_root_eq_sq`,
  `PolarizedBaseChange.weilPurePolarizedPair`
* `PolarizedBaseChange.splitGL2PairRat`, `PolarizedBaseChange.splitU3WeylSwapPairRat`,
  `PolarizedBaseChange.weilPureUnitaryVec`, `PolarizedBaseChange.arthurNonTemperedPairRat`,
  `PolarizedBaseChange.arthurNonTemperedPairComplex`,
  `PolarizedBaseChange.exists_polarizedSatakePair_not_tempered_and_trace_gt`
-/

@[expose] public section

namespace PolarizedBaseChange

open Polynomial

section SplitPolarizedPair

/-- Unramified polarized Satake parameter pair of rank `n` over a commutative ring `R` at a pair of
conjugate split places, consisting of invertible Satake tuples `alpha` and `alphaConj`, a
similitude multiplier `similitude`, and a Weyl permutation `perm` witnessing
`alphaConj (perm i) * alpha i = similitude` for every index `i : Fin n`. -/
@[ext]
structure PolarizedSatakePair (R : Type*) [CommRing R] (n : ℕ) where
  /-- Invertible unramified Satake parameters at a split place. -/
  alpha : Fin n → Rˣ
  /-- Invertible unramified Satake parameters at the conjugate split place. -/
  alphaConj : Fin n → Rˣ
  /-- Invertible similitude (polarization) multiplier relating conjugate parameters. -/
  similitude : Rˣ
  /-- Weyl group permutation pairing conjugate Satake parameters. -/
  perm : Equiv.Perm (Fin n)
  /-- Pointwise polarized conjugate-self-duality relation. -/
  polarized_eq : ∀ i : Fin n, alphaConj (perm i) * alpha i = similitude

namespace PolarizedSatakePair

variable {R : Type*} [CommRing R] {n : ℕ}

/-- Commuted pointwise polarization identity `alpha i * alphaConj (perm i) = similitude`. -/
theorem alpha_mul_alphaConj_perm (P : PolarizedSatakePair R n) (i : Fin n) :
    P.alpha i * P.alphaConj (P.perm i) = P.similitude := by
  rw [mul_comm]
  exact P.polarized_eq i

/-- Coerced ring-level polarization identity `(alphaConj (perm i) : R) * (alpha i : R) = c`. -/
theorem val_alphaConj_perm_mul_alpha (P : PolarizedSatakePair R n) (i : Fin n) :
    (P.alphaConj (P.perm i) : R) * (P.alpha i : R) = (P.similitude : R) := by
  exact_mod_cast P.polarized_eq i

/-- Explicit formula for `alphaConj (perm i)` as `similitude * (alpha i)⁻¹` in `Rˣ`. -/
theorem alphaConj_perm_eq_similitude_mul_inv (P : PolarizedSatakePair R n) (i : Fin n) :
    P.alphaConj (P.perm i) = P.similitude * (P.alpha i)⁻¹ := by
  exact eq_mul_inv_of_mul_eq (P.polarized_eq i)

/-- Explicit formula for `alphaConj i` via the inverse Weyl permutation `perm.symm`. -/
theorem alphaConj_eq_similitude_mul_inv (P : PolarizedSatakePair R n) (i : Fin n) :
    P.alphaConj i = P.similitude * (P.alpha (P.perm.symm i))⁻¹ := by
  have h := P.alphaConj_perm_eq_similitude_mul_inv (P.perm.symm i)
  rwa [Equiv.apply_symm_apply] at h

/-- Explicit formula for `alpha i` as `similitude * (alphaConj (perm i))⁻¹` in `Rˣ`. -/
theorem alpha_eq_similitude_mul_inv (P : PolarizedSatakePair R n) (i : Fin n) :
    P.alpha i = P.similitude * (P.alphaConj (P.perm i))⁻¹ := by
  exact eq_mul_inv_of_mul_eq (P.alpha_mul_alphaConj_perm i)

/-- Coerced ring-level identity `(alphaConj (perm i) : R) = c * ((alpha i)⁻¹ : Rˣ)`. -/
theorem val_alphaConj_perm_eq (P : PolarizedSatakePair R n) (i : Fin n) :
    (P.alphaConj (P.perm i) : R) = (P.similitude : R) * (((P.alpha i)⁻¹ : Rˣ) : R) := by
  rw [P.alphaConj_perm_eq_similitude_mul_inv, Units.val_mul]

/-- Conjugate-place symmetry swapping `alpha` and `alphaConj` while inverting `perm`. -/
def swap (P : PolarizedSatakePair R n) : PolarizedSatakePair R n where
  alpha := P.alphaConj
  alphaConj := P.alpha
  similitude := P.similitude
  perm := P.perm.symm
  polarized_eq i := by
    have h := P.alpha_mul_alphaConj_perm (P.perm.symm i)
    rwa [Equiv.apply_symm_apply] at h

@[scoped simp] theorem swap_alpha (P : PolarizedSatakePair R n) : P.swap.alpha = P.alphaConj := rfl

@[scoped simp] theorem swap_alphaConj (P : PolarizedSatakePair R n) :
    P.swap.alphaConj = P.alpha := rfl

@[scoped simp] theorem swap_similitude (P : PolarizedSatakePair R n) :
    P.swap.similitude = P.similitude := rfl

@[scoped simp] theorem swap_perm (P : PolarizedSatakePair R n) : P.swap.perm = P.perm.symm := rfl

/-- Swapping conjugate split places twice is the identity on `PolarizedSatakePair R n`. -/
@[scoped simp]
theorem swap_swap (P : PolarizedSatakePair R n) : P.swap.swap = P :=
  rfl

variable (R n) in
/-- Bundled involutive equivalence swapping the two conjugate split places. -/
def swapEquiv : PolarizedSatakePair R n ≃ PolarizedSatakePair R n where
  toFun := swap
  invFun := swap
  left_inv := swap_swap
  right_inv := swap_swap

@[scoped simp] theorem swapEquiv_apply (P : PolarizedSatakePair R n) :
    swapEquiv R n P = P.swap := rfl

@[scoped simp] theorem swapEquiv_symm : (swapEquiv R n).symm = swapEquiv R n := rfl

/-- Reindexing `alpha` by `σ` and `alphaConj` by `τ` in the Weyl group `Equiv.Perm (Fin n)`
produces a `PolarizedSatakePair` with conjugated Weyl permutation `τ⁻¹ * perm * σ`. -/
def reindex (σ τ : Equiv.Perm (Fin n)) (P : PolarizedSatakePair R n) :
    PolarizedSatakePair R n where
  alpha i := P.alpha (σ i)
  alphaConj i := P.alphaConj (τ i)
  similitude := P.similitude
  perm := (σ.trans P.perm).trans τ.symm
  polarized_eq i := by
    simp only [Equiv.trans_apply, Equiv.apply_symm_apply]
    exact P.polarized_eq (σ i)

@[scoped simp] theorem reindex_alpha (σ τ : Equiv.Perm (Fin n)) (P : PolarizedSatakePair R n)
    (i : Fin n) : (P.reindex σ τ).alpha i = P.alpha (σ i) := rfl

@[scoped simp] theorem reindex_alphaConj (σ τ : Equiv.Perm (Fin n)) (P : PolarizedSatakePair R n)
    (i : Fin n) : (P.reindex σ τ).alphaConj i = P.alphaConj (τ i) := rfl

@[scoped simp] theorem reindex_similitude (σ τ : Equiv.Perm (Fin n)) (P : PolarizedSatakePair R n) :
    (P.reindex σ τ).similitude = P.similitude := rfl

/-- Trivial Weyl reindexing leaves a `PolarizedSatakePair` unchanged. -/
@[scoped simp]
theorem reindex_refl (P : PolarizedSatakePair R n) :
    P.reindex (Equiv.refl (Fin n)) (Equiv.refl (Fin n)) = P :=
  rfl

/-- Functorial pushforward of a `PolarizedSatakePair` along a ring homomorphism `f : R →+* S`. -/
def map {S : Type*} [CommRing S] (f : R →+* S) (P : PolarizedSatakePair R n) :
    PolarizedSatakePair S n where
  alpha i := Units.map f.toMonoidHom (P.alpha i)
  alphaConj i := Units.map f.toMonoidHom (P.alphaConj i)
  similitude := Units.map f.toMonoidHom P.similitude
  perm := P.perm
  polarized_eq i := by
    rw [← map_mul, P.polarized_eq i]

@[scoped simp] theorem val_map_alpha {S : Type*} [CommRing S] (f : R →+* S)
    (P : PolarizedSatakePair R n) (i : Fin n) : ((P.map f).alpha i : S) = f (P.alpha i : R) := rfl

@[scoped simp] theorem val_map_alphaConj {S : Type*} [CommRing S] (f : R →+* S)
    (P : PolarizedSatakePair R n) (i : Fin n) :
    ((P.map f).alphaConj i : S) = f (P.alphaConj i : R) := rfl

@[scoped simp] theorem val_map_similitude {S : Type*} [CommRing S] (f : R →+* S)
    (P : PolarizedSatakePair R n) : ((P.map f).similitude : S) = f (P.similitude : R) := rfl

@[scoped simp] theorem map_perm {S : Type*} [CommRing S] (f : R →+* S)
    (P : PolarizedSatakePair R n) : (P.map f).perm = P.perm := rfl

/-- Pushing forward along the identity ring homomorphism is the identity. -/
@[scoped simp]
theorem map_id (P : PolarizedSatakePair R n) : P.map (RingHom.id R) = P :=
  rfl

/-- Pushing forward commutes with composition of ring homomorphisms. -/
theorem map_comp {S T : Type*} [CommRing S] [CommRing T] (g : S →+* T) (f : R →+* S)
    (P : PolarizedSatakePair R n) : (P.map f).map g = P.map (g.comp f) :=
  rfl

/-- Pushing forward along a ring homomorphism commutes with conjugate-place `swap`. -/
theorem map_swap {S : Type*} [CommRing S] (f : R →+* S) (P : PolarizedSatakePair R n) :
    (P.map f).swap = P.swap.map f :=
  rfl

/-! ### Unramified Cyclic Base Change, Contragredient, and Character Twists -/

/-- Unramified cyclic base change of degree `r : ℕ`, raising all split-place parameters,
conjugate-place parameters, and the similitude multiplier to the `r`-th power while preserving
the Weyl permutation `perm`. -/
def baseChange (P : PolarizedSatakePair R n) (r : ℕ) : PolarizedSatakePair R n where
  alpha i := P.alpha i ^ r
  alphaConj i := P.alphaConj i ^ r
  similitude := P.similitude ^ r
  perm := P.perm
  polarized_eq i := by
    rw [← mul_pow, P.polarized_eq i]

@[scoped simp] theorem baseChange_alpha (P : PolarizedSatakePair R n) (r : ℕ) (i : Fin n) :
    (P.baseChange r).alpha i = P.alpha i ^ r := rfl

@[scoped simp] theorem baseChange_alphaConj (P : PolarizedSatakePair R n) (r : ℕ) (i : Fin n) :
    (P.baseChange r).alphaConj i = P.alphaConj i ^ r := rfl

@[scoped simp] theorem baseChange_similitude (P : PolarizedSatakePair R n) (r : ℕ) :
    (P.baseChange r).similitude = P.similitude ^ r := rfl

@[scoped simp] theorem baseChange_perm (P : PolarizedSatakePair R n) (r : ℕ) :
    (P.baseChange r).perm = P.perm := rfl

/-- Degree-`1` cyclic base change is the identity. -/
@[scoped simp]
theorem baseChange_one (P : PolarizedSatakePair R n) : P.baseChange 1 = P := by
  ext i
  · simp [baseChange]
  · simp [baseChange]
  · simp [baseChange]
  · rfl

/-- Tower transitivity of unramified cyclic base change: iterating degree `r` then degree `s`
agrees with degree `r * s`. -/
theorem baseChange_mul (P : PolarizedSatakePair R n) (r s : ℕ) :
    (P.baseChange r).baseChange s = P.baseChange (r * s) := by
  ext i
  · simp [baseChange, pow_mul]
  · simp [baseChange, pow_mul]
  · simp [baseChange, pow_mul]
  · rfl

/-- Unramified cyclic base change commutes with conjugate-place `swap`. -/
theorem swap_baseChange (P : PolarizedSatakePair R n) (r : ℕ) :
    (P.baseChange r).swap = P.swap.baseChange r :=
  rfl

/-- Integer-power operation `m : ℤ` on a `PolarizedSatakePair`, unifying cyclic base change
(`m ≥ 0`) and contragredient base change (`m < 0`). -/
def zpow (P : PolarizedSatakePair R n) (m : ℤ) : PolarizedSatakePair R n where
  alpha i := P.alpha i ^ m
  alphaConj i := P.alphaConj i ^ m
  similitude := P.similitude ^ m
  perm := P.perm
  polarized_eq i := by
    rw [← mul_zpow, P.polarized_eq i]

@[scoped simp] theorem zpow_alpha (P : PolarizedSatakePair R n) (m : ℤ) (i : Fin n) :
    (P.zpow m).alpha i = P.alpha i ^ m := rfl

@[scoped simp] theorem zpow_alphaConj (P : PolarizedSatakePair R n) (m : ℤ) (i : Fin n) :
    (P.zpow m).alphaConj i = P.alphaConj i ^ m := rfl

@[scoped simp] theorem zpow_similitude (P : PolarizedSatakePair R n) (m : ℤ) :
    (P.zpow m).similitude = P.similitude ^ m := rfl

@[scoped simp] theorem zpow_perm (P : PolarizedSatakePair R n) (m : ℤ) :
    (P.zpow m).perm = P.perm := rfl

/-- Integer-power operation at `(r : ℤ)` coincides with unramified `baseChange r`. -/
@[scoped simp]
theorem zpow_natCast (P : PolarizedSatakePair R n) (r : ℕ) :
    P.zpow (r : ℤ) = P.baseChange r := by
  ext i
  · simp [zpow, baseChange]
  · simp [zpow, baseChange]
  · simp [zpow, baseChange]
  · rfl

/-- Contragredient (dual) polarized Satake pair obtained by inverting parameters and multiplier. -/
def contragredient (P : PolarizedSatakePair R n) : PolarizedSatakePair R n where
  alpha i := (P.alpha i)⁻¹
  alphaConj i := (P.alphaConj i)⁻¹
  similitude := P.similitude⁻¹
  perm := P.perm
  polarized_eq i := by
    rw [← mul_inv, P.polarized_eq i]

@[scoped simp] theorem contragredient_alpha (P : PolarizedSatakePair R n) (i : Fin n) :
    P.contragredient.alpha i = (P.alpha i)⁻¹ := rfl

@[scoped simp] theorem contragredient_alphaConj (P : PolarizedSatakePair R n) (i : Fin n) :
    P.contragredient.alphaConj i = (P.alphaConj i)⁻¹ := rfl

@[scoped simp] theorem contragredient_similitude (P : PolarizedSatakePair R n) :
    P.contragredient.similitude = P.similitude⁻¹ := rfl

@[scoped simp] theorem contragredient_perm (P : PolarizedSatakePair R n) :
    P.contragredient.perm = P.perm := rfl

/-- Taking the contragredient twice recovers the original `PolarizedSatakePair`. -/
@[scoped simp]
theorem contragredient_contragredient (P : PolarizedSatakePair R n) :
    P.contragredient.contragredient = P := by
  ext i
  · simp [contragredient]
  · simp [contragredient]
  · simp [contragredient]
  · rfl

/-- Central character twist of a `PolarizedSatakePair` by split-place scalars `χ, χConj : Rˣ`,
multiplying the similitude factor by `χ * χConj`. -/
def twist (P : PolarizedSatakePair R n) (χ χConj : Rˣ) : PolarizedSatakePair R n where
  alpha i := χ * P.alpha i
  alphaConj i := χConj * P.alphaConj i
  similitude := (χ * χConj) * P.similitude
  perm := P.perm
  polarized_eq i := by
    calc
      (χConj * P.alphaConj (P.perm i)) * (χ * P.alpha i)
          = (χ * χConj) * (P.alphaConj (P.perm i) * P.alpha i) := by
            simp only [mul_assoc, mul_left_comm, mul_comm]
      _ = (χ * χConj) * P.similitude := by rw [P.polarized_eq i]

@[scoped simp] theorem twist_alpha (P : PolarizedSatakePair R n) (χ χConj : Rˣ) (i : Fin n) :
    (P.twist χ χConj).alpha i = χ * P.alpha i := rfl

@[scoped simp] theorem twist_alphaConj (P : PolarizedSatakePair R n) (χ χConj : Rˣ) (i : Fin n) :
    (P.twist χ χConj).alphaConj i = χConj * P.alphaConj i := rfl

@[scoped simp] theorem twist_similitude (P : PolarizedSatakePair R n) (χ χConj : Rˣ) :
    (P.twist χ χConj).similitude = (χ * χConj) * P.similitude := rfl

@[scoped simp] theorem twist_perm (P : PolarizedSatakePair R n) (χ χConj : Rˣ) :
    (P.twist χ χConj).perm = P.perm := rfl

/-- Multiplier-preserving unitary central character twist `(χ, χ⁻¹)`, scaling `alpha` by `χ`
and `alphaConj` by `χ⁻¹` while keeping `similitude` invariant. -/
def twistUnit (P : PolarizedSatakePair R n) (χ : Rˣ) : PolarizedSatakePair R n where
  alpha i := χ * P.alpha i
  alphaConj i := χ⁻¹ * P.alphaConj i
  similitude := P.similitude
  perm := P.perm
  polarized_eq i := by
    calc
      (χ⁻¹ * P.alphaConj (P.perm i)) * (χ * P.alpha i)
          = (χ⁻¹ * χ) * (P.alphaConj (P.perm i) * P.alpha i) := by
            simp only [mul_assoc, mul_left_comm, mul_comm]
      _ = P.similitude := by rw [inv_mul_cancel, one_mul, P.polarized_eq i]

@[scoped simp] theorem twistUnit_alpha (P : PolarizedSatakePair R n) (χ : Rˣ) (i : Fin n) :
    (P.twistUnit χ).alpha i = χ * P.alpha i := rfl

@[scoped simp] theorem twistUnit_alphaConj (P : PolarizedSatakePair R n) (χ : Rˣ) (i : Fin n) :
    (P.twistUnit χ).alphaConj i = χ⁻¹ * P.alphaConj i := rfl

@[scoped simp] theorem twistUnit_similitude (P : PolarizedSatakePair R n) (χ : Rˣ) :
    (P.twistUnit χ).similitude = P.similitude := rfl

@[scoped simp] theorem twistUnit_perm (P : PolarizedSatakePair R n) (χ : Rˣ) :
    (P.twistUnit χ).perm = P.perm := rfl

/-- Twisting by the trivial character `1` leaves `P` unchanged. -/
@[scoped simp]
theorem twistUnit_one (P : PolarizedSatakePair R n) : P.twistUnit 1 = P := by
  ext i
  · simp [twistUnit]
  · simp [twistUnit]
  · rfl
  · rfl

/-- Unitary central twists compose multiplicatively: `(P.twistUnit χ₁).twistUnit χ₂` equals
`P.twistUnit (χ₂ * χ₁)`. -/
theorem twistUnit_twistUnit (P : PolarizedSatakePair R n) (χ₁ χ₂ : Rˣ) :
    (P.twistUnit χ₁).twistUnit χ₂ = P.twistUnit (χ₂ * χ₁) := by
  ext i
  · simp only [twistUnit, Units.val_mul, mul_assoc]
  · simp only [twistUnit, mul_inv_rev, Units.val_mul, mul_assoc, mul_left_comm]
  · rfl
  · rfl

/-! ### Taylor–Shin Determinant Multiplier Law, Power-Sum Duality, and Euler Factors -/

private lemma val_prod_units {ι : Type*} (s : Finset ι) (f : ι → Rˣ) :
    ((∏ i ∈ s, f i : Rˣ) : R) = ∏ i ∈ s, (f i : R) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s has ih =>
      rw [Finset.prod_insert has, Finset.prod_insert has, Units.val_mul, ih]

/-- Unramified Satake determinant `∏ i, alpha i` in `Rˣ` at the split place. -/
def det (P : PolarizedSatakePair R n) : Rˣ := ∏ i : Fin n, P.alpha i

/-- Unramified Satake determinant `∏ i, alphaConj i` in `Rˣ` at the conjugate split place. -/
def detConj (P : PolarizedSatakePair R n) : Rˣ := ∏ i : Fin n, P.alphaConj i

@[scoped simp] theorem swap_det (P : PolarizedSatakePair R n) : P.swap.det = P.detConj := rfl

@[scoped simp] theorem swap_detConj (P : PolarizedSatakePair R n) : P.swap.detConj = P.det := rfl

/-- **Taylor–Shin Determinant Multiplier Law**: the product of the split-place Satake parameters
and conjugate-place Satake parameters equals `similitude ^ n` in `Rˣ`. -/
theorem prod_alpha_mul_prod_alphaConj (P : PolarizedSatakePair R n) :
    (∏ i : Fin n, P.alpha i) * (∏ i : Fin n, P.alphaConj i) = P.similitude ^ n := by
  calc
    (∏ i : Fin n, P.alpha i) * (∏ i : Fin n, P.alphaConj i)
        = (∏ i : Fin n, P.alpha i) * (∏ i : Fin n, P.alphaConj (P.perm i)) := by
          rw [Equiv.prod_comp P.perm P.alphaConj]
    _ = ∏ i : Fin n, (P.alpha i * P.alphaConj (P.perm i)) := by
          rw [← Finset.prod_mul_distrib]
    _ = ∏ _i : Fin n, P.similitude := by
          refine Finset.prod_congr rfl ?_
          intro i _hi
          exact P.alpha_mul_alphaConj_perm i
    _ = P.similitude ^ n := by
          simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- Determinant formulation of the Taylor–Shin multiplier law: `P.det * P.detConj = c ^ n`. -/
theorem det_mul_detConj (P : PolarizedSatakePair R n) :
    P.det * P.detConj = P.similitude ^ n :=
  P.prod_alpha_mul_prod_alphaConj

/-- Ring-coerced Taylor–Shin determinant multiplier law in `R`. -/
theorem val_prod_alpha_mul_prod_alphaConj (P : PolarizedSatakePair R n) :
    (∏ i : Fin n, (P.alpha i : R)) * (∏ i : Fin n, (P.alphaConj i : R)) =
      (P.similitude : R) ^ n := by
  have h := congrArg (Units.val : Rˣ → R) P.prod_alpha_mul_prod_alphaConj
  rw [Units.val_mul, val_prod_units, val_prod_units, Units.val_pow_eq_pow_val] at h
  exact h

/-- For a strictly self-dual pair (`alphaConj = alpha` and `similitude = 1`), the Satake
determinant has order dividing `2`: `(∏ i, alpha i) ^ 2 = 1`. -/
theorem prod_alpha_sq_eq_one_of_self_dual (P : PolarizedSatakePair R n)
    (hconj : P.alphaConj = P.alpha) (hsim : P.similitude = 1) :
    (∏ i : Fin n, P.alpha i) ^ 2 = 1 := by
  calc
    (∏ i : Fin n, P.alpha i) ^ 2
        = (∏ i : Fin n, P.alpha i) * (∏ i : Fin n, P.alphaConj i) := by
          rw [sq, hconj]
    _ = P.similitude ^ n := P.prod_alpha_mul_prod_alphaConj
    _ = 1 := by rw [hsim, one_pow]

/-- Compatibility of `det` with unramified cyclic base change `baseChange r`. -/
theorem det_baseChange (P : PolarizedSatakePair R n) (r : ℕ) :
    (P.baseChange r).det = P.det ^ r := by
  simp only [det, baseChange_alpha, Finset.prod_pow]

/-- Compatibility of `det` with central character twists. -/
theorem det_twist (P : PolarizedSatakePair R n) (χ χConj : Rˣ) :
    (P.twist χ χConj).det = χ ^ n * P.det := by
  simp only [det, twist_alpha, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin]

/-- Degree-`j` Frobenius–Hecke power sum `∑ i, (alpha i : R) ^ j` at the split place. -/
def powerSum (P : PolarizedSatakePair R n) (j : ℕ) : R := ∑ i : Fin n, (P.alpha i : R) ^ j

/-- Degree-`j` Frobenius–Hecke power sum `∑ i, (alphaConj i : R) ^ j` at the conjugate place. -/
def powerSumConj (P : PolarizedSatakePair R n) (j : ℕ) : R := ∑ i : Fin n, (P.alphaConj i : R) ^ j

/-- Degree-`j` inverse power sum `∑ i, ((alpha i)⁻¹ : R) ^ j` at the split place. -/
def powerSumInv (P : PolarizedSatakePair R n) (j : ℕ) : R :=
  ∑ i : Fin n, (((P.alpha i)⁻¹ : Rˣ) : R) ^ j

/-- **Power-Sum Duality**: the degree-`j` power sum at the conjugate split place equals
`similitude ^ j` times the degree-`j` power sum of the inverse parameters at the split place. -/
theorem sum_alphaConj_pow_eq (P : PolarizedSatakePair R n) (j : ℕ) :
    ∑ i : Fin n, (P.alphaConj i : R) ^ j =
      (P.similitude : R) ^ j * ∑ i : Fin n, (((P.alpha i)⁻¹ : Rˣ) : R) ^ j := by
  calc
    ∑ i : Fin n, (P.alphaConj i : R) ^ j
        = ∑ i : Fin n, (P.alphaConj (P.perm i) : R) ^ j := by
          rw [Equiv.sum_comp P.perm (fun i ↦ (P.alphaConj i : R) ^ j)]
    _ = ∑ i : Fin n, ((P.similitude : R) * (((P.alpha i)⁻¹ : Rˣ) : R)) ^ j := by
          refine Finset.sum_congr rfl ?_
          intro i _hi
          rw [P.val_alphaConj_perm_eq i]
    _ = ∑ i : Fin n, (P.similitude : R) ^ j * (((P.alpha i)⁻¹ : Rˣ) : R) ^ j := by
          refine Finset.sum_congr rfl ?_
          intro i _hi
          rw [mul_pow]
    _ = (P.similitude : R) ^ j * ∑ i : Fin n, (((P.alpha i)⁻¹ : Rˣ) : R) ^ j := by
          rw [← Finset.mul_sum]

/-- Power-sum duality stated in terms of `powerSumConj` and `powerSumInv`. -/
theorem powerSumConj_eq_similitude_pow_mul_powerSumInv (P : PolarizedSatakePair R n) (j : ℕ) :
    P.powerSumConj j = (P.similitude : R) ^ j * P.powerSumInv j :=
  P.sum_alphaConj_pow_eq j

/-- Symmetric power-sum duality expressing `∑ i, (alpha i : R) ^ j` in terms of `alphaConj⁻¹`. -/
theorem sum_alpha_pow_eq (P : PolarizedSatakePair R n) (j : ℕ) :
    ∑ i : Fin n, (P.alpha i : R) ^ j =
      (P.similitude : R) ^ j * ∑ i : Fin n, (((P.alphaConj i)⁻¹ : Rˣ) : R) ^ j :=
  P.swap.sum_alphaConj_pow_eq j

/-- At exponent `0`, the split-place power sum equals the rank `(n : R)`. -/
@[scoped simp]
theorem powerSum_zero (P : PolarizedSatakePair R n) : P.powerSum 0 = (n : R) := by
  simp only [powerSum, pow_zero, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one]

/-- Degree-`j` power sum after degree-`r` cyclic base change equals the degree-`(r * j)` power sum
of `P`. -/
theorem powerSum_baseChange (P : PolarizedSatakePair R n) (r j : ℕ) :
    (P.baseChange r).powerSum j = P.powerSum (r * j) := by
  simp only [powerSum, baseChange_alpha, Units.val_pow_eq_pow_val, pow_mul]

/-- Power sums commute with ring homomorphisms `f : R →+* S`. -/
theorem map_powerSum {S : Type*} [CommRing S] (f : R →+* S) (P : PolarizedSatakePair R n)
    (j : ℕ) : (P.map f).powerSum j = f (P.powerSum j) := by
  simp only [powerSum, val_map_alpha, map_sum, map_pow]

/-- Reciprocal local Euler polynomial `∏ i, (1 - C (alpha i) * X)` at the split place. -/
noncomputable def eulerFactor (P : PolarizedSatakePair R n) : Polynomial R :=
  ∏ i : Fin n, (1 - C (P.alpha i : R) * X)

/-- Reciprocal local Euler polynomial `∏ i, (1 - C (alphaConj i) * X)` at the conjugate place. -/
noncomputable def eulerFactorConj (P : PolarizedSatakePair R n) : Polynomial R :=
  ∏ i : Fin n, (1 - C (P.alphaConj i : R) * X)

@[scoped simp] theorem swap_eulerFactor (P : PolarizedSatakePair R n) :
    P.swap.eulerFactor = P.eulerFactorConj := rfl

@[scoped simp] theorem swap_eulerFactorConj (P : PolarizedSatakePair R n) :
    P.swap.eulerFactorConj = P.eulerFactor := rfl

/-- **Reversed Euler Polynomial Duality**: the conjugate-place reciprocal Euler polynomial equals
the product of `1 - C (similitude * (alpha i)⁻¹) * X` over `i : Fin n`. -/
theorem prod_euler_alphaConj_eq (P : PolarizedSatakePair R n) :
    ∏ i : Fin n, (1 - C (P.alphaConj i : R) * X) =
      ∏ i : Fin n, (1 - C ((P.similitude * (P.alpha i)⁻¹ : Rˣ) : R) * X) := by
  calc
    ∏ i : Fin n, (1 - C (P.alphaConj i : R) * X)
        = ∏ i : Fin n, (1 - C (P.alphaConj (P.perm i) : R) * X) := by
          rw [Equiv.prod_comp P.perm (fun i ↦ (1 - C (P.alphaConj i : R) * X))]
    _ = ∏ i : Fin n, (1 - C ((P.similitude * (P.alpha i)⁻¹ : Rˣ) : R) * X) := by
          refine Finset.prod_congr rfl ?_
          intro i _hi
          rw [P.alphaConj_perm_eq_similitude_mul_inv i]

/-- Named Euler-factor formulation of `prod_euler_alphaConj_eq`. -/
theorem eulerFactorConj_eq_prod_similitude_mul_inv (P : PolarizedSatakePair R n) :
    P.eulerFactorConj =
      ∏ i : Fin n, (1 - C ((P.similitude * (P.alpha i)⁻¹ : Rˣ) : R) * X) :=
  P.prod_euler_alphaConj_eq

/-- **Cleared Reversed Euler Polynomial Functional Equation**: multiplying `eulerFactorConj` by
`C (P.det : R)` clears all inverse Satake parameters, yielding
`∏ i : Fin n, (C (P.alpha i : R) - C (P.similitude : R) * X)`. -/
theorem C_det_mul_eulerFactorConj (P : PolarizedSatakePair R n) :
    C (P.det : R) * P.eulerFactorConj =
      ∏ i : Fin n, (C (P.alpha i : R) - C (P.similitude : R) * X) := by
  have hdet : C (P.det : R) = ∏ i : Fin n, (C (P.alpha i : R) : Polynomial R) := by
    rw [det, val_prod_units, map_prod]
  rw [hdet, P.eulerFactorConj_eq_prod_similitude_mul_inv, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl ?_
  intro i _hi
  have hinv : (P.alpha i : R) * (((P.alpha i)⁻¹ : Rˣ) : R) = 1 := Units.mul_inv (P.alpha i)
  calc
    C (P.alpha i : R) * (1 - C ((P.similitude * (P.alpha i)⁻¹ : Rˣ) : R) * X)
        = C (P.alpha i : R) -
            C ((P.alpha i : R) * ((P.similitude : R) * (((P.alpha i)⁻¹ : Rˣ) : R))) * X := by
          rw [mul_sub, mul_one, ← mul_assoc, ← C_mul, Units.val_mul]
    _ = C (P.alpha i : R) -
            C ((P.similitude : R) * ((P.alpha i : R) * (((P.alpha i)⁻¹ : Rˣ) : R))) * X := by
          rw [mul_left_comm]
    _ = C (P.alpha i : R) - C (P.similitude : R) * X := by
          rw [hinv, mul_one]

/-- Substituting `C (similitude⁻¹) * X` into `eulerFactorConj` recovers the contragredient
split-place Euler polynomial `P.contragredient.eulerFactor`. -/
theorem eulerFactorConj_comp_similitude_inv_mul_X (P : PolarizedSatakePair R n) :
    P.eulerFactorConj.comp (C ((P.similitude⁻¹ : Rˣ) : R) * X) =
      P.contragredient.eulerFactor := by
  rw [P.eulerFactorConj_eq_prod_similitude_mul_inv, prod_comp]
  unfold eulerFactor
  refine Finset.prod_congr rfl ?_
  intro i _hi
  have hsim : (P.similitude : R) * ((P.similitude⁻¹ : Rˣ) : R) = 1 := Units.mul_inv P.similitude
  rw [sub_comp, one_comp, mul_comp, C_comp, X_comp]
  rw [← mul_assoc, ← C_mul, Units.val_mul, contragredient_alpha]
  have hsimp :
      (P.similitude : R) * (((P.alpha i)⁻¹ : Rˣ) : R) * ((P.similitude⁻¹ : Rˣ) : R) =
        (((P.alpha i)⁻¹ : Rˣ) : R) := by
    calc
      (P.similitude : R) * (((P.alpha i)⁻¹ : Rˣ) : R) * ((P.similitude⁻¹ : Rˣ) : R)
          = ((P.similitude : R) * ((P.similitude⁻¹ : Rˣ) : R)) *
              (((P.alpha i)⁻¹ : Rˣ) : R) := by
            ring
      _ = (((P.alpha i)⁻¹ : Rˣ) : R) := by rw [hsim, one_mul]
  rw [hsimp]

end PolarizedSatakePair

end SplitPolarizedPair

/-! ### Inert-Place Quadratic Unramified Base Change -/

section InertQuadraticBaseChange

variable {R : Type*} [CommRing R] {n : ℕ}

/-- Predicate stating that `ε : Fin n → R` consists of involutive quadratic base-change signs
satisfying `ε i ^ 2 = 1` for every `i : Fin n`. -/
def IsInvolutiveSign (ε : Fin n → R) : Prop := ∀ i : Fin n, ε i ^ 2 = 1

@[scoped simp] theorem isInvolutiveSign_iff {ε : Fin n → R} :
    IsInvolutiveSign ε ↔ ∀ i : Fin n, ε i ^ 2 = 1 := Iff.rfl

/-- Constant `+1` tuple satisfies `IsInvolutiveSign`. -/
theorem isInvolutiveSign_one : IsInvolutiveSign (fun _i : Fin n ↦ (1 : R)) :=
  fun _i ↦ one_pow 2

/-- Constant `-1` tuple satisfies `IsInvolutiveSign`. -/
theorem isInvolutiveSign_neg_one : IsInvolutiveSign (fun _i : Fin n ↦ (-1 : R)) := by
  intro _i
  ring

/-- Pointwise negation preserves `IsInvolutiveSign`. -/
theorem IsInvolutiveSign.neg {ε : Fin n → R} (hε : IsInvolutiveSign ε) :
    IsInvolutiveSign (fun i ↦ -ε i) := by
  intro i
  rw [neg_sq]
  exact hε i

/-- Pointwise multiplication of two involutive sign tuples preserves `IsInvolutiveSign`. -/
theorem IsInvolutiveSign.mul {ε₁ ε₂ : Fin n → R} (h₁ : IsInvolutiveSign ε₁)
    (h₂ : IsInvolutiveSign ε₂) : IsInvolutiveSign (fun i ↦ ε₁ i * ε₂ i) := by
  intro i
  rw [mul_pow, h₁ i, h₂ i, one_mul]

/-- Reciprocal degree-`2n` inert-place base-changed Euler factor
`∏ i : Fin n, (1 - C (α i ^ 2) * X ^ 2)` over `R`. -/
noncomputable def inertQuadraticEulerFactor (α : Fin n → R) : Polynomial R :=
  ∏ i : Fin n, (1 - C (α i ^ 2) * X ^ 2)

/-- Signed quadratic base-change power sum `∑ i : Fin n, (α i ^ j + (-α i) ^ j)` of degree `j`. -/
def inertQuadraticPowerSum (α : Fin n → R) (j : ℕ) : R :=
  ∑ i : Fin n, (α i ^ j + (-α i) ^ j)

/-- **Inert Single-Factor Euler Identity**: multiplying opposite-sign linear reciprocal factors
`(1 - C a * X)` and `(1 + C a * X)` yields `1 - C (a ^ 2) * X ^ 2`. -/
theorem inert_linear_euler_mul (a : R) :
    (1 - C a * X) * (1 + C a * X) = 1 - C (a ^ 2) * X ^ 2 := by
  calc
    (1 - C a * X) * (1 + C a * X)
        = 1 - (C a * X) ^ 2 := by ring
    _ = 1 - C a ^ 2 * X ^ 2 := by rw [mul_pow]
    _ = 1 - C (a ^ 2) * X ^ 2 := by rw [← map_pow]

/-- Monic Frobenius linear-pair identity `(X - C a) * (X + C a) = X ^ 2 - C (a ^ 2)`. -/
theorem inert_monic_linear_mul (a : R) :
    (X - C a) * (X + C a) = X ^ 2 - C (a ^ 2) := by
  calc
    (X - C a) * (X + C a)
        = X ^ 2 - C a ^ 2 := by ring
    _ = X ^ 2 - C (a ^ 2) := by rw [← map_pow]

/-- **Inert Quadratic Product Euler Factorization**: for any `α : Fin n → R`, the product of
paired linear Euler factors `(1 - C (α i) * X) * (1 + C (α i) * X)` equals
`∏ i : Fin n, (1 - C (α i ^ 2) * X ^ 2)`. -/
theorem prod_inert_euler_factorization (α : Fin n → R) :
    ∏ i : Fin n, ((1 - C (α i) * X) * (1 + C (α i) * X)) =
      ∏ i : Fin n, (1 - C (α i ^ 2) * X ^ 2) := by
  refine Finset.prod_congr rfl ?_
  intro i _hi
  exact inert_linear_euler_mul (α i)

/-- Product of the untwisted and quadratic-character-twisted local Euler factors equals
`inertQuadraticEulerFactor α`. -/
theorem mul_prod_inert_euler_eq_inertQuadraticEulerFactor (α : Fin n → R) :
    (∏ i : Fin n, (1 - C (α i) * X)) * (∏ i : Fin n, (1 + C (α i) * X)) =
      inertQuadraticEulerFactor α := by
  rw [← Finset.prod_mul_distrib]
  exact prod_inert_euler_factorization α

/-- Monic Frobenius polynomial factorization at an inert quadratic place. -/
theorem prod_inert_monic_charPoly (α : Fin n → R) :
    ∏ i : Fin n, ((X - C (α i)) * (X + C (α i))) =
      ∏ i : Fin n, (X ^ 2 - C (α i ^ 2)) := by
  refine Finset.prod_congr rfl ?_
  intro i _hi
  exact inert_monic_linear_mul (α i)

/-- Evaluating the base-changed degree-`n` Euler factor `∏ i, (1 - C (α i ^ 2) * Y)` at `Y = X ^ 2`
yields `inertQuadraticEulerFactor α`, reflecting the residue-degree doubling `q_w = q_v ^ 2`. -/
theorem prod_sq_euler_comp_X_sq (α : Fin n → R) :
    (∏ i : Fin n, (1 - C (α i ^ 2) * X)).comp (X ^ 2) = inertQuadraticEulerFactor α := by
  rw [prod_comp]
  unfold inertQuadraticEulerFactor
  refine Finset.prod_congr rfl ?_
  intro i _hi
  rw [sub_comp, one_comp, mul_comp, C_comp, X_comp]

/-- **Invariance under Involutive Signs**: twisting `α` pointwise by `ε : Fin n → R` with
`IsInvolutiveSign ε` (`ε i ^ 2 = 1`) leaves the quadratic product Euler factor unchanged. -/
theorem prod_inert_euler_of_involutive_sign {ε : Fin n → R} (hε : IsInvolutiveSign ε)
    (α : Fin n → R) :
    ∏ i : Fin n, ((1 - C (ε i * α i) * X) * (1 + C (ε i * α i) * X)) =
      ∏ i : Fin n, (1 - C (α i ^ 2) * X ^ 2) := by
  rw [prod_inert_euler_factorization]
  refine Finset.prod_congr rfl ?_
  intro i _hi
  rw [mul_pow, hε i, one_mul]

/-- **Vanishing of Odd Inert Power Sums**: for any odd exponent `j`, the signed quadratic
base-change power sum `∑ i : Fin n, (α i ^ j + (-α i) ^ j)` vanishes identically. -/
theorem sum_inert_pair_pow_of_odd (α : Fin n → R) {j : ℕ} (hj : Odd j) :
    ∑ i : Fin n, (α i ^ j + (-α i) ^ j) = 0 := by
  calc
    ∑ i : Fin n, (α i ^ j + (-α i) ^ j)
        = ∑ i : Fin n, (α i ^ j + -(α i ^ j)) := by
          refine Finset.sum_congr rfl ?_
          intro i _hi
          rw [hj.neg_pow]
    _ = ∑ _i : Fin n, (0 : R) := by
          refine Finset.sum_congr rfl ?_
          intro i _hi
          exact add_neg_cancel (α i ^ j)
    _ = 0 := Finset.sum_const_zero

/-- Named formulation of odd inert power-sum vanishing on `inertQuadraticPowerSum`. -/
theorem inertQuadraticPowerSum_of_odd (α : Fin n → R) {j : ℕ} (hj : Odd j) :
    inertQuadraticPowerSum α j = 0 :=
  sum_inert_pair_pow_of_odd α hj

/-- **Doubling of Even Inert Power Sums**: at any even exponent `j = 2 * k`, the signed quadratic
power sum equals `2 * ∑ i : Fin n, α i ^ (2 * k)`. -/
theorem sum_inert_pair_pow_two_mul (α : Fin n → R) (k : ℕ) :
    ∑ i : Fin n, (α i ^ (2 * k) + (-α i) ^ (2 * k)) =
      2 * ∑ i : Fin n, α i ^ (2 * k) := by
  have heven : Even (2 * k) := even_two_mul k
  calc
    ∑ i : Fin n, (α i ^ (2 * k) + (-α i) ^ (2 * k))
        = ∑ i : Fin n, (α i ^ (2 * k) + α i ^ (2 * k)) := by
          refine Finset.sum_congr rfl ?_
          intro i _hi
          rw [heven.neg_pow]
    _ = ∑ i : Fin n, 2 * α i ^ (2 * k) := by
          refine Finset.sum_congr rfl ?_
          intro i _hi
          rw [← two_mul]
    _ = 2 * ∑ i : Fin n, α i ^ (2 * k) := by
          rw [← Finset.mul_sum]

/-- **Base-Changed Squared Even Power Sum**: at `j = 2 * k`, the signed quadratic power sum equals
twice the degree-`k` power sum of the squared base-change parameters `α i ^ 2`. -/
theorem sum_inert_pair_pow_even_sq (α : Fin n → R) (k : ℕ) :
    ∑ i : Fin n, (α i ^ (2 * k) + (-α i) ^ (2 * k)) =
      2 * ∑ i : Fin n, (α i ^ 2) ^ k := by
  rw [sum_inert_pair_pow_two_mul]
  congr 1
  refine Finset.sum_congr rfl ?_
  intro i _hi
  rw [pow_mul]

/-- Named formulation of even power-sum doubling on `inertQuadraticPowerSum`. -/
theorem inertQuadraticPowerSum_two_mul (α : Fin n → R) (k : ℕ) :
    inertQuadraticPowerSum α (2 * k) = 2 * ∑ i : Fin n, (α i ^ 2) ^ k :=
  sum_inert_pair_pow_even_sq α k

/-- Even power sums of sign-twisted parameters `ε i * α i` (`ε i ^ 2 = 1`) depend only on the
squared base-changed parameters `α i ^ 2`. -/
theorem sum_signed_even_pow_eq {ε : Fin n → R} (hε : IsInvolutiveSign ε) (α : Fin n → R)
    (k : ℕ) :
    ∑ i : Fin n, (ε i * α i) ^ (2 * k) = ∑ i : Fin n, (α i ^ 2) ^ k := by
  refine Finset.sum_congr rfl ?_
  intro i _hi
  rw [pow_mul, mul_pow, hε i, one_mul]

/-- Given unit parameters `α : Fin n → Rˣ` satisfying `α (σ i) * α i = c` and involutive unit signs
`ε : Fin n → Rˣ` with `ε i ^ 2 = 1`, the squared base-changed parameters `(ε i * α i) ^ 2`
assemble into a self-dual `PolarizedSatakePair R n` with multiplier `c ^ 2`. -/
def inertSquaredPolarizedPair (α ε : Fin n → Rˣ) (c : Rˣ) (σ : Equiv.Perm (Fin n))
    (hpol : ∀ i : Fin n, α (σ i) * α i = c) (hε : ∀ i : Fin n, ε i ^ 2 = 1) :
    PolarizedSatakePair R n where
  alpha i := (ε i * α i) ^ 2
  alphaConj i := (ε i * α i) ^ 2
  similitude := c ^ 2
  perm := σ
  polarized_eq i := by
    have hsq1 : (ε (σ i) * α (σ i)) ^ 2 = α (σ i) ^ 2 := by
      rw [mul_pow, hε (σ i), one_mul]
    have hsq2 : (ε i * α i) ^ 2 = α i ^ 2 := by
      rw [mul_pow, hε i, one_mul]
    rw [hsq1, hsq2, ← mul_pow, hpol i]

@[scoped simp] theorem inertSquaredPolarizedPair_alpha (α ε : Fin n → Rˣ) (c : Rˣ)
    (σ : Equiv.Perm (Fin n)) (hpol : ∀ i : Fin n, α (σ i) * α i = c)
    (hε : ∀ i : Fin n, ε i ^ 2 = 1) (i : Fin n) :
    (inertSquaredPolarizedPair α ε c σ hpol hε).alpha i = α i ^ 2 := by
  simp only [inertSquaredPolarizedPair, mul_pow, hε i, one_mul]

@[scoped simp] theorem inertSquaredPolarizedPair_similitude (α ε : Fin n → Rˣ) (c : Rˣ)
    (σ : Equiv.Perm (Fin n)) (hpol : ∀ i : Fin n, α (σ i) * α i = c)
    (hε : ∀ i : Fin n, ε i ^ 2 = 1) :
    (inertSquaredPolarizedPair α ε c σ hpol hε).similitude = c ^ 2 := rfl

end InertQuadraticBaseChange

/-! ### Archimedean Weil Purity and Ramanujan–Hasse Trace Radius on `ℂ` -/

section ArchimedeanWeilPurity

/-- Predicate stating that a complex Satake parameter vector `alpha : Fin n → ℂ` is tempered,
meaning every coordinate lies on the complex unit circle `‖alpha i‖ = 1`. -/
def IsTempered {n : ℕ} (alpha : Fin n → ℂ) : Prop := ∀ i : Fin n, ‖alpha i‖ = 1

@[scoped simp] theorem isTempered_iff {n : ℕ} {alpha : Fin n → ℂ} :
    IsTempered alpha ↔ ∀ i : Fin n, ‖alpha i‖ = 1 := Iff.rfl

/-- Every coordinate of a tempered complex Satake vector is nonzero. -/
theorem IsTempered.ne_zero {n : ℕ} {alpha : Fin n → ℂ} (htemp : IsTempered alpha) (i : Fin n) :
    alpha i ≠ 0 := by
  intro hzero
  have hnorm := htemp i
  rw [hzero, norm_zero] at hnorm
  exact zero_ne_one hnorm

/-- Temperedness is preserved under raising every coordinate to any natural power `r : ℕ`. -/
theorem IsTempered.pow {n : ℕ} {alpha : Fin n → ℂ} (htemp : IsTempered alpha) (r : ℕ) :
    IsTempered (fun i ↦ alpha i ^ r) := fun i ↦ by rw [norm_pow, htemp i, one_pow]

/-- Temperedness is preserved under pointwise complex conjugation `star`. -/
theorem IsTempered.star {n : ℕ} {alpha : Fin n → ℂ} (htemp : IsTempered alpha) :
    IsTempered (fun i ↦ Star.star (alpha i)) := fun i ↦ by rw [norm_star, htemp i]

/-- Monic Tate-shifted Frobenius characteristic polynomial
`∏ i : Fin n, (X - C ((qHalf : ℂ) * alpha i))` over `ℂ`. -/
noncomputable def frobeniusCharPoly {n : ℕ} (qHalf : ℝ) (alpha : Fin n → ℂ) : Polynomial ℂ :=
  ∏ i : Fin n, (X - C ((qHalf : ℂ) * alpha i))

/-- Degree-`j` Tate-shifted Frobenius trace `∑ i : Fin n, ((qHalf : ℂ) * alpha i) ^ j`. -/
def frobeniusTrace {n : ℕ} (qHalf : ℝ) (alpha : Fin n → ℂ) (j : ℕ) : ℂ :=
  ∑ i : Fin n, ((qHalf : ℂ) * alpha i) ^ j

/-- Characterizes roots of `∏ i, (X - C ((qHalf : ℂ) * alpha i))` as `(qHalf : ℂ) * alpha i`. -/
theorem isRoot_prod_X_sub_C_frobenius_iff {n : ℕ} (qHalf : ℝ) (alpha : Fin n → ℂ) (z : ℂ) :
    (∏ i : Fin n, (X - C ((qHalf : ℂ) * alpha i))).IsRoot z ↔
      ∃ i : Fin n, z = (qHalf : ℂ) * alpha i := by
  rw [IsRoot.def, eval_prod, Finset.prod_eq_zero_iff]
  refine ⟨fun ⟨i, _hi, hzi⟩ ↦ ⟨i, ?_⟩, fun ⟨i, hzi⟩ ↦ ⟨i, Finset.mem_univ i, ?_⟩⟩
  · rwa [eval_sub, eval_X, eval_C, sub_eq_zero] at hzi
  · rw [hzi, eval_sub, eval_X, eval_C, sub_self]

/-- Root characterization for `frobeniusCharPoly qHalf alpha`. -/
theorem isRoot_frobeniusCharPoly_iff {n : ℕ} (qHalf : ℝ) (alpha : Fin n → ℂ) (z : ℂ) :
    (frobeniusCharPoly qHalf alpha).IsRoot z ↔ ∃ i : Fin n, z = (qHalf : ℂ) * alpha i :=
  isRoot_prod_X_sub_C_frobenius_iff qHalf alpha z

/-- **Weil Purity of Frobenius Roots**: if `0 ≤ qHalf` and `∀ i, ‖alpha i‖ = 1`, then every root
`z : ℂ` of `∏ i : Fin n, (X - C ((qHalf : ℂ) * alpha i))` has complex norm `‖z‖ = qHalf`. -/
theorem weil_purity_norm_eq {n : ℕ} {qHalf : ℝ} (hq : 0 ≤ qHalf) {alpha : Fin n → ℂ}
    (htemp : ∀ i : Fin n, ‖alpha i‖ = 1) {z : ℂ}
    (hz : (∏ i : Fin n, (X - C ((qHalf : ℂ) * alpha i))).IsRoot z) :
    ‖z‖ = qHalf := by
  obtain ⟨i, rfl⟩ := (isRoot_prod_X_sub_C_frobenius_iff qHalf alpha z).mp hz
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hq, htemp i, mul_one]

/-- Squared-norm formulation of Weil purity: every root `z : ℂ` of
`∏ i : Fin n, (X - C ((qHalf : ℂ) * alpha i))` satisfies `‖z‖ ^ 2 = qHalf ^ 2` when
`0 ≤ qHalf` and `∀ i, ‖alpha i‖ = 1`. -/
theorem weil_purity_norm_sq_eq {n : ℕ} {qHalf : ℝ} (hq : 0 ≤ qHalf) {alpha : Fin n → ℂ}
    (htemp : ∀ i : Fin n, ‖alpha i‖ = 1) {z : ℂ}
    (hz : (∏ i : Fin n, (X - C ((qHalf : ℂ) * alpha i))).IsRoot z) :
    ‖z‖ ^ 2 = qHalf ^ 2 := by
  rw [weil_purity_norm_eq hq htemp hz]

/-- Strictly positive half-weight specialization (`0 < qHalf`) of Weil purity. -/
theorem weil_purity_of_pos {n : ℕ} {qHalf : ℝ} (hq : 0 < qHalf) {alpha : Fin n → ℂ}
    (htemp : IsTempered alpha) {z : ℂ} (hz : (frobeniusCharPoly qHalf alpha).IsRoot z) :
    ‖z‖ = qHalf ∧ ‖z‖ ^ 2 = qHalf ^ 2 := by
  have hnorm : ‖z‖ = qHalf := weil_purity_norm_eq (le_of_lt hq) htemp hz
  exact ⟨hnorm, by rw [hnorm]⟩

/-- **Exact Equivalence of Weil Purity and Temperedness**: for `0 < qHalf`, every complex root of
`frobeniusCharPoly qHalf alpha` has norm `qHalf` if and only if `alpha` is tempered. -/
theorem weil_purity_iff_isTempered {n : ℕ} {qHalf : ℝ} (hq : 0 < qHalf) (alpha : Fin n → ℂ) :
    (∀ z : ℂ, (frobeniusCharPoly qHalf alpha).IsRoot z → ‖z‖ = qHalf) ↔ IsTempered alpha := by
  constructor
  · intro hroot i
    have hisRoot : (frobeniusCharPoly qHalf alpha).IsRoot ((qHalf : ℂ) * alpha i) :=
      (isRoot_frobeniusCharPoly_iff qHalf alpha ((qHalf : ℂ) * alpha i)).mpr ⟨i, rfl⟩
    have hnorm := hroot ((qHalf : ℂ) * alpha i) hisRoot
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hq] at hnorm
    exact mul_left_cancel₀ (ne_of_gt hq) (hnorm.trans (mul_one qHalf).symm)
  · intro htemp z hz
    exact weil_purity_norm_eq (le_of_lt hq) htemp hz

/-- **Ramanujan–Hasse Trace Bound**: for `0 ≤ qHalf`, tempered parameters `∀ i, ‖alpha i‖ = 1`,
and every exponent `j : ℕ`, the degree-`j` Frobenius trace has norm at most `n * qHalf ^ j`. -/
theorem ramanujan_hasse_trace_bound {n : ℕ} {qHalf : ℝ} (hq : 0 ≤ qHalf) {alpha : Fin n → ℂ}
    (htemp : ∀ i : Fin n, ‖alpha i‖ = 1) (j : ℕ) :
    ‖∑ i : Fin n, ((qHalf : ℂ) * alpha i) ^ j‖ ≤ (n : ℝ) * qHalf ^ j := by
  calc
    ‖∑ i : Fin n, ((qHalf : ℂ) * alpha i) ^ j‖
        ≤ ∑ i : Fin n, ‖((qHalf : ℂ) * alpha i) ^ j‖ := norm_sum_le Finset.univ _
    _ = ∑ _i : Fin n, qHalf ^ j := by
          refine Finset.sum_congr rfl ?_
          intro i _hi
          rw [norm_pow, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hq,
            htemp i, mul_one]
    _ = (n : ℝ) * qHalf ^ j := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- Named formulation of the Ramanujan–Hasse trace bound on `frobeniusTrace` for `0 < qHalf`. -/
theorem norm_frobeniusTrace_le {n : ℕ} {qHalf : ℝ} (hq : 0 < qHalf) {alpha : Fin n → ℂ}
    (htemp : IsTempered alpha) (j : ℕ) :
    ‖frobeniusTrace qHalf alpha j‖ ≤ (n : ℝ) * qHalf ^ j :=
  ramanujan_hasse_trace_bound (le_of_lt hq) htemp j

/-- **Sharpness of the Ramanujan–Hasse Bound on Constant Unit-Circle Vectors**: when `alpha` is
constant with value `u` on the unit circle (`‖u‖ = 1`) and `0 ≤ qHalf`, equality holds in the
Ramanujan–Hasse trace bound for every `j : ℕ`. -/
theorem ramanujan_hasse_trace_eq_of_const {n : ℕ} {qHalf : ℝ} (hq : 0 ≤ qHalf)
    {alpha : Fin n → ℂ} {u : ℂ} (hu : ‖u‖ = 1) (hconst : ∀ i : Fin n, alpha i = u) (j : ℕ) :
    ‖∑ i : Fin n, ((qHalf : ℂ) * alpha i) ^ j‖ = (n : ℝ) * qHalf ^ j := by
  have hsum :
      (∑ i : Fin n, ((qHalf : ℂ) * alpha i) ^ j) = (n : ℂ) * ((qHalf : ℂ) * u) ^ j := by
    calc
      ∑ i : Fin n, ((qHalf : ℂ) * alpha i) ^ j
          = ∑ _i : Fin n, ((qHalf : ℂ) * u) ^ j := by
            refine Finset.sum_congr rfl ?_
            intro i _hi
            rw [hconst i]
      _ = (n : ℂ) * ((qHalf : ℂ) * u) ^ j := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [hsum, norm_mul, Complex.norm_natCast, norm_pow, norm_mul, Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg hq, hu, mul_one]

/-- Degree-`1` constant-vector equality in the Ramanujan–Hasse trace bound:
`‖∑ i : Fin n, ((qHalf : ℂ) * alpha i) ^ 1‖ = (n : ℝ) * qHalf ^ 1`. -/
theorem ramanujan_hasse_trace_eq_one_of_const {n : ℕ} {qHalf : ℝ} (hq : 0 ≤ qHalf)
    {alpha : Fin n → ℂ} {u : ℂ} (hu : ‖u‖ = 1) (hconst : ∀ i : Fin n, alpha i = u) :
    ‖∑ i : Fin n, ((qHalf : ℂ) * alpha i) ^ 1‖ = (n : ℝ) * qHalf ^ 1 :=
  ramanujan_hasse_trace_eq_of_const hq hu hconst 1

/-- **Complex-Conjugation Self-Duality of Tate-Shifted Frobenius Roots**: for any `qHalf : ℝ` and
tempered `alpha : Fin n → ℂ` (`‖alpha i‖ = 1`), multiplying `(qHalf : ℂ) * alpha i` by its
complex conjugate `star ((qHalf : ℂ) * alpha i)` yields `(qHalf : ℂ) ^ 2`. -/
theorem mul_star_frobenius_root_eq_sq {n : ℕ} (qHalf : ℝ) {alpha : Fin n → ℂ}
    (htemp : ∀ i : Fin n, ‖alpha i‖ = 1) (i : Fin n) :
    ((qHalf : ℂ) * alpha i) * star ((qHalf : ℂ) * alpha i) = (qHalf : ℂ) ^ 2 := by
  have hunit : alpha i * star (alpha i) = 1 := by
    rw [Complex.star_def, Complex.mul_conj', htemp i]
    norm_num
  have hreal : star (qHalf : ℂ) = (qHalf : ℂ) := by
    rw [Complex.star_def, Complex.conj_ofReal]
  calc
    ((qHalf : ℂ) * alpha i) * star ((qHalf : ℂ) * alpha i)
        = ((qHalf : ℂ) * alpha i) * (star (alpha i) * (qHalf : ℂ)) := by
          rw [star_mul, hreal]
    _ = (qHalf : ℂ) ^ 2 * (alpha i * star (alpha i)) := by ring
    _ = (qHalf : ℂ) ^ 2 := by rw [hunit, mul_one]

/-- Commuted complex-conjugation self-duality
`star (qHalf * alpha i) * (qHalf * alpha i) = qHalf ^ 2`. -/
theorem star_mul_frobenius_root_eq_sq {n : ℕ} (qHalf : ℝ) {alpha : Fin n → ℂ}
    (htemp : ∀ i : Fin n, ‖alpha i‖ = 1) (i : Fin n) :
    star ((qHalf : ℂ) * alpha i) * ((qHalf : ℂ) * alpha i) = (qHalf : ℂ) ^ 2 := by
  rw [mul_comm]
  exact mul_star_frobenius_root_eq_sq qHalf htemp i

/-- **Canonical Complex Polarized Satake Pair of a Weil-Pure Tuple**: for `0 < qHalf` and
tempered `alpha : Fin n → ℂ`, the Tate-shifted eigenvalues `(qHalf : ℂ) * alpha i` and their
complex conjugates `star ((qHalf : ℂ) * alpha i)` assemble into a `PolarizedSatakePair ℂ n`
with similitude multiplier `(qHalf : ℂ) ^ 2` and trivial Weyl permutation. -/
noncomputable def weilPurePolarizedPair {n : ℕ} {qHalf : ℝ} (hq : 0 < qHalf)
    {alpha : Fin n → ℂ} (htemp : ∀ i : Fin n, ‖alpha i‖ = 1) :
    PolarizedSatakePair ℂ n where
  alpha i :=
    Units.mk0 ((qHalf : ℂ) * alpha i)
      (mul_ne_zero (Complex.ofReal_ne_zero.mpr (ne_of_gt hq)) (IsTempered.ne_zero htemp i))
  alphaConj i :=
    Units.mk0 (star ((qHalf : ℂ) * alpha i))
      (star_ne_zero.mpr
        (mul_ne_zero (Complex.ofReal_ne_zero.mpr (ne_of_gt hq)) (IsTempered.ne_zero htemp i)))
  similitude :=
    Units.mk0 ((qHalf : ℂ) ^ 2)
      (pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr (ne_of_gt hq)))
  perm := Equiv.refl (Fin n)
  polarized_eq i := by
    apply Units.ext
    simp only [Equiv.refl_apply, Units.val_mul, Units.val_mk0]
    exact star_mul_frobenius_root_eq_sq qHalf htemp i

@[scoped simp] theorem val_weilPurePolarizedPair_alpha {n : ℕ} {qHalf : ℝ} (hq : 0 < qHalf)
    {alpha : Fin n → ℂ} (htemp : ∀ i : Fin n, ‖alpha i‖ = 1) (i : Fin n) :
    ((weilPurePolarizedPair hq htemp).alpha i : ℂ) = (qHalf : ℂ) * alpha i := by
  simp [weilPurePolarizedPair]

@[scoped simp] theorem val_weilPurePolarizedPair_alphaConj {n : ℕ} {qHalf : ℝ} (hq : 0 < qHalf)
    {alpha : Fin n → ℂ} (htemp : ∀ i : Fin n, ‖alpha i‖ = 1) (i : Fin n) :
    ((weilPurePolarizedPair hq htemp).alphaConj i : ℂ) = star ((qHalf : ℂ) * alpha i) := by
  simp [weilPurePolarizedPair]

@[scoped simp] theorem val_weilPurePolarizedPair_similitude {n : ℕ} {qHalf : ℝ} (hq : 0 < qHalf)
    {alpha : Fin n → ℂ} (htemp : ∀ i : Fin n, ‖alpha i‖ = 1) :
    ((weilPurePolarizedPair hq htemp).similitude : ℂ) = (qHalf : ℂ) ^ 2 := by
  simp [weilPurePolarizedPair]

@[scoped simp] theorem weilPurePolarizedPair_perm {n : ℕ} {qHalf : ℝ} (hq : 0 < qHalf)
    {alpha : Fin n → ℂ} (htemp : ∀ i : Fin n, ‖alpha i‖ = 1) :
    (weilPurePolarizedPair hq htemp).perm = Equiv.refl (Fin n) := rfl

/-- Specializing the Taylor–Shin determinant multiplier law to `weilPurePolarizedPair` gives the
norm-square determinant identity
`(∏ i, (qHalf * alpha i)) * star (∏ i, (qHalf * alpha i)) = (qHalf : ℂ) ^ (2 * n)`. -/
theorem prod_frobenius_mul_star_prod {n : ℕ} {qHalf : ℝ} (hq : 0 < qHalf)
    {alpha : Fin n → ℂ} (htemp : ∀ i : Fin n, ‖alpha i‖ = 1) :
    (∏ i : Fin n, ((qHalf : ℂ) * alpha i)) *
        star (∏ i : Fin n, ((qHalf : ℂ) * alpha i)) =
      (qHalf : ℂ) ^ (2 * n) := by
  have hdet := (weilPurePolarizedPair hq htemp).val_prod_alpha_mul_prod_alphaConj
  simp only [val_weilPurePolarizedPair_alpha, val_weilPurePolarizedPair_alphaConj,
    val_weilPurePolarizedPair_similitude] at hdet
  have hstar :
      star (∏ i : Fin n, ((qHalf : ℂ) * alpha i)) =
        ∏ i : Fin n, star ((qHalf : ℂ) * alpha i) := by
    simp only [Complex.star_def, map_prod]
  rw [hstar, hdet, ← pow_mul]

end ArchimedeanWeilPurity

/-! ### Concrete `0`-Axiom Ground Producers and Arthur / Saito–Kurokawa Counterexample -/

section ConcreteProducersAndSharpness

/-- **Ground Producer 1**: Split `GL_2` / `U(2)` polarized Satake pair over `ℚ` with
`alpha = ![2, 3]`, `alphaConj = ![3, 2]`, similitude multiplier `6`, and trivial Weyl
permutation `1`. -/
def splitGL2PairRat : PolarizedSatakePair ℚ 2 where
  alpha := ![Units.mk0 (2 : ℚ) (by norm_num), Units.mk0 (3 : ℚ) (by norm_num)]
  alphaConj := ![Units.mk0 (3 : ℚ) (by norm_num), Units.mk0 (2 : ℚ) (by norm_num)]
  similitude := Units.mk0 (6 : ℚ) (by norm_num)
  perm := 1
  polarized_eq := by
    refine Fin.forall_fin_two.mpr ⟨?_, ?_⟩
    · apply Units.ext
      norm_num
    · apply Units.ext
      norm_num

/-- Concrete verification of the determinant multiplier, degree-`1` and degree-`2` power sums, and
reciprocal Euler polynomial for `splitGL2PairRat`. -/
theorem splitGL2PairRat_invariants :
    (splitGL2PairRat.det : ℚ) = 6 ∧
      (splitGL2PairRat.detConj : ℚ) = 6 ∧
      splitGL2PairRat.powerSum 1 = 5 ∧
      splitGL2PairRat.powerSum 2 = 13 ∧
      splitGL2PairRat.eulerFactor = 1 - C (5 : ℚ) * X + C (6 : ℚ) * X ^ 2 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp only [PolarizedSatakePair.det, Fin.prod_univ_two, splitGL2PairRat, Units.val_mul,
      Matrix.cons_val_zero, Matrix.cons_val_one, Units.val_mk0]
    norm_num
  · simp only [PolarizedSatakePair.detConj, Fin.prod_univ_two, splitGL2PairRat, Units.val_mul,
      Matrix.cons_val_zero, Matrix.cons_val_one, Units.val_mk0]
    norm_num
  · simp only [PolarizedSatakePair.powerSum, Fin.sum_univ_two, splitGL2PairRat,
      Matrix.cons_val_zero, Matrix.cons_val_one, Units.val_mk0]
    norm_num
  · simp only [PolarizedSatakePair.powerSum, Fin.sum_univ_two, splitGL2PairRat,
      Matrix.cons_val_zero, Matrix.cons_val_one, Units.val_mk0]
    norm_num
  · simp only [PolarizedSatakePair.eulerFactor, Fin.prod_univ_two, splitGL2PairRat,
      Matrix.cons_val_zero, Matrix.cons_val_one, Units.val_mk0, map_ofNat]
    ring

/-- Split `U(3)` self-dual polarized Satake pair over `ℚ` with `alpha = alphaConj = ![2, -1, 1/2]`,
`similitude = 1`, and nontrivial Weyl transposition `Equiv.swap 0 2`. -/
def splitU3WeylSwapPairRat : PolarizedSatakePair ℚ 3 where
  alpha := ![Units.mk0 (2 : ℚ) (by norm_num), Units.mk0 (-1 : ℚ) (by norm_num),
    Units.mk0 (1 / 2 : ℚ) (by norm_num)]
  alphaConj := ![Units.mk0 (2 : ℚ) (by norm_num), Units.mk0 (-1 : ℚ) (by norm_num),
    Units.mk0 (1 / 2 : ℚ) (by norm_num)]
  similitude := 1
  perm := Equiv.swap (0 : Fin 3) (2 : Fin 3)
  polarized_eq := by
    refine Fin.forall_fin_succ.mpr ⟨?_, Fin.forall_fin_two.mpr ⟨?_, ?_⟩⟩
    · apply Units.ext
      have hswap0 : Equiv.swap (0 : Fin 3) (2 : Fin 3) 0 = 2 := Equiv.swap_apply_left 0 2
      rw [hswap0]
      norm_num
    · apply Units.ext
      have hs0 : Fin.succ (0 : Fin 2) = (1 : Fin 3) := rfl
      have h10 : (1 : Fin 3) ≠ 0 := by decide
      have h12 : (1 : Fin 3) ≠ 2 := by decide
      have hswap1 : Equiv.swap (0 : Fin 3) (2 : Fin 3) 1 = 1 :=
        Equiv.swap_apply_of_ne_of_ne h10 h12
      rw [hs0, hswap1]
      norm_num
    · apply Units.ext
      have hs1 : Fin.succ (1 : Fin 2) = (2 : Fin 3) := rfl
      have hswap2 : Equiv.swap (0 : Fin 3) (2 : Fin 3) 2 = 0 := Equiv.swap_apply_right 0 2
      rw [hs1, hswap2]
      norm_num

/-- `splitU3WeylSwapPairRat` has nontrivial Weyl permutation `Equiv.swap 0 2 ≠ 1` and cannot be
self-paired by the identity permutation (`alpha 0 * alpha 0 = 4 ≠ 1`), witnessing that the Weyl
permutation field in `PolarizedSatakePair` is mathematically essential. -/
theorem splitU3WeylSwapPairRat_nontrivial_weyl :
    splitU3WeylSwapPairRat.perm ≠ 1 ∧
      splitU3WeylSwapPairRat.alpha 0 * splitU3WeylSwapPairRat.alpha 0 ≠ 1 ∧
      (splitU3WeylSwapPairRat.det : ℚ) = -1 := by
  refine ⟨?_, ?_, ?_⟩
  · intro hperm
    have h0 : splitU3WeylSwapPairRat.perm 0 = (1 : Equiv.Perm (Fin 3)) 0 :=
      congrFun (congrArg DFunLike.coe hperm) 0
    have hswap0 : splitU3WeylSwapPairRat.perm 0 = 2 := Equiv.swap_apply_left 0 2
    rw [hswap0, Equiv.Perm.one_apply] at h0
    exact (by decide : (2 : Fin 3) ≠ 0) h0
  · intro hmul
    have hval := congrArg (Units.val : ℚˣ → ℚ) hmul
    simp only [splitU3WeylSwapPairRat, Units.val_mul, Matrix.cons_val_zero, Units.val_mk0,
      Units.val_one] at hval
    norm_num at hval
  · simp only [PolarizedSatakePair.det, Fin.prod_univ_three, splitU3WeylSwapPairRat,
      Units.val_mul, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, Units.val_mk0]
    norm_num

/-- **Ground Producer 3**: Rank-`3` complex unit-circle Satake vector
`![1, Complex.I, -Complex.I]`. -/
noncomputable def weilPureUnitaryVec : Fin 3 → ℂ :=
  ![1, Complex.I, -Complex.I]

/-- Every coordinate of `weilPureUnitaryVec` has complex norm `1`. -/
theorem isTempered_weilPureUnitaryVec : IsTempered weilPureUnitaryVec :=
  Fin.forall_fin_succ.mpr ⟨by simp [weilPureUnitaryVec],
    Fin.forall_fin_two.mpr ⟨by simp [weilPureUnitaryVec], by simp [weilPureUnitaryVec]⟩⟩

/-- Explicit factorization of the Tate-shifted Frobenius characteristic polynomial of
`weilPureUnitaryVec` at shift `p : ℝ`:
`frobeniusCharPoly p weilPureUnitaryVec = (X - C p) * (X ^ 2 + C (p ^ 2))`. -/
theorem frobeniusCharPoly_weilPureUnitaryVec (p : ℝ) :
    frobeniusCharPoly p weilPureUnitaryVec =
      (X - C (p : ℂ)) * (X ^ 2 + C ((p : ℂ) ^ 2)) := by
  unfold frobeniusCharPoly weilPureUnitaryVec
  rw [Fin.prod_univ_three]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons, mul_one, mul_neg]
  have hI : (C ((p : ℂ) * Complex.I) : Polynomial ℂ) ^ 2 = -C ((p : ℂ) ^ 2) := by
    rw [← map_pow, mul_pow, Complex.I_sq, mul_neg_one, map_neg]
  calc
    (X - C (p : ℂ)) * (X - C ((p : ℂ) * Complex.I)) * (X - C (-((p : ℂ) * Complex.I)))
        = (X - C (p : ℂ)) *
            ((X - C ((p : ℂ) * Complex.I)) * (X + C ((p : ℂ) * Complex.I))) := by
          rw [map_neg, sub_neg_eq_add, mul_assoc]
    _ = (X - C (p : ℂ)) * (X ^ 2 - C ((p : ℂ) * Complex.I) ^ 2) := by
          congr 1
          ring
    _ = (X - C (p : ℂ)) * (X ^ 2 + C ((p : ℂ) ^ 2)) := by
          rw [hI, sub_neg_eq_add]

/-- For every `p > 0`, every complex root `z` of `frobeniusCharPoly p weilPureUnitaryVec` has
Weil-pure norm `‖z‖ = p`, and for every `j : ℕ` the Frobenius trace satisfies
`‖∑ i : Fin 3, ((p : ℂ) * weilPureUnitaryVec i) ^ j‖ ≤ 3 * p ^ j`, with exact attainment at
`j = 4`. -/
theorem weilPureUnitaryVec_purity_and_trace {p : ℝ} (hp : 0 < p) :
    (∀ z : ℂ, (frobeniusCharPoly p weilPureUnitaryVec).IsRoot z → ‖z‖ = p) ∧
      (∀ j : ℕ, ‖∑ i : Fin 3, ((p : ℂ) * weilPureUnitaryVec i) ^ j‖ ≤ 3 * p ^ j) ∧
      ‖∑ i : Fin 3, ((p : ℂ) * weilPureUnitaryVec i) ^ 4‖ = 3 * p ^ 4 := by
  refine ⟨?_, ?_, ?_⟩
  · intro z hz
    exact weil_purity_norm_eq (le_of_lt hp) isTempered_weilPureUnitaryVec hz
  · intro j
    simpa using ramanujan_hasse_trace_bound (le_of_lt hp) isTempered_weilPureUnitaryVec j
  · have hI4 : Complex.I ^ 4 = 1 := by
      calc
        Complex.I ^ 4 = (Complex.I ^ 2) ^ 2 := by ring
        _ = (-1 : ℂ) ^ 2 := by rw [Complex.I_sq]
        _ = 1 := by norm_num
    have hsum :
        (∑ i : Fin 3, ((p : ℂ) * weilPureUnitaryVec i) ^ 4) = 3 * (p : ℂ) ^ 4 := by
      rw [Fin.sum_univ_three]
      simp only [weilPureUnitaryVec, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
      calc
        ((p : ℂ) * 1) ^ 4 + ((p : ℂ) * Complex.I) ^ 4 + ((p : ℂ) * -Complex.I) ^ 4
            = (p : ℂ) ^ 4 * (1 + Complex.I ^ 4 + Complex.I ^ 4) := by ring
        _ = 3 * (p : ℂ) ^ 4 := by
          rw [hI4]
          ring
    rw [hsum, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hp]
    norm_num

/-- Bundled `PolarizedSatakePair ℂ 3` attached to `weilPureUnitaryVec` at positive shift `p > 0`. -/
noncomputable def weilPureU3Pair {p : ℝ} (hp : 0 < p) : PolarizedSatakePair ℂ 3 :=
  weilPurePolarizedPair hp isTempered_weilPureUnitaryVec

@[scoped simp]
theorem val_weilPureU3Pair_similitude {p : ℝ} (hp : 0 < p) :
    ((weilPureU3Pair hp).similitude : ℂ) = (p : ℂ) ^ 2 :=
  val_weilPurePolarizedPair_similitude hp isTempered_weilPureUnitaryVec

/-- **Arthur / Saito–Kurokawa Non-Tempered Polarized Pair over `ℚ`**: rank-`2` self-dual pair
with `alpha = alphaConj = ![2, 1/2]`, Weyl transposition `Equiv.swap 0 1`, and `similitude = 1`. -/
def arthurNonTemperedPairRat : PolarizedSatakePair ℚ 2 where
  alpha := ![Units.mk0 (2 : ℚ) (by norm_num), Units.mk0 (1 / 2 : ℚ) (by norm_num)]
  alphaConj := ![Units.mk0 (2 : ℚ) (by norm_num), Units.mk0 (1 / 2 : ℚ) (by norm_num)]
  similitude := 1
  perm := Equiv.swap (0 : Fin 2) (1 : Fin 2)
  polarized_eq := by
    refine Fin.forall_fin_two.mpr ⟨?_, ?_⟩
    · apply Units.ext
      have hswap0 : Equiv.swap (0 : Fin 2) (1 : Fin 2) 0 = 1 := Equiv.swap_apply_left 0 1
      rw [hswap0]
      norm_num
    · apply Units.ext
      have hswap1 : Equiv.swap (0 : Fin 2) (1 : Fin 2) 1 = 0 := Equiv.swap_apply_right 0 1
      rw [hswap1]
      norm_num

/-- Complex pushforward of `arthurNonTemperedPairRat` along `Rat.castHom ℂ`, forming a genuine
self-dual `PolarizedSatakePair ℂ 2` with `similitude = 1` and parameters `![2, 1/2]`. -/
noncomputable def arthurNonTemperedPairComplex : PolarizedSatakePair ℂ 2 :=
  arthurNonTemperedPairRat.map (Rat.castHom ℂ)

/-- Underlying complex Satake parameter `arthurNonTemperedPairComplex.alpha i` equals
`![2, 1 / 2] i` for each `i : Fin 2`. -/
theorem val_arthurNonTemperedPairComplex_alpha (i : Fin 2) :
    (arthurNonTemperedPairComplex.alpha i : ℂ) = ![(2 : ℂ), 1 / 2] i := by
  revert i
  refine Fin.forall_fin_two.mpr ⟨?_, ?_⟩
  · simp only [arthurNonTemperedPairComplex, PolarizedSatakePair.val_map_alpha,
      arthurNonTemperedPairRat, Matrix.cons_val_zero, Units.val_mk0]
    norm_num
  · simp only [arthurNonTemperedPairComplex, PolarizedSatakePair.val_map_alpha,
      arthurNonTemperedPairRat, Matrix.cons_val_one]
    norm_num

/-- `arthurNonTemperedPairComplex` is not tempered (`‖alpha 0‖ = 2 ≠ 1`). -/
theorem not_isTempered_arthurNonTemperedPairComplex :
    ¬ IsTempered (fun i : Fin 2 ↦ (arthurNonTemperedPairComplex.alpha i : ℂ)) := by
  intro htemp
  have h0 : ‖(arthurNonTemperedPairComplex.alpha 0 : ℂ)‖ = 1 := htemp 0
  rw [val_arthurNonTemperedPairComplex_alpha 0] at h0
  simp only [Matrix.cons_val_zero] at h0
  norm_num at h0

/-- At positive half-weight shift `qHalf = 3`, `z = 6` is a root of the Frobenius characteristic
polynomial of `arthurNonTemperedPairComplex`, yet `‖(6 : ℂ)‖ = 6 ≠ 3`, violating Weil purity. -/
theorem arthurNonTemperedPairComplex_violates_weil_purity :
    (frobeniusCharPoly 3
        (fun i : Fin 2 ↦ (arthurNonTemperedPairComplex.alpha i : ℂ))).IsRoot (6 : ℂ) ∧
      ‖(6 : ℂ)‖ = 6 ∧
      ‖(6 : ℂ)‖ ≠ 3 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [isRoot_frobeniusCharPoly_iff]
    refine ⟨0, ?_⟩
    rw [val_arthurNonTemperedPairComplex_alpha 0]
    simp only [Matrix.cons_val_zero]
    norm_num
  · norm_num
  · norm_num

/-- At `qHalf = 3` and `j = 1`, the Frobenius trace of `arthurNonTemperedPairComplex` has norm
`15 / 2`, strictly exceeding the Ramanujan–Hasse bound `2 * 3 ^ 1 = 6`. -/
theorem arthurNonTemperedPairComplex_violates_trace_bound :
    ‖∑ i : Fin 2, ((3 : ℂ) * (arthurNonTemperedPairComplex.alpha i : ℂ)) ^ 1‖ = 15 / 2 ∧
      (2 : ℝ) * (3 : ℝ) ^ 1 <
        ‖∑ i : Fin 2, ((3 : ℂ) * (arthurNonTemperedPairComplex.alpha i : ℂ)) ^ 1‖ := by
  have hsum :
      (∑ i : Fin 2, ((3 : ℂ) * (arthurNonTemperedPairComplex.alpha i : ℂ)) ^ 1) =
        ((15 / 2 : ℝ) : ℂ) := by
    rw [Fin.sum_univ_two, val_arthurNonTemperedPairComplex_alpha 0,
      val_arthurNonTemperedPairComplex_alpha 1]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, pow_one]
    push_cast
    ring
  have hnorm :
      ‖∑ i : Fin 2, ((3 : ℂ) * (arthurNonTemperedPairComplex.alpha i : ℂ)) ^ 1‖ = 15 / 2 := by
    rw [hsum, Complex.norm_real, Real.norm_eq_abs]
    norm_num
  refine ⟨hnorm, ?_⟩
  rw [hnorm]
  norm_num

/-- **Logical Independence of Temperedness from Polarized Conjugate-Self-Duality**: there exists a
self-dual `P : PolarizedSatakePair ℂ 2` with `P.alphaConj = P.alpha` and `P.similitude = 1` such
that at `qHalf = 3 > 0`, `P.alpha` is non-tempered, its Frobenius polynomial admits a root
violating Weil purity (`‖z‖ ≠ 3`), and its degree-`1` Frobenius trace strictly exceeds the
Ramanujan–Hasse bound `2 * 3 ^ 1`. -/
theorem exists_polarizedSatakePair_not_tempered_and_trace_gt :
    ∃ P : PolarizedSatakePair ℂ 2,
      P.alphaConj = P.alpha ∧
        P.similitude = 1 ∧
        ¬ IsTempered (fun i ↦ (P.alpha i : ℂ)) ∧
        (∃ z : ℂ, (frobeniusCharPoly 3 (fun i ↦ (P.alpha i : ℂ))).IsRoot z ∧ ‖z‖ ≠ 3) ∧
        (2 : ℝ) * (3 : ℝ) ^ 1 < ‖∑ i : Fin 2, ((3 : ℂ) * (P.alpha i : ℂ)) ^ 1‖ := by
  refine ⟨arthurNonTemperedPairComplex, rfl, ?_, not_isTempered_arthurNonTemperedPairComplex,
    ?_, arthurNonTemperedPairComplex_violates_trace_bound.2⟩
  · apply Units.ext
    change ((arthurNonTemperedPairRat.map (Rat.castHom ℂ)).similitude : ℂ) = 1
    rw [PolarizedSatakePair.val_map_similitude]
    simp [arthurNonTemperedPairRat]
  · exact ⟨6, arthurNonTemperedPairComplex_violates_weil_purity.1,
      arthurNonTemperedPairComplex_violates_weil_purity.2.2⟩

end ConcreteProducersAndSharpness

end PolarizedBaseChange
