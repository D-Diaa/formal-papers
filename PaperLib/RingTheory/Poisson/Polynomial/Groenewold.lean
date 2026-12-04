module

public import PaperLib.RingTheory.Poisson.Polynomial.Darboux
public import Mathlib.Algebra.Lie.OfAssociative

import Mathlib.Tactic.NoncommRing

/-!
# Groenewold's Polynomial Quantization No-Go Theorem and Kostant–Souriau Prequantization

Building on `PaperLib.RingTheory.Poisson.Polynomial.Darboux`, this module proves Groenewold's
algebraic obstruction theorem (H. J. Groenewold, *Physica* **12** (1946), 405–460) for polynomial
canonical quantization over arbitrary commutative base rings and index sets under standard Lean
axioms, paired with the Kostant–Souriau prequantization sharpness construction showing that the
cubic von Neumann power condition is essential:

1. **Heisenberg–Weyl cubic commutator identities**: for elements `Q, P` of an associative
   `R`-algebra `A` satisfying `⁅Q, P⁆ = algebraMap R A c`, explicit normal-ordered formulas for
   `⁅Q ^ 3, P ^ 2⁆`, `⁅Q ^ 2, P ^ 3⁆`, and `⁅Q ^ 3, P ^ 3⁆`, culminating in Groenewold's universal
   associative identity
   `⁅⁅Q ^ 3, P ^ 2⁆, ⁅Q ^ 2, P ^ 3⁆⁆ - (12 : R) • (algebraMap R A (c ^ 2) * ⁅Q ^ 3, P ^ 3⁆) =
     -(36 : R) • algebraMap R A (c ^ 5)`.
2. **Cubic Darboux Poisson brackets and Groenewold's no-go theorem**: exact Darboux brackets on
   `q_i ^ 3`, `p_i ^ 3`, `q_i ^ 2 * p_i`, `q_i * p_i ^ 2`, definitions
   `PaperLib.MvPolynomial.IsDiracQuantization` and
   `PaperLib.MvPolynomial.IsVonNeumannPowerQuantization`, the torsion identity
   `(36 : R) • algebraMap R A (c ^ 5) = 0`, and nonexistence
   `PaperLib.MvPolynomial.not_exists_isVonNeumannPowerQuantization` for nonzero `c` in
   characteristic zero.
3. **Sharpness via Kostant–Souriau prequantization and classical limit**: the momentum Euler
   derivation `PaperLib.MvPolynomial.momentumEulerDerivation`, the unital prequantization map
   `PaperLib.MvPolynomial.kostantSouriauPrequant` satisfying `IsDiracQuantization` at `c = 1` on
   all polynomials without finiteness assumptions, and
   `PaperLib.MvPolynomial.isVonNeumannPowerQuantization_zero` at `c = 0`.

## Main definitions

- `PaperLib.MvPolynomial.IsDiracQuantization`: unital `R`-linear Poisson-to-commutator
  representation of weight `c`.
- `PaperLib.MvPolynomial.IsVonNeumannPowerQuantization`: Dirac quantization respecting squares and
  cubes of canonical coordinate and momentum generators.
- `PaperLib.MvPolynomial.momentumEulerDerivation`: momentum Euler `R`-derivation `∑ p_i ∂_{p_i}`.
- `PaperLib.MvPolynomial.kostantSouriauPrequant`: Kostant–Souriau prequantization operator map.

## Main results

- `PaperLib.Ring.heisenberg_commutator_cube_sq`, `PaperLib.Ring.heisenberg_commutator_sq_cube`,
  `PaperLib.Ring.heisenberg_commutator_cube_cube`, `PaperLib.Ring.groenewold_commutator_identity`.
- `PaperLib.MvPolynomial.darbouxBracket_cube_sq`, `PaperLib.MvPolynomial.darbouxBracket_sq_cube`,
  `PaperLib.MvPolynomial.darbouxBracket_cube_cube`,
  `PaperLib.MvPolynomial.darbouxBracket_sq_mul_mul_sq`.
- `PaperLib.MvPolynomial.groenewold_smul_pow_five_eq_zero`,
  `PaperLib.MvPolynomial.not_exists_isVonNeumannPowerQuantization`,
  `PaperLib.MvPolynomial.isVonNeumannPowerQuantization_zero`.
- `PaperLib.MvPolynomial.darbouxBracket_momentumEulerDerivation_add`,
  `PaperLib.MvPolynomial.isDiracQuantization_kostantSouriauPrequant`.

## References

- H. J. Groenewold, *On the principles of elementary quantum mechanics*, Physica **12** (1946),
  405–460, doi:10.1016/S0031-8914(46)80059-4.
- B. Kostant, *Quantization and unitary representations*, in *Lectures in Modern Analysis and
  Applications III*, Lecture Notes in Math. **170**, Springer, 1970, pp. 87–208,
  doi:10.1007/BFb0079068.
- J.-M. Souriau, *Structure des systèmes dynamiques*, Dunod, Paris, 1970.
- C. Laurent-Gengoux, A. Pichereau, and P. Vanhaecke, *Poisson Structures*, Grundlehren Math.
  Wiss. **347**, Springer, 2013, doi:10.1007/978-3-642-31090-4.
-/

public section

open Ring MvPolynomial

namespace PaperLib.Ring

section HeisenbergIdentities

variable {R A : Type*} [CommRing R] [Ring A] [Algebra R A]

private lemma mul_eq_swap_add_of_lie {Q P : A} {c : R} (hQP : ⁅Q, P⁆ = algebraMap R A c) :
    Q * P = P * Q + algebraMap R A c := by
  rw [lie_def] at hQP
  exact sub_eq_iff_eq_add'.mp hQP

private lemma alg_comm (r : R) (x : A) : x * algebraMap R A r = algebraMap R A r * x :=
  (Algebra.commutes r x).symm

private lemma alg_comm_mid (r : R) (x y : A) :
    x * (algebraMap R A r * y) = algebraMap R A r * (x * y) := by
  rw [← mul_assoc, alg_comm, mul_assoc]

private lemma q_mul_p_sq {Q P : A} {c : R} (hQP : ⁅Q, P⁆ = algebraMap R A c) :
    Q * P ^ 2 = P ^ 2 * Q + algebraMap R A (2 * c) * P := by
  have h1 := mul_eq_swap_add_of_lie hQP
  calc
    Q * P ^ 2 = (Q * P) * P := by noncomm_ring
    _ = (P * Q + algebraMap R A c) * P := by rw [h1]
    _ = P * (Q * P) + algebraMap R A c * P := by noncomm_ring
    _ = P * (P * Q + algebraMap R A c) + algebraMap R A c * P := by rw [h1]
    _ = P ^ 2 * Q + P * algebraMap R A c + algebraMap R A c * P := by noncomm_ring
    _ = P ^ 2 * Q + algebraMap R A (2 * c) * P := by
      rw [alg_comm c P, map_mul, map_ofNat]
      noncomm_ring

private lemma q_sq_mul_p {Q P : A} {c : R} (hQP : ⁅Q, P⁆ = algebraMap R A c) :
    Q ^ 2 * P = P * Q ^ 2 + algebraMap R A (2 * c) * Q := by
  have h1 := mul_eq_swap_add_of_lie hQP
  calc
    Q ^ 2 * P = Q * (Q * P) := by noncomm_ring
    _ = Q * (P * Q + algebraMap R A c) := by rw [h1]
    _ = (Q * P) * Q + Q * algebraMap R A c := by noncomm_ring
    _ = (P * Q + algebraMap R A c) * Q + Q * algebraMap R A c := by rw [h1]
    _ = P * Q ^ 2 + algebraMap R A (2 * c) * Q := by
      rw [alg_comm c Q, map_mul, map_ofNat]
      noncomm_ring

private lemma q_mul_p_cube {Q P : A} {c : R} (hQP : ⁅Q, P⁆ = algebraMap R A c) :
    Q * P ^ 3 = P ^ 3 * Q + algebraMap R A (3 * c) * P ^ 2 := by
  have h1 := mul_eq_swap_add_of_lie hQP
  have h2 := q_mul_p_sq hQP
  calc
    Q * P ^ 3 = (Q * P ^ 2) * P := by noncomm_ring
    _ = (P ^ 2 * Q + algebraMap R A (2 * c) * P) * P := by rw [h2]
    _ = P ^ 2 * (Q * P) + algebraMap R A (2 * c) * P ^ 2 := by noncomm_ring
    _ = P ^ 2 * (P * Q + algebraMap R A c) + algebraMap R A (2 * c) * P ^ 2 := by rw [h1]
    _ = P ^ 3 * Q + P * (P * algebraMap R A c) + algebraMap R A (2 * c) * P ^ 2 := by noncomm_ring
    _ = P ^ 3 * Q + algebraMap R A (3 * c) * P ^ 2 := by
      rw [alg_comm c P, alg_comm_mid c P P, map_mul, map_mul, map_ofNat, map_ofNat]
      noncomm_ring

private lemma q_cube_mul_p {Q P : A} {c : R} (hQP : ⁅Q, P⁆ = algebraMap R A c) :
    Q ^ 3 * P = P * Q ^ 3 + algebraMap R A (3 * c) * Q ^ 2 := by
  have h1 := mul_eq_swap_add_of_lie hQP
  have h2 := q_sq_mul_p hQP
  calc
    Q ^ 3 * P = Q * (Q ^ 2 * P) := by noncomm_ring
    _ = Q * (P * Q ^ 2 + algebraMap R A (2 * c) * Q) := by rw [h2]
    _ = (Q * P) * Q ^ 2 + Q * (algebraMap R A (2 * c) * Q) := by noncomm_ring
    _ = (P * Q + algebraMap R A c) * Q ^ 2 + algebraMap R A (2 * c) * Q ^ 2 := by
      rw [h1, alg_comm_mid (2 * c) Q Q, sq]
    _ = P * Q ^ 3 + algebraMap R A (3 * c) * Q ^ 2 := by
      rw [map_mul, map_mul, map_ofNat, map_ofNat]
      noncomm_ring

private lemma q_sq_mul_p_sq {Q P : A} {c : R} (hQP : ⁅Q, P⁆ = algebraMap R A c) :
    Q ^ 2 * P ^ 2 =
      P ^ 2 * Q ^ 2 + algebraMap R A (4 * c) * P * Q + algebraMap R A (2 * c ^ 2) := by
  have h1 := mul_eq_swap_add_of_lie hQP
  have h2 := q_mul_p_sq hQP
  calc
    Q ^ 2 * P ^ 2 = Q * (Q * P ^ 2) := by noncomm_ring
    _ = Q * (P ^ 2 * Q + algebraMap R A (2 * c) * P) := by rw [h2]
    _ = (Q * P ^ 2) * Q + Q * (algebraMap R A (2 * c) * P) := by noncomm_ring
    _ = (P ^ 2 * Q + algebraMap R A (2 * c) * P) * Q +
          algebraMap R A (2 * c) * (P * Q + algebraMap R A c) := by
      rw [h2, alg_comm_mid (2 * c) Q P, h1]
    _ = P ^ 2 * Q ^ 2 + algebraMap R A (4 * c) * P * Q + algebraMap R A (2 * c ^ 2) := by
      simp only [map_mul, map_pow, map_ofNat]
      noncomm_ring

/-- Normal-ordered commutator formula for `⁅Q ^ 3, P ^ 2⁆` under `⁅Q, P⁆ = algebraMap R A c`. -/
theorem heisenberg_commutator_cube_sq {Q P : A} {c : R} (hQP : ⁅Q, P⁆ = algebraMap R A c) :
    ⁅Q ^ 3, P ^ 2⁆ =
      (6 : R) • (algebraMap R A c * P * Q ^ 2 + algebraMap R A (c ^ 2) * Q) := by
  have h3 := q_cube_mul_p hQP
  have h2 := q_sq_mul_p hQP
  rw [lie_def]
  calc
    Q ^ 3 * P ^ 2 - P ^ 2 * Q ^ 3 = (Q ^ 3 * P) * P - P ^ 2 * Q ^ 3 := by noncomm_ring
    _ = (P * Q ^ 3 + algebraMap R A (3 * c) * Q ^ 2) * P - P ^ 2 * Q ^ 3 := by rw [h3]
    _ = P * (Q ^ 3 * P) + algebraMap R A (3 * c) * (Q ^ 2 * P) - P ^ 2 * Q ^ 3 := by noncomm_ring
    _ = P * (P * Q ^ 3 + algebraMap R A (3 * c) * Q ^ 2) +
          algebraMap R A (3 * c) * (P * Q ^ 2 + algebraMap R A (2 * c) * Q) -
          P ^ 2 * Q ^ 3 := by rw [h3, h2]
    _ = P ^ 2 * Q ^ 3 + P * (algebraMap R A (3 * c) * Q ^ 2) +
          algebraMap R A (3 * c) * P * Q ^ 2 +
          algebraMap R A (3 * c) * algebraMap R A (2 * c) * Q - P ^ 2 * Q ^ 3 := by noncomm_ring
    _ = (6 : R) • (algebraMap R A c * P * Q ^ 2 + algebraMap R A (c ^ 2) * Q) := by
      rw [alg_comm_mid (3 * c) P (Q ^ 2), Algebra.smul_def]
      simp only [map_mul, map_pow, map_ofNat]
      noncomm_ring

/-- Normal-ordered commutator formula for `⁅Q ^ 2, P ^ 3⁆` under `⁅Q, P⁆ = algebraMap R A c`. -/
theorem heisenberg_commutator_sq_cube {Q P : A} {c : R} (hQP : ⁅Q, P⁆ = algebraMap R A c) :
    ⁅Q ^ 2, P ^ 3⁆ =
      (6 : R) • (algebraMap R A c * P ^ 2 * Q + algebraMap R A (c ^ 2) * P) := by
  have h3 := q_mul_p_cube hQP
  have h2 := q_mul_p_sq hQP
  rw [lie_def]
  calc
    Q ^ 2 * P ^ 3 - P ^ 3 * Q ^ 2 = Q * (Q * P ^ 3) - P ^ 3 * Q ^ 2 := by noncomm_ring
    _ = Q * (P ^ 3 * Q + algebraMap R A (3 * c) * P ^ 2) - P ^ 3 * Q ^ 2 := by rw [h3]
    _ = (Q * P ^ 3) * Q + Q * (algebraMap R A (3 * c) * P ^ 2) - P ^ 3 * Q ^ 2 := by noncomm_ring
    _ = (P ^ 3 * Q + algebraMap R A (3 * c) * P ^ 2) * Q +
          algebraMap R A (3 * c) * (P ^ 2 * Q + algebraMap R A (2 * c) * P) -
          P ^ 3 * Q ^ 2 := by
      rw [alg_comm_mid (3 * c) Q (P ^ 2), h3, h2]
    _ = (6 : R) • (algebraMap R A c * P ^ 2 * Q + algebraMap R A (c ^ 2) * P) := by
      rw [Algebra.smul_def]
      simp only [map_mul, map_pow, map_ofNat]
      noncomm_ring

/-- Normal-ordered commutator formula for `⁅Q ^ 3, P ^ 3⁆` under `⁅Q, P⁆ = algebraMap R A c`. -/
theorem heisenberg_commutator_cube_cube {Q P : A} {c : R} (hQP : ⁅Q, P⁆ = algebraMap R A c) :
    ⁅Q ^ 3, P ^ 3⁆ =
      algebraMap R A (9 * c) * P ^ 2 * Q ^ 2 +
        algebraMap R A (18 * c ^ 2) * P * Q +
        algebraMap R A (6 * c ^ 3) := by
  have h1 := mul_eq_swap_add_of_lie hQP
  have h2 := q_mul_p_sq hQP
  have h3 := q_mul_p_cube hQP
  have h23 := heisenberg_commutator_sq_cube hQP
  have h23_eq : Q ^ 2 * P ^ 3 =
      P ^ 3 * Q ^ 2 +
        algebraMap R A (6 * c) * P ^ 2 * Q +
        algebraMap R A (6 * c ^ 2) * P := by
    rw [lie_def, Algebra.smul_def] at h23
    have h23' := sub_eq_iff_eq_add'.mp h23
    rw [h23']
    simp only [map_mul, map_pow, map_ofNat]
    noncomm_ring
  rw [lie_def]
  calc
    Q ^ 3 * P ^ 3 - P ^ 3 * Q ^ 3 = Q * (Q ^ 2 * P ^ 3) - P ^ 3 * Q ^ 3 := by noncomm_ring
    _ = Q * (P ^ 3 * Q ^ 2 + algebraMap R A (6 * c) * P ^ 2 * Q +
          algebraMap R A (6 * c ^ 2) * P) - P ^ 3 * Q ^ 3 := by rw [h23_eq]
    _ = (Q * P ^ 3) * Q ^ 2 + (Q * (algebraMap R A (6 * c) * P ^ 2)) * Q +
          Q * (algebraMap R A (6 * c ^ 2) * P) - P ^ 3 * Q ^ 3 := by noncomm_ring
    _ = (P ^ 3 * Q + algebraMap R A (3 * c) * P ^ 2) * Q ^ 2 +
          algebraMap R A (6 * c) * (P ^ 2 * Q + algebraMap R A (2 * c) * P) * Q +
          algebraMap R A (6 * c ^ 2) * (P * Q + algebraMap R A c) - P ^ 3 * Q ^ 3 := by
      rw [h3, alg_comm_mid (6 * c) Q (P ^ 2), h2, alg_comm_mid (6 * c ^ 2) Q P, h1]
    _ = algebraMap R A (9 * c) * P ^ 2 * Q ^ 2 +
          algebraMap R A (18 * c ^ 2) * P * Q +
          algebraMap R A (6 * c ^ 3) := by
      simp only [map_mul, map_pow, map_ofNat]
      noncomm_ring

private lemma normal_ordered_uv_comm {Q P : A} {c : R} (hQP : ⁅Q, P⁆ = algebraMap R A c) :
    let u := algebraMap R A c * P * Q ^ 2 + algebraMap R A (c ^ 2) * Q
    let v := algebraMap R A c * P ^ 2 * Q + algebraMap R A (c ^ 2) * P
    u * v - v * u =
      algebraMap R A (3 * c ^ 3) * P ^ 2 * Q ^ 2 +
        algebraMap R A (6 * c ^ 4) * P * Q +
        algebraMap R A (c ^ 5) := by
  intro u v
  have h1 := mul_eq_swap_add_of_lie hQP
  have hq2p := q_sq_mul_p hQP
  have hqp2 := q_mul_p_sq hQP
  have hq2p2 := q_sq_mul_p_sq hQP
  -- Step 1: pull central `algebraMap R A (c ^ k)` scalars to the left of each `u * v` summand.
  have hA1 :
      (algebraMap R A c * P * Q ^ 2) * (algebraMap R A c * P ^ 2 * Q) =
        algebraMap R A (c ^ 2) * P * (Q ^ 2 * P ^ 2) * Q := by
    calc
      (algebraMap R A c * P * Q ^ 2) * (algebraMap R A c * P ^ 2 * Q)
          = algebraMap R A c * P * (Q * (Q * (algebraMap R A c * P ^ 2))) * Q := by noncomm_ring
      _ = algebraMap R A c * (P * (algebraMap R A c * (Q ^ 2 * P ^ 2))) * Q := by
        have hqq : Q * (Q * P ^ 2) = Q ^ 2 * P ^ 2 := by noncomm_ring
        rw [alg_comm_mid c Q (P ^ 2), alg_comm_mid c Q (Q * P ^ 2), hqq]
        noncomm_ring
      _ = algebraMap R A (c ^ 2) * P * (Q ^ 2 * P ^ 2) * Q := by
        rw [alg_comm_mid c P (Q ^ 2 * P ^ 2), map_pow]
        noncomm_ring
  have hA2 :
      (algebraMap R A c * P * Q ^ 2) * (algebraMap R A (c ^ 2) * P) =
        algebraMap R A (c ^ 3) * P * (Q ^ 2 * P) := by
    calc
      (algebraMap R A c * P * Q ^ 2) * (algebraMap R A (c ^ 2) * P)
          = algebraMap R A c * P * (Q * (Q * (algebraMap R A (c ^ 2) * P))) := by noncomm_ring
      _ = algebraMap R A c * (P * (algebraMap R A (c ^ 2) * (Q ^ 2 * P))) := by
        have hqq : Q * (Q * P) = Q ^ 2 * P := by noncomm_ring
        rw [alg_comm_mid (c ^ 2) Q P, alg_comm_mid (c ^ 2) Q (Q * P), hqq]
        noncomm_ring
      _ = algebraMap R A (c ^ 3) * P * (Q ^ 2 * P) := by
        rw [alg_comm_mid (c ^ 2) P (Q ^ 2 * P)]
        simp only [map_pow]
        noncomm_ring
  have hA3 :
      (algebraMap R A (c ^ 2) * Q) * (algebraMap R A c * P ^ 2 * Q) =
        algebraMap R A (c ^ 3) * (Q * P ^ 2) * Q := by
    calc
      (algebraMap R A (c ^ 2) * Q) * (algebraMap R A c * P ^ 2 * Q)
          = algebraMap R A (c ^ 2) * (Q * (algebraMap R A c * P ^ 2)) * Q := by noncomm_ring
      _ = algebraMap R A (c ^ 3) * (Q * P ^ 2) * Q := by
        rw [alg_comm_mid c Q (P ^ 2)]
        simp only [map_pow]
        noncomm_ring
  have hA4 :
      (algebraMap R A (c ^ 2) * Q) * (algebraMap R A (c ^ 2) * P) =
        algebraMap R A (c ^ 4) * (Q * P) := by
    calc
      (algebraMap R A (c ^ 2) * Q) * (algebraMap R A (c ^ 2) * P)
          = algebraMap R A (c ^ 2) * (Q * (algebraMap R A (c ^ 2) * P)) := by noncomm_ring
      _ = algebraMap R A (c ^ 4) * (Q * P) := by
        rw [alg_comm_mid (c ^ 2) Q P]
        simp only [map_pow]
        noncomm_ring
  -- Step 2: pull central `algebraMap R A (c ^ k)` scalars to the left of each `v * u` summand.
  have hB1 :
      (algebraMap R A c * P ^ 2 * Q) * (algebraMap R A c * P * Q ^ 2) =
        algebraMap R A (c ^ 2) * P ^ 2 * (Q * P) * Q ^ 2 := by
    calc
      (algebraMap R A c * P ^ 2 * Q) * (algebraMap R A c * P * Q ^ 2)
          = algebraMap R A c * (P * (P * (Q * (algebraMap R A c * P)))) * Q ^ 2 := by noncomm_ring
      _ = algebraMap R A (c ^ 2) * P ^ 2 * (Q * P) * Q ^ 2 := by
        rw [alg_comm_mid c Q P, alg_comm_mid c P (Q * P), alg_comm_mid c P (P * (Q * P)), map_pow]
        noncomm_ring
  have hB2 :
      (algebraMap R A c * P ^ 2 * Q) * (algebraMap R A (c ^ 2) * Q) =
        algebraMap R A (c ^ 3) * P ^ 2 * Q ^ 2 := by
    calc
      (algebraMap R A c * P ^ 2 * Q) * (algebraMap R A (c ^ 2) * Q)
          = algebraMap R A c * (P * (P * (Q * (algebraMap R A (c ^ 2) * Q)))) := by noncomm_ring
      _ = algebraMap R A (c ^ 3) * P ^ 2 * Q ^ 2 := by
        rw [alg_comm_mid (c ^ 2) Q Q, alg_comm_mid (c ^ 2) P (Q * Q),
          alg_comm_mid (c ^ 2) P (P * (Q * Q))]
        simp only [map_pow]
        noncomm_ring
  have hB3 :
      (algebraMap R A (c ^ 2) * P) * (algebraMap R A c * P * Q ^ 2) =
        algebraMap R A (c ^ 3) * P ^ 2 * Q ^ 2 := by
    calc
      (algebraMap R A (c ^ 2) * P) * (algebraMap R A c * P * Q ^ 2)
          = algebraMap R A (c ^ 2) * (P * (algebraMap R A c * P)) * Q ^ 2 := by noncomm_ring
      _ = algebraMap R A (c ^ 3) * P ^ 2 * Q ^ 2 := by
        rw [alg_comm_mid c P P]
        simp only [map_pow]
        noncomm_ring
  have hB4 :
      (algebraMap R A (c ^ 2) * P) * (algebraMap R A (c ^ 2) * Q) =
        algebraMap R A (c ^ 4) * P * Q := by
    calc
      (algebraMap R A (c ^ 2) * P) * (algebraMap R A (c ^ 2) * Q)
          = algebraMap R A (c ^ 2) * (P * (algebraMap R A (c ^ 2) * Q)) := by noncomm_ring
      _ = algebraMap R A (c ^ 4) * P * Q := by
        rw [alg_comm_mid (c ^ 2) P Q]
        simp only [map_pow]
        noncomm_ring
  -- Step 3: substitute normal forms for `Q ^ 2 * P ^ 2`, `Q ^ 2 * P`, `Q * P ^ 2`, and `Q * P`.
  dsimp only [u, v]
  calc
    (algebraMap R A c * P * Q ^ 2 + algebraMap R A (c ^ 2) * Q) *
          (algebraMap R A c * P ^ 2 * Q + algebraMap R A (c ^ 2) * P) -
        (algebraMap R A c * P ^ 2 * Q + algebraMap R A (c ^ 2) * P) *
          (algebraMap R A c * P * Q ^ 2 + algebraMap R A (c ^ 2) * Q)
        = (algebraMap R A c * P * Q ^ 2) * (algebraMap R A c * P ^ 2 * Q) +
            (algebraMap R A c * P * Q ^ 2) * (algebraMap R A (c ^ 2) * P) +
            (algebraMap R A (c ^ 2) * Q) * (algebraMap R A c * P ^ 2 * Q) +
            (algebraMap R A (c ^ 2) * Q) * (algebraMap R A (c ^ 2) * P) -
            ((algebraMap R A c * P ^ 2 * Q) * (algebraMap R A c * P * Q ^ 2) +
              (algebraMap R A c * P ^ 2 * Q) * (algebraMap R A (c ^ 2) * Q) +
              (algebraMap R A (c ^ 2) * P) * (algebraMap R A c * P * Q ^ 2) +
              (algebraMap R A (c ^ 2) * P) * (algebraMap R A (c ^ 2) * Q)) := by noncomm_ring
    _ = algebraMap R A (c ^ 2) * P *
          (P ^ 2 * Q ^ 2 + algebraMap R A (4 * c) * P * Q + algebraMap R A (2 * c ^ 2)) * Q +
          algebraMap R A (c ^ 3) * P * (P * Q ^ 2 + algebraMap R A (2 * c) * Q) +
          algebraMap R A (c ^ 3) * (P ^ 2 * Q + algebraMap R A (2 * c) * P) * Q +
          algebraMap R A (c ^ 4) * (P * Q + algebraMap R A c) -
          (algebraMap R A (c ^ 2) * P ^ 2 * (P * Q + algebraMap R A c) * Q ^ 2 +
            algebraMap R A (c ^ 3) * P ^ 2 * Q ^ 2 +
            algebraMap R A (c ^ 3) * P ^ 2 * Q ^ 2 +
            algebraMap R A (c ^ 4) * P * Q) := by
      rw [hA1, hA2, hA3, hA4, hB1, hB2, hB3, hB4, hq2p2, hq2p, hqp2, h1]
    _ = algebraMap R A (c ^ 2) * P ^ 3 * Q ^ 3 +
          algebraMap R A (c ^ 2) * (P * (algebraMap R A (4 * c) * P)) * Q ^ 2 +
          algebraMap R A (c ^ 2) * (P * algebraMap R A (2 * c ^ 2)) * Q +
          algebraMap R A (c ^ 3) * P ^ 2 * Q ^ 2 +
          algebraMap R A (c ^ 3) * (P * (algebraMap R A (2 * c) * Q)) +
          algebraMap R A (c ^ 3) * P ^ 2 * Q ^ 2 +
          algebraMap R A (c ^ 3) * algebraMap R A (2 * c) * P * Q +
          algebraMap R A (c ^ 4) * P * Q +
          algebraMap R A (c ^ 4) * algebraMap R A c -
          (algebraMap R A (c ^ 2) * P ^ 3 * Q ^ 3 +
            algebraMap R A (c ^ 2) * (P * (P * algebraMap R A c)) * Q ^ 2 +
            2 * algebraMap R A (c ^ 3) * P ^ 2 * Q ^ 2 +
            algebraMap R A (c ^ 4) * P * Q) := by noncomm_ring
    _ = algebraMap R A (3 * c ^ 3) * P ^ 2 * Q ^ 2 +
          algebraMap R A (6 * c ^ 4) * P * Q +
          algebraMap R A (c ^ 5) := by
      rw [alg_comm_mid (4 * c) P P, alg_comm (2 * c ^ 2) P, alg_comm_mid (2 * c) P Q,
        alg_comm c P, alg_comm_mid c P P]
      simp only [map_mul, map_pow, map_ofNat]
      noncomm_ring

/-- **Groenewold's commutator identity**: for any elements `Q, P` of an associative `R`-algebra `A`
satisfying `⁅Q, P⁆ = algebraMap R A c`, the double cubic commutator discrepancy equals
`-(36 : R) • algebraMap R A (c ^ 5)`. -/
theorem groenewold_commutator_identity {Q P : A} {c : R} (hQP : ⁅Q, P⁆ = algebraMap R A c) :
    ⁅⁅Q ^ 3, P ^ 2⁆, ⁅Q ^ 2, P ^ 3⁆⁆ -
        (12 : R) • (algebraMap R A (c ^ 2) * ⁅Q ^ 3, P ^ 3⁆) =
      -(36 : R) • algebraMap R A (c ^ 5) := by
  have h32 := heisenberg_commutator_cube_sq hQP
  have h23 := heisenberg_commutator_sq_cube hQP
  have h33 := heisenberg_commutator_cube_cube hQP
  have huv := normal_ordered_uv_comm hQP
  let u := algebraMap R A c * P * Q ^ 2 + algebraMap R A (c ^ 2) * Q
  let v := algebraMap R A c * P ^ 2 * Q + algebraMap R A (c ^ 2) * P
  have hcomm_uv : ⁅(6 : R) • u, (6 : R) • v⁆ = (36 : R) • (u * v - v * u) := by
    rw [lie_def, Algebra.smul_def, Algebra.smul_def, Algebra.smul_def]
    simp only [map_ofNat]
    noncomm_ring
  rw [h32, h23]
  change ⁅(6 : R) • u, (6 : R) • v⁆ -
      (12 : R) • (algebraMap R A (c ^ 2) * ⁅Q ^ 3, P ^ 3⁆) =
    -(36 : R) • algebraMap R A (c ^ 5)
  rw [hcomm_uv, huv, h33, Algebra.smul_def, Algebra.smul_def, neg_smul, Algebra.smul_def]
  simp only [map_mul, map_pow, map_ofNat]
  noncomm_ring

end HeisenbergIdentities

end PaperLib.Ring

namespace PaperLib.MvPolynomial

section GroenewoldObstruction

variable {R ι A : Type*} [CommRing R] [Ring A] [Algebra R A]

private lemma pderiv_self_cube (s : ι ⊕ ι) :
    pderiv s ((X s : MvPolynomial (ι ⊕ ι) R) ^ 3) = 3 * X s ^ 2 := by
  have hc : (X s : MvPolynomial (ι ⊕ ι) R) ^ 3 = X s * (X s * X s) := by ring
  rw [hc, Derivation.leibniz, Derivation.leibniz, pderiv_X_self]
  simp only [smul_eq_mul]
  ring

private lemma pderiv_self_sq (s : ι ⊕ ι) :
    pderiv s ((X s : MvPolynomial (ι ⊕ ι) R) ^ 2) = 2 * X s := by
  rw [sq, Derivation.leibniz, pderiv_X_self]
  simp only [smul_eq_mul]
  ring

/-- Cubic-quadratic Darboux bracket `{q_i ^ 3, p_i ^ 2}_Darb = 6 * q_i ^ 2 * p_i`. -/
theorem darbouxBracket_cube_sq (i : ι) :
    darbouxBracket R ι (X (Sum.inl i) ^ 3) (X (Sum.inr i) ^ 2) =
      6 * X (Sum.inl i) ^ 2 * X (Sum.inr i) := by
  let hB := isPoissonBracket_darbouxBracket R ι
  have hsq : (X (Sum.inr i) : MvPolynomial (ι ⊕ ι) R) ^ 2 = X (Sum.inr i) * X (Sum.inr i) :=
    sq _
  rw [hsq, hB.leibniz_right, darbouxBracket_X_inr_right, pderiv_self_cube]
  ring

/-- Quadratic-cubic Darboux bracket `{q_i ^ 2, p_i ^ 3}_Darb = 6 * q_i * p_i ^ 2`. -/
theorem darbouxBracket_sq_cube (i : ι) :
    darbouxBracket R ι (X (Sum.inl i) ^ 2) (X (Sum.inr i) ^ 3) =
      6 * X (Sum.inl i) * X (Sum.inr i) ^ 2 := by
  let hB := isPoissonBracket_darbouxBracket R ι
  have hsq : (X (Sum.inl i) : MvPolynomial (ι ⊕ ι) R) ^ 2 = X (Sum.inl i) * X (Sum.inl i) :=
    sq _
  rw [hsq, hB.leibniz_left, darbouxBracket_X_inl_left, pderiv_self_cube]
  ring

/-- Cubic-cubic Darboux bracket `{q_i ^ 3, p_i ^ 3}_Darb = 9 * q_i ^ 2 * p_i ^ 2`. -/
theorem darbouxBracket_cube_cube (i : ι) :
    darbouxBracket R ι (X (Sum.inl i) ^ 3) (X (Sum.inr i) ^ 3) =
      9 * X (Sum.inl i) ^ 2 * X (Sum.inr i) ^ 2 := by
  let hB := isPoissonBracket_darbouxBracket R ι
  have hcube : (X (Sum.inr i) : MvPolynomial (ι ⊕ ι) R) ^ 3 = X (Sum.inr i) ^ 2 * X (Sum.inr i) :=
    pow_succ _ 2
  rw [hcube, hB.leibniz_right, darbouxBracket_cube_sq, darbouxBracket_X_inr_right, pderiv_self_cube]
  ring

/-- Mixed cubic Darboux bracket `{q_i ^ 2 * p_i, q_i * p_i ^ 2}_Darb = 3 * q_i ^ 2 * p_i ^ 2`. -/
theorem darbouxBracket_sq_mul_mul_sq (i : ι) :
    darbouxBracket R ι (X (Sum.inl i) ^ 2 * X (Sum.inr i))
        (X (Sum.inl i) * X (Sum.inr i) ^ 2) =
      3 * X (Sum.inl i) ^ 2 * X (Sum.inr i) ^ 2 := by
  let hB := isPoissonBracket_darbouxBracket R ι
  have h1 : darbouxBracket R ι (X (Sum.inl i) ^ 2) (X (Sum.inl i)) = 0 := by
    rw [sq, hB.leibniz_left, darbouxBracket_X_inl_X_inl]
    ring
  have h2 : darbouxBracket R ι (X (Sum.inl i) ^ 2) (X (Sum.inr i) ^ 2) =
      4 * X (Sum.inl i) * X (Sum.inr i) := by
    have hsq : (X (Sum.inr i) : MvPolynomial (ι ⊕ ι) R) ^ 2 = X (Sum.inr i) * X (Sum.inr i) :=
      sq _
    rw [hsq, hB.leibniz_right, darbouxBracket_X_inr_right, pderiv_self_sq]
    ring
  have h3 : darbouxBracket R ι (X (Sum.inr i)) (X (Sum.inr i) ^ 2) = 0 := by
    rw [sq, hB.leibniz_right, darbouxBracket_X_inr_X_inr]
    ring
  rw [hB.leibniz_left, hB.leibniz_right, hB.leibniz_right, h1, h2, h3,
    darbouxBracket_X_inr_X_inl_self]
  ring

/-- An `R`-linear map `𝒬 : MvPolynomial (ι ⊕ ι) R →ₗ[R] A` into an associative `R`-algebra `A` is
a **Dirac quantization** of weight `c : R` if `𝒬 1 = 1` and `⁅𝒬 f, 𝒬 g⁆ = c • 𝒬 {f, g}_Darb` for
all polynomials `f, g`. -/
def IsDiracQuantization (c : R) (𝒬 : MvPolynomial (ι ⊕ ι) R →ₗ[R] A) : Prop :=
  𝒬 1 = 1 ∧ ∀ f g : MvPolynomial (ι ⊕ ι) R, ⁅𝒬 f, 𝒬 g⁆ = c • 𝒬 (darbouxBracket R ι f g)

/-- Definitional unfolding of `PaperLib.MvPolynomial.IsDiracQuantization`. -/
theorem isDiracQuantization_def (c : R) (𝒬 : MvPolynomial (ι ⊕ ι) R →ₗ[R] A) :
    IsDiracQuantization c 𝒬 =
      (𝒬 1 = 1 ∧ ∀ f g : MvPolynomial (ι ⊕ ι) R, ⁅𝒬 f, 𝒬 g⁆ = c • 𝒬 (darbouxBracket R ι f g)) := by
  rfl

/-- Characterization of `PaperLib.MvPolynomial.IsDiracQuantization`. -/
theorem isDiracQuantization_iff {c : R} {𝒬 : MvPolynomial (ι ⊕ ι) R →ₗ[R] A} :
    IsDiracQuantization c 𝒬 ↔
      𝒬 1 = 1 ∧ ∀ f g : MvPolynomial (ι ⊕ ι) R, ⁅𝒬 f, 𝒬 g⁆ = c • 𝒬 (darbouxBracket R ι f g) := by
  rfl

/-- A Dirac quantization sends `1` to `1`. -/
theorem IsDiracQuantization.map_one {c : R} {𝒬 : MvPolynomial (ι ⊕ ι) R →ₗ[R] A}
    (h𝒬 : IsDiracQuantization c 𝒬) : 𝒬 1 = 1 :=
  h𝒬.1

/-- A Dirac quantization converts the Darboux Poisson bracket into the `c`-scaled commutator. -/
theorem IsDiracQuantization.lie_apply {c : R} {𝒬 : MvPolynomial (ι ⊕ ι) R →ₗ[R] A}
    (h𝒬 : IsDiracQuantization c 𝒬) (f g : MvPolynomial (ι ⊕ ι) R) :
    ⁅𝒬 f, 𝒬 g⁆ = c • 𝒬 (darbouxBracket R ι f g) :=
  h𝒬.2 f g

/-- An `R`-linear map `𝒬 : MvPolynomial (ι ⊕ ι) R →ₗ[R] A` is a **von Neumann power quantization**
of weight `c : R` if it is a Dirac quantization satisfying `𝒬 (q_i ^ k) = (𝒬 q_i) ^ k` and
`𝒬 (p_i ^ k) = (𝒬 p_i) ^ k` for `k ∈ {2, 3}` on every canonical coordinate pair `i : ι`. -/
def IsVonNeumannPowerQuantization (c : R) (𝒬 : MvPolynomial (ι ⊕ ι) R →ₗ[R] A) : Prop :=
  IsDiracQuantization c 𝒬 ∧
    ∀ i : ι,
      𝒬 (X (Sum.inl i) ^ 2) = 𝒬 (X (Sum.inl i)) ^ 2 ∧
      𝒬 (X (Sum.inl i) ^ 3) = 𝒬 (X (Sum.inl i)) ^ 3 ∧
      𝒬 (X (Sum.inr i) ^ 2) = 𝒬 (X (Sum.inr i)) ^ 2 ∧
      𝒬 (X (Sum.inr i) ^ 3) = 𝒬 (X (Sum.inr i)) ^ 3

/-- Definitional unfolding of `PaperLib.MvPolynomial.IsVonNeumannPowerQuantization`. -/
theorem isVonNeumannPowerQuantization_def (c : R) (𝒬 : MvPolynomial (ι ⊕ ι) R →ₗ[R] A) :
    IsVonNeumannPowerQuantization c 𝒬 =
      (IsDiracQuantization c 𝒬 ∧
        ∀ i : ι,
          𝒬 (X (Sum.inl i) ^ 2) = 𝒬 (X (Sum.inl i)) ^ 2 ∧
          𝒬 (X (Sum.inl i) ^ 3) = 𝒬 (X (Sum.inl i)) ^ 3 ∧
          𝒬 (X (Sum.inr i) ^ 2) = 𝒬 (X (Sum.inr i)) ^ 2 ∧
          𝒬 (X (Sum.inr i) ^ 3) = 𝒬 (X (Sum.inr i)) ^ 3) := by
  rfl

/-- Characterization of `PaperLib.MvPolynomial.IsVonNeumannPowerQuantization`. -/
theorem isVonNeumannPowerQuantization_iff {c : R} {𝒬 : MvPolynomial (ι ⊕ ι) R →ₗ[R] A} :
    IsVonNeumannPowerQuantization c 𝒬 ↔
      IsDiracQuantization c 𝒬 ∧
        ∀ i : ι,
          𝒬 (X (Sum.inl i) ^ 2) = 𝒬 (X (Sum.inl i)) ^ 2 ∧
          𝒬 (X (Sum.inl i) ^ 3) = 𝒬 (X (Sum.inl i)) ^ 3 ∧
          𝒬 (X (Sum.inr i) ^ 2) = 𝒬 (X (Sum.inr i)) ^ 2 ∧
          𝒬 (X (Sum.inr i) ^ 3) = 𝒬 (X (Sum.inr i)) ^ 3 := by
  rfl

/-- Every von Neumann power quantization is in particular a Dirac quantization. -/
theorem IsVonNeumannPowerQuantization.toIsDiracQuantization {c : R}
    {𝒬 : MvPolynomial (ι ⊕ ι) R →ₗ[R] A} (h𝒬 : IsVonNeumannPowerQuantization c 𝒬) :
    IsDiracQuantization c 𝒬 :=
  h𝒬.1

/-- A von Neumann power quantization respects squares of coordinate generators `q_i`. -/
theorem IsVonNeumannPowerQuantization.map_X_inl_sq {c : R}
    {𝒬 : MvPolynomial (ι ⊕ ι) R →ₗ[R] A} (h𝒬 : IsVonNeumannPowerQuantization c 𝒬) (i : ι) :
    𝒬 (X (Sum.inl i) ^ 2) = 𝒬 (X (Sum.inl i)) ^ 2 :=
  (h𝒬.2 i).1

/-- A von Neumann power quantization respects cubes of coordinate generators `q_i`. -/
theorem IsVonNeumannPowerQuantization.map_X_inl_cube {c : R}
    {𝒬 : MvPolynomial (ι ⊕ ι) R →ₗ[R] A} (h𝒬 : IsVonNeumannPowerQuantization c 𝒬) (i : ι) :
    𝒬 (X (Sum.inl i) ^ 3) = 𝒬 (X (Sum.inl i)) ^ 3 :=
  (h𝒬.2 i).2.1

/-- A von Neumann power quantization respects squares of momentum generators `p_i`. -/
theorem IsVonNeumannPowerQuantization.map_X_inr_sq {c : R}
    {𝒬 : MvPolynomial (ι ⊕ ι) R →ₗ[R] A} (h𝒬 : IsVonNeumannPowerQuantization c 𝒬) (i : ι) :
    𝒬 (X (Sum.inr i) ^ 2) = 𝒬 (X (Sum.inr i)) ^ 2 :=
  (h𝒬.2 i).2.2.1

/-- A von Neumann power quantization respects cubes of momentum generators `p_i`. -/
theorem IsVonNeumannPowerQuantization.map_X_inr_cube {c : R}
    {𝒬 : MvPolynomial (ι ⊕ ι) R →ₗ[R] A} (h𝒬 : IsVonNeumannPowerQuantization c 𝒬) (i : ι) :
    𝒬 (X (Sum.inr i) ^ 3) = 𝒬 (X (Sum.inr i)) ^ 3 :=
  (h𝒬.2 i).2.2.2

/-- At `c = 0`, the classical identity map on `MvPolynomial (ι ⊕ ι) R` is a von Neumann power
quantization. -/
theorem isVonNeumannPowerQuantization_zero :
    IsVonNeumannPowerQuantization (0 : R)
      (LinearMap.id : MvPolynomial (ι ⊕ ι) R →ₗ[R] MvPolynomial (ι ⊕ ι) R) := by
  refine ⟨⟨rfl, fun f g ↦ ?_⟩, fun _ ↦ ⟨rfl, rfl, rfl, rfl⟩⟩
  rw [lie_def, zero_smul, LinearMap.id_apply, LinearMap.id_apply, mul_comm, sub_self]

private lemma smul_lie_smul (r s : R) (x y : A) : ⁅r • x, s • y⁆ = (r * s) • ⁅x, y⁆ := by
  rw [lie_def, lie_def, Algebra.smul_def, Algebra.smul_def, Algebra.smul_def, map_mul]
  have hsy : x * (algebraMap R A s * y) = algebraMap R A s * (x * y) := by
    rw [← mul_assoc, (Algebra.commutes s x).symm, mul_assoc]
  have hrx : y * (algebraMap R A r * x) = algebraMap R A r * (y * x) := by
    rw [← mul_assoc, (Algebra.commutes r y).symm, mul_assoc]
  calc
    (algebraMap R A r * x) * (algebraMap R A s * y) -
          (algebraMap R A s * y) * (algebraMap R A r * x)
        = algebraMap R A r * (x * (algebraMap R A s * y)) -
            algebraMap R A s * (y * (algebraMap R A r * x)) := by noncomm_ring
    _ = (algebraMap R A r * algebraMap R A s) * (x * y - y * x) := by
      have hsr :
          algebraMap R A s * (algebraMap R A r * (y * x)) =
            (algebraMap R A r * algebraMap R A s) * (y * x) := by
        rw [← mul_assoc, ← map_mul, mul_comm s r, map_mul]
      rw [hsy, hrx, hsr]
      noncomm_ring

private lemma lie_pow_of_bracket_eq {c : R} {𝒬 : MvPolynomial (ι ⊕ ι) R →ₗ[R] A}
    (hD : IsDiracQuantization c 𝒬) {f g h : MvPolynomial (ι ⊕ ι) R} {k : ℕ} {a b : ℕ}
    (hf : 𝒬 (f ^ a) = 𝒬 f ^ a) (hg : 𝒬 (g ^ b) = 𝒬 g ^ b)
    (hbr : darbouxBracket R ι (f ^ a) (g ^ b) = (k : MvPolynomial (ι ⊕ ι) R) * h) :
    ⁅𝒬 f ^ a, 𝒬 g ^ b⁆ = ((k : R) * c) • 𝒬 h := by
  calc
    ⁅𝒬 f ^ a, 𝒬 g ^ b⁆ = ⁅𝒬 (f ^ a), 𝒬 (g ^ b)⁆ := by rw [← hf, ← hg]
    _ = c • 𝒬 (darbouxBracket R ι (f ^ a) (g ^ b)) := hD.lie_apply (f ^ a) (g ^ b)
    _ = c • 𝒬 ((k : R) • h) := by
      rw [hbr]
      congr 2
      rw [Algebra.smul_def, algebraMap_eq, map_natCast]
    _ = ((k : R) * c) • 𝒬 h := by rw [map_smul, smul_smul, mul_comm c (k : R)]

/-- **Groenewold's torsion obstruction**: if `ι` has at least one coordinate index `i` and `𝒬` is a
von Neumann power quantization of weight `c : R` into `A`, then
`(36 : R) • algebraMap R A (c ^ 5) = 0`. -/
theorem groenewold_smul_pow_five_eq_zero (i : ι) {c : R}
    {𝒬 : MvPolynomial (ι ⊕ ι) R →ₗ[R] A} (h𝒬 : IsVonNeumannPowerQuantization c 𝒬) :
    (36 : R) • algebraMap R A (c ^ 5) = 0 := by
  let hD := h𝒬.toIsDiracQuantization
  let q : MvPolynomial (ι ⊕ ι) R := X (Sum.inl i)
  let p : MvPolynomial (ι ⊕ ι) R := X (Sum.inr i)
  let Q : A := 𝒬 q
  let P : A := 𝒬 p
  -- Step 1: deduce the Heisenberg relation `⁅Q, P⁆ = algebraMap R A c` and cubic commutators.
  have hQP : ⁅Q, P⁆ = algebraMap R A c := by
    change ⁅𝒬 q, 𝒬 p⁆ = algebraMap R A c
    rw [hD.lie_apply q p, darbouxBracket_X_inl_X_inr_self, hD.map_one,
      Algebra.algebraMap_eq_smul_one]
  have h32 : ⁅Q ^ 3, P ^ 2⁆ = ((6 : R) * c) • 𝒬 (q ^ 2 * p) :=
    lie_pow_of_bracket_eq hD (h𝒬.map_X_inl_cube i) (h𝒬.map_X_inr_sq i)
      (by simpa [mul_assoc] using darbouxBracket_cube_sq (R := R) i)
  have h23 : ⁅Q ^ 2, P ^ 3⁆ = ((6 : R) * c) • 𝒬 (q * p ^ 2) :=
    lie_pow_of_bracket_eq hD (h𝒬.map_X_inl_sq i) (h𝒬.map_X_inr_cube i)
      (by simpa [mul_assoc] using darbouxBracket_sq_cube (R := R) i)
  have h33 : ⁅Q ^ 3, P ^ 3⁆ = ((9 : R) * c) • 𝒬 (q ^ 2 * p ^ 2) :=
    lie_pow_of_bracket_eq hD (h𝒬.map_X_inl_cube i) (h𝒬.map_X_inr_cube i)
      (by simpa [mul_assoc] using darbouxBracket_cube_cube (R := R) i)
  -- Step 2: evaluate both cubic bracket combinations using `{q ^ 2 * p, q * p ^ 2}`.
  have hdouble :
      ⁅⁅Q ^ 3, P ^ 2⁆, ⁅Q ^ 2, P ^ 3⁆⁆ =
        (108 * c ^ 3) • 𝒬 (q ^ 2 * p ^ 2) := by
    rw [h32, h23, smul_lie_smul, hD.lie_apply (q ^ 2 * p) (q * p ^ 2)]
    have hbr : darbouxBracket R ι (q ^ 2 * p) (q * p ^ 2) = (3 : R) • (q ^ 2 * p ^ 2) := by
      rw [darbouxBracket_sq_mul_mul_sq, Algebra.smul_def, algebraMap_eq, map_ofNat]
      ring
    rw [hbr, map_smul, smul_smul, smul_smul]
    congr 1
    ring
  have htriple :
      (12 : R) • (algebraMap R A (c ^ 2) * ⁅Q ^ 3, P ^ 3⁆) =
        (108 * c ^ 3) • 𝒬 (q ^ 2 * p ^ 2) := by
    rw [h33, ← Algebra.smul_def (c ^ 2), smul_smul, smul_smul]
    congr 1
    ring
  -- Step 3: match against Groenewold's universal associative commutator identity.
  have hid := PaperLib.Ring.groenewold_commutator_identity hQP
  rw [hdouble, htriple, sub_self] at hid
  simpa [neg_smul] using hid.symm

/-- **Groenewold's no-go theorem**: over an integral domain `R` of characteristic zero and a
nontrivial `R`-torsion-free associative `R`-algebra `A`, when `ι` is nonempty and `c ≠ 0`, there
exists no von Neumann power quantization `MvPolynomial (ι ⊕ ι) R →ₗ[R] A` of weight `c`. -/
theorem not_exists_isVonNeumannPowerQuantization [Nonempty ι] [IsDomain R] [CharZero R]
    [Nontrivial A] [NoZeroSMulDivisors R A] {c : R} (hc : c ≠ 0) :
    ¬ ∃ 𝒬 : MvPolynomial (ι ⊕ ι) R →ₗ[R] A, IsVonNeumannPowerQuantization c 𝒬 := by
  rintro ⟨𝒬, h𝒬⟩
  obtain ⟨i⟩ := ‹Nonempty ι›
  have h0 := groenewold_smul_pow_five_eq_zero i h𝒬
  rw [Algebra.algebraMap_eq_smul_one, smul_smul] at h0
  rcases smul_eq_zero.mp h0 with h36 | h1
  · have h36ne : (36 : R) ≠ 0 := by norm_num
    exact False.elim (pow_ne_zero 5 hc (mul_eq_zero.mp h36 |>.resolve_left h36ne))
  · exact one_ne_zero h1

end GroenewoldObstruction

section KostantSouriauSharpness

variable (R ι : Type*) [CommRing R]

/-- The momentum Euler `R`-derivation `E = ∑ p_i ∂_{p_i}` on `MvPolynomial (ι ⊕ ι) R`, defined
universally via `mkDerivation` sending `q_i ↦ 0` and `p_i ↦ p_i` without finiteness assumptions on
`ι`. -/
noncomputable def momentumEulerDerivation :
    Derivation R (MvPolynomial (ι ⊕ ι) R) (MvPolynomial (ι ⊕ ι) R) :=
  mkDerivation R (Sum.elim (fun _ ↦ 0) fun i ↦ X (Sum.inr i))

/-- Definitional unfolding of `PaperLib.MvPolynomial.momentumEulerDerivation`. -/
theorem momentumEulerDerivation_def :
    momentumEulerDerivation R ι =
      mkDerivation R (Sum.elim (fun _ ↦ 0) fun i ↦ X (Sum.inr i)) := by
  rfl

@[simp, grind =]
theorem momentumEulerDerivation_X_inl (i : ι) :
    momentumEulerDerivation R ι (X (Sum.inl i)) = 0 := by
  simp [momentumEulerDerivation_def]

@[simp, grind =]
theorem momentumEulerDerivation_X_inr (i : ι) :
    momentumEulerDerivation R ι (X (Sum.inr i)) = X (Sum.inr i) := by
  simp [momentumEulerDerivation_def]

/-- Homogeneity identity for the Darboux Poisson bracket with respect to
`momentumEulerDerivation`: `{E f, g}_Darb + {f, E g}_Darb = E {f, g}_Darb + {f, g}_Darb`. -/
theorem darbouxBracket_momentumEulerDerivation_add (f g : MvPolynomial (ι ⊕ ι) R) :
    darbouxBracket R ι (momentumEulerDerivation R ι f) g +
        darbouxBracket R ι f (momentumEulerDerivation R ι g) =
      momentumEulerDerivation R ι (darbouxBracket R ι f g) + darbouxBracket R ι f g := by
  let hB := isPoissonBracket_darbouxBracket R ι
  let E := momentumEulerDerivation R ι
  -- Step 1: package the defect as an `R`-derivation in its second argument.
  let Dleft (u : MvPolynomial (ι ⊕ ι) R) :
      Derivation R (MvPolynomial (ι ⊕ ι) R) (MvPolynomial (ι ⊕ ι) R) :=
    { toLinearMap :=
        { toFun := fun v ↦
            darbouxBracket R ι (E u) v + darbouxBracket R ι u (E v) -
              E (darbouxBracket R ι u v) - darbouxBracket R ι u v
          map_add' := fun v₁ v₂ ↦ by
            simp only [map_add]
            ring
          map_smul' := fun r v ↦ by
            simp only [E.map_smul, map_smul, RingHom.id_apply, smul_sub, smul_add] }
      map_one_eq_zero' := by
        change darbouxBracket R ι (E u) 1 + darbouxBracket R ι u (E 1) -
            E (darbouxBracket R ι u 1) - darbouxBracket R ι u 1 = 0
        simp [hB.apply_one_right]
      leibniz' := fun a b ↦ by
        change darbouxBracket R ι (E u) (a * b) + darbouxBracket R ι u (E (a * b)) -
            E (darbouxBracket R ι u (a * b)) - darbouxBracket R ι u (a * b) =
          a • (darbouxBracket R ι (E u) b + darbouxBracket R ι u (E b) -
              E (darbouxBracket R ι u b) - darbouxBracket R ι u b) +
            b • (darbouxBracket R ι (E u) a + darbouxBracket R ι u (E a) -
              E (darbouxBracket R ι u a) - darbouxBracket R ι u a)
        simp only [Derivation.leibniz, map_add, hB.leibniz_right, smul_eq_mul]
        ring }
  suffices hzero : ∀ u v : MvPolynomial (ι ⊕ ι) R, Dleft u v = 0 by
    have hfg := hzero f g
    change darbouxBracket R ι (E f) g + darbouxBracket R ι f (E g) -
        E (darbouxBracket R ι f g) - darbouxBracket R ι f g = 0 at hfg
    linear_combination hfg
  -- Step 2: verify vanishing when `u = X i` by checking generators `X j`.
  have hgen_right : ∀ i : ι ⊕ ι, ∀ v : MvPolynomial (ι ⊕ ι) R, Dleft (X i) v = 0 := by
    intro i v
    refine Derivation.congr_fun (derivation_ext (D₁ := Dleft (X i)) (D₂ := 0) fun j ↦ ?_) v
    change darbouxBracket R ι (E (X i)) (X j) + darbouxBracket R ι (X i) (E (X j)) -
        E (darbouxBracket R ι (X i) (X j)) - darbouxBracket R ι (X i) (X j) = 0
    cases i with
    | inl a =>
      cases j with
      | inl b => simp [E]
      | inr b =>
        classical
        simp [E, darbouxBracket_X_inl_X_inr]
        split_ifs <;> simp
    | inr a =>
      cases j with
      | inl b =>
        classical
        have hba : darbouxBracket R ι (X (Sum.inr a)) (X (Sum.inl b)) =
            if a = b then -1 else 0 := by
          by_cases h : a = b
          · subst h; simp
          · simp [h, darbouxBracket_X_inr_X_inl_of_ne h]
        simp [E, hba]
        split_ifs <;> simp
      | inr b => simp [E]
  -- Step 3: conclude for arbitrary `u` via derivation uniqueness in the first argument.
  intro u v
  let Dright : Derivation R (MvPolynomial (ι ⊕ ι) R) (MvPolynomial (ι ⊕ ι) R) :=
    { toLinearMap :=
        { toFun := fun w ↦ Dleft w v
          map_add' := fun w₁ w₂ ↦ by
            change (darbouxBracket R ι (E (w₁ + w₂)) v +
                darbouxBracket R ι (w₁ + w₂) (E v) -
                E (darbouxBracket R ι (w₁ + w₂) v) -
                darbouxBracket R ι (w₁ + w₂) v) =
              (darbouxBracket R ι (E w₁) v + darbouxBracket R ι w₁ (E v) -
                  E (darbouxBracket R ι w₁ v) - darbouxBracket R ι w₁ v) +
                (darbouxBracket R ι (E w₂) v + darbouxBracket R ι w₂ (E v) -
                  E (darbouxBracket R ι w₂ v) - darbouxBracket R ι w₂ v)
            simp only [map_add, LinearMap.add_apply]
            ring
          map_smul' := fun r w ↦ by
            change (darbouxBracket R ι (E (r • w)) v +
                darbouxBracket R ι (r • w) (E v) -
                E (darbouxBracket R ι (r • w) v) -
                darbouxBracket R ι (r • w) v) =
              r • (darbouxBracket R ι (E w) v + darbouxBracket R ι w (E v) -
                E (darbouxBracket R ι w v) - darbouxBracket R ι w v)
            simp only [E.map_smul, map_smul, LinearMap.smul_apply, smul_sub, smul_add] }
      map_one_eq_zero' := by
        change darbouxBracket R ι (E 1) v + darbouxBracket R ι 1 (E v) -
            E (darbouxBracket R ι 1 v) - darbouxBracket R ι 1 v = 0
        simp [hB.apply_one_left]
      leibniz' := fun a b ↦ by
        change darbouxBracket R ι (E (a * b)) v + darbouxBracket R ι (a * b) (E v) -
            E (darbouxBracket R ι (a * b) v) - darbouxBracket R ι (a * b) v =
          a • (darbouxBracket R ι (E b) v + darbouxBracket R ι b (E v) -
              E (darbouxBracket R ι b v) - darbouxBracket R ι b v) +
            b • (darbouxBracket R ι (E a) v + darbouxBracket R ι a (E v) -
              E (darbouxBracket R ι a v) - darbouxBracket R ι a v)
        simp only [Derivation.leibniz, map_add, LinearMap.add_apply, hB.leibniz_left, smul_eq_mul]
        ring }
  exact Derivation.congr_fun
    (derivation_ext (D₁ := Dright) (D₂ := 0) fun i ↦ hgen_right i v) u

/-- The **Kostant–Souriau prequantization** operator map
`MvPolynomial (ι ⊕ ι) R →ₗ[R] Module.End R (MvPolynomial (ι ⊕ ι) R)` defined by
`f ↦ {f, ·}_Darb + mulLeft (f - E f)`, where `E = momentumEulerDerivation R ι`. -/
noncomputable def kostantSouriauPrequant :
    MvPolynomial (ι ⊕ ι) R →ₗ[R] Module.End R (MvPolynomial (ι ⊕ ι) R) where
  toFun f :=
    darbouxBracket R ι f + LinearMap.mulLeft R (f - momentumEulerDerivation R ι f)
  map_add' f g := by
    refine LinearMap.ext fun ψ ↦ ?_
    change darbouxBracket R ι (f + g) ψ + (f + g - momentumEulerDerivation R ι (f + g)) * ψ =
      (darbouxBracket R ι f ψ + (f - momentumEulerDerivation R ι f) * ψ) +
        (darbouxBracket R ι g ψ + (g - momentumEulerDerivation R ι g) * ψ)
    simp only [map_add, LinearMap.add_apply]
    ring
  map_smul' r f := by
    refine LinearMap.ext fun ψ ↦ ?_
    change darbouxBracket R ι (r • f) ψ + (r • f - momentumEulerDerivation R ι (r • f)) * ψ =
      r • (darbouxBracket R ι f ψ + (f - momentumEulerDerivation R ι f) * ψ)
    rw [map_smul, LinearMap.smul_apply, (momentumEulerDerivation R ι).map_smul]
    simp only [Algebra.smul_def, algebraMap_eq]
    ring

/-- Pointwise action of `PaperLib.MvPolynomial.kostantSouriauPrequant` on a polynomial `ψ`. -/
@[simp, grind =]
theorem kostantSouriauPrequant_apply (f ψ : MvPolynomial (ι ⊕ ι) R) :
    kostantSouriauPrequant R ι f ψ =
      darbouxBracket R ι f ψ + (f - momentumEulerDerivation R ι f) * ψ := by
  rfl

/-- **Kostant–Souriau sharpness theorem**: without imposing the cubic von Neumann power rule,
`kostantSouriauPrequant R ι` is an exact unital Dirac quantization of weight `1` on the entire
polynomial Poisson algebra `MvPolynomial (ι ⊕ ι) R`. -/
theorem isDiracQuantization_kostantSouriauPrequant :
    IsDiracQuantization (1 : R) (kostantSouriauPrequant R ι) := by
  let hB := isPoissonBracket_darbouxBracket R ι
  refine ⟨?_, fun f g ↦ ?_⟩
  · refine LinearMap.ext fun ψ ↦ ?_
    simp [kostantSouriauPrequant_apply, hB.apply_one_left]
  · refine LinearMap.ext fun ψ ↦ ?_
    rw [lie_def, one_smul]
    change kostantSouriauPrequant R ι f (kostantSouriauPrequant R ι g ψ) -
        kostantSouriauPrequant R ι g (kostantSouriauPrequant R ι f ψ) =
      kostantSouriauPrequant R ι (darbouxBracket R ι f g) ψ
    simp only [kostantSouriauPrequant_apply, map_add, map_sub, hB.leibniz_right]
    have hcomm :
        darbouxBracket R ι f (darbouxBracket R ι g ψ) -
            darbouxBracket R ι g (darbouxBracket R ι f ψ) =
          darbouxBracket R ι (darbouxBracket R ι f g) ψ := by
      have hc := Derivation.congr_fun (hB.commutator_hamiltonianDerivation f g) ψ
      simpa [Derivation.commutator_apply, hB.hamiltonianDerivation_apply] using hc
    have hE := darbouxBracket_momentumEulerDerivation_add R ι f g
    have hskew_Ef : darbouxBracket R ι g (momentumEulerDerivation R ι f) =
        -darbouxBracket R ι (momentumEulerDerivation R ι f) g := hB.skew _ _
    have hskew_fg : darbouxBracket R ι g f = -darbouxBracket R ι f g := hB.skew g f
    linear_combination (norm := ring) hcomm + ψ * (-hE - hskew_fg + hskew_Ef)

end KostantSouriauSharpness

end PaperLib.MvPolynomial
