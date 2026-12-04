module

public import PaperLib.Combinatorics.SymmetricFunction.SchurQ.PfaffianBasis
public import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
public import TauCeti.Algebra.DirectSum.Internal
public import TauCeti.RingTheory.MvPolynomial.WeightedHomogeneous

import Mathlib.RingTheory.OrzechProperty
import PaperLib.Combinatorics.Young.HookSum
import TauCeti.LinearAlgebra.Submodule.Independent

/-!
# Borel–Pragacz Presentation and Schur $Q$-Bases of Lagrangian Grassmannian Cohomology

For the complex Lagrangian Grassmannian $\mathrm{LG}(n, \mathbb{C}^{2n})$, symplectic self-duality
gives $R_n^{\mathrm{LG}}(R) = R[e_1, \dots, e_n] / \langle e_k^2 + 2 \sum_{a=1}^{n-k} (-1)^a
e_{k+a} e_{k-a} : 1 \le k \le n \rangle$ ($\deg e_k = k$). Over **every** commutative ring `R`,
this module constructs its graded presentation, squarefree basis, Hilbert polynomial, and
projected Pfaffian Schur $Q$-bases.

## Main definitions

* `PaperLib.AlgebraicTopology.lagrangianPolyGen`, `PaperLib.AlgebraicTopology.lagrangianRel`,
  `PaperLib.AlgebraicTopology.lagrangianIdeal`,
  `PaperLib.AlgebraicTopology.LagrangianCohomologyRing`,
  `PaperLib.AlgebraicTopology.lagrangianClass`: quadratic Borel–Pragacz generators, relation ideal,
  and cohomology ring.
* `PaperLib.AlgebraicTopology.lagrangianWeight`, `PaperLib.AlgebraicTopology.lagrangianGradedPiece`:
  half-cohomological weight grading.
* `PaperLib.AlgebraicTopology.lagrangianSquarefreeClass`,
  `PaperLib.AlgebraicTopology.lagrangianSquarefreeBasis`,
  `PaperLib.AlgebraicTopology.lagrangianGradedBasis`: squarefree monomial bases.
* `PaperLib.AlgebraicTopology.schurQToLagrangianRing`,
  `PaperLib.AlgebraicTopology.BoundedDistincts`,
  `PaperLib.AlgebraicTopology.lagrangianPfaffianBasisDegree`,
  `PaperLib.AlgebraicTopology.lagrangianPfaffianBasis`: Schur $Q$-specialization and projected
  Pfaffian Schur $Q$-bases.

## Main results

* `PaperLib.AlgebraicTopology.sum_antidiagonal_neg_one_pow_lagrangianClass_mul_eq_zero`,
  `PaperLib.AlgebraicTopology.isInternal_lagrangianGradedPiece`: universal alternating convolution
  vanishing and internal direct-sum grading.
* `PaperLib.AlgebraicTopology.finrank_lagrangianCohomologyRing`,
  `PaperLib.AlgebraicTopology.lagrangianGradedPiece_eq_bot_of_gt`,
  `PaperLib.AlgebraicTopology.sum_card_subset_weight_mul_X_pow`: free rank $2^n$, top-degree
  vanishing, and Hilbert polynomial $\prod_{k=1}^n (1 + q^k)$.
* `PaperLib.AlgebraicTopology.schurQToLagrangianRing_surjective`,
  `PaperLib.AlgebraicTopology.schurQToLagrangianRing_pfaffianSchurQ_eq_zero_of_lt_rowLen`:
  surjectivity and vanishing of $Q_\mu$ for $\mu_0 > n$.

## References

* A. Borel (1953), *Sur la cohomologie des espaces fibrés principaux et des espaces homogènes de
  groupes de Lie compacts*, Ann. of Math. 57 (1953), 115–207, doi:10.2307/1969728.
* P. Pragacz (1991), *Algebro-geometric applications of Schur $S$- and $Q$-polynomials*,
  Topics in Invariant Theory, LNM 1478, Springer, 130–191, doi:10.1007/bfb0083503.
* I. G. Macdonald (1995), *Symmetric Functions and Hall Polynomials*, 2nd ed., Oxford Univ. Press,
  doi:10.1093/oso/9780198534891.001.0001.
* W. Fulton (1997), *Young Tableaux with Applications to Representation Theory and Geometry*,
  Cambridge Univ. Press, ISBN 0-521-56724-6.
* J. W. Milnor and J. D. Stasheff (1974), *Characteristic Classes*, Princeton Univ. Press,
  doi:10.1515/9781400881826.
-/

public section

open scoped BigOperators Finset

namespace PaperLib.AlgebraicTopology

open MvPolynomial TauCeti
open Nat.Partition (distincts)
open YoungDiagram (ofPartition)

/-! ### Section 1: Quadratic Presentation and Universal Alternating Convolution Vanishing -/

section GeneratorsAndIdeal

variable (R : Type*) [CommRing R]

/-- The $r$-th polynomial Chern generator $e_r^{\mathrm{pol}} \in R[x_0, \dots, x_{n-1}]$:
$1$ for $r = 0$, $X\langle r - 1, \dots \rangle$ for $1 \le r \le n$, and $0$ otherwise. -/
@[expose]
noncomputable def lagrangianPolyGen (n : ℕ) (r : ℤ) : MvPolynomial (Fin n) R :=
  if r = 0 then 1
  else if hr : 1 ≤ r ∧ r ≤ n then MvPolynomial.X ⟨r.toNat - 1, by omega⟩ else 0

/-- Definitional unfolding of `PaperLib.AlgebraicTopology.lagrangianPolyGen`. -/
theorem lagrangianPolyGen_def (n : ℕ) (r : ℤ) :
    lagrangianPolyGen R n r =
      if r = 0 then 1
      else if hr : 1 ≤ r ∧ r ≤ n then MvPolynomial.X ⟨r.toNat - 1, by omega⟩ else 0 := rfl

@[simp, grind =] theorem lagrangianPolyGen_zero (n : ℕ) : lagrangianPolyGen R n 0 = 1 := by
  rw [lagrangianPolyGen_def, ite_eq_left rfl]

@[simp] theorem lagrangianPolyGen_of_neg (n : ℕ) {r : ℤ} (hr : r < 0) :
    lagrangianPolyGen R n r = 0 := by
  rw [lagrangianPolyGen_def, ite_eq_right hr.ne, dite_eq_right (by omega)]

theorem lagrangianPolyGen_of_gt (n : ℕ) {r : ℤ} (hr : (n : ℤ) < r) :
    lagrangianPolyGen R n r = 0 := by
  rw [lagrangianPolyGen_def, ite_eq_right (by omega), dite_eq_right (by omega)]

theorem lagrangianPolyGen_coe_fin {n : ℕ} (i : Fin n) :
    lagrangianPolyGen R n (i.val + 1) = MvPolynomial.X i := by
  rw [lagrangianPolyGen_def, ite_eq_right (by omega), dite_eq_left (by omega)]
  exact congrArg MvPolynomial.X (Fin.ext (by simp))

/-- The $i$-th quadratic Lagrangian relation polynomial ($k = i + 1$):
$x_i^2 + 2 \sum_{a=1}^{n-k} (-1)^a e_{k+a}^{\mathrm{pol}} e_{k-a}^{\mathrm{pol}}$. -/
@[expose] noncomputable def lagrangianRel (n : ℕ) (i : Fin n) : MvPolynomial (Fin n) R :=
  MvPolynomial.X i ^ 2 + (2 : R) • ∑ a ∈ Finset.Icc 1 (n - (i.val + 1)),
    (-1 : R) ^ a • (lagrangianPolyGen R n ((i.val + 1 + a : ℕ) : ℤ) *
      lagrangianPolyGen R n ((i.val + 1 : ℤ) - a))

theorem lagrangianRel_def (n : ℕ) (i : Fin n) :
    lagrangianRel R n i = MvPolynomial.X i ^ 2 + (2 : R) • ∑ a ∈ Finset.Icc 1 (n - (i.val + 1)),
      (-1 : R) ^ a • (lagrangianPolyGen R n ((i.val + 1 + a : ℕ) : ℤ) *
        lagrangianPolyGen R n ((i.val + 1 : ℤ) - a)) := rfl

/-- The Lagrangian relation ideal $I_n^{\mathrm{LG}}(R) \subseteq R[x_0, \dots, x_{n-1}]$. -/
@[expose] noncomputable def lagrangianIdeal (n : ℕ) : Ideal (MvPolynomial (Fin n) R) :=
  Ideal.span (Set.range (lagrangianRel R n))

theorem lagrangianIdeal_def (n : ℕ) :
    lagrangianIdeal R n = Ideal.span (Set.range (lagrangianRel R n)) := rfl

theorem lagrangianRel_mem_lagrangianIdeal (n : ℕ) (i : Fin n) :
    lagrangianRel R n i ∈ lagrangianIdeal R n := Ideal.subset_span ⟨i, rfl⟩

/-- The **Lagrangian Grassmannian cohomology presentation algebra**
$R_n^{\mathrm{LG}}(R) = R[x_0, \dots, x_{n-1}] / I_n^{\mathrm{LG}}(R)$. -/
abbrev LagrangianCohomologyRing (n : ℕ) : Type _ := MvPolynomial (Fin n) R ⧸ lagrangianIdeal R n

/-- The $r$-th characteristic class $e_r \in R_n^{\mathrm{LG}}(R)$. -/
@[expose] noncomputable def lagrangianClass (n : ℕ) (r : ℤ) : LagrangianCohomologyRing R n :=
  Ideal.Quotient.mk (lagrangianIdeal R n) (lagrangianPolyGen R n r)

theorem lagrangianClass_def (n : ℕ) (r : ℤ) :
    lagrangianClass R n r = Ideal.Quotient.mk (lagrangianIdeal R n) (lagrangianPolyGen R n r) := rfl

@[simp, grind =] theorem lagrangianClass_zero (n : ℕ) : lagrangianClass R n 0 = 1 := by
  rw [lagrangianClass_def, lagrangianPolyGen_zero, map_one]

@[simp] theorem lagrangianClass_of_neg (n : ℕ) {r : ℤ} (hr : r < 0) :
    lagrangianClass R n r = 0 := by
  rw [lagrangianClass_def, lagrangianPolyGen_of_neg R n hr, map_zero]

@[simp] theorem lagrangianClass_of_gt (n : ℕ) {r : ℤ} (hr : (n : ℤ) < r) :
    lagrangianClass R n r = 0 := by
  rw [lagrangianClass_def, lagrangianPolyGen_of_gt R n hr, map_zero]

/-- Defining quadratic relation $e_k^2 + 2 \sum_{a=1}^{n-k} (-1)^a e_{k+a} e_{k-a} = 0$ in
`LagrangianCohomologyRing R n` for $1 \le k \le n$. -/
theorem lagrangianClass_sq_add_two_sum_eq_zero (n : ℕ) {k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    lagrangianClass R n k ^ 2 +
      (2 : R) • ∑ a ∈ Finset.Icc 1 (n - k),
        (-1 : R) ^ a • (lagrangianClass R n ((k + a : ℕ) : ℤ) *
          lagrangianClass R n ((k : ℤ) - a)) = 0 := by
  let i : Fin n := ⟨k - 1, by omega⟩
  have hi : i.val + 1 = k := by simp [i]; omega
  have hiz : (i.val : ℤ) + 1 = k := by exact_mod_cast hi
  have h0 : Ideal.Quotient.mk (lagrangianIdeal R n) (lagrangianRel R n i) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (lagrangianRel_mem_lagrangianIdeal R n i)
  rw [lagrangianRel_def, ← lagrangianPolyGen_coe_fin R i, hi, hiz, map_add, map_pow,
    ← Ideal.Quotient.mkₐ_eq_mk R, map_smul, map_sum] at h0
  simpa only [Ideal.Quotient.mkₐ_eq_mk, map_smul, map_mul, lagrangianClass_def] using h0

private theorem sum_antidiagonal_polyGen_mem_lagrangianIdeal (n : ℕ) {m : ℕ} (hm : 1 ≤ m) :
    ∑ x ∈ Finset.antidiagonal m,
      (-1 : R) ^ x.1 •
        (lagrangianPolyGen R n x.1 * lagrangianPolyGen R n x.2) ∈ lagrangianIdeal R n := by
  rcases Nat.even_or_odd m with ⟨k, rfl⟩ | ⟨q, rfl⟩
  · have _hk1 : 1 ≤ k := by omega
    by_cases hkn : k ≤ n
    · let i : Fin n := ⟨k - 1, by omega⟩
      have hi : i.val + 1 = k := by simp [i]; omega
      have hiz : (i.val : ℤ) + 1 = k := by exact_mod_cast hi
      let t : ℕ → MvPolynomial (Fin n) R := fun r ↦
        (-1 : R) ^ r • (lagrangianPolyGen R n r * lagrangianPolyGen R n ((2 * k - r : ℕ) : ℤ))
      rw [show k + k = 2 * k by omega,
        Finset.Nat.sum_antidiagonal_eq_sum_range_succ
          (fun a b ↦ (-1 : R) ^ a • (lagrangianPolyGen R n a * lagrangianPolyGen R n b))]
      change ∑ r ∈ Finset.range (2 * k + 1), t r ∈ lagrangianIdeal R n
      have hsplit : ∑ r ∈ Finset.range (2 * k + 1), t r =
          (∑ r ∈ Finset.Ico 0 k, t r) + t k + ∑ r ∈ Finset.Ico (k + 1) (2 * k + 1), t r := by
        rw [← Nat.Ico_zero_eq_range,
          ← Finset.sum_Ico_consecutive _ (by omega : 0 ≤ k + 1) (by omega : k + 1 ≤ 2 * k + 1),
          ← Finset.sum_Ico_consecutive _ (by omega : 0 ≤ k) (by omega : k ≤ k + 1),
          Nat.Ico_succ_singleton k, Finset.sum_singleton]
      have hleft : ∑ r ∈ Finset.Ico 0 k, t r = ∑ a ∈ Finset.Icc 1 k, (-1 : R) ^ (k - a) •
          (lagrangianPolyGen R n ((k + a : ℕ) : ℤ) * lagrangianPolyGen R n ((k : ℤ) - a)) := by
        refine Finset.sum_bij (fun r _ ↦ k - r)
          (fun r hr ↦ by
            have := Finset.mem_Ico.mp hr; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
          (fun r₁ hr₁ r₂ hr₂ h ↦ by
            have := Finset.mem_Ico.mp hr₁; have := Finset.mem_Ico.mp hr₂; omega)
          (fun a ha ↦ by
            have := Finset.mem_Icc.mp ha
            exact ⟨k - a, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩)
          (fun r hr ↦ by
            have := Finset.mem_Ico.mp hr; dsimp only [t]
            rw [show k - (k - r) = r by omega, show 2 * k - r = k + (k - r) by omega,
              show ((r : ℕ) : ℤ) = (k : ℤ) - (k - r : ℕ) by omega, mul_comm])
      have hright : ∑ r ∈ Finset.Ico (k + 1) (2 * k + 1), t r =
          ∑ a ∈ Finset.Icc 1 k, (-1 : R) ^ (k + a) •
            (lagrangianPolyGen R n ((k + a : ℕ) : ℤ) * lagrangianPolyGen R n ((k : ℤ) - a)) := by
        refine Finset.sum_bij (fun r _ ↦ r - k)
          (fun r hr ↦ by
            have := Finset.mem_Ico.mp hr; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
          (fun r₁ hr₁ r₂ hr₂ h ↦ by
            have := Finset.mem_Ico.mp hr₁; have := Finset.mem_Ico.mp hr₂; omega)
          (fun a ha ↦ by
            have := Finset.mem_Icc.mp ha
            exact ⟨k + a, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩)
          (fun r hr ↦ by
            have := Finset.mem_Ico.mp hr; dsimp only [t]
            rw [show k + (r - k) = r by omega,
              show ((2 * k - r : ℕ) : ℤ) = (k : ℤ) - (r - k : ℕ) by omega])
      have htk : t k = (-1 : R) ^ k • MvPolynomial.X i ^ 2 := by
        dsimp only [t]
        rw [show 2 * k - k = k by omega, show (k : ℤ) = i.val + 1 by omega,
          lagrangianPolyGen_coe_fin, sq]
      have hsign : ∀ {a : ℕ}, a ≤ k → (-1 : R) ^ (k - a) = (-1 : R) ^ (k + a) := fun {a} hak ↦ by
        calc (-1 : R) ^ (k - a)
            = (-1 : R) ^ (k - a) * ((-1 : R) ^ 2) ^ a := by rw [neg_one_sq, one_pow, mul_one]
          _ = (-1 : R) ^ (k + a) := by
                rw [← pow_mul, ← pow_add, show k - a + 2 * a = k + a by omega]
      have hcomb : (∑ r ∈ Finset.Ico 0 k, t r) + ∑ r ∈ Finset.Ico (k + 1) (2 * k + 1), t r =
          (-1 : R) ^ k • (2 : R) • ∑ a ∈ Finset.Icc 1 (n - k),
            (-1 : R) ^ a •
              (lagrangianPolyGen R n ((k + a : ℕ) : ℤ) * lagrangianPolyGen R n ((k : ℤ) - a)) := by
        rw [hleft, hright, ← Finset.sum_add_distrib]
        have hpair : ∑ a ∈ Finset.Icc 1 k,
            ((-1 : R) ^ (k - a) • (lagrangianPolyGen R n ((k + a : ℕ) : ℤ) *
                lagrangianPolyGen R n ((k : ℤ) - a)) +
              (-1 : R) ^ (k + a) • (lagrangianPolyGen R n ((k + a : ℕ) : ℤ) *
                lagrangianPolyGen R n ((k : ℤ) - a))) =
            (-1 : R) ^ k • (2 : R) • ∑ a ∈ Finset.Icc 1 k,
              (-1 : R) ^ a • (lagrangianPolyGen R n ((k + a : ℕ) : ℤ) *
                lagrangianPolyGen R n ((k : ℤ) - a)) := by
          rw [Finset.smul_sum, Finset.smul_sum]
          refine Finset.sum_congr rfl fun a ha ↦ ?_
          have hak := (Finset.mem_Icc.mp ha).2
          rw [hsign hak, ← two_smul R, pow_add, mul_smul ((-1 : R) ^ k) ((-1 : R) ^ a),
            smul_comm (2 : R) ((-1 : R) ^ k)]
        rw [hpair]
        congr 2
        by_cases hle : k ≤ n - k
        · refine Finset.sum_subset (Finset.Icc_subset_Icc_right hle) fun a ha hnot ↦ ?_
          have hgt : k < a := by simp only [Finset.mem_Icc] at ha hnot; omega
          rw [lagrangianPolyGen_of_neg R n (r := (k : ℤ) - a) (by omega), mul_zero, smul_zero]
        · symm
          refine Finset.sum_subset (Finset.Icc_subset_Icc_right (by omega)) fun a ha hnot ↦ ?_
          have hgt : n < k + a := by simp only [Finset.mem_Icc] at ha hnot; omega
          rw [lagrangianPolyGen_of_gt R n (by exact_mod_cast hgt), zero_mul, smul_zero]
      have htot : ∑ r ∈ Finset.range (2 * k + 1), t r = (-1 : R) ^ k • lagrangianRel R n i := by
        rw [hsplit, add_right_comm, hcomb, htk, add_comm, ← smul_add, lagrangianRel_def, hi, hiz]
      rw [htot, Algebra.smul_def]
      exact Ideal.mul_mem_left _ _ (lagrangianRel_mem_lagrangianIdeal R n i)
    · have hzero : ∑ x ∈ Finset.antidiagonal (k + k),
          (-1 : R) ^ x.1 • (lagrangianPolyGen R n x.1 * lagrangianPolyGen R n x.2) = 0 := by
        refine Finset.sum_eq_zero fun x hx ↦ ?_
        have hsum := Finset.mem_antidiagonal.mp hx
        rcases lt_or_ge n x.1 with hx1 | hx1
        · rw [lagrangianPolyGen_of_gt R n (by exact_mod_cast hx1), zero_mul, smul_zero]
        · have hx2 : n < x.2 := by omega
          rw [lagrangianPolyGen_of_gt R n (r := x.2) (by exact_mod_cast hx2), mul_zero, smul_zero]
      rw [hzero]
      exact Ideal.zero_mem _
  · have hzero : ∑ x ∈ Finset.antidiagonal (2 * q + 1),
        (-1 : R) ^ x.1 • (lagrangianPolyGen R n x.1 * lagrangianPolyGen R n x.2) = 0 := by
      rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ
        (fun a b ↦ (-1 : R) ^ a • (lagrangianPolyGen R n a * lagrangianPolyGen R n b)),
        show (2 * q + 1).succ = (q + 1) + (q + 1) by omega, Finset.sum_range_add]
      have hflip := Finset.sum_range_reflect (fun r ↦ (-1 : R) ^ (q + 1 + r) •
        (lagrangianPolyGen R n (q + 1 + r : ℕ) *
          lagrangianPolyGen R n (2 * q + 1 - (q + 1 + r) : ℕ))) (q + 1)
      rw [← hflip, ← Finset.sum_add_distrib]
      refine Finset.sum_eq_zero fun r hr ↦ ?_
      have hrq : r ≤ q := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
      rw [show q + 1 + (q + 1 - 1 - r) = 2 * q + 1 - r by omega,
        show 2 * q + 1 - (2 * q + 1 - r) = r by omega]
      have hneg : (-1 : R) ^ (2 * q + 1 - r) = -((-1 : R) ^ r) := by
        calc (-1 : R) ^ (2 * q + 1 - r)
            = (-1 : R) ^ (2 * q + 1 - r) * ((-1 : R) ^ r * (-1 : R) ^ r) := by
                rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, mul_one]
          _ = ((-1 : R) ^ (2 * q + 1 - r) * (-1 : R) ^ r) * (-1 : R) ^ r := by ring
          _ = -((-1 : R) ^ r) := by
                rw [← pow_add, show 2 * q + 1 - r + r = 2 * q + 1 by omega, pow_succ, pow_mul,
                  neg_one_sq, one_pow, one_mul, neg_one_mul]
      rw [hneg, mul_comm (lagrangianPolyGen R n (2 * q + 1 - r : ℕ)), neg_smul, add_neg_cancel]
    rw [hzero]
    exact Ideal.zero_mem _

/-- **Universal alternating convolution vanishing**: $\sum_{r + s = m} (-1)^r e_r e_s = 0$ in
`LagrangianCohomologyRing R n` for every $m \ge 1$ over every commutative ring `R`. -/
@[simp]
theorem sum_antidiagonal_neg_one_pow_lagrangianClass_mul_eq_zero (n : ℕ) {m : ℕ} (hm : 1 ≤ m) :
    ∑ x ∈ Finset.antidiagonal m,
      (-1 : R) ^ x.1 • (lagrangianClass R n x.1 * lagrangianClass R n x.2) = 0 := by
  have h0 : Ideal.Quotient.mk (lagrangianIdeal R n)
      (∑ x ∈ Finset.antidiagonal m,
        (-1 : R) ^ x.1 • (lagrangianPolyGen R n x.1 * lagrangianPolyGen R n x.2)) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (sum_antidiagonal_polyGen_mem_lagrangianIdeal R n hm)
  rw [← Ideal.Quotient.mkₐ_eq_mk R, map_sum] at h0
  simpa only [Ideal.Quotient.mkₐ_eq_mk, map_smul, map_mul, lagrangianClass_def] using h0

end GeneratorsAndIdeal

/-- Extensionality for $R$-algebra homomorphisms out of `LagrangianCohomologyRing R n`. -/
theorem lagrangianCohomologyRing_algHom_ext {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
    {n : ℕ} {f g : LagrangianCohomologyRing R n →ₐ[R] S}
    (h : ∀ i : Fin n, f (lagrangianClass R n (i.val + 1)) = g (lagrangianClass R n (i.val + 1))) :
    f = g := by
  ext x; obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
  rw [← Ideal.Quotient.mkₐ_eq_mk R]
  refine DFunLike.congr_fun (MvPolynomial.algHom_ext ?_ :
    f.comp (Ideal.Quotient.mkₐ R (lagrangianIdeal R n)) =
      g.comp (Ideal.Quotient.mkₐ R (lagrangianIdeal R n))) p
  intro i
  simpa [AlgHom.comp_apply, lagrangianClass_def, lagrangianPolyGen_coe_fin] using h i

/-! ### Section 2: Half-Cohomological Weight Grading and Internal Direct-Sum Decomposition -/

section WeightedGrading

/-- Half-cohomological variable weights $w_n(i) = i + 1$ on `Fin n`. -/
@[expose]
def lagrangianWeight (n : ℕ) : Fin n → ℕ := fun i ↦ i.val + 1

theorem lagrangianWeight_def (n : ℕ) : lagrangianWeight n = fun i ↦ i.val + 1 := rfl

@[simp, grind =]
theorem lagrangianWeight_apply (n : ℕ) (i : Fin n) : lagrangianWeight n i = i.val + 1 := rfl

variable (R : Type*) [CommRing R]

theorem isWeightedHomogeneous_lagrangianPolyGen (n : ℕ) {r : ℤ} (hr : 0 ≤ r) :
    (lagrangianPolyGen R n r).IsWeightedHomogeneous (lagrangianWeight n) r.toNat := by
  rw [lagrangianPolyGen_def]; split_ifs with h0 hn
  · subst h0; simp [isWeightedHomogeneous_one]
  · let j : Fin n := ⟨r.toNat - 1, by omega⟩
    have hx := isWeightedHomogeneous_X R (lagrangianWeight n) j
    have hw : lagrangianWeight n j = r.toNat := by rw [lagrangianWeight_apply]; simp [j]; omega
    rwa [hw] at hx
  · exact isWeightedHomogeneous_zero _ _ _

private theorem isWeightedHomogeneous_smul_ring {n d : ℕ} (c : R)
    {p : MvPolynomial (Fin n) R} (hp : p.IsWeightedHomogeneous (lagrangianWeight n) d) :
    (c • p).IsWeightedHomogeneous (lagrangianWeight n) d :=
  (MvPolynomial.weightedHomogeneousSubmodule R (lagrangianWeight n) d).smul_mem c hp

/-- Each quadratic relation `lagrangianRel R n i` is weighted homogeneous of degree $2(i + 1)$. -/
theorem isWeightedHomogeneous_lagrangianRel (n : ℕ) (i : Fin n) :
    (lagrangianRel R n i).IsWeightedHomogeneous (lagrangianWeight n) (2 * (i.val + 1)) := by
  rw [lagrangianRel_def]
  refine IsWeightedHomogeneous.add ?_ (isWeightedHomogeneous_smul_ring R _ ?_)
  · rw [sq, show 2 * (i.val + 1) = lagrangianWeight n i + lagrangianWeight n i by
      rw [lagrangianWeight_apply]; omega]
    exact (isWeightedHomogeneous_X R (lagrangianWeight n) i).mul
      (isWeightedHomogeneous_X R (lagrangianWeight n) i)
  · refine IsWeightedHomogeneous.sum _ _ (2 * (i.val + 1)) fun a _ ↦ ?_
    refine isWeightedHomogeneous_smul_ring R _ ?_
    by_cases hak : a ≤ i.val + 1
    · have h1 := isWeightedHomogeneous_lagrangianPolyGen R n
        (r := ((i.val + 1 + a : ℕ) : ℤ)) (Int.natCast_nonneg _)
      have h2 := isWeightedHomogeneous_lagrangianPolyGen R n
        (r := (i.val + 1 : ℤ) - a) (by omega)
      rw [Int.toNat_natCast] at h1
      rw [show ((i.val + 1 : ℤ) - a).toNat = i.val + 1 - a by omega] at h2
      rw [show 2 * (i.val + 1) = (i.val + 1 + a) + (i.val + 1 - a) by omega]
      exact h1.mul h2
    · rw [lagrangianPolyGen_of_neg R n (r := (i.val + 1 : ℤ) - a) (by omega), mul_zero]
      exact isWeightedHomogeneous_zero _ _ _

/-- `lagrangianIdeal R n` is homogeneous with respect to `lagrangianWeight n`. -/
theorem lagrangianIdeal_isHomogeneous (n : ℕ) :
    let _ := MvPolynomial.weightedGradedAlgebra (R := R) (w := lagrangianWeight n)
    (lagrangianIdeal R n).IsHomogeneous
      (MvPolynomial.weightedHomogeneousSubmodule R (lagrangianWeight n)) := by
  let _ := MvPolynomial.weightedGradedAlgebra (R := R) (w := lagrangianWeight n)
  rw [lagrangianIdeal_def]
  refine Ideal.homogeneous_span _ _ ?_
  rintro _ ⟨i, rfl⟩; exact ⟨2 * (i.val + 1), isWeightedHomogeneous_lagrangianRel R n i⟩

/-- The weight-$d$ homogeneous component of `LagrangianCohomologyRing R n`. -/
@[expose]
noncomputable def lagrangianGradedPiece (n d : ℕ) : Submodule R (LagrangianCohomologyRing R n) :=
  (MvPolynomial.weightedHomogeneousSubmodule R (lagrangianWeight n) d).map
    (Ideal.Quotient.mkₐ R (lagrangianIdeal R n)).toLinearMap

theorem lagrangianGradedPiece_def (n d : ℕ) :
    lagrangianGradedPiece R n d =
      (MvPolynomial.weightedHomogeneousSubmodule R (lagrangianWeight n) d).map
        (Ideal.Quotient.mkₐ R (lagrangianIdeal R n)).toLinearMap := rfl

theorem mem_lagrangianGradedPiece_iff {n d : ℕ} {x : LagrangianCohomologyRing R n} :
    x ∈ lagrangianGradedPiece R n d ↔
      ∃ p : MvPolynomial (Fin n) R,
        p.IsWeightedHomogeneous (lagrangianWeight n) d ∧
          Ideal.Quotient.mk (lagrangianIdeal R n) p = x := by
  simp [lagrangianGradedPiece_def]

theorem lagrangianClass_mem_lagrangianGradedPiece (n : ℕ) {r : ℤ} (hr : 0 ≤ r) :
    lagrangianClass R n r ∈ lagrangianGradedPiece R n r.toNat :=
  (mem_lagrangianGradedPiece_iff R).mpr
    ⟨lagrangianPolyGen R n r, isWeightedHomogeneous_lagrangianPolyGen R n hr, rfl⟩

instance instGradedMonoidLagrangianGradedPiece (n : ℕ) :
    SetLike.GradedMonoid (lagrangianGradedPiece R n) where
  one_mem := (mem_lagrangianGradedPiece_iff R).mpr ⟨1, isWeightedHomogeneous_one R _, map_one _⟩
  mul_mem {i j} _ _ hx hy := by
    obtain ⟨p, hp, rfl⟩ := (mem_lagrangianGradedPiece_iff R).mp hx
    obtain ⟨q, hq, rfl⟩ := (mem_lagrangianGradedPiece_iff R).mp hy
    exact (mem_lagrangianGradedPiece_iff R).mpr ⟨p * q, hp.mul hq, map_mul _ p q⟩

/-- **Internal direct-sum weight grading of `LagrangianCohomologyRing R n`**. -/
theorem isInternal_lagrangianGradedPiece (n : ℕ) :
    DirectSum.IsInternal (lagrangianGradedPiece R n) := by
  let _ := MvPolynomial.weightedGradedAlgebra (R := R) (w := lagrangianWeight n)
  let W := MvPolynomial.weightedHomogeneousSubmodule R (lagrangianWeight n)
  let q := (Ideal.Quotient.mkₐ R (lagrangianIdeal R n)).toLinearMap
  have hW : DirectSum.IsInternal W := DirectSum.Decomposition.isInternal W
  have hI : (lagrangianIdeal R n).IsHomogeneous W := lagrangianIdeal_isHomogeneous R n
  refine DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top ?_ ?_
  · refine _root_.iSupIndep.map_of_ker_inf_iSup_le hW.submodule_iSupIndep q ?_
    intro p hp
    have hker : p ∈ lagrangianIdeal R n := by
      have hp' := LinearMap.mem_ker.mp hp.1
      change Ideal.Quotient.mk (lagrangianIdeal R n) p = 0 at hp'
      exact Ideal.Quotient.eq_zero_iff_mem.mp hp'
    rw [← MvPolynomial.sum_weightedHomogeneousComponent (lagrangianWeight n) p,
      finsum_eq_sum _ (MvPolynomial.weightedHomogeneousComponent_finsupp p)]
    refine Submodule.sum_mem _ fun d _ ↦ Submodule.mem_iSup_of_mem d ⟨?_, ?_⟩
    · rw [SetLike.mem_coe, LinearMap.mem_ker]
      change Ideal.Quotient.mk (lagrangianIdeal R n)
        (MvPolynomial.weightedHomogeneousComponent (lagrangianWeight n) d p) = 0
      exact Ideal.Quotient.eq_zero_iff_mem.mpr
        (MvPolynomial.weightedHomogeneousComponent_mem_of_mem R (lagrangianWeight n) hI hker d)
    · exact MvPolynomial.weightedHomogeneousComponent_mem (lagrangianWeight n) p d
  · have hpie : lagrangianGradedPiece R n = fun d ↦ (W d).map q := funext fun d ↦ rfl
    rw [hpie, ← Submodule.map_iSup, hW.submodule_iSup_eq_top, Submodule.map_top,
      LinearMap.range_eq_top]
    exact Ideal.Quotient.mk_surjective

noncomputable instance instGradedAlgebraLagrangianGradedPiece (n : ℕ) :
    GradedAlgebra (lagrangianGradedPiece R n) :=
  (isInternal_lagrangianGradedPiece R n).gradedAlgebra

end WeightedGrading

/-! ### Section 3: Parabolic Rewriting, Free Squarefree Basis, and Hilbert Polynomial -/

section SquarefreeBasis

private def lagParabolicWeight (n : ℕ) (i : Fin n) : ℕ :=
  (n + 1) * (i.val + 1) - (i.val + 1) ^ 2

private def lagExpWeight (n : ℕ) (c : Fin n →₀ ℕ) : ℕ :=
  c.sum fun i m ↦ m * lagParabolicWeight n i

private theorem lagExpWeight_add (n : ℕ) (c₁ c₂ : Fin n →₀ ℕ) :
    lagExpWeight n (c₁ + c₂) = lagExpWeight n c₁ + lagExpWeight n c₂ :=
  Finsupp.sum_add_index' (fun _ ↦ Nat.zero_mul _) (fun _ _ _ ↦ Nat.add_mul _ _ _)

private theorem lagExpWeight_single (n : ℕ) (i : Fin n) (m : ℕ) :
    lagExpWeight n (Finsupp.single i m) = m * lagParabolicWeight n i :=
  Finsupp.sum_single_index (Nat.zero_mul _)

private def lagTailRange (n : ℕ) (i : Fin n) : Finset ℕ :=
  Finset.Icc 1 (min (i.val + 1) (n - (i.val + 1)))

private theorem X_eq_monomial_one (R : Type*) [CommRing R] {n : ℕ} (u : Fin n) :
    (MvPolynomial.X u : MvPolynomial (Fin n) R) = MvPolynomial.monomial (Finsupp.single u 1) 1 := by
  simp [MvPolynomial.X]

private theorem monomial_eq_smul_one {R : Type*} [CommRing R] {n : ℕ} (c : Fin n →₀ ℕ) (r : R) :
    MvPolynomial.monomial c r = r • MvPolynomial.monomial c (1 : R) := by
  rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one]

private theorem monomial_add_one (R : Type*) [CommRing R] {n : ℕ} (c₁ c₂ : Fin n →₀ ℕ) :
    MvPolynomial.monomial (c₁ + c₂) (1 : R) =
      MvPolynomial.monomial c₁ 1 * MvPolynomial.monomial c₂ 1 := by
  rw [MvPolynomial.monomial_mul_monomial, mul_one]

private noncomputable def lagTailExp {n : ℕ} (i : Fin n) (a : ℕ)
    (ha : a ∈ lagTailRange n i) : Fin n →₀ ℕ :=
  if hlt : a < i.val + 1 then
    Finsupp.single ⟨i.val + 1 + a - 1, by
      have := (Finset.mem_Icc.mp ha).1; have := (Finset.mem_Icc.mp ha).2; omega⟩ 1 +
      Finsupp.single ⟨i.val + 1 - a - 1, by omega⟩ 1
  else
    Finsupp.single ⟨i.val + 1 + a - 1, by
      have := (Finset.mem_Icc.mp ha).1; have := (Finset.mem_Icc.mp ha).2; omega⟩ 1

private theorem monomial_lagTailExp (R : Type*) [CommRing R] {n : ℕ} (i : Fin n) (a : ℕ)
    (ha : a ∈ lagTailRange n i) :
    MvPolynomial.monomial (lagTailExp i a ha) (1 : R) =
      lagrangianPolyGen R n ((i.val + 1 + a : ℕ) : ℤ) *
        lagrangianPolyGen R n ((i.val + 1 : ℤ) - a) := by
  have ha1 : 1 ≤ a := (Finset.mem_Icc.mp ha).1
  have hak : a ≤ i.val + 1 := (Finset.mem_Icc.mp ha).2.trans (min_le_left _ _)
  have han : a ≤ n - (i.val + 1) := (Finset.mem_Icc.mp ha).2.trans (min_le_right _ _)
  have _hi_lt : i.val < n := i.isLt
  have h1 : lagrangianPolyGen R n ((i.val + 1 + a : ℕ) : ℤ) =
      MvPolynomial.X ⟨i.val + 1 + a - 1, by omega⟩ := by
    have heq : ((i.val + 1 + a : ℕ) : ℤ) =
        ((⟨i.val + 1 + a - 1, by omega⟩ : Fin n).val : ℤ) + 1 := by simp; omega
    rw [heq, lagrangianPolyGen_coe_fin]
  unfold lagTailExp
  split_ifs with hlt
  · rw [monomial_add_one, ← X_eq_monomial_one, ← X_eq_monomial_one, h1]
    have h2 : lagrangianPolyGen R n ((i.val + 1 : ℤ) - a) =
        MvPolynomial.X ⟨i.val + 1 - a - 1, by omega⟩ := by
      have heq : ((i.val + 1 : ℤ) - a) =
          ((⟨i.val + 1 - a - 1, by omega⟩ : Fin n).val : ℤ) + 1 := by simp; omega
      rw [heq, lagrangianPolyGen_coe_fin]
    rw [h2]
  · rw [← X_eq_monomial_one, show (i.val + 1 : ℤ) - a = 0 by omega,
      lagrangianPolyGen_zero, mul_one, h1]

private theorem lagExpWeight_lagTailExp_lt {n : ℕ} (i : Fin n) (a : ℕ)
    (ha : a ∈ lagTailRange n i) :
    lagExpWeight n (lagTailExp i a ha) < 2 * lagParabolicWeight n i := by
  have ha1 : 1 ≤ a := (Finset.mem_Icc.mp ha).1
  have hak : a ≤ i.val + 1 := (Finset.mem_Icc.mp ha).2.trans (min_le_left _ _)
  have han : a ≤ n - (i.val + 1) := (Finset.mem_Icc.mp ha).2.trans (min_le_right _ _)
  set k := i.val + 1
  have hkn : k + a ≤ n := by have := i.isLt; omega
  unfold lagTailExp
  split_ifs with hlt
  · rw [lagExpWeight_add, lagExpWeight_single, lagExpWeight_single, one_mul, one_mul]
    dsimp [lagParabolicWeight]
    change _ < 2 * ((n + 1) * k - k ^ 2)
    rw [show k + a - 1 + 1 = k + a by omega, show k - a - 1 + 1 = k - a by omega]
    have hb1 : (k + a) ^ 2 ≤ (n + 1) * (k + a) := by
      rw [sq]; exact Nat.mul_le_mul_right _ (by omega)
    have hb2 : (k - a) ^ 2 ≤ (n + 1) * (k - a) := by
      rw [sq]; exact Nat.mul_le_mul_right _ (by omega)
    have hb3 : k ^ 2 ≤ (n + 1) * k := by rw [sq]; exact Nat.mul_le_mul_right _ (by omega)
    have hdiff : ((n + 1) * (k + a) - (k + a) ^ 2) + ((n + 1) * (k - a) - (k - a) ^ 2) +
        2 * a ^ 2 = 2 * ((n + 1) * k - k ^ 2) := by zify [hb1, hb2, hb3, hak]; ring
    have ha_pos : 0 < 2 * a ^ 2 := by positivity
    omega
  · rw [lagExpWeight_single, one_mul]
    dsimp [lagParabolicWeight]
    change _ < 2 * ((n + 1) * k - k ^ 2)
    rw [show k + a - 1 + 1 = 2 * k by omega]
    have hb1 : (2 * k) ^ 2 ≤ (n + 1) * (2 * k) := by
      rw [sq]; exact Nat.mul_le_mul_right _ (by omega)
    have hb3 : k ^ 2 ≤ (n + 1) * k := by rw [sq]; exact Nat.mul_le_mul_right _ (by omega)
    have hdiff : ((n + 1) * (2 * k) - (2 * k) ^ 2) + 2 * k ^ 2 =
        2 * ((n + 1) * k - k ^ 2) := by zify [hb1, hb3]; ring
    have hk_pos : 0 < 2 * k ^ 2 := by positivity
    omega

private theorem lagrangianRel_eq_monomial_add_tail (R : Type*) [CommRing R] {n : ℕ} (i : Fin n) :
    lagrangianRel R n i = MvPolynomial.monomial (Finsupp.single i 2) (1 : R) +
      (lagTailRange n i).attach.sum fun x ↦
        (2 * (-1 : R) ^ x.1) • MvPolynomial.monomial (lagTailExp i x.1 x.2) (1 : R) := by
  rw [lagrangianRel_def, MvPolynomial.X_pow_eq_monomial]; congr 1
  have hcongr : ((lagTailRange n i).attach.sum fun x ↦
      (2 * (-1 : R) ^ x.1) • MvPolynomial.monomial (lagTailExp i x.1 x.2) (1 : R)) =
      (lagTailRange n i).attach.sum fun x ↦
        (2 * (-1 : R) ^ x.1) •
          (lagrangianPolyGen R n ((i.val + 1 + x.1 : ℕ) : ℤ) *
            lagrangianPolyGen R n ((i.val + 1 : ℤ) - x.1)) :=
    Finset.sum_congr rfl fun x _ ↦ by rw [monomial_lagTailExp R i x.1 x.2]
  conv_rhs =>
    rw [hcongr, Finset.sum_attach (lagTailRange n i) fun a ↦
      (2 * (-1 : R) ^ a) •
        (lagrangianPolyGen R n ((i.val + 1 + a : ℕ) : ℤ) *
          lagrangianPolyGen R n ((i.val + 1 : ℤ) - a))]
  rw [Finset.smul_sum]
  have hsub : lagTailRange n i ⊆ Finset.Icc 1 (n - (i.val + 1)) :=
    Finset.Icc_subset_Icc_right (min_le_right _ _)
  rw [← Finset.sum_subset hsub]
  · exact Finset.sum_congr rfl fun a _ ↦ smul_smul _ _ _
  · intro a ha hnot
    have hgt : i.val + 1 < a := by
      simp only [lagTailRange, Finset.mem_Icc, le_min_iff] at ha hnot; omega
    rw [lagrangianPolyGen_of_neg R n (r := (i.val + 1 : ℤ) - a) (by omega), mul_zero, smul_zero,
      smul_zero]

private noncomputable def setToExp {n : ℕ} (s : Finset (Fin n)) : Fin n →₀ ℕ :=
  ∑ i ∈ s, Finsupp.single i 1

private theorem setToExp_apply {n : ℕ} (s : Finset (Fin n)) (i : Fin n) :
    setToExp s i = if i ∈ s then 1 else 0 := by
  simp [setToExp, Finsupp.finsetSum_apply, Finsupp.single_apply, Finset.sum_ite_eq']

private theorem setToExp_squarefree {n : ℕ} (s : Finset (Fin n)) (i : Fin n) :
    setToExp s i ≤ 1 := by
  rw [setToExp_apply]; split_ifs <;> omega

private def expToSet {n : ℕ} (c : Fin n →₀ ℕ) : Finset (Fin n) :=
  Finset.univ.filter fun i ↦ c i ≠ 0

private theorem expToSet_setToExp {n : ℕ} (s : Finset (Fin n)) : expToSet (setToExp s) = s := by
  ext i; simp [expToSet, setToExp_apply]

private theorem setToExp_expToSet {n : ℕ} {c : Fin n →₀ ℕ} (hc : ∀ i, c i ≤ 1) :
    setToExp (expToSet c) = c := by
  ext i; rw [setToExp_apply]; simp only [expToSet, Finset.mem_filter, Finset.mem_univ, true_and]
  have := hc i; split_ifs <;> omega

private theorem weight_setToExp {n : ℕ} (s : Finset (Fin n)) :
    Finsupp.weight (lagrangianWeight n) (setToExp s) = ∑ i ∈ s, (i.val + 1) := by
  rw [setToExp, map_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [Finsupp.weight_single, one_smul, lagrangianWeight_apply]

private theorem weight_lagTailExp {n : ℕ} (i : Fin n) (a : ℕ) (ha : a ∈ lagTailRange n i) :
    Finsupp.weight (lagrangianWeight n) (lagTailExp i a ha) = 2 * (i.val + 1) := by
  have _ha1 : 1 ≤ a := (Finset.mem_Icc.mp ha).1
  have hak : a ≤ i.val + 1 := (Finset.mem_Icc.mp ha).2.trans (min_le_left _ _)
  have _han : a ≤ n - (i.val + 1) := (Finset.mem_Icc.mp ha).2.trans (min_le_right _ _)
  unfold lagTailExp; split_ifs with hlt
  · rw [map_add, Finsupp.weight_single, Finsupp.weight_single, one_smul, one_smul,
      lagrangianWeight_apply, lagrangianWeight_apply]
    simp; omega
  · rw [Finsupp.weight_single, one_smul, lagrangianWeight_apply]
    simp; omega

private noncomputable def redFinsupp (R : Type*) [CommRing R] {n : ℕ} (c : Fin n →₀ ℕ) :
    Finset (Fin n) →₀ R :=
  if h : ∀ i : Fin n, c i ≤ 1 then
    Finsupp.single (expToSet c) 1
  else
    let S : Finset (Fin n) := Finset.univ.filter fun i ↦ 2 ≤ c i
    have hS : S.Nonempty :=
      let ⟨i, hi⟩ := not_forall.mp h
      ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, by omega⟩⟩
    Neg.neg ((lagTailRange n (S.min' hS)).attach.sum fun x ↦
      have hterm_lt :
          lagExpWeight n (c - Finsupp.single (S.min' hS) 2 + lagTailExp (S.min' hS) x.1 x.2) <
            lagExpWeight n c := by
        have hi₀ : 2 ≤ c (S.min' hS) := (Finset.mem_filter.mp (S.min'_mem hS)).2
        have hc_eq : c - Finsupp.single (S.min' hS) 2 + Finsupp.single (S.min' hS) 2 = c :=
          tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr hi₀)
        have hw_c : lagExpWeight n c =
            lagExpWeight n (c - Finsupp.single (S.min' hS) 2) +
              2 * lagParabolicWeight n (S.min' hS) := by
          conv_lhs => rw [← hc_eq]
          rw [lagExpWeight_add, lagExpWeight_single]
        have hw_lt := lagExpWeight_lagTailExp_lt (S.min' hS) x.1 x.2
        rw [lagExpWeight_add, hw_c]; omega
      (2 * (-1 : R) ^ x.1) • redFinsupp R
        (c - Finsupp.single (S.min' hS) 2 + lagTailExp (S.min' hS) x.1 x.2))
termination_by lagExpWeight n c

private theorem redFinsupp_of_squarefree (R : Type*) [CommRing R] {n : ℕ} {c : Fin n →₀ ℕ}
    (hc : ∀ i, c i ≤ 1) : redFinsupp R c = Finsupp.single (expToSet c) 1 := by
  unfold redFinsupp; exact dite_eq_left hc

private theorem redFinsupp_of_min (R : Type*) [CommRing R] {n : ℕ} {c : Fin n →₀ ℕ}
    {i₀ : Fin n} (hi₀ : 2 ≤ c i₀) (hmin : ∀ j : Fin n, 2 ≤ c j → i₀ ≤ j) :
    redFinsupp R c =
      -((lagTailRange n i₀).attach.sum fun x ↦
        (2 * (-1 : R) ^ x.1) •
          redFinsupp R (c - Finsupp.single i₀ 2 + lagTailExp i₀ x.1 x.2)) := by
  have hnot : ¬ ∀ i : Fin n, c i ≤ 1 := fun h ↦ by have := h i₀; omega
  conv_lhs => unfold redFinsupp
  rw [dite_eq_right hnot]
  let S : Finset (Fin n) := Finset.univ.filter fun i ↦ 2 ≤ c i
  have hS : S.Nonempty := ⟨i₀, Finset.mem_filter.mpr ⟨Finset.mem_univ i₀, hi₀⟩⟩
  have hmin_eq : S.min' hS = i₀ :=
    le_antisymm (S.min'_le i₀ (Finset.mem_filter.mpr ⟨Finset.mem_univ i₀, hi₀⟩))
      (hmin (S.min' hS) (Finset.mem_filter.mp (S.min'_mem hS)).2)
  change -((lagTailRange n (S.min' hS)).attach.sum fun x ↦
      (2 * (-1 : R) ^ x.1) •
        redFinsupp R (c - Finsupp.single (S.min' hS) 2 + lagTailExp (S.min' hS) x.1 x.2)) = _
  rw [hmin_eq]

private noncomputable def redCoordLin (R : Type*) [CommRing R] (n : ℕ) :
    MvPolynomial (Fin n) R →ₗ[R] (Finset (Fin n) →₀ R) :=
  Finsupp.linearCombination R (redFinsupp R) ∘ₗ
    (MvPolynomial.basisMonomials (Fin n) R).repr.toLinearMap

private theorem redCoordLin_monomial_one (R : Type*) [CommRing R] {n : ℕ} (c : Fin n →₀ ℕ) :
    redCoordLin R n (MvPolynomial.monomial c 1) = redFinsupp R c := by
  have hb : MvPolynomial.monomial c (1 : R) = MvPolynomial.basisMonomials (Fin n) R c :=
    (congrFun (MvPolynomial.coe_basisMonomials (Fin n) R) c).symm
  rw [hb, redCoordLin, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    Module.Basis.repr_self, Finsupp.linearCombination_single, one_smul]

private theorem redCoordLin_monomial_mul_rel (R : Type*) [CommRing R] (n : ℕ) :
    ∀ (m : Fin n →₀ ℕ) (j : Fin n),
      redCoordLin R n (MvPolynomial.monomial m 1 * lagrangianRel R n j) = 0 := by
  suffices ∀ (W : ℕ) (k : ℕ) (m : Fin n →₀ ℕ) (j : Fin n),
      lagExpWeight n m + 2 * lagParabolicWeight n j ≤ W →
      (lagExpWeight n m + 2 * lagParabolicWeight n j = W → j.val ≤ k) →
      redCoordLin R n (MvPolynomial.monomial m 1 * lagrangianRel R n j) = 0 from
    fun m j ↦ this _ j.val m j le_rfl (fun _ ↦ le_rfl)
  intro W; induction W using Nat.strong_induction_on with
  | _ W ihW =>
    intro k; induction k with
    | zero =>
      intro m j hW hjk
      rcases lt_or_eq_of_le hW with hlt | hEq
      · exact ihW _ hlt j.val m j le_rfl (fun _ ↦ le_rfl)
      · have hj0 : j.val = 0 := Nat.le_zero.mp (hjk hEq)
        have hmin : ∀ i : Fin n, 2 ≤ (m + Finsupp.single j 2 : Fin n →₀ ℕ) i → j ≤ i :=
          fun i _ ↦ Fin.le_def.mpr (by omega)
        have hj2 : 2 ≤ (m + Finsupp.single j 2 : Fin n →₀ ℕ) j := by simp
        rw [lagrangianRel_eq_monomial_add_tail, mul_add, MvPolynomial.monomial_mul_monomial,
          one_mul, Finset.mul_sum, map_add, map_sum, redCoordLin_monomial_one,
          redFinsupp_of_min R hj2 hmin, add_tsub_cancel_right]
        have hs : ((lagTailRange n j).attach.sum fun x ↦
            redCoordLin R n
              (MvPolynomial.monomial m 1 *
                (2 * (-1 : R) ^ x.1) • MvPolynomial.monomial (lagTailExp j x.1 x.2) 1)) =
            (lagTailRange n j).attach.sum fun x ↦
              (2 * (-1 : R) ^ x.1) • redFinsupp R (m + lagTailExp j x.1 x.2) :=
          Finset.sum_congr rfl fun x _ ↦ by
            rw [mul_smul_comm, map_smul, MvPolynomial.monomial_mul_monomial, one_mul,
              redCoordLin_monomial_one]
        rw [hs, neg_add_cancel]
    | succ k ihk =>
      intro m j hW hjk
      rcases lt_or_eq_of_le hW with hlt | hEq
      · exact ihW _ hlt j.val m j le_rfl (fun _ ↦ le_rfl)
      · let S : Finset (Fin n) :=
          Finset.univ.filter fun i ↦ 2 ≤ (m + Finsupp.single j 2 : Fin n →₀ ℕ) i
        have hj_mem : j ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ j, by simp⟩
        let i₀ : Fin n := S.min' ⟨j, hj_mem⟩
        have hi₀_le_j : i₀ ≤ j := S.min'_le j hj_mem
        rcases eq_or_lt_of_le hi₀_le_j with hi₀_eq | hi₀_lt_j
        · rw [← hi₀_eq]
          have hj2 : 2 ≤ (m + Finsupp.single i₀ 2 : Fin n →₀ ℕ) i₀ := by rw [hi₀_eq]; simp
          have hmin : ∀ i : Fin n, 2 ≤ (m + Finsupp.single i₀ 2 : Fin n →₀ ℕ) i → i₀ ≤ i :=
            fun i hi ↦ S.min'_le i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, by rwa [← hi₀_eq]⟩)
          rw [lagrangianRel_eq_monomial_add_tail, mul_add, MvPolynomial.monomial_mul_monomial,
            one_mul, Finset.mul_sum, map_add, map_sum, redCoordLin_monomial_one,
            redFinsupp_of_min R hj2 hmin, add_tsub_cancel_right]
          have hs : ((lagTailRange n i₀).attach.sum fun x ↦
              redCoordLin R n
                (MvPolynomial.monomial m 1 *
                  (2 * (-1 : R) ^ x.1) • MvPolynomial.monomial (lagTailExp i₀ x.1 x.2) 1)) =
              (lagTailRange n i₀).attach.sum fun x ↦
                (2 * (-1 : R) ^ x.1) • redFinsupp R (m + lagTailExp i₀ x.1 x.2) :=
            Finset.sum_congr rfl fun x _ ↦ by
              rw [mul_smul_comm, map_smul, MvPolynomial.monomial_mul_monomial, one_mul,
                redCoordLin_monomial_one]
          rw [hs, neg_add_cancel]
        · have hi₀_ne : i₀ ≠ j := hi₀_lt_j.ne
          have hmi₀ : 2 ≤ m i₀ := by
            have hm_add : 2 ≤ (m + Finsupp.single j 2 : Fin n →₀ ℕ) i₀ :=
              (Finset.mem_filter.mp (S.min'_mem ⟨j, hj_mem⟩)).2
            rw [Finsupp.add_apply, Finsupp.single_eq_of_ne hi₀_ne, add_zero] at hm_add
            exact hm_add
          set m' : Fin n →₀ ℕ := m - Finsupp.single i₀ 2
          have hm_eq : m' + Finsupp.single i₀ 2 = m :=
            tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr hmi₀)
          have hw_m : lagExpWeight n m = lagExpWeight n m' + 2 * lagParabolicWeight n i₀ := by
            rw [← hm_eq, lagExpWeight_add, lagExpWeight_single]
          let tail (u : Fin n) : MvPolynomial (Fin n) R :=
            (lagTailRange n u).attach.sum fun x ↦
              (2 * (-1 : R) ^ x.1) • MvPolynomial.monomial (lagTailExp u x.1 x.2) 1
          have hrel_u : ∀ u : Fin n,
              MvPolynomial.monomial (Finsupp.single u 2) (1 : R) =
                lagrangianRel R n u - tail u := fun u ↦
            eq_sub_of_add_eq (lagrangianRel_eq_monomial_add_tail R u).symm
          have hid : MvPolynomial.monomial m (1 : R) * lagrangianRel R n j =
              MvPolynomial.monomial (m' + Finsupp.single j 2) 1 * lagrangianRel R n i₀ +
              (MvPolynomial.monomial m' 1 * tail j) * lagrangianRel R n i₀ -
              (MvPolynomial.monomial m' 1 * tail i₀) * lagrangianRel R n j := by
            rw [← hm_eq, monomial_add_one, monomial_add_one, hrel_u i₀, hrel_u j]
            ring
          rw [hid, map_sub, map_add]
          have ht1 : redCoordLin R n
              (MvPolynomial.monomial (m' + Finsupp.single j 2) 1 * lagrangianRel R n i₀) = 0 := by
            have hw1 : lagExpWeight n (m' + Finsupp.single j 2) +
                2 * lagParabolicWeight n i₀ = W := by
              rw [lagExpWeight_add, lagExpWeight_single, ← hEq, hw_m]; omega
            have hi₀_k : i₀.val ≤ k := by have := hjk hEq; have := Fin.lt_def.mp hi₀_lt_j; omega
            exact ihk (m' + Finsupp.single j 2) i₀ hw1.le (fun _ ↦ hi₀_k)
          have ht2 : redCoordLin R n
              ((MvPolynomial.monomial m' 1 * tail j) * lagrangianRel R n i₀) = 0 := by
            dsimp only [tail]
            rw [Finset.mul_sum, Finset.sum_mul, map_sum]
            refine Finset.sum_eq_zero fun x _ ↦ ?_
            rw [mul_smul_comm, smul_mul_assoc, map_smul, MvPolynomial.monomial_mul_monomial,
              one_mul]
            have hlt_b := lagExpWeight_lagTailExp_lt j x.1 x.2
            have hw2 : lagExpWeight n (m' + lagTailExp j x.1 x.2) +
                2 * lagParabolicWeight n i₀ < W := by
              rw [lagExpWeight_add, ← hEq, hw_m]; omega
            rw [ihW _ hw2 i₀.val (m' + lagTailExp j x.1 x.2) i₀ le_rfl (fun _ ↦ le_rfl), smul_zero]
          have ht3 : redCoordLin R n
              ((MvPolynomial.monomial m' 1 * tail i₀) * lagrangianRel R n j) = 0 := by
            dsimp only [tail]
            rw [Finset.mul_sum, Finset.sum_mul, map_sum]
            refine Finset.sum_eq_zero fun x _ ↦ ?_
            rw [mul_smul_comm, smul_mul_assoc, map_smul, MvPolynomial.monomial_mul_monomial,
              one_mul]
            have hlt_a := lagExpWeight_lagTailExp_lt i₀ x.1 x.2
            have hw3 : lagExpWeight n (m' + lagTailExp i₀ x.1 x.2) +
                2 * lagParabolicWeight n j < W := by
              rw [lagExpWeight_add, ← hEq, hw_m]; omega
            rw [ihW _ hw3 j.val (m' + lagTailExp i₀ x.1 x.2) j le_rfl (fun _ ↦ le_rfl), smul_zero]
          rw [ht1, ht2, ht3, add_zero, sub_zero]

private theorem redCoordLin_eq_zero_of_mem_lagrangianIdeal (R : Type*) [CommRing R] {n : ℕ}
    {p : MvPolynomial (Fin n) R} (hp : p ∈ lagrangianIdeal R n) :
    redCoordLin R n p = 0 := by
  rw [lagrangianIdeal_def] at hp
  have hall : ∀ q : MvPolynomial (Fin n) R, redCoordLin R n (q * p) = 0 := by
    refine Submodule.span_induction (fun y hy q ↦ ?_) (fun q ↦ by simp)
      (fun y₁ y₂ _ _ h₁ h₂ q ↦ by rw [mul_add, map_add, h₁ q, h₂ q, add_zero])
      (fun y z _ hz q ↦ by
        change redCoordLin R n (q * (y * z)) = 0
        rw [← mul_assoc]; exact hz (q * y)) hp
    obtain ⟨j, rfl⟩ := hy
    induction q using MvPolynomial.induction_on' with
    | monomial c r =>
      rw [monomial_eq_smul_one c r, smul_mul_assoc, map_smul, redCoordLin_monomial_mul_rel,
        smul_zero]
    | add f g hf hg => rw [add_mul, map_add, hf, hg, add_zero]
  simpa [one_mul] using hall 1

private noncomputable def lagQuotCoord (R : Type*) [CommRing R] (n : ℕ) :
    LagrangianCohomologyRing R n →ₗ[R] (Finset (Fin n) →₀ R) :=
  Submodule.liftQ ((lagrangianIdeal R n).restrictScalars R) (redCoordLin R n)
    fun _ hp ↦ LinearMap.mem_ker.mpr (redCoordLin_eq_zero_of_mem_lagrangianIdeal R hp)

/-- **Squarefree generator product** $e_S := \prod_{i \in S} e_{i+1} \in R_n^{\mathrm{LG}}(R)$. -/
@[expose]
noncomputable def lagrangianSquarefreeClass (R : Type*) [CommRing R] (n : ℕ)
    (s : Finset (Fin n)) : LagrangianCohomologyRing R n :=
  ∏ i ∈ s, lagrangianClass R n (i.val + 1)

theorem lagrangianSquarefreeClass_def (R : Type*) [CommRing R] (n : ℕ) (s : Finset (Fin n)) :
    lagrangianSquarefreeClass R n s = ∏ i ∈ s, lagrangianClass R n (i.val + 1) := rfl

private theorem lagrangianSquarefreeClass_eq_mk_monomial (R : Type*) [CommRing R] {n : ℕ}
    (s : Finset (Fin n)) :
    lagrangianSquarefreeClass R n s =
      Ideal.Quotient.mk (lagrangianIdeal R n) (MvPolynomial.monomial (setToExp s) 1) := by
  rw [lagrangianSquarefreeClass]
  induction s using Finset.induction_on with
  | empty => simp [setToExp]
  | insert i s hi ih =>
    have hset : setToExp (insert i s) = Finsupp.single i 1 + setToExp s := Finset.sum_insert hi
    rw [Finset.prod_insert hi, ih, hset, monomial_add_one,
      map_mul (Ideal.Quotient.mk (lagrangianIdeal R n)), ← X_eq_monomial_one R,
      ← lagrangianPolyGen_coe_fin R i, lagrangianClass_def]

private theorem lagQuotCoord_squarefree (R : Type*) [CommRing R] {n : ℕ} (s : Finset (Fin n)) :
    lagQuotCoord R n (lagrangianSquarefreeClass R n s) = Finsupp.single s 1 := by
  rw [lagrangianSquarefreeClass_eq_mk_monomial]
  change redCoordLin R n (MvPolynomial.monomial (setToExp s) 1) = _
  rw [redCoordLin_monomial_one, redFinsupp_of_squarefree R (setToExp_squarefree s),
    expToSet_setToExp]

private theorem redFinsupp_support_weight {R : Type*} [CommRing R] {n : ℕ} (c : Fin n →₀ ℕ) :
    ∀ s ∈ (redFinsupp R c).support,
      ∑ i ∈ s, (i.val + 1) = Finsupp.weight (lagrangianWeight n) c := by
  suffices ∀ W : ℕ, ∀ d : Fin n →₀ ℕ, lagExpWeight n d ≤ W →
      ∀ s ∈ (redFinsupp R d).support,
        ∑ i ∈ s, (i.val + 1) = Finsupp.weight (lagrangianWeight n) d from
    this _ c le_rfl
  intro W; induction W using Nat.strong_induction_on with
  | _ W ih =>
    intro d hdW s hs
    by_cases hsq : ∀ i : Fin n, d i ≤ 1
    · rw [redFinsupp_of_squarefree R hsq] at hs
      have hseq : s = expToSet d := Finset.mem_singleton.mp (Finsupp.support_single_subset hs)
      rw [hseq, ← weight_setToExp, setToExp_expToSet hsq]
    · let S : Finset (Fin n) := Finset.univ.filter fun i ↦ 2 ≤ d i
      have hS : S.Nonempty := by
        obtain ⟨i, hi⟩ := not_forall.mp hsq
        exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, by omega⟩⟩
      let i₀ : Fin n := S.min' hS
      have hi₀ : 2 ≤ d i₀ := (Finset.mem_filter.mp (S.min'_mem hS)).2
      have hmin : ∀ j : Fin n, 2 ≤ d j → i₀ ≤ j :=
        fun j hj ↦ S.min'_le j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩)
      rw [redFinsupp_of_min R hi₀ hmin, Finsupp.support_neg] at hs
      have hs_ne := Finsupp.mem_support_iff.mp hs
      rw [Finsupp.finsetSum_apply] at hs_ne
      obtain ⟨x, _, hsa_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hs_ne
      have hsa' : s ∈ (redFinsupp R (d - Finsupp.single i₀ 2 + lagTailExp i₀ x.1 x.2)).support :=
        Finsupp.mem_support_iff.mpr fun h0 ↦ hsa_ne (by simp [h0])
      have hd_eq : d - Finsupp.single i₀ 2 + Finsupp.single i₀ 2 = d :=
        tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr hi₀)
      have hw_lt : lagExpWeight n (d - Finsupp.single i₀ 2 + lagTailExp i₀ x.1 x.2) < W := by
        have hlt := lagExpWeight_lagTailExp_lt i₀ x.1 x.2
        have hdw : lagExpWeight n d =
            lagExpWeight n (d - Finsupp.single i₀ 2) + 2 * lagParabolicWeight n i₀ := by
          conv_lhs => rw [← hd_eq]
          rw [lagExpWeight_add, lagExpWeight_single]
        rw [lagExpWeight_add]; omega
      rw [ih _ hw_lt _ le_rfl s hsa', map_add, weight_lagTailExp i₀ x.1 x.2]
      have hdw2 : Finsupp.weight (lagrangianWeight n) d =
          Finsupp.weight (lagrangianWeight n) (d - Finsupp.single i₀ 2) + 2 * (i₀.val + 1) := by
        conv_lhs => rw [← hd_eq]
        rw [map_add, Finsupp.weight_single, lagrangianWeight_apply, smul_eq_mul]
      omega

private theorem mk_monomial_eq_sum_squarefree (R : Type*) [CommRing R] {n : ℕ} (c : Fin n →₀ ℕ) :
    Ideal.Quotient.mk (lagrangianIdeal R n) (MvPolynomial.monomial c 1) =
      ∑ s : Finset (Fin n), redFinsupp R c s • lagrangianSquarefreeClass R n s := by
  suffices ∀ W : ℕ, ∀ d : Fin n →₀ ℕ, lagExpWeight n d ≤ W →
      Ideal.Quotient.mk (lagrangianIdeal R n) (MvPolynomial.monomial d 1) =
        ∑ s : Finset (Fin n), redFinsupp R d s • lagrangianSquarefreeClass R n s from
    this _ c le_rfl
  intro W; induction W using Nat.strong_induction_on with
  | _ W ih =>
    intro d hdW
    by_cases hsq : ∀ i : Fin n, d i ≤ 1
    · rw [redFinsupp_of_squarefree R hsq]
      simp only [Finsupp.single_apply, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq,
        Finset.mem_univ, ↓reduceIte, lagrangianSquarefreeClass_eq_mk_monomial,
        setToExp_expToSet hsq]
    · let S : Finset (Fin n) := Finset.univ.filter fun i ↦ 2 ≤ d i
      have hS : S.Nonempty := by
        obtain ⟨i, hi⟩ := not_forall.mp hsq
        exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, by omega⟩⟩
      let i₀ : Fin n := S.min' hS
      have hi₀ : 2 ≤ d i₀ := (Finset.mem_filter.mp (S.min'_mem hS)).2
      have hmin : ∀ j : Fin n, 2 ≤ d j → i₀ ≤ j :=
        fun j hj ↦ S.min'_le j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩)
      let d' := d - Finsupp.single i₀ 2
      have hd_eq : d' + Finsupp.single i₀ 2 = d :=
        tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr hi₀)
      have hrel0 : Ideal.Quotient.mk (lagrangianIdeal R n)
          (MvPolynomial.monomial d' (1 : R) * lagrangianRel R n i₀) = 0 :=
        Ideal.Quotient.eq_zero_iff_mem.mpr
          (Ideal.mul_mem_left _ _ (lagrangianRel_mem_lagrangianIdeal R n i₀))
      rw [lagrangianRel_eq_monomial_add_tail, mul_add, MvPolynomial.monomial_mul_monomial, one_mul,
        hd_eq, map_add] at hrel0
      have hmk_d : Ideal.Quotient.mk (lagrangianIdeal R n) (MvPolynomial.monomial d 1) =
          -((lagTailRange n i₀).attach.sum fun x ↦
            (2 * (-1 : R) ^ x.1) •
              Ideal.Quotient.mk (lagrangianIdeal R n)
                (MvPolynomial.monomial (d' + lagTailExp i₀ x.1 x.2) 1)) := by
        refine (eq_neg_of_add_eq_zero_left hrel0).trans ?_
        congr 1
        rw [Finset.mul_sum, ← Ideal.Quotient.mkₐ_eq_mk R, map_sum]
        exact Finset.sum_congr rfl fun x _ ↦ by
          rw [mul_smul_comm, map_smul, MvPolynomial.monomial_mul_monomial, one_mul,
            Ideal.Quotient.mkₐ_eq_mk]
      rw [hmk_d, redFinsupp_of_min R hi₀ hmin]
      have hexp_a : ∀ a (ha : a ∈ lagTailRange n i₀),
          Ideal.Quotient.mk (lagrangianIdeal R n)
            (MvPolynomial.monomial (d' + lagTailExp i₀ a ha) 1) =
          ∑ s : Finset (Fin n),
            redFinsupp R (d' + lagTailExp i₀ a ha) s • lagrangianSquarefreeClass R n s :=
        fun a ha ↦ ih _ (by
          have hlt := lagExpWeight_lagTailExp_lt i₀ a ha
          have hdw : lagExpWeight n d = lagExpWeight n d' + 2 * lagParabolicWeight n i₀ := by
            conv_lhs => rw [← hd_eq]
            rw [lagExpWeight_add, lagExpWeight_single]
          rw [lagExpWeight_add]; omega) _ le_rfl
      have hsum_eq : ((lagTailRange n i₀).attach.sum fun x ↦
          (2 * (-1 : R) ^ x.1) •
            Ideal.Quotient.mk (lagrangianIdeal R n)
              (MvPolynomial.monomial (d' + lagTailExp i₀ x.1 x.2) 1)) =
          ∑ s : Finset (Fin n),
            ((lagTailRange n i₀).attach.sum fun x ↦
              (2 * (-1 : R) ^ x.1) * redFinsupp R (d' + lagTailExp i₀ x.1 x.2) s) •
              lagrangianSquarefreeClass R n s := by
        have h1 : ((lagTailRange n i₀).attach.sum fun x ↦
            (2 * (-1 : R) ^ x.1) •
              Ideal.Quotient.mk (lagrangianIdeal R n)
                (MvPolynomial.monomial (d' + lagTailExp i₀ x.1 x.2) 1)) =
            (lagTailRange n i₀).attach.sum fun x ↦
              ∑ s : Finset (Fin n),
                ((2 * (-1 : R) ^ x.1) * redFinsupp R (d' + lagTailExp i₀ x.1 x.2) s) •
                  lagrangianSquarefreeClass R n s :=
          Finset.sum_congr rfl fun x _ ↦ by
            rw [hexp_a x.1 x.2, Finset.smul_sum]
            exact Finset.sum_congr rfl fun s _ ↦ smul_smul _ _ _
        rw [h1, Finset.sum_comm]
        exact Finset.sum_congr rfl fun s _ ↦ Finset.sum_smul.symm
      rw [hsum_eq, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun s _ ↦ by
        simp [d', Finsupp.neg_apply, Finsupp.finsetSum_apply, Finsupp.smul_apply, smul_eq_mul,
          neg_smul]

/-- **Free squarefree monomial basis of `LagrangianCohomologyRing R n`** over **every** commutative
ring `R`, indexed by `Finset (Fin n)`. -/
noncomputable def lagrangianSquarefreeBasis (R : Type*) [CommRing R] (n : ℕ) :
    Module.Basis (Finset (Fin n)) R (LagrangianCohomologyRing R n) :=
  Module.Basis.mk (v := lagrangianSquarefreeClass R n)
    (Fintype.linearIndependent_iff.mpr fun g hg s ↦ by
      have hc := congrArg (fun x ↦ lagQuotCoord R n x s) hg
      rw [map_zero, Finsupp.zero_apply, map_sum, Finsupp.finsetSum_apply] at hc
      simpa [map_smul, lagQuotCoord_squarefree, Finsupp.single_apply, Finset.sum_ite_eq'] using hc)
    (top_le_iff.mpr <| Submodule.eq_top_iff'.mpr fun x ↦ by
      obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
      induction p using MvPolynomial.induction_on' with
      | monomial c r =>
        rw [monomial_eq_smul_one c r, ← Ideal.Quotient.mkₐ_eq_mk R, map_smul,
          Ideal.Quotient.mkₐ_eq_mk, mk_monomial_eq_sum_squarefree]
        exact Submodule.smul_mem _ r (Submodule.sum_mem _ fun s _ ↦
          Submodule.smul_mem _ _ (Submodule.subset_span ⟨s, rfl⟩))
      | add f g hf hg => rw [map_add]; exact add_mem hf hg)

@[simp, grind =]
theorem lagrangianSquarefreeBasis_apply (R : Type*) [CommRing R] (n : ℕ) (s : Finset (Fin n)) :
    lagrangianSquarefreeBasis R n s = lagrangianSquarefreeClass R n s := by
  rw [lagrangianSquarefreeBasis, Module.Basis.coe_mk]

/-- Over any commutative ring `R` satisfying `[StrongRankCondition R]` (in particular every nonzero
commutative ring or field), $\mathrm{finrank}_R\, R_n^{\mathrm{LG}}(R) = 2^n$. -/
theorem finrank_lagrangianCohomologyRing (R : Type*) [CommRing R] [StrongRankCondition R]
    (n : ℕ) : Module.finrank R (LagrangianCohomologyRing R n) = 2 ^ n := by
  rw [Module.finrank_eq_card_basis (lagrangianSquarefreeBasis R n), Fintype.card_finset,
    Fintype.card_fin]

private theorem lagrangianSquarefreeClass_mem_gradedPiece (R : Type*) [CommRing R] {n : ℕ}
    (s : Finset (Fin n)) :
    lagrangianSquarefreeClass R n s ∈ lagrangianGradedPiece R n (∑ i ∈ s, (i.val + 1)) := by
  rw [lagrangianSquarefreeClass_eq_mk_monomial]
  exact (mem_lagrangianGradedPiece_iff R).mpr
    ⟨MvPolynomial.monomial (setToExp s) 1,
      MvPolynomial.isWeightedHomogeneous_monomial (lagrangianWeight n) (setToExp s) 1
        (weight_setToExp s),
      rfl⟩

private noncomputable def lagGradedVec (R : Type*) [CommRing R] (n d : ℕ)
    (s : {s : Finset (Fin n) // ∑ i ∈ s, (i.val + 1) = d}) : lagrangianGradedPiece R n d :=
  ⟨lagrangianSquarefreeClass R n s.1, by
    have h := lagrangianSquarefreeClass_mem_gradedPiece R s.1; rwa [s.2] at h⟩

/-- **Graded squarefree basis of `lagrangianGradedPiece R n d`** over **every** commutative ring
`R`, indexed by subsets $S \subseteq \mathrm{Fin}\,n$ with $\sum_{i \in S} (i + 1) = d$. -/
noncomputable def lagrangianGradedBasis (R : Type*) [CommRing R] (n d : ℕ) :
    Module.Basis {s : Finset (Fin n) // ∑ i ∈ s, (i.val + 1) = d} R
      (lagrangianGradedPiece R n d) :=
  Module.Basis.mk (v := lagGradedVec R n d)
    (by
      have hli := (lagrangianSquarefreeBasis R n).linearIndependent.comp
        (Subtype.val : {s : Finset (Fin n) // ∑ i ∈ s, (i.val + 1) = d} → Finset (Fin n))
        Subtype.val_injective
      have hcomp : ((lagrangianGradedPiece R n d).subtype ∘ lagGradedVec R n d) =
          (lagrangianSquarefreeBasis R n ∘ Subtype.val) :=
        funext fun s ↦ (lagrangianSquarefreeBasis_apply R n s.1).symm
      exact LinearIndependent.of_comp (lagrangianGradedPiece R n d).subtype (hcomp.symm ▸ hli))
    (top_le_iff.mpr <| Submodule.eq_top_iff'.mpr fun ⟨x, hx⟩ ↦ by
      obtain ⟨p, hp_hom, rfl⟩ := (mem_lagrangianGradedPiece_iff R).mp hx
      let target := Submodule.span R (Set.range (lagGradedVec R n d))
      have hmem_span : ∀ c : Fin n →₀ ℕ, Finsupp.weight (lagrangianWeight n) c = d →
          Ideal.Quotient.mk (lagrangianIdeal R n) (MvPolynomial.monomial c 1) ∈
            target.map (lagrangianGradedPiece R n d).subtype := fun c hcw ↦ by
        rw [mk_monomial_eq_sum_squarefree]
        refine Submodule.sum_mem _ fun s _ ↦ ?_
        by_cases hs0 : redFinsupp R c s = 0
        · rw [hs0, zero_smul]; exact zero_mem _
        · let s' : {s : Finset (Fin n) // ∑ i ∈ s, (i.val + 1) = d} :=
            ⟨s, (redFinsupp_support_weight c s (Finsupp.mem_support_iff.mpr hs0)).trans hcw⟩
          exact Submodule.smul_mem _ _
            (Submodule.mem_map_of_mem (Submodule.subset_span (Set.mem_range_self s')))
      have hp_mem : Ideal.Quotient.mk (lagrangianIdeal R n) p ∈
          target.map (lagrangianGradedPiece R n d).subtype := by
        rw [p.as_sum, map_sum]
        refine Submodule.sum_mem _ fun c hc ↦ ?_
        have hcw := hp_hom (MvPolynomial.mem_support_iff.mp hc)
        rw [monomial_eq_smul_one c (p.coeff c), ← Ideal.Quotient.mkₐ_eq_mk R, map_smul,
          Ideal.Quotient.mkₐ_eq_mk]
        exact Submodule.smul_mem _ _ (hmem_span c hcw)
      obtain ⟨y, hy_mem, hy_eq⟩ := Submodule.mem_map.mp hp_mem
      have heq : y = ⟨Ideal.Quotient.mk (lagrangianIdeal R n) p, hx⟩ := Subtype.ext hy_eq
      rwa [← heq])

instance instModuleFiniteLagrangianGradedPiece (R : Type*) [CommRing R] (n d : ℕ) :
    Module.Finite R (lagrangianGradedPiece R n d) :=
  Module.Finite.of_basis (lagrangianGradedBasis R n d)

@[simp, grind =]
theorem coe_lagrangianGradedBasis_apply (R : Type*) [CommRing R] (n d : ℕ)
    (s : {s : Finset (Fin n) // ∑ i ∈ s, (i.val + 1) = d}) :
    (lagrangianGradedBasis R n d s : LagrangianCohomologyRing R n) =
      lagrangianSquarefreeClass R n s.1 := by
  rw [lagrangianGradedBasis, Module.Basis.coe_mk]; rfl

private theorem two_mul_sum_fin_succ : ∀ n : ℕ, 2 * (∑ i : Fin n, (i.val + 1)) = n * (n + 1)
  | 0 => by simp
  | n + 1 => by
    rw [Fin.sum_univ_castSucc, mul_add]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [two_mul_sum_fin_succ n]; ring

private theorem sum_fin_succ_eq_tri (n : ℕ) :
    (∑ i : Fin n, (i.val + 1)) = n * (n + 1) / 2 := by
  have h := two_mul_sum_fin_succ n; omega

/-- Top-degree bound: `lagrangianGradedPiece R n d = ⊥` whenever $d > n(n + 1) / 2$. -/
theorem lagrangianGradedPiece_eq_bot_of_gt (R : Type*) [CommRing R] {n d : ℕ}
    (hd : n * (n + 1) / 2 < d) : lagrangianGradedPiece R n d = ⊥ := by
  rw [eq_bot_iff]; intro x hx
  have hexp := (lagrangianGradedBasis R n d).sum_repr ⟨x, hx⟩
  have hempty : IsEmpty {s : Finset (Fin n) // ∑ i ∈ s, (i.val + 1) = d} :=
    ⟨fun ⟨s, hs⟩ ↦ by
      have hle : ∑ i ∈ s, (i.val + 1) ≤ ∑ i : Fin n, (i.val + 1) :=
        Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _
      rw [sum_fin_succ_eq_tri] at hle
      omega⟩
  rw [Fintype.sum_empty] at hexp
  have hx0 : x = 0 := congrArg Subtype.val hexp.symm
  rw [hx0]; exact Submodule.zero_mem ⊥

/-- **Hilbert polynomial of squarefree subset weights**:
$\sum_{d=0}^{n(n+1)/2} |\{S \subseteq \mathrm{Fin}\,n : \sum_{i \in S} (i + 1) = d\}|\, T^d
= \prod_{i=0}^{n-1} (1 + T^{i+1})$. -/
theorem sum_card_subset_weight_mul_X_pow (S : Type*) [CommSemiring S] (n : ℕ) :
    ∑ d ∈ Finset.range (n * (n + 1) / 2 + 1),
      Polynomial.C (((Finset.univ.filter fun s : Finset (Fin n) ↦
        ∑ i ∈ s, (i.val + 1) = d).card : ℕ) : S) * Polynomial.X ^ d =
    ∏ i : Fin n, (1 + Polynomial.X ^ (i.val + 1) : Polynomial S) := by
  have hprod : (∏ i : Fin n, (1 + Polynomial.X ^ (i.val + 1) : Polynomial S)) =
      ∑ s : Finset (Fin n), Polynomial.X ^ (∑ i ∈ s, (i.val + 1)) := by
    classical
    simpa [Finset.prod_pow_eq_pow_sum] using
      (Finset.prod_one_add (f := fun i : Fin n ↦ (Polynomial.X ^ (i.val + 1) : Polynomial S))
        (Finset.univ : Finset (Fin n)))
  rw [hprod]
  have hmaps : ∀ s ∈ (Finset.univ : Finset (Fin n)).powerset,
      (∑ i ∈ s, (i.val + 1)) ∈ Finset.range (n * (n + 1) / 2 + 1) := fun s _ ↦ by
    have hle : ∑ i ∈ s, (i.val + 1) ≤ ∑ i : Fin n, (i.val + 1) :=
      Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _
    rw [sum_fin_succ_eq_tri] at hle
    exact Finset.mem_range.mpr (by omega)
  have huniv : (Finset.univ : Finset (Finset (Fin n))) = (Finset.univ : Finset (Fin n)).powerset :=
    Finset.ext fun _ ↦ by simp
  rw [huniv, ← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  have hcongr : (Finset.univ.powerset.filter fun s : Finset (Fin n) ↦
      ∑ i ∈ s, (i.val + 1) = d) =
      Finset.univ.filter fun s : Finset (Fin n) ↦ ∑ i ∈ s, (i.val + 1) = d := by
    rw [← huniv]
  rw [hcongr]
  have hcst : (∑ s ∈ Finset.univ.filter (fun s : Finset (Fin n) ↦ ∑ i ∈ s, (i.val + 1) = d),
      (Polynomial.X ^ (∑ i ∈ s, (i.val + 1)) : Polynomial S)) =
      ∑ _ ∈ Finset.univ.filter (fun s : Finset (Fin n) ↦ ∑ i ∈ s, (i.val + 1) = d),
        (Polynomial.X ^ d : Polynomial S) :=
    Finset.sum_congr rfl fun s hs ↦ by rw [(Finset.mem_filter.mp hs).2]
  rw [hcst, Finset.sum_const, nsmul_eq_mul, Polynomial.C_eq_natCast]

end SquarefreeBasis

/-! ### Section 4: Surjective Schur $Q$-Specialization and Projected Pfaffian Bases -/

section SchurQProjection

private noncomputable def symToLagrangianRing (R : Type*) [CommRing R] (n : ℕ) :
    SymmetricFunction R →ₐ[R] LagrangianCohomologyRing R n :=
  (MvPolynomial.aeval fun r : ℕ ↦ lagrangianClass R n (r + 1 : ℕ)).comp
    (SymmetricFunction.hsymmAlgEquiv R).symm.toAlgHom

private theorem symToLagrangianRing_of_stableHsymm (R : Type*) [CommRing R] (n k : ℕ) :
    symToLagrangianRing R n (DirectSum.of _ k (stableHsymm R k)) = lagrangianClass R n k := by
  cases k with
  | zero =>
    rw [stableHsymm_zero, SymmetricFunction.of_stableSymmetricOne, map_one, Nat.cast_zero,
      lagrangianClass_zero]
  | succ r =>
    rw [symToLagrangianRing, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom,
      SymmetricFunction.hsymmAlgEquiv_symm_of_stableHsymm, MvPolynomial.aeval_X]

private theorem eulerIdeal_le_ker_symToLagrangianRing (R : Type*) [CommRing R] (n : ℕ) :
    SchurQ.eulerIdeal R ≤ RingHom.ker (symToLagrangianRing R n).toRingHom := by
  rw [SchurQ.eulerIdeal_def, Ideal.span_le]
  rintro _ ⟨m, rfl⟩
  rw [SetLike.mem_coe, RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
  dsimp only
  rw [SchurQ.eulerForm_def, map_sum]
  have hs : (∑ p ∈ Finset.antidiagonal (2 * (m + 1)),
      (symToLagrangianRing R n)
        ((-1 : R) ^ p.1 •
          ((DirectSum.of _ p.1 (stableHsymm R p.1) : SymmetricFunction R) *
            DirectSum.of _ p.2 (stableHsymm R p.2)))) =
      ∑ p ∈ Finset.antidiagonal (2 * (m + 1)),
        (-1 : R) ^ p.1 • (lagrangianClass R n p.1 * lagrangianClass R n p.2) :=
    Finset.sum_congr rfl fun p _ ↦ by
      rw [map_smul, map_mul, symToLagrangianRing_of_stableHsymm,
        symToLagrangianRing_of_stableHsymm]
  rw [hs]
  exact sum_antidiagonal_neg_one_pow_lagrangianClass_mul_eq_zero R n (by omega)

/-- **Canonical $R$-algebra specialization** $\pi_n : \Omega_R \to R_n^{\mathrm{LG}}(R)$ sending
$q_k \mapsto e_k$. -/
noncomputable def schurQToLagrangianRing (R : Type*) [CommRing R] (n : ℕ) :
    SchurQ.SchurQAlg R →ₐ[R] LagrangianCohomologyRing R n :=
  Ideal.Quotient.liftₐ (SchurQ.eulerIdeal R) (symToLagrangianRing R n)
    fun _ hx ↦ RingHom.mem_ker.mp (eulerIdeal_le_ker_symToLagrangianRing R n hx)

@[simp, grind =]
theorem schurQToLagrangianRing_qGen (R : Type*) [CommRing R] (n k : ℕ) :
    schurQToLagrangianRing R n (SchurQ.qGen R k) = lagrangianClass R n k := by
  rw [SchurQ.qGen_def]
  change Ideal.Quotient.liftₐ (SchurQ.eulerIdeal R) (symToLagrangianRing R n) _
      (SchurQ.thetaHom R _) = _
  rw [SchurQ.thetaHom_def, Ideal.Quotient.liftₐ_apply, Ideal.Quotient.mkₐ_eq_mk]
  exact (Ideal.Quotient.lift_mk (SchurQ.eulerIdeal R) (symToLagrangianRing R n).toRingHom _).trans
    (symToLagrangianRing_of_stableHsymm R n k)

/-- Surjectivity of `schurQToLagrangianRing R n`. -/
theorem schurQToLagrangianRing_surjective (R : Type*) [CommRing R] (n : ℕ) :
    Function.Surjective (schurQToLagrangianRing R n) := by
  intro x
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
  induction p using MvPolynomial.induction_on with
  | C r =>
    exact ⟨algebraMap R _ r, by rw [AlgHom.commutes]; rfl⟩
  | add f g hf hg =>
    obtain ⟨uf, huf⟩ := hf; obtain ⟨ug, hug⟩ := hg
    exact ⟨uf + ug, by rw [map_add, huf, hug, map_add]⟩
  | mul_X f i hf =>
    obtain ⟨uf, huf⟩ := hf
    refine ⟨uf * SchurQ.qGen R (i.val + 1), ?_⟩
    have hi : ((i.val + 1 : ℕ) : ℤ) = (i.val : ℤ) + 1 := by omega
    rw [map_mul, huf, schurQToLagrangianRing_qGen, map_mul, lagrangianClass_def, hi,
      lagrangianPolyGen_coe_fin]

private theorem schurQToLagrangianRing_qPartition (R : Type*) [CommRing R] (n : ℕ) {d : ℕ}
    (μ : d.Partition) :
    schurQToLagrangianRing R n (SchurQ.qPartition R μ) =
      (μ.parts.map fun a : ℕ ↦ lagrangianClass R n a).prod := by
  rw [SchurQ.qPartition_def, map_multiset_prod (schurQToLagrangianRing R n), Multiset.map_map]
  exact congrArg Multiset.prod (Multiset.map_congr rfl fun a _ ↦ schurQToLagrangianRing_qGen R n a)

/-- `schurQToLagrangianRing R n` maps `SchurQ.degreeSubmodule R d` into
`lagrangianGradedPiece R n d`. -/
theorem schurQToLagrangianRing_mem_lagrangianGradedPiece (R : Type*) [CommRing R] {n d : ℕ}
    {x : SchurQ.SchurQAlg R} (hx : x ∈ SchurQ.degreeSubmodule R d) :
    schurQToLagrangianRing R n x ∈ lagrangianGradedPiece R n d := by
  have hx_eq : x = ((∑ μ : distincts d,
      (SchurQ.qStrictBasisDegree R d).repr ⟨x, hx⟩ μ • SchurQ.qStrictBasisDegree R d μ :
        SchurQ.degreeSubmodule R d) : SchurQ.SchurQAlg R) :=
    congrArg Subtype.val ((SchurQ.qStrictBasisDegree R d).sum_repr ⟨x, hx⟩).symm
  rw [hx_eq, Submodule.coe_sum, map_sum (schurQToLagrangianRing R n)]
  refine Submodule.sum_mem _ fun μ _ ↦ ?_
  rw [Submodule.coe_smul, AlgHom.map_smul_of_tower (schurQToLagrangianRing R n),
    SchurQ.coe_qStrictBasisDegree_apply, schurQToLagrangianRing_qPartition]
  refine Submodule.smul_mem _ _ ?_
  suffices ∀ s : Multiset ℕ,
      (s.map fun a : ℕ ↦ lagrangianClass R n a).prod ∈ lagrangianGradedPiece R n s.sum by
    simpa only [μ.1.parts_sum] using this μ.1.parts
  intro s; induction s using Multiset.induction_on with
  | empty =>
    simpa using (instGradedMonoidLagrangianGradedPiece R n).one_mem
  | cons a s ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, Multiset.sum_cons]
    have ha := lagrangianClass_mem_lagrangianGradedPiece R n (r := a) (Int.natCast_nonneg a)
    rw [Int.toNat_natCast] at ha
    exact (instGradedMonoidLagrangianGradedPiece R n).mul_mem ha ih

/-- **Length/width truncation of Pfaffian Schur $Q$-functions**: whenever $n < \mu_0$,
$\pi_n(Q_\mu) = 0$ in `LagrangianCohomologyRing R n`. -/
theorem schurQToLagrangianRing_pfaffianSchurQ_eq_zero_of_lt_rowLen (R : Type*) [CommRing R]
    {n : ℕ} {μ : YoungDiagram} (h : n < μ.rowLen 0) :
    schurQToLagrangianRing R n (SchurQ.pfaffianSchurQ R μ) = 0 := by
  have hcol_pos : 0 < μ.colLen 0 :=
    YoungDiagram.mem_iff_lt_colLen.mp (YoungDiagram.mem_iff_lt_rowLen.mpr (by omega))
  set v := μ.rowLens
  have hv_len : 0 < v.length := by rwa [YoungDiagram.length_rowLens]
  set m' := (v.length + 1) / 2
  have hm'_pos : 1 ≤ m' := by omega
  obtain ⟨m, hm_eq⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m' ≠ 0)
  have hm2 : 2 * ((v.length + 1) / 2) = 2 * (m + 1) := by omega
  let φ : SchurQ.SchurQAlg R →+* LagrangianCohomologyRing R n :=
    (schurQToLagrangianRing R n).toRingHom
  change φ (SchurQ.pfaffianSchurQ R μ) = 0
  rw [SchurQ.pfaffianSchurQ_def, SchurQ.pfaffianSchurQList_def,
    ← (SchurQ.isAlternating_qPairMatrix R v).map_pfaffian φ]
  let M' : Matrix (Fin (2 * (m + 1))) (Fin (2 * (m + 1))) (LagrangianCohomologyRing R n) :=
    Matrix.reindex (finCongr hm2) (finCongr hm2) ((SchurQ.qPairMatrix R v).map φ)
  have hM'_alt : M'.IsAlternating :=
    ((SchurQ.isAlternating_qPairMatrix R v).map φ).submatrix _
  have hpf_eq : ((SchurQ.isAlternating_qPairMatrix R v).map φ).pfaffian = hM'_alt.pfaffian :=
    Matrix.IsAlternating.pfaffian_eq_of_eq _ hM'_alt hm_eq fun i j ↦ rfl
  rw [hpf_eq, Matrix.IsAlternating.pfaffian_succ]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  suffices hrow0 : M' 0 (Fin.cast (by omega) k.succ) = 0 by rw [hrow0, mul_zero, zero_mul]
  dsimp only [M', Matrix.reindex_apply, Matrix.submatrix_apply, finCongr_symm, finCongr_apply,
    Matrix.map_apply]
  rw [SchurQ.qPairMatrix_apply]
  have hv0 : v.getD 0 0 = μ.rowLen 0 := YoungDiagram.getD_rowLens μ 0
  set j_idx : ℕ := (Fin.cast (by omega) k.succ : Fin (2 * m')).val
  have _hj_pos : 0 < j_idx := by simp [j_idx]
  have hvj : v.getD j_idx 0 ≤ μ.rowLen 0 := by
    rw [YoungDiagram.getD_rowLens μ j_idx]
    exact μ.rowLen_anti 0 j_idx (Nat.zero_le _)
  change schurQToLagrangianRing R n (SchurQ.qPair R (v.getD 0 0) (v.getD j_idx 0)) = 0
  rw [hv0]
  by_cases hlt : v.getD j_idx 0 < μ.rowLen 0
  · rw [SchurQ.qPair_of_gt R hlt, map_add, map_mul, schurQToLagrangianRing_qGen,
      lagrangianClass_of_gt R n (by exact_mod_cast h), zero_mul, zero_add,
      AlgHom.map_smul_of_tower, map_sum]
    rw [Finset.sum_eq_zero fun a _ ↦ ?_, smul_zero]
    rw [AlgHom.map_smul_of_tower, map_mul, schurQToLagrangianRing_qGen,
      lagrangianClass_of_gt R n (by exact_mod_cast (by omega : n < μ.rowLen 0 + a)), zero_mul,
      smul_zero]
  · have heq : v.getD j_idx 0 = μ.rowLen 0 := by omega
    rw [heq, SchurQ.qPair_self, map_zero]

/-- Strict partitions of weight $d$ whose largest part is at most $n$. -/
abbrev BoundedDistincts (n d : ℕ) : Type :=
  {μ : distincts d // (ofPartition μ.1).rowLen 0 ≤ n}

private theorem part_le_of_rowLen_ofPartition_le {d n : ℕ} {μ : d.Partition}
    (h : (ofPartition μ).rowLen 0 ≤ n) {a : ℕ} (ha : a ∈ μ.parts) : a ≤ n := by
  have hmem_sort : a ∈ μ.parts.sort (· ≥ ·) := (Multiset.mem_sort (· ≥ ·)).mpr ha
  rw [← YoungDiagram.rowLens_ofPartition_eq_sort_parts] at hmem_sort
  obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hmem_sort
  have hgd := YoungDiagram.getD_rowLens (ofPartition μ) idx
  rw [List.getD_eq_getElem _ 0 hidx] at hgd
  rw [hgd]
  exact ((ofPartition μ).rowLen_anti 0 idx (Nat.zero_le _)).trans h

private noncomputable def finsetToBoundedDistincts (n d : ℕ)
    (s : {s : Finset (Fin n) // ∑ i ∈ s, (i.val + 1) = d}) : BoundedDistincts n d :=
  let p : d.Partition :=
    ⟨s.1.val.map fun i : Fin n ↦ i.val + 1,
     fun {a} ha ↦ by obtain ⟨i, _, rfl⟩ := Multiset.mem_map.mp ha; omega,
     s.2⟩
  ⟨⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ p,
      s.1.nodup.map fun i j hij ↦ Fin.ext (by omega)⟩⟩,
   by
     by_cases hc : 0 < (ofPartition p).colLen 0
     · have hlen : 0 < (ofPartition p).rowLens.length := by rwa [YoungDiagram.length_rowLens]
       have hgd := YoungDiagram.getD_rowLens (ofPartition p) 0
       rw [List.getD_eq_getElem _ 0 hlen] at hgd
       have hmem : (ofPartition p).rowLens[0] ∈ p.parts :=
         (Multiset.mem_sort (· ≥ ·)).mp
           (YoungDiagram.rowLens_ofPartition_eq_sort_parts p ▸ List.getElem_mem hlen)
       obtain ⟨i, _, hi_eq⟩ := Multiset.mem_map.mp hmem
       rw [← hgd, ← hi_eq]; omega
     · rw [(ofPartition p).rowLen_eq_zero_of_colLen_le (by omega)]; exact Nat.zero_le n⟩

private theorem boundedDistinctsSet_map {n d : ℕ} (μ : BoundedDistincts n d) :
    (((Finset.univ.filter fun i : Fin n ↦ i.val + 1 ∈ μ.1.1.parts).val.map
      fun i : Fin n ↦ i.val + 1)) = μ.1.1.parts := by
  refine (Multiset.Nodup.ext
    ((Finset.univ.filter fun i : Fin n ↦ i.val + 1 ∈ μ.1.1.parts).nodup.map
      fun i j hij ↦ Fin.ext (by omega))
    (Finset.mem_filter.mp μ.1.2).2).mpr fun a ↦ ?_
  simp only [Multiset.mem_map, Finset.mem_val, Finset.mem_filter, Finset.mem_univ, true_and]
  refine ⟨fun ⟨_, hi, hia⟩ ↦ hia ▸ hi, fun ha ↦ ?_⟩
  have ha1 : 1 ≤ a := μ.1.1.parts_pos ha
  have han : a ≤ n := part_le_of_rowLen_ofPartition_le μ.2 ha
  exact ⟨⟨a - 1, by omega⟩, by simpa [show a - 1 + 1 = a by omega] using ha, by simp; omega⟩

private def boundedDistinctsToFinset (n d : ℕ) (μ : BoundedDistincts n d) :
    {s : Finset (Fin n) // ∑ i ∈ s, (i.val + 1) = d} :=
  ⟨Finset.univ.filter fun i : Fin n ↦ i.val + 1 ∈ μ.1.1.parts,
   (congrArg Multiset.sum (boundedDistinctsSet_map μ)).trans μ.1.1.parts_sum⟩

private noncomputable def boundedDistinctsEquivFinset (n d : ℕ) :
    BoundedDistincts n d ≃ {s : Finset (Fin n) // ∑ i ∈ s, (i.val + 1) = d} where
  toFun := boundedDistinctsToFinset n d
  invFun := finsetToBoundedDistincts n d
  left_inv μ := Subtype.ext (Subtype.ext (Nat.Partition.ext (boundedDistinctsSet_map μ)))
  right_inv s := Subtype.ext <| Finset.ext fun i ↦ by
    simp only [boundedDistinctsToFinset, finsetToBoundedDistincts, Finset.mem_filter,
      Finset.mem_univ, true_and, Multiset.mem_map, Finset.mem_val]
    exact ⟨fun ⟨j, hj, hji⟩ ↦ (Fin.ext (by omega) : j = i) ▸ hj, fun hi ↦ ⟨i, hi, rfl⟩⟩

private noncomputable def lagPfaffianDegVec (R : Type*) [CommRing R] (n d : ℕ)
    (μ : BoundedDistincts n d) : lagrangianGradedPiece R n d :=
  ⟨schurQToLagrangianRing R n (SchurQ.pfaffianSchurQ R (ofPartition μ.1.1)),
   schurQToLagrangianRing_mem_lagrangianGradedPiece R
     (by have hm := SchurQ.pfaffianSchurQ_mem_degreeSubmodule R (ofPartition μ.1.1)
         rwa [YoungDiagram.card_ofPartition] at hm)⟩

private theorem top_le_span_lagPfaffianDegVec (R : Type*) [CommRing R] (n d : ℕ) :
    ⊤ ≤ Submodule.span R (Set.range (lagPfaffianDegVec R n d)) := by
  rw [← (lagrangianGradedBasis R n d).span_eq, Submodule.span_le]
  rintro _ ⟨s, rfl⟩
  let μ₀ := finsetToBoundedDistincts n d s
  have hq_eq : schurQToLagrangianRing R n (SchurQ.qPartition R μ₀.1.1) =
      lagrangianSquarefreeClass R n s.1 := by
    rw [schurQToLagrangianRing_qPartition]
    change ((s.1.val.map fun i : Fin n ↦ i.val + 1).map
      fun a : ℕ ↦ lagrangianClass R n a).prod = ∏ i ∈ s.1, lagrangianClass R n (i.val + 1)
    rw [Multiset.map_map]; rfl
  have hmem_deg : SchurQ.qPartition R μ₀.1.1 ∈ SchurQ.degreeSubmodule R d :=
    SchurQ.qPartition_mem_degreeSubmodule μ₀.1.1
  have hexp := congrArg Subtype.val
    ((SchurQ.pfaffianSchurQBasisDegree R d).sum_repr ⟨SchurQ.qPartition R μ₀.1.1, hmem_deg⟩)
  rw [Submodule.coe_sum] at hexp
  have hproj := congrArg (schurQToLagrangianRing R n) hexp.symm
  rw [hq_eq, map_sum (schurQToLagrangianRing R n)] at hproj
  have hgoal_eq : lagrangianGradedBasis R n d s =
      ∑ ν : BoundedDistincts n d,
        (SchurQ.pfaffianSchurQBasisDegree R d).repr
          ⟨SchurQ.qPartition R μ₀.1.1, hmem_deg⟩ ν.1 • lagPfaffianDegVec R n d ν := by
    apply Subtype.ext; rw [coe_lagrangianGradedBasis_apply, hproj, Submodule.coe_sum]
    have hsplit : ∑ τ : distincts d,
        schurQToLagrangianRing R n (((SchurQ.pfaffianSchurQBasisDegree R d).repr
          ⟨SchurQ.qPartition R μ₀.1.1, hmem_deg⟩ τ •
            SchurQ.pfaffianSchurQBasisDegree R d τ : SchurQ.degreeSubmodule R d) :
          SchurQ.SchurQAlg R) =
        ∑ ν : BoundedDistincts n d, (SchurQ.pfaffianSchurQBasisDegree R d).repr
          ⟨SchurQ.qPartition R μ₀.1.1, hmem_deg⟩ ν.1 •
          schurQToLagrangianRing R n (SchurQ.pfaffianSchurQ R (ofPartition ν.1.1)) := by
      rw [← Finset.sum_subtype (Finset.univ.filter fun τ : distincts d ↦
          (ofPartition τ.1).rowLen 0 ≤ n) (fun _ ↦ by simp)
          (fun τ ↦ (SchurQ.pfaffianSchurQBasisDegree R d).repr
            ⟨SchurQ.qPartition R μ₀.1.1, hmem_deg⟩ τ •
            schurQToLagrangianRing R n (SchurQ.pfaffianSchurQ R (ofPartition τ.1)))]
      symm
      refine (Finset.sum_subset (Finset.subset_univ _) fun τ _ hnot ↦ ?_).trans
        (Finset.sum_congr rfl fun τ _ ↦ ?_)
      · have hgt : n < (ofPartition τ.1).rowLen 0 := by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hnot; exact hnot
        rw [schurQToLagrangianRing_pfaffianSchurQ_eq_zero_of_lt_rowLen R hgt, smul_zero]
      · rw [Submodule.coe_smul, AlgHom.map_smul_of_tower,
          SchurQ.coe_pfaffianSchurQBasisDegree_apply]
    exact hsplit
  rw [hgoal_eq]
  exact Submodule.sum_mem _ fun ν _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨ν, rfl⟩)

/-- **Graded Pfaffian Schur $Q$-basis of `lagrangianGradedPiece R n d`** over **every** commutative
ring `R`, indexed by `BoundedDistincts n d`. -/
noncomputable def lagrangianPfaffianBasisDegree (R : Type*) [CommRing R] (n d : ℕ) :
    Module.Basis (BoundedDistincts n d) R (lagrangianGradedPiece R n d) := by
  let b₀ := (lagrangianGradedBasis R n d).reindex (boundedDistinctsEquivFinset n d).symm
  let T : lagrangianGradedPiece R n d →ₗ[R] lagrangianGradedPiece R n d :=
    b₀.constr R (lagPfaffianDegVec R n d)
  have hsurj : Function.Surjective T := by
    rw [← LinearMap.range_eq_top, eq_top_iff]
    refine (top_le_span_lagPfaffianDegVec R n d).trans (Submodule.span_le.mpr ?_)
    rintro _ ⟨μ, rfl⟩; exact ⟨b₀ μ, b₀.constr_basis R _ μ⟩
  exact b₀.map (LinearEquiv.ofBijective T
    (OrzechProperty.bijective_of_surjective_endomorphism T hsurj))

@[simp, grind =] theorem coe_lagrangianPfaffianBasisDegree_apply (R : Type*) [CommRing R] (n d : ℕ)
    (μ : BoundedDistincts n d) :
    (lagrangianPfaffianBasisDegree R n d μ : LagrangianCohomologyRing R n) =
      schurQToLagrangianRing R n (SchurQ.pfaffianSchurQ R (ofPartition μ.1.1)) := by
  rw [lagrangianPfaffianBasisDegree]
  let b₀ := (lagrangianGradedBasis R n d).reindex (boundedDistinctsEquivFinset n d).symm
  change (b₀.constr R (lagPfaffianDegVec R n d) (b₀ μ) : LagrangianCohomologyRing R n) = _
  rw [b₀.constr_basis R _ μ]; rfl

/-- **Global Pfaffian Schur $Q$-basis of `LagrangianCohomologyRing R n`** over **every** commutative
ring `R`, indexed by `(Σ d : ℕ, BoundedDistincts n d)`. -/
noncomputable def lagrangianPfaffianBasis (R : Type*) [CommRing R] (n : ℕ) :
    Module.Basis (Σ d : ℕ, BoundedDistincts n d) R (LagrangianCohomologyRing R n) :=
  (isInternal_lagrangianGradedPiece R n).collectedBasis (lagrangianPfaffianBasisDegree R n)

@[simp, grind =] theorem lagrangianPfaffianBasis_apply (R : Type*) [CommRing R] (n : ℕ)
    (p : Σ d : ℕ, BoundedDistincts n d) :
    lagrangianPfaffianBasis R n p =
      schurQToLagrangianRing R n (SchurQ.pfaffianSchurQ R (ofPartition p.2.1.1)) := by
  rw [lagrangianPfaffianBasis, DirectSum.IsInternal.collectedBasis_coe]
  exact coe_lagrangianPfaffianBasisDegree_apply R n p.1 p.2

end SchurQProjection

end PaperLib.AlgebraicTopology
