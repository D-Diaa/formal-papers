module

public import TauCeti.LowDimTopology.Plumbing.BlowUp
public import TauCeti.LowDimTopology.Plumbing.E8
public import TauCeti.LowDimTopology.Plumbing.EdgeBlowUp
public import TauCeti.LowDimTopology.Plumbing.Maslov.Basic
public import TauCeti.LowDimTopology.Plumbing.OneVertex
public import TauCeti.LowDimTopology.Plumbing.SpinC

import PaperLib.LowDimTopology.Plumbing.Basic
import PaperLib.LowDimTopology.Plumbing.ChainSymmetry
import TauCeti.LowDimTopology.Plumbing.Weight.BlowUp

/-!
# Rational Covector Pairing, Absolute Maslov Grading, and the Lattice `d`-Invariant

This module develops the rational inverse intersection pairing on covectors of a finite plumbing
lattice, proves determinant sign reversal and orthogonal covector-square splitting under Neumann's
vertex and edge blow-up moves, defines the Ozsváth–Szabó–Némethi lattice correction term
(`d`-invariant) and establishes its invariance under $\mathrm{Spin}^c$ equivalence, conjugation, and
Neumann blow-ups on negative-definite plumbings, lifts the relative Maslov grading to the absolute
$\mathbb{Q}$-valued Maslov grading locating the minimal `U`-tower generator of lattice homology in
exact degree `dInvariant`, and computes closed-form values for the empty plumbing, the
negative-definite $E_8$ plumbing (Poincaré homology sphere), and negative-framing one-vertex lens
space plumbings.

## Main declarations

* `PlumbingGraph.covectorPairing`, `PlumbingGraph.covectorSquare`: the rational
  inverse intersection pairing $\langle k, \ell \rangle_{A^{-1}} \in \mathbb{Q}$ and covector square
  $k^2 \in \mathbb{Q}$ defined via the adjugate and determinant of `intersectionMatrix`.
* `PlumbingGraph.covectorPairing_eq_dotProduct_inv_mulVec`,
  `PlumbingGraph.covectorPairing_mulVec_right`,
  `PlumbingGraph.covectorSquare_mulVec`,
  `PlumbingGraph.IsNegativeDefinite.covectorSquare_nonpos`,
  `PlumbingGraph.IsNegativeDefinite.covectorSquare_eq_zero_iff`,
  `PlumbingGraph.covectorSquare_add_two_mulVec`: inverse-matrix realization, Poincaré-dual
  evaluation, negative definiteness on covectors, and $(k + 2 A m)^2 = k^2 - 8 \chi_k(m)$.
* `PlumbingGraph.det_intersectionMatrix_blowUpVertex`,
  `PlumbingGraph.det_intersectionMatrix_blowUpEdge`,
  `PlumbingGraph.covectorPairing_blowUpCovectorEquiv`,
  `PlumbingGraph.covectorSquare_blowUpCovectorEquiv`,
  `PlumbingGraph.covectorPairing_blowUpEdgeCovectorEquiv`,
  `PlumbingGraph.covectorSquare_blowUpEdgeCovectorEquiv`: exact determinant sign reversal
  $\det \widehat{A} = -\det A$ and orthogonal covector splittings under vertex and edge blow-ups.
* `PlumbingGraph.dInvariant`, `PlumbingGraph.orbitDInvariant`,
  `PlumbingGraph.dInvariant_eq_of_isSpinCEquivalent`,
  `PlumbingGraph.dInvariant_conjugate`,
  `PlumbingGraph.dInvariant_blowUpCharacteristic`,
  `PlumbingGraph.dInvariant_blowUpEdgeCharacteristic`: the lattice correction term, its
  descent to $\mathrm{Spin}^c$ orbits, conjugation symmetry, and Neumann blow-up invariance.
* `PlumbingCube.absMaslovDegree`, `PlumbingCube.absMaslovDegree_add_two_mulVec`,
  `PlumbingCube.absMaslovDegree_mk_empty_le_dInvariant`,
  `PlumbingCube.absMaslovDegree_mk_empty_eq_dInvariant_iff`,
  `PlumbingGraph.exists_tower_generator_absMaslovDegree_eq_dInvariant`: the absolute
  $\mathbb{Q}$-valued Maslov grading, its simultaneous $\mathrm{Spin}^c$ shift invariance, and the
  realization of `dInvariant` as the exact degree of a free `𝔽₂[U]`-tower generator.
* `PlumbingGraph.dInvariant_of_isEmpty`, `PlumbingGraph.e8Plumbing_dInvariant_canonical`,
  `PlumbingGraph.oneVertexPlumbing_dInvariant`,
  `PlumbingGraph.oneVertexPlumbing_neg_two_dInvariant_canonical`,
  `PlumbingGraph.oneVertexPlumbing_neg_two_dInvariant_two`: closed-form evaluations on $S^3$, the
  Poincaré homology sphere ($d = 2$), and lens spaces $L(-w, 1)$ ($1/4$ and $-1/4$ on
  $\mathbb{RP}^3$).
-/

public section

open scoped Matrix
open TauCeti

namespace PlumbingGraph

open TauCeti.PlumbingGraph

/-! ### 1. Rational inverse intersection pairing and covector square -/

section CovectorPairing

variable {V : Type*} [DecidableEq V] [Fintype V] (P : PlumbingGraph V)

/-- The rational inverse intersection pairing of covectors `k, l : V → ℤ` of a finite plumbing
graph `P`, defined via the adjugate and determinant of `P.intersectionMatrix` as
`((∑ v, k v * (adj(A) *ᵥ l) v) : ℚ) / (det A : ℚ)`. -/
def covectorPairing (k l : V → ℤ) : ℚ :=
  ((∑ v, k v * (P.intersectionMatrix.adjugate.mulVec l) v : ℤ) : ℚ) / (P.intersectionMatrix.det : ℚ)

/-- The rational covector square `k² = ⟨k, k⟩_{A⁻¹}` of a covector `k : V → ℤ`. -/
def covectorSquare (k : V → ℤ) : ℚ := covectorPairing P k k

/-- Defining formula for `covectorPairing` via the adjugate and determinant of
`P.intersectionMatrix`. -/
theorem covectorPairing_def (k l : V → ℤ) :
    covectorPairing P k l =
      ((∑ v, k v * (P.intersectionMatrix.adjugate.mulVec l) v : ℤ) : ℚ) /
        (P.intersectionMatrix.det : ℚ) := (rfl)

/-- Defining formula for `covectorSquare` as the self-pairing `covectorPairing P k k`. -/
theorem covectorSquare_def (k : V → ℤ) : covectorSquare P k = covectorPairing P k k := (rfl)

/-- The rational inverse intersection pairing is symmetric, since `P.intersectionMatrix` and hence
its adjugate are symmetric. -/
theorem covectorPairing_comm (k l : V → ℤ) :
    covectorPairing P k l = covectorPairing P l k := by
  rw [covectorPairing_def, covectorPairing_def]; congr 2
  change (k ⬝ᵥ (P.intersectionMatrix.adjugate *ᵥ l)) = (l ⬝ᵥ (P.intersectionMatrix.adjugate *ᵥ k))
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
    P.intersectionMatrix_isSymm.adjugate.eq, dotProduct_comm]

/-- Pairing the zero covector on the left gives zero. -/
@[simp, grind =] theorem covectorPairing_zero_left (l : V → ℤ) : covectorPairing P 0 l = 0 := by
  simp [covectorPairing_def]

/-- Pairing against the zero covector on the right gives zero. -/
@[simp, grind =] theorem covectorPairing_zero_right (k : V → ℤ) : covectorPairing P k 0 = 0 := by
  simp [covectorPairing_def]

/-- Additivity of `covectorPairing` in its left covector argument. -/
@[simp, grind =] theorem covectorPairing_add_left (k₁ k₂ l : V → ℤ) :
    covectorPairing P (k₁ + k₂) l = covectorPairing P k₁ l + covectorPairing P k₂ l := by
  rw [covectorPairing_def, covectorPairing_def, covectorPairing_def, ← add_div]
  congr 1; push_cast; rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun v _ ↦ by simp only [Pi.add_apply, Int.cast_add]; ring

/-- Additivity of `covectorPairing` in its right covector argument. -/
@[simp, grind =] theorem covectorPairing_add_right (k l₁ l₂ : V → ℤ) :
    covectorPairing P k (l₁ + l₂) = covectorPairing P k l₁ + covectorPairing P k l₂ := by
  rw [covectorPairing_comm P k (l₁ + l₂), covectorPairing_add_left,
    covectorPairing_comm P l₁ k, covectorPairing_comm P l₂ k]

/-- Negating the left covector negates `covectorPairing`. -/
@[simp, grind =] theorem covectorPairing_neg_left (k l : V → ℤ) :
    covectorPairing P (-k) l = -covectorPairing P k l := by
  rw [covectorPairing_def, covectorPairing_def, ← neg_div]
  congr 1; push_cast; rw [← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun v _ ↦ by simp only [Pi.neg_apply, Int.cast_neg, neg_mul]

/-- Negating the right covector negates `covectorPairing`. -/
@[simp, grind =] theorem covectorPairing_neg_right (k l : V → ℤ) :
    covectorPairing P k (-l) = -covectorPairing P k l := by
  rw [covectorPairing_comm P k (-l), covectorPairing_neg_left, covectorPairing_comm]

/-- Subtraction linearity of `covectorPairing` in its left covector argument. -/
@[simp, grind =] theorem covectorPairing_sub_left (k₁ k₂ l : V → ℤ) :
    covectorPairing P (k₁ - k₂) l = covectorPairing P k₁ l - covectorPairing P k₂ l := by
  rw [sub_eq_add_neg, covectorPairing_add_left, covectorPairing_neg_left, sub_eq_add_neg]

/-- Subtraction linearity of `covectorPairing` in its right covector argument. -/
@[simp, grind =] theorem covectorPairing_sub_right (k l₁ l₂ : V → ℤ) :
    covectorPairing P k (l₁ - l₂) = covectorPairing P k l₁ - covectorPairing P k l₂ := by
  rw [sub_eq_add_neg, covectorPairing_add_right, covectorPairing_neg_right, sub_eq_add_neg]

/-- Integer scalar homogeneity of `covectorPairing` in the left argument. -/
@[grind =] theorem covectorPairing_smul_left (c : ℤ) (k l : V → ℤ) :
    covectorPairing P (c • k) l = (c : ℚ) * covectorPairing P k l := by
  rw [covectorPairing_def, covectorPairing_def, mul_div_assoc']
  congr 1; push_cast; rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun v _ ↦ by
    simp only [Pi.smul_apply, smul_eq_mul, Int.cast_mul, mul_assoc]

/-- Pointwise integer-cast multiplication homogeneity of `covectorPairing` on the left. -/
@[simp, grind =] theorem covectorPairing_intCast_mul_left (c : ℤ) (k l : V → ℤ) :
    covectorPairing P ((c : V → ℤ) * k) l = (c : ℚ) * covectorPairing P k l := by
  rw [← zsmul_eq_mul, covectorPairing_smul_left]

/-- Integer scalar homogeneity of `covectorPairing` in the right argument. -/
@[grind =] theorem covectorPairing_smul_right (c : ℤ) (k l : V → ℤ) :
    covectorPairing P k (c • l) = (c : ℚ) * covectorPairing P k l := by
  rw [covectorPairing_comm P k (c • l), covectorPairing_smul_left, covectorPairing_comm]

/-- Pointwise integer-cast multiplication homogeneity of `covectorPairing` on the right. -/
@[simp, grind =] theorem covectorPairing_intCast_mul_right (c : ℤ) (k l : V → ℤ) :
    covectorPairing P k ((c : V → ℤ) * l) = (c : ℚ) * covectorPairing P k l := by
  rw [← zsmul_eq_mul, covectorPairing_smul_right]

/-- The zero covector has rational covector square zero. -/
@[simp, grind =] theorem covectorSquare_zero : covectorSquare P 0 = 0 := by
  rw [covectorSquare_def, covectorPairing_zero_left]

/-- Negating a covector preserves its rational covector square. -/
@[simp, grind =] theorem covectorSquare_neg (k : V → ℤ) :
    covectorSquare P (-k) = covectorSquare P k := by
  rw [covectorSquare_def, covectorSquare_def, covectorPairing_neg_left, covectorPairing_neg_right,
    neg_neg]

/-- Scaling a covector by `c : ℤ` scales its rational covector square by `(c : ℚ) ^ 2`. -/
@[grind =] theorem covectorSquare_smul (c : ℤ) (k : V → ℤ) :
    covectorSquare P (c • k) = (c : ℚ) ^ 2 * covectorSquare P k := by
  rw [covectorSquare_def, covectorSquare_def, covectorPairing_smul_left, covectorPairing_smul_right]
  ring

/-- Scaling a covector by `(c : V → ℤ) * k` scales its rational covector square by
`(c : ℚ) ^ 2`. -/
@[simp, grind =] theorem covectorSquare_intCast_mul (c : ℤ) (k : V → ℤ) :
    covectorSquare P ((c : V → ℤ) * k) = (c : ℚ) ^ 2 * covectorSquare P k := by
  rw [← zsmul_eq_mul, covectorSquare_smul]

/-- Polarization identity for the rational covector square on a sum of covectors. -/
@[grind =] theorem covectorSquare_add (k l : V → ℤ) :
    covectorSquare P (k + l) =
      covectorSquare P k + 2 * covectorPairing P k l + covectorSquare P l := by
  rw [covectorSquare_def, covectorSquare_def, covectorSquare_def, covectorPairing_add_left,
    covectorPairing_add_right, covectorPairing_add_right, covectorPairing_comm P l k]
  ring

/-- Polarization identity for the rational covector square on a difference of covectors. -/
@[grind =] theorem covectorSquare_sub (k l : V → ℤ) :
    covectorSquare P (k - l) =
      covectorSquare P k - 2 * covectorPairing P k l + covectorSquare P l := by
  rw [sub_eq_add_neg, covectorSquare_add, covectorPairing_neg_right, covectorSquare_neg]; ring

/-- When `P.intersectionMatrix.det ≠ 0`, `covectorPairing` coincides with the rational bilinear
pairing against the inverse matrix `(P.intersectionMatrix.map (Int.cast : ℤ → ℚ))⁻¹`. -/
theorem covectorPairing_eq_dotProduct_inv_mulVec (hdet : P.intersectionMatrix.det ≠ 0)
    (k l : V → ℤ) :
    covectorPairing P k l =
      (fun v ↦ (k v : ℚ)) ⬝ᵥ
        ((P.intersectionMatrix.map (Int.cast : ℤ → ℚ))⁻¹ *ᵥ fun v ↦ (l v : ℚ)) := by
  let AQ : Matrix V V ℚ := P.intersectionMatrix.map (Int.cast : ℤ → ℚ)
  have hAQ : AQ = (Int.castRingHom ℚ).mapMatrix P.intersectionMatrix := rfl
  have hdet_eq : (P.intersectionMatrix.det : ℚ) = AQ.det := by rw [hAQ, ← RingHom.map_det]; rfl
  have hmul : AQ * AQ⁻¹ = 1 :=
    Matrix.mul_nonsing_inv AQ (isUnit_iff_ne_zero.mpr (hdet_eq ▸ Int.cast_ne_zero.mpr hdet))
  have hadjQ : AQ.adjugate = P.intersectionMatrix.adjugate.map (Int.cast : ℤ → ℚ) := by
    rw [hAQ, ← RingHom.map_adjugate]; rfl
  apply mul_right_cancel₀ (Int.cast_ne_zero.mpr hdet : (P.intersectionMatrix.det : ℚ) ≠ 0)
  rw [covectorPairing_def, div_mul_cancel₀ _ (Int.cast_ne_zero.mpr hdet)]
  have hinv : AQ.det • AQ⁻¹ = AQ.adjugate := by
    calc AQ.det • AQ⁻¹
        = (AQ.adjugate * AQ) * AQ⁻¹ := by rw [Matrix.adjugate_mul, Matrix.smul_mul, Matrix.one_mul]
      _ = AQ.adjugate * (AQ * AQ⁻¹) := Matrix.mul_assoc _ _ _
      _ = AQ.adjugate := by rw [hmul, Matrix.mul_one]
  have hvec : (P.intersectionMatrix.det : ℚ) • (AQ⁻¹ *ᵥ fun v ↦ (l v : ℚ)) =
      AQ.adjugate *ᵥ fun v ↦ (l v : ℚ) := by rw [hdet_eq, ← Matrix.smul_mulVec, hinv]
  calc ((∑ v, k v * (P.intersectionMatrix.adjugate *ᵥ l) v : ℤ) : ℚ)
      = (fun v ↦ (k v : ℚ)) ⬝ᵥ (AQ.adjugate *ᵥ fun v ↦ (l v : ℚ)) := by
          rw [hadjQ]; simp [dotProduct, Matrix.mulVec]
    _ = (fun v ↦ (k v : ℚ)) ⬝ᵥ
          ((P.intersectionMatrix.det : ℚ) • (AQ⁻¹ *ᵥ fun v ↦ (l v : ℚ))) := by rw [hvec]
    _ = ((fun v ↦ (k v : ℚ)) ⬝ᵥ (AQ⁻¹ *ᵥ fun v ↦ (l v : ℚ))) *
          (P.intersectionMatrix.det : ℚ) := by rw [dotProduct_smul, smul_eq_mul, mul_comm]

/-- When `P.intersectionMatrix.det ≠ 0`, pairing any covector `k` against a Poincaré-dual covector
`A x` recovers the evaluation `∑ v, k v * x v`. -/
theorem covectorPairing_mulVec_right (hdet : P.intersectionMatrix.det ≠ 0) (k x : V → ℤ) :
    covectorPairing P k (P.intersectionMatrix.mulVec x) = ∑ v, (k v : ℚ) * (x v : ℚ) := by
  have hadj : P.intersectionMatrix.adjugate *ᵥ (P.intersectionMatrix *ᵥ x) =
      P.intersectionMatrix.det • x := by
    rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec]
  rw [covectorPairing_def, hadj]
  have hsum : (∑ v, k v * (P.intersectionMatrix.det • x) v) =
      P.intersectionMatrix.det * ∑ v, k v * x v := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun v _ ↦ by simp only [Pi.smul_apply, smul_eq_mul]; ring
  rw [hsum, Int.cast_mul, mul_div_cancel_left₀ _ (Int.cast_ne_zero.mpr hdet)]; push_cast; rfl

/-- When `P.intersectionMatrix.det ≠ 0`, pairing `A x` on the left against `l` recovers
`∑ v, x v * l v`. -/
theorem covectorPairing_mulVec_left (hdet : P.intersectionMatrix.det ≠ 0) (x l : V → ℤ) :
    covectorPairing P (P.intersectionMatrix.mulVec x) l = ∑ v, (x v : ℚ) * (l v : ℚ) := by
  rw [covectorPairing_comm, covectorPairing_mulVec_right P hdet]
  exact Finset.sum_congr rfl fun v _ ↦ mul_comm _ _

/-- When `P.intersectionMatrix.det ≠ 0`, the inverse covector pairing on `A x` and `A y` coincides
with `P.intersectionForm x y`. -/
theorem covectorPairing_mulVec_mulVec (hdet : P.intersectionMatrix.det ≠ 0) (x y : V → ℤ) :
    covectorPairing P (P.intersectionMatrix.mulVec x) (P.intersectionMatrix.mulVec y) =
      (P.intersectionForm x y : ℚ) := by
  rw [covectorPairing_mulVec_right P hdet]
  have hsum : (∑ v, ((P.intersectionMatrix *ᵥ x) v : ℚ) * (y v : ℚ)) =
      ((∑ v, (P.intersectionMatrix *ᵥ x) v * y v : ℤ) : ℚ) := by push_cast; rfl
  rw [hsum, P.sum_intersectionMatrix_mulVec_mul x y, P.intersectionForm_isSymm.eq y x]

/-- When `P.intersectionMatrix.det ≠ 0`, the rational covector square of `A x` equals
`P.intersectionForm x x`. -/
theorem covectorSquare_mulVec (hdet : P.intersectionMatrix.det ≠ 0) (x : V → ℤ) :
    covectorSquare P (P.intersectionMatrix.mulVec x) = (P.intersectionForm x x : ℚ) := by
  rw [covectorSquare_def, covectorPairing_mulVec_mulVec P hdet]

private theorem covectorSquare_eq_intersectionForm_adjugate_div_sq
    (hdet : P.intersectionMatrix.det ≠ 0) (k : V → ℤ) :
    covectorSquare P k =
      (P.intersectionForm (P.intersectionMatrix.adjugate *ᵥ k)
          (P.intersectionMatrix.adjugate *ᵥ k) : ℚ) / (P.intersectionMatrix.det : ℚ) ^ 2 := by
  rw [P.intersectionForm_adjugate_mulVec_right k (P.intersectionMatrix.adjugate *ᵥ k),
    covectorSquare_def, covectorPairing_def, Int.cast_mul, sq,
    mul_div_mul_left _ _ (Int.cast_ne_zero.mpr hdet)]

/-- Exact $\mathrm{Spin}^c$ translation identity for the rational covector square: when
`P.intersectionMatrix.det ≠ 0`, shifting a characteristic covector `k` by `2 A m` shifts its
covector square by `-8 * χ_k(m)`. -/
theorem covectorSquare_add_two_mulVec (hdet : P.intersectionMatrix.det ≠ 0)
    (k : P.characteristicVectors) (m : V → ℤ) :
    covectorSquare P (fun v ↦ k.val v + 2 * (P.intersectionMatrix.mulVec m) v) =
      covectorSquare P k.val - 8 * (P.characteristicWeight k m : ℚ) := by
  have hfun : (fun v ↦ k.val v + 2 * (P.intersectionMatrix.mulVec m) v) =
      k.val + (2 : ℤ) • P.intersectionMatrix.mulVec m := rfl
  rw [hfun, covectorSquare_add, covectorPairing_smul_right, covectorSquare_smul,
    covectorPairing_mulVec_right P hdet, covectorSquare_mulVec P hdet]
  have hnum : (∑ v, (k.val v : ℚ) * (m v : ℚ)) + (P.intersectionForm m m : ℚ) =
      -2 * (P.characteristicWeight k m : ℚ) := by
    have hcast : ((2 * P.characteristicWeight k m : ℤ) : ℚ) =
        ((-P.characteristicWeightNumerator k.val m : ℤ) : ℚ) :=
      congrArg Int.cast (P.two_mul_characteristicWeight k m)
    rw [P.characteristicWeightNumerator_def] at hcast; push_cast at hcast; linarith
  norm_num; linarith

end CovectorPairing

section NegativeDefiniteCovector

variable {V : Type*} [DecidableEq V] [Fintype V] {P : PlumbingGraph V}

/-- On a negative-definite plumbing graph, every covector has nonpositive rational covector
square. -/
theorem IsNegativeDefinite.covectorSquare_nonpos (hP : P.IsNegativeDefinite) (k : V → ℤ) :
    covectorSquare P k ≤ 0 := by
  rw [covectorSquare_eq_intersectionForm_adjugate_div_sq P hP.det_intersectionMatrix_ne_zero k]
  exact div_nonpos_of_nonpos_of_nonneg
    (Int.cast_nonpos.mpr (hP.intersectionForm_self_nonpos (P.intersectionMatrix.adjugate *ᵥ k)))
    (sq_nonneg _)

/-- On a negative-definite plumbing graph, the rational covector square vanishes if and only if the
covector is zero. -/
@[simp] theorem IsNegativeDefinite.covectorSquare_eq_zero_iff (hP : P.IsNegativeDefinite)
    (k : V → ℤ) : covectorSquare P k = 0 ↔ k = 0 := by
  have hdet : P.intersectionMatrix.det ≠ 0 := hP.det_intersectionMatrix_ne_zero
  have hsq : (P.intersectionMatrix.det : ℚ) ^ 2 ≠ 0 := pow_ne_zero 2 (Int.cast_ne_zero.mpr hdet)
  rw [covectorSquare_eq_intersectionForm_adjugate_div_sq P hdet k, div_eq_zero_iff,
    or_iff_left hsq, Int.cast_eq_zero, hP.intersectionForm_self_eq_zero_iff]
  refine ⟨fun hadj ↦ ?_, fun hk ↦ by rw [hk]; simp⟩
  have hmul : P.intersectionMatrix *ᵥ (P.intersectionMatrix.adjugate *ᵥ k) =
      P.intersectionMatrix.det • k := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_adjugate, Matrix.smul_mulVec, Matrix.one_mulVec]
  rw [hadj, Matrix.mulVec_zero] at hmul
  exact (smul_eq_zero.mp hmul.symm).resolve_left hdet

/-- On a negative-definite plumbing graph, every nonzero covector has strictly negative rational
covector square. -/
theorem IsNegativeDefinite.covectorSquare_neg (hP : P.IsNegativeDefinite) {k : V → ℤ}
    (hk : k ≠ 0) : covectorSquare P k < 0 :=
  lt_of_le_of_ne (IsNegativeDefinite.covectorSquare_nonpos hP k)
    (mt (IsNegativeDefinite.covectorSquare_eq_zero_iff hP k).mp hk)

end NegativeDefiniteCovector

/-! ### 2. Determinant and covector splitting under Neumann vertex and edge blow-ups -/

section BlowUpSplitting

variable {V : Type*} [DecidableEq V] [Fintype V] (P : PlumbingGraph V)

private theorem det_intersectionMatrix_option_of_equiv (P' : PlumbingGraph (Option V))
    (p : V → ℤ) (φ : ((V → ℤ) × ℤ) ≃ₗ[ℤ] (Option V → ℤ))
    (hnone : ∀ x s, φ (x, s) none = s + ∑ w, p w * x w)
    (hsome : ∀ x s w, φ (x, s) (some w) = x w)
    (hform : ∀ x y s t, P'.intersectionForm (φ (x, s)) (φ (y, t)) =
      P.intersectionForm x y - s * t) :
    P'.intersectionMatrix.det = -P.intersectionMatrix.det := by
  let e : V ⊕ Unit ≃ Option V := (Equiv.optionEquivSumPUnit V).symm
  let E : Matrix (Option V) (Option V) ℤ :=
    Matrix.reindex e e
      (Matrix.fromBlocks (1 : Matrix V V ℤ) 0 (Matrix.of fun _ w ↦ p w) (1 : Matrix Unit Unit ℤ))
  have hE_det : E.det = 1 := by
    rw [Matrix.det_reindex_self, Matrix.det_fromBlocks_zero₁₂, Matrix.det_one, Matrix.det_one,
      mul_one]
  have hE_mulVec : ∀ x s, E *ᵥ (Option.elim · s x) = φ (x, s) := by
    intro x s; funext a; cases a with
    | none =>
      rw [hnone, Matrix.mulVec, dotProduct, Fintype.sum_option]
      simp [E, e, Matrix.reindex_apply, Matrix.submatrix_apply]
    | some w =>
      rw [hsome, Matrix.mulVec, dotProduct, Fintype.sum_option]
      simp [E, e, Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.one_apply]
  let B : Matrix (Option V) (Option V) ℤ :=
    Matrix.reindex e e
      (Matrix.fromBlocks P.intersectionMatrix 0 0 (Matrix.of fun _ _ : Unit ↦ (-1 : ℤ)))
  have hB_det : B.det = -P.intersectionMatrix.det := by
    rw [Matrix.det_reindex_self, Matrix.det_fromBlocks_zero₁₂]
    have h1 : (Matrix.of fun _ _ : Unit ↦ (-1 : ℤ)).det = -1 := by simp [Matrix.det_unique]
    rw [h1, mul_neg_one]
  have hcong : Eᵀ * P'.intersectionMatrix * E = B := by
    ext a b
    have hentry : ∀ (M : Matrix (Option V) (Option V) ℤ) i j,
        M i j = Pi.single i (1 : ℤ) ⬝ᵥ (M *ᵥ Pi.single j (1 : ℤ)) := fun M i j ↦ by simp
    rw [hentry (Eᵀ * P'.intersectionMatrix * E) a b, Matrix.mul_assoc, ← Matrix.mulVec_mulVec,
      ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
    have hform_eq : ∀ u z : Option V → ℤ,
        u ⬝ᵥ (P'.intersectionMatrix *ᵥ z) = P'.intersectionForm u z := fun u z ↦ by
      rw [dotProduct_comm]; exact P'.sum_intersectionMatrix_mulVec_mul z u
    rw [hform_eq]
    have hnone_vec : Pi.single (none : Option V) (1 : ℤ) = (Option.elim · (1 : ℤ) 0) := by
      funext c; cases c <;> simp
    have hsome_vec : ∀ w : V,
        Pi.single (some w : Option V) (1 : ℤ) = (Option.elim · (0 : ℤ) (Pi.single w 1)) := by
      intro w; funext c; cases c <;> simp [Pi.single_apply]
    cases a <;> cases b
    · rw [hnone_vec, hE_mulVec 0 1, hform]
      simp [B, e, Matrix.reindex_apply, Matrix.submatrix_apply]
    · rename_i w'
      rw [hnone_vec, hsome_vec w', hE_mulVec 0 1, hE_mulVec (Pi.single w' 1) 0, hform]
      simp [B, e, Matrix.reindex_apply, Matrix.submatrix_apply]
    · rename_i w
      rw [hsome_vec w, hnone_vec, hE_mulVec (Pi.single w 1) 0, hE_mulVec 0 1, hform]
      simp [B, e, Matrix.reindex_apply, Matrix.submatrix_apply]
    · rename_i w w'
      rw [hsome_vec w, hsome_vec w', hE_mulVec (Pi.single w 1) 0,
        hE_mulVec (Pi.single w' 1) 0, hform]
      simp [B, e, Matrix.reindex_apply, Matrix.submatrix_apply]
  have hdet_cong := congrArg Matrix.det hcong
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, hE_det, one_mul, mul_one, hB_det]
    at hdet_cong
  exact hdet_cong

/-- Blowing up any finite plumbing graph `P` at a vertex `v` negates the determinant of its
intersection matrix, without any definiteness assumption on `P`. -/
theorem det_intersectionMatrix_blowUpVertex (v : V) :
    (P.blowUpVertex v).intersectionMatrix.det = -P.intersectionMatrix.det := by
  refine det_intersectionMatrix_option_of_equiv P (P.blowUpVertex v) (Pi.single v 1)
    (blowUpVertexEquiv v) (fun x s ↦ ?_) (blowUpVertexEquiv_apply_some v)
    (P.intersectionForm_blowUpVertexEquiv v)
  rw [blowUpVertexEquiv_apply_none]; simp [Pi.single_apply, add_comm]

/-- Blowing up any finite plumbing graph `P` along an edge `h : P.toSimpleGraph.Adj u v` negates
the determinant of its intersection matrix, without any definiteness assumption on `P`. -/
theorem det_intersectionMatrix_blowUpEdge (u v : V)
    (h : P.toSimpleGraph.Adj u v) :
    (P.blowUpEdge u v h).intersectionMatrix.det = -P.intersectionMatrix.det := by
  refine det_intersectionMatrix_option_of_equiv P (P.blowUpEdge u v h)
    (Pi.single u 1 + Pi.single v 1) (blowUpEdgeEquiv u v) (fun x s ↦ ?_)
    (blowUpEdgeEquiv_apply_some u v) (P.intersectionForm_blowUpEdgeEquiv u v h)
  rw [blowUpEdgeEquiv_apply_none]
  simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib, Pi.single_apply, ite_mul, one_mul,
    zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  ring

private theorem covectorPairing_option_of_equiv (hdet : P.intersectionMatrix.det ≠ 0)
    (P' : PlumbingGraph (Option V)) (hdet' : P'.intersectionMatrix.det ≠ 0)
    (φ ψ : ((V → ℤ) × ℤ) ≃ₗ[ℤ] (Option V → ℤ))
    (hform : ∀ x y s t, P'.intersectionForm (φ (x, s)) (φ (y, t)) =
      P.intersectionForm x y - s * t)
    (hdual : ∀ k x ε s, ∑ a, ψ (k, ε) a * φ (x, s) a = (∑ w, k w * x w) + ε * s)
    (k l : V → ℤ) (ε η : ℤ) :
    covectorPairing P' (ψ (k, ε)) (ψ (l, η)) =
      covectorPairing P k l - (ε : ℚ) * (η : ℚ) := by
  set d : ℤ := P.intersectionMatrix.det
  let y : V → ℤ := P.intersectionMatrix.adjugate *ᵥ l
  let z : Option V → ℤ := φ (y, -d * η)
  have hz_mulVec : P'.intersectionMatrix *ᵥ z = d • ψ (l, η) := by
    funext a
    rw [← P'.intersectionForm_single_right_eq_mulVec_apply z a, P'.intersectionForm_isSymm.eq]
    obtain ⟨⟨x, s⟩, hxs⟩ := φ.surjective (Pi.single a (1 : ℤ))
    rw [← hxs, hform x y s (-d * η), P.intersectionForm_adjugate_mulVec_right l x]
    have hpair : d * ((∑ w, l w * x w) + η * s) = d * ∑ b, ψ (l, η) b * φ (x, s) b := by
      rw [hdual l x η s]
    have hsingle : ∑ b, ψ (l, η) b * (Pi.single a (1 : ℤ) : Option V → ℤ) b = ψ (l, η) a := by
      simp [Pi.single_apply]
    rw [hxs, hsingle] at hpair; simp only [Pi.smul_apply, smul_eq_mul]; linarith
  have hdQ : (d : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hdet
  apply mul_left_cancel₀ hdQ
  rw [← covectorPairing_smul_right P' d (ψ (k, ε)) (ψ (l, η)), ← hz_mulVec,
    covectorPairing_mulVec_right P' hdet' (ψ (k, ε)) z]
  have hsum : (∑ a, (ψ (k, ε) a : ℚ) * (z a : ℚ)) =
      ((∑ w, k w * y w : ℤ) : ℚ) - (d : ℚ) * ((ε : ℚ) * (η : ℚ)) := by
    have hcast : (∑ a, (ψ (k, ε) a : ℚ) * (z a : ℚ)) =
        (((∑ w, k w * y w) + ε * (-d * η) : ℤ) : ℚ) := by exact_mod_cast hdual k y ε (-d * η)
    rw [hcast]; push_cast; ring
  rw [hsum, mul_sub, covectorPairing_def P, mul_div_cancel₀ _ hdQ]

/-- When `P.intersectionMatrix.det ≠ 0`, the inverse intersection pairing on a vertex blow-up splits
orthogonally under `blowUpCovectorEquiv`. -/
@[simp, grind =] theorem covectorPairing_blowUpCovectorEquiv {P : PlumbingGraph V}
    (hdet : P.intersectionMatrix.det ≠ 0) (v : V) (k l : V → ℤ) (ε η : ℤ) :
    covectorPairing (P.blowUpVertex v) (blowUpCovectorEquiv v (k, ε))
        (blowUpCovectorEquiv v (l, η)) = covectorPairing P k l - (ε : ℚ) * (η : ℚ) := by
  have hdet' : (P.blowUpVertex v).intersectionMatrix.det ≠ 0 := by
    rw [det_intersectionMatrix_blowUpVertex P v]; exact neg_ne_zero.mpr hdet
  exact covectorPairing_option_of_equiv P hdet (P.blowUpVertex v) hdet'
    (blowUpVertexEquiv v) (blowUpCovectorEquiv v) (P.intersectionForm_blowUpVertexEquiv v)
    (sum_blowUpCovectorEquiv_mul_blowUpVertexEquiv v) k l ε η

/-- When `P.intersectionMatrix.det ≠ 0`, the rational covector square on a vertex blow-up splits as
`covectorSquare P k - ε²` under `blowUpCovectorEquiv`. -/
@[simp, grind =] theorem covectorSquare_blowUpCovectorEquiv {P : PlumbingGraph V}
    (hdet : P.intersectionMatrix.det ≠ 0) (v : V) (k : V → ℤ) (ε : ℤ) :
    covectorSquare (P.blowUpVertex v) (blowUpCovectorEquiv v (k, ε)) =
      covectorSquare P k - (ε : ℚ) ^ 2 := by
  rw [covectorSquare_def, covectorSquare_def, covectorPairing_blowUpCovectorEquiv hdet, sq]

/-- Specialization of `covectorSquare_blowUpCovectorEquiv` to negative-definite plumbings. -/
theorem IsNegativeDefinite.covectorSquare_blowUpCovectorEquiv {P : PlumbingGraph V}
    (hP : P.IsNegativeDefinite) (v : V) (k : V → ℤ) (ε : ℤ) :
    covectorSquare (P.blowUpVertex v) (TauCeti.PlumbingGraph.blowUpCovectorEquiv v (k, ε)) =
      covectorSquare P k - (ε : ℚ) ^ 2 :=
  _root_.PlumbingGraph.covectorSquare_blowUpCovectorEquiv
    hP.det_intersectionMatrix_ne_zero v k ε

/-- When `P.intersectionMatrix.det ≠ 0`, the inverse intersection pairing on an edge blow-up splits
orthogonally under `blowUpEdgeCovectorEquiv`. -/
@[simp, grind =] theorem covectorPairing_blowUpEdgeCovectorEquiv {P : PlumbingGraph V}
    (hdet : P.intersectionMatrix.det ≠ 0) (u v : V) (h : P.toSimpleGraph.Adj u v)
    (k l : V → ℤ) (ε η : ℤ) :
    covectorPairing (P.blowUpEdge u v h) (blowUpEdgeCovectorEquiv u v (k, ε))
        (blowUpEdgeCovectorEquiv u v (l, η)) = covectorPairing P k l - (ε : ℚ) * (η : ℚ) := by
  have hdet' : (P.blowUpEdge u v h).intersectionMatrix.det ≠ 0 := by
    rw [det_intersectionMatrix_blowUpEdge P u v h]; exact neg_ne_zero.mpr hdet
  exact covectorPairing_option_of_equiv P hdet (P.blowUpEdge u v h) hdet'
    (blowUpEdgeEquiv u v) (blowUpEdgeCovectorEquiv u v)
    (P.intersectionForm_blowUpEdgeEquiv u v h)
    (sum_blowUpEdgeCovectorEquiv_mul_blowUpEdgeEquiv u v h.ne) k l ε η

/-- When `P.intersectionMatrix.det ≠ 0`, the rational covector square on an edge blow-up splits as
`covectorSquare P k - ε²` under `blowUpEdgeCovectorEquiv`. -/
@[simp, grind =] theorem covectorSquare_blowUpEdgeCovectorEquiv {P : PlumbingGraph V}
    (hdet : P.intersectionMatrix.det ≠ 0) (u v : V) (h : P.toSimpleGraph.Adj u v)
    (k : V → ℤ) (ε : ℤ) :
    covectorSquare (P.blowUpEdge u v h) (blowUpEdgeCovectorEquiv u v (k, ε)) =
      covectorSquare P k - (ε : ℚ) ^ 2 := by
  rw [covectorSquare_def, covectorSquare_def,
    covectorPairing_blowUpEdgeCovectorEquiv hdet u v h, sq]

/-- Specialization of `covectorSquare_blowUpEdgeCovectorEquiv` to negative-definite plumbings. -/
theorem IsNegativeDefinite.covectorSquare_blowUpEdgeCovectorEquiv {P : PlumbingGraph V}
    (hP : P.IsNegativeDefinite) (u v : V) (h : P.toSimpleGraph.Adj u v)
    (k : V → ℤ) (ε : ℤ) :
    covectorSquare (P.blowUpEdge u v h)
        (TauCeti.PlumbingGraph.blowUpEdgeCovectorEquiv u v (k, ε)) =
      covectorSquare P k - (ε : ℚ) ^ 2 :=
  _root_.PlumbingGraph.covectorSquare_blowUpEdgeCovectorEquiv
    hP.det_intersectionMatrix_ne_zero u v h k ε

end BlowUpSplitting

/-! ### 3. Ozsváth–Szabó–Némethi lattice correction term (`d`-invariant) -/

section DInvariant

variable {V : Type*} [DecidableEq V] [Fintype V]

/-- The Ozsváth–Szabó–Némethi lattice correction term (`d`-invariant) of a finite plumbing graph `P`
in the characteristic covector `k`, given by
`(covectorSquare P k.val + Fintype.card V) / 4 - 2 * P.sInfCharacteristicWeight k`. -/
noncomputable def dInvariant (P : PlumbingGraph V) (k : P.characteristicVectors) : ℚ :=
  (covectorSquare P k.val + (Fintype.card V : ℚ)) / 4 - 2 * (P.sInfCharacteristicWeight k : ℚ)

/-- Defining formula for `PlumbingGraph.dInvariant`. -/
theorem dInvariant_def (P : PlumbingGraph V) (k : P.characteristicVectors) :
    dInvariant P k =
      (covectorSquare P k.val + (Fintype.card V : ℚ)) / 4 -
        2 * (P.sInfCharacteristicWeight k : ℚ) := (rfl)

/-- On a negative-definite plumbing graph, shifting a characteristic covector `k` by `2 A m` leaves
`dInvariant` unchanged. -/
theorem dInvariant_add_two_mulVec {P : PlumbingGraph V} (hP : P.IsNegativeDefinite)
    (k : P.characteristicVectors) (m : V → ℤ) :
    dInvariant P ⟨fun v ↦ k.val v + 2 * (P.intersectionMatrix.mulVec m) v,
        k.property.add_two_mul⟩ = dInvariant P k := by
  rw [dInvariant_def, dInvariant_def,
    covectorSquare_add_two_mulVec P hP.det_intersectionMatrix_ne_zero k m,
    P.sInfCharacteristicWeight_add_two_mulVec hP k m, Int.cast_sub]
  ring

/-- On a negative-definite plumbing graph, $\mathrm{Spin}^c$-equivalent characteristic covectors
have equal lattice `d`-invariant. -/
theorem dInvariant_eq_of_isSpinCEquivalent {P : PlumbingGraph V} (hP : P.IsNegativeDefinite)
    {k l : P.characteristicVectors} (hkl : P.IsSpinCEquivalent k l) :
    dInvariant P k = dInvariant P l := by
  obtain ⟨m, hm⟩ := (P.isSpinCEquivalent_iff k l).mp hkl
  have hl : l = ⟨fun v ↦ k.val v + 2 * (P.intersectionMatrix.mulVec m) v,
      k.property.add_two_mul⟩ := Subtype.ext hm
  rw [hl, dInvariant_add_two_mulVec hP k m]

/-- The lattice `d`-invariant of a negative-definite plumbing graph descended to $\mathrm{Spin}^c$
characteristic orbits `P.characteristicOrbits`. -/
noncomputable def orbitDInvariant (P : PlumbingGraph V) (hP : P.IsNegativeDefinite) :
    P.characteristicOrbits → ℚ :=
  Quotient.lift (dInvariant P) fun k l hkl ↦
    dInvariant_eq_of_isSpinCEquivalent hP ((P.spinCSetoid_equiv_iff k l).mp hkl)

/-- Defining quotient-lift formula for `PlumbingGraph.orbitDInvariant`. -/
theorem orbitDInvariant_def (P : PlumbingGraph V) (hP : P.IsNegativeDefinite) :
    orbitDInvariant P hP =
      Quotient.lift (dInvariant P) fun k l hkl ↦ by
        exact dInvariant_eq_of_isSpinCEquivalent hP ((P.spinCSetoid_equiv_iff k l).mp hkl) := (rfl)

/-- Evaluating `orbitDInvariant` on the orbit of `k` recovers `dInvariant P k`. -/
@[simp, grind =] theorem orbitDInvariant_characteristicOrbit (P : PlumbingGraph V)
    (hP : P.IsNegativeDefinite) (k : P.characteristicVectors) :
    orbitDInvariant P hP (P.characteristicOrbit k) = dInvariant P k := by
  rw [orbitDInvariant_def, characteristicOrbit_eq_mk, Quotient.lift_mk]

/-- On a negative-definite plumbing graph, the lattice `d`-invariant is invariant under
$\mathrm{Spin}^c$ conjugation `k ↦ P.conjugate k`. -/
@[simp, grind =] theorem dInvariant_conjugate {P : PlumbingGraph V} (hP : P.IsNegativeDefinite)
    (k : P.characteristicVectors) : dInvariant P (P.conjugate k) = dInvariant P k := by
  obtain ⟨x₀, hx₀⟩ := P.exists_characteristicWeight_eq_sInfCharacteristicWeight (P.conjugate k)
  obtain ⟨x₁, hx₁⟩ := P.exists_characteristicWeight_eq_sInfCharacteristicWeight k
  have hle₁ := P.sInfCharacteristicWeight_le hP k (-x₀)
  have hle₂ := P.sInfCharacteristicWeight_le hP (P.conjugate k) (-x₁)
  rw [P.characteristicWeight_conjugate_neg k x₁] at hle₂
  have hsym : P.characteristicWeight k (-x₀) = P.characteristicWeight (P.conjugate k) x₀ := by
    have h := P.characteristicWeight_conjugate_neg (P.conjugate k) x₀
    rwa [P.conjugate_conjugate] at h
  have hmin : P.sInfCharacteristicWeight (P.conjugate k) = P.sInfCharacteristicWeight k := by omega
  rw [dInvariant_def, dInvariant_def, P.conjugate_val, covectorSquare_neg, hmin]

/-- Conjugation symmetry of `orbitDInvariant` on characteristic orbits of a negative-definite
plumbing graph. -/
theorem orbitDInvariant_conjugate (P : PlumbingGraph V) (hP : P.IsNegativeDefinite)
    (k : P.characteristicVectors) :
    orbitDInvariant P hP (P.characteristicOrbit (P.conjugate k)) =
      orbitDInvariant P hP (P.characteristicOrbit k) := by
  rw [orbitDInvariant_characteristicOrbit, orbitDInvariant_characteristicOrbit,
    dInvariant_conjugate hP k]

/-- **Neumann vertex blow-up invariance of the lattice `d`-invariant.** On a negative-definite
plumbing graph `P`, blowing up at any vertex `v` and equipping the exceptional sphere with any unit
value `δ : ℤˣ` (`±1`) preserves `dInvariant`. -/
@[simp, grind =] theorem dInvariant_blowUpCharacteristic {P : PlumbingGraph V}
    (hP : P.IsNegativeDefinite) (v : V) (k : P.characteristicVectors) (δ : ℤˣ)
    (hδ : Odd (δ : ℤ)) :
    dInvariant (P.blowUpVertex v) (P.blowUpCharacteristic v k (δ : ℤ) hδ) = dInvariant P k := by
  have hmin : (P.blowUpVertex v).sInfCharacteristicWeight
      (P.blowUpCharacteristic v k (δ : ℤ) hδ) = P.sInfCharacteristicWeight k :=
    P.sInfCharacteristicWeight_blowUpCharacteristic v k δ
  have hδ2 : ((δ : ℤ) : ℚ) ^ 2 = 1 := by
    simp [← Int.cast_pow, ← Units.val_pow_eq_pow_val, Int.units_sq]
  rw [dInvariant_def, dInvariant_def, blowUpCharacteristic_val,
    IsNegativeDefinite.covectorSquare_blowUpCovectorEquiv hP v k.val (δ : ℤ), hδ2,
    Fintype.card_option, Nat.cast_add, Nat.cast_one, hmin]
  ring

/-- Blowing up a negative-definite plumbing graph at a vertex preserves the lattice `d`-invariant of
the canonical characteristic covector. -/
theorem dInvariant_canonicalCharacteristic_blowUpVertex {P : PlumbingGraph V}
    (hP : P.IsNegativeDefinite) (v : V) :
    dInvariant (P.blowUpVertex v)
        ⟨(P.blowUpVertex v).canonicalCharacteristic,
          (P.blowUpVertex v).isCharacteristicVector_canonicalCharacteristic⟩ =
      dInvariant P
        ⟨P.canonicalCharacteristic, P.isCharacteristicVector_canonicalCharacteristic⟩ := by
  rw [← P.blowUpCharacteristic_canonicalCharacteristic v]
  exact dInvariant_blowUpCharacteristic hP v
    ⟨P.canonicalCharacteristic, P.isCharacteristicVector_canonicalCharacteristic⟩ (-1) (by norm_num)

/-- **Neumann edge blow-up invariance of the lattice `d`-invariant.** On a negative-definite
plumbing graph `P`, blowing up along any edge `h : P.toSimpleGraph.Adj u v` and equipping the
exceptional sphere with any unit value `δ : ℤˣ` (`±1`) preserves `dInvariant`. -/
@[simp, grind =] theorem dInvariant_blowUpEdgeCharacteristic {P : PlumbingGraph V}
    (hP : P.IsNegativeDefinite) (u v : V) (h : P.toSimpleGraph.Adj u v)
    (k : P.characteristicVectors) (δ : ℤˣ) (hδ : Odd (δ : ℤ)) :
    dInvariant (P.blowUpEdge u v h) (P.blowUpEdgeCharacteristic u v h k (δ : ℤ) hδ) =
      dInvariant P k := by
  have hmin : (P.blowUpEdge u v h).sInfCharacteristicWeight
      (P.blowUpEdgeCharacteristic u v h k (δ : ℤ) hδ) = P.sInfCharacteristicWeight k :=
    P.sInfCharacteristicWeight_blowUpEdgeCharacteristic u v h k δ
  have hδ2 : ((δ : ℤ) : ℚ) ^ 2 = 1 := by
    simp [← Int.cast_pow, ← Units.val_pow_eq_pow_val, Int.units_sq]
  rw [dInvariant_def, dInvariant_def, blowUpEdgeCharacteristic_val,
    IsNegativeDefinite.covectorSquare_blowUpEdgeCovectorEquiv hP u v h k.val (δ : ℤ), hδ2,
    Fintype.card_option, Nat.cast_add, Nat.cast_one, hmin]
  ring

/-- Blowing up a negative-definite plumbing graph along an edge preserves the lattice `d`-invariant
of the canonical characteristic covector. -/
theorem dInvariant_canonicalCharacteristic_blowUpEdge {P : PlumbingGraph V}
    (hP : P.IsNegativeDefinite) (u v : V) (h : P.toSimpleGraph.Adj u v) :
    dInvariant (P.blowUpEdge u v h)
        ⟨(P.blowUpEdge u v h).canonicalCharacteristic,
          (P.blowUpEdge u v h).isCharacteristicVector_canonicalCharacteristic⟩ =
      dInvariant P
        ⟨P.canonicalCharacteristic, P.isCharacteristicVector_canonicalCharacteristic⟩ := by
  rw [← P.blowUpEdgeCharacteristic_canonicalCharacteristic u v h]
  exact dInvariant_blowUpEdgeCharacteristic hP u v h
    ⟨P.canonicalCharacteristic, P.isCharacteristicVector_canonicalCharacteristic⟩ (-1) (by norm_num)

end DInvariant

end PlumbingGraph

/-! ### 4. Absolute `ℚ`-valued Maslov grading and minimal `U`-tower generator -/

namespace PlumbingCube

open TauCeti.PlumbingCube

section AbsMaslov

variable {V : Type*} [DecidableEq V] [Fintype V]

/-- The absolute `ℚ`-valued Maslov degree of a lattice-complex monomial generator `U ^ j C`,
obtained by shifting `TauCeti.PlumbingCube.maslovDegree P k C j` by
`(PlumbingGraph.covectorSquare P k.val + Fintype.card V) / 4`. -/
noncomputable def absMaslovDegree (P : PlumbingGraph V) (k : P.characteristicVectors)
    (C : PlumbingCube V) (j : ℕ) : ℚ :=
  (TauCeti.PlumbingCube.maslovDegree P k C j : ℚ) +
    (PlumbingGraph.covectorSquare P k.val + (Fintype.card V : ℚ)) / 4

/-- Defining formula for `PlumbingCube.absMaslovDegree`. -/
theorem absMaslovDegree_def (P : PlumbingGraph V) (k : P.characteristicVectors)
    (C : PlumbingCube V) (j : ℕ) :
    absMaslovDegree P k C j =
      (TauCeti.PlumbingCube.maslovDegree P k C j : ℚ) +
        (PlumbingGraph.covectorSquare P k.val + (Fintype.card V : ℚ)) / 4 := (rfl)

/-- Multiplication by `U` lowers the absolute rational Maslov degree by `2`. -/
@[simp, grind =] theorem absMaslovDegree_succ (P : PlumbingGraph V) (k : P.characteristicVectors)
    (C : PlumbingCube V) (j : ℕ) :
    absMaslovDegree P k C (j + 1) = absMaslovDegree P k C j - 2 := by
  rw [absMaslovDegree_def, absMaslovDegree_def, maslovDegree_succ, Int.cast_sub, Int.cast_ofNat]
  ring

/-- On a zero-dimensional cube `⟨x, ∅⟩`, the absolute Maslov degree of `U ^ j ⟨x, ∅⟩` is
`(PlumbingGraph.covectorSquare P k.val + Fintype.card V) / 4 - 2 * χ_k(x) - 2 * j`. -/
@[simp, grind =] theorem absMaslovDegree_mk_empty (P : PlumbingGraph V)
    (k : P.characteristicVectors) (x : V → ℤ) (j : ℕ) :
    absMaslovDegree P k (⟨x, ∅⟩ : PlumbingCube V) j =
      (PlumbingGraph.covectorSquare P k.val + (Fintype.card V : ℚ)) / 4 -
        2 * (P.characteristicWeight k x : ℚ) - 2 * (j : ℚ) := by
  rw [absMaslovDegree_def, maslovDegree_mk_empty]; push_cast; ring

/-- The weighted lower codimension-one boundary face lowers `absMaslovDegree` by `1`. -/
theorem absMaslovDegree_lowerFace (P : PlumbingGraph V) (k : P.characteristicVectors)
    (C : PlumbingCube V) {v : V} (hv : v ∈ C.directions) (j : ℕ) :
    absMaslovDegree P k (C.lowerFace v hv) (j + characteristicLowerFaceExponent P k C v) =
      absMaslovDegree P k C j - 1 := by
  rw [absMaslovDegree_def, absMaslovDegree_def, maslovDegree_lowerFace P k C hv j,
    Int.cast_sub, Int.cast_one]; ring

/-- The weighted upper codimension-one boundary face lowers `absMaslovDegree` by `1`. -/
theorem absMaslovDegree_upperFace (P : PlumbingGraph V) (k : P.characteristicVectors)
    (C : PlumbingCube V) {v : V} (hv : v ∈ C.directions) (j : ℕ) :
    absMaslovDegree P k (C.upperFace v hv) (j + characteristicUpperFaceExponent P k C hv) =
      absMaslovDegree P k C j - 1 := by
  rw [absMaslovDegree_def, absMaslovDegree_def, maslovDegree_upperFace P k C hv j,
    Int.cast_sub, Int.cast_one]; ring

/-- Shifting the characteristic covector by `2 A m` and translating a cube's base point by `-m`
subtracts `χ_k(m)` from the bundled cube weight. -/
theorem characteristicWeight_add_two_mulVec (P : PlumbingGraph V)
    (k : P.characteristicVectors) (m : V → ℤ) (C : PlumbingCube V) :
    characteristicWeight P
        ⟨fun v ↦ k.val v + 2 * (P.intersectionMatrix.mulVec m) v, k.property.add_two_mul⟩
        ⟨C.base - m, C.directions⟩ =
      characteristicWeight P k C - P.characteristicWeight k m := by
  rw [characteristicWeight_add_two_mulVec_eq_sub, translate_mk, sub_add_cancel]

/-- Shifting `k` by `2 A m` and translating the cube base by `-m` shifts the relative integer
Maslov degree by `+2 * χ_k(m)`. -/
theorem maslovDegree_add_two_mulVec (P : PlumbingGraph V) (k : P.characteristicVectors)
    (m : V → ℤ) (C : PlumbingCube V) (j : ℕ) :
    maslovDegree P
        ⟨fun v ↦ k.val v + 2 * (P.intersectionMatrix.mulVec m) v, k.property.add_two_mul⟩
        ⟨C.base - m, C.directions⟩ j =
      maslovDegree P k C j + 2 * P.characteristicWeight k m := by
  have hdim : (⟨C.base - m, C.directions⟩ : PlumbingCube V).dimension = C.dimension := by
    cases C; simp only [dimension_mk]
  rw [maslovDegree_def, maslovDegree_def, hdim, characteristicWeight_add_two_mulVec]; ring

/-- **Simultaneous $\mathrm{Spin}^c$ shift invariance of `absMaslovDegree`.** When
`P.intersectionMatrix.det ≠ 0`, replacing `k` by `k + 2 A m` and translating `C` to
`⟨C.base - m, C.directions⟩` preserves the absolute rational Maslov degree on the nose. -/
theorem absMaslovDegree_add_two_mulVec (P : PlumbingGraph V)
    (hdet : P.intersectionMatrix.det ≠ 0) (k : P.characteristicVectors) (m : V → ℤ)
    (C : PlumbingCube V) (j : ℕ) :
    absMaslovDegree P
        ⟨fun v ↦ k.val v + 2 * (P.intersectionMatrix.mulVec m) v, k.property.add_two_mul⟩
        ⟨C.base - m, C.directions⟩ j = absMaslovDegree P k C j := by
  rw [absMaslovDegree_def, absMaslovDegree_def, maslovDegree_add_two_mulVec,
    PlumbingGraph.covectorSquare_add_two_mulVec P hdet k m]
  push_cast; ring

/-- On a negative-definite plumbing graph, every zero-dimensional cube monomial `U ^ j ⟨x, ∅⟩` has
absolute Maslov degree at most `PlumbingGraph.dInvariant P k`. -/
theorem absMaslovDegree_mk_empty_le_dInvariant {P : PlumbingGraph V}
    (hP : P.IsNegativeDefinite) (k : P.characteristicVectors) (x : V → ℤ) (j : ℕ) :
    absMaslovDegree P k (⟨x, ∅⟩ : PlumbingCube V) j ≤ PlumbingGraph.dInvariant P k := by
  rw [absMaslovDegree_mk_empty, PlumbingGraph.dInvariant_def]
  have hmin : (P.sInfCharacteristicWeight k : ℚ) ≤ (P.characteristicWeight k x : ℚ) :=
    Int.cast_le.mpr (P.sInfCharacteristicWeight_le hP k x)
  linarith [Nat.cast_nonneg (α := ℚ) j]

/-- On a negative-definite plumbing graph, a zero-dimensional cube monomial `U ^ j ⟨x, ∅⟩` attains
absolute Maslov degree `PlumbingGraph.dInvariant P k` if and only if `j = 0` and `x` minimizes
`P.characteristicWeight k`. -/
theorem absMaslovDegree_mk_empty_eq_dInvariant_iff {P : PlumbingGraph V}
    (hP : P.IsNegativeDefinite) (k : P.characteristicVectors) (x : V → ℤ) (j : ℕ) :
    absMaslovDegree P k (⟨x, ∅⟩ : PlumbingCube V) j = PlumbingGraph.dInvariant P k ↔
      j = 0 ∧ P.characteristicWeight k x = P.sInfCharacteristicWeight k := by
  rw [absMaslovDegree_mk_empty, PlumbingGraph.dInvariant_def]
  have hmin := P.sInfCharacteristicWeight_le hP k x
  refine ⟨fun heq ↦ ?_, fun ⟨hj, hx⟩ ↦ by rw [hj, hx, Nat.cast_zero]; ring⟩
  have hlinQ : (P.characteristicWeight k x : ℚ) + (j : ℚ) = (P.sInfCharacteristicWeight k : ℚ) :=
    by linarith
  have hlinZ : P.characteristicWeight k x + (j : ℤ) = P.sInfCharacteristicWeight k := by
    exact_mod_cast hlinQ
  omega

/-- At any minimizer `x` of `P.characteristicWeight k`, the `U ^ j`-multiple of `⟨x, ∅⟩` sits in
exact absolute Maslov degree `PlumbingGraph.dInvariant P k - 2 * j`. -/
theorem absMaslovDegree_mk_empty_eq_dInvariant_sub_two_mul (P : PlumbingGraph V)
    (k : P.characteristicVectors) {x : V → ℤ}
    (hx : P.characteristicWeight k x = P.sInfCharacteristicWeight k) (j : ℕ) :
    absMaslovDegree P k (⟨x, ∅⟩ : PlumbingCube V) j =
      PlumbingGraph.dInvariant P k - 2 * (j : ℚ) := by
  rw [absMaslovDegree_mk_empty, PlumbingGraph.dInvariant_def, hx]

end AbsMaslov

end PlumbingCube

namespace PlumbingGraph

open TauCeti.PlumbingGraph

section TowerDegree

universe u

variable {V : Type u} [DecidableEq V] [Fintype V]

/-- On a negative-definite plumbing graph, the zero-cube chain `1 • ⟨x, ∅⟩` at any lattice point
`x` attaining `P.sInfCharacteristicWeight k` is a homogeneous cycle of exact absolute Maslov degree
`dInvariant P k` with `latticeAugmentation = 1`, generating an injective `𝔽₂[U]`-tower in
`P.latticeHomology k`. -/
theorem tower_generator_of_characteristicWeight_eq_sInf (P : PlumbingGraph V)
    (hP : P.IsNegativeDefinite) (k : P.characteristicVectors) {x : V → ℤ}
    (hx : P.characteristicWeight k x = P.sInfCharacteristicWeight k) :
    ∃ hc : P.latticeDifferential k (Finsupp.single (⟨x, ∅⟩ : PlumbingCube V) 1) = 0,
      PlumbingCube.absMaslovDegree P k (⟨x, ∅⟩ : PlumbingCube V) 0 = dInvariant P k ∧
        Finsupp.single (⟨x, ∅⟩ : PlumbingCube V) 1 ∈
          (P.latticeChainMaslovGrading k).piece
            (TauCeti.PlumbingCube.maslovDegree P k (⟨x, ∅⟩ : PlumbingCube V) 0) ∧
        P.latticeAugmentation k (Finsupp.single (⟨x, ∅⟩ : PlumbingCube V) 1) = 1 ∧
        Function.Injective (P.latticeHomologyCycleMap k
          (Finsupp.single (⟨x, ∅⟩ : PlumbingCube V) 1) hc) := by
  have hc : P.latticeDifferential k (Finsupp.single (⟨x, ∅⟩ : PlumbingCube V) 1) = 0 := by
    rw [latticeDifferential_single,
      P.latticeDifferentialOnGenerator_eq_zero_of_directions_eq_empty k rfl, smul_zero]
  have hone : P.latticeAugmentation k (Finsupp.single (⟨x, ∅⟩ : PlumbingCube V) 1) = 1 := by
    rw [latticeAugmentation_single,
      P.latticeAugmentationCoefficient_of_directions_eq_empty k rfl, hx]; simp
  have hhom : Finsupp.single (⟨x, ∅⟩ : PlumbingCube V) (1 : PlumbingCoefficient) ∈
      (P.latticeChainMaslovGrading k).piece
        (TauCeti.PlumbingCube.maslovDegree P k (⟨x, ∅⟩ : PlumbingCube V) 0) := by
    simpa only [Polynomial.monomial_zero_left, map_one] using
      P.single_monomial_mem_latticeChainMaslovGrading_piece k (⟨x, ∅⟩ : PlumbingCube V) 0 1
  refine ⟨hc, ?_, hhom, hone, P.latticeHomologyCycleMap_injective hP k _ hc hone⟩
  exact (PlumbingCube.absMaslovDegree_mk_empty_eq_dInvariant_iff hP k x 0).mpr ⟨rfl, hx⟩

/-- **Minimal `U`-tower generator at exact degree `dInvariant`.** On any negative-definite plumbing
graph `P`, there exists a lattice point `x : V → ℤ` whose zero-cube chain `1 • ⟨x, ∅⟩` is a
homogeneous cycle at exact absolute Maslov degree `dInvariant P k` with `latticeAugmentation = 1`,
embedding a free `𝔽₂[U]`-tower into `P.latticeHomology k`. -/
theorem exists_tower_generator_absMaslovDegree_eq_dInvariant (P : PlumbingGraph V)
    (hP : P.IsNegativeDefinite) (k : P.characteristicVectors) :
    ∃ (x : V → ℤ)
      (hc : P.latticeDifferential k (Finsupp.single (⟨x, ∅⟩ : PlumbingCube V) 1) = 0),
      PlumbingCube.absMaslovDegree P k (⟨x, ∅⟩ : PlumbingCube V) 0 = dInvariant P k ∧
        Finsupp.single (⟨x, ∅⟩ : PlumbingCube V) 1 ∈
          (P.latticeChainMaslovGrading k).piece
            (TauCeti.PlumbingCube.maslovDegree P k (⟨x, ∅⟩ : PlumbingCube V) 0) ∧
        P.latticeAugmentation k (Finsupp.single (⟨x, ∅⟩ : PlumbingCube V) 1) = 1 ∧
        Function.Injective (P.latticeHomologyCycleMap k
          (Finsupp.single (⟨x, ∅⟩ : PlumbingCube V) 1) hc) := by
  obtain ⟨x, hx⟩ := P.exists_characteristicWeight_eq_sInfCharacteristicWeight k
  exact ⟨x, tower_generator_of_characteristicWeight_eq_sInf P hP k hx⟩

end TowerDegree

/-! ### 5. Concrete closed-form evaluations and non-vacuity witnesses -/

section EmptyPlumbing

variable {V : Type*} [DecidableEq V] [Fintype V] [IsEmpty V] (P : PlumbingGraph V)

/-- On an empty plumbing graph (`IsEmpty V`), `covectorPairing` vanishes. -/
@[simp] theorem covectorPairing_of_isEmpty (k l : V → ℤ) : covectorPairing P k l = 0 := by
  simp [covectorPairing_def]

/-- On an empty plumbing graph (`IsEmpty V`), `covectorSquare` vanishes. -/
@[simp] theorem covectorSquare_of_isEmpty (k : V → ℤ) : covectorSquare P k = 0 := by
  rw [covectorSquare_def, covectorPairing_of_isEmpty]

/-- On an empty plumbing graph (`IsEmpty V`, whose boundary is $S^3$), the lattice `d`-invariant
vanishes. -/
@[simp] theorem dInvariant_of_isEmpty (k : P.characteristicVectors) : dInvariant P k = 0 := by
  have hsInf : P.sInfCharacteristicWeight k = 0 := by
    apply le_antisymm
    · rw [P.sInfCharacteristicWeight_def]
      refine csInf_le ⟨0, ?_⟩ ⟨0, P.characteristicWeight_zero k⟩
      rintro _ ⟨x, rfl⟩; rw [Subsingleton.elim x 0, P.characteristicWeight_zero]
    · refine P.le_sInfCharacteristicWeight k fun x ↦ ?_
      rw [Subsingleton.elim x 0, P.characteristicWeight_zero]
  rw [dInvariant_def, covectorSquare_of_isEmpty, Fintype.card_eq_zero, hsInf]; norm_num

end EmptyPlumbing

/-! #### Poincaré homology sphere (`e8Plumbing`) -/

/-- The canonical characteristic covector on the negative-definite $E_8$ plumbing (whose boundary
is the Poincaré homology sphere $\Sigma(2, 3, 5)$) has lattice `d`-invariant equal to `2`. -/
@[simp] theorem e8Plumbing_dInvariant_canonical :
    dInvariant e8Plumbing
        ⟨e8Plumbing.canonicalCharacteristic,
          e8Plumbing.isCharacteristicVector_canonicalCharacteristic⟩ = 2 := by
  have hcan : e8Plumbing.canonicalCharacteristic = 0 :=
    e8Plumbing.canonicalCharacteristic_eq_zero_of_weight_eq_neg_two e8Plumbing_weight
  rw [dInvariant_def, e8Plumbing_sInfCharacteristicWeight_canonical_eq_zero, Fintype.card_fin]
  change (covectorSquare e8Plumbing e8Plumbing.canonicalCharacteristic + (8 : ℕ)) / 4 -
      2 * ((0 : ℤ) : ℚ) = 2
  rw [hcan, covectorSquare_zero]; norm_num

/-! #### Lens space plumbings (`oneVertexPlumbing w`) -/

/-- Closed-form inverse intersection pairing on `oneVertexPlumbing w`. -/
@[simp] theorem oneVertexPlumbing_covectorPairing (w : ℤ) (k l : Fin 1 → ℤ) :
    covectorPairing (oneVertexPlumbing w) k l = (k 0 : ℚ) * (l 0 : ℚ) / (w : ℚ) := by
  rw [covectorPairing_def, Matrix.adjugate_fin_one, Matrix.one_mulVec,
    Matrix.det_fin_one, TauCeti.PlumbingGraph.intersectionMatrix_diag, oneVertexPlumbing_weight,
    Fin.sum_univ_one, Int.cast_mul]

/-- Closed-form rational covector square on `oneVertexPlumbing w`. -/
@[simp] theorem oneVertexPlumbing_covectorSquare (w : ℤ) (k : Fin 1 → ℤ) :
    covectorSquare (oneVertexPlumbing w) k = (k 0 : ℚ) ^ 2 / (w : ℚ) := by
  rw [covectorSquare_def, oneVertexPlumbing_covectorPairing, sq]

/-- For a reduced characteristic covector `|k.val 0| ≤ -w` on `oneVertexPlumbing w`, the
characteristic weight is nonnegative everywhere and its infimum `sInfCharacteristicWeight` is
`0`. -/
theorem oneVertexPlumbing_sInfCharacteristicWeight_eq_zero {w : ℤ}
    {k : (oneVertexPlumbing w).characteristicVectors} (hk : |k.val 0| ≤ -w) :
    (oneVertexPlumbing w).sInfCharacteristicWeight k = 0 := by
  have hnonneg : ∀ x : Fin 1 → ℤ, 0 ≤ (oneVertexPlumbing w).characteristicWeight k x := by
    intro x
    have hdouble := (oneVertexPlumbing w).two_mul_characteristicWeight k x
    rw [TauCeti.PlumbingGraph.characteristicWeightNumerator_def,
        TauCeti.PlumbingGraph.intersectionForm_self]
      at hdouble
    have hadj : ∀ i j : Fin 1, ¬ (oneVertexPlumbing w).toSimpleGraph.Adj i j := fun i j ↦ by
      rw [oneVertexPlumbing_toSimpleGraph]; exact (SimpleGraph.bot_adj i j).mp
    simp only [Fin.sum_univ_one, oneVertexPlumbing_weight, hadj, ite_false] at hdouble
    set n : ℤ := x 0
    have hhw : 0 ≤ -w := le_trans (abs_nonneg (k.val 0)) hk
    rcases eq_or_ne n 0 with hn | hn
    · rw [hn] at hdouble; omega
    · have h1 : k.val 0 * n ≤ |k.val 0| * |n| := abs_mul (k.val 0) n ▸ le_abs_self _
      have h2 : |k.val 0| * |n| ≤ (-w) * |n| := mul_le_mul_of_nonneg_right hk (abs_nonneg n)
      have h3 : (-w) * |n| ≤ (-w) * n ^ 2 := by
        have hsq : |n| * |n| = n ^ 2 := by rw [← sq, sq_abs]
        rw [← hsq]
        exact mul_le_mul_of_nonneg_left
          (le_mul_of_one_le_right (abs_nonneg n) (Int.one_le_abs hn)) hhw
      linarith
  apply le_antisymm
  · rw [(oneVertexPlumbing w).sInfCharacteristicWeight_def]
    exact csInf_le ⟨0, by rintro _ ⟨x, rfl⟩; exact hnonneg x⟩
      ⟨0, (oneVertexPlumbing w).characteristicWeight_zero k⟩
  · exact (oneVertexPlumbing w).le_sInfCharacteristicWeight k hnonneg

/-- **Closed-form lens-space `d`-invariant formula.** On `oneVertexPlumbing w` with `w < 0`
(whose boundary is the lens space $L(-w, 1)$), any reduced characteristic covector satisfying
`|k.val 0| ≤ -w` has lattice `d`-invariant `((k.val 0 : ℚ) ^ 2 + w) / (4 * w)`. -/
theorem oneVertexPlumbing_dInvariant {w : ℤ} (hw : w < 0)
    (k : (oneVertexPlumbing w).characteristicVectors) (hk : |k.val 0| ≤ -w) :
    dInvariant (oneVertexPlumbing w) k = ((k.val 0 : ℚ) ^ 2 + (w : ℚ)) / (4 * (w : ℚ)) := by
  have hwQ : (w : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hw.ne
  rw [dInvariant_def, oneVertexPlumbing_covectorSquare,
    oneVertexPlumbing_sInfCharacteristicWeight_eq_zero hk, Fintype.card_fin]
  simp only [Nat.cast_one, Int.cast_zero, mul_zero, sub_zero]
  rw [div_add_one hwQ, div_div, mul_comm (w : ℚ) 4]

/-- On `oneVertexPlumbing (-2)` ($\mathbb{RP}^3 = L(2, 1)$), the canonical characteristic covector
`k = 0` has lattice `d`-invariant `1 / 4`. -/
@[simp] theorem oneVertexPlumbing_neg_two_dInvariant_canonical :
    dInvariant (oneVertexPlumbing (-2))
        ⟨(oneVertexPlumbing (-2)).canonicalCharacteristic,
          (oneVertexPlumbing (-2)).isCharacteristicVector_canonicalCharacteristic⟩ = 1 / 4 := by
  have hcan : (oneVertexPlumbing (-2)).canonicalCharacteristic 0 = 0 := by
    rw [TauCeti.PlumbingGraph.canonicalCharacteristic_apply, oneVertexPlumbing_weight]; norm_num
  have hred : |(⟨(oneVertexPlumbing (-2)).canonicalCharacteristic,
      (oneVertexPlumbing (-2)).isCharacteristicVector_canonicalCharacteristic⟩ :
        (oneVertexPlumbing (-2)).characteristicVectors).val 0| ≤ -(-2 : ℤ) := by
    change |(oneVertexPlumbing (-2)).canonicalCharacteristic 0| ≤ -(-2 : ℤ); rw [hcan]; norm_num
  rw [oneVertexPlumbing_dInvariant (by norm_num : (-2 : ℤ) < 0) _ hred]
  change (((oneVertexPlumbing (-2)).canonicalCharacteristic 0 : ℚ) ^ 2 + (-2 : ℤ)) /
      (4 * (-2 : ℤ)) = 1 / 4
  rw [hcan]; norm_num

/-- The non-canonical reduced characteristic covector `fun _ ↦ 2` on `oneVertexPlumbing (-2)`. -/
def oneVertexPlumbingNegTwoCharTwo : (oneVertexPlumbing (-2)).characteristicVectors :=
  ⟨fun _ ↦ 2, by
    rw [TauCeti.PlumbingGraph.isCharacteristicVector_iff]; intro i; rw [oneVertexPlumbing_weight]
    exact Int.modEq_iff_dvd.mpr ⟨-2, by norm_num⟩⟩

/-- Coordinate evaluation of `oneVertexPlumbingNegTwoCharTwo`. -/
@[simp] theorem oneVertexPlumbingNegTwoCharTwo_val_apply (i : Fin 1) :
    oneVertexPlumbingNegTwoCharTwo.val i = 2 := (rfl)

/-- On `oneVertexPlumbing (-2)` ($\mathbb{RP}^3 = L(2, 1)$), the reduced characteristic covector
`fun _ ↦ 2` has lattice `d`-invariant `-1 / 4`. -/
@[simp] theorem oneVertexPlumbing_neg_two_dInvariant_two :
    dInvariant (oneVertexPlumbing (-2)) oneVertexPlumbingNegTwoCharTwo = -1 / 4 := by
  rw [oneVertexPlumbing_dInvariant (by norm_num : (-2 : ℤ) < 0) _ (by simp)]
  simp only [oneVertexPlumbingNegTwoCharTwo_val_apply]; norm_num

/-- Concrete `[Nontrivial]` non-degeneracy witness on `oneVertexPlumbing (-2)`: the two
$\mathrm{Spin}^c$ structures on $\mathbb{RP}^3$ take distinct nonzero rational `d`-invariants
`1 / 4` and `-1 / 4`. -/
theorem exists_distinct_dInvariant_oneVertexPlumbing_neg_two :
    ∃ k₁ k₂ : (oneVertexPlumbing (-2)).characteristicVectors,
      dInvariant (oneVertexPlumbing (-2)) k₁ = 1 / 4 ∧
        dInvariant (oneVertexPlumbing (-2)) k₂ = -1 / 4 ∧
        dInvariant (oneVertexPlumbing (-2)) k₁ ≠ dInvariant (oneVertexPlumbing (-2)) k₂ :=
  ⟨⟨(oneVertexPlumbing (-2)).canonicalCharacteristic,
      (oneVertexPlumbing (-2)).isCharacteristicVector_canonicalCharacteristic⟩,
    oneVertexPlumbingNegTwoCharTwo, oneVertexPlumbing_neg_two_dInvariant_canonical,
    oneVertexPlumbing_neg_two_dInvariant_two,
    by rw [oneVertexPlumbing_neg_two_dInvariant_canonical,
      oneVertexPlumbing_neg_two_dInvariant_two]; norm_num⟩

end PlumbingGraph
