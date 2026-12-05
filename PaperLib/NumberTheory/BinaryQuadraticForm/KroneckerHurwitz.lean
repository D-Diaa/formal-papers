module

public import Mathlib.NumberTheory.ArithmeticFunction.Misc
public import TauCeti.NumberTheory.BinaryQuadraticForm.PrimitiveReduced

import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Antitranspose
import TauCeti.NumberTheory.Divisors
import TauCeti.NumberTheory.ModularForms.LevelOne.TraceFormula.ExplicitElement.CosetSum
import TauCeti.NumberTheory.ModularForms.LevelOne.TraceFormula.ExplicitElement.Hyperbolic
import TauCeti.NumberTheory.ModularForms.LevelOne.TraceFormula.ExplicitElement.Parabolic
import TauCeti.NumberTheory.ModularForms.LevelOne.TraceFormula.ExplicitElement.Trace

/-!
# The Kronecker--Hurwitz Class Number Relation

This module establishes the classical Kronecker--Hurwitz class number relation and its arithmetic
consequences for `TauCeti.hurwitzClassNumber` via a purely algebraic comparison on the projective
determinant-`n` matrix module `TauCeti.TraceFormulaMatrixModule`.

For every positive integer `n`, we evaluate the degree-`0` trace of Popa--Zagier's explicit Hecke
element `TauCeti.TraceFormulaMatrixModule.popaZagierElement ℚ n` on `ℚ[X_0, X_1]_0` in two ways:
1. Grouping coefficients along right `PSL(2, ℤ)`-cosets (where each coset sums to `-1` and the
   antitranspose involution identifies right cosets bijectively with the `σ_1(n)` left `SL(2, ℤ)`
   cosets) yields `-σ_1(n)`.
2. Grouping by matrix trace `t ∈ [-4n, 4n]` and pairing `±t` across elliptic, parabolic, and
   hyperbolic trace-determinant fibers yields
   `σ_1(n) - ∑_{(a, d) ∈ anti(n)} min(a, d) - ∑_{t^2 ≤ 4n} H(4n - t^2)`.

Equating the two evaluations proves the Kronecker--Hurwitz formula
`∑_{t^2 ≤ 4n} H(4n - t^2) = 2 σ_1(n) - ∑_{(a, d)} min(a, d) = ∑_{(a, d)} max(a, d)`
for all `n ≥ 1`, together with sharp divisor-sum bounds, boundary-square separation for the strict
elliptic sum `∑_{t^2 < 4n} H(4n - t^2)`, the prime specialization `= 2 p`, and the expansion in
primitive class numbers `TauCeti.primitiveReducedForms`.

## Main declarations

* `TauCeti.hurwitzTraceSum`: the full Kronecker--Hurwitz trace sum
  `∑_{t ∈ [-4n, 4n], t^2 ≤ 4n} H(4n - |t|^2)`.
* `TauCeti.hurwitzEllipticSum`: the strict elliptic Hurwitz sum
  `∑_{t ∈ [-4n, 4n], t^2 < 4n} H(4n - |t|^2)`.
* `TauCeti.hurwitzTraceSum_eq_sum_Icc_sqrt`, `TauCeti.hurwitzEllipticSum_eq_sum_Icc_sqrt`:
  equivalence of the filtered trace windows with the integer square-root intervals
  `[-⌊√(4n)⌋, ⌊√(4n)⌋]` and `[-⌊√(4n - 1)⌋, ⌊√(4n - 1)⌋]`.
* `TauCeti.hurwitzTraceSum_eq_two_mul_sigma_sub_sum_min`,
  `TauCeti.sum_min_add_sum_max_divisorsAntidiagonal`,
  `TauCeti.hurwitzTraceSum_eq_sum_max_divisorsAntidiagonal`: the Kronecker--Hurwitz class number
  identities in divisor-minimum and divisor-maximum form.
* `TauCeti.sigma_le_hurwitzTraceSum`, `TauCeti.hurwitzTraceSum_le_two_mul_sigma_sub_one`,
  `TauCeti.hurwitzTraceSum_pos`: sharp divisor-sum bounds and positivity of `hurwitzTraceSum n`.
* `TauCeti.hurwitzEllipticSum_eq_hurwitzTraceSum_add`, `TauCeti.hurwitzEllipticSum_of_isSquare`,
  `TauCeti.hurwitzEllipticSum_of_not_isSquare`, `TauCeti.one_le_hurwitzEllipticSum`,
  `TauCeti.hurwitzEllipticSum_pos`: boundary-square separation `+ (1/6) 1_□(n)` and strict
  positivity of `hurwitzEllipticSum n`.
* `TauCeti.hurwitzTraceSum_prime`, `TauCeti.hurwitzEllipticSum_prime`: prime specialization `= 2 p`.
* `TauCeti.hurwitzEllipticSum_eq_sum_card_primitiveReducedForms`,
  `TauCeti.sum_sum_card_primitiveReducedForms_eq_sum_max_add`: expansion of the strict elliptic
  Hurwitz sum in primitive reduced form counts `#(primitiveReducedForms (D / g^2))`.
-/

public section

open Finset Matrix MvPolynomial MonoidAlgebra MulAction Polynomial
open scoped ArithmeticFunction.sigma MatrixGroups RightActions

namespace TauCeti

/-! ### Full and strict elliptic Hurwitz sums -/

/-- The full Kronecker--Hurwitz trace sum `∑_{t ∈ [-4n, 4n], t^2 ≤ 4n} H(4n - |t|^2)`, including
the discriminant-zero boundary terms `H(0) = -1/12` when `n` is a square. -/
def hurwitzTraceSum (n : ℕ) : ℚ :=
  ∑ t ∈ (Finset.Icc (-4 * (n : ℤ)) (4 * (n : ℤ))).filter (fun t ↦ t ^ 2 ≤ 4 * (n : ℤ)),
    hurwitzClassNumber (4 * n - t.natAbs ^ 2)

/-- Defining formula for `hurwitzTraceSum`. -/
theorem hurwitzTraceSum_def (n : ℕ) :
    hurwitzTraceSum n =
      ∑ t ∈ (Finset.Icc (-4 * (n : ℤ)) (4 * (n : ℤ))).filter (fun t ↦ t ^ 2 ≤ 4 * (n : ℤ)),
        hurwitzClassNumber (4 * n - t.natAbs ^ 2) := by
  rw [hurwitzTraceSum]

/-- The strict elliptic Hurwitz sum `∑_{t ∈ [-4n, 4n], t^2 < 4n} H(4n - |t|^2)` over strictly
negative discriminants `t^2 - 4n < 0`. -/
def hurwitzEllipticSum (n : ℕ) : ℚ :=
  ∑ t ∈ (Finset.Icc (-4 * (n : ℤ)) (4 * (n : ℤ))).filter (fun t ↦ t ^ 2 < 4 * (n : ℤ)),
    hurwitzClassNumber (4 * n - t.natAbs ^ 2)

/-- Defining formula for `hurwitzEllipticSum`. -/
theorem hurwitzEllipticSum_def (n : ℕ) :
    hurwitzEllipticSum n =
      ∑ t ∈ (Finset.Icc (-4 * (n : ℤ)) (4 * (n : ℤ))).filter (fun t ↦ t ^ 2 < 4 * (n : ℤ)),
        hurwitzClassNumber (4 * n - t.natAbs ^ 2) := by
  rw [hurwitzEllipticSum]

/-! ### Small values -/

/-- The full Kronecker--Hurwitz trace sum at `0` equals `-1 / 12`. -/
@[simp, grind =] theorem hurwitzTraceSum_zero : hurwitzTraceSum 0 = -1 / 12 := by decide +kernel

/-- The full Kronecker--Hurwitz trace sum at `1` equals `1`. -/
@[simp, grind =] theorem hurwitzTraceSum_one : hurwitzTraceSum 1 = 1 := by decide +kernel

/-- The full Kronecker--Hurwitz trace sum at `2` equals `4`. -/
@[simp, grind =] theorem hurwitzTraceSum_two : hurwitzTraceSum 2 = 4 := by decide +kernel

/-- The full Kronecker--Hurwitz trace sum at `3` equals `6`. -/
@[simp, grind =] theorem hurwitzTraceSum_three : hurwitzTraceSum 3 = 6 := by decide +kernel

/-- The full Kronecker--Hurwitz trace sum at `4` equals `10`. -/
@[simp, grind =] theorem hurwitzTraceSum_four : hurwitzTraceSum 4 = 10 := by decide +kernel

/-- The full Kronecker--Hurwitz trace sum at `5` equals `10`. -/
@[simp, grind =] theorem hurwitzTraceSum_five : hurwitzTraceSum 5 = 10 := by decide +kernel

/-- The strict elliptic Hurwitz sum at `0` equals `0`. -/
@[simp, grind =] theorem hurwitzEllipticSum_zero : hurwitzEllipticSum 0 = 0 := by decide +kernel

/-- The strict elliptic Hurwitz sum at `1` equals `7 / 6`. -/
@[simp, grind =] theorem hurwitzEllipticSum_one : hurwitzEllipticSum 1 = 7 / 6 := by decide +kernel

/-- The strict elliptic Hurwitz sum at `2` equals `4`. -/
@[simp, grind =] theorem hurwitzEllipticSum_two : hurwitzEllipticSum 2 = 4 := by decide +kernel

/-- The strict elliptic Hurwitz sum at `3` equals `6`. -/
@[simp, grind =] theorem hurwitzEllipticSum_three : hurwitzEllipticSum 3 = 6 := by decide +kernel

/-- The strict elliptic Hurwitz sum at `4` equals `61 / 6`. -/
@[simp, grind =] theorem hurwitzEllipticSum_four : hurwitzEllipticSum 4 = 61 / 6 := by
  decide +kernel

/-! ### Equivalence with square-root trace intervals -/

private lemma natAbs_le_iff_neg_le_and_le {t : ℤ} {B : ℕ} :
    t.natAbs ≤ B ↔ -(B : ℤ) ≤ t ∧ t ≤ (B : ℤ) := by
  rw [← Int.ofNat_le, Int.natCast_natAbs, abs_le]

/-- The elliptic-or-parabolic trace window `{t ∈ [-4n, 4n] : t^2 ≤ 4n}` coincides with the symmetric
integer interval `[-⌊√(4n)⌋, ⌊√(4n)⌋]`. -/
private theorem filter_sq_le_four_mul_eq_Icc (n : ℕ) :
    (Finset.Icc (-4 * (n : ℤ)) (4 * (n : ℤ))).filter (fun t ↦ t ^ 2 ≤ 4 * (n : ℤ)) =
      Finset.Icc (-(Nat.sqrt (4 * n) : ℤ)) (Nat.sqrt (4 * n)) := by
  ext t
  simp only [Finset.mem_filter, Finset.mem_Icc]
  have hsq : t ^ 2 ≤ 4 * (n : ℤ) ↔ t.natAbs ≤ Nat.sqrt (4 * n) := by
    have h4n : 4 * (n : ℤ) = ((4 * n : ℕ) : ℤ) := by push_cast; rfl
    rw [← Int.natAbs_sq t, ← Nat.cast_pow, h4n, Int.ofNat_le, Nat.le_sqrt, sq]
  have hsqrt_le : (Nat.sqrt (4 * n) : ℤ) ≤ 4 * (n : ℤ) := by
    exact_mod_cast Nat.sqrt_le_self (4 * n)
  rw [hsq, natAbs_le_iff_neg_le_and_le]
  omega

/-- `hurwitzTraceSum n` as a sum over `Finset.Icc (-⌊√(4n)⌋) ⌊√(4n)⌋`. -/
theorem hurwitzTraceSum_eq_sum_Icc_sqrt (n : ℕ) :
    hurwitzTraceSum n =
      ∑ t ∈ Finset.Icc (-(Nat.sqrt (4 * n) : ℤ)) (Nat.sqrt (4 * n)),
        hurwitzClassNumber (4 * n - t.natAbs ^ 2) := by
  rw [hurwitzTraceSum_def, filter_sq_le_four_mul_eq_Icc]

/-- For `0 < n`, the strict elliptic trace window `{t ∈ [-4n, 4n] : t^2 < 4n}` coincides with the
symmetric integer interval `[-⌊√(4n - 1)⌋, ⌊√(4n - 1)⌋]`. -/
private theorem filter_sq_lt_four_mul_eq_Icc {n : ℕ} (hn : 0 < n) :
    (Finset.Icc (-4 * (n : ℤ)) (4 * (n : ℤ))).filter (fun t ↦ t ^ 2 < 4 * (n : ℤ)) =
      Finset.Icc (-(Nat.sqrt (4 * n - 1) : ℤ)) (Nat.sqrt (4 * n - 1)) := by
  ext t
  simp only [Finset.mem_filter, Finset.mem_Icc]
  have hlt_iff : t ^ 2 < 4 * (n : ℤ) ↔ t.natAbs ^ 2 ≤ 4 * n - 1 := by
    have h4n : 4 * (n : ℤ) = ((4 * n : ℕ) : ℤ) := by push_cast; rfl
    rw [← Int.natAbs_sq t, ← Nat.cast_pow, h4n, Int.ofNat_lt]
    omega
  have hsq : t.natAbs ^ 2 ≤ 4 * n - 1 ↔ t.natAbs ≤ Nat.sqrt (4 * n - 1) := by
    rw [Nat.le_sqrt, sq]
  have hsqrt_le : (Nat.sqrt (4 * n - 1) : ℤ) ≤ 4 * (n : ℤ) := by
    have hle : Nat.sqrt (4 * n - 1) ≤ 4 * n := (Nat.sqrt_le_self _).trans (Nat.sub_le _ _)
    exact_mod_cast hle
  rw [hlt_iff, hsq, natAbs_le_iff_neg_le_and_le]
  omega

/-- For `0 < n`, `hurwitzEllipticSum n` equals the sum over
`Finset.Icc (-⌊√(4n - 1)⌋) ⌊√(4n - 1)⌋`. -/
theorem hurwitzEllipticSum_eq_sum_Icc_sqrt {n : ℕ} (hn : 0 < n) :
    hurwitzEllipticSum n =
      ∑ t ∈ Finset.Icc (-(Nat.sqrt (4 * n - 1) : ℤ)) (Nat.sqrt (4 * n - 1)),
        hurwitzClassNumber (4 * n - t.natAbs ^ 2) := by
  rw [hurwitzEllipticSum_def, filter_sq_lt_four_mul_eq_Icc hn]

/-! ### Algebraic proof of the Kronecker--Hurwitz class number relation -/

section AlgebraicProof

open TraceFormulaMatrixModule

private def flipFixedDet {n : ℤ} (A : TraceFormulaMatrix n) : TraceFormulaMatrix n :=
  ⟨A.1.antitranspose, by rw [Matrix.det_antitranspose, A.2]⟩

private def flip {n : ℤ} : TraceFormulaMatrixModule n → TraceFormulaMatrixModule n :=
  Quotient.lift (fun A ↦ mk (flipFixedDet A)) fun A B h ↦ by
    rcases h with rfl | rfl
    · rfl
    · refine (congrArg mk (Subtype.ext ?_ : flipFixedDet (-B) = -flipFixedDet B)).trans (mk_neg _)
      rw [TraceFormulaMatrix.val_neg]
      ext i j
      fin_cases i <;> fin_cases j <;> simp [flipFixedDet]

private theorem flip_mk {n : ℤ} (A : TraceFormulaMatrix n) : flip (mk A) = mk (flipFixedDet A) := by
  rw [flip, lift_mk]

private theorem flip_flip {n : ℤ} (x : TraceFormulaMatrixModule n) : flip (flip x) = x := by
  induction x using TraceFormulaMatrixModule.induction with | h A => ?_
  rw [flip_mk, flip_mk]
  exact congrArg mk
    (Subtype.ext A.1.antitranspose_antitranspose : flipFixedDet (flipFixedDet A) = A)

private theorem flip_smul {n : ℤ} (g : SL(2, ℤ)) (x : TraceFormulaMatrixModule n) :
    flip (g • x) = flip x <• (Matrix.SpecialLinearGroup.antitranspose g : PSL(2, ℤ)) := by
  induction x using TraceFormulaMatrixModule.induction with | h A => ?_
  rw [smul_mk, flip_mk, flip_mk, op_smul_mk]
  refine congrArg mk (Subtype.ext ?_)
  rw [val_traceFormulaMatrixRight, inv_inv]
  simp [flipFixedDet, FixedDetMatrices.smul_coe, Matrix.antitranspose_mul]

private noncomputable def rightOrbitEquivLeftOrbit (n : ℤ) :
    orbitRel.Quotient PSL(2, ℤ)ᵐᵒᵖ (TraceFormulaMatrixModule n) ≃
      orbitRel.Quotient SL(2, ℤ) (TraceFormulaMatrixModule n) where
  toFun := Quotient.lift (fun x ↦ ⟦flip x⟧) fun x y h ↦ by
    obtain ⟨g, rfl⟩ := h
    obtain ⟨g', hg'⟩ := QuotientGroup.mk_surjective g.unop
    have key : g • y = flip (Matrix.SpecialLinearGroup.antitranspose g' • flip y) := by
      rw [flip_smul, Matrix.SpecialLinearGroup.antitranspose_antitranspose, flip_flip, hg',
        MulOpposite.op_unop]
    dsimp only
    rw [key, flip_flip]
    exact Quotient.sound ⟨Matrix.SpecialLinearGroup.antitranspose g', rfl⟩
  invFun := Quotient.lift (fun x ↦ ⟦flip x⟧) fun x y h ↦ by
    obtain ⟨g, rfl⟩ := h
    dsimp only
    rw [flip_smul]
    exact Quotient.sound ⟨MulOpposite.op (Matrix.SpecialLinearGroup.antitranspose g : PSL(2, ℤ)),
      rfl⟩
  left_inv q := by
    induction q using Quotient.inductionOn' with | h x => ?_
    exact congrArg Quotient.mk'' (flip_flip x)
  right_inv q := by
    induction q using Quotient.inductionOn' with | h x => ?_
    exact congrArg Quotient.mk'' (flip_flip x)

private theorem trace_periodAction_zero {K : Type*} [CommRing K] {n : ℤ}
    (ξ : K[TraceFormulaMatrixModule n]) :
    LinearMap.trace K (homogeneousSubmodule (Fin 2) K 0) (periodAction Even.zero ξ) =
      ξ.coeff.sum (fun _ c ↦ c) := by
  induction ξ using MonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy =>
    rw [map_add, map_add, hx, hy, MonoidAlgebra.coeff_add,
      Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl)]
  | single x c =>
    induction x using TraceFormulaMatrixModule.induction with | h A => ?_
    rw [trace_periodAction_single_eq_dickson_eval 0 Even.zero A c, dickson_zero]
    norm_num

private theorem sum_coeff_popaZagierElement (n : ℕ) (hn : 0 < n) :
    (popaZagierElement ℚ (n : ℤ)).coeff.sum (fun _ c ↦ c) = -(σ 1 n : ℚ) := by
  classical
  have hn' : (n : ℤ) ≠ 0 := by exact_mod_cast hn.ne'
  have hn_pos : (0 : ℤ) < (n : ℤ) := by exact_mod_cast hn
  let qR := Quotient.mk (orbitRel PSL(2, ℤ)ᵐᵒᵖ (TraceFormulaMatrixModule (n : ℤ)))
  have hfinL : Finite (orbitRel.Quotient SL(2, ℤ) (TraceFormulaMatrixModule (n : ℤ))) :=
    finite_orbitRel_quotient hn'
  have hfinR : Finite (orbitRel.Quotient PSL(2, ℤ)ᵐᵒᵖ (TraceFormulaMatrixModule (n : ℤ))) :=
    Finite.of_equiv _ (rightOrbitEquivLeftOrbit (n : ℤ)).symm
  cases nonempty_fintype (orbitRel.Quotient PSL(2, ℤ)ᵐᵒᵖ (TraceFormulaMatrixModule (n : ℤ)))
  have hmap : ((popaZagierElement ℚ (n : ℤ)).coeff.mapDomain qR).sum (fun _ c ↦ c) =
      (popaZagierElement ℚ (n : ℤ)).coeff.sum (fun _ c ↦ c) :=
    Finsupp.sum_mapDomain_index (fun _ ↦ rfl) (fun _ _ _ ↦ rfl)
  rw [← hmap, Finsupp.sum_fintype _ _ (fun _ ↦ rfl)]
  have hcoset (K : orbitRel.Quotient PSL(2, ℤ)ᵐᵒᵖ (TraceFormulaMatrixModule (n : ℤ))) :
      (popaZagierElement ℚ (n : ℤ)).coeff.mapDomain qR K = -1 := by
    obtain ⟨x, rfl⟩ := Quotient.mk_surjective K
    exact mapDomain_orbitRel_mk_coeff_popaZagierElement (by norm_num) hn_pos x
  simp_rw [hcoset]
  rw [Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card,
    Nat.card_congr (rightOrbitEquivLeftOrbit (n : ℤ)), card_orbitRel_quotient,
    Int.natAbs_natCast, nsmul_eq_mul, mul_neg_one]

private noncomputable def fibreWeightInt (t n : ℤ) : ℤ :=
  ∑ᶠ A : traceDetFiber (Fin 2) t n, PopaZagier.weight A.1

private lemma fibreWeightInt_cast (t n : ℤ) :
    (fibreWeightInt t n : ℚ) = ∑ᶠ A : traceDetFiber (Fin 2) t n, (PopaZagier.weight A.1 : ℚ) :=
  map_finsum (Int.castAddHom ℚ) (PopaZagier.finite_support_weight_traceDetFiber t n)

private lemma fibreWeightInt_pair_of_sq_le (n : ℕ) (hn : 0 < n) (t : ℤ)
    (hD : t ^ 2 ≤ 4 * (n : ℤ)) :
    (fibreWeightInt t n : ℚ) + fibreWeightInt (-t) n =
      -24 * hurwitzClassNumber (4 * n - t.natAbs ^ 2) := by
  have hnat : t.natAbs ^ 2 ≤ 4 * n := by
    exact_mod_cast (Int.natAbs_sq t).trans_le hD
  rcases hD.lt_or_eq with hD | hD
  · have hlt : t.natAbs ^ 2 < 4 * n := by
      exact_mod_cast (Int.natAbs_sq t).trans_lt hD
    have hnz : NeZero (4 * n - t.natAbs ^ 2) := ⟨by omega⟩
    have heq : t ^ 2 - 4 * (n : ℤ) = -((4 * n - t.natAbs ^ 2 : ℕ) : ℤ) := by
      rw [Nat.cast_sub hnat, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow, Int.natAbs_sq]
      ring
    have heq' : (-t) ^ 2 - 4 * (n : ℤ) = -((4 * n - t.natAbs ^ 2 : ℕ) : ℤ) := by
      linear_combination heq
    rw [fibreWeightInt_cast, fibreWeightInt_cast,
      PopaZagier.finsum_weight_traceDetFiber_eq_neg_twelve_mul_hurwitzClassNumber heq,
      PopaZagier.finsum_weight_traceDetFiber_eq_neg_twelve_mul_hurwitzClassNumber heq']
    ring
  · have hnp : (0 : ℤ) < n := by exact_mod_cast hn
    have ht : t ≠ 0 := by rintro rfl; omega
    have hzero : 4 * n - t.natAbs ^ 2 = 0 := by
      have heq : t.natAbs ^ 2 = 4 * n := by exact_mod_cast (Int.natAbs_sq t).trans hD
      omega
    have heval : fibreWeightInt t n + fibreWeightInt (-t) n = 2 := by
      rw [fibreWeightInt, fibreWeightInt,
        PopaZagier.finsum_weight_traceDetFiber_of_discrim_eq_zero hnp (by omega),
        PopaZagier.finsum_weight_traceDetFiber_of_discrim_eq_zero hnp (by nlinarith)]
      by_cases htpos : 0 < t
      · rw [ite_eq_left htpos, ite_eq_right (by omega : ¬0 < -t)]; rfl
      · rw [ite_eq_right htpos, ite_eq_left (by omega : 0 < -t)]; rfl
    have hevalQ : (fibreWeightInt t n : ℚ) + fibreWeightInt (-t) n = 2 := by
      exact_mod_cast heval
    rw [hevalQ, hzero, hurwitzClassNumber_zero]
    norm_num

private lemma fibreWeightInt_pair_of_factorPair (n : ℕ) (hn : 0 < n) (p : ℕ × ℕ)
    (hp : p ∈ n.divisorsAntidiagonal) (hlt : p.1 < p.2) :
    (fibreWeightInt ((p.1 : ℤ) + p.2) n : ℚ) + fibreWeightInt (-((p.1 : ℤ) + p.2)) n =
      12 * ((p.2 : ℚ) - p.1) := by
  have hnp : (0 : ℤ) < n := by exact_mod_cast hn
  have ha := Nat.pos_of_mem_divisors (Nat.fst_mem_divisors_of_mem_antidiagonal hp)
  have hmul : (p.1 : ℤ) * p.2 = n := by
    exact_mod_cast (Nat.mem_divisorsAntidiagonal.mp hp).1
  have hspos : (0 : ℤ) < (p.1 : ℤ) + p.2 := by omega
  have hdisc : ((p.1 : ℤ) + p.2) ^ 2 - 4 * n = ((p.2 : ℤ) - p.1) ^ 2 := by nlinarith
  have heval : fibreWeightInt ((p.1 : ℤ) + p.2) n + fibreWeightInt (-((p.1 : ℤ) + p.2)) n =
      12 * ((p.2 : ℤ) - p.1) := by
    rw [fibreWeightInt, fibreWeightInt,
      PopaZagier.finsum_weight_traceDetFiber_of_discrim_eq_sq hnp (by omega) hdisc,
      PopaZagier.finsum_weight_traceDetFiber_of_discrim_eq_sq hnp (by omega)
        (u := (p.2 : ℤ) - p.1) (t := -((p.1 : ℤ) + p.2)) (by nlinarith),
      ite_eq_left hspos, ite_eq_right (by omega : ¬(0 : ℤ) < -((p.1 : ℤ) + p.2)), add_zero]
  exact_mod_cast heval

private lemma fibreWeightInt_pair_of_not_isSquare (n : ℕ) (t : ℤ)
    (hD : 4 * (n : ℤ) < t ^ 2) (hnsq : ¬IsSquare (t ^ 2 - 4 * (n : ℤ))) :
    (fibreWeightInt t n : ℚ) + fibreWeightInt (-t) n = 0 := by
  have heval : fibreWeightInt t n + fibreWeightInt (-t) n = 0 := by
    rw [fibreWeightInt, fibreWeightInt,
      PopaZagier.finsum_weight_traceDetFiber_of_not_isSquare (by omega) hnsq,
      PopaZagier.finsum_weight_traceDetFiber_of_not_isSquare (by nlinarith)
        (by simpa using hnsq), add_zero]
  exact_mod_cast heval

private lemma fibreWeightInt_pair (n : ℕ) (hn : 0 < n) (t : ℤ) :
    (fibreWeightInt t n : ℚ) + fibreWeightInt (-t) n =
      -24 * (if t ^ 2 ≤ 4 * (n : ℤ) then hurwitzClassNumber (4 * n - t.natAbs ^ 2) else 0) +
      12 * ∑ p ∈ n.divisorsAntidiagonal with p.1 < p.2,
        if t = (p.1 : ℤ) + p.2 ∨ -t = (p.1 : ℤ) + p.2 then (p.2 : ℚ) - p.1 else 0 := by
  classical
  set s := n.divisorsAntidiagonal.filter (fun p ↦ p.1 < p.2)
  by_cases hD : t ^ 2 ≤ 4 * (n : ℤ)
  · have hz : ∑ p ∈ s,
        (if t = (p.1 : ℤ) + p.2 ∨ -t = (p.1 : ℤ) + p.2 then (p.2 : ℚ) - p.1 else 0) = 0 := by
      apply Finset.sum_eq_zero
      intro p hp
      obtain ⟨hpmem, hlt⟩ := Finset.mem_filter.mp hp
      have hmul : (p.1 : ℤ) * p.2 = n := by
        exact_mod_cast (Nat.mem_divisorsAntidiagonal.mp hpmem).1
      apply ite_eq_right
      intro ht
      have hdiff : (0 : ℤ) < (p.2 : ℤ) - p.1 := by omega
      rcases ht with ht | ht <;> nlinarith [sq_pos_of_pos hdiff]
    rw [hz, ite_eq_left hD, mul_zero, add_zero]
    exact fibreWeightInt_pair_of_sq_le n hn t hD
  · rw [ite_eq_right hD, mul_zero, zero_add]
    by_cases hex : ∃ p ∈ s, t = (p.1 : ℤ) + p.2 ∨ -t = (p.1 : ℤ) + p.2
    · obtain ⟨p, hp, ht⟩ := hex
      rw [Finset.sum_eq_single p]
      · rw [ite_eq_left ht]
        obtain ⟨hpmem, hlt⟩ := Finset.mem_filter.mp hp
        have heval := fibreWeightInt_pair_of_factorPair n hn p hpmem hlt
        rcases ht with ht | ht
        · simpa only [ht] using heval
        · have ht' : t = -((p.1 : ℤ) + p.2) := by omega
          simpa only [ht', neg_neg, add_comm] using heval
      · intro q hq hqp
        apply ite_eq_right
        intro hqt
        apply hqp
        apply Nat.injOn_add_divisorsAntidiagonal_filter_lt n hq hp
        dsimp only
        rcases ht with ht | ht <;> rcases hqt with hqt | hqt <;> omega
      · exact fun h ↦ (h hp).elim
    · have hsum : ∑ p ∈ s,
          (if t = (p.1 : ℤ) + p.2 ∨ -t = (p.1 : ℤ) + p.2 then (p.2 : ℚ) - p.1 else 0) = 0 :=
        Finset.sum_eq_zero fun p hp ↦ ite_eq_right fun ht ↦ hex ⟨p, hp, ht⟩
      rw [hsum, mul_zero]
      apply fibreWeightInt_pair_of_not_isSquare n t (by omega)
      intro hsquare
      obtain ⟨p, hp, hlt, ht⟩ :=
        (Int.isSquare_sq_sub_four_mul_iff_exists_mem_divisorsAntidiagonal n hn t
          (by omega)).mp hsquare
      apply hex
      refine ⟨p, Finset.mem_filter.mpr ⟨hp, hlt⟩, ?_⟩
      rcases le_or_gt 0 t with ht0 | ht0
      · left; simpa only [abs_of_nonneg ht0] using ht
      · right; simpa only [abs_of_neg ht0] using ht

private lemma sum_split_trace_zero (n : ℕ) (p : ℕ × ℕ)
    (hp : p ∈ n.divisorsAntidiagonal.filter (fun p ↦ p.1 < p.2)) :
    ∑ t ∈ Finset.Icc (-4 * (n : ℤ)) (4 * (n : ℤ)),
      (if t = (p.1 : ℤ) + p.2 ∨ -t = (p.1 : ℤ) + p.2 then (p.2 : ℚ) - p.1 else 0) =
      2 * ((p.2 : ℚ) - p.1) := by
  classical
  set I := Finset.Icc (-4 * (n : ℤ)) (4 * (n : ℤ))
  obtain ⟨hp, hlt⟩ := Finset.mem_filter.mp hp
  have ha := Nat.pos_of_mem_divisors (Nat.fst_mem_divisors_of_mem_antidiagonal hp)
  have ha_le := Nat.divisor_le (Nat.fst_mem_divisors_of_mem_antidiagonal hp)
  have hd_le := Nat.divisor_le (Nat.snd_mem_divisors_of_mem_antidiagonal hp)
  have hmem : (p.1 : ℤ) + p.2 ∈ I := by simp only [I, Finset.mem_Icc]; omega
  have hmem' : -((p.1 : ℤ) + p.2) ∈ I := by simp only [I, Finset.mem_Icc]; omega
  have hind (t : ℤ) :
      (if t = (p.1 : ℤ) + p.2 ∨ -t = (p.1 : ℤ) + p.2 then (p.2 : ℚ) - p.1 else 0) =
        (if t = (p.1 : ℤ) + p.2 then (p.2 : ℚ) - p.1 else 0) +
        (if t = -((p.1 : ℤ) + p.2) then (p.2 : ℚ) - p.1 else 0) := by
    by_cases ht : t = (p.1 : ℤ) + p.2
    · rw [ite_eq_left (Or.inl ht), ite_eq_left ht, ite_eq_right (by omega), add_zero]
    · by_cases htneg : t = -((p.1 : ℤ) + p.2)
      · rw [ite_eq_left (Or.inr (by omega)), ite_eq_right ht, ite_eq_left htneg, zero_add]
      · simp only [ht, htneg, show -t ≠ (p.1 : ℤ) + p.2 by omega, or_self, ite_false, add_zero]
  rw [Finset.sum_congr rfl (fun t _ ↦ hind t), Finset.sum_add_distrib]
  simp only [Finset.sum_ite_eq', hmem, hmem', ite_true]
  ring

private lemma trace_zero_rhs (n : ℕ) (hn : 0 < n) :
    LinearMap.trace ℚ (homogeneousSubmodule (Fin 2) ℚ 0)
      (periodAction Even.zero (popaZagierElement ℚ (n : ℤ))) =
      (σ 1 n : ℚ) - (∑ p ∈ n.divisorsAntidiagonal, ((min p.1 p.2 : ℕ) : ℚ)) -
        hurwitzTraceSum n := by
  classical
  have hn' : (n : ℤ) ≠ 0 := by exact_mod_cast hn.ne'
  rw [trace_periodAction_popaZagierElement_eq_sum_trace_fibres hn' 0 Even.zero]
  have hd0 (t : ℤ) : (dickson 2 ((n : ℤ) : ℚ) 0).eval (t : ℚ) = 1 := by
    rw [dickson_zero]; norm_num
  simp_rw [hd0, mul_one]
  set I := Finset.Icc (-4 * (n : ℤ)) (4 * (n : ℤ))
  change (12 : ℚ)⁻¹ * ∑ t ∈ I, (fibreWeightInt t n : ℚ) = _
  have hneg : ∑ t ∈ I, (fibreWeightInt (-t) n : ℚ) = ∑ t ∈ I, (fibreWeightInt t n : ℚ) := by
    apply Finset.sum_bij (fun t _ ↦ -t)
    · intro t ht; simp only [I, Finset.mem_Icc] at ht ⊢; omega
    · intro t _ u _ h; omega
    · intro t ht; exact ⟨-t, by simp only [I, Finset.mem_Icc] at ht ⊢; omega, neg_neg t⟩
    · intro _ _; rfl
  have hsym := Finset.sum_congr rfl fun t (_ : t ∈ I) ↦ fibreWeightInt_pair n hn t
  rw [Finset.sum_add_distrib, hneg, Finset.sum_add_distrib, ← Finset.mul_sum,
    ← Finset.mul_sum] at hsym
  let s := n.divisorsAntidiagonal.filter (fun p ↦ p.1 < p.2)
  have hswap : (∑ t ∈ I, ∑ p ∈ s,
      (if t = (p.1 : ℤ) + p.2 ∨ -t = (p.1 : ℤ) + p.2 then (p.2 : ℚ) - p.1 else 0)) =
      2 * ∑ p ∈ s, ((p.2 : ℚ) - p.1) := by
    rw [Finset.sum_comm, Finset.mul_sum]
    exact Finset.sum_congr rfl fun p hp ↦ sum_split_trace_zero n p hp
  have hclass : (∑ t ∈ I, if t ^ 2 ≤ 4 * (n : ℤ) then
      hurwitzClassNumber (4 * n - t.natAbs ^ 2) else 0) = hurwitzTraceSum n := by
    rw [hurwitzTraceSum_def, Finset.sum_filter]
  rw [hswap, hclass] at hsym
  dsimp only [s] at hsym
  rw [Nat.sum_divisorsAntidiagonal_filter_sub n (fun d ↦ (d : ℚ))] at hsym
  have hsigma : (∑ d ∈ n.divisors, (d : ℚ)) = (σ 1 n : ℚ) := by
    simp [ArithmeticFunction.sigma_apply, Nat.cast_sum]
  rw [hsigma] at hsym
  linarith

/-- **The Kronecker--Hurwitz class number relation (divisor-minimum form).** For every positive
integer `n`, `∑_{t^2 ≤ 4n} H(4n - |t|^2) = 2 σ_1(n) - ∑_{(a, d) ∈ anti(n)} min(a, d)`. -/
theorem hurwitzTraceSum_eq_two_mul_sigma_sub_sum_min {n : ℕ} (hn : 0 < n) :
    hurwitzTraceSum n =
      2 * (σ 1 n : ℚ) - ∑ p ∈ n.divisorsAntidiagonal, ((min p.1 p.2 : ℕ) : ℚ) := by
  have hlhs := (trace_periodAction_zero (popaZagierElement ℚ (n : ℤ))).trans
    (sum_coeff_popaZagierElement n hn)
  have hrhs := trace_zero_rhs n hn
  linarith

end AlgebraicProof

/-! ### Divisor-maximum identity, bounds, and positivity -/

/-- For every `n : ℕ`, the sum of `min(a, d)` and `max(a, d)` over `(a, d) ∈ n.divisorsAntidiagonal`
equals `2 σ_1(n)`. -/
theorem sum_min_add_sum_max_divisorsAntidiagonal (n : ℕ) :
    (∑ p ∈ n.divisorsAntidiagonal, min p.1 p.2) +
      (∑ p ∈ n.divisorsAntidiagonal, max p.1 p.2) = 2 * σ 1 n := by
  rw [← Finset.sum_add_distrib]
  have hmin_max (p : ℕ × ℕ) : min p.1 p.2 + max p.1 p.2 = p.1 + p.2 := min_add_max p.1 p.2
  simp_rw [hmin_max]
  rw [Finset.sum_add_distrib, Nat.sum_divisorsAntidiagonal (fun a _ ↦ a),
    Nat.sum_divisorsAntidiagonal' (fun _ d ↦ d), ArithmeticFunction.sigma_one_apply, two_mul]

/-- **The Kronecker--Hurwitz class number relation (divisor-maximum form).** For every positive
integer `n`, `∑_{t^2 ≤ 4n} H(4n - |t|^2) = ∑_{(a, d) ∈ anti(n)} max(a, d)`; in particular, the
rational class-number sum is always a positive integer. -/
theorem hurwitzTraceSum_eq_sum_max_divisorsAntidiagonal {n : ℕ} (hn : 0 < n) :
    hurwitzTraceSum n = ∑ p ∈ n.divisorsAntidiagonal, ((max p.1 p.2 : ℕ) : ℚ) := by
  have hsum : (∑ p ∈ n.divisorsAntidiagonal, ((min p.1 p.2 : ℕ) : ℚ)) +
      (∑ p ∈ n.divisorsAntidiagonal, ((max p.1 p.2 : ℕ) : ℚ)) = 2 * (σ 1 n : ℚ) := by
    exact_mod_cast sum_min_add_sum_max_divisorsAntidiagonal n
  rw [hurwitzTraceSum_eq_two_mul_sigma_sub_sum_min hn]
  linarith

/-- Lower bound `σ_1(n) ≤ hurwitzTraceSum n` for every `0 < n`. -/
theorem sigma_le_hurwitzTraceSum {n : ℕ} (hn : 0 < n) :
    (σ 1 n : ℚ) ≤ hurwitzTraceSum n := by
  rw [hurwitzTraceSum_eq_sum_max_divisorsAntidiagonal hn]
  have hle : σ 1 n ≤ ∑ p ∈ n.divisorsAntidiagonal, max p.1 p.2 := by
    rw [ArithmeticFunction.sigma_one_apply, ← Nat.sum_divisorsAntidiagonal' (fun _ d ↦ d)]
    exact Finset.sum_le_sum fun p _ ↦ le_max_right p.1 p.2
  exact_mod_cast hle

/-- Upper bound `hurwitzTraceSum n ≤ 2 σ_1(n) - 1` for every `0 < n`. -/
theorem hurwitzTraceSum_le_two_mul_sigma_sub_one {n : ℕ} (hn : 0 < n) :
    hurwitzTraceSum n ≤ 2 * (σ 1 n : ℚ) - 1 := by
  rw [hurwitzTraceSum_eq_two_mul_sigma_sub_sum_min hn]
  have hmem : (1, n) ∈ n.divisorsAntidiagonal :=
    Nat.mem_divisorsAntidiagonal.mpr ⟨one_mul n, hn.ne'⟩
  have hone : 1 ≤ ∑ p ∈ n.divisorsAntidiagonal, min p.1 p.2 := by
    calc 1 = min 1 n := (Nat.min_eq_left hn).symm
      _ ≤ ∑ p ∈ n.divisorsAntidiagonal, min p.1 p.2 :=
        Finset.single_le_sum (f := fun p : ℕ × ℕ ↦ min p.1 p.2) (fun _ _ ↦ Nat.zero_le _) hmem
  have honeQ : (1 : ℚ) ≤ ∑ p ∈ n.divisorsAntidiagonal, ((min p.1 p.2 : ℕ) : ℚ) := by
    exact_mod_cast hone
  linarith

/-- For every `0 < n`, `1 ≤ hurwitzTraceSum n`. -/
theorem one_le_hurwitzTraceSum {n : ℕ} (hn : 0 < n) : 1 ≤ hurwitzTraceSum n := by
  have h1 : (1 : ℚ) ≤ (σ 1 n : ℚ) := by
    have hmem : 1 ∈ n.divisors := Nat.one_mem_divisors.mpr hn.ne'
    have hle : 1 ≤ σ 1 n := by
      rw [ArithmeticFunction.sigma_one_apply]
      exact Finset.single_le_sum (f := fun d : ℕ ↦ d) (fun _ _ ↦ Nat.zero_le _) hmem
    exact_mod_cast hle
  exact h1.trans (sigma_le_hurwitzTraceSum hn)

/-- Strict positivity `0 < hurwitzTraceSum n` for every `0 < n`. -/
theorem hurwitzTraceSum_pos {n : ℕ} (hn : 0 < n) : 0 < hurwitzTraceSum n :=
  lt_of_lt_of_le zero_lt_one (one_le_hurwitzTraceSum hn)

/-! ### Boundary-square separation and strict elliptic positivity -/

/-- **Separation of boundary squares.** For every `0 < n`,
`hurwitzEllipticSum n = hurwitzTraceSum n + (if IsSquare n then 1 / 6 else 0)`, since the two
boundary traces `t = ±2√n` contribute `2 H(0) = -1/6` when `n` is a positive square. -/
theorem hurwitzEllipticSum_eq_hurwitzTraceSum_add {n : ℕ} (hn : 0 < n) :
    hurwitzEllipticSum n = hurwitzTraceSum n + if IsSquare n then 1 / 6 else 0 := by
  classical
  set I := Finset.Icc (-4 * (n : ℤ)) (4 * (n : ℤ))
  have hsub : I.filter (fun t ↦ t ^ 2 < 4 * (n : ℤ)) ⊆ I.filter (fun t ↦ t ^ 2 ≤ 4 * (n : ℤ)) := by
    intro t ht
    obtain ⟨htI, hlt⟩ := Finset.mem_filter.mp ht
    exact Finset.mem_filter.mpr ⟨htI, hlt.le⟩
  have hsdiff : I.filter (fun t ↦ t ^ 2 ≤ 4 * (n : ℤ)) \ I.filter (fun t ↦ t ^ 2 < 4 * (n : ℤ)) =
      I.filter (fun t ↦ t ^ 2 = 4 * (n : ℤ)) := by
    ext t
    simp only [Finset.mem_sdiff, Finset.mem_filter]
    exact ⟨fun ⟨⟨htI, hle⟩, hlt⟩ ↦ ⟨htI, le_antisymm hle (not_lt.mp fun h ↦ hlt ⟨htI, h⟩)⟩,
      fun ⟨htI, heq⟩ ↦ ⟨⟨htI, heq.le⟩, fun ⟨_, hlt⟩ ↦ heq.not_lt hlt⟩⟩
  have hsplit :=
    Finset.sum_sdiff (f := fun t : ℤ ↦ hurwitzClassNumber (4 * n - t.natAbs ^ 2)) hsub
  rw [hsdiff] at hsplit
  rw [hurwitzEllipticSum_def, hurwitzTraceSum_def, ← hsplit]
  by_cases hsq : IsSquare n
  · obtain ⟨m, rfl⟩ := hsq
    have hm : 0 < m := by
      rcases eq_or_ne m 0 with rfl | hm0
      · simp at hn
      · omega
    have hset :
        I.filter (fun t ↦ t ^ 2 = 4 * ((m * m : ℕ) : ℤ)) = {2 * (m : ℤ), -(2 * (m : ℤ))} := by
      ext t
      simp only [I, Finset.mem_filter, Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨_, h⟩
        have h' : (t - 2 * m) * (t + 2 * m) = 0 := by push_cast at h; linear_combination h
        rcases mul_eq_zero.mp h' with h1 | h1 <;> [left; right] <;> omega
      · rintro (rfl | rfl) <;> refine ⟨⟨?_, ?_⟩, by push_cast; ring⟩ <;> push_cast <;> nlinarith
    have hne : (2 * (m : ℤ)) ≠ -(2 * (m : ℤ)) := by omega
    have hsq_true : IsSquare (m * m) := ⟨m, rfl⟩
    rw [ite_eq_left hsq_true, hset, Finset.sum_pair hne]
    have h1 : 4 * (m * m) - (2 * (m : ℤ)).natAbs ^ 2 = 0 := by
      have habs : (2 * (m : ℤ)).natAbs = 2 * m := by
        rw [show (2 * (m : ℤ)) = ((2 * m : ℕ) : ℤ) by push_cast; rfl, Int.natAbs_natCast]
      rw [habs, show (2 * m) ^ 2 = 4 * (m * m) by ring, Nat.sub_self]
    have h2 : 4 * (m * m) - (-(2 * (m : ℤ))).natAbs ^ 2 = 0 := by
      rw [Int.natAbs_neg]
      exact h1
    rw [h1, h2, hurwitzClassNumber_zero]
    ring
  · have hempty : I.filter (fun t ↦ t ^ 2 = 4 * (n : ℤ)) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro t _ ht
      apply hsq
      have heven : Even (t ^ 2) := ⟨2 * n, by omega⟩
      obtain ⟨k, hk⟩ := (Int.even_pow.mp heven).1
      have htk : t = 2 * k := by omega
      have hnk : (n : ℤ) = k.natAbs * k.natAbs := by
        have h4 : 4 * (n : ℤ) = 4 * (k * k) := by rw [← ht, htk]; ring
        have hkk : (n : ℤ) = k * k := by omega
        rw [hkk, ← sq, ← sq_abs, ← Int.natCast_natAbs, sq]
      exact ⟨k.natAbs, by exact_mod_cast hnk⟩
    rw [ite_eq_right hsq, hempty, Finset.sum_empty]
    ring

/-- When `0 < n` and `n` is a square, `hurwitzEllipticSum n = hurwitzTraceSum n + 1 / 6`. -/
theorem hurwitzEllipticSum_of_isSquare {n : ℕ} (hn : 0 < n) (hsq : IsSquare n) :
    hurwitzEllipticSum n = hurwitzTraceSum n + 1 / 6 := by
  rw [hurwitzEllipticSum_eq_hurwitzTraceSum_add hn, ite_eq_left hsq]

/-- When `n` is not a square, `hurwitzEllipticSum n = hurwitzTraceSum n` (for all `n : ℕ`). -/
theorem hurwitzEllipticSum_of_not_isSquare {n : ℕ} (hnsq : ¬IsSquare n) :
    hurwitzEllipticSum n = hurwitzTraceSum n := by
  rcases eq_or_ne n 0 with rfl | hn
  · exact absurd ⟨0, rfl⟩ hnsq
  · rw [hurwitzEllipticSum_eq_hurwitzTraceSum_add (Nat.pos_of_ne_zero hn), ite_eq_right hnsq,
      add_zero]

/-- For every `0 < n`, `1 ≤ hurwitzEllipticSum n`. -/
theorem one_le_hurwitzEllipticSum {n : ℕ} (hn : 0 < n) : 1 ≤ hurwitzEllipticSum n := by
  rw [hurwitzEllipticSum_eq_hurwitzTraceSum_add hn]
  have htr := one_le_hurwitzTraceSum hn
  have hnonneg : (0 : ℚ) ≤ if IsSquare n then 1 / 6 else 0 := by split_ifs <;> norm_num
  linarith

/-- Strict positivity `0 < hurwitzEllipticSum n` for every `0 < n`. -/
theorem hurwitzEllipticSum_pos {n : ℕ} (hn : 0 < n) : 0 < hurwitzEllipticSum n :=
  lt_of_lt_of_le zero_lt_one (one_le_hurwitzEllipticSum hn)

/-! ### Prime specialization -/

/-- **Prime specialization of the Kronecker--Hurwitz trace sum.** For every prime `p`,
`∑_{t^2 ≤ 4p} H(4p - |t|^2) = 2 p`. -/
theorem hurwitzTraceSum_prime {p : ℕ} (hp : p.Prime) :
    hurwitzTraceSum p = 2 * (p : ℚ) := by
  rw [hurwitzTraceSum_eq_sum_max_divisorsAntidiagonal hp.pos]
  rw [Nat.sum_divisorsAntidiagonal (fun a d ↦ ((max a d : ℕ) : ℚ)), hp.divisors]
  have hne : (1 : ℕ) ≠ p := hp.ne_one.symm
  rw [Finset.sum_pair hne, Nat.div_one, Nat.div_self hp.pos, max_eq_left hp.one_le,
    max_eq_right hp.one_le, two_mul]

/-- **Prime specialization of the strict elliptic Hurwitz sum.** For every prime `p`,
`∑_{t^2 < 4p} H(4p - |t|^2) = 2 p`. -/
theorem hurwitzEllipticSum_prime {p : ℕ} (hp : p.Prime) :
    hurwitzEllipticSum p = 2 * (p : ℚ) := by
  rw [hurwitzEllipticSum_of_not_isSquare hp.not_isSquare, hurwitzTraceSum_prime hp]

/-! ### Expansion in primitive class numbers -/

/-- Expansion of `hurwitzEllipticSum n` in terms of the primitive reduced form counts
`#(primitiveReducedForms ((4 * n - t.natAbs ^ 2) / g ^ 2))`, valid for every `n : ℕ`. -/
theorem hurwitzEllipticSum_eq_sum_card_primitiveReducedForms (n : ℕ) :
    hurwitzEllipticSum n =
      ∑ t ∈ (Finset.Icc (-4 * (n : ℤ)) (4 * (n : ℤ))).filter (fun t ↦ t ^ 2 < 4 * (n : ℤ)),
        ∑ g ∈ (4 * n - t.natAbs ^ 2).divisors with g ^ 2 ∣ (4 * n - t.natAbs ^ 2),
          2 * (#(primitiveReducedForms ((4 * n - t.natAbs ^ 2) / g ^ 2)) : ℚ) /
            (if (4 * n - t.natAbs ^ 2) / g ^ 2 = 3 then 6
             else if (4 * n - t.natAbs ^ 2) / g ^ 2 = 4 then 4 else 2 : ℚ) := by
  rw [hurwitzEllipticSum_def]
  refine Finset.sum_congr rfl fun t ht ↦ ?_
  have hlt : t.natAbs ^ 2 < 4 * n := by
    have ht' := (Finset.mem_filter.mp ht).2
    exact_mod_cast (Int.natAbs_sq t).trans_lt ht'
  exact hurwitzClassNumber_eq_sum_card_primitiveReducedForms (by omega)

/-- **Kronecker--Hurwitz class number relation in primitive class numbers.** For every `0 < n`,
expanding each strict elliptic Hurwitz term `t^2 < 4n` by content equates the double sum over
primitive reduced form counts to `∑_{(a, d) ∈ anti(n)} max(a, d) + (1/6) 1_□(n)`. -/
theorem sum_sum_card_primitiveReducedForms_eq_sum_max_add {n : ℕ} (hn : 0 < n) :
    (∑ t ∈ (Finset.Icc (-4 * (n : ℤ)) (4 * (n : ℤ))).filter (fun t ↦ t ^ 2 < 4 * (n : ℤ)),
      ∑ g ∈ (4 * n - t.natAbs ^ 2).divisors with g ^ 2 ∣ (4 * n - t.natAbs ^ 2),
        2 * (#(primitiveReducedForms ((4 * n - t.natAbs ^ 2) / g ^ 2)) : ℚ) /
          (if (4 * n - t.natAbs ^ 2) / g ^ 2 = 3 then 6
           else if (4 * n - t.natAbs ^ 2) / g ^ 2 = 4 then 4 else 2 : ℚ)) =
      (∑ p ∈ n.divisorsAntidiagonal, ((max p.1 p.2 : ℕ) : ℚ)) +
        if IsSquare n then 1 / 6 else 0 := by
  rw [← hurwitzEllipticSum_eq_sum_card_primitiveReducedForms,
    hurwitzEllipticSum_eq_hurwitzTraceSum_add hn,
    hurwitzTraceSum_eq_sum_max_divisorsAntidiagonal hn]

end TauCeti
