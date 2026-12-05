module

public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.RingTheory.PowerSeries.Derivative

import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Eval.Coeff
import Mathlib.Analysis.Real.Sqrt

/-!
# Satake Power Sums, Newton–Girard Recurrences, and Multiset Rigidity

Algebraic rigidity of complex Satake multisets `Multiset ℂ` from their power sums, monic
characteristic polynomials, and reciprocal local Euler polynomials:

- **Power sums and functorial Satake operations**: `Automorphic.SatakePowerSum.multisetPowerSum`,
  scalar twists `Automorphic.SatakePowerSum.satakeTwist`, contragredients
  `Automorphic.SatakePowerSum.satakeDual`, Adams base-change powers
  `Automorphic.SatakePowerSum.satakeAdams`, Rankin–Selberg tensor products
  `Automorphic.SatakePowerSum.satakeTensor`, additivity under isobaric sums, conjugation
  equivariance, multiplicative factorization of Rankin–Selberg power sums, and Hermitian
  non-negativity `0 ≤ (multisetPowerSum (satakeTensor A (A.map (starRingEnd ℂ))) k).re`.
- **Characteristic and reciprocal Euler polynomials**:
  `Automorphic.SatakePowerSum.satakeCharPoly` and `Automorphic.SatakePowerSum.satakeEulerPoly`,
  monicity, degree formulas, root recovery `satakeCharPoly_roots`, characteristic-polynomial
  injectivity `satakeCharPoly_inj`, degree exactness on nonzero Satake multisets, and exact
  coefficient reversal duality `satakeCharPoly_coeff_eq_satakeEulerPoly_coeff`.
- **Formal logarithmic derivative and Newton–Girard recurrences**:
  `Automorphic.SatakePowerSum.satakeLogDerivSeries`, the formal power series identity
  `-X * E_A'(X) = E_A(X) * S_A(X)` (`neg_X_mul_derivative_satakeEulerPoly`), Newton's recursive
  identities (`newton_girard_satakeEulerPoly`, `satakeEulerPoly_coeff_eq_neg_inv_mul_sum`,
  `newton_girard_satakeCharPoly`), higher power-sum linear recurrences, and equal-rank multiset
  rigidity (`eq_of_card_eq_of_multisetPowerSum_eq`).
- **Zero-padding invariance, cross-rank nonzero rigidity, and sharpness**:
  zero-padding invariance (`multisetPowerSum_add_replicate_zero`), cross-rank nonzero Satake
  rigidity without equal-cardinality assumptions
  (`eq_and_card_eq_of_zero_not_mem_of_multisetPowerSum_eq_max`,
  `eq_and_card_eq_of_zero_not_mem_of_forall_multisetPowerSum_eq`), nonzero support recovery
  (`satakeNonzeroSupport_eq_of_multisetPowerSum_eq_max`), reciprocal Euler polynomial evaluation
  injectivity (`satakeEulerPoly_inj_of_zero_not_mem`), concrete tempered Satake multisets
  (`{1, -1}`, `{i, -i}`, `{1, ω, ω²}`), and sharpness counterexamples for `0 ∉ A` and for the
  Newton cutoff `k ≤ A.card`.

## Main declarations

- `Automorphic.SatakePowerSum.multisetPowerSum`, `Automorphic.SatakePowerSum.satakeCharPoly`,
  `Automorphic.SatakePowerSum.satakeEulerPoly`, `Automorphic.SatakePowerSum.satakeLogDerivSeries`
- `Automorphic.SatakePowerSum.satakeTwist`, `Automorphic.SatakePowerSum.satakeDual`,
  `Automorphic.SatakePowerSum.satakeAdams`, `Automorphic.SatakePowerSum.satakeTensor`,
  `Automorphic.SatakePowerSum.satakeNonzeroSupport`
- `Automorphic.SatakePowerSum.satakeCharPoly_roots`,
  `Automorphic.SatakePowerSum.satakeCharPoly_inj`,
  `Automorphic.SatakePowerSum.satakeCharPoly_coeff_eq_satakeEulerPoly_coeff`
- `Automorphic.SatakePowerSum.neg_X_mul_derivative_satakeEulerPoly`,
  `Automorphic.SatakePowerSum.newton_girard_satakeEulerPoly`,
  `Automorphic.SatakePowerSum.eq_of_card_eq_of_multisetPowerSum_eq`
- `Automorphic.SatakePowerSum.multisetPowerSum_add_replicate_zero`,
  `Automorphic.SatakePowerSum.eq_and_card_eq_of_zero_not_mem_of_multisetPowerSum_eq_max`,
  `Automorphic.SatakePowerSum.satakeEulerPoly_inj_of_zero_not_mem`
- `Automorphic.SatakePowerSum.signPairSatake`, `Automorphic.SatakePowerSum.imagPairSatake`,
  `Automorphic.SatakePowerSum.cubicRootsSatake`,
  `Automorphic.SatakePowerSum.exists_zero_mem_powerSum_eq_and_ne`,
  `Automorphic.SatakePowerSum.exists_card_two_powerSum_lt_eq_and_ne`,
  `Automorphic.SatakePowerSum.exists_card_three_powerSum_lt_eq_and_ne`
-/

@[expose] public section

open Complex Polynomial

namespace Automorphic.SatakePowerSum

/-! ### 1. Satake Power Sums and Functorial Multiset Operations -/

/-- The `k`-th power sum `∑_{z ∈ A} z^k` of a finite complex Satake multiset `A`. -/
noncomputable def multisetPowerSum (A : Multiset ℂ) (k : ℕ) : ℂ := (A.map (fun z ↦ z ^ k)).sum

/-- Definitional unfolding of `multisetPowerSum`. -/
theorem multisetPowerSum_def (A : Multiset ℂ) (k : ℕ) :
    multisetPowerSum A k = (A.map (fun z ↦ z ^ k)).sum := rfl

@[scoped simp] theorem multisetPowerSum_empty (k : ℕ) : multisetPowerSum 0 k = 0 := by
  simp [multisetPowerSum]

@[scoped simp] theorem multisetPowerSum_cons (α : ℂ) (A : Multiset ℂ) (k : ℕ) :
    multisetPowerSum (α ::ₘ A) k = α ^ k + multisetPowerSum A k := by simp [multisetPowerSum]

@[scoped simp] theorem multisetPowerSum_singleton (α : ℂ) (k : ℕ) :
    multisetPowerSum {α} k = α ^ k := by simp [multisetPowerSum]

/-- Isobaric additivity of Satake power sums: `p_k(A + B) = p_k(A) + p_k(B)`. -/
@[scoped simp] theorem multisetPowerSum_add (A B : Multiset ℂ) (k : ℕ) :
    multisetPowerSum (A + B) k = multisetPowerSum A k + multisetPowerSum B k := by
  simp [multisetPowerSum]

/-- Natural-multiple scaling law `p_k(m • A) = m * p_k(A)` for Satake multisets. -/
@[scoped simp] theorem multisetPowerSum_nsmul (m : ℕ) (A : Multiset ℂ) (k : ℕ) :
    multisetPowerSum (m • A) k = m * multisetPowerSum A k := by
  induction m with
  | zero => simp [multisetPowerSum]
  | succ m ih =>
    rw [succ_nsmul, multisetPowerSum_add, ih, Nat.cast_add, Nat.cast_one]
    ring

/-- Power sum of a replicated multiset `Multiset.replicate r α`. -/
@[scoped simp] theorem multisetPowerSum_replicate (r : ℕ) (α : ℂ) (k : ℕ) :
    multisetPowerSum (Multiset.replicate r α) k = r * α ^ k := by
  rw [← Multiset.nsmul_singleton, multisetPowerSum_nsmul, multisetPowerSum_singleton]

/-- At exponent `0`, the power sum `p_0(A)` equals the multiset cardinality `(A.card : ℂ)`. -/
@[scoped simp] theorem multisetPowerSum_zero (A : Multiset ℂ) :
    multisetPowerSum A 0 = (A.card : ℂ) := by
  induction A using Multiset.induction_on with
  | empty => simp
  | cons α B ih =>
    rw [multisetPowerSum_cons, pow_zero, ih, Multiset.card_cons, Nat.cast_add, Nat.cast_one]
    ring

/-- At exponent `1`, the power sum `p_1(A)` equals `A.sum`. -/
@[scoped simp] theorem multisetPowerSum_one (A : Multiset ℂ) : multisetPowerSum A 1 = A.sum := by
  induction A using Multiset.induction_on with
  | empty => simp
  | cons α B ih => rw [multisetPowerSum_cons, pow_one, ih, Multiset.sum_cons]

/-- Conjugation equivariance of Satake power sums under `starRingEnd ℂ`. -/
theorem multisetPowerSum_conj (A : Multiset ℂ) (k : ℕ) :
    multisetPowerSum (A.map (starRingEnd ℂ)) k = starRingEnd ℂ (multisetPowerSum A k) := by
  induction A using Multiset.induction_on with
  | empty => simp
  | cons α B ih =>
    rw [Multiset.map_cons, multisetPowerSum_cons, multisetPowerSum_cons, map_add, map_pow, ih]

/-- Scalar character twist `c · A = {c * α | α ∈ A}` of a Satake multiset. -/
noncomputable def satakeTwist (c : ℂ) (A : Multiset ℂ) : Multiset ℂ := A.map (fun z ↦ c * z)

/-- Definitional unfolding of `satakeTwist`. -/
theorem satakeTwist_def (c : ℂ) (A : Multiset ℂ) : satakeTwist c A = A.map (fun z ↦ c * z) := rfl

@[scoped simp] theorem satakeTwist_empty (c : ℂ) : satakeTwist c 0 = 0 := by simp [satakeTwist]

@[scoped simp] theorem satakeTwist_cons (c α : ℂ) (A : Multiset ℂ) :
    satakeTwist c (α ::ₘ A) = (c * α) ::ₘ satakeTwist c A := by simp [satakeTwist]

@[scoped simp] theorem satakeTwist_singleton (c α : ℂ) : satakeTwist c {α} = {c * α} := by
  simp [satakeTwist]

@[scoped simp] theorem satakeTwist_add (c : ℂ) (A B : Multiset ℂ) :
    satakeTwist c (A + B) = satakeTwist c A + satakeTwist c B := by simp [satakeTwist]

@[scoped simp] theorem card_satakeTwist (c : ℂ) (A : Multiset ℂ) :
    (satakeTwist c A).card = A.card := by simp [satakeTwist]

@[scoped simp] theorem satakeTwist_one (A : Multiset ℂ) : satakeTwist 1 A = A := by
  simp [satakeTwist]

/-- Associativity of successive scalar twists: `satakeTwist c₁ (satakeTwist c₂ A)`. -/
theorem satakeTwist_satakeTwist (c₁ c₂ : ℂ) (A : Multiset ℂ) :
    satakeTwist c₁ (satakeTwist c₂ A) = satakeTwist (c₁ * c₂) A := by
  simp [satakeTwist, Multiset.map_map, mul_assoc]

/-- Nonzero scalar twists preserve the non-vanishing condition `0 ∉ A`. -/
theorem zero_not_mem_satakeTwist_iff {c : ℂ} (hc : c ≠ 0) (A : Multiset ℂ) :
    (0 : ℂ) ∉ satakeTwist c A ↔ (0 : ℂ) ∉ A := by simp [satakeTwist, hc]

/-- Power-sum scaling under scalar twist: `p_k(c · A) = c^k * p_k(A)`. -/
theorem multisetPowerSum_satakeTwist (c : ℂ) (A : Multiset ℂ) (k : ℕ) :
    multisetPowerSum (satakeTwist c A) k = c ^ k * multisetPowerSum A k := by
  induction A using Multiset.induction_on with
  | empty => simp
  | cons α B ih =>
    rw [satakeTwist_cons, multisetPowerSum_cons, multisetPowerSum_cons, mul_pow, ih]
    ring

/-- Contragredient Satake multiset `A^∨ = {α⁻¹ | α ∈ A}` (using totalized `0⁻¹ = 0` on `ℂ`). -/
noncomputable def satakeDual (A : Multiset ℂ) : Multiset ℂ := A.map Inv.inv

/-- Definitional unfolding of `satakeDual`. -/
theorem satakeDual_def (A : Multiset ℂ) : satakeDual A = A.map Inv.inv := rfl

@[scoped simp] theorem satakeDual_empty : satakeDual 0 = 0 := by simp [satakeDual]

@[scoped simp] theorem satakeDual_cons (α : ℂ) (A : Multiset ℂ) :
    satakeDual (α ::ₘ A) = α⁻¹ ::ₘ satakeDual A := by simp [satakeDual]

@[scoped simp] theorem satakeDual_add (A B : Multiset ℂ) :
    satakeDual (A + B) = satakeDual A + satakeDual B := by simp [satakeDual]

@[scoped simp] theorem card_satakeDual (A : Multiset ℂ) : (satakeDual A).card = A.card := by
  simp [satakeDual]

/-- Involutivity `(A^∨)^∨ = A` of contragredient duality on `Multiset ℂ`. -/
@[scoped simp] theorem satakeDual_satakeDual (A : Multiset ℂ) : satakeDual (satakeDual A) = A := by
  simp [satakeDual, Multiset.map_map]

/-- Contragredient duality preserves the non-vanishing condition `0 ∉ A`. -/
theorem zero_not_mem_satakeDual_iff (A : Multiset ℂ) :
    (0 : ℂ) ∉ satakeDual A ↔ (0 : ℂ) ∉ A := by simp [satakeDual]

/-- Adams / cyclic base-change power `ψ^r(A) = {α^r | α ∈ A}` of a Satake multiset. -/
noncomputable def satakeAdams (r : ℕ) (A : Multiset ℂ) : Multiset ℂ := A.map (fun z ↦ z ^ r)

/-- Definitional unfolding of `satakeAdams`. -/
theorem satakeAdams_def (r : ℕ) (A : Multiset ℂ) : satakeAdams r A = A.map (fun z ↦ z ^ r) := rfl

@[scoped simp] theorem satakeAdams_empty (r : ℕ) : satakeAdams r 0 = 0 := by simp [satakeAdams]

@[scoped simp] theorem satakeAdams_cons (r : ℕ) (α : ℂ) (A : Multiset ℂ) :
    satakeAdams r (α ::ₘ A) = (α ^ r) ::ₘ satakeAdams r A := by simp [satakeAdams]

@[scoped simp] theorem satakeAdams_add (r : ℕ) (A B : Multiset ℂ) :
    satakeAdams r (A + B) = satakeAdams r A + satakeAdams r B := by simp [satakeAdams]

@[scoped simp] theorem card_satakeAdams (r : ℕ) (A : Multiset ℂ) :
    (satakeAdams r A).card = A.card := by simp [satakeAdams]

/-- Power-sum composition law for Adams operations: `p_k(ψ^r(A)) = p_{r * k}(A)`. -/
theorem multisetPowerSum_satakeAdams (r : ℕ) (A : Multiset ℂ) (k : ℕ) :
    multisetPowerSum (satakeAdams r A) k = multisetPowerSum A (r * k) := by
  induction A using Multiset.induction_on with
  | empty => simp
  | cons α B ih =>
    rw [satakeAdams_cons, multisetPowerSum_cons, multisetPowerSum_cons, ← pow_mul, ih]

/-- Rankin–Selberg tensor-product multiset `A ⊠ B = {α * β | (α, β) ∈ A ×ˢ B}`. -/
noncomputable def satakeTensor (A B : Multiset ℂ) : Multiset ℂ :=
  (A ×ˢ B).map (fun p ↦ p.1 * p.2)

/-- Definitional unfolding of `satakeTensor`. -/
theorem satakeTensor_def (A B : Multiset ℂ) :
    satakeTensor A B = (A ×ˢ B).map (fun p ↦ p.1 * p.2) := rfl

@[scoped simp] theorem satakeTensor_empty_left (B : Multiset ℂ) : satakeTensor 0 B = 0 := by
  simp [satakeTensor]

@[scoped simp] theorem satakeTensor_empty_right (A : Multiset ℂ) : satakeTensor A 0 = 0 := by
  simp [satakeTensor]

@[scoped simp] theorem card_satakeTensor (A B : Multiset ℂ) :
    (satakeTensor A B).card = A.card * B.card := by simp [satakeTensor]

/-- Decomposing `satakeTensor (α ::ₘ A) B` into a scalar twist plus `satakeTensor A B`. -/
theorem satakeTensor_cons_left (α : ℂ) (A B : Multiset ℂ) :
    satakeTensor (α ::ₘ A) B = satakeTwist α B + satakeTensor A B := by
  simp [satakeTensor, satakeTwist, Multiset.cons_product, Multiset.map_add, Multiset.map_map]

/-- Left distributivity of `satakeTensor` over isobaric multiset sums. -/
theorem satakeTensor_add_left (A₁ A₂ B : Multiset ℂ) :
    satakeTensor (A₁ + A₂) B = satakeTensor A₁ B + satakeTensor A₂ B := by
  simp [satakeTensor, Multiset.add_product]

/-- Right distributivity of `satakeTensor` over isobaric multiset sums. -/
theorem satakeTensor_add_right (A B₁ B₂ : Multiset ℂ) :
    satakeTensor A (B₁ + B₂) = satakeTensor A B₁ + satakeTensor A B₂ := by
  simp [satakeTensor, Multiset.product_add]

/-- Non-vanishing of `satakeTensor A B` when both `0 ∉ A` and `0 ∉ B`. -/
theorem zero_not_mem_satakeTensor {A B : Multiset ℂ} (hA : (0 : ℂ) ∉ A) (hB : (0 : ℂ) ∉ B) :
    (0 : ℂ) ∉ satakeTensor A B := by
  rw [satakeTensor, Multiset.mem_map]
  rintro ⟨⟨α, β⟩, hmem, hmul⟩
  rw [Multiset.mem_product] at hmem
  rcases mul_eq_zero.mp hmul with rfl | rfl
  · exact hA hmem.1
  · exact hB hmem.2

/-- Multiplicativity of Satake power sums under Rankin–Selberg tensor products:
`p_k(A ⊠ B) = p_k(A) * p_k(B)`. -/
theorem multisetPowerSum_satakeTensor (A B : Multiset ℂ) (k : ℕ) :
    multisetPowerSum (satakeTensor A B) k = multisetPowerSum A k * multisetPowerSum B k := by
  induction A using Multiset.induction_on with
  | empty => simp
  | cons α A' ih =>
    rw [satakeTensor_cons_left, multisetPowerSum_add, multisetPowerSum_satakeTwist, ih,
      multisetPowerSum_cons]
    ring

/-- Hermitian Rankin–Selberg self-convolution identity `p_k(A ⊠ Ā) = Complex.normSq (p_k(A))`. -/
theorem multisetPowerSum_satakeTensor_conj_eq_normSq (A : Multiset ℂ) (k : ℕ) :
    multisetPowerSum (satakeTensor A (A.map (starRingEnd ℂ))) k =
      (Complex.normSq (multisetPowerSum A k) : ℂ) := by
  rw [multisetPowerSum_satakeTensor, multisetPowerSum_conj, Complex.mul_conj]

/-- Non-negativity of the real part of the Hermitian Rankin–Selberg power sum `p_k(A ⊠ Ā)`. -/
theorem multisetPowerSum_satakeTensor_conj_re_nonneg (A : Multiset ℂ) (k : ℕ) :
    0 ≤ (multisetPowerSum (satakeTensor A (A.map (starRingEnd ℂ))) k).re := by
  rw [multisetPowerSum_satakeTensor_conj_eq_normSq, Complex.ofReal_re]
  exact Complex.normSq_nonneg (multisetPowerSum A k)

/-- Vanishing of the imaginary part of the Hermitian Rankin–Selberg power sum `p_k(A ⊠ Ā)`. -/
theorem multisetPowerSum_satakeTensor_conj_im_eq_zero (A : Multiset ℂ) (k : ℕ) :
    (multisetPowerSum (satakeTensor A (A.map (starRingEnd ℂ))) k).im = 0 := by
  rw [multisetPowerSum_satakeTensor_conj_eq_normSq, Complex.ofReal_im]

/-! ### 2. Characteristic Polynomials, Reciprocal Euler Polynomials, and Reversal Duality -/

/-- Monic Satake characteristic polynomial `χ_A(X) = ∏_{α ∈ A} (X - α)` in `Polynomial ℂ`. -/
noncomputable def satakeCharPoly (A : Multiset ℂ) : Polynomial ℂ :=
  (A.map (fun α ↦ Polynomial.X - Polynomial.C α)).prod

/-- Definitional unfolding of `satakeCharPoly`. -/
theorem satakeCharPoly_def (A : Multiset ℂ) :
    satakeCharPoly A = (A.map (fun α ↦ Polynomial.X - Polynomial.C α)).prod := rfl

@[scoped simp] theorem satakeCharPoly_empty : satakeCharPoly 0 = 1 := by simp [satakeCharPoly]

@[scoped simp] theorem satakeCharPoly_cons (α : ℂ) (A : Multiset ℂ) :
    satakeCharPoly (α ::ₘ A) = (Polynomial.X - Polynomial.C α) * satakeCharPoly A := by
  simp [satakeCharPoly]

@[scoped simp] theorem satakeCharPoly_singleton (α : ℂ) :
    satakeCharPoly {α} = Polynomial.X - Polynomial.C α := by simp [satakeCharPoly]

/-- Multiplicativity of `satakeCharPoly` on isobaric multiset sums. -/
@[scoped simp] theorem satakeCharPoly_add (A B : Multiset ℂ) :
    satakeCharPoly (A + B) = satakeCharPoly A * satakeCharPoly B := by simp [satakeCharPoly]

/-- `satakeCharPoly A` is always monic. -/
theorem satakeCharPoly_monic (A : Multiset ℂ) : (satakeCharPoly A).Monic := by
  rw [satakeCharPoly_def]
  exact Polynomial.monic_multiset_prod_of_monic _ _ (fun α _ ↦ Polynomial.monic_X_sub_C α)

/-- `satakeCharPoly A` is nonzero in `Polynomial ℂ`. -/
theorem satakeCharPoly_ne_zero (A : Multiset ℂ) : satakeCharPoly A ≠ 0 :=
  (satakeCharPoly_monic A).ne_zero

/-- The `natDegree` of `satakeCharPoly A` equals `A.card`. -/
@[scoped simp] theorem satakeCharPoly_natDegree (A : Multiset ℂ) :
    natDegree (satakeCharPoly A) = A.card := by
  rw [satakeCharPoly_def]
  exact Polynomial.natDegree_multiset_prod_X_sub_C_eq_card A

/-- The `degree` of `satakeCharPoly A` in `WithBot ℕ` equals `(A.card : WithBot ℕ)`. -/
theorem satakeCharPoly_degree (A : Multiset ℂ) : (satakeCharPoly A).degree = A.card := by
  rw [Polynomial.degree_eq_natDegree (satakeCharPoly_ne_zero A), satakeCharPoly_natDegree]

/-- Vanishing of high-degree coefficients of `satakeCharPoly A` above `A.card`. -/
theorem satakeCharPoly_coeff_eq_zero_of_gt {A : Multiset ℂ} {m : ℕ} (hm : A.card < m) :
    (satakeCharPoly A).coeff m = 0 := by
  apply Polynomial.coeff_eq_zero_of_natDegree_lt
  rwa [satakeCharPoly_natDegree]

/-- Leading coefficient `[X^|A|] χ_A = 1` of `satakeCharPoly A`. -/
theorem satakeCharPoly_coeff_card (A : Multiset ℂ) : (satakeCharPoly A).coeff A.card = 1 := by
  have hm : (satakeCharPoly A).leadingCoeff = 1 := satakeCharPoly_monic A
  rwa [Polynomial.leadingCoeff, satakeCharPoly_natDegree] at hm

/-- Pointwise evaluation formula `χ_A(x) = ∏_{α ∈ A} (x - α)`. -/
theorem satakeCharPoly_eval (A : Multiset ℂ) (x : ℂ) :
    (satakeCharPoly A).eval x = (A.map (fun α ↦ x - α)).prod := by
  induction A using Multiset.induction_on with
  | empty => simp
  | cons α B ih =>
    rw [satakeCharPoly_cons, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X,
      Polynomial.eval_C, ih, Multiset.map_cons, Multiset.prod_cons]

/-- Constant term `[X^0] χ_A = (-1)^|A| * A.prod` of `satakeCharPoly A`. -/
theorem satakeCharPoly_coeff_zero (A : Multiset ℂ) :
    (satakeCharPoly A).coeff 0 = (-1 : ℂ) ^ A.card * A.prod := by
  induction A using Multiset.induction_on with
  | empty => simp
  | cons α B ih =>
    rw [satakeCharPoly_cons, Polynomial.mul_coeff_zero, Polynomial.coeff_sub,
      Polynomial.coeff_X_zero, Polynomial.coeff_C_zero, zero_sub, ih, Multiset.card_cons,
      Multiset.prod_cons, pow_succ]
    ring

/-- The complex root multiset of `satakeCharPoly A` recovers `A` with exact multiplicities. -/
@[scoped simp] theorem satakeCharPoly_roots (A : Multiset ℂ) : (satakeCharPoly A).roots = A := by
  rw [satakeCharPoly_def]
  exact Polynomial.roots_multiset_prod_X_sub_C A

/-- Injectivity of `satakeCharPoly`: two complex multisets have the same Satake characteristic
polynomial if and only if they are equal. -/
theorem satakeCharPoly_inj {A B : Multiset ℂ} : satakeCharPoly A = satakeCharPoly B ↔ A = B := by
  constructor
  · intro h
    have hr := congrArg Polynomial.roots h
    rwa [satakeCharPoly_roots, satakeCharPoly_roots] at hr
  · rintro rfl
    rfl

/-- Reciprocal local Euler polynomial `E_A(X) = ∏_{α ∈ A} (1 - α X)` in `Polynomial ℂ`. -/
noncomputable def satakeEulerPoly (A : Multiset ℂ) : Polynomial ℂ :=
  (A.map (fun α ↦ 1 - Polynomial.C α * Polynomial.X)).prod

/-- Definitional unfolding of `satakeEulerPoly`. -/
theorem satakeEulerPoly_def (A : Multiset ℂ) :
    satakeEulerPoly A = (A.map (fun α ↦ 1 - Polynomial.C α * Polynomial.X)).prod := rfl

@[scoped simp] theorem satakeEulerPoly_empty : satakeEulerPoly 0 = 1 := by simp [satakeEulerPoly]

@[scoped simp] theorem satakeEulerPoly_cons (α : ℂ) (A : Multiset ℂ) :
    satakeEulerPoly (α ::ₘ A) = (1 - Polynomial.C α * Polynomial.X) * satakeEulerPoly A := by
  simp [satakeEulerPoly]

@[scoped simp] theorem satakeEulerPoly_singleton (α : ℂ) :
    satakeEulerPoly {α} = 1 - Polynomial.C α * Polynomial.X := by simp [satakeEulerPoly]

/-- Multiplicativity of `satakeEulerPoly` on isobaric multiset sums. -/
@[scoped simp] theorem satakeEulerPoly_add (A B : Multiset ℂ) :
    satakeEulerPoly (A + B) = satakeEulerPoly A * satakeEulerPoly B := by simp [satakeEulerPoly]

/-- Pointwise evaluation formula `E_A(x) = ∏_{α ∈ A} (1 - α * x)`. -/
theorem satakeEulerPoly_eval (A : Multiset ℂ) (x : ℂ) :
    (satakeEulerPoly A).eval x = (A.map (fun α ↦ 1 - α * x)).prod := by
  induction A using Multiset.induction_on with
  | empty => simp
  | cons α B ih =>
    rw [satakeEulerPoly_cons, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_one,
      Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, ih, Multiset.map_cons,
      Multiset.prod_cons]

/-- Normalization `E_A(0) = 1` of the reciprocal Euler polynomial at `X = 0`. -/
@[scoped simp] theorem satakeEulerPoly_eval_zero (A : Multiset ℂ) :
    (satakeEulerPoly A).eval 0 = 1 := by simp [satakeEulerPoly_eval]

/-- Constant coefficient `[X^0] E_A = 1` of `satakeEulerPoly A`. -/
@[scoped simp] theorem satakeEulerPoly_coeff_zero (A : Multiset ℂ) :
    (satakeEulerPoly A).coeff 0 = 1 := by
  rw [Polynomial.coeff_zero_eq_eval_zero, satakeEulerPoly_eval_zero]

/-- `satakeEulerPoly A` is never the zero polynomial. -/
theorem satakeEulerPoly_ne_zero (A : Multiset ℂ) : satakeEulerPoly A ≠ 0 := by
  intro h
  have hc := congrArg (fun p : Polynomial ℂ ↦ p.coeff 0) h
  rw [satakeEulerPoly_coeff_zero, Polynomial.coeff_zero] at hc
  exact one_ne_zero hc

/-- Degree bound `natDegree (satakeEulerPoly A) ≤ A.card` for arbitrary multisets `A`. -/
theorem satakeEulerPoly_natDegree_le (A : Multiset ℂ) :
    natDegree (satakeEulerPoly A) ≤ A.card := by
  induction A using Multiset.induction_on with
  | empty => simp
  | cons α B ih =>
    rw [satakeEulerPoly_cons, Multiset.card_cons]
    have hsub := Polynomial.natDegree_sub_le (1 : Polynomial ℂ) (Polynomial.C α * Polynomial.X)
    have hCX : natDegree (Polynomial.C α * Polynomial.X) ≤ 1 := by
      have hm := Polynomial.natDegree_C_mul_le α (Polynomial.X : Polynomial ℂ)
      rwa [Polynomial.natDegree_X] at hm
    rw [Polynomial.natDegree_one] at hsub
    have hprod :=
      Polynomial.natDegree_mul_le (p := 1 - Polynomial.C α * Polynomial.X) (q := satakeEulerPoly B)
    omega

/-- Vanishing of coefficients `[X^m] E_A = 0` for `m > A.card`. -/
theorem satakeEulerPoly_coeff_eq_zero_of_gt {A : Multiset ℂ} {m : ℕ} (hm : A.card < m) :
    (satakeEulerPoly A).coeff m = 0 :=
  Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (satakeEulerPoly_natDegree_le A) hm)

private lemma coeff_one_sub_C_mul_X_mul (α : ℂ) (P : Polynomial ℂ) (k : ℕ) :
    ((1 - Polynomial.C α * Polynomial.X) * P).coeff (k + 1) = P.coeff (k + 1) - α * P.coeff k := by
  have hexp :
      (1 - Polynomial.C α * Polynomial.X) * P = P - Polynomial.C α * (P * Polynomial.X) := by ring
  rw [hexp, Polynomial.coeff_sub, Polynomial.coeff_C_mul, Polynomial.coeff_mul_X]

/-- Linear coefficient `[X^1] E_A = -A.sum` of `satakeEulerPoly A`. -/
theorem satakeEulerPoly_coeff_one (A : Multiset ℂ) : (satakeEulerPoly A).coeff 1 = -A.sum := by
  induction A using Multiset.induction_on with
  | empty =>
    rw [satakeEulerPoly_empty, Multiset.sum_zero, neg_zero]
    simp [Polynomial.coeff_one]
  | cons α B ih =>
    rw [satakeEulerPoly_cons, coeff_one_sub_C_mul_X_mul α (satakeEulerPoly B) 0, ih,
      satakeEulerPoly_coeff_zero, Multiset.sum_cons]
    ring

/-- Top coefficient `[X^|A|] E_A = (-1)^|A| * A.prod` of `satakeEulerPoly A`. -/
theorem satakeEulerPoly_coeff_card (A : Multiset ℂ) :
    (satakeEulerPoly A).coeff A.card = (-1 : ℂ) ^ A.card * A.prod := by
  induction A using Multiset.induction_on with
  | empty => simp
  | cons α B ih =>
    rw [satakeEulerPoly_cons, Multiset.card_cons,
      coeff_one_sub_C_mul_X_mul α (satakeEulerPoly B) B.card,
      satakeEulerPoly_coeff_eq_zero_of_gt (Nat.lt_succ_self B.card), ih, Multiset.prod_cons,
      pow_succ]
    ring

/-- When `0 ∉ A`, the reciprocal Euler polynomial `satakeEulerPoly A` has exact degree `A.card`. -/
theorem satakeEulerPoly_natDegree_of_zero_not_mem {A : Multiset ℂ} (hA : (0 : ℂ) ∉ A) :
    natDegree (satakeEulerPoly A) = A.card := by
  apply le_antisymm (satakeEulerPoly_natDegree_le A)
  apply Polynomial.le_natDegree_of_ne_zero
  rw [satakeEulerPoly_coeff_card]
  apply mul_ne_zero (pow_ne_zero _ (by norm_num))
  intro hprod
  exact hA (Multiset.prod_eq_zero_iff.mp hprod)

/-- Exact coefficient reversal `[X^i] χ_A = [X^(|A| - i)] E_A` for all `0 ≤ i ≤ |A|`. -/
theorem satakeCharPoly_coeff_eq_satakeEulerPoly_coeff (A : Multiset ℂ) {i : ℕ} (hi : i ≤ A.card) :
    (satakeCharPoly A).coeff i = (satakeEulerPoly A).coeff (A.card - i) := by
  induction A using Multiset.induction_on generalizing i with
  | empty =>
    have hi0 : i = 0 := Nat.eq_zero_of_le_zero hi
    subst hi0
    simp
  | cons α B ih =>
    rw [Multiset.card_cons] at hi ⊢
    cases i with
    | zero =>
      rw [Nat.sub_zero, satakeCharPoly_coeff_zero, ← Multiset.card_cons α B,
        satakeEulerPoly_coeff_card]
    | succ k =>
      have hk : k ≤ B.card := Nat.le_of_succ_le_succ hi
      rcases eq_or_lt_of_le hk with rfl | hklt
      · rw [Nat.sub_self, ← Multiset.card_cons α B, satakeCharPoly_coeff_card,
          satakeEulerPoly_coeff_zero]
      · have hsub : B.card + 1 - (k + 1) = B.card - (k + 1) + 1 := by omega
        have hexp :
            satakeCharPoly (α ::ₘ B) =
              satakeCharPoly B * Polynomial.X - Polynomial.C α * satakeCharPoly B := by
          rw [satakeCharPoly_cons]
          ring
        rw [hsub, hexp, Polynomial.coeff_sub, Polynomial.coeff_mul_X, Polynomial.coeff_C_mul,
          satakeEulerPoly_cons,
          coeff_one_sub_C_mul_X_mul α (satakeEulerPoly B) (B.card - (k + 1)),
          ih hk, ih (Nat.succ_le_of_lt hklt)]
        have hsub2 : B.card - (k + 1) + 1 = B.card - k := by omega
        rw [hsub2]

/-- Dual reversal formula `[X^j] E_A = [X^(|A| - j)] χ_A` for all `0 ≤ j ≤ |A|`. -/
theorem satakeEulerPoly_coeff_eq_satakeCharPoly_coeff (A : Multiset ℂ) {j : ℕ} (hj : j ≤ A.card) :
    (satakeEulerPoly A).coeff j = (satakeCharPoly A).coeff (A.card - j) := by
  have hsub : A.card - (A.card - j) = j := Nat.sub_sub_self hj
  rw [satakeCharPoly_coeff_eq_satakeEulerPoly_coeff A (Nat.sub_le A.card j), hsub]

/-- Reciprocal evaluation identity `χ_A(x) = x^|A| * E_A(x⁻¹)` for every nonzero `x : ℂ`. -/
theorem satakeCharPoly_eval_eq_pow_mul_satakeEulerPoly_eval_inv (A : Multiset ℂ) {x : ℂ}
    (hx : x ≠ 0) :
    (satakeCharPoly A).eval x = x ^ A.card * (satakeEulerPoly A).eval x⁻¹ := by
  induction A using Multiset.induction_on with
  | empty => simp
  | cons α B ih =>
    rw [satakeCharPoly_cons, satakeEulerPoly_cons, Multiset.card_cons, Polynomial.eval_mul,
      Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, Polynomial.eval_mul,
      Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_X, ih, pow_succ]
    have hlin : x * (1 - α * x⁻¹) = x - α := by
      rw [mul_sub, mul_one, mul_left_comm, mul_inv_cancel₀ hx, mul_one]
    calc
      (x - α) * (x ^ B.card * (satakeEulerPoly B).eval x⁻¹) =
          x ^ B.card * (x * (1 - α * x⁻¹)) * (satakeEulerPoly B).eval x⁻¹ := by
        rw [hlin]
        ring
      _ = x ^ B.card * x * ((1 - α * x⁻¹) * (satakeEulerPoly B).eval x⁻¹) := by ring

/-! ### 3. Formal Logarithmic Derivative, Newton–Girard Identities, and Equal-Rank Rigidity -/

/-- Formal logarithmic-derivative power series `S_A(X) = ∑_{k ≥ 1} p_k(A) X^k`
in `PowerSeries ℂ`. -/
noncomputable def satakeLogDerivSeries (A : Multiset ℂ) : PowerSeries ℂ :=
  PowerSeries.mk fun k ↦ if k = 0 then 0 else multisetPowerSum A k

/-- Definitional unfolding of `satakeLogDerivSeries`. -/
theorem satakeLogDerivSeries_def (A : Multiset ℂ) :
    satakeLogDerivSeries A = PowerSeries.mk fun k ↦ if k = 0 then 0 else multisetPowerSum A k := rfl

@[scoped simp] theorem constantCoeff_satakeLogDerivSeries (A : Multiset ℂ) :
    PowerSeries.constantCoeff (satakeLogDerivSeries A) = 0 := by simp [satakeLogDerivSeries]

/-- Constant-degree coefficient `coeff 0 S_A = 0`. -/
theorem coeff_satakeLogDerivSeries_zero (A : Multiset ℂ) :
    PowerSeries.coeff 0 (satakeLogDerivSeries A) = 0 := by simp [satakeLogDerivSeries]

@[scoped simp] theorem coeff_satakeLogDerivSeries_of_pos (A : Multiset ℂ) {k : ℕ} (hk : 1 ≤ k) :
    PowerSeries.coeff k (satakeLogDerivSeries A) = multisetPowerSum A k := by
  have hk0 : k ≠ 0 := by omega
  simp [satakeLogDerivSeries, hk0]

@[scoped simp] theorem satakeLogDerivSeries_empty : satakeLogDerivSeries 0 = 0 := by
  ext k
  by_cases hk : k = 0
  · subst hk
    simp
  · have hpos : 1 ≤ k := Nat.pos_of_ne_zero hk
    simp [hpos]

/-- Isobaric additivity of the formal logarithmic-derivative series: `S_{A + B} = S_A + S_B`. -/
@[scoped simp] theorem satakeLogDerivSeries_add (A B : Multiset ℂ) :
    satakeLogDerivSeries (A + B) = satakeLogDerivSeries A + satakeLogDerivSeries B := by
  ext k
  by_cases hk : k = 0
  · subst hk
    simp
  · have hpos : 1 ≤ k := Nat.pos_of_ne_zero hk
    simp [hpos]

private lemma one_sub_C_mul_X_mul_logDeriv_singleton (α : ℂ) :
    ((1 - Polynomial.C α * Polynomial.X : Polynomial ℂ) : PowerSeries ℂ) *
        satakeLogDerivSeries {α} =
      PowerSeries.C α * PowerSeries.X := by
  have hcoe :
      ((1 - Polynomial.C α * Polynomial.X : Polynomial ℂ) : PowerSeries ℂ) =
        1 - PowerSeries.C α * PowerSeries.X := by simp
  rw [hcoe]
  ext n
  cases n with
  | zero => simp
  | succ m =>
    rw [sub_mul, one_mul, map_sub, mul_assoc, PowerSeries.coeff_C_mul,
      PowerSeries.coeff_succ_X_mul]
    cases m with
    | zero => simp
    | succ d =>
      have h1 : 1 ≤ d + 1 := by omega
      have h2 : 1 ≤ d + 2 := by omega
      rw [coeff_satakeLogDerivSeries_of_pos {α} h2, coeff_satakeLogDerivSeries_of_pos {α} h1,
        multisetPowerSum_singleton, multisetPowerSum_singleton, pow_succ']
      have hX : PowerSeries.coeff (d + 2) (PowerSeries.C α * PowerSeries.X) = 0 := by
        rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_X, ite_eq_right_iff.mpr (by omega),
          mul_zero]
      rw [hX, sub_self]

/-- Formal logarithmic-derivative identity `-X * E_A'(X) = E_A(X) * S_A(X)` in `PowerSeries ℂ`. -/
theorem neg_X_mul_derivative_satakeEulerPoly (A : Multiset ℂ) :
    -(PowerSeries.X * PowerSeries.derivative (satakeEulerPoly A : PowerSeries ℂ)) =
      (satakeEulerPoly A : PowerSeries ℂ) * satakeLogDerivSeries A := by
  induction A using Multiset.induction_on with
  | empty => simp
  | cons α B ih =>
    have hcons : α ::ₘ B = ({α} : Multiset ℂ) + B := (Multiset.singleton_add α B).symm
    rw [hcons, satakeEulerPoly_add, satakeLogDerivSeries_add, Polynomial.coe_mul]
    have hsingle :
        -(PowerSeries.X * PowerSeries.derivative (satakeEulerPoly {α} : PowerSeries ℂ)) =
          (satakeEulerPoly {α} : PowerSeries ℂ) * satakeLogDerivSeries {α} := by
      rw [satakeEulerPoly_singleton, one_sub_C_mul_X_mul_logDeriv_singleton]
      have hderiv :
          PowerSeries.derivative
              ((1 - Polynomial.C α * Polynomial.X : Polynomial ℂ) : PowerSeries ℂ) =
            -PowerSeries.C α := by
        rw [PowerSeries.derivative_coe]
        simp
      rw [hderiv]
      ring
    have hleib :
        PowerSeries.derivative
            ((satakeEulerPoly {α} : PowerSeries ℂ) * (satakeEulerPoly B : PowerSeries ℂ)) =
          (satakeEulerPoly {α} : PowerSeries ℂ) *
              PowerSeries.derivative (satakeEulerPoly B : PowerSeries ℂ) +
            (satakeEulerPoly B : PowerSeries ℂ) *
              PowerSeries.derivative (satakeEulerPoly {α} : PowerSeries ℂ) := by
      have hl :=
        (PowerSeries.derivative : Derivation ℂ (PowerSeries ℂ) (PowerSeries ℂ)).leibniz
          (satakeEulerPoly {α} : PowerSeries ℂ) (satakeEulerPoly B : PowerSeries ℂ)
      rw [hl]
      simp [smul_eq_mul, add_comm]
    calc
      -(PowerSeries.X *
            PowerSeries.derivative
              ((satakeEulerPoly {α} : PowerSeries ℂ) * (satakeEulerPoly B : PowerSeries ℂ))) =
          (satakeEulerPoly {α} : PowerSeries ℂ) *
              (-(PowerSeries.X * PowerSeries.derivative (satakeEulerPoly B : PowerSeries ℂ))) +
            (satakeEulerPoly B : PowerSeries ℂ) *
              (-(PowerSeries.X *
                PowerSeries.derivative (satakeEulerPoly {α} : PowerSeries ℂ))) := by
        rw [hleib]
        ring
      _ = (satakeEulerPoly {α} : PowerSeries ℂ) *
              ((satakeEulerPoly B : PowerSeries ℂ) * satakeLogDerivSeries B) +
            (satakeEulerPoly B : PowerSeries ℂ) *
              ((satakeEulerPoly {α} : PowerSeries ℂ) * satakeLogDerivSeries {α}) := by
        rw [ih, hsingle]
      _ = (satakeEulerPoly {α} : PowerSeries ℂ) * (satakeEulerPoly B : PowerSeries ℂ) *
            (satakeLogDerivSeries {α} + satakeLogDerivSeries B) := by ring

/-- Newton–Girard identity for `satakeEulerPoly A`: for every `m ≥ 1`,
`m * [X^m] E_A + ∑_{j = 0}^{m - 1} ([X^j] E_A) * p_{m - j}(A) = 0`. -/
theorem newton_girard_satakeEulerPoly (A : Multiset ℂ) {m : ℕ} (hm : 1 ≤ m) :
    (m : ℂ) * (satakeEulerPoly A).coeff m +
        ∑ j ∈ Finset.range m, (satakeEulerPoly A).coeff j * multisetPowerSum A (m - j) = 0 := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' hm
  have hid := congrArg (PowerSeries.coeff (d + 1)) (neg_X_mul_derivative_satakeEulerPoly A)
  rw [map_neg, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_derivative,
    Polynomial.coeff_coe] at hid
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    Finset.sum_range_succ] at hid
  simp only [Nat.sub_self, coeff_satakeLogDerivSeries_zero, mul_zero, add_zero,
    Polynomial.coeff_coe] at hid
  have hsum :
      ∑ j ∈ Finset.range (d + 1),
          (satakeEulerPoly A).coeff j * PowerSeries.coeff (d + 1 - j) (satakeLogDerivSeries A) =
        ∑ j ∈ Finset.range (d + 1),
          (satakeEulerPoly A).coeff j * multisetPowerSum A (d + 1 - j) := by
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [Finset.mem_range] at hj
    rw [coeff_satakeLogDerivSeries_of_pos A (by omega)]
  rw [hsum] at hid
  push_cast
  linear_combination -hid

/-- Solved Newton–Girard recurrence expressing `[X^m] E_A` (`m ≥ 1`) in terms of lower
coefficients `[X^0] E_A, ..., [X^(m - 1)] E_A` and power sums `p_1(A), ..., p_m(A)`. -/
theorem satakeEulerPoly_coeff_eq_neg_inv_mul_sum (A : Multiset ℂ) {m : ℕ} (hm : 1 ≤ m) :
    (satakeEulerPoly A).coeff m =
      -(m : ℂ)⁻¹ *
        ∑ j ∈ Finset.range m, (satakeEulerPoly A).coeff j * multisetPowerSum A (m - j) := by
  have hm0 : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hng := newton_girard_satakeEulerPoly A hm
  apply mul_left_cancel₀ hm0
  calc
    (m : ℂ) * (satakeEulerPoly A).coeff m =
        -∑ j ∈ Finset.range m, (satakeEulerPoly A).coeff j * multisetPowerSum A (m - j) := by
      linear_combination hng
    _ = (m : ℂ) *
          (-(m : ℂ)⁻¹ *
            ∑ j ∈ Finset.range m, (satakeEulerPoly A).coeff j * multisetPowerSum A (m - j)) := by
      rw [← mul_assoc, mul_neg, mul_inv_cancel₀ hm0, neg_one_mul]

/-- Reflected Newton–Girard recurrence for coefficients of `satakeCharPoly A` (`1 ≤ m ≤ A.card`). -/
theorem newton_girard_satakeCharPoly (A : Multiset ℂ) {m : ℕ} (hm₁ : 1 ≤ m) (hm₂ : m ≤ A.card) :
    (satakeCharPoly A).coeff (A.card - m) =
      -(m : ℂ)⁻¹ *
        ∑ j ∈ Finset.range m,
          (satakeCharPoly A).coeff (A.card - j) * multisetPowerSum A (m - j) := by
  rw [satakeCharPoly_coeff_eq_satakeEulerPoly_coeff A (Nat.sub_le A.card m),
    Nat.sub_sub_self hm₂, satakeEulerPoly_coeff_eq_neg_inv_mul_sum A hm₁]
  congr 1
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [Finset.mem_range] at hj
  have hjm : j ≤ A.card := by omega
  rw [satakeCharPoly_coeff_eq_satakeEulerPoly_coeff A (Nat.sub_le A.card j),
    Nat.sub_sub_self hjm]

/-- Cayley–Hamilton–Newton linear recurrence for higher power sums `p_m(A)` when `m > A.card`. -/
theorem multisetPowerSum_eq_neg_sum_of_card_lt (A : Multiset ℂ) {m : ℕ} (hm : A.card < m) :
    multisetPowerSum A m =
      -∑ j ∈ Finset.Icc 1 A.card, (satakeEulerPoly A).coeff j * multisetPowerSum A (m - j) := by
  have hm1 : 1 ≤ m := by omega
  have hng := newton_girard_satakeEulerPoly A hm1
  rw [satakeEulerPoly_coeff_eq_zero_of_gt hm, mul_zero, zero_add] at hng
  have hsplit : Finset.range m = insert (0 : ℕ) (Finset.Icc 1 (m - 1)) := by
    ext j
    simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
    omega
  have hzero_not_mem : (0 : ℕ) ∉ Finset.Icc 1 (m - 1) := by simp
  rw [hsplit,
    Finset.sum_insert
      (f := fun j ↦ (satakeEulerPoly A).coeff j * multisetPowerSum A (m - j)) hzero_not_mem,
    satakeEulerPoly_coeff_zero, one_mul, Nat.sub_zero] at hng
  have htrim :
      ∑ j ∈ Finset.Icc 1 (m - 1), (satakeEulerPoly A).coeff j * multisetPowerSum A (m - j) =
        ∑ j ∈ Finset.Icc 1 A.card, (satakeEulerPoly A).coeff j * multisetPowerSum A (m - j) := by
    symm
    refine Finset.sum_subset (fun j hj ↦ ?_) (fun j hj hnot ↦ ?_)
    · simp only [Finset.mem_Icc] at hj ⊢
      omega
    · simp only [Finset.mem_Icc] at hj hnot
      have hjgt : A.card < j := by omega
      rw [satakeEulerPoly_coeff_eq_zero_of_gt hjgt, zero_mul]
  rw [htrim] at hng
  linear_combination hng

/-- Equal-rank Euler-polynomial rigidity: if `A.card = B.card` and `p_k(A) = p_k(B)` for all
`1 ≤ k ≤ A.card`, then `satakeEulerPoly A = satakeEulerPoly B`. -/
theorem satakeEulerPoly_eq_of_card_eq_of_powerSum_eq {A B : Multiset ℂ} (hcard : A.card = B.card)
    (hpow : ∀ k : ℕ, 1 ≤ k → k ≤ A.card → multisetPowerSum A k = multisetPowerSum B k) :
    satakeEulerPoly A = satakeEulerPoly B := by
  have hle : ∀ m : ℕ, m ≤ A.card → (satakeEulerPoly A).coeff m = (satakeEulerPoly B).coeff m := by
    intro m
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      intro hm
      cases m with
      | zero => rw [satakeEulerPoly_coeff_zero, satakeEulerPoly_coeff_zero]
      | succ d =>
        have hpos : 1 ≤ d + 1 := Nat.succ_pos d
        rw [satakeEulerPoly_coeff_eq_neg_inv_mul_sum A hpos,
          satakeEulerPoly_coeff_eq_neg_inv_mul_sum B hpos]
        congr 1
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        rw [Finset.mem_range] at hj
        rw [ih j hj (by omega), hpow (d + 1 - j) (by omega) (by omega)]
  ext m
  by_cases hm : m ≤ A.card
  · exact hle m hm
  · have hgtA : A.card < m := Nat.lt_of_not_ge hm
    have hgtB : B.card < m := by omega
    rw [satakeEulerPoly_coeff_eq_zero_of_gt hgtA, satakeEulerPoly_coeff_eq_zero_of_gt hgtB]

/-- Equal-rank characteristic-polynomial rigidity: if `A.card = B.card` and `p_k(A) = p_k(B)` for
all `1 ≤ k ≤ A.card`, then `satakeCharPoly A = satakeCharPoly B`. -/
theorem satakeCharPoly_eq_of_card_eq_of_powerSum_eq {A B : Multiset ℂ} (hcard : A.card = B.card)
    (hpow : ∀ k : ℕ, 1 ≤ k → k ≤ A.card → multisetPowerSum A k = multisetPowerSum B k) :
    satakeCharPoly A = satakeCharPoly B := by
  have heuler := satakeEulerPoly_eq_of_card_eq_of_powerSum_eq hcard hpow
  ext i
  by_cases hi : i ≤ A.card
  · have hiB : i ≤ B.card := hcard ▸ hi
    rw [satakeCharPoly_coeff_eq_satakeEulerPoly_coeff A hi,
      satakeCharPoly_coeff_eq_satakeEulerPoly_coeff B hiB, heuler, hcard]
  · have hgtA : A.card < i := Nat.lt_of_not_ge hi
    have hgtB : B.card < i := by omega
    rw [satakeCharPoly_coeff_eq_zero_of_gt hgtA, satakeCharPoly_coeff_eq_zero_of_gt hgtB]

/-- Equal-rank Satake multiset rigidity: two complex multisets of equal cardinality `n` with the
same power sums `p_1, ..., p_n` are identical (`A = B`). -/
theorem eq_of_card_eq_of_multisetPowerSum_eq {A B : Multiset ℂ} (hcard : A.card = B.card)
    (hpow : ∀ k : ℕ, 1 ≤ k → k ≤ A.card → multisetPowerSum A k = multisetPowerSum B k) :
    A = B :=
  satakeCharPoly_inj.mp (satakeCharPoly_eq_of_card_eq_of_powerSum_eq hcard hpow)

/-- Necessary and sufficient equal-rank characterization `A = B` via `A.card = B.card` and the
first `A.card` power sums. -/
theorem eq_iff_card_eq_and_multisetPowerSum_eq {A B : Multiset ℂ} :
    A = B ↔
      A.card = B.card ∧
        ∀ k : ℕ, 1 ≤ k → k ≤ A.card → multisetPowerSum A k = multisetPowerSum B k := by
  constructor
  · rintro rfl
    exact ⟨rfl, fun _ _ _ ↦ rfl⟩
  · rintro ⟨hcard, hpow⟩
    exact eq_of_card_eq_of_multisetPowerSum_eq hcard hpow

/-- Including `k = 0` (`p_0(A) = A.card`) removes any external cardinality hypothesis even when `0`
belongs to `A` or `B`. -/
theorem eq_of_multisetPowerSum_eq_le_max {A B : Multiset ℂ}
    (hpow : ∀ k : ℕ, k ≤ max A.card B.card → multisetPowerSum A k = multisetPowerSum B k) :
    A = B := by
  have h0 := hpow 0 (Nat.zero_le _)
  rw [multisetPowerSum_zero, multisetPowerSum_zero] at h0
  have hcard : A.card = B.card := Nat.cast_injective h0
  exact eq_of_card_eq_of_multisetPowerSum_eq hcard fun k _ hk₂ ↦
    hpow k (le_trans hk₂ (le_max_left A.card B.card))

/-! ### 4. Zero-Padding Invariance, Cross-Rank Nonzero Rigidity, and Euler Injectivity -/

/-- Vanishing of positive-degree power sums on `Multiset.replicate r 0`. -/
theorem multisetPowerSum_replicate_zero (r : ℕ) {k : ℕ} (hk : 1 ≤ k) :
    multisetPowerSum (Multiset.replicate r (0 : ℂ)) k = 0 := by
  have hk0 : k ≠ 0 := by omega
  rw [multisetPowerSum_replicate, zero_pow hk0, mul_zero]

/-- Zero-padding invariance of positive-degree Satake power sums (`k ≥ 1`). -/
theorem multisetPowerSum_add_replicate_zero (A : Multiset ℂ) (r : ℕ) {k : ℕ} (hk : 1 ≤ k) :
    multisetPowerSum (A + Multiset.replicate r 0) k = multisetPowerSum A k := by
  rw [multisetPowerSum_add, multisetPowerSum_replicate_zero r hk, add_zero]

/-- Triviality of `satakeEulerPoly` on `Multiset.replicate r 0`. -/
@[scoped simp] theorem satakeEulerPoly_replicate_zero (r : ℕ) :
    satakeEulerPoly (Multiset.replicate r 0) = 1 := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Multiset.replicate_succ, satakeEulerPoly_cons, ih]
    simp

/-- Zero-padding invariance of the reciprocal local Euler polynomial `satakeEulerPoly`. -/
@[scoped simp] theorem satakeEulerPoly_add_replicate_zero (A : Multiset ℂ) (r : ℕ) :
    satakeEulerPoly (A + Multiset.replicate r 0) = satakeEulerPoly A := by
  rw [satakeEulerPoly_add, satakeEulerPoly_replicate_zero, mul_one]

/-- Characteristic polynomial of `Multiset.replicate r 0` equals `X^r`. -/
@[scoped simp] theorem satakeCharPoly_replicate_zero (r : ℕ) :
    satakeCharPoly (Multiset.replicate r 0) = Polynomial.X ^ r := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Multiset.replicate_succ, satakeCharPoly_cons, ih, map_zero, sub_zero, pow_succ']

/-- Characteristic polynomial under zero-padding multiplies by `X^r`. -/
theorem satakeCharPoly_add_replicate_zero (A : Multiset ℂ) (r : ℕ) :
    satakeCharPoly (A + Multiset.replicate r 0) = satakeCharPoly A * Polynomial.X ^ r := by
  rw [satakeCharPoly_add, satakeCharPoly_replicate_zero]

/-- Zero-padding invariance of the formal logarithmic-derivative power series. -/
@[scoped simp] theorem satakeLogDerivSeries_add_replicate_zero (A : Multiset ℂ) (r : ℕ) :
    satakeLogDerivSeries (A + Multiset.replicate r 0) = satakeLogDerivSeries A := by
  ext k
  by_cases hk : k = 0
  · subst hk
    simp
  · have hpos : 1 ≤ k := Nat.pos_of_ne_zero hk
    rw [coeff_satakeLogDerivSeries_of_pos _ hpos, coeff_satakeLogDerivSeries_of_pos _ hpos,
      multisetPowerSum_add_replicate_zero A r hpos]

/-- Cross-rank nonzero Satake multiset rigidity: if `0 ∉ A` and `0 ∉ B` (with no hypothesis
relating `A.card` and `B.card`), and `p_k(A) = p_k(B)` for all `1 ≤ k ≤ max A.card B.card`,
then `A = B` and `A.card = B.card`. -/
theorem eq_and_card_eq_of_zero_not_mem_of_multisetPowerSum_eq_max {A B : Multiset ℂ}
    (hA : (0 : ℂ) ∉ A) (hB : (0 : ℂ) ∉ B)
    (hpow :
      ∀ k : ℕ, 1 ≤ k → k ≤ max A.card B.card → multisetPowerSum A k = multisetPowerSum B k) :
    A = B ∧ A.card = B.card := by
  classical
  set N := max A.card B.card
  set A' := A + Multiset.replicate (N - A.card) (0 : ℂ)
  set B' := B + Multiset.replicate (N - B.card) (0 : ℂ)
  have hcardA' : A'.card = N := by
    rw [Multiset.card_add, Multiset.card_replicate]
    have hle : A.card ≤ N := le_max_left A.card B.card
    omega
  have hcardB' : B'.card = N := by
    rw [Multiset.card_add, Multiset.card_replicate]
    have hle : B.card ≤ N := le_max_right A.card B.card
    omega
  have hcard' : A'.card = B'.card := hcardA'.trans hcardB'.symm
  have hpow' : ∀ k : ℕ, 1 ≤ k → k ≤ A'.card → multisetPowerSum A' k = multisetPowerSum B' k := by
    intro k hk₁ hk₂
    rw [hcardA'] at hk₂
    rw [multisetPowerSum_add_replicate_zero A (N - A.card) hk₁,
      multisetPowerSum_add_replicate_zero B (N - B.card) hk₁]
    exact hpow k hk₁ hk₂
  have heq' : A' = B' := eq_of_card_eq_of_multisetPowerSum_eq hcard' hpow'
  have hAB : A = B := by
    refine Multiset.ext.mpr fun z ↦ ?_
    by_cases hz : z = 0
    · subst hz
      rw [Multiset.count_eq_zero.mpr hA, Multiset.count_eq_zero.mpr hB]
    · have hc := congrArg (Multiset.count z) heq'
      have hzA : Multiset.count z (Multiset.replicate (N - A.card) (0 : ℂ)) = 0 := by
        rw [Multiset.count_replicate, ite_eq_right_iff.mpr fun h ↦ absurd h.symm hz]
      have hzB : Multiset.count z (Multiset.replicate (N - B.card) (0 : ℂ)) = 0 := by
        rw [Multiset.count_replicate, ite_eq_right_iff.mpr fun h ↦ absurd h.symm hz]
      dsimp only [A', B'] at hc
      rwa [Multiset.count_add, Multiset.count_add, hzA, hzB, add_zero, add_zero] at hc
  exact ⟨hAB, congrArg Multiset.card hAB⟩

/-- Equality projection of cross-rank nonzero Satake multiset rigidity. -/
theorem eq_of_zero_not_mem_of_multisetPowerSum_eq_max {A B : Multiset ℂ} (hA : (0 : ℂ) ∉ A)
    (hB : (0 : ℂ) ∉ B)
    (hpow :
      ∀ k : ℕ, 1 ≤ k → k ≤ max A.card B.card → multisetPowerSum A k = multisetPowerSum B k) :
    A = B :=
  (eq_and_card_eq_of_zero_not_mem_of_multisetPowerSum_eq_max hA hB hpow).1

/-- Rank-equality projection of cross-rank nonzero Satake multiset rigidity. -/
theorem card_eq_of_zero_not_mem_of_multisetPowerSum_eq_max {A B : Multiset ℂ} (hA : (0 : ℂ) ∉ A)
    (hB : (0 : ℂ) ∉ B)
    (hpow :
      ∀ k : ℕ, 1 ≤ k → k ≤ max A.card B.card → multisetPowerSum A k = multisetPowerSum B k) :
    A.card = B.card :=
  (eq_and_card_eq_of_zero_not_mem_of_multisetPowerSum_eq_max hA hB hpow).2

/-- Cross-rank nonzero Satake multiset rigidity from agreement of all positive power sums
`k ≥ 1`. -/
theorem eq_and_card_eq_of_zero_not_mem_of_forall_multisetPowerSum_eq {A B : Multiset ℂ}
    (hA : (0 : ℂ) ∉ A) (hB : (0 : ℂ) ∉ B)
    (hpow : ∀ k : ℕ, 1 ≤ k → multisetPowerSum A k = multisetPowerSum B k) :
    A = B ∧ A.card = B.card :=
  eq_and_card_eq_of_zero_not_mem_of_multisetPowerSum_eq_max hA hB fun k hk _ ↦ hpow k hk

/-- Necessary and sufficient characterization of equality of nonzero Satake multisets by their
positive-degree power sums. -/
theorem eq_iff_forall_multisetPowerSum_eq_of_zero_not_mem {A B : Multiset ℂ} (hA : (0 : ℂ) ∉ A)
    (hB : (0 : ℂ) ∉ B) :
    A = B ↔ ∀ k : ℕ, 1 ≤ k → multisetPowerSum A k = multisetPowerSum B k := by
  constructor
  · rintro rfl _ _
    rfl
  · intro hpow
    exact (eq_and_card_eq_of_zero_not_mem_of_forall_multisetPowerSum_eq hA hB hpow).1

/-- Nonzero support submultiset `{α ∈ A | α ≠ 0}` of an arbitrary complex multiset `A`. -/
noncomputable def satakeNonzeroSupport (A : Multiset ℂ) : Multiset ℂ :=
  @Multiset.filter ℂ (fun z ↦ z ≠ 0) (Classical.decPred _) A

/-- Membership characterization for `satakeNonzeroSupport`. -/
theorem mem_satakeNonzeroSupport_iff {A : Multiset ℂ} {z : ℂ} :
    z ∈ satakeNonzeroSupport A ↔ z ∈ A ∧ z ≠ 0 := by
  unfold satakeNonzeroSupport
  exact @Multiset.mem_filter ℂ (fun w ↦ w ≠ 0) (Classical.decPred _) z A

/-- `0` never belongs to `satakeNonzeroSupport A`. -/
theorem zero_not_mem_satakeNonzeroSupport (A : Multiset ℂ) :
    (0 : ℂ) ∉ satakeNonzeroSupport A := by
  rw [mem_satakeNonzeroSupport_iff]
  rintro ⟨_, hne⟩
  exact hne rfl

/-- Decomposition of any multiset `A` into `satakeNonzeroSupport A` plus `0`-padding. -/
theorem exists_eq_satakeNonzeroSupport_add_replicate_zero (A : Multiset ℂ) :
    ∃ r : ℕ, A = satakeNonzeroSupport A + Multiset.replicate r 0 := by
  classical
  refine ⟨Multiset.count (0 : ℂ) A, Multiset.ext.mpr fun z ↦ ?_⟩
  rw [Multiset.count_add, satakeNonzeroSupport]
  have hflt :
      @Multiset.filter ℂ (fun w ↦ w ≠ 0) (Classical.decPred _) A =
        Multiset.filter (fun w : ℂ ↦ w ≠ 0) A := by congr
  rw [hflt]
  by_cases hz : z = 0
  · subst hz
    rw [Multiset.count_filter_of_neg (p := fun w : ℂ ↦ w ≠ 0) (by simp), zero_add,
      Multiset.count_replicate_self]
  · rw [Multiset.count_filter_of_pos (p := fun w : ℂ ↦ w ≠ 0) hz, Multiset.count_replicate,
      ite_eq_right_iff.mpr fun h ↦ absurd h.symm hz, add_zero]

/-- For arbitrary multisets `A, B` (possibly containing `0`), matching power sums for
`1 ≤ k ≤ max A.card B.card` forces equality of their nonzero supports. -/
theorem satakeNonzeroSupport_eq_of_multisetPowerSum_eq_max {A B : Multiset ℂ}
    (hpow :
      ∀ k : ℕ, 1 ≤ k → k ≤ max A.card B.card → multisetPowerSum A k = multisetPowerSum B k) :
    satakeNonzeroSupport A = satakeNonzeroSupport B := by
  obtain ⟨rA, hdecompA⟩ := exists_eq_satakeNonzeroSupport_add_replicate_zero A
  obtain ⟨rB, hdecompB⟩ := exists_eq_satakeNonzeroSupport_add_replicate_zero B
  have hleA : (satakeNonzeroSupport A).card ≤ A.card := by
    have hc := congrArg Multiset.card hdecompA
    rw [Multiset.card_add] at hc
    omega
  have hleB : (satakeNonzeroSupport B).card ≤ B.card := by
    have hc := congrArg Multiset.card hdecompB
    rw [Multiset.card_add] at hc
    omega
  apply eq_of_zero_not_mem_of_multisetPowerSum_eq_max (zero_not_mem_satakeNonzeroSupport A)
    (zero_not_mem_satakeNonzeroSupport B)
  intro k hk₁ hk₂
  have hpA : multisetPowerSum A k = multisetPowerSum (satakeNonzeroSupport A) k := by
    conv_lhs => rw [hdecompA]
    exact multisetPowerSum_add_replicate_zero (satakeNonzeroSupport A) rA hk₁
  have hpB : multisetPowerSum B k = multisetPowerSum (satakeNonzeroSupport B) k := by
    conv_lhs => rw [hdecompB]
    exact multisetPowerSum_add_replicate_zero (satakeNonzeroSupport B) rB hk₁
  rw [← hpA, ← hpB]
  exact hpow k hk₁ (le_trans hk₂ (max_le_max hleA hleB))

/-- Polynomial injectivity of `satakeEulerPoly` on nonzero Satake multisets. -/
theorem satakeEulerPoly_eq_iff_of_zero_not_mem {A B : Multiset ℂ} (hA : (0 : ℂ) ∉ A)
    (hB : (0 : ℂ) ∉ B) : satakeEulerPoly A = satakeEulerPoly B ↔ A = B := by
  constructor
  · intro heuler
    have hcard : A.card = B.card := by
      rw [← satakeEulerPoly_natDegree_of_zero_not_mem hA,
        ← satakeEulerPoly_natDegree_of_zero_not_mem hB, heuler]
    apply satakeCharPoly_inj.mp
    ext i
    by_cases hi : i ≤ A.card
    · have hiB : i ≤ B.card := hcard ▸ hi
      rw [satakeCharPoly_coeff_eq_satakeEulerPoly_coeff A hi,
        satakeCharPoly_coeff_eq_satakeEulerPoly_coeff B hiB, heuler, hcard]
    · have hgtA : A.card < i := Nat.lt_of_not_ge hi
      have hgtB : B.card < i := by omega
      rw [satakeCharPoly_coeff_eq_zero_of_gt hgtA, satakeCharPoly_coeff_eq_zero_of_gt hgtB]
  · rintro rfl
    rfl

private lemma finite_setOf_mem_multiset (M : Multiset ℂ) : {x : ℂ | x ∈ M}.Finite := by
  induction M using Multiset.induction_on with
  | empty => simp
  | cons a N ih =>
    have heq : {x : ℂ | x ∈ a ::ₘ N} = insert a {x : ℂ | x ∈ N} := by
      ext x
      simp
    rw [heq]
    exact ih.insert a

private lemma polynomial_eq_of_eval_eq_on_infinite {P Q : Polynomial ℂ} {U : Set ℂ}
    (hU : U.Infinite) (heval : ∀ x ∈ U, P.eval x = Q.eval x) : P = Q := by
  by_contra hne
  have hdiff : P - Q ≠ 0 := sub_ne_zero.mpr hne
  have hsub : U ⊆ {x : ℂ | x ∈ (P - Q).roots} := by
    intro x hx
    change x ∈ (P - Q).roots
    rw [Polynomial.mem_roots hdiff, Polynomial.IsRoot.def, Polynomial.eval_sub, heval x hx,
      sub_self]
  exact hU ((finite_setOf_mem_multiset (P - Q).roots).subset hsub)

/-- Cross-rank Satake rigidity from agreement of `satakeEulerPoly` evaluations along any infinite
subset `U ⊆ ℂ`. -/
theorem eq_of_zero_not_mem_of_satakeEulerPoly_eval_eq_on_infinite {A B : Multiset ℂ} {U : Set ℂ}
    (hA : (0 : ℂ) ∉ A) (hB : (0 : ℂ) ∉ B) (hU : U.Infinite)
    (heval : ∀ x ∈ U, (satakeEulerPoly A).eval x = (satakeEulerPoly B).eval x) : A = B :=
  (satakeEulerPoly_eq_iff_of_zero_not_mem hA hB).mp
    (polynomial_eq_of_eval_eq_on_infinite hU heval)

/-- Cross-rank Satake rigidity from agreement of local Euler factors `E_A(x)⁻¹ = E_B(x)⁻¹` along
any infinite subset `U ⊆ ℂ`. -/
theorem eq_of_zero_not_mem_of_inv_satakeEulerPoly_eval_eq_on_infinite {A B : Multiset ℂ}
    {U : Set ℂ} (hA : (0 : ℂ) ∉ A) (hB : (0 : ℂ) ∉ B) (hU : U.Infinite)
    (hinv : ∀ x ∈ U, ((satakeEulerPoly A).eval x)⁻¹ = ((satakeEulerPoly B).eval x)⁻¹) : A = B :=
  eq_of_zero_not_mem_of_satakeEulerPoly_eval_eq_on_infinite hA hB hU fun x hx ↦
    inv_inj.mp (hinv x hx)

/-- Pointwise evaluation injectivity of `satakeEulerPoly` on nonzero Satake multisets:
`(∀ X : ℂ, (satakeEulerPoly A).eval X = (satakeEulerPoly B).eval X) ↔ A = B`. -/
theorem satakeEulerPoly_inj_of_zero_not_mem {A B : Multiset ℂ} (hA : (0 : ℂ) ∉ A)
    (hB : (0 : ℂ) ∉ B) :
    (∀ X : ℂ, (satakeEulerPoly A).eval X = (satakeEulerPoly B).eval X) ↔ A = B := by
  constructor
  · intro heval
    exact eq_of_zero_not_mem_of_satakeEulerPoly_eval_eq_on_infinite hA hB Set.infinite_univ
      fun x _ ↦ heval x
  · rintro rfl _
    rfl

/-- Injectivity of the formal logarithmic-derivative series `satakeLogDerivSeries` on nonzero
Satake multisets. -/
theorem satakeLogDerivSeries_inj_of_zero_not_mem {A B : Multiset ℂ} (hA : (0 : ℂ) ∉ A)
    (hB : (0 : ℂ) ∉ B) : satakeLogDerivSeries A = satakeLogDerivSeries B ↔ A = B := by
  constructor
  · intro hser
    apply (eq_iff_forall_multisetPowerSum_eq_of_zero_not_mem hA hB).mpr
    intro k hk
    have hc := congrArg (PowerSeries.coeff k) hser
    rwa [coeff_satakeLogDerivSeries_of_pos A hk, coeff_satakeLogDerivSeries_of_pos B hk] at hc
  · rintro rfl
    rfl

/-! ### 5. Concrete Tempered Satake Multisets and Sharpness Counterexamples -/

/-- Rank-`2` real sign-pair Satake multiset `{1, -1}`. -/
noncomputable def signPairSatake : Multiset ℂ := (1 : ℂ) ::ₘ {-1}

/-- Rank-`2` imaginary unitary-pair Satake multiset `{i, -i}`. -/
noncomputable def imagPairSatake : Multiset ℂ := Complex.I ::ₘ {-Complex.I}

/-- Primitive complex cube root of unity `ω = (-1 + i * √3) / 2`. -/
noncomputable def cubeRootUnity : ℂ := (-1 + Complex.I * (Real.sqrt 3 : ℂ)) / 2

/-- Rank-`3` cyclic cubic-roots Satake multiset `{1, ω, ω²}`. -/
noncomputable def cubicRootsSatake : Multiset ℂ :=
  (1 : ℂ) ::ₘ cubeRootUnity ::ₘ {cubeRootUnity ^ 2}

/-- Rank-`2` zero-containing Satake multiset `{1, 0}` for zero-padding sharpness. -/
noncomputable def unitZeroSatake : Multiset ℂ := (1 : ℂ) ::ₘ {0}

/-- Rank-`1` singleton Satake multiset `{1}`. -/
noncomputable def unitSingletonSatake : Multiset ℂ := {(1 : ℂ)}

@[scoped simp] theorem card_signPairSatake : signPairSatake.card = 2 := by simp [signPairSatake]

/-- Non-vanishing `0 ∉ {1, -1}`. -/
theorem zero_not_mem_signPairSatake : (0 : ℂ) ∉ signPairSatake := by simp [signPairSatake]

/-- Every element of `signPairSatake` has unit complex modulus. -/
theorem norm_eq_one_of_mem_signPairSatake {z : ℂ} (hz : z ∈ signPairSatake) : ‖z‖ = 1 := by
  simp only [signPairSatake, Multiset.mem_cons, Multiset.mem_singleton] at hz
  rcases hz with rfl | rfl
  · simp
  · simp

/-- Characteristic polynomial `χ_{{1, -1}}(X) = X² - 1`. -/
theorem satakeCharPoly_signPairSatake : satakeCharPoly signPairSatake = Polynomial.X ^ 2 - 1 := by
  rw [signPairSatake, satakeCharPoly_cons, satakeCharPoly_singleton, map_one, map_neg, map_one]
  ring

/-- Reciprocal Euler polynomial `E_{{1, -1}}(X) = 1 - X²`. -/
theorem satakeEulerPoly_signPairSatake :
    satakeEulerPoly signPairSatake = 1 - Polynomial.X ^ 2 := by
  rw [signPairSatake, satakeEulerPoly_cons, satakeEulerPoly_singleton, map_one, map_neg, map_one]
  ring

/-- Closed-form power sum `p_k({1, -1}) = 1 + (-1)^k`. -/
theorem multisetPowerSum_signPairSatake (k : ℕ) :
    multisetPowerSum signPairSatake k = 1 + (-1 : ℂ) ^ k := by simp [signPairSatake]

@[scoped simp] theorem multisetPowerSum_signPairSatake_one :
    multisetPowerSum signPairSatake 1 = 0 := by
  rw [multisetPowerSum_signPairSatake]
  ring

@[scoped simp] theorem multisetPowerSum_signPairSatake_two :
    multisetPowerSum signPairSatake 2 = 2 := by
  rw [multisetPowerSum_signPairSatake]
  ring

@[scoped simp] theorem card_imagPairSatake : imagPairSatake.card = 2 := by simp [imagPairSatake]

/-- Non-vanishing `0 ∉ {i, -i}`. -/
theorem zero_not_mem_imagPairSatake : (0 : ℂ) ∉ imagPairSatake := by
  simp only [imagPairSatake, Multiset.mem_cons, Multiset.mem_singleton, not_or]
  exact ⟨Ne.symm Complex.I_ne_zero, fun h ↦ Complex.I_ne_zero (neg_eq_zero.mp h.symm)⟩

/-- Every element of `imagPairSatake` has unit complex modulus. -/
theorem norm_eq_one_of_mem_imagPairSatake {z : ℂ} (hz : z ∈ imagPairSatake) : ‖z‖ = 1 := by
  simp only [imagPairSatake, Multiset.mem_cons, Multiset.mem_singleton] at hz
  rcases hz with rfl | rfl
  · exact Complex.norm_I
  · rw [norm_neg, Complex.norm_I]

/-- Characteristic polynomial `χ_{{i, -i}}(X) = X² + 1`. -/
theorem satakeCharPoly_imagPairSatake : satakeCharPoly imagPairSatake = Polynomial.X ^ 2 + 1 := by
  rw [imagPairSatake, satakeCharPoly_cons, satakeCharPoly_singleton, map_neg]
  have hC : Polynomial.C Complex.I ^ 2 = (-1 : Polynomial ℂ) := by
    rw [← map_pow, Complex.I_sq, map_neg, map_one]
  calc
    (Polynomial.X - Polynomial.C Complex.I) * (Polynomial.X - -Polynomial.C Complex.I) =
        Polynomial.X ^ 2 - Polynomial.C Complex.I ^ 2 := by ring
    _ = Polynomial.X ^ 2 + 1 := by
      rw [hC]
      ring

/-- Reciprocal Euler polynomial `E_{{i, -i}}(X) = 1 + X²`. -/
theorem satakeEulerPoly_imagPairSatake :
    satakeEulerPoly imagPairSatake = 1 + Polynomial.X ^ 2 := by
  rw [imagPairSatake, satakeEulerPoly_cons, satakeEulerPoly_singleton, map_neg]
  have hC : Polynomial.C Complex.I ^ 2 = (-1 : Polynomial ℂ) := by
    rw [← map_pow, Complex.I_sq, map_neg, map_one]
  calc
    (1 - Polynomial.C Complex.I * Polynomial.X) *
          (1 - -Polynomial.C Complex.I * Polynomial.X) =
        1 - Polynomial.C Complex.I ^ 2 * Polynomial.X ^ 2 := by ring
    _ = 1 + Polynomial.X ^ 2 := by
      rw [hC]
      ring

@[scoped simp] theorem multisetPowerSum_imagPairSatake_one :
    multisetPowerSum imagPairSatake 1 = 0 := by simp [imagPairSatake]

@[scoped simp] theorem multisetPowerSum_imagPairSatake_two :
    multisetPowerSum imagPairSatake 2 = -2 := by
  rw [imagPairSatake, multisetPowerSum_cons, multisetPowerSum_singleton, neg_sq, Complex.I_sq]
  ring

/-- Cyclotomic quadratic identity `ω² + ω + 1 = 0` for `cubeRootUnity`. -/
theorem cubeRootUnity_sq_add_add_one : cubeRootUnity ^ 2 + cubeRootUnity + 1 = 0 := by
  rw [cubeRootUnity]
  have hsq : ((Real.sqrt 3 : ℂ)) ^ 2 = 3 := by
    norm_cast
    exact Real.sq_sqrt (by norm_num)
  calc
    ((-1 + Complex.I * (Real.sqrt 3 : ℂ)) / 2) ^ 2 +
          (-1 + Complex.I * (Real.sqrt 3 : ℂ)) / 2 + 1 =
        (3 + Complex.I ^ 2 * ((Real.sqrt 3 : ℂ)) ^ 2) / 4 := by ring
    _ = 0 := by
      rw [Complex.I_sq, hsq]
      ring

/-- Cube identity `ω³ = 1` for `cubeRootUnity`. -/
theorem cubeRootUnity_pow_three : cubeRootUnity ^ 3 = 1 := by
  have hcyc := cubeRootUnity_sq_add_add_one
  calc
    cubeRootUnity ^ 3 =
        (cubeRootUnity - 1) * (cubeRootUnity ^ 2 + cubeRootUnity + 1) + 1 := by ring
    _ = 1 := by rw [hcyc, mul_zero, zero_add]

/-- Non-vanishing `cubeRootUnity ≠ 0`. -/
theorem cubeRootUnity_ne_zero : cubeRootUnity ≠ 0 := by
  intro h0
  have h3 := cubeRootUnity_pow_three
  rw [h0, zero_pow (by omega)] at h3
  exact zero_ne_one h3

/-- Primitivity `cubeRootUnity ≠ 1`. -/
theorem cubeRootUnity_ne_one : cubeRootUnity ≠ 1 := by
  intro h1
  have hcyc := cubeRootUnity_sq_add_add_one
  rw [h1] at hcyc
  norm_num at hcyc

@[scoped simp] theorem card_cubicRootsSatake : cubicRootsSatake.card = 3 := by
  simp [cubicRootsSatake]

/-- Non-vanishing `0 ∉ {1, ω, ω²}`. -/
theorem zero_not_mem_cubicRootsSatake : (0 : ℂ) ∉ cubicRootsSatake := by
  simp only [cubicRootsSatake, Multiset.mem_cons, Multiset.mem_singleton, not_or]
  exact ⟨zero_ne_one, Ne.symm cubeRootUnity_ne_zero,
    Ne.symm (pow_ne_zero 2 cubeRootUnity_ne_zero)⟩

private lemma cubicRoots_poly_helpers :
    Polynomial.C (1 : ℂ) + Polynomial.C cubeRootUnity + Polynomial.C (cubeRootUnity ^ 2) = 0 ∧
      Polynomial.C cubeRootUnity + Polynomial.C (cubeRootUnity ^ 2) +
          Polynomial.C cubeRootUnity * Polynomial.C (cubeRootUnity ^ 2) = 0 ∧
      Polynomial.C cubeRootUnity * Polynomial.C (cubeRootUnity ^ 2) = 1 := by
  have hsum : 1 + cubeRootUnity + cubeRootUnity ^ 2 = 0 := by
    linear_combination cubeRootUnity_sq_add_add_one
  have hprod : cubeRootUnity * cubeRootUnity ^ 2 = 1 := by
    rw [← pow_succ', cubeRootUnity_pow_three]
  refine ⟨?_, ?_, ?_⟩
  · rw [← map_add, ← map_add, hsum, map_zero]
  · rw [← map_mul, hprod, ← map_add, ← map_add]
    have hsum' : cubeRootUnity + cubeRootUnity ^ 2 + 1 = 0 := by
      linear_combination cubeRootUnity_sq_add_add_one
    rw [hsum', map_zero]
  · rw [← map_mul, hprod, map_one]

/-- Characteristic polynomial `χ_{{1, ω, ω²}}(X) = X³ - 1`. -/
theorem satakeCharPoly_cubicRootsSatake :
    satakeCharPoly cubicRootsSatake = Polynomial.X ^ 3 - 1 := by
  obtain ⟨hCsum, hCsum2, hCprod⟩ := cubicRoots_poly_helpers
  rw [cubicRootsSatake, satakeCharPoly_cons, satakeCharPoly_cons, satakeCharPoly_singleton,
    map_one]
  calc
    (Polynomial.X - 1) *
          ((Polynomial.X - Polynomial.C cubeRootUnity) *
            (Polynomial.X - Polynomial.C (cubeRootUnity ^ 2))) =
        Polynomial.X ^ 3 -
          (Polynomial.C (1 : ℂ) + Polynomial.C cubeRootUnity +
              Polynomial.C (cubeRootUnity ^ 2)) * Polynomial.X ^ 2 +
          (Polynomial.C cubeRootUnity + Polynomial.C (cubeRootUnity ^ 2) +
              Polynomial.C cubeRootUnity * Polynomial.C (cubeRootUnity ^ 2)) * Polynomial.X -
          Polynomial.C cubeRootUnity * Polynomial.C (cubeRootUnity ^ 2) := by
      rw [map_one]
      ring
    _ = Polynomial.X ^ 3 - 1 := by
      rw [hCsum, hCsum2, hCprod]
      ring

/-- Reciprocal Euler polynomial `E_{{1, ω, ω²}}(X) = 1 - X³`. -/
theorem satakeEulerPoly_cubicRootsSatake :
    satakeEulerPoly cubicRootsSatake = 1 - Polynomial.X ^ 3 := by
  obtain ⟨hCsum, hCsum2, hCprod⟩ := cubicRoots_poly_helpers
  rw [cubicRootsSatake, satakeEulerPoly_cons, satakeEulerPoly_cons, satakeEulerPoly_singleton,
    map_one, one_mul]
  calc
    (1 - Polynomial.X) *
          ((1 - Polynomial.C cubeRootUnity * Polynomial.X) *
            (1 - Polynomial.C (cubeRootUnity ^ 2) * Polynomial.X)) =
        1 -
          (Polynomial.C (1 : ℂ) + Polynomial.C cubeRootUnity +
              Polynomial.C (cubeRootUnity ^ 2)) * Polynomial.X +
          (Polynomial.C cubeRootUnity + Polynomial.C (cubeRootUnity ^ 2) +
              Polynomial.C cubeRootUnity * Polynomial.C (cubeRootUnity ^ 2)) * Polynomial.X ^ 2 -
          Polynomial.C cubeRootUnity * Polynomial.C (cubeRootUnity ^ 2) * Polynomial.X ^ 3 := by
      rw [map_one]
      ring
    _ = 1 - Polynomial.X ^ 3 := by
      rw [hCsum, hCsum2, hCprod]
      ring

private lemma cubeRootUnity_sq_pow_three : (cubeRootUnity ^ 2) ^ 3 = 1 := by
  rw [← pow_mul, mul_comm 2 3, pow_mul, cubeRootUnity_pow_three, one_pow]

/-- Power-sum evaluation `p_k({1, ω, ω²}) = 3` when `3 ∣ k`. -/
theorem multisetPowerSum_cubicRootsSatake_of_dvd {k : ℕ} (hk : 3 ∣ k) :
    multisetPowerSum cubicRootsSatake k = 3 := by
  obtain ⟨m, rfl⟩ := hk
  rw [cubicRootsSatake, multisetPowerSum_cons, multisetPowerSum_cons,
    multisetPowerSum_singleton, one_pow, pow_mul, cubeRootUnity_pow_three, one_pow,
    pow_mul, cubeRootUnity_sq_pow_three, one_pow]
  ring

/-- Power-sum vanishing `p_k({1, ω, ω²}) = 0` when `¬ 3 ∣ k`. -/
theorem multisetPowerSum_cubicRootsSatake_of_not_dvd {k : ℕ} (hk : ¬3 ∣ k) :
    multisetPowerSum cubicRootsSatake k = 0 := by
  have hmod : k % 3 = 1 ∨ k % 3 = 2 := by omega
  rw [cubicRootsSatake, multisetPowerSum_cons, multisetPowerSum_cons,
    multisetPowerSum_singleton, one_pow]
  rcases hmod with h1 | h2
  · have hk1 : k = 3 * (k / 3) + 1 := by omega
    rw [hk1, pow_add, pow_mul, cubeRootUnity_pow_three, one_pow, one_mul, pow_one,
      pow_add, pow_mul, cubeRootUnity_sq_pow_three, one_pow, one_mul, pow_one]
    linear_combination cubeRootUnity_sq_add_add_one
  · have hk2 : k = 3 * (k / 3) + 2 := by omega
    have hw4 : (cubeRootUnity ^ 2) ^ 2 = cubeRootUnity := by
      calc
        (cubeRootUnity ^ 2) ^ 2 = cubeRootUnity ^ 3 * cubeRootUnity := by ring
        _ = cubeRootUnity := by rw [cubeRootUnity_pow_three, one_mul]
    rw [hk2, pow_add, pow_mul, cubeRootUnity_pow_three, one_pow, one_mul,
      pow_add, pow_mul, cubeRootUnity_sq_pow_three, one_pow, one_mul, hw4]
    linear_combination cubeRootUnity_sq_add_add_one

@[scoped simp] theorem multisetPowerSum_cubicRootsSatake_one :
    multisetPowerSum cubicRootsSatake 1 = 0 :=
  multisetPowerSum_cubicRootsSatake_of_not_dvd (by omega)

@[scoped simp] theorem multisetPowerSum_cubicRootsSatake_two :
    multisetPowerSum cubicRootsSatake 2 = 0 :=
  multisetPowerSum_cubicRootsSatake_of_not_dvd (by omega)

@[scoped simp] theorem multisetPowerSum_cubicRootsSatake_three :
    multisetPowerSum cubicRootsSatake 3 = 3 :=
  multisetPowerSum_cubicRootsSatake_of_dvd (dvd_refl 3)

@[scoped simp] theorem card_unitZeroSatake : unitZeroSatake.card = 2 := by simp [unitZeroSatake]

@[scoped simp] theorem card_unitSingletonSatake : unitSingletonSatake.card = 1 := by
  simp [unitSingletonSatake]

/-- Membership `0 ∈ {1, 0}`. -/
theorem zero_mem_unitZeroSatake : (0 : ℂ) ∈ unitZeroSatake := by simp [unitZeroSatake]

/-- Non-membership `0 ∉ {1}`. -/
theorem zero_not_mem_unitSingletonSatake : (0 : ℂ) ∉ unitSingletonSatake := by
  simp [unitSingletonSatake]

/-- For every `k ≥ 1`, `p_k({1, 0}) = 1 = p_k({1})`. -/
theorem multisetPowerSum_unitZeroSatake_of_pos {k : ℕ} (hk : 1 ≤ k) :
    multisetPowerSum unitZeroSatake k = 1 := by
  have hk0 : k ≠ 0 := by omega
  simp [unitZeroSatake, zero_pow hk0]

@[scoped simp] theorem multisetPowerSum_unitSingletonSatake (k : ℕ) :
    multisetPowerSum unitSingletonSatake k = 1 := by simp [unitSingletonSatake]

/-- `{1, 0}` and `{1}` have identical reciprocal Euler polynomials `1 - X`. -/
theorem satakeEulerPoly_unitZeroSatake_eq_unitSingletonSatake :
    satakeEulerPoly unitZeroSatake = satakeEulerPoly unitSingletonSatake := by
  simp [unitZeroSatake, unitSingletonSatake]

/-- `{1, 0} ≠ {1}` since their cardinalities `2 ≠ 1` differ. -/
theorem unitZeroSatake_ne_unitSingletonSatake : unitZeroSatake ≠ unitSingletonSatake := by
  intro h
  have hc := congrArg Multiset.card h
  rw [card_unitZeroSatake, card_unitSingletonSatake] at hc
  omega

/-- Sharpness of `0 ∉ A, 0 ∉ B` in cross-rank Satake rigidity and `satakeEulerPoly` injectivity:
`A = {1, 0}` and `B = {1}` agree on all positive power sums `k ≥ 1` and have equal reciprocal
Euler polynomials, yet `A ≠ B` and `A.card ≠ B.card`. -/
theorem exists_zero_mem_powerSum_eq_and_ne :
    ∃ A B : Multiset ℂ,
      (0 : ℂ) ∈ A ∧
        (∀ k : ℕ, 1 ≤ k → multisetPowerSum A k = multisetPowerSum B k) ∧
        satakeEulerPoly A = satakeEulerPoly B ∧ A ≠ B ∧ A.card ≠ B.card := by
  refine ⟨unitZeroSatake, unitSingletonSatake, zero_mem_unitZeroSatake, ?_,
    satakeEulerPoly_unitZeroSatake_eq_unitSingletonSatake, unitZeroSatake_ne_unitSingletonSatake,
    ?_⟩
  · intro k hk
    rw [multisetPowerSum_unitZeroSatake_of_pos hk, multisetPowerSum_unitSingletonSatake]
  · rw [card_unitZeroSatake, card_unitSingletonSatake]
    omega

/-- `{1, -1} ≠ {i, -i}` since their second power sums `2 ≠ -2` differ. -/
theorem signPairSatake_ne_imagPairSatake : signPairSatake ≠ imagPairSatake := by
  intro h
  have hp := congrArg (fun M ↦ multisetPowerSum M 2) h
  rw [multisetPowerSum_signPairSatake_two, multisetPowerSum_imagPairSatake_two] at hp
  norm_num at hp

/-- Rank-`2` sharpness of the Newton cutoff `k ≤ A.card`: `{1, -1}` and `{i, -i}` are nonzero
unit-circle multisets of cardinality `2` agreeing on all `1 ≤ k < 2` (`p_1 = 0`), while
`p_2({1, -1}) = 2 ≠ -2 = p_2({i, -i})` and `{1, -1} ≠ {i, -i}`. -/
theorem exists_card_two_powerSum_lt_eq_and_ne :
    ∃ A B : Multiset ℂ,
      A.card = 2 ∧ B.card = 2 ∧ (0 : ℂ) ∉ A ∧ (0 : ℂ) ∉ B ∧
        (∀ k : ℕ, 1 ≤ k → k < A.card → multisetPowerSum A k = multisetPowerSum B k) ∧ A ≠ B := by
  refine ⟨signPairSatake, imagPairSatake, card_signPairSatake, card_imagPairSatake,
    zero_not_mem_signPairSatake, zero_not_mem_imagPairSatake, ?_, signPairSatake_ne_imagPairSatake⟩
  intro k hk₁ hk₂
  rw [card_signPairSatake] at hk₂
  have hk : k = 1 := by omega
  subst hk
  rw [multisetPowerSum_signPairSatake_one, multisetPowerSum_imagPairSatake_one]

/-- Rank-`3` sharpness of the Newton cutoff `k ≤ A.card`: `{1, ω, ω²}` and `{-1, -ω, -ω²}` are
nonzero multisets of cardinality `3` agreeing at `k = 1` and `k = 2` (`p_1 = p_2 = 0`), while
`p_3({1, ω, ω²}) = 3 ≠ -3 = p_3({-1, -ω, -ω²})` and `{1, ω, ω²} ≠ {-1, -ω, -ω²}`. -/
theorem exists_card_three_powerSum_lt_eq_and_ne :
    ∃ A B : Multiset ℂ,
      A.card = 3 ∧ B.card = 3 ∧ (0 : ℂ) ∉ A ∧ (0 : ℂ) ∉ B ∧
        (∀ k : ℕ, 1 ≤ k → k < A.card → multisetPowerSum A k = multisetPowerSum B k) ∧ A ≠ B := by
  refine ⟨cubicRootsSatake, satakeTwist (-1) cubicRootsSatake, card_cubicRootsSatake, ?_,
    zero_not_mem_cubicRootsSatake, ?_, ?_, ?_⟩
  · rw [card_satakeTwist, card_cubicRootsSatake]
  · rw [zero_not_mem_satakeTwist_iff (by norm_num)]
    exact zero_not_mem_cubicRootsSatake
  · intro k _ hk₂
    rw [card_cubicRootsSatake] at hk₂
    have hnot : ¬3 ∣ k := by omega
    rw [multisetPowerSum_satakeTwist, multisetPowerSum_cubicRootsSatake_of_not_dvd hnot, mul_zero]
  · intro h
    have hp := congrArg (fun M ↦ multisetPowerSum M 3) h
    rw [multisetPowerSum_satakeTwist, multisetPowerSum_cubicRootsSatake_three] at hp
    norm_num at hp

end Automorphic.SatakePowerSum
