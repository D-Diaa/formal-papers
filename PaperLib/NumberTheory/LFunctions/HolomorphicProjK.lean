module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.NumberTheory.ArithmeticFunction.Defs
public import Mathlib.NumberTheory.BernoulliPolynomials
public import Mathlib.NumberTheory.Cyclotomic.Basic
public import Mathlib.NumberTheory.MulChar.Basic
public import Mathlib.RingTheory.Polynomial.Pochhammer

/-!
# Real-Analytic Eisenstein Stabilization, Maass–Shimura Operators, and Holomorphic Projection

This module develops polynomial-in-`Y` nearly holomorphic modular `q`-expansions, Kato's
`c`-stabilized weight-`w` Eisenstein `q`-expansions, the iterated Maass–Shimura operator
`δ_w^{[r]}`, and the Sturm–Shimura–Kato holomorphic projection operator with Petersson adjointness.

* **Eisenstein `q`-expansions & Kato `c`-stabilization**: generalized Bernoulli values, divisor
  modes, parity, coprime multiplicativity, cyclotomic integrality/rationality, and cancellation of
  the weight-`2` `Y = (4 π Im τ)⁻¹` anomaly when `Nat.Coprime c M`.
* **Maass–Shimura calculus**: `δ_w` and `δ_w^{[r]}` on `(Y^j q^n)`-tables, Cauchy Leibniz rule, and
  rising-factorial formula via `ascPochhammer`.
* **Holomorphic projection & Petersson adjointness**: Gamma-ratio weights, Lebesgue Euler–Gamma
  integral over `Set.Ioi (0 : ℝ)`, annihilation of `δ_{k - 2}(H)`, depth-`1` decomposition,
  finite-cutoff and summable-series adjointness, ground evaluations, and sharpness obstructions.

## References

* G. Shimura, *Comm. Pure Appl. Math.* 29 (1976), 783–804.
* J. Sturm, *Amer. J. Math.* 102 (1980), 219–240.
* K. Kato, *Astérisque* 295 (2004), Sections 4.2–4.8.
-/

@[expose] public section

namespace NumberTheory.LFunctions.HolomorphicProjK

open Complex MeasureTheory Set
open Nat (choose)
open scoped BigOperators ComplexConjugate

/-! ### 1. Periodic Parameters, Generalized Bernoulli Terms, and Eisenstein `q`-Expansions -/

/-- Parity reflection `x ↦ χ (-x)` of a level-`M` periodic parameter `χ : ZMod M → ℂ`. -/
def negParam (M : ℕ) (χ : ZMod M → ℂ) : ZMod M → ℂ := fun x => χ (-x)

/-- Reflecting a level-`M` periodic parameter twice recovers the original parameter. -/
@[scoped simp]
theorem negParam_negParam (M : ℕ) (χ : ZMod M → ℂ) : negParam M (negParam M χ) = χ :=
  funext fun x => by simp [negParam]

/-- Auxiliary `c`-rescaling `x ↦ χ (c * x)` of a level-`M` periodic parameter `χ : ZMod M → ℂ`. -/
def rescaleParam (M c : ℕ) (χ : ZMod M → ℂ) : ZMod M → ℂ := fun x => χ ((c : ZMod M) * x)

/-- Rescaling by `c = 1` acts as the identity on level-`M` parameters. -/
@[scoped simp]
theorem rescaleParam_one (M : ℕ) (χ : ZMod M → ℂ) : rescaleParam M 1 χ = χ :=
  funext fun x => by simp [rescaleParam]

/-- Sequential `c`-rescalings compose multiplicatively and commute with parity reflection. -/
theorem rescaleParam_comp_and_negParam (M c₁ c₂ : ℕ) (χ : ZMod M → ℂ) :
    rescaleParam M c₁ (rescaleParam M c₂ χ) = rescaleParam M (c₂ * c₁) χ ∧
      rescaleParam M c₁ (negParam M χ) = negParam M (rescaleParam M c₁ χ) :=
  ⟨funext fun x => by simp [rescaleParam, mul_assoc],
    funext fun x => by simp [rescaleParam, negParam, mul_neg]⟩

/-- On `χ : MulChar (ZMod M) ℂ`, parity reflection scales by `χ (-1)` and rescaling by `χ c`. -/
theorem negParam_and_rescaleParam_mulChar (M c : ℕ) (χ : MulChar (ZMod M) ℂ) (x : ZMod M) :
    negParam M (fun y => χ y) x = χ (-1) * χ x ∧
      rescaleParam M c (fun y => χ y) x = χ (c : ZMod M) * χ x := by
  refine ⟨?_, map_mul χ (c : ZMod M) x⟩
  change χ (-x) = χ (-1) * χ x
  rw [← neg_one_mul, map_mul]

/-- Average value `M⁻¹ ∑_{x ∈ ZMod M} χ(x)` of a level-`M` parameter (`0` when `M = 0`). -/
noncomputable def periodicMean : (M : ℕ) → (ZMod M → ℂ) → ℂ
  | 0, _ => 0
  | m + 1, χ => ((m.succ : ℝ)⁻¹ : ℂ) * ∑ x : ZMod m.succ, χ x

/-- Unit normalization `periodicMean M 1 = 1` (`1 ≤ M`) and parity invariance of `periodicMean`. -/
theorem periodicMean_const_one_and_negParam {M : ℕ} (hM : 1 ≤ M) (χ : ZMod M → ℂ) :
    periodicMean M (fun _ => (1 : ℂ)) = 1 ∧ periodicMean M (negParam M χ) = periodicMean M χ := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hM
  refine ⟨?_, ?_⟩
  · simp only [periodicMean, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul, mul_one,
      ofReal_natCast]
    exact inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m))
  · simp only [periodicMean, negParam]
    congr 1
    exact Equiv.sum_comp (Equiv.neg (ZMod m.succ)) χ

/-- Coprime rescaling invariance and nontrivial `MulChar` vanishing of `periodicMean`. -/
theorem periodicMean_coprime_and_mulChar {M c : ℕ} (hc : Nat.Coprime c M) (χ : ZMod M → ℂ)
    (ψ : MulChar (ZMod M) ℂ) :
    periodicMean M (rescaleParam M c χ) = periodicMean M χ ∧
      (ψ ≠ 1 → periodicMean M (fun x => ψ x) = 0) := by
  refine ⟨?_, fun hψ => ?_⟩
  · cases M with
    | zero => rfl
    | succ m =>
      simp only [periodicMean, rescaleParam]
      congr 1
      let u : (ZMod m.succ)ˣ := ZMod.unitOfCoprime c hc
      simp_rw [show ∀ x : ZMod m.succ, (c : ZMod m.succ) * x = (u : ZMod m.succ) * x from
        fun x => by simp [u]]
      exact Equiv.sum_comp (Units.mulLeft u) χ
  · cases M with
    | zero => rfl
    | succ _ => simp only [periodicMean, MulChar.sum_eq_zero_of_ne_one hψ, mul_zero]

/-- Level-`M` generalized Bernoulli value `M^{w - 1} ∑_{r = 1}^M χ(r) B_w(r / M)`. -/
noncomputable def genBernoulli : (M : ℕ) → ℕ → (ZMod M → ℂ) → ℂ
  | 0, _, _ | _, 0, _ => 0
  | m + 1, d + 1, χ => (m.succ : ℂ) ^ d * ∑ r ∈ Finset.Icc 1 m.succ,
      χ (r : ZMod m.succ) *
        (((Polynomial.bernoulli (d + 1)).eval ((r : ℚ) * (m.succ : ℚ)⁻¹) : ℚ) : ℂ)

/-- On `χ : MulChar (ZMod M) ℂ`, `c`-rescaling scales `genBernoulli` by `χ(c)`. -/
theorem genBernoulli_rescale_mulChar (M c w : ℕ) (χ : MulChar (ZMod M) ℂ) :
    genBernoulli M w (rescaleParam M c (fun x => χ x)) =
      χ (c : ZMod M) * genBernoulli M w (fun x => χ x) := by
  cases M with
  | zero => simp [genBernoulli]
  | succ m =>
    cases w with
    | zero => simp [genBernoulli]
    | succ d =>
      simp only [genBernoulli, rescaleParam, map_mul]
      rw [mul_left_comm (χ (c : ZMod (m + 1)))]
      congr 1
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => by ring

/-- Constant term `a_0^{(w)}(χα, χβ)` of the level-`M`, weight-`w` Eisenstein `q`-expansion. -/
noncomputable def eisensteinConstTerm (M w : ℕ) (χα χβ : ZMod M → ℂ) : ℂ :=
  match w with
  | 0 => 0
  | d + 1 => -((d.succ : ℝ)⁻¹ : ℂ) * (genBernoulli M (d + 1) χα * genBernoulli M 1 χβ +
      (-1 : ℂ) ^ (d + 1) * genBernoulli M (d + 1) (negParam M χα) *
        genBernoulli M 1 (negParam M χβ))

/-- Parity symmetry (`w ≥ 1`) and `MulChar` rescaling equivariance of `eisensteinConstTerm`. -/
theorem eisensteinConstTerm_negParam_and_rescale (M c w : ℕ) (hw : 1 ≤ w)
    (χα : MulChar (ZMod M) ℂ) (χ₁ χ₂ : ZMod M → ℂ) :
    eisensteinConstTerm M w (negParam M χ₁) (negParam M χ₂) =
        (-1 : ℂ) ^ w * eisensteinConstTerm M w χ₁ χ₂ ∧
      eisensteinConstTerm M w (rescaleParam M c (fun x => χα x)) χ₂ =
        χα (c : ZMod M) * eisensteinConstTerm M w (fun x => χα x) χ₂ := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' hw
  refine ⟨?_, ?_⟩
  · simp only [eisensteinConstTerm, negParam_negParam]
    have hsign : (-1 : ℂ) ^ (d + 1) * (-1 : ℂ) ^ (d + 1) = 1 := by simp [← mul_pow]
    nth_rw 1 [← one_mul (genBernoulli M (d + 1) (negParam M χ₁)), ← hsign]
    ring
  · simp only [eisensteinConstTerm]
    rw [← (rescaleParam_comp_and_negParam M c 1 (fun x => χα x)).2, genBernoulli_rescale_mulChar]
    have h2 : genBernoulli M (d + 1) (rescaleParam M c (negParam M (fun x => χα x))) =
        χα (c : ZMod M) * genBernoulli M (d + 1) (negParam M (fun x => χα x)) := by
      cases M with
      | zero => simp [genBernoulli]
      | succ m =>
        simp only [genBernoulli, rescaleParam, negParam, ← mul_neg, map_mul]
        rw [mul_left_comm (χα (c : ZMod (m + 1)))]
        congr 1
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ => by ring
    rw [h2]
    ring

/-- Rational-algebra membership of `genBernoulli` and `eisensteinConstTerm` over `A ≤ ℂ`. -/
theorem genBernoulli_and_constTerm_mem_subalgebra (M w : ℕ) (A : Subalgebra ℚ ℂ)
    (χ χα χβ : ZMod M → ℂ) (hχ : ∀ x, χ x ∈ A) (hα : ∀ x, χα x ∈ A) (hβ : ∀ x, χβ x ∈ A) :
    genBernoulli M w χ ∈ A ∧ eisensteinConstTerm M w χα χβ ∈ A := by
  have hgen : ∀ (u : ℕ) (φ : ZMod M → ℂ), (∀ x, φ x ∈ A) → genBernoulli M u φ ∈ A := by
    intro u φ hφ
    cases M with
    | zero => exact A.zero_mem
    | succ m =>
      cases u with
      | zero => exact A.zero_mem
      | succ d =>
        refine A.mul_mem (A.pow_mem (A.natCast_mem m.succ) d)
          (A.sum_mem fun r _ => A.mul_mem (hφ _) ?_)
        exact A.algebraMap_mem ((Polynomial.bernoulli (d + 1)).eval ((r : ℚ) * (m.succ : ℚ)⁻¹))
  refine ⟨hgen w χ hχ, ?_⟩
  cases w with
  | zero => exact A.zero_mem
  | succ d =>
    simp only [eisensteinConstTerm]
    rw [show -((d.succ : ℝ)⁻¹ : ℂ) = algebraMap ℚ ℂ (-(d.succ : ℚ)⁻¹) by
      simp [Complex.ofReal_natCast]]
    refine A.mul_mem (A.algebraMap_mem _) (A.add_mem (A.mul_mem (hgen _ χα hα) (hgen 1 χβ hβ)) ?_)
    exact A.mul_mem (A.mul_mem (A.pow_mem (A.neg_mem A.one_mem) (d + 1))
      (hgen _ (negParam M χα) (fun x => hα (-x)))) (hgen 1 (negParam M χβ) (fun x => hβ (-x)))

/-- Ground evaluations `B_{1,1}^+ = 1/2`, `B_{2,1}^+ = 1/6`, and `a_0^{(2)}(1, 1) = -1/12` at
level `M = 2`. -/
theorem genBernoulli_and_constTerm_level_two :
    genBernoulli 2 1 (fun _ => (1 : ℂ)) = 1 / 2 ∧ genBernoulli 2 2 (fun _ => (1 : ℂ)) = 1 / 6 ∧
      eisensteinConstTerm 2 2 (fun _ => (1 : ℂ)) (fun _ => (1 : ℂ)) = -1 / 12 := by
  have hIcc : Finset.Icc 1 2 = ({1, 2} : Finset ℕ) := by decide
  have hb2 : ∀ q : ℚ, (Polynomial.bernoulli 2).eval q = q ^ 2 - q + 1 / 6 := fun q => by
    simp_rw [Polynomial.bernoulli, Finset.sum_range_succ, Polynomial.eval_add,
      Polynomial.eval_monomial]
    rw [Finset.sum_range_zero, Polynomial.eval_zero, zero_add, _root_.bernoulli_one,
      bernoulli_eq_bernoulli'_of_ne_one zero_ne_one, bernoulli'_zero,
      bernoulli_eq_bernoulli'_of_ne_one (by decide : 2 ≠ 1), bernoulli'_two]
    norm_num
    ring
  have h1 : genBernoulli 2 1 (fun _ => (1 : ℂ)) = 1 / 2 := by
    simp only [genBernoulli, pow_zero, one_mul, Nat.zero_add, Nat.succ_eq_add_one, hIcc]
    rw [Finset.sum_pair (by decide)]
    simp only [Polynomial.bernoulli_one, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
    norm_num
  have h2 : genBernoulli 2 2 (fun _ => (1 : ℂ)) = 1 / 6 := by
    simp only [genBernoulli, pow_one, Nat.succ_eq_add_one, hIcc]
    rw [Finset.sum_pair (by decide), hb2, hb2]
    norm_num
  refine ⟨h1, h2, ?_⟩
  simp only [eisensteinConstTerm, show negParam 2 (fun _ : ZMod 2 => (1 : ℂ)) = fun _ => 1 from rfl,
    h1, h2, Nat.succ_eq_add_one]
  push_cast
  norm_num

/-- One-sided divisor sum `∑_{u v = n} u^{w - 1} χα(u) χβ(v)` (`0` at `w = 0` or `n = 0`). -/
noncomputable def twistedDivisorSum (M w : ℕ) (χα χβ : ZMod M → ℂ) (n : ℕ) : ℂ :=
  match w with
  | 0 => 0
  | d + 1 =>
    ∑ uv ∈ Nat.divisorsAntidiagonal n, (uv.1 : ℂ) ^ d * χα (uv.1 : ZMod M) * χβ (uv.2 : ZMod M)

/-- At `n = 0`, `twistedDivisorSum` vanishes. -/
@[scoped simp]
theorem twistedDivisorSum_zero (M w : ℕ) (χα χβ : ZMod M → ℂ) :
    twistedDivisorSum M w χα χβ 0 = 0 := by
  cases w with
  | zero => rfl
  | succ _ => simp [twistedDivisorSum]

/-- Bundled `ArithmeticFunction ℂ` associated with `twistedDivisorSum`. -/
noncomputable def twistedDivisorArith (M w : ℕ) (χα χβ : ZMod M → ℂ) : ArithmeticFunction ℂ :=
  ⟨twistedDivisorSum M w χα χβ, twistedDivisorSum_zero M w χα χβ⟩

/-- For `χα, χβ : MulChar (ZMod M) ℂ` and `w ≥ 1`, `twistedDivisorArith` is multiplicative. -/
theorem isMultiplicative_twistedDivisorArith (M w : ℕ) (hw : 1 ≤ w)
    (χα χβ : MulChar (ZMod M) ℂ) :
    (twistedDivisorArith M w (fun x => χα x) (fun x => χβ x)).IsMultiplicative := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' hw
  have hmul : ∀ (e : ℕ) (φ : MulChar (ZMod M) ℂ), ArithmeticFunction.IsMultiplicative
      ⟨fun u => if u = 0 then 0 else (u : ℂ) ^ e * φ (u : ZMod M), by simp⟩ := fun e φ => by
    refine ⟨by simp, fun {m n} _ => ?_⟩
    rcases eq_or_ne m 0 with rfl | hm
    · simp
    rcases eq_or_ne n 0 with rfl | hn
    · simp
    simp only [ArithmeticFunction.coe_mk, hm, hn, mul_ne_zero hm hn, ↓reduceIte, Nat.cast_mul,
      mul_pow, map_mul]
    ring
  let f : ArithmeticFunction ℂ :=
    ⟨fun u => if u = 0 then 0 else (u : ℂ) ^ d * χα (u : ZMod M), by simp⟩
  let g : ArithmeticFunction ℂ :=
    ⟨fun v => if v = 0 then 0 else (v : ℂ) ^ 0 * χβ (v : ZMod M), by simp⟩
  have hfg : twistedDivisorArith M (d + 1) (fun x => χα x) (fun x => χβ x) = f * g := by
    ext n
    change twistedDivisorSum M (d + 1) _ _ n = (f * g) n
    rw [ArithmeticFunction.mul_apply]
    refine Finset.sum_congr rfl fun uv huv => ?_
    obtain ⟨hu, hv⟩ := Nat.ne_zero_of_mem_divisorsAntidiagonal huv
    simp [f, g, hu, hv, mul_assoc]
  exact hfg ▸ (hmul d χα).mul (hmul 0 χβ)

/-- Unit evaluation at `n = 1` and coprime multiplicativity of `twistedDivisorSum`. -/
theorem twistedDivisorSum_one_and_coprime (M w : ℕ) (hw : 1 ≤ w) (χα χβ : MulChar (ZMod M) ℂ)
    (χ₁ χ₂ : ZMod M → ℂ) {m n : ℕ} (hmn : Nat.Coprime m n) :
    twistedDivisorSum M w χ₁ χ₂ 1 = χ₁ 1 * χ₂ 1 ∧
      twistedDivisorSum M w (fun x => χα x) (fun x => χβ x) (m * n) =
        twistedDivisorSum M w (fun x => χα x) (fun x => χβ x) m *
          twistedDivisorSum M w (fun x => χα x) (fun x => χβ x) n := by
  refine ⟨?_, (isMultiplicative_twistedDivisorArith M w hw χα χβ).map_mul_of_coprime hmn⟩
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' hw
  simp [twistedDivisorSum]

/-- Full two-sign Eisenstein divisor coefficient `a_n^{(w)}(χα, χβ)` for `w ≥ 1`. -/
noncomputable def eisensteinDivisorCoeff (M w : ℕ) (χα χβ : ZMod M → ℂ) (n : ℕ) : ℂ :=
  match w with
  | 0 => 0
  | d + 1 => ∑ uv ∈ Nat.divisorsAntidiagonal n, (uv.1 : ℂ) ^ d *
      (χα (uv.1 : ZMod M) * χβ (uv.2 : ZMod M) +
        (-1 : ℂ) ^ (d + 1) * χα (-(uv.1 : ZMod M)) * χβ (-(uv.2 : ZMod M)))

/-- Two-sum decomposition and parity symmetry of `eisensteinDivisorCoeff` (`w ≥ 1`). -/
theorem eisensteinDivisorCoeff_decomp_and_negParam (M w : ℕ) (hw : 1 ≤ w)
    (χα χβ : ZMod M → ℂ) (n : ℕ) :
    eisensteinDivisorCoeff M w χα χβ n = twistedDivisorSum M w χα χβ n +
        (-1 : ℂ) ^ w * twistedDivisorSum M w (negParam M χα) (negParam M χβ) n ∧
      eisensteinDivisorCoeff M w (negParam M χα) (negParam M χβ) n =
        (-1 : ℂ) ^ w * eisensteinDivisorCoeff M w χα χβ n := by
  have hdec : ∀ φ ψ : ZMod M → ℂ, eisensteinDivisorCoeff M w φ ψ n =
      twistedDivisorSum M w φ ψ n + (-1 : ℂ) ^ w * twistedDivisorSum M w (negParam M φ)
        (negParam M ψ) n := fun φ ψ => by
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' hw
    simp only [eisensteinDivisorCoeff, twistedDivisorSum, negParam, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ => by ring
  refine ⟨hdec χα χβ, ?_⟩
  rw [hdec, hdec, negParam_negParam, negParam_negParam]
  have hsign : (-1 : ℂ) ^ w * (-1 : ℂ) ^ w = 1 := by simp [← mul_pow]
  nth_rw 1 [← one_mul (twistedDivisorSum M w (negParam M χα) (negParam M χβ) n), ← hsign]
  ring

/-- Matching-parity reinforcement (`2 * twistedDivisorSum`) and opposite-parity vanishing (`0`). -/
theorem eisensteinDivisorCoeff_parity_dichotomy (M w : ℕ) (hw : 1 ≤ w) (χα χβ ψα ψβ : ZMod M → ℂ)
    (heven : ∀ x y : ZMod M, χα (-x) * χβ (-y) = (-1 : ℂ) ^ w * (χα x * χβ y))
    (hodd : ∀ x y : ZMod M, ψα (-x) * ψβ (-y) = -((-1 : ℂ) ^ w * (ψα x * ψβ y))) (n : ℕ) :
    eisensteinDivisorCoeff M w χα χβ n = 2 * twistedDivisorSum M w χα χβ n ∧
      eisensteinDivisorCoeff M w ψα ψβ n = 0 := by
  have hsign : (-1 : ℂ) ^ w * (-1 : ℂ) ^ w = 1 := by simp [← mul_pow]
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' hw
  refine ⟨?_, ?_⟩
  · rw [(eisensteinDivisorCoeff_decomp_and_negParam M (d + 1) (by omega) χα χβ n).1]
    have hneg : twistedDivisorSum M (d + 1) (negParam M χα) (negParam M χβ) n =
        (-1 : ℂ) ^ (d + 1) * twistedDivisorSum M (d + 1) χα χβ n := by
      simp only [twistedDivisorSum, negParam, Finset.mul_sum]
      exact Finset.sum_congr rfl fun uv _ => by
        linear_combination (uv.1 : ℂ) ^ d * heven (uv.1 : ZMod M) (uv.2 : ZMod M)
    rw [hneg, ← mul_assoc, hsign, one_mul, two_mul]
  · rw [(eisensteinDivisorCoeff_decomp_and_negParam M (d + 1) (by omega) ψα ψβ n).1]
    have hneg : twistedDivisorSum M (d + 1) (negParam M ψα) (negParam M ψβ) n =
        -((-1 : ℂ) ^ (d + 1) * twistedDivisorSum M (d + 1) ψα ψβ n) := by
      simp only [twistedDivisorSum, negParam, Finset.mul_sum, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun uv _ => by
        linear_combination (uv.1 : ℂ) ^ d * hodd (uv.1 : ZMod M) (uv.2 : ZMod M)
    rw [hneg, mul_neg, ← mul_assoc, hsign, one_mul, add_neg_cancel]

/-- Normalized coprime multiplicativity `2 * a_{m n} = a_m * a_n` for parity-coherent characters. -/
theorem eisensteinDivisorCoeff_mul_of_coprime_parity (M w : ℕ) (hw : 1 ≤ w)
    (χα χβ : MulChar (ZMod M) ℂ) (hpar : χα (-1) * χβ (-1) = (-1 : ℂ) ^ w)
    {m n : ℕ} (hmn : Nat.Coprime m n) :
    2 * eisensteinDivisorCoeff M w (fun x => χα x) (fun x => χβ x) (m * n) =
      eisensteinDivisorCoeff M w (fun x => χα x) (fun x => χβ x) m *
        eisensteinDivisorCoeff M w (fun x => χα x) (fun x => χβ x) n := by
  have hp : ∀ x y : ZMod M, χα (-x) * χβ (-y) = (-1 : ℂ) ^ w * (χα x * χβ y) := fun x y => by
    rw [← neg_one_mul x, ← neg_one_mul y, map_mul, map_mul]
    linear_combination (χα x * χβ y) * hpar
  have hz : ∀ _ _ : ZMod M, (0 : ℂ) * (0 : ℂ) = -((-1 : ℂ) ^ w * ((0 : ℂ) * (0 : ℂ))) :=
    fun _ _ => by ring
  rw [(eisensteinDivisorCoeff_parity_dichotomy M w hw _ _ (fun _ => 0) (fun _ => 0) hp hz
      (m * n)).1,
    (eisensteinDivisorCoeff_parity_dichotomy M w hw _ _ (fun _ => 0) (fun _ => 0) hp hz m).1,
    (eisensteinDivisorCoeff_parity_dichotomy M w hw _ _ (fun _ => 0) (fun _ => 0) hp hz n).1,
    (twistedDivisorSum_one_and_coprime M w hw χα χβ (fun _ => 0) (fun _ => 0) hmn).2]
  ring

/-- `MulChar` rescaling equivariance and subring `R`-integrality of `eisensteinDivisorCoeff`. -/
theorem eisensteinDivisorCoeff_rescale_and_subring (M c w : ℕ) (R : Subring ℂ)
    (χα : MulChar (ZMod M) ℂ) (χ₁ χ₂ : ZMod M → ℂ)
    (h₁ : ∀ x, χ₁ x ∈ R) (h₂ : ∀ x, χ₂ x ∈ R) (n : ℕ) :
    eisensteinDivisorCoeff M w (rescaleParam M c (fun x => χα x)) χ₂ n =
        χα (c : ZMod M) * eisensteinDivisorCoeff M w (fun x => χα x) χ₂ n ∧
      eisensteinDivisorCoeff M w χ₁ χ₂ n ∈ R := by
  refine ⟨?_, ?_⟩
  · cases w with
    | zero => simp [eisensteinDivisorCoeff]
    | succ d =>
      simp only [eisensteinDivisorCoeff, rescaleParam, Finset.mul_sum]
      refine Finset.sum_congr rfl fun uv _ => ?_
      rw [map_mul χα (c : ZMod M) (uv.1 : ZMod M), map_mul χα (c : ZMod M) (-(uv.1 : ZMod M))]
      ring
  · cases w with
    | zero => exact R.zero_mem
    | succ d =>
      refine R.sum_mem fun uv _ => R.mul_mem (R.pow_mem (natCast_mem R uv.1) d)
        (R.add_mem (R.mul_mem (h₁ _) (h₂ _)) ?_)
      exact R.mul_mem (R.mul_mem (R.pow_mem (R.neg_mem R.one_mem) (d + 1)) (h₁ _)) (h₂ _)

/-- Cyclotomic additive twist `x ↦ ζ^{(a * x).val}` on `ZMod M`. -/
def cyclotomicAddParam (M : ℕ) (ζ : ℂ) (a : ZMod M) : ZMod M → ℂ := fun x => ζ ^ (a * x).val

/-- Additive character law, normalization at `0`, and level-`M` periodicity when `ζ ^ M = 1`. -/
theorem cyclotomicAddParam_properties (M : ℕ) [NeZero M] {ζ : ℂ} (hζ : ζ ^ M = 1)
    (a x y : ZMod M) (k : ℕ) :
    cyclotomicAddParam M ζ a 0 = 1 ∧
      cyclotomicAddParam M ζ a (x + y) =
        cyclotomicAddParam M ζ a x * cyclotomicAddParam M ζ a y ∧
      cyclotomicAddParam M ζ a ((k + M : ℕ) : ZMod M) = cyclotomicAddParam M ζ a (k : ZMod M) := by
  have hmod : ∀ m : ℕ, ζ ^ (m % M) = ζ ^ m := fun m => by
    conv_rhs => rw [← Nat.div_add_mod m M]
    rw [pow_add, pow_mul, hζ, one_pow, one_mul]
  refine ⟨by simp [cyclotomicAddParam], ?_, by simp [cyclotomicAddParam]⟩
  simp only [cyclotomicAddParam, mul_add, ZMod.val_add]
  rw [hmod, pow_add]

/-- Cyclotomic `ℤ[ζ]`-integrality of `cyclotomicAddParam` and its Eisenstein divisor modes. -/
theorem cyclotomicAddParam_divisorCoeff_mem_adjoin_int (M w : ℕ) (ζ : ℂ) (a b : ZMod M) (n : ℕ) :
    cyclotomicAddParam M ζ a b ∈ Algebra.adjoin ℤ ({ζ} : Set ℂ) ∧
      eisensteinDivisorCoeff M w (cyclotomicAddParam M ζ a) (cyclotomicAddParam M ζ b) n ∈
        Algebra.adjoin ℤ ({ζ} : Set ℂ) := by
  have hmem : ∀ c x : ZMod M, cyclotomicAddParam M ζ c x ∈ Algebra.adjoin ℤ ({ζ} : Set ℂ) :=
    fun _ _ => Subalgebra.pow_mem _ (Algebra.self_mem_adjoin_singleton ℤ ζ) _
  exact ⟨hmem a b, (eisensteinDivisorCoeff_rescale_and_subring M 1 w
    (Algebra.adjoin ℤ ({ζ} : Set ℂ)).toSubring (1 : MulChar (ZMod M) ℂ) _ _
    (hmem a) (hmem b) n).2⟩

/-! ### 2. Polynomial-in-`Y` Nearly Holomorphic `q`-Expansions, Kato Stabilization, and `δ_w` -/

/-- Depth filtration `F_{j, n} = 0` for `j > d` on bivariate expansions `∑ F_{j, n} Y^j q^n`. -/
def IsNearlyHolDepthLE (d : ℕ) (F : ℕ → ℕ → ℂ) : Prop := ∀ j n : ℕ, d < j → F j n = 0

/-- Upward monotonicity of the depth filtration `IsNearlyHolDepthLE`. -/
theorem isNearlyHolDepthLE_mono {d₁ d₂ : ℕ} {F : ℕ → ℕ → ℂ} (hd : d₁ ≤ d₂)
    (hF : IsNearlyHolDepthLE d₁ F) : IsNearlyHolDepthLE d₂ F :=
  fun j n hj => hF j n (lt_of_le_of_lt hd hj)

/-- Cuspidality predicate `F j 0 = 0` for all `j` on bivariate expansions. -/
def IsCuspidalNearlyHol (F : ℕ → ℕ → ℂ) : Prop := ∀ j : ℕ, F j 0 = 0

/-- Canonical inclusion of a pure holomorphic `q`-expansion `f : ℕ → ℂ` as the `Y^0`-slice. -/
def embedHolomorphic (f : ℕ → ℂ) : ℕ → ℕ → ℂ := fun j n => if j = 0 then f n else 0

/-- Evaluation of `embedHolomorphic` at `Y^0`. -/
@[scoped simp]
theorem embedHolomorphic_zero (f : ℕ → ℂ) (n : ℕ) : embedHolomorphic f 0 n = f n := rfl

/-- Depth-`≤ d` property and cuspidality preservation of `embedHolomorphic`. -/
theorem embedHolomorphic_depth_and_cuspidal (d : ℕ) {f : ℕ → ℂ} (hf : f 0 = 0) :
    IsNearlyHolDepthLE d (embedHolomorphic f) ∧ IsCuspidalNearlyHol (embedHolomorphic f) := by
  refine ⟨fun j _ hj => ?_, fun j => ?_⟩
  · cases j with
    | zero => omega
    | succ _ => rfl
  · cases j with
    | zero => exact hf
    | succ _ => rfl

/-- Basis monomial `Y^{j₀} q^{n₀}` in formal polynomial-in-`Y` `q`-expansions. -/
def yqMonomial (j₀ n₀ : ℕ) : ℕ → ℕ → ℂ := fun j n => if j = j₀ ∧ n = n₀ then 1 else 0

/-- Diagonal normalization, depth bound (`j₀ ≤ d`), and cuspidality (`1 ≤ n₀`) of `yqMonomial`. -/
theorem yqMonomial_depth_and_cuspidal {j₀ d n₀ : ℕ} (hj : j₀ ≤ d) (hn : 1 ≤ n₀) :
    yqMonomial j₀ n₀ j₀ n₀ = 1 ∧
      IsNearlyHolDepthLE d (yqMonomial j₀ n₀) ∧ IsCuspidalNearlyHol (yqMonomial j₀ n₀) := by
  refine ⟨by simp [yqMonomial], fun j _ hgt => ?_, fun _ => ?_⟩
  · have hne : j ≠ j₀ := by omega
    simp [yqMonomial, hne]
  · have hne : 0 ≠ n₀ := by omega
    simp [yqMonomial, hne]

/-- Weight-`2` non-holomorphic `Y = (4 π Im τ)⁻¹` anomaly coefficient `A_M(χα, χβ)`. -/
noncomputable def eisensteinAnomalyCoeff (M w : ℕ) (χα χβ : ZMod M → ℂ) : ℂ :=
  if w = 2 then periodicMean M χα * periodicMean M χβ else 0

/-- Vanishing of `eisensteinAnomalyCoeff` away from weight `w = 2` or for nontrivial `χα ≠ 1`. -/
theorem eisensteinAnomalyCoeff_vanishing (M w : ℕ) (hw : w ≠ 2) (χα : MulChar (ZMod M) ℂ)
    (hα : χα ≠ 1) (χ₁ χ₂ : ZMod M → ℂ) :
    eisensteinAnomalyCoeff M w χ₁ χ₂ = 0 ∧
      eisensteinAnomalyCoeff M 2 (fun x => χα x) χ₂ = 0 :=
  ⟨by simp [eisensteinAnomalyCoeff, hw],
    by simp [eisensteinAnomalyCoeff,
      (periodicMean_coprime_and_mulChar (Nat.coprime_one_left M) χ₁ χα).2 hα]⟩

/-- Full real-analytic Eisenstein `(Y^j q^n)`-expansion `E^{(w)}(χα, χβ)`. -/
noncomputable def eisensteinNearlyHol (M w : ℕ) (χα χβ : ZMod M → ℂ) : ℕ → ℕ → ℂ
  | 0, 0 => eisensteinConstTerm M w χα χβ
  | 0, n + 1 => eisensteinDivisorCoeff M w χα χβ (n + 1)
  | 1, 0 => eisensteinAnomalyCoeff M w χα χβ
  | 1, _ + 1 | _ + 2, _ => 0

/-- Every real-analytic Eisenstein expansion has depth `≤ 1`, and depth `0` when `w ≠ 2`. -/
theorem isNearlyHolDepthLE_eisensteinNearlyHol (M w : ℕ) (χα χβ : ZMod M → ℂ) :
    IsNearlyHolDepthLE 1 (eisensteinNearlyHol M w χα χβ) ∧
      (w ≠ 2 → IsNearlyHolDepthLE 0 (eisensteinNearlyHol M w χα χβ)) := by
  refine ⟨fun j _ hj => ?_, fun hw j n hj => ?_⟩
  · match j with
    | 0 | 1 => omega
    | _ + 2 => rfl
  · match j, n with
    | 0, _ => omega
    | 1, 0 => simp [eisensteinNearlyHol, eisensteinAnomalyCoeff, hw]
    | 1, _ + 1 | _ + 2, _ => rfl

/-- Kato's `c`-stabilized anomaly `c^2 A_M(χα, χβ) - c^w A_M(c • χα, χβ)`. -/
noncomputable def cStabilizedAnomalyCoeff (M c w : ℕ) (χα χβ : ZMod M → ℂ) : ℂ :=
  (c : ℂ) ^ 2 * eisensteinAnomalyCoeff M w χα χβ -
    (c : ℂ) ^ w * eisensteinAnomalyCoeff M w (rescaleParam M c χα) χβ

/-- Kato's `c`-stabilized Eisenstein expansion `c^2 E^{(w)}(χα, χβ) - c^w E^{(w)}(c • χα, χβ)`. -/
noncomputable def cStabilizedEisenstein (M c w : ℕ) (χα χβ : ZMod M → ℂ) : ℕ → ℕ → ℂ :=
  fun j n => (c : ℂ) ^ 2 * eisensteinNearlyHol M w χα χβ j n -
    (c : ℂ) ^ w * eisensteinNearlyHol M w (rescaleParam M c χα) χβ j n

/-- **Kato's `c`-Stabilized Anomaly Cancellation & Holomorphicity** when `Nat.Coprime c M`. -/
theorem cStabilizedEisenstein_coprime_holomorphic {M c : ℕ} (hc : Nat.Coprime c M) (w : ℕ)
    (χα χβ : ZMod M → ℂ) :
    cStabilizedAnomalyCoeff M c w χα χβ = 0 ∧
      IsNearlyHolDepthLE 0 (cStabilizedEisenstein M c w χα χβ) := by
  have hanom : cStabilizedAnomalyCoeff M c w χα χβ = 0 := by
    by_cases hw : w = 2
    · subst hw
      simp only [cStabilizedAnomalyCoeff, eisensteinAnomalyCoeff, ↓reduceIte,
        (periodicMean_coprime_and_mulChar hc χα 1).1]
      ring
    · simp [cStabilizedAnomalyCoeff, eisensteinAnomalyCoeff, hw]
  refine ⟨hanom, fun j n hj => ?_⟩
  match j, n with
  | 0, _ => omega
  | 1, 0 => exact hanom
  | 1, _ + 1 | _ + 2, _ => simp [cStabilizedEisenstein, eisensteinNearlyHol]

/-- **Deligne–Ribet–Kato Euler Smoothing Factor** `(c^2 - c^w χα(c))` on `MulChar` modes. -/
theorem cStabilizedEisenstein_mulChar_zero_slice (M c w : ℕ) (hw : 1 ≤ w)
    (χα : MulChar (ZMod M) ℂ) (χβ : ZMod M → ℂ) (n : ℕ) :
    cStabilizedEisenstein M c w (fun x => χα x) χβ 0 n =
      ((c : ℂ) ^ 2 - (c : ℂ) ^ w * χα (c : ZMod M)) *
        eisensteinNearlyHol M w (fun x => χα x) χβ 0 n := by
  cases n with
  | zero =>
    simp only [cStabilizedEisenstein, eisensteinNearlyHol,
      (eisensteinConstTerm_negParam_and_rescale M c w hw χα χβ χβ).2]
    ring
  | succ m =>
    simp only [cStabilizedEisenstein, eisensteinNearlyHol,
      (eisensteinDivisorCoeff_rescale_and_subring M c w ⊤ χα (fun _ => 0) χβ
        (fun _ => trivial) (fun _ => trivial) (m + 1)).1]
    ring

/-- Cyclotomic integrality (`n ≥ 1` in `ℤ[ζ]`) and rationality (`n = 0` in `ℚ[ζ]`). -/
theorem cStabilizedEisenstein_mem_cyclotomic (M c w : ℕ) (ζ : ℂ) (χα χβ : ZMod M → ℂ)
    (hα : ∀ x, χα x ∈ Algebra.adjoin ℤ ({ζ} : Set ℂ))
    (hβ : ∀ x, χβ x ∈ Algebra.adjoin ℤ ({ζ} : Set ℂ)) (n : ℕ) :
    cStabilizedEisenstein M c w χα χβ 0 (n + 1) ∈ Algebra.adjoin ℤ ({ζ} : Set ℂ) ∧
      cStabilizedEisenstein M c w χα χβ 0 0 ∈ Algebra.adjoin ℚ ({ζ} : Set ℂ) := by
  let Rℤ := (Algebra.adjoin ℤ ({ζ} : Set ℂ)).toSubring
  let Aℚ := Algebra.adjoin ℚ ({ζ} : Set ℂ)
  let ψ : MulChar (ZMod M) ℂ := 1
  have hZQ : ∀ z : ℂ, z ∈ Algebra.adjoin ℤ ({ζ} : Set ℂ) → z ∈ Aℚ := fun z hz => by
    refine Algebra.adjoin_induction (fun _ hx => Algebra.subset_adjoin hx) (fun r => ?_)
      (fun _ _ _ _ hx hy => Aℚ.add_mem hx hy) (fun _ _ _ _ hx hy => Aℚ.mul_mem hx hy) hz
    rw [show algebraMap ℤ ℂ r = algebraMap ℚ ℂ (r : ℚ) by simp]
    exact Aℚ.algebraMap_mem _
  exact ⟨Rℤ.sub_mem
      (Rℤ.mul_mem (Rℤ.pow_mem (natCast_mem Rℤ c) 2)
        (eisensteinDivisorCoeff_rescale_and_subring M 1 w Rℤ ψ χα χβ hα hβ (n + 1)).2)
      (Rℤ.mul_mem (Rℤ.pow_mem (natCast_mem Rℤ c) w)
        (eisensteinDivisorCoeff_rescale_and_subring M 1 w Rℤ ψ (rescaleParam M c χα) χβ
          (fun _ => hα _) hβ (n + 1)).2),
    Aℚ.sub_mem
      (Aℚ.mul_mem (Aℚ.pow_mem (Aℚ.natCast_mem c) 2)
        (genBernoulli_and_constTerm_mem_subalgebra M w Aℚ χα χα χβ
          (fun x => hZQ _ (hα x)) (fun x => hZQ _ (hα x)) (fun x => hZQ _ (hβ x))).2)
      (Aℚ.mul_mem (Aℚ.pow_mem (Aℚ.natCast_mem c) w)
        (genBernoulli_and_constTerm_mem_subalgebra M w Aℚ χα (rescaleParam M c χα) χβ
          (fun x => hZQ _ (hα x)) (fun _ => hZQ _ (hα _)) (fun x => hZQ _ (hβ x))).2)⟩

/-- Cauchy bivariate `(Y, q)`-product `(F ⋆ G)_{j, n}` on polynomial-in-`Y` `q`-expansions. -/
noncomputable def nearlyHolMul (F G : ℕ → ℕ → ℂ) : ℕ → ℕ → ℂ :=
  fun j n => ∑ jj ∈ Finset.antidiagonal j, ∑ nn ∈ Finset.antidiagonal n, F jj.1 nn.1 * G jj.2 nn.2

/-- Commutativity and multiplicative unit `yqMonomial 0 0` of `nearlyHolMul`. -/
theorem nearlyHolMul_comm_and_unit (F G : ℕ → ℕ → ℂ) :
    nearlyHolMul F G = nearlyHolMul G F ∧ nearlyHolMul (yqMonomial 0 0) F = F := by
  refine ⟨?_, ?_⟩
  · funext j n
    simp only [nearlyHolMul]
    rw [← Finset.Nat.sum_antidiagonal_swap]
    refine Finset.sum_congr rfl fun _ _ => ?_
    rw [← Finset.Nat.sum_antidiagonal_swap]
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  · funext j n
    simp only [nearlyHolMul, yqMonomial]
    rw [Finset.sum_eq_single (0, j)]
    · rw [Finset.sum_eq_single (0, n)]
      · simp
      · intro nn hnn hne
        rw [Finset.mem_antidiagonal] at hnn
        simp [show ¬ nn.1 = 0 from fun h1 => hne (Prod.ext h1 (by omega))]
      · exact fun hnot => absurd (Finset.mem_antidiagonal.mpr (Nat.zero_add n)) hnot
    · intro jj hjj hne
      rw [Finset.mem_antidiagonal] at hjj
      simp [show ¬ jj.1 = 0 from fun h1 => hne (Prod.ext h1 (by omega))]
    · exact fun hnot => absurd (Finset.mem_antidiagonal.mpr (Nat.zero_add j)) hnot

/-- Depth additivity `d₁ + d₂` and cuspidal ideal property of `nearlyHolMul`. -/
theorem nearlyHolMul_depth_and_cuspidal {d₁ d₂ : ℕ} {F G C : ℕ → ℕ → ℂ}
    (hF : IsNearlyHolDepthLE d₁ F) (hG : IsNearlyHolDepthLE d₂ G) (hC : IsCuspidalNearlyHol C) :
    IsNearlyHolDepthLE (d₁ + d₂) (nearlyHolMul F G) ∧ IsCuspidalNearlyHol (nearlyHolMul C G) := by
  refine ⟨fun j n hj => Finset.sum_eq_zero fun jj hjj => ?_, fun j => ?_⟩
  · rw [Finset.mem_antidiagonal] at hjj
    by_cases h1 : d₁ < jj.1
    · simp [hF jj.1 _ h1]
    · simp [hG jj.2 _ (by omega : d₂ < jj.2)]
  · simp only [nearlyHolMul, Finset.Nat.antidiagonal_zero, Finset.sum_singleton]
    exact Finset.sum_eq_zero fun jj _ => by simp [hC jj.1]

/-- Formal Maass–Shimura operator `δ_w`: `Y^j q^n ↦ n Y^j q^n + (j - w) Y^{j + 1} q^n`. -/
noncomputable def maassRaise (w : ℕ) (F : ℕ → ℕ → ℂ) : ℕ → ℕ → ℂ
  | 0, n => (n : ℂ) * F 0 n
  | j + 1, n => (n : ℂ) * F (j + 1) n + ((j : ℂ) - (w : ℂ)) * F j n

/-- `Y^0`-slice evaluation `(δ_w F)_{0, n} = n F_{0, n}`. -/
@[scoped simp]
theorem maassRaise_zero_deg (w : ℕ) (F : ℕ → ℕ → ℂ) (n : ℕ) :
    maassRaise w F 0 n = (n : ℂ) * F 0 n := rfl

/-- `Y^{j + 1}`-slice evaluation of `maassRaise`. -/
@[scoped simp]
theorem maassRaise_succ_deg (w : ℕ) (F : ℕ → ℕ → ℂ) (j n : ℕ) :
    maassRaise w F (j + 1) n = (n : ℂ) * F (j + 1) n + ((j : ℂ) - (w : ℂ)) * F j n := rfl

/-- `ℂ`-linearity of the Maass–Shimura operator `maassRaise`. -/
theorem maassRaise_linear (w : ℕ) (c : ℂ) (F G : ℕ → ℕ → ℂ) :
    maassRaise w (fun j n => F j n + G j n) =
        (fun j n => maassRaise w F j n + maassRaise w G j n) ∧
      maassRaise w (fun j n => c * F j n) = fun j n => c * maassRaise w F j n := by
  have hlin : ∀ a b : ℂ, maassRaise w (fun j n => a * F j n + b * G j n) =
      fun j n => a * maassRaise w F j n + b * maassRaise w G j n := fun a b => by
    funext j n
    cases j with
    | zero =>
      simp only [maassRaise]
      ring
    | succ _ =>
      simp only [maassRaise]
      ring
  exact ⟨by simpa [one_mul] using hlin 1 1, by simpa [zero_mul, add_zero] using hlin c 0⟩

/-- Explicit monomial action of `δ_w` and constant-mode vanishing of `δ_0`. -/
theorem maassRaise_yqMonomial_and_zero_vanishing (w j₀ n₀ j n : ℕ) (F : ℕ → ℕ → ℂ) (f : ℕ → ℂ) :
    maassRaise w (yqMonomial j₀ n₀) j n =
        (n₀ : ℂ) * yqMonomial j₀ n₀ j n + ((j₀ : ℂ) - (w : ℂ)) * yqMonomial (j₀ + 1) n₀ j n ∧
      maassRaise 0 F 0 0 = 0 ∧ maassRaise 0 (embedHolomorphic f) j 0 = 0 := by
  refine ⟨?_, by simp [maassRaise], ?_⟩
  · cases j with
    | zero =>
      simp only [maassRaise, yqMonomial]
      by_cases h : 0 = j₀ ∧ n = n₀
      · rcases h with ⟨rfl, rfl⟩
        simp
      · simp [h]
    | succ m =>
      simp only [maassRaise, yqMonomial]
      by_cases hn : n = n₀
      · subst hn
        by_cases hm1 : m + 1 = j₀
        · simp [← hm1]
        · by_cases hm0 : m = j₀
          · simp [hm0]
          · simp [hm1, hm0]
      · simp [hn]
  · match j with
    | 0 => simp [maassRaise]
    | 1 => simp [maassRaise, embedHolomorphic]
    | _ + 2 => simp [maassRaise, embedHolomorphic]

/-- `maassRaise` increases nearly holomorphic depth by at most `1`, and preserves cuspidality. -/
theorem isNearlyHolDepthLE_and_cuspidal_maassRaise {d : ℕ} (w : ℕ) {F : ℕ → ℕ → ℂ}
    (hF : IsNearlyHolDepthLE d F) :
    IsNearlyHolDepthLE (d + 1) (maassRaise w F) ∧
      (IsCuspidalNearlyHol F → IsCuspidalNearlyHol (maassRaise w F)) := by
  refine ⟨fun j n hj => ?_, fun hcusp j => ?_⟩
  · cases j with
    | zero => omega
    | succ m => simp [maassRaise, hF (m + 1) n (by omega), hF m n (by omega)]
  · cases j with
    | zero => simp [maassRaise, hcusp 0]
    | succ m => simp [maassRaise, hcusp (m + 1), hcusp m]

/-- **Maass–Shimura Leibniz Rule**: `δ_{w₁ + w₂}(F ⋆ G) = δ_{w₁}(F) ⋆ G + F ⋆ δ_{w₂}(G)`. -/
theorem maassRaise_nearlyHolMul (w₁ w₂ : ℕ) (F G : ℕ → ℕ → ℂ) :
    maassRaise (w₁ + w₂) (nearlyHolMul F G) =
      fun j n => nearlyHolMul (maassRaise w₁ F) G j n + nearlyHolMul F (maassRaise w₂ G) j n := by
  funext j n
  have hnsplit : ∀ a b : ℕ, (n : ℂ) * (∑ nn ∈ Finset.antidiagonal n, F a nn.1 * G b nn.2) =
      (∑ nn ∈ Finset.antidiagonal n, ((nn.1 : ℂ) * F a nn.1) * G b nn.2) +
        ∑ nn ∈ Finset.antidiagonal n, F a nn.1 * ((nn.2 : ℂ) * G b nn.2) := fun a b => by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun nn hnn => ?_
    rw [show (n : ℂ) = (nn.1 : ℂ) + (nn.2 : ℂ) by
      exact_mod_cast (Finset.mem_antidiagonal.mp hnn).symm]
    ring
  have hleft : ∀ (w m : ℕ) (A B : ℕ → ℕ → ℂ), nearlyHolMul (maassRaise w A) B (m + 1) n =
      (∑ jj ∈ Finset.antidiagonal (m + 1),
          ∑ nn ∈ Finset.antidiagonal n, ((nn.1 : ℂ) * A jj.1 nn.1) * B jj.2 nn.2) +
        ∑ ab ∈ Finset.antidiagonal m,
          ∑ nn ∈ Finset.antidiagonal n, (((ab.1 : ℂ) - (w : ℂ)) * A ab.1 nn.1) * B ab.2 nn.2 := by
    intro w m A B
    simp only [nearlyHolMul]
    rw [Finset.Nat.sum_antidiagonal_succ, Finset.Nat.sum_antidiagonal_succ]
    simp only [maassRaise_zero_deg, maassRaise_succ_deg]
    simp_rw [add_mul, Finset.sum_add_distrib]
    ring
  cases j with
  | zero =>
    simp only [nearlyHolMul, Finset.Nat.antidiagonal_zero, Finset.sum_singleton,
      maassRaise_zero_deg]
    exact hnsplit 0 0
  | succ m =>
    rw [maassRaise_succ_deg, hleft w₁ m F G, (nearlyHolMul_comm_and_unit F (maassRaise w₂ G)).1,
      hleft w₂ m G F]
    have hswap : ∀ (k : ℕ) (U V : ℕ → ℕ → ℂ),
        (∑ jj ∈ Finset.antidiagonal k, ∑ nn ∈ Finset.antidiagonal n, U jj.1 nn.1 * V jj.2 nn.2) =
          ∑ jj ∈ Finset.antidiagonal k, ∑ nn ∈ Finset.antidiagonal n,
            V jj.1 nn.1 * U jj.2 nn.2 := fun k U V => by
      rw [← Finset.Nat.sum_antidiagonal_swap]
      refine Finset.sum_congr rfl fun _ _ => ?_
      rw [← Finset.Nat.sum_antidiagonal_swap]
      exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
    simp only [nearlyHolMul]
    simp_rw [Finset.mul_sum (Finset.antidiagonal (m + 1)), hnsplit, Finset.sum_add_distrib]
    have hshift : ((m : ℂ) - ((w₁ + w₂ : ℕ) : ℂ)) *
          (∑ ab ∈ Finset.antidiagonal m, ∑ nn ∈ Finset.antidiagonal n, F ab.1 nn.1 * G ab.2 nn.2) =
        (∑ ab ∈ Finset.antidiagonal m, ∑ nn ∈ Finset.antidiagonal n,
            (((ab.1 : ℂ) - (w₁ : ℂ)) * F ab.1 nn.1) * G ab.2 nn.2) +
          ∑ ab ∈ Finset.antidiagonal m, ∑ nn ∈ Finset.antidiagonal n,
            F ab.1 nn.1 * (((ab.2 : ℂ) - (w₂ : ℂ)) * G ab.2 nn.2) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun ab hab => ?_
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun _ _ => ?_
      rw [show (m : ℂ) = (ab.1 : ℂ) + (ab.2 : ℂ) by
        exact_mod_cast (Finset.mem_antidiagonal.mp hab).symm, Nat.cast_add]
      ring
    rw [hshift, hswap (m + 1) (fun a b => (b : ℂ) * G a b) F,
      hswap m (fun a b => ((a : ℂ) - (w₂ : ℂ)) * G a b) F]
    ring

/-- Iterated Maass–Shimura operator `δ_w^{[r]} = δ_{w + 2r - 2} ∘ ⋯ ∘ δ_{w + 2} ∘ δ_w`. -/
noncomputable def maassRaiseIter (w : ℕ) : ℕ → (ℕ → ℕ → ℂ) → ℕ → ℕ → ℂ
  | 0, F => F
  | r + 1, F => maassRaise (w + 2 * r) (maassRaiseIter w r F)

/-- Cocycle composition `δ_w^{[r₁ + r₂]} = δ_{w + 2r₁}^{[r₂]} ∘ δ_w^{[r₁]}` and depth bound. -/
theorem maassRaiseIter_comp_and_depth (w r₁ r₂ d : ℕ) (F : ℕ → ℕ → ℂ)
    (hF : IsNearlyHolDepthLE d F) :
    maassRaiseIter w (r₁ + r₂) F = maassRaiseIter (w + 2 * r₁) r₂ (maassRaiseIter w r₁ F) ∧
      IsNearlyHolDepthLE (d + r₁) (maassRaiseIter w r₁ F) := by
  refine ⟨?_, ?_⟩
  · induction r₂ with
    | zero => rfl
    | succ m ih =>
      rw [← add_assoc, maassRaiseIter, maassRaiseIter, ih,
        show w + 2 * (r₁ + m) = w + 2 * r₁ + 2 * m by omega]
  · induction r₁ with
    | zero => simpa [maassRaiseIter] using hF
    | succ m ih =>
      rw [← add_assoc]
      exact (isNearlyHolDepthLE_and_cuspidal_maassRaise (w + 2 * m) ih).1

/-- **Shimura–Kato Rising-Factorial Formula for `δ_w^{[r]}`** on embedded holomorphic expansions. -/
theorem maassRaiseIter_embedHolomorphic_eq_ascPochhammer (w r j n : ℕ) (f : ℕ → ℂ) :
    maassRaiseIter w r (embedHolomorphic f) j n =
      if j ≤ r then (-1 : ℂ) ^ j * (choose r j : ℂ) *
        (ascPochhammer ℂ j).eval ((w + (r - j) : ℕ) : ℂ) * (n : ℂ) ^ (r - j) * f n
      else 0 := by
  induction r generalizing j with
  | zero =>
    cases j with
    | zero => simp [maassRaiseIter, embedHolomorphic]
    | succ _ => simp [maassRaiseIter, embedHolomorphic]
  | succ r ih =>
    simp only [maassRaiseIter]
    cases j with
    | zero =>
      simp [maassRaise, ih 0, pow_succ']
      ring
    | succ m =>
      rw [maassRaise_succ_deg, ih (m + 1), ih m]
      by_cases hm1 : m + 1 ≤ r
      · have hm0 : m ≤ r := by omega
        have hms : m + 1 ≤ r + 1 := by omega
        simp only [hm1, hm0, hms, ↓reduceIte]
        have hsub1 : r + 1 - (m + 1) = r - m := by omega
        have hsub2 : r - m = (r - (m + 1)) + 1 := by omega
        rw [hsub1]
        set P : ℂ := (ascPochhammer ℂ m).eval ((w + (r - m) : ℕ) : ℂ)
        set a : ℂ := ((w + (r - (m + 1)) : ℕ) : ℂ)
        set b : ℂ := ((w + r : ℕ) : ℂ)
        have hpl : (ascPochhammer ℂ (m + 1)).eval a = a * P := by
          rw [ascPochhammer_succ_left, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_comp,
            Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one]
          congr 2
          simp only [a, hsub2]
          push_cast
          ring
        have hpr : (ascPochhammer ℂ (m + 1)).eval ((w + (r - m) : ℕ) : ℂ) = P * b := by
          rw [ascPochhammer_succ_right, Polynomial.eval_mul, Polynomial.eval_add,
            Polynomial.eval_X, Polynomial.eval_natCast]
          exact congrArg (P * ·) (by
            simp only [b]
            exact_mod_cast (show w + (r - m) + m = w + r by omega))
        have hc1 : (choose (r + 1) (m + 1) : ℂ) * ((m : ℂ) + 1) =
            ((r : ℂ) + 1) * (choose r m : ℂ) := by
          exact_mod_cast (by simpa [mul_comm] using (Nat.add_one_mul_choose_eq r m).symm)
        have hc2 : (choose (r + 1) (m + 1) : ℂ) =
            (choose r m : ℂ) + (choose r (m + 1) : ℂ) := by
          exact_mod_cast Nat.choose_succ_succ r m
        have hw1 : a + ((m : ℂ) + 1) = b := by
          simp only [a, b]
          exact_mod_cast (show w + (r - (m + 1)) + (m + 1) = w + r by omega)
        have hw2 : b + (r : ℂ) = ((w + 2 * r : ℕ) : ℂ) := by
          simp only [b]
          exact_mod_cast (show w + r + r = w + 2 * r by omega)
        rw [hc2] at hc1
        have hcomb : (choose r (m + 1) : ℂ) * a -
              (((m : ℂ) - ((w + 2 * r : ℕ) : ℂ)) * (choose r m : ℂ)) =
            (choose (r + 1) (m + 1) : ℂ) * b := by
          rw [hc2, ← hw2]
          linear_combination (choose r (m + 1) : ℂ) * hw1 - hc1
        rw [hpl, hpr, show (n : ℂ) ^ (r - m) = (n : ℂ) * (n : ℂ) ^ (r - (m + 1)) by
          rw [hsub2, pow_succ'], pow_succ (-1 : ℂ)]
        linear_combination -((-1 : ℂ) ^ m * P * (n : ℂ) * (n : ℂ) ^ (r - (m + 1)) * f n) * hcomb
      · by_cases hmr : m = r
        · subst hmr
          simp only [hm1, le_refl, ↓reduceIte, Nat.sub_self, pow_zero, mul_one, mul_zero, zero_add,
            Nat.choose_self, Nat.cast_one]
          rw [Nat.add_zero, ascPochhammer_succ_right, Polynomial.eval_mul, Polynomial.eval_add,
            Polynomial.eval_X, Polynomial.eval_natCast, pow_succ (-1 : ℂ)]
          push_cast
          ring
        · simp [hm1, (show ¬ m ≤ r by omega), (show ¬ m + 1 ≤ r + 1 by omega)]

/-- Explicit rising-factorial formula for `δ_w^{[r]}(q^n)` at Fourier index `n`. -/
theorem maassRaiseIter_qMonomial_coeff (w r j n : ℕ) (hj : j ≤ r) :
    maassRaiseIter w r (yqMonomial 0 n) j n = (-1 : ℂ) ^ j * (choose r j : ℂ) *
      (ascPochhammer ℂ j).eval ((w + (r - j) : ℕ) : ℂ) * (n : ℂ) ^ (r - j) := by
  have hemb : yqMonomial 0 n = embedHolomorphic (fun m => if m = n then 1 else 0) := by
    funext a b
    by_cases ha : a = 0
    · simp [yqMonomial, embedHolomorphic, ha]
    · simp [yqMonomial, embedHolomorphic, ha]
  rw [hemb, maassRaiseIter_embedHolomorphic_eq_ascPochhammer]
  simp [hj]

/-! ### 3. Sturm–Shimura–Kato Holomorphic Projection and Rankin–Gamma Petersson Adjointness -/

/-- Gamma-ratio holomorphic projection weight `ω_hol(k, j) = Γ(k - 1 - j) / Γ(k - 1)`. -/
noncomputable def holomorphicProjWeight : ℕ → ℕ → ℂ
  | 0, _ | 1, _ | 2, _ + 1 => 0
  | _ + 2, 0 => 1
  | m + 3, j + 1 => holomorphicProjWeight (m + 2) j * ((m.succ : ℝ)⁻¹ : ℂ)

/-- At `Y`-degree `j = 0` and weight `k ≥ 2`, `holomorphicProjWeight k 0 = 1`. -/
@[scoped simp]
theorem holomorphicProjWeight_zero_right {k : ℕ} (hk : 2 ≤ k) :
    holomorphicProjWeight k 0 = 1 := by
  match k with
  | 0 | 1 => omega
  | 2 | _ + 3 => rfl

/-- Factorial-ratio identity `ω_hol(d + j + 2, j) = d! / (d + j)!` and strict nonvanishing. -/
theorem holomorphicProjWeight_eq_factorial_div (d j : ℕ) :
    holomorphicProjWeight (d + j + 2) j =
        (Nat.factorial d : ℂ) / (Nat.factorial (d + j) : ℂ) ∧
      holomorphicProjWeight (d + j + 2) j ≠ 0 := by
  have hrec : holomorphicProjWeight (d + j + 2) j =
      (Nat.factorial d : ℂ) / (Nat.factorial (d + j) : ℂ) := by
    induction j with
    | zero =>
      rw [holomorphicProjWeight_zero_right (by omega : 2 ≤ d + 0 + 2), Nat.add_zero, div_self]
      exact Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero d)
    | succ j ih =>
      rw [show d + (j + 1) + 2 = (d + j) + 3 by omega, holomorphicProjWeight, ih,
        Nat.add_succ d j, Nat.factorial_succ, Nat.cast_mul, Nat.succ_eq_add_one]
      push_cast
      have h1 : (Nat.factorial (d + j) : ℂ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (d + j))
      have h2 : ((d + j : ℕ) : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (d + j)
      field_simp [h1, h2]
  exact ⟨hrec, hrec ▸ div_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero d))
    (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (d + j)))⟩

/-- Sub-threshold vanishing (`k₀ < j₀ + 2`) and **Euler Gamma-Ratio Identity** (`j + 2 ≤ k`). -/
theorem holomorphicProjWeight_lt_and_mul_gamma {k₀ j₀ k j : ℕ} (hlt : k₀ < j₀ + 2)
    (hjk : j + 2 ≤ k) :
    holomorphicProjWeight k₀ j₀ = 0 ∧
      holomorphicProjWeight k j * Complex.Gamma ((k : ℂ) - 1) =
        Complex.Gamma ((k : ℂ) - 1 - (j : ℂ)) ∧ Complex.Gamma ((k : ℂ) - 1) ≠ 0 := by
  have hzero : ∀ {K J : ℕ}, K < J + 2 → holomorphicProjWeight K J = 0 := by
    intro K J h
    induction J generalizing K with
    | zero =>
      match K with
      | 0 | 1 => rfl
      | _ + 2 => omega
    | succ J ih =>
      match K with
      | 0 | 1 | 2 => rfl
      | m + 3 =>
        simp only [holomorphicProjWeight]
        rw [ih (by omega), zero_mul]
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' hjk
  rw [show d + (j + 2) = d + j + 2 by omega,
    show ((d + j + 2 : ℕ) : ℂ) - 1 - (j : ℂ) = (d : ℂ) + 1 by
      push_cast
      ring,
    show ((d + j + 2 : ℕ) : ℂ) - 1 = ((d + j : ℕ) : ℂ) + 1 by
      push_cast
      ring,
    Complex.Gamma_nat_eq_factorial, Complex.Gamma_nat_eq_factorial,
    (holomorphicProjWeight_eq_factorial_div d j).1]
  have hfac : (Nat.factorial (d + j) : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (d + j))
  exact ⟨hzero hlt, div_mul_cancel₀ _ hfac, hfac⟩

/-- **Falling-Factorial Step Recurrence & Product Identity** for `holomorphicProjWeight`. -/
theorem holomorphicProjWeight_succ_recurrence_and_prod {k j : ℕ} (hjk : j + 2 ≤ k) :
    (j + 3 ≤ k →
        ((k : ℂ) - 2 - (j : ℂ)) * holomorphicProjWeight k (j + 1) = holomorphicProjWeight k j) ∧
      (∏ m ∈ Finset.range j, ((k : ℂ) - 2 - (m : ℂ))) * holomorphicProjWeight k j = 1 := by
  have hstep : ∀ {K J : ℕ}, J + 3 ≤ K →
      ((K : ℂ) - 2 - (J : ℂ)) * holomorphicProjWeight K (J + 1) = holomorphicProjWeight K J := by
    intro K J hJK
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' hJK
    rw [show ((d + (J + 3) : ℕ) : ℂ) - 2 - (J : ℂ) = ((d + 1 : ℕ) : ℂ) by
      push_cast
      ring]
    nth_rw 1 [show d + (J + 3) = d + (J + 1) + 2 by omega]
    rw [show d + (J + 3) = (d + 1) + J + 2 by omega,
      (holomorphicProjWeight_eq_factorial_div d (J + 1)).1,
      (holomorphicProjWeight_eq_factorial_div (d + 1) J).1,
      show d + (J + 1) = d + 1 + J by omega, Nat.factorial_succ d, Nat.cast_mul, mul_div_assoc']
  refine ⟨fun h3 => hstep h3, ?_⟩
  induction j with
  | zero => simp [holomorphicProjWeight_zero_right (by omega : 2 ≤ k)]
  | succ m ih => rw [Finset.prod_range_succ, mul_assoc, hstep (by omega), ih (by omega)]

/-- **Sturm–Shimura–Kato Holomorphic Projection Operator** `Pr_{hol, k, r}`. -/
noncomputable def holomorphicProj (k r : ℕ) (G : ℕ → ℕ → ℂ) (n : ℕ) : ℂ :=
  if n = 0 then 0 else ∑ j ∈ Finset.range (r + 1), (n : ℂ) ^ j * holomorphicProjWeight k j * G j n

/-- Cusp preservation at `n = 0`: `holomorphicProj k r G 0 = 0`. -/
@[scoped simp]
theorem holomorphicProj_zero (k r : ℕ) (G : ℕ → ℕ → ℂ) : holomorphicProj k r G 0 = 0 := rfl

/-- Evaluation of `holomorphicProj` at positive Fourier index `n + 1`. -/
@[scoped simp]
theorem holomorphicProj_succ (k r : ℕ) (G : ℕ → ℕ → ℂ) (n : ℕ) :
    holomorphicProj k r G (n + 1) = ∑ j ∈ Finset.range (r + 1),
      ((n + 1 : ℕ) : ℂ) ^ j * holomorphicProjWeight k j * G j (n + 1) := by simp [holomorphicProj]

/-- `ℂ`-linearity and depth-cutoff invariance of `holomorphicProj`. -/
theorem holomorphicProj_linear_and_depth_eq (k r : ℕ) {r₁ r₂ : ℕ} (hr : r₁ ≤ r₂) (c : ℂ)
    (F G : ℕ → ℕ → ℂ) {G₀ : ℕ → ℕ → ℂ} (hG₀ : IsNearlyHolDepthLE r₁ G₀) :
    holomorphicProj k r (fun j n => F j n + G j n) =
        (fun n => holomorphicProj k r F n + holomorphicProj k r G n) ∧
      holomorphicProj k r (fun j n => c * F j n) = (fun n => c * holomorphicProj k r F n) ∧
      holomorphicProj k r₂ G₀ = holomorphicProj k r₁ G₀ := by
  refine ⟨funext fun n => ?_, funext fun n => ?_, funext fun n => ?_⟩
  · by_cases hn : n = 0
    · simp [holomorphicProj, hn]
    · simp only [holomorphicProj, hn, ↓reduceIte, mul_add, Finset.sum_add_distrib]
  · by_cases hn : n = 0
    · simp [holomorphicProj, hn]
    · simp only [holomorphicProj, hn, ↓reduceIte, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => by ring
  · by_cases hn : n = 0
    · simp [holomorphicProj, hn]
    · simp only [holomorphicProj, hn, ↓reduceIte]
      symm
      refine Finset.sum_subset (Finset.range_mono (by omega)) fun j _ hj₁ => ?_
      rw [Finset.mem_range] at hj₁
      simp [hG₀ j n (by omega)]

/-- **Cuspidality & Idempotency on Purely Holomorphic Cusp Expansions** (`k ≥ 2`). -/
theorem holomorphicProj_embedHolomorphic_and_idem {k : ℕ} (hk : 2 ≤ k) (r : ℕ)
    (f : ℕ → ℂ) (hf0 : f 0 = 0) (G : ℕ → ℕ → ℂ) :
    IsCuspidalNearlyHol (embedHolomorphic (holomorphicProj k r G)) ∧
      holomorphicProj k r (embedHolomorphic f) = f ∧
      holomorphicProj k r (embedHolomorphic (holomorphicProj k r G)) = holomorphicProj k r G := by
  have hfix : ∀ g : ℕ → ℂ, g 0 = 0 → holomorphicProj k r (embedHolomorphic g) = g := fun g hg0 => by
    funext n
    cases n with
    | zero => exact hg0.symm
    | succ m =>
      rw [holomorphicProj_succ, Finset.sum_eq_single 0]
      · simp [embedHolomorphic, holomorphicProjWeight_zero_right hk]
      · intro j _ hj0
        cases j with
        | zero => exact absurd rfl hj0
        | succ _ => simp [embedHolomorphic]
      · simp
  exact ⟨(embedHolomorphic_depth_and_cuspidal 0 (holomorphicProj_zero k r G)).2,
    hfix f hf0, hfix (holomorphicProj k r G) (holomorphicProj_zero k r G)⟩

/-- **Exactness of Holomorphic Projection on Maass–Shimura Derivatives** (`r + 1 + 2 ≤ k`). -/
theorem holomorphicProj_maassRaise_eq_zero {k r : ℕ} (hrk : r + 1 + 2 ≤ k) {H : ℕ → ℕ → ℂ}
    (hH : IsNearlyHolDepthLE r H) : holomorphicProj k (r + 1) (maassRaise (k - 2) H) = 0 := by
  funext n
  cases n with
  | zero => rfl
  | succ d =>
    rw [holomorphicProj_succ, Pi.zero_apply, Finset.sum_range_succ']
    simp only [pow_zero, one_mul, holomorphicProjWeight_zero_right (by omega : 2 ≤ k),
      maassRaise_zero_deg, maassRaise_succ_deg]
    set x : ℂ := ((d + 1 : ℕ) : ℂ)
    set W : ℕ → ℂ := holomorphicProjWeight k
    set δ : ℕ → ℂ := fun m => (m : ℂ) - ((k - 2 : ℕ) : ℂ)
    simp_rw [mul_add, Finset.sum_add_distrib]
    rw [Finset.sum_range_succ (fun m => x ^ (m + 1) * W (m + 1) * (x * H (m + 1) (d + 1))) r,
      hH (r + 1) (d + 1) (by omega), mul_zero, mul_zero, add_zero]
    have hcomb : (∑ m ∈ Finset.range r, x ^ (m + 1) * W (m + 1) * (x * H (m + 1) (d + 1))) +
          x * H 0 (d + 1) = ∑ m ∈ Finset.range (r + 1), x ^ (m + 1) * W m * H m (d + 1) := by
      have hf0 : x * H 0 (d + 1) = x ^ (0 + 1) * W 0 * H 0 (d + 1) := by
        simp [W, holomorphicProjWeight_zero_right (by omega : 2 ≤ k)]
      have hfn : (∑ m ∈ Finset.range r, x ^ (m + 1) * W (m + 1) * (x * H (m + 1) (d + 1))) =
          ∑ m ∈ Finset.range r, x ^ (m + 1 + 1) * W (m + 1) * H (m + 1) (d + 1) := by
        refine Finset.sum_congr rfl fun m _ => ?_
        rw [pow_succ x (m + 1)]
        ring
      rw [hf0, hfn, ← Finset.sum_range_succ' (fun m => x ^ (m + 1) * W m * H m (d + 1)) r]
    rw [add_right_comm, hcomb, ← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun m hm => ?_
    rw [Finset.mem_range] at hm
    have hrec := (holomorphicProjWeight_succ_recurrence_and_prod (by omega : m + 2 ≤ k)).1
      (by omega : m + 3 ≤ k)
    simp only [W, Nat.cast_sub (by omega : 2 ≤ k)]
    linear_combination -(x ^ (m + 1) * H m (d + 1)) * hrec

/-- **Iterated Maass–Shimura Annihilation** (`1 ≤ m`, `w + 2 * m = k`, `d + m + 2 ≤ k`). -/
theorem holomorphicProj_maassRaiseIter_eq_zero {k w d m : ℕ} (hm : 1 ≤ m)
    (hwk : w + 2 * m = k) (hdk : d + m + 2 ≤ k) {H : ℕ → ℕ → ℂ} (hH : IsNearlyHolDepthLE d H) :
    holomorphicProj k (d + m) (maassRaiseIter w m H) = 0 := by
  obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le' hm
  simp only [maassRaiseIter]
  have hd_iter := (maassRaiseIter_comp_and_depth w l 0 d H hH).2
  rw [show w + 2 * l = k - 2 by omega, show d + (l + 1) = (d + l) + 1 by omega]
  exact holomorphicProj_maassRaise_eq_zero (by omega) hd_iter

/-- Explicit cuspidal depth-`0` potential realizing the depth-`1` Hodge–Shimura decomposition. -/
noncomputable def depthOnePotential (k : ℕ) (G : ℕ → ℕ → ℂ) : ℕ → ℕ → ℂ :=
  embedHolomorphic (fun n => if n = 0 then 0 else -holomorphicProjWeight k 1 * G 1 n)

/-- **Depth-`1` Hodge–Shimura Decomposition** (`2 < k`) for cuspidal depth-`≤ 1` expansions. -/
theorem eq_embedHolomorphic_add_maassRaise_potential {k : ℕ} (hk : 2 < k)
    {G : ℕ → ℕ → ℂ} (hdepth : IsNearlyHolDepthLE 1 G) (hcusp : IsCuspidalNearlyHol G) :
    IsNearlyHolDepthLE 0 (depthOnePotential k G) ∧ IsCuspidalNearlyHol (depthOnePotential k G) ∧
      G = fun j n => embedHolomorphic (holomorphicProj k 1 G) j n +
        maassRaise (k - 2) (depthOnePotential k G) j n := by
  obtain ⟨hd0, hc0⟩ := embedHolomorphic_depth_and_cuspidal 0
    (f := fun n => if n = 0 then 0 else -holomorphicProjWeight k 1 * G 1 n) rfl
  refine ⟨hd0, hc0, ?_⟩
  have hrec := (holomorphicProjWeight_succ_recurrence_and_prod (j := 0) (by omega : 2 ≤ k)).1
    (by omega : 3 ≤ k)
  rw [Nat.cast_zero, sub_zero, holomorphicProjWeight_zero_right (by omega : 2 ≤ k)] at hrec
  funext j n
  match j, n with
  | 0, 0 => simp [embedHolomorphic, holomorphicProj_zero, maassRaise, depthOnePotential, hcusp 0]
  | 0, d + 1 =>
    simp only [embedHolomorphic_zero, holomorphicProj_succ, Finset.sum_range_succ,
      Finset.range_zero, Finset.sum_empty, zero_add, pow_zero, pow_one, one_mul,
      holomorphicProjWeight_zero_right (by omega : 2 ≤ k), maassRaise_zero_deg, depthOnePotential,
      Nat.succ_ne_zero, ↓reduceIte]
    ring
  | 1, 0 => simp [embedHolomorphic, maassRaise, depthOnePotential, hcusp 1]
  | 1, d + 1 =>
    simp only [embedHolomorphic, ↓reduceIte, Nat.succ_ne_zero, zero_add, maassRaise_succ_deg,
      depthOnePotential, mul_zero, Nat.cast_zero, zero_sub, Nat.cast_sub (by omega : 2 ≤ k)]
    linear_combination -G 1 (d + 1) * hrec
  | m + 2, n => simp [hdepth (m + 2) n (by omega), embedHolomorphic, maassRaise, depthOnePotential]

/-- Exact Rankin–Gamma Fourier-mode weight `I_{k, j}(n)` for `j + 2 ≤ k` and `n ≥ 1`. -/
noncomputable def nearlyHolRankinWeight : ℕ → ℕ → ℕ → ℝ
  | 0, _, _ | 1, _, _ | _, _, 0 => 0
  | m + 2, 0, d + 1 =>
    (Nat.factorial m : ℝ) * (4 * Real.pi)⁻¹ ^ m.succ * (d.succ : ℝ)⁻¹ ^ m.succ
  | k + 2, j + 1, d + 1 => (4 * Real.pi)⁻¹ * nearlyHolRankinWeight (k + 1) j (d + 1)

private theorem nearlyHolRankinWeight_zero_mode (k j : ℕ) : nearlyHolRankinWeight k j 0 = 0 := by
  match k, j with
  | 0, _ | 1, _ | _ + 2, 0 | _ + 2, _ + 1 => rfl

private theorem nearlyHolRankinWeight_shift (d j m : ℕ) :
    nearlyHolRankinWeight (d + j + 2) j (m + 1) =
      (4 * Real.pi)⁻¹ ^ j * nearlyHolRankinWeight (d + 2) 0 (m + 1) := by
  induction j with
  | zero => simp
  | succ j ih =>
    have hstep : nearlyHolRankinWeight (d + (j + 1) + 2) (j + 1) (m + 1) =
        (4 * Real.pi)⁻¹ * nearlyHolRankinWeight (d + j + 2) j (m + 1) := by
      rw [show d + (j + 1) + 2 = (d + j + 1) + 2 by omega]
      rfl
    rw [hstep, ih, pow_succ']
    ring

/-- Strict positivity of `nearlyHolRankinWeight k j n` for `j + 2 ≤ k` and `1 ≤ n`. -/
theorem nearlyHolRankinWeight_pos {k j n : ℕ} (hjk : j + 2 ≤ k) (hn : 1 ≤ n) :
    0 < nearlyHolRankinWeight k j n := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' hjk
  rw [show d + (j + 2) = d + j + 2 by omega, nearlyHolRankinWeight_shift]
  simp only [nearlyHolRankinWeight]
  positivity

/-- **Lebesgue Euler–Gamma Integral Theorem for `nearlyHolRankinWeight`** over `Set.Ioi (0 : ℝ)`. -/
theorem integral_nearlyHolRankinWeight (d j : ℕ) {n : ℕ} (hn : 1 ≤ n) :
    IntegrableOn
        (fun y : ℝ => (4 * Real.pi)⁻¹ ^ j * (y ^ d * Real.exp (-(4 * Real.pi * (n : ℝ) * y))))
        (Set.Ioi 0) ∧
      (∫ y : ℝ in Set.Ioi 0,
          (4 * Real.pi)⁻¹ ^ j * (y ^ d * Real.exp (-(4 * Real.pi * (n : ℝ) * y)))) =
        nearlyHolRankinWeight (d + j + 2) j n := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  set r : ℝ := 4 * Real.pi * ((m + 1 : ℕ) : ℝ)
  have hr : 0 < r := by positivity
  let g : ℝ → ℝ := fun y => y ^ (((d : ℝ) + 1) - 1) * Real.exp (-(r * y))
  have hcongr : EqOn (fun y : ℝ => y ^ d * Real.exp (-(r * y))) g (Set.Ioi 0) := fun _ _ => by
    simp only [g, add_sub_cancel_right, Real.rpow_natCast]
  have hcomp : IntegrableOn
      (fun x : ℝ => Real.exp (-(r * x)) * (r * x) ^ (((d : ℝ) + 1) - 1)) (Set.Ioi 0) :=
    (integrableOn_Ioi_comp_mul_left_iff
      (fun x : ℝ => Real.exp (-x) * x ^ (((d : ℝ) + 1) - 1)) 0 hr).mpr
      (by simpa [mul_zero] using Real.GammaIntegral_convergent (s := (d : ℝ) + 1) (by positivity))
  have hsc : IntegrableOn
      (fun x : ℝ => (r ^ d)⁻¹ * (Real.exp (-(r * x)) * (r * x) ^ (((d : ℝ) + 1) - 1)))
      (Set.Ioi 0) := hcomp.const_mul ((r ^ d)⁻¹)
  have hg_int : IntegrableOn g (Set.Ioi 0) := by
    refine hsc.congr_fun (fun y _ => ?_) measurableSet_Ioi
    simp only [g, add_sub_cancel_right, Real.rpow_natCast]
    rw [mul_pow]
    have hcancel : (r ^ d)⁻¹ * r ^ d = 1 := inv_mul_cancel₀ (pow_ne_zero d hr.ne')
    linear_combination (y ^ d * Real.exp (-(r * y))) * hcancel
  have hbase : IntegrableOn (fun y : ℝ => y ^ d * Real.exp (-(r * y))) (Set.Ioi 0) :=
    hg_int.congr_fun (fun _ hy => (hcongr hy).symm) measurableSet_Ioi
  refine ⟨hbase.const_mul ((4 * Real.pi)⁻¹ ^ j), ?_⟩
  rw [MeasureTheory.integral_const_mul, MeasureTheory.setIntegral_congr_fun measurableSet_Ioi
      hcongr,
    Real.integral_rpow_mul_exp_neg_mul_Ioi (a := (d : ℝ) + 1) (r := r) (by positivity) hr,
    Real.Gamma_nat_eq_factorial d, nearlyHolRankinWeight_shift]
  congr 1
  simp only [nearlyHolRankinWeight]
  rw [show (d : ℝ) + 1 = (d.succ : ℝ) by simp [Nat.succ_eq_add_one], Real.rpow_natCast, one_div,
    show r = (4 * Real.pi) * (m.succ : ℝ) by simp [r, Nat.succ_eq_add_one, mul_assoc], mul_inv,
    mul_pow]
  ring

/-- **Fundamental Rankin–Projection Weight Factorization** (`j + 2 ≤ k`). -/
theorem nearlyHolRankinWeight_eq_mul_holomorphicProjWeight {k j : ℕ} (hjk : j + 2 ≤ k) (n : ℕ) :
    (nearlyHolRankinWeight k j n : ℂ) =
      (nearlyHolRankinWeight k 0 n : ℂ) * (n : ℂ) ^ j * holomorphicProjWeight k j := by
  cases n with
  | zero => simp [nearlyHolRankinWeight_zero_mode]
  | succ m =>
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' hjk
    rw [show d + (j + 2) = d + j + 2 by omega, nearlyHolRankinWeight_shift,
      (holomorphicProjWeight_eq_factorial_div d j).1]
    simp only [nearlyHolRankinWeight]
    push_cast
    set cπ : ℂ := ((4 : ℂ) * (Real.pi : ℂ))⁻¹
    have hfac : (Nat.factorial (d + j) : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (d + j))
    have hm0 : ((m : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero m
    have hpi : cπ ^ j * cπ ^ (d + 1) = cπ ^ (d + j + 1) := by
      rw [← pow_add, show j + (d + 1) = d + j + 1 by omega]
    have hpm : ((m : ℂ) + 1)⁻¹ ^ (d + j + 1) * ((m : ℂ) + 1) ^ j =
        ((m : ℂ) + 1)⁻¹ ^ (d + 1) := by
      rw [show d + j + 1 = (d + 1) + j by omega, pow_add, mul_assoc, ← mul_pow,
        inv_mul_cancel₀ hm0, one_pow, mul_one]
    rw [show cπ ^ j * ((Nat.factorial d : ℂ) * cπ ^ (d + 1) * ((m : ℂ) + 1)⁻¹ ^ (d + 1)) =
        (Nat.factorial d : ℂ) * (cπ ^ j * cπ ^ (d + 1)) * ((m : ℂ) + 1)⁻¹ ^ (d + 1) by ring,
      hpi, ← hpm]
    field_simp [hfac]

/-- `n`-th Fourier mode Rankin–Petersson coefficient pairing between `f` and `G`. -/
noncomputable def peterssonModePair (k r : ℕ) (f : ℕ → ℂ) (G : ℕ → ℕ → ℂ) (n : ℕ) : ℂ :=
  ∑ j ∈ Finset.range (r + 1), conj (f n) * G j n * (nearlyHolRankinWeight k j n : ℂ)

/-- Depth-`0` evaluation of `peterssonModePair` on an embedded holomorphic expansion. -/
@[scoped simp]
theorem peterssonModePair_embedHolomorphic (k : ℕ) (f g : ℕ → ℂ) (n : ℕ) :
    peterssonModePair k 0 f (embedHolomorphic g) n =
      conj (f n) * g n * (nearlyHolRankinWeight k 0 n : ℂ) := by simp [peterssonModePair]

/-- Finite-cutoff Rankin–Gamma Petersson coefficient pairing over Fourier modes `1 ≤ n ≤ N`. -/
noncomputable def nearlyHolPeterssonPair (k r : ℕ) (f : ℕ → ℂ) (G : ℕ → ℕ → ℂ) (N : ℕ) : ℂ :=
  ∑ n ∈ Finset.Icc 1 N, peterssonModePair k r f G n

/-- **Mode-by-Mode & Finite-Cutoff Shimura–Kato Petersson Adjointness** (`r + 2 ≤ k`). -/
theorem peterssonPair_holomorphicProj {k r : ℕ} (hrk : r + 2 ≤ k) (f : ℕ → ℂ)
    (G : ℕ → ℕ → ℂ) (n N : ℕ) :
    peterssonModePair k 0 f (embedHolomorphic (holomorphicProj k r G)) n =
        peterssonModePair k r f G n ∧
      nearlyHolPeterssonPair k 0 f (embedHolomorphic (holomorphicProj k r G)) N =
        nearlyHolPeterssonPair k r f G N := by
  have hmode : ∀ m : ℕ, peterssonModePair k 0 f (embedHolomorphic (holomorphicProj k r G)) m =
      peterssonModePair k r f G m := fun m => by
    cases m with
    | zero => simp [peterssonModePair, nearlyHolRankinWeight_zero_mode]
    | succ d =>
      rw [peterssonModePair_embedHolomorphic, holomorphicProj_succ, Finset.mul_sum, Finset.sum_mul,
        peterssonModePair]
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [Finset.mem_range] at hj
      rw [nearlyHolRankinWeight_eq_mul_holomorphicProjWeight (by omega : j + 2 ≤ k) (d + 1)]
      ring
  exact ⟨hmode n, Finset.sum_congr rfl fun m _ => hmode m⟩

/-- Hermitian symmetry and strict positivity of `nearlyHolPeterssonPair` (`k ≥ 2`). -/
theorem nearlyHolPeterssonPair_hermitian_and_pos {k : ℕ} (hk : 2 ≤ k) (f g : ℕ → ℂ) (N : ℕ) :
    conj (nearlyHolPeterssonPair k 0 f (embedHolomorphic g) N) =
        nearlyHolPeterssonPair k 0 g (embedHolomorphic f) N ∧
      (∀ n ∈ Finset.Icc 1 N, f n ≠ 0 →
        0 < (nearlyHolPeterssonPair k 0 f (embedHolomorphic f) N).re) := by
  refine ⟨?_, fun n₀ hn₀ hfn₀ => ?_⟩
  · simp only [nearlyHolPeterssonPair, peterssonModePair_embedHolomorphic, map_sum, map_mul,
      RingHomCompTriple.comp_apply, RingHom.id_apply, conj_ofReal]
    exact Finset.sum_congr rfl fun _ _ => by ring
  · simp only [nearlyHolPeterssonPair, peterssonModePair_embedHolomorphic, Complex.re_sum]
    have hterm_re : ∀ n : ℕ,
        (conj (f n) * f n * (nearlyHolRankinWeight k 0 n : ℂ)).re =
          Complex.normSq (f n) * nearlyHolRankinWeight k 0 n := fun n => by
      rw [mul_comm (conj (f n)), Complex.mul_conj, ← Complex.ofReal_mul, Complex.ofReal_re]
    simp_rw [hterm_re]
    have hnonneg : ∀ n ∈ Finset.Icc 1 N, 0 ≤ Complex.normSq (f n) * nearlyHolRankinWeight k 0 n :=
      fun n hn => mul_nonneg (Complex.normSq_nonneg _)
        (nearlyHolRankinWeight_pos (by omega : 0 + 2 ≤ k) (Finset.mem_Icc.mp hn).1).le
    exact lt_of_lt_of_le
      (mul_pos (Complex.normSq_pos.mpr hfn₀)
        (nearlyHolRankinWeight_pos (by omega : 0 + 2 ≤ k) (Finset.mem_Icc.mp hn₀).1))
      (Finset.single_le_sum hnonneg hn₀)

/-- **Petersson Uniqueness of Holomorphic Projection** (`r + 2 ≤ k`). -/
theorem eq_holomorphicProj_of_peterssonPair_eq {k r : ℕ} (hrk : r + 2 ≤ k) {h : ℕ → ℂ}
    (hh0 : h 0 = 0) (G : ℕ → ℕ → ℂ)
    (hadj : ∀ (f : ℕ → ℂ) (N : ℕ),
      nearlyHolPeterssonPair k 0 f (embedHolomorphic h) N = nearlyHolPeterssonPair k r f G N) :
    h = holomorphicProj k r G := by
  funext n
  cases n with
  | zero => exact hh0
  | succ d =>
    let f_test : ℕ → ℂ := fun m => if m = d + 1 then 1 else 0
    have hpair := hadj f_test (d + 1)
    rw [← (peterssonPair_holomorphicProj hrk f_test G 0 (d + 1)).2] at hpair
    have heval : ∀ g : ℕ → ℂ, nearlyHolPeterssonPair k 0 f_test (embedHolomorphic g) (d + 1) =
        g (d + 1) * (nearlyHolRankinWeight k 0 (d + 1) : ℂ) := fun g => by
      simp only [nearlyHolPeterssonPair, peterssonModePair_embedHolomorphic]
      rw [Finset.sum_eq_single (d + 1)]
      · simp [f_test]
      · exact fun m _ hm => by simp [f_test, hm]
      · exact fun hnot => absurd (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩) hnot
    rw [heval h, heval (holomorphicProj k r G)] at hpair
    exact mul_right_cancel₀ (Complex.ofReal_ne_zero.mpr
      (nearlyHolRankinWeight_pos (by omega : 0 + 2 ≤ k) (by omega : 1 ≤ d + 1)).ne') hpair

/-- Global infinite-series Rankin–Gamma Petersson pairing, guarded explicitly by `Summable`. -/
noncomputable def nearlyHolPeterssonSeries (k r : ℕ) (f : ℕ → ℂ) (G : ℕ → ℕ → ℂ) : ℂ := by
  classical
  exact if Summable (peterssonModePair k r f G) then ∑' n : ℕ, peterssonModePair k r f G n else 0

/-- **Shimura–Kato Petersson Adjointness (Infinite Series)** under `Summable`. -/
theorem nearlyHolPeterssonSeries_holomorphicProj {k r : ℕ} (hrk : r + 2 ≤ k) (f : ℕ → ℂ)
    (G : ℕ → ℕ → ℂ) (hsum : Summable (peterssonModePair k r f G)) :
    Summable (peterssonModePair k 0 f (embedHolomorphic (holomorphicProj k r G))) ∧
      nearlyHolPeterssonSeries k 0 f (embedHolomorphic (holomorphicProj k r G)) =
        nearlyHolPeterssonSeries k r f G ∧
      nearlyHolPeterssonSeries k r f G = ∑' n : ℕ, peterssonModePair k r f G n := by
  have hfun : peterssonModePair k 0 f (embedHolomorphic (holomorphicProj k r G)) =
      peterssonModePair k r f G := funext fun n => (peterssonPair_holomorphicProj hrk f G n 0).1
  refine ⟨hfun ▸ hsum, ?_, by simp only [nearlyHolPeterssonSeries, hsum, ↓reduceIte]⟩
  unfold nearlyHolPeterssonSeries
  rw [hfun]

/-- **Finite-Cutoff & Infinite-Series Orthogonality to Maass–Shimura Derivatives** (`r + 3 ≤ k`). -/
theorem nearlyHolPetersson_maassRaise_eq_zero {k r : ℕ} (hrk : r + 1 + 2 ≤ k) (f : ℕ → ℂ)
    {H : ℕ → ℕ → ℂ} (hH : IsNearlyHolDepthLE r H) (N : ℕ) :
    nearlyHolPeterssonPair k (r + 1) f (maassRaise (k - 2) H) N = 0 ∧
      Summable (peterssonModePair k (r + 1) f (maassRaise (k - 2) H)) ∧
      nearlyHolPeterssonSeries k (r + 1) f (maassRaise (k - 2) H) = 0 := by
  have hmode : peterssonModePair k (r + 1) f (maassRaise (k - 2) H) = fun _ => 0 := by
    funext n
    rw [← (peterssonPair_holomorphicProj (by omega : (r + 1) + 2 ≤ k) f _ n 0).1,
      holomorphicProj_maassRaise_eq_zero hrk hH]
    simp
  have hsum0 : Summable (fun _ : ℕ => (0 : ℂ)) := summable_zero
  refine ⟨by simp [nearlyHolPeterssonPair, hmode], hmode ▸ hsum0, ?_⟩
  unfold nearlyHolPeterssonSeries
  rw [hmode]
  simp only [hsum0, ↓reduceIte, tsum_zero]

/-! ### 4. Closed Ground Evaluations and Genuine Sharpness Obstructions -/

/-- Closed `0`-binder ground table of `holomorphicProjWeight` at weights `k = 4` and `k = 6`. -/
theorem holomorphicProjWeight_four_six_ground :
    holomorphicProjWeight 4 1 = (1 : ℂ) / 2 ∧ holomorphicProjWeight 6 1 = (1 : ℂ) / 4 ∧
      holomorphicProjWeight 6 2 = (1 : ℂ) / 12 := by
  have h41 := (holomorphicProjWeight_eq_factorial_div 1 1).1
  have h61 := (holomorphicProjWeight_eq_factorial_div 3 1).1
  have h62 := (holomorphicProjWeight_eq_factorial_div 2 2).1
  norm_num [Nat.factorial] at h41 h61 h62
  exact ⟨h41, h61, h62⟩

/-- Closed `0`-binder ground table of `holomorphicProjWeight` at Ramanujan weight `k = 12`. -/
theorem holomorphicProjWeight_twelve_ground :
    holomorphicProjWeight 12 1 = (1 : ℂ) / 10 ∧ holomorphicProjWeight 12 2 = (1 : ℂ) / 90 := by
  have h121 := (holomorphicProjWeight_eq_factorial_div 9 1).1
  have h122 := (holomorphicProjWeight_eq_factorial_div 8 2).1
  norm_num [Nat.factorial] at h121 h122
  exact ⟨h121, h122⟩

/-- Closed `0`-binder shift `δ_2(q) = q - 2 Y q` and annihilation `Pr_{hol, 4, 1}(δ_2(q)) = 0`. -/
theorem maassRaise_two_q_and_proj_four_ground :
    maassRaise 2 (yqMonomial 0 1) 0 1 = 1 ∧ maassRaise 2 (yqMonomial 0 1) 1 1 = -2 ∧
      holomorphicProj 4 1 (maassRaise 2 (yqMonomial 0 1)) = 0 :=
  ⟨by simp [maassRaise, yqMonomial], by simp [maassRaise, yqMonomial],
    holomorphicProj_maassRaise_eq_zero (k := 4) (r := 0) (by omega)
      (yqMonomial_depth_and_cuspidal (le_refl 0) (le_refl 1)).2.1⟩

/-- Closed `0`-binder Kato `c = 2, 3` weight-`2` anomaly cancellation at level `M = 5`. -/
theorem cStabilizedAnomalyCoeff_five_two_three_ground :
    eisensteinAnomalyCoeff 5 2 (fun _ => (1 : ℂ)) (fun _ => (1 : ℂ)) = 1 ∧
      cStabilizedAnomalyCoeff 5 2 2 (fun _ => (1 : ℂ)) (fun _ => (1 : ℂ)) = 0 ∧
      cStabilizedAnomalyCoeff 5 3 2 (fun _ => (1 : ℂ)) (fun _ => (1 : ℂ)) = 0 :=
  ⟨by simp [eisensteinAnomalyCoeff,
      (periodicMean_const_one_and_negParam (by omega : 1 ≤ 5) (fun _ => (1 : ℂ))).1],
    (cStabilizedEisenstein_coprime_holomorphic (by decide : Nat.Coprime 2 5) 2 _ _).1,
    (cStabilizedEisenstein_coprime_holomorphic (by decide : Nat.Coprime 3 5) 2 _ _).1⟩

/-- Closed `0`-binder Ramanujan-weight (`k = 12`) Petersson pairing evaluation on
`G = q + 10 Y q + 90 Y^2 q` against `f = q`. -/
theorem ramanujan_twelve_petersson_ground :
    holomorphicProj 12 2
        (fun j n => yqMonomial 0 1 j n + 10 * yqMonomial 1 1 j n + 90 * yqMonomial 2 1 j n) 1 = 3 ∧
      nearlyHolPeterssonPair 12 0 (fun n => if n = 1 then 1 else 0)
          (embedHolomorphic (holomorphicProj 12 2 (fun j n =>
            yqMonomial 0 1 j n + 10 * yqMonomial 1 1 j n + 90 * yqMonomial 2 1 j n))) 1 =
        nearlyHolPeterssonPair 12 2 (fun n => if n = 1 then 1 else 0)
          (fun j n => yqMonomial 0 1 j n + 10 * yqMonomial 1 1 j n + 90 * yqMonomial 2 1 j n) 1 ∧
      0 < (nearlyHolPeterssonPair 12 2 (fun n => if n = 1 then 1 else 0) (fun j n =>
          yqMonomial 0 1 j n + 10 * yqMonomial 1 1 j n + 90 * yqMonomial 2 1 j n) 1).re := by
  set G : ℕ → ℕ → ℂ := fun j n =>
    yqMonomial 0 1 j n + 10 * yqMonomial 1 1 j n + 90 * yqMonomial 2 1 j n
  set f : ℕ → ℂ := fun n => if n = 1 then 1 else 0
  obtain ⟨hw1, hw2⟩ := holomorphicProjWeight_twelve_ground
  have hproj1 : holomorphicProj 12 2 G 1 = 3 := by
    change holomorphicProj 12 2 G (0 + 1) = 3
    rw [holomorphicProj_succ]
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, Nat.cast_one,
      one_pow, one_mul, holomorphicProjWeight_zero_right (by omega : 2 ≤ 12), hw1, hw2, G,
      yqMonomial]
    norm_num
  have hadj := (peterssonPair_holomorphicProj (k := 12) (r := 2) (by omega) f G 0 1).2
  refine ⟨hproj1, hadj, ?_⟩
  rw [← hadj]
  simp only [nearlyHolPeterssonPair, Finset.Icc_self, Finset.sum_singleton,
    peterssonModePair_embedHolomorphic, hproj1, f, ↓reduceIte, map_one, one_mul]
  rw [show (3 : ℂ) * (nearlyHolRankinWeight 12 0 1 : ℂ) =
      ((3 * nearlyHolRankinWeight 12 0 1 : ℝ) : ℂ) by
    push_cast
    rfl, Complex.ofReal_re]
  exact mul_pos three_pos (nearlyHolRankinWeight_pos (by omega) (le_refl 1))

/-- **Sharpness Obstruction 1A**: critical weight `k = 2, r = 1` algebraic decomposition failure. -/
theorem critical_weight_two_decomposition_obstruction :
    (¬ ∃ ω₁ : ℂ, ((2 : ℂ) - 2) * ω₁ = 1) ∧
      ¬ ∃ (h : ℕ → ℂ) (H : ℕ → ℕ → ℂ), IsNearlyHolDepthLE 0 H ∧
        yqMonomial 1 1 = fun j n => embedHolomorphic h j n + maassRaise 0 H j n := by
  refine ⟨fun ⟨ω₁, hω⟩ => by norm_num at hω, fun ⟨h, H, hH0, heq⟩ => ?_⟩
  have hval := congr_fun (congr_fun heq 1) 1
  simp [yqMonomial, embedHolomorphic, maassRaise, hH0 1 1 (by omega)] at hval

/-- **Sharpness Obstruction 1B**: critical weight `k = 2, j = 1` Lebesgue `(0, ∞)` divergence. -/
theorem critical_weight_two_not_integrableOn_Ioi :
    ¬ IntegrableOn
      (fun y : ℝ => (4 * Real.pi)⁻¹ * y ^ (-1 : ℝ) * Real.exp (-(4 * Real.pi * y)))
      (Set.Ioi 0) := by
  intro hint
  have hint_Ioo : IntegrableOn
      (fun y : ℝ => (4 * Real.pi)⁻¹ * y ^ (-1 : ℝ) * Real.exp (-(4 * Real.pi * y)))
      (Set.Ioo 0 1) := hint.mono_set Set.Ioo_subset_Ioi_self
  set c : ℝ := (4 * Real.pi)⁻¹ * Real.exp (-(4 * Real.pi))
  have hc_pos : 0 < c := by positivity
  have hmeas : AEStronglyMeasurable (fun y : ℝ => c * y ^ (-1 : ℝ))
      (volume.restrict (Set.Ioo (0 : ℝ) 1)) := by
    refine (((continuousOn_inv₀.mono ?_).const_smul c).aestronglyMeasurable
      measurableSet_Ioo).congr ?_
    · exact fun _ hx => Set.mem_compl_singleton_iff.mpr hx.1.ne'
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with y _
      simp [Real.rpow_neg_one]
  have hdom : IntegrableOn (fun y : ℝ => c * y ^ (-1 : ℝ)) (Set.Ioo 0 1) := by
    refine hint_Ioo.mono' hmeas ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with y hy
    have hy0 : 0 < y := hy.1
    have hy1 : y < 1 := hy.2
    have hexp : Real.exp (-(4 * Real.pi)) ≤ Real.exp (-(4 * Real.pi * y)) :=
      Real.exp_le_exp.mpr (by nlinarith [Real.pi_pos])
    have hyn : 0 ≤ y ^ (-1 : ℝ) := Real.rpow_nonneg hy0.le (-1)
    rw [Real.norm_of_nonneg (by positivity)]
    calc
      c * y ^ (-1 : ℝ) = (4 * Real.pi)⁻¹ * y ^ (-1 : ℝ) * Real.exp (-(4 * Real.pi)) := by ring
      _ ≤ (4 * Real.pi)⁻¹ * y ^ (-1 : ℝ) * Real.exp (-(4 * Real.pi * y)) := by gcongr
  have hsc : IntegrableOn (fun y : ℝ => c⁻¹ * (c * y ^ (-1 : ℝ))) (Set.Ioo 0 1) :=
    hdom.const_mul c⁻¹
  have hrpow : IntegrableOn (fun y : ℝ => y ^ (-1 : ℝ)) (Set.Ioo 0 1) :=
    hsc.congr_fun (fun y _ => inv_mul_cancel_left₀ hc_pos.ne' (y ^ (-1 : ℝ))) measurableSet_Ioo
  rw [intervalIntegral.integrableOn_Ioo_rpow_iff zero_lt_one] at hrpow
  linarith

/-- **Sharpness Obstruction 2**: unstabilized weight-`2` anomaly & non-coprime `c = 2, M = 4`. -/
theorem untwisted_and_noncoprime_eisenstein_obstruction {M : ℕ} (hM : 2 ≤ M) :
    ¬ IsNearlyHolDepthLE 0 (eisensteinNearlyHol M 2 (fun _ => (1 : ℂ)) (fun _ => (1 : ℂ))) ∧
      cStabilizedAnomalyCoeff 4 2 2
        (fun x : ZMod 4 => if x = 0 then (1 : ℂ) else 0) (fun _ => (1 : ℂ)) = -1 := by
  refine ⟨fun h0 => ?_, ?_⟩
  · have h10 := h0 1 0 (by omega)
    simp only [eisensteinNearlyHol, eisensteinAnomalyCoeff, ↓reduceIte,
      (periodicMean_const_one_and_negParam (by omega : 1 ≤ M) (fun _ => (1 : ℂ))).1,
      mul_one] at h10
    exact one_ne_zero h10
  · let δ₀ : ZMod 4 → ℂ := fun x => if x = 0 then 1 else 0
    have hpm1 := (periodicMean_const_one_and_negParam (by omega : 1 ≤ 4) δ₀).1
    have hpm_raw : periodicMean 4 δ₀ = 1 / 4 := by
      change (((3 + 1 : ℕ) : ℝ)⁻¹ : ℂ) * ∑ x : ZMod 4, δ₀ x = 1 / 4
      rw [Finset.sum_eq_single 0 (fun x _ hx => by simp [δ₀, hx]) (by simp)]
      simp only [δ₀, ↓reduceIte, mul_one]
      push_cast
      norm_num
    have hpm_resc : periodicMean 4 (rescaleParam 4 2 δ₀) = 1 / 2 := by
      change (((3 + 1 : ℕ) : ℝ)⁻¹ : ℂ) * ∑ x : ZMod 4, rescaleParam 4 2 δ₀ x = 1 / 2
      have hc : (Finset.univ.filter fun x : ZMod 4 => ((2 : ℕ) : ZMod 4) * x = 0).card = 2 := by
        decide
      simp only [rescaleParam, δ₀, Finset.sum_boole, hc]
      push_cast
      norm_num
    change cStabilizedAnomalyCoeff 4 2 2 δ₀ (fun _ => (1 : ℂ)) = -1
    unfold cStabilizedAnomalyCoeff eisensteinAnomalyCoeff
    simp only [↓reduceIte, hpm1, hpm_raw, hpm_resc, mul_one]
    norm_num

/-- **Sharpness Obstruction 3**: constant-term `n = 0` boundary non-cuspidality for `2 < k`. -/
theorem constant_term_boundary_obstruction {k : ℕ} (hk : 2 < k) {H : ℕ → ℕ → ℂ}
    (hH00 : H 0 0 ≠ 0) :
    maassRaise (k - 2) H 1 0 = -(((k - 2 : ℕ) : ℂ) * H 0 0) ∧ maassRaise (k - 2) H 1 0 ≠ 0 ∧
      ¬ IsCuspidalNearlyHol (maassRaise (k - 2) H) := by
  have heq : maassRaise (k - 2) H 1 0 = -(((k - 2 : ℕ) : ℂ) * H 0 0) := by
    simp only [maassRaise_succ_deg, Nat.cast_zero, zero_mul, zero_add, zero_sub, neg_mul]
  have hne : maassRaise (k - 2) H 1 0 ≠ 0 := by
    rw [heq, neg_ne_zero]
    exact mul_ne_zero (Nat.cast_ne_zero.mpr (by omega)) hH00
  exact ⟨heq, hne, fun hcusp => hne (hcusp 1)⟩

end NumberTheory.LFunctions.HolomorphicProjK
