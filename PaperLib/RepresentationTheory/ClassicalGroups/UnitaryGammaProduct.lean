/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.CharZero.Defs
public import Mathlib.Algebra.Field.Rat
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.Logic.Equiv.Fin.Basic

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Algebraic Euler-Polynomial and Ten-Axiom Model for Unitary Gamma Factors

This module develops an algebraic and rational model over an arbitrary characteristic-zero field
`K` for the ten-axiom characterization of local $\gamma$-factors (motivated by Lapid–Rallis 2005,
Theorem 4, and Yamana 2014, Sections 4–5), proving uniqueness on globalizable pairs and agreement
with a rational base-change model.

## Main definitions

* `PaperLib.RepresentationTheory.ClassicalGroups.UnitaryGammaProduct.dualSatake`,
  `eulerPoly`, `dualEulerPoly`, `localLFactor`, `unramifiedGamma`, `cayleyRationalParam`
* `charTwistFactor`, `bcSatakeLift`, `parabolicTowerGamma`, `baseChangeGamma`
* `LocalUnitaryRep`, `LocalTwistChar`, `GlobalGammaFamily`, `IsTenAxiomGammaLaw`

## Main results

* `unramifiedGamma_involution`, `unramifiedGamma_selfDual_central`, `cayleyRationalParam_one_sub`
* `eta_pow_choose_two_hyperbolic`, `unramifiedGamma_append`, `parabolicTowerGamma_involution`
* `local_gamma_eq_of_global_product`, `tenAxiom_unitary_gamma_unique`, `unitary_gamma_eq_baseChange`
* `isTenAxiomGammaLaw_ratPair`, `sharpness_drop_global_product`, `sharpness_drop_away_pinning`,
  `sharpness_omit_conjugate_inverse`

## Implementation notes

Sections 1–2 establish exact field-theoretic identities for spherical Euler polynomials,
contragredient duality, unramified local $\gamma$-ratios, binomial-coefficient parity
$\binom{n}{2}$ under additive-character scaling, and parabolic Levi tower multiplicativity.
Sections 3–5 build an abstract algebraic parameter model (`LocalUnitaryRep`, `LocalTwistChar`,
`GlobalGammaFamily`, `baseChangeGamma`) over any characteristic-zero field `K`: analytic
local-field exponentials $q_v^{-s}$, archimedean Artin–Knapp $\Gamma_{\mathbb{C}}$-ratios, and
ramified Tate Gauss sums are represented by degree-1 rational involution proxies
(`cayleyRationalParam`, `rationalLinearShiftRatio`, `rationalScalarShiftRatio`) satisfying the
reflection $s \mapsto 1 - s$ over `ℚ` and `K`. All results are proved under standard Lean axioms.

## References

* E. M. Lapid and S. Rallis, *On the local factors of representations of classical groups*, in
  *Automorphic Representations, $L$-Functions and Applications*, de Gruyter, 2005, 309–359.
* S. Yamana, *L-functions and theta correspondence for classical groups*, Invent. Math. **196**
  (2014), no. 3, 651–732, doi:10.1007/s00222-013-0476-x.
* W. T. Gan, *Doubling zeta integrals and local factors for metaplectic groups*, Nagoya Math. J.
  **208** (2012), 67–95, doi:10.1017/s002776300001059x.
-/

public section

namespace PaperLib.RepresentationTheory.ClassicalGroups.UnitaryGammaProduct

/-! ### Section 1: Unramified Spherical Euler Polynomials, $L$-Factors, and Involution -/
section UnramifiedEuler

variable {K : Type*} [Field K]

/-- Entrywise multiplicative inverse $\alpha^\vee_i = \alpha_i^{-1}$ of a rank-$n$ Satake tuple. -/
@[expose]
def dualSatake {n : ℕ} (α : Fin n → K) : Fin n → K := fun i ↦ (α i)⁻¹

/-- Contragredient Satake inversion is strictly involutive on every rank-$n$ tuple. -/
@[scoped simp]
theorem dualSatake_involutive {n : ℕ} (α : Fin n → K) : dualSatake (dualSatake α) = α := by
  funext i; exact inv_inv (α i)

/-- Unramified Euler polynomial $P_v(X) = \prod_{i < n} (1 - \alpha_i \beta X)$. -/
@[expose]
noncomputable def eulerPoly {n : ℕ} (α : Fin n → K) (β : K) : Polynomial K :=
  ∏ i : Fin n, (1 - Polynomial.C (α i * β) * Polynomial.X)

/-- Evaluation of `eulerPoly α β` as $\prod_{i < n} (1 - \alpha_i \beta x)$. -/
@[scoped simp]
theorem eulerPoly_eval {n : ℕ} (α : Fin n → K) (β x : K) :
    (eulerPoly α β).eval x = ∏ i : Fin n, (1 - α i * β * x) := by
  rw [eulerPoly, Polynomial.eval_prod]
  exact Finset.prod_congr rfl fun i _ ↦ by simp

/-- Vanishing of the character parameter $\beta = 0$ collapses the spherical polynomial to $1$. -/
@[scoped simp]
theorem eulerPoly_zero_char {n : ℕ} (α : Fin n → K) : eulerPoly α 0 = 1 := by
  rw [eulerPoly]; exact Finset.prod_eq_one fun i _ ↦ by simp

/-- Non-vanishing of `eulerPoly α β` at `x` is equivalent to factorwise non-vanishing. -/
theorem eulerPoly_eval_ne_zero_iff {n : ℕ} (α : Fin n → K) (β x : K) :
    (eulerPoly α β).eval x ≠ 0 ↔ ∀ i : Fin n, 1 - α i * β * x ≠ 0 := by
  rw [eulerPoly_eval, Finset.prod_ne_zero_iff]
  exact ⟨fun h i ↦ h i (Finset.mem_univ i), fun h i _ ↦ h i⟩

/-- Weyl-group permutation invariance of `eulerPoly` under `Equiv.Perm (Fin n)`. -/
theorem eulerPoly_perm {n : ℕ} (α : Fin n → K) (σ : Equiv.Perm (Fin n)) (β : K) :
    eulerPoly (α ∘ σ) β = eulerPoly α β := by
  unfold eulerPoly
  exact Equiv.prod_comp σ fun i ↦ 1 - Polynomial.C (α i * β) * Polynomial.X

/-- Contragredient unramified Euler polynomial $P_v^\vee(X) = P_v(\alpha^\vee, \beta^{-1}, X)$. -/
@[expose]
noncomputable def dualEulerPoly {n : ℕ} (α : Fin n → K) (β : K) : Polynomial K :=
  eulerPoly (dualSatake α) β⁻¹

/-- Evaluation of `dualEulerPoly α β` at `x`. -/
theorem dualEulerPoly_eval {n : ℕ} (α : Fin n → K) (β x : K) :
    (dualEulerPoly α β).eval x = ∏ i : Fin n, (1 - (α i)⁻¹ * β⁻¹ * x) := by
  simp [dualEulerPoly, dualSatake]

/-- Reciprocal identity relating `dualEulerPoly α β` at $x^{-1}$ to `eulerPoly α β` at $x$. -/
theorem dualEulerPoly_eval_inv {n : ℕ} {α : Fin n → K} (hα : ∀ i, α i ≠ 0) {β x : K}
    (hβ : β ≠ 0) (hx : x ≠ 0) :
    (dualEulerPoly α β).eval x⁻¹ =
      (∏ i : Fin n, (-(α i * β * x)⁻¹)) * (eulerPoly α β).eval x := by
  rw [dualEulerPoly_eval, eulerPoly_eval, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  have hαi : α i ≠ 0 := hα i
  field_simp [hαi, hβ, hx]; ring

/-- Unramified local $L$-factor evaluation $L_v(X) = P_v(X)^{-1}$. -/
@[expose]
noncomputable def localLFactor {n : ℕ} (α : Fin n → K) (β x : K) : K := ((eulerPoly α β).eval x)⁻¹

/-- Unramified local $\gamma$-ratio $\varepsilon_v P_v(X) / P_v^\vee(q_v^{-1} X^{-1})$. -/
@[expose]
noncomputable def unramifiedGamma {n : ℕ} (qv : ℕ) (x : K) (α : Fin n → K) (β εv : K) : K :=
  εv * ((eulerPoly α β).eval x / (dualEulerPoly α β).eval ((qv : K)⁻¹ * x⁻¹))

private theorem cast_residue_ne_zero [CharZero K] {qv : ℕ} (hq : 2 ≤ qv) : (qv : K) ≠ 0 :=
  Nat.cast_ne_zero.mpr (by omega)

/-- Identification of `unramifiedGamma` with $\varepsilon_v L_v^\vee(q_v^{-1} X^{-1}) / L_v(X)$. -/
theorem unramifiedGamma_eq_lFactor_ratio {n : ℕ} {qv : ℕ} {x : K} {α : Fin n → K} {β εv : K}
    (hP : (eulerPoly α β).eval x ≠ 0)
    (hDual : (dualEulerPoly α β).eval ((qv : K)⁻¹ * x⁻¹) ≠ 0) :
    unramifiedGamma qv x α β εv =
      εv * (localLFactor (dualSatake α) β⁻¹ ((qv : K)⁻¹ * x⁻¹) / localLFactor α β x) ∧
        localLFactor (dualSatake α) β⁻¹ ((qv : K)⁻¹ * x⁻¹) ≠ 0 := by
  refine ⟨?_, inv_ne_zero hDual⟩
  simp only [unramifiedGamma, localLFactor, dualEulerPoly]; field_simp [hP]

/-- Unramified involution $\gamma_v^{\mathrm{unr}}(X) \gamma_v^{\mathrm{unr},\vee} = 1$. -/
theorem unramifiedGamma_involution [CharZero K] {n : ℕ} {qv : ℕ} (hq : 2 ≤ qv) {x : K}
    (hx : x ≠ 0) {α : Fin n → K} {β : K} {εv εDual : K} (hε : εv * εDual = 1)
    (hP : (eulerPoly α β).eval x ≠ 0)
    (hDual : (dualEulerPoly α β).eval ((qv : K)⁻¹ * x⁻¹) ≠ 0) :
    unramifiedGamma qv x α β εv *
      unramifiedGamma qv ((qv : K)⁻¹ * x⁻¹) (dualSatake α) β⁻¹ εDual = 1 := by
  have hq0 : (qv : K) ≠ 0 := cast_residue_ne_zero hq
  have hrefl : (qv : K)⁻¹ * ((qv : K)⁻¹ * x⁻¹)⁻¹ = x := by field_simp [hq0, hx]
  simp only [unramifiedGamma, hrefl, dualEulerPoly, dualSatake_involutive, inv_inv]
  calc
    _ = (εv * εDual) *
          (((eulerPoly α β).eval x / (dualEulerPoly α β).eval ((qv : K)⁻¹ * x⁻¹)) *
            ((dualEulerPoly α β).eval ((qv : K)⁻¹ * x⁻¹) / (eulerPoly α β).eval x)) := by
        simp only [dualEulerPoly]; ring
    _ = 1 := by rw [hε, div_mul_div_cancel₀ hDual, div_self hP, mul_one]

/-- Central evaluation $\gamma_v^{\mathrm{unr}}(X_0) = \varepsilon_v$ at $X_0^2 = q_v^{-1}$. -/
theorem unramifiedGamma_selfDual_central [CharZero K] {n : ℕ} {qv : ℕ} (hq : 2 ≤ qv) {x₀ : K}
    (hx₀ : x₀ ^ 2 = (qv : K)⁻¹) {α : Fin n → K} {β εv : K}
    (hSelf : eulerPoly α β = dualEulerPoly α β) (hP : (eulerPoly α β).eval x₀ ≠ 0) :
    unramifiedGamma qv x₀ α β εv = εv := by
  have hq0 : (qv : K) ≠ 0 := cast_residue_ne_zero hq
  have hx_ne : x₀ ≠ 0 := by
    intro h0; rw [h0, zero_pow (by norm_num)] at hx₀; exact inv_ne_zero hq0 hx₀.symm
  have hfix : (qv : K)⁻¹ * x₀⁻¹ = x₀ := by rw [← hx₀]; field_simp [hx_ne]
  simp only [unramifiedGamma, hfix, ← hSelf, div_self hP, mul_one]

/-- Degree-1 algebraic Cayley rational parameter
$X_p(s) = (p - (p - 1) s) / (p (1 + (p - 1) s))$, a rational proxy over `K` modeling the
reflection $s \mapsto 1 - s$ (not the analytic exponential $q_v^{-s}$). -/
@[expose]
noncomputable def cayleyRationalParam (p : ℕ) (s : K) : K :=
  ((p : K) - ((p : K) - 1) * s) / ((p : K) * (1 + ((p : K) - 1) * s))

/-- Non-polarity and non-vanishing domain condition for `cayleyRationalParam p s`. -/
@[expose]
def IsCayleyRegular (p : ℕ) (s : K) : Prop :=
  2 ≤ p ∧ 1 + ((p : K) - 1) * s ≠ 0 ∧ (p : K) - ((p : K) - 1) * s ≠ 0

/-- Symmetry of `IsCayleyRegular p s` and non-vanishing of $X_p(1 - s)$ under $s \mapsto 1 - s$. -/
theorem isCayleyRegular_one_sub [CharZero K] {p : ℕ} {s : K} (h : IsCayleyRegular p s) :
    IsCayleyRegular p (1 - s) ∧ cayleyRationalParam p (1 - s) ≠ 0 := by
  rcases h with ⟨hp, hden, hnum⟩
  have h1 : 1 + ((p : K) - 1) * (1 - s) ≠ 0 := by convert hnum using 1; ring
  have h2 : (p : K) - ((p : K) - 1) * (1 - s) ≠ 0 := by convert hden using 1; ring
  exact ⟨⟨hp, h1, h2⟩, div_ne_zero h2 (mul_ne_zero (cast_residue_ne_zero hp) h1)⟩

/-- Every base parameter $p \ge 2$ is Cayley regular at the central point $s = 1 / 2$. -/
theorem isCayleyRegular_half [CharZero K] {p : ℕ} (hp : 2 ≤ p) :
    IsCayleyRegular p (1 / 2 : K) := by
  have hp1 : (p : K) + 1 ≠ 0 := by exact_mod_cast (by omega : p + 1 ≠ 0)
  refine ⟨hp, ?_, ?_⟩
  · intro h; have h2 : (2 : K) * (1 + ((p : K) - 1) * (1 / 2)) = (p : K) + 1 := by ring
    rw [h, mul_zero] at h2; exact hp1 h2.symm
  · intro h; have h2 : (2 : K) * ((p : K) - ((p : K) - 1) * (1 / 2)) = (p : K) + 1 := by ring
    rw [h, mul_zero] at h2; exact hp1 h2.symm

/-- Evaluation of `cayleyRationalParam p` at $s = 0$ equals $1$. -/
@[scoped simp]
theorem cayleyRationalParam_zero [CharZero K] {p : ℕ} (hp : 2 ≤ p) :
    cayleyRationalParam p (0 : K) = 1 := by
  have hp0 : (p : K) ≠ 0 := cast_residue_ne_zero hp
  simp [cayleyRationalParam, hp0]

/-- Midpoint evaluation $X_p(1 / 2) = p^{-1}$ and $X_p(1 / 2)^2 = (p^2)^{-1}$ for $2 \le p$. -/
theorem cayleyRationalParam_half [CharZero K] {p : ℕ} (hp : 2 ≤ p) :
    cayleyRationalParam p (1 / 2) = (p : K)⁻¹ ∧
      (cayleyRationalParam p (1 / 2)) ^ 2 = ((p ^ 2 : ℕ) : K)⁻¹ := by
  have hp0 : (p : K) ≠ 0 := cast_residue_ne_zero hp
  have hden : (p : K) * (1 + ((p : K) - 1) * (1 / 2)) ≠ 0 :=
    mul_ne_zero hp0 (isCayleyRegular_half hp).2.1
  have hval : cayleyRationalParam p (1 / 2) = (p : K)⁻¹ := by
    rw [cayleyRationalParam, div_eq_iff hden, ← mul_assoc, inv_mul_cancel₀ hp0, one_mul]; ring
  exact ⟨hval, by rw [hval, Nat.cast_pow, inv_pow]⟩

/-- Exact functional reflection $X_p(1 - s) = (p^2)^{-1} X_p(s)^{-1}$ on `IsCayleyRegular p s`. -/
theorem cayleyRationalParam_one_sub [CharZero K] {p : ℕ} {s : K} (h : IsCayleyRegular p s) :
    cayleyRationalParam p (1 - s) = ((p ^ 2 : ℕ) : K)⁻¹ * (cayleyRationalParam p s)⁻¹ ∧
      cayleyRationalParam p s ≠ 0 := by
  rcases h with ⟨hp, hden, hnum⟩
  have hp0 : (p : K) ≠ 0 := cast_residue_ne_zero hp
  refine ⟨?_, div_ne_zero hnum (mul_ne_zero hp0 hden)⟩
  simp only [cayleyRationalParam, Nat.cast_pow]
  have h1 : (p : K) - ((p : K) - 1) * (1 - s) = 1 + ((p : K) - 1) * s := by ring
  have h2 : 1 + ((p : K) - 1) * (1 - s) = (p : K) - ((p : K) - 1) * s := by ring
  rw [h1, h2]; field_simp [hp0, hden, hnum]

end UnramifiedEuler

/-! ### Section 2: Additive-Character Parity Twisting and Parabolic Levi Multiplicativity -/
section LeviAndParity

/-- Concatenation of Satake parameter tuples across a Levi block decomposition $n_1 + n_2$. -/
@[expose]
def appendSatake {K : Type*} {n₁ n₂ : ℕ} (α₁ : Fin n₁ → K) (α₂ : Fin n₂ → K) :
    Fin (n₁ + n₂) → K :=
  Fin.append α₁ α₂

@[scoped simp]
theorem appendSatake_left {K : Type*} {n₁ n₂ : ℕ} (α₁ : Fin n₁ → K) (α₂ : Fin n₂ → K)
    (i : Fin n₁) : appendSatake α₁ α₂ (Fin.castAdd n₂ i) = α₁ i := Fin.append_left α₁ α₂ i

@[scoped simp]
theorem appendSatake_right {K : Type*} {n₁ n₂ : ℕ} (α₁ : Fin n₁ → K) (α₂ : Fin n₂ → K)
    (j : Fin n₂) : appendSatake α₁ α₂ (Fin.natAdd n₁ j) = α₂ j := Fin.append_right α₁ α₂ j

variable {K : Type*} [Field K]

/-- Additive-character scaling cocycle multiplying $(\chi_v(b), \eta_{E/F}(b))$ by $(c_A, e_A)$,
with quadratic exponent $\binom{n}{2} = \mathrm{Nat.choose}\;n\;2$. -/
@[expose]
def charTwistFactor (n : ℕ) (chiVal etaVal : K) : K := chiVal ^ n * etaVal ^ (Nat.choose n 2)

/-- Trivial additive scaling $(1, 1)$ multiplies local $\gamma$-factors by $1$. -/
@[scoped simp]
theorem charTwistFactor_one (n : ℕ) : charTwistFactor n (1 : K) (1 : K) = 1 := by
  simp [charTwistFactor]

/-- Multiplicative cocycle law for `charTwistFactor` under iterated character scaling. -/
theorem charTwistFactor_mul (n : ℕ) (c₁ c₂ e₁ e₂ : K) :
    charTwistFactor n (c₁ * c₂) (e₁ * e₂) =
      charTwistFactor n c₁ e₁ * charTwistFactor n c₂ e₂ := by
  simp only [charTwistFactor, mul_pow]; ring

/-- Inverse cancellation of `charTwistFactor` against contragredient scaling $(c^{-1}, e^{-1})$. -/
theorem charTwistFactor_mul_inv (n : ℕ) {c e : K} (hc : c ≠ 0) (he : e ≠ 0) :
    charTwistFactor n c e * charTwistFactor n c⁻¹ e⁻¹ = 1 := by
  rw [← charTwistFactor_mul, mul_inv_cancel₀ hc, mul_inv_cancel₀ he, charTwistFactor_one]

/-- Hyperbolic parity $\eta^{\binom{2m + n_0}{2}} = \eta^m \eta^{\binom{n_0}{2}}$ when
$\eta^2 = 1$. -/
theorem eta_pow_choose_two_hyperbolic (m n₀ : ℕ) {etaVal : K} (heta : etaVal ^ 2 = 1) :
    etaVal ^ (Nat.choose (2 * m + n₀) 2) = etaVal ^ m * etaVal ^ (Nat.choose n₀ 2) := by
  have hstep : ∀ j : ℕ, Nat.choose (j + 1) 2 = Nat.choose j 2 + j := fun j ↦ by
    rw [Nat.choose_succ_succ, Nat.choose_one_right]; exact Nat.add_comm _ _
  induction m with
  | zero => simp
  | succ k ih =>
    have hchoose : Nat.choose (2 * (k + 1) + n₀) 2 =
        Nat.choose (2 * k + n₀) 2 + 2 * (2 * k + n₀) + 1 := by
      rw [show 2 * (k + 1) + n₀ = (2 * k + n₀ + 1) + 1 by omega, hstep, hstep]; omega
    rw [hchoose, pow_add, pow_add, pow_one, pow_mul, heta, one_pow, mul_one, ih, pow_succ]; ring

/-- `dualSatake` distributes over `appendSatake`. -/
@[scoped simp]
theorem dualSatake_append {n₁ n₂ : ℕ} (α₁ : Fin n₁ → K) (α₂ : Fin n₂ → K) :
    dualSatake (appendSatake α₁ α₂) = appendSatake (dualSatake α₁) (dualSatake α₂) := by
  ext i; refine Fin.addCases (fun i₁ ↦ ?_) (fun i₂ ↦ ?_) i <;> simp [dualSatake]

/-- Multiplicativity of `eulerPoly` across concatenated Satake blocks. -/
theorem eulerPoly_append {n₁ n₂ : ℕ} (α₁ : Fin n₁ → K) (α₂ : Fin n₂ → K) (β : K) :
    eulerPoly (appendSatake α₁ α₂) β = eulerPoly α₁ β * eulerPoly α₂ β := by
  rw [eulerPoly, eulerPoly, eulerPoly, Fin.prod_univ_add]
  congr 1
  · exact Finset.prod_congr rfl fun i _ ↦ by simp [appendSatake_left]
  · exact Finset.prod_congr rfl fun j _ ↦ by simp [appendSatake_right]

/-- Multiplicativity of `unramifiedGamma` across concatenated Satake blocks. -/
theorem unramifiedGamma_append {n₁ n₂ : ℕ} (qv : ℕ) (x : K) (α₁ : Fin n₁ → K)
    (α₂ : Fin n₂ → K) (β ε₁ ε₂ : K) :
    unramifiedGamma qv x (appendSatake α₁ α₂) β (ε₁ * ε₂) =
      unramifiedGamma qv x α₁ β ε₁ * unramifiedGamma qv x α₂ β ε₂ := by
  simp only [unramifiedGamma, dualEulerPoly, dualSatake_append, eulerPoly_append,
    Polynomial.eval_mul]; ring

/-- Conjugate-self-dual base-change Satake lift $\alpha \oplus \overline{\alpha}^\vee$. -/
@[expose]
def bcSatakeLift {n : ℕ} (α αBar : Fin n → K) : Fin (n + n) → K :=
  appendSatake α (dualSatake αBar)

/-- Conjugate-self-duality of `bcSatakeLift` in `Polynomial K`. -/
theorem eulerPoly_bcSatakeLift_conjDual {n : ℕ} (α αBar : Fin n → K) (β : K) :
    eulerPoly (dualSatake (bcSatakeLift αBar α)) β = eulerPoly (bcSatakeLift α αBar) β := by
  simp only [bcSatakeLift, dualSatake_append, dualSatake_involutive, eulerPoly_append, mul_comm]

/-- Multi-step parabolic Levi tower $\gamma$-product over a finite block set. -/
@[expose]
def parabolicTowerGamma {ι : Type*} (coreGamma : K) (blocks : Finset ι)
    (glGamma glConjDualGamma : ι → K) : K :=
  coreGamma * ∏ b ∈ blocks, (glGamma b * glConjDualGamma b)

/-- Single-block parabolic Levi induction factorization. -/
theorem parabolicTowerGamma_singleton {ι : Type*} (coreGamma : K) (b : ι)
    (glGamma glConjDualGamma : ι → K) :
    parabolicTowerGamma coreGamma {b} glGamma glConjDualGamma =
      coreGamma * (glGamma b * glConjDualGamma b) := by simp [parabolicTowerGamma]

/-- Associativity of multi-step parabolic induction across disjoint Levi block sets. -/
theorem parabolicTowerGamma_union {ι : Type*} [DecidableEq ι] (coreGamma : K)
    {B₁ B₂ : Finset ι} (hdisj : Disjoint B₁ B₂) (glGamma glConjDualGamma : ι → K) :
    parabolicTowerGamma (parabolicTowerGamma coreGamma B₁ glGamma glConjDualGamma) B₂ glGamma
        glConjDualGamma =
      parabolicTowerGamma coreGamma (B₁ ∪ B₂) glGamma glConjDualGamma := by
  simp only [parabolicTowerGamma, Finset.prod_union hdisj, mul_assoc]

/-- Compatibility of `parabolicTowerGamma` with local functional involution. -/
theorem parabolicTowerGamma_involution {ι : Type*} {coreGamma coreDual : K}
    (hcore : coreGamma * coreDual = 1) (blocks : Finset ι) {glG glDual glConjG glConjDual : ι → K}
    (hgl : ∀ b ∈ blocks, glG b * glDual b = 1)
    (hconj : ∀ b ∈ blocks, glConjG b * glConjDual b = 1) :
    parabolicTowerGamma coreGamma blocks glG glConjG *
      parabolicTowerGamma coreDual blocks glDual glConjDual = 1 := by
  simp only [parabolicTowerGamma]
  calc
    _ = (coreGamma * coreDual) *
          ((∏ b ∈ blocks, (glG b * glConjG b)) * ∏ b ∈ blocks, (glDual b * glConjDual b)) := by
        ring
    _ = 1 * ∏ b ∈ blocks, ((glG b * glDual b) * (glConjG b * glConjDual b)) := by
      rw [hcore, ← Finset.prod_mul_distrib]; congr 1
      exact Finset.prod_congr rfl fun b _ ↦ by ring
    _ = 1 := by
      rw [one_mul]; exact Finset.prod_eq_one fun b hb ↦ by rw [hgl b hb, hconj b hb, mul_one]

end LeviAndParity

/-! ### Section 3: Algebraic Local Parameter Records and Rational Base-Change Model -/
section LocalAndBaseChange

/-- Contragredient transpose-inverse `(A⁻¹)^T` of an invertible matrix unit `A ∈ GL_d(K)`. -/
@[expose]
def dualUnitMat {K : Type*} [CommRing K] {d : ℕ} (A : (Matrix (Fin d) (Fin d) K)ˣ) :
    (Matrix (Fin d) (Fin d) K)ˣ where
  val := A.inv.transpose
  inv := A.val.transpose
  val_inv := by rw [← Matrix.transpose_mul, A.val_inv, Matrix.transpose_one]
  inv_val := by rw [← Matrix.transpose_mul, A.inv_val, Matrix.transpose_one]

@[scoped simp]
theorem dualUnitMat_involutive {K : Type*} [CommRing K] {d : ℕ}
    (A : (Matrix (Fin d) (Fin d) K)ˣ) : dualUnitMat (dualUnitMat A) = A :=
  Units.ext (Matrix.transpose_transpose A.val)

theorem dualUnitMat_det {K : Type*} [Field K] {d : ℕ} (A : (Matrix (Fin d) (Fin d) K)ˣ) :
    (dualUnitMat A : Matrix (Fin d) (Fin d) K).det =
      ((A : Matrix (Fin d) (Fin d) K).det)⁻¹ := by
  have h0 := congrArg Matrix.det (dualUnitMat A).val_inv
  change ((dualUnitMat A : Matrix (Fin d) (Fin d) K) *
    (A : Matrix (Fin d) (Fin d) K).transpose).det = (1 : Matrix (Fin d) (Fin d) K).det at h0
  rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at h0
  exact eq_inv_of_mul_eq_one_left h0

private theorem reindex_fromBlocks_mul {K : Type*} [CommRing K] {d₁ d₂ : ℕ}
    (M₁ N₁ : Matrix (Fin d₁) (Fin d₁) K) (M₂ N₂ : Matrix (Fin d₂) (Fin d₂) K) :
    Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks M₁ 0 0 M₂) *
      Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks N₁ 0 0 N₂) =
      Matrix.reindex finSumFinEquiv finSumFinEquiv
        (Matrix.fromBlocks (M₁ * N₁) 0 0 (M₂ * N₂)) := by
  change (Matrix.reindexAlgEquiv K K finSumFinEquiv (Matrix.fromBlocks M₁ 0 0 M₂)) *
      (Matrix.reindexAlgEquiv K K finSumFinEquiv (Matrix.fromBlocks N₁ 0 0 N₂)) =
    Matrix.reindexAlgEquiv K K finSumFinEquiv (Matrix.fromBlocks (M₁ * N₁) 0 0 (M₂ * N₂))
  rw [← map_mul]; congr 1; simp [Matrix.fromBlocks_multiply]

private theorem reindex_fromBlocks_one {K : Type*} [CommRing K] {d₁ d₂ : ℕ} :
    Matrix.reindex finSumFinEquiv finSumFinEquiv
        (Matrix.fromBlocks (1 : Matrix (Fin d₁) (Fin d₁) K) 0 0 (1 : Matrix (Fin d₂) (Fin d₂) K)) =
      1 := by
  change Matrix.reindexAlgEquiv K K finSumFinEquiv
    (Matrix.fromBlocks (1 : Matrix (Fin d₁) (Fin d₁) K) 0 0 (1 : Matrix (Fin d₂) (Fin d₂) K)) = 1
  rw [Matrix.fromBlocks_one, map_one]

/-- Block-diagonal invertible matrix in `GL_{d₁ + d₂}(K)` built from invertible blocks. -/
@[expose]
def blockDiagUnitMat {K : Type*} [CommRing K] {d₁ d₂ : ℕ}
    (A₁ : (Matrix (Fin d₁) (Fin d₁) K)ˣ) (A₂ : (Matrix (Fin d₂) (Fin d₂) K)ˣ) :
    (Matrix (Fin (d₁ + d₂)) (Fin (d₁ + d₂)) K)ˣ where
  val := Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks A₁.val 0 0 A₂.val)
  inv := Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks A₁.inv 0 0 A₂.inv)
  val_inv := by rw [reindex_fromBlocks_mul, A₁.val_inv, A₂.val_inv, reindex_fromBlocks_one]
  inv_val := by rw [reindex_fromBlocks_mul, A₁.inv_val, A₂.inv_val, reindex_fromBlocks_one]

@[scoped simp]
theorem blockDiagUnitMat_det {K : Type*} [CommRing K] {d₁ d₂ : ℕ}
    (A₁ : (Matrix (Fin d₁) (Fin d₁) K)ˣ) (A₂ : (Matrix (Fin d₂) (Fin d₂) K)ˣ) :
    (blockDiagUnitMat A₁ A₂ : Matrix (Fin (d₁ + d₂)) (Fin (d₁ + d₂)) K).det =
      (A₁ : Matrix (Fin d₁) (Fin d₁) K).det * (A₂ : Matrix (Fin d₂) (Fin d₂) K).det := by
  simp [blockDiagUnitMat, Matrix.det_fromBlocks_zero₂₁]

/-- Algebraic local representation parameter record of rank `n` and operator dimension `d` over
`K`, enforcing invertibility of `opMat`, `2 ≤ basePrime`, nonzero Satake and root scalars, and
quadratic sign parity `quadSign ^ 2 = 1`. -/
@[scoped ext]
structure LocalUnitaryRep (K : Type*) [Field K] (n d : ℕ) where
  /-- Invertible `d × d` operator matrix. -/ opMat : (Matrix (Fin d) (Fin d) K)ˣ
  /-- Base residue parameter (`2 ≤ basePrime`). -/ basePrime : ℕ
  /-- Rank-`n` Satake parameter tuple. -/ satake : Fin n → K
  /-- Conjugate Satake parameter tuple. -/ conjSatake : Fin n → K
  /-- Nonzero local root scalar. -/ rootNum : K
  /-- Quadratic sign (`quadSign ^ 2 = 1`). -/ quadSign : K
  /-- Linear-shift slope tuple. -/ shiftSlope : Fin n → K
  /-- Contragredient linear-shift slope tuple. -/ dualShiftSlope : Fin n → K
  /-- Local conductor exponent. -/ repCond : ℕ
  two_le_basePrime : 2 ≤ basePrime
  satake_ne_zero : ∀ i, satake i ≠ 0
  conjSatake_ne_zero : ∀ i, conjSatake i ≠ 0
  rootNum_ne_zero : rootNum ≠ 0
  quadSign_sq : quadSign ^ 2 = 1

/-- Algebraic local twisting character parameter record over `K`, enforcing consistency of
dual parameters (`dualCharParam = charParam⁻¹`, `dualSplitSecond = splitSecondParam⁻¹`),
invertibility of `tateRoot` and `psiChiScale`, and quadratic sign parity `psiEtaScale ^ 2 = 1`. -/
@[scoped ext]
structure LocalTwistChar (K : Type*) [Field K] where
  /-- Primary spherical twist parameter. -/ charParam : K
  /-- Inverse of `charParam`. -/ dualCharParam : K
  /-- Secondary split spherical parameter. -/ splitSecondParam : K
  /-- Inverse of `splitSecondParam`. -/ dualSplitSecond : K
  /-- Ramified scalar shift slope. -/ tateSlope : K
  /-- Dual ramified scalar shift slope. -/ dualTateSlope : K
  /-- Nonzero ramified twist root scalar. -/ tateRoot : K
  /-- Additive-character `chi` scale scalar. -/ psiChiScale : K
  /-- Additive-character `eta` parity scale. -/ psiEtaScale : K
  /-- Twist conductor exponent. -/ charCond : ℕ
  dualCharParam_eq : dualCharParam = charParam⁻¹
  dualSplitSecond_eq : dualSplitSecond = splitSecondParam⁻¹
  tateRoot_ne_zero : tateRoot ≠ 0
  psiChiScale_ne_zero : psiChiScale ≠ 0
  psiEtaScale_sq : psiEtaScale ^ 2 = 1

/-- Concrete finite-place algebraic global family over `places : Finset ι`. -/
@[scoped ext]
structure GlobalGammaFamily (K : Type*) [Field K] (ι : Type*) (n d : ℕ) where
  /-- Finite subset of active places. -/ places : Finset ι
  /-- Global spectral evaluation point. -/ evalPoint : K
  /-- Placewise local representation data. -/ localRep : ι → LocalUnitaryRep K n d
  /-- Placewise local twisting character data. -/ localChar : ι → LocalTwistChar K
  /-- Partial global `L`-value. -/ partialLVal : K
  /-- Contragredient partial `L`-value. -/ dualPartialLVal : K

/-- Canonical trivial-Euler twisting character parameter with zero spherical Hecke entries. -/
@[expose]
def trivialEulerTwistChar (K : Type*) [Field K] : LocalTwistChar K where
  charParam := 0; dualCharParam := 0; splitSecondParam := 0; dualSplitSecond := 0
  tateSlope := 0; dualTateSlope := 0; tateRoot := 1; psiChiScale := 1; psiEtaScale := 1
  charCond := 0; dualCharParam_eq := inv_zero.symm; dualSplitSecond_eq := inv_zero.symm
  tateRoot_ne_zero := one_ne_zero; psiChiScale_ne_zero := one_ne_zero; psiEtaScale_sq := one_pow 2

section LocalOps

variable {K : Type*} [Field K]

theorem localUnitaryRep_opMat_det_ne_zero {n d : ℕ} (π : LocalUnitaryRep K n d) :
    (π.opMat : Matrix (Fin d) (Fin d) K).det ≠ 0 := by
  intro h0
  have h1 : (π.opMat : Matrix (Fin d) (Fin d) K).det * π.opMat.inv.det = 1 := by
    rw [← Matrix.det_mul, π.opMat.val_inv, Matrix.det_one]
  rw [h0, zero_mul] at h1; exact zero_ne_one h1

theorem localUnitaryRep_quadSign_ne_zero {n d : ℕ} (π : LocalUnitaryRep K n d) :
    π.quadSign ≠ 0 := by
  intro h0; have hsq := π.quadSign_sq; rw [h0, zero_pow (by norm_num)] at hsq
  exact zero_ne_one hsq

/-- Contragredient algebraic representation parameter $\pi_v^\vee$ with $(A^{-1})^T$. -/
@[expose]
noncomputable def dualLocalRep {n d : ℕ} (π : LocalUnitaryRep K n d) : LocalUnitaryRep K n d where
  opMat := dualUnitMat π.opMat; basePrime := π.basePrime; satake := dualSatake π.satake
  conjSatake := dualSatake π.conjSatake; rootNum := π.rootNum⁻¹; quadSign := π.quadSign⁻¹
  shiftSlope := π.dualShiftSlope; dualShiftSlope := π.shiftSlope; repCond := π.repCond
  two_le_basePrime := π.two_le_basePrime
  satake_ne_zero := fun i ↦ inv_ne_zero (π.satake_ne_zero i)
  conjSatake_ne_zero := fun i ↦ inv_ne_zero (π.conjSatake_ne_zero i)
  rootNum_ne_zero := inv_ne_zero π.rootNum_ne_zero
  quadSign_sq := by rw [inv_pow, π.quadSign_sq, inv_one]

/-- Strict involutivity `(π^\vee)^\vee = π` of `dualLocalRep`. -/
@[scoped simp]
theorem dualLocalRep_involutive {n d : ℕ} (π : LocalUnitaryRep K n d) :
    dualLocalRep (dualLocalRep π) = π := by cases π; simp [dualLocalRep]

theorem localTwistChar_psiEtaScale_ne_zero (χ : LocalTwistChar K) : χ.psiEtaScale ≠ 0 := by
  intro h0; have hsq := χ.psiEtaScale_sq; rw [h0, zero_pow (by norm_num)] at hsq
  exact zero_ne_one hsq

/-- Contragredient twisting character parameter $\chi_v^{-1}$ with inverted scalings. -/
@[expose]
noncomputable def dualTwistChar (χ : LocalTwistChar K) : LocalTwistChar K where
  charParam := χ.dualCharParam; dualCharParam := χ.charParam
  splitSecondParam := χ.dualSplitSecond; dualSplitSecond := χ.splitSecondParam
  tateSlope := χ.dualTateSlope; dualTateSlope := χ.tateSlope; tateRoot := χ.tateRoot⁻¹
  psiChiScale := χ.psiChiScale⁻¹; psiEtaScale := χ.psiEtaScale⁻¹; charCond := χ.charCond
  dualCharParam_eq := by rw [χ.dualCharParam_eq, inv_inv]
  dualSplitSecond_eq := by rw [χ.dualSplitSecond_eq, inv_inv]
  tateRoot_ne_zero := inv_ne_zero χ.tateRoot_ne_zero
  psiChiScale_ne_zero := inv_ne_zero χ.psiChiScale_ne_zero
  psiEtaScale_sq := by rw [inv_pow, χ.psiEtaScale_sq, inv_one]

/-- Strict involutivity `(χ^\vee)^\vee = χ` of `dualTwistChar`. -/
@[scoped simp]
theorem dualTwistChar_involutive (χ : LocalTwistChar K) : dualTwistChar (dualTwistChar χ) = χ := by
  cases χ; simp [dualTwistChar]

/-- Additive-character scaling multiplying $(\chi_v(b), \eta_{E/F}(b))$ by $(c_A, e_A)$
with $c_A \neq 0$ and $e_A^2 = 1$. -/
@[expose]
def scalePsiChar (cA eA : K) (hcA : cA ≠ 0) (heA : eA ^ 2 = 1) (χ : LocalTwistChar K) :
    LocalTwistChar K :=
  { χ with
    psiChiScale := cA * χ.psiChiScale
    psiEtaScale := eA * χ.psiEtaScale
    psiChiScale_ne_zero := mul_ne_zero hcA χ.psiChiScale_ne_zero
    psiEtaScale_sq := by rw [mul_pow, heA, χ.psiEtaScale_sq, one_mul] }

/-- Unscaled projection resetting additive-character scaling coordinates to $(1, 1)$. -/
@[expose]
def unscalePsiChar (χ : LocalTwistChar K) : LocalTwistChar K :=
  { χ with
    psiChiScale := 1, psiEtaScale := 1
    psiChiScale_ne_zero := one_ne_zero, psiEtaScale_sq := one_pow 2 }

/-- Re-scaling `unscalePsiChar χ` by `(χ.psiChiScale, χ.psiEtaScale)` recovers `χ`. -/
@[scoped simp]
theorem scalePsiChar_unscalePsiChar (χ : LocalTwistChar K) :
    scalePsiChar χ.psiChiScale χ.psiEtaScale χ.psiChiScale_ne_zero χ.psiEtaScale_sq
      (unscalePsiChar χ) = χ := by
  cases χ; simp [scalePsiChar, unscalePsiChar]

/-- Algebraic parabolic Levi block induction requiring matching base residue parameters
`π₁.basePrime = π₂.basePrime`, forming the block-diagonal invertible operator and concatenated
tuples. -/
@[expose]
def leviInduceRep {n₁ d₁ n₂ d₂ : ℕ} (π₁ : LocalUnitaryRep K n₁ d₁) (π₂ : LocalUnitaryRep K n₂ d₂)
    (_hPrime : π₁.basePrime = π₂.basePrime) : LocalUnitaryRep K (n₁ + n₂) (d₁ + d₂) where
  opMat := blockDiagUnitMat π₁.opMat π₂.opMat; basePrime := π₁.basePrime
  satake := appendSatake π₁.satake π₂.satake
  conjSatake := appendSatake π₁.conjSatake π₂.conjSatake
  rootNum := π₁.rootNum * π₂.rootNum; quadSign := π₁.quadSign * π₂.quadSign
  shiftSlope := appendSatake π₁.shiftSlope π₂.shiftSlope
  dualShiftSlope := appendSatake π₁.dualShiftSlope π₂.dualShiftSlope
  repCond := π₁.repCond + π₂.repCond; two_le_basePrime := π₁.two_le_basePrime
  satake_ne_zero := fun i ↦ Fin.addCases (fun i₁ ↦ by simpa using π₁.satake_ne_zero i₁)
    (fun i₂ ↦ by simpa using π₂.satake_ne_zero i₂) i
  conjSatake_ne_zero := fun i ↦ Fin.addCases (fun i₁ ↦ by simpa using π₁.conjSatake_ne_zero i₁)
    (fun i₂ ↦ by simpa using π₂.conjSatake_ne_zero i₂) i
  rootNum_ne_zero := mul_ne_zero π₁.rootNum_ne_zero π₂.rootNum_ne_zero
  quadSign_sq := by rw [mul_pow, π₁.quadSign_sq, π₂.quadSign_sq, mul_one]

@[scoped simp]
theorem leviInduceRep_det {n₁ d₁ n₂ d₂ : ℕ} (π₁ : LocalUnitaryRep K n₁ d₁)
    (π₂ : LocalUnitaryRep K n₂ d₂) (hPrime : π₁.basePrime = π₂.basePrime) :
    ((leviInduceRep π₁ π₂ hPrime).opMat : Matrix (Fin (d₁ + d₂)) (Fin (d₁ + d₂)) K).det =
      (π₁.opMat : Matrix (Fin d₁) (Fin d₁) K).det *
        (π₂.opMat : Matrix (Fin d₂) (Fin d₂) K).det := by simp [leviInduceRep]

/-- Algebraic degree-1 linear-shift product ratio over `K`, a rational proxy modeling the
symmetry $s \mapsto 1 - s$ around $s = 1 / 2$ (not an analytic Artin–Knapp
$\Gamma_{\mathbb{C}}$-ratio). -/
@[expose]
noncomputable def rationalLinearShiftRatio {n : ℕ} (s : K) (μ μDual : Fin n → K) : K :=
  (∏ i : Fin n, (1 + μ i * (s - 1 / 2))) /
    ∏ i : Fin n, (1 + μDual i * ((1 - s) - 1 / 2))

@[scoped simp]
theorem rationalLinearShiftRatio_half [CharZero K] {n : ℕ} (μ μDual : Fin n → K) :
    rationalLinearShiftRatio (1 / 2 : K) μ μDual = 1 := by
  have h2 : (1 - (2 : K)⁻¹) - 2⁻¹ = 0 := by ring
  simp [rationalLinearShiftRatio, h2]

/-- Algebraic degree-1 scalar linear-shift ratio over `K`, a rational proxy modeling
$s \mapsto 1 - s$ around $s = 1 / 2$ (not an analytic ramified Tate exponential factor). -/
@[expose]
noncomputable def rationalScalarShiftRatio (s κ κDual : K) : K :=
  (1 + κ * (s - 1 / 2)) / (1 + κDual * ((1 - s) - 1 / 2))

@[scoped simp]
theorem rationalScalarShiftRatio_half [CharZero K] (κ κDual : K) :
    rationalScalarShiftRatio (1 / 2 : K) κ κDual = 1 := by
  have h2 : (1 - (2 : K)⁻¹) - 2⁻¹ = 0 := by ring
  simp [rationalScalarShiftRatio, h2]

/-- Numerator of the algebraic base-change spherical Euler ratio at `s`. -/
@[expose]
noncomputable def bcEulerNum {n d : ℕ} (s : K) (π : LocalUnitaryRep K n d)
    (χ : LocalTwistChar K) : K :=
  (eulerPoly π.satake χ.charParam).eval (cayleyRationalParam π.basePrime s) *
    (eulerPoly (dualSatake π.conjSatake) χ.splitSecondParam).eval
      (cayleyRationalParam π.basePrime s)

/-- Denominator of the algebraic base-change spherical Euler ratio at `1 - s`. -/
@[expose]
noncomputable def bcEulerDen {n d : ℕ} (s : K) (π : LocalUnitaryRep K n d)
    (χ : LocalTwistChar K) : K :=
  (eulerPoly (dualSatake π.satake) χ.dualCharParam).eval
      (cayleyRationalParam π.basePrime (1 - s)) *
    (eulerPoly π.conjSatake χ.dualSplitSecond).eval (cayleyRationalParam π.basePrime (1 - s))

/-- Combined algebraic degree-1 linear-shift numerator at `s`. -/
@[expose]
noncomputable def shiftProxyNum {n d : ℕ} (s : K) (π : LocalUnitaryRep K n d)
    (χ : LocalTwistChar K) : K :=
  (∏ i : Fin n, (1 + π.shiftSlope i * (s - 1 / 2))) *
    (1 + χ.tateSlope * (s - 1 / 2)) ^ n

@[scoped simp]
theorem shiftProxyNum_half {n d : ℕ} (π : LocalUnitaryRep K n d) (χ : LocalTwistChar K) :
    shiftProxyNum (1 / 2 : K) π χ = 1 := by simp [shiftProxyNum]

/-- Combined algebraic degree-1 linear-shift denominator at `1 - s`. -/
@[expose]
noncomputable def shiftProxyDen {n d : ℕ} (s : K) (π : LocalUnitaryRep K n d)
    (χ : LocalTwistChar K) : K :=
  (∏ i : Fin n, (1 + π.dualShiftSlope i * ((1 - s) - 1 / 2))) *
    (1 + χ.dualTateSlope * ((1 - s) - 1 / 2)) ^ n

@[scoped simp]
theorem shiftProxyDen_half [CharZero K] {n d : ℕ} (π : LocalUnitaryRep K n d)
    (χ : LocalTwistChar K) : shiftProxyDen (1 / 2 : K) π χ = 1 := by
  have h2 : (1 - (2 : K)⁻¹) - 2⁻¹ = 0 := by ring
  simp [shiftProxyDen, h2]

/-- Algebraic rational-model base-change local $\gamma$-factor $\gamma_v^{\mathrm{BC}}$. -/
@[expose]
noncomputable def baseChangeGamma (n d : ℕ) (s : K) (π : LocalUnitaryRep K n d)
    (χ : LocalTwistChar K) : K :=
  charTwistFactor n χ.psiChiScale χ.psiEtaScale *
    (π.quadSign * π.rootNum * (π.opMat : Matrix (Fin d) (Fin d) K).det * χ.tateRoot ^ n) *
    (bcEulerNum s π χ / bcEulerDen s π χ) * (shiftProxyNum s π χ / shiftProxyDen s π χ)

/-- Concrete linear intertwining of two invertible $d \times d$ operators on $K^d$. -/
@[expose]
def IsLinearIntertwined {d : ℕ} (A₁ A₂ : (Matrix (Fin d) (Fin d) K)ˣ) : Prop :=
  ∃ T : (Fin d → K) ≃ₗ[K] (Fin d → K),
    ∀ v, T (Matrix.toLin' (A₁ : Matrix (Fin d) (Fin d) K) v) =
      Matrix.toLin' (A₂ : Matrix (Fin d) (Fin d) K) (T v)

/-- Every invertible $d \times d$ matrix operator is linearly intertwined with itself. -/
theorem isLinearIntertwined_refl {d : ℕ} (A : (Matrix (Fin d) (Fin d) K)ˣ) :
    IsLinearIntertwined A A :=
  ⟨LinearEquiv.refl K (Fin d → K), fun _ ↦ rfl⟩

/-- Intertwined linear operators on $K^d$ have identical determinants. -/
theorem isLinearIntertwined_det_eq {d : ℕ} {A₁ A₂ : (Matrix (Fin d) (Fin d) K)ˣ}
    (h : IsLinearIntertwined A₁ A₂) :
    (A₁ : Matrix (Fin d) (Fin d) K).det = (A₂ : Matrix (Fin d) (Fin d) K).det := by
  rcases h with ⟨T, hT⟩
  let P : Matrix (Fin d) (Fin d) K := LinearMap.toMatrix' T.toLinearMap
  let Q : Matrix (Fin d) (Fin d) K := LinearMap.toMatrix' T.symm.toLinearMap
  have hPQ : P * Q = 1 := by
    rw [← LinearMap.toMatrix'_toLin' (P * Q), ← LinearMap.toMatrix'_toLin' 1]; congr 1
    exact LinearMap.ext fun v ↦ by simp [P, Q]
  have hConj : P * (A₁ : Matrix (Fin d) (Fin d) K) * Q = (A₂ : Matrix (Fin d) (Fin d) K) := by
    rw [← LinearMap.toMatrix'_toLin' (P * (A₁ : Matrix (Fin d) (Fin d) K) * Q),
      ← LinearMap.toMatrix'_toLin' (A₂ : Matrix (Fin d) (Fin d) K)]
    congr 1; refine LinearMap.ext fun v ↦ ?_
    simp only [P, Q, Matrix.toLin'_mul_apply, Matrix.toLin'_toMatrix', LinearEquiv.coe_coe]
    exact (hT (T.symm v)).trans (congrArg _ (T.apply_symm_apply v))
  calc (A₁ : Matrix (Fin d) (Fin d) K).det
      = (P * Q).det * (A₁ : Matrix (Fin d) (Fin d) K).det := by rw [hPQ, Matrix.det_one, one_mul]
    _ = (P * (A₁ : Matrix (Fin d) (Fin d) K) * Q).det := by simp only [Matrix.det_mul]; ring
    _ = (A₂ : Matrix (Fin d) (Fin d) K).det := by rw [hConj]

/-- Simultaneous Weyl-group `Equiv.Perm (Fin n)` equivalence of a pair of rank-$n$ tuples. -/
@[expose]
def IsWeylPermutedPair {n : ℕ} (u₁ v₁ u₂ v₂ : Fin n → K) : Prop :=
  ∃ σ : Equiv.Perm (Fin n), u₁ ∘ σ = u₂ ∧ v₁ ∘ σ = v₂

/-- Agreement of base residue parameter, root scalar, and quadratic sign between two local data. -/
@[expose]
def HasSameLocalScalars {n d : ℕ} (π₁ π₂ : LocalUnitaryRep K n d) : Prop :=
  π₁.basePrime = π₂.basePrime ∧ π₁.rootNum = π₂.rootNum ∧ π₁.quadSign = π₂.quadSign

/-- Local intertwining combining linear equivalence on $K^d$ and Weyl permutations. -/
@[expose]
def IsIntertwinedLocalRep {n d : ℕ} (π₁ π₂ : LocalUnitaryRep K n d) : Prop :=
  IsLinearIntertwined π₁.opMat π₂.opMat ∧
    IsWeylPermutedPair π₁.satake π₁.conjSatake π₂.satake π₂.conjSatake ∧
    IsWeylPermutedPair π₁.shiftSlope π₁.dualShiftSlope π₂.shiftSlope π₂.dualShiftSlope ∧
    HasSameLocalScalars π₁ π₂

theorem isIntertwinedLocalRep_refl {n d : ℕ} (π : LocalUnitaryRep K n d) :
    IsIntertwinedLocalRep π π :=
  ⟨isLinearIntertwined_refl π.opMat, ⟨Equiv.refl (Fin n), rfl, rfl⟩,
    ⟨Equiv.refl (Fin n), rfl, rfl⟩, ⟨rfl, rfl, rfl⟩⟩

/-- Canonical spherical inert twisting character parameter of value $\beta$. -/
@[expose]
noncomputable def inertTwistChar (β : K) : LocalTwistChar K where
  charParam := β; dualCharParam := β⁻¹; splitSecondParam := β; dualSplitSecond := β⁻¹
  tateSlope := 0; dualTateSlope := 0; tateRoot := 1; psiChiScale := 1; psiEtaScale := 1
  charCond := 0; dualCharParam_eq := rfl; dualSplitSecond_eq := rfl
  tateRoot_ne_zero := one_ne_zero; psiChiScale_ne_zero := one_ne_zero; psiEtaScale_sq := one_pow 2

/-- Canonical split spherical twisting character parameter pair $(\beta_1, \beta_2)$. -/
@[expose]
noncomputable def splitTwistChar (β₁ β₂ : K) : LocalTwistChar K where
  charParam := β₁; dualCharParam := β₁⁻¹; splitSecondParam := β₂; dualSplitSecond := β₂⁻¹
  tateSlope := 0; dualTateSlope := 0; tateRoot := 1; psiChiScale := 1; psiEtaScale := 1
  charCond := 0; dualCharParam_eq := rfl; dualSplitSecond_eq := rfl
  tateRoot_ne_zero := one_ne_zero; psiChiScale_ne_zero := one_ne_zero; psiEtaScale_sq := one_pow 2

/-- Canonical ramified-slope twisting character parameter of conductor `c` and nonzero root `u`. -/
@[expose]
def ramifiedTwistChar (κ κDual u : K) (hu : u ≠ 0) (c : ℕ) : LocalTwistChar K where
  charParam := 0; dualCharParam := 0; splitSecondParam := 0; dualSplitSecond := 0
  tateSlope := κ; dualTateSlope := κDual; tateRoot := u; psiChiScale := 1; psiEtaScale := 1
  charCond := c; dualCharParam_eq := inv_zero.symm; dualSplitSecond_eq := inv_zero.symm
  tateRoot_ne_zero := hu; psiChiScale_ne_zero := one_ne_zero; psiEtaScale_sq := one_pow 2

/-- Regularity predicate ensuring both `γ(s)` and `γ^\vee(1 - s)` have nonzero factors. -/
@[expose]
def IsRegularLocalPair {n d : ℕ} (s : K) (π : LocalUnitaryRep K n d) (χ : LocalTwistChar K) :
    Prop :=
  bcEulerNum s π χ ≠ 0 ∧ bcEulerDen s π χ ≠ 0 ∧ shiftProxyNum s π χ ≠ 0 ∧ shiftProxyDen s π χ ≠ 0

/-- Unscaled additive-character condition $\chi_v(1) = 1$ and $\eta_{E/F}(1) = 1$. -/
@[expose]
def HasUnscaledPsi (χ : LocalTwistChar K) : Prop := χ.psiChiScale = 1 ∧ χ.psiEtaScale = 1

/-- Spherical unimodular representation parameter condition with vanishing linear shifts. -/
@[expose]
def IsSphericalRep {n d : ℕ} (π : LocalUnitaryRep K n d) : Prop :=
  π.shiftSlope = 0 ∧ π.dualShiftSlope = 0 ∧ (π.opMat : Matrix (Fin d) (Fin d) K).det = 1

/-- Inert unramified spherical local regime for Axiom 3 in the algebraic model. -/
@[expose]
def IsInertSphericalPair {n d : ℕ} (s : K) (π : LocalUnitaryRep K n d) (χ : LocalTwistChar K) :
    Prop :=
  IsCayleyRegular π.basePrime s ∧ IsSphericalRep π ∧ χ.charParam ≠ 0 ∧
    χ = inertTwistChar χ.charParam

/-- Split spherical representation condition ($\overline{\alpha} = \alpha$, $\omega_{E/F} = 1$). -/
@[expose]
def IsSplitSphericalRep {n d : ℕ} (π : LocalUnitaryRep K n d) : Prop :=
  IsSphericalRep π ∧ π.conjSatake = π.satake ∧ π.quadSign = 1

/-- Split spherical character condition with nonzero parameters $(\beta_1, \beta_2)$. -/
@[expose]
def IsSplitSphericalChar (χ : LocalTwistChar K) : Prop :=
  χ.charParam ≠ 0 ∧ χ.splitSecondParam ≠ 0 ∧ χ = splitTwistChar χ.charParam χ.splitSecondParam

/-- Split non-archimedean local regime for Axiom 8 in the algebraic model. -/
@[expose]
def IsSplitSphericalPair {n d : ℕ} (s : K) (π : LocalUnitaryRep K n d) (χ : LocalTwistChar K) :
    Prop :=
  IsCayleyRegular π.basePrime s ∧ IsSplitSphericalRep π ∧ IsSplitSphericalChar χ

/-- Trivial-Euler linear-shift local regime for Axiom 7 in the algebraic model. -/
@[expose]
def IsLinearShiftPair {n d : ℕ} (_π : LocalUnitaryRep K n d) (χ : LocalTwistChar K) : Prop :=
  χ = trivialEulerTwistChar K

/-- Representation neutrality for ramified-slope character twists in the algebraic model. -/
@[expose]
def IsNonArchTwistRep {n d : ℕ} (π : LocalUnitaryRep K n d) : Prop :=
  π.rootNum = 1 ∧ π.shiftSlope = 0 ∧ π.dualShiftSlope = 0

/-- Ramified-slope twist regime $\mathrm{cond}(\chi_v) > \mathrm{cond}(\pi_v)$ (Axiom 9). -/
@[expose]
def IsRamifiedTwistPair {n d : ℕ} (π : LocalUnitaryRep K n d) (χ : LocalTwistChar K) : Prop :=
  π.repCond < χ.charCond ∧ IsNonArchTwistRep π ∧
    χ = ramifiedTwistChar χ.tateSlope χ.dualTateSlope χ.tateRoot χ.tateRoot_ne_zero χ.charCond

/-- Self-dual central evaluation condition at $s = 1 / 2$ for Axiom 6. -/
@[expose]
def IsSelfDualCentralPair {n d : ℕ} (π : LocalUnitaryRep K n d) (χ : LocalTwistChar K) : Prop :=
  eulerPoly π.satake χ.charParam = eulerPoly (dualSatake π.satake) χ.dualCharParam ∧
    eulerPoly (dualSatake π.conjSatake) χ.splitSecondParam =
      eulerPoly π.conjSatake χ.dualSplitSecond ∧
    bcEulerNum (1 / 2) π χ ≠ 0 ∧ HasUnscaledPsi χ

end LocalOps
end LocalAndBaseChange

/-! ### Section 4: Algebraic Ten-Axiom Characterization, Isolation, and Uniqueness -/
section TenAxiomTheory

variable {K : Type*} [Field K]

/-- Sub-predicate 1 (Axioms 1–4): intertwining, scaling, spherical $L$-ratio, Levi induction. -/
@[expose]
def IsLocalStructuralLaw (γ : (n d : ℕ) → K → LocalUnitaryRep K n d → LocalTwistChar K → K) :
    Prop :=
  (∀ (n d : ℕ) (s : K) (π₁ π₂ : LocalUnitaryRep K n d) (χ : LocalTwistChar K),
    IsIntertwinedLocalRep π₁ π₂ → γ n d s π₁ χ = γ n d s π₂ χ) ∧
  (∀ (n d : ℕ) (s cA eA : K) (hcA : cA ≠ 0) (heA : eA ^ 2 = 1)
    (π : LocalUnitaryRep K n d) (χ : LocalTwistChar K),
    γ n d s π (scalePsiChar cA eA hcA heA χ) = charTwistFactor n cA eA * γ n d s π χ) ∧
  (∀ (n d : ℕ) (s : K) (π : LocalUnitaryRep K n d) (χ : LocalTwistChar K),
    IsInertSphericalPair s π χ →
      γ n d s π χ = unramifiedGamma (π.basePrime ^ 2) (cayleyRationalParam π.basePrime s)
        (bcSatakeLift π.satake π.conjSatake) χ.charParam (π.quadSign * π.rootNum)) ∧
  ∀ (n₁ d₁ n₂ d₂ : ℕ) (s : K) (π₁ : LocalUnitaryRep K n₁ d₁) (π₂ : LocalUnitaryRep K n₂ d₂)
    (hPrime : π₁.basePrime = π₂.basePrime) (χ : LocalTwistChar K),
    HasUnscaledPsi χ →
      γ (n₁ + n₂) (d₁ + d₂) s (leviInduceRep π₁ π₂ hPrime) χ = γ n₁ d₁ s π₁ χ * γ n₂ d₂ s π₂ χ

/-- Sub-predicate 2 (Axioms 5–8): involution, central root number, linear shift, split match. -/
@[expose]
def IsLocalDualityMatchLaw (γ : (n d : ℕ) → K → LocalUnitaryRep K n d → LocalTwistChar K → K) :
    Prop :=
  (∀ (n d : ℕ) (s : K) (π : LocalUnitaryRep K n d) (χ : LocalTwistChar K),
    IsRegularLocalPair s π χ →
      γ n d s π χ * γ n d (1 - s) (dualLocalRep π) (dualTwistChar χ) = 1) ∧
  (∀ (n d : ℕ) (π : LocalUnitaryRep K n d) (χ : LocalTwistChar K),
    IsSelfDualCentralPair π χ →
      γ n d (1 / 2) π χ =
        π.quadSign * π.rootNum * (π.opMat : Matrix (Fin d) (Fin d) K).det * χ.tateRoot ^ n) ∧
  (∀ (n d : ℕ) (s : K) (π : LocalUnitaryRep K n d) (χ : LocalTwistChar K),
    IsLinearShiftPair π χ →
      γ n d s π χ =
        π.quadSign * π.rootNum * (π.opMat : Matrix (Fin d) (Fin d) K).det *
          rationalLinearShiftRatio s π.shiftSlope π.dualShiftSlope) ∧
  ∀ (n d : ℕ) (s : K) (π : LocalUnitaryRep K n d) (χ : LocalTwistChar K),
    IsSplitSphericalPair s π χ →
      γ n d s π χ =
        unramifiedGamma (π.basePrime ^ 2) (cayleyRationalParam π.basePrime s) π.satake χ.charParam
            π.rootNum *
          unramifiedGamma (π.basePrime ^ 2) (cayleyRationalParam π.basePrime s)
            (dualSatake π.satake) χ.splitSecondParam 1

/-- Sub-predicate 3 (Axioms 9–10): ramified-slope stability and global product $= 1$. -/
@[expose]
def IsGlobalStabilityProductLaw {κ ι : Type*} {n₀ d₀ : ℕ}
    (cusp : κ → GlobalGammaFamily K ι n₀ d₀)
    (γ : (n d : ℕ) → K → LocalUnitaryRep K n d → LocalTwistChar K → K) : Prop :=
  (∀ (n d : ℕ) (s : K) (π : LocalUnitaryRep K n d) (χ : LocalTwistChar K),
    IsRamifiedTwistPair π χ →
      γ n d s π χ =
        π.quadSign * (π.opMat : Matrix (Fin d) (Fin d) K).det *
          (χ.tateRoot * rationalScalarShiftRatio s χ.tateSlope χ.dualTateSlope) ^ n) ∧
  ∀ k : κ, ∏ v ∈ (cusp k).places,
    γ n₀ d₀ (cusp k).evalPoint ((cusp k).localRep v) ((cusp k).localChar v) = 1

/-- Top-level ten-axiom characterization `IsTenAxiomGammaLaw`. -/
@[expose]
def IsTenAxiomGammaLaw {κ ι : Type*} {n₀ d₀ : ℕ} (cusp : κ → GlobalGammaFamily K ι n₀ d₀)
    (γ : (n d : ℕ) → K → LocalUnitaryRep K n d → LocalTwistChar K → K) : Prop :=
  IsLocalStructuralLaw γ ∧ IsLocalDualityMatchLaw γ ∧ IsGlobalStabilityProductLaw cusp γ

/-- Partial $L$-value compatibility under Axiom 10. -/
theorem partial_lVal_eq_of_global_product {κ ι : Type*} {n₀ d₀ : ℕ}
    {cusp : κ → GlobalGammaFamily K ι n₀ d₀}
    {γ : (n d : ℕ) → K → LocalUnitaryRep K n d → LocalTwistChar K → K}
    (hGlob : IsGlobalStabilityProductLaw cusp γ) (k : κ)
    (hL : (cusp k).partialLVal = (cusp k).dualPartialLVal)
    (hLne : (cusp k).dualPartialLVal ≠ 0) :
    (cusp k).partialLVal =
        (∏ v ∈ (cusp k).places,
          γ n₀ d₀ (cusp k).evalPoint ((cusp k).localRep v) ((cusp k).localChar v)) *
          (cusp k).dualPartialLVal ∧
      (cusp k).partialLVal / (cusp k).dualPartialLVal = 1 :=
  ⟨by rw [hGlob.2 k, one_mul, hL], by rw [hL, div_self hLne]⟩

private theorem dualSatake_comp_perm {n : ℕ} (u : Fin n → K) (σ : Equiv.Perm (Fin n)) :
    dualSatake (u ∘ σ) = dualSatake u ∘ σ := rfl

/-- `baseChangeGamma` satisfies Axioms 1–4 (`IsLocalStructuralLaw`) unconditionally. -/
theorem isLocalStructuralLaw_baseChange [CharZero K] :
    IsLocalStructuralLaw (baseChangeGamma (K := K)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro n d s π₁ π₂ χ ⟨hMat, ⟨σ, hSat, hConj⟩, ⟨τ, hShift, hDualShift⟩, hPrime, hRoot, hQuad⟩
    have hdet := isLinearIntertwined_det_eq hMat
    have hNum : bcEulerNum s π₁ χ = bcEulerNum s π₂ χ := by
      rw [bcEulerNum, bcEulerNum, ← hSat, ← hConj, hPrime, dualSatake_comp_perm,
        eulerPoly_perm, eulerPoly_perm]
    have hDen : bcEulerDen s π₁ χ = bcEulerDen s π₂ χ := by
      rw [bcEulerDen, bcEulerDen, ← hSat, ← hConj, hPrime, dualSatake_comp_perm,
        eulerPoly_perm, eulerPoly_perm]
    have hANum : shiftProxyNum s π₁ χ = shiftProxyNum s π₂ χ := by
      rw [shiftProxyNum, shiftProxyNum, ← hShift]; congr 1
      exact (Equiv.prod_comp τ fun i ↦ 1 + π₁.shiftSlope i * (s - 1 / 2)).symm
    have hADen : shiftProxyDen s π₁ χ = shiftProxyDen s π₂ χ := by
      rw [shiftProxyDen, shiftProxyDen, ← hDualShift]; congr 1
      exact (Equiv.prod_comp τ fun i ↦ 1 + π₁.dualShiftSlope i * ((1 - s) - 1 / 2)).symm
    simp only [baseChangeGamma, hdet, hRoot, hQuad, hNum, hDen, hANum, hADen]
  · intro n d s cA eA hcA heA π χ
    simp only [baseChangeGamma, bcEulerNum, bcEulerDen, shiftProxyNum, shiftProxyDen,
      scalePsiChar, charTwistFactor_mul]; ring
  · intro n d s π χ ⟨hCay, ⟨hA, hDA, hDet⟩, _, hCharEq⟩
    have hrefl := (cayleyRationalParam_one_sub hCay).1
    rw [hCharEq]
    change baseChangeGamma n d s π (inertTwistChar χ.charParam) = _
    rw [baseChangeGamma, hDet]
    simp only [inertTwistChar, charTwistFactor_one, one_mul, one_pow, mul_one, shiftProxyNum,
      shiftProxyDen, hA, hDA, Pi.zero_apply, zero_mul, add_zero, Finset.prod_const_one, div_one]
    simp only [unramifiedGamma, bcSatakeLift, dualEulerPoly, dualSatake_append,
      dualSatake_involutive, eulerPoly_append, Polynomial.eval_mul, bcEulerNum, bcEulerDen, hrefl]
  · intro n₁ d₁ n₂ d₂ s π₁ π₂ hPrime χ ⟨hPC, hPE⟩
    simp only [baseChangeGamma, hPC, hPE, charTwistFactor_one, one_mul, leviInduceRep,
      blockDiagUnitMat_det, bcEulerNum, bcEulerDen, shiftProxyNum, shiftProxyDen, dualSatake_append,
      eulerPoly_append, Polynomial.eval_mul, Fin.prod_univ_add, appendSatake_left,
      appendSatake_right, hPrime, pow_add]; ring

/-- `baseChangeGamma` satisfies Axioms 5–8 (`IsLocalDualityMatchLaw`) unconditionally. -/
theorem isLocalDualityMatchLaw_baseChange [CharZero K] :
    IsLocalDualityMatchLaw (baseChangeGamma (K := K)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro n d s π χ ⟨hEN, hED, hAN, hAD⟩
    have hDet := localUnitaryRep_opMat_det_ne_zero π
    have hQuad := localUnitaryRep_quadSign_ne_zero π
    have hTwist : charTwistFactor n χ.psiChiScale χ.psiEtaScale *
        charTwistFactor n (dualTwistChar χ).psiChiScale (dualTwistChar χ).psiEtaScale = 1 :=
      charTwistFactor_mul_inv n χ.psiChiScale_ne_zero (localTwistChar_psiEtaScale_ne_zero χ)
    have hDualDet : ((dualLocalRep π).opMat : Matrix (Fin d) (Fin d) K).det =
        ((π.opMat : Matrix (Fin d) (Fin d) K).det)⁻¹ := dualUnitMat_det π.opMat
    have hs : 1 - (1 - s) = s := by ring
    have hDualEN : bcEulerNum (1 - s) (dualLocalRep π) (dualTwistChar χ) = bcEulerDen s π χ := by
      simp [bcEulerNum, bcEulerDen, dualLocalRep, dualTwistChar]
    have hDualED : bcEulerDen (1 - s) (dualLocalRep π) (dualTwistChar χ) = bcEulerNum s π χ := by
      simp [bcEulerDen, bcEulerNum, dualLocalRep, dualTwistChar, hs]
    have hDualAN : shiftProxyNum (1 - s) (dualLocalRep π) (dualTwistChar χ) =
        shiftProxyDen s π χ := by simp [shiftProxyNum, shiftProxyDen, dualLocalRep, dualTwistChar]
    have hDualAD : shiftProxyDen (1 - s) (dualLocalRep π) (dualTwistChar χ) =
        shiftProxyNum s π χ := by
      simp [shiftProxyDen, shiftProxyNum, dualLocalRep, dualTwistChar, hs]
    rw [baseChangeGamma, baseChangeGamma, hDualDet, hDualEN, hDualED, hDualAN, hDualAD]
    have hScal : (π.quadSign * π.rootNum * (π.opMat : Matrix (Fin d) (Fin d) K).det *
          χ.tateRoot ^ n) * ((dualLocalRep π).quadSign * (dualLocalRep π).rootNum *
          ((π.opMat : Matrix (Fin d) (Fin d) K).det)⁻¹ * (dualTwistChar χ).tateRoot ^ n) = 1 := by
      simp only [dualLocalRep, dualTwistChar, inv_pow]
      rw [show (π.quadSign * π.rootNum * (π.opMat : Matrix (Fin d) (Fin d) K).det *
            χ.tateRoot ^ n) * (π.quadSign⁻¹ * π.rootNum⁻¹ *
            ((π.opMat : Matrix (Fin d) (Fin d) K).det)⁻¹ * (χ.tateRoot ^ n)⁻¹) =
            (π.quadSign * π.quadSign⁻¹) * (π.rootNum * π.rootNum⁻¹) *
            ((π.opMat : Matrix (Fin d) (Fin d) K).det *
              ((π.opMat : Matrix (Fin d) (Fin d) K).det)⁻¹) *
            (χ.tateRoot ^ n * (χ.tateRoot ^ n)⁻¹) by ring]
      rw [mul_inv_cancel₀ hQuad, mul_inv_cancel₀ π.rootNum_ne_zero, mul_inv_cancel₀ hDet,
        mul_inv_cancel₀ (pow_ne_zero n χ.tateRoot_ne_zero)]; ring
    rw [show (charTwistFactor n χ.psiChiScale χ.psiEtaScale *
          (π.quadSign * π.rootNum * (π.opMat : Matrix (Fin d) (Fin d) K).det * χ.tateRoot ^ n) *
          (bcEulerNum s π χ / bcEulerDen s π χ) * (shiftProxyNum s π χ / shiftProxyDen s π χ)) *
          (charTwistFactor n (dualTwistChar χ).psiChiScale (dualTwistChar χ).psiEtaScale *
          ((dualLocalRep π).quadSign * (dualLocalRep π).rootNum *
            ((π.opMat : Matrix (Fin d) (Fin d) K).det)⁻¹ * (dualTwistChar χ).tateRoot ^ n) *
          (bcEulerDen s π χ / bcEulerNum s π χ) * (shiftProxyDen s π χ / shiftProxyNum s π χ)) =
          (charTwistFactor n χ.psiChiScale χ.psiEtaScale *
            charTwistFactor n (dualTwistChar χ).psiChiScale (dualTwistChar χ).psiEtaScale) *
          ((π.quadSign * π.rootNum * (π.opMat : Matrix (Fin d) (Fin d) K).det * χ.tateRoot ^ n) *
            ((dualLocalRep π).quadSign * (dualLocalRep π).rootNum *
              ((π.opMat : Matrix (Fin d) (Fin d) K).det)⁻¹ * (dualTwistChar χ).tateRoot ^ n)) *
          ((bcEulerNum s π χ / bcEulerDen s π χ) * (bcEulerDen s π χ / bcEulerNum s π χ)) *
          ((shiftProxyNum s π χ / shiftProxyDen s π χ) *
            (shiftProxyDen s π χ / shiftProxyNum s π χ)) by ring]
    rw [hTwist, hScal, div_mul_div_cancel₀ hED, div_self hEN,
      div_mul_div_cancel₀ hAD, div_self hAN]; ring
  · intro n d π χ ⟨hE1, hE2, hEN, ⟨hPC, hPE⟩⟩
    have hs : 1 - (1 / 2 : K) = 1 / 2 := by ring
    have hEqDen : bcEulerDen (1 / 2) π χ = bcEulerNum (1 / 2) π χ := by
      rw [bcEulerDen, bcEulerNum, hs, ← hE1, ← hE2]
    rw [baseChangeGamma, hPC, hPE, charTwistFactor_one, one_mul, hEqDen, div_self hEN,
      shiftProxyNum_half, shiftProxyDen_half, div_one, mul_one, mul_one]
  · intro n d s π χ hShift
    rw [hShift, baseChangeGamma]
    simp [bcEulerNum, bcEulerDen, trivialEulerTwistChar, shiftProxyNum, shiftProxyDen,
      rationalLinearShiftRatio]
  · intro n d s π χ ⟨hCay, ⟨⟨hA, hDA, hDet⟩, hConjEq, hQuad⟩, ⟨_, _, hCharEq⟩⟩
    have hrefl := (cayleyRationalParam_one_sub hCay).1
    rw [hCharEq]
    change baseChangeGamma n d s π (splitTwistChar χ.charParam χ.splitSecondParam) = _
    rw [baseChangeGamma, hQuad, hDet]
    simp only [splitTwistChar, charTwistFactor_one, one_mul, one_pow, shiftProxyNum, shiftProxyDen,
      hA, hDA, Pi.zero_apply, zero_mul, add_zero, Finset.prod_const_one, mul_one, div_one]
    simp only [unramifiedGamma, dualEulerPoly, dualSatake_involutive, bcEulerNum, bcEulerDen,
      hConjEq, hrefl]; ring

/-- Concrete global base-change reciprocity condition on a family `cusp`. -/
@[expose]
def IsReciprocalGlobalFamily {κ ι : Type*} {n₀ d₀ : ℕ}
    (cusp : κ → GlobalGammaFamily K ι n₀ d₀) : Prop :=
  ∀ k : κ, ∏ v ∈ (cusp k).places,
    baseChangeGamma n₀ d₀ (cusp k).evalPoint ((cusp k).localRep v) ((cusp k).localChar v) = 1

/-- `baseChangeGamma` satisfies `IsGlobalStabilityProductLaw` on reciprocal families. -/
theorem isGlobalStabilityLaw_baseChange [CharZero K] {κ ι : Type*} {n₀ d₀ : ℕ}
    {cusp : κ → GlobalGammaFamily K ι n₀ d₀} (hRecip : IsReciprocalGlobalFamily cusp) :
    IsGlobalStabilityProductLaw cusp (baseChangeGamma (K := K)) := by
  refine ⟨?_, hRecip⟩
  intro n d s π χ ⟨_, ⟨hRoot, hA, hDA⟩, hCharEq⟩
  rw [hCharEq, baseChangeGamma, hRoot]
  simp only [ramifiedTwistChar, charTwistFactor_one, one_mul, mul_one, bcEulerNum, bcEulerDen,
    eulerPoly_zero_char, Polynomial.eval_one, div_one, shiftProxyNum, shiftProxyDen, hA, hDA,
    Pi.zero_apply, zero_mul, add_zero, Finset.prod_const_one, rationalScalarShiftRatio, mul_pow,
    div_pow]; ring

/-- Existence and base-change verification of the complete ten-axiom law (`IsTenAxiomGammaLaw`). -/
theorem isTenAxiomGammaLaw_baseChange [CharZero K] {κ ι : Type*} {n₀ d₀ : ℕ}
    {cusp : κ → GlobalGammaFamily K ι n₀ d₀} (hRecip : IsReciprocalGlobalFamily cusp) :
    IsTenAxiomGammaLaw cusp (baseChangeGamma (K := K)) :=
  ⟨isLocalStructuralLaw_baseChange, isLocalDualityMatchLaw_baseChange,
    isGlobalStabilityLaw_baseChange hRecip⟩

/-- Single-place isolation $\gamma_1(v_0) = \gamma_2(v_0)$ from $\prod_{v \in S} \gamma_i = 1$. -/
theorem local_gamma_eq_of_global_product {ι : Type*} [DecidableEq ι] (S : Finset ι) {v₀ : ι}
    (hv₀ : v₀ ∈ S) {γ₁ γ₂ : ι → K} (hprod₁ : ∏ v ∈ S, γ₁ v = 1)
    (hprod₂ : ∏ v ∈ S, γ₂ v = 1) (hagree : ∀ v ∈ S.erase v₀, γ₁ v = γ₂ v)
    (hne : ∀ v ∈ S.erase v₀, γ₁ v ≠ 0) : γ₁ v₀ = γ₂ v₀ := by
  have herase₁ : (∏ v ∈ S.erase v₀, γ₁ v) * γ₁ v₀ = 1 := by
    rw [Finset.prod_erase_mul S γ₁ hv₀, hprod₁]
  have herase₂ : (∏ v ∈ S.erase v₀, γ₁ v) * γ₂ v₀ = 1 := by
    rw [Finset.prod_congr rfl hagree, Finset.prod_erase_mul S γ₂ hv₀, hprod₂]
  exact mul_left_cancel₀ (Finset.prod_ne_zero_iff.mpr hne) (herase₁.trans herase₂.symm)

/-- Four-regime local pinning disjunction after stripping additive-character scaling. -/
@[expose]
def IsPinnedAwayRegime {n d : ℕ} (s : K) (π : LocalUnitaryRep K n d) (χ : LocalTwistChar K) :
    Prop :=
  IsInertSphericalPair s π (unscalePsiChar χ) ∨ IsSplitSphericalPair s π (unscalePsiChar χ) ∨
    IsLinearShiftPair π (unscalePsiChar χ) ∨ IsRamifiedTwistPair π (unscalePsiChar χ)

/-- Away-from-`v₀` condition requiring every `v ∈ G.places.erase v₀` to be regular and pinned. -/
@[expose]
def IsRegularPinnedAway {ι : Type*} [DecidableEq ι] {n d : ℕ}
    (G : GlobalGammaFamily K ι n d) (v₀ : ι) : Prop :=
  ∀ v ∈ G.places.erase v₀,
    IsRegularLocalPair G.evalPoint (G.localRep v) (G.localChar v) ∧
      IsPinnedAwayRegime G.evalPoint (G.localRep v) (G.localChar v)

/-- Local matching at `v₀` up to linear/Weyl intertwining and additive-character scaling. -/
@[expose]
def IsScaledLocalMatch {ι : Type*} {n d : ℕ} (G : GlobalGammaFamily K ι n d) (v₀ : ι)
    (π : LocalUnitaryRep K n d) (χ : LocalTwistChar K) : Prop :=
  IsIntertwinedLocalRep π (G.localRep v₀) ∧
    ∃ (cA eA : K) (hcA : cA ≠ 0) (heA : eA ^ 2 = 1),
      χ = scalePsiChar cA eA hcA heA (G.localChar v₀)

/-- Globalization condition embedding `(s, π, χ)` at `v₀` with regular pinned away places. -/
@[expose]
def IsGlobalizedAt {κ ι : Type*} [DecidableEq ι] {n d : ℕ}
    (cusp : κ → GlobalGammaFamily K ι n d) (k : κ) (v₀ : ι) (s : K)
    (π : LocalUnitaryRep K n d) (χ : LocalTwistChar K) : Prop :=
  v₀ ∈ (cusp k).places ∧ s = (cusp k).evalPoint ∧ IsScaledLocalMatch (cusp k) v₀ π χ ∧
    IsRegularPinnedAway (cusp k) v₀

private theorem eq_on_pinned_away {κ ι : Type*} {n₀ d₀ : ℕ}
    {cusp : κ → GlobalGammaFamily K ι n₀ d₀}
    {γ₁ γ₂ : (n d : ℕ) → K → LocalUnitaryRep K n d → LocalTwistChar K → K}
    (h₁ : IsTenAxiomGammaLaw cusp γ₁) (h₂ : IsTenAxiomGammaLaw cusp γ₂) {n d : ℕ}
    {s : K} {π : LocalUnitaryRep K n d} {χ : LocalTwistChar K}
    (hPin : IsPinnedAwayRegime s π χ) : γ₁ n d s π χ = γ₂ n d s π χ := by
  have hBase : γ₁ n d s π (unscalePsiChar χ) = γ₂ n d s π (unscalePsiChar χ) := by
    rcases hPin with hInert | hSplit | hShift | hRam
    · rw [h₁.1.2.2.1 n d s π _ hInert, h₂.1.2.2.1 n d s π _ hInert]
    · rw [h₁.2.1.2.2.2 n d s π _ hSplit, h₂.2.1.2.2.2 n d s π _ hSplit]
    · rw [h₁.2.1.2.2.1 n d s π _ hShift, h₂.2.1.2.2.1 n d s π _ hShift]
    · rw [h₁.2.2.1 n d s π _ hRam, h₂.2.2.1 n d s π _ hRam]
  rw [← scalePsiChar_unscalePsiChar χ]
  rw [h₁.1.2.1 n d s χ.psiChiScale χ.psiEtaScale χ.psiChiScale_ne_zero χ.psiEtaScale_sq
    π (unscalePsiChar χ)]
  rw [h₂.1.2.1 n d s χ.psiChiScale χ.psiEtaScale χ.psiChiScale_ne_zero χ.psiEtaScale_sq
    π (unscalePsiChar χ), hBase]

/-- Algebraic ten-axiom uniqueness of local $\gamma$-factors on globalizable pairs. -/
theorem tenAxiom_unitary_gamma_unique {κ ι : Type*} [DecidableEq ι] {n d : ℕ}
    {cusp : κ → GlobalGammaFamily K ι n d}
    {γ₁ γ₂ : (n' d' : ℕ) → K → LocalUnitaryRep K n' d' → LocalTwistChar K → K}
    (hγ₁ : IsTenAxiomGammaLaw cusp γ₁) (hγ₂ : IsTenAxiomGammaLaw cusp γ₂)
    {k : κ} {v₀ : ι} {s : K} {π : LocalUnitaryRep K n d} {χ : LocalTwistChar K}
    (hGlob : IsGlobalizedAt cusp k v₀ s π χ) : γ₁ n d s π χ = γ₂ n d s π χ := by
  rcases hGlob with ⟨hv₀, rfl, ⟨hInt, ⟨cA, eA, hcA, heA, rfl⟩⟩, hAway⟩
  have hAtV₀ :
      γ₁ n d (cusp k).evalPoint ((cusp k).localRep v₀) ((cusp k).localChar v₀) =
        γ₂ n d (cusp k).evalPoint ((cusp k).localRep v₀) ((cusp k).localChar v₀) := by
    refine local_gamma_eq_of_global_product (cusp k).places hv₀ (hγ₁.2.2.2 k) (hγ₂.2.2.2 k) ?_ ?_
    · exact fun v hv ↦ eq_on_pinned_away hγ₁ hγ₂ (hAway v hv).2
    · exact fun v hv ↦ left_ne_zero_of_mul_eq_one
        (hγ₁.2.1.1 n d (cusp k).evalPoint ((cusp k).localRep v) ((cusp k).localChar v)
          (hAway v hv).1)
  have hRepEq : γ₁ n d (cusp k).evalPoint π ((cusp k).localChar v₀) =
      γ₂ n d (cusp k).evalPoint π ((cusp k).localChar v₀) := by
    rw [hγ₁.1.1 n d (cusp k).evalPoint π ((cusp k).localRep v₀) ((cusp k).localChar v₀) hInt,
      hγ₂.1.1 n d (cusp k).evalPoint π ((cusp k).localRep v₀) ((cusp k).localChar v₀) hInt, hAtV₀]
  rw [hγ₁.1.2.1 n d (cusp k).evalPoint cA eA hcA heA π ((cusp k).localChar v₀),
    hγ₂.1.2.1 n d (cusp k).evalPoint cA eA hcA heA π ((cusp k).localChar v₀), hRepEq]

/-- Extension of ten-axiom uniqueness to parabolically induced Levi block representations. -/
theorem tenAxiom_levi_induced_unique {κ₁ κ₂ ι : Type*} [DecidableEq ι] {n₁ d₁ n₂ d₂ : ℕ}
    {cusp₁ : κ₁ → GlobalGammaFamily K ι n₁ d₁} {cusp₂ : κ₂ → GlobalGammaFamily K ι n₂ d₂}
    {γ₁ γ₂ : (n' d' : ℕ) → K → LocalUnitaryRep K n' d' → LocalTwistChar K → K}
    (h₁A : IsTenAxiomGammaLaw cusp₁ γ₁) (h₂A : IsTenAxiomGammaLaw cusp₁ γ₂)
    (h₁B : IsTenAxiomGammaLaw cusp₂ γ₁) (h₂B : IsTenAxiomGammaLaw cusp₂ γ₂)
    {k₁ : κ₁} {k₂ : κ₂} {v₁ v₂ : ι} {s : K}
    {π₁ : LocalUnitaryRep K n₁ d₁} {π₂ : LocalUnitaryRep K n₂ d₂}
    (hPrime : π₁.basePrime = π₂.basePrime) {χ : LocalTwistChar K}
    (hPsi : HasUnscaledPsi χ) (hG₁ : IsGlobalizedAt cusp₁ k₁ v₁ s π₁ χ)
    (hG₂ : IsGlobalizedAt cusp₂ k₂ v₂ s π₂ χ) :
    γ₁ (n₁ + n₂) (d₁ + d₂) s (leviInduceRep π₁ π₂ hPrime) χ =
      γ₂ (n₁ + n₂) (d₁ + d₂) s (leviInduceRep π₁ π₂ hPrime) χ := by
  rw [h₁A.1.2.2.2 n₁ d₁ n₂ d₂ s π₁ π₂ hPrime χ hPsi,
    h₂A.1.2.2.2 n₁ d₁ n₂ d₂ s π₁ π₂ hPrime χ hPsi]
  rw [tenAxiom_unitary_gamma_unique h₁A h₂A hG₁, tenAxiom_unitary_gamma_unique h₁B h₂B hG₂]

/-- Identification $\gamma^{\mathrm{LR}} = \gamma^{\mathrm{BC}}$ in the algebraic model. -/
theorem unitary_gamma_eq_baseChange [CharZero K] {κ ι : Type*} [DecidableEq ι] {n d : ℕ}
    {cusp : κ → GlobalGammaFamily K ι n d}
    {γLR : (n' d' : ℕ) → K → LocalUnitaryRep K n' d' → LocalTwistChar K → K}
    (hRecip : IsReciprocalGlobalFamily cusp) (hLR : IsTenAxiomGammaLaw cusp γLR)
    {k : κ} {v₀ : ι} {s : K} {π : LocalUnitaryRep K n d} {χ : LocalTwistChar K}
    (hGlob : IsGlobalizedAt cusp k v₀ s π χ) :
    γLR n d s π χ = baseChangeGamma n d s π χ :=
  tenAxiom_unitary_gamma_unique hLR (isTenAxiomGammaLaw_baseChange hRecip) hGlob

end TenAxiomTheory

/-! ### Section 5: Ground Rational Producers and Sharpness Counterexamples -/
section GroundProducersAndSharpness

/-- Total two-coordinate tuple constructor on `Fin 2`. -/
@[expose]
def pairVec {α : Type*} (a b : α) : Fin 2 → α
  | ⟨0, _⟩ => a
  | ⟨_ + 1, _⟩ => b

@[scoped simp] theorem pairVec_zero {α : Type*} (a b : α) : pairVec a b 0 = a := rfl
@[scoped simp] theorem pairVec_one {α : Type*} (a b : α) : pairVec a b 1 = b := rfl

/-- Total $2 \times 2$ matrix constructor over `Fin 2`. -/
@[expose]
def matTwo {α : Type*} (a b c d : α) : Matrix (Fin 2) (Fin 2) α :=
  Matrix.of (pairVec (pairVec a b) (pairVec c d))

@[scoped simp]
theorem matTwo_det {K : Type*} [Field K] (a b c d : K) :
    (matTwo a b c d).det = a * d - b * c := by rw [Matrix.det_fin_two]; rfl

/-- Invertible $2 \times 2$ matrix unit in `GL_2(K)` given `a * d - b * c ≠ 0`. -/
@[expose]
def glTwo {K : Type*} [Field K] (a b c d : K) (h : a * d - b * c ≠ 0) :
    (Matrix (Fin 2) (Fin 2) K)ˣ where
  val := matTwo a b c d
  inv := (a * d - b * c)⁻¹ • matTwo d (-b) (-c) a
  val_inv := by
    have hm : matTwo a b c d * matTwo d (-b) (-c) a = (a * d - b * c) • 1 := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [matTwo, Matrix.mul_apply, Fin.sum_univ_two] <;> ring
    rw [Matrix.mul_smul, hm, smul_smul, inv_mul_cancel₀ h, one_smul]
  inv_val := by
    have hm : matTwo d (-b) (-c) a * matTwo a b c d = (a * d - b * c) • 1 := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [matTwo, Matrix.mul_apply, Fin.sum_univ_two] <;> ring
    rw [Matrix.smul_mul, hm, smul_smul, inv_mul_cancel₀ h, one_smul]

/-- Total four-place tuple constructor on `Fin 4`. -/
@[expose]
def quadVec {α : Type*} (a b c d : α) : Fin 4 → α
  | ⟨0, _⟩ => a
  | ⟨1, _⟩ => b
  | ⟨2, _⟩ => c
  | ⟨_ + 3, _⟩ => d

@[scoped simp] theorem quadVec_zero {α : Type*} (a b c d : α) : quadVec a b c d 0 = a := rfl
@[scoped simp] theorem quadVec_one {α : Type*} (a b c d : α) : quadVec a b c d 1 = b := rfl
@[scoped simp] theorem quadVec_two {α : Type*} (a b c d : α) : quadVec a b c d 2 = c := rfl
@[scoped simp] theorem quadVec_three {α : Type*} (a b c d : α) : quadVec a b c d 3 = d := rfl

/-- Helper proving entrywise non-vanishing of `pairVec a b`. -/
theorem pairVec_ne_zero {K : Type*} [Field K] {a b : K} (ha : a ≠ 0) (hb : b ≠ 0) :
    ∀ i : Fin 2, pairVec a b i ≠ 0 := fun i ↦ by fin_cases i <;> assumption

/-- Helper constructor for rational rank-2, dimension-2 `LocalUnitaryRep` instances. -/
@[expose]
def mkRatRep (A : (Matrix (Fin 2) (Fin 2) ℚ)ˣ) (p : ℕ) (a₁ a₂ b₁ b₂ r q : ℚ)
    (μ ν : Fin 2 → ℚ) (c : ℕ) (hp : 2 ≤ p := by decide) (ha₁ : a₁ ≠ 0 := by norm_num)
    (ha₂ : a₂ ≠ 0 := by norm_num) (hb₁ : b₁ ≠ 0 := by norm_num) (hb₂ : b₂ ≠ 0 := by norm_num)
    (hr : r ≠ 0 := by norm_num) (hq : q ^ 2 = 1 := by norm_num) : LocalUnitaryRep ℚ 2 2 where
  opMat := A; basePrime := p; satake := pairVec a₁ a₂; conjSatake := pairVec b₁ b₂
  rootNum := r; quadSign := q; shiftSlope := μ; dualShiftSlope := ν; repCond := c
  two_le_basePrime := hp; satake_ne_zero := pairVec_ne_zero ha₁ ha₂
  conjSatake_ne_zero := pairVec_ne_zero hb₁ hb₂; rootNum_ne_zero := hr; quadSign_sq := hq

/-- First ground `LocalUnitaryRep` over `ℚ` (inert spherical at $p = 3$, non-scalar matrix). -/
@[expose]
def ratLocalRepOne : LocalUnitaryRep ℚ 2 2 :=
  mkRatRep (glTwo 2 1 3 2 (by norm_num)) 3 2 3 3 2 1 (-1) 0 0 0

/-- Second ground `LocalUnitaryRep` over `ℚ` varying all fields from `ratLocalRepOne`. -/
@[expose]
def ratLocalRepTwo : LocalUnitaryRep ℚ 2 2 :=
  mkRatRep (glTwo 3 2 4 3 (by norm_num)) 7 5 7 7 5 (-1) 1 (pairVec 1 2) (pairVec 2 1) 2

/-- First ground `LocalTwistChar` over `ℚ` (spherical inert character with $\beta = 1 / 5$). -/
@[expose]
noncomputable def ratTwistCharOne : LocalTwistChar ℚ := inertTwistChar (1 / 5)

/-- Second ground `LocalTwistChar` over `ℚ` varying all fields from `ratTwistCharOne`. -/
@[expose]
def ratTwistCharTwo : LocalTwistChar ℚ :=
  { charParam := 0, dualCharParam := 0, splitSecondParam := 2, dualSplitSecond := 1 / 2
    tateSlope := 2, dualTateSlope := -2, tateRoot := -1, psiChiScale := 2, psiEtaScale := -1
    charCond := 3, dualCharParam_eq := by norm_num, dualSplitSecond_eq := by norm_num
    tateRoot_ne_zero := by norm_num, psiChiScale_ne_zero := by norm_num
    psiEtaScale_sq := by norm_num }

/-- Split spherical representation at parameter $p = 5$ for Family 1. -/
@[expose]
def ratSplitRepFive : LocalUnitaryRep ℚ 2 2 :=
  mkRatRep (glTwo 3 2 4 3 (by norm_num)) 5 2 4 2 4 1 1 0 0 0

/-- Linear-shift representation at $p = 2$ calibrated by global reciprocity for Family 1. -/
@[expose]
def ratLinearShiftRepTwo : LocalUnitaryRep ℚ 2 2 :=
  mkRatRep (glTwo 4 3 5 4 (by norm_num)) 2 1 2 2 1 (-3259685 / 2617839) (-1)
    (pairVec 1 (1 / 2)) (pairVec 1 (1 / 2)) 0

/-- Inert spherical representation at parameter $p = 7$ for Family 2. -/
@[expose]
def ratInertRepSeven : LocalUnitaryRep ℚ 2 2 :=
  mkRatRep (glTwo 2 1 3 2 (by norm_num)) 7 2 3 2 3 1 (-1) 0 0 0

/-- Split spherical representation at parameter $p = 11$ for Family 2. -/
@[expose]
def ratSplitRepEleven : LocalUnitaryRep ℚ 2 2 :=
  mkRatRep (glTwo 5 3 3 2 (by norm_num)) 11 2 5 2 5 1 1 0 0 0

/-- Ramified-slope representation at $p = 3$ with non-unit determinant for Family 2. -/
@[expose]
def ratRamRepThree : LocalUnitaryRep ℚ 2 2 :=
  mkRatRep (glTwo (1449063 / 64448 + 2) 2 1 1 (by norm_num)) 3 3 5 5 3 1 (-1) 0 0 1

/-- First ground 3-place `GlobalGammaFamily` over `ℚ` on `{0, 1, 2}`. -/
@[expose]
noncomputable def ratGlobalFamilyOne : GlobalGammaFamily ℚ (Fin 4) 2 2 where
  places := {0, 1, 2}; evalPoint := 0
  localRep := quadVec ratLocalRepOne ratSplitRepFive ratLinearShiftRepTwo ratLocalRepTwo
  localChar := quadVec ratTwistCharOne (splitTwistChar (1 / 3) (1 / 5))
    (trivialEulerTwistChar ℚ) ratTwistCharTwo
  partialLVal := 3 / 5; dualPartialLVal := 3 / 5

/-- Second ground 3-place `GlobalGammaFamily` over `ℚ` on `{1, 2, 3}`. -/
@[expose]
noncomputable def ratGlobalFamilyTwo : GlobalGammaFamily ℚ (Fin 4) 2 2 where
  places := {1, 2, 3}; evalPoint := 1 / 2
  localRep := quadVec ratLocalRepTwo ratInertRepSeven ratSplitRepEleven ratRamRepThree
  localChar := quadVec ratTwistCharTwo (inertTwistChar 2) (splitTwistChar 1 2)
    (ramifiedTwistChar 2 2 1 (by norm_num) 3)
  partialLVal := 7 / 11; dualPartialLVal := 7 / 11

/-- Distinctness of the ground `LocalUnitaryRep`, `LocalTwistChar`, and `GlobalGammaFamily`
pairs. -/
theorem ratGroundData_distinct :
    ratLocalRepOne ≠ ratLocalRepTwo ∧ ratTwistCharOne ≠ ratTwistCharTwo ∧
      ratGlobalFamilyOne ≠ ratGlobalFamilyTwo := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_⟩
  · simpa [ratLocalRepOne, ratLocalRepTwo, mkRatRep] using congrArg LocalUnitaryRep.basePrime h
  · have h0 := congrArg LocalTwistChar.charParam h
    norm_num [ratTwistCharOne, ratTwistCharTwo, inertTwistChar] at h0
  · have h0 := congrArg GlobalGammaFamily.evalPoint h
    norm_num [ratGlobalFamilyOne, ratGlobalFamilyTwo] at h0

/-- Ground local evaluations at places $0, 1, 2$ of `ratGlobalFamilyOne`. -/
theorem baseChangeGamma_ratFamOne_values :
    baseChangeGamma 2 2 0 ratLocalRepOne ratTwistCharOne = -413343 / 89375 ∧
      baseChangeGamma 2 2 0 ratSplitRepFive (splitTwistChar (1 / 3) (1 / 5)) =
        -11875 / 13677 ∧
      baseChangeGamma 2 2 0 ratLinearShiftRepTwo (trivialEulerTwistChar ℚ) = 651937 / 2617839 := by
  refine ⟨?_, ?_, ?_⟩
  all_goals norm_num [baseChangeGamma, ratLocalRepOne, ratTwistCharOne, inertTwistChar,
    ratSplitRepFive, splitTwistChar, ratLinearShiftRepTwo, trivialEulerTwistChar, mkRatRep,
    charTwistFactor, bcEulerNum, bcEulerDen, shiftProxyNum, shiftProxyDen, eulerPoly_eval,
    Fin.prod_univ_two, cayleyRationalParam, dualSatake, glTwo, matTwo_det]

/-- Ground local evaluations at places $1, 2, 3$ of `ratGlobalFamilyTwo`. -/
theorem baseChangeGamma_ratFamTwo_values :
    baseChangeGamma 2 2 (1 / 2) ratInertRepSeven (inertTwistChar 2) = -304 / 4059 ∧
      baseChangeGamma 2 2 (1 / 2) ratSplitRepEleven (splitTwistChar 1 2) = 212 / 357 ∧
      baseChangeGamma 2 2 (1 / 2) ratRamRepThree
          (ramifiedTwistChar 2 2 1 (by norm_num) 3) = -1449063 / 64448 := by
  refine ⟨?_, ?_, ?_⟩
  all_goals norm_num [baseChangeGamma, ratInertRepSeven, inertTwistChar, ratSplitRepEleven,
    splitTwistChar, ratRamRepThree, ramifiedTwistChar, mkRatRep, charTwistFactor, bcEulerNum,
    bcEulerDen, shiftProxyNum, shiftProxyDen, eulerPoly_eval, Fin.prod_univ_two,
    cayleyRationalParam, dualSatake, glTwo, matTwo_det]

/-- Exact 3-place global reciprocity (`∏_{v ∈ Σ} γ_v = 1`) for both ground `ℚ` global families. -/
theorem isReciprocalGlobalFamily_ratPair :
    IsReciprocalGlobalFamily (pairVec ratGlobalFamilyOne ratGlobalFamilyTwo) := by
  intro k; fin_cases k
  · obtain ⟨h0, h1, h2⟩ := baseChangeGamma_ratFamOne_values
    change ∏ v ∈ ({0, 1, 2} : Finset (Fin 4)), baseChangeGamma 2 2 0
      (ratGlobalFamilyOne.localRep v) (ratGlobalFamilyOne.localChar v) = 1
    rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton]
    simp only [ratGlobalFamilyOne, quadVec_zero, quadVec_one, quadVec_two, h0, h1, h2]; norm_num
  · obtain ⟨h1, h2, h3⟩ := baseChangeGamma_ratFamTwo_values
    change ∏ v ∈ ({1, 2, 3} : Finset (Fin 4)), baseChangeGamma 2 2 (1 / 2)
      (ratGlobalFamilyTwo.localRep v) (ratGlobalFamilyTwo.localChar v) = 1
    rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton]
    simp only [ratGlobalFamilyTwo, quadVec_one, quadVec_two, quadVec_three, h1, h2, h3]; norm_num

/-- Closed `0`-binder verification of `IsTenAxiomGammaLaw` over `ℚ` on the two ground families. -/
theorem isTenAxiomGammaLaw_ratPair :
    IsTenAxiomGammaLaw (pairVec ratGlobalFamilyOne ratGlobalFamilyTwo)
      (baseChangeGamma (K := ℚ)) :=
  isTenAxiomGammaLaw_baseChange isReciprocalGlobalFamily_ratPair

private theorem isRegularLocalPair_ratOne :
    IsRegularLocalPair 0 ratLocalRepOne ratTwistCharOne := by
  refine ⟨?_, ?_, ?_, ?_⟩
  all_goals norm_num [bcEulerNum, bcEulerDen, shiftProxyNum, shiftProxyDen, ratLocalRepOne,
    ratTwistCharOne, inertTwistChar, mkRatRep, eulerPoly_eval, Fin.prod_univ_two,
    cayleyRationalParam, dualSatake]

private theorem isRegularPinnedAway_ratFamOne : IsRegularPinnedAway ratGlobalFamilyOne 0 := by
  intro v hv; fin_cases v
  · simp [ratGlobalFamilyOne] at hv
  · refine ⟨⟨?_, ?_, ?_, ?_⟩, Or.inr (Or.inl ⟨⟨by decide, ?_, ?_⟩, ⟨⟨rfl, rfl, ?_⟩, rfl, rfl⟩,
        ⟨?_, ?_, rfl⟩⟩)⟩
    all_goals norm_num [ratGlobalFamilyOne, ratSplitRepFive, splitTwistChar, mkRatRep,
      unscalePsiChar, bcEulerNum, bcEulerDen, shiftProxyNum, shiftProxyDen, eulerPoly_eval,
      Fin.prod_univ_two, cayleyRationalParam, dualSatake, glTwo, matTwo_det]
  · refine ⟨⟨?_, ?_, ?_, ?_⟩, Or.inr (Or.inr (Or.inl rfl))⟩
    all_goals norm_num [ratGlobalFamilyOne, ratLinearShiftRepTwo, trivialEulerTwistChar, mkRatRep,
      bcEulerNum, bcEulerDen, shiftProxyNum, shiftProxyDen, eulerPoly_eval, Fin.prod_univ_two]
  · simp [ratGlobalFamilyOne] at hv

/-- Shear-conjugated and Weyl-permuted partner of `ratLocalRepOne`. -/
@[expose]
def ratIntertwinedPartner : LocalUnitaryRep ℚ 2 2 :=
  mkRatRep (glTwo 5 (-2) 3 (-1) (by norm_num)) 3 3 2 2 3 1 (-1) 0 0 0

/-- Non-trivial linear and Weyl intertwining of `ratIntertwinedPartner` and `ratLocalRepOne`. -/
theorem isIntertwinedLocalRep_ratPartner :
    IsIntertwinedLocalRep ratIntertwinedPartner ratLocalRepOne ∧
      ratIntertwinedPartner ≠ ratLocalRepOne := by
  have hPQ : matTwo (1 : ℚ) 1 0 1 * matTwo 1 (-1) 0 1 = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> norm_num [matTwo, Matrix.mul_apply, Fin.sum_univ_two]
  have hQP : matTwo (1 : ℚ) (-1) 0 1 * matTwo 1 1 0 1 = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> norm_num [matTwo, Matrix.mul_apply, Fin.sum_univ_two]
  refine ⟨⟨⟨Matrix.toLin'OfInv hPQ hQP, fun v ↦ ?_⟩,
      ⟨Equiv.swap 0 1, ?_, ?_⟩, ⟨Equiv.refl (Fin 2), rfl, rfl⟩, ⟨rfl, rfl, rfl⟩⟩, fun h ↦ ?_⟩
  · ext i; fin_cases i <;>
      simp [Matrix.toLin'OfInv, ratLocalRepOne, ratIntertwinedPartner, mkRatRep, glTwo, matTwo,
        Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> ring
  · ext i; fin_cases i <;> rfl
  · ext i; fin_cases i <;> rfl
  · have h0 := congrArg (fun x ↦ x.satake 0) h
    norm_num [ratLocalRepOne, ratIntertwinedPartner, mkRatRep] at h0

/-- Ground `0`-binder globalization of `ratIntertwinedPartner` at place $0$ of Family 1. -/
theorem isGlobalizedAt_ratFamOne :
    IsGlobalizedAt (pairVec ratGlobalFamilyOne ratGlobalFamilyTwo) 0 0 0
      ratIntertwinedPartner (scalePsiChar 2 (-1) (by norm_num) (by norm_num) ratTwistCharOne) :=
  ⟨by decide, rfl, ⟨isIntertwinedLocalRep_ratPartner.1, ⟨2, -1, by norm_num, by norm_num, rfl⟩⟩,
    isRegularPinnedAway_ratFamOne⟩

/-- Ground self-dual spherical representation over `ℚ` at $p = 3$ with $\alpha = (2, 1 / 2)$. -/
@[expose]
def ratSelfDualRep : LocalUnitaryRep ℚ 2 2 :=
  mkRatRep (glTwo 2 1 3 2 (by norm_num)) 3 2 (1 / 2) 2 (1 / 2) (-1) 1 0 0 0

/-- Closed `0`-binder verification of `IsSelfDualCentralPair` on `ratSelfDualRep`. -/
theorem isSelfDualCentralPair_ratSelfDual :
    IsSelfDualCentralPair ratSelfDualRep (inertTwistChar 1) := by
  have hPoly : eulerPoly (pairVec (2 : ℚ) (1 / 2)) 1 =
      eulerPoly (dualSatake (pairVec (2 : ℚ) (1 / 2))) 1 := by
    rw [eulerPoly, eulerPoly, Fin.prod_univ_two, Fin.prod_univ_two]
    simp only [pairVec_zero, pairVec_one, dualSatake]; norm_num; ring
  refine ⟨?_, ?_, ?_, ⟨rfl, rfl⟩⟩
  · simpa only [ratSelfDualRep, mkRatRep, inertTwistChar, inv_one] using hPoly
  · simpa only [ratSelfDualRep, mkRatRep, inertTwistChar, inv_one] using hPoly.symm
  · norm_num [bcEulerNum, ratSelfDualRep, mkRatRep, inertTwistChar, eulerPoly_eval,
      Fin.prod_univ_two, cayleyRationalParam, dualSatake]

/-- Central value evaluation at $s = 1 / 2$ on `ratSelfDualRep`. -/
theorem baseChangeGamma_ratSelfDual :
    baseChangeGamma 2 2 (1 / 2) ratSelfDualRep (inertTwistChar 1) = -1 := by
  rw [isLocalDualityMatchLaw_baseChange.2.1 2 2 ratSelfDualRep (inertTwistChar 1)
    isSelfDualCentralPair_ratSelfDual]
  norm_num [ratSelfDualRep, mkRatRep, inertTwistChar, glTwo, matTwo_det]

/-- Sharpness (a): `-baseChangeGamma` preserves local involution yet violates Axiom 10. -/
@[expose]
noncomputable def signScaledGamma {K : Type*} [Field K] (n d : ℕ) (s : K)
    (π : LocalUnitaryRep K n d) (χ : LocalTwistChar K) : K :=
  -baseChangeGamma n d s π χ

theorem sharpness_drop_global_product :
    signScaledGamma 2 2 0 ratLocalRepOne ratTwistCharOne *
        signScaledGamma 2 2 (1 - 0) (dualLocalRep ratLocalRepOne)
          (dualTwistChar ratTwistCharOne) = 1 ∧
      (∏ v ∈ ratGlobalFamilyOne.places,
        signScaledGamma 2 2 0 (ratGlobalFamilyOne.localRep v)
          (ratGlobalFamilyOne.localChar v)) = -1 ∧
      signScaledGamma 2 2 0 ratLocalRepOne ratTwistCharOne ≠
        baseChangeGamma 2 2 0 ratLocalRepOne ratTwistCharOne := by
  refine ⟨?_, ?_, ?_⟩
  · simp only [signScaledGamma, neg_mul_neg]
    exact isLocalDualityMatchLaw_baseChange.1 2 2 0 ratLocalRepOne ratTwistCharOne
      isRegularLocalPair_ratOne
  · obtain ⟨h0, h1, h2⟩ := baseChangeGamma_ratFamOne_values
    change ∏ v ∈ ({0, 1, 2} : Finset (Fin 4)), signScaledGamma 2 2 0
      (ratGlobalFamilyOne.localRep v) (ratGlobalFamilyOne.localChar v) = -1
    rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton]
    simp only [signScaledGamma, ratGlobalFamilyOne, quadVec_zero, quadVec_one, quadVec_two,
      h0, h1, h2]; norm_num
  · simp only [signScaledGamma, baseChangeGamma_ratFamOne_values.1]; norm_num

/-- Ground 3-place local value assignment on `Fin 4` matching `ratGlobalFamilyOne`. -/
@[expose]
def origPlaceGamma : Fin 4 → ℚ :=
  quadVec (-413343 / 89375) (-11875 / 13677) (651937 / 2617839) 1

/-- Simultaneous two-place sign flip at $v_0 = 0$ and $v_1 = 1$. -/
@[expose]
def doubleFlipPlaceGamma : Fin 4 → ℚ :=
  quadVec (413343 / 89375) (11875 / 13677) (651937 / 2617839) 1

/-- Sharpness (b): two-place sign flips preserve product $= 1$ without away-place pinning. -/
theorem sharpness_drop_away_pinning :
    (∏ v ∈ ratGlobalFamilyOne.places, origPlaceGamma v) = 1 ∧
      (∏ v ∈ ratGlobalFamilyOne.places, doubleFlipPlaceGamma v) = 1 ∧
      (∀ v ∈ ratGlobalFamilyOne.places, origPlaceGamma v ≠ 0) ∧
      doubleFlipPlaceGamma 0 ≠ origPlaceGamma 0 := by
  refine ⟨?_, ?_, fun v _ ↦ by fin_cases v <;> norm_num [origPlaceGamma],
    by norm_num [origPlaceGamma, doubleFlipPlaceGamma]⟩
  all_goals
    change ∏ v ∈ ({0, 1, 2} : Finset (Fin 4)), _ = 1
    rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton]
    norm_num [origPlaceGamma, doubleFlipPlaceGamma]

/-- Naive diagonal Satake doubling omitting `dualSatake` on $\overline{\alpha}$. -/
@[expose]
def naiveDiagonalLift {K : Type*} {n : ℕ} (α αBar : Fin n → K) : Fin (n + n) → K :=
  appendSatake α αBar

/-- Sharpness (c): omitting `dualSatake` in base change breaks self-duality and involution. -/
theorem sharpness_omit_conjugate_inverse :
    unramifiedGamma 9 (1 / 3 : ℚ) (bcSatakeLift (pairVec 2 4) (pairVec 2 4)) 1 1 = 1 ∧
      unramifiedGamma 9 (1 / 3 : ℚ) (naiveDiagonalLift (pairVec 2 4) (pairVec 2 4)) 1 1 =
        64 / 3025 ∧
      unramifiedGamma 9 (1 / 3 : ℚ) (naiveDiagonalLift (pairVec 2 4) (pairVec 2 4)) 1 1 *
          unramifiedGamma 9 ((9 : ℚ)⁻¹ * (1 / 3 : ℚ)⁻¹)
            (naiveDiagonalLift (pairVec 2 4) (pairVec 2 4)) 1 1 ≠ 1 := by
  refine ⟨?_, ?_, ?_⟩
  all_goals norm_num [unramifiedGamma, bcSatakeLift, naiveDiagonalLift, dualEulerPoly,
    eulerPoly_append, eulerPoly_eval, Fin.prod_univ_two, dualSatake]

end GroundProducersAndSharpness

end PaperLib.RepresentationTheory.ClassicalGroups.UnitaryGammaProduct
