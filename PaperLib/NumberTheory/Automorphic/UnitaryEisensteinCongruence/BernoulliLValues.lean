/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.NumberTheory.Bernoulli
public import Mathlib.NumberTheory.BernoulliPolynomials
public import Mathlib.NumberTheory.DirichletCharacter.Basic
public import Mathlib.NumberTheory.LSeries.DirichletContinuation
public import Mathlib.NumberTheory.LSeries.HurwitzZetaValues
public import Mathlib.NumberTheory.Padics.PadicIntegers
public import Mathlib.RingTheory.DiscreteValuationRing.Basic
public import PaperLib.NumberTheory.Iwasawa.SinnottCyclotomicUnits.HerbrandRibetStickelberger
public import PaperLib.NumberTheory.Padics.DirichletLFunction
public import TauCeti.NumberTheory.DirichletCharacter.GeneralizedBernoulli

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.NumberTheory.Padics.PadicIntegers

/-!
# Generalized Bernoulli Numbers, Dirichlet $L$-Values at Negative Integers, and $\ell$-Adic Bounds

Textbook arithmetic foundations for special values $L(1 - k, \chi) = -B_{k, \chi} / k$ of
Dirichlet $L$-functions at negative integers $1 - k$ ($k \ge 1$) and their $\ell$-adic valuations
$v_\ell(L(1 - k, \chi))$ over $\mathbb{Z}_\ell$, proved under standard Lean axioms.

Building directly on `DirichletCharacter.generalizedBernoulli`, `DirichletCharacter.LFunction`,
`HurwitzZeta.hurwitzZeta_neg_nat`, `PadicComplex.padicLFunction`, and
`HerbrandRibetStickelberger`, this module provides:

1. **Special $L$-values at negative integers**: `dirichletLValueNegInt k χ = -B_{k, χ} / k` in any
   commutative $\mathbb{Q}$-algebra, scalar-extension functoriality, trivial-character reduction to
   Mathlib's `bernoulli` / `bernoulli'`, parity vanishing, and exact identification with
   `HerbrandRibetStickelberger.generalizedBernoulliOne` at $k = 1$.
2. **Analytic and $p$-adic $L$-function interpolation bridges**: unconditional identity
   `DirichletCharacter.LFunction χ (1 - k) = dirichletLValueNegInt k χ` for $k \ge 2$ (and
   `riemannZeta (1 - k)` for all $k \ge 1$), together with the Kubota--Leopoldt interpolation
   bridge `PadicComplex.padicLFunction p χ (1 - k) = dirichletLValueNegInt k ψ` for the twisted
   modulus-`lcm(q, f)` character $\psi = \chi \omega^{-k}$.
3. **$\ell$-adic integrality, DVR valuation, and von Staudt--Clausen pole sharpness**: canonical
   lifting `padicIntOfRat` of $\ell$-integral rationals into $\mathbb{Z}_\ell$, exact identification
   of `IsDiscreteValuationRing.addVal ℤ_[ℓ]` with `padicValNat` and `padicValRat`, Kummer's
   $\ell$-integrality criterion for $L(1 - 2r, 1)$ when $(\ell - 1) \nmid 2r$ and $\ell \nmid 2r$,
   and sharp failure of $\ell$-integrality at von Staudt--Clausen poles $(\ell - 1) \mid 2r$.
4. **Exact arithmetic evaluations**: Ramanujan prime $(\ell = 691, k = 12)$ with
   $L(-11, 1) = 691 / 32760$ and $v_{691}(L(-11, 1)) = 1$; Kummer irregular prime
   $(\ell = 37, k = 32)$ with exact valuation $v_{37}(L(-31, 1)) = 1$ via Faulhaber's formula
   modulo $37^3$; and the prime-power quadratic character evaluation $L(-7, \chi_5) = 722 = 2 \cdot
   19^2$ with $v_{19}(L(-7, \chi_5)) = 2$.

## Main definitions

* `dirichletLValueNegInt`: algebraic special value $-B_{k, \chi} / k$ in a $\mathbb{Q}$-algebra.
* `padicIntOfRat`: canonical lift of an $\ell$-integral rational number into $\mathbb{Z}_\ell$.
* `padicLValueInt`: integral $\mathbb{Z}_\ell$-lift of an $\ell$-integral rational Dirichlet
  $L$-value $L(1 - k, \chi)$.
* `padicValLValue`: $\ell$-adic valuation $v_\ell(L(1 - k, \chi)) \in \mathbb{N}_\infty$.
* `kroneckerCharFive`: primitive even quadratic Dirichlet character $\chi_5$ modulo $5$.

## Main results

* `map_dirichletLValueNegInt`, `dirichletLValueNegInt_modOne`,
  `dirichletLValueNegInt_modOne_of_two_le`, `dirichletLValueNegInt_eq_zero_of_parity`,
  `dirichletLValueNegInt_one_eq_neg_generalizedBernoulliOne`.
* `dirichletLFunction_one_sub_eq_dirichletLValueNegInt`,
  `riemannZeta_one_sub_eq_dirichletLValueNegInt`,
  `padicLFunction_one_sub_eq_dirichletLValueNegInt`.
* `addVal_padicIntOfRat_eq_padicValNat`, `natCast_le_addVal_padicIntOfRat_iff`,
  `not_dvd_dirichletLValueNegInt_modOne_den`, `dvd_dirichletLValueNegInt_modOne_den_of_kummerPole`.
* `bernoulli_twelve_eq`, `dirichletLValueNegInt_twelve_modOne`, `padicValLValue_ramanujan_691`,
  `padicValLValue_kummer_37`, `dirichletLValueNegInt_kroneckerCharFive_eight`,
  `padicValLValue_kroneckerCharFive_19`.

## References

* L. C. Washington, *Introduction to Cyclotomic Fields*, 2nd ed., Graduate Texts in Mathematics
  **83**, Springer, New York, 1997, Chapters 4--5. ISBN `978-0-387-94762-4`.
* K. A. Ribet, *A modular construction of unramified $p$-extensions of $\mathbb{Q}(\mu_p)$*,
  Invent. Math. **34** (1976), 151--162, doi:10.1007/BF01403065.
* J. Bellaïche and G. Chenevier, *Formes non tempérées pour $\mathrm{U}(3)$ et conjectures de
  Bloch--Kato*, Ann. Sci. École Norm. Sup. (4) **37** (2004), 611--662,
  doi:10.1016/j.ansens.2004.04.001.
* M.-L. Hsieh, *Eisenstein congruence on unitary groups and Iwasawa main conjectures for CM
  fields*, J. Amer. Math. Soc. **27** (2014), no. 3, 753--862,
  doi:10.1090/S0894-0347-2014-00791-3.
-/

public noncomputable section

open scoped BigOperators
open PaperLib.NumberTheory.Iwasawa.SinnottCyclotomicUnits.HerbrandRibetStickelberger

namespace PaperLib.NumberTheory.Automorphic.UnitaryEisensteinCongruence

/-! ### 1. Algebraic Dirichlet $L$-Values $L(1 - k, \chi) = -B_{k, \chi} / k$ -/

section AlgebraicLValues

variable {A : Type*} [CommRing A] [Algebra ℚ A]

/-- Algebraic special value $L(1 - k, \chi) = -B_{k, \chi} / k$ of a Dirichlet character
$\chi : (\mathbb{Z}/N\mathbb{Z}) \to A$ at the negative integer $1 - k$ ($k \ge 1$), defined
via `DirichletCharacter.generalizedBernoulli`. -/
def dirichletLValueNegInt {N : ℕ} [NeZero N] (k : ℕ) (χ : DirichletCharacter A N) : A :=
  -(χ.generalizedBernoulli k) * algebraMap ℚ A (k : ℚ)⁻¹

/-- Scalar-extension compatibility of `dirichletLValueNegInt` along any $\mathbb{Q}$-algebra
homomorphism `f : A →ₐ[ℚ] B`. -/
theorem map_dirichletLValueNegInt {B : Type*} [CommRing B] [Algebra ℚ B]
    {N : ℕ} [NeZero N] (k : ℕ) (χ : DirichletCharacter A N) (f : A →ₐ[ℚ] B) :
    f (dirichletLValueNegInt k χ) =
      dirichletLValueNegInt k (χ.ringHomComp (f : A →+* B) : DirichletCharacter B N) := by
  simp only [dirichletLValueNegInt, map_mul, map_neg, DirichletCharacter.map_generalizedBernoulli,
    AlgHom.commutes]

/-- In a field of characteristic zero, `dirichletLValueNegInt k χ = -B_{k, χ} / k`. -/
theorem dirichletLValueNegInt_eq_neg_div {K : Type*} [Field K] [CharZero K]
    {N : ℕ} [NeZero N] (k : ℕ) (χ : DirichletCharacter K N) :
    dirichletLValueNegInt k χ = -(χ.generalizedBernoulli k) / (k : K) := by
  simp only [dirichletLValueNegInt, eq_ratCast, Rat.cast_inv, Rat.cast_natCast, div_eq_mul_inv]

/-- At modulus $1$, `dirichletLValueNegInt k χ` equals the image of `-bernoulli' k / k`. -/
theorem dirichletLValueNegInt_modOne (k : ℕ) (χ : DirichletCharacter A 1) :
    dirichletLValueNegInt k χ = algebraMap ℚ A (-bernoulli' k / (k : ℚ)) := by
  simp only [dirichletLValueNegInt, DirichletCharacter.generalizedBernoulli_modOne, ← map_neg,
    ← map_mul, div_eq_mul_inv]

/-- At modulus $1$ for every $k \neq 1$, `dirichletLValueNegInt k χ` equals `-bernoulli k / k`. -/
theorem dirichletLValueNegInt_modOne_of_ne_one {k : ℕ} (hk : k ≠ 1)
    (χ : DirichletCharacter A 1) :
    dirichletLValueNegInt k χ = algebraMap ℚ A (-bernoulli k / (k : ℚ)) := by
  rw [dirichletLValueNegInt_modOne, bernoulli_eq_bernoulli'_of_ne_one hk]

/-- Parity vanishing: `dirichletLValueNegInt k χ = 0` whenever $\chi(-1) = -(-1)^k$ (except for
$k = 1, N = 1$). -/
theorem dirichletLValueNegInt_eq_zero_of_parity {N : ℕ} [NeZero N]
    {χ : DirichletCharacter A N} {k : ℕ} (hk : k ≠ 1 ∨ N ≠ 1)
    (hχ : χ (-1) = -(-1 : A) ^ k) :
    dirichletLValueNegInt k χ = 0 := by
  simp only [dirichletLValueNegInt,
    DirichletCharacter.generalizedBernoulli_eq_zero_of_apply_neg_one_eq_neg hk hχ, neg_zero,
    zero_mul]

/-- Exact bridge at $k = 1$ ($N \ge 2$) between `dirichletLValueNegInt 1 χ` and
`HerbrandRibetStickelberger.generalizedBernoulliOne`. -/
theorem dirichletLValueNegInt_one_eq_neg_generalizedBernoulliOne {N : ℕ} [NeZero N]
    (hN : 2 ≤ N) (χ : DirichletCharacter A N) :
    dirichletLValueNegInt 1 χ =
      -generalizedBernoulliOne N (fun u : (ZMod N)ˣ ↦ χ (u : ZMod N)) := by
  have hsum_eq :
      χ.generalizedBernoulli 1 =
        generalizedBernoulliOne N (fun u : (ZMod N)ˣ ↦ χ (u : ZMod N)) := by
    rw [DirichletCharacter.generalizedBernoulli_def]
    simp only [Nat.cast_one, sub_self, zpow_zero, map_one, one_mul, Polynomial.bernoulli_one,
      Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
    change _ = ∑ a : (ZMod N)ˣ,
      χ (a : ZMod N) * algebraMap ℚ A (bernoulliOneLinear (fractionalStickelbergerTerm N a))
    have hsplit :
        (∑ a : ZMod N,
          χ a * algebraMap ℚ A ((((if a = 0 then N else a.val : ℕ) : ℚ) / (N : ℚ)) - 2⁻¹)) =
        ∑ a ∈ (Finset.univ : Finset (ZMod N)).filter IsUnit,
          χ a * algebraMap ℚ A (((a.val : ℚ) / (N : ℚ)) - 2⁻¹) := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ IsUnit]
      have hnu :
          ∑ a ∈ (Finset.univ : Finset (ZMod N)).filter (fun x ↦ ¬ IsUnit x),
            χ a * algebraMap ℚ A ((((if a = 0 then N else a.val : ℕ) : ℚ) / (N : ℚ)) - 2⁻¹) =
              0 := by
        refine Finset.sum_eq_zero fun a ha ↦ ?_
        rw [χ.map_nonunit (Finset.mem_filter.mp ha).2, zero_mul]
      rw [hnu, add_zero]
      refine Finset.sum_congr rfl fun a ha ↦ ?_
      have ha0 : a ≠ 0 := by
        rintro rfl
        have hu := (Finset.mem_filter.mp ha).2
        have : N = 1 := ZMod.subsingleton_iff.mp (subsingleton_of_zero_eq_one (by
          rcases hu with ⟨u, hu⟩
          have h1 := congrArg (fun x : ZMod N ↦ (u⁻¹ : (ZMod N)ˣ) * x) hu
          simp only [mul_zero, Units.inv_mul] at h1
          exact h1.symm))
        omega
      simp only [ha0, ↓reduceIte]
    rw [hsplit]
    refine Finset.sum_bij (fun (a : ZMod N) ha ↦ (Finset.mem_filter.mp ha).2.unit)
      (fun _ _ ↦ Finset.mem_univ _)
      (fun a₁ ha₁ a₂ ha₂ h ↦ by
        have hval := congrArg (fun u : (ZMod N)ˣ ↦ (u : ZMod N)) h
        simpa only [IsUnit.unit_spec] using hval)
      (fun u _ ↦ ⟨(u : ZMod N), Finset.mem_filter.mpr ⟨Finset.mem_univ _, u.isUnit⟩,
        Units.ext rfl⟩)
      (fun a ha ↦ ?_)
    have hspec : (((Finset.mem_filter.mp ha).2.unit : (ZMod N)ˣ) : ZMod N) = a :=
      (Finset.mem_filter.mp ha).2.unit_spec
    have hterm :
        bernoulliOneLinear (fractionalStickelbergerTerm N (Finset.mem_filter.mp ha).2.unit) =
          ((a.val : ℚ) / (N : ℚ)) - 2⁻¹ := by
      change (((((Finset.mem_filter.mp ha).2.unit : (ZMod N)ˣ) : ZMod N).val : ℚ) / (N : ℚ)) +
        bernoulli 1 = ((a.val : ℚ) / (N : ℚ)) - 2⁻¹
      rw [hspec, bernoulli_one]
      ring
    rw [hterm, hspec]
  simp only [dirichletLValueNegInt, Nat.cast_one, inv_one, map_one, mul_one, hsum_eq]

end AlgebraicLValues

/-! ### 2. Analytic `DirichletCharacter.LFunction` and Kubota--Leopoldt `padicLFunction` Bridges -/

section AnalyticAndPadicBridges

/-- **Analytic Dirichlet $L$-function evaluation at negative integers**: for every modulus
$N \ge 1$, complex Dirichlet character $\chi : (\mathbb{Z}/N\mathbb{Z}) \to \mathbb{C}$, and
$k \ge 2$, Mathlib's analytically continued $L(1 - k, \chi)$ equals
`dirichletLValueNegInt k χ = -B_{k, χ}/k`. -/
theorem dirichletLFunction_one_sub_eq_dirichletLValueNegInt {N : ℕ} [NeZero N]
    (χ : DirichletCharacter ℂ N) {k : ℕ} (hk : 2 ≤ k) :
    DirichletCharacter.LFunction χ (1 - (k : ℂ)) = dirichletLValueNegInt k χ := by
  have hm_ne : k - 1 ≠ 0 := by omega
  have h1sub : (1 : ℂ) - (k : ℂ) = -((k - 1 : ℕ) : ℂ) := by
    have hk1 : (k : ℂ) = ((k - 1 : ℕ) : ℂ) + 1 := by
      exact_mod_cast (Nat.sub_add_cancel (by omega : 1 ≤ k)).symm
    rw [hk1]
    ring
  rw [DirichletCharacter.LFunction, ZMod.LFunction, h1sub, neg_neg, Complex.cpow_natCast]
  rw [dirichletLValueNegInt_eq_neg_div,
    DirichletCharacter.generalizedBernoulli_eq_pow_mul_sum_bernoulli_eval χ hk]
  have hterm : ∀ j : ZMod N,
      χ j * HurwitzZeta.hurwitzZeta (ZMod.toAddCircle j) (-((k - 1 : ℕ) : ℂ)) =
        -(1 / (k : ℂ)) *
          (χ j * algebraMap ℚ ℂ ((Polynomial.bernoulli k).eval ((j.val : ℚ) / (N : ℚ)))) := by
    intro j
    have hj_mem : ((j.val : ℝ) / (N : ℝ)) ∈ Set.Icc (0 : ℝ) 1 := by
      refine Set.mem_Icc.mpr ⟨by positivity, ?_⟩
      exact (div_le_one (Nat.cast_pos.mpr (NeZero.pos N))).mpr (Nat.cast_le.mpr (ZMod.val_lt j).le)
    rw [ZMod.toAddCircle_apply, HurwitzZeta.hurwitzZeta_neg_nat hm_ne hj_mem]
    have hsucc : k - 1 + 1 = k := Nat.sub_add_cancel (by omega : 1 ≤ k)
    have hsuccC : ((k - 1 : ℕ) : ℂ) + 1 = (k : ℂ) := by exact_mod_cast hsucc
    rw [hsucc, hsuccC]
    have heval :
        ((Polynomial.bernoulli k).map (algebraMap ℚ ℂ)).eval (((j.val : ℝ) / (N : ℝ) : ℝ) : ℂ) =
          algebraMap ℚ ℂ ((Polynomial.bernoulli k).eval ((j.val : ℚ) / (N : ℚ))) := by
      have harg : (((j.val : ℝ) / (N : ℝ) : ℝ) : ℂ) = algebraMap ℚ ℂ ((j.val : ℚ) / (N : ℚ)) := by
        simp only [Complex.ofReal_div, Complex.ofReal_natCast, eq_ratCast, Rat.cast_div,
          Rat.cast_natCast]
      rw [harg, Polynomial.eval_map, Polynomial.eval₂_at_apply]
    rw [heval]
    ring
  simp_rw [hterm, ← Finset.mul_sum]
  ring

/-- For every $k \ge 1$, Mathlib's Riemann zeta value `riemannZeta (1 - k)` equals
`dirichletLValueNegInt k (1 : DirichletCharacter ℂ 1)`. -/
theorem riemannZeta_one_sub_eq_dirichletLValueNegInt {k : ℕ} (hk : 1 ≤ k) :
    riemannZeta (1 - (k : ℂ)) = dirichletLValueNegInt k (1 : DirichletCharacter ℂ 1) := by
  have h1sub : (1 : ℂ) - (k : ℂ) = -((k - 1 : ℕ) : ℂ) := by
    have hk1 : (k : ℂ) = ((k - 1 : ℕ) : ℂ) + 1 := by
      exact_mod_cast (Nat.sub_add_cancel hk).symm
    rw [hk1]
    ring
  rw [h1sub, riemannZeta_neg_nat_eq_bernoulli', dirichletLValueNegInt_modOne]
  have hsucc : k - 1 + 1 = k := Nat.sub_add_cancel hk
  have hsuccC : ((k - 1 : ℕ) : ℂ) + 1 = (k : ℂ) := by exact_mod_cast hsucc
  rw [hsucc, hsuccC]
  simp only [eq_ratCast, Rat.cast_div, Rat.cast_neg, Rat.cast_natCast]

/-- Combined modulus $\mathrm{lcm}(q_p, f)$ for the Teichmüller-twisted Dirichlet character
appearing in the Kubota--Leopoldt interpolation formula at $1 - k$. -/
def padicLTwistConductor (p f : ℕ) : ℕ :=
  Nat.lcm (PadicComplex.teichmullerConductor p) f

instance instNeZero_padicLTwistConductor (p f : ℕ) [Fact p.Prime] [NeZero f] :
    NeZero (padicLTwistConductor p f) :=
  ⟨Nat.lcm_ne_zero PadicComplex.teichmullerConductor_ne_zero (NeZero.ne f)⟩

/-- The modulus-$\mathrm{lcm}(q_p, f)$ Teichmüller-twisted character $\chi \cdot \omega^{-k}$
encoding the $p$-depleted generalized Bernoulli value in Kubota--Leopoldt interpolation. -/
def padicLTwistChar (p : ℕ) [Fact p.Prime] {f : ℕ}
    (χ : DirichletCharacter ℂ_[p] f) (k : ℕ) :
    DirichletCharacter ℂ_[p] (padicLTwistConductor p f) :=
  DirichletCharacter.changeLevel (Nat.dvd_lcm_right _ _) χ *
    DirichletCharacter.changeLevel (Nat.dvd_lcm_left _ _)
      (PadicComplex.teichmullerPow p (-(k : ℤ)))

/-- **Kubota--Leopoldt $p$-adic $L$-function interpolation bridge**: for any prime $p$, modulus
$f \ge 1$, Dirichlet character $\chi : (\mathbb{Z}/f\mathbb{Z}) \to \mathbb{C}_p$, and integer
$k \ge 1$, the Kubota--Leopoldt value $L_p(1 - k, \chi)$ equals `dirichletLValueNegInt k` applied
to `padicLTwistChar p χ k` (which automatically encodes the removed Euler factor at $p$). -/
theorem padicLFunction_one_sub_eq_dirichletLValueNegInt (p : ℕ) [hp : Fact p.Prime]
    {f : ℕ} [NeZero f] (χ : DirichletCharacter ℂ_[p] f) {k : ℕ} (hk : 1 ≤ k) :
    PadicComplex.padicLFunction p χ (1 - (k : ℂ_[p])) =
      dirichletLValueNegInt k (padicLTwistChar p χ k) := by
  let F : ℕ := padicLTwistConductor p f
  let ψ : DirichletCharacter ℂ_[p] F := padicLTwistChar p χ k
  have hFq : PadicComplex.teichmullerConductor p ∣ F := Nat.dvd_lcm_left _ _
  have hFf : f ∣ F := Nat.dvd_lcm_right _ _
  have hF0 : F ≠ 0 := NeZero.ne F
  have hpF : p ∣ F := PadicComplex.dvd_teichmullerConductor.trans hFq
  have hk_eq : k = (k - 1) + 1 := (Nat.sub_add_cancel hk).symm
  have hkC : (k : ℂ_[p]) = (((k - 1) + 1 : ℕ) : ℂ_[p]) := by exact_mod_cast hk_eq
  change PadicComplex.padicLFunction p χ (1 - (k : ℂ_[p])) = dirichletLValueNegInt k ψ
  rw [hkC, PadicComplex.padicLFunction_one_sub_natCast_succ χ hFq hFf hF0 (k - 1), ← hkC, ← hk_eq,
    dirichletLValueNegInt, DirichletCharacter.generalizedBernoulli_def]
  have hexp : (k : ℤ) - 1 = ((k - 1 : ℕ) : ℤ) := by omega
  rw [hexp, zpow_natCast, map_pow, map_natCast, eq_ratCast, Rat.cast_inv, Rat.cast_natCast]
  have hsum_eq :
      (∑ a ∈ (Finset.Icc 1 F).filter (fun a ↦ ¬ p ∣ a),
        χ (a : ZMod f) *
          (PadicComplex.teichmullerDirichletChar p
            (a : ZMod (PadicComplex.teichmullerConductor p)))⁻¹ ^ k *
          (((Polynomial.bernoulli k).eval ((a : ℚ) / (F : ℚ)) : ℚ) : ℂ_[p])) =
      ∑ a : ZMod F,
        ψ a * algebraMap ℚ ℂ_[p]
          ((Polynomial.bernoulli k).eval (((if a = 0 then F else a.val : ℕ) : ℚ) / (F : ℚ))) := by
    have hsplit :
        (∑ a : ZMod F,
          ψ a * algebraMap ℚ ℂ_[p]
            ((Polynomial.bernoulli k).eval
              (((if a = 0 then F else a.val : ℕ) : ℚ) / (F : ℚ)))) =
        ∑ a ∈ (Finset.Icc 1 F).filter (fun a ↦ ¬ p ∣ a),
          ψ (a : ZMod F) * algebraMap ℚ ℂ_[p]
            ((Polynomial.bernoulli k).eval ((a : ℚ) / (F : ℚ))) := by
      have hbij :
          (∑ a : ZMod F,
            ψ a * algebraMap ℚ ℂ_[p]
              ((Polynomial.bernoulli k).eval
                (((if a = 0 then F else a.val : ℕ) : ℚ) / (F : ℚ)))) =
          ∑ n ∈ Finset.Icc 1 F,
            ψ (n : ZMod F) * algebraMap ℚ ℂ_[p]
              ((Polynomial.bernoulli k).eval ((n : ℚ) / (F : ℚ))) := by
        refine Finset.sum_bij (fun (a : ZMod F) _ ↦ if a = 0 then F else a.val) ?_ ?_ ?_ ?_
        · intro a _
          rw [Finset.mem_Icc]
          by_cases ha : a = 0
          · simp only [ha, ↓reduceIte]
            exact ⟨by omega, le_rfl⟩
          · simp only [ha, ↓reduceIte]
            have hv0 : a.val ≠ 0 := fun h0 ↦ ha ((ZMod.val_eq_zero a).mp h0)
            exact ⟨by omega, (ZMod.val_lt a).le⟩
        · intro a₁ _ a₂ _ heq
          by_cases h1 : a₁ = 0 <;> by_cases h2 : a₂ = 0
          · rw [h1, h2]
          · simp only [h1, h2, ↓reduceIte] at heq
            exact absurd heq (ZMod.val_lt a₂).ne'
          · simp only [h1, h2, ↓reduceIte] at heq
            exact absurd heq (ZMod.val_lt a₁).ne
          · simp only [h1, h2, ↓reduceIte] at heq
            exact ZMod.val_injective F heq
        · intro n hn
          rw [Finset.mem_Icc] at hn
          refine ⟨(n : ZMod F), Finset.mem_univ _, ?_⟩
          by_cases hnf : n = F
          · subst hnf
            simp only [ZMod.natCast_self, ↓reduceIte]
          · have hlt : n < F := lt_of_le_of_ne hn.2 hnf
            have hne : (n : ZMod F) ≠ 0 := by
              intro h0
              have hv := ZMod.val_natCast_of_lt hlt
              rw [h0, ZMod.val_zero] at hv
              omega
            simp only [hne, ↓reduceIte, ZMod.val_natCast_of_lt hlt]
        · intro a _
          by_cases ha : a = 0
          · simp only [ha, ↓reduceIte, ZMod.natCast_self]
          · simp only [ha, ↓reduceIte, ZMod.natCast_zmod_val]
      rw [hbij, ← Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 F) (fun a ↦ ¬ p ∣ a)]
      have hdiv_zero :
          ∑ a ∈ (Finset.Icc 1 F).filter (fun a ↦ ¬ ¬ p ∣ a),
            ψ (a : ZMod F) * algebraMap ℚ ℂ_[p]
              ((Polynomial.bernoulli k).eval ((a : ℚ) / (F : ℚ))) = 0 := by
        refine Finset.sum_eq_zero fun a ha ↦ ?_
        have hpa : p ∣ a := not_not.mp (Finset.mem_filter.mp ha).2
        have hnu : ¬ IsUnit (a : ZMod F) := by
          rw [ZMod.isUnit_iff_coprime]
          intro hcop
          have hp1 : p ∣ 1 := hcop ▸ Nat.dvd_gcd hpa hpF
          exact hp.out.not_dvd_one hp1
        rw [ψ.map_nonunit hnu, zero_mul]
      rw [hdiv_zero, add_zero]
    rw [hsplit]
    refine Finset.sum_congr rfl fun a ha ↦ ?_
    have hpa : ¬ p ∣ a := (Finset.mem_filter.mp ha).2
    have hpaZ : ¬ (p : ℤ) ∣ (a : ℤ) := fun hd ↦ hpa (Int.natCast_dvd_natCast.mp hd)
    have hcast_eq :
        algebraMap ℚ ℂ_[p] ((Polynomial.bernoulli k).eval ((a : ℚ) / (F : ℚ))) =
          (((Polynomial.bernoulli k).eval ((a : ℚ) / (F : ℚ)) : ℚ) : ℂ_[p]) := rfl
    rw [hcast_eq]
    congr 1
    have hψ_apply : ψ (a : ZMod F) =
        DirichletCharacter.changeLevel hFf χ (a : ZMod F) *
          DirichletCharacter.changeLevel hFq
            (PadicComplex.teichmullerPow p (-(k : ℤ))) (a : ZMod F) := rfl
    rw [hψ_apply]
    by_cases hcop : a.Coprime F
    · have hcopZ : IsCoprime (a : ℤ) (F : ℤ) :=
        Int.isCoprime_iff_nat_coprime.mpr (by simpa only [Int.natAbs_natCast] using hcop)
      have hω :
          PadicComplex.teichmullerPow p (-(k : ℤ))
              (a : ZMod (PadicComplex.teichmullerConductor p)) =
            (PadicComplex.teichmullerDirichletChar p
              (a : ZMod (PadicComplex.teichmullerConductor p)))⁻¹ ^ k := by
        have h1 := PadicComplex.teichmullerPow_apply_intCast (p := p) (-(k : ℤ)) hpaZ
        rw [Int.cast_natCast, zpow_neg, zpow_natCast, ← inv_pow] at h1
        exact h1
      have hch1 : DirichletCharacter.changeLevel hFf χ (a : ZMod F) = χ (a : ZMod f) := by
        simpa only [Int.cast_natCast] using
          DirichletCharacter.changeLevel_eq_cast_of_dvd' (χ := χ) hFf hcopZ
      have hch2 : DirichletCharacter.changeLevel hFq (PadicComplex.teichmullerPow p (-(k : ℤ)))
            (a : ZMod F) =
          PadicComplex.teichmullerPow p (-(k : ℤ))
            (a : ZMod (PadicComplex.teichmullerConductor p)) := by
        simpa only [Int.cast_natCast] using
          DirichletCharacter.changeLevel_eq_cast_of_dvd'
            (χ := PadicComplex.teichmullerPow p (-(k : ℤ))) hFq hcopZ
      rw [hch1, hch2, hω]
    · have hnuF : ¬ IsUnit (a : ZMod F) := by rwa [ZMod.isUnit_iff_coprime]
      have hcop_q : a.Coprime (PadicComplex.teichmullerConductor p) := by
        by_cases hp2 : p = 2
        · subst hp2
          rw [PadicComplex.teichmullerConductor_two]
          exact ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr hpa).symm.pow_right 2
        · rw [PadicComplex.teichmullerConductor_of_ne_two hp2]
          exact ((Nat.Prime.coprime_iff_not_dvd hp.out).mpr hpa).symm
      have hnuf : ¬ a.Coprime f := fun hcopf ↦ hcop (by
        have hmul : a.Coprime (PadicComplex.teichmullerConductor p * f) := hcop_q.mul_right hcopf
        exact hmul.coprime_dvd_right (Nat.lcm_dvd_mul _ _))
      have hnuf' : ¬ IsUnit (a : ZMod f) := by rwa [ZMod.isUnit_iff_coprime]
      rw [MulChar.map_nonunit _ hnuF, MulChar.map_nonunit _ hnuf', zero_mul, zero_mul]
  rw [hsum_eq]
  ring

end AnalyticAndPadicBridges

/-! ### 3. $\ell$-Adic Integrality, Additive DVR Valuations, and Kummer Pole Sharpness -/

section PadicIntegralityAndValuations

/-- Every $\ell$-integral rational number ($\ell \nmid q.\mathrm{den}$) satisfies
$\|q\|_{\mathbb{Q}_\ell} \le 1$. -/
theorem norm_ratCast_le_one_of_not_dvd_den {ℓ : ℕ} [Fact ℓ.Prime] {q : ℚ}
    (hq : ¬ ℓ ∣ q.den) : ‖(q : ℚ_[ℓ])‖ ≤ 1 := by
  have hden_norm : ‖(q.den : ℚ_[ℓ])‖ = 1 := by
    have hu : IsUnit (q.den : ℤ_[ℓ]) := PadicInt.isUnit_natCast_iff.mpr hq
    simpa only [PadicInt.norm_def, PadicInt.coe_natCast] using PadicInt.isUnit_iff.mp hu
  have hq_eq : (q : ℚ_[ℓ]) = (q.num : ℚ_[ℓ]) / (q.den : ℚ_[ℓ]) := by
    conv_lhs => rw [← Rat.num_div_den q]
    simp only [Rat.cast_div, Rat.cast_intCast, Rat.cast_natCast]
  rw [hq_eq, norm_div, hden_norm, div_one]
  exact Padic.norm_int_le_one q.num

/-- Canonical lift of an $\ell$-integral rational number ($\ell \nmid q.\mathrm{den}$) into the
ring of $\ell$-adic integers $\mathbb{Z}_\ell$. -/
def padicIntOfRat (ℓ : ℕ) [Fact ℓ.Prime] (q : ℚ) (hq : ¬ ℓ ∣ q.den) : ℤ_[ℓ] :=
  Padic.lift (q : ℚ_[ℓ]) (norm_ratCast_le_one_of_not_dvd_den hq)

/-- Coercion of `padicIntOfRat ℓ q hq` into $\mathbb{Q}_\ell$ equals `(q : ℚ_[ℓ])`. -/
@[simp]
theorem coe_padicIntOfRat (ℓ : ℕ) [Fact ℓ.Prime] (q : ℚ) (hq : ¬ ℓ ∣ q.den) :
    ((padicIntOfRat ℓ q hq : ℤ_[ℓ]) : ℚ_[ℓ]) = (q : ℚ_[ℓ]) :=
  PadicInt.coe_lift (norm_ratCast_le_one_of_not_dvd_den hq)

/-- `padicIntOfRat ℓ q hq = 0` if and only if `q = 0`. -/
theorem padicIntOfRat_eq_zero_iff {ℓ : ℕ} [Fact ℓ.Prime] {q : ℚ} (hq : ¬ ℓ ∣ q.den) :
    padicIntOfRat ℓ q hq = 0 ↔ q = 0 := by
  constructor
  · intro h0
    have hQ : (q : ℚ_[ℓ]) = 0 := by
      have := congrArg (fun x : ℤ_[ℓ] ↦ (x : ℚ_[ℓ])) h0
      simpa only [coe_padicIntOfRat, PadicInt.coe_zero] using this
    exact Rat.cast_eq_zero.mp hQ
  · intro hq0
    apply PadicInt.ext
    rw [coe_padicIntOfRat, hq0, Rat.cast_zero, PadicInt.coe_zero]

/-- Multiplicativity of `padicIntOfRat` on products of $\ell$-integral rationals. -/
theorem padicIntOfRat_mul {ℓ : ℕ} [Fact ℓ.Prime] {q₁ q₂ : ℚ}
    (h₁ : ¬ ℓ ∣ q₁.den) (h₂ : ¬ ℓ ∣ q₂.den) (h₁₂ : ¬ ℓ ∣ (q₁ * q₂).den) :
    padicIntOfRat ℓ (q₁ * q₂) h₁₂ = padicIntOfRat ℓ q₁ h₁ * padicIntOfRat ℓ q₂ h₂ := by
  apply PadicInt.ext
  rw [coe_padicIntOfRat, PadicInt.coe_mul, coe_padicIntOfRat, coe_padicIntOfRat, Rat.cast_mul]

/-- An $\ell$-integral rational with $\ell \nmid q.\mathrm{num}.\mathrm{natAbs}$ lifts to a unit
in $\mathbb{Z}_\ell$. -/
theorem isUnit_padicIntOfRat_of_not_dvd {ℓ : ℕ} [Fact ℓ.Prime] {q : ℚ}
    (hden : ¬ ℓ ∣ q.den) (hnum : ¬ ℓ ∣ q.num.natAbs) :
    IsUnit (padicIntOfRat ℓ q hden) := by
  have hden_norm : ‖(q.den : ℚ_[ℓ])‖ = 1 := by
    have hu : IsUnit (q.den : ℤ_[ℓ]) := PadicInt.isUnit_natCast_iff.mpr hden
    simpa only [PadicInt.norm_def, PadicInt.coe_natCast] using PadicInt.isUnit_iff.mp hu
  have hnum_norm : ‖(q.num : ℚ_[ℓ])‖ = 1 := by
    have hnumZ : ¬ (ℓ : ℤ) ∣ q.num := fun hd ↦ hnum (Int.natCast_dvd.mp hd)
    have hu : IsUnit (q.num : ℤ_[ℓ]) := PadicInt.isUnit_intCast_iff.mpr hnumZ
    simpa only [PadicInt.norm_def, PadicInt.coe_intCast] using PadicInt.isUnit_iff.mp hu
  rw [PadicInt.isUnit_iff, PadicInt.norm_def, coe_padicIntOfRat]
  have hq_eq : (q : ℚ_[ℓ]) = (q.num : ℚ_[ℓ]) / (q.den : ℚ_[ℓ]) := by
    conv_lhs => rw [← Rat.num_div_den q]
    simp only [Rat.cast_div, Rat.cast_intCast, Rat.cast_natCast]
  rw [hq_eq, norm_div, hnum_norm, hden_norm, div_one]

/-- Exact DVR additive valuation of `padicIntOfRat ℓ q hq` equals `padicValNat ℓ q.num.natAbs`
for every nonzero $\ell$-integral rational $q$. -/
theorem addVal_padicIntOfRat_eq_padicValNat {ℓ : ℕ} [hℓ : Fact ℓ.Prime] {q : ℚ}
    (hq0 : q ≠ 0) (hq : ¬ ℓ ∣ q.den) :
    IsDiscreteValuationRing.addVal ℤ_[ℓ] (padicIntOfRat ℓ q hq) =
      (padicValNat ℓ q.num.natAbs : ℕ∞) := by
  have hnum0 : q.num ≠ 0 := Rat.num_ne_zero.mpr hq0
  have hna0 : q.num.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hnum0
  have hden_unit : IsUnit (q.den : ℤ_[ℓ]) := PadicInt.isUnit_natCast_iff.mpr hq
  have hmul : (q.den : ℤ_[ℓ]) * padicIntOfRat ℓ q hq = (q.num : ℤ_[ℓ]) := by
    apply PadicInt.ext
    rw [PadicInt.coe_mul, PadicInt.coe_natCast, coe_padicIntOfRat, PadicInt.coe_intCast]
    have hmulQ : (q.den : ℚ) * q = (q.num : ℚ) := by
      rw [mul_comm]
      exact Rat.mul_den_eq_num q
    exact_mod_cast hmulQ
  have hval_num :
      IsDiscreteValuationRing.addVal ℤ_[ℓ] (q.num : ℤ_[ℓ]) =
        IsDiscreteValuationRing.addVal ℤ_[ℓ] ((q.num.natAbs : ℕ) : ℤ_[ℓ]) := by
    cases Int.natAbs_eq q.num with
    | inl h =>
      have h' : (q.num : ℤ_[ℓ]) = ((q.num.natAbs : ℕ) : ℤ_[ℓ]) := by
        rw [← Int.cast_natCast, ← h]
      rw [h']
    | inr h =>
      have h' : (q.num : ℤ_[ℓ]) = -((q.num.natAbs : ℕ) : ℤ_[ℓ]) := by
        rw [← Int.cast_natCast, ← Int.cast_neg, ← h]
      rw [h', show -((q.num.natAbs : ℕ) : ℤ_[ℓ]) = (-1 : ℤ_[ℓ]) * ((q.num.natAbs : ℕ) : ℤ_[ℓ])
        by ring, IsDiscreteValuationRing.addVal_mul,
        IsDiscreteValuationRing.addVal_eq_zero_iff.mpr isUnit_one.neg, zero_add]
  have hval_nat :
      IsDiscreteValuationRing.addVal ℤ_[ℓ] ((q.num.natAbs : ℕ) : ℤ_[ℓ]) =
        (padicValNat ℓ q.num.natAbs : ℕ∞) := by
    let r : ℕ := q.num.natAbs.divMaxPow ℓ
    have hr_eq : q.num.natAbs = ℓ ^ padicValNat ℓ q.num.natAbs * r := by
      dsimp only [r]
      rw [mul_comm, Nat.divMaxPow_mul_pow_padicValNat]
    have hr_not : ¬ ℓ ∣ r := Nat.not_dvd_divMaxPow hℓ.out.one_lt hna0
    have hr_unit : IsUnit (r : ℤ_[ℓ]) := PadicInt.isUnit_natCast_iff.mpr hr_not
    have hπ : Irreducible (ℓ : ℤ_[ℓ]) := by
      rw [IsDiscreteValuationRing.irreducible_iff_uniformizer]
      exact PadicInt.maximalIdeal_eq_span_p
    conv_lhs => rw [hr_eq]
    rw [Nat.cast_mul, Nat.cast_pow, IsDiscreteValuationRing.addVal_mul,
      IsDiscreteValuationRing.addVal_eq_zero_iff.mpr hr_unit, add_zero, hπ.addVal_pow]
  have hval_eq := congrArg (IsDiscreteValuationRing.addVal ℤ_[ℓ]) hmul
  rw [IsDiscreteValuationRing.addVal_mul,
    IsDiscreteValuationRing.addVal_eq_zero_iff.mpr hden_unit, zero_add, hval_num, hval_nat]
      at hval_eq
  exact hval_eq

/-- Exact agreement between `addVal ℤ_[ℓ] (padicIntOfRat ℓ q hq)` and Mathlib's `padicValRat ℓ q`
for every nonzero $\ell$-integral rational $q$. -/
theorem addVal_padicIntOfRat_eq_padicValRat {ℓ : ℕ} [Fact ℓ.Prime] {q : ℚ}
    (hq0 : q ≠ 0) (hq : ¬ ℓ ∣ q.den) :
    padicValRat ℓ q = (padicValNat ℓ q.num.natAbs : ℤ) ∧
      IsDiscreteValuationRing.addVal ℤ_[ℓ] (padicIntOfRat ℓ q hq) =
        (Int.toNat (padicValRat ℓ q) : ℕ∞) := by
  have hrat : padicValRat ℓ q = (padicValNat ℓ q.num.natAbs : ℤ) := by
    rw [padicValRat_def, padicValInt, Nat.padicValNat_def, multiplicity_eq_zero_of_not_dvd hq,
      Nat.cast_zero, sub_zero]
  refine ⟨hrat, ?_⟩
  rw [addVal_padicIntOfRat_eq_padicValNat hq0 hq, hrat, Int.toNat_natCast]

/-- Divisibility criterion: `(m : ℕ∞) ≤ addVal ℤ_[ℓ] (padicIntOfRat ℓ q hq)` if and only if
$\ell^m \mid q.\mathrm{num}$ in $\mathbb{Z}$. -/
theorem natCast_le_addVal_padicIntOfRat_iff {ℓ : ℕ} [hℓ : Fact ℓ.Prime] {q : ℚ}
    (hq : ¬ ℓ ∣ q.den) (m : ℕ) :
    (m : ℕ∞) ≤ IsDiscreteValuationRing.addVal ℤ_[ℓ] (padicIntOfRat ℓ q hq) ↔
      ((ℓ : ℤ) ^ m) ∣ q.num := by
  by_cases hq0 : q = 0
  · subst hq0
    simp only [padicIntOfRat_eq_zero_iff hq |>.mpr rfl, IsDiscreteValuationRing.addVal_zero,
      le_top, Rat.zero_num, dvd_zero]
  · rw [addVal_padicIntOfRat_eq_padicValNat hq0 hq, Nat.cast_le, Nat.padicValNat_def,
      ← Nat.pow_dvd_iff_le_multiplicity hℓ.out.ne_one
        (Int.natAbs_ne_zero.mpr (Rat.num_ne_zero.mpr hq0)),
      ← Int.natCast_dvd, Nat.cast_pow]

/-- Integral $\mathbb{Z}_\ell$-lift of an $\ell$-integral rational Dirichlet $L$-value
$L(1 - k, \chi)$. -/
def padicLValueInt (ℓ : ℕ) [Fact ℓ.Prime] {N : ℕ} [NeZero N] (k : ℕ)
    (χ : DirichletCharacter ℚ N) (hint : ¬ ℓ ∣ (dirichletLValueNegInt k χ).den) : ℤ_[ℓ] :=
  padicIntOfRat ℓ (dirichletLValueNegInt k χ) hint

/-- Coercion of `padicLValueInt ℓ k χ hint` into $\mathbb{Q}_\ell$ equals the rational value
`dirichletLValueNegInt k χ`. -/
@[simp]
theorem coe_padicLValueInt (ℓ : ℕ) [Fact ℓ.Prime] {N : ℕ} [NeZero N] (k : ℕ)
    (χ : DirichletCharacter ℚ N) (hint : ¬ ℓ ∣ (dirichletLValueNegInt k χ).den) :
    ((padicLValueInt ℓ k χ hint : ℤ_[ℓ]) : ℚ_[ℓ]) = ((dirichletLValueNegInt k χ : ℚ) : ℚ_[ℓ]) :=
  coe_padicIntOfRat ℓ (dirichletLValueNegInt k χ) hint

/-- The $\ell$-adic valuation $v_\ell(L(1 - k, \chi)) \in \mathbb{N}_\infty$ of an $\ell$-integral
rational Dirichlet $L$-value $L(1 - k, \chi)$. -/
def padicValLValue (ℓ : ℕ) [Fact ℓ.Prime] {N : ℕ} [NeZero N] (k : ℕ)
    (χ : DirichletCharacter ℚ N) (hint : ¬ ℓ ∣ (dirichletLValueNegInt k χ).den) : ℕ∞ :=
  IsDiscreteValuationRing.addVal ℤ_[ℓ] (padicLValueInt ℓ k χ hint)

/-- Definitional unfolding of `padicValLValue` as `addVal ℤ_[ℓ] (padicLValueInt ℓ k χ hint)`. -/
theorem padicValLValue_def (ℓ : ℕ) [Fact ℓ.Prime] {N : ℕ} [NeZero N] (k : ℕ)
    (χ : DirichletCharacter ℚ N) (hint : ¬ ℓ ∣ (dirichletLValueNegInt k χ).den) :
    padicValLValue ℓ k χ hint =
      IsDiscreteValuationRing.addVal ℤ_[ℓ] (padicLValueInt ℓ k χ hint) := by
  rfl

/-- Exact identification of `padicValLValue` with `padicValNat` on the numerator of
`dirichletLValueNegInt k χ`. -/
theorem padicValLValue_eq_padicValNat {ℓ : ℕ} [Fact ℓ.Prime] {N : ℕ} [NeZero N] {k : ℕ}
    {χ : DirichletCharacter ℚ N} (hne : dirichletLValueNegInt k χ ≠ 0)
    (hint : ¬ ℓ ∣ (dirichletLValueNegInt k χ).den) :
    padicValLValue ℓ k χ hint =
      (padicValNat ℓ (dirichletLValueNegInt k χ).num.natAbs : ℕ∞) :=
  addVal_padicIntOfRat_eq_padicValNat hne hint

/-- Exact identification of `padicValLValue` with `padicValRat` on `dirichletLValueNegInt k χ`. -/
theorem padicValLValue_eq_padicValRat {ℓ : ℕ} [Fact ℓ.Prime] {N : ℕ} [NeZero N] {k : ℕ}
    {χ : DirichletCharacter ℚ N} (hne : dirichletLValueNegInt k χ ≠ 0)
    (hint : ¬ ℓ ∣ (dirichletLValueNegInt k χ).den) :
    padicValLValue ℓ k χ hint = (Int.toNat (padicValRat ℓ (dirichletLValueNegInt k χ)) : ℕ∞) :=
  (addVal_padicIntOfRat_eq_padicValRat hne hint).2

/-- **Kummer--von Staudt--Clausen $\ell$-integrality criterion for $L(1 - 2r, 1)$**:
for every prime $\ell$ and $r \ge 1$ with $(\ell - 1) \nmid 2r$ and $\ell \nmid 2r$, the rational
special value $L(1 - 2r, 1) = -B_{2r} / (2r)$ is $\ell$-integral. -/
theorem not_dvd_dirichletLValueNegInt_modOne_den {ℓ r : ℕ} (hℓ : ℓ.Prime) (hr : 1 ≤ r)
    (hnonpole : ¬ (ℓ - 1) ∣ 2 * r) (hndvd_k : ¬ ℓ ∣ 2 * r) :
    ¬ ℓ ∣ (dirichletLValueNegInt (2 * r) (1 : DirichletCharacter ℚ 1)).den := by
  rw [dirichletLValueNegInt_modOne_of_ne_one (by omega), Algebra.algebraMap_self, RingHom.id_apply]
  have hB : ¬ ℓ ∣ (bernoulli (2 * r)).den :=
    bernoulli_even_den_not_dvd_of_nonKummerPole hℓ hnonpole
  intro hdvd
  rw [div_eq_mul_inv] at hdvd
  have hmul := dvd_trans hdvd (Rat.mul_den_dvd (-bernoulli (2 * r)) ((2 * r : ℕ) : ℚ)⁻¹)
  rw [Rat.den_neg_eq_den, Rat.inv_natCast_den_of_pos (by omega)] at hmul
  rcases hℓ.dvd_mul.mp hmul with h1 | h2
  · exact hB h1
  · exact hndvd_k h2

/-- Even-weight variant of `not_dvd_dirichletLValueNegInt_modOne_den` taking $k$ directly. -/
theorem not_dvd_dirichletLValueNegInt_modOne_den_of_even {ℓ k : ℕ} (hℓ : ℓ.Prime) (hk : 2 ≤ k)
    (heven : Even k) (hnonpole : ¬ (ℓ - 1) ∣ k) (hndvd_k : ¬ ℓ ∣ k) :
    ¬ ℓ ∣ (dirichletLValueNegInt k (1 : DirichletCharacter ℚ 1)).den := by
  rcases heven with ⟨r, hr⟩
  have h2r : k = 2 * r := by omega
  subst h2r
  exact not_dvd_dirichletLValueNegInt_modOne_den hℓ (by omega) hnonpole hndvd_k

/-- **Sharpness at von Staudt--Clausen poles**: whenever $(\ell - 1) \mid 2r$ ($r \ge 1$), the
special value $L(1 - 2r, 1) = -B_{2r} / (2r)$ has a genuine $\ell$-adic pole:
$\|L(1 - 2r, 1)\|_{\mathbb{C}_\ell} \ge \ell > 1$ and $\ell \mid \mathrm{den}(L(1 - 2r, 1))$. -/
theorem dvd_dirichletLValueNegInt_modOne_den_of_kummerPole {ℓ r : ℕ} [hℓ : Fact ℓ.Prime]
    (hr : 1 ≤ r) (hpole : (ℓ - 1) ∣ 2 * r) :
    (ℓ : ℝ) ≤ ‖((dirichletLValueNegInt (2 * r) (1 : DirichletCharacter ℚ 1) : ℚ) : ℂ_[ℓ])‖ ∧
      ℓ ∣ (dirichletLValueNegInt (2 * r) (1 : DirichletCharacter ℚ 1)).den := by
  have hval : dirichletLValueNegInt (2 * r) (1 : DirichletCharacter ℚ 1) =
      -bernoulli (2 * r) / ((2 * r : ℕ) : ℚ) := by
    rw [dirichletLValueNegInt_modOne_of_ne_one (by omega), Algebra.algebraMap_self,
      RingHom.id_apply, Nat.cast_mul, Nat.cast_ofNat]
  have hnorm_B : ‖(bernoulli (2 * r) : ℂ_[ℓ])‖ = (ℓ : ℝ) :=
    PadicComplex.norm_bernoulli_even_eq_prime (by omega : 0 < r) hpole
  have h2r_pos : (0 : ℝ) < ‖((2 * r : ℕ) : ℂ_[ℓ])‖ :=
    norm_pos_iff.mpr (Nat.cast_ne_zero.mpr (by omega))
  have h2r_le : ‖((2 * r : ℕ) : ℂ_[ℓ])‖ ≤ 1 := by
    have hcast : ((2 * r : ℕ) : ℂ_[ℓ]) = algebraMap ℚ_[ℓ] ℂ_[ℓ] ((2 * r : ℕ) : ℚ_[ℓ]) := by
      rw [map_natCast]
    rw [hcast, norm_algebraMap']
    simpa only [Int.cast_natCast] using Padic.norm_int_le_one (p := ℓ) (2 * r : ℕ)
  have hnorm_ge : (ℓ : ℝ) ≤
      ‖((dirichletLValueNegInt (2 * r) (1 : DirichletCharacter ℚ 1) : ℚ) : ℂ_[ℓ])‖ := by
    rw [hval, Rat.cast_div, Rat.cast_neg, Rat.cast_natCast, norm_div, norm_neg, hnorm_B]
    exact le_div_iff₀ h2r_pos |>.mpr (by nlinarith [hℓ.out.one_lt])
  refine ⟨hnorm_ge, ?_⟩
  by_contra hndvd
  have hle1 : ‖((dirichletLValueNegInt (2 * r) (1 : DirichletCharacter ℚ 1) : ℚ) : ℚ_[ℓ])‖ ≤ 1 :=
    norm_ratCast_le_one_of_not_dvd_den hndvd
  have hcast : ((dirichletLValueNegInt (2 * r) (1 : DirichletCharacter ℚ 1) : ℚ) : ℂ_[ℓ]) =
      algebraMap ℚ_[ℓ] ℂ_[ℓ]
        ((dirichletLValueNegInt (2 * r) (1 : DirichletCharacter ℚ 1) : ℚ) : ℚ_[ℓ]) := by
    rw [map_ratCast]
  rw [hcast, norm_algebraMap'] at hnorm_ge
  have hℓ1 : (1 : ℝ) < (ℓ : ℝ) := by exact_mod_cast hℓ.out.one_lt
  linarith

end PadicIntegralityAndValuations

/-! ### 4. Exact Bernoulli and Quadratic Dirichlet $L$-Value Computations -/

section ConcreteArithmeticLValues

private lemma bernoulli'_six : bernoulli' 6 = 1 / 42 := by
  rw [bernoulli'_def]
  have h6 : (6 : ℕ) = 0 + 1 + 1 + 1 + 1 + 1 + 1 := rfl
  rw [h6]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, bernoulli'_zero, bernoulli'_one,
    bernoulli'_two, bernoulli'_three, bernoulli'_four,
    bernoulli'_eq_zero_of_odd (⟨2, rfl⟩ : Odd 5) (by omega)]
  norm_num [Nat.choose]

private lemma bernoulli'_eight : bernoulli' 8 = -1 / 30 := by
  rw [bernoulli'_def]
  have h8 : (8 : ℕ) = 0 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 := rfl
  rw [h8]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, bernoulli'_zero, bernoulli'_one,
    bernoulli'_two, bernoulli'_three, bernoulli'_four, bernoulli'_six,
    bernoulli'_eq_zero_of_odd (⟨2, rfl⟩ : Odd 5) (by omega),
    bernoulli'_eq_zero_of_odd (⟨3, rfl⟩ : Odd 7) (by omega)]
  norm_num [Nat.choose]

private lemma bernoulli'_ten : bernoulli' 10 = 5 / 66 := by
  rw [bernoulli'_def]
  have h10 : (10 : ℕ) = 0 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 := rfl
  rw [h10]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, bernoulli'_zero, bernoulli'_one,
    bernoulli'_two, bernoulli'_three, bernoulli'_four, bernoulli'_six, bernoulli'_eight,
    bernoulli'_eq_zero_of_odd (⟨2, rfl⟩ : Odd 5) (by omega),
    bernoulli'_eq_zero_of_odd (⟨3, rfl⟩ : Odd 7) (by omega),
    bernoulli'_eq_zero_of_odd (⟨4, rfl⟩ : Odd 9) (by omega)]
  norm_num [Nat.choose]

/-- Exact value of the twelfth Bernoulli number: $B_{12} = -691 / 2730$. -/
theorem bernoulli_twelve_eq : bernoulli 12 = -691 / 2730 := by
  rw [bernoulli_eq_bernoulli'_of_ne_one (by omega), bernoulli'_def]
  have h12 : (12 : ℕ) = 0 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 := rfl
  rw [h12]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, bernoulli'_zero, bernoulli'_one,
    bernoulli'_two, bernoulli'_three, bernoulli'_four, bernoulli'_six, bernoulli'_eight,
    bernoulli'_ten,
    bernoulli'_eq_zero_of_odd (⟨2, rfl⟩ : Odd 5) (by omega),
    bernoulli'_eq_zero_of_odd (⟨3, rfl⟩ : Odd 7) (by omega),
    bernoulli'_eq_zero_of_odd (⟨4, rfl⟩ : Odd 9) (by omega),
    bernoulli'_eq_zero_of_odd (⟨5, rfl⟩ : Odd 11) (by omega)]
  norm_num [Nat.choose]

/-- Exact rational zeta value at $s = -11$: $L(-11, 1) = -B_{12} / 12 = 691 / 32760$. -/
theorem dirichletLValueNegInt_twelve_modOne :
    dirichletLValueNegInt 12 (1 : DirichletCharacter ℚ 1) = 691 / 32760 := by
  rw [dirichletLValueNegInt_modOne_of_ne_one (by omega), Algebra.algebraMap_self,
    RingHom.id_apply, bernoulli_twelve_eq]
  norm_num

/-- **Ramanujan prime valuation ($p = 691, k = 12$)**: $L(-11, 1)$ is $691$-integral and has
exact $691$-adic valuation $v_{691}(L(-11, 1)) = 1$. -/
theorem padicValLValue_ramanujan_691 :
    let _ : Fact (Nat.Prime 691) := ⟨by norm_num⟩
    ∃ hint : ¬ 691 ∣ (dirichletLValueNegInt 12 (1 : DirichletCharacter ℚ 1)).den,
      padicValLValue 691 12 (1 : DirichletCharacter ℚ 1) hint = 1 := by
  let _ : Fact (Nat.Prime 691) := ⟨by norm_num⟩
  have hval : dirichletLValueNegInt 12 (1 : DirichletCharacter ℚ 1) = 691 / 32760 :=
    dirichletLValueNegInt_twelve_modOne
  have hden : (dirichletLValueNegInt 12 (1 : DirichletCharacter ℚ 1)).den = 32760 := by
    rw [hval]
    norm_num
  have hnum : (dirichletLValueNegInt 12 (1 : DirichletCharacter ℚ 1)).num = 691 := by
    rw [hval]
    norm_num
  have hint : ¬ 691 ∣ (dirichletLValueNegInt 12 (1 : DirichletCharacter ℚ 1)).den := by
    rw [hden]
    omega
  refine ⟨hint, ?_⟩
  have hne : dirichletLValueNegInt 12 (1 : DirichletCharacter ℚ 1) ≠ 0 := by
    rw [hval]
    norm_num
  rw [padicValLValue_eq_padicValNat hne hint, hnum]
  change (padicValNat 691 691 : ℕ∞) = 1
  rw [Nat.padicValNat_def, Nat.multiplicity_self (by norm_num)]
  norm_cast

private lemma not_dvd_sum_den_prime_aux {α : Type*} {ℓ : ℕ} (hℓ : ℓ.Prime)
    (s : Finset α) (f : α → ℚ) (hf : ∀ a ∈ s, ¬ ℓ ∣ (f a).den) :
    ¬ ℓ ∣ (∑ a ∈ s, f a).den := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, Rat.zero_den]
    exact hℓ.not_dvd_one
  | insert a t hat ih =>
    rw [Finset.sum_insert hat]
    intro hdvd
    have hmul := dvd_trans hdvd (Rat.add_den_dvd (f a) (∑ b ∈ t, f b))
    rcases hℓ.dvd_mul.mp hmul with h1 | h2
    · exact hf a (Finset.mem_insert_self a t) h1
    · exact ih (fun b hb ↦ hf b (Finset.mem_insert_of_mem hb)) h2

private lemma not_dvd_bernoulli_den_lt_36 {j : ℕ} (hj : j < 36) :
    ¬ 37 ∣ (bernoulli j).den := by
  have hp37 : Nat.Prime 37 := by norm_num
  cases j with
  | zero =>
    rw [bernoulli_zero, Rat.one_den]
    exact hp37.not_dvd_one
  | succ m =>
    cases m with
    | zero =>
      have hden : (bernoulli 1).den = 2 := by rw [bernoulli_one]; norm_num
      rw [hden]
      omega
    | succ r =>
      rcases Nat.even_or_odd (r + 2) with ⟨t, ht⟩ | hodd
      · have h2t : r + 2 = 2 * t := by omega
        rw [h2t]
        exact bernoulli_even_den_not_dvd_of_nonKummerPole hp37
          (Nat.not_dvd_of_pos_of_lt (by omega) (by omega))
      · rw [bernoulli_eq_zero_of_odd hodd (by omega), Rat.zero_den]
        exact hp37.not_dvd_one

private lemma sum_modEq_int {α : Type*} {m : ℤ} (s : Finset α) (f g : α → ℤ)
    (h : ∀ a ∈ s, f a ≡ g a [ZMOD m]) :
    (∑ a ∈ s, f a) ≡ (∑ a ∈ s, g a) [ZMOD m] := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty, Int.ModEq.rfl]
  | insert a t hat ih =>
    rw [Finset.sum_insert hat, Finset.sum_insert hat]
    exact (h a (Finset.mem_insert_self a t)).add
      (ih fun b hb ↦ h b (Finset.mem_insert_of_mem hb))

private def sqMod (m x : ℤ) : ℤ := (x * x) % m

private def pow32Mod (m x : ℤ) : ℤ :=
  sqMod m (sqMod m (sqMod m (sqMod m (sqMod m (x % m)))))

private lemma sq_emod_eq_sqMod (m x : ℤ) : (x ^ 2) % m = sqMod m (x % m) := by
  rw [sqMod, sq, Int.mul_emod]

private lemma pow32_emod_eq_pow32Mod (m x : ℤ) : (x ^ 32) % m = pow32Mod m x := by
  have h32 : x ^ 32 = ((((x ^ 2) ^ 2) ^ 2) ^ 2) ^ 2 := by ring
  rw [h32, sq_emod_eq_sqMod, sq_emod_eq_sqMod, sq_emod_eq_sqMod, sq_emod_eq_sqMod,
    sq_emod_eq_sqMod]
  rfl

private lemma pow32_mod_37_cubed_sum :
    ¬ ((37 : ℤ) ^ 3) ∣ ∑ a ∈ Finset.range 37, (a : ℤ) ^ 32 := by
  have h50653 : (37 : ℤ) ^ 3 = 50653 := by norm_num
  have hmod : (∑ a ∈ Finset.range 37, (a : ℤ) ^ 32) % 50653 =
      (∑ a ∈ Finset.range 37, pow32Mod 50653 (a : ℤ)) % 50653 :=
    sum_modEq_int (Finset.range 37) _ _ fun a _ ↦ by
      rw [Int.ModEq, ← pow32_emod_eq_pow32Mod, Int.emod_emod]
  have h1 : (∑ a ∈ Finset.range 10, pow32Mod 50653 (a : ℤ)) % 50653 = 20560 := by
    have h10 : (10 : ℕ) = 0 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 := rfl
    rw [h10]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num [pow32Mod, sqMod]
  have h2 : (∑ a ∈ Finset.range 10, pow32Mod 50653 ((10 + a : ℕ) : ℤ)) % 50653 = 48461 := by
    have h10 : (10 : ℕ) = 0 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 := rfl
    rw [h10]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num [pow32Mod, sqMod]
  have h3 : (∑ a ∈ Finset.range 10, pow32Mod 50653 ((20 + a : ℕ) : ℤ)) % 50653 = 5035 := by
    have h10 : (10 : ℕ) = 0 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 := rfl
    rw [h10]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num [pow32Mod, sqMod]
  have h4 : (∑ a ∈ Finset.range 7, pow32Mod 50653 ((30 + a : ℕ) : ℤ)) % 50653 = 20405 := by
    have h7 : (7 : ℕ) = 0 + 1 + 1 + 1 + 1 + 1 + 1 + 1 := rfl
    rw [h7]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num [pow32Mod, sqMod]
  have hval : (∑ a ∈ Finset.range 37, pow32Mod 50653 (a : ℤ)) % 50653 = 43808 := by
    have hsplit : (∑ a ∈ Finset.range 37, pow32Mod 50653 (a : ℤ)) =
        (∑ a ∈ Finset.range 10, pow32Mod 50653 (a : ℤ)) +
        (∑ a ∈ Finset.range 10, pow32Mod 50653 ((10 + a : ℕ) : ℤ)) +
        (∑ a ∈ Finset.range 10, pow32Mod 50653 ((20 + a : ℕ) : ℤ)) +
        (∑ a ∈ Finset.range 7, pow32Mod 50653 ((30 + a : ℕ) : ℤ)) := by
      rw [show (37 : ℕ) = 30 + 7 from rfl, Finset.sum_range_add,
        show (30 : ℕ) = 20 + 10 from rfl, Finset.sum_range_add,
        show (20 : ℕ) = 10 + 10 from rfl, Finset.sum_range_add]
    have hm1 : (∑ a ∈ Finset.range 10, pow32Mod 50653 (a : ℤ)) ≡ 20560 [ZMOD 50653] := by
      rw [Int.ModEq, h1]
      norm_num
    have hm2 : (∑ a ∈ Finset.range 10, pow32Mod 50653 ((10 + a : ℕ) : ℤ)) ≡ 48461 [ZMOD 50653] := by
      rw [Int.ModEq, h2]
      norm_num
    have hm3 : (∑ a ∈ Finset.range 10, pow32Mod 50653 ((20 + a : ℕ) : ℤ)) ≡ 5035 [ZMOD 50653] := by
      rw [Int.ModEq, h3]
      norm_num
    have hm4 : (∑ a ∈ Finset.range 7, pow32Mod 50653 ((30 + a : ℕ) : ℤ)) ≡ 20405 [ZMOD 50653] := by
      rw [Int.ModEq, h4]
      norm_num
    have hsum_mod := ((hm1.add hm2).add hm3).add hm4
    rw [← hsplit, Int.ModEq] at hsum_mod
    rw [hsum_mod]
    norm_num
  intro hdvd
  rw [h50653] at hdvd
  have h0 : (∑ a ∈ Finset.range 37, (a : ℤ) ^ 32) % 50653 = 0 :=
    Int.emod_eq_zero_of_dvd hdvd
  rw [hmod, hval] at h0
  omega

private lemma faulhaber_cube_not_dvd_sq {S : ℤ} {Q B : ℚ}
    (hS_eq : (S : ℚ) = (37 : ℚ) ^ 3 * Q / 33 + (37 : ℚ) * B)
    (hQden : ¬ 37 ∣ Q.den) (hBden : ¬ 37 ∣ B.den)
    (hS_not : ¬ ((37 : ℤ) ^ 3) ∣ S) : ¬ ((37 : ℤ) ^ 2) ∣ B.num := by
  have hp37 : Nat.Prime 37 := by norm_num
  have hint_eq :
      (33 : ℤ) * (Q.den : ℤ) * (B.den : ℤ) * S =
        (37 : ℤ) ^ 3 * Q.num * (B.den : ℤ) + (33 : ℤ) * (37 : ℤ) * (Q.den : ℤ) * B.num := by
    apply Int.cast_injective (α := ℚ)
    have hQB : (B.den : ℚ) * B = (B.num : ℚ) := by rw [mul_comm]; exact Rat.mul_den_eq_num B
    have hQQ : (Q.den : ℚ) * Q = (Q.num : ℚ) := by rw [mul_comm]; exact Rat.mul_den_eq_num Q
    push_cast
    calc (33 : ℚ) * (Q.den : ℚ) * (B.den : ℚ) * (S : ℚ)
        = (33 : ℚ) * (Q.den : ℚ) * (B.den : ℚ) *
            ((37 : ℚ) ^ 3 * Q / 33 + (37 : ℚ) * B) := by rw [hS_eq]
      _ = (37 : ℚ) ^ 3 * ((Q.den : ℚ) * Q) * (B.den : ℚ) +
            (33 : ℚ) * (37 : ℚ) * (Q.den : ℚ) * ((B.den : ℚ) * B) := by ring
      _ = _ := by
        rw [hQQ, hQB]
        ring
  intro hsq
  have hrhs_dvd : ((37 : ℤ) ^ 3) ∣
      ((37 : ℤ) ^ 3 * Q.num * (B.den : ℤ) + (33 : ℤ) * (37 : ℤ) * (Q.den : ℤ) * B.num) := by
    refine dvd_add ⟨Q.num * (B.den : ℤ), by ring⟩ ?_
    obtain ⟨c, hc⟩ := hsq
    exact ⟨33 * (Q.den : ℤ) * c, by rw [hc]; ring⟩
  rw [← hint_eq] at hrhs_dvd
  have hcop_nat : ∀ a b : ℕ, Nat.Coprime a b → IsCoprime (a : ℤ) (b : ℤ) := fun a b h ↦
    Int.isCoprime_iff_nat_coprime.mpr (by simpa only [Int.natAbs_natCast] using h)
  have hcop_33 : IsCoprime ((37 : ℤ) ^ 3) 33 := by
    simpa only [Nat.cast_ofNat] using (hcop_nat 37 33 (by norm_num)).pow_left (m := 3)
  have hcop_Q : IsCoprime ((37 : ℤ) ^ 3) (Q.den : ℤ) := by
    simpa only [Nat.cast_ofNat] using
      (hcop_nat 37 Q.den ((hp37.coprime_iff_not_dvd).mpr hQden)).pow_left (m := 3)
  have hcop_B : IsCoprime ((37 : ℤ) ^ 3) (B.den : ℤ) := by
    simpa only [Nat.cast_ofNat] using
      (hcop_nat 37 B.den ((hp37.coprime_iff_not_dvd).mpr hBden)).pow_left (m := 3)
  have hcop_prod : IsCoprime ((37 : ℤ) ^ 3) ((33 : ℤ) * (Q.den : ℤ) * (B.den : ℤ)) :=
    (hcop_33.mul_right hcop_Q).mul_right hcop_B
  exact hS_not (hcop_prod.dvd_of_dvd_mul_left hrhs_dvd)

private lemma padicValNat_eq_one_of_neg_div_32 {L B : ℚ}
    (hLB : L = -B / 32) (hBden : ¬ 37 ∣ B.den) (hLden : ¬ 37 ∣ L.den)
    (hBnum : (37 : ℤ) ∣ B.num) (hBnot_sq : ¬ ((37 : ℤ) ^ 2) ∣ B.num) :
    let _ : Fact (Nat.Prime 37) := ⟨by norm_num⟩
    IsDiscreteValuationRing.addVal ℤ_[37] (padicIntOfRat 37 L hLden) = 1 := by
  intro _
  have hp37 : Nat.Prime 37 := by norm_num
  have hBne : B ≠ 0 := fun h0 ↦ hBnot_sq (by rw [h0, Rat.zero_num]; exact dvd_zero _)
  have hLne : L ≠ 0 := by
    rw [hLB]
    exact div_ne_zero (neg_ne_zero.mpr hBne) (by norm_num)
  have hnum_rel : (32 : ℤ) * (B.den : ℤ) * L.num = -(L.den : ℤ) * B.num := by
    apply Int.cast_injective (α := ℚ)
    have h1 : L * (L.den : ℚ) = (L.num : ℚ) := Rat.mul_den_eq_num L
    have h2 : B * (B.den : ℚ) = (B.num : ℚ) := Rat.mul_den_eq_num B
    push_cast
    calc (32 : ℚ) * (B.den : ℚ) * (L.num : ℚ)
        = (32 : ℚ) * (B.den : ℚ) * (L * (L.den : ℚ)) := by rw [h1]
      _ = (32 : ℚ) * (B.den : ℚ) * (-B / 32 * (L.den : ℚ)) := by rw [hLB]
      _ = -(L.den : ℚ) * (B * (B.den : ℚ)) := by ring
      _ = -(L.den : ℚ) * (B.num : ℚ) := by rw [h2]
  have hcop_nat : ∀ a b : ℕ, Nat.Coprime a b → IsCoprime (a : ℤ) (b : ℤ) := fun a b h ↦
    Int.isCoprime_iff_nat_coprime.mpr (by simpa only [Int.natAbs_natCast] using h)
  have hdvd1 : ((37 : ℕ) : ℤ) ∣ L.num := by
    have hrhs : (37 : ℤ) ∣ -(L.den : ℤ) * B.num := dvd_mul_of_dvd_right hBnum _
    rw [← hnum_rel] at hrhs
    have hcop1 : IsCoprime (37 : ℤ) 32 := by
      simpa only [Nat.cast_ofNat] using hcop_nat 37 32 (by norm_num)
    have hcop2 : IsCoprime (37 : ℤ) (B.den : ℤ) := by
      simpa only [Nat.cast_ofNat] using hcop_nat 37 B.den ((hp37.coprime_iff_not_dvd).mpr hBden)
    have hcop : IsCoprime (37 : ℤ) ((32 : ℤ) * (B.den : ℤ)) := hcop1.mul_right hcop2
    simpa only [Nat.cast_ofNat] using hcop.dvd_of_dvd_mul_left hrhs
  have hndvd2 : ¬ (((37 : ℕ) : ℤ) ^ 2) ∣ L.num := by
    intro hsq
    have hsq' : ((37 : ℤ) ^ 2) ∣ L.num := by simpa only [Nat.cast_ofNat] using hsq
    have hlhs : ((37 : ℤ) ^ 2) ∣ (32 : ℤ) * (B.den : ℤ) * L.num := dvd_mul_of_dvd_right hsq' _
    rw [hnum_rel, neg_mul, dvd_neg] at hlhs
    have hcop : IsCoprime ((37 : ℤ) ^ 2) (L.den : ℤ) := by
      simpa only [Nat.cast_ofNat] using
        (hcop_nat 37 L.den ((hp37.coprime_iff_not_dvd).mpr hLden)).pow_left (m := 2)
    exact hBnot_sq (hcop.dvd_of_dvd_mul_left hlhs)
  have hle1 : ((1 : ℕ) : ℕ∞) ≤
      IsDiscreteValuationRing.addVal ℤ_[37] (padicIntOfRat 37 L hLden) := by
    rw [natCast_le_addVal_padicIntOfRat_iff]
    simpa only [pow_one] using hdvd1
  have hlt2 :
      ¬ (((2 : ℕ) : ℕ∞) ≤ IsDiscreteValuationRing.addVal ℤ_[37] (padicIntOfRat 37 L hLden)) := by
    rw [natCast_le_addVal_padicIntOfRat_iff]
    exact hndvd2
  rw [addVal_padicIntOfRat_eq_padicValNat hLne hLden] at hle1 hlt2 ⊢
  norm_cast at hle1 hlt2 ⊢
  omega

/-- **Kummer's first irregular prime valuation ($p = 37, k = 32$)**: $L(-31, 1) = -B_{32} / 32$ is
$37$-integral and has exact $37$-adic valuation $v_{37}(L(-31, 1)) = 1$. -/
theorem padicValLValue_kummer_37 :
    let _ : Fact (Nat.Prime 37) := ⟨by norm_num⟩
    ∃ hint : ¬ 37 ∣ (dirichletLValueNegInt 32 (1 : DirichletCharacter ℚ 1)).den,
      padicValLValue 37 32 (1 : DirichletCharacter ℚ 1) hint = 1 := by
  intro _
  have hp37 : Nat.Prime 37 := by norm_num
  obtain ⟨hdenB, _, hnumB⟩ := ground_irregular_prime_thirty_seven_bernoulli_32
  have hint : ¬ 37 ∣ (dirichletLValueNegInt 32 (1 : DirichletCharacter ℚ 1)).den :=
    not_dvd_dirichletLValueNegInt_modOne_den_of_even hp37 (by omega) ⟨16, by norm_num⟩
      (by omega) (by omega)
  refine ⟨hint, ?_⟩
  have hB32_not_sq : ¬ ((37 : ℤ) ^ 2) ∣ (bernoulli 32).num := by
    have hfaul := sum_range_pow 37 32
    conv_rhs at hfaul => rw [Finset.sum_range_succ, Finset.sum_range_succ]
    have hB31 : bernoulli 31 = 0 := bernoulli_eq_zero_of_odd (⟨15, rfl⟩ : Odd 31) (by omega)
    rw [hB31, zero_mul, zero_mul, zero_div, add_zero] at hfaul
    have htop :
        bernoulli 32 * ((32 + 1).choose 32 : ℚ) * ((37 : ℕ) : ℚ) ^ (32 + 1 - 32) /
            (((32 : ℕ) : ℚ) + 1) = (37 : ℚ) * bernoulli 32 := by
      have hc : (32 + 1).choose 32 = 33 := by rw [Nat.choose_succ_self_right]
      rw [hc]
      push_cast
      ring
    rw [htop] at hfaul
    have hrem :
        (∑ j ∈ Finset.range 31,
          bernoulli j * ((32 + 1).choose j : ℚ) * ((37 : ℕ) : ℚ) ^ (32 + 1 - j) /
            (((32 : ℕ) : ℚ) + 1)) =
        (37 : ℚ) ^ 3 *
          (∑ j ∈ Finset.range 31, bernoulli j * (((33).choose j : ℚ) * (37 : ℚ) ^ (30 - j))) /
            33 := by
      rw [Finset.mul_sum, Finset.sum_div]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [Finset.mem_range] at hj
      have hexp : 32 + 1 - j = 3 + (30 - j) := by omega
      rw [hexp, pow_add]
      push_cast
      ring
    rw [hrem] at hfaul
    have hQden :
        ¬ 37 ∣ (∑ j ∈ Finset.range 31,
          bernoulli j * (((33).choose j : ℚ) * (37 : ℚ) ^ (30 - j))).den := by
      refine not_dvd_sum_den_prime_aux hp37 _ _ fun j hj ↦ ?_
      rw [Finset.mem_range] at hj
      have hbj := not_dvd_bernoulli_den_lt_36 (by omega : j < 36)
      have hM : (((33).choose j : ℚ) * (37 : ℚ) ^ (30 - j)) =
          ((((33).choose j : ℤ) * (37 : ℤ) ^ (30 - j) : ℤ) : ℚ) := by
        push_cast
        rfl
      rw [hM]
      intro hdvd
      have hm := dvd_trans hdvd (Rat.mul_den_dvd (bernoulli j) _)
      rw [Rat.den_intCast, mul_one] at hm
      exact hbj hm
    have hS_cast : ((∑ a ∈ Finset.range 37, (a : ℤ) ^ 32 : ℤ) : ℚ) =
        (37 : ℚ) ^ 3 *
          (∑ j ∈ Finset.range 31, bernoulli j * (((33).choose j : ℚ) * (37 : ℚ) ^ (30 - j))) /
            33 + (37 : ℚ) * bernoulli 32 := by
      push_cast
      exact hfaul
    exact faulhaber_cube_not_dvd_sq hS_cast hQden hdenB pow32_mod_37_cubed_sum
  have hval_eq :
      dirichletLValueNegInt 32 (1 : DirichletCharacter ℚ 1) = -bernoulli 32 / 32 := by
    rw [dirichletLValueNegInt_modOne_of_ne_one (by omega), Algebra.algebraMap_self,
      RingHom.id_apply, Nat.cast_ofNat]
  exact padicValNat_eq_one_of_neg_div_32 hval_eq hdenB hint hnumB hB32_not_sq

/-- The primitive even quadratic Dirichlet character $\chi_5 = \left(\frac{5}{\cdot}\right)$ of
conductor $5$ with values in $\mathbb{Q}$. -/
def kroneckerCharFive : DirichletCharacter ℚ 5 :=
  TauCeti.kroneckerChar ℚ 5 (Or.inr rfl) (by norm_num)

private lemma kroneckerCharFive_values :
    kroneckerCharFive 0 = 0 ∧ kroneckerCharFive 1 = 1 ∧ kroneckerCharFive 2 = -1 ∧
      kroneckerCharFive 3 = -1 ∧ kroneckerCharFive 4 = 1 := by
  have h0 : kroneckerCharFive 0 = 0 := kroneckerCharFive.map_zero' (by omega)
  have h1 : kroneckerCharFive 1 = 1 := map_one kroneckerCharFive
  have h2 : kroneckerCharFive 2 = -1 := by
    dsimp only [kroneckerCharFive]
    rw [show (2 : ZMod 5) = ((2 : ℕ) : ZMod 5) from rfl, TauCeti.kroneckerChar_natCast,
      show ((2 : ℕ) : ℤ) = 2 from rfl, TauCeti.kroneckerSym_two_right]
    have h8 : ZMod.χ₈ ((5 : ℤ) : ZMod 8) = -1 := by
      rw [ZMod.χ₈_int_eq_if_mod_eight]
      norm_num
    rw [h8]
    norm_num
  have h4 : kroneckerCharFive 4 = 1 := by
    have : (4 : ZMod 5) = 2 * 2 := by norm_num
    rw [this, map_mul, h2]
    norm_num
  have h3 : kroneckerCharFive 3 = -1 := by
    have h3eq : (3 : ZMod 5) = 2 * 4 := by
      have h8 : (2 : ZMod 5) * 4 = ((8 : ℕ) : ZMod 5) := by norm_num
      rw [h8, show (8 : ℕ) = 3 + 5 from rfl, Nat.cast_add, ZMod.natCast_self, add_zero]
      norm_num
    rw [h3eq, map_mul, h2, h4]
    norm_num
  exact ⟨h0, h1, h2, h3, h4⟩

private lemma bernoulli_poly_eight_eval (x : ℚ) :
    (Polynomial.bernoulli 8).eval x =
      x ^ 8 - 4 * x ^ 7 + (14 / 3) * x ^ 6 - (7 / 3) * x ^ 4 + (2 / 3) * x ^ 2 - 1 / 30 := by
  rw [Polynomial.bernoulli, Polynomial.eval_finsetSum]
  have h9 : 8 + 1 = 0 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 := rfl
  rw [h9]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Polynomial.eval_monomial,
    bernoulli_zero, bernoulli_one, bernoulli_two,
    bernoulli_eq_zero_of_odd (⟨1, rfl⟩ : Odd 3) (by omega),
    bernoulli_eq_zero_of_odd (⟨2, rfl⟩ : Odd 5) (by omega),
    bernoulli_eq_zero_of_odd (⟨3, rfl⟩ : Odd 7) (by omega),
    bernoulli_eq_bernoulli'_of_ne_one (by omega : (4 : ℕ) ≠ 1), bernoulli'_four,
    bernoulli_eq_bernoulli'_of_ne_one (by omega : (6 : ℕ) ≠ 1), bernoulli'_six,
    bernoulli_eq_bernoulli'_of_ne_one (by omega : (8 : ℕ) ≠ 1), bernoulli'_eight]
  norm_num [Nat.choose]
  ring

/-- **Exact quadratic Dirichlet $L$-value with prime-square divisibility**:
$L(-7, \chi_5) = -B_{8, \chi_5} / 8 = 722 = 2 \cdot 19^2$. -/
theorem dirichletLValueNegInt_kroneckerCharFive_eight :
    dirichletLValueNegInt 8 kroneckerCharFive = 722 := by
  rw [dirichletLValueNegInt_eq_neg_div,
    DirichletCharacter.generalizedBernoulli_eq_pow_mul_sum_bernoulli_eval kroneckerCharFive
      (by omega)]
  have hsum :
      (∑ a : ZMod 5,
        kroneckerCharFive a *
          algebraMap ℚ ℚ ((Polynomial.bernoulli 8).eval ((a.val : ℚ) / ((5 : ℕ) : ℚ)))) =
      kroneckerCharFive 0 * (Polynomial.bernoulli 8).eval ((0 : ℚ) / 5) +
      kroneckerCharFive 1 * (Polynomial.bernoulli 8).eval ((1 : ℚ) / 5) +
      kroneckerCharFive 2 * (Polynomial.bernoulli 8).eval ((2 : ℚ) / 5) +
      kroneckerCharFive 3 * (Polynomial.bernoulli 8).eval ((3 : ℚ) / 5) +
      kroneckerCharFive 4 * (Polynomial.bernoulli 8).eval ((4 : ℚ) / 5) := by
    change ∑ a : Fin 5,
        kroneckerCharFive a *
          algebraMap ℚ ℚ ((Polynomial.bernoulli 8).eval ((a.val : ℚ) / ((5 : ℕ) : ℚ))) = _
    rw [Fin.sum_univ_five]
    simp only [Algebra.algebraMap_self, RingHom.id_apply, Fin.val_zero, Fin.val_one, Fin.val_two,
      Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat]
    rfl
  rw [hsum]
  obtain ⟨h0, h1, h2, h3, h4⟩ := kroneckerCharFive_values
  rw [h0, h1, h2, h3, h4, bernoulli_poly_eight_eval, bernoulli_poly_eight_eval,
    bernoulli_poly_eight_eval, bernoulli_poly_eight_eval, bernoulli_poly_eight_eval]
  norm_num

/-- **Prime-power ($m = 2$) Dirichlet $L$-value valuation**: $L(-7, \chi_5) = 722 = 2 \cdot 19^2$
is $19$-integral with exact $19$-adic valuation $v_{19}(L(-7, \chi_5)) = 2$. -/
theorem padicValLValue_kroneckerCharFive_19 :
    let _ : Fact (Nat.Prime 19) := ⟨by norm_num⟩
    ∃ hint : ¬ 19 ∣ (dirichletLValueNegInt 8 kroneckerCharFive).den,
      padicValLValue 19 8 kroneckerCharFive hint = 2 := by
  let _ : Fact (Nat.Prime 19) := ⟨by norm_num⟩
  have hval := dirichletLValueNegInt_kroneckerCharFive_eight
  have hden : (dirichletLValueNegInt 8 kroneckerCharFive).den = 1 := by
    rw [hval]
    norm_num
  have hnum : (dirichletLValueNegInt 8 kroneckerCharFive).num = 722 := by
    rw [hval]
    norm_num
  have hint : ¬ 19 ∣ (dirichletLValueNegInt 8 kroneckerCharFive).den := by
    rw [hden]
    omega
  refine ⟨hint, ?_⟩
  have hne : dirichletLValueNegInt 8 kroneckerCharFive ≠ 0 := by
    rw [hval]
    norm_num
  rw [padicValLValue_eq_padicValNat hne hint, hnum]
  change (padicValNat 19 722 : ℕ∞) = 2
  have hv : padicValNat 19 722 = 2 := by
    rw [Nat.padicValNat_def]
    exact multiplicity_eq_of_dvd_of_not_dvd (by norm_num) (by norm_num)
  rw [hv]
  norm_cast

end ConcreteArithmeticLValues

end PaperLib.NumberTheory.Automorphic.UnitaryEisensteinCongruence
