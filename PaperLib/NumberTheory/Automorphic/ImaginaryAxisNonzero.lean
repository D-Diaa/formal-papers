/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Gamma.Deligne
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.NumberTheory.NumberField.InfinitePlace.Basic

import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Boundary Continuation, Two-Term Exponential Independence, and Local Euler-Gamma Nonvanishing

Elementary analytic, linear-algebraic, and local Euler-Gamma lemmas motivated by the
Langlands-Shahidi method on $\mathrm{Re}(s) = 1$. Background context on automorphic representations
and Eisenstein series appears in Jacquet and Shalika (1976), Shahidi (1981), Gelbart and Shahidi
(1988), and Bump (1997); this module formalizes only the self-contained analytic, algebraic, and
local factor components under standard Lean axioms, without constructing adelic Eisenstein series or
unfolding global Whittaker integrals.

## Mathematical overview

1. **Opposite unitary exponentials and two-term constant-term profiles**: Unitary exponentials
   `leviPosChar t u = exp(I * t * u)` and `leviNegChar t u = exp(-I * t * u)` on `ℝ`, their
   $\mathbb{C}$-linear independence for `t ≠ 0` (`leviChar_comb_eq_zero`,
   `linearIndependent_leviChar`) proved by evaluating at `u = 0` and `u = π / (2 * t)`, the
   abstract two-term profile
   `langlandsConstTerm M t u f = exp(I * t * u) • f + exp(-I * t * u) • M f`
   for a linear endomorphism `M : V →ₗ[ℂ] V`, `+1`-eigenvector selection at `t = 0` for an
   involutive linear isometry (`exists_section_constTerm_zero`), linear-projection lifting lemmas
   (`eisenstein_ne_zero_of_const`, `exists_whittaker_ne_zero`), and the coordinate-swap unitary
   involution `swapIntertwiner` on `EuclideanSpace ℂ (Fin 2)`.
2. **Horizontal ray continuation for right-half-plane products**: Convergence of
   `rayPt t k = ((k : ℝ) + 1)⁻¹ + I * t` from `{s : ℂ | 0 < s.re}` to `I * t`, boundary
   extension of a multiplicative identity $L(1 + s) E(s) = \prod_{v \in S} W_v(s)$ from
   $\mathrm{Re}(s) > 0$ to $s = i t$ assuming continuity at $i t$ (`shahidi_boundary_identity`,
   `shahidi_dual_edge_ne_zero`), and involutive-duality transfer (`shahidi_contragredient_edge`).
3. **Local Satake Euler factors, archimedean Gamma factors, and assembled products**: Local
   polynomials `satakeEulerPoly`, Euler factors `localEulerInv` / `localEulerFactor` and their
   nonvanishing on $\mathrm{Re}(s) \ge 1$ for $q \ge 2$ and $\|\alpha\| < q$, archimedean Deligne
   Gamma factors `archPlaceFactor` and `archGlobalFactor` over `NumberField.InfinitePlace E` for
   $\mathrm{Re}(\mu) > -1$, and assembled products `completedL_edge_ne_zero`,
   `completedL_right_half_ne_zero`, `isobaric_prod_edge_ne_zero`, and `shahidi_numberField_edge`.
4. **Sharpness counterexamples**: `rank_one_pole_not_diff` (failure of continuity/differentiability
   at $s = 0$ for $\kappa / s$ allowing a zero at $z = 1$), `nongeneric_whittaker_allows_zero`
   (identically zero cofactor $E \equiv 0$), and `oddParityUnitary` /
   `odd_parity_constTerm_zero` / `odd_root_central_vanishing` ($-1$-eigenvector cancellation at
   $t = 0$ and forced central zero at $s = 1 / 2$ under $\Lambda(s) = -\Lambda(1 - s)$).

## References

- H. Jacquet and J. A. Shalika (1976), *A non-vanishing theorem for zeta functions of $GL_n$*,
  Inventiones Mathematicae 38, 1-16, doi:10.1007/bf01390166.
- F. Shahidi (1981), *On certain $L$-functions*, American Journal of Mathematics 103, 297-355,
  doi:10.2307/2374219.
- S. S. Gelbart and F. Shahidi (1988), *Analytic Properties of Automorphic $L$-Functions*,
  Perspectives in Mathematics 6, Academic Press, ISBN 978-0-12-279175-8,
  doi:10.1016/c2013-0-10711-8.
- D. Bump (1997), *Automorphic Forms and Representations*, Cambridge Studies in Advanced
  Mathematics 55, Cambridge University Press, ISBN 978-0-521-65818-8,
  doi:10.1017/cbo9780511609572.

## Main declarations

- `PaperLib.NumberTheory.Automorphic.ImaginaryAxisNonzero.leviPosChar`
- `PaperLib.NumberTheory.Automorphic.ImaginaryAxisNonzero.leviNegChar`
- `PaperLib.NumberTheory.Automorphic.ImaginaryAxisNonzero.linearIndependent_leviChar`
- `PaperLib.NumberTheory.Automorphic.ImaginaryAxisNonzero.langlandsConstTerm`
- `PaperLib.NumberTheory.Automorphic.ImaginaryAxisNonzero.exists_section_constTerm_zero`
- `PaperLib.NumberTheory.Automorphic.ImaginaryAxisNonzero.eisenstein_ne_zero_of_const`
- `PaperLib.NumberTheory.Automorphic.ImaginaryAxisNonzero.exists_whittaker_ne_zero`
- `PaperLib.NumberTheory.Automorphic.ImaginaryAxisNonzero.swapIntertwiner`
- `PaperLib.NumberTheory.Automorphic.ImaginaryAxisNonzero.rayPt`
- `PaperLib.NumberTheory.Automorphic.ImaginaryAxisNonzero.shahidi_boundary_identity`
- `PaperLib.NumberTheory.Automorphic.ImaginaryAxisNonzero.shahidi_dual_edge_ne_zero`
- `PaperLib.NumberTheory.Automorphic.ImaginaryAxisNonzero.shahidi_contragredient_edge`
- `PaperLib.NumberTheory.Automorphic.ImaginaryAxisNonzero.satakeEulerPoly`
- `PaperLib.NumberTheory.Automorphic.ImaginaryAxisNonzero.localEulerFactor`
- `PaperLib.NumberTheory.Automorphic.ImaginaryAxisNonzero.archPlaceFactor`
- `PaperLib.NumberTheory.Automorphic.ImaginaryAxisNonzero.archGlobalFactor`
- `PaperLib.NumberTheory.Automorphic.ImaginaryAxisNonzero.completedL`
- `PaperLib.NumberTheory.Automorphic.ImaginaryAxisNonzero.completedL_right_half_ne_zero`
- `PaperLib.NumberTheory.Automorphic.ImaginaryAxisNonzero.isobaric_prod_edge_ne_zero`
- `PaperLib.NumberTheory.Automorphic.ImaginaryAxisNonzero.shahidi_numberField_edge`
- `PaperLib.NumberTheory.Automorphic.ImaginaryAxisNonzero.oddParityUnitary`
-/

public section

open Filter Topology
open scoped BigOperators

namespace PaperLib.NumberTheory.Automorphic.ImaginaryAxisNonzero

/-! ### Opposite unitary exponentials and two-term constant-term profiles -/

/-- Forward unitary exponential $u \mapsto \exp(i t u)$ on $\mathbb{R}$. -/
@[expose] noncomputable def leviPosChar (t u : ℝ) : ℂ :=
  Complex.exp (Complex.I * (t : ℂ) * (u : ℂ))

/-- Opposite unitary exponential $u \mapsto \exp(-i t u)$ on $\mathbb{R}$. -/
@[expose] noncomputable def leviNegChar (t u : ℝ) : ℂ :=
  Complex.exp (-Complex.I * (t : ℂ) * (u : ℂ))

/-- Normalization of `leviPosChar t` at $u = 0$. -/
@[scoped simp]
theorem leviPosChar_zero_right (t : ℝ) : leviPosChar t 0 = 1 := by
  simp [leviPosChar]

/-- Normalization of `leviNegChar t` at $u = 0$. -/
@[scoped simp]
theorem leviNegChar_zero_right (t : ℝ) : leviNegChar t 0 = 1 := by
  simp [leviNegChar]

/-- Normalization of `leviPosChar 0` at height $t = 0$. -/
@[scoped simp]
theorem leviPosChar_zero_left (u : ℝ) : leviPosChar 0 u = 1 := by
  simp [leviPosChar]

/-- Normalization of `leviNegChar 0` at height $t = 0$. -/
@[scoped simp]
theorem leviNegChar_zero_left (u : ℝ) : leviNegChar 0 u = 1 := by
  simp [leviNegChar]

/-- Unitary modulus `‖leviPosChar t u‖ = 1` for all $t, u \in \mathbb{R}$. -/
@[scoped simp]
theorem norm_leviPosChar (t u : ℝ) : ‖leviPosChar t u‖ = 1 := by
  have hexp : Complex.I * (t : ℂ) * (u : ℂ) = ((t * u : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [leviPosChar, hexp]
  exact Complex.norm_exp_ofReal_mul_I (t * u)

/-- Unitary modulus `‖leviNegChar t u‖ = 1` for all $t, u \in \mathbb{R}$. -/
@[scoped simp]
theorem norm_leviNegChar (t u : ℝ) : ‖leviNegChar t u‖ = 1 := by
  have hexp : -Complex.I * (t : ℂ) * (u : ℂ) = ((-(t * u) : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [leviNegChar, hexp]
  exact Complex.norm_exp_ofReal_mul_I (-(t * u))

/-- Pointwise reciprocal pairing `leviPosChar t u * leviNegChar t u = 1`. -/
theorem leviChar_mul_cancel (t u : ℝ) : leviPosChar t u * leviNegChar t u = 1 := by
  rw [leviPosChar, leviNegChar, ← Complex.exp_add]
  have hsum : Complex.I * (t : ℂ) * (u : ℂ) + -Complex.I * (t : ℂ) * (u : ℂ) = 0 := by
    ring
  rw [hsum, Complex.exp_zero]

private theorem leviPosChar_quarter_turn {t : ℝ} (ht : t ≠ 0) :
    leviPosChar t (Real.pi / (2 * t)) = Complex.I := by
  have htc : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht
  have harg :
      Complex.I * (t : ℂ) * ((Real.pi / (2 * t) : ℝ) : ℂ) =
        ((Real.pi / 2 : ℝ) : ℂ) * Complex.I := by
    push_cast
    field_simp [htc]
  rw [leviPosChar, harg, Complex.exp_mul_I]
  have hcos : Complex.cos ((Real.pi / 2 : ℝ) : ℂ) = 0 := by
    rw [← Complex.ofReal_cos, Real.cos_pi_div_two, Complex.ofReal_zero]
  have hsin : Complex.sin ((Real.pi / 2 : ℝ) : ℂ) = 1 := by
    rw [← Complex.ofReal_sin, Real.sin_pi_div_two, Complex.ofReal_one]
  rw [hcos, hsin]
  ring

private theorem leviNegChar_quarter_turn {t : ℝ} (ht : t ≠ 0) :
    leviNegChar t (Real.pi / (2 * t)) = -Complex.I := by
  have hpos : leviPosChar t (Real.pi / (2 * t)) = Complex.I := leviPosChar_quarter_turn ht
  have hmul : leviPosChar t (Real.pi / (2 * t)) * leviNegChar t (Real.pi / (2 * t)) = 1 :=
    leviChar_mul_cancel t (Real.pi / (2 * t))
  rw [hpos] at hmul
  calc
    leviNegChar t (Real.pi / (2 * t)) =
        -Complex.I * (Complex.I * leviNegChar t (Real.pi / (2 * t))) := by
          rw [← mul_assoc]
          simp
    _ = -Complex.I * 1 := by rw [hmul]
    _ = -Complex.I := mul_one _

/-- Any vanishing $\mathbb{C}$-linear combination of `leviPosChar t` and `leviNegChar t` on `ℝ`
with $t \neq 0$ has both scalar coefficients equal to zero, proved by evaluating at $u = 0$ and
at $u = \pi / (2 t)$. -/
theorem leviChar_comb_eq_zero {t : ℝ} (ht : t ≠ 0) {c₁ c₂ : ℂ}
    (hcomb : ∀ u : ℝ, c₁ * leviPosChar t u + c₂ * leviNegChar t u = 0) :
    c₁ = 0 ∧ c₂ = 0 := by
  have h0 : c₁ + c₂ = 0 := by
    have hz := hcomb 0
    simpa using hz
  have hq : (c₁ - c₂) * Complex.I = 0 := by
    have hqt := hcomb (Real.pi / (2 * t))
    rw [leviPosChar_quarter_turn ht, leviNegChar_quarter_turn ht] at hqt
    calc
      (c₁ - c₂) * Complex.I = c₁ * Complex.I + c₂ * (-Complex.I) := by ring
      _ = 0 := hqt
  have hdiff : c₁ - c₂ = 0 := by
    rcases mul_eq_zero.mp hq with hsub | hI
    · exact hsub
    · exact False.elim (Complex.I_ne_zero hI)
  have htwo : (2 : ℂ) ≠ 0 := two_ne_zero
  have hc₁ : c₁ = 0 := by
    have h2c₁ : (2 : ℂ) * c₁ = 0 := by
      calc
        (2 : ℂ) * c₁ = (c₁ + c₂) + (c₁ - c₂) := by ring
        _ = 0 + 0 := by rw [h0, hdiff]
        _ = 0 := add_zero 0
    rcases mul_eq_zero.mp h2c₁ with h2 | hc
    · exact False.elim (htwo h2)
    · exact hc
  have hc₂ : c₂ = 0 := by
    calc
      c₂ = (c₁ + c₂) - c₁ := by ring
      _ = 0 - 0 := by rw [h0, hc₁]
      _ = 0 := sub_zero 0
  exact ⟨hc₁, hc₂⟩

/-- Linear independence over $\mathbb{C}$ of the opposite unitary exponentials $u \mapsto e^{i t u}$
and $u \mapsto e^{-i t u}$ whenever $t \neq 0$. -/
theorem linearIndependent_leviChar {t : ℝ} (ht : t ≠ 0) :
    LinearIndependent ℂ ![leviPosChar t, leviNegChar t] := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  let c₀ : ℂ := g 0
  let c₁ : ℂ := g 1
  have hcomb : ∀ u : ℝ, c₀ * leviPosChar t u + c₁ * leviNegChar t u = 0 := by
    intro u
    have hu : (∑ i : Fin 2, g i • (![leviPosChar t, leviNegChar t] i)) u = 0 :=
      congrFun hg u
    rw [Fin.sum_univ_two] at hu
    simpa [c₀, c₁, Pi.add_apply, Pi.smul_apply, smul_eq_mul] using hu
  obtain ⟨hg0, hg1⟩ := leviChar_comb_eq_zero ht hcomb
  intro i
  fin_cases i
  · exact hg0
  · exact hg1

/-- Two-term exponential profile $e^{i t u} f + e^{-i t u} M f$ for a $\mathbb{C}$-linear
endomorphism $M : V \to_{\mathbb{C}} V$, abstracting the form of a maximal-parabolic constant term
along $s = i t$. -/
@[expose] noncomputable def langlandsConstTerm {V : Type*} [AddCommGroup V] [Module ℂ V]
    (M : V →ₗ[ℂ] V) (t u : ℝ) (f : V) : V :=
  leviPosChar t u • f + leviNegChar t u • M f

/-- At shift $u = 0$, the two-term profile `langlandsConstTerm M t 0 f` reduces to $f + M f$. -/
@[scoped simp]
theorem langlandsConstTerm_zero_shift {V : Type*} [AddCommGroup V] [Module ℂ V]
    (M : V →ₗ[ℂ] V) (t : ℝ) (f : V) :
    langlandsConstTerm M t 0 f = f + M f := by
  simp [langlandsConstTerm]

/-- For any $\mathbb{C}$-linear endomorphism $M : V \to_{\mathbb{C}} V$, $t \neq 0$, and nonzero
vector $f \neq 0$, the two-term profile `langlandsConstTerm M t u f` is nonzero at either $u = 0$
or $u = \pi / (2 t)$. -/
theorem constTerm_ne_zero_of_ne_zero {V : Type*} [AddCommGroup V] [Module ℂ V]
    (M : V →ₗ[ℂ] V) {t : ℝ} (ht : t ≠ 0) {f : V} (hf : f ≠ 0) :
    ∃ u : ℝ, langlandsConstTerm M t u f ≠ 0 := by
  by_contra hall
  push Not at hall
  have h0 : f + M f = 0 := by
    have hz := hall 0
    simpa [langlandsConstTerm] using hz
  have hq : Complex.I • f + (-Complex.I) • M f = 0 := by
    have hqt := hall (Real.pi / (2 * t))
    simpa [langlandsConstTerm, leviPosChar_quarter_turn ht, leviNegChar_quarter_turn ht] using hqt
  have hsub : Complex.I • (f - M f) = 0 := by
    calc
      Complex.I • (f - M f) = Complex.I • f - Complex.I • M f := smul_sub Complex.I f (M f)
      _ = Complex.I • f + (-Complex.I) • M f := by rw [neg_smul, sub_eq_add_neg]
      _ = 0 := hq
  have hdiff : f - M f = 0 :=
    (smul_eq_zero.mp hsub).resolve_left Complex.I_ne_zero
  have h2f : (2 : ℂ) • f = 0 := by
    calc
      (2 : ℂ) • f = ((1 : ℂ) + 1) • f := by norm_num
      _ = f + f := by rw [add_smul, one_smul]
      _ = (f + M f) + (f - M f) := by abel
      _ = 0 + 0 := by rw [h0, hdiff]
      _ = 0 := add_zero 0
  exact hf ((smul_eq_zero.mp h2f).resolve_left two_ne_zero)

/-- At $t = 0$, any nonzero $+1$-eigenvector $M f = f$ satisfies `langlandsConstTerm M 0 0 f ≠ 0`.
-/
theorem constTerm_zero_of_fixed {V : Type*} [AddCommGroup V] [Module ℂ V]
    (M : V →ₗ[ℂ] V) {f : V} (hf : f ≠ 0) (hfix : M f = f) :
    langlandsConstTerm M 0 0 f ≠ 0 := by
  rw [langlandsConstTerm_zero_shift, hfix]
  have htwo : f + f = (2 : ℂ) • f := by
    calc
      f + f = (1 : ℂ) • f + (1 : ℂ) • f := by simp
      _ = ((1 : ℂ) + 1) • f := (add_smul 1 1 f).symm
      _ = (2 : ℂ) • f := by norm_num
  rw [htwo]
  exact smul_ne_zero two_ne_zero hf

/-- When a linear isometric involution $M : V \simeq_{\ell i} V$ satisfies $M^2 = \mathrm{id}$
and is not $-\mathrm{id}$, projecting onto the $+1$-eigenspace produces a nonzero vector $f$ with
$\|M f\| = \|f\|$ and `langlandsConstTerm M.toLinearMap 0 0 f ≠ 0`. -/
theorem exists_section_constTerm_zero {V : Type*} [NormedAddCommGroup V] [Module ℂ V]
    (M : V ≃ₗᵢ[ℂ] V) (hinv : ∀ v : V, M (M v) = v) (hnotneg : ∃ v : V, M v ≠ -v) :
    ∃ f : V, f ≠ 0 ∧ ‖M f‖ = ‖f‖ ∧ langlandsConstTerm M.toLinearMap 0 0 f ≠ 0 := by
  obtain ⟨v, hv⟩ := hnotneg
  refine ⟨v + M v, ?_, M.norm_map (v + M v), ?_⟩
  · intro hzero
    apply hv
    exact eq_neg_of_add_eq_zero_right hzero
  · apply constTerm_zero_of_fixed M.toLinearMap
    · intro hzero
      apply hv
      exact eq_neg_of_add_eq_zero_right hzero
    · calc
        M.toLinearMap (v + M v) = M v + M (M v) := map_add M v (M v)
        _ = M v + v := by rw [hinv v]
        _ = v + M v := add_comm (M v) v

/-- Uniform two-term nonvanishing across all $t \in \mathbb{R}$: whenever $M f \neq -f$, there
exists $u \in \mathbb{R}$ with `langlandsConstTerm M t u f ≠ 0`. -/
theorem exists_levi_shift_constTerm {V : Type*} [AddCommGroup V] [Module ℂ V]
    (M : V →ₗ[ℂ] V) (t : ℝ) {f : V} (hnotneg : M f ≠ -f) :
    ∃ u : ℝ, langlandsConstTerm M t u f ≠ 0 := by
  have hf : f ≠ 0 := by
    intro h0
    apply hnotneg
    simp [h0]
  by_cases ht : t = 0
  · refine ⟨0, ?_⟩
    rw [ht, langlandsConstTerm_zero_shift]
    intro hsum
    apply hnotneg
    rw [add_comm] at hsum
    exact eq_neg_of_add_eq_zero_left hsum
  · exact constTerm_ne_zero_of_ne_zero M ht hf

/-- Abstract linear-projection lifting: if a linear projection `constProj` maps `eisenstein f` to
`langlandsConstTerm M t · f` and $M f \neq -f$, then `eisenstein f ≠ 0`. -/
theorem eisenstein_ne_zero_of_const {G V : Type*} [AddCommGroup V] [Module ℂ V]
    (M : V →ₗ[ℂ] V) (eisenstein : V → G → ℂ) (constProj : (G → ℂ) →ₗ[ℂ] (ℝ → V))
    (t : ℝ) {f : V} (hct : ∀ u : ℝ, constProj (eisenstein f) u = langlandsConstTerm M t u f)
    (hnotneg : M f ≠ -f) :
    eisenstein f ≠ 0 := by
  obtain ⟨u, hu⟩ := exists_levi_shift_constTerm M t hnotneg
  intro heis
  apply hu
  rw [← hct u, heis, map_zero, Pi.zero_apply]

/-- Abstract kernel-injectivity lifting: under the hypotheses of `eisenstein_ne_zero_of_const`, if
a map `whittaker` has trivial kernel on `Set.range eisenstein`, then there exists `g : G`
with `whittaker (eisenstein f) g ≠ 0`. -/
theorem exists_whittaker_ne_zero {G V : Type*} [AddCommGroup V] [Module ℂ V]
    (M : V →ₗ[ℂ] V) (eisenstein : V → G → ℂ) (constProj : (G → ℂ) →ₗ[ℂ] (ℝ → V))
    (whittaker : (G → ℂ) → (G → ℂ)) (t : ℝ) {f : V}
    (hct : ∀ u : ℝ, constProj (eisenstein f) u = langlandsConstTerm M t u f)
    (hgen : ∀ φ : G → ℂ, φ ∈ Set.range eisenstein → whittaker φ = 0 → φ = 0)
    (hnotneg : M f ≠ -f) :
    ∃ g : G, whittaker (eisenstein f) g ≠ 0 := by
  have heis : eisenstein f ≠ 0 := eisenstein_ne_zero_of_const M eisenstein constProj t hct hnotneg
  have hw : whittaker (eisenstein f) ≠ 0 := by
    intro hw0
    exact heis (hgen (eisenstein f) ⟨f, rfl⟩ hw0)
  by_contra hall
  push Not at hall
  exact hw (funext hall)

/-- Concrete non-scalar linear isometric involution on `EuclideanSpace ℂ (Fin 2)` exchanging
the two coordinates `(v.ofLp 0, v.ofLp 1) ↦ (v.ofLp 1, v.ofLp 0)`. -/
@[expose] noncomputable def swapIntertwiner :
    EuclideanSpace ℂ (Fin 2) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin 2) :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (Equiv.swap (0 : Fin 2) (1 : Fin 2))

/-- Coordinate evaluation of `swapIntertwiner` at index `0` and index `1`. -/
theorem swapIntertwiner_apply (v : EuclideanSpace ℂ (Fin 2)) :
    (swapIntertwiner v).ofLp 0 = v.ofLp 1 ∧ (swapIntertwiner v).ofLp 1 = v.ofLp 0 := by
  constructor
  · simp [swapIntertwiner]
  · simp [swapIntertwiner]

/-- The coordinate-swap linear isometry `swapIntertwiner` is an involution. -/
@[scoped simp]
theorem swapIntertwiner_symm_self (v : EuclideanSpace ℂ (Fin 2)) :
    swapIntertwiner (swapIntertwiner v) = v := by
  ext i
  fin_cases i
  · exact (swapIntertwiner_apply (swapIntertwiner v)).1.trans (swapIntertwiner_apply v).2
  · exact (swapIntertwiner_apply (swapIntertwiner v)).2.trans (swapIntertwiner_apply v).1

/-- On the first standard basis vector `e₀`, `swapIntertwiner e₀ = e₁` is distinct from `-e₀`. -/
theorem swapIntertwiner_single_not_neg :
    swapIntertwiner (EuclideanSpace.single 0 (1 : ℂ)) ≠
      -EuclideanSpace.single 0 (1 : ℂ) := by
  intro h
  have h0 : (swapIntertwiner (EuclideanSpace.single 0 (1 : ℂ))).ofLp 0 =
      (-EuclideanSpace.single 0 (1 : ℂ)).ofLp 0 :=
    congrArg (fun w : EuclideanSpace ℂ (Fin 2) ↦ w.ofLp 0) h
  rw [(swapIntertwiner_apply _).1] at h0
  simp [EuclideanSpace.single] at h0

/-! ### Horizontal ray continuation and involutive boundary transfer -/

/-- Horizontal right-half-plane sequence $s_k = (k + 1)^{-1} + i t$ converging to $i t$ from
inside $\{s \in \mathbb{C} \mid 0 < \mathrm{Re}(s)\}$. -/
@[expose] noncomputable def rayPt (t : ℝ) (k : ℕ) : ℂ :=
  Complex.ofReal (((k : ℝ) + 1)⁻¹) + Complex.I * (t : ℂ)

/-- Every horizontal approximant `rayPt t k` lies strictly in `{s : ℂ | 0 < s.re}`. -/
theorem rayPt_re_pos (t : ℝ) (k : ℕ) : 0 < (rayPt t k).re := by
  simp only [rayPt, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
    zero_mul, one_mul, Complex.ofReal_im, sub_zero, add_zero]
  positivity

/-- The horizontal sequence `rayPt t` converges to $i t$ as $k \to \infty$. -/
theorem tendsto_rayPt (t : ℝ) :
    Filter.Tendsto (rayPt t) Filter.atTop (nhds (Complex.I * (t : ℂ))) := by
  have hinv : Filter.Tendsto (fun k : ℕ ↦ ((k : ℝ) + 1)⁻¹) Filter.atTop (nhds (0 : ℝ)) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hinvC :
      Filter.Tendsto (fun k : ℕ ↦ Complex.ofReal (((k : ℝ) + 1)⁻¹))
        Filter.atTop (nhds (0 : ℂ)) := by
    have hc : ContinuousAt Complex.ofReal (0 : ℝ) := Complex.continuous_ofReal.continuousAt
    exact (Complex.ofReal_zero ▸ hc.tendsto).comp hinv
  have hsum :
      Filter.Tendsto (rayPt t) Filter.atTop (nhds ((0 : ℂ) + Complex.I * (t : ℂ))) :=
    hinvC.add (tendsto_const_nhds (x := Complex.I * (t : ℂ)))
  rw [zero_add] at hsum
  exact hsum

/-- Boundary extension of a right-half-plane multiplicative identity
$L(1 + s) E(s) = \prod_{v \in S} W_v(s)$ from $\mathrm{Re}(s) > 0$ to $s = i t$ under
continuity of $s \mapsto L(1 + s)$, $E$, and each $W_v$ at $i t$. -/
theorem shahidi_boundary_identity {ι : Type*} (S : Finset ι)
    (partialLDual eisenWhittaker : ℂ → ℂ) (localWhittaker : ι → ℂ → ℂ) (t : ℝ)
    (hcontL : ContinuousAt (fun s : ℂ ↦ partialLDual (1 + s)) (Complex.I * (t : ℂ)))
    (hcontE : ContinuousAt eisenWhittaker (Complex.I * (t : ℂ)))
    (hcontW : ∀ v ∈ S, ContinuousAt (localWhittaker v) (Complex.I * (t : ℂ)))
    (hid : ∀ s : ℂ, 0 < s.re →
      partialLDual (1 + s) * eisenWhittaker s = ∏ v ∈ S, localWhittaker v s) :
    partialLDual (1 + Complex.I * (t : ℂ)) * eisenWhittaker (Complex.I * (t : ℂ)) =
      ∏ v ∈ S, localWhittaker v (Complex.I * (t : ℂ)) := by
  have hlimL :
      Filter.Tendsto (fun k : ℕ ↦ partialLDual (1 + rayPt t k)) Filter.atTop
        (nhds (partialLDual (1 + Complex.I * (t : ℂ)))) :=
    hcontL.tendsto.comp (tendsto_rayPt t)
  have hlimE :
      Filter.Tendsto (fun k : ℕ ↦ eisenWhittaker (rayPt t k)) Filter.atTop
        (nhds (eisenWhittaker (Complex.I * (t : ℂ)))) :=
    hcontE.tendsto.comp (tendsto_rayPt t)
  have hlimLHS :
      Filter.Tendsto (fun k : ℕ ↦ partialLDual (1 + rayPt t k) * eisenWhittaker (rayPt t k))
        Filter.atTop
        (nhds (partialLDual (1 + Complex.I * (t : ℂ)) * eisenWhittaker (Complex.I * (t : ℂ)))) :=
    hlimL.mul hlimE
  have hlimRHS :
      Filter.Tendsto (fun k : ℕ ↦ ∏ v ∈ S, localWhittaker v (rayPt t k)) Filter.atTop
        (nhds (∏ v ∈ S, localWhittaker v (Complex.I * (t : ℂ)))) := by
    clear hid
    classical
    induction S using Finset.induction_on with
    | empty =>
        simp only [Finset.prod_empty]
        exact tendsto_const_nhds
    | insert a s ha ih =>
        simp only [Finset.prod_insert ha]
        have ha_cont : ContinuousAt (localWhittaker a) (Complex.I * (t : ℂ)) :=
          hcontW a (Finset.mem_insert_self a s)
        have hs_cont : ∀ v ∈ s, ContinuousAt (localWhittaker v) (Complex.I * (t : ℂ)) :=
          fun v hv ↦ hcontW v (Finset.mem_insert_of_mem hv)
        exact (ha_cont.tendsto.comp (tendsto_rayPt t)).mul (ih hs_cont)
  have heq :
      (fun k : ℕ ↦ partialLDual (1 + rayPt t k) * eisenWhittaker (rayPt t k)) =
        fun k : ℕ ↦ ∏ v ∈ S, localWhittaker v (rayPt t k) := by
    funext k
    exact hid (rayPt t k) (rayPt_re_pos t k)
  rw [heq] at hlimLHS
  exact tendsto_nhds_unique hlimLHS hlimRHS

/-- Abstract boundary nonvanishing criterion: if $L(1 + s) E(s) = \prod_{v \in S} W_v(s)$ on
$\mathrm{Re}(s) > 0$, all factors are continuous at $i t$, and $W_v(i t) \neq 0$ for all $v \in S$,
then $L(1 + i t) \neq 0$ and $E(i t) \neq 0$. -/
theorem shahidi_dual_edge_ne_zero {ι : Type*} (S : Finset ι)
    (partialLDual eisenWhittaker : ℂ → ℂ) (localWhittaker : ι → ℂ → ℂ) (t : ℝ)
    (hcontL : ContinuousAt (fun s : ℂ ↦ partialLDual (1 + s)) (Complex.I * (t : ℂ)))
    (hcontE : ContinuousAt eisenWhittaker (Complex.I * (t : ℂ)))
    (hcontW : ∀ v ∈ S, ContinuousAt (localWhittaker v) (Complex.I * (t : ℂ)))
    (hid : ∀ s : ℂ, 0 < s.re →
      partialLDual (1 + s) * eisenWhittaker s = ∏ v ∈ S, localWhittaker v s)
    (hloc : ∀ v ∈ S, localWhittaker v (Complex.I * (t : ℂ)) ≠ 0) :
    partialLDual (1 + Complex.I * (t : ℂ)) ≠ 0 ∧ eisenWhittaker (Complex.I * (t : ℂ)) ≠ 0 := by
  have hbnd :
      partialLDual (1 + Complex.I * (t : ℂ)) * eisenWhittaker (Complex.I * (t : ℂ)) =
        ∏ v ∈ S, localWhittaker v (Complex.I * (t : ℂ)) :=
    shahidi_boundary_identity S partialLDual eisenWhittaker localWhittaker t
      hcontL hcontE hcontW hid
  have hprod : (∏ v ∈ S, localWhittaker v (Complex.I * (t : ℂ))) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr hloc
  have hmul :
      partialLDual (1 + Complex.I * (t : ℂ)) * eisenWhittaker (Complex.I * (t : ℂ)) ≠ 0 := by
    rw [hbnd]
    exact hprod
  exact ⟨left_ne_zero_of_mul hmul, right_ne_zero_of_mul hmul⟩

/-- Involutive duality transfer for `shahidi_dual_edge_ne_zero`: given an involution
`dual (dual π) = π` and families satisfying the right-half-plane continuity and factorization
hypotheses at `dual π`, evaluating at `dual π` yields `partialL π (1 + I * t) ≠ 0` for all
`t : ℝ`. -/
theorem shahidi_contragredient_edge {ρ ι : Type*}
    (dual : ρ → ρ) (partialL : ρ → ℂ → ℂ) (eisenW : ρ → ℂ → ℂ)
    (S : ρ → Finset ι) (localW : ρ → ι → ℂ → ℂ) (π : ρ)
    (hdual : dual (dual π) = π)
    (hcontL : ∀ t : ℝ,
      ContinuousAt (fun s : ℂ ↦ partialL (dual (dual π)) (1 + s)) (Complex.I * (t : ℂ)))
    (hcontE : ∀ t : ℝ, ContinuousAt (eisenW (dual π)) (Complex.I * (t : ℂ)))
    (hcontW : ∀ t : ℝ, ∀ v ∈ S (dual π),
      ContinuousAt (localW (dual π) v) (Complex.I * (t : ℂ)))
    (hid : ∀ s : ℂ, 0 < s.re →
      partialL (dual (dual π)) (1 + s) * eisenW (dual π) s =
        ∏ v ∈ S (dual π), localW (dual π) v s)
    (hloc : ∀ t : ℝ, ∀ v ∈ S (dual π), localW (dual π) v (Complex.I * (t : ℂ)) ≠ 0) :
    ∀ t : ℝ, partialL π (1 + Complex.I * (t : ℂ)) ≠ 0 := by
  intro t
  have hdualNe :=
    shahidi_dual_edge_ne_zero (S (dual π)) (partialL (dual (dual π)))
      (eisenW (dual π)) (localW (dual π)) t
      (hcontL t) (hcontE t) (hcontW t) hid (hloc t)
  rw [hdual] at hdualNe
  exact hdualNe.1

/-! ### Local Satake Euler polynomials, archimedean Gamma factors, and assembled products -/

/-- Inverse local Satake Euler polynomial
$P_v(X) = \prod_{\alpha \in \mathrm{roots}} (1 - \alpha X)$ over $\mathbb{C}[X]$. -/
@[expose] noncomputable def satakeEulerPoly (roots : List ℂ) : Polynomial ℂ :=
  (roots.map fun α ↦ 1 - Polynomial.C α * Polynomial.X).prod

/-- Constant-term normalization `(satakeEulerPoly roots).eval 0 = 1` for every Satake parameter
list. -/
@[scoped simp]
theorem satakeEulerPoly_eval_zero (roots : List ℂ) :
    (satakeEulerPoly roots).eval 0 = 1 := by
  unfold satakeEulerPoly
  rw [Polynomial.eval_list_prod]
  induction roots with
  | nil =>
      simp
  | cons α tail ih =>
      rw [List.map_cons, List.map_cons, List.prod_cons, ih]
      simp

/-- Evaluation of `satakeEulerPoly roots` at $X = q_v^{-s}$ gives the inverse local Euler factor
$L_v(s, \pi)^{-1} = \prod_j (1 - \alpha_{v, j} q_v^{-s})$. -/
@[expose] noncomputable def localEulerInv (roots : List ℂ) (q : ℕ) (s : ℂ) : ℂ :=
  (satakeEulerPoly roots).eval ((q : ℂ) ^ (-s))

/-- Local Satake Euler factor $L_v(s, \pi) = (\prod_j (1 - \alpha_{v, j} q_v^{-s}))^{-1}$. -/
@[expose] noncomputable def localEulerFactor (roots : List ℂ) (q : ℕ) (s : ℂ) : ℂ :=
  (localEulerInv roots q s)⁻¹

/-- Explicit product formula unfolding `localEulerInv roots q s` over the Satake parameter list. -/
theorem localEulerInv_eq_prod (roots : List ℂ) (q : ℕ) (s : ℂ) :
    localEulerInv roots q s = (roots.map fun α ↦ 1 - α * (q : ℂ) ^ (-s)).prod := by
  unfold localEulerInv satakeEulerPoly
  rw [Polynomial.eval_list_prod, List.map_map]
  congr 1
  ext α
  simp

/-- Square-root norm comparison: for $q \ge 2$, any $\alpha \in \mathbb{C}$ satisfying
$\|\alpha\| \le \sqrt{q}$ strictly satisfies $\|\alpha\| < q$. -/
theorem norm_lt_primeCard_of_le_sqrt {q : ℕ} (hq : 2 ≤ q) {α : ℂ}
    (hα : ‖α‖ ≤ Real.sqrt (q : ℝ)) :
    ‖α‖ < (q : ℝ) := by
  have hq2 : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hq0 : (0 : ℝ) ≤ (q : ℝ) := by linarith
  have hsqrt_nonneg : 0 ≤ Real.sqrt (q : ℝ) := Real.sqrt_nonneg (q : ℝ)
  have hsq : Real.sqrt (q : ℝ) * Real.sqrt (q : ℝ) = (q : ℝ) := Real.mul_self_sqrt hq0
  have hlt : Real.sqrt (q : ℝ) < (q : ℝ) := by
    nlinarith
  exact lt_of_le_of_lt hα hlt

private theorem single_euler_term_ne_zero {q : ℕ} (hq : 2 ≤ q) {α s : ℂ}
    (hα : ‖α‖ < (q : ℝ)) (hs : 1 ≤ s.re) :
    1 - α * (q : ℂ) ^ (-s) ≠ 0 := by
  have hq_pos : (0 : ℝ) < (q : ℝ) := by
    have hq2 : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
    linarith
  have hq_gt_one : (1 : ℝ) ≤ (q : ℝ) := by
    have hq2 : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
    linarith
  have hq_ne : (q : ℝ) ≠ 0 := ne_of_gt hq_pos
  have hcpow_norm : ‖(q : ℂ) ^ (-s)‖ = (q : ℝ) ^ (-s.re) :=
    Complex.norm_cpow_eq_rpow_re_of_pos hq_pos (-s)
  have hrpow_le : (q : ℝ) ^ (-s.re) ≤ (q : ℝ) ^ (-1 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hq_gt_one (by linarith)
  have hrpow_inv : (q : ℝ) ^ (-1 : ℝ) = (q : ℝ)⁻¹ := Real.rpow_neg_one (q : ℝ)
  have hprod_lt : ‖α * (q : ℂ) ^ (-s)‖ < 1 := by
    rw [norm_mul, hcpow_norm]
    have hstep1 : ‖α‖ * (q : ℝ) ^ (-s.re) ≤ ‖α‖ * (q : ℝ)⁻¹ := by
      rw [← hrpow_inv]
      exact mul_le_mul_of_nonneg_left hrpow_le (norm_nonneg α)
    have hstep2 : ‖α‖ * (q : ℝ)⁻¹ < (q : ℝ) * (q : ℝ)⁻¹ :=
      mul_lt_mul_of_pos_right hα (inv_pos.mpr hq_pos)
    rw [mul_inv_cancel₀ hq_ne] at hstep2
    exact lt_of_le_of_lt hstep1 hstep2
  intro hsub
  have heq : α * (q : ℂ) ^ (-s) = 1 := (sub_eq_zero.mp hsub).symm
  rw [heq, norm_one] at hprod_lt
  exact lt_irrefl 1 hprod_lt

/-- Every inverse local Euler factor `localEulerInv roots q s` is nonzero on $\mathrm{Re}(s) \ge 1$
whenever $q \ge 2$ and every parameter satisfies $\|\alpha\| < q$. -/
theorem localEulerInv_ne_zero {roots : List ℂ} {q : ℕ} (hq : 2 ≤ q)
    (hroots : ∀ α ∈ roots, ‖α‖ < (q : ℝ)) {s : ℂ} (hs : 1 ≤ s.re) :
    localEulerInv roots q s ≠ 0 := by
  rw [localEulerInv_eq_prod]
  induction roots with
  | nil =>
      simp
  | cons α tail ih =>
      rw [List.map_cons, List.prod_cons]
      have hhead : 1 - α * (q : ℂ) ^ (-s) ≠ 0 :=
        single_euler_term_ne_zero hq (hroots α List.mem_cons_self) hs
      have htail : (tail.map fun β ↦ 1 - β * (q : ℂ) ^ (-s)).prod ≠ 0 :=
        ih (fun β hβ ↦ hroots β (List.mem_cons_of_mem α hβ))
      exact mul_ne_zero hhead htail

/-- Nonvanishing of `localEulerFactor roots q s` on $\mathrm{Re}(s) \ge 1$ for $q \ge 2$ and
$\|\alpha\| < q$. -/
theorem localEulerFactor_ne_zero {roots : List ℂ} {q : ℕ} (hq : 2 ≤ q)
    (hroots : ∀ α ∈ roots, ‖α‖ < (q : ℝ)) {s : ℂ} (hs : 1 ≤ s.re) :
    localEulerFactor roots q s ≠ 0 := by
  have hinv : localEulerInv roots q s ≠ 0 := localEulerInv_ne_zero hq hroots hs
  exact inv_ne_zero hinv

private theorem gammaR_ne_zero_of_re_pos {z : ℂ} (hz : 0 < z.re) :
    Complex.Gammaℝ z ≠ 0 :=
  Complex.Gammaℝ_ne_zero_of_re_pos hz

private theorem gammaC_ne_zero_of_re_pos {z : ℂ} (hz : 0 < z.re) :
    Complex.Gammaℂ z ≠ 0 := by
  rw [Complex.Gammaℂ_def]
  have h2pi_pos : (0 : ℝ) < 2 * Real.pi := by positivity
  have h2pi_cast : (2 * (Real.pi : ℂ)) = ((2 * Real.pi : ℝ) : ℂ) := by
    push_cast
    rfl
  have hcpow : (2 * (Real.pi : ℂ)) ^ (-z) ≠ 0 := by
    rw [h2pi_cast]
    intro h0
    have hn : ‖((2 * Real.pi : ℝ) : ℂ) ^ (-z)‖ = 0 := by rw [h0, norm_zero]
    rw [Complex.norm_cpow_eq_rpow_re_of_pos h2pi_pos (-z)] at hn
    exact (ne_of_gt (Real.rpow_pos_of_pos h2pi_pos (-z).re)) hn
  exact mul_ne_zero (mul_ne_zero two_ne_zero hcpow) (Complex.Gamma_ne_zero_of_re_pos hz)

/-- Local archimedean Gamma factor at an infinite place `w : NumberField.InfinitePlace E`,
evaluating to $\Gamma_{\mathbb{R}}(s + \mu)$ at real places and $\Gamma_{\mathbb{C}}(s + \mu)$ at
complex places. -/
@[expose] noncomputable def archPlaceFactor {E : Type*} [Field E]
    (w : NumberField.InfinitePlace E) (μ s : ℂ) : ℂ :=
  by
    classical
    exact if NumberField.InfinitePlace.IsReal w then Complex.Gammaℝ (s + μ)
      else Complex.Gammaℂ (s + μ)

/-- Nonvanishing of `archPlaceFactor w μ s` on $\mathrm{Re}(s) \ge 1$ whenever $\mathrm{Re}(\mu)
> -1$. -/
theorem archPlaceFactor_ne_zero {E : Type*} [Field E]
    (w : NumberField.InfinitePlace E) {μ s : ℂ} (hμ : -1 < μ.re) (hs : 1 ≤ s.re) :
    archPlaceFactor w μ s ≠ 0 := by
  classical
  unfold archPlaceFactor
  have hre : 0 < (s + μ).re := by
    simp only [Complex.add_re]
    linarith
  split_ifs
  · exact gammaR_ne_zero_of_re_pos hre
  · exact gammaC_ne_zero_of_re_pos hre

/-- Global archimedean Gamma factor over all infinite places `w : NumberField.InfinitePlace E` of
a number field $E$. -/
@[expose] noncomputable def archGlobalFactor {E : Type*} [Field E] [NumberField E]
    (shifts : NumberField.InfinitePlace E → List ℂ) (s : ℂ) : ℂ :=
  by
    classical
    exact ∏ w : NumberField.InfinitePlace E,
      ((shifts w).map fun μ ↦ archPlaceFactor w μ s).prod

/-- Global archimedean Gamma factor `archGlobalFactor shifts s` is nonzero on $\mathrm{Re}(s) \ge 1$
whenever every spectral parameter satisfies $\mathrm{Re}(\mu) > -1$. -/
theorem archGlobalFactor_ne_zero {E : Type*} [Field E] [NumberField E]
    {shifts : NumberField.InfinitePlace E → List ℂ}
    (hshifts : ∀ w : NumberField.InfinitePlace E, ∀ μ ∈ shifts w, -1 < μ.re)
    {s : ℂ} (hs : 1 ≤ s.re) :
    archGlobalFactor shifts s ≠ 0 := by
  classical
  unfold archGlobalFactor
  rw [Finset.prod_ne_zero_iff]
  intro w _
  have hlist : ∀ μ ∈ shifts w, -1 < μ.re := hshifts w
  revert hlist
  induction shifts w with
  | nil =>
      intro _
      simp
  | cons μ tail ih =>
      intro hlist
      rw [List.map_cons, List.prod_cons]
      exact mul_ne_zero
        (archPlaceFactor_ne_zero w (hlist μ List.mem_cons_self) hs)
        (ih (fun ν hν ↦ hlist ν (List.mem_cons_of_mem μ hν)))

/-- Completed product $\Lambda(s) = L_\infty(s) (\prod_{v \in S} L_v(s)) L^S(s)$ assembling
archimedean Gamma factors, finite-$S$ local Euler factors, and a partial function `partialL`. -/
@[expose] noncomputable def completedL {E ι : Type*} [Field E] [NumberField E]
    (shifts : NumberField.InfinitePlace E → List ℂ) (S : Finset ι)
    (roots : ι → List ℂ) (q : ι → ℕ) (partialL : ℂ → ℂ) (s : ℂ) : ℂ :=
  archGlobalFactor shifts s * (∏ v ∈ S, localEulerFactor (roots v) (q v) s) * partialL s

/-- Vertical-edge nonvanishing of `completedL` at $1 + i t$ from archimedean Gamma bounds
$\mathrm{Re}(\mu) > -1$, finite-$S$ bounds $\|\alpha_{v, j}\| < q_v$ ($2 \le q_v$), and
`partialL (1 + I * t) ≠ 0`. -/
theorem completedL_edge_ne_zero {E ι : Type*} [Field E] [NumberField E]
    {shifts : NumberField.InfinitePlace E → List ℂ} {S : Finset ι}
    {roots : ι → List ℂ} {q : ι → ℕ} {partialL : ℂ → ℂ} (t : ℝ)
    (hshifts : ∀ w : NumberField.InfinitePlace E, ∀ μ ∈ shifts w, -1 < μ.re)
    (hq : ∀ v ∈ S, 2 ≤ q v)
    (hroots : ∀ v ∈ S, ∀ α ∈ roots v, ‖α‖ < (q v : ℝ))
    (hpart : partialL (1 + Complex.I * (t : ℂ)) ≠ 0) :
    completedL shifts S roots q partialL (1 + Complex.I * (t : ℂ)) ≠ 0 := by
  have hs : 1 ≤ (1 + Complex.I * (t : ℂ)).re := by simp
  have harch : archGlobalFactor shifts (1 + Complex.I * (t : ℂ)) ≠ 0 :=
    archGlobalFactor_ne_zero hshifts hs
  have hbad : (∏ v ∈ S, localEulerFactor (roots v) (q v) (1 + Complex.I * (t : ℂ))) ≠ 0 := by
    rw [Finset.prod_ne_zero_iff]
    intro v hv
    exact localEulerFactor_ne_zero (hq v hv) (hroots v hv) hs
  exact mul_ne_zero (mul_ne_zero harch hbad) hpart

/-- Closed right-half-plane nonvanishing `completedL shifts S roots q partialL s ≠ 0` for all
$\mathrm{Re}(s) \ge 1$ under local archimedean/Satake bounds together with nonvanishing of
`partialL` on $\mathrm{Re}(s) > 1$ and $\mathrm{Re}(s) = 1$. -/
theorem completedL_right_half_ne_zero {E ι : Type*} [Field E] [NumberField E]
    {shifts : NumberField.InfinitePlace E → List ℂ} {S : Finset ι}
    {roots : ι → List ℂ} {q : ι → ℕ} {partialL : ℂ → ℂ}
    (hshifts : ∀ w : NumberField.InfinitePlace E, ∀ μ ∈ shifts w, -1 < μ.re)
    (hq : ∀ v ∈ S, 2 ≤ q v)
    (hroots : ∀ v ∈ S, ∀ α ∈ roots v, ‖α‖ < (q v : ℝ))
    (hint : ∀ s : ℂ, 1 < s.re → partialL s ≠ 0)
    (hedge : ∀ t : ℝ, partialL (1 + Complex.I * (t : ℂ)) ≠ 0) :
    ∀ s : ℂ, 1 ≤ s.re → completedL shifts S roots q partialL s ≠ 0 := by
  intro s hs
  have harch : archGlobalFactor shifts s ≠ 0 := archGlobalFactor_ne_zero hshifts hs
  have hbad : (∏ v ∈ S, localEulerFactor (roots v) (q v) s) ≠ 0 := by
    rw [Finset.prod_ne_zero_iff]
    intro v hv
    exact localEulerFactor_ne_zero (hq v hv) (hroots v hv) hs
  have hpart : partialL s ≠ 0 := by
    rcases eq_or_lt_of_le hs with heq | hlt
    · have hs_eq : s = 1 + Complex.I * (s.im : ℂ) := by
        apply Complex.ext
        · simp [heq]
        · simp
      rw [hs_eq]
      exact hedge s.im
    · exact hint s hlt
  exact mul_ne_zero (mul_ne_zero harch hbad) hpart

/-- Finite-product nonvanishing along the vertical line $\mathrm{Re}(s) = 1$: if each factor
`cuspL a (1 + I * t)` is nonzero for `a ∈ A`, then their product over `A` is nonzero. -/
theorem isobaric_prod_edge_ne_zero {α : Type*} (A : Finset α) (cuspL : α → ℂ → ℂ)
    (hc : ∀ a ∈ A, ∀ t : ℝ, cuspL a (1 + Complex.I * (t : ℂ)) ≠ 0) (t : ℝ) :
    (∏ a ∈ A, cuspL a (1 + Complex.I * (t : ℂ))) ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun a ha ↦ hc a ha t

/-- Combined involutive-duality transfer and local completed-product nonvanishing along
$1 + i t$: under the hypotheses of `shahidi_contragredient_edge` at `dual π` together with
archimedean Gamma bounds $\mathrm{Re}(\mu) > -1$ and finite-$S$ bounds $\|\alpha_{v, j}\| < q_v$
($2 \le q_v$) at `π`, both `partialL π (1 + I * t)` and `completedL (shifts π) (S π) (roots π)
(q π) (partialL π) (1 + I * t)` are nonzero for every `t : ℝ`. -/
theorem shahidi_numberField_edge {E ρ ι : Type*} [Field E] [NumberField E]
    (dual : ρ → ρ) (shifts : ρ → NumberField.InfinitePlace E → List ℂ)
    (S : ρ → Finset ι) (roots : ρ → ι → List ℂ) (q : ρ → ι → ℕ)
    (partialL : ρ → ℂ → ℂ) (eisenW : ρ → ℂ → ℂ) (localW : ρ → ι → ℂ → ℂ) (π : ρ)
    (hdual : dual (dual π) = π)
    (hshifts : ∀ w : NumberField.InfinitePlace E, ∀ μ ∈ shifts π w, -1 < μ.re)
    (hq : ∀ v ∈ S π, 2 ≤ q π v)
    (hroots : ∀ v ∈ S π, ∀ α ∈ roots π v, ‖α‖ < (q π v : ℝ))
    (hcontL : ∀ t : ℝ,
      ContinuousAt (fun s : ℂ ↦ partialL (dual (dual π)) (1 + s)) (Complex.I * (t : ℂ)))
    (hcontE : ∀ t : ℝ, ContinuousAt (eisenW (dual π)) (Complex.I * (t : ℂ)))
    (hcontW : ∀ t : ℝ, ∀ v ∈ S (dual π),
      ContinuousAt (localW (dual π) v) (Complex.I * (t : ℂ)))
    (hid : ∀ s : ℂ, 0 < s.re →
      partialL (dual (dual π)) (1 + s) * eisenW (dual π) s =
        ∏ v ∈ S (dual π), localW (dual π) v s)
    (hloc : ∀ t : ℝ, ∀ v ∈ S (dual π), localW (dual π) v (Complex.I * (t : ℂ)) ≠ 0) :
    ∀ t : ℝ,
      partialL π (1 + Complex.I * (t : ℂ)) ≠ 0 ∧
        completedL (shifts π) (S π) (roots π) (q π) (partialL π) (1 + Complex.I * (t : ℂ)) ≠
          0 := by
  have hpart_all : ∀ t : ℝ, partialL π (1 + Complex.I * (t : ℂ)) ≠ 0 :=
    shahidi_contragredient_edge dual partialL eisenW S localW π
      hdual hcontL hcontE hcontW hid hloc
  intro t
  exact ⟨hpart_all t, completedL_edge_ne_zero t hshifts hq hroots (hpart_all t)⟩

/-- Over $E = \mathbb{Q}$, the unique infinite place `Rat.infinitePlace` is real, so
`archPlaceFactor Rat.infinitePlace μ s` reduces directly to $\Gamma_{\mathbb{R}}(s + \mu)$. -/
theorem archPlaceFactor_rat_eq (μ s : ℂ) :
    archPlaceFactor Rat.infinitePlace μ s = Complex.Gammaℝ (s + μ) := by
  simp [archPlaceFactor, Rat.isReal_infinitePlace]

/-! ### Sharpness counterexamples -/

/-- **Sharpness Counterexample 1 (Simple Pole at $s = 0$ Allows a Zero at $z = 1$)**: For any
nonzero $\kappa \neq 0$, $E_{\mathrm{pol}}(s) = \kappa / s$ and
$L_{\mathrm{pol}}(z) = (z - 1) / \kappa$ satisfy $L_{\mathrm{pol}}(1 + s) E_{\mathrm{pol}}(s) =
1$ for all $s \neq 0$, and $E_{\mathrm{pol}}$ is complex differentiable at $i t$ for every
$t \neq 0$, yet $E_{\mathrm{pol}}$ fails to be complex differentiable at $0$ while
$L_{\mathrm{pol}}(1) = 0$. -/
theorem rank_one_pole_not_diff {κ : ℂ} (hκ : κ ≠ 0) :
    (∀ s : ℂ, s ≠ 0 → ((1 + s - 1) / κ) * (κ / s) = 1) ∧
      (∀ t : ℝ, t ≠ 0 → DifferentiableAt ℂ (fun z : ℂ ↦ κ / z) (Complex.I * (t : ℂ))) ∧
      ¬DifferentiableAt ℂ (fun z : ℂ ↦ κ / z) 0 ∧
      ((1 + Complex.I * (0 : ℝ) - 1) / κ) = 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro s hs
    have h1 : 1 + s - 1 = s := by ring
    rw [h1]
    field_simp [hs, hκ]
  · intro t ht
    have hz : Complex.I * (t : ℂ) ≠ 0 :=
      mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr ht)
    exact (differentiableAt_const κ).div differentiableAt_id hz
  · intro hdiff
    have hcont : ContinuousAt (fun z : ℂ ↦ κ / z) 0 := hdiff.continuousAt
    have hseq :
        Filter.Tendsto (fun k : ℕ ↦ Complex.ofReal (((k : ℝ) + 1)⁻¹)) Filter.atTop (nhds 0) := by
      have hreal : Filter.Tendsto (fun k : ℕ ↦ ((k : ℝ) + 1)⁻¹) Filter.atTop (nhds (0 : ℝ)) :=
        tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      have hc : ContinuousAt Complex.ofReal (0 : ℝ) := Complex.continuous_ofReal.continuousAt
      exact (Complex.ofReal_zero ▸ hc.tendsto).comp hreal
    have hval : Filter.Tendsto (fun k : ℕ ↦ κ / Complex.ofReal (((k : ℝ) + 1)⁻¹))
        Filter.atTop (nhds (κ / 0)) :=
      hcont.tendsto.comp hseq
    have hprod : Filter.Tendsto
        (fun k : ℕ ↦ (κ / Complex.ofReal (((k : ℝ) + 1)⁻¹)) * Complex.ofReal (((k : ℝ) + 1)⁻¹))
        Filter.atTop (nhds ((κ / 0) * 0)) :=
      hval.mul hseq
    have hconst :
        (fun k : ℕ ↦ (κ / Complex.ofReal (((k : ℝ) + 1)⁻¹)) * Complex.ofReal (((k : ℝ) + 1)⁻¹)) =
          fun _ : ℕ ↦ κ := by
      funext k
      have hk_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
      have hk_ne : Complex.ofReal (((k : ℝ) + 1)⁻¹) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (inv_ne_zero (ne_of_gt hk_pos))
      exact div_mul_cancel₀ κ hk_ne
    rw [hconst, mul_zero] at hprod
    exact hκ (tendsto_nhds_unique tendsto_const_nhds hprod)
  · simp

/-- **Sharpness Counterexample 2 (Identically Zero Cofactor $E \equiv 0$)**: When the cofactor
vanishes identically ($E(s) = 0$ for all $s \in \mathbb{C}$), the entire function
$L_{\mathrm{deg}}(z) = z - (1 + i t)$ satisfies $L_{\mathrm{deg}}(1 + s) E(s) = 0$ for all
$s \in \mathbb{C}$ yet vanishes at $1 + i t$. -/
theorem nongeneric_whittaker_allows_zero (t : ℝ) :
    (∀ z : ℂ, DifferentiableAt ℂ (fun w : ℂ ↦ w - (1 + Complex.I * (t : ℂ))) z) ∧
      (∀ s : ℂ, ((1 + s) - (1 + Complex.I * (t : ℂ))) * (0 : ℂ) = 0) ∧
      ((fun w : ℂ ↦ w - (1 + Complex.I * (t : ℂ))) (1 + Complex.I * (t : ℂ)) = 0) := by
  refine ⟨?_, ?_, sub_self (1 + Complex.I * (t : ℂ))⟩
  · intro z
    exact differentiableAt_id.sub (differentiableAt_const (1 + Complex.I * (t : ℂ)))
  · intro s
    exact mul_zero _

/-- Concrete non-scalar linear isometric reflection `(v.ofLp 0, v.ofLp 1) ↦ (-v.ofLp 0, v.ofLp 1)`
on `EuclideanSpace ℂ (Fin 2)` realizing both $-1$ and $+1$ eigenvalues on orthogonal coordinate
lines. -/
@[expose] noncomputable def oddParityUnitary :
    EuclideanSpace ℂ (Fin 2) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin 2) :=
  { toLinearEquiv :=
      { toFun := fun v ↦
          (WithLp.equiv 2 (Fin 2 → ℂ)).symm fun i ↦ if i = 0 then -v.ofLp 0 else v.ofLp 1
        map_add' := fun u v ↦ by
          ext i
          fin_cases i
          · simp [add_comm]
          · simp
        map_smul' := fun c v ↦ by
          ext i
          fin_cases i
          · simp
          · simp
        invFun := fun v ↦
          (WithLp.equiv 2 (Fin 2 → ℂ)).symm fun i ↦ if i = 0 then -v.ofLp 0 else v.ofLp 1
        left_inv := fun v ↦ by
          ext i
          fin_cases i
          · simp
          · simp
        right_inv := fun v ↦ by
          ext i
          fin_cases i
          · simp
          · simp }
    norm_map' := fun v ↦ by
      rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
      congr 1
      rw [Fin.sum_univ_two, Fin.sum_univ_two]
      simp [WithLp.equiv_symm_apply] }

/-- **Sharpness Counterexample 3A (Symmetry-Point Cancellation)**: On the $-1$-eigenvector
$e_0 \neq 0$ where `oddParityUnitary e₀ = -e₀` (distinct from the $+1$-eigenvector $e_1$ where
`oddParityUnitary e₁ = e₁`), the two-term profile `langlandsConstTerm oddParityUnitary.toLinearMap
0 0 e₀` vanishes identically. -/
theorem odd_parity_constTerm_zero :
    EuclideanSpace.single (0 : Fin 2) (1 : ℂ) ≠ 0 ∧
      oddParityUnitary (EuclideanSpace.single (1 : Fin 2) (1 : ℂ)) =
        EuclideanSpace.single (1 : Fin 2) (1 : ℂ) ∧
      langlandsConstTerm oddParityUnitary.toLinearMap 0 0
        (EuclideanSpace.single (0 : Fin 2) (1 : ℂ)) = 0 := by
  refine ⟨?_, ?_, ?_⟩
  · intro h
    have h0 : (EuclideanSpace.single (0 : Fin 2) (1 : ℂ)).ofLp 0 = 0 :=
      congrArg (fun w : EuclideanSpace ℂ (Fin 2) ↦ w.ofLp 0) h
    simp [EuclideanSpace.single] at h0
  · ext i
    fin_cases i
    · simp [oddParityUnitary, WithLp.equiv_symm_apply, EuclideanSpace.single]
    · simp [oddParityUnitary, WithLp.equiv_symm_apply, EuclideanSpace.single]
  · rw [langlandsConstTerm_zero_shift]
    ext i
    fin_cases i
    · simp [oddParityUnitary, WithLp.equiv_symm_apply, EuclideanSpace.single]
    · simp [oddParityUnitary, WithLp.equiv_symm_apply, EuclideanSpace.single]

/-- **Sharpness Counterexample 3B (Central Symmetry Line $\mathrm{Re}(s) = 1 / 2$ vs.
$\mathrm{Re}(s) = 1$)**: Any function satisfying $\Lambda(s) = -\Lambda(1 - s)$ vanishes at
$s = 1 / 2$, and the concrete model $\Lambda_{\mathrm{odd}}(s) = s - 1 / 2$ vanishes at
$s = 1 / 2$ while remaining nonzero at $1 + i t$ for every $t \in \mathbb{R}$. -/
theorem odd_root_central_vanishing :
    (∀ Λ : ℂ → ℂ, (∀ s : ℂ, Λ s = -Λ (1 - s)) → Λ (2 : ℂ)⁻¹ = 0) ∧
      (∀ s : ℂ, (s - (2 : ℂ)⁻¹) = -((1 - s) - (2 : ℂ)⁻¹)) ∧
      (∀ t : ℝ, (1 + Complex.I * (t : ℂ)) - (2 : ℂ)⁻¹ ≠ 0) := by
  refine ⟨?_, ?_, ?_⟩
  · intro Λ hfe
    have hhalf : (1 : ℂ) - (2 : ℂ)⁻¹ = (2 : ℂ)⁻¹ := by norm_num
    have hself : Λ (2 : ℂ)⁻¹ = -Λ (2 : ℂ)⁻¹ := by
      have h0 := hfe (2 : ℂ)⁻¹
      rwa [hhalf] at h0
    have htwo : (2 : ℂ) * Λ (2 : ℂ)⁻¹ = 0 := by
      calc
        (2 : ℂ) * Λ (2 : ℂ)⁻¹ = Λ (2 : ℂ)⁻¹ + Λ (2 : ℂ)⁻¹ := two_mul _
        _ = -Λ (2 : ℂ)⁻¹ + Λ (2 : ℂ)⁻¹ := by rw [← hself]
        _ = 0 := neg_add_cancel _
    exact (mul_eq_zero.mp htwo).resolve_left two_ne_zero
  · intro s
    ring
  · intro t hzero
    have heq : 1 + Complex.I * (t : ℂ) = (2 : ℂ)⁻¹ := sub_eq_zero.mp hzero
    have hre : (1 + Complex.I * (t : ℂ)).re = ((2 : ℂ)⁻¹).re := congrArg Complex.re heq
    simp only [Complex.add_re, Complex.one_re, Complex.mul_re, Complex.I_re, Complex.I_im,
      zero_mul, one_mul, Complex.ofReal_im, sub_zero, add_zero] at hre
    norm_num at hre

end PaperLib.NumberTheory.Automorphic.ImaginaryAxisNonzero
