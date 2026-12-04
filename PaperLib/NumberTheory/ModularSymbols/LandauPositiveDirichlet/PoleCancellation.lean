module

public import Mathlib.Analysis.Complex.RemovableSingularity
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.NumberTheory.LSeries.Nonvanishing
public import Mathlib.NumberTheory.LSeries.Positivity
public import TauCeti.Analysis.SpecialFunctions.Trigonometric.NonnegCombination
public import TauCeti.NumberTheory.LSeries.Landau
public import TauCeti.NumberTheory.LSeries.Quadratic.Pair.Basic

import Mathlib.Analysis.Complex.Convex
import TauCeti.NumberTheory.DirichletCharacter.Quadratic
import TauCeti.NumberTheory.LSeries.Conjugate
import TauCeti.NumberTheory.LSeries.RiemannZeta

/-!
# Landau Pole-Zero Cancellation Contradictions and Edge Nonvanishing Engines

This module develops two classical mechanisms converting positivity of Dirichlet series into
boundary nonvanishing theorems for $L$-functions along a vertical line $\mathrm{Re}(s) = \sigma_0$:

1. **Removable singularity cancellation on open right half-planes**:
   - Residue regularization `residueExtension` clearing simple poles of known residue on open sets
     and half-planes, instantiated on $\zeta(s)$ and principal $L$-functions $L(s, \chi_0)$.
   - Single-pole removable-singularity cancellation `clearedSimplePole` and
     `differentiableOn_update_mul_div_sub_halfPlane` clearing $(s - \sigma_0)^{-1}$ against a zero
     $H(\sigma_0) = 0$ on $\{s \in \mathbb{C} : \sigma_1 < \mathrm{Re}(s)\}$.
   - Double-pole Rankin--Landau cancellation `clearedDoublePole` and
     `exists_differentiableOn_doublePole_cancel` clearing two simple poles simultaneously against
     a pair of zeros $H_1(\sigma_0) = H_2(\sigma_0) = 0$.
   - Conjugate-pair vanishing `eq_zero_of_eq_conj_of_eq_zero` and holomorphic shifted Schwarz
     reflection `shiftedConj`, identifying $s \mapsto \overline{L(\bar{s} + it)}$ with
     $L(s - it, \bar{f})$.
2. **Landau pole-zero contradiction theorems**:
   - Single-pole and master double-pole half-plane nonvanishing engines
     `ne_zero_of_singlePole_cancel` and `ne_zero_of_doublePole_cancel` (plus conjugate and shifted
     Schwarz specializations), combining half-plane identity-theorem continuation with
     `TauCeti.LSeries.abscissaOfAbsConv_le_of_differentiableOn`.
   - Global entire-extension trivial-zero nonvanishing theorems
     `ne_zero_of_imp_entire_real_zero`, `ne_zero_of_entire_singlePole_trivial_zero`, and
     `ne_zero_of_entire_doublePole_trivial_zero` via `LSeries.positive_of_differentiable_of_eqOn`.
3. **Generalized asymptotic edge blowup nonvanishing criteria**:
   - General weighted pole-zero dominance `ne_zero_of_pole_zero_dominance` ($p_1 + p_2 < q$) on
     arbitrary vertical lines $\mathrm{Re}(s) = \sigma_0$ and ordinates $t \in \mathbb{R}$, yielding
     `ne_zero_of_shifted_threeFourOne`, Rankin's $2$-$4$-$1$-$2$ criterion
     `ne_zero_of_twoFourOneTwo`, and the Rankin--Iwaniec $1$-$2$-$4$-$1$ and $1$-$2$-$4$-$2$
     criteria `ne_zero_of_oneTwoFourOne` and `ne_zero_of_oneTwoFourTwo`.
4. **Unconditional classical witnesses and sharpness counterexamples**:
   - The $3$-$4$-$2$ trigonometric square $(2\cos\theta + 1)^2$, the unconditional $2$-$4$-$1$-$2$
     Euler-product inequality, direct proofs of $\zeta(1 + it) \ne 0$ ($t \ne 0$) and quadratic
     $L(1, \chi) \ne 0$ (both via Landau's 1905 half-plane double-pole contradiction at $s = 1/2$
     and via the global trivial zero $\zeta(-2) = 0$), and odd-prime Legendre witnesses.
   - Sharpness counterexamples proving necessity of strict exponent dominance $q > p_1 + p_2$
     ($4 > 3$) and necessity of coefficient nonnegativity $0 \le a$ (via the alternating Dirichlet
     eta series $\eta(s) = (1 - 2^{1 - s})\zeta(s)$).

## References

* E. Landau (1905), *Über einen Satz von Tschebyschef*, Math. Ann. **61**, 527–550.
* R. A. Rankin (1939), *Contributions to the theory of Ramanujan's function $\tau(n)$ and similar
  arithmetical functions. II*, Proc. Cambridge Philos. Soc. **35**, 357–372.
* H. Davenport (2000), *Multiplicative Number Theory*, 3rd ed., Graduate Texts in Mathematics
  **74**, Springer, Chapter 4.
* H. Iwaniec (1997), *Topics in Classical Automorphic Forms*, Graduate Studies in Mathematics
  **17**, Amer. Math. Soc., Chapters 5 and 13.

## Main declarations

- Pole-clearing operators and Schwarz reflection
  (`namespace ModularSymbols.LandauDirichlet.PoleCancel`):
  `residueExtension`, `clearedSimplePole`, `clearedDoublePole`, `shiftedConj`,
  `differentiableOn_update_mul_div_sub_halfPlane`, `exists_differentiableOn_doublePole_cancel`,
  `differentiableOn_shiftedConj_halfPlane`, `shiftedConj_LSeries_eq`.
- Landau pole-zero contradiction engines:
  `ne_zero_of_singlePole_cancel`, `ne_zero_of_doublePole_cancel`,
  `ne_zero_of_doublePole_cancel_conj`, `ne_zero_of_doublePole_cancel_shiftedConj`,
  `ne_zero_of_imp_entire_real_zero`, `ne_zero_of_entire_singlePole_trivial_zero`,
  `ne_zero_of_entire_doublePole_trivial_zero`.
- Asymptotic edge blowup criteria:
  `ne_zero_of_pole_zero_dominance`, `ne_zero_of_shifted_threeFourOne`,
  `ne_zero_of_twoFourOneTwo`, `ne_zero_of_oneTwoFourOne`, `ne_zero_of_oneTwoFourTwo`.
- Concrete witnesses and sharpness counterexamples:
  `norm_LFunction_twoFourOneTwo_ge_one`, `riemannZeta_one_add_I_mul_ne_zero_via_twoFourOneTwo`,
  `quadratic_LFunction_one_ne_zero_via_doublePole`,
  `quadratic_LFunction_one_ne_zero_via_trivialZero`, `exists_nontrivial_quadratic_char_odd_prime`,
  `exists_nontrivial_quadratic_char_mod_three`, `sharpness_equal_pole_zero_twoFourOneTwo`,
  `sharpness_sign_changing_pole_cancel`.

## Blueprint anchors

Subsection `\label{subsec:lpdp-pole-cancel}`:
- `\label{def:lpdp-pc-operators}`:
  `residueExtension`, `residueExtension_def`, `residueExtension_same`, `residueExtension_of_ne`,
  `clearedSimplePole`, `clearedSimplePole_def`, `clearedSimplePole_same`,
  `clearedSimplePole_of_ne`, `clearedDoublePole`, `clearedDoublePole_def`,
  `clearedDoublePole_same`, `clearedDoublePole_of_ne`.
- `\label{lem:lpdp-pc-residue-ext}`:
  `differentiableOn_residueExtension_of_open`, `differentiableOn_residueExtension_halfPlane`,
  `differentiable_residueExtension_riemannZeta`,
  `differentiable_residueExtension_LFunctionTrivChar`.
- `\label{thm:lpdp-pc-single-cancel}`:
  `clearedSimplePole_eq_mul_dslope`, `clearedSimplePole_eq_div_mul`,
  `clearedSimplePole_eq_mul_of_residue`, `differentiableOn_clearedSimplePole_of_open`,
  `differentiableOn_update_mul_div_sub_halfPlane`.
- `\label{thm:lpdp-pc-double-cancel}`:
  `clearedDoublePole_eq_prod_of_poles`, `differentiableOn_clearedDoublePole_halfPlane`,
  `exists_differentiableOn_doublePole_cancel`.
- `\label{prop:lpdp-pc-conj}`:
  `shiftedConj`, `shiftedConj_def`, `shiftedConj_ofReal`, `eq_zero_of_eq_conj_of_eq_zero`,
  `differentiableOn_shiftedConj_halfPlane`, `shiftedConj_LSeries_eq`.
- `\label{lem:lpdp-pc-identity}`:
  `eqOn_LSeries_of_differentiableOn_of_eq_right`,
  `abscissaOfAbsConv_le_of_differentiableOn_of_eq_right`.
- `\label{thm:lpdp-pc-single-landau}`:
  `ne_zero_of_singlePole_cancel`.
- `\label{thm:lpdp-pc-master-double}`:
  `ne_zero_of_doublePole_cancel_on_conv`, `ne_zero_of_doublePole_cancel`,
  `ne_zero_of_doublePole_cancel_conj`, `ne_zero_of_doublePole_cancel_shiftedConj`.
- `\label{thm:lpdp-pc-entire-trivial}`:
  `entire_pos_of_nonneg_of_eqOn_re_gt`, `ne_zero_of_imp_entire_real_zero`,
  `ne_zero_of_entire_singlePole_trivial_zero`, `ne_zero_of_entire_doublePole_trivial_zero`.
- `\label{lem:lpdp-pc-horiz-bigO}`:
  `isBigO_inv_sub_of_tendsto_sub_mul`, `isBigO_sub_of_differentiableAt_eq_zero`.
- `\label{thm:lpdp-pc-general-edge}`:
  `ne_zero_of_pole_zero_dominance`.
- `\label{cor:lpdp-pc-rankin-variants}`:
  `ne_zero_of_shifted_threeFourOne`, `ne_zero_of_twoFourOneTwo`,
  `ne_zero_of_oneTwoFourOne`, `ne_zero_of_oneTwoFourTwo`.
- `\label{prop:lpdp-pc-trig-euler}`:
  `twoFourOneTwoWeight`, `twoFourOneTwoFrequency`, `twoFourOneTwoCombination`,
  `twoFourOneTwoCombination_def`, `twoFourOneTwoWeight_zero`, `twoFourOneTwoWeight_one`,
  `twoFourOneTwoWeight_two`, `twoFourOneTwoFrequency_zero`, `twoFourOneTwoFrequency_one`,
  `twoFourOneTwoFrequency_two`, `trigonometricCombination_twoFourOneTwo`,
  `twoFourOneTwoCombination_eq_sq`, `isNonnegativeTrigonometricCombination_twoFourOneTwo`,
  `twoFourOneTwoCombination_nonneg`, `twoFourOneTwo_re_neg_log_one_sub_nonneg`,
  `norm_LFunction_twoFourOneTwo_ge_one`.
- `\label{thm:lpdp-pc-witnesses}`:
  `riemannZeta_one_add_I_mul_ne_zero_via_twoFourOneTwo`,
  `riemannZeta_one_add_I_mul_ne_zero_via_threeFourOne`,
  `abscissaOfAbsConv_zetaMulPairCoeffs_ge_half`,
  `quadratic_LFunction_one_ne_zero_via_doublePole`,
  `quadratic_LFunction_one_ne_zero_via_trivialZero`,
  `exists_nontrivial_quadratic_char_odd_prime`,
  `exists_nontrivial_quadratic_char_mod_three`.
- `\label{thm:lpdp-pc-sharp-exp}`:
  `sharpness_equal_pole_zero_twoFourOneTwo`, `sharpness_equal_pole_zero_doublePole_factor`.
- `\label{thm:lpdp-pc-sharp-sign}`:
  `altZetaCoeffs`, `altZetaCoeffs_def`, `altZetaCoeffs_one`, `altZetaCoeffs_two`,
  `not_nonneg_altZetaCoeffs`, `abscissaOfAbsConv_altZetaCoeffs`,
  `sharpness_sign_changing_pole_cancel`.
-/

@[expose] public section

namespace ModularSymbols.LandauDirichlet.PoleCancel

open Asymptotics Complex Filter Metric Set
open ArithmeticFunction hiding log
open scoped Topology ComplexOrder

/-! ### 1. Removable Singularity Cancellation on Open Half-Planes -/

section RemovableSingularity

/-- Residue regularization of a meromorphic function `P` with a simple pole at `c` of residue `r`,
obtained by updating `s ↦ (s - c) * P s` to take the value `r` at `c`. -/
noncomputable def residueExtension (P : ℂ → ℂ) (c r : ℂ) : ℂ → ℂ := by
  classical
  exact Function.update (fun s ↦ (s - c) * P s) c r

/-- Defining formula for `residueExtension`. -/
theorem residueExtension_def (P : ℂ → ℂ) (c r : ℂ) :
    residueExtension P c r = by
      classical
      exact Function.update (fun s ↦ (s - c) * P s) c r :=
  rfl

/-- At the pole point `c`, `residueExtension P c r` evaluates to `r`. -/
@[simp]
theorem residueExtension_same (P : ℂ → ℂ) (c r : ℂ) :
    residueExtension P c r c = r := by
  classical
  simp [residueExtension]

/-- Away from `c`, `residueExtension P c r s` agrees with `(s - c) * P s`. -/
theorem residueExtension_of_ne (P : ℂ → ℂ) {c r s : ℂ} (hs : s ≠ c) :
    residueExtension P c r s = (s - c) * P s := by
  classical
  exact Function.update_of_ne hs r (fun z ↦ (z - c) * P z)

/-- Single-pole cancellation operator clearing a simple pole at `c` of `G(s) / (s - c)` against a
factor `H` vanishing at `c`, updating `s ↦ G s * (H s / (s - c))` at `c` to `G c * deriv H c`. -/
noncomputable def clearedSimplePole (G H : ℂ → ℂ) (c : ℂ) : ℂ → ℂ := by
  classical
  exact Function.update (fun s ↦ G s * (H s / (s - c))) c (G c * deriv H c)

/-- Defining formula for `clearedSimplePole`. -/
theorem clearedSimplePole_def (G H : ℂ → ℂ) (c : ℂ) :
    clearedSimplePole G H c = by
      classical
      exact Function.update (fun s ↦ G s * (H s / (s - c))) c (G c * deriv H c) :=
  rfl

/-- At `c`, `clearedSimplePole G H c` evaluates to `G c * deriv H c`. -/
@[simp]
theorem clearedSimplePole_same (G H : ℂ → ℂ) (c : ℂ) :
    clearedSimplePole G H c c = G c * deriv H c := by
  classical
  simp [clearedSimplePole]

/-- Away from `c`, `clearedSimplePole G H c s` equals `G s * (H s / (s - c))`. -/
theorem clearedSimplePole_of_ne (G H : ℂ → ℂ) {c s : ℂ} (hs : s ≠ c) :
    clearedSimplePole G H c s = G s * (H s / (s - c)) := by
  classical
  exact Function.update_of_ne hs (G c * deriv H c) (fun z ↦ G z * (H z / (z - c)))

/-- Double-pole Rankin--Landau cancellation operator clearing two simple poles at `c` against two
factors `H₁` and `H₂` vanishing at `c`. -/
noncomputable def clearedDoublePole (G₁ G₂ H₁ H₂ : ℂ → ℂ) (c : ℂ) : ℂ → ℂ :=
  fun s ↦ clearedSimplePole G₁ H₁ c s * clearedSimplePole G₂ H₂ c s

/-- Pointwise product formula for `clearedDoublePole`. -/
theorem clearedDoublePole_def (G₁ G₂ H₁ H₂ : ℂ → ℂ) (c s : ℂ) :
    clearedDoublePole G₁ G₂ H₁ H₂ c s =
      clearedSimplePole G₁ H₁ c s * clearedSimplePole G₂ H₂ c s :=
  rfl

/-- At `c`, `clearedDoublePole` evaluates to `(G₁ c * deriv H₁ c) * (G₂ c * deriv H₂ c)`. -/
@[simp]
theorem clearedDoublePole_same (G₁ G₂ H₁ H₂ : ℂ → ℂ) (c : ℂ) :
    clearedDoublePole G₁ G₂ H₁ H₂ c c =
      (G₁ c * deriv H₁ c) * (G₂ c * deriv H₂ c) := by
  simp [clearedDoublePole]

/-- Away from `c`, `clearedDoublePole` factors as
`(G₁ s / (s - c)) * (G₂ s / (s - c)) * H₁ s * H₂ s`. -/
theorem clearedDoublePole_of_ne (G₁ G₂ H₁ H₂ : ℂ → ℂ) {c s : ℂ} (hs : s ≠ c) :
    clearedDoublePole G₁ G₂ H₁ H₂ c s =
      (G₁ s / (s - c)) * (G₂ s / (s - c)) * H₁ s * H₂ s := by
  rw [clearedDoublePole_def, clearedSimplePole_of_ne G₁ H₁ hs, clearedSimplePole_of_ne G₂ H₂ hs]
  ring

private lemma isOpen_re_gt (σ₁ : ℝ) : IsOpen {s : ℂ | σ₁ < s.re} :=
  isOpen_lt continuous_const Complex.continuous_re

private lemma ofReal_mem_re_gt {σ₁ σ₀ : ℝ} (h : σ₁ < σ₀) :
    (σ₀ : ℂ) ∈ {s : ℂ | σ₁ < s.re} := by
  simpa using h

/-- If `P` is complex differentiable on `U \ {c}` for an open set `U` containing `c` and
`(s - c) * P s → r` on `𝓝[≠] c`, then `residueExtension P c r` is complex differentiable on `U`. -/
theorem differentiableOn_residueExtension_of_open {P : ℂ → ℂ} {U : Set ℂ} {c r : ℂ}
    (hU : IsOpen U) (hc : c ∈ U) (hP : DifferentiableOn ℂ P (U \ {c}))
    (hlim : Tendsto (fun s ↦ (s - c) * P s) (𝓝[≠] c) (𝓝 r)) :
    DifferentiableOn ℂ (residueExtension P c r) U := by
  classical
  rw [residueExtension_def]
  refine (Complex.differentiableOn_compl_singleton_and_continuousAt_iff (hU.mem_nhds hc)).mp
    ⟨?_, continuousAt_update_same.mpr hlim⟩
  refine ((differentiableOn_id.sub_const c).mul hP).congr fun s hs ↦ ?_
  exact Function.update_of_ne hs.2 r (fun z ↦ (z - c) * P z)

/-- Half-plane specialization of `differentiableOn_residueExtension_of_open` on
`{s : ℂ | σ₁ < s.re}` for `σ₁ < σ₀`. -/
theorem differentiableOn_residueExtension_halfPlane {P : ℂ → ℂ} {σ₁ σ₀ : ℝ} {r : ℂ}
    (hσ : σ₁ < σ₀) (hP : DifferentiableOn ℂ P ({s : ℂ | σ₁ < s.re} \ {(σ₀ : ℂ)}))
    (hlim : Tendsto (fun s ↦ (s - (σ₀ : ℂ)) * P s) (𝓝[≠] (σ₀ : ℂ)) (𝓝 r)) :
    DifferentiableOn ℂ (residueExtension P (σ₀ : ℂ) r) {s : ℂ | σ₁ < s.re} :=
  differentiableOn_residueExtension_of_open (isOpen_re_gt σ₁) (ofReal_mem_re_gt hσ) hP hlim

/-- The residue regularization `(s - 1) ζ(s)` with value `1` at `s = 1` is entire. -/
theorem differentiable_residueExtension_riemannZeta :
    Differentiable ℂ (residueExtension riemannZeta 1 1) := by
  rw [← differentiableOn_univ]
  exact differentiableOn_residueExtension_of_open isOpen_univ (mem_univ 1)
    (fun _ hs ↦ (differentiableAt_riemannZeta hs.2).differentiableWithinAt)
    riemannZeta_residue_one

/-- For every nonzero modulus `N`, the residue regularization of `L(s, χ₀)` at `s = 1` with Euler
residue `∏ p ∈ N.primeFactors, (1 - p⁻¹)` is an entire function. -/
theorem differentiable_residueExtension_LFunctionTrivChar (N : ℕ) [NeZero N] :
    Differentiable ℂ
      (residueExtension (DirichletCharacter.LFunctionTrivChar N) 1
        (∏ p ∈ N.primeFactors, (1 - (p : ℂ)⁻¹))) := by
  rw [← differentiableOn_univ]
  exact differentiableOn_residueExtension_of_open isOpen_univ (mem_univ 1)
    (fun s hs ↦
      (DirichletCharacter.differentiableAt_LFunction 1 s (.inl hs.2)).differentiableWithinAt)
    DirichletCharacter.LFunctionTrivChar_residue_one

/-- When `H c = 0`, `clearedSimplePole G H c` coincides with `s ↦ G s * dslope H c s`. -/
theorem clearedSimplePole_eq_mul_dslope {G H : ℂ → ℂ} {c : ℂ} (hH₀ : H c = 0) :
    clearedSimplePole G H c = fun s ↦ G s * dslope H c s := by
  funext s
  rcases eq_or_ne s c with rfl | hs
  · simp
  · rw [clearedSimplePole_of_ne G H hs, dslope_of_ne H hs, slope_def_field, hH₀, sub_zero]

/-- Away from `c`, `clearedSimplePole G H c s` equals `(G s / (s - c)) * H s`. -/
theorem clearedSimplePole_eq_div_mul (G H : ℂ → ℂ) {c s : ℂ} (hs : s ≠ c) :
    clearedSimplePole G H c s = (G s / (s - c)) * H s := by
  rw [clearedSimplePole_of_ne G H hs]
  ring

/-- Away from `c`, if `G s = (s - c) * P s`, then `clearedSimplePole G H c s = P s * H s`. -/
theorem clearedSimplePole_eq_mul_of_residue {G P : ℂ → ℂ} (H : ℂ → ℂ) {c s : ℂ}
    (hs : s ≠ c) (hG : G s = (s - c) * P s) :
    clearedSimplePole G H c s = P s * H s := by
  rw [clearedSimplePole_eq_div_mul G H hs, hG, mul_div_cancel_left₀ (P s) (sub_ne_zero.mpr hs)]

/-- **Single-pole removable singularity theorem on open sets.** If `U` is open, `c ∈ U`, `G` and
`H` are complex differentiable on `U`, and `H c = 0`, then `clearedSimplePole G H c` is complex
differentiable on `U`. -/
theorem differentiableOn_clearedSimplePole_of_open {G H : ℂ → ℂ} {U : Set ℂ} {c : ℂ}
    (hU : IsOpen U) (hc : c ∈ U) (hG : DifferentiableOn ℂ G U) (hH : DifferentiableOn ℂ H U)
    (hH₀ : H c = 0) :
    DifferentiableOn ℂ (clearedSimplePole G H c) U := by
  rw [clearedSimplePole_eq_mul_dslope hH₀]
  exact hG.mul ((Complex.differentiableOn_dslope (hU.mem_nhds hc)).mpr hH)

/-- **Single-pole cancellation on open right half-planes.** If `σ₁ < σ₀` and `G, H : ℂ → ℂ` are
complex differentiable on `{s : ℂ | σ₁ < s.re}` with `H (σ₀ : ℂ) = 0`, then
`Function.update (fun s ↦ G s * (H s / (s - σ₀))) (σ₀ : ℂ) (G σ₀ * deriv H σ₀)` is complex
differentiable on `{s : ℂ | σ₁ < s.re}` and agrees with `(G s / (s - σ₀)) * H s` at all `s ≠ σ₀`
with `σ₁ < s.re`. -/
theorem differentiableOn_update_mul_div_sub_halfPlane [DecidableEq ℂ] {G H : ℂ → ℂ} {σ₁ σ₀ : ℝ}
    (hσ : σ₁ < σ₀) (hG : DifferentiableOn ℂ G {s : ℂ | σ₁ < s.re})
    (hH : DifferentiableOn ℂ H {s : ℂ | σ₁ < s.re}) (hH₀ : H (σ₀ : ℂ) = 0) :
    DifferentiableOn ℂ
        (Function.update (fun s ↦ G s * (H s / (s - (σ₀ : ℂ))))
          (σ₀ : ℂ) (G (σ₀ : ℂ) * deriv H (σ₀ : ℂ)))
        {s : ℂ | σ₁ < s.re} ∧
      ∀ s : ℂ, σ₁ < s.re → s ≠ (σ₀ : ℂ) →
        Function.update (fun s ↦ G s * (H s / (s - (σ₀ : ℂ))))
          (σ₀ : ℂ) (G (σ₀ : ℂ) * deriv H (σ₀ : ℂ)) s = (G s / (s - (σ₀ : ℂ))) * H s := by
  have heq :
      Function.update (fun s ↦ G s * (H s / (s - (σ₀ : ℂ))))
        (σ₀ : ℂ) (G (σ₀ : ℂ) * deriv H (σ₀ : ℂ)) =
      clearedSimplePole G H (σ₀ : ℂ) := by
    funext s
    rcases eq_or_ne s (σ₀ : ℂ) with rfl | hs
    · simp
    · rw [Function.update_of_ne hs, clearedSimplePole_of_ne G H hs]
  rw [heq]
  exact ⟨differentiableOn_clearedSimplePole_of_open (isOpen_re_gt σ₁) (ofReal_mem_re_gt hσ)
    hG hH hH₀, fun s _ hs ↦ clearedSimplePole_eq_div_mul G H hs⟩

/-- Away from `c`, when `G₁ s = (s - c) * P₁ s` and `G₂ s = (s - c) * P₂ s`, the cleared
double-pole product equals `P₁ s * P₂ s * H₁ s * H₂ s`. -/
theorem clearedDoublePole_eq_prod_of_poles {G₁ G₂ P₁ P₂ : ℂ → ℂ} (H₁ H₂ : ℂ → ℂ) {c s : ℂ}
    (hs : s ≠ c) (hG₁ : G₁ s = (s - c) * P₁ s) (hG₂ : G₂ s = (s - c) * P₂ s) :
    clearedDoublePole G₁ G₂ H₁ H₂ c s = P₁ s * P₂ s * H₁ s * H₂ s := by
  rw [clearedDoublePole_def, clearedSimplePole_eq_mul_of_residue H₁ hs hG₁,
    clearedSimplePole_eq_mul_of_residue H₂ hs hG₂]
  ring

/-- If `σ₁ < σ₀`, `G₁, G₂, H₁, H₂` are complex differentiable on `{s : ℂ | σ₁ < s.re}`, and both
`H₁ (σ₀ : ℂ) = 0` and `H₂ (σ₀ : ℂ) = 0`, then `clearedDoublePole G₁ G₂ H₁ H₂ (σ₀ : ℂ)` is complex
differentiable on `{s : ℂ | σ₁ < s.re}`. -/
theorem differentiableOn_clearedDoublePole_halfPlane {G₁ G₂ H₁ H₂ : ℂ → ℂ} {σ₁ σ₀ : ℝ}
    (hσ : σ₁ < σ₀)
    (hG₁ : DifferentiableOn ℂ G₁ {s : ℂ | σ₁ < s.re})
    (hG₂ : DifferentiableOn ℂ G₂ {s : ℂ | σ₁ < s.re})
    (hH₁ : DifferentiableOn ℂ H₁ {s : ℂ | σ₁ < s.re})
    (hH₂ : DifferentiableOn ℂ H₂ {s : ℂ | σ₁ < s.re})
    (hH₁₀ : H₁ (σ₀ : ℂ) = 0) (hH₂₀ : H₂ (σ₀ : ℂ) = 0) :
    DifferentiableOn ℂ (clearedDoublePole G₁ G₂ H₁ H₂ (σ₀ : ℂ)) {s : ℂ | σ₁ < s.re} :=
  (differentiableOn_clearedSimplePole_of_open (isOpen_re_gt σ₁) (ofReal_mem_re_gt hσ)
    hG₁ hH₁ hH₁₀).mul
    (differentiableOn_clearedSimplePole_of_open (isOpen_re_gt σ₁) (ofReal_mem_re_gt hσ)
      hG₂ hH₂ hH₂₀)

/-- **Double-pole cancellation by two vanishing factors (Rankin--Landau mechanism).** Let
`σ₁ < σ₀`, let `G₁, G₂, H₁, H₂` be complex differentiable on `{s : ℂ | σ₁ < s.re}` where
`G₁ s = (s - σ₀) * P₁ s` and `G₂ s = (s - σ₀) * P₂ s` for `s ≠ σ₀` in `{s : ℂ | σ₁ < s.re}`, and
suppose both `H₁ (σ₀ : ℂ) = 0` and `H₂ (σ₀ : ℂ) = 0`. Then there exists `F : ℂ → ℂ` complex
differentiable on `{s : ℂ | σ₁ < s.re}` agreeing with `P₁ s * P₂ s * H₁ s * H₂ s` at all `s ≠ σ₀`
with `σ₁ < s.re` (and hence at every `s` with `σ₀ < s.re`). -/
theorem exists_differentiableOn_doublePole_cancel {P₁ P₂ G₁ G₂ H₁ H₂ : ℂ → ℂ} {σ₁ σ₀ : ℝ}
    (hσ : σ₁ < σ₀)
    (hG₁ : DifferentiableOn ℂ G₁ {s : ℂ | σ₁ < s.re})
    (hG₂ : DifferentiableOn ℂ G₂ {s : ℂ | σ₁ < s.re})
    (hH₁ : DifferentiableOn ℂ H₁ {s : ℂ | σ₁ < s.re})
    (hH₂ : DifferentiableOn ℂ H₂ {s : ℂ | σ₁ < s.re})
    (hP₁ : ∀ s : ℂ, σ₁ < s.re → s ≠ (σ₀ : ℂ) → G₁ s = (s - (σ₀ : ℂ)) * P₁ s)
    (hP₂ : ∀ s : ℂ, σ₁ < s.re → s ≠ (σ₀ : ℂ) → G₂ s = (s - (σ₀ : ℂ)) * P₂ s)
    (hH₁₀ : H₁ (σ₀ : ℂ) = 0) (hH₂₀ : H₂ (σ₀ : ℂ) = 0) :
    ∃ F : ℂ → ℂ,
      DifferentiableOn ℂ F {s : ℂ | σ₁ < s.re} ∧
      (∀ s : ℂ, σ₁ < s.re → s ≠ (σ₀ : ℂ) → F s = P₁ s * P₂ s * H₁ s * H₂ s) ∧
      (∀ s : ℂ, σ₀ < s.re → F s = P₁ s * P₂ s * H₁ s * H₂ s) := by
  refine ⟨clearedDoublePole G₁ G₂ H₁ H₂ (σ₀ : ℂ),
    differentiableOn_clearedDoublePole_halfPlane hσ hG₁ hG₂ hH₁ hH₂ hH₁₀ hH₂₀,
    fun s hs hne ↦ clearedDoublePole_eq_prod_of_poles H₁ H₂ hne (hP₁ s hs hne) (hP₂ s hs hne),
    fun s hs ↦ ?_⟩
  have hne : s ≠ (σ₀ : ℂ) := fun heq ↦ by simp [heq] at hs
  exact clearedDoublePole_eq_prod_of_poles H₁ H₂ hne
    (hP₁ s (hσ.trans hs) hne) (hP₂ s (hσ.trans hs) hne)

/-- Shifted Schwarz reflection `s ↦ conj (L (conj s + I * t))`, transforming a holomorphic
continuation `L` of `L(s, f)` on a right half-plane into the holomorphic continuation of the
shifted contragredient series `L(s - it, f̄)`. -/
noncomputable def shiftedConj (L : ℂ → ℂ) (t : ℝ) (s : ℂ) : ℂ :=
  starRingEnd ℂ (L (starRingEnd ℂ s + I * (t : ℂ)))

/-- Defining formula for `shiftedConj`. -/
theorem shiftedConj_def (L : ℂ → ℂ) (t : ℝ) (s : ℂ) :
    shiftedConj L t s = starRingEnd ℂ (L (starRingEnd ℂ s + I * (t : ℂ))) :=
  rfl

/-- At any real point `σ₀ : ℝ`, `shiftedConj L t (σ₀ : ℂ)` is the complex conjugate of
`L (σ₀ + I * t)`. -/
@[simp]
theorem shiftedConj_ofReal (L : ℂ → ℂ) (t σ₀ : ℝ) :
    shiftedConj L t (σ₀ : ℂ) = starRingEnd ℂ (L ((σ₀ : ℂ) + I * (t : ℂ))) := by
  simp [shiftedConj]

/-- **Conjugate-pair vanishing.** If `H₂ (σ₀ : ℂ) = starRingEnd ℂ (H₁ (σ₀ : ℂ))`, then
`H₁ (σ₀ : ℂ) = 0` automatically forces `H₂ (σ₀ : ℂ) = 0`. -/
theorem eq_zero_of_eq_conj_of_eq_zero {H₁ H₂ : ℂ → ℂ} {σ₀ : ℝ}
    (hconj : H₂ (σ₀ : ℂ) = starRingEnd ℂ (H₁ (σ₀ : ℂ))) (h₁ : H₁ (σ₀ : ℂ) = 0) :
    H₂ (σ₀ : ℂ) = 0 := by
  simp [hconj, h₁]

/-- If `L` is complex differentiable on `{w : ℂ | σ₁ < w.re}`, then its shifted Schwarz reflection
`shiftedConj L t` is also complex differentiable on `{s : ℂ | σ₁ < s.re}`. -/
theorem differentiableOn_shiftedConj_halfPlane {L : ℂ → ℂ} {σ₁ : ℝ} (t : ℝ)
    (hL : DifferentiableOn ℂ L {w : ℂ | σ₁ < w.re}) :
    DifferentiableOn ℂ (shiftedConj L t) {s : ℂ | σ₁ < s.re} := by
  intro s hs
  set w₀ : ℂ := starRingEnd ℂ s + I * (t : ℂ)
  have hw₀ : w₀ ∈ {w : ℂ | σ₁ < w.re} := by
    simp only [Set.mem_ofPred_eq, w₀, add_re, conj_re, mul_re, I_re, zero_mul, I_im, ofReal_im,
      mul_zero, sub_self, add_zero]
    exact hs
  have hd : HasDerivAt L (deriv L w₀) w₀ :=
    (hL.differentiableAt ((isOpen_re_gt σ₁).mem_nhds hw₀)).hasDerivAt
  have hslope : Tendsto (fun u : ℂ ↦ u⁻¹ * (L (w₀ + u) - L w₀)) (𝓝[≠] 0) (𝓝 (deriv L w₀)) := by
    simpa [smul_eq_mul] using hasDerivAt_iff_tendsto_slope_zero.mp hd
  have hconj_nhds : Tendsto (fun h : ℂ ↦ starRingEnd ℂ h) (𝓝[≠] (0 : ℂ)) (𝓝[≠] (0 : ℂ)) := by
    refine tendsto_nhdsWithin_iff.mpr
      ⟨by simpa using (Complex.continuous_conj.tendsto (0 : ℂ)).mono_left nhdsWithin_le_nhds, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with h hh
    simpa using hh
  have hcomp := (Complex.continuous_conj.tendsto (deriv L w₀)).comp (hslope.comp hconj_nhds)
  have hderiv_conj : HasDerivAt (shiftedConj L t) (starRingEnd ℂ (deriv L w₀)) s := by
    refine hasDerivAt_iff_tendsto_slope_zero.mpr (hcomp.congr fun h ↦ ?_)
    change starRingEnd ℂ ((starRingEnd ℂ h)⁻¹ * (L (w₀ + starRingEnd ℂ h) - L w₀)) =
      h⁻¹ • (shiftedConj L t (s + h) - shiftedConj L t s)
    simp only [map_mul, map_inv₀, RingHomCompTriple.comp_apply, RingHom.id_apply, map_sub,
      smul_eq_mul, shiftedConj_def, map_add]
    have hw : starRingEnd ℂ s + starRingEnd ℂ h + I * (t : ℂ) = w₀ + starRingEnd ℂ h := by
      simp [w₀]
      ring
    rw [hw]
  exact hderiv_conj.differentiableAt.differentiableWithinAt

/-- For any arithmetic sequence `f : ℕ → ℂ`, `shiftedConj (LSeries f) t s` coincides everywhere
with the contragredient series `LSeries (star f) (s - I * t)`. -/
theorem shiftedConj_LSeries_eq (f : ℕ → ℂ) (t : ℝ) (s : ℂ) :
    shiftedConj (LSeries f) t s = LSeries (star f) (s - I * (t : ℂ)) := by
  have hw : starRingEnd ℂ (starRingEnd ℂ s + I * (t : ℂ)) = s - I * (t : ℂ) := by
    simp [sub_eq_add_neg]
  rw [← hw, TauCeti.LSeries.LSeries_star, Complex.star_def, shiftedConj_def]

end RemovableSingularity

/-! ### 2. Landau Pole-Zero Contradiction Engines -/

section LandauContradiction

/-- **Identity-theorem continuation bridge on open right half-planes.** If `F` is complex
differentiable on `{s : ℂ | σ₁ < s.re}` and agrees with `LSeries a` whenever `max σ₁ σ₀ < s.re`
and `abscissaOfAbsConv a < s.re`, then `F` agrees with `LSeries a` throughout
`{s : ℂ | σ₁ < s.re ∧ abscissaOfAbsConv a < s.re}`. -/
theorem eqOn_LSeries_of_differentiableOn_of_eq_right {a : ℕ → ℂ}
    {σ₁ σ₀ : ℝ} {F : ℂ → ℂ}
    (hF : DifferentiableOn ℂ F {s : ℂ | σ₁ < s.re})
    (hFeq : ∀ s : ℂ, max σ₁ σ₀ < s.re → LSeries.abscissaOfAbsConv a < s.re → F s = LSeries a s) :
    ∀ s : ℂ, σ₁ < s.re → LSeries.abscissaOfAbsConv a < s.re → F s = LSeries a s := by
  intro s hs₁ hs_abs
  obtain ⟨r, hr_abs, hr_s⟩ := EReal.exists_between_coe_real hs_abs
  have hr_s' : r < s.re := by exact_mod_cast hr_s
  set c : ℝ := max σ₁ r
  have hc_s : s ∈ {z : ℂ | c < z.re} := Set.mem_ofPred.mpr (max_lt hs₁ hr_s')
  have hW_F : AnalyticOnNhd ℂ F {z : ℂ | c < z.re} := by
    refine (hF.mono fun z hz ↦ ?_).analyticOnNhd (isOpen_re_gt c)
    exact Set.mem_ofPred.mpr ((le_max_left σ₁ r).trans_lt (Set.mem_ofPred.mp hz))
  have hW_L : AnalyticOnNhd ℂ (LSeries a) {z : ℂ | c < z.re} := by
    refine (LSeries_analyticOnNhd a).mono fun z hz ↦ ?_
    have hrz : r < z.re := (le_max_right σ₁ r).trans_lt (Set.mem_ofPred.mp hz)
    exact Set.mem_ofPred.mpr (hr_abs.trans (by exact_mod_cast hrz))
  set z₀ : ℂ := ((max c σ₀ + 1 : ℝ) : ℂ)
  have hz₀W : z₀ ∈ {z : ℂ | c < z.re} := by
    simp only [Set.mem_ofPred_eq, z₀, ofReal_re]
    linarith [le_max_left c σ₀]
  have hev : F =ᶠ[𝓝 z₀] LSeries a := by
    refine eventuallyEq_iff_exists_mem.mpr ⟨{z : ℂ | max c σ₀ < z.re}, ?_, ?_⟩
    · refine (isOpen_re_gt (max c σ₀)).mem_nhds ?_
      simp only [Set.mem_ofPred_eq, z₀, ofReal_re]
      linarith
    · intro z hz
      have hz' : max c σ₀ < z.re := Set.mem_ofPred.mp hz
      have hcz : c < z.re := (le_max_left c σ₀).trans_lt hz'
      have hσ₀z : σ₀ < z.re := (le_max_right c σ₀).trans_lt hz'
      have hσ₁z : σ₁ < z.re := (le_max_left σ₁ r).trans_lt hcz
      have hrz : r < z.re := (le_max_right σ₁ r).trans_lt hcz
      exact hFeq z (max_lt hσ₁z hσ₀z) (hr_abs.trans (by exact_mod_cast hrz))
  exact hW_F.eqOn_of_preconnected_of_eventuallyEq hW_L
    (convex_halfSpace_re_gt c).isPreconnected hz₀W hev hc_s

/-- Half-plane Landau abscissa bound from agreement far to the right: if `0 ≤ a`,
`abscissaOfAbsConv a ≠ ⊤`, `F` is holomorphic on `{s : ℂ | σ₁ < s.re}`, and `F` agrees with
`LSeries a` for `max σ₁ σ₀ < s.re` inside the convergence half-plane, then
`abscissaOfAbsConv a ≤ σ₁`. -/
theorem abscissaOfAbsConv_le_of_differentiableOn_of_eq_right {a : ℕ → ℂ} (ha : 0 ≤ a)
    (hfin : LSeries.abscissaOfAbsConv a ≠ ⊤) {σ₁ σ₀ : ℝ} {F : ℂ → ℂ}
    (hF : DifferentiableOn ℂ F {s : ℂ | σ₁ < s.re})
    (hFeq : ∀ s : ℂ, max σ₁ σ₀ < s.re → LSeries.abscissaOfAbsConv a < s.re → F s = LSeries a s) :
    LSeries.abscissaOfAbsConv a ≤ (σ₁ : EReal) :=
  TauCeti.LSeries.abscissaOfAbsConv_le_of_differentiableOn ha hfin hF
    (eqOn_LSeries_of_differentiableOn_of_eq_right hF hFeq)

/-- **Single-pole half-plane Landau nonvanishing theorem.** If a nonnegative Dirichlet series `a`
has `σ_min ≤ abscissaOfAbsConv a < ⊤` with `σ₁ < σ_min ≤ σ₀` and factors on `σ₀ < s.re` as
`P s * H s`, where `(s - σ₀) * P s` extends to `G` differentiable on `σ₁ < s.re` and `H` is
differentiable on `σ₁ < s.re`, then `H (σ₀ : ℂ) ≠ 0`. -/
theorem ne_zero_of_singlePole_cancel {a : ℕ → ℂ} {P G H : ℂ → ℂ} {σ₁ σ_min σ₀ : ℝ}
    (ha : 0 ≤ a) (hfin : LSeries.abscissaOfAbsConv a ≠ ⊤)
    (hmin : (σ_min : EReal) ≤ LSeries.abscissaOfAbsConv a)
    (hσ₁ : σ₁ < σ_min) (hσ₀ : σ_min ≤ σ₀)
    (hL : ∀ s : ℂ, σ₀ < s.re → LSeries a s = P s * H s)
    (hG : DifferentiableOn ℂ G {s : ℂ | σ₁ < s.re})
    (hP : ∀ s : ℂ, σ₁ < s.re → s ≠ (σ₀ : ℂ) → G s = (s - (σ₀ : ℂ)) * P s)
    (hH : DifferentiableOn ℂ H {s : ℂ | σ₁ < s.re}) :
    H (σ₀ : ℂ) ≠ 0 := by
  intro hH₀
  have hFdiff := differentiableOn_clearedSimplePole_of_open (isOpen_re_gt σ₁)
    (ofReal_mem_re_gt (hσ₁.trans_le hσ₀)) hG hH hH₀
  have hle : LSeries.abscissaOfAbsConv a ≤ (σ₁ : EReal) := by
    refine abscissaOfAbsConv_le_of_differentiableOn_of_eq_right ha hfin hFdiff (σ₀ := σ₀) ?_
    intro s hs _
    have hs₁ : σ₁ < s.re := (le_max_left σ₁ σ₀).trans_lt hs
    have hs₀ : σ₀ < s.re := (le_max_right σ₁ σ₀).trans_lt hs
    have hne : s ≠ (σ₀ : ℂ) := fun heq ↦ by simp [heq] at hs₀
    rw [clearedSimplePole_eq_mul_of_residue H hne (hP s hs₁ hne), hL s hs₀]
  have hcon : σ_min ≤ σ₁ := by exact_mod_cast hmin.trans hle
  linarith

/-- Convergence-domain form of the master half-plane double-pole cancellation theorem, requiring
`LSeries a s = P₁ s * P₂ s * H₁ s * H₂ s` only when both `σ₀ < s.re` and
`abscissaOfAbsConv a < s.re`. -/
theorem ne_zero_of_doublePole_cancel_on_conv {a : ℕ → ℂ} {P₁ P₂ G₁ G₂ H₁ H₂ : ℂ → ℂ}
    {σ₁ σ_min σ₀ : ℝ}
    (ha : 0 ≤ a) (hfin : LSeries.abscissaOfAbsConv a ≠ ⊤)
    (hmin : (σ_min : EReal) ≤ LSeries.abscissaOfAbsConv a)
    (hσ₁ : σ₁ < σ_min) (hσ₀ : σ_min ≤ σ₀)
    (hL : ∀ s : ℂ, σ₀ < s.re → LSeries.abscissaOfAbsConv a < s.re →
      LSeries a s = P₁ s * P₂ s * H₁ s * H₂ s)
    (hG₁ : DifferentiableOn ℂ G₁ {s : ℂ | σ₁ < s.re})
    (hG₂ : DifferentiableOn ℂ G₂ {s : ℂ | σ₁ < s.re})
    (hP₁ : ∀ s : ℂ, σ₁ < s.re → s ≠ (σ₀ : ℂ) → G₁ s = (s - (σ₀ : ℂ)) * P₁ s)
    (hP₂ : ∀ s : ℂ, σ₁ < s.re → s ≠ (σ₀ : ℂ) → G₂ s = (s - (σ₀ : ℂ)) * P₂ s)
    (hH₁ : DifferentiableOn ℂ H₁ {s : ℂ | σ₁ < s.re})
    (hH₂ : DifferentiableOn ℂ H₂ {s : ℂ | σ₁ < s.re})
    (himp : H₁ (σ₀ : ℂ) = 0 → H₂ (σ₀ : ℂ) = 0) :
    H₁ (σ₀ : ℂ) ≠ 0 := by
  intro hH₁₀
  obtain ⟨F, hFdiff, _, hFeq₀⟩ := exists_differentiableOn_doublePole_cancel
    (hσ₁.trans_le hσ₀) hG₁ hG₂ hH₁ hH₂ hP₁ hP₂ hH₁₀ (himp hH₁₀)
  have hle : LSeries.abscissaOfAbsConv a ≤ (σ₁ : EReal) := by
    refine abscissaOfAbsConv_le_of_differentiableOn_of_eq_right ha hfin hFdiff (σ₀ := σ₀) ?_
    intro s hs hs_abs
    have hs₀ : σ₀ < s.re := (le_max_right σ₁ σ₀).trans_lt hs
    rw [hFeq₀ s hs₀, hL s hs₀ hs_abs]
  have hcon : σ_min ≤ σ₁ := by exact_mod_cast hmin.trans hle
  linarith

/-- **Master Half-Plane Pole-Cancellation Nonvanishing Theorem.** Let `a : ℕ → ℂ` satisfy `0 ≤ a`,
`abscissaOfAbsConv a ≠ ⊤`, and `(σ_min : EReal) ≤ abscissaOfAbsConv a` with `σ₁ < σ_min` and
`σ_min ≤ σ₀`. Suppose on `{s : ℂ | σ₀ < s.re}` we have `LSeries a s = P₁ s * P₂ s * H₁ s * H₂ s`,
where `(s - σ₀) * P₁ s` and `(s - σ₀) * P₂ s` extend to `G₁, G₂` differentiable on
`{s : ℂ | σ₁ < s.re}`, `H₁, H₂` are differentiable on `{s : ℂ | σ₁ < s.re}`, and
`H₁ (σ₀ : ℂ) = 0 → H₂ (σ₀ : ℂ) = 0`. Then `H₁ (σ₀ : ℂ) ≠ 0`. -/
theorem ne_zero_of_doublePole_cancel {a : ℕ → ℂ} {P₁ P₂ G₁ G₂ H₁ H₂ : ℂ → ℂ}
    {σ₁ σ_min σ₀ : ℝ}
    (ha : 0 ≤ a) (hfin : LSeries.abscissaOfAbsConv a ≠ ⊤)
    (hmin : (σ_min : EReal) ≤ LSeries.abscissaOfAbsConv a)
    (hσ₁ : σ₁ < σ_min) (hσ₀ : σ_min ≤ σ₀)
    (hL : ∀ s : ℂ, σ₀ < s.re → LSeries a s = P₁ s * P₂ s * H₁ s * H₂ s)
    (hG₁ : DifferentiableOn ℂ G₁ {s : ℂ | σ₁ < s.re})
    (hG₂ : DifferentiableOn ℂ G₂ {s : ℂ | σ₁ < s.re})
    (hP₁ : ∀ s : ℂ, σ₁ < s.re → s ≠ (σ₀ : ℂ) → G₁ s = (s - (σ₀ : ℂ)) * P₁ s)
    (hP₂ : ∀ s : ℂ, σ₁ < s.re → s ≠ (σ₀ : ℂ) → G₂ s = (s - (σ₀ : ℂ)) * P₂ s)
    (hH₁ : DifferentiableOn ℂ H₁ {s : ℂ | σ₁ < s.re})
    (hH₂ : DifferentiableOn ℂ H₂ {s : ℂ | σ₁ < s.re})
    (himp : H₁ (σ₀ : ℂ) = 0 → H₂ (σ₀ : ℂ) = 0) :
    H₁ (σ₀ : ℂ) ≠ 0 :=
  ne_zero_of_doublePole_cancel_on_conv ha hfin hmin hσ₁ hσ₀
    (fun s hs _ ↦ hL s hs) hG₁ hG₂ hP₁ hP₂ hH₁ hH₂ himp

/-- Conjugate-pair specialization of `ne_zero_of_doublePole_cancel`: when
`H₂ (σ₀ : ℂ) = starRingEnd ℂ (H₁ (σ₀ : ℂ))`, conjugate symmetry discharges the vanishing
implication automatically and yields `H₁ (σ₀ : ℂ) ≠ 0`. -/
theorem ne_zero_of_doublePole_cancel_conj {a : ℕ → ℂ} {P₁ P₂ G₁ G₂ H₁ H₂ : ℂ → ℂ}
    {σ₁ σ_min σ₀ : ℝ}
    (ha : 0 ≤ a) (hfin : LSeries.abscissaOfAbsConv a ≠ ⊤)
    (hmin : (σ_min : EReal) ≤ LSeries.abscissaOfAbsConv a)
    (hσ₁ : σ₁ < σ_min) (hσ₀ : σ_min ≤ σ₀)
    (hL : ∀ s : ℂ, σ₀ < s.re → LSeries a s = P₁ s * P₂ s * H₁ s * H₂ s)
    (hG₁ : DifferentiableOn ℂ G₁ {s : ℂ | σ₁ < s.re})
    (hG₂ : DifferentiableOn ℂ G₂ {s : ℂ | σ₁ < s.re})
    (hP₁ : ∀ s : ℂ, σ₁ < s.re → s ≠ (σ₀ : ℂ) → G₁ s = (s - (σ₀ : ℂ)) * P₁ s)
    (hP₂ : ∀ s : ℂ, σ₁ < s.re → s ≠ (σ₀ : ℂ) → G₂ s = (s - (σ₀ : ℂ)) * P₂ s)
    (hH₁ : DifferentiableOn ℂ H₁ {s : ℂ | σ₁ < s.re})
    (hH₂ : DifferentiableOn ℂ H₂ {s : ℂ | σ₁ < s.re})
    (hconj : H₂ (σ₀ : ℂ) = starRingEnd ℂ (H₁ (σ₀ : ℂ))) :
    H₁ (σ₀ : ℂ) ≠ 0 :=
  ne_zero_of_doublePole_cancel ha hfin hmin hσ₁ hσ₀ hL hG₁ hG₂ hP₁ hP₂ hH₁ hH₂
    (eq_zero_of_eq_conj_of_eq_zero hconj)

/-- Shifted-Schwarz Rankin--Landau specialization: if `L` is complex differentiable on
`{w : ℂ | σ₁ < w.re}` and `LSeries a s = P₁ s * P₂ s * L (s + I * t) * shiftedConj L t s` on
`{s : ℂ | σ₀ < s.re}`, then `L (σ₀ + I * t) ≠ 0`. -/
theorem ne_zero_of_doublePole_cancel_shiftedConj {a : ℕ → ℂ} {P₁ P₂ G₁ G₂ L : ℂ → ℂ}
    {σ₁ σ_min σ₀ t : ℝ}
    (ha : 0 ≤ a) (hfin : LSeries.abscissaOfAbsConv a ≠ ⊤)
    (hmin : (σ_min : EReal) ≤ LSeries.abscissaOfAbsConv a)
    (hσ₁ : σ₁ < σ_min) (hσ₀ : σ_min ≤ σ₀)
    (hL_prod : ∀ s : ℂ, σ₀ < s.re →
      LSeries a s = P₁ s * P₂ s * L (s + I * (t : ℂ)) * shiftedConj L t s)
    (hG₁ : DifferentiableOn ℂ G₁ {s : ℂ | σ₁ < s.re})
    (hG₂ : DifferentiableOn ℂ G₂ {s : ℂ | σ₁ < s.re})
    (hP₁ : ∀ s : ℂ, σ₁ < s.re → s ≠ (σ₀ : ℂ) → G₁ s = (s - (σ₀ : ℂ)) * P₁ s)
    (hP₂ : ∀ s : ℂ, σ₁ < s.re → s ≠ (σ₀ : ℂ) → G₂ s = (s - (σ₀ : ℂ)) * P₂ s)
    (hL : DifferentiableOn ℂ L {w : ℂ | σ₁ < w.re}) :
    L ((σ₀ : ℂ) + I * (t : ℂ)) ≠ 0 := by
  have hshift : DifferentiableOn ℂ (fun s : ℂ ↦ L (s + I * (t : ℂ))) {s : ℂ | σ₁ < s.re} := by
    refine hL.comp (differentiableOn_id.add (differentiableOn_const (I * (t : ℂ)))) fun s hs ↦ ?_
    simp only [Set.mem_ofPred_eq, add_re, mul_re, I_re, zero_mul, I_im, ofReal_im, mul_zero,
      sub_self, add_zero]
    exact Set.mem_ofPred.mp hs
  exact ne_zero_of_doublePole_cancel_conj ha hfin hmin hσ₁ hσ₀ hL_prod hG₁ hG₂ hP₁ hP₂
    hshift (differentiableOn_shiftedConj_halfPlane t hL) (shiftedConj_ofReal L t σ₀)

/-- If `0 ≤ a`, `0 < a 1`, `abscissaOfAbsConv a < ⊤`, and an entire function `F` agrees with
`LSeries a` on `{s : ℂ | c < s.re}` for some real `c`, then `0 < F y` at every real `y : ℝ`. -/
theorem entire_pos_of_nonneg_of_eqOn_re_gt {a : ℕ → ℂ} (ha₀ : 0 ≤ a) (ha₁ : 0 < a 1)
    (hfin : LSeries.abscissaOfAbsConv a < ⊤) {F : ℂ → ℂ} (hF : Differentiable ℂ F) {c : ℝ}
    (hFeq : {s : ℂ | c < s.re}.EqOn F (LSeries a)) (y : ℝ) :
    0 < F y := by
  have hent := LSeries.HasEntireExtension.of_extension_of_eq_on_lt_re hfin hF (fun {s} hs ↦ hFeq hs)
  have hbot := TauCeti.LSeries.abscissaOfAbsConv_eq_bot_of_hasEntireExtension ha₀ hent
  exact LSeries.positive_of_differentiable_of_eqOn ha₀ ha₁ hF (hbot ▸ bot_le) hFeq y

/-- **Entire-Extension Trivial-Zero Nonvanishing Theorem.** Let `0 ≤ a`, `0 < a 1`, and
`abscissaOfAbsConv a < ⊤`. If `H₁ (σ₀ : ℂ) = 0` would imply that `LSeries a` agrees on some open
right half-plane `{s : ℂ | c < s.re}` with an entire function `F` vanishing at some real point
`y₀ : ℝ`, then `H₁ (σ₀ : ℂ) ≠ 0`. -/
theorem ne_zero_of_imp_entire_real_zero {a : ℕ → ℂ} (ha₀ : 0 ≤ a) (ha₁ : 0 < a 1)
    (hfin : LSeries.abscissaOfAbsConv a < ⊤) {H₁ : ℂ → ℂ} {σ₀ : ℝ}
    (himp : H₁ (σ₀ : ℂ) = 0 →
      ∃ F : ℂ → ℂ, Differentiable ℂ F ∧
        (∃ c : ℝ, {s : ℂ | c < s.re}.EqOn F (LSeries a)) ∧
        ∃ y₀ : ℝ, F y₀ = 0) :
    H₁ (σ₀ : ℂ) ≠ 0 := by
  intro h₀
  obtain ⟨F, hF, ⟨c, hFeq⟩, y₀, hy₀⟩ := himp h₀
  exact hy₀.not_gt (entire_pos_of_nonneg_of_eqOn_re_gt ha₀ ha₁ hfin hF hFeq y₀)

/-- **Global single-pole trivial-zero nonvanishing theorem.** If `0 ≤ a`, `0 < a 1`,
`abscissaOfAbsConv a < ⊤`, `LSeries a s = P s * H s` for `σ₀ < s.re`, `(s - σ₀) * P s` extends to
an entire function `G`, `H` is entire, and `P` vanishes at a real trivial zero `y₀ ≠ σ₀`, then
`H (σ₀ : ℂ) ≠ 0`. -/
theorem ne_zero_of_entire_singlePole_trivial_zero {a : ℕ → ℂ} (ha₀ : 0 ≤ a) (ha₁ : 0 < a 1)
    (hfin : LSeries.abscissaOfAbsConv a < ⊤) {P G H : ℂ → ℂ} {σ₀ y₀ : ℝ}
    (hL : ∀ s : ℂ, σ₀ < s.re → LSeries a s = P s * H s)
    (hG : Differentiable ℂ G)
    (hP : ∀ s : ℂ, s ≠ (σ₀ : ℂ) → G s = (s - (σ₀ : ℂ)) * P s)
    (hH : Differentiable ℂ H)
    (hy_ne : y₀ ≠ σ₀) (hy₀ : P (y₀ : ℂ) = 0) :
    H (σ₀ : ℂ) ≠ 0 := by
  refine ne_zero_of_imp_entire_real_zero ha₀ ha₁ hfin fun hH₀ ↦ ?_
  have hF_diff : Differentiable ℂ (clearedSimplePole G H (σ₀ : ℂ)) := by
    rw [← differentiableOn_univ]
    exact differentiableOn_clearedSimplePole_of_open isOpen_univ (mem_univ (σ₀ : ℂ))
      hG.differentiableOn hH.differentiableOn hH₀
  refine ⟨clearedSimplePole G H (σ₀ : ℂ), hF_diff, ⟨σ₀, ?_⟩, y₀, ?_⟩
  · intro s (hs : σ₀ < s.re)
    have hne : s ≠ (σ₀ : ℂ) := fun heq ↦ by simp [heq] at hs
    rw [clearedSimplePole_eq_mul_of_residue H hne (hP s hne), hL s hs]
  · have hne : (y₀ : ℂ) ≠ (σ₀ : ℂ) := Complex.ofReal_inj.not.mpr hy_ne
    rw [clearedSimplePole_eq_mul_of_residue H hne (hP (y₀ : ℂ) hne), hy₀, zero_mul]

/-- **Global double-pole trivial-zero nonvanishing theorem.** Two-pole global counterpart of
`ne_zero_of_entire_singlePole_trivial_zero` when `LSeries a s = P₁ s * P₂ s * H₁ s * H₂ s` on
`σ₀ < s.re` and `P₁` vanishes at a real trivial zero `y₀ ≠ σ₀`. -/
theorem ne_zero_of_entire_doublePole_trivial_zero {a : ℕ → ℂ} (ha₀ : 0 ≤ a) (ha₁ : 0 < a 1)
    (hfin : LSeries.abscissaOfAbsConv a < ⊤) {P₁ P₂ G₁ G₂ H₁ H₂ : ℂ → ℂ} {σ₀ y₀ : ℝ}
    (hL : ∀ s : ℂ, σ₀ < s.re → LSeries a s = P₁ s * P₂ s * H₁ s * H₂ s)
    (hG₁ : Differentiable ℂ G₁) (hG₂ : Differentiable ℂ G₂)
    (hP₁ : ∀ s : ℂ, s ≠ (σ₀ : ℂ) → G₁ s = (s - (σ₀ : ℂ)) * P₁ s)
    (hP₂ : ∀ s : ℂ, s ≠ (σ₀ : ℂ) → G₂ s = (s - (σ₀ : ℂ)) * P₂ s)
    (hH₁ : Differentiable ℂ H₁) (hH₂ : Differentiable ℂ H₂)
    (himp : H₁ (σ₀ : ℂ) = 0 → H₂ (σ₀ : ℂ) = 0)
    (hy_ne : y₀ ≠ σ₀) (hy₀ : P₁ (y₀ : ℂ) = 0) :
    H₁ (σ₀ : ℂ) ≠ 0 := by
  refine ne_zero_of_imp_entire_real_zero ha₀ ha₁ hfin fun hH₁₀ ↦ ?_
  have hF₁ : Differentiable ℂ (clearedSimplePole G₁ H₁ (σ₀ : ℂ)) := by
    rw [← differentiableOn_univ]
    exact differentiableOn_clearedSimplePole_of_open isOpen_univ (mem_univ (σ₀ : ℂ))
      hG₁.differentiableOn hH₁.differentiableOn hH₁₀
  have hF₂ : Differentiable ℂ (clearedSimplePole G₂ H₂ (σ₀ : ℂ)) := by
    rw [← differentiableOn_univ]
    exact differentiableOn_clearedSimplePole_of_open isOpen_univ (mem_univ (σ₀ : ℂ))
      hG₂.differentiableOn hH₂.differentiableOn (himp hH₁₀)
  refine ⟨clearedDoublePole G₁ G₂ H₁ H₂ (σ₀ : ℂ), hF₁.mul hF₂, ⟨σ₀, ?_⟩, y₀, ?_⟩
  · intro s (hs : σ₀ < s.re)
    have hne : s ≠ (σ₀ : ℂ) := fun heq ↦ by simp [heq] at hs
    rw [clearedDoublePole_eq_prod_of_poles H₁ H₂ hne (hP₁ s hne) (hP₂ s hne), hL s hs]
  · have hne : (y₀ : ℂ) ≠ (σ₀ : ℂ) := Complex.ofReal_inj.not.mpr hy_ne
    rw [clearedDoublePole_eq_prod_of_poles H₁ H₂ hne (hP₁ (y₀ : ℂ) hne) (hP₂ (y₀ : ℂ) hne),
      hy₀, zero_mul, zero_mul, zero_mul]

end LandauContradiction

/-! ### 3. Generalized Asymptotic Edge Blowup Nonvanishing Criteria -/

section AsymptoticEdgeBlowup

private lemma tendsto_ofReal_add_nhdsGT (σ₀ : ℝ) (c : ℂ) :
    Tendsto (fun σ : ℝ ↦ (σ : ℂ) + c) (𝓝[>] σ₀) (𝓝 ((σ₀ : ℂ) + c)) :=
  tendsto_nhdsWithin_of_tendsto_nhds <| by
    simpa using (continuous_ofReal.add_const c).tendsto σ₀

/-- A finite complex residue limit `(s - σ₀) * Z s → r₀` on `𝓝[≠] σ₀` implies the horizontal
one-sided bound `Z σ = O((σ - σ₀)⁻¹)` as `σ → σ₀⁺` through real values. -/
theorem isBigO_inv_sub_of_tendsto_sub_mul {Z : ℂ → ℂ} {σ₀ : ℝ} {r₀ : ℂ}
    (hlim : Tendsto (fun s : ℂ ↦ (s - (σ₀ : ℂ)) * Z s) (𝓝[≠] (σ₀ : ℂ)) (𝓝 r₀)) :
    (fun σ : ℝ ↦ Z σ) =O[𝓝[>] σ₀] fun σ : ℝ ↦ (σ - σ₀)⁻¹ := by
  have hmap : Tendsto (fun σ : ℝ ↦ (σ : ℂ)) (𝓝[>] σ₀) (𝓝[≠] (σ₀ : ℂ)) :=
    continuous_ofReal.continuousWithinAt.tendsto_nhdsWithin fun σ (hσ : σ₀ < σ) ↦
      Complex.ofReal_inj.not.mpr hσ.ne'
  obtain ⟨C, hC⟩ := isBigO_iff.mp ((hlim.comp hmap).isBigO_one ℝ)
  refine isBigO_iff.mpr ⟨C, ?_⟩
  filter_upwards [hC, self_mem_nhdsWithin] with σ hσ_bd (hσ : σ₀ < σ)
  have hpos : 0 < σ - σ₀ := sub_pos.mpr hσ
  have hnorm_sub : ‖(σ : ℂ) - (σ₀ : ℂ)‖ = σ - σ₀ := by
    rw [← ofReal_sub, Complex.norm_real, Real.norm_of_nonneg hpos.le]
  rw [Function.comp_apply, norm_mul, hnorm_sub, norm_one, mul_one] at hσ_bd
  rw [norm_inv, Real.norm_of_nonneg hpos.le]
  exact (le_mul_inv_iff₀' hpos).mpr hσ_bd

/-- If `F : ℂ → ℂ` is `ℝ`-differentiable at `σ₀ + I * t` and vanishes there, then along the
horizontal ray `σ → σ₀⁺` one has `F (σ + I * t) = O(σ - σ₀)`. -/
theorem isBigO_sub_of_differentiableAt_eq_zero {F : ℂ → ℂ} {σ₀ t : ℝ}
    (hF : DifferentiableAt ℝ F ((σ₀ : ℂ) + I * (t : ℂ)))
    (hz : F ((σ₀ : ℂ) + I * (t : ℂ)) = 0) :
    (fun σ : ℝ ↦ F ((σ : ℂ) + I * (t : ℂ))) =O[𝓝[>] σ₀] fun σ : ℝ ↦ σ - σ₀ := by
  have hcomp := hF.isBigO_sub.comp_tendsto (tendsto_ofReal_add_nhdsGT σ₀ (I * (t : ℂ)))
  simp only [Function.comp_def, hz, sub_zero, add_sub_add_right_eq_sub] at hcomp
  exact hcomp.trans (isBigO_of_le _ fun σ ↦ by simp [← ofReal_sub])

/-- **General weighted pole-zero dominance edge nonvanishing criterion.** Let `p₁ + p₂ < q`. If
`1 ≤ ‖Z σ ^ p₁ * R σ ^ p₂ * F (σ + I * t) ^ q * S (σ + 2 * I * t) ^ r‖` eventually as `σ → σ₀⁺`,
with `Z σ = O((σ - σ₀)⁻¹)`, `R σ = O((σ - σ₀)⁻¹)`, `F` `ℝ`-differentiable at `σ₀ + I * t`, and `S`
continuous at `σ₀ + 2 * I * t`, then `F (σ₀ + I * t) ≠ 0`. -/
theorem ne_zero_of_pole_zero_dominance {Z R F S : ℂ → ℂ} {σ₀ t : ℝ} {p₁ p₂ q r : ℕ}
    (hdom : p₁ + p₂ < q)
    (hbound : ∀ᶠ σ : ℝ in 𝓝[>] σ₀,
      1 ≤ ‖Z σ ^ p₁ * R σ ^ p₂ * F ((σ : ℂ) + I * (t : ℂ)) ^ q *
            S ((σ : ℂ) + 2 * I * (t : ℂ)) ^ r‖)
    (hZ : (fun σ : ℝ ↦ Z σ) =O[𝓝[>] σ₀] fun σ : ℝ ↦ (σ - σ₀)⁻¹)
    (hR : (fun σ : ℝ ↦ R σ) =O[𝓝[>] σ₀] fun σ : ℝ ↦ (σ - σ₀)⁻¹)
    (hF : DifferentiableAt ℝ F ((σ₀ : ℂ) + I * (t : ℂ)))
    (hS : ContinuousAt S ((σ₀ : ℂ) + 2 * I * (t : ℂ))) :
    F ((σ₀ : ℂ) + I * (t : ℂ)) ≠ 0 := by
  intro hz
  have hF_O := isBigO_sub_of_differentiableAt_eq_zero hF hz
  have hS_O : (fun σ : ℝ ↦ S ((σ : ℂ) + 2 * I * (t : ℂ))) =O[𝓝[>] σ₀] fun _ : ℝ ↦ (1 : ℝ) :=
    (hS.tendsto.comp (tendsto_ofReal_add_nhdsGT σ₀ (2 * I * (t : ℂ)))).isBigO_one ℝ
  have hS_pow :
      (fun σ : ℝ ↦ S ((σ : ℂ) + 2 * I * (t : ℂ)) ^ r) =O[𝓝[>] σ₀] fun _ : ℝ ↦ (1 : ℝ) := by
    simpa using hS_O.pow r
  set d : ℕ := q - (p₁ + p₂)
  have hd_ne : d ≠ 0 := (Nat.sub_pos_of_lt hdom).ne'
  have hsub_tendsto : Tendsto (fun σ : ℝ ↦ σ - σ₀) (𝓝[>] σ₀) (𝓝 0) :=
    tendsto_sub_nhds_zero_iff.mpr nhdsWithin_le_nhds
  have hpow_littleO : (fun σ : ℝ ↦ (σ - σ₀) ^ d) =o[𝓝[>] σ₀] fun _ : ℝ ↦ (1 : ℝ) := by
    refine (isLittleO_one_iff ℝ).mpr ?_
    simpa [zero_pow hd_ne] using hsub_tendsto.pow d
  have hprod_O := (((hZ.pow p₁).mul (hR.pow p₂)).mul (hF_O.pow q)).mul hS_pow
  have hprod_littleO :
      (fun σ : ℝ ↦ Z σ ^ p₁ * R σ ^ p₂ * F ((σ : ℂ) + I * (t : ℂ)) ^ q *
        S ((σ : ℂ) + 2 * I * (t : ℂ)) ^ r) =o[𝓝[>] σ₀] fun _ : ℝ ↦ (1 : ℝ) := by
    refine hprod_O.trans_isLittleO (hpow_littleO.congr' ?_ .rfl)
    filter_upwards [self_mem_nhdsWithin] with σ (hσ : σ₀ < σ)
    have hne : σ - σ₀ ≠ 0 := sub_ne_zero.mpr hσ.ne'
    have hq_eq : q = p₁ + p₂ + d := (Nat.add_sub_of_le hdom.le).symm
    rw [hq_eq, mul_one, pow_add, pow_add, inv_pow, inv_pow, ← mul_assoc]
    have hp₁_ne : (σ - σ₀) ^ p₁ ≠ 0 := pow_ne_zero p₁ hne
    have hp₂_ne : (σ - σ₀) ^ p₂ ≠ 0 := pow_ne_zero p₂ hne
    field_simp [hp₁_ne, hp₂_ne]
  exact isLittleO_irrefl (.of_forall fun _ ↦ one_ne_zero)
    ((IsBigO.of_bound' (by simpa using hbound)).trans_isLittleO hprod_littleO)

/-- **Shifted `3-4-1` edge nonvanishing criterion** at an arbitrary real abscissa `σ₀ : ℝ` and
ordinate `t : ℝ`. -/
theorem ne_zero_of_shifted_threeFourOne {Z F S : ℂ → ℂ} {σ₀ t : ℝ}
    (hbound : ∀ᶠ σ : ℝ in 𝓝[>] σ₀,
      1 ≤ ‖Z σ ^ 3 * F ((σ : ℂ) + I * (t : ℂ)) ^ 4 * S ((σ : ℂ) + 2 * I * (t : ℂ))‖)
    (hZ : (fun σ : ℝ ↦ Z σ) =O[𝓝[>] σ₀] fun σ : ℝ ↦ (σ - σ₀)⁻¹)
    (hF : DifferentiableAt ℝ F ((σ₀ : ℂ) + I * (t : ℂ)))
    (hS : ContinuousAt S ((σ₀ : ℂ) + 2 * I * (t : ℂ))) :
    F ((σ₀ : ℂ) + I * (t : ℂ)) ≠ 0 := by
  refine ne_zero_of_pole_zero_dominance (Z := Z) (R := Z) (F := F) (S := S)
    (p₁ := 3) (p₂ := 0) (q := 4) (r := 1) (by omega) ?_ hZ hZ hF hS
  filter_upwards [hbound] with σ hσ
  simpa using hσ

/-- **`2-4-1-2` Rankin Edge Nonvanishing Criterion.** If for `σ ∈ 𝓝[>] σ₀` one has
`1 ≤ ‖Z σ ^ 2 * F (σ + I * t) ^ 4 * R σ * X (σ + 2 * I * t) ^ 2‖`, where `Z σ = O((σ - σ₀)⁻¹)`,
`R σ = O((σ - σ₀)⁻¹)`, `F` is `ℝ`-differentiable at `σ₀ + I * t`, and `X` is continuous at
`σ₀ + 2 * I * t`, then `F (σ₀ + I * t) ≠ 0`. -/
theorem ne_zero_of_twoFourOneTwo {Z F R X : ℂ → ℂ} {σ₀ t : ℝ}
    (hbound : ∀ᶠ σ : ℝ in 𝓝[>] σ₀,
      1 ≤ ‖Z σ ^ 2 * F ((σ : ℂ) + I * (t : ℂ)) ^ 4 * R σ * X ((σ : ℂ) + 2 * I * (t : ℂ)) ^ 2‖)
    (hZ : (fun σ : ℝ ↦ Z σ) =O[𝓝[>] σ₀] fun σ : ℝ ↦ (σ - σ₀)⁻¹)
    (hR : (fun σ : ℝ ↦ R σ) =O[𝓝[>] σ₀] fun σ : ℝ ↦ (σ - σ₀)⁻¹)
    (hF : DifferentiableAt ℝ F ((σ₀ : ℂ) + I * (t : ℂ)))
    (hX : ContinuousAt X ((σ₀ : ℂ) + 2 * I * (t : ℂ))) :
    F ((σ₀ : ℂ) + I * (t : ℂ)) ≠ 0 := by
  refine ne_zero_of_pole_zero_dominance (Z := Z) (R := R) (F := F) (S := X)
    (p₁ := 2) (p₂ := 1) (q := 4) (r := 2) (by omega) ?_ hZ hR hF hX
  filter_upwards [hbound] with σ hσ
  have heq :
      Z σ ^ 2 * R σ ^ 1 * F ((σ : ℂ) + I * (t : ℂ)) ^ 4 * X ((σ : ℂ) + 2 * I * (t : ℂ)) ^ 2 =
      Z σ ^ 2 * F ((σ : ℂ) + I * (t : ℂ)) ^ 4 * R σ * X ((σ : ℂ) + 2 * I * (t : ℂ)) ^ 2 := by
    ring
  rwa [heq]

/-- **`1-2-4-1` Rankin--Iwaniec Edge Nonvanishing Criterion.** If for `σ ∈ 𝓝[>] σ₀` one has
`1 ≤ ‖Z σ * R σ ^ 2 * F (σ + I * t) ^ 4 * S (σ + 2 * I * t)‖`, where `Z σ = O((σ - σ₀)⁻¹)`,
`R σ = O((σ - σ₀)⁻¹)`, `F` is `ℝ`-differentiable at `σ₀ + I * t`, and `S` is continuous at
`σ₀ + 2 * I * t`, then `F (σ₀ + I * t) ≠ 0`. -/
theorem ne_zero_of_oneTwoFourOne {Z R F S : ℂ → ℂ} {σ₀ t : ℝ}
    (hbound : ∀ᶠ σ : ℝ in 𝓝[>] σ₀,
      1 ≤ ‖Z σ * R σ ^ 2 * F ((σ : ℂ) + I * (t : ℂ)) ^ 4 * S ((σ : ℂ) + 2 * I * (t : ℂ))‖)
    (hZ : (fun σ : ℝ ↦ Z σ) =O[𝓝[>] σ₀] fun σ : ℝ ↦ (σ - σ₀)⁻¹)
    (hR : (fun σ : ℝ ↦ R σ) =O[𝓝[>] σ₀] fun σ : ℝ ↦ (σ - σ₀)⁻¹)
    (hF : DifferentiableAt ℝ F ((σ₀ : ℂ) + I * (t : ℂ)))
    (hS : ContinuousAt S ((σ₀ : ℂ) + 2 * I * (t : ℂ))) :
    F ((σ₀ : ℂ) + I * (t : ℂ)) ≠ 0 := by
  refine ne_zero_of_pole_zero_dominance (Z := Z) (R := R) (F := F) (S := S)
    (p₁ := 1) (p₂ := 2) (q := 4) (r := 1) (by omega) ?_ hZ hR hF hS
  filter_upwards [hbound] with σ hσ
  simpa using hσ

/-- **`1-2-4-2` Rankin--Iwaniec Edge Nonvanishing Criterion** with a squared fourth factor
`S (σ + 2 * I * t) ^ 2`. -/
theorem ne_zero_of_oneTwoFourTwo {Z R F S : ℂ → ℂ} {σ₀ t : ℝ}
    (hbound : ∀ᶠ σ : ℝ in 𝓝[>] σ₀,
      1 ≤ ‖Z σ * R σ ^ 2 * F ((σ : ℂ) + I * (t : ℂ)) ^ 4 * S ((σ : ℂ) + 2 * I * (t : ℂ)) ^ 2‖)
    (hZ : (fun σ : ℝ ↦ Z σ) =O[𝓝[>] σ₀] fun σ : ℝ ↦ (σ - σ₀)⁻¹)
    (hR : (fun σ : ℝ ↦ R σ) =O[𝓝[>] σ₀] fun σ : ℝ ↦ (σ - σ₀)⁻¹)
    (hF : DifferentiableAt ℝ F ((σ₀ : ℂ) + I * (t : ℂ)))
    (hS : ContinuousAt S ((σ₀ : ℂ) + 2 * I * (t : ℂ))) :
    F ((σ₀ : ℂ) + I * (t : ℂ)) ≠ 0 := by
  refine ne_zero_of_pole_zero_dominance (Z := Z) (R := R) (F := F) (S := S)
    (p₁ := 1) (p₂ := 2) (q := 4) (r := 2) (by omega) ?_ hZ hR hF hS
  filter_upwards [hbound] with σ hσ
  simpa using hσ

end AsymptoticEdgeBlowup

/-! ### 4. Concrete Unconditional Witnesses & Sharpness Counterexamples -/

section WitnessesAndSharpness

/-- The nonnegative complex weights `![3, 4, 2]` underlying the `2-4-1-2` and `1-2-4-2`
Euler-product positivity inequalities (where `2 + 1 = 3` at frequency `0`). -/
noncomputable def twoFourOneTwoWeight : Fin 3 → ℂ := ![3, 4, 2]

/-- The frequencies `![0, 1, 2]` paired with `twoFourOneTwoWeight`. -/
def twoFourOneTwoFrequency : Fin 3 → ℕ := ![0, 1, 2]

/-- The `3-4-2` trigonometric polynomial `3 + 4 * z.re + 2 * (z ^ 2).re` evaluated on `ℂ`. -/
def twoFourOneTwoCombination (z : ℂ) : ℝ := 3 + 4 * z.re + 2 * (z ^ 2).re

/-- Defining formula for `twoFourOneTwoCombination`. -/
theorem twoFourOneTwoCombination_def (z : ℂ) :
    twoFourOneTwoCombination z = 3 + 4 * z.re + 2 * (z ^ 2).re :=
  rfl

@[simp]
theorem twoFourOneTwoWeight_zero : twoFourOneTwoWeight 0 = 3 := rfl

@[simp]
theorem twoFourOneTwoWeight_one : twoFourOneTwoWeight 1 = 4 := rfl

@[simp]
theorem twoFourOneTwoWeight_two : twoFourOneTwoWeight 2 = 2 := rfl

@[simp]
theorem twoFourOneTwoFrequency_zero : twoFourOneTwoFrequency 0 = 0 := rfl

@[simp]
theorem twoFourOneTwoFrequency_one : twoFourOneTwoFrequency 1 = 1 := rfl

@[simp]
theorem twoFourOneTwoFrequency_two : twoFourOneTwoFrequency 2 = 2 := rfl

/-- Evaluating `TauCeti.trigonometricCombination` on `twoFourOneTwoWeight` and
`twoFourOneTwoFrequency` gives `twoFourOneTwoCombination`. -/
@[simp]
theorem trigonometricCombination_twoFourOneTwo (z : ℂ) :
    TauCeti.trigonometricCombination Finset.univ twoFourOneTwoWeight twoFourOneTwoFrequency z =
      twoFourOneTwoCombination z := by
  simp [TauCeti.trigonometricCombination_def, twoFourOneTwoCombination_def, Fin.sum_univ_three]

/-- On the unit circle `‖z‖ = 1`, `3 + 4 * z.re + 2 * (z ^ 2).re = (2 * z.re + 1) ^ 2`. -/
theorem twoFourOneTwoCombination_eq_sq {z : ℂ} (hz : ‖z‖ = 1) :
    twoFourOneTwoCombination z = (2 * z.re + 1) ^ 2 := by
  rw [twoFourOneTwoCombination_def, pow_two, mul_re, ← sq, ← sq,
    ← Complex.sq_norm_sub_sq_re, hz]
  ring

/-- The `(3, 4, 2)` trigonometric combination is nonnegative on the unit circle. -/
theorem isNonnegativeTrigonometricCombination_twoFourOneTwo :
    TauCeti.IsNonnegativeTrigonometricCombination Finset.univ twoFourOneTwoWeight
      twoFourOneTwoFrequency := by
  intro z hz
  rw [trigonometricCombination_twoFourOneTwo, twoFourOneTwoCombination_eq_sq hz]
  positivity

/-- `twoFourOneTwoCombination z ≥ 0` holds on the entire closed unit disk `‖z‖ ≤ 1`. -/
theorem twoFourOneTwoCombination_nonneg {z : ℂ} (hz : ‖z‖ ≤ 1) :
    0 ≤ twoFourOneTwoCombination z := by
  rw [← trigonometricCombination_twoFourOneTwo]
  exact TauCeti.trigonometricCombination_nonneg_of_boundary
    isNonnegativeTrigonometricCombination_twoFourOneTwo hz

/-- Logarithmic Euler-factor inequality for the `(3, 4, 2)` weights in the open unit disk. -/
theorem twoFourOneTwo_re_neg_log_one_sub_nonneg {a : ℝ} (ha₀ : 0 ≤ a) (ha₁ : a < 1)
    {z : ℂ} (hz : ‖z‖ ≤ 1) :
    0 ≤ 3 * (-log (1 - a)).re + 4 * (-log (1 - a * z)).re +
      2 * (-log (1 - a * z ^ 2)).re := by
  have h := TauCeti.sum_re_neg_log_one_sub_nonneg
    isNonnegativeTrigonometricCombination_twoFourOneTwo ha₀ ha₁ hz
  simp [Fin.sum_univ_three] at h ⊢
  linarith

private lemma local_euler_twoFourOneTwo_nonneg {N : ℕ} (χ : DirichletCharacter ℂ N)
    {n : ℕ} (hn : 2 ≤ n) {σ : ℝ} (hσ : 1 < σ) (t : ℝ) :
    0 ≤ 3 * (-log (1 - (1 : DirichletCharacter ℂ N) n * (n : ℂ) ^ (-(σ : ℂ)))).re +
          4 * (-log (1 - χ n * (n : ℂ) ^ (-((σ : ℂ) + I * (t : ℂ))))).re +
          2 * (-log (1 - (χ n ^ 2) * (n : ℂ) ^ (-((σ : ℂ) + 2 * I * (t : ℂ))))).re := by
  by_cases hn' : IsUnit (n : ZMod N)
  · have ha₁ : (n : ℝ) ^ (-σ) < 1 := by
      rw [Real.rpow_neg (Nat.cast_nonneg n), inv_lt_one_iff₀]
      exact .inr <| Real.one_lt_rpow (mod_cast one_lt_two.trans_le hn) (zero_lt_one.trans hσ)
    have hz : ‖χ n * (n : ℂ) ^ (-(I * (t : ℂ)))‖ ≤ 1 := by
      have hn_pos : (0 : ℝ) < (n : ℝ) := by
        have : 0 < n := by omega
        positivity
      rw [norm_mul, ← ofReal_natCast, norm_cpow_eq_rpow_re_of_pos hn_pos]
      simp only [neg_re, mul_re, I_re, zero_mul, I_im, ofReal_im, mul_zero, sub_self, neg_zero,
        Real.rpow_zero, mul_one]
      exact χ.norm_le_one n
    rw [MulChar.one_apply hn', one_mul]
    have hbase := twoFourOneTwo_re_neg_log_one_sub_nonneg (a := (n : ℝ) ^ (-σ))
      (by positivity) ha₁ hz
    have hn_ne : (n : ℂ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
    have h0 : (((n : ℝ) ^ (-σ) : ℝ) : ℂ) = (n : ℂ) ^ (-(σ : ℂ)) := by
      rw [ofReal_cpow n.cast_nonneg (-σ), ofReal_natCast, ofReal_neg]
    have h1 : (((n : ℝ) ^ (-σ) : ℝ) : ℂ) * (χ n * (n : ℂ) ^ (-(I * (t : ℂ)))) =
        χ n * (n : ℂ) ^ (-((σ : ℂ) + I * (t : ℂ))) := by
      rw [neg_add, cpow_add _ _ hn_ne, ← h0]
      ring
    have h2 : (((n : ℝ) ^ (-σ) : ℝ) : ℂ) * (χ n * (n : ℂ) ^ (-(I * (t : ℂ)))) ^ 2 =
        χ n ^ 2 * (n : ℂ) ^ (-((σ : ℂ) + 2 * I * (t : ℂ))) := by
      have h2t : -(2 * I * (t : ℂ)) = (2 : ℕ) * -(I * (t : ℂ)) := by
        push_cast
        ring
      rw [neg_add, cpow_add _ _ hn_ne, ← h0, h2t, cpow_nat_mul, mul_pow]
      ring
    rw [← h0, ← h1, ← h2]
    exact hbase
  · simp only [MulChar.map_nonunit _ hn', zero_mul, sub_zero, log_one, neg_zero, zero_re,
      mul_zero, add_zero, sq, le_refl]

/-- **Unconditional `2-4-1-2` Euler-product lower bound for Dirichlet `L`-functions.** For every
modulus `N ≥ 1`, every `χ : DirichletCharacter ℂ N`, every real `σ > 1`, and every `t : ℝ`, one
has `1 ≤ ‖L(σ, χ₀)^2 * L(σ + it, χ)^4 * L(σ, χ₀) * L(σ + 2it, χ^2)^2‖`. -/
theorem norm_LFunction_twoFourOneTwo_ge_one {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N)
    {σ : ℝ} (hσ : 1 < σ) (t : ℝ) :
    1 ≤ ‖DirichletCharacter.LFunctionTrivChar N σ ^ 2 *
          χ.LFunction ((σ : ℂ) + I * (t : ℂ)) ^ 4 *
          DirichletCharacter.LFunctionTrivChar N σ *
          (χ ^ 2).LFunction ((σ : ℂ) + 2 * I * (t : ℂ)) ^ 2‖ := by
  have hre₀ : 1 < (σ : ℂ).re := by simpa using hσ
  have hre₁ : 1 < ((σ : ℂ) + I * (t : ℂ)).re := by simpa using hσ
  have hre₂ : 1 < ((σ : ℂ) + 2 * I * (t : ℂ)).re := by simpa using hσ
  rw [DirichletCharacter.LFunctionTrivChar,
    DirichletCharacter.LFunction_eq_LSeries (1 : DirichletCharacter ℂ N) hre₀,
    χ.LFunction_eq_LSeries hre₁, (χ ^ 2).LFunction_eq_LSeries hre₂]
  have hpow_eq :
      LSeries ((1 : DirichletCharacter ℂ N) ·) σ ^ 2 *
        LSeries (χ ·) ((σ : ℂ) + I * (t : ℂ)) ^ 4 *
        LSeries ((1 : DirichletCharacter ℂ N) ·) σ *
        LSeries ((χ ^ 2) ·) ((σ : ℂ) + 2 * I * (t : ℂ)) ^ 2 =
      LSeries ((1 : DirichletCharacter ℂ N) ·) σ ^ 3 *
        LSeries (χ ·) ((σ : ℂ) + I * (t : ℂ)) ^ 4 *
        LSeries ((χ ^ 2) ·) ((σ : ℂ) + 2 * I * (t : ℂ)) ^ 2 := by
    ring
  rw [hpow_eq,
    ← DirichletCharacter.LSeries_eulerProduct_exp_log (1 : DirichletCharacter ℂ N) hre₀,
    ← DirichletCharacter.LSeries_eulerProduct_exp_log χ hre₁,
    ← DirichletCharacter.LSeries_eulerProduct_exp_log (χ ^ 2) hre₂]
  simp only [← exp_nat_mul, Nat.cast_ofNat, ← exp_add, norm_exp, add_re, mul_re,
    re_ofNat, im_ofNat, zero_mul, sub_zero, Real.one_le_exp_iff]
  have H₀ := DirichletCharacter.summable_neg_log_one_sub_mul_prime_cpow
    (1 : DirichletCharacter ℂ N) hre₀
  have H₁ := DirichletCharacter.summable_neg_log_one_sub_mul_prime_cpow χ hre₁
  have H₂ := DirichletCharacter.summable_neg_log_one_sub_mul_prime_cpow (χ ^ 2) hre₂
  have hsum₀ := (hasSum_re H₀.hasSum).summable.mul_left 3
  have hsum₁ := (hasSum_re H₁.hasSum).summable.mul_left 4
  have hsum₂ := (hasSum_re H₂.hasSum).summable.mul_left 2
  rw [re_tsum H₀, re_tsum H₁, re_tsum H₂, ← tsum_mul_left, ← tsum_mul_left, ← tsum_mul_left,
    ← hsum₀.tsum_add hsum₁, ← (hsum₀.add hsum₁).tsum_add hsum₂]
  refine tsum_nonneg fun p : Nat.Primes ↦ ?_
  simpa only [χ.pow_apply' two_ne_zero] using local_euler_twoFourOneTwo_nonneg χ p.prop.two_le hσ t

private lemma one_add_I_mul_ne_one {t : ℝ} (ht : t ≠ 0) :
    (1 : ℂ) + I * (t : ℂ) ≠ 1 := by
  intro h
  exact ht (by simpa using congrArg Complex.im h)

/-- **Unconditional witness (`2-4-1-2` Rankin engine on `riemannZeta`).** For every nonzero real
ordinate `t ≠ 0`, `riemannZeta (1 + I * t) ≠ 0`, proved directly by instantiating
`ne_zero_of_twoFourOneTwo` with `Z = F = R = X = riemannZeta` at `σ₀ = 1`. -/
theorem riemannZeta_one_add_I_mul_ne_zero_via_twoFourOneTwo {t : ℝ} (ht : t ≠ 0) :
    riemannZeta ((1 : ℂ) + I * (t : ℂ)) ≠ 0 := by
  have hZ : (fun σ : ℝ ↦ riemannZeta σ) =O[𝓝[>] (1 : ℝ)] fun σ : ℝ ↦ (σ - 1)⁻¹ :=
    isBigO_inv_sub_of_tendsto_sub_mul (σ₀ := 1) (by simpa using riemannZeta_residue_one)
  have hF : DifferentiableAt ℝ riemannZeta (((1 : ℝ) : ℂ) + I * (t : ℂ)) := by
    simpa using (differentiableAt_riemannZeta (one_add_I_mul_ne_one ht)).restrictScalars ℝ
  have hX : ContinuousAt riemannZeta (((1 : ℝ) : ℂ) + 2 * I * (t : ℂ)) := by
    have hne2 : ((1 : ℝ) : ℂ) + 2 * I * (t : ℂ) ≠ 1 := by
      have heq : ((1 : ℝ) : ℂ) + 2 * I * (t : ℂ) = 1 + I * ((2 * t : ℝ) : ℂ) := by
        push_cast
        ring
      rw [heq]
      exact one_add_I_mul_ne_one (mul_ne_zero two_ne_zero ht)
    exact (differentiableAt_riemannZeta hne2).continuousAt
  have hbd : ∀ᶠ σ : ℝ in 𝓝[>] (1 : ℝ),
      1 ≤ ‖riemannZeta σ ^ 2 * riemannZeta ((σ : ℂ) + I * (t : ℂ)) ^ 4 *
            riemannZeta σ * riemannZeta ((σ : ℂ) + 2 * I * (t : ℂ)) ^ 2‖ := by
    filter_upwards [self_mem_nhdsWithin] with σ (hσ : 1 < σ)
    have h1 := norm_LFunction_twoFourOneTwo_ge_one (1 : DirichletCharacter ℂ 1) hσ t
    simpa [DirichletCharacter.LFunctionTrivChar, DirichletCharacter.LFunction_modOne_eq] using h1
  simpa using ne_zero_of_twoFourOneTwo hbd hZ hZ hF hX

/-- **Unconditional witness (shifted `3-4-1` engine on `riemannZeta`).** Direct instantiation of
`ne_zero_of_shifted_threeFourOne` on `riemannZeta` for `t ≠ 0`. -/
theorem riemannZeta_one_add_I_mul_ne_zero_via_threeFourOne {t : ℝ} (ht : t ≠ 0) :
    riemannZeta ((1 : ℂ) + I * (t : ℂ)) ≠ 0 := by
  have hZ : (fun σ : ℝ ↦ riemannZeta σ) =O[𝓝[>] (1 : ℝ)] fun σ : ℝ ↦ (σ - 1)⁻¹ :=
    isBigO_inv_sub_of_tendsto_sub_mul (σ₀ := 1) (by simpa using riemannZeta_residue_one)
  have hF : DifferentiableAt ℝ riemannZeta (((1 : ℝ) : ℂ) + I * (t : ℂ)) := by
    simpa using (differentiableAt_riemannZeta (one_add_I_mul_ne_one ht)).restrictScalars ℝ
  have hS : ContinuousAt riemannZeta (((1 : ℝ) : ℂ) + 2 * I * (t : ℂ)) := by
    have hne2 : ((1 : ℝ) : ℂ) + 2 * I * (t : ℂ) ≠ 1 := by
      have heq : ((1 : ℝ) : ℂ) + 2 * I * (t : ℂ) = 1 + I * ((2 * t : ℝ) : ℂ) := by
        push_cast
        ring
      rw [heq]
      exact one_add_I_mul_ne_one (mul_ne_zero two_ne_zero ht)
    exact (differentiableAt_riemannZeta hne2).continuousAt
  have hbd : ∀ᶠ σ : ℝ in 𝓝[>] (1 : ℝ),
      1 ≤ ‖riemannZeta σ ^ 3 * riemannZeta ((σ : ℂ) + I * (t : ℂ)) ^ 4 *
            riemannZeta ((σ : ℂ) + 2 * I * (t : ℂ))‖ := by
    filter_upwards [self_mem_nhdsWithin] with σ (hσ : 1 < σ)
    have h1 := DirichletCharacter.norm_LFunction_product_ge_one
      (1 : DirichletCharacter ℂ 1) (sub_pos.mpr hσ) t
    have hσ_eq : (1 : ℂ) + ((σ - 1 : ℝ) : ℂ) = (σ : ℂ) := by
      push_cast
      ring
    simpa [DirichletCharacter.LFunctionTrivChar, DirichletCharacter.LFunction_modOne_eq,
      hσ_eq] using h1
  simpa using ne_zero_of_shifted_threeFourOne hbd hZ hF hS

private lemma one_le_zetaMul_prime_pow_even {N : ℕ} {χ : DirichletCharacter ℂ N}
    (hχ : χ.IsQuadratic) {p : ℕ} (hp : p.Prime) (e : ℕ) :
    (1 : ℂ) ≤ χ.zetaMul (p ^ (2 * e)) := by
  rcases eq_or_ne e 0 with rfl | _
  · simp [χ.isMultiplicative_zetaMul.map_one]
  · by_cases hneg : χ p = -1
    · rw [DirichletCharacter.zetaMul_prime_pow_of_eq_neg_one hp hneg (2 * e)]
      have hev : _root_.Even (2 * e) := ⟨e, two_mul e⟩
      simp [hev]
    · rw [DirichletCharacter.zetaMul, ArithmeticFunction.coe_zeta_mul_apply,
        Nat.sum_divisors_prime_pow hp]
      have hterm_nonneg : ∀ i ∈ Finset.range (2 * e + 1),
          (0 : ℂ) ≤ toArithmeticFunction (χ ·) (p ^ i) := by
        intro i _
        rw [DirichletCharacter.toArithmeticFunction_apply_pow χ hp.ne_zero i]
        rcases hχ p with h0 | h1 | hm1
        · simp [h0, pow_nonneg]
        · simp [h1]
        · exact absurd hm1 hneg
      have hmem : 0 ∈ Finset.range (2 * e + 1) := Finset.mem_range.mpr (Nat.succ_pos _)
      have h0_eq : toArithmeticFunction (χ ·) (p ^ 0) = 1 := by
        rw [DirichletCharacter.toArithmeticFunction_apply_pow χ hp.ne_zero 0, pow_zero]
      exact h0_eq ▸ Finset.single_le_sum hterm_nonneg hmem

private lemma one_le_prod_complex {ι : Type*} (s : Finset ι) (f : ι → ℂ)
    (hf : ∀ i ∈ s, (1 : ℂ) ≤ f i) :
    (1 : ℂ) ≤ ∏ i ∈ s, f i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    have hfa : (1 : ℂ) ≤ f a := hf a (Finset.mem_insert_self a s)
    have hps : (1 : ℂ) ≤ ∏ i ∈ s, f i := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have hsub : (0 : ℂ) ≤ (f a - 1) * ((∏ i ∈ s, f i) - 1) + (f a - 1) + ((∏ i ∈ s, f i) - 1) :=
      add_nonneg (add_nonneg (mul_nonneg (sub_nonneg.mpr hfa) (sub_nonneg.mpr hps))
        (sub_nonneg.mpr hfa)) (sub_nonneg.mpr hps)
    have hid :
        (f a - 1) * ((∏ i ∈ s, f i) - 1) + (f a - 1) + ((∏ i ∈ s, f i) - 1) =
          f a * (∏ i ∈ s, f i) - 1 := by
      ring
    rw [hid] at hsub
    exact sub_nonneg.mp hsub

private lemma twist_zetaMul_prime_pow_nonneg_self {N : ℕ} {χ : DirichletCharacter ℂ N}
    (hχ : χ.IsQuadratic) {p : ℕ} (hp : p.Prime) (k : ℕ) :
    (0 : ℂ) ≤ (toArithmeticFunction (χ ·)).pmul χ.zetaMul (p ^ k) := by
  rw [ArithmeticFunction.pmul_apply]
  by_cases hneg : χ p = -1
  · rw [DirichletCharacter.zetaMul_prime_pow_of_eq_neg_one hp hneg k]
    split_ifs with hk
    · rw [mul_one, DirichletCharacter.toArithmeticFunction_apply_pow χ hp.ne_zero k,
        hneg, hk.neg_one_pow]
      exact zero_le_one
    · simp
  · have hχp : 0 ≤ χ p := by
      rcases hχ p with h0 | h1 | hm1
      · simp [h0]
      · simp [h1]
      · exact absurd hm1 hneg
    rw [DirichletCharacter.toArithmeticFunction_apply_pow χ hp.ne_zero k]
    exact mul_nonneg (pow_nonneg hχp k)
      (DirichletCharacter.zetaMul_nonneg (MulChar.isQuadratic_iff_sq_eq_one.mp hχ) (p ^ k))

private lemma one_le_zetaMulPairCoeffs_prime_pow_even {N : ℕ} {χ : DirichletCharacter ℂ N}
    (hχ : χ.IsQuadratic) {p : ℕ} (hp : p.Prime) (e : ℕ) :
    (1 : ℂ) ≤ χ.zetaMulPairCoeffs χ (p ^ (2 * e)) := by
  rw [DirichletCharacter.zetaMulPairCoeffs_prime_pow χ χ hp (2 * e)]
  have hmem : 2 * e ∈ Finset.range (2 * e + 1) := Finset.mem_range.mpr (Nat.lt_succ_self (2 * e))
  have hnonneg : ∀ i ∈ Finset.range (2 * e + 1),
      (0 : ℂ) ≤ χ.zetaMul (p ^ i) *
        (toArithmeticFunction (χ ·)).pmul χ.zetaMul (p ^ (2 * e - i)) :=
    fun i _ ↦ mul_nonneg
      (DirichletCharacter.zetaMul_nonneg (MulChar.isQuadratic_iff_sq_eq_one.mp hχ) (p ^ i))
      (twist_zetaMul_prime_pow_nonneg_self hχ hp (2 * e - i))
  have htop :
      (1 : ℂ) ≤ χ.zetaMul (p ^ (2 * e)) *
        (toArithmeticFunction (χ ·)).pmul χ.zetaMul (p ^ (2 * e - 2 * e)) := by
    have h0 : (toArithmeticFunction (χ ·)).pmul χ.zetaMul (p ^ 0) = 1 := by
      rw [pow_zero, ArithmeticFunction.pmul_apply, χ.isMultiplicative_zetaMul.map_one]
      have hp0 := DirichletCharacter.toArithmeticFunction_apply_pow χ hp.ne_zero 0
      rw [pow_zero, pow_zero] at hp0
      rw [hp0, mul_one]
    rw [Nat.sub_self, h0, mul_one]
    exact one_le_zetaMul_prime_pow_even hχ hp e
  exact htop.trans (Finset.single_le_sum hnonneg hmem)

private lemma one_le_zetaMulPairCoeffs_sq {N : ℕ} {χ : DirichletCharacter ℂ N}
    (hχ : χ.IsQuadratic) {n : ℕ} (hn : n ≠ 0) :
    (1 : ℂ) ≤ χ.zetaMulPairCoeffs χ (n ^ 2) := by
  classical
  rw [(χ.isMultiplicative_zetaMulPairCoeffs χ).multiplicative_factorization _ (pow_ne_zero 2 hn)]
  refine one_le_prod_complex _ _ fun p hp ↦ ?_
  dsimp only
  rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]
  exact one_le_zetaMulPairCoeffs_prime_pow_even hχ
    (Nat.prime_of_mem_primeFactors hp) (n.factorization p)

/-- For every quadratic Dirichlet character `χ`, the four-factor coefficient sequence
`χ.zetaMulPairCoeffs χ` satisfies `1 ≤ a (n ^ 2)` for all `n ≥ 1`, forcing harmonic divergence at
`s = 1 / 2` and hence `(1 / 2 : EReal) ≤ abscissaOfAbsConv (χ.zetaMulPairCoeffs χ)`. -/
theorem abscissaOfAbsConv_zetaMulPairCoeffs_ge_half {N : ℕ} {χ : DirichletCharacter ℂ N}
    (hχ : χ.IsQuadratic) :
    ((1 / 2 : ℝ) : EReal) ≤ LSeries.abscissaOfAbsConv (χ.zetaMulPairCoeffs χ) := by
  by_contra hlt
  have hsum : LSeriesSummable (χ.zetaMulPairCoeffs χ) ((1 / 2 : ℝ) : ℂ) :=
    LSeriesSummable_of_abscissaOfAbsConv_lt_re (by simpa using not_le.mp hlt)
  have hsq_inj : Function.Injective (fun n : ℕ ↦ n ^ 2) :=
    fun _ _ hab ↦ Nat.pow_left_injective (by omega : 2 ≠ 0) hab
  have hsub_sum := hsum.norm.comp_injective hsq_inj
  have hharm : Summable (fun n : ℕ ↦ (1 : ℝ) / (n : ℝ)) := by
    refine Summable.of_nonneg_of_le (fun n ↦ by positivity) (fun n ↦ ?_) hsub_sum
    rcases eq_or_ne n 0 with rfl | hn
    · simp
    · have hn2 : n ^ 2 ≠ 0 := pow_ne_zero 2 hn
      have ha_ge : (1 : ℝ) ≤ ‖χ.zetaMulPairCoeffs χ (n ^ 2)‖ := by
        have hre := (Complex.le_def.mp (one_le_zetaMulPairCoeffs_sq hχ hn)).1
        simp only [one_re] at hre
        exact hre.trans (Complex.re_le_norm _)
      have hden : ((n ^ 2 : ℕ) : ℝ) ^ (1 / 2 : ℝ) = (n : ℝ) := by
        rw [Nat.cast_pow, ← Real.rpow_natCast (n : ℝ) 2, ← Real.rpow_mul (Nat.cast_nonneg n)]
        norm_num
      rw [Function.comp_apply, LSeries.norm_term_eq, ite_eq_right hn2, ofReal_re, hden]
      exact div_le_div_of_nonneg_right ha_ge (Nat.cast_nonneg n)
  exact Real.not_summable_one_div_natCast hharm

/-- **Landau's 1905 proof of `L(1, χ) ≠ 0` for nontrivial quadratic characters via half-plane
double-pole cancellation.** Instantiates `ne_zero_of_doublePole_cancel` directly on
`χ.zetaMulPairCoeffs χ` with `σ₁ = 0 < σ_min = 1 / 2 ≤ σ₀ = 1`, requiring neither functional
equations nor trivial zeros. -/
theorem quadratic_LFunction_one_ne_zero_via_doublePole {N : ℕ} [NeZero N]
    {χ : DirichletCharacter ℂ N} (hχ : χ ^ 2 = 1) (hχ₁ : χ ≠ 1) :
    χ.LFunction 1 ≠ 0 := by
  have hquad : χ.IsQuadratic := MulChar.isQuadratic_iff_sq_eq_one.mpr hχ
  have ha₀ : 0 ≤ (χ.zetaMulPairCoeffs χ ·) :=
    DirichletCharacter.zetaMulPairCoeffs_nonneg hquad hquad
  have hfin : LSeries.abscissaOfAbsConv (χ.zetaMulPairCoeffs χ) ≠ ⊤ := by
    have hle1 : LSeries.abscissaOfAbsConv (χ.zetaMulPairCoeffs χ) ≤ (1 : EReal) := by
      refine LSeries.abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable fun y hy ↦ ?_
      have hy' : 1 < (y : ℂ).re := by simpa using hy
      exact (DirichletCharacter.LSeriesHasSum_zetaMulPairCoeffs χ χ hy').LSeriesSummable
    exact (hle1.trans_lt (EReal.coe_lt_top 1)).ne
  have hχ_mul : χ.mul χ = 1 := by
    rw [DirichletCharacter.mul, ← map_mul, ← sq, hχ, map_one]
  have : NeZero (Nat.lcm N N) := by
    rw [Nat.lcm_self]
    infer_instance
  refine ne_zero_of_doublePole_cancel
    (a := χ.zetaMulPairCoeffs χ)
    (P₁ := riemannZeta)
    (P₂ := DirichletCharacter.LFunctionTrivChar (Nat.lcm N N))
    (G₁ := residueExtension riemannZeta 1 1)
    (G₂ := residueExtension (DirichletCharacter.LFunctionTrivChar (Nat.lcm N N)) 1
      (∏ p ∈ (Nat.lcm N N).primeFactors, (1 - (p : ℂ)⁻¹)))
    (H₁ := χ.LFunction) (H₂ := χ.LFunction)
    (σ₁ := 0) (σ_min := 1 / 2) (σ₀ := 1)
    ha₀ hfin (abscissaOfAbsConv_zetaMulPairCoeffs_ge_half hquad)
    (by norm_num) (by norm_num) ?_
    differentiable_residueExtension_riemannZeta.differentiableOn
    (differentiable_residueExtension_LFunctionTrivChar (Nat.lcm N N)).differentiableOn
    (fun s _ hne ↦ residueExtension_of_ne riemannZeta (by simpa using hne))
    (fun s _ hne ↦ residueExtension_of_ne _ (by simpa using hne))
    (DirichletCharacter.differentiable_LFunction hχ₁).differentiableOn
    (DirichletCharacter.differentiable_LFunction hχ₁).differentiableOn
    id
  intro s (hs : (1 : ℝ) < s.re)
  rw [(DirichletCharacter.LSeriesHasSum_zetaMulPairCoeffs χ χ hs).LSeries_eq, hχ_mul,
    DirichletCharacter.LFunctionTrivChar]
  ring

/-- **Global trivial-zero proof of `L(1, χ) ≠ 0` for nontrivial quadratic characters.**
Instantiates `ne_zero_of_entire_singlePole_trivial_zero` on `χ.zetaMul` via
`riemannZeta (-2) = 0`. -/
theorem quadratic_LFunction_one_ne_zero_via_trivialZero {N : ℕ} [NeZero N]
    {χ : DirichletCharacter ℂ N} (hχ : χ ^ 2 = 1) (hχ₁ : χ ≠ 1) :
    χ.LFunction 1 ≠ 0 := by
  have ha₀ : 0 ≤ (χ.zetaMul ·) := DirichletCharacter.zetaMul_nonneg hχ
  have ha₁ : 0 < χ.zetaMul 1 := χ.isMultiplicative_zetaMul.map_one ▸ zero_lt_one
  have hfin : LSeries.abscissaOfAbsConv χ.zetaMul < ⊤ :=
    (LSeries.abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable
      fun _ hs ↦ χ.LSeriesSummable_zetaMul hs).trans_lt (EReal.coe_lt_top 1)
  have hzeta_neg_two : riemannZeta ((-2 : ℝ) : ℂ) = 0 := by
    simpa using riemannZeta_neg_two_mul_nat_add_one 0
  simpa using ne_zero_of_entire_singlePole_trivial_zero ha₀ ha₁ hfin
    (P := riemannZeta) (G := residueExtension riemannZeta 1 1) (H := χ.LFunction)
    (σ₀ := 1) (y₀ := -2)
    (fun s hs ↦ DirichletCharacter.LSeries_zetaMul χ hs)
    differentiable_residueExtension_riemannZeta
    (fun s hne ↦ residueExtension_of_ne riemannZeta (by simpa using hne))
    (DirichletCharacter.differentiable_LFunction hχ₁)
    (by norm_num) hzeta_neg_two

/-- Concrete infinite family of unconditional witnesses: for every odd prime `p`, the complex
Legendre character modulo `p` satisfies `χ ≠ 1`, `χ ^ 2 = 1`, and `χ.LFunction 1 ≠ 0`. -/
theorem exists_nontrivial_quadratic_char_odd_prime {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) :
    ∃ χ : DirichletCharacter ℂ p, χ ≠ 1 ∧ χ ^ 2 = 1 ∧ χ.LFunction 1 ≠ 0 := by
  let χ : DirichletCharacter ℂ p := (quadraticChar (ZMod p)).ringHomComp (Int.castRingHom ℂ)
  have hχ_ne : χ ≠ 1 := DirichletCharacter.quadraticChar_ringHomComp_ne_one (by simp) hp2
  have hχ_sq : χ ^ 2 = 1 :=
    MulChar.isQuadratic_iff_sq_eq_one.mp
      ((quadraticChar_isQuadratic (ZMod p)).comp (Int.castRingHom ℂ))
  exact ⟨χ, hχ_ne, hχ_sq, quadratic_LFunction_one_ne_zero_via_doublePole hχ_sq hχ_ne⟩

/-- Explicit unconditional witness at prime modulus `p = 3`: there exists a nontrivial quadratic
Dirichlet character modulo `3` whose `L`-function is nonzero at `s = 1`. -/
theorem exists_nontrivial_quadratic_char_mod_three :
    ∃ χ : DirichletCharacter ℂ 3, χ ≠ 1 ∧ χ ^ 2 = 1 ∧ χ.LFunction 1 ≠ 0 :=
  exists_nontrivial_quadratic_char_odd_prime (by decide : (3 : ℕ) ≠ 2)

/-- **Sharpness Counterexample I (Equal Pole and Zero Multiplicity `q = 3` in `2-4-1-2`).** When
the fourth-power exponent `4` in `ne_zero_of_twoFourOneTwo` is lowered to `3` (matching the total
pole order `2 + 1 = 3` of `Z^2 * R`), the concrete functions `Z(s) = (s - 1)⁻¹`,
`R(s) = (s - 1)⁻¹`, `F(s) = s - 1`, and `X(s) = 1` satisfy all asymptotic, regularity, and
`1 ≤ ‖...‖` hypotheses at `σ₀ = 1, t = 0`, yet `F (1 + I * 0) = 0`. -/
theorem sharpness_equal_pole_zero_twoFourOneTwo :
    let Z : ℂ → ℂ := fun s ↦ (s - 1)⁻¹
    let R : ℂ → ℂ := fun s ↦ (s - 1)⁻¹
    let F : ℂ → ℂ := fun s ↦ s - 1
    let X : ℂ → ℂ := fun _ ↦ 1
    (∀ᶠ σ : ℝ in 𝓝[>] (1 : ℝ),
      1 ≤ ‖Z σ ^ 2 * F ((σ : ℂ) + I * (0 : ℂ)) ^ 3 * R σ * X ((σ : ℂ) + 2 * I * (0 : ℂ)) ^ 2‖) ∧
    ((fun σ : ℝ ↦ Z σ) =O[𝓝[>] (1 : ℝ)] fun σ : ℝ ↦ (σ - 1)⁻¹) ∧
    ((fun σ : ℝ ↦ R σ) =O[𝓝[>] (1 : ℝ)] fun σ : ℝ ↦ (σ - 1)⁻¹) ∧
    DifferentiableAt ℝ F (((1 : ℝ) : ℂ) + I * (0 : ℂ)) ∧
    ContinuousAt X (((1 : ℝ) : ℂ) + 2 * I * (0 : ℂ)) ∧
    F (((1 : ℝ) : ℂ) + I * (0 : ℂ)) = 0 := by
  dsimp only
  have hZ : (fun σ : ℝ ↦ ((σ : ℂ) - 1)⁻¹) =O[𝓝[>] (1 : ℝ)] fun σ : ℝ ↦ (σ - 1)⁻¹ := by
    refine isBigO_of_le _ fun σ ↦ ?_
    rw [← ofReal_one, ← ofReal_sub, norm_inv, Complex.norm_real, norm_inv]
  refine ⟨?_, hZ, hZ, ?_, continuousAt_const, by simp⟩
  · filter_upwards [self_mem_nhdsWithin] with σ (hσ : 1 < σ)
    have hne : (σ : ℂ) - 1 ≠ 0 := sub_ne_zero.mpr (Complex.ofReal_inj.not.mpr hσ.ne')
    have hprod :
        ((σ : ℂ) - 1)⁻¹ ^ 2 * ((σ : ℂ) + I * 0 - 1) ^ 3 * ((σ : ℂ) - 1)⁻¹ * (1 : ℂ) ^ 2 = 1 := by
      simp only [mul_zero, add_zero, one_pow, mul_one]
      field_simp [hne]
    rw [hprod, norm_one]
  · exact ((differentiableAt_id (𝕜 := ℂ)).sub (differentiableAt_const (1 : ℂ))).restrictScalars ℝ

/-- Variant of Sharpness Counterexample I with a single-pole factor `Z(s) = (s - 1)⁻¹` and a
double-pole factor `R₂(s) = ((s - 1) ^ 2)⁻¹` (`1 + 2 = 3` poles vs `F(s) = s - 1` to power `3`):
the product has norm identically `1 ≥ 1` on `σ > 1`, yet `F 1 = 0`. -/
theorem sharpness_equal_pole_zero_doublePole_factor :
    let Z : ℂ → ℂ := fun s ↦ (s - 1)⁻¹
    let R₂ : ℂ → ℂ := fun s ↦ ((s - 1) ^ 2)⁻¹
    let F : ℂ → ℂ := fun s ↦ s - 1
    (∀ σ : ℝ, 1 < σ → 1 ≤ ‖Z σ * R₂ σ * F σ ^ 3‖) ∧ F 1 = 0 := by
  dsimp only
  refine ⟨fun σ hσ ↦ ?_, sub_self 1⟩
  have hne : (σ : ℂ) - 1 ≠ 0 := sub_ne_zero.mpr (Complex.ofReal_inj.not.mpr hσ.ne')
  have hprod : ((σ : ℂ) - 1)⁻¹ * (((σ : ℂ) - 1) ^ 2)⁻¹ * ((σ : ℂ) - 1) ^ 3 = 1 := by
    field_simp [hne]
  rw [hprod, norm_one]

/-- Alternating Dirichlet eta coefficients `(-1) ^ (n + 1)`, exhibiting genuine pole cancellation
at `s = 1` once nonnegativity `0 ≤ a` is omitted. -/
def altZetaCoeffs (n : ℕ) : ℂ := (-1 : ℂ) ^ (n + 1)

/-- Defining formula for `altZetaCoeffs`. -/
theorem altZetaCoeffs_def (n : ℕ) : altZetaCoeffs n = (-1 : ℂ) ^ (n + 1) := rfl

@[simp]
theorem altZetaCoeffs_one : altZetaCoeffs 1 = 1 := by
  norm_num [altZetaCoeffs]

@[simp]
theorem altZetaCoeffs_two : altZetaCoeffs 2 = -1 := by
  norm_num [altZetaCoeffs]

/-- The alternating sequence `altZetaCoeffs` is not nonnegative (`altZetaCoeffs 2 = -1`). -/
theorem not_nonneg_altZetaCoeffs : ¬ (0 ≤ altZetaCoeffs) := by
  intro h
  have h2 : 0 ≤ (altZetaCoeffs 2).re := (Complex.le_def.mp (h 2)).1
  norm_num [altZetaCoeffs] at h2

/-- Despite sign changes, `altZetaCoeffs` has modulus `1` everywhere and therefore abscissa of
absolute convergence equal to `1`. -/
theorem abscissaOfAbsConv_altZetaCoeffs :
    LSeries.abscissaOfAbsConv altZetaCoeffs = 1 := by
  have hiff (x : ℝ) : LSeriesSummable altZetaCoeffs x ↔ LSeriesSummable 1 x := by
    simp [altZetaCoeffs, LSeriesSummable, ← summable_norm_iff (E := ℂ), LSeries.norm_term_eq]
  rw [← LSeries.abscissaOfAbsConv_one]
  exact congrArg sInf (congrArg _ (Set.ext hiff))

/-- **Sharpness Counterexample II (Pole Cancellation Without `0 ≤ a`).** For `altZetaCoeffs`,
`abscissaOfAbsConv altZetaCoeffs = 1` and on `{s : ℂ | 1 < s.re}` one has
`LSeries altZetaCoeffs s = riemannZeta s * (1 - 2 ^ (1 - s))`, where `(s - 1) * riemannZeta s`
extends to an entire function and `H(s) = 1 - 2 ^ (1 - s)` is entire, yet `H 1 = 0` cancels the
simple pole of `riemannZeta` at `s = 1` to yield an entire continuation evaluating to `Real.log 2`
at `s = 1` (and hence `LSeries.HasEntireExtension altZetaCoeffs` despite `σ_a = 1`). -/
theorem sharpness_sign_changing_pole_cancel :
    let G : ℂ → ℂ := residueExtension riemannZeta 1 1
    let H : ℂ → ℂ := fun s ↦ 1 - (2 : ℂ) ^ (1 - s)
    LSeries.abscissaOfAbsConv altZetaCoeffs = 1 ∧
    (∀ s : ℂ, 1 < s.re → LSeries altZetaCoeffs s = riemannZeta s * H s) ∧
    Differentiable ℂ G ∧
    Differentiable ℂ H ∧
    H 1 = 0 ∧
    clearedSimplePole G H 1 1 = (Real.log 2 : ℂ) ∧
    LSeries.HasEntireExtension altZetaCoeffs := by
  dsimp only
  set G : ℂ → ℂ := residueExtension riemannZeta 1 1
  set H : ℂ → ℂ := fun s : ℂ ↦ 1 - (2 : ℂ) ^ (1 - s)
  have hH_diff : Differentiable ℂ H := fun _ ↦
    (differentiableAt_const (1 : ℂ)).sub
      ((differentiableAt_const (1 : ℂ) |>.sub differentiableAt_id).const_cpow (.inl two_ne_zero))
  have hH₁ : H 1 = 0 := by simp [H]
  have hH_deriv : deriv H 1 = (Real.log 2 : ℂ) := by
    have hd_sub : HasDerivAt (𝕜 := ℂ) (fun s : ℂ ↦ (1 : ℂ) - s) (-1) 1 := by
      simpa using (hasDerivAt_id (1 : ℂ)).const_sub (1 : ℂ)
    have hd_cpow :
        HasDerivAt (𝕜 := ℂ) (fun s : ℂ ↦ (2 : ℂ) ^ ((1 : ℂ) - s))
          ((2 : ℂ) ^ ((1 : ℂ) - 1) * Complex.log 2 * (-1)) 1 :=
      hd_sub.const_cpow (.inl two_ne_zero)
    have hd_H : HasDerivAt (𝕜 := ℂ) H (-((2 : ℂ) ^ ((1 : ℂ) - 1) * Complex.log 2 * (-1))) 1 :=
      hd_cpow.const_sub (1 : ℂ)
    rw [hd_H.deriv]
    have hlog : Complex.log (2 : ℂ) = (Real.log 2 : ℂ) := by
      simp
    rw [sub_self, cpow_zero, hlog]
    ring
  have hF_diff : Differentiable ℂ (clearedSimplePole G H 1) := by
    rw [← differentiableOn_univ]
    exact differentiableOn_clearedSimplePole_of_open isOpen_univ (mem_univ (1 : ℂ))
      differentiable_residueExtension_riemannZeta.differentiableOn hH_diff.differentiableOn hH₁
  have hL_eq : ∀ s : ℂ, 1 < s.re → LSeries altZetaCoeffs s = riemannZeta s * H s := by
    intro s hs
    have h := TauCeti.LSeries_neg_one_pow_add_one_eq_mul_riemannZeta hs
    have ha_def : altZetaCoeffs = fun n : ℕ ↦ (-1 : ℂ) ^ (n + 1) := rfl
    rw [ha_def, h]
    ring
  have hF_eq : ∀ {s : ℂ}, (1 : ℝ) < s.re → clearedSimplePole G H 1 s = LSeries altZetaCoeffs s := by
    intro s hs
    have hne : s ≠ (1 : ℂ) := fun heq ↦ by simp [heq] at hs
    rw [clearedSimplePole_eq_mul_of_residue H hne (residueExtension_of_ne riemannZeta hne),
      hL_eq s hs]
  have hfin : LSeries.abscissaOfAbsConv altZetaCoeffs < ⊤ := by
    rw [abscissaOfAbsConv_altZetaCoeffs]
    exact EReal.coe_lt_top 1
  exact ⟨abscissaOfAbsConv_altZetaCoeffs, hL_eq, differentiable_residueExtension_riemannZeta,
    hH_diff, hH₁, by simp [G, hH_deriv],
    LSeries.HasEntireExtension.of_extension_of_eq_on_lt_re hfin hF_diff hF_eq⟩

end WitnessesAndSharpness

end ModularSymbols.LandauDirichlet.PoleCancel
