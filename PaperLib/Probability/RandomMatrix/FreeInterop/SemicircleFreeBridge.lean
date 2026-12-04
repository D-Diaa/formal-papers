module

public import PaperLib.Probability.FreeProbability.CumulantInterop.TransformFockBridge
public import PaperLib.Probability.FiniteFreeProbability.Basic
public import PaperLib.Probability.FiniteFreeProbability.Cumulants
public import PaperLib.Probability.FiniteFreeProbability.RootDistribution
public import PaperLib.Probability.RandomMatrix.SemicircleLaw
public import PaperLib.Probability.RandomMatrix.CircularUnitary.Basic

import PaperLib.Probability.RandomMatrix.CircularUnitary.DiaconisShahshahani
import TauCeti.Probability.Distributions.Semicircle.ResolventTransform
import TauCeti.RingTheory.PowerSeries.Substitution

/-!
# Random-Matrix Semicircle, Finite-Free Cumulant Convergence, and CUE–Haar Unitary Bridges

This module connects analytic random-matrix limiting laws (`RandomMatrix.SemicircleLaw`,
`RandomMatrix.CircularUnitary`), Arizmendi–Perales finite-free polynomial cumulants
(`FiniteFreeProbability.Cumulants`), and operator-algebraic free probability (`TauCeti` noncrossing
cumulants, free central limit theorem, Fock creation–annihilation models, and `IsHaarUnitary`).

## Main declarations

* `Probability.RandomMatrix.FreeInterop.semicircleExpectation`,
  `Probability.RandomMatrix.FreeInterop.isSemicircular_semicircleExpectation_X`,
  `Probability.RandomMatrix.FreeInterop.apply_aeval_eq_integral_semicircleReal`,
  `Probability.RandomMatrix.FreeInterop.wignerSemicircle_catalan_freeCLT_bridge`:
  polynomial expectation functional of `semicircleReal 0 v`, identification of `X` as semicircular
  of variance `v`, equality of polynomial moments across algebraic semicircular realizations, Fock
  field operators, Catalan numbers, free-CLT normalized sums, and Wigner random matrices.
* `Probability.RandomMatrix.FreeInterop.resolventTransform_semicircleReal_ne_zero`,
  `Probability.RandomMatrix.FreeInterop.semicircle_stieltjes_quadratic_identity`,
  `Probability.RandomMatrix.FreeInterop.wigner_expected_stieltjes_quadratic_tendsto_zero`:
  nonvanishing and quadratic self-consistency equations `v m(z)^2 + z m(z) + 1 = 0`,
  `v G(z)^2 - z G(z) + 1 = 0`, and Voiculescu's analytic `K`-transform relation
  `G(z)⁻¹ + v G(z) = z` for the semicircle Stieltjes and Cauchy transforms, together with Wigner
  expected Stieltjes residual convergence.
* `Probability.RandomMatrix.FreeInterop.finiteFreeCumulant_tendsto_freeCumulant`,
  `Probability.RandomMatrix.FreeInterop.rootMoment_tendsto_of_finiteFreeCumulant_tendsto`,
  `Probability.RandomMatrix.FreeInterop.tendsto_finiteFreeCumulant_iff_tendsto_rootMoment`,
  `Probability.RandomMatrix.FreeInterop.scaledHermiteReal`,
  `Probability.RandomMatrix.FreeInterop.finiteFreeCumulant_scaledHermiteReal_tendsto`,
  `Probability.RandomMatrix.FreeInterop.rootMoment_scaledHermiteReal_tendsto_catalan`:
  Arizmendi–Perales `d → ∞` equivalence between root-moment convergence and convergence of
  `Polynomial.finiteFreeCumulant` to `TauCeti.freeCumulant` via the finite-free Schwinger–Dyson
  power-series recurrence, instantiated on `1 / √d`-dilated Hermite polynomials.
* `Probability.RandomMatrix.FreeInterop.cueNormalizedStarMoment`,
  `Probability.RandomMatrix.FreeInterop.integral_haarProb_cueNormalizedStarMoment`,
  `Probability.RandomMatrix.FreeInterop.integral_haarProb_norm_cueNormalizedStarMoment_sub_sq`,
  `Probability.RandomMatrix.FreeInterop.cueMoments_tendsto_haarUnitary_moments`:
  normalized `⋆`-word traces on the Circular Unitary Ensemble `U(N)`, exact finite-`N` Haar
  expectations, Diaconis–Shahshahani `O(N⁻²)` variance identity, and `N → ∞` expected and
  mean-square convergence to `ProbabilityTheory.IsHaarUnitary` `⋆`-moments.

## Source correspondence

* Companion TeX (`\label{sec:rmt-semicircle-finite-free-bridge}`):
  * `\label{def:rmt-semicircle-expectation}`:
    `semicircleExpectation`, `isSemicircular_semicircleExpectation_X`.
  * `\label{thm:rmt-wigner-catalan-free-clt}`:
    `apply_aeval_eq_integral_semicircleReal`, `wignerSemicircle_catalan_freeCLT_bridge`.
  * `\label{thm:rmt-semicircle-stieltjes-quadratic}`:
    `resolventTransform_semicircleReal_ne_zero`, `semicircle_stieltjes_quadratic_identity`,
    `wigner_expected_stieltjes_quadratic_tendsto_zero`.
  * `\label{thm:rmt-arizmendi-perales-cumulant-limit}`:
    `finiteFreeCumulant_tendsto_freeCumulant`,
    `rootMoment_tendsto_of_finiteFreeCumulant_tendsto`,
    `tendsto_finiteFreeCumulant_iff_tendsto_rootMoment`, `scaledHermiteReal`,
    `finiteFreeCumulant_scaledHermiteReal_eq_semicircle`,
    `finiteFreeCumulant_scaledHermiteReal_tendsto`,
    `rootMoment_scaledHermiteReal_tendsto_catalan`.
  * `\label{thm:rmt-cue-haar-unitary-moments}`:
    `cueNormalizedStarMoment`, `integral_haarProb_cueNormalizedStarMoment`,
    `integral_haarProb_norm_cueNormalizedStarMoment_sub_sq`,
    `cueMoments_tendsto_haarUnitary_moments`.
-/

public section

noncomputable section

open Filter Finset Function MeasureTheory ProbabilityTheory Matrix PowerSeries TauCeti
open Probability.FreeProbability.CumulantInterop
open scoped ComplexConjugate ENNReal NNReal Topology

namespace Probability.RandomMatrix.FreeInterop

/-! ### 1. Wigner Semicircle Law, Catalan Moments, and `TauCeti` Free-CLT Bridge -/

section SemicircleAndFreeCLT

private lemma integrable_eval_semicircleReal (a : ℝ) (v : ℝ≥0) (p : Polynomial ℝ) :
    Integrable (fun x : ℝ ↦ p.eval x) (TauCeti.Probability.semicircleReal a v) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [show (fun x : ℝ ↦ (p + q).eval x) = (fun x ↦ p.eval x) + (fun x ↦ q.eval x) by
      ext x; simp]
    exact hp.add hq
  | monomial n c =>
    simpa only [Polynomial.eval_monomial] using
      (TauCeti.Probability.integrable_pow_semicircleReal a v n).const_mul c

/-- The `ℝ`-linear expectation functional `p ↦ ∫ x, p(x) d(semicircleReal 0 v)(x)` on
`Polynomial ℝ` induced by the centered Wigner semicircle probability measure of variance `v`. -/
def semicircleExpectation (v : ℝ≥0) : Polynomial ℝ →ₗ[ℝ] ℝ where
  toFun p := ∫ x, p.eval x ∂(TauCeti.Probability.semicircleReal 0 v)
  map_add' p q := by
    simp_rw [Polynomial.eval_add]
    exact integral_add (integrable_eval_semicircleReal 0 v p)
      (integrable_eval_semicircleReal 0 v q)
  map_smul' c p := by
    simp_rw [Polynomial.eval_smul, smul_eq_mul, RingHom.id_apply]
    exact integral_const_mul c _

/-- Definitional evaluation of `semicircleExpectation`. -/
@[simp]
theorem semicircleExpectation_apply (v : ℝ≥0) (p : Polynomial ℝ) :
    semicircleExpectation v p = ∫ x, p.eval x ∂(TauCeti.Probability.semicircleReal 0 v) := by
  rw [semicircleExpectation]
  rfl

/-- Normalization of `semicircleExpectation` on `1`. -/
theorem semicircleExpectation_one (v : ℝ≥0) : semicircleExpectation v 1 = 1 := by
  simp [semicircleExpectation_apply]

/-- Evaluation of `semicircleExpectation` on coordinate powers `X ^ n`. -/
theorem semicircleExpectation_X_pow (v : ℝ≥0) (n : ℕ) :
    semicircleExpectation v (Polynomial.X ^ n) =
      ∫ x, x ^ n ∂(TauCeti.Probability.semicircleReal 0 v) := by
  simp [semicircleExpectation_apply]

/-- Under `semicircleExpectation v`, the coordinate monomial `Polynomial.X` is an algebraic
semicircular element (`TauCeti.IsSemicircular`) of variance `(v : ℝ)`. -/
theorem isSemicircular_semicircleExpectation_X (v : ℝ≥0) :
    IsSemicircular (semicircleExpectation v) Polynomial.X (v : ℝ) where
  apply_pow_two_mul k := by
    rw [semicircleExpectation_X_pow,
      TauCeti.Probability.integral_pow_two_mul_semicircleReal_zero]
  apply_pow_two_mul_add_one k := by
    rw [semicircleExpectation_X_pow,
      TauCeti.Probability.integral_pow_two_mul_add_one_semicircleReal_zero]

/-- For any algebraic semicircular element `s` of variance `(v : ℝ)` in an `ℝ`-algebra `(A, φ)`
and any polynomial `p : Polynomial ℝ`, `φ(p(s))` equals `∫ x, p(x) d(semicircleReal 0 v)(x)`. -/
theorem apply_aeval_eq_integral_semicircleReal {A : Type*} [Ring A] [Algebra ℝ A]
    {φ : A →ₗ[ℝ] ℝ} {s : A} {v : ℝ≥0} (hs : IsSemicircular φ s (v : ℝ)) (p : Polynomial ℝ) :
    φ (Polynomial.aeval s p) = ∫ x, p.eval x ∂(TauCeti.Probability.semicircleReal 0 v) := by
  rw [← semicircleExpectation_apply]
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add, map_add, map_add, hp, hq]
  | monomial n c =>
    have hlhs : φ (Polynomial.aeval s (Polynomial.monomial n c)) = c • φ (s ^ n) := by
      rw [Polynomial.aeval_monomial, ← Algebra.smul_def, map_smul]
    have hrhs : semicircleExpectation v (Polynomial.monomial n c) =
        c • semicircleExpectation v (Polynomial.X ^ n) := by
      rw [← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.C_eq_algebraMap, ← Algebra.smul_def,
        map_smul]
    rw [hlhs, hrhs, hs.apply_pow n, (isSemicircular_semicircleExpectation_X v).apply_pow n]

/-- **Bridge between Wigner's semicircle law, Catalan moments, Fock field operators, and
`TauCeti`'s free central limit theorem**: for variance `v : ℝ≥0` and every `n : ℕ`:
1. The `n`-th moment of `semicircleReal 0 v` equals `(v : ℝ)^{n/2} C_{n/2}` for even `n` (`0` for
   odd `n`) and agrees with the vacuum moment of `√v • (ℓ + ℓ*)` on Fock space;
2. Under `TauCeti`'s free-CLT hypotheses over `𝕜` (`[RCLike 𝕜]`), normalized sums
   `(√N)⁻¹ • ∑_{j < N} a_j` converge in `n`-th moment to `semicircleReal 0 v`; and
3. Under independent `L⁴`/`L²` Wigner hypotheses of variance `v`, empirical spectral probability
   measures of `wignerMatrix ξ η (N + 1)` converge almost surely to `semicircleReal 0 v`. -/
theorem wignerSemicircle_catalan_freeCLT_bridge (v : ℝ≥0) (n : ℕ) :
    (∫ x, x ^ n ∂(TauCeti.Probability.semicircleReal 0 v) =
        if Even n then (v : ℝ) ^ (n / 2) * (catalan (n / 2) : ℝ) else 0) ∧
    (∫ x, x ^ n ∂(TauCeti.Probability.semicircleReal 0 v) =
        fockVacuumExpectation ℝ Unit
          ((Real.sqrt (v : ℝ) • (fockCoordCreation ℝ () + fockCoordAnnihilation ℝ ())) ^ n)) ∧
    (∀ {𝕜 A : Type*} [RCLike 𝕜] [Ring A] [Algebra 𝕜 A] {φ : A →ₗ[𝕜] 𝕜} {a : ℕ → A},
      IsFreelyIndependentElements φ a → φ 1 = 1 → (∀ j, φ (a j) = 0) →
      (∀ k, ∃ M, ∀ j, ‖φ (a j ^ k)‖ ≤ M) →
      Tendsto (fun N : ℕ ↦ (N : 𝕜)⁻¹ * ∑ j ∈ range N, φ (a j ^ 2)) atTop
        (𝓝 ((v : ℝ) : 𝕜)) →
      Tendsto (fun N : ℕ ↦ φ (((Real.sqrt (N : ℝ) : 𝕜)⁻¹ • ∑ j ∈ range N, a j) ^ n)) atTop
        (𝓝 (if Even n then ((v : ℝ) : 𝕜) ^ (n / 2) * (catalan (n / 2) : 𝕜) else 0))) ∧
    (∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {M2 M4 : ℝ}
        {ξ : StrictUpper → Ω → ℂ} {η : ℕ → Ω → ℝ},
      iIndepFun (fun k : StrictUpper ⊕ ℕ ↦ Sum.elim ξ (fun i ω ↦ (η i ω : ℂ)) k) P →
      (∀ ij, MemLp (ξ ij) 4 P) → (∀ ij, ∫ ω, ξ ij ω ∂P = 0) →
      (∀ ij, ∫ ω, ‖ξ ij ω‖ ^ 2 ∂P = v) → (∀ ij, ∫ ω, ‖ξ ij ω‖ ^ 4 ∂P ≤ M4) →
      (∀ i, MemLp (η i) 2 P) → (∀ i, ∫ ω, η i ω ^ 2 ∂P ≤ M2) →
      ∀ᵐ ω ∂P, Tendsto (fun N ↦ (wignerMatrix ξ η (N + 1) ω).spectralMeasure
          (wignerMatrix_isHermitian ξ η ω (N + 1)))
        atTop (𝓝 ⟨TauCeti.Probability.semicircleReal 0 v, inferInstance⟩)) := by
  have hcat : ∫ x, x ^ n ∂(TauCeti.Probability.semicircleReal 0 v) =
      if Even n then (v : ℝ) ^ (n / 2) * (catalan (n / 2) : ℝ) else 0 := by
    rw [← semicircleExpectation_X_pow]
    exact (isSemicircular_semicircleExpectation_X v).apply_pow n
  refine ⟨hcat, ?_, ?_, ?_⟩
  · have hfock : IsSemicircular (fockVacuumExpectation ℝ Unit)
        (Real.sqrt (v : ℝ) • (fockCoordCreation ℝ () + fockCoordAnnihilation ℝ ())) (v : ℝ) := by
      have h1 := (isSemicircular_fockCoordField (R := ℝ) ()).smul (Real.sqrt (v : ℝ))
      rwa [fockCoordField_def, Real.sq_sqrt v.coe_nonneg, mul_one] at h1
    rw [hcat, hfock.apply_pow n]
  · intro 𝕜 A _ _ _ φ a hfree hφ hcen hbdd hvar
    have hclt := hfree.tendsto_apply_inv_sqrt_smul_sum_pow_semicircleReal hφ hcen hbdd hvar n
    have hcast : ((∫ x, x ^ n ∂(TauCeti.Probability.semicircleReal 0 v) : ℝ) : 𝕜) =
        if Even n then ((v : ℝ) : 𝕜) ^ (n / 2) * (catalan (n / 2) : 𝕜) else 0 := by
      rw [hcat]
      split_ifs <;> push_cast <;> rfl
    rwa [hcast] at hclt
  · intro Ω _ P _ M2 M4 ξ η hindep hξ_mem hξ_mean hξ_var hξ_m4 hη_mem hη_m2
    exact TauCeti.Probability.ae_tendsto_spectralMeasure_wignerMatrix
      hindep hξ_mem hξ_mean hξ_var hξ_m4 hη_mem hη_m2

end SemicircleAndFreeCLT

/-! ### 2. Semicircle Stieltjes / Cauchy Quadratic Identity & Analytic `R`-Transform Bridge -/

section SemicircleStieltjesQuadratic

/-- The Stieltjes / resolvent transform of `semicircleReal a v` never vanishes outside the real
support interval `[a - 2√v, a + 2√v]`. -/
theorem resolventTransform_semicircleReal_ne_zero {a : ℝ} {v : ℝ≥0} {z : ℂ}
    (hz : z ∉ ((↑) : ℝ → ℂ) '' Set.Icc (a - 2 * Real.sqrt (v : ℝ)) (a + 2 * Real.sqrt (v : ℝ))) :
    resolventTransform (TauCeti.Probability.semicircleReal a v) z ≠ 0 := by
  intro h0
  have hq := TauCeti.Probability.resolventTransform_semicircleReal_quadratic_eq_zero hz
  rw [h0] at hq
  norm_num at hq

/-- **Semicircle Stieltjes and Cauchy transform quadratic identities and Voiculescu `K`-transform**:
for every `z : ℂ` outside `[-2√v, 2√v]`, letting `m(z) = resolventTransform (semicircleReal 0 v) z`
(`∫ (x - z)⁻¹ dμ(x)`) and `G(z) = -m(z)` (`∫ (z - x)⁻¹ dμ(x)`):
1. `(v : ℂ) * m(z) ^ 2 + z * m(z) + 1 = 0` (so `m(z) ^ 2 + z * m(z) + 1 = 0` when `v = 1`);
2. `(v : ℂ) * G(z) ^ 2 - z * G(z) + 1 = 0`; and
3. `G(z) ≠ 0` and `G(z)⁻¹ + (v : ℂ) * G(z) = z`, matching Voiculescu's formal `R`-series
   `rSeries (semicircleExpectation v) Polynomial.X = C (v : ℝ) * PowerSeries.X`. -/
theorem semicircle_stieltjes_quadratic_identity {v : ℝ≥0} {z : ℂ}
    (hz : z ∉ ((↑) : ℝ → ℂ) '' Set.Icc (-(2 * Real.sqrt (v : ℝ))) (2 * Real.sqrt (v : ℝ))) :
    let m := resolventTransform (TauCeti.Probability.semicircleReal 0 v) z
    let G := -m
    ((v : ℂ) * m ^ 2 + z * m + 1 = 0) ∧
      ((v : ℂ) * G ^ 2 - z * G + 1 = 0) ∧
      (G ≠ 0 ∧ G⁻¹ + (v : ℂ) * G = z) ∧
      rSeries (semicircleExpectation v) Polynomial.X =
        PowerSeries.C (v : ℝ) * PowerSeries.X := by
  intro m G
  have hz0 : z ∉ ((↑) : ℝ → ℂ) ''
      Set.Icc ((0 : ℝ) - 2 * Real.sqrt (v : ℝ)) ((0 : ℝ) + 2 * Real.sqrt (v : ℝ)) := by
    simpa using hz
  have hm_quad : (v : ℂ) * m ^ 2 + z * m + 1 = 0 := by
    have hq := TauCeti.Probability.resolventTransform_semicircleReal_quadratic_eq_zero hz0
    rw [Complex.ofReal_zero, sub_zero, ← sq] at hq
    exact hq
  have hG_quad : (v : ℂ) * G ^ 2 - z * G + 1 = 0 := by
    dsimp only [G]
    linear_combination hm_quad
  have hm_ne : m ≠ 0 := resolventTransform_semicircleReal_ne_zero hz0
  have hG_ne : G ≠ 0 := neg_ne_zero.mpr hm_ne
  have hK : G⁻¹ + (v : ℂ) * G = z := by
    apply mul_right_cancel₀ hG_ne
    rw [add_mul, inv_mul_cancel₀ hG_ne]
    linear_combination hG_quad
  have hr : rSeries (semicircleExpectation v) Polynomial.X =
      PowerSeries.C (v : ℝ) * PowerSeries.X :=
    (isSemicircular_iff_rSeries_eq (semicircleExpectation_one v)).mp
      (isSemicircular_semicircleExpectation_X v)
  exact ⟨hm_quad, hG_quad, ⟨hG_ne, hK⟩, hr⟩

/-- Off the real axis (`z.im ≠ 0`), the quadratic Stieltjes residual
`(v : ℂ) * E_n(z)^2 + z * E_n(z) + 1` of the expected Wigner Stieltjes transform converges to `0`
as `n → ∞`. -/
theorem wigner_expected_stieltjes_quadratic_tendsto_zero
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {v : ℝ≥0} {M2 M4 : ℝ} {ξ : StrictUpper → Ω → ℂ} {η : ℕ → Ω → ℝ}
    (hindep : iIndepFun (fun k : StrictUpper ⊕ ℕ ↦ Sum.elim ξ (fun i ω ↦ (η i ω : ℂ)) k) P)
    (hξ_mem : ∀ ij, MemLp (ξ ij) 4 P) (hξ_mean : ∀ ij, ∫ ω, ξ ij ω ∂P = 0)
    (hξ_var : ∀ ij, ∫ ω, ‖ξ ij ω‖ ^ 2 ∂P = v) (hξ_m4 : ∀ ij, ∫ ω, ‖ξ ij ω‖ ^ 4 ∂P ≤ M4)
    (hη_mem : ∀ i, MemLp (η i) 2 P) (hη_m2 : ∀ i, ∫ ω, η i ω ^ 2 ∂P ≤ M2)
    {z : ℂ} (hz : z.im ≠ 0) :
    Tendsto (fun n ↦
      let E := ∫ ω, resolventTransform ((wignerMatrix ξ η (n + 1) ω).spectralMeasure
          (wignerMatrix_isHermitian ξ η ω (n + 1)) : Measure ℝ) z ∂P
      (v : ℂ) * E ^ 2 + z * E + 1) atTop (𝓝 0) := by
  have hE := TauCeti.Probability.tendsto_integral_resolventTransform_wignerMatrix
    hindep hξ_mem hξ_mean hξ_var hξ_m4 hη_mem hη_m2 hz
  have hz_supp : z ∉ ((↑) : ℝ → ℂ) ''
      Set.Icc (-(2 * Real.sqrt (v : ℝ))) (2 * Real.sqrt (v : ℝ)) := by
    rintro ⟨x, -, rfl⟩
    exact hz (by simp)
  have hquad := (semicircle_stieltjes_quadratic_identity (v := v) hz_supp).1
  rw [← hquad]
  exact (((tendsto_const_nhds.mul (hE.pow 2)).add (tendsto_const_nhds.mul hE)).add
    tendsto_const_nhds)

end SemicircleStieltjesQuadratic

/-! ### 3. Arizmendi–Perales `d → ∞` Convergence of Finite Free Cumulants & Scaled Hermite Law -/

section ArizmendiPeralesLimit

private def reciprocalPolySeries (d : ℕ) (p : Polynomial ℝ) : ℝ⟦X⟧ :=
  PowerSeries.mk fun r ↦ if r ≤ d then (-1 : ℝ) ^ r * p.signedCoeff d r else 0

private lemma constantCoeff_reciprocalPolySeries {d : ℕ} {p : Polynomial ℝ} (hp : p.Monic)
    (hd : p.natDegree = d) :
    PowerSeries.constantCoeff (reciprocalPolySeries d p) = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, reciprocalPolySeries, PowerSeries.coeff_mk,
    ite_eq_left (Nat.zero_le d), pow_zero, one_mul, p.signedCoeff_zero_of_monic hp hd]

private lemma exists_fin_roots {d : ℕ} {p : Polynomial ℝ} (hcard : p.roots.card = d) :
    ∃ r : Fin d → ℝ, (univ : Finset (Fin d)).val.map r = p.roots := by
  let l := p.roots.toList
  have hl : l.length = d := by simp [l, hcard]
  refine ⟨fun i ↦ l.get (i.cast hl.symm), ?_⟩
  change Multiset.map _ (List.finRange d : Multiset (Fin d)) = p.roots
  rw [Multiset.map_coe, show (List.finRange d).map (fun i ↦ l.get (i.cast hl.symm)) = l from
    List.ext_get (by simp [hl]) fun n _ _ ↦ by simp [List.getElem_finRange], Multiset.coe_toList]

private lemma coeff_prod_one_sub_linear {d : ℕ} (r : Fin d → ℝ) (n : ℕ) :
    PowerSeries.coeff n (∏ i : Fin d, (1 - PowerSeries.C (r i) * PowerSeries.X)) =
      (-1 : ℝ) ^ n * ((univ : Finset (Fin d)).val.map r).esymm n := by
  simp_rw [sub_eq_add_neg]
  rw [Finset.prod_one_add, map_sum, Finset.esymm_map_val, powersetCard_eq_filter]
  have hterm : ∀ t : Finset (Fin d),
      PowerSeries.coeff n (∏ i ∈ t, -(PowerSeries.C (r i) * PowerSeries.X)) =
        if #t = n then (-1 : ℝ) ^ n * ∏ i ∈ t, r i else 0 := fun t ↦ by
    have hp : (∏ i ∈ t, -(PowerSeries.C (r i) * PowerSeries.X)) =
        PowerSeries.C ((-1 : ℝ) ^ (#t) * ∏ i ∈ t, r i) * PowerSeries.X ^ (#t) := by
      simp_rw [show ∀ i, -(PowerSeries.C (r i) * PowerSeries.X) =
        PowerSeries.C ((-1 : ℝ) * r i) * PowerSeries.X by intro i; simp]
      rw [Finset.prod_mul_distrib, Finset.prod_const, ← map_prod, Finset.prod_mul_distrib,
        Finset.prod_const]
    rw [hp, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow]
    by_cases h : #t = n
    · subst h; simp
    · rw [ite_eq_right (Ne.symm h), ite_eq_right h, mul_zero]
  simp_rw [hterm]
  rw [← Finset.sum_filter, Finset.mul_sum]

private lemma reciprocalPolySeries_eq_prod {d : ℕ} {p : Polynomial ℝ} (hp : p.Monic)
    (hd : p.natDegree = d) (hcard : p.roots.card = d) {r : Fin d → ℝ}
    (hr : (univ : Finset (Fin d)).val.map r = p.roots) :
    reciprocalPolySeries d p = ∏ i : Fin d, (1 - PowerSeries.C (r i) * PowerSeries.X) := by
  ext n
  rw [reciprocalPolySeries, PowerSeries.coeff_mk, coeff_prod_one_sub_linear, hr]
  split_ifs with hnd
  · rw [p.signedCoeff_eq_esymm_roots hp hd hcard hnd]
  · rw [Multiset.esymm_of_card_lt (by rw [hcard]; omega), mul_zero]

private lemma neg_X_mul_derivative_prod_one_sub {ι : Type*} (s : Finset ι) (r : ι → ℝ) :
    -PowerSeries.X *
        PowerSeries.derivative (∏ i ∈ s, (1 - PowerSeries.C (r i) * PowerSeries.X)) =
      (∏ i ∈ s, (1 - PowerSeries.C (r i) * PowerSeries.X)) *
        ∑ i ∈ s, PowerSeries.mk fun n ↦ if n = 0 then (0 : ℝ) else (r i) ^ n := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, Derivation.leibniz]
    have hda : PowerSeries.derivative (1 - PowerSeries.C (r a) * PowerSeries.X) =
        -PowerSeries.C (r a) := by
      rw [map_sub, PowerSeries.derivative_one, zero_sub, Derivation.leibniz,
        PowerSeries.derivative_C, smul_zero, add_zero, PowerSeries.derivative_X, smul_eq_mul,
        mul_one]
    have hgeom : (1 - PowerSeries.C (r a) * PowerSeries.X) *
          (PowerSeries.mk fun n ↦ if n = 0 then (0 : ℝ) else (r a) ^ n) =
        PowerSeries.C (r a) * PowerSeries.X := by
      ext (_ | _ | n)
      · simp
      · rw [sub_mul, one_mul, map_sub, PowerSeries.coeff_mk, ite_eq_right (Nat.succ_ne_zero 0),
          pow_one, mul_assoc, PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul,
          PowerSeries.coeff_mk, ite_eq_left rfl, mul_zero, sub_zero, PowerSeries.coeff_C_mul,
          PowerSeries.coeff_X, ite_eq_left rfl, mul_one]
      · rw [sub_mul, one_mul, map_sub, PowerSeries.coeff_mk,
          ite_eq_right (Nat.succ_ne_zero (n + 1)), mul_assoc, PowerSeries.coeff_C_mul,
          PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_mk, ite_eq_right (Nat.succ_ne_zero n),
          pow_succ', sub_self, PowerSeries.coeff_C_mul, PowerSeries.coeff_X,
          ite_eq_right (by omega), mul_zero]
    calc -PowerSeries.X *
            ((1 - PowerSeries.C (r a) * PowerSeries.X) •
                PowerSeries.derivative (∏ i ∈ s, (1 - PowerSeries.C (r i) * PowerSeries.X)) +
              (∏ i ∈ s, (1 - PowerSeries.C (r i) * PowerSeries.X)) •
                PowerSeries.derivative (1 - PowerSeries.C (r a) * PowerSeries.X))
        = (1 - PowerSeries.C (r a) * PowerSeries.X) *
              (-PowerSeries.X *
                PowerSeries.derivative (∏ i ∈ s, (1 - PowerSeries.C (r i) * PowerSeries.X))) +
            (PowerSeries.C (r a) * PowerSeries.X) *
              (∏ i ∈ s, (1 - PowerSeries.C (r i) * PowerSeries.X)) := by
          rw [hda]; simp only [smul_eq_mul]; ring
      _ = (1 - PowerSeries.C (r a) * PowerSeries.X) *
            (∏ i ∈ s, (1 - PowerSeries.C (r i) * PowerSeries.X)) *
            ((PowerSeries.mk fun n ↦ if n = 0 then (0 : ℝ) else (r a) ^ n) +
              ∑ i ∈ s, PowerSeries.mk fun n ↦ if n = 0 then (0 : ℝ) else (r i) ^ n) := by
          linear_combination (1 - PowerSeries.C (r a) * PowerSeries.X) * ih -
            (∏ i ∈ s, (1 - PowerSeries.C (r i) * PowerSeries.X)) * hgeom

private lemma reciprocalPolySeries_newton_identity {d : ℕ} (hd1 : 1 ≤ d) {p : Polynomial ℝ}
    (hp : p.Monic) (hd : p.natDegree = d) (hcard : p.roots.card = d) :
    reciprocalPolySeries d p -
        (1 / (d : ℝ)) • (PowerSeries.X * PowerSeries.derivative (reciprocalPolySeries d p)) =
      reciprocalPolySeries d p * PowerSeries.mk p.rootMoment := by
  obtain ⟨r, hr⟩ := exists_fin_roots hcard
  have hP := reciprocalPolySeries_eq_prod hp hd hcard hr
  have hderiv := neg_X_mul_derivative_prod_one_sub (univ : Finset (Fin d)) r
  rw [← hP] at hderiv
  have hneg :
      -((1 / (d : ℝ)) • (PowerSeries.X * PowerSeries.derivative (reciprocalPolySeries d p))) =
        (1 / (d : ℝ)) • (-PowerSeries.X * PowerSeries.derivative (reciprocalPolySeries d p)) := by
    ext k; simp
  rw [sub_eq_add_neg, hneg, hderiv, ← mul_smul_comm]
  have hsum : (1 : ℝ⟦X⟧) +
      (1 / (d : ℝ)) • ∑ i : Fin d, PowerSeries.mk (fun n ↦ if n = 0 then (0 : ℝ) else (r i) ^ n) =
      PowerSeries.mk p.rootMoment := by
    ext (_ | k)
    · rw [map_add, PowerSeries.coeff_one, ite_eq_left rfl, map_smul, map_sum, PowerSeries.coeff_mk,
        p.rootMoment_eq_avg_sum hd hr 0]
      have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      simp [hd_ne]
    · rw [map_add, PowerSeries.coeff_one, ite_eq_right (Nat.succ_ne_zero k), zero_add, map_smul,
        map_sum, PowerSeries.coeff_mk, p.rootMoment_eq_avg_sum hd hr (k + 1), smul_eq_mul]
      congr 1
      exact Finset.sum_congr rfl fun i _ ↦ by simp
  calc reciprocalPolySeries d p +
        reciprocalPolySeries d p *
          ((1 / (d : ℝ)) •
            ∑ i : Fin d, PowerSeries.mk fun n ↦ if n = 0 then (0 : ℝ) else (r i) ^ n)
      = reciprocalPolySeries d p *
          (1 + (1 / (d : ℝ)) •
            ∑ i : Fin d, PowerSeries.mk fun n ↦ if n = 0 then (0 : ℝ) else (r i) ^ n) := by ring
    _ = reciprocalPolySeries d p * PowerSeries.mk p.rootMoment := by rw [hsum]

private def finiteFreeSchwingerNum (d : ℕ) (p : Polynomial ℝ) : ℕ → ℝ⟦X⟧
  | 0 => reciprocalPolySeries d p
  | k + 1 =>
      (d : ℝ) • (PowerSeries.X * finiteFreeSchwingerNum d p k) -
        PowerSeries.X ^ 2 * PowerSeries.derivative (finiteFreeSchwingerNum d p k)

private lemma coeff_X_sq_mul_derivative (f : ℝ⟦X⟧) (j : ℕ) :
    PowerSeries.coeff (j + 1) (PowerSeries.X ^ 2 * PowerSeries.derivative f) =
      (j : ℝ) * PowerSeries.coeff j f := by
  cases j with
  | zero =>
    rw [sq, mul_assoc, PowerSeries.coeff_succ_X_mul]
    simp
  | succ m =>
    rw [sq, mul_assoc, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_succ_X_mul,
      PowerSeries.coeff_derivative]
    push_cast
    ring

private lemma coeff_finiteFreeSchwingerNum (d : ℕ) (p : Polynomial ℝ) :
    ∀ k j : ℕ,
      PowerSeries.coeff j (finiteFreeSchwingerNum d p k) =
        if k ≤ j ∧ j ≤ d then
          (((d - (j - k)).descFactorial k : ℕ) : ℝ) * (-1 : ℝ) ^ (j - k) *
            p.signedCoeff d (j - k)
        else 0
  | 0, j => by
    simp [finiteFreeSchwingerNum, reciprocalPolySeries]
  | k + 1, 0 => by
    simp [finiteFreeSchwingerNum, sq, mul_assoc]
  | k + 1, j + 1 => by
    rw [finiteFreeSchwingerNum, map_sub, map_smul, smul_eq_mul, PowerSeries.coeff_succ_X_mul,
      coeff_X_sq_mul_derivative, coeff_finiteFreeSchwingerNum d p k j]
    by_cases hkj : k ≤ j ∧ j + 1 ≤ d
    · obtain ⟨hk, hjd⟩ := hkj
      have h1 : k ≤ j ∧ j ≤ d := ⟨hk, by omega⟩
      have h2 : k + 1 ≤ j + 1 ∧ j + 1 ≤ d := ⟨by omega, hjd⟩
      rw [ite_eq_left h1, ite_eq_left h2, Nat.succ_sub_succ]
      have hdesc : (d - (j - k)).descFactorial (k + 1) =
          (d - j) * (d - (j - k)).descFactorial k := by
        rw [Nat.descFactorial_succ, show d - (j - k) - k = d - j by omega]
      have hcast : ((d : ℝ) - (j : ℝ)) = ((d - j : ℕ) : ℝ) :=
        (Nat.cast_sub (by omega : j ≤ d)).symm
      calc (d : ℝ) *
              ((((d - (j - k)).descFactorial k : ℕ) : ℝ) * (-1 : ℝ) ^ (j - k) *
                p.signedCoeff d (j - k)) -
            (j : ℝ) *
              ((((d - (j - k)).descFactorial k : ℕ) : ℝ) * (-1 : ℝ) ^ (j - k) *
                p.signedCoeff d (j - k))
          = ((d : ℝ) - (j : ℝ)) * (((d - (j - k)).descFactorial k : ℕ) : ℝ) *
              (-1 : ℝ) ^ (j - k) * p.signedCoeff d (j - k) := by ring
        _ = (((d - (j - k)).descFactorial (k + 1) : ℕ) : ℝ) *
              (-1 : ℝ) ^ (j - k) * p.signedCoeff d (j - k) := by
            rw [hcast, ← Nat.cast_mul, hdesc]
    · have h2 : ¬(k + 1 ≤ j + 1 ∧ j + 1 ≤ d) := by omega
      rw [ite_eq_right h2]
      by_cases h1 : k ≤ j ∧ j ≤ d
      · have hjeq : j = d := by omega
        subst hjeq
        ring
      · rw [ite_eq_right h1]
        ring

private lemma descFactorial_add_eq (d a b : ℕ) :
    d.descFactorial (a + b) = d.descFactorial a * (d - a).descFactorial b := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [Nat.add_succ, Nat.descFactorial_succ, ih, Nat.descFactorial_succ, Nat.sub_sub]
    ring

private lemma sum_finiteFreeSchwingerNum_eq {d : ℕ} (hd1 : 1 ≤ d) {p : Polynomial ℝ}
    (hp : p.Monic) (hd : p.natDegree = d) :
    ∑ i ∈ range d,
        (Polynomial.finiteFreeCumulant d p (i + 1) / (d : ℝ) ^ (i + 1)) •
          finiteFreeSchwingerNum d p (i + 1) =
      -((1 / (d : ℝ)) • (PowerSeries.X * PowerSeries.derivative (reciprocalPolySeries d p))) := by
  have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  ext (_ | j)
  · simp [finiteFreeSchwingerNum, sq, mul_assoc]
  · rw [map_sum]
    by_cases hjd : j < d
    · have hrec := Polynomial.sum_finiteFreeCumulant_mul_coeff_genSeries hp hd j
      have hmul := congrArg
        (fun x : ℝ ↦ ((d.descFactorial (j + 1) : ℕ) : ℝ) / (d : ℝ) ^ (j + 1) * x) hrec
      rw [Finset.mul_sum] at hmul
      have hlhs : ∑ i ∈ range d,
          PowerSeries.coeff (j + 1)
            ((Polynomial.finiteFreeCumulant d p (i + 1) / (d : ℝ) ^ (i + 1)) •
              finiteFreeSchwingerNum d p (i + 1)) =
          ∑ i ∈ range (j + 1),
            ((d.descFactorial (j + 1) : ℕ) : ℝ) / (d : ℝ) ^ (j + 1) *
              (Polynomial.finiteFreeCumulant d p (i + 1) *
                PowerSeries.coeff (j - i) (Polynomial.finiteFreeGenSeries d p)) := by
        have hsub : range (j + 1) ⊆ range d := fun i hi ↦ mem_range.mpr (by
          have := mem_range.mp hi; omega)
        rw [← Finset.sum_subset hsub (fun i _ hi ↦ by
          rw [map_smul, smul_eq_mul, coeff_finiteFreeSchwingerNum,
            ite_eq_right (by rw [mem_range, not_lt] at hi; omega), mul_zero])]
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        have hij : i ≤ j := Nat.lt_succ_iff.mp (mem_range.mp hi)
        have hcond : i + 1 ≤ j + 1 ∧ j + 1 ≤ d := ⟨by omega, by omega⟩
        rw [map_smul, smul_eq_mul, coeff_finiteFreeSchwingerNum, ite_eq_left hcond,
          Nat.succ_sub_succ, Polynomial.coeff_finiteFreeGenSeries,
          ite_eq_left (by omega : j - i ≤ d)]
        have hfac : d.descFactorial (j + 1) =
            d.descFactorial (j - i) * (d - (j - i)).descFactorial (i + 1) := by
          have := descFactorial_add_eq d (j - i) (i + 1)
          rwa [show j - i + (i + 1) = j + 1 by omega] at this
        have hfacR : ((d.descFactorial (j + 1) : ℕ) : ℝ) =
            ((d.descFactorial (j - i) : ℕ) : ℝ) *
              (((d - (j - i)).descFactorial (i + 1) : ℕ) : ℝ) := by
          exact_mod_cast hfac
        have hdesc_ne : ((d.descFactorial (j - i) : ℕ) : ℝ) ≠ 0 :=
          Nat.cast_ne_zero.mpr (Nat.descFactorial_pos.mpr (by omega)).ne'
        have hdpow : (d : ℝ) ^ (j + 1) = (d : ℝ) ^ (j - i) * (d : ℝ) ^ (i + 1) := by
          rw [← pow_add, show j - i + (i + 1) = j + 1 by omega]
        rw [hfacR, hdpow, neg_eq_neg_one_mul (d : ℝ), mul_pow]
        field_simp [hdesc_ne, pow_ne_zero (j - i) hd_ne, pow_ne_zero (i + 1) hd_ne]
      rw [hlhs, hmul, Polynomial.coeff_finiteFreeGenSeries, ite_eq_left (by omega : j + 1 ≤ d)]
      rw [map_neg, map_smul, smul_eq_mul, PowerSeries.coeff_succ_X_mul,
        PowerSeries.coeff_derivative, reciprocalPolySeries, PowerSeries.coeff_mk,
        ite_eq_left (by omega : j + 1 ≤ d)]
      have hdesc1_ne : ((d.descFactorial (j + 1) : ℕ) : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.descFactorial_pos.mpr (by omega)).ne'
      rw [neg_eq_neg_one_mul (d : ℝ), mul_pow]
      field_simp [hdesc1_ne, hd_ne, pow_ne_zero (j + 1) hd_ne]
    · have hlhs : ∑ i ∈ range d,
          PowerSeries.coeff (j + 1)
            ((Polynomial.finiteFreeCumulant d p (i + 1) / (d : ℝ) ^ (i + 1)) •
              finiteFreeSchwingerNum d p (i + 1)) = 0 :=
        Finset.sum_eq_zero fun i _ ↦ by
          rw [map_smul, smul_eq_mul, coeff_finiteFreeSchwingerNum,
            ite_eq_right (by omega), mul_zero]
      rw [hlhs, map_neg, map_smul, smul_eq_mul, PowerSeries.coeff_succ_X_mul,
        PowerSeries.coeff_derivative, reciprocalPolySeries, PowerSeries.coeff_mk,
        ite_eq_right (by omega)]
      ring

private def finiteFreeSchwingerQuot (d : ℕ) (M : ℝ⟦X⟧) : ℕ → ℝ⟦X⟧
  | 0 => 1
  | k + 1 =>
      (PowerSeries.X * M) * finiteFreeSchwingerQuot d M k -
        (1 / (d : ℝ)) • (PowerSeries.X ^ 2 * PowerSeries.derivative (finiteFreeSchwingerQuot d M k))

private lemma finiteFreeSchwingerNum_eq_mul_quot {d : ℕ} (hd1 : 1 ≤ d) {p : Polynomial ℝ}
    (hp : p.Monic) (hd : p.natDegree = d) (hcard : p.roots.card = d) :
    ∀ k : ℕ,
      finiteFreeSchwingerNum d p k =
        ((d : ℝ) ^ k) •
          (reciprocalPolySeries d p * finiteFreeSchwingerQuot d (PowerSeries.mk p.rootMoment) k)
  | 0 => by simp [finiteFreeSchwingerNum, finiteFreeSchwingerQuot]
  | k + 1 => by
    have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hnewt := reciprocalPolySeries_newton_identity hd1 hp hd hcard
    set P := reciprocalPolySeries d p
    set H := finiteFreeSchwingerQuot d (PowerSeries.mk p.rootMoment) k
    rw [finiteFreeSchwingerNum, finiteFreeSchwingerNum_eq_mul_quot hd1 hp hd hcard k,
      finiteFreeSchwingerQuot, PowerSeries.derivative.map_smul, Derivation.leibniz]
    simp only [Algebra.smul_def, ← PowerSeries.C_eq_algebraMap, one_div] at hnewt
    simp only [Algebra.smul_def, ← PowerSeries.C_eq_algebraMap, map_pow, one_div]
    have hdC : PowerSeries.C (d : ℝ) * PowerSeries.C ((d : ℝ)⁻¹) = 1 := by
      rw [← map_mul, mul_inv_cancel₀ hd_ne, map_one]
    rw [pow_succ]
    linear_combination
      PowerSeries.C (d : ℝ) ^ k * PowerSeries.C (d : ℝ) * PowerSeries.X * H * hnewt +
        PowerSeries.C (d : ℝ) ^ k * PowerSeries.X ^ 2 *
          (P * PowerSeries.derivative H + H * PowerSeries.derivative P) * hdC

private lemma sum_finiteFreeCumulant_mul_schwingerQuot {d : ℕ} (hd1 : 1 ≤ d) {p : Polynomial ℝ}
    (hp : p.Monic) (hd : p.natDegree = d) (hcard : p.roots.card = d) :
    ∑ i ∈ range d,
        Polynomial.finiteFreeCumulant d p (i + 1) •
          finiteFreeSchwingerQuot d (PowerSeries.mk p.rootMoment) (i + 1) =
      PowerSeries.mk p.rootMoment - 1 := by
  have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  set P := reciprocalPolySeries d p
  have hP0 : PowerSeries.constantCoeff P = 1 := constantCoeff_reciprocalPolySeries hp hd
  let Pinv : ℝ⟦X⟧ := PowerSeries.invOfUnit P 1
  have hPinv : Pinv * P = 1 := by
    rw [mul_comm]
    exact PowerSeries.mul_invOfUnit P 1 hP0
  have hnum := sum_finiteFreeSchwingerNum_eq hd1 hp hd
  have hnewt := reciprocalPolySeries_newton_identity hd1 hp hd hcard
  have hrhs : -((1 / (d : ℝ)) • (PowerSeries.X * PowerSeries.derivative P)) =
      P * (PowerSeries.mk p.rootMoment - 1) := by
    linear_combination hnewt
  rw [hrhs] at hnum
  have hlhs : (∑ i ∈ range d,
        (Polynomial.finiteFreeCumulant d p (i + 1) / (d : ℝ) ^ (i + 1)) •
          finiteFreeSchwingerNum d p (i + 1)) =
      P * ∑ i ∈ range d,
        Polynomial.finiteFreeCumulant d p (i + 1) •
          finiteFreeSchwingerQuot d (PowerSeries.mk p.rootMoment) (i + 1) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [finiteFreeSchwingerNum_eq_mul_quot hd1 hp hd hcard (i + 1), smul_smul,
      div_mul_cancel₀ _ (pow_ne_zero (i + 1) hd_ne), mul_smul_comm]
  rw [hlhs] at hnum
  calc ∑ i ∈ range d,
          Polynomial.finiteFreeCumulant d p (i + 1) •
            finiteFreeSchwingerQuot d (PowerSeries.mk p.rootMoment) (i + 1)
      = (Pinv * P) * ∑ i ∈ range d,
          Polynomial.finiteFreeCumulant d p (i + 1) •
            finiteFreeSchwingerQuot d (PowerSeries.mk p.rootMoment) (i + 1) := by
        rw [hPinv, one_mul]
    _ = Pinv * (P * (PowerSeries.mk p.rootMoment - 1)) := by rw [mul_assoc, hnum]
    _ = PowerSeries.mk p.rootMoment - 1 := by rw [← mul_assoc, hPinv, one_mul]

private lemma coeff_finiteFreeSchwingerQuot_eq_zero_of_lt (d : ℕ) (M : ℝ⟦X⟧) :
    ∀ {k j : ℕ}, j < k → PowerSeries.coeff j (finiteFreeSchwingerQuot d M k) = 0
  | 0, _, hj => (Nat.not_lt_zero _ hj).elim
  | k + 1, 0, _ => by
    simp [finiteFreeSchwingerQuot, mul_assoc, sq]
  | k + 1, j + 1, hj => by
    have hjk : j < k := Nat.lt_of_succ_lt_succ hj
    rw [finiteFreeSchwingerQuot, map_sub, mul_assoc, PowerSeries.coeff_succ_X_mul,
      PowerSeries.coeff_mul, map_smul, smul_eq_mul, coeff_X_sq_mul_derivative,
      coeff_finiteFreeSchwingerQuot_eq_zero_of_lt d M hjk, mul_zero, mul_zero, sub_zero]
    refine Finset.sum_eq_zero fun ab hab ↦ ?_
    have hab_eq := Finset.mem_antidiagonal.mp hab
    rw [coeff_finiteFreeSchwingerQuot_eq_zero_of_lt d M (by omega : ab.2 < k), mul_zero]

private lemma coeff_diag_finiteFreeSchwingerQuot {d : ℕ} (hd1 : 1 ≤ d) {M : ℝ⟦X⟧}
    (hM0 : PowerSeries.constantCoeff M = 1) :
    ∀ k : ℕ, PowerSeries.coeff k (finiteFreeSchwingerQuot d M k) =
      ((d.descFactorial k : ℕ) : ℝ) / (d : ℝ) ^ k
  | 0 => by simp [finiteFreeSchwingerQuot]
  | k + 1 => by
    have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [finiteFreeSchwingerQuot, map_sub, mul_assoc, PowerSeries.coeff_succ_X_mul,
      PowerSeries.coeff_mul, map_smul, smul_eq_mul, coeff_X_sq_mul_derivative,
      Finset.sum_eq_single (0, k)
        (fun ab hab hne ↦ by
          have hab_eq := Finset.mem_antidiagonal.mp hab
          have hlt : ab.2 < k := by
            rcases ab with ⟨a, b⟩
            by_cases ha0 : a = 0
            · have hb : b ≠ k := fun hb ↦ hne (Prod.ext ha0 hb)
              omega
            · omega
          rw [coeff_finiteFreeSchwingerQuot_eq_zero_of_lt d M hlt, mul_zero])
        (fun hn ↦ absurd (Finset.mem_antidiagonal.mpr (zero_add k)) hn),
      PowerSeries.coeff_zero_eq_constantCoeff_apply, hM0, one_mul,
      coeff_diag_finiteFreeSchwingerQuot hd1 hM0 k]
    by_cases hkd : k ≤ d
    · have hdesc : ((d.descFactorial (k + 1) : ℕ) : ℝ) =
          ((d : ℝ) - (k : ℝ)) * ((d.descFactorial k : ℕ) : ℝ) := by
        rw [Nat.descFactorial_succ, Nat.cast_mul, Nat.cast_sub hkd, mul_comm]
      rw [hdesc, pow_succ]
      field_simp [hd_ne, pow_ne_zero k hd_ne]
    · have hzero : d.descFactorial k = 0 := Nat.descFactorial_of_lt (by omega)
      have hzero1 : d.descFactorial (k + 1) = 0 := Nat.descFactorial_of_lt (by omega)
      rw [hzero, hzero1]
      simp

private lemma tendsto_descFactorial_div_pow (k : ℕ) :
    Tendsto (fun d : ℕ ↦ ((d.descFactorial k : ℕ) : ℝ) / (d : ℝ) ^ k) atTop (𝓝 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hinv : Tendsto (fun d : ℕ ↦ 1 - (k : ℝ) * ((d : ℝ))⁻¹) atTop (𝓝 1) := by
      have h0 : Tendsto (fun d : ℕ ↦ ((d : ℝ))⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
      simpa using tendsto_const_nhds.sub (h0.const_mul (k : ℝ))
    have hprod : Tendsto
        (fun d : ℕ ↦ (((d.descFactorial k : ℕ) : ℝ) / (d : ℝ) ^ k) *
          (1 - (k : ℝ) * ((d : ℝ))⁻¹))
        atTop (𝓝 1) := by
      simpa using ih.mul hinv
    refine hprod.congr' ?_
    filter_upwards [eventually_ge_atTop (k + 1)] with d hd
    have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [Nat.descFactorial_succ, Nat.cast_mul, Nat.cast_sub (by omega : k ≤ d), pow_succ]
    field_simp [hd_ne, pow_ne_zero k hd_ne]

private lemma tendsto_coeff_finiteFreeSchwingerQuot {M : ℕ → ℝ⟦X⟧} {M_lim : ℝ⟦X⟧} {N : ℕ}
    (hM : ∀ j ≤ N, Tendsto (fun d ↦ PowerSeries.coeff j (M d)) atTop
      (𝓝 (PowerSeries.coeff j M_lim))) :
    ∀ k j : ℕ, j ≤ N →
      Tendsto (fun d ↦ PowerSeries.coeff j (finiteFreeSchwingerQuot d (M d) k)) atTop
        (𝓝 (PowerSeries.coeff j ((PowerSeries.X * M_lim) ^ k)))
  | 0, j, _ => by simp [finiteFreeSchwingerQuot]
  | k + 1, 0, _ => by
    simp [finiteFreeSchwingerQuot, mul_assoc, pow_succ]
  | k + 1, j + 1, hj => by
    have hsum : Tendsto
        (fun d ↦ PowerSeries.coeff (j + 1)
          ((PowerSeries.X * M d) * finiteFreeSchwingerQuot d (M d) k))
        atTop (𝓝 (PowerSeries.coeff (j + 1)
          ((PowerSeries.X * M_lim) * (PowerSeries.X * M_lim) ^ k))) := by
      simp_rw [mul_assoc, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_mul]
      refine tendsto_finsetSum _ fun ab hab ↦ ?_
      have hab_eq := Finset.mem_antidiagonal.mp hab
      exact (hM ab.1 (by omega)).mul
        (tendsto_coeff_finiteFreeSchwingerQuot hM k ab.2 (by omega))
    have herr : Tendsto
        (fun d : ℕ ↦ (1 / (d : ℝ)) *
          ((j : ℝ) * PowerSeries.coeff j (finiteFreeSchwingerQuot d (M d) k)))
        atTop (𝓝 0) := by
      have h1 : Tendsto (fun d : ℕ ↦ 1 / (d : ℝ)) atTop (𝓝 0) := by
        simpa only [Function.comp_def, one_div] using
          tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
      have h2 := (tendsto_coeff_finiteFreeSchwingerQuot hM k j (by omega)).const_mul (j : ℝ)
      simpa using h1.mul h2
    have hgoal := hsum.sub herr
    rw [sub_zero, ← pow_succ'] at hgoal
    refine hgoal.congr fun d ↦ ?_
    symm
    rw [finiteFreeSchwingerQuot, map_sub, map_smul, smul_eq_mul, coeff_X_sq_mul_derivative]

private lemma moment_eq_sum_rSeries_mul_pow {A : Type*} [Ring A] [Algebra ℝ A]
    {φ : A →ₗ[ℝ] ℝ} (hφ : φ 1 = 1) (a : A) {n : ℕ} (hn : 1 ≤ n) :
    φ (a ^ n) =
      (∑ i ∈ range (n - 1),
        freeCumulant φ (fun _ : Fin (i + 1) ↦ a) univ *
          PowerSeries.coeff n ((PowerSeries.X * momentSeries φ a) ^ (i + 1))) +
      freeCumulant φ (fun _ : Fin n ↦ a) univ := by
  rcases n with _ | m
  · omega
  have hm := congrArg (PowerSeries.coeff (m + 1))
    (freeCumulantSeries_subst_X_mul_momentSeries a hφ)
  rw [PowerSeries.coeff_subst_eq_sum_range _ (by simp), coeff_momentSeries] at hm
  rw [← hm, Finset.sum_range_succ' _ (m + 1)]
  have h0 : PowerSeries.coeff 0 (freeCumulantSeries φ a) •
      PowerSeries.coeff (m + 1) ((PowerSeries.X * momentSeries φ a) ^ 0) = 0 := by simp
  rw [h0, add_zero, Finset.sum_range_succ _ m, Nat.add_sub_cancel]
  have hdiag : PowerSeries.coeff (m + 1) ((PowerSeries.X * momentSeries φ a) ^ (m + 1)) = 1 := by
    have hord : ∀ r : ℕ,
        PowerSeries.coeff r ((PowerSeries.X * momentSeries φ a) ^ r) = 1 := by
      intro r
      induction r with
      | zero => simp
      | succ r ih =>
        rw [pow_succ', mul_assoc, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_mul,
          Finset.sum_eq_single (0, r)
            (fun ab hab hne ↦ by
              have hab_eq := Finset.mem_antidiagonal.mp hab
              have hlt : ab.2 < r := by
                rcases ab with ⟨x, y⟩
                by_cases hx0 : x = 0
                · have hy : y ≠ r := fun hy ↦ hne (Prod.ext hx0 hy)
                  omega
                · omega
              have hvan : ∀ s t : ℕ, t < s →
                  PowerSeries.coeff t ((PowerSeries.X * momentSeries φ a) ^ s) = 0 := by
                intro s
                induction s with
                | zero => intro _ ht; exact (Nat.not_lt_zero _ ht).elim
                | succ s ihs =>
                  rintro (_ | t) ht
                  · simp [pow_succ', mul_assoc]
                  · rw [pow_succ', mul_assoc, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_mul]
                    exact Finset.sum_eq_zero fun uv huv ↦ by
                      have := Finset.mem_antidiagonal.mp huv
                      rw [ihs uv.2 (by omega), mul_zero]
              rw [hvan r ab.2 hlt, mul_zero])
            (fun hn ↦ absurd (Finset.mem_antidiagonal.mpr (zero_add r)) hn),
          PowerSeries.coeff_zero_eq_constantCoeff_apply, constantCoeff_momentSeries, hφ, one_mul,
          ih]
    exact hord (m + 1)
  rw [hdiag, smul_eq_mul, mul_one, coeff_freeCumulantSeries]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [coeff_freeCumulantSeries, smul_eq_mul]

/-- **Arizmendi–Perales `d → ∞` convergence of finite free cumulants to `TauCeti.freeCumulant`**:
let `(p_d)_{d ∈ ℕ}` be a sequence of polynomials in `Polynomial ℝ` eventually monic and
real-rooted of degree `d`, and let `a` be an element of a normalized `ℝ`-algebra `(A, φ)`
(`φ 1 = 1`). If for every `1 ≤ k ≤ n` the empirical root moment `(p d).rootMoment k` converges as
`d → ∞` to `φ (a ^ k)`, then `Polynomial.finiteFreeCumulant d (p d) n` converges as `d → ∞` to
the `TauCeti` noncrossing free cumulant `freeCumulant φ (fun _ : Fin n ↦ a) univ`. -/
theorem finiteFreeCumulant_tendsto_freeCumulant {A : Type*} [Ring A] [Algebra ℝ A]
    {φ : A →ₗ[ℝ] ℝ} (hφ : φ 1 = 1) (a : A) {p : ℕ → Polynomial ℝ}
    (hp : ∀ᶠ d in atTop, (p d).Monic ∧ (p d).natDegree = d ∧ (p d).roots.card = d) :
    ∀ {n : ℕ}, 1 ≤ n →
      (∀ k, 1 ≤ k → k ≤ n → Tendsto (fun d ↦ (p d).rootMoment k) atTop (𝓝 (φ (a ^ k)))) →
      Tendsto (fun d ↦ Polynomial.finiteFreeCumulant d (p d) n) atTop
        (𝓝 (freeCumulant φ (fun _ : Fin n ↦ a) univ)) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn1 hmom
    rcases n with _ | m
    · omega
    have hM_lim : ∀ j ≤ m + 1,
        Tendsto (fun d ↦ PowerSeries.coeff j (PowerSeries.mk (p d).rootMoment)) atTop
          (𝓝 (PowerSeries.coeff j (momentSeries φ a))) := by
      intro j hj
      rw [coeff_momentSeries]
      rcases eq_or_ne j 0 with rfl | hj0
      · rw [pow_zero, hφ]
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [hp, eventually_ge_atTop 1] with d ⟨_, hd, hcard⟩ hd1
        obtain ⟨r, hr⟩ := exists_fin_roots hcard
        rw [PowerSeries.coeff_mk, (p d).rootMoment_eq_avg_sum hd hr 0]
        have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        simp [hd_ne]
      · simpa only [PowerSeries.coeff_mk] using hmom j (Nat.pos_of_ne_zero hj0) hj
    have hH := tendsto_coeff_finiteFreeSchwingerQuot hM_lim
    have hlower : Tendsto
        (fun d ↦ ∑ i ∈ range m,
          Polynomial.finiteFreeCumulant d (p d) (i + 1) *
            PowerSeries.coeff (m + 1)
              (finiteFreeSchwingerQuot d (PowerSeries.mk (p d).rootMoment) (i + 1)))
        atTop
        (𝓝 (∑ i ∈ range m,
          freeCumulant φ (fun _ : Fin (i + 1) ↦ a) univ *
            PowerSeries.coeff (m + 1) ((PowerSeries.X * momentSeries φ a) ^ (i + 1)))) := by
      refine tendsto_finsetSum _ fun i hi ↦ ?_
      have hi_lt : i + 1 < m + 1 := by have := mem_range.mp hi; omega
      exact (ih (i + 1) hi_lt (by omega) fun k hk1 hki ↦ hmom k hk1 (by omega)).mul
        (hH (i + 1) (m + 1) le_rfl)
    have hnum_lim : Tendsto
        (fun d ↦ (p d).rootMoment (m + 1) -
          ∑ i ∈ range m,
            Polynomial.finiteFreeCumulant d (p d) (i + 1) *
              PowerSeries.coeff (m + 1)
                (finiteFreeSchwingerQuot d (PowerSeries.mk (p d).rootMoment) (i + 1)))
        atTop (𝓝 (freeCumulant φ (fun _ : Fin (m + 1) ↦ a) univ)) := by
      have htarget := (hmom (m + 1) hn1 le_rfl).sub hlower
      have hmom_eq := moment_eq_sum_rSeries_mul_pow hφ a hn1
      rw [Nat.add_sub_cancel] at hmom_eq
      rwa [hmom_eq, add_sub_cancel_left] at htarget
    have hdiv := hnum_lim.div (tendsto_descFactorial_div_pow (m + 1)) one_ne_zero
    rw [div_one] at hdiv
    refine hdiv.congr' ?_
    filter_upwards [hp, eventually_ge_atTop (m + 1)] with d ⟨hmon, hdeg, hcard⟩ hdn
    have hd1 : 1 ≤ d := hn1.trans hdn
    have hsd := congrArg (PowerSeries.coeff (m + 1))
      (sum_finiteFreeCumulant_mul_schwingerQuot hd1 hmon hdeg hcard)
    rw [map_sum, map_sub, PowerSeries.coeff_mk, PowerSeries.coeff_one,
      ite_eq_right (Nat.succ_ne_zero m), sub_zero] at hsd
    have hsub : range (m + 1) ⊆ range d := fun i hi ↦ mem_range.mpr (by
      have := mem_range.mp hi; omega)
    rw [← Finset.sum_subset hsub (fun i _ hi ↦ by
      rw [map_smul, smul_eq_mul, coeff_finiteFreeSchwingerQuot_eq_zero_of_lt _ _
        (by rw [mem_range, not_lt] at hi; omega), mul_zero]),
      Finset.sum_range_succ _ m] at hsd
    simp_rw [map_smul, smul_eq_mul] at hsd
    have hM0 : PowerSeries.constantCoeff (PowerSeries.mk (p d).rootMoment) = 1 := by
      obtain ⟨r, hr⟩ := exists_fin_roots hcard
      rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_mk,
        (p d).rootMoment_eq_avg_sum hdeg hr 0]
      have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      simp [hd_ne]
    rw [coeff_diag_finiteFreeSchwingerQuot hd1 hM0 (m + 1)] at hsd
    have hfac_ne : (((d.descFactorial (m + 1) : ℕ) : ℝ) / (d : ℝ) ^ (m + 1)) ≠ 0 :=
      div_ne_zero (Nat.cast_ne_zero.mpr (Nat.descFactorial_pos.mpr hdn).ne')
        (pow_ne_zero (m + 1) (Nat.cast_ne_zero.mpr (by omega)))
    dsimp only [Pi.div_apply]
    rw [← hsd, add_sub_cancel_left, mul_div_cancel_right₀ _ hfac_ne]

/-- **Converse Arizmendi–Perales limit**: if the finite free cumulants
`Polynomial.finiteFreeCumulant d (p d) k` (`1 ≤ k ≤ n`) of eventually monic real-rooted degree-`d`
polynomials converge as `d → ∞` to `freeCumulant φ (fun _ : Fin k ↦ a) univ`, then
`(p d).rootMoment n` converges as `d → ∞` to `φ (a ^ n)`. -/
theorem rootMoment_tendsto_of_finiteFreeCumulant_tendsto {A : Type*} [Ring A] [Algebra ℝ A]
    {φ : A →ₗ[ℝ] ℝ} (hφ : φ 1 = 1) (a : A) {p : ℕ → Polynomial ℝ}
    (hp : ∀ᶠ d in atTop, (p d).Monic ∧ (p d).natDegree = d ∧ (p d).roots.card = d) :
    ∀ {n : ℕ}, 1 ≤ n →
      (∀ k, 1 ≤ k → k ≤ n →
        Tendsto (fun d ↦ Polynomial.finiteFreeCumulant d (p d) k) atTop
          (𝓝 (freeCumulant φ (fun _ : Fin k ↦ a) univ))) →
      Tendsto (fun d ↦ (p d).rootMoment n) atTop (𝓝 (φ (a ^ n))) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn1 hcum
    rcases n with _ | m
    · omega
    have hM_prev : ∀ j ≤ m,
        Tendsto (fun d ↦ PowerSeries.coeff j (PowerSeries.mk (p d).rootMoment)) atTop
          (𝓝 (PowerSeries.coeff j (momentSeries φ a))) := by
      intro j hj
      rw [coeff_momentSeries]
      rcases eq_or_ne j 0 with rfl | hj0
      · rw [pow_zero, hφ]
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [hp, eventually_ge_atTop 1] with d ⟨_, hd, hcard⟩ hd1
        obtain ⟨r, hr⟩ := exists_fin_roots hcard
        rw [PowerSeries.coeff_mk, (p d).rootMoment_eq_avg_sum hd hr 0]
        have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        simp [hd_ne]
      · simpa only [PowerSeries.coeff_mk] using
          ih j (by omega) (Nat.pos_of_ne_zero hj0) fun k hk1 hkj ↦ hcum k hk1 (by omega)
    have hlower : Tendsto
        (fun d ↦ ∑ i ∈ range m,
          Polynomial.finiteFreeCumulant d (p d) (i + 1) *
            PowerSeries.coeff (m + 1)
              (finiteFreeSchwingerQuot d (PowerSeries.mk (p d).rootMoment) (i + 1)))
        atTop
        (𝓝 (∑ i ∈ range m,
          freeCumulant φ (fun _ : Fin (i + 1) ↦ a) univ *
            PowerSeries.coeff (m + 1) ((PowerSeries.X * momentSeries φ a) ^ (i + 1)))) := by
      refine tendsto_finsetSum _ fun i hi ↦ ?_
      have hi_lt : i < m := mem_range.mp hi
      refine (hcum (i + 1) (by omega) (by omega)).mul ?_
      have hH_prev := tendsto_coeff_finiteFreeSchwingerQuot hM_prev
      have hprod : Tendsto
          (fun d ↦ PowerSeries.coeff (m + 1)
            ((PowerSeries.X * PowerSeries.mk (p d).rootMoment) *
              finiteFreeSchwingerQuot d (PowerSeries.mk (p d).rootMoment) i))
          atTop
          (𝓝 (PowerSeries.coeff (m + 1)
            ((PowerSeries.X * momentSeries φ a) * (PowerSeries.X * momentSeries φ a) ^ i))) := by
        simp_rw [mul_assoc, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_mul]
        refine tendsto_finsetSum _ fun ab hab ↦ ?_
        have := Finset.mem_antidiagonal.mp hab
        exact (hM_prev ab.1 (by omega)).mul (hH_prev i ab.2 (by omega))
      have herr : Tendsto
          (fun d : ℕ ↦ (1 / (d : ℝ)) *
            ((m : ℝ) * PowerSeries.coeff m
              (finiteFreeSchwingerQuot d (PowerSeries.mk (p d).rootMoment) i)))
          atTop (𝓝 0) := by
        have h1 : Tendsto (fun d : ℕ ↦ 1 / (d : ℝ)) atTop (𝓝 0) := by
          simpa only [Function.comp_def, one_div] using
            tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
        simpa using h1.mul ((hH_prev i m le_rfl).const_mul (m : ℝ))
      have hgoal := hprod.sub herr
      rw [sub_zero, ← pow_succ'] at hgoal
      refine hgoal.congr fun d ↦ ?_
      symm
      rw [finiteFreeSchwingerQuot, map_sub, map_smul, smul_eq_mul, coeff_X_sq_mul_derivative]
    have htop := (hcum (m + 1) (by omega) le_rfl).mul (tendsto_descFactorial_div_pow (m + 1))
    rw [mul_one] at htop
    have hcomb := hlower.add htop
    have hmom_eq := moment_eq_sum_rSeries_mul_pow hφ a (by omega : 1 ≤ m + 1)
    rw [Nat.add_sub_cancel] at hmom_eq
    rw [← hmom_eq] at hcomb
    refine hcomb.congr' ?_
    filter_upwards [hp, eventually_ge_atTop (m + 1)] with d ⟨hmon, hdeg, hcard⟩ hdn
    have hd1 : 1 ≤ d := by omega
    have hsd := congrArg (PowerSeries.coeff (m + 1))
      (sum_finiteFreeCumulant_mul_schwingerQuot hd1 hmon hdeg hcard)
    rw [map_sum, map_sub, PowerSeries.coeff_mk, PowerSeries.coeff_one,
      ite_eq_right (Nat.succ_ne_zero m), sub_zero] at hsd
    have hsub : range (m + 1) ⊆ range d := fun i hi ↦ mem_range.mpr (by
      have := mem_range.mp hi; omega)
    rw [← Finset.sum_subset hsub (fun i _ hi ↦ by
      rw [map_smul, smul_eq_mul, coeff_finiteFreeSchwingerQuot_eq_zero_of_lt _ _
        (by rw [mem_range, not_lt] at hi; omega), mul_zero]),
      Finset.sum_range_succ _ m] at hsd
    simp_rw [map_smul, smul_eq_mul] at hsd
    have hM0 : PowerSeries.constantCoeff (PowerSeries.mk (p d).rootMoment) = 1 := by
      obtain ⟨r, hr⟩ := exists_fin_roots hcard
      rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_mk,
        (p d).rootMoment_eq_avg_sum hdeg hr 0]
      have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      simp [hd_ne]
    rw [coeff_diag_finiteFreeSchwingerQuot hd1 hM0 (m + 1)] at hsd
    exact hsd

/-- **Bidirectional Arizmendi–Perales equivalence**: for eventually monic real-rooted degree-`d`
polynomials `(p_d)` and `N : ℕ`, convergence of finite free cumulants `κ_k^d(p_d) → κ_k(a)` for all
`1 ≤ k ≤ N` is equivalent to convergence of empirical root moments `m_k(p_d) → φ(a^k)` for all
`1 ≤ k ≤ N`. -/
theorem tendsto_finiteFreeCumulant_iff_tendsto_rootMoment {A : Type*} [Ring A] [Algebra ℝ A]
    {φ : A →ₗ[ℝ] ℝ} (hφ : φ 1 = 1) (a : A) {p : ℕ → Polynomial ℝ}
    (hp : ∀ᶠ d in atTop, (p d).Monic ∧ (p d).natDegree = d ∧ (p d).roots.card = d) (N : ℕ) :
    (∀ k, 1 ≤ k → k ≤ N →
      Tendsto (fun d ↦ Polynomial.finiteFreeCumulant d (p d) k) atTop
        (𝓝 (freeCumulant φ (fun _ : Fin k ↦ a) univ))) ↔
    (∀ k, 1 ≤ k → k ≤ N →
      Tendsto (fun d ↦ (p d).rootMoment k) atTop (𝓝 (φ (a ^ k)))) :=
  ⟨fun h _ hk1 hkN ↦ rootMoment_tendsto_of_finiteFreeCumulant_tendsto hφ a hp hk1
      fun j hj1 hjk ↦ h j hj1 (hjk.trans hkN),
   fun h _ hk1 hkN ↦ finiteFreeCumulant_tendsto_freeCumulant hφ a hp hk1
      fun j hj1 hjk ↦ h j hj1 (hjk.trans hkN)⟩

/-- The `1 / √d`-dilated probabilists' Hermite polynomial `D_{1/√d}(He_d)`, standardized so that
its second finite free cumulant equals `1` for every `d ≥ 2`. -/
def scaledHermiteReal (d : ℕ) : Polynomial ℝ :=
  Polynomial.dilate d (1 / Real.sqrt (d : ℝ)) (Polynomial.hermiteReal d)

/-- Definitional unfolding of `scaledHermiteReal`. -/
theorem scaledHermiteReal_def (d : ℕ) :
    scaledHermiteReal d =
      Polynomial.dilate d (1 / Real.sqrt (d : ℝ)) (Polynomial.hermiteReal d) := by
  rw [scaledHermiteReal]

/-- For every `1 ≤ n ≤ d` and any standard semicircular element `s` (`IsSemicircular φ s 1`), the
`n`-th finite free cumulant of `scaledHermiteReal d` equals
`freeCumulant φ (fun _ : Fin n ↦ s) univ` (`δ_{n, 2}`). -/
theorem finiteFreeCumulant_scaledHermiteReal_eq_semicircle {A : Type*} [Ring A] [Algebra ℝ A]
    {φ : A →ₗ[ℝ] ℝ} {s : A} (hs : IsSemicircular φ s 1) {d n : ℕ} (hn1 : 1 ≤ n) (hnd : n ≤ d) :
    Polynomial.finiteFreeCumulant d (scaledHermiteReal d) n =
      freeCumulant φ (fun _ : Fin n ↦ s) univ := by
  rw [scaledHermiteReal_def, semicircle_freeCumulant_eq_ite_two hs (by omega)]
  rcases eq_or_ne n 1 with rfl | hn_ne1
  · simpa using Polynomial.finiteFreeCumulant_dilate_hermiteReal_one hnd
  · rcases eq_or_ne n 2 with rfl | hn_ne2
    · simpa using Polynomial.finiteFreeCumulant_dilate_hermiteReal_two hnd
    · rw [ite_eq_right hn_ne2]
      exact Polynomial.finiteFreeCumulant_dilate_hermiteReal_of_three_le (by omega) hnd

/-- As `d → ∞`, the finite free cumulants of `scaledHermiteReal d` converge to the `TauCeti`
noncrossing free cumulants of a standard semicircular element (`δ_{n, 2}`). -/
theorem finiteFreeCumulant_scaledHermiteReal_tendsto {A : Type*} [Ring A] [Algebra ℝ A]
    {φ : A →ₗ[ℝ] ℝ} {s : A} (hs : IsSemicircular φ s 1) {n : ℕ} (hn1 : 1 ≤ n) :
    Tendsto (fun d ↦ Polynomial.finiteFreeCumulant d (scaledHermiteReal d) n) atTop
      (𝓝 (freeCumulant φ (fun _ : Fin n ↦ s) univ)) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop n] with d hdn
  exact (finiteFreeCumulant_scaledHermiteReal_eq_semicircle hs hn1 hdn).symm

/-- **Asymptotic semicircle Catalan moments of scaled Hermite roots**: as `d → ∞`, for every
`n : ℕ`, the `n`-th empirical root moment `(scaledHermiteReal d).rootMoment n` converges to the
`n`-th standard semicircle moment `∫ x, x ^ n ∂(semicircleReal 0 1)` (`C_{n/2}` for even `n` and
`0` for odd `n`). -/
theorem rootMoment_scaledHermiteReal_tendsto_catalan (n : ℕ) :
    Tendsto (fun d ↦ (scaledHermiteReal d).rootMoment n) atTop
      (𝓝 (∫ x, x ^ n ∂(TauCeti.Probability.semicircleReal 0 1))) := by
  have hreal : ∀ᶠ d in atTop,
      (scaledHermiteReal d).Monic ∧ (scaledHermiteReal d).natDegree = d ∧
        (scaledHermiteReal d).roots.card = d := by
    filter_upwards [eventually_ge_atTop 1] with d _
    rw [scaledHermiteReal_def]
    have hm := Polynomial.hermiteReal_monic d
    have hdeg := Polynomial.natDegree_hermiteReal d
    have hcard := Polynomial.card_roots_hermiteReal d
    refine ⟨Polynomial.dilate_monic hm hdeg _, Polynomial.natDegree_dilate hm hdeg _, ?_⟩
    rw [Polynomial.roots_dilate hm hdeg hcard, Multiset.card_map, hcard]
  rcases eq_or_ne n 0 with rfl | hn0
  · simp only [pow_zero, MeasureTheory.integral_const, probReal_univ, one_smul]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hreal, eventually_ge_atTop 1] with d ⟨_, hd, hcard⟩ hd1
    obtain ⟨r, hr⟩ := exists_fin_roots hcard
    rw [(scaledHermiteReal d).rootMoment_eq_avg_sum hd hr 0]
    have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    simp [hd_ne]
  · rw [← semicircleExpectation_X_pow 1 n]
    refine rootMoment_tendsto_of_finiteFreeCumulant_tendsto (semicircleExpectation_one 1)
      Polynomial.X hreal (Nat.pos_of_ne_zero hn0) fun k hk1 _ ↦ ?_
    exact finiteFreeCumulant_scaledHermiteReal_tendsto
      (by simpa using isSemicircular_semicircleExpectation_X 1) hk1

end ArizmendiPeralesLimit

/-! ### 4. Circular Unitary Ensemble `⋆`-Moments and `IsHaarUnitary` Bridge -/

section CUEMomentsBridge

/-- Empirical normalized `⋆`-word trace `(1 / N) Tr(w(U, U^*))` of `U ∈ U(N)` for a boolean word
`w : List Bool` (`false` selects `U`, `true` selects `U^*`, as in `Unitary.prod_map_bool_ite`). -/
def cueNormalizedStarMoment (N : ℕ) (w : List Bool) (U : Matrix.unitaryGroup (Fin N) ℂ) : ℂ :=
  (N : ℂ)⁻¹ *
    ((w.map fun b : Bool ↦ if b then star (U : Matrix (Fin N) (Fin N) ℂ)
        else (U : Matrix (Fin N) (Fin N) ℂ)).prod).trace

/-- Definitional unfolding of `cueNormalizedStarMoment`. -/
theorem cueNormalizedStarMoment_def (N : ℕ) (w : List Bool)
    (U : Matrix.unitaryGroup (Fin N) ℂ) :
    cueNormalizedStarMoment N w U =
      (N : ℂ)⁻¹ *
        ((w.map fun b : Bool ↦ if b then star (U : Matrix (Fin N) (Fin N) ℂ)
            else (U : Matrix (Fin N) (Fin N) ℂ)).prod).trace := by
  rw [cueNormalizedStarMoment]

private lemma cueNormalizedStarMoment_unitaryTorusDiag (N : ℕ) (w : List Bool)
    (θ : Fin N → ℝ) :
    cueNormalizedStarMoment N w (TauCeti.unitaryTorusDiag N θ) =
      (N : ℂ)⁻¹ * unitaryPowerSum N ((w.count false : ℤ) - (w.count true : ℤ)) θ := by
  rw [cueNormalizedStarMoment_def, Unitary.prod_map_bool_ite (TauCeti.unitaryTorusDiag N θ).2 w]
  congr 1
  by_cases hle : w.count true ≤ w.count false
  · rw [ite_eq_left hle, show ((w.count false : ℤ) - (w.count true : ℤ)) =
        ((w.count false - w.count true : ℕ) : ℤ) by omega,
      unitaryPowerSum_eq_trace_pow]
  · rw [ite_eq_right hle]
    set m : ℕ := w.count true - w.count false
    have hdiff : (w.count false : ℤ) - (w.count true : ℤ) = -(m : ℤ) := by omega
    rw [hdiff, unitaryPowerSum_neg, unitaryPowerSum_eq_trace_pow, TauCeti.coe_unitaryTorusDiag,
      Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose, Matrix.diagonal_pow,
      Matrix.diagonal_pow, Matrix.trace_diagonal, Matrix.trace_diagonal, map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp [Pi.pow_apply]

private lemma isClassFunction_cueNormalizedStarMoment (N : ℕ) (w : List Bool) :
    TauCeti.IsClassFunction (cueNormalizedStarMoment N w) :=
  TauCeti.isClassFunction_iff.mpr fun U g ↦ by
    rw [cueNormalizedStarMoment_def, cueNormalizedStarMoment_def,
      Unitary.prod_map_bool_ite (g * U * g⁻¹).2 w, Unitary.prod_map_bool_ite U.2 w]
    congr 1
    have hpow : ∀ (M : Matrix.unitaryGroup (Fin N) ℂ) (m : ℕ),
        (((g * M * g⁻¹ : Matrix.unitaryGroup (Fin N) ℂ) : Matrix (Fin N) (Fin N) ℂ) ^ m).trace =
          ((M : Matrix (Fin N) (Fin N) ℂ) ^ m).trace := by
      intro M m
      have hconj : (((g * M * g⁻¹ : Matrix.unitaryGroup (Fin N) ℂ) :
            Matrix (Fin N) (Fin N) ℂ) ^ m) =
          (g : Matrix (Fin N) (Fin N) ℂ) * ((M : Matrix (Fin N) (Fin N) ℂ) ^ m) *
            (g⁻¹ : Matrix.unitaryGroup (Fin N) ℂ) := by
        induction m with
        | zero =>
          change (1 : Matrix (Fin N) (Fin N) ℂ) =
            (g : Matrix (Fin N) (Fin N) ℂ) * 1 * (g⁻¹ : Matrix.unitaryGroup (Fin N) ℂ)
          rw [mul_one]
          exact (congrArg Subtype.val (mul_inv_cancel g)).symm
        | succ m ih =>
          rw [pow_succ, ih, pow_succ]
          change (g : Matrix (Fin N) (Fin N) ℂ) * (M : Matrix (Fin N) (Fin N) ℂ) ^ m *
              (g⁻¹ : Matrix.unitaryGroup (Fin N) ℂ) *
              ((g : Matrix (Fin N) (Fin N) ℂ) * (M : Matrix (Fin N) (Fin N) ℂ) *
                (g⁻¹ : Matrix.unitaryGroup (Fin N) ℂ)) = _
          have hginv : (g⁻¹ : Matrix.unitaryGroup (Fin N) ℂ) * (g : Matrix (Fin N) (Fin N) ℂ) =
              (1 : Matrix (Fin N) (Fin N) ℂ) := congrArg Subtype.val (inv_mul_cancel g)
          calc (g : Matrix (Fin N) (Fin N) ℂ) * (M : Matrix (Fin N) (Fin N) ℂ) ^ m *
                (g⁻¹ : Matrix.unitaryGroup (Fin N) ℂ) *
                ((g : Matrix (Fin N) (Fin N) ℂ) * (M : Matrix (Fin N) (Fin N) ℂ) *
                  (g⁻¹ : Matrix.unitaryGroup (Fin N) ℂ))
              = (g : Matrix (Fin N) (Fin N) ℂ) * (M : Matrix (Fin N) (Fin N) ℂ) ^ m *
                ((g⁻¹ : Matrix.unitaryGroup (Fin N) ℂ) * (g : Matrix (Fin N) (Fin N) ℂ)) *
                (M : Matrix (Fin N) (Fin N) ℂ) * (g⁻¹ : Matrix.unitaryGroup (Fin N) ℂ) := by
                simp only [mul_assoc]
            _ = (g : Matrix (Fin N) (Fin N) ℂ) *
                ((M : Matrix (Fin N) (Fin N) ℂ) ^ m * (M : Matrix (Fin N) (Fin N) ℂ)) *
                (g⁻¹ : Matrix.unitaryGroup (Fin N) ℂ) := by
                rw [hginv, mul_one]; simp only [mul_assoc]
      rw [hconj, Matrix.trace_mul_comm]
      have hginv : (g⁻¹ : Matrix.unitaryGroup (Fin N) ℂ) * (g : Matrix (Fin N) (Fin N) ℂ) =
          (1 : Matrix (Fin N) (Fin N) ℂ) := congrArg Subtype.val (inv_mul_cancel g)
      rw [← mul_assoc, hginv, one_mul]
    split_ifs with hle
    · exact hpow U _
    · have hstar : star ((g * U * g⁻¹ : Matrix.unitaryGroup (Fin N) ℂ) :
          Matrix (Fin N) (Fin N) ℂ) =
          ((g * star U * g⁻¹ : Matrix.unitaryGroup (Fin N) ℂ) : Matrix (Fin N) (Fin N) ℂ) := by
        change star ((g : Matrix (Fin N) (Fin N) ℂ) * (U : Matrix (Fin N) (Fin N) ℂ) *
            (g⁻¹ : Matrix.unitaryGroup (Fin N) ℂ)) =
          (g : Matrix (Fin N) (Fin N) ℂ) * star (U : Matrix (Fin N) (Fin N) ℂ) *
            (g⁻¹ : Matrix.unitaryGroup (Fin N) ℂ)
        have hginv_star :
            star ((g⁻¹ : Matrix.unitaryGroup (Fin N) ℂ) : Matrix (Fin N) (Fin N) ℂ) =
              (g : Matrix (Fin N) (Fin N) ℂ) :=
          congrArg Subtype.val (by rw [Unitary.star_eq_inv, inv_inv] : star g⁻¹ = g)
        have hg_star : star (g : Matrix (Fin N) (Fin N) ℂ) =
            ((g⁻¹ : Matrix.unitaryGroup (Fin N) ℂ) : Matrix (Fin N) (Fin N) ℂ) := rfl
        rw [star_mul, star_mul, hg_star, hginv_star, mul_assoc]
      rw [hstar]
      exact hpow (star U) _

private lemma continuous_cueNormalizedStarMoment (N : ℕ) (w : List Bool) :
    Continuous (cueNormalizedStarMoment N w) := by
  have hfn : cueNormalizedStarMoment N w = fun U : Matrix.unitaryGroup (Fin N) ℂ ↦
      (N : ℂ)⁻¹ *
        (if w.count true ≤ w.count false then
          ((U : Matrix (Fin N) (Fin N) ℂ) ^ (w.count false - w.count true)).trace
        else
          (star (U : Matrix (Fin N) (Fin N) ℂ) ^ (w.count true - w.count false)).trace) := by
    funext U
    rw [cueNormalizedStarMoment_def, Unitary.prod_map_bool_ite U.2 w]
    split_ifs <;> rfl
  rw [hfn]
  split_ifs <;> fun_prop

/-- **Exact finite-`N` CUE expected `⋆`-moments**: for every `N ≥ 1` and every `⋆`-word
`w : List Bool`, the Haar expectation of `cueNormalizedStarMoment N w` over `U(N)` equals `1` if
`w.count false = w.count true` and `0` otherwise. -/
theorem integral_haarProb_cueNormalizedStarMoment {N : ℕ} (hN : 1 ≤ N) (w : List Bool) :
    ∫ U, cueNormalizedStarMoment N w U ∂(TauCeti.haarProb (Matrix.unitaryGroup (Fin N) ℂ)) =
      if w.count false = w.count true then 1 else 0 := by
  rw [TauCeti.integral_haarProb_unitaryGroup_eq_unitaryWeylMeasure_of_continuous
    (continuous_cueNormalizedStarMoment N w) (isClassFunction_cueNormalizedStarMoment N w)]
  simp_rw [cueNormalizedStarMoment_unitaryTorusDiag, integral_const_mul]
  by_cases hbal : w.count false = w.count true
  · have hN_ne : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    simp [hbal, inv_mul_cancel₀ hN_ne]
  · rw [ite_eq_right hbal]
    have hk : (w.count false : ℤ) - (w.count true : ℤ) ≠ 0 := by omega
    have hzero := integral_unitaryWeylMeasure_prod_unitaryPowerSum_eq_zero_of_sum_ne_zero
      N 1 (fun _ ↦ (w.count false : ℤ) - (w.count true : ℤ)) (by simpa using hk)
    simp only [Fin.prod_univ_one] at hzero
    rw [hzero, mul_zero]

/-- **Diaconis–Shahshahani `L²` concentration of CUE `⋆`-moments**: for any `w : List Bool` and
`N ≥ max 1 |#false - #true|`, the mean-square deviation of `cueNormalizedStarMoment N w` around
its Haar unitary limit equals `|#false - #true| / N^2`. -/
theorem integral_haarProb_norm_cueNormalizedStarMoment_sub_sq {N : ℕ} (w : List Bool)
    (hN1 : 1 ≤ N)
    (hN : ((w.count false : ℤ) - (w.count true : ℤ)).natAbs ≤ N) :
    ∫ U, ‖cueNormalizedStarMoment N w U -
          (if w.count false = w.count true then (1 : ℂ) else 0)‖ ^ 2
        ∂(TauCeti.haarProb (Matrix.unitaryGroup (Fin N) ℂ)) =
      ((((w.count false : ℤ) - (w.count true : ℤ)).natAbs : ℕ) : ℝ) / (N : ℝ) ^ 2 := by
  set k : ℤ := (w.count false : ℤ) - (w.count true : ℤ)
  by_cases hbal : w.count false = w.count true
  · have hk0 : k = 0 := by omega
    have hpt : ∀ U : Matrix.unitaryGroup (Fin N) ℂ, cueNormalizedStarMoment N w U = 1 := by
      intro U
      rw [cueNormalizedStarMoment_def, Unitary.prod_map_bool_ite U.2 w,
        ite_eq_left (by omega : w.count true ≤ w.count false),
        show w.count false - w.count true = 0 by omega, pow_zero, Matrix.trace_one,
        Fintype.card_fin, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (by omega))]
    simp [hbal, hk0, hpt]
  · have hk_ne : k ≠ 0 := by omega
    rw [ite_eq_right hbal]
    simp_rw [sub_zero]
    have hcont : Continuous fun U : Matrix.unitaryGroup (Fin N) ℂ ↦
        ‖cueNormalizedStarMoment N w U‖ ^ 2 :=
      ((continuous_cueNormalizedStarMoment N w).norm).pow 2
    have hcls : TauCeti.IsClassFunction fun U : Matrix.unitaryGroup (Fin N) ℂ ↦
        ‖cueNormalizedStarMoment N w U‖ ^ 2 :=
      (isClassFunction_cueNormalizedStarMoment N w).comp fun z ↦ ‖z‖ ^ 2
    rw [TauCeti.integral_haarProb_unitaryGroup_eq_unitaryWeylMeasure_of_continuous_real hcont hcls]
    have hnorm_eq : ∀ θ : Fin N → ℝ,
        ‖cueNormalizedStarMoment N w (TauCeti.unitaryTorusDiag N θ)‖ ^ 2 =
          (1 / (N : ℝ) ^ 2) *
            (unitaryPowerSum N k θ * unitaryPowerSum N (-k) θ).re := by
      intro θ
      have hk_def : (w.count false : ℤ) - (w.count true : ℤ) = k := rfl
      rw [cueNormalizedStarMoment_unitaryTorusDiag, hk_def, norm_mul, norm_inv,
        Complex.norm_natCast, mul_pow, inv_pow, one_div, unitaryPowerSum_neg, Complex.mul_conj,
        Complex.normSq_eq_norm_sq, Complex.ofReal_re]
    simp_rw [hnorm_eq, integral_const_mul]
    have hint_prod : Integrable
        (fun θ : Fin N → ℝ ↦ unitaryPowerSum N k θ * unitaryPowerSum N (-k) θ)
        (TauCeti.unitaryWeylMeasure N) := by
      refine Integrable.of_bound
        (((continuous_unitaryPowerSum N k).mul
          (continuous_unitaryPowerSum N (-k))).aestronglyMeasurable)
        ((N : ℝ) ^ 2) (.of_forall fun θ ↦ ?_)
      rw [norm_mul, sq]
      exact mul_le_mul (norm_unitaryPowerSum_le N k θ) (norm_unitaryPowerSum_le N (-k) θ)
        (norm_nonneg _) (Nat.cast_nonneg N)
    have hds := integral_unitaryWeylMeasure_prod_unitaryPowerSum_eq_gaussian
      N (univ : Finset (Fin 2)) ![k, -k]
      (fun i _ ↦ by fin_cases i <;> simp [hk_ne])
      (by simp [Fin.sum_univ_two]; omega)
    have hprod2 : ∀ θ : Fin N → ℝ,
        (∏ i ∈ (univ : Finset (Fin 2)), unitaryPowerSum N (![k, -k] i) θ) =
          unitaryPowerSum N k θ * unitaryPowerSum N (-k) θ := fun θ ↦ by
      rw [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    simp_rw [hprod2] at hds
    have hcg : complexGaussianPairMoment (univ : Finset (Fin 2)) ![k, -k] =
        ((k.natAbs : ℕ) : ℂ) := by
      have himg : (univ : Finset (Fin 2)).image (fun i : Fin 2 ↦ (![k, -k] i).natAbs) =
          {k.natAbs} := by
        ext m
        simp only [mem_image, mem_univ, true_and, mem_singleton]
        constructor
        · rintro ⟨i, rfl⟩
          fin_cases i <;> simp
        · rintro rfl
          exact ⟨0, by simp⟩
      have hpos_card : ((univ : Finset (Fin 2)).filter
          fun i : Fin 2 ↦ ![k, -k] i = ((k.natAbs : ℕ) : ℤ)).card = 1 := by
        rcases lt_or_gt_of_ne hk_ne with hneg | hpos
        · have habs : ((k.natAbs : ℕ) : ℤ) = -k := by omega
          have hflt : ((univ : Finset (Fin 2)).filter fun i : Fin 2 ↦ ![k, -k] i = -k) = {1} := by
            ext i; fin_cases i <;> simp [show k ≠ -k by omega]
          rw [habs, hflt, card_singleton]
        · have habs : ((k.natAbs : ℕ) : ℤ) = k := by omega
          have hflt : ((univ : Finset (Fin 2)).filter fun i : Fin 2 ↦ ![k, -k] i = k) = {0} := by
            ext i; fin_cases i <;> simp [show -k ≠ k by omega]
          rw [habs, hflt, card_singleton]
      have hneg_card : ((univ : Finset (Fin 2)).filter
          fun i : Fin 2 ↦ ![k, -k] i = -((k.natAbs : ℕ) : ℤ)).card = 1 := by
        rcases lt_or_gt_of_ne hk_ne with hneg | hpos
        · have habs : -((k.natAbs : ℕ) : ℤ) = k := by omega
          have hflt : ((univ : Finset (Fin 2)).filter fun i : Fin 2 ↦ ![k, -k] i = k) = {0} := by
            ext i; fin_cases i <;> simp [show -k ≠ k by omega]
          rw [habs, hflt, card_singleton]
        · have habs : -((k.natAbs : ℕ) : ℤ) = -k := by omega
          have hflt : ((univ : Finset (Fin 2)).filter fun i : Fin 2 ↦ ![k, -k] i = -k) = {1} := by
            ext i; fin_cases i <;> simp [show k ≠ -k by omega]
          rw [habs, hflt, card_singleton]
      rw [complexGaussianPairMoment_def, himg, prod_singleton, hpos_card, hneg_card]
      simp
    rw [hcg] at hds
    have hre := congrArg Complex.re hds
    rw [← RCLike.re_eq_complex_re, ← integral_re hint_prod] at hre
    simp only [RCLike.re_eq_complex_re, Complex.natCast_re] at hre
    rw [hre]
    ring

/-- **Convergence of CUE `⋆`-moments to `IsHaarUnitary` `⋆`-moments**: for any `⋆`-algebra `(A, φ)`
over `ℂ`, any Haar unitary `u` (`IsHaarUnitary φ u`), and any boolean word `w : List Bool`, both
the expected CUE `⋆`-moment and the empirical `L²(haarProb)` `⋆`-moment converge as `N → ∞` to the
algebraic Haar-unitary `⋆`-moment `φ ((w.map fun b ↦ if b then star u else u).prod)`. -/
theorem cueMoments_tendsto_haarUnitary_moments {A : Type*} [Ring A] [Algebra ℂ A] [StarRing A]
    {φ : A →ₗ[ℂ] ℂ} {u : A} (hu : IsHaarUnitary φ u) (w : List Bool) :
    Tendsto
        (fun N : ℕ ↦
          ∫ U, cueNormalizedStarMoment N w U
            ∂(TauCeti.haarProb (Matrix.unitaryGroup (Fin N) ℂ)))
        atTop (𝓝 (φ ((w.map fun b : Bool ↦ if b then star u else u).prod))) ∧
      Tendsto
        (fun N : ℕ ↦
          ∫ U, ‖cueNormalizedStarMoment N w U -
                φ ((w.map fun b : Bool ↦ if b then star u else u).prod)‖ ^ 2
            ∂(TauCeti.haarProb (Matrix.unitaryGroup (Fin N) ℂ)))
        atTop (𝓝 0) := by
  rw [hu.apply_prod_map_bool_ite w]
  refine ⟨?_, ?_⟩
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with N hN
    exact (integral_haarProb_cueNormalizedStarMoment hN w).symm
  · set m : ℕ := ((w.count false : ℤ) - (w.count true : ℤ)).natAbs
    have hlim : Tendsto (fun N : ℕ ↦ (m : ℝ) / (N : ℝ) ^ 2) atTop (𝓝 0) := by
      have hinv : Tendsto (fun N : ℕ ↦ ((N : ℝ) ^ 2)⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp ((tendsto_pow_atTop (by decide : 2 ≠ 0)).comp
          tendsto_natCast_atTop_atTop)
      simpa [div_eq_mul_inv] using hinv.const_mul (m : ℝ)
    refine hlim.congr' ?_
    filter_upwards [eventually_ge_atTop (max 1 m)] with N hN
    exact (integral_haarProb_norm_cueNormalizedStarMoment_sub_sq w
      ((le_max_left 1 m).trans hN) ((le_max_right 1 m).trans hN)).symm

end CUEMomentsBridge

end Probability.RandomMatrix.FreeInterop
